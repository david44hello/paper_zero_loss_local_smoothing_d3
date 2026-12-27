-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ZeroLossLocalSmoothing.Defs
public import ZeroLossLocalSmoothing.Proofs.ArchimedesZoneFull
public import ZeroLossLocalSmoothing.Proofs.BarycentricCapFull

/-!
# Proposition 5.6 / Theorem 1.7(ii): Three-Point Spherical-Cap Incidence in `ℝ^{3+1}`

Proves Proposition 5.6 (`thm_1_7_ii_three_point_cap_incidence`) from Lemma 5.4
(`AvgProjMult3D`, proved separately from `(LS)` in `Mult3D.lean`), Lemma 5.2
(`ArchimedesZoneFull.lean`), and Lemma 5.5 (`BarycentricCapFull.lean`).
-/

@[expose] public section

open Finset MeasureTheory Set
open scoped RealInnerProductSpace Pointwise

namespace ZeroLossLocalSmoothing.Proofs

noncomputable section

/-- Projection multiplicity `m_h(Q, ω) = #{Q' ∈ X : |π_ω(Q' - Q)| ≤ h}` (Lemma 5.4). -/
def projMult (X : Finset (Param 3)) (h : ℝ) (Q : Param 3) (ω : Space 3) : ℕ :=
  (X.filter (fun Q' => |piProj ω (Q' - Q)| ≤ h)).card

/-- **Lemma 5.4 (`lem:d3-mult`) interface**: Average projection multiplicity bound in `d = 3`,
proved from `CriticalAnnularLocalSmoothing 3` in `Proofs/Mult3D.lean`. -/
def AvgProjMult3D : Prop :=
  ∀ (C C' ε : ℝ), 1 ≤ C → C ≤ C' → 0 < ε →
    ∃ C_mult : ℝ, 0 < C_mult ∧
      ∀ (T D h : ℝ) (X : Finset (Param 3)),
        2 ≤ T → 1 ≤ D → 1 ≤ h → h ≤ T →
        (∀ Q ∈ X, Q ∈ paramBall 0 (C * T)) →
        FrostmanBallBound (C * D) (C' * T) X →
        ∫ ω : Metric.sphere (0 : Space 3) 1,
          (∑ Q ∈ X, Real.sqrt (projMult X h Q (ω : Space 3) : ℝ))
          ∂(volume : Measure (Space 3)).toSphere ≤
        C_mult * T ^ ε * (X.card : ℝ) * Real.sqrt (D * h)

/-! ### Elementary geometric and analytic helper lemmas -/

private lemma unitSphere_norm {u : Space 3} (hu : u ∈ unitSphere 3) : ‖u‖ = 1 := by
  simpa [unitSphere, Metric.mem_sphere, dist_zero_right] using hu

private lemma unitSphere_nonempty : (unitSphere 3).Nonempty := by
  let v : Space 3 := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
  refine ⟨v, ?_⟩
  simp [unitSphere, Metric.mem_sphere, dist_zero_right, v]

private lemma norm_sub_unitSphere_le_two {u v : Space 3}
    (hu : u ∈ unitSphere 3) (hv : v ∈ unitSphere 3) : ‖u - v‖ ≤ 2 := by
  calc
    ‖u - v‖ ≤ ‖u‖ + ‖v‖ := norm_sub_le u v
    _ = 1 + 1 := by rw [unitSphere_norm hu, unitSphere_norm hv]
    _ = 2 := by norm_num

private lemma paramBall_norm_fst_le {P : Param 3} {R : ℝ} (hR : 0 ≤ R)
    (hP : P ∈ paramBall 0 R) : ‖P.1‖ ≤ R := by
  have hlt : euclidParamNorm (P - 0) < R := hP
  simp only [sub_zero, euclidParamNorm] at hlt
  have h1 : ‖P.1‖ = Real.sqrt (‖P.1‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
  rw [h1]
  refine le_trans (Real.sqrt_le_sqrt ?_) (le_of_lt hlt)
  linarith [sq_nonneg P.2]

private lemma abs_piProj_sub_piProj_le {u v : Space 3} {Q : Param 3} :
    |piProj u Q - piProj v Q| ≤ ‖Q.1‖ * ‖u - v‖ := by
  have hdiff : piProj u Q - piProj v Q = inner ℝ Q.1 (u - v) := by
    simp only [piProj, inner_sub_right]
    ring
  rw [hdiff]
  exact abs_real_inner_le_norm Q.1 (u - v)

private lemma piProj_sub_eq {u : Space 3} {Q Q' : Param 3} :
    piProj u (Q' - Q) = piProj u Q' - piProj u Q := by
  simp only [piProj]
  have hfst : (Q' - Q).1 = Q'.1 - Q.1 := rfl
  have hsnd : (Q' - Q).2 = Q'.2 - Q.2 := rfl
  rw [hfst, hsnd, inner_sub_left]
  ring

/-- Hölder / Jensen inequality for cubes over a finite set:
`(∑ x ∈ S, f x) ^ 3 ≤ (S.card : ℝ) ^ 2 * ∑ x ∈ S, (f x) ^ 3` for `f ≥ 0`. -/
private lemma sum_cube_holder {α : Type*} (S : Finset α) (f : α → ℝ)
    (hf : ∀ x ∈ S, 0 ≤ f x) :
    (∑ x ∈ S, f x) ^ 3 ≤ (S.card : ℝ) ^ 2 * ∑ x ∈ S, (f x) ^ 3 := by
  have hcs1 : (∑ x ∈ S, f x) ^ 2 ≤ (S.card : ℝ) * ∑ x ∈ S, (f x) ^ 2 := by
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) f
    simpa [one_mul, Finset.sum_const, nsmul_eq_mul] using h1
  have hcs2 : (∑ x ∈ S, (f x) ^ 2) ^ 2 ≤
      (∑ x ∈ S, f x) * (∑ x ∈ S, (f x) ^ 3) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq S (fun x => Real.sqrt (f x))
      (fun x => (f x) * Real.sqrt (f x))
    have hL : (∑ x ∈ S, Real.sqrt (f x) * (f x * Real.sqrt (f x))) = ∑ x ∈ S, (f x) ^ 2 := by
      refine Finset.sum_congr rfl fun x hx => ?_
      have hfx := hf x hx
      calc
        Real.sqrt (f x) * (f x * Real.sqrt (f x)) = f x * (Real.sqrt (f x) * Real.sqrt (f x)) := by ring
        _ = f x * f x := by rw [Real.mul_self_sqrt hfx]
        _ = (f x) ^ 2 := by ring
    have hR1 : (∑ x ∈ S, (Real.sqrt (f x)) ^ 2) = ∑ x ∈ S, f x := by
      refine Finset.sum_congr rfl fun x hx => Real.sq_sqrt (hf x hx)
    have hR2 : (∑ x ∈ S, (f x * Real.sqrt (f x)) ^ 2) = ∑ x ∈ S, (f x) ^ 3 := by
      refine Finset.sum_congr rfl fun x hx => ?_
      have hfx := hf x hx
      calc
        (f x * Real.sqrt (f x)) ^ 2 = (f x) ^ 2 * (Real.sqrt (f x)) ^ 2 := by ring
        _ = (f x) ^ 2 * f x := by rw [Real.sq_sqrt hfx]
        _ = (f x) ^ 3 := by ring
    rw [hL, hR1, hR2] at h
    exact h
  by_cases hsum : ∑ x ∈ S, f x = 0
  · rw [hsum]
    have h0 : (0 : ℝ) ^ 3 = 0 := by norm_num
    rw [h0]
    refine mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun x hx => pow_nonneg (hf x hx) 3)
  · have hpos : 0 < ∑ x ∈ S, f x :=
      lt_of_le_of_ne (Finset.sum_nonneg hf) (Ne.symm hsum)
    have hstep : ((∑ x ∈ S, f x) ^ 2) ^ 2 ≤
        (S.card : ℝ) ^ 2 * ((∑ x ∈ S, f x) * (∑ x ∈ S, (f x) ^ 3)) := by
      calc
        ((∑ x ∈ S, f x) ^ 2) ^ 2 ≤ ((S.card : ℝ) * ∑ x ∈ S, (f x) ^ 2) ^ 2 :=
          pow_le_pow_left₀ (sq_nonneg _) hcs1 2
        _ = (S.card : ℝ) ^ 2 * (∑ x ∈ S, (f x) ^ 2) ^ 2 := by ring
        _ ≤ (S.card : ℝ) ^ 2 * ((∑ x ∈ S, f x) * (∑ x ∈ S, (f x) ^ 3)) :=
          mul_le_mul_of_nonneg_left hcs2 (sq_nonneg _)
    have hstep' : (∑ x ∈ S, f x) * (∑ x ∈ S, f x) ^ 3 ≤
        (∑ x ∈ S, f x) * ((S.card : ℝ) ^ 2 * ∑ x ∈ S, (f x) ^ 3) := by
      linarith
    exact le_of_mul_le_mul_left hstep' hpos

/-! ### Maximal `δ`-separated net on `𝕊²` via `lem_5_2_spherical_cap_count` -/

/-- Existence of a maximal `δ`-separated finite subset of `unitSphere 3` for `0 < δ ≤ 1/2`,
proved directly by finite cardinality maximization using `lem_5_2_spherical_cap_count`. -/
private lemma exists_maximal_separated_unitSphere (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    ∃ Net : Finset (Space 3), IsMaximalSeparated δ Net := by
  obtain ⟨C_cap, hCcap, hcap⟩ := lem_5_2_spherical_cap_count 1 zero_lt_one
  have hA : 2 ≤ 1 / δ := by
    rw [le_div_iff₀ hδ0]
    linarith
  obtain ⟨ω₀, hω₀⟩ := unitSphere_nonempty
  let M : ℕ := Nat.floor (C_cap * 2 ^ 2 * (1 / δ) ^ 2)
  have hbound : ∀ S : Finset (Space 3),
      (∀ x ∈ S, x ∈ unitSphere 3) → IsSeparated δ S → S.card ≤ M := by
    intro S hS_sph hS_sep
    have hS_sep' : IsSeparated (1 / (1 / δ)) S := by
      simpa [one_div_one_div] using hS_sep
    have hr : 1 / (1 / δ) ≤ (2 : ℝ) := by
      rw [one_div_one_div]
      linarith
    have hcard_filt := hcap (1 / δ) hA S hS_sph hS_sep' ω₀ hω₀ 2 hr
    have hfilt_eq : S.filter (fun ω => ‖ω - ω₀‖ ≤ 2) = S := by
      rw [Finset.filter_eq_self]
      intro ω hω
      exact norm_sub_unitSphere_le_two (hS_sph ω hω) hω₀
    rw [hfilt_eq] at hcard_filt
    refine Nat.le_floor ?_
    exact hcard_filt
  suffices ∀ k : ℕ, ∀ S : Finset (Space 3),
      (∀ x ∈ S, x ∈ unitSphere 3) → IsSeparated δ S → M - S.card ≤ k →
      ∃ Net : Finset (Space 3), IsMaximalSeparated δ Net by
    refine this M ∅ (by simp) (fun x hx => by simp at hx) (by simp)
  intro k
  induction k with
  | zero =>
    intro S hS_sph hS_sep hk
    refine ⟨S, hS_sph, hS_sep, ?_⟩
    by_contra hnot
    push Not at hnot
    obtain ⟨u, hu_sph, hu_far⟩ := hnot
    have hu_not_mem : u ∉ S := by
      intro huS
      have := hu_far u huS
      simp at this
      linarith
    let S' := insert u S
    have hS'_sph : ∀ x ∈ S', x ∈ unitSphere 3 := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hxS
      · exact hu_sph
      · exact hS_sph x hxS
    have hS'_sep : IsSeparated δ S' := by
      intro x hx y hy hxy
      rcases Finset.mem_insert.mp hx with rfl | hxS <;>
        rcases Finset.mem_insert.mp hy with rfl | hyS
      · exact (hxy rfl).elim
      · exact hu_far y hyS
      · rw [norm_sub_rev]
        exact hu_far x hxS
      · exact hS_sep x hxS y hyS hxy
    have hle := hbound S' hS'_sph hS'_sep
    rw [Finset.card_insert_of_notMem hu_not_mem] at hle
    omega
  | succ k ih =>
    intro S hS_sph hS_sep hk
    by_cases hcov : ∀ u ∈ unitSphere 3, ∃ θ ∈ S, ‖u - θ‖ < δ
    · exact ⟨S, hS_sph, hS_sep, hcov⟩
    · push Not at hcov
      obtain ⟨u, hu_sph, hu_far⟩ := hcov
      have hu_not_mem : u ∉ S := by
        intro huS
        have := hu_far u huS
        simp at this
        linarith
      let S' := insert u S
      have hS'_sph : ∀ x ∈ S', x ∈ unitSphere 3 := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hxS
        · exact hu_sph
        · exact hS_sph x hxS
      have hS'_sep : IsSeparated δ S' := by
        intro x hx y hy hxy
        rcases Finset.mem_insert.mp hx with rfl | hxS <;>
          rcases Finset.mem_insert.mp hy with rfl | hyS
        · exact (hxy rfl).elim
        · exact hu_far y hyS
        · rw [norm_sub_rev]
          exact hu_far x hxS
        · exact hS_sep x hxS y hyS hxy
      have hle := hbound S' hS'_sph hS'_sep
      rw [Finset.card_insert_of_notMem hu_not_mem] at hle
      refine ih S' hS'_sph hS'_sep ?_
      have hcard : S'.card = S.card + 1 := Finset.card_insert_of_notMem hu_not_mem
      omega

/-! ### Tangent-plane coordinate chart on `B(ω_J, 2ρ) ∩ 𝕊²` -/

/-- Orthogonal coordinate map `u ↦ (⟨u, e₁⟩, ⟨u, e₂⟩)` into `ℝ × ℝ`. -/
private def tangentCoord (e₁ e₂ u : Space 3) : ℝ × ℝ :=
  (inner ℝ u e₁, inner ℝ u e₂)

private lemma eq_zero_of_sum_six_sq_eq_zero {a b c d e f : ℝ}
    (h : a ^ 2 + b ^ 2 + c ^ 2 + 2 * d ^ 2 + 2 * e ^ 2 + 2 * f ^ 2 = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 ∧ f = 0 := by
  have ha : a = 0 := by
    nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c, sq_nonneg d, sq_nonneg e, sq_nonneg f]
  have hb : b = 0 := by
    nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c, sq_nonneg d, sq_nonneg e, sq_nonneg f]
  have hc : c = 0 := by
    nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c, sq_nonneg d, sq_nonneg e, sq_nonneg f]
  have hd : d = 0 := by
    nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c, sq_nonneg d, sq_nonneg e, sq_nonneg f]
  have he : e = 0 := by
    nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c, sq_nonneg d, sq_nonneg e, sq_nonneg f]
  have hf : f = 0 := by
    nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c, sq_nonneg d, sq_nonneg e, sq_nonneg f]
  exact ⟨ha, hb, hc, hd, he, hf⟩

/-- Orthonormal frame decomposition in `Space 3` (`ℝ³`): if `(ω_J, e₁, e₂)` are pairwise
orthogonal unit vectors in `Space 3`, then every `v : Space 3` satisfies
`v = ⟨v, ω_J⟩ • ω_J + ⟨v, e₁⟩ • e₁ + ⟨v, e₂⟩ • e₂` and
`‖v‖ ^ 2 = ⟨v, ω_J⟩ ^ 2 + ⟨v, e₁⟩ ^ 2 + ⟨v, e₂⟩ ^ 2`. -/
private lemma orthonormal_frame_expand_space3
    (ω_J e₁ e₂ : Space 3)
    (hω : ‖ω_J‖ = 1) (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1)
    (ho₁ : inner ℝ ω_J e₁ = 0) (ho₂ : inner ℝ ω_J e₂ = 0) (ho₁₂ : inner ℝ e₁ e₂ = 0)
    (v : Space 3) :
    inner ℝ v ω_J • ω_J + inner ℝ v e₁ • e₁ + inner ℝ v e₂ • e₂ = v ∧
    ‖v‖ ^ 2 = inner ℝ v ω_J ^ 2 + inner ℝ v e₁ ^ 2 + inner ℝ v e₂ ^ 2 := by
  have hinner : ∀ x y : Space 3, inner ℝ x y = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
    intro x y
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_three]
    ring
  have hu : ω_J 0 ^ 2 + ω_J 1 ^ 2 + ω_J 2 ^ 2 = 1 := by
    have h := real_inner_self_eq_norm_sq ω_J
    rw [hinner, hω] at h
    linarith
  have ha : e₁ 0 ^ 2 + e₁ 1 ^ 2 + e₁ 2 ^ 2 = 1 := by
    have h := real_inner_self_eq_norm_sq e₁
    rw [hinner, he₁] at h
    linarith
  have hb : e₂ 0 ^ 2 + e₂ 1 ^ 2 + e₂ 2 ^ 2 = 1 := by
    have h := real_inner_self_eq_norm_sq e₂
    rw [hinner, he₂] at h
    linarith
  have hua : ω_J 0 * e₁ 0 + ω_J 1 * e₁ 1 + ω_J 2 * e₁ 2 = 0 := by
    have h := ho₁; rw [hinner] at h; exact h
  have hub : ω_J 0 * e₂ 0 + ω_J 1 * e₂ 1 + ω_J 2 * e₂ 2 = 0 := by
    have h := ho₂; rw [hinner] at h; exact h
  have hab : e₁ 0 * e₂ 0 + e₁ 1 * e₂ 1 + e₁ 2 * e₂ 2 = 0 := by
    have h := ho₁₂; rw [hinner] at h; exact h
  have hgram :
      (ω_J 0 ^ 2 + e₁ 0 ^ 2 + e₂ 0 ^ 2 - 1) ^ 2 +
      (ω_J 1 ^ 2 + e₁ 1 ^ 2 + e₂ 1 ^ 2 - 1) ^ 2 +
      (ω_J 2 ^ 2 + e₁ 2 ^ 2 + e₂ 2 ^ 2 - 1) ^ 2 +
      2 * (ω_J 0 * ω_J 1 + e₁ 0 * e₁ 1 + e₂ 0 * e₂ 1) ^ 2 +
      2 * (ω_J 0 * ω_J 2 + e₁ 0 * e₁ 2 + e₂ 0 * e₂ 2) ^ 2 +
      2 * (ω_J 1 * ω_J 2 + e₁ 1 * e₁ 2 + e₂ 1 * e₂ 2) ^ 2 = 0 := by
    calc
      (ω_J 0 ^ 2 + e₁ 0 ^ 2 + e₂ 0 ^ 2 - 1) ^ 2 +
      (ω_J 1 ^ 2 + e₁ 1 ^ 2 + e₂ 1 ^ 2 - 1) ^ 2 +
      (ω_J 2 ^ 2 + e₁ 2 ^ 2 + e₂ 2 ^ 2 - 1) ^ 2 +
      2 * (ω_J 0 * ω_J 1 + e₁ 0 * e₁ 1 + e₂ 0 * e₂ 1) ^ 2 +
      2 * (ω_J 0 * ω_J 2 + e₁ 0 * e₁ 2 + e₂ 0 * e₂ 2) ^ 2 +
      2 * (ω_J 1 * ω_J 2 + e₁ 1 * e₁ 2 + e₂ 1 * e₂ 2) ^ 2
        = (ω_J 0 ^ 2 + ω_J 1 ^ 2 + ω_J 2 ^ 2 - 1) ^ 2 +
          (e₁ 0 ^ 2 + e₁ 1 ^ 2 + e₁ 2 ^ 2 - 1) ^ 2 +
          (e₂ 0 ^ 2 + e₂ 1 ^ 2 + e₂ 2 ^ 2 - 1) ^ 2 +
          2 * (ω_J 0 * e₁ 0 + ω_J 1 * e₁ 1 + ω_J 2 * e₁ 2) ^ 2 +
          2 * (ω_J 0 * e₂ 0 + ω_J 1 * e₂ 1 + ω_J 2 * e₂ 2) ^ 2 +
          2 * (e₁ 0 * e₂ 0 + e₁ 1 * e₂ 1 + e₁ 2 * e₂ 2) ^ 2 := by ring
      _ = 0 := by rw [hu, ha, hb, hua, hub, hab]; norm_num
  obtain ⟨hq00, hq11, hq22, hq01, hq02, hq12⟩ := eq_zero_of_sum_six_sq_eq_zero hgram
  have hrepr : inner ℝ v ω_J • ω_J + inner ℝ v e₁ • e₁ + inner ℝ v e₂ • e₂ = v := by
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        hinner v ω_J, hinner v e₁, hinner v e₂]
      have hid : (v 0 * ω_J 0 + v 1 * ω_J 1 + v 2 * ω_J 2) * ω_J 0 +
          (v 0 * e₁ 0 + v 1 * e₁ 1 + v 2 * e₁ 2) * e₁ 0 +
          (v 0 * e₂ 0 + v 1 * e₂ 1 + v 2 * e₂ 2) * e₂ 0 - v 0 =
          v 0 * (ω_J 0 ^ 2 + e₁ 0 ^ 2 + e₂ 0 ^ 2 - 1) +
          v 1 * (ω_J 0 * ω_J 1 + e₁ 0 * e₁ 1 + e₂ 0 * e₂ 1) +
          v 2 * (ω_J 0 * ω_J 2 + e₁ 0 * e₁ 2 + e₂ 0 * e₂ 2) := by ring
      rw [hq00, hq01, hq02] at hid
      linarith
    · simp only [Fin.mk_one, Fin.isValue, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        hinner v ω_J, hinner v e₁, hinner v e₂]
      have hid : (v 0 * ω_J 0 + v 1 * ω_J 1 + v 2 * ω_J 2) * ω_J 1 +
          (v 0 * e₁ 0 + v 1 * e₁ 1 + v 2 * e₁ 2) * e₁ 1 +
          (v 0 * e₂ 0 + v 1 * e₂ 1 + v 2 * e₂ 2) * e₂ 1 - v 1 =
          v 0 * (ω_J 0 * ω_J 1 + e₁ 0 * e₁ 1 + e₂ 0 * e₂ 1) +
          v 1 * (ω_J 1 ^ 2 + e₁ 1 ^ 2 + e₂ 1 ^ 2 - 1) +
          v 2 * (ω_J 1 * ω_J 2 + e₁ 1 * e₁ 2 + e₂ 1 * e₂ 2) := by ring
      rw [hq01, hq11, hq12] at hid
      linarith
    · simp only [Fin.reduceFinMk, Fin.isValue, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        hinner v ω_J, hinner v e₁, hinner v e₂]
      have hid : (v 0 * ω_J 0 + v 1 * ω_J 1 + v 2 * ω_J 2) * ω_J 2 +
          (v 0 * e₁ 0 + v 1 * e₁ 1 + v 2 * e₁ 2) * e₁ 2 +
          (v 0 * e₂ 0 + v 1 * e₂ 1 + v 2 * e₂ 2) * e₂ 2 - v 2 =
          v 0 * (ω_J 0 * ω_J 2 + e₁ 0 * e₁ 2 + e₂ 0 * e₂ 2) +
          v 1 * (ω_J 1 * ω_J 2 + e₁ 1 * e₁ 2 + e₂ 1 * e₂ 2) +
          v 2 * (ω_J 2 ^ 2 + e₁ 2 ^ 2 + e₂ 2 ^ 2 - 1) := by ring
      rw [hq02, hq12, hq22] at hid
      linarith
  refine ⟨hrepr, ?_⟩
  have hparseval : inner ℝ v v =
      inner ℝ v (inner ℝ v ω_J • ω_J + inner ℝ v e₁ • e₁ + inner ℝ v e₂ • e₂) := by
    rw [hrepr]
  rw [real_inner_self_eq_norm_sq] at hparseval
  rw [hparseval, inner_add_right, inner_add_right,
    inner_smul_right, inner_smul_right, inner_smul_right]
  ring

private lemma sphere_chart_part1_aux
    {u0 u1 u2 d r cn : ℝ}
    (hnorm : 1 = u0 ^ 2 + u1 ^ 2 + u2 ^ 2)
    (hd_eq : d ^ 2 = (u0 - 1) ^ 2 + u1 ^ 2 + u2 ^ 2)
    (hr0 : 0 < r) (hr8 : r ≤ 1 / 8)
    (hd0 : 0 ≤ d) (hd : d ≤ 2 * r)
    (hcn0 : 0 ≤ cn) (hcnsq : cn ^ 2 = u1 ^ 2 + u2 ^ 2) :
    cn ≤ 2 * r ∧ 3 / 4 ≤ u0 ∧ 1 - cn ^ 2 = u0 ^ 2 := by
  have hd_sq : d ^ 2 ≤ (2 * r) ^ 2 := pow_le_pow_left₀ hd0 hd 2
  have hcn_le : cn ≤ 2 * r := by
    nlinarith [sq_nonneg (u0 - 1)]
  have hd_quarter : d ≤ 1 / 4 := by linarith
  have hd_qsq : d ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := pow_le_pow_left₀ hd0 hd_quarter 2
  have hu0 : 3 / 4 ≤ u0 := by
    nlinarith [sq_nonneg u1, sq_nonneg u2]
  exact ⟨hcn_le, hu0, by linarith⟩

private lemma sphere_chart_bilip_aux
    {u0 u1 u2 v0 v1 v2 d cn : ℝ}
    (hu : 1 = u0 ^ 2 + u1 ^ 2 + u2 ^ 2)
    (hv : 1 = v0 ^ 2 + v1 ^ 2 + v2 ^ 2)
    (hu0 : 3 / 4 ≤ u0) (hv0 : 3 / 4 ≤ v0)
    (hu12 : u1 ^ 2 + u2 ^ 2 ≤ (1 / 4 : ℝ) ^ 2)
    (hv12 : v1 ^ 2 + v2 ^ 2 ≤ (1 / 4 : ℝ) ^ 2)
    (hd_eq : d ^ 2 = (u0 - v0) ^ 2 + (u1 - v1) ^ 2 + (u2 - v2) ^ 2)
    (hd0 : 0 ≤ d)
    (hcn0 : 0 ≤ cn) (hcnsq : cn ^ 2 = (u1 - v1) ^ 2 + (u2 - v2) ^ 2) :
    (1 / 2 : ℝ) * d ≤ cn := by
  have hprod : ((u0 - v0) * (u0 + v0)) ^ 2 =
      ((u1 - v1) * (u1 + v1) + (u2 - v2) * (u2 + v2)) ^ 2 := by
    have h1 : (u0 - v0) * (u0 + v0) = -((u1 - v1) * (u1 + v1) + (u2 - v2) * (u2 + v2)) := by
      linarith
    rw [h1, neg_sq]
  have hcs : ((u1 - v1) * (u1 + v1) + (u2 - v2) * (u2 + v2)) ^ 2 ≤
      cn ^ 2 * ((u1 + v1) ^ 2 + (u2 + v2) ^ 2) := by
    rw [hcnsq]
    nlinarith [sq_nonneg ((u1 - v1) * (u2 + v2) - (u2 - v2) * (u1 + v1))]
  have hsum12 : (u1 + v1) ^ 2 + (u2 + v2) ^ 2 ≤ 1 / 4 := by
    nlinarith [sq_nonneg (u1 - v1), sq_nonneg (u2 - v2)]
  have h94 : (9 / 4 : ℝ) * (u0 - v0) ^ 2 ≤ ((u0 - v0) * (u0 + v0)) ^ 2 := by
    have hsum0 : (3 / 2 : ℝ) ^ 2 ≤ (u0 + v0) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) (by linarith) 2
    nlinarith [sq_nonneg (u0 - v0)]
  have hdz : (u0 - v0) ^ 2 ≤ cn ^ 2 := by
    have hle : ((u0 - v0) * (u0 + v0)) ^ 2 ≤ cn ^ 2 * (1 / 4) := by
      rw [hprod]
      exact le_trans hcs (mul_le_mul_of_nonneg_left hsum12 (sq_nonneg cn))
    nlinarith [sq_nonneg cn]
  have hsq : ((1 / 2 : ℝ) * d) ^ 2 ≤ cn ^ 2 := by
    calc
      ((1 / 2 : ℝ) * d) ^ 2 = (1 / 4 : ℝ) * d ^ 2 := by ring
      _ = (1 / 4 : ℝ) * ((u0 - v0) ^ 2 + cn ^ 2) := by
          rw [hd_eq, hcnsq]; ring
      _ ≤ (1 / 4 : ℝ) * (cn ^ 2 + cn ^ 2) := by linarith
      _ ≤ cn ^ 2 := by nlinarith [sq_nonneg cn]
  have hd2_nn : 0 ≤ (1 / 2 : ℝ) * d := by positivity
  by_contra hlt
  push Not at hlt
  have hpow : cn ^ 2 < ((1 / 2 : ℝ) * d) ^ 2 := pow_lt_pow_left₀ hlt hcn0 (by norm_num)
  linarith

/-- Chart properties for `u ∈ 𝕊²` with `‖u - ω_J‖ ≤ 2ρ` (`0 < ρ ≤ 1/8`):
1. `norm2 (tangentCoord e₁ e₂ u) ≤ 2ρ`;
2. `u = √(1 - norm2(coord u)²) • ω_J + (coord u).1 • e₁ + (coord u).2 • e₂`;
3. Bi-Lipschitz distance bound `(1/2) ‖u - v‖ ≤ norm2 (coord u - coord v)` on `B(ω_J, 2ρ) ∩ 𝕊²`. -/
private lemma tangentCoord_properties
    (ω_J e₁ e₂ : Space 3)
    (hω : ‖ω_J‖ = 1) (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1)
    (ho₁ : inner ℝ ω_J e₁ = 0) (ho₂ : inner ℝ ω_J e₂ = 0) (ho₁₂ : inner ℝ e₁ e₂ = 0)
    (ρ : ℝ) (hρ0 : 0 < ρ) (hρ8 : ρ ≤ 1 / 8) :
    (∀ u ∈ unitSphere 3, ‖u - ω_J‖ ≤ 2 * ρ →
      norm2 (tangentCoord e₁ e₂ u) ≤ 2 * ρ ∧
      Real.sqrt (1 - norm2 (tangentCoord e₁ e₂ u) ^ 2) • ω_J +
        (tangentCoord e₁ e₂ u).1 • e₁ + (tangentCoord e₁ e₂ u).2 • e₂ = u) ∧
    (∀ u ∈ unitSphere 3, ∀ v ∈ unitSphere 3,
      ‖u - ω_J‖ ≤ 2 * ρ → ‖v - ω_J‖ ≤ 2 * ρ →
      (1 / 2 : ℝ) * ‖u - v‖ ≤
        norm2 ((tangentCoord e₁ e₂ u).1 - (tangentCoord e₁ e₂ v).1,
               (tangentCoord e₁ e₂ u).2 - (tangentCoord e₁ e₂ v).2)) := by
  have hexp := orthonormal_frame_expand_space3 ω_J e₁ e₂ hω he₁ he₂ ho₁ ho₂ ho₁₂
  have haux : ∀ u ∈ unitSphere 3, ‖u - ω_J‖ ≤ 2 * ρ →
      norm2 (tangentCoord e₁ e₂ u) ≤ 2 * ρ ∧
      (3 / 4 : ℝ) ≤ inner ℝ u ω_J ∧
      Real.sqrt (1 - norm2 (tangentCoord e₁ e₂ u) ^ 2) • ω_J +
        (tangentCoord e₁ e₂ u).1 • e₁ + (tangentCoord e₁ e₂ u).2 • e₂ = u := by
    intro u hu hdist
    have hunorm : ‖u‖ = 1 := unitSphere_norm hu
    obtain ⟨hu_eq, hu_p⟩ := hexp u
    obtain ⟨_, hd_p⟩ := hexp (u - ω_J)
    rw [hunorm] at hu_p
    have hu_p' : 1 = inner ℝ u ω_J ^ 2 + inner ℝ u e₁ ^ 2 + inner ℝ u e₂ ^ 2 := by
      simpa using hu_p
    have hd_ω : inner ℝ (u - ω_J) ω_J = inner ℝ u ω_J - 1 := by
      rw [inner_sub_left, real_inner_self_eq_norm_sq, hω]; ring
    have hd_1 : inner ℝ (u - ω_J) e₁ = inner ℝ u e₁ := by
      rw [inner_sub_left, ho₁, sub_zero]
    have hd_2 : inner ℝ (u - ω_J) e₂ = inner ℝ u e₂ := by
      rw [inner_sub_left, ho₂, sub_zero]
    rw [hd_ω, hd_1, hd_2] at hd_p
    have hcnsq : norm2 (tangentCoord e₁ e₂ u) ^ 2 = inner ℝ u e₁ ^ 2 + inner ℝ u e₂ ^ 2 := by
      rw [norm2_sq]; rfl
    obtain ⟨hcn_le, hu0, hsq_eq⟩ := sphere_chart_part1_aux hu_p' hd_p hρ0 hρ8
      (norm_nonneg _) hdist (norm2_nonneg _) hcnsq
    have hsqrt_eq : Real.sqrt (1 - norm2 (tangentCoord e₁ e₂ u) ^ 2) = inner ℝ u ω_J := by
      rw [hsq_eq]
      exact Real.sqrt_sq (by linarith)
    refine ⟨hcn_le, hu0, ?_⟩
    rw [hsqrt_eq]
    simpa [tangentCoord] using hu_eq
  refine ⟨fun u hu hd => ⟨(haux u hu hd).1, (haux u hu hd).2.2⟩, ?_⟩
  intro u hu v hv hdu hdv
  obtain ⟨hcu, hu0, _⟩ := haux u hu hdu
  obtain ⟨hcv, hv0, _⟩ := haux v hv hdv
  obtain ⟨_, hu_p⟩ := hexp u
  obtain ⟨_, hv_p⟩ := hexp v
  obtain ⟨_, hd_p⟩ := hexp (u - v)
  rw [unitSphere_norm hu] at hu_p
  rw [unitSphere_norm hv] at hv_p
  have hu_p' : 1 = inner ℝ u ω_J ^ 2 + inner ℝ u e₁ ^ 2 + inner ℝ u e₂ ^ 2 := by
    simpa using hu_p
  have hv_p' : 1 = inner ℝ v ω_J ^ 2 + inner ℝ v e₁ ^ 2 + inner ℝ v e₂ ^ 2 := by
    simpa using hv_p
  have hd_p' : ‖u - v‖ ^ 2 =
      (inner ℝ u ω_J - inner ℝ v ω_J) ^ 2 +
      (inner ℝ u e₁ - inner ℝ v e₁) ^ 2 +
      (inner ℝ u e₂ - inner ℝ v e₂) ^ 2 := by
    simpa [inner_sub_left] using hd_p
  have hcu12 : inner ℝ u e₁ ^ 2 + inner ℝ u e₂ ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by
    have hle : norm2 (tangentCoord e₁ e₂ u) ≤ 1 / 4 := le_trans hcu (by linarith)
    have hsq := pow_le_pow_left₀ (norm2_nonneg _) hle 2
    rw [norm2_sq] at hsq
    exact hsq
  have hcv12 : inner ℝ v e₁ ^ 2 + inner ℝ v e₂ ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by
    have hle : norm2 (tangentCoord e₁ e₂ v) ≤ 1 / 4 := le_trans hcv (by linarith)
    have hsq := pow_le_pow_left₀ (norm2_nonneg _) hle 2
    rw [norm2_sq] at hsq
    exact hsq
  refine sphere_chart_bilip_aux hu_p' hv_p' hu0 hv0 hcu12 hcv12 hd_p' (norm_nonneg _)
    (norm2_nonneg _) ?_
  rw [norm2_sq]
  rfl

/-! ### Subcap spherical measure lower bound and Markov point selection -/

/-- Orthogonal invariance of spherical cap measures on `𝕊²`: any two open caps of the same
radius `r` have identical `(volume : Measure (Space 3)).toSphere` measure. -/
private lemma toSphere_cap_measure_eq
    (ω₁ ω₂ : Space 3) (hω₁ : ω₁ ∈ unitSphere 3) (hω₂ : ω₂ ∈ unitSphere 3) (r : ℝ) :
    (volume : Measure (Space 3)).toSphere
      {ω : Metric.sphere (0 : Space 3) 1 | ‖(ω : Space 3) - ω₁‖ < r} =
    (volume : Measure (Space 3)).toSphere
      {ω : Metric.sphere (0 : Space 3) 1 | ‖(ω : Space 3) - ω₂‖ < r} := by
  obtain ⟨e₁, e₂, he₁, he₂, ho₁, ho₂, ho₁₂⟩ := exists_orthonormal_tangent_frame ω₁ hω₁
  obtain ⟨f₁, f₂, hf₁, hf₂, hfo₁, hfo₂, hfo₁₂⟩ := exists_orthonormal_tangent_frame ω₂ hω₂
  have hω₁_n : ‖ω₁‖ = 1 := unitSphere_norm hω₁
  have hω₂_n : ‖ω₂‖ = 1 := unitSphere_norm hω₂
  have h11 : inner ℝ ω₁ ω₁ = 1 := by rw [real_inner_self_eq_norm_sq, hω₁_n]; norm_num
  have he11 : inner ℝ e₁ e₁ = 1 := by rw [real_inner_self_eq_norm_sq, he₁]; norm_num
  have he22 : inner ℝ e₂ e₂ = 1 := by rw [real_inner_self_eq_norm_sq, he₂]; norm_num
  have h22 : inner ℝ ω₂ ω₂ = 1 := by rw [real_inner_self_eq_norm_sq, hω₂_n]; norm_num
  have hf11 : inner ℝ f₁ f₁ = 1 := by rw [real_inner_self_eq_norm_sq, hf₁]; norm_num
  have hf22 : inner ℝ f₂ f₂ = 1 := by rw [real_inner_self_eq_norm_sq, hf₂]; norm_num
  have ho₁' : inner ℝ e₁ ω₁ = 0 := by rw [real_inner_comm]; exact ho₁
  have ho₂' : inner ℝ e₂ ω₁ = 0 := by rw [real_inner_comm]; exact ho₂
  have ho₁₂' : inner ℝ e₂ e₁ = 0 := by rw [real_inner_comm]; exact ho₁₂
  have hfo₁' : inner ℝ f₁ ω₂ = 0 := by rw [real_inner_comm]; exact hfo₁
  have hfo₂' : inner ℝ f₂ ω₂ = 0 := by rw [real_inner_comm]; exact hfo₂
  have hfo₁₂' : inner ℝ f₂ f₁ = 0 := by rw [real_inner_comm]; exact hfo₁₂
  let fwd : Space 3 → Space 3 := fun x =>
    inner ℝ x ω₁ • ω₂ + inner ℝ x e₁ • f₁ + inner ℝ x e₂ • f₂
  let bwd : Space 3 → Space 3 := fun y =>
    inner ℝ y ω₂ • ω₁ + inner ℝ y f₁ • e₁ + inner ℝ y f₂ • e₂
  have hfwd_norm : ∀ x : Space 3, ‖fwd x‖ = ‖x‖ := by
    intro x
    have hsq : ‖fwd x‖ ^ 2 = ‖x‖ ^ 2 := by
      have h1 := (orthonormal_frame_expand_space3 ω₁ e₁ e₂ hω₁_n he₁ he₂ ho₁ ho₂ ho₁₂ x).2
      rw [← real_inner_self_eq_norm_sq (fwd x)]
      dsimp only [fwd]
      simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        conj_trivial, h22, hf11, hf22, hfo₁, hfo₂, hfo₁₂, hfo₁', hfo₂', hfo₁₂',
        mul_zero, mul_one, add_zero, zero_add]
      linarith
    nlinarith [norm_nonneg (fwd x), norm_nonneg x]
  have hleft : ∀ x : Space 3, bwd (fwd x) = x := by
    intro x
    dsimp only [bwd, fwd]
    simp only [inner_add_left, inner_smul_left, conj_trivial,
      h22, hf11, hf22, hfo₁, hfo₂, hfo₁₂, hfo₁', hfo₂', hfo₁₂',
      mul_zero, mul_one, add_zero, zero_add]
    exact (orthonormal_frame_expand_space3 ω₁ e₁ e₂ hω₁_n he₁ he₂ ho₁ ho₂ ho₁₂ x).1
  have hright : ∀ y : Space 3, fwd (bwd y) = y := by
    intro y
    dsimp only [fwd, bwd]
    simp only [inner_add_left, inner_smul_left, conj_trivial,
      h11, he11, he22, ho₁, ho₂, ho₁₂, ho₁', ho₂', ho₁₂',
      mul_zero, mul_one, add_zero, zero_add]
    exact (orthonormal_frame_expand_space3 ω₂ f₁ f₂ hω₂_n hf₁ hf₂ hfo₁ hfo₂ hfo₁₂ y).1
  let e : Space 3 ≃ₗᵢ[ℝ] Space 3 :=
    { toFun := fwd
      invFun := bwd
      left_inv := hleft
      right_inv := hright
      map_add' := fun x y => by
        dsimp only [fwd]
        simp only [inner_add_left, add_smul]
        abel
      map_smul' := fun c x => by
        dsimp only [fwd]
        simp only [RingHom.id_apply, real_inner_smul_left, smul_add, smul_smul]
      norm_map' := hfwd_norm }
  have he_ω₁ : e ω₁ = ω₂ := by
    change fwd ω₁ = ω₂
    dsimp only [fwd]
    rw [h11, ho₁, ho₂]
    simp
  let s₁ : Set (Metric.sphere (0 : Space 3) 1) := {ω | ‖(ω : Space 3) - ω₁‖ < r}
  let s₂ : Set (Metric.sphere (0 : Space 3) 1) := {ω | ‖(ω : Space 3) - ω₂‖ < r}
  have hs₁ : MeasurableSet s₁ :=
    (isOpen_lt ((continuous_subtype_val.sub continuous_const).norm) continuous_const).measurableSet
  have hs₂ : MeasurableSet s₂ :=
    (isOpen_lt ((continuous_subtype_val.sub continuous_const).norm) continuous_const).measurableSet
  rw [(volume : Measure (Space 3)).toSphere_apply' hs₁,
      (volume : Measure (Space 3)).toSphere_apply' hs₂]
  congr 1
  have hpre : e.symm ⁻¹' (Ioo (0 : ℝ) 1 • (Subtype.val '' s₁)) =
      Ioo (0 : ℝ) 1 • (Subtype.val '' s₂) := by
    ext y
    simp only [Set.mem_preimage, Set.mem_smul, Set.mem_image, Set.mem_Ioo, Subtype.exists]
    constructor
    · rintro ⟨t, ht, u, ⟨v, hv, hv_s₁, rfl⟩, htu⟩
      have hnv : ‖e v‖ = 1 := by
        rw [e.norm_map]
        simpa [Metric.mem_sphere, dist_zero_right] using hv
      refine ⟨t, ht, e v, ⟨e v, ?_, ?_, rfl⟩, ?_⟩
      · simpa [Metric.mem_sphere, dist_zero_right] using hnv
      · change ‖e v - ω₂‖ < r
        rw [← he_ω₁, ← map_sub, e.norm_map]
        exact hv_s₁
      · have := congrArg e htu
        simpa [map_smul] using this
    · rintro ⟨t, ht, u, ⟨v, hv, hv_s₂, rfl⟩, htu⟩
      have hnv : ‖e.symm v‖ = 1 := by
        rw [e.symm.norm_map]
        simpa [Metric.mem_sphere, dist_zero_right] using hv
      refine ⟨t, ht, e.symm v, ⟨e.symm v, ?_, ?_, rfl⟩, ?_⟩
      · simpa [Metric.mem_sphere, dist_zero_right] using hnv
      · change ‖e.symm v - ω₁‖ < r
        have h1 : e.symm ω₂ = ω₁ := by rw [← he_ω₁, e.symm_apply_apply]
        rw [← h1, ← map_sub, e.symm.norm_map]
        exact hv_s₂
      · rw [← htu, map_smul]
  rw [← hpre]
  exact ((LinearIsometryEquiv.measurePreserving e.symm).measure_preimage_emb
    e.symm.toHomeomorph.measurableEmbedding _).symm

/-- Uniform `c * r²` lower bound on the spherical surface measure `(volume).toSphere` of any
spherical cap `{ω ∈ 𝕊² : ‖(ω : Space 3) - ω₀‖ < r}` for `ω₀ ∈ 𝕊²` and `0 < r ≤ 1`,
proved by orthogonal invariance (`toSphere_cap_measure_eq`) plus finite covering by a maximal
`(r/2)`-separated net (`exists_maximal_separated_unitSphere`, `lem_5_2_spherical_cap_count`). -/
private lemma toSphere_cap_measure_ge :
    ∃ c_sph : ℝ, 0 < c_sph ∧
      ∀ (ω₀ : Space 3), ω₀ ∈ unitSphere 3 →
        ∀ (r : ℝ), 0 < r → r ≤ 1 →
          ENNReal.ofReal (c_sph * r ^ 2) ≤
            (volume : Measure (Space 3)).toSphere
              {ω : Metric.sphere (0 : Space 3) 1 | ‖(ω : Space 3) - ω₀‖ < r} := by
  let μs : Measure (Metric.sphere (0 : Space 3) 1) := (volume : Measure (Space 3)).toSphere
  obtain ⟨C_cap, hCcap, hcap⟩ := lem_5_2_spherical_cap_count 1 zero_lt_one
  have huniv_pos : 0 < μs Set.univ := by
    rw [Measure.toSphere_apply_univ]
    have hdim : (0 : ENNReal) < (Module.finrank ℝ (Space 3) : ENNReal) := by
      simp [Module.finrank_pos]
    have hball : (0 : ENNReal) < volume (Metric.ball (0 : Space 3) 1) :=
      Metric.measure_ball_pos volume 0 zero_lt_one
    exact ENNReal.mul_pos hdim.ne' hball.ne'
  have huniv_lt : μs Set.univ < ⊤ := MeasureTheory.measure_lt_top μs Set.univ
  have hv_pos : 0 < (μs Set.univ).toReal :=
    ENNReal.toReal_pos huniv_pos.ne' huniv_lt.ne
  let c_sph : ℝ := (μs Set.univ).toReal / (16 * C_cap)
  have hc_sph : 0 < c_sph := by positivity
  refine ⟨c_sph, hc_sph, ?_⟩
  intro ω₀ hω₀ r hr0 hr1
  obtain ⟨Net, hNet_sph, hNet_sep, hNet_cov⟩ :=
    exists_maximal_separated_unitSphere (r / 2) (by linarith) (by linarith)
  -- Covering of `𝕊²` by `r`-caps centered at `Net`
  have hcov_set : (Set.univ : Set (Metric.sphere (0 : Space 3) 1)) ⊆
      ⋃ θ ∈ (Net : Set (Space 3)),
        {ω : Metric.sphere (0 : Space 3) 1 | ‖(ω : Space 3) - θ‖ < r} := by
    intro ω _
    have hω_u : (ω : Space 3) ∈ unitSphere 3 := ω.2
    obtain ⟨θ, hθNet, hθd⟩ := hNet_cov (ω : Space 3) hω_u
    refine Set.mem_biUnion hθNet ?_
    change ‖(ω : Space 3) - θ‖ < r
    linarith
  have hmeas_le : μs Set.univ ≤
      (Net.card : ENNReal) * μs {ω : Metric.sphere (0 : Space 3) 1 | ‖(ω : Space 3) - ω₀‖ < r} := by
    calc
      μs Set.univ ≤ μs (⋃ θ ∈ (Net : Set (Space 3)),
          {ω : Metric.sphere (0 : Space 3) 1 | ‖(ω : Space 3) - θ‖ < r}) := measure_mono hcov_set
      _ ≤ ∑ θ ∈ Net, μs {ω : Metric.sphere (0 : Space 3) 1 | ‖(ω : Space 3) - θ‖ < r} :=
          measure_biUnion_finset_le Net _
      _ = ∑ _θ ∈ Net, μs {ω : Metric.sphere (0 : Space 3) 1 | ‖(ω : Space 3) - ω₀‖ < r} := by
          refine Finset.sum_congr rfl fun θ hθ => ?_
          exact toSphere_cap_measure_eq θ ω₀ (hNet_sph θ hθ) hω₀ r
      _ = (Net.card : ENNReal) *
            μs {ω : Metric.sphere (0 : Space 3) 1 | ‖(ω : Space 3) - ω₀‖ < r} := by
          simp [Finset.sum_const, nsmul_eq_mul]
  -- Upper bound on `Net.card` via Lemma 5.2
  have hNet_card : (Net.card : ℝ) ≤ 16 * C_cap / r ^ 2 := by
    have hA : 2 ≤ 2 / r := by
      rw [le_div_iff₀ hr0]
      linarith
    have hNet_sep' : IsSeparated (1 / (2 / r)) Net := by
      have : 1 / (2 / r) = r / 2 := by field_simp
      rw [this]
      exact hNet_sep
    have hr2 : 1 / (2 / r) ≤ (2 : ℝ) := by
      have : 1 / (2 / r) = r / 2 := by field_simp
      rw [this]
      linarith
    have hcap_b := hcap (2 / r) hA Net hNet_sph hNet_sep' ω₀ hω₀ 2 hr2
    have hfilt_eq : Net.filter (fun ω => ‖ω - ω₀‖ ≤ 2) = Net := by
      rw [Finset.filter_eq_self]
      intro ω hω
      exact norm_sub_unitSphere_le_two (hNet_sph ω hω) hω₀
    rw [hfilt_eq] at hcap_b
    calc
      (Net.card : ℝ) ≤ C_cap * 2 ^ 2 * (2 / r) ^ 2 := hcap_b
      _ = 16 * C_cap / r ^ 2 := by field_simp; ring
  have hcap_lt : μs {ω : Metric.sphere (0 : Space 3) 1 | ‖(ω : Space 3) - ω₀‖ < r} < ⊤ :=
    MeasureTheory.measure_lt_top μs _
  have hreal : (μs Set.univ).toReal ≤
      (Net.card : ℝ) * (μs {ω : Metric.sphere (0 : Space 3) 1 | ‖(ω : Space 3) - ω₀‖ < r}).toReal := by
    have h1 := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hcap_lt.ne) hmeas_le
    rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast] at h1
  have hcap_ge_real : c_sph * r ^ 2 ≤
      (μs {ω : Metric.sphere (0 : Space 3) 1 | ‖(ω : Space 3) - ω₀‖ < r}).toReal := by
    have h2 : (μs Set.univ).toReal ≤
        (16 * C_cap / r ^ 2) *
          (μs {ω : Metric.sphere (0 : Space 3) 1 | ‖(ω : Space 3) - ω₀‖ < r}).toReal :=
      le_trans hreal (mul_le_mul_of_nonneg_right hNet_card ENNReal.toReal_nonneg)
    have h16_pos : 0 < 16 * C_cap := by positivity
    have hr2_pos : 0 < r ^ 2 := by positivity
    dsimp only [c_sph]
    rw [div_mul_eq_mul_div, div_le_iff₀ h16_pos]
    have h3 : (μs Set.univ).toReal * r ^ 2 ≤
        16 * C_cap * (μs {ω : Metric.sphere (0 : Space 3) 1 | ‖(ω : Space 3) - ω₀‖ < r}).toReal := by
      have hmul := mul_le_mul_of_nonneg_right h2 (le_of_lt hr2_pos)
      have hsimp : (16 * C_cap / r ^ 2) *
          (μs {ω : Metric.sphere (0 : Space 3) 1 | ‖(ω : Space 3) - ω₀‖ < r}).toReal * r ^ 2 =
          16 * C_cap * (μs {ω : Metric.sphere (0 : Space 3) 1 | ‖(ω : Space 3) - ω₀‖ < r}).toReal := by
        field_simp [ne_of_gt hr2_pos]
      linarith
    linarith
  calc
    ENNReal.ofReal (c_sph * r ^ 2)
      ≤ ENNReal.ofReal (μs {ω : Metric.sphere (0 : Space 3) 1 | ‖(ω : Space 3) - ω₀‖ < r}).toReal :=
        ENNReal.ofReal_le_ofReal hcap_ge_real
    _ = μs {ω : Metric.sphere (0 : Space 3) 1 | ‖(ω : Space 3) - ω₀‖ < r} :=
        ENNReal.ofReal_toReal hcap_lt.ne

/-- Simultaneous Markov choice of centers `ω_J ∈ J₄(ω_J⁰)` across a `ρ/2`-separated net `Net`
controlling bad `(Q, ω_J⁰)` pairs for two scales `h₀, h₁`. -/
private lemma exists_good_cap_centers
    (hMult : AvgProjMult3D)
    (C C' : ℝ) (hC : 1 ≤ C) (hC' : C ≤ C') :
    ∃ C_bad : ℝ, 0 < C_bad ∧
      ∀ (T h₀ h₁ : ℝ) (X : Finset (Param 3)) (Net : Finset (Space 3)),
        let ρ : ℝ := T ^ (-(1 : ℝ) / 3)
        let β : ℝ := (1 : ℝ) / 10
        16 ≤ T →
        0 < ρ → ρ ≤ 1 / 8 →
        1 ≤ h₀ → h₀ ≤ T →
        1 ≤ h₁ → h₁ ≤ T →
        (∀ Q ∈ X, Q ∈ paramBall 0 (C * T)) →
        FrostmanBallBound (C * T ^ ((1 : ℝ) / 100)) (C' * T) X →
        (∀ ω₀ ∈ Net, ω₀ ∈ unitSphere 3) →
        IsSeparated (ρ / 2) Net →
        ∃ center : Space 3 → Space 3,
          (∀ ω₀ ∈ Net, center ω₀ ∈ unitSphere 3 ∧ ‖center ω₀ - ω₀‖ < ρ / 4) ∧
          (((X ×ˢ Net).filter (fun p =>
              T ^ β * h₀ < (projMult X h₀ p.1 (center p.2) : ℝ) ∨
              T ^ β * h₁ < (projMult X h₁ p.1 (center p.2) : ℝ))).card : ℝ) ≤
            C_bad * ρ ^ (-2 : ℝ) * T ^ (-(1 : ℝ) / 25) * (X.card : ℝ) := by
  obtain ⟨c_sph, hc_sph, hcap_meas⟩ := toSphere_cap_measure_ge
  obtain ⟨C_mult, hCmult, hmult_est⟩ := hMult C C' ((1 : ℝ) / 500) hC hC' (by norm_num)
  let C_bad : ℝ := 64 * C_mult / c_sph
  have hCbad : 0 < C_bad := by positivity
  refine ⟨C_bad, hCbad, ?_⟩
  intro T h₀ h₁ X Net ρ β hT16 hρ0 hρ8 hh₀_1 hh₀_T hh₁_1 hh₁_T hXball hXfrost hNet_sph hNet_sep
  let μs : Measure (Metric.sphere (0 : Space 3) 1) := (volume : Measure (Space 3)).toSphere
  have hT_pos : 0 < T := by linarith
  have hTβ_pos : 0 < T ^ β := Real.rpow_pos_of_pos hT_pos β
  have hh₀_pos : 0 < h₀ := by linarith
  have hh₁_pos : 0 < h₁ := by linarith
  let a₀ : ℝ := Real.sqrt (T ^ β * h₀)
  let a₁ : ℝ := Real.sqrt (T ^ β * h₁)
  have ha₀_pos : 0 < a₀ := Real.sqrt_pos.mpr (by positivity)
  have ha₁_pos : 0 < a₁ := Real.sqrt_pos.mpr (by positivity)
  let f₀ : Metric.sphere (0 : Space 3) 1 → ℝ := fun ω =>
    ∑ Q ∈ X, Real.sqrt (projMult X h₀ Q (ω : Space 3) : ℝ)
  let f₁ : Metric.sphere (0 : Space 3) 1 → ℝ := fun ω =>
    ∑ Q ∈ X, Real.sqrt (projMult X h₁ Q (ω : Space 3) : ℝ)
  let F : Metric.sphere (0 : Space 3) 1 → ℝ := fun ω => f₀ ω / a₀ + f₁ ω / a₁
  have hF_nn : ∀ ω, 0 ≤ F ω := fun ω => by
    dsimp only [F, f₀, f₁]
    refine add_nonneg (div_nonneg (Finset.sum_nonneg fun Q _ => Real.sqrt_nonneg _) (le_of_lt ha₀_pos))
      (div_nonneg (Finset.sum_nonneg fun Q _ => Real.sqrt_nonneg _) (le_of_lt ha₁_pos))
  -- Measurability & integrability of `f₀`, `f₁`, `F` on `𝕊²`
  have hproj_meas : ∀ (h : ℝ) (Q : Param 3),
      Measurable (fun ω : Metric.sphere (0 : Space 3) 1 =>
        Real.sqrt (projMult X h Q (ω : Space 3) : ℝ)) := by
    intro h Q
    refine Real.continuous_sqrt.measurable.comp ?_
    have heq : (fun ω : Metric.sphere (0 : Space 3) 1 => (projMult X h Q (ω : Space 3) : ℝ)) =
        fun (ω : Metric.sphere (0 : Space 3) 1) =>
          ∑ Q' ∈ X, if |piProj (ω : Space 3) (Q' - Q)| ≤ h then (1 : ℝ) else 0 := by
      ext ω
      simp [projMult, Finset.sum_boole]
    rw [heq]
    refine Finset.measurable_sum X fun Q' _ => ?_
    have hcont : Continuous (fun ω : Metric.sphere (0 : Space 3) 1 =>
        |piProj (ω : Space 3) (Q' - Q)|) := by
      have h1 : Continuous (fun ω : Metric.sphere (0 : Space 3) 1 =>
          inner ℝ (Q' - Q).1 (ω : Space 3)) :=
        continuous_const.inner continuous_subtype_val
      have h2 : Continuous (fun ω : Metric.sphere (0 : Space 3) 1 =>
          (Q' - Q).2 + inner ℝ (Q' - Q).1 (ω : Space 3)) :=
        continuous_const.add h1
      simpa [piProj] using h2.abs
    exact Measurable.ite (isClosed_le hcont continuous_const).measurableSet
      measurable_const measurable_const
  have hf₀_int : Integrable f₀ μs := by
    refine Integrable.mono' (integrable_const ((X.card : ℝ) * Real.sqrt (X.card : ℝ)))
      (Finset.measurable_sum X fun Q _ => hproj_meas h₀ Q).aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall fun ω => ?_
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun Q _ => Real.sqrt_nonneg _)]
    calc
      ∑ Q ∈ X, Real.sqrt (projMult X h₀ Q (ω : Space 3) : ℝ)
        ≤ ∑ _Q ∈ X, Real.sqrt (X.card : ℝ) := by
          refine Finset.sum_le_sum fun Q _ => Real.sqrt_le_sqrt ?_
          exact_mod_cast Finset.card_filter_le X _
      _ = (X.card : ℝ) * Real.sqrt (X.card : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul]
  have hf₁_int : Integrable f₁ μs := by
    refine Integrable.mono' (integrable_const ((X.card : ℝ) * Real.sqrt (X.card : ℝ)))
      (Finset.measurable_sum X fun Q _ => hproj_meas h₁ Q).aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall fun ω => ?_
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun Q _ => Real.sqrt_nonneg _)]
    calc
      ∑ Q ∈ X, Real.sqrt (projMult X h₁ Q (ω : Space 3) : ℝ)
        ≤ ∑ _Q ∈ X, Real.sqrt (X.card : ℝ) := by
          refine Finset.sum_le_sum fun Q _ => Real.sqrt_le_sqrt ?_
          exact_mod_cast Finset.card_filter_le X _
      _ = (X.card : ℝ) * Real.sqrt (X.card : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul]
  have hF_int : Integrable F μs := (hf₀_int.div_const a₀).add (hf₁_int.div_const a₁)
  -- Subcaps `U ω₀ = {ω ∈ 𝕊² : ‖ω - ω₀‖ < ρ / 4}`
  let U : Space 3 → Set (Metric.sphere (0 : Space 3) 1) := fun ω₀ =>
    {ω : Metric.sphere (0 : Space 3) 1 | ‖(ω : Space 3) - ω₀‖ < ρ / 4}
  have hU_meas : ∀ ω₀, MeasurableSet (U ω₀) := fun ω₀ =>
    (isOpen_lt ((continuous_subtype_val.sub continuous_const).norm) continuous_const).measurableSet
  have hU_ge : ∀ ω₀ ∈ Net, c_sph * (ρ / 4) ^ 2 ≤ μs.real (U ω₀) := by
    intro ω₀ hω₀
    have h1 := hcap_meas ω₀ (hNet_sph ω₀ hω₀) (ρ / 4) (by linarith) (by linarith)
    have hlt : μs (U ω₀) < ⊤ := MeasureTheory.measure_lt_top μs _
    have h2 := ENNReal.toReal_mono hlt.ne h1
    rwa [ENNReal.toReal_ofReal (by positivity)] at h2
  have hU_pos : ∀ ω₀ ∈ Net, 0 < μs.real (U ω₀) := fun ω₀ hω₀ =>
    lt_of_lt_of_le (by positivity) (hU_ge ω₀ hω₀)
  -- Mean-value selection on each subcap `U ω₀`
  have hpick : ∀ ω₀ ∈ Net, ∃ ω : Metric.sphere (0 : Space 3) 1,
      ω ∈ U ω₀ ∧ F ω ≤ 2 * (∫ x in U ω₀, F x ∂μs) / μs.real (U ω₀) := by
    intro ω₀ hω₀
    have hμ_pos : 0 < μs.real (U ω₀) := hU_pos ω₀ hω₀
    have hμ_ne : μs (U ω₀) ≠ 0 := by
      intro h0
      have : μs.real (U ω₀) = 0 := by simp [Measure.real, h0]
      linarith
    have hint_nn : 0 ≤ ∫ x in U ω₀, F x ∂μs :=
      MeasureTheory.setIntegral_nonneg (hU_meas ω₀) fun x _ => hF_nn x
    by_cases hI0 : ∫ x in U ω₀, F x ∂μs = 0
    · have hae : ∀ᵐ x ∂(μs.restrict (U ω₀)), F x = 0 :=
        (MeasureTheory.integral_eq_zero_iff_of_nonneg (fun x => hF_nn x)
          hF_int.integrableOn).mp hI0
      have hne_zero : μs.restrict (U ω₀) ≠ 0 := by
        intro h0
        apply hμ_ne
        have := congrArg (fun m : Measure (Metric.sphere (0 : Space 3) 1) => m Set.univ) h0
        simpa [Measure.restrict_apply_univ] using this
      have hae_both : ∀ᵐ x ∂(μs.restrict (U ω₀)), x ∈ U ω₀ ∧ F x = 0 :=
        (MeasureTheory.ae_restrict_mem (hU_meas ω₀)).and hae
      have : NeZero (μs.restrict (U ω₀)) := ⟨hne_zero⟩
      obtain ⟨ω, hωU, hF0⟩ := hae_both.exists
      refine ⟨ω, hωU, ?_⟩
      rw [hF0, hI0]
      simp
    · have hI_pos : 0 < ∫ x in U ω₀, F x ∂μs := lt_of_le_of_ne hint_nn (Ne.symm hI0)
      by_contra hnot
      push Not at hnot
      let c_val : ℝ := 2 * (∫ x in U ω₀, F x ∂μs) / μs.real (U ω₀)
      have hle : ∫ _x in U ω₀, c_val ∂μs ≤ ∫ x in U ω₀, F x ∂μs :=
        MeasureTheory.setIntegral_mono_on (integrableOn_const (MeasureTheory.measure_lt_top μs _).ne)
          hF_int.integrableOn (hU_meas ω₀) fun x hx => le_of_lt (hnot x hx)
      rw [MeasureTheory.setIntegral_const, smul_eq_mul] at hle
      have hprod : μs.real (U ω₀) * c_val = 2 * ∫ x in U ω₀, F x ∂μs := by
        dsimp only [c_val]
        field_simp [ne_of_gt hμ_pos]
      linarith
  choose pick_s hpick_s using hpick
  let center : Space 3 → Space 3 := fun ω₀ =>
    if h : ω₀ ∈ Net then (pick_s ω₀ h : Space 3) else ω₀
  refine ⟨center, ?_, ?_⟩
  · intro ω₀ hω₀
    simp only [center, dif_pos hω₀]
    exact ⟨(pick_s ω₀ hω₀).2, (hpick_s ω₀ hω₀).1⟩
  · -- Pairwise disjointness of `U ω₀` for `ω₀ ∈ Net`
    have hdisj : Set.PairwiseDisjoint (Net : Set (Space 3)) U := by
      intro ω₁ hω₁ ω₂ hω₂ hne
      rw [Function.onFun, Set.disjoint_left]
      intro ω h1 h2
      have hsep := hNet_sep ω₁ hω₁ ω₂ hω₂ hne
      have htri : ‖ω₁ - ω₂‖ ≤ ‖(ω : Space 3) - ω₁‖ + ‖(ω : Space 3) - ω₂‖ := by
        calc
          ‖ω₁ - ω₂‖ = ‖(ω₁ - (ω : Space 3)) + ((ω : Space 3) - ω₂)‖ := by abel_nf
          _ ≤ ‖ω₁ - (ω : Space 3)‖ + ‖(ω : Space 3) - ω₂‖ := norm_add_le _ _
          _ = ‖(ω : Space 3) - ω₁‖ + ‖(ω : Space 3) - ω₂‖ := by rw [norm_sub_rev]
      have hd1 : ‖(ω : Space 3) - ω₁‖ < ρ / 4 := h1
      have hd2 : ‖(ω : Space 3) - ω₂‖ < ρ / 4 := h2
      linarith
    -- Every bad pair `(Q, ω₀)` contributes `> 1` to `F (pick_s ω₀ hω₀)`
    have hbad_le_sum :
        (((X ×ˢ Net).filter (fun p =>
            T ^ β * h₀ < (projMult X h₀ p.1 (center p.2) : ℝ) ∨
            T ^ β * h₁ < (projMult X h₁ p.1 (center p.2) : ℝ))).card : ℝ) ≤
        ∑ ω₀ ∈ Net, (if h : ω₀ ∈ Net then F (pick_s ω₀ h) else 0) := by
      have hbad_eq :
          (((X ×ˢ Net).filter (fun p =>
              T ^ β * h₀ < (projMult X h₀ p.1 (center p.2) : ℝ) ∨
              T ^ β * h₁ < (projMult X h₁ p.1 (center p.2) : ℝ))).card : ℝ) =
          ∑ ω₀ ∈ Net, ((X.filter (fun Q =>
              T ^ β * h₀ < (projMult X h₀ Q (center ω₀) : ℝ) ∨
              T ^ β * h₁ < (projMult X h₁ Q (center ω₀) : ℝ))).card : ℝ) := by
        have hnat : ((X ×ˢ Net).filter (fun p =>
              T ^ β * h₀ < (projMult X h₀ p.1 (center p.2) : ℝ) ∨
              T ^ β * h₁ < (projMult X h₁ p.1 (center p.2) : ℝ))).card =
            ∑ ω₀ ∈ Net, (X.filter (fun Q =>
              T ^ β * h₀ < (projMult X h₀ Q (center ω₀) : ℝ) ∨
              T ^ β * h₁ < (projMult X h₁ Q (center ω₀) : ℝ))).card := by
          rw [Finset.card_filter, Finset.sum_product_right]
          refine Finset.sum_congr rfl fun ω₀ _ => ?_
          rw [Finset.card_filter]
        exact_mod_cast hnat
      rw [hbad_eq]
      refine Finset.sum_le_sum fun ω₀ hω₀ => ?_
      rw [dif_pos hω₀]
      have hF_split : F (pick_s ω₀ hω₀) =
          ∑ Q ∈ X, (Real.sqrt (projMult X h₀ Q (center ω₀) : ℝ) / a₀ +
            Real.sqrt (projMult X h₁ Q (center ω₀) : ℝ) / a₁) := by
        dsimp only [F, f₀, f₁]
        rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun Q _ => ?_
        simp only [center, dif_pos hω₀]
      rw [hF_split]
      have hcard_sum : ((X.filter (fun Q =>
            T ^ β * h₀ < (projMult X h₀ Q (center ω₀) : ℝ) ∨
            T ^ β * h₁ < (projMult X h₁ Q (center ω₀) : ℝ))).card : ℝ) =
          ∑ Q ∈ X, if (T ^ β * h₀ < (projMult X h₀ Q (center ω₀) : ℝ) ∨
            T ^ β * h₁ < (projMult X h₁ Q (center ω₀) : ℝ)) then (1 : ℝ) else 0 := by
        simp [Finset.sum_boole]
      rw [hcard_sum]
      refine Finset.sum_le_sum fun Q _ => ?_
      split_ifs with hbadQ
      · rcases hbadQ with h0 | h1
        · have hge1 : 1 ≤ Real.sqrt (projMult X h₀ Q (center ω₀) : ℝ) / a₀ := by
            rw [one_le_div ha₀_pos]
            exact Real.sqrt_le_sqrt (le_of_lt h0)
          have hnn1 : 0 ≤ Real.sqrt (projMult X h₁ Q (center ω₀) : ℝ) / a₁ := by positivity
          linarith
        · have hge1 : 1 ≤ Real.sqrt (projMult X h₁ Q (center ω₀) : ℝ) / a₁ := by
            rw [one_le_div ha₁_pos]
            exact Real.sqrt_le_sqrt (le_of_lt h1)
          have hnn0 : 0 ≤ Real.sqrt (projMult X h₀ Q (center ω₀) : ℝ) / a₀ := by positivity
          linarith
      · positivity
    -- Bound the sum of `F (pick_s ω₀ h)` by `∫ F` via disjoint union of subcaps
    have hsum_F_le :
        ∑ ω₀ ∈ Net, (if h : ω₀ ∈ Net then F (pick_s ω₀ h) else 0) ≤
        (2 / (c_sph * (ρ / 4) ^ 2)) * ∫ x, F x ∂μs := by
      have hstep1 : ∑ ω₀ ∈ Net, (if h : ω₀ ∈ Net then F (pick_s ω₀ h) else 0) ≤
          ∑ ω₀ ∈ Net, (2 / (c_sph * (ρ / 4) ^ 2)) * ∫ x in U ω₀, F x ∂μs := by
        refine Finset.sum_le_sum fun ω₀ hω₀ => ?_
        rw [dif_pos hω₀]
        have h1 := (hpick_s ω₀ hω₀).2
        have hint_nn : 0 ≤ ∫ x in U ω₀, F x ∂μs :=
          MeasureTheory.setIntegral_nonneg (hU_meas ω₀) fun x _ => hF_nn x
        have h2 : 2 * (∫ x in U ω₀, F x ∂μs) / μs.real (U ω₀) ≤
            2 * (∫ x in U ω₀, F x ∂μs) / (c_sph * (ρ / 4) ^ 2) :=
          div_le_div_of_nonneg_left (by linarith) (by positivity) (hU_ge ω₀ hω₀)
        calc
          F (pick_s ω₀ hω₀) ≤ 2 * (∫ x in U ω₀, F x ∂μs) / μs.real (U ω₀) := h1
          _ ≤ 2 * (∫ x in U ω₀, F x ∂μs) / (c_sph * (ρ / 4) ^ 2) := h2
          _ = (2 / (c_sph * (ρ / 4) ^ 2)) * ∫ x in U ω₀, F x ∂μs := by ring
      have hstep2 : ∑ ω₀ ∈ Net, ∫ x in U ω₀, F x ∂μs ≤ ∫ x, F x ∂μs := by
        rw [← MeasureTheory.integral_biUnion_finset Net (fun ω₀ _ => hU_meas ω₀) hdisj
          (fun ω₀ _ => hF_int.integrableOn)]
        exact MeasureTheory.setIntegral_le_integral hF_int (Filter.Eventually.of_forall hF_nn)
      calc
        ∑ ω₀ ∈ Net, (if h : ω₀ ∈ Net then F (pick_s ω₀ h) else 0)
          ≤ ∑ ω₀ ∈ Net, (2 / (c_sph * (ρ / 4) ^ 2)) * ∫ x in U ω₀, F x ∂μs := hstep1
        _ = (2 / (c_sph * (ρ / 4) ^ 2)) * ∑ ω₀ ∈ Net, ∫ x in U ω₀, F x ∂μs := by
            rw [Finset.mul_sum]
        _ ≤ (2 / (c_sph * (ρ / 4) ^ 2)) * ∫ x, F x ∂μs :=
            mul_le_mul_of_nonneg_left hstep2 (by positivity)
    -- Apply `hMult` (`AvgProjMult3D`) at `h₀` and `h₁` with `D = T^(1/100)`
    let D : ℝ := T ^ ((1 : ℝ) / 100)
    have hD1 : 1 ≤ D := Real.one_le_rpow (by linarith) (by norm_num)
    have hD_pos : 0 < D := by linarith
    have hm₀ := hmult_est T D h₀ X (by linarith) hD1 hh₀_1 hh₀_T hXball hXfrost
    have hm₁ := hmult_est T D h₁ X (by linarith) hD1 hh₁_1 hh₁_T hXball hXfrost
    have hint_F : ∫ x, F x ∂μs ≤
        2 * C_mult * T ^ (-(1 : ℝ) / 25) * (X.card : ℝ) := by
      have hadd : ∫ x, F x ∂μs = (∫ x, f₀ x ∂μs) / a₀ + (∫ x, f₁ x ∂μs) / a₁ := by
        dsimp only [F]
        rw [MeasureTheory.integral_add (hf₀_int.div_const a₀) (hf₁_int.div_const a₁),
            MeasureTheory.integral_div, MeasureTheory.integral_div]
      rw [hadd]
      have hterm : ∀ h : ℝ, 0 < h →
          C_mult * T ^ ((1 : ℝ) / 500) * (X.card : ℝ) * Real.sqrt (D * h) /
            Real.sqrt (T ^ β * h) ≤
          C_mult * T ^ (-(1 : ℝ) / 25) * (X.card : ℝ) := by
        intro h hh
        have hsqrt_eq : Real.sqrt (D * h) / Real.sqrt (T ^ β * h) =
            T ^ (-(9 : ℝ) / 200) := by
          rw [Real.sqrt_mul (le_of_lt hD_pos), Real.sqrt_mul (le_of_lt hTβ_pos)]
          have hsh : Real.sqrt h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hh)
          rw [mul_div_mul_right _ _ hsh, ← Real.sqrt_div (le_of_lt hD_pos)]
          rw [Real.sqrt_eq_rpow]
          dsimp only [D, β]
          rw [← Real.rpow_sub hT_pos, ← Real.rpow_mul (le_of_lt hT_pos)]
          congr 1; norm_num
        have hmul_eq : C_mult * T ^ ((1 : ℝ) / 500) * (X.card : ℝ) * Real.sqrt (D * h) /
            Real.sqrt (T ^ β * h) =
            C_mult * (T ^ ((1 : ℝ) / 500) * T ^ (-(9 : ℝ) / 200)) * (X.card : ℝ) := by
          rw [mul_div_assoc, hsqrt_eq]; ring
        rw [hmul_eq, ← Real.rpow_add hT_pos]
        have hexp : T ^ ((1 : ℝ) / 500 + -(9 : ℝ) / 200) ≤ T ^ (-(1 : ℝ) / 25) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        gcongr
      have h0 : (∫ x, f₀ x ∂μs) / a₀ ≤ C_mult * T ^ (-(1 : ℝ) / 25) * (X.card : ℝ) :=
        le_trans (div_le_div_of_nonneg_right hm₀ (le_of_lt ha₀_pos)) (hterm h₀ hh₀_pos)
      have h1 : (∫ x, f₁ x ∂μs) / a₁ ≤ C_mult * T ^ (-(1 : ℝ) / 25) * (X.card : ℝ) :=
        le_trans (div_le_div_of_nonneg_right hm₁ (le_of_lt ha₁_pos)) (hterm h₁ hh₁_pos)
      linarith
    -- Combine everything!
    have hρ_inv2 : (1 : ℝ) / (ρ / 4) ^ 2 = 16 * ρ ^ (-2 : ℝ) := by
      have hρ_ne : ρ ≠ 0 := ne_of_gt hρ0
      have hpow : ρ ^ (-2 : ℝ) = (ρ ^ (2 : ℕ))⁻¹ := by
        rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (le_of_lt hρ0),
            Real.rpow_natCast]
      rw [hpow]
      field_simp [hρ_ne]
      ring
    calc
      (((X ×ˢ Net).filter (fun p =>
          T ^ β * h₀ < (projMult X h₀ p.1 (center p.2) : ℝ) ∨
          T ^ β * h₁ < (projMult X h₁ p.1 (center p.2) : ℝ))).card : ℝ)
        ≤ ∑ ω₀ ∈ Net, (if h : ω₀ ∈ Net then F (pick_s ω₀ h) else 0) := hbad_le_sum
      _ ≤ (2 / (c_sph * (ρ / 4) ^ 2)) * ∫ x, F x ∂μs := hsum_F_le
      _ ≤ (2 / (c_sph * (ρ / 4) ^ 2)) * (2 * C_mult * T ^ (-(1 : ℝ) / 25) * (X.card : ℝ)) :=
          mul_le_mul_of_nonneg_left hint_F (by positivity)
      _ = (4 * C_mult / c_sph) * (1 / (ρ / 4) ^ 2) * T ^ (-(1 : ℝ) / 25) * (X.card : ℝ) := by
          ring
      _ = (4 * C_mult / c_sph) * (16 * ρ ^ (-2 : ℝ)) * T ^ (-(1 : ℝ) / 25) * (X.card : ℝ) := by
          rw [hρ_inv2]
      _ = C_bad * ρ ^ (-2 : ℝ) * T ^ (-(1 : ℝ) / 25) * (X.card : ℝ) := by
          dsimp only [C_bad]; ring

/-! ### Planar greedy 3-point triangle lower bound in `B(0, 2ρ) ⊂ ℝ²` -/

/-- Elementary integer-grid packing bound in a rectangle `[x₀, x₁] × [y₀, y₁] ⊂ ℝ²`:
any `δ`-separated finite family in `[x₀, x₁] × [y₀, y₁]` (`δ > 0`) has cardinality at most
`(2 * (x₁ - x₀) / δ + 2) * (2 * (y₁ - y₀) / δ + 2)`. -/
private lemma planar_box_packing_card {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (f : ι → ℝ × ℝ) (δ x₀ x₁ y₀ y₁ : ℝ)
    (hδ : 0 < δ) (hx : x₀ ≤ x₁) (hy : y₀ ≤ y₁)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
      δ ^ 2 ≤ ((f i).1 - (f j).1) ^ 2 + ((f i).2 - (f j).2) ^ 2)
    (hbox : ∀ i ∈ S, x₀ ≤ (f i).1 ∧ (f i).1 ≤ x₁ ∧ y₀ ≤ (f i).2 ∧ (f i).2 ≤ y₁) :
    (S.card : ℝ) ≤ (2 * (x₁ - x₀) / δ + 2) * (2 * (y₁ - y₀) / δ + 2) := by
  let s : ℝ := δ / 2
  have hs : 0 < s := by dsimp [s]; linarith
  let a₁ : ℤ := ⌊x₀ / s⌋
  let b₁ : ℤ := ⌊x₁ / s⌋
  let a₂ : ℤ := ⌊y₀ / s⌋
  let b₂ : ℤ := ⌊y₁ / s⌋
  have hab₁ : a₁ ≤ b₁ := Int.floor_mono (div_le_div_of_nonneg_right hx (le_of_lt hs))
  have hab₂ : a₂ ≤ b₂ := Int.floor_mono (div_le_div_of_nonneg_right hy (le_of_lt hs))
  let M₁ : ℕ := (b₁ - a₁ + 1).toNat
  let M₂ : ℕ := (b₂ - a₂ + 1).toNat
  let g : ι → ℕ × ℕ := fun i =>
    ((⌊(f i).1 / s⌋ - a₁).toNat, (⌊(f i).2 / s⌋ - a₂).toNat)
  have hg_bounds : ∀ i ∈ S,
      a₁ ≤ ⌊(f i).1 / s⌋ ∧ ⌊(f i).1 / s⌋ ≤ b₁ ∧
      a₂ ≤ ⌊(f i).2 / s⌋ ∧ ⌊(f i).2 / s⌋ ≤ b₂ := by
    intro i hi
    obtain ⟨hx0, hx1, hy0, hy1⟩ := hbox i hi
    exact ⟨Int.floor_mono (div_le_div_of_nonneg_right hx0 (le_of_lt hs)),
           Int.floor_mono (div_le_div_of_nonneg_right hx1 (le_of_lt hs)),
           Int.floor_mono (div_le_div_of_nonneg_right hy0 (le_of_lt hs)),
           Int.floor_mono (div_le_div_of_nonneg_right hy1 (le_of_lt hs))⟩
  have hsub : S.image g ⊆ Finset.range M₁ ×ˢ Finset.range M₂ := by
    intro p hp
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨h1, h2, h3, h4⟩ := hg_bounds i hi
    refine Finset.mem_product.mpr ⟨Finset.mem_range.mpr ?_, Finset.mem_range.mpr ?_⟩
    · dsimp [g, M₁]; omega
    · dsimp [g, M₂]; omega
  have hinj : Set.InjOn g (S : Set ι) := by
    intro i hiS j hjS hij_eq
    have hi : i ∈ S := hiS
    have hj : j ∈ S := hjS
    by_contra hij_ne
    obtain ⟨hi1, _, hi3, _⟩ := hg_bounds i hi
    obtain ⟨hj1, _, hj3, _⟩ := hg_bounds j hj
    have heq1_nat : (⌊(f i).1 / s⌋ - a₁).toNat = (⌊(f j).1 / s⌋ - a₁).toNat :=
      congrArg Prod.fst hij_eq
    have heq2_nat : (⌊(f i).2 / s⌋ - a₂).toNat = (⌊(f j).2 / s⌋ - a₂).toNat :=
      congrArg Prod.snd hij_eq
    have hfl1 : ⌊(f i).1 / s⌋ = ⌊(f j).1 / s⌋ := by omega
    have hfl2 : ⌊(f i).2 / s⌋ = ⌊(f j).2 / s⌋ := by omega
    have h1_low_i : (⌊(f i).1 / s⌋ : ℝ) ≤ (f i).1 / s := Int.floor_le _
    have h1_high_i : (f i).1 / s < (⌊(f i).1 / s⌋ : ℝ) + 1 := Int.lt_floor_add_one _
    have h1_low_j : (⌊(f i).1 / s⌋ : ℝ) ≤ (f j).1 / s := by
      rw [hfl1]; exact Int.floor_le _
    have h1_high_j : (f j).1 / s < (⌊(f i).1 / s⌋ : ℝ) + 1 := by
      rw [hfl1]; exact Int.lt_floor_add_one _
    have h2_low_i : (⌊(f i).2 / s⌋ : ℝ) ≤ (f i).2 / s := Int.floor_le _
    have h2_high_i : (f i).2 / s < (⌊(f i).2 / s⌋ : ℝ) + 1 := Int.lt_floor_add_one _
    have h2_low_j : (⌊(f i).2 / s⌋ : ℝ) ≤ (f j).2 / s := by
      rw [hfl2]; exact Int.floor_le _
    have h2_high_j : (f j).2 / s < (⌊(f i).2 / s⌋ : ℝ) + 1 := by
      rw [hfl2]; exact Int.lt_floor_add_one _
    have hd1 : ((f i).1 - (f j).1) / s < 1 ∧ -1 < ((f i).1 - (f j).1) / s := by
      rw [sub_div]
      exact ⟨by linarith, by linarith⟩
    have hd2 : ((f i).2 - (f j).2) / s < 1 ∧ -1 < ((f i).2 - (f j).2) / s := by
      rw [sub_div]
      exact ⟨by linarith, by linarith⟩
    have hsq1 : ((f i).1 - (f j).1) ^ 2 < s ^ 2 := by
      have hlt1 : (f i).1 - (f j).1 < s := (div_lt_one hs).mp hd1.1
      have hgt1 : -s < (f i).1 - (f j).1 := by
        have := (lt_div_iff₀ hs).mp hd1.2
        linarith
      nlinarith
    have hsq2 : ((f i).2 - (f j).2) ^ 2 < s ^ 2 := by
      have hlt2 : (f i).2 - (f j).2 < s := (div_lt_one hs).mp hd2.1
      have hgt2 : -s < (f i).2 - (f j).2 := by
        have := (lt_div_iff₀ hs).mp hd2.2
        linarith
      nlinarith
    have hsep_ij := hsep i hi j hj hij_ne
    have hs_sq : s ^ 2 + s ^ 2 = δ ^ 2 / 2 := by dsimp [s]; ring
    have hδ_sq_pos : 0 < δ ^ 2 := sq_pos_of_pos hδ
    linarith
  have hcard_nat : S.card ≤ M₁ * M₂ := by
    calc
      S.card = (S.image g).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.range M₁ ×ˢ Finset.range M₂).card := Finset.card_le_card hsub
      _ = M₁ * M₂ := by simp [Finset.card_product]
  have hcard_R : (S.card : ℝ) ≤ (M₁ : ℝ) * (M₂ : ℝ) := by
    exact_mod_cast hcard_nat
  have hM₁_le : (M₁ : ℝ) ≤ 2 * (x₁ - x₀) / δ + 2 := by
    have hM₁_int : (M₁ : ℤ) = b₁ - a₁ + 1 := Int.toNat_of_nonneg (by omega)
    have hM₁_R : (M₁ : ℝ) = (b₁ : ℝ) - (a₁ : ℝ) + 1 := by
      have : ((M₁ : ℤ) : ℝ) = (b₁ : ℝ) - (a₁ : ℝ) + 1 := by exact_mod_cast hM₁_int
      simpa using this
    have hb₁_le : (b₁ : ℝ) ≤ x₁ / s := Int.floor_le _
    have ha₁_gt : x₀ / s - 1 < (a₁ : ℝ) := by
      have := Int.lt_floor_add_one (x₀ / s)
      linarith
    have hquot : (x₁ - x₀) / s = 2 * (x₁ - x₀) / δ := by
      dsimp [s]
      have hδ_ne : δ ≠ 0 := ne_of_gt hδ
      field_simp [hδ_ne]
    rw [hM₁_R]
    have : x₁ / s - x₀ / s = (x₁ - x₀) / s := by ring
    linarith
  have hM₂_le : (M₂ : ℝ) ≤ 2 * (y₁ - y₀) / δ + 2 := by
    have hM₂_int : (M₂ : ℤ) = b₂ - a₂ + 1 := Int.toNat_of_nonneg (by omega)
    have hM₂_R : (M₂ : ℝ) = (b₂ : ℝ) - (a₂ : ℝ) + 1 := by
      have : ((M₂ : ℤ) : ℝ) = (b₂ : ℝ) - (a₂ : ℝ) + 1 := by exact_mod_cast hM₂_int
      simpa using this
    have hb₂_le : (b₂ : ℝ) ≤ y₁ / s := Int.floor_le _
    have ha₂_gt : y₀ / s - 1 < (a₂ : ℝ) := by
      have := Int.lt_floor_add_one (y₀ / s)
      linarith
    have hquot : (y₁ - y₀) / s = 2 * (y₁ - y₀) / δ := by
      dsimp [s]
      have hδ_ne : δ ≠ 0 := ne_of_gt hδ
      field_simp [hδ_ne]
    rw [hM₂_R]
    have : y₁ / s - y₀ / s = (y₁ - y₀) / s := by ring
    linarith
  have hR2_nn : 0 ≤ 2 * (y₁ - y₀) / δ + 2 := by
    have : 0 ≤ y₁ - y₀ := sub_nonneg.mpr hy
    positivity
  exact le_trans hcard_R (mul_le_mul hM₁_le hM₂_le (Nat.cast_nonneg _) (le_trans (Nat.cast_nonneg _) hM₁_le))

/-- Planar 3-point greedy triangle count: if `W` is a finite index set mapped into
`B(0, 2ρ) ⊂ ℝ²` (`0 < ρ ≤ 1`, `1 / A ≤ ρ`) such that the images `u i` (`i ∈ W`) are
`(c₄ / A)`-separated (`c₄ > 0`, `A ≥ 2`) and `(W.card : ℝ) ≥ C_K * ρ * A` for large enough
`C_K`, then at least `c_tri * (W.card : ℝ) ^ 3` ordered triples `(i₁, i₂, i₃) ∈ W ×ˢ (W ×ˢ W)`
form triangles of area `|detTri (u i₁) (u i₂) (u i₃)| / 2 ≥ c_area * (ρ * A) ^ (1/2) / A ^ 2`. -/
private lemma planar_greedy_triangles (c₄ : ℝ) (hc₄ : 0 < c₄) :
    ∃ (C_K c_area c_tri : ℝ), 1 ≤ C_K ∧ 0 < c_area ∧ 0 < c_tri ∧
      ∀ {ι : Type*} [DecidableEq ι] (W : Finset ι) (u : ι → ℝ × ℝ) (ρ A : ℝ),
        0 < ρ → ρ ≤ 1 → 2 ≤ A → 1 / A ≤ ρ →
        (∀ i ∈ W, norm2 (u i) ≤ 2 * ρ) →
        (∀ i ∈ W, ∀ j ∈ W, i ≠ j → c₄ / A ≤ norm2 ((u i).1 - (u j).1, (u i).2 - (u j).2)) →
        C_K * ρ * A ≤ (W.card : ℝ) →
        c_tri * (W.card : ℝ) ^ 3 ≤
          (((W ×ˢ (W ×ˢ W)).filter (fun t =>
            c_area * (ρ * A) ^ ((1 : ℝ) / 2) / A ^ 2 ≤
              |detTri (u t.1) (u t.2.1) (u t.2.2)| / 2)).card : ℝ) := by
  let B₁ : ℝ := 16 / c₄ + 2
  have hB₁_pos : 0 < B₁ := by dsimp [B₁]; positivity
  let c₅ : ℝ := c₄ / 16
  have hc₅ : 0 < c₅ := by dsimp [c₅]; positivity
  let c₆ : ℝ := c₄ / (16 * B₁)
  have hc₆ : 0 < c₆ := by dsimp [c₆]; positivity
  let C_K : ℝ := max 64 (32 * B₁)
  have hCK1 : 1 ≤ C_K := le_trans (by norm_num) (le_max_left 64 (32 * B₁))
  let c_area : ℝ := c₅ * c₆ / 2
  have hc_area : 0 < c_area := by dsimp [c_area]; positivity
  let c_tri : ℝ := 1 / 4
  have hc_tri : 0 < c_tri := by norm_num
  refine ⟨C_K, c_area, c_tri, hCK1, hc_area, hc_tri, ?_⟩
  intro ι _ W u ρ A hρ0 _hρ1 hA2 hAρ hu_ball hu_sep hW_large
  have hA_pos : 0 < A := by linarith
  have hA_ne : A ≠ 0 := ne_of_gt hA_pos
  have hc₄_ne : c₄ ≠ 0 := ne_of_gt hc₄
  have hB₁_ne : B₁ ≠ 0 := ne_of_gt hB₁_pos
  have hρA_ge1 : 1 ≤ ρ * A := (div_le_iff₀ hA_pos).mp hAρ
  let K : ℝ := (W.card : ℝ)
  have hW_large' : C_K * (ρ * A) ≤ K := by
    dsimp [K]; linarith
  have hK64 : 64 ≤ K := by
    have h64 : (64 : ℝ) ≤ C_K := le_max_left 64 (32 * B₁)
    calc
      (64 : ℝ) = 64 * 1 := by ring
      _ ≤ C_K * (ρ * A) := mul_le_mul h64 hρA_ge1 zero_le_one (by positivity)
      _ ≤ K := hW_large'
  have hK_nn : 0 ≤ K := by linarith
  have hsqrtK_ge8 : 8 ≤ Real.sqrt K := by
    have h1 : Real.sqrt (64 : ℝ) ≤ Real.sqrt K := Real.sqrt_le_sqrt hK64
    have h2 : Real.sqrt (64 : ℝ) = 8 := by
      rw [show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith
  let δ : ℝ := c₄ / A
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  have hsep_sq : ∀ i ∈ W, ∀ j ∈ W, i ≠ j →
      δ ^ 2 ≤ ((u i).1 - (u j).1) ^ 2 + ((u i).2 - (u j).2) ^ 2 := by
    intro i hi j hj hij
    have hle := hu_sep i hi j hj hij
    have hsq := pow_le_pow_left₀ (le_of_lt hδ_pos) hle 2
    rwa [norm2_sq] at hsq
  -- Step 1: For each `i₁ ∈ W`, at least `K / 2` points `i₂ ∈ W` lie at distance `≥ R`
  let R : ℝ := c₅ * Real.sqrt K / A
  have hR_pos : 0 < R := by
    have : 0 < Real.sqrt K := by linarith
    dsimp [R]; positivity
  let Good₂ : ι → Finset ι := fun i₁ =>
    W.filter (fun i₂ => R ≤ norm2 ((u i₂).1 - (u i₁).1, (u i₂).2 - (u i₁).2))
  have hGood₂_card : ∀ i₁ ∈ W, K / 2 ≤ ((Good₂ i₁).card : ℝ) := by
    intro i₁ _hi₁
    let Bad₂ := W.filter (fun i₂ => ¬ (R ≤ norm2 ((u i₂).1 - (u i₁).1, (u i₂).2 - (u i₁).2)))
    have hpart_nat : (Good₂ i₁).card + Bad₂.card = W.card :=
      Finset.card_filter_add_card_filter_not _
    have hpart : ((Good₂ i₁).card : ℝ) + (Bad₂.card : ℝ) = K := by
      dsimp [K]
      exact_mod_cast hpart_nat
    have hBad₂_box : ∀ i₂ ∈ Bad₂,
        (u i₁).1 - R ≤ (u i₂).1 ∧ (u i₂).1 ≤ (u i₁).1 + R ∧
        (u i₁).2 - R ≤ (u i₂).2 ∧ (u i₂).2 ≤ (u i₁).2 + R := by
      intro i₂ hi₂
      have hlt : norm2 ((u i₂).1 - (u i₁).1, (u i₂).2 - (u i₁).2) < R :=
        lt_of_not_ge (Finset.mem_filter.mp hi₂).2
      have hsq : ((u i₂).1 - (u i₁).1) ^ 2 + ((u i₂).2 - (u i₁).2) ^ 2 ≤ R ^ 2 := by
        have hns := norm2_sq ((u i₂).1 - (u i₁).1, (u i₂).2 - (u i₁).2)
        dsimp only at hns
        rw [← hns]
        exact pow_le_pow_left₀ (norm2_nonneg _) (le_of_lt hlt) 2
      have hx_sq : ((u i₂).1 - (u i₁).1) ^ 2 ≤ R ^ 2 := by
        linarith [sq_nonneg ((u i₂).2 - (u i₁).2)]
      have hy_sq : ((u i₂).2 - (u i₁).2) ^ 2 ≤ R ^ 2 := by
        linarith [sq_nonneg ((u i₂).1 - (u i₁).1)]
      have hx_abs := abs_le_of_sq_le_sq' hx_sq (le_of_lt hR_pos)
      have hy_abs := abs_le_of_sq_le_sq' hy_sq (le_of_lt hR_pos)
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    have hBad₂_sep : ∀ i ∈ Bad₂, ∀ j ∈ Bad₂, i ≠ j →
        δ ^ 2 ≤ ((u i).1 - (u j).1) ^ 2 + ((u i).2 - (u j).2) ^ 2 :=
      fun i hi j hj hij => hsep_sq i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1 hij
    have hpack := planar_box_packing_card Bad₂ u δ
      ((u i₁).1 - R) ((u i₁).1 + R) ((u i₁).2 - R) ((u i₁).2 + R)
      hδ_pos (by linarith) (by linarith) hBad₂_sep hBad₂_box
    have hside : 2 * (((u i₁).1 + R) - ((u i₁).1 - R)) / δ + 2 ≤ Real.sqrt K / 2 := by
      have h1 : 2 * (((u i₁).1 + R) - ((u i₁).1 - R)) / δ = Real.sqrt K / 4 := by
        dsimp [R, δ, c₅]
        field_simp [hc₄_ne, hA_ne]
        ring
      linarith
    have hside2 : 2 * (((u i₁).2 + R) - ((u i₁).2 - R)) / δ + 2 ≤ Real.sqrt K / 2 := by
      have h1 : 2 * (((u i₁).2 + R) - ((u i₁).2 - R)) / δ = Real.sqrt K / 4 := by
        dsimp [R, δ, c₅]
        field_simp [hc₄_ne, hA_ne]
        ring
      linarith
    have hBad₂_le : (Bad₂.card : ℝ) ≤ K / 4 := by
      have hnn2 : 0 ≤ 2 * (((u i₁).2 + R) - ((u i₁).2 - R)) / δ + 2 := by
        have hsub_nn : 0 ≤ ((u i₁).2 + R) - ((u i₁).2 - R) := by linarith
        positivity
      calc
        (Bad₂.card : ℝ) ≤ (2 * (((u i₁).1 + R) - ((u i₁).1 - R)) / δ + 2) *
            (2 * (((u i₁).2 + R) - ((u i₁).2 - R)) / δ + 2) := hpack
        _ ≤ (Real.sqrt K / 2) * (Real.sqrt K / 2) :=
            mul_le_mul hside hside2 hnn2 (by linarith)
        _ = (Real.sqrt K) ^ 2 / 4 := by ring
        _ = K / 4 := by rw [Real.sq_sqrt hK_nn]
    linarith
  -- Step 2: For each `i₁ ∈ W` and `i₂ ∈ Good₂ i₁`, at least `K / 2` points `i₃ ∈ W`
  -- lie outside the width-`2w` strip around `Aff(u i₁, u i₂)`
  let w : ℝ := c₆ * K / (ρ * A ^ 2)
  have hw_pos : 0 < w := by
    have : 0 < K := by linarith
    dsimp [w]; positivity
  let Target := (W ×ˢ (W ×ˢ W)).filter (fun t =>
    c_area * (ρ * A) ^ ((1 : ℝ) / 2) / A ^ 2 ≤
      |detTri (u t.1) (u t.2.1) (u t.2.2)| / 2)
  have hGood₃_card : ∀ i₁ ∈ W, ∀ i₂ ∈ Good₂ i₁,
      K / 2 ≤ ((W.filter (fun i₃ =>
        c_area * (ρ * A) ^ ((1 : ℝ) / 2) / A ^ 2 ≤
          |detTri (u i₁) (u i₂) (u i₃)| / 2)).card : ℝ) := by
    intro i₁ hi₁ i₂ hi₂
    have hi₂W : i₂ ∈ W := (Finset.mem_filter.mp hi₂).1
    let L : ℝ := norm2 ((u i₂).1 - (u i₁).1, (u i₂).2 - (u i₁).2)
    have hRL : R ≤ L := (Finset.mem_filter.mp hi₂).2
    have hL_pos : 0 < L := lt_of_lt_of_le hR_pos hRL
    have hL_ne : L ≠ 0 := ne_of_gt hL_pos
    let e1 : ℝ := ((u i₂).1 - (u i₁).1) / L
    let e2 : ℝ := ((u i₂).2 - (u i₁).2) / L
    have he_unit : e1 ^ 2 + e2 ^ 2 = 1 := by
      dsimp [e1, e2]
      have hL_sq : L ^ 2 = ((u i₂).1 - (u i₁).1) ^ 2 + ((u i₂).2 - (u i₁).2) ^ 2 :=
        norm2_sq _
      have hL2_ne : L ^ 2 ≠ 0 := pow_ne_zero 2 hL_ne
      calc
        (((u i₂).1 - (u i₁).1) / L) ^ 2 + (((u i₂).2 - (u i₁).2) / L) ^ 2
          = (((u i₂).1 - (u i₁).1) ^ 2 + ((u i₂).2 - (u i₁).2) ^ 2) / L ^ 2 := by ring
        _ = L ^ 2 / L ^ 2 := by rw [← hL_sq]
        _ = 1 := div_self hL2_ne
    let φ : ι → ℝ × ℝ := fun i =>
      (((u i).1 - (u i₁).1) * e1 + ((u i).2 - (u i₁).2) * e2,
       -((u i).1 - (u i₁).1) * e2 + ((u i).2 - (u i₁).2) * e1)
    have hφ_isom : ∀ i j : ι,
        ((φ i).1 - (φ j).1) ^ 2 + ((φ i).2 - (φ j).2) ^ 2 =
        ((u i).1 - (u j).1) ^ 2 + ((u i).2 - (u j).2) ^ 2 := by
      intro i j
      calc
        ((φ i).1 - (φ j).1) ^ 2 + ((φ i).2 - (φ j).2) ^ 2
          = (e1 ^ 2 + e2 ^ 2) * (((u i).1 - (u j).1) ^ 2 + ((u i).2 - (u j).2) ^ 2) := by
            dsimp [φ]; ring
        _ = ((u i).1 - (u j).1) ^ 2 + ((u i).2 - (u j).2) ^ 2 := by
            rw [he_unit, one_mul]
    have hφ_det : ∀ i : ι, detTri (u i₁) (u i₂) (u i) = L * (φ i).2 := by
      intro i
      dsimp [detTri, det2, φ, e1, e2]
      field_simp [hL_ne]
      ring
    have hφ_x : ∀ i ∈ W, -4 * ρ ≤ (φ i).1 ∧ (φ i).1 ≤ 4 * ρ := by
      intro i hi
      have h1 : (u i).1 ^ 2 + (u i).2 ^ 2 ≤ (2 * ρ) ^ 2 := by
        rw [← norm2_sq]; exact pow_le_pow_left₀ (norm2_nonneg _) (hu_ball i hi) 2
      have h2 : (u i₁).1 ^ 2 + (u i₁).2 ^ 2 ≤ (2 * ρ) ^ 2 := by
        rw [← norm2_sq]; exact pow_le_pow_left₀ (norm2_nonneg _) (hu_ball i₁ hi₁) 2
      have hφ_sq : ((φ i).1) ^ 2 ≤ (4 * ρ) ^ 2 := by
        have hisom := hφ_isom i i₁
        have hφ_i1 : (φ i₁).1 = 0 ∧ (φ i₁).2 = 0 := by dsimp [φ]; simp
        rw [hφ_i1.1, hφ_i1.2, sub_zero, sub_zero] at hisom
        have hpar : ((u i).1 - (u i₁).1) ^ 2 + ((u i).2 - (u i₁).2) ^ 2 ≤
            2 * ((u i).1 ^ 2 + (u i).2 ^ 2 + (u i₁).1 ^ 2 + (u i₁).2 ^ 2) := by
          nlinarith [sq_nonneg ((u i).1 + (u i₁).1), sq_nonneg ((u i).2 + (u i₁).2)]
        nlinarith [sq_nonneg (φ i).2]
      have habs := abs_le_of_sq_le_sq' hφ_sq (by linarith)
      exact ⟨by linarith, by linarith⟩
    let Good₃ := W.filter (fun i₃ => w ≤ |(φ i₃).2|)
    let Bad₃ := W.filter (fun i₃ => ¬ (w ≤ |(φ i₃).2|))
    have hpart_nat : Good₃.card + Bad₃.card = W.card :=
      Finset.card_filter_add_card_filter_not _
    have hpart : (Good₃.card : ℝ) + (Bad₃.card : ℝ) = K := by
      dsimp [K]
      exact_mod_cast hpart_nat
    have hBad₃_box : ∀ i₃ ∈ Bad₃,
        -4 * ρ ≤ (φ i₃).1 ∧ (φ i₃).1 ≤ 4 * ρ ∧ -w ≤ (φ i₃).2 ∧ (φ i₃).2 ≤ w := by
      intro i₃ hi₃
      obtain ⟨hi₃W, hnot⟩ := Finset.mem_filter.mp hi₃
      have hlt : |(φ i₃).2| < w := lt_of_not_ge hnot
      have habs := abs_lt.mp hlt
      obtain ⟨hx1, hx2⟩ := hφ_x i₃ hi₃W
      exact ⟨hx1, hx2, le_of_lt habs.1, le_of_lt habs.2⟩
    have hBad₃_sep : ∀ i ∈ Bad₃, ∀ j ∈ Bad₃, i ≠ j →
        δ ^ 2 ≤ ((φ i).1 - (φ j).1) ^ 2 + ((φ i).2 - (φ j).2) ^ 2 := by
      intro i hi j hj hij
      rw [hφ_isom]
      exact hsep_sq i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1 hij
    have hpack := planar_box_packing_card Bad₃ φ δ (-4 * ρ) (4 * ρ) (-w) w
      hδ_pos (by linarith) (by linarith) hBad₃_sep hBad₃_box
    have hfac1 : 2 * (4 * ρ - -4 * ρ) / δ + 2 ≤ B₁ * (ρ * A) := by
      have h1 : 2 * (4 * ρ - -4 * ρ) / δ = (16 / c₄) * (ρ * A) := by
        dsimp [δ]
        field_simp [hc₄_ne, hA_ne]
        ring
      rw [h1]
      dsimp [B₁]
      nlinarith
    have hfac2 : 2 * (w - -w) / δ + 2 ≤ (1 / (2 * B₁)) * (K / (ρ * A)) := by
      have hρ_ne : ρ ≠ 0 := ne_of_gt hρ0
      have h1 : 2 * (w - -w) / δ = (1 / (4 * B₁)) * (K / (ρ * A)) := by
        dsimp [w, δ, c₆]
        field_simp [hc₄_ne, hA_ne, hρ_ne, hB₁_ne]
        ring
      have hK_ratio : 32 * B₁ ≤ K / (ρ * A) := by
        rw [le_div_iff₀ (by positivity)]
        have h32 : 32 * B₁ ≤ C_K := le_max_right 64 (32 * B₁)
        calc
          32 * B₁ * (ρ * A) ≤ C_K * (ρ * A) :=
            mul_le_mul_of_nonneg_right h32 (by positivity)
          _ ≤ K := hW_large'
      have h2_le : 2 ≤ (1 / (4 * B₁)) * (K / (ρ * A)) := by
        have h8 : (8 : ℝ) = (1 / (4 * B₁)) * (32 * B₁) := by
          field_simp [hB₁_ne]; ring
        have hmul := mul_le_mul_of_nonneg_left hK_ratio (by positivity : 0 ≤ 1 / (4 * B₁))
        linarith
      rw [h1]
      have hdouble : (1 / (4 * B₁)) * (K / (ρ * A)) + (1 / (4 * B₁)) * (K / (ρ * A)) =
          (1 / (2 * B₁)) * (K / (ρ * A)) := by ring
      linarith
    have hBad₃_le : (Bad₃.card : ℝ) ≤ K / 2 := by
      have hnn2 : 0 ≤ 2 * (w - -w) / δ + 2 := by
        have hw_sub : 0 ≤ w - -w := by linarith
        positivity
      have hρ_ne : ρ ≠ 0 := ne_of_gt hρ0
      calc
        (Bad₃.card : ℝ) ≤ (2 * (4 * ρ - -4 * ρ) / δ + 2) * (2 * (w - -w) / δ + 2) := hpack
        _ ≤ (B₁ * (ρ * A)) * ((1 / (2 * B₁)) * (K / (ρ * A))) :=
            mul_le_mul hfac1 hfac2 hnn2 (by positivity)
        _ = K / 2 := by
            field_simp [hB₁_ne, hρ_ne, hA_ne]
    have hGood₃_ge : K / 2 ≤ (Good₃.card : ℝ) := by linarith
    -- Show `Good₃` is contained in the area-filtered subset of `W`
    have hGood₃_sub : Good₃ ⊆ W.filter (fun i₃ =>
        c_area * (ρ * A) ^ ((1 : ℝ) / 2) / A ^ 2 ≤
          |detTri (u i₁) (u i₂) (u i₃)| / 2) := by
      intro i₃ hi₃
      obtain ⟨hi₃W, hi₃w⟩ := Finset.mem_filter.mp hi₃
      refine Finset.mem_filter.mpr ⟨hi₃W, ?_⟩
      have hdet_abs : |detTri (u i₁) (u i₂) (u i₃)| / 2 = L * |(φ i₃).2| / 2 := by
        rw [hφ_det, abs_mul, abs_of_pos hL_pos]
      rw [hdet_abs]
      have hRw : R * w / 2 ≤ L * |(φ i₃).2| / 2 := by
        have := mul_le_mul hRL hi₃w (le_of_lt hw_pos) (le_of_lt hL_pos)
        linarith
      have hρA_le_K : ρ * A ≤ K := by
        calc
          ρ * A = 1 * (ρ * A) := by ring
          _ ≤ C_K * (ρ * A) := mul_le_mul_of_nonneg_right hCK1 (by positivity)
          _ ≤ K := hW_large'
      have hrpow_le : (ρ * A) ^ ((1 : ℝ) / 2) ≤ Real.sqrt K := by
        rw [← Real.sqrt_eq_rpow]
        exact Real.sqrt_le_sqrt hρA_le_K
      have hprod_le : (ρ * A) * (ρ * A) ^ ((1 : ℝ) / 2) ≤ K * Real.sqrt K :=
        mul_le_mul hρA_le_K hrpow_le (Real.rpow_nonneg (by positivity) _) hK_nn
      have hRw_eq : R * w / 2 = c_area * (K * Real.sqrt K) / (ρ * A ^ 3) := by
        dsimp [R, w, c_area]
        ring
      have hlow_eq : c_area * (ρ * A) ^ ((1 : ℝ) / 2) / A ^ 2 =
          c_area * ((ρ * A) * (ρ * A) ^ ((1 : ℝ) / 2)) / (ρ * A ^ 3) := by
        have hρ_ne : ρ ≠ 0 := ne_of_gt hρ0
        field_simp [hρ_ne, hA_ne]
      rw [hRw_eq] at hRw
      refine le_trans ?_ hRw
      rw [hlow_eq]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      exact mul_le_mul_of_nonneg_left hprod_le (le_of_lt hc_area)
    exact le_trans hGood₃_ge (by exact_mod_cast Finset.card_le_card hGood₃_sub)
  -- Step 3: Sum over `i₁ ∈ W` and `i₂ ∈ Good₂ i₁`
  let P : ι × (ι × ι) → Prop := fun t =>
    c_area * (ρ * A) ^ ((1 : ℝ) / 2) / A ^ 2 ≤
      |detTri (u t.1) (u t.2.1) (u t.2.2)| / 2
  have hTarget_decomp : Target.card =
      ∑ i₁ ∈ W, ∑ i₂ ∈ W, (W.filter (fun i₃ => P (i₁, (i₂, i₃)))).card := by
    have h1 : Target.card = ∑ t ∈ W ×ˢ (W ×ˢ W), (if P t then (1 : ℕ) else 0) := by
      rw [Finset.sum_boole]
      rfl
    rw [h1, Finset.sum_product, Finset.sum_congr rfl]
    intro i₁ _
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun i₂ _ => ?_
    rw [Finset.sum_boole]
    simp
  have hTarget_R : (Target.card : ℝ) =
      ∑ i₁ ∈ W, ∑ i₂ ∈ W, ((W.filter (fun i₃ => P (i₁, (i₂, i₃)))).card : ℝ) := by
    exact_mod_cast hTarget_decomp
  rw [hTarget_R]
  have hinner_sum : ∀ i₁ ∈ W,
      (K / 2) * (K / 2) ≤ ∑ i₂ ∈ W, ((W.filter (fun i₃ => P (i₁, (i₂, i₃)))).card : ℝ) := by
    intro i₁ hi₁
    have hsub : Good₂ i₁ ⊆ W := Finset.filter_subset _ _
    calc
      (K / 2) * (K / 2) ≤ ((Good₂ i₁).card : ℝ) * (K / 2) :=
        mul_le_mul_of_nonneg_right (hGood₂_card i₁ hi₁) (by positivity)
      _ = ∑ _i₂ ∈ Good₂ i₁, (K / 2) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i₂ ∈ Good₂ i₁, ((W.filter (fun i₃ => P (i₁, (i₂, i₃)))).card : ℝ) :=
          Finset.sum_le_sum (fun i₂ hi₂ => hGood₃_card i₁ hi₁ i₂ hi₂)
      _ ≤ ∑ i₂ ∈ W, ((W.filter (fun i₃ => P (i₁, (i₂, i₃)))).card : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.cast_nonneg _)
  calc
    c_tri * K ^ 3 = ∑ _i₁ ∈ W, ((K / 2) * (K / 2)) := by
      simp [Finset.sum_const, nsmul_eq_mul, K, c_tri]
      ring
    _ ≤ ∑ i₁ ∈ W, ∑ i₂ ∈ W, ((W.filter (fun i₃ => P (i₁, (i₂, i₃)))).card : ℝ) :=
        Finset.sum_le_sum hinner_sum

/-! ### High-degree local cap-interval incidence bound -/

/-- Local incidence bound on a single `(cap J, interval k)` cell `(S, B_loc)`:
if every `Q ∈ S` has `projMult X h₁ Q ω_J ≤ T^β * h₁`, `(S.card : ℝ) ≤ T^β * h₀`, and every
`Q ∈ S` has `> K₀` directions in `Θ_J` witnessed by indices in `B_loc` (all mapping into
`B(ω_J, 2ρ) ∩ 𝕊²`), then `∑_{Q ∈ S} deg(Q) ≤ C_cell * (T^β * h₀)^(2/3) * (T^β * h₁)^(1/3) * B_loc.card`
provided `h₁ = C₂ * (2 * m + 8 * C * T * ρ ^ 2) * (ρ * A) ^ ((3 : ℝ) / 2)`. -/
private lemma local_high_degree_cell_bound
    (C C₀ c_sep : ℝ) (hC : 1 ≤ C) (hC₀ : 1 ≤ C₀) (hcsep : 0 < c_sep) :
    ∃ (C₂ C_K₀ C_cell : ℝ), 1 ≤ C₂ ∧ 1 ≤ C_K₀ ∧ 0 < C_cell ∧
      ∀ (T A ρ m h₀ : ℝ) (X S : Finset (Param 3)) (Θ_J : Finset (Space 3))
        (B : ℕ) (ω : Fin B → Space 3) (s : Fin B → ℝ)
        (B_loc : Finset (Fin B)) (ω_J : Space 3),
        let β : ℝ := (1 : ℝ) / 10
        let h₁ : ℝ := C₂ * (2 * m + 8 * C * T * ρ ^ 2) * (ρ * A) ^ ((3 : ℝ) / 2)
        2 ≤ T → 2 ≤ A →
        0 < ρ → ρ ≤ 1 / 8 → 0 ≤ m →
        1 / A ≤ ρ →
        0 < h₀ → 0 < h₁ →
        S ⊆ X →
        (∀ Q ∈ X, Q ∈ paramBall 0 (C * T)) →
        (∀ θ ∈ Θ_J, θ ∈ unitSphere 3) →
        IsSeparated (c_sep / A) Θ_J →
        ω_J ∈ unitSphere 3 →
        (∀ j ∈ B_loc, ω j ∈ unitSphere 3 ∧ ‖ω j - ω_J‖ ≤ 2 * ρ) →
        (S.card : ℝ) ≤ T ^ β * h₀ →
        (∀ Q ∈ S, (projMult X h₁ Q ω_J : ℝ) ≤ T ^ β * h₁) →
        (∀ Q ∈ S, C_K₀ * ρ * A <
          ((Θ_J.filter (fun θ =>
            ∃ j ∈ B_loc, ‖ω j - θ‖ ≤ C₀ / A ∧ |piProj (ω j) Q - s j| ≤ m)).card : ℝ)) →
        (∑ Q ∈ S, ((Θ_J.filter (fun θ =>
            ∃ j ∈ B_loc, ‖ω j - θ‖ ≤ C₀ / A ∧ |piProj (ω j) Q - s j| ≤ m)).card : ℝ)) ≤
          C_cell * (T ^ β * h₀) ^ ((2 : ℝ) / 3) * (T ^ β * h₁) ^ ((1 : ℝ) / 3) * (B_loc.card : ℝ) := by
  obtain ⟨C_cap, hCcap, hcap⟩ := lem_5_2_spherical_cap_count c_sep hcsep
  let c₄ : ℝ := 1 / 2
  have hc₄ : 0 < c₄ := by norm_num
  obtain ⟨C_K, c_area, c_tri, hCK, hc_area, hc_tri, hgreedy⟩ := planar_greedy_triangles c₄ hc₄
  let M_mult : ℝ := C_cap * (C₀ + 2) ^ 2 + 1
  have hM_pos : 1 ≤ M_mult := by
    have : 0 ≤ C_cap * (C₀ + 2) ^ 2 := by positivity
    linarith
  let C₂ : ℝ := max 1 (6 / c_area)
  let C_K₀ : ℝ := M_mult * C_K + 1
  have hC₂ : 1 ≤ C₂ := le_max_left _ _
  have hCK₀ : 1 ≤ C_K₀ := by
    have : 1 ≤ M_mult * C_K := one_le_mul_of_one_le_of_one_le hM_pos hCK
    linarith
  let C_cell : ℝ := (M_mult ^ 3 / c_tri) ^ ((1 : ℝ) / 3) + 1
  have hCcell : 0 < C_cell := by
    have : 0 ≤ (M_mult ^ 3 / c_tri) ^ ((1 : ℝ) / 3) :=
      Real.rpow_nonneg (by positivity) _
    linarith
  refine ⟨C₂, C_K₀, C_cell, hC₂, hCK₀, hCcell, ?_⟩
  intro T A ρ m h₀ X S Θ_J B ω s B_loc ω_J β h₁
    hT2 hA2 hρ0 hρ8 hm hAρ hh₀ hh₁ hSX hXball hΘsph hΘsep hωJ hBloc hScard hgood_h1 hdeg_gt
  -- Orthonormal tangent frame at `ω_J`
  obtain ⟨e₁, e₂, he₁, he₂, ho₁, ho₂, ho₁₂⟩ := exists_orthonormal_tangent_frame ω_J hωJ
  have hωJ_norm : ‖ω_J‖ = 1 := unitSphere_norm hωJ
  obtain ⟨hchart, hbilip⟩ :=
    tangentCoord_properties ω_J e₁ e₂ hωJ_norm he₁ he₂ ho₁ ho₂ ho₁₂ ρ hρ0 hρ8
  let u : Fin B → ℝ × ℝ := fun j => tangentCoord e₁ e₂ (ω j)
  let deg : Param 3 → ℝ := fun Q =>
    ((Θ_J.filter (fun θ =>
      ∃ j ∈ B_loc, ‖ω j - θ‖ ≤ C₀ / A ∧ |piProj (ω j) Q - s j| ≤ m)).card : ℝ)
  -- For each `Q ∈ S`, find a `(1 / A)`-separated (on `𝕊²`) witness subset `W_Q ⊆ B_loc`
  -- of size `≥ deg Q / M_mult`
  have hWQ_exists : ∀ Q ∈ S, ∃ WQ : Finset (Fin B),
      WQ ⊆ B_loc ∧
      (∀ j ∈ WQ, |piProj (ω j) Q - s j| ≤ m) ∧
      (∀ i ∈ WQ, ∀ j ∈ WQ, i ≠ j → 1 / A ≤ ‖ω i - ω j‖) ∧
      deg Q / M_mult ≤ (WQ.card : ℝ) := by
    intro Q hQ
    let Θ_Q := Θ_J.filter (fun θ =>
      ∃ j ∈ B_loc, ‖ω j - θ‖ ≤ C₀ / A ∧ |piProj (ω j) Q - s j| ≤ m)
    let J_Q := B_loc.filter (fun j => |piProj (ω j) Q - s j| ≤ m)
    -- Take a maximal `(1 / A)`-separated (in `ω j`) subset `WQ ⊆ J_Q`
    have hex_max : ∃ WQ : Finset (Fin B),
        WQ ⊆ J_Q ∧
        (∀ i ∈ WQ, ∀ j ∈ WQ, i ≠ j → 1 / A ≤ ‖ω i - ω j‖) ∧
        (∀ j ∈ J_Q, ∃ i ∈ WQ, ‖ω j - ω i‖ < 1 / A) := by
      suffices ∀ k : ℕ, ∀ W : Finset (Fin B),
          W ⊆ J_Q → (∀ i ∈ W, ∀ j ∈ W, i ≠ j → 1 / A ≤ ‖ω i - ω j‖) →
          J_Q.card - W.card ≤ k →
          ∃ WQ : Finset (Fin B),
            WQ ⊆ J_Q ∧
            (∀ i ∈ WQ, ∀ j ∈ WQ, i ≠ j → 1 / A ≤ ‖ω i - ω j‖) ∧
            (∀ j ∈ J_Q, ∃ i ∈ WQ, ‖ω j - ω i‖ < 1 / A) by
        exact this J_Q.card ∅ (Finset.empty_subset _) (by simp) (by simp)
      intro k
      induction k with
      | zero =>
        intro W hW hsep hk
        refine ⟨W, hW, hsep, ?_⟩
        by_contra hnot
        push Not at hnot
        obtain ⟨j, hjJ, hj_far⟩ := hnot
        have hj_not : j ∉ W := by
          intro hjW
          have := hj_far j hjW
          simp at this
          have hA_pos : 0 < 1 / A := by positivity
          linarith
        have hsub : insert j W ⊆ J_Q := Finset.insert_subset_iff.mpr ⟨hjJ, hW⟩
        have hle := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem hj_not] at hle
        omega
      | succ k ih =>
        intro W hW hsep hk
        by_cases hcov : ∀ j ∈ J_Q, ∃ i ∈ W, ‖ω j - ω i‖ < 1 / A
        · exact ⟨W, hW, hsep, hcov⟩
        · push Not at hcov
          obtain ⟨j, hjJ, hj_far⟩ := hcov
          have hj_not : j ∉ W := by
            intro hjW
            have := hj_far j hjW
            simp at this
            have hA_pos : 0 < 1 / A := by positivity
            linarith
          have hsub : insert j W ⊆ J_Q := Finset.insert_subset_iff.mpr ⟨hjJ, hW⟩
          have hsep' : ∀ a ∈ insert j W, ∀ b ∈ insert j W, a ≠ b → 1 / A ≤ ‖ω a - ω b‖ := by
            intro a ha b hb hab
            rcases Finset.mem_insert.mp ha with rfl | haW <;>
              rcases Finset.mem_insert.mp hb with rfl | hbW
            · exact (hab rfl).elim
            · exact hj_far b hbW
            · rw [norm_sub_rev]; exact hj_far a haW
            · exact hsep a haW b hbW hab
          have hle := Finset.card_le_card hsub
          rw [Finset.card_insert_of_notMem hj_not] at hle
          refine ih (insert j W) hsub hsep' ?_
          rw [Finset.card_insert_of_notMem hj_not]
          omega
    obtain ⟨WQ, hWQ_sub, hWQ_sep, hWQ_cov⟩ := hex_max
    refine ⟨WQ, le_trans hWQ_sub (Finset.filter_subset _ _), ?_, hWQ_sep, ?_⟩
    · intro j hj
      exact (Finset.mem_filter.mp (hWQ_sub hj)).2
    · -- Cover `Θ_Q` by caps `{θ ∈ Θ_J : ‖θ - ω i‖ ≤ (C₀ + 1) / A}` for `i ∈ WQ`
      have hcov_Θ : Θ_Q ⊆ WQ.biUnion (fun i => Θ_J.filter (fun θ => ‖θ - ω i‖ ≤ (C₀ + 1) / A)) := by
        intro θ hθ
        obtain ⟨hθJ, j, hjB, hjdist, hjs⟩ := Finset.mem_filter.mp hθ
        have hjJQ : j ∈ J_Q := Finset.mem_filter.mpr ⟨hjB, hjs⟩
        obtain ⟨i, hiWQ, hij⟩ := hWQ_cov j hjJQ
        refine Finset.mem_biUnion.mpr ⟨i, hiWQ, Finset.mem_filter.mpr ⟨hθJ, ?_⟩⟩
        calc
          ‖θ - ω i‖ ≤ ‖θ - ω j‖ + ‖ω j - ω i‖ := norm_sub_le_norm_sub_add_norm_sub θ (ω j) (ω i)
          _ = ‖ω j - θ‖ + ‖ω j - ω i‖ := by rw [norm_sub_rev θ (ω j)]
          _ ≤ C₀ / A + 1 / A := by linarith
          _ = (C₀ + 1) / A := by ring
      have hcard_le : Θ_Q.card ≤ ∑ i ∈ WQ, (Θ_J.filter (fun θ => ‖θ - ω i‖ ≤ (C₀ + 1) / A)).card :=
        le_trans (Finset.card_le_card hcov_Θ) Finset.card_biUnion_le
      have hcard_le_R : (Θ_Q.card : ℝ) ≤
          ∑ i ∈ WQ, ((Θ_J.filter (fun θ => ‖θ - ω i‖ ≤ (C₀ + 1) / A)).card : ℝ) := by
        exact_mod_cast hcard_le
      have hcap_each : ∀ i ∈ WQ,
          ((Θ_J.filter (fun θ => ‖θ - ω i‖ ≤ (C₀ + 1) / A)).card : ℝ) ≤ M_mult := by
        intro i hi
        have hiB : i ∈ B_loc := (Finset.mem_filter.mp (hWQ_sub hi)).1
        have hωi_sph : ω i ∈ unitSphere 3 := (hBloc i hiB).1
        have hr_ge : 1 / A ≤ (C₀ + 1) / A := by
          refine div_le_div_of_nonneg_right ?_ (by linarith)
          linarith
        have hbound := hcap A hA2 Θ_J hΘsph hΘsep (ω i) hωi_sph ((C₀ + 1) / A) hr_ge
        calc
          ((Θ_J.filter (fun θ => ‖θ - ω i‖ ≤ (C₀ + 1) / A)).card : ℝ)
            ≤ C_cap * ((C₀ + 1) / A) ^ 2 * A ^ 2 := hbound
          _ = C_cap * (C₀ + 1) ^ 2 := by
              have hA_ne : A ≠ 0 := by linarith
              field_simp [hA_ne]
          _ ≤ M_mult := by
              dsimp [M_mult]
              nlinarith [hCcap, hC₀]
      have hsum_le : (Θ_Q.card : ℝ) ≤ (WQ.card : ℝ) * M_mult := by
        calc
          (Θ_Q.card : ℝ) ≤ ∑ i ∈ WQ, ((Θ_J.filter (fun θ => ‖θ - ω i‖ ≤ (C₀ + 1) / A)).card : ℝ) := hcard_le_R
          _ ≤ ∑ _i ∈ WQ, M_mult := Finset.sum_le_sum hcap_each
          _ = (WQ.card : ℝ) * M_mult := by simp [Finset.sum_const, nsmul_eq_mul]
      rw [div_le_iff₀ (by linarith)]
      exact hsum_le
  -- Now double-count triples `(j₁, j₂, j₃) ∈ B_loc ×ˢ (B_loc ×ˢ B_loc)`
  let GoodTri (Q : Param 3) : Finset (Fin B × (Fin B × Fin B)) :=
    (B_loc ×ˢ (B_loc ×ˢ B_loc)).filter (fun t =>
      |piProj (ω t.1) Q - s t.1| ≤ m ∧
      |piProj (ω t.2.1) Q - s t.2.1| ≤ m ∧
      |piProj (ω t.2.2) Q - s t.2.2| ≤ m ∧
      c_area * (ρ * A) ^ ((1 : ℝ) / 2) / A ^ 2 ≤
        |detTri (u t.1) (u t.2.1) (u t.2.2)| / 2)
  have hTri_lower : ∀ Q ∈ S, (c_tri / M_mult ^ 3) * (deg Q) ^ 3 ≤ ((GoodTri Q).card : ℝ) := by
    intro Q hQ
    obtain ⟨WQ, hWQ_sub, hWQ_pi, hWQ_sep, hWQ_card⟩ := hWQ_exists Q hQ
    have hWQ_norm2 : ∀ i ∈ WQ, norm2 (u i) ≤ 2 * ρ := by
      intro i hi
      have ⟨h1, h2⟩ := hBloc i (hWQ_sub hi)
      exact (hchart (ω i) h1 h2).1
    have hWQ_sep2 : ∀ i ∈ WQ, ∀ j ∈ WQ, i ≠ j →
        c₄ / A ≤ norm2 ((u i).1 - (u j).1, (u i).2 - (u j).2) := by
      intro i hi j hj hij
      have ⟨hi1, hi2⟩ := hBloc i (hWQ_sub hi)
      have ⟨hj1, hj2⟩ := hBloc j (hWQ_sub hj)
      have hbi := hbilip (ω i) hi1 (ω j) hj1 hi2 hj2
      have hsep_ij := hWQ_sep i hi j hj hij
      have hhalf : (1 / 2 : ℝ) * (1 / A) ≤ (1 / 2 : ℝ) * ‖ω i - ω j‖ :=
        mul_le_mul_of_nonneg_left hsep_ij (by norm_num)
      have heq_c : c₄ / A = (1 / 2 : ℝ) * (1 / A) := by dsimp [c₄]; ring
      rw [heq_c]
      exact le_trans hhalf hbi
    have hWQ_large : C_K * ρ * A ≤ (WQ.card : ℝ) := by
      have hdeg := hdeg_gt Q hQ
      have hM_pos' : 0 < M_mult := by linarith
      have h1 : C_K₀ * ρ * A / M_mult ≤ deg Q / M_mult :=
        div_le_div_of_nonneg_right (le_of_lt hdeg) (le_of_lt hM_pos')
      have h2 : C_K * ρ * A ≤ C_K₀ * ρ * A / M_mult := by
        rw [le_div_iff₀ hM_pos']
        dsimp [C_K₀]
        have : 0 ≤ ρ * A := by positivity
        nlinarith
      exact le_trans h2 (le_trans h1 hWQ_card)
    have hg := hgreedy WQ u ρ A hρ0 (by linarith) hA2 hAρ hWQ_norm2 hWQ_sep2 hWQ_large
    have hsub_tri : ((WQ ×ˢ (WQ ×ˢ WQ)).filter (fun t =>
        c_area * (ρ * A) ^ ((1 : ℝ) / 2) / A ^ 2 ≤
          |detTri (u t.1) (u t.2.1) (u t.2.2)| / 2)) ⊆ GoodTri Q := by
      intro t ht
      obtain ⟨ht_mem, ht_area⟩ := Finset.mem_filter.mp ht
      obtain ⟨ht1, ht23⟩ := Finset.mem_product.mp ht_mem
      obtain ⟨ht2, ht3⟩ := Finset.mem_product.mp ht23
      refine Finset.mem_filter.mpr ⟨?_, hWQ_pi t.1 ht1, hWQ_pi t.2.1 ht2, hWQ_pi t.2.2 ht3, ht_area⟩
      exact Finset.mem_product.mpr ⟨hWQ_sub ht1, Finset.mem_product.mpr ⟨hWQ_sub ht2, hWQ_sub ht3⟩⟩
    have hcard_tri : (((WQ ×ˢ (WQ ×ˢ WQ)).filter (fun t =>
        c_area * (ρ * A) ^ ((1 : ℝ) / 2) / A ^ 2 ≤
          |detTri (u t.1) (u t.2.1) (u t.2.2)| / 2)).card : ℝ) ≤ ((GoodTri Q).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub_tri
    have hdeg_nn : 0 ≤ deg Q / M_mult := div_nonneg (Nat.cast_nonneg _) (by linarith)
    calc
      (c_tri / M_mult ^ 3) * (deg Q) ^ 3 = c_tri * (deg Q / M_mult) ^ 3 := by ring
      _ ≤ c_tri * (WQ.card : ℝ) ^ 3 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hdeg_nn hWQ_card 3) (le_of_lt hc_tri)
      _ ≤ ((GoodTri Q).card : ℝ) := le_trans hg hcard_tri
  -- Upper bound on fibers: for any `t ∈ B_loc^3`, at most `T^β * h₁` points `Q ∈ S` have `t ∈ GoodTri Q`
  have hTri_fiber : ∀ t ∈ B_loc ×ˢ (B_loc ×ˢ B_loc),
      ((S.filter (fun Q => t ∈ GoodTri Q)).card : ℝ) ≤ T ^ β * h₁ := by
    intro t ht
    by_cases hne : (S.filter (fun Q => t ∈ GoodTri Q)).Nonempty
    · obtain ⟨Q₀, hQ₀⟩ := hne
      obtain ⟨hQ₀S, hQ₀t⟩ := Finset.mem_filter.mp hQ₀
      -- Every `Q' ∈ S` with `t ∈ GoodTri Q'` satisfies `|piProj ω_J (Q' - Q₀)| ≤ h₁`
      have hsub_mult : S.filter (fun Q => t ∈ GoodTri Q) ⊆
          X.filter (fun Q' => |piProj ω_J (Q' - Q₀)| ≤ h₁) := by
        intro Q' hQ'
        obtain ⟨hQ'S, hQ't⟩ := Finset.mem_filter.mp hQ'
        refine Finset.mem_filter.mpr ⟨hSX hQ'S, ?_⟩
        obtain ⟨htB, hQ'1, hQ'2, hQ'3, ht_area⟩ := Finset.mem_filter.mp hQ't
        obtain ⟨_, hQ₀1, hQ₀2, hQ₀3, _⟩ := Finset.mem_filter.mp hQ₀t
        obtain ⟨ht1B, ht23B⟩ := Finset.mem_product.mp htB
        obtain ⟨ht2B, ht3B⟩ := Finset.mem_product.mp ht23B
        have ⟨hω1_sph, hω1_d⟩ := hBloc t.1 ht1B
        have ⟨hω2_sph, hω2_d⟩ := hBloc t.2.1 ht2B
        have ⟨hω3_sph, hω3_d⟩ := hBloc t.2.2 ht3B
        have ⟨hu1_n, hu1_eq⟩ := hchart (ω t.1) hω1_sph hω1_d
        have ⟨hu2_n, hu2_eq⟩ := hchart (ω t.2.1) hω2_sph hω2_d
        have ⟨hu3_n, hu3_eq⟩ := hchart (ω t.2.2) hω3_sph hω3_d
        have harea_pos : 0 < |detTri (u t.1) (u t.2.1) (u t.2.2)| / 2 := by
          have : 0 < c_area * (ρ * A) ^ ((1 : ℝ) / 2) / A ^ 2 := by
            have hρA : 0 < ρ * A := by positivity
            have hpow : 0 < (ρ * A) ^ ((1 : ℝ) / 2) := Real.rpow_pos_of_pos hρA _
            positivity
          linarith
        have hpi_diff : ∀ j : Fin B,
            |piProj (ω j) Q' - s j| ≤ m → |piProj (ω j) Q₀ - s j| ≤ m →
            |piProj (ω j) (Q' - Q₀)| ≤ 2 * m := by
          intro j h1 h2
          rw [piProj_sub_eq]
          have htri : |piProj (ω j) Q' - piProj (ω j) Q₀| ≤
              |piProj (ω j) Q' - s j| + |piProj (ω j) Q₀ - s j| := by
            have : piProj (ω j) Q' - piProj (ω j) Q₀ =
                (piProj (ω j) Q' - s j) - (piProj (ω j) Q₀ - s j) := by ring
            rw [this]
            exact abs_sub _ _
          linarith
        have hp1 : |piProj (Real.sqrt (1 - norm2 (u t.1) ^ 2) • ω_J + (u t.1).1 • e₁ + (u t.1).2 • e₂) (Q' - Q₀)| ≤ 2 * m := by
          dsimp [u]; rw [hu1_eq]; exact hpi_diff t.1 hQ'1 hQ₀1
        have hp2 : |piProj (Real.sqrt (1 - norm2 (u t.2.1) ^ 2) • ω_J + (u t.2.1).1 • e₁ + (u t.2.1).2 • e₂) (Q' - Q₀)| ≤ 2 * m := by
          dsimp [u]; rw [hu2_eq]; exact hpi_diff t.2.1 hQ'2 hQ₀2
        have hp3 : |piProj (Real.sqrt (1 - norm2 (u t.2.2) ^ 2) • ω_J + (u t.2.2).1 • e₁ + (u t.2.2).2 • e₂) (Q' - Q₀)| ≤ 2 * m := by
          dsimp [u]; rw [hu3_eq]; exact hpi_diff t.2.2 hQ'3 hQ₀3
        have hbary := lem_5_5_barycentric_cap ω_J e₁ e₂ hωJ_norm he₁ he₂ ho₁ ho₂ ho₁₂
          ρ C T m hρ0 hρ8 (by linarith) (by linarith) hm
          (u t.1) (u t.2.1) (u t.2.2) hu1_n hu2_n hu3_n harea_pos
          Q' Q₀ (hXball Q' (hSX hQ'S)) (hXball Q₀ (hSX hQ₀S)) hp1 hp2 hp3
        dsimp only at hbary
        have hquot : 6 * ρ ^ 2 / (|detTri (u t.1) (u t.2.1) (u t.2.2)| / 2) ≤
            C₂ * (ρ * A) ^ ((3 : ℝ) / 2) := by
          have hlow_pos : 0 < c_area * (ρ * A) ^ ((1 : ℝ) / 2) / A ^ 2 := by
            have hpow : 0 < (ρ * A) ^ ((1 : ℝ) / 2) := Real.rpow_pos_of_pos (by positivity) _
            positivity
          calc
            6 * ρ ^ 2 / (|detTri (u t.1) (u t.2.1) (u t.2.2)| / 2)
              ≤ 6 * ρ ^ 2 / (c_area * (ρ * A) ^ ((1 : ℝ) / 2) / A ^ 2) :=
                div_le_div_of_nonneg_left (by positivity) hlow_pos ht_area
            _ = (6 / c_area) * ((ρ * A) ^ 2 / (ρ * A) ^ ((1 : ℝ) / 2)) := by
                have hA_ne : A ≠ 0 := by linarith
                have hca_ne : c_area ≠ 0 := ne_of_gt hc_area
                field_simp [hA_ne, hca_ne]
            _ = (6 / c_area) * (ρ * A) ^ ((3 : ℝ) / 2) := by
                congr 1
                have hρA_pos : 0 < ρ * A := by positivity
                rw [← Real.rpow_natCast (ρ * A) 2, ← Real.rpow_sub hρA_pos]
                norm_num
            _ ≤ C₂ * (ρ * A) ^ ((3 : ℝ) / 2) := by
                refine mul_le_mul_of_nonneg_right (le_max_right 1 (6 / c_area)) ?_
                exact Real.rpow_nonneg (by positivity) _
        calc
          |piProj ω_J (Q' - Q₀)| ≤
              (6 * ρ ^ 2 / (|detTri (u t.1) (u t.2.1) (u t.2.2)| / 2)) *
                (2 * m + 8 * C * T * ρ ^ 2) := hbary
          _ ≤ (C₂ * (ρ * A) ^ ((3 : ℝ) / 2)) * (2 * m + 8 * C * T * ρ ^ 2) :=
              mul_le_mul_of_nonneg_right hquot (by positivity)
          _ = h₁ := by dsimp [h₁]; ring
      have hcard_sub : (S.filter (fun Q => t ∈ GoodTri Q)).card ≤ projMult X h₁ Q₀ ω_J :=
        Finset.card_le_card hsub_mult
      exact le_trans (by exact_mod_cast hcard_sub) (hgood_h1 Q₀ hQ₀S)
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      rw [hne, Finset.card_empty, Nat.cast_zero]
      have : 0 < T ^ β := Real.rpow_pos_of_pos (by linarith) _
      positivity
  -- Sum double-counting over `(Q, t)`
  have hsum_double :
      ∑ Q ∈ S, ((GoodTri Q).card : ℝ) ≤ T ^ β * h₁ * (B_loc.card : ℝ) ^ 3 := by
    have hswap : (∑ Q ∈ S, (GoodTri Q).card) =
        ∑ t ∈ B_loc ×ˢ (B_loc ×ˢ B_loc), (S.filter (fun Q => t ∈ GoodTri Q)).card := by
      have h1 : ∀ Q ∈ S, (GoodTri Q).card =
          ∑ t ∈ B_loc ×ˢ (B_loc ×ˢ B_loc), (if t ∈ GoodTri Q then (1 : ℕ) else 0) := by
        intro Q _
        rw [Finset.sum_boole]
        have hsub : (B_loc ×ˢ (B_loc ×ˢ B_loc)).filter (fun t => t ∈ GoodTri Q) = GoodTri Q := by
          ext t
          simp only [Finset.mem_filter, and_iff_right_iff_imp]
          exact fun ht => (Finset.mem_filter.mp ht).1
        simp [hsub]
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => ?_
      simp [Finset.sum_boole]
    have hswap_R : (∑ Q ∈ S, ((GoodTri Q).card : ℝ)) =
        ∑ t ∈ B_loc ×ˢ (B_loc ×ˢ B_loc), ((S.filter (fun Q => t ∈ GoodTri Q)).card : ℝ) := by
      exact_mod_cast hswap
    rw [hswap_R]
    calc
      ∑ t ∈ B_loc ×ˢ (B_loc ×ˢ B_loc), ((S.filter (fun Q => t ∈ GoodTri Q)).card : ℝ)
        ≤ ∑ _t ∈ B_loc ×ˢ (B_loc ×ˢ B_loc), (T ^ β * h₁) := Finset.sum_le_sum hTri_fiber
      _ = ((B_loc ×ˢ (B_loc ×ˢ B_loc)).card : ℝ) * (T ^ β * h₁) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ = T ^ β * h₁ * (B_loc.card : ℝ) ^ 3 := by
          simp [Finset.card_product]
          ring
  -- Combine with `sum_cube_holder`
  have hcube_sum : (c_tri / M_mult ^ 3) * (∑ Q ∈ S, deg Q) ^ 3 ≤
      (S.card : ℝ) ^ 2 * (T ^ β * h₁ * (B_loc.card : ℝ) ^ 3) := by
    have hhold := sum_cube_holder S deg (fun Q _ => Nat.cast_nonneg _)
    have hsum_low : (c_tri / M_mult ^ 3) * ∑ Q ∈ S, (deg Q) ^ 3 ≤ ∑ Q ∈ S, ((GoodTri Q).card : ℝ) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum hTri_lower
    have hcoef_nn : 0 ≤ c_tri / M_mult ^ 3 := by positivity
    calc
      (c_tri / M_mult ^ 3) * (∑ Q ∈ S, deg Q) ^ 3
        ≤ (c_tri / M_mult ^ 3) * ((S.card : ℝ) ^ 2 * ∑ Q ∈ S, (deg Q) ^ 3) :=
          mul_le_mul_of_nonneg_left hhold hcoef_nn
      _ = (S.card : ℝ) ^ 2 * ((c_tri / M_mult ^ 3) * ∑ Q ∈ S, (deg Q) ^ 3) := by ring
      _ ≤ (S.card : ℝ) ^ 2 * ∑ Q ∈ S, ((GoodTri Q).card : ℝ) :=
          mul_le_mul_of_nonneg_left hsum_low (sq_nonneg _)
      _ ≤ (S.card : ℝ) ^ 2 * (T ^ β * h₁ * (B_loc.card : ℝ) ^ 3) :=
          mul_le_mul_of_nonneg_left hsum_double (sq_nonneg _)
  have hTβ_pos : 0 < T ^ β := Real.rpow_pos_of_pos (by linarith) _
  have hcube_le : (∑ Q ∈ S, deg Q) ^ 3 ≤
      (C_cell * (T ^ β * h₀) ^ ((2 : ℝ) / 3) * (T ^ β * h₁) ^ ((1 : ℝ) / 3) * (B_loc.card : ℝ)) ^ 3 := by
    have h1 : (∑ Q ∈ S, deg Q) ^ 3 ≤
        (M_mult ^ 3 / c_tri) * (T ^ β * h₀) ^ 2 * (T ^ β * h₁) * (B_loc.card : ℝ) ^ 3 := by
      have hdiv : (∑ Q ∈ S, deg Q) ^ 3 ≤
          (M_mult ^ 3 / c_tri) * ((S.card : ℝ) ^ 2 * (T ^ β * h₁ * (B_loc.card : ℝ) ^ 3)) := by
        have hM3_pos : 0 < M_mult ^ 3 := by positivity
        have hmul := mul_le_mul_of_nonneg_left hcube_sum (le_of_lt (div_pos hM3_pos hc_tri))
        have hcancel : (M_mult ^ 3 / c_tri) * ((c_tri / M_mult ^ 3) * (∑ Q ∈ S, deg Q) ^ 3) =
            (∑ Q ∈ S, deg Q) ^ 3 := by
          have hc_ne : c_tri ≠ 0 := ne_of_gt hc_tri
          have hM_ne : M_mult ^ 3 ≠ 0 := ne_of_gt hM3_pos
          field_simp [hc_ne, hM_ne]
        linarith
      have hS_sq : (S.card : ℝ) ^ 2 ≤ (T ^ β * h₀) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hScard 2
      have hfac_nn : 0 ≤ (M_mult ^ 3 / c_tri) * (T ^ β * h₁ * (B_loc.card : ℝ) ^ 3) := by positivity
      calc
        (∑ Q ∈ S, deg Q) ^ 3
          ≤ (M_mult ^ 3 / c_tri) * ((S.card : ℝ) ^ 2 * (T ^ β * h₁ * (B_loc.card : ℝ) ^ 3)) := hdiv
        _ = (S.card : ℝ) ^ 2 * ((M_mult ^ 3 / c_tri) * (T ^ β * h₁ * (B_loc.card : ℝ) ^ 3)) := by ring
        _ ≤ (T ^ β * h₀) ^ 2 * ((M_mult ^ 3 / c_tri) * (T ^ β * h₁ * (B_loc.card : ℝ) ^ 3)) :=
            mul_le_mul_of_nonneg_right hS_sq hfac_nn
        _ = (M_mult ^ 3 / c_tri) * (T ^ β * h₀) ^ 2 * (T ^ β * h₁) * (B_loc.card : ℝ) ^ 3 := by ring
    have hC3 : M_mult ^ 3 / c_tri ≤ C_cell ^ 3 := by
      have hc1 : (M_mult ^ 3 / c_tri) ^ ((1 : ℝ) / 3) ≤ C_cell := by
        dsimp [C_cell]; linarith
      have hc2 : ((M_mult ^ 3 / c_tri) ^ ((1 : ℝ) / 3)) ^ 3 = M_mult ^ 3 / c_tri := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        norm_num
      rw [← hc2]
      exact pow_le_pow_left₀ (Real.rpow_nonneg (by positivity) _) hc1 3
    have hrpow1 : ((T ^ β * h₀) ^ ((2 : ℝ) / 3)) ^ 3 = (T ^ β * h₀) ^ 2 := by
      rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (by positivity)]
      have h23 : (2 : ℝ) / 3 * (3 : ℕ) = (2 : ℕ) := by norm_num
      rw [h23, Real.rpow_natCast]
    have hrpow2 : ((T ^ β * h₁) ^ ((1 : ℝ) / 3)) ^ 3 = T ^ β * h₁ := by
      rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (by positivity)]
      have h13 : (1 : ℝ) / 3 * (3 : ℕ) = 1 := by norm_num
      rw [h13, Real.rpow_one]
    calc
      (∑ Q ∈ S, deg Q) ^ 3
        ≤ (M_mult ^ 3 / c_tri) * (T ^ β * h₀) ^ 2 * (T ^ β * h₁) * (B_loc.card : ℝ) ^ 3 := h1
      _ ≤ C_cell ^ 3 * (T ^ β * h₀) ^ 2 * (T ^ β * h₁) * (B_loc.card : ℝ) ^ 3 := by
          gcongr
      _ = C_cell ^ 3 * ((T ^ β * h₀) ^ ((2 : ℝ) / 3)) ^ 3 *
            ((T ^ β * h₁) ^ ((1 : ℝ) / 3)) ^ 3 * (B_loc.card : ℝ) ^ 3 := by
          rw [hrpow1, hrpow2]
      _ = (C_cell * (T ^ β * h₀) ^ ((2 : ℝ) / 3) * (T ^ β * h₁) ^ ((1 : ℝ) / 3) * (B_loc.card : ℝ)) ^ 3 := by
          ring
  -- Extract cube root for nonneg quantities
  by_contra hlt
  push Not at hlt
  have hRHS_nn : 0 ≤ C_cell * (T ^ β * h₀) ^ ((2 : ℝ) / 3) * (T ^ β * h₁) ^ ((1 : ℝ) / 3) * (B_loc.card : ℝ) := by
    positivity
  have hpow_gt :
      (C_cell * (T ^ β * h₀) ^ ((2 : ℝ) / 3) * (T ^ β * h₁) ^ ((1 : ℝ) / 3) * (B_loc.card : ℝ)) ^ 3 <
      (∑ Q ∈ S, deg Q) ^ 3 :=
    pow_lt_pow_left₀ hlt hRHS_nn (by norm_num)
  linarith

/-! ### Large-`T` reduction and main proof of Proposition 5.6 / Theorem 1.7(ii) -/

set_option maxHeartbeats 800000 in
/-- Large-`T` core of `thm_1_7_ii_from_mult`: there exist a threshold `T₀ ≥ 16` and constant
`C_large > 0` such that the estimate holds for all `T ≥ T₀`. -/
private lemma thm_1_7_ii_large_T
    (hMult : AvgProjMult3D)
    (C C' C₀ c_sep : ℝ) (hC : 1 ≤ C) (hC' : C ≤ C') (hC₀ : 1 ≤ C₀) (hcsep : 0 < c_sep) :
    ∃ (T₀ C_large : ℝ), 16 ≤ T₀ ∧ 0 < C_large ∧
      ∀ (T A : ℝ) (X : Finset (Param 3)) (Θ : Finset (Space 3))
        (B : ℕ) (ω : Fin B → Space 3) (s : Fin B → ℝ),
        T₀ ≤ T →
        T ^ ((49 : ℝ) / 100) ≤ A → A ≤ T ^ ((1 : ℝ) / 2) →
        (∀ Q ∈ X, Q ∈ paramBall 0 (C * T)) →
        FrostmanBallBound (C * T ^ ((1 : ℝ) / 100)) (C' * T) X →
        (∀ θ ∈ Θ, θ ∈ unitSphere 3) →
        IsSeparated (c_sep / A) Θ →
        (∀ j : Fin B, ω j ∈ unitSphere 3) →
        (((X ×ˢ Θ).filter (fun p =>
          ∃ j : Fin B, ‖ω j - p.2‖ ≤ C₀ / A ∧ |piProj (ω j) p.1 - s j| ≤ T ^ ((1 : ℝ) / 16))).card : ℝ)
          ≤ C_large * A ^ 2 * T ^ (-(1 : ℝ) / 25) * ((X.card : ℝ) + (B : ℝ)) := by
  obtain ⟨C₂, C_K₀, C_cell, hC₂, hCK₀, hCcell, hcell⟩ :=
    local_high_degree_cell_bound C C₀ c_sep hC hC₀ hcsep
  obtain ⟨C_bad, hCbad, hgood_centers⟩ := exists_good_cap_centers hMult C C' hC hC'
  obtain ⟨C_cap, hCcap, hcap⟩ := lem_5_2_spherical_cap_count c_sep hcsep
  obtain ⟨C_cap_half, hCcap_half, hcap_half⟩ := lem_5_2_spherical_cap_count (1 / 2) (by norm_num)
  -- Choose threshold `T₀` large enough so that `ρ ≤ 1/8`, `C₀/A ≤ ρ/4`, `h₀ ≤ T`, `h₁ ≤ T`
  let T₀ : ℝ := max (max 512 ((4 * C) ^ 3)) (max ((10 * C * C₂) ^ 3) ((4 * C₀) ^ 10))
  have hT₀_512 : 512 ≤ T₀ := le_trans (le_max_left _ _) (le_max_left _ _)
  have hT₀_16 : 16 ≤ T₀ := by linarith
  let C_X : ℝ := C_cap * C_bad + 4 * C_cap_half * C_K₀
  let C_B : ℝ := 27 * C_cap_half * C_cell * (4 * C) ^ ((2 : ℝ) / 3) * (10 * C * C₂) ^ ((1 : ℝ) / 3)
  let C_large : ℝ := max C_X C_B + 1
  have hCX_nn : 0 ≤ C_X := by positivity
  have hCB_nn : 0 ≤ C_B := by positivity
  have hClarge : 0 < C_large := by
    have : 0 ≤ max C_X C_B := le_trans hCX_nn (le_max_left _ _)
    linarith
  refine ⟨T₀, C_large, hT₀_16, hClarge, ?_⟩
  intro T A X Θ B ω s hTT₀ hA_low hA_high hXball hXfrost hΘsph hΘsep hωsph
  have hT512 : 512 ≤ T := le_trans hT₀_512 hTT₀
  have hT16 : 16 ≤ T := by linarith
  have hT2 : 2 ≤ T := by linarith
  have hT_pos : 0 < T := by linarith
  let ρ : ℝ := T ^ (-(1 : ℝ) / 3)
  let β : ℝ := (1 : ℝ) / 10
  let m : ℝ := T ^ ((1 : ℝ) / 16)
  have hρ0 : 0 < ρ := Real.rpow_pos_of_pos hT_pos _
  have hm0 : 0 ≤ m := Real.rpow_nonneg (le_of_lt hT_pos) _
  have hT13 : 8 ≤ T ^ ((1 : ℝ) / 3) := by
    have h8 : (8 : ℝ) = (512 : ℝ) ^ ((1 : ℝ) / 3) := by
      have : (512 : ℝ) = (8 : ℝ) ^ (3 : ℕ) := by norm_num
      rw [this, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [h8]
    exact Real.rpow_le_rpow (by norm_num) hT512 (by norm_num)
  have hρ8 : ρ ≤ 1 / 8 := by
    have hinv : ρ = (T ^ ((1 : ℝ) / 3))⁻¹ := by
      dsimp only [ρ]
      rw [show (-(1 : ℝ) / 3) = -((1 : ℝ) / 3) by ring, Real.rpow_neg (le_of_lt hT_pos)]
    rw [hinv, show (1 / 8 : ℝ) = (8 : ℝ)⁻¹ by norm_num]
    exact inv_anti₀ (by norm_num) hT13
  have hA_pos : 0 < A := lt_of_lt_of_le (Real.rpow_pos_of_pos hT_pos _) hA_low
  have hA2 : 2 ≤ A := by
    have h1 : (2 : ℝ) ≤ T ^ ((49 : ℝ) / 100) := by
      have h2 : (2 : ℝ) = (512 : ℝ) ^ ((1 : ℝ) / 9) := by
        have : (512 : ℝ) = (2 : ℝ) ^ (9 : ℕ) := by norm_num
        rw [this, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        norm_num
      calc
        (2 : ℝ) = (512 : ℝ) ^ ((1 : ℝ) / 9) := h2
        _ ≤ T ^ ((1 : ℝ) / 9) := Real.rpow_le_rpow (by norm_num) hT512 (by norm_num)
        _ ≤ T ^ ((49 : ℝ) / 100) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    exact le_trans h1 hA_low
  have hρA_ge : T ^ ((47 : ℝ) / 300) ≤ ρ * A := by
    calc
      T ^ ((47 : ℝ) / 300) = T ^ (-(1 : ℝ) / 3 + (49 : ℝ) / 100) := by congr 1; norm_num
      _ = ρ * T ^ ((49 : ℝ) / 100) := Real.rpow_add hT_pos _ _
      _ ≤ ρ * A := mul_le_mul_of_nonneg_left hA_low (le_of_lt hρ0)
  have hρA_ge1 : 1 ≤ ρ * A := le_trans (Real.one_le_rpow (by linarith) (by norm_num)) hρA_ge
  have h1A_le_ρ : 1 / A ≤ ρ := by
    rw [div_le_iff₀ hA_pos]
    linarith
  have hρA_le : ρ * A ≤ T ^ ((1 : ℝ) / 6) := by
    calc
      ρ * A ≤ ρ * T ^ ((1 : ℝ) / 2) := mul_le_mul_of_nonneg_left hA_high (le_of_lt hρ0)
      _ = T ^ (-(1 : ℝ) / 3 + (1 : ℝ) / 2) := (Real.rpow_add hT_pos _ _).symm
      _ = T ^ ((1 : ℝ) / 6) := by congr 1; norm_num
  have hC0A_le : C₀ / A ≤ ρ / 4 := by
    have h4C0 : 4 * C₀ ≤ T ^ ((1 : ℝ) / 10) := by
      have hT_c0 : (4 * C₀) ^ 10 ≤ T :=
        le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hTT₀
      have h1 : 4 * C₀ = ((4 * C₀) ^ (10 : ℕ)) ^ ((1 : ℝ) / 10) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        norm_num
      rw [h1]
      exact Real.rpow_le_rpow (by positivity) hT_c0 (by norm_num)
    have hT10_le : T ^ ((1 : ℝ) / 10) ≤ ρ * A :=
      le_trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)) hρA_ge
    rw [div_le_div_iff₀ hA_pos (by norm_num)]
    nlinarith
  -- Scales `h₀` and `h₁`
  let h₀ : ℝ := 4 * C * T * ρ
  let h₁ : ℝ := C₂ * (2 * m + 8 * C * T * ρ ^ 2) * (ρ * A) ^ ((3 : ℝ) / 2)
  have hTρ_eq : T * ρ = T ^ ((2 : ℝ) / 3) := by
    calc
      T * ρ = T ^ (1 : ℝ) * T ^ (-(1 : ℝ) / 3) := by rw [Real.rpow_one]
      _ = T ^ ((1 : ℝ) + -(1 : ℝ) / 3) := (Real.rpow_add hT_pos _ _).symm
      _ = T ^ ((2 : ℝ) / 3) := by congr 1; norm_num
  have hTρ2_eq : T * ρ ^ 2 = T ^ ((1 : ℝ) / 3) := by
    have hρ2 : ρ ^ 2 = T ^ (-(2 : ℝ) / 3) := by
      dsimp only [ρ]
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (le_of_lt hT_pos)]
      congr 1; norm_num
    rw [hρ2]
    calc
      T * T ^ (-(2 : ℝ) / 3) = T ^ (1 : ℝ) * T ^ (-(2 : ℝ) / 3) := by rw [Real.rpow_one]
      _ = T ^ ((1 : ℝ) + -(2 : ℝ) / 3) := (Real.rpow_add hT_pos _ _).symm
      _ = T ^ ((1 : ℝ) / 3) := by congr 1; norm_num
  have hh₀_1 : 1 ≤ h₀ := by
    dsimp only [h₀]
    rw [mul_assoc, hTρ_eq]
    have : (1 : ℝ) ≤ T ^ ((2 : ℝ) / 3) := Real.one_le_rpow (by linarith) (by norm_num)
    nlinarith
  have hh₀_T : h₀ ≤ T := by
    have h4C : 4 * C ≤ T ^ ((1 : ℝ) / 3) := by
      have hTc : (4 * C) ^ 3 ≤ T :=
        le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hTT₀
      have h1 : 4 * C = ((4 * C) ^ (3 : ℕ)) ^ ((1 : ℝ) / 3) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        norm_num
      rw [h1]
      exact Real.rpow_le_rpow (by positivity) hTc (by norm_num)
    have h4Cρ : 4 * C * ρ ≤ 1 := by
      have hinv : ρ = (T ^ ((1 : ℝ) / 3))⁻¹ := by
        dsimp only [ρ]
        rw [show (-(1 : ℝ) / 3) = -((1 : ℝ) / 3) by ring, Real.rpow_neg (le_of_lt hT_pos)]
      rw [hinv, ← div_eq_mul_inv, div_le_one (Real.rpow_pos_of_pos hT_pos _)]
      exact h4C
    dsimp only [h₀]
    nlinarith
  have hm_le_Tρ2 : m ≤ T * ρ ^ 2 := by
    rw [hTρ2_eq]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hm_le_CTρ : m ≤ C * T * ρ := by
    have h1 : T * ρ ^ 2 ≤ T * ρ := by
      rw [hTρ2_eq, hTρ_eq]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have h2 : 0 ≤ T * ρ := by positivity
    nlinarith
  have hh₁_1 : 1 ≤ h₁ := by
    dsimp only [h₁]
    have h1 : 1 ≤ 2 * m + 8 * C * T * ρ ^ 2 := by
      have h2 : (1 : ℝ) ≤ T * ρ ^ 2 := by
        rw [hTρ2_eq]; exact Real.one_le_rpow (by linarith) (by norm_num)
      nlinarith
    have h2 : 1 ≤ (ρ * A) ^ ((3 : ℝ) / 2) := Real.one_le_rpow hρA_ge1 (by norm_num)
    have h3 : 1 ≤ C₂ * (2 * m + 8 * C * T * ρ ^ 2) := one_le_mul_of_one_le_of_one_le hC₂ h1
    exact one_le_mul_of_one_le_of_one_le h3 h2
  have hh₁_le : h₁ ≤ 10 * C * C₂ * T ^ ((7 : ℝ) / 12) := by
    have hinner : 2 * m + 8 * C * T * ρ ^ 2 ≤ 10 * C * T ^ ((1 : ℝ) / 3) := by
      have h1 : m ≤ C * (T * ρ ^ 2) := by
        have : 0 ≤ T * ρ ^ 2 := by positivity
        nlinarith
      rw [hTρ2_eq] at h1
      calc
        2 * m + 8 * C * T * ρ ^ 2 = 2 * m + 8 * C * (T * ρ ^ 2) := by ring
        _ = 2 * m + 8 * C * T ^ ((1 : ℝ) / 3) := by rw [hTρ2_eq]
        _ ≤ 2 * (C * T ^ ((1 : ℝ) / 3)) + 8 * C * T ^ ((1 : ℝ) / 3) := by linarith
        _ = 10 * C * T ^ ((1 : ℝ) / 3) := by ring
    have hpow : (ρ * A) ^ ((3 : ℝ) / 2) ≤ T ^ ((1 : ℝ) / 4) := by
      calc
        (ρ * A) ^ ((3 : ℝ) / 2) ≤ (T ^ ((1 : ℝ) / 6)) ^ ((3 : ℝ) / 2) :=
          Real.rpow_le_rpow (by positivity) hρA_le (by norm_num)
        _ = T ^ ((1 : ℝ) / 6 * ((3 : ℝ) / 2)) := (Real.rpow_mul (le_of_lt hT_pos) _ _).symm
        _ = T ^ ((1 : ℝ) / 4) := by congr 1; norm_num
    calc
      h₁ = C₂ * (2 * m + 8 * C * T * ρ ^ 2) * (ρ * A) ^ ((3 : ℝ) / 2) := rfl
      _ ≤ C₂ * (10 * C * T ^ ((1 : ℝ) / 3)) * T ^ ((1 : ℝ) / 4) := by
          gcongr
      _ = 10 * C * C₂ * (T ^ ((1 : ℝ) / 3) * T ^ ((1 : ℝ) / 4)) := by ring
      _ = 10 * C * C₂ * T ^ ((7 : ℝ) / 12) := by
          rw [← Real.rpow_add hT_pos]
          congr 2; norm_num
  have hh₁_T : h₁ ≤ T := by
    have h10 : 10 * C * C₂ ≤ T ^ ((1 : ℝ) / 3) := by
      have hTc : (10 * C * C₂) ^ 3 ≤ T :=
        le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hTT₀
      have h1 : 10 * C * C₂ = ((10 * C * C₂) ^ (3 : ℕ)) ^ ((1 : ℝ) / 3) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        norm_num
      rw [h1]
      exact Real.rpow_le_rpow (by positivity) hTc (by norm_num)
    calc
      h₁ ≤ 10 * C * C₂ * T ^ ((7 : ℝ) / 12) := hh₁_le
      _ ≤ T ^ ((1 : ℝ) / 3) * T ^ ((7 : ℝ) / 12) :=
          mul_le_mul_of_nonneg_right h10 (Real.rpow_nonneg (le_of_lt hT_pos) _)
      _ = T ^ ((11 : ℝ) / 12) := by rw [← Real.rpow_add hT_pos]; congr 1; norm_num
      _ ≤ T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = T := Real.rpow_one T
  -- Construct maximal `(ρ / 2)`-separated net `Net` on `𝕊²` and select Markov centers
  obtain ⟨Net, hNet_sph, hNet_sep, hNet_cov⟩ :=
    exists_maximal_separated_unitSphere (ρ / 2) (by linarith) (by linarith)
  obtain ⟨center, hcenter_sub, hbad_bound⟩ :=
    hgood_centers T h₀ h₁ X Net hT16 hρ0 hρ8 hh₀_1 hh₀_T hh₁_1 hh₁_T
      hXball hXfrost hNet_sph hNet_sep
  -- Useful cardinality bounds on `Net` and on each cap `Θ_J`
  have hAρ_inv : 2 ≤ 1 / ρ := by
    rw [le_div_iff₀ hρ0]
    linarith
  have hNet_sep_half : IsSeparated ((1 / 2 : ℝ) / (1 / ρ)) Net := by
    have : (1 / 2 : ℝ) / (1 / ρ) = ρ / 2 := by field_simp
    rw [this]
    exact hNet_sep
  have hNet_card : (Net.card : ℝ) ≤ 4 * C_cap_half * ρ ^ (-2 : ℝ) := by
    obtain ⟨u₀, hu₀⟩ := unitSphere_nonempty
    have hr2 : 1 / (1 / ρ) ≤ (2 : ℝ) := by rw [one_div_one_div]; linarith
    have h1 := hcap_half (1 / ρ) hAρ_inv Net hNet_sph hNet_sep_half u₀ hu₀ 2 hr2
    have hfilt : Net.filter (fun u => ‖u - u₀‖ ≤ 2) = Net := by
      rw [Finset.filter_eq_self]
      intro u hu
      exact norm_sub_unitSphere_le_two (hNet_sph u hu) hu₀
    rw [hfilt] at h1
    have hpow : (1 / ρ) ^ 2 = ρ ^ (-2 : ℝ) := by
      rw [one_div, inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg (le_of_lt hρ0)]
      norm_num
    rw [hpow] at h1
    linarith
  -- Cap slices `Θ_J ω₀` and global pair count decomposition
  let Θ_J : Space 3 → Finset (Space 3) := fun ω₀ => Θ.filter (fun θ => ‖θ - ω₀‖ ≤ ρ)
  have hΘJ_card : ∀ ω₀ ∈ Net, ((Θ_J ω₀).card : ℝ) ≤ C_cap * ρ ^ 2 * A ^ 2 := by
    intro ω₀ hω₀
    have h1 := hcap A hA2 Θ hΘsph hΘsep ω₀ (hNet_sph ω₀ hω₀) ρ h1A_le_ρ
    exact h1
  let isCounted : Param 3 → Space 3 → Prop := fun Q θ =>
    ∃ j : Fin B, ‖ω j - θ‖ ≤ C₀ / A ∧ |piProj (ω j) Q - s j| ≤ m
  let isBad : Param 3 → Space 3 → Prop := fun Q ω₀ =>
    T ^ β * h₀ < (projMult X h₀ Q (center ω₀) : ℝ) ∨
    T ^ β * h₁ < (projMult X h₁ Q (center ω₀) : ℝ)
  -- Every counted `(Q, θ)` falls into `Θ_J ω₀` for some `ω₀ ∈ Net`
  have htotal_split :
      (((X ×ˢ Θ).filter (fun p => isCounted p.1 p.2)).card : ℝ) ≤
      ∑ ω₀ ∈ Net, (((X ×ˢ Θ_J ω₀).filter (fun p => isCounted p.1 p.2)).card : ℝ) := by
    have hsub : (X ×ˢ Θ).filter (fun p => isCounted p.1 p.2) ⊆
        Net.biUnion (fun ω₀ => (X ×ˢ Θ_J ω₀).filter (fun p => isCounted p.1 p.2)) := by
      intro p hp
      obtain ⟨hpXT, hpc⟩ := Finset.mem_filter.mp hp
      obtain ⟨hpX, hpΘ⟩ := Finset.mem_product.mp hpXT
      obtain ⟨ω₀, hω₀Net, hθd⟩ := hNet_cov p.2 (hΘsph p.2 hpΘ)
      refine Finset.mem_biUnion.mpr ⟨ω₀, hω₀Net, Finset.mem_filter.mpr ⟨?_, hpc⟩⟩
      exact Finset.mem_product.mpr ⟨hpX, Finset.mem_filter.mpr ⟨hpΘ, by linarith⟩⟩
    have hcard : ((X ×ˢ Θ).filter (fun p => isCounted p.1 p.2)).card ≤
        ∑ ω₀ ∈ Net, ((X ×ˢ Θ_J ω₀).filter (fun p => isCounted p.1 p.2)).card :=
      le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
    exact_mod_cast hcard
  -- For each `ω₀ ∈ Net`, split `X` into Bad, Good-Low-Degree, and Good-High-Degree
  let deg_at : Space 3 → Param 3 → ℝ := fun ω₀ Q =>
    (((Θ_J ω₀).filter (fun θ => isCounted Q θ)).card : ℝ)
  have hcap_split : ∀ ω₀ ∈ Net,
      (((X ×ˢ Θ_J ω₀).filter (fun p => isCounted p.1 p.2)).card : ℝ) ≤
      ((X.filter (fun Q => isBad Q ω₀)).card : ℝ) * (C_cap * ρ ^ 2 * A ^ 2) +
      (X.card : ℝ) * (C_K₀ * ρ * A) +
      ∑ Q ∈ X.filter (fun Q => ¬ isBad Q ω₀ ∧ C_K₀ * ρ * A < deg_at ω₀ Q), deg_at ω₀ Q := by
    intro ω₀ hω₀
    have hrew : (((X ×ˢ Θ_J ω₀).filter (fun p => isCounted p.1 p.2)).card : ℝ) =
        ∑ Q ∈ X, deg_at ω₀ Q := by
      have hnat : ((X ×ˢ Θ_J ω₀).filter (fun p => isCounted p.1 p.2)).card =
          ∑ Q ∈ X, ((Θ_J ω₀).filter (fun θ => isCounted Q θ)).card := by
        rw [Finset.card_filter, Finset.sum_product]
        refine Finset.sum_congr rfl fun Q _ => ?_
        rw [Finset.card_filter]
      dsimp only [deg_at]
      exact_mod_cast hnat
    rw [hrew]
    rw [← Finset.sum_filter_add_sum_filter_not X (fun Q => isBad Q ω₀)]
    have h1 : ∑ Q ∈ X.filter (fun Q => isBad Q ω₀), deg_at ω₀ Q ≤
        ((X.filter (fun Q => isBad Q ω₀)).card : ℝ) * (C_cap * ρ ^ 2 * A ^ 2) := by
      calc
        ∑ Q ∈ X.filter (fun Q => isBad Q ω₀), deg_at ω₀ Q
          ≤ ∑ _Q ∈ X.filter (fun Q => isBad Q ω₀), (C_cap * ρ ^ 2 * A ^ 2) := by
            refine Finset.sum_le_sum fun Q _ => ?_
            have hle : (((Θ_J ω₀).filter (fun θ => isCounted Q θ)).card : ℝ) ≤ ((Θ_J ω₀).card : ℝ) := by
              exact_mod_cast Finset.card_filter_le _ _
            exact le_trans hle (hΘJ_card ω₀ hω₀)
        _ = ((X.filter (fun Q => isBad Q ω₀)).card : ℝ) * (C_cap * ρ ^ 2 * A ^ 2) := by
            simp [Finset.sum_const, nsmul_eq_mul]
    have hgood_split :
        ∑ Q ∈ X.filter (fun Q => ¬ isBad Q ω₀), deg_at ω₀ Q =
        ∑ Q ∈ X.filter (fun Q => ¬ isBad Q ω₀ ∧ C_K₀ * ρ * A < deg_at ω₀ Q), deg_at ω₀ Q +
        ∑ Q ∈ X.filter (fun Q => ¬ isBad Q ω₀ ∧ ¬ (C_K₀ * ρ * A < deg_at ω₀ Q)), deg_at ω₀ Q := by
      rw [← Finset.sum_filter_add_sum_filter_not
        (X.filter (fun Q => ¬ isBad Q ω₀)) (fun Q => C_K₀ * ρ * A < deg_at ω₀ Q)]
      simp only [Finset.filter_filter]
    have h2 : ∑ Q ∈ X.filter (fun Q => ¬ isBad Q ω₀ ∧ ¬ (C_K₀ * ρ * A < deg_at ω₀ Q)), deg_at ω₀ Q ≤
        (X.card : ℝ) * (C_K₀ * ρ * A) := by
      calc
        ∑ Q ∈ X.filter (fun Q => ¬ isBad Q ω₀ ∧ ¬ (C_K₀ * ρ * A < deg_at ω₀ Q)), deg_at ω₀ Q
          ≤ ∑ _Q ∈ X.filter (fun Q => ¬ isBad Q ω₀ ∧ ¬ (C_K₀ * ρ * A < deg_at ω₀ Q)),
              (C_K₀ * ρ * A) := by
            refine Finset.sum_le_sum fun Q hQ => ?_
            have hle := (Finset.mem_filter.mp hQ).2.2
            linarith
        _ = ((X.filter (fun Q => ¬ isBad Q ω₀ ∧ ¬ (C_K₀ * ρ * A < deg_at ω₀ Q))).card : ℝ) *
              (C_K₀ * ρ * A) := by simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (X.card : ℝ) * (C_K₀ * ρ * A) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact_mod_cast Finset.card_filter_le _ _
    linarith
  -- Exponent comparisons with `A ^ 2 * T ^ (-1/25)`
  have hA2T_ge : T ^ ((94 : ℝ) / 100) ≤ A ^ 2 * T ^ (-(1 : ℝ) / 25) := by
    have hA2_low : T ^ ((98 : ℝ) / 100) ≤ A ^ 2 := by
      have h1 : (T ^ ((49 : ℝ) / 100)) ^ 2 = T ^ ((98 : ℝ) / 100) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (le_of_lt hT_pos)]
        congr 1; norm_num
      rw [← h1]
      exact pow_le_pow_left₀ (Real.rpow_nonneg (le_of_lt hT_pos) _) hA_low 2
    calc
      T ^ ((94 : ℝ) / 100) = T ^ ((98 : ℝ) / 100 + -(1 : ℝ) / 25) := by congr 1; norm_num
      _ = T ^ ((98 : ℝ) / 100) * T ^ (-(1 : ℝ) / 25) := Real.rpow_add hT_pos _ _
      _ ≤ A ^ 2 * T ^ (-(1 : ℝ) / 25) :=
          mul_le_mul_of_nonneg_right hA2_low (Real.rpow_nonneg (le_of_lt hT_pos) _)
  -- Term 1 (Bad pairs summed over `Net`)
  have hTerm1 :
      ∑ ω₀ ∈ Net, ((X.filter (fun Q => isBad Q ω₀)).card : ℝ) * (C_cap * ρ ^ 2 * A ^ 2) ≤
      C_cap * C_bad * A ^ 2 * T ^ (-(1 : ℝ) / 25) * (X.card : ℝ) := by
    rw [← Finset.sum_mul]
    have hsum_bad : ∑ ω₀ ∈ Net, ((X.filter (fun Q => isBad Q ω₀)).card : ℝ) =
        (((X ×ˢ Net).filter (fun p => isBad p.1 p.2)).card : ℝ) := by
      have hnat : ∑ ω₀ ∈ Net, (X.filter (fun Q => isBad Q ω₀)).card =
          ((X ×ˢ Net).filter (fun p => isBad p.1 p.2)).card := by
        rw [Finset.card_filter, Finset.sum_product_right]
        refine Finset.sum_congr rfl fun ω₀ _ => ?_
        rw [Finset.card_filter]
      exact_mod_cast hnat
    rw [hsum_bad]
    have hcancel : ρ ^ (-2 : ℝ) * ρ ^ 2 = 1 := by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (le_of_lt hρ0),
          Real.rpow_natCast]
      exact inv_mul_cancel₀ (pow_ne_zero 2 (ne_of_gt hρ0))
    calc
      (((X ×ˢ Net).filter (fun p => isBad p.1 p.2)).card : ℝ) * (C_cap * ρ ^ 2 * A ^ 2)
        ≤ (C_bad * ρ ^ (-2 : ℝ) * T ^ (-(1 : ℝ) / 25) * (X.card : ℝ)) *
            (C_cap * ρ ^ 2 * A ^ 2) :=
          mul_le_mul_of_nonneg_right hbad_bound (by positivity)
      _ = C_cap * C_bad * (ρ ^ (-2 : ℝ) * ρ ^ 2) * A ^ 2 * T ^ (-(1 : ℝ) / 25) * (X.card : ℝ) := by
          ring
      _ = C_cap * C_bad * A ^ 2 * T ^ (-(1 : ℝ) / 25) * (X.card : ℝ) := by
          rw [hcancel]; ring
  -- Term 2 (Low-degree pairs summed over `Net`)
  have hTerm2 :
      ∑ _ω₀ ∈ Net, (X.card : ℝ) * (C_K₀ * ρ * A) ≤
      4 * C_cap_half * C_K₀ * A ^ 2 * T ^ (-(1 : ℝ) / 25) * (X.card : ℝ) := by
    rw [Finset.sum_const, nsmul_eq_mul]
    have hρ_pow : ρ ^ (-2 : ℝ) * ρ = T ^ ((1 : ℝ) / 3) := by
      have h1 : ρ ^ (-2 : ℝ) * ρ = ρ ^ (-1 : ℝ) := by
        calc
          ρ ^ (-2 : ℝ) * ρ = ρ ^ (-2 : ℝ) * ρ ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = ρ ^ ((-2 : ℝ) + 1) := (Real.rpow_add hρ0 _ _).symm
          _ = ρ ^ (-1 : ℝ) := by congr 1; norm_num
      rw [h1]
      dsimp only [ρ]
      rw [← Real.rpow_mul (le_of_lt hT_pos)]
      congr 1; norm_num
    have hρinvA : T ^ ((1 : ℝ) / 3) * A ≤ A ^ 2 * T ^ (-(1 : ℝ) / 25) := by
      calc
        T ^ ((1 : ℝ) / 3) * A ≤ T ^ ((1 : ℝ) / 3) * T ^ ((1 : ℝ) / 2) :=
          mul_le_mul_of_nonneg_left hA_high (Real.rpow_nonneg (le_of_lt hT_pos) _)
        _ = T ^ ((5 : ℝ) / 6) := by rw [← Real.rpow_add hT_pos]; congr 1; norm_num
        _ ≤ T ^ ((94 : ℝ) / 100) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        _ ≤ A ^ 2 * T ^ (-(1 : ℝ) / 25) := hA2T_ge
    calc
      (Net.card : ℝ) * ((X.card : ℝ) * (C_K₀ * ρ * A))
        ≤ (4 * C_cap_half * ρ ^ (-2 : ℝ)) * ((X.card : ℝ) * (C_K₀ * ρ * A)) :=
          mul_le_mul_of_nonneg_right hNet_card (by positivity)
      _ = 4 * C_cap_half * C_K₀ * (ρ ^ (-2 : ℝ) * ρ * A) * (X.card : ℝ) := by ring
      _ = 4 * C_cap_half * C_K₀ * (T ^ ((1 : ℝ) / 3) * A) * (X.card : ℝ) := by rw [hρ_pow]
      _ ≤ 4 * C_cap_half * C_K₀ * (A ^ 2 * T ^ (-(1 : ℝ) / 25)) * (X.card : ℝ) := by gcongr
      _ = 4 * C_cap_half * C_K₀ * A ^ 2 * T ^ (-(1 : ℝ) / 25) * (X.card : ℝ) := by ring
  -- Term 3 (High-degree good pairs via interval tiling and `local_high_degree_cell_bound`)
  let cellWeight : ℝ := C_cell * (T ^ β * h₀) ^ ((2 : ℝ) / 3) * (T ^ β * h₁) ^ ((1 : ℝ) / 3)
  have hcellWeight_le : cellWeight ≤
      C_cell * (4 * C) ^ ((2 : ℝ) / 3) * (10 * C * C₂) ^ ((1 : ℝ) / 3) *
        A ^ 2 * T ^ (-(1 : ℝ) / 25) := by
    have hTβ_pos : 0 < T ^ β := Real.rpow_pos_of_pos hT_pos β
    have hfac1 : (T ^ β * h₀) ^ ((2 : ℝ) / 3) =
        (4 * C) ^ ((2 : ℝ) / 3) * T ^ ((46 : ℝ) / 90) := by
      have heq : T ^ β * h₀ = (4 * C) * T ^ ((23 : ℝ) / 30) := by
        dsimp only [h₀, β]
        calc
          T ^ ((1 : ℝ) / 10) * (4 * C * T * ρ) = 4 * C * (T ^ ((1 : ℝ) / 10) * (T * ρ)) := by ring
          _ = 4 * C * (T ^ ((1 : ℝ) / 10) * T ^ ((2 : ℝ) / 3)) := by rw [hTρ_eq]
          _ = 4 * C * T ^ ((23 : ℝ) / 30) := by rw [← Real.rpow_add hT_pos]; congr 2; norm_num
      rw [heq, Real.mul_rpow (by positivity) (Real.rpow_nonneg (le_of_lt hT_pos) _),
          ← Real.rpow_mul (le_of_lt hT_pos)]
      congr 2; norm_num
    have hfac2 : (T ^ β * h₁) ^ ((1 : ℝ) / 3) ≤
        (10 * C * C₂) ^ ((1 : ℝ) / 3) * T ^ ((41 : ℝ) / 180) := by
      have h1 : T ^ β * h₁ ≤ (10 * C * C₂) * T ^ ((41 : ℝ) / 60) := by
        calc
          T ^ β * h₁ ≤ T ^ β * (10 * C * C₂ * T ^ ((7 : ℝ) / 12)) :=
            mul_le_mul_of_nonneg_left hh₁_le (le_of_lt hTβ_pos)
          _ = 10 * C * C₂ * (T ^ ((1 : ℝ) / 10) * T ^ ((7 : ℝ) / 12)) := by ring
          _ = 10 * C * C₂ * T ^ ((41 : ℝ) / 60) := by rw [← Real.rpow_add hT_pos]; congr 2; norm_num
      calc
        (T ^ β * h₁) ^ ((1 : ℝ) / 3)
          ≤ ((10 * C * C₂) * T ^ ((41 : ℝ) / 60)) ^ ((1 : ℝ) / 3) :=
            Real.rpow_le_rpow (by positivity) h1 (by norm_num)
        _ = (10 * C * C₂) ^ ((1 : ℝ) / 3) * (T ^ ((41 : ℝ) / 60)) ^ ((1 : ℝ) / 3) :=
            Real.mul_rpow (by positivity) (Real.rpow_nonneg (le_of_lt hT_pos) _)
        _ = (10 * C * C₂) ^ ((1 : ℝ) / 3) * T ^ ((41 : ℝ) / 180) := by
            rw [← Real.rpow_mul (le_of_lt hT_pos)]; congr 2; norm_num
    have hTexp : T ^ ((46 : ℝ) / 90) * T ^ ((41 : ℝ) / 180) ≤ A ^ 2 * T ^ (-(1 : ℝ) / 25) := by
      calc
        T ^ ((46 : ℝ) / 90) * T ^ ((41 : ℝ) / 180) = T ^ ((133 : ℝ) / 180) := by
          rw [← Real.rpow_add hT_pos]; congr 1; norm_num
        _ ≤ T ^ ((94 : ℝ) / 100) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        _ ≤ A ^ 2 * T ^ (-(1 : ℝ) / 25) := hA2T_ge
    calc
      cellWeight = C_cell * ((4 * C) ^ ((2 : ℝ) / 3) * T ^ ((46 : ℝ) / 90)) *
          (T ^ β * h₁) ^ ((1 : ℝ) / 3) := by dsimp only [cellWeight]; rw [hfac1]
      _ ≤ C_cell * ((4 * C) ^ ((2 : ℝ) / 3) * T ^ ((46 : ℝ) / 90)) *
          ((10 * C * C₂) ^ ((1 : ℝ) / 3) * T ^ ((41 : ℝ) / 180)) := by gcongr
      _ = C_cell * (4 * C) ^ ((2 : ℝ) / 3) * (10 * C * C₂) ^ ((1 : ℝ) / 3) *
          (T ^ ((46 : ℝ) / 90) * T ^ ((41 : ℝ) / 180)) := by ring
      _ ≤ C_cell * (4 * C) ^ ((2 : ℝ) / 3) * (10 * C * C₂) ^ ((1 : ℝ) / 3) *
          (A ^ 2 * T ^ (-(1 : ℝ) / 25)) := by gcongr
      _ = C_cell * (4 * C) ^ ((2 : ℝ) / 3) * (10 * C * C₂) ^ ((1 : ℝ) / 3) *
          A ^ 2 * T ^ (-(1 : ℝ) / 25) := by ring
  -- Local witness sets `B_loc ω₀ k` for each cap `ω₀ ∈ Net` and interval index `k : ℤ`
  let B_loc : Space 3 → ℤ → Finset (Fin B) := fun ω₀ k =>
    Finset.univ.filter (fun j : Fin B =>
      ‖ω j - center ω₀‖ ≤ 2 * ρ ∧
      ((k : ℝ) - 1) * h₀ ≤ s j ∧ s j < ((k : ℝ) + 2) * h₀)
  have hh₀_pos : 0 < h₀ := by linarith
  have hTerm3_cap : ∀ ω₀ ∈ Net,
      ∑ Q ∈ X.filter (fun Q => ¬ isBad Q ω₀ ∧ C_K₀ * ρ * A < deg_at ω₀ Q), deg_at ω₀ Q ≤
      cellWeight * ∑ k ∈ X.image (fun Q => ⌊piProj (center ω₀) Q / h₀⌋),
        ((B_loc ω₀ k).card : ℝ) := by
    intro ω₀ hω₀
    let H_set := X.filter (fun Q => ¬ isBad Q ω₀ ∧ C_K₀ * ρ * A < deg_at ω₀ Q)
    let K_set : Finset ℤ := X.image (fun Q => ⌊piProj (center ω₀) Q / h₀⌋)
    have hpart : ∑ Q ∈ H_set, deg_at ω₀ Q =
        ∑ k ∈ K_set, ∑ Q ∈ H_set.filter (fun Q => ⌊piProj (center ω₀) Q / h₀⌋ = k),
          deg_at ω₀ Q := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun Q => ⌊piProj (center ω₀) Q / h₀⌋)]
      intro Q hQ
      exact Finset.mem_image.mpr ⟨Q, (Finset.mem_filter.mp hQ).1, rfl⟩
    rw [hpart, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    let S := H_set.filter (fun Q => ⌊piProj (center ω₀) Q / h₀⌋ = k)
    have hSX : S ⊆ X := le_trans (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    -- Every witness `j` for `Q ∈ S` and `θ ∈ Θ_J ω₀` belongs to `B_loc ω₀ k`
    have hwit_in_Bloc : ∀ Q ∈ S, ∀ θ ∈ Θ_J ω₀, ∀ j : Fin B,
        ‖ω j - θ‖ ≤ C₀ / A → |piProj (ω j) Q - s j| ≤ m → j ∈ B_loc ω₀ k := by
      intro Q hQ θ hθ j hdist hpi
      have hQX : Q ∈ X := hSX hQ
      have hθd : ‖θ - ω₀‖ ≤ ρ := (Finset.mem_filter.mp hθ).2
      have hcd : ‖center ω₀ - ω₀‖ < ρ / 4 := (hcenter_sub ω₀ hω₀).2
      have hωj_d : ‖ω j - center ω₀‖ ≤ 2 * ρ := by
        have h1 : ‖ω j - center ω₀‖ ≤ ‖ω j - θ‖ + ‖θ - ω₀‖ + ‖center ω₀ - ω₀‖ := by
          calc
            ‖ω j - center ω₀‖ = ‖(ω j - θ) + (θ - ω₀) + (ω₀ - center ω₀)‖ := by abel_nf
            _ ≤ ‖(ω j - θ) + (θ - ω₀)‖ + ‖ω₀ - center ω₀‖ := norm_add_le _ _
            _ ≤ ‖ω j - θ‖ + ‖θ - ω₀‖ + ‖ω₀ - center ω₀‖ := by linarith [norm_add_le (ω j - θ) (θ - ω₀)]
            _ = ‖ω j - θ‖ + ‖θ - ω₀‖ + ‖center ω₀ - ω₀‖ := by rw [norm_sub_rev ω₀ (center ω₀)]
        linarith
      have hpi_shift : |piProj (ω j) Q - piProj (center ω₀) Q| ≤ 2 * C * T * ρ := by
        have h1 : |piProj (ω j) Q - piProj (center ω₀) Q| ≤ ‖Q.1‖ * ‖ω j - center ω₀‖ :=
          abs_piProj_sub_piProj_le
        have hQ1 : ‖Q.1‖ ≤ C * T := paramBall_norm_fst_le (by positivity) (hXball Q hQX)
        calc
          |piProj (ω j) Q - piProj (center ω₀) Q| ≤ ‖Q.1‖ * ‖ω j - center ω₀‖ := h1
          _ ≤ (C * T) * (2 * ρ) := mul_le_mul hQ1 hωj_d (norm_nonneg _) (by positivity)
          _ = 2 * C * T * ρ := by ring
      have hs_shift : |s j - piProj (center ω₀) Q| < h₀ := by
        have htri : |s j - piProj (center ω₀) Q| ≤
            |piProj (ω j) Q - s j| + |piProj (ω j) Q - piProj (center ω₀) Q| := by
          have : s j - piProj (center ω₀) Q =
              (piProj (ω j) Q - piProj (center ω₀) Q) - (piProj (ω j) Q - s j) := by ring
          rw [this]
          linarith [abs_sub (piProj (ω j) Q - piProj (center ω₀) Q) (piProj (ω j) Q - s j)]
        have hCTρ_pos : 0 < C * T * ρ := by positivity
        dsimp only [h₀]
        linarith
      have hfk : ⌊piProj (center ω₀) Q / h₀⌋ = k := (Finset.mem_filter.mp hQ).2
      have hlow : (k : ℝ) * h₀ ≤ piProj (center ω₀) Q := by
        have h1 : (k : ℝ) ≤ piProj (center ω₀) Q / h₀ := by
          rw [← hfk]; exact Int.floor_le _
        rwa [le_div_iff₀ hh₀_pos] at h1
      have hhigh : piProj (center ω₀) Q < ((k : ℝ) + 1) * h₀ := by
        have h1 : piProj (center ω₀) Q / h₀ < (k : ℝ) + 1 := by
          rw [← hfk]; exact Int.lt_floor_add_one _
        rwa [div_lt_iff₀ hh₀_pos] at h1
      have habs := abs_lt.mp hs_shift
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ j, hωj_d, ?_, ?_⟩
      · linarith
      · linarith
    -- Check `deg_at ω₀ Q` equals local `B_loc`-restricted degree for `Q ∈ S`
    have hdeg_eq : ∀ Q ∈ S,
        deg_at ω₀ Q =
        (((Θ_J ω₀).filter (fun θ =>
          ∃ j ∈ B_loc ω₀ k, ‖ω j - θ‖ ≤ C₀ / A ∧ |piProj (ω j) Q - s j| ≤ m)).card : ℝ) := by
      intro Q hQ
      dsimp only [deg_at, isCounted]
      congr 2
      ext θ
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hθ, j, hd, hp⟩
        exact ⟨hθ, j, hwit_in_Bloc Q hQ θ hθ j hd hp, hd, hp⟩
      · rintro ⟨hθ, j, _, hd, hp⟩
        exact ⟨hθ, j, hd, hp⟩
    -- Cardinality bound on `S`: if `S` is nonempty, every `Q' ∈ S` lies in `projMult X h₀ Q₀ (center ω₀)`
    have hScard : (S.card : ℝ) ≤ T ^ β * h₀ := by
      by_cases hSne : S.Nonempty
      · obtain ⟨Q₀, hQ₀⟩ := hSne
        have hQ₀_not_bad : ¬ isBad Q₀ ω₀ := (Finset.mem_filter.mp (Finset.mem_filter.mp hQ₀).1).2.1
        have hQ₀_good0 : (projMult X h₀ Q₀ (center ω₀) : ℝ) ≤ T ^ β * h₀ := by
          dsimp only [isBad] at hQ₀_not_bad
          push Not at hQ₀_not_bad
          exact hQ₀_not_bad.1
        have hSsub : S ⊆ X.filter (fun Q' => |piProj (center ω₀) (Q' - Q₀)| ≤ h₀) := by
          intro Q' hQ'
          refine Finset.mem_filter.mpr ⟨hSX hQ', ?_⟩
          rw [piProj_sub_eq]
          have hfk' : ⌊piProj (center ω₀) Q' / h₀⌋ = k := (Finset.mem_filter.mp hQ').2
          have hfk0 : ⌊piProj (center ω₀) Q₀ / h₀⌋ = k := (Finset.mem_filter.mp hQ₀).2
          have hl' : (k : ℝ) * h₀ ≤ piProj (center ω₀) Q' := by
            have := Int.floor_le (piProj (center ω₀) Q' / h₀); rw [hfk'] at this; rwa [le_div_iff₀ hh₀_pos] at this
          have hu' : piProj (center ω₀) Q' < ((k : ℝ) + 1) * h₀ := by
            have := Int.lt_floor_add_one (piProj (center ω₀) Q' / h₀); rw [hfk'] at this; rwa [div_lt_iff₀ hh₀_pos] at this
          have hl0 : (k : ℝ) * h₀ ≤ piProj (center ω₀) Q₀ := by
            have := Int.floor_le (piProj (center ω₀) Q₀ / h₀); rw [hfk0] at this; rwa [le_div_iff₀ hh₀_pos] at this
          have hu0 : piProj (center ω₀) Q₀ < ((k : ℝ) + 1) * h₀ := by
            have := Int.lt_floor_add_one (piProj (center ω₀) Q₀ / h₀); rw [hfk0] at this; rwa [div_lt_iff₀ hh₀_pos] at this
          rw [abs_le]
          constructor <;> linarith
        have hle : (S.card : ℝ) ≤ (projMult X h₀ Q₀ (center ω₀) : ℝ) := by
          exact_mod_cast Finset.card_le_card hSsub
        exact le_trans hle hQ₀_good0
      · rw [Finset.not_nonempty_iff_eq_empty] at hSne
        rw [hSne, Finset.card_empty, Nat.cast_zero]
        have : 0 < T ^ β := Real.rpow_pos_of_pos hT_pos β
        positivity
    have hgood1 : ∀ Q ∈ S, (projMult X h₁ Q (center ω₀) : ℝ) ≤ T ^ β * h₁ := by
      intro Q hQ
      have hnb := (Finset.mem_filter.mp (Finset.mem_filter.mp hQ).1).2.1
      dsimp only [isBad] at hnb
      push Not at hnb
      exact hnb.2
    have hdeg_gt : ∀ Q ∈ S, C_K₀ * ρ * A <
        (((Θ_J ω₀).filter (fun θ =>
          ∃ j ∈ B_loc ω₀ k, ‖ω j - θ‖ ≤ C₀ / A ∧ |piProj (ω j) Q - s j| ≤ m)).card : ℝ) := by
      intro Q hQ
      rw [← hdeg_eq Q hQ]
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp hQ).1).2.2
    have hΘJ_sph : ∀ θ ∈ Θ_J ω₀, θ ∈ unitSphere 3 := fun θ hθ =>
      hΘsph θ (Finset.mem_filter.mp hθ).1
    have hΘJ_sep : IsSeparated (c_sep / A) (Θ_J ω₀) := fun a ha b hb hab =>
      hΘsep a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1 hab
    have hBloc_prop : ∀ j ∈ B_loc ω₀ k, ω j ∈ unitSphere 3 ∧ ‖ω j - center ω₀‖ ≤ 2 * ρ :=
      fun j hj => ⟨hωsph j, (Finset.mem_filter.mp hj).2.1⟩
    rw [Finset.sum_congr rfl hdeg_eq]
    exact hcell T A ρ m h₀ X S (Θ_J ω₀) B ω s (B_loc ω₀ k) (center ω₀)
      hT2 hA2 hρ0 hρ8 hm0 h1A_le_ρ hh₀_pos (by linarith)
      hSX hXball hΘJ_sph hΘJ_sep (hcenter_sub ω₀ hω₀).1 hBloc_prop hScard hgood1 hdeg_gt
  -- Bounded overlap of `B_loc ω₀ k` across all `(ω₀, k)`: each `j : Fin B` appears ≤ 27 * C_cap_half times
  have hBloc_total :
      ∑ ω₀ ∈ Net, ∑ k ∈ X.image (fun Q => ⌊piProj (center ω₀) Q / h₀⌋),
        ((B_loc ω₀ k).card : ℝ) ≤ 27 * C_cap_half * (B : ℝ) := by
    have hcap_j : ∀ ω₀ ∈ Net,
        ∑ k ∈ X.image (fun Q => ⌊piProj (center ω₀) Q / h₀⌋), ((B_loc ω₀ k).card : ℝ) ≤
        3 * (((Finset.univ : Finset (Fin B)).filter (fun j => ‖ω j - center ω₀‖ ≤ 2 * ρ)).card : ℝ) := by
      intro ω₀ _
      let K_set := X.image (fun Q => ⌊piProj (center ω₀) Q / h₀⌋)
      have hswap : ∑ k ∈ K_set, (B_loc ω₀ k).card =
          ∑ j : Fin B, (K_set.filter (fun k => j ∈ B_loc ω₀ k)).card := by
        simp_rw [Finset.card_eq_sum_ones]
        have h1 : ∀ k ∈ K_set, ∑ _j ∈ B_loc ω₀ k, (1 : ℕ) =
            ∑ j : Fin B, if j ∈ B_loc ω₀ k then 1 else 0 := fun k _ => by
          rw [Finset.sum_boole]
          simp
        rw [Finset.sum_congr rfl h1, Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_boole]
        simp
      have hnat : ∑ k ∈ K_set, (B_loc ω₀ k).card ≤
          3 * ((Finset.univ : Finset (Fin B)).filter (fun j => ‖ω j - center ω₀‖ ≤ 2 * ρ)).card := by
        rw [hswap]
        have h3 : 3 * ((Finset.univ : Finset (Fin B)).filter (fun j => ‖ω j - center ω₀‖ ≤ 2 * ρ)).card =
            ∑ j : Fin B, if ‖ω j - center ω₀‖ ≤ 2 * ρ then 3 else 0 := by
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_comm]
        rw [h3]
        refine Finset.sum_le_sum fun j _ => ?_
        split_ifs with hjd
        · let m₀ : ℤ := ⌊s j / h₀⌋
          have hsub : K_set.filter (fun k => j ∈ B_loc ω₀ k) ⊆ {m₀ - 1, m₀, m₀ + 1} := by
            intro k hk
            have hjB := (Finset.mem_filter.mp hk).2
            have ⟨_, hs1, hs2⟩ := (Finset.mem_filter.mp hjB).2
            have hd1 : (k : ℝ) - 1 ≤ s j / h₀ := by rwa [le_div_iff₀ hh₀_pos]
            have hd2 : s j / h₀ < (k : ℝ) + 2 := by rwa [div_lt_iff₀ hh₀_pos]
            have hm_le : (m₀ : ℝ) ≤ s j / h₀ := Int.floor_le _
            have hm_lt : s j / h₀ < (m₀ : ℝ) + 1 := Int.lt_floor_add_one _
            have hk_low : m₀ - 1 ≤ k := by
              have : ((m₀ - 1 : ℤ) : ℝ) < (k : ℝ) + 1 := by push_cast; linarith
              have : m₀ - 1 < k + 1 := by exact_mod_cast this
              omega
            have hk_high : k ≤ m₀ + 1 := by
              have : (k : ℝ) - 1 < ((m₀ + 1 : ℤ) : ℝ) := by push_cast; linarith
              have : k - 1 < m₀ + 1 := by exact_mod_cast this
              omega
            simp only [Finset.mem_insert, Finset.mem_singleton]
            omega
          calc
            (K_set.filter (fun k => j ∈ B_loc ω₀ k)).card
              ≤ ({m₀ - 1, m₀, m₀ + 1} : Finset ℤ).card := Finset.card_le_card hsub
            _ ≤ 3 := by
                refine le_trans (Finset.card_insert_le _ _) ?_
                refine Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) ?_)
                simp
        · have hempty : K_set.filter (fun k => j ∈ B_loc ω₀ k) = ∅ := by
            rw [Finset.filter_eq_empty_iff]
            intro k _ hjB
            exact hjd (Finset.mem_filter.mp hjB).2.1
          rw [hempty, Finset.card_empty]
      exact_mod_cast hnat
    have hsum1 :
        ∑ ω₀ ∈ Net, ∑ k ∈ X.image (fun Q => ⌊piProj (center ω₀) Q / h₀⌋),
          ((B_loc ω₀ k).card : ℝ) ≤
        3 * ∑ ω₀ ∈ Net,
          (((Finset.univ : Finset (Fin B)).filter (fun j => ‖ω j - center ω₀‖ ≤ 2 * ρ)).card : ℝ) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum hcap_j
    have hsum2 :
        ∑ ω₀ ∈ Net,
          (((Finset.univ : Finset (Fin B)).filter (fun j => ‖ω j - center ω₀‖ ≤ 2 * ρ)).card : ℝ) ≤
        9 * C_cap_half * (B : ℝ) := by
      have hswap :
          ∑ ω₀ ∈ Net,
            (((Finset.univ : Finset (Fin B)).filter (fun j => ‖ω j - center ω₀‖ ≤ 2 * ρ)).card : ℝ) =
          ∑ j : Fin B, ((Net.filter (fun ω₀ => ‖ω j - center ω₀‖ ≤ 2 * ρ)).card : ℝ) := by
        have hnat : ∑ ω₀ ∈ Net,
              ((Finset.univ : Finset (Fin B)).filter (fun j => ‖ω j - center ω₀‖ ≤ 2 * ρ)).card =
            ∑ j : Fin B, (Net.filter (fun ω₀ => ‖ω j - center ω₀‖ ≤ 2 * ρ)).card := by
          simp_rw [Finset.card_filter]
          rw [Finset.sum_comm]
        exact_mod_cast hnat
      rw [hswap]
      calc
        ∑ j : Fin B, ((Net.filter (fun ω₀ => ‖ω j - center ω₀‖ ≤ 2 * ρ)).card : ℝ)
          ≤ ∑ _j : Fin B, (9 * C_cap_half) := by
            refine Finset.sum_le_sum fun j _ => ?_
            have hsub : Net.filter (fun ω₀ => ‖ω j - center ω₀‖ ≤ 2 * ρ) ⊆
                Net.filter (fun ω₀ => ‖ω₀ - ω j‖ ≤ 3 * ρ) := by
              intro ω₀ hω₀
              obtain ⟨hω₀N, hd⟩ := Finset.mem_filter.mp hω₀
              refine Finset.mem_filter.mpr ⟨hω₀N, ?_⟩
              have hcd : ‖center ω₀ - ω₀‖ < ρ / 4 := (hcenter_sub ω₀ hω₀N).2
              have htri : ‖ω₀ - ω j‖ ≤ ‖center ω₀ - ω₀‖ + ‖ω j - center ω₀‖ := by
                calc
                  ‖ω₀ - ω j‖ = ‖(ω₀ - center ω₀) + (center ω₀ - ω j)‖ := by abel_nf
                  _ ≤ ‖ω₀ - center ω₀‖ + ‖center ω₀ - ω j‖ := norm_add_le _ _
                  _ = ‖center ω₀ - ω₀‖ + ‖ω j - center ω₀‖ := by
                        rw [norm_sub_rev ω₀ (center ω₀), norm_sub_rev (center ω₀) (ω j)]
              linarith
            have hle1 : ((Net.filter (fun ω₀ => ‖ω j - center ω₀‖ ≤ 2 * ρ)).card : ℝ) ≤
                ((Net.filter (fun ω₀ => ‖ω₀ - ω j‖ ≤ 3 * ρ)).card : ℝ) := by
              exact_mod_cast Finset.card_le_card hsub
            have hr3 : 1 / (1 / ρ) ≤ 3 * ρ := by rw [one_div_one_div]; linarith
            have hcap3 := hcap_half (1 / ρ) hAρ_inv Net hNet_sph hNet_sep_half (ω j) (hωsph j) (3 * ρ) hr3
            have hsimp : C_cap_half * (3 * ρ) ^ 2 * (1 / ρ) ^ 2 = 9 * C_cap_half := by
              have hρ_ne : ρ ≠ 0 := ne_of_gt hρ0
              field_simp [hρ_ne]
              ring
            rw [hsimp] at hcap3
            exact le_trans hle1 hcap3
        _ = (B : ℝ) * (9 * C_cap_half) := by simp [Finset.sum_const, nsmul_eq_mul]
        _ = 9 * C_cap_half * (B : ℝ) := by ring
    linarith
  have hTerm3 :
      ∑ ω₀ ∈ Net, ∑ Q ∈ X.filter (fun Q => ¬ isBad Q ω₀ ∧ C_K₀ * ρ * A < deg_at ω₀ Q),
        deg_at ω₀ Q ≤
      C_B * A ^ 2 * T ^ (-(1 : ℝ) / 25) * (B : ℝ) := by
    have hcw_nn : 0 ≤ cellWeight := by
      dsimp only [cellWeight]
      have : 0 < T ^ β := Real.rpow_pos_of_pos hT_pos β
      positivity
    calc
      ∑ ω₀ ∈ Net, ∑ Q ∈ X.filter (fun Q => ¬ isBad Q ω₀ ∧ C_K₀ * ρ * A < deg_at ω₀ Q),
          deg_at ω₀ Q
        ≤ ∑ ω₀ ∈ Net, cellWeight *
            ∑ k ∈ X.image (fun Q => ⌊piProj (center ω₀) Q / h₀⌋), ((B_loc ω₀ k).card : ℝ) :=
          Finset.sum_le_sum hTerm3_cap
      _ = cellWeight *
            ∑ ω₀ ∈ Net, ∑ k ∈ X.image (fun Q => ⌊piProj (center ω₀) Q / h₀⌋),
              ((B_loc ω₀ k).card : ℝ) := by rw [Finset.mul_sum]
      _ ≤ cellWeight * (27 * C_cap_half * (B : ℝ)) :=
          mul_le_mul_of_nonneg_left hBloc_total hcw_nn
      _ ≤ (C_cell * (4 * C) ^ ((2 : ℝ) / 3) * (10 * C * C₂) ^ ((1 : ℝ) / 3) *
            A ^ 2 * T ^ (-(1 : ℝ) / 25)) * (27 * C_cap_half * (B : ℝ)) :=
          mul_le_mul_of_nonneg_right hcellWeight_le (by positivity)
      _ = C_B * A ^ 2 * T ^ (-(1 : ℝ) / 25) * (B : ℝ) := by dsimp only [C_B]; ring
  -- Combine all 3 terms!
  have hsum_all :
      ∑ ω₀ ∈ Net, (((X ×ˢ Θ_J ω₀).filter (fun p => isCounted p.1 p.2)).card : ℝ) ≤
      C_X * A ^ 2 * T ^ (-(1 : ℝ) / 25) * (X.card : ℝ) +
      C_B * A ^ 2 * T ^ (-(1 : ℝ) / 25) * (B : ℝ) := by
    have h1 := Finset.sum_le_sum hcap_split
    simp only [Finset.sum_add_distrib] at h1
    have hCX_eq : C_X * A ^ 2 * T ^ (-(1 : ℝ) / 25) * (X.card : ℝ) =
        C_cap * C_bad * A ^ 2 * T ^ (-(1 : ℝ) / 25) * (X.card : ℝ) +
        4 * C_cap_half * C_K₀ * A ^ 2 * T ^ (-(1 : ℝ) / 25) * (X.card : ℝ) := by
      dsimp only [C_X]; ring
    linarith
  have hCX_le : C_X ≤ C_large := by dsimp only [C_large]; linarith [le_max_left C_X C_B]
  have hCB_le : C_B ≤ C_large := by dsimp only [C_large]; linarith [le_max_right C_X C_B]
  have hfac_nn : 0 ≤ A ^ 2 * T ^ (-(1 : ℝ) / 25) := by positivity
  calc
    (((X ×ˢ Θ).filter (fun p => isCounted p.1 p.2)).card : ℝ)
      ≤ ∑ ω₀ ∈ Net, (((X ×ˢ Θ_J ω₀).filter (fun p => isCounted p.1 p.2)).card : ℝ) := htotal_split
    _ ≤ C_X * A ^ 2 * T ^ (-(1 : ℝ) / 25) * (X.card : ℝ) +
        C_B * A ^ 2 * T ^ (-(1 : ℝ) / 25) * (B : ℝ) := hsum_all
    _ ≤ C_large * A ^ 2 * T ^ (-(1 : ℝ) / 25) * (X.card : ℝ) +
        C_large * A ^ 2 * T ^ (-(1 : ℝ) / 25) * (B : ℝ) := by gcongr
    _ = C_large * A ^ 2 * T ^ (-(1 : ℝ) / 25) * ((X.card : ℝ) + (B : ℝ)) := by ring

/-- **Proposition 5.6 / Theorem 1.7(ii)** given Lemma 5.4 (`AvgProjMult3D`). -/
theorem thm_1_7_ii_from_mult
    (hMult : AvgProjMult3D)
    (C C' C₀ c_sep : ℝ) (hC : 1 ≤ C) (hC' : C ≤ C') (hC₀ : 1 ≤ C₀) (hcsep : 0 < c_sep) :
    ∃ C_star : ℝ, 0 < C_star ∧
      ∀ (T A : ℝ) (X : Finset (Param 3)) (Θ : Finset (Space 3))
        (B : ℕ) (ω : Fin B → Space 3) (s : Fin B → ℝ),
        2 ≤ T →
        T ^ ((49 : ℝ) / 100) ≤ A → A ≤ T ^ ((1 : ℝ) / 2) →
        (∀ Q ∈ X, Q ∈ paramBall 0 (C * T)) →
        FrostmanBallBound (C * T ^ ((1 : ℝ) / 100)) (C' * T) X →
        (∀ θ ∈ Θ, θ ∈ unitSphere 3) →
        IsSeparated (c_sep / A) Θ →
        (∀ j : Fin B, ω j ∈ unitSphere 3) →
        (((X ×ˢ Θ).filter (fun p =>
          ∃ j : Fin B, ‖ω j - p.2‖ ≤ C₀ / A ∧ |piProj (ω j) p.1 - s j| ≤ T ^ ((1 : ℝ) / 16))).card : ℝ)
          ≤ C_star * A ^ 2 * T ^ (-(1 : ℝ) / 25) * ((X.card : ℝ) + (B : ℝ)) := by
  obtain ⟨T₀, C_large, hT₀, hClarge, hLarge⟩ :=
    thm_1_7_ii_large_T hMult C C' C₀ c_sep hC hC' hC₀ hcsep
  obtain ⟨C_cap, hCcap, hcap⟩ := lem_5_2_spherical_cap_count c_sep hcsep
  let C_small : ℝ := 16 * C_cap * T₀ ^ ((1 : ℝ) / 25) + 1
  have hT₀_pos : 0 < T₀ := by linarith
  refine ⟨max C_large C_small, lt_max_of_lt_left hClarge, ?_⟩
  intro T A X Θ B ω s hT2 hA_low hA_high hX_ball hX_frost hΘ_sph hΘ_sep hω_sph
  by_cases hTL : T₀ ≤ T
  · calc
      (((X ×ˢ Θ).filter (fun p =>
          ∃ j : Fin B, ‖ω j - p.2‖ ≤ C₀ / A ∧ |piProj (ω j) p.1 - s j| ≤ T ^ ((1 : ℝ) / 16))).card : ℝ)
        ≤ C_large * A ^ 2 * T ^ (-(1 : ℝ) / 25) * ((X.card : ℝ) + (B : ℝ)) :=
          hLarge T A X Θ B ω s hTL hA_low hA_high hX_ball hX_frost hΘ_sph hΘ_sep hω_sph
      _ ≤ max C_large C_small * A ^ 2 * T ^ (-(1 : ℝ) / 25) *
            ((X.card : ℝ) + (B : ℝ)) := by
          gcongr
          exact le_max_left _ _
  · push Not at hTL
    have hT_pos : 0 < T := by linarith
    have hA_pos : 0 < A := lt_of_lt_of_le (Real.rpow_pos_of_pos hT_pos _) hA_low
    have hcard_le :
        (((X ×ˢ Θ).filter (fun p =>
          ∃ j : Fin B, ‖ω j - p.2‖ ≤ C₀ / A ∧ |piProj (ω j) p.1 - s j| ≤ T ^ ((1 : ℝ) / 16))).card : ℝ)
        ≤ (X.card : ℝ) * (Θ.card : ℝ) := by
      have hsub : ((X ×ˢ Θ).filter (fun p =>
          ∃ j : Fin B, ‖ω j - p.2‖ ≤ C₀ / A ∧ |piProj (ω j) p.1 - s j| ≤ T ^ ((1 : ℝ) / 16))).card
          ≤ (X ×ˢ Θ).card := Finset.card_filter_le _ _
      rw [Finset.card_product] at hsub
      exact_mod_cast hsub
    let A' : ℝ := max A 2
    have hA'2 : 2 ≤ A' := le_max_right A 2
    have hA'_le : A' ≤ 2 * A := by
      have h1 : (1 : ℝ) ≤ T ^ ((49 : ℝ) / 100) :=
        Real.one_le_rpow (by linarith) (by norm_num)
      have hA1 : 1 ≤ A := le_trans h1 hA_low
      simp only [A', max_le_iff]
      exact ⟨by linarith, by linarith⟩
    have hΘ_sep' : IsSeparated (c_sep / A') Θ := by
      intro x hx y hy hxy
      calc
        c_sep / A' ≤ c_sep / A :=
          div_le_div_of_nonneg_left (le_of_lt hcsep) hA_pos (le_max_left A 2)
        _ ≤ ‖x - y‖ := hΘ_sep x hx y hy hxy
    obtain ⟨ω₀, hω₀⟩ := unitSphere_nonempty
    have hr : 1 / A' ≤ (2 : ℝ) := by
      have : 1 / A' ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hA'2
      linarith
    have hΘ_filt := hcap A' hA'2 Θ hΘ_sph hΘ_sep' ω₀ hω₀ 2 hr
    have hfilt_eq : Θ.filter (fun ω => ‖ω - ω₀‖ ≤ 2) = Θ := by
      rw [Finset.filter_eq_self]
      intro θ hθ
      exact norm_sub_unitSphere_le_two (hΘ_sph θ hθ) hω₀
    rw [hfilt_eq] at hΘ_filt
    have hΘ_card : (Θ.card : ℝ) ≤ 16 * C_cap * A ^ 2 := by
      calc
        (Θ.card : ℝ) ≤ C_cap * 2 ^ 2 * A' ^ 2 := hΘ_filt
        _ ≤ C_cap * 4 * (2 * A) ^ 2 := by
            have hsq : A' ^ 2 ≤ (2 * A) ^ 2 :=
              pow_le_pow_left₀ (le_trans (le_of_lt hA_pos) (le_max_left A 2)) hA'_le 2
            nlinarith [hCcap]
        _ = 16 * C_cap * A ^ 2 := by ring
    have hT_pow : 1 ≤ T₀ ^ ((1 : ℝ) / 25) * T ^ (-(1 : ℝ) / 25) := by
      have hle : T ^ ((1 : ℝ) / 25) ≤ T₀ ^ ((1 : ℝ) / 25) :=
        Real.rpow_le_rpow (le_of_lt hT_pos) (le_of_lt hTL) (by norm_num)
      have hinv : T ^ (-(1 : ℝ) / 25) = (T ^ ((1 : ℝ) / 25))⁻¹ := by
        rw [show (-(1 : ℝ) / 25) = -((1 : ℝ) / 25) by ring, Real.rpow_neg (le_of_lt hT_pos)]
      rw [hinv]
      have hpos : 0 < T ^ ((1 : ℝ) / 25) := Real.rpow_pos_of_pos hT_pos _
      rw [← div_eq_mul_inv, one_le_div hpos]
      exact hle
    have hcoeff : 16 * C_cap ≤ max C_large C_small * T ^ (-(1 : ℝ) / 25) := by
      have hmax : 16 * C_cap * T₀ ^ ((1 : ℝ) / 25) ≤ max C_large C_small := by
        refine le_trans ?_ (le_max_right C_large C_small)
        dsimp [C_small]
        linarith
      calc
        16 * C_cap = 16 * C_cap * 1 := by ring
        _ ≤ 16 * C_cap * (T₀ ^ ((1 : ℝ) / 25) * T ^ (-(1 : ℝ) / 25)) :=
            mul_le_mul_of_nonneg_left hT_pow (by positivity)
        _ = (16 * C_cap * T₀ ^ ((1 : ℝ) / 25)) * T ^ (-(1 : ℝ) / 25) := by ring
        _ ≤ max C_large C_small * T ^ (-(1 : ℝ) / 25) :=
            mul_le_mul_of_nonneg_right hmax (Real.rpow_nonneg (le_of_lt hT_pos) _)
    calc
      (((X ×ˢ Θ).filter (fun p =>
          ∃ j : Fin B, ‖ω j - p.2‖ ≤ C₀ / A ∧ |piProj (ω j) p.1 - s j| ≤ T ^ ((1 : ℝ) / 16))).card : ℝ)
        ≤ (X.card : ℝ) * (Θ.card : ℝ) := hcard_le
      _ ≤ (X.card : ℝ) * (16 * C_cap * A ^ 2) :=
          mul_le_mul_of_nonneg_left hΘ_card (Nat.cast_nonneg _)
      _ = (16 * C_cap) * A ^ 2 * (X.card : ℝ) := by ring
      _ ≤ (max C_large C_small * T ^ (-(1 : ℝ) / 25)) * A ^ 2 *
            (X.card : ℝ) := by
          gcongr
      _ = max C_large C_small * A ^ 2 * T ^ (-(1 : ℝ) / 25) *
            (X.card : ℝ) := by ring
      _ ≤ max C_large C_small * A ^ 2 * T ^ (-(1 : ℝ) / 25) *
            ((X.card : ℝ) + (B : ℝ)) := by
          have hpos1 : 0 ≤ max C_large C_small * A ^ 2 * T ^ (-(1 : ℝ) / 25) := by
            have : 0 < max C_large C_small := lt_max_of_lt_left hClarge
            positivity
          exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Nat.cast_nonneg B)) hpos1

end

end ZeroLossLocalSmoothing.Proofs
