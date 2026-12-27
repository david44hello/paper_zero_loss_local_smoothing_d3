-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ZeroLossLocalSmoothing.Proofs.Wave2Interfaces
public import ZeroLossLocalSmoothing.Proofs.Assembly3DProp63L1
public import ZeroLossLocalSmoothing.Proofs.Assembly3DProp63IP
public import ZeroLossLocalSmoothing.Proofs.Assembly3DProp63Op
public import ZeroLossLocalSmoothing.Proofs.Assembly3DProp63Main
public import ZeroLossLocalSmoothing.Proofs.Assembly3DProp63Step
public import ZeroLossLocalSmoothing.Proofs.Assembly3DProp63AssembleA

@[expose] public section

open Finset MeasureTheory Set Classical
open scoped ENNReal ContDiff RealInnerProductSpace FourierTransform

namespace ZeroLossLocalSmoothing.Proofs.Assembly3DProp63Assemble

noncomputable section

open Assembly3DProp63L1 Assembly3DProp63IP Assembly3DProp63Op Assembly3DProp63Main Assembly3DProp63Step

/-! ### Section C: Steps 2 & 3 — Single-Group Chain Deletion and Top-Scale Wide Contact -/

/-- Helper: `radExt` is idempotent whenever `radExt h ρ u = h ρ u` on `unitSphere 3` and
`radExt` only evaluates `h` on `unitSphere 3`. In fact for any `h_new, m_new, h, e_new`
with `h_new = m_new * h + e_new` on `𝕊²`, if `h` already agrees with `radExt h` everywhere,
then `radExt h_new = radExtSp m_new * h + radExt e_new` everywhere. -/
private lemma exists_max_child {ι : Type*} [DecidableEq ι] [Inhabited ι]
    (S_par : Finset (Param 3)) (cOf : Param 3 → ι) (I_child : Finset ι)
    (hcOf : ∀ P ∈ S_par, cOf P ∈ I_child) (B : Finset (Param 3)) (hB : B ⊆ S_par) :
    ∃ c_star : ι, ∀ c : ι, (B.filter (fun P => cOf P = c)).card ≤ (B.filter (fun P => cOf P = c_star)).card := by
  by_cases hne : B.Nonempty
  · obtain ⟨P₀, hP₀⟩ := hne
    have hIne : I_child.Nonempty := ⟨cOf P₀, hcOf P₀ (hB hP₀)⟩
    obtain ⟨c_star, _, hmax⟩ := Finset.exists_max_image I_child (fun c => (B.filter (fun P => cOf P = c)).card) hIne
    refine ⟨c_star, fun c => ?_⟩
    by_cases hc : c ∈ I_child
    · exact hmax c hc
    · have hemp : B.filter (fun P => cOf P = c) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro P hP
        have hm := Finset.mem_filter.1 hP
        exact hc (hm.2 ▸ hcOf P (hB hm.1))
      rw [hemp, Finset.card_empty]; exact Nat.zero_le _
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    subst hne
    exact ⟨default, fun _ => by simp⟩

/-- Elementary norm-linearization bound:
for `a, u : Space 3` with `0 < ‖a‖` and `2 * ‖u‖ ≤ ‖a‖`, putting `ω = ‖a‖⁻¹ • a`,
`|‖a + u‖ - (‖a‖ + ⟪ω, u⟫)| ≤ ‖u‖ ^ 2 / ‖a‖`. -/
private lemma norm_add_linear_approx {a u : Space 3} (ha : 0 < ‖a‖) (hu : 2 * ‖u‖ ≤ ‖a‖) :
    |‖a + u‖ - (‖a‖ + inner ℝ (‖a‖⁻¹ • a) u)| ≤ ‖u‖ ^ 2 / ‖a‖ := by
  set D₀ : ℝ := ‖a‖
  set ω_dir : Space 3 := D₀⁻¹ • a
  have hω1 : ‖ω_dir‖ = 1 := by
    dsimp [ω_dir]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 ha), inv_mul_cancel₀ ha.ne']
  have hcs : |inner ℝ ω_dir u| ≤ ‖u‖ := by
    have h1 := abs_real_inner_le_norm ω_dir u
    rwa [hω1, one_mul] at h1
  have hden_ge : D₀ ≤ ‖a + u‖ + (D₀ + inner ℝ ω_dir u) := by
    have htri : D₀ - ‖u‖ ≤ ‖a + u‖ := by
      have h1 := norm_sub_le (a + u) u
      rw [add_sub_cancel_right] at h1
      linarith
    have h2 : -‖u‖ ≤ inner ℝ ω_dir u := (abs_le.1 hcs).1
    linarith
  have hnum_eq : (‖a + u‖ - (D₀ + inner ℝ ω_dir u)) * (‖a + u‖ + (D₀ + inner ℝ ω_dir u)) =
      ‖u‖ ^ 2 - (inner ℝ ω_dir u) ^ 2 := by
    have hsq : ‖a + u‖ ^ 2 = D₀ ^ 2 + 2 * inner ℝ a u + ‖u‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm u a]
      ring
    have hin : inner ℝ a u = D₀ * inner ℝ ω_dir u := by
      dsimp [ω_dir]; rw [real_inner_smul_left]; field_simp [ha.ne']
    rw [hin] at hsq
    nlinarith
  have hnum_nn : 0 ≤ ‖u‖ ^ 2 - (inner ℝ ω_dir u) ^ 2 := by
    have hsq : (inner ℝ ω_dir u) ^ 2 ≤ ‖u‖ ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hcs 2
    linarith
  have hden_pos : 0 < ‖a + u‖ + (D₀ + inner ℝ ω_dir u) := lt_of_lt_of_le ha hden_ge
  have hdiff_nn : 0 ≤ ‖a + u‖ - (D₀ + inner ℝ ω_dir u) := by nlinarith
  rw [abs_of_nonneg hdiff_nn, le_div_iff₀ ha]
  nlinarith [sq_nonneg (inner ℝ ω_dir u)]

/-- Elementary unit-vector difference bound: for `x, y : Space 3` with `x ≠ 0` and `y ≠ 0`,
`‖‖x‖⁻¹ • x - ‖y‖⁻¹ • y‖ ≤ 2 * ‖x - y‖ / ‖y‖`. -/
private lemma norm_unit_sub_le {x y : Space 3} (hx : 0 < ‖x‖) (hy : 0 < ‖y‖) :
    ‖‖x‖⁻¹ • x - ‖y‖⁻¹ • y‖ ≤ 2 * ‖x - y‖ / ‖y‖ := by
  have hrew : ‖x‖⁻¹ • x - ‖y‖⁻¹ • y = ‖y‖⁻¹ • (x - y) + (‖x‖⁻¹ - ‖y‖⁻¹) • x := by
    rw [smul_sub, sub_smul]; abel
  rw [hrew]
  calc ‖‖y‖⁻¹ • (x - y) + (‖x‖⁻¹ - ‖y‖⁻¹) • x‖
      ≤ ‖‖y‖⁻¹ • (x - y)‖ + ‖(‖x‖⁻¹ - ‖y‖⁻¹) • x‖ := norm_add_le _ _
    _ = ‖y‖⁻¹ * ‖x - y‖ + |‖x‖⁻¹ - ‖y‖⁻¹| * ‖x‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hy)]
    _ = ‖x - y‖ / ‖y‖ + |‖y‖ - ‖x‖| / ‖y‖ := by
        have h1 : |‖x‖⁻¹ - ‖y‖⁻¹| * ‖x‖ = |‖y‖ - ‖x‖| / ‖y‖ := by
          have hsub : ‖x‖⁻¹ - ‖y‖⁻¹ = (‖y‖ - ‖x‖) / (‖x‖ * ‖y‖) := by field_simp [hx.ne', hy.ne']
          rw [hsub, abs_div, abs_of_pos (mul_pos hx hy)]; field_simp [hx.ne', hy.ne']
        rw [h1, inv_mul_eq_div]
    _ ≤ ‖x - y‖ / ‖y‖ + ‖x - y‖ / ‖y‖ := by
        refine add_le_add le_rfl (div_le_div_of_nonneg_right ?_ hy.le)
        rw [abs_sub_comm]; exact abs_norm_sub_norm_le x y
    _ = 2 * ‖x - y‖ / ‖y‖ := by ring

set_option maxHeartbeats 4000000 in
/-- **Unified Single-Parent-Cube Deletion Step (Child Matching + Optional Top-Scale Wide Contact)**:
Combines `parent_cube_deletion_step`, `radExt`/`radExtSp`, `child_deletion_count_le`, and
(when `P_later` is nonempty) `wide_contact_deletion_count_le` on a single parent cube `S_par`
of side `H` with `cOf : Param 3 → (Fin 3 → ℤ) × ℤ` and `P_star := cubeCenterA H v idx`. -/
lemma single_parent_cube_step
    (hArch : ∀ (e₁ e₂ ν : Space 3),
      ‖e₁‖ = 1 → ‖e₂‖ = 1 → ‖ν‖ = 1 →
      inner ℝ e₁ e₂ = 0 → inner ℝ e₁ ν = 0 → inner ℝ e₂ ν = 0 →
      ∀ (f : Space 3 → ℂ), Continuous f →
        (∫ ω_sph : Metric.sphere (0 : Space 3) 1, f (ω_sph : Space 3) ∂(volume : Measure (Space 3)).toSphere) =
        ∫ u in (-1 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi),
          f (u • ν + Real.sqrt (1 - u ^ 2) • (Real.cos φ • e₁ + Real.sin φ • e₂)))
    (hChildDel : ∃ C_del : ℝ, 0 < C_del ∧
      ∀ {ι : Type} [DecidableEq ι]
        (H N A η₀ γ κ τ : ℝ) (P_star : Param 3)
        (Y : Finset (Param 3)) (Θ : Finset (Space 3))
        (childOf : Param 3 → ι)
        (e₁ e₂ : Space 3 → Space 3),
        2 ≤ H →
        0 < η₀ → η₀ ≤ 1 / 100000 →
        0 < γ → γ ≤ 1 / 100000 →
        0 < κ → κ ≤ 1 / 100000 →
        0 ≤ τ → τ ≤ 1 / 100000 →
        H ^ ((1 - τ) / 2) ≤ A → A ≤ H ^ ((1 : ℝ) / 2) →
        0 ≤ N → N ≤ H ^ (1 + η₀) →
        (∀ P ∈ Y, euclidParamNorm (P - P_star) < 4 * H) →
        (Y.card : ℝ) ≤ N →
        FrostmanBallBound (H ^ η₀) H Y →
        (∀ P ∈ Y, ∀ Q ∈ Y, childOf P ≠ childOf Q → H ^ (1 - 4 * γ) ≤ euclidParamNorm (P - Q)) →
        (∀ θ ∈ Θ, θ ∈ unitSphere 3) →
        IsSeparated (1 / A) Θ →
        (∀ θ ∈ Θ, ‖e₁ θ‖ = 1 ∧ ‖e₂ θ‖ = 1 ∧
          (∀ v : Space 3, v = (inner ℝ v (e₁ θ)) • e₁ θ + (inner ℝ v (e₂ θ)) • e₂ θ + (inner ℝ v θ) • θ)) →
        let K2 : ℝ := H ^ (2 * κ)
        let qIdx : Param 3 → Space 3 → Fin 3 → ℤ := fun P θ j =>
          match j with
          | 0 => Int.floor (piProj θ (P - P_star) / K2)
          | 1 => Int.floor (inner ℝ (P.1 - P_star.1) (e₁ θ) / (A * K2))
          | 2 => Int.floor (inner ℝ (P.1 - P_star.1) (e₂ θ) / (A * K2))
        let bigBox : Space 3 → (Fin 3 → ℤ) → Finset (Param 3) := fun θ q =>
          Y.filter (fun P => ∀ j : Fin 3, |qIdx P θ j - q j| ≤ 50)
        ∀ (c_star : Space 3 → (Fin 3 → ℤ) → ι),
          (∀ θ ∈ Θ, ∀ q : Fin 3 → ℤ, ∀ c : ι,
            ((bigBox θ q).filter (fun P => childOf P = c)).card ≤
            ((bigBox θ q).filter (fun P => childOf P = c_star θ q)).card) →
          (((Y ×ˢ Θ).filter (fun p =>
            ∃ q : Fin 3 → ℤ,
              (∀ j : Fin 3, |qIdx p.1 p.2 j - q j| ≤ 12) ∧
              childOf p.1 ≠ c_star p.2 q)).card : ℝ) ≤
            C_del * N * H ^ ((9 : ℝ) / 10))
    (hWideDel : ∃ C_wide : ℝ, 0 < C_wide ∧
      ∀ (T A : ℝ) (X : Finset (Param 3)) (Θ : Finset (Space 3))
        (B : ℕ) (ω_list : Fin B → Space 3) (s_list : Fin B → ℝ),
        2 ≤ T →
        T ^ ((49 : ℝ) / 100) ≤ A → A ≤ T ^ ((1 : ℝ) / 2) →
        (∀ Q ∈ X, Q ∈ paramBall 0 (4 * T)) →
        FrostmanBallBound (4 * T ^ ((1 : ℝ) / 100)) (20 * T) X →
        (∀ θ ∈ Θ, θ ∈ unitSphere 3) →
        IsSeparated (1 / A) Θ →
        (∀ j : Fin B, ω_list j ∈ unitSphere 3) →
        (((X ×ˢ Θ).filter (fun p =>
          ∃ j : Fin B, ‖ω_list j - p.2‖ ≤ 20 / A ∧
            |piProj (ω_list j) p.1 - s_list j| ≤ T ^ ((1 : ℝ) / 16))).card : ℝ) ≤
          C_wide * A ^ 2 * T ^ (-(1 : ℝ) / 25) * ((X.card : ℝ) + (B : ℝ)))
    (hMaxSep : ∀ (A : ℝ), 2 ≤ A → ∃ Θ : Finset (Space 3), IsMaximalSeparated (1 / A) Θ)
    (c₀ C₀ : ℝ) (hc₀ : 0 < c₀) (hc₀C₀ : c₀ < C₀) :
    ∃ (radExt : (ℝ → Space 3 → ℂ) → ℝ → Space 3 → ℂ)
      (radExtSp : (Space 3 → ℂ) → Space 3 → ℂ)
      (C_rad82 C_rad2J C_SJ C_m C_err C_kill_M C_kill_tail C_L1 C_L2 C_del C_wide : ℝ),
      1 ≤ C_rad82 ∧ 1 ≤ C_rad2J ∧ 1 ≤ C_SJ ∧ 1 ≤ C_m ∧
      0 < C_err ∧ 0 < C_kill_M ∧ 0 < C_kill_tail ∧ 0 < C_L1 ∧ 0 < C_L2 ∧ 0 < C_del ∧ 0 < C_wide ∧
      -- `radExt` basic properties
      (∀ h ρ u, u ∈ unitSphere 3 → radExt h ρ u = h ρ u) ∧
      (∀ h ρ u, radExt (radExt h) ρ u = radExt h ρ u) ∧
      (∀ h, ContDiff ℝ (∞ : WithTop ℕ∞) (fun p : ℝ × Space 3 => h p.1 p.2) →
        ContDiff ℝ (∞ : WithTop ℕ∞) (fun p : ℝ × Space 3 => radExt h p.1 p.2)) ∧
      (∀ h ρ₀, (∀ u, h ρ₀ u = 0) → ∀ u, radExt h ρ₀ u = 0) ∧
      (∀ A C h, 1 ≤ A → 0 ≤ C → Assembly3DProp63L1.HasAmpBoundJ 82 A C h →
        Assembly3DProp63L1.HasAmpBoundJ 82 A (C_rad82 * C) (radExt h)) ∧
      (∀ A h, 1 ≤ A → ContDiff ℝ (∞ : WithTop ℕ∞) (fun p : ℝ × Space 3 => h p.1 p.2) →
        (∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ < c₂ ∧ ∀ ρ ∉ Icc c₁ c₂, ∀ u, h ρ u = 0) →
        S_norm_sq (2 * J_step) A (radExt h) ≤ C_rad2J * S_norm_sq (2 * J_step) A h) ∧
      -- Single parent-cube step theorem
      ∀ (H A r_lo r_hi : ℝ) (v : Param 3) (idx : (Fin 3 → ℤ) × ℤ)
        (S_par P_later : Finset (Param 3))
        (cOf : Param 3 → (Fin 3 → ℤ) × ℤ)
        (h : Param 3 → ℝ → Space 3 → ℂ),
        let K : ℝ := H ^ ((1 : ℝ) / 10 ^ 7)
        let P_star : Param 3 := cubeCenterA H v idx
        let I_child : Finset ((Fin 3 → ℤ) × ℤ) := S_par.image cOf
        let Later_Q : Finset (Param 3) := P_later.filter (fun P' => |‖P_star.1 - P'.1‖ - P'.2| ≤ 10 * H)
        (2 : ℝ) ^ J_step ≤ H →
        12 ≤ c₀ * K →
        H ^ ((1 - (1 : ℝ) / 10 ^ 16) / 2) ≤ A → A ≤ H ^ ((1 : ℝ) / 2) →
        c₀ / 2 ≤ r_lo → r_lo < r_hi → r_hi ≤ 2 * C₀ →
        (∀ P ∈ S_par, P ∈ paramCube H v idx) →
        (S_par.card : ℝ) ≤ H ^ (1 + (1 : ℝ) / 100000) →
        FrostmanBallBound (H ^ ((1 : ℝ) / 100000)) H S_par →
        (∀ P ∈ S_par, ∀ Q ∈ S_par, cOf P ≠ cOf Q → H ^ (1 - 4 * ((1 : ℝ) / 10 ^ 9)) ≤ euclidParamNorm (P - Q)) →
        (P_later.Nonempty → FrostmanBallBound (4 * H ^ ((1 : ℝ) / 100)) (20 * H) S_par) →
        (∀ P' ∈ P_later, H ^ 8 ≤ P'.2) →
        (∀ P ∈ S_par, ContDiff ℝ (∞ : WithTop ℕ∞) (fun p : ℝ × Space 3 => h P p.1 p.2)) →
        (∀ P ∈ S_par, ∀ ρ ∉ Icc r_lo r_hi, ∀ u, h P ρ u = 0) →
        (∀ P ∈ S_par, ∀ ρ u, radExt (h P) ρ u = h P ρ u) →
        (∀ P ∈ S_par, ∀ ρ, ∀ u ∈ unitSphere 3, ‖h P ρ u‖ ≤ 4) →
        ∃ (h_next e_next : Param 3 → ℝ → Space 3 → ℂ) (m_next : Param 3 → Space 3 → ℂ),
          -- (1) Smoothness, `radExt` idempotence, and radial support in `[r_lo - K⁻¹, r_hi + K⁻¹]`
          (∀ P ∈ S_par,
            ContDiff ℝ (∞ : WithTop ℕ∞) (fun p : ℝ × Space 3 => h_next P p.1 p.2) ∧
            ContDiff ℝ (∞ : WithTop ℕ∞) (m_next P) ∧
            ContDiff ℝ (∞ : WithTop ℕ∞) (fun p : ℝ × Space 3 => e_next P p.1 p.2) ∧
            (∀ ρ ∉ Icc (r_lo - K⁻¹) (r_hi + K⁻¹), ∀ u, h_next P ρ u = 0) ∧
            (∀ ρ u, radExt (h_next P) ρ u = h_next P ρ u)) ∧
          -- (2) Global exact decomposition `h_next = m_next * h + e_next` EVERYWHERE on `ℝ × Space 3`
          (∀ P ∈ S_par,
            (∀ ρ u, h_next P ρ u = m_next P u * h P ρ u + e_next P ρ u) ∧
            (∀ u ∈ unitSphere 3, ‖m_next P u‖ ≤ 1) ∧
            (∀ l ≤ 82, ∀ u ∈ unitSphere 3, ‖iteratedFDeriv ℝ l (m_next P) u‖ ≤ C_m * A ^ l)) ∧
          -- (3) `S_norm_sq` propagation
          (∀ P ∈ S_par,
            S_norm_sq (2 * J_step) A (h_next P) ≤
              C_SJ * (1 + H / A ^ 2) ^ (8 * J_step) * S_norm_sq (2 * J_step) A (h P)) ∧
          -- (4) `HasAmpBoundJ 82` on `e_next P`
          (∀ P ∈ S_par,
            let lam_exp : ℝ := (82 + 4 : ℝ) / (2 * 1000000000 : ℝ)
            let err_P : ℝ := C_err * (1 + H / A ^ 2) ^ 82 * K⁻¹ *
              (4 : ℝ) ^ (1 - lam_exp) *
              (A * (1 + H / A ^ 2) ^ (2 * J_step) * Real.sqrt (S_norm_sq (2 * J_step) A (h P))) ^ lam_exp
            Assembly3DProp63L1.HasAmpBoundJ 82 A err_P (e_next P)) ∧
          -- (5) Killed-direction pointwise bound for every `P' ∈ P_later` hitting the near shell
          (∀ P ∈ S_par, ∀ P' ∈ P_later,
            |‖P.1 - P'.1‖ - P'.2| ≤ 4 * H →
            |P'.2 - P.2 - ‖P'.1 - P.1‖| ≤ H ^ ((1 : ℝ) / 19) →
            ∀ ρ : ℝ, ∀ w ∈ unitSphere 3,
              ‖w - ‖P'.1 - P.1‖⁻¹ • (P.1 - P'.1)‖ ≤ 2 * H / Real.sqrt ‖P'.1 - P.1‖ →
              ‖h_next P ρ w‖ ≤
                C_kill_M * K ^ ((3 : ℤ) - (M_step : ℤ)) * 4 +
                C_kill_tail * K ^ ((3 : ℤ) - 4 * (J_step : ℤ)) *
                  A * (1 + H / A ^ 2) ^ (2 * J_step) * Real.sqrt (S_norm_sq (2 * J_step) A (h P))) ∧
          -- (6) Summed `L¹` deletion cost across `P ∈ S_par`
          (∀ (C_amp R_max : ℝ), 0 ≤ C_amp → 0 ≤ R_max →
            (∀ P ∈ S_par, 1 ≤ P.2 ∧ P.2 ≤ R_max ∧ A ≤ Real.sqrt P.2 ∧
              Assembly3DProp63L1.HasAmpBoundJ 4 A C_amp (h P)) →
            let lam_exp : ℝ := (82 + 4 : ℝ) / (2 * 1000000000 : ℝ)
            let err_of : Param 3 → ℝ := fun P =>
              C_err * (1 + H / A ^ 2) ^ 82 * K⁻¹ * (4 : ℝ) ^ (1 - lam_exp) *
                (A * (1 + H / A ^ 2) ^ (2 * J_step) * Real.sqrt (S_norm_sq (2 * J_step) A (h P))) ^ lam_exp
            ∑ P ∈ S_par,
              eLpNorm (fun x =>
                Assembly3DProp63L1.polarInvFourier (Assembly3DProp63L1.polarDensity P (h P)) x -
                Assembly3DProp63L1.polarInvFourier (Assembly3DProp63L1.polarDensity P (h_next P)) x) 1 volume ≤
              ENNReal.ofReal (C_L1 * (∑ P ∈ S_par, P.2 ^ 2 * (err_of P + K ^ (-(M_step : ℤ)) * C_amp)) +
                C_L1 * C_amp * R_max ^ 2 *
                  (C_del * (S_par.card : ℝ) * H ^ ((9 : ℝ) / 10) / A ^ 2 +
                   if P_later.Nonempty then C_wide * H ^ (-(1 : ℝ) / 25) * ((S_par.card : ℝ) + (Later_Q.card : ℝ)) else 0))) ∧
          -- (7) `L²` orthogonality across children
          ((∫ p : Metric.sphere (0 : Space 3) 1 × ℝ,
              ‖∑ P ∈ S_par, Assembly3DProp63L1.polarDensity P (h_next P) p‖ ^ 2
                ∂((volume : Measure (Space 3)).toSphere.prod volume)) ≤
            (1 + H ^ (-2 : ℤ)) * ∑ c ∈ I_child,
              (∫ p : Metric.sphere (0 : Space 3) 1 × ℝ,
                ‖∑ P ∈ S_par.filter (fun P => cOf P = c), Assembly3DProp63L1.polarDensity P (h P) p‖ ^ 2
                  ∂((volume : Measure (Space 3)).toSphere.prod volume)) +
            C_L2 * (1 + H ^ 2) * (S_par.card : ℝ) *
              ∑ P ∈ S_par, P.2 ^ 2 *
                (K ^ (-(2 * M_step : ℤ)) * 16 +
                 K ^ (-(8 * J_step : ℤ)) * (1 + H / A ^ 2) ^ (4 * J_step) *
                   S_norm_sq (2 * J_step) A (h P))) := by
  obtain ⟨radExt, radExtSp, hrad_sph, hradSp_sph, hrad_cd, hradSp_cd, hrad_zero, hrad_eq, hrad_bd⟩ :=
    exists_radExt_package
  obtain ⟨C_rad82, hCrad82_ge1, hrad82_amp, hrad82_sp, _⟩ := hrad_bd 82
  obtain ⟨C_rad2J, hCrad2J_ge1, _, _, hrad2J_S⟩ := hrad_bd (2 * J_step)
  obtain ⟨C_SJ0, C_m0, C_err0, C_kill_M, C_kill_tail, C_L1_0, C_L2,
    hCSJ0, hCm0, hCerr0, hCkm, hCkt, hCL10, hCL2, hStep⟩ :=
    parent_cube_deletion_step hArch c₀ C₀ hc₀ hc₀C₀ 82 J_step M_step
      (by norm_num) (by unfold J_step; norm_num) (by unfold M_step; norm_num)
  obtain ⟨C_del, hCdel, hDel⟩ := hChildDel
  obtain ⟨C_wide, hCwide, hWide⟩ := hWideDel
  refine ⟨radExt, radExtSp, C_rad82, C_rad2J, C_rad2J * C_SJ0, C_rad82 * C_m0, C_rad82 * C_err0,
    C_kill_M, C_kill_tail, C_L1_0, C_L2, C_del, C_wide,
    hCrad82_ge1, hCrad2J_ge1, by nlinarith, by nlinarith,
    by positivity, hCkm, hCkt, hCL10, hCL2, hCdel, hCwide,
    hrad_sph, fun h ρ u => by
      have h1 := hrad_eq (radExt h) (fun _ => 0) (fun _ _ => 0) h (fun r w hw => by simp [hrad_sph h r w hw]) ρ u
      have h2 : radExt (fun _ _ => (0 : ℂ)) ρ u = 0 := hrad_zero _ ρ (fun _ => rfl) u
      rw [h2, mul_zero, zero_add] at h1; exact h1,
    hrad_cd, hrad_zero, hrad82_amp, hrad2J_S, ?_⟩
  intro H A r_lo r_hi v idx S_par P_later cOf h K P_star I_child Later_Q
    hH_big hcK hA_lo hA_hi hrlo hrlohi hrhi hSpar_cube hSpar_card hSpar_frost
    hchild_sep hFrost_wide hPlater hh_cd hh_supp hh_rad hh_Linf
  have hH2 : 2 ≤ H := le_trans (by norm_num) (le_trans (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by unfold J_step; norm_num : 1 ≤ J_step)) hH_big)
  have hH_pos : 0 < H := by linarith
  have hK_pos : 0 < K := Real.rpow_pos_of_pos hH_pos _
  have hK_ge12 : 12 ≤ K := by
    have h1 : (2 : ℝ) ^ (100 : ℕ) ≤ K := by
      dsimp [K]
      rw [show (2 : ℝ) ^ (100 : ℕ) = ((2 : ℝ) ^ J_step) ^ ((1 : ℝ) / 10 ^ 7) by
        rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; congr 1; unfold J_step; norm_num]
      exact Real.rpow_le_rpow (by positivity) hH_big (by norm_num)
    have h2 : (12 : ℝ) ≤ (2 : ℝ) ^ (100 : ℕ) := by norm_num
    linarith
  have hA_ge20 : 20 ≤ A := by
    have h1 : (2 : ℝ) ^ (100 : ℕ) ≤ H ^ ((1 - (1 : ℝ) / 10 ^ 16) / 2) := by
      have h2 : (2 : ℝ) ^ (100 : ℕ) ≤ ((2 : ℝ) ^ J_step) ^ ((1 - (1 : ℝ) / 10 ^ 16) / 2) := by
        rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by unfold J_step; norm_num)
      exact h2.trans (Real.rpow_le_rpow (by positivity) hH_big (by norm_num))
    have h2 : (20 : ℝ) ≤ (2 : ℝ) ^ (100 : ℕ) := by norm_num
    linarith
  have hA_pos : 0 < A := by linarith
  -- Choose maximal `(1/A)`-separated set `Θ` and orthonormal frames `(e₁ θ, e₂ θ)`
  obtain ⟨Θ, hΘ⟩ := hMaxSep A (by linarith)
  let frameOf : Space 3 → Space 3 × Space 3 := fun θ =>
    if hθ : ‖θ‖ = 1 then
      let hEx := exists_orthonormal_frame_3d θ hθ
      (Classical.choose hEx, Classical.choose (Classical.choose_spec hEx))
    else (0, 0)
  let e₁ : Space 3 → Space 3 := fun θ => (frameOf θ).1
  let e₂ : Space 3 → Space 3 := fun θ => (frameOf θ).2
  have hFr : ∀ θ ∈ Θ, ‖e₁ θ‖ = 1 ∧ ‖e₂ θ‖ = 1 ∧
      inner ℝ (e₁ θ) (e₂ θ) = 0 ∧ inner ℝ (e₁ θ) θ = 0 ∧ inner ℝ (e₂ θ) θ = 0 ∧
      ∀ w : Space 3, w = (inner ℝ w (e₁ θ)) • e₁ θ + (inner ℝ w (e₂ θ)) • e₂ θ + (inner ℝ w θ) • θ := by
    intro θ hθ
    have hθ1 : ‖θ‖ = 1 := mem_sphere_zero_iff_norm.1 (hΘ.1 θ hθ)
    dsimp [e₁, e₂, frameOf]; rw [dif_pos hθ1]
    exact Classical.choose_spec (Classical.choose_spec (exists_orthonormal_frame_3d θ hθ1))
  -- Child matching deletion set `Ω_child`
  let K2 : ℝ := K ^ 2
  have hK2_eq : K2 = H ^ (2 * ((1 : ℝ) / 10 ^ 7)) := by
    dsimp [K2, K]
    rw [← Real.rpow_natCast (H ^ ((1 : ℝ) / 10 ^ 7)) 2, ← Real.rpow_mul hH_pos.le]
    congr 1; ring
  let qIdx : Param 3 → Space 3 → Fin 3 → ℤ := fun P θ j =>
    match j with
    | 0 => Int.floor (piProj θ (P - P_star) / K2)
    | 1 => Int.floor (inner ℝ (P.1 - P_star.1) (e₁ θ) / (A * K2))
    | 2 => Int.floor (inner ℝ (P.1 - P_star.1) (e₂ θ) / (A * K2))
  have hqIdx_beta : ∀ P θ j, qIdx P θ j = Int.floor (chartBeta P P_star A θ (e₁ θ) (e₂ θ) j / K ^ 2) := by
    intro P θ j
    fin_cases j
    · rfl
    · dsimp [qIdx, chartBeta, toL3, K2]
      congr 1; field_simp [hA_pos.ne', hK_pos.ne']
    · dsimp [qIdx, chartBeta, toL3, K2]
      congr 1; field_simp [hA_pos.ne', hK_pos.ne']
  let bigBox : Space 3 → (Fin 3 → ℤ) → Finset (Param 3) := fun θ q =>
    S_par.filter (fun P => ∀ j : Fin 3, |qIdx P θ j - q j| ≤ 50)
  have hcOf_mem : ∀ P ∈ S_par, cOf P ∈ I_child := fun P hP => Finset.mem_image_of_mem cOf hP
  let c_star : Space 3 → (Fin 3 → ℤ) → (Fin 3 → ℤ) × ℤ := fun θ q =>
    Classical.choose (exists_max_child S_par cOf I_child hcOf_mem (bigBox θ q) (Finset.filter_subset _ _))
  have hc_star_max : ∀ θ q c, ((bigBox θ q).filter (fun P => cOf P = c)).card ≤
      ((bigBox θ q).filter (fun P => cOf P = c_star θ q)).card := fun θ q =>
    Classical.choose_spec (exists_max_child S_par cOf I_child hcOf_mem (bigBox θ q) (Finset.filter_subset _ _))
  let boxZ : (Fin 3 → ℤ) → Set (Space 3) := fun z =>
    {x : Space 3 | ∀ i : Fin 3, ((z i : ℝ) - 1) * K ^ 2 ≤ x i ∧ x i ≤ ((z i : ℝ) + 2) * K ^ 2}
  let offs4 : Finset (Fin 3 → ℤ) := Fintype.piFinset fun _ : Fin 3 => Finset.Icc (-4 : ℤ) 4
  let activeZ : Space 3 → Finset (Fin 3 → ℤ) := fun θ =>
    (S_par ×ˢ offs4).image fun p => fun j => qIdx p.1 θ j + p.2 j
  let Ω_child : ((Fin 3 → ℤ) × ℤ) → Space 3 → Set (Space 3) := fun c θ =>
    ⋃ z ∈ (activeZ θ).filter (fun z => c ≠ c_star θ z), boxZ z
  -- Top-scale wide-contact deletion set `Ω_wide` (empty if `P_later = ∅`)
  let ωOf : Param 3 → Space 3 := fun P' => ‖P_star.1 - P'.1‖⁻¹ • (P_star.1 - P'.1)
  let sOf : Param 3 → ℝ := fun P' => P'.2 - ‖P_star.1 - P'.1‖ - P_star.2
  let L_lin : Param 3 → Space 3 → Space 3 → ℝ := fun P' θ x =>
    x 0 + (A * inner ℝ (ωOf P') (e₁ θ)) * x 1 + (A * inner ℝ (ωOf P') (e₂ θ)) * x 2
  let Ω_wide : Space 3 → Set (Space 3) := fun θ =>
    ⋃ P' ∈ Later_Q.filter (fun P' => ‖ωOf P' - θ‖ ≤ 20 / A),
      {x : Space 3 | |L_lin P' θ x - sOf P'| ≤ (1 / 2) * H ^ ((1 : ℝ) / 16) ∧ ‖x‖ ≤ 8 * H}
  let Ω : ((Fin 3 → ℤ) × ℤ) → Space 3 → Set (Space 3) := fun c θ => Ω_child c θ ∪ Ω_wide θ
  -- Measurability & boundedness of `Ω c θ`
  have hΩ_mb : ∀ c θ, MeasurableSet (Ω c θ) ∧ Bornology.IsBounded (Ω c θ) := by
    intro c θ
    have hbox_mb : ∀ z : Fin 3 → ℤ, MeasurableSet (boxZ z) ∧ Bornology.IsBounded (boxZ z) := by
      intro z
      have hmeas : MeasurableSet (boxZ z) := by
        have heq : boxZ z = ⋂ i : Fin 3,
            ({x : Space 3 | ((z i : ℝ) - 1) * K ^ 2 ≤ x i} ∩ {x : Space 3 | x i ≤ ((z i : ℝ) + 2) * K ^ 2}) := by
          ext x; simp [boxZ]
        rw [heq]
        exact MeasurableSet.iInter fun i =>
          (isClosed_le continuous_const (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i)).measurableSet.inter
            (isClosed_le (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i) continuous_const).measurableSet
      have hbnd : Bornology.IsBounded (boxZ z) := by
        let Mz : ℕ := Finset.univ.sup fun i : Fin 3 => (|z i| + 3 : ℤ).toNat
        let R : ℝ := 3 * (Mz : ℝ) * K ^ 2 + 1
        refine (Metric.isBounded_closedBall (x := (0 : Space 3)) (r := R)).subset fun x hx => ?_
        rw [Metric.mem_closedBall, dist_zero_right]
        have hcoord : ∀ i : Fin 3, |x i| ≤ ((|z i| + 3 : ℤ).toNat : ℝ) * K ^ 2 := fun i => by
          have hi := hx i
          have hzi : (|z i| : ℝ) + 3 = ((|z i| + 3 : ℤ).toNat : ℝ) := by
            have hnn : 0 ≤ |z i| + 3 := by positivity
            have := Int.toNat_of_nonneg hnn
            exact_mod_cast this.symm
          rw [← hzi, abs_le]
          have h1 : -(|z i| : ℝ) ≤ (z i : ℝ) := by exact_mod_cast neg_abs_le (z i)
          have h2 : (z i : ℝ) ≤ (|z i| : ℝ) := by exact_mod_cast le_abs_self (z i)
          constructor <;> nlinarith [sq_pos_of_pos hK_pos]
        have hsq : ‖x‖ ^ 2 ≤ R ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
          simp only [Real.norm_eq_abs, sq_abs]
          have hleR : ∀ i : Fin 3, |x i| ≤ R / 3 := fun i => by
            have hsup : ((|z i| + 3 : ℤ).toNat : ℝ) ≤ (Mz : ℝ) := by
              exact_mod_cast Finset.le_sup (f := fun j : Fin 3 => (|z j| + 3 : ℤ).toNat) (Finset.mem_univ i)
            have h1 := hcoord i
            dsimp [R]; nlinarith [sq_pos_of_pos hK_pos]
          have h0 : x 0 ^ 2 ≤ (R / 3) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hleR 0) 2
          have h1 : x 1 ^ 2 ≤ (R / 3) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hleR 1) 2
          have h2 : x 2 ^ 2 ≤ (R / 3) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hleR 2) 2
          have hR_nn : 0 ≤ R := by dsimp [R]; positivity
          nlinarith
        exact le_of_sq_le_sq hsq (by dsimp [R]; positivity)
      exact ⟨hmeas, hbnd⟩
    have hch_m : MeasurableSet (Ω_child c θ) :=
      Finset.measurableSet_biUnion _ fun z _ => (hbox_mb z).1
    have hch_b : Bornology.IsBounded (Ω_child c θ) := by
      dsimp [Ω_child]
      induction ((activeZ θ).filter (fun z => c ≠ c_star θ z)) using Finset.induction_on with
      | empty => simp [Bornology.isBounded_empty]
      | insert a s _ ih =>
        rw [Finset.set_biUnion_insert]
        exact (hbox_mb a).2.union ih
    have hwi_m : MeasurableSet (Ω_wide θ) :=
      Finset.measurableSet_biUnion _ fun P' _ => by
        have hL_cont : Continuous (L_lin P' θ) :=
          ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0).add
            (continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 1))).add
            (continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2))
        exact ((isClosed_le (hL_cont.sub continuous_const).abs continuous_const).measurableSet).inter
          (isClosed_le continuous_norm continuous_const).measurableSet
    have hwi_b : Bornology.IsBounded (Ω_wide θ) :=
      (Metric.isBounded_closedBall (x := (0 : Space 3)) (r := 8 * H)).subset fun x hx => by
        simp only [Ω_wide, Set.mem_iUnion, Set.mem_ofPred_eq] at hx
        obtain ⟨_, _, _, hnx⟩ := hx
        rwa [Metric.mem_closedBall, dist_zero_right]
    exact ⟨hch_m.union hwi_m, hch_b.union hwi_b⟩
  -- Call `parent_cube_deletion_step`!
  have hPdist : ∀ P ∈ S_par, euclidParamNorm (P - P_star) < 4 * H := fun P hP =>
    lt_trans (mem_paramCube_dist_center_lt hH_pos v idx P (hSpar_cube P hP)).1 (by linarith)
  obtain ⟨h_raw, e_raw, m_raw, h1_raw, h2_raw, h3_raw, h4_raw, h5_raw, h6_raw, h7_raw⟩ :=
    hStep H A K r_lo r_hi P_star S_par cOf I_child Θ e₁ e₂ Ω h (fun _ => 4)
      (by linarith) hA_ge20 hK_ge12 hcK hrlo hrlohi hrhi hPdist hcOf_mem hΘ hFr hΩ_mb
      hh_cd hh_supp (fun P hP => ⟨by norm_num, hh_Linf P hP⟩)
  let h_next : Param 3 → ℝ → Space 3 → ℂ := fun P => radExt (h_raw P)
  let e_next : Param 3 → ℝ → Space 3 → ℂ := fun P => radExt (e_raw P)
  let m_next : Param 3 → Space 3 → ℂ := fun P => radExtSp (m_raw P)
  have hpol_eq_next : ∀ P ∈ S_par, Assembly3DProp63L1.polarDensity P (h_next P) =
      Assembly3DProp63L1.polarDensity P (h_raw P) := fun P _ => by
    ext ⟨ω_sph, ρ⟩
    unfold Assembly3DProp63L1.polarDensity
    dsimp [h_next]
    rw [hrad_sph (h_raw P) ρ (ω_sph : Space 3) ω_sph.2]
  refine ⟨h_next, e_next, m_next, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (1) Smoothness, `radExt` idempotence, and radial support
    intro P hP
    refine ⟨hrad_cd _ (h1_raw P hP).1, hradSp_cd _ (h1_raw P hP).2.1, hrad_cd _ (h1_raw P hP).2.2.1,
      fun ρ hρ u => hrad_zero (h_raw P) ρ ((h1_raw P hP).2.2.2 ρ hρ) u, fun ρ u => ?_⟩
    -- `radExt (radExt f) = radExt f` because `radExt f = f` on `𝕊²`!
    have h0 := hrad_eq (h_raw P) (fun _ => 1) (h_raw P) (fun _ _ => 0)
      (fun r w _ => by ring) ρ u
    -- Direct 2-line proof via `hrad_eq` with `m_new = 0, e_new = h_raw P`? Even simpler:
    have h1 := hrad_eq (h_next P) (fun _ => 0) (fun _ _ => 0) (h_raw P)
      (fun r w hw => by simp [h_next, hrad_sph _ r w hw]) ρ u
    have h2 : radExt (fun _ _ => (0 : ℂ)) ρ u = 0 := hrad_zero _ ρ (fun _ => rfl) u
    rw [h2, mul_zero, zero_add] at h1
    exact h1
  · -- (2) Global exact decomposition `h_next = m_next * h + e_next` EVERYWHERE
    intro P hP
    refine ⟨fun ρ u => ?_, fun u hu => by dsimp [m_next]; rw [hradSp_sph _ u hu]; exact (h2_raw P hP).2.1 u hu,
      fun l hl u hu => ?_⟩
    · have h1 := hrad_eq (h_raw P) (m_raw P) (h P) (e_raw P) (h2_raw P hP).1 ρ u
      rwa [hh_rad P hP ρ u] at h1
    · exact hrad82_sp A C_m0 (m_raw P) (by linarith) (by linarith) (h1_raw P hP).2.1 (h2_raw P hP).2.2 l hl u hu
  · -- (3) `S_norm_sq` propagation
    intro P hP
    have hS_rad := hrad2J_S A (h_raw P) (by linarith) (h1_raw P hP).1
      ⟨r_lo - K⁻¹, r_hi + K⁻¹, by
        have hK1 : K⁻¹ ≤ c₀ / 12 := by rw [inv_le_iff_one_le_mul₀' hK_pos]; linarith
        linarith,
        by linarith [inv_pos.2 hK_pos], (h1_raw P hP).2.2.2⟩
    calc S_norm_sq (2 * J_step) A (h_next P)
        ≤ C_rad2J * S_norm_sq (2 * J_step) A (h_raw P) := hS_rad
      _ ≤ C_rad2J * (C_SJ0 * (1 + H / A ^ 2) ^ (8 * J_step) * S_norm_sq (2 * J_step) A (h P)) :=
          mul_le_mul_of_nonneg_left (h3_raw P hP) (by linarith)
      _ = C_rad2J * C_SJ0 * (1 + H / A ^ 2) ^ (8 * J_step) * S_norm_sq (2 * J_step) A (h P) := by ring
  · -- (4) `HasAmpBoundJ 82` on `e_next P`
    intro P hP
    have h4 := h4_raw P hP
    have herr_nn : 0 ≤ C_err0 * (1 + H / A ^ 2) ^ 82 * K⁻¹ * (4 : ℝ) ^ (1 - (82 + 4 : ℝ) / (2 * 1000000000 : ℝ)) *
        (A * (1 + H / A ^ 2) ^ (2 * J_step) * Real.sqrt (S_norm_sq (2 * J_step) A (h P))) ^
          ((82 + 4 : ℝ) / (2 * 1000000000 : ℝ)) := by positivity
    have hrad4 := hrad82_amp A _ (e_raw P) (by linarith) herr_nn h4
    refine hasAmpBoundJ_mono le_rfl (by linarith) le_rfl (by positivity) (le_of_eq (by ring)) hrad4
  · -- (5) Killed-direction pointwise bound for near-shell `P' ∈ P_later`
    intro P hP P' hP' hD_shell hΔ_small ρ w hw hw_cap
    dsimp [h_next]
    rw [hrad_sph (h_raw P) ρ w hw]
    refine h5_raw P hP ρ w hw fun θ hθ hlt => Set.Subset.trans ?_ Set.subset_union_right
    -- Show `P' ∈ Later_Q`, `‖ωOf P' - θ‖ ≤ 20 / A`, and `closedBall (chartBeta ...) (2 K²) ⊆ Ω_wide_P'`!
    have hP'_R : H ^ 8 ≤ P'.2 := hPlater P' hP'
    have hP_cen := mem_paramCube_dist_center_lt hH_pos v idx P (hSpar_cube P hP)
    have hH_pow8 : 100 * H ≤ H ^ 8 := by
      have h1 : (100 : ℝ) ≤ H ^ 7 := by
        have : (100 : ℝ) ≤ (2 : ℝ) ^ 7 := by norm_num
        exact this.trans (pow_le_pow_left₀ (by norm_num) hH2 7)
      nlinarith [show H * H ^ 7 = H ^ 8 by ring]
    have hD0_shell : |‖P_star.1 - P'.1‖ - P'.2| ≤ 10 * H := by
      have htri : |‖P_star.1 - P'.1‖ - ‖P.1 - P'.1‖| ≤ ‖P_star.1 - P.1‖ := by
        simpa [sub_sub_sub_cancel_right] using abs_norm_sub_norm_le (P_star.1 - P'.1) (P.1 - P'.1)
      have hcomb : |‖P_star.1 - P'.1‖ - P'.2| ≤ |‖P_star.1 - P'.1‖ - ‖P.1 - P'.1‖| + |‖P.1 - P'.1‖ - P'.2| := by
        simpa [sub_add_sub_cancel] using abs_add_le (‖P_star.1 - P'.1‖ - ‖P.1 - P'.1‖) (‖P.1 - P'.1‖ - P'.2)
      rw [norm_sub_rev P_star.1 P.1] at htri
      linarith [hP_cen.2.1, hD_shell]
    have hP'_Later : P' ∈ Later_Q := Finset.mem_filter.2 ⟨hP', hD0_shell⟩
    set D₀ : ℝ := ‖P_star.1 - P'.1‖
    set D : ℝ := ‖P'.1 - P.1‖
    have hD_eq : D = ‖P.1 - P'.1‖ := norm_sub_rev _ _
    have hD0_ge : P'.2 / 2 ≤ D₀ := by linarith [(abs_le.1 hD0_shell).1]
    have hD_ge : P'.2 / 2 ≤ D := by rw [hD_eq]; linarith [(abs_le.1 hD_shell).1]
    have hD0_pos : 0 < D₀ := by linarith [pow_pos hH_pos 8]
    have hD_pos : 0 < D := by linarith [pow_pos hH_pos 8]
    have hω_unit : ‖ωOf P'‖ = 1 := by
      dsimp [ωOf]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hD0_pos), inv_mul_cancel₀ hD0_pos.ne']
    -- Distance `‖ωOf P' - θ‖ ≤ 20 / A`
    have hω_diff : ‖ωOf P' - D⁻¹ • (P.1 - P'.1)‖ ≤ 2 * H / D₀ := by
      rw [hD_eq, norm_sub_rev]
      have h1 := norm_unit_sub_le (x := P.1 - P'.1) (y := P_star.1 - P'.1) (by rwa [← hD_eq]) hD0_pos
      have hsub : (P.1 - P'.1) - (P_star.1 - P'.1) = P.1 - P_star.1 := by abel
      rw [hsub] at h1
      exact h1.trans (div_le_div_of_nonneg_right (by linarith [hP_cen.2.1]) hD0_pos.le)
    have h2H_D0 : 2 * H / D₀ ≤ 1 / A := by
      rw [div_le_div_iff₀ hD0_pos hA_pos]
      have h1 : 2 * H * A ≤ 2 * H ^ 2 := by
        have hAH : A ≤ H := hA_hi.trans (by
          calc H ^ ((1 : ℝ) / 2) ≤ H ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
            _ = H := Real.rpow_one H)
        nlinarith
      have h2 : 4 * H ^ 2 ≤ H ^ 8 := by
        have : (4 : ℝ) ≤ H ^ 6 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hH2 6)
        nlinarith [sq_nonneg H, show H ^ 2 * H ^ 6 = H ^ 8 by ring]
      linarith [h1, h2, hD0_ge, hP'_R]
    have h2H_sqD : 2 * H / Real.sqrt D ≤ 1 / A := by
      rw [div_le_div_iff₀ (Real.sqrt_pos.2 hD_pos) hA_pos, one_mul]
      refine le_of_sq_le_sq ?_ (Real.sqrt_nonneg D)
      rw [Real.sq_sqrt hD_pos.le]
      have hA2 : A ^ 2 ≤ H := by
        have h1 := pow_le_pow_left₀ hA_pos.le hA_hi 2
        rwa [← Real.rpow_natCast (H ^ ((1 : ℝ) / 2)) 2, ← Real.rpow_mul hH_pos.le,
          show (1 : ℝ) / 2 * (2 : ℕ) = 1 by norm_num, Real.rpow_one] at h1
      have h8 : 8 * H ^ 3 ≤ H ^ 8 := by
        have : (8 : ℝ) ≤ H ^ 5 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hH2 5)
        nlinarith [pow_nonneg hH_pos.le 3, show H ^ 3 * H ^ 5 = H ^ 8 by ring]
      nlinarith [sq_nonneg H, show (2 * H * A) ^ 2 = 4 * H ^ 2 * A ^ 2 by ring]
    have hω_θ : ‖ωOf P' - θ‖ ≤ 20 / A := by
      have htri : ‖ωOf P' - θ‖ ≤ ‖ωOf P' - D⁻¹ • (P.1 - P'.1)‖ + ‖D⁻¹ • (P.1 - P'.1) - w‖ + ‖w - θ‖ := by
        have h1 : ωOf P' - θ = (ωOf P' - D⁻¹ • (P.1 - P'.1)) + (D⁻¹ • (P.1 - P'.1) - w) + (w - θ) := by abel
        rw [h1]; exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      rw [norm_sub_rev (D⁻¹ • (P.1 - P'.1)) w] at htri
      linarith [hω_diff, h2H_D0, hw_cap, h2H_sqD, hlt,
        show 1 / A + 1 / A + 2 / A ≤ 20 / A by rw [← add_div, ← add_div]; exact div_le_div_of_nonneg_right (by norm_num) hA_pos.le]
    -- Show `closedBall β (2 K²) ⊆ Ω_wide` piece for `P'`!
    intro x hx
    rw [Metric.mem_closedBall, dist_eq_norm] at hx
    refine Set.mem_iUnion₂.2 ⟨P', Finset.mem_filter.2 ⟨hP'_Later, hω_θ⟩, ?_⟩
    set β := chartBeta P P_star A θ (e₁ θ) (e₂ θ)
    have hθ1 : ‖θ‖ = 1 := mem_sphere_zero_iff_norm.1 (hΘ.1 θ hθ)
    have he1 : ‖e₁ θ‖ = 1 := (hFr θ hθ).1
    have he2 : ‖e₂ θ‖ = 1 := (hFr θ hθ).2.1
    have h1θ : inner ℝ (e₁ θ) θ = 0 := (hFr θ hθ).2.2.2.1
    have h2θ : inner ℝ (e₂ θ) θ = 0 := (hFr θ hθ).2.2.2.2.1
    have hfr := (hFr θ hθ).2.2.2.2.2
    -- 1. `‖x‖ ≤ 8 * H`:
    have hβ_norm : ‖β‖ ≤ 4 * H := by
      have h0 : |β 0| ≤ 2 * H := by
        change |(P.2 - P_star.2) + inner ℝ (P.1 - P_star.1) θ| ≤ 2 * H
        have hcs := abs_real_inner_le_norm (P.1 - P_star.1) θ
        rw [hθ1, mul_one] at hcs
        have htri := abs_add_le (P.2 - P_star.2) (inner ℝ (P.1 - P_star.1) θ)
        linarith [hP_cen.2.1, hP_cen.2.2]
      have h1 : |β 1| ≤ H := by
        change |inner ℝ (P.1 - P_star.1) (e₁ θ) / A| ≤ H
        rw [abs_div, abs_of_pos hA_pos, div_le_iff₀ hA_pos]
        have hcs := abs_real_inner_le_norm (P.1 - P_star.1) (e₁ θ)
        rw [he1, mul_one] at hcs
        nlinarith [hP_cen.2.1, hA_ge20]
      have h2 : |β 2| ≤ H := by
        change |inner ℝ (P.1 - P_star.1) (e₂ θ) / A| ≤ H
        rw [abs_div, abs_of_pos hA_pos, div_le_iff₀ hA_pos]
        have hcs := abs_real_inner_le_norm (P.1 - P_star.1) (e₂ θ)
        rw [he2, mul_one] at hcs
        nlinarith [hP_cen.2.1, hA_ge20]
      have hsq : ‖β‖ ^ 2 ≤ (4 * H) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
        simp only [Real.norm_eq_abs, sq_abs]
        have hs0 : β 0 ^ 2 ≤ (2 * H) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h0 2
        have hs1 : β 1 ^ 2 ≤ H ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
        have hs2 : β 2 ^ 2 ≤ H ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
        nlinarith [sq_nonneg H]
      exact le_of_sq_le_sq hsq (by linarith)
    have hK2_le_H : K ^ 2 ≤ H := by
      calc K ^ 2 = H ^ (2 * ((1 : ℝ) / 10 ^ 7)) := hK2_eq
        _ ≤ H ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        _ = H := Real.rpow_one H
    have hx_norm : ‖x‖ ≤ 8 * H := by
      have htri : ‖x‖ ≤ ‖x - β‖ + ‖β‖ := by
        have : x = (x - β) + β := by abel
        nth_rw 1 [this]; exact norm_add_le _ _
      linarith
    -- 2. `|L_lin P' θ x - sOf P'| ≤ (1/2) * H^(1/16)`:
    have hcoeff1 : |A * inner ℝ (ωOf P') (e₁ θ)| ≤ 20 := by
      have heq : inner ℝ (ωOf P') (e₁ θ) = inner ℝ (ωOf P' - θ) (e₁ θ) := by
        rw [inner_sub_left, real_inner_comm (e₁ θ) θ, h1θ, sub_zero]
      rw [heq, abs_mul, abs_of_pos hA_pos]
      have hcs := abs_real_inner_le_norm (ωOf P' - θ) (e₁ θ)
      rw [he1, mul_one] at hcs
      calc A * |inner ℝ (ωOf P' - θ) (e₁ θ)| ≤ A * (20 / A) :=
            mul_le_mul_of_nonneg_left (hcs.trans hω_θ) hA_pos.le
        _ = 20 := mul_div_cancel₀ 20 hA_pos.ne'
    have hcoeff2 : |A * inner ℝ (ωOf P') (e₂ θ)| ≤ 20 := by
      have heq : inner ℝ (ωOf P') (e₂ θ) = inner ℝ (ωOf P' - θ) (e₂ θ) := by
        rw [inner_sub_left, real_inner_comm (e₂ θ) θ, h2θ, sub_zero]
      rw [heq, abs_mul, abs_of_pos hA_pos]
      have hcs := abs_real_inner_le_norm (ωOf P' - θ) (e₂ θ)
      rw [he2, mul_one] at hcs
      calc A * |inner ℝ (ωOf P' - θ) (e₂ θ)| ≤ A * (20 / A) :=
            mul_le_mul_of_nonneg_left (hcs.trans hω_θ) hA_pos.le
        _ = 20 := mul_div_cancel₀ 20 hA_pos.ne'
    have hLip : |L_lin P' θ x - L_lin P' θ β| ≤ 41 * (2 * K ^ 2) := by
      have hsub : L_lin P' θ x - L_lin P' θ β =
          (x 0 - β 0) + (A * inner ℝ (ωOf P') (e₁ θ)) * (x 1 - β 1) +
            (A * inner ℝ (ωOf P') (e₂ θ)) * (x 2 - β 2) := by dsimp [L_lin]; ring
      rw [hsub]
      have hc : ∀ j : Fin 3, |x j - β j| ≤ 2 * K ^ 2 := fun j =>
        (by simpa [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (x - β) j : |x j - β j| ≤ ‖x - β‖).trans hx
      have htri : |(x 0 - β 0) + (A * inner ℝ (ωOf P') (e₁ θ)) * (x 1 - β 1) +
            (A * inner ℝ (ωOf P') (e₂ θ)) * (x 2 - β 2)| ≤
          |x 0 - β 0| + |A * inner ℝ (ωOf P') (e₁ θ)| * |x 1 - β 1| +
            |A * inner ℝ (ωOf P') (e₂ θ)| * |x 2 - β 2| := by
        calc _ ≤ |(x 0 - β 0) + (A * inner ℝ (ωOf P') (e₁ θ)) * (x 1 - β 1)| +
              |(A * inner ℝ (ωOf P') (e₂ θ)) * (x 2 - β 2)| := abs_add_le _ _
          _ ≤ |x 0 - β 0| + |(A * inner ℝ (ωOf P') (e₁ θ)) * (x 1 - β 1)| +
              |(A * inner ℝ (ωOf P') (e₂ θ)) * (x 2 - β 2)| := add_le_add (abs_add_le _ _) le_rfl
          _ = _ := by simp only [abs_mul]
      have h1 : |A * inner ℝ (ωOf P') (e₁ θ)| * |x 1 - β 1| ≤ 20 * (2 * K ^ 2) :=
        mul_le_mul hcoeff1 (hc 1) (abs_nonneg _) (by norm_num)
      have h2 : |A * inner ℝ (ωOf P') (e₂ θ)| * |x 2 - β 2| ≤ 20 * (2 * K ^ 2) :=
        mul_le_mul hcoeff2 (hc 2) (abs_nonneg _) (by norm_num)
      linarith [hc 0]
    have hL_pi : |L_lin P' θ β - piProj (ωOf P') (P - P_star)| ≤ 400 * H ^ ((1 : ℝ) / 10 ^ 16) := by
      have hdeq : L_lin P' θ β - piProj (ωOf P') (P - P_star) =
          (1 - inner ℝ (ωOf P') θ) * inner ℝ (P.1 - P_star.1) θ := by
        have hω_exp := hfr (ωOf P')
        have hin : inner ℝ (P.1 - P_star.1) (ωOf P') =
            inner ℝ (ωOf P') (e₁ θ) * inner ℝ (P.1 - P_star.1) (e₁ θ) +
            inner ℝ (ωOf P') (e₂ θ) * inner ℝ (P.1 - P_star.1) (e₂ θ) +
            inner ℝ (ωOf P') θ * inner ℝ (P.1 - P_star.1) θ := by
          nth_rw 1 [hω_exp]
          simp only [inner_add_right, real_inner_smul_right]
        have hβ0 : β 0 = (P.2 - P_star.2) + inner ℝ (P.1 - P_star.1) θ := rfl
        have hβ1 : β 1 = inner ℝ (P.1 - P_star.1) (e₁ θ) / A := rfl
        have hβ2 : β 2 = inner ℝ (P.1 - P_star.1) (e₂ θ) / A := rfl
        dsimp [L_lin]; unfold piProj
        simp only [Prod.fst_sub, Prod.snd_sub]
        rw [hβ0, hβ1, hβ2, hin]
        have h1 : A * inner ℝ (ωOf P') (e₁ θ) * (inner ℝ (P.1 - P_star.1) (e₁ θ) / A) =
            inner ℝ (ωOf P') (e₁ θ) * inner ℝ (P.1 - P_star.1) (e₁ θ) := by
          field_simp [hA_pos.ne']
        have h2 : A * inner ℝ (ωOf P') (e₂ θ) * (inner ℝ (P.1 - P_star.1) (e₂ θ) / A) =
            inner ℝ (ωOf P') (e₂ θ) * inner ℝ (P.1 - P_star.1) (e₂ θ) := by
          field_simp [hA_pos.ne']
        rw [h1, h2]; ring
      rw [hdeq, abs_mul]
      have h1m : |1 - inner ℝ (ωOf P') θ| ≤ 200 / A ^ 2 := by
        have hsq : ‖ωOf P' - θ‖ ^ 2 = 2 * (1 - inner ℝ (ωOf P') θ) := by
          rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
            real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hω_unit, hθ1,
            real_inner_comm θ (ωOf P')]
          ring
        have hnn : 0 ≤ 1 - inner ℝ (ωOf P') θ := by nlinarith [sq_nonneg ‖ωOf P' - θ‖]
        rw [abs_of_nonneg hnn]
        have hle := pow_le_pow_left₀ (norm_nonneg _) hω_θ 2
        rw [hsq, div_pow] at hle
        norm_num at hle
        have h400 : (400 : ℝ) / A ^ 2 = 2 * (200 / A ^ 2) := by ring
        linarith
      have hcs : |inner ℝ (P.1 - P_star.1) θ| ≤ H := by
        have := abs_real_inner_le_norm (P.1 - P_star.1) θ
        rw [hθ1, mul_one] at this; exact this.trans hP_cen.2.1
      have hHA2 : H / A ^ 2 ≤ H ^ ((1 : ℝ) / 10 ^ 16) := by
        have hA2_ge : H ^ (1 - (1 : ℝ) / 10 ^ 16) ≤ A ^ 2 := by
          have h1 := pow_le_pow_left₀ (Real.rpow_nonneg hH_pos.le _) hA_lo 2
          rwa [← Real.rpow_natCast _ 2, ← Real.rpow_mul hH_pos.le,
            show (1 - (1 : ℝ) / 10 ^ 16) / 2 * (2 : ℕ) = 1 - (1 : ℝ) / 10 ^ 16 by ring] at h1
        rw [div_le_iff₀ (sq_pos_of_pos hA_pos)]
        calc H = H ^ ((1 : ℝ) / 10 ^ 16) * H ^ (1 - (1 : ℝ) / 10 ^ 16) := by
              rw [← Real.rpow_add hH_pos, add_sub_cancel, Real.rpow_one]
          _ ≤ H ^ ((1 : ℝ) / 10 ^ 16) * A ^ 2 :=
              mul_le_mul_of_nonneg_left hA2_ge (Real.rpow_nonneg hH_pos.le _)
      calc |1 - inner ℝ (ωOf P') θ| * |inner ℝ (P.1 - P_star.1) θ|
          ≤ (200 / A ^ 2) * H := mul_le_mul h1m hcs (abs_nonneg _) (by positivity)
        _ = 200 * (H / A ^ 2) := by ring
        _ ≤ 200 * H ^ ((1 : ℝ) / 10 ^ 16) := mul_le_mul_of_nonneg_left hHA2 (by norm_num)
        _ ≤ 400 * H ^ ((1 : ℝ) / 10 ^ 16) := by linarith [Real.rpow_pos_of_pos hH_pos ((1 : ℝ) / 10 ^ 16)]
    have hpi_s : |piProj (ωOf P') (P - P_star) - sOf P'| ≤ H ^ ((1 : ℝ) / 19) + 1 := by
      have hlin := norm_add_linear_approx (a := P_star.1 - P'.1) (u := P.1 - P_star.1) hD0_pos (by linarith [hP_cen.2.1])
      have hsum_a : (P_star.1 - P'.1) + (P.1 - P_star.1) = P.1 - P'.1 := by abel
      rw [hsum_a, norm_sub_rev P.1 P'.1] at hlin
      have hcomb : piProj (ωOf P') (P - P_star) - sOf P' =
          -(P'.2 - P.2 - D) - (D - (D₀ + inner ℝ (ωOf P') (P.1 - P_star.1))) := by
        unfold piProj; dsimp [sOf, D, D₀, ωOf]; rw [real_inner_comm (P.1 - P_star.1)]; ring
      have herr_le1 : ‖P.1 - P_star.1‖ ^ 2 / D₀ ≤ 1 := by
        rw [div_le_one hD0_pos]
        have hsq : ‖P.1 - P_star.1‖ ^ 2 ≤ H ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hP_cen.2.1 2
        have h28 : 2 * H ^ 2 ≤ H ^ 8 := by
          have : (2 : ℝ) ≤ H ^ 6 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hH2 6)
          nlinarith [sq_nonneg H, show H ^ 2 * H ^ 6 = H ^ 8 by ring]
        linarith
      rw [hcomb]
      have htri := abs_sub (-(P'.2 - P.2 - D)) (D - (D₀ + inner ℝ (ωOf P') (P.1 - P_star.1)))
      rw [abs_neg] at htri
      linarith
    -- Combine the three error terms: `82 K² + 400 H^{10⁻¹⁶} + H^{1/19} + 1 ≤ (1/2) H^{1/16}`!
    have htot : |L_lin P' θ x - sOf P'| ≤ (1 / 2) * H ^ ((1 : ℝ) / 16) := by
      have htri1 : |L_lin P' θ x - sOf P'| ≤ |L_lin P' θ x - L_lin P' θ β| + |L_lin P' θ β - piProj (ωOf P') (P - P_star)| +
          |piProj (ωOf P') (P - P_star) - sOf P'| := by
        have h1 : L_lin P' θ x - sOf P' =
            (L_lin P' θ x - L_lin P' θ β) + (L_lin P' θ β - piProj (ωOf P') (P - P_star)) +
            (piProj (ωOf P') (P - P_star) - sOf P') := by ring
        rw [h1]; exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      have hH_1_16 : 10000 * H ^ ((1 : ℝ) / 19) ≤ H ^ ((1 : ℝ) / 16) := by
        have hpow : (10000 : ℝ) ≤ H ^ ((1 : ℝ) / 16 - (1 : ℝ) / 19) := by
          have h1 : (10000 : ℝ) ≤ (2 : ℝ) ^ (14 : ℕ) := by norm_num
          have h2 : (2 : ℝ) ^ (14 : ℕ) ≤ ((2 : ℝ) ^ J_step) ^ ((1 : ℝ) / 16 - (1 : ℝ) / 19) := by
            rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
            exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by unfold J_step; norm_num)
          exact h1.trans (h2.trans (Real.rpow_le_rpow (by positivity) hH_big (by norm_num)))
        calc 10000 * H ^ ((1 : ℝ) / 19) ≤ H ^ ((1 : ℝ) / 16 - (1 : ℝ) / 19) * H ^ ((1 : ℝ) / 19) :=
              mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg hH_pos.le _)
          _ = H ^ ((1 : ℝ) / 16) := by rw [← Real.rpow_add hH_pos, sub_add_cancel]
      have hK2_19 : K ^ 2 ≤ H ^ ((1 : ℝ) / 19) := by
        change K2 ≤ H ^ ((1 : ℝ) / 19)
        rw [hK2_eq]; exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      have htau_19 : H ^ ((1 : ℝ) / 10 ^ 16) ≤ H ^ ((1 : ℝ) / 19) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      have h1_19 : 1 ≤ H ^ ((1 : ℝ) / 19) := Real.one_le_rpow (by linarith) (by norm_num)
      linarith
    exact ⟨htot, hx_norm⟩
  · -- (6) Summed `L¹` deletion cost across `P ∈ S_par`
    intro C_amp R_max hCamp hRmax hP_all
    dsimp only
    let delSet : Param 3 → Finset (Space 3) := fun P =>
      Θ.filter (fun θ => ¬ Disjoint (Metric.closedBall (chartBeta P P_star A θ (e₁ θ) (e₂ θ)) (K ^ 2)) (Ω (cOf P) θ))
    let delChild : Finset (Param 3 × Space 3) := (S_par ×ˢ Θ).filter (fun p =>
      ∃ q : Fin 3 → ℤ, (∀ j : Fin 3, |qIdx p.1 p.2 j - q j| ≤ 12) ∧ cOf p.1 ≠ c_star p.2 q)
    let delWide : Finset (Param 3 × Space 3) := (S_par ×ˢ Θ).filter (fun p =>
      ∃ P' ∈ Later_Q, ‖ωOf P' - p.2‖ ≤ 20 / A ∧ |piProj (ωOf P') (p.1 - P_star) - sOf P'| ≤ H ^ ((1 : ℝ) / 16))
    -- Every `(P, θ)` with `θ ∈ delSet P` lies in `delChild ∪ delWide`!
    have hdel_sub : ∀ P ∈ S_par, ∀ θ ∈ delSet P, (P, θ) ∈ delChild ∪ delWide := by
      intro P hP θ hθd
      have hθ : θ ∈ Θ := (Finset.mem_filter.1 hθd).1
      have hnd := (Finset.mem_filter.1 hθd).2
      rw [Set.not_disjoint_iff] at hnd
      obtain ⟨x, hx_ball, hx_Ω⟩ := hnd
      rw [Metric.mem_closedBall, dist_eq_norm] at hx_ball
      set β := chartBeta P P_star A θ (e₁ θ) (e₂ θ)
      rcases hx_Ω with hx_ch | hx_wi
      · refine Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hP, hθ⟩, ?_⟩)
        simp only [Ω_child, Set.mem_iUnion, Finset.mem_filter] at hx_ch
        obtain ⟨z, ⟨_, hne⟩, hxz⟩ := hx_ch
        refine ⟨z, fun j => ?_, hne⟩
        have hxβ : |x j - β j| ≤ K ^ 2 := by
          simpa [Real.norm_eq_abs, PiLp.sub_apply] using (PiLp.norm_apply_le (x - β) j).trans hx_ball
        have hxzj := hxz j
        have hβ_lo : ((z j : ℝ) - 2) * K ^ 2 ≤ β j := by linarith [(abs_le.1 hxβ).2, hxzj.1]
        have hβ_hi : β j ≤ ((z j : ℝ) + 3) * K ^ 2 := by linarith [(abs_le.1 hxβ).1, hxzj.2]
        rw [hqIdx_beta P θ j]
        have hfl_lo : (z j : ℤ) - 2 ≤ Int.floor (β j / K ^ 2) :=
          Int.le_floor.2 (by push_cast; exact (le_div_iff₀ (sq_pos_of_pos hK_pos)).2 hβ_lo)
        have hfl_hi : Int.floor (β j / K ^ 2) ≤ (z j : ℤ) + 3 := by
          have hlt : β j / K ^ 2 < ((z j : ℤ) + 4 : ℤ) := by
            push_cast; rw [div_lt_iff₀ (sq_pos_of_pos hK_pos)]; nlinarith [sq_pos_of_pos hK_pos]
          have h1 : Int.floor (β j / K ^ 2) < (z j : ℤ) + 4 := Int.floor_lt.2 hlt
          omega
        dsimp [β] at hfl_lo hfl_hi
        rw [abs_le]; omega
      · refine Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hP, hθ⟩, ?_⟩)
        simp only [Ω_wide, Set.mem_iUnion, Finset.mem_filter, Set.mem_ofPred_eq] at hx_wi
        obtain ⟨P', ⟨hP'L, hω_θ⟩, hLx, _⟩ := hx_wi
        refine ⟨P', hP'L, hω_θ, ?_⟩
        -- Reverse Lipschitz + `|L_lin β - piProj| ≤ 400 H^{10⁻¹⁶}`!
        have hP'_R : H ^ 8 ≤ P'.2 := hPlater P' (Finset.mem_filter.1 hP'L).1
        have hP_cen := mem_paramCube_dist_center_lt hH_pos v idx P (hSpar_cube P hP)
        have hD0_pos : 0 < ‖P_star.1 - P'.1‖ := by
          have hsh := (abs_le.1 (Finset.mem_filter.1 hP'L).2).1
          have h100 : 100 * H ≤ H ^ 8 := by
            have : (100 : ℝ) ≤ H ^ 7 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hH2 7)
            nlinarith [show H * H ^ 7 = H ^ 8 by ring]
          linarith
        have hω_unit : ‖ωOf P'‖ = 1 := by
          dsimp [ωOf]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hD0_pos), inv_mul_cancel₀ hD0_pos.ne']
        have hθ1 : ‖θ‖ = 1 := mem_sphere_zero_iff_norm.1 (hΘ.1 θ hθ)
        have he1 : ‖e₁ θ‖ = 1 := (hFr θ hθ).1
        have he2 : ‖e₂ θ‖ = 1 := (hFr θ hθ).2.1
        have h1θ : inner ℝ (e₁ θ) θ = 0 := (hFr θ hθ).2.2.2.1
        have h2θ : inner ℝ (e₂ θ) θ = 0 := (hFr θ hθ).2.2.2.2.1
        have hfr := (hFr θ hθ).2.2.2.2.2
        have hcoeff1 : |A * inner ℝ (ωOf P') (e₁ θ)| ≤ 20 := by
          have heq : inner ℝ (ωOf P') (e₁ θ) = inner ℝ (ωOf P' - θ) (e₁ θ) := by
            rw [inner_sub_left, real_inner_comm (e₁ θ) θ, h1θ, sub_zero]
          rw [heq, abs_mul, abs_of_pos hA_pos]
          have hcs := abs_real_inner_le_norm (ωOf P' - θ) (e₁ θ)
          rw [he1, mul_one] at hcs
          calc A * |inner ℝ (ωOf P' - θ) (e₁ θ)| ≤ A * (20 / A) :=
                mul_le_mul_of_nonneg_left (hcs.trans hω_θ) hA_pos.le
            _ = 20 := mul_div_cancel₀ 20 hA_pos.ne'
        have hcoeff2 : |A * inner ℝ (ωOf P') (e₂ θ)| ≤ 20 := by
          have heq : inner ℝ (ωOf P') (e₂ θ) = inner ℝ (ωOf P' - θ) (e₂ θ) := by
            rw [inner_sub_left, real_inner_comm (e₂ θ) θ, h2θ, sub_zero]
          rw [heq, abs_mul, abs_of_pos hA_pos]
          have hcs := abs_real_inner_le_norm (ωOf P' - θ) (e₂ θ)
          rw [he2, mul_one] at hcs
          calc A * |inner ℝ (ωOf P' - θ) (e₂ θ)| ≤ A * (20 / A) :=
                mul_le_mul_of_nonneg_left (hcs.trans hω_θ) hA_pos.le
            _ = 20 := mul_div_cancel₀ 20 hA_pos.ne'
        have hLip : |L_lin P' θ β - L_lin P' θ x| ≤ 41 * K ^ 2 := by
          have hsub : L_lin P' θ β - L_lin P' θ x =
              (β 0 - x 0) + (A * inner ℝ (ωOf P') (e₁ θ)) * (β 1 - x 1) +
                (A * inner ℝ (ωOf P') (e₂ θ)) * (β 2 - x 2) := by dsimp [L_lin]; ring
          rw [hsub]
          have hc : ∀ j : Fin 3, |β j - x j| ≤ K ^ 2 := fun j => by
            rw [abs_sub_comm]
            simpa [Real.norm_eq_abs, PiLp.sub_apply] using (PiLp.norm_apply_le (x - β) j).trans hx_ball
          have htri : |(β 0 - x 0) + (A * inner ℝ (ωOf P') (e₁ θ)) * (β 1 - x 1) +
                (A * inner ℝ (ωOf P') (e₂ θ)) * (β 2 - x 2)| ≤
              |β 0 - x 0| + |A * inner ℝ (ωOf P') (e₁ θ)| * |β 1 - x 1| +
                |A * inner ℝ (ωOf P') (e₂ θ)| * |β 2 - x 2| := by
            calc _ ≤ |(β 0 - x 0) + (A * inner ℝ (ωOf P') (e₁ θ)) * (β 1 - x 1)| +
                  |(A * inner ℝ (ωOf P') (e₂ θ)) * (β 2 - x 2)| := abs_add_le _ _
              _ ≤ |β 0 - x 0| + |(A * inner ℝ (ωOf P') (e₁ θ)) * (β 1 - x 1)| +
                  |(A * inner ℝ (ωOf P') (e₂ θ)) * (β 2 - x 2)| := add_le_add (abs_add_le _ _) le_rfl
              _ = _ := by simp only [abs_mul]
          have h1 := mul_le_mul hcoeff1 (hc 1) (abs_nonneg _) (by norm_num)
          have h2 := mul_le_mul hcoeff2 (hc 2) (abs_nonneg _) (by norm_num)
          linarith [hc 0]
        have hL_pi : |piProj (ωOf P') (P - P_star) - L_lin P' θ β| ≤ 400 * H ^ ((1 : ℝ) / 10 ^ 16) := by
          rw [abs_sub_comm]
          have hdeq : L_lin P' θ β - piProj (ωOf P') (P - P_star) =
              (1 - inner ℝ (ωOf P') θ) * inner ℝ (P.1 - P_star.1) θ := by
            have hω_exp := hfr (ωOf P')
            have hin : inner ℝ (P.1 - P_star.1) (ωOf P') =
                inner ℝ (ωOf P') (e₁ θ) * inner ℝ (P.1 - P_star.1) (e₁ θ) +
                inner ℝ (ωOf P') (e₂ θ) * inner ℝ (P.1 - P_star.1) (e₂ θ) +
                inner ℝ (ωOf P') θ * inner ℝ (P.1 - P_star.1) θ := by
              nth_rw 1 [hω_exp]; simp only [inner_add_right, real_inner_smul_right]
            have hβ0 : β 0 = (P.2 - P_star.2) + inner ℝ (P.1 - P_star.1) θ := rfl
            have hβ1 : β 1 = inner ℝ (P.1 - P_star.1) (e₁ θ) / A := rfl
            have hβ2 : β 2 = inner ℝ (P.1 - P_star.1) (e₂ θ) / A := rfl
            dsimp [L_lin]; unfold piProj; simp only [Prod.fst_sub, Prod.snd_sub]; rw [hβ0, hβ1, hβ2, hin]
            have h1 : A * inner ℝ (ωOf P') (e₁ θ) * (inner ℝ (P.1 - P_star.1) (e₁ θ) / A) =
                inner ℝ (ωOf P') (e₁ θ) * inner ℝ (P.1 - P_star.1) (e₁ θ) := by
              field_simp [hA_pos.ne']
            have h2 : A * inner ℝ (ωOf P') (e₂ θ) * (inner ℝ (P.1 - P_star.1) (e₂ θ) / A) =
                inner ℝ (ωOf P') (e₂ θ) * inner ℝ (P.1 - P_star.1) (e₂ θ) := by
              field_simp [hA_pos.ne']
            rw [h1, h2]; ring
          rw [hdeq, abs_mul]
          have h1m : |1 - inner ℝ (ωOf P') θ| ≤ 200 / A ^ 2 := by
            have hsq : ‖ωOf P' - θ‖ ^ 2 = 2 * (1 - inner ℝ (ωOf P') θ) := by
              rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
                real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hω_unit, hθ1,
                real_inner_comm θ (ωOf P')]
              ring
            have hnn : 0 ≤ 1 - inner ℝ (ωOf P') θ := by nlinarith [sq_nonneg ‖ωOf P' - θ‖]
            rw [abs_of_nonneg hnn]
            have hle := pow_le_pow_left₀ (norm_nonneg _) hω_θ 2
            rw [hsq, div_pow] at hle; norm_num at hle
            have h400 : (400 : ℝ) / A ^ 2 = 2 * (200 / A ^ 2) := by ring
            linarith
          have hcs : |inner ℝ (P.1 - P_star.1) θ| ≤ H := by
            have := abs_real_inner_le_norm (P.1 - P_star.1) θ
            rw [hθ1, mul_one] at this; exact this.trans hP_cen.2.1
          have hHA2 : H / A ^ 2 ≤ H ^ ((1 : ℝ) / 10 ^ 16) := by
            have hA2_ge : H ^ (1 - (1 : ℝ) / 10 ^ 16) ≤ A ^ 2 := by
              have h1 := pow_le_pow_left₀ (Real.rpow_nonneg hH_pos.le _) hA_lo 2
              rwa [← Real.rpow_natCast _ 2, ← Real.rpow_mul hH_pos.le,
                show (1 - (1 : ℝ) / 10 ^ 16) / 2 * (2 : ℕ) = 1 - (1 : ℝ) / 10 ^ 16 by ring] at h1
            rw [div_le_iff₀ (sq_pos_of_pos hA_pos)]
            calc H = H ^ ((1 : ℝ) / 10 ^ 16) * H ^ (1 - (1 : ℝ) / 10 ^ 16) := by
                  rw [← Real.rpow_add hH_pos, add_sub_cancel, Real.rpow_one]
              _ ≤ H ^ ((1 : ℝ) / 10 ^ 16) * A ^ 2 :=
                  mul_le_mul_of_nonneg_left hA2_ge (Real.rpow_nonneg hH_pos.le _)
          calc |1 - inner ℝ (ωOf P') θ| * |inner ℝ (P.1 - P_star.1) θ|
              ≤ (200 / A ^ 2) * H := mul_le_mul h1m hcs (abs_nonneg _) (by positivity)
            _ = 200 * (H / A ^ 2) := by ring
            _ ≤ 400 * H ^ ((1 : ℝ) / 10 ^ 16) := by linarith [hHA2, Real.rpow_pos_of_pos hH_pos ((1 : ℝ) / 10 ^ 16)]
        have htri : |piProj (ωOf P') (P - P_star) - sOf P'| ≤
            |piProj (ωOf P') (P - P_star) - L_lin P' θ β| + |L_lin P' θ β - L_lin P' θ x| + |L_lin P' θ x - sOf P'| := by
          have h1 : piProj (ωOf P') (P - P_star) - sOf P' =
              (piProj (ωOf P') (P - P_star) - L_lin P' θ β) + (L_lin P' θ β - L_lin P' θ x) + (L_lin P' θ x - sOf P') := by ring
          rw [h1]; exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
        have hK2_16 : 41 * K ^ 2 + 400 * H ^ ((1 : ℝ) / 10 ^ 16) ≤ (1 / 2) * H ^ ((1 : ℝ) / 16) := by
          have h1 : K ^ 2 ≤ H ^ ((1 : ℝ) / 10 ^ 6) := by
            change K2 ≤ H ^ ((1 : ℝ) / 10 ^ 6)
            rw [hK2_eq]; exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
          have h2 : H ^ ((1 : ℝ) / 10 ^ 16) ≤ H ^ ((1 : ℝ) / 10 ^ 6) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
          have h3 : (1000 : ℝ) * H ^ ((1 : ℝ) / 10 ^ 6) ≤ H ^ ((1 : ℝ) / 16) := by
            have hpow : (1000 : ℝ) ≤ H ^ ((1 : ℝ) / 16 - (1 : ℝ) / 10 ^ 6) := by
              have ha : (1000 : ℝ) ≤ (2 : ℝ) ^ (10 : ℕ) := by norm_num
              have hb : (2 : ℝ) ^ (10 : ℕ) ≤ ((2 : ℝ) ^ J_step) ^ ((1 : ℝ) / 16 - (1 : ℝ) / 10 ^ 6) := by
                rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
                exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by unfold J_step; norm_num)
              exact ha.trans (hb.trans (Real.rpow_le_rpow (by positivity) hH_big (by norm_num)))
            calc 1000 * H ^ ((1 : ℝ) / 10 ^ 6) ≤ H ^ ((1 : ℝ) / 16 - (1 : ℝ) / 10 ^ 6) * H ^ ((1 : ℝ) / 10 ^ 6) :=
                  mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg hH_pos.le _)
              _ = H ^ ((1 : ℝ) / 16) := by rw [← Real.rpow_add hH_pos, sub_add_cancel]
          linarith [h1, h2, h3, Real.rpow_pos_of_pos hH_pos ((1 : ℝ) / 10 ^ 6)]
        linarith [htri, hL_pi, hLip, hLx, hK2_16]
    -- Bound `∑ P ∈ S_par, (delSet P).card ≤ delChild.card + delWide.card`
    have hsum_del_card : (∑ P ∈ S_par, ((delSet P).card : ℝ)) ≤ (delChild.card : ℝ) + (delWide.card : ℝ) := by
      have hnat : ∑ P ∈ S_par, (delSet P).card ≤ (delChild ∪ delWide).card := by
        have hbi_eq : ∑ P ∈ S_par, (delSet P).card = (S_par.biUnion fun P => (delSet P).image fun θ => (P, θ)).card := by
          rw [Finset.card_biUnion]
          · refine Finset.sum_congr rfl fun P _ => (Finset.card_image_of_injective _ fun _ _ h => congr_arg Prod.snd h).symm
          · intro P₁ _ P₂ _ hne
            refine Finset.disjoint_left.2 fun p h1 h2 => hne ?_
            obtain ⟨_, _, rfl⟩ := Finset.mem_image.1 h1
            obtain ⟨_, _, hEq⟩ := Finset.mem_image.1 h2
            exact (congr_arg Prod.fst hEq).symm
        rw [hbi_eq]
        refine Finset.card_le_card fun p hp => ?_
        obtain ⟨P, hP, hp'⟩ := Finset.mem_biUnion.1 hp
        obtain ⟨θ, hθd, rfl⟩ := Finset.mem_image.1 hp'
        exact hdel_sub P hP θ hθd
      have hnat2 := hnat.trans (Finset.card_union_le delChild delWide)
      exact_mod_cast hnat2
    -- Bound `delChild.card` via `hChildDel`
    have hdelChild_le : (delChild.card : ℝ) ≤ C_del * (S_par.card : ℝ) * H ^ ((9 : ℝ) / 10) := by
      have h1 := hDel (ι := (Fin 3 → ℤ) × ℤ) H (S_par.card : ℝ) A ((1 : ℝ) / 100000) ((1 : ℝ) / 10 ^ 9) ((1 : ℝ) / 10 ^ 7)
        ((1 : ℝ) / 10 ^ 16) P_star S_par Θ cOf e₁ e₂
        hH2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) hA_lo hA_hi (Nat.cast_nonneg _) hSpar_card hPdist le_rfl
        hSpar_frost hchild_sep hΘ.1 hΘ.2.1 (fun θ hθ => ⟨(hFr θ hθ).1, (hFr θ hθ).2.1, (hFr θ hθ).2.2.2.2.2⟩)
        c_star (fun θ _ q c => by simpa only [← hK2_eq] using hc_star_max θ q c)
      simpa only [← hK2_eq] using h1
    -- Bound `delWide.card` via `hWideDel` (or `0` if `P_later` is empty!)
    have hdelWide_le : (delWide.card : ℝ) ≤
        if P_later.Nonempty then C_wide * A ^ 2 * H ^ (-(1 : ℝ) / 25) * ((S_par.card : ℝ) + (Later_Q.card : ℝ)) else 0 := by
      by_cases hPl : P_later.Nonempty
      · rw [if_pos hPl]
        let shift : Param 3 → Param 3 := fun P => P - P_star
        have hshift_inj : Function.Injective shift := fun _ _ h => sub_left_injective h
        let X_sh : Finset (Param 3) := S_par.image shift
        let L_list := Later_Q.toList
        let B : ℕ := L_list.length
        have hB_eq : B = Later_Q.card := Finset.length_toList Later_Q
        let ω_list : Fin B → Space 3 := fun j => ωOf L_list[j.1]
        let s_list : Fin B → ℝ := fun j => sOf L_list[j.1]
        have hX_ball : ∀ Q ∈ X_sh, Q ∈ paramBall 0 (4 * H) := fun Q hQ => by
          obtain ⟨P, hP, rfl⟩ := Finset.mem_image.1 hQ
          simpa [paramBall, shift] using hPdist P hP
        have hX_frost : FrostmanBallBound (4 * H ^ ((1 : ℝ) / 100)) (20 * H) X_sh := by
          intro x r hr1 hr20
          have hfilt : X_sh.filter (fun Q => euclidParamNorm (Q - x) < r) =
              (S_par.filter (fun P => euclidParamNorm (P - (x + P_star)) < r)).image shift := by
            ext Q; simp only [Finset.mem_filter, Finset.mem_image, X_sh, shift]
            constructor
            · rintro ⟨⟨P, hP, rfl⟩, hd⟩; refine ⟨P, ⟨hP, ?_⟩, rfl⟩
              have : P - (x + P_star) = (P - P_star) - x := by abel
              rwa [this]
            · rintro ⟨P, ⟨hP, hd⟩, rfl⟩; refine ⟨⟨P, hP, rfl⟩, ?_⟩
              have : (P - P_star) - x = P - (x + P_star) := by abel
              rwa [this]
          rw [hfilt, Finset.card_image_of_injective _ hshift_inj]
          exact hFrost_wide hPl (x + P_star) r hr1 hr20
        have hω_sph : ∀ j : Fin B, ω_list j ∈ unitSphere 3 := fun j => by
          have hP'L : L_list[j.1] ∈ Later_Q := Finset.mem_toList.1 (List.getElem_mem j.2)
          have hP'_R : H ^ 8 ≤ L_list[j.1].2 := hPlater _ (Finset.mem_filter.1 hP'L).1
          have hD0_pos : 0 < ‖P_star.1 - L_list[j.1].1‖ := by
            have hsh := (abs_le.1 (Finset.mem_filter.1 hP'L).2).1
            have h100 : 100 * H ≤ H ^ 8 := by
              have : (100 : ℝ) ≤ H ^ 7 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hH2 7)
              nlinarith [show H * H ^ 7 = H ^ 8 by ring]
            linarith
          rw [unitSphere, Metric.mem_sphere, dist_zero_right]
          dsimp [ω_list, ωOf]
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hD0_pos), inv_mul_cancel₀ hD0_pos.ne']
        have hA49 : H ^ ((49 : ℝ) / 100) ≤ A :=
          (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)).trans hA_lo
        have hW := hWide H A X_sh Θ B ω_list s_list hH2 hA49 hA_hi hX_ball hX_frost hΘ.1 hΘ.2.1 hω_sph
        have hcard_eq : delWide.card ≤ ((X_sh ×ˢ Θ).filter (fun p =>
            ∃ j : Fin B, ‖ω_list j - p.2‖ ≤ 20 / A ∧
              |piProj (ω_list j) p.1 - s_list j| ≤ H ^ ((1 : ℝ) / 16))).card := by
          have hinj : Set.InjOn (fun p : Param 3 × Space 3 => (shift p.1, p.2)) delWide :=
            fun p₁ _ p₂ _ h => Prod.ext (hshift_inj (by simpa using congr_arg Prod.fst h)) (by simpa using congr_arg Prod.snd h)
          rw [← Finset.card_image_of_injOn hinj]
          refine Finset.card_le_card fun q hq => ?_
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hq
          obtain ⟨hpST, P', hP'L, hωθ, hpi⟩ := Finset.mem_filter.1 hp
          obtain ⟨hPS, hθT⟩ := Finset.mem_product.1 hpST
          obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 (Finset.mem_toList.2 hP'L)
          exact Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨Finset.mem_image_of_mem shift hPS, hθT⟩,
            ⟨⟨j, hj⟩, hωθ, hpi⟩⟩
        have hcard_r : (delWide.card : ℝ) ≤ (((X_sh ×ˢ Θ).filter (fun p =>
            ∃ j : Fin B, ‖ω_list j - p.2‖ ≤ 20 / A ∧
              |piProj (ω_list j) p.1 - s_list j| ≤ H ^ ((1 : ℝ) / 16))).card : ℝ) := by
          exact_mod_cast hcard_eq
        refine hcard_r.trans (hW.trans (le_of_eq ?_))
        rw [Finset.card_image_of_injective S_par hshift_inj, hB_eq]
      · rw [if_neg hPl]
        have hemp : Later_Q = ∅ := by
          rw [Finset.not_nonempty_iff_eq_empty] at hPl; simp [Later_Q, hPl]
        have hdw0 : delWide = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro p hp; obtain ⟨_, P', hP'L, _⟩ := Finset.mem_filter.1 hp
          rw [hemp] at hP'L; exact Finset.notMem_empty P' hP'L
        simp [hdw0]
    -- Sum `h6_raw P hP` over `P ∈ S_par`!
    have h6_sum : ∑ P ∈ S_par,
        eLpNorm (fun x =>
          Assembly3DProp63L1.polarInvFourier (Assembly3DProp63L1.polarDensity P (h P)) x -
          Assembly3DProp63L1.polarInvFourier (Assembly3DProp63L1.polarDensity P (h_next P)) x) 1 volume ≤
        ∑ P ∈ S_par, ENNReal.ofReal (C_L1_0 * P.2 ^ 2 *
          ((C_err0 * (1 + H / A ^ 2) ^ 82 * K⁻¹ * (4 : ℝ) ^ (1 - (82 + 4 : ℝ) / (2 * 1000000000 : ℝ)) *
            (A * (1 + H / A ^ 2) ^ (2 * J_step) * Real.sqrt (S_norm_sq (2 * J_step) A (h P))) ^
              ((82 + 4 : ℝ) / (2 * 1000000000 : ℝ))) +
           (((delSet P).card : ℝ) / A ^ 2 + K ^ (-(M_step : ℤ))) * C_amp)) := by
      refine Finset.sum_le_sum fun P hP => ?_
      rw [hpol_eq_next P hP]
      exact h6_raw P hP C_amp (hP_all P hP).1 (hP_all P hP).2.2.1 hCamp (hP_all P hP).2.2.2
    refine h6_sum.trans ?_
    rw [← ENNReal.ofReal_sum_of_nonneg fun P _ => by positivity]
    refine ENNReal.ofReal_le_ofReal ?_
    have hC_err_mono : ∀ P ∈ S_par,
        C_err0 * (1 + H / A ^ 2) ^ 82 * K⁻¹ * (4 : ℝ) ^ (1 - (82 + 4 : ℝ) / (2 * 1000000000 : ℝ)) *
          (A * (1 + H / A ^ 2) ^ (2 * J_step) * Real.sqrt (S_norm_sq (2 * J_step) A (h P))) ^
            ((82 + 4 : ℝ) / (2 * 1000000000 : ℝ)) ≤
        C_rad82 * C_err0 * (1 + H / A ^ 2) ^ 82 * K⁻¹ * (4 : ℝ) ^ (1 - (82 + 4 : ℝ) / (2 * 1000000000 : ℝ)) *
          (A * (1 + H / A ^ 2) ^ (2 * J_step) * Real.sqrt (S_norm_sq (2 * J_step) A (h P))) ^
            ((82 + 4 : ℝ) / (2 * 1000000000 : ℝ)) := fun P _ => by
      have hnn : 0 ≤ C_err0 * (1 + H / A ^ 2) ^ 82 * K⁻¹ * (4 : ℝ) ^ (1 - (82 + 4 : ℝ) / (2 * 1000000000 : ℝ)) *
          (A * (1 + H / A ^ 2) ^ (2 * J_step) * Real.sqrt (S_norm_sq (2 * J_step) A (h P))) ^
            ((82 + 4 : ℝ) / (2 * 1000000000 : ℝ)) := by positivity
      calc _ = 1 * (C_err0 * (1 + H / A ^ 2) ^ 82 * K⁻¹ * (4 : ℝ) ^ (1 - (82 + 4 : ℝ) / (2 * 1000000000 : ℝ)) *
            (A * (1 + H / A ^ 2) ^ (2 * J_step) * Real.sqrt (S_norm_sq (2 * J_step) A (h P))) ^
              ((82 + 4 : ℝ) / (2 * 1000000000 : ℝ))) := (one_mul _).symm
        _ ≤ C_rad82 * _ := mul_le_mul_of_nonneg_right hCrad82_ge1 hnn
        _ = _ := by ring
    have hdel_term : ∑ P ∈ S_par, C_L1_0 * P.2 ^ 2 * (((delSet P).card : ℝ) / A ^ 2 * C_amp) ≤
        C_L1_0 * C_amp * R_max ^ 2 *
          (C_del * (S_par.card : ℝ) * H ^ ((9 : ℝ) / 10) / A ^ 2 +
           if P_later.Nonempty then C_wide * H ^ (-(1 : ℝ) / 25) * ((S_par.card : ℝ) + (Later_Q.card : ℝ)) else 0) := by
      have h1 : ∑ P ∈ S_par, C_L1_0 * P.2 ^ 2 * (((delSet P).card : ℝ) / A ^ 2 * C_amp) ≤
          (C_L1_0 * C_amp * R_max ^ 2 / A ^ 2) * ∑ P ∈ S_par, ((delSet P).card : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun P hP => ?_
        have hP2_le : P.2 ^ 2 ≤ R_max ^ 2 :=
          pow_le_pow_left₀ (by linarith [(hP_all P hP).1]) (hP_all P hP).2.1 2
        calc C_L1_0 * P.2 ^ 2 * (((delSet P).card : ℝ) / A ^ 2 * C_amp)
            = (C_L1_0 * C_amp * ((delSet P).card : ℝ) / A ^ 2) * P.2 ^ 2 := by ring
          _ ≤ (C_L1_0 * C_amp * ((delSet P).card : ℝ) / A ^ 2) * R_max ^ 2 :=
              mul_le_mul_of_nonneg_left hP2_le (by positivity)
          _ = C_L1_0 * C_amp * R_max ^ 2 / A ^ 2 * ((delSet P).card : ℝ) := by ring
      refine h1.trans ?_
      have hsum_bd : (∑ P ∈ S_par, ((delSet P).card : ℝ)) / A ^ 2 ≤
          C_del * (S_par.card : ℝ) * H ^ ((9 : ℝ) / 10) / A ^ 2 +
          if P_later.Nonempty then C_wide * H ^ (-(1 : ℝ) / 25) * ((S_par.card : ℝ) + (Later_Q.card : ℝ)) else 0 := by
        have hdiv := div_le_div_of_nonneg_right (hsum_del_card.trans (add_le_add hdelChild_le hdelWide_le)) (sq_nonneg A)
        rw [add_div] at hdiv
        refine hdiv.trans (add_le_add le_rfl ?_)
        split_ifs
        · rw [show C_wide * A ^ 2 * H ^ (-(1 : ℝ) / 25) * ((S_par.card : ℝ) + (Later_Q.card : ℝ)) / A ^ 2 =
            C_wide * H ^ (-(1 : ℝ) / 25) * ((S_par.card : ℝ) + (Later_Q.card : ℝ)) by field_simp [hA_pos.ne']]
        · simp
      calc C_L1_0 * C_amp * R_max ^ 2 / A ^ 2 * ∑ P ∈ S_par, ((delSet P).card : ℝ)
          = C_L1_0 * C_amp * R_max ^ 2 * ((∑ P ∈ S_par, ((delSet P).card : ℝ)) / A ^ 2) := by ring
        _ ≤ C_L1_0 * C_amp * R_max ^ 2 * _ := mul_le_mul_of_nonneg_left hsum_bd (by positivity)
    have hsplit : ∑ P ∈ S_par, C_L1_0 * P.2 ^ 2 *
        ((C_err0 * (1 + H / A ^ 2) ^ 82 * K⁻¹ * (4 : ℝ) ^ (1 - (82 + 4 : ℝ) / (2 * 1000000000 : ℝ)) *
          (A * (1 + H / A ^ 2) ^ (2 * J_step) * Real.sqrt (S_norm_sq (2 * J_step) A (h P))) ^
            ((82 + 4 : ℝ) / (2 * 1000000000 : ℝ))) +
         (((delSet P).card : ℝ) / A ^ 2 + K ^ (-(M_step : ℤ))) * C_amp) =
        (∑ P ∈ S_par, C_L1_0 * P.2 ^ 2 *
          ((C_err0 * (1 + H / A ^ 2) ^ 82 * K⁻¹ * (4 : ℝ) ^ (1 - (82 + 4 : ℝ) / (2 * 1000000000 : ℝ)) *
            (A * (1 + H / A ^ 2) ^ (2 * J_step) * Real.sqrt (S_norm_sq (2 * J_step) A (h P))) ^
              ((82 + 4 : ℝ) / (2 * 1000000000 : ℝ))) + K ^ (-(M_step : ℤ)) * C_amp)) +
        ∑ P ∈ S_par, C_L1_0 * P.2 ^ 2 * (((delSet P).card : ℝ) / A ^ 2 * C_amp) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun P _ => by ring
    rw [hsplit]
    refine add_le_add ?_ hdel_term
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun P hP => ?_
    calc C_L1_0 * P.2 ^ 2 * (_ + K ^ (-(M_step : ℤ)) * C_amp)
        ≤ C_L1_0 * P.2 ^ 2 * (_ + K ^ (-(M_step : ℤ)) * C_amp) :=
          mul_le_mul_of_nonneg_left (add_le_add (hC_err_mono P hP) le_rfl) (by positivity)
      _ = C_L1_0 * (P.2 ^ 2 * (_ + K ^ (-(M_step : ℤ)) * C_amp)) := by ring
  · -- (7) `L²` orthogonality across children (using `Ω_child c θ ⊆ Ω c θ`)
    have hΩ_win : ∀ θ ∈ Θ, ∀ z : Fin 3 → ℤ, ∃ c_win : (Fin 3 → ℤ) × ℤ,
        ∀ P ∈ S_par, cOf P ≠ c_win →
          (∀ i : Fin 3, ((z i : ℝ) - 1) * K ^ 2 ≤ chartBeta P P_star A θ (e₁ θ) (e₂ θ) i ∧
                        chartBeta P P_star A θ (e₁ θ) (e₂ θ) i ≤ ((z i : ℝ) + 2) * K ^ 2) →
          boxZ z ⊆ Ω (cOf P) θ := by
      intro θ _ z
      refine ⟨c_star θ z, fun P hP hne hβ => Set.Subset.trans ?_ Set.subset_union_left⟩
      have hz_act : z ∈ activeZ θ := by
        simp only [activeZ, Finset.mem_image, Finset.mem_product, offs4, Fintype.mem_piFinset, Finset.mem_Icc]
        refine ⟨(P, fun j => z j - qIdx P θ j), ⟨hP, fun j => ?_⟩, ?_⟩
        · dsimp only
          rw [hqIdx_beta P θ j]
          have hlo := (hβ j).1
          have hhi := (hβ j).2
          have hfl_lo : (z j : ℤ) - 1 ≤ Int.floor (chartBeta P P_star A θ (e₁ θ) (e₂ θ) j / K ^ 2) :=
            Int.le_floor.2 (by push_cast; exact (le_div_iff₀ (sq_pos_of_pos hK_pos)).2 hlo)
          have hfl_hi : Int.floor (chartBeta P P_star A θ (e₁ θ) (e₂ θ) j / K ^ 2) ≤ (z j : ℤ) + 2 := by
            have hlt : chartBeta P P_star A θ (e₁ θ) (e₂ θ) j / K ^ 2 < ((z j : ℤ) + 3 : ℤ) := by
              push_cast; rw [div_lt_iff₀ (sq_pos_of_pos hK_pos)]; nlinarith [sq_pos_of_pos hK_pos]
            have h1 : Int.floor (chartBeta P P_star A θ (e₁ θ) (e₂ θ) j / K ^ 2) < (z j : ℤ) + 3 :=
              Int.floor_lt.2 hlt
            omega
          omega
        · ext j; simp
      exact Set.subset_biUnion_of_mem (u := boxZ) (Finset.mem_filter.2 ⟨hz_act, hne⟩)
    have h7 := h7_raw hΩ_win
    have hpol_sum_eq : (fun p => ‖∑ P ∈ S_par, Assembly3DProp63L1.polarDensity P (h_next P) p‖ ^ 2) =
        fun p => ‖∑ P ∈ S_par, Assembly3DProp63L1.polarDensity P (h_raw P) p‖ ^ 2 := by
      ext p; congr 1; congr 1; exact Finset.sum_congr rfl fun P hP => congr_fun (hpol_eq_next P hP) p
    rw [hpol_sum_eq]
    simpa [show (4 : ℝ) ^ 2 = 16 by norm_num] using h7

end

end ZeroLossLocalSmoothing.Proofs.Assembly3DProp63Assemble
