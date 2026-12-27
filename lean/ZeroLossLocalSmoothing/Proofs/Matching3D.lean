-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ZeroLossLocalSmoothing.Defs
public import ZeroLossLocalSmoothing.Proofs.FourLightConeMatrix
public import ZeroLossLocalSmoothing.Proofs.ArchimedesZoneFull

/-!
# Theorem 1.7(i) / Proposition 5.3: Four-Light-Cone Matching Theorem in `ℝ^{3+1}`

Unconditional proof (zero external inputs) of `thm_1_7_i_four_light_cone_matching` from
Lemma 5.1 (`lem_5_1_four_light_cone`) and Lemma 5.2 (`lem_5_2_archimedes_zone`,
`lem_5_2_spherical_cap_count`).
-/

@[expose] public section

open Finset Classical
open scoped RealInnerProductSpace

namespace ZeroLossLocalSmoothing.Proofs

noncomputable section

/-! ### Private Algebraic & Geometric Helpers for `Space 3` and `Finset` -/

/-- Explicit 3D cross product on `Space 3 = EuclideanSpace ℝ (Fin 3)`. -/
private def cross3 (a b : Space 3) : Space 3 :=
  (WithLp.equiv 2 (Fin 3 → ℝ)).symm
    ![a 1 * b 2 - a 2 * b 1,
      a 2 * b 0 - a 0 * b 2,
      a 0 * b 1 - a 1 * b 0]

private lemma cross3_apply_zero (a b : Space 3) :
    cross3 a b 0 = a 1 * b 2 - a 2 * b 1 := rfl

private lemma cross3_apply_one (a b : Space 3) :
    cross3 a b 1 = a 2 * b 0 - a 0 * b 2 := rfl

private lemma cross3_apply_two (a b : Space 3) :
    cross3 a b 2 = a 0 * b 1 - a 1 * b 0 := rfl

private lemma space3_inner_eq (a b : Space 3) :
    inner ℝ a b = a 0 * b 0 + a 1 * b 1 + a 2 * b 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp [mul_comm]

private lemma space3_norm_sq_eq (a : Space 3) :
    ‖a‖ ^ 2 = a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, space3_inner_eq]
  ring

private lemma inner_cross3_left (a b : Space 3) :
    inner ℝ (cross3 a b) a = 0 := by
  rw [space3_inner_eq, cross3_apply_zero, cross3_apply_one, cross3_apply_two]
  ring

private lemma inner_cross3_right (a b : Space 3) :
    inner ℝ (cross3 a b) b = 0 := by
  rw [space3_inner_eq, cross3_apply_zero, cross3_apply_one, cross3_apply_two]
  ring

/-- Binet-Cauchy / Lagrange identity for `cross3`. -/
private lemma binet_cauchy_cross3 (a b c d : Space 3) :
    inner ℝ (cross3 a b) (cross3 c d) =
      inner ℝ a c * inner ℝ b d - inner ℝ a d * inner ℝ b c := by
  simp only [space3_inner_eq, cross3_apply_zero, cross3_apply_one, cross3_apply_two]
  ring

private lemma norm_sq_cross3 (a b : Space 3) :
    ‖cross3 a b‖ ^ 2 = ‖a‖ ^ 2 * ‖b‖ ^ 2 - (inner ℝ a b) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq (cross3 a b), binet_cauchy_cross3]
  simp only [real_inner_self_eq_norm_sq, real_inner_comm b a]
  ring

/-- Lower bound on `‖a × b‖` when `n` is a unit vector orthogonal to `a`. -/
private lemma norm_cross3_ge_of_orth (a b n : Space 3)
    (hn : ‖n‖ = 1) (han : inner ℝ a n = 0) :
    ‖a‖ * |inner ℝ b n| ≤ ‖cross3 a b‖ := by
  by_cases ha : ‖a‖ = 0
  · simp [ha]
  · have ha_pos : 0 < ‖a‖ := lt_of_le_of_ne (norm_nonneg a) (Ne.symm ha)
    have hnorm_an : ‖cross3 a n‖ = ‖a‖ := by
      have hsq : ‖cross3 a n‖ ^ 2 = ‖a‖ ^ 2 := by
        rw [norm_sq_cross3, hn, han]
        ring
      have h1 := congr_arg Real.sqrt hsq
      rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at h1
    have hcs : |inner ℝ (cross3 a b) (cross3 a n)| ≤ ‖cross3 a b‖ * ‖cross3 a n‖ :=
      abs_real_inner_le_norm _ _
    have hbc : inner ℝ (cross3 a b) (cross3 a n) = ‖a‖ ^ 2 * inner ℝ b n := by
      rw [binet_cauchy_cross3, real_inner_self_eq_norm_sq, han]
      ring
    rw [hbc, abs_mul, abs_of_nonneg (sq_nonneg ‖a‖), hnorm_an] at hcs
    have hcs' : ‖a‖ * (‖a‖ * |inner ℝ b n|) ≤ ‖a‖ * ‖cross3 a b‖ := by
      linarith
    exact le_of_mul_le_mul_left hcs' ha_pos

/-- For any `u : Space 3`, there exists a unit vector `n ∈ unitSphere 3` orthogonal to `u`. -/
private lemma exists_unit_orth (u : Space 3) :
    ∃ n : Space 3, ‖n‖ = 1 ∧ inner ℝ u n = 0 := by
  let e0 : Space 3 := EuclideanSpace.single 0 1
  let e1 : Space 3 := EuclideanSpace.single 1 1
  by_cases hc0 : cross3 u e0 ≠ 0
  · refine ⟨‖cross3 u e0‖⁻¹ • cross3 u e0, ?_, ?_⟩
    · rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hc0)]
    · rw [inner_smul_right, real_inner_comm, inner_cross3_left, mul_zero]
  · push_neg at hc0
    by_cases hc1 : cross3 u e1 ≠ 0
    · refine ⟨‖cross3 u e1‖⁻¹ • cross3 u e1, ?_, ?_⟩
      · rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hc1)]
      · rw [inner_smul_right, real_inner_comm, inner_cross3_left, mul_zero]
    · push_neg at hc1
      have hu0 : u 0 = 0 := by
        have h := congr_arg (fun x : Space 3 => x 2) hc1
        simp [cross3_apply_two, e1] at h
        exact h
      have hu1 : u 1 = 0 := by
        have h := congr_arg (fun x : Space 3 => x 2) hc0
        simp [cross3_apply_two, e0] at h
        linarith
      have hu2 : u 2 = 0 := by
        have h := congr_arg (fun x : Space 3 => x 1) hc0
        simp [cross3_apply_one, e0] at h
        exact h
      refine ⟨e0, ?_, ?_⟩
      · simp [e0]
      · rw [space3_inner_eq, hu0, hu1, hu2]
        ring

/-- Given any `u₁, u₂ : Space 3`, there exists a unit vector orthogonal to both `u₁` and `u₂`. -/
private lemma exists_unit_orth_two (u₁ u₂ : Space 3) :
    ∃ n : Space 3, ‖n‖ = 1 ∧ inner ℝ u₁ n = 0 ∧ inner ℝ u₂ n = 0 := by
  by_cases hc : cross3 u₁ u₂ ≠ 0
  · refine ⟨‖cross3 u₁ u₂‖⁻¹ • cross3 u₁ u₂, ?_, ?_, ?_⟩
    · rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hc)]
    · rw [inner_smul_right, real_inner_comm, inner_cross3_left, mul_zero]
    · rw [inner_smul_right, real_inner_comm, inner_cross3_right, mul_zero]
  · push_neg at hc
    by_cases hu1 : u₁ = 0
    · obtain ⟨n, hn, h2⟩ := exists_unit_orth u₂
      exact ⟨n, hn, by simp [hu1], h2⟩
    · obtain ⟨n, hn, h1⟩ := exists_unit_orth u₁
      refine ⟨n, hn, h1, ?_⟩
      have hjac : cross3 (cross3 u₁ u₂) n =
          (inner ℝ u₁ n) • u₂ - (inner ℝ u₂ n) • u₁ := by
        ext i
        fin_cases i <;>
          simp [cross3_apply_zero, cross3_apply_one, cross3_apply_two, space3_inner_eq] <;>
          ring
      rw [hc, h1, zero_smul, zero_sub] at hjac
      have hzero : cross3 (0 : Space 3) n = 0 := by
        ext i
        fin_cases i <;> simp [cross3_apply_zero, cross3_apply_one, cross3_apply_two]
      rw [hzero] at hjac
      have hsmul : (inner ℝ u₂ n) • u₁ = 0 := neg_eq_zero.mp hjac.symm
      rcases smul_eq_zero.mp hsmul with h2 | h1'
      · exact h2
      · exact absurd h1' hu1

/-- Exact 4×4 determinant identity: for rows `(u_i, 1)`,
`|det M_dir| = |⟨(u₂ - u₁) × (u₃ - u₁), u₄ - u₁⟩|`. -/
private lemma abs_det_four_dir_eq (u : Fin 4 → Space 3) :
    let M : Matrix (Fin 4) (Fin 4) ℝ := fun i => paramToFin4 (u i, 1)
    |M.det| = |inner ℝ (cross3 (u 1 - u 0) (u 2 - u 0)) (u 3 - u 0)| := by
  intro M
  have hdet : M.det = -inner ℝ (cross3 (u 1 - u 0) (u 2 - u 0)) (u 3 - u 0) := by
    rw [Matrix.det_succ_row_zero]
    simp only [Fin.sum_univ_four, Fin.succAbove, Matrix.submatrix_apply, Matrix.det_fin_three]
    simp only [M, paramToFin4, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons,
      space3_inner_eq, cross3_apply_zero, cross3_apply_one, cross3_apply_two,
      PiLp.sub_apply]
    norm_num
    ring
  rw [hdet, abs_neg]

/-- Hölder / Jensen inequality for 4th powers on a `Finset`:
`(∑ x ∈ S, f x) ^ 4 ≤ (S.card : ℝ) ^ 3 * ∑ x ∈ S, (f x) ^ 4`. -/
private lemma sum_pow_four_ge {α : Type*} (S : Finset α) (f : α → ℝ) :
    (∑ x ∈ S, f x) ^ 4 ≤ (S.card : ℝ) ^ 3 * ∑ x ∈ S, (f x) ^ 4 := by
  have hcs1 : (∑ x ∈ S, (1 : ℝ) * f x) ^ 2 ≤ (∑ x ∈ S, (1 : ℝ) ^ 2) * ∑ x ∈ S, (f x) ^ 2 :=
    Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) f
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs1
  have hcs2 : (∑ x ∈ S, (1 : ℝ) * (f x) ^ 2) ^ 2 ≤
      (∑ x ∈ S, (1 : ℝ) ^ 2) * ∑ x ∈ S, ((f x) ^ 2) ^ 2 :=
    Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) (fun x => (f x) ^ 2)
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs2
  have h1_sq : ((∑ x ∈ S, f x) ^ 2) ^ 2 ≤
      ((S.card : ℝ) * ∑ x ∈ S, (f x) ^ 2) ^ 2 :=
    pow_le_pow_left₀ (sq_nonneg _) hcs1 2
  have hpow4 : ∑ x ∈ S, ((f x) ^ 2) ^ 2 = ∑ x ∈ S, (f x) ^ 4 := by
    refine Finset.sum_congr rfl fun x _ => by ring
  rw [hpow4] at hcs2
  calc
    (∑ x ∈ S, f x) ^ 4 = ((∑ x ∈ S, f x) ^ 2) ^ 2 := by ring
    _ ≤ ((S.card : ℝ) * ∑ x ∈ S, (f x) ^ 2) ^ 2 := h1_sq
    _ = (S.card : ℝ) ^ 2 * (∑ x ∈ S, (f x) ^ 2) ^ 2 := by ring
    _ ≤ (S.card : ℝ) ^ 2 * ((S.card : ℝ) * ∑ x ∈ S, (f x) ^ 4) :=
      mul_le_mul_of_nonneg_left hcs2 (sq_nonneg _)
    _ = (S.card : ℝ) ^ 3 * ∑ x ∈ S, (f x) ^ 4 := by ring

/-! ### Edge Geometry Lemma (Step 2 of Section 5.1) -/

private lemma edge_geometry_bounds
    (C₀ C₁ H γ κ : ℝ)
    (hC₀ : 1 ≤ C₀) (hC₁ : 1 ≤ C₁)
    (hH_large : (8 * C₁) ^ (2 : ℝ) ≤ H)
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1 / 100000)
    (hκ0 : 0 < κ) (hκ1 : κ ≤ 1 / 100000)
    (P Q : Param 3) (θ : Space 3)
    (hP : P ∈ paramBall 0 (C₀ * H))
    (hQ : Q ∈ paramBall 0 (C₀ * H))
    (hθ : θ ∈ unitSphere 3)
    (hsep : H ^ (1 - 4 * γ) ≤ euclidParamNorm (P - Q))
    (hpi : |piProj θ (P - Q)| ≤ C₁ * H ^ (2 * κ))
    (horth : ‖orthProj θ (P.1 - Q.1)‖ ≤ C₁ * H ^ ((1 : ℝ) / 2 + 2 * κ)) :
    let v : Space 3 := P.1 - Q.1
    let t : ℝ := P.2 - Q.2
    let ε : ℝ := if 0 ≤ inner ℝ v θ then 1 else -1
    let δ : ℝ := 4 * κ + 4 * γ
    (1 / 2 : ℝ) * H ^ (1 - 4 * γ) ≤ ‖v‖ ∧
    ‖v‖ ≤ 4 * C₀ * H ∧
    |t + ε * ‖v‖| ≤ 3 * C₁ ^ 2 * H ^ δ ∧
    ‖θ - ε • (‖v‖⁻¹ • v)‖ ≤ 3 * C₁ * H ^ (-(1 : ℝ) / 2 + 2 * κ + 4 * γ) := by
  intro v t ε δ
  have hH_ge64 : (64 : ℝ) ≤ H := by
    have h8 : (8 : ℝ) ≤ 8 * C₁ := by linarith
    have hsq : (8 : ℝ) ^ (2 : ℝ) ≤ (8 * C₁) ^ (2 : ℝ) :=
      Real.rpow_le_rpow (by norm_num) h8 (by norm_num)
    have h64 : (8 : ℝ) ^ (2 : ℝ) = 64 := by norm_num
    linarith
  have hH_pos : 0 < H := by linarith
  have hH_ge1 : 1 ≤ H := by linarith
  have hθ_norm : ‖θ‖ = 1 := by simpa [unitSphere] using hθ
  -- `‖v‖ ≤ 4 * C₀ * H`
  have hv_upper : ‖v‖ ≤ 4 * C₀ * H := by
    have hPnorm : ‖P.1‖ ≤ C₀ * H := by
      have h1 : euclidParamNorm (P - 0) < C₀ * H := hP
      rw [sub_zero] at h1
      have h2 : ‖P.1‖ ^ 2 ≤ ‖P.1‖ ^ 2 + P.2 ^ 2 := by linarith [sq_nonneg P.2]
      have h3 : ‖P.1‖ ≤ euclidParamNorm P := Real.le_sqrt_of_sq_le h2
      exact le_trans h3 (le_of_lt h1)
    have hQnorm : ‖Q.1‖ ≤ C₀ * H := by
      have h1 : euclidParamNorm (Q - 0) < C₀ * H := hQ
      rw [sub_zero] at h1
      have h2 : ‖Q.1‖ ^ 2 ≤ ‖Q.1‖ ^ 2 + Q.2 ^ 2 := by linarith [sq_nonneg Q.2]
      have h3 : ‖Q.1‖ ≤ euclidParamNorm Q := Real.le_sqrt_of_sq_le h2
      exact le_trans h3 (le_of_lt h1)
    have hC0H : 0 ≤ C₀ * H := by positivity
    calc
      ‖v‖ = ‖P.1 - Q.1‖ := rfl
      _ ≤ ‖P.1‖ + ‖Q.1‖ := norm_sub_le _ _
      _ ≤ C₀ * H + C₀ * H := add_le_add hPnorm hQnorm
      _ ≤ 4 * C₀ * H := by linarith
  -- Lower bound `(1 / 2) * H ^ (1 - 4 * γ) ≤ ‖v‖`:
  -- `|t| ≤ |t + ⟨v, θ⟩| + |⟨v, θ⟩| ≤ C₁ * H^(2κ) + ‖v‖`.
  have hpi_eq : piProj θ (P - Q) = t + inner ℝ v θ := by
    simp [piProj, t, v]
  have habs_t : |t| ≤ ‖v‖ + C₁ * H ^ (2 * κ) := by
    have h1 : t = (t + inner ℝ v θ) - inner ℝ v θ := by ring
    have h2 : |inner ℝ v θ| ≤ ‖v‖ := by
      calc
        |inner ℝ v θ| ≤ ‖v‖ * ‖θ‖ := abs_real_inner_le_norm v θ
        _ = ‖v‖ := by rw [hθ_norm, mul_one]
    calc
      |t| = |(t + inner ℝ v θ) - inner ℝ v θ| := by rw [← h1]
      _ ≤ |t + inner ℝ v θ| + |inner ℝ v θ| := abs_sub _ _
      _ ≤ C₁ * H ^ (2 * κ) + ‖v‖ := by
        rw [← hpi_eq]
        exact add_le_add hpi h2
      _ = ‖v‖ + C₁ * H ^ (2 * κ) := by ring
  -- Note `C₁ * H ^ (2 * κ) ≤ (1 / 8) * H ^ (1 - 4 * γ)` since `(8 * C₁)^2 ≤ H` and `1 - 4γ - 2κ ≥ 1/2`.
  have hC1_small : C₁ * H ^ (2 * κ) ≤ (1 / 8 : ℝ) * H ^ (1 - 4 * γ) := by
    have hC1_le : 8 * C₁ ≤ H ^ ((1 : ℝ) / 2) := by
      have h1 : ((8 * C₁) ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) ≤ H ^ ((1 : ℝ) / 2) :=
        Real.rpow_le_rpow (by positivity) hH_large (by norm_num)
      have h2 : ((8 * C₁) ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) = 8 * C₁ := by
        rw [← Real.rpow_mul (by positivity)]
        norm_num
      linarith
    have hexp : (1 : ℝ) / 2 + 2 * κ ≤ 1 - 4 * γ := by linarith
    have hpow : H ^ ((1 : ℝ) / 2) * H ^ (2 * κ) ≤ H ^ (1 - 4 * γ) := by
      rw [← Real.rpow_add hH_pos]
      exact Real.rpow_le_rpow_of_exponent_le hH_ge1 hexp
    have hmul : 8 * C₁ * H ^ (2 * κ) ≤ H ^ ((1 : ℝ) / 2) * H ^ (2 * κ) :=
      mul_le_mul_of_nonneg_right hC1_le (Real.rpow_nonneg (le_of_lt hH_pos) _)
    linarith
  have hv_lower : (1 / 2 : ℝ) * H ^ (1 - 4 * γ) ≤ ‖v‖ := by
    by_contra hlt
    push_neg at hlt
    have ht_lt : |t| < (5 / 8 : ℝ) * H ^ (1 - 4 * γ) := by linarith
    have hsq_sum : ‖v‖ ^ 2 + t ^ 2 < (H ^ (1 - 4 * γ)) ^ 2 := by
      have hv0 : 0 ≤ ‖v‖ := norm_nonneg v
      have ht0 : 0 ≤ |t| := abs_nonneg t
      have hHpow_pos : 0 < H ^ (1 - 4 * γ) := Real.rpow_pos_of_pos hH_pos _
      have hv_sq : ‖v‖ ^ 2 < ((1 / 2 : ℝ) * H ^ (1 - 4 * γ)) ^ 2 :=
        sq_lt_sq' (by linarith) hlt
      have ht_sq : t ^ 2 < ((5 / 8 : ℝ) * H ^ (1 - 4 * γ)) ^ 2 := by
        rw [← sq_abs]
        exact sq_lt_sq' (by linarith) ht_lt
      nlinarith
    have hnorm_sq : (H ^ (1 - 4 * γ)) ^ 2 ≤ ‖v‖ ^ 2 + t ^ 2 := by
      have h1 : (H ^ (1 - 4 * γ)) ^ 2 ≤ euclidParamNorm (P - Q) ^ 2 :=
        sq_le_sq' (by linarith [Real.rpow_pos_of_pos hH_pos (1 - 4 * γ), euclidParamNorm_nonneg (P - Q)]) hsep
      rw [euclidParamNorm_sq] at h1
      exact h1
    linarith
  have hv_pos : 0 < ‖v‖ := lt_of_lt_of_le (by positivity) hv_lower
  -- Orthogonal decomposition: `‖v‖^2 = (inner ℝ v θ)^2 + ‖orthProj θ v‖^2`.
  have horth_pyth : ‖v‖ ^ 2 = (inner ℝ v θ) ^ 2 + ‖orthProj θ v‖ ^ 2 := by
    have h1 : ‖orthProj θ v‖ ^ 2 =
        ‖v‖ ^ 2 - 2 * inner ℝ v ((inner ℝ v θ) • θ) + ‖(inner ℝ v θ) • θ‖ ^ 2 := by
      simpa [orthProj] using norm_sub_sq_real v ((inner ℝ v θ) • θ)
    rw [inner_smul_right, norm_smul, Real.norm_eq_abs, hθ_norm, mul_one, sq_abs] at h1
    linarith
  -- Key estimate: `0 ≤ ‖v‖ - |inner ℝ v θ| ≤ 2 * C₁^2 * H ^ δ`.
  have hinner_abs : ε * inner ℝ v θ = |inner ℝ v θ| := by
    by_cases hs : 0 ≤ inner ℝ v θ
    · simp [ε, hs, abs_of_nonneg hs]
    · have hs' : inner ℝ v θ < 0 := lt_of_not_ge hs
      simp [ε, hs, abs_of_neg hs']
  have hε_sq : ε ^ 2 = 1 := by
    by_cases hs : 0 ≤ inner ℝ v θ <;> simp [ε, hs]
  have hε_abs : |ε| = 1 := by
    by_cases hs : 0 ≤ inner ℝ v θ <;> simp [ε, hs]
  have hv_sub_inner : ‖v‖ - |inner ℝ v θ| ≤ 2 * C₁ ^ 2 * H ^ δ := by
    have hprod : (‖v‖ - |inner ℝ v θ|) * (‖v‖ + |inner ℝ v θ|) = ‖orthProj θ v‖ ^ 2 := by
      have : |inner ℝ v θ| ^ 2 = (inner ℝ v θ) ^ 2 := sq_abs _
      linarith
    have hden : ‖v‖ ≤ ‖v‖ + |inner ℝ v θ| := le_add_of_nonneg_right (abs_nonneg _)
    have hnonneg : 0 ≤ ‖v‖ - |inner ℝ v θ| := by
      have h2 : |inner ℝ v θ| ≤ ‖v‖ := by
        calc
          |inner ℝ v θ| ≤ ‖v‖ * ‖θ‖ := abs_real_inner_le_norm v θ
          _ = ‖v‖ := by rw [hθ_norm, mul_one]
      linarith
    have hmul_le : (‖v‖ - |inner ℝ v θ|) * ((1 / 2 : ℝ) * H ^ (1 - 4 * γ)) ≤
        (C₁ * H ^ ((1 : ℝ) / 2 + 2 * κ)) ^ 2 := by
      calc
        (‖v‖ - |inner ℝ v θ|) * ((1 / 2 : ℝ) * H ^ (1 - 4 * γ))
          ≤ (‖v‖ - |inner ℝ v θ|) * (‖v‖ + |inner ℝ v θ|) :=
            mul_le_mul_of_nonneg_left (le_trans hv_lower hden) hnonneg
        _ = ‖orthProj θ v‖ ^ 2 := hprod
        _ ≤ (C₁ * H ^ ((1 : ℝ) / 2 + 2 * κ)) ^ 2 :=
            sq_le_sq' (by linarith [norm_nonneg (orthProj θ v)]) horth
    have hrhs_eq : (C₁ * H ^ ((1 : ℝ) / 2 + 2 * κ)) ^ 2 =
        (2 * C₁ ^ 2 * H ^ δ) * ((1 / 2 : ℝ) * H ^ (1 - 4 * γ)) := by
      have hpow1 : (H ^ ((1 : ℝ) / 2 + 2 * κ)) ^ 2 = H ^ (1 + 4 * κ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hH_pos)]
        ring_nf
      have hpow2 : H ^ δ * H ^ (1 - 4 * γ) = H ^ (1 + 4 * κ) := by
        rw [← Real.rpow_add hH_pos]
        congr 1
        dsimp [δ]
        ring
      calc
        (C₁ * H ^ ((1 : ℝ) / 2 + 2 * κ)) ^ 2 = C₁ ^ 2 * (H ^ ((1 : ℝ) / 2 + 2 * κ)) ^ 2 := by ring
        _ = C₁ ^ 2 * H ^ (1 + 4 * κ) := by rw [hpow1]
        _ = C₁ ^ 2 * (H ^ δ * H ^ (1 - 4 * γ)) := by rw [hpow2]
        _ = (2 * C₁ ^ 2 * H ^ δ) * ((1 / 2 : ℝ) * H ^ (1 - 4 * γ)) := by ring
    rw [hrhs_eq] at hmul_le
    exact le_of_mul_le_mul_right hmul_le (by positivity)
  -- Bound 3: `|t + ε * ‖v‖| ≤ 3 * C₁^2 * H ^ δ`
  have ht_cone : |t + ε * ‖v‖| ≤ 3 * C₁ ^ 2 * H ^ δ := by
    have h1 : t + ε * ‖v‖ = (t + inner ℝ v θ) + ε * (‖v‖ - |inner ℝ v θ|) := by
      have h2 : ε * |inner ℝ v θ| = inner ℝ v θ := by
        rw [← hinner_abs, ← mul_assoc, ← sq, hε_sq, one_mul]
      linarith
    have hnonneg : 0 ≤ ‖v‖ - |inner ℝ v θ| := by
      have : |inner ℝ v θ| ≤ ‖v‖ := by
        calc
          |inner ℝ v θ| ≤ ‖v‖ * ‖θ‖ := abs_real_inner_le_norm v θ
          _ = ‖v‖ := by rw [hθ_norm, mul_one]
      linarith
    have hpow_le : H ^ (2 * κ) ≤ H ^ δ :=
      Real.rpow_le_rpow_of_exponent_le hH_ge1 (by dsimp [δ]; linarith)
    have hC1_le_sq : C₁ ≤ C₁ ^ 2 := by nlinarith
    calc
      |t + ε * ‖v‖| ≤ |t + inner ℝ v θ| + |ε * (‖v‖ - |inner ℝ v θ|)| := by
        rw [h1]; exact abs_add_le _ _
      _ = |piProj θ (P - Q)| + (‖v‖ - |inner ℝ v θ|) := by
        rw [hpi_eq, abs_mul, hε_abs, one_mul, abs_of_nonneg hnonneg]
      _ ≤ C₁ * H ^ (2 * κ) + 2 * C₁ ^ 2 * H ^ δ := add_le_add hpi hv_sub_inner
      _ ≤ C₁ ^ 2 * H ^ δ + 2 * C₁ ^ 2 * H ^ δ := by
        have : C₁ * H ^ (2 * κ) ≤ C₁ ^ 2 * H ^ δ :=
          mul_le_mul hC1_le_sq hpow_le (Real.rpow_nonneg (le_of_lt hH_pos) _) (by positivity)
        linarith
      _ = 3 * C₁ ^ 2 * H ^ δ := by ring
  -- Bound 4: `‖θ - ε • (‖v‖⁻¹ • v)‖ ≤ 3 * C₁ * H ^ (-1/2 + 2κ + 4γ)`
  have hdir_bound : ‖θ - ε • (‖v‖⁻¹ • v)‖ ≤ 3 * C₁ * H ^ (-(1 : ℝ) / 2 + 2 * κ + 4 * γ) := by
    let u : Space 3 := ε • (‖v‖⁻¹ • v)
    have hu_norm : ‖u‖ = 1 := by
      simp only [u, norm_smul, Real.norm_eq_abs, hε_abs, one_mul, abs_inv, abs_norm]
      exact inv_mul_cancel₀ (ne_of_gt hv_pos)
    have hinner_θu : inner ℝ θ u = ‖v‖⁻¹ * |inner ℝ v θ| := by
      simp only [u, inner_smul_right]
      rw [real_inner_comm v θ, ← mul_assoc, mul_comm ε ‖v‖⁻¹, mul_assoc, hinner_abs]
    have hnorm_sq : ‖θ - u‖ ^ 2 = 2 * ‖v‖⁻¹ * (‖v‖ - |inner ℝ v θ|) := by
      have h1 := norm_sub_sq_real θ u
      rw [hθ_norm, hu_norm, hinner_θu] at h1
      have hv_inv : ‖v‖⁻¹ * ‖v‖ = 1 := inv_mul_cancel₀ (ne_of_gt hv_pos)
      calc
        ‖θ - u‖ ^ 2 = 1 ^ 2 - 2 * (‖v‖⁻¹ * |inner ℝ v θ|) + 1 ^ 2 := h1
        _ = 2 * 1 - 2 * (‖v‖⁻¹ * |inner ℝ v θ|) := by ring
        _ = 2 * (‖v‖⁻¹ * ‖v‖) - 2 * (‖v‖⁻¹ * |inner ℝ v θ|) := by rw [hv_inv]
        _ = 2 * ‖v‖⁻¹ * (‖v‖ - |inner ℝ v θ|) := by ring
    have hv_inv_le : ‖v‖⁻¹ ≤ 2 * H ^ (-(1 - 4 * γ)) := by
      have h1 : ((1 / 2 : ℝ) * H ^ (1 - 4 * γ))⁻¹ = 2 * H ^ (-(1 - 4 * γ)) := by
        rw [mul_inv, Real.rpow_neg (le_of_lt hH_pos)]
        ring
      rw [← h1]
      exact inv_anti₀ (by positivity) hv_lower
    have hnonneg : 0 ≤ ‖v‖ - |inner ℝ v θ| := by
      have : |inner ℝ v θ| ≤ ‖v‖ := by
        calc
          |inner ℝ v θ| ≤ ‖v‖ * ‖θ‖ := abs_real_inner_le_norm v θ
          _ = ‖v‖ := by rw [hθ_norm, mul_one]
      linarith
    have hsq_le : ‖θ - u‖ ^ 2 ≤ (3 * C₁ * H ^ (-(1 : ℝ) / 2 + 2 * κ + 4 * γ)) ^ 2 := by
      calc
        ‖θ - u‖ ^ 2 = 2 * ‖v‖⁻¹ * (‖v‖ - |inner ℝ v θ|) := hnorm_sq
        _ ≤ 2 * (2 * H ^ (-(1 - 4 * γ))) * (2 * C₁ ^ 2 * H ^ δ) := by
          have hm1 : 2 * ‖v‖⁻¹ ≤ 2 * (2 * H ^ (-(1 - 4 * γ))) := by linarith
          exact mul_le_mul hm1 hv_sub_inner hnonneg (by positivity)
        _ = 8 * C₁ ^ 2 * (H ^ (-(1 - 4 * γ)) * H ^ δ) := by ring
        _ = 8 * C₁ ^ 2 * H ^ (-1 + 4 * κ + 8 * γ) := by
          rw [← Real.rpow_add hH_pos]
          congr 2
          dsimp [δ]
          ring
        _ ≤ 9 * C₁ ^ 2 * H ^ (-1 + 4 * κ + 8 * γ) := by
          have : 0 ≤ C₁ ^ 2 * H ^ (-1 + 4 * κ + 8 * γ) := by positivity
          linarith
        _ = (3 * C₁ * H ^ (-(1 : ℝ) / 2 + 2 * κ + 4 * γ)) ^ 2 := by
          have hpow : (H ^ (-(1 : ℝ) / 2 + 2 * κ + 4 * γ)) ^ 2 = H ^ (-1 + 4 * κ + 8 * γ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hH_pos)]
            congr 1
            norm_num
            ring
          rw [mul_pow, mul_pow, hpow]
          ring
    have hrhs_pos : 0 ≤ 3 * C₁ * H ^ (-(1 : ℝ) / 2 + 2 * κ + 4 * γ) := by positivity
    exact (abs_of_nonneg (norm_nonneg (θ - u))) ▸
      (abs_le_of_sq_le_sq' hsq_le hrhs_pos).2
  exact ⟨hv_lower, hv_upper, ht_cone, hdir_bound⟩

/-! ### Small-`H` Trivial Matching Bound (Step 1 of Section 5.1, handles any `A > 0`) -/

private lemma small_H_matching_bound
    (c_sep : ℝ) (hcsep : 0 < c_sep) (H_thresh : ℝ) (hHt : 2 ≤ H_thresh) :
    ∃ C_small : ℝ, 0 < C_small ∧
      ∀ (H N A : ℝ),
        2 ≤ H → H ≤ H_thresh →
        0 < A → A ≤ H ^ ((1 : ℝ) / 2) →
        0 ≤ N →
        ∀ (X Y : Finset (Param 3)) (Θ : Finset (Space 3))
          (M : Finset ((Param 3 × Space 3) × (Param 3 × Space 3))),
          (X.card : ℝ) ≤ N →
          (∀ θ ∈ Θ, θ ∈ unitSphere 3) →
          IsSeparated (c_sep / A) Θ →
          IsDirectionMatching X Y Θ M →
          (M.card : ℝ) ≤ C_small * N * H ^ ((9 : ℝ) / 10) := by
  obtain ⟨C_cap, hC_cap_pos, hC_cap⟩ := lem_5_2_spherical_cap_count c_sep hcsep
  refine ⟨8 * C_cap * H_thresh ^ ((1 : ℝ) / 10), by positivity, ?_⟩
  intro H N A hH2 hHle hApos hAle hN0 X Y Θ M hXcard hΘsph hΘsep hMmatch
  let A' : ℝ := max A 2
  have hA'2 : 2 ≤ A' := le_max_right A 2
  have hΘsep' : IsSeparated (c_sep / A') Θ := by
    intro x hx y hy hxy
    have hdiv : c_sep / A' ≤ c_sep / A :=
      div_le_div_of_nonneg_left (le_of_lt hcsep) hApos (le_max_left A 2)
    exact le_trans hdiv (hΘsep x hx y hy hxy)
  let e0 : Space 3 := EuclideanSpace.single 0 1
  have he0 : e0 ∈ unitSphere 3 := by simp [unitSphere, e0]
  have h1A' : 1 / A' ≤ (2 : ℝ) := by
    have hA'pos : 0 < A' := by linarith
    rw [div_le_iff₀ hA'pos]
    linarith
  have hΘ_eq : Θ.filter (fun ω => ‖ω - e0‖ ≤ (2 : ℝ)) = Θ := by
    rw [Finset.filter_eq_self]
    intro ω hω
    have hω1 : ‖ω‖ = 1 := by simpa [unitSphere] using hΘsph ω hω
    have he01 : ‖e0‖ = 1 := by simpa [unitSphere] using he0
    calc
      ‖ω - e0‖ ≤ ‖ω‖ + ‖e0‖ := norm_sub_le ω e0
      _ = 1 + 1 := by rw [hω1, he01]
      _ = 2 := by norm_num
  have hA'sq_le : A' ^ 2 ≤ 2 * H := by
    rcases max_cases A 2 with ⟨h1, h2⟩ | ⟨h1, _⟩
    · change (max A 2) ^ 2 ≤ 2 * H
      rw [h1]
      have hA2_le_H : A ^ 2 ≤ H := by
        calc
          A ^ 2 ≤ (H ^ ((1 : ℝ) / 2)) ^ 2 := sq_le_sq' (by linarith) hAle
          _ = H := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith : 0 ≤ H)]
            norm_num
      linarith
    · change (max A 2) ^ 2 ≤ 2 * H
      rw [h1]
      linarith
  have hΘ_card : (Θ.card : ℝ) ≤ 8 * C_cap * H := by
    have hcap := hC_cap A' hA'2 Θ hΘsph hΘsep' e0 he0 2 h1A'
    rw [hΘ_eq] at hcap
    calc
      (Θ.card : ℝ) ≤ C_cap * 2 ^ 2 * A' ^ 2 := hcap
      _ = 4 * C_cap * A' ^ 2 := by ring
      _ ≤ 4 * C_cap * (2 * H) := mul_le_mul_of_nonneg_left hA'sq_le (by positivity)
      _ = 8 * C_cap * H := by ring
  have hM_le_XΘ : M.card ≤ (X ×ˢ Θ).card := by
    refine Finset.card_le_card_of_injOn (fun e => e.1) ?_ ?_
    · intro e he
      rcases hMmatch.1 e he with ⟨heX, _, heΘ, _⟩
      exact Finset.mem_product.mpr ⟨heX, heΘ⟩
    · intro e₁ he₁ e₂ he₂ h12
      exact hMmatch.2.1 e₁ he₁ e₂ he₂ h12
  have hM_real : (M.card : ℝ) ≤ (X.card : ℝ) * (Θ.card : ℝ) := by
    rw [Finset.card_product] at hM_le_XΘ
    exact_mod_cast hM_le_XΘ
  have hH_split : H ≤ H_thresh ^ ((1 : ℝ) / 10) * H ^ ((9 : ℝ) / 10) := by
    have hH0 : 0 ≤ H := by linarith
    have h1 : H = H ^ ((1 : ℝ) / 10) * H ^ ((9 : ℝ) / 10) := by
      rw [← Real.rpow_add (by linarith : 0 < H)]
      norm_num
    calc
      H = H ^ ((1 : ℝ) / 10) * H ^ ((9 : ℝ) / 10) := h1
      _ ≤ H_thresh ^ ((1 : ℝ) / 10) * H ^ ((9 : ℝ) / 10) :=
        mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow hH0 hHle (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 10))
          (Real.rpow_nonneg hH0 _)
  calc
    (M.card : ℝ) ≤ (X.card : ℝ) * (Θ.card : ℝ) := hM_real
    _ ≤ N * (8 * C_cap * H) := mul_le_mul hXcard hΘ_card (Nat.cast_nonneg _) hN0
    _ = 8 * C_cap * N * H := by ring
    _ ≤ 8 * C_cap * N * (H_thresh ^ ((1 : ℝ) / 10) * H ^ ((9 : ℝ) / 10)) :=
      mul_le_mul_of_nonneg_left hH_split (by positivity)
    _ = (8 * C_cap * H_thresh ^ ((1 : ℝ) / 10)) * N * H ^ ((9 : ℝ) / 10) := by ring

/-! ### Step 3: Pruning `M_ε` to a Simple Bipartite Graph `M'_ε ⊆ X × Y` -/

private lemma card_map_le_sum_fiber {α β : Type*} [DecidableEq β]
    (S : Finset α) (T : Finset β) (f : α → β) (B : ℝ)
    (hmaps : ∀ a ∈ S, f a ∈ T)
    (hfiber : ∀ b ∈ T, ((S.filter (fun a => f a = b)).card : ℝ) ≤ B) :
    (S.card : ℝ) ≤ B * (T.card : ℝ) := by
  have hsum : S.card = ∑ b ∈ T, (S.filter (fun a => f a = b)).card :=
    Finset.card_eq_sum_card_fiberwise hmaps
  have hreal : (S.card : ℝ) = ∑ b ∈ T, ((S.filter (fun a => f a = b)).card : ℝ) := by
    rw [hsum, Nat.cast_sum]
  rw [hreal]
  calc
    ∑ b ∈ T, ((S.filter (fun a => f a = b)).card : ℝ)
      ≤ ∑ _b ∈ T, B := Finset.sum_le_sum hfiber
    _ = (T.card : ℝ) * B := by simp [Finset.sum_const, nsmul_eq_mul]
    _ = B * (T.card : ℝ) := by ring

private lemma pruning_simple_bipartite
    (C₁ c_sep : ℝ) (hC₁ : 1 ≤ C₁) (hcsep : 0 < c_sep)
    (ε : ℝ) (hε : ε = 1 ∨ ε = -1) :
    ∃ C_prune : ℝ, 0 < C_prune ∧
      ∀ (H A γ κ : ℝ),
        16 ≤ H → 2 ≤ A → A ≤ H ^ ((1 : ℝ) / 2) →
        0 < γ → 0 < κ →
        ∀ (X Y : Finset (Param 3)) (Θ : Finset (Space 3))
          (M_ε : Finset ((Param 3 × Space 3) × (Param 3 × Space 3))),
          (∀ θ ∈ Θ, θ ∈ unitSphere 3) →
          IsSeparated (c_sep / A) Θ →
          IsDirectionMatching X Y Θ M_ε →
          (∀ e ∈ M_ε,
            let v := e.1.1.1 - e.2.1.1
            (1 / 2 : ℝ) * H ^ (1 - 4 * γ) ≤ ‖v‖ ∧
            ‖e.1.2 - ε • (‖v‖⁻¹ • v)‖ ≤ 3 * C₁ * H ^ (-(1 : ℝ) / 2 + 2 * κ + 4 * γ)) →
          ∃ (M' : Finset (Param 3 × Param 3)) (θ_wit : Param 3 → Param 3 → Space 3),
            M' ⊆ X ×ˢ Y ∧
            (M_ε.card : ℝ) ≤ C_prune * H ^ (4 * κ + 8 * γ) * (M'.card : ℝ) ∧
            (∀ P Q, (P, Q) ∈ M' →
              ((P, θ_wit P Q), (Q, θ_wit P Q)) ∈ M_ε ∧
              θ_wit P Q ∈ Θ) ∧
            (∀ Q ∈ Y, Set.InjOn (fun P => θ_wit P Q) {P | (P, Q) ∈ M'}) := by
  obtain ⟨C_cap, hC_cap_pos, hC_cap⟩ := lem_5_2_spherical_cap_count c_sep hcsep
  refine ⟨C_cap * (9 * C₁ ^ 2 + 1), by positivity, ?_⟩
  intro H A γ κ hH16 hA2 hAhi hγ0 hκ0 X Y Θ M_ε hΘsph hΘsep hMmatch hMdir
  have hH_pos : 0 < H := by linarith
  have hH_ge1 : 1 ≤ H := by linarith
  have hε_abs : |ε| = 1 := by rcases hε with rfl | rfl <;> simp
  let M' : Finset (Param 3 × Param 3) :=
    (X ×ˢ Y).filter (fun pq => ∃ θ ∈ Θ, ((pq.1, θ), (pq.2, θ)) ∈ M_ε)
  -- 1. `M' ⊆ X ×ˢ Y`
  have hM'_sub : M' ⊆ X ×ˢ Y := Finset.filter_subset _ _
  have hmaps : ∀ e ∈ M_ε, (e.1.1, e.2.1) ∈ M' := by
    intro e he
    rcases hMmatch.1 e he with ⟨hX, hY, hθ, hθeq⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hX, hY⟩, e.1.2, hθ, ?_⟩
    have he_eq : ((e.1.1, e.1.2), (e.2.1, e.1.2)) = e :=
      Prod.ext (Prod.ext rfl rfl) (Prod.ext rfl hθeq)
    rw [he_eq]
    exact he
  -- 2. Fiber bound for each `pq ∈ M'`
  have hfiber_le : ∀ pq ∈ M',
      ((M_ε.filter (fun e => (e.1.1, e.2.1) = pq)).card : ℝ) ≤
        C_cap * (9 * C₁ ^ 2 + 1) * H ^ (4 * κ + 8 * γ) := by
    intro pq hpq
    rcases (Finset.mem_filter.mp hpq).2 with ⟨θ₀, _, he₀⟩
    let v : Space 3 := pq.1.1 - pq.2.1
    have hv_pos : 0 < ‖v‖ := by
      have h1 := (hMdir _ he₀).1
      exact lt_of_lt_of_le (by positivity) h1
    let ω₀ : Space 3 := ε • (‖v‖⁻¹ • v)
    have hω₀ : ω₀ ∈ unitSphere 3 := by
      simp only [unitSphere, Metric.mem_sphere, dist_zero_right, ω₀, norm_smul,
        Real.norm_eq_abs, hε_abs, one_mul, abs_inv, abs_norm]
      exact inv_mul_cancel₀ (ne_of_gt hv_pos)
    let r₀ : ℝ := 3 * C₁ * H ^ (-(1 : ℝ) / 2 + 2 * κ + 4 * γ)
    let r : ℝ := max r₀ (1 / A)
    have hr_ge : 1 / A ≤ r := le_max_right _ _
    have hcard_inj : (M_ε.filter (fun e => (e.1.1, e.2.1) = pq)).card ≤
        (Θ.filter (fun ω => ‖ω - ω₀‖ ≤ r)).card := by
      refine Finset.card_le_card_of_injOn (fun e => e.1.2) ?_ ?_
      · intro e he
        rcases Finset.mem_filter.mp he with ⟨heM, he_pq⟩
        rcases hMmatch.1 e heM with ⟨_, _, heΘ, _⟩
        refine Finset.mem_filter.mpr ⟨heΘ, ?_⟩
        have hdir := (hMdir e heM).2
        have hv_eq : e.1.1.1 - e.2.1.1 = v := by
          have h1 : e.1.1 = pq.1 := congr_arg Prod.fst he_pq
          have h2 : e.2.1 = pq.2 := congr_arg Prod.snd he_pq
          simp [v, h1, h2]
        rw [hv_eq] at hdir
        exact le_trans hdir (le_max_left _ _)
      · intro e₁ he₁ e₂ he₂ hθ_eq
        rcases Finset.mem_filter.mp he₁ with ⟨he₁M, he₁_pq⟩
        rcases Finset.mem_filter.mp he₂ with ⟨he₂M, he₂_pq⟩
        apply hMmatch.2.1 e₁ he₁M e₂ he₂M
        exact Prod.ext
          ((congr_arg Prod.fst he₁_pq).trans (congr_arg Prod.fst he₂_pq).symm)
          hθ_eq
    have hcap := hC_cap A hA2 Θ hΘsph hΘsep ω₀ hω₀ r hr_ge
    have hr_sq_A_sq : r ^ 2 * A ^ 2 ≤ (9 * C₁ ^ 2 + 1) * H ^ (4 * κ + 8 * γ) := by
      have hr_sq : r ^ 2 ≤ r₀ ^ 2 + (1 / A) ^ 2 := by
        rcases max_cases r₀ (1 / A) with ⟨h1, _⟩ | ⟨h1, _⟩
        · change (max r₀ (1 / A)) ^ 2 ≤ _
          rw [h1]
          linarith [sq_nonneg (1 / A)]
        · change (max r₀ (1 / A)) ^ 2 ≤ _
          rw [h1]
          linarith [sq_nonneg r₀]
      have hA_sq : A ^ 2 ≤ H := by
        calc
          A ^ 2 ≤ (H ^ ((1 : ℝ) / 2)) ^ 2 := sq_le_sq' (by linarith) hAhi
          _ = H := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hH_pos)]
            norm_num
      have hA_ne : A ≠ 0 := by linarith
      have h1A_sq : (1 / A) ^ 2 * A ^ 2 = 1 := by field_simp
      have hr0_sq : r₀ ^ 2 * A ^ 2 ≤ 9 * C₁ ^ 2 * H ^ (4 * κ + 8 * γ) := by
        have hr0_pow : (H ^ (-(1 : ℝ) / 2 + 2 * κ + 4 * γ)) ^ 2 = H ^ (-1 + 4 * κ + 8 * γ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hH_pos)]
          congr 1
          norm_num
          ring
        calc
          r₀ ^ 2 * A ^ 2 = 9 * C₁ ^ 2 * (H ^ (-(1 : ℝ) / 2 + 2 * κ + 4 * γ)) ^ 2 * A ^ 2 := by
            dsimp [r₀]; ring
          _ ≤ 9 * C₁ ^ 2 * (H ^ (-(1 : ℝ) / 2 + 2 * κ + 4 * γ)) ^ 2 * H :=
            mul_le_mul_of_nonneg_left hA_sq (by positivity)
          _ = 9 * C₁ ^ 2 * (H ^ (-1 + 4 * κ + 8 * γ) * H ^ (1 : ℝ)) := by
            rw [hr0_pow, Real.rpow_one]; ring
          _ = 9 * C₁ ^ 2 * H ^ (4 * κ + 8 * γ) := by
            rw [← Real.rpow_add hH_pos]
            congr 2
            ring
      have h1_le_Hpow : (1 : ℝ) ≤ H ^ (4 * κ + 8 * γ) :=
        Real.one_le_rpow hH_ge1 (by positivity)
      calc
        r ^ 2 * A ^ 2 ≤ (r₀ ^ 2 + (1 / A) ^ 2) * A ^ 2 :=
          mul_le_mul_of_nonneg_right hr_sq (sq_nonneg A)
        _ = r₀ ^ 2 * A ^ 2 + (1 / A) ^ 2 * A ^ 2 := by ring
        _ ≤ 9 * C₁ ^ 2 * H ^ (4 * κ + 8 * γ) + 1 := by linarith
        _ ≤ 9 * C₁ ^ 2 * H ^ (4 * κ + 8 * γ) + H ^ (4 * κ + 8 * γ) := by linarith
        _ = (9 * C₁ ^ 2 + 1) * H ^ (4 * κ + 8 * γ) := by ring
    calc
      ((M_ε.filter (fun e => (e.1.1, e.2.1) = pq)).card : ℝ)
        ≤ ((Θ.filter (fun ω => ‖ω - ω₀‖ ≤ r)).card : ℝ) := by exact_mod_cast hcard_inj
      _ ≤ C_cap * r ^ 2 * A ^ 2 := hcap
      _ = C_cap * (r ^ 2 * A ^ 2) := by ring
      _ ≤ C_cap * ((9 * C₁ ^ 2 + 1) * H ^ (4 * κ + 8 * γ)) :=
        mul_le_mul_of_nonneg_left hr_sq_A_sq (le_of_lt hC_cap_pos)
      _ = C_cap * (9 * C₁ ^ 2 + 1) * H ^ (4 * κ + 8 * γ) := by ring
  -- Sum fiber bounds over `pq ∈ M'`
  have hcard_total : (M_ε.card : ℝ) ≤
      C_cap * (9 * C₁ ^ 2 + 1) * H ^ (4 * κ + 8 * γ) * (M'.card : ℝ) :=
    card_map_le_sum_fiber M_ε M' (fun e => (e.1.1, e.2.1)) _ hmaps hfiber_le
  -- 3. Witness direction `θ_wit P Q` and injectivity in `P` for fixed `Q`
  have hex : ∀ P Q : Param 3, ∃ θ : Space 3,
      (P, Q) ∈ M' → ((P, θ), (Q, θ)) ∈ M_ε ∧ θ ∈ Θ := by
    intro P Q
    by_cases h : (P, Q) ∈ M'
    · rcases (Finset.mem_filter.mp h).2 with ⟨θ₁, hθ₁, heM⟩
      exact ⟨θ₁, fun _ => ⟨heM, hθ₁⟩⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose θ_wit hwit_mem using hex
  have hwit_inj : ∀ Q ∈ Y, Set.InjOn (fun P => θ_wit P Q) {P | (P, Q) ∈ M'} := by
    intro Q _hQ P₁ hP₁ P₂ hP₂ hθ12
    have h1 := (hwit_mem P₁ Q hP₁).1
    have h2 := (hwit_mem P₂ Q hP₂).1
    dsimp at hθ12
    have he_eq : ((P₁, θ_wit P₁ Q), (Q, θ_wit P₁ Q)) =
        ((P₂, θ_wit P₂ Q), (Q, θ_wit P₂ Q)) := by
      apply hMmatch.2.2 _ h1 _ h2
      exact Prod.ext rfl hθ12
    exact congr_arg (fun e => e.1.1) he_eq
  exact ⟨M', θ_wit, hM'_sub, hcard_total, hwit_mem, hwit_inj⟩

/-! ### Steps 5 & 6: Greedy 4-Tuple Lower Bound and Four-Light-Cone Frostman Upper Bound -/

private lemma card_filter_product {α β : Type*} (S : Finset α) (T : Finset β)
    (P : α × β → Prop) [DecidablePred P] :
    ((S ×ˢ T).filter P).card = ∑ x ∈ S, (T.filter (fun y => P (x, y))).card := by
  simp only [Finset.card_filter, Finset.sum_product]

private lemma card_filter_product_right {α β : Type*} (S : Finset α) (T : Finset β)
    (P : α × β → Prop) [DecidablePred P] :
    ((S ×ˢ T).filter P).card = ∑ y ∈ T, (S.filter (fun x => P (x, y))).card := by
  rw [card_filter_product]
  simp only [Finset.card_filter]
  exact Finset.sum_comm

private def unitDir (P Q : Param 3) : Space 3 :=
  ‖P.1 - Q.1‖⁻¹ • (P.1 - Q.1)

private def dir4Matrix (Q : Param 3) (P : Fin 4 → Param 3) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun i => paramToFin4 (unitDir (P i) Q, 1)

private lemma greedy_four_tuples_per_Q
    (c_sep : ℝ) (hcsep : 0 < c_sep) (ε : ℝ) (hε : ε = 1 ∨ ε = -1) :
    ∃ c₀ c_min : ℝ, 0 < c₀ ∧ 0 < c_min ∧
      ∀ (H A r_err : ℝ),
        1 ≤ H → 2 ≤ A → A ≤ H ^ ((1 : ℝ) / 2) →
        r_err ≤ c_min * H ^ (-(11 : ℝ) / 100) →
        1 / A ≤ c_min * H ^ (-(11 : ℝ) / 100) →
        ∀ (Θ : Finset (Space 3)) (Q : Param 3) (N_Q : Finset (Param 3))
          (θw : Param 3 → Space 3),
          (∀ θ ∈ Θ, θ ∈ unitSphere 3) →
          IsSeparated (c_sep / A) Θ →
          (1 / 2 : ℝ) * H ^ (1 - (11 : ℝ) / 100) ≤ (N_Q.card : ℝ) →
          (∀ P ∈ N_Q,
            θw P ∈ Θ ∧
            P.1 - Q.1 ≠ 0 ∧
            ‖θw P - ε • unitDir P Q‖ ≤ r_err) →
          Set.InjOn θw (N_Q : Set (Param 3)) →
          let α : ℝ := 11 / 100
          let Good4 := (((N_Q ×ˢ N_Q) ×ˢ N_Q) ×ˢ N_Q).filter (fun p =>
            c₀ * H ^ (-(5 : ℝ) * α / 2) ≤
              |(dir4Matrix Q ![p.1.1.1, p.1.1.2, p.1.2, p.2]).det|)
          (27 / 64 : ℝ) * (N_Q.card : ℝ) ^ 4 ≤ (Good4.card : ℝ) := by
  obtain ⟨C_cap, hC_cap_pos, hC_cap⟩ := lem_5_2_spherical_cap_count c_sep hcsep
  obtain ⟨C_zone, hC_zone_pos, hC_zone⟩ := lem_5_2_archimedes_zone c_sep hcsep
  let c₁ : ℝ := 1 / (6 * (C_cap + 1))
  let c₂ : ℝ := 1 / (16 * (C_zone + 1))
  have hc₁_pos : 0 < c₁ := by positivity
  have hc₂_pos : 0 < c₂ := by positivity
  have hc₁_cap : C_cap * (2 * c₁) ^ 2 ≤ 1 / 8 := by
    have hne : 6 * (C_cap + 1) ≠ 0 := by positivity
    have hden : 0 < (6 * (C_cap + 1)) ^ 2 := by positivity
    have hcalc : C_cap * (2 * c₁) ^ 2 = (4 * C_cap) / (6 * (C_cap + 1)) ^ 2 := by
      dsimp [c₁]
      field_simp [hne]
      ring
    rw [hcalc, div_le_iff₀ hden]
    nlinarith [sq_nonneg C_cap]
  have hc₂_zone : C_zone * (2 * c₂) ≤ 1 / 8 := by
    have hne : 16 * (C_zone + 1) ≠ 0 := by positivity
    have hden : 0 < 16 * (C_zone + 1) := by positivity
    have hcalc : C_zone * (2 * c₂) = (2 * C_zone) / (16 * (C_zone + 1)) := by
      dsimp [c₂]
      field_simp [hne]
    rw [hcalc, div_le_iff₀ hden]
    linarith
  refine ⟨c₁ * c₂ ^ 2, min c₁ c₂, by positivity, lt_min hc₁_pos hc₂_pos, ?_⟩
  intro H A r_err hH1 hA2 hAhi hr_err h1A Θ Q N_Q θw hΘsph hΘsep hd_rich hNQ_mem hθw_inj α Good4
  have hH_pos : 0 < H := by linarith
  have hε_abs : |ε| = 1 := by rcases hε with rfl | rfl <;> simp
  have hε_sq : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> simp
  have hA_sq : A ^ 2 ≤ H := by
    calc
      A ^ 2 ≤ (H ^ ((1 : ℝ) / 2)) ^ 2 := sq_le_sq' (by linarith) hAhi
      _ = H := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hH_pos)]
        norm_num
  have hpow_half : H ^ (-(11 : ℝ) / 100) ≤ H ^ (-(11 : ℝ) / 200) :=
    Real.rpow_le_rpow_of_exponent_le hH1 (by norm_num)
  have hmin_le_c1 : min c₁ c₂ ≤ c₁ := min_le_left _ _
  have hmin_le_c2 : min c₁ c₂ ≤ c₂ := min_le_right _ _
  have hr_err_c1 : r_err ≤ c₁ * H ^ (-(11 : ℝ) / 200) := by
    calc
      r_err ≤ min c₁ c₂ * H ^ (-(11 : ℝ) / 100) := hr_err
      _ ≤ c₁ * H ^ (-(11 : ℝ) / 100) :=
        mul_le_mul_of_nonneg_right hmin_le_c1 (Real.rpow_nonneg (le_of_lt hH_pos) _)
      _ ≤ c₁ * H ^ (-(11 : ℝ) / 200) :=
        mul_le_mul_of_nonneg_left hpow_half (le_of_lt hc₁_pos)
  have h1A_c1 : 1 / A ≤ 2 * c₁ * H ^ (-(11 : ℝ) / 200) := by
    have : min c₁ c₂ * H ^ (-(11 : ℝ) / 100) ≤ c₁ * H ^ (-(11 : ℝ) / 200) := by
      calc
        min c₁ c₂ * H ^ (-(11 : ℝ) / 100) ≤ c₁ * H ^ (-(11 : ℝ) / 100) :=
          mul_le_mul_of_nonneg_right hmin_le_c1 (Real.rpow_nonneg (le_of_lt hH_pos) _)
        _ ≤ c₁ * H ^ (-(11 : ℝ) / 200) :=
          mul_le_mul_of_nonneg_left hpow_half (le_of_lt hc₁_pos)
    have hpos : 0 ≤ c₁ * H ^ (-(11 : ℝ) / 200) := by positivity
    linarith
  have hr_err_c2 : r_err ≤ c₂ * H ^ (-(11 : ℝ) / 100) :=
    le_trans hr_err (mul_le_mul_of_nonneg_right hmin_le_c2 (Real.rpow_nonneg (le_of_lt hH_pos) _))
  have h1A_c2 : 1 / A ≤ 2 * c₂ * H ^ (-(11 : ℝ) / 100) := by
    have : min c₁ c₂ * H ^ (-(11 : ℝ) / 100) ≤ c₂ * H ^ (-(11 : ℝ) / 100) :=
      mul_le_mul_of_nonneg_right hmin_le_c2 (Real.rpow_nonneg (le_of_lt hH_pos) _)
    have hpos : 0 ≤ c₂ * H ^ (-(11 : ℝ) / 100) := by positivity
    linarith
  -- Step 5a: Cap exclusion for `P₂` given `P₁ ∈ N_Q`
  have hStep2 : ∀ P₁ ∈ N_Q,
      (3 / 4 : ℝ) * (N_Q.card : ℝ) ≤
        ((N_Q.filter (fun P₂ => c₁ * H ^ (-(11 : ℝ) / 200) ≤ ‖unitDir P₂ Q - unitDir P₁ Q‖)).card : ℝ) := by
    intro P₁ hP₁
    let ω₀ : Space 3 := ε • unitDir P₁ Q
    have hω₀ : ω₀ ∈ unitSphere 3 := by
      have hne := (hNQ_mem P₁ hP₁).2.1
      simp only [unitSphere, Metric.mem_sphere, dist_zero_right, ω₀, unitDir,
        norm_smul, Real.norm_eq_abs, hε_abs, one_mul, abs_inv, abs_norm]
      exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)
    let r : ℝ := 2 * c₁ * H ^ (-(11 : ℝ) / 200)
    let Bad₂ := N_Q.filter (fun P₂ => ¬ (c₁ * H ^ (-(11 : ℝ) / 200) ≤ ‖unitDir P₂ Q - unitDir P₁ Q‖))
    have hBad_inj : Bad₂.card ≤ (Θ.filter (fun ω => ‖ω - ω₀‖ ≤ r)).card := by
      refine Finset.card_le_card_of_injOn θw ?_ ?_
      · intro P₂ hP₂
        rcases Finset.mem_filter.mp hP₂ with ⟨hP₂N, hlt⟩
        push_neg at hlt
        rcases hNQ_mem P₂ hP₂N with ⟨hθΘ, _, hθerr⟩
        refine Finset.mem_filter.mpr ⟨hθΘ, ?_⟩
        have hsplit : θw P₂ - ω₀ = (θw P₂ - ε • unitDir P₂ Q) + ε • (unitDir P₂ Q - unitDir P₁ Q) := by
          dsimp [ω₀]
          rw [smul_sub]
          abel
        calc
          ‖θw P₂ - ω₀‖ ≤ ‖θw P₂ - ε • unitDir P₂ Q‖ + ‖ε • (unitDir P₂ Q - unitDir P₁ Q)‖ := by
            rw [hsplit]; exact norm_add_le _ _
          _ ≤ r_err + c₁ * H ^ (-(11 : ℝ) / 200) := by
            rw [norm_smul, Real.norm_eq_abs, hε_abs, one_mul]
            exact add_le_add hθerr (le_of_lt hlt)
          _ ≤ r := by dsimp [r]; linarith
      · intro x hx y hy hxy
        exact hθw_inj (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hy).1 hxy
    have hcap := hC_cap A hA2 Θ hΘsph hΘsep ω₀ hω₀ r h1A_c1
    have hr2A2 : r ^ 2 * A ^ 2 ≤ (2 * c₁) ^ 2 * H ^ (1 - (11 : ℝ) / 100) := by
      have hpow : (H ^ (-(11 : ℝ) / 200)) ^ 2 * H = H ^ (1 - (11 : ℝ) / 100) := by
        have h1 : (H ^ (-(11 : ℝ) / 200)) ^ 2 = H ^ (-(11 : ℝ) / 100) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hH_pos)]
          norm_num
        rw [h1, ← Real.rpow_add_one (ne_of_gt hH_pos)]
        congr 1
        norm_num
      calc
        r ^ 2 * A ^ 2 = (2 * c₁) ^ 2 * ((H ^ (-(11 : ℝ) / 200)) ^ 2 * A ^ 2) := by
          dsimp [r]; ring
        _ ≤ (2 * c₁) ^ 2 * ((H ^ (-(11 : ℝ) / 200)) ^ 2 * H) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hA_sq (sq_nonneg _))
            (sq_nonneg _)
        _ = (2 * c₁) ^ 2 * H ^ (1 - (11 : ℝ) / 100) := by rw [hpow]
    have hBad_le : (Bad₂.card : ℝ) ≤ (1 / 4 : ℝ) * (N_Q.card : ℝ) := by
      have h1 : (Bad₂.card : ℝ) ≤ C_cap * r ^ 2 * A ^ 2 :=
        le_trans (by exact_mod_cast hBad_inj) hcap
      have h2 : C_cap * r ^ 2 * A ^ 2 ≤ C_cap * ((2 * c₁) ^ 2 * H ^ (1 - (11 : ℝ) / 100)) := by
        calc
          C_cap * r ^ 2 * A ^ 2 = C_cap * (r ^ 2 * A ^ 2) := by ring
          _ ≤ C_cap * ((2 * c₁) ^ 2 * H ^ (1 - (11 : ℝ) / 100)) :=
            mul_le_mul_of_nonneg_left hr2A2 (le_of_lt hC_cap_pos)
      have h3 : (C_cap * (2 * c₁) ^ 2) * H ^ (1 - (11 : ℝ) / 100) ≤
          (1 / 8 : ℝ) * H ^ (1 - (11 : ℝ) / 100) :=
        mul_le_mul_of_nonneg_right hc₁_cap (Real.rpow_nonneg (le_of_lt hH_pos) _)
      linarith
    have hpart : (N_Q.filter (fun P₂ => c₁ * H ^ (-(11 : ℝ) / 200) ≤ ‖unitDir P₂ Q - unitDir P₁ Q‖)).card +
        Bad₂.card = N_Q.card :=
      Finset.card_filter_add_card_filter_not _
    have hpart_real : ((N_Q.filter (fun P₂ => c₁ * H ^ (-(11 : ℝ) / 200) ≤ ‖unitDir P₂ Q - unitDir P₁ Q‖)).card : ℝ) +
        (Bad₂.card : ℝ) = (N_Q.card : ℝ) := by
      exact_mod_cast hpart
    linarith
  -- Step 5b: Unified spherical-zone exclusion for `P₃` and `P₄`
  have hZoneStep : ∀ (n : Space 3) (s : ℝ), ‖n‖ = 1 →
      (3 / 4 : ℝ) * (N_Q.card : ℝ) ≤
        ((N_Q.filter (fun P => c₂ * H ^ (-(11 : ℝ) / 100) ≤ |inner ℝ (unitDir P Q) n - s|)).card : ℝ) := by
    intro n s hn
    let w : ℝ := 2 * c₂ * H ^ (-(11 : ℝ) / 100)
    let c_off : ℝ := ε * s
    let Bad := N_Q.filter (fun P => ¬ (c₂ * H ^ (-(11 : ℝ) / 100) ≤ |inner ℝ (unitDir P Q) n - s|))
    have hBad_inj : Bad.card ≤ (Θ.filter (fun ω => |inner ℝ ω n - c_off| ≤ w)).card := by
      refine Finset.card_le_card_of_injOn θw ?_ ?_
      · intro P hP
        rcases Finset.mem_filter.mp hP with ⟨hPN, hlt⟩
        push_neg at hlt
        rcases hNQ_mem P hPN with ⟨hθΘ, _, hθerr⟩
        refine Finset.mem_filter.mpr ⟨hθΘ, ?_⟩
        have hid : inner ℝ (θw P) n - c_off =
            inner ℝ (θw P - ε • unitDir P Q) n + ε * (inner ℝ (unitDir P Q) n - s) := by
          dsimp [c_off]
          rw [inner_sub_left, inner_smul_left]
          simp only [conj_trivial]
          ring
        have hcs : |inner ℝ (θw P - ε • unitDir P Q) n| ≤ r_err := by
          calc
            |inner ℝ (θw P - ε • unitDir P Q) n| ≤ ‖θw P - ε • unitDir P Q‖ * ‖n‖ :=
              abs_real_inner_le_norm _ _
            _ = ‖θw P - ε • unitDir P Q‖ := by rw [hn, mul_one]
            _ ≤ r_err := hθerr
        calc
          |inner ℝ (θw P) n - c_off|
            ≤ |inner ℝ (θw P - ε • unitDir P Q) n| + |ε * (inner ℝ (unitDir P Q) n - s)| := by
              rw [hid]; exact abs_add_le _ _
          _ ≤ r_err + c₂ * H ^ (-(11 : ℝ) / 100) := by
            rw [abs_mul, hε_abs, one_mul]
            exact add_le_add hcs (le_of_lt hlt)
          _ ≤ w := by dsimp [w]; linarith
      · intro x hx y hy hxy
        exact hθw_inj (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hy).1 hxy
    have hzone := hC_zone A hA2 Θ hΘsph hΘsep n hn c_off w h1A_c2
    have hwA2 : w * A ^ 2 ≤ (2 * c₂) * H ^ (1 - (11 : ℝ) / 100) := by
      have hpow : H ^ (-(11 : ℝ) / 100) * H = H ^ (1 - (11 : ℝ) / 100) := by
        rw [← Real.rpow_add_one (ne_of_gt hH_pos)]
        congr 1
        norm_num
      calc
        w * A ^ 2 = (2 * c₂) * (H ^ (-(11 : ℝ) / 100) * A ^ 2) := by dsimp [w]; ring
        _ ≤ (2 * c₂) * (H ^ (-(11 : ℝ) / 100) * H) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hA_sq (Real.rpow_nonneg (le_of_lt hH_pos) _))
            (by positivity)
        _ = (2 * c₂) * H ^ (1 - (11 : ℝ) / 100) := by rw [hpow]
    have hBad_le : (Bad.card : ℝ) ≤ (1 / 4 : ℝ) * (N_Q.card : ℝ) := by
      have h1 : (Bad.card : ℝ) ≤ C_zone * w * A ^ 2 :=
        le_trans (by exact_mod_cast hBad_inj) hzone
      have h2 : C_zone * w * A ^ 2 ≤ C_zone * ((2 * c₂) * H ^ (1 - (11 : ℝ) / 100)) := by
        calc
          C_zone * w * A ^ 2 = C_zone * (w * A ^ 2) := by ring
          _ ≤ C_zone * ((2 * c₂) * H ^ (1 - (11 : ℝ) / 100)) :=
            mul_le_mul_of_nonneg_left hwA2 (le_of_lt hC_zone_pos)
      have h3 : (C_zone * (2 * c₂)) * H ^ (1 - (11 : ℝ) / 100) ≤
          (1 / 8 : ℝ) * H ^ (1 - (11 : ℝ) / 100) :=
        mul_le_mul_of_nonneg_right hc₂_zone (Real.rpow_nonneg (le_of_lt hH_pos) _)
      linarith
    have hpart : (N_Q.filter (fun P => c₂ * H ^ (-(11 : ℝ) / 100) ≤ |inner ℝ (unitDir P Q) n - s|)).card +
        Bad.card = N_Q.card :=
      Finset.card_filter_add_card_filter_not _
    have hpart_real : ((N_Q.filter (fun P => c₂ * H ^ (-(11 : ℝ) / 100) ≤ |inner ℝ (unitDir P Q) n - s|)).card : ℝ) +
        (Bad.card : ℝ) = (N_Q.card : ℝ) := by
      exact_mod_cast hpart
    linarith
  -- Step 5c: Build nested filtered subsets `S₂, S₃, S₄` and sum their sizes
  choose n₁₂ hn₁₂ using fun P₁ P₂ : Param 3 =>
    exists_unit_orth_two (unitDir P₁ Q) (unitDir P₂ Q)
  let v₁₂₃ : Param 3 → Param 3 → Param 3 → Space 3 := fun P₁ P₂ P₃ =>
    cross3 (unitDir P₂ Q - unitDir P₁ Q) (unitDir P₃ Q - unitDir P₁ Q)
  let n₁₂₃ : Param 3 → Param 3 → Param 3 → Space 3 := fun P₁ P₂ P₃ =>
    ‖v₁₂₃ P₁ P₂ P₃‖⁻¹ • v₁₂₃ P₁ P₂ P₃
  let S₂ := (N_Q ×ˢ N_Q).filter (fun p =>
    c₁ * H ^ (-(11 : ℝ) / 200) ≤ ‖unitDir p.2 Q - unitDir p.1 Q‖)
  let S₃ := (S₂ ×ˢ N_Q).filter (fun p =>
    c₂ * H ^ (-(11 : ℝ) / 100) ≤ |inner ℝ (unitDir p.2 Q) (n₁₂ p.1.1 p.1.2) - 0|)
  let S₄ := (S₃ ×ˢ N_Q).filter (fun p =>
    c₂ * H ^ (-(11 : ℝ) / 100) ≤
      |inner ℝ (unitDir p.2 Q) (n₁₂₃ p.1.1.1 p.1.1.2 p.1.2) -
        inner ℝ (unitDir p.1.1.1 Q) (n₁₂₃ p.1.1.1 p.1.1.2 p.1.2)|)
  have hS₂_card : (3 / 4 : ℝ) * (N_Q.card : ℝ) ^ 2 ≤ (S₂.card : ℝ) := by
    have hc : (S₂.card : ℝ) = ∑ P₁ ∈ N_Q,
        ((N_Q.filter (fun P₂ => c₁ * H ^ (-(11 : ℝ) / 200) ≤ ‖unitDir P₂ Q - unitDir P₁ Q‖)).card : ℝ) := by
      have h1 := card_filter_product N_Q N_Q
        (fun p => c₁ * H ^ (-(11 : ℝ) / 200) ≤ ‖unitDir p.2 Q - unitDir p.1 Q‖)
      rw [show S₂.card = _ from h1, Nat.cast_sum]
    rw [hc]
    calc
      (3 / 4 : ℝ) * (N_Q.card : ℝ) ^ 2 = ∑ _P₁ ∈ N_Q, (3 / 4 : ℝ) * (N_Q.card : ℝ) := by
        simp [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ P₁ ∈ N_Q,
          ((N_Q.filter (fun P₂ => c₁ * H ^ (-(11 : ℝ) / 200) ≤ ‖unitDir P₂ Q - unitDir P₁ Q‖)).card : ℝ) :=
        Finset.sum_le_sum hStep2
  have hS₃_card : (9 / 16 : ℝ) * (N_Q.card : ℝ) ^ 3 ≤ (S₃.card : ℝ) := by
    have hc : (S₃.card : ℝ) = ∑ p ∈ S₂,
        ((N_Q.filter (fun P₃ => c₂ * H ^ (-(11 : ℝ) / 100) ≤
          |inner ℝ (unitDir P₃ Q) (n₁₂ p.1 p.2) - 0|)).card : ℝ) := by
      have h1 := card_filter_product S₂ N_Q
        (fun p => c₂ * H ^ (-(11 : ℝ) / 100) ≤ |inner ℝ (unitDir p.2 Q) (n₁₂ p.1.1 p.1.2) - 0|)
      rw [show S₃.card = _ from h1, Nat.cast_sum]
    rw [hc]
    have hsum : (S₂.card : ℝ) * ((3 / 4 : ℝ) * (N_Q.card : ℝ)) ≤
        ∑ p ∈ S₂, ((N_Q.filter (fun P₃ => c₂ * H ^ (-(11 : ℝ) / 100) ≤
          |inner ℝ (unitDir P₃ Q) (n₁₂ p.1 p.2) - 0|)).card : ℝ) := by
      calc
        (S₂.card : ℝ) * ((3 / 4 : ℝ) * (N_Q.card : ℝ))
          = ∑ _p ∈ S₂, (3 / 4 : ℝ) * (N_Q.card : ℝ) := by
            simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ p ∈ S₂, ((N_Q.filter (fun P₃ => c₂ * H ^ (-(11 : ℝ) / 100) ≤
            |inner ℝ (unitDir P₃ Q) (n₁₂ p.1 p.2) - 0|)).card : ℝ) :=
          Finset.sum_le_sum fun p _ => hZoneStep (n₁₂ p.1 p.2) 0 (hn₁₂ p.1 p.2).1
    have hmul : (3 / 4 : ℝ) * (N_Q.card : ℝ) ^ 2 * ((3 / 4 : ℝ) * (N_Q.card : ℝ)) ≤
        (S₂.card : ℝ) * ((3 / 4 : ℝ) * (N_Q.card : ℝ)) :=
      mul_le_mul_of_nonneg_right hS₂_card (by positivity)
    linarith
  have hv₁₂₃_lower : ∀ p ∈ S₃,
      c₁ * c₂ * H ^ (-(33 : ℝ) / 200) ≤ ‖v₁₂₃ p.1.1 p.1.2 p.2‖ := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hp2, h3⟩
    rcases Finset.mem_product.mp hp2 with ⟨hpS2, _⟩
    have h2 := (Finset.mem_filter.mp hpS2).2
    rcases hn₁₂ p.1.1 p.1.2 with ⟨hn_norm, horth1, horth2⟩
    have horth_diff : inner ℝ (unitDir p.1.2 Q - unitDir p.1.1 Q) (n₁₂ p.1.1 p.1.2) = 0 := by
      rw [inner_sub_left, horth2, horth1, sub_zero]
    have hinner_diff : inner ℝ (unitDir p.2 Q - unitDir p.1.1 Q) (n₁₂ p.1.1 p.1.2) =
        inner ℝ (unitDir p.2 Q) (n₁₂ p.1.1 p.1.2) - 0 := by
      rw [inner_sub_left, horth1]
    have hcross := norm_cross3_ge_of_orth
      (unitDir p.1.2 Q - unitDir p.1.1 Q) (unitDir p.2 Q - unitDir p.1.1 Q)
      (n₁₂ p.1.1 p.1.2) hn_norm horth_diff
    rw [hinner_diff] at hcross
    have hpow : H ^ (-(11 : ℝ) / 200) * H ^ (-(11 : ℝ) / 100) = H ^ (-(33 : ℝ) / 200) := by
      rw [← Real.rpow_add hH_pos]
      norm_num
    calc
      c₁ * c₂ * H ^ (-(33 : ℝ) / 200)
        = (c₁ * H ^ (-(11 : ℝ) / 200)) * (c₂ * H ^ (-(11 : ℝ) / 100)) := by
          rw [← hpow]; ring
      _ ≤ ‖unitDir p.1.2 Q - unitDir p.1.1 Q‖ *
          |inner ℝ (unitDir p.2 Q) (n₁₂ p.1.1 p.1.2) - 0| :=
        mul_le_mul h2 h3 (by positivity) (norm_nonneg _)
      _ ≤ ‖v₁₂₃ p.1.1 p.1.2 p.2‖ := hcross
  have hS₄_card : (27 / 64 : ℝ) * (N_Q.card : ℝ) ^ 4 ≤ (S₄.card : ℝ) := by
    have hc : (S₄.card : ℝ) = ∑ p ∈ S₃,
        ((N_Q.filter (fun P₄ => c₂ * H ^ (-(11 : ℝ) / 100) ≤
          |inner ℝ (unitDir P₄ Q) (n₁₂₃ p.1.1 p.1.2 p.2) -
            inner ℝ (unitDir p.1.1 Q) (n₁₂₃ p.1.1 p.1.2 p.2)|)).card : ℝ) := by
      have h1 := card_filter_product S₃ N_Q
        (fun p => c₂ * H ^ (-(11 : ℝ) / 100) ≤
          |inner ℝ (unitDir p.2 Q) (n₁₂₃ p.1.1.1 p.1.1.2 p.1.2) -
            inner ℝ (unitDir p.1.1.1 Q) (n₁₂₃ p.1.1.1 p.1.1.2 p.1.2)|)
      rw [show S₄.card = _ from h1, Nat.cast_sum]
    rw [hc]
    have hsum : (S₃.card : ℝ) * ((3 / 4 : ℝ) * (N_Q.card : ℝ)) ≤
        ∑ p ∈ S₃, ((N_Q.filter (fun P₄ => c₂ * H ^ (-(11 : ℝ) / 100) ≤
          |inner ℝ (unitDir P₄ Q) (n₁₂₃ p.1.1 p.1.2 p.2) -
            inner ℝ (unitDir p.1.1 Q) (n₁₂₃ p.1.1 p.1.2 p.2)|)).card : ℝ) := by
      calc
        (S₃.card : ℝ) * ((3 / 4 : ℝ) * (N_Q.card : ℝ))
          = ∑ _p ∈ S₃, (3 / 4 : ℝ) * (N_Q.card : ℝ) := by
            simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ p ∈ S₃, ((N_Q.filter (fun P₄ => c₂ * H ^ (-(11 : ℝ) / 100) ≤
            |inner ℝ (unitDir P₄ Q) (n₁₂₃ p.1.1 p.1.2 p.2) -
              inner ℝ (unitDir p.1.1 Q) (n₁₂₃ p.1.1 p.1.2 p.2)|)).card : ℝ) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hv_pos : 0 < ‖v₁₂₃ p.1.1 p.1.2 p.2‖ :=
            lt_of_lt_of_le (by positivity) (hv₁₂₃_lower p hp)
          have hn123 : ‖n₁₂₃ p.1.1 p.1.2 p.2‖ = 1 := by
            simp only [n₁₂₃, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm]
            exact inv_mul_cancel₀ (ne_of_gt hv_pos)
          exact hZoneStep (n₁₂₃ p.1.1 p.1.2 p.2)
            (inner ℝ (unitDir p.1.1 Q) (n₁₂₃ p.1.1 p.1.2 p.2)) hn123
    have hmul : (9 / 16 : ℝ) * (N_Q.card : ℝ) ^ 3 * ((3 / 4 : ℝ) * (N_Q.card : ℝ)) ≤
        (S₃.card : ℝ) * ((3 / 4 : ℝ) * (N_Q.card : ℝ)) :=
      mul_le_mul_of_nonneg_right hS₃_card (by positivity)
    linarith
  -- Step 5d: `S₄ ⊆ Good4` via the exact 4×4 determinant identity
  have hS₄_sub : S₄ ⊆ Good4 := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hp_prod4, h4⟩
    rcases Finset.mem_product.mp hp_prod4 with ⟨hpS3, hp4N⟩
    rcases Finset.mem_filter.mp hpS3 with ⟨hp_prod3, _⟩
    rcases Finset.mem_product.mp hp_prod3 with ⟨hpS2, hp3N⟩
    have hp_prod2 := (Finset.mem_filter.mp hpS2).1
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_product.mpr ⟨hp_prod2, hp3N⟩, hp4N⟩, ?_⟩
    have hdet := abs_det_four_dir_eq
      (fun i : Fin 4 => unitDir (![p.1.1.1, p.1.1.2, p.1.2, p.2] i) Q)
    change |(dir4Matrix Q ![p.1.1.1, p.1.1.2, p.1.2, p.2]).det| =
      |inner ℝ (v₁₂₃ p.1.1.1 p.1.1.2 p.1.2) (unitDir p.2 Q - unitDir p.1.1.1 Q)| at hdet
    rw [hdet]
    have hv_lo := hv₁₂₃_lower p.1 hpS3
    have hv_pos : 0 < ‖v₁₂₃ p.1.1.1 p.1.1.2 p.1.2‖ :=
      lt_of_lt_of_le (by positivity) hv_lo
    have hv_eq : v₁₂₃ p.1.1.1 p.1.1.2 p.1.2 =
        ‖v₁₂₃ p.1.1.1 p.1.1.2 p.1.2‖ • n₁₂₃ p.1.1.1 p.1.1.2 p.1.2 := by
      dsimp [n₁₂₃]
      rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hv_pos), one_smul]
    have hinner_eq : |inner ℝ (v₁₂₃ p.1.1.1 p.1.1.2 p.1.2) (unitDir p.2 Q - unitDir p.1.1.1 Q)| =
        ‖v₁₂₃ p.1.1.1 p.1.1.2 p.1.2‖ *
          |inner ℝ (unitDir p.2 Q) (n₁₂₃ p.1.1.1 p.1.1.2 p.1.2) -
            inner ℝ (unitDir p.1.1.1 Q) (n₁₂₃ p.1.1.1 p.1.1.2 p.1.2)| := by
      conv_lhs => rw [hv_eq]
      rw [real_inner_comm, inner_smul_right, abs_mul, abs_of_pos hv_pos,
        inner_sub_left]
    rw [hinner_eq]
    have hpow : H ^ (-(33 : ℝ) / 200) * H ^ (-(11 : ℝ) / 100) = H ^ (-(5 : ℝ) * α / 2) := by
      rw [← Real.rpow_add hH_pos]
      congr 1
      dsimp [α]
      norm_num
    calc
      c₁ * c₂ ^ 2 * H ^ (-(5 : ℝ) * α / 2)
        = (c₁ * c₂ * H ^ (-(33 : ℝ) / 200)) * (c₂ * H ^ (-(11 : ℝ) / 100)) := by
          rw [← hpow]; ring
      _ ≤ ‖v₁₂₃ p.1.1.1 p.1.1.2 p.1.2‖ *
          |inner ℝ (unitDir p.2 Q) (n₁₂₃ p.1.1.1 p.1.1.2 p.1.2) -
            inner ℝ (unitDir p.1.1.1 Q) (n₁₂₃ p.1.1.1 p.1.1.2 p.1.2)| :=
        mul_le_mul hv_lo h4 (by positivity) (le_of_lt hv_pos)
  exact le_trans hS₄_card (by exact_mod_cast Finset.card_le_card hS₄_sub)

private lemma good_witnesses_per_quadruple
    (C₀ C₁ c₀ : ℝ) (hC₀ : 1 ≤ C₀) (hC₁ : 1 ≤ C₁) (hc₀ : 0 < c₀)
    (ε : ℝ) (hε : ε = 1 ∨ ε = -1) :
    ∃ H₁ C_wit : ℝ, 2 ≤ H₁ ∧ 0 < C_wit ∧
      ∀ (H η₀ γ κ : ℝ),
        H₁ ≤ H →
        0 < η₀ → η₀ ≤ 1 / 100000 →
        0 < γ → γ ≤ 1 / 100000 →
        0 < κ → κ ≤ 1 / 100000 →
        ∀ (Y : Finset (Param 3)),
          (∀ Q ∈ Y, Q ∈ paramBall 0 (C₀ * H)) →
          FrostmanBallBound (H ^ η₀) H Y →
          ∀ (P₁ P₂ P₃ P₄ : Param 3),
            P₁ ∈ paramBall 0 (C₀ * H) →
            P₂ ∈ paramBall 0 (C₀ * H) →
            P₃ ∈ paramBall 0 (C₀ * H) →
            P₄ ∈ paramBall 0 (C₀ * H) →
            let α : ℝ := 11 / 100
            let δ : ℝ := 4 * κ + 4 * γ
            let Y_good := Y.filter (fun Q =>
              (∀ i : Fin 4,
                let Pi := (![P₁, P₂, P₃, P₄] : Fin 4 → Param 3) i
                (1 / 2 : ℝ) * H ^ (1 - 4 * γ) ≤ ‖Pi.1 - Q.1‖ ∧
                ‖Pi.1 - Q.1‖ ≤ 4 * C₀ * H ∧
                |(Pi.2 - Q.2) + ε * ‖Pi.1 - Q.1‖| ≤ 3 * C₁ ^ 2 * H ^ δ) ∧
              c₀ * H ^ (-(5 : ℝ) * α / 2) ≤ |(dir4Matrix Q ![P₁, P₂, P₃, P₄]).det|)
            (Y_good.card : ℝ) ≤ C_wit * H ^ (η₀ + δ + 32 * γ + 5 * α) := by
  obtain ⟨H₀, C_ball, hH₀2, hC_ball_pos, hLem51⟩ :=
    lem_5_1_four_light_cone C₀ (3 * C₁ ^ 2) c₀ hC₀ (by nlinarith) hc₀
  refine ⟨max H₀ ((C_ball + 2) ^ ((5 : ℝ) / 2)), 2 * (C_ball + 1),
    le_trans hH₀2 (le_max_left _ _), by positivity, ?_⟩
  intro H η₀ γ κ hH₁ hη0 hη1 hγ0 hγ1 hκ0 hκ1 Y hYball hFrost
    P₁ P₂ P₃ P₄ hP₁ hP₂ hP₃ hP₄ α δ Y_good
  have hH₀ : H₀ ≤ H := le_trans (le_max_left _ _) hH₁
  have hHC : (C_ball + 2) ^ ((5 : ℝ) / 2) ≤ H := le_trans (le_max_right _ _) hH₁
  have hH_pos : 0 < H := lt_of_lt_of_le (by norm_num) (le_trans hH₀2 hH₀)
  have hH_ge1 : 1 ≤ H := by linarith [le_trans hH₀2 hH₀]
  by_cases hne : Y_good.Nonempty
  · rcases hne with ⟨Q₀, hQ₀⟩
    rcases Finset.mem_filter.mp hQ₀ with ⟨hQ₀Y, hQ₀_cone, hQ₀_det⟩
    have hδ_pos : 0 < δ := by dsimp [δ]; linarith
    have hα_pos : 0 < α := by dsimp [α]; norm_num
    have hmargin : δ + 16 * γ + 5 * α / 2 ≤ 2 / 5 := by dsimp [α, δ]; linarith
    have hP_ball : ∀ i : Fin 4, (![P₁, P₂, P₃, P₄] : Fin 4 → Param 3) i ∈ paramBall 0 (C₀ * H) := by
      intro i
      fin_cases i
      · exact hP₁
      · exact hP₂
      · exact hP₃
      · exact hP₄
    obtain ⟨u₀, hu₀⟩ := hLem51 H γ δ α hH₀ hγ0 hδ_pos hα_pos hmargin
      ![P₁, P₂, P₃, P₄] Q₀ ε hε hP_ball (hYball Q₀ hQ₀Y) hQ₀_cone hQ₀_det
    let R_ball : ℝ := C_ball * H ^ (δ + 32 * γ + 5 * α)
    let h_rad : ℝ := R_ball + 1
    have hR_pos : 0 < R_ball := by positivity
    have hrad_ge1 : 1 ≤ h_rad := by dsimp [h_rad]; linarith
    have h1_le_pow : 1 ≤ H ^ (δ + 32 * γ + 5 * α) :=
      Real.one_le_rpow hH_ge1 (by dsimp [α, δ]; linarith)
    have hrad_upper1 : h_rad ≤ (C_ball + 1) * H ^ (δ + 32 * γ + 5 * α) := by
      dsimp [h_rad, R_ball]; linarith
    have hrad_le_H : h_rad ≤ H := by
      have hexp : δ + 32 * γ + 5 * α ≤ (3 : ℝ) / 5 := by dsimp [α, δ]; linarith
      have hp1 : H ^ (δ + 32 * γ + 5 * α) ≤ H ^ ((3 : ℝ) / 5) :=
        Real.rpow_le_rpow_of_exponent_le hH_ge1 hexp
      have hp2 : C_ball + 1 ≤ H ^ ((2 : ℝ) / 5) := by
        have h1 : ((C_ball + 2) ^ ((5 : ℝ) / 2)) ^ ((2 : ℝ) / 5) ≤ H ^ ((2 : ℝ) / 5) :=
          Real.rpow_le_rpow (by positivity) hHC (by norm_num)
        have h2 : ((C_ball + 2) ^ ((5 : ℝ) / 2)) ^ ((2 : ℝ) / 5) = C_ball + 2 := by
          rw [← Real.rpow_mul (by positivity)]
          norm_num
        linarith
      calc
        h_rad ≤ (C_ball + 1) * H ^ (δ + 32 * γ + 5 * α) := hrad_upper1
        _ ≤ H ^ ((2 : ℝ) / 5) * H ^ ((3 : ℝ) / 5) :=
          mul_le_mul hp2 hp1 (Real.rpow_nonneg (le_of_lt hH_pos) _)
            (Real.rpow_nonneg (le_of_lt hH_pos) _)
        _ = H := by
          rw [← Real.rpow_add hH_pos]
          norm_num
    let x₂ : Param 3 := Q₀ + (2 / lorentzQ u₀) • u₀
    let B₁ := Y.filter (fun P => euclidParamNorm (P - Q₀) < h_rad)
    let B₂ := Y.filter (fun P => euclidParamNorm (P - x₂) < h_rad)
    have hsub : Y_good ⊆ B₁ ∪ B₂ := by
      intro Q' hQ'
      rcases Finset.mem_filter.mp hQ' with ⟨hQ'Y, hQ'_cone, _⟩
      have hloc := hu₀ Q' (hYball Q' hQ'Y) (fun i => (hQ'_cone i).2.2)
      rcases hloc with h1 | ⟨_, h2⟩
      · apply Finset.mem_union_left
        refine Finset.mem_filter.mpr ⟨hQ'Y, ?_⟩
        change euclidParamNorm (Q' - Q₀) < C_ball * H ^ (δ + 32 * γ + 5 * α) + 1
        have h1' : euclidParamNorm (Q' - Q₀) ≤ C_ball * H ^ (δ + 32 * γ + 5 * α) := h1
        linarith
      · apply Finset.mem_union_right
        refine Finset.mem_filter.mpr ⟨hQ'Y, ?_⟩
        change euclidParamNorm (Q' - (Q₀ + (2 / lorentzQ u₀) • u₀)) <
          C_ball * H ^ (δ + 32 * γ + 5 * α) + 1
        have h2' : euclidParamNorm (Q' - (Q₀ + (2 / lorentzQ u₀) • u₀)) ≤
          C_ball * H ^ (δ + 32 * γ + 5 * α) := h2
        linarith
    have hcard_nat : Y_good.card ≤ B₁.card + B₂.card :=
      le_trans (Finset.card_le_card hsub) (Finset.card_union_le B₁ B₂)
    have hB1 : (B₁.card : ℝ) ≤ H ^ η₀ * h_rad := hFrost Q₀ h_rad hrad_ge1 hrad_le_H
    have hB2 : (B₂.card : ℝ) ≤ H ^ η₀ * h_rad := hFrost x₂ h_rad hrad_ge1 hrad_le_H
    calc
      (Y_good.card : ℝ) ≤ (B₁.card : ℝ) + (B₂.card : ℝ) := by exact_mod_cast hcard_nat
      _ ≤ H ^ η₀ * h_rad + H ^ η₀ * h_rad := add_le_add hB1 hB2
      _ = 2 * H ^ η₀ * h_rad := by ring
      _ ≤ 2 * H ^ η₀ * ((C_ball + 1) * H ^ (δ + 32 * γ + 5 * α)) :=
        mul_le_mul_of_nonneg_left hrad_upper1 (by positivity)
      _ = 2 * (C_ball + 1) * (H ^ η₀ * H ^ (δ + 32 * γ + 5 * α)) := by ring
      _ = 2 * (C_ball + 1) * H ^ (η₀ + δ + 32 * γ + 5 * α) := by
        rw [← Real.rpow_add hH_pos]
        congr 2
        ring
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne]
    simp only [Finset.card_empty, Nat.cast_zero]
    positivity

/-! ### Single-Sign Matching Bound (Steps 3-6 of Section 5.1) -/

private lemma matching_sign_piece_bound
    (C₀ C₁ c_sep : ℝ) (hC₀ : 1 ≤ C₀) (hC₁ : 1 ≤ C₁) (hcsep : 0 < c_sep)
    (ε : ℝ) (hε : ε = 1 ∨ ε = -1) :
    ∃ C_piece : ℝ, 0 < C_piece ∧
      ∀ (H N A η₀ γ κ τ : ℝ),
        2 ≤ H →
        0 < η₀ → η₀ ≤ 1 / 100000 →
        0 < γ → γ ≤ 1 / 100000 →
        0 < κ → κ ≤ 1 / 100000 →
        0 ≤ τ → τ ≤ 1 / 100000 →
        H ^ ((1 - τ) / 2) ≤ A → A ≤ H ^ ((1 : ℝ) / 2) →
        0 ≤ N → N ≤ H ^ (1 + η₀) →
        ∀ (X Y : Finset (Param 3)) (Θ : Finset (Space 3))
          (M_ε : Finset ((Param 3 × Space 3) × (Param 3 × Space 3))),
          (∀ P ∈ X, P ∈ paramBall 0 (C₀ * H)) →
          (∀ Q ∈ Y, Q ∈ paramBall 0 (C₀ * H)) →
          (X.card : ℝ) ≤ N →
          (Y.card : ℝ) ≤ N →
          FrostmanBallBound (H ^ η₀) H Y →
          (∀ θ ∈ Θ, θ ∈ unitSphere 3) →
          IsSeparated (c_sep / A) Θ →
          IsDirectionMatching X Y Θ M_ε →
          (∀ e ∈ M_ε,
            let v := e.1.1.1 - e.2.1.1
            let t := e.1.1.2 - e.2.1.2
            let δ := 4 * κ + 4 * γ
            (1 / 2 : ℝ) * H ^ (1 - 4 * γ) ≤ ‖v‖ ∧
            ‖v‖ ≤ 4 * C₀ * H ∧
            |t + ε * ‖v‖| ≤ 3 * C₁ ^ 2 * H ^ δ ∧
            ‖e.1.2 - ε • (‖v‖⁻¹ • v)‖ ≤ 3 * C₁ * H ^ (-(1 : ℝ) / 2 + 2 * κ + 4 * γ)) →
          (M_ε.card : ℝ) ≤ C_piece * N * H ^ ((9 : ℝ) / 10) := by
  obtain ⟨C_prune, hC_prune_pos, hPrune⟩ :=
    pruning_simple_bipartite C₁ c_sep hC₁ hcsep ε hε
  obtain ⟨c₀, c_min, hc₀_pos, hc_min_pos, hGreedy⟩ :=
    greedy_four_tuples_per_Q c_sep hcsep ε hε
  obtain ⟨H₁, C_wit, hH₁_ge2, hC_wit_pos, hWit⟩ :=
    good_witnesses_per_quadruple C₀ C₁ c₀ hC₀ hC₁ hc₀_pos ε hε
  let H_thresh : ℝ :=
    max (max 16 H₁) (max (((3 * C₁) / c_min) ^ (5 : ℝ)) ((40 * C_wit) ^ (250 : ℝ)))
  have hHt2 : 2 ≤ H_thresh :=
    le_trans (by norm_num : (2 : ℝ) ≤ 16) (le_trans (le_max_left 16 H₁) (le_max_left _ _))
  obtain ⟨C_small, hC_small_pos, hSmall⟩ :=
    small_H_matching_bound c_sep hcsep H_thresh hHt2
  refine ⟨max C_small C_prune, lt_max_of_lt_left hC_small_pos, ?_⟩
  intro H N A η₀ γ κ τ hH2 hη0 hη1 hγ0 hγ1 hκ0 hκ1 hτ0 hτ1 hAlo hAhi hN0 hNhi
    X Y Θ M_ε hXball hYball hXcard hYcard hFrost hΘsph hΘsep hMmatch hMgeom
  have hH_pos : 0 < H := by linarith
  have hH_ge1 : 1 ≤ H := by linarith
  by_cases hH_case : H ≤ H_thresh
  · have hApos : 0 < A := lt_of_lt_of_le (Real.rpow_pos_of_pos hH_pos _) hAlo
    have h1 := hSmall H N A hH2 hH_case hApos hAhi hN0 X Y Θ M_ε hXcard hΘsph hΘsep hMmatch
    calc
      (M_ε.card : ℝ) ≤ C_small * N * H ^ ((9 : ℝ) / 10) := h1
      _ ≤ max C_small C_prune * N * H ^ ((9 : ℝ) / 10) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_left _ _) hN0)
          (Real.rpow_nonneg (le_of_lt hH_pos) _)
  · push_neg at hH_case
    have hH16 : 16 ≤ H := le_trans (le_trans (le_max_left 16 H₁) (le_max_left _ _)) (le_of_lt hH_case)
    have hHH1 : H₁ ≤ H := le_trans (le_trans (le_max_right 16 H₁) (le_max_left _ _)) (le_of_lt hH_case)
    have hHcmin : ((3 * C₁) / c_min) ^ (5 : ℝ) ≤ H :=
      le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_of_lt hH_case)
    have hHwit : (40 * C_wit) ^ (250 : ℝ) ≤ H :=
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_of_lt hH_case)
    have hA_ge_pow : H ^ ((2 : ℝ) / 5) ≤ A :=
      le_trans (Real.rpow_le_rpow_of_exponent_le hH_ge1 (by linarith)) hAlo
    have hA2 : 2 ≤ A := by
      have h16_4 : (2 : ℝ) ≤ 16 ^ ((1 : ℝ) / 4) := by
        have h16eq : (16 : ℝ) = (2 : ℝ) ^ ((4 : ℕ) : ℝ) := by rw [Real.rpow_natCast]; norm_num
        rw [h16eq, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num
      have hH4 : 16 ^ ((1 : ℝ) / 4) ≤ H ^ ((1 : ℝ) / 4) :=
        Real.rpow_le_rpow (by norm_num) hH16 (by norm_num)
      have hH25 : H ^ ((1 : ℝ) / 4) ≤ H ^ ((2 : ℝ) / 5) :=
        Real.rpow_le_rpow_of_exponent_le hH_ge1 (by norm_num)
      linarith
    obtain ⟨M', θ_wit, hM'_sub, hM_prune, hwit_mem, hwit_inj⟩ :=
      hPrune H A γ κ hH16 hA2 hAhi hγ0 hκ0 X Y Θ M_ε hΘsph hΘsep hMmatch
        (fun e he => ⟨(hMgeom e he).1, (hMgeom e he).2.2.2⟩)
    let α : ℝ := 11 / 100
    let δ : ℝ := 4 * κ + 4 * γ
    -- Core claim: `(M'.card : ℝ) ≤ N * H ^ (1 - α)`
    have hM'_bound : (M'.card : ℝ) ≤ N * H ^ (1 - α) := by
      by_contra hcontra
      push_neg at hcontra
      have hM'_pos : 0 < (M'.card : ℝ) :=
        lt_of_le_of_lt (by positivity) hcontra
      have hN_pos : 0 < N := by
        by_contra hNle
        push_neg at hNle
        have hN_zero : N = 0 := le_antisymm hNle hN0
        have hX_zero : X.card = 0 := by
          have : (X.card : ℝ) ≤ 0 := by linarith
          exact Nat.eq_zero_of_le_zero (by exact_mod_cast this)
        have hM'_zero : M'.card = 0 := by
          have h1 : M'.card ≤ (X ×ˢ Y).card := Finset.card_le_card hM'_sub
          rw [Finset.card_product, hX_zero, zero_mul] at h1
          exact Nat.eq_zero_of_le_zero h1
        rw [hM'_zero, Nat.cast_zero] at hM'_pos
        exact lt_irrefl 0 hM'_pos
      -- Degree decomposition over `Y`
      let NQ : Param 3 → Finset (Param 3) := fun Q => X.filter (fun P => (P, Q) ∈ M')
      let d : Param 3 → ℝ := fun Q => ((NQ Q).card : ℝ)
      have hsum_d : ∑ Q ∈ Y, d Q = (M'.card : ℝ) := by
        have hMeq : (X ×ˢ Y).filter (fun pq => pq ∈ M') = M' := by
          ext pq
          simp only [Finset.mem_filter]
          exact ⟨fun h => h.2, fun h => ⟨hM'_sub h, h⟩⟩
        have hnat := card_filter_product_right X Y (fun pq => pq ∈ M')
        rw [hMeq] at hnat
        have hreal : (M'.card : ℝ) = ∑ Q ∈ Y, d Q := by
          rw [hnat, Nat.cast_sum]
        exact hreal.symm
      let Y_rich := Y.filter (fun Q => (1 / 2 : ℝ) * H ^ (1 - α) ≤ d Q)
      let Y_poor := Y.filter (fun Q => ¬ ((1 / 2 : ℝ) * H ^ (1 - α) ≤ d Q))
      have hsum_split : ∑ Q ∈ Y_rich, d Q + ∑ Q ∈ Y_poor, d Q = (M'.card : ℝ) := by
        rw [← hsum_d]
        exact Finset.sum_filter_add_sum_filter_not Y (fun Q => (1 / 2 : ℝ) * H ^ (1 - α) ≤ d Q) d
      have hpoor_le : ∑ Q ∈ Y_poor, d Q ≤ (1 / 2 : ℝ) * N * H ^ (1 - α) := by
        have h1 : ∑ Q ∈ Y_poor, d Q ≤ ∑ _Q ∈ Y_poor, (1 / 2 : ℝ) * H ^ (1 - α) := by
          refine Finset.sum_le_sum fun Q hQ => ?_
          have hnot := (Finset.mem_filter.mp hQ).2
          linarith
        have hYpoor_card : (Y_poor.card : ℝ) ≤ N :=
          le_trans (by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ Y)) hYcard
        calc
          ∑ Q ∈ Y_poor, d Q ≤ (Y_poor.card : ℝ) * ((1 / 2 : ℝ) * H ^ (1 - α)) := by
            simpa [Finset.sum_const, nsmul_eq_mul] using h1
          _ ≤ N * ((1 / 2 : ℝ) * H ^ (1 - α)) :=
            mul_le_mul_of_nonneg_right hYpoor_card (by positivity)
          _ = (1 / 2 : ℝ) * N * H ^ (1 - α) := by ring
      have hpoor_lt : ∑ Q ∈ Y_poor, d Q < (1 / 2 : ℝ) * (M'.card : ℝ) := by
        calc
          ∑ Q ∈ Y_poor, d Q ≤ (1 / 2 : ℝ) * N * H ^ (1 - α) := hpoor_le
          _ = (1 / 2 : ℝ) * (N * H ^ (1 - α)) := by ring
          _ < (1 / 2 : ℝ) * (M'.card : ℝ) :=
            mul_lt_mul_of_pos_left hcontra (by norm_num)
      have hrich_sum : (1 / 2 : ℝ) * (M'.card : ℝ) ≤ ∑ Q ∈ Y_rich, d Q := by linarith
      -- Hölder 4th-moment lower bound on `∑ Q ∈ Y_rich, d Q ^ 4`
      have hYrich_card : (Y_rich.card : ℝ) ≤ N :=
        le_trans (by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ Y)) hYcard
      have hholder : ((1 / 2 : ℝ) * (M'.card : ℝ)) ^ 4 ≤ N ^ 3 * ∑ Q ∈ Y_rich, (d Q) ^ 4 := by
        have h1 : ((1 / 2 : ℝ) * (M'.card : ℝ)) ^ 4 ≤ (∑ Q ∈ Y_rich, d Q) ^ 4 :=
          pow_le_pow_left₀ (by positivity) hrich_sum 4
        have h2 := sum_pow_four_ge Y_rich d
        have hsum4_nonneg : 0 ≤ ∑ Q ∈ Y_rich, (d Q) ^ 4 :=
          Finset.sum_nonneg fun Q _ => by positivity
        have h3 : (Y_rich.card : ℝ) ^ 3 * ∑ Q ∈ Y_rich, (d Q) ^ 4 ≤
            N ^ 3 * ∑ Q ∈ Y_rich, (d Q) ^ 4 :=
          mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (Nat.cast_nonneg _) hYrich_card 3)
            hsum4_nonneg
        exact le_trans h1 (le_trans h2 h3)
      -- Verify scale conditions for `hGreedy`
      let r_err : ℝ := 3 * C₁ * H ^ (-(1 : ℝ) / 2 + 2 * κ + 4 * γ)
      have hcmin_scale : 3 * C₁ * H ^ (-(2 : ℝ) / 5) ≤ c_min * H ^ (-(11 : ℝ) / 100) := by
        have h1 : (3 * C₁) / c_min ≤ H ^ ((1 : ℝ) / 5) := by
          have hp := Real.rpow_le_rpow (by positivity) hHcmin (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 5)
          have heq : (((3 * C₁) / c_min) ^ (5 : ℝ)) ^ ((1 : ℝ) / 5) = (3 * C₁) / c_min := by
            rw [← Real.rpow_mul (by positivity)]
            norm_num
          linarith
        have h2 : 3 * C₁ ≤ c_min * H ^ ((1 : ℝ) / 5) := by
          have h2' := (div_le_iff₀ hc_min_pos).mp h1
          linarith
        have h3 : 3 * C₁ * H ^ (-(2 : ℝ) / 5) ≤ c_min * (H ^ ((1 : ℝ) / 5) * H ^ (-(2 : ℝ) / 5)) := by
          calc
            3 * C₁ * H ^ (-(2 : ℝ) / 5) ≤ (c_min * H ^ ((1 : ℝ) / 5)) * H ^ (-(2 : ℝ) / 5) :=
              mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg (le_of_lt hH_pos) _)
            _ = c_min * (H ^ ((1 : ℝ) / 5) * H ^ (-(2 : ℝ) / 5)) := by ring
        have h4 : H ^ ((1 : ℝ) / 5) * H ^ (-(2 : ℝ) / 5) = H ^ (-(1 : ℝ) / 5) := by
          rw [← Real.rpow_add hH_pos]
          norm_num
        have h5 : H ^ (-(1 : ℝ) / 5) ≤ H ^ (-(11 : ℝ) / 100) :=
          Real.rpow_le_rpow_of_exponent_le hH_ge1 (by norm_num)
        rw [h4] at h3
        exact le_trans h3 (mul_le_mul_of_nonneg_left h5 (le_of_lt hc_min_pos))
      have hr_err_le : r_err ≤ c_min * H ^ (-(11 : ℝ) / 100) := by
        have hexp : -(1 : ℝ) / 2 + 2 * κ + 4 * γ ≤ -(2 : ℝ) / 5 := by linarith
        have hp : H ^ (-(1 : ℝ) / 2 + 2 * κ + 4 * γ) ≤ H ^ (-(2 : ℝ) / 5) :=
          Real.rpow_le_rpow_of_exponent_le hH_ge1 hexp
        exact le_trans (mul_le_mul_of_nonneg_left hp (by positivity)) hcmin_scale
      have h1A_le : 1 / A ≤ c_min * H ^ (-(11 : ℝ) / 100) := by
        have h1 : 1 / A ≤ 1 / H ^ ((2 : ℝ) / 5) :=
          div_le_div_of_nonneg_left (by norm_num) (Real.rpow_pos_of_pos hH_pos _) hA_ge_pow
        have h2 : 1 / H ^ ((2 : ℝ) / 5) = H ^ (-(2 : ℝ) / 5) := by
          rw [one_div, show (-(2 : ℝ) / 5) = -((2 : ℝ) / 5) by ring,
            Real.rpow_neg (le_of_lt hH_pos)]
        have h3 : H ^ (-(2 : ℝ) / 5) ≤ 3 * C₁ * H ^ (-(2 : ℝ) / 5) := by
          have hC : (1 : ℝ) ≤ 3 * C₁ := by linarith
          have hp : 0 ≤ H ^ (-(2 : ℝ) / 5) := Real.rpow_nonneg (le_of_lt hH_pos) _
          nlinarith
        linarith
      -- Double-count good 5-tuples `(Q, (((P₁, P₂), P₃), P₄)) ∈ Y_rich ×ˢ X^4`
      let X4 := ((X ×ˢ X) ×ˢ X) ×ˢ X
      let good5 : Param 3 × (((Param 3 × Param 3) × Param 3) × Param 3) → Prop := fun qp =>
        (qp.2.1.1.1, qp.1) ∈ M' ∧
        (qp.2.1.1.2, qp.1) ∈ M' ∧
        (qp.2.1.2, qp.1) ∈ M' ∧
        (qp.2.2, qp.1) ∈ M' ∧
        c₀ * H ^ (-(5 : ℝ) * α / 2) ≤
          |(dir4Matrix qp.1 ![qp.2.1.1.1, qp.2.1.1.2, qp.2.1.2, qp.2.2]).det|
      let T : ℝ := (((Y_rich ×ˢ X4).filter good5).card : ℝ)
      -- Lower bound on `T`
      have hT_lower : (27 / 64 : ℝ) * ∑ Q ∈ Y_rich, (d Q) ^ 4 ≤ T := by
        have hT_sum : T = ∑ Q ∈ Y_rich, ((X4.filter (fun p => good5 (Q, p))).card : ℝ) := by
          have h1 := card_filter_product Y_rich X4 good5
          dsimp [T]
          rw [h1, Nat.cast_sum]
        rw [hT_sum, Finset.mul_sum]
        refine Finset.sum_le_sum fun Q hQ => ?_
        rcases Finset.mem_filter.mp hQ with ⟨hQY, hQrich⟩
        have hNQ_props : ∀ P ∈ NQ Q,
            θ_wit P Q ∈ Θ ∧ P.1 - Q.1 ≠ 0 ∧ ‖θ_wit P Q - ε • unitDir P Q‖ ≤ r_err := by
          intro P hP
          have hPM : (P, Q) ∈ M' := (Finset.mem_filter.mp hP).2
          rcases hwit_mem P Q hPM with ⟨heM, hθΘ⟩
          rcases hMgeom _ heM with ⟨hv_lo, _, _, hdir⟩
          have hv_pos : 0 < ‖P.1 - Q.1‖ := lt_of_lt_of_le (by positivity) hv_lo
          exact ⟨hθΘ, sub_ne_zero.mpr (fun hEq => by simp [hEq] at hv_pos), hdir⟩
        have hNQ_inj : Set.InjOn (fun P => θ_wit P Q) (NQ Q : Set (Param 3)) := by
          intro P₁ hP₁ P₂ hP₂ hEq
          exact hwit_inj Q hQY
            (Finset.mem_filter.mp hP₁).2
            (Finset.mem_filter.mp hP₂).2
            hEq
        have hgr := hGreedy H A r_err hH_ge1 hA2 hAhi hr_err_le h1A_le
          Θ Q (NQ Q) (fun P => θ_wit P Q) hΘsph hΘsep hQrich hNQ_props hNQ_inj
        have hsub : ((((NQ Q ×ˢ NQ Q) ×ˢ NQ Q) ×ˢ NQ Q).filter (fun p =>
            c₀ * H ^ (-(5 : ℝ) * α / 2) ≤
              |(dir4Matrix Q ![p.1.1.1, p.1.1.2, p.1.2, p.2]).det|)) ⊆
            X4.filter (fun p => good5 (Q, p)) := by
          intro p hp
          rcases Finset.mem_filter.mp hp with ⟨hp4, hdet⟩
          rcases Finset.mem_product.mp hp4 with ⟨hp3, h4⟩
          rcases Finset.mem_product.mp hp3 with ⟨hp2, h3⟩
          rcases Finset.mem_product.mp hp2 with ⟨h1, h2⟩
          rcases Finset.mem_filter.mp h1 with ⟨h1X, h1M⟩
          rcases Finset.mem_filter.mp h2 with ⟨h2X, h2M⟩
          rcases Finset.mem_filter.mp h3 with ⟨h3X, h3M⟩
          rcases Finset.mem_filter.mp h4 with ⟨h4X, h4M⟩
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr
              ⟨Finset.mem_product.mpr ⟨h1X, h2X⟩, h3X⟩, h4X⟩,
             h1M, h2M, h3M, h4M, hdet⟩
        exact le_trans hgr (by exact_mod_cast Finset.card_le_card hsub)
      -- Upper bound on `T`
      have hT_upper : T ≤ N ^ 4 * (C_wit * H ^ (η₀ + δ + 32 * γ + 5 * α)) := by
        have hT_sum : T = ∑ p ∈ X4, ((Y_rich.filter (fun Q => good5 (Q, p))).card : ℝ) := by
          have h1 := card_filter_product_right Y_rich X4 good5
          dsimp [T]
          rw [h1, Nat.cast_sum]
        rw [hT_sum]
        have hper_p : ∀ p ∈ X4,
            ((Y_rich.filter (fun Q => good5 (Q, p))).card : ℝ) ≤
              C_wit * H ^ (η₀ + δ + 32 * γ + 5 * α) := by
          intro p hp
          rcases Finset.mem_product.mp hp with ⟨hp3, h4X⟩
          rcases Finset.mem_product.mp hp3 with ⟨hp2, h3X⟩
          rcases Finset.mem_product.mp hp2 with ⟨h1X, h2X⟩
          have hw := hWit H η₀ γ κ hHH1 hη0 hη1 hγ0 hγ1 hκ0 hκ1 Y hYball hFrost
            p.1.1.1 p.1.1.2 p.1.2 p.2
            (hXball _ h1X) (hXball _ h2X) (hXball _ h3X) (hXball _ h4X)
          have hsub : Y_rich.filter (fun Q => good5 (Q, p)) ⊆
              Y.filter (fun Q =>
                (∀ i : Fin 4,
                  let Pi := (![p.1.1.1, p.1.1.2, p.1.2, p.2] : Fin 4 → Param 3) i
                  (1 / 2 : ℝ) * H ^ (1 - 4 * γ) ≤ ‖Pi.1 - Q.1‖ ∧
                  ‖Pi.1 - Q.1‖ ≤ 4 * C₀ * H ∧
                  |(Pi.2 - Q.2) + ε * ‖Pi.1 - Q.1‖| ≤ 3 * C₁ ^ 2 * H ^ δ) ∧
                c₀ * H ^ (-(5 : ℝ) * α / 2) ≤
                  |(dir4Matrix Q ![p.1.1.1, p.1.1.2, p.1.2, p.2]).det|) := by
            intro Q hQ
            rcases Finset.mem_filter.mp hQ with ⟨hQr, h1M, h2M, h3M, h4M, hdet⟩
            have hQY : Q ∈ Y := (Finset.mem_filter.mp hQr).1
            refine Finset.mem_filter.mpr ⟨hQY, ?_, hdet⟩
            intro i
            have hiM : ((![p.1.1.1, p.1.1.2, p.1.2, p.2] : Fin 4 → Param 3) i, Q) ∈ M' := by
              fin_cases i
              · exact h1M
              · exact h2M
              · exact h3M
              · exact h4M
            have heM := (hwit_mem _ Q hiM).1
            rcases hMgeom _ heM with ⟨ha, hb, hc, _⟩
            exact ⟨ha, hb, hc⟩
          exact le_trans (by exact_mod_cast Finset.card_le_card hsub) hw
        have hX4_card : (X4.card : ℝ) ≤ N ^ 4 := by
          have hnat : X4.card = X.card ^ 4 := by
            simp only [X4, Finset.card_product]
            ring
          calc
            (X4.card : ℝ) = (X.card : ℝ) ^ 4 := by exact_mod_cast hnat
            _ ≤ N ^ 4 := pow_le_pow_left₀ (Nat.cast_nonneg _) hXcard 4
        calc
          ∑ p ∈ X4, ((Y_rich.filter (fun Q => good5 (Q, p))).card : ℝ)
            ≤ ∑ _p ∈ X4, C_wit * H ^ (η₀ + δ + 32 * γ + 5 * α) :=
              Finset.sum_le_sum hper_p
          _ = (X4.card : ℝ) * (C_wit * H ^ (η₀ + δ + 32 * γ + 5 * α)) := by
            simp [Finset.sum_const, nsmul_eq_mul]
          _ ≤ N ^ 4 * (C_wit * H ^ (η₀ + δ + 32 * γ + 5 * α)) :=
            mul_le_mul_of_nonneg_right hX4_card (by positivity)
      -- Combine lower & upper bounds on `T` and derive exponent contradiction
      have hcomb1 : (27 / 1024 : ℝ) * (N * H ^ (1 - α)) ^ 4 <
          N ^ 3 * (N ^ 4 * (C_wit * H ^ (η₀ + δ + 32 * γ + 5 * α))) := by
        have hM4_lt : (N * H ^ (1 - α)) ^ 4 < (M'.card : ℝ) ^ 4 :=
          pow_lt_pow_left₀ hcontra (by positivity) (by norm_num)
        have hM4_lt' : (27 / 1024 : ℝ) * (N * H ^ (1 - α)) ^ 4 <
            (27 / 1024 : ℝ) * (M'.card : ℝ) ^ 4 :=
          mul_lt_mul_of_pos_left hM4_lt (by norm_num)
        have hlow1 : (27 / 1024 : ℝ) * (M'.card : ℝ) ^ 4 ≤
            (27 / 64 : ℝ) * (N ^ 3 * ∑ Q ∈ Y_rich, (d Q) ^ 4) := by
          have : (27 / 1024 : ℝ) * (M'.card : ℝ) ^ 4 =
              (27 / 64 : ℝ) * ((1 / 2 : ℝ) * (M'.card : ℝ)) ^ 4 := by ring
          rw [this]
          exact mul_le_mul_of_nonneg_left hholder (by norm_num)
        have hlow2 : (27 / 64 : ℝ) * (N ^ 3 * ∑ Q ∈ Y_rich, (d Q) ^ 4) ≤ N ^ 3 * T := by
          have : (27 / 64 : ℝ) * (N ^ 3 * ∑ Q ∈ Y_rich, (d Q) ^ 4) =
              N ^ 3 * ((27 / 64 : ℝ) * ∑ Q ∈ Y_rich, (d Q) ^ 4) := by ring
          rw [this]
          exact mul_le_mul_of_nonneg_left hT_lower (by positivity)
        have hup : N ^ 3 * T ≤ N ^ 3 * (N ^ 4 * (C_wit * H ^ (η₀ + δ + 32 * γ + 5 * α))) :=
          mul_le_mul_of_nonneg_left hT_upper (by positivity)
        exact lt_of_lt_of_le hM4_lt' (le_trans hlow1 (le_trans hlow2 hup))
      have hcancelN4 : (27 / 1024 : ℝ) * H ^ (4 * (1 - α)) <
          C_wit * N ^ 3 * H ^ (η₀ + δ + 32 * γ + 5 * α) := by
        have hpow4 : (H ^ (1 - α)) ^ 4 = H ^ (4 * (1 - α)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hH_pos)]
          ring_nf
        have hrew : N ^ 4 * ((27 / 1024 : ℝ) * H ^ (4 * (1 - α))) <
            N ^ 4 * (C_wit * N ^ 3 * H ^ (η₀ + δ + 32 * γ + 5 * α)) := by
          calc
            N ^ 4 * ((27 / 1024 : ℝ) * H ^ (4 * (1 - α)))
              = (27 / 1024 : ℝ) * (N * H ^ (1 - α)) ^ 4 := by rw [mul_pow, hpow4]; ring
            _ < N ^ 3 * (N ^ 4 * (C_wit * H ^ (η₀ + δ + 32 * γ + 5 * α))) := hcomb1
            _ = N ^ 4 * (C_wit * N ^ 3 * H ^ (η₀ + δ + 32 * γ + 5 * α)) := by ring
        exact lt_of_mul_lt_mul_left hrew (by positivity)
      have hN3_le : N ^ 3 ≤ H ^ (3 + 3 * η₀) := by
        calc
          N ^ 3 ≤ (H ^ (1 + η₀)) ^ 3 := pow_le_pow_left₀ hN0 hNhi 3
          _ = H ^ (3 + 3 * η₀) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hH_pos)]
            congr 1
            push_cast
            ring
      have hH_ineq : (27 / 1024 : ℝ) * H ^ (4 * (1 - α)) <
          C_wit * H ^ (3 + 4 * η₀ + δ + 32 * γ + 5 * α) := by
        calc
          (27 / 1024 : ℝ) * H ^ (4 * (1 - α))
            < C_wit * N ^ 3 * H ^ (η₀ + δ + 32 * γ + 5 * α) := hcancelN4
          _ ≤ C_wit * H ^ (3 + 3 * η₀) * H ^ (η₀ + δ + 32 * γ + 5 * α) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hN3_le (le_of_lt hC_wit_pos))
              (Real.rpow_nonneg (le_of_lt hH_pos) _)
          _ = C_wit * H ^ (3 + 4 * η₀ + δ + 32 * γ + 5 * α) := by
            rw [mul_assoc, ← Real.rpow_add hH_pos]
            congr 2
            ring
      have hgap := matching_exponent_gap η₀ γ κ hη1 hγ1 hκ1
      have hgap4 : 3 + 4 * η₀ + δ + 32 * γ + 5 * α + (1 : ℝ) / 250 ≤ 4 * (1 - α) := by
        dsimp [α, δ] at hgap ⊢
        linarith
      have hpow_gap : H ^ (3 + 4 * η₀ + δ + 32 * γ + 5 * α) * H ^ ((1 : ℝ) / 250) ≤
          H ^ (4 * (1 - α)) := by
        rw [← Real.rpow_add hH_pos]
        exact Real.rpow_le_rpow_of_exponent_le hH_ge1 hgap4
      have hCwit_gt : (27 / 1024 : ℝ) * H ^ ((1 : ℝ) / 250) < C_wit := by
        have hbase_pos : 0 < H ^ (3 + 4 * η₀ + δ + 32 * γ + 5 * α) :=
          Real.rpow_pos_of_pos hH_pos _
        have hm : H ^ (3 + 4 * η₀ + δ + 32 * γ + 5 * α) * ((27 / 1024 : ℝ) * H ^ ((1 : ℝ) / 250)) <
            H ^ (3 + 4 * η₀ + δ + 32 * γ + 5 * α) * C_wit := by
          calc
            H ^ (3 + 4 * η₀ + δ + 32 * γ + 5 * α) * ((27 / 1024 : ℝ) * H ^ ((1 : ℝ) / 250))
              = (27 / 1024 : ℝ) * (H ^ (3 + 4 * η₀ + δ + 32 * γ + 5 * α) * H ^ ((1 : ℝ) / 250)) := by ring
            _ ≤ (27 / 1024 : ℝ) * H ^ (4 * (1 - α)) :=
              mul_le_mul_of_nonneg_left hpow_gap (by norm_num)
            _ < C_wit * H ^ (3 + 4 * η₀ + δ + 32 * γ + 5 * α) := hH_ineq
            _ = H ^ (3 + 4 * η₀ + δ + 32 * γ + 5 * α) * C_wit := by ring
        exact lt_of_mul_lt_mul_left hm (le_of_lt hbase_pos)
      have h40_le : 40 * C_wit ≤ H ^ ((1 : ℝ) / 250) := by
        have h1 := Real.rpow_le_rpow (by positivity) hHwit (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 250)
        have h2 : ((40 * C_wit) ^ (250 : ℝ)) ^ ((1 : ℝ) / 250) = 40 * C_wit := by
          rw [← Real.rpow_mul (by positivity)]
          norm_num
        rw [h2] at h1
        exact h1
      have hfinal : (27 / 1024 : ℝ) * (40 * C_wit) < C_wit :=
        lt_of_le_of_lt (mul_le_mul_of_nonneg_left h40_le (by norm_num)) hCwit_gt
      linarith
    -- Deduce `(M_ε.card : ℝ) ≤ max C_small C_prune * N * H ^ (9 / 10)` from `hM'_bound`
    have hexp_le : 4 * κ + 8 * γ + (1 - α) ≤ (9 : ℝ) / 10 := by
      dsimp [α]
      linarith
    have hpow_le : H ^ (4 * κ + 8 * γ) * H ^ (1 - α) ≤ H ^ ((9 : ℝ) / 10) := by
      rw [← Real.rpow_add hH_pos]
      exact Real.rpow_le_rpow_of_exponent_le hH_ge1 hexp_le
    calc
      (M_ε.card : ℝ) ≤ C_prune * H ^ (4 * κ + 8 * γ) * (M'.card : ℝ) := hM_prune
      _ ≤ C_prune * H ^ (4 * κ + 8 * γ) * (N * H ^ (1 - α)) :=
        mul_le_mul_of_nonneg_left hM'_bound (by positivity)
      _ = C_prune * N * (H ^ (4 * κ + 8 * γ) * H ^ (1 - α)) := by ring
      _ ≤ C_prune * N * H ^ ((9 : ℝ) / 10) :=
        mul_le_mul_of_nonneg_left hpow_le (by positivity)
      _ ≤ max C_small C_prune * N * H ^ ((9 : ℝ) / 10) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_right _ _) hN0)
          (Real.rpow_nonneg (le_of_lt hH_pos) _)

/-- **Theorem 1.7(i) / Proposition 5.3**: Full proof of the four-light-cone matching bound
in `ℝ^{3+1}` from `lem_5_1_four_light_cone`, `lem_5_2_archimedes_zone`, and
`lem_5_2_spherical_cap_count`. -/
theorem thm_1_7_i_four_light_cone_matching_proved
    (C₀ C₁ c_sep : ℝ) (hC₀ : 1 ≤ C₀) (hC₁ : 1 ≤ C₁) (hcsep : 0 < c_sep) :
    ∃ C_match : ℝ, 0 < C_match ∧
      ∀ (H N A η₀ γ κ τ : ℝ),
        2 ≤ H →
        0 < η₀ → η₀ ≤ 1 / 100000 →
        0 < γ → γ ≤ 1 / 100000 →
        0 < κ → κ ≤ 1 / 100000 →
        0 ≤ τ → τ ≤ 1 / 100000 →
        H ^ ((1 - τ) / 2) ≤ A → A ≤ H ^ ((1 : ℝ) / 2) →
        0 ≤ N → N ≤ H ^ (1 + η₀) →
        ∀ (X Y : Finset (Param 3)) (Θ : Finset (Space 3))
          (M : Finset ((Param 3 × Space 3) × (Param 3 × Space 3))),
          (∀ P ∈ X, P ∈ paramBall 0 (C₀ * H)) →
          (∀ Q ∈ Y, Q ∈ paramBall 0 (C₀ * H)) →
          (X.card : ℝ) ≤ N →
          (Y.card : ℝ) ≤ N →
          FrostmanBallBound (H ^ η₀) H Y →
          (∀ θ ∈ Θ, θ ∈ unitSphere 3) →
          IsSeparated (c_sep / A) Θ →
          IsDirectionMatching X Y Θ M →
          (∀ e ∈ M,
            H ^ (1 - 4 * γ) ≤ euclidParamNorm (e.1.1 - e.2.1) ∧
            |piProj e.1.2 (e.1.1 - e.2.1)| ≤ C₁ * H ^ (2 * κ) ∧
            ‖orthProj e.1.2 (e.1.1.1 - e.2.1.1)‖ ≤ C₁ * H ^ ((1 : ℝ) / 2 + 2 * κ)) →
          (M.card : ℝ) ≤ C_match * N * H ^ ((9 : ℝ) / 10) := by
  obtain ⟨C_pos, hC_pos, hPiecePos⟩ :=
    matching_sign_piece_bound C₀ C₁ c_sep hC₀ hC₁ hcsep 1 (Or.inl rfl)
  obtain ⟨C_neg, hC_neg, hPieceNeg⟩ :=
    matching_sign_piece_bound C₀ C₁ c_sep hC₀ hC₁ hcsep (-1) (Or.inr rfl)
  let H_thresh : ℝ := max (16 ^ (2 : ℝ)) ((8 * C₁) ^ (2 : ℝ))
  have hHt2 : 2 ≤ H_thresh := by
    have h1 : (2 : ℝ) ≤ 16 ^ (2 : ℝ) := by norm_num
    exact le_trans h1 (le_max_left _ _)
  obtain ⟨C_small, hC_small, hSmall⟩ :=
    small_H_matching_bound c_sep hcsep H_thresh hHt2
  refine ⟨C_small + C_pos + C_neg, by positivity, ?_⟩
  intro H N A η₀ γ κ τ hH2 hη0 hη1 hγ0 hγ1 hκ0 hκ1 hτ0 hτ1 hAlo hAhi hN0 hNhi
    X Y Θ M hXball hYball hXcard hYcard hFrost hΘsph hΘsep hMmatch hMgeom
  by_cases hH_case : H ≤ H_thresh
  · have hApos : 0 < A := lt_of_lt_of_le (Real.rpow_pos_of_pos (by linarith) _) hAlo
    have h1 := hSmall H N A hH2 hH_case hApos hAhi hN0 X Y Θ M hXcard hΘsph hΘsep hMmatch
    have h2 : C_small * N * H ^ ((9 : ℝ) / 10) ≤
        (C_small + C_pos + C_neg) * N * H ^ ((9 : ℝ) / 10) := by
      have hHpow : 0 ≤ H ^ ((9 : ℝ) / 10) := Real.rpow_nonneg (by linarith) _
      nlinarith
    exact le_trans h1 h2
  · push_neg at hH_case
    have hHC1 : (8 * C₁) ^ (2 : ℝ) ≤ H := le_trans (le_max_right _ _) (le_of_lt hH_case)
    let M_pos := M.filter (fun e => (0 : ℝ) ≤ inner ℝ (e.1.1.1 - e.2.1.1) e.1.2)
    let M_neg := M.filter (fun e => ¬ ((0 : ℝ) ≤ inner ℝ (e.1.1.1 - e.2.1.1) e.1.2))
    have hM_card_split : M.card = M_pos.card + M_neg.card :=
      (Finset.card_filter_add_card_filter_not _).symm
    have hMatch_sub : ∀ M' : Finset ((Param 3 × Space 3) × (Param 3 × Space 3)),
        M' ⊆ M → IsDirectionMatching X Y Θ M' := by
      intro M' hsub
      refine ⟨fun e he => hMmatch.1 e (hsub he),
        fun e₁ he₁ e₂ he₂ => hMmatch.2.1 e₁ (hsub he₁) e₂ (hsub he₂),
        fun e₁ he₁ e₂ he₂ => hMmatch.2.2 e₁ (hsub he₁) e₂ (hsub he₂)⟩
    have hPos_bound : (M_pos.card : ℝ) ≤ C_pos * N * H ^ ((9 : ℝ) / 10) := by
      refine hPiecePos H N A η₀ γ κ τ hH2 hη0 hη1 hγ0 hγ1 hκ0 hκ1 hτ0 hτ1 hAlo hAhi hN0 hNhi
        X Y Θ M_pos hXball hYball hXcard hYcard hFrost hΘsph hΘsep
        (hMatch_sub M_pos (Finset.filter_subset _ _)) ?_
      intro e he
      have heM : e ∈ M := (Finset.mem_filter.mp he).1
      have heSign : 0 ≤ inner ℝ (e.1.1.1 - e.2.1.1) e.1.2 := (Finset.mem_filter.mp he).2
      rcases hMmatch.1 e heM with ⟨heX, heY, heΘ, _⟩
      rcases hMgeom e heM with ⟨hsep, hpi, horth⟩
      have hgeom := edge_geometry_bounds C₀ C₁ H γ κ hC₀ hC₁ hHC1 hγ0 hγ1 hκ0 hκ1
        e.1.1 e.2.1 e.1.2 (hXball _ heX) (hYball _ heY) (hΘsph _ heΘ) hsep hpi horth
      simpa [if_pos heSign] using hgeom
    have hNeg_bound : (M_neg.card : ℝ) ≤ C_neg * N * H ^ ((9 : ℝ) / 10) := by
      refine hPieceNeg H N A η₀ γ κ τ hH2 hη0 hη1 hγ0 hγ1 hκ0 hκ1 hτ0 hτ1 hAlo hAhi hN0 hNhi
        X Y Θ M_neg hXball hYball hXcard hYcard hFrost hΘsph hΘsep
        (hMatch_sub M_neg (Finset.filter_subset _ _)) ?_
      intro e he
      have heM : e ∈ M := (Finset.mem_filter.mp he).1
      have heSign : ¬ (0 ≤ inner ℝ (e.1.1.1 - e.2.1.1) e.1.2) := (Finset.mem_filter.mp he).2
      rcases hMmatch.1 e heM with ⟨heX, heY, heΘ, _⟩
      rcases hMgeom e heM with ⟨hsep, hpi, horth⟩
      have hgeom := edge_geometry_bounds C₀ C₁ H γ κ hC₀ hC₁ hHC1 hγ0 hγ1 hκ0 hκ1
        e.1.1 e.2.1 e.1.2 (hXball _ heX) (hYball _ heY) (hΘsph _ heΘ) hsep hpi horth
      simpa [if_neg heSign] using hgeom
    have hHpow : 0 ≤ H ^ ((9 : ℝ) / 10) := Real.rpow_nonneg (by linarith) _
    have hsum : (M.card : ℝ) = (M_pos.card : ℝ) + (M_neg.card : ℝ) := by
      exact_mod_cast hM_card_split
    nlinarith

end

end ZeroLossLocalSmoothing.Proofs
