-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ZeroLossLocalSmoothing.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Lemma 5.1: Unconditional Four-Light-Cone Localization in `ℝ^{3+1}`

Ports the verified algebraic core (`light_cone_subtraction_identity`,
`unconditional_two_ball_localization`, `matching_exponent_gap`) directly onto `Param 3`
and establishes the full matrix perturbation and Cramer's-rule localization theorem
(`lem_5_1_four_light_cone`).
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace ZeroLossLocalSmoothing.Proofs

noncomputable section

/-- Lorentzian quadratic form `q(z, ρ) = ‖z‖² - ρ²` on `Param 3 = ℝ³ × ℝ`. -/
def lorentzQ (u : Param 3) : ℝ :=
  ‖u.1‖ ^ 2 - u.2 ^ 2

/-- Lorentzian bilinear form `B((u_z, u_ρ), (v_z, v_ρ)) = ⟨u_z, v_z⟩ - u_ρ v_ρ`. -/
def lorentzB (u v : Param 3) : ℝ :=
  inner ℝ u.1 v.1 - u.2 * v.2

/-- Euclidean inner product on `Param 3 = ℝ³ × ℝ`. -/
def dotParam (u v : Param 3) : ℝ :=
  inner ℝ u.1 v.1 + u.2 * v.2

/-- Row vector `(v, s) ∈ ℝ⁴` as a function `Fin 4 → ℝ` for `v : Space 3`, `s : ℝ`. -/
def paramToFin4 (u : Param 3) : Fin 4 → ℝ :=
  ![u.1 0, u.1 1, u.1 2, u.2]

/-- Inverse of `paramToFin4`: convert `Fin 4 → ℝ` to `Param 3`. -/
def fin4ToParam (x : Fin 4 → ℝ) : Param 3 :=
  ((WithLp.equiv 2 (Fin 3 → ℝ)).symm ![x 0, x 1, x 2], x 3)

lemma euclidParamNorm_nonneg (u : Param 3) : 0 ≤ euclidParamNorm u :=
  Real.sqrt_nonneg _

lemma euclidParamNorm_sq (u : Param 3) : euclidParamNorm u ^ 2 = ‖u.1‖ ^ 2 + u.2 ^ 2 :=
  Real.sq_sqrt (by positivity)

lemma euclidParamNorm_smul (c : ℝ) (u : Param 3) :
    euclidParamNorm (c • u) = |c| * euclidParamNorm u := by
  have h1 : (c • u).1 = c • u.1 := rfl
  have h2 : (c • u).2 = c * u.2 := rfl
  rw [euclidParamNorm, h1, h2, norm_smul, Real.norm_eq_abs]
  have hsq : (|c| * ‖u.1‖) ^ 2 + (c * u.2) ^ 2 = c ^ 2 * (‖u.1‖ ^ 2 + u.2 ^ 2) := by
    rw [mul_pow, sq_abs]; ring
  rw [hsq, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs, euclidParamNorm]

lemma abs_dotParam_le (u v : Param 3) :
    |dotParam u v| ≤ euclidParamNorm u * euclidParamNorm v := by
  have hcs : |inner ℝ u.1 v.1| ≤ ‖u.1‖ * ‖v.1‖ := abs_real_inner_le_norm u.1 v.1
  have h1 : |dotParam u v| ≤ ‖u.1‖ * ‖v.1‖ + |u.2| * |v.2| := by
    calc |dotParam u v|
        = |inner ℝ u.1 v.1 + u.2 * v.2| := rfl
      _ ≤ |inner ℝ u.1 v.1| + |u.2 * v.2| := abs_add_le _ _
      _ = |inner ℝ u.1 v.1| + |u.2| * |v.2| := by rw [abs_mul]
      _ ≤ ‖u.1‖ * ‖v.1‖ + |u.2| * |v.2| := by linarith
  have h2 : (‖u.1‖ * ‖v.1‖ + |u.2| * |v.2|) ^ 2 ≤ (euclidParamNorm u * euclidParamNorm v) ^ 2 := by
    rw [mul_pow, euclidParamNorm_sq, euclidParamNorm_sq]
    nlinarith [sq_nonneg (‖u.1‖ * |v.2| - |u.2| * ‖v.1‖), sq_abs u.2, sq_abs v.2]
  have hnn : 0 ≤ euclidParamNorm u * euclidParamNorm v :=
    mul_nonneg (euclidParamNorm_nonneg u) (euclidParamNorm_nonneg v)
  have hnn' : 0 ≤ ‖u.1‖ * ‖v.1‖ + |u.2| * |v.2| := by positivity
  nlinarith

lemma abs_lorentzB_le (u v : Param 3) :
    |lorentzB u v| ≤ euclidParamNorm u * euclidParamNorm v := by
  have hcs : |inner ℝ u.1 v.1| ≤ ‖u.1‖ * ‖v.1‖ := abs_real_inner_le_norm u.1 v.1
  have h1 : |lorentzB u v| ≤ ‖u.1‖ * ‖v.1‖ + |u.2| * |v.2| := by
    calc |lorentzB u v|
        = |inner ℝ u.1 v.1 + -(u.2 * v.2)| := by unfold lorentzB; ring_nf
      _ ≤ |inner ℝ u.1 v.1| + |-(u.2 * v.2)| := abs_add_le _ _
      _ = |inner ℝ u.1 v.1| + |u.2| * |v.2| := by rw [abs_neg, abs_mul]
      _ ≤ ‖u.1‖ * ‖v.1‖ + |u.2| * |v.2| := by linarith
  have h2 : (‖u.1‖ * ‖v.1‖ + |u.2| * |v.2|) ^ 2 ≤ (euclidParamNorm u * euclidParamNorm v) ^ 2 := by
    rw [mul_pow, euclidParamNorm_sq, euclidParamNorm_sq]
    nlinarith [sq_nonneg (‖u.1‖ * |v.2| - |u.2| * ‖v.1‖), sq_abs u.2, sq_abs v.2]
  have hnn : 0 ≤ euclidParamNorm u * euclidParamNorm v :=
    mul_nonneg (euclidParamNorm_nonneg u) (euclidParamNorm_nonneg v)
  have hnn' : 0 ≤ ‖u.1‖ * ‖v.1‖ + |u.2| * |v.2| := by positivity
  nlinarith

lemma abs_lorentzQ_le (u : Param 3) : |lorentzQ u| ≤ euclidParamNorm u ^ 2 := by
  rw [euclidParamNorm_sq]
  unfold lorentzQ
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg ‖u.1‖, sq_nonneg u.2]

lemma euclidParamNorm_add_le (u v : Param 3) :
    euclidParamNorm (u + v) ≤ euclidParamNorm u + euclidParamNorm v := by
  have hdot : dotParam u v ≤ euclidParamNorm u * euclidParamNorm v :=
    le_trans (le_abs_self _) (abs_dotParam_le u v)
  have hsq : euclidParamNorm (u + v) ^ 2 ≤ (euclidParamNorm u + euclidParamNorm v) ^ 2 := by
    rw [euclidParamNorm_sq, add_sq, euclidParamNorm_sq, euclidParamNorm_sq]
    have h1 : (u + v).1 = u.1 + v.1 := rfl
    have h2 : (u + v).2 = u.2 + v.2 := rfl
    rw [h1, h2, norm_add_sq_real]
    unfold dotParam at hdot
    linarith
  nlinarith [euclidParamNorm_nonneg (u + v), euclidParamNorm_nonneg u, euclidParamNorm_nonneg v]

/-- Exact Lorentzian expansion `q(t • u + η) = q(u) t² + 2 t B(u, η) + q(η)`. -/
lemma lorentzQ_expand (t : ℝ) (u η : Param 3) :
    lorentzQ (t • u + η) = lorentzQ u * t ^ 2 + 2 * t * lorentzB u η + lorentzQ η := by
  unfold lorentzQ lorentzB
  have h1 : (t • u + η).1 = t • u.1 + η.1 := rfl
  have h2 : (t • u + η).2 = t * u.2 + η.2 := rfl
  rw [h1, h2, norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inner_smul_left]
  simp only [conj_trivial]
  ring

/-- Exact light-cone subtraction identity on `Param 3`:
`q(Q' - P) - q(Q - P) = q(Δ) - 2 ⟨w, Δ⟩` where `Δ = Q' - Q` and `w = (y_P - z_Q, ρ_Q - r_P)`. -/
theorem light_cone_subtraction_identity (P Q Q' : Param 3) :
    let Δ : Param 3 := Q' - Q
    let w : Param 3 := (P.1 - Q.1, Q.2 - P.2)
    lorentzQ (Q' - P) - lorentzQ (Q - P) = lorentzQ Δ - 2 * dotParam w Δ := by
  dsimp only
  unfold lorentzQ dotParam
  have hsub : Q'.1 - P.1 = (Q'.1 - Q.1) - (P.1 - Q.1) := by abel
  have h1 : (Q' - P).1 = Q'.1 - P.1 := rfl
  have h2 : (Q - P).1 = Q.1 - P.1 := rfl
  have h3 : (Q' - Q).1 = Q'.1 - Q.1 := rfl
  have h4 : (Q' - P).2 = Q'.2 - P.2 := rfl
  have h5 : (Q - P).2 = Q.2 - P.2 := rfl
  have h6 : (Q' - Q).2 = Q'.2 - Q.2 := rfl
  rw [h1, h2, h3, h4, h5, h6, hsub, norm_sub_sq_real, norm_sub_rev Q.1 P.1,
    real_inner_comm (Q'.1 - Q.1) (P.1 - Q.1)]
  ring

/-- Unconditional two-ball localization (heart of Lemma 5.1) directly on `Param 3`. -/
theorem unconditional_two_ball_localization
    (Δ u₀ η : Param 3) (t H C₁ M ε₁ : ℝ)
    (hH : 0 < H) (hC₁ : 0 ≤ C₁) (hM : 0 ≤ M) (hε₁ : 0 ≤ ε₁)
    (hεH : ε₁ ≤ H)
    (hΔ : Δ = t • u₀ + η)
    (ht : 2 * t = lorentzQ Δ)
    (ht_bound : |t| * euclidParamNorm u₀ ≤ C₁ * H)
    (hη_bound : euclidParamNorm η ≤ ε₁)
    (hu₀_bound : euclidParamNorm u₀ ≤ M) :
    euclidParamNorm Δ ≤ ((2 * C₁ + 1) * H * M + 1) * ε₁ ∨
      (lorentzQ u₀ ≠ 0 ∧
        euclidParamNorm (Δ - (2 / lorentzQ u₀) • u₀) ≤ ((2 * C₁ + 1) * H * M + 1) * ε₁) := by
  have hfac : |t * (lorentzQ u₀ * t - 2)| ≤ (2 * C₁ + 1) * H * ε₁ := by
    have hq : lorentzQ Δ = lorentzQ u₀ * t ^ 2 + 2 * t * lorentzB u₀ η + lorentzQ η := by
      rw [hΔ, lorentzQ_expand]
    have heq : t * (lorentzQ u₀ * t - 2) = -(2 * t * lorentzB u₀ η + lorentzQ η) := by
      linarith
    rw [heq, abs_neg]
    have h1 : |2 * t * lorentzB u₀ η| ≤ 2 * C₁ * H * ε₁ := by
      have hB := abs_lorentzB_le u₀ η
      calc |2 * t * lorentzB u₀ η|
          = 2 * |t| * |lorentzB u₀ η| := by rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        _ ≤ 2 * |t| * (euclidParamNorm u₀ * euclidParamNorm η) := by gcongr
        _ = 2 * (|t| * euclidParamNorm u₀) * euclidParamNorm η := by ring
        _ ≤ 2 * (C₁ * H) * ε₁ := by
            have hnn : 0 ≤ |t| * euclidParamNorm u₀ :=
              mul_nonneg (abs_nonneg t) (euclidParamNorm_nonneg u₀)
            have hnn2 : 0 ≤ euclidParamNorm η := euclidParamNorm_nonneg η
            nlinarith
        _ = 2 * C₁ * H * ε₁ := by ring
    have h2 : |lorentzQ η| ≤ H * ε₁ := by
      calc |lorentzQ η|
          ≤ euclidParamNorm η ^ 2 := abs_lorentzQ_le η
        _ ≤ ε₁ ^ 2 := by nlinarith [euclidParamNorm_nonneg η]
        _ = ε₁ * ε₁ := by ring
        _ ≤ H * ε₁ := by nlinarith
    calc |2 * t * lorentzB u₀ η + lorentzQ η|
        ≤ |2 * t * lorentzB u₀ η| + |lorentzQ η| := abs_add_le _ _
      _ ≤ 2 * C₁ * H * ε₁ + H * ε₁ := by linarith
      _ = (2 * C₁ + 1) * H * ε₁ := by ring
  by_cases hcase : |lorentzQ u₀ * t| ≤ 1
  · left
    have hge : 1 ≤ |lorentzQ u₀ * t - 2| := by
      have htri : (2 : ℝ) ≤ |lorentzQ u₀ * t - 2| + |lorentzQ u₀ * t| := by
        have := abs_add_le (-(lorentzQ u₀ * t - 2)) (lorentzQ u₀ * t)
        rw [abs_neg] at this
        have hsum : -(lorentzQ u₀ * t - 2) + lorentzQ u₀ * t = 2 := by ring
        rw [hsum, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at this
        exact this
      linarith
    have ht_le : |t| ≤ (2 * C₁ + 1) * H * ε₁ := by
      have hmul : |t| * 1 ≤ |t| * |lorentzQ u₀ * t - 2| := by gcongr
      rw [mul_one, ← abs_mul] at hmul
      linarith
    calc euclidParamNorm Δ
        = euclidParamNorm (t • u₀ + η) := by rw [hΔ]
      _ ≤ euclidParamNorm (t • u₀) + euclidParamNorm η := euclidParamNorm_add_le _ _
      _ = |t| * euclidParamNorm u₀ + euclidParamNorm η := by rw [euclidParamNorm_smul]
      _ ≤ ((2 * C₁ + 1) * H * ε₁) * M + ε₁ := by
          have hnn : 0 ≤ (2 * C₁ + 1) * H * ε₁ := by positivity
          nlinarith [euclidParamNorm_nonneg u₀, abs_nonneg t]
      _ = ((2 * C₁ + 1) * H * M + 1) * ε₁ := by ring
  · right
    push Not at hcase
    have hq_ne : lorentzQ u₀ ≠ 0 := by
      intro h0
      rw [h0, zero_mul, abs_zero] at hcase
      linarith
    refine ⟨hq_ne, ?_⟩
    have hdiff : |t - 2 / lorentzQ u₀| ≤ (2 * C₁ + 1) * H * ε₁ := by
      have hpos : 0 < |lorentzQ u₀ * t| := by linarith
      have hid : |t - 2 / lorentzQ u₀| * |lorentzQ u₀ * t| = |t * (lorentzQ u₀ * t - 2)| := by
        rw [← abs_mul]
        congr 1
        field_simp [hq_ne]
      have h1 : |t - 2 / lorentzQ u₀| ≤ |t - 2 / lorentzQ u₀| * |lorentzQ u₀ * t| := by
        nlinarith [abs_nonneg (t - 2 / lorentzQ u₀)]
      linarith
    have hsub_eq : Δ - (2 / lorentzQ u₀) • u₀ = (t - 2 / lorentzQ u₀) • u₀ + η := by
      rw [hΔ, sub_smul]
      abel
    rw [hsub_eq]
    calc euclidParamNorm ((t - 2 / lorentzQ u₀) • u₀ + η)
        ≤ euclidParamNorm ((t - 2 / lorentzQ u₀) • u₀) + euclidParamNorm η :=
          euclidParamNorm_add_le _ _
      _ = |t - 2 / lorentzQ u₀| * euclidParamNorm u₀ + euclidParamNorm η := by
          rw [euclidParamNorm_smul]
      _ ≤ ((2 * C₁ + 1) * H * ε₁) * M + ε₁ := by
          have hnn : 0 ≤ (2 * C₁ + 1) * H * ε₁ := by positivity
          nlinarith [euclidParamNorm_nonneg u₀, abs_nonneg (t - 2 / lorentzQ u₀)]
      _ = ((2 * C₁ + 1) * H * M + 1) * ε₁ := by ring

/-- Exact exponent check for Proposition 5.3 / Theorem 1.7(i): at `α = 11/100` and
`η₀, γ, κ ≤ 10⁻⁵`, `3/4 + η₀ + (4κ + 36γ + 5α)/4 + 1/1000 < 1 - α`. -/
theorem matching_exponent_gap (η₀ γ κ : ℝ)
    (hη : η₀ ≤ 1 / 100000) (hγ : γ ≤ 1 / 100000) (hκ : κ ≤ 1 / 100000) :
    let α : ℝ := 11 / 100
    let δ : ℝ := 4 * κ + 4 * γ
    (3 : ℝ) / 4 + η₀ + (δ + 32 * γ + 5 * α) / 4 + 1 / 1000 < 1 - α := by
  dsimp only
  linarith

private lemma paramToFin4_fin4ToParam (x : Fin 4 → ℝ) :
    paramToFin4 (fin4ToParam x) = x := by
  ext i
  fin_cases i <;> simp [paramToFin4, fin4ToParam]

private lemma fin4ToParam_paramToFin4 (u : Param 3) :
    fin4ToParam (paramToFin4 u) = u := by
  ext i
  · fin_cases i <;> simp [paramToFin4, fin4ToParam]
  · simp [paramToFin4, fin4ToParam]

private lemma fin4ToParam_add (x y : Fin 4 → ℝ) :
    fin4ToParam (x + y) = fin4ToParam x + fin4ToParam y := by
  ext i
  · fin_cases i <;> simp [fin4ToParam]
  · simp [fin4ToParam]

private lemma fin4ToParam_smul (c : ℝ) (x : Fin 4 → ℝ) :
    fin4ToParam (c • x) = c • fin4ToParam x := by
  ext i
  · fin_cases i <;> simp [fin4ToParam]
  · simp [fin4ToParam]

private lemma dotParam_eq_dotProduct (u v : Param 3) :
    dotParam u v = dotProduct (paramToFin4 u) (paramToFin4 v) := by
  unfold dotParam dotProduct paramToFin4
  rw [PiLp.inner_apply]
  simp [Fin.sum_univ_three, Fin.sum_univ_four]
  ring

private lemma euclidParamNorm_fin4ToParam_le (x : Fin 4 → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hx : ∀ i : Fin 4, |x i| ≤ B) :
    euclidParamNorm (fin4ToParam x) ≤ 2 * B := by
  rw [euclidParamNorm]
  have hnorm1 : ‖(fin4ToParam x).1‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [fin4ToParam, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
  have h2 : (fin4ToParam x).2 = x 3 := rfl
  rw [hnorm1, h2]
  have hsq : ∀ i : Fin 4, x i ^ 2 ≤ B ^ 2 := fun i => by
    have := hx i
    nlinarith [abs_nonneg (x i), sq_abs (x i)]
  have hsum : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 ≤ (2 * B) ^ 2 := by
    have h0 := hsq 0; have h1 := hsq 1; have h2' := hsq 2; have h3 := hsq 3
    linarith
  rw [Real.sqrt_le_left (by positivity)]
  exact hsum

private lemma det_fin4_bound (A : Matrix (Fin 4) (Fin 4) ℝ) (B : Fin 4 → ℝ)
    (_hB : ∀ i, 0 ≤ B i) (hA : ∀ i j, |A i j| ≤ B i) :
    |A.det| ≤ 24 * ∏ i : Fin 4, B i := by
  rw [Matrix.det_apply]
  have hterm : ∀ σ : Equiv.Perm (Fin 4),
      |Equiv.Perm.sign σ • ∏ i : Fin 4, A (σ i) i| ≤ ∏ i : Fin 4, B i := by
    intro σ
    rw [Units.smul_def, zsmul_eq_mul, abs_mul]
    have hsign : |((Equiv.Perm.sign σ : ℤ) : ℝ)| = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    rw [hsign, one_mul, Finset.abs_prod]
    calc ∏ i : Fin 4, |A (σ i) i|
        ≤ ∏ i : Fin 4, B (σ i) := by
          rw [Fin.prod_univ_four, Fin.prod_univ_four]
          have h0 := hA (σ 0) 0; have h1 := hA (σ 1) 1; have h2 := hA (σ 2) 2; have h3 := hA (σ 3) 3
          have p01 := mul_le_mul h0 h1 (abs_nonneg _) (le_trans (abs_nonneg _) h0)
          have p23 := mul_le_mul h2 h3 (abs_nonneg _) (le_trans (abs_nonneg _) h2)
          have p012 := mul_le_mul p01 h2 (abs_nonneg _) (mul_nonneg (le_trans (abs_nonneg _) h0) (le_trans (abs_nonneg _) h1))
          exact mul_le_mul p012 h3 (abs_nonneg _) (mul_nonneg (mul_nonneg (le_trans (abs_nonneg _) h0) (le_trans (abs_nonneg _) h1)) (le_trans (abs_nonneg _) h2))
      _ = ∏ i : Fin 4, B i := Equiv.prod_comp σ B
  calc |∑ σ : Equiv.Perm (Fin 4), Equiv.Perm.sign σ • ∏ i : Fin 4, A (σ i) i|
      ≤ ∑ σ : Equiv.Perm (Fin 4), |Equiv.Perm.sign σ • ∏ i : Fin 4, A (σ i) i| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin 4), ∏ i : Fin 4, B i :=
        Finset.sum_le_sum (fun σ _ => hterm σ)
    _ = 24 * ∏ i : Fin 4, B i := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        have hcard : Fintype.card (Equiv.Perm (Fin 4)) = 24 := by decide
        rw [hcard]; norm_num

private lemma det_fin4_perturb (A E : Matrix (Fin 4) (Fin 4) ℝ) (M r : ℝ)
    (hM : 0 ≤ M) (hr : 0 ≤ r)
    (hA : ∀ i j, |A i j| ≤ M)
    (hE : ∀ i j, |E i j| ≤ r)
    (hAE : ∀ i j, |(A + E) i j| ≤ M) :
    |(A + E).det - A.det| ≤ 96 * M ^ 3 * r := by
  let G : Fin 5 → Matrix (Fin 4) (Fin 4) ℝ := fun k i =>
    if (i : ℕ) < (k : ℕ) then (A + E) i else A i
  have hG0 : G 0 = A := by ext i j; simp [G]
  have hG4 : G 4 = A + E := by
    ext i j
    have hi : (i : ℕ) < 4 := i.isLt
    simp [G, hi]
  have hstep : ∀ (k : Fin 4),
      |(G k.succ).det - (G k.castSucc).det| ≤ 24 * M ^ 3 * r := by
    intro k
    have hupd : G k.succ = (G k.castSucc).updateRow k ((G k.castSucc) k + E k) := by
      ext i j
      by_cases hik : i = k
      · subst hik
        rw [Matrix.updateRow_self]
        have hlt1 : (i : ℕ) < (i.succ : ℕ) := by simp
        have hlt2 : ¬ ((i : ℕ) < (i.castSucc : ℕ)) := by simp
        change (if (i : ℕ) < (i.succ : ℕ) then (A + E) i else A i) j =
          (if (i : ℕ) < (i.castSucc : ℕ) then (A + E) i else A i) j + E i j
        rw [if_pos hlt1, if_neg hlt2]
        rfl
      · rw [Matrix.updateRow_ne hik]
        have hne : (i : ℕ) ≠ (k : ℕ) := fun h => hik (Fin.ext h)
        have hiff : (i : ℕ) < (k.succ : ℕ) ↔ (i : ℕ) < (k.castSucc : ℕ) := by
          simp only [Fin.val_succ, Fin.val_castSucc]; omega
        change (if (i : ℕ) < (k.succ : ℕ) then (A + E) i else A i) j =
          (if (i : ℕ) < (k.castSucc : ℕ) then (A + E) i else A i) j
        simp only [hiff]
    rw [hupd, Matrix.det_updateRow_add, Matrix.updateRow_eq_self]
    have hdiff : (G k.castSucc).det + ((G k.castSucc).updateRow k (E k)).det - (G k.castSucc).det =
        ((G k.castSucc).updateRow k (E k)).det := by ring
    rw [hdiff]
    let B : Fin 4 → ℝ := fun i => if i = k then r else M
    have hB_nn : ∀ i, 0 ≤ B i := fun i => by dsimp only [B]; split_ifs <;> assumption
    have hbound := det_fin4_bound ((G k.castSucc).updateRow k (E k)) B hB_nn (by
      intro i j
      dsimp only [B]
      by_cases hik : i = k
      · subst hik
        rw [if_pos rfl, Matrix.updateRow_self]
        exact hE i j
      · rw [if_neg hik, Matrix.updateRow_ne hik]
        change |(if (i : ℕ) < (k.castSucc : ℕ) then (A + E) i else A i) j| ≤ M
        by_cases hlt : (i : ℕ) < (k.castSucc : ℕ)
        · rw [if_pos hlt]; exact hAE i j
        · rw [if_neg hlt]; exact hA i j)
    have hprod : ∏ i : Fin 4, B i = M ^ 3 * r := by
      rw [Fin.prod_univ_four]
      fin_cases k
      · change (if (0 : Fin 4) = 0 then r else M) * (if (1 : Fin 4) = 0 then r else M) *
          (if (2 : Fin 4) = 0 then r else M) * (if (3 : Fin 4) = 0 then r else M) = M ^ 3 * r
        simp only [↓reduceIte, Fin.reduceEq]; ring
      · change (if (0 : Fin 4) = 1 then r else M) * (if (1 : Fin 4) = 1 then r else M) *
          (if (2 : Fin 4) = 1 then r else M) * (if (3 : Fin 4) = 1 then r else M) = M ^ 3 * r
        simp only [↓reduceIte, Fin.reduceEq]; ring
      · change (if (0 : Fin 4) = 2 then r else M) * (if (1 : Fin 4) = 2 then r else M) *
          (if (2 : Fin 4) = 2 then r else M) * (if (3 : Fin 4) = 2 then r else M) = M ^ 3 * r
        simp only [↓reduceIte, Fin.reduceEq]; ring
      · change (if (0 : Fin 4) = 3 then r else M) * (if (1 : Fin 4) = 3 then r else M) *
          (if (2 : Fin 4) = 3 then r else M) * (if (3 : Fin 4) = 3 then r else M) = M ^ 3 * r
        simp only [↓reduceIte, Fin.reduceEq]; ring
    rw [hprod] at hbound
    linarith
  have htel : (A + E).det - A.det =
      ((G 1).det - (G 0).det) + ((G 2).det - (G 1).det) +
      ((G 3).det - (G 2).det) + ((G 4).det - (G 3).det) := by
    rw [hG0, hG4]; ring
  rw [htel]
  have h0 : |(G 1).det - (G 0).det| ≤ 24 * M ^ 3 * r := hstep 0
  have h1 : |(G 2).det - (G 1).det| ≤ 24 * M ^ 3 * r := hstep 1
  have h2 : |(G 3).det - (G 2).det| ≤ 24 * M ^ 3 * r := hstep 2
  have h3 : |(G 4).det - (G 3).det| ≤ 24 * M ^ 3 * r := hstep 3
  calc |((G 1).det - (G 0).det) + ((G 2).det - (G 1).det) +
        ((G 3).det - (G 2).det) + ((G 4).det - (G 3).det)|
      ≤ |((G 1).det - (G 0).det) + ((G 2).det - (G 1).det) +
         ((G 3).det - (G 2).det)| + |(G 4).det - (G 3).det| := abs_add_le _ _
    _ ≤ |((G 1).det - (G 0).det) + ((G 2).det - (G 1).det)| +
        |(G 3).det - (G 2).det| + |(G 4).det - (G 3).det| := by
          linarith [abs_add_le (((G 1).det - (G 0).det) + ((G 2).det - (G 1).det)) ((G 3).det - (G 2).det)]
    _ ≤ |(G 1).det - (G 0).det| + |(G 2).det - (G 1).det| +
        |(G 3).det - (G 2).det| + |(G 4).det - (G 3).det| := by
          linarith [abs_add_le ((G 1).det - (G 0).det) ((G 2).det - (G 1).det)]
    _ ≤ 96 * M ^ 3 * r := by linarith

private lemma det_scaled_rows_last_col (L : Fin 4 → ℝ) (θ : Fin 4 → Space 3) (ε : ℝ) :
    (Matrix.of fun i : Fin 4 => L i • paramToFin4 (θ i, ε)).det =
      ε * (∏ i : Fin 4, L i) * (Matrix.of fun i : Fin 4 => paramToFin4 (θ i, 1)).det := by
  rw [Matrix.det_apply, Matrix.det_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  simp only [Units.smul_def, zsmul_eq_mul]
  have hprod : ∏ i : Fin 4, (Matrix.of fun k : Fin 4 => L k • paramToFin4 (θ k, ε)) (σ i) i =
      ε * (∏ i : Fin 4, L i) * ∏ i : Fin 4, (Matrix.of fun k : Fin 4 => paramToFin4 (θ k, 1)) (σ i) i := by
    have hL : ∏ i : Fin 4, L (σ i) = ∏ i : Fin 4, L i := Equiv.prod_comp σ L
    rw [← hL]
    simp only [Matrix.of_apply, Pi.smul_apply, smul_eq_mul, Fin.prod_univ_four, paramToFin4]
    change (L (σ 0) * (θ (σ 0) 0)) * (L (σ 1) * (θ (σ 1) 1)) *
        (L (σ 2) * (θ (σ 2) 2)) * (L (σ 3) * ε) =
      ε * (L (σ 0) * L (σ 1) * L (σ 2) * L (σ 3)) *
        ((θ (σ 0) 0) * (θ (σ 1) 1) * (θ (σ 2) 2) * 1)
    ring
  rw [hprod]
  ring

private lemma adjugate_fin4_bound (W : Matrix (Fin 4) (Fin 4) ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hW : ∀ i j, |W i j| ≤ M) (i j : Fin 4) :
    |W.adjugate i j| ≤ 24 * M ^ 3 := by
  rw [Matrix.adjugate_apply]
  let B : Fin 4 → ℝ := fun k => if k = j then 1 else M
  have hB_nn : ∀ k, 0 ≤ B k := fun k => by dsimp only [B]; split_ifs <;> linarith
  have hbound := det_fin4_bound (W.updateRow j (Pi.single i 1)) B hB_nn (by
    intro k c
    dsimp only [B]
    by_cases hkj : k = j
    · subst hkj
      simp only [↓reduceIte, Matrix.updateRow_self]
      by_cases hci : c = i
      · subst hci; simp
      · simp [Pi.single_eq_of_ne hci]
    · simp only [hkj, ↓reduceIte, Matrix.updateRow_ne hkj]
      exact hW k c)
  have hprod : ∏ k : Fin 4, B k = M ^ 3 := by
    fin_cases j <;> simp [B, Fin.prod_univ_four] <;> ring
  rw [hprod] at hbound
  exact hbound

/-- **Lemma 5.1 (`lem:four-light-cone`)**: Unconditional four-light-cone two-ball
localization in `ℝ^{3+1}`. Note that with the uniform margin `δ + 16γ + 5α/2 ≤ 2/5`,
both the scale threshold `H₀` and the constant `C_ball` depend ONLY on `(C₀, C₁, c₀)`. -/
theorem lem_5_1_four_light_cone
    (C₀ C₁ c₀ : ℝ) (hC₀ : 1 ≤ C₀) (hC₁ : 1 ≤ C₁) (hc₀ : 0 < c₀) :
    ∃ H₀ C_ball : ℝ, 2 ≤ H₀ ∧ 0 < C_ball ∧
      ∀ (H γ δ α : ℝ),
        H₀ ≤ H →
        0 < γ → 0 < δ → 0 < α →
        δ + 16 * γ + 5 * α / 2 ≤ 2 / 5 →
        ∀ (P : Fin 4 → Param 3) (Q : Param 3) (ε : ℝ),
          (ε = 1 ∨ ε = -1) →
          (∀ i : Fin 4, P i ∈ paramBall 0 (C₀ * H)) →
          Q ∈ paramBall 0 (C₀ * H) →
          (∀ i : Fin 4,
            (1 / 2 : ℝ) * H ^ (1 - 4 * γ) ≤ ‖(P i).1 - Q.1‖ ∧
            ‖(P i).1 - Q.1‖ ≤ 4 * C₀ * H ∧
            |((P i).2 - Q.2) + ε * ‖(P i).1 - Q.1‖| ≤ C₁ * H ^ δ) →
          let θt : Fin 4 → Space 3 := fun i => (‖(P i).1 - Q.1‖⁻¹) • ((P i).1 - Q.1)
          let M_dir : Matrix (Fin 4) (Fin 4) ℝ := fun i => paramToFin4 (θt i, 1)
          c₀ * H ^ (-(5 : ℝ) * α / 2) ≤ |M_dir.det| →
          ∃ u₀ : Param 3,
            ∀ Q' : Param 3,
              Q' ∈ paramBall 0 (C₀ * H) →
              (∀ i : Fin 4, |((P i).2 - Q'.2) + ε * ‖(P i).1 - Q'.1‖| ≤ C₁ * H ^ δ) →
              let R_ball : ℝ := C_ball * H ^ (δ + 32 * γ + 5 * α)
              euclidParamNorm (Q' - Q) ≤ R_ball ∨
                (lorentzQ u₀ ≠ 0 ∧
                  euclidParamNorm (Q' - (Q + (2 / lorentzQ u₀) • u₀)) ≤ R_ball) := by
  let C_inv : ℝ := (32 / c₀) * 24 * 64 * C₀ ^ 3
  let K_pert : ℝ := (32 / c₀) * 6144 * C₀ ^ 3 * C₁
  let K_eta : ℝ := 32 * C_inv * C₀ * C₁
  let H₀ : ℝ := max 2 (max ((K_pert + 1) ^ ((5 : ℝ) / 3)) ((K_eta + 1) ^ ((5 : ℝ) / 3)))
  let C_ball : ℝ := ((2 * (2 * C₀ + 1) + 1) * (8 * C_inv) + 1) * K_eta
  have hCinv_pos : 0 < C_inv := by positivity
  have hKpert_pos : 0 < K_pert := by positivity
  have hKeta_pos : 0 < K_eta := by positivity
  refine ⟨H₀, C_ball, le_max_left _ _, by positivity, ?_⟩
  intro H γ δ α hH hγ hδ hα hmargin P Q ε hε hPball hQball hPa
  dsimp only
  intro hdet
  have hH2 : 2 ≤ H := le_trans (le_max_left _ _) hH
  have hHpos : 0 < H := by linarith
  have hH1 : 1 ≤ H := by linarith
  have hε_sq : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hε_abs : |ε| = 1 := by rcases hε with rfl | rfl <;> norm_num
  -- Bound H^{3/5} ≥ K_pert + 1 and H^{3/5} ≥ K_eta + 1
  have hH35_pert : K_pert + 1 ≤ H ^ ((3 : ℝ) / 5) := by
    have h1 : (K_pert + 1) ^ ((5 : ℝ) / 3) ≤ H :=
      le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hH
    have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 3 / 5)
    rw [← Real.rpow_mul (by positivity)] at h2
    norm_num at h2
    exact h2
  have hH35_eta : K_eta + 1 ≤ H ^ ((3 : ℝ) / 5) := by
    have h1 : (K_eta + 1) ^ ((5 : ℝ) / 3) ≤ H :=
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hH
    have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 3 / 5)
    rw [← Real.rpow_mul (by positivity)] at h2
    norm_num at h2
    exact h2
  -- Setup matrices W, W₀, E
  let L : Fin 4 → ℝ := fun i => ‖(P i).1 - Q.1‖
  let θt : Fin 4 → Space 3 := fun i => (L i)⁻¹ • ((P i).1 - Q.1)
  let w : Fin 4 → Param 3 := fun i => ((P i).1 - Q.1, Q.2 - (P i).2)
  let W : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i => paramToFin4 (w i)
  let W₀ : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i => L i • paramToFin4 (θt i, ε)
  let E : Matrix (Fin 4) (Fin 4) ℝ := W - W₀
  have hLpos : ∀ i : Fin 4, 0 < L i := fun i => by
    have h1 := (hPa i).1
    have h2 : (0 : ℝ) < (1 / 2 : ℝ) * H ^ (1 - 4 * γ) := by positivity
    linarith
  have hW_eq : W₀ + E = W := add_sub_cancel W₀ W
  -- Helper to extract spatial & radius bounds from paramBall
  have hball_coord : ∀ R : Param 3, R ∈ paramBall 0 (C₀ * H) →
      ‖R.1‖ ≤ C₀ * H ∧ |R.2| ≤ C₀ * H := by
    intro R hR
    simp only [paramBall, Set.mem_ofPred_eq, sub_zero, euclidParamNorm] at hR
    constructor
    · have hle : ‖R.1‖ ≤ Real.sqrt (‖R.1‖ ^ 2 + R.2 ^ 2) := by
        calc ‖R.1‖ = Real.sqrt (‖R.1‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
          _ ≤ Real.sqrt (‖R.1‖ ^ 2 + R.2 ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg R.2])
      linarith
    · have hle : |R.2| ≤ Real.sqrt (‖R.1‖ ^ 2 + R.2 ^ 2) := by
        calc |R.2| = Real.sqrt (R.2 ^ 2) := (Real.sqrt_sq_eq_abs _).symm
          _ ≤ Real.sqrt (‖R.1‖ ^ 2 + R.2 ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖R.1‖])
      linarith
  have hW_entry : ∀ i j : Fin 4, |W i j| ≤ 4 * C₀ * H := by
    intro i j
    have hPi := hball_coord (P i) (hPball i)
    have hQi := hball_coord Q hQball
    have hdiff_sp : ‖(P i).1 - Q.1‖ ≤ 2 * C₀ * H :=
      le_trans (norm_sub_le _ _) (by linarith)
    have hdiff_rad : |Q.2 - (P i).2| ≤ 2 * C₀ * H := by
      calc |Q.2 - (P i).2| ≤ |Q.2| + |(P i).2| := abs_sub _ _
        _ ≤ 2 * C₀ * H := by linarith
    have hC0H : 0 ≤ C₀ * H := by positivity
    fin_cases j
    · have hc : |((P i).1 - Q.1) 0| ≤ ‖(P i).1 - Q.1‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ((P i).1 - Q.1) (0 : Fin 3)
      change |((P i).1 - Q.1) 0| ≤ 4 * C₀ * H
      linarith
    · have hc : |((P i).1 - Q.1) 1| ≤ ‖(P i).1 - Q.1‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ((P i).1 - Q.1) (1 : Fin 3)
      change |((P i).1 - Q.1) 1| ≤ 4 * C₀ * H
      linarith
    · have hc : |((P i).1 - Q.1) 2| ≤ ‖(P i).1 - Q.1‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ((P i).1 - Q.1) (2 : Fin 3)
      change |((P i).1 - Q.1) 2| ≤ 4 * C₀ * H
      linarith
    · change |Q.2 - (P i).2| ≤ 4 * C₀ * H
      linarith
  have hW0_entry : ∀ i j : Fin 4, |W₀ i j| ≤ 4 * C₀ * H := by
    intro i j
    have hLi : L i ≤ 4 * C₀ * H := (hPa i).2.1
    have hLne : L i ≠ 0 := ne_of_gt (hLpos i)
    have hLsmul : ∀ k : Fin 3, L i * (θt i k) = ((P i).1 - Q.1) k := fun k => by
      simp only [θt, PiLp.smul_apply, smul_eq_mul]
      field_simp [hLne]
    fin_cases j
    · change |L i * (θt i 0)| ≤ 4 * C₀ * H
      rw [hLsmul 0]
      have hc : |((P i).1 - Q.1) 0| ≤ L i := by
        simpa [L, Real.norm_eq_abs] using PiLp.norm_apply_le ((P i).1 - Q.1) (0 : Fin 3)
      linarith
    · change |L i * (θt i 1)| ≤ 4 * C₀ * H
      rw [hLsmul 1]
      have hc : |((P i).1 - Q.1) 1| ≤ L i := by
        simpa [L, Real.norm_eq_abs] using PiLp.norm_apply_le ((P i).1 - Q.1) (1 : Fin 3)
      linarith
    · change |L i * (θt i 2)| ≤ 4 * C₀ * H
      rw [hLsmul 2]
      have hc : |((P i).1 - Q.1) 2| ≤ L i := by
        simpa [L, Real.norm_eq_abs] using PiLp.norm_apply_le ((P i).1 - Q.1) (2 : Fin 3)
      linarith
    · change |L i * ε| ≤ 4 * C₀ * H
      rw [abs_mul, hε_abs, mul_one, abs_of_pos (hLpos i)]
      exact hLi
  have hE_entry : ∀ i j : Fin 4, |E i j| ≤ C₁ * H ^ δ := by
    intro i j
    have hLne : L i ≠ 0 := ne_of_gt (hLpos i)
    have hLsmul : ∀ k : Fin 3, L i * (θt i k) = ((P i).1 - Q.1) k := fun k => by
      simp only [θt, PiLp.smul_apply, smul_eq_mul]
      field_simp [hLne]
    fin_cases j
    · change |((P i).1 - Q.1) 0 - L i * (θt i 0)| ≤ C₁ * H ^ δ
      rw [hLsmul 0, sub_self, abs_zero]; positivity
    · change |((P i).1 - Q.1) 1 - L i * (θt i 1)| ≤ C₁ * H ^ δ
      rw [hLsmul 1, sub_self, abs_zero]; positivity
    · change |((P i).1 - Q.1) 2 - L i * (θt i 2)| ≤ C₁ * H ^ δ
      rw [hLsmul 2, sub_self, abs_zero]; positivity
    · change |(Q.2 - (P i).2) - L i * ε| ≤ C₁ * H ^ δ
      have h3 : (Q.2 - (P i).2) - L i * ε = -(((P i).2 - Q.2) + ε * L i) := by ring
      rw [h3, abs_neg]
      exact (hPa i).2.2
  -- Lower bound on |W₀.det|
  have hW0_det : (c₀ / 16) * H ^ (4 - 16 * γ - 5 * α / 2) ≤ |W₀.det| := by
    have hdet_eq : W₀.det = ε * (∏ i : Fin 4, L i) * (Matrix.of fun i : Fin 4 => paramToFin4 (θt i, 1)).det :=
      det_scaled_rows_last_col L θt ε
    rw [hdet_eq, abs_mul, abs_mul, hε_abs, one_mul]
    have hprod_L : (1 / 16 : ℝ) * H ^ (4 - 16 * γ) ≤ |∏ i : Fin 4, L i| := by
      rw [abs_of_pos (Finset.prod_pos fun i _ => hLpos i)]
      have hle : ∏ _i : Fin 4, ((1 / 2 : ℝ) * H ^ (1 - 4 * γ)) ≤ ∏ i : Fin 4, L i := by
        rw [Fin.prod_univ_four, Fin.prod_univ_four]
        have h0 := (hPa 0).1; have h1 := (hPa 1).1; have h2 := (hPa 2).1; have h3 := (hPa 3).1
        have hnn : 0 ≤ (1 / 2 : ℝ) * H ^ (1 - 4 * γ) := by positivity
        have p01 := mul_le_mul h0 h1 hnn (le_trans hnn h0)
        have p012 := mul_le_mul p01 h2 hnn (mul_nonneg (le_trans hnn h0) (le_trans hnn h1))
        exact mul_le_mul p012 h3 hnn (mul_nonneg (mul_nonneg (le_trans hnn h0) (le_trans hnn h1)) (le_trans hnn h2))
      have hpow : ∏ _i : Fin 4, ((1 / 2 : ℝ) * H ^ (1 - 4 * γ)) =
          (1 / 16 : ℝ) * H ^ (4 - 16 * γ) := by
        simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow]
        have hrp : (H ^ (1 - 4 * γ)) ^ (4 : ℕ) = H ^ (4 - 16 * γ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hHpos.le]
          congr 1; norm_num; ring
        rw [hrp]; norm_num
      linarith
    have hMdir_eq : (Matrix.of fun i : Fin 4 => paramToFin4 (θt i, 1)).det =
        (show Matrix (Fin 4) (Fin 4) ℝ from fun i => paramToFin4 (θt i, 1)).det := rfl
    rw [hMdir_eq]
    have hmul : ((1 / 16 : ℝ) * H ^ (4 - 16 * γ)) * (c₀ * H ^ (-(5 : ℝ) * α / 2)) ≤
        |∏ i : Fin 4, L i| * |(show Matrix (Fin 4) (Fin 4) ℝ from fun i => paramToFin4 (θt i, 1)).det| :=
      mul_le_mul hprod_L hdet (by positivity) (abs_nonneg _)
    have hrew : ((1 / 16 : ℝ) * H ^ (4 - 16 * γ)) * (c₀ * H ^ (-(5 : ℝ) * α / 2)) =
        (c₀ / 16) * H ^ (4 - 16 * γ - 5 * α / 2) := by
      have hrp : H ^ (4 - 16 * γ) * H ^ (-(5 : ℝ) * α / 2) = H ^ (4 - 16 * γ - 5 * α / 2) := by
        rw [← Real.rpow_add hHpos]; congr 1; ring
      calc ((1 / 16 : ℝ) * H ^ (4 - 16 * γ)) * (c₀ * H ^ (-(5 : ℝ) * α / 2))
          = (c₀ / 16) * (H ^ (4 - 16 * γ) * H ^ (-(5 : ℝ) * α / 2)) := by ring
        _ = (c₀ / 16) * H ^ (4 - 16 * γ - 5 * α / 2) := by rw [hrp]
    linarith
  -- Perturbation bound |W.det - W₀.det| ≤ (c₀ / 32) * H^{4 - 16γ - 5α/2}
  have hpert : |W.det - W₀.det| ≤ (c₀ / 32) * H ^ (4 - 16 * γ - 5 * α / 2) := by
    have h1 := det_fin4_perturb W₀ E (4 * C₀ * H) (C₁ * H ^ δ) (by positivity) (by positivity)
      hW0_entry hE_entry (by rw [hW_eq]; exact hW_entry)
    rw [hW_eq] at h1
    have h2 : 96 * (4 * C₀ * H) ^ 3 * (C₁ * H ^ δ) =
        6144 * C₀ ^ 3 * C₁ * H ^ (3 + δ) := by
      have hH3 : H ^ 3 * H ^ δ = H ^ (3 + δ) := by
        rw [← Real.rpow_natCast H 3, ← Real.rpow_add hHpos]; norm_num
      calc 96 * (4 * C₀ * H) ^ 3 * (C₁ * H ^ δ)
          = 6144 * C₀ ^ 3 * C₁ * (H ^ 3 * H ^ δ) := by ring
        _ = 6144 * C₀ ^ 3 * C₁ * H ^ (3 + δ) := by rw [hH3]
    rw [h2] at h1
    have hexp : 3 + δ + 3 / 5 ≤ 4 - 16 * γ - 5 * α / 2 := by linarith
    have hpow : H ^ (3 + δ) * H ^ ((3 : ℝ) / 5) ≤ H ^ (4 - 16 * γ - 5 * α / 2) := by
      rw [← Real.rpow_add hHpos]
      exact Real.rpow_le_rpow_of_exponent_le hH1 hexp
    have h3 : 6144 * C₀ ^ 3 * C₁ * H ^ (3 + δ) ≤ (c₀ / 32) * H ^ (4 - 16 * γ - 5 * α / 2) := by
      have hmul1 : (6144 * C₀ ^ 3 * C₁) ≤ (c₀ / 32) * H ^ ((3 : ℝ) / 5) := by
        have hk : 6144 * C₀ ^ 3 * C₁ = (c₀ / 32) * K_pert := by
          dsimp only [K_pert]; field_simp [ne_of_gt hc₀]
        rw [hk]
        have : K_pert ≤ H ^ ((3 : ℝ) / 5) := by linarith
        exact mul_le_mul_of_nonneg_left this (by positivity)
      calc 6144 * C₀ ^ 3 * C₁ * H ^ (3 + δ)
          ≤ ((c₀ / 32) * H ^ ((3 : ℝ) / 5)) * H ^ (3 + δ) :=
            mul_le_mul_of_nonneg_right hmul1 (by positivity)
        _ = (c₀ / 32) * (H ^ (3 + δ) * H ^ ((3 : ℝ) / 5)) := by ring
        _ ≤ (c₀ / 32) * H ^ (4 - 16 * γ - 5 * α / 2) :=
            mul_le_mul_of_nonneg_left hpow (by positivity)
    exact le_trans h1 h3
  have hW_det_lb : (c₀ / 32) * H ^ (4 - 16 * γ - 5 * α / 2) ≤ |W.det| := by
    have htri : |W₀.det| - |W.det| ≤ |W.det - W₀.det| := by
      have := abs_sub_abs_le_abs_sub W₀.det W.det
      rw [abs_sub_comm] at this
      exact this
    linarith
  have hW_det_ne : W.det ≠ 0 := by
    intro h0
    rw [h0, abs_zero] at hW_det_lb
    have : (0 : ℝ) < (c₀ / 32) * H ^ (4 - 16 * γ - 5 * α / 2) := by positivity
    linarith
  have hW_unit : IsUnit W.det := isUnit_iff_ne_zero.mpr hW_det_ne
  -- Entrywise bound on W⁻¹ = W.det⁻¹ • W.adjugate
  have hWinv_entry : ∀ i j : Fin 4,
      |W⁻¹ i j| ≤ C_inv * H ^ (-1 + 16 * γ + 5 * α / 2) := by
    intro i j
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, abs_mul, Ring.inverse_eq_inv', abs_inv]
    have hadj := adjugate_fin4_bound W (4 * C₀ * H) (by positivity) hW_entry i j
    have hadj' : |W.adjugate i j| ≤ 24 * 64 * C₀ ^ 3 * H ^ (3 : ℝ) := by
      have hH3 : H ^ (3 : ℝ) = H ^ (3 : ℕ) := Real.rpow_natCast H 3
      rw [hH3]; linarith [show (4 * C₀ * H) ^ 3 = 64 * C₀ ^ 3 * H ^ 3 by ring]
    have hinv_det : |W.det|⁻¹ ≤ ((c₀ / 32) * H ^ (4 - 16 * γ - 5 * α / 2))⁻¹ :=
      inv_anti₀ (by positivity) hW_det_lb
    calc |W.det|⁻¹ * |W.adjugate i j|
        ≤ ((c₀ / 32) * H ^ (4 - 16 * γ - 5 * α / 2))⁻¹ * (24 * 64 * C₀ ^ 3 * H ^ (3 : ℝ)) :=
          mul_le_mul hinv_det hadj' (abs_nonneg _) (by positivity)
      _ = C_inv * H ^ (-1 + 16 * γ + 5 * α / 2) := by
          rw [mul_inv, ← Real.rpow_neg hHpos.le]
          have hrp : H ^ (-(4 - 16 * γ - 5 * α / 2)) * H ^ (3 : ℝ) =
              H ^ (-1 + 16 * γ + 5 * α / 2) := by
            rw [← Real.rpow_add hHpos]; congr 1; ring
          calc (c₀ / 32)⁻¹ * H ^ (-(4 - 16 * γ - 5 * α / 2)) * (24 * 64 * C₀ ^ 3 * H ^ (3 : ℝ))
              = ((32 / c₀) * 24 * 64 * C₀ ^ 3) * (H ^ (-(4 - 16 * γ - 5 * α / 2)) * H ^ (3 : ℝ)) := by
                field_simp [ne_of_gt hc₀]
            _ = C_inv * H ^ (-1 + 16 * γ + 5 * α / 2) := by rw [hrp]
  -- Helper: bound on euclidParamNorm (fin4ToParam (W⁻¹.mulVec v))
  have hWinv_vec : ∀ (v : Fin 4 → ℝ) (B : ℝ), 0 ≤ B → (∀ j : Fin 4, |v j| ≤ B) →
      euclidParamNorm (fin4ToParam (W⁻¹.mulVec v)) ≤
        8 * C_inv * B * H ^ (-1 + 16 * γ + 5 * α / 2) := by
    intro v B hB hv
    have hentry : ∀ i : Fin 4, |(W⁻¹.mulVec v) i| ≤ 4 * C_inv * B * H ^ (-1 + 16 * γ + 5 * α / 2) := by
      intro i
      rw [Matrix.mulVec, dotProduct]
      calc |∑ j : Fin 4, W⁻¹ i j * v j|
          ≤ ∑ j : Fin 4, |W⁻¹ i j * v j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j : Fin 4, (C_inv * H ^ (-1 + 16 * γ + 5 * α / 2)) * B := by
            apply Finset.sum_le_sum
            intro j _
            rw [abs_mul]
            exact mul_le_mul (hWinv_entry i j) (hv j) (abs_nonneg _) (by positivity)
        _ = 4 * C_inv * B * H ^ (-1 + 16 * γ + 5 * α / 2) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have h2 := euclidParamNorm_fin4ToParam_le (W⁻¹.mulVec v)
      (4 * C_inv * B * H ^ (-1 + 16 * γ + 5 * α / 2)) (by positivity) hentry
    linarith
  -- Choose u₀ := fin4ToParam (W⁻¹ *ᵥ 1) (depends ONLY on P, Q!)
  let ones : Fin 4 → ℝ := fun _ => 1
  let u₀ : Param 3 := fin4ToParam (W⁻¹.mulVec ones)
  refine ⟨u₀, ?_⟩
  intro Q' hQ'ball hQ'cones
  let Δ : Param 3 := Q' - Q
  -- Bound |lorentzQ (Q - P i)| and |lorentzQ (Q' - P i)| by 4 C₀ C₁ H^{1 + δ}
  have hlq_bound : ∀ R : Param 3, R ∈ paramBall 0 (C₀ * H) →
      (∀ i : Fin 4, |((P i).2 - R.2) + ε * ‖(P i).1 - R.1‖| ≤ C₁ * H ^ δ) →
      ∀ i : Fin 4, |lorentzQ (R - P i)| ≤ 4 * C₀ * C₁ * H ^ (1 + δ) := by
    intro R hR hRcones i
    have hPi := hball_coord (P i) (hPball i)
    have hRi := hball_coord R hR
    have hsp : ‖(P i).1 - R.1‖ ≤ 2 * C₀ * H := le_trans (norm_sub_le _ _) (by linarith)
    have hrad : |(P i).2 - R.2| ≤ 2 * C₀ * H := by
      calc |(P i).2 - R.2| ≤ |(P i).2| + |R.2| := abs_sub _ _
        _ ≤ 2 * C₀ * H := by linarith
    have hfac : lorentzQ (R - P i) =
        (‖(P i).1 - R.1‖ + ε * ((P i).2 - R.2)) * (‖(P i).1 - R.1‖ - ε * ((P i).2 - R.2)) := by
      unfold lorentzQ
      have h1 : (R - P i).1 = R.1 - (P i).1 := rfl
      have h2 : (R - P i).2 = R.2 - (P i).2 := rfl
      rw [h1, h2, norm_sub_rev]
      calc ‖(P i).1 - R.1‖ ^ 2 - (R.2 - (P i).2) ^ 2
          = ‖(P i).1 - R.1‖ ^ 2 - ε ^ 2 * ((P i).2 - R.2) ^ 2 := by rw [hε_sq]; ring
        _ = (‖(P i).1 - R.1‖ + ε * ((P i).2 - R.2)) * (‖(P i).1 - R.1‖ - ε * ((P i).2 - R.2)) := by ring
    rw [hfac, abs_mul]
    have ha : |‖(P i).1 - R.1‖ + ε * ((P i).2 - R.2)| ≤ C₁ * H ^ δ := by
      have heq : ‖(P i).1 - R.1‖ + ε * ((P i).2 - R.2) =
          ε * (((P i).2 - R.2) + ε * ‖(P i).1 - R.1‖) := by
        calc ‖(P i).1 - R.1‖ + ε * ((P i).2 - R.2)
            = ε ^ 2 * ‖(P i).1 - R.1‖ + ε * ((P i).2 - R.2) := by rw [hε_sq, one_mul]
          _ = ε * (((P i).2 - R.2) + ε * ‖(P i).1 - R.1‖) := by ring
      rw [heq, abs_mul, hε_abs, one_mul]
      exact hRcones i
    have hb : |‖(P i).1 - R.1‖ - ε * ((P i).2 - R.2)| ≤ 4 * C₀ * H := by
      calc |‖(P i).1 - R.1‖ - ε * ((P i).2 - R.2)|
          ≤ |‖(P i).1 - R.1‖| + |ε * ((P i).2 - R.2)| := abs_sub _ _
        _ = ‖(P i).1 - R.1‖ + |(P i).2 - R.2| := by
            rw [abs_of_nonneg (norm_nonneg _), abs_mul, hε_abs, one_mul]
        _ ≤ 4 * C₀ * H := by linarith
    have hH1d : H ^ δ * H = H ^ (1 + δ) := by
      rw [← Real.rpow_add_one (ne_of_gt hHpos)]
      congr 1; ring
    calc |‖(P i).1 - R.1‖ + ε * ((P i).2 - R.2)| * |‖(P i).1 - R.1‖ - ε * ((P i).2 - R.2)|
        ≤ (C₁ * H ^ δ) * (4 * C₀ * H) := mul_le_mul ha hb (abs_nonneg _) (by positivity)
      _ = 4 * C₀ * C₁ * (H ^ δ * H) := by ring
      _ = 4 * C₀ * C₁ * H ^ (1 + δ) := by rw [hH1d]
  -- Define error vector e and solve Δ = t • u₀ + η
  let e : Fin 4 → ℝ := fun i => lorentzQ (Q - P i) - lorentzQ (Q' - P i)
  have he_bound : ∀ i : Fin 4, |e i| ≤ 8 * C₀ * C₁ * H ^ (1 + δ) := fun i => by
    calc |lorentzQ (Q - P i) - lorentzQ (Q' - P i)|
        ≤ |lorentzQ (Q - P i)| + |lorentzQ (Q' - P i)| := abs_sub _ _
      _ ≤ 4 * C₀ * C₁ * H ^ (1 + δ) + 4 * C₀ * C₁ * H ^ (1 + δ) :=
          add_le_add (hlq_bound Q hQball (fun j => (hPa j).2.2) i)
            (hlq_bound Q' hQ'ball hQ'cones i)
      _ = 8 * C₀ * C₁ * H ^ (1 + δ) := by ring
  let t : ℝ := (1 / 2 : ℝ) * lorentzQ Δ
  let η : Param 3 := fin4ToParam ((1 / 2 : ℝ) • W⁻¹.mulVec e)
  have hsys : (2 : ℝ) • (W.mulVec (paramToFin4 Δ)) = lorentzQ Δ • ones + e := by
    ext i
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, ones, mul_one, Matrix.mulVec, W,
      Matrix.of_apply]
    have hid := light_cone_subtraction_identity (P i) Q Q'
    dsimp only at hid
    rw [← dotParam_eq_dotProduct]
    dsimp only [e, Δ, w]
    linarith
  have hΔ_eq : Δ = t • u₀ + η := by
    have hinv_mul : W⁻¹.mulVec (W.mulVec (paramToFin4 Δ)) = paramToFin4 Δ := by
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul W hW_unit, Matrix.one_mulVec]
    have hmul : (2 : ℝ) • paramToFin4 Δ = lorentzQ Δ • W⁻¹.mulVec ones + W⁻¹.mulVec e := by
      calc (2 : ℝ) • paramToFin4 Δ
          = (2 : ℝ) • W⁻¹.mulVec (W.mulVec (paramToFin4 Δ)) := by rw [hinv_mul]
        _ = W⁻¹.mulVec ((2 : ℝ) • W.mulVec (paramToFin4 Δ)) := by rw [Matrix.mulVec_smul]
        _ = W⁻¹.mulVec (lorentzQ Δ • ones + e) := by rw [hsys]
        _ = lorentzQ Δ • W⁻¹.mulVec ones + W⁻¹.mulVec e := by
            rw [Matrix.mulVec_add, Matrix.mulVec_smul]
    have hdiv : paramToFin4 Δ = t • W⁻¹.mulVec ones + (1 / 2 : ℝ) • W⁻¹.mulVec e := by
      ext i
      have hi := congrFun hmul i
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul] at hi ⊢
      dsimp only [t]
      linarith
    calc Δ = fin4ToParam (paramToFin4 Δ) := (fin4ToParam_paramToFin4 Δ).symm
      _ = fin4ToParam (t • W⁻¹.mulVec ones + (1 / 2 : ℝ) • W⁻¹.mulVec e) := by rw [hdiv]
      _ = t • u₀ + η := by rw [fin4ToParam_add, fin4ToParam_smul]
  -- Bounds on u₀, η, and |t| * euclidParamNorm u₀
  let M_u0 : ℝ := 8 * C_inv * H ^ (-1 + 16 * γ + 5 * α / 2)
  let ε₁ : ℝ := K_eta * H ^ (δ + 16 * γ + 5 * α / 2)
  have hu₀_bound : euclidParamNorm u₀ ≤ M_u0 := by
    have h := hWinv_vec ones 1 (by norm_num) (fun _ => by simp [ones])
    simpa [u₀, M_u0] using h
  have hη_bound : euclidParamNorm η ≤ ε₁ := by
    have h1 : η = (1 / 2 : ℝ) • fin4ToParam (W⁻¹.mulVec e) := fin4ToParam_smul _ _
    rw [h1, euclidParamNorm_smul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have h2 := hWinv_vec e (8 * C₀ * C₁ * H ^ (1 + δ)) (by positivity) he_bound
    have hrp : H ^ (1 + δ) * H ^ (-1 + 16 * γ + 5 * α / 2) = H ^ (δ + 16 * γ + 5 * α / 2) := by
      rw [← Real.rpow_add hHpos]; congr 1; ring
    calc (1 / 2 : ℝ) * euclidParamNorm (fin4ToParam (W⁻¹.mulVec e))
        ≤ (1 / 2 : ℝ) * (8 * C_inv * (8 * C₀ * C₁ * H ^ (1 + δ)) * H ^ (-1 + 16 * γ + 5 * α / 2)) :=
          mul_le_mul_of_nonneg_left h2 (by norm_num)
      _ = K_eta * (H ^ (1 + δ) * H ^ (-1 + 16 * γ + 5 * α / 2)) := by dsimp only [K_eta]; ring
      _ = ε₁ := by rw [hrp]
  have hε₁_le_H : ε₁ ≤ H := by
    have hpow : H ^ (δ + 16 * γ + 5 * α / 2) * H ^ ((3 : ℝ) / 5) ≤ H := by
      rw [← Real.rpow_add hHpos]
      calc H ^ (δ + 16 * γ + 5 * α / 2 + 3 / 5)
          ≤ H ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hH1 (by linarith)
        _ = H := Real.rpow_one H
    have hK : K_eta ≤ H ^ ((3 : ℝ) / 5) := by linarith
    calc ε₁ = K_eta * H ^ (δ + 16 * γ + 5 * α / 2) := rfl
      _ ≤ H ^ ((3 : ℝ) / 5) * H ^ (δ + 16 * γ + 5 * α / 2) :=
          mul_le_mul_of_nonneg_right hK (by positivity)
      _ = H ^ (δ + 16 * γ + 5 * α / 2) * H ^ ((3 : ℝ) / 5) := by ring
      _ ≤ H := hpow
  have hΔ_bound : euclidParamNorm Δ ≤ 2 * C₀ * H := by
    have hQ'n : euclidParamNorm Q' < C₀ * H := by
      simpa [paramBall] using hQ'ball
    have hQn : euclidParamNorm Q < C₀ * H := by
      simpa [paramBall] using hQball
    have hneg : euclidParamNorm (-Q) = euclidParamNorm Q := by
      have : (-Q : Param 3) = (-1 : ℝ) • Q := by ext <;> simp
      rw [this, euclidParamNorm_smul]; norm_num
    have htri : euclidParamNorm (Q' - Q) ≤ euclidParamNorm Q' + euclidParamNorm (-Q) := by
      simpa [sub_eq_add_neg] using euclidParamNorm_add_le Q' (-Q)
    linarith
  have ht_bound : |t| * euclidParamNorm u₀ ≤ (2 * C₀ + 1) * H := by
    have h1 : t • u₀ = Δ + -η := by rw [hΔ_eq]; ext <;> simp
    have h2 : |t| * euclidParamNorm u₀ = euclidParamNorm (t • u₀) :=
      (euclidParamNorm_smul t u₀).symm
    have hneg_η : euclidParamNorm (-η) = euclidParamNorm η := by
      have : (-η : Param 3) = (-1 : ℝ) • η := by ext <;> simp
      rw [this, euclidParamNorm_smul]; norm_num
    rw [h2, h1]
    have h3 := euclidParamNorm_add_le Δ (-η)
    rw [hneg_η] at h3
    linarith
  -- Invoke unconditional_two_ball_localization!
  have hloc := unconditional_two_ball_localization Δ u₀ η t H (2 * C₀ + 1) M_u0 ε₁
    hHpos (by positivity) (by positivity) (by positivity) hε₁_le_H
    hΔ_eq (by dsimp only [t]; ring) ht_bound hη_bound hu₀_bound
  have hrad_le : ((2 * (2 * C₀ + 1) + 1) * H * M_u0 + 1) * ε₁ ≤
      C_ball * H ^ (δ + 32 * γ + 5 * α) := by
    have hHM : H * M_u0 = 8 * C_inv * H ^ (16 * γ + 5 * α / 2) := by
      have hrp : H * H ^ (-1 + 16 * γ + 5 * α / 2) = H ^ (16 * γ + 5 * α / 2) := by
        rw [mul_comm, ← Real.rpow_add_one (ne_of_gt hHpos)]
        congr 1; ring
      calc H * M_u0 = 8 * C_inv * (H * H ^ (-1 + 16 * γ + 5 * α / 2)) := by dsimp only [M_u0]; ring
        _ = 8 * C_inv * H ^ (16 * γ + 5 * α / 2) := by rw [hrp]
    have h1le : (1 : ℝ) ≤ H ^ (16 * γ + 5 * α / 2) := Real.one_le_rpow hH1 (by positivity)
    have hfac1 : (2 * (2 * C₀ + 1) + 1) * H * M_u0 + 1 ≤
        ((2 * (2 * C₀ + 1) + 1) * (8 * C_inv) + 1) * H ^ (16 * γ + 5 * α / 2) := by
      have hrew : (2 * (2 * C₀ + 1) + 1) * H * M_u0 =
          (2 * (2 * C₀ + 1) + 1) * (H * M_u0) := by ring
      rw [hrew, hHM]
      have hrew2 : ((2 * (2 * C₀ + 1) + 1) * (8 * C_inv) + 1) * H ^ (16 * γ + 5 * α / 2) =
          (2 * (2 * C₀ + 1) + 1) * (8 * C_inv * H ^ (16 * γ + 5 * α / 2)) + H ^ (16 * γ + 5 * α / 2) := by ring
      rw [hrew2]
      linarith
    have hrp2 : H ^ (16 * γ + 5 * α / 2) * H ^ (δ + 16 * γ + 5 * α / 2) =
        H ^ (δ + 32 * γ + 5 * α) := by
      rw [← Real.rpow_add hHpos]; congr 1; ring
    calc ((2 * (2 * C₀ + 1) + 1) * H * M_u0 + 1) * ε₁
        ≤ (((2 * (2 * C₀ + 1) + 1) * (8 * C_inv) + 1) * H ^ (16 * γ + 5 * α / 2)) *
            (K_eta * H ^ (δ + 16 * γ + 5 * α / 2)) :=
          mul_le_mul_of_nonneg_right hfac1 (by positivity)
      _ = C_ball * (H ^ (16 * γ + 5 * α / 2) * H ^ (δ + 16 * γ + 5 * α / 2)) := by
          dsimp only [C_ball]; ring
      _ = C_ball * H ^ (δ + 32 * γ + 5 * α) := by rw [hrp2]
  have hsub_id : Q' - (Q + (2 / lorentzQ u₀) • u₀) = Δ - (2 / lorentzQ u₀) • u₀ := by
    dsimp only [Δ]; abel
  rcases hloc with h1 | ⟨hq, h2⟩
  · left; exact le_trans h1 hrad_le
  · right; exact ⟨hq, by rw [hsub_id]; exact le_trans h2 hrad_le⟩

end

end ZeroLossLocalSmoothing.Proofs
