-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ZeroLossLocalSmoothing.Defs

/-!
# Lemma 5.5: Two-Dimensional Barycentric Interpolation on Spherical Caps

Ports the verified 2D barycentric algebra (`bary_sum_one`, `bary_sum_vec_zero`,
`bary_abs_le`, `barycentric_cap_transfer`, `wide_contact_exponent_margins`) and proves
the full `𝕊²` tangent-frame chart version (`lem_5_5_barycentric_cap`).
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace ZeroLossLocalSmoothing.Proofs

noncomputable section

/-- 2D determinant `det(u, v) = u.1 * v.2 - u.2 * v.1` on `ℝ × ℝ`. -/
def det2 (u v : ℝ × ℝ) : ℝ := u.1 * v.2 - u.2 * v.1

/-- Signed double area of triangle `(u₁, u₂, u₃)` in `ℝ²`. -/
def detTri (u₁ u₂ u₃ : ℝ × ℝ) : ℝ :=
  det2 (u₂.1 - u₁.1, u₂.2 - u₁.2) (u₃.1 - u₁.1, u₃.2 - u₁.2)

/-- 2D Euclidean norm `√(u.1² + u.2²)`. -/
def norm2 (u : ℝ × ℝ) : ℝ := Real.sqrt (u.1 ^ 2 + u.2 ^ 2)

/-- 2D dot product `u.1 * v.1 + u.2 * v.2`. -/
def dot2 (u v : ℝ × ℝ) : ℝ := u.1 * v.1 + u.2 * v.2

/-- Explicit Cramer's-rule barycentric coordinates of `0 ∈ ℝ²` with respect to `(u₁, u₂, u₃)`. -/
def bary1 (u₁ u₂ u₃ : ℝ × ℝ) : ℝ := det2 u₂ u₃ / detTri u₁ u₂ u₃
def bary2 (u₁ u₂ u₃ : ℝ × ℝ) : ℝ := det2 u₃ u₁ / detTri u₁ u₂ u₃
def bary3 (u₁ u₂ u₃ : ℝ × ℝ) : ℝ := det2 u₁ u₂ / detTri u₁ u₂ u₃

lemma norm2_nonneg (u : ℝ × ℝ) : 0 ≤ norm2 u := Real.sqrt_nonneg _

lemma norm2_sq (u : ℝ × ℝ) : norm2 u ^ 2 = u.1 ^ 2 + u.2 ^ 2 :=
  Real.sq_sqrt (by positivity)

lemma abs_det2_le (u v : ℝ × ℝ) : |det2 u v| ≤ norm2 u * norm2 v := by
  have hlag : det2 u v ^ 2 ≤ (u.1 ^ 2 + u.2 ^ 2) * (v.1 ^ 2 + v.2 ^ 2) := by
    unfold det2
    nlinarith [sq_nonneg (u.1 * v.1 + u.2 * v.2)]
  have hsq : |det2 u v| ^ 2 ≤ (norm2 u * norm2 v) ^ 2 := by
    rw [sq_abs, mul_pow, norm2_sq, norm2_sq]
    exact hlag
  have hnn : 0 ≤ norm2 u * norm2 v := mul_nonneg (norm2_nonneg u) (norm2_nonneg v)
  nlinarith [abs_nonneg (det2 u v)]

theorem bary_sum_one (u₁ u₂ u₃ : ℝ × ℝ) (hne : detTri u₁ u₂ u₃ ≠ 0) :
    bary1 u₁ u₂ u₃ + bary2 u₁ u₂ u₃ + bary3 u₁ u₂ u₃ = 1 := by
  unfold bary1 bary2 bary3 detTri det2 at *
  field_simp [hne]
  ring

theorem bary_sum_vec_zero (u₁ u₂ u₃ : ℝ × ℝ) (hne : detTri u₁ u₂ u₃ ≠ 0) :
    bary1 u₁ u₂ u₃ * u₁.1 + bary2 u₁ u₂ u₃ * u₂.1 + bary3 u₁ u₂ u₃ * u₃.1 = 0 ∧
    bary1 u₁ u₂ u₃ * u₁.2 + bary2 u₁ u₂ u₃ * u₂.2 + bary3 u₁ u₂ u₃ * u₃.2 = 0 := by
  unfold bary1 bary2 bary3 detTri det2 at *
  constructor <;> (field_simp [hne]; ring)

theorem bary_abs_le (u₁ u₂ u₃ : ℝ × ℝ) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (hu₁ : norm2 u₁ ≤ 2 * ρ) (hu₂ : norm2 u₂ ≤ 2 * ρ) (hu₃ : norm2 u₃ ≤ 2 * ρ)
    (hA : 0 < |detTri u₁ u₂ u₃| / 2) :
    let A := |detTri u₁ u₂ u₃| / 2
    |bary1 u₁ u₂ u₃| ≤ 2 * ρ ^ 2 / A ∧
    |bary2 u₁ u₂ u₃| ≤ 2 * ρ ^ 2 / A ∧
    |bary3 u₁ u₂ u₃| ≤ 2 * ρ ^ 2 / A := by
  dsimp only
  have hpos : 0 < |detTri u₁ u₂ u₃| := by linarith
  have bound_div : ∀ a b : ℝ × ℝ, norm2 a ≤ 2 * ρ → norm2 b ≤ 2 * ρ →
      |det2 a b / detTri u₁ u₂ u₃| ≤ 2 * ρ ^ 2 / (|detTri u₁ u₂ u₃| / 2) := by
    intro a b ha hb
    rw [abs_div]
    have hnum : |det2 a b| ≤ 4 * ρ ^ 2 := by
      calc |det2 a b|
          ≤ norm2 a * norm2 b := abs_det2_le a b
        _ ≤ (2 * ρ) * (2 * ρ) := by nlinarith [norm2_nonneg a, norm2_nonneg b]
        _ = 4 * ρ ^ 2 := by ring
    have hrew : 2 * ρ ^ 2 / (|detTri u₁ u₂ u₃| / 2) = 4 * ρ ^ 2 / |detTri u₁ u₂ u₃| := by
      field_simp [ne_of_gt hpos]; ring
    rw [hrew]
    exact div_le_div_of_nonneg_right hnum (le_of_lt hpos)
  exact ⟨bound_div u₂ u₃ hu₂ hu₃, bound_div u₃ u₁ hu₃ hu₁, bound_div u₁ u₂ hu₁ hu₂⟩

theorem barycentric_cap_transfer
    (u₁ u₂ u₃ v : ℝ × ℝ) (g₀ R₁ R₂ R₃ ρ m E : ℝ)
    (hρ : 0 ≤ ρ) (hm : 0 ≤ m) (hE : 0 ≤ E)
    (hu₁ : norm2 u₁ ≤ 2 * ρ) (hu₂ : norm2 u₂ ≤ 2 * ρ) (hu₃ : norm2 u₃ ≤ 2 * ρ)
    (hA : 0 < |detTri u₁ u₂ u₃| / 2)
    (hg₁ : |g₀ + dot2 v u₁ + R₁| ≤ 2 * m)
    (hg₂ : |g₀ + dot2 v u₂ + R₂| ≤ 2 * m)
    (hg₃ : |g₀ + dot2 v u₃ + R₃| ≤ 2 * m)
    (hR₁ : |R₁| ≤ E) (hR₂ : |R₂| ≤ E) (hR₃ : |R₃| ≤ E) :
    let A := |detTri u₁ u₂ u₃| / 2
    |g₀| ≤ (6 * ρ ^ 2 / A) * (2 * m + E) := by
  dsimp only
  have hne : detTri u₁ u₂ u₃ ≠ 0 := by
    intro h0; rw [h0, abs_zero] at hA; linarith
  set l₁ := bary1 u₁ u₂ u₃
  set l₂ := bary2 u₁ u₂ u₃
  set l₃ := bary3 u₁ u₂ u₃
  have hsum := bary_sum_one u₁ u₂ u₃ hne
  have hvec := bary_sum_vec_zero u₁ u₂ u₃ hne
  have hbnd := bary_abs_le u₁ u₂ u₃ ρ hρ hu₁ hu₂ hu₃ hA
  have hg0_eq : g₀ = l₁ * (g₀ + dot2 v u₁ + R₁ - R₁) +
                     l₂ * (g₀ + dot2 v u₂ + R₂ - R₂) +
                     l₃ * (g₀ + dot2 v u₃ + R₃ - R₃) := by
    unfold dot2
    have hlin : l₁ * (v.1 * u₁.1 + v.2 * u₁.2) +
                l₂ * (v.1 * u₂.1 + v.2 * u₂.2) +
                l₃ * (v.1 * u₃.1 + v.2 * u₃.2) =
                v.1 * (l₁ * u₁.1 + l₂ * u₂.1 + l₃ * u₃.1) +
                v.2 * (l₁ * u₁.2 + l₂ * u₂.2 + l₃ * u₃.2) := by ring
    have hzero : l₁ * (v.1 * u₁.1 + v.2 * u₁.2) +
                 l₂ * (v.1 * u₂.1 + v.2 * u₂.2) +
                 l₃ * (v.1 * u₃.1 + v.2 * u₃.2) = 0 := by
      rw [hlin, hvec.1, hvec.2]; ring
    calc g₀ = (l₁ + l₂ + l₃) * g₀ + 0 := by rw [hsum]; ring
      _ = (l₁ + l₂ + l₃) * g₀ +
          (l₁ * (v.1 * u₁.1 + v.2 * u₁.2) +
           l₂ * (v.1 * u₂.1 + v.2 * u₂.2) +
           l₃ * (v.1 * u₃.1 + v.2 * u₃.2)) := by rw [hzero]
      _ = _ := by ring
  have hterm : ∀ c g R : ℝ, |g| ≤ 2 * m → |R| ≤ E →
      |c * (g - R)| ≤ |c| * (2 * m + E) := by
    intro c g R hg hR
    rw [abs_mul]
    have hgr : |g - R| ≤ 2 * m + E := by
      calc |g - R| = |g + (-R)| := by ring_nf
        _ ≤ |g| + |-R| := abs_add_le _ _
        _ = |g| + |R| := by rw [abs_neg]
        _ ≤ 2 * m + E := by linarith
    gcongr
  have h1 := hterm l₁ (g₀ + dot2 v u₁ + R₁) R₁ hg₁ hR₁
  have h2 := hterm l₂ (g₀ + dot2 v u₂ + R₂) R₂ hg₂ hR₂
  have h3 := hterm l₃ (g₀ + dot2 v u₃ + R₃) R₃ hg₃ hR₃
  calc |g₀|
      = |l₁ * (g₀ + dot2 v u₁ + R₁ - R₁) +
         l₂ * (g₀ + dot2 v u₂ + R₂ - R₂) +
         l₃ * (g₀ + dot2 v u₃ + R₃ - R₃)| := congrArg abs hg0_eq
    _ ≤ |l₁ * (g₀ + dot2 v u₁ + R₁ - R₁) +
         l₂ * (g₀ + dot2 v u₂ + R₂ - R₂)| +
        |l₃ * (g₀ + dot2 v u₃ + R₃ - R₃)| := abs_add_le _ _
    _ ≤ |l₁ * (g₀ + dot2 v u₁ + R₁ - R₁)| +
        |l₂ * (g₀ + dot2 v u₂ + R₂ - R₂)| +
        |l₃ * (g₀ + dot2 v u₃ + R₃ - R₃)| := by
          have hab := abs_add_le (l₁ * (g₀ + dot2 v u₁ + R₁ - R₁)) (l₂ * (g₀ + dot2 v u₂ + R₂ - R₂))
          linarith
    _ ≤ (|l₁| + |l₂| + |l₃|) * (2 * m + E) := by linarith
    _ ≤ (2 * ρ ^ 2 / (|detTri u₁ u₂ u₃| / 2) +
         2 * ρ ^ 2 / (|detTri u₁ u₂ u₃| / 2) +
         2 * ρ ^ 2 / (|detTri u₁ u₂ u₃| / 2)) * (2 * m + E) := by
          have hnn : 0 ≤ 2 * m + E := by linarith
          nlinarith [hbnd.1, hbnd.2.1, hbnd.2.2]
    _ = (6 * ρ ^ 2 / (|detTri u₁ u₂ u₃| / 2)) * (2 * m + E) := by ring

theorem wide_contact_exponent_margins :
    (1 : ℝ) / 3 + 1 / 2 + 1 / 100 < 2 * (49 / 100) - 1 / 25 ∧
    (2 : ℝ) / 3 * (2 / 3 + 1 / 10) + (1 : ℝ) / 3 * (1 / 10 + 7 / 12) < 2 * (49 / 100) - 1 / 25 := by
  constructor <;> norm_num

/-- Every unit vector `ω_J ∈ 𝕊²` extends to an orthonormal basis `(ω_J, e₁, e₂)` of `ℝ³`. -/
theorem exists_orthonormal_tangent_frame (ω_J : Space 3) (hω : ω_J ∈ unitSphere 3) :
    ∃ e₁ e₂ : Space 3,
      ‖e₁‖ = 1 ∧ ‖e₂‖ = 1 ∧
      inner ℝ ω_J e₁ = 0 ∧ inner ℝ ω_J e₂ = 0 ∧ inner ℝ e₁ e₂ = 0 := by
  have hnorm : ‖ω_J‖ = 1 := by simpa [unitSphere] using hω
  have hsq : ω_J 0 ^ 2 + ω_J 1 ^ 2 + ω_J 2 ^ 2 = 1 := by
    have h1 : ‖ω_J‖ ^ 2 = 1 := by rw [hnorm]; norm_num
    rw [EuclideanSpace.norm_sq_eq] at h1
    simpa [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs] using h1
  set a := ω_J 0
  set b := ω_J 1
  set c := ω_J 2
  by_cases hab : a ^ 2 + b ^ 2 = 0
  · have ha : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    have hb : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    refine ⟨(WithLp.equiv 2 (Fin 3 → ℝ)).symm ![1, 0, 0],
            (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![0, 1, 0], ?_, ?_, ?_, ?_, ?_⟩
    · rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_three]
    · rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_three]
    · rw [PiLp.inner_apply]; simp only [Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]
      change 1 * a + 0 * b + 0 * c = 0; rw [ha]; ring
    · rw [PiLp.inner_apply]; simp only [Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]
      change 0 * a + 1 * b + 0 * c = 0; rw [hb]; ring
    · rw [PiLp.inner_apply]; simp [Fin.sum_univ_three]
  · have hab_pos : 0 < a ^ 2 + b ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hab)
    set s := Real.sqrt (a ^ 2 + b ^ 2)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr hab_pos
    have hs_ne : s ≠ 0 := ne_of_gt hs_pos
    have hs_sq : s ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt hab_pos.le
    refine ⟨(WithLp.equiv 2 (Fin 3 → ℝ)).symm ![-b / s, a / s, 0],
            (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![-a * c / s, -b * c / s, s], ?_, ?_, ?_, ?_, ?_⟩
    · rw [EuclideanSpace.norm_eq]
      simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
      change Real.sqrt ((-b / s) ^ 2 + (a / s) ^ 2 + 0 ^ 2) = 1
      have hval : (-b / s) ^ 2 + (a / s) ^ 2 + 0 ^ 2 = 1 := by
        field_simp [hs_ne]; linarith
      rw [hval, Real.sqrt_one]
    · rw [EuclideanSpace.norm_eq]
      simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
      change Real.sqrt ((-a * c / s) ^ 2 + (-b * c / s) ^ 2 + s ^ 2) = 1
      have hval : (-a * c / s) ^ 2 + (-b * c / s) ^ 2 + s ^ 2 = 1 := by
        field_simp [hs_ne]
        nlinarith [hs_sq, hsq]
      rw [hval, Real.sqrt_one]
    · rw [PiLp.inner_apply]
      simp only [Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]
      change (-b / s) * a + (a / s) * b + 0 * c = 0
      field_simp [hs_ne]; ring
    · rw [PiLp.inner_apply]
      simp only [Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]
      change (-a * c / s) * a + (-b * c / s) * b + s * c = 0
      have hval : (-a * c / s) * a + (-b * c / s) * b + s * c =
          c * (s ^ 2 - (a ^ 2 + b ^ 2)) / s := by
        field_simp [hs_ne]; ring
      rw [hval, hs_sq]; ring
    · rw [PiLp.inner_apply]
      simp only [Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]
      change (-a * c / s) * (-b / s) + (-b * c / s) * (a / s) + s * 0 = 0
      field_simp [hs_ne]; ring

/-- **Lemma 5.5 (`lem:barycentric-cap`) on `𝕊²`**: For an orthonormal tangent frame
`(ω_J, e₁, e₂)` of `ℝ³`, `0 < ρ ≤ 1/8`, chart `ω(u) = √(1 - |u|²) ω_J + u.1 e₁ + u.2 e₂`,
and three vertices `u₁, u₂, u₃ ∈ B(0, 2ρ)` of triangle area `A > 0`, if `Q, Q' ∈ B(0, C T)`
satisfy `|π_{ω(u_a)}(Q - Q')| ≤ 2 m`, then `|π_{ω_J}(Q - Q')| ≤ (6 ρ² / A)(2 m + 8 C T ρ²)`. -/
theorem lem_5_5_barycentric_cap
    (ω_J e₁ e₂ : Space 3)
    (hω : ‖ω_J‖ = 1) (_he₁ : ‖e₁‖ = 1) (_he₂ : ‖e₂‖ = 1)
    (_ho₁ : inner ℝ ω_J e₁ = 0) (_ho₂ : inner ℝ ω_J e₂ = 0) (_ho₁₂ : inner ℝ e₁ e₂ = 0)
    (ρ C T m : ℝ) (hρ0 : 0 < ρ) (hρ8 : ρ ≤ 1 / 8) (hC : 0 < C) (hT : 0 < T) (hm : 0 ≤ m)
    (u₁ u₂ u₃ : ℝ × ℝ)
    (hu₁ : norm2 u₁ ≤ 2 * ρ) (hu₂ : norm2 u₂ ≤ 2 * ρ) (hu₃ : norm2 u₃ ≤ 2 * ρ)
    (hA : 0 < |detTri u₁ u₂ u₃| / 2)
    (Q Q' : Param 3) (hQ : Q ∈ paramBall 0 (C * T)) (hQ' : Q' ∈ paramBall 0 (C * T))
    (hpi₁ : |piProj (Real.sqrt (1 - norm2 u₁ ^ 2) • ω_J + u₁.1 • e₁ + u₁.2 • e₂) (Q - Q')| ≤ 2 * m)
    (hpi₂ : |piProj (Real.sqrt (1 - norm2 u₂ ^ 2) • ω_J + u₂.1 • e₁ + u₂.2 • e₂) (Q - Q')| ≤ 2 * m)
    (hpi₃ : |piProj (Real.sqrt (1 - norm2 u₃ ^ 2) • ω_J + u₃.1 • e₁ + u₃.2 • e₂) (Q - Q')| ≤ 2 * m) :
    let A := |detTri u₁ u₂ u₃| / 2
    |piProj ω_J (Q - Q')| ≤ (6 * ρ ^ 2 / A) * (2 * m + 8 * C * T * ρ ^ 2) := by
  set y : Space 3 := (Q - Q').1
  set r : ℝ := (Q - Q').2
  set g₀ : ℝ := piProj ω_J (Q - Q')
  set v : ℝ × ℝ := (inner ℝ y e₁, inner ℝ y e₂)
  let R : ℝ × ℝ → ℝ := fun u => (Real.sqrt (1 - norm2 u ^ 2) - 1) * inner ℝ y ω_J
  have hy_norm : ‖y‖ ≤ 2 * C * T := by
    have hQ1 : ‖Q.1‖ < C * T := by
      have h := hQ
      simp only [paramBall, Set.mem_ofPred_eq, sub_zero, euclidParamNorm] at h
      have hle : ‖Q.1‖ ≤ Real.sqrt (‖Q.1‖ ^ 2 + Q.2 ^ 2) := by
        calc ‖Q.1‖ = Real.sqrt (‖Q.1‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
          _ ≤ Real.sqrt (‖Q.1‖ ^ 2 + Q.2 ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg Q.2])
      exact lt_of_le_of_lt hle h
    have hQ'1 : ‖Q'.1‖ < C * T := by
      have h := hQ'
      simp only [paramBall, Set.mem_ofPred_eq, sub_zero, euclidParamNorm] at h
      have hle : ‖Q'.1‖ ≤ Real.sqrt (‖Q'.1‖ ^ 2 + Q'.2 ^ 2) := by
        calc ‖Q'.1‖ = Real.sqrt (‖Q'.1‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
          _ ≤ Real.sqrt (‖Q'.1‖ ^ 2 + Q'.2 ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg Q'.2])
      exact lt_of_le_of_lt hle h
    have htri : ‖Q.1 - Q'.1‖ ≤ ‖Q.1‖ + ‖Q'.1‖ := norm_sub_le Q.1 Q'.1
    change ‖Q.1 - Q'.1‖ ≤ 2 * C * T
    linarith
  have hy_inner : |inner ℝ y ω_J| ≤ 2 * C * T := by
    calc |inner ℝ y ω_J|
        ≤ ‖y‖ * ‖ω_J‖ := abs_real_inner_le_norm y ω_J
      _ = ‖y‖ := by rw [hω, mul_one]
      _ ≤ 2 * C * T := hy_norm
  have hpi_expand : ∀ u : ℝ × ℝ,
      piProj (Real.sqrt (1 - norm2 u ^ 2) • ω_J + u.1 • e₁ + u.2 • e₂) (Q - Q') =
        g₀ + dot2 v u + R u := by
    intro u
    simp only [piProj, g₀, dot2, v, R, y, inner_add_right, inner_smul_right]
    ring
  have hR_bound : ∀ u : ℝ × ℝ, norm2 u ≤ 2 * ρ → |R u| ≤ 8 * C * T * ρ ^ 2 := by
    intro u hu
    have hu_sq : norm2 u ^ 2 ≤ 4 * ρ ^ 2 := by
      nlinarith [norm2_nonneg u]
    have h1m : 0 ≤ 1 - norm2 u ^ 2 := by nlinarith
    have hsqrt_le : Real.sqrt (1 - norm2 u ^ 2) ≤ 1 := by
      rw [Real.sqrt_le_left (by norm_num)]
      nlinarith [norm2_nonneg u]
    have hsqrt_nn : 0 ≤ Real.sqrt (1 - norm2 u ^ 2) := Real.sqrt_nonneg _
    have hdiff_le : 1 - Real.sqrt (1 - norm2 u ^ 2) ≤ norm2 u ^ 2 := by
      have hprod : (1 - Real.sqrt (1 - norm2 u ^ 2)) * (1 + Real.sqrt (1 - norm2 u ^ 2)) =
          norm2 u ^ 2 := by
        have hsq' : Real.sqrt (1 - norm2 u ^ 2) ^ 2 = 1 - norm2 u ^ 2 := Real.sq_sqrt h1m
        nlinarith
      nlinarith
    have habs_diff : |Real.sqrt (1 - norm2 u ^ 2) - 1| ≤ 4 * ρ ^ 2 := by
      rw [abs_of_nonpos (by linarith)]
      linarith
    dsimp only [R]
    rw [abs_mul]
    calc |Real.sqrt (1 - norm2 u ^ 2) - 1| * |inner ℝ y ω_J|
        ≤ (4 * ρ ^ 2) * (2 * C * T) :=
          mul_le_mul habs_diff hy_inner (abs_nonneg _) (by positivity)
      _ = 8 * C * T * ρ ^ 2 := by ring
  rw [hpi_expand u₁] at hpi₁
  rw [hpi_expand u₂] at hpi₂
  rw [hpi_expand u₃] at hpi₃
  exact barycentric_cap_transfer u₁ u₂ u₃ v g₀ (R u₁) (R u₂) (R u₃) ρ m (8 * C * T * ρ ^ 2)
    hρ0.le hm (by positivity) hu₁ hu₂ hu₃ hA hpi₁ hpi₂ hpi₃
    (hR_bound u₁ hu₁) (hR_bound u₂ hu₂) (hR_bound u₃ hu₃)

end

end ZeroLossLocalSmoothing.Proofs
