-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ZeroLossLocalSmoothing.Defs
public import ZeroLossLocalSmoothing.Proofs.BarycentricCapFull
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Lemma 5.2: Archimedes Spherical-Zone and Spherical-Cap Packing Bounds on `𝕊²`

Ports `zone_enlargement` and `archimedes_clipped_height_le` onto `Space 3` and proves
BOTH parts of Lemma 5.2 (`lem_5_2_archimedes_zone` and `lem_5_2_spherical_cap_count`)
without external estimates via an elementary spherical
`(θ, φ)` grid-injection proof using Archimedes' cylindrical cosine-difference identity.
-/

@[expose] public section

open Finset Set
open scoped RealInnerProductSpace Matrix

namespace ZeroLossLocalSmoothing.Proofs

noncomputable section

/-- Cauchy--Schwarz enlargement of a spherical zone on `Space 3`:
if `|⟨θ, n⟩ - c₀| ≤ w`, `‖n‖ = 1`, and `‖ω - θ‖ ≤ r`, then `|⟨ω, n⟩ - c₀| ≤ w + r`. -/
theorem zone_enlargement (θ ω n : Space 3) (c₀ w r : ℝ)
    (hn : ‖n‖ = 1)
    (hθ : |inner ℝ θ n - c₀| ≤ w)
    (hdist : ‖ω - θ‖ ≤ r) :
    |inner ℝ ω n - c₀| ≤ w + r := by
  have hdiff : inner ℝ ω n - c₀ = (inner ℝ θ n - c₀) + inner ℝ (ω - θ) n := by
    rw [inner_sub_left]; ring
  rw [hdiff]
  have hcs : |inner ℝ (ω - θ) n| ≤ r := by
    calc |inner ℝ (ω - θ) n|
        ≤ ‖ω - θ‖ * ‖n‖ := abs_real_inner_le_norm (ω - θ) n
      _ = ‖ω - θ‖ := by rw [hn, mul_one]
      _ ≤ r := hdist
  calc |(inner ℝ θ n - c₀) + inner ℝ (ω - θ) n|
      ≤ |inner ℝ θ n - c₀| + |inner ℝ (ω - θ) n| := abs_add_le _ _
    _ ≤ w + r := by linarith

/-- Uniform height bound in Archimedes' hat-box formula: for every offset `c₀ ∈ ℝ` and
half-width `w ≥ 0`, the clipped interval `[c₀ - w, c₀ + w] ∩ [-1, 1]` has length `≤ 2 w`. -/
theorem archimedes_clipped_height_le (c₀ w : ℝ) (_hw : 0 ≤ w) :
    min (1 : ℝ) (c₀ + w) - max (-1 : ℝ) (c₀ - w) ≤ 2 * w := by
  have h1 : min (1 : ℝ) (c₀ + w) ≤ c₀ + w := min_le_right _ _
  have h2 : c₀ - w ≤ max (-1 : ℝ) (c₀ - w) := le_max_right _ _
  linarith

/-! ### Elementary Spherical-Coordinate Distance and Band-Packing Helpers -/

/-- Parseval identity for an orthonormal triple `(e₁, e₂, n)` in `Space 3`:
`‖v‖² = ⟨v, e₁⟩² + ⟨v, e₂⟩² + ⟨v, n⟩²`. -/
private lemma orthonormal_triple_norm_sq (e₁ e₂ n v : Space 3)
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (hn : ‖n‖ = 1)
    (ho₁ : inner ℝ n e₁ = 0) (ho₂ : inner ℝ n e₂ = 0) (ho₁₂ : inner ℝ e₁ e₂ = 0) :
    ‖v‖ ^ 2 = (inner ℝ v e₁) ^ 2 + (inner ℝ v e₂) ^ 2 + (inner ℝ v n) ^ 2 := by
  -- Matrix M whose rows are e₁, e₂, n satisfies M * Mᵀ = 1, hence Mᵀ * M = 1.
  let M : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of ![fun j => e₁ j, fun j => e₂ j, fun j => n j]
  have hdot : ∀ u w : Space 3, dotProduct (fun j => u j) (fun j => w j) = inner ℝ u w := by
    intro u w
    rw [PiLp.inner_apply, dotProduct]
    simp [Fin.sum_univ_three, mul_comm]
  have hnorm_sq : ∀ u : Space 3, inner ℝ u u = ‖u‖ ^ 2 := fun u => real_inner_self_eq_norm_sq u
  have hMMt : M * Mᵀ = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    fin_cases i <;> fin_cases j <;>
      simp only [M, Matrix.of_apply, Matrix.transpose_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Fin.isValue]
    · change dotProduct (fun k => e₁ k) (fun k => e₁ k) = 1
      rw [hdot, hnorm_sq, he₁]; norm_num
    · change dotProduct (fun k => e₁ k) (fun k => e₂ k) = 0
      rw [hdot, ho₁₂]
    · change dotProduct (fun k => e₁ k) (fun k => n k) = 0
      rw [hdot, real_inner_comm, ho₁]
    · change dotProduct (fun k => e₂ k) (fun k => e₁ k) = 0
      rw [hdot, real_inner_comm, ho₁₂]
    · change dotProduct (fun k => e₂ k) (fun k => e₂ k) = 1
      rw [hdot, hnorm_sq, he₂]; norm_num
    · change dotProduct (fun k => e₂ k) (fun k => n k) = 0
      rw [hdot, real_inner_comm, ho₂]
    · change dotProduct (fun k => n k) (fun k => e₁ k) = 0
      rw [hdot, ho₁]
    · change dotProduct (fun k => n k) (fun k => e₂ k) = 0
      rw [hdot, ho₂]
    · change dotProduct (fun k => n k) (fun k => n k) = 1
      rw [hdot, hnorm_sq, hn]; norm_num
  have hMtM : Mᵀ * M = 1 := by
    have hmul_det : M.det * Mᵀ.det = 1 := by rw [← Matrix.det_mul, hMMt, Matrix.det_one]
    have hdet : IsUnit M.det := isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one hmul_det)
    have hinv : M⁻¹ = Mᵀ := by
      calc M⁻¹ = M⁻¹ * 1 := (Matrix.mul_one M⁻¹).symm
        _ = M⁻¹ * (M * Mᵀ) := by rw [hMMt]
        _ = (M⁻¹ * M) * Mᵀ := (Matrix.mul_assoc M⁻¹ M Mᵀ).symm
        _ = 1 * Mᵀ := by rw [Matrix.nonsing_inv_mul M hdet]
        _ = Mᵀ := Matrix.one_mul Mᵀ
    rw [← hinv, Matrix.nonsing_inv_mul M hdet]
  let vf : Fin 3 → ℝ := fun j => v j
  have h1 : dotProduct (M.mulVec vf) (M.mulVec vf) = dotProduct vf vf := by
    have htrans : dotProduct (M.mulVec vf) (M.mulVec vf) = dotProduct vf (Mᵀ.mulVec (M.mulVec vf)) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Fin.sum_univ_three]
      ring
    rw [htrans, Matrix.mulVec_mulVec, hMtM, Matrix.one_mulVec]
  have h2 : dotProduct vf vf = ‖v‖ ^ 2 := by
    rw [hdot, hnorm_sq]
  have h3 : dotProduct (M.mulVec vf) (M.mulVec vf) =
      (inner ℝ v e₁) ^ 2 + (inner ℝ v e₂) ^ 2 + (inner ℝ v n) ^ 2 := by
    rw [dotProduct, Fin.sum_univ_three]
    have hm0 : M.mulVec vf 0 = inner ℝ v e₁ := by
      change dotProduct (fun k => e₁ k) vf = inner ℝ v e₁
      rw [hdot, real_inner_comm]
    have hm1 : M.mulVec vf 1 = inner ℝ v e₂ := by
      change dotProduct (fun k => e₂ k) vf = inner ℝ v e₂
      rw [hdot, real_inner_comm]
    have hm2 : M.mulVec vf 2 = inner ℝ v n := by
      change dotProduct (fun k => n k) vf = inner ℝ v n
      rw [hdot, real_inner_comm]
    rw [hm0, hm1, hm2]; ring
  linarith

/-- Elementary chord-length bound `2 * (1 - cos t) ≤ t²` for all `t : ℝ`. -/
private lemma two_mul_one_sub_cos_le_sq (t : ℝ) :
    2 * (1 - Real.cos t) ≤ t ^ 2 := by
  have hid : 2 * (1 - Real.cos t) = 4 * Real.sin (t / 2) ^ 2 := by
    have h := Real.cos_two_mul (t / 2)
    have h2 : 2 * (t / 2) = t := by ring
    rw [h2] at h
    have hsc := Real.sin_sq_add_cos_sq (t / 2)
    linarith
  rw [hid]
  have hsin : |Real.sin (t / 2)| ≤ |t / 2| := Real.abs_sin_le_abs
  have hsq : Real.sin (t / 2) ^ 2 ≤ (t / 2) ^ 2 := by
    nlinarith [sq_abs (Real.sin (t / 2)), sq_abs (t / 2), abs_nonneg (Real.sin (t / 2)), abs_nonneg (t / 2)]
  linarith

/-- Distance bound on `𝕊²` in spherical coordinates `(θ, φ)` relative to an orthonormal
frame `(e₁, e₂, n)`: `‖ω₁ - ω₂‖² ≤ (θ₁ - θ₂)² + sin θ₁ * sin θ₂ * (φ₁ - φ₂)²`. -/
private lemma sphere_spherical_dist_sq_le (e₁ e₂ n ω₁ ω₂ : Space 3)
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (hn : ‖n‖ = 1)
    (ho₁ : inner ℝ n e₁ = 0) (ho₂ : inner ℝ n e₂ = 0) (ho₁₂ : inner ℝ e₁ e₂ = 0)
    (hω₁ : ω₁ ∈ unitSphere 3) (hω₂ : ω₂ ∈ unitSphere 3) :
    let θ₁ := Real.arccos (inner ℝ ω₁ n)
    let θ₂ := Real.arccos (inner ℝ ω₂ n)
    let φ₁ := Complex.arg ⟨inner ℝ ω₁ e₁, inner ℝ ω₁ e₂⟩
    let φ₂ := Complex.arg ⟨inner ℝ ω₂ e₁, inner ℝ ω₂ e₂⟩
    ‖ω₁ - ω₂‖ ^ 2 ≤ (θ₁ - θ₂) ^ 2 + Real.sin θ₁ * Real.sin θ₂ * (φ₁ - φ₂) ^ 2 := by
  dsimp only
  have hnorm₁ : ‖ω₁‖ = 1 := by simpa [unitSphere] using hω₁
  have hnorm₂ : ‖ω₂‖ = 1 := by simpa [unitSphere] using hω₂
  have hcoord : ∀ ω : Space 3, ‖ω‖ = 1 →
      inner ℝ ω e₁ = Real.sin (Real.arccos (inner ℝ ω n)) * Real.cos (Complex.arg ⟨inner ℝ ω e₁, inner ℝ ω e₂⟩) ∧
      inner ℝ ω e₂ = Real.sin (Real.arccos (inner ℝ ω n)) * Real.sin (Complex.arg ⟨inner ℝ ω e₁, inner ℝ ω e₂⟩) ∧
      inner ℝ ω n = Real.cos (Real.arccos (inner ℝ ω n)) := by
    intro ω hω
    have hp := orthonormal_triple_norm_sq e₁ e₂ n ω he₁ he₂ hn ho₁ ho₂ ho₁₂
    rw [hω, one_pow] at hp
    have hz : inner ℝ ω n ∈ Set.Icc (-1 : ℝ) 1 := by
      have habs : |inner ℝ ω n| ≤ 1 := by
        calc |inner ℝ ω n| ≤ ‖ω‖ * ‖n‖ := abs_real_inner_le_norm ω n
          _ = 1 := by rw [hω, hn, mul_one]
      exact abs_le.mp habs
    have hcos : Real.cos (Real.arccos (inner ℝ ω n)) = inner ℝ ω n :=
      Real.cos_arccos hz.1 hz.2
    have hsin : Real.sin (Real.arccos (inner ℝ ω n)) =
        Real.sqrt (1 - (inner ℝ ω n) ^ 2) := Real.sin_arccos (inner ℝ ω n)
    set c : ℂ := ⟨inner ℝ ω e₁, inner ℝ ω e₂⟩
    have hcnorm : ‖c‖ = Real.sin (Real.arccos (inner ℝ ω n)) := by
      rw [hsin, Complex.norm_def, Complex.normSq_apply]
      dsimp only [c]
      congr 1; linarith
    refine ⟨?_, ?_, hcos.symm⟩
    · have hre : ‖c‖ * Real.cos (Complex.arg c) = c.re := Complex.norm_mul_cos_arg c
      rw [hcnorm] at hre
      exact hre.symm
    · have him : ‖c‖ * Real.sin (Complex.arg c) = c.im := Complex.norm_mul_sin_arg c
      rw [hcnorm] at him
      exact him.symm
  obtain ⟨hx₁, hy₁, hz₁⟩ := hcoord ω₁ hnorm₁
  obtain ⟨hx₂, hy₂, hz₂⟩ := hcoord ω₂ hnorm₂
  have hdist := orthonormal_triple_norm_sq e₁ e₂ n (ω₁ - ω₂) he₁ he₂ hn ho₁ ho₂ ho₁₂
  rw [hdist, inner_sub_left, inner_sub_left, inner_sub_left]
  set θ₁ := Real.arccos (inner ℝ ω₁ n)
  set θ₂ := Real.arccos (inner ℝ ω₂ n)
  set φ₁ := Complex.arg ⟨inner ℝ ω₁ e₁, inner ℝ ω₁ e₂⟩
  set φ₂ := Complex.arg ⟨inner ℝ ω₂ e₁, inner ℝ ω₂ e₂⟩
  rw [hx₁, hx₂, hy₁, hy₂, hz₁, hz₂]
  have hid :
      (Real.sin θ₁ * Real.cos φ₁ - Real.sin θ₂ * Real.cos φ₂) ^ 2 +
      (Real.sin θ₁ * Real.sin φ₁ - Real.sin θ₂ * Real.sin φ₂) ^ 2 +
      (Real.cos θ₁ - Real.cos θ₂) ^ 2 =
      2 * (1 - Real.cos (θ₁ - θ₂)) +
      Real.sin θ₁ * Real.sin θ₂ * (2 * (1 - Real.cos (φ₁ - φ₂))) := by
    rw [Real.cos_sub, Real.cos_sub]
    have h1 := Real.sin_sq_add_cos_sq θ₁
    have h2 := Real.sin_sq_add_cos_sq θ₂
    have h3 := Real.sin_sq_add_cos_sq φ₁
    have h4 := Real.sin_sq_add_cos_sq φ₂
    nlinarith
  rw [hid]
  have hb1 := two_mul_one_sub_cos_le_sq (θ₁ - θ₂)
  have hb2 := two_mul_one_sub_cos_le_sq (φ₁ - φ₂)
  have hs1 : 0 ≤ Real.sin θ₁ := Real.sin_nonneg_of_nonneg_of_le_pi (Real.arccos_nonneg _) (Real.arccos_le_pi _)
  have hs2 : 0 ≤ Real.sin θ₂ := Real.sin_nonneg_of_nonneg_of_le_pi (Real.arccos_nonneg _) (Real.arccos_le_pi _)
  have hs_nn : 0 ≤ Real.sin θ₁ * Real.sin θ₂ := mul_nonneg hs1 hs2
  nlinarith

/-- Lower bound `cos x - cos y ≥ (2 / π²) * (y - x)²` for `0 ≤ x ≤ y ≤ π`. -/
private lemma cos_sub_cos_ge_sq (x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ Real.pi) :
    (2 / Real.pi ^ 2) * (y - x) ^ 2 ≤ Real.cos x - Real.cos y := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hid : Real.cos x - Real.cos y = 2 * Real.sin ((y - x) / 2) * Real.sin ((y + x) / 2) := by
    have h := Real.cos_sub_cos x y
    -- cos x - cos y = -2 * sin ((x+y)/2) * sin ((x-y)/2)
    rw [h]
    have h1 : (x - y) / 2 = -((y - x) / 2) := by ring
    have h2 : (x + y) / 2 = (y + x) / 2 := by ring
    rw [h1, h2, Real.sin_neg]; ring
  rw [hid]
  -- Jordan's inequality: (2 / π) * t ≤ sin t for 0 ≤ t ≤ π / 2
  have h1 : (2 / Real.pi) * ((y - x) / 2) ≤ Real.sin ((y - x) / 2) :=
    Real.mul_le_sin (by linarith) (by linarith)
  have h2 : (2 / Real.pi) * ((y - x) / 2) ≤ Real.sin ((y + x) / 2) := by
    by_cases hmid : (y + x) / 2 ≤ Real.pi / 2
    · have hj := Real.mul_le_sin (x := (y + x) / 2) (by linarith) hmid
      have hle : (2 / Real.pi) * ((y - x) / 2) ≤ (2 / Real.pi) * ((y + x) / 2) := by
        apply mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith
    · push Not at hmid
      have hsym : Real.sin ((y + x) / 2) = Real.sin (Real.pi - (y + x) / 2) :=
        (Real.sin_pi_sub _).symm
      rw [hsym]
      have hj := Real.mul_le_sin (x := Real.pi - (y + x) / 2) (by linarith) (by linarith)
      have hle : (2 / Real.pi) * ((y - x) / 2) ≤ (2 / Real.pi) * (Real.pi - (y + x) / 2) := by
        apply mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith
  have hnn : 0 ≤ (2 / Real.pi) * ((y - x) / 2) := by positivity
  have hmul : ((2 / Real.pi) * ((y - x) / 2)) * ((2 / Real.pi) * ((y - x) / 2)) ≤
      Real.sin ((y - x) / 2) * Real.sin ((y + x) / 2) :=
    mul_le_mul h1 h2 hnn (le_trans hnn h1)
  have hrew : 2 * (((2 / Real.pi) * ((y - x) / 2)) * ((2 / Real.pi) * ((y - x) / 2))) =
      (2 / Real.pi ^ 2) * (y - x) ^ 2 := by field_simp [ne_of_gt hpi]
  linarith

/-- Sine is `1`-Lipschitz: `|sin a - sin b| ≤ |a - b|`. -/
private lemma abs_sin_sub_le (a b : ℝ) : |Real.sin a - Real.sin b| ≤ |a - b| := by
  have h := Real.sin_sub_sin a b
  rw [h, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h1 : |Real.sin ((a - b) / 2)| ≤ |(a - b) / 2| := Real.abs_sin_le_abs
  have h2 : |Real.cos ((a + b) / 2)| ≤ 1 := Real.abs_cos_le_one _
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h1
  calc 2 * |Real.sin ((a - b) / 2)| * |Real.cos ((a + b) / 2)|
      ≤ 2 * (|a - b| / 2) * 1 := by
        have := mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
        linarith
    _ = |a - b| := by ring

/-- Cosine is `1`-Lipschitz: `|cos a - cos b| ≤ |a - b|`. -/
private lemma abs_cos_sub_le (a b : ℝ) : |Real.cos a - Real.cos b| ≤ |a - b| := by
  have h := Real.cos_sub_cos a b
  rw [h, abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h1 : |Real.sin ((a - b) / 2)| ≤ |(a - b) / 2| := Real.abs_sin_le_abs
  have h2 : |Real.sin ((a + b) / 2)| ≤ 1 := Real.abs_sin_le_one _
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h1
  calc 2 * |Real.sin ((a + b) / 2)| * |Real.sin ((a - b) / 2)|
      ≤ 2 * 1 * (|a - b| / 2) := by
        have := mul_le_mul h2 h1 (abs_nonneg _) (by positivity)
        linarith
    _ = |a - b| := by ring

/-- Elementary trigonometric Archimedes height bound (zero calculus):
for `0 ≤ a ≤ π` and `0 < h ≤ 1/4`, `h * sin a ≤ (π / 2) * (cos a - cos (a + h)) + (π + 1) * h²`. -/
private lemma mul_sin_le_cos_sub_cos (a h : ℝ) (ha0 : 0 ≤ a) (ha_pi : a ≤ Real.pi)
    (hh0 : 0 < h) (hh_le : h ≤ 1 / 4) :
    h * Real.sin a ≤ (Real.pi / 2) * (Real.cos a - Real.cos (a + h)) + (Real.pi + 1) * h ^ 2 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hid : Real.cos a - Real.cos (a + h) = 2 * Real.sin (a + h / 2) * Real.sin (h / 2) := by
    have hc := Real.cos_sub_cos a (a + h)
    have h1 : (a + (a + h)) / 2 = a + h / 2 := by ring
    have h2 : (a - (a + h)) / 2 = -(h / 2) := by ring
    rw [hc, h1, h2, Real.sin_neg]; ring
  rw [hid]
  by_cases hmid : a + h / 2 ≤ Real.pi
  · have hsin_mid_nn : 0 ≤ Real.sin (a + h / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) hmid
    have hsin_h : (2 / Real.pi) * (h / 2) ≤ Real.sin (h / 2) :=
      Real.mul_le_sin (by linarith) (by linarith)
    have hlip : Real.sin a ≤ Real.sin (a + h / 2) + h / 2 := by
      have h1 := abs_sin_sub_le a (a + h / 2)
      have h2 : |a - (a + h / 2)| = h / 2 := by
        have : a - (a + h / 2) = -(h / 2) := by ring
        rw [this, abs_neg, abs_of_pos (by positivity)]
      rw [h2] at h1
      linarith [(abs_le.mp h1).2]
    have hmul : (2 / Real.pi) * (h / 2) * Real.sin (a + h / 2) ≤ Real.sin (h / 2) * Real.sin (a + h / 2) :=
      mul_le_mul_of_nonneg_right hsin_h hsin_mid_nn
    have h1 : h * Real.sin (a + h / 2) ≤
        (Real.pi / 2) * (2 * Real.sin (a + h / 2) * Real.sin (h / 2)) := by
      have hmul2 := mul_le_mul_of_nonneg_left hmul (show 0 ≤ Real.pi by linarith)
      have hlhs : Real.pi * ((2 / Real.pi) * (h / 2) * Real.sin (a + h / 2)) = h * Real.sin (a + h / 2) := by
        field_simp [ne_of_gt hpi]
      linarith
    have h2 : h * Real.sin a ≤ h * Real.sin (a + h / 2) + h ^ 2 / 2 := by nlinarith
    nlinarith [sq_nonneg h]
  · push Not at hmid
    have hsin_a : Real.sin a ≤ h / 2 := by
      rw [← Real.sin_pi_sub a]
      exact le_trans (Real.sin_le (by linarith)) (by linarith)
    have hsin_mid_abs : |Real.sin (a + h / 2)| ≤ h / 2 := by
      have hrew : Real.sin (a + h / 2) = -Real.sin (a + h / 2 - Real.pi) := by
        have hsin_pi := Real.sin_add_pi (a + h / 2 - Real.pi)
        have harg : a + h / 2 - Real.pi + Real.pi = a + h / 2 := by ring
        rw [harg] at hsin_pi; linarith
      have hsub_nn : 0 ≤ a + h / 2 - Real.pi := by linarith
      have hsub_le : a + h / 2 - Real.pi ≤ Real.pi := by linarith
      rw [hrew, abs_neg, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hsub_nn hsub_le)]
      exact le_trans (Real.sin_le hsub_nn) (by linarith)
    have hsin_h_le : Real.sin (h / 2) ≤ h / 2 := Real.sin_le (by positivity)
    have hsin_h_nn : 0 ≤ Real.sin (h / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith)
    have hprod_ge : -(h ^ 2 / 2) ≤ 2 * Real.sin (a + h / 2) * Real.sin (h / 2) := by
      have habs : |2 * Real.sin (a + h / 2) * Real.sin (h / 2)| ≤ h ^ 2 / 2 := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg hsin_h_nn]
        have := mul_le_mul hsin_mid_abs hsin_h_le hsin_h_nn (by positivity)
        linarith
      exact (abs_le.mp habs).1
    have hterm_ge : -(Real.pi / 2) * (h ^ 2 / 2) ≤ (Real.pi / 2) * (2 * Real.sin (a + h / 2) * Real.sin (h / 2)) := by
      nlinarith
    have ha_le : h * Real.sin a ≤ h ^ 2 / 2 := by nlinarith
    nlinarith [sq_nonneg h]

/-- Core spherical-band grid packing: if `S ⊆ 𝕊²` is `δ`-separated (`0 < δ`) and every
`ω ∈ S` has polar angle `θ(ω) = arccos ⟨ω, n⟩ ∈ [θ_lo, θ_hi] ⊆ [0, π]`, then with
`h := δ / 2`, `K := ⌊(θ_hi - θ_lo) / h⌋₊ + 1`, and `N_k := ⌊2π (sin (θ_lo + k h) + h) / h⌋₊ + 1`,
we have `S.card ≤ ∑ k ∈ range K, N_k`. -/
private lemma sphere_band_grid_card_le
    (n : Space 3) (hn : ‖n‖ = 1) (δ θ_lo θ_hi : ℝ)
    (hδ : 0 < δ) (hlo : 0 ≤ θ_lo) (hlohi : θ_lo ≤ θ_hi) (hhi : θ_hi ≤ Real.pi)
    (S : Finset (Space 3))
    (hS_sph : ∀ ω ∈ S, ω ∈ unitSphere 3)
    (hS_sep : IsSeparated δ S)
    (hS_band : ∀ ω ∈ S, θ_lo ≤ Real.arccos (inner ℝ ω n) ∧ Real.arccos (inner ℝ ω n) ≤ θ_hi) :
    let h := δ / 2
    let K := Nat.floor ((θ_hi - θ_lo) / h) + 1
    S.card ≤ ∑ k ∈ Finset.range K,
      (Nat.floor (2 * Real.pi * (Real.sin (θ_lo + (k : ℝ) * h) + h) / h) + 1) := by
  dsimp only
  have hn_sph : n ∈ unitSphere 3 := by simpa [unitSphere] using hn
  obtain ⟨e₁, e₂, he₁, he₂, ho₁, ho₂, ho₁₂⟩ := exists_orthonormal_tangent_frame n hn_sph
  set h : ℝ := δ / 2
  have hh : 0 < h := by positivity
  set K : ℕ := Nat.floor ((θ_hi - θ_lo) / h) + 1
  let N : ℕ → ℕ := fun k =>
    Nat.floor (2 * Real.pi * (Real.sin (θ_lo + (k : ℝ) * h) + h) / h) + 1
  -- Map each ω ∈ S to a pair (k, j) in Σ k ∈ range K, range (N k)
  let θ_of : Space 3 → ℝ := fun ω => Real.arccos (inner ℝ ω n)
  let φ_of : Space 3 → ℝ := fun ω => Complex.arg ⟨inner ℝ ω e₁, inner ℝ ω e₂⟩
  let k_of : Space 3 → ℕ := fun ω => Nat.floor ((θ_of ω - θ_lo) / h)
  let j_of : Space 3 → ℕ := fun ω =>
    min (N (k_of ω) - 1) (Nat.floor ((φ_of ω + Real.pi) / (2 * Real.pi) * (N (k_of ω) : ℝ)))
  let T : Finset (ℕ × ℕ) := (Finset.range K).biUnion (fun k => (Finset.range (N k)).map
    ⟨fun j => (k, j), fun _ _ h => (Prod.mk.inj h).2⟩)
  have hT_card : T.card ≤ ∑ k ∈ Finset.range K, N k := by
    calc T.card ≤ ∑ k ∈ Finset.range K, ((Finset.range (N k)).map _).card := Finset.card_biUnion_le
      _ = ∑ k ∈ Finset.range K, N k := by simp
  have hmaps : Set.MapsTo (fun ω => (k_of ω, j_of ω)) (S : Set (Space 3)) (T : Set (ℕ × ℕ)) := by
    intro ω hω
    have hωS : ω ∈ S := hω
    have hb := hS_band ω hωS
    have hk_lt : k_of ω < K := by
      dsimp only [k_of, K]
      have hle : (θ_of ω - θ_lo) / h ≤ (θ_hi - θ_lo) / h :=
        div_le_div_of_nonneg_right (by linarith [hb.2]) hh.le
      exact Nat.lt_succ_of_le (Nat.floor_mono hle)
    have hj_lt : j_of ω < N (k_of ω) := by
      dsimp only [j_of]
      have hpos : 0 < N (k_of ω) := Nat.succ_pos _
      exact lt_of_le_of_lt (min_le_left _ _) (Nat.sub_lt hpos Nat.one_pos)
    simp only [Finset.mem_coe, T, Finset.mem_biUnion, Finset.mem_range, Finset.mem_map,
      Function.Embedding.coeFn_mk]
    exact ⟨k_of ω, hk_lt, j_of ω, hj_lt, rfl⟩
  have hinj : Set.InjOn (fun ω => (k_of ω, j_of ω)) (S : Set (Space 3)) := by
    intro ω₁ hω₁ ω₂ hω₂ heq
    by_contra hne
    have hω₁S : ω₁ ∈ S := hω₁
    have hω₂S : ω₂ ∈ S := hω₂
    have hk_eq : k_of ω₁ = k_of ω₂ := (Prod.mk.inj heq).1
    have hj_eq : j_of ω₁ = j_of ω₂ := (Prod.mk.inj heq).2
    set k := k_of ω₁
    -- 1. |θ₁ - θ₂| ≤ h and 0 ≤ sin θ_i ≤ sin (θ_lo + k h) + h
    have hθ_band : ∀ ω ∈ S, k_of ω = k →
        θ_lo + (k : ℝ) * h ≤ θ_of ω ∧ θ_of ω < θ_lo + ((k : ℝ) + 1) * h := by
      intro ω hωS hkω
      have hb := hS_band ω hωS
      have hnn : 0 ≤ (θ_of ω - θ_lo) / h := div_nonneg (by linarith [hb.1]) hh.le
      have h1 : (k : ℝ) ≤ (θ_of ω - θ_lo) / h := by
        rw [← hkω]; exact Nat.floor_le hnn
      have h2 : (θ_of ω - θ_lo) / h < (k : ℝ) + 1 := by
        rw [← hkω]; exact Nat.lt_floor_add_one _
      constructor
      · have := (le_div_iff₀ hh).mp h1; linarith
      · have := (div_lt_iff₀ hh).mp h2; linarith
    have hb₁ := hθ_band ω₁ hω₁S rfl
    have hb₂ := hθ_band ω₂ hω₂S hk_eq.symm
    have hθ_diff : |θ_of ω₁ - θ_of ω₂| ≤ h := by
      rw [abs_le]; constructor <;> linarith [hb₁.1, hb₁.2, hb₂.1, hb₂.2]
    have hsin_le : ∀ ω ∈ S, k_of ω = k →
        Real.sin (θ_of ω) ≤ Real.sin (θ_lo + (k : ℝ) * h) + h := by
      intro ω hωS hkω
      have hb := hθ_band ω hωS hkω
      have hlip := abs_sin_sub_le (θ_of ω) (θ_lo + (k : ℝ) * h)
      have habs : |θ_of ω - (θ_lo + (k : ℝ) * h)| ≤ h := by
        rw [abs_of_nonneg (by linarith [hb.1])]; linarith [hb.2]
      linarith [(abs_le.mp hlip).2]
    set s_k := Real.sin (θ_lo + (k : ℝ) * h) + h
    have hs_k_pos : 0 < s_k := by
      have hsin_nn : 0 ≤ Real.sin (θ_lo + (k : ℝ) * h) := by
        have hle_pi : θ_lo + (k : ℝ) * h ≤ Real.pi := by linarith [hb₁.1, (hS_band ω₁ hω₁S).2]
        exact Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) hle_pi
      linarith
    -- 2. |φ₁ - φ₂| ≤ 2π / N k ≤ h / s_k
    have hN_ge : 2 * Real.pi * s_k / h ≤ (N k : ℝ) := by
      dsimp only [N]
      have := Nat.lt_floor_add_one (2 * Real.pi * s_k / h)
      exact_mod_cast le_of_lt (by exact_mod_cast this : 2 * Real.pi * s_k / h < ((Nat.floor (2 * Real.pi * s_k / h) + 1 : ℕ) : ℝ))
    have hN_pos : (0 : ℝ) < (N k : ℝ) := by positivity
    have hφ_cell : ∀ ω, k_of ω = k →
        let j := j_of ω
        (j : ℝ) * (2 * Real.pi / (N k : ℝ)) - Real.pi ≤ φ_of ω ∧
        φ_of ω ≤ ((j : ℝ) + 1) * (2 * Real.pi / (N k : ℝ)) - Real.pi := by
      intro ω hkω
      dsimp only [j_of]
      rw [hkω]
      have harg_gt : -Real.pi < φ_of ω := Complex.neg_pi_lt_arg _
      have harg_le : φ_of ω ≤ Real.pi := Complex.arg_le_pi _
      set u : ℝ := (φ_of ω + Real.pi) / (2 * Real.pi) * (N k : ℝ)
      have hu_nn : 0 ≤ u := by
        have hpi : 0 < Real.pi := Real.pi_pos
        have : 0 ≤ φ_of ω + Real.pi := by linarith
        positivity
      have hu_le : u ≤ (N k : ℝ) := by
        have hpi : 0 < Real.pi := Real.pi_pos
        have hfrac : (φ_of ω + Real.pi) / (2 * Real.pi) ≤ 1 := by
          rw [div_le_one (by positivity)]; linarith
        have := mul_le_mul_of_nonneg_right hfrac hN_pos.le
        simpa [u] using this
      have hpi : 0 < Real.pi := Real.pi_pos
      have hrew : φ_of ω + Real.pi = u * (2 * Real.pi / (N k : ℝ)) := by
        dsimp only [u]; field_simp [ne_of_gt hpi, ne_of_gt hN_pos]
      by_cases hfl : Nat.floor u ≤ N k - 1
      · rw [min_eq_right hfl]
        have h1 : ((Nat.floor u : ℕ) : ℝ) ≤ u := Nat.floor_le hu_nn
        have h2 : u < ((Nat.floor u : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one u
        have hfac : 0 < 2 * Real.pi / (N k : ℝ) := by positivity
        constructor
        · have := mul_le_mul_of_nonneg_right h1 hfac.le; linarith
        · have := mul_le_mul_of_nonneg_right h2.le hfac.le; linarith
      · push Not at hfl
        rw [min_eq_left (le_of_lt hfl)]
        have hNge1 : 1 ≤ N k := Nat.succ_pos _
        have h1 : ((N k - 1 : ℕ) : ℝ) ≤ u := by
          have hfl_ge : N k ≤ Nat.floor u := hfl
          have hfl_R : (N k : ℝ) ≤ (Nat.floor u : ℝ) := by exact_mod_cast hfl_ge
          have hsub : ((N k - 1 : ℕ) : ℝ) = (N k : ℝ) - 1 := by
            rw [Nat.cast_sub hNge1, Nat.cast_one]
          have := Nat.floor_le hu_nn
          linarith
        have h2 : ((N k - 1 : ℕ) : ℝ) + 1 = (N k : ℝ) := by
          rw [Nat.cast_sub hNge1, Nat.cast_one]; ring
        have hfac : 0 < 2 * Real.pi / (N k : ℝ) := by positivity
        constructor
        · have := mul_le_mul_of_nonneg_right h1 hfac.le; linarith
        · rw [h2]; have := mul_le_mul_of_nonneg_right hu_le hfac.le; linarith
    have hφ₁ := hφ_cell ω₁ rfl
    have hφ₂ := hφ_cell ω₂ hk_eq.symm
    rw [hj_eq] at hφ₁
    have hφ_diff : |φ_of ω₁ - φ_of ω₂| ≤ 2 * Real.pi / (N k : ℝ) := by
      rw [abs_le]; constructor <;> linarith [hφ₁.1, hφ₁.2, hφ₂.1, hφ₂.2]
    have hφ_bound : |φ_of ω₁ - φ_of ω₂| ≤ h / s_k := by
      have h1 : 2 * Real.pi / (N k : ℝ) ≤ h / s_k := by
        rw [div_le_div_iff₀ hN_pos hs_k_pos]
        have := (div_le_iff₀ hh).mp hN_ge
        linarith
      exact le_trans hφ_diff h1
    -- 3. Combine into ‖ω₁ - ω₂‖² ≤ h² + h² = δ² / 2 < δ², contradiction!
    have hdist := sphere_spherical_dist_sq_le e₁ e₂ n ω₁ ω₂ he₁ he₂ hn ho₁ ho₂ ho₁₂
      (hS_sph ω₁ hω₁S) (hS_sph ω₂ hω₂S)
    dsimp only at hdist
    have hs1_nn : 0 ≤ Real.sin (θ_of ω₁) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (Real.arccos_nonneg _) (Real.arccos_le_pi _)
    have hs2_nn : 0 ≤ Real.sin (θ_of ω₂) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (Real.arccos_nonneg _) (Real.arccos_le_pi _)
    have hs1_le : Real.sin (θ_of ω₁) ≤ s_k := hsin_le ω₁ hω₁S rfl
    have hs2_le : Real.sin (θ_of ω₂) ≤ s_k := hsin_le ω₂ hω₂S hk_eq.symm
    have hterm1 : (θ_of ω₁ - θ_of ω₂) ^ 2 ≤ h ^ 2 := by
      nlinarith [sq_abs (θ_of ω₁ - θ_of ω₂), abs_nonneg (θ_of ω₁ - θ_of ω₂)]
    have hterm2 : Real.sin (θ_of ω₁) * Real.sin (θ_of ω₂) * (φ_of ω₁ - φ_of ω₂) ^ 2 ≤ h ^ 2 := by
      have hprod_s : Real.sin (θ_of ω₁) * Real.sin (θ_of ω₂) ≤ s_k ^ 2 := by
        nlinarith
      have hphi_sq : (φ_of ω₁ - φ_of ω₂) ^ 2 ≤ (h / s_k) ^ 2 := by
        nlinarith [sq_abs (φ_of ω₁ - φ_of ω₂), abs_nonneg (φ_of ω₁ - φ_of ω₂)]
      have hmul := mul_le_mul hprod_s hphi_sq (sq_nonneg _) (sq_nonneg s_k)
      have hrew : s_k ^ 2 * (h / s_k) ^ 2 = h ^ 2 := by
        field_simp [ne_of_gt hs_k_pos]
      linarith
    have hsep := hS_sep ω₁ hω₁S ω₂ hω₂S hne
    have hsep_sq : δ ^ 2 ≤ ‖ω₁ - ω₂‖ ^ 2 := by nlinarith [norm_nonneg (ω₁ - ω₂)]
    have h2h : h ^ 2 + h ^ 2 = δ ^ 2 / 2 := by dsimp only [h]; ring
    nlinarith
  exact le_trans (Finset.card_le_card_of_injOn (fun ω => (k_of ω, j_of ω)) hmaps hinj) hT_card

/-- **Lemma 5.2 (Part 1, `lem:archimedes-zone`)**: For any `c_sep / A`-separated subset
`Θ ⊂ 𝕊²` (`A ≥ 2`, `c_sep > 0`), any unit normal `n ∈ 𝕊²`, any `c₀ ∈ ℝ`, and any
`w ≥ 1 / A`, the spherical zone `{ω ∈ 𝕊² : |⟨ω, n⟩ - c₀| ≤ w}` contains at most
`C_zone * w * A²` points of `Θ`. -/
theorem lem_5_2_archimedes_zone (c_sep : ℝ) (hcsep : 0 < c_sep) :
    ∃ C_zone : ℝ, 0 < C_zone ∧
      ∀ (A : ℝ), 2 ≤ A →
        ∀ (Θ : Finset (Space 3)),
          (∀ θ ∈ Θ, θ ∈ unitSphere 3) →
          IsSeparated (c_sep / A) Θ →
          ∀ (n : Space 3), ‖n‖ = 1 →
            ∀ (c₀ w : ℝ), 1 / A ≤ w →
              ((Θ.filter (fun ω => |inner ℝ ω n - c₀| ≤ w)).card : ℝ) ≤
                C_zone * w * A ^ 2 := by
  let c₀_min : ℝ := min c_sep 1
  have hc₀_pos : 0 < c₀_min := lt_min hcsep zero_lt_one
  have hc₀_le1 : c₀_min ≤ 1 := min_le_right _ _
  have hc₀_le : c₀_min ≤ c_sep := min_le_left _ _
  let C_zone : ℝ := (200 * Real.pi ^ 2 + 200) / c₀_min ^ 2
  refine ⟨C_zone, div_pos (by positivity) (sq_pos_of_pos hc₀_pos), ?_⟩
  intro A hA Θ hΘ_sph hΘ_sep n hn c₀ w hw
  have hApos : 0 < A := by linarith
  have hw_pos : 0 < w := lt_of_lt_of_le (by positivity) hw
  set S := Θ.filter (fun ω => |inner ℝ ω n - c₀| ≤ w)
  by_cases hS : S = ∅
  · rw [hS, Finset.card_empty, Nat.cast_zero]
    have hCz_pos : 0 < C_zone := div_pos (by positivity) (sq_pos_of_pos hc₀_pos)
    positivity
  let δ : ℝ := c₀_min / A
  have hδ_pos : 0 < δ := by positivity
  have hδ_le_w : δ ≤ w := by
    have : c₀_min / A ≤ 1 / A := div_le_div_of_nonneg_right hc₀_le1 hApos.le
    linarith
  have hδ_le_half : δ ≤ 1 / 2 := by
    have : c₀_min / A ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hApos (by norm_num : (0 : ℝ) < 2)]; linarith
    exact this
  have hS_sep : IsSeparated δ S := by
    intro x hx y hy hxy
    have h1 := hΘ_sep x (mem_filter.mp hx).1 y (mem_filter.mp hy).1 hxy
    have h2 : δ ≤ c_sep / A := div_le_div_of_nonneg_right hc₀_le hApos.le
    linarith
  have hS_sph : ∀ ω ∈ S, ω ∈ unitSphere 3 := fun ω hω => hΘ_sph ω (mem_filter.mp hω).1
  -- Clipped z-interval [z_lo, z_hi] ⊆ [-1, 1]
  let z_lo : ℝ := max (-1 : ℝ) (c₀ - w)
  let z_hi : ℝ := min (1 : ℝ) (c₀ + w)
  -- Since S is nonempty, z_lo ≤ z_hi
  obtain ⟨ω₀, hω₀⟩ := Finset.nonempty_iff_ne_empty.mpr hS
  have hz_ord : z_lo ≤ z_hi := by
    have hω₀_norm : ‖ω₀‖ = 1 := by simpa [unitSphere] using hS_sph ω₀ hω₀
    have h1 : |inner ℝ ω₀ n| ≤ 1 := by
      calc |inner ℝ ω₀ n| ≤ ‖ω₀‖ * ‖n‖ := abs_real_inner_le_norm ω₀ n
        _ = 1 := by rw [hω₀_norm, hn, mul_one]
    have h2 : |inner ℝ ω₀ n - c₀| ≤ w := (mem_filter.mp hω₀).2
    have h1' := abs_le.mp h1
    have h2' := abs_le.mp h2
    have hlo : z_lo ≤ inner ℝ ω₀ n := max_le h1'.1 (by linarith)
    have hhi : inner ℝ ω₀ n ≤ z_hi := le_min h1'.2 (by linarith)
    linarith
  have hz_lo_mem : z_lo ∈ Set.Icc (-1 : ℝ) 1 :=
    ⟨le_max_left _ _, le_trans hz_ord (min_le_left _ _)⟩
  have hz_hi_mem : z_hi ∈ Set.Icc (-1 : ℝ) 1 :=
    ⟨le_trans (le_max_left _ _) hz_ord, min_le_left _ _⟩
  let θ_lo : ℝ := Real.arccos z_hi
  let θ_hi : ℝ := Real.arccos z_lo
  have hθ_lo_nn : 0 ≤ θ_lo := Real.arccos_nonneg _
  have hθ_hi_pi : θ_hi ≤ Real.pi := Real.arccos_le_pi _
  have hθ_ord : θ_lo ≤ θ_hi := Real.arccos_le_arccos hz_ord
  have hS_band : ∀ ω ∈ S, θ_lo ≤ Real.arccos (inner ℝ ω n) ∧ Real.arccos (inner ℝ ω n) ≤ θ_hi := by
    intro ω hω
    have hω_norm : ‖ω‖ = 1 := by simpa [unitSphere] using hS_sph ω hω
    have h1 : |inner ℝ ω n| ≤ 1 := by
      calc |inner ℝ ω n| ≤ ‖ω‖ * ‖n‖ := abs_real_inner_le_norm ω n
        _ = 1 := by rw [hω_norm, hn, mul_one]
    have h2 : |inner ℝ ω n - c₀| ≤ w := (mem_filter.mp hω).2
    have h1' := abs_le.mp h1
    have h2' := abs_le.mp h2
    have hlo : z_lo ≤ inner ℝ ω n := max_le h1'.1 (by linarith)
    have hhi : inner ℝ ω n ≤ z_hi := le_min h1'.2 (by linarith)
    exact ⟨Real.arccos_le_arccos hhi, Real.arccos_le_arccos hlo⟩
  -- Apply grid packing bound
  have hgrid := sphere_band_grid_card_le n hn δ θ_lo θ_hi hδ_pos hθ_lo_nn hθ_ord hθ_hi_pi
    S hS_sph hS_sep hS_band
  dsimp only at hgrid
  set h : ℝ := δ / 2
  have hh : 0 < h := by positivity
  set K : ℕ := Nat.floor ((θ_hi - θ_lo) / h) + 1
  have hcard_R : (S.card : ℝ) ≤
      ∑ k ∈ Finset.range K,
        ((Nat.floor (2 * Real.pi * (Real.sin (θ_lo + (k : ℝ) * h) + h) / h) + 1 : ℕ) : ℝ) := by
    exact_mod_cast hgrid
  -- Bound each summand using trigonometric Archimedes height bound
  have hh_le : h ≤ 1 / 4 := by dsimp only [h]; linarith
  have hterm : ∀ k ∈ Finset.range K,
      ((Nat.floor (2 * Real.pi * (Real.sin (θ_lo + (k : ℝ) * h) + h) / h) + 1 : ℕ) : ℝ) ≤
        (Real.pi ^ 2 / h ^ 2) * (Real.cos (θ_lo + (k : ℝ) * h) - Real.cos (θ_lo + ((k + 1 : ℕ) : ℝ) * h)) +
          (2 * Real.pi ^ 2 + 4 * Real.pi + 1) := by
    intro k hk
    have hk_lt : k < K := Finset.mem_range.mp hk
    have hk_le : (k : ℝ) * h ≤ θ_hi - θ_lo := by
      have hnat : k ≤ Nat.floor ((θ_hi - θ_lo) / h) := Nat.lt_succ_iff.mp hk_lt
      have hr : (k : ℝ) ≤ (Nat.floor ((θ_hi - θ_lo) / h) : ℝ) := Nat.cast_le.mpr hnat
      have hfl' : (Nat.floor ((θ_hi - θ_lo) / h) : ℝ) ≤ (θ_hi - θ_lo) / h :=
        Nat.floor_le (div_nonneg (by linarith) hh.le)
      exact (le_div_iff₀ hh).mp (le_trans hr hfl')
    have ha0 : 0 ≤ θ_lo + (k : ℝ) * h := by positivity
    have hapi : θ_lo + (k : ℝ) * h ≤ Real.pi := by linarith
    have hsin_nn : 0 ≤ Real.sin (θ_lo + (k : ℝ) * h) :=
      Real.sin_nonneg_of_nonneg_of_le_pi ha0 hapi
    have hfl : ((Nat.floor (2 * Real.pi * (Real.sin (θ_lo + (k : ℝ) * h) + h) / h) : ℕ) : ℝ) ≤
        2 * Real.pi * (Real.sin (θ_lo + (k : ℝ) * h) + h) / h :=
      Nat.floor_le (by positivity)
    have hmvt := mul_sin_le_cos_sub_cos (θ_lo + (k : ℝ) * h) h ha0 hapi hh hh_le
    have hnext : θ_lo + ((k + 1 : ℕ) : ℝ) * h = θ_lo + (k : ℝ) * h + h := by
      push_cast; ring
    rw [hnext]
    have hrew : 2 * Real.pi * (Real.sin (θ_lo + (k : ℝ) * h) + h) / h =
        (2 * Real.pi / h ^ 2) * (h * Real.sin (θ_lo + (k : ℝ) * h)) + 2 * Real.pi := by
      field_simp [ne_of_gt hh]
    have hmul := mul_le_mul_of_nonneg_left hmvt (show 0 ≤ 2 * Real.pi / h ^ 2 by positivity)
    have hrew2 : (2 * Real.pi / h ^ 2) *
        ((Real.pi / 2) * (Real.cos (θ_lo + (k : ℝ) * h) - Real.cos (θ_lo + (k : ℝ) * h + h)) +
          (Real.pi + 1) * h ^ 2) =
        (Real.pi ^ 2 / h ^ 2) * (Real.cos (θ_lo + (k : ℝ) * h) - Real.cos (θ_lo + (k : ℝ) * h + h)) +
          (2 * Real.pi ^ 2 + 2 * Real.pi) := by
      field_simp [ne_of_gt hh]
    push_cast
    linarith
  have hsum_le : (S.card : ℝ) ≤
      (Real.pi ^ 2 / h ^ 2) * (Real.cos θ_lo - Real.cos (θ_lo + (K : ℝ) * h)) +
        (K : ℝ) * (2 * Real.pi ^ 2 + 4 * Real.pi + 1) := by
    have h1 := le_trans hcard_R (Finset.sum_le_sum hterm)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
    have htel : ∑ k ∈ Finset.range K,
        (Real.cos (θ_lo + (k : ℝ) * h) - Real.cos (θ_lo + ((k + 1 : ℕ) : ℝ) * h)) =
        Real.cos θ_lo - Real.cos (θ_lo + (K : ℝ) * h) := by
      have := Finset.sum_range_sub' (fun k : ℕ => Real.cos (θ_lo + (k : ℝ) * h)) K
      simpa using this
    rw [htel] at h1
    exact h1
  -- Bound cos θ_lo - cos (θ_lo + K h) ≤ 2 w + h
  have hcos_diff : Real.cos θ_lo - Real.cos (θ_lo + (K : ℝ) * h) ≤ 2 * w + h := by
    have hcos_lo : Real.cos θ_lo = z_hi := Real.cos_arccos hz_hi_mem.1 hz_hi_mem.2
    have hcos_hi : Real.cos θ_hi = z_lo := Real.cos_arccos hz_lo_mem.1 hz_lo_mem.2
    have hclip : z_hi - z_lo ≤ 2 * w := archimedes_clipped_height_le c₀ w hw_pos.le
    have hKh_hi : θ_hi ≤ θ_lo + (K : ℝ) * h := by
      dsimp only [K]
      have h1 := Nat.lt_floor_add_one ((θ_hi - θ_lo) / h)
      have h2 : (θ_hi - θ_lo) / h ≤ ((Nat.floor ((θ_hi - θ_lo) / h) + 1 : ℕ) : ℝ) := by
        exact_mod_cast le_of_lt (by exact_mod_cast h1 : (θ_hi - θ_lo) / h < ((Nat.floor ((θ_hi - θ_lo) / h) + 1 : ℕ) : ℝ))
      have := (div_le_iff₀ hh).mp h2; linarith
    have hKh_ub : θ_lo + (K : ℝ) * h ≤ θ_hi + h := by
      dsimp only [K]
      have h1 : (Nat.floor ((θ_hi - θ_lo) / h) : ℝ) ≤ (θ_hi - θ_lo) / h :=
        Nat.floor_le (div_nonneg (by linarith) hh.le)
      have h2 := (le_div_iff₀ hh).mp h1
      push_cast; linarith
    have hlip : |Real.cos θ_hi - Real.cos (θ_lo + (K : ℝ) * h)| ≤ h := by
      calc |Real.cos θ_hi - Real.cos (θ_lo + (K : ℝ) * h)|
          ≤ |θ_hi - (θ_lo + (K : ℝ) * h)| := abs_cos_sub_le _ _
        _ ≤ h := by rw [abs_le]; constructor <;> linarith
    linarith [(abs_le.mp hlip).2]
  -- Bound θ_hi - θ_lo ≤ π * √w
  have hθ_len : θ_hi - θ_lo ≤ Real.pi * Real.sqrt w := by
    have h1 := cos_sub_cos_ge_sq θ_lo θ_hi hθ_lo_nn hθ_ord hθ_hi_pi
    have hcos_lo : Real.cos θ_lo = z_hi := Real.cos_arccos hz_hi_mem.1 hz_hi_mem.2
    have hcos_hi : Real.cos θ_hi = z_lo := Real.cos_arccos hz_lo_mem.1 hz_lo_mem.2
    have hclip : z_hi - z_lo ≤ 2 * w := archimedes_clipped_height_le c₀ w hw_pos.le
    rw [hcos_lo, hcos_hi] at h1
    have hsq : (θ_hi - θ_lo) ^ 2 ≤ (Real.pi * Real.sqrt w) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hw_pos.le]
      have hpi_sq : 0 < Real.pi ^ 2 := by positivity
      have hmul := mul_le_mul_of_nonneg_left (le_trans h1 hclip) hpi_sq.le
      have hrew : Real.pi ^ 2 * (2 / Real.pi ^ 2 * (θ_hi - θ_lo) ^ 2) = 2 * (θ_hi - θ_lo) ^ 2 := by
        field_simp [ne_of_gt Real.pi_pos]
      linarith
    have hnn1 : 0 ≤ θ_hi - θ_lo := by linarith
    have hnn2 : 0 ≤ Real.pi * Real.sqrt w := by positivity
    nlinarith
  -- Bound K ≤ (θ_hi - θ_lo) / h + 1 ≤ 2π √w / δ + 1
  have hK_le : (K : ℝ) ≤ 2 * Real.pi * Real.sqrt w / δ + 1 := by
    dsimp only [K]
    have h1 : (Nat.floor ((θ_hi - θ_lo) / h) : ℝ) ≤ (θ_hi - θ_lo) / h :=
      Nat.floor_le (div_nonneg (by linarith) hh.le)
    have h2 : (θ_hi - θ_lo) / h ≤ (Real.pi * Real.sqrt w) / (δ / 2) :=
      div_le_div_of_nonneg_right hθ_len hh.le
    have hrew : (Real.pi * Real.sqrt w) / (δ / 2) = 2 * Real.pi * Real.sqrt w / δ := by
      field_simp [ne_of_gt hδ_pos]
    push_cast; linarith
  -- Key inequalities: √w / δ ≤ w / δ² and 1 ≤ w / δ² (since δ ≤ w and δ ≤ 1/2)
  have hsqrt_le : Real.sqrt w / δ ≤ w / δ ^ 2 := by
    rw [div_le_div_iff₀ hδ_pos (sq_pos_of_pos hδ_pos)]
    have h1 : Real.sqrt w * δ ≤ w := by
      have hsq : (Real.sqrt w * δ) ^ 2 ≤ w ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hw_pos.le]
        have : δ ^ 2 ≤ w := by nlinarith
        nlinarith
      nlinarith [Real.sqrt_nonneg w]
    nlinarith
  have hone_le : 1 ≤ w / δ ^ 2 := by
    rw [one_le_div (sq_pos_of_pos hδ_pos)]
    nlinarith
  -- Final assembly
  have hpi : 0 < Real.pi := Real.pi_pos
  have htermA : (Real.pi ^ 2 / h ^ 2) * (Real.cos θ_lo - Real.cos (θ_lo + (K : ℝ) * h)) ≤
      12 * Real.pi ^ 2 * (w / δ ^ 2) := by
    have hrew : Real.pi ^ 2 / h ^ 2 = 4 * Real.pi ^ 2 / δ ^ 2 := by
      dsimp only [h]; field_simp [ne_of_gt hδ_pos]; ring
    rw [hrew]
    have h1 : Real.cos θ_lo - Real.cos (θ_lo + (K : ℝ) * h) ≤ 3 * w := by
      have : h ≤ w := by dsimp only [h]; linarith
      linarith
    have hmul := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 4 * Real.pi ^ 2 / δ ^ 2 by positivity)
    have hrew2 : (4 * Real.pi ^ 2 / δ ^ 2) * (3 * w) = 12 * Real.pi ^ 2 * (w / δ ^ 2) := by ring
    linarith
  have htermB : (K : ℝ) * (2 * Real.pi ^ 2 + 4 * Real.pi + 1) ≤
      (2 * Real.pi + 1) * (2 * Real.pi ^ 2 + 4 * Real.pi + 1) * (w / δ ^ 2) := by
    have hK2 : (K : ℝ) ≤ (2 * Real.pi + 1) * (w / δ ^ 2) := by
      have h1 : 2 * Real.pi * Real.sqrt w / δ = 2 * Real.pi * (Real.sqrt w / δ) := by ring
      rw [h1] at hK_le
      nlinarith
    have hmul := mul_le_mul_of_nonneg_right hK2 (by positivity : 0 ≤ 2 * Real.pi ^ 2 + 4 * Real.pi + 1)
    have hrew : (2 * Real.pi + 1) * (w / δ ^ 2) * (2 * Real.pi ^ 2 + 4 * Real.pi + 1) =
        (2 * Real.pi + 1) * (2 * Real.pi ^ 2 + 4 * Real.pi + 1) * (w / δ ^ 2) := by ring
    linarith
  have hwδ : w / δ ^ 2 = (1 / c₀_min ^ 2) * w * A ^ 2 := by
    dsimp only [δ]; field_simp [ne_of_gt hc₀_pos, ne_of_gt hApos]
  have htot : (S.card : ℝ) ≤
      (12 * Real.pi ^ 2 + (2 * Real.pi + 1) * (2 * Real.pi ^ 2 + 4 * Real.pi + 1)) * (w / δ ^ 2) := by
    linarith
  have hconst : 12 * Real.pi ^ 2 + (2 * Real.pi + 1) * (2 * Real.pi ^ 2 + 4 * Real.pi + 1) ≤
      200 * Real.pi ^ 2 + 200 := by
    have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hpi4 : Real.pi < 4 := Real.pi_lt_four
    nlinarith
  have hfinal : (S.card : ℝ) ≤ (200 * Real.pi ^ 2 + 200) * (w / δ ^ 2) :=
    le_trans htot (mul_le_mul_of_nonneg_right hconst (by positivity))
  rw [hwδ] at hfinal
  dsimp only [C_zone]
  have hrew : (200 * Real.pi ^ 2 + 200) * (1 / c₀_min ^ 2 * w * A ^ 2) =
      (200 * Real.pi ^ 2 + 200) / c₀_min ^ 2 * w * A ^ 2 := by ring
  linarith

/-- **Lemma 5.2 (Part 2, spherical cap count)**: For any `c_sep / A`-separated subset
`Θ ⊂ 𝕊²` (`A ≥ 2`, `c_sep > 0`), any `ω₀ ∈ 𝕊²`, and any `r ≥ 1 / A`, the spherical cap
`{ω ∈ 𝕊² : ‖ω - ω₀‖ ≤ r}` contains at most `C_cap * r² * A²` points of `Θ`. -/
theorem lem_5_2_spherical_cap_count (c_sep : ℝ) (hcsep : 0 < c_sep) :
    ∃ C_cap : ℝ, 0 < C_cap ∧
      ∀ (A : ℝ), 2 ≤ A →
        ∀ (Θ : Finset (Space 3)),
          (∀ θ ∈ Θ, θ ∈ unitSphere 3) →
          IsSeparated (c_sep / A) Θ →
          ∀ (ω₀ : Space 3), ω₀ ∈ unitSphere 3 →
            ∀ (r : ℝ), 1 / A ≤ r →
              ((Θ.filter (fun ω => ‖ω - ω₀‖ ≤ r)).card : ℝ) ≤
                C_cap * r ^ 2 * A ^ 2 := by
  obtain ⟨C_zone, hCz_pos, hzone⟩ := lem_5_2_archimedes_zone c_sep hcsep
  let c₀_min : ℝ := min c_sep 1
  have hc₀_pos : 0 < c₀_min := lt_min hcsep zero_lt_one
  have hc₀_le1 : c₀_min ≤ 1 := min_le_right _ _
  have hc₀_le : c₀_min ≤ c_sep := min_le_left _ _
  let C_cap : ℝ := max C_zone ((100 * Real.pi ^ 3 + 100) / c₀_min ^ 2)
  refine ⟨C_cap, lt_of_lt_of_le hCz_pos (le_max_left _ _), ?_⟩
  intro A hA Θ hΘ_sph hΘ_sep ω₀ hω₀ r hr
  have hApos : 0 < A := by linarith
  have hr_pos : 0 < r := lt_of_lt_of_le (by positivity) hr
  have hω₀_norm : ‖ω₀‖ = 1 := by simpa [unitSphere] using hω₀
  by_cases hr1 : 1 ≤ r
  · -- Large cap r ≥ 1: every ω ∈ unitSphere 3 lies in the full zone |⟨ω, ω₀⟩ - 0| ≤ 1
    have hsub : Θ.filter (fun ω => ‖ω - ω₀‖ ≤ r) ⊆ Θ.filter (fun ω => |inner ℝ ω ω₀ - 0| ≤ 1) := by
      intro ω hω
      rw [mem_filter] at hω ⊢
      refine ⟨hω.1, ?_⟩
      have hωn : ‖ω‖ = 1 := by simpa [unitSphere] using hΘ_sph ω hω.1
      rw [sub_zero]
      calc |inner ℝ ω ω₀| ≤ ‖ω‖ * ‖ω₀‖ := abs_real_inner_le_norm ω ω₀
        _ = 1 := by rw [hωn, hω₀_norm, mul_one]
    have hcard : ((Θ.filter (fun ω => ‖ω - ω₀‖ ≤ r)).card : ℝ) ≤
        ((Θ.filter (fun ω => |inner ℝ ω ω₀ - 0| ≤ 1)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    have hz := hzone A hA Θ hΘ_sph hΘ_sep ω₀ hω₀_norm 0 1 (by rw [div_le_one hApos]; linarith)
    have hr2 : 1 ≤ r ^ 2 := by nlinarith
    have hCz_le : C_zone ≤ C_cap := le_max_left _ _
    have hstep : C_zone * 1 * A ^ 2 ≤ C_cap * r ^ 2 * A ^ 2 := by
      have h1 : C_zone * 1 ≤ C_cap * r ^ 2 := by nlinarith
      exact mul_le_mul_of_nonneg_right h1 (sq_nonneg A)
    linarith
  · -- Small cap 1 / A ≤ r < 1: polar angle θ = arccos ⟨ω, ω₀⟩ ≤ π * r / 2
    push Not at hr1
    set S := Θ.filter (fun ω => ‖ω - ω₀‖ ≤ r)
    let δ : ℝ := c₀_min / A
    have hδ_pos : 0 < δ := by positivity
    have hδ_le_r : δ ≤ r := by
      have : c₀_min / A ≤ 1 / A := div_le_div_of_nonneg_right hc₀_le1 hApos.le
      linarith
    have hS_sep : IsSeparated δ S := by
      intro x hx y hy hxy
      have h1 := hΘ_sep x (mem_filter.mp hx).1 y (mem_filter.mp hy).1 hxy
      have h2 : δ ≤ c_sep / A := div_le_div_of_nonneg_right hc₀_le hApos.le
      linarith
    have hS_sph : ∀ ω ∈ S, ω ∈ unitSphere 3 := fun ω hω => hΘ_sph ω (mem_filter.mp hω).1
    let θ_hi : ℝ := min Real.pi (Real.pi * r)
    have hθ_hi_nn : 0 ≤ θ_hi := le_min Real.pi_pos.le (by positivity)
    have hθ_hi_pi : θ_hi ≤ Real.pi := min_le_left _ _
    have hS_band : ∀ ω ∈ S, 0 ≤ Real.arccos (inner ℝ ω ω₀) ∧ Real.arccos (inner ℝ ω ω₀) ≤ θ_hi := by
      intro ω hω
      refine ⟨Real.arccos_nonneg _, le_min (Real.arccos_le_pi _) ?_⟩
      have hωn : ‖ω‖ = 1 := by simpa [unitSphere] using hS_sph ω hω
      have hd : ‖ω - ω₀‖ ≤ r := (mem_filter.mp hω).2
      -- 1 - ⟨ω, ω₀⟩ = (1/2) ‖ω - ω₀‖² ≤ r² / 2
      have hinner : 1 - inner ℝ ω ω₀ ≤ r ^ 2 / 2 := by
        have hsq : ‖ω - ω₀‖ ^ 2 = 2 - 2 * inner ℝ ω ω₀ := by
          rw [norm_sub_sq_real, hωn, hω₀_norm]; ring
        have hle : ‖ω - ω₀‖ ^ 2 ≤ r ^ 2 := by nlinarith [norm_nonneg (ω - ω₀)]
        linarith
      have hcos_lb := cos_sub_cos_ge_sq 0 (Real.arccos (inner ℝ ω ω₀)) le_rfl
        (Real.arccos_nonneg _) (Real.arccos_le_pi _)
      have hz_mem : inner ℝ ω ω₀ ∈ Set.Icc (-1 : ℝ) 1 := by
        have habs : |inner ℝ ω ω₀| ≤ 1 := by
          calc |inner ℝ ω ω₀| ≤ ‖ω‖ * ‖ω₀‖ := abs_real_inner_le_norm ω ω₀
            _ = 1 := by rw [hωn, hω₀_norm, mul_one]
        exact abs_le.mp habs
      rw [Real.cos_zero, Real.cos_arccos hz_mem.1 hz_mem.2, sub_zero] at hcos_lb
      have hsq : Real.arccos (inner ℝ ω ω₀) ^ 2 ≤ (Real.pi * r) ^ 2 := by
        have h1 : (2 / Real.pi ^ 2) * Real.arccos (inner ℝ ω ω₀) ^ 2 ≤ r ^ 2 / 2 :=
          le_trans hcos_lb hinner
        have hmul := mul_le_mul_of_nonneg_left h1 (show 0 ≤ Real.pi ^ 2 by positivity)
        have hrew : Real.pi ^ 2 * (2 / Real.pi ^ 2 * Real.arccos (inner ℝ ω ω₀) ^ 2) =
            2 * Real.arccos (inner ℝ ω ω₀) ^ 2 := by
          field_simp [ne_of_gt Real.pi_pos]
        have h2 : 2 * Real.arccos (inner ℝ ω ω₀) ^ 2 ≤ Real.pi ^ 2 * (r ^ 2 / 2) := by
          linarith
        have h3 : Real.pi ^ 2 * (r ^ 2 / 2) = (Real.pi * r) ^ 2 / 2 := by ring
        rw [h3] at h2
        have hsq_nn : 0 ≤ (Real.pi * r) ^ 2 := sq_nonneg (Real.pi * r)
        linarith
      have hnn1 : 0 ≤ Real.arccos (inner ℝ ω ω₀) := Real.arccos_nonneg _
      have hnn2 : 0 ≤ Real.pi * r := by positivity
      nlinarith
    -- Apply grid packing on [0, θ_hi]
    have hgrid := sphere_band_grid_card_le ω₀ hω₀_norm δ 0 θ_hi hδ_pos le_rfl hθ_hi_nn hθ_hi_pi
      S hS_sph hS_sep hS_band
    dsimp only at hgrid
    set h : ℝ := δ / 2
    have hh : 0 < h := by positivity
    set K : ℕ := Nat.floor ((θ_hi - 0) / h) + 1
    have hcard_R : (S.card : ℝ) ≤
        ∑ k ∈ Finset.range K,
          ((Nat.floor (2 * Real.pi * (Real.sin (0 + (k : ℝ) * h) + h) / h) + 1 : ℕ) : ℝ) := by
      exact_mod_cast hgrid
    -- On every band k < K, sin (k * h) ≤ k * h ≤ θ_hi ≤ π * r
    have hterm_ub : ∀ k ∈ Finset.range K,
        ((Nat.floor (2 * Real.pi * (Real.sin (0 + (k : ℝ) * h) + h) / h) + 1 : ℕ) : ℝ) ≤
          (4 * Real.pi ^ 2 + 2 * Real.pi + 1) * (r / δ) := by
      intro k hk
      have hk_le : (k : ℝ) * h ≤ θ_hi := by
        have hnat : k ≤ Nat.floor ((θ_hi - 0) / h) := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hrk : (k : ℝ) ≤ (Nat.floor ((θ_hi - 0) / h) : ℝ) := Nat.cast_le.mpr hnat
        have hfl : (Nat.floor ((θ_hi - 0) / h) : ℝ) ≤ (θ_hi - 0) / h :=
          Nat.floor_le (div_nonneg (by linarith) hh.le)
        have hmul := (le_div_iff₀ hh).mp (le_trans hrk hfl)
        linarith
      have hsin_le : Real.sin (0 + (k : ℝ) * h) ≤ Real.pi * r := by
        rw [zero_add]
        calc Real.sin ((k : ℝ) * h) ≤ (k : ℝ) * h := Real.sin_le (by positivity)
          _ ≤ θ_hi := hk_le
          _ ≤ Real.pi * r := min_le_right _ _
      have hsin_nn : 0 ≤ Real.sin (0 + (k : ℝ) * h) := by
        rw [zero_add]
        exact Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (le_trans hk_le hθ_hi_pi)
      have hfl : ((Nat.floor (2 * Real.pi * (Real.sin (0 + (k : ℝ) * h) + h) / h) : ℕ) : ℝ) ≤
          2 * Real.pi * (Real.sin (0 + (k : ℝ) * h) + h) / h :=
        Nat.floor_le (by positivity)
      have h1 : 2 * Real.pi * (Real.sin (0 + (k : ℝ) * h) + h) / h ≤
          4 * Real.pi ^ 2 * (r / δ) + 2 * Real.pi := by
        have hle : Real.sin (0 + (k : ℝ) * h) + h ≤ Real.pi * r + h := by linarith
        have hmul : 2 * Real.pi * (Real.sin (0 + (k : ℝ) * h) + h) / h ≤
            2 * Real.pi * (Real.pi * r + h) / h :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hle (by positivity)) hh.le
        have hrew : 2 * Real.pi * (Real.pi * r + h) / h =
            4 * Real.pi ^ 2 * (r / δ) + 2 * Real.pi := by
          dsimp only [h]; field_simp [ne_of_gt hδ_pos]; ring
        linarith
      have hrδ : 1 ≤ r / δ := (one_le_div hδ_pos).mpr hδ_le_r
      push_cast
      nlinarith [Real.pi_pos]
    have hK_le : (K : ℝ) ≤ (2 * Real.pi + 1) * (r / δ) := by
      dsimp only [K]
      have h1 : (Nat.floor ((θ_hi - 0) / h) : ℝ) ≤ (θ_hi - 0) / h :=
        Nat.floor_le (div_nonneg (by linarith) hh.le)
      have h2 : (θ_hi - 0) / h ≤ (Real.pi * r) / (δ / 2) :=
        div_le_div_of_nonneg_right (by linarith [min_le_right Real.pi (Real.pi * r)]) hh.le
      have hrew : (Real.pi * r) / (δ / 2) = 2 * Real.pi * (r / δ) := by
        field_simp [ne_of_gt hδ_pos]
      have hrδ : 1 ≤ r / δ := (one_le_div hδ_pos).mpr hδ_le_r
      push_cast; linarith
    have hsum : (S.card : ℝ) ≤ (K : ℝ) * ((4 * Real.pi ^ 2 + 2 * Real.pi + 1) * (r / δ)) := by
      calc (S.card : ℝ)
          ≤ ∑ _k ∈ Finset.range K, ((4 * Real.pi ^ 2 + 2 * Real.pi + 1) * (r / δ)) :=
            le_trans hcard_R (Finset.sum_le_sum hterm_ub)
        _ = (K : ℝ) * ((4 * Real.pi ^ 2 + 2 * Real.pi + 1) * (r / δ)) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hpi1 : (1 : ℝ) < Real.pi := by linarith [Real.pi_gt_three]
    have hconst : (2 * Real.pi + 1) * (4 * Real.pi ^ 2 + 2 * Real.pi + 1) ≤ 100 * Real.pi ^ 3 + 100 := by
      nlinarith
    have hmul : (S.card : ℝ) ≤ (100 * Real.pi ^ 3 + 100) * (r / δ) ^ 2 := by
      have hfac : 0 ≤ (4 * Real.pi ^ 2 + 2 * Real.pi + 1) * (r / δ) := by positivity
      have h1 : (K : ℝ) * ((4 * Real.pi ^ 2 + 2 * Real.pi + 1) * (r / δ)) ≤
          ((2 * Real.pi + 1) * (r / δ)) * ((4 * Real.pi ^ 2 + 2 * Real.pi + 1) * (r / δ)) :=
        mul_le_mul_of_nonneg_right hK_le hfac
      have h2 : ((2 * Real.pi + 1) * (r / δ)) * ((4 * Real.pi ^ 2 + 2 * Real.pi + 1) * (r / δ)) =
          ((2 * Real.pi + 1) * (4 * Real.pi ^ 2 + 2 * Real.pi + 1)) * (r / δ) ^ 2 := by ring
      nlinarith [sq_nonneg (r / δ)]
    have hrew : (100 * Real.pi ^ 3 + 100) * (r / δ) ^ 2 =
        ((100 * Real.pi ^ 3 + 100) / c₀_min ^ 2) * r ^ 2 * A ^ 2 := by
      dsimp only [δ]; field_simp [ne_of_gt hc₀_pos, ne_of_gt hApos]
    have hCcap_ge : (100 * Real.pi ^ 3 + 100) / c₀_min ^ 2 ≤ C_cap := le_max_right _ _
    have hrA_nn : 0 ≤ r ^ 2 * A ^ 2 := by positivity
    nlinarith

end

end ZeroLossLocalSmoothing.Proofs
