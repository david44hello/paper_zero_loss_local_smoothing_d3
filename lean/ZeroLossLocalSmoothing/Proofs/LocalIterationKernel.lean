-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ZeroLossLocalSmoothing.Proofs.LocalIterationPackets
import all ZeroLossLocalSmoothing.Proofs.LocalIterationPackets
public import ZeroLossLocalSmoothing.Proofs.Wave2Interfaces
public import ZeroLossLocalSmoothing.Proofs.Exponents
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
public import Mathlib.MeasureTheory.Group.LIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Fourier.FourierTransformDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Topology.Algebra.Monoid

@[expose] public section

open Finset MeasureTheory Set Classical Filter FourierTransform
open scoped ENNReal ContDiff RealInnerProductSpace FourierTransform SchwartzMap

namespace ZeroLossLocalSmoothing.Proofs

noncomputable section

namespace S3Part1

private abbrev E4 := WithLp 2 (Space 3 × ℝ)

private def chartL3 (D : ℝ) (θ : Space 3) (P : Param 3) : Param 3 :=
  ((1 / D) • orthProj θ P.1 + ((1 / D ^ 2) * inner ℝ P.1 θ) • θ, piProj θ P)

private def fourier4_3 (f : Param 3 → ℂ) (ξ : Space 3) (τ : ℝ) : ℂ :=
  ∫ P : Param 3, f P * ePhase (-(inner ℝ P.1 ξ + P.2 * τ))

private def schwartzConj3 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : SchwartzMap E ℂ) : SchwartzMap E ℂ :=
  SchwartzMap.postcompCLM Complex.conjCLE.toContinuousLinearMap f

private def schwartzMul3 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f g : SchwartzMap E ℂ) : SchwartzMap E ℂ :=
  SchwartzMap.smulLeftCLM ℂ (fun x => f x) g

/-! ### Part A: Orthonormal tangent frame on `𝕊²` and cap parametrization `ω_θ(v)` -/

private def cross3 (a b : Space 3) : Space 3 :=
  WithLp.toLp 2 (fun i : Fin 3 =>
    match i with
    | 0 => a 1 * b 2 - a 2 * b 1
    | 1 => a 2 * b 0 - a 0 * b 2
    | 2 => a 0 * b 1 - a 1 * b 0)

private lemma inner_space3 (a b : Space 3) :
    inner ℝ a b = a 0 * b 0 + a 1 * b 1 + a 2 * b 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

private lemma norm_sq_space3 (a : Space 3) :
    ‖a‖ ^ 2 = a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_space3]; ring

private lemma cross3_inner_left (a b : Space 3) : inner ℝ (cross3 a b) a = 0 := by
  rw [inner_space3]; simp only [cross3]; ring

private lemma cross3_inner_right (a b : Space 3) : inner ℝ (cross3 a b) b = 0 := by
  rw [inner_space3]; simp only [cross3]; ring

private lemma cross3_norm_sq (a b : Space 3) :
    ‖cross3 a b‖ ^ 2 = ‖a‖ ^ 2 * ‖b‖ ^ 2 - (inner ℝ a b) ^ 2 := by
  rw [norm_sq_space3, norm_sq_space3, norm_sq_space3, inner_space3]
  simp only [cross3]; ring

private def stdBasis3 (i : Fin 3) : Space 3 :=
  WithLp.toLp 2 (fun j : Fin 3 => if j = i then (1 : ℝ) else 0)

private lemma stdBasis3_norm (i : Fin 3) : ‖stdBasis3 i‖ = 1 := by
  have hsq : ‖stdBasis3 i‖ ^ 2 = 1 := by
    rw [norm_sq_space3]; fin_cases i <;> simp [stdBasis3]
  nlinarith [norm_nonneg (stdBasis3 i)]

private lemma inner_stdBasis3 (a : Space 3) (i : Fin 3) :
    inner ℝ a (stdBasis3 i) = a i := by
  rw [inner_space3]; fin_cases i <;> simp [stdBasis3]

/-- Given a unit vector `θ ∈ 𝕊²`, construct an orthonormal pair `(e₁, e₂)` spanning `θ^\perp`. -/
private lemma exists_tangentFrame3 {θ : Space 3} (hθ : ‖θ‖ = 1) :
    ∃ e₁ e₂ : Space 3,
      ‖e₁‖ = 1 ∧ ‖e₂‖ = 1 ∧
      inner ℝ θ e₁ = 0 ∧ inner ℝ θ e₂ = 0 ∧ inner ℝ e₁ e₂ = 0 ∧
      (∀ y : Space 3, y = inner ℝ y θ • θ + inner ℝ y e₁ • e₁ + inner ℝ y e₂ • e₂) := by
  -- Pick `i : Fin 3` with `(θ i)^2 ≤ 1 / 3`
  have hsum : θ 0 ^ 2 + θ 1 ^ 2 + θ 2 ^ 2 = 1 := by
    rw [← norm_sq_space3, hθ, one_pow]
  have hex : ∃ i : Fin 3, θ i ^ 2 ≤ 1 / 2 := by
    by_contra h
    push Not at h
    have h0 := h 0; have h1 := h 1; have h2 := h 2
    linarith
  rcases hex with ⟨i, hi⟩
  let u : Space 3 := stdBasis3 i - (θ i) • θ
  have hu_orth : inner ℝ θ u = 0 := by
    dsimp only [u]
    rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hθ, one_pow, mul_one,
      inner_stdBasis3]
    ring
  have hu_norm_sq : ‖u‖ ^ 2 = 1 - θ i ^ 2 := by
    dsimp only [u]
    rw [norm_sub_sq_real, stdBasis3_norm, one_pow, norm_smul, Real.norm_eq_abs, hθ, mul_one,
      sq_abs, inner_smul_right, real_inner_comm, inner_stdBasis3]
    ring
  have hu_pos : 0 < ‖u‖ := by
    have : (1 / 2 : ℝ) ≤ ‖u‖ ^ 2 := by linarith
    have hne : ‖u‖ ≠ 0 := fun h0 => by rw [h0] at this; norm_num at this
    exact lt_of_le_of_ne (norm_nonneg u) hne.symm
  let e₁ : Space 3 := ‖u‖⁻¹ • u
  let e₂ : Space 3 := cross3 θ e₁
  have he1_norm : ‖e₁‖ = 1 := by
    dsimp only [e₁]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hu_pos), inv_mul_cancel₀ hu_pos.ne']
  have he1_orth : inner ℝ θ e₁ = 0 := by
    dsimp only [e₁]; rw [inner_smul_right, hu_orth, mul_zero]
  have he2_orth1 : inner ℝ θ e₂ = 0 := by
    dsimp only [e₂]; rw [real_inner_comm]; exact cross3_inner_left θ e₁
  have he2_orth2 : inner ℝ e₁ e₂ = 0 := by
    dsimp only [e₂]; rw [real_inner_comm]; exact cross3_inner_right θ e₁
  have he2_norm : ‖e₂‖ = 1 := by
    have hsq : ‖e₂‖ ^ 2 = 1 := by
      dsimp only [e₂]; rw [cross3_norm_sq, hθ, he1_norm, he1_orth]; norm_num
    nlinarith [norm_nonneg e₂]
  refine ⟨e₁, e₂, he1_norm, he2_norm, he1_orth, he2_orth1, he2_orth2, ?_⟩
  intro y
  -- Show `w := y - (⟨y,θ⟩ θ + ⟨y,e₁⟩ e₁ + ⟨y,e₂⟩ e₂)` is orthogonal to `θ, e₁, e₂` hence `0`!
  let w : Space 3 := y - (inner ℝ y θ • θ + inner ℝ y e₁ • e₁ + inner ℝ y e₂ • e₂)
  have he1θ : inner ℝ e₁ θ = 0 := by rw [real_inner_comm]; exact he1_orth
  have he2θ : inner ℝ e₂ θ = 0 := by rw [real_inner_comm]; exact he2_orth1
  have he21 : inner ℝ e₂ e₁ = 0 := by rw [real_inner_comm]; exact he2_orth2
  have hwθ : inner ℝ w θ = 0 := by
    dsimp only [w]
    simp only [inner_sub_left, inner_add_left, inner_smul_left, RCLike.conj_to_real,
      real_inner_self_eq_norm_sq, hθ, one_pow, mul_one, he1θ, he2θ, mul_zero, add_zero, sub_self]
  have hwe1 : inner ℝ w e₁ = 0 := by
    dsimp only [w]
    simp only [inner_sub_left, inner_add_left, inner_smul_left, RCLike.conj_to_real,
      real_inner_self_eq_norm_sq, he1_norm, one_pow, mul_one, he1_orth, he21, mul_zero,
      add_zero, zero_add, sub_self]
  have hwe2 : inner ℝ w e₂ = 0 := by
    dsimp only [w]
    simp only [inner_sub_left, inner_add_left, inner_smul_left, RCLike.conj_to_real,
      real_inner_self_eq_norm_sq, he2_norm, one_pow, mul_one, he2_orth1, he2_orth2, mul_zero,
      add_zero, zero_add, sub_self]
  have hparseval : ‖w‖ ^ 2 = (inner ℝ w θ) ^ 2 + (inner ℝ w e₁) ^ 2 + (inner ℝ w e₂) ^ 2 := by
    have hθ2 : θ 0 ^ 2 + θ 1 ^ 2 + θ 2 ^ 2 = 1 := by rw [← norm_sq_space3, hθ, one_pow]
    have he12 : e₁ 0 ^ 2 + e₁ 1 ^ 2 + e₁ 2 ^ 2 = 1 := by rw [← norm_sq_space3, he1_norm, one_pow]
    have hθe1 : θ 0 * e₁ 0 + θ 1 * e₁ 1 + θ 2 * e₁ 2 = 0 := by rw [← inner_space3, he1_orth]
    rw [norm_sq_space3, inner_space3, inner_space3, inner_space3]
    dsimp only [e₂, cross3]
    have hbig : (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2) *
          ((θ 0 ^ 2 + θ 1 ^ 2 + θ 2 ^ 2) * (e₁ 0 ^ 2 + e₁ 1 ^ 2 + e₁ 2 ^ 2) -
            (θ 0 * e₁ 0 + θ 1 * e₁ 1 + θ 2 * e₁ 2) ^ 2) =
        (w 0 * θ 0 + w 1 * θ 1 + w 2 * θ 2) ^ 2 * (e₁ 0 ^ 2 + e₁ 1 ^ 2 + e₁ 2 ^ 2) +
        (w 0 * e₁ 0 + w 1 * e₁ 1 + w 2 * e₁ 2) ^ 2 * (θ 0 ^ 2 + θ 1 ^ 2 + θ 2 ^ 2) -
        2 * (w 0 * θ 0 + w 1 * θ 1 + w 2 * θ 2) * (w 0 * e₁ 0 + w 1 * e₁ 1 + w 2 * e₁ 2) *
          (θ 0 * e₁ 0 + θ 1 * e₁ 1 + θ 2 * e₁ 2) +
        (w 0 * (θ 1 * e₁ 2 - θ 2 * e₁ 1) + w 1 * (θ 2 * e₁ 0 - θ 0 * e₁ 2) +
          w 2 * (θ 0 * e₁ 1 - θ 1 * e₁ 0)) ^ 2 := by ring
    rw [hθ2, he12, hθe1] at hbig
    linarith [hbig]
  rw [hwθ, hwe1, hwe2] at hparseval
  have hw0 : w = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg w])
  exact sub_eq_zero.mp hw0

/-- Curvature function `κ_D(v) = (v₁² + v₂²) / (1 + √(1 - (v₁² + v₂²)/D²))`. -/
private def kappaD (D : ℝ) (v : ℝ × ℝ) : ℝ :=
  (v.1 ^ 2 + v.2 ^ 2) / (1 + Real.sqrt (1 - (v.1 ^ 2 + v.2 ^ 2) / D ^ 2))

/-- Cap parametrization `ω_θ(v) = √(1 - |v|²/D²) θ + (v₁/D) e₁ + (v₂/D) e₂`. -/
private def capOmega (D : ℝ) (θ e₁ e₂ : Space 3) (v : ℝ × ℝ) : Space 3 :=
  Real.sqrt (1 - (v.1 ^ 2 + v.2 ^ 2) / D ^ 2) • θ + (v.1 / D) • e₁ + (v.2 / D) • e₂

private lemma capOmega_mem_sphere {D : ℝ} (hD : 10 ≤ D)
    {θ e₁ e₂ : Space 3} (hθ : ‖θ‖ = 1) (he1 : ‖e₁‖ = 1) (he2 : ‖e₂‖ = 1)
    (hθ1 : inner ℝ θ e₁ = 0) (hθ2 : inner ℝ θ e₂ = 0) (h12 : inner ℝ e₁ e₂ = 0)
    {v : ℝ × ℝ} (hv : v.1 ^ 2 + v.2 ^ 2 ≤ 9) :
    capOmega D θ e₁ e₂ v ∈ Metric.sphere (0 : Space 3) 1 := by
  rw [Metric.mem_sphere, dist_zero_right]
  have hs_nn : 0 ≤ 1 - (v.1 ^ 2 + v.2 ^ 2) / D ^ 2 := by
    have hD2 : (100 : ℝ) ≤ D ^ 2 := by nlinarith
    have : (v.1 ^ 2 + v.2 ^ 2) / D ^ 2 ≤ 9 / 100 := by
      calc (v.1 ^ 2 + v.2 ^ 2) / D ^ 2 ≤ 9 / D ^ 2 :=
            div_le_div_of_nonneg_right hv (by positivity)
        _ ≤ 9 / 100 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hD2
    linarith
  have h1θ : inner ℝ e₁ θ = 0 := by rw [real_inner_comm]; exact hθ1
  have h2θ : inner ℝ e₂ θ = 0 := by rw [real_inner_comm]; exact hθ2
  have h21 : inner ℝ e₂ e₁ = 0 := by rw [real_inner_comm]; exact h12
  have hsq : ‖capOmega D θ e₁ e₂ v‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq]
    dsimp only [capOmega]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, real_inner_self_eq_norm_sq, hθ, he1, he2, one_pow,
      hθ1, hθ2, h12, h1θ, h2θ, h21, mul_zero, zero_mul, add_zero, zero_add, mul_one]
    have hDne : D ≠ 0 := by linarith
    have hsq1 : Real.sqrt (1 - (v.1 ^ 2 + v.2 ^ 2) / D ^ 2) *
        Real.sqrt (1 - (v.1 ^ 2 + v.2 ^ 2) / D ^ 2) = 1 - (v.1 ^ 2 + v.2 ^ 2) / D ^ 2 :=
      Real.mul_self_sqrt hs_nn
    rw [hsq1]; field_simp [hDne]; ring
  nlinarith [norm_nonneg (capOmega D θ e₁ e₂ v)]

/-- Exact phase expansion in chart coordinates:
`π_{ω_θ(v)}(P) = (chartL D θ P).2 + v₁ ⟨(chartL D θ P).1, e₁⟩ + v₂ ⟨(chartL D θ P).1, e₂⟩
  - ⟨(chartL D θ P).1, θ⟩ * κ_D(v)`. -/
private lemma piProj_capOmega_eq_chartL {D : ℝ} (hD : 10 ≤ D)
    {θ e₁ e₂ : Space 3} (hθ : ‖θ‖ = 1) (he1 : ‖e₁‖ = 1) (he2 : ‖e₂‖ = 1)
    (hθ1 : inner ℝ θ e₁ = 0) (hθ2 : inner ℝ θ e₂ = 0) (h12 : inner ℝ e₁ e₂ = 0)
    (hframe : ∀ y : Space 3, y = inner ℝ y θ • θ + inner ℝ y e₁ • e₁ + inner ℝ y e₂ • e₂)
    {v : ℝ × ℝ} (hv : v.1 ^ 2 + v.2 ^ 2 ≤ 9) (P : Param 3) :
    piProj (capOmega D θ e₁ e₂ v) P =
      (chartL3 D θ P).2 +
      v.1 * inner ℝ (chartL3 D θ P).1 e₁ +
      v.2 * inner ℝ (chartL3 D θ P).1 e₂ -
      inner ℝ (chartL3 D θ P).1 θ * kappaD D v := by
  have hDne : D ≠ 0 := by linarith
  have hs_nn : 0 ≤ 1 - (v.1 ^ 2 + v.2 ^ 2) / D ^ 2 := by
    have hD2 : (100 : ℝ) ≤ D ^ 2 := by nlinarith
    have : (v.1 ^ 2 + v.2 ^ 2) / D ^ 2 ≤ 9 / 100 :=
      (div_le_div_of_nonneg_right hv (by positivity)).trans
        (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hD2)
    linarith
  have hdenom : 0 < 1 + Real.sqrt (1 - (v.1 ^ 2 + v.2 ^ 2) / D ^ 2) := by
    linarith [Real.sqrt_nonneg (1 - (v.1 ^ 2 + v.2 ^ 2) / D ^ 2)]
  have hsqrt_diff : 1 - Real.sqrt (1 - (v.1 ^ 2 + v.2 ^ 2) / D ^ 2) =
      (1 / D ^ 2) * kappaD D v := by
    dsimp only [kappaD]
    have hsq : (Real.sqrt (1 - (v.1 ^ 2 + v.2 ^ 2) / D ^ 2)) ^ 2 =
        1 - (v.1 ^ 2 + v.2 ^ 2) / D ^ 2 := Real.sq_sqrt hs_nn
    have hprod : (1 - Real.sqrt (1 - (v.1 ^ 2 + v.2 ^ 2) / D ^ 2)) *
        (1 + Real.sqrt (1 - (v.1 ^ 2 + v.2 ^ 2) / D ^ 2)) = (v.1 ^ 2 + v.2 ^ 2) / D ^ 2 := by
      nlinarith [hsq]
    have : (1 - Real.sqrt (1 - (v.1 ^ 2 + v.2 ^ 2) / D ^ 2)) *
        (1 + Real.sqrt (1 - (v.1 ^ 2 + v.2 ^ 2) / D ^ 2)) =
        (1 / D ^ 2) * (v.1 ^ 2 + v.2 ^ 2) := by rw [hprod]; ring
    rw [← mul_div_assoc, eq_div_iff hdenom.ne']
    exact this
  have hL1 : inner ℝ (chartL3 D θ P).1 e₁ = (1 / D) * inner ℝ P.1 e₁ := by
    dsimp only [chartL3, orthProj]
    rw [inner_add_left, inner_smul_left, inner_smul_left, inner_sub_left, inner_smul_left,
      hθ1, mul_zero, sub_zero, mul_zero, add_zero]
    simp
  have hL2 : inner ℝ (chartL3 D θ P).1 e₂ = (1 / D) * inner ℝ P.1 e₂ := by
    dsimp only [chartL3, orthProj]
    rw [inner_add_left, inner_smul_left, inner_smul_left, inner_sub_left, inner_smul_left,
      hθ2, mul_zero, sub_zero, mul_zero, add_zero]
    simp
  have hLθ : inner ℝ (chartL3 D θ P).1 θ = (1 / D ^ 2) * inner ℝ P.1 θ := by
    dsimp only [chartL3, orthProj]
    simp only [inner_add_left, inner_smul_left, inner_sub_left, RCLike.conj_to_real,
      real_inner_self_eq_norm_sq, hθ, one_pow, mul_one, sub_self, mul_zero, zero_add]
  rw [hL1, hL2, hLθ]
  dsimp only [piProj, chartL3, capOmega]
  rw [inner_add_right, inner_add_right, inner_smul_right, inner_smul_right, inner_smul_right]
  have hmul : Real.sqrt (1 - (v.1 ^ 2 + v.2 ^ 2) / D ^ 2) * inner ℝ P.1 θ =
      inner ℝ P.1 θ - (1 / D ^ 2) * inner ℝ P.1 θ * kappaD D v := by
    have hs : Real.sqrt (1 - (v.1 ^ 2 + v.2 ^ 2) / D ^ 2) = 1 - (1 / D ^ 2) * kappaD D v := by
      linarith [hsqrt_diff]
    rw [hs]; ring
  have h1 : v.1 / D * inner ℝ P.1 e₁ = v.1 * (1 / D * inner ℝ P.1 e₁) := by ring
  have h2 : v.2 / D * inner ℝ P.1 e₂ = v.2 * (1 / D * inner ℝ P.1 e₂) := by ring
  have h3 : inner ℝ P.1 θ * Real.sqrt (1 - (v.1 ^ 2 + v.2 ^ 2) / D ^ 2) =
      inner ℝ P.1 θ - (1 / D ^ 2) * inner ℝ P.1 θ * kappaD D v := by linarith [hmul]
  have h4 : inner ℝ P.1 e₁ * (v.1 / D) = v.1 * (1 / D * inner ℝ P.1 e₁) := by ring
  have h5 : inner ℝ P.1 e₂ * (v.2 / D) = v.2 * (1 / D * inner ℝ P.1 e₂) := by ring
  linarith [h3, h4, h5]

/-! ### Part B: Spherical-cap change of variables (`volume.toSphere` ↔ `D^{-2} dv`) -/

private def frameIso3 (θ e₁ e₂ : Space 3)
    (hθ : ‖θ‖ = 1) (he1 : ‖e₁‖ = 1) (he2 : ‖e₂‖ = 1)
    (hθ1 : inner ℝ θ e₁ = 0) (hθ2 : inner ℝ θ e₂ = 0) (h12 : inner ℝ e₁ e₂ = 0)
    (hframe : ∀ y : Space 3, y = inner ℝ y θ • θ + inner ℝ y e₁ • e₁ + inner ℝ y e₂ • e₂) :
    Space 3 ≃ₗᵢ[ℝ] Space 3 :=
  have h1θ : inner ℝ e₁ θ = 0 := by rw [real_inner_comm]; exact hθ1
  have h2θ : inner ℝ e₂ θ = 0 := by rw [real_inner_comm]; exact hθ2
  have h21 : inner ℝ e₂ e₁ = 0 := by rw [real_inner_comm]; exact h12
  LinearIsometryEquiv.ofBounds
    { toFun := fun x => x 0 • θ + x 1 • e₁ + x 2 • e₂
      invFun := fun y => WithLp.toLp 2 (fun i : Fin 3 =>
        match i with | 0 => inner ℝ y θ | 1 => inner ℝ y e₁ | 2 => inner ℝ y e₂)
      map_add' := fun x y => by simp only [PiLp.add_apply, add_smul]; abel
      map_smul' := fun c x => by simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add, smul_smul]
      left_inv := fun x => by
        ext i; fin_cases i <;>
        · simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real,
            real_inner_self_eq_norm_sq, hθ, he1, he2, one_pow,
            hθ1, hθ2, h12, h1θ, h2θ, h21, mul_zero, add_zero, zero_add, mul_one]
          rfl
      right_inv := fun y => (hframe y).symm }
    (fun x => by
      have hsq : ‖x 0 • θ + x 1 • e₁ + x 2 • e₂‖ ^ 2 = ‖x‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, norm_sq_space3]
        simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
          RCLike.conj_to_real, real_inner_self_eq_norm_sq, hθ, he1, he2, one_pow,
          hθ1, hθ2, h12, h1θ, h2θ, h21, mul_zero, add_zero, zero_add, mul_one]
        ring
      have h1 : ‖x 0 • θ + x 1 • e₁ + x 2 • e₂‖ = ‖x‖ := by
        nlinarith [norm_nonneg (x 0 • θ + x 1 • e₁ + x 2 • e₂), norm_nonneg x]
      exact h1.le)
    (fun y => by
      let x : Space 3 := WithLp.toLp 2 (fun i : Fin 3 =>
        match i with | 0 => inner ℝ y θ | 1 => inner ℝ y e₁ | 2 => inner ℝ y e₂)
      have hy : y = x 0 • θ + x 1 • e₁ + x 2 • e₂ := hframe y
      have hsq : ‖x‖ ^ 2 = ‖y‖ ^ 2 := by
        conv_rhs => rw [hy, ← real_inner_self_eq_norm_sq]
        rw [norm_sq_space3]
        simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
          RCLike.conj_to_real, real_inner_self_eq_norm_sq, hθ, he1, he2, one_pow,
          hθ1, hθ2, h12, h1θ, h2θ, h21, mul_zero, add_zero, zero_add, mul_one]
        ring
      have h1 : ‖x‖ = ‖y‖ := by nlinarith [norm_nonneg x, norm_nonneg y]
      exact h1.le)

private def capPhi0 (D : ℝ) (x : Space 3) : Space 3 :=
  WithLp.toLp 2 (fun i : Fin 3 =>
    match i with
    | 0 => x 0 * Real.sqrt (1 - (x 1 ^ 2 + x 2 ^ 2) / D ^ 2)
    | 1 => x 0 * x 1 / D
    | 2 => x 0 * x 2 / D)

private lemma capPhi0_image_eq {D : ℝ} (hD : 10 ≤ D) :
    capPhi0 D '' {x : Space 3 | 0 < x 0 ∧ x 0 < 1 ∧ x 1 ^ 2 + x 2 ^ 2 < 9} =
      {y : Space 3 | 0 < y 0 ∧ ‖y‖ < 1 ∧ D ^ 2 * (y 1 ^ 2 + y 2 ^ 2) < 9 * ‖y‖ ^ 2} := by
  have hDpos : 0 < D := by linarith
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hs_pos : 0 < 1 - (x 1 ^ 2 + x 2 ^ 2) / D ^ 2 := by
      have hD2 : (100 : ℝ) ≤ D ^ 2 := by nlinarith
      have : (x 1 ^ 2 + x 2 ^ 2) / D ^ 2 ≤ 9 / 100 :=
        (div_le_div_of_nonneg_right hx.2.2.le (by positivity)).trans
          (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hD2)
      linarith
    have hnorm : ‖capPhi0 D x‖ = x 0 := by
      have hsq : ‖capPhi0 D x‖ ^ 2 = x 0 ^ 2 := by
        rw [norm_sq_space3]
        change (x 0 * Real.sqrt (1 - (x 1 ^ 2 + x 2 ^ 2) / D ^ 2)) ^ 2 +
          (x 0 * x 1 / D) ^ 2 + (x 0 * x 2 / D) ^ 2 = x 0 ^ 2
        rw [mul_pow, Real.sq_sqrt hs_pos.le]; field_simp [hDpos.ne']; ring
      nlinarith [norm_nonneg (capPhi0 D x), hx.1]
    refine ⟨mul_pos hx.1 (Real.sqrt_pos.mpr hs_pos), by rw [hnorm]; exact hx.2.1, ?_⟩
    rw [hnorm]
    change D ^ 2 * ((x 0 * x 1 / D) ^ 2 + (x 0 * x 2 / D) ^ 2) < 9 * x 0 ^ 2
    have heq : D ^ 2 * ((x 0 * x 1 / D) ^ 2 + (x 0 * x 2 / D) ^ 2) = x 0 ^ 2 * (x 1 ^ 2 + x 2 ^ 2) := by
      field_simp [hDpos.ne']
    rw [heq]; nlinarith [pow_pos hx.1 2, hx.2.2]
  · intro hy
    have hy_norm_pos : 0 < ‖y‖ := by
      have hsq : y 0 ^ 2 ≤ ‖y‖ ^ 2 := by rw [norm_sq_space3]; nlinarith [sq_nonneg (y 1), sq_nonneg (y 2)]
      have hne : ‖y‖ ≠ 0 := fun h0 => by rw [h0] at hsq; nlinarith [hy.1]
      exact lt_of_le_of_ne (norm_nonneg y) hne.symm
    let x : Space 3 := WithLp.toLp 2 (fun i : Fin 3 =>
      match i with | 0 => ‖y‖ | 1 => D * y 1 / ‖y‖ | 2 => D * y 2 / ‖y‖)
    have hx0 : x 0 = ‖y‖ := rfl
    have hx1 : x 1 = D * y 1 / ‖y‖ := rfl
    have hx2 : x 2 = D * y 2 / ‖y‖ := rfl
    have hv_lt9 : x 1 ^ 2 + x 2 ^ 2 < 9 := by
      rw [hx1, hx2]
      have heq : (D * y 1 / ‖y‖) ^ 2 + (D * y 2 / ‖y‖) ^ 2 = D ^ 2 * (y 1 ^ 2 + y 2 ^ 2) / ‖y‖ ^ 2 := by
        field_simp [hy_norm_pos.ne']
      rw [heq, div_lt_iff₀ (pow_pos hy_norm_pos 2)]
      exact hy.2.2
    have harg : 1 - ((D * y 1 / ‖y‖) ^ 2 + (D * y 2 / ‖y‖) ^ 2) / D ^ 2 = (y 0 / ‖y‖) ^ 2 := by
      have hns : ‖y‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 := norm_sq_space3 y
      have h1 : ((D * y 1 / ‖y‖) ^ 2 + (D * y 2 / ‖y‖) ^ 2) / D ^ 2 = (y 1 ^ 2 + y 2 ^ 2) / ‖y‖ ^ 2 := by
        field_simp [hDpos.ne', hy_norm_pos.ne']
      rw [h1]
      have hne : ‖y‖ ^ 2 ≠ 0 := pow_ne_zero 2 hy_norm_pos.ne'
      rw [div_pow, eq_div_iff hne]
      have : 1 * ‖y‖ ^ 2 - (y 1 ^ 2 + y 2 ^ 2) = y 0 ^ 2 := by linarith
      rw [sub_mul, one_mul, div_mul_cancel₀ _ hne]; linarith
    refine ⟨x, ⟨hy_norm_pos, hy.2.1, hv_lt9⟩, ?_⟩
    ext i
    fin_cases i
    · change x 0 * Real.sqrt (1 - (x 1 ^ 2 + x 2 ^ 2) / D ^ 2) = y 0
      rw [hx0, hx1, hx2, harg, Real.sqrt_sq (div_nonneg hy.1.le hy_norm_pos.le),
        mul_div_cancel₀ _ hy_norm_pos.ne']
    · change x 0 * x 1 / D = y 1
      rw [hx0, hx1, mul_div_cancel₀ _ hy_norm_pos.ne', mul_div_cancel_left₀ _ hDpos.ne']
    · change x 0 * x 2 / D = y 2
      rw [hx0, hx2, mul_div_cancel₀ _ hy_norm_pos.ne', mul_div_cancel_left₀ _ hDpos.ne']

private def space3SplitEquiv : Space 3 ≃ᵐ ℝ × (ℝ × ℝ) :=
  (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).trans
      (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ)
        (MeasurableEquiv.finTwoArrow)))

private lemma space3SplitEquiv_apply (x : Space 3) :
    space3SplitEquiv x = (x 0, (x 1, x 2)) := by
  apply Prod.ext
  · rfl
  · apply Prod.ext <;> rfl

private lemma space3SplitEquiv_measurePreserving :
    MeasurePreserving space3SplitEquiv (volume : Measure (Space 3)) (volume : Measure (ℝ × (ℝ × ℝ))) := by
  have h1 : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm
      (volume : Measure (Space 3)) (volume : Measure (Fin 3 → ℝ)) :=
    (PiLp.volume_preserving_toLp (Fin 3)).symm
  have h2 : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0)
      (volume : Measure (Fin 3 → ℝ)) (volume : Measure (ℝ × (Fin 2 → ℝ))) :=
    MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0
  have h3 : MeasurePreserving (MeasurableEquiv.finTwoArrow : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ)
      (volume : Measure (Fin 2 → ℝ)) (volume : Measure (ℝ × ℝ)) :=
    MeasureTheory.volume_preserving_finTwoArrow ℝ
  have hprod : MeasurePreserving (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) MeasurableEquiv.finTwoArrow)
      ((volume : Measure ℝ).prod (volume : Measure (Fin 2 → ℝ)))
      ((volume : Measure ℝ).prod (volume : Measure (ℝ × ℝ))) :=
    MeasurePreserving.prod (MeasurePreserving.id volume) h3
  rw [← Measure.volume_eq_prod, ← Measure.volume_eq_prod] at hprod
  exact hprod.comp (h2.comp h1)

set_option maxHeartbeats 800000 in
/-- Spherical-cap Jacobian identity on `𝕊²`: for any `D ≥ 10`, orthonormal frame `(θ, e₁, e₂)`,
and `f : Space 3 → ℝ≥0∞` supported on `{u | ‖u - θ‖ ≤ 5 / (2 * D)}`,
`∫⁻ u, f (u : Space 3) ∂volume.toSphere =
  ENNReal.ofReal (1 / D ^ 2) * ∫⁻ v in {v : ℝ × ℝ | v.1 ^ 2 + v.2 ^ 2 < 9},
    f (capOmega D θ e₁ e₂ v) * ENNReal.ofReal (1 / Real.sqrt (1 - (v.1 ^ 2 + v.2 ^ 2) / D ^ 2))`. -/
private lemma lintegral_sphere_cap_eq {D : ℝ} (hD : 10 ≤ D)
    {θ e₁ e₂ : Space 3} (hθ : ‖θ‖ = 1) (he1 : ‖e₁‖ = 1) (he2 : ‖e₂‖ = 1)
    (hθ1 : inner ℝ θ e₁ = 0) (hθ2 : inner ℝ θ e₂ = 0) (h12 : inner ℝ e₁ e₂ = 0)
    (hframe : ∀ y : Space 3, y = inner ℝ y θ • θ + inner ℝ y e₁ • e₁ + inner ℝ y e₂ • e₂)
    (f : Space 3 → ℝ≥0∞) (hf_meas : Measurable f)
    (hf_supp : ∀ u : Space 3, ‖u‖ = 1 → f u ≠ 0 → ‖u - θ‖ ≤ 5 / (2 * D)) :
    (∫⁻ u : Metric.sphere (0 : Space 3) 1, f (u : Space 3) ∂(volume : Measure (Space 3)).toSphere) =
      ENNReal.ofReal (1 / D ^ 2) *
        ∫⁻ v in {v : ℝ × ℝ | v.1 ^ 2 + v.2 ^ 2 < 9},
          f (capOmega D θ e₁ e₂ v) *
            ENNReal.ofReal (1 / Real.sqrt (1 - (v.1 ^ 2 + v.2 ^ 2) / D ^ 2)) := by
  have hDpos : 0 < D := by linarith
  -- Step 1: Lift `∫⁻ u, f u ∂volume.toSphere` to `3 * ∫⁻ x in ball 0 1 \ {0}, f (‖x‖⁻¹ • x)`
  let F : Space 3 → ℝ≥0∞ := fun x =>
    if x ∈ Metric.ball (0 : Space 3) 1 \ {0} then f (‖x‖⁻¹ • x) else 0
  have hvol_ioi : Measure.volumeIoiPow (3 - 1) (Set.Iio (⟨1, zero_lt_one⟩ : Set.Ioi (0 : ℝ))) =
      ENNReal.ofReal (1 / 3) := by
    rw [Measure.volumeIoiPow_apply_Iio]
    norm_num
  have hF_ball : (∫⁻ x : Space 3, F x) =
      ENNReal.ofReal (1 / 3) *
        ∫⁻ u : Metric.sphere (0 : Space 3) 1, f (u : Space 3) ∂(volume : Measure (Space 3)).toSphere := by
    have hcompl : ({(0 : Space 3)}ᶜ : Set (Space 3)) =ᵐ[volume] Set.univ := by
      rw [ae_eq_univ]; simp [measure_singleton]
    have h1 : (∫⁻ x : Space 3, F x) = ∫⁻ x in ({(0 : Space 3)}ᶜ : Set (Space 3)), F x := by
      rw [← setLIntegral_univ, setLIntegral_congr hcompl.symm]
    have h2 : (∫⁻ x in ({(0 : Space 3)}ᶜ : Set (Space 3)), F x) =
        ∫⁻ x : ({(0 : Space 3)}ᶜ : Set (Space 3)), F x.1
          ∂((volume : Measure (Space 3)).comap Subtype.val) :=
      (lintegral_subtype_comap (measurableSet_singleton (0 : Space 3)).compl F).symm
    let e := homeomorphUnitSphereProd (Space 3)
    have hmp : MeasurePreserving e
        ((volume : Measure (Space 3)).comap Subtype.val)
        ((volume : Measure (Space 3)).toSphere.prod (Measure.volumeIoiPow (3 - 1))) := by
      simpa [finrank_euclideanSpace_fin] using
        Measure.measurePreserving_homeomorphUnitSphereProd
          (E := Space 3) (μ := (volume : Measure (Space 3)))
    have h3 := hmp.lintegral_comp_emb e.measurableEmbedding (fun p => F (e.symm p).1)
    have h4 : (∫⁻ ξ : ({(0 : Space 3)}ᶜ : Set (Space 3)), F (e.symm (e ξ)).1
        ∂((volume : Measure (Space 3)).comap Subtype.val)) =
        ∫⁻ ξ : ({(0 : Space 3)}ᶜ : Set (Space 3)), F ξ.1
          ∂((volume : Measure (Space 3)).comap Subtype.val) := by
      refine lintegral_congr fun ξ => ?_; rw [e.symm_apply_apply]
    rw [h1, h2, ← h4, h3]
    have hG_eq : (fun p : Metric.sphere (0 : Space 3) 1 × Set.Ioi (0 : ℝ) => F (e.symm p).1) =
        fun p => (Set.Iio (⟨1, zero_lt_one⟩ : Set.Ioi (0 : ℝ))).indicator (fun _ => f (p.1 : Space 3)) p.2 := by
      funext p
      have hp2 : 0 < p.2.1 := p.2.2
      have hsymm : (e.symm p).1 = p.2.1 • (p.1 : Space 3) := by
        simp [e, homeomorphUnitSphereProd_symm_apply_coe]
      have hnorm : ‖p.2.1 • (p.1 : Space 3)‖ = p.2.1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hp2, mem_sphere_zero_iff_norm.mp p.1.2, mul_one]
      have hne : p.2.1 • (p.1 : Space 3) ≠ 0 := fun h => hp2.ne' (by rw [← hnorm, h, norm_zero])
      dsimp only [F]; rw [hsymm, Set.indicator_apply]
      by_cases hlt : p.2.1 < 1
      · have hm1 : p.2.1 • (p.1 : Space 3) ∈ Metric.ball (0 : Space 3) 1 \ {0} :=
          ⟨by rw [Metric.mem_ball, dist_zero_right, hnorm]; exact hlt, hne⟩
        have hm2 : p.2 ∈ Set.Iio (⟨1, zero_lt_one⟩ : Set.Ioi (0 : ℝ)) := hlt
        rw [if_pos hm1, if_pos hm2, hnorm, smul_smul, inv_mul_cancel₀ hp2.ne', one_smul]
      · have hm1 : p.2.1 • (p.1 : Space 3) ∉ Metric.ball (0 : Space 3) 1 \ {0} :=
          fun h => hlt (by simpa [Metric.mem_ball, dist_zero_right, hnorm] using h.1)
        have hm2 : p.2 ∉ Set.Iio (⟨1, zero_lt_one⟩ : Set.Ioi (0 : ℝ)) := hlt
        rw [if_neg hm1, if_neg hm2]
    rw [hG_eq, lintegral_prod]
    · simp_rw [lintegral_indicator measurableSet_Iio, lintegral_const,
        Measure.restrict_apply_univ, hvol_ioi]
      rw [lintegral_mul_const _ (f := fun u : Metric.sphere (0 : Space 3) 1 => f (u : Space 3))
        (hf_meas.comp continuous_subtypeVal.measurable), mul_comm]
    · exact ((hf_meas.comp (continuous_subtypeVal.comp continuous_fst).measurable).indicator
        (measurableSet_Iio.preimage measurable_snd)).aemeasurable
  -- Step 2: Change coordinates on `Space 3` via `Φ(r, v₁, v₂) = Q(r √(1-(v₁²+v₂²)/D²), r v₁/D, r v₂/D)`
  let Q := frameIso3 θ e₁ e₂ hθ he1 he2 hθ1 hθ2 h12 hframe
  let U : Set (Space 3) := {x : Space 3 | 0 < x 0 ∧ x 0 < 1 ∧ x 1 ^ 2 + x 2 ^ 2 < 9}
  have hU_meas : MeasurableSet U := by
    have h0 : Measurable (fun x : Space 3 => x 0) := (EuclideanSpace.proj (0 : Fin 3)).continuous.measurable
    have h1 : Measurable (fun x : Space 3 => x 1) := (EuclideanSpace.proj (1 : Fin 3)).continuous.measurable
    have h2 : Measurable (fun x : Space 3 => x 2) := (EuclideanSpace.proj (2 : Fin 3)).continuous.measurable
    exact (measurableSet_lt measurable_const h0).inter
      ((measurableSet_lt h0 measurable_const).inter
        (measurableSet_lt ((h1.pow_const 2).add (h2.pow_const 2)) measurable_const))
  let Φ₀ : Space 3 → Space 3 := capPhi0 D
  let Φ : Space 3 → Space 3 := fun x => Q (Φ₀ x)
  have hΦ_eq : ∀ x : Space 3, Φ x = x 0 • capOmega D θ e₁ e₂ (x 1, x 2) := by
    intro x
    change (x 0 * Real.sqrt (1 - (x 1 ^ 2 + x 2 ^ 2) / D ^ 2)) • θ +
        (x 0 * x 1 / D) • e₁ + (x 0 * x 2 / D) • e₂ =
      x 0 • (Real.sqrt (1 - (x 1 ^ 2 + x 2 ^ 2) / D ^ 2) • θ + (x 1 / D) • e₁ + (x 2 / D) • e₂)
    simp only [smul_add, smul_smul, mul_div_assoc]
  -- Support of `F` is contained in `Φ '' U`!
  have hsupp_sub : ∀ y : Space 3, F y ≠ 0 → y ∈ Φ '' U := by
    intro y hy
    have hyB : y ∈ Metric.ball (0 : Space 3) 1 \ {0} := by
      by_contra h
      dsimp only [F] at hy
      rw [if_neg h] at hy
      exact hy rfl
    dsimp only [F] at hy
    rw [if_pos hyB] at hy
    have hr_pos : 0 < ‖y‖ := norm_pos_iff.mpr hyB.2
    have hr_lt1 : ‖y‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hyB.1
    let u : Space 3 := ‖y‖⁻¹ • y
    have hu_norm : ‖u‖ = 1 := by
      dsimp only [u]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr_pos),
        inv_mul_cancel₀ hr_pos.ne']
    have hu_close : ‖u - θ‖ ≤ 5 / (2 * D) := hf_supp u hu_norm hy
    let v₁ : ℝ := D * inner ℝ u e₁
    let v₂ : ℝ := D * inner ℝ u e₂
    have hu_sq : (inner ℝ u θ) ^ 2 + (inner ℝ u e₁) ^ 2 + (inner ℝ u e₂) ^ 2 = 1 := by
      have hQinv := Q.symm.norm_map u
      have hsq : ‖Q.symm u‖ ^ 2 = ‖u‖ ^ 2 := by rw [hQinv]
      rw [hu_norm, one_pow, norm_sq_space3] at hsq
      exact hsq
    have hu_dist_sq : ‖u - θ‖ ^ 2 = 2 - 2 * inner ℝ u θ := by
      rw [norm_sub_sq_real, hu_norm, hθ]; ring
    have hv_sq : v₁ ^ 2 + v₂ ^ 2 < 9 := by
      have h1 : (inner ℝ u e₁) ^ 2 + (inner ℝ u e₂) ^ 2 = 1 - (inner ℝ u θ) ^ 2 := by linarith
      have h2 : 1 - inner ℝ u θ ≤ (5 / (2 * D)) ^ 2 / 2 := by
        have hsq : ‖u - θ‖ ^ 2 ≤ (5 / (2 * D)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hu_close 2
        linarith
      have h3 : 1 + inner ℝ u θ ≤ 2 := by
        have := abs_real_inner_le_norm u θ; rw [hu_norm, hθ, mul_one] at this
        linarith [(abs_le.mp this).2]
      have h4 : 1 - (inner ℝ u θ) ^ 2 = (1 - inner ℝ u θ) * (1 + inner ℝ u θ) := by ring
      have h5 : (1 - inner ℝ u θ) * (1 + inner ℝ u θ) ≤ (5 / (2 * D)) ^ 2 := by
        have h1nn : 0 ≤ 1 - inner ℝ u θ := by
          have := abs_real_inner_le_norm u θ; rw [hu_norm, hθ, mul_one] at this
          linarith [(abs_le.mp this).2]
        nlinarith
      have h6 : v₁ ^ 2 + v₂ ^ 2 = D ^ 2 * ((inner ℝ u e₁) ^ 2 + (inner ℝ u e₂) ^ 2) := by
        dsimp only [v₁, v₂]; ring
      rw [h6, h1, h4]
      have hDne : D ≠ 0 := hDpos.ne'
      have h7 : D ^ 2 * (5 / (2 * D)) ^ 2 = 25 / 4 := by field_simp [hDne]; ring
      nlinarith [mul_le_mul_of_nonneg_left h5 (sq_nonneg D)]
    have hu_θ_pos : 0 < inner ℝ u θ := by
      have hsq : ‖u - θ‖ ^ 2 ≤ (5 / (2 * D)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hu_close 2
      have h25 : (5 / (2 * D)) ^ 2 ≤ 25 / 400 := by
        have hD2 : (20 : ℝ) ≤ 2 * D := by linarith
        have : 5 / (2 * D) ≤ 5 / 20 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hD2
        nlinarith [div_nonneg (show (0 : ℝ) ≤ 5 by norm_num) (show (0 : ℝ) ≤ 2 * D by linarith)]
      linarith
    let x : Space 3 := WithLp.toLp 2 (fun i : Fin 3 => match i with | 0 => ‖y‖ | 1 => v₁ | 2 => v₂)
    refine ⟨x, ⟨hr_pos, hr_lt1, hv_sq⟩, ?_⟩
    rw [hΦ_eq]
    have hu_eq : capOmega D θ e₁ e₂ (x 1, x 2) = u := by
      have hx1 : x 1 = v₁ := rfl
      have hx2 : x 2 = v₂ := rfl
      rw [hx1, hx2]
      dsimp only [capOmega, v₁, v₂]
      have hDne : D ≠ 0 := hDpos.ne'
      have h1 : D * inner ℝ u e₁ / D = inner ℝ u e₁ := mul_div_cancel_left₀ _ hDne
      have h2 : D * inner ℝ u e₂ / D = inner ℝ u e₂ := mul_div_cancel_left₀ _ hDne
      have h3 : Real.sqrt (1 - ((D * inner ℝ u e₁) ^ 2 + (D * inner ℝ u e₂) ^ 2) / D ^ 2) = inner ℝ u θ := by
        have harg : 1 - ((D * inner ℝ u e₁) ^ 2 + (D * inner ℝ u e₂) ^ 2) / D ^ 2 = (inner ℝ u θ) ^ 2 := by
          field_simp [hDne]; linarith [hu_sq]
        rw [harg, Real.sqrt_sq hu_θ_pos.le]
      rw [h1, h2, h3]
      exact (hframe u).symm
    rw [hu_eq]
    change ‖y‖ • (‖y‖⁻¹ • y) = y
    rw [smul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul]
  -- Step 3: Injectivity and Jacobian determinant of `Φ₀` on `U`
  have hΦ₀_inj : Set.InjOn Φ₀ U := by
    intro x hx y hy heq
    have h0 : x 0 * Real.sqrt (1 - (x 1 ^ 2 + x 2 ^ 2) / D ^ 2) =
        y 0 * Real.sqrt (1 - (y 1 ^ 2 + y 2 ^ 2) / D ^ 2) := congrFun (congrArg WithLp.ofLp heq) 0
    have h1 : x 0 * x 1 / D = y 0 * y 1 / D := congrFun (congrArg WithLp.ofLp heq) 1
    have h2 : x 0 * x 2 / D = y 0 * y 2 / D := congrFun (congrArg WithLp.ofLp heq) 2
    have hnorm_x : ‖Φ₀ x‖ ^ 2 = x 0 ^ 2 := by
      have hs : 0 ≤ 1 - (x 1 ^ 2 + x 2 ^ 2) / D ^ 2 := by
        have hD2 : (100 : ℝ) ≤ D ^ 2 := by nlinarith
        have : (x 1 ^ 2 + x 2 ^ 2) / D ^ 2 ≤ 9 / 100 :=
          (div_le_div_of_nonneg_right hx.2.2.le (by positivity)).trans
            (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hD2)
        linarith
      rw [norm_sq_space3]
      change (x 0 * Real.sqrt (1 - (x 1 ^ 2 + x 2 ^ 2) / D ^ 2)) ^ 2 +
        (x 0 * x 1 / D) ^ 2 + (x 0 * x 2 / D) ^ 2 = x 0 ^ 2
      rw [mul_pow, Real.sq_sqrt hs]; field_simp [hDpos.ne']; ring
    have hnorm_y : ‖Φ₀ y‖ ^ 2 = y 0 ^ 2 := by
      have hs : 0 ≤ 1 - (y 1 ^ 2 + y 2 ^ 2) / D ^ 2 := by
        have hD2 : (100 : ℝ) ≤ D ^ 2 := by nlinarith
        have : (y 1 ^ 2 + y 2 ^ 2) / D ^ 2 ≤ 9 / 100 :=
          (div_le_div_of_nonneg_right hy.2.2.le (by positivity)).trans
            (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hD2)
        linarith
      rw [norm_sq_space3]
      change (y 0 * Real.sqrt (1 - (y 1 ^ 2 + y 2 ^ 2) / D ^ 2)) ^ 2 +
        (y 0 * y 1 / D) ^ 2 + (y 0 * y 2 / D) ^ 2 = y 0 ^ 2
      rw [mul_pow, Real.sq_sqrt hs]; field_simp [hDpos.ne']; ring
    have hx0y0 : x 0 = y 0 := by
      have : x 0 ^ 2 = y 0 ^ 2 := by rw [← hnorm_x, ← hnorm_y, heq]
      nlinarith [hx.1, hy.1]
    have hx1y1 : x 1 = y 1 := by
      rw [hx0y0] at h1
      have h1' : y 0 * x 1 = y 0 * y 1 := by
        have := congrArg (· * D) h1; field_simp [hDpos.ne'] at this; linarith
      exact mul_left_cancel₀ hy.1.ne' h1'
    have hx2y2 : x 2 = y 2 := by
      rw [hx0y0] at h2
      have h2' : y 0 * x 2 = y 0 * y 2 := by
        have := congrArg (· * D) h2; field_simp [hDpos.ne'] at this; linarith
      exact mul_left_cancel₀ hy.1.ne' h2'
    ext i; fin_cases i
    · exact hx0y0
    · exact hx1y1
    · exact hx2y2
  -- Explicit derivative `fderiv` of `Φ₀` on `U` and its determinant `r² / (D² √(1-(v₁²+v₂²)/D²))`
  let f' : Space 3 → (Space 3 →L[ℝ] Space 3) := fun x =>
    let s := Real.sqrt (1 - (x 1 ^ 2 + x 2 ^ 2) / D ^ 2)
    LinearMap.toContinuousLinearMap
      { toFun := fun h => WithLp.toLp 2 (fun i : Fin 3 =>
          match i with
          | 0 => s * h 0 - (x 0 * x 1 / (D ^ 2 * s)) * h 1 - (x 0 * x 2 / (D ^ 2 * s)) * h 2
          | 1 => (x 1 / D) * h 0 + (x 0 / D) * h 1
          | 2 => (x 2 / D) * h 0 + (x 0 / D) * h 2)
        map_add' := fun a b => by ext i; fin_cases i <;> simp <;> ring
        map_smul' := fun c a => by ext i; fin_cases i <;> simp <;> ring }
  have hΦ₀_deriv : ∀ x ∈ U, HasFDerivWithinAt Φ₀ (f' x) U x := by
    intro x hx
    have hs_pos : 0 < 1 - (x 1 ^ 2 + x 2 ^ 2) / D ^ 2 := by
      have hD2 : (100 : ℝ) ≤ D ^ 2 := by nlinarith
      have : (x 1 ^ 2 + x 2 ^ 2) / D ^ 2 ≤ 9 / 100 :=
        (div_le_div_of_nonneg_right hx.2.2.le (by positivity)).trans
          (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hD2)
      linarith
    have hsqrt_pos : 0 < Real.sqrt (1 - (x 1 ^ 2 + x 2 ^ 2) / D ^ 2) := Real.sqrt_pos.mpr hs_pos
    -- Prove `HasFDerivAt` coordinatewise using `WithLp.hasFDerivAt_toLp` / EuclideanSpace!
    have hp0 : HasFDerivAt (fun y : Space 3 => y 0) (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) x :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt
    have hp1 : HasFDerivAt (fun y : Space 3 => y 1) (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)) x :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt
    have hp2 : HasFDerivAt (fun y : Space 3 => y 2) (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)) x :=
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt
    have hsq1 : HasFDerivAt (fun y : Space 3 => 1 - (y 1 ^ 2 + y 2 ^ 2) / D ^ 2)
        (-((2 * x 1 / D ^ 2) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3) +
          (2 * x 2 / D ^ 2) • EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3))) x := by
      have h1 := ((hp1.pow 2).add (hp2.pow 2)).mul_const (D ^ 2)⁻¹
      have h2 := (hasFDerivAt_const (1 : ℝ) x).sub h1
      have hfun : (fun y : Space 3 => 1 - (y 1 ^ 2 + y 2 ^ 2) / D ^ 2) =
          fun y => 1 - (y 1 ^ 2 + y 2 ^ 2) * (D ^ 2)⁻¹ := funext fun y => by rw [div_eq_mul_inv]
      rw [hfun]
      convert h2 using 1
      ext h; simp [div_eq_mul_inv]; ring
    have hsqrt_d : HasFDerivAt (fun y : Space 3 => Real.sqrt (1 - (y 1 ^ 2 + y 2 ^ 2) / D ^ 2))
        (-((x 1 / (D ^ 2 * Real.sqrt (1 - (x 1 ^ 2 + x 2 ^ 2) / D ^ 2))) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3) +
          (x 2 / (D ^ 2 * Real.sqrt (1 - (x 1 ^ 2 + x 2 ^ 2) / D ^ 2))) • EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3))) x := by
      have hd : HasFDerivAt (fun y : Space 3 => Real.sqrt (1 - (y 1 ^ 2 + y 2 ^ 2) / D ^ 2))
          ((1 / (2 * Real.sqrt (1 - (x 1 ^ 2 + x 2 ^ 2) / D ^ 2))) •
            (-((2 * x 1 / D ^ 2) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3) +
              (2 * x 2 / D ^ 2) • EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)))) x :=
        (Real.hasDerivAt_sqrt hs_pos.ne').comp_hasFDerivAt x hsq1
      convert hd using 1
      ext h
      change -((x 1 / (D ^ 2 * Real.sqrt (1 - (x 1 ^ 2 + x 2 ^ 2) / D ^ 2))) * h 1 +
          (x 2 / (D ^ 2 * Real.sqrt (1 - (x 1 ^ 2 + x 2 ^ 2) / D ^ 2))) * h 2) =
        (1 / (2 * Real.sqrt (1 - (x 1 ^ 2 + x 2 ^ 2) / D ^ 2))) *
          -((2 * x 1 / D ^ 2) * h 1 + (2 * x 2 / D ^ 2) * h 2)
      field_simp [hDpos.ne', hsqrt_pos.ne']
    have hc0 : HasFDerivAt (fun y : Space 3 => (Φ₀ y) 0)
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) |>.comp (f' x)) x := by
      have hmul := hp0.mul hsqrt_d
      have hfun : (fun y : Space 3 => (Φ₀ y) 0) =
          (fun y : Space 3 => y 0) * (fun y : Space 3 => Real.sqrt (1 - (y 1 ^ 2 + y 2 ^ 2) / D ^ 2)) :=
        funext fun _ => rfl
      rw [hfun]
      convert hmul using 1
      ext h
      change Real.sqrt (1 - (x 1 ^ 2 + x 2 ^ 2) / D ^ 2) * h 0 -
          (x 0 * x 1 / (D ^ 2 * Real.sqrt (1 - (x 1 ^ 2 + x 2 ^ 2) / D ^ 2))) * h 1 -
          (x 0 * x 2 / (D ^ 2 * Real.sqrt (1 - (x 1 ^ 2 + x 2 ^ 2) / D ^ 2))) * h 2 = _
      simp [div_eq_mul_inv]; ring
    have hc1 : HasFDerivAt (fun y : Space 3 => (Φ₀ y) 1)
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3) |>.comp (f' x)) x := by
      have hmul := (hp0.mul hp1).mul_const D⁻¹
      have hfun : (fun y : Space 3 => (Φ₀ y) 1) = fun y => (y 0 * y 1) * D⁻¹ :=
        funext fun y => by change y 0 * y 1 / D = _; rw [div_eq_mul_inv]
      rw [hfun]
      convert hmul using 1
      ext h
      change (x 1 / D) * h 0 + (x 0 / D) * h 1 = _
      simp [div_eq_mul_inv]; ring
    have hc2 : HasFDerivAt (fun y : Space 3 => (Φ₀ y) 2)
        (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3) |>.comp (f' x)) x := by
      have hmul := (hp0.mul hp2).mul_const D⁻¹
      have hfun : (fun y : Space 3 => (Φ₀ y) 2) = fun y => (y 0 * y 2) * D⁻¹ :=
        funext fun y => by change y 0 * y 2 / D = _; rw [div_eq_mul_inv]
      rw [hfun]
      convert hmul using 1
      ext h
      change (x 2 / D) * h 0 + (x 0 / D) * h 2 = _
      simp [div_eq_mul_inv]; ring
    have hall : HasFDerivAt Φ₀ (f' x) x := by
      have hpi : HasFDerivAt (fun y : Space 3 => fun i : Fin 3 => (Φ₀ y) i)
          ((WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).toContinuousLinearEquiv.toContinuousLinearMap.comp (f' x)) x := by
        have h1 : HasFDerivAt (fun y : Space 3 => fun i : Fin 3 => (Φ₀ y) i)
            (ContinuousLinearMap.pi (fun i : Fin 3 => (EuclideanSpace.proj (𝕜 := ℝ) i).comp (f' x))) x :=
          hasFDerivAt_pi.mpr fun i => by
            fin_cases i
            · exact hc0
            · exact hc1
            · exact hc2
        convert h1 using 1
        ext h i; fin_cases i <;> rfl
      exact (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearEquiv.hasFDerivAt.comp x hpi
    exact hall.hasFDerivWithinAt
  have hdet : ∀ x ∈ U, |(f' x).det| =
      x 0 ^ 2 / (D ^ 2 * Real.sqrt (1 - (x 1 ^ 2 + x 2 ^ 2) / D ^ 2)) := by
    intro x hx
    have hs_pos : 0 < 1 - (x 1 ^ 2 + x 2 ^ 2) / D ^ 2 := by
      have hD2 : (100 : ℝ) ≤ D ^ 2 := by nlinarith
      have : (x 1 ^ 2 + x 2 ^ 2) / D ^ 2 ≤ 9 / 100 :=
        (div_le_div_of_nonneg_right hx.2.2.le (by positivity)).trans
          (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hD2)
      linarith
    have hsqrt_pos : 0 < Real.sqrt (1 - (x 1 ^ 2 + x 2 ^ 2) / D ^ 2) := Real.sqrt_pos.mpr hs_pos
    let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
    have hdet_mat : (f' x).det = (LinearMap.toMatrix b b (f' x).toLinearMap).det :=
      (LinearMap.det_toMatrix b (f' x).toLinearMap).symm
    have hval : (LinearMap.toMatrix b b (f' x).toLinearMap).det =
        x 0 ^ 2 / (D ^ 2 * Real.sqrt (1 - (x 1 ^ 2 + x 2 ^ 2) / D ^ 2)) := by
      have hsing : ∀ i j : Fin 3, (EuclideanSpace.single i (1 : ℝ) : Space 3) j = if j = i then 1 else 0 :=
        fun i j => by simp [EuclideanSpace.single, Pi.single_apply]
      rw [Matrix.det_fin_three]
      simp only [LinearMap.toMatrix_apply, b, OrthonormalBasis.coe_toBasis_repr_apply,
        OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_repr,
        EuclideanSpace.basisFun_apply, f',
        LinearMap.coe_toContinuousLinearMap, LinearMap.coe_mk, AddHom.coe_mk, hsing]
      norm_num
      set s : ℝ := Real.sqrt (1 - (x 1 ^ 2 + x 2 ^ 2) / D ^ 2)
      have hsq : s ^ 2 = 1 - (x 1 ^ 2 + x 2 ^ 2) / D ^ 2 := Real.sq_sqrt hs_pos.le
      have hne1 : D ≠ 0 := hDpos.ne'
      have hne2 : s ≠ 0 := hsqrt_pos.ne'
      field_simp [hne1, hne2]
      have hsq' : D ^ 2 * s ^ 2 = D ^ 2 - (x 1 ^ 2 + x 2 ^ 2) := by
        rw [hsq]; field_simp [hne1]
      nlinarith [hsq']
    rw [hdet_mat, hval, abs_of_pos (div_pos (pow_pos hx.1 2) (mul_pos (pow_pos hDpos 2) hsqrt_pos))]
  -- Step 4: Apply `lintegral_image_eq_lintegral_abs_det_fderiv_mul` to `F ∘ Q` and `Φ₀`!
  have hQ_pres : MeasurePreserving Q volume volume := Q.measurePreserving
  have hFQ : (∫⁻ y : Space 3, F y) = ∫⁻ y : Space 3, F (Q y) := by
    simpa using (hQ_pres.lintegral_comp_emb Q.toHomeomorph.measurableEmbedding F).symm
  -- Identify `Φ₀ '' U` with the explicit open (hence measurable) set `V`
  let V : Set (Space 3) := {y : Space 3 | 0 < y 0 ∧ ‖y‖ < 1 ∧ D ^ 2 * (y 1 ^ 2 + y 2 ^ 2) < 9 * ‖y‖ ^ 2}
  have hV_meas : MeasurableSet V := by
    have h0 : Measurable (fun y : Space 3 => y 0) := (EuclideanSpace.proj (0 : Fin 3)).continuous.measurable
    have h1 : Measurable (fun y : Space 3 => y 1) := (EuclideanSpace.proj (1 : Fin 3)).continuous.measurable
    have h2 : Measurable (fun y : Space 3 => y 2) := (EuclideanSpace.proj (2 : Fin 3)).continuous.measurable
    exact (measurableSet_lt measurable_const h0).inter
      ((measurableSet_lt continuous_norm.measurable measurable_const).inter
        (measurableSet_lt (((h1.pow_const 2).add (h2.pow_const 2)).const_mul (D ^ 2))
          ((continuous_norm.measurable.pow_const 2).const_mul 9)))
  have himg_eq : Φ₀ '' U = V := capPhi0_image_eq hD
  have hF_in_img : (∫⁻ y : Space 3, F (Q y)) = ∫⁻ y in Φ₀ '' U, F (Q y) := by
    rw [himg_eq, ← lintegral_indicator hV_meas]
    refine lintegral_congr fun y => ?_
    rw [Set.indicator_apply]
    split_ifs with hy
    · rfl
    · by_contra hne
      have hmem : Q y ∈ Φ '' U := hsupp_sub (Q y) hne
      rcases hmem with ⟨x, hx, hQx⟩
      have hy_in : y ∈ Φ₀ '' U := ⟨x, hx, Q.injective hQx⟩
      exact hy (himg_eq ▸ hy_in)
  have hchg := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hU_meas hΦ₀_deriv hΦ₀_inj
    (fun y => F (Q y))
  have hF_on_U : ∀ x ∈ U, F (Q (Φ₀ x)) = f (capOmega D θ e₁ e₂ (x 1, x 2)) := by
    intro x hx
    have hQΦ : Q (Φ₀ x) = x 0 • capOmega D θ e₁ e₂ (x 1, x 2) := hΦ_eq x
    have hmemS : capOmega D θ e₁ e₂ (x 1, x 2) ∈ Metric.sphere (0 : Space 3) 1 :=
      capOmega_mem_sphere hD hθ he1 he2 hθ1 hθ2 h12 hx.2.2.le
    have hnorm1 : ‖capOmega D θ e₁ e₂ (x 1, x 2)‖ = 1 := by
      simpa [Metric.mem_sphere, dist_zero_right] using hmemS
    have hnorm : ‖Q (Φ₀ x)‖ = x 0 := by
      rw [hQΦ, norm_smul, Real.norm_eq_abs, abs_of_pos hx.1, hnorm1, mul_one]
    have hne : Q (Φ₀ x) ≠ 0 := fun h0 => hx.1.ne' (by rw [← hnorm, h0, norm_zero])
    have hmB : Q (Φ₀ x) ∈ Metric.ball (0 : Space 3) 1 \ {0} :=
      ⟨by rw [Metric.mem_ball, dist_zero_right, hnorm]; exact hx.2.1, hne⟩
    dsimp only [F]
    rw [if_pos hmB, hnorm, hQΦ, smul_smul, inv_mul_cancel₀ hx.1.ne', one_smul]
  have hU_rhs : (∫⁻ x in U, ENNReal.ofReal |(f' x).det| * F (Q (Φ₀ x))) =
      ENNReal.ofReal (1 / 3) * (ENNReal.ofReal (1 / D ^ 2) *
        ∫⁻ v in {v : ℝ × ℝ | v.1 ^ 2 + v.2 ^ 2 < 9},
          f (capOmega D θ e₁ e₂ v) *
            ENNReal.ofReal (1 / Real.sqrt (1 - (v.1 ^ 2 + v.2 ^ 2) / D ^ 2))) := by
    -- Rewrite integrand on `U`
    have hrew : (∫⁻ x in U, ENNReal.ofReal |(f' x).det| * F (Q (Φ₀ x))) =
        ∫⁻ x in U, ENNReal.ofReal (x 0 ^ 2) *
          (ENNReal.ofReal (1 / D ^ 2) *
            (f (capOmega D θ e₁ e₂ (x 1, x 2)) *
              ENNReal.ofReal (1 / Real.sqrt (1 - (x 1 ^ 2 + x 2 ^ 2) / D ^ 2)))) := by
      refine setLIntegral_congr_fun hU_meas fun x hx => ?_
      rw [hdet x hx, hF_on_U x hx]
      have hfac : x 0 ^ 2 / (D ^ 2 * Real.sqrt (1 - (x 1 ^ 2 + x 2 ^ 2) / D ^ 2)) =
          x 0 ^ 2 * ((1 / D ^ 2) * (1 / Real.sqrt (1 - (x 1 ^ 2 + x 2 ^ 2) / D ^ 2))) := by ring
      rw [hfac, ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_mul (by positivity)]
      ring
    rw [hrew]
    -- Use `MeasurePreserving` equivalence `space3SplitEquiv : Space 3 ≃ᵐ ℝ × (ℝ × ℝ)`
    let Gp : ℝ × (ℝ × ℝ) → ℝ≥0∞ := fun p =>
      (Set.Ioo (0 : ℝ) 1 ×ˢ {v : ℝ × ℝ | v.1 ^ 2 + v.2 ^ 2 < 9}).indicator
        (fun p => ENNReal.ofReal (p.1 ^ 2) *
          (ENNReal.ofReal (1 / D ^ 2) *
            (f (capOmega D θ e₁ e₂ p.2) *
              ENNReal.ofReal (1 / Real.sqrt (1 - (p.2.1 ^ 2 + p.2.2 ^ 2) / D ^ 2))))) p
    have hcomp : ∫⁻ x : Space 3, Gp (space3SplitEquiv x) = ∫⁻ p : ℝ × (ℝ × ℝ), Gp p :=
      space3SplitEquiv_measurePreserving.lintegral_comp_emb space3SplitEquiv.measurableEmbedding Gp
    have hlhs_eq : (∫⁻ x in U, ENNReal.ofReal (x 0 ^ 2) *
          (ENNReal.ofReal (1 / D ^ 2) *
            (f (capOmega D θ e₁ e₂ (x 1, x 2)) *
              ENNReal.ofReal (1 / Real.sqrt (1 - (x 1 ^ 2 + x 2 ^ 2) / D ^ 2))))) =
        ∫⁻ p : ℝ × (ℝ × ℝ), Gp p := by
      rw [← hcomp, ← lintegral_indicator hU_meas]
      refine lintegral_congr fun x => ?_
      dsimp only [Gp]
      rw [space3SplitEquiv_apply x, Set.indicator_apply, Set.indicator_apply]
      have hiff : x ∈ U ↔ (x 0, (x 1, x 2)) ∈ Set.Ioo (0 : ℝ) 1 ×ˢ {v : ℝ × ℝ | v.1 ^ 2 + v.2 ^ 2 < 9} :=
        ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩, fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩⟩
      by_cases hx : x ∈ U
      · rw [if_pos hx, if_pos (hiff.mp hx)]
      · rw [if_neg hx, if_neg (fun h => hx (hiff.mpr h))]
    rw [hlhs_eq]
    dsimp only [Gp]
    have hB_meas : MeasurableSet {v : ℝ × ℝ | v.1 ^ 2 + v.2 ^ 2 < 9} :=
      measurableSet_lt ((continuous_fst.pow 2).add (continuous_snd.pow 2)).measurable measurable_const
    have hind_eq : (fun p : ℝ × (ℝ × ℝ) =>
        (Set.Ioo (0 : ℝ) 1 ×ˢ {v : ℝ × ℝ | v.1 ^ 2 + v.2 ^ 2 < 9}).indicator
          (fun p => ENNReal.ofReal (p.1 ^ 2) *
            (ENNReal.ofReal (1 / D ^ 2) *
              (f (capOmega D θ e₁ e₂ p.2) *
                ENNReal.ofReal (1 / Real.sqrt (1 - (p.2.1 ^ 2 + p.2.2 ^ 2) / D ^ 2))))) p) =
      fun p => ((Set.Ioo (0 : ℝ) 1).indicator (fun r => ENNReal.ofReal (r ^ 2)) p.1) *
        ({v : ℝ × ℝ | v.1 ^ 2 + v.2 ^ 2 < 9}).indicator
          (fun v => ENNReal.ofReal (1 / D ^ 2) *
            (f (capOmega D θ e₁ e₂ v) *
              ENNReal.ofReal (1 / Real.sqrt (1 - (v.1 ^ 2 + v.2 ^ 2) / D ^ 2)))) p.2 := by
      funext p
      simp only [Set.indicator_apply, Set.mem_prod]
      by_cases h1 : p.1 ∈ Set.Ioo (0 : ℝ) 1 <;> by_cases h2 : p.2 ∈ {v : ℝ × ℝ | v.1 ^ 2 + v.2 ^ 2 < 9} <;>
        simp [h1, h2]
    rw [hind_eq]
    have hm1 : Measurable (fun r : ℝ => (Set.Ioo (0 : ℝ) 1).indicator (fun r => ENNReal.ofReal (r ^ 2)) r) :=
      (ENNReal.continuous_ofReal.measurable.comp (continuous_id.pow 2).measurable).indicator measurableSet_Ioo
    have hcap_cont : Continuous (capOmega D θ e₁ e₂) := by
      unfold capOmega
      exact (((Real.continuous_sqrt.comp (continuous_const.sub
        (((continuous_fst.pow 2).add (continuous_snd.pow 2)).div_const _))).smul continuous_const).add
        ((continuous_fst.div_const _).smul continuous_const)).add
        ((continuous_snd.div_const _).smul continuous_const)
    have hjac_meas : Measurable (fun v : ℝ × ℝ =>
        ENNReal.ofReal (1 / Real.sqrt (1 - (v.1 ^ 2 + v.2 ^ 2) / D ^ 2))) :=
      ENNReal.continuous_ofReal.measurable.comp
        (measurable_const.div (Real.continuous_sqrt.measurable.comp
          (continuous_const.sub (((continuous_fst.pow 2).add (continuous_snd.pow 2)).div_const _)).measurable))
    have hm2 : Measurable (fun v : ℝ × ℝ => ({v : ℝ × ℝ | v.1 ^ 2 + v.2 ^ 2 < 9}).indicator
        (fun v => ENNReal.ofReal (1 / D ^ 2) *
          (f (capOmega D θ e₁ e₂ v) *
            ENNReal.ofReal (1 / Real.sqrt (1 - (v.1 ^ 2 + v.2 ^ 2) / D ^ 2)))) v) :=
      (measurable_const.mul ((hf_meas.comp hcap_cont.measurable).mul hjac_meas)).indicator hB_meas
    rw [Measure.volume_eq_prod, lintegral_prod_mul hm1.aemeasurable hm2.aemeasurable, lintegral_indicator measurableSet_Ioo,
      lintegral_indicator hB_meas,
      lintegral_const_mul (ENNReal.ofReal (1 / D ^ 2))
        (f := fun v : ℝ × ℝ => f (capOmega D θ e₁ e₂ v) *
          ENNReal.ofReal (1 / Real.sqrt (1 - (v.1 ^ 2 + v.2 ^ 2) / D ^ 2)))
        ((hf_meas.comp hcap_cont.measurable).mul hjac_meas)]
    have hr_int : (∫⁻ r in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (r ^ 2)) = ENNReal.ofReal (1 / 3) := by
      rw [← ofReal_integral_eq_lintegral_ofReal (continuousOn_pow 2 |>.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self)
        (Eventually.of_forall fun _ => sq_nonneg _)]
      congr 1
      rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
      rw [integral_pow]; norm_num
    rw [hr_int]
  have hcomb : ENNReal.ofReal (1 / 3) *
        (∫⁻ u : Metric.sphere (0 : Space 3) 1, f (u : Space 3) ∂(volume : Measure (Space 3)).toSphere) =
      ENNReal.ofReal (1 / 3) * (ENNReal.ofReal (1 / D ^ 2) *
        ∫⁻ v in {v : ℝ × ℝ | v.1 ^ 2 + v.2 ^ 2 < 9},
          f (capOmega D θ e₁ e₂ v) *
            ENNReal.ofReal (1 / Real.sqrt (1 - (v.1 ^ 2 + v.2 ^ 2) / D ^ 2))) := by
    rw [← hF_ball, hFQ, hF_in_img, hchg, hU_rhs]
  have h3ne0 : ENNReal.ofReal (1 / 3 : ℝ) ≠ 0 := by rw [ne_eq, ENNReal.ofReal_eq_zero]; norm_num
  have h3netop : ENNReal.ofReal (1 / 3 : ℝ) ≠ ⊤ := ENNReal.ofReal_ne_top
  exact (ENNReal.mul_right_inj h3ne0 h3netop).mp hcomb


end S3Part1

namespace S3Part2

private def fourier1_s (f : ℝ → ℂ) (ρ : ℝ) : ℂ :=
  ∫ t : ℝ, f t * ePhase (-(t * ρ))

private lemma ePhase_add_s (a b : ℝ) : ePhase (a + b) = ePhase a * ePhase b := by
  unfold ePhase; push_cast; rw [← Complex.exp_add]; congr 1; ring

private lemma ePhase_neg_s (a : ℝ) : ePhase (-a) = star (ePhase a) := by
  unfold ePhase
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1; simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]; push_cast; ring

private lemma norm_ePhase_s (a : ℝ) : ‖ePhase a‖ = 1 := by
  unfold ePhase
  have harg : 2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) = ((2 * Real.pi * a : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]

private lemma continuous_ePhase_s : Continuous ePhase := by
  unfold ePhase
  exact Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)

/-- Construct nested smooth frequency profiles `φ_seq : ℕ → SchwartzMap ℝ ℂ` for `0 ≤ i ≤ k`:
`φ_seq k = φ`, every `φ_seq i` has compact Fourier support away from `0` inside a common
annulus `[c_in, C_out] ∪ [-C_out, -c_in]`, and there is `step_f > 0` such that for all `i < k`,
`fourier1 (φ_seq i) (ρ - η) = 1` whenever `|η| ≤ step_f` and either
`fourier1 (φ_seq (i + 1)) ρ ≠ 0` or `fourier1 φ ρ ≠ 0`. -/
private lemma exists_nested_profiles_3d
    (φ : SchwartzMap ℝ ℂ)
    (hφ_supp : HasCompactSupport (fun ρ : ℝ => ∫ t : ℝ, φ t * ePhase (-(t * ρ))))
    (hφ_zero : (0 : ℝ) ∉ tsupport (fun ρ : ℝ => ∫ t : ℝ, φ t * ePhase (-(t * ρ))))
    (k : ℕ) :
    ∃ (step_f : ℝ) (φ_seq : ℕ → SchwartzMap ℝ ℂ),
      0 < step_f ∧
      φ_seq k = φ ∧
      (∀ i ≤ k, HasCompactSupport (fun ρ : ℝ => ∫ t : ℝ, φ_seq i t * ePhase (-(t * ρ)))) ∧
      (∀ i ≤ k, (0 : ℝ) ∉ tsupport (fun ρ : ℝ => ∫ t : ℝ, φ_seq i t * ePhase (-(t * ρ)))) ∧
      (∀ i < k, ∀ ρ η : ℝ,
        (fourier1_s (fun t => φ_seq (i + 1) t) ρ ≠ 0 ∨ fourier1_s (fun t => φ t) ρ ≠ 0) →
        |η| ≤ step_f →
        fourier1_s (fun t => φ_seq i t) (ρ - η) = 1) := by
  have hopen : IsOpen (tsupport (fun ρ : ℝ => ∫ t : ℝ, φ t * ePhase (-(t * ρ))))ᶜ :=
    (isClosed_tsupport _).isOpen_compl
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.isOpen_iff.mp hopen 0 hφ_zero
  obtain ⟨R₀, hR₀⟩ := (hφ_supp.isCompact.isBounded).subset_closedBall (0 : ℝ)
  let R₁ : ℝ := max (R₀ + 1) (2 * r₀ + 1)
  have hR₁_gt : 2 * r₀ < R₁ := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  let step_f : ℝ := r₀ / (8 * ((k : ℝ) + 1))
  have hstep_pos : 0 < step_f := by positivity
  -- Annulus endpoints `a i = r₀ - 2*(k - i)*step_f`, `b i = R₁ + 2*(k - i)*step_f`
  let a_end : ℕ → ℝ := fun i => r₀ - 2 * ((k - i : ℕ) : ℝ) * step_f
  let b_end : ℕ → ℝ := fun i => R₁ + 2 * ((k - i : ℕ) : ℝ) * step_f
  have ha_pos : ∀ i ≤ k, r₀ / 2 < a_end i := by
    intro i _
    dsimp only [a_end, step_f]
    have hki : ((k - i : ℕ) : ℝ) ≤ (k : ℝ) + 1 := by
      have : k - i ≤ k := Nat.sub_le k i
      have : ((k - i : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast this
      linarith
    have h1 : 2 * ((k - i : ℕ) : ℝ) * (r₀ / (8 * ((k : ℝ) + 1))) ≤ r₀ / 4 := by
      have hpos : 0 < (k : ℝ) + 1 := by positivity
      have : 2 * ((k - i : ℕ) : ℝ) * (r₀ / (8 * ((k : ℝ) + 1))) =
          (((k - i : ℕ) : ℝ) / ((k : ℝ) + 1)) * (r₀ / 4) := by field_simp [hpos.ne']; ring
      rw [this]
      have hdiv : ((k - i : ℕ) : ℝ) / ((k : ℝ) + 1) ≤ 1 := (div_le_one hpos).mpr hki
      nlinarith
    linarith
  have hba_gt : ∀ i ≤ k, a_end i + 2 * step_f < b_end i := by
    intro i hi
    dsimp only [a_end, b_end]
    have hstep_le : step_f ≤ r₀ / 8 := by
      dsimp only [step_f]
      have h1 : (8 : ℝ) ≤ 8 * ((k : ℝ) + 1) := by linarith [show (0 : ℝ) ≤ (k : ℝ) from Nat.cast_nonneg k]
      exact div_le_div_of_nonneg_left hr₀_pos.le (by norm_num) h1
    have hki0 : 0 ≤ ((k - i : ℕ) : ℝ) * step_f := mul_nonneg (Nat.cast_nonneg _) hstep_pos.le
    linarith [hR₁_gt, hstep_le, hki0]
  -- Smooth bump `χ i` supported in `[a_end i, b_end i]` and `≡ 1` on `[a_end i + step_f, b_end i - step_f]`
  let bump_i : ∀ i : ℕ, ContDiffBump ((a_end i + b_end i) / 2) := fun i =>
    if hi : i ≤ k then
      ⟨(b_end i - a_end i) / 2 - step_f, (b_end i - a_end i) / 2,
        by linarith [hba_gt i hi], by linarith [hstep_pos]⟩
    else
      ⟨1, 2, by norm_num, by norm_num⟩
  let h_raw : ℕ → ℝ → ℂ := fun i ρ => ((bump_i i ρ + bump_i i (-ρ) : ℝ) : ℂ)
  have hh_cd : ∀ i, ContDiff ℝ (∞ : WithTop ℕ∞) (h_raw i) := fun i =>
    Complex.ofRealLI.contDiff.comp ((bump_i i).contDiff.add ((bump_i i).contDiff.comp contDiff_neg))
  have hh_cs : ∀ i, HasCompactSupport (h_raw i) := fun i => by
    have h1 : HasCompactSupport (fun ρ : ℝ => bump_i i ρ) := (bump_i i).hasCompactSupport
    have h2 : HasCompactSupport (fun ρ : ℝ => bump_i i (-ρ)) :=
      (bump_i i).hasCompactSupport.comp_homeomorph (Homeomorph.neg ℝ)
    exact (h1.add h2).comp_left Complex.ofReal_zero
  let h_sch : ℕ → SchwartzMap ℝ ℂ := fun i => (hh_cs i).toSchwartzMap (hh_cd i)
  let φ_seq : ℕ → SchwartzMap ℝ ℂ := fun i => if i = k then φ else 𝓕⁻ (h_sch i)
  have hft_eq : ∀ f : SchwartzMap ℝ ℂ, ∀ ρ : ℝ,
      fourier1_s (fun t => f t) ρ = (𝓕 f : SchwartzMap ℝ ℂ) ρ := by
    intro f ρ
    rw [SchwartzMap.fourier_coe, Real.fourier_eq]
    unfold fourier1_s
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    dsimp only
    rw [Circle.smul_def, smul_eq_mul, Real.fourierChar_apply, mul_comm, RCLike.inner_apply, conj_trivial]
    unfold ePhase; congr 1; congr 1; push_cast; ring
  have hφ_seq_ft : ∀ i < k, ∀ ρ : ℝ, fourier1_s (fun t => φ_seq i t) ρ = h_raw i ρ := by
    intro i hik ρ
    have hne : i ≠ k := Nat.ne_of_lt hik
    dsimp only [φ_seq]
    rw [if_neg hne, hft_eq]
    have hinv : 𝓕 (𝓕⁻ (h_sch i)) = h_sch i := FourierTransform.fourier_fourierInv_eq (h_sch i)
    rw [hinv]; rfl
  have hφ_band : ∀ ρ : ℝ, fourier1_s (fun t => φ t) ρ ≠ 0 → r₀ ≤ |ρ| ∧ |ρ| ≤ R₁ := by
    intro ρ hne
    constructor
    · by_contra hlt; push Not at hlt
      have hmem : ρ ∈ (tsupport (fun r : ℝ => ∫ t : ℝ, φ t * ePhase (-(t * r))))ᶜ :=
        hr₀_sub (by rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]; exact hlt)
      exact hne (image_eq_zero_of_notMem_tsupport hmem)
    · have hmem : ρ ∈ tsupport (fun r : ℝ => ∫ t : ℝ, φ t * ePhase (-(t * r))) :=
        subset_tsupport _ hne
      have hle : |ρ| ≤ R₀ := by
        have := hR₀ hmem; rwa [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at this
      exact hle.trans ((by linarith : R₀ ≤ R₀ + 1).trans (le_max_left _ _))
  have hb_supp : ∀ i (hi : i ≤ k), ∀ ρ : ℝ, bump_i i ρ ≠ 0 → a_end i ≤ ρ ∧ ρ ≤ b_end i := by
    intro i hi ρ hne
    have hmem : ρ ∈ Function.support (bump_i i) := hne
    have hsub : Function.support (bump_i i) ⊆ Metric.ball ((a_end i + b_end i) / 2) (bump_i i).rOut :=
      (bump_i i).support_eq.subset
    have hlt := hsub hmem
    rw [Metric.mem_ball, Real.dist_eq] at hlt
    have hrOut : (bump_i i).rOut = (b_end i - a_end i) / 2 := by simp [bump_i, hi]
    rw [hrOut] at hlt
    have hab := abs_lt.mp hlt
    exact ⟨by linarith, by linarith⟩
  have hb_one : ∀ i (hi : i ≤ k), ∀ ρ : ℝ, a_end i + step_f ≤ ρ → ρ ≤ b_end i - step_f →
      bump_i i ρ = 1 := by
    intro i hi ρ hlo hhi
    refine (bump_i i).one_of_mem_closedBall ?_
    rw [Metric.mem_closedBall, Real.dist_eq]
    have hrIn : (bump_i i).rIn = (b_end i - a_end i) / 2 - step_f := by simp [bump_i, hi]
    rw [hrIn, abs_le]
    exact ⟨by linarith, by linarith⟩
  have hraw_supp : ∀ i (hi : i ≤ k), ∀ ρ : ℝ, h_raw i ρ ≠ 0 → a_end i ≤ |ρ| ∧ |ρ| ≤ b_end i := by
    intro i hi ρ hne
    dsimp only [h_raw] at hne
    have hreal : bump_i i ρ + bump_i i (-ρ) ≠ 0 := fun h0 => hne (by simp [h0])
    by_cases h1 : bump_i i ρ ≠ 0
    · obtain ⟨hlo, hhi⟩ := hb_supp i hi ρ h1
      have hpos : 0 < ρ := by linarith [ha_pos i hi]
      rw [abs_of_pos hpos]; exact ⟨hlo, hhi⟩
    · push Not at h1
      have h2 : bump_i i (-ρ) ≠ 0 := by intro h2; exact hreal (by linarith)
      obtain ⟨hlo, hhi⟩ := hb_supp i hi (-ρ) h2
      have hpos : 0 < -ρ := by linarith [ha_pos i hi]
      rw [← abs_neg, abs_of_pos hpos]; exact ⟨hlo, hhi⟩
  refine ⟨step_f, φ_seq, hstep_pos, by simp [φ_seq], ?_, ?_, ?_⟩
  · intro i hi
    rcases eq_or_lt_of_le hi with rfl | hlt
    · simpa [φ_seq] using hφ_supp
    · have heq : (fun ρ : ℝ => ∫ t : ℝ, φ_seq i t * ePhase (-(t * ρ))) = h_raw i :=
        funext fun ρ => hφ_seq_ft i hlt ρ
      rw [heq]; exact hh_cs i
  · intro i hi
    rcases eq_or_lt_of_le hi with rfl | hlt
    · simpa [φ_seq] using hφ_zero
    · have heq : (fun ρ : ℝ => ∫ t : ℝ, φ_seq i t * ePhase (-(t * ρ))) = h_raw i :=
        funext fun ρ => hφ_seq_ft i hlt ρ
      rw [heq]
      have hsub : tsupport (h_raw i) ⊆ {ρ : ℝ | a_end i ≤ |ρ|} :=
        closure_minimal (fun ρ hρ => (hraw_supp i hi ρ hρ).1)
          (isClosed_le continuous_const continuous_abs)
      intro h0
      have hle : a_end i ≤ |(0 : ℝ)| := hsub h0
      rw [abs_zero] at hle
      linarith [ha_pos i hi]
  · intro i hik ρ η hor hη
    rw [hφ_seq_ft i hik (ρ - η)]
    have hband_next : a_end (i + 1) ≤ |ρ| ∧ |ρ| ≤ b_end (i + 1) := by
      rcases hor with h1 | h2
      · by_cases heq : i + 1 = k
        · rw [heq] at h1 ⊢
          have : φ_seq k = φ := by simp [φ_seq]
          rw [this] at h1
          obtain ⟨hlo, hhi⟩ := hφ_band ρ h1
          simp [a_end, b_end]; exact ⟨hlo, hhi⟩
        · have hlt : i + 1 < k := lt_of_le_of_ne hik heq
          rw [hφ_seq_ft (i + 1) hlt ρ] at h1
          exact hraw_supp (i + 1) hik ρ h1
      · obtain ⟨hlo, hhi⟩ := hφ_band ρ h2
        have ha_le : a_end (i + 1) ≤ r₀ := by
          dsimp only [a_end]; linarith [mul_nonneg (show (0 : ℝ) ≤ 2 * ((k - (i + 1) : ℕ) : ℝ) by positivity) hstep_pos.le]
        have hb_ge : R₁ ≤ b_end (i + 1) := by
          dsimp only [b_end]; linarith [mul_nonneg (show (0 : ℝ) ≤ 2 * ((k - (i + 1) : ℕ) : ℝ) by positivity) hstep_pos.le]
        exact ⟨ha_le.trans hlo, hhi.trans hb_ge⟩
    have hdiff_a : a_end i + 2 * step_f = a_end (i + 1) := by
      dsimp only [a_end]
      have hsub : ((k - i : ℕ) : ℝ) = ((k - (i + 1) : ℕ) : ℝ) + 1 := by
        have : k - i = (k - (i + 1)) + 1 := by omega
        exact_mod_cast this
      rw [hsub]; ring
    have hdiff_b : b_end i - 2 * step_f = b_end (i + 1) := by
      dsimp only [b_end]
      have hsub : ((k - i : ℕ) : ℝ) = ((k - (i + 1) : ℕ) : ℝ) + 1 := by
        have : k - i = (k - (i + 1)) + 1 := by omega
        exact_mod_cast this
      rw [hsub]; ring
    have hη_le := abs_le.mp hη
    have hdist_lo : a_end i + step_f ≤ |ρ - η| := by
      have htri : |ρ| - |η| ≤ |ρ - η| := abs_sub_abs_le_abs_sub ρ η
      linarith [hband_next.1, hdiff_a]
    have hdist_hi : |ρ - η| ≤ b_end i - step_f := by
      have htri : |ρ - η| ≤ |ρ| + |η| := by
        calc |ρ - η| = |ρ + (-η)| := by ring_nf
          _ ≤ |ρ| + |-η| := abs_add_le _ _
          _ = |ρ| + |η| := by rw [abs_neg]
      linarith [hband_next.2, hdiff_b]
    dsimp only [h_raw]
    by_cases hpos : 0 ≤ ρ - η
    · have habs : |ρ - η| = ρ - η := abs_of_nonneg hpos
      rw [habs] at hdist_lo hdist_hi
      have h1 : bump_i i (ρ - η) = 1 := hb_one i hik.le (ρ - η) hdist_lo hdist_hi
      have h2 : bump_i i (-(ρ - η)) = 0 := by
        by_contra hne
        have hlo := (hb_supp i hik.le (-(ρ - η)) hne).1
        linarith [ha_pos i hik.le]
      rw [h1, h2]; simp
    · push Not at hpos
      have habs : |ρ - η| = -(ρ - η) := abs_of_neg hpos
      rw [habs] at hdist_lo hdist_hi
      have h1 : bump_i i (-(ρ - η)) = 1 := hb_one i hik.le (-(ρ - η)) hdist_lo hdist_hi
      have h2 : bump_i i (ρ - η) = 0 := by
        by_contra hne
        have hlo := (hb_supp i hik.le (ρ - η) hne).1
        linarith [ha_pos i hik.le]
      rw [h1, h2]; simp


end S3Part2

namespace S3Kernel

private def fourier4_k (f : Param 3 → ℂ) (ξ : Space 3) (τ : ℝ) : ℂ :=
  ∫ P : Param 3, f P * ePhase (-(inner ℝ P.1 ξ + P.2 * τ))

private def schwartzConj_k {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : SchwartzMap E ℂ) : SchwartzMap E ℂ :=
  SchwartzMap.postcompCLM Complex.conjCLE.toContinuousLinearMap f

private def schwartzMul_k {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f g : SchwartzMap E ℂ) : SchwartzMap E ℂ :=
  SchwartzMap.smulLeftCLM ℂ (fun x => f x) g

private lemma ePhase_add_k (a b : ℝ) : ePhase (a + b) = ePhase a * ePhase b := by
  unfold ePhase; push_cast; rw [← Complex.exp_add]; congr 1; ring

private lemma norm_ePhase_k (a : ℝ) : ‖ePhase a‖ = 1 := by
  unfold ePhase
  have harg : 2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) = ((2 * Real.pi * a : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]

private lemma continuous_ePhase_k : Continuous ePhase := by
  unfold ePhase
  exact Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)

private lemma norm_sub_sub_deriv_le_k {g : ℝ → ℂ} (hg : ContDiff ℝ (∞ : WithTop ℕ∞) g)
    {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ t : ℝ, ‖iteratedDeriv 2 g t‖ ≤ B) :
    ‖g 1 - g 0 - deriv g 0‖ ≤ B := by
  let ψ : ℝ → ℂ := fun t => g t - t • deriv g 0
  have hψ_deriv : ∀ t : ℝ, HasDerivAt ψ (deriv g t - deriv g 0) t := by
    intro t
    have h1 : HasDerivAt g (deriv g t) t := (hg.differentiable (by simp) t).hasDerivAt
    have h2 : HasDerivAt (fun x : ℝ => x • deriv g 0) ((1 : ℝ) • deriv g 0) t :=
      (hasDerivAt_id t).smul_const (deriv g 0)
    have h3 : HasDerivAt (fun x : ℝ => g x - x • deriv g 0)
        (deriv g t - (1 : ℝ) • deriv g 0) t := h1.sub h2
    simpa [ψ] using h3
  have hderiv_lip : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖deriv g t - deriv g 0‖ ≤ B := by
    intro t ht
    have h2 : ∀ s ∈ Set.uIcc (0 : ℝ) t, ‖deriv (deriv g) s‖ ≤ B := by
      intro s _
      have heq : deriv (deriv g) s = iteratedDeriv 2 g s := by rw [iteratedDeriv_succ, iteratedDeriv_one]
      rw [heq]; exact hB s
    have hdiff : ∀ s ∈ Set.uIcc (0 : ℝ) t, DifferentiableAt ℝ (deriv g) s := fun s _ =>
      ((hg.differentiable_iteratedDeriv 1 (by simp : ((1 : ℕ) : WithTop ℕ∞) < (∞ : WithTop ℕ∞))) s) |> fun hd => by
        rwa [iteratedDeriv_one] at hd
    have hmv := Convex.norm_image_sub_le_of_norm_deriv_le
      (f := deriv g) (s := Set.uIcc 0 t) (C := B)
      (fun s hs => hdiff s hs) (fun s hs => h2 s hs)
      (convex_uIcc 0 t) Set.left_mem_uIcc Set.right_mem_uIcc
    have ht1 : ‖t - 0‖ ≤ 1 := by rw [sub_zero, Real.norm_eq_abs, abs_of_nonneg ht.1]; exact ht.2
    exact hmv.trans ((mul_le_mul_of_nonneg_left ht1 hB0).trans (by rw [mul_one]))
  have hmv_ψ := Convex.norm_image_sub_le_of_norm_deriv_le
    (f := ψ) (s := Set.Icc 0 1) (C := B)
    (fun t _ => (hψ_deriv t).differentiableAt)
    (fun t ht => by rw [(hψ_deriv t).deriv]; exact hderiv_lip t ht)
    (convex_Icc 0 1) (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
  have hdiff_eq : ψ 1 - ψ 0 = g 1 - g 0 - deriv g 0 := by simp [ψ]; abel
  rw [hdiff_eq, sub_zero, norm_one, mul_one] at hmv_ψ
  exact hmv_ψ

private lemma param3_measurePreserving_add_right (U : Param 3) :
    MeasurePreserving (fun W : Param 3 => W + U) volume volume :=
  MeasurePreserving.prod (measurePreserving_add_right volume U.1) (measurePreserving_add_right volume U.2)

private lemma param3_measurePreserving_sub_left (W : Param 3) :
    MeasurePreserving (fun U : Param 3 => W - U) volume volume := by
  have h1 : MeasurePreserving (fun x : Space 3 => W.1 - x) volume volume := by
    have hcomp := (measurePreserving_add_left (volume : Measure (Space 3)) W.1).comp
      (Measure.measurePreserving_neg (volume : Measure (Space 3)))
    convert hcomp using 1; funext x; simp [Function.comp_apply, sub_eq_add_neg]
  have h2 : MeasurePreserving (fun t : ℝ => W.2 - t) volume volume := by
    have hcomp := (measurePreserving_add_left (volume : Measure ℝ) W.2).comp
      (Measure.measurePreserving_neg (volume : Measure ℝ))
    convert hcomp using 1; funext t; simp [Function.comp_apply, sub_eq_add_neg]
  exact MeasurePreserving.prod h1 h2

private lemma param3_integrable_of_schwartz (f : SchwartzMap (Param 3) ℂ) :
    Integrable (fun W : Param 3 => f W) volume := by
  let e := WithLp.volume_preserving_ofLp (Space 3) ℝ
  let fE : SchwartzMap (WithLp 2 (Space 3 × ℝ)) ℂ :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (WithLp.linearEquiv 2 ℝ (Space 3 × ℝ)).toContinuousLinearEquiv f
  exact (e.integrable_comp_emb
    (WithLp.linearEquiv 2 ℝ (Space 3 × ℝ)).toContinuousLinearEquiv.toHomeomorph.measurableEmbedding).mp fE.integrable

private lemma integrable_one_add_norm_neg12_param3 :
    Integrable (fun W : Param 3 => (1 + ‖W‖) ^ (-(12 : ℝ))) volume := by
  have h1 : Integrable (fun x : Space 3 => (1 + ‖x‖) ^ (-(8 : ℝ))) volume := by
    have := integrable_rpow_neg_one_add_norm_sq (E := Space 3) (μ := volume) (r := (8 : ℝ)) (by
      simp; norm_num)
    refine this.mono' ?_ (Eventually.of_forall fun x => ?_)
    · exact ((continuous_const.add continuous_norm).rpow_const
        (fun x => Or.inl (by show (1 : ℝ) + ‖x‖ ≠ 0; linarith [norm_nonneg x]))).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (Real.rpow_nonneg (by linarith [norm_nonneg x]) _)]
      have h1' : 1 + ‖x‖ ^ 2 ≤ (1 + ‖x‖) ^ 2 := by nlinarith [norm_nonneg x]
      have hpos : 0 < 1 + ‖x‖ ^ 2 := by positivity
      have h2' := Real.rpow_le_rpow_of_nonpos hpos h1' (show (-(4 : ℝ)) ≤ 0 by norm_num)
      have heq : (1 + ‖x‖) ^ (-(8 : ℝ)) = ((1 + ‖x‖) ^ 2) ^ (-(4 : ℝ)) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by linarith [norm_nonneg x])]; norm_num
      have hrhs : (1 + ‖x‖ ^ 2) ^ (-(8 : ℝ) / 2) = (1 + ‖x‖ ^ 2) ^ (-(4 : ℝ)) := by norm_num
      rw [heq, hrhs]; exact h2'
  have h2 : Integrable (fun t : ℝ => (1 + ‖t‖) ^ (-(4 : ℝ))) volume := by
    have := integrable_rpow_neg_one_add_norm_sq (E := ℝ) (μ := volume) (r := (4 : ℝ)) (by
      simp)
    refine this.mono' ?_ (Eventually.of_forall fun t => ?_)
    · exact ((continuous_const.add continuous_norm).rpow_const
        (fun t => Or.inl (by show (1 : ℝ) + ‖t‖ ≠ 0; linarith [norm_nonneg t]))).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (Real.rpow_nonneg (by linarith [norm_nonneg t]) _)]
      have h1' : 1 + ‖t‖ ^ 2 ≤ (1 + ‖t‖) ^ 2 := by nlinarith [norm_nonneg t]
      have hpos : 0 < 1 + ‖t‖ ^ 2 := by positivity
      have h2' := Real.rpow_le_rpow_of_nonpos hpos h1' (show (-(2 : ℝ)) ≤ 0 by norm_num)
      have heq : (1 + ‖t‖) ^ (-(4 : ℝ)) = ((1 + ‖t‖) ^ 2) ^ (-(2 : ℝ)) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by linarith [norm_nonneg t])]; norm_num
      have hrhs : (1 + ‖t‖ ^ 2) ^ (-(4 : ℝ) / 2) = (1 + ‖t‖ ^ 2) ^ (-(2 : ℝ)) := by norm_num
      rw [heq, hrhs]; exact h2'
  have hprod : Integrable (fun W : Param 3 => (1 + ‖W.1‖) ^ (-(8 : ℝ)) * (1 + ‖W.2‖) ^ (-(4 : ℝ))) volume :=
    h1.mul_prod h2
  refine hprod.mono' ?_ (Eventually.of_forall fun W => ?_)
  · exact ((continuous_const.add continuous_norm).rpow_const
      (fun W => Or.inl (by show (1 : ℝ) + ‖W‖ ≠ 0; linarith [norm_nonneg W]))).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (Real.rpow_nonneg (by linarith [norm_nonneg W]) _)]
    have hW1 : 1 + ‖W.1‖ ≤ 1 + ‖W‖ := by linarith [norm_fst_le W]
    have hW2 : 1 + ‖W.2‖ ≤ 1 + ‖W‖ := by linarith [norm_snd_le W]
    have h1' : (1 + ‖W‖) ^ (-(8 : ℝ)) ≤ (1 + ‖W.1‖) ^ (-(8 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by linarith [norm_nonneg W.1]) hW1 (by norm_num)
    have h2' : (1 + ‖W‖) ^ (-(4 : ℝ)) ≤ (1 + ‖W.2‖) ^ (-(4 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by linarith [norm_nonneg W.2]) hW2 (by norm_num)
    have hmul : (1 + ‖W‖) ^ (-(12 : ℝ)) = (1 + ‖W‖) ^ (-(8 : ℝ)) * (1 + ‖W‖) ^ (-(4 : ℝ)) := by
      rw [← Real.rpow_add (by linarith [norm_nonneg W])]; norm_num
    rw [hmul]
    exact mul_le_mul h1' h2' (Real.rpow_nonneg (by linarith [norm_nonneg W]) _)
      (Real.rpow_nonneg (by linarith [norm_nonneg W.1]) _)

/-- Rapid tail integral bound for any Schwartz function on `Param 3` and any derivative order `m`. -/
private lemma schwartz_param3_deriv_tail_bound (β : SchwartzMap (Param 3) ℂ) (m N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 1 ≤ R →
      ∫ W in {W : Param 3 | R ≤ ‖W‖}, ‖iteratedFDeriv ℝ m (fun P => β P) W‖ ≤ C / R ^ N := by
  obtain ⟨C0, hC0⟩ := β.decay' 0 m
  obtain ⟨CN, hCN⟩ := β.decay' (N + 12) m
  let M : ℝ := max 1 (2 ^ (N + 12) * (max 0 C0 + max 0 CN))
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hpt : ∀ W : Param 3, ‖iteratedFDeriv ℝ m (fun P => β P) W‖ ≤ M * (1 + ‖W‖) ^ (-(N + 12 : ℝ)) := by
    intro W
    have hpos : 0 < (1 + ‖W‖) ^ (N + 12) := by positivity
    rw [show (1 + ‖W‖) ^ (-(N + 12 : ℝ)) = ((1 + ‖W‖) ^ (N + 12))⁻¹ by
      rw [Real.rpow_neg (by linarith [norm_nonneg W]), ← Real.rpow_natCast]; congr 1; push_cast; ring]
    rw [← div_eq_mul_inv, le_div_iff₀ hpos]
    have hpow : (1 + ‖W‖) ^ (N + 12) ≤ 2 ^ (N + 12) * (1 + ‖W‖ ^ (N + 12)) := by
      rcases le_or_gt ‖W‖ 1 with hle | hgt
      · have h1 : (1 + ‖W‖) ^ (N + 12) ≤ 2 ^ (N + 12) :=
          pow_le_pow_left₀ (by linarith [norm_nonneg W]) (by linarith) _
        have h2 : 1 ≤ 1 + ‖W‖ ^ (N + 12) := by linarith [pow_nonneg (norm_nonneg W) (N + 12)]
        nlinarith [pow_nonneg (show (0 : ℝ) ≤ 2 by norm_num) (N + 12)]
      · have h1 : 1 + ‖W‖ ≤ 2 * ‖W‖ := by linarith
        have h2 : (1 + ‖W‖) ^ (N + 12) ≤ (2 * ‖W‖) ^ (N + 12) :=
          pow_le_pow_left₀ (by linarith [norm_nonneg W]) h1 _
        rw [mul_pow] at h2
        have h3 : ‖W‖ ^ (N + 12) ≤ 1 + ‖W‖ ^ (N + 12) := by linarith
        nlinarith [pow_nonneg (show (0 : ℝ) ≤ 2 by norm_num) (N + 12)]
    have hb0 : ‖iteratedFDeriv ℝ m (fun P => β P) W‖ ≤ max 0 C0 := by
      have := hC0 W; rw [pow_zero, one_mul] at this; exact this.trans (le_max_right _ _)
    have hbN : ‖W‖ ^ (N + 12) * ‖iteratedFDeriv ℝ m (fun P => β P) W‖ ≤ max 0 CN :=
      (hCN W).trans (le_max_right _ _)
    calc ‖iteratedFDeriv ℝ m (fun P => β P) W‖ * (1 + ‖W‖) ^ (N + 12) ≤
          ‖iteratedFDeriv ℝ m (fun P => β P) W‖ * (2 ^ (N + 12) * (1 + ‖W‖ ^ (N + 12))) :=
        mul_le_mul_of_nonneg_left hpow (norm_nonneg _)
      _ = 2 ^ (N + 12) * (‖iteratedFDeriv ℝ m (fun P => β P) W‖ +
            ‖W‖ ^ (N + 12) * ‖iteratedFDeriv ℝ m (fun P => β P) W‖) := by ring
      _ ≤ 2 ^ (N + 12) * (max 0 C0 + max 0 CN) :=
        mul_le_mul_of_nonneg_left (add_le_add hb0 hbN) (by positivity)
      _ ≤ M := le_max_right _ _
  let I12 : ℝ := ∫ W : Param 3, (1 + ‖W‖) ^ (-(12 : ℝ))
  have hI12_nn : 0 ≤ I12 := integral_nonneg fun W => Real.rpow_nonneg (by linarith [norm_nonneg W]) _
  refine ⟨M * (I12 + 1), by positivity, fun R hR => ?_⟩
  have hRpos : 0 < R := by linarith
  have hdom : IntegrableOn (fun W : Param 3 => (M / R ^ N) * (1 + ‖W‖) ^ (-(12 : ℝ)))
      {W : Param 3 | R ≤ ‖W‖} volume :=
    (integrable_one_add_norm_neg12_param3.const_mul (M / R ^ N)).integrableOn
  have hmeas_set : MeasurableSet {W : Param 3 | R ≤ ‖W‖} :=
    isClosed_le continuous_const continuous_norm |>.measurableSet
  have hpt_R : ∀ W ∈ {W : Param 3 | R ≤ ‖W‖},
      ‖iteratedFDeriv ℝ m (fun P => β P) W‖ ≤ (M / R ^ N) * (1 + ‖W‖) ^ (-(12 : ℝ)) := by
    intro W hW
    refine (hpt W).trans ?_
    have hsplit : (1 + ‖W‖) ^ (-(N + 12 : ℝ)) = (1 + ‖W‖) ^ (-(N : ℝ)) * (1 + ‖W‖) ^ (-(12 : ℝ)) := by
      rw [← Real.rpow_add (by linarith [norm_nonneg W])]; congr 1; ring
    have hRN : (1 + ‖W‖) ^ (-(N : ℝ)) ≤ (R ^ N)⁻¹ := by
      rw [Real.rpow_neg (by linarith [norm_nonneg W]), Real.rpow_natCast]
      exact inv_anti₀ (pow_pos hRpos N) (pow_le_pow_left₀ hRpos.le (by linarith [show R ≤ ‖W‖ from hW]) N)
    rw [hsplit, div_eq_mul_inv, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hRN (Real.rpow_nonneg (by linarith [norm_nonneg W]) _)) hM_pos.le
  have hint_lhs : IntegrableOn (fun W : Param 3 => ‖iteratedFDeriv ℝ m (fun P => β P) W‖)
      {W : Param 3 | R ≤ ‖W‖} volume :=
    hdom.mono' ((β.smooth'.continuous_iteratedFDeriv (m := m) (by simp)).norm.aestronglyMeasurable)
      ((ae_restrict_iff' hmeas_set).mpr (Eventually.of_forall fun W hW => by
        rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hpt_R W hW))
  calc
    ∫ W in {W : Param 3 | R ≤ ‖W‖}, ‖iteratedFDeriv ℝ m (fun P => β P) W‖ ≤
        ∫ W in {W : Param 3 | R ≤ ‖W‖}, (M / R ^ N) * (1 + ‖W‖) ^ (-(12 : ℝ)) :=
      setIntegral_mono_on hint_lhs hdom hmeas_set hpt_R
    _ = (M / R ^ N) * ∫ W in {W : Param 3 | R ≤ ‖W‖}, (1 + ‖W‖) ^ (-(12 : ℝ)) :=
      integral_const_mul _ _
    _ ≤ (M / R ^ N) * I12 := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact setIntegral_le_integral integrable_one_add_norm_neg12_param3
        (Eventually.of_forall fun W => Real.rpow_nonneg (by linarith [norm_nonneg W]) _)
    _ ≤ (M * (I12 + 1)) / R ^ N := by
      have : (M / R ^ N) * I12 = (M * I12) / R ^ N := by ring
      rw [this]
      exact div_le_div_of_nonneg_right (by nlinarith [hM_pos]) (by positivity)

/-- Convolution of a Schwartz kernel `β` with `1_E` for a bounded measurable set `E ⊂ Param 3`,
producing a genuine `SchwartzMap (Param 3) ℂ` with exact derivatives, `fourier4` support, and
rapid tail decay both inside and outside `E`. -/
private lemma exists_schwartzConvSet
    (β : SchwartzMap (Param 3) ℂ)
    (hβ_re : ∀ W, (β W).im = 0 ∧ 0 ≤ (β W).re)
    (hβ_int : ∫ W : Param 3, (β W).re = 1)
    {δ : ℝ} (hβ_supp : ∀ ξ : Space 3, ∀ τ : ℝ, fourier4_k (fun W => β W) ξ τ ≠ 0 → ‖ξ‖ ≤ δ ∧ |τ| ≤ δ)
    (E : Set (Param 3)) (hE_meas : MeasurableSet E) (hE_bdd : Bornology.IsBounded E) :
    ∃ Γ : SchwartzMap (Param 3) ℂ,
      (∀ W, Γ W = ∫ U in E, β (W - U)) ∧
      (∀ W, (Γ W).im = 0 ∧ 0 ≤ (Γ W).re ∧ (Γ W).re ≤ 1 ∧ ‖Γ W‖ ≤ 1) ∧
      (∀ ξ : Space 3, ∀ τ : ℝ, fourier4_k (fun W => Γ W) ξ τ ≠ 0 → ‖ξ‖ ≤ δ ∧ |τ| ≤ δ) ∧
      (∀ (W : Param 3) (R : ℝ), 1 ≤ R → Disjoint (Metric.ball W R) E →
        ‖Γ W‖ ≤ ∫ Z in {Z : Param 3 | R ≤ ‖Z‖}, (β Z).re) ∧
      (∀ (W : Param 3) (R : ℝ), 1 ≤ R → Metric.ball W R ⊆ E →
        ‖(1 : ℂ) - Γ W‖ ≤ ∫ Z in {Z : Param 3 | R ≤ ‖Z‖}, (β Z).re) ∧
      (∀ (m : ℕ) (W : Param 3) (v : Fin m → Param 3),
        (iteratedFDeriv ℝ m (fun P => Γ P) W) v =
          ∫ U in E, (iteratedFDeriv ℝ m (fun Q => β Q) (W - U)) v) := by
  obtain ⟨R_E, hRE⟩ := hE_bdd.subset_closedBall (0 : Param 3)
  let R₀ : ℝ := max 1 R_E
  have hE_fin : volume E < ⊤ :=
    lt_of_le_of_lt (measure_mono hRE) measure_closedBall_lt_top
  -- Multilinear derivative candidates `Dn n W v = ∫ U in E, iteratedFDeriv ℝ n β (W - U) v`
  have hβ_bd : ∀ n : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ P : Param 3, ‖iteratedFDeriv ℝ n (fun Q => β Q) P‖ ≤ M := by
    intro n; obtain ⟨C, hC⟩ := β.decay' 0 n
    refine ⟨max 0 C, le_max_left _ _, fun P => ?_⟩
    have := hC P; rw [pow_zero, one_mul] at this; exact this.trans (le_max_right _ _)
  choose Mβ hMβ0 hMβ using hβ_bd
  have hDn_int : ∀ (n : ℕ) (W : Param 3) (v : Fin n → Param 3),
      IntegrableOn (fun U : Param 3 => (iteratedFDeriv ℝ n (fun Q => β Q) (W - U)) v) E volume := by
    intro n W v
    refine (integrableOn_const hE_fin.ne : IntegrableOn (fun _ => Mβ n * ∏ i, ‖v i‖) E volume).mono' ?_
      (Eventually.of_forall fun U => ?_)
    · exact (((ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => Param 3) ℂ v).continuous.comp
        ((β.smooth'.continuous_iteratedFDeriv (m := n) (by simp)).comp
          (continuous_const.sub continuous_id)))).aestronglyMeasurable
    · exact (ContinuousMultilinearMap.le_opNorm _ v).trans
        (mul_le_mul_of_nonneg_right (hMβ n _) (Finset.prod_nonneg fun _ _ => norm_nonneg _))
  let Dn : ∀ n : ℕ, Param 3 → ContinuousMultilinearMap ℝ (fun _ : Fin n => Param 3) ℂ :=
    fun n W =>
      MultilinearMap.mkContinuous
        { toFun := fun v => ∫ U in E, (iteratedFDeriv ℝ n (fun Q => β Q) (W - U)) v
          map_update_add' := fun m i x y => by
            have h1 : (fun U : Param 3 => (iteratedFDeriv ℝ n (fun Q => β Q) (W - U)) (Function.update m i (x + y))) =
                fun U => (iteratedFDeriv ℝ n (fun Q => β Q) (W - U)) (Function.update m i x) +
                  (iteratedFDeriv ℝ n (fun Q => β Q) (W - U)) (Function.update m i y) :=
              funext fun U => (iteratedFDeriv ℝ n (fun Q => β Q) (W - U)).map_update_add m i x y
            rw [h1, integral_add (hDn_int n W _) (hDn_int n W _)]
          map_update_smul' := fun m i c x => by
            have h1 : (fun U : Param 3 => (iteratedFDeriv ℝ n (fun Q => β Q) (W - U)) (Function.update m i (c • x))) =
                fun U => c • (iteratedFDeriv ℝ n (fun Q => β Q) (W - U)) (Function.update m i x) :=
              funext fun U => (iteratedFDeriv ℝ n (fun Q => β Q) (W - U)).map_update_smul m i c x
            rw [h1, integral_smul]; rfl }
        (Mβ n * volume.real E)
        (fun v => by
          calc ‖∫ U in E, (iteratedFDeriv ℝ n (fun Q => β Q) (W - U)) v‖ ≤
                ∫ U in E, ‖(iteratedFDeriv ℝ n (fun Q => β Q) (W - U)) v‖ := norm_integral_le_integral_norm _
            _ ≤ ∫ U in E, (Mβ n * ∏ i, ‖v i‖) :=
                setIntegral_mono_on (hDn_int n W v).norm (integrableOn_const hE_fin.ne) hE_meas fun U _ =>
                  (ContinuousMultilinearMap.le_opNorm _ v).trans
                    (mul_le_mul_of_nonneg_right (hMβ n _) (Finset.prod_nonneg fun _ _ => norm_nonneg _))
            _ = Mβ n * volume.real E * ∏ i, ‖v i‖ := by
                rw [setIntegral_const, smul_eq_mul]; ring)
  -- `HasFDerivAt (Dn n) (curryL n (Dn (n + 1) W)) W` via quadratic Taylor bound!
  let curryL : ∀ n : ℕ,
      ContinuousMultilinearMap ℝ (fun _ : Fin (n + 1) => Param 3) ℂ ≃ₗᵢ[ℝ]
      (Param 3 →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin n => Param 3) ℂ) :=
    fun n => continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) => Param 3) ℂ
  have hDn_fderiv : ∀ (n : ℕ) (W : Param 3), HasFDerivAt (Dn n) (curryL n (Dn (n + 1) W)) W := by
    intro n W
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    have hquad : ∀ H : Param 3,
        ‖Dn n (W + H) - Dn n W - (curryL n (Dn (n + 1) W)) H‖ ≤
          (Mβ (n + 2) * volume.real E) * ‖H‖ ^ 2 := by
      intro H
      refine ContinuousMultilinearMap.opNorm_le_bound (mul_nonneg (mul_nonneg (hMβ0 (n + 2)) ENNReal.toReal_nonneg) (sq_nonneg _)) fun v => ?_
      have hdiff_v : (Dn n (W + H) - Dn n W - (curryL n (Dn (n + 1) W)) H) v =
          ∫ U in E, ((iteratedFDeriv ℝ n (fun Q => β Q) (W + H - U)) v -
            (iteratedFDeriv ℝ n (fun Q => β Q) (W - U)) v -
            (iteratedFDeriv ℝ (n + 1) (fun Q => β Q) (W - U)) (Fin.cons H v)) := by
        simp only [ContinuousMultilinearMap.sub_apply, curryL,
          continuousMultilinearCurryLeftEquiv_apply]
        change (∫ U in E, (iteratedFDeriv ℝ n (fun Q => β Q) (W + H - U)) v) -
          (∫ U in E, (iteratedFDeriv ℝ n (fun Q => β Q) (W - U)) v) -
          (∫ U in E, (iteratedFDeriv ℝ (n + 1) (fun Q => β Q) (W - U)) (Fin.cons H v)) = _
        rw [← integral_sub (hDn_int n (W + H) v) (hDn_int n W v)]
        exact (integral_sub ((hDn_int n (W + H) v).sub (hDn_int n W v))
          (hDn_int (n + 1) W (Fin.cons H v))).symm
      rw [hdiff_v]
      have hpt_q : ∀ U : Param 3,
          ‖(iteratedFDeriv ℝ n (fun Q => β Q) (W + H - U)) v -
            (iteratedFDeriv ℝ n (fun Q => β Q) (W - U)) v -
            (iteratedFDeriv ℝ (n + 1) (fun Q => β Q) (W - U)) (Fin.cons H v)‖ ≤
          Mβ (n + 2) * ‖H‖ ^ 2 * ∏ i, ‖v i‖ := by
        intro U
        let g : ℝ → ℂ := fun t => (iteratedFDeriv ℝ n (fun Q => β Q) (W - U + t • H)) v
        have hline : ContDiff ℝ (∞ : WithTop ℕ∞) (fun t : ℝ => W - U + t • H) :=
          contDiff_const.add (contDiff_id.smul contDiff_const)
        have hcd_Dn : ContDiff ℝ (∞ : WithTop ℕ∞) (iteratedFDeriv ℝ n (fun Q => β Q)) :=
          β.smooth'.iteratedFDeriv_right (i := n) (by simp)
        have hg_cd : ContDiff ℝ (∞ : WithTop ℕ∞) g :=
          (ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => Param 3) ℂ v).contDiff.comp
            (hcd_Dn.comp hline)
        have hgd1 : ∀ t : ℝ, deriv g t = (iteratedFDeriv ℝ (n + 1) (fun Q => β Q) (W - U + t • H)) (Fin.cons H v) := by
          intro t
          have hfd_β := (hcd_Dn.differentiable (by simp) (W - U + t • H)).hasFDerivAt
          have hfd_line : HasDerivAt (fun s : ℝ => W - U + s • H) H t := by
            have h1 : HasDerivAt (fun s : ℝ => W - U + s • H) (0 + (1 : ℝ) • H) t :=
              (hasDerivAt_const t (W - U)).add ((hasDerivAt_id t).smul_const H)
            rw [zero_add, one_smul] at h1; exact h1
          have hfd_ev := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => Param 3) ℂ v).hasFDerivAt
            (x := iteratedFDeriv ℝ n (fun Q => β Q) (W - U + t • H))
          have hcomp := (hfd_ev.comp _ hfd_β).comp_hasDerivAt t hfd_line
          have hd_eq := hcomp.deriv
          change deriv g t = _ at hd_eq
          rw [hd_eq]
          simp [iteratedFDeriv_succ_eq_comp_left]
        have hgd2 : ∀ t : ℝ, deriv (deriv g) t =
            (iteratedFDeriv ℝ (n + 2) (fun Q => β Q) (W - U + t • H)) (Fin.cons H (Fin.cons H v)) := by
          intro t
          rw [show deriv g = fun s => (iteratedFDeriv ℝ (n + 1) (fun Q => β Q) (W - U + s • H)) (Fin.cons H v) from
            funext hgd1]
          have hcd_Dn1 : ContDiff ℝ (∞ : WithTop ℕ∞) (iteratedFDeriv ℝ (n + 1) (fun Q => β Q)) :=
            β.smooth'.iteratedFDeriv_right (i := n + 1) (by simp)
          have hfd_β := (hcd_Dn1.differentiable (by simp) (W - U + t • H)).hasFDerivAt
          have hfd_line : HasDerivAt (fun s : ℝ => W - U + s • H) H t := by
            have h1 : HasDerivAt (fun s : ℝ => W - U + s • H) (0 + (1 : ℝ) • H) t :=
              (hasDerivAt_const t (W - U)).add ((hasDerivAt_id t).smul_const H)
            rw [zero_add, one_smul] at h1; exact h1
          have hfd_ev := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin (n + 1) => Param 3) ℂ (Fin.cons H v)).hasFDerivAt
            (x := iteratedFDeriv ℝ (n + 1) (fun Q => β Q) (W - U + t • H))
          have hcomp := (hfd_ev.comp _ hfd_β).comp_hasDerivAt t hfd_line
          have hd_eq := hcomp.deriv
          change deriv (fun s => (iteratedFDeriv ℝ (n + 1) (fun Q => β Q) (W - U + s • H)) (Fin.cons H v)) t = _ at hd_eq
          rw [hd_eq]
          simp [iteratedFDeriv_succ_eq_comp_left]
        have hbd := norm_sub_sub_deriv_le_k (g := g) hg_cd (B := Mβ (n + 2) * ‖H‖ ^ 2 * ∏ i, ‖v i‖)
          (mul_nonneg (mul_nonneg (hMβ0 (n + 2)) (sq_nonneg _)) (Finset.prod_nonneg fun _ _ => norm_nonneg _)) fun t => by
            rw [iteratedDeriv_succ, iteratedDeriv_one, hgd2 t]
            refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
            have hprod : ∏ i : Fin (n + 2), ‖(Fin.cons H (Fin.cons H v) : Fin (n + 2) → Param 3) i‖ =
                ‖H‖ ^ 2 * ∏ i, ‖v i‖ := by
              rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
              simp [sq, mul_assoc]
            rw [hprod]
            calc ‖iteratedFDeriv ℝ (n + 2) (fun Q => β Q) (W - U + t • H)‖ * (‖H‖ ^ 2 * ∏ i, ‖v i‖) ≤
                  Mβ (n + 2) * (‖H‖ ^ 2 * ∏ i, ‖v i‖) :=
                mul_le_mul_of_nonneg_right (hMβ (n + 2) _) (by positivity)
              _ = Mβ (n + 2) * ‖H‖ ^ 2 * ∏ i, ‖v i‖ := by ring
        have hg1 : g 1 = (iteratedFDeriv ℝ n (fun Q => β Q) (W + H - U)) v := by
          dsimp only [g]; rw [one_smul]; congr 1; abel
        have hg0 : g 0 = (iteratedFDeriv ℝ n (fun Q => β Q) (W - U)) v := by
          dsimp only [g]; simp
        have hgd0 : deriv g 0 = (iteratedFDeriv ℝ (n + 1) (fun Q => β Q) (W - U)) (Fin.cons H v) := by
          rw [hgd1 0]; simp
        rwa [hg1, hg0, hgd0] at hbd
      calc ‖∫ U in E, ((iteratedFDeriv ℝ n (fun Q => β Q) (W + H - U)) v -
              (iteratedFDeriv ℝ n (fun Q => β Q) (W - U)) v -
              (iteratedFDeriv ℝ (n + 1) (fun Q => β Q) (W - U)) (Fin.cons H v))‖ ≤
            ∫ U in E, ‖(iteratedFDeriv ℝ n (fun Q => β Q) (W + H - U)) v -
              (iteratedFDeriv ℝ n (fun Q => β Q) (W - U)) v -
              (iteratedFDeriv ℝ (n + 1) (fun Q => β Q) (W - U)) (Fin.cons H v)‖ :=
          norm_integral_le_integral_norm _
        _ ≤ ∫ U in E, (Mβ (n + 2) * ‖H‖ ^ 2 * ∏ i, ‖v i‖) :=
          setIntegral_mono_on (((hDn_int n (W + H) v).sub (hDn_int n W v)).sub
            (hDn_int (n + 1) W (Fin.cons H v))).norm (integrableOn_const hE_fin.ne) hE_meas fun U _ => hpt_q U
        _ = Mβ (n + 2) * volume.real E * ‖H‖ ^ 2 * ∏ i, ‖v i‖ := by
          rw [setIntegral_const, smul_eq_mul]; ring
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    have hK_nn : 0 ≤ Mβ (n + 2) * volume.real E := mul_nonneg (hMβ0 (n + 2)) ENNReal.toReal_nonneg
    refine Filter.eventually_of_mem (Metric.ball_mem_nhds (0 : Param 3) (div_pos hc (by linarith : 0 < Mβ (n + 2) * volume.real E + 1))) fun H hH => ?_
    rw [Metric.mem_ball, dist_zero_right] at hH
    refine (hquad H).trans ?_
    have hmul : (Mβ (n + 2) * volume.real E) * ‖H‖ ≤ c := by
      have h1 : (Mβ (n + 2) * volume.real E) * ‖H‖ ≤ (Mβ (n + 2) * volume.real E + 1) * ‖H‖ :=
        mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg H)
      have h2 : (Mβ (n + 2) * volume.real E + 1) * ‖H‖ < c :=
        (lt_div_iff₀' (by linarith : 0 < Mβ (n + 2) * volume.real E + 1)).mp hH
      linarith
    have : Mβ (n + 2) * volume.real E * ‖H‖ ^ 2 = ((Mβ (n + 2) * volume.real E) * ‖H‖) * ‖H‖ := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right hmul (norm_nonneg H)
  -- Conclude `ContDiff ℝ ∞ convE` and `iteratedFDeriv ℝ n convE = Dn n` via `HasFTaylorSeriesUpTo`!
  let convE : Param 3 → ℂ := fun W => ∫ U in E, β (W - U)
  let pE : Param 3 → FormalMultilinearSeries ℝ (Param 3) ℂ := fun W n => Dn n W
  have hpE : HasFTaylorSeriesUpTo (∞ : WithTop ℕ∞) convE pE :=
    { zero_eq := fun W => by
        change ∫ U in E, (iteratedFDeriv ℝ 0 (fun Q => β Q) (W - U)) ![] = ∫ U in E, β (W - U)
        refine setIntegral_congr_fun hE_meas fun U _ => ?_
        simp [iteratedFDeriv_zero_apply]
      fderiv := fun m _ W => hDn_fderiv m W
      cont := fun m _ => continuous_iff_continuousAt.mpr fun W => (hDn_fderiv m W).continuousAt }
  have hconvE_cd : ContDiff ℝ (∞ : WithTop ℕ∞) convE := ⟨pE, hpE⟩
  have hconvE_iter : ∀ n : ℕ, iteratedFDeriv ℝ n convE = Dn n := fun n =>
    funext fun W => (hpE.eq_iteratedFDeriv (m := n) (by simp) W).symm
  -- Rapid decay of `convE` (since `E ⊆ closedBall 0 R₀`)
  have hconvE_decay : ∀ k n : ℕ, ∃ C : ℝ, ∀ W : Param 3, ‖W‖ ^ k * ‖iteratedFDeriv ℝ n convE W‖ ≤ C := by
    intro k n
    obtain ⟨Ck, hCk⟩ := β.decay' k n
    obtain ⟨C0, hC0⟩ := β.decay' 0 n
    refine ⟨2 ^ k * (max 0 Ck + R₀ ^ k * max 0 C0) * volume.real E, fun W => ?_⟩
    rw [hconvE_iter n]
    have hnorm_le : ‖Dn n W‖ ≤ ∫ U in E, ‖iteratedFDeriv ℝ n (fun Q => β Q) (W - U)‖ := by
      refine ContinuousMultilinearMap.opNorm_le_bound
        (setIntegral_nonneg hE_meas fun _ _ => norm_nonneg _) fun v => ?_
      change ‖∫ U in E, (iteratedFDeriv ℝ n (fun Q => β Q) (W - U)) v‖ ≤ _
      calc ‖∫ U in E, (iteratedFDeriv ℝ n (fun Q => β Q) (W - U)) v‖ ≤
            ∫ U in E, ‖(iteratedFDeriv ℝ n (fun Q => β Q) (W - U)) v‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ U in E, (‖iteratedFDeriv ℝ n (fun Q => β Q) (W - U)‖ * ∏ i, ‖v i‖) := by
            refine setIntegral_mono_on (hDn_int n W v).norm ?_ hE_meas fun U _ =>
              ContinuousMultilinearMap.le_opNorm _ v
            exact ((integrableOn_const hE_fin.ne : IntegrableOn (fun _ => Mβ n * ∏ i, ‖v i‖) E volume).mono'
              (((β.smooth'.continuous_iteratedFDeriv (m := n) (by simp)).comp
                (continuous_const.sub continuous_id)).norm.mul continuous_const).aestronglyMeasurable
              (Eventually.of_forall fun U => by
                rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (Finset.prod_nonneg fun _ _ => norm_nonneg _))]
                exact mul_le_mul_of_nonneg_right (hMβ n _) (Finset.prod_nonneg fun _ _ => norm_nonneg _)))
        _ = (∫ U in E, ‖iteratedFDeriv ℝ n (fun Q => β Q) (W - U)‖) * ∏ i, ‖v i‖ :=
            integral_mul_const _ _
    have hint_n : IntegrableOn (fun U : Param 3 => ‖iteratedFDeriv ℝ n (fun Q => β Q) (W - U)‖) E volume :=
      (integrableOn_const hE_fin.ne : IntegrableOn (fun _ => Mβ n) E volume).mono'
        (((β.smooth'.continuous_iteratedFDeriv (m := n) (by simp)).comp
          (continuous_const.sub continuous_id)).norm).aestronglyMeasurable
        (Eventually.of_forall fun U => by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hMβ n _)
    calc ‖W‖ ^ k * ‖Dn n W‖ ≤ ‖W‖ ^ k * ∫ U in E, ‖iteratedFDeriv ℝ n (fun Q => β Q) (W - U)‖ :=
          mul_le_mul_of_nonneg_left hnorm_le (pow_nonneg (norm_nonneg _) k)
      _ = ∫ U in E, ‖W‖ ^ k * ‖iteratedFDeriv ℝ n (fun Q => β Q) (W - U)‖ :=
          (integral_const_mul _ _).symm
      _ ≤ ∫ U in E, (2 ^ k * (max 0 Ck + R₀ ^ k * max 0 C0)) := by
          refine setIntegral_mono_on (hint_n.const_mul _) (integrableOn_const hE_fin.ne) hE_meas fun U hU => ?_
          have hU_le : ‖U‖ ≤ R₀ := by
            have := hRE hU; rw [Metric.mem_closedBall, dist_zero_right] at this
            exact this.trans (le_max_right _ _)
          have hW_tri : ‖W‖ ≤ ‖W - U‖ + R₀ := by
            have : W = (W - U) + U := by abel
            calc ‖W‖ = ‖(W - U) + U‖ := by rw [← this]
              _ ≤ ‖W - U‖ + ‖U‖ := norm_add_le _ _
              _ ≤ ‖W - U‖ + R₀ := by linarith
          have hWk : ‖W‖ ^ k ≤ 2 ^ k * (‖W - U‖ ^ k + R₀ ^ k) := by
            have hR0 : 0 ≤ R₀ := le_trans zero_le_one (le_max_left _ _)
            have hm : ‖W - U‖ + R₀ ≤ 2 * max ‖W - U‖ R₀ := by
              linarith [le_max_left ‖W - U‖ R₀, le_max_right ‖W - U‖ R₀]
            have h1 : ‖W‖ ^ k ≤ (2 * max ‖W - U‖ R₀) ^ k :=
              pow_le_pow_left₀ (norm_nonneg W) (hW_tri.trans hm) k
            rw [mul_pow] at h1
            have h2 : (max ‖W - U‖ R₀) ^ k ≤ ‖W - U‖ ^ k + R₀ ^ k := by
              rcases le_total ‖W - U‖ R₀ with hle | hle
              · rw [max_eq_right hle]; linarith [pow_nonneg (norm_nonneg (W - U)) k]
              · rw [max_eq_left hle]; linarith [pow_nonneg hR0 k]
            exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
          have hCk' := (hCk (W - U)).trans (le_max_right 0 Ck)
          have hC0' : ‖iteratedFDeriv ℝ n (fun Q => β Q) (W - U)‖ ≤ max 0 C0 := by
            have := hC0 (W - U); rw [pow_zero, one_mul] at this; exact this.trans (le_max_right 0 C0)
          calc ‖W‖ ^ k * ‖iteratedFDeriv ℝ n (fun Q => β Q) (W - U)‖ ≤
                2 ^ k * (‖W - U‖ ^ k + R₀ ^ k) * ‖iteratedFDeriv ℝ n (fun Q => β Q) (W - U)‖ :=
              mul_le_mul_of_nonneg_right hWk (norm_nonneg _)
            _ = 2 ^ k * (‖W - U‖ ^ k * ‖iteratedFDeriv ℝ n (fun Q => β Q) (W - U)‖ +
                  R₀ ^ k * ‖iteratedFDeriv ℝ n (fun Q => β Q) (W - U)‖) := by ring
            _ ≤ 2 ^ k * (max 0 Ck + R₀ ^ k * max 0 C0) := by
              refine mul_le_mul_of_nonneg_left (add_le_add hCk' ?_) (by positivity)
              exact mul_le_mul_of_nonneg_left hC0' (pow_nonneg (le_trans zero_le_one (le_max_left _ _)) k)
      _ = 2 ^ k * (max 0 Ck + R₀ ^ k * max 0 C0) * volume.real E := by
          rw [setIntegral_const, smul_eq_mul]; ring
  let Γ : SchwartzMap (Param 3) ℂ := ⟨convE, hconvE_cd, hconvE_decay⟩
  have hβ_re_eq : ∀ Z : Param 3, β Z = ((β Z).re : ℂ) := fun Z =>
    Complex.ext rfl (by simp [(hβ_re Z).1])
  have hβ_re_int : Integrable (fun Z : Param 3 => (β Z).re) volume :=
    Complex.reCLM.integrable_comp (param3_integrable_of_schwartz β)
  have hΓ_real : ∀ W : Param 3, Γ W = ((∫ U in E, (β (W - U)).re : ℝ) : ℂ) := by
    intro W
    change ∫ U in E, β (W - U) = _
    have hre_int : IntegrableOn (fun U : Param 3 => (β (W - U)).re) E volume := by
      have h1 := ((param3_measurePreserving_sub_left W).integrable_comp_emb
        (Homeomorph.subLeft W).measurableEmbedding).mpr hβ_re_int
      exact h1.integrableOn
    have hcomm := Complex.ofRealCLM.integral_comp_comm hre_int
    have heq : (fun U : Param 3 => β (W - U)) = fun U => Complex.ofRealCLM ((β (W - U)).re) :=
      funext fun U => hβ_re_eq (W - U)
    rw [heq, hcomm]; rfl
  refine ⟨Γ, fun _ => rfl, ?_, ?_, ?_, ?_, fun m W v => by change (iteratedFDeriv ℝ m convE W) v = _; rw [hconvE_iter m]; rfl⟩
  · intro W
    have hW := hΓ_real W
    have hre_eq : (Γ W).re = ∫ U in E, (β (W - U)).re := by rw [hW]; simp
    have him_eq : (Γ W).im = 0 := by rw [hW]; simp
    have h0 : 0 ≤ (Γ W).re := by rw [hre_eq]; exact setIntegral_nonneg hE_meas fun U _ => (hβ_re _).2
    have h1 : (Γ W).re ≤ 1 := by
      rw [hre_eq]
      have hsub_int : Integrable (fun U : Param 3 => (β (W - U)).re) volume :=
        ((param3_measurePreserving_sub_left W).integrable_comp_emb
          (Homeomorph.subLeft W).measurableEmbedding).mpr hβ_re_int
      calc ∫ U in E, (β (W - U)).re ≤ ∫ U : Param 3, (β (W - U)).re :=
            setIntegral_le_integral hsub_int (Eventually.of_forall fun U => (hβ_re _).2)
        _ = ∫ Z : Param 3, (β Z).re :=
            (param3_measurePreserving_sub_left W).integral_comp (Homeomorph.subLeft W).measurableEmbedding
              (fun Z : Param 3 => (β Z).re)
        _ = 1 := hβ_int
    have hnorm : ‖Γ W‖ ≤ 1 := by
      rw [hW, Complex.norm_real, Real.norm_of_nonneg (hre_eq ▸ h0)]; exact hre_eq ▸ h1
    exact ⟨him_eq, h0, h1, hnorm⟩
  · intro ξ τ hne
    have hprod_int : Integrable (fun p : Param 3 × Param 3 =>
        (β (p.1 - p.2) * ePhase (-(inner ℝ p.1.1 ξ + p.1.2 * τ)))) (volume.prod (volume.restrict E)) := by
      have h1 : Integrable (fun p : Param 3 × Param 3 => ‖β (p.1 - p.2)‖) (volume.prod (volume.restrict E)) := by
        rw [integrable_prod_iff']
        · refine ⟨Eventually.of_forall fun U => ?_, ?_⟩
          · exact ((param3_measurePreserving_add_right (-U)).integrable_comp_emb
              (Homeomorph.addRight (-U)).measurableEmbedding).mpr (param3_integrable_of_schwartz β).norm |>.congr
              (Eventually.of_forall fun W => by simp [sub_eq_add_neg])
          · have hconst : (fun U : Param 3 => ∫ W : Param 3, ‖β (W - U)‖) = fun _ => ∫ Z : Param 3, ‖β Z‖ := by
              funext U
              have hmp := (param3_measurePreserving_add_right (-U)).integral_comp
                (Homeomorph.addRight (-U)).measurableEmbedding (fun Z : Param 3 => ‖β Z‖)
              simpa [sub_eq_add_neg] using hmp
            simp_rw [Real.norm_of_nonneg (norm_nonneg _)]
            rw [hconst]
            exact integrableOn_const hE_fin.ne
        · exact (β.continuous.comp (continuous_fst.sub continuous_snd)).norm.aestronglyMeasurable
      refine h1.mono' ?_ (Eventually.of_forall fun p => ?_)
      · exact ((β.continuous.comp (continuous_fst.sub continuous_snd)).mul
          (continuous_ePhase_k.comp (((continuous_fst.comp continuous_fst).inner continuous_const).add
            ((continuous_snd.comp continuous_fst).mul continuous_const)).neg)).aestronglyMeasurable
      · rw [norm_mul, norm_ePhase_k, mul_one]
    have hft_eq : fourier4_k (fun W => Γ W) ξ τ =
        fourier4_k (fun Z => β Z) ξ τ * ∫ U in E, ePhase (-(inner ℝ U.1 ξ + U.2 * τ)) := by
      unfold fourier4_k
      have hpull : (fun W : Param 3 => Γ W * ePhase (-(inner ℝ W.1 ξ + W.2 * τ))) =
          fun W => ∫ U in E, β (W - U) * ePhase (-(inner ℝ W.1 ξ + W.2 * τ)) := by
        funext W; exact (integral_mul_const _ _).symm
      rw [hpull, integral_integral_swap hprod_int]
      have hinner : ∀ U : Param 3,
          (∫ W : Param 3, β (W - U) * ePhase (-(inner ℝ W.1 ξ + W.2 * τ))) =
          (∫ Z : Param 3, β Z * ePhase (-(inner ℝ Z.1 ξ + Z.2 * τ))) * ePhase (-(inner ℝ U.1 ξ + U.2 * τ)) := by
        intro U
        have hcomp := (param3_measurePreserving_add_right U).integral_comp
          (Homeomorph.addRight U).measurableEmbedding
          (fun W : Param 3 => β (W - U) * ePhase (-(inner ℝ W.1 ξ + W.2 * τ)))
        rw [← hcomp, ← integral_mul_const]
        refine integral_congr_ae (Eventually.of_forall fun Z => ?_)
        dsimp only
        have h1 : Z + U - U = Z := by abel
        rw [h1, Prod.fst_add, Prod.snd_add, inner_add_left, add_mul]
        have harg : -(inner ℝ Z.1 ξ + inner ℝ U.1 ξ + (Z.2 * τ + U.2 * τ)) =
            -(inner ℝ Z.1 ξ + Z.2 * τ) + -(inner ℝ U.1 ξ + U.2 * τ) := by ring
        rw [harg, ePhase_add_k]; ring
      simp_rw [hinner]
      rw [integral_const_mul]
    rw [hft_eq] at hne
    exact hβ_supp ξ τ (left_ne_zero_of_mul hne)
  · intro W R hR hdisj
    rw [hΓ_real W, Complex.norm_real, Real.norm_of_nonneg (setIntegral_nonneg hE_meas fun _ _ => (hβ_re _).2)]
    have hsub : (fun U => W - U) '' E ⊆ {Z : Param 3 | R ≤ ‖Z‖} := by
      rintro Z ⟨U, hU, rfl⟩
      show R ≤ ‖W - U‖
      by_contra hlt; push Not at hlt
      have hmem : U ∈ Metric.ball W R := by rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev]; exact hlt
      exact Set.disjoint_left.mp hdisj hmem hU
    have hcomp := (param3_measurePreserving_sub_left W).setIntegral_preimage_emb
      (Homeomorph.subLeft W).measurableEmbedding (fun Z : Param 3 => (β Z).re)
      {Z : Param 3 | R ≤ ‖Z‖}
    have hpre : E ⊆ (fun U => W - U) ⁻¹' {Z : Param 3 | R ≤ ‖Z‖} := fun U hU => hsub ⟨U, hU, rfl⟩
    have hsub_int : Integrable (fun U : Param 3 => (β (W - U)).re) volume :=
      ((param3_measurePreserving_sub_left W).integrable_comp_emb
        (Homeomorph.subLeft W).measurableEmbedding).mpr hβ_re_int
    calc ∫ U in E, (β (W - U)).re ≤ ∫ U in (fun U => W - U) ⁻¹' {Z : Param 3 | R ≤ ‖Z‖}, (β (W - U)).re :=
          setIntegral_mono_set hsub_int.integrableOn (Eventually.of_forall fun _ => (hβ_re _).2)
            (Eventually.of_forall hpre)
      _ = ∫ Z in {Z : Param 3 | R ≤ ‖Z‖}, (β Z).re := hcomp
  · intro W R hR hball
    have hsub_int : Integrable (fun U : Param 3 => (β (W - U)).re) volume :=
      ((param3_measurePreserving_sub_left W).integrable_comp_emb
        (Homeomorph.subLeft W).measurableEmbedding).mpr hβ_re_int
    have h1_eq : (1 : ℝ) = ∫ U : Param 3, (β (W - U)).re := by
      have hmp := (param3_measurePreserving_sub_left W).integral_comp
        (Homeomorph.subLeft W).measurableEmbedding (fun Z : Param 3 => (β Z).re)
      rw [hmp, hβ_int]
    have hcompl_eq : 1 - ∫ U in E, (β (W - U)).re = ∫ U in Eᶜ, (β (W - U)).re := by
      have hadd := integral_add_compl hE_meas hsub_int
      linarith
    rw [hΓ_real W]
    have hc : (1 : ℂ) - ((∫ U in E, (β (W - U)).re : ℝ) : ℂ) = ((1 - ∫ U in E, (β (W - U)).re : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hc, hcompl_eq, Complex.norm_real,
      Real.norm_of_nonneg (setIntegral_nonneg hE_meas.compl fun _ _ => (hβ_re _).2)]
    have hpre : Eᶜ ⊆ (fun U => W - U) ⁻¹' {Z : Param 3 | R ≤ ‖Z‖} := by
      intro U hU
      show R ≤ ‖W - U‖
      by_contra hlt; push Not at hlt
      have hmem : U ∈ Metric.ball W R := by rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev]; exact hlt
      exact hU (hball hmem)
    have hcomp := (param3_measurePreserving_sub_left W).setIntegral_preimage_emb
      (Homeomorph.subLeft W).measurableEmbedding (fun Z : Param 3 => (β Z).re)
      {Z : Param 3 | R ≤ ‖Z‖}
    calc ∫ U in Eᶜ, (β (W - U)).re ≤ ∫ U in (fun U => W - U) ⁻¹' {Z : Param 3 | R ≤ ‖Z‖}, (β (W - U)).re :=
          setIntegral_mono_set hsub_int.integrableOn (Eventually.of_forall fun _ => (hβ_re _).2)
            (Eventually.of_forall hpre)
      _ = ∫ Z in {Z : Param 3 | R ≤ ‖Z‖}, (β Z).re := hcomp


end S3Kernel

namespace S3KernelExt

private lemma param3_mp_add_right (U : Param 3) :
    MeasurePreserving (fun W : Param 3 => W + U) volume volume :=
  MeasurePreserving.prod (measurePreserving_add_right volume U.1) (measurePreserving_add_right volume U.2)

private lemma param3_mp_sub_left (W : Param 3) :
    MeasurePreserving (fun U : Param 3 => W - U) volume volume := by
  have h1 : MeasurePreserving (fun x : Space 3 => W.1 - x) volume volume := by
    have hcomp := (measurePreserving_add_left (volume : Measure (Space 3)) W.1).comp
      (Measure.measurePreserving_neg (volume : Measure (Space 3)))
    convert hcomp using 1; funext x; simp [Function.comp_apply, sub_eq_add_neg]
  have h2 : MeasurePreserving (fun t : ℝ => W.2 - t) volume volume := by
    have hcomp := (measurePreserving_add_left (volume : Measure ℝ) W.2).comp
      (Measure.measurePreserving_neg (volume : Measure ℝ))
    convert hcomp using 1; funext t; simp [Function.comp_apply, sub_eq_add_neg]
  exact MeasurePreserving.prod h1 h2

private lemma integrable_one_add_norm_neg12_ke :
    Integrable (fun W : Param 3 => (1 + ‖W‖) ^ (-(12 : ℝ))) volume := by
  have h1 : Integrable (fun x : Space 3 => (1 + ‖x‖) ^ (-(8 : ℝ))) volume := by
    have := integrable_rpow_neg_one_add_norm_sq (E := Space 3) (μ := volume) (r := (8 : ℝ)) (by simp; norm_num)
    refine this.mono' ?_ (Eventually.of_forall fun x => ?_)
    · exact ((continuous_const.add continuous_norm).rpow_const
        (fun x => Or.inl (by show (1 : ℝ) + ‖x‖ ≠ 0; linarith [norm_nonneg x]))).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (Real.rpow_nonneg (by linarith [norm_nonneg x]) _)]
      have h1' : 1 + ‖x‖ ^ 2 ≤ (1 + ‖x‖) ^ 2 := by nlinarith [norm_nonneg x]
      have h2' := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < 1 + ‖x‖ ^ 2) h1' (show (-(4 : ℝ)) ≤ 0 by norm_num)
      have heq : (1 + ‖x‖) ^ (-(8 : ℝ)) = ((1 + ‖x‖) ^ 2) ^ (-(4 : ℝ)) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by linarith [norm_nonneg x])]; norm_num
      have hrhs : (1 + ‖x‖ ^ 2) ^ (-(8 : ℝ) / 2) = (1 + ‖x‖ ^ 2) ^ (-(4 : ℝ)) := by norm_num
      rw [heq, hrhs]; exact h2'
  have h2 : Integrable (fun t : ℝ => (1 + ‖t‖) ^ (-(4 : ℝ))) volume := by
    have := integrable_rpow_neg_one_add_norm_sq (E := ℝ) (μ := volume) (r := (4 : ℝ)) (by simp)
    refine this.mono' ?_ (Eventually.of_forall fun t => ?_)
    · exact ((continuous_const.add continuous_norm).rpow_const
        (fun t => Or.inl (by show (1 : ℝ) + ‖t‖ ≠ 0; linarith [norm_nonneg t]))).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (Real.rpow_nonneg (by linarith [norm_nonneg t]) _)]
      have h1' : 1 + ‖t‖ ^ 2 ≤ (1 + ‖t‖) ^ 2 := by nlinarith [norm_nonneg t]
      have h2' := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < 1 + ‖t‖ ^ 2) h1' (show (-(2 : ℝ)) ≤ 0 by norm_num)
      have heq : (1 + ‖t‖) ^ (-(4 : ℝ)) = ((1 + ‖t‖) ^ 2) ^ (-(2 : ℝ)) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by linarith [norm_nonneg t])]; norm_num
      have hrhs : (1 + ‖t‖ ^ 2) ^ (-(4 : ℝ) / 2) = (1 + ‖t‖ ^ 2) ^ (-(2 : ℝ)) := by norm_num
      rw [heq, hrhs]; exact h2'
  refine (h1.mul_prod h2).mono' ?_ (Eventually.of_forall fun W => ?_)
  · exact ((continuous_const.add continuous_norm).rpow_const
      (fun W => Or.inl (by show (1 : ℝ) + ‖W‖ ≠ 0; linarith [norm_nonneg W]))).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (Real.rpow_nonneg (by linarith [norm_nonneg W]) _)]
    have h1' : (1 + ‖W‖) ^ (-(8 : ℝ)) ≤ (1 + ‖W.1‖) ^ (-(8 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by linarith [norm_nonneg W.1]) (by linarith [norm_fst_le W]) (by norm_num)
    have h2' : (1 + ‖W‖) ^ (-(4 : ℝ)) ≤ (1 + ‖W.2‖) ^ (-(4 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by linarith [norm_nonneg W.2]) (by linarith [norm_snd_le W]) (by norm_num)
    have hmul : (1 + ‖W‖) ^ (-(12 : ℝ)) = (1 + ‖W‖) ^ (-(8 : ℝ)) * (1 + ‖W‖) ^ (-(4 : ℝ)) := by
      rw [← Real.rpow_add (by linarith [norm_nonneg W])]; norm_num
    rw [hmul]
    exact mul_le_mul h1' h2' (Real.rpow_nonneg (by linarith [norm_nonneg W]) _)
      (Real.rpow_nonneg (by linarith [norm_nonneg W.1]) _)

private lemma schwartz_iteratedFDeriv_norm_integrable (β : SchwartzMap (Param 3) ℂ) (m : ℕ) :
    Integrable (fun W : Param 3 => ‖iteratedFDeriv ℝ m (fun P => β P) W‖) volume := by
  obtain ⟨C0, hC0⟩ := β.decay' 0 m
  obtain ⟨C12, hC12⟩ := β.decay' 12 m
  let M : ℝ := max 1 (2 ^ (12 : ℕ) * (max 0 C0 + max 0 C12))
  refine (integrable_one_add_norm_neg12_ke.const_mul M).mono'
    ((β.smooth'.continuous_iteratedFDeriv (m := m) (by simp)).norm.aestronglyMeasurable)
    (Eventually.of_forall fun W => ?_)
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  have hpos : 0 < (1 + ‖W‖) ^ 12 := by positivity
  rw [show (1 + ‖W‖) ^ (-(12 : ℝ)) = ((1 + ‖W‖) ^ 12)⁻¹ by
    rw [Real.rpow_neg (by linarith [norm_nonneg W]), ← Real.rpow_natCast]; norm_num]
  rw [← div_eq_mul_inv, le_div_iff₀ hpos]
  have hpow : (1 + ‖W‖) ^ 12 ≤ 2 ^ 12 * (1 + ‖W‖ ^ 12) := by
    rcases le_or_gt ‖W‖ 1 with hle | hgt
    · have h1 : (1 + ‖W‖) ^ 12 ≤ 2 ^ 12 := pow_le_pow_left₀ (by linarith [norm_nonneg W]) (by linarith) 12
      nlinarith [pow_nonneg (norm_nonneg W) 12]
    · have h1 : (1 + ‖W‖) ^ 12 ≤ (2 * ‖W‖) ^ 12 := pow_le_pow_left₀ (by linarith [norm_nonneg W]) (by linarith) 12
      rw [mul_pow] at h1; linarith
  have hb0 : ‖iteratedFDeriv ℝ m (fun P => β P) W‖ ≤ max 0 C0 := by
    have := hC0 W; rw [pow_zero, one_mul] at this; exact this.trans (le_max_right _ _)
  have hb12 : ‖W‖ ^ 12 * ‖iteratedFDeriv ℝ m (fun P => β P) W‖ ≤ max 0 C12 :=
    (hC12 W).trans (le_max_right _ _)
  calc ‖iteratedFDeriv ℝ m (fun P => β P) W‖ * (1 + ‖W‖) ^ 12 ≤
        ‖iteratedFDeriv ℝ m (fun P => β P) W‖ * (2 ^ 12 * (1 + ‖W‖ ^ 12)) :=
      mul_le_mul_of_nonneg_left hpow (norm_nonneg _)
    _ = 2 ^ 12 * (‖iteratedFDeriv ℝ m (fun P => β P) W‖ + ‖W‖ ^ 12 * ‖iteratedFDeriv ℝ m (fun P => β P) W‖) := by ring
    _ ≤ 2 ^ 12 * (max 0 C0 + max 0 C12) := mul_le_mul_of_nonneg_left (add_le_add hb0 hb12) (by positivity)
    _ ≤ M := le_max_right _ _

/-- For any Schwartz `β : SchwartzMap (Param 3) ℂ` and `m ≥ 1`,
`∫ W : Param 3, (iteratedFDeriv ℝ m β W) v = 0` (by translation invariance + differentiation under the integral). -/
private lemma schwartz_integral_iteratedFDeriv_eq_zero (β : SchwartzMap (Param 3) ℂ) (m : ℕ)
    (v : Fin (m + 1) → Param 3) :
    ∫ W : Param 3, (iteratedFDeriv ℝ (m + 1) (fun P => β P) W) v = 0 := by
  let H : Param 3 := v 0
  let v' : Fin m → Param 3 := Fin.tail v
  have hv_eq : v = Fin.cons H v' := (Fin.cons_self_tail v).symm
  let F : ℝ → Param 3 → ℂ := fun t W => (iteratedFDeriv ℝ m (fun P => β P) (W + t • H)) v'
  let F' : ℝ → Param 3 → ℂ := fun t W => (iteratedFDeriv ℝ (m + 1) (fun P => β P) (W + t • H)) v
  have hF_const : ∀ t : ℝ, (∫ W : Param 3, F t W) = ∫ W : Param 3, F 0 W := by
    intro t
    have hmp := (param3_mp_add_right (t • H)).integral_comp (Homeomorph.addRight (t • H)).measurableEmbedding
      (fun Z : Param 3 => (iteratedFDeriv ℝ m (fun P => β P) Z) v')
    simpa [F] using hmp
  -- Uniform integrable bound on `‖F' t W‖` for `t ∈ Ioo (-1) 1`!
  obtain ⟨C0, hC0⟩ := β.decay' 0 (m + 1)
  obtain ⟨C12, hC12⟩ := β.decay' 12 (m + 1)
  let M : ℝ := max 1 (2 ^ (12 : ℕ) * (max 0 C0 + max 0 C12))
  let K_H : ℝ := (1 + ‖H‖) ^ 12 * M * (∏ i, ‖v i‖)
  let bound : Param 3 → ℝ := fun W => K_H * (1 + ‖W‖) ^ (-(12 : ℝ))
  have hbound_int : Integrable bound volume := integrable_one_add_norm_neg12_ke.const_mul K_H
  have hF'_bd : ∀ (W : Param 3) (t : ℝ), t ∈ Set.Ioo (-1 : ℝ) 1 → ‖F' t W‖ ≤ bound W := by
    intro W t ht
    have ht1 : |t| ≤ 1 := abs_le.mpr ⟨ht.1.le, ht.2.le⟩
    dsimp only [F', bound, K_H]
    refine (ContinuousMultilinearMap.le_opNorm _ v).trans ?_
    have hdecay : ‖iteratedFDeriv ℝ (m + 1) (fun P => β P) (W + t • H)‖ ≤ M * (1 + ‖W + t • H‖) ^ (-(12 : ℝ)) := by
      have hpos : 0 < (1 + ‖W + t • H‖) ^ 12 := by positivity
      rw [show (1 + ‖W + t • H‖) ^ (-(12 : ℝ)) = ((1 + ‖W + t • H‖) ^ 12)⁻¹ by
        rw [Real.rpow_neg (by linarith [norm_nonneg (W + t • H)]), ← Real.rpow_natCast]; norm_num]
      rw [← div_eq_mul_inv, le_div_iff₀ hpos]
      have hpow : (1 + ‖W + t • H‖) ^ 12 ≤ 2 ^ 12 * (1 + ‖W + t • H‖ ^ 12) := by
        rcases le_or_gt ‖W + t • H‖ 1 with hle | hgt
        · have h1 : (1 + ‖W + t • H‖) ^ 12 ≤ 2 ^ 12 := pow_le_pow_left₀ (by linarith [norm_nonneg (W + t • H)]) (by linarith) 12
          nlinarith [pow_nonneg (norm_nonneg (W + t • H)) 12]
        · have h1 : (1 + ‖W + t • H‖) ^ 12 ≤ (2 * ‖W + t • H‖) ^ 12 := pow_le_pow_left₀ (by linarith [norm_nonneg (W + t • H)]) (by linarith) 12
          rw [mul_pow] at h1; linarith
      have hb0 : ‖iteratedFDeriv ℝ (m + 1) (fun P => β P) (W + t • H)‖ ≤ max 0 C0 := by
        have := hC0 (W + t • H); rw [pow_zero, one_mul] at this; exact this.trans (le_max_right _ _)
      have hb12 : ‖W + t • H‖ ^ 12 * ‖iteratedFDeriv ℝ (m + 1) (fun P => β P) (W + t • H)‖ ≤ max 0 C12 :=
        (hC12 (W + t • H)).trans (le_max_right _ _)
      calc _ ≤ ‖iteratedFDeriv ℝ (m + 1) (fun P => β P) (W + t • H)‖ * (2 ^ 12 * (1 + ‖W + t • H‖ ^ 12)) :=
            mul_le_mul_of_nonneg_left hpow (norm_nonneg _)
        _ = 2 ^ 12 * (‖iteratedFDeriv ℝ (m + 1) (fun P => β P) (W + t • H)‖ +
              ‖W + t • H‖ ^ 12 * ‖iteratedFDeriv ℝ (m + 1) (fun P => β P) (W + t • H)‖) := by ring
        _ ≤ 2 ^ 12 * (max 0 C0 + max 0 C12) := mul_le_mul_of_nonneg_left (add_le_add hb0 hb12) (by positivity)
        _ ≤ M := le_max_right _ _
    have hpeet : (1 + ‖W + t • H‖) ^ (-(12 : ℝ)) ≤ (1 + ‖H‖) ^ 12 * (1 + ‖W‖) ^ (-(12 : ℝ)) := by
      have htri : 1 + ‖W‖ ≤ (1 + ‖H‖) * (1 + ‖W + t • H‖) := by
        have h1 : ‖W‖ ≤ ‖W + t • H‖ + ‖H‖ := by
          have : W = (W + t • H) - t • H := by abel
          calc ‖W‖ = ‖(W + t • H) - t • H‖ := by rw [← this]
            _ ≤ ‖W + t • H‖ + ‖t • H‖ := norm_sub_le _ _
            _ = ‖W + t • H‖ + |t| * ‖H‖ := by rw [norm_smul, Real.norm_eq_abs]
            _ ≤ ‖W + t • H‖ + 1 * ‖H‖ := add_le_add le_rfl (mul_le_mul_of_nonneg_right ht1 (norm_nonneg H))
            _ = ‖W + t • H‖ + ‖H‖ := by ring
        nlinarith [norm_nonneg W, norm_nonneg H, norm_nonneg (W + t • H)]
      have hpos1 : 0 < 1 + ‖W‖ := by linarith [norm_nonneg W]
      have hpos2 : 0 < 1 + ‖H‖ := by linarith [norm_nonneg H]
      have hrp := Real.rpow_le_rpow_of_nonpos hpos1 htri (by norm_num : (-(12 : ℝ)) ≤ 0)
      rw [Real.mul_rpow hpos2.le (by linarith [norm_nonneg (W + t • H)])] at hrp
      have hinv : (1 + ‖H‖) ^ (-(12 : ℝ)) * (1 + ‖H‖) ^ 12 = 1 := by
        rw [Real.rpow_neg hpos2.le]
        norm_cast
        exact inv_mul_cancel₀ (pow_ne_zero 12 hpos2.ne')
      have hmul := mul_le_mul_of_nonneg_right hrp (pow_nonneg hpos2.le 12)
      calc (1 + ‖W + t • H‖) ^ (-(12 : ℝ)) =
            ((1 + ‖H‖) ^ (-(12 : ℝ)) * (1 + ‖H‖) ^ 12) * (1 + ‖W + t • H‖) ^ (-(12 : ℝ)) := by rw [hinv, one_mul]
        _ = ((1 + ‖H‖) ^ (-(12 : ℝ)) * (1 + ‖W + t • H‖) ^ (-(12 : ℝ))) * (1 + ‖H‖) ^ 12 := by ring
        _ ≤ (1 + ‖W‖) ^ (-(12 : ℝ)) * (1 + ‖H‖) ^ 12 := hmul
        _ = (1 + ‖H‖) ^ 12 * (1 + ‖W‖) ^ (-(12 : ℝ)) := mul_comm _ _
    have hM_nn : 0 ≤ M := le_trans zero_le_one (le_max_left _ _)
    calc ‖iteratedFDeriv ℝ (m + 1) (fun P => β P) (W + t • H)‖ * ∏ i, ‖v i‖ ≤
          (M * ((1 + ‖H‖) ^ 12 * (1 + ‖W‖) ^ (-(12 : ℝ)))) * ∏ i, ‖v i‖ :=
        mul_le_mul_of_nonneg_right (hdecay.trans (mul_le_mul_of_nonneg_left hpeet hM_nn))
          (Finset.prod_nonneg fun _ _ => norm_nonneg _)
      _ = (1 + ‖H‖) ^ 12 * M * (∏ i, ‖v i‖) * (1 + ‖W‖) ^ (-(12 : ℝ)) := by ring
  have hF_meas : ∀ t : ℝ, AEStronglyMeasurable (F t) volume := fun t =>
    ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin m => Param 3) ℂ v').continuous.comp
      ((β.smooth'.continuous_iteratedFDeriv (m := m) (by simp)).comp (continuous_id.add continuous_const))).aestronglyMeasurable
  have hF0_int : Integrable (F 0) volume := by
    refine ((schwartz_iteratedFDeriv_norm_integrable β m).mul_const (∏ i, ‖v' i‖)).mono' (hF_meas 0)
      (Eventually.of_forall fun W => ?_)
    dsimp only [F]; rw [zero_smul, add_zero]
    exact ContinuousMultilinearMap.le_opNorm _ v'
  have hF'_meas : AEStronglyMeasurable (F' 0) volume :=
    ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin (m + 1) => Param 3) ℂ v).continuous.comp
      ((β.smooth'.continuous_iteratedFDeriv (m := m + 1) (by simp)).comp (continuous_id.add continuous_const))).aestronglyMeasurable
  have hF_deriv : ∀ (W : Param 3) (t : ℝ), t ∈ Set.Ioo (-1 : ℝ) 1 → HasDerivAt (fun s => F s W) (F' t W) t := by
    intro W t _
    have hcd : ContDiff ℝ (∞ : WithTop ℕ∞) (iteratedFDeriv ℝ m (fun P => β P)) :=
      β.smooth'.iteratedFDeriv_right (i := m) (by simp)
    have hfd := (hcd.differentiable (by simp) (W + t • H)).hasFDerivAt
    have hline : HasDerivAt (fun s : ℝ => W + s • H) H t := by
      have h1 : HasDerivAt (fun s : ℝ => W + s • H) (0 + (1 : ℝ) • H) t :=
        (hasDerivAt_const t W).fun_add ((hasDerivAt_id t).smul_const H)
      rw [zero_add, one_smul] at h1; exact h1
    have hev := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin m => Param 3) ℂ v').hasFDerivAt
      (x := iteratedFDeriv ℝ m (fun P => β P) (W + t • H))
    have hcomp := (hev.comp (W + t • H) hfd).comp_hasDerivAt t hline
    have heq_val : ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin m => Param 3) ℂ v').comp
        (fderiv ℝ (iteratedFDeriv ℝ m (fun P => β P)) (W + t • H))) H = F' t W := by
      dsimp only [F']; rw [hv_eq]; simp [iteratedFDeriv_succ_eq_comp_left]
    rw [heq_val] at hcomp; exact hcomp
  have hdom := hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Set.Ioo (-1 : ℝ) 1)
    (isOpen_Ioo.mem_nhds ⟨by norm_num, by norm_num⟩)
    (Eventually.of_forall hF_meas) hF0_int hF'_meas
    (Eventually.of_forall hF'_bd) hbound_int (Eventually.of_forall hF_deriv)
  have hd0 : deriv (fun t : ℝ => ∫ W : Param 3, F t W) 0 = 0 := by
    have : (fun t : ℝ => ∫ W : Param 3, F t W) = fun _ => ∫ W : Param 3, F 0 W := funext hF_const
    rw [this, deriv_const]
  have hd_eq := hdom.2.deriv
  rw [hd0] at hd_eq
  simpa [F'] using hd_eq.symm

/-- Tail bound for higher derivatives `m ≥ 1` of `Γ W = ∫ U in E, β (W - U)` both outside `E`
and deep inside `E` (`Metric.ball W R ⊆ E`)! -/
private lemma schwartzConvSet_deriv_tail
    (β : SchwartzMap (Param 3) ℂ)
    (E : Set (Param 3)) (hE_meas : MeasurableSet E)
    (Γ : SchwartzMap (Param 3) ℂ)
    (hΓ_iter : ∀ (m : ℕ) (W : Param 3) (v : Fin m → Param 3),
      (iteratedFDeriv ℝ m (fun P => Γ P) W) v = ∫ U in E, (iteratedFDeriv ℝ m (fun Q => β Q) (W - U)) v)
    (m : ℕ) (hm : 1 ≤ m) (W : Param 3) (R : ℝ) (hball : Metric.ball W R ⊆ E) :
    ‖iteratedFDeriv ℝ m (fun P => Γ P) W‖ ≤
      ∫ Z in {Z : Param 3 | R ≤ ‖Z‖}, ‖iteratedFDeriv ℝ m (fun Q => β Q) Z‖ := by
  have hmeas_tail : MeasurableSet {Z : Param 3 | R ≤ ‖Z‖} :=
    (isClosed_le continuous_const continuous_norm).measurableSet
  refine ContinuousMultilinearMap.opNorm_le_bound
    (setIntegral_nonneg hmeas_tail fun _ _ => norm_nonneg _) fun v => ?_
  rw [hΓ_iter m W v]
  have hint_full : Integrable (fun U : Param 3 => (iteratedFDeriv ℝ m (fun Q => β Q) (W - U)) v) volume := by
    have hnorm := ((param3_mp_sub_left W).integrable_comp_emb (Homeomorph.subLeft W).measurableEmbedding).mpr
      ((schwartz_iteratedFDeriv_norm_integrable β m).mul_const (∏ i, ‖v i‖))
    refine hnorm.mono' ?_ (Eventually.of_forall fun U => ContinuousMultilinearMap.le_opNorm _ v)
    exact ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin m => Param 3) ℂ v).continuous.comp
      ((β.smooth'.continuous_iteratedFDeriv (m := m) (by simp)).comp (continuous_const.sub continuous_id))).aestronglyMeasurable
  have hzero_full : ∫ U : Param 3, (iteratedFDeriv ℝ m (fun Q => β Q) (W - U)) v = 0 := by
    have hmp := (param3_mp_sub_left W).integral_comp (Homeomorph.subLeft W).measurableEmbedding
      (fun Z : Param 3 => (iteratedFDeriv ℝ m (fun Q => β Q) Z) v)
    rw [hmp]
    cases m with
    | zero => omega
    | succ m' => exact schwartz_integral_iteratedFDeriv_eq_zero β m' v
  have hsplit : ∫ U in E, (iteratedFDeriv ℝ m (fun Q => β Q) (W - U)) v =
      -(∫ U in Eᶜ, (iteratedFDeriv ℝ m (fun Q => β Q) (W - U)) v) := by
    have hadd := integral_add_compl hE_meas hint_full
    rw [hzero_full] at hadd
    exact eq_neg_of_add_eq_zero_left hadd
  rw [hsplit, norm_neg]
  have hpre : Eᶜ ⊆ (fun U => W - U) ⁻¹' {Z : Param 3 | R ≤ ‖Z‖} := by
    intro U hU
    show R ≤ ‖W - U‖
    by_contra hlt; push Not at hlt
    exact hU (hball (by rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev]; exact hlt))
  have hsub_norm_int : Integrable (fun U : Param 3 => ‖iteratedFDeriv ℝ m (fun Q => β Q) (W - U)‖) volume :=
    ((param3_mp_sub_left W).integrable_comp_emb (Homeomorph.subLeft W).measurableEmbedding).mpr
      (schwartz_iteratedFDeriv_norm_integrable β m)
  have hcomp := (param3_mp_sub_left W).setIntegral_preimage_emb (Homeomorph.subLeft W).measurableEmbedding
    (fun Z : Param 3 => ‖iteratedFDeriv ℝ m (fun Q => β Q) Z‖) {Z : Param 3 | R ≤ ‖Z‖}
  calc ‖∫ U in Eᶜ, (iteratedFDeriv ℝ m (fun Q => β Q) (W - U)) v‖ ≤
        ∫ U in Eᶜ, ‖(iteratedFDeriv ℝ m (fun Q => β Q) (W - U)) v‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ U in Eᶜ, (‖iteratedFDeriv ℝ m (fun Q => β Q) (W - U)‖ * ∏ i, ‖v i‖) :=
        setIntegral_mono_on hint_full.integrableOn.norm (hsub_norm_int.mul_const _).integrableOn hE_meas.compl
          fun U _ => ContinuousMultilinearMap.le_opNorm _ v
    _ = (∫ U in Eᶜ, ‖iteratedFDeriv ℝ m (fun Q => β Q) (W - U)‖) * ∏ i, ‖v i‖ := integral_mul_const _ _
    _ ≤ (∫ U in (fun U => W - U) ⁻¹' {Z : Param 3 | R ≤ ‖Z‖}, ‖iteratedFDeriv ℝ m (fun Q => β Q) (W - U)‖) * ∏ i, ‖v i‖ :=
        mul_le_mul_of_nonneg_right
          (setIntegral_mono_set hsub_norm_int.integrableOn (Eventually.of_forall fun _ => norm_nonneg _) (Eventually.of_forall hpre))
          (Finset.prod_nonneg fun _ _ => norm_nonneg _)
    _ = (∫ Z in {Z : Param 3 | R ≤ ‖Z‖}, ‖iteratedFDeriv ℝ m (fun Q => β Q) Z‖) * ∏ i, ‖v i‖ := by rw [hcomp]


end S3KernelExt

namespace S3Bridge

private abbrev E4b := WithLp 2 (Space 3 × ℝ)
private def ofE4b : E4b ≃L[ℝ] Param 3 := WithLp.prodContinuousLinearEquiv 2 ℝ (Space 3) ℝ
private def toE4b : Param 3 ≃L[ℝ] E4b := ofE4b.symm

private def fourier1_b (f : ℝ → ℂ) (ρ : ℝ) : ℂ :=
  ∫ t : ℝ, f t * ePhase (-(t * ρ))

private def fourier4_b (f : Param 3 → ℂ) (ξ : Space 3) (τ : ℝ) : ℂ :=
  ∫ z : Param 3, f z * ePhase (-(inner ℝ z.1 ξ + z.2 * τ))

private lemma ePhase_add_b (a b : ℝ) : ePhase (a + b) = ePhase a * ePhase b := by
  unfold ePhase; push_cast; rw [← Complex.exp_add]; congr 1; ring

private lemma ePhase_neg_b (a : ℝ) : ePhase (-a) = star (ePhase a) := by
  unfold ePhase
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1; simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]; push_cast; ring

private lemma norm_ePhase_b (a : ℝ) : ‖ePhase a‖ = 1 := by
  unfold ePhase
  have harg : 2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) = ((2 * Real.pi * a : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]

private lemma continuous_ePhase_b : Continuous ePhase := by
  unfold ePhase
  exact Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)

/-! ### Part 1: Cap Packing & Bounded Overlap in `Space 3` (`#Θ ≤ 25 D²`, overlap `≤ 216`) -/

private lemma cap_overlap_le_216 {D : ℝ} (hD : 10 ≤ D) {Θ : Finset (Space 3)}
    (hΘ : IsMaximalSeparated (1 / D) Θ) (u : Space 3) :
    (Θ.filter (fun θ => ‖u - θ‖ ≤ 5 / (2 * D))).card ≤ 216 := by
  let r : ℝ := 1 / (2 * D)
  have hr_pos : 0 < r := by dsimp only [r]; positivity
  let S := Θ.filter (fun θ => ‖u - θ‖ ≤ 5 / (2 * D))
  have hdisj : Set.PairwiseDisjoint (S : Set (Space 3)) (fun θ => Metric.ball θ r) := by
    intro θ₁ h1 θ₂ h2 hne
    rw [Function.onFun, Set.disjoint_left]
    intro x hx1 hx2
    have hsep := hΘ.2.1 _ (Finset.mem_filter.mp h1).1 _ (Finset.mem_filter.mp h2).1 hne
    rw [Metric.mem_ball, dist_eq_norm] at hx1 hx2
    have htri : ‖θ₁ - θ₂‖ ≤ ‖x - θ₁‖ + ‖x - θ₂‖ := by
      have : θ₁ - θ₂ = -(x - θ₁) + (x - θ₂) := by abel
      calc ‖θ₁ - θ₂‖ = ‖-(x - θ₁) + (x - θ₂)‖ := by rw [← this]
        _ ≤ ‖-(x - θ₁)‖ + ‖x - θ₂‖ := norm_add_le _ _
        _ = ‖x - θ₁‖ + ‖x - θ₂‖ := by rw [norm_neg]
    have h2r : 2 * r = 1 / D := by dsimp only [r]; field_simp [show D ≠ 0 by linarith]
    linarith
  have hsub : (⋃ θ ∈ S, Metric.ball θ r) ⊆ Metric.ball u (6 * r) := by
    intro x hx
    simp only [Set.mem_iUnion] at hx
    rcases hx with ⟨θ, hθ, hxθ⟩
    rw [Metric.mem_ball, dist_eq_norm] at hxθ ⊢
    have huθ : ‖u - θ‖ ≤ 5 * r := by
      have h5 := (Finset.mem_filter.mp hθ).2
      have : 5 / (2 * D) = 5 * r := by dsimp only [r]; ring
      linarith
    have : x - u = (x - θ) - (u - θ) := by abel
    calc ‖x - u‖ = ‖(x - θ) - (u - θ)‖ := by rw [← this]
      _ ≤ ‖x - θ‖ + ‖u - θ‖ := norm_sub_le _ _
      _ < r + 5 * r := add_lt_add_of_lt_of_le hxθ huθ
      _ = 6 * r := by ring
  have hmeas_le : ∑ θ ∈ S, (volume : Measure (Space 3)) (Metric.ball θ r) ≤
      (volume : Measure (Space 3)) (Metric.ball u (6 * r)) := by
    rw [← MeasureTheory.measure_biUnion_finset hdisj (fun _ _ => measurableSet_ball)]
    exact measure_mono hsub
  have hball_eq : ∀ (x : Space 3) (ρ : ℝ), 0 ≤ ρ →
      (volume : Measure (Space 3)) (Metric.ball x ρ) =
        ENNReal.ofReal ρ ^ 3 * (volume : Measure (Space 3)) (Metric.ball (0 : Space 3) 1) := by
    intro x ρ hρ
    rw [Measure.addHaar_ball volume x (by linarith : 0 ≤ ρ), ENNReal.ofReal_pow hρ]
    simp [finrank_euclideanSpace_fin]
  have hball_pos : 0 < (volume : Measure (Space 3)) (Metric.ball (0 : Space 3) 1) :=
    Metric.measure_ball_pos volume 0 zero_lt_one
  have hball_lt_top : (volume : Measure (Space 3)) (Metric.ball (0 : Space 3) 1) < ⊤ :=
    measure_ball_lt_top
  have hV0_ne0 : (volume : Measure (Space 3)) (Metric.ball (0 : Space 3) 1) ≠ 0 := hball_pos.ne'
  have hV0_netop : (volume : Measure (Space 3)) (Metric.ball (0 : Space 3) 1) ≠ ⊤ := hball_lt_top.ne
  simp_rw [hball_eq _ r hr_pos.le, Finset.sum_const, nsmul_eq_mul] at hmeas_le
  rw [hball_eq u (6 * r) (by positivity)] at hmeas_le
  have h6 : ENNReal.ofReal (6 * r) ^ 3 = (216 : ℝ≥0∞) * ENNReal.ofReal r ^ 3 := by
    rw [ENNReal.ofReal_mul (by norm_num), mul_pow]
    have : ENNReal.ofReal 6 ^ 3 = (216 : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_pow (by norm_num)]; norm_num
    rw [this]
  rw [h6] at hmeas_le
  have hr3_ne0 : ENNReal.ofReal r ^ 3 ≠ 0 := pow_ne_zero 3 (by rw [ne_eq, ENNReal.ofReal_eq_zero]; linarith)
  have hr3_netop : ENNReal.ofReal r ^ 3 ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  have hcomb : (S.card : ℝ≥0∞) * (ENNReal.ofReal r ^ 3 * (volume : Measure (Space 3)) (Metric.ball (0 : Space 3) 1)) ≤
      (216 : ℝ≥0∞) * (ENNReal.ofReal r ^ 3 * (volume : Measure (Space 3)) (Metric.ball (0 : Space 3) 1)) := by
    simpa [mul_assoc] using hmeas_le
  have hle_enn : (S.card : ℝ≥0∞) ≤ (216 : ℝ≥0∞) :=
    (ENNReal.mul_le_mul_iff_left (mul_ne_zero hr3_ne0 hV0_ne0)
      (ENNReal.mul_ne_top hr3_netop hV0_netop)).mp hcomb
  exact_mod_cast hle_enn

private lemma cap_card_le_25_mul_D_sq {D : ℝ} (hD : 10 ≤ D) {Θ : Finset (Space 3)}
    (hΘ : IsMaximalSeparated (1 / D) Θ) :
    (Θ.card : ℝ) ≤ 25 * D ^ 2 := by
  let r : ℝ := 1 / (2 * D)
  have hr_pos : 0 < r := by dsimp only [r]; positivity
  have hr_le : r ≤ 1 / 20 := by
    dsimp only [r]
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  have hdisj : Set.PairwiseDisjoint (Θ : Set (Space 3)) (fun θ => Metric.ball θ r) := by
    intro θ₁ h1 θ₂ h2 hne
    rw [Function.onFun, Set.disjoint_left]
    intro x hx1 hx2
    have hsep := hΘ.2.1 _ h1 _ h2 hne
    rw [Metric.mem_ball, dist_eq_norm] at hx1 hx2
    have htri : ‖θ₁ - θ₂‖ ≤ ‖x - θ₁‖ + ‖x - θ₂‖ := by
      have : θ₁ - θ₂ = -(x - θ₁) + (x - θ₂) := by abel
      calc ‖θ₁ - θ₂‖ = ‖-(x - θ₁) + (x - θ₂)‖ := by rw [← this]
        _ ≤ ‖-(x - θ₁)‖ + ‖x - θ₂‖ := norm_add_le _ _
        _ = ‖x - θ₁‖ + ‖x - θ₂‖ := by rw [norm_neg]
    have h2r : 2 * r = 1 / D := by dsimp only [r]; field_simp [show D ≠ 0 by linarith]
    linarith
  have hsub : (⋃ θ ∈ Θ, Metric.ball θ r) ⊆ Metric.ball (0 : Space 3) (1 + r) \ Metric.ball (0 : Space 3) (1 - r) := by
    intro x hx
    simp only [Set.mem_iUnion] at hx
    rcases hx with ⟨θ, hθ, hxθ⟩
    have hθ_norm : ‖θ‖ = 1 := by
      have hm := hΘ.1 θ hθ
      rwa [unitSphere, Metric.mem_sphere, dist_zero_right] at hm
    rw [Metric.mem_ball, dist_eq_norm] at hxθ
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_ball, dist_zero_right]
      have : x = θ + (x - θ) := by abel
      calc ‖x‖ = ‖θ + (x - θ)‖ := by rw [← this]
        _ ≤ ‖θ‖ + ‖x - θ‖ := norm_add_le _ _
        _ < 1 + r := by linarith
    · rw [Metric.mem_ball, dist_zero_right, not_lt]
      have : θ = x - (x - θ) := by abel
      have h1 : 1 ≤ ‖x‖ + ‖x - θ‖ := by
        calc (1 : ℝ) = ‖θ‖ := hθ_norm.symm
          _ = ‖x - (x - θ)‖ := by rw [← this]
          _ ≤ ‖x‖ + ‖x - θ‖ := norm_sub_le _ _
      linarith
  have hmeas_le : ∑ θ ∈ Θ, (volume : Measure (Space 3)) (Metric.ball θ r) ≤
      (volume : Measure (Space 3)) (Metric.ball (0 : Space 3) (1 + r) \ Metric.ball (0 : Space 3) (1 - r)) := by
    rw [← MeasureTheory.measure_biUnion_finset hdisj (fun _ _ => measurableSet_ball)]
    exact measure_mono hsub
  have hball_eq : ∀ (x : Space 3) (ρ : ℝ), 0 ≤ ρ →
      (volume : Measure (Space 3)) (Metric.ball x ρ) =
        ENNReal.ofReal ρ ^ 3 * (volume : Measure (Space 3)) (Metric.ball (0 : Space 3) 1) := by
    intro x ρ hρ
    rw [Measure.addHaar_ball volume x hρ, ENNReal.ofReal_pow hρ]
    simp [finrank_euclideanSpace_fin]
  have hsub_ball : Metric.ball (0 : Space 3) (1 - r) ⊆ Metric.ball (0 : Space 3) (1 + r) :=
    Metric.ball_subset_ball (by linarith)
  have hdiff_meas : (volume : Measure (Space 3)) (Metric.ball (0 : Space 3) (1 + r) \ Metric.ball (0 : Space 3) (1 - r)) =
      ENNReal.ofReal ((1 + r) ^ 3 - (1 - r) ^ 3) * (volume : Measure (Space 3)) (Metric.ball (0 : Space 3) 1) := by
    rw [measure_diff hsub_ball measurableSet_ball.nullMeasurableSet measure_ball_lt_top.ne,
      hball_eq 0 (1 + r) (by linarith), hball_eq 0 (1 - r) (by linarith),
      ← ENNReal.sub_mul (fun _ _ => measure_ball_lt_top.ne),
      ← ENNReal.ofReal_pow (by linarith), ← ENNReal.ofReal_pow (by linarith),
      ← ENNReal.ofReal_sub _ (pow_nonneg (by linarith) 3)]
  rw [hdiff_meas] at hmeas_le
  simp_rw [hball_eq _ r hr_pos.le, Finset.sum_const, nsmul_eq_mul] at hmeas_le
  have hV0_ne0 : (volume : Measure (Space 3)) (Metric.ball (0 : Space 3) 1) ≠ 0 :=
    (Metric.measure_ball_pos volume 0 zero_lt_one).ne'
  have hV0_netop : (volume : Measure (Space 3)) (Metric.ball (0 : Space 3) 1) ≠ ⊤ :=
    measure_ball_lt_top.ne
  have hle_enn : (Θ.card : ℝ≥0∞) * ENNReal.ofReal r ^ 3 ≤ ENNReal.ofReal ((1 + r) ^ 3 - (1 - r) ^ 3) := by
    have h1 : ((Θ.card : ℝ≥0∞) * ENNReal.ofReal r ^ 3) *
        (volume : Measure (Space 3)) (Metric.ball (0 : Space 3) 1) ≤
        ENNReal.ofReal ((1 + r) ^ 3 - (1 - r) ^ 3) *
        (volume : Measure (Space 3)) (Metric.ball (0 : Space 3) 1) := by
      simpa [mul_assoc] using hmeas_le
    exact (ENNReal.mul_le_mul_iff_left hV0_ne0 hV0_netop).mp h1
  have hle_real : (Θ.card : ℝ) * r ^ 3 ≤ (1 + r) ^ 3 - (1 - r) ^ 3 := by
    have hcast : ENNReal.ofReal ((Θ.card : ℝ) * r ^ 3) ≤ ENNReal.ofReal ((1 + r) ^ 3 - (1 - r) ^ 3) := by
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, ENNReal.ofReal_pow hr_pos.le]
      exact hle_enn
    have hdiff_nn : 0 ≤ (1 + r) ^ 3 - (1 - r) ^ 3 := by
      have : (1 + r) ^ 3 - (1 - r) ^ 3 = 6 * r + 2 * r ^ 3 := by ring
      rw [this]; positivity
    exact (ENNReal.ofReal_le_ofReal_iff hdiff_nn).mp hcast
  have hexp : (1 + r) ^ 3 - (1 - r) ^ 3 = 6 * r + 2 * r ^ 3 := by ring
  rw [hexp] at hle_real
  have hdiv : (Θ.card : ℝ) ≤ (6 * r + 2 * r ^ 3) / r ^ 3 := (le_div_iff₀ (pow_pos hr_pos 3)).mpr hle_real
  have hr_eq : (6 * r + 2 * r ^ 3) / r ^ 3 = 24 * D ^ 2 + 2 := by
    dsimp only [r]; field_simp [show D ≠ 0 by linarith]; ring
  rw [hr_eq] at hdiv
  nlinarith [hD]

/-! ### Part 2: Elementary 1D Plancherel Identity for `φ_L2 *_t g` -/

private lemma fourier1_inv_eq_b (φ : SchwartzMap ℝ ℂ) (s : ℝ) :
    φ s = ∫ ρ : ℝ, fourier1_b (fun t => φ t) ρ * ePhase (s * ρ) := by
  have h1 : φ s = (𝓕⁻ (𝓕 φ) : SchwartzMap ℝ ℂ) s := by rw [fourierInv_fourier_eq]
  rw [h1, SchwartzMap.fourierInv_coe, Real.fourierInv_eq]
  refine integral_congr_ae (Eventually.of_forall fun ρ => ?_)
  dsimp only
  have hft : (𝓕 φ : SchwartzMap ℝ ℂ) ρ = fourier1_b (fun t => φ t) ρ := by
    rw [SchwartzMap.fourier_coe, Real.fourier_eq]
    unfold fourier1_b
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    dsimp only
    rw [Circle.smul_def, smul_eq_mul, Real.fourierChar_apply, mul_comm, RCLike.inner_apply, conj_trivial]
    unfold ePhase; congr 1; congr 1; push_cast; ring
  rw [hft, Circle.smul_def, smul_eq_mul, Real.fourierChar_apply, mul_comm, RCLike.inner_apply, conj_trivial]
  unfold ePhase; congr 1; congr 1; push_cast; ring

private lemma fourier1_integrable_b (φ : SchwartzMap ℝ ℂ) :
    Integrable (fun ρ : ℝ => fourier1_b (fun t => φ t) ρ) volume := by
  have hft : (fun ρ : ℝ => fourier1_b (fun t => φ t) ρ) = fun ρ => (𝓕 φ : SchwartzMap ℝ ℂ) ρ := by
    funext ρ
    rw [SchwartzMap.fourier_coe, Real.fourier_eq]
    unfold fourier1_b
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    dsimp only
    rw [Circle.smul_def, smul_eq_mul, Real.fourierChar_apply, mul_comm, RCLike.inner_apply, conj_trivial]
    unfold ePhase; congr 1; congr 1; push_cast; ring
  rw [hft]; exact (𝓕 φ).integrable

/-- Elementary 1D Plancherel identity for convolved compactly supported continuous functions
`u_j(t) = ∫ y, φ (t - y) * g_j y`:
`∫ t, u_1 (t - s_1) * star (u_2 (t - s_2)) =
  ∫ ρ, (fourier1 φ ρ * fourier1 g_1 ρ) * star (fourier1 φ ρ * fourier1 g_2 ρ) * ePhase ((s_2 - s_1) * ρ)`. -/
private lemma plancherel_conv_1d
    (φ : SchwartzMap ℝ ℂ)
    (g₁ g₂ : ℝ → ℂ)
    (hg₁_cont : Continuous g₁) (hg₁_cs : HasCompactSupport g₁)
    (hg₂_cont : Continuous g₂) (hg₂_cs : HasCompactSupport g₂)
    (s₁ s₂ : ℝ) :
    (∫ t : ℝ, (∫ y : ℝ, φ (t - s₁ - y) * g₁ y) * star (∫ y : ℝ, φ (t - s₂ - y) * g₂ y)) =
      ∫ ρ : ℝ, (fourier1_b (fun t => φ t) ρ * fourier1_b g₁ ρ) *
        star (fourier1_b (fun t => φ t) ρ * fourier1_b g₂ ρ) * ePhase ((s₂ - s₁) * ρ) := by
  have hg₁_int : Integrable g₁ volume := hg₁_cont.integrable_of_hasCompactSupport hg₁_cs
  have hg₂_int : Integrable g₂ volume := hg₂_cont.integrable_of_hasCompactSupport hg₂_cs
  have hφ_int : Integrable (fun t : ℝ => φ t) volume := φ.integrable
  have hφhat_int : Integrable (fun ρ : ℝ => fourier1_b (fun t => φ t) ρ) volume := fourier1_integrable_b φ
  -- Represent `u_1 (t - s_1)` via `fourier1_inv_eq_b`
  have hu1_eq : ∀ t : ℝ, (∫ y : ℝ, φ (t - s₁ - y) * g₁ y) =
      ∫ ρ : ℝ, fourier1_b (fun s => φ s) ρ * fourier1_b g₁ ρ * ePhase ((t - s₁) * ρ) := by
    intro t
    have hprod_int : Integrable (fun p : ℝ × ℝ =>
        fourier1_b (fun s => φ s) p.2 * ePhase ((t - s₁ - p.1) * p.2) * g₁ p.1) (volume.prod volume) := by
      refine (hg₁_int.norm.mul_prod hφhat_int.norm).mono' ?_ (Eventually.of_forall fun p => ?_)
      · exact (((((𝓕 φ).continuous.comp continuous_snd).congr (fun p => by
          change (𝓕 φ : SchwartzMap ℝ ℂ) p.2 = fourier1_b (fun s => φ s) p.2
          rw [SchwartzMap.fourier_coe, Real.fourier_eq]; unfold fourier1_b
          refine integral_congr_ae (Eventually.of_forall fun s => ?_)
          dsimp only; rw [Circle.smul_def, smul_eq_mul, Real.fourierChar_apply, mul_comm,
            RCLike.inner_apply, conj_trivial]; unfold ePhase; congr 1; congr 1; push_cast; ring)).mul
          (continuous_ePhase_b.comp ((continuous_const.sub continuous_fst).mul continuous_snd))).mul
          (hg₁_cont.comp continuous_fst)).aestronglyMeasurable
      · rw [norm_mul, norm_mul, norm_ePhase_b, mul_one, mul_comm]
    have hsub : (fun y : ℝ => φ (t - s₁ - y) * g₁ y) =
        fun y => ∫ ρ : ℝ, fourier1_b (fun s => φ s) ρ * ePhase ((t - s₁ - y) * ρ) * g₁ y := by
      funext y; rw [fourier1_inv_eq_b φ (t - s₁ - y), ← integral_mul_const]
    rw [hsub, integral_integral_swap hprod_int]
    refine integral_congr_ae (Eventually.of_forall fun ρ => ?_)
    dsimp only
    have hmul_out : (∫ y : ℝ, fourier1_b (fun s => φ s) ρ * ePhase ((t - s₁ - y) * ρ) * g₁ y) =
        ∫ y : ℝ, (fourier1_b (fun s => φ s) ρ * ePhase ((t - s₁) * ρ)) * (g₁ y * ePhase (-(y * ρ))) := by
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      dsimp only
      have harg : (t - s₁ - y) * ρ = (t - s₁) * ρ + -(y * ρ) := by ring
      rw [harg, ePhase_add_b]; ring
    rw [hmul_out, integral_const_mul]
    dsimp only [fourier1_b]; ring
  -- Integrability of `u_2 (t - s_2)` and its Fourier transform
  have hu2_prod_int : Integrable (fun p : ℝ × ℝ => φ (p.1 - s₂ - p.2) * g₂ p.2) (volume.prod volume) := by
    have h1 : Integrable (fun p : ℝ × ℝ => ‖φ (p.1 - s₂ - p.2)‖ * ‖g₂ p.2‖) (volume.prod volume) := by
      rw [integrable_prod_iff']
      · refine ⟨Eventually.of_forall fun y => ?_, ?_⟩
        · have hshift : Integrable (fun t : ℝ => ‖φ (t + -(s₂ + y))‖) volume :=
            ((measurePreserving_add_right (volume : Measure ℝ) (-(s₂ + y))).integrable_comp_emb
              (Homeomorph.addRight (-(s₂ + y))).measurableEmbedding).mpr hφ_int.norm
          have hshift2 : Integrable (fun t : ℝ => ‖φ (t - s₂ - y)‖) volume :=
            hshift.congr (Eventually.of_forall fun t => by congr 2; ring)
          exact hshift2.mul_const ‖g₂ y‖
        · have hval : ∀ y : ℝ, ∫ t : ℝ, ‖‖φ (t - s₂ - y)‖ * ‖g₂ y‖‖ = (∫ s : ℝ, ‖φ s‖) * ‖g₂ y‖ := by
            intro y
            have hnn : ∀ t : ℝ, ‖‖φ (t - s₂ - y)‖ * ‖g₂ y‖‖ = ‖φ (t - s₂ - y)‖ * ‖g₂ y‖ :=
              fun t => Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))
            simp_rw [hnn, integral_mul_const]
            have hmp := (measurePreserving_add_right (volume : Measure ℝ) (-(s₂ + y))).integral_comp
              (Homeomorph.addRight (-(s₂ + y))).measurableEmbedding (fun s : ℝ => ‖φ s‖)
            have heq : (fun t : ℝ => ‖φ (t + -(s₂ + y))‖) = fun t => ‖φ (t - s₂ - y)‖ := by
              funext t; ring_nf
            rw [heq] at hmp; rw [hmp]
          simp_rw [hval]
          exact hg₂_int.norm.const_mul _
      · exact ((φ.continuous.comp ((continuous_fst.sub continuous_const).sub continuous_snd)).norm.mul
          (hg₂_cont.comp continuous_snd).norm).aestronglyMeasurable
    refine h1.mono' ?_ (Eventually.of_forall fun p => by rw [norm_mul])
    exact ((φ.continuous.comp ((continuous_fst.sub continuous_const).sub continuous_snd)).mul
      (hg₂_cont.comp continuous_snd)).aestronglyMeasurable
  have hu2_int : Integrable (fun t : ℝ => ∫ y : ℝ, φ (t - s₂ - y) * g₂ y) volume :=
    hu2_prod_int.integral_prod_left
  have hu2_ft : ∀ ρ : ℝ, (∫ t : ℝ, (∫ y : ℝ, φ (t - s₂ - y) * g₂ y) * ePhase (-(t * ρ))) =
      fourier1_b (fun s => φ s) ρ * fourier1_b g₂ ρ * ePhase (-(s₂ * ρ)) := by
    intro ρ
    have hprod2 : Integrable (fun p : ℝ × ℝ => φ (p.1 - s₂ - p.2) * g₂ p.2 * ePhase (-(p.1 * ρ))) (volume.prod volume) :=
      hu2_prod_int.norm.mono'
        (((φ.continuous.comp ((continuous_fst.sub continuous_const).sub continuous_snd)).mul
          (hg₂_cont.comp continuous_snd)).mul
          (continuous_ePhase_b.comp (continuous_fst.mul continuous_const).neg)).aestronglyMeasurable
        (Eventually.of_forall fun p => by rw [norm_mul, norm_ePhase_b, mul_one])
    have hpull : (fun t : ℝ => (∫ y : ℝ, φ (t - s₂ - y) * g₂ y) * ePhase (-(t * ρ))) =
        fun t => ∫ y : ℝ, φ (t - s₂ - y) * g₂ y * ePhase (-(t * ρ)) :=
      funext fun t => (integral_mul_const _ _).symm
    rw [hpull, integral_integral_swap hprod2]
    have hinner : ∀ y : ℝ, (∫ t : ℝ, φ (t - s₂ - y) * g₂ y * ePhase (-(t * ρ))) =
        (fourier1_b (fun s => φ s) ρ * ePhase (-(s₂ * ρ))) * (g₂ y * ePhase (-(y * ρ))) := by
      intro y
      have hmp := (measurePreserving_add_right (volume : Measure ℝ) (s₂ + y)).integral_comp
        (Homeomorph.addRight (s₂ + y)).measurableEmbedding
        (fun t : ℝ => φ (t - s₂ - y) * g₂ y * ePhase (-(t * ρ)))
      rw [← hmp]
      have hrew : (fun t : ℝ => φ (t + (s₂ + y) - s₂ - y) * g₂ y * ePhase (-((t + (s₂ + y)) * ρ))) =
          fun t => (g₂ y * ePhase (-(s₂ * ρ)) * ePhase (-(y * ρ))) * (φ t * ePhase (-(t * ρ))) := by
        funext t
        have h1 : t + (s₂ + y) - s₂ - y = t := by ring
        have h2 : -((t + (s₂ + y)) * ρ) = -(t * ρ) + (-(s₂ * ρ) + -(y * ρ)) := by ring
        rw [h1, h2, ePhase_add_b, ePhase_add_b]; ring
      rw [hrew, integral_const_mul]
      dsimp only [fourier1_b]; ring
    simp_rw [hinner]
    rw [integral_const_mul]
    dsimp only [fourier1_b]; ring
  -- Final Fubini swap between `t` and `ρ`
  have hg₁_ft_bd : ∀ ρ : ℝ, ‖fourier1_b g₁ ρ‖ ≤ ∫ y : ℝ, ‖g₁ y‖ := fun ρ =>
    (norm_integral_le_integral_norm _).trans (le_of_eq (integral_congr_ae (Eventually.of_forall fun y => by
      dsimp only; rw [norm_mul, norm_ePhase_b, mul_one])))
  have hu1_hat_int : Integrable (fun ρ : ℝ => fourier1_b (fun s => φ s) ρ * fourier1_b g₁ ρ) volume := by
    refine (hφhat_int.norm.mul_const (∫ y : ℝ, ‖g₁ y‖)).mono' ?_ (Eventually.of_forall fun ρ => ?_)
    · have hcont1 : Continuous (fun ρ : ℝ => fourier1_b (fun s => φ s) ρ) :=
        (𝓕 φ).continuous.congr fun ρ => by
          rw [SchwartzMap.fourier_coe, Real.fourier_eq]; unfold fourier1_b
          refine integral_congr_ae (Eventually.of_forall fun s => ?_)
          dsimp only; rw [Circle.smul_def, smul_eq_mul, Real.fourierChar_apply, mul_comm,
            RCLike.inner_apply, conj_trivial]; unfold ePhase; congr 1; congr 1; push_cast; ring
      have hcont2 : Continuous (fun ρ : ℝ => fourier1_b g₁ ρ) := by
        refine continuous_of_dominated (bound := fun y => ‖g₁ y‖)
          (fun ρ => (hg₁_cont.mul (continuous_ePhase_b.comp (continuous_id.mul continuous_const).neg)).aestronglyMeasurable)
          (fun ρ => Eventually.of_forall fun y => by rw [norm_mul, norm_ePhase_b, mul_one])
          hg₁_int.norm
          (Eventually.of_forall fun y => continuous_const.mul
            (continuous_ePhase_b.comp (continuous_const.mul continuous_id).neg))
      exact (hcont1.mul hcont2).aestronglyMeasurable
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hg₁_ft_bd ρ) (norm_nonneg _)
  have hswap_int : Integrable (fun p : ℝ × ℝ =>
      fourier1_b (fun s => φ s) p.2 * fourier1_b g₁ p.2 * ePhase ((p.1 - s₁) * p.2) *
        star (∫ y : ℝ, φ (p.1 - s₂ - y) * g₂ y)) (volume.prod volume) := by
    refine (hu2_int.norm.mul_prod hu1_hat_int.norm).mono' ?_ (Eventually.of_forall fun p => ?_)
    · have hmeas_u2 : AEStronglyMeasurable (fun t : ℝ => star (∫ y : ℝ, φ (t - s₂ - y) * g₂ y)) volume :=
        hu2_int.aestronglyMeasurable.star
      exact (((hu1_hat_int.aestronglyMeasurable.comp_snd).mul
        (continuous_ePhase_b.comp ((continuous_fst.sub continuous_const).mul continuous_snd)).aestronglyMeasurable).mul
        hmeas_u2.comp_fst)
    · rw [norm_mul, norm_mul, norm_ePhase_b, mul_one, norm_star, mul_comm]
  simp_rw [hu1_eq]
  have hpull_star : (fun t : ℝ => (∫ ρ : ℝ, fourier1_b (fun s => φ s) ρ * fourier1_b g₁ ρ * ePhase ((t - s₁) * ρ)) *
      star (∫ y : ℝ, φ (t - s₂ - y) * g₂ y)) =
      fun t => ∫ ρ : ℝ, fourier1_b (fun s => φ s) ρ * fourier1_b g₁ ρ * ePhase ((t - s₁) * ρ) *
        star (∫ y : ℝ, φ (t - s₂ - y) * g₂ y) :=
    funext fun t => (integral_mul_const _ _).symm
  rw [hpull_star, integral_integral_swap hswap_int]
  refine integral_congr_ae (Eventually.of_forall fun ρ => ?_)
  dsimp only
  have hsplit_t : (∫ t : ℝ, fourier1_b (fun s => φ s) ρ * fourier1_b g₁ ρ * ePhase ((t - s₁) * ρ) *
        star (∫ y : ℝ, φ (t - s₂ - y) * g₂ y)) =
      (fourier1_b (fun s => φ s) ρ * fourier1_b g₁ ρ * ePhase (-(s₁ * ρ))) *
        ∫ t : ℝ, star ((∫ y : ℝ, φ (t - s₂ - y) * g₂ y) * ePhase (-(t * ρ))) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    dsimp only
    rw [star_mul, ← ePhase_neg_b, neg_neg]
    have harg : (t - s₁) * ρ = -(s₁ * ρ) + t * ρ := by ring
    rw [harg, ePhase_add_b]; ring
  rw [hsplit_t]
  have hconj_int : (∫ t : ℝ, star ((∫ y : ℝ, φ (t - s₂ - y) * g₂ y) * ePhase (-(t * ρ)))) =
      star (∫ t : ℝ, (∫ y : ℝ, φ (t - s₂ - y) * g₂ y) * ePhase (-(t * ρ))) := by
    simpa only [Complex.star_def] using
      integral_conj (f := fun t : ℝ => (∫ y : ℝ, φ (t - s₂ - y) * g₂ y) * ePhase (-(t * ρ)))
  rw [hconj_int, hu2_ft ρ, star_mul, ← ePhase_neg_b, neg_neg]
  have harg : (s₂ - s₁) * ρ = -(s₁ * ρ) + s₂ * ρ := by ring
  rw [harg, ePhase_add_b]; ring


end S3Bridge

namespace S3Step1

private def fourier1_s1 (f : ℝ → ℂ) (ρ : ℝ) : ℂ :=
  ∫ t : ℝ, f t * ePhase (-(t * ρ))

private lemma ePhase_add_s1 (a b : ℝ) : ePhase (a + b) = ePhase a * ePhase b := by
  unfold ePhase; push_cast; rw [← Complex.exp_add]; congr 1; ring

private lemma norm_ePhase_s1 (a : ℝ) : ‖ePhase a‖ = 1 := by
  unfold ePhase
  have harg : 2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) = ((2 * Real.pi * a : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]

private lemma continuous_ePhase_s1 : Continuous ePhase := by
  unfold ePhase
  exact Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)

private lemma fourier1_inv_eq_s1 (φ : SchwartzMap ℝ ℂ) (s : ℝ) :
    φ s = ∫ ρ : ℝ, fourier1_s1 (fun t => φ t) ρ * ePhase (s * ρ) := by
  have h1 : φ s = (𝓕⁻ (𝓕 φ) : SchwartzMap ℝ ℂ) s := by rw [fourierInv_fourier_eq]
  rw [h1, SchwartzMap.fourierInv_coe, Real.fourierInv_eq]
  refine integral_congr_ae (Eventually.of_forall fun ρ => ?_)
  dsimp only
  have hft : (𝓕 φ : SchwartzMap ℝ ℂ) ρ = fourier1_s1 (fun t => φ t) ρ := by
    rw [SchwartzMap.fourier_coe, Real.fourier_eq]
    unfold fourier1_s1
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    dsimp only
    rw [Circle.smul_def, smul_eq_mul, Real.fourierChar_apply, mul_comm, RCLike.inner_apply, conj_trivial]
    unfold ePhase; congr 1; congr 1; push_cast; ring
  rw [hft, Circle.smul_def, smul_eq_mul, Real.fourierChar_apply, mul_comm, RCLike.inner_apply, conj_trivial]
  unfold ePhase; congr 1; congr 1; push_cast; ring

/-! ### Part 1: 1D Decay Integrability & Peetre Convolution Bound -/

private lemma integrable_one_add_abs_neg12 :
    Integrable (fun t : ℝ => (1 + |t|) ^ (-(12 : ℝ))) volume := by
  have hbase := integrable_rpow_neg_one_add_norm_sq (E := ℝ) (μ := volume) (r := (12 : ℝ)) (by simp)
  refine hbase.mono' ?_ (Eventually.of_forall fun t => ?_)
  · exact ((continuous_const.add continuous_abs).rpow_const
      (fun t => Or.inl (by show (1 : ℝ) + |t| ≠ 0; linarith [abs_nonneg t]))).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (Real.rpow_nonneg (by linarith [abs_nonneg t]) _)]
    have h1 : 1 + ‖t‖ ^ 2 ≤ (1 + |t|) ^ 2 := by rw [Real.norm_eq_abs]; nlinarith [abs_nonneg t]
    have hpos : 0 < 1 + ‖t‖ ^ 2 := by positivity
    have h2 := Real.rpow_le_rpow_of_nonpos hpos h1 (show (-(6 : ℝ)) ≤ 0 by norm_num)
    have heq1 : (1 + |t|) ^ (-(12 : ℝ)) = ((1 + |t|) ^ 2) ^ (-(6 : ℝ)) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by linarith [abs_nonneg t])]; norm_num
    have heq2 : (1 + ‖t‖ ^ 2) ^ (-(12 : ℝ) / 2) = (1 + ‖t‖ ^ 2) ^ (-(6 : ℝ)) := by norm_num
    rw [heq1, heq2]; exact h2

private lemma integral_one_add_abs_neg12_le :
    ∃ C_peet : ℝ, 0 < C_peet ∧
      ∀ n s : ℝ,
        ∫ t : ℝ, (1 + |n - t|) ^ (-(12 : ℝ)) * (1 + |t - s|) ^ (-(12 : ℝ)) ≤
          C_peet * (1 + |n - s|) ^ (-(12 : ℝ)) := by
  let I0 : ℝ := ∫ t : ℝ, (1 + |t|) ^ (-(12 : ℝ))
  have hI0_nn : 0 ≤ I0 := integral_nonneg fun t => Real.rpow_nonneg (by linarith [abs_nonneg t]) _
  refine ⟨2 ^ (13 : ℕ) * (I0 + 1), by positivity, fun n s => ?_⟩
  have hshift1 : Integrable (fun t : ℝ => (1 + |n - t|) ^ (-(12 : ℝ))) volume := by
    have hmp : MeasurePreserving (fun t : ℝ => n - t) volume volume := by
      have hcomp := (measurePreserving_add_left (volume : Measure ℝ) n).comp
        (Measure.measurePreserving_neg (volume : Measure ℝ))
      convert hcomp using 1; funext t; simp [Function.comp_apply, sub_eq_add_neg]
    exact (hmp.integrable_comp_emb (Homeomorph.subLeft n).measurableEmbedding).mpr integrable_one_add_abs_neg12
  have hshift2 : Integrable (fun t : ℝ => (1 + |t - s|) ^ (-(12 : ℝ))) volume := by
    have hmp := measurePreserving_add_right (volume : Measure ℝ) (-s)
    exact ((hmp.integrable_comp_emb (Homeomorph.addRight (-s)).measurableEmbedding).mpr
      integrable_one_add_abs_neg12).congr (Eventually.of_forall fun t => by simp [sub_eq_add_neg])
  have hpt : ∀ t : ℝ,
      (1 + |n - t|) ^ (-(12 : ℝ)) * (1 + |t - s|) ^ (-(12 : ℝ)) ≤
        (2 ^ (12 : ℕ) : ℝ) * (1 + |n - s|) ^ (-(12 : ℝ)) *
          ((1 + |n - t|) ^ (-(12 : ℝ)) + (1 + |t - s|) ^ (-(12 : ℝ))) := by
    intro t
    have htri : |n - s| ≤ |n - t| + |t - s| := by
      have : n - s = (n - t) + (t - s) := by ring
      rw [this]; exact abs_add_le _ _
    have hpow_half : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a / 2 ≤ b →
        (1 + b) ^ (-(12 : ℝ)) ≤ (2 ^ (12 : ℕ) : ℝ) * (1 + a) ^ (-(12 : ℝ)) := by
      intro a b ha hb hab
      have h1 : (1 + a) / 2 ≤ 1 + b := by linarith
      have h2 := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < (1 + a) / 2) h1 (by norm_num : (-(12 : ℝ)) ≤ 0)
      have h3 : ((1 + a) / 2) ^ (-(12 : ℝ)) = (2 ^ (12 : ℕ) : ℝ) * (1 + a) ^ (-(12 : ℝ)) := by
        rw [Real.div_rpow (by linarith) (by norm_num : (0 : ℝ) ≤ 2), div_eq_mul_inv,
          Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), inv_inv]
        norm_num; ring
      linarith
    rcases le_or_gt (|n - s| / 2) |n - t| with h1 | h2
    · have hb := hpow_half |n - s| |n - t| (abs_nonneg _) (abs_nonneg _) h1
      have hnn1 : 0 ≤ (1 + |n - t|) ^ (-(12 : ℝ)) := Real.rpow_nonneg (by linarith [abs_nonneg (n - t)]) _
      have hnn2 : 0 ≤ (1 + |t - s|) ^ (-(12 : ℝ)) := Real.rpow_nonneg (by linarith [abs_nonneg (t - s)]) _
      have hnn3 : 0 ≤ (2 ^ (12 : ℕ) : ℝ) * (1 + |n - s|) ^ (-(12 : ℝ)) := by
        have := Real.rpow_nonneg (by linarith [abs_nonneg (n - s)]) (-(12 : ℝ)); positivity
      calc (1 + |n - t|) ^ (-(12 : ℝ)) * (1 + |t - s|) ^ (-(12 : ℝ)) ≤
            ((2 ^ (12 : ℕ) : ℝ) * (1 + |n - s|) ^ (-(12 : ℝ))) * (1 + |t - s|) ^ (-(12 : ℝ)) :=
          mul_le_mul_of_nonneg_right hb hnn2
        _ ≤ ((2 ^ (12 : ℕ) : ℝ) * (1 + |n - s|) ^ (-(12 : ℝ))) *
              ((1 + |n - t|) ^ (-(12 : ℝ)) + (1 + |t - s|) ^ (-(12 : ℝ))) :=
          mul_le_mul_of_nonneg_left (by linarith) hnn3
    · have hge : |n - s| / 2 ≤ |t - s| := by linarith
      have hb := hpow_half |n - s| |t - s| (abs_nonneg _) (abs_nonneg _) hge
      have hnn1 : 0 ≤ (1 + |n - t|) ^ (-(12 : ℝ)) := Real.rpow_nonneg (by linarith [abs_nonneg (n - t)]) _
      have hnn2 : 0 ≤ (1 + |t - s|) ^ (-(12 : ℝ)) := Real.rpow_nonneg (by linarith [abs_nonneg (t - s)]) _
      have hnn3 : 0 ≤ (2 ^ (12 : ℕ) : ℝ) * (1 + |n - s|) ^ (-(12 : ℝ)) := by
        have := Real.rpow_nonneg (by linarith [abs_nonneg (n - s)]) (-(12 : ℝ)); positivity
      calc (1 + |n - t|) ^ (-(12 : ℝ)) * (1 + |t - s|) ^ (-(12 : ℝ)) ≤
            (1 + |n - t|) ^ (-(12 : ℝ)) * ((2 ^ (12 : ℕ) : ℝ) * (1 + |n - s|) ^ (-(12 : ℝ))) :=
          mul_le_mul_of_nonneg_left hb hnn1
        _ = ((2 ^ (12 : ℕ) : ℝ) * (1 + |n - s|) ^ (-(12 : ℝ))) * (1 + |n - t|) ^ (-(12 : ℝ)) := by ring
        _ ≤ ((2 ^ (12 : ℕ) : ℝ) * (1 + |n - s|) ^ (-(12 : ℝ))) *
              ((1 + |n - t|) ^ (-(12 : ℝ)) + (1 + |t - s|) ^ (-(12 : ℝ))) :=
          mul_le_mul_of_nonneg_left (by linarith) hnn3
  have hdom : Integrable (fun t : ℝ => (2 ^ (12 : ℕ) : ℝ) * (1 + |n - s|) ^ (-(12 : ℝ)) *
      ((1 + |n - t|) ^ (-(12 : ℝ)) + (1 + |t - s|) ^ (-(12 : ℝ)))) volume :=
    (hshift1.add hshift2).const_mul _
  have hlhs_int : Integrable (fun t : ℝ => (1 + |n - t|) ^ (-(12 : ℝ)) * (1 + |t - s|) ^ (-(12 : ℝ))) volume :=
    hdom.mono' (hshift1.aestronglyMeasurable.mul hshift2.aestronglyMeasurable)
      (Eventually.of_forall fun t => by
        rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (by linarith [abs_nonneg (n - t)]) _)
          (Real.rpow_nonneg (by linarith [abs_nonneg (t - s)]) _))]
        exact hpt t)
  have hint1 : ∫ t : ℝ, (1 + |n - t|) ^ (-(12 : ℝ)) = I0 := by
    have hmp : MeasurePreserving (fun t : ℝ => n - t) volume volume := by
      have hcomp := (measurePreserving_add_left (volume : Measure ℝ) n).comp
        (Measure.measurePreserving_neg (volume : Measure ℝ))
      convert hcomp using 1; funext t; simp [Function.comp_apply, sub_eq_add_neg]
    exact hmp.integral_comp (Homeomorph.subLeft n).measurableEmbedding (fun u : ℝ => (1 + |u|) ^ (-(12 : ℝ)))
  have hint2 : ∫ t : ℝ, (1 + |t - s|) ^ (-(12 : ℝ)) = I0 := by
    have hmp := measurePreserving_add_right (volume : Measure ℝ) (-s)
    have h := hmp.integral_comp (Homeomorph.addRight (-s)).measurableEmbedding (fun u : ℝ => (1 + |u|) ^ (-(12 : ℝ)))
    have heq : (fun t : ℝ => (1 + |t + -s|) ^ (-(12 : ℝ))) = fun t => (1 + |t - s|) ^ (-(12 : ℝ)) :=
      funext fun t => by rw [sub_eq_add_neg]
    rw [heq] at h; exact h
  calc ∫ t : ℝ, (1 + |n - t|) ^ (-(12 : ℝ)) * (1 + |t - s|) ^ (-(12 : ℝ)) ≤
        ∫ t : ℝ, (2 ^ (12 : ℕ) : ℝ) * (1 + |n - s|) ^ (-(12 : ℝ)) *
          ((1 + |n - t|) ^ (-(12 : ℝ)) + (1 + |t - s|) ^ (-(12 : ℝ))) :=
      integral_mono hlhs_int hdom hpt
    _ = (2 ^ (12 : ℕ) : ℝ) * (1 + |n - s|) ^ (-(12 : ℝ)) * (I0 + I0) := by
      rw [integral_const_mul, integral_add hshift1 hshift2, hint1, hint2]
    _ ≤ 2 ^ (13 : ℕ) * (I0 + 1) * (1 + |n - s|) ^ (-(12 : ℝ)) := by
      have hnn : 0 ≤ (1 + |n - s|) ^ (-(12 : ℝ)) := Real.rpow_nonneg (by linarith [abs_nonneg (n - s)]) _
      have : (2 ^ (12 : ℕ) : ℝ) * (I0 + I0) ≤ 2 ^ (13 : ℕ) * (I0 + 1) := by ring_nf; linarith
      nlinarith

/-! ### Part 2: 2D Square-Averaging `C^0` Bound -/

/-- Square-averaging `C^0` bound on `D_6 = {w : ℝ × ℝ | w.1^2 + w.2^2 < 6}`:
for any continuous `f : ℝ × ℝ → ℂ` with 1D derivatives bounded by `M₁, M₂` on `D_6`,
and any `v` with `v.1^2 + v.2^2 ≤ 21/5`,
`‖f v‖ ≤ 4 * ∫ w in {w | w.1^2 + w.2^2 < 6}, ‖f w‖ + (1/4) * M₁ + (1/4) * M₂`. -/
private lemma square_avg_bound_2d
    (f : ℝ × ℝ → ℂ) (hf_cont : ContinuousOn f {w : ℝ × ℝ | w.1 ^ 2 + w.2 ^ 2 < 6})
    (hf_int : IntegrableOn (fun w : ℝ × ℝ => ‖f w‖) {w : ℝ × ℝ | w.1 ^ 2 + w.2 ^ 2 < 6} volume)
    {M₁ M₂ : ℝ} (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hdiff1 : ∀ w : ℝ × ℝ, w.1 ^ 2 + w.2 ^ 2 < 6 →
      DifferentiableAt ℝ (fun s => f (s, w.2)) w.1 ∧ ‖deriv (fun s => f (s, w.2)) w.1‖ ≤ M₁)
    (hdiff2 : ∀ w : ℝ × ℝ, w.1 ^ 2 + w.2 ^ 2 < 6 →
      DifferentiableAt ℝ (fun s => f (w.1, s)) w.2 ∧ ‖deriv (fun s => f (w.1, s)) w.2‖ ≤ M₂)
    {v : ℝ × ℝ} (hv : v.1 ^ 2 + v.2 ^ 2 ≤ 21 / 5) :
    ‖f v‖ ≤ 4 * (∫ w in {w : ℝ × ℝ | w.1 ^ 2 + w.2 ^ 2 < 6}, ‖f w‖) + (1 / 4) * M₁ + (1 / 4) * M₂ := by
  let Q : Set (ℝ × ℝ) := Set.Icc (v.1 - 1 / 4) (v.1 + 1 / 4) ×ˢ Set.Icc (v.2 - 1 / 4) (v.2 + 1 / 4)
  let D6 : Set (ℝ × ℝ) := {w : ℝ × ℝ | w.1 ^ 2 + w.2 ^ 2 < 6}
  have hQ_sub : Q ⊆ D6 := by
    intro w hw
    rcases hw with ⟨hw1, hw2⟩
    show w.1 ^ 2 + w.2 ^ 2 < 6
    have hd1 : (w.1 - v.1) ^ 2 ≤ (1 / 4) ^ 2 := by
      have hab : |w.1 - v.1| ≤ 1 / 4 := abs_le.mpr ⟨by linarith [hw1.1], by linarith [hw1.2]⟩
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hab 2
    have hd2 : (w.2 - v.2) ^ 2 ≤ (1 / 4) ^ 2 := by
      have hab : |w.2 - v.2| ≤ 1 / 4 := abs_le.mpr ⟨by linarith [hw2.1], by linarith [hw2.2]⟩
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hab 2
    have ham1 : 2 * v.1 * (w.1 - v.1) ≤ (1 / 4) * v.1 ^ 2 + 4 * (w.1 - v.1) ^ 2 := by
      nlinarith [sq_nonneg (v.1 / 2 - 2 * (w.1 - v.1))]
    have ham2 : 2 * v.2 * (w.2 - v.2) ≤ (1 / 4) * v.2 ^ 2 + 4 * (w.2 - v.2) ^ 2 := by
      nlinarith [sq_nonneg (v.2 / 2 - 2 * (w.2 - v.2))]
    have hexp : w.1 ^ 2 + w.2 ^ 2 = (v.1 ^ 2 + v.2 ^ 2) + 2 * v.1 * (w.1 - v.1) + 2 * v.2 * (w.2 - v.2) +
        ((w.1 - v.1) ^ 2 + (w.2 - v.2) ^ 2) := by ring
    nlinarith
  have hpt : ∀ w ∈ Q, ‖f v‖ ≤ ‖f w‖ + ((1 / 4) * M₁ + (1 / 4) * M₂) := by
    intro w hw
    rcases hw with ⟨hw1, hw2⟩
    have hv1_mem : v.1 ∈ Set.Icc (v.1 - 1 / 4) (v.1 + 1 / 4) := ⟨by linarith, by linarith⟩
    have hv2_mem : v.2 ∈ Set.Icc (v.2 - 1 / 4) (v.2 + 1 / 4) := ⟨by linarith, by linarith⟩
    -- Axis step 1: `(v.1, v.2)` to `(w.1, v.2)`
    have hstep1 : ‖f (v.1, v.2) - f (w.1, v.2)‖ ≤ (1 / 4) * M₁ := by
      have hmv := Convex.norm_image_sub_le_of_norm_deriv_le (f := fun s => f (s, v.2))
        (s := Set.Icc (v.1 - 1 / 4) (v.1 + 1 / 4)) (C := M₁)
        (fun s hs => (hdiff1 (s, v.2) (hQ_sub ⟨hs, hv2_mem⟩)).1)
        (fun s hs => (hdiff1 (s, v.2) (hQ_sub ⟨hs, hv2_mem⟩)).2)
        (convex_Icc _ _) hw1 hv1_mem
      have hdist : ‖v.1 - w.1‖ ≤ 1 / 4 := by
        rw [Real.norm_eq_abs, abs_le]; exact ⟨by linarith [hw1.2], by linarith [hw1.1]⟩
      exact hmv.trans (by nlinarith)
    -- Axis step 2: `(w.1, v.2)` to `(w.1, w.2)`
    have hstep2 : ‖f (w.1, v.2) - f (w.1, w.2)‖ ≤ (1 / 4) * M₂ := by
      have hmv := Convex.norm_image_sub_le_of_norm_deriv_le (f := fun s => f (w.1, s))
        (s := Set.Icc (v.2 - 1 / 4) (v.2 + 1 / 4)) (C := M₂)
        (fun s hs => (hdiff2 (w.1, s) (hQ_sub ⟨hw1, hs⟩)).1)
        (fun s hs => (hdiff2 (w.1, s) (hQ_sub ⟨hw1, hs⟩)).2)
        (convex_Icc _ _) hw2 hv2_mem
      have hdist : ‖v.2 - w.2‖ ≤ 1 / 4 := by
        rw [Real.norm_eq_abs, abs_le]; exact ⟨by linarith [hw2.2], by linarith [hw2.1]⟩
      exact hmv.trans (by nlinarith)
    have htri : ‖f v‖ ≤ ‖f (v.1, v.2) - f (w.1, v.2)‖ + ‖f (w.1, v.2) - f (w.1, w.2)‖ + ‖f w‖ := by
      have heq : f v = (f (v.1, v.2) - f (w.1, v.2)) + (f (w.1, v.2) - f (w.1, w.2)) + f w := by
        cases v; cases w; dsimp only; abel
      calc ‖f v‖ = ‖(f (v.1, v.2) - f (w.1, v.2)) + (f (w.1, v.2) - f (w.1, w.2)) + f w‖ := by rw [← heq]
        _ ≤ ‖(f (v.1, v.2) - f (w.1, v.2)) + (f (w.1, v.2) - f (w.1, w.2))‖ + ‖f w‖ := norm_add_le _ _
        _ ≤ ‖f (v.1, v.2) - f (w.1, v.2)‖ + ‖f (w.1, v.2) - f (w.1, w.2)‖ + ‖f w‖ :=
          add_le_add (norm_add_le _ _) le_rfl
    linarith
  have hQ_meas : MeasurableSet Q := measurableSet_Icc.prod measurableSet_Icc
  have hQ_vol : (volume : Measure (ℝ × ℝ)) Q = ENNReal.ofReal (1 / 4) := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]
    have h1 : v.1 + 1 / 4 - (v.1 - 1 / 4) = 1 / 2 := by ring
    have h2 : v.2 + 1 / 4 - (v.2 - 1 / 4) = 1 / 2 := by ring
    rw [h1, h2, ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  have hQ_real : (volume : Measure (ℝ × ℝ)).real Q = 1 / 4 := by
    rw [Measure.real, hQ_vol, ENNReal.toReal_ofReal (by norm_num)]
  have hQ_fin : (volume : Measure (ℝ × ℝ)) Q ≠ ⊤ := by rw [hQ_vol]; exact ENNReal.ofReal_ne_top
  have hQ_int : IntegrableOn (fun w : ℝ × ℝ => ‖f w‖) Q volume := hf_int.mono_set hQ_sub
  let C0 : ℝ := (1 / 4) * M₁ + (1 / 4) * M₂
  have hint := setIntegral_mono_on (integrableOn_const hQ_fin : IntegrableOn (fun _ : ℝ × ℝ => ‖f v‖) Q volume)
    (hQ_int.add (integrableOn_const hQ_fin : IntegrableOn (fun _ : ℝ × ℝ => C0) Q volume)) hQ_meas hpt
  have hrhs_add : ∫ w in Q, (‖f w‖ + C0) = (∫ w in Q, ‖f w‖) + ∫ w in Q, C0 :=
    integral_add hQ_int (integrableOn_const hQ_fin)
  rw [setIntegral_const, smul_eq_mul, hQ_real] at hint
  have hint2 : (1 / 4) * ‖f v‖ ≤ (∫ w in Q, ‖f w‖) + (1 / 4) * C0 := by
    calc (1 / 4) * ‖f v‖ ≤ ∫ w in Q, (‖f w‖ + C0) := hint
      _ = (∫ w in Q, ‖f w‖) + ∫ w in Q, C0 := hrhs_add
      _ = (∫ w in Q, ‖f w‖) + (1 / 4) * C0 := by rw [setIntegral_const, smul_eq_mul, hQ_real]
  have hmono : ∫ w in Q, ‖f w‖ ≤ ∫ w in D6, ‖f w‖ :=
    setIntegral_mono_set hf_int (Eventually.of_forall fun _ => norm_nonneg _) (Eventually.of_forall hQ_sub)
  dsimp only [C0] at hint2
  linarith

/-! ### Part 3: Reproducing Kernel `K_prev` for `φ_prev` -/

private lemma exists_reproducing_kernel_1d (φ : SchwartzMap ℝ ℂ)
    (hφ_supp : HasCompactSupport (fun ρ : ℝ => ∫ t : ℝ, φ t * ePhase (-(t * ρ)))) :
    ∃ K : SchwartzMap ℝ ℂ, ∀ s : ℝ, φ s = ∫ t : ℝ, K (s - t) * φ t := by
  obtain ⟨R₀, hR₀⟩ := (hφ_supp.isCompact.isBounded).subset_closedBall (0 : ℝ)
  let R : ℝ := max R₀ 1 + 1
  have hR_pos : 0 < R := by dsimp only [R]; linarith [le_max_right R₀ 1]
  let b : ContDiffBump (0 : ℝ) := ⟨R, R + 1, hR_pos, by linarith⟩
  let h_raw : ℝ → ℂ := fun ρ => (b ρ : ℂ)
  have hh_cd : ContDiff ℝ (∞ : WithTop ℕ∞) h_raw := Complex.ofRealLI.contDiff.comp b.contDiff
  have hh_cs : HasCompactSupport h_raw := b.hasCompactSupport.comp_left Complex.ofReal_zero
  let h_sch : SchwartzMap ℝ ℂ := hh_cs.toSchwartzMap hh_cd
  let K : SchwartzMap ℝ ℂ := 𝓕⁻ h_sch
  have hK_ft : ∀ ρ : ℝ, fourier1_s1 (fun t => K t) ρ = (b ρ : ℂ) := by
    intro ρ
    have hft : fourier1_s1 (fun t => K t) ρ = (𝓕 K : SchwartzMap ℝ ℂ) ρ := by
      rw [SchwartzMap.fourier_coe, Real.fourier_eq]; unfold fourier1_s1
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      dsimp only; rw [Circle.smul_def, smul_eq_mul, Real.fourierChar_apply, mul_comm,
        RCLike.inner_apply, conj_trivial]; unfold ePhase; congr 1; congr 1; push_cast; ring
    rw [hft, show 𝓕 K = h_sch from FourierTransform.fourier_fourierInv_eq h_sch]; rfl
  refine ⟨K, fun s => ?_⟩
  have hK_ft_int : Integrable (fun ρ : ℝ => fourier1_s1 (fun t => K t) ρ) volume := by
    have hft : (fun ρ : ℝ => fourier1_s1 (fun t => K t) ρ) = fun ρ => (𝓕 K : SchwartzMap ℝ ℂ) ρ := by
      funext ρ
      rw [SchwartzMap.fourier_coe, Real.fourier_eq]; unfold fourier1_s1
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      dsimp only; rw [Circle.smul_def, smul_eq_mul, Real.fourierChar_apply, mul_comm,
        RCLike.inner_apply, conj_trivial]; unfold ePhase; congr 1; congr 1; push_cast; ring
    rw [hft]; exact (𝓕 K).integrable
  have hprod_int : Integrable (fun p : ℝ × ℝ =>
      fourier1_s1 (fun u => K u) p.2 * ePhase ((s - p.1) * p.2) * φ p.1) (volume.prod volume) := by
    refine (φ.integrable.norm.mul_prod hK_ft_int.norm).mono' ?_ (Eventually.of_forall fun p => ?_)
    · have hcont : Continuous (fun ρ : ℝ => fourier1_s1 (fun u => K u) ρ) :=
        (Complex.continuous_ofReal.comp b.continuous).congr fun ρ => (hK_ft ρ).symm
      exact (((hcont.comp continuous_snd).mul
        (continuous_ePhase_s1.comp ((continuous_const.sub continuous_fst).mul continuous_snd))).mul
        (φ.continuous.comp continuous_fst)).aestronglyMeasurable
    · rw [norm_mul, norm_mul, norm_ePhase_s1, mul_one, mul_comm]
  have hrhs_rew : (∫ t : ℝ, K (s - t) * φ t) =
      ∫ t : ℝ, ∫ ρ : ℝ, fourier1_s1 (fun u => K u) ρ * ePhase ((s - t) * ρ) * φ t := by
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    dsimp only; rw [fourier1_inv_eq_s1 K (s - t), ← integral_mul_const]
  rw [hrhs_rew, integral_integral_swap hprod_int, fourier1_inv_eq_s1 φ s]
  refine integral_congr_ae (Eventually.of_forall fun ρ => ?_)
  dsimp only
  have hpull : (∫ t : ℝ, fourier1_s1 (fun u => K u) ρ * ePhase ((s - t) * ρ) * φ t) =
      fourier1_s1 (fun u => K u) ρ * ePhase (s * ρ) * fourier1_s1 (fun t => φ t) ρ := by
    dsimp only [fourier1_s1]
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    dsimp only
    have harg : (s - t) * ρ = s * ρ + -(t * ρ) := by ring
    rw [harg, ePhase_add_s1]; ring
  rw [hpull]
  by_cases h0 : fourier1_s1 (fun t => φ t) ρ = 0
  · simp [h0]
  · have hm : ρ ∈ tsupport (fun r : ℝ => ∫ t : ℝ, φ t * ePhase (-(t * r))) := subset_tsupport _ h0
    have hle : |ρ| ≤ R₀ := by
      have := hR₀ hm; rwa [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at this
    have hb1 : b ρ = 1 := b.one_of_mem_closedBall (by
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
      dsimp only [b, R]; linarith [le_max_left R₀ 1])
    rw [hK_ft ρ, hb1, Complex.ofReal_one, one_mul, mul_comm]


end S3Step1

namespace S3Chain

private lemma clm_iteratedDeriv_comp_left
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) {f : ℝ → E} {s : ℝ} (hf : ContDiffAt ℝ (∞ : WithTop ℕ∞) f s) (r : ℕ) :
    iteratedDeriv r (fun t => L (f t)) s = L (iteratedDeriv r f s) := by
  induction r generalizing f with
  | zero => simp [iteratedDeriv_zero]
  | succ r ihr =>
    rw [iteratedDeriv_succ', iteratedDeriv_succ']
    have hcd_ev : ∀ᶠ t in nhds s, ContDiffAt ℝ (1 : WithTop ℕ∞) f t :=
      (hf.of_le (by simp : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))).eventually (by simp)
    have hd_ev : deriv (fun t => L (f t)) =ᶠ[nhds s] fun t => L (deriv f t) :=
      hcd_ev.mono fun t hft => (L.hasFDerivAt.comp_hasDerivAt t (hft.differentiableAt (by simp)).hasDerivAt).deriv
    have hcd_df : ContDiffAt ℝ (∞ : WithTop ℕ∞) (deriv f) s := by
      have hfd := hf.fderiv_right (m := (∞ : WithTop ℕ∞)) (by simp)
      have heq : deriv f = fun t => (ContinuousLinearMap.apply ℝ E (1 : ℝ)) (fderiv ℝ f t) :=
        funext fun t => by simp [fderiv_apply_one_eq_deriv]
      rw [heq]; exact hfd.continuousLinearMap_comp (ContinuousLinearMap.apply ℝ E (1 : ℝ))
    rw [hd_ev.iteratedDeriv_eq r, ihr hcd_df]

/-- Bilinear Leibniz rule for `iteratedDeriv k (fun t => B (f t) (g t)) s` where `B : E →L[ℝ] F →L[ℝ] G`. -/
private lemma iteratedDeriv_clm_apply
    {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (B : E →L[ℝ] F →L[ℝ] G)
    {f : ℝ → E} {g : ℝ → F} {s : ℝ}
    (hf : ContDiffAt ℝ (∞ : WithTop ℕ∞) f s)
    (hg : ContDiffAt ℝ (∞ : WithTop ℕ∞) g s)
    (k : ℕ) :
    iteratedDeriv k (fun t => B (f t) (g t)) s =
      ∑ r ∈ Finset.range (k + 1),
        ((Nat.choose k r : ℕ) : ℝ) • B (iteratedDeriv r f s) (iteratedDeriv (k - r) g s) := by
  induction k generalizing f g with
  | zero =>
    simp [iteratedDeriv_zero]
  | succ k ih =>
    -- Use `iteratedDeriv (k + 1) h s = iteratedDeriv k (deriv h) s`
    have hsucc : iteratedDeriv (k + 1) (fun t => B (f t) (g t)) s =
        iteratedDeriv k (deriv (fun t => B (f t) (g t))) s :=
      congrFun (iteratedDeriv_succ' (f := fun t => B (f t) (g t)) (n := k)) s
    rw [hsucc]
    -- On a neighborhood of `s`, `deriv (fun t => B (f t) (g t)) t = B (deriv f t) (g t) + B (f t) (deriv g t)`
    have hcd_ev : ∀ᶠ t in nhds s, ContDiffAt ℝ (1 : WithTop ℕ∞) f t ∧ ContDiffAt ℝ (1 : WithTop ℕ∞) g t :=
      ((hf.of_le (by simp : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))).eventually (by simp)).and
        ((hg.of_le (by simp : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))).eventually (by simp))
    have hderiv_ev : deriv (fun t => B (f t) (g t)) =ᶠ[nhds s]
        fun t => B (deriv f t) (g t) + B (f t) (deriv g t) := by
      refine hcd_ev.mono fun t ⟨hft, hgt⟩ => ?_
      have hdf : HasDerivAt f (deriv f t) t := (hft.differentiableAt (by simp)).hasDerivAt
      have hdg : HasDerivAt g (deriv g t) t := (hgt.differentiableAt (by simp)).hasDerivAt
      have hbil := ((B.isBoundedBilinearMap.hasFDerivAt (f t, g t)).comp t
        (hdf.hasFDerivAt.prodMk hdg.hasFDerivAt)).hasDerivAt
      have hderiv := hbil.deriv
      simpa [Function.comp_def, add_comm] using hderiv
    have hcd_df : ContDiffAt ℝ (∞ : WithTop ℕ∞) (deriv f) s := by
      have hfd := hf.fderiv_right (m := (∞ : WithTop ℕ∞)) (by simp)
      have heq : deriv f = fun t => (ContinuousLinearMap.apply ℝ E (1 : ℝ)) (fderiv ℝ f t) :=
        funext fun t => by simp [fderiv_apply_one_eq_deriv]
      rw [heq]; exact hfd.continuousLinearMap_comp (ContinuousLinearMap.apply ℝ E (1 : ℝ))
    have hcd_dg : ContDiffAt ℝ (∞ : WithTop ℕ∞) (deriv g) s := by
      have hfd := hg.fderiv_right (m := (∞ : WithTop ℕ∞)) (by simp)
      have heq : deriv g = fun t => (ContinuousLinearMap.apply ℝ F (1 : ℝ)) (fderiv ℝ g t) :=
        funext fun t => by simp [fderiv_apply_one_eq_deriv]
      rw [heq]; exact hfd.continuousLinearMap_comp (ContinuousLinearMap.apply ℝ F (1 : ℝ))
    have hcd1 : ContDiffAt ℝ (∞ : WithTop ℕ∞) (fun t => B (deriv f t) (g t)) s :=
      B.isBoundedBilinearMap.contDiff.contDiffAt.comp s (hcd_df.prodMk hg)
    have hcd2 : ContDiffAt ℝ (∞ : WithTop ℕ∞) (fun t => B (f t) (deriv g t)) s :=
      B.isBoundedBilinearMap.contDiff.contDiffAt.comp s (hf.prodMk hcd_dg)
    rw [hderiv_ev.iteratedDeriv_eq k]
    have hadd : iteratedDeriv k (fun t => B (deriv f t) (g t) + B (f t) (deriv g t)) s =
        iteratedDeriv k (fun t => B (deriv f t) (g t)) s +
        iteratedDeriv k (fun t => B (f t) (deriv g t)) s := by
      have := iteratedDeriv_add (n := k) (x := s) (f := fun t => B (deriv f t) (g t))
        (g := fun t => B (f t) (deriv g t)) (hcd1.of_le (by simp)) (hcd2.of_le (by simp))
      exact this
    rw [hadd, ih hcd_df hg, ih hf hcd_dg]
    -- Pascal's identity for sums
    have hrew1 : ∑ r ∈ Finset.range (k + 1),
        ((Nat.choose k r : ℕ) : ℝ) • B (iteratedDeriv r (deriv f) s) (iteratedDeriv (k - r) g s) =
      ∑ r ∈ Finset.range (k + 1),
        ((Nat.choose k r : ℕ) : ℝ) • B (iteratedDeriv (r + 1) f s) (iteratedDeriv (k + 1 - (r + 1)) g s) := by
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [← congrFun (iteratedDeriv_succ' (f := f) (n := r)) s, Nat.succ_sub_succ_eq_sub]
    have hrew2 : ∑ r ∈ Finset.range (k + 1),
        ((Nat.choose k r : ℕ) : ℝ) • B (iteratedDeriv r f s) (iteratedDeriv (k - r) (deriv g) s) =
      ∑ r ∈ Finset.range (k + 1),
        ((Nat.choose k r : ℕ) : ℝ) • B (iteratedDeriv r f s) (iteratedDeriv (k + 1 - r) g s) := by
      refine Finset.sum_congr rfl fun r hr => ?_
      have hr_le : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      rw [← congrFun (iteratedDeriv_succ' (f := g) (n := k - r)) s, show k - r + 1 = k + 1 - r by omega]
    rw [hrew1, hrew2]
    let T : ℕ → G := fun r => B (iteratedDeriv r f s) (iteratedDeriv (k + 1 - r) g s)
    change (∑ r ∈ Finset.range (k + 1), ((Nat.choose k r : ℕ) : ℝ) • T (r + 1)) +
        (∑ r ∈ Finset.range (k + 1), ((Nat.choose k r : ℕ) : ℝ) • T r) =
      ∑ r ∈ Finset.range (k + 2), ((Nat.choose (k + 1) r : ℕ) : ℝ) • T r
    rw [Finset.sum_range_succ (fun r => ((Nat.choose k r : ℕ) : ℝ) • T (r + 1)),
      Finset.sum_range_succ' (fun r => ((Nat.choose k r : ℕ) : ℝ) • T r),
      Finset.sum_range_succ (fun r => ((Nat.choose (k + 1) r : ℕ) : ℝ) • T r),
      Finset.sum_range_succ' (fun r => ((Nat.choose (k + 1) r : ℕ) : ℝ) • T r)]
    simp only [Nat.choose_self, Nat.choose_zero_right, Nat.cast_one, one_smul]
    have hmid : (∑ r ∈ Finset.range k, ((Nat.choose k r : ℕ) : ℝ) • T (r + 1)) +
        (∑ r ∈ Finset.range k, ((Nat.choose k (r + 1) : ℕ) : ℝ) • T (r + 1)) =
        ∑ r ∈ Finset.range k, ((Nat.choose (k + 1) (r + 1) : ℕ) : ℝ) • T (r + 1) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [← add_smul, ← Nat.cast_add, Nat.choose_succ_succ]
    calc ((∑ r ∈ Finset.range k, ((Nat.choose k r : ℕ) : ℝ) • T (r + 1)) + T (k + 1)) +
            ((∑ r ∈ Finset.range k, ((Nat.choose k (r + 1) : ℕ) : ℝ) • T (r + 1)) + T 0) =
          ((∑ r ∈ Finset.range k, ((Nat.choose k r : ℕ) : ℝ) • T (r + 1)) +
            (∑ r ∈ Finset.range k, ((Nat.choose k (r + 1) : ℕ) : ℝ) • T (r + 1))) + T (k + 1) + T 0 := by abel
      _ = (∑ r ∈ Finset.range k, ((Nat.choose (k + 1) (r + 1) : ℕ) : ℝ) • T (r + 1)) + T (k + 1) + T 0 := by
          rw [hmid]
      _ = ((∑ r ∈ Finset.range k, ((Nat.choose (k + 1) (r + 1) : ℕ) : ℝ) • T (r + 1)) + T 0) + T (k + 1) := by abel

/-- General Banach-space 1D Faà di Bruno derivative bound for `t ↦ (iteratedFDeriv ℝ m f (γ t)) v`:
for every `k : ℕ`, there exists `K > 0` (independent of `E, F, m, f, γ, s, v`) such that
if `∀ j ≤ k, ‖iteratedFDeriv ℝ (m + j) f (γ s)‖ ≤ Mf (m + j)` and
`∀ r, 1 ≤ r → r ≤ k → ‖iteratedDeriv r γ s‖ ≤ Bγ`, then
`‖iteratedDeriv k (fun t => (iteratedFDeriv ℝ m f (γ t)) v) s‖ ≤`
  `K * (∏ i, ‖v i‖) * ∑ j ∈ Finset.range (k + 1), Mf (m + j) * Bγ ^ j`
(and for `k ≥ 1`, the `j = 0` term is absent, i.e., `j` runs over `Finset.Icc 1 k`!). -/
private lemma faa_di_bruno_banach_1d :
    ∀ k : ℕ, ∃ K : ℝ, 0 < K ∧
      ∀ {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
        [NormedAddCommGroup F] [NormedSpace ℝ F]
        {f : E → F} {γ : ℝ → E} {s : ℝ}
        (hf : ContDiff ℝ (∞ : WithTop ℕ∞) f)
        (hγ : ContDiffAt ℝ (∞ : WithTop ℕ∞) γ s)
        {Mf : ℕ → ℝ} {Bγ : ℝ} (hMf : ∀ j, 0 ≤ Mf j) (hBγ : 0 ≤ Bγ)
        (m : ℕ) (v : Fin m → E),
        (∀ j ≤ k, ‖iteratedFDeriv ℝ (m + j) f (γ s)‖ ≤ Mf (m + j)) →
        (∀ r, 1 ≤ r → r ≤ k → ‖iteratedDeriv r γ s‖ ≤ Bγ) →
        ‖iteratedDeriv k (fun t => (iteratedFDeriv ℝ m f (γ t)) v) s‖ ≤
          K * (∏ i, ‖v i‖) *
            if k = 0 then Mf m else ∑ j ∈ Finset.Icc 1 k, Mf (m + j) * Bγ ^ j := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero =>
      refine ⟨1, zero_lt_one, fun {E F _ _ _ _ f γ s} _ _ {Mf Bγ} _ _ m v hMf_bd _ => ?_⟩
      simp only [ite_true, one_mul, iteratedDeriv_zero]
      calc ‖(iteratedFDeriv ℝ m f (γ s)) v‖ ≤ ‖iteratedFDeriv ℝ m f (γ s)‖ * ∏ i, ‖v i‖ :=
            ContinuousMultilinearMap.le_opNorm _ v
        _ ≤ Mf m * ∏ i, ‖v i‖ :=
            mul_le_mul_of_nonneg_right (by simpa using hMf_bd 0 le_rfl)
              (Finset.prod_nonneg fun _ _ => norm_nonneg _)
        _ = (∏ i, ‖v i‖) * Mf m := mul_comm _ _
    | succ k =>
      let Kprev : ℕ → ℝ := fun r => if h : r < k + 1 then (ih r h).choose else 1
      have hKprev_pos : ∀ r, 0 < Kprev r := fun r => by
        dsimp only [Kprev]
        by_cases h : r < k + 1
        · rw [dif_pos h]; exact (ih r h).choose_spec.1
        · rw [dif_neg h]; exact zero_lt_one
      let K_cur : ℝ := ∑ r ∈ Finset.range (k + 1), (Nat.choose k r : ℝ) * Kprev r
      have hK_pos : 0 < K_cur := by
        dsimp only [K_cur]
        have h0 : 0 ∈ Finset.range (k + 1) := Finset.mem_range.mpr (Nat.zero_lt_succ k)
        have hpos : 0 < (Nat.choose k 0 : ℝ) * Kprev 0 := by simp [hKprev_pos 0]
        exact lt_of_lt_of_le hpos (Finset.single_le_sum
          (fun r _ => mul_nonneg (Nat.cast_nonneg _) (hKprev_pos r).le) h0)
      refine ⟨K_cur, hK_pos, fun {E F _ _ _ _ f γ s} hf hγ {Mf Bγ} hMf hBγ m v hMf_bd hγ_bd => ?_⟩
      simp only [Nat.succ_ne_zero, ite_false]
      -- Step 1: `iteratedDeriv (k + 1) g s = iteratedDeriv k (deriv g) s`
      rw [congrFun (iteratedDeriv_succ' (f := fun t => (iteratedFDeriv ℝ m f (γ t)) v) (n := k)) s]
      -- Step 2: On a neighborhood of `s`, `deriv (fun t => (D^m f (γ t)) v) t = B (D^{m+1} f (γ t)) (deriv γ t)`
      -- where `B L w = L (Fin.cons w v)`!
      let B : (ContinuousMultilinearMap ℝ (fun _ : Fin (m + 1) => E) F) →L[ℝ] E →L[ℝ] F :=
        LinearMap.mkContinuous₂
          { toFun := fun L =>
              { toFun := fun w => L (Fin.cons w v)
                map_add' := fun w₁ w₂ => by
                  let m0 : Fin (m + 1) → E := Fin.cons w₁ v
                  have h1 : Fin.cons (w₁ + w₂) v = Function.update m0 0 (w₁ + w₂) := by
                    ext i; cases i using Fin.cases <;> simp [m0]
                  have h2 : Fin.cons w₁ v = Function.update m0 0 w₁ := by
                    ext i; cases i using Fin.cases <;> simp [m0]
                  have h3 : Fin.cons w₂ v = Function.update m0 0 w₂ := by
                    ext i; cases i using Fin.cases <;> simp [m0]
                  rw [h1, L.map_update_add m0 0 w₁ w₂, ← h2, ← h3]
                map_smul' := fun c w => by
                  let m0 : Fin (m + 1) → E := Fin.cons w v
                  have h1 : Fin.cons (c • w) v = Function.update m0 0 (c • w) := by
                    ext i; cases i using Fin.cases <;> simp [m0]
                  have h2 : Fin.cons w v = Function.update m0 0 w := by
                    ext i; cases i using Fin.cases <;> simp [m0]
                  rw [h1, L.map_update_smul m0 0 c w, ← h2]; rfl }
            map_add' := fun L₁ L₂ => by ext w; rfl
            map_smul' := fun c L => by ext w; rfl }
          (∏ i, ‖v i‖)
          (fun L w => by
            refine (ContinuousMultilinearMap.le_opNorm L (Fin.cons w v)).trans (le_of_eq ?_)
            rw [Fin.prod_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]; ring)
      have hderiv_ev : deriv (fun t => (iteratedFDeriv ℝ m f (γ t)) v) =ᶠ[nhds s]
          fun t => B (iteratedFDeriv ℝ (m + 1) f (γ t)) (deriv γ t) := by
        refine ((hγ.of_le (by simp : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))).eventually (by simp)).mono fun t hγt => ?_
        have hcd_Dm : ContDiff ℝ (∞ : WithTop ℕ∞) (iteratedFDeriv ℝ m f) :=
          hf.iteratedFDeriv_right (i := m) (by simp)
        have hfd_f := (hcd_Dm.differentiable (by simp) (γ t)).hasFDerivAt
        have hfd_γ : HasDerivAt γ (deriv γ t) t := (hγt.differentiableAt (by simp)).hasDerivAt
        have hfd_ev := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin m => E) F v).hasFDerivAt
          (x := iteratedFDeriv ℝ m f (γ t))
        have hcomp := (hfd_ev.comp _ hfd_f).comp_hasDerivAt t hfd_γ
        have hd_eq := hcomp.deriv
        change deriv (fun u => (iteratedFDeriv ℝ m f (γ u)) v) t = _ at hd_eq
        rw [hd_eq]
        simp only [ContinuousLinearMap.comp_apply, ContinuousMultilinearMap.apply_apply,
          iteratedFDeriv_succ_eq_comp_left, Function.comp_apply,
          continuousMultilinearCurryLeftEquiv_symm_apply]
        rfl
      have hcd_D1 : ContDiffAt ℝ (∞ : WithTop ℕ∞) (fun t => iteratedFDeriv ℝ (m + 1) f (γ t)) s :=
        (hf.iteratedFDeriv_right (i := m + 1) (by simp)).contDiffAt.comp s hγ
      have hcd_dγ : ContDiffAt ℝ (∞ : WithTop ℕ∞) (deriv γ) s := by
        have hfd := hγ.fderiv_right (m := (∞ : WithTop ℕ∞)) (by simp)
        have heq : deriv γ = fun t => (ContinuousLinearMap.apply ℝ E (1 : ℝ)) (fderiv ℝ γ t) :=
          funext fun t => by simp [fderiv_apply_one_eq_deriv]
        rw [heq]; exact hfd.continuousLinearMap_comp (ContinuousLinearMap.apply ℝ E (1 : ℝ))
      rw [hderiv_ev.iteratedDeriv_eq k, iteratedDeriv_clm_apply B hcd_D1 hcd_dγ k]
      -- Step 3: Evaluate `B (iteratedDeriv r (fun t => D^{m+1} f (γ t)) s) w = iteratedDeriv r (fun t => (D^{m+1} f (γ t)) (Fin.cons w v)) s`!
      have heval_comm : ∀ (r : ℕ) (w : E),
          B (iteratedDeriv r (fun t => iteratedFDeriv ℝ (m + 1) f (γ t)) s) w =
            iteratedDeriv r (fun t => (iteratedFDeriv ℝ (m + 1) f (γ t)) (Fin.cons w v)) s := by
        intro r w
        let ev : ContinuousMultilinearMap ℝ (fun _ : Fin (m + 1) => E) F →L[ℝ] F :=
          ContinuousMultilinearMap.apply ℝ (fun _ : Fin (m + 1) => E) F (Fin.cons w v)
        exact (clm_iteratedDeriv_comp_left ev hcd_D1 r).symm
      refine (norm_sum_le _ _).trans ?_
      have hterm : ∀ r ∈ Finset.range (k + 1),
          ‖((Nat.choose k r : ℕ) : ℝ) •
              B (iteratedDeriv r (fun t => iteratedFDeriv ℝ (m + 1) f (γ t)) s)
                (iteratedDeriv (k - r) (deriv γ) s)‖ ≤
            ((Nat.choose k r : ℝ) * Kprev r) * (∏ i, ‖v i‖) *
              ∑ j ∈ Finset.Icc 1 (k + 1), Mf (m + j) * Bγ ^ j := by
        intro r hr
        have hr_lt : r < k + 1 := Finset.mem_range.mp hr
        rw [norm_smul, Real.norm_natCast, heval_comm]
        let w : E := iteratedDeriv (k - r) (deriv γ) s
        have hw_eq : w = iteratedDeriv (k - r + 1) γ s :=
          (congrFun (iteratedDeriv_succ' (f := γ) (n := k - r)) s).symm
        have hw_bd : ‖w‖ ≤ Bγ := by
          rw [hw_eq]; exact hγ_bd (k - r + 1) (by omega) (by omega)
        have hih_r := (ih r hr_lt).choose_spec.2 hf hγ hMf hBγ (m + 1) (Fin.cons w v)
          (fun j hj => by
            have heq : m + 1 + j = m + (j + 1) := by omega
            rw [heq]; exact hMf_bd (j + 1) (by omega))
          (fun p hp1 hpr => hγ_bd p hp1 (by omega))
        have hK_eq : (ih r hr_lt).choose = Kprev r := by dsimp only [Kprev]; rw [dif_pos hr_lt]
        rw [hK_eq] at hih_r
        have hprod_cons : (∏ i : Fin (m + 1), ‖(Fin.cons w v : Fin (m + 1) → E) i‖) ≤ Bγ * ∏ i, ‖v i‖ := by
          rw [Fin.prod_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]
          exact mul_le_mul_of_nonneg_right hw_bd (Finset.prod_nonneg fun _ _ => norm_nonneg _)
        have hsum_shift : Bγ * (if r = 0 then Mf (m + 1) else ∑ j ∈ Finset.Icc 1 r, Mf (m + 1 + j) * Bγ ^ j) ≤
            ∑ j ∈ Finset.Icc 1 (k + 1), Mf (m + j) * Bγ ^ j := by
          split_ifs with hr0
          · have hmem1 : 1 ∈ Finset.Icc 1 (k + 1) := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
            have h1 : Bγ * Mf (m + 1) = Mf (m + 1) * Bγ ^ 1 := by ring
            rw [h1]
            exact Finset.single_le_sum (f := fun j => Mf (m + j) * Bγ ^ j)
              (fun j _ => mul_nonneg (hMf _) (pow_nonneg hBγ _)) hmem1
          · rw [Finset.mul_sum]
            have hbij : ∑ j ∈ Finset.Icc 1 r, Bγ * (Mf (m + 1 + j) * Bγ ^ j) =
                ∑ l ∈ Finset.Icc 2 (r + 1), Mf (m + l) * Bγ ^ l := by
              refine Finset.sum_bij (fun j _ => j + 1) ?_ ?_ ?_ ?_
              · intro j hj; rw [Finset.mem_Icc] at hj ⊢; omega
              · intro _ _ _ _ h; omega
              · intro l hl; rw [Finset.mem_Icc] at hl; exact ⟨l - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
              · intro j _; rw [show m + 1 + j = m + (j + 1) by omega, pow_succ]; ring
            rw [hbij]
            exact Finset.sum_le_sum_of_subset_of_nonneg
              (fun l hl => by rw [Finset.mem_Icc] at hl ⊢; omega)
              (fun l _ _ => mul_nonneg (hMf _) (pow_nonneg hBγ _))
        have hbr_nn : 0 ≤ if r = 0 then Mf (m + 1) else ∑ j ∈ Finset.Icc 1 r, Mf (m + 1 + j) * Bγ ^ j := by
          split_ifs
          · exact hMf _
          · exact Finset.sum_nonneg fun _ _ => mul_nonneg (hMf _) (pow_nonneg hBγ _)
        have hstep1 : ‖iteratedDeriv r (fun t => (iteratedFDeriv ℝ (m + 1) f (γ t)) (Fin.cons w v)) s‖ ≤
            Kprev r * (∏ i, ‖v i‖) * ∑ j ∈ Finset.Icc 1 (k + 1), Mf (m + j) * Bγ ^ j := by
          calc ‖iteratedDeriv r (fun t => (iteratedFDeriv ℝ (m + 1) f (γ t)) (Fin.cons w v)) s‖ ≤
                Kprev r * (∏ i : Fin (m + 1), ‖(Fin.cons w v : Fin (m + 1) → E) i‖) *
                  (if r = 0 then Mf (m + 1) else ∑ j ∈ Finset.Icc 1 r, Mf (m + 1 + j) * Bγ ^ j) := hih_r
            _ ≤ Kprev r * (Bγ * ∏ i, ‖v i‖) *
                  (if r = 0 then Mf (m + 1) else ∑ j ∈ Finset.Icc 1 r, Mf (m + 1 + j) * Bγ ^ j) :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hprod_cons (hKprev_pos r).le) hbr_nn
            _ = Kprev r * (∏ i, ‖v i‖) *
                  (Bγ * (if r = 0 then Mf (m + 1) else ∑ j ∈ Finset.Icc 1 r, Mf (m + 1 + j) * Bγ ^ j)) := by ring
            _ ≤ Kprev r * (∏ i, ‖v i‖) * ∑ j ∈ Finset.Icc 1 (k + 1), Mf (m + j) * Bγ ^ j :=
                mul_le_mul_of_nonneg_left hsum_shift
                  (mul_nonneg (hKprev_pos r).le (Finset.prod_nonneg fun _ _ => norm_nonneg _))
        calc (Nat.choose k r : ℝ) * ‖iteratedDeriv r (fun t => (iteratedFDeriv ℝ (m + 1) f (γ t)) (Fin.cons w v)) s‖ ≤
              (Nat.choose k r : ℝ) * (Kprev r * (∏ i, ‖v i‖) * ∑ j ∈ Finset.Icc 1 (k + 1), Mf (m + j) * Bγ ^ j) :=
            mul_le_mul_of_nonneg_left hstep1 (Nat.cast_nonneg _)
          _ = ((Nat.choose k r : ℝ) * Kprev r) * (∏ i, ‖v i‖) * ∑ j ∈ Finset.Icc 1 (k + 1), Mf (m + j) * Bγ ^ j := by ring
      calc ∑ r ∈ Finset.range (k + 1), _ ≤
            ∑ r ∈ Finset.range (k + 1),
              ((Nat.choose k r : ℝ) * Kprev r) * (∏ i, ‖v i‖) *
                ∑ j ∈ Finset.Icc 1 (k + 1), Mf (m + j) * Bγ ^ j :=
          Finset.sum_le_sum hterm
        _ = K_cur * (∏ i, ‖v i‖) * ∑ j ∈ Finset.Icc 1 (k + 1), Mf (m + j) * Bγ ^ j := by
          dsimp only [K_cur]; rw [Finset.sum_mul, Finset.sum_mul]

/-- Corollary at `m = 0`: for any `k ≥ 1`, `‖iteratedDeriv k (f ∘ γ) s‖ ≤ K * ∑_{j=1}^k Mf j * Bγ ^ j`. -/
private lemma faa_di_bruno_banach_1d_zero :
    ∀ k : ℕ, 1 ≤ k → ∃ K : ℝ, 0 < K ∧
      ∀ {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
        [NormedAddCommGroup F] [NormedSpace ℝ F]
        {f : E → F} {γ : ℝ → E} {s : ℝ}
        (hf : ContDiff ℝ (∞ : WithTop ℕ∞) f)
        (hγ : ContDiffAt ℝ (∞ : WithTop ℕ∞) γ s)
        {Mf : ℕ → ℝ} {Bγ : ℝ} (hMf : ∀ j, 0 ≤ Mf j) (hBγ : 0 ≤ Bγ),
        (∀ j, 1 ≤ j → j ≤ k → ‖iteratedFDeriv ℝ j f (γ s)‖ ≤ Mf j) →
        (∀ r, 1 ≤ r → r ≤ k → ‖iteratedDeriv r γ s‖ ≤ Bγ) →
        ‖iteratedDeriv k (fun t => f (γ t)) s‖ ≤
          K * ∑ j ∈ Finset.Icc 1 k, Mf j * Bγ ^ j := by
  intro k hk1
  obtain ⟨K, hK, hbd⟩ := faa_di_bruno_banach_1d k
  refine ⟨K, hK, fun {E F _ _ _ _ f γ s} hf hγ {Mf Bγ} hMf hBγ hMf_bd hγ_bd => ?_⟩
  let Mf' : ℕ → ℝ := fun j => if j = 0 then ‖f (γ s)‖ else Mf j
  have h1 := hbd hf hγ (Mf := Mf') (Bγ := Bγ)
    (fun j => by dsimp only [Mf']; split_ifs; exact norm_nonneg _; exact hMf j) hBγ 0 ![]
    (fun j hj => by
      dsimp only [Mf']
      cases j with
      | zero => simp [norm_iteratedFDeriv_zero]
      | succ j =>
        rw [zero_add]
        simp only [Nat.succ_ne_zero, ite_false]
        exact hMf_bd (j + 1) (by omega) hj)
    hγ_bd
  have hfun : (fun t => (iteratedFDeriv ℝ 0 f (γ t)) ![]) = fun t => f (γ t) :=
    funext fun t => by simp [iteratedFDeriv_zero_apply]
  rw [hfun] at h1
  simp only [Nat.ne_of_gt hk1, ite_false, Finset.univ_eq_empty, Finset.prod_empty, mul_one] at h1
  refine h1.trans (le_of_eq ?_)
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj1 : j ≠ 0 := by rw [Finset.mem_Icc] at hj; omega
  simp [Mf', hj1]


end S3Chain

namespace S3Osc

private lemma ePhase_add_o (a b : ℝ) : ePhase (a + b) = ePhase a * ePhase b := by
  unfold ePhase; push_cast; rw [← Complex.exp_add]; congr 1; ring

private lemma ePhase_neg_o (a : ℝ) : ePhase (-a) = star (ePhase a) := by
  unfold ePhase
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1; simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]; push_cast; ring

private lemma norm_ePhase_o (a : ℝ) : ‖ePhase a‖ = 1 := by
  unfold ePhase
  have harg : 2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) = ((2 * Real.pi * a : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]

private lemma continuous_ePhase_o : Continuous ePhase := by
  unfold ePhase
  exact Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)

private lemma hasDerivAt_ePhase (Ψ : ℝ → ℝ) (Ψ' : ℝ) (s : ℝ) (hΨ : HasDerivAt Ψ Ψ' s) :
    HasDerivAt (fun t => ePhase (Ψ t)) ((2 * (Real.pi : ℂ) * Complex.I * (Ψ' : ℂ)) * ePhase (Ψ s)) s := by
  unfold ePhase
  have hc : HasDerivAt (fun t : ℝ => (Ψ t : ℂ)) (Ψ' : ℂ) s := hΨ.ofReal_comp
  have hm : HasDerivAt (fun t : ℝ => 2 * (Real.pi : ℂ) * Complex.I * (Ψ t : ℂ))
      (2 * (Real.pi : ℂ) * Complex.I * (Ψ' : ℂ)) s :=
    hc.const_mul (2 * (Real.pi : ℂ) * Complex.I)
  simpa [mul_comm] using hm.cexp

/-! ### Part 1: 1D Oscillatory Integration by Parts (arbitrary order `N`) -/

/-- One step of 1D oscillatory integration by parts on `[a, b]` for compactly supported `F`.
If `F a = 0`, `F b = 0`, and `Ψ' s ≠ 0` on `[a, b]`, then
`∫ s in a..b, F s * ePhase (Ψ s) = ∫ s in a..b, (- (1 / (2πi)) * deriv (fun t => F t / (Ψ' t : ℂ)) s) * ePhase (Ψ s)`. -/
private lemma oscillatory_1d_ibp_step
    {a b : ℝ} (hab : a ≤ b)
    {F : ℝ → ℂ} {Ψ : ℝ → ℝ}
    (hF_diff : ∀ s ∈ Set.Icc a b, DifferentiableAt ℝ F s)
    (hF_cont : ContinuousOn (deriv F) (Set.Icc a b))
    (hFa : F a = 0) (hFb : F b = 0)
    (hΨ_diff : ∀ s ∈ Set.Icc a b, DifferentiableAt ℝ Ψ s)
    (hΨ'_diff : ∀ s ∈ Set.Icc a b, DifferentiableAt ℝ (deriv Ψ) s)
    (hΨ''_cont : ContinuousOn (deriv (deriv Ψ)) (Set.Icc a b))
    (hΨ'_ne : ∀ s ∈ Set.Icc a b, deriv Ψ s ≠ 0) :
    ∫ s in a..b, F s * ePhase (Ψ s) =
      ∫ s in a..b,
        (-(1 / (2 * (Real.pi : ℂ) * Complex.I)) *
          deriv (fun t => F t / ((deriv Ψ t : ℝ) : ℂ)) s) * ePhase (Ψ s) := by
  have huIcc : Set.uIcc a b = Set.Icc a b := Set.uIcc_of_le hab
  let c : ℂ := 2 * (Real.pi : ℂ) * Complex.I
  have hc_ne : c ≠ 0 := by
    dsimp only [c]
    exact mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  let u : ℝ → ℂ := fun t => (1 / c) * (F t / ((deriv Ψ t : ℝ) : ℂ))
  let v : ℝ → ℂ := fun t => ePhase (Ψ t)
  have hu_deriv : ∀ s ∈ Set.uIcc a b,
      HasDerivAt u ((1 / c) * deriv (fun t => F t / ((deriv Ψ t : ℝ) : ℂ)) s) s := by
    intro s hs
    rw [huIcc] at hs
    have hq_diff : DifferentiableAt ℝ (fun t => F t / ((deriv Ψ t : ℝ) : ℂ)) s :=
      (hF_diff s hs).div (hΨ'_diff s hs).hasDerivAt.ofReal_comp.differentiableAt (Complex.ofReal_ne_zero.mpr (hΨ'_ne s hs))
    exact hq_diff.hasDerivAt.const_mul (1 / c)
  have hv_deriv : ∀ s ∈ Set.uIcc a b,
      HasDerivAt v ((c * ((deriv Ψ s : ℝ) : ℂ)) * ePhase (Ψ s)) s := by
    intro s hs
    rw [huIcc] at hs
    exact hasDerivAt_ePhase Ψ (deriv Ψ s) s (hΨ_diff s hs).hasDerivAt
  have hF_cont0 : ContinuousOn F (Set.Icc a b) := fun s hs => (hF_diff s hs).continuousAt.continuousWithinAt
  have hΨ_cont0 : ContinuousOn Ψ (Set.Icc a b) := fun s hs => (hΨ_diff s hs).continuousAt.continuousWithinAt
  have hΨ'_cont0 : ContinuousOn (deriv Ψ) (Set.Icc a b) := fun s hs => (hΨ'_diff s hs).continuousAt.continuousWithinAt
  have hv_cont : ContinuousOn v (Set.Icc a b) := continuous_ePhase_o.comp_continuousOn hΨ_cont0
  have hu'_eq : ∀ s ∈ Set.Icc a b,
      deriv (fun t => F t / ((deriv Ψ t : ℝ) : ℂ)) s =
        (deriv F s * ((deriv Ψ s : ℝ) : ℂ) - F s * ((deriv (deriv Ψ) s : ℝ) : ℂ)) /
          (((deriv Ψ s : ℝ) : ℂ) ^ 2) := by
    intro s hs
    have hd1 : HasDerivAt F (deriv F s) s := (hF_diff s hs).hasDerivAt
    have hd2 : HasDerivAt (fun t => ((deriv Ψ t : ℝ) : ℂ)) ((deriv (deriv Ψ) s : ℝ) : ℂ) s :=
      (hΨ'_diff s hs).hasDerivAt.ofReal_comp
    exact (hd1.div hd2 (Complex.ofReal_ne_zero.mpr (hΨ'_ne s hs))).deriv
  have hu'_cont : ContinuousOn (fun s => (1 / c) * deriv (fun t => F t / ((deriv Ψ t : ℝ) : ℂ)) s) (Set.Icc a b) := by
    refine ContinuousOn.congr ?_ (fun s hs => by rw [hu'_eq s hs])
    refine continuousOn_const.mul (ContinuousOn.div ?_ ?_ fun s hs =>
      pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (hΨ'_ne s hs)))
    · exact (hF_cont.mul (Complex.continuous_ofReal.comp_continuousOn hΨ'_cont0)).sub
        (hF_cont0.mul (Complex.continuous_ofReal.comp_continuousOn hΨ''_cont))
    · exact (Complex.continuous_ofReal.comp_continuousOn hΨ'_cont0).pow 2
  have hv'_cont : ContinuousOn (fun s => (c * ((deriv Ψ s : ℝ) : ℂ)) * ePhase (Ψ s)) (Set.Icc a b) :=
    (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hΨ'_cont0)).mul hv_cont
  have hu'_int : IntervalIntegrable (fun s => (1 / c) * deriv (fun t => F t / ((deriv Ψ t : ℝ) : ℂ)) s) volume a b :=
    (hu'_cont.mono (by rw [huIcc])).intervalIntegrable
  have hv'_int : IntervalIntegrable (fun s => (c * ((deriv Ψ s : ℝ) : ℂ)) * ePhase (Ψ s)) volume a b :=
    (hv'_cont.mono (by rw [huIcc])).intervalIntegrable
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu_deriv hv_deriv hu'_int hv'_int
  have hbd_a : u a = 0 := by simp [u, hFa]
  have hbd_b : u b = 0 := by simp [u, hFb]
  have hlhs : (∫ s in a..b, u s * ((c * ((deriv Ψ s : ℝ) : ℂ)) * ePhase (Ψ s))) =
      ∫ s in a..b, F s * ePhase (Ψ s) := by
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [huIcc] at hs
    have hne : ((deriv Ψ s : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hΨ'_ne s hs)
    dsimp only [u]
    field_simp [hc_ne, hne]
  rw [hlhs, hbd_a, hbd_b, zero_mul, zero_mul, sub_self, zero_sub] at hibp
  rw [hibp, ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun s _ => ?_
  dsimp only [v, c]
  ring

/-- Leibniz rule for `iteratedDeriv n` of a product `f * g : ℝ → ℂ` on an open/global smooth domain. -/
private lemma norm_iteratedDeriv_mul_le {f g : ℝ → ℂ} {n : ℕ} {s : ℝ}
    (hf : ContDiffAt ℝ n f s) (hg : ContDiffAt ℝ n g s) :
    ‖iteratedDeriv n (fun t => f t * g t) s‖ ≤
      ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℝ) * ‖iteratedDeriv k f s‖ * ‖iteratedDeriv (n - k) g s‖ := by
  have h := iteratedDeriv_mul hf hg
  change ‖iteratedDeriv n (f * g) s‖ ≤ _
  rw [h]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [norm_mul, norm_mul, Complex.norm_natCast]

/-- Explicit derivative bound for `1 / (g s : ℂ)` on `s ∈ [a, b]` when `|g s| ≥ Λ ≥ 1`
and `|iteratedDeriv k g s| ≤ M` for `1 ≤ k ≤ n`. -/
private lemma norm_iteratedDeriv_inv_ofReal_le
    {g : ℝ → ℝ} {a b Λ M : ℝ} (hΛ : 1 ≤ Λ) (hM : 1 ≤ M)
    (n : ℕ) (hg : ∀ s ∈ Set.Icc a b, ContDiffAt ℝ n g s)
    (hg_lo : ∀ s ∈ Set.Icc a b, Λ ≤ |g s|)
    (hg_hi : ∀ k, 1 ≤ k → k ≤ n → ∀ s ∈ Set.Icc a b, ‖iteratedDeriv k g s‖ ≤ M) :
    ∀ k ≤ n, ∀ s ∈ Set.Icc a b,
      ‖iteratedDeriv k (fun t => ((g t : ℂ))⁻¹) s‖ ≤ (2 * M) ^ k * (Nat.factorial k : ℝ) / Λ := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hkn s hs
    have hgs_ne : (g s : ℂ) ≠ 0 := by
      have hpos : 0 < |g s| := lt_of_lt_of_le (by linarith) (hg_lo s hs)
      exact Complex.ofReal_ne_zero.mpr (abs_pos.mp hpos)
    have hinv_norm : ‖((g s : ℂ))⁻¹‖ ≤ 1 / Λ := by
      rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, one_div]
      exact inv_anti₀ (by linarith) (hg_lo s hs)
    cases k with
    | zero =>
      simp only [iteratedDeriv_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one]
      exact hinv_norm
    | succ m =>
      -- Use `0 = iteratedDeriv (m + 1) (g * g⁻¹) = ∑_{j=0}^{m+1} C(m+1, j) g^{(j)} (g⁻¹)^{(m+1-j)}`
      have hcd_g : ContDiffAt ℝ (m + 1) (fun t => (g t : ℂ)) s :=
        Complex.ofRealCLM.contDiff.contDiffAt.comp s ((hg s hs).of_le (mod_cast hkn))
      have hcd_inv : ContDiffAt ℝ (m + 1) (fun t => ((g t : ℂ))⁻¹) s :=
        hcd_g.inv hgs_ne
      have hprod_eq : (fun t => (g t : ℂ) * ((g t : ℂ))⁻¹) =ᶠ[nhds s] fun _ => (1 : ℂ) := by
        have hne_ev : ∀ᶠ t in nhds s, (g t : ℂ) ≠ 0 :=
          hcd_g.continuousAt.eventually_ne hgs_ne
        exact hne_ev.mono fun t ht => mul_inv_cancel₀ ht
      have hiter_zero : iteratedDeriv (m + 1) (fun t => (g t : ℂ) * ((g t : ℂ))⁻¹) s = 0 := by
        rw [hprod_eq.iteratedDeriv_eq (m + 1), iteratedDeriv_succ']
        have hd0 : deriv (fun _ : ℝ => (1 : ℂ)) = (0 : ℝ → ℂ) := funext fun _ => deriv_const _ _
        rw [hd0, iteratedDeriv_const_zero]
      have hleib := iteratedDeriv_mul hcd_g hcd_inv
      change iteratedDeriv (m + 1) (fun t => (g t : ℂ) * ((g t : ℂ))⁻¹) s = _ at hleib
      rw [hiter_zero, Finset.sum_range_succ'] at hleib
      simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, iteratedDeriv_zero, Nat.sub_zero] at hleib
      have hsolve : iteratedDeriv (m + 1) (fun t => ((g t : ℂ))⁻¹) s =
          -((g s : ℂ))⁻¹ *
            ∑ j ∈ Finset.range (m + 1),
              ((Nat.choose (m + 1) (j + 1) : ℕ) : ℂ) *
                iteratedDeriv (j + 1) (fun t => (g t : ℂ)) s *
                iteratedDeriv (m - j) (fun t => ((g t : ℂ))⁻¹) s := by
        have h1 : (g s : ℂ) * iteratedDeriv (m + 1) (fun t => ((g t : ℂ))⁻¹) s =
            -(∑ j ∈ Finset.range (m + 1),
              ((Nat.choose (m + 1) (j + 1) : ℕ) : ℂ) *
                iteratedDeriv (j + 1) (fun t => (g t : ℂ)) s *
                iteratedDeriv (m - j) (fun t => ((g t : ℂ))⁻¹) s) := by
          have : ∑ j ∈ Finset.range (m + 1),
              ((Nat.choose (m + 1) (j + 1) : ℕ) : ℂ) *
                iteratedDeriv (j + 1) (fun t => (g t : ℂ)) s *
                iteratedDeriv (m - j) (fun t => ((g t : ℂ))⁻¹) s +
              (g s : ℂ) * iteratedDeriv (m + 1) (fun t => ((g t : ℂ))⁻¹) s = 0 := by
            simpa [Nat.succ_sub_succ_eq_sub] using hleib.symm
          exact eq_neg_of_add_eq_zero_right this
        have hinv_cancel : ((g s : ℂ))⁻¹ * ((g s : ℂ) * iteratedDeriv (m + 1) (fun t => ((g t : ℂ))⁻¹) s) =
            iteratedDeriv (m + 1) (fun t => ((g t : ℂ))⁻¹) s := by
          rw [← mul_assoc, inv_mul_cancel₀ hgs_ne, one_mul]
        rw [← hinv_cancel, h1]; ring
      rw [hsolve, norm_mul, norm_neg]
      have hsum_le : ‖∑ j ∈ Finset.range (m + 1),
            ((Nat.choose (m + 1) (j + 1) : ℕ) : ℂ) *
              iteratedDeriv (j + 1) (fun t => (g t : ℂ)) s *
              iteratedDeriv (m - j) (fun t => ((g t : ℂ))⁻¹) s‖ ≤
          ∑ j ∈ Finset.range (m + 1),
            (Nat.choose (m + 1) (j + 1) : ℝ) * M * ((2 * M) ^ (m - j) * (Nat.factorial (m - j) : ℝ) / Λ) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
        have hj_le : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [norm_mul, norm_mul, Complex.norm_natCast]
        have hg_j : ‖iteratedDeriv (j + 1) (fun t => (g t : ℂ)) s‖ ≤ M := by
          have heq : ∀ (p : ℕ) (h : ℝ → ℝ), iteratedDeriv p (fun t => (h t : ℂ)) s = Complex.ofReal (iteratedDeriv p h s) := by
            intro p
            induction p with
            | zero => intro h; simp [iteratedDeriv_zero]
            | succ p ihp =>
              intro h
              conv_lhs => rw [iteratedDeriv_succ']
              conv_rhs => arg 1; rw [iteratedDeriv_succ']
              have hd_ofReal : deriv (fun t => (h t : ℂ)) = fun t => Complex.ofReal (deriv h t) := by
                funext t
                by_cases hd : DifferentiableAt ℝ h t
                · exact hd.hasDerivAt.ofReal_comp.deriv
                · have hnd : ¬ DifferentiableAt ℝ (fun u => (h u : ℂ)) t := fun h1 => by
                    have := (Complex.reCLM.hasFDerivAt.comp t h1.hasFDerivAt).differentiableAt
                    exact hd (by simpa [Function.comp_def] using this)
                  rw [deriv_zero_of_not_differentiableAt hnd, deriv_zero_of_not_differentiableAt hd, Complex.ofReal_zero]
              rw [hd_ofReal, ihp (deriv h)]
          rw [heq (j + 1) g, Complex.norm_real]
          exact hg_hi (j + 1) (by omega) (by omega) s hs
        have hih := ih (m - j) (by omega) (by omega) s hs
        refine mul_le_mul (mul_le_mul_of_nonneg_left hg_j (Nat.cast_nonneg _)) hih
          (norm_nonneg _) (by positivity)
      have hcomb : ∑ j ∈ Finset.range (m + 1),
            (Nat.choose (m + 1) (j + 1) : ℝ) * M * ((2 * M) ^ (m - j) * (Nat.factorial (m - j) : ℝ) / Λ) ≤
          (2 * M) ^ (m + 1) * (Nat.factorial (m + 1) : ℝ) := by
        have hΛ_ge1 : (1 : ℝ) / Λ ≤ 1 := div_le_one_of_le₀ hΛ (by linarith)
        have hterm : ∀ j ∈ Finset.range (m + 1),
            (Nat.choose (m + 1) (j + 1) : ℝ) * M * ((2 * M) ^ (m - j) * (Nat.factorial (m - j) : ℝ) / Λ) ≤
              M * (2 * M) ^ m * (Nat.factorial (m + 1) : ℝ) * ((1 / (2 : ℝ)) ^ j) := by
          intro j hj
          have hj_le : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          have hch : (Nat.choose (m + 1) (j + 1) : ℝ) * (Nat.factorial (m - j) : ℝ) ≤
              (Nat.factorial (m + 1) : ℝ) := by
            have hnat : Nat.choose (m + 1) (j + 1) * Nat.factorial (m - j) * Nat.factorial (j + 1) =
                Nat.factorial (m + 1) := by
              have h1 := Nat.choose_mul_factorial_mul_factorial (show j + 1 ≤ m + 1 by omega)
              simpa [Nat.succ_sub_succ_eq_sub, mul_comm, mul_left_comm, mul_assoc] using h1
            have hle_nat : Nat.choose (m + 1) (j + 1) * Nat.factorial (m - j) ≤ Nat.factorial (m + 1) := by
              have hpos : 1 ≤ Nat.factorial (j + 1) := Nat.factorial_pos _
              calc Nat.choose (m + 1) (j + 1) * Nat.factorial (m - j) ≤
                    Nat.choose (m + 1) (j + 1) * Nat.factorial (m - j) * Nat.factorial (j + 1) :=
                  Nat.le_mul_of_pos_right _ hpos
                _ = Nat.factorial (m + 1) := hnat
            exact_mod_cast hle_nat
          have hpow : (2 * M) ^ (m - j) ≤ (2 * M) ^ m * (1 / (2 : ℝ)) ^ j := by
            have h2M_pos : 0 < 2 * M := by linarith
            have h2M_ge2 : (2 : ℝ) ≤ 2 * M := by linarith
            have heq : (2 * M) ^ m = (2 * M) ^ (m - j) * (2 * M) ^ j := by
              rw [← pow_add, Nat.sub_add_cancel hj_le]
            have h2j : (2 : ℝ) ^ j ≤ (2 * M) ^ j := pow_le_pow_left₀ (by norm_num) h2M_ge2 j
            rw [heq, one_div, inv_pow, mul_assoc]
            have h1 : (1 : ℝ) ≤ (2 * M) ^ j * ((2 : ℝ) ^ j)⁻¹ := by
              rw [← div_eq_mul_inv, one_le_div (by positivity)]; exact h2j
            nlinarith [pow_nonneg h2M_pos.le (m - j)]
          calc (Nat.choose (m + 1) (j + 1) : ℝ) * M * ((2 * M) ^ (m - j) * (Nat.factorial (m - j) : ℝ) / Λ) =
                ((Nat.choose (m + 1) (j + 1) : ℝ) * (Nat.factorial (m - j) : ℝ)) * M * (2 * M) ^ (m - j) * (1 / Λ) := by
                  ring
            _ ≤ (Nat.factorial (m + 1) : ℝ) * M * ((2 * M) ^ m * (1 / (2 : ℝ)) ^ j) * 1 := by
                  refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right hch (by linarith)) hpow
                    (by positivity) (by positivity)) hΛ_ge1 (by positivity) (by positivity)
            _ = M * (2 * M) ^ m * (Nat.factorial (m + 1) : ℝ) * (1 / (2 : ℝ)) ^ j := by ring
        have hgeo : ∑ j ∈ Finset.range (m + 1), (1 / (2 : ℝ)) ^ j ≤ 2 := by
          rw [geom_sum_eq (by norm_num : (1 / (2 : ℝ)) ≠ 1)]
          have hnn : (0 : ℝ) ≤ (1 / (2 : ℝ)) ^ (m + 1) := by positivity
          have hrew : ((1 / (2 : ℝ)) ^ (m + 1) - 1) / (1 / 2 - 1) = 2 - 2 * (1 / (2 : ℝ)) ^ (m + 1) := by ring
          rw [hrew]; linarith
        calc ∑ j ∈ Finset.range (m + 1),
              (Nat.choose (m + 1) (j + 1) : ℝ) * M * ((2 * M) ^ (m - j) * (Nat.factorial (m - j) : ℝ) / Λ) ≤
            ∑ j ∈ Finset.range (m + 1),
              M * (2 * M) ^ m * (Nat.factorial (m + 1) : ℝ) * (1 / (2 : ℝ)) ^ j :=
            Finset.sum_le_sum hterm
          _ = M * (2 * M) ^ m * (Nat.factorial (m + 1) : ℝ) * ∑ j ∈ Finset.range (m + 1), (1 / (2 : ℝ)) ^ j := by
            rw [Finset.mul_sum]
          _ ≤ M * (2 * M) ^ m * (Nat.factorial (m + 1) : ℝ) * 2 :=
            mul_le_mul_of_nonneg_left hgeo (by positivity)
          _ = (2 * M) ^ (m + 1) * (Nat.factorial (m + 1) : ℝ) := by rw [pow_succ]; ring
      calc ‖((g s : ℂ))⁻¹‖ * ‖∑ j ∈ Finset.range (m + 1),
              ((Nat.choose (m + 1) (j + 1) : ℕ) : ℂ) *
                iteratedDeriv (j + 1) (fun t => (g t : ℂ)) s *
                iteratedDeriv (m - j) (fun t => ((g t : ℂ))⁻¹) s‖ ≤
            (1 / Λ) * ((2 * M) ^ (m + 1) * (Nat.factorial (m + 1) : ℝ)) :=
          mul_le_mul hinv_norm (hsum_le.trans hcomb) (norm_nonneg _) (by positivity)
        _ = (2 * M) ^ (m + 1) * (Nat.factorial (m + 1) : ℝ) / Λ := by ring

private lemma contDiffAt_deriv_o {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {n m : ℕ} {s : ℝ} (hf : ContDiffAt ℝ (n : WithTop ℕ∞) f s) (hmn : m + 1 ≤ n) :
    ContDiffAt ℝ (m : WithTop ℕ∞) (deriv f) s := by
  have hfd : ContDiffAt ℝ (m : WithTop ℕ∞) (fderiv ℝ f) s := hf.fderiv_right (by exact_mod_cast hmn)
  have heq : deriv f = fun t => (ContinuousLinearMap.apply ℝ E (1 : ℝ)) (fderiv ℝ f t) :=
    funext fun t => by simp [fderiv_apply_one_eq_deriv]
  rw [heq]
  exact hfd.continuousLinearMap_comp (ContinuousLinearMap.apply ℝ E (1 : ℝ))

/-- `N`-fold 1D oscillatory integration by parts on `[a, b]`:
If `F` vanishes to order `N` at endpoints `a, b` (e.g. supported in `(a, b)`),
`‖iteratedDeriv k F s‖ ≤ A_F` for `0 ≤ k ≤ N`, `|Ψ' s| ≥ Λ ≥ 1`, and
`‖iteratedDeriv (k + 1) Ψ s‖ ≤ M` for `1 ≤ k ≤ N`, then
`‖∫ s in a..b, F s * ePhase (Ψ s)‖ ≤ (b - a) * C_N(M) * A_F / Λ ^ N`. -/
private lemma oscillatory_1d_ibp_N
    {a b : ℝ} (hab : a ≤ b) (N : ℕ) :
    ∃ C_ibp : ℝ → ℝ,
      (∀ M, 1 ≤ M → 0 ≤ C_ibp M) ∧
      ∀ {F : ℝ → ℂ} {Ψ : ℝ → ℝ} {A_F Λ M : ℝ},
        0 ≤ A_F → 1 ≤ Λ → 1 ≤ M →
        (∀ s ∈ Set.Icc a b, ContDiffAt ℝ N F s) →
        (∀ s ∈ Set.Icc a b, ContDiffAt ℝ (N + 1) Ψ s) →
        (∀ k < N, iteratedDeriv k F a = 0 ∧ iteratedDeriv k F b = 0) →
        (∀ k ≤ N, ∀ s ∈ Set.Icc a b, ‖iteratedDeriv k F s‖ ≤ A_F) →
        (∀ s ∈ Set.Icc a b, Λ ≤ |deriv Ψ s|) →
        (∀ k, 1 ≤ k → k ≤ N → ∀ s ∈ Set.Icc a b, ‖iteratedDeriv (k + 1) Ψ s‖ ≤ M) →
        ‖∫ s in a..b, F s * ePhase (Ψ s)‖ ≤ (b - a) * C_ibp M * A_F / Λ ^ N := by
  induction N with
  | zero =>
    refine ⟨fun _ => 1, fun _ _ => zero_le_one, fun {F Ψ A_F Λ M} hAF hΛ _ hF hΨ _ hFbd _ _ => ?_⟩
    simp only [pow_zero, div_one, mul_one]
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b) (C := A_F)
      (f := fun s => F s * ePhase (Ψ s)) (fun s hs => by
        rw [Set.uIoc_of_le hab] at hs
        have hmem : s ∈ Set.Icc a b := Set.Ioc_subset_Icc_self hs
        rw [norm_mul, norm_ePhase_o, mul_one]
        exact hFbd 0 le_rfl s hmem)
    rw [abs_of_nonneg (sub_nonneg.mpr hab)] at hbd
    linarith
  | succ N ih =>
    obtain ⟨C_prev, hC_prev_nn, hih⟩ := ih
    let K_step : ℝ → ℝ := fun M =>
      ((N + 2 : ℕ) : ℝ) * (2 ^ (N + 1) : ℝ) * (2 * M) ^ (N + 1) * (Nat.factorial (N + 1) : ℝ)
    refine ⟨fun M => C_prev M * K_step M,
      fun M hM => mul_nonneg (hC_prev_nn M hM) (by dsimp only [K_step]; positivity),
      fun {F Ψ A_F Λ M} hAF hΛ hM hF hΨ hvan hFbd hΨlo hΨhi => ?_⟩
    have hΨ'_ne : ∀ s ∈ Set.Icc a b, deriv Ψ s ≠ 0 := fun s hs =>
      abs_pos.mp (lt_of_lt_of_le (by linarith) (hΨlo s hs))
    -- Apply one step of IBP to `F`
    have hF_d : ∀ s ∈ Set.Icc a b, ContDiffAt ℝ (N : WithTop ℕ∞) (deriv F) s := fun s hs =>
      contDiffAt_deriv_o (hF s hs) (by omega)
    have hΨ_d : ∀ s ∈ Set.Icc a b, ContDiffAt ℝ ((N + 1 : ℕ) : WithTop ℕ∞) (deriv Ψ) s := fun s hs =>
      contDiffAt_deriv_o (n := N + 2)
        (by
          have hcast : ((N + 2 : ℕ) : WithTop ℕ∞) = ((N + 1 : ℕ) : WithTop ℕ∞) + 1 := by
            push_cast; rfl
          rw [hcast]; exact hΨ s hs) (by omega)
    have hΨ_dd : ∀ s ∈ Set.Icc a b, ContDiffAt ℝ (N : WithTop ℕ∞) (deriv (deriv Ψ)) s := fun s hs =>
      contDiffAt_deriv_o (hΨ_d s hs) (by omega)
    have hstep := oscillatory_1d_ibp_step hab
      (fun s hs => (hF s hs).differentiableAt (by exact_mod_cast Nat.succ_ne_zero N))
      (fun s hs => (hF_d s hs).continuousAt.continuousWithinAt)
      (by simpa [iteratedDeriv_zero] using (hvan 0 (Nat.zero_lt_succ N)).1)
      (by simpa [iteratedDeriv_zero] using (hvan 0 (Nat.zero_lt_succ N)).2)
      (fun s hs => (hΨ s hs).differentiableAt (by exact_mod_cast (show N + 2 ≠ 0 by omega)))
      (fun s hs => (hΨ_d s hs).differentiableAt (by exact_mod_cast Nat.succ_ne_zero N))
      (fun s hs => (hΨ_dd s hs).continuousAt.continuousWithinAt)
      hΨ'_ne
    rw [hstep]
    let c : ℂ := 2 * (Real.pi : ℂ) * Complex.I
    let G : ℝ → ℂ := fun s => -(1 / c) * deriv (fun t => F t / ((deriv Ψ t : ℝ) : ℂ)) s
    have hinv_cd : ∀ s ∈ Set.Icc a b, ContDiffAt ℝ ((N + 1 : ℕ) : WithTop ℕ∞) (fun t => ((deriv Ψ t : ℝ) : ℂ)⁻¹) s :=
      fun s hs => ((hΨ_d s hs).continuousLinearMap_comp Complex.ofRealCLM).inv (Complex.ofReal_ne_zero.mpr (hΨ'_ne s hs))
    have hquot_cd : ∀ s ∈ Set.Icc a b, ContDiffAt ℝ ((N + 1 : ℕ) : WithTop ℕ∞) (fun t => F t / ((deriv Ψ t : ℝ) : ℂ)) s := by
      intro s hs
      have heq : (fun t => F t / ((deriv Ψ t : ℝ) : ℂ)) = fun t => F t * ((deriv Ψ t : ℝ) : ℂ)⁻¹ :=
        funext fun t => div_eq_mul_inv _ _
      rw [heq]; exact (hF s hs).mul (hinv_cd s hs)
    have hG_cd : ∀ s ∈ Set.Icc a b, ContDiffAt ℝ (N : WithTop ℕ∞) G s := fun s hs =>
      contDiffAt_const.mul (contDiffAt_deriv_o (hquot_cd s hs) (by omega))
    have hG_iter : ∀ k ≤ N, ∀ s ∈ Set.Icc a b,
        iteratedDeriv k G s = -(1 / c) * iteratedDeriv (k + 1) (fun t => F t * ((deriv Ψ t : ℝ) : ℂ)⁻¹) s := by
      intro k hk s hs
      have h1 : iteratedDeriv k G s = -(1 / c) * iteratedDeriv k (deriv (fun t => F t / ((deriv Ψ t : ℝ) : ℂ))) s := by
        dsimp only [G]
        exact iteratedDeriv_const_mul_field (-(1 / c)) _
      rw [h1, ← congrFun (iteratedDeriv_succ' (f := fun t => F t / ((deriv Ψ t : ℝ) : ℂ)) (n := k)) s]
      simp_rw [div_eq_mul_inv]
    -- Vanishing of `iteratedDeriv k G` at `a, b` for `k < N`
    have hG_van : ∀ k < N, iteratedDeriv k G a = 0 ∧ iteratedDeriv k G b = 0 := by
      intro k hk
      have hvan_pt : ∀ s ∈ Set.Icc a b, (∀ j ≤ k + 1, iteratedDeriv j F s = 0) → iteratedDeriv k G s = 0 := by
        intro s hs hFz
        rw [hG_iter k hk.le s hs]
        have hleib := iteratedDeriv_mul ((hF s hs).of_le (by exact_mod_cast (show k + 1 ≤ N + 1 by omega)))
          ((hinv_cd s hs).of_le (by exact_mod_cast (show k + 1 ≤ N + 1 by omega)))
        change iteratedDeriv (k + 1) (fun t => F t * ((deriv Ψ t : ℝ) : ℂ)⁻¹) s = _ at hleib
        rw [hleib, Finset.sum_eq_zero, mul_zero]
        intro j hj
        rw [hFz j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)), mul_zero, zero_mul]
      exact ⟨hvan_pt a (Set.left_mem_Icc.mpr hab) (fun j hj => (hvan j (by omega)).1),
        hvan_pt b (Set.right_mem_Icc.mpr hab) (fun j hj => (hvan j (by omega)).2)⟩
    -- Derivative bound `‖iteratedDeriv k G s‖ ≤ K_step M * A_F / Λ` for `k ≤ N`
    have hinv_bd : ∀ j ≤ N + 1, ∀ s ∈ Set.Icc a b,
        ‖iteratedDeriv j (fun t => ((deriv Ψ t : ℝ) : ℂ)⁻¹) s‖ ≤
          (2 * M) ^ j * (Nat.factorial j : ℝ) / Λ := by
      refine norm_iteratedDeriv_inv_ofReal_le hΛ hM (N + 1) hΨ_d hΨlo
        (fun k hk1 hkn s hs => by
          have heq : iteratedDeriv k (deriv Ψ) s = iteratedDeriv (k + 1) Ψ s :=
            (congrFun (iteratedDeriv_succ' (f := Ψ) (n := k)) s).symm
          rw [heq]; exact hΨhi k hk1 hkn s hs)
    have hc_inv_le : ‖-(1 / c)‖ ≤ 1 := by
      rw [norm_neg, norm_div, norm_one]
      dsimp only [c]
      rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
        Complex.norm_I, mul_one]
      exact div_le_one_of_le₀ (by linarith [Real.two_le_pi]) (by positivity)
    have hG_bd : ∀ k ≤ N, ∀ s ∈ Set.Icc a b, ‖iteratedDeriv k G s‖ ≤ K_step M * A_F / Λ := by
      intro k hk s hs
      rw [hG_iter k hk s hs, norm_mul]
      have hleib := norm_iteratedDeriv_mul_le
        ((hF s hs).of_le (by exact_mod_cast (show k + 1 ≤ N + 1 by omega)))
        ((hinv_cd s hs).of_le (by exact_mod_cast (show k + 1 ≤ N + 1 by omega)))
      refine (mul_le_mul_of_nonneg_right hc_inv_le (norm_nonneg _)).trans ?_
      rw [one_mul]
      refine hleib.trans ?_
      have hterm : ∀ j ∈ Finset.range (k + 2),
          (Nat.choose (k + 1) j : ℝ) * ‖iteratedDeriv j F s‖ *
            ‖iteratedDeriv (k + 1 - j) (fun t => ((deriv Ψ t : ℝ) : ℂ)⁻¹) s‖ ≤
          (2 ^ (N + 1) : ℝ) * (2 * M) ^ (N + 1) * (Nat.factorial (N + 1) : ℝ) * A_F / Λ := by
        intro j hj
        have hj_le : j ≤ k + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hch : (Nat.choose (k + 1) j : ℝ) ≤ (2 ^ (N + 1) : ℝ) := by
          have h1 : Nat.choose (k + 1) j ≤ 2 ^ (k + 1) := Nat.choose_le_two_pow (k + 1) j
          have h2 : 2 ^ (k + 1) ≤ 2 ^ (N + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
          exact_mod_cast h1.trans h2
        have hFj : ‖iteratedDeriv j F s‖ ≤ A_F := hFbd j (by omega) s hs
        have hIj := hinv_bd (k + 1 - j) (by omega) s hs
        have hpow_le : (2 * M) ^ (k + 1 - j) ≤ (2 * M) ^ (N + 1) :=
          pow_le_pow_right₀ (by linarith) (by omega)
        have hfac_le : (Nat.factorial (k + 1 - j) : ℝ) ≤ (Nat.factorial (N + 1) : ℝ) := by
          exact_mod_cast Nat.factorial_le (by omega : k + 1 - j ≤ N + 1)
        have hIj' : ‖iteratedDeriv (k + 1 - j) (fun t => ((deriv Ψ t : ℝ) : ℂ)⁻¹) s‖ ≤
            (2 * M) ^ (N + 1) * (Nat.factorial (N + 1) : ℝ) / Λ :=
          hIj.trans (div_le_div_of_nonneg_right
            (mul_le_mul hpow_le hfac_le (Nat.cast_nonneg _) (by positivity)) (by linarith))
        calc (Nat.choose (k + 1) j : ℝ) * ‖iteratedDeriv j F s‖ *
              ‖iteratedDeriv (k + 1 - j) (fun t => ((deriv Ψ t : ℝ) : ℂ)⁻¹) s‖ ≤
            (2 ^ (N + 1) : ℝ) * A_F * ((2 * M) ^ (N + 1) * (Nat.factorial (N + 1) : ℝ) / Λ) :=
          mul_le_mul (mul_le_mul hch hFj (norm_nonneg _) (by positivity)) hIj' (norm_nonneg _) (by positivity)
          _ = (2 ^ (N + 1) : ℝ) * (2 * M) ^ (N + 1) * (Nat.factorial (N + 1) : ℝ) * A_F / Λ := by ring
      calc ∑ j ∈ Finset.range (k + 2), _ ≤
            ∑ _j ∈ Finset.range (k + 2),
              ((2 ^ (N + 1) : ℝ) * (2 * M) ^ (N + 1) * (Nat.factorial (N + 1) : ℝ) * A_F / Λ) :=
          Finset.sum_le_sum hterm
        _ = ((k + 2 : ℕ) : ℝ) * ((2 ^ (N + 1) : ℝ) * (2 * M) ^ (N + 1) * (Nat.factorial (N + 1) : ℝ) * A_F / Λ) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ ((N + 2 : ℕ) : ℝ) * ((2 ^ (N + 1) : ℝ) * (2 * M) ^ (N + 1) * (Nat.factorial (N + 1) : ℝ) * A_F / Λ) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact_mod_cast (show k + 2 ≤ N + 2 by omega)
        _ = K_step M * A_F / Λ := by dsimp only [K_step]; ring
    -- Apply induction hypothesis to `G`
    have hrec := hih (F := G) (Ψ := Ψ) (A_F := K_step M * A_F / Λ) (Λ := Λ) (M := M)
      (by dsimp only [K_step]; positivity) hΛ hM hG_cd
      (fun s hs => (hΨ s hs).of_le (by exact_mod_cast (show N + 1 ≤ N + 2 by omega)))
      hG_van hG_bd hΨlo (fun k hk1 hkn s hs => hΨhi k hk1 (by omega) s hs)
    refine hrec.trans (le_of_eq ?_)
    rw [pow_succ]; ring

/-! ### Part 2: Non-heavy `H_0`-cube summation in `ℝ^4` with `(1 + ‖W - W'‖)^{-6}` decay -/

/-- Cube-shell count in `ℤ^4`: the number of `c : (Fin 3 → ℤ) × ℤ` with `max_j |c_j| ≤ l`
is `(2l + 1)^4`. -/
private lemma card_cubeIdx_box (l : ℕ) :
    ((Fintype.piFinset (fun _ : Fin 3 => Finset.Icc (-(l : ℤ)) (l : ℤ))) ×ˢ
      Finset.Icc (-(l : ℤ)) (l : ℤ)).card = (2 * l + 1) ^ 4 := by
  rw [Finset.card_product, Fintype.card_piFinset]
  have h1 : (Finset.Icc (-(l : ℤ)) (l : ℤ)).card = 2 * l + 1 := by
    rw [Int.card_Icc]; omega
  simp [h1]; ring

/-- Elementary convergent tail sum `∑_{l ≥ 0} (2l + 3)^4 / (1 + l)^6 ≤ 2000`. -/
private lemma sum_shell_decay6_le (L : ℕ) :
    ∑ l ∈ Finset.range L, ((2 * l + 3 : ℕ) : ℝ) ^ 4 / (1 + (l : ℝ)) ^ 6 ≤ 2000 := by
  have hterm : ∀ l : ℕ, ((2 * l + 3 : ℕ) : ℝ) ^ 4 / (1 + (l : ℝ)) ^ 6 ≤ 81 / ((l + 1 : ℕ) : ℝ) ^ 2 := by
    intro l
    have h1 : ((2 * l + 3 : ℕ) : ℝ) ≤ 3 * ((l + 1 : ℕ) : ℝ) := by push_cast; linarith
    have h2 : ((2 * l + 3 : ℕ) : ℝ) ^ 4 ≤ 81 * ((l + 1 : ℕ) : ℝ) ^ 4 := by
      calc ((2 * l + 3 : ℕ) : ℝ) ^ 4 ≤ (3 * ((l + 1 : ℕ) : ℝ)) ^ 4 :=
            pow_le_pow_left₀ (by positivity) h1 4
        _ = 81 * ((l + 1 : ℕ) : ℝ) ^ 4 := by ring
    have hden : 1 + (l : ℝ) = ((l + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [hden]
    have hpos : (0 : ℝ) < ((l + 1 : ℕ) : ℝ) := by positivity
    calc ((2 * l + 3 : ℕ) : ℝ) ^ 4 / ((l + 1 : ℕ) : ℝ) ^ 6 ≤
          (81 * ((l + 1 : ℕ) : ℝ) ^ 4) / ((l + 1 : ℕ) : ℝ) ^ 6 :=
        div_le_div_of_nonneg_right h2 (by positivity)
      _ = 81 / ((l + 1 : ℕ) : ℝ) ^ 2 := by field_simp [hpos.ne']
  have hinv_sq : ∑ l ∈ Finset.range L, (1 : ℝ) / ((l + 1 : ℕ) : ℝ) ^ 2 ≤ 2 := by
    induction L with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ]
      cases m with
      | zero => norm_num
      | succ k =>
        -- Telescope `1 / (k + 2)^2 ≤ 1 / (k + 1) - 1 / (k + 2)`
        have htel : ∀ n : ℕ, ∑ l ∈ Finset.range (n + 1), (1 : ℝ) / ((l + 1 : ℕ) : ℝ) ^ 2 ≤
            2 - 1 / ((n + 1 : ℕ) : ℝ) := by
          intro n
          induction n with
          | zero => norm_num
          | succ p ihp =>
            rw [Finset.sum_range_succ]
            have hstep : (1 : ℝ) / ((p + 2 : ℕ) : ℝ) ^ 2 ≤
                1 / ((p + 1 : ℕ) : ℝ) - 1 / ((p + 2 : ℕ) : ℝ) := by
              have h1 : (0 : ℝ) < ((p + 1 : ℕ) : ℝ) := by positivity
              have h2 : (0 : ℝ) < ((p + 2 : ℕ) : ℝ) := by positivity
              rw [div_sub_div _ _ h1.ne' h2.ne', div_le_div_iff₀ (by positivity) (by positivity)]
              push_cast; nlinarith
            linarith
        have htel_k := htel (k + 1)
        rw [Finset.sum_range_succ] at htel_k
        have hpos : (0 : ℝ) < 1 / ((k + 1 + 1 : ℕ) : ℝ) := by positivity
        linarith
  calc ∑ l ∈ Finset.range L, ((2 * l + 3 : ℕ) : ℝ) ^ 4 / (1 + (l : ℝ)) ^ 6 ≤
        ∑ l ∈ Finset.range L, 81 / ((l + 1 : ℕ) : ℝ) ^ 2 := Finset.sum_le_sum fun l _ => hterm l
    _ = 81 * ∑ l ∈ Finset.range L, 1 / ((l + 1 : ℕ) : ℝ) ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => by ring
    _ ≤ 81 * 2 := mul_le_mul_of_nonneg_left hinv_sq (by norm_num)
    _ ≤ 2000 := by norm_num

set_option maxHeartbeats 400000 in
/-- Non-heavy `H_0`-cube summation in `Param 3 = Space 3 × ℝ`:
If every `H_0`-cube (`H_0 ≥ 1`) has total `α`-weight at most `M_cube`, then for any `W₀ : Param 3`,
`∑ i ∈ Iset, α i * (1 + ‖W₀ - W i‖) ^ (-6) ≤ 2000 * M_cube`. -/
private lemma sum_nonheavy_cubes_decay6
    {ι : Type*} [DecidableEq ι] (Iset : Finset ι)
    (W : ι → Param 3) (α : ι → ℝ) (hα : ∀ i ∈ Iset, 0 ≤ α i)
    {H₀ M_cube : ℝ} (hH₀ : 1 ≤ H₀) (hM_cube : 0 ≤ M_cube)
    (hcube_bd : ∀ c : (Fin 3 → ℤ) × ℤ,
      ∑ i ∈ Iset.filter (fun i =>
        (∀ j : Fin 3, (c.1 j : ℝ) * H₀ ≤ (W i).1 j ∧ (W i).1 j < ((c.1 j : ℝ) + 1) * H₀) ∧
        ((c.2 : ℝ) * H₀ ≤ (W i).2 ∧ (W i).2 < ((c.2 : ℝ) + 1) * H₀)), α i ≤ M_cube)
    (W₀ : Param 3) :
    ∑ i ∈ Iset, α i / (1 + ‖W₀ - W i‖) ^ 6 ≤ 2000 * M_cube := by
  have hH₀_pos : 0 < H₀ := by linarith
  let cIdx : Param 3 → (Fin 3 → ℤ) × ℤ := fun P =>
    (fun j : Fin 3 => ⌊P.1 j / H₀⌋, ⌊P.2 / H₀⌋)
  let c₀ := cIdx W₀
  let shells : Finset ((Fin 3 → ℤ) × ℤ) := Iset.image (fun i => cIdx (W i))
  -- Group `Iset` by `cIdx (W i)`
  have hgroup : ∑ i ∈ Iset, α i / (1 + ‖W₀ - W i‖) ^ 6 =
      ∑ c ∈ shells, ∑ i ∈ Iset.filter (fun i => cIdx (W i) = c), α i / (1 + ‖W₀ - W i‖) ^ 6 := by
    exact (Finset.sum_fiberwise_of_maps_to (fun i hi => Finset.mem_image_of_mem _ hi) _).symm
  -- Distance lower bound from `cIdx (W i) = c` to `c₀ = cIdx W₀`
  let ldist : (Fin 3 → ℤ) × ℤ → ℕ := fun c =>
    max (max (max (c.1 0 - c₀.1 0).natAbs (c.1 1 - c₀.1 1).natAbs) (c.1 2 - c₀.1 2).natAbs)
      (c.2 - c₀.2).natAbs
  have hdist_ge : ∀ (c : (Fin 3 → ℤ) × ℤ) (i : ι), cIdx (W i) = c →
      ((ldist c - 1 : ℕ) : ℝ) ≤ ‖W₀ - W i‖ := by
    intro c i hci
    have hcoord_gap : ∀ (a b : ℝ) (m₁ m₂ : ℤ),
        m₁ = ⌊a / H₀⌋ → m₂ = ⌊b / H₀⌋ →
        (((m₂ - m₁).natAbs - 1 : ℕ) : ℝ) ≤ |a - b| := by
      intro a b m₁ m₂ hm₁ hm₂
      have ha1 : (m₁ : ℝ) * H₀ ≤ a := by rw [hm₁, ← le_div_iff₀ hH₀_pos]; exact Int.floor_le _
      have ha2 : a < ((m₁ : ℝ) + 1) * H₀ := by rw [hm₁, ← div_lt_iff₀ hH₀_pos]; exact Int.lt_floor_add_one _
      have hb1 : (m₂ : ℝ) * H₀ ≤ b := by rw [hm₂, ← le_div_iff₀ hH₀_pos]; exact Int.floor_le _
      have hb2 : b < ((m₂ : ℝ) + 1) * H₀ := by rw [hm₂, ← div_lt_iff₀ hH₀_pos]; exact Int.lt_floor_add_one _
      by_cases h0 : (m₂ - m₁).natAbs ≤ 1
      · have : (m₂ - m₁).natAbs - 1 = 0 := by omega
        rw [this]; simp [abs_nonneg]
      · push Not at h0
        have hcast : (((m₂ - m₁).natAbs - 1 : ℕ) : ℝ) = ((m₂ - m₁).natAbs : ℝ) - 1 := by
          have : 1 ≤ (m₂ - m₁).natAbs := by omega
          rw [Nat.cast_sub this, Nat.cast_one]
        rw [hcast]
        have habs : ((m₂ - m₁).natAbs : ℝ) = |(m₂ : ℝ) - (m₁ : ℝ)| := by
          rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs, Int.cast_sub]
        rw [habs]
        have hgap : (|(m₂ : ℝ) - (m₁ : ℝ)| - 1) * H₀ ≤ |a - b| := by
          rcases le_or_gt (m₁ : ℝ) (m₂ : ℝ) with hle | hgt
          · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
            have hle_z : m₁ ≤ m₂ := by exact_mod_cast hle
            have hlt : a < b := by
              have hm_gap : (m₁ : ℝ) + 1 ≤ (m₂ : ℝ) := by
                have : m₁ + 1 ≤ m₂ := by omega
                exact_mod_cast this
              nlinarith [hH₀_pos]
            rw [abs_of_neg (sub_neg.mpr hlt)]
            nlinarith
          · rw [abs_of_neg (sub_neg.mpr hgt)]
            have hlt_z : m₂ < m₁ := by exact_mod_cast hgt
            have hlt : b < a := by
              have hm_gap : (m₂ : ℝ) + 1 ≤ (m₁ : ℝ) := by
                have : m₂ + 1 ≤ m₁ := by omega
                exact_mod_cast this
              nlinarith [hH₀_pos]
            rw [abs_of_pos (sub_pos.mpr hlt)]
            nlinarith
        have hnn : 0 ≤ |(m₂ : ℝ) - (m₁ : ℝ)| - 1 := by
          have : (1 : ℝ) ≤ ((m₂ - m₁).natAbs : ℝ) := by exact_mod_cast (show 1 ≤ (m₂ - m₁).natAbs by omega)
          linarith
        nlinarith [hH₀, hgap]
    have hnorm_ge_1 : ∀ j : Fin 3, |W₀.1 j - (W i).1 j| ≤ ‖W₀ - W i‖ := fun j => by
      have hsub : W₀.1 j - (W i).1 j = (W₀ - W i).1 j := by simp
      rw [hsub]
      exact (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (W₀ - W i).1 j).trans (norm_fst_le (W₀ - W i))
    have hnorm_ge_2 : |W₀.2 - (W i).2| ≤ ‖W₀ - W i‖ :=
      Real.norm_eq_abs _ ▸ norm_snd_le (W₀ - W i)
    have hc0 : c.1 0 = ⌊(W i).1 0 / H₀⌋ := (congrArg (fun p => p.1 0) hci).symm
    have hc1 : c.1 1 = ⌊(W i).1 1 / H₀⌋ := (congrArg (fun p => p.1 1) hci).symm
    have hc2 : c.1 2 = ⌊(W i).1 2 / H₀⌋ := (congrArg (fun p => p.1 2) hci).symm
    have hc3 : c.2 = ⌊(W i).2 / H₀⌋ := (congrArg Prod.snd hci).symm
    have h0 := hcoord_gap (W₀.1 0) ((W i).1 0) (c₀.1 0) (c.1 0) rfl hc0
    have h1 := hcoord_gap (W₀.1 1) ((W i).1 1) (c₀.1 1) (c.1 1) rfl hc1
    have h2 := hcoord_gap (W₀.1 2) ((W i).1 2) (c₀.1 2) (c.1 2) rfl hc2
    have h3 := hcoord_gap W₀.2 (W i).2 c₀.2 c.2 rfl hc3
    have hmax : (ldist c - 1 : ℕ) =
        max (max (max ((c.1 0 - c₀.1 0).natAbs - 1) ((c.1 1 - c₀.1 1).natAbs - 1))
          ((c.1 2 - c₀.1 2).natAbs - 1)) ((c.2 - c₀.2).natAbs - 1) := by
      have hsub_max : ∀ a b : ℕ, max a b - 1 = max (a - 1) (b - 1) := fun a b => by omega
      simp only [ldist, hsub_max]
    rw [hmax]
    simp only [Nat.cast_max, max_le_iff]
    exact ⟨⟨⟨h0.trans (hnorm_ge_1 0), h1.trans (hnorm_ge_1 1)⟩, h2.trans (hnorm_ge_1 2)⟩, h3.trans hnorm_ge_2⟩
  have hfilter_eq : ∀ c : (Fin 3 → ℤ) × ℤ,
      Iset.filter (fun i => cIdx (W i) = c) =
      Iset.filter (fun i =>
        (∀ j : Fin 3, (c.1 j : ℝ) * H₀ ≤ (W i).1 j ∧ (W i).1 j < ((c.1 j : ℝ) + 1) * H₀) ∧
        ((c.2 : ℝ) * H₀ ≤ (W i).2 ∧ (W i).2 < ((c.2 : ℝ) + 1) * H₀)) := by
    intro c
    refine Finset.filter_congr fun i _ => ?_
    have hiff : ∀ (x : ℝ) (m : ℤ), ⌊x / H₀⌋ = m ↔ ((m : ℝ) * H₀ ≤ x ∧ x < ((m : ℝ) + 1) * H₀) := by
      intro x m
      rw [Int.floor_eq_iff, le_div_iff₀ hH₀_pos, div_lt_iff₀ hH₀_pos]
    constructor
    · intro h
      refine ⟨fun j => (hiff _ _).mp (congrArg (fun p => p.1 j) h),
        (hiff _ _).mp (congrArg Prod.snd h)⟩
    · rintro ⟨h1, h2⟩
      exact Prod.ext (funext fun j => (hiff _ _).mpr (h1 j)) ((hiff _ _).mpr h2)
  have hcube_term : ∀ c ∈ shells,
      ∑ i ∈ Iset.filter (fun i => cIdx (W i) = c), α i / (1 + ‖W₀ - W i‖) ^ 6 ≤
        M_cube / (1 + ((ldist c - 1 : ℕ) : ℝ)) ^ 6 := by
    intro c _
    have hpt : ∀ i ∈ Iset.filter (fun i => cIdx (W i) = c),
        α i / (1 + ‖W₀ - W i‖) ^ 6 ≤ α i / (1 + ((ldist c - 1 : ℕ) : ℝ)) ^ 6 := by
      intro i hi
      have hmem := Finset.mem_filter.mp hi
      exact div_le_div_of_nonneg_left (hα i hmem.1) (by positivity)
        (pow_le_pow_left₀ (by positivity) (by linarith [hdist_ge c i hmem.2]) 6)
    calc ∑ i ∈ Iset.filter (fun i => cIdx (W i) = c), α i / (1 + ‖W₀ - W i‖) ^ 6 ≤
          ∑ i ∈ Iset.filter (fun i => cIdx (W i) = c), α i / (1 + ((ldist c - 1 : ℕ) : ℝ)) ^ 6 :=
        Finset.sum_le_sum hpt
      _ = (∑ i ∈ Iset.filter (fun i => cIdx (W i) = c), α i) / (1 + ((ldist c - 1 : ℕ) : ℝ)) ^ 6 := by
        rw [Finset.sum_div]
      _ ≤ M_cube / (1 + ((ldist c - 1 : ℕ) : ℝ)) ^ 6 := by
        rw [hfilter_eq c]
        exact div_le_div_of_nonneg_right (hcube_bd c) (by positivity)
  rw [hgroup]
  refine (Finset.sum_le_sum hcube_term).trans ?_
  -- Group `shells` by `k := ldist c - 1`
  let L : ℕ := shells.sup (fun c => ldist c - 1) + 1
  have hshell_group : ∑ c ∈ shells, M_cube / (1 + ((ldist c - 1 : ℕ) : ℝ)) ^ 6 =
      ∑ l ∈ Finset.range L, ∑ c ∈ shells.filter (fun c => ldist c - 1 = l), M_cube / (1 + (l : ℝ)) ^ 6 := by
    rw [← Finset.sum_fiberwise_of_maps_to
      (g := fun c => ldist c - 1) (t := Finset.range L)
      (fun c hc => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := fun c => ldist c - 1) hc)))]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun c hc => ?_
    rw [(Finset.mem_filter.mp hc).2]
  rw [hshell_group]
  have hcard_shell : ∀ l : ℕ, (shells.filter (fun c => ldist c - 1 = l)).card ≤ (2 * l + 3) ^ 4 := by
    intro l
    let shiftBox : Finset ((Fin 3 → ℤ) × ℤ) :=
      ((Fintype.piFinset (fun j : Fin 3 => Finset.Icc (c₀.1 j - (l + 1 : ℤ)) (c₀.1 j + (l + 1 : ℤ)))) ×ˢ
        Finset.Icc (c₀.2 - (l + 1 : ℤ)) (c₀.2 + (l + 1 : ℤ)))
    have hsub : shells.filter (fun c => ldist c - 1 = l) ⊆ shiftBox := by
      intro c hc
      have hld : ldist c ≤ l + 1 := by have := (Finset.mem_filter.mp hc).2; omega
      have h0 : (c.1 0 - c₀.1 0).natAbs ≤ l + 1 := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)) hld
      have h1 : (c.1 1 - c₀.1 1).natAbs ≤ l + 1 := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)) hld
      have h2 : (c.1 2 - c₀.1 2).natAbs ≤ l + 1 := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hld
      have h3 : (c.2 - c₀.2).natAbs ≤ l + 1 := le_trans (le_max_right _ _) hld
      have hnat : ∀ (z : ℤ) (n : ℕ), z.natAbs ≤ n → -(n : ℤ) ≤ z ∧ z ≤ (n : ℤ) := fun z n h => by
        cases z <;> simp at h ⊢ <;> omega
      have h0' := hnat _ _ h0
      have h1' := hnat _ _ h1
      have h2' := hnat _ _ h2
      have h3' := hnat _ _ h3
      push_cast at h0' h1' h2' h3'
      simp only [shiftBox, Finset.mem_product, Fintype.mem_piFinset, Finset.mem_Icc]
      refine ⟨fun j => ?_, by linarith [h3'.1], by linarith [h3'.2]⟩
      fin_cases j
      · change c₀.1 0 - (l + 1 : ℤ) ≤ c.1 0 ∧ c.1 0 ≤ c₀.1 0 + (l + 1 : ℤ)
        exact ⟨by linarith [h0'.1], by linarith [h0'.2]⟩
      · change c₀.1 1 - (l + 1 : ℤ) ≤ c.1 1 ∧ c.1 1 ≤ c₀.1 1 + (l + 1 : ℤ)
        exact ⟨by linarith [h1'.1], by linarith [h1'.2]⟩
      · change c₀.1 2 - (l + 1 : ℤ) ≤ c.1 2 ∧ c.1 2 ≤ c₀.1 2 + (l + 1 : ℤ)
        exact ⟨by linarith [h2'.1], by linarith [h2'.2]⟩
    have hcard_box : shiftBox.card = (2 * l + 3) ^ 4 := by
      dsimp only [shiftBox]
      rw [Finset.card_product, Fintype.card_piFinset]
      have h1 : ∀ a : ℤ, (Finset.Icc (a - (l + 1 : ℤ)) (a + (l + 1 : ℤ))).card = 2 * l + 3 := fun a => by
        rw [Int.card_Icc]; omega
      simp [h1]; ring
    exact (Finset.card_le_card hsub).trans hcard_box.le
  calc ∑ l ∈ Finset.range L, ∑ c ∈ shells.filter (fun c => ldist c - 1 = l), M_cube / (1 + (l : ℝ)) ^ 6 =
        ∑ l ∈ Finset.range L, ((shells.filter (fun c => ldist c - 1 = l)).card : ℝ) * (M_cube / (1 + (l : ℝ)) ^ 6) := by
        refine Finset.sum_congr rfl fun l _ => by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ l ∈ Finset.range L, ((2 * l + 3 : ℕ) : ℝ) ^ 4 * (M_cube / (1 + (l : ℝ)) ^ 6) := by
        refine Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact_mod_cast hcard_shell l
    _ = M_cube * ∑ l ∈ Finset.range L, ((2 * l + 3 : ℕ) : ℝ) ^ 4 / (1 + (l : ℝ)) ^ 6 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => by ring
    _ ≤ M_cube * 2000 := mul_le_mul_of_nonneg_left (sum_shell_decay6_le L) hM_cube
    _ = 2000 * M_cube := by ring


end S3Osc

namespace S3Taylor

private lemma ePhase_add_t (a b : ℝ) : ePhase (a + b) = ePhase a * ePhase b := by
  unfold ePhase; push_cast; rw [← Complex.exp_add]; congr 1; ring

private lemma norm_ePhase_t (a : ℝ) : ‖ePhase a‖ = 1 := by
  unfold ePhase
  have harg : 2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) = ((2 * Real.pi * a : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]

private lemma continuous_ePhase_t : Continuous ePhase := by
  unfold ePhase
  exact Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)

/-! ### Part 1: Smooth 1D Partition of Unity over `ℤ` -/

/-- Smooth 1D partition of unity `ζ : ℝ → ℝ` supported in `(-5/4, 5/4)` with
`∑_{n ∈ Icc (⌊x⌋ - 2) (⌊x⌋ + 2)} ζ (x - n) = 1` for every `x : ℝ`. -/
private lemma exists_partition_unity_Z :
    ∃ ζ : ℝ → ℝ,
      ContDiff ℝ (∞ : WithTop ℕ∞) ζ ∧
      (∀ x, 0 ≤ ζ x ∧ ζ x ≤ 1) ∧
      (∀ x, ζ x ≠ 0 → |x| < 5 / 4) ∧
      (∀ x, ∑ n ∈ Finset.Icc (⌊x⌋ - 2) (⌊x⌋ + 2), ζ (x - (n : ℝ)) = 1) ∧
      (∀ (N : ℕ) (x : ℝ), |x| ≤ (N : ℝ) - 2 →
        ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ζ (x - (n : ℝ)) = 1) := by
  let b : ContDiffBump (0 : ℝ) := ⟨3 / 4, 5 / 4, by norm_num, by norm_num⟩
  let b₂ : ContDiffBump (0 : ℝ) := ⟨5 / 4, 3 / 2, by norm_num, by norm_num⟩
  let sumB : ℝ → ℝ := fun x => ∑ k ∈ Finset.Icc (-3 : ℤ) 3, b (x - (k : ℝ))
  let denom0 : ℝ → ℝ := fun x => (1 - b₂ x) + sumB x
  have hb_supp : ∀ y : ℝ, b y ≠ 0 → |y| < 5 / 4 := by
    intro y hy
    have hm : y ∈ Function.support (b : ℝ → ℝ) := hy
    rw [b.support_eq, Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hm
    exact hm
  have hb_one : ∀ y : ℝ, |y| ≤ 3 / 4 → b y = 1 := fun y hy =>
    b.one_of_mem_closedBall (by rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]; exact hy)
  have hb2_one : ∀ y : ℝ, |y| ≤ 5 / 4 → b₂ y = 1 := fun y hy =>
    b₂.one_of_mem_closedBall (by rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]; exact hy)
  have hb2_supp : ∀ y : ℝ, b₂ y ≠ 0 → |y| < 3 / 2 := by
    intro y hy
    have hm : y ∈ Function.support (b₂ : ℝ → ℝ) := hy
    rw [b₂.support_eq, Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hm
    exact hm
  have hsumB_ge1 : ∀ x : ℝ, |x| < 3 / 2 → 1 ≤ sumB x := by
    intro x hx
    have hfl : (⌊x⌋ : ℝ) ≤ x ∧ x < (⌊x⌋ : ℝ) + 1 := ⟨Int.floor_le x, Int.lt_floor_add_one x⟩
    have hfl_bd : -2 ≤ ⌊x⌋ ∧ ⌊x⌋ ≤ 1 := by
      have hab := abs_lt.mp hx
      constructor
      · exact Int.le_floor.mpr (by push_cast; linarith)
      · have : ⌊x⌋ < 2 := Int.floor_lt.mpr (by push_cast; linarith)
        omega
    rcases le_or_gt (x - (⌊x⌋ : ℝ)) (1 / 2) with hle | hgt
    · have hmem : ⌊x⌋ ∈ Finset.Icc (-3 : ℤ) 3 := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have h1 : b (x - (⌊x⌋ : ℝ)) = 1 := hb_one _ (by rw [abs_of_nonneg (by linarith)]; linarith)
      calc (1 : ℝ) = b (x - (⌊x⌋ : ℝ)) := h1.symm
        _ ≤ sumB x := Finset.single_le_sum (f := fun k : ℤ => b (x - (k : ℝ))) (fun _ _ => b.nonneg) hmem
    · have hmem : ⌊x⌋ + 1 ∈ Finset.Icc (-3 : ℤ) 3 := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have h1 : b (x - ((⌊x⌋ + 1 : ℤ) : ℝ)) = 1 := hb_one _ (by
        push_cast; rw [abs_le]; constructor <;> linarith)
      calc (1 : ℝ) = b (x - ((⌊x⌋ + 1 : ℤ) : ℝ)) := h1.symm
        _ ≤ sumB x := Finset.single_le_sum (f := fun k : ℤ => b (x - (k : ℝ))) (fun _ _ => b.nonneg) hmem
  have hdenom_ge1 : ∀ x : ℝ, 1 ≤ denom0 x := by
    intro x
    dsimp only [denom0]
    by_cases hlt : |x| < 3 / 2
    · have h1 := hsumB_ge1 x hlt
      have h2 : 0 ≤ 1 - b₂ x := sub_nonneg.mpr b₂.le_one
      linarith
    · have hb2_0 : b₂ x = 0 := by by_contra hne; exact hlt (hb2_supp x hne)
      have hsum_nn : 0 ≤ sumB x := Finset.sum_nonneg fun _ _ => b.nonneg
      rw [hb2_0]; linarith
  have hdenom_eq : ∀ x : ℝ, |x| ≤ 5 / 4 → denom0 x = sumB x := by
    intro x hx; dsimp only [denom0]; rw [hb2_one x hx, sub_self, zero_add]
  let ζ : ℝ → ℝ := fun x => b x / denom0 x
  have hsumB_cd : ContDiff ℝ (∞ : WithTop ℕ∞) sumB :=
    ContDiff.sum fun k _ => b.contDiff.comp (contDiff_id.sub contDiff_const)
  have hdenom_cd : ContDiff ℝ (∞ : WithTop ℕ∞) denom0 :=
    (contDiff_const.sub b₂.contDiff).add hsumB_cd
  have hζ_cd : ContDiff ℝ (∞ : WithTop ℕ∞) ζ :=
    b.contDiff.div hdenom_cd fun x => by linarith [hdenom_ge1 x]
  -- Helper: for any `x`, the sum of `b(x - m)` over `Icc (⌊x⌋ - 2) (⌊x⌋ + 2)` is `≥ 1` and equals `denom0 (x - n)` whenever `|x - n| < 5/4`
  have hD_eq : ∀ (x : ℝ) (n : ℤ), |x - (n : ℝ)| < 5 / 4 →
      denom0 (x - (n : ℝ)) = ∑ m ∈ Finset.Icc (⌊x⌋ - 2) (⌊x⌋ + 2), b (x - (m : ℝ)) := by
    intro x n hn
    rw [hdenom_eq _ hn.le]
    dsimp only [sumB]
    -- Reindex `k ↦ n + k` and compare with `Icc (⌊x⌋ - 2) (⌊x⌋ + 2)` via support of `b`
    have hreindex : ∑ k ∈ Finset.Icc (-3 : ℤ) 3, b (x - (n : ℝ) - (k : ℝ)) =
        ∑ m ∈ Finset.Icc (n - 3) (n + 3), b (x - (m : ℝ)) := by
      refine Finset.sum_bij (fun k _ => n + k) ?_ ?_ ?_ ?_
      · intro k hk; rw [Finset.mem_Icc] at hk ⊢; omega
      · intro k₁ _ k₂ _ heq; omega
      · intro m hm; rw [Finset.mem_Icc] at hm
        refine ⟨m - n, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro k _; push_cast; ring_nf
    rw [hreindex]
    let S₁ := Finset.Icc (n - 3) (n + 3)
    let S₂ := Finset.Icc (⌊x⌋ - 2) (⌊x⌋ + 2)
    have hfl : (⌊x⌋ : ℝ) ≤ x ∧ x < (⌊x⌋ : ℝ) + 1 := ⟨Int.floor_le x, Int.lt_floor_add_one x⟩
    have hsupp_in1 : ∀ m : ℤ, b (x - (m : ℝ)) ≠ 0 → m ∈ S₁ := by
      intro m hm
      have hxm : |x - (m : ℝ)| < 5 / 4 := hb_supp _ hm
      have hdiff : |(m : ℝ) - (n : ℝ)| < 5 / 2 := by
        have : (m : ℝ) - (n : ℝ) = (x - (n : ℝ)) - (x - (m : ℝ)) := by ring
        rw [this]
        calc |(x - (n : ℝ)) - (x - (m : ℝ))| ≤ |x - (n : ℝ)| + |x - (m : ℝ)| := abs_sub _ _
          _ < 5 / 4 + 5 / 4 := add_lt_add hn hxm
          _ = 5 / 2 := by norm_num
      have hab := abs_lt.mp hdiff
      have h1 : n - 3 ≤ m := by
        have : (n - 3 : ℤ) < m := by exact_mod_cast (by push_cast; linarith : ((n - 3 : ℤ) : ℝ) < (m : ℝ))
        omega
      have h2 : m ≤ n + 3 := by
        have : m < (n + 3 : ℤ) := by exact_mod_cast (by push_cast; linarith : (m : ℝ) < ((n + 3 : ℤ) : ℝ))
        omega
      exact Finset.mem_Icc.mpr ⟨h1, h2⟩
    have hsupp_in2 : ∀ m : ℤ, b (x - (m : ℝ)) ≠ 0 → m ∈ S₂ := by
      intro m hm
      have hxm := abs_lt.mp (hb_supp _ hm)
      have h1 : ⌊x⌋ - 2 ≤ m := by
        have : (⌊x⌋ - 2 : ℤ) < m := by exact_mod_cast (by push_cast; linarith : ((⌊x⌋ - 2 : ℤ) : ℝ) < (m : ℝ))
        omega
      have h2 : m ≤ ⌊x⌋ + 2 := by
        have : m < (⌊x⌋ + 3 : ℤ) := by exact_mod_cast (by push_cast; linarith : (m : ℝ) < ((⌊x⌋ + 3 : ℤ) : ℝ))
        omega
      exact Finset.mem_Icc.mpr ⟨h1, h2⟩
    have hsub1 : ∑ m ∈ S₁, b (x - (m : ℝ)) = ∑ m ∈ S₁ ∪ S₂, b (x - (m : ℝ)) :=
      Finset.sum_subset Finset.subset_union_left fun m _ hm1 => by
        by_contra hne; exact hm1 (hsupp_in1 m hne)
    have hsub2 : ∑ m ∈ S₂, b (x - (m : ℝ)) = ∑ m ∈ S₁ ∪ S₂, b (x - (m : ℝ)) :=
      Finset.sum_subset Finset.subset_union_right fun m _ hm2 => by
        by_contra hne; exact hm2 (hsupp_in2 m hne)
    rw [hsub1, ← hsub2]
  have hD_pos : ∀ x : ℝ, 0 < ∑ m ∈ Finset.Icc (⌊x⌋ - 2) (⌊x⌋ + 2), b (x - (m : ℝ)) := by
    intro x
    have hfl : (⌊x⌋ : ℝ) ≤ x ∧ x < (⌊x⌋ : ℝ) + 1 := ⟨Int.floor_le x, Int.lt_floor_add_one x⟩
    rcases le_or_gt (x - (⌊x⌋ : ℝ)) (1 / 2) with hle | hgt
    · have h1 : b (x - (⌊x⌋ : ℝ)) = 1 := hb_one _ (by rw [abs_of_nonneg (by linarith)]; linarith)
      have hmem : ⌊x⌋ ∈ Finset.Icc (⌊x⌋ - 2) (⌊x⌋ + 2) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      linarith [Finset.single_le_sum (f := fun m : ℤ => b (x - (m : ℝ))) (fun _ _ => b.nonneg) hmem]
    · have h1 : b (x - ((⌊x⌋ + 1 : ℤ) : ℝ)) = 1 := hb_one _ (by push_cast; rw [abs_le]; constructor <;> linarith)
      have hmem : ⌊x⌋ + 1 ∈ Finset.Icc (⌊x⌋ - 2) (⌊x⌋ + 2) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      linarith [Finset.single_le_sum (f := fun m : ℤ => b (x - (m : ℝ))) (fun _ _ => b.nonneg) hmem]
  have hsum_one : ∀ x : ℝ, ∑ n ∈ Finset.Icc (⌊x⌋ - 2) (⌊x⌋ + 2), ζ (x - (n : ℝ)) = 1 := by
    intro x
    set D : ℝ := ∑ m ∈ Finset.Icc (⌊x⌋ - 2) (⌊x⌋ + 2), b (x - (m : ℝ))
    have hDne : D ≠ 0 := (hD_pos x).ne'
    have hterm : ∀ n ∈ Finset.Icc (⌊x⌋ - 2) (⌊x⌋ + 2), ζ (x - (n : ℝ)) = b (x - (n : ℝ)) / D := by
      intro n _
      dsimp only [ζ]
      by_cases hb0 : b (x - (n : ℝ)) = 0
      · rw [hb0, zero_div, zero_div]
      · rw [hD_eq x n (hb_supp _ hb0)]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, div_self hDne]
  refine ⟨ζ, hζ_cd, ?_, ?_, hsum_one, ?_⟩
  · intro x
    refine ⟨div_nonneg b.nonneg (by linarith [hdenom_ge1 x]), ?_⟩
    exact div_le_one_of_le₀ (b.le_one.trans (hdenom_ge1 x)) (by linarith [hdenom_ge1 x])
  · intro x hx
    refine hb_supp x ?_
    intro h0; exact hx (by simp [ζ, h0])
  · intro N x hx
    have hfl : (⌊x⌋ : ℝ) ≤ x ∧ x < (⌊x⌋ : ℝ) + 1 := ⟨Int.floor_le x, Int.lt_floor_add_one x⟩
    have hsupp : ∀ n : ℤ, ζ (x - (n : ℝ)) ≠ 0 → n ∈ Finset.Icc (⌊x⌋ - 2) (⌊x⌋ + 2) ∧ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) := by
      intro n hn
      have hxn := abs_lt.mp (hb_supp _ (fun h0 => hn (by dsimp only [ζ]; rw [h0, zero_div])))
      have hab := abs_le.mp hx
      constructor
      · refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
        · have : (⌊x⌋ - 2 : ℤ) < n := by
            have hr : ((⌊x⌋ - 2 : ℤ) : ℝ) < (n : ℝ) := by push_cast; linarith
            exact_mod_cast hr
          omega
        · have : n < (⌊x⌋ + 3 : ℤ) := by
            have hr : (n : ℝ) < ((⌊x⌋ + 3 : ℤ) : ℝ) := by push_cast; linarith
            exact_mod_cast hr
          omega
      · refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
        · have : (-(N : ℤ) : ℤ) ≤ n := by
            have hlt : (-(N : ℤ) - 1 : ℤ) < n := by
              have hr : ((-(N : ℤ) - 1 : ℤ) : ℝ) < (n : ℝ) := by push_cast; linarith
              exact_mod_cast hr
            omega
          exact this
        · have : n ≤ (N : ℤ) := by
            have hlt : n < ((N : ℤ) + 1 : ℤ) := by
              have hr : (n : ℝ) < (((N : ℤ) + 1 : ℤ) : ℝ) := by push_cast; linarith
              exact_mod_cast hr
            omega
          exact this
    let S₁ := Finset.Icc (-(N : ℤ)) (N : ℤ)
    let S₂ := Finset.Icc (⌊x⌋ - 2) (⌊x⌋ + 2)
    have h1 : ∑ n ∈ S₁, ζ (x - (n : ℝ)) = ∑ n ∈ S₁ ∪ S₂, ζ (x - (n : ℝ)) :=
      Finset.sum_subset Finset.subset_union_left fun n _ hn1 => by
        by_contra hne; exact hn1 (hsupp n hne).2
    have h2 : ∑ n ∈ S₂, ζ (x - (n : ℝ)) = ∑ n ∈ S₁ ∪ S₂, ζ (x - (n : ℝ)) :=
      Finset.sum_subset Finset.subset_union_right fun n _ hn2 => by
        by_contra hne; exact hn2 (hsupp n hne).1
    rw [h1, ← h2, hsum_one x]

/-! ### Part 2: Uniform `C^k` 1D-slice derivative bounds for `√(1 - (s²+c²)/D²)` and `kappaD` -/

/-- For `D ≥ 10` and `s² + c² < 9`, `f(s) = √(1 - (s² + c²)/D²)` is smooth at `s`, satisfies
`1/2 ≤ f(s) ≤ 1`, and `|iteratedDeriv k f s| ≤ C_k / D^2` for every `k ≥ 1`. -/
private lemma sqrt_cap_slice_iteratedDeriv_bound :
    ∀ k : ℕ, 1 ≤ k → ∃ C : ℝ, 0 < C ∧
      ∀ (D c s : ℝ), 10 ≤ D → s ^ 2 + c ^ 2 < 9 →
        ContDiffAt ℝ (∞ : WithTop ℕ∞) (fun t => Real.sqrt (1 - (t ^ 2 + c ^ 2) / D ^ 2)) s ∧
        ‖iteratedDeriv k (fun t => Real.sqrt (1 - (t ^ 2 + c ^ 2) / D ^ 2)) s‖ ≤ C / D ^ 2 := by
  -- Helper: `f(s) ≥ 1/2` and `ContDiffAt ℝ ∞ f s`
  have hf_base : ∀ (D c s : ℝ), 10 ≤ D → s ^ 2 + c ^ 2 < 9 →
      (1 / 2 : ℝ) ≤ Real.sqrt (1 - (s ^ 2 + c ^ 2) / D ^ 2) ∧
      ContDiffAt ℝ (∞ : WithTop ℕ∞) (fun t => Real.sqrt (1 - (t ^ 2 + c ^ 2) / D ^ 2)) s := by
    intro D c s hD hsc
    have hD2 : (100 : ℝ) ≤ D ^ 2 := by nlinarith
    have harg_gt : (1 / 2 : ℝ) < 1 - (s ^ 2 + c ^ 2) / D ^ 2 := by
      have : (s ^ 2 + c ^ 2) / D ^ 2 ≤ 9 / 100 :=
        (div_le_div_of_nonneg_right hsc.le (by positivity)).trans
          (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hD2)
      linarith
    have hge : (1 / 2 : ℝ) ≤ Real.sqrt (1 - (s ^ 2 + c ^ 2) / D ^ 2) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      exact Real.sqrt_le_sqrt (by linarith)
    have hcd_arg : ContDiffAt ℝ (∞ : WithTop ℕ∞) (fun t : ℝ => 1 - (t ^ 2 + c ^ 2) / D ^ 2) s :=
      (contDiff_const.sub (((contDiff_id.pow 2).add contDiff_const).div_const (D ^ 2))).contDiffAt
    have hcd : ContDiffAt ℝ (∞ : WithTop ℕ∞) (fun t => Real.sqrt (1 - (t ^ 2 + c ^ 2) / D ^ 2)) s :=
      (Real.contDiffAt_sqrt (by linarith : 1 - (s ^ 2 + c ^ 2) / D ^ 2 ≠ 0)).comp s hcd_arg
    exact ⟨hge, hcd⟩
  -- Strong induction on `k ≥ 1`
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk1
    have hprev : ∀ j : ℕ, 1 ≤ j → j < k → ∃ C : ℝ, 0 < C ∧
        ∀ (D c s : ℝ), 10 ≤ D → s ^ 2 + c ^ 2 < 9 →
          ‖iteratedDeriv j (fun t => Real.sqrt (1 - (t ^ 2 + c ^ 2) / D ^ 2)) s‖ ≤ C / D ^ 2 :=
      fun j hj1 hjk => by
        obtain ⟨C, hC, hbd⟩ := ih j hjk hj1
        exact ⟨C, hC, fun D c s hD hsc => (hbd D c s hD hsc).2⟩
    let Cprev : ℕ → ℝ := fun j =>
      if h : 1 ≤ j ∧ j < k then (hprev j h.1 h.2).choose else 1
    have hCprev_pos : ∀ j, 0 < Cprev j := fun j => by
      dsimp only [Cprev]; split_ifs with h
      · exact (hprev j h.1 h.2).choose_spec.1
      · exact zero_lt_one
    have hCprev_bd : ∀ j, 1 ≤ j → j < k → ∀ (D c s : ℝ), 10 ≤ D → s ^ 2 + c ^ 2 < 9 →
        ‖iteratedDeriv j (fun t => Real.sqrt (1 - (t ^ 2 + c ^ 2) / D ^ 2)) s‖ ≤ Cprev j / D ^ 2 := by
      intro j hj1 hjk D c s hD hsc
      dsimp only [Cprev]; rw [dif_pos ⟨hj1, hjk⟩]
      exact (hprev j hj1 hjk).choose_spec.2 D c s hD hsc
    let C_k : ℝ := 10 + ∑ j ∈ Finset.Ico 1 k, (Nat.choose k j : ℝ) * Cprev j * Cprev (k - j)
    refine ⟨C_k, by
      dsimp only [C_k]
      have hsnn : 0 ≤ ∑ j ∈ Finset.Ico 1 k, (Nat.choose k j : ℝ) * Cprev j * Cprev (k - j) :=
        Finset.sum_nonneg fun j _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hCprev_pos j).le) (hCprev_pos (k - j)).le
      linarith,
      fun D c s hD hsc => ?_⟩
    obtain ⟨hf_ge, hf_cd⟩ := hf_base D c s hD hsc
    refine ⟨hf_cd, ?_⟩
    let f : ℝ → ℝ := fun t => Real.sqrt (1 - (t ^ 2 + c ^ 2) / D ^ 2)
    have hD2 : (100 : ℝ) ≤ D ^ 2 := by nlinarith
    have harg_gt : (1 / 2 : ℝ) < 1 - (s ^ 2 + c ^ 2) / D ^ 2 := by
      have : (s ^ 2 + c ^ 2) / D ^ 2 ≤ 9 / 100 :=
        (div_le_div_of_nonneg_right hsc.le (by positivity)).trans
          (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hD2)
      linarith
    -- `f * f = 1 - (t^2 + c^2)/D^2` on a neighborhood of `s`
    have hsq_ev : (fun t => f t * f t) =ᶠ[nhds s] fun t => 1 - (t ^ 2 + c ^ 2) / D ^ 2 := by
      have hcont : Continuous (fun t : ℝ => 1 - (t ^ 2 + c ^ 2) / D ^ 2) :=
        continuous_const.sub (((continuous_id.pow 2).add continuous_const).div_const _)
      have hopen : IsOpen {t : ℝ | 0 < 1 - (t ^ 2 + c ^ 2) / D ^ 2} :=
        isOpen_lt continuous_const hcont
      have hmem : s ∈ {t : ℝ | 0 < 1 - (t ^ 2 + c ^ 2) / D ^ 2} := by
        show 0 < 1 - (s ^ 2 + c ^ 2) / D ^ 2; linarith
      exact Filter.eventually_of_mem (hopen.mem_nhds hmem) fun t ht => Real.mul_self_sqrt ht.le
    have hiter_eq : iteratedDeriv k (fun t => f t * f t) s =
        iteratedDeriv k (fun t => 1 - (t ^ 2 + c ^ 2) / D ^ 2) s :=
      hsq_ev.iteratedDeriv_eq k
    have hleib := iteratedDeriv_mul (n := k) (hf_cd.of_le (by simp)) (hf_cd.of_le (by simp))
    change iteratedDeriv k (fun t => f t * f t) s = _ at hleib
    -- Peel off `j = 0` and `j = k` from `∑ j ∈ range (k + 1)`
    have hsplit : ∑ j ∈ Finset.range (k + 1),
        (Nat.choose k j : ℝ) * iteratedDeriv j f s * iteratedDeriv (k - j) f s =
      2 * f s * iteratedDeriv k f s +
        ∑ j ∈ Finset.Ico 1 k, (Nat.choose k j : ℝ) * iteratedDeriv j f s * iteratedDeriv (k - j) f s := by
      have hkm1 : k = (k - 1) + 1 := by omega
      have hIco : ∑ j ∈ Finset.range (k - 1),
          (Nat.choose k (j + 1) : ℝ) * iteratedDeriv (j + 1) f s * iteratedDeriv (k - (j + 1)) f s =
          ∑ j ∈ Finset.Ico 1 k, (Nat.choose k j : ℝ) * iteratedDeriv j f s * iteratedDeriv (k - j) f s := by
        refine Finset.sum_bij (fun j _ => j + 1) ?_ ?_ ?_ ?_
        · intro j hj; rw [Finset.mem_range] at hj; rw [Finset.mem_Ico]; omega
        · intro _ _ _ _ h; omega
        · intro m hm; rw [Finset.mem_Ico] at hm; exact ⟨m - 1, Finset.mem_range.mpr (by omega), by omega⟩
        · intro _ _; rfl
      rw [Finset.sum_range_succ]
      conv_lhs => arg 1; rw [hkm1, Finset.sum_range_succ']
      simp only [Nat.choose_self, Nat.choose_zero_right, Nat.cast_one, one_mul,
        Nat.sub_self, Nat.sub_zero, iteratedDeriv_zero]
      rw [← hkm1, hIco]
      ring
    have hpoly_bd : ‖iteratedDeriv k (fun t => 1 - (t ^ 2 + c ^ 2) / D ^ 2) s‖ ≤ 10 / D ^ 2 := by
      have hs_abs : |s| ≤ 3 := by
        have hsq : s ^ 2 ≤ 9 := by nlinarith [sq_nonneg c]
        have : |s| ^ 2 ≤ 3 ^ 2 := by rw [sq_abs]; linarith
        nlinarith [abs_nonneg s]
      have hd1 : deriv (fun t : ℝ => 1 - (t ^ 2 + c ^ 2) / D ^ 2) = fun t => -(2 / D ^ 2) * t := by
        funext t
        have h1 : HasDerivAt (fun x : ℝ => 1 - (x ^ 2 + c ^ 2) / D ^ 2) (0 - (2 * t ^ (2 - 1) + 0) / D ^ 2) t :=
          (hasDerivAt_const t (1 : ℝ)).sub (((hasDerivAt_pow 2 t).add (hasDerivAt_const t (c ^ 2))).div_const (D ^ 2))
        rw [h1.deriv]; ring
      have hd2 : deriv (fun t : ℝ => -(2 / D ^ 2) * t) = fun _ => -(2 / D ^ 2) := by
        funext t
        have h1 : HasDerivAt (fun x : ℝ => -(2 / D ^ 2) * x) (-(2 / D ^ 2) * 1) t :=
          (hasDerivAt_id t).const_mul (-(2 / D ^ 2))
        rw [h1.deriv]; ring
      match k, hk1 with
      | 1, _ =>
        rw [iteratedDeriv_one, hd1, Real.norm_eq_abs, abs_mul, abs_neg,
          abs_of_pos (by positivity : 0 < 2 / D ^ 2)]
        have : 2 / D ^ 2 * |s| ≤ 2 / D ^ 2 * 3 := mul_le_mul_of_nonneg_left hs_abs (by positivity)
        have : 2 / D ^ 2 * 3 = 6 / D ^ 2 := by ring
        have : (6 : ℝ) / D ^ 2 ≤ 10 / D ^ 2 := div_le_div_of_nonneg_right (by norm_num) (by positivity)
        linarith
      | 2, _ =>
        rw [iteratedDeriv_succ, iteratedDeriv_one, hd1, hd2, Real.norm_eq_abs, abs_neg,
          abs_of_pos (by positivity : 0 < 2 / D ^ 2)]
        exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
      | m + 3, _ =>
        have h0 : iteratedDeriv (m + 3) (fun t : ℝ => 1 - (t ^ 2 + c ^ 2) / D ^ 2) s = 0 := by
          rw [iteratedDeriv_succ', hd1, iteratedDeriv_succ', hd2, iteratedDeriv_succ']
          have hd0 : deriv (fun _ : ℝ => -(2 / D ^ 2)) = (0 : ℝ → ℝ) := funext fun _ => deriv_const _ _
          rw [hd0, iteratedDeriv_const_zero]
        rw [h0, norm_zero]; positivity
    have h2f_ge1 : (1 : ℝ) ≤ 2 * f s := by dsimp only [f]; linarith [hf_ge]
    have hsolve : 2 * f s * iteratedDeriv k f s =
        iteratedDeriv k (fun t => 1 - (t ^ 2 + c ^ 2) / D ^ 2) s -
          ∑ j ∈ Finset.Ico 1 k, (Nat.choose k j : ℝ) * iteratedDeriv j f s * iteratedDeriv (k - j) f s := by
      have hleib' : iteratedDeriv k (fun t => f t * f t) s =
          ∑ j ∈ Finset.range (k + 1), (Nat.choose k j : ℝ) * iteratedDeriv j f s * iteratedDeriv (k - j) f s :=
        hleib
      linarith [hiter_eq, hleib', hsplit]
    have hnorm_lhs : ‖iteratedDeriv k f s‖ ≤ ‖2 * f s * iteratedDeriv k f s‖ := by
      have h2f_nn : 0 ≤ 2 * f s := by linarith [h2f_ge1]
      rw [norm_mul (2 * f s), Real.norm_of_nonneg h2f_nn]
      nlinarith [norm_nonneg (iteratedDeriv k f s), h2f_ge1]
    refine hnorm_lhs.trans ?_
    rw [hsolve]
    refine (norm_sub_le _ _).trans ?_
    have hsum_bd : ‖∑ j ∈ Finset.Ico 1 k, (Nat.choose k j : ℝ) * iteratedDeriv j f s * iteratedDeriv (k - j) f s‖ ≤
        (∑ j ∈ Finset.Ico 1 k, (Nat.choose k j : ℝ) * Cprev j * Cprev (k - j)) / D ^ 2 := by
      rw [Finset.sum_div]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
      rw [Finset.mem_Ico] at hj
      rw [norm_mul, norm_mul, Real.norm_natCast]
      have hb1 := hCprev_bd j hj.1 hj.2 D c s hD hsc
      have hb2 := hCprev_bd (k - j) (by omega) (by omega) D c s hD hsc
      have h1 : (Cprev j / D ^ 2) * (Cprev (k - j) / D ^ 2) ≤ (Cprev j * Cprev (k - j)) / D ^ 2 := by
        have hDinv : 1 / D ^ 2 ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
        have hpos : 0 ≤ Cprev j * Cprev (k - j) / D ^ 2 :=
          div_nonneg (mul_nonneg (hCprev_pos j).le (hCprev_pos (k - j)).le) (by positivity)
        have heq : (Cprev j / D ^ 2) * (Cprev (k - j) / D ^ 2) =
            (Cprev j * Cprev (k - j) / D ^ 2) * (1 / D ^ 2) := by ring
        rw [heq]; nlinarith
      calc (Nat.choose k j : ℝ) * ‖iteratedDeriv j f s‖ * ‖iteratedDeriv (k - j) f s‖ ≤
            (Nat.choose k j : ℝ) * (Cprev j / D ^ 2) * (Cprev (k - j) / D ^ 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hb1 (Nat.cast_nonneg _)) hb2 (norm_nonneg _)
            (mul_nonneg (Nat.cast_nonneg _) (div_nonneg (hCprev_pos j).le (sq_nonneg D)))
        _ = (Nat.choose k j : ℝ) * ((Cprev j / D ^ 2) * (Cprev (k - j) / D ^ 2)) := by ring
        _ ≤ (Nat.choose k j : ℝ) * ((Cprev j * Cprev (k - j)) / D ^ 2) :=
          mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
        _ = (Nat.choose k j : ℝ) * Cprev j * Cprev (k - j) / D ^ 2 := by ring
    have hadd := add_le_add hpoly_bd hsum_bd
    refine hadd.trans (le_of_eq ?_)
    dsimp only [C_k]; ring

/-- Explicit first-derivative bound `|deriv (fun s => kappaD D (s, c)) s| ≤ 4` for `D ≥ 10`
and `s² + c² ≤ 25/4` (i.e. `|v| ≤ 5/2`). -/
private lemma deriv_kappaD_slice_abs_le {D c s : ℝ} (hD : 10 ≤ D) (hsc : s ^ 2 + c ^ 2 ≤ 25 / 4) :
    |deriv (fun t => (t ^ 2 + c ^ 2) / (1 + Real.sqrt (1 - (t ^ 2 + c ^ 2) / D ^ 2))) s| ≤ 4 := by
  have hD2 : (100 : ℝ) ≤ D ^ 2 := by nlinarith
  have hs_abs : |s| ≤ 5 / 2 := by
    have : |s| ^ 2 ≤ (5 / 2) ^ 2 := by rw [sq_abs]; nlinarith [sq_nonneg c]
    nlinarith [abs_nonneg s]
  have harg_gt : (1 / 2 : ℝ) < 1 - (s ^ 2 + c ^ 2) / D ^ 2 := by
    have : (s ^ 2 + c ^ 2) / D ^ 2 ≤ (25 / 4) / 100 :=
      (div_le_div_of_nonneg_right hsc (by positivity)).trans
        (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hD2)
    linarith
  set r : ℝ := Real.sqrt (1 - (s ^ 2 + c ^ 2) / D ^ 2)
  have hr_ge : (1 / 2 : ℝ) ≤ r := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    exact Real.sqrt_le_sqrt (by linarith)
  have hr_le : r ≤ 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by linarith [div_nonneg (show 0 ≤ s ^ 2 + c ^ 2 by positivity) (by positivity : 0 ≤ D ^ 2)])
  have hd_num : HasDerivAt (fun t : ℝ => t ^ 2 + c ^ 2) (2 * s) s := by
    simpa using (hasDerivAt_pow 2 s).fun_add (hasDerivAt_const s (c ^ 2))
  have hd_arg : HasDerivAt (fun t : ℝ => 1 - (t ^ 2 + c ^ 2) / D ^ 2) (-(2 * s / D ^ 2)) s := by
    have := (hasDerivAt_const s (1 : ℝ)).fun_sub (hd_num.div_const (D ^ 2))
    simpa using this
  have hd_sqrt : HasDerivAt (fun t : ℝ => Real.sqrt (1 - (t ^ 2 + c ^ 2) / D ^ 2))
      (-(s / (D ^ 2 * r))) s := by
    have h1 : HasDerivAt (fun t : ℝ => Real.sqrt (1 - (t ^ 2 + c ^ 2) / D ^ 2))
        (1 / (2 * r) * -(2 * s / D ^ 2)) s :=
      (Real.hasDerivAt_sqrt (by linarith : 1 - (s ^ 2 + c ^ 2) / D ^ 2 ≠ 0)).comp s hd_arg
    have hval : 1 / (2 * r) * -(2 * s / D ^ 2) = -(s / (D ^ 2 * r)) := by
      field_simp [show D ≠ 0 by linarith, show r ≠ 0 by linarith]
    rwa [hval] at h1
  have hd_den : HasDerivAt (fun t : ℝ => 1 + Real.sqrt (1 - (t ^ 2 + c ^ 2) / D ^ 2))
      (-(s / (D ^ 2 * r))) s := by
    simpa using (hasDerivAt_const s (1 : ℝ)).fun_add hd_sqrt
  have hd_q := hd_num.fun_div hd_den (by linarith : 1 + r ≠ 0)
  rw [hd_q.deriv, abs_div, abs_of_pos (by positivity : 0 < (1 + r) ^ 2), div_le_iff₀ (by positivity)]
  have h1 : |2 * s * (1 + r)| ≤ 5 * (1 + r) := by
    rw [abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos (by linarith : 0 < 1 + r)]
    nlinarith [hs_abs]
  have h2 : |(s ^ 2 + c ^ 2) * -(s / (D ^ 2 * r))| ≤ 1 := by
    rw [abs_mul, abs_neg, abs_div, abs_of_nonneg (by positivity : 0 ≤ s ^ 2 + c ^ 2),
      abs_of_pos (by positivity : 0 < D ^ 2 * r)]
    have hD2r : (50 : ℝ) ≤ D ^ 2 * r := by nlinarith
    have hdiv : |s| / (D ^ 2 * r) ≤ (5 / 2) / 50 :=
      (div_le_div_of_nonneg_right hs_abs (by positivity)).trans
        (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hD2r)
    nlinarith [hsc, hdiv]
  have htri : |2 * s * (1 + r) - (s ^ 2 + c ^ 2) * -(s / (D ^ 2 * r))| ≤ 5 * (1 + r) + 1 :=
    (abs_sub _ _).trans (add_le_add h1 h2)
  nlinarith [hr_ge]

/-! ### Part 3: 5th-order Taylor expansion in `Param 3` with basis decomposition -/

/-- One-step Taylor integration by parts on `[0, 1]` for smooth `h : ℝ → ℂ`:
`∫ t in 0..1, ((1 - t)^n / n!) * h'(t) = -(1/n!) * h 0 + ∫ t in 0..1, ((1 - t)^(n-1)/(n-1)!) * h(t)`
for `n ≥ 1`. -/
private lemma taylor_ibp_step {h : ℝ → ℂ} (hh : ContDiff ℝ (∞ : WithTop ℕ∞) h) (n : ℕ) :
    ∫ t in (0 : ℝ)..1, ((((1 - t) ^ (n + 1) / (Nat.factorial (n + 1) : ℝ)) : ℝ) : ℂ) * deriv h t =
      -((((Nat.factorial (n + 1) : ℝ)⁻¹ : ℝ) : ℂ) * h 0) +
        ∫ t in (0 : ℝ)..1, ((((1 - t) ^ n / (Nat.factorial n : ℝ)) : ℝ) : ℂ) * h t := by
  let u : ℝ → ℂ := fun t => ((((1 - t) ^ (n + 1) / (Nat.factorial (n + 1) : ℝ)) : ℝ) : ℂ)
  let u' : ℝ → ℂ := fun t => -((((1 - t) ^ n / (Nat.factorial n : ℝ)) : ℝ) : ℂ)
  have hu_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt u (u' t) t := by
    intro t _
    have h1 : HasDerivAt (fun s : ℝ => (1 - s) ^ (n + 1)) (((n + 1 : ℕ) : ℝ) * (1 - t) ^ n * (-1)) t := by
      have ha : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := by
        simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)
      have hp : HasDerivAt (fun s : ℝ => (1 - s) ^ (n + 1))
          (((n + 1 : ℕ) : ℝ) * (1 - t) ^ (n + 1 - 1) * (-1)) t := ha.fun_pow (n + 1)
      simpa [Nat.add_sub_cancel] using hp
    have h2 : HasDerivAt (fun s : ℝ => (1 - s) ^ (n + 1) / (Nat.factorial (n + 1) : ℝ))
        (-((1 - t) ^ n / (Nat.factorial n : ℝ))) t := by
      have hd := h1.div_const (Nat.factorial (n + 1) : ℝ)
      convert hd using 1
      have hfac : (Nat.factorial (n + 1) : ℝ) = ((n + 1 : ℕ) : ℝ) * (Nat.factorial n : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hne1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hne2 : (Nat.factorial n : ℝ) ≠ 0 := by positivity
      rw [hfac]; field_simp [hne1, hne2]
    simpa [u, u'] using h2.ofReal_comp
  have hv_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt h (deriv h t) t := fun t _ =>
    (hh.differentiable (by simp) t).hasDerivAt
  have hu'_int : IntervalIntegrable u' volume 0 1 :=
    (Complex.continuous_ofReal.comp
      (((continuous_const.sub continuous_id).pow n).div_const _)).neg.intervalIntegrable 0 1
  have hv'_int : IntervalIntegrable (deriv h) volume 0 1 := by
    have hc : Continuous (deriv h) := by
      have := hh.continuous_iteratedDeriv 1 (by simp)
      rwa [iteratedDeriv_one] at this
    exact hc.intervalIntegrable 0 1
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu_deriv hv_deriv hu'_int hv'_int
  have hu1 : u 1 = 0 := by simp [u]
  have hu0 : u 0 = (((Nat.factorial (n + 1) : ℝ)⁻¹ : ℝ) : ℂ) := by simp [u, one_div]
  rw [hu1, hu0, zero_mul, zero_sub] at hibp
  have hneg_int : (∫ t in (0 : ℝ)..1, u' t * h t) =
      -(∫ t in (0 : ℝ)..1, ((((1 - t) ^ n / (Nat.factorial n : ℝ)) : ℝ) : ℂ) * h t) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp [u']
  rw [hneg_int, sub_neg_eq_add] at hibp
  exact hibp

/-- Exact integral remainder identity for order-`N` Taylor expansion on `[0, 1]`. -/
private lemma taylor_integral_remainder {g : ℝ → ℂ} (hg : ContDiff ℝ (∞ : WithTop ℕ∞) g) (N : ℕ) :
    g 1 - ∑ m ∈ Finset.range (N + 1), (((Nat.factorial m : ℝ)⁻¹ : ℝ) : ℂ) * iteratedDeriv m g 0 =
      ∫ t in (0 : ℝ)..1, ((((1 - t) ^ N / (Nat.factorial N : ℝ)) : ℝ) : ℂ) * iteratedDeriv (N + 1) g t := by
  induction N with
  | zero =>
    simp only [Finset.range_one, Finset.sum_singleton, Nat.factorial_zero, Nat.cast_one, inv_one,
      Complex.ofReal_one, one_mul, iteratedDeriv_zero, pow_zero, div_one, iteratedDeriv_one]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => (hg.differentiable (by simp) t).hasDerivAt)
      (by
        have hc : Continuous (deriv g) := by
          have := hg.continuous_iteratedDeriv 1 (by simp)
          rwa [iteratedDeriv_one] at this
        exact hc.intervalIntegrable 0 1)
    simpa using hftc.symm
  | succ N ih =>
    rw [Finset.sum_range_succ, ← sub_sub, ih]
    have hcd : ContDiff ℝ (∞ : WithTop ℕ∞) (iteratedDeriv (N + 1) g) := by
      have hgen : ∀ k : ℕ, ContDiff ℝ (∞ : WithTop ℕ∞) (iteratedDeriv k g) := by
        intro k
        induction k with
        | zero => simpa [iteratedDeriv_zero] using hg
        | succ k ihk =>
          rw [iteratedDeriv_succ]
          have hfd : ContDiff ℝ (∞ : WithTop ℕ∞) (fderiv ℝ (iteratedDeriv k g)) :=
            ihk.fderiv_right (by simp)
          have heq : deriv (iteratedDeriv k g) =
              fun t => (ContinuousLinearMap.apply ℝ ℂ (1 : ℝ)) (fderiv ℝ (iteratedDeriv k g) t) :=
            funext fun t => by simp [fderiv_apply_one_eq_deriv]
          rw [heq]
          exact hfd.continuousLinearMap_comp (ContinuousLinearMap.apply ℝ ℂ (1 : ℝ))
      exact hgen (N + 1)
    have hstep := taylor_ibp_step hcd N
    have hd_eq : deriv (iteratedDeriv (N + 1) g) = iteratedDeriv (N + 2) g :=
      (iteratedDeriv_succ (f := g) (n := N + 1)).symm
    rw [hd_eq] at hstep
    linear_combination -hstep

/-- 1D order-5 Taylor remainder bound for smooth `g : ℝ → ℂ`. -/
private lemma taylor_order5_1d {g : ℝ → ℂ} (hg : ContDiff ℝ (∞ : WithTop ℕ∞) g)
    {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖iteratedDeriv 5 g t‖ ≤ B) :
    ‖g 1 - ∑ m ∈ Finset.range 5, (((Nat.factorial m : ℝ)⁻¹ : ℝ) : ℂ) * iteratedDeriv m g 0‖ ≤ B := by
  rw [taylor_integral_remainder hg 4]
  have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1) (C := B)
    (f := fun t : ℝ => ((((1 - t) ^ 4 / (Nat.factorial 4 : ℝ)) : ℝ) : ℂ) * iteratedDeriv 5 g t)
    (fun t ht => by
      rw [Set.uIoc_of_le zero_le_one] at ht
      have hmem : t ∈ Set.Icc (0 : ℝ) 1 := Set.Ioc_subset_Icc_self ht
      have h1t : 0 ≤ 1 - t := by linarith [hmem.2]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg (pow_nonneg h1t 4) (Nat.cast_nonneg _))]
      have hfac : (1 - t) ^ 4 / (Nat.factorial 4 : ℝ) ≤ 1 := by
        have h2 : 1 - t ≤ 1 := by linarith [hmem.1]
        have h3 : (1 - t) ^ 4 ≤ 1 := by
          calc (1 - t) ^ 4 ≤ 1 ^ 4 := pow_le_pow_left₀ h1t h2 4
            _ = 1 := one_pow 4
        have h4 : (Nat.factorial 4 : ℝ) = 24 := by norm_num [Nat.factorial]
        rw [h4]; linarith
      calc (1 - t) ^ 4 / (Nat.factorial 4 : ℝ) * ‖iteratedDeriv 5 g t‖ ≤ 1 * B :=
            mul_le_mul hfac (hB t hmem) (norm_nonneg _) zero_le_one
        _ = B := one_mul B)
  simpa using hbd

/-- Multilinear expansion of `L (fun _ => ∑ i : Fin 4, c i • E i)` over `σ : Fin m → Fin 4`. -/
private lemma multilinear_apply_const_sum4 {m : ℕ}
    (L : ContinuousMultilinearMap ℝ (fun _ : Fin m => Param 3) ℂ)
    (c : Fin 4 → ℝ) (E : Fin 4 → Param 3) :
    L (fun _ => ∑ i : Fin 4, c i • E i) =
      ∑ σ : Fin m → Fin 4, ((∏ r : Fin m, c (σ r) : ℝ) : ℂ) * L (fun r => E (σ r)) := by
  have h1 := L.toMultilinearMap.map_sum_finset (fun (_ : Fin m) (i : Fin 4) => c i • E i)
    (fun _ : Fin m => (Finset.univ : Finset (Fin 4)))
  change L.toMultilinearMap (fun r => ∑ i ∈ Finset.univ, c i • E i) = _
  rw [h1]
  have hpi : (Fintype.piFinset fun _ : Fin m => (Finset.univ : Finset (Fin 4))) = Finset.univ := by
    ext σ; simp
  rw [hpi]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hsmul := L.toMultilinearMap.map_smul_univ (fun r => c (σ r)) (fun r => E (σ r))
  simpa [Complex.real_smul] using hsmul

/-- Exact `iteratedDeriv m` along a line `t ↦ W₀ + t • H` for smooth `f : Param 3 → ℂ`. -/
private lemma iteratedDeriv_line_param3 {f : Param 3 → ℂ} (hf : ContDiff ℝ (∞ : WithTop ℕ∞) f)
    (W₀ H : Param 3) (m : ℕ) (t : ℝ) :
    iteratedDeriv m (fun s : ℝ => f (W₀ + s • H)) t =
      (iteratedFDeriv ℝ m f (W₀ + t • H)) (fun _ => H) := by
  induction m generalizing t with
  | zero =>
    simp [iteratedDeriv_zero, iteratedFDeriv_zero_apply]
  | succ m ih =>
    rw [iteratedDeriv_succ]
    have hfun : iteratedDeriv m (fun s : ℝ => f (W₀ + s • H)) =
        fun s => (iteratedFDeriv ℝ m f (W₀ + s • H)) (fun _ => H) := funext ih
    rw [hfun]
    have hcd : ContDiff ℝ (∞ : WithTop ℕ∞) (iteratedFDeriv ℝ m f) :=
      hf.iteratedFDeriv_right (i := m) (by simp)
    have hfd_f := (hcd.differentiable (by simp) (W₀ + t • H)).hasFDerivAt
    have hfd_line : HasDerivAt (fun s : ℝ => W₀ + s • H) H t := by
      have h1 : HasDerivAt (fun s : ℝ => W₀ + s • H) (0 + (1 : ℝ) • H) t :=
        (hasDerivAt_const t W₀).fun_add ((hasDerivAt_id t).smul_const H)
      rw [zero_add, one_smul] at h1; exact h1
    have hfd_ev := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin m => Param 3) ℂ (fun _ => H)).hasFDerivAt
      (x := iteratedFDeriv ℝ m f (W₀ + t • H))
    have hcomp := (hfd_ev.comp _ hfd_f).comp_hasDerivAt t hfd_line
    have hd_eq := hcomp.deriv
    change deriv (fun s => (iteratedFDeriv ℝ m f (W₀ + s • H)) (fun _ => H)) t = _ at hd_eq
    rw [hd_eq]
    simp only [ContinuousLinearMap.comp_apply, ContinuousMultilinearMap.apply_apply,
      iteratedFDeriv_succ_eq_comp_left, Function.comp_apply,
      continuousMultilinearCurryLeftEquiv_symm_apply]
    rfl

/-- 5th-order Taylor expansion in `Param 3` expanded in a 4-vector basis `E : Fin 4 → Param 3`. -/
private lemma taylor_order5_param3 {f : Param 3 → ℂ} (hf : ContDiff ℝ (∞ : WithTop ℕ∞) f)
    (W₀ H : Param 3) (c : Fin 4 → ℝ) (E : Fin 4 → Param 3)
    (hH : H = ∑ i : Fin 4, c i • E i)
    {M5 : ℝ} (hM5 : 0 ≤ M5)
    (hbd5 : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖iteratedFDeriv ℝ 5 f (W₀ + t • H)‖ ≤ M5) :
    ‖f (W₀ + H) - ∑ m ∈ Finset.range 5,
        (((Nat.factorial m : ℝ)⁻¹ : ℝ) : ℂ) *
          ∑ σ : Fin m → Fin 4,
            ((∏ r : Fin m, c (σ r) : ℝ) : ℂ) *
              (iteratedFDeriv ℝ m f W₀) (fun r => E (σ r))‖ ≤
      M5 * ‖H‖ ^ 5 := by
  let g : ℝ → ℂ := fun s => f (W₀ + s • H)
  have hg : ContDiff ℝ (∞ : WithTop ℕ∞) g :=
    hf.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
  have h1 : g 1 = f (W₀ + H) := by simp [g]
  have h0 : ∀ m : ℕ, iteratedDeriv m g 0 =
      ∑ σ : Fin m → Fin 4, ((∏ r : Fin m, c (σ r) : ℝ) : ℂ) * (iteratedFDeriv ℝ m f W₀) (fun r => E (σ r)) := by
    intro m
    rw [iteratedDeriv_line_param3 hf W₀ H m 0, zero_smul, add_zero, hH]
    exact multilinear_apply_const_sum4 (iteratedFDeriv ℝ m f W₀) c E
  have h5 : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖iteratedDeriv 5 g t‖ ≤ M5 * ‖H‖ ^ 5 := by
    intro t ht
    rw [iteratedDeriv_line_param3 hf W₀ H 5 t]
    refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact mul_le_mul_of_nonneg_right (hbd5 t ht) (pow_nonneg (norm_nonneg H) 5)
  have ht := taylor_order5_1d hg (mul_nonneg hM5 (pow_nonneg (norm_nonneg H) 5)) h5
  rw [h1] at ht
  simp_rw [h0] at ht
  exact ht


end S3Taylor

namespace S3Conv

private abbrev E4c := WithLp 2 (Space 3 × ℝ)
private def ofE4c : E4c ≃L[ℝ] Param 3 := WithLp.prodContinuousLinearEquiv 2 ℝ (Space 3) ℝ
private def toE4c : Param 3 ≃L[ℝ] E4c := ofE4c.symm

private def fourier1_c (f : ℝ → ℂ) (ρ : ℝ) : ℂ :=
  ∫ t : ℝ, f t * ePhase (-(t * ρ))

private def fourier4_c (f : Param 3 → ℂ) (ξ : Space 3) (τ : ℝ) : ℂ :=
  ∫ z : Param 3, f z * ePhase (-(inner ℝ z.1 ξ + z.2 * τ))

private lemma ePhase_add_c (a b : ℝ) : ePhase (a + b) = ePhase a * ePhase b := by
  unfold ePhase; push_cast; rw [← Complex.exp_add]; congr 1; ring

private lemma norm_ePhase_c (a : ℝ) : ‖ePhase a‖ = 1 := by
  unfold ePhase
  have harg : 2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) = ((2 * Real.pi * a : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]

private lemma continuous_ePhase_c : Continuous ePhase := by
  unfold ePhase
  exact Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)

private lemma fourier1_inv_eq_c (φ : SchwartzMap ℝ ℂ) (s : ℝ) :
    φ s = ∫ ρ : ℝ, fourier1_c (fun t => φ t) ρ * ePhase (s * ρ) := by
  have h1 : φ s = (𝓕⁻ (𝓕 φ) : SchwartzMap ℝ ℂ) s := by rw [fourierInv_fourier_eq]
  rw [h1, SchwartzMap.fourierInv_coe, Real.fourierInv_eq]
  refine integral_congr_ae (Eventually.of_forall fun ρ => ?_)
  dsimp only
  have hft : (𝓕 φ : SchwartzMap ℝ ℂ) ρ = fourier1_c (fun t => φ t) ρ := by
    rw [SchwartzMap.fourier_coe, Real.fourier_eq]
    unfold fourier1_c
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    dsimp only
    rw [Circle.smul_def, smul_eq_mul, Real.fourierChar_apply, mul_comm, RCLike.inner_apply, conj_trivial]
    unfold ePhase; congr 1; congr 1; push_cast; ring
  rw [hft, Circle.smul_def, smul_eq_mul, Real.fourierChar_apply, mul_comm, RCLike.inner_apply, conj_trivial]
  unfold ePhase; congr 1; congr 1; push_cast; ring

private lemma fourier1_integrable_c (φ : SchwartzMap ℝ ℂ) :
    Integrable (fun ρ : ℝ => fourier1_c (fun t => φ t) ρ) volume := by
  have hft : (fun ρ : ℝ => fourier1_c (fun t => φ t) ρ) = fun ρ => (𝓕 φ : SchwartzMap ℝ ℂ) ρ := by
    funext ρ
    rw [SchwartzMap.fourier_coe, Real.fourier_eq]
    unfold fourier1_c
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    dsimp only
    rw [Circle.smul_def, smul_eq_mul, Real.fourierChar_apply, mul_comm, RCLike.inner_apply, conj_trivial]
    unfold ePhase; congr 1; congr 1; push_cast; ring
  rw [hft]; exact (𝓕 φ).integrable

private lemma fourier4_eq_fourier_E4c (f : Param 3 → ℂ) (ξ : Space 3) (τ : ℝ) :
    fourier4_c f ξ τ = 𝓕 (fun w : E4c => f (ofE4c w)) (toE4c (ξ, τ)) := by
  rw [Real.fourier_eq]
  have hmp : MeasurePreserving (WithLp.ofLp : E4c → Param 3) volume volume :=
    WithLp.volume_preserving_ofLp (Space 3) ℝ
  have hswap : (∫ z : Param 3, f z * ePhase (-(inner ℝ z.1 ξ + z.2 * τ))) =
      ∫ w : E4c, f (ofE4c w) * ePhase (-(inner ℝ (ofE4c w).1 ξ + (ofE4c w).2 * τ)) := by
    simpa [ofE4c] using (hmp.integral_comp ofE4c.toHomeomorph.toMeasurableEquiv.measurableEmbedding
      (fun z : Param 3 => f z * ePhase (-(inner ℝ z.1 ξ + z.2 * τ)))).symm
  rw [fourier4_c, hswap]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  dsimp only
  have hinner : inner ℝ w (toE4c (ξ, τ)) = inner ℝ (ofE4c w).1 ξ + (ofE4c w).2 * τ := by
    rw [WithLp.prod_inner_apply]; simp [ofE4c, toE4c]; ring
  rw [hinner, Circle.smul_def, smul_eq_mul, Real.fourierChar_apply, mul_comm]
  unfold ePhase; congr 1; congr 1; push_cast; ring

private lemma fourier4_inv_eq_c (f : SchwartzMap (Param 3) ℂ) (z : Param 3) :
    f z = ∫ ζ : Param 3, fourier4_c (fun w => f w) ζ.1 ζ.2 * ePhase (inner ℝ z.1 ζ.1 + z.2 * ζ.2) := by
  let g : SchwartzMap E4c ℂ := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ ofE4c f
  have hg_inv : g (toE4c z) = (𝓕⁻ (𝓕 g) : SchwartzMap E4c ℂ) (toE4c z) := by
    rw [fourierInv_fourier_eq]
  have hf_eq : f z = g (toE4c z) := by simp [g, toE4c, ofE4c]
  rw [hf_eq, hg_inv, SchwartzMap.fourierInv_coe, Real.fourierInv_eq]
  have hmp : MeasurePreserving (WithLp.ofLp : E4c → Param 3) volume volume :=
    WithLp.volume_preserving_ofLp (Space 3) ℝ
  have hswap : (∫ ζ : Param 3, fourier4_c (fun w => f w) ζ.1 ζ.2 *
        ePhase (inner ℝ z.1 ζ.1 + z.2 * ζ.2)) =
      ∫ w : E4c, fourier4_c (fun u => f u) (ofE4c w).1 (ofE4c w).2 *
        ePhase (inner ℝ z.1 (ofE4c w).1 + z.2 * (ofE4c w).2) := by
    simpa [ofE4c] using (hmp.integral_comp ofE4c.toHomeomorph.toMeasurableEquiv.measurableEmbedding
      (fun ζ : Param 3 => fourier4_c (fun w => f w) ζ.1 ζ.2 *
        ePhase (inner ℝ z.1 ζ.1 + z.2 * ζ.2))).symm
  rw [hswap]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  dsimp only
  have hfw : (𝓕 g : SchwartzMap E4c ℂ) w = fourier4_c (fun u => f u) (ofE4c w).1 (ofE4c w).2 := by
    rw [SchwartzMap.fourier_coe, fourier4_eq_fourier_E4c]
    have hto : toE4c ((ofE4c w).1, (ofE4c w).2) = w := rfl
    rw [hto]; rfl
  rw [hfw]
  have hinner : inner ℝ w (toE4c z) = inner ℝ z.1 (ofE4c w).1 + z.2 * (ofE4c w).2 := by
    rw [WithLp.prod_inner_apply]; simp [ofE4c, toE4c, real_inner_comm]
  rw [hinner, Circle.smul_def, smul_eq_mul, Real.fourierChar_apply, mul_comm]
  unfold ePhase; congr 1; congr 1; push_cast; ring

private lemma fourier4_integrable_c (f : SchwartzMap (Param 3) ℂ) :
    Integrable (fun ζ : Param 3 => fourier4_c (fun w => f w) ζ.1 ζ.2) volume := by
  let g : SchwartzMap E4c ℂ := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ ofE4c f
  have hg : Integrable (fun w : E4c => (𝓕 g : SchwartzMap E4c ℂ) w) volume := (𝓕 g).integrable
  have hmp : MeasurePreserving (WithLp.ofLp : E4c → Param 3) volume volume :=
    WithLp.volume_preserving_ofLp (Space 3) ℝ
  have heq : (fun w : E4c => (𝓕 g : SchwartzMap E4c ℂ) w) =
      fun w => fourier4_c (fun u => f u) (ofE4c w).1 (ofE4c w).2 := by
    funext w
    rw [SchwartzMap.fourier_coe, fourier4_eq_fourier_E4c]
    have hto : toE4c ((ofE4c w).1, (ofE4c w).2) = w := rfl
    rw [hto]; rfl
  rw [heq] at hg
  exact (hmp.integrable_comp_emb ofE4c.toHomeomorph.toMeasurableEquiv.measurableEmbedding).mp hg

private lemma fourier4_continuous_c (f : SchwartzMap (Param 3) ℂ) :
    Continuous (fun ζ : Param 3 => fourier4_c (fun w => f w) ζ.1 ζ.2) := by
  let g : SchwartzMap E4c ℂ := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ ofE4c f
  have hcont : Continuous (fun ζ : Param 3 => (𝓕 g : SchwartzMap E4c ℂ) (toE4c ζ)) :=
    (𝓕 g).continuous.comp toE4c.continuous
  refine hcont.congr fun ζ => ?_
  rw [SchwartzMap.fourier_coe, fourier4_eq_fourier_E4c]; rfl

/-! ### Part 1: Exact 1D Convolution Identity for Bandlimited Slices -/

private lemma continuous_prod_c {α ι : Type*} [TopologicalSpace α] (s : Finset ι)
    (f : ι → α → ℂ) (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun a => ∏ i ∈ s, f i a) := by
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have h1 : (fun x => ∏ i ∈ insert a s, f i x) = fun x => f a x * ∏ i ∈ s, f i x :=
      funext fun x => Finset.prod_insert ha
    rw [h1]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma prod_le_prod_nn_c {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)) (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi))
      (le_trans (hf a (Finset.mem_insert_self a s)) (hfg a (Finset.mem_insert_self a s)))

/-- Exact 1D convolution identity for a single complex exponential `ePhase (y * τ)` with `|τ| ≤ δ`:
`ePhase (w * τ) * φ_L2 (x - w) = ∫ y : ℝ, φ_L2 (x - y) * (ePhase (y * τ) * φ_prev (y - w))`. -/
private lemma conv_identity_ePhase_1d
    (φ_prev φ_L2 : SchwartzMap ℝ ℂ) {δ : ℝ}
    (hφ_nest : ∀ ρ η : ℝ, fourier1_c (fun t => φ_L2 t) ρ ≠ 0 → |η| ≤ δ →
      fourier1_c (fun t => φ_prev t) (ρ - η) = 1)
    {τ : ℝ} (hτ : |τ| ≤ δ) (w x : ℝ) :
    ePhase (w * τ) * φ_L2 (x - w) =
      ∫ y : ℝ, φ_L2 (x - y) * (ePhase (y * τ) * φ_prev (y - w)) := by
  have hφ_prev_int : Integrable (fun y : ℝ => φ_prev (y - w)) volume :=
    ((measurePreserving_add_right (volume : Measure ℝ) (-w)).integrable_comp_emb
      (Homeomorph.addRight (-w)).measurableEmbedding).mpr φ_prev.integrable |>.congr
      (Eventually.of_forall fun y => by simp [sub_eq_add_neg])
  have hφL2_ft_int : Integrable (fun ρ : ℝ => fourier1_c (fun t => φ_L2 t) ρ) volume :=
    fourier1_integrable_c φ_L2
  have hprod_int : Integrable (fun p : ℝ × ℝ =>
      fourier1_c (fun t => φ_L2 t) p.2 * ePhase ((x - p.1) * p.2) * (ePhase (p.1 * τ) * φ_prev (p.1 - w)))
      (volume.prod volume) := by
    refine (hφ_prev_int.norm.mul_prod hφL2_ft_int.norm).mono' ?_ (Eventually.of_forall fun p => ?_)
    · have hcont_ft : Continuous (fun ρ : ℝ => fourier1_c (fun t => φ_L2 t) ρ) :=
        (𝓕 φ_L2).continuous.congr fun ρ => by
          rw [SchwartzMap.fourier_coe, Real.fourier_eq]; unfold fourier1_c
          refine integral_congr_ae (Eventually.of_forall fun t => ?_)
          dsimp only; rw [Circle.smul_def, smul_eq_mul, Real.fourierChar_apply, mul_comm,
            RCLike.inner_apply, conj_trivial]; unfold ePhase; congr 1; congr 1; push_cast; ring
      exact (((hcont_ft.comp continuous_snd).mul
        (continuous_ePhase_c.comp ((continuous_const.sub continuous_fst).mul continuous_snd))).mul
        ((continuous_ePhase_c.comp (continuous_fst.mul continuous_const)).mul
          (φ_prev.continuous.comp (continuous_fst.sub continuous_const)))).aestronglyMeasurable
    · rw [norm_mul, norm_mul, norm_mul, norm_ePhase_c, norm_ePhase_c, mul_one, one_mul, mul_comm]
  have hrhs_rew : (∫ y : ℝ, φ_L2 (x - y) * (ePhase (y * τ) * φ_prev (y - w))) =
      ∫ y : ℝ, ∫ ρ : ℝ,
        fourier1_c (fun t => φ_L2 t) ρ * ePhase ((x - y) * ρ) * (ePhase (y * τ) * φ_prev (y - w)) := by
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only
    rw [fourier1_inv_eq_c φ_L2 (x - y), ← integral_mul_const]
  rw [hrhs_rew, integral_integral_swap hprod_int]
  have hinner : ∀ ρ : ℝ,
      (∫ y : ℝ, fourier1_c (fun t => φ_L2 t) ρ * ePhase ((x - y) * ρ) * (ePhase (y * τ) * φ_prev (y - w))) =
      fourier1_c (fun t => φ_L2 t) ρ * ePhase (w * τ) * ePhase ((x - w) * ρ) := by
    intro ρ
    by_cases h0 : fourier1_c (fun t => φ_L2 t) ρ = 0
    · simp [h0]
    · have hone : fourier1_c (fun t => φ_prev t) (ρ - τ) = 1 := hφ_nest ρ τ h0 hτ
      have hmp := (measurePreserving_add_right (volume : Measure ℝ) w).integral_comp
        (Homeomorph.addRight w).measurableEmbedding
        (fun y : ℝ => fourier1_c (fun t => φ_L2 t) ρ * ePhase ((x - y) * ρ) * (ePhase (y * τ) * φ_prev (y - w)))
      rw [← hmp]
      have hrew : (fun s : ℝ => fourier1_c (fun t => φ_L2 t) ρ * ePhase ((x - (s + w)) * ρ) *
            (ePhase ((s + w) * τ) * φ_prev (s + w - w))) =
          fun s => (fourier1_c (fun t => φ_L2 t) ρ * ePhase (w * τ) * ePhase ((x - w) * ρ)) *
            (φ_prev s * ePhase (-(s * (ρ - τ)))) := by
        funext s
        have h1 : s + w - w = s := by ring
        rw [h1]
        have harg : (x - (s + w)) * ρ + (s + w) * τ =
            (w * τ + (x - w) * ρ) + -(s * (ρ - τ)) := by ring
        calc fourier1_c (fun t => φ_L2 t) ρ * ePhase ((x - (s + w)) * ρ) * (ePhase ((s + w) * τ) * φ_prev s) =
              fourier1_c (fun t => φ_L2 t) ρ * (ePhase ((x - (s + w)) * ρ) * ePhase ((s + w) * τ)) * φ_prev s := by ring
          _ = fourier1_c (fun t => φ_L2 t) ρ * ePhase ((x - (s + w)) * ρ + (s + w) * τ) * φ_prev s := by
              rw [← ePhase_add_c]
          _ = fourier1_c (fun t => φ_L2 t) ρ * ePhase ((w * τ + (x - w) * ρ) + -(s * (ρ - τ))) * φ_prev s := by
              rw [harg]
          _ = _ := by rw [ePhase_add_c, ePhase_add_c]; ring
      rw [hrew, integral_const_mul]
      change (fourier1_c (fun t => φ_L2 t) ρ * ePhase (w * τ) * ePhase ((x - w) * ρ)) *
        fourier1_c (fun t => φ_prev t) (ρ - τ) = _
      rw [hone, mul_one]
  simp_rw [hinner]
  rw [fourier1_inv_eq_c φ_L2 (x - w), ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun ρ => by ring)

/-- Derivative under the integral sign for Fourier inversion of a compactly supported `fourier4` Schwartz function:
`(iteratedFDeriv ℝ m Γ W) v = ∫ ζ, (∏ r, 2πi (⟨(v r).1, ζ.1⟩ + (v r).2 * ζ.2)) * fourier4 Γ ζ.1 ζ.2 * ePhase (⟨W.1, ζ.1⟩ + W.2 * ζ.2)`. -/
private lemma iteratedFDeriv_fourier4_inv_eq
    (Γ : SchwartzMap (Param 3) ℂ) {δ : ℝ} (hδ : 0 < δ)
    (hΓ_supp : ∀ ξ : Space 3, ∀ τ : ℝ, fourier4_c (fun w => Γ w) ξ τ ≠ 0 → ‖ξ‖ ≤ δ ∧ |τ| ≤ δ)
    (m : ℕ) (W : Param 3) (v : Fin m → Param 3) :
    (iteratedFDeriv ℝ m (fun P => Γ P) W) v =
      ∫ ζ : Param 3,
        (∏ r : Fin m, (2 * (Real.pi : ℂ) * Complex.I * ((inner ℝ (v r).1 ζ.1 + (v r).2 * ζ.2 : ℝ) : ℂ))) *
        fourier4_c (fun u => Γ u) ζ.1 ζ.2 * ePhase (inner ℝ W.1 ζ.1 + W.2 * ζ.2) := by
  have hFT_int : Integrable (fun ζ : Param 3 => fourier4_c (fun u => Γ u) ζ.1 ζ.2) volume :=
    fourier4_integrable_c Γ
  have hFT_cont : Continuous (fun ζ : Param 3 => fourier4_c (fun u => Γ u) ζ.1 ζ.2) :=
    fourier4_continuous_c Γ
  -- Compact support gives polynomial bound on `∏ r, ‖⟨(v r).1, ζ.1⟩ + (v r).2 * ζ.2‖`
  let phaseLin : Param 3 → Param 3 → ℂ := fun H ζ =>
    2 * (Real.pi : ℂ) * Complex.I * ((inner ℝ H.1 ζ.1 + H.2 * ζ.2 : ℝ) : ℂ)
  have hlin_bd : ∀ (H ζ : Param 3), fourier4_c (fun u => Γ u) ζ.1 ζ.2 ≠ 0 →
      ‖phaseLin H ζ‖ ≤ 2 * Real.pi * (2 * δ) * ‖H‖ := by
    intro H ζ hne
    obtain ⟨hξ, hτ⟩ := hΓ_supp ζ.1 ζ.2 hne
    dsimp only [phaseLin]
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    have h1 : |inner ℝ H.1 ζ.1 + H.2 * ζ.2| ≤ 2 * δ * ‖H‖ := by
      have ha : |inner ℝ H.1 ζ.1| ≤ δ * ‖H‖ := by
        calc |inner ℝ H.1 ζ.1| ≤ ‖H.1‖ * ‖ζ.1‖ := abs_real_inner_le_norm H.1 ζ.1
          _ ≤ ‖H‖ * δ := mul_le_mul (norm_fst_le H) hξ (norm_nonneg _) (norm_nonneg _)
          _ = δ * ‖H‖ := by ring
      have hb : |H.2 * ζ.2| ≤ δ * ‖H‖ := by
        rw [abs_mul]
        calc |H.2| * |ζ.2| ≤ ‖H‖ * δ := mul_le_mul (Real.norm_eq_abs H.2 ▸ norm_snd_le H) hτ (abs_nonneg _) (norm_nonneg _)
          _ = δ * ‖H‖ := by ring
      calc |inner ℝ H.1 ζ.1 + H.2 * ζ.2| ≤ |inner ℝ H.1 ζ.1| + |H.2 * ζ.2| := abs_add_le _ _
        _ ≤ δ * ‖H‖ + δ * ‖H‖ := add_le_add ha hb
        _ = 2 * δ * ‖H‖ := by ring
    calc 2 * Real.pi * |inner ℝ H.1 ζ.1 + H.2 * ζ.2| ≤ 2 * Real.pi * (2 * δ * ‖H‖) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 2 * Real.pi * (2 * δ) * ‖H‖ := by ring
  induction m generalizing W with
  | zero =>
    simp only [iteratedFDeriv_zero_apply, Finset.univ_eq_empty, Finset.prod_empty, one_mul]
    exact fourier4_inv_eq_c Γ W
  | succ m ih =>
    -- Differentiate `t ↦ (iteratedFDeriv ℝ m Γ (W + t • H)) v'` at `t = 0` where `H = v 0`, `v' = Fin.tail v`
    let H : Param 3 := v 0
    let v' : Fin m → Param 3 := Fin.tail v
    have hv_eq : v = Fin.cons H v' := (Fin.cons_self_tail v).symm
    have hcd : ContDiff ℝ (∞ : WithTop ℕ∞) (iteratedFDeriv ℝ m (fun P => Γ P)) :=
      Γ.smooth'.iteratedFDeriv_right (i := m) (by simp)
    have hfd_Γ : HasFDerivAt (iteratedFDeriv ℝ m (fun P => Γ P))
        (fderiv ℝ (iteratedFDeriv ℝ m (fun P => Γ P)) (W + (0 : ℝ) • H)) (W + (0 : ℝ) • H) :=
      (hcd.differentiable (by simp) (W + (0 : ℝ) • H)).hasFDerivAt
    have hfd_line : HasDerivAt (fun s : ℝ => W + s • H) H 0 := by
      have h1 : HasDerivAt (fun s : ℝ => W + s • H) (0 + (1 : ℝ) • H) 0 :=
        (hasDerivAt_const (0 : ℝ) W).add ((hasDerivAt_id (0 : ℝ)).smul_const H)
      rw [zero_add, one_smul] at h1
      simpa using h1
    have hfd_ev := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin m => Param 3) ℂ v').hasFDerivAt
      (x := iteratedFDeriv ℝ m (fun P => Γ P) (W + (0 : ℝ) • H))
    have hcomp := (hfd_ev.comp (W + (0 : ℝ) • H) hfd_Γ).comp_hasDerivAt (0 : ℝ) hfd_line
    have hd_lhs : deriv (fun s : ℝ => (iteratedFDeriv ℝ m (fun P => Γ P) (W + s • H)) v') 0 =
        (iteratedFDeriv ℝ (m + 1) (fun P => Γ P) W) v := by
      have h1 := hcomp.deriv
      change deriv (fun s : ℝ => (iteratedFDeriv ℝ m (fun P => Γ P) (W + s • H)) v') 0 = _ at h1
      rw [h1, hv_eq]
      simp [iteratedFDeriv_succ_eq_comp_left]
    -- Differentiate the RHS integral under the integral sign using `hasDerivAt_integral_of_dominated_loc_of_deriv_le`
    let A : Param 3 → ℂ := fun ζ =>
      (∏ r : Fin m, phaseLin (v' r) ζ) * fourier4_c (fun u => Γ u) ζ.1 ζ.2
    let F : ℝ → Param 3 → ℂ := fun s ζ =>
      A ζ * ePhase (inner ℝ (W + s • H).1 ζ.1 + (W + s • H).2 * ζ.2)
    let F' : ℝ → Param 3 → ℂ := fun s ζ =>
      phaseLin H ζ * F s ζ
    have hA_cont : Continuous A := by
      refine (continuous_prod_c Finset.univ (fun r ζ => phaseLin (v' r) ζ) fun r _ => ?_).mul hFT_cont
      dsimp only [phaseLin]
      exact continuous_const.mul (Complex.continuous_ofReal.comp
        ((continuous_const.inner continuous_fst).add (continuous_const.mul continuous_snd)))
    have hA_bd : ∀ ζ : Param 3, ‖A ζ‖ ≤ (∏ r : Fin m, (2 * Real.pi * (2 * δ) * ‖v' r‖)) * ‖fourier4_c (fun u => Γ u) ζ.1 ζ.2‖ := by
      intro ζ
      by_cases h0 : fourier4_c (fun u => Γ u) ζ.1 ζ.2 = 0
      · simp [A, h0]
      · dsimp only [A]
        rw [norm_mul, norm_prod]
        exact mul_le_mul_of_nonneg_right
          (prod_le_prod_nn_c Finset.univ _ _ (fun _ _ => norm_nonneg _) fun r _ => hlin_bd (v' r) ζ h0) (norm_nonneg _)
    have hF_meas : ∀ s : ℝ, AEStronglyMeasurable (F s) volume := fun s =>
      (hA_cont.mul (continuous_ePhase_c.comp
        ((continuous_const.inner continuous_fst).add (continuous_const.mul continuous_snd)))).aestronglyMeasurable
    have hF_int : Integrable (F 0) volume :=
      (hFT_int.norm.const_mul _).mono' (hF_meas 0) (Eventually.of_forall fun ζ => by
        dsimp only [F]; rw [norm_mul, norm_ePhase_c, mul_one]; exact hA_bd ζ)
    have hF'_meas : AEStronglyMeasurable (F' 0) volume := by
      have hpl : Continuous (fun ζ : Param 3 => phaseLin H ζ) :=
        continuous_const.mul (Complex.continuous_ofReal.comp
          ((continuous_const.inner continuous_fst).add (continuous_const.mul continuous_snd)))
      exact (hpl.mul (hA_cont.mul (continuous_ePhase_c.comp
        ((continuous_const.inner continuous_fst).add (continuous_const.mul continuous_snd))))).aestronglyMeasurable
    let bound : Param 3 → ℝ := fun ζ =>
      (2 * Real.pi * (2 * δ) * ‖H‖) * (∏ r : Fin m, (2 * Real.pi * (2 * δ) * ‖v' r‖)) *
        ‖fourier4_c (fun u => Γ u) ζ.1 ζ.2‖
    have hbound_int : Integrable bound volume :=
      (hFT_int.norm.const_mul _).congr (Eventually.of_forall fun _ => by dsimp only [bound])
    have hF'_bd : ∀ (ζ : Param 3) (s : ℝ), ‖F' s ζ‖ ≤ bound ζ := by
      intro ζ s
      by_cases h0 : fourier4_c (fun u => Γ u) ζ.1 ζ.2 = 0
      · simp [F', F, A, bound, h0]
      · change ‖phaseLin H ζ * (A ζ * ePhase (inner ℝ (W + s • H).1 ζ.1 + (W + s • H).2 * ζ.2))‖ ≤ bound ζ
        rw [norm_mul (phaseLin H ζ), norm_mul (A ζ), norm_ePhase_c, mul_one]
        have h1 := hlin_bd H ζ h0
        have h2 := hA_bd ζ
        dsimp only [bound]
        calc ‖phaseLin H ζ‖ * ‖A ζ‖ ≤
              (2 * Real.pi * (2 * δ) * ‖H‖) *
                ((∏ r : Fin m, (2 * Real.pi * (2 * δ) * ‖v' r‖)) * ‖fourier4_c (fun u => Γ u) ζ.1 ζ.2‖) :=
            mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
          _ = _ := by ring
    have hF_deriv : ∀ (ζ : Param 3) (s : ℝ), HasDerivAt (fun t => F t ζ) (F' s ζ) s := by
      intro ζ s
      have hlin : HasDerivAt (fun t : ℝ => inner ℝ (W + t • H).1 ζ.1 + (W + t • H).2 * ζ.2)
          (inner ℝ H.1 ζ.1 + H.2 * ζ.2) s := by
        have hrew : (fun t : ℝ => inner ℝ (W + t • H).1 ζ.1 + (W + t • H).2 * ζ.2) =
            fun t => (inner ℝ W.1 ζ.1 + W.2 * ζ.2) + t * (inner ℝ H.1 ζ.1 + H.2 * ζ.2) := by
          funext t
          simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, inner_add_left,
            inner_smul_left, RCLike.conj_to_real, smul_eq_mul]
          ring
        rw [hrew]
        simpa using (hasDerivAt_const s (inner ℝ W.1 ζ.1 + W.2 * ζ.2)).fun_add
          ((hasDerivAt_id s).mul_const (inner ℝ H.1 ζ.1 + H.2 * ζ.2))
      have heph : HasDerivAt (fun t : ℝ => ePhase (inner ℝ (W + t • H).1 ζ.1 + (W + t • H).2 * ζ.2))
          (phaseLin H ζ * ePhase (inner ℝ (W + s • H).1 ζ.1 + (W + s • H).2 * ζ.2)) s := by
        unfold ePhase phaseLin
        have hc := (hlin.ofReal_comp).const_mul (2 * (Real.pi : ℂ) * Complex.I)
        simpa [mul_comm] using hc.cexp
      have hmul := heph.const_mul (A ζ)
      convert hmul using 1
      dsimp only [F', F]; ring
    have hdom := hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Set.univ) Filter.univ_mem
      (Eventually.of_forall hF_meas) hF_int hF'_meas
      (Eventually.of_forall fun ζ s _ => hF'_bd ζ s) hbound_int
      (Eventually.of_forall fun ζ s _ => hF_deriv ζ s)
    have heq_fun : (fun s : ℝ => (iteratedFDeriv ℝ m (fun P => Γ P) (W + s • H)) v') =
        fun s => ∫ ζ : Param 3, F s ζ := funext fun s => ih (W + s • H) v'
    rw [← hd_lhs, heq_fun, hdom.2.deriv]
    refine integral_congr_ae (Eventually.of_forall fun ζ => ?_)
    dsimp only [F', F, A]
    rw [zero_smul, add_zero, hv_eq, Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    dsimp only [phaseLin]; ring

set_option maxHeartbeats 400000 in
/-- Exact 1D convolution identity for `slice y := (iteratedFDeriv ℝ m Γ (W₀ + y • (0, 1))) v`:
`slice w * φ_L2 (x - w) = ∫ y : ℝ, φ_L2 (x - y) * (slice y * φ_prev (y - w))`. -/
private lemma conv_identity_slice_param3
    (Γ : SchwartzMap (Param 3) ℂ) {δ : ℝ} (hδ : 0 < δ)
    (hΓ_supp : ∀ ξ : Space 3, ∀ τ : ℝ, fourier4_c (fun w => Γ w) ξ τ ≠ 0 → ‖ξ‖ ≤ δ ∧ |τ| ≤ δ)
    (φ_prev φ_L2 : SchwartzMap ℝ ℂ)
    (hφ_nest : ∀ ρ η : ℝ, fourier1_c (fun t => φ_L2 t) ρ ≠ 0 → |η| ≤ δ →
      fourier1_c (fun t => φ_prev t) (ρ - η) = 1)
    (W₀ : Param 3) (m : ℕ) (v : Fin m → Param 3) (w x : ℝ) :
    ((iteratedFDeriv ℝ m (fun P => Γ P) (W₀ + w • ((0 : Space 3), (1 : ℝ)))) v) * φ_L2 (x - w) =
      ∫ y : ℝ, φ_L2 (x - y) *
        (((iteratedFDeriv ℝ m (fun P => Γ P) (W₀ + y • ((0 : Space 3), (1 : ℝ)))) v) * φ_prev (y - w)) := by
  let phaseLin_c : Param 3 → Param 3 → ℂ := fun H ζ =>
    2 * (Real.pi : ℂ) * Complex.I * ((inner ℝ H.1 ζ.1 + H.2 * ζ.2 : ℝ) : ℂ)
  let coeff : Param 3 → ℂ := fun ζ =>
    (∏ r : Fin m, phaseLin_c (v r) ζ) *
      fourier4_c (fun u => Γ u) ζ.1 ζ.2 * ePhase (inner ℝ W₀.1 ζ.1 + W₀.2 * ζ.2)
  have hslice_eq : ∀ y : ℝ,
      (iteratedFDeriv ℝ m (fun P => Γ P) (W₀ + y • ((0 : Space 3), (1 : ℝ)))) v =
        ∫ ζ : Param 3, coeff ζ * ePhase (y * ζ.2) := by
    intro y
    rw [iteratedFDeriv_fourier4_inv_eq Γ hδ hΓ_supp m _ v]
    refine integral_congr_ae (Eventually.of_forall fun ζ => ?_)
    dsimp only [coeff, phaseLin_c]
    have h1 : (W₀ + y • ((0 : Space 3), (1 : ℝ))).1 = W₀.1 := by simp
    have h2 : (W₀ + y • ((0 : Space 3), (1 : ℝ))).2 = W₀.2 + y := by simp
    rw [h1, h2]
    have harg : inner ℝ W₀.1 ζ.1 + (W₀.2 + y) * ζ.2 = (inner ℝ W₀.1 ζ.1 + W₀.2 * ζ.2) + y * ζ.2 := by ring
    rw [harg, ePhase_add_c]; ring
  have hFT_int := fourier4_integrable_c Γ
  have hFT_cont := fourier4_continuous_c Γ
  have hcoeff_int : Integrable coeff volume := by
    let K : ℝ := ∏ r : Fin m, (2 * Real.pi * (2 * δ) * ‖v r‖)
    refine (hFT_int.norm.const_mul K).mono' ?_ (Eventually.of_forall fun ζ => ?_)
    · have hc1 : Continuous (fun ζ : Param 3 => ∏ r : Fin m, phaseLin_c (v r) ζ) := by
        refine continuous_prod_c Finset.univ (fun r ζ => phaseLin_c (v r) ζ) fun r _ => ?_
        dsimp only [phaseLin_c]
        have h1 : Continuous (fun ζ : Param 3 => inner ℝ (v r).1 ζ.1) :=
          (innerSL ℝ (v r).1).continuous.comp continuous_fst
        have h2 : Continuous (fun ζ : Param 3 => (v r).2 * ζ.2) :=
          continuous_const.mul continuous_snd
        exact continuous_const.mul (Complex.continuous_ofReal.comp (h1.add h2))
      have hc2 : Continuous (fun ζ : Param 3 => ePhase (inner ℝ W₀.1 ζ.1 + W₀.2 * ζ.2)) := by
        have h1 : Continuous (fun ζ : Param 3 => inner ℝ W₀.1 ζ.1) :=
          (innerSL ℝ W₀.1).continuous.comp continuous_fst
        have h2 : Continuous (fun ζ : Param 3 => W₀.2 * ζ.2) :=
          continuous_const.mul continuous_snd
        exact continuous_ePhase_c.comp (h1.add h2)
      exact ((hc1.mul hFT_cont).mul hc2).aestronglyMeasurable
    · by_cases h0 : fourier4_c (fun u => Γ u) ζ.1 ζ.2 = 0
      · simp [coeff, h0]
      · obtain ⟨hξ, hτ⟩ := hΓ_supp ζ.1 ζ.2 h0
        dsimp only [coeff, K]
        rw [norm_mul, norm_mul, norm_ePhase_c, mul_one, norm_prod]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        refine prod_le_prod_nn_c Finset.univ _ _ (fun _ _ => norm_nonneg _) (fun r _ => ?_)
        dsimp only [phaseLin_c]
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
          Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
        have h1 : |inner ℝ (v r).1 ζ.1 + (v r).2 * ζ.2| ≤ 2 * δ * ‖v r‖ := by
          have ha : |inner ℝ (v r).1 ζ.1| ≤ δ * ‖v r‖ := by
            calc |inner ℝ (v r).1 ζ.1| ≤ ‖(v r).1‖ * ‖ζ.1‖ := abs_real_inner_le_norm _ _
              _ ≤ ‖v r‖ * δ := mul_le_mul (norm_fst_le _) hξ (norm_nonneg _) (norm_nonneg _)
              _ = δ * ‖v r‖ := by ring
          have hb : |(v r).2 * ζ.2| ≤ δ * ‖v r‖ := by
            rw [abs_mul]
            calc |(v r).2| * |ζ.2| ≤ ‖v r‖ * δ := mul_le_mul (Real.norm_eq_abs _ ▸ norm_snd_le _) hτ (abs_nonneg _) (norm_nonneg _)
              _ = δ * ‖v r‖ := by ring
          linarith [abs_add_le (inner ℝ (v r).1 ζ.1) ((v r).2 * ζ.2)]
        calc 2 * Real.pi * |inner ℝ (v r).1 ζ.1 + (v r).2 * ζ.2| ≤ 2 * Real.pi * (2 * δ * ‖v r‖) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = 2 * Real.pi * (2 * δ) * ‖v r‖ := by ring
  have hφ_prod_int : Integrable (fun y : ℝ => ‖φ_L2 (x - y)‖ * ‖φ_prev (y - w)‖) volume := by
    obtain ⟨M2, hM2⟩ := φ_L2.decay' 0 0
    have hM2_le : ∀ s : ℝ, ‖φ_L2 s‖ ≤ max 0 M2 := fun s => by
      have := hM2 s; simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at this
      exact this.trans (le_max_right _ _)
    have hprev_int : Integrable (fun y : ℝ => ‖φ_prev (y - w)‖) volume :=
      (((measurePreserving_add_right (volume : Measure ℝ) (-w)).integrable_comp_emb
        (Homeomorph.addRight (-w)).measurableEmbedding).mpr φ_prev.integrable.norm).congr
        (Eventually.of_forall fun y => by simp [sub_eq_add_neg])
    refine (hprev_int.const_mul (max 0 M2)).mono'
      (((φ_L2.continuous.comp (continuous_const.sub continuous_id)).norm.mul
        (φ_prev.continuous.comp (continuous_id.sub continuous_const)).norm)).aestronglyMeasurable
      (Eventually.of_forall fun y => by
        rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
        exact mul_le_mul_of_nonneg_right (hM2_le _) (norm_nonneg _))
  have hswap_int : Integrable (fun p : ℝ × Param 3 =>
      φ_L2 (x - p.1) * (coeff p.2 * ePhase (p.1 * p.2.2) * φ_prev (p.1 - w))) (volume.prod volume) := by
    refine (hφ_prod_int.mul_prod hcoeff_int.norm).mono' ?_ (Eventually.of_forall fun p => ?_)
    · exact ((φ_L2.continuous.comp (continuous_const.sub continuous_fst)).aestronglyMeasurable.mul
        (((hcoeff_int.aestronglyMeasurable.comp_snd).mul
          (continuous_ePhase_c.comp (continuous_fst.mul (continuous_snd.comp continuous_snd))).aestronglyMeasurable).mul
          (φ_prev.continuous.comp (continuous_fst.sub continuous_const)).aestronglyMeasurable))
    · rw [norm_mul, norm_mul, norm_mul, norm_ePhase_c, mul_one]; ring_nf; exact le_rfl
  rw [hslice_eq w, ← integral_mul_const]
  have hrhs_pull : (∫ y : ℝ, φ_L2 (x - y) *
        (((iteratedFDeriv ℝ m (fun P => Γ P) (W₀ + y • ((0 : Space 3), (1 : ℝ)))) v) * φ_prev (y - w))) =
      ∫ y : ℝ, ∫ ζ : Param 3, φ_L2 (x - y) * (coeff ζ * ePhase (y * ζ.2) * φ_prev (y - w)) := by
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only
    rw [hslice_eq y, ← integral_mul_const, ← integral_const_mul]
  rw [hrhs_pull, integral_integral_swap hswap_int]
  refine integral_congr_ae (Eventually.of_forall fun ζ => ?_)
  dsimp only
  by_cases h0 : fourier4_c (fun u => Γ u) ζ.1 ζ.2 = 0
  · simp [coeff, h0]
  · have hτ : |ζ.2| ≤ δ := (hΓ_supp ζ.1 ζ.2 h0).2
    have hrew : (∫ y : ℝ, φ_L2 (x - y) * (coeff ζ * ePhase (y * ζ.2) * φ_prev (y - w))) =
        coeff ζ * ∫ y : ℝ, φ_L2 (x - y) * (ePhase (y * ζ.2) * φ_prev (y - w)) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun y => by ring)
    rw [hrew, ← conv_identity_ePhase_1d φ_prev φ_L2 hφ_nest hτ w x]; ring


end S3Conv

namespace S3Osc3D

private def fourier1_o3 (f : ℝ → ℂ) (ρ : ℝ) : ℂ :=
  ∫ t : ℝ, f t * ePhase (-(t * ρ))

private def kappaD_o3 (D : ℝ) (v : ℝ × ℝ) : ℝ :=
  (v.1 ^ 2 + v.2 ^ 2) / (1 + Real.sqrt (1 - (v.1 ^ 2 + v.2 ^ 2) / D ^ 2))

private lemma ePhase_add_o3 (a b : ℝ) : ePhase (a + b) = ePhase a * ePhase b := by
  unfold ePhase; push_cast; rw [← Complex.exp_add]; congr 1; ring

private lemma norm_ePhase_o3 (a : ℝ) : ‖ePhase a‖ = 1 := by
  unfold ePhase
  have harg : 2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) = ((2 * Real.pi * a : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]

private lemma continuous_ePhase_o3 : Continuous ePhase := by
  unfold ePhase
  exact Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)

/-- Uniform `C^k` bound for 1D slices of `kappaD D (s, c)` on `s^2 + c^2 < 9`, `D ≥ 10`,
deduced from `sqrt_cap_slice_iteratedDeriv_bound` and `norm_iteratedDeriv_inv_ofReal_le`. -/
private lemma kappaD_slice_iteratedDeriv_bound
    (hsqrt_bd : ∀ k : ℕ, 1 ≤ k → ∃ C : ℝ, 0 < C ∧
      ∀ (D c s : ℝ), 10 ≤ D → s ^ 2 + c ^ 2 < 9 →
        ContDiffAt ℝ (∞ : WithTop ℕ∞) (fun t => Real.sqrt (1 - (t ^ 2 + c ^ 2) / D ^ 2)) s ∧
        ‖iteratedDeriv k (fun t => Real.sqrt (1 - (t ^ 2 + c ^ 2) / D ^ 2)) s‖ ≤ C / D ^ 2)
    (hinv_bd : ∀ {g : ℝ → ℝ} {a b Λ M : ℝ}, 1 ≤ Λ → 1 ≤ M →
      ∀ (n : ℕ), (∀ s ∈ Set.Icc a b, ContDiffAt ℝ (n : WithTop ℕ∞) g s) →
      (∀ s ∈ Set.Icc a b, Λ ≤ |g s|) →
      (∀ k, 1 ≤ k → k ≤ n → ∀ s ∈ Set.Icc a b, ‖iteratedDeriv k g s‖ ≤ M) →
      ∀ k ≤ n, ∀ s ∈ Set.Icc a b,
        ‖iteratedDeriv k (fun t => ((g t : ℂ))⁻¹) s‖ ≤ (2 * M) ^ k * (Nat.factorial k : ℝ) / Λ)
    (N : ℕ) :
    ∃ C_kap : ℝ, 1 ≤ C_kap ∧
      ∀ (D c s : ℝ), 10 ≤ D → s ^ 2 + c ^ 2 < 9 →
        ContDiffAt ℝ (∞ : WithTop ℕ∞) (fun t => kappaD_o3 D (t, c)) s ∧
        ∀ k ≤ N, ‖iteratedDeriv k (fun t => kappaD_o3 D (t, c)) s‖ ≤ C_kap := by
  -- Uniform bound `M_s ≥ 1` on `iteratedDeriv k (fun t => 1 + √(1 - (t^2+c^2)/D^2))` for `1 ≤ k ≤ N`
  let Cs : ℕ → ℝ := fun k => if h : 1 ≤ k then (hsqrt_bd k h).choose else 1
  have hCs_pos : ∀ k, 0 < Cs k := fun k => by
    dsimp only [Cs]; by_cases h : 1 ≤ k
    · rw [dif_pos h]; exact (hsqrt_bd k h).choose_spec.1
    · rw [dif_neg h]; exact zero_lt_one
  let M : ℝ := 1 + ∑ k ∈ Finset.Icc 1 N, Cs k
  have hM1 : 1 ≤ M := by
    dsimp only [M]
    have hsnn : 0 ≤ ∑ k ∈ Finset.Icc 1 N, Cs k := Finset.sum_nonneg fun k _ => (hCs_pos k).le
    linarith
  let C_kap : ℝ := max 1 (((N + 1 : ℕ) : ℝ) * (2 ^ N : ℝ) * 10 * (2 * M) ^ N * (Nat.factorial N : ℝ))
  refine ⟨C_kap, le_max_left _ _, fun D c s hD hsc => ?_⟩
  have hD2 : (100 : ℝ) ≤ D ^ 2 := by nlinarith
  have hsqrt_cd : ContDiffAt ℝ (∞ : WithTop ℕ∞) (fun t => Real.sqrt (1 - (t ^ 2 + c ^ 2) / D ^ 2)) s :=
    ((hsqrt_bd 1 le_rfl).choose_spec.2 D c s hD hsc).1
  have hden_ge1 : (1 : ℝ) ≤ 1 + Real.sqrt (1 - (s ^ 2 + c ^ 2) / D ^ 2) := by
    linarith [Real.sqrt_nonneg (1 - (s ^ 2 + c ^ 2) / D ^ 2)]
  have hcd_den : ContDiffAt ℝ (∞ : WithTop ℕ∞) (fun t => 1 + Real.sqrt (1 - (t ^ 2 + c ^ 2) / D ^ 2)) s :=
    contDiffAt_const.add hsqrt_cd
  have hcd_num : ContDiffAt ℝ (∞ : WithTop ℕ∞) (fun t : ℝ => t ^ 2 + c ^ 2) s :=
    (contDiffAt_id.pow 2).add contDiffAt_const
  have hcd_kap : ContDiffAt ℝ (∞ : WithTop ℕ∞) (fun t => kappaD_o3 D (t, c)) s := by
    unfold kappaD_o3
    exact hcd_num.div hcd_den (by linarith)
  refine ⟨hcd_kap, fun k hk => ?_⟩
  -- Bound via `Complex.ofReal` + `iteratedDeriv_mul` on `(t^2 + c^2 : ℂ) * ((1 + √...) : ℂ)⁻¹`!
  let g : ℝ → ℝ := fun t => 1 + Real.sqrt (1 - (t ^ 2 + c ^ 2) / D ^ 2)
  have hg_cd : ∀ t ∈ Set.Icc s s, ContDiffAt ℝ (N : WithTop ℕ∞) g t := by
    intro t ht; have hts : t = s := le_antisymm ht.2 ht.1; rw [hts]; exact hcd_den.of_le (by simp)
  have hg_lo : ∀ t ∈ Set.Icc s s, (1 : ℝ) ≤ |g t| := by
    intro t ht; have hts : t = s := le_antisymm ht.2 ht.1; rw [hts, abs_of_pos (by linarith)]; exact hden_ge1
  have hg_hi : ∀ j, 1 ≤ j → j ≤ N → ∀ t ∈ Set.Icc s s, ‖iteratedDeriv j g t‖ ≤ M := by
    intro j hj1 hjN t ht
    have hts : t = s := le_antisymm ht.2 ht.1; rw [hts]
    have hd_const : iteratedDeriv j g s = iteratedDeriv j (fun u => Real.sqrt (1 - (u ^ 2 + c ^ 2) / D ^ 2)) s := by
      have hjeq : (j - 1) + 1 = j := by omega
      have hd_eq : deriv g = deriv (fun u => Real.sqrt (1 - (u ^ 2 + c ^ 2) / D ^ 2)) := by
        funext u; exact deriv_const_add 1
      rw [← hjeq]
      rw [iteratedDeriv_succ', iteratedDeriv_succ', hd_eq]
    rw [hd_const]
    have hb := (hsqrt_bd j hj1).choose_spec.2 D c s hD hsc
    have hCs_eq : (hsqrt_bd j hj1).choose = Cs j := by dsimp only [Cs]; rw [dif_pos hj1]
    have hle_Cs : Cs j / D ^ 2 ≤ Cs j := div_le_self (hCs_pos j).le (by linarith)
    have hle_sum : Cs j ≤ ∑ r ∈ Finset.Icc 1 N, Cs r :=
      Finset.single_le_sum (fun r _ => (hCs_pos r).le) (Finset.mem_Icc.mpr ⟨hj1, hjN⟩)
    rw [hCs_eq] at hb
    dsimp only [M]; linarith [hb.2]
  have hinv_k : ∀ j ≤ N, ‖iteratedDeriv j (fun t => ((g t : ℂ))⁻¹) s‖ ≤ (2 * M) ^ j * (Nat.factorial j : ℝ) / 1 :=
    fun j hj => hinv_bd le_rfl hM1 N hg_cd hg_lo hg_hi j hj s ⟨le_rfl, le_rfl⟩
  -- Cast `kappaD_o3 D (t, c)` to `ℂ` to use `iteratedDeriv_mul` with `hinv_k`
  have hofReal_iter : ∀ (p : ℕ) (h : ℝ → ℝ), iteratedDeriv p (fun t => (h t : ℂ)) s = Complex.ofReal (iteratedDeriv p h s) := by
    intro p
    induction p with
    | zero => intro h; simp [iteratedDeriv_zero]
    | succ p ihp =>
      intro h
      conv_lhs => rw [iteratedDeriv_succ']
      conv_rhs => arg 1; rw [iteratedDeriv_succ']
      have hd_ofReal : deriv (fun t => (h t : ℂ)) = fun t => Complex.ofReal (deriv h t) := by
        funext t
        by_cases hd : DifferentiableAt ℝ h t
        · exact hd.hasDerivAt.ofReal_comp.deriv
        · have hnd : ¬ DifferentiableAt ℝ (fun u => (h u : ℂ)) t := fun h1 => by
            have := (Complex.reCLM.hasFDerivAt.comp t h1.hasFDerivAt).differentiableAt
            exact hd (by simpa [Function.comp_def] using this)
          rw [deriv_zero_of_not_differentiableAt hnd, deriv_zero_of_not_differentiableAt hd, Complex.ofReal_zero]
      rw [hd_ofReal, ihp (deriv h)]
  have hofReal_norm : ∀ (p : ℕ) (h : ℝ → ℝ), ‖iteratedDeriv p h s‖ = ‖iteratedDeriv p (fun t => (h t : ℂ)) s‖ := fun p h => by
    rw [hofReal_iter p h, Complex.norm_real]
  rw [hofReal_norm k (fun t => kappaD_o3 D (t, c))]
  have hrew : (fun t => (kappaD_o3 D (t, c) : ℂ)) = fun t => ((t ^ 2 + c ^ 2 : ℝ) : ℂ) * ((g t : ℂ))⁻¹ := by
    funext t; unfold kappaD_o3 g; push_cast; rw [div_eq_mul_inv]
  rw [hrew]
  have hcd1 : ContDiffAt ℝ (k : WithTop ℕ∞) (fun t => ((t ^ 2 + c ^ 2 : ℝ) : ℂ)) s :=
    (Complex.ofRealCLM.contDiff.contDiffAt.comp s hcd_num).of_le (by simp)
  have hcd2 : ContDiffAt ℝ (k : WithTop ℕ∞) (fun t => ((g t : ℂ))⁻¹) s :=
    ((Complex.ofRealCLM.contDiff.contDiffAt.comp s hcd_den).inv
      (Complex.ofReal_ne_zero.mpr (by show g s ≠ 0; dsimp only [g]; linarith))).of_le (by simp)
  have hleib := iteratedDeriv_mul hcd1 hcd2
  change ‖iteratedDeriv k ((fun t => ((t ^ 2 + c ^ 2 : ℝ) : ℂ)) * (fun t => ((g t : ℂ))⁻¹)) s‖ ≤ C_kap
  rw [hleib]
  have hpoly_bd : ∀ j : ℕ, ‖iteratedDeriv j (fun t => ((t ^ 2 + c ^ 2 : ℝ) : ℂ)) s‖ ≤ 10 := by
    intro j
    rw [← hofReal_norm j (fun t => t ^ 2 + c ^ 2)]
    have hs_abs : |s| ≤ 3 := by
      have : |s| ^ 2 ≤ 3 ^ 2 := by rw [sq_abs]; nlinarith [sq_nonneg c]
      nlinarith [abs_nonneg s]
    have hd1 : deriv (fun t : ℝ => t ^ 2 + c ^ 2) = fun t => 2 * t := by
      funext t; have h := (hasDerivAt_pow 2 t).fun_add (hasDerivAt_const t (c ^ 2)); simpa using h.deriv
    have hd2 : deriv (fun t : ℝ => 2 * t) = fun _ => (2 : ℝ) := by
      funext t; have h := (hasDerivAt_id t).const_mul (2 : ℝ); simpa using h.deriv
    match j with
    | 0 => simp only [iteratedDeriv_zero, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ s ^ 2 + c ^ 2)]; linarith
    | 1 => rw [iteratedDeriv_one, hd1, Real.norm_eq_abs, abs_mul, abs_of_pos two_pos]; linarith
    | 2 => rw [iteratedDeriv_succ, iteratedDeriv_one, hd1, hd2]; norm_num
    | m + 3 =>
      rw [iteratedDeriv_succ', hd1, iteratedDeriv_succ', hd2, iteratedDeriv_succ']
      have hd0 : deriv (fun _ : ℝ => (2 : ℝ)) = (0 : ℝ → ℝ) := funext fun _ => deriv_const _ _
      rw [hd0, iteratedDeriv_const_zero, norm_zero]; norm_num
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ j ∈ Finset.range (k + 1),
      ‖((Nat.choose k j : ℕ) : ℂ) * iteratedDeriv j (fun t => ((t ^ 2 + c ^ 2 : ℝ) : ℂ)) s *
        iteratedDeriv (k - j) (fun t => ((g t : ℂ))⁻¹) s‖ ≤
      (2 ^ N : ℝ) * 10 * (2 * M) ^ N * (Nat.factorial N : ℝ) := by
    intro j hj
    have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [norm_mul, norm_mul, Complex.norm_natCast]
    have hch : (Nat.choose k j : ℝ) ≤ (2 ^ N : ℝ) := by
      have h1 : Nat.choose k j ≤ 2 ^ k := Nat.choose_le_two_pow k j
      have h2 : 2 ^ k ≤ 2 ^ N := Nat.pow_le_pow_right (by norm_num) hk
      exact_mod_cast h1.trans h2
    have h1 := hpoly_bd j
    have h2 := hinv_k (k - j) (by omega)
    rw [div_one] at h2
    have hpow : (2 * M) ^ (k - j) ≤ (2 * M) ^ N := pow_le_pow_right₀ (by linarith) (by omega)
    have hfac : (Nat.factorial (k - j) : ℝ) ≤ (Nat.factorial N : ℝ) := by
      exact_mod_cast Nat.factorial_le (by omega : k - j ≤ N)
    have h2' : ‖iteratedDeriv (k - j) (fun t => ((g t : ℂ))⁻¹) s‖ ≤ (2 * M) ^ N * (Nat.factorial N : ℝ) :=
      h2.trans (mul_le_mul hpow hfac (Nat.cast_nonneg _) (by positivity))
    calc (Nat.choose k j : ℝ) * ‖iteratedDeriv j (fun t => ((t ^ 2 + c ^ 2 : ℝ) : ℂ)) s‖ *
          ‖iteratedDeriv (k - j) (fun t => ((g t : ℂ))⁻¹) s‖ ≤
        (2 ^ N : ℝ) * 10 * ((2 * M) ^ N * (Nat.factorial N : ℝ)) :=
      mul_le_mul (mul_le_mul hch h1 (norm_nonneg _) (by positivity)) h2' (norm_nonneg _) (by positivity)
      _ = (2 ^ N : ℝ) * 10 * (2 * M) ^ N * (Nat.factorial N : ℝ) := by ring
  calc ∑ j ∈ Finset.range (k + 1), _ ≤
        ∑ _j ∈ Finset.range (k + 1), ((2 ^ N : ℝ) * 10 * (2 * M) ^ N * (Nat.factorial N : ℝ)) :=
      Finset.sum_le_sum hterm
    _ = ((k + 1 : ℕ) : ℝ) * ((2 ^ N : ℝ) * 10 * (2 * M) ^ N * (Nat.factorial N : ℝ)) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ ((N + 1 : ℕ) : ℝ) * ((2 ^ N : ℝ) * 10 * (2 * M) ^ N * (Nat.factorial N : ℝ)) := by
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact_mod_cast Nat.succ_le_succ hk
    _ ≤ C_kap := by
      refine le_trans (le_of_eq ?_) (le_max_right _ _)
      ring


end S3Osc3D

namespace S3Osc3D2

private def fourier1_p2 (f : ℝ → ℂ) (ρ : ℝ) : ℂ :=
  ∫ t : ℝ, f t * ePhase (-(t * ρ))

private def kappaD_p2 (D : ℝ) (v : ℝ × ℝ) : ℝ :=
  (v.1 ^ 2 + v.2 ^ 2) / (1 + Real.sqrt (1 - (v.1 ^ 2 + v.2 ^ 2) / D ^ 2))

private lemma ePhase_add_p2 (a b : ℝ) : ePhase (a + b) = ePhase a * ePhase b := by
  unfold ePhase; push_cast; rw [← Complex.exp_add]; congr 1; ring

private lemma norm_ePhase_p2 (a : ℝ) : ‖ePhase a‖ = 1 := by
  unfold ePhase
  have harg : 2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) = ((2 * Real.pi * a : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]

private lemma continuous_ePhase_p2 : Continuous ePhase := by
  unfold ePhase
  exact Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)

/-- 1D `iteratedDeriv` of `star ∘ f` equals `star (iteratedDeriv k f s)`. -/
private lemma iteratedDeriv_star_eq (f : ℝ → ℂ) (k : ℕ) (s : ℝ) :
    iteratedDeriv k (fun t => star (f t)) s = star (iteratedDeriv k f s) := by
  induction k generalizing f with
  | zero => simp [iteratedDeriv_zero]
  | succ k ih =>
    conv_lhs => rw [iteratedDeriv_succ']
    conv_rhs => rw [iteratedDeriv_succ']
    have hd : deriv (fun t => star (f t)) = fun t => star (deriv f t) := by
      funext t
      by_cases h : DifferentiableAt ℝ f t
      · exact (Complex.conjCLE.hasFDerivAt.comp_hasDerivAt t h.hasDerivAt).deriv
      · have hnd : ¬ DifferentiableAt ℝ (fun u => star (f u)) t := fun h1 => by
          have := (Complex.conjCLE.hasFDerivAt.comp t h1.hasFDerivAt).differentiableAt
          exact h (by simpa [Function.comp_def] using this)
        rw [deriv_zero_of_not_differentiableAt hnd, deriv_zero_of_not_differentiableAt h, star_zero]
    rw [hd, ih (deriv f)]

set_option maxHeartbeats 400000 in
/-- Differentiation under a compactly supported `Icc (-2) 2` integral in a parameter `s`
for any order `k : ℕ`, assuming continuous partial derivatives bounded uniformly on `U × [-2, 2]`. -/
private lemma iteratedDeriv_integral_Icc2
    {U : Set ℝ} (hU : IsOpen U) {F : ℝ → ℝ → ℂ} {M : ℝ} (hM : 0 ≤ M) (N : ℕ)
    (hF_supp : ∀ s ∈ U, ∀ y : ℝ, 2 < |y| → F s y = 0)
    (hF_cd : ∀ s ∈ U, ∀ y ∈ Set.Icc (-2 : ℝ) 2, ContDiffAt ℝ (N : WithTop ℕ∞) (fun t => F t y) s)
    (hF_cont : ∀ k ≤ N, ContinuousOn (fun p : ℝ × ℝ => iteratedDeriv k (fun t => F t p.2) p.1) (U ×ˢ Set.Icc (-2 : ℝ) 2))
    (hF_bd : ∀ k ≤ N, ∀ s ∈ U, ∀ y ∈ Set.Icc (-2 : ℝ) 2, ‖iteratedDeriv k (fun t => F t y) s‖ ≤ M) :
    ∀ k ≤ N, ∀ s ∈ U,
      ContDiffAt ℝ ((N - k : ℕ) : WithTop ℕ∞) (fun t => ∫ y : ℝ, F t y) s ∧
      iteratedDeriv k (fun t => ∫ y : ℝ, F t y) s = ∫ y in Set.Icc (-2 : ℝ) 2, iteratedDeriv k (fun t => F t y) s ∧
      ‖iteratedDeriv k (fun t => ∫ y : ℝ, F t y) s‖ ≤ 4 * M := by
  have hIcc_vol : (volume : Measure ℝ).real (Set.Icc (-2 : ℝ) 2) = 4 := by
    rw [Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by norm_num)]; norm_num
  have hIcc_fin : (volume : Measure ℝ) (Set.Icc (-2 : ℝ) 2) ≠ ⊤ := by
    rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top
  -- First prove: for any `k < N` and `s ∈ U`, `HasDerivAt (fun t => ∫ y in Icc (-2) 2, iteratedDeriv k (fun u => F u y) t) (∫ y in Icc (-2) 2, iteratedDeriv (k + 1) (fun u => F u y) s) s`
  have hstep_deriv : ∀ k < N, ∀ s ∈ U,
      HasDerivAt (fun t => ∫ y in Set.Icc (-2 : ℝ) 2, iteratedDeriv k (fun u => F u y) t)
        (∫ y in Set.Icc (-2 : ℝ) 2, iteratedDeriv (k + 1) (fun u => F u y) s) s := by
    intro k hkN s hs
    have hmeas_k : ∀ t ∈ U, AEStronglyMeasurable (fun y => iteratedDeriv k (fun u => F u y) t) (volume.restrict (Set.Icc (-2 : ℝ) 2)) := by
      intro t ht
      have hc : ContinuousOn (fun y => iteratedDeriv k (fun u => F u y) t) (Set.Icc (-2 : ℝ) 2) :=
        (hF_cont k hkN.le).comp (continuousOn_const.prodMk continuousOn_id) (fun y hy => ⟨ht, hy⟩)
      exact hc.aestronglyMeasurable measurableSet_Icc
    have hint_k : IntegrableOn (fun y => iteratedDeriv k (fun u => F u y) s) (Set.Icc (-2 : ℝ) 2) volume :=
      (integrableOn_const hIcc_fin : IntegrableOn (fun _ : ℝ => M) (Set.Icc (-2 : ℝ) 2) volume).mono'
        (hmeas_k s hs) ((ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall fun y hy =>
          hF_bd k hkN.le s hs y hy))
    have hmeas_k1 : AEStronglyMeasurable (fun y => iteratedDeriv (k + 1) (fun u => F u y) s) (volume.restrict (Set.Icc (-2 : ℝ) 2)) := by
      have hc : ContinuousOn (fun y => iteratedDeriv (k + 1) (fun u => F u y) s) (Set.Icc (-2 : ℝ) 2) :=
        (hF_cont (k + 1) hkN).comp (continuousOn_const.prodMk continuousOn_id) (fun y hy => ⟨hs, hy⟩)
      exact hc.aestronglyMeasurable measurableSet_Icc
    have hdiff_y : ∀ y ∈ Set.Icc (-2 : ℝ) 2, ∀ t ∈ U,
        HasDerivAt (fun u => iteratedDeriv k (fun r => F r y) u) (iteratedDeriv (k + 1) (fun r => F r y) t) t := by
      intro y hy t ht
      rw [iteratedDeriv_succ]
      have hiter : ∀ j ≤ N, ContDiffAt ℝ ((N - j : ℕ) : WithTop ℕ∞) (iteratedDeriv j (fun u => F u y)) t := by
        intro j
        induction j with
        | zero => intro _; simpa [iteratedDeriv_zero] using hF_cd t ht y hy
        | succ j ihj =>
          intro hjN
          rw [iteratedDeriv_succ]
          have hprev := ihj (by omega)
          have hfd := hprev.fderiv_right (m := ((N - (j + 1) : ℕ) : WithTop ℕ∞)) (by
            have : (N - (j + 1)) + 1 = N - j := by omega
            exact_mod_cast this.le)
          have heq : deriv (iteratedDeriv j (fun u => F u y)) =
              fun r => (ContinuousLinearMap.apply ℝ ℂ (1 : ℝ)) (fderiv ℝ (iteratedDeriv j (fun u => F u y)) r) :=
            funext fun r => by simp
          rw [heq]; exact hfd.continuousLinearMap_comp (ContinuousLinearMap.apply ℝ ℂ (1 : ℝ))
      have hcd_k : ContDiffAt ℝ (1 : WithTop ℕ∞) (iteratedDeriv k (fun u => F u y)) t :=
        (hiter k hkN.le).of_le (by exact_mod_cast (show 1 ≤ N - k by omega))
      exact (hcd_k.differentiableAt (by simp)).hasDerivAt
    have hdom := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Set.Icc (-2 : ℝ) 2))
      (s := U) (hU.mem_nhds hs)
      (Filter.eventually_of_mem (hU.mem_nhds hs) hmeas_k) hint_k hmeas_k1
      ((ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall fun y hy t ht => hF_bd (k + 1) hkN t ht y hy))
      (integrableOn_const hIcc_fin)
      ((ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall hdiff_y))
    exact hdom.2
  -- Also note `∫ y, F t y = ∫ y in Icc (-2) 2, F t y` for `t ∈ U`
  have hsupp_eq : ∀ t ∈ U, (∫ y : ℝ, F t y) = ∫ y in Set.Icc (-2 : ℝ) 2, F t y := by
    intro t ht
    rw [← integral_indicator measurableSet_Icc]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    rw [Set.indicator_apply]
    split_ifs with hy
    · rfl
    · have hgt : 2 < |y| := by
        rw [Set.mem_Icc, not_and_or, not_le, not_le] at hy
        rcases hy with h1 | h2
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      exact hF_supp t ht y hgt
  -- Prove `iteratedDeriv k (fun t => ∫ y, F t y) s = ∫ y in Icc (-2) 2, iteratedDeriv k (fun t => F t y) s`
  have hiter_eq : ∀ k ≤ N, ∀ s ∈ U,
      iteratedDeriv k (fun t => ∫ y : ℝ, F t y) s =
        ∫ y in Set.Icc (-2 : ℝ) 2, iteratedDeriv k (fun t => F t y) s := by
    intro k
    induction k with
    | zero =>
      intro _ s hs
      simpa [iteratedDeriv_zero] using hsupp_eq s hs
    | succ k ih =>
      intro hkN s hs
      rw [iteratedDeriv_succ]
      have hev : iteratedDeriv k (fun t => ∫ y : ℝ, F t y) =ᶠ[nhds s]
          fun t => ∫ y in Set.Icc (-2 : ℝ) 2, iteratedDeriv k (fun u => F u y) t :=
        Filter.eventually_of_mem (hU.mem_nhds hs) (fun t ht => ih (by omega) t ht)
      rw [hev.deriv_eq, (hstep_deriv k hkN s hs).deriv]
  -- Continuity of `s ↦ ∫ y in Icc (-2) 2, iteratedDeriv k (fun u => F u y) s` on `U`
  have hcont_k : ∀ k ≤ N, ContinuousOn (fun s => ∫ y in Set.Icc (-2 : ℝ) 2, iteratedDeriv k (fun u => F u y) s) U := by
    intro k hkN
    refine continuousOn_iff_continuous_restrict.mpr ?_
    refine continuous_of_dominated (bound := fun _ => M) ?_ ?_ (integrableOn_const hIcc_fin) ?_
    · intro s
      have hc : ContinuousOn (fun y => iteratedDeriv k (fun u => F u y) s.1) (Set.Icc (-2 : ℝ) 2) :=
        (hF_cont k hkN).comp (continuousOn_const.prodMk continuousOn_id) (fun y hy => ⟨s.2, hy⟩)
      exact hc.aestronglyMeasurable measurableSet_Icc
    · intro s
      exact (ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall fun y hy => hF_bd k hkN s.1 s.2 y hy)
    · exact (ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall fun y hy => by
        have hc : ContinuousOn (fun s => iteratedDeriv k (fun u => F u y) s) U :=
          (hF_cont k hkN).comp (continuousOn_id.prodMk continuousOn_const) (fun s hs => ⟨hs, hy⟩)
        exact continuousOn_iff_continuous_restrict.mp hc)
  -- `ContDiffAt` by downward induction on `m = N - k`!
  have hcd_int : ∀ m : ℕ, ∀ k ≤ N, m ≤ N - k → ∀ s ∈ U,
      ContDiffAt ℝ (m : WithTop ℕ∞) (fun t => ∫ y in Set.Icc (-2 : ℝ) 2, iteratedDeriv k (fun u => F u y) t) s := by
    intro m
    induction m with
    | zero =>
      intro k hkN _ s hs
      rw [Nat.cast_zero, contDiffAt_zero]
      exact ⟨U, hU.mem_nhds hs, hcont_k k hkN⟩
    | succ m ihm =>
      intro k hkN hm s hs
      have hcd_on : ContDiffOn ℝ ((m + 1 : ℕ) : WithTop ℕ∞)
          (fun t => ∫ y in Set.Icc (-2 : ℝ) 2, iteratedDeriv k (fun u => F u y) t) U := by
        have hcast : (((m + 1 : ℕ) : WithTop ℕ∞)) = ((m : ℕ) : WithTop ℕ∞) + 1 := by push_cast; rfl
        rw [hcast, contDiffOn_succ_iff_deriv_of_isOpen hU]
        refine ⟨fun t ht => (hstep_deriv k (by omega) t ht).differentiableAt.differentiableWithinAt,
          fun h => by simp at h, ?_⟩
        have hderiv_on : Set.EqOn (deriv (fun t => ∫ y in Set.Icc (-2 : ℝ) 2, iteratedDeriv k (fun u => F u y) t))
            (fun t => ∫ y in Set.Icc (-2 : ℝ) 2, iteratedDeriv (k + 1) (fun u => F u y) t) U :=
          fun t ht => (hstep_deriv k (by omega) t ht).deriv
        have hcd_rhs : ContDiffOn ℝ ((m : ℕ) : WithTop ℕ∞)
            (fun t => ∫ y in Set.Icc (-2 : ℝ) 2, iteratedDeriv (k + 1) (fun u => F u y) t) U :=
          fun t ht => (ihm (k + 1) (by omega) (by omega) t ht).contDiffWithinAt
        exact hcd_rhs.congr hderiv_on
      exact hcd_on.contDiffAt (hU.mem_nhds hs)
  intro k hkN s hs
  have heq_f : (fun t => ∫ y : ℝ, F t y) =ᶠ[nhds s] fun t => ∫ y in Set.Icc (-2 : ℝ) 2, F t y :=
    Filter.eventually_of_mem (hU.mem_nhds hs) hsupp_eq
  refine ⟨?_, hiter_eq k hkN s hs, ?_⟩
  · have hcd0 := hcd_int (N - k) 0 (Nat.zero_le N) (by omega) s hs
    exact hcd0.congr_of_eventuallyEq (heq_f.mono fun t ht => by simpa [iteratedDeriv_zero] using ht)
  · rw [hiter_eq k hkN s hs]
    calc ‖∫ y in Set.Icc (-2 : ℝ) 2, iteratedDeriv k (fun t => F t y) s‖ ≤
          ∫ y in Set.Icc (-2 : ℝ) 2, ‖iteratedDeriv k (fun t => F t y) s‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ _y in Set.Icc (-2 : ℝ) 2, M := by
          refine setIntegral_mono_on ?_ (integrableOn_const hIcc_fin) measurableSet_Icc (fun y hy => hF_bd k hkN s hs y hy)
          have hc : ContinuousOn (fun y => iteratedDeriv k (fun u => F u y) s) (Set.Icc (-2 : ℝ) 2) :=
            (hF_cont k hkN).comp (continuousOn_const.prodMk continuousOn_id) (fun y hy => ⟨hs, hy⟩)
          exact (integrableOn_const hIcc_fin : IntegrableOn (fun _ : ℝ => M) (Set.Icc (-2 : ℝ) 2) volume).mono'
            (hc.norm.aestronglyMeasurable measurableSet_Icc) ((ae_restrict_iff' measurableSet_Icc).mpr
              (Eventually.of_forall fun y hy => by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hF_bd k hkN s hs y hy))
      _ = 4 * M := by rw [setIntegral_const, smul_eq_mul, hIcc_vol]

/-- 1D oscillatory slice bound along `s ∈ [-√(5 - c²), √(5 - c²)]` when `|z| ≥ R / 10`,
`R ≥ max 200 (40 / r_in)`, `r_in / 2 ≤ |ρ| ≤ R_out + 1`, `|a'| ≤ 2`, `D ≥ 10`. -/
private lemma osc_slice_v_bound
    (hibp6 : ∀ {a b : ℝ}, a ≤ b →
      ∃ C_ibp : ℝ → ℝ,
        (∀ M, 1 ≤ M → 0 ≤ C_ibp M) ∧
        ∀ {F : ℝ → ℂ} {Ψ : ℝ → ℝ} {A_F Λ M : ℝ},
          0 ≤ A_F → 1 ≤ Λ → 1 ≤ M →
          (∀ s ∈ Set.Icc a b, ContDiffAt ℝ (6 : WithTop ℕ∞) F s) →
          (∀ s ∈ Set.Icc a b, ContDiffAt ℝ (7 : WithTop ℕ∞) Ψ s) →
          (∀ k < 6, iteratedDeriv k F a = 0 ∧ iteratedDeriv k F b = 0) →
          (∀ k ≤ 6, ∀ s ∈ Set.Icc a b, ‖iteratedDeriv k F s‖ ≤ A_F) →
          (∀ s ∈ Set.Icc a b, Λ ≤ |deriv Ψ s|) →
          (∀ k, 1 ≤ k → k ≤ 6 → ∀ s ∈ Set.Icc a b, ‖iteratedDeriv (k + 1) Ψ s‖ ≤ M) →
          ‖∫ s in a..b, F s * ePhase (Ψ s)‖ ≤ (b - a) * C_ibp M * A_F / Λ ^ 6)
    (hkap_deriv : ∀ {D c s : ℝ}, 10 ≤ D → s ^ 2 + c ^ 2 ≤ 25 / 4 →
      |deriv (fun t => kappaD_p2 D (t, c)) s| ≤ 4)
    {C_kap7 : ℝ} (hC_kap7 : 1 ≤ C_kap7)
    (hkap_bd7 : ∀ (D c s : ℝ), 10 ≤ D → s ^ 2 + c ^ 2 < 9 →
      ContDiffAt ℝ (∞ : WithTop ℕ∞) (fun t => kappaD_p2 D (t, c)) s ∧
      ∀ k ≤ 7, ‖iteratedDeriv k (fun t => kappaD_p2 D (t, c)) s‖ ≤ C_kap7)
    {r_in R_out : ℝ} (hr_in : 0 < r_in) (hR_out : r_in ≤ R_out) :
    ∃ C_sl : ℝ, 0 < C_sl ∧
      ∀ {D c ρ b₀ z a' R M_A : ℝ} {F : ℝ → ℂ},
        10 ≤ D → c ^ 2 ≤ 21 / 5 →
        r_in / 2 ≤ |ρ| → |ρ| ≤ R_out + 1 →
        |a'| ≤ 2 → max 200 (80 / r_in) ≤ R → R / 10 ≤ |z| → 0 ≤ M_A →
        (∀ s : ℝ, 21 / 5 < s ^ 2 + c ^ 2 → F s = 0) →
        (∀ s : ℝ, s ^ 2 + c ^ 2 < 6 → ContDiffAt ℝ (6 : WithTop ℕ∞) F s) →
        (∀ k ≤ 6, ∀ s : ℝ, s ^ 2 + c ^ 2 < 6 → ‖iteratedDeriv k F s‖ ≤ M_A) →
        ‖∫ s : ℝ, F s * ePhase (ρ * (b₀ + z * s - a' * kappaD_p2 D (s, c)))‖ ≤
          C_sl * M_A / R ^ 6 := by
  -- Note `hibp6` gives a constant that may depend on `a, b`; to get a uniform constant over `c`,
  -- we apply `hibp6` on a FIXED interval `[-3, 3]`? Wait: `s^2 + c^2` could reach `9 + 21/5 > 9` on `[-3, 3]`!
  -- Better: reparametrize `[a(c), b(c)] = [-L, L]` to `[-1, 1]` via `s = L * u`!
  -- On `[-1, 1]` FIXED, `L = √(5 - c²) ∈ [√(4/5), √5] ⊂ [1/2, 3]`!
  obtain ⟨C_ibp, hC_ibp_nn, hibp_unit⟩ := hibp6 (a := (-1 : ℝ)) (b := 1) (by norm_num)
  let M_phase : ℝ := max 1 (2 * (R_out + 1) * (3 ^ 7 : ℝ) * C_kap7)
  have hM_phase : 1 ≤ M_phase := le_max_left _ _
  let C_sl : ℝ := max 1 (6 * C_ibp M_phase * (3 ^ 6 : ℝ) / (r_in / 80) ^ 6)
  refine ⟨C_sl, lt_of_lt_of_le zero_lt_one (le_max_left _ _),
    fun {D c ρ b₀ z a' R M_A F} hD hc hρ_lo hρ_hi ha' hR hz hMA hF_supp hF_cd hF_bd => ?_⟩
  let L : ℝ := Real.sqrt (5 - c ^ 2)
  have h5c_ge : (4 / 5 : ℝ) ≤ 5 - c ^ 2 := by linarith
  have h5c_le : 5 - c ^ 2 ≤ 5 := by linarith [sq_nonneg c]
  have hL_ge : (1 / 2 : ℝ) ≤ L := by
    dsimp only [L]
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    exact Real.sqrt_le_sqrt (by linarith)
  have hL_le : L ≤ 3 := by
    dsimp only [L]
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
    exact Real.sqrt_le_sqrt (by linarith)
  have hL_pos : 0 < L := by linarith
  have hL_sq : L ^ 2 = 5 - c ^ 2 := Real.sq_sqrt (by linarith)
  -- Rewrite `∫ s : ℝ, ... = ∫ s in (-L)..L, ... = L * ∫ u in (-1)..1, F (L * u) * ePhase (Ψ (L * u))`
  let Ψ₀ : ℝ → ℝ := fun s => ρ * (b₀ + z * s - a' * kappaD_p2 D (s, c))
  have hint_eq : (∫ s : ℝ, F s * ePhase (Ψ₀ s)) = ∫ s in (-L)..L, F s * ePhase (Ψ₀ s) := by
    rw [intervalIntegral.integral_of_le (by linarith : -L ≤ L), ← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae (Eventually.of_forall fun s => ?_)
    rw [Set.indicator_apply]
    split_ifs with hs
    · rfl
    · have hgt : 21 / 5 < s ^ 2 + c ^ 2 := by
        rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at hs
        have hsq : L ^ 2 ≤ s ^ 2 := by
          rcases hs with h1 | h2
          · have : L ≤ -s := by linarith
            calc L ^ 2 ≤ (-s) ^ 2 := pow_le_pow_left₀ hL_pos.le this 2
              _ = s ^ 2 := neg_sq s
          · exact pow_le_pow_left₀ hL_pos.le h2.le 2
        linarith [hL_sq]
      dsimp only
      rw [hF_supp s hgt, zero_mul]
  have hscale : (∫ s in (-L)..L, F s * ePhase (Ψ₀ s)) =
      L • ∫ u in (-1 : ℝ)..1, F (L * u) * ePhase (Ψ₀ (L * u)) := by
    have h := intervalIntegral.integral_comp_mul_left (a := (-1 : ℝ)) (b := 1) (c := L)
      (f := fun s => F s * ePhase (Ψ₀ s)) hL_pos.ne'
    rw [mul_neg, mul_one] at h
    have hinv : L • (L⁻¹ • ∫ s in (-L)..L, F s * ePhase (Ψ₀ s)) = ∫ s in (-L)..L, F s * ePhase (Ψ₀ s) := by
      rw [smul_smul, mul_inv_cancel₀ hL_pos.ne', one_smul]
    rw [← hinv, ← h]
  rw [hint_eq, hscale, norm_smul, Real.norm_of_nonneg hL_pos.le]
  -- Apply `hibp_unit` to `Fu(u) = F (L * u)` and `Ψu(u) = Ψ₀ (L * u)` on `[-1, 1]`!
  let Fu : ℝ → ℂ := fun u => F (L * u)
  let Ψu : ℝ → ℝ := fun u => Ψ₀ (L * u)
  have hLu_in : ∀ u ∈ Set.Icc (-1 : ℝ) 1, (L * u) ^ 2 + c ^ 2 ≤ 5 := by
    intro u hu
    have hu2 : u ^ 2 ≤ 1 := by
      have : |u| ≤ 1 := abs_le.mpr hu
      rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) this 2).trans (by norm_num)
    have : (L * u) ^ 2 = L ^ 2 * u ^ 2 := by ring
    rw [this]; nlinarith [hL_sq, sq_nonneg L]
  have hiter_scale_gen : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (f : ℝ → E) (k : ℕ) (u : ℝ),
      iteratedDeriv k (fun t => f (L * t)) u = (L ^ k) • iteratedDeriv k f (L * u) := by
    intro E _ _ f k
    induction k generalizing f with
    | zero => intro u; simp [iteratedDeriv_zero]
    | succ k ih =>
      intro u
      rw [iteratedDeriv_succ']
      have hd : deriv (fun t => f (L * t)) = fun t => L • deriv f (L * t) := by
        funext t
        by_cases hdiff : DifferentiableAt ℝ f (L * t)
        · have hc : HasDerivAt (fun s => f (L * s)) (L • deriv f (L * t)) t := by
            have h1 := hdiff.hasDerivAt.scomp t ((hasDerivAt_id t).const_mul L)
            simpa only [Function.comp_def, mul_one] using h1
          exact hc.deriv
        · have hnd : ¬ DifferentiableAt ℝ (fun s => f (L * s)) t := fun h1 => by
            have h1' : DifferentiableAt ℝ (fun s => f (L * s)) (L⁻¹ * (L * t)) := by
              rwa [inv_mul_cancel_left₀ hL_pos.ne']
            have h2 := h1'.comp (L * t) (differentiableAt_id.const_mul L⁻¹)
            have hfun : ((fun s => f (L * s)) ∘ fun x => L⁻¹ * x) = f := funext fun x => by
              simp [mul_inv_cancel_left₀ hL_pos.ne']
            rw [hfun] at h2; exact hdiff h2
          rw [deriv_zero_of_not_differentiableAt hnd, deriv_zero_of_not_differentiableAt hdiff, smul_zero]
      rw [hd]
      have hsmul_f : (fun t => L • deriv f (L * t)) = L • fun t => deriv f (L * t) := rfl
      rw [hsmul_f, iteratedDeriv_const_smul_field, ih (deriv f) u, smul_smul, pow_succ',
        ← congrFun (iteratedDeriv_succ' (f := f) (n := k)) (L * u)]
  have hiter_scale_C : ∀ (k : ℕ) (u : ℝ), iteratedDeriv k Fu u = ((L ^ k : ℝ) : ℂ) * iteratedDeriv k F (L * u) :=
    fun k u => by simpa [Fu, Complex.real_smul] using hiter_scale_gen F k u
  have hiter_scale_R : ∀ (k : ℕ) (u : ℝ), iteratedDeriv k Ψu u = L ^ k * iteratedDeriv k Ψ₀ (L * u) :=
    fun k u => by simpa [Ψu, smul_eq_mul] using hiter_scale_gen Ψ₀ k u
  have hFu_cd : ∀ u ∈ Set.Icc (-1 : ℝ) 1, ContDiffAt ℝ (6 : WithTop ℕ∞) Fu u := fun u hu =>
    (hF_cd (L * u) (by linarith [hLu_in u hu])).comp u (contDiffAt_const.mul contDiffAt_id)
  have hΨ₀_cd : ∀ s : ℝ, s ^ 2 + c ^ 2 < 9 → ContDiffAt ℝ (∞ : WithTop ℕ∞) Ψ₀ s := fun s hs =>
    contDiffAt_const.mul ((contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id)).sub
      (contDiffAt_const.mul (hkap_bd7 D c s hD hs).1))
  have hΨu_cd : ∀ u ∈ Set.Icc (-1 : ℝ) 1, ContDiffAt ℝ (7 : WithTop ℕ∞) Ψu u := fun u hu =>
    ((hΨ₀_cd (L * u) (by linarith [hLu_in u hu])).of_le (by simp)).comp u (contDiffAt_const.mul contDiffAt_id)
  have hFu_van : ∀ k < 6, iteratedDeriv k Fu (-1) = 0 ∧ iteratedDeriv k Fu 1 = 0 := by
    intro k _
    have hvan_at : ∀ u₀ : ℝ, u₀ ^ 2 = 1 → iteratedDeriv k Fu u₀ = 0 := by
      intro u₀ hu₀
      have hopen : IsOpen {u : ℝ | 21 / 5 < (L * u) ^ 2 + c ^ 2} :=
        isOpen_lt continuous_const (((continuous_const.mul continuous_id).pow 2).add continuous_const)
      have hmem : u₀ ∈ {u : ℝ | 21 / 5 < (L * u) ^ 2 + c ^ 2} := by
        show 21 / 5 < (L * u₀) ^ 2 + c ^ 2
        have : (L * u₀) ^ 2 = L ^ 2 * u₀ ^ 2 := by ring
        rw [this, hu₀, mul_one, hL_sq]; norm_num
      have hev : Fu =ᶠ[nhds u₀] (0 : ℝ → ℂ) :=
        Filter.eventually_of_mem (hopen.mem_nhds hmem) fun u hu => hF_supp (L * u) hu
      rw [hev.iteratedDeriv_eq k, iteratedDeriv_const_zero]
    exact ⟨hvan_at (-1) (by norm_num), hvan_at 1 (by norm_num)⟩
  have hFu_bd : ∀ k ≤ 6, ∀ u ∈ Set.Icc (-1 : ℝ) 1, ‖iteratedDeriv k Fu u‖ ≤ (3 ^ 6 : ℝ) * M_A := by
    intro k hk u hu
    rw [hiter_scale_C k u, norm_mul, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg hL_pos.le k)]
    have hLk : L ^ k ≤ (3 ^ 6 : ℝ) := by
      calc L ^ k ≤ 3 ^ k := pow_le_pow_left₀ hL_pos.le hL_le k
        _ ≤ 3 ^ 6 := pow_le_pow_right₀ (by norm_num) hk
    exact mul_le_mul hLk (hF_bd k hk (L * u) (by linarith [hLu_in u hu])) (norm_nonneg _) (by positivity)
  have hΨu_lo : ∀ u ∈ Set.Icc (-1 : ℝ) 1, (r_in / 80) * R ≤ |deriv Ψu u| := by
    intro u hu
    rw [← iteratedDeriv_one, hiter_scale_R 1 u, pow_one, iteratedDeriv_one, abs_mul, abs_of_pos hL_pos]
    have hkap_cd := (hkap_bd7 D c (L * u) hD (by linarith [hLu_in u hu])).1
    have hd_kap : HasDerivAt (fun t => kappaD_p2 D (t, c)) (deriv (fun t => kappaD_p2 D (t, c)) (L * u)) (L * u) :=
      (hkap_cd.differentiableAt (by simp)).hasDerivAt
    have hd_Ψ₀ : HasDerivAt Ψ₀ (ρ * (z - a' * deriv (fun t => kappaD_p2 D (t, c)) (L * u))) (L * u) := by
      have h1 : HasDerivAt (fun t : ℝ => b₀ + z * t) z (L * u) := by
        simpa using (hasDerivAt_const (L * u) b₀).fun_add ((hasDerivAt_id (L * u)).const_mul z)
      have h2 := h1.fun_sub (hd_kap.const_mul a')
      exact h2.const_mul ρ
    rw [hd_Ψ₀.deriv, abs_mul]
    have hkd : |deriv (fun t => kappaD_p2 D (t, c)) (L * u)| ≤ 4 :=
      hkap_deriv hD (by linarith [hLu_in u hu])
    have ha_kd : |a' * deriv (fun t => kappaD_p2 D (t, c)) (L * u)| ≤ 8 := by
      rw [abs_mul]; nlinarith [abs_nonneg a', abs_nonneg (deriv (fun t => kappaD_p2 D (t, c)) (L * u))]
    have hR200 : 200 ≤ R := le_trans (le_max_left _ _) hR
    have hdiff : R / 20 ≤ |z - a' * deriv (fun t => kappaD_p2 D (t, c)) (L * u)| := by
      have htri := abs_sub_abs_le_abs_sub z (a' * deriv (fun t => kappaD_p2 D (t, c)) (L * u))
      linarith
    have hprod1 : (r_in / 2) * (R / 20) ≤ |ρ| * |z - a' * deriv (fun t => kappaD_p2 D (t, c)) (L * u)| :=
      mul_le_mul hρ_lo hdiff (by positivity) (abs_nonneg _)
    calc (r_in / 80) * R = (1 / 2) * ((r_in / 2) * (R / 20)) := by ring
      _ ≤ L * (|ρ| * |z - a' * deriv (fun t => kappaD_p2 D (t, c)) (L * u)|) :=
          mul_le_mul hL_ge hprod1 (by positivity) hL_pos.le
  have hΨu_hi : ∀ k, 1 ≤ k → k ≤ 6 → ∀ u ∈ Set.Icc (-1 : ℝ) 1, ‖iteratedDeriv (k + 1) Ψu u‖ ≤ M_phase := by
    intro k hk1 hk6 u hu
    rw [hiter_scale_R (k + 1) u, norm_mul, Real.norm_of_nonneg (pow_nonneg hL_pos.le _)]
    -- `iteratedDeriv (k + 1) Ψ₀ s = -ρ * a' * iteratedDeriv (k + 1) (kappaD D (·, c)) s` since `k + 1 ≥ 2`!
    have hΨ₀_k1 : iteratedDeriv (k + 1) Ψ₀ (L * u) =
        -(ρ * a') * iteratedDeriv (k + 1) (fun t => kappaD_p2 D (t, c)) (L * u) := by
      have hlin_eq : Ψ₀ = fun t => (ρ * b₀ + (ρ * z) * t) + (-(ρ * a')) * kappaD_p2 D (t, c) := by
        funext t; dsimp only [Ψ₀]; ring
      rw [hlin_eq]
      have hcd1 : ContDiffAt ℝ ((k + 1 : ℕ) : WithTop ℕ∞) (fun t : ℝ => ρ * b₀ + (ρ * z) * t) (L * u) :=
        ((contDiff_const.add (contDiff_const.mul contDiff_id)).contDiffAt).of_le le_top
      have hcd2 : ContDiffAt ℝ ((k + 1 : ℕ) : WithTop ℕ∞) (fun t : ℝ => (-(ρ * a')) * kappaD_p2 D (t, c)) (L * u) :=
        (contDiffAt_const.mul (hkap_bd7 D c (L * u) hD (by linarith [hLu_in u hu])).1).of_le (by simp)
      change iteratedDeriv (k + 1) ((fun t : ℝ => ρ * b₀ + (ρ * z) * t) +
        fun t : ℝ => (-(ρ * a')) * kappaD_p2 D (t, c)) (L * u) = _
      rw [iteratedDeriv_add hcd1 hcd2]
      have hlin0 : iteratedDeriv (k + 1) (fun t : ℝ => ρ * b₀ + (ρ * z) * t) (L * u) = 0 := by
        have hk2 : ∃ j, k + 1 = j + 2 := ⟨k - 1, by omega⟩
        rcases hk2 with ⟨j, hj⟩; rw [hj]
        have hd1 : deriv (fun t : ℝ => ρ * b₀ + (ρ * z) * t) = fun _ => ρ * z := by
          funext t; simpa using ((hasDerivAt_const t (ρ * b₀)).fun_add ((hasDerivAt_id t).const_mul (ρ * z))).deriv
        have hd2 : deriv (fun _ : ℝ => ρ * z) = (0 : ℝ → ℝ) := funext fun _ => deriv_const _ _
        rw [iteratedDeriv_succ', hd1, iteratedDeriv_succ', hd2, iteratedDeriv_const_zero]
      rw [hlin0, zero_add, iteratedDeriv_const_mul_field]
    rw [hΨ₀_k1, norm_mul, norm_neg, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    have hLk1 : L ^ (k + 1) ≤ (3 ^ 7 : ℝ) := by
      calc L ^ (k + 1) ≤ 3 ^ (k + 1) := pow_le_pow_left₀ hL_pos.le hL_le _
        _ ≤ 3 ^ 7 := pow_le_pow_right₀ (by norm_num) (by omega)
    have hkd := (hkap_bd7 D c (L * u) hD (by linarith [hLu_in u hu])).2 (k + 1) (by omega)
    have h1 : |ρ| * |a'| ≤ 2 * (R_out + 1) := by
      have : |ρ| * |a'| ≤ (R_out + 1) * 2 := mul_le_mul hρ_hi ha' (abs_nonneg _) (by linarith)
      linarith
    have h2 : L ^ (k + 1) * (|ρ| * |a'| * ‖iteratedDeriv (k + 1) (fun t => kappaD_p2 D (t, c)) (L * u)‖) ≤
        2 * (R_out + 1) * (3 ^ 7 : ℝ) * C_kap7 := by
      have hprod : |ρ| * |a'| * ‖iteratedDeriv (k + 1) (fun t => kappaD_p2 D (t, c)) (L * u)‖ ≤
          2 * (R_out + 1) * C_kap7 :=
        mul_le_mul h1 hkd (norm_nonneg _) (by linarith [hr_in, hR_out])
      have hC_kap_nn : 0 ≤ C_kap7 := by linarith [hC_kap7]
      calc L ^ (k + 1) * (|ρ| * |a'| * ‖iteratedDeriv (k + 1) (fun t => kappaD_p2 D (t, c)) (L * u)‖) ≤
            (3 ^ 7 : ℝ) * (2 * (R_out + 1) * C_kap7) :=
          mul_le_mul hLk1 hprod (mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (norm_nonneg _)) (by norm_num)
        _ = 2 * (R_out + 1) * (3 ^ 7 : ℝ) * C_kap7 := by ring
    exact h2.trans (le_max_right _ _)
  have hΛ_ge1 : (1 : ℝ) ≤ (r_in / 80) * R := by
    have h80 : 80 / r_in ≤ R := le_trans (le_max_right _ _) hR
    have h1 : r_in * (80 / r_in) ≤ r_in * R := mul_le_mul_of_nonneg_left h80 hr_in.le
    have h2 : r_in * (80 / r_in) = 80 := mul_div_cancel₀ 80 hr_in.ne'
    linarith
  have hC_ibp_nn' : 0 ≤ C_ibp M_phase := hC_ibp_nn M_phase hM_phase
  have hR_pos : 0 < R := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 200) (le_trans (le_max_left _ _) hR)
  have hAF_nn : 0 ≤ (3 ^ 6 : ℝ) * M_A := mul_nonneg (by norm_num) hMA
  have hres := hibp_unit (F := Fu) (Ψ := Ψu) (A_F := (3 ^ 6 : ℝ) * M_A) (Λ := (r_in / 80) * R)
    (M := M_phase) hAF_nn hΛ_ge1 hM_phase hFu_cd hΨu_cd hFu_van hFu_bd hΨu_lo hΨu_hi
  have hsub1 : (1 : ℝ) - (-1 : ℝ) = 2 := by norm_num
  rw [hsub1] at hres
  calc L * ‖∫ u in (-1 : ℝ)..1, Fu u * ePhase (Ψu u)‖ ≤
        3 * (2 * C_ibp M_phase * ((3 ^ 6 : ℝ) * M_A) / ((r_in / 80) * R) ^ 6) :=
      mul_le_mul hL_le hres (norm_nonneg _) (by norm_num)
    _ = (6 * C_ibp M_phase * (3 ^ 6 : ℝ) / (r_in / 80) ^ 6) * M_A / R ^ 6 := by
      rw [mul_pow]; ring
    _ ≤ C_sl * M_A / R ^ 6 := by
      refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hMA) (pow_nonneg hR_pos.le 6)


end S3Osc3D2

namespace S3Osc3D3

private def fourier1_p3 (f : ℝ → ℂ) (ρ : ℝ) : ℂ :=
  ∫ t : ℝ, f t * ePhase (-(t * ρ))

private def kappaD_p3 (D : ℝ) (v : ℝ × ℝ) : ℝ :=
  (v.1 ^ 2 + v.2 ^ 2) / (1 + Real.sqrt (1 - (v.1 ^ 2 + v.2 ^ 2) / D ^ 2))

private lemma ePhase_add_p3 (a b : ℝ) : ePhase (a + b) = ePhase a * ePhase b := by
  unfold ePhase; push_cast; rw [← Complex.exp_add]; congr 1; ring

private lemma norm_ePhase_p3 (a : ℝ) : ‖ePhase a‖ = 1 := by
  unfold ePhase
  have harg : 2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) = ((2 * Real.pi * a : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]

private lemma continuous_ePhase_p3 : Continuous ePhase := by
  unfold ePhase
  exact Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)

/-- 1D oscillatory bound in `ρ` with linear phase `ρ * ω` when `|ω| ≥ R / 5 ≥ 1`,
for smooth `F : ℝ → ℂ` supported in `r_in ≤ |ρ| ≤ R_out` with `‖iteratedDeriv k F ρ‖ ≤ M_A` (`k ≤ 6`). -/
private lemma osc_slice_rho_bound
    (hibp6 : ∀ {a b : ℝ}, a ≤ b →
      ∃ C_ibp : ℝ → ℝ,
        (∀ M, 1 ≤ M → 0 ≤ C_ibp M) ∧
        ∀ {F : ℝ → ℂ} {Ψ : ℝ → ℝ} {A_F Λ M : ℝ},
          0 ≤ A_F → 1 ≤ Λ → 1 ≤ M →
          (∀ s ∈ Set.Icc a b, ContDiffAt ℝ (6 : WithTop ℕ∞) F s) →
          (∀ s ∈ Set.Icc a b, ContDiffAt ℝ (7 : WithTop ℕ∞) Ψ s) →
          (∀ k < 6, iteratedDeriv k F a = 0 ∧ iteratedDeriv k F b = 0) →
          (∀ k ≤ 6, ∀ s ∈ Set.Icc a b, ‖iteratedDeriv k F s‖ ≤ A_F) →
          (∀ s ∈ Set.Icc a b, Λ ≤ |deriv Ψ s|) →
          (∀ k, 1 ≤ k → k ≤ 6 → ∀ s ∈ Set.Icc a b, ‖iteratedDeriv (k + 1) Ψ s‖ ≤ M) →
          ‖∫ s in a..b, F s * ePhase (Ψ s)‖ ≤ (b - a) * C_ibp M * A_F / Λ ^ 6)
    {r_in R_out : ℝ} (hr_in : 0 < r_in) (hR_out : r_in ≤ R_out) :
    ∃ C_rho : ℝ, 0 < C_rho ∧
      ∀ {w0 R M_A : ℝ} {F : ℝ → ℂ},
        200 ≤ R → R / 5 ≤ |w0| → 0 ≤ M_A →
        (∀ ρ : ℝ, F ρ ≠ 0 → r_in ≤ |ρ| ∧ |ρ| ≤ R_out) →
        ContDiff ℝ (6 : WithTop ℕ∞) F →
        (∀ k ≤ 6, ∀ ρ : ℝ, ‖iteratedDeriv k F ρ‖ ≤ M_A) →
        ‖∫ ρ : ℝ, F ρ * ePhase (ρ * w0)‖ ≤ C_rho * M_A / R ^ 6 := by
  obtain ⟨C_pos, hC_pos_nn, hibp_pos⟩ := hibp6 (a := r_in / 2) (b := R_out + 1) (by linarith)
  obtain ⟨C_neg, hC_neg_nn, hibp_neg⟩ := hibp6 (a := -(R_out + 1)) (b := -(r_in / 2)) (by linarith)
  let L : ℝ := R_out + 1 - r_in / 2
  have hL_pos : 0 < L := by dsimp only [L]; linarith
  let C_rho : ℝ := max 1 (L * (C_pos 1 + C_neg 1) * (5 ^ 6 : ℝ))
  refine ⟨C_rho, lt_of_lt_of_le zero_lt_one (le_max_left _ _),
    fun {w0 R M_A F} hR hw0 hMA hF_supp hF_cd hF_bd => ?_⟩
  -- Split `∫ ρ : ℝ` into `∫ ρ in (-(R_out+1))..(-(r_in/2))` + `∫ ρ in (r_in/2)..(R_out+1)`!
  let I_neg := Set.Ioc (-(R_out + 1)) (-(r_in / 2))
  let I_pos := Set.Ioc (r_in / 2) (R_out + 1)
  have hdisj : Disjoint I_neg I_pos := Set.disjoint_left.mpr fun ρ h1 h2 => by
    have : ρ ≤ -(r_in / 2) := h1.2
    have : r_in / 2 < ρ := h2.1
    linarith
  have hcont : Continuous (fun ρ : ℝ => F ρ * ePhase (ρ * w0)) :=
    (hF_cd.continuous).mul (continuous_ePhase_p3.comp (continuous_id.mul continuous_const))
  have hint_neg : IntegrableOn (fun ρ : ℝ => F ρ * ePhase (ρ * w0)) I_neg volume :=
    hcont.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hint_pos : IntegrableOn (fun ρ : ℝ => F ρ * ePhase (ρ * w0)) I_pos volume :=
    hcont.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hsplit : (∫ ρ : ℝ, F ρ * ePhase (ρ * w0)) =
      (∫ ρ in (-(R_out + 1))..(-(r_in / 2)), F ρ * ePhase (ρ * w0)) +
      (∫ ρ in (r_in / 2)..(R_out + 1), F ρ * ePhase (ρ * w0)) := by
    rw [intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_of_le (by linarith),
      ← setIntegral_union hdisj measurableSet_Ioc hint_neg hint_pos,
      ← integral_indicator (measurableSet_Ioc.union measurableSet_Ioc)]
    refine integral_congr_ae (Eventually.of_forall fun ρ => ?_)
    rw [Set.indicator_apply]
    split_ifs with hmem
    · rfl
    · by_cases h0 : F ρ = 0
      · simp [h0]
      · exfalso
        obtain ⟨hlo, hhi⟩ := hF_supp ρ h0
        apply hmem
        rcases le_or_gt 0 ρ with hnn | hlt
        · right; rw [abs_of_nonneg hnn] at hlo hhi; exact ⟨by linarith, by linarith⟩
        · left; rw [abs_of_neg hlt] at hlo hhi; exact ⟨by linarith, by linarith⟩
  rw [hsplit]
  -- Shared properties of linear phase `Ψ(ρ) = ρ * w0`
  let Ψ : ℝ → ℝ := fun ρ => ρ * w0
  have hΨ_cd : ∀ ρ : ℝ, ContDiffAt ℝ (7 : WithTop ℕ∞) Ψ ρ := fun ρ =>
    (contDiff_id.mul contDiff_const).contDiffAt
  have hΨ_d1 : ∀ ρ : ℝ, deriv Ψ ρ = w0 := fun ρ => by
    simpa [Ψ] using ((hasDerivAt_id ρ).mul_const w0).deriv
  have hΨ_hi : ∀ k, 1 ≤ k → k ≤ 6 → ∀ ρ : ℝ, ‖iteratedDeriv (k + 1) Ψ ρ‖ ≤ 1 := by
    intro k hk1 _ ρ
    have hk2 : ∃ j, k + 1 = j + 2 := ⟨k - 1, by omega⟩
    rcases hk2 with ⟨j, hj⟩; rw [hj]
    have hd1 : deriv Ψ = fun _ => w0 := funext hΨ_d1
    have hd2 : deriv (fun _ : ℝ => w0) = (0 : ℝ → ℝ) := funext fun _ => deriv_const _ _
    rw [iteratedDeriv_succ', hd1, iteratedDeriv_succ', hd2, iteratedDeriv_const_zero, norm_zero]
    exact zero_le_one
  have hvan_out : ∀ ρ₀ : ℝ, |ρ₀| < r_in ∨ R_out < |ρ₀| → ∀ k < 6, iteratedDeriv k F ρ₀ = 0 := by
    intro ρ₀ hρ₀ k _
    have hopen : IsOpen {ρ : ℝ | |ρ| < r_in ∨ R_out < |ρ|} :=
      (isOpen_lt continuous_abs continuous_const).union (isOpen_lt continuous_const continuous_abs)
    have hev : F =ᶠ[nhds ρ₀] (0 : ℝ → ℂ) :=
      Filter.eventually_of_mem (hopen.mem_nhds hρ₀) fun ρ hρ => by
        by_contra hne
        obtain ⟨hlo, hhi⟩ := hF_supp ρ hne
        rcases hρ with h1 | h2 <;> linarith
    rw [hev.iteratedDeriv_eq k, iteratedDeriv_const_zero]
  have hΛ1 : (1 : ℝ) ≤ R / 5 := by linarith
  have hbd_pos := hibp_pos (F := F) (Ψ := Ψ) (A_F := M_A) (Λ := R / 5) (M := 1)
    hMA hΛ1 le_rfl (fun s _ => hF_cd.contDiffAt) (fun s _ => hΨ_cd s)
    (fun k hk => ⟨hvan_out (r_in / 2) (Or.inl (by rw [abs_of_pos (by linarith)]; linarith)) k hk,
      hvan_out (R_out + 1) (Or.inr (by rw [abs_of_pos (by linarith)]; linarith)) k hk⟩)
    (fun k hk s _ => hF_bd k hk s)
    (fun s _ => by rw [hΨ_d1 s]; exact hw0)
    (fun k hk1 hk6 s _ => hΨ_hi k hk1 hk6 s)
  have hbd_neg := hibp_neg (F := F) (Ψ := Ψ) (A_F := M_A) (Λ := R / 5) (M := 1)
    hMA hΛ1 le_rfl (fun s _ => hF_cd.contDiffAt) (fun s _ => hΨ_cd s)
    (fun k hk => ⟨hvan_out (-(R_out + 1)) (Or.inr (by rw [abs_neg, abs_of_pos (by linarith)]; linarith)) k hk,
      hvan_out (-(r_in / 2)) (Or.inl (by rw [abs_neg, abs_of_pos (by linarith)]; linarith)) k hk⟩)
    (fun k hk s _ => hF_bd k hk s)
    (fun s _ => by rw [hΨ_d1 s]; exact hw0)
    (fun k hk1 hk6 s _ => hΨ_hi k hk1 hk6 s)
  have hL_neg : -(r_in / 2) - -(R_out + 1) = L := by dsimp only [L]; ring
  rw [hL_neg] at hbd_neg
  refine (norm_add_le _ _).trans ?_
  calc ‖∫ ρ in (-(R_out + 1))..(-(r_in / 2)), F ρ * ePhase (ρ * w0)‖ +
        ‖∫ ρ in (r_in / 2)..(R_out + 1), F ρ * ePhase (ρ * w0)‖ ≤
      L * C_neg 1 * M_A / (R / 5) ^ 6 + L * C_pos 1 * M_A / (R / 5) ^ 6 := add_le_add hbd_neg hbd_pos
    _ = (L * (C_pos 1 + C_neg 1) * (5 ^ 6 : ℝ)) * M_A / R ^ 6 := by rw [div_pow]; ring
    _ ≤ C_rho * M_A / R ^ 6 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hMA) (by positivity)

/-- Gram-matrix `L^2` bound on `ℝ² × ℝ`: if `‖⟨U i, U j⟩‖ ≤ C_gram * α i * α j / (1 + ‖W i - W j‖)^6`
and every `H_0`-cube has total `α`-weight `≤ M_cube`, then
`∫ v, ∫ t, ‖∑ i ∈ Iset, U i (v, t)‖^2 ≤ 2000 * C_gram * M_cube * ∑ i ∈ Iset, α i`. -/
private lemma gram_l2_bound_of_decay6
    {ι : Type*} [DecidableEq ι] (Iset : Finset ι)
    (U : ι → (ℝ × ℝ) → ℝ → ℂ) (W : ι → Param 3) (α : ι → ℝ)
    (hα : ∀ i ∈ Iset, 0 ≤ α i)
    {C_gram H₀ M_cube : ℝ} (hC : 0 ≤ C_gram) (hH₀ : 1 ≤ H₀) (hM_cube : 0 ≤ M_cube)
    (hU_prod_int : ∀ i ∈ Iset, ∀ j ∈ Iset,
      Integrable (fun p : (ℝ × ℝ) × ℝ => U i p.1 p.2 * star (U j p.1 p.2)) volume)
    (hU_inner_bd : ∀ i ∈ Iset, ∀ j ∈ Iset,
      ‖∫ p : (ℝ × ℝ) × ℝ, U i p.1 p.2 * star (U j p.1 p.2)‖ ≤
        C_gram * α i * α j / (1 + ‖W i - W j‖) ^ 6)
    (hsum_nh : ∀ W₀ : Param 3, ∑ j ∈ Iset, α j / (1 + ‖W₀ - W j‖) ^ 6 ≤ 2000 * M_cube) :
    ∫ p : (ℝ × ℝ) × ℝ, ‖∑ i ∈ Iset, U i p.1 p.2‖ ^ 2 ≤
      (2000 * C_gram * M_cube) * ∑ i ∈ Iset, α i := by
  have hnorm_sq_eq : ∀ p : (ℝ × ℝ) × ℝ,
      ‖∑ i ∈ Iset, U i p.1 p.2‖ ^ 2 =
        ∑ i ∈ Iset, ∑ j ∈ Iset, (U i p.1 p.2 * star (U j p.1 p.2)).re := by
    intro p
    have h1 : ∀ z : ℂ, ‖z‖ ^ 2 = (z * star z).re := fun z => by
      rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    rw [h1, star_sum, Finset.sum_mul]
    simp_rw [Finset.mul_sum, Complex.re_sum]
  simp_rw [hnorm_sq_eq]
  have hint_re : ∀ i ∈ Iset, ∀ j ∈ Iset,
      Integrable (fun p : (ℝ × ℝ) × ℝ => (U i p.1 p.2 * star (U j p.1 p.2)).re) volume :=
    fun i hi j hj => Complex.reCLM.integrable_comp (hU_prod_int i hi j hj)
  have hint_sum : ∀ (s : Finset ι) (F : ι → (ℝ × ℝ) × ℝ → ℝ),
      (∀ a ∈ s, Integrable (F a) volume) →
      Integrable (fun p : (ℝ × ℝ) × ℝ => ∑ a ∈ s, F a p) volume ∧
      (∫ p : (ℝ × ℝ) × ℝ, ∑ a ∈ s, F a p) = ∑ a ∈ s, ∫ p : (ℝ × ℝ) × ℝ, F a p := by
    intro s F hF
    induction s using Finset.induction_on with
    | empty => simp [integrable_zero]
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      obtain ⟨hs_int, hs_eq⟩ := ih fun b hb => hF b (Finset.mem_insert_of_mem hb)
      have ha_int := hF a (Finset.mem_insert_self a s)
      exact ⟨ha_int.add hs_int, by rw [integral_add ha_int hs_int, hs_eq]⟩
  rw [(hint_sum Iset (fun i p => ∑ j ∈ Iset, (U i p.1 p.2 * star (U j p.1 p.2)).re)
    (fun i hi => (hint_sum Iset (fun j p => (U i p.1 p.2 * star (U j p.1 p.2)).re)
      (fun j hj => hint_re i hi j hj)).1)).2]
  have hswap : ∀ i ∈ Iset,
      (∫ p : (ℝ × ℝ) × ℝ, ∑ j ∈ Iset, (U i p.1 p.2 * star (U j p.1 p.2)).re) =
        ∑ j ∈ Iset, (∫ p : (ℝ × ℝ) × ℝ, U i p.1 p.2 * star (U j p.1 p.2)).re := by
    intro i hi
    rw [(hint_sum Iset (fun j p => (U i p.1 p.2 * star (U j p.1 p.2)).re) (fun j hj => hint_re i hi j hj)).2]
    refine Finset.sum_congr rfl fun j hj => ?_
    exact Complex.reCLM.integral_comp_comm (hU_prod_int i hi j hj)
  rw [Finset.sum_congr rfl hswap]
  calc ∑ i ∈ Iset, ∑ j ∈ Iset, (∫ p : (ℝ × ℝ) × ℝ, U i p.1 p.2 * star (U j p.1 p.2)).re ≤
        ∑ i ∈ Iset, ∑ j ∈ Iset, ‖∫ p : (ℝ × ℝ) × ℝ, U i p.1 p.2 * star (U j p.1 p.2)‖ :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => Complex.re_le_norm _
    _ ≤ ∑ i ∈ Iset, ∑ j ∈ Iset, (C_gram * α i * α j / (1 + ‖W i - W j‖) ^ 6) :=
      Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => hU_inner_bd i hi j hj
    _ = C_gram * ∑ i ∈ Iset, α i * ∑ j ∈ Iset, α j / (1 + ‖W i - W j‖) ^ 6 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    _ ≤ C_gram * ∑ i ∈ Iset, α i * (2000 * M_cube) := by
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi => ?_) hC
      exact mul_le_mul_of_nonneg_left (hsum_nh (W i)) (hα i hi)
    _ = (2000 * C_gram * M_cube) * ∑ i ∈ Iset, α i := by
      rw [← Finset.sum_mul]; ring


end S3Osc3D3

namespace S3Footprint

private abbrev CubeIdx := (Fin 3 → ℤ) × ℤ

private def chartL_f (D : ℝ) (θ : Space 3) (P : Param 3) : Param 3 :=
  ((1 / D) • orthProj θ P.1 + ((1 / D ^ 2) * inner ℝ P.1 θ) • θ, piProj θ P)

private def chartLInv_f (D : ℝ) (θ : Space 3) (Q : Param 3) : Param 3 :=
  (D • orthProj θ Q.1 + (D ^ (2 : ℕ) * inner ℝ Q.1 θ) • θ,
   Q.2 - D ^ (2 : ℕ) * inner ℝ Q.1 θ)

private def cubeCenter_f (H₀ : ℝ) (c : CubeIdx) : Param 3 :=
  (WithLp.toLp 2 (fun j : Fin 3 => ((c.1 j : ℝ) + 1 / 2) * H₀), ((c.2 : ℝ) + 1 / 2) * H₀)

private def dilatedCube_f (r H₀ : ℝ) (c : CubeIdx) : Set (Param 3) :=
  {W : Param 3 |
    (∀ j : Fin 3, |W.1 j - (cubeCenter_f H₀ c).1 j| ≤ (r / 2) * H₀) ∧
    |W.2 - (cubeCenter_f H₀ c).2| ≤ (r / 2) * H₀}

private def paramCube_f (L : ℝ) (v : Param 3) (idx : CubeIdx) : Set (Param 3) :=
  {P : Param 3 |
    (∀ i : Fin 3, v.1 i + (idx.1 i : ℝ) * L ≤ P.1 i ∧ P.1 i < v.1 i + ((idx.1 i : ℝ) + 1) * L) ∧
    (v.2 + (idx.2 : ℝ) * L ≤ P.2 ∧ P.2 < v.2 + ((idx.2 : ℝ) + 1) * L)}

private lemma chartL_f_chartLInv_f {D : ℝ} (hD : D ≠ 0) {θ : Space 3} (hθ : ‖θ‖ = 1) (W : Param 3) :
    chartL_f D θ (chartLInv_f D θ W) = W := by
  have hθ_sq : inner ℝ θ θ = 1 := by rw [real_inner_self_eq_norm_sq, hθ, one_pow]
  have horth : inner ℝ (orthProj θ W.1) θ = 0 := by
    rw [orthProj, inner_sub_left, inner_smul_left, RCLike.conj_to_real, hθ_sq, mul_one, sub_self]
  have hinner : inner ℝ (D • orthProj θ W.1 + (D ^ 2 * inner ℝ W.1 θ) • θ) θ = D ^ 2 * inner ℝ W.1 θ := by
    rw [inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real, RCLike.conj_to_real, horth, hθ_sq]; ring
  apply Prod.ext
  · change (1 / D) • orthProj θ (D • orthProj θ W.1 + (D ^ 2 * inner ℝ W.1 θ) • θ) +
        ((1 / D ^ 2) * inner ℝ (D • orthProj θ W.1 + (D ^ 2 * inner ℝ W.1 θ) • θ) θ) • θ = W.1
    rw [orthProj, hinner, add_sub_cancel_right, smul_smul]
    have h1 : (1 / D) * D = 1 := by field_simp [hD]
    have h2 : (1 / D ^ 2) * (D ^ 2 * inner ℝ W.1 θ) = inner ℝ W.1 θ := by field_simp [hD]
    rw [h1, one_smul, h2, orthProj, sub_add_cancel]
  · change (W.2 - D ^ 2 * inner ℝ W.1 θ) + inner ℝ (D • orthProj θ W.1 + (D ^ 2 * inner ℝ W.1 θ) • θ) θ = W.2
    rw [hinner]; ring

private lemma chartLInv_f_chartL_f {D : ℝ} (hD : D ≠ 0) {θ : Space 3} (hθ : ‖θ‖ = 1) (P : Param 3) :
    chartLInv_f D θ (chartL_f D θ P) = P := by
  have hθ_sq : inner ℝ θ θ = 1 := by rw [real_inner_self_eq_norm_sq, hθ, one_pow]
  have horth : inner ℝ (orthProj θ P.1) θ = 0 := by
    rw [orthProj, inner_sub_left, inner_smul_left, RCLike.conj_to_real, hθ_sq, mul_one, sub_self]
  have hinner : inner ℝ ((1 / D) • orthProj θ P.1 + ((1 / D ^ 2) * inner ℝ P.1 θ) • θ) θ =
      (1 / D ^ 2) * inner ℝ P.1 θ := by
    rw [inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real, RCLike.conj_to_real, horth, hθ_sq]; ring
  apply Prod.ext
  · change D • orthProj θ ((1 / D) • orthProj θ P.1 + ((1 / D ^ 2) * inner ℝ P.1 θ) • θ) +
        (D ^ 2 * inner ℝ ((1 / D) • orthProj θ P.1 + ((1 / D ^ 2) * inner ℝ P.1 θ) • θ) θ) • θ = P.1
    rw [orthProj, hinner, add_sub_cancel_right, smul_smul]
    have h1 : D * (1 / D) = 1 := by field_simp [hD]
    have h2 : D ^ 2 * ((1 / D ^ 2) * inner ℝ P.1 θ) = inner ℝ P.1 θ := by field_simp [hD]
    rw [h1, one_smul, h2, orthProj, sub_add_cancel]
  · change (P.2 + inner ℝ P.1 θ) - D ^ 2 * inner ℝ ((1 / D) • orthProj θ P.1 + ((1 / D ^ 2) * inner ℝ P.1 θ) • θ) θ = P.2
    rw [hinner]
    have h2 : D ^ 2 * ((1 / D ^ 2) * inner ℝ P.1 θ) = inner ℝ P.1 θ := by field_simp [hD]
    rw [h2]; ring

private lemma chartL_f_sub (D : ℝ) (θ : Space 3) (P Q : Param 3) :
    chartL_f D θ (P - Q) = chartL_f D θ P - chartL_f D θ Q := by
  apply Prod.ext
  · change (1 / D) • orthProj θ (P.1 - Q.1) + ((1 / D ^ 2) * inner ℝ (P.1 - Q.1) θ) • θ =
      ((1 / D) • orthProj θ P.1 + ((1 / D ^ 2) * inner ℝ P.1 θ) • θ) -
      ((1 / D) • orthProj θ Q.1 + ((1 / D ^ 2) * inner ℝ Q.1 θ) • θ)
    simp only [orthProj, inner_sub_left, smul_sub, sub_smul, mul_sub]; abel
  · change (P.2 - Q.2) + inner ℝ (P.1 - Q.1) θ = (P.2 + inner ℝ P.1 θ) - (Q.2 + inner ℝ Q.1 θ)
    rw [inner_sub_left]; ring

private lemma dilatedCube_f_measurable (r H₀ : ℝ) (c : CubeIdx) :
    MeasurableSet (dilatedCube_f r H₀ c) := by
  have h1 : ∀ j : Fin 3, MeasurableSet {W : Param 3 | |W.1 j - (cubeCenter_f H₀ c).1 j| ≤ (r / 2) * H₀} := fun j =>
    isClosed_le ((((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp continuous_fst).sub continuous_const).abs) continuous_const
      |>.measurableSet
  have h2 : MeasurableSet {W : Param 3 | |W.2 - (cubeCenter_f H₀ c).2| ≤ (r / 2) * H₀} :=
    isClosed_le ((continuous_snd.sub continuous_const).abs) continuous_const |>.measurableSet
  have heq : dilatedCube_f r H₀ c =
      (⋂ j : Fin 3, {W : Param 3 | |W.1 j - (cubeCenter_f H₀ c).1 j| ≤ (r / 2) * H₀}) ∩
      {W : Param 3 | |W.2 - (cubeCenter_f H₀ c).2| ≤ (r / 2) * H₀} := by
    ext W; simp [dilatedCube_f]
  rw [heq]
  exact (MeasurableSet.iInter h1).inter h2

private lemma dilatedCube_f_isBounded (r H₀ : ℝ) (hr : 0 ≤ r) (hH₀ : 0 ≤ H₀) (c : CubeIdx) :
    Bornology.IsBounded (dilatedCube_f r H₀ c) := by
  refine (Metric.isBounded_closedBall (x := cubeCenter_f H₀ c) (r := 2 * r * H₀ + 1)).subset ?_
  intro W hW
  rw [Metric.mem_closedBall, dist_eq_norm]
  have h1 : ‖W.1 - (cubeCenter_f H₀ c).1‖ ^ 2 ≤ 3 * ((r / 2) * H₀) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_three]
    simp only [RCLike.inner_apply, conj_trivial]
    have hc : ∀ j : Fin 3, ((W.1 - (cubeCenter_f H₀ c).1) j) * ((W.1 - (cubeCenter_f H₀ c).1) j) ≤ ((r / 2) * H₀) ^ 2 := fun j => by
      have hsub : (W.1 - (cubeCenter_f H₀ c).1) j = W.1 j - (cubeCenter_f H₀ c).1 j := by simp
      rw [hsub, ← sq, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hW.1 j) 2
    linarith [hc 0, hc 1, hc 2]
  have h1' : ‖W.1 - (cubeCenter_f H₀ c).1‖ ≤ 2 * r * H₀ + 1 := by
    have hsq : ‖W.1 - (cubeCenter_f H₀ c).1‖ ^ 2 ≤ (2 * r * H₀ + 1) ^ 2 := by
      have hnn : 0 ≤ r * H₀ := mul_nonneg hr hH₀
      nlinarith
    nlinarith [norm_nonneg (W.1 - (cubeCenter_f H₀ c).1), mul_nonneg hr hH₀]
  have h2' : ‖W.2 - (cubeCenter_f H₀ c).2‖ ≤ 2 * r * H₀ + 1 := by
    rw [Real.norm_eq_abs]; linarith [hW.2, mul_nonneg hr hH₀]
  exact max_le h1' h2'

private lemma disjoint_ball_dilatedCube5_of_not_mem7 {H₀ : ℝ} (hH₀ : 0 < H₀) (c : CubeIdx)
    {W : Param 3} (hW : W ∉ dilatedCube_f 7 H₀ c) :
    Disjoint (Metric.ball W H₀) (dilatedCube_f 5 H₀ c) := by
  rw [Set.disjoint_left]
  intro U hU_ball hU_5
  rw [Metric.mem_ball, dist_eq_norm] at hU_ball
  apply hW
  refine ⟨fun j => ?_, ?_⟩
  · have hcoord : |U.1 j - W.1 j| < H₀ := by
      have h1 : |U.1 j - W.1 j| = ‖(U - W).1 j‖ := by rw [Real.norm_eq_abs]; simp
      rw [h1]
      exact ((PiLp.norm_apply_le (U - W).1 j).trans (norm_fst_le (U - W))).trans_lt hU_ball
    have htri : |W.1 j - (cubeCenter_f H₀ c).1 j| ≤ |U.1 j - W.1 j| + |U.1 j - (cubeCenter_f H₀ c).1 j| := by
      have : W.1 j - (cubeCenter_f H₀ c).1 j = -(U.1 j - W.1 j) + (U.1 j - (cubeCenter_f H₀ c).1 j) := by ring
      rw [this]; exact (abs_add_le _ _).trans (by rw [abs_neg])
    linarith [hU_5.1 j]
  · have hcoord : |U.2 - W.2| < H₀ :=
      ((Real.norm_eq_abs _ ▸ norm_snd_le (U - W)) : |U.2 - W.2| ≤ ‖U - W‖).trans_lt hU_ball
    have htri : |W.2 - (cubeCenter_f H₀ c).2| ≤ |U.2 - W.2| + |U.2 - (cubeCenter_f H₀ c).2| := by
      have : W.2 - (cubeCenter_f H₀ c).2 = -(U.2 - W.2) + (U.2 - (cubeCenter_f H₀ c).2) := by ring
      rw [this]; exact (abs_add_le _ _).trans (by rw [abs_neg])
    linarith [hU_5.2]

private lemma ball_subset_dilatedCube5_of_mem3 {H₀ : ℝ} (hH₀ : 0 < H₀) (c : CubeIdx)
    {W : Param 3} (hW : W ∈ dilatedCube_f 3 H₀ c) :
    Metric.ball W H₀ ⊆ dilatedCube_f 5 H₀ c := by
  intro U hU_ball
  rw [Metric.mem_ball, dist_eq_norm] at hU_ball
  refine ⟨fun j => ?_, ?_⟩
  · have hcoord : |U.1 j - W.1 j| < H₀ := by
      have h1 : |U.1 j - W.1 j| = ‖(U - W).1 j‖ := by rw [Real.norm_eq_abs]; simp
      rw [h1]
      exact ((PiLp.norm_apply_le (U - W).1 j).trans (norm_fst_le (U - W))).trans_lt hU_ball
    have htri : |U.1 j - (cubeCenter_f H₀ c).1 j| ≤ |U.1 j - W.1 j| + |W.1 j - (cubeCenter_f H₀ c).1 j| := by
      have : U.1 j - (cubeCenter_f H₀ c).1 j = (U.1 j - W.1 j) + (W.1 j - (cubeCenter_f H₀ c).1 j) := by ring
      rw [this]; exact abs_add_le _ _
    linarith [hW.1 j]
  · have hcoord : |U.2 - W.2| < H₀ :=
      ((Real.norm_eq_abs _ ▸ norm_snd_le (U - W)) : |U.2 - W.2| ≤ ‖U - W‖).trans_lt hU_ball
    have htri : |U.2 - (cubeCenter_f H₀ c).2| ≤ |U.2 - W.2| + |W.2 - (cubeCenter_f H₀ c).2| := by
      have : U.2 - (cubeCenter_f H₀ c).2 = (U.2 - W.2) + (W.2 - (cubeCenter_f H₀ c).2) := by ring
      rw [this]; exact abs_add_le _ _
    linarith [hW.2]

private lemma orthProj_norm_le_f {θ : Space 3} (hθ : ‖θ‖ = 1) (x : Space 3) :
    ‖orthProj θ x‖ ≤ ‖x‖ := by
  have hθ_sq : inner ℝ θ θ = 1 := by rw [real_inner_self_eq_norm_sq, hθ, one_pow]
  have hsq : ‖orthProj θ x‖ ^ 2 + (inner ℝ x θ) ^ 2 = ‖x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, orthProj]
    simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, hθ_sq]
    rw [real_inner_comm θ x]
    ring
  nlinarith [norm_nonneg (orthProj θ x), norm_nonneg x, sq_nonneg (inner ℝ x θ)]

private lemma abs_piProj_sub_cubeCenter_le {D H₀ : ℝ} (hD : 1 ≤ D) (hH₀ : 0 ≤ H₀)
    {θ u : Space 3} (hθ : ‖θ‖ = 1) (hu : ‖u‖ = 1) (huθ : ‖u - θ‖ ≤ 2 / D)
    {c : CubeIdx} {P : Param 3} (hP : chartL_f D θ P ∈ dilatedCube_f 7 H₀ c) :
    |piProj u P - piProj u (chartLInv_f D θ (cubeCenter_f H₀ c))| ≤ 100 * H₀ := by
  have hDne : D ≠ 0 := by linarith
  have hθ_sq : inner ℝ θ θ = 1 := by rw [real_inner_self_eq_norm_sq, hθ, one_pow]
  let W_c := cubeCenter_f H₀ c
  let P_c := chartLInv_f D θ W_c
  let Q : Param 3 := P - P_c
  let Δ : Param 3 := chartL_f D θ P - W_c
  have hΔ_eq : chartL_f D θ Q = Δ := by
    dsimp only [Q, Δ, P_c]
    rw [chartL_f_sub, chartL_f_chartLInv_f hDne hθ]
  have hQ_eq : Q = chartLInv_f D θ Δ := by
    rw [← hΔ_eq, chartLInv_f_chartL_f hDne hθ]
  have hΔ1 : ‖Δ.1‖ ≤ 7 * H₀ := by
    have hsq : ‖Δ.1‖ ^ 2 ≤ (7 * H₀) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_three]
      simp only [RCLike.inner_apply, conj_trivial]
      have hc : ∀ j : Fin 3, (Δ.1 j) * (Δ.1 j) ≤ ((7 / 2) * H₀) ^ 2 := fun j => by
        have hsub : Δ.1 j = (chartL_f D θ P).1 j - W_c.1 j := by simp [Δ]
        rw [hsub, ← sq, ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hP.1 j) 2
      nlinarith [hc 0, hc 1, hc 2, sq_nonneg H₀]
    nlinarith [norm_nonneg Δ.1, hH₀]
  have hΔ2 : |Δ.2| ≤ 4 * H₀ := by
    have hsub : Δ.2 = (chartL_f D θ P).2 - W_c.2 := rfl
    rw [hsub]; linarith [hP.2]
  have hpi_diff : piProj u P - piProj u P_c =
      Δ.2 + D * inner ℝ (orthProj θ Δ.1) (u - θ) + D ^ 2 * inner ℝ Δ.1 θ * inner ℝ θ (u - θ) := by
    have h1 : piProj u P - piProj u P_c = piProj u Q := by
      dsimp only [Q, piProj]; simp only [Prod.fst_sub, Prod.snd_sub, inner_sub_left]; ring
    rw [h1, hQ_eq]
    dsimp only [piProj, chartLInv_f]
    have hu_split : u = θ + (u - θ) := by abel
    have horth : inner ℝ (orthProj θ Δ.1) θ = 0 := by
      rw [orthProj, inner_sub_left, inner_smul_left, RCLike.conj_to_real, hθ_sq, mul_one, sub_self]
    have hterm_inner : inner ℝ (D • orthProj θ Δ.1 + (D ^ 2 * inner ℝ Δ.1 θ) • θ) u =
        D * inner ℝ (orthProj θ Δ.1) (u - θ) + D ^ 2 * inner ℝ Δ.1 θ +
          D ^ 2 * inner ℝ Δ.1 θ * inner ℝ θ (u - θ) := by
      conv_lhs => rw [hu_split]
      simp only [inner_add_left, inner_add_right, inner_smul_left, RCLike.conj_to_real, horth, hθ_sq]
      ring
    rw [hterm_inner]; ring
  have hterm2 : |D * inner ℝ (orthProj θ Δ.1) (u - θ)| ≤ 14 * H₀ := by
    rw [abs_mul, abs_of_pos (by linarith)]
    calc D * |inner ℝ (orthProj θ Δ.1) (u - θ)| ≤ D * (‖orthProj θ Δ.1‖ * ‖u - θ‖) :=
          mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (by linarith)
      _ ≤ D * ((7 * H₀) * (2 / D)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul ((orthProj_norm_le_f hθ Δ.1).trans hΔ1) huθ (norm_nonneg _) (by positivity)) (by linarith)
      _ = 14 * H₀ := by field_simp [hDne]; ring
  have hθ_u_diff : inner ℝ θ (u - θ) = -(‖u - θ‖ ^ 2 / 2) := by
    have hns : ‖u - θ‖ ^ 2 = ‖u‖ ^ 2 - 2 * inner ℝ u θ + ‖θ‖ ^ 2 := norm_sub_sq_real u θ
    rw [hu, hθ] at hns
    rw [inner_sub_right, real_inner_comm u θ, hθ_sq]
    linarith
  have hterm3 : |D ^ 2 * inner ℝ Δ.1 θ * inner ℝ θ (u - θ)| ≤ 14 * H₀ := by
    rw [hθ_u_diff, abs_mul, abs_mul, abs_neg, abs_of_pos (by positivity : 0 < D ^ 2),
      abs_of_nonneg (by positivity : 0 ≤ ‖u - θ‖ ^ 2 / 2)]
    have h1 : |inner ℝ Δ.1 θ| ≤ 7 * H₀ := by
      calc |inner ℝ Δ.1 θ| ≤ ‖Δ.1‖ * ‖θ‖ := abs_real_inner_le_norm _ _
        _ = ‖Δ.1‖ := by rw [hθ, mul_one]
        _ ≤ 7 * H₀ := hΔ1
    have h2 : ‖u - θ‖ ^ 2 / 2 ≤ 2 / D ^ 2 := by
      have hsq : ‖u - θ‖ ^ 2 ≤ (2 / D) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) huθ 2
      have : (2 / D) ^ 2 / 2 = 2 / D ^ 2 := by field_simp [hDne]
      linarith
    calc D ^ 2 * |inner ℝ Δ.1 θ| * (‖u - θ‖ ^ 2 / 2) ≤ D ^ 2 * (7 * H₀) * (2 / D ^ 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity)) h2 (by positivity) (by positivity)
      _ = 14 * H₀ := by field_simp [hDne]; ring
  rw [hpi_diff]
  calc |Δ.2 + D * inner ℝ (orthProj θ Δ.1) (u - θ) + D ^ 2 * inner ℝ Δ.1 θ * inner ℝ θ (u - θ)| ≤
        |Δ.2 + D * inner ℝ (orthProj θ Δ.1) (u - θ)| + |D ^ 2 * inner ℝ Δ.1 θ * inner ℝ θ (u - θ)| := abs_add_le _ _
    _ ≤ |Δ.2| + |D * inner ℝ (orthProj θ Δ.1) (u - θ)| + |D ^ 2 * inner ℝ Δ.1 θ * inner ℝ θ (u - θ)| :=
        add_le_add (abs_add_le _ _) le_rfl
    _ ≤ 100 * H₀ := by linarith [hΔ2, hterm2, hterm3, hH₀]

private lemma card_cubes_hit_by_dilatedCube7 {D H₀ Z_next : ℝ}
    (hD : 1 ≤ D) (hH₀ : 0 ≤ H₀) (hZ : 0 < Z_next)
    (hDHZ : 14 * D ^ 2 * H₀ ≤ 1400 * Z_next)
    {θ : Space 3} (hθ : ‖θ‖ = 1) (c : CubeIdx) (v : Param 3) (S_cubes : Finset CubeIdx) :
    (S_cubes.filter (fun idx_R => ∃ P ∈ paramCube_f Z_next v idx_R, chartL_f D θ P ∈ dilatedCube_f 7 H₀ c)).card ≤
      2805 ^ 4 := by
  have hDne : D ≠ 0 := by linarith
  let P_c := chartLInv_f D θ (cubeCenter_f H₀ c)
  let m₀ : CubeIdx := (fun j : Fin 3 => ⌊(P_c.1 j - v.1 j) / Z_next⌋, ⌊(P_c.2 - v.2) / Z_next⌋)
  let box : Finset CubeIdx :=
    (Fintype.piFinset (fun j : Fin 3 => Finset.Icc (m₀.1 j - 1402) (m₀.1 j + 1402))) ×ˢ
      Finset.Icc (m₀.2 - 1402) (m₀.2 + 1402)
  have hsub : S_cubes.filter (fun idx_R => ∃ P ∈ paramCube_f Z_next v idx_R, chartL_f D θ P ∈ dilatedCube_f 7 H₀ c) ⊆ box := by
    intro idx_R hidx
    rcases (Finset.mem_filter.mp hidx).2 with ⟨P, hP_cube, hP_dil⟩
    let Q : Param 3 := P - P_c
    let Δ : Param 3 := chartL_f D θ P - cubeCenter_f H₀ c
    have hΔ1 : ‖Δ.1‖ ≤ 7 * H₀ := by
      have hsq : ‖Δ.1‖ ^ 2 ≤ (7 * H₀) ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_three]
        simp only [RCLike.inner_apply, conj_trivial]
        have hc : ∀ j : Fin 3, (Δ.1 j) * (Δ.1 j) ≤ ((7 / 2) * H₀) ^ 2 := fun j => by
          have hsub : Δ.1 j = (chartL_f D θ P).1 j - (cubeCenter_f H₀ c).1 j := by simp [Δ]
          rw [hsub, ← sq, ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hP_dil.1 j) 2
        nlinarith [hc 0, hc 1, hc 2, sq_nonneg H₀]
      nlinarith [norm_nonneg Δ.1, hH₀]
    have hΔ2 : |Δ.2| ≤ 4 * H₀ := by
      have hsub : Δ.2 = (chartL_f D θ P).2 - (cubeCenter_f H₀ c).2 := rfl
      rw [hsub]; linarith [hP_dil.2]
    have hQ_eq : Q = chartLInv_f D θ Δ := by
      have hΔ_eq : chartL_f D θ Q = Δ := by
        dsimp only [Q, Δ, P_c]; rw [chartL_f_sub, chartL_f_chartLInv_f hDne hθ]
      rw [← hΔ_eq, chartLInv_f_chartL_f hDne hθ]
    have hQ1_norm : ‖Q.1‖ ≤ 1400 * Z_next := by
      rw [hQ_eq]; dsimp only [chartLInv_f]
      have h1 : ‖D • orthProj θ Δ.1‖ ≤ 7 * D * H₀ := by
        rw [norm_smul, Real.norm_of_nonneg (by linarith)]
        calc D * ‖orthProj θ Δ.1‖ ≤ D * (7 * H₀) :=
              mul_le_mul_of_nonneg_left ((orthProj_norm_le_f hθ Δ.1).trans hΔ1) (by linarith)
          _ = 7 * D * H₀ := by ring
      have h2 : ‖(D ^ 2 * inner ℝ Δ.1 θ) • θ‖ ≤ 7 * D ^ 2 * H₀ := by
        rw [norm_smul, hθ, mul_one, Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos (by linarith : 0 < D) 2)]
        have hi : |inner ℝ Δ.1 θ| ≤ 7 * H₀ := by
          calc |inner ℝ Δ.1 θ| ≤ ‖Δ.1‖ * ‖θ‖ := abs_real_inner_le_norm _ _
            _ = ‖Δ.1‖ := by rw [hθ, mul_one]
            _ ≤ 7 * H₀ := hΔ1
        have hD2_nn : 0 ≤ D ^ 2 := sq_nonneg D
        nlinarith
      have hD_le : 7 * D * H₀ ≤ 7 * D ^ 2 * H₀ := by
        have : 7 * D ≤ 7 * D ^ 2 := by nlinarith
        exact mul_le_mul_of_nonneg_right this hH₀
      have htri := norm_add_le (D • orthProj θ Δ.1) ((D ^ 2 * inner ℝ Δ.1 θ) • θ)
      linarith
    have hQ2_abs : |Q.2| ≤ 1400 * Z_next := by
      rw [hQ_eq]; dsimp only [chartLInv_f]
      have hi : |inner ℝ Δ.1 θ| ≤ 7 * H₀ := by
        calc |inner ℝ Δ.1 θ| ≤ ‖Δ.1‖ * ‖θ‖ := abs_real_inner_le_norm _ _
          _ = ‖Δ.1‖ := by rw [hθ, mul_one]
          _ ≤ 7 * H₀ := hΔ1
      have htri := abs_sub Δ.2 (D ^ 2 * inner ℝ Δ.1 θ)
      rw [abs_mul, abs_of_pos (by positivity : 0 < D ^ 2)] at htri
      have hD2_ge1 : 1 ≤ D ^ 2 := by nlinarith
      nlinarith
    have hcoord_mem : ∀ (x y v0 : ℝ) (m : ℤ),
        v0 + (m : ℝ) * Z_next ≤ x → x < v0 + ((m : ℝ) + 1) * Z_next → |x - y| ≤ 1400 * Z_next →
        ⌊(y - v0) / Z_next⌋ - 1402 ≤ m ∧ m ≤ ⌊(y - v0) / Z_next⌋ + 1402 := by
      intro x y v0 m hlo hhi hdiff
      have hfl1 : (⌊(y - v0) / Z_next⌋ : ℝ) * Z_next ≤ y - v0 := by
        rw [← le_div_iff₀ hZ]; exact Int.floor_le _
      have hfl2 : y - v0 < ((⌊(y - v0) / Z_next⌋ : ℝ) + 1) * Z_next := by
        rw [← div_lt_iff₀ hZ]; exact Int.lt_floor_add_one _
      have hab := abs_le.mp hdiff
      constructor
      · have h1 : ((⌊(y - v0) / Z_next⌋ - 1402 : ℤ) : ℝ) < (m : ℝ) := by
          push_cast
          have hmul : ((⌊(y - v0) / Z_next⌋ : ℝ) - 1402) * Z_next < (m : ℝ) * Z_next := by nlinarith
          exact lt_of_mul_lt_mul_right hmul hZ.le
        have : ⌊(y - v0) / Z_next⌋ - 1402 < m := by exact_mod_cast h1
        omega
      · have h1 : (m : ℝ) < ((⌊(y - v0) / Z_next⌋ + 1402 : ℤ) : ℝ) := by
          push_cast
          have hmul : (m : ℝ) * Z_next < ((⌊(y - v0) / Z_next⌋ : ℝ) + 1402) * Z_next := by nlinarith
          exact lt_of_mul_lt_mul_right hmul hZ.le
        have : m < ⌊(y - v0) / Z_next⌋ + 1402 := by exact_mod_cast h1
        omega
    simp only [box, Finset.mem_product, Fintype.mem_piFinset, Finset.mem_Icc]
    refine ⟨fun j => hcoord_mem (P.1 j) (P_c.1 j) (v.1 j) (idx_R.1 j) (hP_cube.1 j).1 (hP_cube.1 j).2 ?_,
      hcoord_mem P.2 P_c.2 v.2 idx_R.2 hP_cube.2.1 hP_cube.2.2 hQ2_abs⟩
    have hsub : P.1 j - P_c.1 j = Q.1 j := by simp [Q]
    rw [hsub]
    exact (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le Q.1 j).trans hQ1_norm
  have hcard_box : box.card = 2805 ^ 4 := by
    dsimp only [box]
    rw [Finset.card_product, Fintype.card_piFinset]
    have h1 : ∀ a : ℤ, (Finset.Icc (a - 1402) (a + 1402)).card = 2805 := fun a => by
      rw [Int.card_Icc]; omega
    simp [h1]
  exact (Finset.card_le_card hsub).trans hcard_box.le


end S3Footprint

namespace S3FinalFP

private abbrev CubeIdx := (Fin 3 → ℤ) × ℤ

private def sphereProdMeas_fp : Measure (Metric.sphere (0 : Space 3) 1 × ℝ) :=
  (volume : Measure (Space 3)).toSphere.prod volume

private def capOmega_fp (D : ℝ) (θ e₁ e₂ : Space 3) (v : ℝ × ℝ) : Space 3 :=
  Real.sqrt (1 - (v.1 ^ 2 + v.2 ^ 2) / D ^ 2) • θ + (v.1 / D) • e₁ + (v.2 / D) • e₂

private def chartL_fp (D : ℝ) (θ : Space 3) (P : Param 3) : Param 3 :=
  ((1 / D) • orthProj θ P.1 + ((1 / D ^ 2) * inner ℝ P.1 θ) • θ, piProj θ P)

private def chartLInv_fp (D : ℝ) (θ : Space 3) (Q : Param 3) : Param 3 :=
  (D • orthProj θ Q.1 + (D ^ (2 : ℕ) * inner ℝ Q.1 θ) • θ,
   Q.2 - D ^ (2 : ℕ) * inner ℝ Q.1 θ)

private def cubeCenter_fp (H₀ : ℝ) (c : CubeIdx) : Param 3 :=
  (WithLp.toLp 2 (fun j : Fin 3 => ((c.1 j : ℝ) + 1 / 2) * H₀), ((c.2 : ℝ) + 1 / 2) * H₀)

private def dilatedCube_fp (r H₀ : ℝ) (c : CubeIdx) : Set (Param 3) :=
  {W : Param 3 |
    (∀ j : Fin 3, |W.1 j - (cubeCenter_fp H₀ c).1 j| ≤ (r / 2) * H₀) ∧
    |W.2 - (cubeCenter_fp H₀ c).2| ≤ (r / 2) * H₀}

private def paramCube_fp (L : ℝ) (v : Param 3) (idx : CubeIdx) : Set (Param 3) :=
  {P : Param 3 |
    (∀ i : Fin 3, v.1 i + (idx.1 i : ℝ) * L ≤ P.1 i ∧ P.1 i < v.1 i + ((idx.1 i : ℝ) + 1) * L) ∧
    (v.2 + (idx.2 : ℝ) * L ≤ P.2 ∧ P.2 < v.2 + ((idx.2 : ℝ) + 1) * L)}

/-- `L^1` tail decay for any 1D Schwartz function `φ : SchwartzMap ℝ ℂ`:
`∫⁻ t in {t | R ≤ |t|}, ‖φ t‖ₑ ≤ ENNReal.ofReal (C / R ^ N)` for all `R ≥ 1`. -/
private lemma schwartz_1d_tail_lintegral (φ : SchwartzMap ℝ ℂ) (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 1 ≤ R →
      ∫⁻ t in {t : ℝ | R ≤ |t|}, ‖φ t‖ₑ ≤ ENNReal.ofReal (C / R ^ N) := by
  obtain ⟨C0, hC0⟩ := φ.decay' 0 0
  obtain ⟨CN, hCN⟩ := φ.decay' (N + 2) 0
  let M : ℝ := max 1 (2 ^ (N + 2) * (max 0 C0 + max 0 CN))
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hpt : ∀ t : ℝ, ‖φ t‖ ≤ M * (1 + |t|) ^ (-(N + 2 : ℝ)) := by
    intro t
    have hpos : 0 < (1 + |t|) ^ (N + 2) := by positivity
    rw [show (1 + |t|) ^ (-(N + 2 : ℝ)) = ((1 + |t|) ^ (N + 2))⁻¹ by
      rw [Real.rpow_neg (by linarith [abs_nonneg t]), ← Real.rpow_natCast]; congr 1; push_cast; ring]
    rw [← div_eq_mul_inv, le_div_iff₀ hpos]
    have hpow : (1 + |t|) ^ (N + 2) ≤ 2 ^ (N + 2) * (1 + |t| ^ (N + 2)) := by
      rcases le_or_gt |t| 1 with hle | hgt
      · have h1 : (1 + |t|) ^ (N + 2) ≤ 2 ^ (N + 2) := pow_le_pow_left₀ (by linarith [abs_nonneg t]) (by linarith) _
        nlinarith [pow_nonneg (abs_nonneg t) (N + 2), pow_nonneg (show (0:ℝ) ≤ 2 by norm_num) (N + 2)]
      · have h1 : (1 + |t|) ^ (N + 2) ≤ (2 * |t|) ^ (N + 2) := pow_le_pow_left₀ (by linarith [abs_nonneg t]) (by linarith) _
        rw [mul_pow] at h1
        nlinarith [pow_nonneg (show (0:ℝ) ≤ 2 by norm_num) (N + 2)]
    have hb0 : ‖φ t‖ ≤ max 0 C0 := by
      have := hC0 t; simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at this; exact this.trans (le_max_right _ _)
    have hbN : |t| ^ (N + 2) * ‖φ t‖ ≤ max 0 CN := by
      have := hCN t; simp only [Real.norm_eq_abs, norm_iteratedFDeriv_zero] at this; exact this.trans (le_max_right _ _)
    calc ‖φ t‖ * (1 + |t|) ^ (N + 2) ≤ ‖φ t‖ * (2 ^ (N + 2) * (1 + |t| ^ (N + 2))) :=
          mul_le_mul_of_nonneg_left hpow (norm_nonneg _)
      _ = 2 ^ (N + 2) * (‖φ t‖ + |t| ^ (N + 2) * ‖φ t‖) := by ring
      _ ≤ 2 ^ (N + 2) * (max 0 C0 + max 0 CN) := mul_le_mul_of_nonneg_left (add_le_add hb0 hbN) (by positivity)
      _ ≤ M := le_max_right _ _
  have h12 : Integrable (fun t : ℝ => (1 + |t|) ^ (-(2 : ℝ))) volume := by
    have hbase := integrable_rpow_neg_one_add_norm_sq (E := ℝ) (μ := volume) (r := (2 : ℝ)) (by simp)
    refine hbase.mono' (((continuous_const.add continuous_abs).rpow_const
        (fun t => Or.inl (by show (1:ℝ) + |t| ≠ 0; linarith [abs_nonneg t]))).aestronglyMeasurable)
      (Eventually.of_forall fun t => ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (by linarith [abs_nonneg t]) _)]
    have h1 : 1 + ‖t‖ ^ 2 ≤ (1 + |t|) ^ 2 := by rw [Real.norm_eq_abs]; nlinarith [abs_nonneg t]
    have h2 := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < 1 + ‖t‖ ^ 2) h1 (by norm_num : (-(1 : ℝ)) ≤ 0)
    have heq1 : (1 + |t|) ^ (-(2 : ℝ)) = ((1 + |t|) ^ 2) ^ (-(1 : ℝ)) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by linarith [abs_nonneg t])]; norm_num
    have heq2 : (1 + ‖t‖ ^ 2) ^ (-(2 : ℝ) / 2) = (1 + ‖t‖ ^ 2) ^ (-(1 : ℝ)) := by norm_num
    rw [heq1, heq2]; exact h2
  let I2 : ℝ := ∫ t : ℝ, (1 + |t|) ^ (-(2 : ℝ))
  have hI2_nn : 0 ≤ I2 := integral_nonneg fun t => Real.rpow_nonneg (by linarith [abs_nonneg t]) _
  refine ⟨M * (I2 + 1), by positivity, fun R hR => ?_⟩
  have hRpos : 0 < R := by linarith
  have hmeas : MeasurableSet {t : ℝ | R ≤ |t|} := (isClosed_le continuous_const continuous_abs).measurableSet
  have hpt_R : ∀ t ∈ {t : ℝ | R ≤ |t|}, ‖φ t‖ ≤ (M / R ^ N) * (1 + |t|) ^ (-(2 : ℝ)) := by
    intro t ht
    refine (hpt t).trans ?_
    have hsplit : (1 + |t|) ^ (-(N + 2 : ℝ)) = (1 + |t|) ^ (-(N : ℝ)) * (1 + |t|) ^ (-(2 : ℝ)) := by
      rw [← Real.rpow_add (by linarith [abs_nonneg t])]; congr 1; ring
    have hRN : (1 + |t|) ^ (-(N : ℝ)) ≤ (R ^ N)⁻¹ := by
      rw [Real.rpow_neg (by linarith [abs_nonneg t]), Real.rpow_natCast]
      exact inv_anti₀ (pow_pos hRpos N) (pow_le_pow_left₀ hRpos.le (by linarith [show R ≤ |t| from ht]) N)
    rw [hsplit, div_eq_mul_inv, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hRN (Real.rpow_nonneg (by linarith [abs_nonneg t]) _)) hM_pos.le
  have hlhs_int : IntegrableOn (fun t : ℝ => ‖φ t‖) {t : ℝ | R ≤ |t|} volume :=
    (h12.const_mul (M / R ^ N)).integrableOn.mono' φ.continuous.norm.aestronglyMeasurable
      ((ae_restrict_iff' hmeas).mpr (Eventually.of_forall fun t ht => by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hpt_R t ht))
  have hlhs_eq : (∫⁻ t in {t : ℝ | R ≤ |t|}, ‖φ t‖ₑ) = ENNReal.ofReal (∫ t in {t : ℝ | R ≤ |t|}, ‖φ t‖) := by
    rw [ofReal_integral_eq_lintegral_ofReal hlhs_int (Eventually.of_forall fun _ => norm_nonneg _)]
    refine setLIntegral_congr_fun hmeas fun t _ => ?_
    rw [← Real.enorm_eq_ofReal (norm_nonneg _), enorm_norm]
  rw [hlhs_eq]
  refine ENNReal.ofReal_le_ofReal ?_
  calc ∫ t in {t : ℝ | R ≤ |t|}, ‖φ t‖ ≤ ∫ t in {t : ℝ | R ≤ |t|}, (M / R ^ N) * (1 + |t|) ^ (-(2 : ℝ)) :=
        setIntegral_mono_on hlhs_int (h12.const_mul (M / R ^ N)).integrableOn hmeas hpt_R
    _ = (M / R ^ N) * ∫ t in {t : ℝ | R ≤ |t|}, (1 + |t|) ^ (-(2 : ℝ)) := integral_const_mul _ _
    _ ≤ (M / R ^ N) * I2 := mul_le_mul_of_nonneg_left
        (setIntegral_le_integral h12 (Eventually.of_forall fun t => Real.rpow_nonneg (by linarith [abs_nonneg t]) _))
        (by positivity)
    _ ≤ (M * (I2 + 1)) / R ^ N := by
        have : (M / R ^ N) * I2 = (M * I2) / R ^ N := by ring
        rw [this]; exact div_le_div_of_nonneg_right (by nlinarith [hM_pos]) (by positivity)

/-- Spherical cap `toSphere` measure bound: `{u ∈ 𝕊² | ‖u - θ‖ ≤ 2 / D}` has measure `≤ 100 / D²`. -/
private lemma sphere_cap_measure_le
    (hsphere_cap : ∀ {D : ℝ}, 10 ≤ D → ∀ {θ e₁ e₂ : Space 3},
      ‖θ‖ = 1 → ‖e₁‖ = 1 → ‖e₂‖ = 1 →
      inner ℝ θ e₁ = 0 → inner ℝ θ e₂ = 0 → inner ℝ e₁ e₂ = 0 →
      (∀ y : Space 3, y = inner ℝ y θ • θ + inner ℝ y e₁ • e₁ + inner ℝ y e₂ • e₂) →
      ∀ (f : Space 3 → ℝ≥0∞), Measurable f →
      (∀ u : Space 3, ‖u‖ = 1 → f u ≠ 0 → ‖u - θ‖ ≤ 5 / (2 * D)) →
      (∫⁻ u : Metric.sphere (0 : Space 3) 1, f (u : Space 3) ∂(volume : Measure (Space 3)).toSphere) =
        ENNReal.ofReal (1 / D ^ 2) *
          ∫⁻ v in {v : ℝ × ℝ | v.1 ^ 2 + v.2 ^ 2 < 9},
            f (capOmega_fp D θ e₁ e₂ v) *
              ENNReal.ofReal (1 / Real.sqrt (1 - (v.1 ^ 2 + v.2 ^ 2) / D ^ 2)))
    {D : ℝ} (hD : 10 ≤ D) {θ e₁ e₂ : Space 3}
    (hθ : ‖θ‖ = 1) (he1 : ‖e₁‖ = 1) (he2 : ‖e₂‖ = 1)
    (hθ1 : inner ℝ θ e₁ = 0) (hθ2 : inner ℝ θ e₂ = 0) (h12 : inner ℝ e₁ e₂ = 0)
    (hframe : ∀ y : Space 3, y = inner ℝ y θ • θ + inner ℝ y e₁ • e₁ + inner ℝ y e₂ • e₂) :
    (volume : Measure (Space 3)).toSphere {u : Metric.sphere (0 : Space 3) 1 | ‖(u : Space 3) - θ‖ ≤ 2 / D} ≤
      ENNReal.ofReal (100 / D ^ 2) := by
  let S : Set (Space 3) := {u : Space 3 | ‖u - θ‖ ≤ 2 / D}
  have hS_meas : MeasurableSet S := (isClosed_le (continuous_id.sub continuous_const).norm continuous_const).measurableSet
  let f : Space 3 → ℝ≥0∞ := S.indicator (fun _ => (1 : ℝ≥0∞))
  have hf_meas : Measurable f := measurable_const.indicator hS_meas
  have hcap_eq : (volume : Measure (Space 3)).toSphere {u : Metric.sphere (0 : Space 3) 1 | ‖(u : Space 3) - θ‖ ≤ 2 / D} =
      ∫⁻ u : Metric.sphere (0 : Space 3) 1, f (u : Space 3) ∂(volume : Measure (Space 3)).toSphere := by
    have hpre : {u : Metric.sphere (0 : Space 3) 1 | ‖(u : Space 3) - θ‖ ≤ 2 / D} = Subtype.val ⁻¹' S := rfl
    rw [hpre, ← lintegral_indicator_one (hS_meas.preimage continuous_subtypeVal.measurable)]
    refine lintegral_congr fun u => ?_
    simp [f, Set.indicator_apply]
  rw [hcap_eq, hsphere_cap hD hθ he1 he2 hθ1 hθ2 h12 hframe f hf_meas (fun u _ hu => by
    have hm : u ∈ S := by by_contra h; exact hu (by simp [f, Set.indicator_of_notMem h])
    have h2 : 2 / D ≤ 5 / (2 * D) := by
      have : (0 : ℝ) < D := by linarith
      rw [div_le_div_iff₀ this (by positivity)]; linarith
    exact le_trans hm h2)]
  have hB9_sub : {v : ℝ × ℝ | v.1 ^ 2 + v.2 ^ 2 < 9} ⊆ Set.Icc (-3 : ℝ) 3 ×ˢ Set.Icc (-3 : ℝ) 3 := by
    intro v hv
    have hv' : v.1 ^ 2 + v.2 ^ 2 < 9 := hv
    have h1 : |v.1| ≤ 3 := by
      have hsq : |v.1| ^ 2 ≤ 3 ^ 2 := by rw [sq_abs]; nlinarith [sq_nonneg v.2, hv']
      nlinarith [abs_nonneg v.1]
    have h2 : |v.2| ≤ 3 := by
      have hsq : |v.2| ^ 2 ≤ 3 ^ 2 := by rw [sq_abs]; nlinarith [sq_nonneg v.1, hv']
      nlinarith [abs_nonneg v.2]
    exact ⟨abs_le.mp h1, abs_le.mp h2⟩
  have hpt : ∀ v ∈ {v : ℝ × ℝ | v.1 ^ 2 + v.2 ^ 2 < 9},
      f (capOmega_fp D θ e₁ e₂ v) * ENNReal.ofReal (1 / Real.sqrt (1 - (v.1 ^ 2 + v.2 ^ 2) / D ^ 2)) ≤ 2 := by
    intro v hv
    have hf_le1 : f (capOmega_fp D θ e₁ e₂ v) ≤ 1 := by
      dsimp only [f]; rw [Set.indicator_apply]; split_ifs <;> simp
    have hD2 : (100 : ℝ) ≤ D ^ 2 := by nlinarith
    have hs_ge : (1 / 2 : ℝ) ≤ Real.sqrt (1 - (v.1 ^ 2 + v.2 ^ 2) / D ^ 2) := by
      have harg : (1 / 4 : ℝ) ≤ 1 - (v.1 ^ 2 + v.2 ^ 2) / D ^ 2 := by
        have : (v.1 ^ 2 + v.2 ^ 2) / D ^ 2 ≤ 9 / 100 :=
          (div_le_div_of_nonneg_right (show v.1 ^ 2 + v.2 ^ 2 ≤ 9 from hv.le) (by positivity)).trans
            (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hD2)
        linarith
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      exact Real.sqrt_le_sqrt (by linarith)
    have hinv_le2 : 1 / Real.sqrt (1 - (v.1 ^ 2 + v.2 ^ 2) / D ^ 2) ≤ 2 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    calc f (capOmega_fp D θ e₁ e₂ v) * ENNReal.ofReal (1 / Real.sqrt (1 - (v.1 ^ 2 + v.2 ^ 2) / D ^ 2)) ≤
          1 * ENNReal.ofReal 2 := mul_le_mul' hf_le1 (ENNReal.ofReal_le_ofReal hinv_le2)
      _ = 2 := by simp
  have hB9_meas : MeasurableSet {v : ℝ × ℝ | v.1 ^ 2 + v.2 ^ 2 < 9} :=
    (isOpen_lt ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const).measurableSet
  have hint_le : ∫⁻ v in {v : ℝ × ℝ | v.1 ^ 2 + v.2 ^ 2 < 9},
      f (capOmega_fp D θ e₁ e₂ v) * ENNReal.ofReal (1 / Real.sqrt (1 - (v.1 ^ 2 + v.2 ^ 2) / D ^ 2)) ≤
      ENNReal.ofReal 100 := by
    calc _ ≤ ∫⁻ _v in {v : ℝ × ℝ | v.1 ^ 2 + v.2 ^ 2 < 9}, (2 : ℝ≥0∞) :=
          setLIntegral_mono' hB9_meas hpt
      _ = 2 * (volume : Measure (ℝ × ℝ)) {v : ℝ × ℝ | v.1 ^ 2 + v.2 ^ 2 < 9} := by
          rw [setLIntegral_const]
      _ ≤ 2 * (volume : Measure (ℝ × ℝ)) (Set.Icc (-3 : ℝ) 3 ×ˢ Set.Icc (-3 : ℝ) 3) :=
          mul_le_mul_of_nonneg_left (measure_mono hB9_sub) bot_le
      _ = ENNReal.ofReal 72 := by
          rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, ← ENNReal.ofReal_mul (by norm_num)]
          have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
          rw [h2, ← ENNReal.ofReal_mul (by norm_num)]; norm_num
      _ ≤ ENNReal.ofReal 100 := ENNReal.ofReal_le_ofReal (by norm_num)
  calc ENNReal.ofReal (1 / D ^ 2) * _ ≤ ENNReal.ofReal (1 / D ^ 2) * ENNReal.ofReal 100 :=
        mul_le_mul_of_nonneg_left hint_le bot_le
    _ = ENNReal.ofReal (100 / D ^ 2) := by rw [← ENNReal.ofReal_mul (by positivity)]; ring_nf

/-- Strip measure bound under `sphereProdMeas 3`:
`sphereProdMeas 3 {z | ‖z.1 - θ‖ ≤ 2 / D ∧ |z.2 - piProj z.1 P_c| ≤ 300 * H₀} ≤ ENNReal.ofReal (60000 * H₀ / D²)`. -/
private lemma strip_measure_le
    {D H₀ : ℝ} (hD : 10 ≤ D) (hH₀ : 0 ≤ H₀) {θ : Space 3} (P_c : Param 3)
    (hcap_meas : (volume : Measure (Space 3)).toSphere {u : Metric.sphere (0 : Space 3) 1 | ‖(u : Space 3) - θ‖ ≤ 2 / D} ≤
      ENNReal.ofReal (100 / D ^ 2)) :
    sphereProdMeas_fp {z : Metric.sphere (0 : Space 3) 1 × ℝ |
      ‖(z.1 : Space 3) - θ‖ ≤ 2 / D ∧ |z.2 - piProj (z.1 : Space 3) P_c| ≤ 300 * H₀} ≤
      ENNReal.ofReal (60000 * H₀ / D ^ 2) := by
  let S_strip : Set (Metric.sphere (0 : Space 3) 1 × ℝ) :=
    {z | ‖(z.1 : Space 3) - θ‖ ≤ 2 / D ∧ |z.2 - piProj (z.1 : Space 3) P_c| ≤ 300 * H₀}
  have hS_meas : MeasurableSet S_strip := by
    have h1 : MeasurableSet {z : Metric.sphere (0 : Space 3) 1 × ℝ | ‖(z.1 : Space 3) - θ‖ ≤ 2 / D} :=
      (isClosed_le ((continuous_subtypeVal.comp continuous_fst).sub continuous_const).norm continuous_const).measurableSet
    have h2 : MeasurableSet {z : Metric.sphere (0 : Space 3) 1 × ℝ | |z.2 - piProj (z.1 : Space 3) P_c| ≤ 300 * H₀} := by
      have hpi_cont : Continuous (fun z : Metric.sphere (0 : Space 3) 1 × ℝ => piProj (z.1 : Space 3) P_c) := by
        unfold piProj
        exact continuous_const.add ((innerSL ℝ P_c.1).continuous.comp (continuous_subtypeVal.comp continuous_fst))
      exact (isClosed_le (continuous_snd.sub hpi_cont).abs continuous_const).measurableSet
    exact h1.inter h2
  rw [sphereProdMeas_fp, Measure.prod_apply hS_meas]
  let capS : Set (Metric.sphere (0 : Space 3) 1) := {u | ‖(u : Space 3) - θ‖ ≤ 2 / D}
  have hcapS_meas : MeasurableSet capS :=
    (isClosed_le (continuous_subtypeVal.sub continuous_const).norm continuous_const).measurableSet
  have hfiber : ∀ u : Metric.sphere (0 : Space 3) 1,
      (volume : Measure ℝ) (Prod.mk u ⁻¹' S_strip) ≤
        capS.indicator (fun _ => ENNReal.ofReal (600 * H₀)) u := by
    intro u
    rw [Set.indicator_apply]
    split_ifs with hu
    · have hsub : Prod.mk u ⁻¹' S_strip ⊆ Set.Icc (piProj (u : Space 3) P_c - 300 * H₀) (piProj (u : Space 3) P_c + 300 * H₀) := by
        intro t ht
        have hab := abs_le.mp ht.2
        exact ⟨by linarith, by linarith⟩
      refine (measure_mono hsub).trans ?_
      rw [Real.volume_Icc]
      have : piProj (u : Space 3) P_c + 300 * H₀ - (piProj (u : Space 3) P_c - 300 * H₀) = 600 * H₀ := by ring
      rw [this]
    · have hemp : Prod.mk u ⁻¹' S_strip = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun t ht => hu ht.1
      rw [hemp, measure_empty]
  calc ∫⁻ u, volume (Prod.mk u ⁻¹' S_strip) ∂(volume : Measure (Space 3)).toSphere ≤
        ∫⁻ u, capS.indicator (fun _ => ENNReal.ofReal (600 * H₀)) u ∂(volume : Measure (Space 3)).toSphere :=
      lintegral_mono hfiber
    _ = ENNReal.ofReal (600 * H₀) * (volume : Measure (Space 3)).toSphere capS := by
        rw [lintegral_indicator_const hcapS_meas]
    _ ≤ ENNReal.ofReal (600 * H₀) * ENNReal.ofReal (100 / D ^ 2) := mul_le_mul_of_nonneg_left hcap_meas bot_le
    _ = ENNReal.ofReal (60000 * H₀ / D ^ 2) := by
        rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring


end S3FinalFP

namespace S3TailL2

private abbrev CubeIdx := (Fin 3 → ℤ) × ℤ

private def paramCube_t (L : ℝ) (v : Param 3) (idx : CubeIdx) : Set (Param 3) :=
  {P : Param 3 |
    (∀ i : Fin 3, v.1 i + (idx.1 i : ℝ) * L ≤ P.1 i ∧ P.1 i < v.1 i + ((idx.1 i : ℝ) + 1) * L) ∧
    (v.2 + (idx.2 : ℝ) * L ≤ P.2 ∧ P.2 < v.2 + ((idx.2 : ℝ) + 1) * L)}

/-- Elementary 1D Young's inequality for convolution with `φ : SchwartzMap ℝ ℂ`:
`∫ t, ‖∫ y, φ (t - y) * F y‖^2 ≤ (∫ s, ‖φ s‖)^2 * ∫ y, ‖F y‖^2`. -/
private lemma young_l2_conv_1d (φ : SchwartzMap ℝ ℂ) (F : ℝ → ℂ)
    (hF_cont : Continuous F) (hF_l2 : Integrable (fun y : ℝ => ‖F y‖ ^ 2) volume) :
    Integrable (fun t : ℝ => ‖∫ y : ℝ, φ (t - y) * F y‖ ^ 2) volume ∧
    (∫ t : ℝ, ‖∫ y : ℝ, φ (t - y) * F y‖ ^ 2) ≤
      (∫ s : ℝ, ‖φ s‖) ^ 2 * ∫ y : ℝ, ‖F y‖ ^ 2 := by
  have hφ_int : Integrable (fun s : ℝ => ‖φ s‖) volume := φ.integrable.norm
  let Iφ : ℝ := ∫ s : ℝ, ‖φ s‖
  have hIφ_nn : 0 ≤ Iφ := integral_nonneg fun _ => norm_nonneg _
  -- Joint integrability of `(t, y) ↦ ‖φ (t - y)‖ * ‖F y‖^2`
  have hprod_int : Integrable (fun p : ℝ × ℝ => ‖φ (p.1 - p.2)‖ * ‖F p.2‖ ^ 2) (volume.prod volume) := by
    rw [integrable_prod_iff']
    · refine ⟨Eventually.of_forall fun y => ?_, ?_⟩
      · have hsh : Integrable (fun t : ℝ => ‖φ (t + -y)‖) volume :=
          ((measurePreserving_add_right (volume : Measure ℝ) (-y)).integrable_comp_emb
            (Homeomorph.addRight (-y)).measurableEmbedding).mpr hφ_int
        exact (hsh.congr (Eventually.of_forall fun t => by show ‖φ (t + -y)‖ = ‖φ (t - y)‖; rw [← sub_eq_add_neg])).mul_const (‖F y‖ ^ 2)
      · have hval : ∀ y : ℝ, ∫ t : ℝ, ‖‖φ (t - y)‖ * ‖F y‖ ^ 2‖ = Iφ * ‖F y‖ ^ 2 := by
          intro y
          have hnn : ∀ t : ℝ, ‖‖φ (t - y)‖ * ‖F y‖ ^ 2‖ = ‖φ (t - y)‖ * ‖F y‖ ^ 2 :=
            fun t => Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (sq_nonneg _))
          simp_rw [hnn, integral_mul_const]
          have hmp := (measurePreserving_add_right (volume : Measure ℝ) (-y)).integral_comp
            (Homeomorph.addRight (-y)).measurableEmbedding (fun s : ℝ => ‖φ s‖)
          have heq : (fun t : ℝ => ‖φ (t + -y)‖) = fun t => ‖φ (t - y)‖ := funext fun t => by simp [sub_eq_add_neg]
          rw [heq] at hmp; rw [hmp]
        simp_rw [hval]
        exact hF_l2.const_mul Iφ
    · exact ((φ.continuous.comp (continuous_fst.sub continuous_snd)).norm.mul ((hF_cont.comp continuous_snd).norm.pow 2)).aestronglyMeasurable
  -- Pointwise Cauchy-Schwarz for each `t` where `y ↦ ‖φ (t - y)‖ * ‖F y‖^2` is integrable
  have hae_int : ∀ᵐ t : ℝ, Integrable (fun y : ℝ => ‖φ (t - y)‖ * ‖F y‖ ^ 2) volume :=
    hprod_int.prod_right_ae
  have hpt_cs : ∀ t : ℝ, Integrable (fun y : ℝ => ‖φ (t - y)‖ * ‖F y‖ ^ 2) volume →
      ‖∫ y : ℝ, φ (t - y) * F y‖ ^ 2 ≤ Iφ * ∫ y : ℝ, ‖φ (t - y)‖ * ‖F y‖ ^ 2 := by
    intro t ht_int
    have hφ_sub_int : Integrable (fun y : ℝ => ‖φ (t - y)‖) volume := by
      have hmp : MeasurePreserving (fun y : ℝ => t - y) volume volume := by
        have hcomp := (measurePreserving_add_left (volume : Measure ℝ) t).comp
          (Measure.measurePreserving_neg (volume : Measure ℝ))
        convert hcomp using 1; funext y; simp [Function.comp_apply, sub_eq_add_neg]
      exact (hmp.integrable_comp_emb (Homeomorph.subLeft t).measurableEmbedding).mpr hφ_int
    have hφ_sub_val : (∫ y : ℝ, ‖φ (t - y)‖) = Iφ := by
      have hmp : MeasurePreserving (fun y : ℝ => t - y) volume volume := by
        have hcomp := (measurePreserving_add_left (volume : Measure ℝ) t).comp
          (Measure.measurePreserving_neg (volume : Measure ℝ))
        convert hcomp using 1; funext y; simp [Function.comp_apply, sub_eq_add_neg]
      exact hmp.integral_comp (Homeomorph.subLeft t).measurableEmbedding (fun s : ℝ => ‖φ s‖)
    -- Elementary Cauchy-Schwarz: `∀ α > 0, (∫ ‖φ(t-y)‖ * ‖F y‖) ≤ (α/2) * Iφ + (1/(2α)) * ∫ ‖φ(t-y)‖ * ‖F y‖^2`!
    set A : ℝ := ∫ y : ℝ, ‖φ (t - y)‖ * ‖F y‖
    set B : ℝ := ∫ y : ℝ, ‖φ (t - y)‖ * ‖F y‖ ^ 2
    have hA_nn : 0 ≤ A := integral_nonneg fun y => mul_nonneg (norm_nonneg _) (norm_nonneg _)
    have hB_nn : 0 ≤ B := integral_nonneg fun y => mul_nonneg (norm_nonneg _) (sq_nonneg _)
    have hAM_int : Integrable (fun y : ℝ => ‖φ (t - y)‖ * ‖F y‖) volume := by
      refine (hφ_sub_int.add ht_int).mono'
        (((φ.continuous.comp (continuous_const.sub continuous_id)).norm.mul hF_cont.norm).aestronglyMeasurable)
        (Eventually.of_forall fun y => ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
      have : ‖F y‖ ≤ 1 + ‖F y‖ ^ 2 := by nlinarith [sq_nonneg (‖F y‖ - 1), norm_nonneg (F y)]
      show ‖φ (t - y)‖ * ‖F y‖ ≤ ‖φ (t - y)‖ + ‖φ (t - y)‖ * ‖F y‖ ^ 2
      nlinarith [norm_nonneg (φ (t - y))]
    have hcs_real : A ^ 2 ≤ Iφ * B := by
      by_cases hB0 : B = 0
      · have hae0 : ∀ᵐ y : ℝ, ‖φ (t - y)‖ * ‖F y‖ ^ 2 = 0 :=
          (integral_eq_zero_iff_of_nonneg (fun y => mul_nonneg (norm_nonneg _) (sq_nonneg _)) ht_int).mp hB0
        have haeA : ∀ᵐ y : ℝ, ‖φ (t - y)‖ * ‖F y‖ = 0 := hae0.mono fun y hy => by
          rcases mul_eq_zero.mp hy with h1 | h2
          · simp [h1]
          · simp [sq_eq_zero_iff.mp h2]
        have hA0 : A = 0 := by
          dsimp only [A]; rw [integral_congr_ae haeA, integral_zero]
        rw [hA0, hB0]; norm_num
      · have hB_pos : 0 < B := lt_of_le_of_ne hB_nn (Ne.symm hB0)
        by_cases hI0 : Iφ = 0
        · have hA0 : A = 0 := by
            have hae0 : ∀ᵐ y : ℝ, ‖φ (t - y)‖ = 0 :=
              (integral_eq_zero_iff_of_nonneg (fun _ => norm_nonneg _) hφ_sub_int).mp (hφ_sub_val.trans hI0)
            have haeA : ∀ᵐ y : ℝ, ‖φ (t - y)‖ * ‖F y‖ = 0 := hae0.mono fun y hy => by rw [hy, zero_mul]
            dsimp only [A]; rw [integral_congr_ae haeA, integral_zero]
          rw [hA0, hI0]; norm_num
        · have hI_pos : 0 < Iφ := lt_of_le_of_ne hIφ_nn (Ne.symm hI0)
          let c : ℝ := Real.sqrt (B / Iφ)
          have hc_pos : 0 < c := Real.sqrt_pos.mpr (div_pos hB_pos hI_pos)
          have hpt_am : ∀ y : ℝ, ‖φ (t - y)‖ * ‖F y‖ ≤ (c / 2) * ‖φ (t - y)‖ + (1 / (2 * c)) * (‖φ (t - y)‖ * ‖F y‖ ^ 2) := by
            intro y
            have hsq : 0 ≤ (Real.sqrt c - ‖F y‖ / Real.sqrt c) ^ 2 := sq_nonneg _
            have hsc_pos : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc_pos
            have hsq_c : Real.sqrt c ^ 2 = c := Real.sq_sqrt hc_pos.le
            have hexp : 2 * ‖F y‖ ≤ c + ‖F y‖ ^ 2 / c := by
              have h1 : 0 ≤ Real.sqrt c ^ 2 - 2 * ‖F y‖ + ‖F y‖ ^ 2 / Real.sqrt c ^ 2 := by
                have heq : (Real.sqrt c - ‖F y‖ / Real.sqrt c) ^ 2 =
                    Real.sqrt c ^ 2 - 2 * ‖F y‖ + ‖F y‖ ^ 2 / Real.sqrt c ^ 2 := by
                  field_simp [hsc_pos.ne']; ring
                linarith
              rw [hsq_c] at h1; linarith
            have hmul := mul_le_mul_of_nonneg_left hexp (norm_nonneg (φ (t - y)))
            have heq : (c / 2) * ‖φ (t - y)‖ + (1 / (2 * c)) * (‖φ (t - y)‖ * ‖F y‖ ^ 2) =
                ‖φ (t - y)‖ * (c + ‖F y‖ ^ 2 / c) / 2 := by field_simp [hc_pos.ne']
            linarith
          have hint_am := integral_mono hAM_int ((hφ_sub_int.const_mul (c / 2)).add (ht_int.const_mul (1 / (2 * c)))) hpt_am
          simp only [Pi.add_apply] at hint_am
          rw [integral_add (hφ_sub_int.const_mul _) (ht_int.const_mul _),
            integral_const_mul, integral_const_mul, hφ_sub_val] at hint_am
          have hval_c : (c / 2) * Iφ + (1 / (2 * c)) * B = Real.sqrt (Iφ * B) := by
            have hsq : c ^ 2 = B / Iφ := Real.sq_sqrt (div_nonneg hB_nn hIφ_nn)
            have h1 : (c / 2) * Iφ + (1 / (2 * c)) * B = (c ^ 2 * Iφ + B) / (2 * c) := by
              field_simp [hc_pos.ne']
            rw [h1, hsq, div_mul_cancel₀ _ hI_pos.ne']
            have h2 : (B + B) / (2 * c) = B / c := by field_simp [hc_pos.ne']; ring
            rw [h2]
            have hsq2 : (B / c) ^ 2 = Iφ * B := by
              rw [div_pow, hsq]; field_simp [hI_pos.ne', hB_pos.ne']
            have hnn : 0 ≤ B / c := div_nonneg hB_nn hc_pos.le
            rw [← Real.sqrt_sq hnn, hsq2]
          rw [hval_c] at hint_am
          calc A ^ 2 ≤ Real.sqrt (Iφ * B) ^ 2 := pow_le_pow_left₀ hA_nn hint_am 2
            _ = Iφ * B := Real.sq_sqrt (mul_nonneg hIφ_nn hB_nn)
    have hnorm_le : ‖∫ y : ℝ, φ (t - y) * F y‖ ≤ A := by
      calc ‖∫ y : ℝ, φ (t - y) * F y‖ ≤ ∫ y : ℝ, ‖φ (t - y) * F y‖ := norm_integral_le_integral_norm _
        _ = A := integral_congr_ae (Eventually.of_forall fun y => norm_mul _ _)
    exact (pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2).trans hcs_real
  have hrhs_int : Integrable (fun t : ℝ => Iφ * ∫ y : ℝ, ‖φ (t - y)‖ * ‖F y‖ ^ 2) volume :=
    hprod_int.integral_prod_left.const_mul Iφ
  have hlhs_meas : AEStronglyMeasurable (fun t : ℝ => ‖∫ y : ℝ, φ (t - y) * F y‖ ^ 2) volume := by
    have hprod_F : AEStronglyMeasurable (fun p : ℝ × ℝ => φ (p.1 - p.2) * F p.2) (volume.prod volume) :=
      ((φ.continuous.comp (continuous_fst.sub continuous_snd)).mul (hF_cont.comp continuous_snd)).aestronglyMeasurable
    exact (hprod_F.integral_prod_right').norm.pow 2
  have hlhs_int : Integrable (fun t : ℝ => ‖∫ y : ℝ, φ (t - y) * F y‖ ^ 2) volume :=
    hrhs_int.mono' hlhs_meas (hae_int.mono fun t ht => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt_cs t ht)
  refine ⟨hlhs_int, ?_⟩
  have hmono := integral_mono_ae hlhs_int hrhs_int (hae_int.mono hpt_cs)
  refine hmono.trans (le_of_eq ?_)
  rw [integral_const_mul, integral_integral_swap hprod_int]
  have hinner : ∀ y : ℝ, (∫ t : ℝ, ‖φ (t - y)‖ * ‖F y‖ ^ 2) = Iφ * ‖F y‖ ^ 2 := by
    intro y
    rw [integral_mul_const]
    have hmp := (measurePreserving_add_right (volume : Measure ℝ) (-y)).integral_comp
      (Homeomorph.addRight (-y)).measurableEmbedding (fun s : ℝ => ‖φ s‖)
    have heq : (fun t : ℝ => ‖φ (t + -y)‖) = fun t => ‖φ (t - y)‖ := funext fun t => by simp [sub_eq_add_neg]
    rw [heq] at hmp; rw [hmp]
  simp_rw [hinner]
  rw [integral_const_mul]; ring

/-- Any `1`-separated subset `S ⊆ paramCube L v idx` (`L ≥ 1`) has cardinality `≤ 256 * L ^ 4`. -/
private lemma card_separated_in_paramCube_le {L : ℝ} (hL : 1 ≤ L) (v : Param 3) (idx : CubeIdx)
    {S : Finset (Param 3)} (hsep : IsParamSeparated 1 S)
    (hS : ∀ P ∈ S, P ∈ paramCube_t L v idx) :
    (S.card : ℝ) ≤ 256 * L ^ 4 := by
  let gIdx : Param 3 → CubeIdx := fun P =>
    (fun j : Fin 3 => ⌊2 * (P.1 j - v.1 j)⌋, ⌊2 * (P.2 - v.2)⌋)
  have hinj : Set.InjOn gIdx (S : Set (Param 3)) := by
    intro P hP Q hQ heq
    by_contra hne
    have hge1 : 1 ≤ euclidParamNorm (P - Q) := hsep P hP Q hQ hne
    have hdiff : ∀ (a b v0 : ℝ), ⌊2 * (a - v0)⌋ = ⌊2 * (b - v0)⌋ → (a - b) ^ 2 < 1 / 4 := by
      intro a b v0 hf
      have ha1 : (⌊2 * (a - v0)⌋ : ℝ) ≤ 2 * (a - v0) := Int.floor_le _
      have ha2 : 2 * (a - v0) < (⌊2 * (a - v0)⌋ : ℝ) + 1 := Int.lt_floor_add_one _
      have hb1 : (⌊2 * (a - v0)⌋ : ℝ) ≤ 2 * (b - v0) := by rw [hf]; exact Int.floor_le _
      have hb2 : 2 * (b - v0) < (⌊2 * (a - v0)⌋ : ℝ) + 1 := by rw [hf]; exact Int.lt_floor_add_one _
      have hab : |a - b| < 1 / 2 := abs_lt.mpr ⟨by linarith, by linarith⟩
      rw [← sq_abs]
      calc |a - b| ^ 2 < (1 / 2) ^ 2 := by nlinarith [abs_nonneg (a - b), hab]
        _ = 1 / 4 := by norm_num
    have h0 := hdiff (P.1 0) (Q.1 0) (v.1 0) (congrArg (fun p => p.1 0) heq)
    have h1 := hdiff (P.1 1) (Q.1 1) (v.1 1) (congrArg (fun p => p.1 1) heq)
    have h2 := hdiff (P.1 2) (Q.1 2) (v.1 2) (congrArg (fun p => p.1 2) heq)
    have h3 := hdiff P.2 Q.2 v.2 (congrArg Prod.snd heq)
    have hnsq : ‖(P - Q).1‖ ^ 2 + (P - Q).2 ^ 2 < 1 := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_three]
      simp only [RCLike.inner_apply, conj_trivial]
      have hs0 : (P - Q).1 0 * (P - Q).1 0 = (P.1 0 - Q.1 0) ^ 2 := by simp [sq]
      have hs1 : (P - Q).1 1 * (P - Q).1 1 = (P.1 1 - Q.1 1) ^ 2 := by simp [sq]
      have hs2 : (P - Q).1 2 * (P - Q).1 2 = (P.1 2 - Q.1 2) ^ 2 := by simp [sq]
      have hs3 : (P - Q).2 ^ 2 = (P.2 - Q.2) ^ 2 := rfl
      rw [hs0, hs1, hs2, hs3]; linarith
    have hlt1 : euclidParamNorm (P - Q) < 1 := by
      unfold euclidParamNorm
      rw [Real.sqrt_lt' zero_lt_one, one_pow]
      exact hnsq
    linarith
  let lo1 : Fin 3 → ℤ := fun j => ⌊2 * (idx.1 j : ℝ) * L⌋
  let hi1 : Fin 3 → ℤ := fun j => ⌊2 * ((idx.1 j : ℝ) + 1) * L⌋
  let lo2 : ℤ := ⌊2 * (idx.2 : ℝ) * L⌋
  let hi2 : ℤ := ⌊2 * ((idx.2 : ℝ) + 1) * L⌋
  let box : Finset CubeIdx :=
    (Fintype.piFinset (fun j : Fin 3 => Finset.Icc (lo1 j) (hi1 j))) ×ˢ Finset.Icc lo2 hi2
  have himg : S.image gIdx ⊆ box := by
    intro c hc
    rcases Finset.mem_image.mp hc with ⟨P, hP, rfl⟩
    have hPc := hS P hP
    have hmem : ∀ (x v0 : ℝ) (m : ℤ), v0 + (m : ℝ) * L ≤ x → x < v0 + ((m : ℝ) + 1) * L →
        ⌊2 * (m : ℝ) * L⌋ ≤ ⌊2 * (x - v0)⌋ ∧ ⌊2 * (x - v0)⌋ ≤ ⌊2 * ((m : ℝ) + 1) * L⌋ := by
      intro x v0 m h1 h2
      exact ⟨Int.floor_mono (by linarith), Int.floor_mono (by linarith)⟩
    simp only [box, gIdx, Finset.mem_product, Fintype.mem_piFinset, Finset.mem_Icc]
    exact ⟨fun j => hmem (P.1 j) (v.1 j) (idx.1 j) (hPc.1 j).1 (hPc.1 j).2,
      hmem P.2 v.2 idx.2 hPc.2.1 hPc.2.2⟩
  have hcard_int : ∀ m : ℤ, ((Finset.Icc ⌊2 * (m : ℝ) * L⌋ ⌊2 * ((m : ℝ) + 1) * L⌋).card : ℝ) ≤ 4 * L := by
    intro m
    have hfl1 : 2 * (m : ℝ) * L - 1 < (⌊2 * (m : ℝ) * L⌋ : ℝ) := Int.sub_one_lt_floor _
    have hfl2 : (⌊2 * ((m : ℝ) + 1) * L⌋ : ℝ) ≤ 2 * ((m : ℝ) + 1) * L := Int.floor_le _
    rw [Int.card_Icc]
    have hnn : 0 ≤ ⌊2 * ((m : ℝ) + 1) * L⌋ + 1 - ⌊2 * (m : ℝ) * L⌋ := by
      have : ⌊2 * (m : ℝ) * L⌋ ≤ ⌊2 * ((m : ℝ) + 1) * L⌋ := Int.floor_mono (by linarith)
      omega
    have hcast : ((⌊2 * ((m : ℝ) + 1) * L⌋ + 1 - ⌊2 * (m : ℝ) * L⌋).toNat : ℝ) =
        (⌊2 * ((m : ℝ) + 1) * L⌋ : ℝ) + 1 - (⌊2 * (m : ℝ) * L⌋ : ℝ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hnn]; push_cast; ring
    rw [hcast]; linarith
  have h1 : S.card = (S.image gIdx).card := (Finset.card_image_of_injOn hinj).symm
  have h2 : (S.card : ℝ) ≤ (box.card : ℝ) := by rw [h1]; exact_mod_cast Finset.card_le_card himg
  refine h2.trans ?_
  dsimp only [box]
  rw [Finset.card_product, Fintype.card_piFinset, Nat.cast_mul, Nat.cast_prod, Fin.prod_univ_three]
  have hb0 := hcard_int (idx.1 0)
  have hb1 := hcard_int (idx.1 1)
  have hb2 := hcard_int (idx.1 2)
  have hb3 := hcard_int idx.2
  have hp1 : ((Finset.Icc (lo1 0) (hi1 0)).card : ℝ) * ((Finset.Icc (lo1 1) (hi1 1)).card : ℝ) ≤ (4 * L) * (4 * L) :=
    mul_le_mul hb0 hb1 (Nat.cast_nonneg _) (by positivity)
  have hp2 : ((Finset.Icc (lo1 2) (hi1 2)).card : ℝ) * ((Finset.Icc lo2 hi2).card : ℝ) ≤ (4 * L) * (4 * L) :=
    mul_le_mul hb2 hb3 (Nat.cast_nonneg _) (by positivity)
  calc (((Finset.Icc (lo1 0) (hi1 0)).card : ℝ) * ((Finset.Icc (lo1 1) (hi1 1)).card : ℝ) *
        ((Finset.Icc (lo1 2) (hi1 2)).card : ℝ)) * ((Finset.Icc lo2 hi2).card : ℝ) =
      (((Finset.Icc (lo1 0) (hi1 0)).card : ℝ) * ((Finset.Icc (lo1 1) (hi1 1)).card : ℝ)) *
        (((Finset.Icc (lo1 2) (hi1 2)).card : ℝ) * ((Finset.Icc lo2 hi2).card : ℝ)) := by ring
    _ ≤ ((4 * L) * (4 * L)) * ((4 * L) * (4 * L)) := mul_le_mul hp1 hp2 (by positivity) (by positivity)
    _ = 256 * L ^ 4 := by ring

/-- Uniform bound `∑ n ∈ Icc (-N) N, (1 + |n - x|)^(-12) ≤ 10` for all `x : ℝ` and `N : ℕ`. -/
private lemma sum_Icc_one_add_abs_neg12_le (N : ℕ) (x : ℝ) :
    ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (1 + |(n : ℝ) - x|) ^ (-(12 : ℝ)) ≤ 10 := by
  let m0 : ℤ := ⌊x⌋
  have hm0 : (m0 : ℝ) ≤ x ∧ x < (m0 : ℝ) + 1 := ⟨Int.floor_le x, Int.lt_floor_add_one x⟩
  have hterm : ∀ n : ℤ, (1 + |(n : ℝ) - x|) ^ (-(12 : ℝ)) ≤
      if (n - m0).natAbs ≤ 1 then 1 else 1 / ((n - m0).natAbs : ℝ) ^ 2 := by
    intro n
    split_ifs with hle
    · calc (1 + |(n : ℝ) - x|) ^ (-(12 : ℝ)) ≤ (1 : ℝ) ^ (-(12 : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos zero_lt_one (by linarith [abs_nonneg ((n : ℝ) - x)]) (by norm_num)
        _ = 1 := Real.one_rpow _
    · push Not at hle
      have hge1 : ((n - m0).natAbs : ℝ) ≤ 1 + |(n : ℝ) - x| := by
        have habs : ((n - m0).natAbs : ℝ) = |(n : ℝ) - (m0 : ℝ)| := by
          rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs, Int.cast_sub]
        rw [habs]
        have htri : |(n : ℝ) - (m0 : ℝ)| ≤ |(n : ℝ) - x| + |x - (m0 : ℝ)| := by
          have : (n : ℝ) - (m0 : ℝ) = ((n : ℝ) - x) + (x - (m0 : ℝ)) := by ring
          rw [this]; exact abs_add_le _ _
        have hxm : |x - (m0 : ℝ)| ≤ 1 := by rw [abs_of_nonneg (by linarith [hm0.1])]; linarith [hm0.2]
        linarith
      have hpos : (0 : ℝ) < ((n - m0).natAbs : ℝ) := by exact_mod_cast (show 0 < (n - m0).natAbs by omega)
      have h1 := Real.rpow_le_rpow_of_nonpos hpos hge1 (by norm_num : (-(12 : ℝ)) ≤ 0)
      have h2 : ((n - m0).natAbs : ℝ) ^ (-(12 : ℝ)) ≤ ((n - m0).natAbs : ℝ) ^ (-(2 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ (n - m0).natAbs by omega)) (by norm_num)
      have h3 : ((n - m0).natAbs : ℝ) ^ (-(2 : ℝ)) = 1 / ((n - m0).natAbs : ℝ) ^ 2 := by
        rw [Real.rpow_neg hpos.le, one_div]; norm_cast
      linarith
  refine (Finset.sum_le_sum fun n _ => hterm n).trans ?_
  -- Group by `k = (n - m0).natAbs`
  let S := Finset.Icc (-(N : ℤ)) (N : ℤ)
  let K : ℕ := S.sup (fun n => (n - m0).natAbs) + 1
  have hgroup : ∑ n ∈ S, (if (n - m0).natAbs ≤ 1 then (1 : ℝ) else 1 / ((n - m0).natAbs : ℝ) ^ 2) =
      ∑ k ∈ Finset.range K, ∑ n ∈ S.filter (fun n => (n - m0).natAbs = k),
        (if k ≤ 1 then (1 : ℝ) else 1 / (k : ℝ) ^ 2) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun n => (n - m0).natAbs) (t := Finset.range K)
      (fun n hn => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := fun n => (n - m0).natAbs) hn)))]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun n hn => by rw [(Finset.mem_filter.mp hn).2]
  rw [hgroup]
  have hcard_k : ∀ k : ℕ, (S.filter (fun n => (n - m0).natAbs = k)).card ≤ 2 := by
    intro k
    have hsub : S.filter (fun n => (n - m0).natAbs = k) ⊆ ({m0 + (k : ℤ), m0 - (k : ℤ)} : Finset ℤ) := by
      intro n hn
      have hk := (Finset.mem_filter.mp hn).2
      have hor : n - m0 = (k : ℤ) ∨ n - m0 = -(k : ℤ) := by
        cases h : n - m0 <;> simp [h] at hk ⊢ <;> omega
      rw [Finset.mem_insert, Finset.mem_singleton]
      rcases hor with h1 | h2 <;> [left; right] <;> omega
    exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
  have hinv_sq : ∀ M : ℕ, ∑ k ∈ Finset.range M, (if k ≤ 1 then (1 : ℝ) else 1 / (k : ℝ) ^ 2) ≤ 4 := by
    intro M
    have hstep : ∀ k : ℕ, (if k ≤ 1 then (1 : ℝ) else 1 / (k : ℝ) ^ 2) ≤
        if k = 0 then 1 else if k = 1 then 1 else 1 / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ) := by
      intro k
      rcases k with _ | _ | p
      · simp
      · simp
      · simp only [show ¬(p + 2 ≤ 1) by omega, show p + 2 ≠ 0 by omega, show p + 2 ≠ 1 by omega, ite_false]
        have h1 : (0 : ℝ) < ((p + 1 : ℕ) : ℝ) := by positivity
        have h2 : (0 : ℝ) < ((p + 2 : ℕ) : ℝ) := by positivity
        rw [show p + 2 - 1 = p + 1 by omega, div_sub_div _ _ h1.ne' h2.ne',
          div_le_div_iff₀ (by positivity) (by positivity)]
        push_cast; nlinarith
    have htel : ∀ M : ℕ, ∑ k ∈ Finset.range M,
        (if k = 0 then (1 : ℝ) else if k = 1 then 1 else 1 / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ)) ≤ 3 := by
      intro M
      rcases M with _ | _ | p
      · simp
      · rw [Finset.sum_range_one]; norm_num
      · have hsub_tel : ∀ q : ℕ, ∑ k ∈ Finset.range (q + 2),
            (if k = 0 then (1 : ℝ) else if k = 1 then 1 else 1 / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ)) =
            3 - 1 / ((q + 1 : ℕ) : ℝ) := by
          intro q
          induction q with
          | zero => rw [Nat.zero_add, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
          | succ q ihq =>
            rw [Finset.sum_range_succ, ihq]
            simp only [show q + 1 + 1 ≠ 0 by omega, show q + 1 + 1 ≠ 1 by omega, ite_false]
            have : q + 1 + 1 - 1 = q + 1 := by omega
            rw [this]; push_cast; ring
        rw [hsub_tel p]
        have : (0 : ℝ) ≤ 1 / ((p + 1 : ℕ) : ℝ) := by positivity
        linarith
    exact (Finset.sum_le_sum fun k _ => hstep k).trans ((htel M).trans (by norm_num))
  calc ∑ k ∈ Finset.range K, ∑ n ∈ S.filter (fun n => (n - m0).natAbs = k),
        (if k ≤ 1 then (1 : ℝ) else 1 / (k : ℝ) ^ 2) =
      ∑ k ∈ Finset.range K, ((S.filter (fun n => (n - m0).natAbs = k)).card : ℝ) *
        (if k ≤ 1 then (1 : ℝ) else 1 / (k : ℝ) ^ 2) := by
        refine Finset.sum_congr rfl fun k _ => by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ k ∈ Finset.range K, 2 * (if k ≤ 1 then (1 : ℝ) else 1 / (k : ℝ) ^ 2) := by
        refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_k k) ?_
        split_ifs <;> positivity
    _ = 2 * ∑ k ∈ Finset.range K, (if k ≤ 1 then (1 : ℝ) else 1 / (k : ℝ) ^ 2) := (Finset.mul_sum _ _ _).symm
    _ ≤ 2 * 4 := mul_le_mul_of_nonneg_left (hinv_sq K) (by norm_num)
    _ ≤ 10 := by norm_num


end S3TailL2

namespace S3Asm1

private def fourier1_a1 (f : ℝ → ℂ) (ρ : ℝ) : ℂ :=
  ∫ t : ℝ, f t * ePhase (-(t * ρ))

private def kappaD_a1 (D : ℝ) (v : ℝ × ℝ) : ℝ :=
  (v.1 ^ 2 + v.2 ^ 2) / (1 + Real.sqrt (1 - (v.1 ^ 2 + v.2 ^ 2) / D ^ 2))

private def capOmega_a1 (D : ℝ) (θ e₁ e₂ : Space 3) (v : ℝ × ℝ) : Space 3 :=
  Real.sqrt (1 - (v.1 ^ 2 + v.2 ^ 2) / D ^ 2) • θ + (v.1 / D) • e₁ + (v.2 / D) • e₂

private def chartL_a1 (D : ℝ) (θ : Space 3) (P : Param 3) : Param 3 :=
  ((1 / D) • orthProj θ P.1 + ((1 / D ^ 2) * inner ℝ P.1 θ) • θ, piProj θ P)

private lemma ePhase_add_a1 (a b : ℝ) : ePhase (a + b) = ePhase a * ePhase b := by
  unfold ePhase; push_cast; rw [← Complex.exp_add]; congr 1; ring

private lemma norm_ePhase_a1 (a : ℝ) : ‖ePhase a‖ = 1 := by
  unfold ePhase
  have harg : 2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) = ((2 * Real.pi * a : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]

private lemma continuous_ePhase_a1 : Continuous ePhase := by
  unfold ePhase
  exact Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)

/-- 1D Leibniz derivative bound for a product `f * g : ℝ → ℂ` up to order `6`. -/
private lemma norm_iteratedDeriv_mul_le6 {f g : ℝ → ℂ} {s Mf Mg : ℝ}
    (hMf : 0 ≤ Mf) (hMg : 0 ≤ Mg)
    (hf : ContDiffAt ℝ (6 : WithTop ℕ∞) f s) (hg : ContDiffAt ℝ (6 : WithTop ℕ∞) g s)
    (hfb : ∀ k ≤ 6, ‖iteratedDeriv k f s‖ ≤ Mf)
    (hgb : ∀ k ≤ 6, ‖iteratedDeriv k g s‖ ≤ Mg) :
    ∀ k ≤ 6, ‖iteratedDeriv k (fun t => f t * g t) s‖ ≤ 64 * Mf * Mg := by
  intro k hk
  have hleib := iteratedDeriv_mul (n := k) (hf.of_le (by exact_mod_cast hk)) (hg.of_le (by exact_mod_cast hk))
  change ‖iteratedDeriv k (f * g) s‖ ≤ 64 * Mf * Mg
  rw [hleib]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ j ∈ Finset.range (k + 1), ‖((Nat.choose k j : ℕ) : ℂ) * iteratedDeriv j f s * iteratedDeriv (k - j) g s‖ ≤
        ∑ j ∈ Finset.range (k + 1), (Nat.choose k j : ℝ) * (Mf * Mg) := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          rw [norm_mul, norm_mul, Complex.norm_natCast, mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul (hfb j (by omega)) (hgb (k - j) (by omega)) (norm_nonneg _) hMf) (Nat.cast_nonneg _)
    _ = (∑ j ∈ Finset.range (k + 1), (Nat.choose k j : ℝ)) * (Mf * Mg) := by rw [Finset.sum_mul]
    _ = (2 ^ k : ℝ) * (Mf * Mg) := by
      have hsum : (∑ j ∈ Finset.range (k + 1), Nat.choose k j) = 2 ^ k := Nat.sum_range_choose k
      have hcast : (∑ j ∈ Finset.range (k + 1), (Nat.choose k j : ℝ)) = ((2 ^ k : ℕ) : ℝ) := by
        exact_mod_cast hsum
      rw [hcast]; push_cast; rfl
    _ ≤ 64 * Mf * Mg := by
      have h2k : (2 : ℝ) ^ k ≤ 64 := by
        calc (2 : ℝ) ^ k ≤ (2 : ℝ) ^ 6 := pow_le_pow_right₀ (by norm_num) hk
          _ = 64 := by norm_num
      have hprod : 0 ≤ Mf * Mg := mul_nonneg hMf hMg
      nlinarith

/-- Extract compact annulus bounds `0 < r_in ≤ R_out` and `C^6` derivative bound `M_φ ≥ 1`
for `fourier1 φ` when `φ : SchwartzMap ℝ ℂ` has compact Fourier support away from `0`. -/
private lemma exists_fourier1_annulus_bounds (φ : SchwartzMap ℝ ℂ)
    (hφ_supp : HasCompactSupport (fun ρ : ℝ => ∫ t : ℝ, φ t * ePhase (-(t * ρ))))
    (hφ_zero : (0 : ℝ) ∉ tsupport (fun ρ : ℝ => ∫ t : ℝ, φ t * ePhase (-(t * ρ)))) :
    ∃ (r_in R_out M_φ : ℝ), 0 < r_in ∧ r_in ≤ R_out ∧ 1 ≤ M_φ ∧
      ContDiff ℝ (∞ : WithTop ℕ∞) (fun ρ => fourier1_a1 (fun t => φ t) ρ) ∧
      (∀ ρ : ℝ, fourier1_a1 (fun t => φ t) ρ ≠ 0 → r_in ≤ |ρ| ∧ |ρ| ≤ R_out) ∧
      (∀ k ≤ 6, ∀ ρ : ℝ, ‖iteratedDeriv k (fun r => fourier1_a1 (fun t => φ t) r) ρ‖ ≤ M_φ) := by
  have hft_eq : (fun ρ : ℝ => fourier1_a1 (fun t => φ t) ρ) = fun ρ => (𝓕 φ : SchwartzMap ℝ ℂ) ρ := by
    funext ρ
    rw [SchwartzMap.fourier_coe, Real.fourier_eq]; unfold fourier1_a1
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    dsimp only; rw [Circle.smul_def, smul_eq_mul, Real.fourierChar_apply, mul_comm,
      RCLike.inner_apply, conj_trivial]; unfold ePhase; congr 1; congr 1; push_cast; ring
  have hopen : IsOpen (tsupport (fun ρ : ℝ => ∫ t : ℝ, φ t * ePhase (-(t * ρ))))ᶜ :=
    (isClosed_tsupport _).isOpen_compl
  obtain ⟨r_in, hr_in_pos, hr_in_sub⟩ := Metric.isOpen_iff.mp hopen 0 hφ_zero
  obtain ⟨R₀, hR₀⟩ := (hφ_supp.isCompact.isBounded).subset_closedBall (0 : ℝ)
  let R_out : ℝ := max R₀ r_in
  have hM_k : ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ ρ : ℝ, ‖iteratedDeriv k (fun r => (𝓕 φ : SchwartzMap ℝ ℂ) r) ρ‖ ≤ C := by
    intro k
    obtain ⟨C, hC⟩ := (𝓕 φ).decay' 0 k
    refine ⟨max 0 C, le_max_left _ _, fun ρ => ?_⟩
    have h1 := hC ρ
    rw [pow_zero, one_mul, norm_iteratedFDeriv_eq_norm_iteratedDeriv] at h1
    exact h1.trans (le_max_right _ _)
  choose Mk hMk0 hMk using hM_k
  let M_φ : ℝ := 1 + ∑ k ∈ Finset.range 7, Mk k
  refine ⟨r_in, R_out, M_φ, hr_in_pos, le_max_right _ _, by
    dsimp only [M_φ]; have hsnn : 0 ≤ ∑ k ∈ Finset.range 7, Mk k := Finset.sum_nonneg fun k _ => hMk0 k; linarith,
    by rw [hft_eq]; exact (𝓕 φ).smooth', ?_, ?_⟩
  · intro ρ hne
    constructor
    · by_contra hlt; push Not at hlt
      have hmem : ρ ∈ (tsupport (fun r : ℝ => ∫ t : ℝ, φ t * ePhase (-(t * r))))ᶜ :=
        hr_in_sub (by rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]; exact hlt)
      exact hne (image_eq_zero_of_notMem_tsupport hmem)
    · have hmem : ρ ∈ tsupport (fun r : ℝ => ∫ t : ℝ, φ t * ePhase (-(t * r))) := subset_tsupport _ hne
      have hle := hR₀ hmem
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hle
      exact hle.trans (le_max_left _ _)
  · intro k hk ρ
    rw [hft_eq]
    have hmem : k ∈ Finset.range 7 := Finset.mem_range.mpr (by omega)
    have h1 := hMk k ρ
    have h2 : Mk k ≤ ∑ j ∈ Finset.range 7, Mk j := Finset.single_le_sum (fun j _ => hMk0 j) hmem
    dsimp only [M_φ]; linarith


end S3Asm1

namespace S3Asm2

private def fourier1_a2 (f : ℝ → ℂ) (ρ : ℝ) : ℂ :=
  ∫ t : ℝ, f t * ePhase (-(t * ρ))

private def kappaD_a2 (D : ℝ) (v : ℝ × ℝ) : ℝ :=
  (v.1 ^ 2 + v.2 ^ 2) / (1 + Real.sqrt (1 - (v.1 ^ 2 + v.2 ^ 2) / D ^ 2))

private def capOmega_a2 (D : ℝ) (θ e₁ e₂ : Space 3) (v : ℝ × ℝ) : Space 3 :=
  Real.sqrt (1 - (v.1 ^ 2 + v.2 ^ 2) / D ^ 2) • θ + (v.1 / D) • e₁ + (v.2 / D) • e₂

private def chartL_a2 (D : ℝ) (θ : Space 3) (P : Param 3) : Param 3 :=
  ((1 / D) • orthProj θ P.1 + ((1 / D ^ 2) * inner ℝ P.1 θ) • θ, piProj θ P)

private lemma ePhase_add_a2 (a b : ℝ) : ePhase (a + b) = ePhase a * ePhase b := by
  unfold ePhase; push_cast; rw [← Complex.exp_add]; congr 1; ring

private lemma norm_ePhase_a2 (a : ℝ) : ‖ePhase a‖ = 1 := by
  unfold ePhase
  have harg : 2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) = ((2 * Real.pi * a : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]

private lemma continuous_ePhase_a2 : Continuous ePhase := by
  unfold ePhase
  exact Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)

private lemma iteratedDeriv_ePhase_neg_mul (y : ℝ) (k : ℕ) (ρ : ℝ) :
    iteratedDeriv k (fun r : ℝ => ePhase (-(y * r))) ρ =
      (-(2 * (Real.pi : ℂ) * Complex.I * (y : ℂ))) ^ k * ePhase (-(y * ρ)) := by
  induction k generalizing ρ with
  | zero => simp [iteratedDeriv_zero]
  | succ k ih =>
    rw [iteratedDeriv_succ]
    have hfun : iteratedDeriv k (fun r : ℝ => ePhase (-(y * r))) =
        fun r => (-(2 * (Real.pi : ℂ) * Complex.I * (y : ℂ))) ^ k * ePhase (-(y * r)) := funext ih
    rw [hfun]
    have hlin : HasDerivAt (fun r : ℝ => -(y * r)) (-y) ρ := by
      simpa using ((hasDerivAt_id ρ).const_mul y).fun_neg
    have heph : HasDerivAt (fun r : ℝ => ePhase (-(y * r)))
        ((-(2 * (Real.pi : ℂ) * Complex.I * (y : ℂ))) * ePhase (-(y * ρ))) ρ := by
      unfold ePhase
      have hc := (hlin.ofReal_comp).const_mul (2 * (Real.pi : ℂ) * Complex.I)
      have hcexp := hc.cexp
      convert hcexp using 1
      push_cast; ring
    rw [(heph.const_mul _).deriv, pow_succ]; ring

set_option maxHeartbeats 800000 in
/-- 3D oscillatory inner product decay bound in Regime (I) (`d = 3`). -/
private lemma oscillatory_inner_prod_3d
    (φ_L2 : SchwartzMap ℝ ℂ)
    {r_in R_out M_φ : ℝ} (hr_in : 0 < r_in) (hR_out : r_in ≤ R_out) (hM_φ : 1 ≤ M_φ)
    (hφ_cd : ContDiff ℝ (∞ : WithTop ℕ∞) (fun ρ => fourier1_a2 (fun t => φ_L2 t) ρ))
    (hφ_supp : ∀ ρ : ℝ, fourier1_a2 (fun t => φ_L2 t) ρ ≠ 0 → r_in ≤ |ρ| ∧ |ρ| ≤ R_out)
    (hφ_bd : ∀ k ≤ 6, ∀ ρ : ℝ, ‖iteratedDeriv k (fun r => fourier1_a2 (fun t => φ_L2 t) r) ρ‖ ≤ M_φ)
    -- Imported proved building blocks:
    (hplanch : ∀ (g₁ g₂ : ℝ → ℂ), Continuous g₁ → HasCompactSupport g₁ → Continuous g₂ → HasCompactSupport g₂ →
      ∀ s₁ s₂ : ℝ,
        (∫ t : ℝ, (∫ y : ℝ, φ_L2 (t - s₁ - y) * g₁ y) * star (∫ y : ℝ, φ_L2 (t - s₂ - y) * g₂ y)) =
          ∫ ρ : ℝ, (fourier1_a2 (fun t => φ_L2 t) ρ * fourier1_a2 g₁ ρ) *
            star (fourier1_a2 (fun t => φ_L2 t) ρ * fourier1_a2 g₂ ρ) * ePhase ((s₂ - s₁) * ρ))
    (hstar_iter : ∀ (f : ℝ → ℂ) (k : ℕ) (s : ℝ), iteratedDeriv k (fun t => star (f t)) s = star (iteratedDeriv k f s))
    (hmul_le6 : ∀ {f g : ℝ → ℂ} {s Mf Mg : ℝ}, 0 ≤ Mf → 0 ≤ Mg →
      ContDiffAt ℝ (6 : WithTop ℕ∞) f s → ContDiffAt ℝ (6 : WithTop ℕ∞) g s →
      (∀ k ≤ 6, ‖iteratedDeriv k f s‖ ≤ Mf) → (∀ k ≤ 6, ‖iteratedDeriv k g s‖ ≤ Mg) →
      ∀ k ≤ 6, ‖iteratedDeriv k (fun t => f t * g t) s‖ ≤ 64 * Mf * Mg)
    (hdiff_int : ∀ {U : Set ℝ}, IsOpen U → ∀ {F : ℝ → ℝ → ℂ} {M : ℝ}, 0 ≤ M → ∀ N : ℕ,
      (∀ s ∈ U, ∀ y : ℝ, 2 < |y| → F s y = 0) →
      (∀ s ∈ U, ∀ y ∈ Set.Icc (-2 : ℝ) 2, ContDiffAt ℝ (N : WithTop ℕ∞) (fun t => F t y) s) →
      (∀ k ≤ N, ContinuousOn (fun p : ℝ × ℝ => iteratedDeriv k (fun t => F t p.2) p.1) (U ×ˢ Set.Icc (-2 : ℝ) 2)) →
      (∀ k ≤ N, ∀ s ∈ U, ∀ y ∈ Set.Icc (-2 : ℝ) 2, ‖iteratedDeriv k (fun t => F t y) s‖ ≤ M) →
      ∀ k ≤ N, ∀ s ∈ U,
        ContDiffAt ℝ ((N - k : ℕ) : WithTop ℕ∞) (fun t => ∫ y : ℝ, F t y) s ∧
        iteratedDeriv k (fun t => ∫ y : ℝ, F t y) s = ∫ y in Set.Icc (-2 : ℝ) 2, iteratedDeriv k (fun t => F t y) s ∧
        ‖iteratedDeriv k (fun t => ∫ y : ℝ, F t y) s‖ ≤ 4 * M)
    {C_sl : ℝ} (hC_sl : 0 < C_sl)
    (hosc_v : ∀ {D c ρ b₀ z a' R M_A : ℝ} {F : ℝ → ℂ},
      10 ≤ D → c ^ 2 ≤ 21 / 5 →
      r_in / 2 ≤ |ρ| → |ρ| ≤ R_out + 1 →
      |a'| ≤ 2 → max 200 (80 / r_in) ≤ R → R / 10 ≤ |z| → 0 ≤ M_A →
      (∀ s : ℝ, 21 / 5 < s ^ 2 + c ^ 2 → F s = 0) →
      (∀ s : ℝ, s ^ 2 + c ^ 2 < 6 → ContDiffAt ℝ (6 : WithTop ℕ∞) F s) →
      (∀ k ≤ 6, ∀ s : ℝ, s ^ 2 + c ^ 2 < 6 → ‖iteratedDeriv k F s‖ ≤ M_A) →
      ‖∫ s : ℝ, F s * ePhase (ρ * (b₀ + z * s - a' * kappaD_a2 D (s, c)))‖ ≤ C_sl * M_A / R ^ 6)
    {C_rho : ℝ} (hC_rho : 0 < C_rho)
    (hosc_rho : ∀ {w0 R M_A : ℝ} {F : ℝ → ℂ},
      200 ≤ R → R / 5 ≤ |w0| → 0 ≤ M_A →
      (∀ ρ : ℝ, F ρ ≠ 0 → r_in ≤ |ρ| ∧ |ρ| ≤ R_out) →
      ContDiff ℝ (6 : WithTop ℕ∞) F →
      (∀ k ≤ 6, ∀ ρ : ℝ, ‖iteratedDeriv k F ρ‖ ≤ M_A) →
      ‖∫ ρ : ℝ, F ρ * ePhase (ρ * w0)‖ ≤ C_rho * M_A / R ^ 6)
    (hpiProj_eq : ∀ {D : ℝ}, 10 ≤ D → ∀ {θ e₁ e₂ : Space 3},
      ‖θ‖ = 1 → ‖e₁‖ = 1 → ‖e₂‖ = 1 →
      inner ℝ θ e₁ = 0 → inner ℝ θ e₂ = 0 → inner ℝ e₁ e₂ = 0 →
      (∀ y : Space 3, y = inner ℝ y θ • θ + inner ℝ y e₁ • e₁ + inner ℝ y e₂ • e₂) →
      ∀ {v : ℝ × ℝ}, v.1 ^ 2 + v.2 ^ 2 ≤ 9 → ∀ P : Param 3,
        piProj (capOmega_a2 D θ e₁ e₂ v) P =
          (chartL_a2 D θ P).2 + v.1 * inner ℝ (chartL_a2 D θ P).1 e₁ +
          v.2 * inner ℝ (chartL_a2 D θ P).1 e₂ - inner ℝ (chartL_a2 D θ P).1 θ * kappaD_a2 D v) :
    ∃ C_osc : ℝ, 1 ≤ C_osc ∧
      ∀ {D : ℝ}, 10 ≤ D → ∀ {θ e₁ e₂ : Space 3},
        ‖θ‖ = 1 → ‖e₁‖ = 1 → ‖e₂‖ = 1 →
        inner ℝ θ e₁ = 0 → inner ℝ θ e₂ = 0 → inner ℝ e₁ e₂ = 0 →
        (∀ y : Space 3, y = inner ℝ y θ • θ + inner ℝ y e₁ • e₁ + inner ℝ y e₂ • e₂) →
        ∀ (g₁ g₂ : (ℝ × ℝ) → ℝ → ℂ) {M₁ M₂ : ℝ}, 0 ≤ M₁ → 0 ≤ M₂ →
          Continuous (fun p : (ℝ × ℝ) × ℝ => g₁ p.1 p.2) →
          Continuous (fun p : (ℝ × ℝ) × ℝ => g₂ p.1 p.2) →
          (∀ v y, (21 / 5 < v.1 ^ 2 + v.2 ^ 2 ∨ 2 < |y|) → g₁ v y = 0) →
          (∀ v y, (21 / 5 < v.1 ^ 2 + v.2 ^ 2 ∨ 2 < |y|) → g₂ v y = 0) →
          (∀ v₂ : ℝ, v₂ ^ 2 < 6 →
            (∀ s, s ^ 2 + v₂ ^ 2 < 6 → ∀ y ∈ Set.Icc (-2 : ℝ) 2,
              ContDiffAt ℝ (6 : WithTop ℕ∞) (fun t => g₁ (t, v₂) y) s ∧
              ContDiffAt ℝ (6 : WithTop ℕ∞) (fun t => g₂ (t, v₂) y) s) ∧
            (∀ k ≤ 6,
              ContinuousOn (fun p : ℝ × ℝ => iteratedDeriv k (fun t => g₁ (t, v₂) p.2) p.1) ({s | s ^ 2 + v₂ ^ 2 < 6} ×ˢ Set.Icc (-2 : ℝ) 2) ∧
              ContinuousOn (fun p : ℝ × ℝ => iteratedDeriv k (fun t => g₂ (t, v₂) p.2) p.1) ({s | s ^ 2 + v₂ ^ 2 < 6} ×ˢ Set.Icc (-2 : ℝ) 2)) ∧
            (∀ k ≤ 6, ∀ s, s ^ 2 + v₂ ^ 2 < 6 → ∀ y ∈ Set.Icc (-2 : ℝ) 2,
              ‖iteratedDeriv k (fun t => g₁ (t, v₂) y) s‖ ≤ M₁ ∧
              ‖iteratedDeriv k (fun t => g₂ (t, v₂) y) s‖ ≤ M₂)) →
          (∀ v₁ : ℝ, v₁ ^ 2 < 6 →
            (∀ s, v₁ ^ 2 + s ^ 2 < 6 → ∀ y ∈ Set.Icc (-2 : ℝ) 2,
              ContDiffAt ℝ (6 : WithTop ℕ∞) (fun t => g₁ (v₁, t) y) s ∧
              ContDiffAt ℝ (6 : WithTop ℕ∞) (fun t => g₂ (v₁, t) y) s) ∧
            (∀ k ≤ 6,
              ContinuousOn (fun p : ℝ × ℝ => iteratedDeriv k (fun t => g₁ (v₁, t) p.2) p.1) ({s | v₁ ^ 2 + s ^ 2 < 6} ×ˢ Set.Icc (-2 : ℝ) 2) ∧
              ContinuousOn (fun p : ℝ × ℝ => iteratedDeriv k (fun t => g₂ (v₁, t) p.2) p.1) ({s | v₁ ^ 2 + s ^ 2 < 6} ×ˢ Set.Icc (-2 : ℝ) 2)) ∧
            (∀ k ≤ 6, ∀ s, v₁ ^ 2 + s ^ 2 < 6 → ∀ y ∈ Set.Icc (-2 : ℝ) 2,
              ‖iteratedDeriv k (fun t => g₁ (v₁, t) y) s‖ ≤ M₁ ∧
              ‖iteratedDeriv k (fun t => g₂ (v₁, t) y) s‖ ≤ M₂)) →
          ∀ (P₁ P₂ : Param 3),
            |inner ℝ (chartL_a2 D θ (P₁ - P₂)).1 θ| ≤ 2 →
            Integrable (fun p : (ℝ × ℝ) × ℝ =>
              (∫ y : ℝ, φ_L2 (p.2 - piProj (capOmega_a2 D θ e₁ e₂ p.1) P₁ - y) * g₁ p.1 y) *
                star (∫ y : ℝ, φ_L2 (p.2 - piProj (capOmega_a2 D θ e₁ e₂ p.1) P₂ - y) * g₂ p.1 y)) volume →
            ‖∫ p : (ℝ × ℝ) × ℝ,
              (∫ y : ℝ, φ_L2 (p.2 - piProj (capOmega_a2 D θ e₁ e₂ p.1) P₁ - y) * g₁ p.1 y) *
                star (∫ y : ℝ, φ_L2 (p.2 - piProj (capOmega_a2 D θ e₁ e₂ p.1) P₂ - y) * g₂ p.1 y)‖ ≤
              C_osc * M₁ * M₂ / (1 + ‖chartL_a2 D θ (P₁ - P₂)‖) ^ 6 := by
  let R₀ : ℝ := max 200 (80 / r_in)
  let K_rho : ℝ := (4 * Real.pi) ^ 6
  let C_A_v : ℝ := 64 * (4 * M_φ) * (4 * M_φ)
  let C_A_rho : ℝ := 64 * (64 * M_φ * (4 * K_rho)) * (64 * M_φ * (4 * K_rho))
  let C_0 : ℝ := 36 * (2 * R_out + 2) * (16 * M_φ ^ 2) * (3 + 3 * R₀) ^ 6
  let C_1 : ℝ := (2 * R_out + 2) * 6 * C_sl * C_A_v * (4 ^ 6 : ℝ)
  let C_3 : ℝ := 36 * C_rho * C_A_rho * (4 ^ 6 : ℝ)
  let C_osc : ℝ := max 1 (max C_0 (max C_1 C_3))
  refine ⟨C_osc, le_max_left _ _, fun {D} hD {θ e₁ e₂} hθ he1 he2 hθ1 hθ2 h12 hframe
      g₁ g₂ {M₁ M₂} hM₁ hM₂ hg₁_cont hg₂_cont hg₁_supp hg₂_supp hslice1 hslice2 P₁ P₂ ha'_bd hint_p => ?_⟩
  -- Step 1: Fubini + Plancherel in `t`
  let A : (ℝ × ℝ) → ℝ → ℂ := fun v ρ =>
    (fourier1_a2 (fun t => φ_L2 t) ρ * fourier1_a2 (g₁ v) ρ) *
      star (fourier1_a2 (fun t => φ_L2 t) ρ * fourier1_a2 (g₂ v) ρ)
  have hU_eq : (∫ p : (ℝ × ℝ) × ℝ,
        (∫ y : ℝ, φ_L2 (p.2 - piProj (capOmega_a2 D θ e₁ e₂ p.1) P₁ - y) * g₁ p.1 y) *
          star (∫ y : ℝ, φ_L2 (p.2 - piProj (capOmega_a2 D θ e₁ e₂ p.1) P₂ - y) * g₂ p.1 y)) =
      ∫ v : ℝ × ℝ, ∫ ρ : ℝ, A v ρ * ePhase (ρ * piProj (capOmega_a2 D θ e₁ e₂ v) (P₂ - P₁)) := by
    rw [Measure.volume_eq_prod, integral_prod _ hint_p]
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    have hcs1 : HasCompactSupport (g₁ v) :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (-2 : ℝ)) (b := 2)) fun y hy => by
        by_contra hnot
        have hgt : 2 < |y| := by
          rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnot
          rcases hnot with h1 | h2
          · rw [abs_of_neg (by linarith)]; linarith
          · rw [abs_of_pos (by linarith)]; linarith
        exact hy (hg₁_supp v y (Or.inr hgt))
    have hcs2 : HasCompactSupport (g₂ v) :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (-2 : ℝ)) (b := 2)) fun y hy => by
        by_contra hnot
        have hgt : 2 < |y| := by
          rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnot
          rcases hnot with h1 | h2
          · rw [abs_of_neg (by linarith)]; linarith
          · rw [abs_of_pos (by linarith)]; linarith
        exact hy (hg₂_supp v y (Or.inr hgt))
    have hpl := hplanch (g₁ v) (g₂ v) (hg₁_cont.comp (continuous_const.prodMk continuous_id)) hcs1
      (hg₂_cont.comp (continuous_const.prodMk continuous_id)) hcs2
      (piProj (capOmega_a2 D θ e₁ e₂ v) P₁) (piProj (capOmega_a2 D θ e₁ e₂ v) P₂)
    dsimp only
    rw [hpl]
    refine integral_congr_ae (Eventually.of_forall fun ρ => ?_)
    dsimp only
    have hpi_sub : piProj (capOmega_a2 D θ e₁ e₂ v) P₂ - piProj (capOmega_a2 D θ e₁ e₂ v) P₁ =
        piProj (capOmega_a2 D θ e₁ e₂ v) (P₂ - P₁) := by
      unfold piProj; simp only [Prod.fst_sub, Prod.snd_sub, inner_sub_left]; ring
    rw [hpi_sub, mul_comm (piProj _ _) ρ]
  rw [hU_eq]
  -- Support & pointwise bound of `A v ρ`
  have hA_supp_v : ∀ v ρ, 21 / 5 < v.1 ^ 2 + v.2 ^ 2 → A v ρ = 0 := fun v ρ hv => by
    have hg1_0 : fourier1_a2 (g₁ v) ρ = 0 := by
      unfold fourier1_a2
      have : (fun y => g₁ v y * ePhase (-(y * ρ))) = fun _ => 0 := funext fun y => by
        rw [hg₁_supp v y (Or.inl hv), zero_mul]
      rw [this, integral_zero]
    simp [A, hg1_0]
  have hA_supp_rho : ∀ v ρ, A v ρ ≠ 0 → r_in ≤ |ρ| ∧ |ρ| ≤ R_out := fun v ρ hne => by
    refine hφ_supp ρ ?_
    intro h0; exact hne (by simp [A, h0])
  have hA_pt_bd : ∀ v ρ, ‖A v ρ‖ ≤ 16 * M_φ ^ 2 * M₁ * M₂ := by
    intro v ρ
    by_cases hv : 21 / 5 < v.1 ^ 2 + v.2 ^ 2
    · rw [hA_supp_v v ρ hv, norm_zero]; positivity
    · push Not at hv
      have hv6 : v.1 ^ 2 + v.2 ^ 2 < 6 := by linarith
      have hv2_6 : v.2 ^ 2 < 6 := by nlinarith [sq_nonneg v.1]
      have hbd_g : ∀ (g : (ℝ × ℝ) → ℝ → ℂ) (M : ℝ), 0 ≤ M →
          Continuous (fun p : (ℝ × ℝ) × ℝ => g p.1 p.2) →
          (∀ y, 2 < |y| → g v y = 0) →
          (∀ y ∈ Set.Icc (-2 : ℝ) 2, ‖g v y‖ ≤ M) →
          ‖fourier1_a2 (g v) ρ‖ ≤ 4 * M := by
        intro g M hM hg_c hgs hgb
        unfold fourier1_a2
        have heq : (∫ y : ℝ, g v y * ePhase (-(y * ρ))) = ∫ y in Set.Icc (-2 : ℝ) 2, g v y * ePhase (-(y * ρ)) := by
          rw [← integral_indicator measurableSet_Icc]
          refine integral_congr_ae (Eventually.of_forall fun y => ?_)
          rw [Set.indicator_apply]; split_ifs with hy
          · rfl
          · have hgt : 2 < |y| := by
              rw [Set.mem_Icc, not_and_or, not_le, not_le] at hy
              rcases hy with h1 | h2
              · rw [abs_of_neg (by linarith)]; linarith
              · rw [abs_of_pos (by linarith)]; linarith
            dsimp only; rw [hgs y hgt, zero_mul]
        rw [heq]
        have hIcc_vol : (volume : Measure ℝ).real (Set.Icc (-2 : ℝ) 2) = 4 := by
          rw [Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by norm_num)]; norm_num
        have hIcc_fin : (volume : Measure ℝ) (Set.Icc (-2 : ℝ) 2) ≠ ⊤ := by
          rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top
        have hc_y : Continuous (fun y : ℝ => ‖g v y * ePhase (-(y * ρ))‖) :=
          ((hg_c.comp (continuous_const.prodMk continuous_id)).mul
            (continuous_ePhase_a2.comp (continuous_id.mul continuous_const).neg)).norm
        calc ‖∫ y in Set.Icc (-2 : ℝ) 2, g v y * ePhase (-(y * ρ))‖ ≤
              ∫ y in Set.Icc (-2 : ℝ) 2, ‖g v y * ePhase (-(y * ρ))‖ := norm_integral_le_integral_norm _
          _ ≤ ∫ _y in Set.Icc (-2 : ℝ) 2, M := by
              refine setIntegral_mono_on ?_ (integrableOn_const hIcc_fin) measurableSet_Icc fun y hy => ?_
              · exact (integrableOn_const hIcc_fin : IntegrableOn (fun _ : ℝ => M) (Set.Icc (-2 : ℝ) 2) volume).mono'
                  hc_y.aestronglyMeasurable
                  ((ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall fun y hy => by
                    rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul, norm_ePhase_a2, mul_one]; exact hgb y hy))
              · rw [norm_mul, norm_ePhase_a2, mul_one]; exact hgb y hy
          _ = 4 * M := by rw [setIntegral_const, smul_eq_mul, hIcc_vol]
      have h1 := hbd_g g₁ M₁ hM₁ hg₁_cont (fun y hy => hg₁_supp v y (Or.inr hy))
        (fun y hy => by simpa [iteratedDeriv_zero] using ((hslice1 v.2 hv2_6).2.2 0 (by omega) v.1 hv6 y hy).1)
      have h2 := hbd_g g₂ M₂ hM₂ hg₂_cont (fun y hy => hg₂_supp v y (Or.inr hy))
        (fun y hy => by simpa [iteratedDeriv_zero] using ((hslice1 v.2 hv2_6).2.2 0 (by omega) v.1 hv6 y hy).2)
      have hφ0 : ‖fourier1_a2 (fun t => φ_L2 t) ρ‖ ≤ M_φ := by simpa [iteratedDeriv_zero] using hφ_bd 0 (by omega) ρ
      dsimp only [A]
      rw [norm_mul, norm_star, norm_mul, norm_mul]
      have hp1 : ‖fourier1_a2 (fun t => φ_L2 t) ρ‖ * ‖fourier1_a2 (g₁ v) ρ‖ ≤ M_φ * (4 * M₁) :=
        mul_le_mul hφ0 h1 (norm_nonneg _) (by linarith)
      have hp2 : ‖fourier1_a2 (fun t => φ_L2 t) ρ‖ * ‖fourier1_a2 (g₂ v) ρ‖ ≤ M_φ * (4 * M₂) :=
        mul_le_mul hφ0 h2 (norm_nonneg _) (by linarith)
      calc (‖fourier1_a2 (fun t => φ_L2 t) ρ‖ * ‖fourier1_a2 (g₁ v) ρ‖) *
            (‖fourier1_a2 (fun t => φ_L2 t) ρ‖ * ‖fourier1_a2 (g₂ v) ρ‖) ≤
            (M_φ * (4 * M₁)) * (M_φ * (4 * M₂)) :=
          mul_le_mul hp1 hp2 (by positivity) (by positivity)
        _ = 16 * M_φ ^ 2 * M₁ * M₂ := by ring
  -- Continuity and joint integrability of `(v, ρ) ↦ A v ρ * ePhase (ρ * piProj (capOmega v) (P₂ - P₁))`
  let K_box : Set (ℝ × ℝ) := Set.Icc (-3 : ℝ) 3 ×ˢ Set.Icc (-3 : ℝ) 3
  let I_rho : Set ℝ := Set.Icc (-(R_out + 1)) (R_out + 1)
  have hK_box_vol : (volume : Measure (ℝ × ℝ)).real K_box = 36 := by
    rw [Measure.real, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc,
      ← ENNReal.ofReal_mul (by norm_num), ENNReal.toReal_ofReal (by norm_num)]; norm_num
  have hI_rho_vol : (volume : Measure ℝ).real I_rho = 2 * R_out + 2 := by
    rw [Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]; ring
  have hK_box_fin : (volume : Measure (ℝ × ℝ)) K_box ≠ ⊤ := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hI_rho_fin : (volume : Measure ℝ) I_rho ≠ ⊤ := by
    rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top
  have hIcc3_vol : (volume : Measure ℝ).real (Set.Icc (-3 : ℝ) 3) = 6 := by
    rw [Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by norm_num)]; norm_num
  have hIcc3_fin : (volume : Measure ℝ) (Set.Icc (-3 : ℝ) 3) ≠ ⊤ := by
    rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top
  have hft_g_cont : ∀ (g : (ℝ × ℝ) → ℝ → ℂ) (M : ℝ), 0 ≤ M →
      Continuous (fun p : (ℝ × ℝ) × ℝ => g p.1 p.2) →
      (∀ v y, (21 / 5 < v.1 ^ 2 + v.2 ^ 2 ∨ 2 < |y|) → g v y = 0) →
      (∀ v y, ‖g v y‖ ≤ M) →
      Continuous (fun q : (ℝ × ℝ) × ℝ => fourier1_a2 (g q.1) q.2) := by
    intro g M hM hg_c hgs hgb
    have hrew : (fun q : (ℝ × ℝ) × ℝ => fourier1_a2 (g q.1) q.2) =
        fun q => ∫ y in Set.Icc (-2 : ℝ) 2, g q.1 y * ePhase (-(y * q.2)) := by
      funext q; unfold fourier1_a2
      rw [← integral_indicator measurableSet_Icc]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      rw [Set.indicator_apply]; split_ifs with hy
      · rfl
      · have hgt : 2 < |y| := by
          rw [Set.mem_Icc, not_and_or, not_le, not_le] at hy
          rcases hy with h1 | h2
          · rw [abs_of_neg (by linarith)]; linarith
          · rw [abs_of_pos (by linarith)]; linarith
        dsimp only; rw [hgs q.1 y (Or.inr hgt), zero_mul]
    rw [hrew]
    have hIcc2_fin : (volume : Measure ℝ) (Set.Icc (-2 : ℝ) 2) ≠ ⊤ := by
      rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top
    refine continuous_of_dominated (bound := fun _ => M) ?_ ?_ (integrableOn_const hIcc2_fin) ?_
    · intro q
      exact ((hg_c.comp (continuous_const.prodMk continuous_id)).mul
        (continuous_ePhase_a2.comp (continuous_id.mul continuous_const).neg)).aestronglyMeasurable
    · intro q
      exact Eventually.of_forall fun y => by rw [norm_mul, norm_ePhase_a2, mul_one]; exact hgb q.1 y
    · exact Eventually.of_forall fun y =>
        (hg_c.comp (continuous_fst.prodMk continuous_const)).mul
          (continuous_ePhase_a2.comp (continuous_const.mul continuous_snd).neg)
  have hg₁_all_bd : ∀ v y, ‖g₁ v y‖ ≤ M₁ := fun v y => by
    by_cases h : 21 / 5 < v.1 ^ 2 + v.2 ^ 2 ∨ 2 < |y|
    · rw [hg₁_supp v y h, norm_zero]; exact hM₁
    · push Not at h
      have hv2 : v.2 ^ 2 < 6 := by nlinarith [sq_nonneg v.1]
      simpa [iteratedDeriv_zero] using ((hslice1 v.2 hv2).2.2 0 (by omega) v.1 (by linarith) y (abs_le.mp h.2)).1
  have hg₂_all_bd : ∀ v y, ‖g₂ v y‖ ≤ M₂ := fun v y => by
    by_cases h : 21 / 5 < v.1 ^ 2 + v.2 ^ 2 ∨ 2 < |y|
    · rw [hg₂_supp v y h, norm_zero]; exact hM₂
    · push Not at h
      have hv2 : v.2 ^ 2 < 6 := by nlinarith [sq_nonneg v.1]
      simpa [iteratedDeriv_zero] using ((hslice1 v.2 hv2).2.2 0 (by omega) v.1 (by linarith) y (abs_le.mp h.2)).2
  have hA_cont : Continuous (fun q : (ℝ × ℝ) × ℝ => A q.1 q.2) := by
    have h1 := hft_g_cont g₁ M₁ hM₁ hg₁_cont hg₁_supp hg₁_all_bd
    have h2 := hft_g_cont g₂ M₂ hM₂ hg₂_cont hg₂_supp hg₂_all_bd
    have hφ_c : Continuous (fun q : (ℝ × ℝ) × ℝ => fourier1_a2 (fun t => φ_L2 t) q.2) :=
      hφ_cd.continuous.comp continuous_snd
    exact (hφ_c.mul h1).mul (continuous_star.comp (hφ_c.mul h2))
  have hcap_cont : Continuous (capOmega_a2 D θ e₁ e₂) := by
    unfold capOmega_a2
    exact (((Real.continuous_sqrt.comp (continuous_const.sub
      (((continuous_fst.pow 2).add (continuous_snd.pow 2)).div_const _))).smul continuous_const).add
      ((continuous_fst.div_const _).smul continuous_const)).add
      ((continuous_snd.div_const _).smul continuous_const)
  have hpi_cont : Continuous (fun v : ℝ × ℝ => piProj (capOmega_a2 D θ e₁ e₂ v) (P₂ - P₁)) := by
    unfold piProj
    exact continuous_const.add ((innerSL ℝ (P₂ - P₁).1).continuous.comp hcap_cont)
  let Φ_tot : (ℝ × ℝ) × ℝ → ℂ := fun q => A q.1 q.2 * ePhase (q.2 * piProj (capOmega_a2 D θ e₁ e₂ q.1) (P₂ - P₁))
  have hΦ_cont : Continuous Φ_tot :=
    hA_cont.mul (continuous_ePhase_a2.comp (continuous_snd.mul (hpi_cont.comp continuous_fst)))
  have hΦ_supp_box : ∀ q : (ℝ × ℝ) × ℝ, q ∉ K_box ×ˢ I_rho → Φ_tot q = 0 := by
    intro q hq
    by_cases hv : 21 / 5 < q.1.1 ^ 2 + q.1.2 ^ 2
    · simp [Φ_tot, hA_supp_v q.1 q.2 hv]
    · push Not at hv
      have hq1_in : q.1 ∈ K_box := by
        have h1 : |q.1.1| ≤ 3 := by
          have : |q.1.1| ^ 2 ≤ 3 ^ 2 := by rw [sq_abs]; nlinarith [sq_nonneg q.1.2]
          nlinarith [abs_nonneg q.1.1]
        have h2 : |q.1.2| ≤ 3 := by
          have : |q.1.2| ^ 2 ≤ 3 ^ 2 := by rw [sq_abs]; nlinarith [sq_nonneg q.1.1]
          nlinarith [abs_nonneg q.1.2]
        exact ⟨abs_le.mp h1, abs_le.mp h2⟩
      have hq2_out : q.2 ∉ I_rho := fun h2 => hq ⟨hq1_in, h2⟩
      by_cases hA0 : A q.1 q.2 = 0
      · simp [Φ_tot, hA0]
      · exfalso
        have hhi := (hA_supp_rho q.1 q.2 hA0).2
        have hle := abs_le.mp hhi
        exact hq2_out ⟨by linarith, by linarith⟩
  have hΦ_int : Integrable Φ_tot (volume.prod volume) := by
    have hcomp : IsCompact (K_box ×ˢ I_rho) := (isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc
    have hcs : HasCompactSupport Φ_tot :=
      HasCompactSupport.of_support_subset_isCompact hcomp fun q hq => by
        by_contra hnot; exact hq (hΦ_supp_box q hnot)
    rw [← Measure.volume_eq_prod]
    exact hΦ_cont.integrable_of_hasCompactSupport hcs
  -- Chart coordinates of `Q := chartL D θ (P₂ - P₁)`
  let Q : Param 3 := chartL_a2 D θ (P₂ - P₁)
  let a' : ℝ := inner ℝ Q.1 θ
  let z₁' : ℝ := inner ℝ Q.1 e₁
  let z₂' : ℝ := inner ℝ Q.1 e₂
  let b' : ℝ := Q.2
  have hQ_norm_eq : ‖chartL_a2 D θ (P₁ - P₂)‖ = ‖Q‖ := by
    have hneg : chartL_a2 D θ (P₁ - P₂) = -Q := by
      dsimp only [Q, chartL_a2, orthProj, piProj]
      apply Prod.ext
      · simp only [Prod.fst_sub, inner_sub_left, smul_sub, sub_smul, mul_sub, Prod.fst_neg]; abel
      · simp only [Prod.fst_sub, Prod.snd_sub, inner_sub_left, Prod.snd_neg]; ring
    rw [hneg, norm_neg]
  have ha'_le : |a'| ≤ 2 := by
    have hneg : chartL_a2 D θ (P₁ - P₂) = -Q := by
      dsimp only [Q, chartL_a2, orthProj, piProj]
      apply Prod.ext
      · simp only [Prod.fst_sub, inner_sub_left, smul_sub, sub_smul, mul_sub, Prod.fst_neg]; abel
      · simp only [Prod.fst_sub, Prod.snd_sub, inner_sub_left, Prod.snd_neg]; ring
    rw [hneg] at ha'_bd
    simpa [a', inner_neg_left, abs_neg] using ha'_bd
  let R : ℝ := max |b'| (max |z₁'| |z₂'|)
  have hQ_le_R : ‖Q‖ ≤ 2 + 3 * R := by
    have hQ1 : ‖Q.1‖ ≤ |a'| + |z₁'| + |z₂'| := by
      have hf := hframe Q.1
      have h1 : ‖a' • θ‖ = |a'| := by rw [norm_smul, Real.norm_eq_abs, hθ, mul_one]
      have h2 : ‖z₁' • e₁‖ = |z₁'| := by rw [norm_smul, Real.norm_eq_abs, he1, mul_one]
      have h3 : ‖z₂' • e₂‖ = |z₂'| := by rw [norm_smul, Real.norm_eq_abs, he2, mul_one]
      calc ‖Q.1‖ = ‖a' • θ + z₁' • e₁ + z₂' • e₂‖ := by rw [← hf]
        _ ≤ ‖a' • θ + z₁' • e₁‖ + ‖z₂' • e₂‖ := norm_add_le _ _
        _ ≤ ‖a' • θ‖ + ‖z₁' • e₁‖ + ‖z₂' • e₂‖ := add_le_add (norm_add_le _ _) le_rfl
        _ = |a'| + |z₁'| + |z₂'| := by rw [h1, h2, h3]
    have hQ2 : ‖Q.2‖ = |b'| := Real.norm_eq_abs b'
    have hR1 : |b'| ≤ R := le_max_left _ _
    have hR2 : |z₁'| ≤ R := le_trans (le_max_left _ _) (le_max_right _ _)
    have hR3 : |z₂'| ≤ R := le_trans (le_max_right _ _) (le_max_right _ _)
    have hR_nn : 0 ≤ R := le_trans (abs_nonneg b') hR1
    exact max_le (by linarith [ha'_le]) (by rw [hQ2]; linarith)
  rw [hQ_norm_eq]
  -- Case split on `R < R₀` vs `R₀ ≤ R`
  by_cases hR_lt : R < R₀
  · -- Case 0: Trivial bound on `K_box × I_rho`
    have hbox_eq : (∫ v : ℝ × ℝ, ∫ ρ : ℝ, Φ_tot (v, ρ)) = ∫ v in K_box, ∫ ρ in I_rho, Φ_tot (v, ρ) := by
      rw [← integral_indicator (measurableSet_Icc.prod measurableSet_Icc)]
      refine integral_congr_ae (Eventually.of_forall fun v => ?_)
      rw [Set.indicator_apply]; split_ifs with hv
      · rw [← integral_indicator measurableSet_Icc]
        refine integral_congr_ae (Eventually.of_forall fun ρ => ?_)
        rw [Set.indicator_apply]; split_ifs with hρ
        · rfl
        · exact hΦ_supp_box (v, ρ) (fun h => hρ h.2)
      · dsimp only
        have hzero : (fun ρ : ℝ => Φ_tot (v, ρ)) = fun _ => 0 := funext fun ρ => hΦ_supp_box (v, ρ) (fun h => hv h.1)
        rw [hzero, integral_zero]
    change ‖∫ v : ℝ × ℝ, ∫ ρ : ℝ, Φ_tot (v, ρ)‖ ≤ _
    rw [hbox_eq]
    have hinner_bd : ∀ v ∈ K_box, ‖∫ ρ in I_rho, Φ_tot (v, ρ)‖ ≤ (2 * R_out + 2) * (16 * M_φ ^ 2 * M₁ * M₂) := by
      intro v _
      calc ‖∫ ρ in I_rho, Φ_tot (v, ρ)‖ ≤ ∫ ρ in I_rho, ‖Φ_tot (v, ρ)‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ _ρ in I_rho, (16 * M_φ ^ 2 * M₁ * M₂) := by
            refine setIntegral_mono_on ?_ (integrableOn_const hI_rho_fin) measurableSet_Icc fun ρ _ => ?_
            · exact (hΦ_cont.comp (continuous_const.prodMk continuous_id)).norm.continuousOn.integrableOn_Icc
            · dsimp only [Φ_tot]; rw [norm_mul, norm_ePhase_a2, mul_one]; exact hA_pt_bd v ρ
        _ = (2 * R_out + 2) * (16 * M_φ ^ 2 * M₁ * M₂) := by rw [setIntegral_const, smul_eq_mul, hI_rho_vol]
    have houter_bd : ‖∫ v in K_box, ∫ ρ in I_rho, Φ_tot (v, ρ)‖ ≤
        36 * (2 * R_out + 2) * (16 * M_φ ^ 2 * M₁ * M₂) := by
      calc ‖∫ v in K_box, ∫ ρ in I_rho, Φ_tot (v, ρ)‖ ≤ ∫ v in K_box, ‖∫ ρ in I_rho, Φ_tot (v, ρ)‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ _v in K_box, ((2 * R_out + 2) * (16 * M_φ ^ 2 * M₁ * M₂)) := by
            refine setIntegral_mono_on ?_ (integrableOn_const hK_box_fin) (measurableSet_Icc.prod measurableSet_Icc) hinner_bd
            have h1 : Integrable (fun v : ℝ × ℝ => ∫ ρ : ℝ, Φ_tot (v, ρ)) volume := hΦ_int.integral_prod_left
            have h2 : IntegrableOn (fun v : ℝ × ℝ => ∫ ρ in I_rho, Φ_tot (v, ρ)) K_box volume := by
              refine h1.integrableOn.congr_fun (fun v _ => ?_) (measurableSet_Icc.prod measurableSet_Icc)
              rw [← integral_indicator measurableSet_Icc]
              refine integral_congr_ae (Eventually.of_forall fun ρ => ?_)
              rw [Set.indicator_apply]; split_ifs with hρ
              · rfl
              · exact hΦ_supp_box (v, ρ) (fun h => hρ h.2)
            exact h2.norm
        _ = 36 * (2 * R_out + 2) * (16 * M_φ ^ 2 * M₁ * M₂) := by
            rw [setIntegral_const, smul_eq_mul, hK_box_vol]; ring
    have h1Q : 1 + ‖Q‖ ≤ 3 + 3 * R₀ := by linarith [hQ_le_R, hR_lt]
    have hpow : (1 + ‖Q‖) ^ 6 ≤ (3 + 3 * R₀) ^ 6 := pow_le_pow_left₀ (by linarith [norm_nonneg Q]) h1Q 6
    have hC0_le : C_0 ≤ C_osc := le_trans (le_max_left _ _) (le_max_right _ _)
    refine houter_bd.trans ?_
    rw [le_div_iff₀ (by positivity : 0 < (1 + ‖Q‖) ^ 6)]
    have hMφ_pos : 0 < M_φ := lt_of_lt_of_le zero_lt_one hM_φ
    have hRout_pos : 0 < R_out := lt_of_lt_of_le hr_in hR_out
    calc 36 * (2 * R_out + 2) * (16 * M_φ ^ 2 * M₁ * M₂) * (1 + ‖Q‖) ^ 6 ≤
          36 * (2 * R_out + 2) * (16 * M_φ ^ 2 * M₁ * M₂) * (3 + 3 * R₀) ^ 6 :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = C_0 * M₁ * M₂ := by dsimp only [C_0]; ring
      _ ≤ C_osc * M₁ * M₂ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC0_le hM₁) hM₂
  · push Not at hR_lt
    have hR200 : 200 ≤ R := le_trans (le_max_left _ _) hR_lt
    have h1Q_4R : 1 + ‖Q‖ ≤ 4 * R := by linarith [hQ_le_R, hR200]
    have hinv_R6 : 1 / R ^ 6 ≤ (4 ^ 6 : ℝ) / (1 + ‖Q‖) ^ 6 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : (1 + ‖Q‖) ^ 6 ≤ (4 * R) ^ 6 := pow_le_pow_left₀ (by linarith [norm_nonneg Q]) h1Q_4R 6
      rw [mul_pow] at this; linarith
    -- Helper: `C^6` bound for `v`-slices of `A` (`v₁` or `v₂`)
    have hA_v_slice_bd : ∀ (v₂ ρ : ℝ), v₂ ^ 2 ≤ 21 / 5 →
        (∀ s, s ^ 2 + v₂ ^ 2 < 6 → ContDiffAt ℝ (6 : WithTop ℕ∞) (fun t => A (t, v₂) ρ) s) ∧
        (∀ k ≤ 6, ∀ s, s ^ 2 + v₂ ^ 2 < 6 → ‖iteratedDeriv k (fun t => A (t, v₂) ρ) s‖ ≤ C_A_v * M₁ * M₂) := by
      intro v₂ ρ hv₂
      have hv₂_6 : v₂ ^ 2 < 6 := by linarith
      let U : Set ℝ := {s : ℝ | s ^ 2 + v₂ ^ 2 < 6}
      have hU : IsOpen U := isOpen_lt ((continuous_id.pow 2).add continuous_const) continuous_const
      have hft_slice : ∀ (g : (ℝ × ℝ) → ℝ → ℂ) (M : ℝ), 0 ≤ M →
          (∀ v y, (21 / 5 < v.1 ^ 2 + v.2 ^ 2 ∨ 2 < |y|) → g v y = 0) →
          (∀ s ∈ U, ∀ y ∈ Set.Icc (-2 : ℝ) 2, ContDiffAt ℝ (6 : WithTop ℕ∞) (fun t => g (t, v₂) y) s) →
          (∀ k ≤ 6, ContinuousOn (fun p : ℝ × ℝ => iteratedDeriv k (fun t => g (t, v₂) p.2) p.1) (U ×ˢ Set.Icc (-2 : ℝ) 2)) →
          (∀ k ≤ 6, ∀ s ∈ U, ∀ y ∈ Set.Icc (-2 : ℝ) 2, ‖iteratedDeriv k (fun t => g (t, v₂) y) s‖ ≤ M) →
          ∀ s ∈ U, ContDiffAt ℝ (6 : WithTop ℕ∞) (fun t => fourier1_a2 (g (t, v₂)) ρ) s ∧
            ∀ k ≤ 6, ‖iteratedDeriv k (fun t => fourier1_a2 (g (t, v₂)) ρ) s‖ ≤ 4 * M := by
        intro g M hM hgs hgcd hgcont hgbd s hs
        let F : ℝ → ℝ → ℂ := fun t y => g (t, v₂) y * ePhase (-(y * ρ))
        have hF_iter : ∀ (k : ℕ) (t y : ℝ), iteratedDeriv k (fun u => F u y) t =
            iteratedDeriv k (fun u => g (u, v₂) y) t * ePhase (-(y * ρ)) := fun k t y => by
          have hrew : (fun u => F u y) = fun u => ePhase (-(y * ρ)) * g (u, v₂) y := funext fun u => mul_comm _ _
          rw [hrew, iteratedDeriv_const_mul_field, mul_comm]
        have hres := hdiff_int hU hM 6 (F := F)
          (fun t _ y hy => by dsimp only [F]; rw [hgs (t, v₂) y (Or.inr hy), zero_mul])
          (fun t ht y hy => (hgcd t ht y hy).mul contDiffAt_const)
          (fun k hk => by
            have heq : (fun p : ℝ × ℝ => iteratedDeriv k (fun t => F t p.2) p.1) =
                fun p => iteratedDeriv k (fun t => g (t, v₂) p.2) p.1 * ePhase (-(p.2 * ρ)) :=
              funext fun p => hF_iter k p.1 p.2
            rw [heq]
            exact (hgcont k hk).mul (continuous_ePhase_a2.comp (continuous_snd.mul continuous_const).neg).continuousOn)
          (fun k hk t ht y hy => by
            rw [hF_iter k t y, norm_mul, norm_ePhase_a2, mul_one]; exact hgbd k hk t ht y hy)
        exact ⟨by simpa [F, fourier1_a2] using (hres 0 (by omega) s hs).1,
          fun k hk => by simpa [F, fourier1_a2] using (hres k hk s hs).2.2⟩
      have h1 := hft_slice g₁ M₁ hM₁ hg₁_supp (fun s hs y hy => ((hslice1 v₂ hv₂_6).1 s hs y hy).1)
        (fun k hk => ((hslice1 v₂ hv₂_6).2.1 k hk).1) (fun k hk s hs y hy => ((hslice1 v₂ hv₂_6).2.2 k hk s hs y hy).1)
      have h2 := hft_slice g₂ M₂ hM₂ hg₂_supp (fun s hs y hy => ((hslice1 v₂ hv₂_6).1 s hs y hy).2)
        (fun k hk => ((hslice1 v₂ hv₂_6).2.1 k hk).2) (fun k hk s hs y hy => ((hslice1 v₂ hv₂_6).2.2 k hk s hs y hy).2)
      have hφ0 : ‖fourier1_a2 (fun t => φ_L2 t) ρ‖ ≤ M_φ := by simpa [iteratedDeriv_zero] using hφ_bd 0 (by omega) ρ
      refine ⟨fun s hs => ?_, fun k hk s hs => ?_⟩
      · exact (contDiffAt_const.mul (h1 s hs).1).mul
          (Complex.conjCLE.toContinuousLinearMap.contDiff.contDiffAt.comp _ (contDiffAt_const.mul (h2 s hs).1))
      · have hcd1 : ContDiffAt ℝ (6 : WithTop ℕ∞) (fun t => fourier1_a2 (fun u => φ_L2 u) ρ * fourier1_a2 (g₁ (t, v₂)) ρ) s :=
          contDiffAt_const.mul (h1 s hs).1
        have hcd2 : ContDiffAt ℝ (6 : WithTop ℕ∞) (fun t => star (fourier1_a2 (fun u => φ_L2 u) ρ * fourier1_a2 (g₂ (t, v₂)) ρ)) s :=
          Complex.conjCLE.toContinuousLinearMap.contDiff.contDiffAt.comp _ (contDiffAt_const.mul (h2 s hs).1)
        have hbd1 : ∀ j ≤ 6, ‖iteratedDeriv j (fun t => fourier1_a2 (fun u => φ_L2 u) ρ * fourier1_a2 (g₁ (t, v₂)) ρ) s‖ ≤ (4 * M_φ) * M₁ := by
          intro j hj
          rw [iteratedDeriv_const_mul_field, norm_mul]
          calc ‖fourier1_a2 (fun u => φ_L2 u) ρ‖ * ‖iteratedDeriv j (fun t => fourier1_a2 (g₁ (t, v₂)) ρ) s‖ ≤
                M_φ * (4 * M₁) := mul_le_mul hφ0 ((h1 s hs).2 j hj) (norm_nonneg _) (by linarith)
            _ = (4 * M_φ) * M₁ := by ring
        have hbd2 : ∀ j ≤ 6, ‖iteratedDeriv j (fun t => star (fourier1_a2 (fun u => φ_L2 u) ρ * fourier1_a2 (g₂ (t, v₂)) ρ)) s‖ ≤ (4 * M_φ) * M₂ := by
          intro j hj
          rw [hstar_iter, norm_star, iteratedDeriv_const_mul_field, norm_mul]
          calc ‖fourier1_a2 (fun u => φ_L2 u) ρ‖ * ‖iteratedDeriv j (fun t => fourier1_a2 (g₂ (t, v₂)) ρ) s‖ ≤
                M_φ * (4 * M₂) := mul_le_mul hφ0 ((h2 s hs).2 j hj) (norm_nonneg _) (by linarith)
            _ = (4 * M_φ) * M₂ := by ring
        have hm := hmul_le6 (by positivity) (by positivity) hcd1 hcd2 hbd1 hbd2 k hk
        refine hm.trans (le_of_eq ?_); dsimp only [C_A_v]; ring
    -- Symmetric `v₂`-slice bound for `A`
    have hA_v2_slice_bd : ∀ (v₁ ρ : ℝ), v₁ ^ 2 ≤ 21 / 5 →
        (∀ s, v₁ ^ 2 + s ^ 2 < 6 → ContDiffAt ℝ (6 : WithTop ℕ∞) (fun t => A (v₁, t) ρ) s) ∧
        (∀ k ≤ 6, ∀ s, v₁ ^ 2 + s ^ 2 < 6 → ‖iteratedDeriv k (fun t => A (v₁, t) ρ) s‖ ≤ C_A_v * M₁ * M₂) := by
      intro v₁ ρ hv₁
      have hv₁_6 : v₁ ^ 2 < 6 := by linarith
      let U : Set ℝ := {s : ℝ | v₁ ^ 2 + s ^ 2 < 6}
      have hU : IsOpen U := isOpen_lt (continuous_const.add (continuous_id.pow 2)) continuous_const
      have hft_slice : ∀ (g : (ℝ × ℝ) → ℝ → ℂ) (M : ℝ), 0 ≤ M →
          (∀ v y, (21 / 5 < v.1 ^ 2 + v.2 ^ 2 ∨ 2 < |y|) → g v y = 0) →
          (∀ s ∈ U, ∀ y ∈ Set.Icc (-2 : ℝ) 2, ContDiffAt ℝ (6 : WithTop ℕ∞) (fun t => g (v₁, t) y) s) →
          (∀ k ≤ 6, ContinuousOn (fun p : ℝ × ℝ => iteratedDeriv k (fun t => g (v₁, t) p.2) p.1) (U ×ˢ Set.Icc (-2 : ℝ) 2)) →
          (∀ k ≤ 6, ∀ s ∈ U, ∀ y ∈ Set.Icc (-2 : ℝ) 2, ‖iteratedDeriv k (fun t => g (v₁, t) y) s‖ ≤ M) →
          ∀ s ∈ U, ContDiffAt ℝ (6 : WithTop ℕ∞) (fun t => fourier1_a2 (g (v₁, t)) ρ) s ∧
            ∀ k ≤ 6, ‖iteratedDeriv k (fun t => fourier1_a2 (g (v₁, t)) ρ) s‖ ≤ 4 * M := by
        intro g M hM hgs hgcd hgcont hgbd s hs
        let F : ℝ → ℝ → ℂ := fun t y => g (v₁, t) y * ePhase (-(y * ρ))
        have hF_iter : ∀ (k : ℕ) (t y : ℝ), iteratedDeriv k (fun u => F u y) t =
            iteratedDeriv k (fun u => g (v₁, u) y) t * ePhase (-(y * ρ)) := fun k t y => by
          have hrew : (fun u => F u y) = fun u => ePhase (-(y * ρ)) * g (v₁, u) y := funext fun u => mul_comm _ _
          rw [hrew, iteratedDeriv_const_mul_field, mul_comm]
        have hres := hdiff_int hU hM 6 (F := F)
          (fun t _ y hy => by dsimp only [F]; rw [hgs (v₁, t) y (Or.inr hy), zero_mul])
          (fun t ht y hy => (hgcd t ht y hy).mul contDiffAt_const)
          (fun k hk => by
            have heq : (fun p : ℝ × ℝ => iteratedDeriv k (fun t => F t p.2) p.1) =
                fun p => iteratedDeriv k (fun t => g (v₁, t) p.2) p.1 * ePhase (-(p.2 * ρ)) :=
              funext fun p => hF_iter k p.1 p.2
            rw [heq]
            exact (hgcont k hk).mul (continuous_ePhase_a2.comp (continuous_snd.mul continuous_const).neg).continuousOn)
          (fun k hk t ht y hy => by
            rw [hF_iter k t y, norm_mul, norm_ePhase_a2, mul_one]; exact hgbd k hk t ht y hy)
        exact ⟨by simpa [F, fourier1_a2] using (hres 0 (by omega) s hs).1,
          fun k hk => by simpa [F, fourier1_a2] using (hres k hk s hs).2.2⟩
      have h1 := hft_slice g₁ M₁ hM₁ hg₁_supp (fun s hs y hy => ((hslice2 v₁ hv₁_6).1 s hs y hy).1)
        (fun k hk => ((hslice2 v₁ hv₁_6).2.1 k hk).1) (fun k hk s hs y hy => ((hslice2 v₁ hv₁_6).2.2 k hk s hs y hy).1)
      have h2 := hft_slice g₂ M₂ hM₂ hg₂_supp (fun s hs y hy => ((hslice2 v₁ hv₁_6).1 s hs y hy).2)
        (fun k hk => ((hslice2 v₁ hv₁_6).2.1 k hk).2) (fun k hk s hs y hy => ((hslice2 v₁ hv₁_6).2.2 k hk s hs y hy).2)
      have hφ0 : ‖fourier1_a2 (fun t => φ_L2 t) ρ‖ ≤ M_φ := by simpa [iteratedDeriv_zero] using hφ_bd 0 (by omega) ρ
      refine ⟨fun s hs => ?_, fun k hk s hs => ?_⟩
      · exact (contDiffAt_const.mul (h1 s hs).1).mul
          (Complex.conjCLE.toContinuousLinearMap.contDiff.contDiffAt.comp _ (contDiffAt_const.mul (h2 s hs).1))
      · have hcd1 : ContDiffAt ℝ (6 : WithTop ℕ∞) (fun t => fourier1_a2 (fun u => φ_L2 u) ρ * fourier1_a2 (g₁ (v₁, t)) ρ) s :=
          contDiffAt_const.mul (h1 s hs).1
        have hcd2 : ContDiffAt ℝ (6 : WithTop ℕ∞) (fun t => star (fourier1_a2 (fun u => φ_L2 u) ρ * fourier1_a2 (g₂ (v₁, t)) ρ)) s :=
          Complex.conjCLE.toContinuousLinearMap.contDiff.contDiffAt.comp _ (contDiffAt_const.mul (h2 s hs).1)
        have hbd1 : ∀ j ≤ 6, ‖iteratedDeriv j (fun t => fourier1_a2 (fun u => φ_L2 u) ρ * fourier1_a2 (g₁ (v₁, t)) ρ) s‖ ≤ (4 * M_φ) * M₁ := by
          intro j hj
          rw [iteratedDeriv_const_mul_field, norm_mul]
          calc ‖fourier1_a2 (fun u => φ_L2 u) ρ‖ * ‖iteratedDeriv j (fun t => fourier1_a2 (g₁ (v₁, t)) ρ) s‖ ≤
                M_φ * (4 * M₁) := mul_le_mul hφ0 ((h1 s hs).2 j hj) (norm_nonneg _) (by linarith)
            _ = (4 * M_φ) * M₁ := by ring
        have hbd2 : ∀ j ≤ 6, ‖iteratedDeriv j (fun t => star (fourier1_a2 (fun u => φ_L2 u) ρ * fourier1_a2 (g₂ (v₁, t)) ρ)) s‖ ≤ (4 * M_φ) * M₂ := by
          intro j hj
          rw [hstar_iter, norm_star, iteratedDeriv_const_mul_field, norm_mul]
          calc ‖fourier1_a2 (fun u => φ_L2 u) ρ‖ * ‖iteratedDeriv j (fun t => fourier1_a2 (g₂ (v₁, t)) ρ) s‖ ≤
                M_φ * (4 * M₂) := mul_le_mul hφ0 ((h2 s hs).2 j hj) (norm_nonneg _) (by linarith)
            _ = (4 * M_φ) * M₂ := by ring
        have hm := hmul_le6 (by positivity) (by positivity) hcd1 hcd2 hbd1 hbd2 k hk
        refine hm.trans (le_of_eq ?_); dsimp only [C_A_v]; ring
    -- Split into Cases 1 (`|z₁'| ≥ R/10`), 2 (`|z₂'| ≥ R/10`), and 3 (`|b'| = R`)
    by_cases hz1 : R / 10 ≤ |z₁'|
    · -- Case 1: Swap `v` and `ρ`, integrate `v₁` first via `hosc_v`!
      change ‖∫ v : ℝ × ℝ, ∫ ρ : ℝ, Φ_tot (v, ρ)‖ ≤ _
      rw [integral_integral_swap hΦ_int]
      have hrho_box : (∫ ρ : ℝ, ∫ v : ℝ × ℝ, Φ_tot (v, ρ)) = ∫ ρ in I_rho, ∫ v₂ in Set.Icc (-3 : ℝ) 3, ∫ v₁ : ℝ, Φ_tot ((v₁, v₂), ρ) := by
        rw [← integral_indicator measurableSet_Icc]
        refine integral_congr_ae (Eventually.of_forall fun ρ => ?_)
        rw [Set.indicator_apply]; split_ifs with hρ
        · have hint_v : Integrable (fun v : ℝ × ℝ => Φ_tot (v, ρ)) volume := by
            have hcs : HasCompactSupport (fun v : ℝ × ℝ => Φ_tot (v, ρ)) :=
              HasCompactSupport.of_support_subset_isCompact (isCompact_Icc.prod isCompact_Icc) fun v hv => by
                by_contra hnot; exact hv (hΦ_supp_box (v, ρ) (fun h => hnot h.1))
            exact (hΦ_cont.comp (continuous_id.prodMk continuous_const)).integrable_of_hasCompactSupport hcs
          dsimp only
          rw [Measure.volume_eq_prod, integral_prod _ hint_v, integral_integral_swap (by rwa [← Measure.volume_eq_prod])]
          rw [← integral_indicator measurableSet_Icc]
          refine integral_congr_ae (Eventually.of_forall fun v₂ => ?_)
          rw [Set.indicator_apply]; split_ifs with hv₂
          · rfl
          · dsimp only
            have h0 : (fun v₁ : ℝ => Φ_tot ((v₁, v₂), ρ)) = fun _ => 0 :=
              funext fun v₁ => hΦ_supp_box ((v₁, v₂), ρ) (fun h => hv₂ h.1.2)
            rw [h0, integral_zero]
        · dsimp only
          have h0 : (fun v : ℝ × ℝ => Φ_tot (v, ρ)) = fun _ => 0 :=
            funext fun v => hΦ_supp_box (v, ρ) (fun h => hρ h.2)
          rw [h0, integral_zero]
      rw [hrho_box]
      have hinner_v1 : ∀ ρ ∈ I_rho, ∀ v₂ ∈ Set.Icc (-3 : ℝ) 3,
          ‖∫ v₁ : ℝ, Φ_tot ((v₁, v₂), ρ)‖ ≤ C_sl * (C_A_v * M₁ * M₂) / R ^ 6 := by
        intro ρ _ v₂ _
        by_cases hband : v₂ ^ 2 ≤ 21 / 5 ∧ r_in / 2 ≤ |ρ| ∧ |ρ| ≤ R_out + 1
        · rcases hband with ⟨hv₂, hρ_lo, hρ_hi⟩
          have hphase_eq : (∫ v₁ : ℝ, Φ_tot ((v₁, v₂), ρ)) =
              ∫ v₁ : ℝ, A (v₁, v₂) ρ * ePhase (ρ * ((b' + z₂' * v₂) + z₁' * v₁ - a' * kappaD_a2 D (v₁, v₂))) := by
            refine integral_congr_ae (Eventually.of_forall fun v₁ => ?_)
            by_cases hv : 21 / 5 < v₁ ^ 2 + v₂ ^ 2
            · simp [Φ_tot, hA_supp_v (v₁, v₂) ρ hv]
            · push Not at hv
              dsimp only [Φ_tot]
              rw [hpiProj_eq hD hθ he1 he2 hθ1 hθ2 h12 hframe (by linarith) (P₂ - P₁)]
              congr 2; dsimp only [b', z₁', z₂', a', Q]; ring
          rw [hphase_eq]
          exact hosc_v hD hv₂ hρ_lo hρ_hi ha'_le hR_lt hz1 (by dsimp only [C_A_v]; positivity)
            (fun s hs => hA_supp_v (s, v₂) ρ hs) (hA_v_slice_bd v₂ ρ hv₂).1 (hA_v_slice_bd v₂ ρ hv₂).2
        · have h0 : (fun v₁ : ℝ => Φ_tot ((v₁, v₂), ρ)) = fun _ => 0 := funext fun v₁ => by
            dsimp only [Φ_tot]
            by_cases hv₂ : 21 / 5 < v₂ ^ 2
            · rw [hA_supp_v (v₁, v₂) ρ (by nlinarith [sq_nonneg v₁]), zero_mul]
            · push Not at hv₂
              by_cases hA0 : A (v₁, v₂) ρ = 0
              · rw [hA0, zero_mul]
              · exfalso
                obtain ⟨hlo, hhi⟩ := hA_supp_rho (v₁, v₂) ρ hA0
                exact hband ⟨hv₂, by linarith, by linarith⟩
          rw [h0, integral_zero, norm_zero]
          have hR_pos : 0 < R := by linarith
          dsimp only [C_A_v]; positivity
      have hstep_v2 : ∀ ρ ∈ I_rho, ‖∫ v₂ in Set.Icc (-3 : ℝ) 3, ∫ v₁ : ℝ, Φ_tot ((v₁, v₂), ρ)‖ ≤
          6 * (C_sl * (C_A_v * M₁ * M₂) / R ^ 6) := by
        intro ρ hρ
        calc ‖∫ v₂ in Set.Icc (-3 : ℝ) 3, ∫ v₁ : ℝ, Φ_tot ((v₁, v₂), ρ)‖ ≤
              ∫ v₂ in Set.Icc (-3 : ℝ) 3, ‖∫ v₁ : ℝ, Φ_tot ((v₁, v₂), ρ)‖ := norm_integral_le_integral_norm _
          _ ≤ ∫ _v₂ in Set.Icc (-3 : ℝ) 3, (C_sl * (C_A_v * M₁ * M₂) / R ^ 6) := by
              refine setIntegral_mono_on ?_ (integrableOn_const hIcc3_fin) measurableSet_Icc (hinner_v1 ρ hρ)
              have hint_v : Integrable (fun v : ℝ × ℝ => Φ_tot (v, ρ)) volume := by
                have hcs : HasCompactSupport (fun v : ℝ × ℝ => Φ_tot (v, ρ)) :=
                  HasCompactSupport.of_support_subset_isCompact (isCompact_Icc.prod isCompact_Icc) fun v hv => by
                    by_contra hnot; exact hv (hΦ_supp_box (v, ρ) (fun h => hnot h.1))
                exact (hΦ_cont.comp (continuous_id.prodMk continuous_const)).integrable_of_hasCompactSupport hcs
              exact hint_v.integral_prod_right.norm.integrableOn
          _ = 6 * (C_sl * (C_A_v * M₁ * M₂) / R ^ 6) := by rw [setIntegral_const, smul_eq_mul, hIcc3_vol]
      have hstep_rho : ‖∫ ρ in I_rho, ∫ v₂ in Set.Icc (-3 : ℝ) 3, ∫ v₁ : ℝ, Φ_tot ((v₁, v₂), ρ)‖ ≤
          (2 * R_out + 2) * (6 * (C_sl * (C_A_v * M₁ * M₂) / R ^ 6)) := by
        calc ‖∫ ρ in I_rho, ∫ v₂ in Set.Icc (-3 : ℝ) 3, ∫ v₁ : ℝ, Φ_tot ((v₁, v₂), ρ)‖ ≤
              ∫ ρ in I_rho, ‖∫ v₂ in Set.Icc (-3 : ℝ) 3, ∫ v₁ : ℝ, Φ_tot ((v₁, v₂), ρ)‖ :=
            norm_integral_le_integral_norm _
          _ ≤ ∫ _ρ in I_rho, (6 * (C_sl * (C_A_v * M₁ * M₂) / R ^ 6)) := by
              refine setIntegral_mono_on ?_ (integrableOn_const hI_rho_fin) measurableSet_Icc hstep_v2
              have h1 : Integrable (fun ρ : ℝ => ∫ v : ℝ × ℝ, Φ_tot (v, ρ)) volume := hΦ_int.integral_prod_right
              have h2 : IntegrableOn (fun ρ : ℝ => ∫ v₂ in Set.Icc (-3 : ℝ) 3, ∫ v₁ : ℝ, Φ_tot ((v₁, v₂), ρ)) I_rho volume := by
                refine h1.integrableOn.congr_fun (fun ρ _ => ?_) measurableSet_Icc
                have hint_v : Integrable (fun v : ℝ × ℝ => Φ_tot (v, ρ)) volume := by
                  have hcs : HasCompactSupport (fun v : ℝ × ℝ => Φ_tot (v, ρ)) :=
                    HasCompactSupport.of_support_subset_isCompact (isCompact_Icc.prod isCompact_Icc) fun v hv => by
                      by_contra hnot; exact hv (hΦ_supp_box (v, ρ) (fun h => hnot h.1))
                  exact (hΦ_cont.comp (continuous_id.prodMk continuous_const)).integrable_of_hasCompactSupport hcs
                dsimp only
                rw [Measure.volume_eq_prod, integral_prod _ hint_v, integral_integral_swap (by rwa [← Measure.volume_eq_prod]),
                  ← integral_indicator measurableSet_Icc]
                refine integral_congr_ae (Eventually.of_forall fun v₂ => ?_)
                rw [Set.indicator_apply]; split_ifs with hv₂
                · rfl
                · dsimp only
                  have h0 : (fun v₁ : ℝ => Φ_tot ((v₁, v₂), ρ)) = fun _ => 0 :=
                    funext fun v₁ => hΦ_supp_box ((v₁, v₂), ρ) (fun h => hv₂ h.1.2)
                  rw [h0, integral_zero]
              exact h2.norm
          _ = (2 * R_out + 2) * (6 * (C_sl * (C_A_v * M₁ * M₂) / R ^ 6)) := by
              rw [setIntegral_const, smul_eq_mul, hI_rho_vol]
      refine hstep_rho.trans ?_
      have hC1_le : C_1 ≤ C_osc := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)
      have hRout_pos : 0 < R_out := lt_of_lt_of_le hr_in hR_out
      have hMφ_pos : 0 < M_φ := lt_of_lt_of_le zero_lt_one hM_φ
      calc (2 * R_out + 2) * (6 * (C_sl * (C_A_v * M₁ * M₂) / R ^ 6)) =
            ((2 * R_out + 2) * 6 * C_sl * C_A_v * M₁ * M₂) * (1 / R ^ 6) := by ring
        _ ≤ ((2 * R_out + 2) * 6 * C_sl * C_A_v * M₁ * M₂) * ((4 ^ 6 : ℝ) / (1 + ‖Q‖) ^ 6) :=
            mul_le_mul_of_nonneg_left hinv_R6 (by dsimp only [C_A_v]; positivity)
        _ = C_1 * M₁ * M₂ / (1 + ‖Q‖) ^ 6 := by dsimp only [C_1]; ring
        _ ≤ C_osc * M₁ * M₂ / (1 + ‖Q‖) ^ 6 :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC1_le hM₁) hM₂) (by positivity)
    · by_cases hz2 : R / 10 ≤ |z₂'|
      · -- Case 2: Swap `v` and `ρ`, integrate `v₂` first via `hosc_v`!
        change ‖∫ v : ℝ × ℝ, ∫ ρ : ℝ, Φ_tot (v, ρ)‖ ≤ _
        rw [integral_integral_swap hΦ_int]
        have hrho_box : (∫ ρ : ℝ, ∫ v : ℝ × ℝ, Φ_tot (v, ρ)) = ∫ ρ in I_rho, ∫ v₁ in Set.Icc (-3 : ℝ) 3, ∫ v₂ : ℝ, Φ_tot ((v₁, v₂), ρ) := by
          rw [← integral_indicator measurableSet_Icc]
          refine integral_congr_ae (Eventually.of_forall fun ρ => ?_)
          rw [Set.indicator_apply]; split_ifs with hρ
          · have hint_v : Integrable (fun v : ℝ × ℝ => Φ_tot (v, ρ)) volume := by
              have hcs : HasCompactSupport (fun v : ℝ × ℝ => Φ_tot (v, ρ)) :=
                HasCompactSupport.of_support_subset_isCompact (isCompact_Icc.prod isCompact_Icc) fun v hv => by
                  by_contra hnot; exact hv (hΦ_supp_box (v, ρ) (fun h => hnot h.1))
              exact (hΦ_cont.comp (continuous_id.prodMk continuous_const)).integrable_of_hasCompactSupport hcs
            dsimp only
            rw [Measure.volume_eq_prod, integral_prod _ hint_v, ← integral_indicator measurableSet_Icc]
            refine integral_congr_ae (Eventually.of_forall fun v₁ => ?_)
            rw [Set.indicator_apply]; split_ifs with hv₁
            · rfl
            · dsimp only
              have h0 : (fun v₂ : ℝ => Φ_tot ((v₁, v₂), ρ)) = fun _ => 0 :=
                funext fun v₂ => hΦ_supp_box ((v₁, v₂), ρ) (fun h => hv₁ h.1.1)
              rw [h0, integral_zero]
          · dsimp only
            have h0 : (fun v : ℝ × ℝ => Φ_tot (v, ρ)) = fun _ => 0 :=
              funext fun v => hΦ_supp_box (v, ρ) (fun h => hρ h.2)
            rw [h0, integral_zero]
        rw [hrho_box]
        have hinner_v2 : ∀ ρ ∈ I_rho, ∀ v₁ ∈ Set.Icc (-3 : ℝ) 3,
            ‖∫ v₂ : ℝ, Φ_tot ((v₁, v₂), ρ)‖ ≤ C_sl * (C_A_v * M₁ * M₂) / R ^ 6 := by
          intro ρ _ v₁ _
          by_cases hband : v₁ ^ 2 ≤ 21 / 5 ∧ r_in / 2 ≤ |ρ| ∧ |ρ| ≤ R_out + 1
          · rcases hband with ⟨hv₁, hρ_lo, hρ_hi⟩
            have hphase_eq : (∫ v₂ : ℝ, Φ_tot ((v₁, v₂), ρ)) =
                ∫ v₂ : ℝ, A (v₁, v₂) ρ * ePhase (ρ * ((b' + z₁' * v₁) + z₂' * v₂ - a' * kappaD_a2 D (v₂, v₁))) := by
              refine integral_congr_ae (Eventually.of_forall fun v₂ => ?_)
              by_cases hv : 21 / 5 < v₁ ^ 2 + v₂ ^ 2
              · simp [Φ_tot, hA_supp_v (v₁, v₂) ρ hv]
              · push Not at hv
                dsimp only [Φ_tot]
                rw [hpiProj_eq hD hθ he1 he2 hθ1 hθ2 h12 hframe (by linarith) (P₂ - P₁)]
                have hkap_sym : kappaD_a2 D (v₁, v₂) = kappaD_a2 D (v₂, v₁) := by
                  unfold kappaD_a2; congr 1 <;> [ring; (congr 2; congr 1; congr 1; ring)]
                rw [hkap_sym]; congr 2; dsimp only [b', z₁', z₂', a', Q]; ring
            rw [hphase_eq]
            exact hosc_v hD hv₁ hρ_lo hρ_hi ha'_le hR_lt hz2 (by dsimp only [C_A_v]; positivity)
              (fun s hs => hA_supp_v (v₁, s) ρ (by linarith))
              (fun s hs => (hA_v2_slice_bd v₁ ρ hv₁).1 s (by linarith))
              (fun k hk s hs => (hA_v2_slice_bd v₁ ρ hv₁).2 k hk s (by linarith))
          · have h0 : (fun v₂ : ℝ => Φ_tot ((v₁, v₂), ρ)) = fun _ => 0 := funext fun v₂ => by
              dsimp only [Φ_tot]
              by_cases hv₁ : 21 / 5 < v₁ ^ 2
              · rw [hA_supp_v (v₁, v₂) ρ (by nlinarith [sq_nonneg v₂]), zero_mul]
              · push Not at hv₁
                by_cases hA0 : A (v₁, v₂) ρ = 0
                · rw [hA0, zero_mul]
                · exfalso
                  obtain ⟨hlo, hhi⟩ := hA_supp_rho (v₁, v₂) ρ hA0
                  exact hband ⟨hv₁, by linarith, by linarith⟩
            rw [h0, integral_zero, norm_zero]
            have hR_pos : 0 < R := by linarith
            dsimp only [C_A_v]; positivity
        have hstep_v1 : ∀ ρ ∈ I_rho, ‖∫ v₁ in Set.Icc (-3 : ℝ) 3, ∫ v₂ : ℝ, Φ_tot ((v₁, v₂), ρ)‖ ≤
            6 * (C_sl * (C_A_v * M₁ * M₂) / R ^ 6) := by
          intro ρ hρ
          calc ‖∫ v₁ in Set.Icc (-3 : ℝ) 3, ∫ v₂ : ℝ, Φ_tot ((v₁, v₂), ρ)‖ ≤
                ∫ v₁ in Set.Icc (-3 : ℝ) 3, ‖∫ v₂ : ℝ, Φ_tot ((v₁, v₂), ρ)‖ := norm_integral_le_integral_norm _
            _ ≤ ∫ _v₁ in Set.Icc (-3 : ℝ) 3, (C_sl * (C_A_v * M₁ * M₂) / R ^ 6) := by
                refine setIntegral_mono_on ?_ (integrableOn_const hIcc3_fin) measurableSet_Icc (hinner_v2 ρ hρ)
                have hint_v : Integrable (fun v : ℝ × ℝ => Φ_tot (v, ρ)) volume := by
                  have hcs : HasCompactSupport (fun v : ℝ × ℝ => Φ_tot (v, ρ)) :=
                    HasCompactSupport.of_support_subset_isCompact (isCompact_Icc.prod isCompact_Icc) fun v hv => by
                      by_contra hnot; exact hv (hΦ_supp_box (v, ρ) (fun h => hnot h.1))
                  exact (hΦ_cont.comp (continuous_id.prodMk continuous_const)).integrable_of_hasCompactSupport hcs
                exact hint_v.integral_prod_left.norm.integrableOn
            _ = 6 * (C_sl * (C_A_v * M₁ * M₂) / R ^ 6) := by rw [setIntegral_const, smul_eq_mul, hIcc3_vol]
        have hstep_rho : ‖∫ ρ in I_rho, ∫ v₁ in Set.Icc (-3 : ℝ) 3, ∫ v₂ : ℝ, Φ_tot ((v₁, v₂), ρ)‖ ≤
            (2 * R_out + 2) * (6 * (C_sl * (C_A_v * M₁ * M₂) / R ^ 6)) := by
          calc ‖∫ ρ in I_rho, ∫ v₁ in Set.Icc (-3 : ℝ) 3, ∫ v₂ : ℝ, Φ_tot ((v₁, v₂), ρ)‖ ≤
                ∫ ρ in I_rho, ‖∫ v₁ in Set.Icc (-3 : ℝ) 3, ∫ v₂ : ℝ, Φ_tot ((v₁, v₂), ρ)‖ :=
              norm_integral_le_integral_norm _
            _ ≤ ∫ _ρ in I_rho, (6 * (C_sl * (C_A_v * M₁ * M₂) / R ^ 6)) := by
                refine setIntegral_mono_on ?_ (integrableOn_const hI_rho_fin) measurableSet_Icc hstep_v1
                have h1 : Integrable (fun ρ : ℝ => ∫ v : ℝ × ℝ, Φ_tot (v, ρ)) volume := hΦ_int.integral_prod_right
                have h2 : IntegrableOn (fun ρ : ℝ => ∫ v₁ in Set.Icc (-3 : ℝ) 3, ∫ v₂ : ℝ, Φ_tot ((v₁, v₂), ρ)) I_rho volume := by
                  refine h1.integrableOn.congr_fun (fun ρ _ => ?_) measurableSet_Icc
                  have hint_v : Integrable (fun v : ℝ × ℝ => Φ_tot (v, ρ)) volume := by
                    have hcs : HasCompactSupport (fun v : ℝ × ℝ => Φ_tot (v, ρ)) :=
                      HasCompactSupport.of_support_subset_isCompact (isCompact_Icc.prod isCompact_Icc) fun v hv => by
                        by_contra hnot; exact hv (hΦ_supp_box (v, ρ) (fun h => hnot h.1))
                    exact (hΦ_cont.comp (continuous_id.prodMk continuous_const)).integrable_of_hasCompactSupport hcs
                  dsimp only
                  rw [Measure.volume_eq_prod, integral_prod _ hint_v, ← integral_indicator measurableSet_Icc]
                  refine integral_congr_ae (Eventually.of_forall fun v₁ => ?_)
                  rw [Set.indicator_apply]; split_ifs with hv₁
                  · rfl
                  · dsimp only
                    have h0 : (fun v₂ : ℝ => Φ_tot ((v₁, v₂), ρ)) = fun _ => 0 :=
                      funext fun v₂ => hΦ_supp_box ((v₁, v₂), ρ) (fun h => hv₁ h.1.1)
                    rw [h0, integral_zero]
                exact h2.norm
            _ = (2 * R_out + 2) * (6 * (C_sl * (C_A_v * M₁ * M₂) / R ^ 6)) := by
                rw [setIntegral_const, smul_eq_mul, hI_rho_vol]
        refine hstep_rho.trans ?_
        have hC1_le : C_1 ≤ C_osc := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)
        have hRout_pos : 0 < R_out := lt_of_lt_of_le hr_in hR_out
        have hMφ_pos : 0 < M_φ := lt_of_lt_of_le zero_lt_one hM_φ
        calc (2 * R_out + 2) * (6 * (C_sl * (C_A_v * M₁ * M₂) / R ^ 6)) =
              ((2 * R_out + 2) * 6 * C_sl * C_A_v * M₁ * M₂) * (1 / R ^ 6) := by ring
          _ ≤ ((2 * R_out + 2) * 6 * C_sl * C_A_v * M₁ * M₂) * ((4 ^ 6 : ℝ) / (1 + ‖Q‖) ^ 6) :=
              mul_le_mul_of_nonneg_left hinv_R6 (by dsimp only [C_A_v]; positivity)
          _ = C_1 * M₁ * M₂ / (1 + ‖Q‖) ^ 6 := by dsimp only [C_1]; ring
          _ ≤ C_osc * M₁ * M₂ / (1 + ‖Q‖) ^ 6 :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC1_le hM₁) hM₂) (by positivity)
      · -- Case 3: `|z₁'| < R/10`, `|z₂'| < R/10`, so `|b'| = R`; integrate in `ρ` via `hosc_rho`!
        push Not at hz1 hz2
        have hb'_eq : |b'| = R := by
          dsimp only [R]
          have hmax_lt : max |z₁'| |z₂'| < R := max_lt (by linarith) (by linarith)
          exact le_antisymm (le_max_left _ _) (by
            by_contra hlt; push Not at hlt
            have : max |b'| (max |z₁'| |z₂'|) < R := max_lt hlt hmax_lt
            exact lt_irrefl R this)
        change ‖∫ v : ℝ × ℝ, ∫ ρ : ℝ, Φ_tot (v, ρ)‖ ≤ _
        have hv_box : (∫ v : ℝ × ℝ, ∫ ρ : ℝ, Φ_tot (v, ρ)) = ∫ v in K_box, ∫ ρ : ℝ, Φ_tot (v, ρ) := by
          rw [← integral_indicator (measurableSet_Icc.prod measurableSet_Icc)]
          refine integral_congr_ae (Eventually.of_forall fun v => ?_)
          rw [Set.indicator_apply]; split_ifs with hv
          · rfl
          · dsimp only
            have h0 : (fun ρ : ℝ => Φ_tot (v, ρ)) = fun _ => 0 :=
              funext fun ρ => hΦ_supp_box (v, ρ) (fun h => hv h.1)
            rw [h0, integral_zero]
        rw [hv_box]
        have hinner_rho : ∀ v ∈ K_box, ‖∫ ρ : ℝ, Φ_tot (v, ρ)‖ ≤ C_rho * (C_A_rho * M₁ * M₂) / R ^ 6 := by
          intro v _
          by_cases hv : 21 / 5 < v.1 ^ 2 + v.2 ^ 2
          · have h0 : (fun ρ : ℝ => Φ_tot (v, ρ)) = fun _ => 0 := funext fun ρ => by simp [Φ_tot, hA_supp_v v ρ hv]
            rw [h0, integral_zero, norm_zero]
            have hR_pos : 0 < R := by linarith
            dsimp only [C_A_rho, K_rho]; positivity
          · push Not at hv
            have hphase_lo : R / 5 ≤ |piProj (capOmega_a2 D θ e₁ e₂ v) (P₂ - P₁)| := by
              rw [hpiProj_eq hD hθ he1 he2 hθ1 hθ2 h12 hframe (by linarith) (P₂ - P₁)]
              have hv1 : |v.1| ≤ 3 := by
                have : |v.1| ^ 2 ≤ 3 ^ 2 := by rw [sq_abs]; nlinarith [sq_nonneg v.2]
                nlinarith [abs_nonneg v.1]
              have hv2 : |v.2| ≤ 3 := by
                have : |v.2| ^ 2 ≤ 3 ^ 2 := by rw [sq_abs]; nlinarith [sq_nonneg v.1]
                nlinarith [abs_nonneg v.2]
              have hkap_le : |kappaD_a2 D v| ≤ 5 := by
                unfold kappaD_a2
                have hden : (1 : ℝ) ≤ 1 + Real.sqrt (1 - (v.1 ^ 2 + v.2 ^ 2) / D ^ 2) := by
                  linarith [Real.sqrt_nonneg (1 - (v.1 ^ 2 + v.2 ^ 2) / D ^ 2)]
                rw [abs_div, abs_of_nonneg (by positivity), abs_of_pos (by linarith)]
                exact (div_le_self (by positivity) hden).trans (by linarith)
              have hrem : |v.1 * z₁' + v.2 * z₂' - a' * kappaD_a2 D v| ≤ (6 / 10) * R + 10 := by
                have h1 : |v.1 * z₁'| ≤ (3 / 10) * R := by rw [abs_mul]; nlinarith [abs_nonneg v.1, abs_nonneg z₁']
                have h2 : |v.2 * z₂'| ≤ (3 / 10) * R := by rw [abs_mul]; nlinarith [abs_nonneg v.2, abs_nonneg z₂']
                have h3 : |a' * kappaD_a2 D v| ≤ 10 := by rw [abs_mul]; nlinarith [abs_nonneg a', abs_nonneg (kappaD_a2 D v)]
                calc |v.1 * z₁' + v.2 * z₂' - a' * kappaD_a2 D v| ≤
                      |v.1 * z₁' + v.2 * z₂'| + |a' * kappaD_a2 D v| := abs_sub _ _
                  _ ≤ |v.1 * z₁'| + |v.2 * z₂'| + |a' * kappaD_a2 D v| := add_le_add (abs_add_le _ _) le_rfl
                  _ ≤ (6 / 10) * R + 10 := by linarith
              have htri := abs_sub_abs_le_abs_sub b' (-(v.1 * z₁' + v.2 * z₂' - a' * kappaD_a2 D v))
              rw [abs_neg, sub_neg_eq_add] at htri
              change R / 5 ≤ |b' + v.1 * z₁' + v.2 * z₂' - a' * kappaD_a2 D v|
              have heq : b' + v.1 * z₁' + v.2 * z₂' - a' * kappaD_a2 D v =
                  b' + (v.1 * z₁' + v.2 * z₂' - a' * kappaD_a2 D v) := by ring
              rw [heq]; linarith
            -- `C^6` bound for `ρ ↦ fourier1_a2 (g_j v) ρ` via `hdiff_int` on `U = Set.univ`!
            have hft_rho_bd : ∀ (g : (ℝ × ℝ) → ℝ → ℂ) (M : ℝ), 0 ≤ M →
                Continuous (fun p : (ℝ × ℝ) × ℝ => g p.1 p.2) →
                (∀ y, 2 < |y| → g v y = 0) →
                (∀ y, ‖g v y‖ ≤ M) →
                ContDiff ℝ (6 : WithTop ℕ∞) (fun ρ => fourier1_a2 (g v) ρ) ∧
                ∀ k ≤ 6, ∀ ρ : ℝ, ‖iteratedDeriv k (fun r => fourier1_a2 (g v) r) ρ‖ ≤ 4 * K_rho * M := by
              intro g M hM hg_c hgs hgb
              let F : ℝ → ℝ → ℂ := fun r y => g v y * ePhase (-(y * r))
              have hF_iter : ∀ (k : ℕ) (r y : ℝ), iteratedDeriv k (fun u => F u y) r =
                  g v y * (-(2 * (Real.pi : ℂ) * Complex.I * (y : ℂ))) ^ k * ePhase (-(y * r)) := fun k r y => by
                dsimp only [F]; rw [iteratedDeriv_const_mul_field, iteratedDeriv_ePhase_neg_mul]; ring
              have hres := hdiff_int isOpen_univ (F := F) (M := K_rho * M) (by dsimp only [K_rho]; positivity) 6
                (fun _ _ y hy => by dsimp only [F]; rw [hgs y hy, zero_mul])
                (fun r _ y _ => (contDiff_const.mul (Complex.contDiff_exp.comp
                  (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id).neg)))).contDiffAt)
                (fun k _ => by
                  have heq : (fun p : ℝ × ℝ => iteratedDeriv k (fun t => F t p.2) p.1) =
                      fun p => g v p.2 * (-(2 * (Real.pi : ℂ) * Complex.I * (p.2 : ℂ))) ^ k * ePhase (-(p.2 * p.1)) :=
                    funext fun p => hF_iter k p.1 p.2
                  rw [heq]
                  exact (((hg_c.comp (continuous_const.prodMk continuous_snd)).mul
                    ((continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd)).neg.pow k)).mul
                    (continuous_ePhase_a2.comp (continuous_snd.mul continuous_fst).neg)).continuousOn)
                (fun k hk r _ y hy => by
                  rw [hF_iter k r y, norm_mul, norm_mul, norm_ePhase_a2, mul_one, norm_pow, norm_neg,
                    norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
                    Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
                  have hy2 : |y| ≤ 2 := abs_le.mpr hy
                  have h4pi : (2 * Real.pi * |y|) ^ k ≤ K_rho := by
                    dsimp only [K_rho]
                    have h1 : 2 * Real.pi * |y| ≤ 4 * Real.pi := by nlinarith [Real.pi_pos]
                    have h2 : (2 * Real.pi * |y|) ^ k ≤ (4 * Real.pi) ^ k :=
                      pow_le_pow_left₀ (by positivity) h1 k
                    have h3 : (4 * Real.pi) ^ k ≤ (4 * Real.pi) ^ 6 :=
                      pow_le_pow_right₀ (by linarith [Real.two_le_pi]) hk
                    exact h2.trans h3
                  calc ‖g v y‖ * (2 * Real.pi * |y|) ^ k ≤ M * K_rho :=
                        mul_le_mul (hgb y) h4pi (by positivity) hM
                    _ = K_rho * M := mul_comm _ _)
              refine ⟨contDiff_iff_contDiffAt.mpr fun ρ => by simpa [F, fourier1_a2] using (hres 0 (by omega) ρ trivial).1,
                fun k hk ρ => by
                  have h := (hres k hk ρ trivial).2.2
                  change ‖iteratedDeriv k (fun r => fourier1_a2 (g v) r) ρ‖ ≤ 4 * (K_rho * M) at h
                  linarith⟩
            have h1 := hft_rho_bd g₁ M₁ hM₁ hg₁_cont (fun y hy => hg₁_supp v y (Or.inr hy)) (hg₁_all_bd v)
            have h2 := hft_rho_bd g₂ M₂ hM₂ hg₂_cont (fun y hy => hg₂_supp v y (Or.inr hy)) (hg₂_all_bd v)
            have hcd_u1 : ContDiff ℝ (6 : WithTop ℕ∞) (fun ρ => fourier1_a2 (fun t => φ_L2 t) ρ * fourier1_a2 (g₁ v) ρ) :=
              (hφ_cd.of_le (by simp)).mul h1.1
            have hcd_u2 : ContDiff ℝ (6 : WithTop ℕ∞) (fun ρ => star (fourier1_a2 (fun t => φ_L2 t) ρ * fourier1_a2 (g₂ v) ρ)) :=
              Complex.conjCLE.toContinuousLinearMap.contDiff.comp ((hφ_cd.of_le (by simp)).mul h2.1)
            have hbd_u1 : ∀ k ≤ 6, ∀ ρ : ℝ,
                ‖iteratedDeriv k (fun r => fourier1_a2 (fun t => φ_L2 t) r * fourier1_a2 (g₁ v) r) ρ‖ ≤
                  64 * M_φ * (4 * K_rho) * M₁ := fun k hk ρ => by
              have hm := hmul_le6 (by linarith) (by dsimp only [K_rho]; positivity)
                ((hφ_cd.of_le (by simp)).contDiffAt) h1.1.contDiffAt (fun j hj => hφ_bd j hj ρ) (fun j hj => h1.2 j hj ρ) k hk
              refine hm.trans (le_of_eq ?_); ring
            have hbd_u2 : ∀ k ≤ 6, ∀ ρ : ℝ,
                ‖iteratedDeriv k (fun r => star (fourier1_a2 (fun t => φ_L2 t) r * fourier1_a2 (g₂ v) r)) ρ‖ ≤
                  64 * M_φ * (4 * K_rho) * M₂ := fun k hk ρ => by
              rw [hstar_iter, norm_star]
              have hm := hmul_le6 (by linarith) (by dsimp only [K_rho]; positivity)
                ((hφ_cd.of_le (by simp)).contDiffAt) h2.1.contDiffAt (fun j hj => hφ_bd j hj ρ) (fun j hj => h2.2 j hj ρ) k hk
              refine hm.trans (le_of_eq ?_); ring
            have hA_rho_bd : ∀ k ≤ 6, ∀ ρ : ℝ, ‖iteratedDeriv k (fun r => A v r) ρ‖ ≤ C_A_rho * M₁ * M₂ :=
              fun k hk ρ => by
                have hm := hmul_le6 (by dsimp only [K_rho]; positivity) (by dsimp only [K_rho]; positivity)
                  hcd_u1.contDiffAt hcd_u2.contDiffAt (fun j hj => hbd_u1 j hj ρ) (fun j hj => hbd_u2 j hj ρ) k hk
                refine hm.trans (le_of_eq ?_); dsimp only [C_A_rho]; ring
            exact hosc_rho hR200 hphase_lo (by dsimp only [C_A_rho, K_rho]; positivity)
              (hA_supp_rho v) (hcd_u1.mul hcd_u2) hA_rho_bd
        have houter_v : ‖∫ v in K_box, ∫ ρ : ℝ, Φ_tot (v, ρ)‖ ≤ 36 * (C_rho * (C_A_rho * M₁ * M₂) / R ^ 6) := by
          calc ‖∫ v in K_box, ∫ ρ : ℝ, Φ_tot (v, ρ)‖ ≤ ∫ v in K_box, ‖∫ ρ : ℝ, Φ_tot (v, ρ)‖ :=
                norm_integral_le_integral_norm _
            _ ≤ ∫ _v in K_box, (C_rho * (C_A_rho * M₁ * M₂) / R ^ 6) :=
                setIntegral_mono_on hΦ_int.integral_prod_left.norm.integrableOn (integrableOn_const hK_box_fin)
                  (measurableSet_Icc.prod measurableSet_Icc) hinner_rho
            _ = 36 * (C_rho * (C_A_rho * M₁ * M₂) / R ^ 6) := by rw [setIntegral_const, smul_eq_mul, hK_box_vol]
        refine houter_v.trans ?_
        have hC3_le : C_3 ≤ C_osc := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)
        calc 36 * (C_rho * (C_A_rho * M₁ * M₂) / R ^ 6) =
              (36 * C_rho * C_A_rho * M₁ * M₂) * (1 / R ^ 6) := by ring
          _ ≤ (36 * C_rho * C_A_rho * M₁ * M₂) * ((4 ^ 6 : ℝ) / (1 + ‖Q‖) ^ 6) :=
              mul_le_mul_of_nonneg_left hinv_R6 (by dsimp only [C_A_rho, K_rho]; positivity)
          _ = C_3 * M₁ * M₂ / (1 + ‖Q‖) ^ 6 := by dsimp only [C_3]; ring
          _ ≤ C_osc * M₁ * M₂ / (1 + ‖Q‖) ^ 6 :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC3_le hM₁) hM₂) (by positivity)


end S3Asm2

end

end ZeroLossLocalSmoothing.Proofs
