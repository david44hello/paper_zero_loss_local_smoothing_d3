-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ZeroLossLocalSmoothing.Proofs.Wave2Interfaces
public import ZeroLossLocalSmoothing.Proofs.LocalIteration
public import ZeroLossLocalSmoothing.Proofs.Matching3D
public import ZeroLossLocalSmoothing.Proofs.WideContact3D
public import ZeroLossLocalSmoothing.Proofs.StationaryPhase
public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
public import Mathlib.MeasureTheory.Function.LpSeminorm.ChebyshevMarkov
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

@[expose] public section

open Finset MeasureTheory Set Classical
open scoped ENNReal ContDiff RealInnerProductSpace FourierTransform

namespace ZeroLossLocalSmoothing.Proofs.Assembly3DProp63L1

noncomputable section

/-! ### Minimal copied definitions from `Assembly3D.lean` for fast standalone compilation -/

private lemma ePhase_norm (t : ℝ) : ‖ePhase t‖ = 1 := by
  rw [ePhase]
  have hre : (2 * Real.pi * Complex.I * (t : ℂ)).re = 0 := by simp [Complex.mul_re]
  rw [Complex.norm_exp, hre, Real.exp_zero]

private lemma ePhase_add (a b : ℝ) : ePhase (a + b) = ePhase a * ePhase b := by
  simp only [ePhase, Complex.ofReal_add, mul_add, Complex.exp_add]

private lemma ePhase_zero : ePhase 0 = 1 := by
  simp [ePhase]

def polarDensity (P : Param 3) (h : ℝ → Space 3 → ℂ)
    (p : Metric.sphere (0 : Space 3) 1 × ℝ) : ℂ :=
  ((P.2 : ℝ) : ℂ) * ePhase (-(p.2 * piProj (p.1 : Space 3) P)) * h p.2 (p.1 : Space 3)

def polarToFreq (g : Metric.sphere (0 : Space 3) 1 × ℝ → ℂ) (ξ : Space 3) : ℂ :=
  if hξ : ‖ξ‖ = 0 then 0
  else ((‖ξ‖ : ℂ)⁻¹) *
    g (⟨‖ξ‖⁻¹ • ξ, by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm,
          inv_mul_cancel₀ hξ]⟩, ‖ξ‖)

def polarInvFourier (g : Metric.sphere (0 : Space 3) 1 × ℝ → ℂ) (x : Space 3) : ℂ :=
  invFourierTransform (polarToFreq g) x

lemma exists_orthonormal_frame_3d_basic (ν : Space 3) (hν : ‖ν‖ = 1) :
    ∃ e₁ e₂ : Space 3,
      ‖e₁‖ = 1 ∧ ‖e₂‖ = 1 ∧
      inner ℝ e₁ e₂ = 0 ∧ inner ℝ e₁ ν = 0 ∧ inner ℝ e₂ ν = 0 := by
  have hν_sq : ν 0 ^ 2 + ν 1 ^ 2 + ν 2 ^ 2 = 1 := by
    have h := congr_arg (fun t : ℝ => t ^ 2) hν
    rw [one_pow, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h
    simpa [Real.norm_eq_abs, sq_abs] using h
  have he₁_ex : ∃ e₁ : Space 3, ‖e₁‖ = 1 ∧ inner ℝ e₁ ν = 0 := by
    by_cases h01 : (1 / 2 : ℝ) ≤ ν 0 ^ 2 + ν 1 ^ 2
    · let u : Space 3 := (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![ν 1, -ν 0, 0]
      have hu_sq : ‖u‖ ^ 2 = ν 0 ^ 2 + ν 1 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
        simp [u, Real.norm_eq_abs, sq_abs]; ring
      have hu_pos : 0 < ‖u‖ := by nlinarith [norm_nonneg u]
      refine ⟨‖u‖⁻¹ • u, ?_, ?_⟩
      · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hu_pos), inv_mul_cancel₀ hu_pos.ne']
      · rw [real_inner_smul_left]
        have huν : inner ℝ u ν = 0 := by
          rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
          simp [u]; ring
        rw [huν, mul_zero]
    · push Not at h01
      have h12 : (1 / 2 : ℝ) ≤ ν 1 ^ 2 + ν 2 ^ 2 := by nlinarith [sq_nonneg (ν 1)]
      let u : Space 3 := (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![0, ν 2, -ν 1]
      have hu_sq : ‖u‖ ^ 2 = ν 1 ^ 2 + ν 2 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
        simp [u, Real.norm_eq_abs, sq_abs]; ring
      have hu_pos : 0 < ‖u‖ := by nlinarith [norm_nonneg u]
      refine ⟨‖u‖⁻¹ • u, ?_, ?_⟩
      · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hu_pos), inv_mul_cancel₀ hu_pos.ne']
      · rw [real_inner_smul_left]
        have huν : inner ℝ u ν = 0 := by
          rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
          simp [u]; ring
        rw [huν, mul_zero]
  obtain ⟨e₁, he₁, h1ν⟩ := he₁_ex
  have he₁_sq : e₁ 0 ^ 2 + e₁ 1 ^ 2 + e₁ 2 ^ 2 = 1 := by
    have h := congr_arg (fun t : ℝ => t ^ 2) he₁
    rw [one_pow, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h
    simpa [Real.norm_eq_abs, sq_abs] using h
  have h1ν_coord : ν 0 * e₁ 0 + ν 1 * e₁ 1 + ν 2 * e₁ 2 = 0 := by
    have h := h1ν
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three] at h
    simpa [mul_comm] using h
  let e₂ : Space 3 := (WithLp.equiv 2 (Fin 3 → ℝ)).symm
    ![ν 1 * e₁ 2 - ν 2 * e₁ 1, ν 2 * e₁ 0 - ν 0 * e₁ 2, ν 0 * e₁ 1 - ν 1 * e₁ 0]
  have he₂_sq : e₂ 0 ^ 2 + e₂ 1 ^ 2 + e₂ 2 ^ 2 = 1 := by
    have hlag : (ν 1 * e₁ 2 - ν 2 * e₁ 1) ^ 2 + (ν 2 * e₁ 0 - ν 0 * e₁ 2) ^ 2 +
        (ν 0 * e₁ 1 - ν 1 * e₁ 0) ^ 2 =
        (ν 0 ^ 2 + ν 1 ^ 2 + ν 2 ^ 2) * (e₁ 0 ^ 2 + e₁ 1 ^ 2 + e₁ 2 ^ 2) -
        (ν 0 * e₁ 0 + ν 1 * e₁ 1 + ν 2 * e₁ 2) ^ 2 := by ring
    change (ν 1 * e₁ 2 - ν 2 * e₁ 1) ^ 2 + (ν 2 * e₁ 0 - ν 0 * e₁ 2) ^ 2 +
        (ν 0 * e₁ 1 - ν 1 * e₁ 0) ^ 2 = 1
    rw [hlag, hν_sq, he₁_sq, h1ν_coord]; ring
  have he₂ : ‖e₂‖ = 1 := by
    have hsq : ‖e₂‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simpa [Real.norm_eq_abs, sq_abs] using he₂_sq
    nlinarith [norm_nonneg e₂]
  have h12 : inner ℝ e₁ e₂ = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
    simp [e₂]; ring
  have h2ν : inner ℝ e₂ ν = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
    simp [e₂]; ring
  exact ⟨e₁, e₂, he₁, he₂, h12, h1ν, h2ν⟩

private lemma continuous_ePhase : Continuous ePhase := by
  unfold ePhase; fun_prop

private lemma hasDerivAt_ePhase_mul (ξ₀ u : ℝ) :
    HasDerivAt (fun t : ℝ => ePhase (ξ₀ * t))
      ((2 * (Real.pi : ℂ) * Complex.I * (ξ₀ : ℂ)) * ePhase (ξ₀ * u)) u := by
  unfold ePhase
  have h1 : HasDerivAt (fun t : ℝ => 2 * (Real.pi : ℂ) * Complex.I * ((ξ₀ * t : ℝ) : ℂ))
      (2 * (Real.pi : ℂ) * Complex.I * (ξ₀ : ℂ)) u := by
    have hmul : (fun t : ℝ => 2 * (Real.pi : ℂ) * Complex.I * ((ξ₀ * t : ℝ) : ℂ)) =
        fun t : ℝ => (2 * (Real.pi : ℂ) * Complex.I * (ξ₀ : ℂ)) * (t : ℂ) := by
      ext t; push_cast; ring
    rw [hmul]
    simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).const_mul
      (2 * (Real.pi : ℂ) * Complex.I * (ξ₀ : ℂ))
  simpa [mul_comm] using h1.cexp

private lemma ibp_ePhase_one {a b ξ₀ : ℝ} (hξ₀ : ξ₀ ≠ 0) (f : ℝ → ℂ)
    (hf : ∀ u ∈ uIcc a b, DifferentiableAt ℝ f u)
    (hf' : IntervalIntegrable (deriv f) volume a b) :
    (∫ u in a..b, ePhase (ξ₀ * u) * f u) =
      (2 * (Real.pi : ℂ) * Complex.I * (ξ₀ : ℂ))⁻¹ *
        (ePhase (ξ₀ * b) * f b - ePhase (ξ₀ * a) * f a -
          ∫ u in a..b, ePhase (ξ₀ * u) * deriv f u) := by
  let c : ℂ := 2 * (Real.pi : ℂ) * Complex.I * (ξ₀ : ℂ)
  have hc : c ≠ 0 := by
    dsimp [c]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
      (Complex.ofReal_ne_zero.2 Real.pi_ne_zero)) Complex.I_ne_zero)
      (Complex.ofReal_ne_zero.2 hξ₀)
  have hF : ∀ u ∈ uIcc a b,
      HasDerivAt (fun t => ePhase (ξ₀ * t) * f t)
        (c * (ePhase (ξ₀ * u) * f u) + ePhase (ξ₀ * u) * deriv f u) u := by
    intro u hu
    have h1 := (hasDerivAt_ePhase_mul ξ₀ u).mul (hf u hu).hasDerivAt
    convert h1 using 1; dsimp [c]; ring
  have hf_cont : ContinuousOn f (uIcc a b) := fun u hu => (hf u hu).continuousAt.continuousWithinAt
  have h_int1 : IntervalIntegrable (fun u => ePhase (ξ₀ * u) * f u) volume a b :=
    ((continuous_ePhase.comp (continuous_const.mul continuous_id)).continuousOn.mul hf_cont).intervalIntegrable
  have h_int2 : IntervalIntegrable (fun u => ePhase (ξ₀ * u) * deriv f u) volume a b :=
    hf'.continuousOn_mul (continuous_ePhase.comp (continuous_const.mul continuous_id)).continuousOn
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF ((h_int1.const_mul c).add h_int2)
  rw [intervalIntegral.integral_add (h_int1.const_mul c) h_int2,
    intervalIntegral.integral_const_mul] at hftc
  have hsol : c * (∫ u in a..b, ePhase (ξ₀ * u) * f u) =
      ePhase (ξ₀ * b) * f b - ePhase (ξ₀ * a) * f a - ∫ u in a..b, ePhase (ξ₀ * u) * deriv f u :=
    eq_sub_of_add_eq hftc
  rw [← hsol, inv_mul_cancel_left₀ hc]

private lemma ibp_ePhase_iter (M : ℕ) {a b ξ₀ : ℝ} (hξ₀ : ξ₀ ≠ 0) (f : ℝ → ℂ)
    (hf : ContDiff ℝ (∞ : WithTop ℕ∞) f) :
    let c : ℂ := 2 * (Real.pi : ℂ) * Complex.I * (ξ₀ : ℂ)
    (∫ u in a..b, ePhase (ξ₀ * u) * f u) =
      (∑ j ∈ Finset.range M, (-1 : ℂ) ^ j * (c⁻¹) ^ (j + 1) *
        (ePhase (ξ₀ * b) * iteratedDeriv j f b - ePhase (ξ₀ * a) * iteratedDeriv j f a)) +
      (-1 : ℂ) ^ M * (c⁻¹) ^ M * ∫ u in a..b, ePhase (ξ₀ * u) * iteratedDeriv M f u := by
  intro c
  induction M with
  | zero => simp
  | succ m ih =>
    rw [ih, Finset.sum_range_succ, add_assoc]
    congr 1
    have hfm_diff : ∀ u ∈ uIcc a b, DifferentiableAt ℝ (iteratedDeriv m f) u :=
      fun u _ => hf.differentiable_iteratedDeriv m (by simp) u
    have hfm_int : IntervalIntegrable (deriv (iteratedDeriv m f)) volume a b := by
      have hcont : Continuous (deriv (iteratedDeriv m f)) := by
        rw [← iteratedDeriv_succ]; exact hf.continuous_iteratedDeriv (m + 1) (by simp)
      exact hcont.intervalIntegrable a b
    have h1 := ibp_ePhase_one hξ₀ (iteratedDeriv m f) hfm_diff hfm_int
    change (-1 : ℂ) ^ m * c⁻¹ ^ m * (∫ u in a..b, ePhase (ξ₀ * u) * iteratedDeriv m f u) = _
    rw [h1, iteratedDeriv_succ]; ring

private lemma ibp_ePhase_compact (M : ℕ) {c₀ C₀ t : ℝ} (hc₀C₀ : c₀ ≤ C₀) (ht : t ≠ 0)
    (f : ℝ → ℂ) (hf : ContDiff ℝ (∞ : WithTop ℕ∞) f)
    (hsupp : ∀ ρ : ℝ, ρ ∉ Icc c₀ C₀ → f ρ = 0) :
    ‖∫ ρ : ℝ, ePhase (t * ρ) * f ρ‖ ≤
      (2 * Real.pi * |t|) ^ (-(M : ℤ)) *
        ∫ ρ in c₀..C₀, ‖iteratedDeriv M f ρ‖ := by
  let a : ℝ := c₀ - 1
  let b : ℝ := C₀ + 1
  have hab : a ≤ b := by dsimp [a, b]; linarith
  have hzero_out : ∀ k : ℕ, ∀ ρ : ℝ, ρ ∉ Icc c₀ C₀ → iteratedDeriv k f ρ = 0 := by
    intro k
    induction k with
    | zero => intro ρ hρ; simpa [iteratedDeriv_zero] using hsupp ρ hρ
    | succ n ih =>
      intro ρ hρ
      rw [iteratedDeriv_succ]
      have hEq : iteratedDeriv n f =ᶠ[nhds ρ] (fun _ => (0 : ℂ)) := by
        filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hρ] with x hx; exact ih x hx
      rw [hEq.deriv_eq, deriv_const]
  have hint_eq : (∫ ρ : ℝ, ePhase (t * ρ) * f ρ) = ∫ ρ in a..b, ePhase (t * ρ) * f ρ := by
    rw [intervalIntegral.integral_of_le hab]
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun ρ hρ => by
      have hnot : ρ ∉ Icc c₀ C₀ := fun h => hρ ⟨by dsimp [a]; linarith [h.1], by dsimp [b]; linarith [h.2]⟩
      simp [hsupp ρ hnot]).symm
  rw [hint_eq, ibp_ePhase_iter M ht f hf]
  have hsum0 : ∑ j ∈ Finset.range M,
      (-1 : ℂ) ^ j * (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ))⁻¹ ^ (j + 1) *
        (ePhase (t * b) * iteratedDeriv j f b - ePhase (t * a) * iteratedDeriv j f a) = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [hzero_out j b (fun h => by dsimp [b] at h; linarith [h.2]),
      hzero_out j a (fun h => by dsimp [a] at h; linarith [h.1])]
    simp
  rw [hsum0, zero_add, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    norm_pow, norm_inv]
  have hcnorm : ‖(2 * (Real.pi : ℂ) * Complex.I * (t : ℂ))‖ = 2 * Real.pi * |t| := by
    simp [Complex.norm_real, abs_of_pos Real.pi_pos]
  rw [hcnorm, inv_pow, ← zpow_natCast, ← zpow_neg]
  have hM_int_eq : (∫ ρ in a..b, ePhase (t * ρ) * iteratedDeriv M f ρ) =
      ∫ ρ in c₀..C₀, ePhase (t * ρ) * iteratedDeriv M f ρ := by
    rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hc₀C₀,
      setIntegral_congr_set Ioc_ae_eq_Icc, setIntegral_congr_set Ioc_ae_eq_Icc]
    have h1 : (∫ ρ in Icc a b, ePhase (t * ρ) * iteratedDeriv M f ρ) =
        ∫ ρ : ℝ, ePhase (t * ρ) * iteratedDeriv M f ρ :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun ρ hρ => by
        simp [hzero_out M ρ (fun h => hρ ⟨by dsimp [a]; linarith [h.1], by dsimp [b]; linarith [h.2]⟩)]
    have h2 : (∫ ρ in Icc c₀ C₀, ePhase (t * ρ) * iteratedDeriv M f ρ) =
        ∫ ρ : ℝ, ePhase (t * ρ) * iteratedDeriv M f ρ :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun ρ hρ => by simp [hzero_out M ρ hρ]
    rw [h1, h2]
  rw [hM_int_eq]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc
    ‖∫ ρ in c₀..C₀, ePhase (t * ρ) * iteratedDeriv M f ρ‖
      ≤ ∫ ρ in c₀..C₀, ‖ePhase (t * ρ) * iteratedDeriv M f ρ‖ :=
        intervalIntegral.norm_integral_le_integral_norm hc₀C₀
    _ = ∫ ρ in c₀..C₀, ‖iteratedDeriv M f ρ‖ := by
        refine intervalIntegral.integral_congr fun ρ _ => ?_
        rw [norm_mul, ePhase_norm, one_mul]

/-! ### Module B1: 3D Compact-Support `C^4` `L^1` Bound for `invFourierTransform` -/

/-- Directional `k`-th derivative along a unit vector `e : Space 3` is bounded by `‖iteratedFDeriv ℝ k F‖`. -/
private lemma norm_iteratedDeriv_line_le (k : ℕ) {F : Space 3 → ℂ}
    (hF : ContDiff ℝ (∞ : WithTop ℕ∞) F) (z e : Space 3) (he : ‖e‖ = 1) (t : ℝ) :
    ‖iteratedDeriv k (fun s : ℝ => F (z + s • e)) t‖ ≤
      ‖iteratedFDeriv ℝ k F (z + t • e)‖ := by
  have hval : ∀ n : ℕ, ∀ (m : Fin n → Space 3) (s : ℝ),
      iteratedDeriv n (fun r : ℝ => F (z + r • e)) s =
        iteratedFDeriv ℝ n F (z + s • e) (fun _ => e) := by
    intro n
    induction n with
    | zero => intro _ s; simp [iteratedDeriv_zero, iteratedFDeriv_zero_apply]
    | succ j ih =>
      intro _ s
      rw [iteratedDeriv_succ]
      have hfn : iteratedDeriv j (fun r : ℝ => F (z + r • e)) =
          fun r : ℝ => iteratedFDeriv ℝ j F (z + r • e) (fun _ => e) :=
        funext fun r => ih (fun _ => e) r
      rw [hfn]
      have hpath : HasDerivAt (fun r : ℝ => z + r • e) e s := by
        have h1 : HasDerivAt (fun r : ℝ => r • e) e s := by simpa using (hasDerivAt_id s).smul_const e
        simpa using (hasDerivAt_const s z).fun_add h1
      have hfd := (hF.differentiable_iteratedFDeriv (m := j) (by simp) (z + s • e)).hasFDerivAt
      have hcomp := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin j => Space 3) ℂ (fun _ => e)).hasFDerivAt.comp
        (z + s • e) hfd
      have hd := hcomp.comp_hasDerivAt s hpath
      have heq : (ContinuousMultilinearMap.apply ℝ (fun _ : Fin j => Space 3) ℂ (fun _ => e))
          (fderiv ℝ (iteratedFDeriv ℝ j F) (z + s • e) e) =
          iteratedFDeriv ℝ (j + 1) F (z + s • e) (fun _ => e) := by
        rw [ContinuousMultilinearMap.apply_apply, iteratedFDeriv_succ_apply_left]
        have hcons : Fin.cons e (fun _ : Fin j => e) = (fun _ : Fin (j + 1) => e) := by
          ext i; refine Fin.cases rfl (fun _ => rfl) i
        have htail : Fin.tail (fun _ : Fin (j + 1) => e) = (fun _ : Fin j => e) := rfl
        rw [fderiv_iteratedFDeriv]
        change (iteratedFDeriv ℝ (j + 1) F (z + s • e)) (Fin.cons e (fun _ : Fin j => e)) =
          (iteratedFDeriv ℝ (j + 1) F (z + s • e)) (fun _ : Fin (j + 1) => e)
        rw [hcons]
      simpa [Function.comp_def, heq] using hd.deriv
  rw [hval k (fun _ => e) t]
  have hop := ContinuousMultilinearMap.le_opNorm (iteratedFDeriv ℝ k F (z + t • e)) (fun _ => e)
  simpa [he] using hop

/-- **3D Compact-Support `C^4` `L^1` Bound for `invFourierTransform`**:
If `F ∈ C^∞(ℝ³)` is supported in `closedBall 0 R` (`R ≥ 1`) with `‖D^j F‖_∞ ≤ M` for `j ≤ 4`,
then `‖invFourierTransform F‖_{L¹(ℝ³)} ≤ C_3d * R^3 * M`. -/
private lemma invFourierTransform_L1_of_C4 :
    ∃ C_3d : ℝ, 0 < C_3d ∧
      ∀ (F : Space 3 → ℂ) (R M : ℝ),
        1 ≤ R → 0 ≤ M →
        ContDiff ℝ (∞ : WithTop ℕ∞) F →
        (∀ ξ : Space 3, R < ‖ξ‖ → F ξ = 0) →
        (∀ j ≤ 4, ∀ ξ : Space 3, ‖iteratedFDeriv ℝ j F ξ‖ ≤ M) →
        eLpNorm (invFourierTransform F) 1 volume ≤ ENNReal.ofReal (C_3d * R ^ 3 * M) := by
  let B1 : ℝ := (volume (Metric.ball (0 : Space 3) 1)).toReal
  let S_area : ℝ := ((volume : Measure (Space 3)).toSphere Set.univ).toReal
  let C_3d : ℝ := 8 * B1 + S_area * 8 * (2 * Real.pi / Real.sqrt 3) ^ (-4 : ℤ) + 1
  have hC_pos : 0 < C_3d := by
    have : 0 ≤ 8 * B1 + S_area * 8 * (2 * Real.pi / Real.sqrt 3) ^ (-4 : ℤ) := by positivity
    dsimp [C_3d]; linarith
  refine ⟨C_3d, hC_pos, ?_⟩
  intro F R M hR hM hF_cd hF_supp hF_bd
  have hF_int : Integrable F volume :=
    hF_cd.continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Space 3) R) fun ξ hξ => by
        simp only [Function.mem_support, ne_eq] at hξ
        rw [Metric.mem_closedBall, dist_zero_right]
        by_contra hgt; push Not at hgt; exact hξ (hF_supp ξ hgt))
  -- Pointwise bound 1: `‖invFourierTransform F x‖ ≤ 8 * R^3 * M` everywhere
  have hpt_all : ∀ x : Space 3, ‖invFourierTransform F x‖ ≤ 8 * R ^ 3 * M := by
    intro x
    unfold invFourierTransform
    let toL := (WithLp.equiv 2 (Fin 3 → ℝ)).symm
    have hmp := PiLp.volume_preserving_toLp (Fin 3)
    have hemb : MeasurableEmbedding toL := (PiLp.homeomorph 2 (fun _ : Fin 3 => ℝ)).symm.measurableEmbedding
    rw [← hmp.integral_comp hemb (fun ξ => F ξ * ePhase (inner ℝ x ξ))]
    let Box : Set (Fin 3 → ℝ) := Set.univ.pi fun _ : Fin 3 => Icc (-R) R
    have hsupp_box : ∀ q : Fin 3 → ℝ, q ∉ Box → F (toL q) * ePhase (inner ℝ x (toL q)) = 0 := by
      intro q hq
      have hgt : R < ‖toL q‖ := by
        by_contra hle; push Not at hle
        apply hq
        intro i _
        have hi : |q i| ≤ ‖toL q‖ := by
          simpa [Real.norm_eq_abs, toL] using PiLp.norm_apply_le (toL q) i
        exact abs_le.1 (hi.trans hle)
      simp [hF_supp (toL q) hgt]
    have hrew_toL : (∫ x_1 : Fin 3 → ℝ, F (WithLp.toLp 2 x_1) * ePhase (inner ℝ x (WithLp.toLp 2 x_1))) =
        ∫ q : Fin 3 → ℝ, F (toL q) * ePhase (inner ℝ x (toL q)) := rfl
    rw [hrew_toL, ← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp_box]
    have hvol_box : volume Box = ENNReal.ofReal ((2 * R) ^ 3) := by
      dsimp [Box]
      change Measure.pi (fun _ : Fin 3 => (volume : Measure ℝ)) (Set.univ.pi fun _ => Icc (-R) R) = _
      rw [Measure.pi_pi]
      simp only [Real.volume_Icc, sub_neg_eq_add, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [← ENNReal.ofReal_pow (by linarith)]
      congr 1; ring
    have hnorm_le : ∀ q : Fin 3 → ℝ, ‖F (toL q) * ePhase (inner ℝ x (toL q))‖ ≤ M := fun q => by
      rw [norm_mul, ePhase_norm, mul_one]
      simpa [norm_iteratedFDeriv_zero] using hF_bd 0 (by norm_num) (toL q)
    have h1 := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Box) (C := M)
      (by rw [hvol_box]; exact ENNReal.ofReal_lt_top) (fun q _ => hnorm_le q)
    rw [Measure.real_def, hvol_box, ENNReal.toReal_ofReal (by positivity)] at h1
    linarith
  -- Pointwise bound 2: for `‖x‖ ≥ 1`, 4 IBPs along the largest coordinate `|x i| ≥ ‖x‖ / √3`
  have hpt_far : ∀ x : Space 3, 1 ≤ ‖x‖ →
      ‖invFourierTransform F x‖ ≤ 8 * (2 * Real.pi / Real.sqrt 3) ^ (-4 : ℤ) * R ^ 3 * M * ‖x‖ ^ (-4 : ℤ) := by
    intro x hx1
    have hx_pos : 0 < ‖x‖ := by linarith
    -- Pick coordinate `i₀ : Fin 3` with `‖x‖ / √3 ≤ |x i₀|`
    have hex_i : ∃ i₀ : Fin 3, ‖x‖ / Real.sqrt 3 ≤ |x i₀| := by
      by_contra hall; push Not at hall
      have hsq : ‖x‖ ^ 2 < ‖x‖ ^ 2 := by
        conv_lhs => rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
        have h0 := hall 0; have h1 := hall 1; have h2 := hall 2
        have hs : ∀ i : Fin 3, |x i| < ‖x‖ / Real.sqrt 3 → ‖x i‖ ^ 2 < ‖x‖ ^ 2 / 3 := fun i hi => by
          rw [Real.norm_eq_abs, sq_abs]
          have hrt : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
          have hpos : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
          have hsq1 : |x i| ^ 2 < (‖x‖ / Real.sqrt 3) ^ 2 :=
            pow_lt_pow_left₀ hi (abs_nonneg _) (by norm_num)
          rw [div_pow, hrt] at hsq1
          simpa [sq_abs] using hsq1
        linarith [hs 0 h0, hs 1 h1, hs 2 h2]
      exact lt_irrefl _ hsq
    obtain ⟨i₀, hi₀⟩ := hex_i
    have hxi_ne : x i₀ ≠ 0 := by
      intro h0; rw [h0, abs_zero] at hi₀
      have hpos : 0 < ‖x‖ / Real.sqrt 3 := div_pos hx_pos (Real.sqrt_pos.2 (by norm_num))
      linarith
    -- Split `Space 3 ≃ Fin 3 → ℝ ≃ ℝ × (Fin 2 → ℝ)` along coordinate `i₀`
    let toL := (WithLp.equiv 2 (Fin 3 → ℝ)).symm
    have hmp_to := PiLp.volume_preserving_toLp (Fin 3)
    have hemb_to : MeasurableEmbedding toL := (PiLp.homeomorph 2 (fun _ : Fin 3 => ℝ)).symm.measurableEmbedding
    let e_split : (Fin 3 → ℝ) ≃ᵐ ℝ × (Fin 2 → ℝ) := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) i₀
    have hmp_split : MeasurePreserving e_split volume (volume.prod volume) :=
      MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) i₀
    unfold invFourierTransform
    rw [← hmp_to.integral_comp hemb_to (fun ξ => F ξ * ePhase (inner ℝ x ξ))]
    have hcomp := hmp_split.integral_comp e_split.measurableEmbedding
      (fun p : ℝ × (Fin 2 → ℝ) => F (toL (e_split.symm p)) * ePhase (inner ℝ x (toL (e_split.symm p))))
    have hid : (∫ q : Fin 3 → ℝ, F (toL (e_split.symm (e_split q))) *
        ePhase (inner ℝ x (toL (e_split.symm (e_split q))))) =
        ∫ q : Fin 3 → ℝ, F (WithLp.toLp 2 q) * ePhase (inner ℝ x (WithLp.toLp 2 q)) := by
      congr 1; ext q; rw [e_split.symm_apply_apply]; rfl
    rw [← hid, hcomp]
    have hint_prod : Integrable (fun p : ℝ × (Fin 2 → ℝ) =>
        F (toL (e_split.symm p)) * ePhase (inner ℝ x (toL (e_split.symm p)))) (volume.prod volume) := by
      have h1 : Integrable (fun ξ : Space 3 => F ξ * ePhase (inner ℝ x ξ)) volume :=
        Integrable.mono' hF_int.norm
          (hF_int.aestronglyMeasurable.mul
            (continuous_ePhase.comp (continuous_const.inner continuous_id)).aestronglyMeasurable)
          (Filter.Eventually.of_forall fun ξ => by rw [norm_mul, ePhase_norm, mul_one])
      have h2 := (hmp_to.integrable_comp_emb hemb_to).2 h1
      rw [← hmp_split.integrable_comp_emb e_split.measurableEmbedding]
      convert h2 using 1; ext q; simp [e_split.symm_apply_apply]; rfl
    rw [integral_prod_symm _ hint_prod]
    let Box2 : Set (Fin 2 → ℝ) := Set.univ.pi fun _ : Fin 2 => Icc (-R) R
    have hsupp2 : ∀ y : Fin 2 → ℝ, y ∉ Box2 →
        (∫ t : ℝ, F (toL (e_split.symm (t, y))) * ePhase (inner ℝ x (toL (e_split.symm (t, y))))) = 0 := by
      intro y hy
      refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun t => ?_)
      have hgt : R < ‖toL (e_split.symm (t, y))‖ := by
        by_contra hle; push Not at hle
        apply hy; intro j _
        have hj_eq : (e_split.symm (t, y)) (i₀.succAbove j) = y j := by
          simp [e_split, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNth_apply_succAbove]
        have hj : |y j| ≤ ‖toL (e_split.symm (t, y))‖ := by
          rw [← hj_eq]
          simpa [Real.norm_eq_abs, toL] using PiLp.norm_apply_le (toL (e_split.symm (t, y))) (i₀.succAbove j)
        exact abs_le.1 (hj.trans hle)
      simp [hF_supp _ hgt]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp2]
    -- Bound the inner `t`-integral for each `y ∈ Box2` using `ibp_ePhase_compact 4`!
    let e_vec : Space 3 := toL (Pi.single i₀ (1 : ℝ))
    have he_norm : ‖e_vec‖ = 1 := by
      have hsq : ‖e_vec‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp [e_vec, toL]
      nlinarith [norm_nonneg e_vec]
    have hinner_bd : ∀ y : Fin 2 → ℝ,
        ‖∫ t : ℝ, F (toL (e_split.symm (t, y))) * ePhase (inner ℝ x (toL (e_split.symm (t, y))))‖ ≤
        (2 * Real.pi * |x i₀|) ^ (-4 : ℤ) * (2 * R * M) := by
      intro y
      let z : Space 3 := toL (e_split.symm (0, y))
      have hline : ∀ t : ℝ, toL (e_split.symm (t, y)) = z + t • e_vec := by
        intro t
        ext k
        change (e_split.symm (t, y)) k = (e_split.symm (0, y)) k +
          t * (Pi.single (M := fun _ : Fin 3 => ℝ) i₀ (1 : ℝ) k)
        by_cases hk : k = i₀
        · subst hk
          simp [e_split, MeasurableEquiv.piFinSuccAbove_symm_apply]
        · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hk
          simp [e_split, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNth_apply_succAbove]
      have hinner_e : inner ℝ x e_vec = x i₀ := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
        simp [e_vec, toL]
      have hrew : (∫ t : ℝ, F (toL (e_split.symm (t, y))) * ePhase (inner ℝ x (toL (e_split.symm (t, y))))) =
          ePhase (inner ℝ x z) * ∫ t : ℝ, ePhase (x i₀ * t) * F (z + t • e_vec) := by
        rw [← integral_const_mul]
        refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
        dsimp only
        rw [hline t, inner_add_right, real_inner_smul_right, hinner_e, ePhase_add]
        ring
      rw [hrew, norm_mul, ePhase_norm, one_mul]
      have hf_cd : ContDiff ℝ (∞ : WithTop ℕ∞) (fun t : ℝ => F (z + t • e_vec)) :=
        hF_cd.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
      have hf_supp : ∀ t : ℝ, t ∉ Icc (-R) R → F (z + t • e_vec) = 0 := by
        intro t ht
        refine hF_supp (z + t • e_vec) ?_
        have hi_eq : (z + t • e_vec) i₀ = t := by
          rw [← hline t]
          change (e_split.symm (t, y)) i₀ = t
          simp [e_split, MeasurableEquiv.piFinSuccAbove_symm_apply]
        have habs : |t| ≤ ‖z + t • e_vec‖ := by
          have h1 := PiLp.norm_apply_le (z + t • e_vec) i₀
          rw [Real.norm_eq_abs, hi_eq] at h1
          exact h1
        have hgt : R < |t| := by
          by_contra hle; push Not at hle; exact ht (abs_le.1 hle)
        linarith
      have hibp := ibp_ePhase_compact 4 (by linarith : -R ≤ R) hxi_ne (fun t => F (z + t • e_vec)) hf_cd hf_supp
      refine hibp.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      calc
        ∫ t in (-R)..R, ‖iteratedDeriv 4 (fun s : ℝ => F (z + s • e_vec)) t‖
          ≤ ∫ _t in (-R)..R, M := by
            refine intervalIntegral.integral_mono_on (by linarith)
              ((hf_cd.continuous_iteratedDeriv 4 (by simp)).norm.intervalIntegrable (-R) R)
              intervalIntegrable_const fun t _ => ?_
            exact (norm_iteratedDeriv_line_le 4 hF_cd z e_vec he_norm t).trans (hF_bd 4 le_rfl _)
        _ = 2 * R * M := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    have hvol2 : volume Box2 = ENNReal.ofReal ((2 * R) ^ 2) := by
      dsimp [Box2]
      change Measure.pi (fun _ : Fin 2 => (volume : Measure ℝ)) (Set.univ.pi fun _ => Icc (-R) R) = _
      rw [Measure.pi_pi]
      simp only [Real.volume_Icc, sub_neg_eq_add, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [← ENNReal.ofReal_pow (by linarith)]
      congr 1; ring
    have hbox_le := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Box2)
      (C := (2 * Real.pi * |x i₀|) ^ (-4 : ℤ) * (2 * R * M))
      (by rw [hvol2]; exact ENNReal.ofReal_lt_top) (fun y _ => hinner_bd y)
    rw [Measure.real_def, hvol2, ENNReal.toReal_ofReal (by positivity)] at hbox_le
    have hpow_i₀ : (2 * Real.pi * |x i₀|) ^ (-4 : ℤ) ≤
        (2 * Real.pi / Real.sqrt 3) ^ (-4 : ℤ) * ‖x‖ ^ (-4 : ℤ) := by
      rw [zpow_neg, zpow_neg, zpow_neg, show (4 : ℤ) = ((4 : ℕ) : ℤ) by rfl,
        zpow_natCast, zpow_natCast, zpow_natCast, ← mul_inv, ← mul_pow]
      refine inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) ?_ 4)
      have h1 : 2 * Real.pi / Real.sqrt 3 * ‖x‖ = 2 * Real.pi * (‖x‖ / Real.sqrt 3) := by ring
      rw [h1]
      exact mul_le_mul_of_nonneg_left hi₀ (by positivity)
    calc
      ‖∫ y in Box2, _‖ ≤ (2 * Real.pi * |x i₀|) ^ (-4 : ℤ) * (2 * R * M) * (2 * R) ^ 2 := hbox_le
      _ ≤ ((2 * Real.pi / Real.sqrt 3) ^ (-4 : ℤ) * ‖x‖ ^ (-4 : ℤ)) * (2 * R * M) * (2 * R) ^ 2 := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpow_i₀ (by positivity)) (by positivity)
      _ = 8 * (2 * Real.pi / Real.sqrt 3) ^ (-4 : ℤ) * R ^ 3 * M * ‖x‖ ^ (-4 : ℤ) := by ring
  -- Integrate `‖invFourierTransform F x‖` over `Metric.ball 0 1` and `(Metric.ball 0 1)ᶜ`
  have hcont : Continuous (invFourierTransform F) := by
    have heq : invFourierTransform F = 𝓕⁻ F := by
      ext x
      simp only [invFourierTransform, Real.fourierInv_eq, Circle.smul_def, Real.fourierChar_apply, ePhase]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
      dsimp only; rw [smul_eq_mul, mul_comm, real_inner_comm]; congr 2; push_cast; ring
    rw [heq]
    exact VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (show Continuous (fun p : Space 3 × Space 3 => -(inner ℝ p.1 p.2)) from continuous_inner.neg) hF_int
  rw [eLpNorm_one_eq_lintegral_eNorm hcont.aestronglyMeasurable,
    ← setLIntegral_univ, ← Set.union_compl_self (Metric.ball (0 : Space 3) 1),
    lintegral_union measurableSet_ball.compl disjoint_compl_right]
  have hpart1 : (∫⁻ x in Metric.ball (0 : Space 3) 1, ‖invFourierTransform F x‖ₑ) ≤
      ENNReal.ofReal (8 * B1 * R ^ 3 * M) := by
    calc
      ∫⁻ x in Metric.ball (0 : Space 3) 1, ‖invFourierTransform F x‖ₑ
        ≤ ∫⁻ _x in Metric.ball (0 : Space 3) 1, ENNReal.ofReal (8 * R ^ 3 * M) :=
          setLIntegral_mono' measurableSet_ball fun x _ => by
            rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hpt_all x)
      _ = ENNReal.ofReal (8 * R ^ 3 * M) * volume (Metric.ball (0 : Space 3) 1) := setLIntegral_const _ _
      _ = ENNReal.ofReal (8 * B1 * R ^ 3 * M) := by
          have hB1_eq : volume (Metric.ball (0 : Space 3) 1) = ENNReal.ofReal B1 :=
            (ENNReal.ofReal_toReal measure_ball_lt_top.ne).symm
          rw [hB1_eq, ← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
  have hpart2 : (∫⁻ x in (Metric.ball (0 : Space 3) 1)ᶜ, ‖invFourierTransform F x‖ₑ) ≤
      ENNReal.ofReal (S_area * 8 * (2 * Real.pi / Real.sqrt 3) ^ (-4 : ℤ) * R ^ 3 * M) := by
    let G : Space 3 → ℝ≥0∞ := ((Metric.ball (0 : Space 3) 1)ᶜ).indicator (fun x => ‖invFourierTransform F x‖ₑ)
    have h1 : (∫⁻ x in (Metric.ball (0 : Space 3) 1)ᶜ, ‖invFourierTransform F x‖ₑ) =
        ∫⁻ x : ({(0 : Space 3)}ᶜ : Set (Space 3)), G x.1 ∂((volume : Measure (Space 3)).comap Subtype.val) := by
      rw [← lintegral_indicator measurableSet_ball.compl, ← setLIntegral_univ]
      have hcompl : ({(0 : Space 3)}ᶜ : Set (Space 3)) =ᵐ[volume] Set.univ := by
        rw [ae_eq_univ]; simp [measure_singleton]
      rw [setLIntegral_congr hcompl.symm, ← lintegral_subtype_comap (measurableSet_singleton (0 : Space 3)).compl]
    rw [h1]
    let e := homeomorphUnitSphereProd (Space 3)
    have hmp : MeasurePreserving e
        ((volume : Measure (Space 3)).comap Subtype.val)
        ((volume : Measure (Space 3)).toSphere.prod (Measure.volumeIoiPow 2)) := by
      simpa [finrank_euclideanSpace_fin] using
        Measure.measurePreserving_homeomorphUnitSphereProd
          (E := Space 3) (μ := (volume : Measure (Space 3)))
    have hcomp := hmp.lintegral_comp_emb e.measurableEmbedding (fun p => G (e.symm p).1)
    have hid : (∫⁻ x : ({(0 : Space 3)}ᶜ : Set (Space 3)), G (e.symm (e x)).1
        ∂((volume : Measure (Space 3)).comap Subtype.val)) =
        ∫⁻ x : ({(0 : Space 3)}ᶜ : Set (Space 3)), G x.1
          ∂((volume : Measure (Space 3)).comap Subtype.val) := by
      congr 1; ext x; rw [e.symm_apply_apply]
    rw [← hid, hcomp]
    have hG_meas : Measurable (fun p : Metric.sphere (0 : Space 3) 1 × Ioi (0 : ℝ) => G (e.symm p).1) :=
      ((hcont.measurable.eNorm).indicator measurableSet_ball.compl).comp
        (measurable_subtypeVal.comp e.symm.continuous.measurable)
    rw [lintegral_prod _ hG_meas.aemeasurable]
    let K_c : ℝ := 8 * (2 * Real.pi / Real.sqrt 3) ^ (-4 : ℤ) * R ^ 3 * M
    have hKc_nn : 0 ≤ K_c := by dsimp [K_c]; positivity
    have hrad : ∀ ν : Metric.sphere (0 : Space 3) 1,
        (∫⁻ r : Ioi (0 : ℝ), G (e.symm (ν, r)).1 ∂Measure.volumeIoiPow 2) ≤ ENNReal.ofReal K_c := by
      intro ν
      have hG_sl : Measurable (fun r : Ioi (0 : ℝ) => G (e.symm (ν, r)).1) :=
        hG_meas.comp (measurable_const.prodMk measurable_id)
      rw [Measure.volumeIoiPow, lintegral_withDensity_eq_lintegral_mul _
        (by fun_prop : Measurable (fun r : Ioi (0 : ℝ) => ENNReal.ofReal (r.1 ^ 2))) hG_sl]
      have hpt_r : ∀ r : Ioi (0 : ℝ),
          ((fun s : Ioi (0 : ℝ) => ENNReal.ofReal (s.1 ^ 2)) *
            fun s : Ioi (0 : ℝ) => G (e.symm (ν, s)).1) r ≤
          (Ici (1 : ℝ)).indicator (fun s : ℝ => ENNReal.ofReal K_c * ENNReal.ofReal (s ^ (-2 : ℤ))) r.1 := by
        rintro ⟨s, hs⟩
        have hs_pos : 0 < s := hs
        have hsymm : (e.symm (ν, ⟨s, hs⟩)).1 = s • (ν : Space 3) := by
          simp [e, homeomorphUnitSphereProd_symm_apply_coe]
        have hnorm : ‖s • (ν : Space 3)‖ = s := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs_pos, mem_sphere_zero_iff_norm.1 ν.2, mul_one]
        simp only [Pi.mul_apply, G, hsymm]
        by_cases hge : 1 ≤ s
        · have hmem : s • (ν : Space 3) ∈ (Metric.ball (0 : Space 3) 1)ᶜ := by
            simp [Metric.mem_ball, dist_zero_right, hnorm, hge]
          rw [Set.indicator_of_mem hmem, Set.indicator_of_mem (Set.mem_Ici.2 hge),
            ← ofReal_norm, ← ENNReal.ofReal_mul (sq_nonneg s), ← ENNReal.ofReal_mul hKc_nn]
          refine ENNReal.ofReal_le_ofReal ?_
          have hbd := hpt_far (s • (ν : Space 3)) (by rwa [hnorm])
          rw [hnorm] at hbd
          have hs24 : s ^ 2 * s ^ (-4 : ℤ) = s ^ (-2 : ℤ) := by
            rw [zpow_neg, zpow_neg, show (4 : ℤ) = ((4 : ℕ) : ℤ) by rfl,
              show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, zpow_natCast, zpow_natCast]
            field_simp [hs_pos.ne']
          calc s ^ 2 * ‖invFourierTransform F (s • (ν : Space 3))‖
              ≤ s ^ 2 * (K_c * s ^ (-4 : ℤ)) := mul_le_mul_of_nonneg_left hbd (sq_nonneg s)
            _ = K_c * (s ^ 2 * s ^ (-4 : ℤ)) := by ring
            _ = K_c * s ^ (-2 : ℤ) := by rw [hs24]
        · have hnot : s • (ν : Space 3) ∉ (Metric.ball (0 : Space 3) 1)ᶜ := by
            simp [Metric.mem_ball, dist_zero_right, hnorm, not_le.1 hge]
          rw [Set.indicator_of_notMem hnot, mul_zero]; exact zero_le
      calc
        _ ≤ ∫⁻ r : Ioi (0 : ℝ),
              (Ici (1 : ℝ)).indicator (fun s : ℝ => ENNReal.ofReal K_c * ENNReal.ofReal (s ^ (-2 : ℤ))) r.1
            ∂((volume : Measure ℝ).comap Subtype.val) := lintegral_mono hpt_r
        _ = ∫⁻ s in Ioi (0 : ℝ),
              (Ici (1 : ℝ)).indicator (fun s : ℝ => ENNReal.ofReal K_c * ENNReal.ofReal (s ^ (-2 : ℤ))) s :=
            lintegral_subtype_comap measurableSet_Ioi _
        _ ≤ ∫⁻ s in Ici (1 : ℝ), ENNReal.ofReal K_c * ENNReal.ofReal (s ^ (-2 : ℤ)) := by
            rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ici]
            exact lintegral_mono fun s => by
              by_cases h1 : 1 ≤ s
              · rw [Set.indicator_of_mem (Set.mem_Ioi.2 (by linarith)), Set.indicator_of_mem (Set.mem_Ici.2 h1)]
              · rw [Set.indicator_of_notMem (show s ∉ Ici (1 : ℝ) from h1)]
                by_cases h0 : 0 < s
                · rw [Set.indicator_of_mem (Set.mem_Ioi.2 h0), Set.indicator_of_notMem (show s ∉ Ici (1 : ℝ) from h1)]
                · rw [Set.indicator_of_notMem (show s ∉ Ioi (0 : ℝ) from h0)]
        _ = ENNReal.ofReal K_c * ∫⁻ s in Ici (1 : ℝ), ENNReal.ofReal (s ^ (-2 : ℤ)) := by
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        _ ≤ ENNReal.ofReal K_c * ENNReal.ofReal 1 := by
            refine mul_le_mul_of_nonneg_left ?_ zero_le
            have hIoi : Ici (1 : ℝ) =ᵐ[volume] Ioi (1 : ℝ) := Ioi_ae_eq_Ici.symm
            rw [setLIntegral_congr hIoi]
            have hderiv : ∀ x ∈ Ioi (1 : ℝ), HasDerivAt (fun t : ℝ => -t⁻¹) (x ^ (-2 : ℤ)) x := by
              intro x hx
              have hx_pos : 0 < x := lt_trans one_pos hx
              convert (hasDerivAt_inv hx_pos.ne').neg using 1
              rw [neg_neg, zpow_neg, zpow_two, sq]
            have hcont_i : ContinuousOn (fun t : ℝ => -t⁻¹) (Ici (1 : ℝ)) :=
              (continuousOn_id.inv₀ fun x hx => (lt_of_lt_of_le one_pos hx).ne').neg
            have htend : Filter.Tendsto (fun t : ℝ => -t⁻¹) Filter.atTop (nhds 0) := by
              simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).neg
            have hnn : ∀ x ∈ Ioi (1 : ℝ), 0 ≤ x ^ (-2 : ℤ) := fun x hx => by
              have : 0 < x := lt_trans one_pos hx; positivity
            have hfin := integrableOn_Ioi_deriv_of_nonneg (hcont_i 1 Set.self_mem_Ici) hderiv hnn htend
            have heq := integral_Ioi_of_hasDerivAt_of_nonneg (hcont_i 1 Set.self_mem_Ici) hderiv hnn htend
            rw [← ofReal_integral_eq_lintegral_ofReal hfin (ae_restrict_of_forall_mem measurableSet_Ioi hnn)]
            refine ENNReal.ofReal_le_ofReal ?_; linarith
        _ = ENNReal.ofReal K_c := by rw [ENNReal.ofReal_one, mul_one]
    calc
      ∫⁻ ν : Metric.sphere (0 : Space 3) 1,
          (∫⁻ r : Ioi (0 : ℝ), G (e.symm (ν, r)).1 ∂Measure.volumeIoiPow 2)
        ∂(volume : Measure (Space 3)).toSphere
        ≤ ∫⁻ _ν : Metric.sphere (0 : Space 3) 1, ENNReal.ofReal K_c
          ∂(volume : Measure (Space 3)).toSphere := lintegral_mono hrad
      _ = ENNReal.ofReal K_c * (volume : Measure (Space 3)).toSphere Set.univ := lintegral_const _
      _ = ENNReal.ofReal (S_area * 8 * (2 * Real.pi / Real.sqrt 3) ^ (-4 : ℤ) * R ^ 3 * M) := by
          have hS_eq : (volume : Measure (Space 3)).toSphere Set.univ = ENNReal.ofReal S_area :=
            (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
          rw [hS_eq, ← ENNReal.ofReal_mul hKc_nn]; dsimp [K_c]; congr 1; ring
  calc
    _ ≤ ENNReal.ofReal (8 * B1 * R ^ 3 * M) +
        ENNReal.ofReal (S_area * 8 * (2 * Real.pi / Real.sqrt 3) ^ (-4 : ℤ) * R ^ 3 * M) :=
      add_le_add hpart1 hpart2
    _ = ENNReal.ofReal (8 * B1 * R ^ 3 * M +
          S_area * 8 * (2 * Real.pi / Real.sqrt 3) ^ (-4 : ℤ) * R ^ 3 * M) :=
      (ENNReal.ofReal_add (by positivity) (by positivity)).symm
    _ ≤ ENNReal.ofReal (C_3d * R ^ 3 * M) := by
      refine ENNReal.ofReal_le_ofReal ?_
      dsimp [C_3d]
      have : 0 ≤ R ^ 3 * M := by positivity
      nlinarith

/-! ### Module B1b: Spherical Cap Packing & Smooth Partition of Unity Derivative Bounds -/

private def fin3ProdEquiv : (Fin 3 → ℝ) ≃ᵐ ℝ × (ℝ × ℝ) :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).trans
    (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ)
      ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 => ℝ) 0).trans
        (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ)
          (MeasurableEquiv.funUnique (Fin 1) ℝ))))

private lemma volume_preserving_fin3ProdEquiv :
    MeasurePreserving fin3ProdEquiv volume (volume.prod (volume.prod volume)) := by
  dsimp only [fin3ProdEquiv]
  refine (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).trans ?_
  refine MeasurePreserving.prod (MeasurePreserving.id _) ?_
  refine (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 2 => ℝ) 0).trans ?_
  exact MeasurePreserving.prod (MeasurePreserving.id _)
    (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ)

private lemma fin3ProdEquiv_apply (y : Fin 3 → ℝ) : fin3ProdEquiv y = (y 0, (y 1, y 2)) := rfl

set_option maxHeartbeats 400000 in
/-- **Spherical Cap Packing Bound**: Any `(1 / A_sub)`-separated subset `Θ` of `𝕊²`
intersecting the cap `‖θ - θ₀‖ ≤ R_cap` (`A_sub ≥ 20`, `R_cap ≥ 1 / A_sub`) has cardinality
`#Θ ≤ C_pack * (R_cap * A_sub)^2`. -/
lemma sphere_cap_packing_le :
    ∃ C_pack : ℝ, 0 < C_pack ∧
      ∀ (A_sub R_cap : ℝ) (θ₀ : Space 3) (Θ : Finset (Space 3)),
        20 ≤ A_sub → 1 / A_sub ≤ R_cap →
        θ₀ ∈ unitSphere 3 →
        (∀ θ ∈ Θ, θ ∈ unitSphere 3) →
        IsSeparated (1 / A_sub) Θ →
        (∀ θ ∈ Θ, ‖θ - θ₀‖ ≤ R_cap) →
        (Θ.card : ℝ) ≤ C_pack * (R_cap * A_sub) ^ 2 := by
  set B1 : ℝ≥0∞ := volume (Metric.ball (0 : Space 3) 1)
  have hB1_pos : 0 < B1 := Metric.measure_ball_pos volume (0 : Space 3) one_pos
  have hB1_fin : B1 ≠ ⊤ := measure_ball_lt_top.ne
  let b1 : ℝ := B1.toReal
  have hb1_pos : 0 < b1 := ENNReal.toReal_pos hB1_pos.ne' hB1_fin
  let C_pack : ℝ := max (20000 / b1) 20000
  refine ⟨C_pack, by dsimp [C_pack]; positivity, ?_⟩
  intro A_sub R_cap θ₀ Θ hA hRA hθ₀ hΘ_sph hΘ_sep hΘ_cap
  have hA_pos : 0 < A_sub := by linarith
  let δ : ℝ := 1 / (2 * A_sub)
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  have hδ_le : δ ≤ 1 / 40 := by
    dsimp [δ]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  -- Disjoint balls `B(θ, δ)` around each `θ ∈ Θ`
  have hdisj : PairwiseDisjoint (Θ : Set (Space 3)) (fun θ => Metric.ball θ δ) := by
    intro θ₁ hθ₁ θ₂ hθ₂ hne
    change Disjoint _ _
    rw [Set.disjoint_left]
    intro x hx1 hx2
    rw [Metric.mem_ball, dist_eq_norm] at hx1 hx2
    have hsep := hΘ_sep θ₁ hθ₁ θ₂ hθ₂ hne
    have htri : ‖θ₁ - θ₂‖ ≤ ‖x - θ₁‖ + ‖x - θ₂‖ := by
      have : θ₁ - θ₂ = (x - θ₂) - (x - θ₁) := by abel
      rw [this]
      calc ‖(x - θ₂) - (x - θ₁)‖ ≤ ‖x - θ₂‖ + ‖x - θ₁‖ := norm_sub_le _ _
        _ = ‖x - θ₁‖ + ‖x - θ₂‖ := add_comm _ _
    have hsum_half : 1 / (2 * A_sub) + 1 / (2 * A_sub) = 1 / A_sub := by
      field_simp [hA_pos.ne']; ring
    dsimp [δ] at hx1 hx2
    linarith
  have hvol_union : volume (⋃ θ ∈ Θ, Metric.ball θ δ) =
      ENNReal.ofReal ((Θ.card : ℝ) * δ ^ 3) * B1 := by
    rw [measure_biUnion_finset hdisj (fun _ _ => measurableSet_ball)]
    have hterm : ∀ θ : Space 3, volume (Metric.ball θ δ) = ENNReal.ofReal (δ ^ 3) * B1 := fun θ => by
      rw [Measure.addHaar_ball volume θ hδ_pos.le, finrank_euclideanSpace_fin,
        ENNReal.ofReal_pow hδ_pos.le]
    simp_rw [hterm]
    rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  by_cases hR_big : (1 / 4 : ℝ) ≤ R_cap
  · -- Full spherical shell `{1 - δ ≤ ‖x‖ ≤ 1 + δ}` has volume `≤ 10 * δ * B1`
    let shell : Set (Space 3) := Metric.closedBall (0 : Space 3) (1 + δ) \ Metric.ball (0 : Space 3) (1 - δ)
    have hsub : (⋃ θ ∈ Θ, Metric.ball θ δ) ⊆ shell := by
      intro x hx
      simp only [Set.mem_iUnion] at hx
      obtain ⟨θ, hθ, hxb⟩ := hx
      rw [Metric.mem_ball, dist_eq_norm] at hxb
      have hθ1 : ‖θ‖ = 1 := by simpa [unitSphere, Metric.mem_sphere] using hΘ_sph θ hθ
      refine ⟨?_, ?_⟩
      · rw [Metric.mem_closedBall, dist_zero_right]
        have : x = (x - θ) + θ := by abel
        rw [this]; linarith [norm_add_le (x - θ) θ]
      · rw [Metric.mem_ball, dist_zero_right, not_lt]
        have : θ = x - (x - θ) := by abel
        have h1 : ‖θ‖ ≤ ‖x‖ + ‖x - θ‖ := by
          nth_rw 1 [this]; exact norm_sub_le x (x - θ)
        linarith
    have hvol_sh : volume shell ≤ ENNReal.ofReal (10 * δ) * B1 := by
      have hsub_b : Metric.ball (0 : Space 3) (1 - δ) ⊆ Metric.closedBall (0 : Space 3) (1 + δ) :=
        Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by linarith))
      have hcb : volume (Metric.closedBall (0 : Space 3) (1 + δ)) = ENNReal.ofReal ((1 + δ) ^ 3) * B1 := by
        rw [Measure.addHaar_closedBall volume (0 : Space 3) (by linarith), finrank_euclideanSpace_fin,
          ENNReal.ofReal_pow (by linarith)]
      have hb : volume (Metric.ball (0 : Space 3) (1 - δ)) = ENNReal.ofReal ((1 - δ) ^ 3) * B1 := by
        rw [Measure.addHaar_ball volume (0 : Space 3) (by linarith), finrank_euclideanSpace_fin,
          ENNReal.ofReal_pow (by linarith)]
      rw [measure_sdiff hsub_b measurableSet_ball.nullMeasurableSet measure_ball_lt_top.ne, hcb, hb,
        ← ENNReal.sub_mul (fun _ _ => hB1_fin),
        ← ENNReal.ofReal_sub _ (pow_nonneg (by linarith) 3)]
      refine mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) zero_le
      have : (1 + δ) ^ 3 - (1 - δ) ^ 3 = 6 * δ + 2 * δ ^ 3 := by ring
      have hδ3 : δ ^ 3 ≤ δ := by
        have h1 : δ ^ 2 ≤ 1 := by nlinarith
        nlinarith
      linarith
    have hineq : ENNReal.ofReal ((Θ.card : ℝ) * δ ^ 3) * B1 ≤ ENNReal.ofReal (10 * δ) * B1 := by
      rw [← hvol_union]; exact (measure_mono hsub).trans hvol_sh
    have hineq' : ENNReal.ofReal ((Θ.card : ℝ) * δ ^ 3) ≤ ENNReal.ofReal (10 * δ) := by
      have hmul := mul_le_mul_of_nonneg_right hineq (zero_le : (0 : ℝ≥0∞) ≤ B1⁻¹)
      rwa [mul_assoc, mul_assoc, ENNReal.mul_inv_cancel hB1_pos.ne' hB1_fin, mul_one, mul_one] at hmul
    have hreal : (Θ.card : ℝ) * δ ^ 3 ≤ 10 * δ := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hineq'
    have hcard_le : (Θ.card : ℝ) ≤ 40 * A_sub ^ 2 := by
      have h1 : (Θ.card : ℝ) * δ ^ 2 ≤ 10 := by nlinarith
      have hδ2 : δ ^ 2 = (4 * A_sub ^ 2)⁻¹ := by dsimp [δ]; field_simp [hA_pos.ne']; ring
      rw [hδ2] at h1
      have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 4 * A_sub ^ 2)
      rw [mul_assoc, inv_mul_cancel₀ (by positivity), mul_one] at h2
      linarith
    have hRA_sq : (1 / 16 : ℝ) * A_sub ^ 2 ≤ (R_cap * A_sub) ^ 2 := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg A_sub)
    have hCge : (20000 : ℝ) ≤ C_pack := le_max_right _ _
    nlinarith
  · -- Small cap `R_cap < 1 / 4`: cover `⋃ B(θ, δ)` inside an aligned box of dimensions `(4 R_cap) × (4 R_cap) × (8 δ)`
    push Not at hR_big
    -- Note `‖x - θ₀‖ < R_cap + δ ≤ 2 R_cap < 1/2` and `|‖x‖ - 1| < δ`!
    -- Even simpler: pick orthonormal frame `(e₁, e₂, θ₀)` and bound `⟨x, e₁⟩`, `⟨x, e₂⟩`, `⟨x, θ₀⟩`!
    have hθ₀_norm : ‖θ₀‖ = 1 := by simpa [unitSphere, Metric.mem_sphere] using hθ₀
    have hR2 : R_cap + δ ≤ 2 * R_cap := by
      have hδ_le_inv : δ ≤ 1 / A_sub := by
        dsimp [δ]; rw [div_le_div_iff₀ (by positivity) hA_pos]; linarith
      linarith
    -- Use `Metric.ball θ₀ (2 * R_cap) ∩ shell`? Actually in `(e₁, e₂, θ₀)` coords,
    -- `‖x - θ₀‖ < 2 * R_cap < 1 / 2` implies `1 - 2 * R_cap < ⟨x, θ₀⟩` and
    -- `|⟨x, e₁⟩| ≤ 2 * R_cap`, `|⟨x, e₂⟩| ≤ 2 * R_cap`, AND
    -- `⟨x, θ₀⟩^2 = ‖x‖^2 - ⟨x, e₁⟩^2 - ⟨x, e₂⟩^2` varies by `≤ 8 * δ`!
    -- Even simpler: cover `Θ` by `Metric.ball θ₀ (2 * R_cap)`? No, that gives `R_cap^3 / δ^3`,
    -- we want `R_cap^2 / δ^2`! So just use the orthogonal frame `(e₁, e₂, θ₀)` and `MeasurePreserving` of the rotation!
    -- Actually, we can build an orthonormal frame `(e₁, e₂, θ₀)` inline or use `R_cap^2 * δ` directly via Fubini on `ℝ × ℝ × ℝ`!
    -- Wait: for fixed `(u₁, u₂) ∈ [-2 R_cap, 2 R_cap]^2`, the set of `u₃` with `1/2 ≤ u₃` and `1 - δ ≤ √(u₁² + u₂² + u₃²) ≤ 1 + δ`
    -- is an interval of length `≤ 6 * δ`!
    -- Let `u₃_0(u₁, u₂) := √(max 0 (1 - u₁² - u₂²))`! Then `|u₃ - u₃_0| ≤ 6 * δ`!
    have he12 : ∃ e₁ e₂ : Space 3, ‖e₁‖ = 1 ∧ ‖e₂‖ = 1 ∧
        inner ℝ e₁ e₂ = 0 ∧ inner ℝ e₁ θ₀ = 0 ∧ inner ℝ e₂ θ₀ = 0 := by
      have hν_sq : θ₀ 0 ^ 2 + θ₀ 1 ^ 2 + θ₀ 2 ^ 2 = 1 := by
        have h := congr_arg (fun t : ℝ => t ^ 2) hθ₀_norm
        rw [one_pow, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h
        simpa [Real.norm_eq_abs, sq_abs] using h
      have he₁_ex : ∃ e₁ : Space 3, ‖e₁‖ = 1 ∧ inner ℝ e₁ θ₀ = 0 := by
        by_cases h01 : (1 / 2 : ℝ) ≤ θ₀ 0 ^ 2 + θ₀ 1 ^ 2
        · let u : Space 3 := (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![θ₀ 1, -θ₀ 0, 0]
          have hu_sq : ‖u‖ ^ 2 = θ₀ 0 ^ 2 + θ₀ 1 ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [u, Real.norm_eq_abs, sq_abs]; ring
          have hu_pos : 0 < ‖u‖ := by nlinarith [norm_nonneg u]
          refine ⟨‖u‖⁻¹ • u, by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hu_pos), inv_mul_cancel₀ hu_pos.ne'], ?_⟩
          rw [real_inner_smul_left]
          have : inner ℝ u θ₀ = 0 := by
            rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]; simp [u]; ring
          rw [this, mul_zero]
        · push Not at h01
          let u : Space 3 := (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![0, θ₀ 2, -θ₀ 1]
          have hu_sq : ‖u‖ ^ 2 = θ₀ 1 ^ 2 + θ₀ 2 ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [u, Real.norm_eq_abs, sq_abs]; ring
          have hu_pos : 0 < ‖u‖ := by nlinarith [norm_nonneg u, sq_nonneg (θ₀ 1)]
          refine ⟨‖u‖⁻¹ • u, by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hu_pos), inv_mul_cancel₀ hu_pos.ne'], ?_⟩
          rw [real_inner_smul_left]
          have : inner ℝ u θ₀ = 0 := by
            rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]; simp [u]; ring
          rw [this, mul_zero]
      obtain ⟨e₁, he₁, h1ν⟩ := he₁_ex
      have he₁_sq : e₁ 0 ^ 2 + e₁ 1 ^ 2 + e₁ 2 ^ 2 = 1 := by
        have h := congr_arg (fun t : ℝ => t ^ 2) he₁
        rw [one_pow, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h
        simpa [Real.norm_eq_abs, sq_abs] using h
      have h1ν_c : θ₀ 0 * e₁ 0 + θ₀ 1 * e₁ 1 + θ₀ 2 * e₁ 2 = 0 := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three] at h1ν
        simpa [mul_comm] using h1ν
      let e₂ : Space 3 := (WithLp.equiv 2 (Fin 3 → ℝ)).symm
        ![θ₀ 1 * e₁ 2 - θ₀ 2 * e₁ 1, θ₀ 2 * e₁ 0 - θ₀ 0 * e₁ 2, θ₀ 0 * e₁ 1 - θ₀ 1 * e₁ 0]
      have he₂ : ‖e₂‖ = 1 := by
        have hsq : ‖e₂‖ ^ 2 = 1 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
          change |θ₀ 1 * e₁ 2 - θ₀ 2 * e₁ 1| ^ 2 + |θ₀ 2 * e₁ 0 - θ₀ 0 * e₁ 2| ^ 2 +
            |θ₀ 0 * e₁ 1 - θ₀ 1 * e₁ 0| ^ 2 = 1
          simp only [sq_abs]
          have hlag : (θ₀ 1 * e₁ 2 - θ₀ 2 * e₁ 1) ^ 2 + (θ₀ 2 * e₁ 0 - θ₀ 0 * e₁ 2) ^ 2 +
              (θ₀ 0 * e₁ 1 - θ₀ 1 * e₁ 0) ^ 2 =
              (θ₀ 0 ^ 2 + θ₀ 1 ^ 2 + θ₀ 2 ^ 2) * (e₁ 0 ^ 2 + e₁ 1 ^ 2 + e₁ 2 ^ 2) -
              (θ₀ 0 * e₁ 0 + θ₀ 1 * e₁ 1 + θ₀ 2 * e₁ 2) ^ 2 := by ring
          rw [hlag, hν_sq, he₁_sq, h1ν_c]; ring
        nlinarith [norm_nonneg e₂]
      have h12 : inner ℝ e₁ e₂ = 0 := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]; simp [e₂]; ring
      have h2ν : inner ℝ e₂ θ₀ = 0 := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]; simp [e₂]; ring
      exact ⟨e₁, e₂, he₁, he₂, h12, h1ν, h2ν⟩
    obtain ⟨e₁, e₂, he₁, he₂, h12, h1ν, h2ν⟩ := he12
    -- Orthonormal linear isometry `U : Space 3 ≃ₗᵢ[ℝ] Space 3` mapping standard basis to `(e₁, e₂, θ₀)`
    let L_fwd : Space 3 →ₗ[ℝ] Space 3 :=
      { toFun := fun x => x 0 • e₁ + x 1 • e₂ + x 2 • θ₀
        map_add' := fun x y => by simp [add_smul]; abel
        map_smul' := fun c x => by simp [mul_smul, smul_add] }
    have hL_norm : ∀ x : Space 3, ‖L_fwd x‖ = ‖x‖ := by
      intro x
      have h21 : inner ℝ e₂ e₁ = 0 := by rw [real_inner_comm]; exact h12
      have hν1 : inner ℝ θ₀ e₁ = 0 := by rw [real_inner_comm]; exact h1ν
      have hν2 : inner ℝ θ₀ e₂ = 0 := by rw [real_inner_comm]; exact h2ν
      have hsq : ‖L_fwd x‖ ^ 2 = ‖x‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, EuclideanSpace.norm_sq_eq]
        dsimp [L_fwd]
        simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
          real_inner_self_eq_norm_sq, h12, h1ν, h2ν, h21, hν1, hν2, norm_smul, Real.norm_eq_abs,
          he₁, he₂, hθ₀_norm, mul_one, Fin.sum_univ_three, sq_abs]
        ring
      nlinarith [norm_nonneg (L_fwd x), norm_nonneg x]
    let U : Space 3 ≃ₗᵢ[ℝ] Space 3 := (⟨L_fwd, hL_norm⟩ : Space 3 →ₗᵢ[ℝ] Space 3).toLinearIsometryEquiv (by simp)
    -- Every `x ∈ ⋃_{θ ∈ Θ} B(θ, δ)` has `y = U⁻¹ x` inside `E_cap`:
    -- `|y 0| ≤ 2 R_cap`, `|y 1| ≤ 2 R_cap`, `|y 2 - √(1 - y 0² - y 1²)| ≤ 4 δ`!
    let E_cap : Set (Fin 3 → ℝ) :=
      {y | y 0 ∈ Icc (-(2 * R_cap)) (2 * R_cap) ∧
           y 1 ∈ Icc (-(2 * R_cap)) (2 * R_cap) ∧
           |y 2 - Real.sqrt (1 - y 0 ^ 2 - y 1 ^ 2)| ≤ 4 * δ}
    let toL := (WithLp.equiv 2 (Fin 3 → ℝ)).symm
    have hsub : (⋃ θ ∈ Θ, Metric.ball θ δ) ⊆ (U ∘ toL) '' E_cap := by
      intro x hx
      simp only [Set.mem_iUnion] at hx
      obtain ⟨θ, hθ, hxb⟩ := hx
      rw [Metric.mem_ball, dist_eq_norm] at hxb
      let y_sp : Space 3 := U.symm x
      let y : Fin 3 → ℝ := fun i => y_sp i
      refine ⟨y, ?_, ?_⟩
      · have hUy : U (toL y) = x := by
          have : toL y = y_sp := by ext i; rfl
          rw [this, U.apply_symm_apply]
        have hU_e3 : U (toL ![0, 0, 1]) = θ₀ := by
          change (0 : ℝ) • e₁ + (0 : ℝ) • e₂ + (1 : ℝ) • θ₀ = θ₀; simp
        have hx_dist : ‖x - θ₀‖ ≤ 2 * R_cap := by
          have : x - θ₀ = (x - θ) + (θ - θ₀) := by abel
          rw [this]
          calc ‖(x - θ) + (θ - θ₀)‖ ≤ ‖x - θ‖ + ‖θ - θ₀‖ := norm_add_le _ _
            _ ≤ δ + R_cap := add_le_add hxb.le (hΘ_cap θ hθ)
            _ ≤ 2 * R_cap := by linarith
        have hy_dist : ‖toL y - toL ![0, 0, 1]‖ ≤ 2 * R_cap := by
          rw [← U.norm_map (toL y - toL ![0, 0, 1]), map_sub, hUy, hU_e3]; exact hx_dist
        have hy_sq : y 0 ^ 2 + y 1 ^ 2 + (y 2 - 1) ^ 2 ≤ (2 * R_cap) ^ 2 := by
          have h1 : ‖toL y - toL ![0, 0, 1]‖ ^ 2 ≤ (2 * R_cap) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hy_dist 2
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h1
          simpa [toL, Real.norm_eq_abs, sq_abs] using h1
        have hy0_abs : |y 0| ≤ 2 * R_cap := by
          have : y 0 ^ 2 ≤ (2 * R_cap) ^ 2 := by nlinarith [sq_nonneg (y 1), sq_nonneg (y 2 - 1)]
          rw [← sq_abs] at this; nlinarith [abs_nonneg (y 0)]
        have hy1_abs : |y 1| ≤ 2 * R_cap := by
          have : y 1 ^ 2 ≤ (2 * R_cap) ^ 2 := by nlinarith [sq_nonneg (y 0), sq_nonneg (y 2 - 1)]
          rw [← sq_abs] at this; nlinarith [abs_nonneg (y 1)]
        have hy2_ge : (1 / 2 : ℝ) ≤ y 2 := by
          have : (y 2 - 1) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by nlinarith [sq_nonneg (y 0), sq_nonneg (y 1)]
          nlinarith
        have h1sub_ge : (1 / 2 : ℝ) ≤ 1 - y 0 ^ 2 - y 1 ^ 2 := by nlinarith
        have hrt_ge : (1 / 2 : ℝ) ≤ Real.sqrt (1 - y 0 ^ 2 - y 1 ^ 2) := by
          have : (1 / 2 : ℝ) ^ 2 ≤ 1 - y 0 ^ 2 - y 1 ^ 2 := by nlinarith
          exact Real.le_sqrt_of_sq_le this
        have hθ1 : ‖θ‖ = 1 := by simpa [unitSphere, Metric.mem_sphere] using hΘ_sph θ hθ
        have hx_norm_lo : 1 - δ ≤ ‖x‖ := by
          have : θ = x - (x - θ) := by abel
          have h1 : ‖θ‖ ≤ ‖x‖ + ‖x - θ‖ := by nth_rw 1 [this]; exact norm_sub_le x (x - θ)
          linarith
        have hx_norm_hi : ‖x‖ ≤ 1 + δ := by
          have : x = (x - θ) + θ := by abel
          rw [this]; linarith [norm_add_le (x - θ) θ]
        have hy_norm_eq : ‖toL y‖ = ‖x‖ := by rw [← U.norm_map (toL y), hUy]
        have hysq_eq : y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 = ‖x‖ ^ 2 := by
          rw [← hy_norm_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
          simp [toL, Real.norm_eq_abs, sq_abs]
        have hdiff_sq : |y 2 ^ 2 - (1 - y 0 ^ 2 - y 1 ^ 2)| ≤ 3 * δ := by
          have heq : y 2 ^ 2 - (1 - y 0 ^ 2 - y 1 ^ 2) = ‖x‖ ^ 2 - 1 := by linarith
          rw [heq, abs_le]
          have hlo_sq : (1 - δ) ^ 2 ≤ ‖x‖ ^ 2 := pow_le_pow_left₀ (by linarith) hx_norm_lo 2
          have hhi_sq : ‖x‖ ^ 2 ≤ (1 + δ) ^ 2 := pow_le_pow_left₀ (norm_nonneg x) hx_norm_hi 2
          have hδ_sq_le : δ ^ 2 ≤ δ := by
            rw [sq]; exact mul_le_of_le_one_left hδ_pos.le (by linarith)
          have h1m : 1 - 2 * δ ≤ (1 - δ) ^ 2 := by
            have : (1 - δ) ^ 2 = 1 - 2 * δ + δ ^ 2 := by ring
            linarith [sq_nonneg δ]
          have h1p : (1 + δ) ^ 2 ≤ 1 + 3 * δ := by
            have : (1 + δ) ^ 2 = 1 + 2 * δ + δ ^ 2 := by ring
            linarith
          exact ⟨by linarith, by linarith⟩
        have hrt_sq : Real.sqrt (1 - y 0 ^ 2 - y 1 ^ 2) ^ 2 = 1 - y 0 ^ 2 - y 1 ^ 2 :=
          Real.sq_sqrt (by linarith)
        have hfac : |y 2 - Real.sqrt (1 - y 0 ^ 2 - y 1 ^ 2)| * (y 2 + Real.sqrt (1 - y 0 ^ 2 - y 1 ^ 2)) =
            |y 2 ^ 2 - (1 - y 0 ^ 2 - y 1 ^ 2)| := by
          rw [← abs_of_pos (by linarith : 0 < y 2 + Real.sqrt (1 - y 0 ^ 2 - y 1 ^ 2)), ← abs_mul]
          congr 1
          calc (y 2 - Real.sqrt (1 - y 0 ^ 2 - y 1 ^ 2)) * (y 2 + Real.sqrt (1 - y 0 ^ 2 - y 1 ^ 2))
              = y 2 ^ 2 - Real.sqrt (1 - y 0 ^ 2 - y 1 ^ 2) ^ 2 := by ring
            _ = y 2 ^ 2 - (1 - y 0 ^ 2 - y 1 ^ 2) := by rw [hrt_sq]
        have hy2_diff : |y 2 - Real.sqrt (1 - y 0 ^ 2 - y 1 ^ 2)| ≤ 4 * δ := by
          have hsum_ge1 : 1 ≤ y 2 + Real.sqrt (1 - y 0 ^ 2 - y 1 ^ 2) := by linarith
          have hmul_le : |y 2 - Real.sqrt (1 - y 0 ^ 2 - y 1 ^ 2)| * 1 ≤
              |y 2 - Real.sqrt (1 - y 0 ^ 2 - y 1 ^ 2)| * (y 2 + Real.sqrt (1 - y 0 ^ 2 - y 1 ^ 2)) :=
            mul_le_mul_of_nonneg_left hsum_ge1 (abs_nonneg _)
          linarith
        exact ⟨abs_le.1 hy0_abs, abs_le.1 hy1_abs, hy2_diff⟩
      · change U (toL y) = x
        have : toL y = y_sp := by ext i; rfl
        rw [this, U.apply_symm_apply]
    -- Compute `volume ((U ∘ toL) '' E_cap) = volume E_cap ≤ (4 R_cap)^2 * (8 δ) = 128 R_cap^2 δ`
    have hmp_Uto : MeasurePreserving (U ∘ toL) volume volume :=
      U.measurePreserving.comp (PiLp.volume_preserving_toLp (Fin 3))
    have hemb_Uto : MeasurableEmbedding (U ∘ toL) :=
      U.toHomeomorph.measurableEmbedding.comp
        (PiLp.homeomorph 2 (fun _ : Fin 3 => ℝ)).symm.measurableEmbedding
    let e3 : (Fin 3 → ℝ) ≃ᵐ ℝ × (ℝ × ℝ) := fin3ProdEquiv
    have hmp_e3 : MeasurePreserving e3 volume (volume.prod (volume.prod volume)) :=
      volume_preserving_fin3ProdEquiv
    let E_prod : Set (ℝ × (ℝ × ℝ)) :=
      {p | p.1 ∈ Icc (-(2 * R_cap)) (2 * R_cap) ∧ p.2.1 ∈ Icc (-(2 * R_cap)) (2 * R_cap) ∧
           |p.2.2 - Real.sqrt (1 - p.1 ^ 2 - p.2.1 ^ 2)| ≤ 4 * δ}
    have hE_meas : MeasurableSet E_prod := by
      have h1 : MeasurableSet {p : ℝ × (ℝ × ℝ) | p.1 ∈ Icc (-(2 * R_cap)) (2 * R_cap)} :=
        measurableSet_Icc.preimage measurable_fst
      have h2 : MeasurableSet {p : ℝ × (ℝ × ℝ) | p.2.1 ∈ Icc (-(2 * R_cap)) (2 * R_cap)} :=
        measurableSet_Icc.preimage (measurable_fst.comp measurable_snd)
      have hcont3 : Continuous (fun p : ℝ × (ℝ × ℝ) => |p.2.2 - Real.sqrt (1 - p.1 ^ 2 - p.2.1 ^ 2)|) :=
        continuous_abs.comp ((continuous_snd.comp continuous_snd).sub
          (Real.continuous_sqrt.comp ((continuous_const.sub (continuous_fst.pow 2)).sub
            ((continuous_fst.comp continuous_snd).pow 2))))
      have h3 : MeasurableSet {p : ℝ × (ℝ × ℝ) | |p.2.2 - Real.sqrt (1 - p.1 ^ 2 - p.2.1 ^ 2)| ≤ 4 * δ} :=
        (isClosed_le hcont3 continuous_const).measurableSet
      exact h1.inter (h2.inter h3)
    have hpre_E : e3 ⁻¹' E_prod = E_cap := by
      ext y; simp only [Set.mem_preimage, e3, fin3ProdEquiv_apply, E_prod, E_cap, Set.mem_ofPred_eq]
    have hE_cap_meas : MeasurableSet E_cap := by
      rw [← hpre_E]; exact hE_meas.preimage e3.measurable
    have hvol_img : volume ((U ∘ toL) '' E_cap) = volume E_cap := by
      rw [← hmp_Uto.map_eq, Measure.map_apply hemb_Uto.measurable (hemb_Uto.measurableSet_image.2 hE_cap_meas),
        Set.preimage_image_eq _ hemb_Uto.injective]
    have hvol_E : volume E_cap ≤ ENNReal.ofReal (128 * R_cap ^ 2 * δ) := by
      rw [← hpre_E, hmp_e3.measure_preimage hE_meas.nullMeasurableSet]
      rw [Measure.prod_apply hE_meas]
      calc
        ∫⁻ u₀ : ℝ, (volume.prod volume) (Prod.mk u₀ ⁻¹' E_prod)
          ≤ ∫⁻ u₀ in Icc (-(2 * R_cap)) (2 * R_cap), ENNReal.ofReal (32 * R_cap * δ) := by
            rw [← lintegral_indicator measurableSet_Icc]
            refine lintegral_mono fun u₀ => ?_
            by_cases hu₀ : u₀ ∈ Icc (-(2 * R_cap)) (2 * R_cap)
            · rw [Set.indicator_of_mem hu₀]
              have hs_meas : MeasurableSet (Prod.mk u₀ ⁻¹' E_prod) :=
                hE_meas.preimage (measurable_const.prodMk measurable_id)
              rw [Measure.prod_apply hs_meas]
              calc
                ∫⁻ u₁ : ℝ, volume (Prod.mk u₁ ⁻¹' (Prod.mk u₀ ⁻¹' E_prod))
                  ≤ ∫⁻ u₁ in Icc (-(2 * R_cap)) (2 * R_cap), ENNReal.ofReal (8 * δ) := by
                    rw [← lintegral_indicator measurableSet_Icc]
                    refine lintegral_mono fun u₁ => ?_
                    by_cases hu₁ : u₁ ∈ Icc (-(2 * R_cap)) (2 * R_cap)
                    · rw [Set.indicator_of_mem hu₁]
                      let c0 : ℝ := Real.sqrt (1 - u₀ ^ 2 - u₁ ^ 2)
                      have hsub_u2 : Prod.mk u₁ ⁻¹' (Prod.mk u₀ ⁻¹' E_prod) ⊆ Icc (c0 - 4 * δ) (c0 + 4 * δ) := by
                        intro u₂ hu₂
                        have hle := abs_le.1 hu₂.2.2
                        exact ⟨by dsimp [c0]; linarith, by dsimp [c0]; linarith⟩
                      calc
                        volume (Prod.mk u₁ ⁻¹' (Prod.mk u₀ ⁻¹' E_prod))
                          ≤ volume (Icc (c0 - 4 * δ) (c0 + 4 * δ)) := measure_mono hsub_u2
                        _ = ENNReal.ofReal (8 * δ) := by rw [Real.volume_Icc]; congr 1; ring
                    · rw [Set.indicator_of_notMem hu₁]
                      have hemp : Prod.mk u₁ ⁻¹' (Prod.mk u₀ ⁻¹' E_prod) = ∅ := by
                        ext u₂; simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
                        intro h; exact hu₁ h.2.1
                      rw [hemp, measure_empty]
                _ = ENNReal.ofReal (8 * δ) * volume (Icc (-(2 * R_cap)) (2 * R_cap)) := setLIntegral_const _ _
                _ = ENNReal.ofReal (32 * R_cap * δ) := by
                    rw [Real.volume_Icc, ← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
            · rw [Set.indicator_of_notMem hu₀]
              have hemp : Prod.mk u₀ ⁻¹' E_prod = ∅ := by
                ext p; simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
                intro h; exact hu₀ h.1
              rw [hemp, measure_empty]
        _ = ENNReal.ofReal (32 * R_cap * δ) * volume (Icc (-(2 * R_cap)) (2 * R_cap)) := setLIntegral_const _ _
        _ = ENNReal.ofReal (128 * R_cap ^ 2 * δ) := by
            have hR_pos : 0 < R_cap := lt_of_lt_of_le (by positivity) hRA
            rw [Real.volume_Icc, ← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
    have hineq : ENNReal.ofReal ((Θ.card : ℝ) * δ ^ 3) * B1 ≤ ENNReal.ofReal (128 * R_cap ^ 2 * δ) := by
      rw [← hvol_union]; exact (measure_mono hsub).trans (by rw [hvol_img]; exact hvol_E)
    have hB1_eq : B1 = ENNReal.ofReal b1 := (ENNReal.ofReal_toReal hB1_fin).symm
    rw [hB1_eq, ← ENNReal.ofReal_mul (by positivity)] at hineq
    have hreal : (Θ.card : ℝ) * δ ^ 3 * b1 ≤ 128 * R_cap ^ 2 * δ :=
      (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hineq
    have hcard_le : (Θ.card : ℝ) ≤ (512 / b1) * (R_cap * A_sub) ^ 2 := by
      have h1 : (Θ.card : ℝ) * δ ^ 2 * b1 ≤ 128 * R_cap ^ 2 := by nlinarith
      have hδ2 : δ ^ 2 = (4 * A_sub ^ 2)⁻¹ := by dsimp [δ]; field_simp [hA_pos.ne']; ring
      rw [hδ2] at h1
      have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 4 * A_sub ^ 2 / b1)
      have hlhs : (Θ.card : ℝ) * (4 * A_sub ^ 2)⁻¹ * b1 * (4 * A_sub ^ 2 / b1) = (Θ.card : ℝ) := by
        field_simp [hA_pos.ne', hb1_pos.ne']
      have hrhs : 128 * R_cap ^ 2 * (4 * A_sub ^ 2 / b1) = (512 / b1) * (R_cap * A_sub) ^ 2 := by ring
      rw [hlhs, hrhs] at h2
      exact h2
    have hCge : 512 / b1 ≤ C_pack := by
      have h1 : 20000 / b1 ≤ C_pack := le_max_left _ _
      have h2 : 512 / b1 ≤ 20000 / b1 := div_le_div_of_nonneg_right (by norm_num) hb1_pos.le
      exact h2.trans h1
    exact hcard_le.trans (mul_le_mul_of_nonneg_right hCge (sq_nonneg _))

/-- Smooth spherical partition of unity `{λ_θ}_{θ ∈ Θ}` with uniform scaled derivative bounds
`‖iteratedFDeriv ℝ j (lam_fn θ) u‖ ≤ C_lam j * A ^ j` for all `j ≤ N` and `u ∈ unitSphere 3`
(for `A ≥ 20`, serving both Lemma 6.1 and Lemma 6.2). -/
lemma exists_sphere_partition_of_unity_deriv (N : ℕ) :
    ∃ C_lam : ℕ → ℝ, (∀ j, 0 < C_lam j) ∧
      ∀ (A : ℝ) (Θ : Finset (Space 3)),
        20 ≤ A → IsMaximalSeparated (1 / A) Θ →
        ∃ lam_fn : Space 3 → Space 3 → ℝ,
          (∀ θ ∈ Θ, ContDiff ℝ (∞ : WithTop ℕ∞) (lam_fn θ)) ∧
          (∀ θ ∈ Θ, ∀ x : Space 3, 0 ≤ lam_fn θ x ∧ lam_fn θ x ≤ 1) ∧
          (∀ ω_sph ∈ unitSphere 3, ∑ θ ∈ Θ, (lam_fn θ ω_sph) ^ 2 = 1) ∧
          (∀ θ ∈ Θ, ∀ x : Space 3, 2 / A ≤ ‖x - θ‖ → lam_fn θ x = 0) ∧
          (∀ j ≤ N, ∀ θ ∈ Θ, ∀ u ∈ unitSphere 3,
            ‖iteratedFDeriv ℝ j (lam_fn θ) u‖ ≤ C_lam j * A ^ j) := by
  obtain ⟨C_pack, hC_pack_pos, hPack⟩ := sphere_cap_packing_le
  let bumpCap : ContDiffBump (0 : ℝ) := ⟨1, 4, by norm_num, by norm_num⟩
  let bumpZero : ContDiffBump (0 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  -- Fixed unit-scale bump `ψ₀(y) = bumpCap (‖y‖²)` on `Space 3`
  let ψ₀ : Space 3 → ℝ := fun y => bumpCap (‖y‖ ^ 2)
  have hψ₀_cd : ContDiff ℝ (∞ : WithTop ℕ∞) ψ₀ :=
    bumpCap.contDiff.comp (contDiff_id.norm_sq ℝ)
  have hψ₀_supp : HasCompactSupport ψ₀ := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Space 3) 2) ?_
    intro y hy
    simp only [Function.mem_support, ne_eq, ψ₀] at hy
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra hgt; push Not at hgt
    have h4 : 4 ≤ ‖y‖ ^ 2 := by nlinarith
    have hz : bumpCap (‖y‖ ^ 2) = 0 := bumpCap.zero_of_le_dist (by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)]; dsimp [bumpCap]; linarith)
    exact hy hz
  have hψ₀_bdd : ∀ j : ℕ, ∃ M : ℝ, 1 ≤ M ∧ ∀ y : Space 3, ‖iteratedFDeriv ℝ j ψ₀ y‖ ≤ M := by
    intro j
    have hsupp_j : HasCompactSupport (iteratedFDeriv ℝ j ψ₀) := hψ₀_supp.iteratedFDeriv j
    obtain ⟨M, hM⟩ := hsupp_j.exists_bound_of_continuous
      (hψ₀_cd.continuous_iteratedFDeriv (by simp : (j : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞)))
    exact ⟨max M 1, le_max_right _ _, fun y => (hM y).trans (le_max_left _ _)⟩
  let M_ψ : ℕ → ℝ := fun j => Classical.choose (hψ₀_bdd j)
  have hM_ψ : ∀ j, 1 ≤ M_ψ j ∧ ∀ y : Space 3, ‖iteratedFDeriv ℝ j ψ₀ y‖ ≤ M_ψ j :=
    fun j => Classical.choose_spec (hψ₀_bdd j)
  let M_ψ_max : ℝ := (Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.2 (Nat.succ_pos _)⟩ M_ψ
  have hMψm_ge1 : 1 ≤ M_ψ_max := le_trans (hM_ψ 0).1
    (Finset.le_sup' M_ψ (Finset.mem_range.2 (Nat.succ_pos _)))
  -- Bound on overlap count `K_ov` of `(1/A)`-separated centers within `3/A` of `u ∈ 𝕊²`
  let K_ov : ℝ := C_pack * 9 + 1
  have hKov_ge1 : 1 ≤ K_ov := by dsimp [K_ov]; linarith [hC_pack_pos]
  -- Smoothness and uniform derivative bounds of `invSqrt(t) = (Real.sqrt t)⁻¹` on `[1/2, K_ov + 1]`
  let invSqrt : ℝ → ℝ := fun t => (Real.sqrt t)⁻¹
  have hinvS_cd : ContDiffOn ℝ (∞ : WithTop ℕ∞) invSqrt (Ioi (0 : ℝ)) := fun t ht =>
    ((Real.contDiffAt_sqrt ht.ne').inv (Real.sqrt_pos.2 ht).ne').contDiffWithinAt
  have hinvS_bdd : ∀ j : ℕ, ∃ M : ℝ, 1 ≤ M ∧ ∀ t ∈ Icc (1 / 2 : ℝ) (K_ov + 1),
      ‖iteratedFDeriv ℝ j invSqrt t‖ ≤ M := by
    intro j
    have hcont : ContinuousOn (iteratedFDeriv ℝ j invSqrt) (Icc (1 / 2 : ℝ) (K_ov + 1)) := by
      intro t ht
      have hopen : IsOpen (Ioi (0 : ℝ)) := isOpen_Ioi
      have hmem : t ∈ Ioi (0 : ℝ) := lt_of_lt_of_le (by norm_num) ht.1
      exact ((hinvS_cd.contDiffAt (hopen.mem_nhds hmem)).continuousAt_iteratedFDeriv
        (by simp : (j : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))).continuousWithinAt
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
    exact ⟨max M 1, le_max_right _ _, fun t ht => (hM t ht).trans (le_max_left _ _)⟩
  let M_is : ℕ → ℝ := fun j => Classical.choose (hinvS_bdd j)
  have hM_is : ∀ j, 1 ≤ M_is j ∧ ∀ t ∈ Icc (1 / 2 : ℝ) (K_ov + 1),
      ‖iteratedFDeriv ℝ j invSqrt t‖ ≤ M_is j := fun j => Classical.choose_spec (hinvS_bdd j)
  let M_is_max : ℝ := (Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.2 (Nat.succ_pos _)⟩ M_is
  have hMism_ge1 : 1 ≤ M_is_max := le_trans (hM_is 0).1
    (Finset.le_sup' M_is (Finset.mem_range.2 (Nat.succ_pos _)))
  -- Explicit uniform constants for `S` and `lam_fn`
  let C_S : ℕ → ℝ := fun j => K_ov * ((2 : ℝ) ^ j * M_ψ_max ^ 2)
  let C_S_max : ℝ := (Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.2 (Nat.succ_pos _)⟩ C_S
  have hCSm_ge1 : 1 ≤ C_S_max := by
    have h0 : 1 ≤ C_S 0 := by dsimp [C_S]; nlinarith
    exact h0.trans (Finset.le_sup' C_S (Finset.mem_range.2 (Nat.succ_pos _)))
  let C_invS : ℕ → ℝ := fun j => (j.factorial : ℝ) * M_is_max * C_S_max ^ j
  let C_lam : ℕ → ℝ := fun j =>
    ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * M_ψ_max * C_invS (j - i) + 1
  have hC_lam_pos : ∀ j : ℕ, 0 < C_lam j := fun j => by
    dsimp [C_lam]
    have hnn : 0 ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * M_ψ_max * C_invS (j - i) :=
      Finset.sum_nonneg fun i _ => by dsimp [C_invS]; positivity
    linarith
  refine ⟨C_lam, hC_lam_pos, ?_⟩
  intro A Θ hA hΘ
  have hA_pos : 0 < A := by linarith
  have hA_ge1 : 1 ≤ A := by linarith
  let φ_cap : Space 3 → Space 3 → ℝ := fun θ x => ψ₀ (A • (x - θ))
  have hφ_eq : ∀ θ x, φ_cap θ x = bumpCap (A ^ 2 * ‖x - θ‖ ^ 2) := fun θ x => by
    dsimp [φ_cap, ψ₀]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hA_pos, mul_pow]
  have hφ_cd : ∀ θ : Space 3, ContDiff ℝ (∞ : WithTop ℕ∞) (φ_cap θ) := fun θ =>
    hψ₀_cd.comp ((contDiff_id.sub contDiff_const).const_smul A)
  have hφ_deriv : ∀ j ≤ N, ∀ θ x : Space 3,
      ‖iteratedFDeriv ℝ j (φ_cap θ) x‖ ≤ M_ψ_max * A ^ j := by
    intro j hj θ x
    let L_A : Space 3 →L[ℝ] Space 3 := A • ContinuousLinearMap.id ℝ (Space 3)
    have hL_norm : ‖L_A‖ ≤ A := by
      dsimp [L_A]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hA_pos]
      calc A * ‖ContinuousLinearMap.id ℝ (Space 3)‖ ≤ A * 1 :=
            mul_le_mul_of_nonneg_left (ContinuousLinearMap.norm_id_le) hA_pos.le
        _ = A := mul_one A
    let g_tr : Space 3 → ℝ := fun z => ψ₀ (z + (-(A • θ)))
    have hg_cd : ContDiff ℝ (∞ : WithTop ℕ∞) g_tr := hψ₀_cd.comp (contDiff_id.add contDiff_const)
    have hrew : φ_cap θ = g_tr ∘ L_A := by
      ext y; simp [φ_cap, g_tr, L_A, sub_eq_add_neg]
    rw [hrew, L_A.iteratedFDeriv_comp_right hg_cd x (by simp : (j : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))]
    have hle := ContinuousMultilinearMap.norm_compContinuousLinearMap_le
      (iteratedFDeriv ℝ j g_tr (L_A x)) (fun _ : Fin j => L_A)
    have hprod : (∏ _i : Fin j, ‖L_A‖) ≤ A ^ j := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact pow_le_pow_left₀ (norm_nonneg _) hL_norm j
    have hg_fd : iteratedFDeriv ℝ j g_tr (L_A x) = iteratedFDeriv ℝ j ψ₀ (L_A x + -(A • θ)) := by
      dsimp [g_tr]
      exact iteratedFDeriv_comp_add_right j (-(A • θ)) (f := ψ₀) (L_A x)
    have h1 : ‖iteratedFDeriv ℝ j g_tr (L_A x)‖ ≤ M_ψ_max := by
      rw [hg_fd]
      exact ((hM_ψ j).2 (L_A x + -(A • θ))).trans
        (Finset.le_sup' M_ψ (Finset.mem_range.2 (by omega)))
    exact hle.trans (mul_le_mul h1 hprod (by positivity) (by linarith))
  have hφ_sq_deriv : ∀ j ≤ N, ∀ θ x : Space 3,
      ‖iteratedFDeriv ℝ j (fun y => (φ_cap θ y) ^ 2) x‖ ≤ (2 : ℝ) ^ j * M_ψ_max ^ 2 * A ^ j := by
    intro j hj θ x
    have hsq : (fun y => (φ_cap θ y) ^ 2) = fun y => φ_cap θ y * φ_cap θ y := by ext y; ring
    rw [hsq]
    have hmul := norm_iteratedFDeriv_mul_le (hφ_cd θ) (hφ_cd θ) x
      (by simp : (j : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))
    refine hmul.trans ?_
    calc
      ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) *
          ‖iteratedFDeriv ℝ i (φ_cap θ) x‖ * ‖iteratedFDeriv ℝ (j - i) (φ_cap θ) x‖
        ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) *
            (M_ψ_max * A ^ i) * (M_ψ_max * A ^ (j - i)) := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hi_le : i ≤ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
          exact mul_le_mul (mul_le_mul_of_nonneg_left (hφ_deriv i (by omega) θ x) (Nat.cast_nonneg _))
            (hφ_deriv (j - i) (by omega) θ x) (norm_nonneg _) (by positivity)
      _ = (∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ)) * (M_ψ_max ^ 2 * A ^ j) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i hi => ?_
          have hi_le : i ≤ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
          have hpow : A ^ i * A ^ (j - i) = A ^ j := by rw [← pow_add, Nat.add_sub_cancel' hi_le]
          calc _ = (j.choose i : ℝ) * (M_ψ_max ^ 2 * (A ^ i * A ^ (j - i))) := by ring
            _ = _ := by rw [hpow]
      _ = (2 : ℝ) ^ j * M_ψ_max ^ 2 * A ^ j := by
          have hsum2 : (∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ)) = (2 : ℝ) ^ j := by
            exact_mod_cast Nat.sum_range_choose j
          rw [hsum2]; ring
  let S : Space 3 → ℝ := fun x => ∑ θ ∈ Θ, (φ_cap θ x) ^ 2
  have hS_cd : ContDiff ℝ (∞ : WithTop ℕ∞) S := ContDiff.sum fun θ _ => (hφ_cd θ).pow 2
  have hS_nn : ∀ x, 0 ≤ S x := fun x => Finset.sum_nonneg fun θ _ => sq_nonneg _
  let S_glob : Space 3 → ℝ := fun x => S x + bumpZero (S x)
  have hSglob_cd : ContDiff ℝ (∞ : WithTop ℕ∞) S_glob := hS_cd.add (bumpZero.contDiff.comp hS_cd)
  have hSglob_pos : ∀ x : Space 3, 0 < S_glob x := by
    intro x; dsimp [S_glob]
    by_cases hle : S x ≤ 1 / 4
    · have hb1 : bumpZero (S x) = 1 := bumpZero.one_of_mem_closedBall (by
        rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg (hS_nn x)]; exact hle)
      linarith [hS_nn x]
    · linarith [bumpZero.nonneg (x := S x)]
  have hS_ge1_sph : ∀ u ∈ unitSphere 3, 1 ≤ S u := by
    intro u hu
    obtain ⟨θ₀, hθ₀_mem, hdist⟩ := hΘ.2.2 u hu
    have hsq_lt : A ^ 2 * ‖u - θ₀‖ ^ 2 ≤ 1 := by
      have h1 : A * ‖u - θ₀‖ < 1 := by have := (lt_div_iff₀' hA_pos).1 hdist; linarith
      calc A ^ 2 * ‖u - θ₀‖ ^ 2 = (A * ‖u - θ₀‖) ^ 2 := by ring
        _ ≤ 1 := by nlinarith [mul_nonneg hA_pos.le (norm_nonneg (u - θ₀))]
    have hφ1 : φ_cap θ₀ u = 1 := by
      rw [hφ_eq]
      exact bumpCap.one_of_mem_closedBall (by
        rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]; exact hsq_lt)
    have hsingle : (φ_cap θ₀ u) ^ 2 ≤ S u :=
      Finset.single_le_sum (fun θ _ => sq_nonneg (φ_cap θ u)) hθ₀_mem
    rwa [hφ1, one_pow] at hsingle
  have hSglob_eq_S : ∀ u ∈ unitSphere 3, S_glob u = S u := by
    intro u hu; dsimp [S_glob]
    have hge := hS_ge1_sph u hu
    have hb0 : bumpZero (S u) = 0 := bumpZero.zero_of_le_dist (by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by linarith)]; dsimp [bumpZero]; linarith)
    linarith
  let lam_fn : Space 3 → Space 3 → ℝ := fun θ x => φ_cap θ x * invSqrt (S_glob x)
  refine ⟨lam_fn, ?_, ?_, ?_, ?_, ?_⟩
  · intro θ _
    refine (hφ_cd θ).mul ?_
    rw [contDiff_iff_contDiffAt]
    intro x
    exact ((Real.contDiffAt_sqrt (hSglob_pos x).ne').inv
      (Real.sqrt_pos.2 (hSglob_pos x)).ne').comp x hSglob_cd.contDiffAt
  · intro θ hθ x
    have hrt_pos : 0 < Real.sqrt (S_glob x) := Real.sqrt_pos.2 (hSglob_pos x)
    have hφ_nn : 0 ≤ φ_cap θ x := by rw [hφ_eq]; exact bumpCap.nonneg
    dsimp [lam_fn, invSqrt]
    rw [← div_eq_mul_inv]
    refine ⟨div_nonneg hφ_nn hrt_pos.le, ?_⟩
    rw [div_le_one hrt_pos]
    have hle_S : (φ_cap θ x) ^ 2 ≤ S_glob x :=
      (Finset.single_le_sum (fun θ' _ => sq_nonneg (φ_cap θ' x)) hθ).trans
        (by dsimp [S_glob]; linarith [bumpZero.nonneg (x := S x)])
    have hsq : (φ_cap θ x) ^ 2 ≤ (Real.sqrt (S_glob x)) ^ 2 := by
      rwa [Real.sq_sqrt (hSglob_pos x).le]
    nlinarith
  · intro u hu
    have hS_pos : 0 < S u := lt_of_lt_of_le zero_lt_one (hS_ge1_sph u hu)
    have hterm : ∀ θ ∈ Θ, (lam_fn θ u) ^ 2 = (φ_cap θ u) ^ 2 / S u := by
      intro θ _
      dsimp [lam_fn, invSqrt]
      rw [← div_eq_mul_inv, div_pow, hSglob_eq_S u hu, Real.sq_sqrt hS_pos.le]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_div]
    exact div_self hS_pos.ne'
  · intro θ _ x hdist
    have hge4 : 4 ≤ A ^ 2 * ‖x - θ‖ ^ 2 := by
      have h1 : 2 ≤ A * ‖x - θ‖ := by have := (div_le_iff₀' hA_pos).1 hdist; linarith
      calc (4 : ℝ) = 2 ^ 2 := by norm_num
        _ ≤ (A * ‖x - θ‖) ^ 2 := by nlinarith
        _ = A ^ 2 * ‖x - θ‖ ^ 2 := by ring
    have h0 : φ_cap θ x = 0 := by
      rw [hφ_eq]
      exact bumpCap.zero_of_le_dist (by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]; dsimp [bumpCap]; linarith)
    simp [lam_fn, h0]
  · -- Derivative bound `‖iteratedFDeriv ℝ j (lam_fn θ) u‖ ≤ C_lam j * A ^ j`
    intro j hj θ _ u hu
    -- Nearby centers `Θ_near = {θ' ∈ Θ | ‖θ' - u‖ ≤ 3 / A}` have cardinality `≤ K_ov`
    let Θ_near : Finset (Space 3) := Θ.filter (fun θ' => ‖θ' - u‖ ≤ 3 / A)
    have hΘn_card : (Θ_near.card : ℝ) ≤ K_ov := by
      have hpk := hPack A (3 / A) u Θ_near hA (by rw [div_le_div_iff₀ hA_pos hA_pos]; linarith) hu
        (fun θ' hθ' => hΘ.1 θ' (Finset.mem_filter.1 hθ').1)
        (fun θ₁ h₁ θ₂ h₂ hne => hΘ.2.1 θ₁ (Finset.mem_filter.1 h₁).1 θ₂ (Finset.mem_filter.1 h₂).1 hne)
        (fun θ' hθ' => (Finset.mem_filter.1 hθ').2)
      have hmul3 : (3 / A * A) ^ 2 = 9 := by field_simp [hA_pos.ne']; norm_num
      rw [hmul3] at hpk
      dsimp [K_ov]; linarith
    -- On `Metric.ball u (1 / A)`, `S y = ∑ θ' ∈ Θ_near, (φ_cap θ' y)^2`
    have hS_loc : S =ᶠ[nhds u] fun y => ∑ θ' ∈ Θ_near, (φ_cap θ' y) ^ 2 := by
      filter_upwards [Metric.ball_mem_nhds u (div_pos one_pos hA_pos)] with y hy
      rw [Metric.mem_ball, dist_eq_norm] at hy
      dsimp [S]
      refine (Finset.sum_subset (Finset.filter_subset _ Θ) fun θ' hθ' hnot => ?_).symm
      have hfar : 3 / A < ‖θ' - u‖ := by
        by_contra hle; push Not at hle; exact hnot (Finset.mem_filter.2 ⟨hθ', hle⟩)
      have h2A : 2 / A ≤ ‖y - θ'‖ := by
        have htri : ‖θ' - u‖ ≤ ‖y - u‖ + ‖y - θ'‖ := by
          have : θ' - u = (y - u) - (y - θ') := by abel
          rw [this]; exact norm_sub_le _ _
        have hsum3 : 1 / A + 2 / A = 3 / A := by ring
        linarith
      have hge4 : 4 ≤ A ^ 2 * ‖y - θ'‖ ^ 2 := by
        have h1 : 2 ≤ A * ‖y - θ'‖ := by have := (div_le_iff₀' hA_pos).1 h2A; linarith
        calc (4 : ℝ) = 2 ^ 2 := by norm_num
          _ ≤ (A * ‖y - θ'‖) ^ 2 := by nlinarith
          _ = A ^ 2 * ‖y - θ'‖ ^ 2 := by ring
      have h0 : φ_cap θ' y = 0 := by
        rw [hφ_eq]
        exact bumpCap.zero_of_le_dist (by
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]; dsimp [bumpCap]; linarith)
      simp [h0]
    -- Also `S_glob =ᶠ[nhds u] S` since `S u ≥ 1 > 1 / 2`
    have hSglob_loc : S_glob =ᶠ[nhds u] S := by
      have hopen : IsOpen {y : Space 3 | (1 / 2 : ℝ) < S y} :=
        isOpen_lt continuous_const hS_cd.continuous
      have hmem_u : u ∈ {y : Space 3 | (1 / 2 : ℝ) < S y} := by
        change (1 / 2 : ℝ) < S u; linarith [hS_ge1_sph u hu]
      filter_upwards [hopen.mem_nhds hmem_u] with y hy
      dsimp [S_glob]
      have hb0 : bumpZero (S y) = 0 := bumpZero.zero_of_le_dist (by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (by linarith)]; dsimp [bumpZero]; linarith)
      linarith
    have hS_u_range : S_glob u ∈ Icc (1 / 2 : ℝ) (K_ov + 1) := by
      rw [hSglob_eq_S u hu]
      refine ⟨by linarith [hS_ge1_sph u hu], ?_⟩
      have hSu_eq : S u = ∑ θ' ∈ Θ_near, (φ_cap θ' u) ^ 2 := hS_loc.self_of_nhds
      rw [hSu_eq]
      have hterm1 : ∀ θ' ∈ Θ_near, (φ_cap θ' u) ^ 2 ≤ 1 := fun θ' _ => by
        rw [hφ_eq]
        have hle1 : bumpCap (A ^ 2 * ‖u - θ'‖ ^ 2) ≤ 1 := bumpCap.le_one
        have hnn : 0 ≤ bumpCap (A ^ 2 * ‖u - θ'‖ ^ 2) := bumpCap.nonneg
        nlinarith
      calc
        ∑ θ' ∈ Θ_near, (φ_cap θ' u) ^ 2 ≤ ∑ _θ' ∈ Θ_near, (1 : ℝ) := Finset.sum_le_sum hterm1
        _ = (Θ_near.card : ℝ) := by simp
        _ ≤ K_ov + 1 := by linarith
    -- Derivative bound for `S_glob` at `u`
    have hSglob_deriv : ∀ l ≤ N, ‖iteratedFDeriv ℝ l S_glob u‖ ≤ C_S l * A ^ l := by
      intro l hl
      have hEq := hSglob_loc.trans hS_loc
      rw [(Filter.EventuallyEq.iteratedFDeriv ℝ hEq l).self_of_nhds]
      have hsum_fd : iteratedFDeriv ℝ l (fun y => ∑ θ' ∈ Θ_near, (φ_cap θ' y) ^ 2) u =
          ∑ θ' ∈ Θ_near, iteratedFDeriv ℝ l (fun y => (φ_cap θ' y) ^ 2) u := by
        induction Θ_near using Finset.induction_on with
        | empty =>
          simp only [Finset.sum_empty]
          cases l with
          | zero => ext m; simp
          | succ l' => rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero l')]; rfl
        | insert a s ha ih =>
          have hfn : (fun y => ∑ θ' ∈ insert a s, (φ_cap θ' y) ^ 2) =
              fun y => (φ_cap a y) ^ 2 + ∑ θ' ∈ s, (φ_cap θ' y) ^ 2 := by
            ext y; rw [Finset.sum_insert ha]
          rw [hfn, Finset.sum_insert ha, ← ih]
          exact iteratedFDeriv_add_apply (((hφ_cd a).pow 2).contDiffAt.of_le (by simp))
            ((ContDiff.sum fun θ' _ => (hφ_cd θ').pow 2).contDiffAt.of_le (by simp))
      rw [hsum_fd]
      calc
        ‖∑ θ' ∈ Θ_near, iteratedFDeriv ℝ l (fun y => (φ_cap θ' y) ^ 2) u‖
          ≤ ∑ θ' ∈ Θ_near, ‖iteratedFDeriv ℝ l (fun y => (φ_cap θ' y) ^ 2) u‖ := norm_sum_le _ _
        _ ≤ ∑ _θ' ∈ Θ_near, ((2 : ℝ) ^ l * M_ψ_max ^ 2 * A ^ l) :=
            Finset.sum_le_sum fun θ' _ => hφ_sq_deriv l hl θ' u
        _ = (Θ_near.card : ℝ) * ((2 : ℝ) ^ l * M_ψ_max ^ 2 * A ^ l) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ K_ov * ((2 : ℝ) ^ l * M_ψ_max ^ 2 * A ^ l) :=
            mul_le_mul_of_nonneg_right hΘn_card (by positivity)
        _ = C_S l * A ^ l := by dsimp [C_S]; ring
    -- Derivative bound for `invSqrt ∘ S_glob` at `u` via `norm_iteratedFDerivWithin_comp_le`
    have hinvS_comp_deriv : ∀ l ≤ N, ‖iteratedFDeriv ℝ l (invSqrt ∘ S_glob) u‖ ≤ C_invS l * A ^ l := by
      intro l hl
      have hopen : IsOpen (Ioi (0 : ℝ)) := isOpen_Ioi
      have hmaps : Set.MapsTo S_glob Set.univ (Ioi (0 : ℝ)) := fun y _ => hSglob_pos y
      rw [← iteratedFDerivWithin_univ]
      have hle := norm_iteratedFDerivWithin_comp_le hinvS_cd hSglob_cd.contDiffOn
        (by simp : (l : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞)) hopen.uniqueDiffOn uniqueDiffOn_univ
        hmaps (Set.mem_univ u)
        (C := M_is_max) (D := C_S_max * A)
        (fun i hi => by
          rw [iteratedFDerivWithin_of_isOpen i hopen (hSglob_pos u)]
          have hiN : i ≤ N := by omega
          exact ((hM_is i).2 (S_glob u) hS_u_range).trans
            (Finset.le_sup' M_is (Finset.mem_range.2 (by omega))))
        (fun i hi1 hi => by
          rw [iteratedFDerivWithin_univ]
          have hiN : i ≤ N := by omega
          have h1 := hSglob_deriv i hiN
          have hCS_le : C_S i ≤ C_S_max := Finset.le_sup' C_S (Finset.mem_range.2 (by omega))
          have hpow : C_S_max ≤ C_S_max ^ i := by
            calc C_S_max = C_S_max ^ 1 := (pow_one _).symm
              _ ≤ C_S_max ^ i := pow_le_pow_right₀ hCSm_ge1 hi1
          calc ‖iteratedFDeriv ℝ i S_glob u‖ ≤ C_S i * A ^ i := h1
            _ ≤ C_S_max * A ^ i := mul_le_mul_of_nonneg_right hCS_le (by positivity)
            _ ≤ C_S_max ^ i * A ^ i := mul_le_mul_of_nonneg_right hpow (by positivity)
            _ = (C_S_max * A) ^ i := (mul_pow _ _ _).symm)
      rw [mul_pow] at hle
      calc _ ≤ (l.factorial : ℝ) * M_is_max * (C_S_max ^ l * A ^ l) := hle
        _ = C_invS l * A ^ l := by dsimp [C_invS]; ring
    -- Product rule for `lam_fn θ = φ_cap θ * (invSqrt ∘ S_glob)`
    have hcomp_cd : ContDiff ℝ (∞ : WithTop ℕ∞) (invSqrt ∘ S_glob) := by
      rw [contDiff_iff_contDiffAt]
      intro x
      exact (hinvS_cd.contDiffAt (isOpen_Ioi.mem_nhds (hSglob_pos x))).comp x hSglob_cd.contDiffAt
    have hlam_eq : lam_fn θ = fun y => φ_cap θ y * (invSqrt ∘ S_glob) y := rfl
    rw [hlam_eq]
    have hprod := norm_iteratedFDeriv_mul_le (hφ_cd θ) hcomp_cd u
      (by simp : (j : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))
    refine hprod.trans ?_
    calc
      ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) *
          ‖iteratedFDeriv ℝ i (φ_cap θ) u‖ * ‖iteratedFDeriv ℝ (j - i) (invSqrt ∘ S_glob) u‖
        ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) *
            (M_ψ_max * A ^ i) * (C_invS (j - i) * A ^ (j - i)) := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hi_le : i ≤ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
          exact mul_le_mul (mul_le_mul_of_nonneg_left (hφ_deriv i (by omega) θ u) (Nat.cast_nonneg _))
            (hinvS_comp_deriv (j - i) (by omega)) (norm_nonneg _) (by positivity)
      _ = (∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * M_ψ_max * C_invS (j - i)) * A ^ j := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i hi => ?_
          have hi_le : i ≤ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
          have hpow : A ^ i * A ^ (j - i) = A ^ j := by rw [← pow_add, Nat.add_sub_cancel' hi_le]
          calc _ = ((j.choose i : ℝ) * M_ψ_max * C_invS (j - i)) * (A ^ i * A ^ (j - i)) := by ring
            _ = _ := by rw [hpow]
      _ ≤ C_lam j * A ^ j := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          dsimp [C_lam]; linarith

/-! ### Module B1c: Linear Frame-Scaling `L^1` Invariance & Lemma 6.1 (Single-Cap `L^1` Bound) -/

/-- Exact `L^1` invariance of `invFourierTransform` under orthonormal rotation `U`,
diagonal scaling `D_ε(w) = (w 0, ε w 1, ε w 2)` (`ε > 0`), and modulation `ePhase (-⟨v, ξ⟩)`. -/
private lemma eLpNorm_invFourierTransform_frame_scale
    (U : Space 3 ≃ₗᵢ[ℝ] Space 3) {ε : ℝ} (hε : 0 < ε) (v : Space 3)
    (F G : Space 3 → ℂ)
    (hF_int : Integrable F volume)
    (hG_eq : ∀ w : Space 3,
      let D_w : Space 3 := (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![w 0, ε * w 1, ε * w 2]
      G (U D_w) = F w * ePhase (-(inner ℝ v (U D_w)))) :
    eLpNorm (invFourierTransform G) 1 volume =
      eLpNorm (invFourierTransform F) 1 volume := by
  let toL := (WithLp.equiv 2 (Fin 3 → ℝ)).symm
  let D_map : Space 3 → Space 3 := fun w => toL ![w 0, ε * w 1, ε * w 2]
  -- Scaling of `volume` on `ℝ × (ℝ × ℝ)` under `S2(a, b, c) = (a, ε b, ε c)`
  let S2 : ℝ × (ℝ × ℝ) → ℝ × (ℝ × ℝ) := fun p => (p.1, (ε * p.2.1, ε * p.2.2))
  have hS2_map : Measure.map S2 (volume.prod (volume.prod volume)) =
      ENNReal.ofReal (ε⁻¹ ^ 2) • (volume.prod (volume.prod volume)) := by
    have hsc : Measure.map (fun t : ℝ => ε * t) (volume : Measure ℝ) =
        ENNReal.ofReal |ε⁻¹| • (volume : Measure ℝ) := Real.map_volume_mul_left hε.ne'
    rw [abs_of_pos (inv_pos.2 hε)] at hsc
    have hprod2 : Measure.map (Prod.map (fun t : ℝ => ε * t) (fun t : ℝ => ε * t))
        (volume.prod volume) = ENNReal.ofReal (ε⁻¹ ^ 2) • (volume.prod volume) := by
      rw [← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop), hsc,
        Measure.prod_smul_left, Measure.prod_smul_right, smul_smul, ← ENNReal.ofReal_mul (inv_nonneg.2 hε.le), sq]
    change Measure.map (Prod.map id (Prod.map (fun t : ℝ => ε * t) (fun t : ℝ => ε * t)))
        (volume.prod (volume.prod volume)) = _
    rw [← Measure.map_prod_map _ _ measurable_id (by fun_prop), Measure.map_id, hprod2,
      Measure.prod_smul_right]
  have hS2_emb : MeasurableEmbedding S2 :=
    ((Homeomorph.refl ℝ).prodCongr ((Homeomorph.mulLeft₀ ε hε.ne').prodCongr
      (Homeomorph.mulLeft₀ ε hε.ne'))).measurableEmbedding
  -- Volume scaling for `D_map` via `fin3ProdEquiv`: `∫ f(ξ) dξ = ε^2 ∫ f(D_map w) dw`
  have hD_int_scale : ∀ (f : Space 3 → ℂ),
      (∫ ξ : Space 3, f ξ) = (ε ^ 2 : ℝ) • ∫ w : Space 3, f (D_map w) := by
    intro f
    have hmp_to := PiLp.volume_preserving_toLp (Fin 3)
    have hemb_to : MeasurableEmbedding toL := (PiLp.homeomorph 2 (fun _ : Fin 3 => ℝ)).symm.measurableEmbedding
    have h1 := hmp_to.integral_comp hemb_to f
    have h2 := hmp_to.integral_comp hemb_to (fun w => f (D_map w))
    rw [← h1, ← h2]
    have he3_1 := volume_preserving_fin3ProdEquiv.integral_comp fin3ProdEquiv.measurableEmbedding
      (fun p : ℝ × (ℝ × ℝ) => f (toL (fin3ProdEquiv.symm p)))
    have he3_2 := volume_preserving_fin3ProdEquiv.integral_comp fin3ProdEquiv.measurableEmbedding
      (fun p : ℝ × (ℝ × ℝ) => f (D_map (toL (fin3ProdEquiv.symm p))))
    have hid1 : (∫ q : Fin 3 → ℝ, f (toL (fin3ProdEquiv.symm (fin3ProdEquiv q)))) =
        ∫ q : Fin 3 → ℝ, f (WithLp.toLp 2 q) := by
      congr 1; ext q; rw [fin3ProdEquiv.symm_apply_apply]; rfl
    have hid2 : (∫ q : Fin 3 → ℝ, f (D_map (toL (fin3ProdEquiv.symm (fin3ProdEquiv q))))) =
        ∫ q : Fin 3 → ℝ, f (D_map (WithLp.toLp 2 q)) := by
      simp [fin3ProdEquiv.symm_apply_apply]; rfl
    rw [← hid1, he3_1, ← hid2, he3_2]
    let g : ℝ × (ℝ × ℝ) → ℂ := fun p => f (toL (fin3ProdEquiv.symm p))
    have hg2 : (fun p : ℝ × (ℝ × ℝ) => f (D_map (toL (fin3ProdEquiv.symm p)))) =
        fun p => g (S2 p) := by
      ext ⟨a, b, c⟩; dsimp [g, D_map, S2]; congr 2; ext i; fin_cases i <;> rfl
    rw [hg2]
    have hint_map := hS2_emb.integral_map (μ := volume.prod (volume.prod volume)) g
    rw [hS2_map, integral_smul_measure, ENNReal.toReal_ofReal (sq_nonneg _)] at hint_map
    rw [← hint_map, smul_smul, inv_pow, mul_inv_cancel₀ (pow_ne_zero 2 hε.ne'), one_smul]
  have hD_lint_scale : ∀ (f : Space 3 → ℝ≥0∞), Measurable f →
      (∫⁻ ξ : Space 3, f ξ) = ENNReal.ofReal (ε ^ 2) * ∫⁻ w : Space 3, f (D_map w) := by
    intro f hf
    have hmp_to := PiLp.volume_preserving_toLp (Fin 3)
    have hemb_to : MeasurableEmbedding toL := (PiLp.homeomorph 2 (fun _ : Fin 3 => ℝ)).symm.measurableEmbedding
    have h1 := hmp_to.lintegral_comp_emb hemb_to f
    have h2 := hmp_to.lintegral_comp_emb hemb_to (fun w => f (D_map w))
    rw [← h1, ← h2]
    have he3_1 := volume_preserving_fin3ProdEquiv.lintegral_comp_emb fin3ProdEquiv.measurableEmbedding
      (fun p : ℝ × (ℝ × ℝ) => f (toL (fin3ProdEquiv.symm p)))
    have he3_2 := volume_preserving_fin3ProdEquiv.lintegral_comp_emb fin3ProdEquiv.measurableEmbedding
      (fun p : ℝ × (ℝ × ℝ) => f (D_map (toL (fin3ProdEquiv.symm p))))
    have hid1 : (∫⁻ q : Fin 3 → ℝ, f (toL (fin3ProdEquiv.symm (fin3ProdEquiv q)))) =
        ∫⁻ q : Fin 3 → ℝ, f (WithLp.toLp 2 q) := by
      congr 1; ext q; rw [fin3ProdEquiv.symm_apply_apply]; rfl
    have hid2 : (∫⁻ q : Fin 3 → ℝ, f (D_map (toL (fin3ProdEquiv.symm (fin3ProdEquiv q))))) =
        ∫⁻ q : Fin 3 → ℝ, f (D_map (WithLp.toLp 2 q)) := by
      simp [fin3ProdEquiv.symm_apply_apply]; rfl
    rw [← hid1, he3_1, ← hid2, he3_2]
    let g : ℝ × (ℝ × ℝ) → ℝ≥0∞ := fun p => f (toL (fin3ProdEquiv.symm p))
    have hg2 : (fun p : ℝ × (ℝ × ℝ) => f (D_map (toL (fin3ProdEquiv.symm p)))) =
        fun p => g (S2 p) := by
      ext ⟨a, b, c⟩; dsimp [g, D_map, S2]; congr 2; ext i; fin_cases i <;> rfl
    rw [hg2]
    have hg_meas : Measurable g := hf.comp (hemb_to.measurable.comp fin3ProdEquiv.symm.measurable)
    have hlint := lintegral_map (μ := volume.prod (volume.prod volume)) hg_meas hS2_emb.measurable
    rw [hS2_map, lintegral_smul_measure] at hlint
    rw [← hlint, smul_eq_mul, ← mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg ε), inv_pow,
      mul_inv_cancel₀ (pow_ne_zero 2 hε.ne'), ENNReal.ofReal_one, one_mul]
  -- Pointwise identity: `invFourierTransform G x = ε^2 * invFourierTransform F (D_map (U.symm (x - v)))`
  have hpt : ∀ x : Space 3,
      invFourierTransform G x = ((ε ^ 2 : ℝ) : ℂ) * invFourierTransform F (D_map (U.symm (x - v))) := by
    intro x
    unfold invFourierTransform
    rw [← U.measurePreserving.integral_comp U.toHomeomorph.measurableEmbedding
      (fun ξ => G ξ * ePhase (inner ℝ x ξ))]
    rw [hD_int_scale (fun w => G (U w) * ePhase (inner ℝ x (U w))), Complex.real_smul]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
    dsimp only
    rw [show D_map w = toL ![w 0, ε * w 1, ε * w 2] from rfl, hG_eq w]
    have hph : ePhase (-(inner ℝ v (U (D_map w)))) * ePhase (inner ℝ x (U (D_map w))) =
        ePhase (inner ℝ (D_map (U.symm (x - v))) w) := by
      rw [← ePhase_add]
      congr 1
      have h1 : -(inner ℝ v (U (D_map w))) + inner ℝ x (U (D_map w)) = inner ℝ (x - v) (U (D_map w)) := by
        rw [inner_sub_left]; ring
      rw [h1]
      have h2 : inner ℝ (x - v) (U (D_map w)) = inner ℝ (U.symm (x - v)) (D_map w) := by
        have := U.inner_map_map (U.symm (x - v)) (D_map w)
        simpa [U.apply_symm_apply] using this
      rw [h2]
      rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
        dotProduct, dotProduct, Fin.sum_univ_three, Fin.sum_univ_three]
      simp [D_map, toL]; ring
    calc F w * ePhase (-(inner ℝ v (U (D_map w)))) * ePhase (inner ℝ x (U (D_map w)))
        = F w * (ePhase (-(inner ℝ v (U (D_map w)))) * ePhase (inner ℝ x (U (D_map w)))) := by ring
      _ = F w * ePhase (inner ℝ (D_map (U.symm (x - v))) w) := by rw [hph]
  -- Continuity of `invFourierTransform F` (and hence `invFourierTransform G`)
  have hF_cont : Continuous (invFourierTransform F) := by
    have heq : invFourierTransform F = 𝓕⁻ F := by
      ext x
      simp only [invFourierTransform, Real.fourierInv_eq, Circle.smul_def, Real.fourierChar_apply, ePhase]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
      dsimp only; rw [smul_eq_mul, mul_comm, real_inner_comm]; congr 2; push_cast; ring
    rw [heq]
    exact VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (show Continuous (fun p : Space 3 × Space 3 => -(inner ℝ p.1 p.2)) from continuous_inner.neg) hF_int
  have hD_cont : Continuous D_map := by
    have hc : Continuous (fun w : Space 3 => (![w 0, ε * w 1, ε * w 2] : Fin 3 → ℝ)) :=
      continuous_pi fun i => by fin_cases i <;> [exact PiLp.continuous_apply 2 _ 0;
        exact continuous_const.mul (PiLp.continuous_apply 2 _ 1);
        exact continuous_const.mul (PiLp.continuous_apply 2 _ 2)]
    exact (PiLp.continuous_toLp 2 _).comp hc
  have hG_cont : Continuous (invFourierTransform G) := by
    have heq : invFourierTransform G = fun x => ((ε ^ 2 : ℝ) : ℂ) * invFourierTransform F (D_map (U.symm (x - v))) :=
      funext hpt
    rw [heq]
    exact continuous_const.mul (hF_cont.comp (hD_cont.comp (U.symm.continuous.comp (continuous_id.sub continuous_const))))
  rw [eLpNorm_one_eq_lintegral_eNorm hG_cont.aestronglyMeasurable,
    eLpNorm_one_eq_lintegral_eNorm hF_cont.aestronglyMeasurable]
  simp_rw [hpt, eNorm_mul]
  have hnorm_eps : ‖((ε ^ 2 : ℝ) : ℂ)‖ₑ = ENNReal.ofReal (ε ^ 2) := by
    rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (sq_pos_of_pos hε)]
  rw [hnorm_eps, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rw [lintegral_sub_right_eq_self (fun y : Space 3 => ‖invFourierTransform F (D_map (U.symm y))‖ₑ) v]
  rw [U.symm.measurePreserving.lintegral_comp_emb U.symm.toHomeomorph.measurableEmbedding
    (fun z : Space 3 => ‖invFourierTransform F (D_map z)‖ₑ)]
  rw [← hD_lint_scale (fun y => ‖invFourierTransform F y‖ₑ) hF_cont.measurable.eNorm]

/-! ### Module B1d: Rescaled Joint Amplitude Derivative Bound & Lemma 6.1 (`lem:d3-L1-cap`) -/

def HasAmpBoundJ (J : ℕ) (A C : ℝ) (h : ℝ → Space 3 → ℂ) : Prop :=
  (∀ a b : ℕ, a + b ≤ J → ∀ ρ : ℝ, ∀ u : Space 3, u ∈ unitSphere 3 →
    ‖iteratedDeriv a (fun r => iteratedFDeriv ℝ b (h r) u) ρ‖ ≤ C * A ^ b) ∧
  ContDiff ℝ (∞ : WithTop ℕ∞) (fun p : ℝ × Space 3 => h p.1 p.2)

/-- For any jointly `C^∞` amplitude `h : ℝ → Space 3 → ℂ` with `HasAmpBoundJ J A M h`,
and any `ε > 0` with `ε * A ≤ 1`, the rescaled map `(ρ, z) ↦ h ρ (θ + ε • z)` satisfies
`‖iteratedFDeriv ℝ k (fun p => h p.1 (θ + ε • p.2)) (ρ₀, z₀)‖ ≤ 2^k * M` for every `k ≤ J`
at every `(ρ₀, z₀)` with `θ + ε • z₀ ∈ unitSphere 3`. -/
lemma norm_iteratedFDeriv_prod_rescale_le
    (J : ℕ) (A M ε : ℝ) (hA : 0 ≤ A) (hM : 0 ≤ M) (hε : 0 < ε) (hεA : ε * A ≤ 1)
    (θ : Space 3) (h : ℝ → Space 3 → ℂ) (hh : HasAmpBoundJ J A M h) :
    ∀ k ≤ J, ∀ (ρ₀ : ℝ) (z₀ : Space 3), θ + ε • z₀ ∈ unitSphere 3 →
      ‖iteratedFDeriv ℝ k (fun p : ℝ × Space 3 => h p.1 (θ + ε • p.2)) (ρ₀, z₀)‖ ≤
        (2 : ℝ) ^ k * M := by
  let H_sc : ℝ × Space 3 → ℂ := fun p => h p.1 (θ + ε • p.2)
  have hH_cd : ContDiff ℝ (∞ : WithTop ℕ∞) H_sc :=
    hh.2.comp (contDiff_fst.prodMk (contDiff_const.add (contDiff_snd.const_smul ε)))
  -- Pure mixed directional derivative helper `G a b v (ρ, z)`
  let G : ∀ (a b : ℕ), (Fin b → Space 3) → ℝ × Space 3 → ℂ := fun a b v p =>
    iteratedDeriv a (fun r => iteratedFDeriv ℝ b (h r) (θ + ε • p.2) (fun i => ε • v i)) p.1
  -- Show `G a b v` is `C^∞` and compute its `fderiv` by simple induction on `a` + Schwarz symmetry!
  have hG_cd : ∀ (a b : ℕ) (v : Fin b → Space 3), ContDiff ℝ (∞ : WithTop ℕ∞) (G a b v) := by
    intro a
    induction a with
    | zero =>
      intro b v
      have hG0 : G 0 b v = fun p =>
          iteratedFDeriv ℝ b (fun q : ℝ × Space 3 => h q.1 q.2) (p.1, θ + ε • p.2)
            (fun i => ((0 : ℝ), ε • v i)) := by
        ext p
        dsimp [G]
        rw [iteratedDeriv_zero]
        have h1 := (ContinuousLinearMap.inr ℝ ℝ (Space 3)).iteratedFDeriv_comp_right
          (f := fun q : ℝ × Space 3 => h (p.1 + q.1) q.2)
          (hh.2.comp ((contDiff_const.add contDiff_fst).prodMk contDiff_snd)) (θ + ε • p.2)
          (by simp : (b : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))
        have h2 : (fun q : ℝ × Space 3 => h (p.1 + q.1) q.2) ∘ ContinuousLinearMap.inr ℝ ℝ (Space 3) = h p.1 := by
          ext y; simp
        rw [h2] at h1
        have h3 : iteratedFDeriv ℝ b (fun q : ℝ × Space 3 => h (p.1 + q.1) q.2) (0, θ + ε • p.2) =
            iteratedFDeriv ℝ b (fun q : ℝ × Space 3 => h q.1 q.2) (p.1, θ + ε • p.2) := by
          have hadd : (fun q : ℝ × Space 3 => h (p.1 + q.1) q.2) =
              fun q => (fun z : ℝ × Space 3 => h z.1 z.2) (q + (p.1, 0)) := by
            ext ⟨a', b'⟩; simp [add_comm]
          rw [hadd]
          simpa using iteratedFDeriv_comp_add_right b (p.1, (0 : Space 3))
            (f := fun z : ℝ × Space 3 => h z.1 z.2) (0, θ + ε • p.2)
        have h4 := congr_arg (fun T => T (fun i => ε • v i)) h1
        simpa [ContinuousMultilinearMap.compContinuousLinearMap_apply, h3] using h4
      rw [hG0]
      exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin b => ℝ × Space 3) ℂ
        (fun i => ((0 : ℝ), ε • v i))).contDiff.comp
        ((hh.2.iteratedFDeriv_right (m := (∞ : WithTop ℕ∞)) (by simp)).comp
          (contDiff_fst.prodMk (contDiff_const.add (contDiff_snd.const_smul ε))))
    | succ n ih =>
      intro b v
      have hsucc : G (n + 1) b v = fun p => fderiv ℝ (G n b v) p ((1 : ℝ), (0 : Space 3)) := by
        ext p
        dsimp [G]
        rw [iteratedDeriv_succ]
        have hpath : HasDerivAt (fun r : ℝ => (r, p.2)) ((1 : ℝ), (0 : Space 3)) p.1 :=
          (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
        exact (((ih b v).differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt p.1 hpath).deriv
      rw [hsucc]
      exact (ContinuousLinearMap.apply ℝ ℂ ((1 : ℝ), (0 : Space 3))).contDiff.comp
        ((ih b v).fderiv_right (m := (∞ : WithTop ℕ∞)) (by simp))
  -- Directional derivative in `p.2` commutes with `iteratedDeriv a` in `p.1` by Schwarz symmetry!
  have hG_dp2 : ∀ (a b : ℕ) (v : Fin b → Space 3) (p : ℝ × Space 3) (dp2 : Space 3),
      deriv (fun t : ℝ => G a b v (p.1, p.2 + t • dp2)) (0 : ℝ) = G a (b + 1) (Fin.cons dp2 v) p := by
    intro a
    induction a with
    | zero =>
      intro b v p dp2
      dsimp [G]
      simp_rw [iteratedDeriv_zero]
      have hh_r : ContDiff ℝ (∞ : WithTop ℕ∞) (h p.1) := hh.2.comp (contDiff_const.prodMk contDiff_id)
      have hcurve : HasDerivAt (fun t : ℝ => θ + ε • (p.2 + t • dp2)) (ε • dp2) 0 := by
        have h1 : (fun t : ℝ => θ + ε • (p.2 + t • dp2)) = fun t => (θ + ε • p.2) + t • (ε • dp2) := by
          ext t; rw [smul_add, smul_comm ε t, ← add_assoc]
        rw [h1]
        simpa using (hasDerivAt_const (0 : ℝ) (θ + ε • p.2)).fun_add
          ((hasDerivAt_id (0 : ℝ)).smul_const (ε • dp2))
      have hfd := (hh_r.differentiable_iteratedFDeriv (m := b)
        (WithTop.coe_lt_coe.2 (ENat.natCast_lt_top b)) (θ + ε • p.2)).hasFDerivAt
      have hcomp := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin b => Space 3) ℂ
        (fun i => ε • v i)).hasFDerivAt.comp (θ + ε • p.2) hfd
      have hcomp' : HasFDerivAt
          ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin b => Space 3) ℂ
            (fun i => ε • v i)) ∘ iteratedFDeriv ℝ b (h p.1))
          ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin b => Space 3) ℂ
            (fun i => ε • v i)).comp (fderiv ℝ (iteratedFDeriv ℝ b (h p.1)) (θ + ε • p.2)))
          (θ + ε • (p.2 + (0 : ℝ) • dp2)) := by
        simpa [zero_smul, add_zero] using hcomp
      have hd := (hcomp'.comp_hasDerivAt (0 : ℝ) hcurve).deriv
      rw [ContinuousLinearMap.comp_apply, ContinuousMultilinearMap.apply_apply] at hd
      have hleft := (iteratedFDeriv_succ_apply_left (𝕜 := ℝ) (n := b) (f := h p.1) (x := θ + ε • p.2)
        (m := fun i => ε • (Fin.cons dp2 v : Fin (b + 1) → Space 3) i)).symm
      have htail : Fin.tail (fun i => ε • (Fin.cons dp2 v : Fin (b + 1) → Space 3) i) = fun i => ε • v i := by
        ext i; simp [Fin.tail]
      simp only [Fin.cons_zero, htail] at hleft
      exact hd.trans hleft
    | succ n ih =>
      intro b v p dp2
      -- Apply Schwarz symmetry on `ℝ × ℝ` to `Φ(r, t) := G n b v (r, p.2 + t • dp2)`!
      let Φ : ℝ × ℝ → ℂ := fun q => G n b v (q.1, p.2 + q.2 • dp2)
      have hΦ_cd : ContDiff ℝ (∞ : WithTop ℕ∞) Φ :=
        (hG_cd n b v).comp (contDiff_fst.prodMk (contDiff_const.add (contDiff_snd.smul contDiff_const)))
      have hsymm := (hΦ_cd.contDiffAt (x := (p.1, (0 : ℝ)))).isSymmSndFDerivAt (by simp)
      have hsymm_eq : fderiv ℝ (fderiv ℝ Φ) (p.1, (0 : ℝ)) ((1 : ℝ), (0 : ℝ)) ((0 : ℝ), (1 : ℝ)) =
          fderiv ℝ (fderiv ℝ Φ) (p.1, (0 : ℝ)) ((0 : ℝ), (1 : ℝ)) ((1 : ℝ), (0 : ℝ)) :=
        hsymm.eq ((1 : ℝ), (0 : ℝ)) ((0 : ℝ), (1 : ℝ))
      -- Compute LHS = `deriv (fun r => deriv (fun t => Φ (r, t)) 0) p.1`
      have hL1 : ∀ r : ℝ, fderiv ℝ Φ (r, (0 : ℝ)) ((0 : ℝ), (1 : ℝ)) = deriv (fun t : ℝ => Φ (r, t)) (0 : ℝ) := by
        intro r
        have hpt : HasDerivAt (fun t : ℝ => (r, t)) ((0 : ℝ), (1 : ℝ)) (0 : ℝ) :=
          (hasDerivAt_const (0 : ℝ) r).prodMk (hasDerivAt_id (0 : ℝ))
        exact ((hΦ_cd.differentiable (by simp) (r, (0 : ℝ))).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hpt).deriv.symm
      have hLHS : fderiv ℝ (fderiv ℝ Φ) (p.1, (0 : ℝ)) ((1 : ℝ), (0 : ℝ)) ((0 : ℝ), (1 : ℝ)) =
          G (n + 1) (b + 1) (Fin.cons dp2 v) p := by
        have hfd_f := ((hΦ_cd.fderiv_right (m := (∞ : WithTop ℕ∞)) (by simp)).differentiable (by simp)
          (p.1, (0 : ℝ))).hasFDerivAt
        have hcomp := (ContinuousLinearMap.apply ℝ ℂ ((0 : ℝ), (1 : ℝ))).hasFDerivAt.comp
          (p.1, (0 : ℝ)) hfd_f
        have hpt : HasDerivAt (fun r : ℝ => (r, (0 : ℝ))) ((1 : ℝ), (0 : ℝ)) p.1 :=
          (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 (0 : ℝ))
        have hd := (hcomp.comp_hasDerivAt p.1 hpt).deriv
        have hfun : (fun r : ℝ => fderiv ℝ Φ (r, (0 : ℝ)) ((0 : ℝ), (1 : ℝ))) =
            fun r => G n (b + 1) (Fin.cons dp2 v) (r, p.2) := by
          ext r; rw [hL1 r]; exact ih b v (r, p.2) dp2
        change deriv (fun r : ℝ => fderiv ℝ Φ (r, (0 : ℝ)) ((0 : ℝ), (1 : ℝ))) p.1 = _ at hd
        rw [hfun] at hd
        have hGsucc : deriv (fun r : ℝ => G n (b + 1) (Fin.cons dp2 v) (r, p.2)) p.1 =
            G (n + 1) (b + 1) (Fin.cons dp2 v) p := by
          dsimp [G]; rw [iteratedDeriv_succ]
        rw [hGsucc] at hd
        simpa [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply] using hd.symm
      -- Compute RHS = `deriv (fun t => deriv (fun r => Φ (r, t)) p.1) 0`
      have hR1 : ∀ t : ℝ, fderiv ℝ Φ (p.1, t) ((1 : ℝ), (0 : ℝ)) = G (n + 1) b v (p.1, p.2 + t • dp2) := by
        intro t
        have hpt : HasDerivAt (fun r : ℝ => (r, t)) ((1 : ℝ), (0 : ℝ)) p.1 :=
          (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 t)
        have hd := ((hΦ_cd.differentiable (by simp) (p.1, t)).hasFDerivAt.comp_hasDerivAt p.1 hpt).deriv
        have hGsucc : deriv (fun r : ℝ => G n b v (r, p.2 + t • dp2)) p.1 =
            G (n + 1) b v (p.1, p.2 + t • dp2) := by
          dsimp [G]; rw [iteratedDeriv_succ]
        exact hd.symm.trans hGsucc
      have hRHS : fderiv ℝ (fderiv ℝ Φ) (p.1, (0 : ℝ)) ((0 : ℝ), (1 : ℝ)) ((1 : ℝ), (0 : ℝ)) =
          deriv (fun t : ℝ => G (n + 1) b v (p.1, p.2 + t • dp2)) (0 : ℝ) := by
        have hfd_f := ((hΦ_cd.fderiv_right (m := (∞ : WithTop ℕ∞)) (by simp)).differentiable (by simp)
          (p.1, (0 : ℝ))).hasFDerivAt
        have hcomp := (ContinuousLinearMap.apply ℝ ℂ ((1 : ℝ), (0 : ℝ))).hasFDerivAt.comp
          (p.1, (0 : ℝ)) hfd_f
        have hpt : HasDerivAt (fun t : ℝ => (p.1, t)) ((0 : ℝ), (1 : ℝ)) (0 : ℝ) :=
          (hasDerivAt_const (0 : ℝ) p.1).prodMk (hasDerivAt_id (0 : ℝ))
        have hd := (hcomp.comp_hasDerivAt (0 : ℝ) hpt).deriv
        change deriv (fun t : ℝ => fderiv ℝ Φ (p.1, t) ((1 : ℝ), (0 : ℝ))) (0 : ℝ) = _ at hd
        simp_rw [hR1] at hd
        simpa [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply] using hd.symm
      rw [← hRHS, ← hsymm_eq, hLHS]
  have hG_smooth_and_fd : ∀ (a b : ℕ) (v : Fin b → Space 3),
      ContDiff ℝ (∞ : WithTop ℕ∞) (G a b v) ∧
      ∀ (p : ℝ × Space 3) (dp : ℝ × Space 3),
        fderiv ℝ (G a b v) p dp =
          dp.1 • G (a + 1) b v p + G a (b + 1) (Fin.cons dp.2 v) p := by
    intro a b v
    have hcd := hG_cd a b v
    refine ⟨hcd, fun p dp => ?_⟩
    have hsplit : dp = dp.1 • ((1 : ℝ), (0 : Space 3)) + ((0 : ℝ), dp.2) := by ext <;> simp
    conv_lhs => rw [hsplit, map_add, map_smul]
    congr 1
    · congr 1
      have h1 : HasDerivAt (fun r : ℝ => (r, p.2)) ((1 : ℝ), (0 : Space 3)) p.1 :=
        (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
      have hfd1 := ((hcd.differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt p.1 h1).deriv
      have hG1 : deriv (fun r : ℝ => G a b v (r, p.2)) p.1 = G (a + 1) b v p := by
        dsimp [G]; rw [iteratedDeriv_succ]
      simpa [Function.comp_def, hG1] using hfd1.symm
    · have h2 : HasDerivAt (fun t : ℝ => (p.1, p.2 + t • dp.2)) ((0 : ℝ), dp.2) 0 := by
        have ht : HasDerivAt (fun t : ℝ => p.2 + t • dp.2) dp.2 0 := by
          simpa using (hasDerivAt_const (0 : ℝ) p.2).fun_add ((hasDerivAt_id (0 : ℝ)).smul_const dp.2)
        exact (hasDerivAt_const (0 : ℝ) p.1).prodMk ht
      have hfd2_at : HasFDerivAt (G a b v) (fderiv ℝ (G a b v) p) (p.1, p.2 + (0 : ℝ) • dp.2) := by
        simpa [zero_smul, add_zero] using (hcd.differentiable (by simp) p).hasFDerivAt
      have hfd2 := (hfd2_at.comp_hasDerivAt (0 : ℝ) h2).deriv
      exact hfd2.symm.trans (hG_dp2 a b v p dp.2)
  -- Induction on `k` to bound `‖iteratedFDeriv ℝ k (G a b v) p‖`
  have hind : ∀ (k : ℕ) (a b : ℕ) (v : Fin b → Space 3) (p : ℝ × Space 3),
      a + b + k ≤ J → θ + ε • p.2 ∈ unitSphere 3 →
      ‖iteratedFDeriv ℝ k (G a b v) p‖ ≤ (2 : ℝ) ^ k * M * ∏ i : Fin b, ‖v i‖ := by
    intro k
    induction k with
    | zero =>
      intro a b v p hab hu
      rw [norm_iteratedFDeriv_zero, pow_zero, one_mul]
      dsimp [G]
      -- Pull `iteratedDeriv a` out of evaluation at fixed `fun i => ε • v i`
      have hcomm : iteratedDeriv a (fun r => iteratedFDeriv ℝ b (h r) (θ + ε • p.2) (fun i => ε • v i)) p.1 =
          iteratedDeriv a (fun r => iteratedFDeriv ℝ b (h r) (θ + ε • p.2)) p.1 (fun i => ε • v i) := by
        let L := ContinuousMultilinearMap.apply ℝ (fun _ : Fin b => Space 3) ℂ (fun i => ε • v i)
        have hcd_r : ContDiff ℝ (∞ : WithTop ℕ∞) (fun r : ℝ => iteratedFDeriv ℝ b (h r) (θ + ε • p.2)) := by
          -- Follows from joint smoothness of `h`
          have hmap : (fun r : ℝ => iteratedFDeriv ℝ b (h r) (θ + ε • p.2)) =
              fun r => (iteratedFDeriv ℝ b (fun q : ℝ × Space 3 => h q.1 q.2) (r, θ + ε • p.2)).compContinuousLinearMap
                (fun _ => ContinuousLinearMap.inr ℝ ℝ (Space 3)) := by
            ext r m
            have hinr : ∀ (j : ℕ) (m' : Fin j → Space 3),
                iteratedFDeriv ℝ j (h r) (θ + ε • p.2) m' =
                iteratedFDeriv ℝ j (fun q : ℝ × Space 3 => h q.1 q.2) (r, θ + ε • p.2)
                  (fun i => ((0 : ℝ), m' i)) := by
              intro j m'
              have hcomp_r : h r = (fun q : ℝ × Space 3 => h q.1 q.2) ∘ (fun y => (r, y)) := rfl
              -- `fun y => (r, y) = (r, 0) + inr y`
              have h1 := (ContinuousLinearMap.inr ℝ ℝ (Space 3)).iteratedFDeriv_comp_right
                (f := fun q : ℝ × Space 3 => h (r + q.1) q.2)
                (hh.2.comp ((contDiff_const.add contDiff_fst).prodMk contDiff_snd)) (θ + ε • p.2)
                (by simp : (j : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))
              have h2 : (fun q : ℝ × Space 3 => h (r + q.1) q.2) ∘ ContinuousLinearMap.inr ℝ ℝ (Space 3) = h r := by
                ext y; simp
              rw [h2] at h1
              rw [h1]
              have h3 : iteratedFDeriv ℝ j (fun q : ℝ × Space 3 => h (r + q.1) q.2) (0, θ + ε • p.2) =
                  iteratedFDeriv ℝ j (fun q : ℝ × Space 3 => h q.1 q.2) (r, θ + ε • p.2) := by
                have hadd : (fun q : ℝ × Space 3 => h (r + q.1) q.2) =
                    fun q => (fun z : ℝ × Space 3 => h z.1 z.2) (q + (r, 0)) := by
                  ext ⟨a', b'⟩; simp [add_comm]
                rw [hadd]
                simpa using iteratedFDeriv_comp_add_right j (r, (0 : Space 3))
                  (f := fun z : ℝ × Space 3 => h z.1 z.2) (0, θ + ε • p.2)
              simp [ContinuousMultilinearMap.compContinuousLinearMap_apply, h3]
            exact hinr b m
          rw [hmap]
          let compL : ContinuousMultilinearMap ℝ (fun _ : Fin b => ℝ × Space 3) ℂ →L[ℝ]
              ContinuousMultilinearMap ℝ (fun _ : Fin b => Space 3) ℂ :=
            LinearMap.mkContinuous
              { toFun := fun M => M.compContinuousLinearMap (fun _ => ContinuousLinearMap.inr ℝ ℝ (Space 3))
                map_add' := fun M₁ M₂ => by ext m; simp
                map_smul' := fun c M => by ext m; simp }
              1
              (fun M => by
                rw [one_mul]
                refine (M.norm_compContinuousLinearMap_le (fun _ => ContinuousLinearMap.inr ℝ ℝ (Space 3))).trans ?_
                have hinr_le : ‖ContinuousLinearMap.inr ℝ ℝ (Space 3)‖ ≤ 1 :=
                  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by simp
                have hprod_le : (∏ _i : Fin b, ‖ContinuousLinearMap.inr ℝ ℝ (Space 3)‖) ≤ 1 := by
                  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
                  exact pow_le_one₀ (norm_nonneg _) hinr_le
                exact mul_le_of_le_one_right (norm_nonneg M) hprod_le)
          exact compL.contDiff.comp ((hh.2.iteratedFDeriv_right (m := (∞ : WithTop ℕ∞)) (by simp)).comp
            (contDiff_id.prodMk contDiff_const))
        have hcomm_iter : ∀ (j : ℕ) (r : ℝ),
            iteratedDeriv j (fun s => L (iteratedFDeriv ℝ b (h s) (θ + ε • p.2))) r =
            L (iteratedDeriv j (fun s => iteratedFDeriv ℝ b (h s) (θ + ε • p.2)) r) := by
          intro j
          induction j with
          | zero => intro r; simp [iteratedDeriv_zero]
          | succ n ih =>
            intro r
            rw [iteratedDeriv_succ, iteratedDeriv_succ,
              show iteratedDeriv n (fun s => L (iteratedFDeriv ℝ b (h s) (θ + ε • p.2))) =
                fun s => L (iteratedDeriv n (fun t => iteratedFDeriv ℝ b (h t) (θ + ε • p.2)) s) from funext ih]
            have hd : DifferentiableAt ℝ (iteratedDeriv n (fun t => iteratedFDeriv ℝ b (h t) (θ + ε • p.2))) r :=
              (hcd_r.differentiable_iteratedDeriv n (by simp)) r
            exact (L.hasFDerivAt.comp_hasDerivAt r hd.hasDerivAt).deriv
        exact hcomm_iter a p.1
      rw [hcomm]
      have hop := ContinuousMultilinearMap.le_opNorm
        (iteratedDeriv a (fun r => iteratedFDeriv ℝ b (h r) (θ + ε • p.2)) p.1) (fun i => ε • v i)
      have hprod_v : (∏ i : Fin b, ‖ε • v i‖) = ε ^ b * ∏ i : Fin b, ‖v i‖ := by
        simp_rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε]
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [hprod_v] at hop
      have hbd := hh.1 a b (by omega) p.1 (θ + ε • p.2) hu
      have hεA_b : (ε * A) ^ b ≤ 1 := pow_le_one₀ (mul_nonneg hε.le hA) hεA
      calc
        ‖iteratedDeriv a (fun r => iteratedFDeriv ℝ b (h r) (θ + ε • p.2)) p.1 (fun i => ε • v i)‖
          ≤ (M * A ^ b) * (ε ^ b * ∏ i : Fin b, ‖v i‖) :=
            hop.trans (mul_le_mul_of_nonneg_right hbd (by positivity))
        _ = M * (ε * A) ^ b * ∏ i : Fin b, ‖v i‖ := by rw [mul_pow]; ring
        _ ≤ M * 1 * ∏ i : Fin b, ‖v i‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hεA_b hM) (Finset.prod_nonneg fun _ _ => norm_nonneg _)
        _ = M * ∏ i : Fin b, ‖v i‖ := by rw [mul_one]
    | succ m ihm =>
      intro a b v p hab hu
      rw [ContinuousMultilinearMap.opNorm_le_iff (by positivity)]
      intro w
      -- Apply `iteratedFDeriv_succ_apply_right` / `ContinuousLinearMap.iteratedFDeriv_comp_left`
      -- using `w (Fin.last m)` on the inside!
      have hstep : iteratedFDeriv ℝ (m + 1) (G a b v) p w =
          (w (Fin.last m)).1 • iteratedFDeriv ℝ m (G (a + 1) b v) p (Fin.init w) +
          iteratedFDeriv ℝ m (G a (b + 1) (Fin.cons (w (Fin.last m)).2 v)) p (Fin.init w) := by
        have hdir : (fun q => fderiv ℝ (G a b v) q (w (Fin.last m))) =
            (fun q => (w (Fin.last m)).1 • G (a + 1) b v q) + G a (b + 1) (Fin.cons (w (Fin.last m)).2 v) :=
          funext fun q => (hG_smooth_and_fd a b v).2 q (w (Fin.last m))
        have hifd_dir : iteratedFDeriv ℝ (m + 1) (G a b v) p w =
            iteratedFDeriv ℝ m (fun q => fderiv ℝ (G a b v) q (w (Fin.last m))) p (Fin.init w) := by
          rw [iteratedFDeriv_succ_apply_right]
          have hL := (ContinuousLinearMap.apply ℝ ℂ (w (Fin.last m))).iteratedFDeriv_comp_left
            (((hG_smooth_and_fd a b v).1.fderiv_right (m := (∞ : WithTop ℕ∞)) (by simp)).contDiffAt (x := p))
            (i := m) (by simp)
          exact (congr_arg (fun M => M (Fin.init w)) hL).symm
        rw [hifd_dir, hdir]
        have hadd := iteratedFDeriv_add_apply
          (((hG_smooth_and_fd (a + 1) b v).1.const_smul (w (Fin.last m)).1).contDiffAt.of_le (by simp))
          ((hG_smooth_and_fd a (b + 1) (Fin.cons (w (Fin.last m)).2 v)).1.contDiffAt.of_le (by simp))
          (i := m) (x := p)
        have hsm := iteratedFDeriv_const_smul_apply
          ((hG_smooth_and_fd (a + 1) b v).1.contDiffAt.of_le (by simp)) (a := (w (Fin.last m)).1) (i := m) (x := p)
        rw [hadd, add_apply]
        change iteratedFDeriv ℝ m ((w (Fin.last m)).1 • G (a + 1) b v) p (Fin.init w) + _ = _
        rw [hsm, smul_apply]
      rw [hstep]
      have hbd1 := ihm (a + 1) b v p (by omega) hu
      have hbd2 := ihm a (b + 1) (Fin.cons (w (Fin.last m)).2 v) p (by omega) hu
      have hop1 := ContinuousMultilinearMap.le_opNorm (iteratedFDeriv ℝ m (G (a + 1) b v) p) (Fin.init w)
      have hop2 := ContinuousMultilinearMap.le_opNorm (iteratedFDeriv ℝ m (G a (b + 1) (Fin.cons (w (Fin.last m)).2 v)) p) (Fin.init w)
      have hwL_1 : ‖(w (Fin.last m)).1‖ ≤ ‖w (Fin.last m)‖ := le_max_left _ _
      have hwL_2 : ‖(w (Fin.last m)).2‖ ≤ ‖w (Fin.last m)‖ := le_max_right _ _
      have hprod_w : (∏ i : Fin m, ‖Fin.init w i‖) * ‖w (Fin.last m)‖ = ∏ i : Fin (m + 1), ‖w i‖ :=
        (Fin.prod_univ_castSucc (fun i => ‖w i‖)).symm
      have hprod_v2 : (∏ i : Fin (b + 1), ‖(Fin.cons (w (Fin.last m)).2 v : Fin (b + 1) → Space 3) i‖) =
          ‖(w (Fin.last m)).2‖ * ∏ i : Fin b, ‖v i‖ := by
        rw [Fin.prod_univ_succ]
        simp [Fin.cons_zero, Fin.cons_succ]
      rw [hprod_v2] at hbd2
      have ht1 : ‖(w (Fin.last m)).1 • iteratedFDeriv ℝ m (G (a + 1) b v) p (Fin.init w)‖ ≤
          (2 : ℝ) ^ m * M * (∏ i : Fin b, ‖v i‖) * ∏ i : Fin (m + 1), ‖w i‖ := by
        rw [norm_smul]
        calc
          ‖(w (Fin.last m)).1‖ * ‖iteratedFDeriv ℝ m (G (a + 1) b v) p (Fin.init w)‖
            ≤ ‖w (Fin.last m)‖ * (((2 : ℝ) ^ m * M * ∏ i : Fin b, ‖v i‖) * ∏ i : Fin m, ‖Fin.init w i‖) :=
              mul_le_mul hwL_1 (hop1.trans (mul_le_mul_of_nonneg_right hbd1 (Finset.prod_nonneg fun _ _ => norm_nonneg _)))
                (norm_nonneg _) (norm_nonneg _)
          _ = (2 : ℝ) ^ m * M * (∏ i : Fin b, ‖v i‖) * ((∏ i : Fin m, ‖Fin.init w i‖) * ‖w (Fin.last m)‖) := by ring
          _ = _ := by rw [hprod_w]
      have ht2 : ‖iteratedFDeriv ℝ m (G a (b + 1) (Fin.cons (w (Fin.last m)).2 v)) p (Fin.init w)‖ ≤
          (2 : ℝ) ^ m * M * (∏ i : Fin b, ‖v i‖) * ∏ i : Fin (m + 1), ‖w i‖ := by
        calc
          _ ≤ ((2 : ℝ) ^ m * M * (‖(w (Fin.last m)).2‖ * ∏ i : Fin b, ‖v i‖)) * ∏ i : Fin m, ‖Fin.init w i‖ :=
              hop2.trans (mul_le_mul_of_nonneg_right hbd2 (Finset.prod_nonneg fun _ _ => norm_nonneg _))
          _ ≤ ((2 : ℝ) ^ m * M * (‖w (Fin.last m)‖ * ∏ i : Fin b, ‖v i‖)) * ∏ i : Fin m, ‖Fin.init w i‖ := by
              refine mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hwL_2
                  (Finset.prod_nonneg fun _ _ => norm_nonneg _)) (by positivity))
                (Finset.prod_nonneg fun _ _ => norm_nonneg _)
          _ = (2 : ℝ) ^ m * M * (∏ i : Fin b, ‖v i‖) * ((∏ i : Fin m, ‖Fin.init w i‖) * ‖w (Fin.last m)‖) := by ring
          _ = _ := by rw [hprod_w]
      calc
        ‖_ + _‖ ≤ ‖_‖ + ‖_‖ := norm_add_le _ _
        _ ≤ (2 : ℝ) ^ m * M * (∏ i : Fin b, ‖v i‖) * ∏ i : Fin (m + 1), ‖w i‖ +
            (2 : ℝ) ^ m * M * (∏ i : Fin b, ‖v i‖) * ∏ i : Fin (m + 1), ‖w i‖ := add_le_add ht1 ht2
        _ = (2 : ℝ) ^ (m + 1) * M * (∏ i : Fin b, ‖v i‖) * ∏ i : Fin (m + 1), ‖w i‖ := by
            rw [pow_succ]; ring
  intro k hk ρ₀ z₀ hu
  have h := hind k 0 0 Fin.elim0 (ρ₀, z₀) (by omega) hu
  have hG0 : G 0 0 Fin.elim0 = H_sc := by
    ext p; simp [G, H_sc, iteratedDeriv_zero, iteratedFDeriv_zero_apply]
  rw [hG0] at h
  simpa using h

/-- Slicing a smooth function `f : ℝ × Space 3 → E` at a fixed first coordinate `ε` preserves
derivative bounds up to a factorial factor `j!`. -/
private lemma norm_iteratedFDeriv_slice_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Ω : Set (ℝ × Space 3)) (hΩ : IsOpen Ω)
    (f : ℝ × Space 3 → E) (hf : ContDiffOn ℝ (∞ : WithTop ℕ∞) f Ω)
    (ε : ℝ) (w : Space 3) (hw : (ε, w) ∈ Ω) (j : ℕ) (C : ℝ) (hC_nn : 0 ≤ C)
    (hC : ∀ i ≤ j, ‖iteratedFDeriv ℝ i f (ε, w)‖ ≤ C) :
    ‖iteratedFDeriv ℝ j (fun z : Space 3 => f (ε, z)) w‖ ≤ (j.factorial : ℝ) * C := by
  let s : Set (Space 3) := {z : Space 3 | (ε, z) ∈ Ω}
  have hs_open : IsOpen s := hΩ.preimage (continuous_const.prodMk continuous_id)
  have hws : w ∈ s := hw
  let emb : Space 3 → ℝ × Space 3 := fun z => (ε, z)
  have hemb_cd : ContDiff ℝ (∞ : WithTop ℕ∞) emb := contDiff_const.prodMk contDiff_id
  have hemb_eq : emb = fun z => (ε, (0 : Space 3)) + ContinuousLinearMap.inr ℝ ℝ (Space 3) z := by
    ext z <;> simp [emb]
  have hD : ∀ i, 1 ≤ i → i ≤ j → ‖iteratedFDerivWithin ℝ i emb s w‖ ≤ (1 : ℝ) ^ i := by
    intro i hi _
    rw [one_pow, iteratedFDerivWithin_of_isOpen i hs_open hws]
    rcases i with _ | k
    · omega
    · rcases k with _ | m
      · rw [norm_iteratedFDeriv_one]
        have hfd : fderiv ℝ emb w = ContinuousLinearMap.inr ℝ ℝ (Space 3) := by
          have hhas : HasFDerivAt emb (ContinuousLinearMap.inr ℝ ℝ (Space 3)) w := by
            rw [hemb_eq]
            simpa using (hasFDerivAt_const ((ε, (0 : Space 3))) w).fun_add
              (ContinuousLinearMap.inr ℝ ℝ (Space 3)).hasFDerivAt
          exact hhas.fderiv
        rw [hfd]
        exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by simp
      · have hfd_all : fderiv ℝ emb = fun _ => ContinuousLinearMap.inr ℝ ℝ (Space 3) := by
          funext z
          have hhas : HasFDerivAt emb (ContinuousLinearMap.inr ℝ ℝ (Space 3)) z := by
            rw [hemb_eq]
            simpa using (hasFDerivAt_const ((ε, (0 : Space 3))) z).fun_add
              (ContinuousLinearMap.inr ℝ ℝ (Space 3)).hasFDerivAt
          exact hhas.fderiv
        have hzero : iteratedFDeriv ℝ (m + 2) emb w = 0 := by
          have h1 : iteratedFDeriv ℝ ((m + 1) + 1) emb w =
              (continuousMultilinearCurryRightEquiv' ℝ (m + 1) (Space 3) (ℝ × Space 3)).symm
                (iteratedFDeriv ℝ (m + 1) (fderiv ℝ emb) w) := by
            rw [iteratedFDeriv_succ_eq_comp_right]
            rfl
          rw [show m + 2 = (m + 1) + 1 from rfl, h1, hfd_all,
            iteratedFDeriv_const_of_ne (Nat.succ_ne_zero m), Pi.zero_apply]
          exact (continuousMultilinearCurryRightEquiv' ℝ (m + 1) (Space 3) (ℝ × Space 3)).symm.map_zero
        rw [hzero, norm_zero]
        exact zero_le_one
  have hC' : ∀ i ≤ j, ‖iteratedFDerivWithin ℝ i f Ω (emb w)‖ ≤ C := by
    intro i hi
    rw [iteratedFDerivWithin_of_isOpen i hΩ hw]
    exact hC i hi
  have hcomp := norm_iteratedFDerivWithin_comp_le hf hemb_cd.contDiffOn (by simp)
    hΩ.uniqueDiffOn hs_open.uniqueDiffOn (fun z hz => hz) hws hC' hD
  rw [iteratedFDerivWithin_of_isOpen j hs_open hws, one_pow, mul_one] at hcomp
  exact hcomp

private def subcapRad (p : ℝ × Space 3) : ℝ :=
  Real.sqrt ((p.2 0) ^ 2 + p.1 ^ 2 * ((p.2 1) ^ 2 + (p.2 2) ^ 2))

private def subcapPhase (p : ℝ × Space 3) : ℝ :=
  ((p.2 1) ^ 2 + (p.2 2) ^ 2) / (subcapRad p + p.2 0)

private def subcapPref (p : ℝ × Space 3) : ℂ :=
  ((subcapRad p : ℂ)⁻¹) * ePhase (-subcapPhase p)

private def subcapPsi (p : ℝ × Space 3) : Space 3 :=
  WithLp.toLp 2
    ![-p.1 * ((p.2 1) ^ 2 + (p.2 2) ^ 2) / (subcapRad p * (subcapRad p + p.2 0)),
      p.2 1 / subcapRad p,
      p.2 2 / subcapRad p]

/-- Uniform smoothness and `C^4` derivative bounds on the compact parameter box
`[0, 1] × {w : c₀/2 ≤ w 0 ∧ ‖w‖ ≤ 2 C₀}` for the sub-cap geometric maps `subcapRad`,
`subcapPref`, and `subcapPsi`. -/
private lemma exists_subcap_geom_bounds (c₀ C₀ : ℝ) (hc₀ : 0 < c₀) :
    let Ω_pos : Set (ℝ × Space 3) := {p | c₀ / 4 < p.2 0}
    IsOpen Ω_pos ∧
    ContDiffOn ℝ (∞ : WithTop ℕ∞) subcapRad Ω_pos ∧
    ContDiffOn ℝ (∞ : WithTop ℕ∞) subcapPref Ω_pos ∧
    ContDiffOn ℝ (∞ : WithTop ℕ∞) subcapPsi Ω_pos ∧
    ∃ C_geom : ℝ, 1 ≤ C_geom ∧
      ∀ (ε : ℝ) (w : Space 3), ε ∈ Icc (0 : ℝ) 1 → c₀ / 2 ≤ w 0 → ‖w‖ ≤ 2 * C₀ →
        ∀ j ≤ 4,
          ‖iteratedFDeriv ℝ j (fun z => subcapPref (ε, z)) w‖ ≤ C_geom ∧
          ‖iteratedFDeriv ℝ j (fun z => subcapRad (ε, z)) w‖ ≤ C_geom ∧
          ‖iteratedFDeriv ℝ j (fun z => subcapPsi (ε, z)) w‖ ≤ C_geom := by
  dsimp only
  let Ω_pos : Set (ℝ × Space 3) := {p | c₀ / 4 < p.2 0}
  have hΩ_open : IsOpen Ω_pos :=
    isOpen_lt continuous_const ((PiLp.continuous_apply 2 _ 0).comp continuous_snd)
  have hc_e : ContDiffOn ℝ (∞ : WithTop ℕ∞) (fun p : ℝ × Space 3 => p.1) Ω_pos :=
    contDiff_fst.contDiffOn
  have hc0 : ContDiffOn ℝ (∞ : WithTop ℕ∞) (fun p : ℝ × Space 3 => p.2 0) Ω_pos :=
    ((EuclideanSpace.proj (0 : Fin 3) : Space 3 →L[ℝ] ℝ).contDiff.comp contDiff_snd).contDiffOn
  have hc1 : ContDiffOn ℝ (∞ : WithTop ℕ∞) (fun p : ℝ × Space 3 => p.2 1) Ω_pos :=
    ((EuclideanSpace.proj (1 : Fin 3) : Space 3 →L[ℝ] ℝ).contDiff.comp contDiff_snd).contDiffOn
  have hc2 : ContDiffOn ℝ (∞ : WithTop ℕ∞) (fun p : ℝ × Space 3 => p.2 2) Ω_pos :=
    ((EuclideanSpace.proj (2 : Fin 3) : Space 3 →L[ℝ] ℝ).contDiff.comp contDiff_snd).contDiffOn
  have hsq_pos : ∀ p ∈ Ω_pos, 0 < (p.2 0) ^ 2 + p.1 ^ 2 * ((p.2 1) ^ 2 + (p.2 2) ^ 2) := by
    intro p hp
    change c₀ / 4 < p.2 0 at hp
    have h0 : 0 < p.2 0 := by linarith
    have hnn : 0 ≤ p.1 ^ 2 * ((p.2 1) ^ 2 + (p.2 2) ^ 2) := by positivity
    nlinarith [sq_pos_of_pos h0]
  have hrad_pos : ∀ p ∈ Ω_pos, 0 < subcapRad p := fun p hp => Real.sqrt_pos.2 (hsq_pos p hp)
  have hrad_cd : ContDiffOn ℝ (∞ : WithTop ℕ∞) subcapRad Ω_pos := by
    have hinside : ContDiffOn ℝ (∞ : WithTop ℕ∞)
        (fun p : ℝ × Space 3 => (p.2 0) ^ 2 + p.1 ^ 2 * ((p.2 1) ^ 2 + (p.2 2) ^ 2)) Ω_pos :=
      (hc0.pow 2).add ((hc_e.pow 2).mul ((hc1.pow 2).add (hc2.pow 2)))
    exact hinside.sqrt (fun p hp => (hsq_pos p hp).ne')
  have hden_pos : ∀ p ∈ Ω_pos, 0 < subcapRad p + p.2 0 := fun p hp => by
    have h1 := hrad_pos p hp; change c₀ / 4 < p.2 0 at hp; linarith
  have hphase_cd : ContDiffOn ℝ (∞ : WithTop ℕ∞) subcapPhase Ω_pos :=
    ((hc1.pow 2).add (hc2.pow 2)).div (hrad_cd.add hc0) (fun p hp => (hden_pos p hp).ne')
  have hpref_cd : ContDiffOn ℝ (∞ : WithTop ℕ∞) subcapPref Ω_pos := by
    have hinv : ContDiffOn ℝ (∞ : WithTop ℕ∞) (fun p => ((subcapRad p : ℂ)⁻¹)) Ω_pos :=
      (Complex.ofRealCLM.contDiff.comp_contDiffOn hrad_cd).inv
        (fun p hp => Complex.ofReal_ne_zero.2 (hrad_pos p hp).ne')
    have heph : ContDiffOn ℝ (∞ : WithTop ℕ∞) (fun p => ePhase (-subcapPhase p)) Ω_pos := by
      have hlin : ContDiffOn ℝ (∞ : WithTop ℕ∞)
          (fun p => 2 * (Real.pi : ℂ) * Complex.I * ((-subcapPhase p : ℝ) : ℂ)) Ω_pos :=
        contDiffOn_const.mul (Complex.ofRealCLM.contDiff.comp_contDiffOn hphase_cd.neg)
      exact hlin.cexp
    exact hinv.mul heph
  have hpsi_cd : ContDiffOn ℝ (∞ : WithTop ℕ∞) subcapPsi Ω_pos := by
    have h0' : ContDiffOn ℝ (∞ : WithTop ℕ∞)
        (fun p : ℝ × Space 3 => -p.1 * ((p.2 1) ^ 2 + (p.2 2) ^ 2) / (subcapRad p * (subcapRad p + p.2 0))) Ω_pos :=
      (hc_e.neg.mul ((hc1.pow 2).add (hc2.pow 2))).div (hrad_cd.mul (hrad_cd.add hc0))
        (fun p hp => mul_ne_zero (hrad_pos p hp).ne' (hden_pos p hp).ne')
    have h1' : ContDiffOn ℝ (∞ : WithTop ℕ∞) (fun p : ℝ × Space 3 => p.2 1 / subcapRad p) Ω_pos :=
      hc1.div hrad_cd (fun p hp => (hrad_pos p hp).ne')
    have h2' : ContDiffOn ℝ (∞ : WithTop ℕ∞) (fun p : ℝ × Space 3 => p.2 2 / subcapRad p) Ω_pos :=
      hc2.div hrad_cd (fun p hp => (hrad_pos p hp).ne')
    have hpi : ContDiffOn ℝ (∞ : WithTop ℕ∞)
        (fun p : ℝ × Space 3 =>
          (![-p.1 * ((p.2 1) ^ 2 + (p.2 2) ^ 2) / (subcapRad p * (subcapRad p + p.2 0)),
             p.2 1 / subcapRad p,
             p.2 2 / subcapRad p] : Fin 3 → ℝ)) Ω_pos :=
      contDiffOn_pi.2 fun i => by fin_cases i <;> [exact h0'; exact h1'; exact h2']
    exact (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearEquiv.contDiff.comp_contDiffOn hpi
  refine ⟨hΩ_open, hrad_cd, hpref_cd, hpsi_cd, ?_⟩
  let K_w : Set (Space 3) := Metric.closedBall 0 (2 * C₀) ∩ {w : Space 3 | c₀ / 2 ≤ w 0}
  have hKw_compact : IsCompact K_w :=
    (isCompact_closedBall (0 : Space 3) (2 * C₀)).inter_right
      (isClosed_le continuous_const (PiLp.continuous_apply 2 _ 0))
  let K_c : Set (ℝ × Space 3) := Icc (0 : ℝ) 1 ×ˢ K_w
  have hKc_compact : IsCompact K_c := isCompact_Icc.prod hKw_compact
  have hKc_sub : K_c ⊆ Ω_pos := by
    intro p hp
    have : c₀ / 2 ≤ p.2 0 := hp.2.2
    show c₀ / 4 < p.2 0
    linarith
  have hbdd_of : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (f : ℝ × Space 3 → E), ContDiffOn ℝ (∞ : WithTop ℕ∞) f Ω_pos →
      ∃ M : ℝ, 0 ≤ M ∧ ∀ p ∈ K_c, ∀ i ≤ 4, ‖iteratedFDeriv ℝ i f p‖ ≤ M := by
    intro E _ _ f hf
    have hbound_i : ∀ i : Fin 5, ∃ M : ℝ, 0 ≤ M ∧ ∀ p ∈ K_c, ‖iteratedFDeriv ℝ i.1 f p‖ ≤ M := by
      intro i
      have hcont_within : ContinuousOn (iteratedFDerivWithin ℝ i.1 f Ω_pos) Ω_pos :=
        hf.continuousOn_iteratedFDerivWithin (by simp) hΩ_open.uniqueDiffOn
      have hcont : ContinuousOn (iteratedFDeriv ℝ i.1 f) K_c :=
        (hcont_within.mono hKc_sub).congr fun p hp =>
          (iteratedFDerivWithin_of_isOpen i.1 hΩ_open (hKc_sub hp)).symm
      obtain ⟨M, hM⟩ := hKc_compact.exists_bound_of_continuousOn hcont
      exact ⟨max M 0, le_max_right _ _, fun p hp => (hM p hp).trans (le_max_left _ _)⟩
    choose Mf hMf_nn hMf using hbound_i
    refine ⟨∑ i : Fin 5, Mf i, Finset.sum_nonneg fun i _ => hMf_nn i, fun p hp i hi => ?_⟩
    exact (hMf (⟨i, by omega⟩ : Fin 5) p hp).trans
      (Finset.single_le_sum (fun k _ => hMf_nn k) (Finset.mem_univ (⟨i, by omega⟩ : Fin 5)))
  obtain ⟨M1, hM1_nn, hM1⟩ := hbdd_of subcapPref hpref_cd
  obtain ⟨M2, hM2_nn, hM2⟩ := hbdd_of subcapRad hrad_cd
  obtain ⟨M3, hM3_nn, hM3⟩ := hbdd_of subcapPsi hpsi_cd
  let C_geom : ℝ := max 1 (24 * max M1 (max M2 M3))
  refine ⟨C_geom, le_max_left _ _, fun ε w hε hw0 hw_norm j hj => ?_⟩
  have hpK : (ε, w) ∈ K_c := ⟨hε, ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hw_norm, hw0⟩⟩
  have hpΩ : (ε, w) ∈ Ω_pos := hKc_sub hpK
  have hfac : (j.factorial : ℝ) ≤ 24 := by
    have : j.factorial ≤ 24 := by
      interval_cases j <;> decide
    exact_mod_cast this
  refine ⟨?_, ?_, ?_⟩
  · exact (norm_iteratedFDeriv_slice_le Ω_pos hΩ_open subcapPref hpref_cd ε w hpΩ j M1 hM1_nn
      (fun i hi => hM1 _ hpK i (hi.trans hj))).trans
      (le_trans (mul_le_mul_of_nonneg_right hfac hM1_nn)
        ((mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)).trans (le_max_right _ _)))
  · exact (norm_iteratedFDeriv_slice_le Ω_pos hΩ_open subcapRad hrad_cd ε w hpΩ j M2 hM2_nn
      (fun i hi => hM2 _ hpK i (hi.trans hj))).trans
      (le_trans (mul_le_mul_of_nonneg_right hfac hM2_nn)
        ((mul_le_mul_of_nonneg_left ((le_max_left _ _).trans (le_max_right _ _)) (by norm_num)).trans
          (le_max_right _ _)))
  · exact (norm_iteratedFDeriv_slice_le Ω_pos hΩ_open subcapPsi hpsi_cd ε w hpΩ j M3 hM3_nn
      (fun i hi => hM3 _ hpK i (hi.trans hj))).trans
      (le_trans (mul_le_mul_of_nonneg_right hfac hM3_nn)
        ((mul_le_mul_of_nonneg_left ((le_max_right _ _).trans (le_max_right _ _)) (by norm_num)).trans
          (le_max_right _ _)))

set_option maxHeartbeats 600000 in
/-- **Lemma 6.1 (Single-Cap `L¹` Estimate in `ℝ³`, eq. (6.2))**:
If `h(ρ, u)` is supported in `[c₀, C₀]` in `ρ` and on a spherical cap `{‖u - θ₀‖ ≤ R_cap / A_supp}`
with `1 ≤ A_supp ≤ √r` and `HasAmpBoundJ 4 (√r) M h`, then
`‖ℛ g_P[h]‖_{L¹(ℝ³)} ≤ C_cap * (r² / A_supp²) * M`. -/
lemma lem_6_1_cap_L1_bound
    (c₀ C₀ R_cap : ℝ) (hc₀ : 0 < c₀) (hc₀C₀ : c₀ < C₀) (hR_cap : 0 < R_cap) :
    ∃ C_cap : ℝ, 0 < C_cap ∧
      ∀ (P : Param 3) (A_supp M : ℝ) (θ₀ : Space 3) (h : ℝ → Space 3 → ℂ),
        1 ≤ P.2 → 1 ≤ A_supp → A_supp ≤ Real.sqrt P.2 → 0 ≤ M → θ₀ ∈ unitSphere 3 →
        (∀ ρ : ℝ, ρ ∉ Icc c₀ C₀ → ∀ u, h ρ u = 0) →
        (∀ ρ : ℝ, ∀ u ∈ unitSphere 3, R_cap / A_supp < ‖u - θ₀‖ → h ρ u = 0) →
        HasAmpBoundJ 4 (Real.sqrt P.2) M h →
        eLpNorm (polarInvFourier (polarDensity P h)) 1 volume ≤
          ENNReal.ofReal (C_cap * (P.2 ^ 2 / A_supp ^ 2) * M) := by
  obtain ⟨C_3d, hC_3d_pos, hL1_4⟩ := invFourierTransform_L1_of_C4
  let R_box : ℝ := max 1 (2 * C₀)
  have hR_box_ge1 : 1 ≤ R_box := le_max_left _ _
  let C_L1_4 : ℝ := C_3d * R_box ^ 3
  have hC_L1_4_pos : 0 < C_L1_4 := by positivity
  obtain ⟨C_pack, hC_pack_pos, hPack⟩ := sphere_cap_packing_le
  obtain ⟨C_lam, hC_lam_pos, hPart⟩ := exists_sphere_partition_of_unity_deriv 4
  obtain ⟨hΩ_open, hrad_cd, hpref_cd, hpsi_cd, C_geom, hC_geom_ge1, hGeom⟩ :=
    exists_subcap_geom_bounds c₀ C₀ hc₀
  let C_lam_max : ℝ := ∑ j : Fin 5, C_lam j.1 * (100 : ℝ) ^ j.1
  have hC_lam_max_pos : 0 < C_lam_max :=
    Finset.sum_pos (fun j _ => mul_pos (hC_lam_pos j.1) (by positivity)) Finset.univ_nonempty
  -- Combined uniform `C^4` symbol constant `C_sym` for a single sub-cap
  let C_hcomp : ℝ := 24 * 16 * C_geom ^ 4
  let C_lcomp : ℝ := 24 * C_lam_max * C_geom ^ 4
  let C_l2 : ℝ := 16 * C_lcomp ^ 2
  let C_pl : ℝ := 16 * C_geom * C_l2
  let C_sym : ℝ := 16 * C_pl * C_hcomp
  have hC_sym_pos : 0 < C_sym := by positivity
  let C_cap : ℝ := C_pack * (100 * (R_cap + 2)) ^ 2 * (C_L1_4 * C_sym)
  refine ⟨C_cap, by positivity, ?_⟩
  intro P A_supp M θ₀ h hr1 hA1 hA_le hM hθ₀ h_rhosupp h_capsupp hh
  set r : ℝ := P.2
  have hr_pos : 0 < r := by linarith
  have hsr_pos : 0 < Real.sqrt r := Real.sqrt_pos.2 hr_pos
  have hsr_ge1 : 1 ≤ Real.sqrt r := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hr1
  let ε : ℝ := (Real.sqrt r)⁻¹
  have hε_pos : 0 < ε := inv_pos.2 hsr_pos
  have hε_le1 : ε ≤ 1 := inv_le_one_of_one_le₀ hsr_ge1
  have hε_sq : ε ^ 2 = r⁻¹ := by rw [inv_pow, Real.sq_sqrt hr_pos.le]
  let A_sub : ℝ := 100 * Real.sqrt r
  have hA_sub_ge20 : 20 ≤ A_sub := by linarith
  have hA_sub_pos : 0 < A_sub := by linarith
  -- Build maximal `(1 / A_sub)`-separated net on `𝕊²` via `sphere_cap_packing_le`
  have hmax_net : ∃ Θ : Finset (Space 3), IsMaximalSeparated (1 / A_sub) Θ := by
    let N_max : ℕ := Nat.ceil (C_pack * (2 * A_sub) ^ 2)
    have hcard_le : ∀ S : Finset (Space 3),
        (∀ θ ∈ S, θ ∈ unitSphere 3) → IsSeparated (1 / A_sub) S → S.card ≤ N_max := by
      intro S hS_sph hS_sep
      have h1 := hPack A_sub 2 θ₀ S hA_sub_ge20
        (by rw [div_le_iff₀ hA_sub_pos]; linarith) hθ₀ hS_sph hS_sep
        (fun θ hθ => by
          have hθ1 : ‖θ‖ = 1 := by simpa [unitSphere, Metric.mem_sphere] using hS_sph θ hθ
          have h01 : ‖θ₀‖ = 1 := by simpa [unitSphere, Metric.mem_sphere] using hθ₀
          calc ‖θ - θ₀‖ ≤ ‖θ‖ + ‖θ₀‖ := norm_sub_le θ θ₀
            _ = 2 := by rw [hθ1, h01]; norm_num)
      exact Nat.cast_le.1 (h1.trans (Nat.le_ceil _))
    have hex_k : ∃ k : ℕ, k ≤ N_max ∧
        ∃ S : Finset (Space 3), S.card = N_max - k ∧
          (∀ θ ∈ S, θ ∈ unitSphere 3) ∧ IsSeparated (1 / A_sub) S :=
      ⟨N_max, le_rfl, ∅, by simp, fun _ h => (Finset.notMem_empty _ h).elim,
        fun _ h => (Finset.notMem_empty _ h).elim⟩
    let k_min : ℕ := Nat.find hex_k
    obtain ⟨hk_le, S, hS_card, hS_sph, hS_sep⟩ := Nat.find_spec hex_k
    refine ⟨S, hS_sph, hS_sep, fun u hu => ?_⟩
    by_contra hfar
    push Not at hfar
    have hu_not : u ∉ S := fun huS => by
      have := hfar u huS; simp at this; linarith [div_pos one_pos hA_sub_pos]
    let S' : Finset (Space 3) := insert u S
    have hS'_sph : ∀ θ ∈ S', θ ∈ unitSphere 3 := fun θ hθ => by
      rcases Finset.mem_insert.1 hθ with rfl | hmem; exact hu; exact hS_sph θ hmem
    have hS'_sep : IsSeparated (1 / A_sub) S' := by
      intro x hx y hy hne
      rcases Finset.mem_insert.1 hx with rfl | hxS <;> rcases Finset.mem_insert.1 hy with rfl | hyS
      · exact (hne rfl).elim
      · exact hfar y hyS
      · rw [norm_sub_rev]; exact hfar x hxS
      · exact hS_sep x hxS y hyS hne
    have hcard_S' : S'.card = S.card + 1 := Finset.card_insert_of_notMem hu_not
    have hle_max : S'.card ≤ N_max := hcard_le S' hS'_sph hS'_sep
    have hk_pos : 0 < k_min := by omega
    have hlt : k_min - 1 < k_min := Nat.sub_lt hk_pos one_pos
    exact Nat.find_min hex_k hlt ⟨by omega, S', by omega, hS'_sph, hS'_sep⟩
  obtain ⟨Θ, hΘ_max⟩ := hmax_net
  have hΘ_sph : ∀ θ ∈ Θ, θ ∈ unitSphere 3 := hΘ_max.1
  have hΘ_sep : IsSeparated (1 / A_sub) Θ := hΘ_max.2.1
  obtain ⟨lam_fn, hΘ_cd, hΘ_bd, hΘ_sum, hΘ_supp_ge, hΘ_deriv⟩ := hPart A_sub Θ hA_sub_ge20 hΘ_max
  have hΘ_supp : ∀ θ ∈ Θ, ∀ u ∈ unitSphere 3, 2 / A_sub < ‖u - θ‖ → lam_fn θ u = 0 :=
    fun θ hθ u _ hgt => hΘ_supp_ge θ hθ u hgt.le
  -- Active sub-caps overlapping the support cap `‖u - θ₀‖ ≤ R_cap / A_supp`
  let Θ_act : Finset (Space 3) := Θ.filter (fun θ => ‖θ - θ₀‖ ≤ (R_cap + 2) / A_supp)
  have hΘ_act_card : (Θ_act.card : ℝ) ≤ C_pack * (100 * (R_cap + 2)) ^ 2 * (r / A_supp ^ 2) := by
    have hrad_ge : 1 / A_sub ≤ (R_cap + 2) / A_supp := by
      have hratio : A_supp ≤ A_sub := by linarith
      calc 1 / A_sub ≤ 1 / A_supp := one_div_le_one_div_of_le (by linarith) hratio
        _ ≤ (R_cap + 2) / A_supp := div_le_div_of_nonneg_right (by linarith) (by linarith)
    have hpk' := hPack A_sub ((R_cap + 2) / A_supp) θ₀ Θ_act
      hA_sub_ge20 hrad_ge hθ₀
      (fun θ hθ => hΘ_sph θ (Finset.mem_filter.1 hθ).1)
      (fun θ₁ h1 θ₂ h2 hne => hΘ_sep θ₁ (Finset.mem_filter.1 h1).1 θ₂ (Finset.mem_filter.1 h2).1 hne)
      (fun θ hθ => (Finset.mem_filter.1 hθ).2)
    have hsq : (((R_cap + 2) / A_supp) * A_sub) ^ 2 = (100 * (R_cap + 2)) ^ 2 * (r / A_supp ^ 2) := by
      dsimp [A_sub]
      rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt hr_pos.le]
      ring
    rwa [hsq, ← mul_assoc] at hpk'
  -- Per-sub-cap amplitude `h_θ`
  let h_sub : Space 3 → ℝ → Space 3 → ℂ := fun θ ρ u =>
    (((lam_fn θ u ^ 2 : ℝ) : ℂ)) * h ρ u
  -- Pointwise decomposition of `polarToFreq (polarDensity P h)`
  have hfreq_sum : ∀ ξ : Space 3,
      polarToFreq (polarDensity P h) ξ = ∑ θ ∈ Θ_act, polarToFreq (polarDensity P (h_sub θ)) ξ := by
    intro ξ
    by_cases hξ : ‖ξ‖ = 0
    · simp [polarToFreq, hξ]
    · simp only [polarToFreq, hξ, ↓reduceDIte, polarDensity, h_sub]
      set u : Space 3 := ‖ξ‖⁻¹ • ξ
      have hu : u ∈ unitSphere 3 := by
        rw [unitSphere, Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm,
          inv_mul_cancel₀ hξ]
      have hact_sum : ∑ θ ∈ Θ_act, (((lam_fn θ u ^ 2 : ℝ) : ℂ)) * h ‖ξ‖ u = h ‖ξ‖ u := by
        by_cases hh0 : h ‖ξ‖ u = 0
        · simp [hh0]
        · have hu_cap : ‖u - θ₀‖ ≤ R_cap / A_supp := by
            by_contra hgt; push Not at hgt; exact hh0 (h_capsupp ‖ξ‖ u hu hgt)
          have hsub_eq : ∑ θ ∈ Θ_act, (lam_fn θ u) ^ 2 = ∑ θ ∈ Θ, (lam_fn θ u) ^ 2 := by
            refine Finset.sum_subset (Finset.filter_subset _ _) fun θ hθ hnot => ?_
            have hgt : (R_cap + 2) / A_supp < ‖θ - θ₀‖ := by
              by_contra hle; push Not at hle; exact hnot (Finset.mem_filter.2 ⟨hθ, hle⟩)
            have hdist : 2 / A_sub < ‖u - θ‖ := by
              have htri : ‖θ - θ₀‖ ≤ ‖u - θ‖ + ‖u - θ₀‖ := by
                calc ‖θ - θ₀‖ = ‖(θ - u) + (u - θ₀)‖ := by congr 1; abel
                  _ ≤ ‖θ - u‖ + ‖u - θ₀‖ := norm_add_le _ _
                  _ = ‖u - θ‖ + ‖u - θ₀‖ := by rw [norm_sub_rev]
              have h2sub : 2 / A_sub ≤ 2 / A_supp := by
                exact div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)
              have hsum_div : (R_cap + 2) / A_supp = R_cap / A_supp + 2 / A_supp := by ring
              linarith
            rw [hΘ_supp θ hθ u hu hdist, zero_pow two_ne_zero]
          rw [← Finset.sum_mul, ← Complex.ofReal_sum, hsub_eq, hΘ_sum u hu, Complex.ofReal_one, one_mul]
      calc ((‖ξ‖ : ℂ)⁻¹) * (((r : ℝ) : ℂ) * ePhase (-(‖ξ‖ * piProj u P)) * h ‖ξ‖ u)
          = ((‖ξ‖ : ℂ)⁻¹) * (((r : ℝ) : ℂ) * ePhase (-(‖ξ‖ * piProj u P)) *
              ∑ θ ∈ Θ_act, (((lam_fn θ u ^ 2 : ℝ) : ℂ)) * h ‖ξ‖ u) := by rw [hact_sum]
        _ = ∑ θ ∈ Θ_act, ((‖ξ‖ : ℂ)⁻¹) * (((r : ℝ) : ℂ) * ePhase (-(‖ξ‖ * piProj u P)) *
              ((((lam_fn θ u ^ 2 : ℝ) : ℂ)) * h ‖ξ‖ u)) := by
            rw [Finset.mul_sum, Finset.mul_sum]
  -- Core single sub-cap `L¹` estimate + integrability of `polarToFreq (polarDensity P (h_sub θ))`
  have hsingle : ∀ θ ∈ Θ_act,
      Integrable (polarToFreq (polarDensity P (h_sub θ))) volume ∧
      Continuous (polarInvFourier (polarDensity P (h_sub θ))) ∧
      eLpNorm (polarInvFourier (polarDensity P (h_sub θ))) 1 volume ≤
        ENNReal.ofReal (C_L1_4 * C_sym * r * M) := by
    intro θ hθ_act
    have hθ_mem : θ ∈ Θ := (Finset.mem_filter.1 hθ_act).1
    have hθ_sph : θ ∈ unitSphere 3 := hΘ_sph θ hθ_mem
    have hθ_norm : ‖θ‖ = 1 := by simpa [unitSphere, Metric.mem_sphere, dist_zero_right] using hθ_sph
    obtain ⟨e₁, e₂, he₁, he₂, h12, h1θ, h2θ⟩ := exists_orthonormal_frame_3d_basic θ hθ_norm
    -- Orthonormal linear isometry `U w = w 0 • θ + w 1 • e₁ + w 2 • e₂`
    let L_fwd : Space 3 →ₗ[ℝ] Space 3 :=
      { toFun := fun w => w 0 • θ + w 1 • e₁ + w 2 • e₂
        map_add' := fun x y => by simp [add_smul]; abel
        map_smul' := fun c x => by simp [mul_smul, smul_add] }
    have hL_norm : ∀ w : Space 3, ‖L_fwd w‖ = ‖w‖ := by
      intro w
      have hθ1 : inner ℝ θ e₁ = 0 := by rw [real_inner_comm]; exact h1θ
      have hθ2 : inner ℝ θ e₂ = 0 := by rw [real_inner_comm]; exact h2θ
      have h21 : inner ℝ e₂ e₁ = 0 := by rw [real_inner_comm]; exact h12
      have hsq : ‖L_fwd w‖ ^ 2 = ‖w‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, EuclideanSpace.norm_sq_eq]
        dsimp [L_fwd]
        simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
          h12, h1θ, h2θ, hθ1, hθ2, h21, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
        rw [real_inner_self_eq_norm_sq θ, real_inner_self_eq_norm_sq e₁, real_inner_self_eq_norm_sq e₂,
          hθ_norm, he₁, he₂]
        ring
      have hdiff : (‖L_fwd w‖ - ‖w‖) * (‖L_fwd w‖ + ‖w‖) = 0 := by linarith [hsq]
      rcases mul_eq_zero.1 hdiff with h1 | h2
      · linarith
      · have h1 := norm_nonneg (L_fwd w); have h2' := norm_nonneg w; linarith
    let U : Space 3 ≃ₗᵢ[ℝ] Space 3 := (⟨L_fwd, hL_norm⟩ : Space 3 →ₗᵢ[ℝ] Space 3).toLinearIsometryEquiv (by simp)
    have hU_apply : ∀ w : Space 3, U w = w 0 • θ + w 1 • e₁ + w 2 • e₂ := fun _ => rfl
    let toL : (Fin 3 → ℝ) → Space 3 := WithLp.toLp 2
    let D_map : Space 3 → Space 3 := fun w => toL ![w 0, ε * w 1, ε * w 2]
    let v_shift : Space 3 := P.1 + r • θ
    let G : Space 3 → ℂ := polarToFreq (polarDensity P (h_sub θ))
    let F : Space 3 → ℂ := fun w => G (U (D_map w)) * ePhase (inner ℝ v_shift (U (D_map w)))
    -- Relate `‖U (D_map w)‖` to `subcapRad (ε, w)`
    have hnorm_UD : ∀ w : Space 3, ‖U (D_map w)‖ = subcapRad (ε, w) := by
      intro w
      rw [U.norm_map, EuclideanSpace.norm_eq]
      dsimp [subcapRad, D_map, toL]
      rw [Fin.sum_univ_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons, Real.norm_eq_abs, sq_abs]
      congr 1; ring
    -- Relate `F w` on `Ω_w := {w | c₀ / 4 < w 0}` to `F_smooth w`
    let Ω_w : Set (Space 3) := {w : Space 3 | c₀ / 4 < w 0}
    have hΩw_open : IsOpen Ω_w := isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 0)
    let ψ_U : Space 3 → Space 3 := fun w => U (subcapPsi (ε, w))
    let F_smooth : Space 3 → ℂ := fun w =>
      ((r : ℝ) : ℂ) * subcapPref (ε, w) *
        (((lam_fn θ (θ + ε • ψ_U w) ^ 2 : ℝ) : ℂ)) * h (subcapRad (ε, w)) (θ + ε • ψ_U w)
    have hω_eq : ∀ w ∈ Ω_w,
        (subcapRad (ε, w))⁻¹ • U (D_map w) = θ + ε • ψ_U w := by
      intro w hw
      change c₀ / 4 < w 0 at hw
      have h0_pos : 0 < w 0 := by linarith
      have hρ_pos : 0 < subcapRad (ε, w) := by
        have hnn : 0 ≤ ε ^ 2 * ((w 1) ^ 2 + (w 2) ^ 2) := by positivity
        exact Real.sqrt_pos.2 (add_pos_of_pos_of_nonneg (sq_pos_of_pos h0_pos) hnn)
      have hden_pos : 0 < subcapRad (ε, w) + w 0 := add_pos hρ_pos h0_pos
      have hdiff_sq : (subcapRad (ε, w)) ^ 2 - (w 0) ^ 2 = ε ^ 2 * ((w 1) ^ 2 + (w 2) ^ 2) := by
        dsimp [subcapRad]
        rw [Real.sq_sqrt (by positivity)]
        ring
      have hcoef0 : w 0 / subcapRad (ε, w) =
          1 + ε * (-ε * ((w 1) ^ 2 + (w 2) ^ 2) / (subcapRad (ε, w) * (subcapRad (ε, w) + w 0))) := by
        field_simp [hρ_pos.ne', hden_pos.ne']
        have hfac : (subcapRad (ε, w) - w 0) * (subcapRad (ε, w) + w 0) = ε ^ 2 * ((w 1) ^ 2 + (w 2) ^ 2) := by
          linarith [hdiff_sq]
        linarith [hfac]
      dsimp [D_map, ψ_U, subcapPsi, toL]
      rw [hU_apply, hU_apply]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons, smul_add, smul_smul]
      have h0 : (subcapRad (ε, w))⁻¹ * w 0 =
          1 + ε * (-ε * ((w 1) ^ 2 + (w 2) ^ 2) / (subcapRad (ε, w) * (subcapRad (ε, w) + w 0))) := by
        rw [inv_mul_eq_div]; exact hcoef0
      have h1 : (subcapRad (ε, w))⁻¹ * (ε * w 1) = ε * (w 1 / subcapRad (ε, w)) := by ring
      have h2 : (subcapRad (ε, w))⁻¹ * (ε * w 2) = ε * (w 2 / subcapRad (ε, w)) := by ring
      rw [h0, h1, h2, add_smul, one_smul]
      abel
    have hF_eq_smooth : ∀ w ∈ Ω_w, F w = F_smooth w := by
      intro w hw
      have hw' : c₀ / 4 < w 0 := hw
      have h0_pos : 0 < w 0 := by linarith
      have hρ_pos : 0 < subcapRad (ε, w) := by
        have hnn : 0 ≤ ε ^ 2 * ((w 1) ^ 2 + (w 2) ^ 2) := by positivity
        exact Real.sqrt_pos.2 (add_pos_of_pos_of_nonneg (sq_pos_of_pos h0_pos) hnn)
      have hden_pos : 0 < subcapRad (ε, w) + w 0 := add_pos hρ_pos h0_pos
      have hnorm_ne : ‖U (D_map w)‖ ≠ 0 := by rw [hnorm_UD]; exact hρ_pos.ne'
      dsimp [F, G, polarToFreq]
      rw [dif_neg hnorm_ne]
      dsimp [polarDensity, h_sub, F_smooth, subcapPref]
      simp only [hnorm_UD w, hω_eq w hw]
      have hph_eq : ePhase (-(subcapRad (ε, w) * piProj (θ + ε • ψ_U w) P)) *
          ePhase (inner ℝ v_shift (U (D_map w))) = ePhase (-subcapPhase (ε, w)) := by
        rw [← ePhase_add]
        congr 1
        rw [← hω_eq w hw]
        have hin_P : subcapRad (ε, w) * piProj ((subcapRad (ε, w))⁻¹ • U (D_map w)) P =
            inner ℝ P.1 (U (D_map w)) + r * subcapRad (ε, w) := by
          dsimp [piProj]
          rw [real_inner_smul_right, mul_add, ← mul_assoc, mul_inv_cancel₀ hρ_pos.ne', one_mul]
          ring
        have hin_v : inner ℝ v_shift (U (D_map w)) = inner ℝ P.1 (U (D_map w)) + r * w 0 := by
          dsimp [v_shift]
          rw [inner_add_left, real_inner_smul_left]
          have hθ_in : inner ℝ θ (U (D_map w)) = w 0 := by
            rw [hU_apply, inner_add_right, inner_add_right, real_inner_smul_right,
              real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hθ_norm]
            have hθ1 : inner ℝ θ e₁ = 0 := by rw [real_inner_comm]; exact h1θ
            have hθ2 : inner ℝ θ e₂ = 0 := by rw [real_inner_comm]; exact h2θ
            rw [hθ1, hθ2]
            dsimp [D_map, toL]
            simp
          rw [hθ_in]
        rw [hin_P, hin_v]
        have hdiff_sq : (subcapRad (ε, w)) ^ 2 - (w 0) ^ 2 = ε ^ 2 * ((w 1) ^ 2 + (w 2) ^ 2) := by
          dsimp [subcapRad]; rw [Real.sq_sqrt (by positivity)]; ring
        have hr_diff : r * (subcapRad (ε, w) - w 0) = subcapPhase (ε, w) := by
          dsimp [subcapPhase]
          rw [eq_div_iff hden_pos.ne']
          calc r * (subcapRad (ε, w) - w 0) * (subcapRad (ε, w) + w 0)
              = r * ((subcapRad (ε, w)) ^ 2 - (w 0) ^ 2) := by ring
            _ = r * (ε ^ 2 * ((w 1) ^ 2 + (w 2) ^ 2)) := by rw [hdiff_sq]
            _ = (r * ε ^ 2) * ((w 1) ^ 2 + (w 2) ^ 2) := by ring
            _ = (w 1) ^ 2 + (w 2) ^ 2 := by rw [hε_sq, mul_inv_cancel₀ hr_pos.ne', one_mul]
        linarith
      calc ((subcapRad (ε, w) : ℂ)⁻¹) *
            (((r : ℝ) : ℂ) * ePhase (-(subcapRad (ε, w) * piProj (θ + ε • ψ_U w) P)) *
              ((((lam_fn θ (θ + ε • ψ_U w) ^ 2 : ℝ) : ℂ)) * h (subcapRad (ε, w)) (θ + ε • ψ_U w))) *
            ePhase (inner ℝ v_shift (U (D_map w)))
          = ((r : ℝ) : ℂ) * (((subcapRad (ε, w) : ℂ)⁻¹) *
              (ePhase (-(subcapRad (ε, w) * piProj (θ + ε • ψ_U w) P)) *
                ePhase (inner ℝ v_shift (U (D_map w))))) *
            ((((lam_fn θ (θ + ε • ψ_U w) ^ 2 : ℝ) : ℂ)) * h (subcapRad (ε, w)) (θ + ε • ψ_U w)) := by ring
        _ = _ := by rw [hph_eq]; ring
    -- Support of `F`: contained in `K_supp := {w | c₀ / 2 ≤ w 0 ∧ ‖w‖ ≤ 2 * C₀}`
    have hF_supp : ∀ w : Space 3, ¬ (c₀ / 2 ≤ w 0 ∧ ‖w‖ ≤ 2 * C₀) → F w = 0 := by
      intro w hnot
      by_contra hne
      have hG_ne : G (U (D_map w)) ≠ 0 := fun h0 => hne (by simp [F, h0])
      have hnorm_ne : ‖U (D_map w)‖ ≠ 0 := by
        intro h0; exact hG_ne (by simp [G, polarToFreq, h0])
      set ρ : ℝ := ‖U (D_map w)‖
      have hρ_pos : 0 < ρ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hnorm_ne)
      set u : Space 3 := ρ⁻¹ • U (D_map w)
      have hu_sph : u ∈ unitSphere 3 := by
        rw [unitSphere, Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm,
          inv_mul_cancel₀ hnorm_ne]
      have hh_ne : h ρ u ≠ 0 := by
        intro h0
        apply hG_ne
        dsimp [G, polarToFreq]
        rw [dif_neg hnorm_ne]
        dsimp [polarDensity, h_sub]
        change ((ρ : ℂ)⁻¹) * (((r : ℝ) : ℂ) * ePhase (-(ρ * piProj u P)) *
          (((lam_fn θ u ^ 2 : ℝ) : ℂ) * h ρ u)) = 0
        rw [h0]; ring
      have hlam_ne : lam_fn θ u ≠ 0 := by
        intro h0
        apply hG_ne
        dsimp [G, polarToFreq]
        rw [dif_neg hnorm_ne]
        dsimp [polarDensity, h_sub]
        change ((ρ : ℂ)⁻¹) * (((r : ℝ) : ℂ) * ePhase (-(ρ * piProj u P)) *
          (((lam_fn θ u ^ 2 : ℝ) : ℂ) * h ρ u)) = 0
        rw [h0]; simp
      have hρ_Icc : ρ ∈ Icc c₀ C₀ := by
        by_contra hnotI; exact hh_ne (h_rhosupp ρ hnotI u)
      have hu_dist : ‖u - θ‖ ≤ 2 / A_sub := by
        by_contra hgt; push Not at hgt; exact hlam_ne (hΘ_supp θ hθ_mem u hu_sph hgt)
      -- Compute `‖u - θ‖² = (w 0 / ρ - 1)² + ε² ((w 1)² + (w 2)²) / ρ²`
      have hdiff_vec : u - θ = U (toL ![w 0 / ρ - 1, ε * w 1 / ρ, ε * w 2 / ρ]) := by
        dsimp [u, D_map, toL]
        rw [hU_apply, hU_apply]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
          Matrix.head_cons, smul_add, smul_smul, sub_smul, one_smul]
        have h0 : ρ⁻¹ * w 0 = w 0 / ρ := by ring
        have h1 : ρ⁻¹ * (ε * w 1) = ε * w 1 / ρ := by ring
        have h2 : ρ⁻¹ * (ε * w 2) = ε * w 2 / ρ := by ring
        rw [h0, h1, h2]
        abel
      have hdist_sq : (w 0 / ρ - 1) ^ 2 + (ε * w 1 / ρ) ^ 2 + (ε * w 2 / ρ) ^ 2 = ‖u - θ‖ ^ 2 := by
        rw [hdiff_vec, U.norm_map, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
        simp only [toL, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.tail_cons, Matrix.head_cons, Real.norm_eq_abs, sq_abs]
      have h2sub_eq : 2 / A_sub = (1 / 50 : ℝ) * ε := by
        dsimp [A_sub, ε]; field_simp [hsr_pos.ne']; ring
      have hdist_le : ‖u - θ‖ ≤ 1 / 50 := by
        rw [h2sub_eq] at hu_dist
        exact hu_dist.trans (mul_le_of_le_one_right (by norm_num) hε_le1)
      have hw0_ratio : |w 0 / ρ - 1| ≤ 1 / 50 := by
        have hsq1 : (w 0 / ρ - 1) ^ 2 ≤ ‖u - θ‖ ^ 2 := by
          linarith [hdist_sq, sq_nonneg (ε * w 1 / ρ), sq_nonneg (ε * w 2 / ρ)]
        have hsq2 : ‖u - θ‖ ^ 2 ≤ (1 / 50 : ℝ) ^ 2 :=
          sq_le_sq' (by linarith [norm_nonneg (u - θ)]) hdist_le
        exact abs_le_of_sq_le_sq (hsq1.trans hsq2) (by norm_num)
      have hw0_ge : c₀ / 2 ≤ w 0 := by
        have h1 : 49 / 50 ≤ w 0 / ρ := by linarith [(abs_le.1 hw0_ratio).1]
        have h2 : (49 / 50) * ρ ≤ w 0 := (le_div_iff₀ hρ_pos).1 h1
        linarith [hρ_Icc.1]
      have hw12_sq : (w 1) ^ 2 + (w 2) ^ 2 ≤ C₀ ^ 2 := by
        have hle : (ε * w 1 / ρ) ^ 2 + (ε * w 2 / ρ) ^ 2 ≤ ‖u - θ‖ ^ 2 := by
          linarith [hdist_sq, sq_nonneg (w 0 / ρ - 1)]
        have hle2 : ‖u - θ‖ ^ 2 ≤ ((1 / 50 : ℝ) * ε) ^ 2 := by
          rw [h2sub_eq] at hu_dist
          exact sq_le_sq' (by linarith [norm_nonneg (u - θ), hε_pos]) hu_dist
        have halg : (ε * w 1 / ρ) ^ 2 + (ε * w 2 / ρ) ^ 2 = ε ^ 2 * ((w 1) ^ 2 + (w 2) ^ 2) / ρ ^ 2 := by ring
        have h1 : ε ^ 2 * ((w 1) ^ 2 + (w 2) ^ 2) / ρ ^ 2 ≤ (1 / 2500) * ε ^ 2 := by
          have : ((1 / 50 : ℝ) * ε) ^ 2 = (1 / 2500) * ε ^ 2 := by ring
          linarith [hle, hle2, halg]
        have h2 : ε ^ 2 * ((w 1) ^ 2 + (w 2) ^ 2) ≤ ε ^ 2 * ((1 / 2500) * ρ ^ 2) := by
          have hdiv := (div_le_iff₀ (sq_pos_of_pos hρ_pos)).1 h1
          linarith
        have h3 : (w 1) ^ 2 + (w 2) ^ 2 ≤ (1 / 2500) * ρ ^ 2 :=
          le_of_mul_le_mul_left h2 (sq_pos_of_pos hε_pos)
        have hρ2 : ρ ^ 2 ≤ C₀ ^ 2 :=
          sq_le_sq' (by linarith [hρ_Icc.1, hρ_Icc.2]) hρ_Icc.2
        linarith [sq_nonneg ρ]
      have hw0_le : w 0 ≤ C₀ := by
        have hsq : (w 0) ^ 2 ≤ ρ ^ 2 := by
          have hρ_eq : ρ = subcapRad (ε, w) := hnorm_UD w
          rw [hρ_eq]; dsimp [subcapRad]; rw [Real.sq_sqrt (by positivity)]
          have hnn : 0 ≤ ε ^ 2 * ((w 1) ^ 2 + (w 2) ^ 2) := by positivity
          linarith
        have hle : w 0 ≤ ρ := le_of_sq_le_sq hsq hρ_pos.le
        linarith [hρ_Icc.2]
      have hw_norm_le : ‖w‖ ≤ 2 * C₀ := by
        have hw0_sq : (w 0) ^ 2 ≤ C₀ ^ 2 :=
          sq_le_sq' (by linarith [hw0_ge, hc₀C₀]) hw0_le
        have hsq : ‖w‖ ^ 2 ≤ (2 * C₀) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
          simp only [Real.norm_eq_abs, sq_abs]
          have : (2 * C₀) ^ 2 = 4 * C₀ ^ 2 := by ring
          linarith [hw0_sq, hw12_sq, sq_nonneg C₀]
        exact le_of_sq_le_sq hsq (by linarith)
      exact hnot ⟨hw0_ge, hw_norm_le⟩
    -- Smoothness of `F_smooth` on `Ω_w`
    have hrad_w : ContDiffOn ℝ (∞ : WithTop ℕ∞) (fun w => subcapRad (ε, w)) Ω_w :=
      hrad_cd.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun w hw => hw)
    have hpref_w : ContDiffOn ℝ (∞ : WithTop ℕ∞) (fun w => subcapPref (ε, w)) Ω_w :=
      hpref_cd.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun w hw => hw)
    have hpsi_w : ContDiffOn ℝ (∞ : WithTop ℕ∞) ψ_U Ω_w :=
      U.contDiff.comp_contDiffOn (hpsi_cd.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun w hw => hw))
    have hlam_sc_cd : ContDiff ℝ (∞ : WithTop ℕ∞) (fun z : Space 3 => ((lam_fn θ (θ + ε • z) : ℝ) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp ((hΘ_cd θ hθ_mem).comp (contDiff_const.add (contDiff_id.const_smul ε)))
    have hh_sc_cd : ContDiff ℝ (∞ : WithTop ℕ∞) (fun p : ℝ × Space 3 => h p.1 (θ + ε • p.2)) :=
      hh.2.comp (contDiff_fst.prodMk (contDiff_const.add (contDiff_snd.const_smul ε)))
    have hFs_cd : ContDiffOn ℝ (∞ : WithTop ℕ∞) F_smooth Ω_w := by
      have h1 : ContDiffOn ℝ (∞ : WithTop ℕ∞) (fun w => ((lam_fn θ (θ + ε • ψ_U w) : ℝ) : ℂ)) Ω_w :=
        hlam_sc_cd.comp_contDiffOn hpsi_w
      have h2 : ContDiffOn ℝ (∞ : WithTop ℕ∞) (fun w => h (subcapRad (ε, w)) (θ + ε • ψ_U w)) Ω_w :=
        hh_sc_cd.comp_contDiffOn (hrad_w.prodMk hpsi_w)
      have hsq : ContDiffOn ℝ (∞ : WithTop ℕ∞) (fun w => (((lam_fn θ (θ + ε • ψ_U w) ^ 2 : ℝ) : ℂ))) Ω_w := by
        have heq : (fun w => (((lam_fn θ (θ + ε • ψ_U w) ^ 2 : ℝ) : ℂ))) =
            fun w => ((lam_fn θ (θ + ε • ψ_U w) : ℝ) : ℂ) * ((lam_fn θ (θ + ε • ψ_U w) : ℝ) : ℂ) := by
          ext w; push_cast; ring
        rw [heq]; exact h1.mul h1
      exact ((contDiffOn_const.mul hpref_w).mul hsq).mul h2
    -- Global `ContDiff ℝ ∞ F`
    have hF_cd : ContDiff ℝ (∞ : WithTop ℕ∞) F := by
      rw [contDiff_iff_contDiffAt]
      intro w
      by_cases hw : c₀ / 4 < w 0
      · have hmem : Ω_w ∈ nhds w := hΩw_open.mem_nhds hw
        exact (hFs_cd.contDiffAt hmem).congr_of_eventuallyEq
          (Filter.eventually_of_mem hmem fun z hz => hF_eq_smooth z hz)
      · let U0 : Set (Space 3) := {z : Space 3 | z 0 < c₀ / 2}
        have hU0_open : IsOpen U0 := isOpen_lt (PiLp.continuous_apply 2 _ 0) continuous_const
        have hmem : U0 ∈ nhds w := hU0_open.mem_nhds (by show w 0 < c₀ / 2; linarith)
        exact contDiffAt_const.congr_of_eventuallyEq
          (Filter.eventually_of_mem hmem fun z hz => hF_supp z (fun ⟨hge, _⟩ => by
            have hz' : z 0 < c₀ / 2 := hz; linarith))
    -- `C^4` derivative bound on `F`
    have hF_deriv : ∀ j ≤ 4, ∀ w : Space 3, ‖iteratedFDeriv ℝ j F w‖ ≤ C_sym * r * M := by
      intro j hj w
      by_cases hwK : c₀ / 2 ≤ w 0 ∧ ‖w‖ ≤ 2 * C₀
      · have hwΩ : w ∈ Ω_w := by show c₀ / 4 < w 0; linarith [hwK.1]
        have hEq_ev : F =ᶠ[nhds w] F_smooth :=
          Filter.eventually_of_mem (hΩw_open.mem_nhds hwΩ) fun z hz => hF_eq_smooth z hz
        rw [(hEq_ev.iteratedFDeriv ℝ j).eq_of_nhds]
        rw [← iteratedFDerivWithin_of_isOpen j hΩw_open hwΩ]
        -- Collect bounds at `w` for each factor
        have hG_w := hGeom ε w ⟨hε_pos.le, hε_le1⟩ hwK.1 hwK.2
        have hψ_bd : ∀ i ≤ 4, ‖iteratedFDerivWithin ℝ i ψ_U Ω_w w‖ ≤ C_geom := by
          intro i hi
          have h1 := U.norm_iteratedFDerivWithin_comp_left (fun z => subcapPsi (ε, z))
            hΩw_open.uniqueDiffOn hwΩ (i := i)
          change ‖iteratedFDerivWithin ℝ i (U ∘ fun z => subcapPsi (ε, z)) Ω_w w‖ ≤ C_geom
          rw [h1, iteratedFDerivWithin_of_isOpen i hΩw_open hwΩ]
          exact (hG_w i hi).2.2
        have hpair_bd : ∀ i ≤ 4,
            ‖iteratedFDerivWithin ℝ i (fun z => (subcapRad (ε, z), ψ_U z)) Ω_w w‖ ≤ C_geom := by
          intro i hi
          rw [iteratedFDerivWithin_of_isOpen i hΩw_open hwΩ]
          rw [ContinuousMultilinearMap.opNorm_le_iff (by positivity)]
          intro m
          have hprod_eval : iteratedFDeriv ℝ i (fun z => (subcapRad (ε, z), ψ_U z)) w m =
              (iteratedFDeriv ℝ i (fun z => subcapRad (ε, z)) w m, iteratedFDeriv ℝ i ψ_U w m) := by
            have hfst := (ContinuousLinearMap.fst ℝ ℝ (Space 3)).iteratedFDeriv_comp_left
              ((hrad_w.prodMk hpsi_w).contDiffAt (hΩw_open.mem_nhds hwΩ)) (i := i) (by simp)
            have hsnd := (ContinuousLinearMap.snd ℝ ℝ (Space 3)).iteratedFDeriv_comp_left
              ((hrad_w.prodMk hpsi_w).contDiffAt (hΩw_open.mem_nhds hwΩ)) (i := i) (by simp)
            exact Prod.ext (congr_arg (fun T => T m) hfst).symm (congr_arg (fun T => T m) hsnd).symm
          rw [hprod_eval, Prod.norm_def]
          refine max_le ?_ ?_
          · exact (ContinuousMultilinearMap.le_opNorm _ m).trans
              (mul_le_mul_of_nonneg_right (hG_w i hi).2.1 (Finset.prod_nonneg fun _ _ => norm_nonneg _))
          · have hψ_eq : iteratedFDeriv ℝ i ψ_U w = iteratedFDerivWithin ℝ i ψ_U Ω_w w :=
              (iteratedFDerivWithin_of_isOpen i hΩw_open hwΩ).symm
            rw [hψ_eq]
            exact (ContinuousMultilinearMap.le_opNorm _ m).trans
              (mul_le_mul_of_nonneg_right (hψ_bd i hi) (Finset.prod_nonneg fun _ _ => norm_nonneg _))
        have hω_sph : θ + ε • ψ_U w ∈ unitSphere 3 := by
          rw [← hω_eq w hwΩ, unitSphere, Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv,
            hnorm_UD w, Real.norm_eq_abs, abs_of_pos (by
              dsimp [subcapRad]; exact Real.sqrt_pos.2 (by
                have h0 : 0 < w 0 := by linarith [hwK.1]
                nlinarith [sq_pos_of_pos h0, sq_nonneg ε, sq_nonneg (w 1), sq_nonneg (w 2)]))]
          exact inv_mul_cancel₀ (by
            dsimp [subcapRad]; exact (Real.sqrt_pos.2 (by
              have h0 : 0 < w 0 := by linarith [hwK.1]
              nlinarith [sq_pos_of_pos h0, sq_nonneg ε, sq_nonneg (w 1), sq_nonneg (w 2)])).ne')
        -- Bound on `h_comp := fun z => h (subcapRad (ε, z)) (θ + ε • ψ_U z)`
        have hhcomp_bd : ∀ i ≤ 4,
            ‖iteratedFDerivWithin ℝ i (fun z => h (subcapRad (ε, z)) (θ + ε • ψ_U z)) Ω_w w‖ ≤
              C_hcomp * M := by
          intro i hi
          have hC_h : ∀ l ≤ i,
              ‖iteratedFDerivWithin ℝ l (fun p : ℝ × Space 3 => h p.1 (θ + ε • p.2)) Set.univ
                (subcapRad (ε, w), ψ_U w)‖ ≤ 16 * M := by
            intro l hl
            rw [iteratedFDerivWithin_univ]
            have h1 := norm_iteratedFDeriv_prod_rescale_le 4 (Real.sqrt r) M ε hsr_pos.le hM hε_pos
              (by dsimp [ε]; rw [inv_mul_cancel₀ hsr_pos.ne']) θ h hh l (hl.trans hi)
              (subcapRad (ε, w)) (ψ_U w) hω_sph
            have h2l : (2 : ℝ) ^ l ≤ 16 := by
              have : l ≤ 4 := hl.trans hi
              interval_cases l <;> norm_num
            exact h1.trans (mul_le_mul_of_nonneg_right h2l hM)
          have hD_p : ∀ l, 1 ≤ l → l ≤ i →
              ‖iteratedFDerivWithin ℝ l (fun z => (subcapRad (ε, z), ψ_U z)) Ω_w w‖ ≤ C_geom ^ l := by
            intro l hl1 hli
            exact (hpair_bd l (hli.trans hi)).trans
              (by simpa using pow_le_pow_right₀ hC_geom_ge1 hl1)
          have hcomp := norm_iteratedFDerivWithin_comp_le hh_sc_cd.contDiffOn (hrad_w.prodMk hpsi_w)
            (by simp) uniqueDiffOn_univ hΩw_open.uniqueDiffOn (Set.mapsTo_univ _ _) hwΩ hC_h hD_p
          have hfac : (i.factorial : ℝ) ≤ 24 := by
            have : i.factorial ≤ 24 := by interval_cases i <;> decide
            exact_mod_cast this
          have hpow : C_geom ^ i ≤ C_geom ^ 4 := pow_le_pow_right₀ hC_geom_ge1 hi
          calc ‖iteratedFDerivWithin ℝ i (fun z => h (subcapRad (ε, z)) (θ + ε • ψ_U z)) Ω_w w‖
              ≤ (i.factorial : ℝ) * (16 * M) * C_geom ^ i := hcomp
            _ ≤ 24 * (16 * M) * C_geom ^ 4 := by
                refine mul_le_mul (mul_le_mul_of_nonneg_right hfac (by positivity)) hpow
                  (by positivity) (by positivity)
            _ = C_hcomp * M := by dsimp [C_hcomp]; ring
        -- Bound on `lam_comp := fun z => ((lam_fn θ (θ + ε • ψ_U z) : ℝ) : ℂ)`
        have hlam_sc_bd : ∀ l ≤ 4,
            ‖iteratedFDeriv ℝ l (fun z : Space 3 => ((lam_fn θ (θ + ε • z) : ℝ) : ℂ)) (ψ_U w)‖ ≤
              C_lam_max := by
          intro l hl
          -- Bound via `iteratedFDeriv_comp_add_left` + scaling `ε • ·`
          have hlin_bd : ‖iteratedFDeriv ℝ l (fun z : Space 3 => lam_fn θ (θ + ε • z)) (ψ_U w)‖ ≤
              C_lam l * (100 : ℝ) ^ l := by
            have hadd_f : (fun z : Space 3 => lam_fn θ (θ + ε • z)) =
                (fun y => lam_fn θ (y + θ)) ∘ (ε • ContinuousLinearMap.id ℝ (Space 3)) := by
              ext z; simp [add_comm]
            rw [hadd_f]
            have hsc_eq := (ε • ContinuousLinearMap.id ℝ (Space 3)).iteratedFDeriv_comp_right
              (f := fun y => lam_fn θ (y + θ))
              ((hΘ_cd θ hθ_mem).comp (contDiff_id.add contDiff_const)) (ψ_U w) (by simp : (l : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))
            rw [hsc_eq]
            have hshift := iteratedFDeriv_comp_add_right (𝕜 := ℝ) l θ (f := lam_fn θ) (ε • ψ_U w)
            have hnorm_sc : ‖ε • ContinuousLinearMap.id ℝ (Space 3)‖ ≤ ε := by
              rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε_pos]
              exact mul_le_of_le_one_right hε_pos.le ContinuousLinearMap.norm_id_le
            have hprod_sc : (∏ _k : Fin l, ‖ε • ContinuousLinearMap.id ℝ (Space 3)‖) ≤ ε ^ l := by
              rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
              exact pow_le_pow_left₀ (norm_nonneg _) hnorm_sc l
            have hnorm_comp := (iteratedFDeriv ℝ l (fun y => lam_fn θ (y + θ)) (ε • ψ_U w)).norm_compContinuousLinearMap_le
              (fun _ => ε • ContinuousLinearMap.id ℝ (Space 3))
            rw [hshift, add_comm (ε • ψ_U w) θ] at hnorm_comp
            rw [show (ε • ContinuousLinearMap.id ℝ (Space 3)) (ψ_U w) = ε • ψ_U w by simp,
              hshift, add_comm (ε • ψ_U w) θ]
            have hbd_lam := hΘ_deriv l hl θ hθ_mem (θ + ε • ψ_U w) hω_sph
            have hεA_sub : ε * A_sub = 100 := by dsimp [ε, A_sub]; field_simp [hsr_pos.ne']
            calc _ ≤ (C_lam l * A_sub ^ l) * ε ^ l :=
                  hnorm_comp.trans (mul_le_mul hbd_lam hprod_sc (Finset.prod_nonneg fun _ _ => norm_nonneg _)
                    (mul_nonneg (hC_lam_pos l).le (pow_nonneg hA_sub_pos.le l)))
              _ = C_lam l * (ε * A_sub) ^ l := by rw [mul_pow]; ring
              _ = C_lam l * (100 : ℝ) ^ l := by rw [hεA_sub]
          have hnorm_ofReal : ‖Complex.ofRealCLM‖ ≤ 1 :=
            ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by simp
          have hcomp_ofR : ‖iteratedFDeriv ℝ l (fun z : Space 3 => ((lam_fn θ (θ + ε • z) : ℝ) : ℂ)) (ψ_U w)‖ ≤
              ‖iteratedFDeriv ℝ l (fun z : Space 3 => lam_fn θ (θ + ε • z)) (ψ_U w)‖ := by
            have hclm := Complex.ofRealCLM.iteratedFDeriv_comp_left
              (((hΘ_cd θ hθ_mem).comp ((contDiff_const (c := θ)).add (contDiff_id.const_smul ε))).contDiffAt (x := ψ_U w))
              (i := l) (by simp)
            change ‖iteratedFDeriv ℝ l (⇑Complex.ofRealCLM ∘ lam_fn θ ∘ fun x => θ + ε • id x) (ψ_U w)‖ ≤
              ‖iteratedFDeriv ℝ l (lam_fn θ ∘ fun x => θ + ε • id x) (ψ_U w)‖
            rw [hclm]
            exact (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans
              (mul_le_of_le_one_left (norm_nonneg _) hnorm_ofReal)
          exact hcomp_ofR.trans (hlin_bd.trans (Finset.single_le_sum
            (f := fun k : Fin 5 => C_lam k.1 * (100 : ℝ) ^ k.1)
            (fun k _ => mul_nonneg (hC_lam_pos k.1).le (by positivity))
            (Finset.mem_univ (⟨l, by omega⟩ : Fin 5))))
        have hlcomp_bd : ∀ i ≤ 4,
            ‖iteratedFDerivWithin ℝ i (fun z => ((lam_fn θ (θ + ε • ψ_U z) : ℝ) : ℂ)) Ω_w w‖ ≤
              C_lcomp := by
          intro i hi
          have hC_l : ∀ l ≤ i,
              ‖iteratedFDerivWithin ℝ l (fun z : Space 3 => ((lam_fn θ (θ + ε • z) : ℝ) : ℂ)) Set.univ (ψ_U w)‖ ≤
                C_lam_max := fun l hl => by rw [iteratedFDerivWithin_univ]; exact hlam_sc_bd l (hl.trans hi)
          have hD_ψ : ∀ l, 1 ≤ l → l ≤ i → ‖iteratedFDerivWithin ℝ l ψ_U Ω_w w‖ ≤ C_geom ^ l :=
            fun l hl1 hli => (hψ_bd l (hli.trans hi)).trans (by simpa using pow_le_pow_right₀ hC_geom_ge1 hl1)
          have hcomp := norm_iteratedFDerivWithin_comp_le hlam_sc_cd.contDiffOn hpsi_w
            (by simp) uniqueDiffOn_univ hΩw_open.uniqueDiffOn (Set.mapsTo_univ _ _) hwΩ hC_l hD_ψ
          have hfac : (i.factorial : ℝ) ≤ 24 := by
            have : i.factorial ≤ 24 := by interval_cases i <;> decide
            exact_mod_cast this
          have hpow : C_geom ^ i ≤ C_geom ^ 4 := pow_le_pow_right₀ hC_geom_ge1 hi
          exact hcomp.trans (mul_le_mul (mul_le_mul_of_nonneg_right hfac hC_lam_max_pos.le) hpow
            (by positivity) (by positivity))
        -- Helper for multiplying two bounded `ContDiffOn` functions on `Ω_w`
        have hmul_bd : ∀ (f₁ f₂ : Space 3 → ℂ) (M₁ M₂ : ℝ),
            0 ≤ M₁ → 0 ≤ M₂ →
            ContDiffOn ℝ (∞ : WithTop ℕ∞) f₁ Ω_w → ContDiffOn ℝ (∞ : WithTop ℕ∞) f₂ Ω_w →
            (∀ i ≤ 4, ‖iteratedFDerivWithin ℝ i f₁ Ω_w w‖ ≤ M₁) →
            (∀ i ≤ 4, ‖iteratedFDerivWithin ℝ i f₂ Ω_w w‖ ≤ M₂) →
            ∀ i ≤ 4, ‖iteratedFDerivWithin ℝ i (fun z => f₁ z * f₂ z) Ω_w w‖ ≤ 16 * M₁ * M₂ := by
          intro f₁ f₂ M₁ M₂ hM₁ hM₂ hf₁ hf₂ hb₁ hb₂ i hi
          have hm := norm_iteratedFDerivWithin_mul_le hf₁ hf₂ hΩw_open.uniqueDiffOn hwΩ (n := i) (by simp)
          have hsum_ch : (∑ k ∈ Finset.range (i + 1), (i.choose k : ℝ)) ≤ 16 := by
            have hpow2 : (∑ k ∈ Finset.range (i + 1), (i.choose k : ℝ)) = (2 : ℝ) ^ i := by
              exact_mod_cast Nat.sum_range_choose i
            rw [hpow2]
            interval_cases i <;> norm_num
          calc ‖iteratedFDerivWithin ℝ i (fun z => f₁ z * f₂ z) Ω_w w‖
              ≤ ∑ k ∈ Finset.range (i + 1), (i.choose k : ℝ) *
                  ‖iteratedFDerivWithin ℝ k f₁ Ω_w w‖ * ‖iteratedFDerivWithin ℝ (i - k) f₂ Ω_w w‖ := hm
            _ ≤ ∑ k ∈ Finset.range (i + 1), (i.choose k : ℝ) * M₁ * M₂ := by
                refine Finset.sum_le_sum fun k hk => ?_
                have hki : k ≤ i := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
                exact mul_le_mul (mul_le_mul_of_nonneg_left (hb₁ k (hki.trans hi)) (Nat.cast_nonneg _))
                  (hb₂ (i - k) (by omega)) (norm_nonneg _) (by positivity)
            _ = (∑ k ∈ Finset.range (i + 1), (i.choose k : ℝ)) * (M₁ * M₂) := by
                rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => by ring
            _ ≤ 16 * (M₁ * M₂) := mul_le_mul_of_nonneg_right hsum_ch (mul_nonneg hM₁ hM₂)
            _ = 16 * M₁ * M₂ := by ring
        have hlam_cd_w : ContDiffOn ℝ (∞ : WithTop ℕ∞) (fun z => ((lam_fn θ (θ + ε • ψ_U z) : ℝ) : ℂ)) Ω_w :=
          hlam_sc_cd.comp_contDiffOn hpsi_w
        have hh_cd_w : ContDiffOn ℝ (∞ : WithTop ℕ∞) (fun z => h (subcapRad (ε, z)) (θ + ε • ψ_U z)) Ω_w :=
          hh_sc_cd.comp_contDiffOn (hrad_w.prodMk hpsi_w)
        have hl2_bd := hmul_bd _ _ C_lcomp C_lcomp (by positivity) (by positivity)
          hlam_cd_w hlam_cd_w hlcomp_bd hlcomp_bd
        have hpref_bd : ∀ i ≤ 4, ‖iteratedFDerivWithin ℝ i (fun z => subcapPref (ε, z)) Ω_w w‖ ≤ C_geom := by
          intro i hi
          rw [iteratedFDerivWithin_of_isOpen i hΩw_open hwΩ]
          exact (hG_w i hi).1
        have hpl_bd := hmul_bd _ _ C_geom C_l2 (by positivity) (by positivity)
          hpref_w (hlam_cd_w.mul hlam_cd_w) hpref_bd (fun i hi => by
            simpa [C_l2, sq, mul_assoc] using hl2_bd i hi)
        have hfull_bd := hmul_bd _ _ C_pl (C_hcomp * M) (by positivity) (by positivity)
          (hpref_w.mul (hlam_cd_w.mul hlam_cd_w)) hh_cd_w
          (fun i hi => by simpa [C_pl, mul_assoc] using hpl_bd i hi) hhcomp_bd j hj
        -- Pull out the constant factor `(r : ℂ)` from `F_smooth`
        have hFsm_eq : F_smooth = fun z => ((r : ℝ) : ℂ) •
            ((subcapPref (ε, z) * (((lam_fn θ (θ + ε • ψ_U z) : ℝ) : ℂ) *
              ((lam_fn θ (θ + ε • ψ_U z) : ℝ) : ℂ))) * h (subcapRad (ε, z)) (θ + ε • ψ_U z)) := by
          ext z; dsimp [F_smooth]; push_cast; ring
        rw [hFsm_eq]
        have hsmul_w : iteratedFDerivWithin ℝ j (fun z => ((r : ℝ) : ℂ) •
            ((subcapPref (ε, z) * (((lam_fn θ (θ + ε • ψ_U z) : ℝ) : ℂ) *
              ((lam_fn θ (θ + ε • ψ_U z) : ℝ) : ℂ))) * h (subcapRad (ε, z)) (θ + ε • ψ_U z))) Ω_w w =
            ((r : ℝ) : ℂ) • iteratedFDerivWithin ℝ j
              (fun z => (subcapPref (ε, z) * (((lam_fn θ (θ + ε • ψ_U z) : ℝ) : ℂ) *
                ((lam_fn θ (θ + ε • ψ_U z) : ℝ) : ℂ))) * h (subcapRad (ε, z)) (θ + ε • ψ_U z)) Ω_w w := by
          rw [iteratedFDerivWithin_of_isOpen j hΩw_open hwΩ, iteratedFDerivWithin_of_isOpen j hΩw_open hwΩ]
          exact iteratedFDeriv_const_smul_apply
            (((hpref_w.mul (hlam_cd_w.mul hlam_cd_w)).mul hh_cd_w).contDiffAt (hΩw_open.mem_nhds hwΩ) |>.of_le (by simp))
            (a := ((r : ℝ) : ℂ))
        rw [hsmul_w, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr_pos]
        calc r * ‖iteratedFDerivWithin ℝ j _ Ω_w w‖
            ≤ r * (16 * C_pl * (C_hcomp * M)) := mul_le_mul_of_nonneg_left hfull_bd hr_pos.le
          _ = C_sym * r * M := by dsimp [C_sym]; ring
      · -- Outside the compact set `K_supp`, `F = 0` on a neighborhood of `w`!
        have hK_closed : IsClosed {z : Space 3 | c₀ / 2 ≤ z 0 ∧ ‖z‖ ≤ 2 * C₀} := by
          change IsClosed ({z : Space 3 | c₀ / 2 ≤ z 0} ∩ {z : Space 3 | ‖z‖ ≤ 2 * C₀})
          exact (isClosed_le continuous_const (PiLp.continuous_apply 2 (fun _ => ℝ) 0)).inter
            (isClosed_le continuous_norm continuous_const)
        have hmem : {z : Space 3 | c₀ / 2 ≤ z 0 ∧ ‖z‖ ≤ 2 * C₀}ᶜ ∈ nhds w :=
          hK_closed.isOpen_compl.mem_nhds hwK
        have hEq0 : F =ᶠ[nhds w] (fun _ => (0 : ℂ)) :=
          Filter.eventually_of_mem hmem fun z hz => hF_supp z hz
        rw [(hEq0.iteratedFDeriv ℝ j).eq_of_nhds]
        have hzero_j : ‖iteratedFDeriv ℝ j (fun _ : Space 3 => (0 : ℂ)) w‖ = 0 := by
          rcases j with _ | j'
          · simp
          · rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero j'), Pi.zero_apply, norm_zero]
        rw [hzero_j]
        positivity
    -- Apply `invFourierTransform_L1_of_C4` to `F`
    have hF_supp_ball : ∀ w : Space 3, R_box < ‖w‖ → F w = 0 :=
      fun w hw => hF_supp w (fun ⟨_, hle⟩ => by
        have : 2 * C₀ ≤ R_box := le_max_right _ _
        linarith)
    have hF_L1 := hL1_4 F R_box (C_sym * r * M) hR_box_ge1 (by positivity) hF_cd hF_supp_ball hF_deriv
    -- Integrability of `F` and `G`
    have hF_int : Integrable F volume := by
      have hcs : HasCompactSupport F :=
        HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Space 3) R_box)
          (fun w hw => by
            rw [Metric.mem_closedBall, dist_zero_right]
            by_contra hgt; push Not at hgt; exact hw (hF_supp_ball w hgt))
      exact hF_cd.continuous.integrable_of_hasCompactSupport hcs
    have hG_eq : ∀ w : Space 3,
        G (U (D_map w)) = F w * ePhase (-(inner ℝ v_shift (U (D_map w)))) := by
      intro w; dsimp [F]
      rw [mul_assoc, ← ePhase_add, add_neg_cancel, ePhase_zero, mul_one]
    -- Show `G` is integrable (via linear change of variables `U ∘ D_map`)
    have hG_int : Integrable G volume := by
      have hG_cont : Continuous G := by
        let D_inv : Space 3 → Space 3 := fun z => toL ![z 0, ε⁻¹ * z 1, ε⁻¹ * z 2]
        have hD_inv_cont : Continuous D_inv :=
          (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
            fin_cases i <;> [exact PiLp.continuous_apply 2 _ 0;
              exact continuous_const.mul (PiLp.continuous_apply 2 _ 1);
              exact continuous_const.mul (PiLp.continuous_apply 2 _ 2)])
        have hG_formula : G = fun ξ => F (D_inv (U.symm ξ)) * ePhase (-(inner ℝ v_shift ξ)) := by
          ext ξ
          have hDD : D_map (D_inv (U.symm ξ)) = U.symm ξ := by
            ext i; fin_cases i <;> simp [D_map, D_inv, toL, mul_inv_cancel_left₀ hε_pos.ne']
          have h1 := hG_eq (D_inv (U.symm ξ))
          rw [hDD, U.apply_symm_apply] at h1
          exact h1
        rw [hG_formula]
        exact (hF_cd.continuous.comp (hD_inv_cont.comp U.symm.continuous)).mul
          (continuous_ePhase.comp (continuous_inner.comp (continuous_const.prodMk continuous_id)).neg)
      have hG_cs : HasCompactSupport G :=
        HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Space 3) (2 * C₀))
          (fun ξ hξ => by
            rw [Metric.mem_closedBall, dist_zero_right]
            by_contra hgt; push Not at hgt
            apply hξ
            by_cases h0 : ‖ξ‖ = 0
            · simp [G, polarToFreq, h0]
            · simp only [G, polarToFreq, h0, ↓reduceDIte, polarDensity, h_sub]
              have hnotI : ‖ξ‖ ∉ Icc c₀ C₀ := fun hI => by linarith [hI.2]
              rw [h_rhosupp ‖ξ‖ hnotI _, mul_zero, mul_zero, mul_zero])
      exact hG_cont.integrable_of_hasCompactSupport hG_cs
    have hscale := eLpNorm_invFourierTransform_frame_scale U hε_pos v_shift F G hF_int hG_eq
    have hG_invF_cont : Continuous (polarInvFourier (polarDensity P (h_sub θ))) := by
      have heq : polarInvFourier (polarDensity P (h_sub θ)) = 𝓕⁻ G := by
        ext x
        simp only [polarInvFourier, invFourierTransform, G, Real.fourierInv_eq, Circle.smul_def,
          Real.fourierChar_apply, ePhase]
        refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
        dsimp only; rw [smul_eq_mul, mul_comm, real_inner_comm]; congr 2; push_cast; ring
      rw [heq]
      exact VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
        (show Continuous (fun p : Space 3 × Space 3 => -(inner ℝ p.1 p.2)) from continuous_inner.neg) hG_int
    refine ⟨hG_int, hG_invF_cont, ?_⟩
    show eLpNorm (invFourierTransform G) 1 volume ≤ _
    rw [hscale]
    exact hF_L1.trans (ENNReal.ofReal_le_ofReal (by dsimp [C_L1_4]; ring_nf; exact le_rfl))
  -- Sum over `Θ_act` using linearity of `invFourierTransform` and `eLpNorm` triangle inequality
  have hpol_sum : polarInvFourier (polarDensity P h) =
      fun x => ∑ θ ∈ Θ_act, polarInvFourier (polarDensity P (h_sub θ)) x := by
    ext x
    unfold polarInvFourier invFourierTransform
    simp_rw [hfreq_sum, Finset.sum_mul]
    have hint_t : ∀ θ ∈ Θ_act, Integrable
        (fun ξ => polarToFreq (polarDensity P (h_sub θ)) ξ * ePhase (inner ℝ x ξ)) volume := by
      intro θ hθ
      have hmeas : AEStronglyMeasurable
          (fun ξ => polarToFreq (polarDensity P (h_sub θ)) ξ * ePhase (inner ℝ x ξ)) volume :=
        (hsingle θ hθ).1.aestronglyMeasurable.mul
          (continuous_ePhase.comp (continuous_inner.comp (continuous_const.prodMk continuous_id))).aestronglyMeasurable
      exact (hsingle θ hθ).1.norm.mono' hmeas (Filter.Eventually.of_forall fun ξ => by
        rw [norm_mul, ePhase_norm, mul_one])
    have hsum_int : ∀ (S : Finset (Space 3)), S ⊆ Θ_act →
        Integrable (fun ξ => ∑ θ ∈ S, polarToFreq (polarDensity P (h_sub θ)) ξ * ePhase (inner ℝ x ξ)) volume ∧
        (∫ ξ : Space 3, ∑ θ ∈ S, polarToFreq (polarDensity P (h_sub θ)) ξ * ePhase (inner ℝ x ξ)) =
        ∑ θ ∈ S, ∫ ξ : Space 3, polarToFreq (polarDensity P (h_sub θ)) ξ * ePhase (inner ℝ x ξ) := by
      intro S
      induction S using Finset.induction_on with
      | empty => intro _; exact ⟨integrable_zero _ _ _, by simp⟩
      | insert a s ha ih =>
        intro hsub_S
        have ha_mem : a ∈ Θ_act := hsub_S (Finset.mem_insert_self a s)
        have hs_sub : s ⊆ Θ_act := (Finset.subset_insert a s).trans hsub_S
        obtain ⟨hs_int, hs_eq⟩ := ih hs_sub
        simp_rw [Finset.sum_insert ha]
        exact ⟨(hint_t a ha_mem).add hs_int, by rw [integral_add (hint_t a ha_mem) hs_int, hs_eq]⟩
    exact (hsum_int Θ_act Finset.Subset.rfl).2
  have htri : eLpNorm (polarInvFourier (polarDensity P h)) 1 volume ≤
      ∑ θ ∈ Θ_act, eLpNorm (polarInvFourier (polarDensity P (h_sub θ))) 1 volume := by
    rw [hpol_sum]
    have hrec : ∀ (S : Finset (Space 3)), S ⊆ Θ_act →
        Continuous (fun x => ∑ θ ∈ S, polarInvFourier (polarDensity P (h_sub θ)) x) ∧
        eLpNorm (fun x => ∑ θ ∈ S, polarInvFourier (polarDensity P (h_sub θ)) x) 1 volume ≤
          ∑ θ ∈ S, eLpNorm (polarInvFourier (polarDensity P (h_sub θ))) 1 volume := by
      intro S
      induction S using Finset.induction_on with
      | empty => intro _; exact ⟨continuous_const, by simp⟩
      | insert a s ha ih =>
        intro hsub_S
        have ha_mem : a ∈ Θ_act := hsub_S (Finset.mem_insert_self a s)
        have hs_sub : s ⊆ Θ_act := (Finset.subset_insert a s).trans hsub_S
        obtain ⟨hs_cont, hs_le⟩ := ih hs_sub
        have ha_cont := (hsingle a ha_mem).2.1
        have hfn : (fun x => ∑ θ ∈ insert a s, polarInvFourier (polarDensity P (h_sub θ)) x) =
            polarInvFourier (polarDensity P (h_sub a)) +
              (fun x => ∑ θ ∈ s, polarInvFourier (polarDensity P (h_sub θ)) x) := by
          ext x; exact Finset.sum_insert ha
        rw [hfn, Finset.sum_insert ha]
        refine ⟨ha_cont.add hs_cont, ?_⟩
        rw [eLpNorm_one_eq_lintegral_eNorm (ha_cont.add hs_cont).aestronglyMeasurable,
          eLpNorm_one_eq_lintegral_eNorm ha_cont.aestronglyMeasurable]
        have hpt_le : (∫⁻ x : Space 3, ‖(polarInvFourier (polarDensity P (h_sub a)) +
            fun x => ∑ θ ∈ s, polarInvFourier (polarDensity P (h_sub θ)) x) x‖ₑ) ≤
            (∫⁻ x : Space 3, ‖polarInvFourier (polarDensity P (h_sub a)) x‖ₑ) +
            (∫⁻ x : Space 3, ‖∑ θ ∈ s, polarInvFourier (polarDensity P (h_sub θ)) x‖ₑ) := by
          rw [← lintegral_add_left ha_cont.measurable.eNorm]
          exact lintegral_mono fun x => eNorm_add_le _ _
        rw [← eLpNorm_one_eq_lintegral_eNorm hs_cont.aestronglyMeasurable] at hpt_le
        exact hpt_le.trans (add_le_add le_rfl hs_le)
    exact (hrec Θ_act Finset.Subset.rfl).2
  calc eLpNorm (polarInvFourier (polarDensity P h)) 1 volume
      ≤ ∑ θ ∈ Θ_act, eLpNorm (polarInvFourier (polarDensity P (h_sub θ))) 1 volume := htri
    _ ≤ ∑ _θ ∈ Θ_act, ENNReal.ofReal (C_L1_4 * C_sym * r * M) :=
        Finset.sum_le_sum fun θ hθ => (hsingle θ hθ).2.2
    _ = ENNReal.ofReal ((Θ_act.card : ℝ) * (C_L1_4 * C_sym * r * M)) := by
        rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    _ ≤ ENNReal.ofReal (C_cap * (r ^ 2 / A_supp ^ 2) * M) := by
        refine ENNReal.ofReal_le_ofReal ?_
        calc (Θ_act.card : ℝ) * (C_L1_4 * C_sym * r * M)
            ≤ (C_pack * (100 * (R_cap + 2)) ^ 2 * (r / A_supp ^ 2)) * (C_L1_4 * C_sym * r * M) :=
              mul_le_mul_of_nonneg_right hΘ_act_card (by positivity)
          _ = C_cap * (r ^ 2 / A_supp ^ 2) * M := by dsimp [C_cap]; ring

/-- **Lemma 6.1 Corollary (Full-Sphere `L¹` Estimate in `ℝ³`)**:
For any `P = (y, r)` with `1 ≤ r` and `HasAmpBoundJ 4 (√r) M h` supported in `[c₀, C₀]`,
`‖ℛ g_P[h]‖_{L¹(ℝ³)} ≤ C_full * r² * M`. -/
lemma lem_6_1_full_sphere_L1_bound
    (c₀ C₀ : ℝ) (hc₀ : 0 < c₀) (hc₀C₀ : c₀ < C₀) :
    ∃ C_full : ℝ, 0 < C_full ∧
      ∀ (P : Param 3) (M : ℝ) (h : ℝ → Space 3 → ℂ),
        1 ≤ P.2 → 0 ≤ M →
        (∀ ρ : ℝ, ρ ∉ Icc c₀ C₀ → ∀ u, h ρ u = 0) →
        HasAmpBoundJ 4 (Real.sqrt P.2) M h →
        eLpNorm (polarInvFourier (polarDensity P h)) 1 volume ≤
          ENNReal.ofReal (C_full * P.2 ^ 2 * M) := by
  obtain ⟨C_cap, hC_cap_pos, hCap⟩ := lem_6_1_cap_L1_bound c₀ C₀ 2 hc₀ hc₀C₀ (by norm_num)
  let θ₀ : Space 3 := WithLp.toLp 2 ![1, 0, 0]
  have hθ₀ : θ₀ ∈ unitSphere 3 := by
    rw [unitSphere, Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_three]
    simp [θ₀]
  refine ⟨C_cap, hC_cap_pos, fun P M h hr1 hM hsupp hh => ?_⟩
  have h1 : 1 ≤ Real.sqrt P.2 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hr1
  have hcap_triv : ∀ ρ : ℝ, ∀ u ∈ unitSphere 3, 2 / (1 : ℝ) < ‖u - θ₀‖ → h ρ u = 0 := by
    intro ρ u hu hgt
    exfalso
    have hu1 : ‖u‖ = 1 := by simpa [unitSphere, Metric.mem_sphere, dist_zero_right] using hu
    have hθ1 : ‖θ₀‖ = 1 := by simpa [unitSphere, Metric.mem_sphere, dist_zero_right] using hθ₀
    have hle : ‖u - θ₀‖ ≤ 2 := by
      calc ‖u - θ₀‖ ≤ ‖u‖ + ‖θ₀‖ := norm_sub_le u θ₀
        _ = 2 := by rw [hu1, hθ1]; norm_num
    linarith
  simpa using hCap P 1 M θ₀ h hr1 le_rfl h1 hM hθ₀ hsupp hcap_triv hh

end

end ZeroLossLocalSmoothing.Proofs.Assembly3DProp63L1
