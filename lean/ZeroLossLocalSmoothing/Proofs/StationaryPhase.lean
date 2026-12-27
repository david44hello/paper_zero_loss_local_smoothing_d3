-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ZeroLossLocalSmoothing.Proofs.Wave2Interfaces
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Lemmas 2.1 and 2.2: Stationary Phase for Spherical Measure and Half-Wave Atom Asymptotics

Proves unconditionally (zero external inputs) for all `d ≥ 3`:
- `lem_2_1_sigma_expansion`: `SigmaExpansionProp d` (`lem:sigma-expansion`),
- `lem_2_2_FP_asymp`: `FPAsympProp d` (`lem:FP-asymp`).
-/

@[expose] public section

open Finset MeasureTheory Set
open scoped ENNReal ContDiff Topology

namespace ZeroLossLocalSmoothing.Proofs

noncomputable section

/-! ### Elementary `ePhase`, Exponent, and Calculus Identities -/

private lemma ePhase_zero : ePhase 0 = 1 := by
  simp [ePhase]

private lemma ePhase_add (a b : ℝ) : ePhase (a + b) = ePhase a * ePhase b := by
  simp [ePhase, mul_add, Complex.exp_add]

private lemma ePhase_conj (t : ℝ) : starRingEnd ℂ (ePhase t) = ePhase (-t) := by
  rw [ePhase, ePhase, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]
  ring

private lemma ePhase_add_neg (t : ℝ) : ePhase t * ePhase (-t) = 1 := by
  rw [← ePhase_add, add_neg_cancel, ePhase_zero]

private lemma ePhase_neg_add (t : ℝ) : ePhase (-t) * ePhase t = 1 := by
  rw [← ePhase_add, neg_add_cancel, ePhase_zero]

private lemma norm_ePhase (t : ℝ) : ‖ePhase t‖ = 1 := by
  rw [ePhase, Complex.norm_exp]
  have hre : (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ)).re = 0 := by
    simp
  rw [hre, Real.exp_zero]

private lemma ePhase_eq_cos_add_sin (u : ℝ) :
    ePhase u = (Real.cos (2 * Real.pi * u) : ℂ) + (Real.sin (2 * Real.pi * u) : ℂ) * Complex.I := by
  unfold ePhase
  have h : 2 * (Real.pi : ℂ) * Complex.I * (u : ℂ) = ((2 * Real.pi * u : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

private lemma contDiff_ePhase : ContDiff ℝ (∞ : WithTop ℕ∞) ePhase := by
  have hfun : ePhase = fun t : ℝ =>
      (Real.cos (2 * Real.pi * t) : ℂ) + (Real.sin (2 * Real.pi * t) : ℂ) * Complex.I := by
    ext t
    exact ePhase_eq_cos_add_sin t
  rw [hfun]
  have hlin : ContDiff ℝ (∞ : WithTop ℕ∞) (fun t : ℝ => 2 * Real.pi * t) :=
    contDiff_const.mul contDiff_id
  have hcos : ContDiff ℝ (∞ : WithTop ℕ∞) (fun t : ℝ => (Real.cos (2 * Real.pi * t) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (Real.contDiff_cos.comp hlin)
  have hsin : ContDiff ℝ (∞ : WithTop ℕ∞) (fun t : ℝ => (Real.sin (2 * Real.pi * t) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (Real.contDiff_sin.comp hlin)
  exact hcos.add (hsin.mul contDiff_const)

private lemma continuous_ePhase_mul (α : ℝ) : Continuous (fun t : ℝ => ePhase (α * t)) :=
  contDiff_ePhase.continuous.comp (continuous_const.mul continuous_id)

private lemma hasDerivAt_ePhase_mul (α : ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => ePhase (α * s))
      (2 * Real.pi * Complex.I * (α : ℂ) * ePhase (α * t)) t := by
  have hfun : (fun s : ℝ => ePhase (α * s)) = fun s : ℝ =>
      (Real.cos (2 * Real.pi * α * s) : ℂ) + (Real.sin (2 * Real.pi * α * s) : ℂ) * Complex.I := by
    ext s
    rw [ePhase_eq_cos_add_sin, ← mul_assoc (2 * Real.pi) α s]
  rw [hfun, ePhase_eq_cos_add_sin, ← mul_assoc (2 * Real.pi) α t]
  have hlin : HasDerivAt (fun s : ℝ => 2 * Real.pi * α * s) (2 * Real.pi * α) t := by
    simpa using (hasDerivAt_id t).const_mul (2 * Real.pi * α)
  have hcosR : HasDerivAt (fun s : ℝ => Real.cos (2 * Real.pi * α * s))
      (-Real.sin (2 * Real.pi * α * t) * (2 * Real.pi * α)) t :=
    (Real.hasDerivAt_cos (2 * Real.pi * α * t)).comp t hlin
  have hsinR : HasDerivAt (fun s : ℝ => Real.sin (2 * Real.pi * α * s))
      (Real.cos (2 * Real.pi * α * t) * (2 * Real.pi * α)) t :=
    (Real.hasDerivAt_sin (2 * Real.pi * α * t)).comp t hlin
  have hcosC : HasDerivAt (fun s : ℝ => (Real.cos (2 * Real.pi * α * s) : ℂ))
      ((-Real.sin (2 * Real.pi * α * t) * (2 * Real.pi * α) : ℝ) : ℂ) t :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hcosR
  have hsinC : HasDerivAt (fun s : ℝ => (Real.sin (2 * Real.pi * α * s) : ℂ))
      ((Real.cos (2 * Real.pi * α * t) * (2 * Real.pi * α) : ℝ) : ℂ) t :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hsinR
  have hcomb := hcosC.add (hsinC.mul_const Complex.I)
  convert hcomb using 1
  simp only [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_ofNat]
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  linear_combination (2 * (Real.pi : ℂ) * (α : ℂ) * (Real.sin (2 * Real.pi * α * t) : ℂ)) * hI

private lemma sDecay_pos {d : ℕ} (hd : 3 ≤ d) : 0 < sDecay d := by
  unfold sDecay
  have : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  linarith

private lemma one_le_sDecay {d : ℕ} (hd : 3 ≤ d) : 1 ≤ sDecay d := by
  unfold sDecay
  have : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  linarith

private lemma two_mul_sDecay (d : ℕ) : 2 * sDecay d = (d : ℝ) - 1 := by
  unfold sDecay
  ring

private lemma rpow_sDecay_cancel {d : ℕ} (hd : 3 ≤ d) {r u : ℝ} (hr : 0 < r) (hu : 0 < u) :
    (r / u) ^ sDecay d * (r * u) ^ sDecay d = r ^ (d - 1) := by
  rw [← Real.mul_rpow (div_nonneg hr.le hu.le) (mul_nonneg hr.le hu.le)]
  have hmul : (r / u) * (r * u) = r ^ (2 : ℕ) := by
    rw [div_mul_eq_mul_div, ← mul_assoc, mul_div_cancel_right₀ _ hu.ne', ← sq]
  rw [hmul, ← Real.rpow_natCast r 2, ← Real.rpow_mul hr.le]
  have hexp : ((2 : ℕ) : ℝ) * sDecay d = ((d - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_ofNat, two_mul_sDecay, Nat.cast_sub (by omega), Nat.cast_one]
  rw [hexp, Real.rpow_natCast]

private lemma rpow_div_mul_div {r ρ u s : ℝ} (hr : 0 < r) (hρ : 0 < ρ) (hu : 0 < u) :
    (r / ρ) ^ s * (ρ / u) ^ s = (r / u) ^ s := by
  rw [← Real.mul_rpow (div_nonneg hr.le hρ.le) (div_nonneg hρ.le hu.le),
    div_mul_div_cancel₀ hρ.ne']

private lemma deriv_conj (g : ℝ → ℂ) (x : ℝ) :
    deriv (fun t => starRingEnd ℂ (g t)) x = starRingEnd ℂ (deriv g x) := by
  have heq : (fun t => starRingEnd ℂ (g t)) = (Complex.conjCLE : ℂ →L[ℝ] ℂ) ∘ g := rfl
  rw [heq]
  by_cases hg : DifferentiableAt ℝ g x
  · simpa using (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt x hg.hasDerivAt).deriv
  · have hng : ¬ DifferentiableAt ℝ ((Complex.conjCLE : ℂ →L[ℝ] ℂ) ∘ g) x := by
      intro h
      apply hg
      have hcomp := Complex.conjCLE.toContinuousLinearMap.differentiableAt.comp x h
      convert hcomp using 1
      ext t
      simp [Function.comp_def, Complex.conjCLE_apply]
    rw [deriv_zero_of_not_differentiableAt hg, deriv_zero_of_not_differentiableAt hng, map_zero]

private lemma iteratedDeriv_conj (j : ℕ) (f : ℝ → ℂ) (x : ℝ) :
    iteratedDeriv j (fun t => starRingEnd ℂ (f t)) x = starRingEnd ℂ (iteratedDeriv j f x) := by
  induction j generalizing x with
  | zero =>
    simp [iteratedDeriv_zero]
  | succ k ih =>
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    have hfun : iteratedDeriv k (fun t => starRingEnd ℂ (f t)) =
        fun t => starRingEnd ℂ (iteratedDeriv k f t) := by
      ext t
      exact ih t
    rw [hfun, deriv_conj]

private lemma deriv_sub_const_C (f : ℝ → ℂ) (c : ℂ) (x : ℝ) :
    deriv (fun t => f t - c) x = deriv f x := by
  by_cases hf : DifferentiableAt ℝ f x
  · simpa using (hf.hasDerivAt.sub (hasDerivAt_const x c)).deriv
  · have hnf : ¬ DifferentiableAt ℝ (fun t => f t - c) x := by
      intro h
      apply hf
      have h1 : DifferentiableAt ℝ (fun t => (f t - c) + c) x := h.add (differentiableAt_const c)
      simpa using h1
    rw [deriv_zero_of_not_differentiableAt hf, deriv_zero_of_not_differentiableAt hnf]

private lemma iteratedDeriv_sub_const_of_pos {j : ℕ} (hj : 0 < j) (f : ℝ → ℂ) (c : ℂ) (x : ℝ) :
    iteratedDeriv j (fun t => f t - c) x = iteratedDeriv j f x := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  clear hj
  induction k generalizing x with
  | zero =>
    conv_lhs => rw [iteratedDeriv_succ]
    conv_rhs => rw [iteratedDeriv_succ]
    have h0 : iteratedDeriv 0 (fun t => f t - c) = fun t => f t - c := by
      ext t
      simp [iteratedDeriv_zero]
    have h1 : iteratedDeriv 0 f = f := by
      ext t
      simp [iteratedDeriv_zero]
    rw [h0, h1, deriv_sub_const_C]
  | succ m ih =>
    conv_lhs => rw [iteratedDeriv_succ]
    conv_rhs => rw [iteratedDeriv_succ]
    have hfun : iteratedDeriv (m + 1) (fun t => f t - c) = iteratedDeriv (m + 1) f := by
      ext t
      exact ih t
    rw [hfun]

private lemma deriv_const_mul_of_ne_zero {c : ℂ} (hc : c ≠ 0) (g : ℝ → ℂ) (x : ℝ) :
    deriv (fun t => c * g t) x = c * deriv g x := by
  by_cases hg : DifferentiableAt ℝ g x
  · exact (hg.hasDerivAt.const_mul c).deriv
  · have hng : ¬ DifferentiableAt ℝ (fun t => c * g t) x := by
      intro h
      apply hg
      have h1 : DifferentiableAt ℝ (fun t => c⁻¹ * (c * g t)) x := h.const_mul c⁻¹
      convert h1 using 1
      ext t
      simp [inv_mul_cancel_left₀ hc]
    rw [deriv_zero_of_not_differentiableAt hg, deriv_zero_of_not_differentiableAt hng, mul_zero]

private lemma deriv_comp_mul_const {a : ℝ} (ha : a ≠ 0) (g : ℝ → ℂ) (x : ℝ) :
    deriv (fun t => g (a * t)) x = (a : ℂ) * deriv g (a * x) := by
  by_cases hg : DifferentiableAt ℝ g (a * x)
  · have hlin : HasDerivAt (fun t : ℝ => a * t) a x := by
      simpa using (hasDerivAt_id x).const_mul a
    have hcomp : HasDerivAt (fun t : ℝ => g (a * t)) (a • deriv g (a * x)) x := by
      simpa [Function.comp_def] using hg.hasDerivAt.scomp x hlin
    rw [hcomp.deriv, Complex.real_smul]
  · have hng : ¬ DifferentiableAt ℝ (fun t => g (a * t)) x := by
      intro h
      apply hg
      have hlin : DifferentiableAt ℝ (fun y : ℝ => a⁻¹ * y) (a * x) :=
        differentiableAt_id.const_mul a⁻¹
      have h' : DifferentiableAt ℝ (fun t => g (a * t)) (a⁻¹ * (a * x)) := by
        rwa [inv_mul_cancel_left₀ ha]
      have hcomp := h'.comp (a * x) hlin
      convert hcomp using 1
      ext y
      simp [Function.comp_def, mul_inv_cancel_left₀ ha]
    rw [deriv_zero_of_not_differentiableAt hg, deriv_zero_of_not_differentiableAt hng, mul_zero]

private lemma iteratedDeriv_comp_mul_const (j : ℕ) {a : ℝ} (ha : a ≠ 0) (g : ℝ → ℂ) (x : ℝ) :
    iteratedDeriv j (fun t => g (a * t)) x = ((a ^ j : ℝ) : ℂ) * iteratedDeriv j g (a * x) := by
  induction j generalizing x with
  | zero =>
    simp [iteratedDeriv_zero]
  | succ k ih =>
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    have hfun : iteratedDeriv k (fun t => g (a * t)) =
        fun t => ((a ^ k : ℝ) : ℂ) * iteratedDeriv k g (a * t) := by
      ext t
      exact ih t
    rw [hfun]
    have hak : ((a ^ k : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (pow_ne_zero k ha)
    rw [deriv_const_mul_of_ne_zero hak, deriv_comp_mul_const ha]
    push_cast
    ring

private lemma iteratedDeriv_eventuallyEq_zero {f : ℝ → ℂ} {x : ℝ} (hf : f =ᶠ[𝓝 x] 0) (k : ℕ) :
    iteratedDeriv k f =ᶠ[𝓝 x] 0 := by
  induction k with
  | zero =>
    have h0 : iteratedDeriv 0 f = f := by
      ext t
      simp [iteratedDeriv_zero]
    rw [h0]
    exact hf
  | succ m ih =>
    have hsucc : iteratedDeriv (m + 1) f = deriv (iteratedDeriv m f) := by
      ext t
      rw [iteratedDeriv_succ]
    rw [hsucc]
    filter_upwards [ih.deriv] with t ht
    rw [ht]
    exact deriv_const t (0 : ℂ)

private lemma iteratedDeriv_ofReal_rpow (k : ℕ) (α : ℝ) {v : ℝ} (hv : 0 < v) :
    iteratedDeriv k (fun t : ℝ => ((t ^ α : ℝ) : ℂ)) v =
      ((∏ i ∈ Finset.range k, (α - (i : ℝ)) : ℝ) : ℂ) * ((v ^ (α - (k : ℝ)) : ℝ) : ℂ) := by
  induction k generalizing v with
  | zero =>
    simp [iteratedDeriv_zero]
  | succ m ih =>
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv m (fun t : ℝ => ((t ^ α : ℝ) : ℂ)) =ᶠ[𝓝 v]
        fun t : ℝ =>
          ((∏ i ∈ Finset.range m, (α - (i : ℝ)) : ℝ) : ℂ) * ((t ^ (α - (m : ℝ)) : ℝ) : ℂ) := by
      filter_upwards [isOpen_Ioi.mem_nhds hv] with t ht
      exact ih ht
    rw [hev.deriv_eq]
    have hpowR : HasDerivAt (fun t : ℝ => t ^ (α - (m : ℝ)))
        ((α - (m : ℝ)) * v ^ (α - (m : ℝ) - 1)) v :=
      Real.hasDerivAt_rpow_const (p := α - (m : ℝ)) (Or.inl hv.ne')
    have hpowC : HasDerivAt (fun t : ℝ => ((t ^ (α - (m : ℝ)) : ℝ) : ℂ))
        (((α - (m : ℝ)) * v ^ (α - (m : ℝ) - 1) : ℝ) : ℂ) v :=
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt v hpowR
    have hmul := hpowC.const_mul ((∏ i ∈ Finset.range m, (α - (i : ℝ)) : ℝ) : ℂ)
    rw [hmul.deriv, Finset.prod_range_succ]
    have hexp : α - (m : ℝ) - 1 = α - ((m + 1 : ℕ) : ℝ) := by
      push_cast
      ring
    rw [hexp]
    push_cast
    ring

private def negLIE : ℝ ≃ₗᵢ[ℝ] ℝ where
  toFun x := -x
  invFun x := -x
  left_inv := neg_neg
  right_inv := neg_neg
  map_add' := neg_add
  map_smul' r x := by simp
  norm_map' := norm_neg

open Real in
private lemma contDiffOn_ofReal_rpow (α : ℝ) :
    ContDiffOn ℝ (∞ : WithTop ℕ∞) (fun t : ℝ => ((t ^ α : ℝ) : ℂ)) (Ioi (0 : ℝ)) := by
  intro x hx
  have h1 : ContDiffAt ℝ (∞ : WithTop ℕ∞) (fun t : ℝ => t ^ α) x :=
    contDiffAt_rpow_const_of_ne (ne_of_gt hx)
  exact (Complex.ofRealCLM.contDiff.contDiffAt.comp x h1).contDiffWithinAt

private lemma contDiffOn_iteratedDeriv_of_isOpen {f : ℝ → ℂ} {s : Set ℝ}
    (hf : ContDiffOn ℝ (∞ : WithTop ℕ∞) f s) (hs : IsOpen s) (k : ℕ) :
    ContDiffOn ℝ (∞ : WithTop ℕ∞) (iteratedDeriv k f) s := by
  induction k with
  | zero =>
    have h0 : iteratedDeriv 0 f = f := by
      ext t
      simp [iteratedDeriv_zero]
    rwa [h0]
  | succ m ih =>
    have hsucc : iteratedDeriv (m + 1) f = deriv (iteratedDeriv m f) := by
      ext t
      rw [iteratedDeriv_succ]
    rw [hsucc]
    intro x hx
    have hAt : ContDiffAt ℝ (∞ : WithTop ℕ∞) (iteratedDeriv m f) x :=
      (ih x hx).contDiffAt (hs.mem_nhds hx)
    have hfderiv : ContDiffAt ℝ (∞ : WithTop ℕ∞) (fderiv ℝ (iteratedDeriv m f)) x :=
      hAt.fderiv_right (by simp)
    exact ((ContinuousLinearMap.apply ℝ ℂ (1 : ℝ)).contDiff.contDiffAt.comp x hfderiv).contDiffWithinAt

private lemma iteratedDeriv_mul_on {f g : ℝ → ℂ} {s : Set ℝ}
    (hf : ContDiffOn ℝ (∞ : WithTop ℕ∞) f s) (hg : ContDiffOn ℝ (∞ : WithTop ℕ∞) g s)
    (hs : IsOpen s) (n : ℕ) {x : ℝ} (hx : x ∈ s) :
    iteratedDeriv n (fun t => f t * g t) x =
      ∑ k ∈ Finset.range (n + 1),
        (Nat.choose n k : ℂ) * iteratedDeriv k f x * iteratedDeriv (n - k) g x := by
  have hle : (n : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) := by
    exact_mod_cast (le_top : (n : ℕ∞) ≤ ⊤)
  have hfAt : ContDiffAt ℝ n f x := ((hf x hx).contDiffAt (hs.mem_nhds hx)).of_le hle
  have hgAt : ContDiffAt ℝ n g x := ((hg x hx).contDiffAt (hs.mem_nhds hx)).of_le hle
  simpa using iteratedDeriv_fun_mul hfAt hgAt

private lemma abs_rpow_sub_one_le {s : ℝ} (hs : 1 ≤ s) {u : ℝ} (hu₁ : 1 / 2 ≤ u) (hu₂ : u ≤ 2) :
    |u ^ s - 1| ≤ s * (2 : ℝ) ^ (s - 1) * |u - 1| := by
  have hmem : ∀ t ∈ Set.uIcc (1 : ℝ) u, (1 / 2 : ℝ) ≤ t ∧ t ≤ 2 := by
    intro t ht
    rcases le_total 1 u with h | h
    · rw [Set.uIcc_of_le h] at ht
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    · rw [Set.uIcc_of_ge h] at ht
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hderiv : ∀ t ∈ Set.uIcc (1 : ℝ) u, HasDerivAt (fun x : ℝ => x ^ s) (s * t ^ (s - 1)) t := by
    intro t ht
    have ht_pos : 0 < t := by linarith [(hmem t ht).1]
    exact Real.hasDerivAt_rpow_const (p := s) (Or.inl ht_pos.ne')
  have hcont : ContinuousOn (fun t : ℝ => s * t ^ (s - 1)) (Set.uIcc (1 : ℝ) u) := by
    intro t ht
    have ht_pos : 0 < t := by linarith [(hmem t ht).1]
    exact (continuousAt_const.mul
      (Real.continuousAt_rpow_const t (s - 1) (Or.inl ht_pos.ne'))).continuousWithinAt
  have hftc : (∫ t in (1 : ℝ)..u, s * t ^ (s - 1)) = u ^ s - 1 := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x : ℝ => x ^ s)
      hderiv hcont.intervalIntegrable
    simpa [Real.one_rpow] using h
  rw [← hftc, ← Real.norm_eq_abs]
  refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => ?_
  have ht' : t ∈ Set.uIcc (1 : ℝ) u := Set.Ioc_subset_Icc_self ht
  have ⟨ht₁, ht₂⟩ := hmem t ht'
  have ht_pos : 0 < t := by linarith
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg ht_pos.le _))]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ht_pos.le ht₂ (by linarith)) (by linarith)

private lemma iteratedDeriv_congr_of_eventuallyEq {f g : ℝ → ℂ} {x : ℝ}
    (h : f =ᶠ[𝓝 x] g) (k : ℕ) :
    iteratedDeriv k f x = iteratedDeriv k g x := by
  have hfun : iteratedDeriv k f =ᶠ[𝓝 x] iteratedDeriv k g := by
    induction k with
    | zero =>
      have hf0 : iteratedDeriv 0 f = f := by ext t; simp [iteratedDeriv_zero]
      have hg0 : iteratedDeriv 0 g = g := by ext t; simp [iteratedDeriv_zero]
      rw [hf0, hg0]
      exact h
    | succ m ih =>
      have hf1 : iteratedDeriv (m + 1) f = deriv (iteratedDeriv m f) := by
        ext t; rw [iteratedDeriv_succ]
      have hg1 : iteratedDeriv (m + 1) g = deriv (iteratedDeriv m g) := by
        ext t; rw [iteratedDeriv_succ]
      rw [hf1, hg1]
      exact ih.deriv
  exact hfun.eq_of_nhds

private lemma iteratedDeriv_succ_deriv (n : ℕ) (f : ℝ → ℂ) (x : ℝ) :
    iteratedDeriv (n + 1) f x = iteratedDeriv n (deriv f) x := by
  induction n generalizing x with
  | zero =>
    rw [iteratedDeriv_succ]
    have h0 : iteratedDeriv 0 f = f := by ext t; simp [iteratedDeriv_zero]
    rw [h0]
    simp [iteratedDeriv_zero]
  | succ m ih =>
    conv_lhs => rw [iteratedDeriv_succ]
    conv_rhs => rw [iteratedDeriv_succ]
    have hfun : iteratedDeriv (m + 1) f = iteratedDeriv m (deriv f) := by
      ext t
      exact ih t
    rw [hfun]

private lemma iteratedDeriv_const_mul_of_ne_zero (k : ℕ) {c : ℂ} (hc : c ≠ 0) (g : ℝ → ℂ) (x : ℝ) :
    iteratedDeriv k (fun t => c * g t) x = c * iteratedDeriv k g x := by
  induction k generalizing x with
  | zero =>
    simp [iteratedDeriv_zero]
  | succ m ih =>
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    have hfun : iteratedDeriv m (fun t => c * g t) = fun t => c * iteratedDeriv m g t := by
      ext t
      exact ih t
    rw [hfun, deriv_const_mul_of_ne_zero hc]

private lemma iteratedDeriv_comp_inv_bound_pos (c : ℝ) (hc : 0 < c) :
    ∀ (n : ℕ) (h : ℝ → ℂ), ContDiff ℝ (∞ : WithTop ℕ∞) h →
      ∃ C : ℝ, 0 < C ∧ ∀ v : ℝ, 1 ≤ v →
        ‖iteratedDeriv (n + 1) (fun t => h (c / t)) v‖ ≤ C * v ^ (-1 - ((n + 1 : ℕ) : ℝ)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro h hh
    have hdh : ContDiff ℝ (∞ : WithTop ℕ∞) (deriv h) := by
      rw [← contDiffOn_univ]
      have h1 : deriv h = iteratedDeriv 1 h := by
        ext t
        rw [iteratedDeriv_succ]
        simp [iteratedDeriv_zero]
      rw [h1]
      exact contDiffOn_iteratedDeriv_of_isOpen hh.contDiffOn isOpen_univ 1
    have hderiv_eq : ∀ t : ℝ, 0 < t →
        deriv (fun s => h (c / s)) t =
          (-(c : ℂ) * ((t ^ (-2 : ℝ) : ℝ) : ℂ)) * deriv h (c / t) := by
      intro t ht
      have hinv : HasDerivAt (fun s : ℝ => c / s) (-c / t ^ 2) t := by
        have h1 : HasDerivAt (fun s : ℝ => s⁻¹) (-(t ^ 2)⁻¹) t := hasDerivAt_inv ht.ne'
        have h2 := h1.const_mul c
        convert h2 using 1
        · ext s; exact div_eq_mul_inv c s
        · rw [div_eq_mul_inv]; ring
      have hh_at : HasDerivAt h (deriv h (c / t)) (c / t) :=
        ((hh.contDiffOn.differentiableOn (by simp)).differentiableAt
          (isOpen_univ.mem_nhds (Set.mem_univ _))).hasDerivAt
      have hcomp : HasDerivAt (fun s : ℝ => h (c / s)) ((-c / t ^ 2) • deriv h (c / t)) t := by
        simpa [Function.comp_def] using hh_at.scomp t hinv
      rw [hcomp.deriv, Complex.real_smul]
      have hpow : t ^ (-2 : ℝ) = (t ^ 2)⁻¹ := by
        rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg ht.le, Real.rpow_natCast]
      rw [hpow, div_eq_mul_inv]
      push_cast
      ring
    have hM : ∀ k : ℕ, ∃ M : ℝ, 0 < M ∧
        (k ≤ n → ∀ v : ℝ, 1 ≤ v →
          ‖iteratedDeriv (n - k) (fun s => deriv h (c / s)) v‖ ≤
            M * v ^ (if n - k = 0 then (0 : ℝ) else -1 - ((n - k : ℕ) : ℝ))) := by
      intro k
      by_cases hkn : k ≤ n
      · by_cases hnk : n - k = 0
        · have hcont : ContinuousOn (deriv h) (Icc (0 : ℝ) c) := hdh.continuous.continuousOn
          obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
          refine ⟨max M₀ 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun _ v hv => ?_⟩
          rw [if_pos hnk, hnk, iteratedDeriv_zero, Real.rpow_zero, mul_one]
          have hcv : c / v ∈ Icc (0 : ℝ) c :=
            ⟨div_nonneg hc.le (by linarith), div_le_self hc.le hv⟩
          exact le_trans (hM₀ (c / v) hcv) (le_max_left _ _)
        · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hnk
          have hmn : m < n := by omega
          obtain ⟨M, hMpos, hMbd⟩ := ih m hmn (deriv h) hdh
          refine ⟨M, hMpos, fun _ v hv => ?_⟩
          rw [if_neg hnk, hm]
          exact hMbd v hv
      · exact ⟨1, zero_lt_one, fun h' => absurd h' hkn⟩
    choose M hM_pos hM_bd using hM
    let C : ℝ := 1 + ∑ k ∈ Finset.range (n + 1),
      (Nat.choose n k : ℝ) * (c * |∏ i ∈ Finset.range k, ((-2 : ℝ) - (i : ℝ))|) * M k
    have hC_pos : 0 < C := by
      have hsum_nn : 0 ≤ ∑ k ∈ Finset.range (n + 1),
          (Nat.choose n k : ℝ) * (c * |∏ i ∈ Finset.range k, ((-2 : ℝ) - (i : ℝ))|) * M k :=
        Finset.sum_nonneg fun k _ =>
          mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hc.le (abs_nonneg _)))
            (hM_pos k).le
      linarith
    refine ⟨C, hC_pos, fun v hv => ?_⟩
    have hv_pos : 0 < v := lt_of_lt_of_le zero_lt_one hv
    let f₁ : ℝ → ℂ := fun t => -(c : ℂ) * ((t ^ (-2 : ℝ) : ℝ) : ℂ)
    let f₂ : ℝ → ℂ := fun t => deriv h (c / t)
    have hf₁_smooth : ContDiffOn ℝ (∞ : WithTop ℕ∞) f₁ (Ioi (0 : ℝ)) :=
      contDiffOn_const.mul (contDiffOn_ofReal_rpow (-2))
    have hf₂_smooth : ContDiffOn ℝ (∞ : WithTop ℕ∞) f₂ (Ioi (0 : ℝ)) :=
      hdh.contDiffOn.comp (contDiffOn_const.div contDiffOn_id fun t (ht : 0 < t) => ht.ne')
        (fun _ _ => Set.mem_univ _)
    have hev : deriv (fun s => h (c / s)) =ᶠ[𝓝 v] fun t => f₁ t * f₂ t := by
      filter_upwards [isOpen_Ioi.mem_nhds hv_pos] with t ht
      exact hderiv_eq t ht
    rw [iteratedDeriv_succ_deriv, iteratedDeriv_congr_of_eventuallyEq hev n,
      iteratedDeriv_mul_on hf₁_smooth hf₂_smooth isOpen_Ioi n hv_pos]
    have hnc : -(c : ℂ) ≠ 0 := neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hc.ne')
    calc ‖∑ k ∈ Finset.range (n + 1),
          (Nat.choose n k : ℂ) * iteratedDeriv k f₁ v * iteratedDeriv (n - k) f₂ v‖
        ≤ ∑ k ∈ Finset.range (n + 1),
            ‖(Nat.choose n k : ℂ) * iteratedDeriv k f₁ v * iteratedDeriv (n - k) f₂ v‖ :=
          norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.range (n + 1),
            ((Nat.choose n k : ℝ) * (c * |∏ i ∈ Finset.range k, ((-2 : ℝ) - (i : ℝ))|) * M k) *
              v ^ (-1 - ((n + 1 : ℕ) : ℝ)) := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          have hf1_eq : iteratedDeriv k f₁ v =
              -(c : ℂ) * (((∏ i ∈ Finset.range k, ((-2 : ℝ) - (i : ℝ)) : ℝ) : ℂ) *
                ((v ^ ((-2 : ℝ) - (k : ℝ)) : ℝ) : ℂ)) := by
            rw [iteratedDeriv_const_mul_of_ne_zero k hnc (fun t => ((t ^ (-2 : ℝ) : ℝ) : ℂ)) v,
              iteratedDeriv_ofReal_rpow k (-2) hv_pos]
          have hf1_norm : ‖iteratedDeriv k f₁ v‖ =
              c * |∏ i ∈ Finset.range k, ((-2 : ℝ) - (i : ℝ))| * v ^ ((-2 : ℝ) - (k : ℝ)) := by
            rw [hf1_eq, norm_mul, norm_mul, norm_neg, Complex.norm_real, Complex.norm_real,
              Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
              abs_of_pos hc, abs_of_nonneg (Real.rpow_nonneg hv_pos.le _)]
            ring
          have hf2_bd := hM_bd k hkn v hv
          have hexp_le : v ^ ((-2 : ℝ) - (k : ℝ)) *
              v ^ (if n - k = 0 then (0 : ℝ) else -1 - ((n - k : ℕ) : ℝ)) ≤
              v ^ (-1 - ((n + 1 : ℕ) : ℝ)) := by
            rw [← Real.rpow_add hv_pos]
            refine Real.rpow_le_rpow_of_exponent_le hv ?_
            split_ifs with hnk
            · have hkeq : k = n := by omega
              subst hkeq
              push_cast
              linarith
            · have hsub : ((n - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := by
                rw [Nat.cast_sub hkn]
              rw [hsub]
              push_cast
              linarith
          rw [norm_mul, norm_mul, Complex.norm_natCast, hf1_norm]
          calc (Nat.choose n k : ℝ) *
                (c * |∏ i ∈ Finset.range k, ((-2 : ℝ) - (i : ℝ))| * v ^ ((-2 : ℝ) - (k : ℝ))) *
                ‖iteratedDeriv (n - k) f₂ v‖
              ≤ (Nat.choose n k : ℝ) *
                (c * |∏ i ∈ Finset.range k, ((-2 : ℝ) - (i : ℝ))| * v ^ ((-2 : ℝ) - (k : ℝ))) *
                (M k * v ^ (if n - k = 0 then (0 : ℝ) else -1 - ((n - k : ℕ) : ℝ))) :=
                mul_le_mul_of_nonneg_left hf2_bd
                  (mul_nonneg (Nat.cast_nonneg _)
                    (mul_nonneg (mul_nonneg hc.le (abs_nonneg _)) (Real.rpow_nonneg hv_pos.le _)))
            _ = ((Nat.choose n k : ℝ) * (c * |∏ i ∈ Finset.range k, ((-2 : ℝ) - (i : ℝ))|) * M k) *
                (v ^ ((-2 : ℝ) - (k : ℝ)) *
                  v ^ (if n - k = 0 then (0 : ℝ) else -1 - ((n - k : ℕ) : ℝ))) := by ring
            _ ≤ ((Nat.choose n k : ℝ) * (c * |∏ i ∈ Finset.range k, ((-2 : ℝ) - (i : ℝ))|) * M k) *
                v ^ (-1 - ((n + 1 : ℕ) : ℝ)) :=
                mul_le_mul_of_nonneg_left hexp_le
                  (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hc.le (abs_nonneg _)))
                    (hM_pos k).le)
      _ = (∑ k ∈ Finset.range (n + 1),
            (Nat.choose n k : ℝ) * (c * |∏ i ∈ Finset.range k, ((-2 : ℝ) - (i : ℝ))|) * M k) *
            v ^ (-1 - ((n + 1 : ℕ) : ℝ)) := (Finset.sum_mul _ _ _).symm
      _ ≤ C * v ^ (-1 - ((n + 1 : ℕ) : ℝ)) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hv_pos.le _)
          simp only [C]
          linarith

private lemma iteratedDeriv_comp_inv_bound (c : ℝ) (hc : 0 < c) (j : ℕ)
    (h : ℝ → ℂ) (hh : ContDiff ℝ (∞ : WithTop ℕ∞) h) (h0 : h 0 = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ v : ℝ, 1 ≤ v →
      ‖iteratedDeriv j (fun t => h (c / t)) v‖ ≤ C * v ^ (-1 - (j : ℝ)) := by
  cases j with
  | zero =>
    have hdh : Continuous (deriv h) := by
      have h1 : deriv h = iteratedDeriv 1 h := by
        ext t
        rw [iteratedDeriv_succ]
        simp [iteratedDeriv_zero]
      rw [h1]
      have hcd := contDiffOn_iteratedDeriv_of_isOpen hh.contDiffOn isOpen_univ 1
      rw [← continuousOn_univ]
      exact hcd.continuousOn
    obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hdh.continuousOn : ContinuousOn (deriv h) (Icc (0 : ℝ) c))
    set M := max M₀ 1
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    refine ⟨M * c, mul_pos hM_pos hc, fun v hv => ?_⟩
    simp only [iteratedDeriv_zero, Nat.cast_zero, sub_zero]
    have hv_pos : 0 < v := lt_of_lt_of_le zero_lt_one hv
    have hcv_nn : 0 ≤ c / v := div_nonneg hc.le hv_pos.le
    have hcv_le : c / v ≤ c := div_le_self hc.le hv
    have hftc : (∫ s in (0 : ℝ)..(c / v), deriv h s) = h (c / v) - h 0 := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt ?_ ?_
      · intro s _
        exact ((hh.contDiffOn.differentiableOn (by simp)).differentiableAt
          (isOpen_univ.mem_nhds (Set.mem_univ _))).hasDerivAt
      · exact hdh.continuousOn.intervalIntegrable
    rw [h0, sub_zero] at hftc
    rw [← hftc, Real.rpow_neg_one]
    have hbd : ∀ s ∈ Set.uIoc (0 : ℝ) (c / v), ‖deriv h s‖ ≤ M := by
      intro s hs
      rw [Set.uIoc_of_le hcv_nn] at hs
      exact le_trans (hM₀ s ⟨hs.1.le, le_trans hs.2 hcv_le⟩) (le_max_left _ _)
    calc ‖∫ s in (0 : ℝ)..(c / v), deriv h s‖
        ≤ M * |c / v - 0| := intervalIntegral.norm_integral_le_of_norm_le_const hbd
      _ = M * c * v⁻¹ := by rw [sub_zero, abs_of_nonneg hcv_nn, div_eq_mul_inv, mul_assoc]
  | succ n =>
    exact iteratedDeriv_comp_inv_bound_pos c hc n h hh

/-! ### Part 1: Stationary Phase Expansion for `sphereMeasure d r` (Lemma 2.1) -/

private lemma exists_smooth_cutoff :
    ∃ φ : ℝ → ℝ,
      ContDiff ℝ (∞ : WithTop ℕ∞) φ ∧
      (∀ t : ℝ, t ≤ 1 / 4 → φ t = 0) ∧
      (∀ t : ℝ, 3 / 4 ≤ t → φ t = 1) ∧
      (∀ t : ℝ, 0 ≤ φ t ∧ φ t ≤ 1) := by
  refine ⟨fun t => Real.smoothTransition (2 * t - 1 / 2), ?_, ?_, ?_, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro t
    exact Real.smoothTransition.contDiffAt.comp t
      ((contDiff_const.mul contDiff_id).sub contDiff_const).contDiffAt
  · intro t ht
    rw [Real.smoothTransition.zero_iff_nonpos]
    linarith
  · intro t ht
    exact Real.smoothTransition.one_of_one_le (by linarith)
  · intro t
    exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

private def phiNeg : ℝ → ℝ :=
  exists_smooth_cutoff.choose

private def phiPos (t : ℝ) : ℝ :=
  phiNeg (-t)

private def phiMid (t : ℝ) : ℝ :=
  1 - phiNeg t - phiPos t

private lemma phiNeg_smooth : ContDiff ℝ (∞ : WithTop ℕ∞) phiNeg :=
  exists_smooth_cutoff.choose_spec.1

private lemma phiNeg_eq_zero {t : ℝ} (ht : t ≤ 1 / 4) : phiNeg t = 0 :=
  exists_smooth_cutoff.choose_spec.2.1 t ht

private lemma phiNeg_eq_one {t : ℝ} (ht : 3 / 4 ≤ t) : phiNeg t = 1 :=
  exists_smooth_cutoff.choose_spec.2.2.1 t ht

private lemma phiNeg_bounds (t : ℝ) : 0 ≤ phiNeg t ∧ phiNeg t ≤ 1 :=
  exists_smooth_cutoff.choose_spec.2.2.2 t

private lemma phi_partition (t : ℝ) : phiPos t + phiNeg t + phiMid t = 1 := by
  unfold phiMid
  ring

private lemma phiMid_even (t : ℝ) : phiMid (-t) = phiMid t := by
  unfold phiMid phiPos
  simp only [neg_neg]
  ring

private lemma phiMid_eq_zero_of_abs {t : ℝ} (ht : 3 / 4 ≤ |t|) : phiMid t = 0 := by
  unfold phiMid phiPos
  rcases le_total 0 t with h0 | h0
  · rw [abs_of_nonneg h0] at ht
    rw [phiNeg_eq_one ht, phiNeg_eq_zero (by linarith)]
    ring
  · rw [abs_of_nonpos h0] at ht
    rw [phiNeg_eq_zero (by linarith), phiNeg_eq_one ht]
    ring

/-- Surface area `ω_{d-2}` of `𝕊^{d-2} ⊂ ℝ^{d-1}` for `d ≥ 3`. -/
private def omegaSphere (d : ℕ) : ℝ :=
  ((volume : Measure (Space (d - 1))).toSphere Set.univ).toReal

/-- Half-integral of `widehat(σ_1)` corresponding to the `t = +1` pole (negative phase `e(-v)`). -/
private def sigmaHalfNeg (d : ℕ) (v : ℝ) : ℂ :=
  (omegaSphere d : ℂ) * ∫ t in Ioo (-1 : ℝ) 1,
    ePhase (-v * t) * (((1 - t ^ 2) ^ (sDecay d - 1) * (phiNeg t + phiMid t / 2) : ℝ) : ℂ)

/-- Half-integral of `widehat(σ_1)` corresponding to the `t = -1` pole (positive phase `e(+v)`). -/
private def sigmaHalfPos (d : ℕ) (v : ℝ) : ℂ :=
  (omegaSphere d : ℂ) * ∫ t in Ioo (-1 : ℝ) 1,
    ePhase (-v * t) * (((1 - t ^ 2) ^ (sDecay d - 1) * (phiPos t + phiMid t / 2) : ℝ) : ℂ)

/-- Amplitude `b_-(v)` on `(0, ∞)`. -/
private def bNeg (d : ℕ) (v : ℝ) : ℂ :=
  ((v ^ sDecay d : ℝ) : ℂ) * ePhase v * sigmaHalfNeg d v

/-- Amplitude `b_+(v) = conj (b_-(v))` on `(0, ∞)`. -/
private def bPos (d : ℕ) (v : ℝ) : ℂ :=
  starRingEnd ℂ (bNeg d v)

private lemma sigmaHalfPos_eq_conj_sigmaHalfNeg (d : ℕ) (v : ℝ) :
    sigmaHalfPos d v = starRingEnd ℂ (sigmaHalfNeg d v) := by
  unfold sigmaHalfPos sigmaHalfNeg
  rw [map_mul, Complex.conj_ofReal]
  congr 1
  rw [show starRingEnd ℂ (∫ t in Ioo (-1 : ℝ) 1,
        ePhase (-v * t) * (((1 - t ^ 2) ^ (sDecay d - 1) * (phiNeg t + phiMid t / 2) : ℝ) : ℂ)) =
      Complex.conjCLE (∫ t in Ioo (-1 : ℝ) 1,
        ePhase (-v * t) * (((1 - t ^ 2) ^ (sDecay d - 1) * (phiNeg t + phiMid t / 2) : ℝ) : ℂ)) from rfl]
  rw [← Complex.conjCLE.integral_comp_comm]
  rw [← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioo]
  have hneg := negLIE.measurePreserving.integral_comp
    negLIE.toHomeomorph.measurableEmbedding
    ((Ioo (-1 : ℝ) 1).indicator (fun t : ℝ =>
      Complex.conjCLE (ePhase (-v * t) *
        (((1 - t ^ 2) ^ (sDecay d - 1) * (phiNeg t + phiMid t / 2) : ℝ) : ℂ))))
  rw [← hneg]
  congr 1
  ext t
  change (Ioo (-1 : ℝ) 1).indicator (fun s : ℝ =>
      ePhase (-v * s) * (((1 - s ^ 2) ^ (sDecay d - 1) * (phiPos s + phiMid s / 2) : ℝ) : ℂ)) t =
    (Ioo (-1 : ℝ) 1).indicator (fun s : ℝ =>
      Complex.conjCLE (ePhase (-v * s) *
        (((1 - s ^ 2) ^ (sDecay d - 1) * (phiNeg s + phiMid s / 2) : ℝ) : ℂ))) (-t)
  simp only [Set.indicator]
  have hmem : (-t ∈ Ioo (-1 : ℝ) 1) ↔ (t ∈ Ioo (-1 : ℝ) 1) := by
    simp only [Set.mem_Ioo]
    constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
  by_cases ht : t ∈ Ioo (-1 : ℝ) 1
  · rw [if_pos ht, if_pos (hmem.mpr ht)]
    change ePhase (-v * t) * (((1 - t ^ 2) ^ (sDecay d - 1) * (phiPos t + phiMid t / 2) : ℝ) : ℂ) =
      starRingEnd ℂ (ePhase (-v * -t) *
        (((1 - (-t) ^ 2) ^ (sDecay d - 1) * (phiNeg (-t) + phiMid (-t) / 2) : ℝ) : ℂ))
    rw [map_mul, ePhase_conj, Complex.conj_ofReal]
    simp only [neg_sq, phiMid_even]
    have he1 : -(-v * -t) = -v * t := by ring
    rw [he1]
    rfl
  · rw [if_neg ht, if_neg (mt hmem.mp ht)]

private def householderLIE {d : ℕ} (w e₀ : Space d) (hw : ‖w‖ = 1) (he₀ : ‖e₀‖ = 1) :
    { U : Space d ≃ₗᵢ[ℝ] Space d // U e₀ = w } := by
  by_cases hwe : w = e₀
  · exact ⟨LinearIsometryEquiv.refl ℝ (Space d), by simpa using hwe.symm⟩
  · set a : Space d := w - e₀ with ha_def
    have ha_ne : a ≠ 0 := sub_ne_zero.mpr hwe
    have ha_pos : 0 < ‖a‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr ha_ne)
    have ha_ne0 : ‖a‖ ^ 2 ≠ 0 := ha_pos.ne'
    let T : Space d → Space d := fun x => x - (2 * inner ℝ x a / ‖a‖ ^ 2) • a
    have hinner_a : inner ℝ a a = ‖a‖ ^ 2 := real_inner_self_eq_norm_sq a
    have hT_inner : ∀ x : Space d, inner ℝ (T x) a = -inner ℝ x a := by
      intro x
      simp only [T, inner_sub_left, real_inner_smul_left, hinner_a]
      field_simp [ha_ne0]
      ring
    have hT_inv : ∀ x : Space d, T (T x) = x := by
      intro x
      simp only [T, hT_inner]
      rw [sub_sub, ← add_smul]
      have hcoeff : 2 * inner ℝ x a / ‖a‖ ^ 2 + 2 * -inner ℝ x a / ‖a‖ ^ 2 = 0 := by ring
      rw [hcoeff, zero_smul, sub_zero]
    have hT_norm : ∀ x : Space d, ‖T x‖ = ‖x‖ := by
      intro x
      have hsq : ‖T x‖ ^ 2 = ‖x‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
        simp only [T, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
          hinner_a, real_inner_comm a x]
        field_simp [ha_ne0]
        ring
      nlinarith [norm_nonneg (T x), norm_nonneg x]
    have hT_add : ∀ x y : Space d, T (x + y) = T x + T y := by
      intro x y
      simp only [T, inner_add_left]
      have hsplit : 2 * (inner ℝ x a + inner ℝ y a) / ‖a‖ ^ 2 =
          2 * inner ℝ x a / ‖a‖ ^ 2 + 2 * inner ℝ y a / ‖a‖ ^ 2 := by ring
      rw [hsplit, add_smul]
      abel
    have hT_smul : ∀ (c : ℝ) (x : Space d), T (c • x) = c • T x := by
      intro c x
      simp only [T, real_inner_smul_left, smul_sub, smul_smul]
      congr 2
      ring
    have hnorm_a_sq : ‖a‖ ^ 2 = 2 - 2 * inner ℝ w e₀ := by
      rw [ha_def, ← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hw, he₀, real_inner_comm e₀ w]
      ring
    have hinner_wa : 2 * inner ℝ w a = ‖a‖ ^ 2 := by
      rw [ha_def, inner_sub_right, real_inner_self_eq_norm_sq, hw, hnorm_a_sq]
      ring
    have hTw : T w = e₀ := by
      dsimp only [T]
      rw [hinner_wa, div_self ha_ne0, one_smul, ha_def]
      abel
    have hTe : T e₀ = w := by
      rw [← hTw, hT_inv]
    refine ⟨{
      toFun := T
      invFun := T
      left_inv := hT_inv
      right_inv := hT_inv
      map_add' := hT_add
      map_smul' := hT_smul
      norm_map' := hT_norm
    }, hTe⟩

private lemma volumeIoiPow_real_Iio_one (d : ℕ) (hd : 3 ≤ d) :
    (Measure.volumeIoiPow (d - 1)).real (Iio (⟨1, zero_lt_one⟩ : Ioi (0 : ℝ))) = 1 / (d : ℝ) := by
  have h1 : (Measure.volumeIoiPow (d - 1)).real (Iio (⟨1, zero_lt_one⟩ : Ioi (0 : ℝ))) =
      ∫ ρ : Ioi (0 : ℝ), (Iio (⟨1, zero_lt_one⟩ : Ioi (0 : ℝ))).indicator (fun _ => (1 : ℝ)) ρ
        ∂(Measure.volumeIoiPow (d - 1)) := by
    rw [integral_indicator measurableSet_Iio, setIntegral_const, smul_eq_mul, mul_one]
  rw [h1, Measure.volumeIoiPow, integral_withDensity_eq_integral_toReal_smul]
  swap
  · fun_prop
  swap
  · exact Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hrew : (fun ρ : Ioi (0 : ℝ) =>
      (ENNReal.ofReal (ρ.1 ^ (d - 1))).toReal •
        (Iio (⟨1, zero_lt_one⟩ : Ioi (0 : ℝ))).indicator (fun _ => (1 : ℝ)) ρ) =
      fun ρ : Ioi (0 : ℝ) => (Ioo (0 : ℝ) 1).indicator (fun t : ℝ => t ^ (d - 1)) ρ.1 := by
    ext ρ
    have hρ : 0 < ρ.1 := ρ.2
    rw [ENNReal.toReal_ofReal (pow_nonneg hρ.le _), smul_eq_mul]
    by_cases hlt : ρ.1 < 1
    · have hm1 : ρ ∈ Iio (⟨1, zero_lt_one⟩ : Ioi (0 : ℝ)) := hlt
      have hm2 : ρ.1 ∈ Ioo (0 : ℝ) 1 := ⟨hρ, hlt⟩
      simp [Set.indicator, hm1, hm2]
    · have hm1 : ρ ∉ Iio (⟨1, zero_lt_one⟩ : Ioi (0 : ℝ)) := hlt
      have hm2 : ρ.1 ∉ Ioo (0 : ℝ) 1 := fun h => hlt h.2
      simp [Set.indicator, hm1, hm2]
  rw [hrew, integral_subtype_comap measurableSet_Ioi
      (fun t : ℝ => (Ioo (0 : ℝ) 1).indicator (fun s : ℝ => s ^ (d - 1)) t),
    ← integral_indicator measurableSet_Ioi]
  have hind : (Ioi (0 : ℝ)).indicator ((Ioo (0 : ℝ) 1).indicator (fun s : ℝ => s ^ (d - 1))) =
      (Ioo (0 : ℝ) 1).indicator (fun s : ℝ => s ^ (d - 1)) := by
    ext t
    by_cases ht : t ∈ Ioo (0 : ℝ) 1
    · simp [Set.indicator, ht, ht.1]
    · simp [Set.indicator, ht]
  rw [hind, integral_indicator measurableSet_Ioo,
    setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hftc : (∫ t in (0 : ℝ)..1, t ^ (d - 1)) = (1 : ℝ) ^ d / (d : ℝ) - (0 : ℝ) ^ d / (d : ℝ) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t : ℝ => t ^ d / (d : ℝ)) ?_ ?_
    · intro t _
      have hpow : HasDerivAt (fun s : ℝ => s ^ d) ((d : ℝ) * t ^ (d - 1)) t := hasDerivAt_pow d t
      have hdiv := hpow.div_const (d : ℝ)
      convert hdiv using 1
      rw [mul_div_cancel_left₀ _ hd_pos.ne']
    · exact (continuous_pow (d - 1)).continuousOn.intervalIntegrable
  rw [hftc, one_pow, zero_pow (by omega : d ≠ 0), zero_div, sub_zero]

private lemma ball_radial_dir_integral (d : ℕ) (hd : 3 ≤ d)
    {f : Space d → ℂ} (hf : Continuous f) :
    (∫ x : Space d, (Metric.ball (0 : Space d) 1 \ {0}).indicator (fun y => f (‖y‖⁻¹ • y)) x) =
      (((1 / (d : ℝ) : ℝ) : ℂ)) *
        ∫ u : Metric.sphere (0 : Space d) 1, f (u : Space d)
          ∂(volume : Measure (Space d)).toSphere := by
  haveI : Nontrivial (Space d) := by
    refine ⟨⟨EuclideanSpace.single ⟨0, by omega⟩ 1, 0, ?_⟩⟩
    intro h
    have h0 := congr_arg (fun v : Space d => v ⟨0, by omega⟩) h
    simp at h0
  let F : Space d → ℂ :=
    (Metric.ball (0 : Space d) 1 \ {0}).indicator (fun y => f (‖y‖⁻¹ • y))
  let G : Metric.sphere (0 : Space d) 1 × Ioi (0 : ℝ) → ℂ := fun p =>
    (Iio (⟨1, zero_lt_one⟩ : Ioi (0 : ℝ))).indicator (fun _ => (1 : ℂ)) p.2 * f (p.1 : Space d)
  have hG_int : Integrable G
      ((volume : Measure (Space d)).toSphere.prod (Measure.volumeIoiPow (d - 1))) := by
    obtain ⟨M₀, hM₀⟩ := (isCompact_sphere (0 : Space d) 1).exists_bound_of_continuousOn hf.continuousOn
    set M : ℝ := max M₀ 0
    have hM_nn : 0 ≤ M := le_max_right _ _
    let S : Set (Metric.sphere (0 : Space d) 1 × Ioi (0 : ℝ)) :=
      Set.univ ×ˢ Iio (⟨1, zero_lt_one⟩ : Ioi (0 : ℝ))
    have hS_meas : MeasurableSet S := MeasurableSet.univ.prod measurableSet_Iio
    have hS_fin : ((volume : Measure (Space d)).toSphere.prod (Measure.volumeIoiPow (d - 1))) S < ⊤ := by
      dsimp only [S]
      rw [Measure.prod_prod]
      refine ENNReal.mul_lt_top (measure_lt_top _ _) ?_
      rw [Measure.volumeIoiPow_apply_Iio]
      exact ENNReal.ofReal_lt_top
    have hdom_int : Integrable (S.indicator (fun _ => M))
        ((volume : Measure (Space d)).toSphere.prod (Measure.volumeIoiPow (d - 1))) := by
      refine ⟨aestronglyMeasurable_const.indicator hS_meas, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun p =>
        Set.indicator_nonneg (fun _ _ => hM_nn) p)]
      have hind : (fun p => ENNReal.ofReal (S.indicator (fun _ => M) p)) =
          S.indicator (fun _ => ENNReal.ofReal M) := by
        ext p
        by_cases hp : p ∈ S <;> simp [hp]
      rw [hind, lintegral_indicator hS_meas, setLIntegral_const]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hS_fin
    have hm1 : Measurable (fun p : Metric.sphere (0 : Space d) 1 × Ioi (0 : ℝ) =>
        (Iio (⟨1, zero_lt_one⟩ : Ioi (0 : ℝ))).indicator (fun _ => (1 : ℂ)) p.2) :=
      (measurable_const.indicator measurableSet_Iio).comp measurable_snd
    have hm2 : Measurable (fun p : Metric.sphere (0 : Space d) 1 × Ioi (0 : ℝ) => f (p.1 : Space d)) :=
      (hf.comp continuous_subtype_val).measurable.comp measurable_fst
    refine hdom_int.mono' (hm1.mul hm2).aestronglyMeasurable (Filter.Eventually.of_forall fun p => ?_)
    by_cases hp : p.2 ∈ Iio (⟨1, zero_lt_one⟩ : Ioi (0 : ℝ))
    · have hpS : p ∈ S := ⟨Set.mem_univ _, hp⟩
      simp only [G, Set.indicator, if_pos hp, if_pos hpS, one_mul]
      exact le_trans (hM₀ p.1 p.1.2) (le_max_left _ _)
    · have hpS : p ∉ S := fun h => hp h.2
      simp only [G, Set.indicator, if_neg hp, if_neg hpS, zero_mul, norm_zero, le_refl]
  have hcompl : ({(0 : Space d)}ᶜ : Set (Space d)) =ᵐ[volume] Set.univ := by
    rw [ae_eq_univ]
    simp [measure_singleton]
  have h1 : (∫ x : Space d, F x) = ∫ x in ({(0 : Space d)}ᶜ : Set (Space d)), F x := by
    rw [← setIntegral_univ, setIntegral_congr_set hcompl.symm]
  have h2 : (∫ x in ({(0 : Space d)}ᶜ : Set (Space d)), F x) =
      ∫ x : ({(0 : Space d)}ᶜ : Set (Space d)), F x.1
        ∂((volume : Measure (Space d)).comap Subtype.val) :=
    (integral_subtype_comap (measurableSet_singleton (0 : Space d)).compl F).symm
  let e := homeomorphUnitSphereProd (Space d)
  have hmp : MeasurePreserving e
      ((volume : Measure (Space d)).comap Subtype.val)
      ((volume : Measure (Space d)).toSphere.prod (Measure.volumeIoiPow (d - 1))) := by
    simpa [finrank_euclideanSpace_fin] using
      Measure.measurePreserving_homeomorphUnitSphereProd
        (E := Space d) (μ := (volume : Measure (Space d)))
  have h3 := hmp.integral_comp e.measurableEmbedding (fun p => F (e.symm p).1)
  have h4 : (∫ ξ : ({(0 : Space d)}ᶜ : Set (Space d)), F (e.symm (e ξ)).1
      ∂((volume : Measure (Space d)).comap Subtype.val)) =
      ∫ ξ : ({(0 : Space d)}ᶜ : Set (Space d)), F ξ.1
        ∂((volume : Measure (Space d)).comap Subtype.val) := by
    congr 1
    ext ξ
    rw [e.symm_apply_apply]
  have hFG : (fun p : Metric.sphere (0 : Space d) 1 × Ioi (0 : ℝ) => F (e.symm p).1) = G := by
    ext p
    have hp2 : 0 < p.2.1 := p.2.2
    have hsymm : (e.symm p).1 = p.2.1 • (p.1 : Space d) := by
      simp [e, homeomorphUnitSphereProd_symm_apply_coe]
    have hnorm : ‖p.2.1 • (p.1 : Space d)‖ = p.2.1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hp2, mem_sphere_zero_iff_norm.mp p.1.2, mul_one]
    have hne : p.2.1 • (p.1 : Space d) ≠ 0 := by
      intro h
      have := congr_arg norm h
      rw [hnorm, norm_zero] at this
      exact hp2.ne' this
    simp only [F, G, hsymm]
    by_cases hlt : p.2.1 < 1
    · have hm1 : p.2.1 • (p.1 : Space d) ∈ Metric.ball (0 : Space d) 1 \ {0} :=
        ⟨by rw [Metric.mem_ball, dist_zero_right, hnorm]; exact hlt, hne⟩
      have hm2 : p.2 ∈ Iio (⟨1, zero_lt_one⟩ : Ioi (0 : ℝ)) := hlt
      simp only [Set.indicator, if_pos hm1, if_pos hm2, one_mul, hnorm, smul_smul,
        inv_mul_cancel₀ hp2.ne', one_smul]
    · have hm1 : p.2.1 • (p.1 : Space d) ∉ Metric.ball (0 : Space d) 1 \ {0} :=
        fun h => hlt (by simpa [Metric.mem_ball, dist_zero_right, hnorm] using h.1)
      have hm2 : p.2 ∉ Iio (⟨1, zero_lt_one⟩ : Ioi (0 : ℝ)) := hlt
      simp only [Set.indicator, if_neg hm1, if_neg hm2, zero_mul]
  change (∫ x : Space d, F x) = _
  rw [h1, h2, ← h4, h3, hFG, integral_prod _ hG_int, ← integral_const_mul]
  congr 1
  ext u
  dsimp only [G]
  rw [integral_mul_const, integral_indicator measurableSet_Iio, setIntegral_const,
    Complex.real_smul, mul_one, volumeIoiPow_real_Iio_one d hd]

private lemma unitSphere_integral_comp_lie (d : ℕ) (hd : 3 ≤ d)
    (U : Space d ≃ₗᵢ[ℝ] Space d) {f : Space d → ℂ} (hf : Continuous f) :
    (∫ u : Metric.sphere (0 : Space d) 1, f (U (u : Space d))
      ∂(volume : Measure (Space d)).toSphere) =
    ∫ u : Metric.sphere (0 : Space d) 1, f (u : Space d)
      ∂(volume : Measure (Space d)).toSphere := by
  have h1 := ball_radial_dir_integral d hd (hf.comp U.continuous)
  have h2 := ball_radial_dir_integral d hd hf
  have hmp := U.measurePreserving.integral_comp U.toHomeomorph.measurableEmbedding
    ((Metric.ball (0 : Space d) 1 \ {0}).indicator (fun y => f (‖y‖⁻¹ • y)))
  have hfun : (fun x : Space d =>
      (Metric.ball (0 : Space d) 1 \ {0}).indicator (fun y => f (‖y‖⁻¹ • y)) (U x)) =
      (Metric.ball (0 : Space d) 1 \ {0}).indicator (fun y => f (U (‖y‖⁻¹ • y))) := by
    ext x
    have hzero : U x = 0 ↔ x = 0 := by
      rw [← norm_eq_zero, U.norm_map, norm_eq_zero]
    have hmem : U x ∈ Metric.ball (0 : Space d) 1 \ {0} ↔ x ∈ Metric.ball (0 : Space d) 1 \ {0} := by
      simp only [Set.mem_diff, Metric.mem_ball, dist_zero_right, U.norm_map,
        Set.mem_singleton_iff, hzero]
    by_cases hx : x ∈ Metric.ball (0 : Space d) 1 \ {0}
    · simp only [Set.indicator, if_pos (hmem.mpr hx), if_pos hx, U.norm_map, map_smul]
    · simp only [Set.indicator, if_neg (mt hmem.mp hx), if_neg hx]
  rw [hfun] at hmp
  change (∫ x : Space d, (Metric.ball (0 : Space d) 1 \ {0}).indicator
      (fun y => (f ∘ ⇑U) (‖y‖⁻¹ • y)) x) =
    ∫ y : Space d, (Metric.ball (0 : Space d) 1 \ {0}).indicator
      (fun y => f (‖y‖⁻¹ • y)) y at hmp
  rw [h1, h2] at hmp
  have hd_ne : (((1 / (d : ℝ) : ℝ) : ℂ)) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (one_div_ne_zero (by exact_mod_cast (show d ≠ 0 by omega)))
  exact mul_left_cancel₀ hd_ne hmp

private lemma sphereFT_eq_scale_unit (d : ℕ) (r : ℝ) (hr : 0 < r)
    (ξ : Space d) (hξ : ξ ≠ 0) :
    (∫ x : Space d, ePhase (-(inner ℝ x ξ)) ∂(sphereMeasure d r)) =
      ((r ^ (d - 1) : ℝ) : ℂ) *
        ∫ u : Metric.sphere (0 : Space d) 1,
          ePhase (-(r * ‖ξ‖) * inner ℝ (u : Space d) (‖ξ‖⁻¹ • ξ))
        ∂(volume : Measure (Space d)).toSphere := by
  unfold sphereMeasure
  rw [integral_smul_measure, ENNReal.toReal_ofReal (pow_nonneg hr.le _), Complex.real_smul]
  congr 1
  have hφ : AEMeasurable (fun u : Metric.sphere (0 : Space d) 1 => r • (u : Space d))
      (volume : Measure (Space d)).toSphere :=
    ((continuous_const_smul r).comp continuous_subtype_val).aemeasurable
  have hf : AEStronglyMeasurable (fun z : Space d => ePhase (-(inner ℝ z ξ)))
      (Measure.map (fun u : Metric.sphere (0 : Space d) 1 => r • (u : Space d))
        (volume : Measure (Space d)).toSphere) :=
    (contDiff_ePhase.continuous.comp
      ((continuous_id.inner continuous_const).neg)).aestronglyMeasurable
  rw [integral_map hφ hf]
  congr 1
  ext u
  have hξ_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  rw [real_inner_smul_left, real_inner_smul_right]
  congr 1
  have hcancel : -(r * ‖ξ‖) * (‖ξ‖⁻¹ * inner ℝ (u : Space d) ξ) = -(r * inner ℝ (u : Space d) ξ) := by
    calc -(r * ‖ξ‖) * (‖ξ‖⁻¹ * inner ℝ (u : Space d) ξ)
        = -(r * (‖ξ‖ * ‖ξ‖⁻¹) * inner ℝ (u : Space d) ξ) := by ring
      _ = -(r * inner ℝ (u : Space d) ξ) := by rw [mul_inv_cancel₀ hξ_pos.ne', mul_one]
  exact hcancel.symm

private lemma sigmaHalfPos_add_sigmaHalfNeg (d : ℕ) (hd : 3 ≤ d) (v : ℝ) :
    sigmaHalfPos d v + sigmaHalfNeg d v =
      (omegaSphere d : ℂ) * ∫ t in Ioo (-1 : ℝ) 1,
        ePhase (-v * t) * (((1 - t ^ 2) ^ (sDecay d - 1) : ℝ) : ℂ) := by
  unfold sigmaHalfPos sigmaHalfNeg
  rw [← mul_add]
  congr 1
  have hpow : Continuous (fun t : ℝ => (1 - t ^ 2) ^ (sDecay d - 1)) := by
    rw [continuous_iff_continuousAt]
    intro t
    have h1 : ContinuousAt (fun y : ℝ => y ^ (sDecay d - 1)) (1 - t ^ 2) :=
      Real.continuousAt_rpow_const (1 - t ^ 2) (sDecay d - 1)
        (Or.inr (by linarith [one_le_sDecay hd]))
    have h2 : ContinuousAt (fun s : ℝ => 1 - s ^ 2) t :=
      ((continuous_const : Continuous (fun _ : ℝ => (1 : ℝ))).sub (continuous_pow 2)).continuousAt
    exact ContinuousAt.comp (f := fun s : ℝ => 1 - s ^ 2)
      (g := fun y : ℝ => y ^ (sDecay d - 1)) h1 h2
  have hphiMid : Continuous phiMid :=
    (continuous_const.sub phiNeg_smooth.continuous).sub
      (phiNeg_smooth.continuous.comp continuous_neg)
  have hphiPos : Continuous phiPos :=
    phiNeg_smooth.continuous.comp continuous_neg
  have hc1 : Continuous (fun t : ℝ => ePhase (-v * t) *
      (((1 - t ^ 2) ^ (sDecay d - 1) * (phiPos t + phiMid t / 2) : ℝ) : ℂ)) :=
    (continuous_ePhase_mul (-v)).mul
      (Complex.continuous_ofReal.comp (hpow.mul (hphiPos.add (hphiMid.div_const 2))))
  have hc2 : Continuous (fun t : ℝ => ePhase (-v * t) *
      (((1 - t ^ 2) ^ (sDecay d - 1) * (phiNeg t + phiMid t / 2) : ℝ) : ℂ)) :=
    (continuous_ePhase_mul (-v)).mul
      (Complex.continuous_ofReal.comp (hpow.mul (phiNeg_smooth.continuous.add (hphiMid.div_const 2))))
  rw [← integral_add
    (hc1.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
    (hc2.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self)]
  congr 1
  ext t
  have hp : (phiPos t + phiMid t / 2) + (phiNeg t + phiMid t / 2) = 1 := by
    linarith [phi_partition t]
  calc ePhase (-v * t) * (((1 - t ^ 2) ^ (sDecay d - 1) * (phiPos t + phiMid t / 2) : ℝ) : ℂ) +
        ePhase (-v * t) * (((1 - t ^ 2) ^ (sDecay d - 1) * (phiNeg t + phiMid t / 2) : ℝ) : ℂ)
      = ePhase (-v * t) *
          ((((1 - t ^ 2) ^ (sDecay d - 1) * ((phiPos t + phiMid t / 2) + (phiNeg t + phiMid t / 2))) : ℝ) : ℂ) := by
        push_cast; ring
    _ = ePhase (-v * t) * (((1 - t ^ 2) ^ (sDecay d - 1) : ℝ) : ℂ) := by rw [hp, mul_one]

private lemma omegaSphere_eq_mul_ball (d : ℕ) (hd : 3 ≤ d) :
    omegaSphere d =
      ((d - 1 : ℕ) : ℝ) * (volume : Measure (Space (d - 1))).real (Metric.ball 0 1) := by
  haveI : Nontrivial (Space (d - 1)) := by
    refine ⟨⟨EuclideanSpace.single ⟨0, by omega⟩ 1, 0, ?_⟩⟩
    intro h
    have h0 := congr_arg (fun v : Space (d - 1) => v ⟨0, by omega⟩) h
    simp at h0
  unfold omegaSphere
  rw [Measure.toSphere_apply_univ, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    finrank_euclideanSpace_fin]
  rfl

private lemma omegaSphere_eq_gamma (d : ℕ) (hd : 3 ≤ d) :
    omegaSphere d = 2 * Real.pi ^ sDecay d / Real.Gamma (sDecay d) := by
  rw [omegaSphere_eq_mul_ball d hd]
  have hvol : (volume : Measure (Space (d - 1))).real (Metric.ball 0 1) =
      Real.pi ^ sDecay d / Real.Gamma (sDecay d + 1) := by
    change ((volume : Measure (Space (d - 1))) (Metric.ball (0 : Space (d - 1)) 1)).toReal = _
    haveI : Nonempty (Fin (d - 1)) := ⟨⟨0, by omega⟩⟩
    rw [EuclideanSpace.volume_ball]
    simp only [ENNReal.ofReal_one, one_pow, one_mul, Fintype.card_fin]
    have hsqrt : Real.sqrt Real.pi ^ (d - 1) = Real.pi ^ sDecay d := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul Real.pi_pos.le]
      congr 1
      rw [Nat.cast_sub (by omega), Nat.cast_one]
      unfold sDecay
      ring
    have harg : ((d - 1 : ℕ) : ℝ) / 2 + 1 = sDecay d + 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
      unfold sDecay
      ring
    rw [hsqrt, harg, ENNReal.toReal_ofReal]
    exact div_nonneg (Real.rpow_nonneg Real.pi_pos.le _)
      (Real.Gamma_pos_of_pos (by linarith [sDecay_pos hd])).le
  rw [hvol, Real.Gamma_add_one (sDecay_pos hd).ne']
  have hd1 : ((d - 1 : ℕ) : ℝ) = 2 * sDecay d := by
    rw [Nat.cast_sub (by omega), Nat.cast_one, two_mul_sDecay]
  rw [hd1]
  have hs_ne : sDecay d ≠ 0 := (sDecay_pos hd).ne'
  have hG_ne : Real.Gamma (sDecay d) ≠ 0 := (Real.Gamma_pos_of_pos (sDecay_pos hd)).ne'
  field_simp [hs_ne, hG_ne]

private lemma integrable_one_add_sq_inv :
    Integrable (fun u : ℝ => (1 + u ^ 2)⁻¹) volume := by
  have hcont : Continuous (fun u : ℝ => (1 + u ^ 2)⁻¹) :=
    (continuous_const.div (continuous_const.add (continuous_pow 2)) (fun u => ne_of_gt (by positivity : (0 : ℝ) < 1 + u ^ 2)))
    |>.congr fun u => one_div _
  refine ⟨hcont.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun u => inv_nonneg.mpr (by positivity))]
  have hle : ∫⁻ u : ℝ, ENNReal.ofReal ((1 + u ^ 2)⁻¹) ≤ ENNReal.ofReal Real.pi := by
    let g : ℕ → ℝ → ℝ≥0∞ := fun n =>
      (Ioc (-(n : ℝ)) (n : ℝ)).indicator (fun u => ENNReal.ofReal ((1 + u ^ 2)⁻¹))
    have hmeas : ∀ n : ℕ, Measurable (g n) := fun n =>
      (ENNReal.measurable_ofReal.comp hcont.measurable).indicator measurableSet_Ioc
    have hmono : Monotone g := by
      intro m n hmn u
      apply Set.indicator_le_indicator_of_subset
      · intro x hx
        have hmn' : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn
        exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
      · intro _
        exact zero_le
    have hsup : (fun u : ℝ => ENNReal.ofReal ((1 + u ^ 2)⁻¹)) = fun u => ⨆ n : ℕ, g n u := by
      ext u
      apply le_antisymm
      · refine le_iSup_of_le (Nat.ceil |u| + 1) ?_
        have hu : |u| < ((Nat.ceil |u| + 1 : ℕ) : ℝ) := by
          push_cast
          linarith [Nat.le_ceil |u|]
        have hmem : u ∈ Ioc (-((Nat.ceil |u| + 1 : ℕ) : ℝ)) ((Nat.ceil |u| + 1 : ℕ) : ℝ) := by
          have ⟨h1, h2⟩ := abs_lt.mp hu
          exact ⟨h1, h2.le⟩
        dsimp only [g]
        rw [Set.indicator_of_mem hmem]
      · refine iSup_le fun n => ?_
        by_cases hn : u ∈ Ioc (-(n : ℝ)) (n : ℝ) <;> simp [g, hn]
    rw [hsup, lintegral_iSup hmeas hmono]
    refine iSup_le fun n => ?_
    rw [lintegral_indicator measurableSet_Ioc]
    have hnn : 0 ≤ᵐ[volume.restrict (Ioc (-(n : ℝ)) (n : ℝ))] (fun u : ℝ => (1 + u ^ 2)⁻¹) :=
      Filter.Eventually.of_forall fun u => inv_nonneg.mpr (by positivity)
    have hint : IntegrableOn (fun u : ℝ => (1 + u ^ 2)⁻¹) (Ioc (-(n : ℝ)) (n : ℝ)) volume :=
      hcont.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    rw [← ofReal_integral_eq_lintegral_ofReal hint hnn,
      ← intervalIntegral.integral_of_le (show -(n : ℝ) ≤ (n : ℝ) by linarith [Nat.cast_nonneg (α := ℝ) n])]
    have hftc : (∫ u in (-(n : ℝ))..(n : ℝ), (1 + u ^ 2)⁻¹) =
        Real.arctan (n : ℝ) - Real.arctan (-(n : ℝ)) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (f := Real.arctan)
        (fun u _ => by simpa [one_div] using Real.hasDerivAt_arctan u) hcont.continuousOn.intervalIntegrable
    rw [hftc, Real.arctan_neg, sub_neg_eq_add]
    exact ENNReal.ofReal_le_ofReal (by linarith [Real.arctan_lt_pi_div_two (n : ℝ)])
  exact lt_of_le_of_lt hle ENNReal.ofReal_lt_top

private def consSpace (m : ℕ) (p : ℝ × Space m) : Space (m + 1) :=
  (WithLp.equiv 2 (Fin (m + 1) → ℝ)).symm
    (Fin.cons p.1 (WithLp.equiv 2 (Fin m → ℝ) p.2))

private lemma consSpace_zero (m : ℕ) (x₀ : ℝ) (y : Space m) :
    consSpace m (x₀, y) 0 = x₀ := by
  simp [consSpace]

private lemma consSpace_succ (m : ℕ) (x₀ : ℝ) (y : Space m) (j : Fin m) :
    consSpace m (x₀, y) j.succ = y j := by
  simp [consSpace]

private def consSpaceLM (m : ℕ) : ℝ × Space m →ₗ[ℝ] Space (m + 1) where
  toFun := consSpace m
  map_add' p q := by
    ext i
    refine Fin.cases ?_ ?_ i
    · simp [consSpace]
    · intro j
      simp [consSpace]
  map_smul' c p := by
    ext i
    refine Fin.cases ?_ ?_ i
    · simp [consSpace]
    · intro j
      simp [consSpace]

private lemma consSpace_inner_e0 (m : ℕ) (x₀ : ℝ) (y : Space m) :
    inner ℝ (consSpace m (x₀, y)) (EuclideanSpace.single (0 : Fin (m + 1)) 1) = x₀ := by
  rw [real_inner_comm, EuclideanSpace.inner_single_left]
  simp [consSpace]

private lemma consSpace_norm_sq (m : ℕ) (x₀ : ℝ) (y : Space m) :
    ‖consSpace m (x₀, y)‖ ^ 2 = x₀ ^ 2 + ‖y‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
  simp only [consSpace_zero, consSpace_succ, Real.norm_eq_abs, sq_abs]

private lemma space_split_integral (m : ℕ) (F : Space (m + 1) → ℂ) :
    (∫ x : Space (m + 1), F x) = ∫ p : ℝ × Space m, F (consSpace m p) := by
  let e1 : ℝ × Space m ≃ᵐ ℝ × (Fin m → ℝ) :=
    (MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.toLp 2 (Fin m → ℝ)).symm
  let e2 : ℝ × (Fin m → ℝ) ≃ᵐ (Fin (m + 1) → ℝ) :=
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0).symm
  let e3 : (Fin (m + 1) → ℝ) ≃ᵐ Space (m + 1) :=
    MeasurableEquiv.toLp 2 (Fin (m + 1) → ℝ)
  let e : ℝ × Space m ≃ᵐ Space (m + 1) := (e1.trans e2).trans e3
  have he_eq : (e : ℝ × Space m → Space (m + 1)) = consSpace m := by
    ext ⟨x₀, y⟩ i
    refine Fin.cases rfl (fun _ => rfl) i
  have hmp1 : MeasurePreserving e1
      ((volume : Measure ℝ).prod (volume : Measure (Space m)))
      ((volume : Measure ℝ).prod (volume : Measure (Fin m → ℝ))) :=
    (MeasurePreserving.id _).prod (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin m))
  have hmp2 : MeasurePreserving e2
      ((volume : Measure ℝ).prod (volume : Measure (Fin m → ℝ)))
      (volume : Measure (Fin (m + 1) → ℝ)) :=
    (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0).symm
  have hmp3 : MeasurePreserving e3
      (volume : Measure (Fin (m + 1) → ℝ))
      (volume : Measure (Space (m + 1))) :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (m + 1))).symm
  have hmp : MeasurePreserving e
      ((volume : Measure ℝ).prod (volume : Measure (Space m)))
      (volume : Measure (Space (m + 1))) :=
    hmp3.comp (hmp2.comp hmp1)
  have h := hmp.integral_comp e.measurableEmbedding F
  rw [he_eq] at h
  exact h.symm

private lemma unitSphere_ePhase_slice (d : ℕ) (hd : 3 ≤ d) (v : ℝ) :
    (∫ u : Metric.sphere (0 : Space d) 1,
      ePhase (-v * inner ℝ (u : Space d) (EuclideanSpace.single ⟨0, by omega⟩ 1))
      ∂(volume : Measure (Space d)).toSphere) =
    (omegaSphere d : ℂ) * ∫ t in Ioo (-1 : ℝ) 1,
      ePhase (-v * t) * (((1 - t ^ 2) ^ (sDecay d - 1) : ℝ) : ℂ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show d ≠ 0 by omega)
  have hm : 2 ≤ m := by omega
  haveI : Nontrivial (Space m) := by
    refine ⟨⟨EuclideanSpace.single ⟨0, by omega⟩ 1, 0, ?_⟩⟩
    intro h
    have h0 := congr_arg (fun z : Space m => z ⟨0, by omega⟩) h
    simp at h0
  let e₀ : Space (m + 1) := EuclideanSpace.single (0 : Fin (m + 1)) 1
  let g : ℝ → ℂ := fun t => ePhase (-v * t)
  have hg_cont : Continuous g := continuous_ePhase_mul (-v)
  have hg_norm : ∀ t : ℝ, ‖g t‖ = 1 := fun t => norm_ePhase (-v * t)
  let F : Space (m + 1) → ℂ :=
    (Metric.ball (0 : Space (m + 1)) 1 \ {0}).indicator
      (fun y => g (inner ℝ (‖y‖⁻¹ • y) e₀))
  have hball := ball_radial_dir_integral (m + 1) hd (f := fun y : Space (m + 1) => g (inner ℝ y e₀))
    (hg_cont.comp (continuous_id.inner continuous_const))
  have hcons_cont : Continuous (consSpace m) := (consSpaceLM m).continuous_of_finiteDimensional
  have hF_meas : Measurable F := by
    have hset : MeasurableSet (Metric.ball (0 : Space (m + 1)) 1 \ {0}) :=
      measurableSet_ball.diff (measurableSet_singleton 0)
    have hbase : Measurable (fun y : Space (m + 1) => g (inner ℝ (‖y‖⁻¹ • y) e₀)) := by
      have hrew : (fun y : Space (m + 1) => g (inner ℝ (‖y‖⁻¹ • y) e₀)) =
          fun y => g (‖y‖⁻¹ * inner ℝ y e₀) := by
        ext y; rw [real_inner_smul_left]
      rw [hrew]
      exact hg_cont.measurable.comp
        (continuous_norm.measurable.inv.mul (continuous_id.inner continuous_const).measurable)
    exact hbase.indicator hset
  have hF_prod_int : Integrable (fun p : ℝ × Space m => F (consSpace m p))
      ((volume : Measure ℝ).prod (volume : Measure (Space m))) := by
    let S : Set (ℝ × Space m) := Ioo (-1 : ℝ) 1 ×ˢ Metric.ball (0 : Space m) 1
    have hS_meas : MeasurableSet S := measurableSet_Ioo.prod measurableSet_ball
    have hS_fin : ((volume : Measure ℝ).prod (volume : Measure (Space m))) S < ⊤ := by
      dsimp only [S]
      rw [Measure.prod_prod]
      exact ENNReal.mul_lt_top measure_Ioo_lt_top measure_ball_lt_top
    have hdom_int : Integrable (S.indicator (fun _ => (1 : ℝ)))
        ((volume : Measure ℝ).prod (volume : Measure (Space m))) := by
      refine ⟨aestronglyMeasurable_const.indicator hS_meas, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun p =>
        Set.indicator_nonneg (fun _ _ => zero_le_one) p)]
      have hind : (fun p => ENNReal.ofReal (S.indicator (fun _ => (1 : ℝ)) p)) =
          S.indicator (fun _ => ENNReal.ofReal 1) := by
        ext p
        by_cases hp : p ∈ S <;> simp [hp]
      rw [hind, lintegral_indicator hS_meas, setLIntegral_const]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hS_fin
    refine hdom_int.mono' (hF_meas.comp hcons_cont.measurable).aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => ?_)
    by_cases hp : consSpace m p ∈ Metric.ball (0 : Space (m + 1)) 1 \ {0}
    · have hnorm_lt : ‖consSpace m p‖ < 1 := by
        simpa [Metric.mem_ball, dist_zero_right] using hp.1
      have hsq_lt : p.1 ^ 2 + ‖p.2‖ ^ 2 < 1 := by
        rw [← consSpace_norm_sq m p.1 p.2]
        nlinarith [norm_nonneg (consSpace m p)]
      have hp1 : p.1 ∈ Ioo (-1 : ℝ) 1 := by
        have h1 : p.1 ^ 2 < 1 := by nlinarith [sq_nonneg ‖p.2‖]
        exact ⟨by nlinarith, by nlinarith⟩
      have hp2 : p.2 ∈ Metric.ball (0 : Space m) 1 := by
        rw [Metric.mem_ball, dist_zero_right]
        have h2 : ‖p.2‖ ^ 2 < 1 := by nlinarith [sq_nonneg p.1]
        nlinarith [norm_nonneg p.2]
      have hpS : p ∈ S := ⟨hp1, hp2⟩
      simp only [F, Set.indicator, if_pos hp, if_pos hpS, hg_norm, le_refl]
    · simp only [F, Set.indicator, if_neg hp, norm_zero]
      exact Set.indicator_nonneg (fun _ _ => zero_le_one) p
  let ψ : ℝ → ℂ := fun r =>
    (r : ℂ) * ∫ u : ℝ,
      if 0 < r ∧ r * Real.sqrt (1 + u ^ 2) < 1 then g (u / Real.sqrt (1 + u ^ 2)) else 0
  have hinner_eq : ∀ y : Space m, y ≠ 0 →
      (∫ x₀ : ℝ, F (consSpace m (x₀, y))) = ψ ‖y‖ := by
    intro y hy
    set r : ℝ := ‖y‖
    have hr_pos : 0 < r := norm_pos_iff.mpr hy
    rcases le_or_gt 1 r with hr1 | hr1
    · have hL : (fun x₀ : ℝ => F (consSpace m (x₀, y))) = 0 := by
        ext x₀
        have hnot : consSpace m (x₀, y) ∉ Metric.ball (0 : Space (m + 1)) 1 \ {0} := by
          intro hmem
          have hlt : ‖consSpace m (x₀, y)‖ < 1 := by
            simpa [Metric.mem_ball, dist_zero_right] using hmem.1
          have hsq := consSpace_norm_sq m x₀ y
          nlinarith [norm_nonneg (consSpace m (x₀, y)), sq_nonneg x₀]
        simp [F, hnot]
      have hR : (fun u : ℝ =>
          if 0 < r ∧ r * Real.sqrt (1 + u ^ 2) < 1 then g (u / Real.sqrt (1 + u ^ 2)) else 0) = 0 := by
        ext u
        have hsq1 : 1 ≤ Real.sqrt (1 + u ^ 2) := by
          rw [Real.le_sqrt zero_le_one (by positivity)]
          nlinarith [sq_nonneg u]
        have hnot : ¬ (0 < r ∧ r * Real.sqrt (1 + u ^ 2) < 1) := by
          intro h
          nlinarith
        simp [hnot]
      simp [ψ, hL, hR]
    · set a : ℝ := Real.sqrt (1 - r ^ 2)
      have ha_pos : 0 < a := Real.sqrt_pos.mpr (by nlinarith)
      have ha_sq : a ^ 2 = 1 - r ^ 2 := Real.sq_sqrt (by nlinarith)
      set b : ℝ := a / r
      have hb_pos : 0 < b := div_pos ha_pos hr_pos
      let hx : ℝ → ℂ := fun s => g (s / Real.sqrt (s ^ 2 + r ^ 2))
      have hhx_cont : Continuous hx :=
        hg_cont.comp (continuous_id.div
          ((continuous_pow 2).add continuous_const).sqrt
          (fun s => (Real.sqrt_pos.mpr (by positivity : 0 < s ^ 2 + r ^ 2)).ne'))
      have hL_ind : (fun x₀ : ℝ => F (consSpace m (x₀, y))) = (Ioo (-a) a).indicator hx := by
        ext x₀
        have hnorm_eq : ‖consSpace m (x₀, y)‖ = Real.sqrt (x₀ ^ 2 + r ^ 2) := by
          rw [← Real.sqrt_sq (norm_nonneg (consSpace m (x₀, y))), consSpace_norm_sq]
        have hne : consSpace m (x₀, y) ≠ 0 := by
          intro h0
          have := congr_arg norm h0
          rw [hnorm_eq, norm_zero] at this
          exact (Real.sqrt_pos.mpr (by positivity : 0 < x₀ ^ 2 + r ^ 2)).ne' this
        have hmem : consSpace m (x₀, y) ∈ Metric.ball (0 : Space (m + 1)) 1 \ {0} ↔
            x₀ ∈ Ioo (-a) a := by
          simp only [Set.mem_diff, Metric.mem_ball, dist_zero_right, Set.mem_singleton_iff,
            hne, not_false_eq_true, and_true, Set.mem_Ioo]
          constructor
          · intro hlt
            have hsq : x₀ ^ 2 + r ^ 2 < 1 := by
              rw [← consSpace_norm_sq m x₀ y]
              nlinarith [norm_nonneg (consSpace m (x₀, y))]
            exact ⟨by nlinarith, by nlinarith⟩
          · intro ⟨h1, h2⟩
            have hsq : ‖consSpace m (x₀, y)‖ ^ 2 < 1 := by
              rw [consSpace_norm_sq]
              nlinarith
            nlinarith [norm_nonneg (consSpace m (x₀, y))]
        by_cases h : x₀ ∈ Ioo (-a) a
        · rw [show F (consSpace m (x₀, y)) = g (inner ℝ (‖consSpace m (x₀, y)‖⁻¹ • consSpace m (x₀, y)) e₀)
            from Set.indicator_of_mem (hmem.mpr h) _,
            Set.indicator_of_mem h, real_inner_smul_left, consSpace_inner_e0, hnorm_eq]
          dsimp only [hx]
          rw [div_eq_inv_mul]
        · rw [show F (consSpace m (x₀, y)) = 0 from Set.indicator_of_notMem (mt hmem.mp h) _,
            Set.indicator_of_notMem h]
      have hR_ind : (fun u : ℝ =>
          if 0 < r ∧ r * Real.sqrt (1 + u ^ 2) < 1 then g (u / Real.sqrt (1 + u ^ 2)) else 0) =
          (Ioo (-b) b).indicator (fun u => g (u / Real.sqrt (1 + u ^ 2))) := by
        ext u
        have hmem : (0 < r ∧ r * Real.sqrt (1 + u ^ 2) < 1) ↔ u ∈ Ioo (-b) b := by
          simp only [hr_pos, true_and, Set.mem_Ioo]
          have hsq_pos : 0 < 1 + u ^ 2 := by positivity
          have hrb : r * b = a := mul_div_cancel₀ a hr_pos.ne'
          constructor
          · intro hlt
            have hnn : 0 ≤ r * Real.sqrt (1 + u ^ 2) := mul_nonneg hr_pos.le (Real.sqrt_nonneg _)
            have h1 : (r * Real.sqrt (1 + u ^ 2)) ^ 2 < 1 := by nlinarith
            rw [mul_pow, Real.sq_sqrt hsq_pos.le] at h1
            have h2 : (r * u) ^ 2 < a ^ 2 := by nlinarith
            have h3 : -a < r * u ∧ r * u < a := ⟨by nlinarith, by nlinarith⟩
            constructor
            · have hnb : -b = (-a) / r := by dsimp only [b]; ring
              rw [hnb, div_lt_iff₀ hr_pos]; nlinarith
            · rw [lt_div_iff₀ hr_pos]; nlinarith
          · intro ⟨h1, h2⟩
            have hru1 : -a < r * u := by
              have := mul_lt_mul_of_pos_left h1 hr_pos
              rw [mul_neg, hrb] at this; exact this
            have hru2 : r * u < a := by
              have := mul_lt_mul_of_pos_left h2 hr_pos
              rw [hrb] at this; exact this
            have h3 : (r * Real.sqrt (1 + u ^ 2)) ^ 2 < 1 := by
              rw [mul_pow, Real.sq_sqrt hsq_pos.le]
              nlinarith
            nlinarith [mul_nonneg hr_pos.le (Real.sqrt_nonneg (1 + u ^ 2))]
        by_cases h : u ∈ Ioo (-b) b
        · simp [Set.indicator, h, hmem.mpr h]
        · simp [Set.indicator, h, mt hmem.mp h]
      rw [hL_ind, integral_indicator measurableSet_Ioo, setIntegral_congr_set Ioo_ae_eq_Ioc,
        ← intervalIntegral.integral_of_le (by linarith : -a ≤ a)]
      dsimp only [ψ]
      rw [hR_ind, integral_indicator measurableSet_Ioo, setIntegral_congr_set Ioo_ae_eq_Ioc,
        ← intervalIntegral.integral_of_le (by linarith : -b ≤ b), ← intervalIntegral.integral_const_mul]
      let H : ℝ → ℂ := fun x => ∫ s in (0 : ℝ)..x, hx s
      have hH_deriv : ∀ x : ℝ, HasDerivAt H (hx x) x := fun x =>
        intervalIntegral.integral_hasDerivAt_right (hhx_cont.intervalIntegrable 0 x)
          hhx_cont.stronglyMeasurable.stronglyMeasurableAtFilter hhx_cont.continuousAt
      have hLHS : (∫ s in (-a)..a, hx s) = H a - H (-a) :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hH_deriv x)
          hhx_cont.continuousOn.intervalIntegrable
      have hscale_eq : ∀ u : ℝ, (r : ℂ) * g (u / Real.sqrt (1 + u ^ 2)) = r • hx (r * u) := by
        intro u
        rw [Complex.real_smul]
        congr 2
        have hsq : (r * u) ^ 2 + r ^ 2 = r ^ 2 * (1 + u ^ 2) := by ring
        rw [hsq, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr_pos.le,
          mul_div_mul_left _ _ hr_pos.ne']
      have hRHS : (∫ u in (-b)..b, (r : ℂ) * g (u / Real.sqrt (1 + u ^ 2))) =
          H (r * b) - H (r * (-b)) := by
        refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun u => H (r * u)) ?_ ?_
        · intro u _
          have hcomp := (hH_deriv (r * u)).scomp u (by simpa using (hasDerivAt_id u).const_mul r)
          simpa [Function.comp_def, hscale_eq u] using hcomp
        · have hcont_u : Continuous (fun u : ℝ => (r : ℂ) * g (u / Real.sqrt (1 + u ^ 2))) :=
            continuous_const.mul (hg_cont.comp (continuous_id.div
              (continuous_const.add (continuous_pow 2)).sqrt
              (fun u => (Real.sqrt_pos.mpr (by positivity : 0 < 1 + u ^ 2)).ne')))
          exact hcont_u.continuousOn.intervalIntegrable
      have hrb : r * b = a := mul_div_cancel₀ a hr_pos.ne'
      have hrnb : r * (-b) = -a := by rw [mul_neg, hrb]
      rw [hLHS, hRHS, hrb, hrnb]
  have hcompl_m : ({(0 : Space m)}ᶜ : Set (Space m)) =ᵐ[volume] Set.univ := by
    rw [ae_eq_univ]
    simp [measure_singleton]
  have hstep1 : (∫ x : Space (m + 1), F x) = ∫ y : Space m, ψ ‖y‖ := by
    rw [space_split_integral m F, Measure.volume_eq_prod, integral_prod_symm _ hF_prod_int]
    refine integral_congr_ae ?_
    filter_upwards [ae_iff.mpr (by simp [measure_singleton] :
      (volume : Measure (Space m)) {y : Space m | ¬ y ≠ 0} = 0)] with y hy
    exact hinner_eq y hy
  let K : ℝ → ℝ → ℂ := fun r u =>
    if 0 < r ∧ r * Real.sqrt (1 + u ^ 2) < 1 then
      ((r ^ m : ℝ) : ℂ) * g (u / Real.sqrt (1 + u ^ 2))
    else 0
  have hK_int : Integrable (Function.uncurry K)
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume : Measure ℝ)) := by
    have hK_meas : Measurable (Function.uncurry K) := by
      have hset : MeasurableSet {p : ℝ × ℝ | 0 < p.1 ∧ p.1 * Real.sqrt (1 + p.2 ^ 2) < 1} :=
        (measurableSet_lt measurable_const measurable_fst).inter
          (measurableSet_lt (measurable_fst.mul
            ((measurable_const.add (measurable_snd.pow_const 2)).sqrt)) measurable_const)
      have hval : Measurable (fun p : ℝ × ℝ =>
          ((p.1 ^ m : ℝ) : ℂ) * g (p.2 / Real.sqrt (1 + p.2 ^ 2))) :=
        (Complex.continuous_ofReal.measurable.comp (measurable_fst.pow_const m)).mul
          (hg_cont.measurable.comp (measurable_snd.div
            ((measurable_const.add (measurable_snd.pow_const 2)).sqrt)))
      exact hval.ite hset measurable_const
    have hdom1 : Integrable ((Ioo (0 : ℝ) 1).indicator (fun _ => (1 : ℝ)))
        (volume.restrict (Ioi (0 : ℝ))) :=
      ((integrable_indicator_iff measurableSet_Ioo).mpr
        (integrableOn_const (hs := measure_Ioo_lt_top.ne))).integrableOn
    have hdom_prod : Integrable
        (fun p : ℝ × ℝ => (Ioo (0 : ℝ) 1).indicator (fun _ => (1 : ℝ)) p.1 * (1 + p.2 ^ 2)⁻¹)
        ((volume.restrict (Ioi (0 : ℝ))).prod (volume : Measure ℝ)) :=
      hdom1.mul_prod integrable_one_add_sq_inv
    refine hdom_prod.mono' hK_meas.aestronglyMeasurable (Filter.Eventually.of_forall fun p => ?_)
    dsimp only [Function.uncurry, K]
    split_ifs with hcond
    · have hsq_pos : 0 < 1 + p.2 ^ 2 := by positivity
      have hsq1 : 1 ≤ Real.sqrt (1 + p.2 ^ 2) := by
        rw [Real.le_sqrt zero_le_one hsq_pos.le]
        nlinarith [sq_nonneg p.2]
      have hp1_lt : p.1 < 1 := by nlinarith [hcond.1, hcond.2, hsq1]
      have hp1_mem : p.1 ∈ Ioo (0 : ℝ) 1 := ⟨hcond.1, hp1_lt⟩
      rw [Set.indicator_of_mem hp1_mem, one_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (pow_nonneg hcond.1.le m), hg_norm, mul_one]
      have hpow_le : p.1 ^ m ≤ p.1 ^ 2 := pow_le_pow_of_le_one hcond.1.le hp1_lt.le hm
      have hp1_sq_le : p.1 ^ 2 ≤ (1 + p.2 ^ 2)⁻¹ := by
        have hnn : 0 ≤ p.1 * Real.sqrt (1 + p.2 ^ 2) := mul_nonneg hcond.1.le (Real.sqrt_nonneg _)
        have h1 : (p.1 * Real.sqrt (1 + p.2 ^ 2)) ^ 2 < 1 := by nlinarith [hcond.2]
        rw [mul_pow, Real.sq_sqrt hsq_pos.le] at h1
        rw [le_inv_comm₀ (pow_pos hcond.1 2) hsq_pos]
        rw [← one_div, le_div_iff₀ (pow_pos hcond.1 2)]
        linarith
      exact le_trans hpow_le hp1_sq_le
    · rw [norm_zero]
      exact mul_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) p.1)
        (inv_nonneg.mpr (by positivity))
  have hstep2 : (∫ y : Space m, ψ ‖y‖) =
      (omegaSphere (m + 1) : ℂ) * ∫ r in Ioi (0 : ℝ), ∫ u : ℝ, K r u := by
    rw [integral_fun_norm_addHaar volume, finrank_euclideanSpace_fin, nsmul_eq_mul,
      Complex.real_smul, ← mul_assoc, ← Complex.ofReal_natCast, ← Complex.ofReal_mul]
    have hom : (((m : ℝ) * (volume : Measure (Space m)).real (Metric.ball 0 1) : ℝ) : ℂ) =
        (omegaSphere (m + 1) : ℂ) := by
      congr 1
      simpa using (omegaSphere_eq_mul_ball (m + 1) hd).symm
    rw [hom]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    dsimp only [ψ]
    rw [Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, ← pow_succ,
      Nat.sub_add_cancel (by omega : 1 ≤ m), ← integral_const_mul]
    congr 1
    ext u
    dsimp only [K]
    split_ifs <;> simp
  have hstep3 : (∫ r in Ioi (0 : ℝ), ∫ u : ℝ, K r u) =
      (((1 / ((m + 1 : ℕ) : ℝ) : ℝ) : ℂ)) *
        ∫ u : ℝ, g (u / Real.sqrt (1 + u ^ 2)) *
          (((1 + u ^ 2) ^ (-(((m + 1 : ℕ) : ℝ) / 2)) : ℝ) : ℂ) := by
    rw [integral_integral_swap hK_int, ← integral_const_mul]
    congr 1
    ext u
    set R : ℝ := (Real.sqrt (1 + u ^ 2))⁻¹
    have hsq_pos : 0 < 1 + u ^ 2 := by positivity
    have hR_pos : 0 < R := inv_pos.mpr (Real.sqrt_pos.mpr hsq_pos)
    have hK_eq : (Ioi (0 : ℝ)).indicator (fun r => K r u) =
        (Ioo (0 : ℝ) R).indicator (fun r => ((r ^ m : ℝ) : ℂ) * g (u / Real.sqrt (1 + u ^ 2))) := by
      ext r
      by_cases hr : 0 < r
      · have hlt : r * Real.sqrt (1 + u ^ 2) < 1 ↔ r < R := by
          dsimp only [R]
          rw [← lt_div_iff₀ (Real.sqrt_pos.mpr hsq_pos), one_div]
        by_cases h : r < R
        · simp [K, Set.indicator, Set.mem_Ioi, Set.mem_Ioo, hr, h, hlt.mpr h]
        · simp [K, Set.indicator, Set.mem_Ioi, Set.mem_Ioo, hr, h, mt hlt.mp h]
      · have hnot1 : r ∉ Ioi (0 : ℝ) := hr
        have hnot2 : r ∉ Ioo (0 : ℝ) R := fun h => hr h.1
        simp [Set.indicator, hnot1, hnot2]
    rw [← integral_indicator measurableSet_Ioi, hK_eq, integral_indicator measurableSet_Ioo,
      setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hR_pos.le,
      intervalIntegral.integral_mul_const]
    have hpow_int : (∫ r in (0 : ℝ)..R, ((r ^ m : ℝ) : ℂ)) =
        (((R ^ (m + 1) / ((m + 1 : ℕ) : ℝ) : ℝ) : ℂ)) := by
      have hreal : (∫ r in (0 : ℝ)..R, r ^ m) = R ^ (m + 1) / ((m + 1 : ℕ) : ℝ) := by
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := R)
          (f := fun r : ℝ => r ^ (m + 1) / ((m + 1 : ℕ) : ℝ))
          (fun r _ => by
            have hp : HasDerivAt (fun s : ℝ => s ^ (m + 1)) (((m + 1 : ℕ) : ℝ) * r ^ m) r :=
              hasDerivAt_pow (m + 1) r
            convert hp.div_const ((m + 1 : ℕ) : ℝ) using 1
            rw [mul_div_cancel_left₀ _ (by positivity)])
          ((continuous_pow m).continuousOn.intervalIntegrable (μ := volume) (a := (0 : ℝ)) (b := R))
        simpa [zero_pow (Nat.succ_ne_zero m)] using hftc
      rw [← hreal]
      have hcom := Complex.ofRealCLM.intervalIntegral_comp_comm
        ((continuous_pow m).continuousOn.intervalIntegrable (μ := volume) (a := (0 : ℝ)) (b := R))
      simpa using hcom
    rw [hpow_int]
    have hR_pow : R ^ (m + 1) = (1 + u ^ 2) ^ (-(((m + 1 : ℕ) : ℝ) / 2)) := by
      dsimp only [R]
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hsq_pos.le, ← Real.rpow_natCast,
        ← Real.rpow_mul hsq_pos.le]
      congr 1
      ring
    rw [hR_pow, div_eq_inv_mul]
    push_cast
    ring
  have hstep4 : (∫ u : ℝ, g (u / Real.sqrt (1 + u ^ 2)) *
        (((1 + u ^ 2) ^ (-(((m + 1 : ℕ) : ℝ) / 2)) : ℝ) : ℂ)) =
      ∫ t in Ioo (-1 : ℝ) 1, g t * (((1 - t ^ 2) ^ (sDecay (m + 1) - 1) : ℝ) : ℂ) := by
    let h : ℝ → ℂ := fun t => g t * (((1 - t ^ 2) ^ (sDecay (m + 1) - 1) : ℝ) : ℂ)
    have hh_cont : Continuous h := by
      have hpow : Continuous (fun t : ℝ => (1 - t ^ 2) ^ (sDecay (m + 1) - 1)) := by
        rw [continuous_iff_continuousAt]
        intro t
        have h1 : ContinuousAt (fun y : ℝ => y ^ (sDecay (m + 1) - 1)) (1 - t ^ 2) :=
          Real.continuousAt_rpow_const (1 - t ^ 2) (sDecay (m + 1) - 1)
            (Or.inr (by linarith [one_le_sDecay hd]))
        have h2 : ContinuousAt (fun s : ℝ => 1 - s ^ 2) t :=
          ((continuous_const : Continuous (fun _ : ℝ => (1 : ℝ))).sub (continuous_pow 2)).continuousAt
        exact ContinuousAt.comp (f := fun s : ℝ => 1 - s ^ 2)
          (g := fun y : ℝ => y ^ (sDecay (m + 1) - 1)) h1 h2
      exact hg_cont.mul (Complex.continuous_ofReal.comp hpow)
    let G : ℝ → ℂ := fun t => ∫ s in (0 : ℝ)..t, h s
    have hG_deriv : ∀ t : ℝ, HasDerivAt G (h t) t := fun t =>
      intervalIntegral.integral_hasDerivAt_right (hh_cont.intervalIntegrable 0 t)
        hh_cont.stronglyMeasurable.stronglyMeasurableAtFilter hh_cont.continuousAt
    have hG_cont : Continuous G :=
      continuous_iff_continuousAt.mpr fun t => (hG_deriv t).continuousAt
    let φ : ℝ → ℝ := fun u => u / Real.sqrt (1 + u ^ 2)
    have hφ_deriv : ∀ u : ℝ, HasDerivAt φ ((1 + u ^ 2) ^ (-3 / 2 : ℝ)) u := by
      intro u
      have hsq_pos : 0 < 1 + u ^ 2 := by positivity
      have hφ_eq : φ = fun s : ℝ => s * (1 + s ^ 2) ^ (-1 / 2 : ℝ) := by
        ext s
        have hs : 0 < 1 + s ^ 2 := by positivity
        dsimp only [φ]
        rw [Real.sqrt_eq_rpow, div_eq_mul_inv, ← Real.rpow_neg hs.le]
        congr 2
        ring
      rw [hφ_eq]
      have h1 : HasDerivAt (fun s : ℝ => 1 + s ^ 2) (2 * u) u := by
        have hp : HasDerivAt (fun s : ℝ => s ^ 2) (2 * u ^ 1) u := by
          simpa using hasDerivAt_pow 2 u
        simpa [pow_one] using hp.const_add (1 : ℝ)
      have h2 : HasDerivAt (fun s : ℝ => (1 + s ^ 2) ^ (-1 / 2 : ℝ))
          ((-1 / 2 : ℝ) * (1 + u ^ 2) ^ (-1 / 2 - 1 : ℝ) * (2 * u)) u := by
        have h := HasDerivAt.comp u (Real.hasDerivAt_rpow_const (x := 1 + u ^ 2) (p := (-1 / 2 : ℝ)) (Or.inl hsq_pos.ne')) h1
        simpa [Function.comp_def] using h
      have hmul : HasDerivAt (fun s : ℝ => s * (1 + s ^ 2) ^ (-1 / 2 : ℝ))
          (1 * (1 + u ^ 2) ^ (-1 / 2 : ℝ) +
            u * ((-1 / 2 : ℝ) * (1 + u ^ 2) ^ (-1 / 2 - 1 : ℝ) * (2 * u))) u :=
        (hasDerivAt_id u).mul h2
      have hval : 1 * (1 + u ^ 2) ^ (-1 / 2 : ℝ) +
            u * ((-1 / 2 : ℝ) * (1 + u ^ 2) ^ (-1 / 2 - 1 : ℝ) * (2 * u)) =
          (1 + u ^ 2) ^ (-3 / 2 : ℝ) := by
        have hsplit : (1 + u ^ 2) ^ (-1 / 2 : ℝ) = (1 + u ^ 2) * (1 + u ^ 2) ^ (-3 / 2 : ℝ) := by
          calc (1 + u ^ 2) ^ (-1 / 2 : ℝ)
              = (1 + u ^ 2) ^ ((1 : ℝ) + (-3 / 2 : ℝ)) := by congr 1; ring
            _ = (1 + u ^ 2) ^ (1 : ℝ) * (1 + u ^ 2) ^ (-3 / 2 : ℝ) := Real.rpow_add hsq_pos _ _
            _ = (1 + u ^ 2) * (1 + u ^ 2) ^ (-3 / 2 : ℝ) := by rw [Real.rpow_one]
        have hexp : (-1 / 2 - 1 : ℝ) = -3 / 2 := by norm_num
        rw [hexp, one_mul, hsplit]
        ring
      rwa [hval] at hmul
    let integrand : ℝ → ℂ := fun u =>
      g (φ u) * (((1 + u ^ 2) ^ (-(((m + 1 : ℕ) : ℝ) / 2)) : ℝ) : ℂ)
    have hderiv_comp : ∀ u : ℝ, HasDerivAt (fun s => G (φ s)) (integrand u) u := by
      intro u
      have hsq_pos : 0 < 1 + u ^ 2 := by positivity
      have hcomp := (hG_deriv (φ u)).scomp u (hφ_deriv u)
      have hval : (1 + u ^ 2) ^ (-3 / 2 : ℝ) • h (φ u) = integrand u := by
        dsimp only [integrand, h]
        rw [Complex.real_smul]
        have h1m : 1 - (φ u) ^ 2 = (1 + u ^ 2)⁻¹ := by
          dsimp only [φ]
          rw [div_pow, Real.sq_sqrt hsq_pos.le]
          field_simp [hsq_pos.ne']
          ring
        have hpow : (1 + u ^ 2) ^ (-3 / 2 : ℝ) * (1 - (φ u) ^ 2) ^ (sDecay (m + 1) - 1) =
            (1 + u ^ 2) ^ (-(((m + 1 : ℕ) : ℝ) / 2)) := by
          rw [h1m, Real.inv_rpow hsq_pos.le, ← Real.rpow_neg hsq_pos.le, ← Real.rpow_add hsq_pos]
          congr 1
          unfold sDecay
          push_cast
          ring
        calc (((1 + u ^ 2) ^ (-3 / 2 : ℝ) : ℝ) : ℂ) *
              (g (φ u) * (((1 - (φ u) ^ 2) ^ (sDecay (m + 1) - 1) : ℝ) : ℂ))
            = g (φ u) * ((((1 + u ^ 2) ^ (-3 / 2 : ℝ) * (1 - (φ u) ^ 2) ^ (sDecay (m + 1) - 1)) : ℝ) : ℂ) := by
              push_cast; ring
          _ = g (φ u) * (((1 + u ^ 2) ^ (-(((m + 1 : ℕ) : ℝ) / 2)) : ℝ) : ℂ) := by
              rw [hpow]
      rw [hval] at hcomp
      simpa [Function.comp_def] using hcomp
    have hint_cont : Continuous integrand := by
      refine (hg_cont.comp (continuous_id.div
        (continuous_const.add (continuous_pow 2)).sqrt
        (fun u => (Real.sqrt_pos.mpr (by positivity : 0 < 1 + u ^ 2)).ne'))).mul ?_
      exact Complex.continuous_ofReal.comp
        ((continuous_const.add (continuous_pow 2)).rpow continuous_const
          (fun u => Or.inl (by positivity : (0 : ℝ) < 1 + u ^ 2).ne'))
    have hftc_n : ∀ n : ℕ, (∫ u : ℝ, (Ioc (-(n : ℝ)) (n : ℝ)).indicator integrand u) =
        G (φ (n : ℝ)) - G (φ (-(n : ℝ))) := by
      intro n
      rw [integral_indicator measurableSet_Ioc,
        ← intervalIntegral.integral_of_le (by linarith [Nat.cast_nonneg (α := ℝ) n])]
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hderiv_comp u)
        hint_cont.continuousOn.intervalIntegrable
    have hφ_lim : Filter.Tendsto (fun n : ℕ => φ (n : ℝ)) Filter.atTop (𝓝 1) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_gt ε⁻¹
      filter_upwards [Filter.eventually_ge_atTop (max N 1)] with n hn
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans (le_max_right _ _) hn
      have hnN : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (le_trans (le_max_left _ _) hn)
      have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
      have hsq_pos : 0 < 1 + (n : ℝ) ^ 2 := by positivity
      have hsqrt_ge : (n : ℝ) ≤ Real.sqrt (1 + (n : ℝ) ^ 2) := by
        rw [Real.le_sqrt hn_pos.le hsq_pos.le]
        linarith
      have hφ_le : φ (n : ℝ) ≤ 1 := by
        dsimp only [φ]
        rw [div_le_one (Real.sqrt_pos.mpr hsq_pos)]
        exact hsqrt_ge
      rw [Real.dist_eq, abs_of_nonpos (by linarith), neg_sub]
      have hdiff : 1 - φ (n : ℝ) =
          1 / (Real.sqrt (1 + (n : ℝ) ^ 2) * (Real.sqrt (1 + (n : ℝ) ^ 2) + (n : ℝ))) := by
        dsimp only [φ]
        have hsum_pos : 0 < Real.sqrt (1 + (n : ℝ) ^ 2) + (n : ℝ) := by linarith
        have hsqrt_pos : 0 < Real.sqrt (1 + (n : ℝ) ^ 2) := Real.sqrt_pos.mpr hsq_pos
        field_simp [hsqrt_pos.ne', hsum_pos.ne']
        have hsq := Real.sq_sqrt hsq_pos.le
        nlinarith
      have hden_ge : (n : ℝ) ≤
          Real.sqrt (1 + (n : ℝ) ^ 2) * (Real.sqrt (1 + (n : ℝ) ^ 2) + (n : ℝ)) := by
        nlinarith
      rw [hdiff]
      calc 1 / (Real.sqrt (1 + (n : ℝ) ^ 2) * (Real.sqrt (1 + (n : ℝ) ^ 2) + (n : ℝ)))
          ≤ 1 / (n : ℝ) := one_div_le_one_div_of_le hn_pos hden_ge
        _ < ε := by
            rw [div_lt_iff₀ hn_pos]
            calc (1 : ℝ) = ε * ε⁻¹ := (mul_inv_cancel₀ hε.ne').symm
              _ < ε * (n : ℝ) := mul_lt_mul_of_pos_left (lt_of_lt_of_le hN hnN) hε
    have hφ_neg_lim : Filter.Tendsto (fun n : ℕ => φ (-(n : ℝ))) Filter.atTop (𝓝 (-1)) := by
      have heq : (fun n : ℕ => φ (-(n : ℝ))) = fun n : ℕ => -φ (n : ℝ) := by
        ext n
        dsimp only [φ]
        rw [neg_sq, neg_div]
      rw [heq]
      exact hφ_lim.neg
    have hlim_rhs : Filter.Tendsto
        (fun n : ℕ => ∫ u : ℝ, (Ioc (-(n : ℝ)) (n : ℝ)).indicator integrand u)
        Filter.atTop (𝓝 (G 1 - G (-1))) := by
      simp_rw [hftc_n]
      exact (hG_cont.continuousAt.tendsto.comp hφ_lim).sub
        (hG_cont.continuousAt.tendsto.comp hφ_neg_lim)
    have hlim_lhs : Filter.Tendsto
        (fun n : ℕ => ∫ u : ℝ, (Ioc (-(n : ℝ)) (n : ℝ)).indicator integrand u)
        Filter.atTop (𝓝 (∫ u : ℝ, integrand u)) := by
      refine tendsto_integral_of_dominated_convergence
        (fun u : ℝ => (1 + u ^ 2)⁻¹) ?_ integrable_one_add_sq_inv ?_ ?_
      · intro n
        exact hint_cont.aestronglyMeasurable.indicator measurableSet_Ioc
      · intro n
        refine Filter.Eventually.of_forall fun u => ?_
        by_cases hu : u ∈ Ioc (-(n : ℝ)) (n : ℝ)
        · rw [Set.indicator_of_mem hu]
          dsimp only [integrand]
          rw [norm_mul, hg_norm, one_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (Real.rpow_nonneg (by positivity) _)]
          have h1u : (1 : ℝ) ≤ 1 + u ^ 2 := by linarith [sq_nonneg u]
          have hexp : -(((m + 1 : ℕ) : ℝ) / 2) ≤ -1 := by
            have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
            push_cast
            linarith
          calc (1 + u ^ 2) ^ (-(((m + 1 : ℕ) : ℝ) / 2))
              ≤ (1 + u ^ 2) ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h1u hexp
            _ = (1 + u ^ 2)⁻¹ := Real.rpow_neg_one _
        · rw [Set.indicator_of_notMem hu, norm_zero]
          exact inv_nonneg.mpr (by positivity)
      · refine Filter.Eventually.of_forall fun u => ?_
        have hev : ∀ᶠ n : ℕ in Filter.atTop,
            (Ioc (-(n : ℝ)) (n : ℝ)).indicator integrand u = integrand u := by
          filter_upwards [Filter.eventually_ge_atTop (Nat.ceil |u| + 1)] with n hn
          have hu : |u| < (n : ℝ) := by
            have : ((Nat.ceil |u| + 1 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
            push_cast at this
            linarith [Nat.le_ceil |u|]
          have hmem : u ∈ Ioc (-(n : ℝ)) (n : ℝ) := ⟨(abs_lt.mp hu).1, (abs_lt.mp hu).2.le⟩
          exact Set.indicator_of_mem hmem integrand
        exact tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm)
    have hG_sub : G 1 - G (-1) = ∫ t in Ioo (-1 : ℝ) 1, h t := by
      rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]
      exact (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hG_deriv t)
        hh_cont.continuousOn.intervalIntegrable).symm
    rw [← hG_sub]
    exact tendsto_nhds_unique hlim_lhs hlim_rhs
  have hcomb : (((1 / ((m + 1 : ℕ) : ℝ) : ℝ) : ℂ)) *
      (∫ u : Metric.sphere (0 : Space (m + 1)) 1,
        g (inner ℝ (u : Space (m + 1)) e₀) ∂(volume : Measure (Space (m + 1))).toSphere) =
      (((1 / ((m + 1 : ℕ) : ℝ) : ℝ) : ℂ)) *
        ((omegaSphere (m + 1) : ℂ) * ∫ t in Ioo (-1 : ℝ) 1,
          g t * (((1 - t ^ 2) ^ (sDecay (m + 1) - 1) : ℝ) : ℂ)) := by
    calc (((1 / ((m + 1 : ℕ) : ℝ) : ℝ) : ℂ)) *
          (∫ u : Metric.sphere (0 : Space (m + 1)) 1,
            g (inner ℝ (u : Space (m + 1)) e₀) ∂(volume : Measure (Space (m + 1))).toSphere)
        = ∫ x : Space (m + 1), F x := hball.symm
      _ = (omegaSphere (m + 1) : ℂ) *
            ((((1 / ((m + 1 : ℕ) : ℝ) : ℝ) : ℂ)) *
              ∫ t in Ioo (-1 : ℝ) 1, g t * (((1 - t ^ 2) ^ (sDecay (m + 1) - 1) : ℝ) : ℂ)) := by
          rw [hstep1, hstep2, hstep3, hstep4]
      _ = (((1 / ((m + 1 : ℕ) : ℝ) : ℝ) : ℂ)) *
            ((omegaSphere (m + 1) : ℂ) * ∫ t in Ioo (-1 : ℝ) 1,
              g t * (((1 - t ^ 2) ^ (sDecay (m + 1) - 1) : ℝ) : ℂ)) := by ring
  have hd_ne : (((1 / ((m + 1 : ℕ) : ℝ) : ℝ) : ℂ)) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (one_div_ne_zero (by positivity))
  exact mul_left_cancel₀ hd_ne hcomb

private lemma sphereFT_eq_sum (d : ℕ) (hd : 3 ≤ d) (r : ℝ) (hr : 0 < r)
    (ξ : Space d) (hξ : ξ ≠ 0) :
    (∫ x : Space d, ePhase (-(inner ℝ x ξ)) ∂(sphereMeasure d r)) =
      ((r ^ (d - 1) : ℝ) : ℂ) * (sigmaHalfPos d (r * ‖ξ‖) + sigmaHalfNeg d (r * ‖ξ‖)) := by
  rw [sphereFT_eq_scale_unit d r hr ξ hξ, sigmaHalfPos_add_sigmaHalfNeg d hd (r * ‖ξ‖)]
  congr 1
  let e₀ : Space d := EuclideanSpace.single ⟨0, by omega⟩ 1
  have he₀ : ‖e₀‖ = 1 := by
    have hsq : ‖e₀‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_single_left]
      simp [e₀]
    nlinarith [norm_nonneg e₀]
  have hw : ‖‖ξ‖⁻¹ • ξ‖ = 1 := by
    have hξ_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hξ_pos), inv_mul_cancel₀ hξ_pos.ne']
  obtain ⟨U, hU⟩ := householderLIE (‖ξ‖⁻¹ • ξ) e₀ hw he₀
  have hrot := unitSphere_integral_comp_lie d hd U
    (f := fun y : Space d => ePhase (-(r * ‖ξ‖) * inner ℝ y (‖ξ‖⁻¹ • ξ)))
    (contDiff_ePhase.continuous.comp
      (continuous_const.mul (continuous_id.inner continuous_const)))
  rw [← hrot]
  have hcongr : (fun u : Metric.sphere (0 : Space d) 1 =>
      ePhase (-(r * ‖ξ‖) * inner ℝ (U (u : Space d)) (‖ξ‖⁻¹ • ξ))) =
      fun u : Metric.sphere (0 : Space d) 1 =>
        ePhase (-(r * ‖ξ‖) * inner ℝ (u : Space d) e₀) := by
    ext u
    rw [← hU, U.inner_map_map]
  rw [hcongr]
  exact unitSphere_ePhase_slice d hd (r * ‖ξ‖)

private lemma contDiff_sigmaHalfNeg (d : ℕ) (hd : 3 ≤ d) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (sigmaHalfNeg d) := by
  let w : ℝ → ℂ := fun t =>
    (((1 - t ^ 2) ^ (sDecay d - 1) * (phiNeg t + phiMid t / 2) : ℝ) : ℂ)
  let g : ℕ → ℝ → ℂ := fun k t =>
    (-2 * (Real.pi : ℂ) * Complex.I * (t : ℂ)) ^ k * w t
  let I : ℕ → ℝ → ℂ := fun k v =>
    ∫ t in Ioo (-1 : ℝ) 1, ePhase (-v * t) * g k t
  have hw_cont : Continuous w := by
    have hpow : Continuous (fun t : ℝ => (1 - t ^ 2) ^ (sDecay d - 1)) := by
      rw [continuous_iff_continuousAt]
      intro t
      have h1 : ContinuousAt (fun y : ℝ => y ^ (sDecay d - 1)) (1 - t ^ 2) :=
        Real.continuousAt_rpow_const (1 - t ^ 2) (sDecay d - 1)
          (Or.inr (by linarith [one_le_sDecay hd]))
      have h2 : ContinuousAt (fun s : ℝ => 1 - s ^ 2) t :=
        ((continuous_const : Continuous (fun _ : ℝ => (1 : ℝ))).sub (continuous_pow 2)).continuousAt
      exact ContinuousAt.comp (f := fun s : ℝ => 1 - s ^ 2)
        (g := fun y : ℝ => y ^ (sDecay d - 1)) h1 h2
    have hphiMid : Continuous phiMid :=
      (continuous_const.sub phiNeg_smooth.continuous).sub
        (phiNeg_smooth.continuous.comp continuous_neg)
    have hcomb : Continuous (fun t : ℝ => phiNeg t + phiMid t / 2) :=
      phiNeg_smooth.continuous.add (hphiMid.div_const 2)
    exact Complex.continuous_ofReal.comp (hpow.mul hcomb)
  have hg_cont : ∀ k : ℕ, Continuous (g k) := fun k =>
    ((continuous_const.mul Complex.continuous_ofReal).pow k).mul hw_cont
  have hF_cont : ∀ (k : ℕ) (v : ℝ), Continuous (fun t : ℝ => ePhase (-v * t) * g k t) :=
    fun k v => (continuous_ePhase_mul (-v)).mul (hg_cont k)
  have hw_bd : ∀ t ∈ Ioo (-1 : ℝ) 1, ‖w t‖ ≤ 1 := by
    intro t ht
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul]
    have h1t_nn : 0 ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
    have h1t_le : 1 - t ^ 2 ≤ 1 := by nlinarith [sq_nonneg t]
    have hpow_nn : 0 ≤ (1 - t ^ 2) ^ (sDecay d - 1) := Real.rpow_nonneg h1t_nn _
    have hpow_le : (1 - t ^ 2) ^ (sDecay d - 1) ≤ 1 :=
      Real.rpow_le_one h1t_nn h1t_le (by linarith [one_le_sDecay hd])
    have hphi_nn : 0 ≤ phiNeg t + phiMid t / 2 := by
      unfold phiMid phiPos
      linarith [(phiNeg_bounds t).1, (phiNeg_bounds (-t)).2]
    have hphi_le : phiNeg t + phiMid t / 2 ≤ 1 := by
      unfold phiMid phiPos
      linarith [(phiNeg_bounds t).2, (phiNeg_bounds (-t)).1]
    rw [abs_of_nonneg hpow_nn, abs_of_nonneg hphi_nn]
    nlinarith
  have hhasDeriv : ∀ (k : ℕ) (v₀ : ℝ), HasDerivAt (I k) (I (k + 1) v₀) v₀ := by
    intro k v₀
    have hpt : ∀ (t x : ℝ),
        HasDerivAt (fun v : ℝ => ePhase (-v * t) * g k t)
          (ePhase (-x * t) * g (k + 1) t) x := by
      intro t x
      have h1 := (hasDerivAt_ePhase_mul (-t) x).mul_const (g k t)
      have hfun : (fun v : ℝ => ePhase (-v * t) * g k t) =
          fun v : ℝ => ePhase ((-t) * v) * g k t := by
        ext v
        congr 2
        ring
      rw [hfun]
      convert h1 using 1
      have he : ePhase (-x * t) = ePhase ((-t) * x) := by
        congr 1
        ring
      simp only [g, pow_succ, Complex.ofReal_neg, he]
      ring
    have hbound : ∀ᵐ t ∂(volume.restrict (Ioo (-1 : ℝ) 1)),
        ∀ x ∈ (Set.univ : Set ℝ),
          ‖ePhase (-x * t) * g (k + 1) t‖ ≤ (2 * Real.pi) ^ (k + 1) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht x _
      have habs : |t| ≤ 1 := abs_le.mpr ⟨ht.1.le, ht.2.le⟩
      have hbase_eq : ‖(-2 * (Real.pi : ℂ) * Complex.I * (t : ℂ))‖ = 2 * Real.pi * |t| := by
        simp [abs_of_pos Real.pi_pos]
      have hbase : ‖(-2 * (Real.pi : ℂ) * Complex.I * (t : ℂ))‖ ≤ 2 * Real.pi := by
        rw [hbase_eq]
        calc 2 * Real.pi * |t| ≤ 2 * Real.pi * 1 :=
              mul_le_mul_of_nonneg_left habs (by positivity)
          _ = 2 * Real.pi := mul_one _
      calc ‖ePhase (-x * t) * g (k + 1) t‖
          = ‖ePhase (-x * t)‖ * (‖(-2 * (Real.pi : ℂ) * Complex.I * (t : ℂ))‖ ^ (k + 1) * ‖w t‖) := by
            simp only [g, norm_mul, norm_pow]
        _ = ‖(-2 * (Real.pi : ℂ) * Complex.I * (t : ℂ))‖ ^ (k + 1) * ‖w t‖ := by
            rw [norm_ePhase, one_mul]
        _ ≤ (2 * Real.pi) ^ (k + 1) * 1 := by
            refine mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hbase (k + 1))
              (hw_bd t ht) (norm_nonneg _) (by positivity)
        _ = (2 * Real.pi) ^ (k + 1) := mul_one _
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun v t => ePhase (-v * t) * g k t)
      (F' := fun v t => ePhase (-v * t) * g (k + 1) t)
      (s := Set.univ)
      (bound := fun _ => (2 * Real.pi) ^ (k + 1))
      Filter.univ_mem
      (Filter.Eventually.of_forall fun v => (hF_cont k v).aestronglyMeasurable)
      ((hF_cont k v₀).continuousOn.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self)
      (hF_cont (k + 1) v₀).aestronglyMeasurable
      hbound
      (continuousOn_const.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self)
      (Filter.Eventually.of_forall fun t x _ => hpt t x)).2
  have hdiff : ∀ k : ℕ, Differentiable ℝ (I k) :=
    fun k v => (hhasDeriv k v).differentiableAt
  have hderiv_eq : ∀ k : ℕ, deriv (I k) = I (k + 1) := by
    intro k
    ext v
    exact (hhasDeriv k v).deriv
  have hCont : ∀ (n k : ℕ), ContDiff ℝ (n : WithTop ℕ∞) (I k) := by
    intro n
    induction n with
    | zero =>
      intro k
      rw [Nat.cast_zero, contDiff_zero]
      exact (hdiff k).continuous
    | succ m ih =>
      intro k
      rw [Nat.cast_succ, contDiff_succ_iff_deriv]
      have hne : (m : WithTop ℕ∞) ≠ ⊤ :=
        (lt_of_le_of_lt (by exact_mod_cast (le_top : (m : ℕ∞) ≤ ⊤))
          (WithTop.coe_lt_top (⊤ : ℕ∞))).ne
      refine ⟨hdiff k, fun h => absurd h hne, ?_⟩
      rw [hderiv_eq k]
      exact ih (k + 1)
  have hI0 : ContDiff ℝ (∞ : WithTop ℕ∞) (I 0) := by
    rw [contDiff_infty]
    intro n
    exact hCont n 0
  have heq : sigmaHalfNeg d = fun v => (omegaSphere d : ℂ) * I 0 v := by
    ext v
    unfold sigmaHalfNeg
    simp only [I, g, pow_zero, one_mul, w]
  rw [heq]
  exact contDiff_const.mul hI0

private lemma contDiffOn_bNeg (d : ℕ) (hd : 3 ≤ d) :
    ContDiffOn ℝ (∞ : WithTop ℕ∞) (bNeg d) (Ioi (0 : ℝ)) := by
  have hfun : bNeg d = fun v : ℝ =>
      ((v ^ sDecay d : ℝ) : ℂ) * (ePhase v * sigmaHalfNeg d v) := by
    ext v
    unfold bNeg
    ring
  rw [hfun]
  exact (contDiffOn_ofReal_rpow (sDecay d)).mul
    (contDiff_ePhase.mul (contDiff_sigmaHalfNeg d hd)).contDiffOn

private lemma bNeg_small_v_bound (d : ℕ) (hd : 3 ≤ d) (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ v : ℝ, 0 < v → v ≤ 1 →
      ‖iteratedDeriv j (bNeg d) v‖ ≤ C * v ^ (-(j : ℝ)) := by
  let g : ℝ → ℂ := fun v => ePhase v * sigmaHalfNeg d v
  have hg : ContDiff ℝ (∞ : WithTop ℕ∞) g := contDiff_ePhase.mul (contDiff_sigmaHalfNeg d hd)
  have hM : ∀ k : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ v ∈ Icc (0 : ℝ) 1, ‖iteratedDeriv k g v‖ ≤ M := by
    intro k
    have hcont : ContinuousOn (iteratedDeriv k g) (Icc (0 : ℝ) 1) :=
      (contDiffOn_iteratedDeriv_of_isOpen hg.contDiffOn isOpen_univ k).continuousOn.mono
        (subset_univ _)
    obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
    exact ⟨max M₀ 0, le_max_right _ _, fun v hv => le_trans (hM₀ v hv) (le_max_left _ _)⟩
  choose M hM_nn hM_bd using hM
  let C : ℝ := 1 + ∑ k ∈ Finset.range (j + 1),
    (Nat.choose j k : ℝ) * |∏ i ∈ Finset.range k, (sDecay d - (i : ℝ))| * M (j - k)
  have hC_pos : 0 < C := by
    have hsum_nn : 0 ≤ ∑ k ∈ Finset.range (j + 1),
        (Nat.choose j k : ℝ) * |∏ i ∈ Finset.range k, (sDecay d - (i : ℝ))| * M (j - k) :=
      Finset.sum_nonneg fun k _ =>
        mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _)) (hM_nn (j - k))
    linarith
  refine ⟨C, hC_pos, fun v hv hv1 => ?_⟩
  have hfun : bNeg d = fun t : ℝ => ((t ^ sDecay d : ℝ) : ℂ) * g t := by
    ext t
    unfold bNeg
    simp only [g]
    ring
  rw [hfun, iteratedDeriv_mul_on (contDiffOn_ofReal_rpow (sDecay d)) hg.contDiffOn isOpen_Ioi j hv]
  calc ‖∑ k ∈ Finset.range (j + 1),
        (Nat.choose j k : ℂ) * iteratedDeriv k (fun t : ℝ => ((t ^ sDecay d : ℝ) : ℂ)) v *
          iteratedDeriv (j - k) g v‖
      ≤ ∑ k ∈ Finset.range (j + 1),
          ‖(Nat.choose j k : ℂ) * iteratedDeriv k (fun t : ℝ => ((t ^ sDecay d : ℝ) : ℂ)) v *
            iteratedDeriv (j - k) g v‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ Finset.range (j + 1),
          ((Nat.choose j k : ℝ) * |∏ i ∈ Finset.range k, (sDecay d - (i : ℝ))| * M (j - k)) *
            v ^ (-(j : ℝ)) := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hkj : k ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rw [iteratedDeriv_ofReal_rpow k (sDecay d) hv, norm_mul, norm_mul, norm_mul,
          Complex.norm_natCast, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hv.le _)]
        have hpow : v ^ (sDecay d - (k : ℝ)) ≤ v ^ (-(j : ℝ)) := by
          refine Real.rpow_le_rpow_of_exponent_ge hv hv1 ?_
          have hs : 0 < sDecay d := sDecay_pos hd
          have hkjR : (k : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hkj
          linarith
        have hgk : ‖iteratedDeriv (j - k) g v‖ ≤ M (j - k) := hM_bd (j - k) v ⟨hv.le, hv1⟩
        calc (Nat.choose j k : ℝ) * (|∏ i ∈ Finset.range k, (sDecay d - (i : ℝ))| *
              v ^ (sDecay d - (k : ℝ))) * ‖iteratedDeriv (j - k) g v‖
            = ((Nat.choose j k : ℝ) * |∏ i ∈ Finset.range k, (sDecay d - (i : ℝ))|) *
              (v ^ (sDecay d - (k : ℝ)) * ‖iteratedDeriv (j - k) g v‖) := by ring
          _ ≤ ((Nat.choose j k : ℝ) * |∏ i ∈ Finset.range k, (sDecay d - (i : ℝ))|) *
              (v ^ (-(j : ℝ)) * M (j - k)) := by
              refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _))
              exact mul_le_mul hpow hgk (norm_nonneg _) (Real.rpow_nonneg hv.le _)
          _ = ((Nat.choose j k : ℝ) * |∏ i ∈ Finset.range k, (sDecay d - (i : ℝ))| * M (j - k)) *
              v ^ (-(j : ℝ)) := by ring
    _ = (∑ k ∈ Finset.range (j + 1),
          (Nat.choose j k : ℝ) * |∏ i ∈ Finset.range k, (sDecay d - (i : ℝ))| * M (j - k)) *
          v ^ (-(j : ℝ)) := (Finset.sum_mul _ _ _).symm
    _ ≤ C * v ^ (-(j : ℝ)) := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hv.le _)
        simp only [C]
        linarith

private lemma iteratedDeriv_add_on {f g : ℝ → ℂ} {s : Set ℝ}
    (hf : ContDiffOn ℝ (∞ : WithTop ℕ∞) f s) (hg : ContDiffOn ℝ (∞ : WithTop ℕ∞) g s)
    (hs : IsOpen s) (n : ℕ) {x : ℝ} (hx : x ∈ s) :
    iteratedDeriv n (fun t => f t + g t) x = iteratedDeriv n f x + iteratedDeriv n g x := by
  induction n generalizing x with
  | zero => simp [iteratedDeriv_zero]
  | succ m ih =>
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ]
    have hev : iteratedDeriv m (fun t => f t + g t) =ᶠ[𝓝 x]
        fun t => iteratedDeriv m f t + iteratedDeriv m g t := by
      filter_upwards [hs.mem_nhds hx] with t ht
      exact ih ht
    rw [hev.deriv_eq]
    have hdf : DifferentiableAt ℝ (iteratedDeriv m f) x :=
      ((contDiffOn_iteratedDeriv_of_isOpen hf hs m).differentiableOn (by simp)).differentiableAt
        (hs.mem_nhds hx)
    have hdg : DifferentiableAt ℝ (iteratedDeriv m g) x :=
      ((contDiffOn_iteratedDeriv_of_isOpen hg hs m).differentiableOn (by simp)).differentiableAt
        (hs.mem_nhds hx)
    exact (hdf.hasDerivAt.add hdg.hasDerivAt).deriv

private lemma iteratedDeriv_const_mul_any (k : ℕ) (c : ℂ) (g : ℝ → ℂ) (x : ℝ) :
    iteratedDeriv k (fun t => c * g t) x = c * iteratedDeriv k g x := by
  by_cases hc : c = 0
  · subst hc
    simp only [zero_mul]
    have h0 : (fun _ : ℝ => (0 : ℂ)) =ᶠ[𝓝 x] 0 := Filter.Eventually.of_forall fun _ => rfl
    exact (iteratedDeriv_eventuallyEq_zero h0 k).eq_of_nhds
  · exact iteratedDeriv_const_mul_of_ne_zero k hc g x

private lemma iteratedDeriv_ofReal_exp_neg (k : ℕ) (x : ℝ) :
    iteratedDeriv k (fun t : ℝ => (Real.exp (-t) : ℂ)) x =
      (-1 : ℂ) ^ k * (Real.exp (-x) : ℂ) := by
  induction k generalizing x with
  | zero => simp [iteratedDeriv_zero]
  | succ m ih =>
    rw [iteratedDeriv_succ]
    have hfun : iteratedDeriv m (fun t : ℝ => (Real.exp (-t) : ℂ)) =
        fun t : ℝ => (-1 : ℂ) ^ m * (Real.exp (-t) : ℂ) := by
      ext t; exact ih t
    rw [hfun]
    have hexpR : HasDerivAt (fun t : ℝ => Real.exp (-t)) (Real.exp (-x) * (-1)) x :=
      (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_id x).neg
    have hexpC : HasDerivAt (fun t : ℝ => (Real.exp (-t) : ℂ))
        (((Real.exp (-x) * (-1) : ℝ) : ℂ)) x :=
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hexpR
    rw [(hexpC.const_mul ((-1 : ℂ) ^ m)).deriv, pow_succ]
    push_cast
    ring

private lemma pow_le_factorial_mul_exp (k : ℕ) :
    ∀ w : ℝ, 0 ≤ w → w ^ k ≤ (Nat.factorial k : ℝ) * Real.exp w := by
  induction k with
  | zero =>
    intro w hw
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, one_mul]
    exact Real.one_le_exp hw
  | succ m ih =>
    intro w hw
    have h1 : (∫ t in (0 : ℝ)..w, t ^ m) = w ^ (m + 1) / ((m + 1 : ℕ) : ℝ) := by
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := w)
        (f := fun t : ℝ => t ^ (m + 1) / ((m + 1 : ℕ) : ℝ))
        (fun t _ => by
          have hp : HasDerivAt (fun s : ℝ => s ^ (m + 1)) (((m + 1 : ℕ) : ℝ) * t ^ m) t :=
            hasDerivAt_pow (m + 1) t
          convert hp.div_const ((m + 1 : ℕ) : ℝ) using 1
          rw [mul_div_cancel_left₀ _ (by positivity)])
        ((continuous_pow m).continuousOn.intervalIntegrable (μ := volume) (a := (0 : ℝ)) (b := w))
      simpa [zero_pow (Nat.succ_ne_zero m)] using hftc
    have h2 : (∫ t in (0 : ℝ)..w, (Nat.factorial m : ℝ) * Real.exp t) =
        (Nat.factorial m : ℝ) * (Real.exp w - 1) := by
      rw [intervalIntegral.integral_const_mul]
      congr 1
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := w) (f := Real.exp)
        (fun t _ => Real.hasDerivAt_exp t)
        (Real.continuous_exp.continuousOn.intervalIntegrable)
      simpa [Real.exp_zero] using hftc
    have hmono : (∫ t in (0 : ℝ)..w, t ^ m) ≤
        ∫ t in (0 : ℝ)..w, (Nat.factorial m : ℝ) * Real.exp t :=
      intervalIntegral.integral_mono_on hw
        ((continuous_pow m).continuousOn.intervalIntegrable (μ := volume) (a := (0 : ℝ)) (b := w))
        ((continuous_const.mul Real.continuous_exp).continuousOn.intervalIntegrable)
        (fun t ht => ih t ht.1)
    rw [h1, h2] at hmono
    have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have hle : w ^ (m + 1) ≤ ((m + 1 : ℕ) : ℝ) * ((Nat.factorial m : ℝ) * (Real.exp w - 1)) := by
      rwa [div_le_iff₀ hm1_pos, mul_comm] at hmono
    have hfac : (Nat.factorial (m + 1) : ℝ) = ((m + 1 : ℕ) : ℝ) * (Nat.factorial m : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
    rw [hfac]
    have hmf_nn : 0 ≤ (Nat.factorial m : ℝ) := Nat.cast_nonneg _
    nlinarith

private lemma integrableOn_Ioo_rpow_of_gt_neg_one {β : ℝ} (hβ : -1 < β) {b : ℝ} (hb : 0 < b) :
    IntegrableOn (fun w : ℝ => w ^ β) (Ioo (0 : ℝ) b) volume := by
  have hcont : ContinuousOn (fun w : ℝ => w ^ β) (Ioo (0 : ℝ) b) := fun w hw =>
    (Real.continuousAt_rpow_const w β (Or.inl hw.1.ne')).continuousWithinAt
  refine ⟨hcont.aestronglyMeasurable measurableSet_Ioo, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with w hw
    exact Real.rpow_nonneg hw.1.le _)]
  have hβ1_pos : 0 < β + 1 := by linarith
  have hle : ∫⁻ w in Ioo (0 : ℝ) b, ENNReal.ofReal (w ^ β) ≤
      ENNReal.ofReal (b ^ (β + 1) / (β + 1)) := by
    let a : ℕ → ℝ := fun n => b / ((n + 2 : ℕ) : ℝ)
    let g : ℕ → ℝ → ℝ≥0∞ := fun n =>
      (Ioo (a n) b).indicator (fun w => ENNReal.ofReal (w ^ β))
    have ha_pos : ∀ n : ℕ, 0 < a n := fun n => div_pos hb (by positivity)
    have hab : ∀ n : ℕ, a n ≤ b := fun n => by
      dsimp only [a]
      rw [div_le_iff₀ (by positivity)]
      have h1 : (1 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ n + 2 by omega)
      nlinarith
    have hmeas_base : Measurable (fun w : ℝ => ENNReal.ofReal (w ^ β)) :=
      ENNReal.measurable_ofReal.comp (measurable_id.pow_const β)
    have hmeas : ∀ n : ℕ, Measurable (g n) := fun n => hmeas_base.indicator measurableSet_Ioo
    have hmono : Monotone g := by
      intro m n hmn w
      apply Set.indicator_le_indicator_of_subset
      · intro x hx
        refine ⟨lt_of_le_of_lt ?_ hx.1, hx.2⟩
        dsimp only [a]
        exact div_le_div_of_nonneg_left hb.le (by positivity)
          (by exact_mod_cast Nat.add_le_add_right hmn 2)
      · intro _
        exact zero_le
    have hsup : (Ioo (0 : ℝ) b).indicator (fun w => ENNReal.ofReal (w ^ β)) =
        fun w => ⨆ n : ℕ, g n w := by
      ext w
      by_cases hw : w ∈ Ioo (0 : ℝ) b
      · rw [Set.indicator_of_mem hw]
        apply le_antisymm
        · refine le_iSup_of_le (Nat.ceil (b / w)) ?_
          have hlt : a (Nat.ceil (b / w)) < w := by
            dsimp only [a]
            rw [div_lt_iff₀ (by positivity)]
            have h1 : b / w < ((Nat.ceil (b / w) + 2 : ℕ) : ℝ) := by
              push_cast
              linarith [Nat.le_ceil (b / w)]
            have h2 := mul_lt_mul_of_pos_left h1 hw.1
            rwa [mul_div_cancel₀ _ hw.1.ne'] at h2
          simp [g, Set.mem_Ioo, hlt, hw.2]
        · refine iSup_le fun n => ?_
          by_cases hn : w ∈ Ioo (a n) b <;> simp [g, hn]
      · rw [Set.indicator_of_notMem hw]
        symm
        refine le_antisymm (iSup_le fun n => ?_) zero_le
        have hnot : w ∉ Ioo (a n) b := fun h => hw ⟨lt_trans (ha_pos n) h.1, h.2⟩
        simp [g, hnot]
    rw [← lintegral_indicator measurableSet_Ioo, hsup, lintegral_iSup hmeas hmono]
    refine iSup_le fun n => ?_
    rw [lintegral_indicator measurableSet_Ioo, setLIntegral_congr Ioo_ae_eq_Ioc]
    have hcont_n : ContinuousOn (fun w : ℝ => w ^ β) (Icc (a n) b) := fun w hw =>
      (Real.continuousAt_rpow_const w β (Or.inl (lt_of_lt_of_le (ha_pos n) hw.1).ne')).continuousWithinAt
    have hint_n : IntegrableOn (fun w : ℝ => w ^ β) (Ioc (a n) b) volume :=
      hcont_n.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hnn_n : 0 ≤ᵐ[volume.restrict (Ioc (a n) b)] (fun w : ℝ => w ^ β) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with w hw
      exact Real.rpow_nonneg (lt_trans (ha_pos n) hw.1).le _
    rw [← ofReal_integral_eq_lintegral_ofReal hint_n hnn_n,
      ← intervalIntegral.integral_of_le (hab n)]
    have hftc : (∫ w in (a n)..b, w ^ β) =
        b ^ (β + 1) / (β + 1) - (a n) ^ (β + 1) / (β + 1) := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun w : ℝ => w ^ (β + 1) / (β + 1)) ?_ (hcont_n.intervalIntegrable_of_Icc (hab n))
      intro w hw
      rw [Set.uIcc_of_le (hab n)] at hw
      have hw_pos : 0 < w := lt_of_lt_of_le (ha_pos n) hw.1
      have hp := Real.hasDerivAt_rpow_const (p := β + 1) (Or.inl hw_pos.ne')
      convert hp.div_const (β + 1) using 1
      rw [add_sub_cancel_right, mul_div_cancel_left₀ _ hβ1_pos.ne']
    rw [hftc]
    apply ENNReal.ofReal_le_ofReal
    have hsub_nn : 0 ≤ (a n) ^ (β + 1) / (β + 1) :=
      div_nonneg (Real.rpow_nonneg (ha_pos n).le _) hβ1_pos.le
    linarith
  exact lt_of_le_of_lt hle ENNReal.ofReal_lt_top

private lemma integrableOn_Ioi_exp_neg_mul_rpow {β : ℝ} (hβ : -1 < β) :
    IntegrableOn (fun w : ℝ => Real.exp (-w) * w ^ β) (Ioi (0 : ℝ)) volume := by
  have hunion : Ioo (0 : ℝ) 1 ∪ Ici (1 : ℝ) = Ioi (0 : ℝ) := by
    ext w
    simp only [Set.mem_union, Set.mem_Ioo, Set.mem_Ici, Set.mem_Ioi]
    constructor
    · rintro (⟨h1, _⟩ | h2) <;> linarith
    · intro h
      rcases lt_or_ge w 1 with hlt | hge
      · exact Or.inl ⟨h, hlt⟩
      · exact Or.inr hge
  rw [← hunion]
  refine IntegrableOn.union ?_ ?_
  · refine (integrableOn_Ioo_rpow_of_gt_neg_one hβ zero_lt_one).mono' ?_ ?_
    · have hcont : ContinuousOn (fun w : ℝ => Real.exp (-w) * w ^ β) (Ioo (0 : ℝ) 1) :=
        (Real.continuous_exp.comp continuous_neg).continuousOn.mul fun w hw =>
          (Real.continuousAt_rpow_const w β (Or.inl hw.1.ne')).continuousWithinAt
      exact hcont.aestronglyMeasurable measurableSet_Ioo
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with w hw
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hw.1.le _))]
      have hexp : Real.exp (-w) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hw.1])
      calc Real.exp (-w) * w ^ β ≤ 1 * w ^ β :=
            mul_le_mul_of_nonneg_right hexp (Real.rpow_nonneg hw.1.le _)
        _ = w ^ β := one_mul _
  · let n : ℕ := Nat.ceil (max β 0) + 2
    have hn_ge : β + 2 ≤ (n : ℝ) := by
      dsimp only [n]
      push_cast
      linarith [le_max_left β 0, Nat.le_ceil (max β 0)]
    refine (integrable_one_add_sq_inv.const_mul (2 * (Nat.factorial n : ℝ))).integrableOn.mono' ?_ ?_
    · have hcont : ContinuousOn (fun w : ℝ => Real.exp (-w) * w ^ β) (Ici (1 : ℝ)) :=
        (Real.continuous_exp.comp continuous_neg).continuousOn.mul fun w hw =>
          (Real.continuousAt_rpow_const w β (Or.inl (by linarith [Set.mem_Ici.mp hw]))).continuousWithinAt
      exact hcont.aestronglyMeasurable measurableSet_Ici
    · filter_upwards [ae_restrict_mem measurableSet_Ici] with w hw
      have hw1 : 1 ≤ w := hw
      have hw_pos : 0 < w := by linarith
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hw_pos.le _))]
      have hpow_le : w ^ β * w ^ 2 ≤ (Nat.factorial n : ℝ) * Real.exp w := by
        calc w ^ β * w ^ 2
            = w ^ β * w ^ ((2 : ℕ) : ℝ) := by rw [Real.rpow_natCast]
          _ = w ^ (β + 2) := by rw [← Real.rpow_add hw_pos]; norm_num
          _ ≤ w ^ (n : ℝ) := Real.rpow_le_rpow_of_exponent_le hw1 hn_ge
          _ = w ^ n := Real.rpow_natCast w n
          _ ≤ (Nat.factorial n : ℝ) * Real.exp w := pow_le_factorial_mul_exp n w hw_pos.le
      have hexp_mul : Real.exp (-w) * w ^ β * w ^ 2 ≤ (Nat.factorial n : ℝ) := by
        calc Real.exp (-w) * w ^ β * w ^ 2
            = Real.exp (-w) * (w ^ β * w ^ 2) := by ring
          _ ≤ Real.exp (-w) * ((Nat.factorial n : ℝ) * Real.exp w) :=
              mul_le_mul_of_nonneg_left hpow_le (Real.exp_pos _).le
          _ = (Nat.factorial n : ℝ) * (Real.exp (-w) * Real.exp w) := by ring
          _ = (Nat.factorial n : ℝ) := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      have hsq_le : 1 + w ^ 2 ≤ 2 * w ^ 2 := by nlinarith
      have hw2_inv : (w ^ 2)⁻¹ ≤ 2 * (1 + w ^ 2)⁻¹ := by
        rw [inv_le_iff_one_le_mul₀ (by positivity)]
        calc (1 : ℝ) = (1 + w ^ 2) * (1 + w ^ 2)⁻¹ := (mul_inv_cancel₀ (by positivity)).symm
          _ ≤ (2 * w ^ 2) * (1 + w ^ 2)⁻¹ := mul_le_mul_of_nonneg_right hsq_le (inv_nonneg.mpr (by positivity))
          _ = 2 * (1 + w ^ 2)⁻¹ * w ^ 2 := by ring
      have h1 : Real.exp (-w) * w ^ β ≤ (Nat.factorial n : ℝ) * (w ^ 2)⁻¹ := by
        rw [← div_eq_mul_inv, le_div_iff₀ (pow_pos hw_pos 2)]
        exact hexp_mul
      calc Real.exp (-w) * w ^ β
          ≤ (Nat.factorial n : ℝ) * (w ^ 2)⁻¹ := h1
        _ ≤ (Nat.factorial n : ℝ) * (2 * (1 + w ^ 2)⁻¹) :=
            mul_le_mul_of_nonneg_left hw2_inv (Nat.cast_nonneg _)
        _ = 2 * (Nat.factorial n : ℝ) * (1 + w ^ 2)⁻¹ := by ring

private lemma tendsto_exp_neg_mul_rpow_atTop (β : ℝ) :
    Filter.Tendsto (fun w : ℝ => Real.exp (-w) * w ^ β) Filter.atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let n : ℕ := Nat.ceil (max β 0) + 1
  have hn_ge : β + 1 ≤ (n : ℝ) := by
    dsimp only [n]
    push_cast
    linarith [le_max_left β 0, Nat.le_ceil (max β 0)]
  let M : ℝ := max (Nat.factorial n : ℝ) 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  filter_upwards [Filter.eventually_ge_atTop (max 1 (M / ε + 1))] with w hw
  have hw1 : 1 ≤ w := le_trans (le_max_left _ _) hw
  have hw_pos : 0 < w := by linarith
  have hnn : 0 ≤ Real.exp (-w) * w ^ β :=
    mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hw_pos.le _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  have hpow_le : w ^ β * w ≤ (Nat.factorial n : ℝ) * Real.exp w := by
    calc w ^ β * w
        = w ^ β * w ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = w ^ (β + 1) := (Real.rpow_add hw_pos β 1).symm
      _ ≤ w ^ (n : ℝ) := Real.rpow_le_rpow_of_exponent_le hw1 hn_ge
      _ = w ^ n := Real.rpow_natCast w n
      _ ≤ (Nat.factorial n : ℝ) * Real.exp w := pow_le_factorial_mul_exp n w hw_pos.le
  have hmul_le : (Real.exp (-w) * w ^ β) * w ≤ M := by
    calc (Real.exp (-w) * w ^ β) * w
        = Real.exp (-w) * (w ^ β * w) := by ring
      _ ≤ Real.exp (-w) * ((Nat.factorial n : ℝ) * Real.exp w) :=
          mul_le_mul_of_nonneg_left hpow_le (Real.exp_pos _).le
      _ = (Nat.factorial n : ℝ) * (Real.exp (-w) * Real.exp w) := by ring
      _ = (Nat.factorial n : ℝ) := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      _ ≤ M := le_max_left _ _
  have hMw : M < ε * w := by
    have hgt : M / ε < w := lt_of_lt_of_le (by linarith) (le_trans (le_max_right _ _) hw)
    rwa [div_lt_iff₀ hε, mul_comm] at hgt
  nlinarith

private lemma integral_Ioi_deriv_eq_zero {u : ℝ → ℂ}
    (hu_diff : ∀ w ∈ Ioi (0 : ℝ), DifferentiableAt ℝ u w)
    (hu'_cont : ContinuousOn (deriv u) (Ioi (0 : ℝ)))
    (hu'_int : IntegrableOn (deriv u) (Ioi (0 : ℝ)) volume)
    (h0 : Filter.Tendsto u (𝓝[>] 0) (𝓝 0))
    (hinf : Filter.Tendsto u Filter.atTop (𝓝 0)) :
    (∫ w in Ioi (0 : ℝ), deriv u w) = 0 := by
  let a : ℕ → ℝ := fun n => ((n + 1 : ℕ) : ℝ)⁻¹
  let b : ℕ → ℝ := fun n => ((n + 1 : ℕ) : ℝ)
  let F : ℕ → ℝ → ℂ := fun n => (Ioc (a n) (b n)).indicator (deriv u)
  have ha_pos : ∀ n : ℕ, 0 < a n := fun n => inv_pos.mpr (by positivity)
  have hab : ∀ n : ℕ, a n ≤ b n := fun n => by
    have h1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
    have ha1 : a n ≤ 1 := inv_le_one_of_one_le₀ h1
    linarith
  have hF_int_eq : ∀ n : ℕ, (∫ w : ℝ, F n w) = u (b n) - u (a n) := by
    intro n
    rw [integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le (hab n)]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := u) ?_ ?_
    · intro w hw
      rw [Set.uIcc_of_le (hab n)] at hw
      exact (hu_diff w (lt_of_lt_of_le (ha_pos n) hw.1)).hasDerivAt
    · exact (hu'_cont.mono fun (w : ℝ) (hw : w ∈ Icc (a n) (b n)) => lt_of_lt_of_le (ha_pos n) hw.1).intervalIntegrable_of_Icc (hab n)
  have ha_tendsto : Filter.Tendsto a Filter.atTop (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨Metric.tendsto_nhds.mpr fun ε hε => ?_, Filter.Eventually.of_forall ha_pos⟩
    obtain ⟨N, hN⟩ := exists_nat_gt ε⁻¹
    filter_upwards [Filter.eventually_ge_atTop N] with n hn
    rw [Real.dist_eq, sub_zero, abs_of_pos (ha_pos n)]
    have hgt : ε⁻¹ < ((n + 1 : ℕ) : ℝ) := by
      have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
      push_cast; linarith
    have hmul : 1 < ε * ((n + 1 : ℕ) : ℝ) := by
      calc (1 : ℝ) = ε * ε⁻¹ := (mul_inv_cancel₀ hε.ne').symm
        _ < ε * ((n + 1 : ℕ) : ℝ) := mul_lt_mul_of_pos_left hgt hε
    rw [show a n = 1 / ((n + 1 : ℕ) : ℝ) from (one_div _).symm, div_lt_iff₀ (by positivity)]
    linarith
  have hb_tendsto : Filter.Tendsto b Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro B
    refine ⟨Nat.ceil B, fun n hn => ?_⟩
    dsimp only [b]
    have h1 : (Nat.ceil B : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    push_cast
    linarith [Nat.le_ceil B]
  have hlim_rhs : Filter.Tendsto (fun n => ∫ w : ℝ, F n w) Filter.atTop (𝓝 0) := by
    simp_rw [hF_int_eq]
    simpa using (hinf.comp hb_tendsto).sub (h0.comp ha_tendsto)
  have hdom_int : Integrable ((Ioi (0 : ℝ)).indicator (fun w => ‖deriv u w‖)) volume := by
    have h1 : Integrable ((Ioi (0 : ℝ)).indicator (deriv u)) volume :=
      (integrable_indicator_iff measurableSet_Ioi).mpr hu'_int
    convert h1.norm using 1
    ext w
    by_cases hw : w ∈ Ioi (0 : ℝ) <;> simp [Set.indicator, hw]
  have hlim_lhs : Filter.Tendsto (fun n => ∫ w : ℝ, F n w) Filter.atTop
      (𝓝 (∫ w : ℝ, (Ioi (0 : ℝ)).indicator (deriv u) w)) := by
    refine tendsto_integral_of_dominated_convergence
      ((Ioi (0 : ℝ)).indicator (fun w => ‖deriv u w‖)) ?_ hdom_int ?_ ?_
    · intro n
      have hsub : Ioc (a n) (b n) ⊆ Ioi (0 : ℝ) := fun w hw => lt_trans (ha_pos n) hw.1
      exact ((integrable_indicator_iff measurableSet_Ioc).mpr
        (hu'_int.mono_set hsub)).aestronglyMeasurable
    · intro n
      refine Filter.Eventually.of_forall fun w => ?_
      by_cases hw : w ∈ Ioc (a n) (b n)
      · have h1 : w ∈ Ioi (0 : ℝ) := lt_trans (ha_pos n) hw.1
        simp [F, Set.indicator, hw, h1]
      · simp only [F, Set.indicator, if_neg hw, norm_zero]
        exact Set.indicator_nonneg (fun _ _ => norm_nonneg _) w
    · refine Filter.Eventually.of_forall fun w => ?_
      by_cases hw : 0 < w
      · have hev : ∀ᶠ n : ℕ in Filter.atTop, F n w = (Ioi (0 : ℝ)).indicator (deriv u) w := by
          obtain ⟨N₁, hN₁⟩ := exists_nat_gt w⁻¹
          obtain ⟨N₂, hN₂⟩ := exists_nat_gt w
          filter_upwards [Filter.eventually_ge_atTop (max N₁ N₂)] with n hn
          have hn1 : (N₁ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (le_trans (le_max_left _ _) hn)
          have hn2 : (N₂ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (le_trans (le_max_right _ _) hn)
          have hlt1 : a n < w := by
            have hgt : w⁻¹ < ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
            have hmul : 1 < w * ((n + 1 : ℕ) : ℝ) := by
              calc (1 : ℝ) = w * w⁻¹ := (mul_inv_cancel₀ hw.ne').symm
                _ < w * ((n + 1 : ℕ) : ℝ) := mul_lt_mul_of_pos_left hgt hw
            rw [show a n = 1 / ((n + 1 : ℕ) : ℝ) from (one_div _).symm, div_lt_iff₀ (by positivity)]
            linarith
          have hle2 : w ≤ b n := by dsimp only [b]; push_cast; linarith
          simp [F, Set.indicator, Set.mem_Ioc, Set.mem_Ioi, hlt1, hle2, hw]
        exact tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm)
      · have hzero : ∀ n : ℕ, F n w = 0 := fun n => by
          have hnot : w ∉ Ioc (a n) (b n) := fun h => hw (lt_trans (ha_pos n) h.1)
          simp [F, Set.indicator, hnot]
        have hnot : w ∉ Ioi (0 : ℝ) := hw
        simp only [hzero, Set.indicator, if_neg hnot]
        exact tendsto_const_nhds
  rw [← integral_indicator measurableSet_Ioi]
  exact tendsto_nhds_unique hlim_lhs hlim_rhs

private lemma ibp_Ioi_ePhase_step {u : ℝ → ℂ}
    (hu_diff : ∀ w ∈ Ioi (0 : ℝ), DifferentiableAt ℝ u w)
    (hu'_cont : ContinuousOn (deriv u) (Ioi (0 : ℝ)))
    (hu_int : IntegrableOn u (Ioi (0 : ℝ)) volume)
    (hu'_int : IntegrableOn (deriv u) (Ioi (0 : ℝ)) volume)
    (h0 : Filter.Tendsto u (𝓝[>] 0) (𝓝 0))
    (hinf : Filter.Tendsto u Filter.atTop (𝓝 0))
    {v : ℝ} (hv : v ≠ 0) :
    (∫ w in Ioi (0 : ℝ), u w * ePhase (v * w)) =
      (-(2 * Real.pi * Complex.I * (v : ℂ))⁻¹) *
        ∫ w in Ioi (0 : ℝ), deriv u w * ePhase (v * w) := by
  set c : ℂ := (2 * Real.pi * Complex.I * (v : ℂ))⁻¹
  have hden : (2 * Real.pi * Complex.I * (v : ℂ)) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero ?_) Complex.I_ne_zero) ?_
    · exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    · exact Complex.ofReal_ne_zero.mpr hv
  have hc_mul : c * (2 * Real.pi * Complex.I * (v : ℂ)) = 1 := inv_mul_cancel₀ hden
  have hv_deriv : ∀ w : ℝ, HasDerivAt (fun s : ℝ => c * ePhase (v * s)) (ePhase (v * w)) w := by
    intro w
    have h := (hasDerivAt_ePhase_mul v w).const_mul c
    convert h using 1
    calc ePhase (v * w) = 1 * ePhase (v * w) := (one_mul _).symm
      _ = (c * (2 * Real.pi * Complex.I * (v : ℂ))) * ePhase (v * w) := by rw [hc_mul]
      _ = c * (2 * Real.pi * Complex.I * (v : ℂ) * ePhase (v * w)) := by ring
  let p : ℝ → ℂ := fun w => u w * (c * ePhase (v * w))
  have hp_deriv : ∀ w ∈ Ioi (0 : ℝ),
      HasDerivAt p (deriv u w * (c * ePhase (v * w)) + u w * ePhase (v * w)) w :=
    fun w hw => (hu_diff w hw).hasDerivAt.mul (hv_deriv w)
  have hint1 : IntegrableOn (fun w => deriv u w * (c * ePhase (v * w))) (Ioi (0 : ℝ)) volume := by
    refine (hu'_int.norm.const_mul ‖c‖).mono' ?_ ?_
    · exact hu'_int.aestronglyMeasurable.mul
        ((continuous_const.mul (continuous_ePhase_mul v)).aestronglyMeasurable)
    · refine Filter.Eventually.of_forall fun w => ?_
      rw [norm_mul, norm_mul, norm_ePhase, mul_one, mul_comm]
  have hint2 : IntegrableOn (fun w => u w * ePhase (v * w)) (Ioi (0 : ℝ)) volume := by
    refine hu_int.norm.mono' ?_ ?_
    · exact hu_int.aestronglyMeasurable.mul (continuous_ePhase_mul v).aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun w => ?_
      rw [norm_mul, norm_ePhase, mul_one]
  have hp'_eq : ∀ w ∈ Ioi (0 : ℝ),
      deriv p w = deriv u w * (c * ePhase (v * w)) + u w * ePhase (v * w) :=
    fun w hw => (hp_deriv w hw).deriv
  have hp'_cont : ContinuousOn (deriv p) (Ioi (0 : ℝ)) := by
    have hcont : ContinuousOn (fun w => deriv u w * (c * ePhase (v * w)) + u w * ePhase (v * w))
        (Ioi (0 : ℝ)) := by
      have hu_cont : ContinuousOn u (Ioi (0 : ℝ)) :=
        fun w hw => (hu_diff w hw).continuousAt.continuousWithinAt
      exact (hu'_cont.mul (continuous_const.mul (continuous_ePhase_mul v)).continuousOn).add
        (hu_cont.mul (continuous_ePhase_mul v).continuousOn)
    exact hcont.congr hp'_eq
  have hp'_int : IntegrableOn (deriv p) (Ioi (0 : ℝ)) volume :=
    (hint1.add hint2).congr_fun (fun w hw => (hp'_eq w hw).symm) measurableSet_Ioi
  have hp_norm : ∀ w : ℝ, ‖p w‖ = ‖c‖ * ‖u w‖ := fun w => by
    dsimp only [p]
    rw [norm_mul, norm_mul, norm_ePhase, mul_one, mul_comm]
  have hp0 : Filter.Tendsto p (𝓝[>] 0) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp_rw [hp_norm]
    simpa using (tendsto_zero_iff_norm_tendsto_zero.mp h0).const_mul ‖c‖
  have hpinf : Filter.Tendsto p Filter.atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp_rw [hp_norm]
    simpa using (tendsto_zero_iff_norm_tendsto_zero.mp hinf).const_mul ‖c‖
  have hzero := integral_Ioi_deriv_eq_zero (fun w hw => (hp_deriv w hw).differentiableAt)
    hp'_cont hp'_int hp0 hpinf
  rw [setIntegral_congr_fun measurableSet_Ioi hp'_eq, integral_add hint1 hint2] at hzero
  have h1 : (∫ w in Ioi (0 : ℝ), u w * ePhase (v * w)) =
      -(∫ w in Ioi (0 : ℝ), deriv u w * (c * ePhase (v * w))) := eq_neg_of_add_eq_zero_right hzero
  rw [h1]
  have h2 : (fun w => deriv u w * (c * ePhase (v * w))) =
      fun w => c * (deriv u w * ePhase (v * w)) := by
    ext w; ring
  rw [h2, integral_const_mul, neg_mul]

private lemma ibp_Ioi_ePhase_iter {u : ℝ → ℂ} (hu : ContDiffOn ℝ (∞ : WithTop ℕ∞) u (Ioi (0 : ℝ)))
    (M : ℕ)
    (hint : ∀ r ≤ M, IntegrableOn (iteratedDeriv r u) (Ioi (0 : ℝ)) volume)
    (h0 : ∀ r < M, Filter.Tendsto (iteratedDeriv r u) (𝓝[>] 0) (𝓝 0))
    (hinf : ∀ r < M, Filter.Tendsto (iteratedDeriv r u) Filter.atTop (𝓝 0))
    {v : ℝ} (hv : v ≠ 0) :
    (∫ w in Ioi (0 : ℝ), u w * ePhase (v * w)) =
      (-(2 * Real.pi * Complex.I * (v : ℂ))⁻¹) ^ M *
        ∫ w in Ioi (0 : ℝ), iteratedDeriv M u w * ePhase (v * w) := by
  induction M with
  | zero => simp [iteratedDeriv_zero]
  | succ k ih =>
    rw [ih (fun r hr => hint r (Nat.le_succ_of_le hr))
      (fun r hr => h0 r (Nat.lt_succ_of_lt hr))
      (fun r hr => hinf r (Nat.lt_succ_of_lt hr))]
    have hsmooth_k : ContDiffOn ℝ (∞ : WithTop ℕ∞) (iteratedDeriv k u) (Ioi (0 : ℝ)) :=
      contDiffOn_iteratedDeriv_of_isOpen hu isOpen_Ioi k
    have hsmooth_k1 : ContDiffOn ℝ (∞ : WithTop ℕ∞) (deriv (iteratedDeriv k u)) (Ioi (0 : ℝ)) := by
      have hsucc : deriv (iteratedDeriv k u) = iteratedDeriv (k + 1) u := by
        ext t; rw [iteratedDeriv_succ]
      rw [hsucc]
      exact contDiffOn_iteratedDeriv_of_isOpen hu isOpen_Ioi (k + 1)
    have hdiff : ∀ w ∈ Ioi (0 : ℝ), DifferentiableAt ℝ (iteratedDeriv k u) w := fun w hw =>
      (hsmooth_k.differentiableOn (by simp)).differentiableAt (isOpen_Ioi.mem_nhds hw)
    have hsucc : deriv (iteratedDeriv k u) = iteratedDeriv (k + 1) u := by
      ext t; rw [iteratedDeriv_succ]
    rw [ibp_Ioi_ePhase_step hdiff hsmooth_k1.continuousOn (hint k (Nat.le_succ k))
      (by rw [hsucc]; exact hint (k + 1) le_rfl)
      (h0 k (Nat.lt_succ_self k)) (hinf k (Nat.lt_succ_self k)) hv]
    rw [hsucc, pow_succ]
    ring

private lemma contDiff_exp_I_mul_real :
    ContDiff ℝ (∞ : WithTop ℕ∞) (fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I)) := by
  have hfun : (fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I)) =
      fun t : ℝ => (Real.cos t : ℂ) + (Real.sin t : ℂ) * Complex.I := by
    ext t
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  rw [hfun]
  exact (Complex.ofRealCLM.contDiff.comp Real.contDiff_cos).add
    ((Complex.ofRealCLM.contDiff.comp Real.contDiff_sin).mul contDiff_const)

private lemma hasDerivAt_exp_I_mul_real (t : ℝ) :
    HasDerivAt (fun s : ℝ => Complex.exp ((s : ℂ) * Complex.I))
      (Complex.I * Complex.exp ((t : ℂ) * Complex.I)) t := by
  have hfun : (fun s : ℝ => Complex.exp ((s : ℂ) * Complex.I)) =
      fun s : ℝ => (Real.cos s : ℂ) + (Real.sin s : ℂ) * Complex.I := by
    ext s
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  rw [hfun, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hcos : HasDerivAt (fun s : ℝ => (Real.cos s : ℂ)) ((-Real.sin t : ℝ) : ℂ) t :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (Real.hasDerivAt_cos t)
  have hsin : HasDerivAt (fun s : ℝ => (Real.sin s : ℂ)) ((Real.cos t : ℝ) : ℂ) t :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (Real.hasDerivAt_sin t)
  convert hcos.add (hsin.mul_const Complex.I) using 1
  simp only [Complex.ofReal_neg]
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  linear_combination (Real.sin t : ℂ) * hI

private lemma contDiff_arctan_infty :
    ContDiff ℝ (∞ : WithTop ℕ∞) Real.arctan := by
  have hderiv : deriv Real.arctan = fun x : ℝ => (1 + x ^ 2)⁻¹ := by
    ext x
    simpa [one_div] using (Real.hasDerivAt_arctan x).deriv
  have hderiv_smooth : ContDiff ℝ (∞ : WithTop ℕ∞) (deriv Real.arctan) := by
    rw [hderiv]
    have hfun : (fun x : ℝ => (1 + x ^ 2)⁻¹) = fun x : ℝ => 1 / (1 + x ^ 2) := by
      ext x; rw [one_div]
    rw [hfun]
    exact contDiff_const.div (contDiff_const.add (contDiff_id.pow 2)) (fun x => by positivity)
  have hdiff : Differentiable ℝ Real.arctan := fun x => (Real.hasDerivAt_arctan x).differentiableAt
  rw [contDiff_infty]
  intro n
  cases n with
  | zero =>
    rw [Nat.cast_zero, contDiff_zero]
    exact hdiff.continuous
  | succ m =>
    rw [Nat.cast_succ, contDiff_succ_iff_deriv]
    have hle : (m : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) := by
      exact_mod_cast (le_top : (m : ℕ∞) ≤ ⊤)
    have hne : (m : WithTop ℕ∞) ≠ ⊤ :=
      (lt_of_le_of_lt hle (WithTop.coe_lt_top (⊤ : ℕ∞))).ne
    exact ⟨hdiff, fun h => absurd h hne, hderiv_smooth.of_le hle⟩

private lemma arctan_add_arctan_inv {x : ℝ} (hx : 0 < x) :
    Real.arctan x + Real.arctan x⁻¹ = Real.pi / 2 := by
  let ψ : ℝ → ℝ := fun t => Real.arctan (Real.exp t) + Real.arctan (Real.exp (-t))
  have hderiv : ∀ t : ℝ, HasDerivAt ψ 0 t := by
    intro t
    have h1 : HasDerivAt (fun s => Real.arctan (Real.exp s))
        ((1 + (Real.exp t) ^ 2)⁻¹ * Real.exp t) t := by
      simpa [Function.comp_def, one_div] using (Real.hasDerivAt_arctan (Real.exp t)).comp t (Real.hasDerivAt_exp t)
    have h2 : HasDerivAt (fun s => Real.arctan (Real.exp (-s)))
        ((1 + (Real.exp (-t)) ^ 2)⁻¹ * (Real.exp (-t) * (-1))) t := by
      simpa [Function.comp_def, one_div] using (Real.hasDerivAt_arctan (Real.exp (-t))).comp t
        ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id t).neg)
    convert h1.add h2 using 1
    have hexp_pos : 0 < Real.exp t := Real.exp_pos t
    rw [Real.exp_neg]
    field_simp [hexp_pos.ne']
    ring
  have hconst := is_const_of_deriv_eq_zero (fun t => (hderiv t).differentiableAt)
    (fun t => (hderiv t).deriv) (Real.log x) 0
  have h0 : ψ 0 = Real.pi / 2 := by
    dsimp only [ψ]
    rw [neg_zero, Real.exp_zero, Real.arctan_one]
    ring
  have hlog : ψ (Real.log x) = Real.arctan x + Real.arctan x⁻¹ := by
    dsimp only [ψ]
    rw [Real.exp_neg, Real.exp_log hx]
  rw [← hlog, hconst, h0]

private lemma laplace_rpow_eq {α : ℝ} (hα : 1 ≤ α) (v : ℝ) :
    (∫ w in Ioi (0 : ℝ), ePhase (v * w) * ((Real.exp (-w) * w ^ (α - 1) : ℝ) : ℂ)) =
      (Real.Gamma α : ℂ) *
        (((1 + (2 * Real.pi * v) ^ 2) ^ (-α / 2) : ℝ) : ℂ) *
        Complex.exp (((α * Real.arctan (2 * Real.pi * v) : ℝ) : ℂ) * Complex.I) := by
  let F : ℝ → ℂ := fun t =>
    ∫ w in Ioi (0 : ℝ), ePhase (t * w) * ((Real.exp (-w) * w ^ (α - 1) : ℝ) : ℂ)
  let G : ℝ → ℂ := fun t =>
    (((1 + (2 * Real.pi * t) ^ 2) ^ (α / 2) : ℝ) : ℂ) *
      Complex.exp (((-(α * Real.arctan (2 * Real.pi * t)) : ℝ) : ℂ) * Complex.I)
  have hF_deriv : ∀ t : ℝ,
      HasDerivAt F
        ((2 * Real.pi * Complex.I) *
          ∫ w in Ioi (0 : ℝ), ePhase (t * w) * ((Real.exp (-w) * w ^ α : ℝ) : ℂ)) t := by
    intro t
    have hcont0 : ∀ x : ℝ, ContinuousOn
        (fun w : ℝ => ePhase (x * w) * ((Real.exp (-w) * w ^ (α - 1) : ℝ) : ℂ)) (Ioi (0 : ℝ)) :=
      fun x => (continuous_ePhase_mul x).continuousOn.mul
        (Complex.continuous_ofReal.continuousOn.comp
          ((Real.continuous_exp.comp continuous_neg).continuousOn.mul
            (fun w hw => (Real.continuousAt_rpow_const w (α - 1) (Or.inl hw.ne')).continuousWithinAt))
          (fun _ _ => Set.mem_univ _))
    have hcont1 : ∀ x : ℝ, ContinuousOn
        (fun w : ℝ => (2 * Real.pi * Complex.I) *
          (ePhase (x * w) * ((Real.exp (-w) * w ^ α : ℝ) : ℂ))) (Ioi (0 : ℝ)) :=
      fun x => continuousOn_const.mul ((continuous_ePhase_mul x).continuousOn.mul
        (Complex.continuous_ofReal.continuousOn.comp
          ((Real.continuous_exp.comp continuous_neg).continuousOn.mul
            (fun w hw => (Real.continuousAt_rpow_const w α (Or.inl hw.ne')).continuousWithinAt))
          (fun _ _ => Set.mem_univ _)))
    have hint0 : IntegrableOn
        (fun w : ℝ => ePhase (t * w) * ((Real.exp (-w) * w ^ (α - 1) : ℝ) : ℂ))
        (Ioi (0 : ℝ)) volume := by
      refine (integrableOn_Ioi_exp_neg_mul_rpow (by linarith : -1 < α - 1)).mono'
        ((hcont0 t).aestronglyMeasurable measurableSet_Ioi) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw
      rw [norm_mul, norm_ePhase, one_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hw.le _))]
    have hpt : ∀ᵐ w ∂(volume.restrict (Ioi (0 : ℝ))), ∀ x ∈ (Set.univ : Set ℝ),
        HasDerivAt (fun s => ePhase (s * w) * ((Real.exp (-w) * w ^ (α - 1) : ℝ) : ℂ))
          ((2 * Real.pi * Complex.I) * (ePhase (x * w) * ((Real.exp (-w) * w ^ α : ℝ) : ℂ))) x := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw x _
      have h1 := (hasDerivAt_ePhase_mul w x).mul_const ((Real.exp (-w) * w ^ (α - 1) : ℝ) : ℂ)
      have hfun : (fun s : ℝ => ePhase (s * w) * ((Real.exp (-w) * w ^ (α - 1) : ℝ) : ℂ)) =
          fun s : ℝ => ePhase (w * s) * ((Real.exp (-w) * w ^ (α - 1) : ℝ) : ℂ) := by
        ext s; rw [mul_comm s w]
      rw [hfun]
      convert h1 using 1
      have hw_pow : w * w ^ (α - 1) = w ^ α := by
        calc w * w ^ (α - 1) = w ^ (1 : ℝ) * w ^ (α - 1) := by rw [Real.rpow_one]
          _ = w ^ (1 + (α - 1)) := (Real.rpow_add hw 1 (α - 1)).symm
          _ = w ^ α := by ring_nf
      rw [mul_comm w x]
      calc (2 * (Real.pi : ℂ) * Complex.I) * (ePhase (x * w) * ((Real.exp (-w) * w ^ α : ℝ) : ℂ))
          = (2 * (Real.pi : ℂ) * Complex.I) *
              (ePhase (x * w) * ((Real.exp (-w) * (w * w ^ (α - 1)) : ℝ) : ℂ)) := by rw [hw_pow]
        _ = 2 * (Real.pi : ℂ) * Complex.I * (w : ℂ) * ePhase (x * w) *
              ((Real.exp (-w) * w ^ (α - 1) : ℝ) : ℂ) := by push_cast; ring
    have hbd : ∀ᵐ w ∂(volume.restrict (Ioi (0 : ℝ))), ∀ x ∈ (Set.univ : Set ℝ),
        ‖(2 * Real.pi * Complex.I) * (ePhase (x * w) * ((Real.exp (-w) * w ^ α : ℝ) : ℂ))‖ ≤
          2 * Real.pi * (Real.exp (-w) * w ^ α) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw x _
      have h2pi : ‖(2 : ℂ) * (Real.pi : ℂ) * Complex.I‖ = 2 * Real.pi := by
        simp [abs_of_pos Real.pi_pos]
      rw [norm_mul, h2pi, norm_mul, norm_ePhase, one_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hw.le _))]
    have hres := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun x w => ePhase (x * w) * ((Real.exp (-w) * w ^ (α - 1) : ℝ) : ℂ))
      (F' := fun x w => (2 * Real.pi * Complex.I) * (ePhase (x * w) * ((Real.exp (-w) * w ^ α : ℝ) : ℂ)))
      (s := Set.univ)
      (bound := fun w => 2 * Real.pi * (Real.exp (-w) * w ^ α))
      Filter.univ_mem
      (Filter.Eventually.of_forall fun x => (hcont0 x).aestronglyMeasurable measurableSet_Ioi)
      hint0
      ((hcont1 t).aestronglyMeasurable measurableSet_Ioi)
      hbd
      ((integrableOn_Ioi_exp_neg_mul_rpow (by linarith : -1 < α)).const_mul (2 * Real.pi))
      hpt).2
    simpa [F, integral_const_mul] using hres
  have hF_ode : ∀ t : ℝ,
      (1 - 2 * Real.pi * Complex.I * (t : ℂ)) * deriv F t =
        (2 * Real.pi * Complex.I * (α : ℂ)) * F t := by
    intro t
    let u : ℝ → ℂ := fun w => ePhase (t * w) * ((Real.exp (-w) * w ^ α : ℝ) : ℂ)
    let f1 : ℝ → ℂ := fun w => ePhase (t * w) * ((Real.exp (-w) * w ^ α : ℝ) : ℂ)
    let f0 : ℝ → ℂ := fun w => ePhase (t * w) * ((Real.exp (-w) * w ^ (α - 1) : ℝ) : ℂ)
    have hu_deriv : ∀ w ∈ Ioi (0 : ℝ),
        HasDerivAt u ((-(1 - 2 * Real.pi * Complex.I * (t : ℂ))) * f1 w + (α : ℂ) * f0 w) w := by
      intro w hw
      have hw_pos : 0 < w := hw
      have he1 : HasDerivAt (fun s => Real.exp (-s)) (Real.exp (-w) * (-1)) w :=
        (Real.hasDerivAt_exp (-w)).comp w (hasDerivAt_id w).neg
      have hp1 : HasDerivAt (fun s => s ^ α) (α * w ^ (α - 1)) w :=
        Real.hasDerivAt_rpow_const (p := α) (Or.inl hw_pos.ne')
      have hreal : HasDerivAt (fun s => Real.exp (-s) * s ^ α)
          (Real.exp (-w) * (-1) * w ^ α + Real.exp (-w) * (α * w ^ (α - 1))) w := he1.mul hp1
      have hC : HasDerivAt (fun s : ℝ => ((Real.exp (-s) * s ^ α : ℝ) : ℂ))
          ((Real.exp (-w) * (-1) * w ^ α + Real.exp (-w) * (α * w ^ (α - 1)) : ℝ) : ℂ) w :=
        Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt w hreal
      have hmul : HasDerivAt u
          ((2 * Real.pi * Complex.I * (t : ℂ) * ePhase (t * w)) * ((Real.exp (-w) * w ^ α : ℝ) : ℂ) +
            ePhase (t * w) * ((Real.exp (-w) * (-1) * w ^ α + Real.exp (-w) * (α * w ^ (α - 1)) : ℝ) : ℂ)) w :=
        (hasDerivAt_ePhase_mul t w).mul hC
      have hval : (2 * Real.pi * Complex.I * (t : ℂ) * ePhase (t * w)) * ((Real.exp (-w) * w ^ α : ℝ) : ℂ) +
            ePhase (t * w) * ((Real.exp (-w) * (-1) * w ^ α + Real.exp (-w) * (α * w ^ (α - 1)) : ℝ) : ℂ) =
          (-(1 - 2 * Real.pi * Complex.I * (t : ℂ))) * f1 w + (α : ℂ) * f0 w := by
        dsimp only [f1, f0]
        push_cast
        ring
      rwa [hval] at hmul
    have hint1 : IntegrableOn f1 (Ioi (0 : ℝ)) volume := by
      have hcont : ContinuousOn f1 (Ioi (0 : ℝ)) :=
        (continuous_ePhase_mul t).continuousOn.mul
          (Complex.continuous_ofReal.continuousOn.comp
            ((Real.continuous_exp.comp continuous_neg).continuousOn.mul
              (fun w hw => (Real.continuousAt_rpow_const w α (Or.inl hw.ne')).continuousWithinAt))
            (fun _ _ => Set.mem_univ _))
      refine (integrableOn_Ioi_exp_neg_mul_rpow (by linarith : -1 < α)).mono'
        (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw
      dsimp only [f1]
      rw [norm_mul, norm_ePhase, one_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hw.le _))]
    have hint0 : IntegrableOn f0 (Ioi (0 : ℝ)) volume := by
      have hcont : ContinuousOn f0 (Ioi (0 : ℝ)) :=
        (continuous_ePhase_mul t).continuousOn.mul
          (Complex.continuous_ofReal.continuousOn.comp
            ((Real.continuous_exp.comp continuous_neg).continuousOn.mul
              (fun w hw => (Real.continuousAt_rpow_const w (α - 1) (Or.inl hw.ne')).continuousWithinAt))
            (fun _ _ => Set.mem_univ _))
      refine (integrableOn_Ioi_exp_neg_mul_rpow (by linarith : -1 < α - 1)).mono'
        (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw
      dsimp only [f0]
      rw [norm_mul, norm_ePhase, one_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hw.le _))]
    have hu'_eq : ∀ w ∈ Ioi (0 : ℝ),
        deriv u w = (-(1 - 2 * Real.pi * Complex.I * (t : ℂ))) * f1 w + (α : ℂ) * f0 w :=
      fun w hw => (hu_deriv w hw).deriv
    have hu'_cont : ContinuousOn (deriv u) (Ioi (0 : ℝ)) := by
      have hcont1 : ContinuousOn f1 (Ioi (0 : ℝ)) :=
        (continuous_ePhase_mul t).continuousOn.mul
          (Complex.continuous_ofReal.continuousOn.comp
            ((Real.continuous_exp.comp continuous_neg).continuousOn.mul
              (fun w hw => (Real.continuousAt_rpow_const w α (Or.inl hw.ne')).continuousWithinAt))
            (fun _ _ => Set.mem_univ _))
      have hcont0 : ContinuousOn f0 (Ioi (0 : ℝ)) :=
        (continuous_ePhase_mul t).continuousOn.mul
          (Complex.continuous_ofReal.continuousOn.comp
            ((Real.continuous_exp.comp continuous_neg).continuousOn.mul
              (fun w hw => (Real.continuousAt_rpow_const w (α - 1) (Or.inl hw.ne')).continuousWithinAt))
            (fun _ _ => Set.mem_univ _))
      exact ((continuousOn_const.mul hcont1).add (continuousOn_const.mul hcont0)).congr hu'_eq
    have hu'_int : IntegrableOn (deriv u) (Ioi (0 : ℝ)) volume :=
      IntegrableOn.congr_fun ((hint1.const_mul _).add (hint0.const_mul _))
        (fun w hw => (hu'_eq w hw).symm) measurableSet_Ioi
    have hu0 : Filter.Tendsto u (𝓝[>] 0) (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (isOpen_Iio.mem_nhds (lt_min zero_lt_one hε))] with w hw hw_lt
      have hw_pos : 0 < w := hw
      have hw1 : w < 1 := lt_of_lt_of_le hw_lt (min_le_left _ _)
      have hwε : w < ε := lt_of_lt_of_le hw_lt (min_le_right _ _)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
      dsimp only [u]
      rw [norm_mul, norm_ePhase, one_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hw_pos.le _))]
      have hexp : Real.exp (-w) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have hpow : w ^ α ≤ w := by
        calc w ^ α ≤ w ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hw_pos hw1.le hα
          _ = w := Real.rpow_one w
      calc Real.exp (-w) * w ^ α ≤ 1 * w :=
            mul_le_mul hexp hpow (Real.rpow_nonneg hw_pos.le _) zero_le_one
        _ = w := one_mul w
        _ < ε := hwε
    have huinf : Filter.Tendsto u Filter.atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hev : ∀ᶠ w : ℝ in Filter.atTop, ‖u w‖ = Real.exp (-w) * w ^ α := by
        filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with w hw
        dsimp only [u]
        rw [norm_mul, norm_ePhase, one_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hw.le _))]
      exact (tendsto_exp_neg_mul_rpow_atTop α).congr' (hev.mono fun _ h => h.symm)
    have hzero := integral_Ioi_deriv_eq_zero (fun w hw => (hu_deriv w hw).differentiableAt)
      hu'_cont hu'_int hu0 huinf
    rw [setIntegral_congr_fun measurableSet_Ioi hu'_eq,
      integral_add (hint1.const_mul _) (hint0.const_mul _),
      integral_const_mul, integral_const_mul] at hzero
    have hrel : (1 - 2 * Real.pi * Complex.I * (t : ℂ)) * (∫ w in Ioi (0 : ℝ), f1 w) =
        (α : ℂ) * F t := by
      have h0' : (-(1 - 2 * Real.pi * Complex.I * (t : ℂ))) * (∫ w in Ioi (0 : ℝ), f1 w) +
          (α : ℂ) * F t = 0 := by
        simpa [F, f0] using hzero
      linear_combination -h0'
    rw [(hF_deriv t).deriv]
    calc (1 - 2 * Real.pi * Complex.I * (t : ℂ)) *
          ((2 * Real.pi * Complex.I) * ∫ w in Ioi (0 : ℝ), f1 w)
        = (2 * Real.pi * Complex.I) *
          ((1 - 2 * Real.pi * Complex.I * (t : ℂ)) * ∫ w in Ioi (0 : ℝ), f1 w) := by ring
      _ = (2 * Real.pi * Complex.I) * ((α : ℂ) * F t) := by rw [hrel]
      _ = (2 * Real.pi * Complex.I * (α : ℂ)) * F t := by ring
  have hG_deriv : ∀ t : ℝ,
      HasDerivAt G
        ((((α * (4 * Real.pi ^ 2 * t) : ℝ) : ℂ) -
            ((α * (2 * Real.pi) : ℝ) : ℂ) * Complex.I) /
          ((1 + (2 * Real.pi * t) ^ 2 : ℝ) : ℂ) * G t) t := by
    intro t
    set D : ℝ := 1 + (2 * Real.pi * t) ^ 2
    have hD_pos : 0 < D := by positivity
    have hD_deriv : HasDerivAt (fun s : ℝ => 1 + (2 * Real.pi * s) ^ 2)
        (8 * Real.pi ^ 2 * t) t := by
      have hlin : HasDerivAt (fun s : ℝ => 2 * Real.pi * s) (2 * Real.pi) t := by
        simpa using (hasDerivAt_id t).const_mul (2 * Real.pi)
      have hsq : HasDerivAt (fun s : ℝ => (2 * Real.pi * s) ^ 2)
          (2 * (2 * Real.pi * t) ^ 1 * (2 * Real.pi)) t := (hasDerivAt_pow 2 (2 * Real.pi * t)).comp t hlin
      convert hsq.const_add (1 : ℝ) using 1
      ring
    have hpowR : HasDerivAt (fun s : ℝ => (1 + (2 * Real.pi * s) ^ 2) ^ (α / 2))
        ((α / 2) * D ^ (α / 2 - 1) * (8 * Real.pi ^ 2 * t)) t := by
      simpa [Function.comp_def, D] using
        (Real.hasDerivAt_rpow_const (x := D) (p := α / 2) (Or.inl hD_pos.ne')).comp t hD_deriv
    have hpowC : HasDerivAt (fun s : ℝ => (((1 + (2 * Real.pi * s) ^ 2) ^ (α / 2) : ℝ) : ℂ))
        ((((α / 2) * D ^ (α / 2 - 1) * (8 * Real.pi ^ 2 * t) : ℝ) : ℂ)) t :=
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hpowR
    have hatan : HasDerivAt (fun s : ℝ => -(α * Real.arctan (2 * Real.pi * s)))
        (-(α * (D⁻¹ * (2 * Real.pi)))) t := by
      have hlin : HasDerivAt (fun s : ℝ => 2 * Real.pi * s) (2 * Real.pi) t := by
        simpa using (hasDerivAt_id t).const_mul (2 * Real.pi)
      have hraw := (((Real.hasDerivAt_arctan (2 * Real.pi * t)).comp t hlin).const_mul α).neg
      have hfn : (-fun y => α * (Real.arctan ∘ fun s => 2 * Real.pi * s) y) =
          fun s => -(α * Real.arctan (2 * Real.pi * s)) := rfl
      have hval : -(α * (1 / (1 + (2 * Real.pi * t) ^ 2) * (2 * Real.pi))) =
          -(α * (D⁻¹ * (2 * Real.pi))) := by simp only [one_div, D]
      rwa [hfn, hval] at hraw
    have hexpC : HasDerivAt
        (fun s : ℝ => Complex.exp (((-(α * Real.arctan (2 * Real.pi * s)) : ℝ) : ℂ) * Complex.I))
        ((-(α * (D⁻¹ * (2 * Real.pi)))) •
          (Complex.I * Complex.exp (((-(α * Real.arctan (2 * Real.pi * t)) : ℝ) : ℂ) * Complex.I))) t := by
      simpa [Function.comp_def] using
        (hasDerivAt_exp_I_mul_real (-(α * Real.arctan (2 * Real.pi * t)))).scomp t hatan
    have hmul := hpowC.mul hexpC
    have hD_split : D ^ (α / 2 - 1) = D ^ (α / 2) / D := by
      rw [sub_eq_add_neg, Real.rpow_add hD_pos, Real.rpow_neg_one, ← div_eq_mul_inv]
    have hD_neC : (D : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hD_pos.ne'
    have hval :
        ((((α / 2) * D ^ (α / 2 - 1) * (8 * Real.pi ^ 2 * t) : ℝ) : ℂ) *
          Complex.exp (((-(α * Real.arctan (2 * Real.pi * t)) : ℝ) : ℂ) * Complex.I) +
        (((1 + (2 * Real.pi * t) ^ 2) ^ (α / 2) : ℝ) : ℂ) *
          ((-(α * (D⁻¹ * (2 * Real.pi)))) •
            (Complex.I * Complex.exp (((-(α * Real.arctan (2 * Real.pi * t)) : ℝ) : ℂ) * Complex.I)))) =
        ((((α * (4 * Real.pi ^ 2 * t) : ℝ) : ℂ) -
            ((α * (2 * Real.pi) : ℝ) : ℂ) * Complex.I) /
          ((1 + (2 * Real.pi * t) ^ 2 : ℝ) : ℂ) * G t) := by
      dsimp only [G]
      rw [Complex.real_smul, hD_split]
      change (((α / 2 * (D ^ (α / 2) / D) * (8 * Real.pi ^ 2 * t) : ℝ) : ℂ) * _) +
        (((D ^ (α / 2) : ℝ) : ℂ) * _) = _ / (D : ℂ) * (((D ^ (α / 2) : ℝ) : ℂ) * _)
      push_cast
      field_simp [hD_neC]
      ring
    rwa [hval] at hmul
  have hprod_deriv : ∀ t : ℝ, deriv (fun s => G s * F s) t = 0 := by
    intro t
    have hGF : HasDerivAt (fun s => G s * F s) _ t := (hG_deriv t).mul (hF_deriv t)
    rw [hGF.deriv]
    have hden_ne : (1 - 2 * Real.pi * Complex.I * (t : ℂ)) ≠ 0 := by
      intro h
      have hre := congr_arg Complex.re h
      simp at hre
    apply mul_left_cancel₀ hden_ne
    rw [mul_zero, mul_add]
    set D : ℝ := 1 + (2 * Real.pi * t) ^ 2
    have hD_neC : (D : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    have hD_fac : (1 - 2 * Real.pi * Complex.I * (t : ℂ)) *
        (1 + 2 * Real.pi * Complex.I * (t : ℂ)) = (D : ℂ) := by
      dsimp only [D]
      push_cast
      have hI : Complex.I ^ 2 = -1 := Complex.I_sq
      linear_combination -(4 * (Real.pi : ℂ) ^ 2 * (t : ℂ) ^ 2) * hI
    have hterm1 : (1 - 2 * Real.pi * Complex.I * (t : ℂ)) *
        (((((α * (4 * Real.pi ^ 2 * t) : ℝ) : ℂ) -
            ((α * (2 * Real.pi) : ℝ) : ℂ) * Complex.I) / (D : ℂ) * G t) * F t) =
        -(2 * Real.pi * Complex.I * (α : ℂ)) * (G t * F t) := by
      have hnum : (((α * (4 * Real.pi ^ 2 * t) : ℝ) : ℂ) -
          ((α * (2 * Real.pi) : ℝ) : ℂ) * Complex.I) =
          -(2 * Real.pi * Complex.I * (α : ℂ)) * (1 + 2 * Real.pi * Complex.I * (t : ℂ)) := by
        push_cast
        have hI : Complex.I ^ 2 = -1 := Complex.I_sq
        linear_combination 4 * (Real.pi : ℂ) ^ 2 * (α : ℂ) * (t : ℂ) * hI
      rw [hnum]
      calc (1 - 2 * Real.pi * Complex.I * (t : ℂ)) *
            ((-(2 * Real.pi * Complex.I * (α : ℂ)) * (1 + 2 * Real.pi * Complex.I * (t : ℂ)) /
              (D : ℂ) * G t) * F t)
          = -(2 * Real.pi * Complex.I * (α : ℂ)) *
              (((1 - 2 * Real.pi * Complex.I * (t : ℂ)) * (1 + 2 * Real.pi * Complex.I * (t : ℂ))) /
                (D : ℂ)) * (G t * F t) := by ring
        _ = -(2 * Real.pi * Complex.I * (α : ℂ)) * ((D : ℂ) / (D : ℂ)) * (G t * F t) := by
              rw [hD_fac]
        _ = -(2 * Real.pi * Complex.I * (α : ℂ)) * (G t * F t) := by
              rw [div_self hD_neC, mul_one]
    have hterm2 : (1 - 2 * Real.pi * Complex.I * (t : ℂ)) *
        (G t * ((2 * Real.pi * Complex.I) *
          ∫ w in Ioi (0 : ℝ), ePhase (t * w) * ((Real.exp (-w) * w ^ α : ℝ) : ℂ))) =
        (2 * Real.pi * Complex.I * (α : ℂ)) * (G t * F t) := by
      have hode := hF_ode t
      rw [(hF_deriv t).deriv] at hode
      calc (1 - 2 * Real.pi * Complex.I * (t : ℂ)) *
            (G t * ((2 * Real.pi * Complex.I) *
              ∫ w in Ioi (0 : ℝ), ePhase (t * w) * ((Real.exp (-w) * w ^ α : ℝ) : ℂ)))
          = G t * ((1 - 2 * Real.pi * Complex.I * (t : ℂ)) *
              ((2 * Real.pi * Complex.I) *
                ∫ w in Ioi (0 : ℝ), ePhase (t * w) * ((Real.exp (-w) * w ^ α : ℝ) : ℂ))) := by ring
        _ = G t * ((2 * Real.pi * Complex.I * (α : ℂ)) * F t) := by rw [hode]
        _ = (2 * Real.pi * Complex.I * (α : ℂ)) * (G t * F t) := by ring
    rw [hterm1, hterm2]
    ring
  have hconst := is_const_of_deriv_eq_zero
    (fun t => ((hG_deriv t).mul (hF_deriv t)).differentiableAt) hprod_deriv v 0
  have hG0 : G 0 = 1 := by
    simp [G, Real.arctan_zero]
  have hF0 : F 0 = (Real.Gamma α : ℂ) := by
    dsimp only [F]
    have hrew : (fun w : ℝ => ePhase (0 * w) * ((Real.exp (-w) * w ^ (α - 1) : ℝ) : ℂ)) =
        fun w : ℝ => ((Real.exp (-w) * w ^ (α - 1) : ℝ) : ℂ) := by
      ext w
      rw [zero_mul, ePhase_zero, one_mul]
    rw [hrew]
    have hcom := Complex.ofRealCLM.integral_comp_comm
      (integrableOn_Ioi_exp_neg_mul_rpow (by linarith : -1 < α - 1))
    rw [Real.Gamma_eq_integral (by linarith : 0 < α)]
    exact hcom
  have hGF_eq : G v * F v = (Real.Gamma α : ℂ) := by
    have h1 : G v * F v = G 0 * F 0 := hconst
    rw [hG0, one_mul, hF0] at h1
    exact h1
  let Ginv : ℂ :=
    (((1 + (2 * Real.pi * v) ^ 2) ^ (-α / 2) : ℝ) : ℂ) *
      Complex.exp (((α * Real.arctan (2 * Real.pi * v) : ℝ) : ℂ) * Complex.I)
  have hinv_mul : Ginv * G v = 1 := by
    dsimp only [Ginv, G]
    have hD_pos : 0 < 1 + (2 * Real.pi * v) ^ 2 := by positivity
    calc (((1 + (2 * Real.pi * v) ^ 2) ^ (-α / 2) : ℝ) : ℂ) *
          Complex.exp (((α * Real.arctan (2 * Real.pi * v) : ℝ) : ℂ) * Complex.I) *
          ((((1 + (2 * Real.pi * v) ^ 2) ^ (α / 2) : ℝ) : ℂ) *
            Complex.exp (((-(α * Real.arctan (2 * Real.pi * v)) : ℝ) : ℂ) * Complex.I))
        = ((((1 + (2 * Real.pi * v) ^ 2) ^ (-α / 2) * (1 + (2 * Real.pi * v) ^ 2) ^ (α / 2) : ℝ) : ℂ)) *
          (Complex.exp (((α * Real.arctan (2 * Real.pi * v) : ℝ) : ℂ) * Complex.I) *
            Complex.exp (((-(α * Real.arctan (2 * Real.pi * v)) : ℝ) : ℂ) * Complex.I)) := by
          push_cast; ring
      _ = 1 := by
          rw [← Real.rpow_add hD_pos, show -α / 2 + α / 2 = 0 by ring, Real.rpow_zero,
            ← Complex.exp_add]
          have h0 : ((α * Real.arctan (2 * Real.pi * v) : ℝ) : ℂ) * Complex.I +
              ((-(α * Real.arctan (2 * Real.pi * v)) : ℝ) : ℂ) * Complex.I = 0 := by
            push_cast; ring
          rw [h0, Complex.exp_zero]
          simp
  calc F v = 1 * F v := (one_mul _).symm
    _ = (Ginv * G v) * F v := by rw [hinv_mul]
    _ = Ginv * (G v * F v) := by ring
    _ = Ginv * (Real.Gamma α : ℂ) := by rw [hGF_eq]
    _ = (Real.Gamma α : ℂ) *
          (((1 + (2 * Real.pi * v) ^ 2) ^ (-α / 2) : ℝ) : ℂ) *
          Complex.exp (((α * Real.arctan (2 * Real.pi * v) : ℝ) : ℂ) * Complex.I) := by
        dsimp only [Ginv]; ring

private def poleProfile (d : ℕ) (w : ℝ) : ℝ :=
  if w < 2 then
    omegaSphere d * (2 - w) ^ (sDecay d - 1) * (phiNeg (1 - w) + phiMid (1 - w) / 2)
  else 0

private def poleC0 (d : ℕ) : ℝ :=
  omegaSphere d * (2 : ℝ) ^ (sDecay d - 1)

private def poleC1 (d : ℕ) : ℝ :=
  poleC0 d - omegaSphere d * (sDecay d - 1) * (2 : ℝ) ^ (sDecay d - 2)

private def remF (d : ℕ) (w : ℝ) : ℝ :=
  poleProfile d w - poleC0 d * Real.exp (-w) - poleC1 d * (w * Real.exp (-w))

private def remFC (d : ℕ) (w : ℝ) : ℂ :=
  (remF d w : ℂ)

private lemma poleProfile_eq_zero_of_gt (d : ℕ) {w : ℝ} (hw : 7 / 4 < w) :
    poleProfile d w = 0 := by
  unfold poleProfile
  split_ifs with hlt
  · have h1 : 1 - w ≤ 1 / 4 := by linarith
    have h2 : 3 / 4 ≤ |1 - w| := by
      rw [abs_of_neg (by linarith)]
      linarith
    rw [phiNeg_eq_zero h1, phiMid_eq_zero_of_abs h2]
    ring
  · rfl

private lemma poleProfile_eq_near_zero (d : ℕ) {w : ℝ} (hw : w < 1 / 4) :
    poleProfile d w = omegaSphere d * (2 - w) ^ (sDecay d - 1) := by
  unfold poleProfile
  rw [if_pos (by linarith : w < 2)]
  have h1 : 3 / 4 ≤ 1 - w := by linarith
  have h2 : 3 / 4 ≤ |1 - w| := by
    rw [abs_of_pos (by linarith)]
    linarith
  rw [phiNeg_eq_one h1, phiMid_eq_zero_of_abs h2]
  ring

private lemma poleProfile_smooth (d : ℕ) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (poleProfile d) := by
  have hphiMid_smooth : ContDiff ℝ (∞ : WithTop ℕ∞) phiMid :=
    (contDiff_const.sub phiNeg_smooth).sub (phiNeg_smooth.comp contDiff_neg)
  rw [contDiff_iff_contDiffAt]
  intro w
  rcases lt_or_ge w 2 with hlt | hge
  · let g : ℝ → ℝ := fun t =>
      omegaSphere d * (2 - t) ^ (sDecay d - 1) * (phiNeg (1 - t) + phiMid (1 - t) / 2)
    have hg : ContDiffAt ℝ (∞ : WithTop ℕ∞) g w := by
      have hpow : ContDiffAt ℝ (∞ : WithTop ℕ∞) (fun t : ℝ => (2 - t) ^ (sDecay d - 1)) w :=
        (Real.contDiffAt_rpow_const_of_ne (show 2 - w ≠ 0 by linarith)).comp w
          (contDiff_const.sub contDiff_id).contDiffAt
      have hphi : ContDiffAt ℝ (∞ : WithTop ℕ∞)
          (fun t : ℝ => phiNeg (1 - t) + phiMid (1 - t) / 2) w :=
        (phiNeg_smooth.comp (contDiff_const.sub contDiff_id)).add
          ((hphiMid_smooth.comp (contDiff_const.sub contDiff_id)).div_const 2)
        |>.contDiffAt
      exact (contDiffAt_const.mul hpow).mul hphi
    refine hg.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Iio.mem_nhds hlt] with t ht
    simp [poleProfile, g, Set.mem_Iio.mp ht]
  · have hgt : 7 / 4 < w := by linarith
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioi.mem_nhds hgt] with t ht
    exact poleProfile_eq_zero_of_gt d ht

private lemma remFC_smooth (d : ℕ) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (remFC d) := by
  have hreal : ContDiff ℝ (∞ : WithTop ℕ∞) (remF d) := by
    have hexp : ContDiff ℝ (∞ : WithTop ℕ∞) (fun w : ℝ => Real.exp (-w)) :=
      Real.contDiff_exp.comp contDiff_neg
    exact ((poleProfile_smooth d).sub (contDiff_const.mul hexp)).sub
      (contDiff_const.mul (contDiff_id.mul hexp))
  exact Complex.ofRealCLM.contDiff.comp hreal

private lemma remFC_zero (d : ℕ) : remFC d 0 = 0 := by
  simp only [remFC, remF, poleProfile_eq_near_zero d (by norm_num : (0 : ℝ) < 1 / 4),
    sub_zero, neg_zero, Real.exp_zero, mul_one, zero_mul, mul_zero, poleC0, sub_self, Complex.ofReal_zero]

private lemma deriv_remFC_zero (d : ℕ) : deriv (remFC d) 0 = 0 := by
  have hreal_deriv : HasDerivAt (remF d) 0 0 := by
    have hpow : HasDerivAt (fun w : ℝ => omegaSphere d * (2 - w) ^ (sDecay d - 1))
        (-(omegaSphere d * (sDecay d - 1) * (2 : ℝ) ^ (sDecay d - 2))) 0 := by
      have h1 : HasDerivAt (fun w : ℝ => 2 - w) (-1) 0 := by
        have hraw := (hasDerivAt_const (0 : ℝ) (2 : ℝ)).sub (hasDerivAt_id (0 : ℝ))
        have hfn : ((fun _ : ℝ => (2 : ℝ)) - id) = fun w : ℝ => 2 - w := rfl
        have hval : (0 : ℝ) - 1 = -1 := by norm_num
        rwa [hfn, hval] at hraw
      have h2 : HasDerivAt (fun w : ℝ => (2 - w) ^ (sDecay d - 1))
          ((sDecay d - 1) * (2 - (0 : ℝ)) ^ (sDecay d - 1 - 1) * (-1)) 0 := by
        simpa [Function.comp_def] using
          (Real.hasDerivAt_rpow_const (p := sDecay d - 1) (x := 2 - (0 : ℝ))
            (Or.inl (by norm_num))).comp (0 : ℝ) h1
      have h3 := h2.const_mul (omegaSphere d)
      have hval : omegaSphere d * ((sDecay d - 1) * (2 - (0 : ℝ)) ^ (sDecay d - 1 - 1) * (-1)) =
          -(omegaSphere d * (sDecay d - 1) * (2 : ℝ) ^ (sDecay d - 2)) := by
        have hexp : sDecay d - 1 - 1 = sDecay d - 2 := by ring
        rw [sub_zero, hexp]
        ring
      rwa [hval] at h3
    have hp_ev : poleProfile d =ᶠ[𝓝 (0 : ℝ)] fun w => omegaSphere d * (2 - w) ^ (sDecay d - 1) := by
      filter_upwards [isOpen_Iio.mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)] with w hw
      exact poleProfile_eq_near_zero d hw
    have hp_deriv : HasDerivAt (poleProfile d)
        (-(omegaSphere d * (sDecay d - 1) * (2 : ℝ) ^ (sDecay d - 2))) 0 :=
      hpow.congr_of_eventuallyEq hp_ev
    have hexp : HasDerivAt (fun w : ℝ => Real.exp (-w)) (-1) 0 := by
      have h := (Real.hasDerivAt_exp (-(0 : ℝ))).comp (0 : ℝ) (hasDerivAt_id (0 : ℝ)).neg
      simpa [Function.comp_def, Real.exp_zero] using h
    have hterm1 : HasDerivAt (fun w : ℝ => poleC0 d * Real.exp (-w)) (-poleC0 d) 0 := by
      simpa using hexp.const_mul (poleC0 d)
    have hterm2 : HasDerivAt (fun w : ℝ => poleC1 d * (w * Real.exp (-w))) (poleC1 d) 0 := by
      have hm : HasDerivAt (fun w : ℝ => w * Real.exp (-w)) (1 * Real.exp (-0) + 0 * (-1)) 0 :=
        (hasDerivAt_id (0 : ℝ)).mul hexp
      simpa [Real.exp_zero] using hm.const_mul (poleC1 d)
    have hcomb : HasDerivAt (remF d)
        (-(omegaSphere d * (sDecay d - 1) * (2 : ℝ) ^ (sDecay d - 2)) - (-poleC0 d) - poleC1 d) 0 :=
      (hp_deriv.sub hterm1).sub hterm2
    have hval : -(omegaSphere d * (sDecay d - 1) * (2 : ℝ) ^ (sDecay d - 2)) - (-poleC0 d) - poleC1 d = 0 := by
      unfold poleC1; ring
    rwa [hval] at hcomb
  have hC : HasDerivAt (remFC d) ((0 : ℝ) : ℂ) 0 :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 hreal_deriv
  simpa using hC.deriv

private def remIntK (d k : ℕ) (v : ℝ) : ℂ :=
  ∫ w in Ioi (0 : ℝ), ePhase (v * w) * (((w ^ (sDecay d - 1 + (k : ℝ)) : ℝ) : ℂ) * remFC d w)

private lemma remIntK_norm_integrable (d : ℕ) (hd : 3 ≤ d) (k : ℕ) :
    IntegrableOn (fun w : ℝ => ‖((w ^ (sDecay d - 1 + (k : ℝ)) : ℝ) : ℂ) * remFC d w‖)
      (Ioi (0 : ℝ)) volume := by
  have hunion : Ioo (0 : ℝ) 2 ∪ Ici (2 : ℝ) = Ioi (0 : ℝ) := by
    ext w
    simp only [Set.mem_union, Set.mem_Ioo, Set.mem_Ici, Set.mem_Ioi]
    constructor
    · rintro (⟨h1, _⟩ | h2) <;> linarith
    · intro h
      rcases lt_or_ge w 2 with hlt | hge
      · exact Or.inl ⟨h, hlt⟩
      · exact Or.inr hge
  rw [← hunion]
  refine IntegrableOn.union ?_ ?_
  · have hpow : Continuous (fun w : ℝ => w ^ (sDecay d - 1 + (k : ℝ))) := by
      rw [continuous_iff_continuousAt]
      intro w
      exact Real.continuousAt_rpow_const w (sDecay d - 1 + (k : ℝ))
        (Or.inr (by linarith [one_le_sDecay hd, Nat.cast_nonneg (α := ℝ) k]))
    have hcont : Continuous (fun w : ℝ => ‖((w ^ (sDecay d - 1 + (k : ℝ)) : ℝ) : ℂ) * remFC d w‖) :=
      ((Complex.continuous_ofReal.comp hpow).mul (remFC_smooth d).continuous).norm
    exact hcont.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  · have hint_dom : IntegrableOn
        (fun w : ℝ => (|poleC0 d| + |poleC1 d|) * (Real.exp (-w) * w ^ (sDecay d + (k : ℝ))))
        (Ici (2 : ℝ)) volume :=
      IntegrableOn.mono_set
        ((integrableOn_Ioi_exp_neg_mul_rpow (by linarith [one_le_sDecay hd, Nat.cast_nonneg (α := ℝ) k])).const_mul
          (|poleC0 d| + |poleC1 d|))
        (fun (w : ℝ) (hw : w ∈ Ici (2 : ℝ)) => show (0 : ℝ) < w by linarith [Set.mem_Ici.mp hw])
    refine hint_dom.mono' ?_ ?_
    · have hcont : ContinuousOn
          (fun w : ℝ => ‖((w ^ (sDecay d - 1 + (k : ℝ)) : ℝ) : ℂ) * remFC d w‖) (Ici (2 : ℝ)) :=
        ((Complex.continuous_ofReal.continuousOn.comp
          (fun w hw => (Real.continuousAt_rpow_const w _
            (Or.inl (by linarith [Set.mem_Ici.mp hw]))).continuousWithinAt)
          (fun _ _ => Set.mem_univ _)).mul (remFC_smooth d).continuous.continuousOn).norm
      exact hcont.aestronglyMeasurable measurableSet_Ici
    · filter_upwards [ae_restrict_mem measurableSet_Ici] with w hw
      have hw2 : 2 ≤ w := hw
      have hw_pos : 0 < w := by linarith
      have hw1 : 1 ≤ w := by linarith
      have hpp : poleProfile d w = 0 := poleProfile_eq_zero_of_gt d (by linarith)
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), norm_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hw_pos.le _)]
      have hrem_bd : ‖remFC d w‖ ≤ |poleC0 d| * Real.exp (-w) + |poleC1 d| * (w * Real.exp (-w)) := by
        rw [remFC, remF, hpp, Complex.norm_real, Real.norm_eq_abs]
        have h1 : |0 - poleC0 d * Real.exp (-w) - poleC1 d * (w * Real.exp (-w))| =
            |poleC0 d * Real.exp (-w) + poleC1 d * (w * Real.exp (-w))| := by
          rw [show (0 : ℝ) - poleC0 d * Real.exp (-w) - poleC1 d * (w * Real.exp (-w)) =
              -(poleC0 d * Real.exp (-w) + poleC1 d * (w * Real.exp (-w))) by ring, abs_neg]
        rw [h1]
        calc |poleC0 d * Real.exp (-w) + poleC1 d * (w * Real.exp (-w))|
            ≤ |poleC0 d * Real.exp (-w)| + |poleC1 d * (w * Real.exp (-w))| := abs_add_le _ _
          _ = |poleC0 d| * Real.exp (-w) + |poleC1 d| * (w * Real.exp (-w)) := by
              rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
                abs_of_pos (mul_pos hw_pos (Real.exp_pos _))]
      have hpow1 : w ^ (sDecay d - 1 + (k : ℝ)) ≤ w ^ (sDecay d + (k : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hw1 (by linarith)
      have hpow2 : w ^ (sDecay d - 1 + (k : ℝ)) * w = w ^ (sDecay d + (k : ℝ)) := by
        calc w ^ (sDecay d - 1 + (k : ℝ)) * w
            = w ^ (sDecay d - 1 + (k : ℝ)) * w ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = w ^ (sDecay d - 1 + (k : ℝ) + 1) := (Real.rpow_add hw_pos _ _).symm
          _ = w ^ (sDecay d + (k : ℝ)) := by congr 1; ring
      calc w ^ (sDecay d - 1 + (k : ℝ)) * ‖remFC d w‖
          ≤ w ^ (sDecay d - 1 + (k : ℝ)) *
              (|poleC0 d| * Real.exp (-w) + |poleC1 d| * (w * Real.exp (-w))) :=
            mul_le_mul_of_nonneg_left hrem_bd (Real.rpow_nonneg hw_pos.le _)
        _ = |poleC0 d| * (Real.exp (-w) * w ^ (sDecay d - 1 + (k : ℝ))) +
            |poleC1 d| * (Real.exp (-w) * (w ^ (sDecay d - 1 + (k : ℝ)) * w)) := by ring
        _ = |poleC0 d| * (Real.exp (-w) * w ^ (sDecay d - 1 + (k : ℝ))) +
            |poleC1 d| * (Real.exp (-w) * w ^ (sDecay d + (k : ℝ))) := by rw [hpow2]
        _ ≤ |poleC0 d| * (Real.exp (-w) * w ^ (sDecay d + (k : ℝ))) +
            |poleC1 d| * (Real.exp (-w) * w ^ (sDecay d + (k : ℝ))) := by
            gcongr
        _ = (|poleC0 d| + |poleC1 d|) * (Real.exp (-w) * w ^ (sDecay d + (k : ℝ))) := by ring

private lemma remIntK_hasDerivAt (d : ℕ) (hd : 3 ≤ d) (k : ℕ) (v₀ : ℝ) :
    HasDerivAt (remIntK d k) ((2 * Real.pi * Complex.I) * remIntK d (k + 1) v₀) v₀ := by
  have hcont : ∀ (m : ℕ) (x : ℝ), ContinuousOn
      (fun w : ℝ => ePhase (x * w) * (((w ^ (sDecay d - 1 + (m : ℝ)) : ℝ) : ℂ) * remFC d w))
      (Ioi (0 : ℝ)) := fun m x =>
    (continuous_ePhase_mul x).continuousOn.mul
      ((Complex.continuous_ofReal.continuousOn.comp
        (fun (w : ℝ) (hw : w ∈ Ioi (0 : ℝ)) => (Real.continuousAt_rpow_const w _ (Or.inl hw.ne')).continuousWithinAt)
        (fun _ _ => Set.mem_univ _)).mul (remFC_smooth d).continuous.continuousOn)
  have hint0 : IntegrableOn
      (fun w : ℝ => ePhase (v₀ * w) * (((w ^ (sDecay d - 1 + (k : ℝ)) : ℝ) : ℂ) * remFC d w))
      (Ioi (0 : ℝ)) volume := by
    refine (remIntK_norm_integrable d hd k).mono'
      ((hcont k v₀).aestronglyMeasurable measurableSet_Ioi) (Filter.Eventually.of_forall fun w => ?_)
    rw [norm_mul, norm_ePhase, one_mul]
  have hpt : ∀ᵐ w ∂(volume.restrict (Ioi (0 : ℝ))), ∀ x ∈ (Set.univ : Set ℝ),
      HasDerivAt (fun v => ePhase (v * w) * (((w ^ (sDecay d - 1 + (k : ℝ)) : ℝ) : ℂ) * remFC d w))
        ((2 * Real.pi * Complex.I) *
          (ePhase (x * w) * (((w ^ (sDecay d - 1 + ((k + 1 : ℕ) : ℝ)) : ℝ) : ℂ) * remFC d w))) x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw x _
    have h1 := (hasDerivAt_ePhase_mul w x).mul_const
      (((w ^ (sDecay d - 1 + (k : ℝ)) : ℝ) : ℂ) * remFC d w)
    have hfun : (fun v : ℝ => ePhase (v * w) * (((w ^ (sDecay d - 1 + (k : ℝ)) : ℝ) : ℂ) * remFC d w)) =
        fun v : ℝ => ePhase (w * v) * (((w ^ (sDecay d - 1 + (k : ℝ)) : ℝ) : ℂ) * remFC d w) := by
      ext v; rw [mul_comm v w]
    rw [hfun]
    convert h1 using 1
    have hw_pow : w * w ^ (sDecay d - 1 + (k : ℝ)) = w ^ (sDecay d - 1 + ((k + 1 : ℕ) : ℝ)) := by
      calc w * w ^ (sDecay d - 1 + (k : ℝ))
          = w ^ (1 : ℝ) * w ^ (sDecay d - 1 + (k : ℝ)) := by rw [Real.rpow_one]
        _ = w ^ (1 + (sDecay d - 1 + (k : ℝ))) := (Real.rpow_add hw _ _).symm
        _ = w ^ (sDecay d - 1 + ((k + 1 : ℕ) : ℝ)) := by congr 1; push_cast; ring
    rw [mul_comm w x, ← hw_pow]
    push_cast
    ring
  have hbd : ∀ᵐ w ∂(volume.restrict (Ioi (0 : ℝ))), ∀ x ∈ (Set.univ : Set ℝ),
      ‖(2 * Real.pi * Complex.I) *
        (ePhase (x * w) * (((w ^ (sDecay d - 1 + ((k + 1 : ℕ) : ℝ)) : ℝ) : ℂ) * remFC d w))‖ ≤
        2 * Real.pi * ‖((w ^ (sDecay d - 1 + ((k + 1 : ℕ) : ℝ)) : ℝ) : ℂ) * remFC d w‖ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with w _ x _
    have h2pi : ‖(2 : ℂ) * (Real.pi : ℂ) * Complex.I‖ = 2 * Real.pi := by
      simp [abs_of_pos Real.pi_pos]
    rw [norm_mul, h2pi, norm_mul, norm_ePhase, one_mul]
  have hres := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun x w => ePhase (x * w) * (((w ^ (sDecay d - 1 + (k : ℝ)) : ℝ) : ℂ) * remFC d w))
    (F' := fun x w => (2 * Real.pi * Complex.I) *
      (ePhase (x * w) * (((w ^ (sDecay d - 1 + ((k + 1 : ℕ) : ℝ)) : ℝ) : ℂ) * remFC d w)))
    (s := Set.univ)
    (bound := fun w => 2 * Real.pi * ‖((w ^ (sDecay d - 1 + ((k + 1 : ℕ) : ℝ)) : ℝ) : ℂ) * remFC d w‖)
    Filter.univ_mem
    (Filter.Eventually.of_forall fun x => (hcont k x).aestronglyMeasurable measurableSet_Ioi)
    hint0
    ((continuousOn_const.mul (hcont (k + 1) v₀)).aestronglyMeasurable measurableSet_Ioi)
    hbd
    ((remIntK_norm_integrable d hd (k + 1)).const_mul (2 * Real.pi))
    hpt).2
  rw [integral_const_mul] at hres
  exact hres

private lemma contDiff_remIntK (d : ℕ) (hd : 3 ≤ d) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (remIntK d 0) ∧
    ∀ (k : ℕ) (v : ℝ), iteratedDeriv k (remIntK d 0) v =
      (2 * Real.pi * Complex.I) ^ k * remIntK d k v := by
  have hdiff : ∀ k : ℕ, Differentiable ℝ (remIntK d k) :=
    fun k v => (remIntK_hasDerivAt d hd k v).differentiableAt
  have hderiv : ∀ k : ℕ, deriv (remIntK d k) = fun v => (2 * Real.pi * Complex.I) * remIntK d (k + 1) v := by
    intro k; ext v; exact (remIntK_hasDerivAt d hd k v).deriv
  have hCont : ∀ (n k : ℕ), ContDiff ℝ (n : WithTop ℕ∞) (remIntK d k) := by
    intro n
    induction n with
    | zero =>
      intro k
      rw [Nat.cast_zero, contDiff_zero]
      exact (hdiff k).continuous
    | succ m ih =>
      intro k
      rw [Nat.cast_succ, contDiff_succ_iff_deriv]
      have hne : (m : WithTop ℕ∞) ≠ ⊤ :=
        (lt_of_le_of_lt (by exact_mod_cast (le_top : (m : ℕ∞) ≤ ⊤))
          (WithTop.coe_lt_top (⊤ : ℕ∞))).ne
      refine ⟨hdiff k, fun h => absurd h hne, ?_⟩
      rw [hderiv k]
      exact contDiff_const.mul (ih (k + 1))
  refine ⟨contDiff_infty.mpr fun n => hCont n 0, fun k => ?_⟩
  induction k with
  | zero => intro v; simp [iteratedDeriv_zero]
  | succ m ih =>
    intro v
    rw [iteratedDeriv_succ]
    have hfun : iteratedDeriv m (remIntK d 0) =
        fun t => (2 * Real.pi * Complex.I) ^ m * remIntK d m t := by
      ext t; exact ih t
    rw [hfun]
    have hc : (2 * Real.pi * Complex.I) ^ m ≠ 0 := by
      refine pow_ne_zero m (mul_ne_zero (mul_ne_zero two_ne_zero ?_) Complex.I_ne_zero)
      exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    rw [deriv_const_mul_of_ne_zero hc, (remIntK_hasDerivAt d hd m v).deriv, pow_succ]
    ring

private lemma iteratedDeriv_rpow_mul_exp_neg_bound (α : ℝ) (r : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ w : ℝ, 1 ≤ w →
      ‖iteratedDeriv r (fun t : ℝ => ((t ^ α : ℝ) : ℂ) * (Real.exp (-t) : ℂ)) w‖ ≤
        C * (Real.exp (-w) * w ^ α) := by
  let C : ℝ := 1 + ∑ l ∈ Finset.range (r + 1),
    (Nat.choose r l : ℝ) * |∏ i ∈ Finset.range l, (α - (i : ℝ))|
  have hC_pos : 0 < C := by
    have hnn : 0 ≤ ∑ l ∈ Finset.range (r + 1),
        (Nat.choose r l : ℝ) * |∏ i ∈ Finset.range l, (α - (i : ℝ))| :=
      Finset.sum_nonneg fun l _ => mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _)
    linarith
  refine ⟨C, hC_pos, fun w hw => ?_⟩
  have hw_pos : 0 < w := lt_of_lt_of_le zero_lt_one hw
  have hexp_smooth : ContDiffOn ℝ (∞ : WithTop ℕ∞) (fun t : ℝ => (Real.exp (-t) : ℂ)) (Ioi (0 : ℝ)) :=
    (Complex.ofRealCLM.contDiff.comp (Real.contDiff_exp.comp contDiff_neg)).contDiffOn
  rw [iteratedDeriv_mul_on (contDiffOn_ofReal_rpow α) hexp_smooth isOpen_Ioi r hw_pos]
  calc ‖∑ l ∈ Finset.range (r + 1),
        (Nat.choose r l : ℂ) * iteratedDeriv l (fun t : ℝ => ((t ^ α : ℝ) : ℂ)) w *
          iteratedDeriv (r - l) (fun t : ℝ => (Real.exp (-t) : ℂ)) w‖
      ≤ ∑ l ∈ Finset.range (r + 1),
          ‖(Nat.choose r l : ℂ) * iteratedDeriv l (fun t : ℝ => ((t ^ α : ℝ) : ℂ)) w *
            iteratedDeriv (r - l) (fun t : ℝ => (Real.exp (-t) : ℂ)) w‖ := norm_sum_le _ _
    _ ≤ ∑ l ∈ Finset.range (r + 1),
          ((Nat.choose r l : ℝ) * |∏ i ∈ Finset.range l, (α - (i : ℝ))|) *
            (Real.exp (-w) * w ^ α) := by
        refine Finset.sum_le_sum fun l _ => ?_
        rw [iteratedDeriv_ofReal_rpow l α hw_pos, iteratedDeriv_ofReal_exp_neg (r - l) w,
          norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
          Complex.norm_natCast, Complex.norm_real, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (Real.rpow_nonneg hw_pos.le _), abs_of_pos (Real.exp_pos _)]
        have hpow : w ^ (α - (l : ℝ)) ≤ w ^ α :=
          Real.rpow_le_rpow_of_exponent_le hw (by linarith [Nat.cast_nonneg (α := ℝ) l])
        calc (Nat.choose r l : ℝ) *
              (|∏ i ∈ Finset.range l, (α - (i : ℝ))| * w ^ (α - (l : ℝ))) * Real.exp (-w)
            = ((Nat.choose r l : ℝ) * |∏ i ∈ Finset.range l, (α - (i : ℝ))|) *
                (Real.exp (-w) * w ^ (α - (l : ℝ))) := by ring
          _ ≤ ((Nat.choose r l : ℝ) * |∏ i ∈ Finset.range l, (α - (i : ℝ))|) *
                (Real.exp (-w) * w ^ α) := by
              gcongr
    _ = (∑ l ∈ Finset.range (r + 1),
          (Nat.choose r l : ℝ) * |∏ i ∈ Finset.range l, (α - (i : ℝ))|) *
          (Real.exp (-w) * w ^ α) := (Finset.sum_mul _ _ _).symm
    _ ≤ C * (Real.exp (-w) * w ^ α) := by
        refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hw_pos.le _))
        simp only [C]; linarith

private lemma remIntK_bound (d : ℕ) (hd : 3 ≤ d) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ v : ℝ, 1 ≤ v →
      ‖remIntK d k v‖ ≤ C * v ^ (-(sDecay d + (k : ℝ) + 1)) := by
  let u : ℝ → ℂ := fun w => ((w ^ (sDecay d - 1 + (k : ℝ)) : ℝ) : ℂ) * remFC d w
  have hu_smooth : ContDiffOn ℝ (∞ : WithTop ℕ∞) u (Ioi (0 : ℝ)) :=
    (contDiffOn_ofReal_rpow (sDecay d - 1 + (k : ℝ))).mul (remFC_smooth d).contDiffOn
  let M : ℕ := d / 2 + k + 1
  have hM_lo : sDecay d + (k : ℝ) + 1 ≤ (M : ℝ) := by
    have hd_nat : d ≤ 2 * (d / 2) + 1 := by omega
    have hd_real : (d : ℝ) ≤ 2 * ((d / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast hd_nat
    unfold sDecay
    dsimp only [M]
    push_cast
    linarith
  have hM_hi : (M : ℝ) ≤ sDecay d + (k : ℝ) + 3 / 2 := by
    have hd_nat : 2 * (d / 2) ≤ d := by omega
    have hd_real : 2 * ((d / 2 : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_nat
    unfold sDecay
    dsimp only [M]
    push_cast
    linarith
  have hR_bound : ∀ m : ℕ, ∃ B : ℝ, 0 < B ∧ ∀ w ∈ Icc (0 : ℝ) 2, ‖iteratedDeriv m (remFC d) w‖ ≤ B := by
    intro m
    have hcont : ContinuousOn (iteratedDeriv m (remFC d)) (Icc (0 : ℝ) 2) :=
      (contDiffOn_iteratedDeriv_of_isOpen (remFC_smooth d).contDiffOn isOpen_univ m).continuousOn.mono
        (subset_univ _)
    obtain ⟨B₀, hB₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
    exact ⟨max B₀ 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _),
      fun w hw => le_trans (hB₀ w hw) (le_max_left _ _)⟩
  choose BR hBR_pos hBR_bd using hR_bound
  have hR1_bd : ∀ w ∈ Ioo (0 : ℝ) 2, ‖iteratedDeriv 1 (remFC d) w‖ ≤ BR 2 * w := by
    intro w hw
    have h1 : iteratedDeriv 1 (remFC d) w = deriv (remFC d) w := by
      rw [iteratedDeriv_succ]; simp [iteratedDeriv_zero]
    rw [h1]
    have hftc : (∫ t in (0 : ℝ)..w, iteratedDeriv 2 (remFC d) t) =
        deriv (remFC d) w - deriv (remFC d) 0 := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := deriv (remFC d)) ?_ ?_
      · intro t _
        have hcd := contDiffOn_iteratedDeriv_of_isOpen (remFC_smooth d).contDiffOn isOpen_univ 1
        have hdiff : DifferentiableAt ℝ (deriv (remFC d)) t := by
          have heq : deriv (remFC d) = iteratedDeriv 1 (remFC d) := by
            ext s; rw [iteratedDeriv_succ]; simp [iteratedDeriv_zero]
          rw [heq]
          exact (hcd.differentiableOn (by simp)).differentiableAt (isOpen_univ.mem_nhds (Set.mem_univ _))
        have h2 : deriv (deriv (remFC d)) t = iteratedDeriv 2 (remFC d) t := by
          rw [iteratedDeriv_succ, iteratedDeriv_succ]; simp [iteratedDeriv_zero]
        rw [← h2]
        exact hdiff.hasDerivAt
      · exact ((contDiffOn_iteratedDeriv_of_isOpen (remFC_smooth d).contDiffOn isOpen_univ 2).continuousOn.mono
          (subset_univ _)).intervalIntegrable
    rw [deriv_remFC_zero, sub_zero] at hftc
    rw [← hftc]
    have hbd : ∀ t ∈ Set.uIoc (0 : ℝ) w, ‖iteratedDeriv 2 (remFC d) t‖ ≤ BR 2 := by
      intro t ht
      rw [Set.uIoc_of_le hw.1.le] at ht
      exact hBR_bd 2 t ⟨ht.1.le, le_trans ht.2 hw.2.le⟩
    calc ‖∫ t in (0 : ℝ)..w, iteratedDeriv 2 (remFC d) t‖
        ≤ BR 2 * |w - 0| := intervalIntegral.norm_integral_le_of_norm_le_const hbd
      _ = BR 2 * w := by rw [sub_zero, abs_of_pos hw.1]
  have hR0_bd : ∀ w ∈ Ioo (0 : ℝ) 2, ‖iteratedDeriv 0 (remFC d) w‖ ≤ BR 2 * w ^ 2 := by
    intro w hw
    rw [iteratedDeriv_zero]
    have hftc : (∫ t in (0 : ℝ)..w, deriv (remFC d) t) = remFC d w - remFC d 0 := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := remFC d) ?_ ?_
      · intro t _
        exact ((remFC_smooth d).contDiffOn.differentiableOn (by simp)).differentiableAt
          (isOpen_univ.mem_nhds (Set.mem_univ _)) |>.hasDerivAt
      · have hcd := contDiffOn_iteratedDeriv_of_isOpen (remFC_smooth d).contDiffOn isOpen_univ 1
        have heq : deriv (remFC d) = iteratedDeriv 1 (remFC d) := by
          ext s; rw [iteratedDeriv_succ]; simp [iteratedDeriv_zero]
        rw [heq]
        exact (hcd.continuousOn.mono (subset_univ _)).intervalIntegrable
    rw [remFC_zero, sub_zero] at hftc
    rw [← hftc]
    have hbd : ∀ t ∈ Set.uIoc (0 : ℝ) w, ‖deriv (remFC d) t‖ ≤ BR 2 * w := by
      intro t ht
      rw [Set.uIoc_of_le hw.1.le] at ht
      have h1 : deriv (remFC d) t = iteratedDeriv 1 (remFC d) t := by
        rw [iteratedDeriv_succ]; simp [iteratedDeriv_zero]
      rw [h1]
      calc ‖iteratedDeriv 1 (remFC d) t‖ ≤ BR 2 * t := hR1_bd t ⟨ht.1, lt_of_le_of_lt ht.2 hw.2⟩
        _ ≤ BR 2 * w := mul_le_mul_of_nonneg_left ht.2 (hBR_pos 2).le
    calc ‖∫ t in (0 : ℝ)..w, deriv (remFC d) t‖
        ≤ (BR 2 * w) * |w - 0| := intervalIntegral.norm_integral_le_of_norm_le_const hbd
      _ = BR 2 * w ^ 2 := by rw [sub_zero, abs_of_pos hw.1]; ring
  have hlo : ∀ r : ℕ, ∃ C_lo : ℝ, 0 < C_lo ∧ ∀ w ∈ Ioo (0 : ℝ) 2,
      ‖iteratedDeriv r u w‖ ≤ C_lo * w ^ (sDecay d + 1 + (k : ℝ) - (r : ℝ)) := by
    intro r
    let termC : ℕ → ℝ := fun l =>
      (Nat.choose r l : ℝ) * |∏ i ∈ Finset.range l, (sDecay d - 1 + (k : ℝ) - (i : ℝ))| *
        (if r - l = 0 then BR 2
         else if r - l = 1 then BR 2
         else BR (r - l) * (2 : ℝ) ^ ((r - l - 2 : ℕ) : ℝ))
    let C_lo : ℝ := 1 + ∑ l ∈ Finset.range (r + 1), termC l
    have hC_pos : 0 < C_lo := by
      have hnn : 0 ≤ ∑ l ∈ Finset.range (r + 1), termC l := by
        refine Finset.sum_nonneg fun l _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _)) ?_
        split_ifs
        · exact (hBR_pos 2).le
        · exact (hBR_pos 2).le
        · exact mul_nonneg (hBR_pos _).le (Real.rpow_nonneg (by norm_num) _)
      linarith
    refine ⟨C_lo, hC_pos, fun w hw => ?_⟩
    rw [iteratedDeriv_mul_on (contDiffOn_ofReal_rpow (sDecay d - 1 + (k : ℝ)))
      (remFC_smooth d).contDiffOn isOpen_Ioi r hw.1]
    calc ‖∑ l ∈ Finset.range (r + 1),
          (Nat.choose r l : ℂ) * iteratedDeriv l (fun t : ℝ => ((t ^ (sDecay d - 1 + (k : ℝ)) : ℝ) : ℂ)) w *
            iteratedDeriv (r - l) (remFC d) w‖
        ≤ ∑ l ∈ Finset.range (r + 1),
            ‖(Nat.choose r l : ℂ) * iteratedDeriv l (fun t : ℝ => ((t ^ (sDecay d - 1 + (k : ℝ)) : ℝ) : ℂ)) w *
              iteratedDeriv (r - l) (remFC d) w‖ := norm_sum_le _ _
      _ ≤ ∑ l ∈ Finset.range (r + 1), termC l * w ^ (sDecay d + 1 + (k : ℝ) - (r : ℝ)) := by
          refine Finset.sum_le_sum fun l hl => ?_
          have hlr : l ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
          rw [iteratedDeriv_ofReal_rpow l (sDecay d - 1 + (k : ℝ)) hw.1, norm_mul, norm_mul, norm_mul,
            Complex.norm_natCast, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
            Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hw.1.le _)]
          dsimp only [termC]
          by_cases h0 : r - l = 0
          · have hlr_eq : l = r := by omega
            rw [if_pos h0, h0]
            have hpow_eq : w ^ (sDecay d - 1 + (k : ℝ) - (l : ℝ)) * w ^ 2 =
                w ^ (sDecay d + 1 + (k : ℝ) - (r : ℝ)) := by
              rw [hlr_eq, ← Real.rpow_natCast w 2, ← Real.rpow_add hw.1]
              congr 1; norm_num; ring
            calc (Nat.choose r l : ℝ) *
                  (|∏ i ∈ Finset.range l, (sDecay d - 1 + (k : ℝ) - (i : ℝ))| *
                    w ^ (sDecay d - 1 + (k : ℝ) - (l : ℝ))) * ‖iteratedDeriv 0 (remFC d) w‖
                ≤ (Nat.choose r l : ℝ) *
                  (|∏ i ∈ Finset.range l, (sDecay d - 1 + (k : ℝ) - (i : ℝ))| *
                    w ^ (sDecay d - 1 + (k : ℝ) - (l : ℝ))) * (BR 2 * w ^ 2) :=
                  mul_le_mul_of_nonneg_left (hR0_bd w hw)
                    (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg hw.1.le _)))
              _ = (Nat.choose r l : ℝ) *
                  |∏ i ∈ Finset.range l, (sDecay d - 1 + (k : ℝ) - (i : ℝ))| * BR 2 *
                  (w ^ (sDecay d - 1 + (k : ℝ) - (l : ℝ)) * w ^ 2) := by ring
              _ = (Nat.choose r l : ℝ) *
                  |∏ i ∈ Finset.range l, (sDecay d - 1 + (k : ℝ) - (i : ℝ))| * BR 2 *
                  w ^ (sDecay d + 1 + (k : ℝ) - (r : ℝ)) := by rw [hpow_eq]
          · by_cases h1 : r - l = 1
            · have hlr_eq : (r : ℝ) = (l : ℝ) + 1 := by
                have : r = l + 1 := by omega
                exact_mod_cast this
              rw [if_neg h0, if_pos h1, h1]
              have hpow_eq : w ^ (sDecay d - 1 + (k : ℝ) - (l : ℝ)) * w =
                  w ^ (sDecay d + 1 + (k : ℝ) - (r : ℝ)) := by
                calc w ^ (sDecay d - 1 + (k : ℝ) - (l : ℝ)) * w
                    = w ^ (sDecay d - 1 + (k : ℝ) - (l : ℝ)) * w ^ (1 : ℝ) := by rw [Real.rpow_one]
                  _ = w ^ (sDecay d - 1 + (k : ℝ) - (l : ℝ) + 1) := (Real.rpow_add hw.1 _ _).symm
                  _ = w ^ (sDecay d + 1 + (k : ℝ) - (r : ℝ)) := by rw [hlr_eq]; congr 1; ring
              calc (Nat.choose r l : ℝ) *
                    (|∏ i ∈ Finset.range l, (sDecay d - 1 + (k : ℝ) - (i : ℝ))| *
                      w ^ (sDecay d - 1 + (k : ℝ) - (l : ℝ))) * ‖iteratedDeriv 1 (remFC d) w‖
                  ≤ (Nat.choose r l : ℝ) *
                    (|∏ i ∈ Finset.range l, (sDecay d - 1 + (k : ℝ) - (i : ℝ))| *
                      w ^ (sDecay d - 1 + (k : ℝ) - (l : ℝ))) * (BR 2 * w) :=
                    mul_le_mul_of_nonneg_left (hR1_bd w hw)
                      (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg hw.1.le _)))
                _ = (Nat.choose r l : ℝ) *
                    |∏ i ∈ Finset.range l, (sDecay d - 1 + (k : ℝ) - (i : ℝ))| * BR 2 *
                    (w ^ (sDecay d - 1 + (k : ℝ) - (l : ℝ)) * w) := by ring
                _ = (Nat.choose r l : ℝ) *
                    |∏ i ∈ Finset.range l, (sDecay d - 1 + (k : ℝ) - (i : ℝ))| * BR 2 *
                    w ^ (sDecay d + 1 + (k : ℝ) - (r : ℝ)) := by rw [hpow_eq]
            · rw [if_neg h0, if_neg h1]
              have hge2 : 2 ≤ r - l := by omega
              have hsub : ((r - l - 2 : ℕ) : ℝ) = (r : ℝ) - (l : ℝ) - 2 := by
                rw [Nat.cast_sub hge2, Nat.cast_sub hlr]; norm_num
              have hpow_le : w ^ (sDecay d - 1 + (k : ℝ) - (l : ℝ)) ≤
                  (2 : ℝ) ^ ((r - l - 2 : ℕ) : ℝ) * w ^ (sDecay d + 1 + (k : ℝ) - (r : ℝ)) := by
                have hsplit : w ^ (sDecay d - 1 + (k : ℝ) - (l : ℝ)) =
                    w ^ ((r - l - 2 : ℕ) : ℝ) * w ^ (sDecay d + 1 + (k : ℝ) - (r : ℝ)) := by
                  rw [← Real.rpow_add hw.1, hsub]
                  congr 1; ring
                rw [hsplit]
                refine mul_le_mul_of_nonneg_right
                  (Real.rpow_le_rpow hw.1.le hw.2.le (Nat.cast_nonneg _))
                  (Real.rpow_nonneg hw.1.le _)
              calc (Nat.choose r l : ℝ) *
                    (|∏ i ∈ Finset.range l, (sDecay d - 1 + (k : ℝ) - (i : ℝ))| *
                      w ^ (sDecay d - 1 + (k : ℝ) - (l : ℝ))) * ‖iteratedDeriv (r - l) (remFC d) w‖
                  ≤ (Nat.choose r l : ℝ) *
                    (|∏ i ∈ Finset.range l, (sDecay d - 1 + (k : ℝ) - (i : ℝ))| *
                      ((2 : ℝ) ^ ((r - l - 2 : ℕ) : ℝ) * w ^ (sDecay d + 1 + (k : ℝ) - (r : ℝ)))) *
                    BR (r - l) :=
                    mul_le_mul
                      (mul_le_mul_of_nonneg_left
                        (mul_le_mul_of_nonneg_left hpow_le (abs_nonneg _))
                        (Nat.cast_nonneg _))
                      (hBR_bd (r - l) w ⟨hw.1.le, hw.2.le⟩)
                      (norm_nonneg _)
                      (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (abs_nonneg _)
                        (mul_nonneg (by positivity) (Real.rpow_nonneg hw.1.le _))))
                _ = (Nat.choose r l : ℝ) *
                    |∏ i ∈ Finset.range l, (sDecay d - 1 + (k : ℝ) - (i : ℝ))| *
                    (BR (r - l) * (2 : ℝ) ^ ((r - l - 2 : ℕ) : ℝ)) *
                    w ^ (sDecay d + 1 + (k : ℝ) - (r : ℝ)) := by ring
      _ = (∑ l ∈ Finset.range (r + 1), termC l) * w ^ (sDecay d + 1 + (k : ℝ) - (r : ℝ)) :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ C_lo * w ^ (sDecay d + 1 + (k : ℝ) - (r : ℝ)) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hw.1.le _)
          simp only [C_lo]; linarith
  have hhi : ∀ r : ℕ, ∃ C_hi : ℝ, 0 < C_hi ∧ ∀ w ∈ Ici (2 : ℝ),
      ‖iteratedDeriv r u w‖ ≤ C_hi * (Real.exp (-w) * w ^ (sDecay d + (k : ℝ))) := by
    intro r
    obtain ⟨C₁, hC₁, hbd1⟩ := iteratedDeriv_rpow_mul_exp_neg_bound (sDecay d - 1 + (k : ℝ)) r
    obtain ⟨C₂, hC₂, hbd2⟩ := iteratedDeriv_rpow_mul_exp_neg_bound (sDecay d + (k : ℝ)) r
    set C_hi : ℝ := |poleC0 d| * C₁ + |poleC1 d| * C₂ + 1
    have hC_pos : 0 < C_hi := by
      dsimp only [C_hi]
      linarith [mul_nonneg (abs_nonneg (poleC0 d)) hC₁.le, mul_nonneg (abs_nonneg (poleC1 d)) hC₂.le]
    refine ⟨C_hi, hC_pos, fun w hw => ?_⟩
    have hw2 : 2 ≤ w := hw
    have hw1 : 1 ≤ w := by linarith
    have hw_pos : 0 < w := by linarith
    let g₁ : ℝ → ℂ := fun t => ((t ^ (sDecay d - 1 + (k : ℝ)) : ℝ) : ℂ) * (Real.exp (-t) : ℂ)
    let g₂ : ℝ → ℂ := fun t => ((t ^ (sDecay d + (k : ℝ)) : ℝ) : ℂ) * (Real.exp (-t) : ℂ)
    have hev : u =ᶠ[𝓝 w] fun t => (-(poleC0 d : ℂ)) * g₁ t + (-(poleC1 d : ℂ)) * g₂ t := by
      filter_upwards [isOpen_Ioi.mem_nhds (by linarith : (7 / 4 : ℝ) < w)] with t ht
      have ht_pos : 0 < t := by linarith [Set.mem_Ioi.mp ht]
      have hpp : poleProfile d t = 0 := poleProfile_eq_zero_of_gt d ht
      have ht_pow : t ^ (sDecay d - 1 + (k : ℝ)) * t = t ^ (sDecay d + (k : ℝ)) := by
        calc t ^ (sDecay d - 1 + (k : ℝ)) * t
            = t ^ (sDecay d - 1 + (k : ℝ)) * t ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = t ^ (sDecay d - 1 + (k : ℝ) + 1) := (Real.rpow_add ht_pos _ _).symm
          _ = t ^ (sDecay d + (k : ℝ)) := by congr 1; ring
      dsimp only [u, remFC, remF, g₁, g₂]
      rw [hpp, ← ht_pow]
      push_cast
      ring
    have hexp_sm : ContDiffOn ℝ (∞ : WithTop ℕ∞) (fun t : ℝ => (Real.exp (-t) : ℂ)) (Ioi (0 : ℝ)) :=
      (Complex.ofRealCLM.contDiff.comp (Real.contDiff_exp.comp contDiff_neg)).contDiffOn
    have hg₁_sm : ContDiffOn ℝ (∞ : WithTop ℕ∞) (fun t => (-(poleC0 d : ℂ)) * g₁ t) (Ioi (0 : ℝ)) :=
      contDiffOn_const.mul ((contDiffOn_ofReal_rpow _).mul hexp_sm)
    have hg₂_sm : ContDiffOn ℝ (∞ : WithTop ℕ∞) (fun t => (-(poleC1 d : ℂ)) * g₂ t) (Ioi (0 : ℝ)) :=
      contDiffOn_const.mul ((contDiffOn_ofReal_rpow _).mul hexp_sm)
    rw [iteratedDeriv_congr_of_eventuallyEq hev r,
      iteratedDeriv_add_on hg₁_sm hg₂_sm isOpen_Ioi r hw_pos,
      iteratedDeriv_const_mul_any, iteratedDeriv_const_mul_any]
    have hpow_le : w ^ (sDecay d - 1 + (k : ℝ)) ≤ w ^ (sDecay d + (k : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hw1 (by linarith)
    calc ‖-(poleC0 d : ℂ) * iteratedDeriv r g₁ w + -(poleC1 d : ℂ) * iteratedDeriv r g₂ w‖
        ≤ ‖-(poleC0 d : ℂ) * iteratedDeriv r g₁ w‖ + ‖-(poleC1 d : ℂ) * iteratedDeriv r g₂ w‖ :=
          norm_add_le _ _
      _ = |poleC0 d| * ‖iteratedDeriv r g₁ w‖ + |poleC1 d| * ‖iteratedDeriv r g₂ w‖ := by
          simp only [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ |poleC0 d| * (C₁ * (Real.exp (-w) * w ^ (sDecay d - 1 + (k : ℝ)))) +
          |poleC1 d| * (C₂ * (Real.exp (-w) * w ^ (sDecay d + (k : ℝ)))) :=
          add_le_add (mul_le_mul_of_nonneg_left (hbd1 w hw1) (abs_nonneg _))
            (mul_le_mul_of_nonneg_left (hbd2 w hw1) (abs_nonneg _))
      _ ≤ |poleC0 d| * (C₁ * (Real.exp (-w) * w ^ (sDecay d + (k : ℝ)))) +
          |poleC1 d| * (C₂ * (Real.exp (-w) * w ^ (sDecay d + (k : ℝ)))) := by
          gcongr
      _ = (|poleC0 d| * C₁ + |poleC1 d| * C₂) * (Real.exp (-w) * w ^ (sDecay d + (k : ℝ))) := by ring
      _ ≤ C_hi * (Real.exp (-w) * w ^ (sDecay d + (k : ℝ))) := by
          refine mul_le_mul_of_nonneg_right ?_
            (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hw_pos.le _))
          dsimp only [C_hi]; linarith
  have hint_all : ∀ r ≤ M, IntegrableOn (iteratedDeriv r u) (Ioi (0 : ℝ)) volume := by
    intro r hr
    have hunion : Ioo (0 : ℝ) 2 ∪ Ici (2 : ℝ) = Ioi (0 : ℝ) := by
      ext w
      simp only [Set.mem_union, Set.mem_Ioo, Set.mem_Ici, Set.mem_Ioi]
      constructor
      · rintro (⟨h1, _⟩ | h2) <;> linarith
      · intro h
        rcases lt_or_ge w 2 with hlt | hge
        · exact Or.inl ⟨h, hlt⟩
        · exact Or.inr hge
    rw [← hunion]
    have hcont_r : ContinuousOn (iteratedDeriv r u) (Ioi (0 : ℝ)) :=
      (contDiffOn_iteratedDeriv_of_isOpen hu_smooth isOpen_Ioi r).continuousOn
    refine IntegrableOn.union ?_ ?_
    · obtain ⟨C_lo, _, hbd_lo⟩ := hlo r
      have hexp_gt : -1 < sDecay d + 1 + (k : ℝ) - (r : ℝ) := by
        have hrR : (r : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hr
        linarith
      refine ((integrableOn_Ioo_rpow_of_gt_neg_one hexp_gt (by norm_num : (0 : ℝ) < 2)).const_mul C_lo).mono'
        ((hcont_r.mono fun (w : ℝ) (hw : w ∈ Ioo (0 : ℝ) 2) => hw.1).aestronglyMeasurable measurableSet_Ioo) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with w hw
      exact hbd_lo w hw
    · obtain ⟨C_hi, _, hbd_hi⟩ := hhi r
      refine (IntegrableOn.mono_set ((integrableOn_Ioi_exp_neg_mul_rpow (β := sDecay d + (k : ℝ))
        (by linarith [one_le_sDecay hd, Nat.cast_nonneg (α := ℝ) k])).const_mul C_hi)
          (fun (w : ℝ) (hw : w ∈ Ici (2 : ℝ)) => show (0 : ℝ) < w by linarith [Set.mem_Ici.mp hw])).mono'
        ((hcont_r.mono fun (w : ℝ) (hw : w ∈ Ici (2 : ℝ)) => show (0 : ℝ) < w by linarith [Set.mem_Ici.mp hw]).aestronglyMeasurable measurableSet_Ici) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ici] with w hw
      exact hbd_hi w hw
  have h0_all : ∀ r < M, Filter.Tendsto (iteratedDeriv r u) (𝓝[>] 0) (𝓝 0) := by
    intro r hr
    obtain ⟨C_lo, hC_lo, hbd_lo⟩ := hlo r
    set γ : ℝ := sDecay d + 1 + (k : ℝ) - (r : ℝ)
    have hγ_pos : 0 < γ := by
      have hr1 : ((r + 1 : ℕ) : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hr
      push_cast at hr1
      linarith
    rw [tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_nhds]
    intro ε hε
    set δ : ℝ := min 2 ((ε / (2 * C_lo)) ^ γ⁻¹)
    have hδ_pos : 0 < δ := lt_min (by norm_num) (Real.rpow_pos_of_pos (by positivity) _)
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (isOpen_Iio.mem_nhds hδ_pos)] with w hw hw_lt
    have hw_pos : 0 < w := hw
    have hw2 : w < 2 := lt_of_lt_of_le hw_lt (min_le_left _ _)
    have hwδ : w < (ε / (2 * C_lo)) ^ γ⁻¹ := lt_of_lt_of_le hw_lt (min_le_right _ _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
    have hpow_lt : w ^ γ < ε / (2 * C_lo) := by
      have h1 : w ^ γ < ((ε / (2 * C_lo)) ^ γ⁻¹) ^ γ :=
        Real.rpow_lt_rpow hw_pos.le hwδ hγ_pos
      rwa [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hγ_pos.ne', Real.rpow_one] at h1
    have hmul_lt : C_lo * w ^ γ < ε / 2 := by
      have h1 := mul_lt_mul_of_pos_left hpow_lt hC_lo
      have heq : C_lo * (ε / (2 * C_lo)) = ε / 2 := by field_simp [hC_lo.ne']
      rwa [heq] at h1
    calc ‖iteratedDeriv r u w‖ ≤ C_lo * w ^ γ := hbd_lo w ⟨hw_pos, hw2⟩
      _ < ε / 2 := hmul_lt
      _ < ε := by linarith
  have hinf_all : ∀ r < M, Filter.Tendsto (iteratedDeriv r u) Filter.atTop (𝓝 0) := by
    intro r _
    obtain ⟨C_hi, hC_hi, hbd_hi⟩ := hhi r
    rw [tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_nhds]
    intro ε hε
    have htend := (Metric.tendsto_nhds.mp (tendsto_exp_neg_mul_rpow_atTop (sDecay d + (k : ℝ))))
      (ε / (2 * C_hi)) (by positivity)
    filter_upwards [Filter.eventually_ge_atTop (2 : ℝ), htend] with w hw2 hw_small
    have hw_pos : 0 < w := by linarith
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hw_pos.le _))] at hw_small
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
    have hmul : C_hi * (Real.exp (-w) * w ^ (sDecay d + (k : ℝ))) < ε / 2 := by
      have h1 := mul_lt_mul_of_pos_left hw_small hC_hi
      have heq : C_hi * (ε / (2 * C_hi)) = ε / 2 := by field_simp [hC_hi.ne']
      rwa [heq] at h1
    calc ‖iteratedDeriv r u w‖ ≤ C_hi * (Real.exp (-w) * w ^ (sDecay d + (k : ℝ))) := hbd_hi w hw2
      _ < ε / 2 := hmul
      _ < ε := by linarith
  set I_M : ℝ := ∫ w in Ioi (0 : ℝ), ‖iteratedDeriv M u w‖
  have hIM_nn : 0 ≤ I_M := integral_nonneg fun _ => norm_nonneg _
  set C : ℝ := ((2 * Real.pi)⁻¹) ^ M * (I_M + 1)
  have hC_pos : 0 < C := by
    have h1 : 0 < ((2 * Real.pi)⁻¹) ^ M := pow_pos (inv_pos.mpr (by positivity)) M
    have h2 : 0 < I_M + 1 := by linarith
    exact mul_pos h1 h2
  refine ⟨C, hC_pos, fun v hv => ?_⟩
  have hv_pos : 0 < v := lt_of_lt_of_le zero_lt_one hv
  have hcomm : remIntK d k v = ∫ w in Ioi (0 : ℝ), u w * ePhase (v * w) := by
    unfold remIntK
    congr 1; ext w; dsimp only [u]; ring
  rw [hcomm, ibp_Ioi_ePhase_iter hu_smooth M hint_all h0_all hinf_all hv_pos.ne',
    norm_mul, norm_pow, norm_neg, norm_inv]
  have hnorm_den : ‖(2 : ℂ) * (Real.pi : ℂ) * Complex.I * (v : ℂ)‖ = 2 * Real.pi * v := by
    simp [abs_of_pos Real.pi_pos, abs_of_pos hv_pos]
  rw [hnorm_den, mul_inv, mul_pow]
  have hint_norm_le : ‖∫ w in Ioi (0 : ℝ), iteratedDeriv M u w * ePhase (v * w)‖ ≤ I_M := by
    calc ‖∫ w in Ioi (0 : ℝ), iteratedDeriv M u w * ePhase (v * w)‖
        ≤ ∫ w in Ioi (0 : ℝ), ‖iteratedDeriv M u w * ePhase (v * w)‖ :=
          norm_integral_le_integral_norm _
      _ = I_M := by
          congr 1; ext w; rw [norm_mul, norm_ePhase, mul_one]
  have hv_pow_le : (v⁻¹) ^ M ≤ v ^ (-(sDecay d + (k : ℝ) + 1)) := by
    rw [← Real.rpow_natCast v⁻¹ M, Real.inv_rpow hv_pos.le, ← Real.rpow_neg hv_pos.le]
    exact Real.rpow_le_rpow_of_exponent_le hv (by linarith)
  calc ((2 * Real.pi)⁻¹) ^ M * (v⁻¹) ^ M * ‖∫ w in Ioi (0 : ℝ), iteratedDeriv M u w * ePhase (v * w)‖
      ≤ ((2 * Real.pi)⁻¹) ^ M * v ^ (-(sDecay d + (k : ℝ) + 1)) * (I_M + 1) := by
        gcongr
        linarith
    _ = C * v ^ (-(sDecay d + (k : ℝ) + 1)) := by dsimp only [C]; ring

private lemma sigmaHalfNeg_eq_split (d : ℕ) (hd : 3 ≤ d) (v : ℝ) :
    ePhase v * sigmaHalfNeg d v =
      (poleC0 d : ℂ) * (∫ w in Ioi (0 : ℝ), ePhase (v * w) * ((Real.exp (-w) * w ^ (sDecay d - 1) : ℝ) : ℂ)) +
      (poleC1 d : ℂ) * (∫ w in Ioi (0 : ℝ), ePhase (v * w) * ((Real.exp (-w) * w ^ sDecay d : ℝ) : ℂ)) +
      remIntK d 0 v := by
  have hchange : ePhase v * sigmaHalfNeg d v =
      ∫ w in Ioi (0 : ℝ), ePhase (v * w) * (((w ^ (sDecay d - 1) : ℝ) : ℂ) * (poleProfile d w : ℂ)) := by
    unfold sigmaHalfNeg
    rw [mul_left_comm, ← integral_const_mul, ← integral_const_mul]
    rw [← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioi]
    let e : ℝ ≃ₜ ℝ := negLIE.toHomeomorph.trans (Homeomorph.addRight (1 : ℝ))
    have hmp : MeasurePreserving e volume volume :=
      (measurePreserving_add_right (volume : Measure ℝ) (1 : ℝ)).comp negLIE.measurePreserving
    have hcomp := hmp.integral_comp e.measurableEmbedding
      ((Ioo (-1 : ℝ) 1).indicator (fun t : ℝ =>
        (omegaSphere d : ℂ) * (ePhase v *
          (ePhase (-v * t) * (((1 - t ^ 2) ^ (sDecay d - 1) * (phiNeg t + phiMid t / 2) : ℝ) : ℂ)))))
    rw [← hcomp]
    congr 1
    ext w
    have hew : e w = 1 - w := by
      change -w + 1 = 1 - w
      ring
    rw [hew]
    have hmem : (1 - w ∈ Ioo (-1 : ℝ) 1) ↔ w ∈ Ioo (0 : ℝ) 2 := by
      simp only [Set.mem_Ioo]
      constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
    by_cases hw : w ∈ Ioo (0 : ℝ) 2
    · have hw_pos : w ∈ Ioi (0 : ℝ) := hw.1
      rw [Set.indicator_of_mem (hmem.mpr hw), Set.indicator_of_mem hw_pos]
      have hfac : 1 - (1 - w) ^ 2 = w * (2 - w) := by ring
      have hpow : (1 - (1 - w) ^ 2) ^ (sDecay d - 1) = w ^ (sDecay d - 1) * (2 - w) ^ (sDecay d - 1) := by
        rw [hfac, Real.mul_rpow hw.1.le (by linarith [hw.2])]
      have heph : ePhase v * ePhase (-v * (1 - w)) = ePhase (v * w) := by
        rw [← ePhase_add]; congr 1; ring
      dsimp only [poleProfile]
      rw [if_pos hw.2, hpow]
      calc (omegaSphere d : ℂ) * (ePhase v * (ePhase (-v * (1 - w)) *
            (((w ^ (sDecay d - 1) * (2 - w) ^ (sDecay d - 1) *
              (phiNeg (1 - w) + phiMid (1 - w) / 2) : ℝ) : ℂ))))
          = (ePhase v * ePhase (-v * (1 - w))) *
              (((w ^ (sDecay d - 1) : ℝ) : ℂ) *
                (((omegaSphere d * (2 - w) ^ (sDecay d - 1) *
                  (phiNeg (1 - w) + phiMid (1 - w) / 2) : ℝ) : ℂ))) := by push_cast; ring
        _ = ePhase (v * w) * (((w ^ (sDecay d - 1) : ℝ) : ℂ) *
              (((omegaSphere d * (2 - w) ^ (sDecay d - 1) *
                (phiNeg (1 - w) + phiMid (1 - w) / 2) : ℝ) : ℂ))) := by rw [heph]
    · rw [Set.indicator_of_notMem (mt hmem.mp hw)]
      by_cases hw_pos : w ∈ Ioi (0 : ℝ)
      · rw [Set.indicator_of_mem hw_pos]
        have hw2 : 2 ≤ w := by
          by_contra hlt
          exact hw ⟨hw_pos, not_le.mp hlt⟩
        have hpp : poleProfile d w = 0 := poleProfile_eq_zero_of_gt d (by linarith)
        simp [hpp]
      · rw [Set.indicator_of_notMem hw_pos]
  rw [hchange]
  let f₁ : ℝ → ℂ := fun w =>
    (poleC0 d : ℂ) * (ePhase (v * w) * ((Real.exp (-w) * w ^ (sDecay d - 1) : ℝ) : ℂ))
  let f₂ : ℝ → ℂ := fun w =>
    (poleC1 d : ℂ) * (ePhase (v * w) * ((Real.exp (-w) * w ^ sDecay d : ℝ) : ℂ))
  let f₃ : ℝ → ℂ := fun w =>
    ePhase (v * w) * (((w ^ (sDecay d - 1 + ((0 : ℕ) : ℝ)) : ℝ) : ℂ) * remFC d w)
  have hint1 : IntegrableOn f₁ (Ioi (0 : ℝ)) volume := by
    have hcont : ContinuousOn f₁ (Ioi (0 : ℝ)) :=
      continuousOn_const.mul ((continuous_ePhase_mul v).continuousOn.mul
        (Complex.continuous_ofReal.continuousOn.comp
          ((Real.continuous_exp.comp continuous_neg).continuousOn.mul
            (fun w hw => (Real.continuousAt_rpow_const w (sDecay d - 1) (Or.inl hw.ne')).continuousWithinAt))
          (fun _ _ => Set.mem_univ _)))
    refine ((integrableOn_Ioi_exp_neg_mul_rpow (β := sDecay d - 1) (by linarith [one_le_sDecay hd])).const_mul |poleC0 d|).mono'
      (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw
    dsimp only [f₁]
    rw [norm_mul, norm_mul, norm_ePhase, one_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hw.le _))]
  have hint2 : IntegrableOn f₂ (Ioi (0 : ℝ)) volume := by
    have hcont : ContinuousOn f₂ (Ioi (0 : ℝ)) :=
      continuousOn_const.mul ((continuous_ePhase_mul v).continuousOn.mul
        (Complex.continuous_ofReal.continuousOn.comp
          ((Real.continuous_exp.comp continuous_neg).continuousOn.mul
            (fun w hw => (Real.continuousAt_rpow_const w (sDecay d) (Or.inl hw.ne')).continuousWithinAt))
          (fun _ _ => Set.mem_univ _)))
    refine ((integrableOn_Ioi_exp_neg_mul_rpow (β := sDecay d) (by linarith [one_le_sDecay hd])).const_mul |poleC1 d|).mono'
      (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw
    dsimp only [f₂]
    rw [norm_mul, norm_mul, norm_ePhase, one_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hw.le _))]
  have hint3 : IntegrableOn f₃ (Ioi (0 : ℝ)) volume := by
    have hcont : ContinuousOn f₃ (Ioi (0 : ℝ)) :=
      (continuous_ePhase_mul v).continuousOn.mul
        ((Complex.continuous_ofReal.continuousOn.comp
          (fun (w : ℝ) (hw : w ∈ Ioi (0 : ℝ)) => (Real.continuousAt_rpow_const w _ (Or.inl hw.ne')).continuousWithinAt)
          (fun _ _ => Set.mem_univ _)).mul (remFC_smooth d).continuous.continuousOn)
    refine (remIntK_norm_integrable d hd 0).mono'
      (hcont.aestronglyMeasurable measurableSet_Ioi) (Filter.Eventually.of_forall fun w => ?_)
    dsimp only [f₃]
    rw [norm_mul, norm_ePhase, one_mul]
  have hsum_eq : ∀ w ∈ Ioi (0 : ℝ),
      ePhase (v * w) * (((w ^ (sDecay d - 1) : ℝ) : ℂ) * (poleProfile d w : ℂ)) =
        f₁ w + f₂ w + f₃ w := by
    intro w hw
    have hw_pos : 0 < w := hw
    have hw_pow : w ^ (sDecay d - 1) * w = w ^ sDecay d := by
      calc w ^ (sDecay d - 1) * w = w ^ (sDecay d - 1) * w ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = w ^ (sDecay d - 1 + 1) := (Real.rpow_add hw_pos _ _).symm
        _ = w ^ sDecay d := by ring_nf
    dsimp only [f₁, f₂, f₃, remFC, remF]
    simp only [Nat.cast_zero, add_zero]
    rw [← hw_pow]
    push_cast
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hsum_eq]
  have h12 : IntegrableOn (fun w => f₁ w + f₂ w) (Ioi (0 : ℝ)) volume := hint1.add hint2
  rw [integral_add h12 hint3, integral_add hint1 hint2]
  dsimp only [f₁, f₂, f₃]
  rw [integral_const_mul, integral_const_mul]
  rfl

private lemma bNeg_asymp_bound (d : ℕ) (hd : 3 ≤ d) (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ v : ℝ, 1 ≤ v →
      ‖iteratedDeriv j (fun t => bNeg d t - ePhase (((d : ℝ) - 1) / 8)) v‖ ≤
        C * v ^ (-1 - (j : ℝ)) := by
  let s : ℝ := sDecay d
  have hs_pos : 0 < s := sDecay_pos hd
  have hs1 : 1 ≤ s := one_le_sDecay hd
  let c : ℝ := (2 * Real.pi)⁻¹
  have hc_pos : 0 < c := inv_pos.mpr (by positivity)
  let h₀ : ℝ → ℂ := fun u =>
    ePhase (((d : ℝ) - 1) / 8) *
      ((((1 + u ^ 2) ^ (-s / 2) : ℝ) : ℂ) *
        Complex.exp (((-(s * Real.arctan u) : ℝ) : ℂ) * Complex.I) - 1)
  let h₁ : ℝ → ℂ := fun u =>
    ((poleC1 d * Real.Gamma (s + 1) * (2 * Real.pi) ^ (-s) : ℝ) : ℂ) *
      Complex.exp ((((s + 1) * (Real.pi / 2) : ℝ) : ℂ) * Complex.I) * (u : ℂ) *
      (((1 + u ^ 2) ^ (-(s + 1) / 2) : ℝ) : ℂ) *
      Complex.exp (((-((s + 1) * Real.arctan u) : ℝ) : ℂ) * Complex.I)
  have hrpow_sq_smooth : ∀ α : ℝ,
      ContDiff ℝ (∞ : WithTop ℕ∞) (fun u : ℝ => (((1 + u ^ 2) ^ α : ℝ) : ℂ)) := by
    intro α
    refine Complex.ofRealCLM.contDiff.comp ?_
    rw [contDiff_iff_contDiffAt]
    intro u
    exact (Real.contDiffAt_rpow_const_of_ne (show 1 + u ^ 2 ≠ 0 by positivity)).comp u
      (contDiff_const.add (contDiff_id.pow 2)).contDiffAt
  have hh₀_smooth : ContDiff ℝ (∞ : WithTop ℕ∞) h₀ :=
    contDiff_const.mul
      (((hrpow_sq_smooth (-s / 2)).mul
        (contDiff_exp_I_mul_real.comp ((contDiff_const.mul contDiff_arctan_infty).neg))).sub
        contDiff_const)
  have hh₁_smooth : ContDiff ℝ (∞ : WithTop ℕ∞) h₁ :=
    ((((contDiff_const.mul contDiff_const).mul Complex.ofRealCLM.contDiff).mul
      (hrpow_sq_smooth (-(s + 1) / 2))).mul
      (contDiff_exp_I_mul_real.comp ((contDiff_const.mul contDiff_arctan_infty).neg)))
  have hh₀_zero : h₀ 0 = 0 := by
    simp [h₀, Real.arctan_zero]
  have hh₁_zero : h₁ 0 = 0 := by
    simp [h₁]
  obtain ⟨C₁, hC₁, hbd₁⟩ := iteratedDeriv_comp_inv_bound c hc_pos j h₀ hh₀_smooth hh₀_zero
  obtain ⟨C₂, hC₂, hbd₂⟩ := iteratedDeriv_comp_inv_bound c hc_pos j h₁ hh₁_smooth hh₁_zero
  have hrem_bd : ∀ k : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ v : ℝ, 1 ≤ v →
      ‖remIntK d k v‖ ≤ C * v ^ (-(s + (k : ℝ) + 1)) := fun k => remIntK_bound d hd k
  choose Cr hCr_pos hCr_bd using hrem_bd
  let C₃ : ℝ := 1 + ∑ k ∈ Finset.range (j + 1),
    (Nat.choose j k : ℝ) * |∏ i ∈ Finset.range k, (s - (i : ℝ))| *
      (2 * Real.pi) ^ (j - k) * Cr (j - k)
  have hC₃_pos : 0 < C₃ := by
    have hnn : 0 ≤ ∑ k ∈ Finset.range (j + 1),
        (Nat.choose j k : ℝ) * |∏ i ∈ Finset.range k, (s - (i : ℝ))| *
          (2 * Real.pi) ^ (j - k) * Cr (j - k) :=
      Finset.sum_nonneg fun k _ =>
        mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _)) (by positivity))
          (hCr_pos (j - k)).le
    linarith
  have hbd₃ : ∀ v : ℝ, 1 ≤ v →
      ‖iteratedDeriv j (fun t => ((t ^ s : ℝ) : ℂ) * remIntK d 0 t) v‖ ≤
        C₃ * v ^ (-1 - (j : ℝ)) := by
    intro v hv
    have hv_pos : 0 < v := lt_of_lt_of_le zero_lt_one hv
    obtain ⟨hrem_sm, hrem_deriv⟩ := contDiff_remIntK d hd
    rw [iteratedDeriv_mul_on (contDiffOn_ofReal_rpow s) hrem_sm.contDiffOn isOpen_Ioi j hv_pos]
    calc ‖∑ k ∈ Finset.range (j + 1),
          (Nat.choose j k : ℂ) * iteratedDeriv k (fun t : ℝ => ((t ^ s : ℝ) : ℂ)) v *
            iteratedDeriv (j - k) (remIntK d 0) v‖
        ≤ ∑ k ∈ Finset.range (j + 1),
            ‖(Nat.choose j k : ℂ) * iteratedDeriv k (fun t : ℝ => ((t ^ s : ℝ) : ℂ)) v *
              iteratedDeriv (j - k) (remIntK d 0) v‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.range (j + 1),
            ((Nat.choose j k : ℝ) * |∏ i ∈ Finset.range k, (s - (i : ℝ))| *
              (2 * Real.pi) ^ (j - k) * Cr (j - k)) * v ^ (-1 - (j : ℝ)) := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hkj : k ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          have h2pi : ‖(2 : ℂ) * (Real.pi : ℂ) * Complex.I‖ = 2 * Real.pi := by
            simp [abs_of_pos Real.pi_pos]
          rw [iteratedDeriv_ofReal_rpow k s hv_pos, hrem_deriv (j - k) v, norm_mul, norm_mul,
            norm_mul, norm_mul, norm_pow, h2pi, Complex.norm_natCast, Complex.norm_real,
            Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg (Real.rpow_nonneg hv_pos.le _)]
          have hexp : v ^ (s - (k : ℝ)) * v ^ (-(s + ((j - k : ℕ) : ℝ) + 1)) =
              v ^ (-1 - (j : ℝ)) := by
            rw [← Real.rpow_add hv_pos, Nat.cast_sub hkj]
            congr 1; ring
          calc (Nat.choose j k : ℝ) *
                (|∏ i ∈ Finset.range k, (s - (i : ℝ))| * v ^ (s - (k : ℝ))) *
                ((2 * Real.pi) ^ (j - k) * ‖remIntK d (j - k) v‖)
              ≤ (Nat.choose j k : ℝ) *
                (|∏ i ∈ Finset.range k, (s - (i : ℝ))| * v ^ (s - (k : ℝ))) *
                ((2 * Real.pi) ^ (j - k) * (Cr (j - k) * v ^ (-(s + ((j - k : ℕ) : ℝ) + 1)))) := by
                gcongr
                exact hCr_bd (j - k) v hv
            _ = ((Nat.choose j k : ℝ) * |∏ i ∈ Finset.range k, (s - (i : ℝ))| *
                  (2 * Real.pi) ^ (j - k) * Cr (j - k)) *
                (v ^ (s - (k : ℝ)) * v ^ (-(s + ((j - k : ℕ) : ℝ) + 1))) := by ring
            _ = ((Nat.choose j k : ℝ) * |∏ i ∈ Finset.range k, (s - (i : ℝ))| *
                  (2 * Real.pi) ^ (j - k) * Cr (j - k)) * v ^ (-1 - (j : ℝ)) := by rw [hexp]
      _ = (∑ k ∈ Finset.range (j + 1),
            (Nat.choose j k : ℝ) * |∏ i ∈ Finset.range k, (s - (i : ℝ))| *
              (2 * Real.pi) ^ (j - k) * Cr (j - k)) * v ^ (-1 - (j : ℝ)) := (Finset.sum_mul _ _ _).symm
      _ ≤ C₃ * v ^ (-1 - (j : ℝ)) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hv_pos.le _)
          simp only [C₃]; linarith
  have hdecomp_on : ∀ t : ℝ, 0 < t →
      bNeg d t - ePhase (((d : ℝ) - 1) / 8) =
        h₀ (c / t) + h₁ (c / t) + ((t ^ s : ℝ) : ℂ) * remIntK d 0 t := by
    intro t ht
    unfold bNeg
    have hlap1 := laplace_rpow_eq hs1 t
    have hlap2 := laplace_rpow_eq (by linarith : 1 ≤ s + 1) t
    rw [add_sub_cancel_right] at hlap2
    rw [mul_assoc, sigmaHalfNeg_eq_split d hd t, hlap1, hlap2]
    have h2pit_pos : 0 < 2 * Real.pi * t := by positivity
    have hu_eq : c / t = (2 * Real.pi * t)⁻¹ := by
      dsimp only [c]
      field_simp [Real.pi_ne_zero, ht.ne']
    have hpow_fac : ∀ α : ℝ,
        (2 * Real.pi * t) ^ α * (1 + (2 * Real.pi * t) ^ 2) ^ (-α / 2) =
          (1 + (c / t) ^ 2) ^ (-α / 2) := by
      intro α
      rw [hu_eq]
      have h1 : 1 + (2 * Real.pi * t) ^ 2 = (2 * Real.pi * t) ^ 2 * (1 + ((2 * Real.pi * t)⁻¹) ^ 2) := by
        field_simp [h2pit_pos.ne']
        ring
      rw [h1, Real.mul_rpow (sq_nonneg _) (by positivity),
        ← Real.rpow_natCast (2 * Real.pi * t) 2, ← Real.rpow_mul h2pit_pos.le,
        ← mul_assoc, ← Real.rpow_add h2pit_pos]
      have h0 : α + ((2 : ℕ) : ℝ) * (-α / 2) = 0 := by norm_num; ring
      rw [h0, Real.rpow_zero, one_mul]
    have hatan_eq : Real.arctan (2 * Real.pi * t) = Real.pi / 2 - Real.arctan (c / t) := by
      rw [hu_eq]
      linarith [arctan_add_arctan_inv h2pit_pos]
    have hexp_split : ∀ α : ℝ,
        Complex.exp (((α * Real.arctan (2 * Real.pi * t) : ℝ) : ℂ) * Complex.I) =
          Complex.exp (((α * (Real.pi / 2) : ℝ) : ℂ) * Complex.I) *
            Complex.exp (((-(α * Real.arctan (c / t)) : ℝ) : ℂ) * Complex.I) := by
      intro α
      rw [← Complex.exp_add, hatan_eq]
      congr 1; push_cast; ring
    have heph_eq : Complex.exp (((s * (Real.pi / 2) : ℝ) : ℂ) * Complex.I) =
        ePhase (((d : ℝ) - 1) / 8) := by
      unfold ePhase
      congr 1
      dsimp only [s, sDecay]
      push_cast; ring
    have hc0_gamma : poleC0 d * Real.Gamma s = (2 * Real.pi) ^ s := by
      dsimp only [poleC0, s]
      rw [omegaSphere_eq_gamma d hd]
      have hG_ne : Real.Gamma (sDecay d) ≠ 0 := (Real.Gamma_pos_of_pos hs_pos).ne'
      have h2pow : (2 : ℝ) * (2 : ℝ) ^ (sDecay d - 1) = (2 : ℝ) ^ sDecay d := by
        calc (2 : ℝ) * (2 : ℝ) ^ (sDecay d - 1)
            = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (sDecay d - 1) := by rw [Real.rpow_one]
          _ = (2 : ℝ) ^ (1 + (sDecay d - 1)) := (Real.rpow_add (by norm_num) _ _).symm
          _ = (2 : ℝ) ^ sDecay d := by ring_nf
      calc 2 * Real.pi ^ sDecay d / Real.Gamma (sDecay d) * (2 : ℝ) ^ (sDecay d - 1) * Real.Gamma (sDecay d)
          = (2 * (2 : ℝ) ^ (sDecay d - 1)) * Real.pi ^ sDecay d *
              (Real.Gamma (sDecay d) / Real.Gamma (sDecay d)) := by ring
        _ = (2 : ℝ) ^ sDecay d * Real.pi ^ sDecay d * 1 := by rw [h2pow, div_self hG_ne]
        _ = (2 * Real.pi) ^ sDecay d := by rw [mul_one, ← Real.mul_rpow (by norm_num) Real.pi_pos.le]
    have hterm0 : ((t ^ s : ℝ) : ℂ) * ((poleC0 d : ℂ) *
        ((Real.Gamma s : ℂ) * (((1 + (2 * Real.pi * t) ^ 2) ^ (-s / 2) : ℝ) : ℂ) *
          Complex.exp (((s * Real.arctan (2 * Real.pi * t) : ℝ) : ℂ) * Complex.I))) -
        ePhase (((d : ℝ) - 1) / 8) = h₀ (c / t) := by
      have hreal_part : t ^ s * (poleC0 d * Real.Gamma s) * (1 + (2 * Real.pi * t) ^ 2) ^ (-s / 2) =
          (1 + (c / t) ^ 2) ^ (-s / 2) := by
        rw [hc0_gamma, mul_comm (t ^ s), ← Real.mul_rpow (by positivity) ht.le]
        exact hpow_fac s
      dsimp only [h₀]
      rw [hexp_split s, heph_eq]
      calc ((t ^ s : ℝ) : ℂ) * ((poleC0 d : ℂ) *
            ((Real.Gamma s : ℂ) * (((1 + (2 * Real.pi * t) ^ 2) ^ (-s / 2) : ℝ) : ℂ) *
              (ePhase (((d : ℝ) - 1) / 8) *
                Complex.exp (((-(s * Real.arctan (c / t)) : ℝ) : ℂ) * Complex.I)))) -
            ePhase (((d : ℝ) - 1) / 8)
          = ePhase (((d : ℝ) - 1) / 8) *
              ((((t ^ s * (poleC0 d * Real.Gamma s) * (1 + (2 * Real.pi * t) ^ 2) ^ (-s / 2) : ℝ) : ℂ)) *
                Complex.exp (((-(s * Real.arctan (c / t)) : ℝ) : ℂ) * Complex.I) - 1) := by
              push_cast; ring
        _ = ePhase (((d : ℝ) - 1) / 8) *
              ((((1 + (c / t) ^ 2) ^ (-s / 2) : ℝ) : ℂ) *
                Complex.exp (((-(s * Real.arctan (c / t)) : ℝ) : ℂ) * Complex.I) - 1) := by
              rw [hreal_part]
    have hterm1 : ((t ^ s : ℝ) : ℂ) * ((poleC1 d : ℂ) *
        ((Real.Gamma (s + 1) : ℂ) * (((1 + (2 * Real.pi * t) ^ 2) ^ (-(s + 1) / 2) : ℝ) : ℂ) *
          Complex.exp ((((s + 1) * Real.arctan (2 * Real.pi * t) : ℝ) : ℂ) * Complex.I))) =
        h₁ (c / t) := by
      have hts : t ^ s = (2 * Real.pi) ^ (-s) * (c / t) * (2 * Real.pi * t) ^ (s + 1) := by
        rw [hu_eq, Real.mul_rpow (by positivity) ht.le, Real.rpow_add (by positivity : 0 < 2 * Real.pi),
          Real.rpow_add ht, Real.rpow_one, Real.rpow_one]
        have h2pi_c : (2 * Real.pi) ^ (-s) * (2 * Real.pi) ^ s = 1 := by
          rw [← Real.rpow_add (by positivity), neg_add_cancel, Real.rpow_zero]
        calc t ^ s = 1 * 1 * t ^ s := by ring
          _ = ((2 * Real.pi) ^ (-s) * (2 * Real.pi) ^ s) *
                ((2 * Real.pi * t)⁻¹ * (2 * Real.pi * t)) * t ^ s := by
                rw [h2pi_c, inv_mul_cancel₀ h2pit_pos.ne']
          _ = (2 * Real.pi) ^ (-s) * (2 * Real.pi * t)⁻¹ *
                (((2 * Real.pi) ^ s * (2 * Real.pi)) * (t ^ s * t)) := by ring
      have hreal_part : t ^ s * (1 + (2 * Real.pi * t) ^ 2) ^ (-(s + 1) / 2) =
          (2 * Real.pi) ^ (-s) * (c / t) * (1 + (c / t) ^ 2) ^ (-(s + 1) / 2) := by
        rw [hts, mul_assoc, hpow_fac (s + 1)]
      dsimp only [h₁]
      rw [hexp_split (s + 1)]
      calc ((t ^ s : ℝ) : ℂ) * ((poleC1 d : ℂ) *
            ((Real.Gamma (s + 1) : ℂ) * (((1 + (2 * Real.pi * t) ^ 2) ^ (-(s + 1) / 2) : ℝ) : ℂ) *
              (Complex.exp ((((s + 1) * (Real.pi / 2) : ℝ) : ℂ) * Complex.I) *
                Complex.exp (((-((s + 1) * Real.arctan (c / t)) : ℝ) : ℂ) * Complex.I))))
          = (poleC1 d : ℂ) * (Real.Gamma (s + 1) : ℂ) *
              (((t ^ s * (1 + (2 * Real.pi * t) ^ 2) ^ (-(s + 1) / 2) : ℝ) : ℂ)) *
              Complex.exp ((((s + 1) * (Real.pi / 2) : ℝ) : ℂ) * Complex.I) *
              Complex.exp (((-((s + 1) * Real.arctan (c / t)) : ℝ) : ℂ) * Complex.I) := by
              push_cast; ring
        _ = (poleC1 d : ℂ) * (Real.Gamma (s + 1) : ℂ) *
              ((((2 * Real.pi) ^ (-s) * (c / t) * (1 + (c / t) ^ 2) ^ (-(s + 1) / 2) : ℝ) : ℂ)) *
              Complex.exp ((((s + 1) * (Real.pi / 2) : ℝ) : ℂ) * Complex.I) *
              Complex.exp (((-((s + 1) * Real.arctan (c / t)) : ℝ) : ℂ) * Complex.I) := by
              rw [hreal_part]
        _ = ((poleC1 d * Real.Gamma (s + 1) * (2 * Real.pi) ^ (-s) : ℝ) : ℂ) *
              Complex.exp ((((s + 1) * (Real.pi / 2) : ℝ) : ℂ) * Complex.I) * ((c / t : ℝ) : ℂ) *
              (((1 + (c / t) ^ 2) ^ (-(s + 1) / 2) : ℝ) : ℂ) *
              Complex.exp (((-((s + 1) * Real.arctan (c / t)) : ℝ) : ℂ) * Complex.I) := by
              push_cast; ring
    have hs1_sub : s + 1 - 1 = s := by ring
    simp only [s, hs1_sub] at hterm0 hterm1 ⊢
    linear_combination hterm0 + hterm1
  refine ⟨C₁ + C₂ + C₃, by linarith, fun v hv => ?_⟩
  have hv_pos : 0 < v := lt_of_lt_of_le zero_lt_one hv
  have hf1_sm : ContDiffOn ℝ (∞ : WithTop ℕ∞) (fun t => h₀ (c / t)) (Ioi (0 : ℝ)) :=
    hh₀_smooth.contDiffOn.comp
      (contDiffOn_const.div contDiffOn_id fun t (ht : 0 < t) => ht.ne') (fun _ _ => Set.mem_univ _)
  have hf2_sm : ContDiffOn ℝ (∞ : WithTop ℕ∞) (fun t => h₁ (c / t)) (Ioi (0 : ℝ)) :=
    hh₁_smooth.contDiffOn.comp
      (contDiffOn_const.div contDiffOn_id fun t (ht : 0 < t) => ht.ne') (fun _ _ => Set.mem_univ _)
  have hf3_sm : ContDiffOn ℝ (∞ : WithTop ℕ∞) (fun t => ((t ^ s : ℝ) : ℂ) * remIntK d 0 t) (Ioi (0 : ℝ)) :=
    (contDiffOn_ofReal_rpow s).mul (contDiff_remIntK d hd).1.contDiffOn
  have hev : (fun t => bNeg d t - ePhase (((d : ℝ) - 1) / 8)) =ᶠ[𝓝 v]
      fun t => (h₀ (c / t) + h₁ (c / t)) + ((t ^ s : ℝ) : ℂ) * remIntK d 0 t := by
    filter_upwards [isOpen_Ioi.mem_nhds hv_pos] with t ht
    exact hdecomp_on t ht
  rw [iteratedDeriv_congr_of_eventuallyEq hev j,
    iteratedDeriv_add_on (hf1_sm.add hf2_sm) hf3_sm isOpen_Ioi j hv_pos,
    iteratedDeriv_add_on hf1_sm hf2_sm isOpen_Ioi j hv_pos]
  calc ‖iteratedDeriv j (fun t => h₀ (c / t)) v + iteratedDeriv j (fun t => h₁ (c / t)) v +
        iteratedDeriv j (fun t => ((t ^ s : ℝ) : ℂ) * remIntK d 0 t) v‖
      ≤ ‖iteratedDeriv j (fun t => h₀ (c / t)) v + iteratedDeriv j (fun t => h₁ (c / t)) v‖ +
          ‖iteratedDeriv j (fun t => ((t ^ s : ℝ) : ℂ) * remIntK d 0 t) v‖ := norm_add_le _ _
    _ ≤ ‖iteratedDeriv j (fun t => h₀ (c / t)) v‖ + ‖iteratedDeriv j (fun t => h₁ (c / t)) v‖ +
          ‖iteratedDeriv j (fun t => ((t ^ s : ℝ) : ℂ) * remIntK d 0 t) v‖ :=
        add_le_add (norm_add_le _ _) le_rfl
    _ ≤ C₁ * v ^ (-1 - (j : ℝ)) + C₂ * v ^ (-1 - (j : ℝ)) + C₃ * v ^ (-1 - (j : ℝ)) :=
        add_le_add (add_le_add (hbd₁ v hv) (hbd₂ v hv)) (hbd₃ v hv)
    _ = (C₁ + C₂ + C₃) * v ^ (-1 - (j : ℝ)) := by ring

/-- **Lemma 2.1 (`lem:sigma-expansion`)**: Smooth stationary-phase expansion of
`widehat(σ_r)(ξ)` with explicit nonzero leading coefficients `b_{±,0} = e(∓(d-1)/8)`. -/
theorem lem_2_1_sigma_expansion (d : ℕ) (hd : 3 ≤ d) :
    SigmaExpansionProp d := by
  refine ⟨bPos d, bNeg d, ?_, contDiffOn_bNeg d hd, ?_, ?_, ?_⟩
  · have hcomp : bPos d = (Complex.conjCLE : ℂ →L[ℝ] ℂ) ∘ bNeg d := by
      ext v
      simp [bPos, Function.comp_def]
    rw [hcomp]
    exact Complex.conjCLE.toContinuousLinearMap.contDiff.comp_contDiffOn (contDiffOn_bNeg d hd)
  · intro r hr ξ hξ
    rw [sphereFT_eq_sum d hd r hr ξ hξ]
    set v := r * ‖ξ‖
    have hpos_term : ePhase v * bPos d v = ((v ^ sDecay d : ℝ) : ℂ) * sigmaHalfPos d v := by
      rw [bPos, bNeg, map_mul, map_mul, Complex.conj_ofReal, ePhase_conj,
        ← sigmaHalfPos_eq_conj_sigmaHalfNeg]
      calc ePhase v * (((v ^ sDecay d : ℝ) : ℂ) * ePhase (-v) * sigmaHalfPos d v)
          = ((v ^ sDecay d : ℝ) : ℂ) * (ePhase v * ePhase (-v)) * sigmaHalfPos d v := by ring
        _ = ((v ^ sDecay d : ℝ) : ℂ) * sigmaHalfPos d v := by rw [ePhase_add_neg, mul_one]
    have hneg_term : ePhase (-v) * bNeg d v = ((v ^ sDecay d : ℝ) : ℂ) * sigmaHalfNeg d v := by
      rw [bNeg]
      calc ePhase (-v) * (((v ^ sDecay d : ℝ) : ℂ) * ePhase v * sigmaHalfNeg d v)
          = ((v ^ sDecay d : ℝ) : ℂ) * (ePhase (-v) * ePhase v) * sigmaHalfNeg d v := by ring
        _ = ((v ^ sDecay d : ℝ) : ℂ) * sigmaHalfNeg d v := by rw [ePhase_neg_add, mul_one]
    rw [hpos_term, hneg_term, ← mul_add, ← mul_assoc]
    congr 1
    rw [← Complex.ofReal_mul, rpow_sDecay_cancel hd hr (norm_pos_iff.mpr hξ)]
  · intro j
    obtain ⟨C₁, hC₁, h1⟩ := bNeg_small_v_bound d hd j
    obtain ⟨C₂, hC₂, h2⟩ := bNeg_asymp_bound d hd j
    refine ⟨max C₁ (C₂ + 1), lt_of_lt_of_le hC₁ (le_max_left _ _), fun v hv => ?_⟩
    have hneg_bd : ‖iteratedDeriv j (bNeg d) v‖ ≤ max C₁ (C₂ + 1) * v ^ (-(j : ℝ)) := by
      rcases le_total v 1 with hv1 | hv1
      · calc ‖iteratedDeriv j (bNeg d) v‖
            ≤ C₁ * v ^ (-(j : ℝ)) := h1 v hv hv1
          _ ≤ max C₁ (C₂ + 1) * v ^ (-(j : ℝ)) :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hv.le _)
      · cases j with
        | zero =>
          have h0 := h2 v hv1
          simp only [iteratedDeriv_zero, Nat.cast_zero, sub_zero, neg_zero, Real.rpow_zero,
            mul_one] at h0 ⊢
          have hv_neg : v ^ (-1 : ℝ) ≤ 1 :=
            Real.rpow_le_one_of_one_le_of_nonpos hv1 (by norm_num)
          calc ‖bNeg d v‖
              = ‖(bNeg d v - ePhase (((d : ℝ) - 1) / 8)) + ePhase (((d : ℝ) - 1) / 8)‖ := by
                ring_nf
            _ ≤ ‖bNeg d v - ePhase (((d : ℝ) - 1) / 8)‖ + ‖ePhase (((d : ℝ) - 1) / 8)‖ :=
                norm_add_le _ _
            _ ≤ C₂ * v ^ (-1 : ℝ) + 1 := by
                rw [norm_ePhase]
                linarith
            _ ≤ C₂ * 1 + 1 := by
                have := mul_le_mul_of_nonneg_left hv_neg hC₂.le
                linarith
            _ ≤ max C₁ (C₂ + 1) := by
                linarith [le_max_right C₁ (C₂ + 1)]
        | succ k =>
          have hpos_j : 0 < k + 1 := Nat.succ_pos k
          rw [← iteratedDeriv_sub_const_of_pos hpos_j (bNeg d) (ePhase (((d : ℝ) - 1) / 8)) v]
          have hexp : v ^ (-1 - ((k + 1 : ℕ) : ℝ)) ≤ v ^ (-((k + 1 : ℕ) : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le hv1 (by linarith)
          calc ‖iteratedDeriv (k + 1) (fun t => bNeg d t - ePhase (((d : ℝ) - 1) / 8)) v‖
              ≤ C₂ * v ^ (-1 - ((k + 1 : ℕ) : ℝ)) := h2 v hv1
            _ ≤ C₂ * v ^ (-((k + 1 : ℕ) : ℝ)) :=
                mul_le_mul_of_nonneg_left hexp hC₂.le
            _ ≤ max C₁ (C₂ + 1) * v ^ (-((k + 1 : ℕ) : ℝ)) :=
                mul_le_mul_of_nonneg_right (by linarith [le_max_right C₁ (C₂ + 1)])
                  (Real.rpow_nonneg hv.le _)
    refine ⟨?_, hneg_bd⟩
    have hnorm_eq : ‖iteratedDeriv j (bPos d) v‖ = ‖iteratedDeriv j (bNeg d) v‖ := by
      rw [show bPos d = fun t => starRingEnd ℂ (bNeg d t) from rfl,
        iteratedDeriv_conj, starRingEnd_apply, norm_star]
    rw [hnorm_eq]
    exact hneg_bd
  · intro j
    obtain ⟨C, hC, hbd⟩ := bNeg_asymp_bound d hd j
    refine ⟨C, hC, fun v hv => ?_⟩
    refine ⟨?_, hbd v hv⟩
    have hfun : (fun t => bPos d t - ePhase (-((d : ℝ) - 1) / 8)) =
        fun t => starRingEnd ℂ (bNeg d t - ePhase (((d : ℝ) - 1) / 8)) := by
      ext t
      rw [map_sub, ePhase_conj, neg_div]
      rfl
    rw [hfun, iteratedDeriv_conj, starRingEnd_apply, norm_star]
    exact hbd v hv

/-! ### Part 2: Half-Wave Atom Asymptotics (Lemma 2.2) -/

private lemma halfWaveAtom_eq_translate {d : ℕ} (χ : ℝ → ℂ) (P : Param d) (x : Space d) :
    halfWaveAtom χ P x = halfWaveAtom χ (0, P.2) (x - P.1) := by
  unfold halfWaveAtom invFourierTransform
  congr 1
  ext ξ
  dsimp only
  split_ifs with hξ
  · simp
  · simp only [inner_zero_left, add_zero, smul_mul_assoc]
    congr 1
    rw [mul_assoc, mul_assoc]
    congr 1
    rw [← ePhase_add, ← ePhase_add, inner_sub_left]
    congr 1
    ring

private lemma exists_support_Icc_of_tsupport_Ioi (χ : ℝ → ℂ)
    (hsupp : HasCompactSupport χ) (hpos : tsupport χ ⊆ Ioi (0 : ℝ)) :
    ∃ ρ₁ ρ₂ : ℝ, 0 < ρ₁ ∧ ρ₁ < ρ₂ ∧ ∀ ρ : ℝ, ρ ∉ Icc ρ₁ ρ₂ → χ ρ = 0 := by
  rcases Set.eq_empty_or_nonempty (tsupport χ) with hemp | hne
  · refine ⟨1, 2, by norm_num, by norm_num, fun ρ _ => ?_⟩
    by_contra hne0
    have hmem : ρ ∈ tsupport χ := subset_tsupport χ hne0
    rw [hemp] at hmem
    exact hmem
  · obtain ⟨a, ha, hamin⟩ := hsupp.exists_isMinOn hne continuousOn_id
    obtain ⟨b, hb, hbmax⟩ := hsupp.exists_isMaxOn hne continuousOn_id
    have ha_pos : 0 < a := hpos ha
    have hab : a ≤ b := hamin hb
    refine ⟨a, b + 1, ha_pos, by linarith, fun ρ hρ => ?_⟩
    by_contra hne0
    have hmem : ρ ∈ tsupport χ := subset_tsupport χ hne0
    have hle₁ : a ≤ ρ := hamin hmem
    have hle₂ : ρ ≤ b := hbmax hmem
    exact hρ ⟨hle₁, by linarith⟩

private def radialProfile (d : ℕ) (χ : ℝ → ℂ) (t : ℝ) : ℂ :=
  ePhase (-((d : ℝ) - 1) / 8) * ∫ ρ in Ioi (0 : ℝ), χ ρ * ePhase (ρ * t)

private lemma lintegral_sub_right_space {d : ℕ} (f : Space d → ℝ≥0∞) (y : Space d) :
    (∫⁻ x : Space d, f (x - y)) = ∫⁻ x : Space d, f x := by
  have h := (measurePreserving_add_right (volume : Measure (Space d)) (-y)).lintegral_comp_emb
    (Homeomorph.addRight (-y)).measurableEmbedding f
  simpa [sub_eq_add_neg] using h

private lemma integrableOn_Ioi_of_support_Icc {ρ₁ ρ₂ : ℝ} (hρ₁ : 0 < ρ₁)
    {g : ℝ → ℂ} (hg : ContinuousOn g (Icc ρ₁ ρ₂))
    (hsupp : ∀ t : ℝ, t ∉ Icc ρ₁ ρ₂ → g t = 0) :
    IntegrableOn g (Ioi (0 : ℝ)) volume := by
  have hsub : Icc ρ₁ ρ₂ ⊆ Ioi (0 : ℝ) := fun t ht => lt_of_lt_of_le hρ₁ ht.1
  have h1 : IntegrableOn g (Icc ρ₁ ρ₂) volume := hg.integrableOn_Icc
  rw [← integrable_indicator_iff measurableSet_Ioi]
  rw [← integrable_indicator_iff measurableSet_Icc] at h1
  convert h1 using 1
  ext t
  by_cases ht : t ∈ Icc ρ₁ ρ₂
  · simp [ht, hsub ht]
  · simp [ht, hsupp t ht]

private lemma ibp_ePhase_step {a b : ℝ} (hab : a ≤ b) {u : ℝ → ℂ}
    (hu_diff : ∀ t ∈ Icc a b, DifferentiableAt ℝ u t)
    (hu_cont : ContinuousOn (deriv u) (Icc a b))
    (ha : u a = 0) (hb : u b = 0) {α : ℝ} (hα : α ≠ 0) :
    (∫ t in a..b, u t * ePhase (α * t)) =
      (-(2 * Real.pi * Complex.I * (α : ℂ))⁻¹) *
        ∫ t in a..b, deriv u t * ePhase (α * t) := by
  set c : ℂ := (2 * Real.pi * Complex.I * (α : ℂ))⁻¹
  have hden : (2 * Real.pi * Complex.I * (α : ℂ)) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero ?_) Complex.I_ne_zero) ?_
    · exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    · exact Complex.ofReal_ne_zero.mpr hα
  have hc_mul : c * (2 * Real.pi * Complex.I * (α : ℂ)) = 1 := inv_mul_cancel₀ hden
  have hv_deriv : ∀ t : ℝ, HasDerivAt (fun s : ℝ => c * ePhase (α * s)) (ePhase (α * t)) t := by
    intro t
    have h := (hasDerivAt_ePhase_mul α t).const_mul c
    convert h using 1
    calc ePhase (α * t) = 1 * ePhase (α * t) := (one_mul _).symm
      _ = (c * (2 * Real.pi * Complex.I * (α : ℂ))) * ePhase (α * t) := by rw [hc_mul]
      _ = c * (2 * Real.pi * Complex.I * (α : ℂ) * ePhase (α * t)) := by ring
  have hcont_e : Continuous (fun t : ℝ => ePhase (α * t)) := continuous_ePhase_mul α
  have hu_cont0 : ContinuousOn u (Icc a b) :=
    fun t ht => (hu_diff t ht).continuousAt.continuousWithinAt
  have hint1 : IntervalIntegrable (fun t => deriv u t * (c * ePhase (α * t))) volume a b :=
    (hu_cont.mul (continuous_const.mul hcont_e).continuousOn).intervalIntegrable_of_Icc hab
  have hint2 : IntervalIntegrable (fun t => u t * ePhase (α * t)) volume a b :=
    (hu_cont0.mul hcont_e.continuousOn).intervalIntegrable_of_Icc hab
  have hftc : (∫ t in a..b, (deriv u t * (c * ePhase (α * t)) + u t * ePhase (α * t))) =
      u b * (c * ePhase (α * b)) - u a * (c * ePhase (α * a)) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t => u t * (c * ePhase (α * t))) ?_ (hint1.add hint2)
    intro t ht
    rw [Set.uIcc_of_le hab] at ht
    exact (hu_diff t ht).hasDerivAt.mul (hv_deriv t)
  rw [intervalIntegral.integral_add hint1 hint2, ha, hb] at hftc
  simp only [zero_mul, sub_self] at hftc
  have h1 : (∫ t in a..b, u t * ePhase (α * t)) =
      -(∫ t in a..b, deriv u t * (c * ePhase (α * t))) := eq_neg_of_add_eq_zero_right hftc
  rw [h1]
  have h2 : (fun t => deriv u t * (c * ePhase (α * t))) =
      fun t => c * (deriv u t * ePhase (α * t)) := by
    ext t
    ring
  rw [h2, intervalIntegral.integral_const_mul, neg_mul]

private lemma ibp_ePhase_iter {a b : ℝ} (hab : a ≤ b) {g : ℝ → ℂ}
    (hg : ContDiffOn ℝ (∞ : WithTop ℕ∞) g (Ioi (0 : ℝ))) (ha_pos : 0 < a)
    (hga : g =ᶠ[𝓝 a] 0) (hgb : g =ᶠ[𝓝 b] 0) {α : ℝ} (hα : α ≠ 0) (M : ℕ) :
    (∫ t in a..b, g t * ePhase (α * t)) =
      (-(2 * Real.pi * Complex.I * (α : ℂ))⁻¹) ^ M *
        ∫ t in a..b, iteratedDeriv M g t * ePhase (α * t) := by
  induction M with
  | zero =>
    simp [iteratedDeriv_zero]
  | succ k ih =>
    rw [ih]
    have hsmooth : ContDiffOn ℝ (∞ : WithTop ℕ∞) (iteratedDeriv k g) (Ioi (0 : ℝ)) :=
      contDiffOn_iteratedDeriv_of_isOpen hg isOpen_Ioi k
    have hsmooth' : ContDiffOn ℝ (∞ : WithTop ℕ∞) (deriv (iteratedDeriv k g)) (Ioi (0 : ℝ)) := by
      have hsucc : deriv (iteratedDeriv k g) = iteratedDeriv (k + 1) g := by
        ext t
        rw [iteratedDeriv_succ]
      rw [hsucc]
      exact contDiffOn_iteratedDeriv_of_isOpen hg isOpen_Ioi (k + 1)
    have hdiff : ∀ t ∈ Icc a b, DifferentiableAt ℝ (iteratedDeriv k g) t := by
      intro t ht
      have ht_pos : t ∈ Ioi (0 : ℝ) := lt_of_lt_of_le ha_pos ht.1
      exact (hsmooth.differentiableOn (by simp)).differentiableAt (isOpen_Ioi.mem_nhds ht_pos)
    have hcont : ContinuousOn (deriv (iteratedDeriv k g)) (Icc a b) :=
      hsmooth'.continuousOn.mono fun t ht => lt_of_lt_of_le ha_pos ht.1
    have hka : iteratedDeriv k g a = 0 := (iteratedDeriv_eventuallyEq_zero hga k).eq_of_nhds
    have hkb : iteratedDeriv k g b = 0 := (iteratedDeriv_eventuallyEq_zero hgb k).eq_of_nhds
    rw [ibp_ePhase_step hab hdiff hcont hka hkb hα]
    have hsucc : (fun t => deriv (iteratedDeriv k g) t * ePhase (α * t)) =
        fun t => iteratedDeriv (k + 1) g t * ePhase (α * t) := by
      ext t
      rw [iteratedDeriv_succ]
    rw [hsucc, pow_succ]
    ring

private lemma ibp_ePhase_bound {ρ₁ ρ₂ : ℝ} (hρ₁ : 0 < ρ₁) (hρ₁₂ : ρ₁ < ρ₂)
    {g : ℝ → ℂ} (hg : ContDiffOn ℝ (∞ : WithTop ℕ∞) g (Ioi (0 : ℝ)))
    (hsupp : ∀ t : ℝ, t ∉ Icc ρ₁ ρ₂ → g t = 0)
    (M : ℕ) {B : ℝ}
    (hderiv : ∀ t ∈ Icc (ρ₁ / 2) (ρ₂ + 1), ‖iteratedDeriv M g t‖ ≤ B)
    (α : ℝ) (hα : α ≠ 0) :
    ‖∫ t in Ioi (0 : ℝ), g t * ePhase (α * t)‖ ≤
      ((2 * Real.pi * |α|)⁻¹) ^ M * (B * (ρ₂ + 1 - ρ₁ / 2)) := by
  set a := ρ₁ / 2 with ha
  set b := ρ₂ + 1 with hb
  have ha_pos : 0 < a := by rw [ha]; positivity
  have hab : a ≤ b := by linarith
  have hga : g =ᶠ[𝓝 a] 0 := by
    filter_upwards [isOpen_Iio.mem_nhds (show a < ρ₁ by linarith)] with t ht
    exact hsupp t fun h => not_le.mpr ht h.1
  have hgb : g =ᶠ[𝓝 b] 0 := by
    filter_upwards [isOpen_Ioi.mem_nhds (show ρ₂ < b by linarith)] with t ht
    exact hsupp t fun h => not_le.mpr ht h.2
  have hset : (∫ t in Ioi (0 : ℝ), g t * ePhase (α * t)) = ∫ t in a..b, g t * ePhase (α * t) := by
    rw [intervalIntegral.integral_of_le hab, ← integral_indicator measurableSet_Ioi,
      ← integral_indicator measurableSet_Ioc]
    congr 1
    ext t
    by_cases hmem : t ∈ Icc ρ₁ ρ₂
    · have h1 : t ∈ Ioi (0 : ℝ) := lt_of_lt_of_le hρ₁ hmem.1
      have h2 : t ∈ Ioc a b := ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
      simp [Set.indicator, h1, h2]
    · simp [Set.indicator, hsupp t hmem]
  rw [hset, ibp_ePhase_iter hab hg ha_pos hga hgb hα M, norm_mul, norm_pow, norm_neg, norm_inv]
  have hnorm_den : ‖(2 : ℂ) * (Real.pi : ℂ) * Complex.I * (α : ℂ)‖ = 2 * Real.pi * |α| := by
    simp [abs_of_pos Real.pi_pos]
  rw [hnorm_den]
  gcongr
  have hbd : ∀ t ∈ Set.uIoc a b, ‖iteratedDeriv M g t * ePhase (α * t)‖ ≤ B := by
    intro t ht
    rw [Set.uIoc_of_le hab] at ht
    rw [norm_mul, norm_ePhase, mul_one]
    exact hderiv t ⟨ht.1.le, ht.2⟩
  calc ‖∫ t in a..b, iteratedDeriv M g t * ePhase (α * t)‖
      ≤ B * |b - a| := intervalIntegral.norm_integral_le_of_norm_le_const hbd
    _ = B * (b - a) := by rw [abs_of_nonneg (by linarith)]

private lemma ibp_ePhase_one_add_bound {ρ₁ ρ₂ : ℝ} (hρ₁ : 0 < ρ₁) (hρ₁₂ : ρ₁ < ρ₂)
    {g : ℝ → ℂ} (hg : ContDiffOn ℝ (∞ : WithTop ℕ∞) g (Ioi (0 : ℝ)))
    (hsupp : ∀ t : ℝ, t ∉ Icc ρ₁ ρ₂ → g t = 0)
    (M : ℕ) {B₀ B_M : ℝ} (hB₀ : 0 ≤ B₀) (hB_M : 0 ≤ B_M)
    (h0 : ∀ t ∈ Icc (ρ₁ / 2) (ρ₂ + 1), ‖g t‖ ≤ B₀)
    (hM : ∀ t ∈ Icc (ρ₁ / 2) (ρ₂ + 1), ‖iteratedDeriv M g t‖ ≤ B_M)
    (α : ℝ) :
    ‖∫ t in Ioi (0 : ℝ), g t * ePhase (α * t)‖ ≤
      (2 : ℝ) ^ M * (B₀ + ((2 * Real.pi)⁻¹) ^ M * B_M) * (ρ₂ + 1 - ρ₁ / 2) *
        (1 + |α|) ^ (-(M : ℝ)) := by
  set a := ρ₁ / 2 with ha
  set b := ρ₂ + 1 with hb
  have hab : a ≤ b := by linarith
  have hL_nn : 0 ≤ b - a := by linarith
  have hu_pos : 0 < 1 + |α| := by linarith [abs_nonneg α]
  have hpi_nn : 0 ≤ ((2 * Real.pi)⁻¹) ^ M := pow_nonneg (inv_nonneg.mpr (by positivity)) M
  rcases le_or_gt |α| 1 with hle | hgt
  · have hset : (∫ t in Ioi (0 : ℝ), g t * ePhase (α * t)) = ∫ t in a..b, g t * ePhase (α * t) := by
      rw [intervalIntegral.integral_of_le hab, ← integral_indicator measurableSet_Ioi,
        ← integral_indicator measurableSet_Ioc]
      congr 1
      ext t
      by_cases hmem : t ∈ Icc ρ₁ ρ₂
      · have h1 : t ∈ Ioi (0 : ℝ) := lt_of_lt_of_le hρ₁ hmem.1
        have h2 : t ∈ Ioc a b := ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
        simp [Set.indicator, h1, h2]
      · simp [Set.indicator, hsupp t hmem]
    have hbd0 : ‖∫ t in a..b, g t * ePhase (α * t)‖ ≤ B₀ * (b - a) := by
      have hconst : ∀ t ∈ Set.uIoc a b, ‖g t * ePhase (α * t)‖ ≤ B₀ := by
        intro t ht
        rw [Set.uIoc_of_le hab] at ht
        rw [norm_mul, norm_ePhase, mul_one]
        exact h0 t ⟨ht.1.le, ht.2⟩
      calc ‖∫ t in a..b, g t * ePhase (α * t)‖
          ≤ B₀ * |b - a| := intervalIntegral.norm_integral_le_of_norm_le_const hconst
        _ = B₀ * (b - a) := by rw [abs_of_nonneg hL_nn]
    have hone_le : 1 ≤ (2 : ℝ) ^ M * (1 + |α|) ^ (-(M : ℝ)) := by
      have hpow : (1 + |α|) ^ (M : ℝ) ≤ (2 : ℝ) ^ (M : ℝ) :=
        Real.rpow_le_rpow hu_pos.le (by linarith) (Nat.cast_nonneg M)
      rw [Real.rpow_natCast, Real.rpow_natCast] at hpow
      rw [Real.rpow_neg hu_pos.le, Real.rpow_natCast]
      have hposM : 0 < (1 + |α|) ^ M := pow_pos hu_pos M
      calc (1 : ℝ) = (1 + |α|) ^ M * ((1 + |α|) ^ M)⁻¹ := (mul_inv_cancel₀ hposM.ne').symm
        _ ≤ (2 : ℝ) ^ M * ((1 + |α|) ^ M)⁻¹ :=
            mul_le_mul_of_nonneg_right hpow (inv_nonneg.mpr hposM.le)
    rw [hset]
    calc ‖∫ t in a..b, g t * ePhase (α * t)‖
        ≤ B₀ * (b - a) := hbd0
      _ = B₀ * (b - a) * 1 := (mul_one _).symm
      _ ≤ B₀ * (b - a) * ((2 : ℝ) ^ M * (1 + |α|) ^ (-(M : ℝ))) :=
          mul_le_mul_of_nonneg_left hone_le (mul_nonneg hB₀ hL_nn)
      _ = (2 : ℝ) ^ M * B₀ * (b - a) * (1 + |α|) ^ (-(M : ℝ)) := by ring
      _ ≤ (2 : ℝ) ^ M * (B₀ + ((2 * Real.pi)⁻¹) ^ M * B_M) * (b - a) *
            (1 + |α|) ^ (-(M : ℝ)) := by
          gcongr
          linarith [mul_nonneg hpi_nn hB_M]
  · have hα_pos : 0 < |α| := lt_trans zero_lt_one hgt
    have hα_ne : α ≠ 0 := abs_pos.mp hα_pos
    have hraw := ibp_ePhase_bound hρ₁ hρ₁₂ hg hsupp M hM α hα_ne
    have hinv_le : |α|⁻¹ ≤ 2 * (1 + |α|)⁻¹ := by
      have hle2 : 1 + |α| ≤ 2 * |α| := by linarith
      calc |α|⁻¹ = (1 + |α|) * (|α|⁻¹ * (1 + |α|)⁻¹) := by
            rw [mul_left_comm, mul_inv_cancel₀ hu_pos.ne', mul_one]
        _ ≤ (2 * |α|) * (|α|⁻¹ * (1 + |α|)⁻¹) :=
            mul_le_mul_of_nonneg_right hle2 (mul_nonneg (inv_nonneg.mpr hα_pos.le)
              (inv_nonneg.mpr hu_pos.le))
        _ = 2 * (1 + |α|)⁻¹ := by
            rw [mul_assoc, ← mul_assoc |α|, mul_inv_cancel₀ hα_pos.ne', one_mul]
    have hpow_le : ((2 * Real.pi * |α|)⁻¹) ^ M ≤
        (2 : ℝ) ^ M * ((2 * Real.pi)⁻¹) ^ M * (1 + |α|) ^ (-(M : ℝ)) := by
      rw [mul_inv, mul_pow, Real.rpow_neg hu_pos.le, Real.rpow_natCast, ← inv_pow]
      have h1 : (|α|⁻¹) ^ M ≤ (2 * (1 + |α|)⁻¹) ^ M :=
        pow_le_pow_left₀ (inv_nonneg.mpr hα_pos.le) hinv_le M
      rw [mul_pow] at h1
      calc ((2 * Real.pi)⁻¹) ^ M * (|α|⁻¹) ^ M
          ≤ ((2 * Real.pi)⁻¹) ^ M * ((2 : ℝ) ^ M * ((1 + |α|)⁻¹) ^ M) :=
            mul_le_mul_of_nonneg_left h1 hpi_nn
        _ = (2 : ℝ) ^ M * ((2 * Real.pi)⁻¹) ^ M * ((1 + |α|)⁻¹) ^ M := by ring
    calc ‖∫ t in Ioi (0 : ℝ), g t * ePhase (α * t)‖
        ≤ ((2 * Real.pi * |α|)⁻¹) ^ M * (B_M * (b - a)) := hraw
      _ ≤ ((2 : ℝ) ^ M * ((2 * Real.pi)⁻¹) ^ M * (1 + |α|) ^ (-(M : ℝ))) * (B_M * (b - a)) :=
          mul_le_mul_of_nonneg_right hpow_le (mul_nonneg hB_M hL_nn)
      _ = (2 : ℝ) ^ M * (((2 * Real.pi)⁻¹) ^ M * B_M) * (b - a) * (1 + |α|) ^ (-(M : ℝ)) := by
          ring
      _ ≤ (2 : ℝ) ^ M * (B₀ + ((2 * Real.pi)⁻¹) ^ M * B_M) * (b - a) *
            (1 + |α|) ^ (-(M : ℝ)) := by
          gcongr
          linarith

private lemma iteratedDeriv_mul_scale_bound
    {χ h : ℝ → ℂ} (hχ : ContDiff ℝ (∞ : WithTop ℕ∞) χ)
    (hh : ContDiffOn ℝ (∞ : WithTop ℕ∞) h (Ioi (0 : ℝ)))
    {ρ₁ ρ₂ : ℝ} (hρ₁ : 0 < ρ₁) (hρ₁₂ : ρ₁ < ρ₂)
    (M : ℕ) (γ u₀ : ℝ)
    (hbd : ∀ k ≤ M, ∃ C : ℝ, 0 < C ∧ ∀ v : ℝ, 0 < v → u₀ ≤ v →
      ‖iteratedDeriv k h v‖ ≤ C * v ^ (γ - (k : ℝ))) :
    ∃ B : ℝ, 0 < B ∧ ∀ {a : ℝ}, 0 < a → (∀ t ∈ Icc (ρ₁ / 2) (ρ₂ + 1), u₀ ≤ a * t) →
      ∀ t ∈ Icc (ρ₁ / 2) (ρ₂ + 1),
        ‖iteratedDeriv M (fun s => χ s * h (a * s)) t‖ ≤ B * a ^ γ := by
  have hA : ∀ k : ℕ, ∃ A : ℝ, 0 ≤ A ∧ ∀ t ∈ Icc (ρ₁ / 2) (ρ₂ + 1), ‖iteratedDeriv k χ t‖ ≤ A := by
    intro k
    have hcont : ContinuousOn (iteratedDeriv k χ) (Icc (ρ₁ / 2) (ρ₂ + 1)) :=
      (contDiffOn_iteratedDeriv_of_isOpen hχ.contDiffOn isOpen_univ k).continuousOn.mono
        (subset_univ _)
    obtain ⟨A₀, hA₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
    exact ⟨max A₀ 0, le_max_right _ _, fun t ht => le_trans (hA₀ t ht) (le_max_left _ _)⟩
  choose A hA_nn hA_bd using hA
  have hC : ∀ k : ℕ, ∃ C : ℝ, 0 < C ∧ (k ≤ M → ∀ v : ℝ, 0 < v → u₀ ≤ v →
      ‖iteratedDeriv k h v‖ ≤ C * v ^ (γ - (k : ℝ))) := by
    intro k
    by_cases hk : k ≤ M
    · obtain ⟨C, hCpos, hCbd⟩ := hbd k hk
      exact ⟨C, hCpos, fun _ => hCbd⟩
    · exact ⟨1, zero_lt_one, fun h' => absurd h' hk⟩
  choose C hC_pos hC_bd using hC
  have hT : ∀ k : ℕ, ∃ T : ℝ, 0 ≤ T ∧ ∀ t ∈ Icc (ρ₁ / 2) (ρ₂ + 1),
      t ^ (γ - (k : ℝ)) ≤ T := by
    intro k
    have hcont : ContinuousOn (fun t : ℝ => t ^ (γ - (k : ℝ))) (Icc (ρ₁ / 2) (ρ₂ + 1)) := by
      intro t ht
      exact (Real.continuousAt_rpow_const t _ (Or.inl (by linarith [ht.1]))).continuousWithinAt
    obtain ⟨T₀, hT₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
    refine ⟨max T₀ 0, le_max_right _ _, fun t ht => ?_⟩
    have h1 := hT₀ t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by linarith [ht.1]) _)] at h1
    exact le_trans h1 (le_max_left _ _)
  choose T hT_nn hT_bd using hT
  let B : ℝ := 1 + ∑ k ∈ Finset.range (M + 1),
    (Nat.choose M k : ℝ) * A k * C (M - k) * T (M - k)
  have hB_pos : 0 < B := by
    have hsum_nn : 0 ≤ ∑ k ∈ Finset.range (M + 1),
        (Nat.choose M k : ℝ) * A k * C (M - k) * T (M - k) :=
      Finset.sum_nonneg fun k _ =>
        mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hA_nn k)) (hC_pos (M - k)).le)
          (hT_nn (M - k))
    linarith
  refine ⟨B, hB_pos, fun {a} ha hu₀ t ht => ?_⟩
  have ht_pos : 0 < t := by linarith [ht.1]
  have hh_scale : ContDiffOn ℝ (∞ : WithTop ℕ∞) (fun s : ℝ => h (a * s)) (Ioi (0 : ℝ)) :=
    hh.comp (contDiffOn_const.mul contDiffOn_id) (fun s (hs : 0 < s) => mul_pos ha hs)
  rw [iteratedDeriv_mul_on hχ.contDiffOn hh_scale isOpen_Ioi M ht_pos]
  calc ‖∑ k ∈ Finset.range (M + 1),
        (Nat.choose M k : ℂ) * iteratedDeriv k χ t *
          iteratedDeriv (M - k) (fun s => h (a * s)) t‖
      ≤ ∑ k ∈ Finset.range (M + 1),
          ‖(Nat.choose M k : ℂ) * iteratedDeriv k χ t *
            iteratedDeriv (M - k) (fun s => h (a * s)) t‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ Finset.range (M + 1),
          ((Nat.choose M k : ℝ) * A k * C (M - k) * T (M - k)) * a ^ γ := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hmk : M - k ≤ M := Nat.sub_le M k
        rw [iteratedDeriv_comp_mul_const (M - k) ha.ne' h t, norm_mul, norm_mul, norm_mul,
          Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (pow_nonneg ha.le _)]
        have hval := hC_bd (M - k) hmk (a * t) (mul_pos ha ht_pos) (hu₀ t ht)
        have hsplit : a ^ (M - k) * (C (M - k) * (a * t) ^ (γ - ((M - k : ℕ) : ℝ))) =
            C (M - k) * t ^ (γ - ((M - k : ℕ) : ℝ)) * a ^ γ := by
          rw [Real.mul_rpow ha.le ht_pos.le]
          have ha_pow : a ^ (M - k) * a ^ (γ - ((M - k : ℕ) : ℝ)) = a ^ γ := by
            rw [← Real.rpow_natCast a (M - k), ← Real.rpow_add ha]
            congr 1
            ring
          calc a ^ (M - k) * (C (M - k) * (a ^ (γ - ((M - k : ℕ) : ℝ)) * t ^ (γ - ((M - k : ℕ) : ℝ))))
              = C (M - k) * t ^ (γ - ((M - k : ℕ) : ℝ)) *
                (a ^ (M - k) * a ^ (γ - ((M - k : ℕ) : ℝ))) := by ring
            _ = C (M - k) * t ^ (γ - ((M - k : ℕ) : ℝ)) * a ^ γ := by rw [ha_pow]
        have hstep1 : a ^ (M - k) * ‖iteratedDeriv (M - k) h (a * t)‖ ≤
            C (M - k) * T (M - k) * a ^ γ := by
          calc a ^ (M - k) * ‖iteratedDeriv (M - k) h (a * t)‖
              ≤ a ^ (M - k) * (C (M - k) * (a * t) ^ (γ - ((M - k : ℕ) : ℝ))) :=
                mul_le_mul_of_nonneg_left hval (pow_nonneg ha.le _)
            _ = C (M - k) * t ^ (γ - ((M - k : ℕ) : ℝ)) * a ^ γ := hsplit
            _ ≤ C (M - k) * T (M - k) * a ^ γ := by
                refine mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left (hT_bd (M - k) t ht) (hC_pos (M - k)).le)
                  (Real.rpow_nonneg ha.le _)
        calc (Nat.choose M k : ℝ) * ‖iteratedDeriv k χ t‖ *
              (a ^ (M - k) * ‖iteratedDeriv (M - k) h (a * t)‖)
            ≤ ((Nat.choose M k : ℝ) * A k) * (C (M - k) * T (M - k) * a ^ γ) := by
              refine mul_le_mul
                (mul_le_mul_of_nonneg_left (hA_bd k t ht) (Nat.cast_nonneg _))
                hstep1
                (mul_nonneg (pow_nonneg ha.le _) (norm_nonneg _))
                (mul_nonneg (Nat.cast_nonneg _) (hA_nn k))
          _ = ((Nat.choose M k : ℝ) * A k * C (M - k) * T (M - k)) * a ^ γ := by ring
    _ = (∑ k ∈ Finset.range (M + 1),
          (Nat.choose M k : ℝ) * A k * C (M - k) * T (M - k)) * a ^ γ :=
        (Finset.sum_mul _ _ _).symm
    _ ≤ B * a ^ γ := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg ha.le _)
        simp only [B]
        linarith

private lemma radialProfile_decay (d : ℕ) (χ : ℝ → ℂ)
    (hχ_smooth : ContDiff ℝ (∞ : WithTop ℕ∞) χ)
    (hχ_supp : HasCompactSupport χ) (hχ_pos : tsupport χ ⊆ Ioi (0 : ℝ)) (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ,
      ‖radialProfile d χ t‖ ≤ C * (1 + |t|) ^ (-(N : ℝ)) := by
  obtain ⟨ρ₁, ρ₂, hρ₁, hρ₁₂, hχ_zero⟩ := exists_support_Icc_of_tsupport_Ioi χ hχ_supp hχ_pos
  have hcont0 : ContinuousOn χ (Icc (ρ₁ / 2) (ρ₂ + 1)) := hχ_smooth.continuous.continuousOn
  have hcontN : ContinuousOn (iteratedDeriv N χ) (Icc (ρ₁ / 2) (ρ₂ + 1)) :=
    (contDiffOn_iteratedDeriv_of_isOpen hχ_smooth.contDiffOn isOpen_univ N).continuousOn.mono
      (subset_univ _)
  obtain ⟨B₀', hB₀'⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont0
  obtain ⟨BN', hBN'⟩ := isCompact_Icc.exists_bound_of_continuousOn hcontN
  set B₀ := max B₀' 1
  set BN := max BN' 1
  have hB₀_pos : 0 < B₀ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hBN_pos : 0 < BN := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  set C := (2 : ℝ) ^ N * (B₀ + ((2 * Real.pi)⁻¹) ^ N * BN) * (ρ₂ + 1 - ρ₁ / 2)
  have hC_pos : 0 < C := by
    have hL : 0 < ρ₂ + 1 - ρ₁ / 2 := by linarith
    have hpi : 0 ≤ ((2 * Real.pi)⁻¹) ^ N * BN :=
      mul_nonneg (pow_nonneg (inv_nonneg.mpr (by positivity)) N) hBN_pos.le
    dsimp only [C]
    positivity
  refine ⟨C, hC_pos, fun t => ?_⟩
  unfold radialProfile
  rw [norm_mul, norm_ePhase, one_mul]
  have hcomm : (fun ρ : ℝ => χ ρ * ePhase (ρ * t)) = fun ρ => χ ρ * ePhase (t * ρ) := by
    ext ρ
    rw [mul_comm ρ t]
  rw [hcomm]
  exact ibp_ePhase_one_add_bound hρ₁ hρ₁₂ hχ_smooth.contDiffOn hχ_zero N hB₀_pos.le hBN_pos.le
    (fun s hs => le_trans (hB₀' s hs) (le_max_left _ _))
    (fun s hs => le_trans (hBN' s hs) (le_max_left _ _)) t

private lemma pow_sub_one_mul_div_rpow_sDecay {d : ℕ} (hd : 3 ≤ d) {r ρ : ℝ}
    (hr : 0 < r) (hρ : 0 < ρ) :
    ρ ^ (d - 1) * (r / ρ) ^ sDecay d = r ^ sDecay d * ρ ^ sDecay d := by
  rw [Real.div_rpow hr.le hρ.le, ← Real.rpow_natCast ρ (d - 1)]
  have hexp : ((d - 1 : ℕ) : ℝ) = sDecay d + sDecay d := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
    unfold sDecay
    ring
  rw [hexp, Real.rpow_add hρ]
  have hρs : ρ ^ sDecay d ≠ 0 := (Real.rpow_pos_of_pos hρ _).ne'
  calc (ρ ^ sDecay d * ρ ^ sDecay d) * (r ^ sDecay d / ρ ^ sDecay d)
      = r ^ sDecay d * (ρ ^ sDecay d * (ρ ^ sDecay d / ρ ^ sDecay d)) := by ring
    _ = r ^ sDecay d * ρ ^ sDecay d := by rw [div_self hρs, mul_one]

private lemma halfWaveAtom_zero_eq_prod_integral (d : ℕ) (hd : 3 ≤ d)
    (χ : ℝ → ℂ) (hχ_smooth : ContDiff ℝ (∞ : WithTop ℕ∞) χ)
    (hχ_supp : HasCompactSupport χ) (hχ_pos : tsupport χ ⊆ Ioi (0 : ℝ))
    (r : ℝ) (hr : 0 < r) (x : Space d) :
    let G : Metric.sphere (0 : Space d) 1 × Ioi (0 : ℝ) → ℂ := fun p =>
      (((r / p.2.1) ^ sDecay d : ℝ) : ℂ) * χ p.2.1 *
        ePhase ((inner ℝ x (p.1 : Space d) - r) * p.2.1)
    Integrable G ((volume : Measure (Space d)).toSphere.prod (Measure.volumeIoiPow (d - 1))) ∧
    halfWaveAtom χ (0, r) x =
      ∫ p, G p ∂((volume : Measure (Space d)).toSphere.prod (Measure.volumeIoiPow (d - 1))) := by
  haveI : Nontrivial (Space d) := by
    refine ⟨⟨EuclideanSpace.single ⟨0, by omega⟩ 1, 0, ?_⟩⟩
    intro h
    have h0 := congr_arg (fun v : Space d => v ⟨0, by omega⟩) h
    simp at h0
  intro G
  obtain ⟨ρ₁, ρ₂, hρ₁, hρ₁₂, hχ_zero⟩ := exists_support_Icc_of_tsupport_Ioi χ hχ_supp hχ_pos
  have hG_cont : Continuous G := by
    have h1 : Continuous (fun p : Metric.sphere (0 : Space d) 1 × Ioi (0 : ℝ) =>
        ((r / p.2.1) ^ sDecay d : ℝ)) := by
      refine Continuous.rpow
        (continuous_const.div (continuous_subtype_val.comp continuous_snd)
          (fun p => (show (0 : ℝ) < p.2.1 from p.2.2).ne'))
        continuous_const ?_
      intro p
      exact Or.inl (div_pos hr (show (0 : ℝ) < p.2.1 from p.2.2)).ne'
    have h2 : Continuous (fun p : Metric.sphere (0 : Space d) 1 × Ioi (0 : ℝ) => χ p.2.1) :=
      hχ_smooth.continuous.comp (continuous_subtype_val.comp continuous_snd)
    have h3 : Continuous (fun p : Metric.sphere (0 : Space d) 1 × Ioi (0 : ℝ) =>
        ePhase ((inner ℝ x (p.1 : Space d) - r) * p.2.1)) :=
      contDiff_ePhase.continuous.comp
        (((continuous_const.inner (continuous_subtype_val.comp continuous_fst)).sub
          continuous_const).mul (continuous_subtype_val.comp continuous_snd))
    exact ((Complex.continuous_ofReal.comp h1).mul h2).mul h3
  have hG_int : Integrable G
      ((volume : Measure (Space d)).toSphere.prod (Measure.volumeIoiPow (d - 1))) := by
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hχ_smooth.continuous.continuousOn : ContinuousOn χ (Icc ρ₁ ρ₂))
    let M : ℝ := (r / ρ₁) ^ sDecay d * max B 0
    have hM_nn : 0 ≤ M :=
      mul_nonneg (Real.rpow_nonneg (div_nonneg hr.le hρ₁.le) _) (le_max_right _ _)
    let S : Set (Metric.sphere (0 : Space d) 1 × Ioi (0 : ℝ)) :=
      Set.univ ×ˢ Set.Iio (⟨ρ₂ + 1, show (0 : ℝ) < ρ₂ + 1 by linarith⟩ : Ioi (0 : ℝ))
    have hS_meas : MeasurableSet S := MeasurableSet.univ.prod measurableSet_Iio
    have hS_fin : ((volume : Measure (Space d)).toSphere.prod (Measure.volumeIoiPow (d - 1))) S < ⊤ := by
      dsimp only [S]
      rw [Measure.prod_prod]
      refine ENNReal.mul_lt_top (measure_lt_top _ _) ?_
      rw [Measure.volumeIoiPow_apply_Iio]
      exact ENNReal.ofReal_lt_top
    have hdom_int : Integrable (S.indicator (fun _ => M))
        ((volume : Measure (Space d)).toSphere.prod (Measure.volumeIoiPow (d - 1))) := by
      refine ⟨aestronglyMeasurable_const.indicator hS_meas, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun p =>
        Set.indicator_nonneg (fun _ _ => hM_nn) p)]
      have hind : (fun p => ENNReal.ofReal (S.indicator (fun _ => M) p)) =
          S.indicator (fun _ => ENNReal.ofReal M) := by
        ext p
        by_cases hp : p ∈ S <;> simp [hp]
      rw [hind, lintegral_indicator hS_meas, setLIntegral_const]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hS_fin
    refine hdom_int.mono' hG_cont.aestronglyMeasurable (Filter.Eventually.of_forall fun p => ?_)
    have hp2 : 0 < p.2.1 := p.2.2
    by_cases hp : p.2.1 ∈ Icc ρ₁ ρ₂
    · have hpS : p ∈ S := ⟨Set.mem_univ _, show p.2.1 < ρ₂ + 1 by linarith [hp.2]⟩
      rw [Set.indicator_of_mem hpS]
      simp only [G, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.rpow_nonneg (div_nonneg hr.le hp2.le) _), norm_ePhase, mul_one]
      have hdiv : r / p.2.1 ≤ r / ρ₁ := div_le_div_of_nonneg_left hr.le hρ₁ hp.1
      have hpow : (r / p.2.1) ^ sDecay d ≤ (r / ρ₁) ^ sDecay d :=
        Real.rpow_le_rpow (div_nonneg hr.le hp2.le) hdiv (sDecay_pos hd).le
      exact mul_le_mul hpow (le_trans (hB p.2.1 hp) (le_max_left _ _)) (norm_nonneg _)
        (Real.rpow_nonneg (div_nonneg hr.le hρ₁.le) _)
    · have hzero : G p = 0 := by simp [G, hχ_zero p.2.1 hp]
      rw [hzero, norm_zero]
      exact Set.indicator_nonneg (fun _ _ => hM_nn) p
  refine ⟨hG_int, ?_⟩
  let F : Space d → ℂ := fun ξ =>
    (if ‖ξ‖ = 0 then 0
     else ((r / ‖ξ‖) ^ sDecay d : ℝ) •
       (χ ‖ξ‖ * ePhase (-(‖ξ‖ * r + inner ℝ (0 : Space d) ξ)))) * ePhase (inner ℝ x ξ)
  have hcompl : ({(0 : Space d)}ᶜ : Set (Space d)) =ᵐ[volume] Set.univ := by
    rw [ae_eq_univ]
    simp [measure_singleton]
  have h1 : halfWaveAtom χ (0, r) x = ∫ ξ in ({(0 : Space d)}ᶜ : Set (Space d)), F ξ := by
    change (∫ ξ : Space d, F ξ) = _
    rw [← setIntegral_univ, setIntegral_congr_set hcompl.symm]
  have h2 : (∫ ξ in ({(0 : Space d)}ᶜ : Set (Space d)), F ξ) =
      ∫ ξ : ({(0 : Space d)}ᶜ : Set (Space d)), F ξ.1
        ∂((volume : Measure (Space d)).comap Subtype.val) :=
    (integral_subtype_comap (measurableSet_singleton (0 : Space d)).compl F).symm
  let e := homeomorphUnitSphereProd (Space d)
  have hmp : MeasurePreserving e
      ((volume : Measure (Space d)).comap Subtype.val)
      ((volume : Measure (Space d)).toSphere.prod (Measure.volumeIoiPow (d - 1))) := by
    simpa [finrank_euclideanSpace_fin] using
      Measure.measurePreserving_homeomorphUnitSphereProd
        (E := Space d) (μ := (volume : Measure (Space d)))
  have h3 := hmp.integral_comp e.measurableEmbedding (fun p => F (e.symm p).1)
  have h4 : (∫ ξ : ({(0 : Space d)}ᶜ : Set (Space d)), F (e.symm (e ξ)).1
      ∂((volume : Measure (Space d)).comap Subtype.val)) =
      ∫ ξ : ({(0 : Space d)}ᶜ : Set (Space d)), F ξ.1
        ∂((volume : Measure (Space d)).comap Subtype.val) := by
    congr 1
    ext ξ
    rw [e.symm_apply_apply]
  rw [h1, h2, ← h4, h3]
  congr 1
  ext p
  have hp2 : 0 < p.2.1 := p.2.2
  have hsymm : (e.symm p).1 = p.2.1 • (p.1 : Space d) := by
    simp [e, homeomorphUnitSphereProd_symm_apply_coe]
  have hnorm : ‖p.2.1 • (p.1 : Space d)‖ = p.2.1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hp2, mem_sphere_zero_iff_norm.mp p.1.2, mul_one]
  simp only [F, G, hsymm, hnorm, if_neg hp2.ne', inner_zero_left, add_zero,
    Complex.real_smul, real_inner_smul_right]
  have he : ePhase (-(p.2.1 * r)) * ePhase (p.2.1 * inner ℝ x (p.1 : Space d)) =
      ePhase ((inner ℝ x (p.1 : Space d) - r) * p.2.1) := by
    rw [← ePhase_add]
    congr 1
    ring
  calc (((r / p.2.1) ^ sDecay d : ℝ) : ℂ) * (χ p.2.1 * ePhase (-(p.2.1 * r))) *
        ePhase (p.2.1 * inner ℝ x (p.1 : Space d))
      = (((r / p.2.1) ^ sDecay d : ℝ) : ℂ) * χ p.2.1 *
        (ePhase (-(p.2.1 * r)) * ePhase (p.2.1 * inner ℝ x (p.1 : Space d))) := by ring
    _ = (((r / p.2.1) ^ sDecay d : ℝ) : ℂ) * χ p.2.1 *
        ePhase ((inner ℝ x (p.1 : Space d) - r) * p.2.1) := by rw [he]

private lemma halfWaveAtom_zero_polar_inner (d : ℕ) (hd : 3 ≤ d)
    (χ : ℝ → ℂ) (hχ_smooth : ContDiff ℝ (∞ : WithTop ℕ∞) χ)
    (hχ_supp : HasCompactSupport χ) (hχ_pos : tsupport χ ⊆ Ioi (0 : ℝ))
    (r : ℝ) (hr : 0 < r) (x : Space d) :
    halfWaveAtom χ (0, r) x =
      ((r ^ sDecay d : ℝ) : ℂ) *
        ∫ u : Metric.sphere (0 : Space d) 1,
          (∫ ρ in Ioi (0 : ℝ),
            (((ρ ^ sDecay d : ℝ) : ℂ) * χ ρ) * ePhase ((inner ℝ x (u : Space d) - r) * ρ))
        ∂(volume : Measure (Space d)).toSphere := by
  obtain ⟨hG_int, hprod⟩ :=
    halfWaveAtom_zero_eq_prod_integral d hd χ hχ_smooth hχ_supp hχ_pos r hr x
  rw [hprod, integral_prod _ hG_int, ← integral_const_mul]
  congr 1
  ext u
  rw [Measure.volumeIoiPow, integral_withDensity_eq_integral_toReal_smul]
  · have hrew : (fun ρ : Ioi (0 : ℝ) =>
        (ENNReal.ofReal (ρ.1 ^ (d - 1))).toReal •
          ((((r / ρ.1) ^ sDecay d : ℝ) : ℂ) * χ ρ.1 *
            ePhase ((inner ℝ x (u : Space d) - r) * ρ.1))) =
        fun ρ : Ioi (0 : ℝ) =>
          ((r ^ sDecay d : ℝ) : ℂ) *
            ((((ρ.1 ^ sDecay d : ℝ) : ℂ) * χ ρ.1) *
              ePhase ((inner ℝ x (u : Space d) - r) * ρ.1)) := by
      ext ρ
      have hρ : 0 < ρ.1 := ρ.2
      rw [ENNReal.toReal_ofReal (pow_nonneg hρ.le _), Complex.real_smul]
      calc ((ρ.1 ^ (d - 1) : ℝ) : ℂ) *
            ((((r / ρ.1) ^ sDecay d : ℝ) : ℂ) * χ ρ.1 *
              ePhase ((inner ℝ x (u : Space d) - r) * ρ.1))
          = (((ρ.1 ^ (d - 1) * (r / ρ.1) ^ sDecay d : ℝ) : ℂ)) * χ ρ.1 *
              ePhase ((inner ℝ x (u : Space d) - r) * ρ.1) := by
            push_cast; ring
        _ = (((r ^ sDecay d * ρ.1 ^ sDecay d : ℝ) : ℂ)) * χ ρ.1 *
              ePhase ((inner ℝ x (u : Space d) - r) * ρ.1) := by
            rw [pow_sub_one_mul_div_rpow_sDecay hd hr hρ]
        _ = ((r ^ sDecay d : ℝ) : ℂ) *
              ((((ρ.1 ^ sDecay d : ℝ) : ℂ) * χ ρ.1) *
                ePhase ((inner ℝ x (u : Space d) - r) * ρ.1)) := by
            push_cast; ring
    rw [hrew, integral_subtype_comap measurableSet_Ioi (fun ρ : ℝ =>
      ((r ^ sDecay d : ℝ) : ℂ) *
        ((((ρ ^ sDecay d : ℝ) : ℂ) * χ ρ) *
          ePhase ((inner ℝ x (u : Space d) - r) * ρ))),
      integral_const_mul]
  · fun_prop
  · exact Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top

private lemma halfWaveAtom_zero_polar_outer (d : ℕ) (hd : 3 ≤ d)
    (χ : ℝ → ℂ) (hχ_smooth : ContDiff ℝ (∞ : WithTop ℕ∞) χ)
    (hχ_supp : HasCompactSupport χ) (hχ_pos : tsupport χ ⊆ Ioi (0 : ℝ))
    (r : ℝ) (hr : 0 < r) (x : Space d) :
    halfWaveAtom χ (0, r) x =
      ∫ ρ in Ioi (0 : ℝ),
        (((r / ρ) ^ sDecay d : ℝ) : ℂ) * χ ρ * ePhase (-(ρ * r)) *
          (∫ z : Space d, ePhase (-(inner ℝ z (-x))) ∂(sphereMeasure d ρ)) := by
  obtain ⟨hG_int, hprod⟩ :=
    halfWaveAtom_zero_eq_prod_integral d hd χ hχ_smooth hχ_supp hχ_pos r hr x
  rw [hprod, integral_prod_symm _ hG_int]
  rw [Measure.volumeIoiPow, integral_withDensity_eq_integral_toReal_smul]
  swap
  · fun_prop
  swap
  · exact Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hrew : (fun ρ : Ioi (0 : ℝ) =>
      (ENNReal.ofReal (ρ.1 ^ (d - 1))).toReal •
        ∫ u : Metric.sphere (0 : Space d) 1,
          (((r / ρ.1) ^ sDecay d : ℝ) : ℂ) * χ ρ.1 *
            ePhase ((inner ℝ x (u : Space d) - r) * ρ.1)
          ∂(volume : Measure (Space d)).toSphere) =
      fun ρ : Ioi (0 : ℝ) =>
        (((r / ρ.1) ^ sDecay d : ℝ) : ℂ) * χ ρ.1 * ePhase (-(ρ.1 * r)) *
          (∫ z : Space d, ePhase (-(inner ℝ z (-x))) ∂(sphereMeasure d ρ.1)) := by
    ext ρ
    have hρ : 0 < ρ.1 := ρ.2
    have hinner_eq : (fun u : Metric.sphere (0 : Space d) 1 =>
        (((r / ρ.1) ^ sDecay d : ℝ) : ℂ) * χ ρ.1 *
          ePhase ((inner ℝ x (u : Space d) - r) * ρ.1)) =
        fun u : Metric.sphere (0 : Space d) 1 =>
          ((((r / ρ.1) ^ sDecay d : ℝ) : ℂ) * χ ρ.1 * ePhase (-(ρ.1 * r))) *
            ePhase (ρ.1 * inner ℝ x (u : Space d)) := by
      ext u
      have he : ePhase ((inner ℝ x (u : Space d) - r) * ρ.1) =
          ePhase (-(ρ.1 * r)) * ePhase (ρ.1 * inner ℝ x (u : Space d)) := by
        rw [← ePhase_add]
        congr 1
        ring
      rw [he]
      ring
    have hsphere : (∫ z : Space d, ePhase (-(inner ℝ z (-x))) ∂(sphereMeasure d ρ.1)) =
        ((ρ.1 ^ (d - 1) : ℝ) : ℂ) *
          ∫ u : Metric.sphere (0 : Space d) 1, ePhase (ρ.1 * inner ℝ x (u : Space d))
            ∂(volume : Measure (Space d)).toSphere := by
      unfold sphereMeasure
      rw [integral_smul_measure, ENNReal.toReal_ofReal (pow_nonneg hρ.le _), Complex.real_smul]
      congr 1
      have hφ : AEMeasurable (fun u : Metric.sphere (0 : Space d) 1 => ρ.1 • (u : Space d))
          (volume : Measure (Space d)).toSphere :=
        ((continuous_const_smul ρ.1).comp continuous_subtype_val).aemeasurable
      have hf : AEStronglyMeasurable (fun z : Space d => ePhase (-(inner ℝ z (-x))))
          (Measure.map (fun u : Metric.sphere (0 : Space d) 1 => ρ.1 • (u : Space d))
            (volume : Measure (Space d)).toSphere) :=
        (contDiff_ePhase.continuous.comp
          ((continuous_id.inner continuous_const).neg)).aestronglyMeasurable
      rw [integral_map hφ hf]
      congr 1
      ext u
      rw [inner_neg_right, neg_neg, real_inner_smul_left, real_inner_comm]
    rw [hinner_eq, integral_const_mul, ENNReal.toReal_ofReal (pow_nonneg hρ.le _),
      Complex.real_smul, hsphere]
    ring
  rw [hrew, integral_subtype_comap measurableSet_Ioi (fun ρ : ℝ =>
    (((r / ρ) ^ sDecay d : ℝ) : ℂ) * χ ρ * ePhase (-(ρ * r)) *
      (∫ z : Space d, ePhase (-(inner ℝ z (-x))) ∂(sphereMeasure d ρ)))]

private lemma halfWaveAtom_zero_eq_sig_split {d : ℕ} (hd : 3 ≤ d)
    {b_pos b_neg : ℝ → ℂ}
    (hb_pos : ContDiffOn ℝ (∞ : WithTop ℕ∞) b_pos (Ioi (0 : ℝ)))
    (hb_neg : ContDiffOn ℝ (∞ : WithTop ℕ∞) b_neg (Ioi (0 : ℝ)))
    (h_eq : ∀ (r : ℝ), 0 < r → ∀ (ξ : Space d), ξ ≠ 0 →
      (∫ x : Space d, ePhase (-(inner ℝ x ξ)) ∂(sphereMeasure d r)) =
        (((r / ‖ξ‖) ^ sDecay d : ℝ) : ℂ) *
          (ePhase (r * ‖ξ‖) * b_pos (r * ‖ξ‖) + ePhase (-(r * ‖ξ‖)) * b_neg (r * ‖ξ‖)))
    {χ : ℝ → ℂ} (hχ_smooth : ContDiff ℝ (∞ : WithTop ℕ∞) χ)
    (hχ_supp : HasCompactSupport χ) (hχ_pos : tsupport χ ⊆ Ioi (0 : ℝ))
    {r : ℝ} (hr : 0 < r) {x : Space d} (hx : x ≠ 0) :
    halfWaveAtom χ (0, r) x =
      (((r / ‖x‖) ^ sDecay d : ℝ) : ℂ) *
        ((∫ ρ in Ioi (0 : ℝ), (χ ρ * b_pos (‖x‖ * ρ)) * ePhase ((‖x‖ - r) * ρ)) +
         (∫ ρ in Ioi (0 : ℝ), (χ ρ * b_neg (‖x‖ * ρ)) * ePhase ((-(‖x‖ + r)) * ρ))) := by
  obtain ⟨ρ₁, ρ₂, hρ₁, _, hχ_zero⟩ := exists_support_Icc_of_tsupport_Ioi χ hχ_supp hχ_pos
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hnx : -x ≠ 0 := neg_ne_zero.mpr hx
  rw [halfWaveAtom_zero_polar_outer d hd χ hχ_smooth hχ_supp hχ_pos r hr x]
  have hcongr :
      (∫ ρ in Ioi (0 : ℝ),
        (((r / ρ) ^ sDecay d : ℝ) : ℂ) * χ ρ * ePhase (-(ρ * r)) *
          (∫ z : Space d, ePhase (-(inner ℝ z (-x))) ∂(sphereMeasure d ρ))) =
      ∫ ρ in Ioi (0 : ℝ),
        (((r / ‖x‖) ^ sDecay d : ℝ) : ℂ) *
          ((χ ρ * b_pos (‖x‖ * ρ)) * ePhase ((‖x‖ - r) * ρ) +
           (χ ρ * b_neg (‖x‖ * ρ)) * ePhase ((-(‖x‖ + r)) * ρ)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun ρ hρ => ?_
    have hρ_pos : 0 < ρ := hρ
    rw [h_eq ρ hρ_pos (-x) hnx, norm_neg]
    have hpow : (((r / ρ) ^ sDecay d : ℝ) : ℂ) * (((ρ / ‖x‖) ^ sDecay d : ℝ) : ℂ) =
        (((r / ‖x‖) ^ sDecay d : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, rpow_div_mul_div hr hρ_pos hx_pos]
    have hep : ePhase (-(ρ * r)) * ePhase (ρ * ‖x‖) = ePhase ((‖x‖ - r) * ρ) := by
      rw [← ePhase_add]
      congr 1
      ring
    have hen : ePhase (-(ρ * r)) * ePhase (-(ρ * ‖x‖)) = ePhase ((-(‖x‖ + r)) * ρ) := by
      rw [← ePhase_add]
      congr 1
      ring
    rw [mul_comm ρ ‖x‖]
    calc (((r / ρ) ^ sDecay d : ℝ) : ℂ) * χ ρ * ePhase (-(ρ * r)) *
          ((((ρ / ‖x‖) ^ sDecay d : ℝ) : ℂ) *
            (ePhase (‖x‖ * ρ) * b_pos (‖x‖ * ρ) + ePhase (-(‖x‖ * ρ)) * b_neg (‖x‖ * ρ)))
        = ((((r / ρ) ^ sDecay d : ℝ) : ℂ) * (((ρ / ‖x‖) ^ sDecay d : ℝ) : ℂ)) *
            (χ ρ * b_pos (‖x‖ * ρ) * (ePhase (-(ρ * r)) * ePhase (ρ * ‖x‖)) +
             χ ρ * b_neg (‖x‖ * ρ) * (ePhase (-(ρ * r)) * ePhase (-(ρ * ‖x‖)))) := by
            rw [mul_comm ρ ‖x‖]
            ring
      _ = (((r / ‖x‖) ^ sDecay d : ℝ) : ℂ) *
            ((χ ρ * b_pos (‖x‖ * ρ)) * ePhase ((‖x‖ - r) * ρ) +
             (χ ρ * b_neg (‖x‖ * ρ)) * ePhase ((-(‖x‖ + r)) * ρ)) := by
            rw [hpow, hep, hen]
  rw [hcongr, integral_const_mul]
  congr 1
  have hsub : Icc ρ₁ ρ₂ ⊆ Ioi (0 : ℝ) := fun t ht => lt_of_lt_of_le hρ₁ ht.1
  have hcont_pos : ContinuousOn (fun ρ : ℝ => (χ ρ * b_pos (‖x‖ * ρ)) * ePhase ((‖x‖ - r) * ρ))
      (Icc ρ₁ ρ₂) := by
    have hb_sc : ContinuousOn (fun ρ : ℝ => b_pos (‖x‖ * ρ)) (Icc ρ₁ ρ₂) :=
      hb_pos.continuousOn.comp (continuous_const.mul continuous_id).continuousOn
        fun ρ hρ => mul_pos hx_pos (hsub hρ)
    exact (hχ_smooth.continuous.continuousOn.mul hb_sc).mul
      (continuous_ePhase_mul (‖x‖ - r)).continuousOn
  have hcont_neg : ContinuousOn (fun ρ : ℝ => (χ ρ * b_neg (‖x‖ * ρ)) * ePhase ((-(‖x‖ + r)) * ρ))
      (Icc ρ₁ ρ₂) := by
    have hb_sc : ContinuousOn (fun ρ : ℝ => b_neg (‖x‖ * ρ)) (Icc ρ₁ ρ₂) :=
      hb_neg.continuousOn.comp (continuous_const.mul continuous_id).continuousOn
        fun ρ hρ => mul_pos hx_pos (hsub hρ)
    exact (hχ_smooth.continuous.continuousOn.mul hb_sc).mul
      (continuous_ePhase_mul (-(‖x‖ + r))).continuousOn
  have hint_pos : IntegrableOn (fun ρ : ℝ => (χ ρ * b_pos (‖x‖ * ρ)) * ePhase ((‖x‖ - r) * ρ))
      (Ioi (0 : ℝ)) volume :=
    integrableOn_Ioi_of_support_Icc hρ₁ hcont_pos fun t ht => by simp [hχ_zero t ht]
  have hint_neg : IntegrableOn (fun ρ : ℝ => (χ ρ * b_neg (‖x‖ * ρ)) * ePhase ((-(‖x‖ + r)) * ρ))
      (Ioi (0 : ℝ)) volume :=
    integrableOn_Ioi_of_support_Icc hρ₁ hcont_neg fun t ht => by simp [hχ_zero t ht]
  exact integral_add hint_pos hint_neg

private lemma halfWaveAtom_zero_inner_decay (d : ℕ) (hd : 3 ≤ d)
    (χ : ℝ → ℂ) (hχ_smooth : ContDiff ℝ (∞ : WithTop ℕ∞) χ)
    (hχ_supp : HasCompactSupport χ) (hχ_pos : tsupport χ ⊆ Ioi (0 : ℝ)) (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (r : ℝ), 1 ≤ r → ∀ (x : Space d), ‖x‖ < r / 2 →
      ‖halfWaveAtom χ (0, r) x‖ ≤ C * (1 + |‖x‖ - r|) ^ (-(N : ℝ)) := by
  obtain ⟨ρ₁, ρ₂, hρ₁, hρ₁₂, hχ_zero⟩ := exists_support_Icc_of_tsupport_Ioi χ hχ_supp hχ_pos
  let g : ℝ → ℂ := fun ρ => ((ρ ^ sDecay d : ℝ) : ℂ) * χ ρ
  have hg_smooth : ContDiffOn ℝ (∞ : WithTop ℕ∞) g (Ioi (0 : ℝ)) :=
    (contDiffOn_ofReal_rpow (sDecay d)).mul hχ_smooth.contDiffOn
  have hg_supp : ∀ t : ℝ, t ∉ Icc ρ₁ ρ₂ → g t = 0 := fun t ht => by
    simp [g, hχ_zero t ht]
  set M := N + d
  have hcontM : ContinuousOn (iteratedDeriv M g) (Icc (ρ₁ / 2) (ρ₂ + 1)) :=
    (contDiffOn_iteratedDeriv_of_isOpen hg_smooth isOpen_Ioi M).continuousOn.mono
      fun t ht => lt_of_lt_of_le (by positivity : (0 : ℝ) < ρ₁ / 2) ht.1
  obtain ⟨B₀, hB₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hcontM
  set B := max B₀ 1
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  set μS : ℝ := (volume : Measure (Space d)).toSphere.real Set.univ
  have hμS_nn : 0 ≤ μS := measureReal_nonneg
  set C₀ : ℝ := (2 : ℝ) ^ sDecay d * ((2 * Real.pi)⁻¹) ^ M *
    (1 / 2 : ℝ) ^ (sDecay d - (d : ℝ)) * (3 : ℝ) ^ (N : ℝ) *
    (B * (ρ₂ + 1 - ρ₁ / 2)) * (μS + 1)
  have hC₀_pos : 0 < C₀ := by
    have hL : 0 < ρ₂ + 1 - ρ₁ / 2 := by linarith
    dsimp only [C₀]
    positivity
  refine ⟨C₀, hC₀_pos, fun r hr x hx => ?_⟩
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr
  rw [halfWaveAtom_zero_polar_inner d hd χ hχ_smooth hχ_supp hχ_pos r hr_pos x,
    norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hr_pos.le _)]
  have hinner : ∀ u : Metric.sphere (0 : Space d) 1,
      ‖∫ ρ in Ioi (0 : ℝ), g ρ * ePhase ((inner ℝ x (u : Space d) - r) * ρ)‖ ≤
        ((2 * Real.pi)⁻¹) ^ M * (r ^ sDecay d)⁻¹ *
          ((2 : ℝ) ^ sDecay d * (1 / 2 : ℝ) ^ (sDecay d - (d : ℝ)) * (3 : ℝ) ^ (N : ℝ) *
            (B * (ρ₂ + 1 - ρ₁ / 2)) * (1 + |‖x‖ - r|) ^ (-(N : ℝ))) := by
    intro u
    set α : ℝ := inner ℝ x (u : Space d) - r with hα_def
    have hu_norm : ‖(u : Space d)‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
    have hcs : |inner ℝ x (u : Space d)| ≤ ‖x‖ := by
      have := abs_real_inner_le_norm x (u : Space d)
      rwa [hu_norm, mul_one] at this
    have hα_neg : α < 0 := by
      have h1 : inner ℝ x (u : Space d) ≤ ‖x‖ := le_trans (le_abs_self _) hcs
      linarith
    have hα_abs : |α| = r - inner ℝ x (u : Space d) := by
      rw [abs_of_neg hα_neg, hα_def]
      ring
    have hα_ge_diff : r - ‖x‖ ≤ |α| := by
      have h1 : inner ℝ x (u : Space d) ≤ ‖x‖ := le_trans (le_abs_self _) hcs
      linarith
    have hα_gt_half_r : r / 2 < |α| := by linarith
    have hα_ge_half : (1 / 2 : ℝ) ≤ |α| := by linarith
    have hα_pos : 0 < |α| := by linarith
    have hα_ne : α ≠ 0 := abs_pos.mp hα_pos
    have h1_add_le : 1 + |‖x‖ - r| ≤ 3 * |α| := by
      rw [abs_of_neg (by linarith : ‖x‖ - r < 0)]
      linarith
    have hraw := ibp_ePhase_bound hρ₁ hρ₁₂ hg_smooth hg_supp M (B := B)
      (fun t ht => le_trans (hB₀ t ht) (le_max_left B₀ 1)) α hα_ne
    have hr_le : r ^ sDecay d ≤ (2 : ℝ) ^ sDecay d * |α| ^ sDecay d := by
      rw [← Real.mul_rpow (by norm_num) hα_pos.le]
      exact Real.rpow_le_rpow hr_pos.le (by linarith) (sDecay_pos hd).le
    have hsplit : |α| ^ sDecay d * (|α|⁻¹) ^ M =
        |α| ^ (sDecay d - (d : ℝ)) * |α| ^ (-(N : ℝ)) := by
      rw [← Real.rpow_natCast |α|⁻¹ M, Real.inv_rpow hα_pos.le, ← Real.rpow_neg hα_pos.le,
        ← Real.rpow_add hα_pos, ← Real.rpow_add hα_pos]
      congr 1
      simp only [M]
      push_cast
      ring
    have hsd_le : sDecay d - (d : ℝ) ≤ 0 := by
      unfold sDecay
      have : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      linarith
    have hhalf_bd : |α| ^ (sDecay d - (d : ℝ)) ≤ (1 / 2 : ℝ) ^ (sDecay d - (d : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by norm_num) hα_ge_half hsd_le
    have hN_bd : |α| ^ (-(N : ℝ)) ≤ (3 : ℝ) ^ (N : ℝ) * (1 + |‖x‖ - r|) ^ (-(N : ℝ)) := by
      have hu_pos : 0 < 1 + |‖x‖ - r| := by linarith [abs_nonneg (‖x‖ - r)]
      have h1 : |α| ^ (-(N : ℝ)) ≤ ((1 + |‖x‖ - r|) / 3) ^ (-(N : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by simp)
      have h2 : ((1 + |‖x‖ - r|) / 3) ^ (-(N : ℝ)) =
          (3 : ℝ) ^ (N : ℝ) * (1 + |‖x‖ - r|) ^ (-(N : ℝ)) := by
        rw [Real.div_rpow hu_pos.le (by norm_num),
          Real.rpow_neg (x := 3) (by norm_num), div_inv_eq_mul, mul_comm]
      linarith
    have hcomb : r ^ sDecay d * ((2 * Real.pi * |α|)⁻¹) ^ M ≤
        ((2 * Real.pi)⁻¹) ^ M * (2 : ℝ) ^ sDecay d * (1 / 2 : ℝ) ^ (sDecay d - (d : ℝ)) *
          (3 : ℝ) ^ (N : ℝ) * (1 + |‖x‖ - r|) ^ (-(N : ℝ)) := by
      rw [mul_inv, mul_pow]
      calc r ^ sDecay d * (((2 * Real.pi)⁻¹) ^ M * (|α|⁻¹) ^ M)
          = ((2 * Real.pi)⁻¹) ^ M * (r ^ sDecay d * (|α|⁻¹) ^ M) := by ring
        _ ≤ ((2 * Real.pi)⁻¹) ^ M * (((2 : ℝ) ^ sDecay d * |α| ^ sDecay d) * (|α|⁻¹) ^ M) := by
            gcongr
        _ = ((2 * Real.pi)⁻¹) ^ M * (2 : ℝ) ^ sDecay d * (|α| ^ sDecay d * (|α|⁻¹) ^ M) := by
            ring
        _ = ((2 * Real.pi)⁻¹) ^ M * (2 : ℝ) ^ sDecay d *
              (|α| ^ (sDecay d - (d : ℝ)) * |α| ^ (-(N : ℝ))) := by rw [hsplit]
        _ ≤ ((2 * Real.pi)⁻¹) ^ M * (2 : ℝ) ^ sDecay d *
              ((1 / 2 : ℝ) ^ (sDecay d - (d : ℝ)) *
                ((3 : ℝ) ^ (N : ℝ) * (1 + |‖x‖ - r|) ^ (-(N : ℝ)))) := by
            gcongr
        _ = ((2 * Real.pi)⁻¹) ^ M * (2 : ℝ) ^ sDecay d * (1 / 2 : ℝ) ^ (sDecay d - (d : ℝ)) *
              (3 : ℝ) ^ (N : ℝ) * (1 + |‖x‖ - r|) ^ (-(N : ℝ)) := by ring
    have hrs_pos : 0 < r ^ sDecay d := Real.rpow_pos_of_pos hr_pos _
    have hL_nn : 0 ≤ B * (ρ₂ + 1 - ρ₁ / 2) := mul_nonneg hB_pos.le (by linarith)
    calc ‖∫ ρ in Ioi (0 : ℝ), g ρ * ePhase (α * ρ)‖
        ≤ ((2 * Real.pi * |α|)⁻¹) ^ M * (B * (ρ₂ + 1 - ρ₁ / 2)) := hraw
      _ = (r ^ sDecay d)⁻¹ * (r ^ sDecay d * ((2 * Real.pi * |α|)⁻¹) ^ M) *
            (B * (ρ₂ + 1 - ρ₁ / 2)) := by
          rw [← mul_assoc (r ^ sDecay d)⁻¹, inv_mul_cancel₀ hrs_pos.ne', one_mul]
      _ ≤ (r ^ sDecay d)⁻¹ *
            (((2 * Real.pi)⁻¹) ^ M * (2 : ℝ) ^ sDecay d * (1 / 2 : ℝ) ^ (sDecay d - (d : ℝ)) *
              (3 : ℝ) ^ (N : ℝ) * (1 + |‖x‖ - r|) ^ (-(N : ℝ))) *
            (B * (ρ₂ + 1 - ρ₁ / 2)) := by
          gcongr
      _ = ((2 * Real.pi)⁻¹) ^ M * (r ^ sDecay d)⁻¹ *
            ((2 : ℝ) ^ sDecay d * (1 / 2 : ℝ) ^ (sDecay d - (d : ℝ)) * (3 : ℝ) ^ (N : ℝ) *
              (B * (ρ₂ + 1 - ρ₁ / 2)) * (1 + |‖x‖ - r|) ^ (-(N : ℝ))) := by ring
  have hint_bd :
      ‖∫ u : Metric.sphere (0 : Space d) 1,
        (∫ ρ in Ioi (0 : ℝ), g ρ * ePhase ((inner ℝ x (u : Space d) - r) * ρ))
        ∂(volume : Measure (Space d)).toSphere‖ ≤
      (((2 * Real.pi)⁻¹) ^ M * (r ^ sDecay d)⁻¹ *
        ((2 : ℝ) ^ sDecay d * (1 / 2 : ℝ) ^ (sDecay d - (d : ℝ)) * (3 : ℝ) ^ (N : ℝ) *
          (B * (ρ₂ + 1 - ρ₁ / 2)) * (1 + |‖x‖ - r|) ^ (-(N : ℝ)))) * μS :=
    norm_integral_le_of_norm_le_const (μ := (volume : Measure (Space d)).toSphere)
      (Filter.Eventually.of_forall hinner)
  have hrs_pos : 0 < r ^ sDecay d := Real.rpow_pos_of_pos hr_pos _
  calc r ^ sDecay d *
        ‖∫ u : Metric.sphere (0 : Space d) 1,
          (∫ ρ in Ioi (0 : ℝ), g ρ * ePhase ((inner ℝ x (u : Space d) - r) * ρ))
          ∂(volume : Measure (Space d)).toSphere‖
      ≤ r ^ sDecay d *
          ((((2 * Real.pi)⁻¹) ^ M * (r ^ sDecay d)⁻¹ *
            ((2 : ℝ) ^ sDecay d * (1 / 2 : ℝ) ^ (sDecay d - (d : ℝ)) * (3 : ℝ) ^ (N : ℝ) *
              (B * (ρ₂ + 1 - ρ₁ / 2)) * (1 + |‖x‖ - r|) ^ (-(N : ℝ)))) * μS) :=
        mul_le_mul_of_nonneg_left hint_bd hrs_pos.le
    _ = ((2 : ℝ) ^ sDecay d * ((2 * Real.pi)⁻¹) ^ M *
          (1 / 2 : ℝ) ^ (sDecay d - (d : ℝ)) * (3 : ℝ) ^ (N : ℝ) *
          (B * (ρ₂ + 1 - ρ₁ / 2)) * μS) * (1 + |‖x‖ - r|) ^ (-(N : ℝ)) := by
        have h1 : r ^ sDecay d * (r ^ sDecay d)⁻¹ = 1 := mul_inv_cancel₀ hrs_pos.ne'
        calc r ^ sDecay d *
              ((((2 * Real.pi)⁻¹) ^ M * (r ^ sDecay d)⁻¹ *
                ((2 : ℝ) ^ sDecay d * (1 / 2 : ℝ) ^ (sDecay d - (d : ℝ)) * (3 : ℝ) ^ (N : ℝ) *
                  (B * (ρ₂ + 1 - ρ₁ / 2)) * (1 + |‖x‖ - r|) ^ (-(N : ℝ)))) * μS)
            = (r ^ sDecay d * (r ^ sDecay d)⁻¹) *
                (((2 : ℝ) ^ sDecay d * ((2 * Real.pi)⁻¹) ^ M *
                  (1 / 2 : ℝ) ^ (sDecay d - (d : ℝ)) * (3 : ℝ) ^ (N : ℝ) *
                  (B * (ρ₂ + 1 - ρ₁ / 2)) * μS) * (1 + |‖x‖ - r|) ^ (-(N : ℝ))) := by ring
          _ = ((2 : ℝ) ^ sDecay d * ((2 * Real.pi)⁻¹) ^ M *
                (1 / 2 : ℝ) ^ (sDecay d - (d : ℝ)) * (3 : ℝ) ^ (N : ℝ) *
                (B * (ρ₂ + 1 - ρ₁ / 2)) * μS) * (1 + |‖x‖ - r|) ^ (-(N : ℝ)) := by
              rw [h1, one_mul]
    _ ≤ C₀ * (1 + |‖x‖ - r|) ^ (-(N : ℝ)) := by
        have hL_nn : 0 ≤ ρ₂ + 1 - ρ₁ / 2 := by linarith
        have hu_nn : 0 ≤ (1 + |‖x‖ - r|) ^ (-(N : ℝ)) :=
          Real.rpow_nonneg (by linarith [abs_nonneg (‖x‖ - r)]) _
        refine mul_le_mul_of_nonneg_right ?_ hu_nn
        simp only [C₀]
        have hfac_nn : 0 ≤ (2 : ℝ) ^ sDecay d * ((2 * Real.pi)⁻¹) ^ M *
            (1 / 2 : ℝ) ^ (sDecay d - (d : ℝ)) * (3 : ℝ) ^ (N : ℝ) *
            (B * (ρ₂ + 1 - ρ₁ / 2)) := by
          have h1 : 0 ≤ (2 : ℝ) ^ sDecay d := Real.rpow_nonneg (by norm_num) _
          have h2 : 0 ≤ ((2 * Real.pi)⁻¹) ^ M := pow_nonneg (inv_nonneg.mpr (by positivity)) M
          have h3 : 0 ≤ (1 / 2 : ℝ) ^ (sDecay d - (d : ℝ)) := Real.rpow_nonneg (by norm_num) _
          have h4 : 0 ≤ (3 : ℝ) ^ (N : ℝ) := Real.rpow_nonneg (by norm_num) _
          have h5 : 0 ≤ B * (ρ₂ + 1 - ρ₁ / 2) := mul_nonneg hB_pos.le hL_nn
          positivity
        exact mul_le_mul_of_nonneg_left (by linarith) hfac_nn

private lemma halfWaveAtom_zero_outer_decay (d : ℕ) (hd : 3 ≤ d) (hSig : SigmaExpansionProp d)
    (χ : ℝ → ℂ) (hχ_smooth : ContDiff ℝ (∞ : WithTop ℕ∞) χ)
    (hχ_supp : HasCompactSupport χ) (hχ_pos : tsupport χ ⊆ Ioi (0 : ℝ)) (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (r : ℝ), 1 ≤ r → ∀ (x : Space d), r / 2 ≤ ‖x‖ →
      ‖halfWaveAtom χ (0, r) x‖ ≤ C * (1 + |‖x‖ - r|) ^ (-(N : ℝ)) := by
  obtain ⟨b_pos, b_neg, hb_pos, hb_neg, h_eq, h_all, _⟩ := hSig
  obtain ⟨ρ₁, ρ₂, hρ₁, hρ₁₂, hχ_zero⟩ := exists_support_Icc_of_tsupport_Ioi χ hχ_supp hχ_pos
  have hpos_bd : ∀ k : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ v : ℝ, 0 < v → (0 : ℝ) ≤ v →
      ‖iteratedDeriv k b_pos v‖ ≤ C * v ^ ((0 : ℝ) - (k : ℝ)) := by
    intro k
    obtain ⟨C, hC, h⟩ := h_all k
    refine ⟨C, hC, fun v hv _ => ?_⟩
    simpa [zero_sub] using (h v hv).1
  have hneg_bd : ∀ k : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ v : ℝ, 0 < v → (0 : ℝ) ≤ v →
      ‖iteratedDeriv k b_neg v‖ ≤ C * v ^ ((0 : ℝ) - (k : ℝ)) := by
    intro k
    obtain ⟨C, hC, h⟩ := h_all k
    refine ⟨C, hC, fun v hv _ => ?_⟩
    simpa [zero_sub] using (h v hv).2
  obtain ⟨Bp0, hBp0_pos, hBp0⟩ := iteratedDeriv_mul_scale_bound hχ_smooth hb_pos hρ₁ hρ₁₂ 0 0 0
    (fun k _ => hpos_bd k)
  obtain ⟨BpN, hBpN_pos, hBpN⟩ := iteratedDeriv_mul_scale_bound hχ_smooth hb_pos hρ₁ hρ₁₂ N 0 0
    (fun k _ => hpos_bd k)
  obtain ⟨Bn0, hBn0_pos, hBn0⟩ := iteratedDeriv_mul_scale_bound hχ_smooth hb_neg hρ₁ hρ₁₂ 0 0 0
    (fun k _ => hneg_bd k)
  obtain ⟨BnN, hBnN_pos, hBnN⟩ := iteratedDeriv_mul_scale_bound hχ_smooth hb_neg hρ₁ hρ₁₂ N 0 0
    (fun k _ => hneg_bd k)
  set L := ρ₂ + 1 - ρ₁ / 2 with hL
  have hL_pos : 0 < L := by linarith
  set C := (2 : ℝ) ^ sDecay d *
    ((2 : ℝ) ^ N * (Bp0 + ((2 * Real.pi)⁻¹) ^ N * BpN) * L +
     (2 : ℝ) ^ N * (Bn0 + ((2 * Real.pi)⁻¹) ^ N * BnN) * L)
  have hC_pos : 0 < C := by
    have hpi : 0 ≤ ((2 * Real.pi)⁻¹) ^ N := pow_nonneg (inv_nonneg.mpr (by positivity)) N
    dsimp only [C]
    positivity
  refine ⟨C, hC_pos, fun r hr x hx => ?_⟩
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have hx_pos : 0 < ‖x‖ := by linarith
  have hx_ne : x ≠ 0 := norm_pos_iff.mp hx_pos
  rw [halfWaveAtom_zero_eq_sig_split hd hb_pos hb_neg h_eq hχ_smooth hχ_supp hχ_pos hr_pos hx_ne,
    norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (div_nonneg hr_pos.le hx_pos.le) _)]
  have hfac : (r / ‖x‖) ^ sDecay d ≤ (2 : ℝ) ^ sDecay d := by
    refine Real.rpow_le_rpow (div_nonneg hr_pos.le hx_pos.le) ?_ (sDecay_pos hd).le
    rw [div_le_iff₀ hx_pos]
    linarith
  have hu0 : ∀ t ∈ Icc (ρ₁ / 2) (ρ₂ + 1), (0 : ℝ) ≤ ‖x‖ * t :=
    fun t ht => mul_nonneg hx_pos.le (by linarith [ht.1])
  have hgp_smooth : ContDiffOn ℝ (∞ : WithTop ℕ∞) (fun ρ => χ ρ * b_pos (‖x‖ * ρ)) (Ioi (0 : ℝ)) :=
    hχ_smooth.contDiffOn.mul
      (hb_pos.comp (contDiffOn_const.mul contDiffOn_id) (fun s (hs : 0 < s) => mul_pos hx_pos hs))
  have hgn_smooth : ContDiffOn ℝ (∞ : WithTop ℕ∞) (fun ρ => χ ρ * b_neg (‖x‖ * ρ)) (Ioi (0 : ℝ)) :=
    hχ_smooth.contDiffOn.mul
      (hb_neg.comp (contDiffOn_const.mul contDiffOn_id) (fun s (hs : 0 < s) => mul_pos hx_pos hs))
  have hpos_int : ‖∫ ρ in Ioi (0 : ℝ), (χ ρ * b_pos (‖x‖ * ρ)) * ePhase ((‖x‖ - r) * ρ)‖ ≤
      (2 : ℝ) ^ N * (Bp0 + ((2 * Real.pi)⁻¹) ^ N * BpN) * L * (1 + |‖x‖ - r|) ^ (-(N : ℝ)) := by
    refine ibp_ePhase_one_add_bound hρ₁ hρ₁₂ hgp_smooth (fun t ht => by simp [hχ_zero t ht])
      N hBp0_pos.le hBpN_pos.le ?_ ?_ (‖x‖ - r)
    · intro t ht
      simpa [iteratedDeriv_zero, Real.rpow_zero, mul_one] using hBp0 hx_pos hu0 t ht
    · intro t ht
      simpa [Real.rpow_zero, mul_one] using hBpN hx_pos hu0 t ht
  have hneg_int : ‖∫ ρ in Ioi (0 : ℝ), (χ ρ * b_neg (‖x‖ * ρ)) * ePhase ((-(‖x‖ + r)) * ρ)‖ ≤
      (2 : ℝ) ^ N * (Bn0 + ((2 * Real.pi)⁻¹) ^ N * BnN) * L * (1 + |‖x‖ - r|) ^ (-(N : ℝ)) := by
    have h1 := ibp_ePhase_one_add_bound hρ₁ hρ₁₂ hgn_smooth (fun t ht => by simp [hχ_zero t ht])
      N hBn0_pos.le hBnN_pos.le
      (fun t ht => by simpa [iteratedDeriv_zero, Real.rpow_zero, mul_one] using hBn0 hx_pos hu0 t ht)
      (fun t ht => by simpa [Real.rpow_zero, mul_one] using hBnN hx_pos hu0 t ht)
      (-(‖x‖ + r))
    have hpow_le : (1 + |-(‖x‖ + r)|) ^ (-(N : ℝ)) ≤ (1 + |‖x‖ - r|) ^ (-(N : ℝ)) := by
      refine Real.rpow_le_rpow_of_nonpos (by linarith [abs_nonneg (‖x‖ - r)]) ?_ (by simp)
      rw [abs_neg, abs_of_pos (show (0 : ℝ) < ‖x‖ + r by linarith)]
      have : |‖x‖ - r| ≤ ‖x‖ + r := by
        rw [abs_le]
        constructor <;> linarith
      linarith
    have hcoeff_nn : 0 ≤ (2 : ℝ) ^ N * (Bn0 + ((2 * Real.pi)⁻¹) ^ N * BnN) * L := by
      have hpi : 0 ≤ ((2 * Real.pi)⁻¹) ^ N := pow_nonneg (inv_nonneg.mpr (by positivity)) N
      positivity
    exact le_trans h1 (mul_le_mul_of_nonneg_left hpow_le hcoeff_nn)
  set Ipos : ℂ := ∫ ρ in Ioi (0 : ℝ), (χ ρ * b_pos (‖x‖ * ρ)) * ePhase ((‖x‖ - r) * ρ)
  set Ineg : ℂ := ∫ ρ in Ioi (0 : ℝ), (χ ρ * b_neg (‖x‖ * ρ)) * ePhase ((-(‖x‖ + r)) * ρ)
  have hsum_bd : ‖Ipos + Ineg‖ ≤
      ((2 : ℝ) ^ N * (Bp0 + ((2 * Real.pi)⁻¹) ^ N * BpN) * L +
       (2 : ℝ) ^ N * (Bn0 + ((2 * Real.pi)⁻¹) ^ N * BnN) * L) *
        (1 + |‖x‖ - r|) ^ (-(N : ℝ)) := by
    calc ‖Ipos + Ineg‖ ≤ ‖Ipos‖ + ‖Ineg‖ := norm_add_le Ipos Ineg
      _ ≤ (2 : ℝ) ^ N * (Bp0 + ((2 * Real.pi)⁻¹) ^ N * BpN) * L * (1 + |‖x‖ - r|) ^ (-(N : ℝ)) +
          (2 : ℝ) ^ N * (Bn0 + ((2 * Real.pi)⁻¹) ^ N * BnN) * L * (1 + |‖x‖ - r|) ^ (-(N : ℝ)) :=
        add_le_add hpos_int hneg_int
      _ = ((2 : ℝ) ^ N * (Bp0 + ((2 * Real.pi)⁻¹) ^ N * BpN) * L +
           (2 : ℝ) ^ N * (Bn0 + ((2 * Real.pi)⁻¹) ^ N * BnN) * L) *
            (1 + |‖x‖ - r|) ^ (-(N : ℝ)) := by ring
  calc (r / ‖x‖) ^ sDecay d * ‖Ipos + Ineg‖
      ≤ (2 : ℝ) ^ sDecay d *
          (((2 : ℝ) ^ N * (Bp0 + ((2 * Real.pi)⁻¹) ^ N * BpN) * L +
            (2 : ℝ) ^ N * (Bn0 + ((2 * Real.pi)⁻¹) ^ N * BnN) * L) *
            (1 + |‖x‖ - r|) ^ (-(N : ℝ))) :=
        mul_le_mul hfac hsum_bd (norm_nonneg _) (by positivity)
    _ = C * (1 + |‖x‖ - r|) ^ (-(N : ℝ)) := by
        simp only [C]
        ring

private lemma halfWaveAtom_zero_pointwise_decay (d : ℕ) (hd : 3 ≤ d) (hSig : SigmaExpansionProp d)
    (χ : ℝ → ℂ) (hχ_smooth : ContDiff ℝ (∞ : WithTop ℕ∞) χ)
    (hχ_supp : HasCompactSupport χ) (hχ_pos : tsupport χ ⊆ Ioi (0 : ℝ)) (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (r : ℝ), 1 ≤ r → ∀ (x : Space d),
      ‖halfWaveAtom χ (0, r) x‖ ≤ C * (1 + |‖x‖ - r|) ^ (-(N : ℝ)) := by
  obtain ⟨C₁, hC₁, h1⟩ := halfWaveAtom_zero_inner_decay d hd χ hχ_smooth hχ_supp hχ_pos N
  obtain ⟨C₂, hC₂, h2⟩ := halfWaveAtom_zero_outer_decay d hd hSig χ hχ_smooth hχ_supp hχ_pos N
  refine ⟨max C₁ C₂, lt_of_lt_of_le hC₁ (le_max_left _ _), fun r hr x => ?_⟩
  have hpow_nonneg : 0 ≤ (1 + |‖x‖ - r|) ^ (-(N : ℝ)) :=
    Real.rpow_nonneg (by linarith [abs_nonneg (‖x‖ - r)]) _
  rcases lt_or_ge ‖x‖ (r / 2) with hlt | hge
  · exact le_trans (h1 r hr x hlt) (mul_le_mul_of_nonneg_right (le_max_left _ _) hpow_nonneg)
  · exact le_trans (h2 r hr x hge) (mul_le_mul_of_nonneg_right (le_max_right _ _) hpow_nonneg)

private lemma lintegral_Ioi_one_add_sq_inv_le_one :
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (((1 + t) ^ 2)⁻¹) ≤ ENNReal.ofReal 1 := by
  let g : ℕ → ℝ → ℝ≥0∞ := fun n =>
    (Ioc (0 : ℝ) (n : ℝ)).indicator (fun t => ENNReal.ofReal (((1 + t) ^ 2)⁻¹))
  have hmeas_base : Measurable (fun t : ℝ => ENNReal.ofReal (((1 + t) ^ 2)⁻¹)) :=
    ENNReal.measurable_ofReal.comp (((measurable_const.add measurable_id).pow_const 2).inv)
  have hmeas : ∀ n : ℕ, Measurable (g n) := fun n => hmeas_base.indicator measurableSet_Ioc
  have hmono : Monotone g := by
    intro m n hmn t
    apply Set.indicator_le_indicator_of_subset
    · intro x hx
      exact ⟨hx.1, le_trans hx.2 (Nat.cast_le.mpr hmn)⟩
    · intro _
      exact zero_le
  have hsup : (fun t : ℝ => (Ioi (0 : ℝ)).indicator (fun s => ENNReal.ofReal (((1 + s) ^ 2)⁻¹)) t) =
      fun t => ⨆ n : ℕ, g n t := by
    ext t
    by_cases ht : 0 < t
    · rw [Set.indicator_of_mem ht]
      apply le_antisymm
      · refine le_iSup_of_le (Nat.ceil t) ?_
        simp [g, ht, Nat.le_ceil t]
      · refine iSup_le fun n => ?_
        by_cases hn : t ∈ Ioc (0 : ℝ) (n : ℝ)
        · simp [g, hn]
        · simp [g, hn]
    · simp only [Set.indicator, Set.mem_Ioi, if_neg ht]
      symm
      refine le_antisymm (iSup_le fun n => ?_) zero_le
      have hnot : t ∉ Ioc (0 : ℝ) (n : ℝ) := fun h => ht h.1
      simp [g, hnot]
  rw [← lintegral_indicator measurableSet_Ioi, hsup, lintegral_iSup hmeas hmono]
  refine iSup_le fun n => ?_
  rw [lintegral_indicator measurableSet_Ioc]
  have hcont : ContinuousOn (fun t : ℝ => ((1 + t) ^ 2)⁻¹) (Icc (0 : ℝ) (n : ℝ)) := by
    intro t ht
    have h1 : 0 < 1 + t := by linarith [ht.1]
    have hpos : (1 + t) ^ 2 ≠ 0 := pow_ne_zero 2 h1.ne'
    have hsq : ContinuousAt (fun s : ℝ => (1 + s) ^ 2) t :=
      (((continuous_const : Continuous (fun _ : ℝ => (1 : ℝ))).add continuous_id).pow 2).continuousAt
    exact (hsq.inv₀ hpos).continuousWithinAt
  have hint : IntegrableOn (fun t : ℝ => ((1 + t) ^ 2)⁻¹) (Ioc (0 : ℝ) (n : ℝ)) volume :=
    hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hnn : 0 ≤ᵐ[volume.restrict (Ioc (0 : ℝ) (n : ℝ))] (fun t : ℝ => ((1 + t) ^ 2)⁻¹) :=
    Filter.Eventually.of_forall fun t => inv_nonneg.mpr (sq_nonneg _)
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn]
  have hftc : (∫ t in Ioc (0 : ℝ) (n : ℝ), ((1 + t) ^ 2)⁻¹) =
      -(1 + (n : ℝ))⁻¹ - (-(1 + (0 : ℝ))⁻¹) := by
    rw [← intervalIntegral.integral_of_le (Nat.cast_nonneg n)]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s : ℝ => -(1 + s)⁻¹) ?_ ?_
    · intro t ht
      rw [Set.uIcc_of_le (Nat.cast_nonneg n)] at ht
      have h1 : 1 + t ≠ 0 := by linarith [ht.1]
      have hd1 : HasDerivAt (fun s : ℝ => 1 + s) 1 t := by
        simpa using (hasDerivAt_id t).const_add (1 : ℝ)
      have hd2 : HasDerivAt (fun s : ℝ => -(1 + s)⁻¹) (-(-1 / (1 + t) ^ 2)) t :=
        (hd1.inv h1).neg
      convert hd2 using 1
      simp only [neg_div, neg_neg, one_div]
    · exact hcont.intervalIntegrable_of_Icc (Nat.cast_nonneg n)
  rw [hftc]
  apply ENNReal.ofReal_le_ofReal
  have hinv : 0 ≤ (1 + (n : ℝ))⁻¹ := inv_nonneg.mpr (by positivity)
  linarith

private lemma lintegral_one_add_abs_rpow_neg_two_le :
    ∫⁻ t : ℝ, ENNReal.ofReal ((1 + |t|) ^ (-2 : ℝ)) ≤ ENNReal.ofReal 2 := by
  have heq : ∀ t : ℝ, (1 + |t|) ^ (-2 : ℝ) = ((1 + |t|) ^ 2)⁻¹ := fun t => by
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by linarith [abs_nonneg t]),
      Real.rpow_natCast]
  simp_rw [heq]
  rw [← lintegral_add_compl (fun t : ℝ => ENNReal.ofReal (((1 + |t|) ^ 2)⁻¹)) measurableSet_Ioi]
  have hpos : ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (((1 + |t|) ^ 2)⁻¹) ≤ ENNReal.ofReal 1 := by
    have hcongr : ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (((1 + |t|) ^ 2)⁻¹) =
        ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (((1 + t) ^ 2)⁻¹) := by
      rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi]
      congr 1
      ext t
      by_cases ht : t ∈ Ioi (0 : ℝ)
      · simp [Set.indicator, ht, abs_of_pos ht]
      · simp [Set.indicator, ht]
    rw [hcongr]
    exact lintegral_Ioi_one_add_sq_inv_le_one
  have hneg : ∫⁻ t in (Ioi (0 : ℝ))ᶜ, ENNReal.ofReal (((1 + |t|) ^ 2)⁻¹) ≤ ENNReal.ofReal 1 := by
    rw [← lintegral_indicator measurableSet_Ioi.compl]
    have hmp := negLIE.measurePreserving.lintegral_comp_emb
      negLIE.toHomeomorph.measurableEmbedding
      (((Ioi (0 : ℝ))ᶜ).indicator (fun t => ENNReal.ofReal (((1 + |t|) ^ 2)⁻¹)))
    rw [← hmp]
    have hfun : (fun t : ℝ =>
          ((Ioi (0 : ℝ))ᶜ).indicator (fun s => ENNReal.ofReal (((1 + |s|) ^ 2)⁻¹))
            (negLIE t)) =
        (Ici (0 : ℝ)).indicator (fun t => ENNReal.ofReal (((1 + t) ^ 2)⁻¹)) := by
      ext t
      change ((Ioi (0 : ℝ))ᶜ).indicator (fun s => ENNReal.ofReal (((1 + |s|) ^ 2)⁻¹)) (-t) = _
      simp only [Set.indicator, Set.mem_compl_iff, Set.mem_Ioi, not_lt, Set.mem_Ici]
      by_cases ht : 0 ≤ t
      · rw [if_pos (by linarith : -t ≤ 0), if_pos ht, abs_neg, abs_of_nonneg ht]
      · have ht' : t < 0 := not_le.mp ht
        rw [if_neg (not_le.mpr (by linarith : 0 < -t)), if_neg ht]
    rw [hfun, lintegral_indicator measurableSet_Ici]
    have hae : (Ioi (0 : ℝ) : Set ℝ) =ᵐ[volume] Ici (0 : ℝ) := Ioi_ae_eq_Ici
    rw [← setLIntegral_congr hae]
    exact lintegral_Ioi_one_add_sq_inv_le_one
  calc (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (((1 + |t|) ^ 2)⁻¹)) +
          (∫⁻ t in (Ioi (0 : ℝ))ᶜ, ENNReal.ofReal (((1 + |t|) ^ 2)⁻¹))
      ≤ ENNReal.ofReal 1 + ENNReal.ofReal 1 := add_le_add hpos hneg
    _ = ENNReal.ofReal 2 := by rw [← ENNReal.ofReal_add zero_le_one zero_le_one]; norm_num

private lemma integrable_one_add_abs_rpow_neg_two :
    Integrable (fun t : ℝ => (1 + |t|) ^ (-2 : ℝ)) volume := by
  refine ⟨?_, ?_⟩
  · have hcont : Continuous (fun t : ℝ => (1 + |t|) ^ (-2 : ℝ)) := by
      refine Continuous.rpow (continuous_const.add continuous_abs) continuous_const ?_
      intro t
      exact Or.inl (show (0 : ℝ) < 1 + |t| by linarith [abs_nonneg t]).ne'
    exact hcont.aestronglyMeasurable
  · rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun t =>
      Real.rpow_nonneg (by linarith [abs_nonneg t]) _)]
    exact lt_of_le_of_lt lintegral_one_add_abs_rpow_neg_two_le ENNReal.ofReal_lt_top

private lemma integral_one_add_abs_rpow_neg_two_le :
    (∫ t : ℝ, (1 + |t|) ^ (-2 : ℝ)) ≤ 2 := by
  rw [← ENNReal.ofReal_le_ofReal_iff (by norm_num : (0 : ℝ) ≤ 2),
    ofReal_integral_eq_lintegral_ofReal integrable_one_add_abs_rpow_neg_two
      (Filter.Eventually.of_forall fun t => Real.rpow_nonneg (by linarith [abs_nonneg t]) _)]
  exact lintegral_one_add_abs_rpow_neg_two_le

private lemma lintegral_radial_shell_bound (d : ℕ) (hd : 3 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (r : ℝ), 1 ≤ r →
      ∫⁻ x : Space d, ENNReal.ofReal ((1 + |‖x‖ - r|) ^ (-((d + 1 : ℕ) : ℝ))) ≤
        ENNReal.ofReal (C * r ^ ((d : ℝ) - 1)) := by
  haveI : Nontrivial (Space d) := by
    refine ⟨⟨EuclideanSpace.single ⟨0, by omega⟩ 1, 0, ?_⟩⟩
    intro h
    have h0 := congr_arg (fun v : Space d => v ⟨0, by omega⟩) h
    simp at h0
  set C₀ : ℝ := 2 * (d : ℝ) * (volume : Measure (Space d)).real (Metric.ball 0 1) + 1 with hC₀_def
  have hC₀_pos : 0 < C₀ := by
    have h1 : 0 ≤ (volume : Measure (Space d)).real (Metric.ball 0 1) := measureReal_nonneg
    have h2 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
    nlinarith
  refine ⟨C₀, hC₀_pos, fun r hr => ?_⟩
  let f : ℝ → ℝ := fun y => (1 + |y - r|) ^ (-((d + 1 : ℕ) : ℝ))
  have hf_nn : ∀ y : ℝ, 0 ≤ f y := fun y =>
    Real.rpow_nonneg (by linarith [abs_nonneg (y - r)]) _
  have hdom : ∀ y ∈ Ioi (0 : ℝ),
      y ^ (d - 1) * f y ≤ r ^ (d - 1) * (1 + |y - r|) ^ (-2 : ℝ) := by
    intro y hy
    have hy_pos : 0 < y := hy
    have hu_pos : 0 < 1 + |y - r| := by linarith [abs_nonneg (y - r)]
    have hy_le : y ≤ r * (1 + |y - r|) := by
      have habs : y - r ≤ |y - r| := le_abs_self (y - r)
      have h1 : |y - r| ≤ r * |y - r| := le_mul_of_one_le_left (abs_nonneg _) hr
      linarith
    have hpow : y ^ (d - 1) ≤ r ^ (d - 1) * (1 + |y - r|) ^ (d - 1) := by
      calc y ^ (d - 1) ≤ (r * (1 + |y - r|)) ^ (d - 1) :=
            pow_le_pow_left₀ hy_pos.le hy_le (d - 1)
        _ = r ^ (d - 1) * (1 + |y - r|) ^ (d - 1) := mul_pow _ _ _
    calc y ^ (d - 1) * f y
        ≤ (r ^ (d - 1) * (1 + |y - r|) ^ (d - 1)) * f y :=
          mul_le_mul_of_nonneg_right hpow (hf_nn y)
      _ = r ^ (d - 1) * ((1 + |y - r|) ^ (d - 1) * (1 + |y - r|) ^ (-((d + 1 : ℕ) : ℝ))) := by
          ring
      _ = r ^ (d - 1) * (1 + |y - r|) ^ (-2 : ℝ) := by
          congr 1
          rw [← Real.rpow_natCast (1 + |y - r|) (d - 1), ← Real.rpow_add hu_pos]
          congr 1
          have hsub : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega), Nat.cast_one]
          rw [hsub]
          push_cast
          ring
  have hint_shift : Integrable (fun y : ℝ => (1 + |y - r|) ^ (-2 : ℝ)) volume := by
    have hcomp := ((measurePreserving_add_right (volume : Measure ℝ) (-r)).integrable_comp_emb
      (Homeomorph.addRight (-r)).measurableEmbedding).mpr integrable_one_add_abs_rpow_neg_two
    simpa [Function.comp_def, sub_eq_add_neg] using hcomp
  have hint_dom : Integrable (fun y : ℝ => r ^ (d - 1) * (1 + |y - r|) ^ (-2 : ℝ)) volume :=
    hint_shift.const_mul (r ^ (d - 1))
  have hint_Ioi : IntegrableOn (fun y : ℝ => y ^ (Module.finrank ℝ (Space d) - 1) • f y)
      (Ioi (0 : ℝ)) volume := by
    rw [finrank_euclideanSpace_fin]
    refine hint_dom.integrableOn.mono' ?_ ?_
    · have hcont : Continuous (fun y : ℝ => y ^ (d - 1) • f y) := by
        simp only [smul_eq_mul]
        refine (continuous_pow (d - 1)).mul ?_
        refine Continuous.rpow (continuous_const.add (continuous_id.sub continuous_const).abs)
          continuous_const ?_
        intro y
        exact Or.inl (show (0 : ℝ) < 1 + |y - r| by linarith [abs_nonneg (y - r)]).ne'
      exact hcont.aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      simp only [smul_eq_mul, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (pow_nonneg hy.le _) (hf_nn y))]
      exact hdom y hy
  have hint_space : Integrable (fun x : Space d => f ‖x‖) volume :=
    (integrable_fun_norm_addHaar volume).mpr hint_Ioi
  rw [← ofReal_integral_eq_lintegral_ofReal hint_space
    (Filter.Eventually.of_forall fun x => hf_nn ‖x‖)]
  rw [integral_fun_norm_addHaar volume, finrank_euclideanSpace_fin]
  apply ENNReal.ofReal_le_ofReal
  have hint_le : (∫ y in Ioi (0 : ℝ), y ^ (d - 1) • f y) ≤ r ^ (d - 1) * 2 := by
    have htr : (∫ y : ℝ, (1 + |y - r|) ^ (-2 : ℝ)) = ∫ t : ℝ, (1 + |t|) ^ (-2 : ℝ) := by
      have h := (measurePreserving_add_right (volume : Measure ℝ) (-r)).integral_comp
        (Homeomorph.addRight (-r)).measurableEmbedding (fun t : ℝ => (1 + |t|) ^ (-2 : ℝ))
      simpa [sub_eq_add_neg] using h
    calc (∫ y in Ioi (0 : ℝ), y ^ (d - 1) • f y)
        ≤ ∫ y in Ioi (0 : ℝ), r ^ (d - 1) * (1 + |y - r|) ^ (-2 : ℝ) := by
          refine setIntegral_mono_on ?_ hint_dom.integrableOn measurableSet_Ioi fun y hy => ?_
          · simpa [finrank_euclideanSpace_fin] using hint_Ioi
          · simp only [smul_eq_mul]
            exact hdom y hy
      _ ≤ ∫ y : ℝ, r ^ (d - 1) * (1 + |y - r|) ^ (-2 : ℝ) := by
          refine setIntegral_le_integral hint_dom (Filter.Eventually.of_forall fun y => ?_)
          exact mul_nonneg (pow_nonneg (by linarith) _)
            (Real.rpow_nonneg (by linarith [abs_nonneg (y - r)]) _)
      _ = r ^ (d - 1) * ∫ y : ℝ, (1 + |y - r|) ^ (-2 : ℝ) := integral_const_mul _ _
      _ = r ^ (d - 1) * ∫ t : ℝ, (1 + |t|) ^ (-2 : ℝ) := by rw [htr]
      _ ≤ r ^ (d - 1) * 2 :=
          mul_le_mul_of_nonneg_left integral_one_add_abs_rpow_neg_two_le (pow_nonneg (by linarith) _)
  have hpow_eq : r ^ (d - 1) = r ^ ((d : ℝ) - 1) := by
    rw [← Real.rpow_natCast r (d - 1), Nat.cast_sub (by omega), Nat.cast_one]
  have hball_nn : 0 ≤ (volume : Measure (Space d)).real (Metric.ball 0 1) := measureReal_nonneg
  simp only [smul_eq_mul] at hint_le
  simp only [nsmul_eq_mul, smul_eq_mul, mul_assoc]
  rw [← hpow_eq]
  have hrpow_nn : 0 ≤ r ^ (d - 1) := pow_nonneg (by linarith) _
  have h1 : (d : ℝ) * ((volume : Measure (Space d)).real (Metric.ball 0 1) *
      ∫ y in Ioi (0 : ℝ), y ^ (d - 1) * f y) ≤
      (d : ℝ) * ((volume : Measure (Space d)).real (Metric.ball 0 1) * (r ^ (d - 1) * 2)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hint_le hball_nn) (Nat.cast_nonneg d)
  have h2 : (d : ℝ) * ((volume : Measure (Space d)).real (Metric.ball 0 1) * (r ^ (d - 1) * 2)) ≤
      C₀ * r ^ (d - 1) := by
    have : C₀ * r ^ (d - 1) -
        (d : ℝ) * ((volume : Measure (Space d)).real (Metric.ball 0 1) * (r ^ (d - 1) * 2)) =
        r ^ (d - 1) := by
      rw [hC₀_def]
      ring
    linarith
  exact le_trans h1 h2

private lemma halfWaveAtom_zero_pointwise_approx (d : ℕ) (hd : 3 ≤ d) (hSig : SigmaExpansionProp d)
    (χ : ℝ → ℂ) (hχ_smooth : ContDiff ℝ (∞ : WithTop ℕ∞) χ)
    (hχ_supp : HasCompactSupport χ) (hχ_pos : tsupport χ ⊆ Ioi (0 : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (r : ℝ), 1 ≤ r → ∀ (x : Space d),
      ‖halfWaveAtom χ (0, r) x - radialProfile d χ (‖x‖ - r)‖ ≤
        C * r⁻¹ * (1 + |‖x‖ - r|) ^ (-((d + 1 : ℕ) : ℝ)) := by
  obtain ⟨ρ₁, ρ₂, hρ₁, hρ₁₂, hχ_zero⟩ := exists_support_Icc_of_tsupport_Ioi χ hχ_supp hχ_pos
  obtain ⟨C_in, hC_in, h_in⟩ :=
    halfWaveAtom_zero_inner_decay d hd χ hχ_smooth hχ_supp hχ_pos (d + 2)
  obtain ⟨C_out2, hC_out2, h_out2⟩ :=
    halfWaveAtom_zero_outer_decay d hd hSig χ hχ_smooth hχ_supp hχ_pos (d + 2)
  obtain ⟨C_out1, hC_out1, h_out1⟩ :=
    halfWaveAtom_zero_outer_decay d hd hSig χ hχ_smooth hχ_supp hχ_pos (d + 1)
  obtain ⟨b_pos, b_neg, hb_pos, hb_neg, h_eq, h_all, h_asymp⟩ := hSig
  obtain ⟨C_prof2, hC_prof2, h_prof2⟩ :=
    radialProfile_decay d χ hχ_smooth hχ_supp hχ_pos (d + 2)
  obtain ⟨C_prof1, hC_prof1, h_prof1⟩ :=
    radialProfile_decay d χ hχ_smooth hχ_supp hχ_pos (d + 1)
  set b₀ : ℂ := ePhase (-((d : ℝ) - 1) / 8)
  have hrem_smooth : ContDiffOn ℝ (∞ : WithTop ℕ∞) (fun t => b_pos t - b₀) (Ioi (0 : ℝ)) :=
    hb_pos.sub contDiffOn_const
  have hrem_bd : ∀ k : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ v : ℝ, 0 < v → (1 : ℝ) ≤ v →
      ‖iteratedDeriv k (fun t => b_pos t - b₀) v‖ ≤ C * v ^ ((-1 : ℝ) - (k : ℝ)) := by
    intro k
    obtain ⟨C, hC, h⟩ := h_asymp k
    exact ⟨C, hC, fun v _ hv1 => (h v hv1).1⟩
  have hneg_bd : ∀ k : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ v : ℝ, 0 < v → (0 : ℝ) ≤ v →
      ‖iteratedDeriv k b_neg v‖ ≤ C * v ^ ((0 : ℝ) - (k : ℝ)) := by
    intro k
    obtain ⟨C, hC, h⟩ := h_all k
    refine ⟨C, hC, fun v hv _ => ?_⟩
    simpa [zero_sub] using (h v hv).2
  obtain ⟨Br0, hBr0_pos, hBr0⟩ := iteratedDeriv_mul_scale_bound hχ_smooth hrem_smooth hρ₁ hρ₁₂
    0 (-1) 1 (fun k _ => hrem_bd k)
  obtain ⟨Br1, hBr1_pos, hBr1⟩ := iteratedDeriv_mul_scale_bound hχ_smooth hrem_smooth hρ₁ hρ₁₂
    (d + 1) (-1) 1 (fun k _ => hrem_bd k)
  obtain ⟨Bn0, hBn0_pos, hBn0⟩ := iteratedDeriv_mul_scale_bound hχ_smooth hb_neg hρ₁ hρ₁₂
    0 0 0 (fun k _ => hneg_bd k)
  obtain ⟨Bn2, hBn2_pos, hBn2⟩ := iteratedDeriv_mul_scale_bound hχ_smooth hb_neg hρ₁ hρ₁₂
    (d + 2) 0 0 (fun k _ => hneg_bd k)
  set r₀ : ℝ := max 1 (4 / ρ₁)
  have hr₀_pos : 0 < r₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  set L : ℝ := ρ₂ + 1 - ρ₁ / 2 with hL_def
  have hL_pos : 0 < L := by linarith
  set C_case1 : ℝ := 2 * (C_in + C_prof2)
  set C_case2 : ℝ := C_out2 + C_prof2
  set C_case3 : ℝ := r₀ * (C_out1 + C_prof1)
  set C_term1 : ℝ := (2 : ℝ) ^ sDecay d *
    ((2 : ℝ) ^ (d + 1) * (2 * Br0 + ((2 * Real.pi)⁻¹) ^ (d + 1) * (2 * Br1)) * L)
  set C_term2 : ℝ := (2 : ℝ) ^ sDecay d *
    ((2 : ℝ) ^ (d + 2) * (Bn0 + ((2 * Real.pi)⁻¹) ^ (d + 2) * Bn2) * L)
  set C_term3 : ℝ := sDecay d * (2 : ℝ) ^ (sDecay d - 1) * 2 * C_prof2
  set C_case4 : ℝ := C_term1 + C_term2 + C_term3
  set C : ℝ := max (max C_case1 C_case2) (max C_case3 C_case4)
  have hC_case1_pos : 0 < C_case1 := by dsimp only [C_case1]; positivity
  have hC_pos : 0 < C := lt_of_lt_of_le hC_case1_pos
    (le_trans (le_max_left _ _) (le_max_left _ _))
  refine ⟨C, hC_pos, fun r hr x => ?_⟩
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have hu_pos : 0 < 1 + |‖x‖ - r| := by linarith [abs_nonneg (‖x‖ - r)]
  have hpow_nn : 0 ≤ (1 + |‖x‖ - r|) ^ (-((d + 1 : ℕ) : ℝ)) := Real.rpow_nonneg hu_pos.le _
  have hsplit_u : (1 + |‖x‖ - r|) ^ (-((d + 2 : ℕ) : ℝ)) =
      (1 + |‖x‖ - r|)⁻¹ * (1 + |‖x‖ - r|) ^ (-((d + 1 : ℕ) : ℝ)) := by
    rw [← Real.rpow_neg_one (1 + |‖x‖ - r|), ← Real.rpow_add hu_pos]
    congr 1
    push_cast
    ring
  by_cases hx_lt : ‖x‖ < r / 2
  · have hu_ge : r / 2 ≤ 1 + |‖x‖ - r| := by
      rw [abs_of_neg (by linarith : ‖x‖ - r < 0)]
      linarith
    have hinv_le : (1 + |‖x‖ - r|)⁻¹ ≤ 2 * r⁻¹ := by
      calc (1 + |‖x‖ - r|)⁻¹ ≤ (r / 2)⁻¹ := inv_anti₀ (by positivity) hu_ge
        _ = 2 * r⁻¹ := by rw [inv_div, div_eq_mul_inv]
    have htri : ‖halfWaveAtom χ (0, r) x - radialProfile d χ (‖x‖ - r)‖ ≤
        (C_in + C_prof2) * (1 + |‖x‖ - r|) ^ (-((d + 2 : ℕ) : ℝ)) := by
      calc ‖halfWaveAtom χ (0, r) x - radialProfile d χ (‖x‖ - r)‖
          ≤ ‖halfWaveAtom χ (0, r) x‖ + ‖radialProfile d χ (‖x‖ - r)‖ := norm_sub_le _ _
        _ ≤ C_in * (1 + |‖x‖ - r|) ^ (-((d + 2 : ℕ) : ℝ)) +
            C_prof2 * (1 + |‖x‖ - r|) ^ (-((d + 2 : ℕ) : ℝ)) :=
          add_le_add (h_in r hr x hx_lt) (h_prof2 (‖x‖ - r))
        _ = (C_in + C_prof2) * (1 + |‖x‖ - r|) ^ (-((d + 2 : ℕ) : ℝ)) := by ring
    calc ‖halfWaveAtom χ (0, r) x - radialProfile d χ (‖x‖ - r)‖
        ≤ (C_in + C_prof2) * ((1 + |‖x‖ - r|)⁻¹ * (1 + |‖x‖ - r|) ^ (-((d + 1 : ℕ) : ℝ))) := by
          rw [← hsplit_u]; exact htri
      _ ≤ (C_in + C_prof2) * ((2 * r⁻¹) * (1 + |‖x‖ - r|) ^ (-((d + 1 : ℕ) : ℝ))) := by
          gcongr
      _ = C_case1 * r⁻¹ * (1 + |‖x‖ - r|) ^ (-((d + 1 : ℕ) : ℝ)) := by
          simp only [C_case1]; ring
      _ ≤ C * r⁻¹ * (1 + |‖x‖ - r|) ^ (-((d + 1 : ℕ) : ℝ)) := by
          gcongr
          exact le_trans (le_max_left _ _) (le_max_left _ _)
  · push_neg at hx_lt
    by_cases hx_gt : 2 * r < ‖x‖
    · have hu_ge : r ≤ 1 + |‖x‖ - r| := by
        rw [abs_of_pos (by linarith : 0 < ‖x‖ - r)]
        linarith
      have hinv_le : (1 + |‖x‖ - r|)⁻¹ ≤ r⁻¹ := inv_anti₀ hr_pos hu_ge
      have htri : ‖halfWaveAtom χ (0, r) x - radialProfile d χ (‖x‖ - r)‖ ≤
          (C_out2 + C_prof2) * (1 + |‖x‖ - r|) ^ (-((d + 2 : ℕ) : ℝ)) := by
        calc ‖halfWaveAtom χ (0, r) x - radialProfile d χ (‖x‖ - r)‖
            ≤ ‖halfWaveAtom χ (0, r) x‖ + ‖radialProfile d χ (‖x‖ - r)‖ := norm_sub_le _ _
          _ ≤ C_out2 * (1 + |‖x‖ - r|) ^ (-((d + 2 : ℕ) : ℝ)) +
              C_prof2 * (1 + |‖x‖ - r|) ^ (-((d + 2 : ℕ) : ℝ)) :=
            add_le_add (h_out2 r hr x hx_lt) (h_prof2 (‖x‖ - r))
          _ = (C_out2 + C_prof2) * (1 + |‖x‖ - r|) ^ (-((d + 2 : ℕ) : ℝ)) := by ring
      calc ‖halfWaveAtom χ (0, r) x - radialProfile d χ (‖x‖ - r)‖
          ≤ (C_out2 + C_prof2) * ((1 + |‖x‖ - r|)⁻¹ * (1 + |‖x‖ - r|) ^ (-((d + 1 : ℕ) : ℝ))) := by
            rw [← hsplit_u]; exact htri
        _ ≤ (C_out2 + C_prof2) * (r⁻¹ * (1 + |‖x‖ - r|) ^ (-((d + 1 : ℕ) : ℝ))) := by gcongr
        _ = C_case2 * r⁻¹ * (1 + |‖x‖ - r|) ^ (-((d + 1 : ℕ) : ℝ)) := by
            simp only [C_case2]; ring
        _ ≤ C * r⁻¹ * (1 + |‖x‖ - r|) ^ (-((d + 1 : ℕ) : ℝ)) := by
            gcongr
            exact le_trans (le_max_right _ _) (le_max_left _ _)
    · push_neg at hx_gt
      by_cases hr_small : r < r₀
      · have h1_le : 1 ≤ r₀ * r⁻¹ := by
          rw [← div_eq_mul_inv, one_le_div hr_pos]
          exact hr_small.le
        have htri : ‖halfWaveAtom χ (0, r) x - radialProfile d χ (‖x‖ - r)‖ ≤
            (C_out1 + C_prof1) * (1 + |‖x‖ - r|) ^ (-((d + 1 : ℕ) : ℝ)) := by
          calc ‖halfWaveAtom χ (0, r) x - radialProfile d χ (‖x‖ - r)‖
              ≤ ‖halfWaveAtom χ (0, r) x‖ + ‖radialProfile d χ (‖x‖ - r)‖ := norm_sub_le _ _
            _ ≤ C_out1 * (1 + |‖x‖ - r|) ^ (-((d + 1 : ℕ) : ℝ)) +
                C_prof1 * (1 + |‖x‖ - r|) ^ (-((d + 1 : ℕ) : ℝ)) :=
              add_le_add (h_out1 r hr x hx_lt) (h_prof1 (‖x‖ - r))
            _ = (C_out1 + C_prof1) * (1 + |‖x‖ - r|) ^ (-((d + 1 : ℕ) : ℝ)) := by ring
        calc ‖halfWaveAtom χ (0, r) x - radialProfile d χ (‖x‖ - r)‖
            ≤ (C_out1 + C_prof1) * 1 * (1 + |‖x‖ - r|) ^ (-((d + 1 : ℕ) : ℝ)) := by
              simpa [mul_one] using htri
          _ ≤ (C_out1 + C_prof1) * (r₀ * r⁻¹) * (1 + |‖x‖ - r|) ^ (-((d + 1 : ℕ) : ℝ)) := by
              gcongr
          _ = C_case3 * r⁻¹ * (1 + |‖x‖ - r|) ^ (-((d + 1 : ℕ) : ℝ)) := by
              simp only [C_case3]; ring
          _ ≤ C * r⁻¹ * (1 + |‖x‖ - r|) ^ (-((d + 1 : ℕ) : ℝ)) := by
              gcongr
              exact le_trans (le_max_left _ _) (le_max_right _ _)
      · push_neg at hr_small
        have hx_pos : 0 < ‖x‖ := by linarith
        have hx_ne : x ≠ 0 := norm_pos_iff.mp hx_pos
        have hfac_val : (r / ‖x‖) ^ sDecay d ≤ (2 : ℝ) ^ sDecay d := by
          refine Real.rpow_le_rpow (div_nonneg hr_pos.le hx_pos.le) ?_ (sDecay_pos hd).le
          rw [div_le_iff₀ hx_pos]
          linarith
        have hprof_eq : radialProfile d χ (‖x‖ - r) =
            ∫ ρ in Ioi (0 : ℝ), (χ ρ * b₀) * ePhase ((‖x‖ - r) * ρ) := by
          unfold radialProfile
          rw [← integral_const_mul]
          congr 1
          ext ρ
          simp only [b₀]
          rw [mul_comm ρ (‖x‖ - r)]
          ring
        have hsub : Icc ρ₁ ρ₂ ⊆ Ioi (0 : ℝ) := fun t ht => lt_of_lt_of_le hρ₁ ht.1
        have hint_rem : IntegrableOn
            (fun ρ : ℝ => (χ ρ * (b_pos (‖x‖ * ρ) - b₀)) * ePhase ((‖x‖ - r) * ρ))
            (Ioi (0 : ℝ)) volume := by
          have hcont : ContinuousOn
              (fun ρ : ℝ => (χ ρ * (b_pos (‖x‖ * ρ) - b₀)) * ePhase ((‖x‖ - r) * ρ))
              (Icc ρ₁ ρ₂) := by
            have hb_sc : ContinuousOn (fun ρ : ℝ => b_pos (‖x‖ * ρ) - b₀) (Icc ρ₁ ρ₂) :=
              hrem_smooth.continuousOn.comp (continuous_const.mul continuous_id).continuousOn
                fun ρ hρ => mul_pos hx_pos (hsub hρ)
            exact (hχ_smooth.continuous.continuousOn.mul hb_sc).mul
              (continuous_ePhase_mul (‖x‖ - r)).continuousOn
          exact integrableOn_Ioi_of_support_Icc hρ₁ hcont fun t ht => by simp [hχ_zero t ht]
        have hint_b0 : IntegrableOn (fun ρ : ℝ => (χ ρ * b₀) * ePhase ((‖x‖ - r) * ρ))
            (Ioi (0 : ℝ)) volume := by
          have hcont : ContinuousOn (fun ρ : ℝ => (χ ρ * b₀) * ePhase ((‖x‖ - r) * ρ))
              (Icc ρ₁ ρ₂) :=
            (hχ_smooth.continuous.continuousOn.mul continuousOn_const).mul
              (continuous_ePhase_mul (‖x‖ - r)).continuousOn
          exact integrableOn_Ioi_of_support_Icc hρ₁ hcont fun t ht => by simp [hχ_zero t ht]
        have hpos_decomp :
            (∫ ρ in Ioi (0 : ℝ), (χ ρ * b_pos (‖x‖ * ρ)) * ePhase ((‖x‖ - r) * ρ)) =
            (∫ ρ in Ioi (0 : ℝ), (χ ρ * (b_pos (‖x‖ * ρ) - b₀)) * ePhase ((‖x‖ - r) * ρ)) +
              radialProfile d χ (‖x‖ - r) := by
          rw [hprof_eq, ← integral_add hint_rem hint_b0]
          congr 1
          ext ρ
          ring
        have hdecomp :
            halfWaveAtom χ (0, r) x - radialProfile d χ (‖x‖ - r) =
            (((r / ‖x‖) ^ sDecay d : ℝ) : ℂ) *
              (∫ ρ in Ioi (0 : ℝ), (χ ρ * (b_pos (‖x‖ * ρ) - b₀)) * ePhase ((‖x‖ - r) * ρ)) +
            (((r / ‖x‖) ^ sDecay d : ℝ) : ℂ) *
              (∫ ρ in Ioi (0 : ℝ), (χ ρ * b_neg (‖x‖ * ρ)) * ePhase ((-(‖x‖ + r)) * ρ)) +
            ((((r / ‖x‖) ^ sDecay d - 1 : ℝ) : ℂ)) * radialProfile d χ (‖x‖ - r) := by
          rw [halfWaveAtom_zero_eq_sig_split hd hb_pos hb_neg h_eq hχ_smooth hχ_supp hχ_pos hr_pos
            hx_ne, hpos_decomp]
          push_cast
          ring
        have hinvx_le : ‖x‖⁻¹ ≤ 2 * r⁻¹ := by
          calc ‖x‖⁻¹ ≤ (r / 2)⁻¹ := inv_anti₀ (by positivity) hx_lt
            _ = 2 * r⁻¹ := by rw [inv_div, div_eq_mul_inv]
        have hu1 : ∀ t ∈ Icc (ρ₁ / 2) (ρ₂ + 1), (1 : ℝ) ≤ ‖x‖ * t := by
          intro t ht
          have hr4 : 4 / ρ₁ ≤ r := le_trans (le_max_right 1 (4 / ρ₁)) hr_small
          have hrρ : 4 ≤ r * ρ₁ := by
            rwa [div_le_iff₀ hρ₁] at hr4
          calc (1 : ℝ) = (4 : ℝ) / 4 := by norm_num
            _ ≤ (r * ρ₁) / 4 := by linarith
            _ = (r / 2) * (ρ₁ / 2) := by ring
            _ ≤ ‖x‖ * t := mul_le_mul hx_lt ht.1 (by positivity) hx_pos.le
        have hu0 : ∀ t ∈ Icc (ρ₁ / 2) (ρ₂ + 1), (0 : ℝ) ≤ ‖x‖ * t :=
          fun t ht => mul_nonneg hx_pos.le (by linarith [ht.1])
        have hgrem_smooth : ContDiffOn ℝ (∞ : WithTop ℕ∞)
            (fun ρ => χ ρ * (b_pos (‖x‖ * ρ) - b₀)) (Ioi (0 : ℝ)) :=
          hχ_smooth.contDiffOn.mul
            (hrem_smooth.comp (contDiffOn_const.mul contDiffOn_id)
              (fun s (hs : 0 < s) => mul_pos hx_pos hs))
        have hgn_smooth : ContDiffOn ℝ (∞ : WithTop ℕ∞)
            (fun ρ => χ ρ * b_neg (‖x‖ * ρ)) (Ioi (0 : ℝ)) :=
          hχ_smooth.contDiffOn.mul
            (hb_neg.comp (contDiffOn_const.mul contDiffOn_id)
              (fun s (hs : 0 < s) => mul_pos hx_pos hs))
        have hbd_term1 :
            ‖(((r / ‖x‖) ^ sDecay d : ℝ) : ℂ) *
              (∫ ρ in Ioi (0 : ℝ), (χ ρ * (b_pos (‖x‖ * ρ) - b₀)) * ePhase ((‖x‖ - r) * ρ))‖ ≤
            C_term1 * r⁻¹ * (1 + |‖x‖ - r|) ^ (-((d + 1 : ℕ) : ℝ)) := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (Real.rpow_nonneg (div_nonneg hr_pos.le hx_pos.le) _)]
          have h1 := ibp_ePhase_one_add_bound hρ₁ hρ₁₂ hgrem_smooth
            (fun t ht => by simp [hχ_zero t ht]) (d + 1)
            (by positivity : 0 ≤ 2 * Br0 * r⁻¹) (by positivity : 0 ≤ 2 * Br1 * r⁻¹)
            (fun t ht => by
              have h := hBr0 hx_pos hu1 t ht
              rw [iteratedDeriv_zero, Real.rpow_neg_one] at h
              calc ‖χ t * (b_pos (‖x‖ * t) - b₀)‖ ≤ Br0 * ‖x‖⁻¹ := h
                _ ≤ Br0 * (2 * r⁻¹) := mul_le_mul_of_nonneg_left hinvx_le hBr0_pos.le
                _ = 2 * Br0 * r⁻¹ := by ring)
            (fun t ht => by
              have h := hBr1 hx_pos hu1 t ht
              rw [Real.rpow_neg_one] at h
              calc ‖iteratedDeriv (d + 1) (fun s => χ s * (b_pos (‖x‖ * s) - b₀)) t‖
                  ≤ Br1 * ‖x‖⁻¹ := h
                _ ≤ Br1 * (2 * r⁻¹) := mul_le_mul_of_nonneg_left hinvx_le hBr1_pos.le
                _ = 2 * Br1 * r⁻¹ := by ring)
            (‖x‖ - r)
          calc (r / ‖x‖) ^ sDecay d *
                ‖∫ ρ in Ioi (0 : ℝ), (χ ρ * (b_pos (‖x‖ * ρ) - b₀)) * ePhase ((‖x‖ - r) * ρ)‖
              ≤ (2 : ℝ) ^ sDecay d *
                  ((2 : ℝ) ^ (d + 1) * (2 * Br0 * r⁻¹ + ((2 * Real.pi)⁻¹) ^ (d + 1) * (2 * Br1 * r⁻¹)) *
                    L * (1 + |‖x‖ - r|) ^ (-((d + 1 : ℕ) : ℝ))) :=
                mul_le_mul hfac_val h1 (norm_nonneg _) (by positivity)
            _ = C_term1 * r⁻¹ * (1 + |‖x‖ - r|) ^ (-((d + 1 : ℕ) : ℝ)) := by
                simp only [C_term1]
                ring
        have hbd_term2 :
            ‖(((r / ‖x‖) ^ sDecay d : ℝ) : ℂ) *
              (∫ ρ in Ioi (0 : ℝ), (χ ρ * b_neg (‖x‖ * ρ)) * ePhase ((-(‖x‖ + r)) * ρ))‖ ≤
            C_term2 * r⁻¹ * (1 + |‖x‖ - r|) ^ (-((d + 1 : ℕ) : ℝ)) := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (Real.rpow_nonneg (div_nonneg hr_pos.le hx_pos.le) _)]
          have h1 := ibp_ePhase_one_add_bound hρ₁ hρ₁₂ hgn_smooth
            (fun t ht => by simp [hχ_zero t ht]) (d + 2) hBn0_pos.le hBn2_pos.le
            (fun t ht => by
              simpa [iteratedDeriv_zero, Real.rpow_zero, mul_one] using hBn0 hx_pos hu0 t ht)
            (fun t ht => by
              simpa [Real.rpow_zero, mul_one] using hBn2 hx_pos hu0 t ht)
            (-(‖x‖ + r))
          have hsum_pos : 0 < 1 + |-(‖x‖ + r)| := by linarith [abs_nonneg (-(‖x‖ + r))]
          have hsum_eq : 1 + |-(‖x‖ + r)| = 1 + (‖x‖ + r) := by
            rw [abs_neg, abs_of_pos (show (0 : ℝ) < ‖x‖ + r by linarith)]
          have hpow_neg2 : (1 + |-(‖x‖ + r)|) ^ (-((d + 2 : ℕ) : ℝ)) ≤
              r⁻¹ * (1 + |‖x‖ - r|) ^ (-((d + 1 : ℕ) : ℝ)) := by
            have hsp : (1 + |-(‖x‖ + r)|) ^ (-((d + 2 : ℕ) : ℝ)) =
                (1 + |-(‖x‖ + r)|)⁻¹ * (1 + |-(‖x‖ + r)|) ^ (-((d + 1 : ℕ) : ℝ)) := by
              rw [← Real.rpow_neg_one (1 + |-(‖x‖ + r)|), ← Real.rpow_add hsum_pos]
              congr 1
              push_cast
              ring
            rw [hsp]
            have hinv1 : (1 + |-(‖x‖ + r)|)⁻¹ ≤ r⁻¹ := by
              rw [hsum_eq]
              exact inv_anti₀ hr_pos (by linarith)
            have hpow1 : (1 + |-(‖x‖ + r)|) ^ (-((d + 1 : ℕ) : ℝ)) ≤
                (1 + |‖x‖ - r|) ^ (-((d + 1 : ℕ) : ℝ)) := by
              refine Real.rpow_le_rpow_of_nonpos hu_pos ?_
                (neg_nonpos.mpr (Nat.cast_nonneg (d + 1)))
              rw [hsum_eq]
              have : |‖x‖ - r| ≤ ‖x‖ + r := by
                rw [abs_le]
                constructor <;> linarith
              linarith
            exact mul_le_mul hinv1 hpow1 (Real.rpow_nonneg hsum_pos.le _)
              (inv_nonneg.mpr hr_pos.le)
          have hcoeff_nn : 0 ≤ (2 : ℝ) ^ (d + 2) * (Bn0 + ((2 * Real.pi)⁻¹) ^ (d + 2) * Bn2) * L := by
            have hpi : 0 ≤ ((2 * Real.pi)⁻¹) ^ (d + 2) :=
              pow_nonneg (inv_nonneg.mpr (by positivity)) _
            positivity
          calc (r / ‖x‖) ^ sDecay d *
                ‖∫ ρ in Ioi (0 : ℝ), (χ ρ * b_neg (‖x‖ * ρ)) * ePhase ((-(‖x‖ + r)) * ρ)‖
              ≤ (2 : ℝ) ^ sDecay d *
                  ((2 : ℝ) ^ (d + 2) * (Bn0 + ((2 * Real.pi)⁻¹) ^ (d + 2) * Bn2) * L *
                    (r⁻¹ * (1 + |‖x‖ - r|) ^ (-((d + 1 : ℕ) : ℝ)))) :=
                mul_le_mul hfac_val (le_trans h1 (mul_le_mul_of_nonneg_left hpow_neg2 hcoeff_nn))
                  (norm_nonneg _) (by positivity)
            _ = C_term2 * r⁻¹ * (1 + |‖x‖ - r|) ^ (-((d + 1 : ℕ) : ℝ)) := by
                simp only [C_term2]
                ring
        have hbd_term3 :
            ‖((((r / ‖x‖) ^ sDecay d - 1 : ℝ) : ℂ)) * radialProfile d χ (‖x‖ - r)‖ ≤
            C_term3 * r⁻¹ * (1 + |‖x‖ - r|) ^ (-((d + 1 : ℕ) : ℝ)) := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          have hu_lo : 1 / 2 ≤ r / ‖x‖ := by
            rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) hx_pos]
            linarith
          have hu_hi : r / ‖x‖ ≤ 2 := by
            rw [div_le_iff₀ hx_pos]
            linarith
          have hlip := abs_rpow_sub_one_le (one_le_sDecay hd) hu_lo hu_hi
          have hquot : |r / ‖x‖ - 1| ≤ 2 * |‖x‖ - r| * r⁻¹ := by
            have heq : r / ‖x‖ - 1 = (r - ‖x‖) / ‖x‖ := by
              rw [sub_div, div_self hx_pos.ne']
            rw [heq, abs_div, abs_of_pos hx_pos, abs_sub_comm, div_eq_mul_inv]
            calc |‖x‖ - r| * ‖x‖⁻¹ ≤ |‖x‖ - r| * (2 * r⁻¹) :=
                  mul_le_mul_of_nonneg_left hinvx_le (abs_nonneg _)
              _ = 2 * |‖x‖ - r| * r⁻¹ := by ring
          have hprof_bd := h_prof2 (‖x‖ - r)
          have hdiff_pow : |‖x‖ - r| * (1 + |‖x‖ - r|) ^ (-((d + 2 : ℕ) : ℝ)) ≤
              (1 + |‖x‖ - r|) ^ (-((d + 1 : ℕ) : ℝ)) := by
            rw [hsplit_u, ← mul_assoc]
            have h1 : |‖x‖ - r| * (1 + |‖x‖ - r|)⁻¹ ≤ 1 := by
              rw [← div_eq_mul_inv, div_le_one hu_pos]
              linarith
            calc |‖x‖ - r| * (1 + |‖x‖ - r|)⁻¹ * (1 + |‖x‖ - r|) ^ (-((d + 1 : ℕ) : ℝ))
                ≤ 1 * (1 + |‖x‖ - r|) ^ (-((d + 1 : ℕ) : ℝ)) :=
                  mul_le_mul_of_nonneg_right h1 hpow_nn
              _ = (1 + |‖x‖ - r|) ^ (-((d + 1 : ℕ) : ℝ)) := one_mul _
          have hs_const_nn : 0 ≤ sDecay d * (2 : ℝ) ^ (sDecay d - 1) :=
            mul_nonneg (sDecay_pos hd).le (Real.rpow_nonneg (by norm_num) _)
          calc |(r / ‖x‖) ^ sDecay d - 1| * ‖radialProfile d χ (‖x‖ - r)‖
              ≤ (sDecay d * (2 : ℝ) ^ (sDecay d - 1) * (2 * |‖x‖ - r| * r⁻¹)) *
                  (C_prof2 * (1 + |‖x‖ - r|) ^ (-((d + 2 : ℕ) : ℝ))) :=
                mul_le_mul (le_trans hlip (mul_le_mul_of_nonneg_left hquot hs_const_nn))
                  hprof_bd (norm_nonneg _) (mul_nonneg hs_const_nn (by positivity))
            _ = C_term3 * r⁻¹ * (|‖x‖ - r| * (1 + |‖x‖ - r|) ^ (-((d + 2 : ℕ) : ℝ))) := by
                simp only [C_term3]
                ring
            _ ≤ C_term3 * r⁻¹ * (1 + |‖x‖ - r|) ^ (-((d + 1 : ℕ) : ℝ)) := by
                refine mul_le_mul_of_nonneg_left hdiff_pow ?_
                have : 0 ≤ C_term3 := by
                  simp only [C_term3]
                  exact mul_nonneg (mul_nonneg hs_const_nn (by norm_num)) hC_prof2.le
                exact mul_nonneg this (inv_nonneg.mpr hr_pos.le)
        set T1 : ℂ := (((r / ‖x‖) ^ sDecay d : ℝ) : ℂ) *
          (∫ ρ in Ioi (0 : ℝ), (χ ρ * (b_pos (‖x‖ * ρ) - b₀)) * ePhase ((‖x‖ - r) * ρ))
        set T2 : ℂ := (((r / ‖x‖) ^ sDecay d : ℝ) : ℂ) *
          (∫ ρ in Ioi (0 : ℝ), (χ ρ * b_neg (‖x‖ * ρ)) * ePhase ((-(‖x‖ + r)) * ρ))
        set T3 : ℂ := ((((r / ‖x‖) ^ sDecay d - 1 : ℝ) : ℂ)) * radialProfile d χ (‖x‖ - r)
        rw [hdecomp]
        calc ‖T1 + T2 + T3‖ ≤ ‖T1 + T2‖ + ‖T3‖ := norm_add_le (T1 + T2) T3
          _ ≤ ‖T1‖ + ‖T2‖ + ‖T3‖ := add_le_add (norm_add_le T1 T2) le_rfl
          _ ≤ C_term1 * r⁻¹ * (1 + |‖x‖ - r|) ^ (-((d + 1 : ℕ) : ℝ)) +
              C_term2 * r⁻¹ * (1 + |‖x‖ - r|) ^ (-((d + 1 : ℕ) : ℝ)) +
              C_term3 * r⁻¹ * (1 + |‖x‖ - r|) ^ (-((d + 1 : ℕ) : ℝ)) :=
            add_le_add (add_le_add hbd_term1 hbd_term2) hbd_term3
          _ = C_case4 * r⁻¹ * (1 + |‖x‖ - r|) ^ (-((d + 1 : ℕ) : ℝ)) := by
              simp only [C_case4]; ring
          _ ≤ C * r⁻¹ * (1 + |‖x‖ - r|) ^ (-((d + 1 : ℕ) : ℝ)) := by
              gcongr
              exact le_trans (le_max_right _ _) (le_max_right _ _)

private lemma halfWaveAtom_zero_L1_approx (d : ℕ) (hd : 3 ≤ d) (hSig : SigmaExpansionProp d)
    (χ : ℝ → ℂ) (hχ_smooth : ContDiff ℝ (∞ : WithTop ℕ∞) χ)
    (hχ_supp : HasCompactSupport χ) (hχ_pos : tsupport χ ⊆ Ioi (0 : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (r : ℝ), 1 ≤ r →
      ∫⁻ x : Space d, ENNReal.ofReal ‖halfWaveAtom χ (0, r) x - radialProfile d χ (‖x‖ - r)‖ ≤
        ENNReal.ofReal (C * r ^ ((d : ℝ) - 2)) := by
  obtain ⟨C₁, hC₁, hpt⟩ :=
    halfWaveAtom_zero_pointwise_approx d hd hSig χ hχ_smooth hχ_supp hχ_pos
  obtain ⟨C₂, hC₂, hrad⟩ := lintegral_radial_shell_bound d hd
  refine ⟨C₁ * C₂, mul_pos hC₁ hC₂, fun r hr => ?_⟩
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr
  calc ∫⁻ x : Space d, ENNReal.ofReal ‖halfWaveAtom χ (0, r) x - radialProfile d χ (‖x‖ - r)‖
      ≤ ∫⁻ x : Space d,
          ENNReal.ofReal (C₁ * r⁻¹ * (1 + |‖x‖ - r|) ^ (-((d + 1 : ℕ) : ℝ))) :=
        lintegral_mono fun x => ENNReal.ofReal_le_ofReal (hpt r hr x)
    _ = ENNReal.ofReal (C₁ * r⁻¹) *
          ∫⁻ x : Space d, ENNReal.ofReal ((1 + |‖x‖ - r|) ^ (-((d + 1 : ℕ) : ℝ))) := by
        simp_rw [ENNReal.ofReal_mul (mul_nonneg hC₁.le (inv_nonneg.mpr hr_pos.le))]
        exact lintegral_const_mul' (ENNReal.ofReal (C₁ * r⁻¹)) _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (C₁ * r⁻¹) * ENNReal.ofReal (C₂ * r ^ ((d : ℝ) - 1)) := by
        gcongr
        exact hrad r hr
    _ = ENNReal.ofReal (C₁ * C₂ * r ^ ((d : ℝ) - 2)) := by
        rw [← ENNReal.ofReal_mul (mul_nonneg hC₁.le (inv_nonneg.mpr hr_pos.le))]
        congr 1
        have hexp : r⁻¹ * r ^ ((d : ℝ) - 1) = r ^ ((d : ℝ) - 2) := by
          rw [← Real.rpow_neg_one r, ← Real.rpow_add hr_pos]
          congr 1
          ring
        calc C₁ * r⁻¹ * (C₂ * r ^ ((d : ℝ) - 1))
            = C₁ * C₂ * (r⁻¹ * r ^ ((d : ℝ) - 1)) := by ring
          _ = C₁ * C₂ * r ^ ((d : ℝ) - 2) := by rw [hexp]

/-- **Lemma 2.2 (`lem:FP-asymp`)**: Pointwise rapid shell decay and `L^1` spherical-profile
approximation for `halfWaveAtom χ P`. -/
theorem lem_2_2_FP_asymp (d : ℕ) (hd : 3 ≤ d) (hSig : SigmaExpansionProp d) :
    FPAsympProp d := by
  intro χ hχ_smooth hχ_supp hχ_pos
  refine ⟨?_, ?_, ?_⟩
  · intro N
    obtain ⟨C, hC, hdecay⟩ :=
      halfWaveAtom_zero_pointwise_decay d hd hSig χ hχ_smooth hχ_supp hχ_pos N
    refine ⟨C, hC, fun P hP x => ?_⟩
    rw [halfWaveAtom_eq_translate χ P x]
    exact hdecay P.2 hP (x - P.1)
  · obtain ⟨C, hC, happrox⟩ :=
      halfWaveAtom_zero_L1_approx d hd hSig χ hχ_smooth hχ_supp hχ_pos
    refine ⟨C, hC, fun P hP => ?_⟩
    have htr :
        (∫⁻ x : Space d,
          ENNReal.ofReal ‖halfWaveAtom χ P x - radialProfile d χ (‖x - P.1‖ - P.2)‖) =
        ∫⁻ x : Space d,
          ENNReal.ofReal ‖halfWaveAtom χ (0, P.2) x - radialProfile d χ (‖x‖ - P.2)‖ := by
      simp_rw [halfWaveAtom_eq_translate χ P]
      exact lintegral_sub_right_space
        (fun z => ENNReal.ofReal ‖halfWaveAtom χ (0, P.2) z - radialProfile d χ (‖z‖ - P.2)‖) P.1
    change ∫⁻ x : Space d,
      ENNReal.ofReal ‖halfWaveAtom χ P x - radialProfile d χ (‖x - P.1‖ - P.2)‖ ≤ _
    rw [htr]
    exact happrox P.2 hP
  · obtain ⟨C₁, hC₁, hdecay⟩ :=
      halfWaveAtom_zero_pointwise_decay d hd hSig χ hχ_smooth hχ_supp hχ_pos (d + 1)
    obtain ⟨C₂, hC₂, hrad⟩ := lintegral_radial_shell_bound d hd
    refine ⟨C₁ * C₂, mul_pos hC₁ hC₂, fun P hP => ?_⟩
    have htr : (∫⁻ x : Space d, ENNReal.ofReal ‖halfWaveAtom χ P x‖) =
        ∫⁻ x : Space d, ENNReal.ofReal ‖halfWaveAtom χ (0, P.2) x‖ := by
      simp_rw [halfWaveAtom_eq_translate χ P]
      exact lintegral_sub_right_space (fun z => ENNReal.ofReal ‖halfWaveAtom χ (0, P.2) z‖) P.1
    rw [htr]
    calc ∫⁻ x : Space d, ENNReal.ofReal ‖halfWaveAtom χ (0, P.2) x‖
        ≤ ∫⁻ x : Space d,
            ENNReal.ofReal (C₁ * (1 + |‖x‖ - P.2|) ^ (-((d + 1 : ℕ) : ℝ))) :=
          lintegral_mono fun x => ENNReal.ofReal_le_ofReal (hdecay P.2 hP x)
      _ = ENNReal.ofReal C₁ *
            ∫⁻ x : Space d, ENNReal.ofReal ((1 + |‖x‖ - P.2|) ^ (-((d + 1 : ℕ) : ℝ))) := by
          simp_rw [ENNReal.ofReal_mul hC₁.le]
          exact lintegral_const_mul' (ENNReal.ofReal C₁) _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal C₁ * ENNReal.ofReal (C₂ * P.2 ^ ((d : ℝ) - 1)) := by
          gcongr
          exact hrad P.2 hP
      _ = ENNReal.ofReal (C₁ * C₂ * P.2 ^ ((d : ℝ) - 1)) := by
          rw [← ENNReal.ofReal_mul hC₁.le, mul_assoc]

end

end ZeroLossLocalSmoothing.Proofs
