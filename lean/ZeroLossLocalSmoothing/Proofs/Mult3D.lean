-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ZeroLossLocalSmoothing.Proofs.Wave2Interfaces
public import ZeroLossLocalSmoothing.Proofs.WideContact3D
public import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Lemma 5.4 (`lem:d3-mult`): Average Projection Multiplicity in `d = 3`

Proves `lem_5_4_avg_proj_mult_3d : IteratedRSj0Prop 3 → AvgProjMult3D`.
Combined with `WideContact3D.thm_1_7_ii_from_mult` and `LocalEphi.iterated_RS_j0`,
this completes the proof of Theorem 1.7(ii).
-/

@[expose] public section

open Finset MeasureTheory Set Filter Topology SchwartzMap FourierTransform
open scoped ENNReal ContDiff RealInnerProductSpace

namespace ZeroLossLocalSmoothing.Proofs

noncomputable section

/-! ### 1. Basic 1D Fourier, Phase, and Derivative Helpers -/

private lemma continuous_finset_sum_m3 {α ι E : Type*} [TopologicalSpace α]
    [AddCommMonoid E] [TopologicalSpace E] [ContinuousAdd E]
    (s : Finset ι) {f : ι → α → E} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    have h1 : Continuous (f a) := hf a (Finset.mem_insert_self a s)
    have h2 : Continuous (fun x => ∑ i ∈ s, f i x) :=
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have heq : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [heq]
    exact h1.add h2

private lemma integrable_finset_sum_m3 {α ι E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] (s : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x => ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using integrable_zero α E μ
  | @insert a s ha ih =>
    have h1 : Integrable (f a) μ := hf a (Finset.mem_insert_self a s)
    have h2 : Integrable (fun x => ∑ i ∈ s, f i x) μ :=
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have heq : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [heq]
    exact h1.add h2

private lemma integral_finset_sum_m3 {α ι E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (s : Finset ι) {f : ι → α → E} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h1 : Integrable (f a) μ := hf a (Finset.mem_insert_self a s)
    have h2 : Integrable (fun x => ∑ i ∈ s, f i x) μ :=
      integrable_finset_sum_m3 s fun i hi => hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    rw [integral_add h1 h2, ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

private lemma ePhase_norm_m3 (t : ℝ) : ‖ePhase t‖ = 1 := by
  rw [ePhase]
  have hre : (2 * Real.pi * Complex.I * (t : ℂ)).re = 0 := by
    simp [Complex.mul_re]
  rw [Complex.norm_exp, hre, Real.exp_zero]

private lemma ePhase_add_m3 (a b : ℝ) : ePhase (a + b) = ePhase a * ePhase b := by
  simp only [ePhase, Complex.ofReal_add, mul_add, Complex.exp_add]

private lemma fourier_1d_eq_ePhase (f : ℝ → ℂ) (ρ : ℝ) :
    𝓕 f ρ = ∫ t : ℝ, f t * ePhase (-(t * ρ)) := by
  simp only [Real.fourier_eq, Circle.smul_def, Real.fourierChar_apply, ePhase]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  dsimp only
  rw [smul_eq_mul, mul_comm]
  congr 1
  congr 1
  simp only [RCLike.inner_apply, conj_trivial]
  push_cast
  ring

private lemma fourierInv_1d_eq_ePhase (g : ℝ → ℂ) (t : ℝ) :
    𝓕⁻ g t = ∫ ρ : ℝ, g ρ * ePhase (t * ρ) := by
  simp only [Real.fourierInv_eq, Circle.smul_def, Real.fourierChar_apply, ePhase]
  refine integral_congr_ae (Eventually.of_forall fun ρ => ?_)
  dsimp only
  rw [smul_eq_mul, mul_comm]
  congr 1
  congr 1
  simp only [RCLike.inner_apply, conj_trivial]
  push_cast
  ring

private lemma ofReal_norm_eq_eNorm_m3 {E : Type*} [SeminormedAddCommGroup E] (x : E) :
    ENNReal.ofReal ‖x‖ = ‖x‖ₑ := by
  rw [ENNReal.ofReal_eq_coe_nnreal (norm_nonneg x)]
  rfl

private lemma pCrit_three : pCrit 3 = (3 : ℝ) / 2 := by
  simp only [pCrit]
  norm_num

private lemma qCrit_three : qCrit 3 = (3 : ℝ) := by
  simp only [qCrit]
  norm_num

private lemma euclidParamNorm_sub_comm_m3 {d : ℕ} (P Q : Param d) :
    euclidParamNorm (P - Q) = euclidParamNorm (Q - P) := by
  simp only [euclidParamNorm]
  have h1 : ‖(P - Q).1‖ = ‖(Q - P).1‖ := norm_sub_rev P.1 Q.1
  have h2 : ((P - Q).2) ^ 2 = ((Q - P).2) ^ 2 := by
    change (P.2 - Q.2) ^ 2 = (Q.2 - P.2) ^ 2
    ring
  rw [h1, h2]

private lemma euclidParamNorm_zero_m3 {d : ℕ} : euclidParamNorm (0 : Param d) = 0 := by
  simp [euclidParamNorm]

private lemma euclidParamNorm_smul_m3 {d : ℕ} {a : ℝ} (ha : 0 ≤ a) (P : Param d) :
    euclidParamNorm (a • P.1, a * P.2) = a * euclidParamNorm P := by
  simp only [euclidParamNorm]
  rw [norm_smul, Real.norm_of_nonneg ha, mul_pow, mul_pow, ← mul_add,
    Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha]

private lemma piProj_sub_m3 {d : ℕ} (u : Space d) (P Q : Param d) :
    piProj u (P - Q) = piProj u P - piProj u Q := by
  simp only [piProj]
  change (P.2 - Q.2) + inner ℝ (P.1 - Q.1) u = (P.2 + inner ℝ P.1 u) - (Q.2 + inner ℝ Q.1 u)
  rw [inner_sub_left]
  ring

private lemma piProj_smul_m3 {d : ℕ} (a : ℝ) (u : Space d) (P : Param d) :
    piProj u (a • P.1, a * P.2) = a * piProj u P := by
  simp only [piProj, inner_smul_left]
  simp [mul_add]

private lemma contDiff_deriv_infty {f : ℝ → ℂ} (hf : ContDiff ℝ (∞ : WithTop ℕ∞) f) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (deriv f) :=
  (contDiff_infty_iff_deriv.mp hf).2

private lemma contDiff_iteratedDeriv_infty (n : ℕ) {f : ℝ → ℂ}
    (hf : ContDiff ℝ (∞ : WithTop ℕ∞) f) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (iteratedDeriv n f) := by
  rw [iteratedDeriv_eq_iterate]
  exact hf.iterate_deriv n

private lemma iteratedDeriv_comp_const_mul_c (n : ℕ) {f : ℝ → ℂ} (hf : ContDiff ℝ (∞ : WithTop ℕ∞) f)
    (a : ℝ) :
    ∀ x : ℝ, iteratedDeriv n (fun r => f (a * r)) x =
      ((a ^ n : ℝ) : ℂ) * iteratedDeriv n f (a * x) := by
  induction n with
  | zero =>
    intro x
    simp
  | succ n ih =>
    intro x
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    have hfun : iteratedDeriv n (fun r => f (a * r)) =
        fun r => ((a ^ n : ℝ) : ℂ) * iteratedDeriv n f (a * r) := funext ih
    rw [hfun]
    have hcd_n : ContDiff ℝ (∞ : WithTop ℕ∞) (iteratedDeriv n f) :=
      contDiff_iteratedDeriv_infty n hf
    have hdiff : DifferentiableAt ℝ (iteratedDeriv n f) (a * x) :=
      (hcd_n.differentiable (by simp)).differentiableAt
    have hcomp : HasDerivAt (fun r => iteratedDeriv n f (a * r))
        ((a : ℂ) * deriv (iteratedDeriv n f) (a * x)) x := by
      have hlin : HasDerivAt (fun r : ℝ => a * r) a x := by
        simpa using (hasDerivAt_id x).const_mul a
      simpa [Function.comp_def, Complex.real_smul] using (hdiff.hasDerivAt).scomp x hlin
    have hmul : HasDerivAt (fun r => ((a ^ n : ℝ) : ℂ) * iteratedDeriv n f (a * r))
        (((a ^ n : ℝ) : ℂ) * ((a : ℂ) * deriv (iteratedDeriv n f) (a * x))) x :=
      hcomp.const_mul _
    rw [hmul.deriv]
    push_cast [pow_succ]
    ring

private lemma iteratedDeriv_mul_bound (n : ℕ) {f g : ℝ → ℂ}
    (hf : ContDiff ℝ (∞ : WithTop ℕ∞) f) (hg : ContDiff ℝ (∞ : WithTop ℕ∞) g)
    {Bf Bg : ℝ} (hBf : ∀ k ≤ n, ∀ x, ‖iteratedDeriv k f x‖ ≤ Bf)
    (hBg : ∀ k ≤ n, ∀ x, ‖iteratedDeriv k g x‖ ≤ Bg) :
    ∀ x : ℝ, ‖iteratedDeriv n (fun r => f r * g r) x‖ ≤ (2 : ℝ) ^ n * Bf * Bg := by
  have hBf_nn : 0 ≤ Bf := le_trans (norm_nonneg _) (hBf 0 (Nat.zero_le _) 0)
  have hBg_nn : 0 ≤ Bg := le_trans (norm_nonneg _) (hBg 0 (Nat.zero_le _) 0)
  have hgeneral : ∀ m : ℕ, ∀ (f' g' : ℝ → ℂ),
      ContDiff ℝ (∞ : WithTop ℕ∞) f' → ContDiff ℝ (∞ : WithTop ℕ∞) g' →
      ∀ (Bf' Bg' : ℝ), 0 ≤ Bf' → 0 ≤ Bg' →
      (∀ k ≤ m, ∀ x, ‖iteratedDeriv k f' x‖ ≤ Bf') →
      (∀ k ≤ m, ∀ x, ‖iteratedDeriv k g' x‖ ≤ Bg') →
      ∀ x : ℝ, ‖iteratedDeriv m (fun r => f' r * g' r) x‖ ≤ (2 : ℝ) ^ m * Bf' * Bg' := by
    intro m
    induction m with
    | zero =>
      intro f' g' _ _ Bf' Bg' h1 _ hbf hbg x
      simp only [iteratedDeriv_zero, pow_zero, one_mul, norm_mul]
      exact mul_le_mul (hbf 0 (le_refl 0) x) (hbg 0 (le_refl 0) x) (norm_nonneg _) h1
    | succ m ih =>
      intro f' g' hf' hg' Bf' Bg' h1 h2 hbf hbg x
      rw [iteratedDeriv_succ']
      have hderiv_mul : deriv (fun r => f' r * g' r) =
          fun r => deriv f' r * g' r + f' r * deriv g' r := by
        ext r
        exact deriv_mul (hf'.differentiable (by simp)).differentiableAt
          (hg'.differentiable (by simp)).differentiableAt
      rw [hderiv_mul]
      have hcd1 : ContDiff ℝ (∞ : WithTop ℕ∞) (fun r => deriv f' r * g' r) :=
        (contDiff_deriv_infty hf').mul hg'
      have hcd2 : ContDiff ℝ (∞ : WithTop ℕ∞) (fun r => f' r * deriv g' r) :=
        hf'.mul (contDiff_deriv_infty hg')
      have hadd : iteratedDeriv m (fun r => deriv f' r * g' r + f' r * deriv g' r) x =
          iteratedDeriv m (fun r => deriv f' r * g' r) x +
          iteratedDeriv m (fun r => f' r * deriv g' r) x :=
        iteratedDeriv_fun_add ((hcd1.of_le (by simp : (m : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))).contDiffAt)
          ((hcd2.of_le (by simp : (m : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))).contDiffAt)
      rw [hadd]
      have hb1 := ih (deriv f') g' (contDiff_deriv_infty hf') hg' Bf' Bg' h1 h2
        (fun k hk y => by
          rw [← iteratedDeriv_succ']
          exact hbf (k + 1) (Nat.add_le_add_right hk 1) y)
        (fun k hk y => hbg k (Nat.le_succ_of_le hk) y) x
      have hb2 := ih f' (deriv g') hf' (contDiff_deriv_infty hg') Bf' Bg' h1 h2
        (fun k hk y => hbf k (Nat.le_succ_of_le hk) y)
        (fun k hk y => by
          rw [← iteratedDeriv_succ']
          exact hbg (k + 1) (Nat.add_le_add_right hk 1) y) x
      calc
        ‖iteratedDeriv m (fun r => deriv f' r * g' r) x +
            iteratedDeriv m (fun r => f' r * deriv g' r) x‖
            ≤ ‖iteratedDeriv m (fun r => deriv f' r * g' r) x‖ +
              ‖iteratedDeriv m (fun r => f' r * deriv g' r) x‖ := norm_add_le _ _
        _ ≤ (2 : ℝ) ^ m * Bf' * Bg' + (2 : ℝ) ^ m * Bf' * Bg' := add_le_add hb1 hb2
        _ = (2 : ℝ) ^ (m + 1) * Bf' * Bg' := by rw [pow_succ]; ring
  exact hgeneral n f g hf hg Bf Bg hBf_nn hBg_nn hBf hBg

/-! ### 2. Band-Limited Nonnegative Schwartz Majorant `ψ` and Cutoff `β` -/

/-- Base smooth bump supported in `[-1/16, 1/16]`, equal to `1` on `[-1/32, 1/32]`. -/
private def etaBumpRaw : ContDiffBump (0 : ℝ) :=
  ⟨1 / 32, 1 / 16, by norm_num, by norm_num⟩

/-- Explicitly symmetrized smooth even bump supported in `[-1/16, 1/16]`, equal to `1` on `[-1/32, 1/32]`. -/
private def etaBump (ρ : ℝ) : ℝ :=
  (etaBumpRaw ρ + etaBumpRaw (-ρ)) / 2

private lemma contDiff_etaBump : ContDiff ℝ (∞ : WithTop ℕ∞) etaBump :=
  (etaBumpRaw.contDiff.add (etaBumpRaw.contDiff.comp contDiff_neg)).div_const 2

private lemma continuous_etaBump : Continuous etaBump := contDiff_etaBump.continuous

private lemma etaBump_nonneg (ρ : ℝ) : 0 ≤ etaBump ρ := by
  unfold etaBump
  linarith [etaBumpRaw.nonneg (x := ρ), etaBumpRaw.nonneg (x := -ρ)]

private lemma etaBump_le_one (ρ : ℝ) : etaBump ρ ≤ 1 := by
  unfold etaBump
  linarith [etaBumpRaw.le_one (x := ρ), etaBumpRaw.le_one (x := -ρ)]

private lemma etaBump_even (ρ : ℝ) : etaBump (-ρ) = etaBump ρ := by
  unfold etaBump
  rw [neg_neg, add_comm]

private lemma etaBump_zero_of_abs_ge {ρ : ℝ} (hρ : (1 / 16 : ℝ) ≤ |ρ|) : etaBump ρ = 0 := by
  have h1 : etaBumpRaw ρ = 0 := by
    apply etaBumpRaw.zero_of_le_dist
    simpa [Real.dist_eq, etaBumpRaw] using hρ
  have h2 : etaBumpRaw (-ρ) = 0 := by
    apply etaBumpRaw.zero_of_le_dist
    simpa [Real.dist_eq, etaBumpRaw] using hρ
  simp [etaBump, h1, h2]

private lemma etaBump_one_of_abs_le {ρ : ℝ} (hρ : |ρ| ≤ 1 / 32) : etaBump ρ = 1 := by
  have h1 : etaBumpRaw ρ = 1 := by
    apply etaBumpRaw.one_of_mem_closedBall
    simpa [Metric.mem_closedBall, Real.dist_eq, etaBumpRaw] using hρ
  have h2 : etaBumpRaw (-ρ) = 1 := by
    apply etaBumpRaw.one_of_mem_closedBall
    simpa [Metric.mem_closedBall, Real.dist_eq, etaBumpRaw] using hρ
  simp [etaBump, h1, h2]

private lemma hasCompactSupport_etaBump : HasCompactSupport etaBump := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc (a := (-1 / 16 : ℝ)) (b := 1 / 16)) ?_
  intro ρ hρ
  rw [Function.mem_support] at hρ
  by_contra hnot
  have habs : (1 / 16 : ℝ) ≤ |ρ| := by
    rw [Set.mem_Icc] at hnot; push Not at hnot
    by_cases hle : -1 / 16 ≤ ρ
    · exact le_trans (le_of_lt (hnot hle)) (le_abs_self ρ)
    · exact le_trans (le_of_lt (by linarith)) (neg_le_abs ρ)
  exact hρ (etaBump_zero_of_abs_ge habs)

/-- Complex Schwartz lift of `etaBump`. -/
private def etaSchwartz : 𝓢(ℝ, ℂ) :=
  (hasCompactSupport_etaBump.comp_left (g := Complex.ofRealCLM) rfl).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp contDiff_etaBump)

private lemma etaSchwartz_apply (ρ : ℝ) : etaSchwartz ρ = (etaBump ρ : ℂ) := rfl

/-- Real cosine transform of `etaBump`. -/
private def hReal (t : ℝ) : ℝ :=
  ∫ ρ : ℝ, etaBump ρ * Real.cos (2 * Real.pi * t * ρ)

private lemma fourierInv_etaSchwartz_eq_hReal (t : ℝ) :
    (𝓕⁻ etaSchwartz) t = (hReal t : ℂ) := by
  rw [SchwartzMap.fourierInv_coe, fourierInv_1d_eq_ePhase]
  have h1 : ∀ ρ : ℝ, etaSchwartz ρ * ePhase (t * ρ) =
      ((etaBump ρ * Real.cos (2 * Real.pi * t * ρ) : ℝ) : ℂ) +
      Complex.I * ((etaBump ρ * Real.sin (2 * Real.pi * t * ρ) : ℝ) : ℂ) := by
    intro ρ
    rw [etaSchwartz_apply, ePhase]
    have hexp : Complex.exp (2 * Real.pi * Complex.I * ((t * ρ : ℝ) : ℂ)) =
        Complex.cos (2 * Real.pi * t * ρ) + Complex.sin (2 * Real.pi * t * ρ) * Complex.I := by
      have harg : (2 * Real.pi * Complex.I * ((t * ρ : ℝ) : ℂ)) =
          (((2 * Real.pi * t * ρ : ℝ) : ℂ)) * Complex.I := by push_cast; ring
      rw [harg, Complex.exp_mul_I]
      push_cast
      rfl
    rw [hexp]
    push_cast
    ring
  simp_rw [h1]
  have hint_cos : Integrable (fun ρ : ℝ => etaBump ρ * Real.cos (2 * Real.pi * t * ρ)) volume := by
    have hcont : Continuous (fun ρ : ℝ => etaBump ρ * Real.cos (2 * Real.pi * t * ρ)) :=
      continuous_etaBump.mul (Real.continuous_cos.comp (by continuity))
    have hcs : HasCompactSupport (fun ρ : ℝ => etaBump ρ * Real.cos (2 * Real.pi * t * ρ)) :=
      hasCompactSupport_etaBump.mul_right
    exact hcont.integrable_of_hasCompactSupport hcs
  have hint_sin : Integrable (fun ρ : ℝ => etaBump ρ * Real.sin (2 * Real.pi * t * ρ)) volume := by
    have hcont : Continuous (fun ρ : ℝ => etaBump ρ * Real.sin (2 * Real.pi * t * ρ)) :=
      continuous_etaBump.mul (Real.continuous_sin.comp (by continuity))
    have hcs : HasCompactSupport (fun ρ : ℝ => etaBump ρ * Real.sin (2 * Real.pi * t * ρ)) :=
      hasCompactSupport_etaBump.mul_right
    exact hcont.integrable_of_hasCompactSupport hcs
  have hsin_zero : ∫ ρ : ℝ, etaBump ρ * Real.sin (2 * Real.pi * t * ρ) = 0 := by
    have hneg : ∫ ρ : ℝ, etaBump (-ρ) * Real.sin (2 * Real.pi * t * (-ρ)) =
        ∫ ρ : ℝ, etaBump ρ * Real.sin (2 * Real.pi * t * ρ) :=
      MeasureTheory.integral_neg_eq_self (fun ρ => etaBump ρ * Real.sin (2 * Real.pi * t * ρ)) volume
    have hodd : ∫ ρ : ℝ, etaBump (-ρ) * Real.sin (2 * Real.pi * t * (-ρ)) =
        -(∫ ρ : ℝ, etaBump ρ * Real.sin (2 * Real.pi * t * ρ)) := by
      have heq : (fun ρ : ℝ => etaBump (-ρ) * Real.sin (2 * Real.pi * t * (-ρ))) =
          fun ρ : ℝ => -(etaBump ρ * Real.sin (2 * Real.pi * t * ρ)) := by
        ext ρ
        rw [etaBump_even]
        have : 2 * Real.pi * t * (-ρ) = -(2 * Real.pi * t * ρ) := by ring
        rw [this, Real.sin_neg]
        ring
      rw [heq, integral_neg]
    linarith
  have hc1 : Integrable (fun ρ : ℝ => ((etaBump ρ * Real.cos (2 * Real.pi * t * ρ) : ℝ) : ℂ)) volume :=
    Complex.ofRealCLM.integrable_comp hint_cos
  have hc2 : Integrable (fun ρ : ℝ => Complex.I * ((etaBump ρ * Real.sin (2 * Real.pi * t * ρ) : ℝ) : ℂ)) volume :=
    (Complex.ofRealCLM.integrable_comp hint_sin).const_mul Complex.I
  rw [integral_add hc1 hc2, integral_const_mul]
  have hre_int : ∫ ρ : ℝ, ((etaBump ρ * Real.cos (2 * Real.pi * t * ρ) : ℝ) : ℂ) = (hReal t : ℂ) := by
    simpa [hReal] using Complex.ofRealCLM.integral_comp_comm hint_cos
  have him_int : ∫ ρ : ℝ, ((etaBump ρ * Real.sin (2 * Real.pi * t * ρ) : ℝ) : ℂ) = 0 := by
    simpa [hsin_zero] using Complex.ofRealCLM.integral_comp_comm hint_sin
  rw [hre_int, him_int]
  simp

private lemma hReal_ge_of_abs_le_two {t : ℝ} (ht : |t| ≤ 2) : (1 / 32 : ℝ) ≤ hReal t := by
  have hint_cos : Integrable (fun ρ : ℝ => etaBump ρ * Real.cos (2 * Real.pi * t * ρ)) volume := by
    exact (continuous_etaBump.mul (Real.continuous_cos.comp (by continuity))).integrable_of_hasCompactSupport
      hasCompactSupport_etaBump.mul_right
  have hnonneg : ∀ ρ : ℝ, 0 ≤ etaBump ρ * Real.cos (2 * Real.pi * t * ρ) := by
    intro ρ
    by_cases hρ : |ρ| < 1 / 16
    · have harg : |2 * Real.pi * t * ρ| ≤ Real.pi / 3 := by
        have h1 : |2 * Real.pi * t * ρ| = 2 * Real.pi * |t| * |ρ| := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
            abs_of_pos Real.pi_pos]
        rw [h1]
        have hpi : 0 < Real.pi := Real.pi_pos
        have hprod : |t| * |ρ| ≤ 2 * (1 / 16 : ℝ) :=
          mul_le_mul ht (le_of_lt hρ) (abs_nonneg _) (by norm_num)
        nlinarith
      have hcos : (1 / 2 : ℝ) ≤ Real.cos (2 * Real.pi * t * ρ) := by
        rw [← Real.cos_abs]
        have hcos3 : Real.cos (Real.pi / 3) = 1 / 2 := Real.cos_pi_div_three
        rw [← hcos3]
        exact Real.strictAntiOn_cos.antitoneOn
          (by constructor <;> linarith [abs_nonneg (2 * Real.pi * t * ρ), Real.pi_pos])
          (by constructor <;> linarith [Real.pi_pos])
          harg
      exact mul_nonneg (etaBump_nonneg ρ) (by linarith)
    · push Not at hρ
      rw [etaBump_zero_of_abs_ge hρ, zero_mul]
  let I : Set ℝ := Icc (-1 / 32 : ℝ) (1 / 32)
  have hI_meas : MeasurableSet I := measurableSet_Icc
  have hsub : ∫ ρ in I, etaBump ρ * Real.cos (2 * Real.pi * t * ρ) ≤ hReal t :=
    setIntegral_le_integral hint_cos (Eventually.of_forall hnonneg)
  have hlower : ∫ ρ in I, (1 / 2 : ℝ) ≤ ∫ ρ in I, etaBump ρ * Real.cos (2 * Real.pi * t * ρ) := by
    refine setIntegral_mono_on (integrableOn_const (by simp [I])) hint_cos.integrableOn hI_meas ?_
    intro ρ hρ
    have habs : |ρ| ≤ 1 / 32 := abs_le.mpr ⟨by linarith [hρ.1], by linarith [hρ.2]⟩
    rw [etaBump_one_of_abs_le habs, one_mul]
    have harg : |2 * Real.pi * t * ρ| ≤ Real.pi / 3 := by
      have h1 : |2 * Real.pi * t * ρ| = 2 * Real.pi * |t| * |ρ| := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
          abs_of_pos Real.pi_pos]
      rw [h1]
      have hpi : 0 < Real.pi := Real.pi_pos
      have hprod : |t| * |ρ| ≤ 2 * (1 / 32 : ℝ) :=
        mul_le_mul ht habs (abs_nonneg _) (by norm_num)
      nlinarith
    rw [← Real.cos_abs, ← Real.cos_pi_div_three]
    exact Real.strictAntiOn_cos.antitoneOn
      (by constructor <;> linarith [abs_nonneg (2 * Real.pi * t * ρ), Real.pi_pos])
      (by constructor <;> linarith [Real.pi_pos])
      harg
  have hconst : ∫ ρ in I, (1 / 2 : ℝ) = (1 / 32 : ℝ) := by
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by norm_num)]
    norm_num
  linarith

/-- Nonnegative band-limited Schwartz majorant `ψ(t) = 1024 * (𝓕⁻ etaSchwartz t)^2`. -/
private def psiSchwartz : 𝓢(ℝ, ℂ) :=
  (1024 : ℂ) • SchwartzMap.smulLeftCLM ℂ (fun t => (𝓕⁻ etaSchwartz) t) (𝓕⁻ etaSchwartz)

/-- Real-valued nonnegative version `ψ_r(t) = 1024 * hReal(t)^2`. -/
private def psiReal (t : ℝ) : ℝ := 1024 * (hReal t) ^ 2

private lemma psiSchwartz_apply (t : ℝ) : psiSchwartz t = (psiReal t : ℂ) := by
  have hsmul : (SchwartzMap.smulLeftCLM ℂ (fun x => (𝓕⁻ etaSchwartz) x) (𝓕⁻ etaSchwartz)) t =
      (𝓕⁻ etaSchwartz) t * (𝓕⁻ etaSchwartz) t := by
    rw [SchwartzMap.smulLeftCLM_apply (𝓕⁻ etaSchwartz).hasTemperateGrowth]
    dsimp only
    rw [smul_eq_mul]
  change (1024 : ℂ) * (SchwartzMap.smulLeftCLM ℂ (fun x => (𝓕⁻ etaSchwartz) x) (𝓕⁻ etaSchwartz)) t =
      (psiReal t : ℂ)
  rw [hsmul, fourierInv_etaSchwartz_eq_hReal, psiReal]
  push_cast
  ring

private lemma psiReal_nonneg (t : ℝ) : 0 ≤ psiReal t := by
  unfold psiReal
  positivity

private lemma psiReal_ge_one {t : ℝ} (ht : |t| ≤ 2) : 1 ≤ psiReal t := by
  unfold psiReal
  have h := hReal_ge_of_abs_le_two ht
  nlinarith

/-- Explicit convolution formula for `𝓕 psiSchwartz`. -/
private def psiHatConv (ξ : ℝ) : ℂ :=
  (1024 : ℂ) * ∫ u : ℝ, (etaBump u : ℂ) * (etaBump (ξ - u) : ℂ)

private lemma psiHatConv_zero_of_abs_ge {ξ : ℝ} (hξ : (1 / 8 : ℝ) ≤ |ξ|) :
    psiHatConv ξ = 0 := by
  unfold psiHatConv
  have hzero : ∀ u : ℝ, (etaBump u : ℂ) * (etaBump (ξ - u) : ℂ) = 0 := by
    intro u
    by_cases hu : (1 / 16 : ℝ) ≤ |u|
    · rw [etaBump_zero_of_abs_ge hu]; simp
    · push_neg at hu
      have hdiff : (1 / 16 : ℝ) ≤ |ξ - u| := by
        have htri : |ξ| ≤ |ξ - u| + |u| := by
          simpa [sub_add_cancel] using abs_add_le (ξ - u) u
        linarith
      rw [etaBump_zero_of_abs_ge hdiff]; simp
  simp [hzero]

private lemma continuous_psiHatConv : Continuous psiHatConv := by
  unfold psiHatConv
  refine continuous_const.mul ?_
  refine MeasureTheory.continuous_of_dominated
    (bound := fun u : ℝ => etaBump u) ?_ ?_ ?_ ?_
  · intro ξ
    exact ((Complex.continuous_ofReal.comp continuous_etaBump).mul
      (Complex.continuous_ofReal.comp (continuous_etaBump.comp (continuous_const.sub continuous_id)))).aestronglyMeasurable
  · intro ξ
    refine Eventually.of_forall fun u => ?_
    rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (etaBump_nonneg u),
      Real.norm_of_nonneg (etaBump_nonneg (ξ - u))]
    exact mul_le_of_le_one_right (etaBump_nonneg u) (etaBump_le_one (ξ - u))
  · exact continuous_etaBump.integrable_of_hasCompactSupport hasCompactSupport_etaBump
  · refine Eventually.of_forall fun u => ?_
    exact continuous_const.mul
      (Complex.continuous_ofReal.comp (continuous_etaBump.comp (continuous_id.sub continuous_const)))

private lemma integrable_psiHatConv : Integrable psiHatConv volume := by
  refine continuous_psiHatConv.integrable_of_hasCompactSupport ?_
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (-1 / 8 : ℝ)) (b := 1 / 8)) ?_
  intro ξ hξ
  rw [Function.mem_support] at hξ
  by_contra hnot
  have habs : (1 / 8 : ℝ) ≤ |ξ| := by
    rw [Set.mem_Icc] at hnot
    push_neg at hnot
    by_cases hle : -1 / 8 ≤ ξ
    · exact le_trans (le_of_lt (hnot hle)) (le_abs_self ξ)
    · push_neg at hle
      have : (1 / 8 : ℝ) < -ξ := by linarith
      exact le_trans (le_of_lt this) (neg_le_abs ξ)
  exact hξ (psiHatConv_zero_of_abs_ge habs)

private lemma fourierInv_psiHatConv_eq_psi (t : ℝ) :
    𝓕⁻ psiHatConv t = psiSchwartz t := by
  rw [fourierInv_1d_eq_ePhase]
  simp only [psiHatConv]
  have hpull : (∫ ξ : ℝ, ((1024 : ℂ) * ∫ u : ℝ, (etaBump u : ℂ) * (etaBump (ξ - u) : ℂ)) *
      ePhase (t * ξ)) =
      (1024 : ℂ) * ∫ ξ : ℝ, (∫ u : ℝ, (etaBump u : ℂ) * (etaBump (ξ - u) : ℂ) * ePhase (t * ξ)) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    dsimp only
    rw [mul_assoc, ← integral_mul_const]
  rw [hpull]
  have hint_prod : Integrable (fun p : ℝ × ℝ =>
      (etaBump p.2 : ℂ) * (etaBump (p.1 - p.2) : ℂ) * ePhase (t * p.1)) (volume.prod volume) := by
    have hcont : Continuous (fun p : ℝ × ℝ =>
        (etaBump p.2 : ℂ) * (etaBump (p.1 - p.2) : ℂ) * ePhase (t * p.1)) := by
      refine ((Complex.continuous_ofReal.comp (continuous_etaBump.comp continuous_snd)).mul
        (Complex.continuous_ofReal.comp (continuous_etaBump.comp (continuous_fst.sub continuous_snd)))).mul ?_
      unfold ePhase
      exact Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_const.mul continuous_fst)))
    have hcs : HasCompactSupport (fun p : ℝ × ℝ =>
        (etaBump p.2 : ℂ) * (etaBump (p.1 - p.2) : ℂ) * ePhase (t * p.1)) := by
      refine HasCompactSupport.of_support_subset_isCompact
        ((isCompact_Icc (a := (-1 / 8 : ℝ)) (b := 1 / 8)).prod
         (isCompact_Icc (a := (-1 / 16 : ℝ)) (b := 1 / 16))) ?_
      intro p hp
      rw [Function.mem_support] at hp
      have hp2 : |p.2| < 1 / 16 := by
        by_contra h
        push Not at h
        apply hp
        rw [etaBump_zero_of_abs_ge h]; simp
      have hp12 : |p.1 - p.2| < 1 / 16 := by
        by_contra h
        push Not at h
        apply hp
        rw [etaBump_zero_of_abs_ge h]; simp
      have hp1 : |p.1| < 1 / 8 := by
        calc
          |p.1| = |(p.1 - p.2) + p.2| := by ring_nf
          _ ≤ |p.1 - p.2| + |p.2| := abs_add_le _ _
          _ < 1 / 16 + 1 / 16 := add_lt_add hp12 hp2
          _ = 1 / 8 := by norm_num
      exact ⟨⟨by linarith [(abs_lt.mp hp1).1], by linarith [(abs_lt.mp hp1).2]⟩,
             ⟨by linarith [(abs_lt.mp hp2).1], by linarith [(abs_lt.mp hp2).2]⟩⟩
    exact hcont.integrable_of_hasCompactSupport hcs
  rw [MeasureTheory.integral_integral_swap hint_prod]
  have hinner : ∀ u : ℝ, (∫ ξ : ℝ, (etaBump u : ℂ) * (etaBump (ξ - u) : ℂ) * ePhase (t * ξ)) =
      ((etaBump u : ℂ) * ePhase (t * u)) * (𝓕⁻ etaSchwartz) t := by
    intro u
    rw [SchwartzMap.fourierInv_coe, fourierInv_1d_eq_ePhase]
    have hshift : ∫ ξ : ℝ, (etaBump u : ℂ) * (etaBump (ξ - u) : ℂ) * ePhase (t * ξ) =
        ∫ v : ℝ, (etaBump u : ℂ) * (etaBump v : ℂ) * ePhase (t * (v + u)) := by
      have h1 := MeasureTheory.integral_sub_right_eq_self (μ := (volume : Measure ℝ))
        (fun ξ : ℝ => (etaBump u : ℂ) * (etaBump (ξ - u) : ℂ) * ePhase (t * ξ)) (-u)
      simpa [sub_neg_eq_add, add_sub_cancel_right] using h1.symm
    rw [hshift, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    dsimp only
    have hph : ePhase (t * (v + u)) = ePhase (t * v) * ePhase (t * u) := by
      rw [mul_add, ePhase_add_m3]
    rw [hph, etaSchwartz_apply]
    ring
  simp_rw [hinner]
  rw [integral_mul_const]
  have hfirst : ∫ u : ℝ, (etaBump u : ℂ) * ePhase (t * u) = (𝓕⁻ etaSchwartz) t := by
    rw [SchwartzMap.fourierInv_coe, fourierInv_1d_eq_ePhase]
    rfl
  rw [hfirst]
  have hsmul : (SchwartzMap.smulLeftCLM ℂ (fun x => (𝓕⁻ etaSchwartz) x) (𝓕⁻ etaSchwartz)) t =
      (𝓕⁻ etaSchwartz) t * (𝓕⁻ etaSchwartz) t := by
    rw [SchwartzMap.smulLeftCLM_apply (𝓕⁻ etaSchwartz).hasTemperateGrowth]
    dsimp only
    rw [smul_eq_mul]
  change (1024 : ℂ) * ((𝓕⁻ etaSchwartz) t * (𝓕⁻ etaSchwartz) t) =
      (1024 : ℂ) * (SchwartzMap.smulLeftCLM ℂ (fun x => (𝓕⁻ etaSchwartz) x) (𝓕⁻ etaSchwartz)) t
  rw [hsmul]

private lemma fourier_psiSchwartz_eq_psiHatConv (ξ : ℝ) :
    (𝓕 psiSchwartz) ξ = psiHatConv ξ := by
  have hint_inv : Integrable (𝓕⁻ psiHatConv) volume := by
    have heq : 𝓕⁻ psiHatConv = (psiSchwartz : ℝ → ℂ) := funext fourierInv_psiHatConv_eq_psi
    rw [heq]
    exact psiSchwartz.integrable
  have hint_f : Integrable (𝓕 psiHatConv) volume := by
    have heq : 𝓕 psiHatConv = fun x => 𝓕⁻ psiHatConv (-x) := by
      ext x
      rw [fourier_1d_eq_ePhase, fourierInv_1d_eq_ePhase]
      refine integral_congr_ae (Eventually.of_forall fun ρ => ?_)
      dsimp only
      have he : -(ρ * x) = -x * ρ := by ring
      rw [he]
    rw [heq]
    exact hint_inv.comp_neg
  have hinv : 𝓕 (𝓕⁻ psiHatConv) = psiHatConv :=
    continuous_psiHatConv.fourier_fourierInv_eq integrable_psiHatConv hint_f
  have heq : (psiSchwartz : ℝ → ℂ) = 𝓕⁻ psiHatConv := (funext fourierInv_psiHatConv_eq_psi).symm
  rw [SchwartzMap.fourier_coe, heq]
  exact congrFun hinv ξ

private lemma fourier_psiSchwartz_zero_of_abs_ge {ξ : ℝ} (hξ : (1 / 8 : ℝ) ≤ |ξ|) :
    (𝓕 psiSchwartz) ξ = 0 := by
  rw [fourier_psiSchwartz_eq_psiHatConv]
  exact psiHatConv_zero_of_abs_ge hξ

/-- Typed Schwartz Fourier transform `𝓕 psiSchwartz : 𝓢(ℝ, ℂ)`. -/
private def psiHatSchwartz : 𝓢(ℝ, ℂ) := 𝓕 psiSchwartz

private lemma hasCompactSupport_iteratedDeriv {f : ℝ → ℂ} (hf : HasCompactSupport f) (k : ℕ) :
    HasCompactSupport (iteratedDeriv k f) := by
  induction k with
  | zero => simpa [iteratedDeriv_zero] using hf
  | succ k ih =>
    rw [iteratedDeriv_succ]
    exact ih.deriv

private lemma psiHatSchwartz_deriv_bound (k : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x : ℝ, ‖iteratedDeriv k (psiHatSchwartz : ℝ → ℂ) x‖ ≤ B := by
  have hsub : HasCompactSupport (psiHatSchwartz : ℝ → ℂ) := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc (a := (-1 / 8 : ℝ)) (b := 1 / 8)) ?_
    intro ξ hξ
    rw [Function.mem_support] at hξ
    by_contra hnot
    have habs : (1 / 8 : ℝ) ≤ |ξ| := by
      rw [Set.mem_Icc] at hnot; push Not at hnot
      by_cases hle : -1 / 8 ≤ ξ
      · exact le_trans (le_of_lt (hnot hle)) (le_abs_self ξ)
      · exact le_trans (le_of_lt (by linarith)) (neg_le_abs ξ)
    exact hξ (fourier_psiSchwartz_zero_of_abs_ge habs)
  have hcs : HasCompactSupport (fun x : ℝ => iteratedDeriv k (psiHatSchwartz : ℝ → ℂ) x) :=
    hasCompactSupport_iteratedDeriv hsub k
  have hcont : Continuous (fun x : ℝ => ‖iteratedDeriv k (psiHatSchwartz : ℝ → ℂ) x‖) :=
    ((contDiff_iteratedDeriv_infty k psiHatSchwartz.smooth').continuous).norm
  obtain ⟨B, hB⟩ := hcont.bounded_above_of_compact_support hcs.norm
  exact ⟨max B 0, le_max_right _ _, fun x => le_trans (by simpa [norm_norm] using hB x) (le_max_left _ _)⟩

/-- Smooth cutoff `β ∈ C_c^∞(ℝ)` equal to `1` on `[-1/4, 1/4]` and `0` outside `(-1/2, 1/2)`. -/
private def betaBump : ContDiffBump (0 : ℝ) :=
  ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩

private lemma betaBump_one_of_abs_le {ρ : ℝ} (hρ : |ρ| ≤ 1 / 4) : betaBump ρ = 1 := by
  apply betaBump.one_of_mem_closedBall
  simpa [Metric.mem_closedBall, Real.dist_eq, betaBump] using hρ

private lemma betaBump_zero_of_abs_ge {ρ : ℝ} (hρ : (1 / 2 : ℝ) ≤ |ρ|) : betaBump ρ = 0 := by
  apply betaBump.zero_of_le_dist
  simpa [Real.dist_eq, betaBump] using hρ

private def betaComplex (ρ : ℝ) : ℂ := (betaBump ρ : ℂ)

private lemma contDiff_betaComplex : ContDiff ℝ (∞ : WithTop ℕ∞) betaComplex :=
  Complex.ofRealCLM.contDiff.comp betaBump.contDiff

private lemma hasCompactSupport_betaComplex : HasCompactSupport betaComplex :=
  betaBump.hasCompactSupport.comp_left (g := Complex.ofRealCLM) rfl

private lemma betaComplex_sub_two_zero_of_abs_le {ρ : ℝ} (hρ : |ρ| ≤ 1 / 8) :
    betaComplex ρ - betaComplex (2 * ρ) = 0 := by
  have h1 : |ρ| ≤ 1 / 4 := by linarith
  have h2 : |2 * ρ| ≤ 1 / 4 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  simp [betaComplex, betaBump_one_of_abs_le h1, betaBump_one_of_abs_le h2]

private lemma betaComplex_sub_two_zero_of_abs_ge {ρ : ℝ} (hρ : (1 / 2 : ℝ) ≤ |ρ|) :
    betaComplex ρ - betaComplex (2 * ρ) = 0 := by
  have h2 : (1 / 2 : ℝ) ≤ |2 * ρ| := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  simp [betaComplex, betaBump_zero_of_abs_ge hρ, betaBump_zero_of_abs_ge h2]

/-! ### 3. Dyadic Frequency Pieces `φ_l` and Low-Frequency Piece `φ_low` -/

/-- Frequency-side Schwartz symbol `φ̂_l(ξ) = (𝓕 ψ)(2^{-l} ξ) (β(ξ) - β(2 ξ))`. -/
private def phiHatHigh (l : ℕ) : 𝓢(ℝ, ℂ) :=
  let f : ℝ → ℂ := fun ξ =>
    (𝓕 psiSchwartz) (((2 : ℝ) ^ l)⁻¹ * ξ) * (betaComplex ξ - betaComplex (2 * ξ))
  have hcd : ContDiff ℝ (∞ : WithTop ℕ∞) f := by
    have h1 : ContDiff ℝ (∞ : WithTop ℕ∞) (fun ξ : ℝ => (𝓕 psiSchwartz) (((2 : ℝ) ^ l)⁻¹ * ξ)) :=
      (𝓕 psiSchwartz).smooth'.comp (contDiff_const.mul contDiff_id)
    have h2 : ContDiff ℝ (∞ : WithTop ℕ∞) (fun ξ : ℝ => betaComplex ξ - betaComplex (2 * ξ)) :=
      contDiff_betaComplex.sub (contDiff_betaComplex.comp (contDiff_const.mul contDiff_id))
    exact h1.mul h2
  have hcs : HasCompactSupport f := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc (a := (-1 / 2 : ℝ)) (b := 1 / 2)) ?_
    intro ξ hξ
    rw [Function.mem_support] at hξ
    by_contra hnot
    have habs : (1 / 2 : ℝ) ≤ |ξ| := by
      rw [Set.mem_Icc] at hnot
      push_neg at hnot
      by_cases hle : -1 / 2 ≤ ξ
      · exact le_trans (le_of_lt (hnot hle)) (le_abs_self ξ)
      · push_neg at hle
        exact le_trans (le_of_lt (by linarith : (1 / 2 : ℝ) < -ξ)) (neg_le_abs ξ)
    exact hξ (by simp [f, betaComplex_sub_two_zero_of_abs_ge habs])
  hcs.toSchwartzMap hcd

/-- Spatial-side dyadic piece `φ_l = 𝓕⁻ φ̂_l ∈ 𝓢(ℝ, ℂ)`. -/
private def phiHigh (l : ℕ) : 𝓢(ℝ, ℂ) := 𝓕⁻ (phiHatHigh l)

/-- Frequency-side low-frequency symbol `φ̂_low(ξ) = (𝓕 ψ)(2^{-l₀} ξ) β(ξ)`. -/
private def phiHatLow (l₀ : ℕ) : 𝓢(ℝ, ℂ) :=
  let f : ℝ → ℂ := fun ξ => (𝓕 psiSchwartz) (((2 : ℝ) ^ l₀)⁻¹ * ξ) * betaComplex ξ
  have hcd : ContDiff ℝ (∞ : WithTop ℕ∞) f :=
    ((𝓕 psiSchwartz).smooth'.comp (contDiff_const.mul contDiff_id)).mul contDiff_betaComplex
  have hcs : HasCompactSupport f := hasCompactSupport_betaComplex.mul_left
  hcs.toSchwartzMap hcd

/-- Spatial-side low-frequency piece `φ_low = 𝓕⁻ φ̂_low ∈ 𝓢(ℝ, ℂ)`. -/
private def phiLow (l₀ : ℕ) : 𝓢(ℝ, ℂ) := 𝓕⁻ (phiHatLow l₀)

private lemma fourier_phiHigh_eq (l : ℕ) (ρ : ℝ) :
    (∫ t : ℝ, (phiHigh l) t * ePhase (-(t * ρ))) = phiHatHigh l ρ := by
  rw [← fourier_1d_eq_ePhase, ← SchwartzMap.fourier_coe]
  simp [phiHigh]

private lemma phiHatHigh_support_bounds (l : ℕ) {ρ : ℝ}
    (hρ : (∫ t : ℝ, (phiHigh l) t * ePhase (-(t * ρ))) ≠ 0) :
    (1 / 8 : ℝ) ≤ |ρ| ∧ |ρ| ≤ 1 / 2 := by
  rw [fourier_phiHigh_eq] at hρ
  constructor
  · by_contra hlt
    push_neg at hlt
    apply hρ
    change (𝓕 psiSchwartz) (((2 : ℝ) ^ l)⁻¹ * ρ) * (betaComplex ρ - betaComplex (2 * ρ)) = 0
    rw [betaComplex_sub_two_zero_of_abs_le (le_of_lt hlt), mul_zero]
  · by_contra hgt
    push_neg at hgt
    apply hρ
    change (𝓕 psiSchwartz) (((2 : ℝ) ^ l)⁻¹ * ρ) * (betaComplex ρ - betaComplex (2 * ρ)) = 0
    rw [betaComplex_sub_two_zero_of_abs_ge (le_of_lt hgt), mul_zero]

/-- Uniform `C^M` bound for `phiHatHigh l` independent of `l : ℕ`. -/
private lemma exists_uniform_C_M_phiHatHigh (M : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (l : ℕ) (k : ℕ), k ≤ M → ∀ ρ : ℝ,
      ‖iteratedDeriv k (fun r => ∫ t : ℝ, (phiHigh l) t * ePhase (-(t * r))) ρ‖ ≤ K := by
  have hpsi_bd : ∀ k : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ x : ℝ, ‖iteratedDeriv k (psiHatSchwartz : ℝ → ℂ) x‖ ≤ B :=
    psiHatSchwartz_deriv_bound
  have hbeta_bd : ∀ k : ℕ, ∃ B : ℝ, 0 ≤ B ∧
      ∀ x : ℝ, ‖iteratedDeriv k (fun r => betaComplex r - betaComplex (2 * r)) x‖ ≤ B := by
    intro k
    let g : ℝ → ℂ := fun r => betaComplex r - betaComplex (2 * r)
    have hcd : ContDiff ℝ (∞ : WithTop ℕ∞) g :=
      contDiff_betaComplex.sub (contDiff_betaComplex.comp (contDiff_const.mul contDiff_id))
    have hcs : HasCompactSupport g := by
      refine HasCompactSupport.of_support_subset_isCompact
        (isCompact_Icc (a := (-1 / 2 : ℝ)) (b := 1 / 2)) ?_
      intro ξ hξ
      rw [Function.mem_support] at hξ
      by_contra hnot
      have habs : (1 / 2 : ℝ) ≤ |ξ| := by
        rw [Set.mem_Icc] at hnot; push Not at hnot
        by_cases hle : -1 / 2 ≤ ξ
        · exact le_trans (le_of_lt (hnot hle)) (le_abs_self ξ)
        · exact le_trans (le_of_lt (by linarith)) (neg_le_abs ξ)
      exact hξ (betaComplex_sub_two_zero_of_abs_ge habs)
    have hcont : Continuous (fun x : ℝ => ‖iteratedDeriv k g x‖) :=
      ((contDiff_iteratedDeriv_infty k hcd).continuous).norm
    obtain ⟨B, hB⟩ := hcont.bounded_above_of_compact_support (hasCompactSupport_iteratedDeriv hcs k).norm
    exact ⟨max B 0, le_max_right _ _, fun x => le_trans (by simpa [norm_norm] using hB x) (le_max_left _ _)⟩
  choose Bpsi hBpsi_nn hBpsi using hpsi_bd
  choose Bbeta hBbeta_nn hBbeta using hbeta_bd
  let B1 : ℝ := 1 + ∑ k ∈ Finset.range (M + 1), Bpsi k
  let B2 : ℝ := 1 + ∑ k ∈ Finset.range (M + 1), Bbeta k
  have hB1_pos : 0 < B1 := by
    have : 0 ≤ ∑ k ∈ Finset.range (M + 1), Bpsi k :=
      Finset.sum_nonneg fun k _ => hBpsi_nn k
    linarith
  have hB2_pos : 0 < B2 := by
    have : 0 ≤ ∑ k ∈ Finset.range (M + 1), Bbeta k :=
      Finset.sum_nonneg fun k _ => hBbeta_nn k
    linarith
  refine ⟨(2 : ℝ) ^ M * B1 * B2, by positivity, ?_⟩
  intro l k hk ρ
  have heq : (fun r => ∫ t : ℝ, (phiHigh l) t * ePhase (-(t * r))) =
      fun r => (𝓕 psiSchwartz) (((2 : ℝ) ^ l)⁻¹ * r) * (betaComplex r - betaComplex (2 * r)) := by
    ext r
    rw [fourier_phiHigh_eq]
    rfl
  rw [heq]
  have hpsi_sm : ContDiff ℝ (∞ : WithTop ℕ∞) (psiHatSchwartz : ℝ → ℂ) := psiHatSchwartz.smooth'
  have hcd1 : ContDiff ℝ (∞ : WithTop ℕ∞) (fun r : ℝ => (psiHatSchwartz : ℝ → ℂ) (((2 : ℝ) ^ l)⁻¹ * r)) :=
    hpsi_sm.comp (contDiff_const.mul contDiff_id)
  have hcd2 : ContDiff ℝ (∞ : WithTop ℕ∞) (fun r : ℝ => betaComplex r - betaComplex (2 * r)) :=
    contDiff_betaComplex.sub (contDiff_betaComplex.comp (contDiff_const.mul contDiff_id))
  have hb1 : ∀ j ≤ k, ∀ x : ℝ,
      ‖iteratedDeriv j (fun r : ℝ => (psiHatSchwartz : ℝ → ℂ) (((2 : ℝ) ^ l)⁻¹ * r)) x‖ ≤ B1 := by
    intro j hj x
    rw [iteratedDeriv_comp_const_mul_c j hpsi_sm (((2 : ℝ) ^ l)⁻¹) x, norm_mul,
      Complex.norm_real]
    have hpow_le : |(((2 : ℝ) ^ l)⁻¹) ^ j| ≤ 1 := by
      rw [abs_of_nonneg (by positivity)]
      have hbase : ((2 : ℝ) ^ l)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
      exact pow_le_one₀ (by positivity) hbase
    have hmem : j ∈ Finset.range (M + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le (le_trans hj hk))
    have hle_sum : Bpsi j ≤ ∑ i ∈ Finset.range (M + 1), Bpsi i :=
      Finset.single_le_sum (fun i _ => hBpsi_nn i) hmem
    calc
      |(((2 : ℝ) ^ l)⁻¹) ^ j| * ‖iteratedDeriv j (psiHatSchwartz : ℝ → ℂ) (((2 : ℝ) ^ l)⁻¹ * x)‖
          ≤ 1 * Bpsi j := mul_le_mul hpow_le (hBpsi j _) (norm_nonneg _) zero_le_one
      _ = Bpsi j := one_mul _
      _ ≤ B1 := by linarith
  have hb2 : ∀ j ≤ k, ∀ x : ℝ,
      ‖iteratedDeriv j (fun r : ℝ => betaComplex r - betaComplex (2 * r)) x‖ ≤ B2 := by
    intro j hj x
    have hmem : j ∈ Finset.range (M + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le (le_trans hj hk))
    have hle_sum : Bbeta j ≤ ∑ i ∈ Finset.range (M + 1), Bbeta i :=
      Finset.single_le_sum (fun i _ => hBbeta_nn i) hmem
    exact le_trans (hBbeta j x) (by linarith)
  have hmul := iteratedDeriv_mul_bound k hcd1 hcd2 hb1 hb2 ρ
  have hpow_mono : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ M := pow_le_pow_right₀ (by norm_num) hk
  calc
    ‖iteratedDeriv k (fun r => (𝓕 psiSchwartz) (((2 : ℝ) ^ l)⁻¹ * r) *
        (betaComplex r - betaComplex (2 * r))) ρ‖
        ≤ (2 : ℝ) ^ k * B1 * B2 := hmul
    _ ≤ (2 : ℝ) ^ M * B1 * B2 := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpow_mono (le_of_lt hB1_pos))
        (le_of_lt hB2_pos)

/-- Scaling formula for 1D inverse Fourier transform of `g(a * ·)` (`a > 0`). -/
private lemma fourierInv_comp_mul (g : ℝ → ℂ) {a : ℝ} (ha : 0 < a) (x : ℝ) :
    𝓕⁻ (fun ρ => g (a * ρ)) x = (a⁻¹ : ℂ) * 𝓕⁻ g (a⁻¹ * x) := by
  rw [fourierInv_1d_eq_ePhase, fourierInv_1d_eq_ePhase]
  have hsub := Measure.integral_comp_mul_left (fun ξ : ℝ => g ξ * ePhase ((a⁻¹ * x) * ξ)) a
  rw [abs_inv, abs_of_pos ha] at hsub
  have hsimp : (fun ρ : ℝ => g (a * ρ) * ePhase (x * ρ)) =
      fun ρ : ℝ => g (a * ρ) * ePhase ((a⁻¹ * x) * (a * ρ)) := by
    ext ρ
    congr 1; congr 1
    field_simp [ne_of_gt ha]
  rw [hsimp, hsub, Complex.real_smul]
  simp

/-- Exact dyadic telescoping decomposition of `psiSchwartz`. -/
private lemma psiSchwartz_telescoping (l₀ : ℕ) (x : ℝ) :
    psiSchwartz x =
      (∑ l ∈ Finset.range l₀, (((2 : ℝ) ^ l)⁻¹ : ℂ) * phiHigh l (((2 : ℝ) ^ l)⁻¹ * x)) +
      (((2 : ℝ) ^ l₀)⁻¹ : ℂ) * phiLow l₀ (((2 : ℝ) ^ l₀)⁻¹ * x) := by
  have hfreq : ∀ ρ : ℝ,
      (𝓕 psiSchwartz) ρ =
        (∑ l ∈ Finset.range l₀, phiHatHigh l ((2 : ℝ) ^ l * ρ)) +
        phiHatLow l₀ ((2 : ℝ) ^ l₀ * ρ) := by
    intro ρ
    have hterm : ∀ l : ℕ, phiHatHigh l ((2 : ℝ) ^ l * ρ) =
        (𝓕 psiSchwartz) ρ * betaComplex ((2 : ℝ) ^ l * ρ) -
        (𝓕 psiSchwartz) ρ * betaComplex ((2 : ℝ) ^ (l + 1) * ρ) := by
      intro l
      change (𝓕 psiSchwartz) (((2 : ℝ) ^ l)⁻¹ * ((2 : ℝ) ^ l * ρ)) *
          (betaComplex ((2 : ℝ) ^ l * ρ) - betaComplex (2 * ((2 : ℝ) ^ l * ρ))) = _
      have h1 : ((2 : ℝ) ^ l)⁻¹ * ((2 : ℝ) ^ l * ρ) = ρ := by
        field_simp [pow_ne_zero l (by norm_num : (2 : ℝ) ≠ 0)]
      have h2 : 2 * ((2 : ℝ) ^ l * ρ) = (2 : ℝ) ^ (l + 1) * ρ := by rw [pow_succ]; ring
      rw [h1, h2, mul_sub]
    have hlow : phiHatLow l₀ ((2 : ℝ) ^ l₀ * ρ) =
        (𝓕 psiSchwartz) ρ * betaComplex ((2 : ℝ) ^ l₀ * ρ) := by
      change (𝓕 psiSchwartz) (((2 : ℝ) ^ l₀)⁻¹ * ((2 : ℝ) ^ l₀ * ρ)) *
          betaComplex ((2 : ℝ) ^ l₀ * ρ) = _
      have h1 : ((2 : ℝ) ^ l₀)⁻¹ * ((2 : ℝ) ^ l₀ * ρ) = ρ := by
        field_simp [pow_ne_zero l₀ (by norm_num : (2 : ℝ) ≠ 0)]
      rw [h1]
    simp_rw [hterm]
    have htele := Finset.sum_range_sub' (fun l => (𝓕 psiSchwartz) ρ * betaComplex ((2 : ℝ) ^ l * ρ)) l₀
    rw [hlow, htele]
    simp only [pow_zero, one_mul, sub_add_cancel]
    by_cases hρ : (1 / 8 : ℝ) ≤ |ρ|
    · rw [fourier_psiSchwartz_zero_of_abs_ge hρ, zero_mul]
    · push_neg at hρ
      have hle : |ρ| ≤ 1 / 4 := by linarith
      simp [betaComplex, betaBump_one_of_abs_le hle]
  have hinv_psi : psiSchwartz x = 𝓕⁻ (psiHatSchwartz : ℝ → ℂ) x := by
    have h := congrFun (congrArg DFunLike.coe
      (FourierTransform.fourierInv_fourier_eq (E := 𝓢(ℝ, ℂ)) (F := 𝓢(ℝ, ℂ)) psiSchwartz)) x
    rw [← h, SchwartzMap.fourierInv_coe]
    rfl
  have hfreq' : (psiHatSchwartz : ℝ → ℂ) = fun ρ =>
      (∑ l ∈ Finset.range l₀, phiHatHigh l ((2 : ℝ) ^ l * ρ)) +
      phiHatLow l₀ ((2 : ℝ) ^ l₀ * ρ) := funext hfreq
  rw [hinv_psi, hfreq', fourierInv_1d_eq_ePhase]
  have hint_high : ∀ l : ℕ,
      Integrable (fun ρ : ℝ => phiHatHigh l ((2 : ℝ) ^ l * ρ) * ePhase (x * ρ)) volume := by
    intro l
    have h1 : Integrable (fun ρ : ℝ => phiHatHigh l ((2 : ℝ) ^ l * ρ)) volume :=
      (phiHatHigh l).integrable.comp_mul_left' (pow_ne_zero l (by norm_num : (2 : ℝ) ≠ 0))
    refine h1.norm.mono' (h1.aestronglyMeasurable.mul
      (Complex.continuous_exp.comp (by continuity)).aestronglyMeasurable) ?_
    exact Eventually.of_forall fun ρ => by rw [norm_mul, ePhase_norm_m3, mul_one]
  have hint_low :
      Integrable (fun ρ : ℝ => phiHatLow l₀ ((2 : ℝ) ^ l₀ * ρ) * ePhase (x * ρ)) volume := by
    have h1 : Integrable (fun ρ : ℝ => phiHatLow l₀ ((2 : ℝ) ^ l₀ * ρ)) volume :=
      (phiHatLow l₀).integrable.comp_mul_left' (pow_ne_zero l₀ (by norm_num : (2 : ℝ) ≠ 0))
    refine h1.norm.mono' (h1.aestronglyMeasurable.mul
      (Complex.continuous_exp.comp (by continuity)).aestronglyMeasurable) ?_
    exact Eventually.of_forall fun ρ => by rw [norm_mul, ePhase_norm_m3, mul_one]
  simp_rw [add_mul, Finset.sum_mul]
  rw [integral_add (integrable_finset_sum_m3 _ fun l _ => hint_high l) hint_low,
    integral_finset_sum_m3 _ fun l _ => hint_high l]
  congr 1
  · refine Finset.sum_congr rfl fun l _ => ?_
    rw [← fourierInv_1d_eq_ePhase, fourierInv_comp_mul _ (by positivity)]
    simp [phiHigh, SchwartzMap.fourierInv_coe]
  · rw [← fourierInv_1d_eq_ePhase, fourierInv_comp_mul _ (by positivity)]
    simp [phiLow, SchwartzMap.fourierInv_coe]

/-! ### 4. Uniform `L^{3/2}` Bound for `phiLow l₀` -/

/-- Twice integration by parts for a `C^2` function supported in `[-1/2, 1/2]`. -/
private lemma fourierInv_decay_of_C2_supp_half {g : ℝ → ℂ}
    (hg : ContDiff ℝ (∞ : WithTop ℕ∞) g)
    (hsupp : ∀ ρ : ℝ, (1 / 2 : ℝ) ≤ |ρ| → g ρ = 0)
    {B₀ B₂ : ℝ} (hB₀ : ∀ ρ : ℝ, ‖g ρ‖ ≤ B₀) (hB₂ : ∀ ρ : ℝ, ‖deriv (deriv g) ρ‖ ≤ B₂)
    (s : ℝ) :
    ‖𝓕⁻ g s‖ ≤ (B₀ + B₂) / (1 + s ^ 2) := by
  have hB₀_nn : 0 ≤ B₀ := le_trans (norm_nonneg _) (hB₀ 0)
  have hB₂_nn : 0 ≤ B₂ := le_trans (norm_nonneg _) (hB₂ 0)
  have hdg_zero : ∀ ρ : ℝ, (3 / 4 : ℝ) ≤ |ρ| → deriv g ρ = 0 := by
    intro ρ hρ
    have hev : g =ᶠ[𝓝 ρ] (fun _ => (0 : ℂ)) := by
      have hopen : IsOpen {r : ℝ | (1 / 2 : ℝ) < |r|} :=
        isOpen_lt continuous_const continuous_abs
      refine Filter.eventually_of_mem (hopen.mem_nhds (by linarith : (1 / 2 : ℝ) < |ρ|)) ?_
      intro r hr
      exact hsupp r (le_of_lt hr)
    rw [hev.deriv_eq, deriv_const]
  have hg_int_eq : ∀ f : ℝ → ℂ, (∀ ρ : ℝ, (1 : ℝ) ≤ |ρ| → f ρ = 0) →
      ∫ ρ : ℝ, f ρ = ∫ ρ in (-1 : ℝ)..1, f ρ := by
    intro f hf
    rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    have hset : ∫ ρ in Ioc (-1 : ℝ) 1, f ρ = ∫ ρ : ℝ, f ρ := by
      refine setIntegral_eq_integral_of_forall_compl_eq_zero ?_
      intro ρ hρ
      rw [Set.mem_Ioc] at hρ; push_neg at hρ
      apply hf
      by_cases hle : -1 < ρ
      · exact le_trans (le_of_lt (hρ hle)) (le_abs_self ρ)
      · exact le_trans (by linarith) (neg_le_abs ρ)
    exact hset.symm
  -- Bound 1: ‖𝓕⁻ g s‖ ≤ B₀
  have hbd0 : ‖𝓕⁻ g s‖ ≤ B₀ := by
    rw [fourierInv_1d_eq_ePhase]
    have hsupp' : ∀ ρ : ℝ, (1 / 2 : ℝ) ≤ |ρ| → g ρ * ePhase (s * ρ) = 0 := by
      intro ρ hρ; rw [hsupp ρ hρ, zero_mul]
    have hset : ∫ ρ : ℝ, g ρ * ePhase (s * ρ) =
        ∫ ρ in Icc (-1 / 2 : ℝ) (1 / 2), g ρ * ePhase (s * ρ) := by
      refine (setIntegral_eq_integral_of_forall_compl_eq_zero ?_).symm
      intro ρ hρ
      rw [Set.mem_Icc] at hρ; push_neg at hρ
      apply hsupp'
      by_cases hle : -1 / 2 ≤ ρ
      · exact le_trans (le_of_lt (hρ hle)) (le_abs_self ρ)
      · exact le_trans (by linarith) (neg_le_abs ρ)
    rw [hset]
    calc
      ‖∫ ρ in Icc (-1 / 2 : ℝ) (1 / 2), g ρ * ePhase (s * ρ)‖
          ≤ ∫ ρ in Icc (-1 / 2 : ℝ) (1 / 2), ‖g ρ * ePhase (s * ρ)‖ :=
            norm_integral_le_integral_norm _
      _ ≤ ∫ ρ in Icc (-1 / 2 : ℝ) (1 / 2), B₀ := by
        refine setIntegral_mono_on ?_ (integrableOn_const (by simp)) measurableSet_Icc ?_
        · exact ((hg.continuous.mul (Complex.continuous_exp.comp (by continuity))).norm).continuousOn.integrableOn_compact isCompact_Icc
        · intro ρ _
          rw [norm_mul, ePhase_norm_m3, mul_one]
          exact hB₀ ρ
      _ = B₀ := by
        rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by norm_num)]
        norm_num
  -- Bound 2: s^2 * ‖𝓕⁻ g s‖ ≤ B₂
  have hbd2 : s ^ 2 * ‖𝓕⁻ g s‖ ≤ B₂ := by
    by_cases hs : s = 0
    · simp [hs, hB₂_nn]
    let c : ℂ := 2 * Real.pi * Complex.I * (s : ℂ)
    have hc_ne : c ≠ 0 := by
      have : (2 : ℂ) ≠ 0 := by norm_num
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt Real.pi_pos)
      have hs' : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs
      simp only [c]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero this hpi) Complex.I_ne_zero) hs'
    have hE_deriv : ∀ ρ : ℝ, HasDerivAt (fun r : ℝ => ePhase (s * r) / c) (ePhase (s * ρ)) ρ := by
      intro ρ
      have h1 : HasDerivAt (fun r : ℝ => c * (r : ℂ)) c ρ := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := ρ)).const_mul c
      have h2 : HasDerivAt (fun r : ℝ => Complex.exp (c * (r : ℂ)))
          (Complex.exp (c * (ρ : ℂ)) * c) ρ := h1.cexp
      have h3 : HasDerivAt (fun r : ℝ => Complex.exp (c * (r : ℂ)) / c)
          ((Complex.exp (c * (ρ : ℂ)) * c) / c) ρ := h2.div_const c
      have heq_fn : (fun r : ℝ => Complex.exp (c * (r : ℂ)) / c) =
          (fun r : ℝ => ePhase (s * r) / c) := by
        ext r; simp only [ePhase, c]; congr 2; push_cast; ring
      have heq_val : (Complex.exp (c * (ρ : ℂ)) * c) / c = ePhase (s * ρ) := by
        rw [mul_div_cancel_right₀ _ hc_ne]
        simp only [ePhase, c]; congr 1; push_cast; ring
      rw [heq_fn, heq_val] at h3
      exact h3
    have hF_eq : 𝓕⁻ g s = ∫ ρ in (-1 : ℝ)..1, g ρ * ePhase (s * ρ) := by
      rw [fourierInv_1d_eq_ePhase]
      exact hg_int_eq _ (fun ρ hρ => by rw [hsupp ρ (by linarith), zero_mul])
    have hibp1 : ∫ ρ in (-1 : ℝ)..1, g ρ * ePhase (s * ρ) =
        - ∫ ρ in (-1 : ℝ)..1, deriv g ρ * (ePhase (s * ρ) / c) := by
      have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul
        (u := g) (v := fun r => ePhase (s * r) / c)
        (u' := deriv g) (v' := fun r => ePhase (s * r))
        (a := -1) (b := 1)
        (fun x _ => (hg.differentiable (by simp)).differentiableAt.hasDerivAt)
        (fun x _ => hE_deriv x)
        ((contDiff_deriv_infty hg).continuous.intervalIntegrable _ _)
        ((Complex.continuous_exp.comp (by continuity)).intervalIntegrable _ _)
      have h1 : g 1 = 0 := hsupp 1 (by norm_num)
      have hm1 : g (-1) = 0 := hsupp (-1) (by norm_num)
      rw [h, h1, hm1]
      simp
    have hibp2 : ∫ ρ in (-1 : ℝ)..1, deriv g ρ * (ePhase (s * ρ) / c) =
        -(c⁻¹ * ∫ ρ in (-1 : ℝ)..1, deriv (deriv g) ρ * (ePhase (s * ρ) / c)) := by
      have hpull : ∫ ρ in (-1 : ℝ)..1, deriv g ρ * (ePhase (s * ρ) / c) =
          c⁻¹ * ∫ ρ in (-1 : ℝ)..1, deriv g ρ * ePhase (s * ρ) := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun ρ _ => by ring
      rw [hpull]
      congr 1
      have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul
        (u := deriv g) (v := fun r => ePhase (s * r) / c)
        (u' := deriv (deriv g)) (v' := fun r => ePhase (s * r))
        (a := -1) (b := 1)
        (fun x _ => ((contDiff_deriv_infty hg).differentiable (by simp)).differentiableAt.hasDerivAt)
        (fun x _ => hE_deriv x)
        ((contDiff_deriv_infty (contDiff_deriv_infty hg)).continuous.intervalIntegrable _ _)
        ((Complex.continuous_exp.comp (by continuity)).intervalIntegrable _ _)
      have h1 : deriv g 1 = 0 := hdg_zero 1 (by norm_num)
      have hm1 : deriv g (-1) = 0 := hdg_zero (-1) (by norm_num)
      rw [h, h1, hm1]
      simp
    have hF_ibp : 𝓕⁻ g s =
        (c⁻¹ * c⁻¹) * ∫ ρ in (-1 : ℝ)..1, deriv (deriv g) ρ * ePhase (s * ρ) := by
      rw [hF_eq, hibp1, hibp2, neg_neg]
      have hpull : ∫ ρ in (-1 : ℝ)..1, deriv (deriv g) ρ * (ePhase (s * ρ) / c) =
          c⁻¹ * ∫ ρ in (-1 : ℝ)..1, deriv (deriv g) ρ * ePhase (s * ρ) := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun ρ _ => by ring
      rw [hpull]
      ring
    have hnorm_c : ‖c‖ = 2 * Real.pi * |s| := by
      simp only [c, norm_mul, Complex.norm_ofNat, Complex.norm_real, Complex.norm_I, mul_one,
        Real.norm_of_nonneg (le_of_lt Real.pi_pos), Real.norm_eq_abs]
    have hnorm_int : ‖∫ ρ in (-1 : ℝ)..1, deriv (deriv g) ρ * ePhase (s * ρ)‖ ≤ 2 * B₂ := by
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (-1 : ℝ)) (b := 1)
        (C := B₂) (f := fun ρ => deriv (deriv g) ρ * ePhase (s * ρ)) fun ρ _ => by
          rw [norm_mul, ePhase_norm_m3, mul_one]
          exact hB₂ ρ
      have habs : |(1 : ℝ) - (-1)| = 2 := by norm_num
      rw [habs] at hle
      linarith
    have hnorm_F : ‖𝓕⁻ g s‖ ≤ (2 * Real.pi * |s|)⁻¹ ^ 2 * (2 * B₂) := by
      rw [hF_ibp, norm_mul, norm_mul, norm_inv, hnorm_c]
      rw [← sq]
      exact mul_le_mul_of_nonneg_left hnorm_int (sq_nonneg _)
    have hpi_ge : (2 : ℝ) ≤ 2 * Real.pi ^ 2 := by
      have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
      nlinarith
    have hs2 : s ^ 2 = |s| ^ 2 := (sq_abs s).symm
    have hs_pos : 0 < |s| := abs_pos.mpr hs
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    have h1 : s ^ 2 * ((2 * Real.pi * |s|)⁻¹ ^ 2 * (2 * B₂)) = B₂ / (2 * Real.pi ^ 2) := by
      rw [hs2]
      field_simp [ne_of_gt hs_pos, ne_of_gt hpi_pos]
    calc
      s ^ 2 * ‖𝓕⁻ g s‖ ≤ s ^ 2 * ((2 * Real.pi * |s|)⁻¹ ^ 2 * (2 * B₂)) :=
        mul_le_mul_of_nonneg_left hnorm_F (sq_nonneg s)
      _ = B₂ / (2 * Real.pi ^ 2) := h1
      _ ≤ B₂ / 1 := div_le_div_of_nonneg_left hB₂_nn zero_lt_one (by linarith)
      _ = B₂ := div_one B₂
  have hpos : 0 < 1 + s ^ 2 := by positivity
  rw [le_div_iff₀ hpos]
  nlinarith

/-- Uniform `L^{3/2}` bound for `phiLow l₀`, independent of `l₀ : ℕ`. -/
private lemma exists_uniform_L32_phiLow :
    ∃ C_low : ℝ, 0 < C_low ∧ ∀ l₀ : ℕ,
      eLpNorm (fun s : ℝ => phiLow l₀ s) (ENNReal.ofReal ((3 : ℝ) / 2)) volume ≤
        ENNReal.ofReal C_low := by
  have hpsi_bd : ∀ k : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ x : ℝ, ‖iteratedDeriv k (psiHatSchwartz : ℝ → ℂ) x‖ ≤ B :=
    psiHatSchwartz_deriv_bound
  have hbeta_bd : ∀ k : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ x : ℝ, ‖iteratedDeriv k betaComplex x‖ ≤ B := by
    intro k
    have hcont : Continuous (fun x : ℝ => ‖iteratedDeriv k betaComplex x‖) :=
      ((contDiff_iteratedDeriv_infty k contDiff_betaComplex).continuous).norm
    obtain ⟨B, hB⟩ := hcont.bounded_above_of_compact_support
      (hasCompactSupport_iteratedDeriv hasCompactSupport_betaComplex k).norm
    exact ⟨max B 0, le_max_right _ _, fun x => le_trans (by simpa [norm_norm] using hB x) (le_max_left _ _)⟩
  choose Bpsi hBpsi_nn hBpsi using hpsi_bd
  choose Bbeta hBbeta_nn hBbeta using hbeta_bd
  let B1 : ℝ := 1 + Bpsi 0 + Bpsi 1 + Bpsi 2
  let B2 : ℝ := 1 + Bbeta 0 + Bbeta 1 + Bbeta 2
  let Btot : ℝ := 5 * B1 * B2
  have hB1_pos : 0 < B1 := by linarith [hBpsi_nn 0, hBpsi_nn 1, hBpsi_nn 2]
  have hB2_pos : 0 < B2 := by linarith [hBbeta_nn 0, hBbeta_nn 1, hBbeta_nn 2]
  have hBtot_pos : 0 < Btot := by positivity
  refine ⟨Btot * Real.pi ^ ((2 : ℝ) / 3), by positivity, ?_⟩
  intro l₀
  have hpt : ∀ s : ℝ, ‖phiLow l₀ s‖ ≤ Btot / (1 + s ^ 2) := by
    intro s
    have hg_cd : ContDiff ℝ (∞ : WithTop ℕ∞) (phiHatLow l₀ : ℝ → ℂ) := (phiHatLow l₀).smooth'
    have hg_supp : ∀ ρ : ℝ, (1 / 2 : ℝ) ≤ |ρ| → phiHatLow l₀ ρ = 0 := by
      intro ρ hρ
      change (𝓕 psiSchwartz) (((2 : ℝ) ^ l₀)⁻¹ * ρ) * betaComplex ρ = 0
      simp [betaComplex, betaBump_zero_of_abs_ge hρ]
    have hpsi_sm : ContDiff ℝ (∞ : WithTop ℕ∞) (psiHatSchwartz : ℝ → ℂ) := psiHatSchwartz.smooth'
    have hcd1 : ContDiff ℝ (∞ : WithTop ℕ∞) (fun r : ℝ => (psiHatSchwartz : ℝ → ℂ) (((2 : ℝ) ^ l₀)⁻¹ * r)) :=
      hpsi_sm.comp (contDiff_const.mul contDiff_id)
    have hb1 : ∀ j ≤ 2, ∀ x : ℝ,
        ‖iteratedDeriv j (fun r : ℝ => (psiHatSchwartz : ℝ → ℂ) (((2 : ℝ) ^ l₀)⁻¹ * r)) x‖ ≤ B1 := by
      intro j hj x
      rw [iteratedDeriv_comp_const_mul_c j hpsi_sm (((2 : ℝ) ^ l₀)⁻¹) x, norm_mul,
        Complex.norm_real]
      have hpow_le : |(((2 : ℝ) ^ l₀)⁻¹) ^ j| ≤ 1 := by
        rw [abs_of_nonneg (by positivity)]
        exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num)))
      have hBpsi_le : Bpsi j ≤ B1 := by
        interval_cases j <;> linarith [hBpsi_nn 0, hBpsi_nn 1, hBpsi_nn 2]
      calc
        |(((2 : ℝ) ^ l₀)⁻¹) ^ j| * ‖iteratedDeriv j (psiHatSchwartz : ℝ → ℂ) (((2 : ℝ) ^ l₀)⁻¹ * x)‖
            ≤ 1 * Bpsi j := mul_le_mul hpow_le (hBpsi j _) (norm_nonneg _) zero_le_one
        _ ≤ B1 := by linarith
    have hb2 : ∀ j ≤ 2, ∀ x : ℝ, ‖iteratedDeriv j betaComplex x‖ ≤ B2 := by
      intro j hj x
      have hBbeta_le : Bbeta j ≤ B2 := by
        interval_cases j <;> linarith [hBbeta_nn 0, hBbeta_nn 1, hBbeta_nn 2]
      exact le_trans (hBbeta j x) hBbeta_le
    have h0 : ∀ ρ : ℝ, ‖phiHatLow l₀ ρ‖ ≤ B1 * B2 := by
      intro ρ
      have h := iteratedDeriv_mul_bound 0 hcd1 contDiff_betaComplex
        (fun j hj x => hb1 j (by omega) x) (fun j hj x => hb2 j (by omega) x) ρ
      change ‖(psiHatSchwartz : ℝ → ℂ) (((2 : ℝ) ^ l₀)⁻¹ * ρ) * betaComplex ρ‖ ≤ B1 * B2
      simpa using h
    have h2 : ∀ ρ : ℝ, ‖deriv (deriv (phiHatLow l₀ : ℝ → ℂ)) ρ‖ ≤ 4 * B1 * B2 := by
      intro ρ
      have h := iteratedDeriv_mul_bound 2 hcd1 contDiff_betaComplex hb1 hb2 ρ
      have hid : iteratedDeriv 2 (phiHatLow l₀ : ℝ → ℂ) ρ =
          deriv (deriv (phiHatLow l₀ : ℝ → ℂ)) ρ := by
        rw [iteratedDeriv_succ, iteratedDeriv_one]
      rw [← hid]
      change ‖iteratedDeriv 2 (fun r => (psiHatSchwartz : ℝ → ℂ) (((2 : ℝ) ^ l₀)⁻¹ * r) * betaComplex r) ρ‖ ≤ 4 * B1 * B2
      simpa [show (2 : ℝ) ^ 2 = 4 by norm_num] using h
    have hdec := fourierInv_decay_of_C2_supp_half hg_cd hg_supp h0 h2 s
    have hcoe : phiLow l₀ s = 𝓕⁻ (phiHatLow l₀ : ℝ → ℂ) s := by
      change (𝓕⁻ (phiHatLow l₀)) s = _
      rw [SchwartzMap.fourierInv_coe]
    rw [hcoe]
    have hsum : B1 * B2 + 4 * B1 * B2 = Btot := by simp [Btot]; ring
    rw [hsum] at hdec
    exact hdec
  -- Now bound eLpNorm via (1 + s^2)^{-3/2} ≤ (1 + s^2)^{-1}
  have hp0 : ENNReal.ofReal ((3 : ℝ) / 2) ≠ 0 := by
    simp [ENNReal.ofReal_eq_zero]
  have hptop : ENNReal.ofReal ((3 : ℝ) / 2) ≠ ⊤ := ENNReal.ofReal_ne_top
  have hp_toReal : (ENNReal.ofReal ((3 : ℝ) / 2)).toReal = (3 : ℝ) / 2 :=
    ENNReal.toReal_ofReal (by norm_num)
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop (phiLow l₀).continuous.aestronglyMeasurable,
    hp_toReal]
  have hlint : ∫⁻ s : ℝ, ‖phiLow l₀ s‖ₑ ^ ((3 : ℝ) / 2) ∂volume ≤
      ENNReal.ofReal (Btot ^ ((3 : ℝ) / 2) * Real.pi) := by
    calc
      ∫⁻ s : ℝ, ‖phiLow l₀ s‖ₑ ^ ((3 : ℝ) / 2) ∂volume
          ≤ ∫⁻ s : ℝ, ENNReal.ofReal (Btot ^ ((3 : ℝ) / 2) * (1 + s ^ 2)⁻¹) ∂volume := by
        refine lintegral_mono fun s => ?_
        rw [← ofReal_norm_eq_eNorm_m3, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hinv_pos : 0 < (1 + s ^ 2)⁻¹ := by positivity
        have hinv_nn : 0 ≤ (1 + s ^ 2)⁻¹ := le_of_lt hinv_pos
        have hinv_le1 : (1 + s ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg s])
        have hpow : ((1 + s ^ 2)⁻¹) ^ ((3 : ℝ) / 2) ≤ (1 + s ^ 2)⁻¹ := by
          calc
            ((1 + s ^ 2)⁻¹) ^ ((3 : ℝ) / 2) ≤ ((1 + s ^ 2)⁻¹) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_ge hinv_pos hinv_le1 (by norm_num)
            _ = (1 + s ^ 2)⁻¹ := Real.rpow_one _
        calc
          ‖phiLow l₀ s‖ ^ ((3 : ℝ) / 2)
              ≤ (Btot * (1 + s ^ 2)⁻¹) ^ ((3 : ℝ) / 2) := by
                refine Real.rpow_le_rpow (norm_nonneg _) ?_ (by norm_num)
                simpa [div_eq_mul_inv] using hpt s
          _ = Btot ^ ((3 : ℝ) / 2) * ((1 + s ^ 2)⁻¹) ^ ((3 : ℝ) / 2) :=
              Real.mul_rpow (le_of_lt hBtot_pos) hinv_nn
          _ ≤ Btot ^ ((3 : ℝ) / 2) * (1 + s ^ 2)⁻¹ :=
              mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = ENNReal.ofReal (∫ s : ℝ, Btot ^ ((3 : ℝ) / 2) * (1 + s ^ 2)⁻¹) := by
        refine (ofReal_integral_eq_lintegral_ofReal ?_ (Eventually.of_forall fun s => by positivity)).symm
        exact (integrable_inv_one_add_sq).const_mul _
      _ = ENNReal.ofReal (Btot ^ ((3 : ℝ) / 2) * Real.pi) := by
        rw [integral_const_mul, integral_univ_inv_one_add_sq]
  calc
    (∫⁻ s : ℝ, ‖phiLow l₀ s‖ₑ ^ ((3 : ℝ) / 2) ∂volume) ^ (1 / ((3 : ℝ) / 2))
        ≤ (ENNReal.ofReal (Btot ^ ((3 : ℝ) / 2) * Real.pi)) ^ (1 / ((3 : ℝ) / 2)) :=
          ENNReal.rpow_le_rpow hlint (by norm_num)
    _ = ENNReal.ofReal ((Btot ^ ((3 : ℝ) / 2) * Real.pi) ^ ((2 : ℝ) / 3)) := by
      rw [show (1 : ℝ) / ((3 : ℝ) / 2) = (2 : ℝ) / 3 by norm_num,
        ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)]
    _ = ENNReal.ofReal (Btot * Real.pi ^ ((2 : ℝ) / 3)) := by
      congr 1
      rw [Real.mul_rpow (by positivity) (le_of_lt Real.pi_pos),
        ← Real.rpow_mul (le_of_lt hBtot_pos)]
      norm_num

/-! ### 5. Greedy Coloring and Finite Hölder Inequality -/

/-- Greedy coloring of a finite parameter set obeying `FrostmanBallBound (C * D) (C' * T) X`
at scale `1 ≤ h_l ≤ C' * T` into `K = ⌊C * D * h_l⌋ + 1` color classes that are `h_l`-separated. -/
private lemma exists_greedy_coloring {U H h_l : ℝ} (hh1 : 1 ≤ h_l) (hhH : h_l ≤ H)
    (X : Finset (Param 3)) (hFrost : FrostmanBallBound U H X) :
    let K := Nat.floor (U * h_l) + 1
    ∃ col : Param 3 → ℕ,
      (∀ Q ∈ X, col Q < K) ∧
      (∀ Q₁ ∈ X, ∀ Q₂ ∈ X, Q₁ ≠ Q₂ → col Q₁ = col Q₂ → h_l ≤ euclidParamNorm (Q₁ - Q₂)) := by
  intro K
  have hstep : ∀ S : Finset (Param 3), S ⊆ X →
      ∃ col : Param 3 → ℕ,
        (∀ Q ∈ S, col Q < K) ∧
        (∀ Q₁ ∈ S, ∀ Q₂ ∈ S, Q₁ ≠ Q₂ → col Q₁ = col Q₂ → h_l ≤ euclidParamNorm (Q₁ - Q₂)) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _
      exact ⟨fun _ => 0, by simp, by simp⟩
    | @insert Q S' hQnot ih =>
      intro hsub
      have hS'_sub : S' ⊆ X := Finset.Subset.trans (Finset.subset_insert Q S') hsub
      have hQ_mem : Q ∈ X := hsub (Finset.mem_insert_self Q S')
      obtain ⟨col', hcol'_lt, hcol'_sep⟩ := ih hS'_sub
      let nbrs : Finset (Param 3) := S'.filter (fun P => euclidParamNorm (P - Q) < h_l)
      have hcard_lt : nbrs.card < K := by
        have hsub_all : insert Q nbrs ⊆ X.filter (fun P => euclidParamNorm (P - Q) < h_l) := by
          intro P hP
          rw [Finset.mem_filter]
          rcases Finset.mem_insert.mp hP with rfl | hP'
          · refine ⟨hQ_mem, ?_⟩
            simpa [sub_self, euclidParamNorm_zero_m3] using (lt_of_lt_of_le zero_lt_one hh1)
          · rw [Finset.mem_filter] at hP'
            exact ⟨hS'_sub hP'.1, hP'.2⟩
        have hQ_not_nbrs : Q ∉ nbrs := fun h => hQnot (Finset.mem_filter.mp h).1
        have hcard1 : nbrs.card + 1 ≤ (X.filter (fun P => euclidParamNorm (P - Q) < h_l)).card := by
          rw [← Finset.card_insert_of_notMem hQ_not_nbrs]
          exact Finset.card_le_card hsub_all
        have hfb := hFrost Q h_l hh1 hhH
        have hU_nn : 0 ≤ U * h_l := le_trans (Nat.cast_nonneg _) hfb
        have hle_floor : (X.filter (fun P => euclidParamNorm (P - Q) < h_l)).card ≤
            Nat.floor (U * h_l) := Nat.le_floor hfb
        omega
      have hused_lt : (nbrs.image col').card < (Finset.range K).card := by
        rw [Finset.card_range]
        exact lt_of_le_of_lt Finset.card_image_le hcard_lt
      obtain ⟨c, hc_range, hc_not_used⟩ : ∃ c ∈ Finset.range K, c ∉ nbrs.image col' := by
        by_contra hall
        push_neg at hall
        have hle : (Finset.range K).card ≤ (nbrs.image col').card :=
          Finset.card_le_card fun x hx => hall x hx
        omega
      classical
      let col : Param 3 → ℕ := fun P => if P = Q then c else col' P
      refine ⟨col, ?_, ?_⟩
      · intro P hP
        rcases Finset.mem_insert.mp hP with rfl | hP'
        · simpa [col] using Finset.mem_range.mp hc_range
        · have hne : P ≠ Q := fun h => hQnot (h ▸ hP')
          simpa [col, hne] using hcol'_lt P hP'
      · intro P₁ hP₁ P₂ hP₂ hne heq
        rcases Finset.mem_insert.mp hP₁ with rfl | hP₁' <;>
        rcases Finset.mem_insert.mp hP₂ with rfl | hP₂'
        · exact (hne rfl).elim
        · have hne2 : P₂ ≠ P₁ := Ne.symm hne
          have hcol_eq : c = col' P₂ := by simpa [col, hne2] using heq
          have hnot_nbr : P₂ ∉ nbrs := by
            intro hmem
            exact hc_not_used (Finset.mem_image.mpr ⟨P₂, hmem, hcol_eq.symm⟩)
          have hge : h_l ≤ euclidParamNorm (P₂ - P₁) := by
            by_contra hlt
            push_neg at hlt
            exact hnot_nbr (Finset.mem_filter.mpr ⟨hP₂', hlt⟩)
          rwa [euclidParamNorm_sub_comm_m3]
        · have hcol_eq : col' P₁ = c := by simpa [col, hne] using heq
          have hnot_nbr : P₁ ∉ nbrs := by
            intro hmem
            exact hc_not_used (Finset.mem_image.mpr ⟨P₁, hmem, hcol_eq⟩)
          by_contra hlt
          push_neg at hlt
          exact hnot_nbr (Finset.mem_filter.mpr ⟨hP₁', hlt⟩)
        · have h1 : P₁ ≠ Q := fun h => hQnot (h ▸ hP₁')
          have h2 : P₂ ≠ Q := fun h => hQnot (h ▸ hP₂')
          exact hcol'_sep P₁ hP₁' P₂ hP₂' hne (by simpa [col, h1, h2] using heq)
  exact hstep X Finset.Subset.rfl

/-- Finite Hölder inequality for `2/3` power:
`∑ k ∈ s, (f k)^(2/3) ≤ s.card^(1/3) * (∑ k ∈ s, f k)^(2/3)` for `f ≥ 0`. -/
private lemma sum_rpow_two_thirds_le {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    ∑ i ∈ s, (f i) ^ ((2 : ℝ) / 3) ≤
      (s.card : ℝ) ^ ((1 : ℝ) / 3) * (∑ i ∈ s, f i) ^ ((2 : ℝ) / 3) := by
  have hpq : (3 : ℝ).HolderConjugate ((3 : ℝ) / 2) := by
    constructor <;> norm_num
  have h := Real.inner_le_Lp_mul_Lq s (fun _ => (1 : ℝ)) (fun i => (f i) ^ ((2 : ℝ) / 3)) hpq
  have hL : ∑ i ∈ s, 1 * (f i) ^ ((2 : ℝ) / 3) = ∑ i ∈ s, (f i) ^ ((2 : ℝ) / 3) := by
    simp
  have hR1 : (∑ i ∈ s, |(1 : ℝ)| ^ (3 : ℝ)) ^ (1 / (3 : ℝ)) = (s.card : ℝ) ^ ((1 : ℝ) / 3) := by
    simp
  have hR2 : (∑ i ∈ s, |(f i) ^ ((2 : ℝ) / 3)| ^ ((3 : ℝ) / 2)) ^ (1 / ((3 : ℝ) / 2)) =
      (∑ i ∈ s, f i) ^ ((2 : ℝ) / 3) := by
    rw [show (1 : ℝ) / ((3 : ℝ) / 2) = (2 : ℝ) / 3 by norm_num]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [abs_of_nonneg (Real.rpow_nonneg (hf i hi) _), ← Real.rpow_mul (hf i hi)]
    norm_num
  rw [hL, hR1, hR2] at h
  exact h

/-! ### 6. Measure-Scaling and Translation Helpers on `𝕊² × ℝ` -/

/-- `lintegral` scaling under `t ↦ t / a` (`a > 0`) for Lebesgue measure on `ℝ`. -/
private lemma lintegral_comp_div_lebesgue {a : ℝ} (ha : 0 < a) (g : ℝ → ℝ≥0∞) :
    ∫⁻ t : ℝ, g (t / a) ∂volume = ENNReal.ofReal a * ∫⁻ s : ℝ, g s ∂volume := by
  have hinv_ne : a⁻¹ ≠ 0 := inv_ne_zero (ne_of_gt ha)
  let e : ℝ ≃ᵐ ℝ := (Homeomorph.smul (Units.mk0 a⁻¹ hinv_ne)).toMeasurableEquiv
  have he_apply : ∀ t : ℝ, e t = t / a := fun t => by
    change a⁻¹ * t = t / a
    ring
  have hmap : Measure.map e volume = ENNReal.ofReal a • (volume : Measure ℝ) := by
    have h := Measure.map_addHaar_smul (volume : Measure ℝ) hinv_ne
    simp only [Module.finrank_self, pow_one, inv_inv, abs_of_pos ha] at h
    exact h
  calc
    ∫⁻ t : ℝ, g (t / a) ∂volume = ∫⁻ t : ℝ, g (e t) ∂volume := by simp_rw [he_apply]
    _ = ∫⁻ s : ℝ, g s ∂(Measure.map e volume) := (lintegral_map_equiv g e).symm
    _ = ENNReal.ofReal a * ∫⁻ s : ℝ, g s ∂volume := by rw [hmap, lintegral_smul_measure]; rfl

/-- `L^{3/2}(𝕊² × ℝ)` norm scales by `a^{2/3}` under `t ↦ t / a` (`a > 0`). -/
private lemma eLpNorm_scale_snd {a : ℝ} (ha : 0 < a)
    (F : Metric.sphere (0 : Space 3) 1 × ℝ → ℂ)
    (hF : AEStronglyMeasurable F ((volume : Measure (Space 3)).toSphere.prod volume)) :
    eLpNorm (fun z : Metric.sphere (0 : Space 3) 1 × ℝ => F (z.1, z.2 / a))
        (ENNReal.ofReal ((3 : ℝ) / 2))
        ((volume : Measure (Space 3)).toSphere.prod volume) =
      ENNReal.ofReal (a ^ ((2 : ℝ) / 3)) *
        eLpNorm F (ENNReal.ofReal ((3 : ℝ) / 2))
          ((volume : Measure (Space 3)).toSphere.prod volume) := by
  let μ : Measure (Metric.sphere (0 : Space 3) 1) := (volume : Measure (Space 3)).toSphere
  have hp0 : ENNReal.ofReal ((3 : ℝ) / 2) ≠ 0 := by simp [ENNReal.ofReal_eq_zero]
  have hptop : ENNReal.ofReal ((3 : ℝ) / 2) ≠ ⊤ := ENNReal.ofReal_ne_top
  have hp_toReal : (ENNReal.ofReal ((3 : ℝ) / 2)).toReal = (3 : ℝ) / 2 :=
    ENNReal.toReal_ofReal (by norm_num)
  have hmeas_scaled : AEStronglyMeasurable
      (fun z : Metric.sphere (0 : Space 3) 1 × ℝ => F (z.1, z.2 / a)) (μ.prod volume) := by
    have hinv_ne : a⁻¹ ≠ 0 := inv_ne_zero (ne_of_gt ha)
    have hmap2 : Measure.map (fun t : ℝ => t / a) volume = ENNReal.ofReal a • (volume : Measure ℝ) := by
      have h := Measure.map_addHaar_smul (volume : Measure ℝ) hinv_ne
      simp only [Module.finrank_self, pow_one, inv_inv, abs_of_pos ha] at h
      have heq : (fun t : ℝ => a⁻¹ • t) = fun t : ℝ => t / a := by ext t; simp [div_eq_inv_mul]
      rwa [heq] at h
    have hmp2 : MeasurePreserving (fun t : ℝ => t / a) volume (ENNReal.ofReal a • (volume : Measure ℝ)) :=
      ⟨(continuous_id.div_const a).measurable, hmap2⟩
    have hprod := (MeasurePreserving.id μ).prod hmp2
    have hmap_prod : Measure.map (fun z : Metric.sphere (0 : Space 3) 1 × ℝ => (z.1, z.2 / a))
        (μ.prod volume) = ENNReal.ofReal a • (μ.prod volume) := by
      have h := hprod.map_eq
      rw [Measure.prod_smul_right] at h
      exact h
    have hqmp : Measure.QuasiMeasurePreserving
        (fun z : Metric.sphere (0 : Space 3) 1 × ℝ => (z.1, z.2 / a))
        (μ.prod volume) (μ.prod volume) := by
      refine ⟨(continuous_fst.prodMk (continuous_snd.div_const a)).measurable.aemeasurable, ?_⟩
      rw [hmap_prod]
      exact Measure.AbsolutelyContinuous.smul_left Measure.AbsolutelyContinuous.rfl _
    exact hF.comp_quasiMeasurePreserving hqmp
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop hmeas_scaled,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop hF, hp_toReal]
  have hlint : ∫⁻ z, ‖F (z.1, z.2 / a)‖ₑ ^ ((3 : ℝ) / 2) ∂(μ.prod volume) =
      ENNReal.ofReal a * ∫⁻ z, ‖F z‖ₑ ^ ((3 : ℝ) / 2) ∂(μ.prod volume) := by
    rw [lintegral_prod _ (hmeas_scaled.eNorm.pow_const _),
      lintegral_prod _ (hF.eNorm.pow_const _), ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun u => ?_
    exact lintegral_comp_div_lebesgue ha (fun t : ℝ => ‖F (u, t)‖ₑ ^ ((3 : ℝ) / 2))
  rw [hlint, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
    show (1 : ℝ) / ((3 : ℝ) / 2) = (2 : ℝ) / 3 by norm_num,
    ENNReal.ofReal_rpow_of_nonneg (le_of_lt ha) (by norm_num)]

/-- `L^{3/2}(𝕊² × ℝ)` norm of a single translated & scaled profile `φ((t - π_u Q) / a)`. -/
private lemma eLpNorm_single_profile {a : ℝ} (ha : 0 < a) (φ : 𝓢(ℝ, ℂ)) (Q : Param 3) :
    eLpNorm (fun z : Metric.sphere (0 : Space 3) 1 × ℝ =>
        φ ((z.2 - piProj (z.1 : Space 3) Q) / a))
        (ENNReal.ofReal ((3 : ℝ) / 2))
        ((volume : Measure (Space 3)).toSphere.prod volume) =
      ((volume : Measure (Space 3)).toSphere Set.univ) ^ ((2 : ℝ) / 3) *
        ENNReal.ofReal (a ^ ((2 : ℝ) / 3)) *
        eLpNorm (fun s : ℝ => φ s) (ENNReal.ofReal ((3 : ℝ) / 2)) volume := by
  let μ : Measure (Metric.sphere (0 : Space 3) 1) := (volume : Measure (Space 3)).toSphere
  have hp0 : ENNReal.ofReal ((3 : ℝ) / 2) ≠ 0 := by simp [ENNReal.ofReal_eq_zero]
  have hptop : ENNReal.ofReal ((3 : ℝ) / 2) ≠ ⊤ := ENNReal.ofReal_ne_top
  have hp_toReal : (ENNReal.ofReal ((3 : ℝ) / 2)).toReal = (3 : ℝ) / 2 :=
    ENNReal.toReal_ofReal (by norm_num)
  have hcont_pi : Continuous (fun u : Metric.sphere (0 : Space 3) 1 => piProj (u : Space 3) Q) :=
    continuous_const.add (continuous_const.inner continuous_subtypeVal)
  have hcont_f : Continuous (fun z : Metric.sphere (0 : Space 3) 1 × ℝ =>
      φ ((z.2 - piProj (z.1 : Space 3) Q) / a)) :=
    φ.continuous.comp ((continuous_snd.sub (hcont_pi.comp continuous_fst)).div_const a)
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop hcont_f.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop φ.continuous.aestronglyMeasurable, hp_toReal]
  have hlint : ∫⁻ z, ‖φ ((z.2 - piProj (z.1 : Space 3) Q) / a)‖ₑ ^ ((3 : ℝ) / 2)
        ∂(μ.prod volume) =
      μ Set.univ * (ENNReal.ofReal a * ∫⁻ s : ℝ, ‖φ s‖ₑ ^ ((3 : ℝ) / 2) ∂volume) := by
    rw [lintegral_prod _ (hcont_f.aestronglyMeasurable.eNorm.pow_const _)]
    have hinner : ∀ u : Metric.sphere (0 : Space 3) 1,
        ∫⁻ t : ℝ, ‖φ ((t - piProj (u : Space 3) Q) / a)‖ₑ ^ ((3 : ℝ) / 2) ∂volume =
          ENNReal.ofReal a * ∫⁻ s : ℝ, ‖φ s‖ₑ ^ ((3 : ℝ) / 2) ∂volume := by
      intro u
      have htrans := MeasureTheory.lintegral_sub_right_eq_self (μ := (volume : Measure ℝ))
        (fun t : ℝ => ‖φ (t / a)‖ₑ ^ ((3 : ℝ) / 2)) (piProj (u : Space 3) Q)
      rw [htrans]
      exact lintegral_comp_div_lebesgue ha (fun s : ℝ => ‖φ s‖ₑ ^ ((3 : ℝ) / 2))
    simp_rw [hinner]
    rw [lintegral_const, mul_comm]
  rw [hlint, show (1 : ℝ) / ((3 : ℝ) / 2) = (2 : ℝ) / 3 by norm_num,
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
    ENNReal.ofReal_rpow_of_nonneg (le_of_lt ha) (by norm_num), mul_assoc]

/-! ### 7. Elementary Logarithmic Absorption Helper -/

private lemma lLog_rpow_le_C_mul_rpow {ε : ℝ} (hε : 0 < ε) :
    ∃ C_log : ℝ, 0 < C_log ∧ ∀ T : ℝ, 2 ≤ T →
      lLog T ^ ((5 : ℝ) / 2) ≤ C_log * T ^ ε := by
  let α : ℝ := 2 * ε / 5
  have hα : 0 < α := by positivity
  let C₁ : ℝ := 1 + (2 : ℝ) ^ α / α
  have hC₁ : 0 < C₁ := by positivity
  refine ⟨C₁ ^ ((5 : ℝ) / 2), by positivity, ?_⟩
  intro T hT
  have hT_pos : 0 < T := by linarith
  have h2T_pos : 0 < 2 + T := by linarith
  have hlog : Real.log (2 + T) ≤ (2 + T) ^ α / α := by
    have h1 : α * Real.log (2 + T) = Real.log ((2 + T) ^ α) := by
      rw [Real.log_rpow h2T_pos]
    have h2 : Real.log ((2 + T) ^ α) ≤ (2 + T) ^ α := by
      linarith [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos h2T_pos α)]
    rw [le_div_iff₀ hα, mul_comm]
    linarith
  have h2T_le : (2 + T) ^ α ≤ (2 * T) ^ α :=
    Real.rpow_le_rpow (le_of_lt h2T_pos) (by linarith) (le_of_lt hα)
  have h1_le : (1 : ℝ) ≤ T ^ α := Real.one_le_rpow (by linarith) (le_of_lt hα)
  have hlLog : lLog T ≤ C₁ * T ^ α := by
    unfold lLog
    have hmul : (2 * T) ^ α = (2 : ℝ) ^ α * T ^ α :=
      Real.mul_rpow (by norm_num) (le_of_lt hT_pos)
    calc
      1 + Real.log (2 + T) ≤ 1 + (2 + T) ^ α / α := by linarith
      _ ≤ 1 + (2 * T) ^ α / α := by linarith [div_le_div_of_nonneg_right h2T_le (le_of_lt hα)]
      _ = 1 + ((2 : ℝ) ^ α / α) * T ^ α := by rw [hmul]; ring
      _ ≤ 1 * T ^ α + ((2 : ℝ) ^ α / α) * T ^ α := by linarith
      _ = C₁ * T ^ α := by simp [C₁]; ring
  have hlLog_nn : 0 ≤ lLog T := by
    unfold lLog
    have : 0 ≤ Real.log (2 + T) := Real.log_nonneg (by linarith)
    linarith
  calc
    lLog T ^ ((5 : ℝ) / 2) ≤ (C₁ * T ^ α) ^ ((5 : ℝ) / 2) :=
      Real.rpow_le_rpow hlLog_nn hlLog (by norm_num)
    _ = C₁ ^ ((5 : ℝ) / 2) * (T ^ α) ^ ((5 : ℝ) / 2) :=
      Real.mul_rpow (le_of_lt hC₁) (by positivity)
    _ = C₁ ^ ((5 : ℝ) / 2) * T ^ ε := by
      congr 1
      rw [← Real.rpow_mul (le_of_lt hT_pos)]
      congr 1
      simp only [α]
      ring

/-! ### 8. Main Theorem: Lemma 5.4 (`lem_5_4_avg_proj_mult_3d`) -/

set_option maxHeartbeats 800000 in
/-- **Lemma 5.4 (`lem:d3-mult`)**: Average projection multiplicity bound in `d = 3`,
deduced from `IteratedRSj0Prop 3` (Lemma 3.2 at `j = 0`, which uses `(LS)` only). -/
theorem lem_5_4_avg_proj_mult_3d
    (hRS0 : IteratedRSj0Prop 3) :
    AvgProjMult3D := by
  intro C C' ε hC hCC' hε
  -- Extract uniform constants from `hRS0` at `(1/8, 1/2, 1)`, `phiHatHigh`, `phiLow`, and `lLog`.
  obtain ⟨M, C_RS, hC_RS_pos, hRS_bound⟩ :=
    hRS0 (1 / 8) (1 / 2) 1 (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨K_M, hK_M_pos, hK_M_bound⟩ := exists_uniform_C_M_phiHatHigh M
  obtain ⟨C_low, hC_low_pos, hC_low_bound⟩ := exists_uniform_L32_phiLow
  obtain ⟨C_log, hC_log_pos, hC_log_bound⟩ := lLog_rpow_le_C_mul_rpow hε
  let μ : Measure (Metric.sphere (0 : Space 3) 1) := (volume : Measure (Space 3)).toSphere
  have hμ_fin : μ Set.univ < ⊤ := measure_lt_top μ Set.univ
  let S_vol : ℝ := (μ Set.univ).toReal ^ ((2 : ℝ) / 3)
  have hS_vol_nn : 0 ≤ S_vol := by positivity
  -- Constant for `lLog (2 * C * T) ≤ C_lC * lLog T`
  let C_lC : ℝ := 1 + Real.log (2 * C)
  have hC_lC_pos : 0 < C_lC := by
    have : 0 ≤ Real.log (2 * C) := Real.log_nonneg (by linarith)
    linarith
  -- Master constant for the `L^{3/2}` norm of `g_h`:
  let C_high : ℝ := 3 * C_RS * K_M * C_lC ^ ((2 : ℝ) / 3) * (2 * C) ^ ((1 : ℝ) / 3)
  let C_low_tot : ℝ := S_vol * C_low * (C ^ 2) ^ ((1 : ℝ) / 3)
  let C_tot : ℝ := C_high + C_low_tot
  have hC_high_pos : 0 < C_high := by positivity
  have hC_tot_pos : 0 < C_tot := by linarith [show 0 ≤ C_low_tot by positivity]
  let C_mult : ℝ := (C_tot ^ ((3 : ℝ) / 2) / 2) * C_log
  refine ⟨C_mult, by positivity, ?_⟩
  intro T D h X hT hD hh1 hhT hXball hFrost
  -- Handle `X = ∅` immediately so we can work cleanly
  by_cases hXempty : X = ∅
  · subst hXempty
    simp only [Finset.sum_empty, integral_zero, Finset.card_empty, Nat.cast_zero, mul_zero,
      zero_mul, le_refl]
  have hN_pos : (0 : ℝ) < (X.card : ℝ) := Nat.cast_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hXempty).card_pos
  have hT_pos : 0 < T := by linarith
  have hh_pos : 0 < h := by linarith
  have hD_pos : 0 < D := by linarith
  -- Choose minimal `l₀ : ℕ` with `T ≤ 2 ^ l₀ * h`
  have hex_l0 : ∃ n : ℕ, T ≤ (2 : ℝ) ^ n * h := by
    obtain ⟨n, hn⟩ := exists_nat_gt T
    refine ⟨n, ?_⟩
    have hpow : (n : ℝ) ≤ (2 : ℝ) ^ n := by
      have : n ≤ 2 ^ n := Nat.le_of_lt Nat.lt_two_pow_self
      exact_mod_cast this
    nlinarith
  let l₀ : ℕ := Nat.find hex_l0
  have hl0_ge : T ≤ (2 : ℝ) ^ l₀ * h := Nat.find_spec hex_l0
  have hl_lt : ∀ l < l₀, (2 : ℝ) ^ l * h < T := fun l hl => not_le.mp (Nat.find_min hex_l0 hl)
  have hl0_le : (2 : ℝ) ^ l₀ * h ≤ 2 * T := by
    by_cases h0 : l₀ = 0
    · simp only [h0, pow_zero, one_mul]; linarith
    · have hprev : (2 : ℝ) ^ (l₀ - 1) * h < T := hl_lt (l₀ - 1) (Nat.sub_lt (Nat.pos_of_ne_zero h0) zero_lt_one)
      have hpow : (2 : ℝ) ^ l₀ = 2 * (2 : ℝ) ^ (l₀ - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr h0), pow_succ]
        ring
      nlinarith
  have hl0_card_le : (l₀ : ℝ) ≤ 3 * lLog T := by
    have hpow_le : (2 : ℝ) ^ l₀ ≤ 2 * T := by nlinarith
    have hlog_le : (l₀ : ℝ) * Real.log 2 ≤ Real.log (2 * T) := by
      rw [← Real.log_pow]
      exact Real.log_le_log (by positivity) hpow_le
    have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by
      rw [Real.lt_log_iff_exp_lt (by norm_num)]
      have hneg := Real.add_one_lt_exp (by norm_num : (-1 / 2 : ℝ) ≠ 0)
      have hinv : Real.exp (-1 / 2 : ℝ) = (Real.exp (1 / 2 : ℝ))⁻¹ := by
        rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Real.exp_neg]
      rw [hinv] at hneg
      have hpos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
      have h1 : (1 / 2 : ℝ) < (Real.exp (1 / 2 : ℝ))⁻¹ := by linarith
      have h2 := mul_lt_mul_of_pos_right h1 hpos
      rw [inv_mul_cancel₀ (ne_of_gt hpos)] at h2
      linarith
    have hlog2T : Real.log (2 * T) ≤ Real.log 2 + Real.log (2 + T) := by
      rw [Real.log_mul (by norm_num) (ne_of_gt hT_pos)]
      linarith [Real.log_le_log hT_pos (by linarith : T ≤ 2 + T)]
    have hlog2_lt1 : Real.log 2 < 1 := by
      rw [Real.log_lt_iff_lt_exp (by norm_num)]
      have h := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)
      linarith
    unfold lLog
    have hlog_nn : 0 ≤ Real.log (2 + T) := Real.log_nonneg (by linarith)
    nlinarith
  -- Step A: Lower bound `2 * h * ∫ ω, ∑ Q ∈ X, √(m_h(Q, ω)) ≤ ‖g_h‖_{L^{3/2}}^{3/2}`
  let g_h : Metric.sphere (0 : Space 3) 1 × ℝ → ℂ :=
    fun z => ∑ Q ∈ X, psiSchwartz ((z.2 - piProj (z.1 : Space 3) Q) / h)
  let g_r : Metric.sphere (0 : Space 3) 1 × ℝ → ℝ :=
    fun z => ∑ Q ∈ X, psiReal ((z.2 - piProj (z.1 : Space 3) Q) / h)
  have hg_h_eq : ∀ z, g_h z = (g_r z : ℂ) := by
    intro z
    simp only [g_h, g_r, psiSchwartz_apply, Complex.ofReal_sum]
  have hg_r_nn : ∀ z, 0 ≤ g_r z := fun z => Finset.sum_nonneg fun Q _ => psiReal_nonneg _
  have hg_h_norm : ∀ z, ‖g_h z‖ = g_r z := by
    intro z
    rw [hg_h_eq z, Complex.norm_real, Real.norm_of_nonneg (hg_r_nn z)]
  have hg_h_cont : Continuous g_h := by
    refine continuous_finset_sum_m3 X fun Q _ => ?_
    have hpi : Continuous (fun u : Metric.sphere (0 : Space 3) 1 => piProj (u : Space 3) Q) :=
      continuous_const.add (continuous_const.inner continuous_subtypeVal)
    exact psiSchwartz.continuous.comp ((continuous_snd.sub (hpi.comp continuous_fst)).div_const h)
  have hlower_pt : ∀ (u : Metric.sphere (0 : Space 3) 1) (t : ℝ),
      (∑ Q ∈ X, (Icc (piProj (u : Space 3) Q - h) (piProj (u : Space 3) Q + h)).indicator
          (fun _ => Real.sqrt (projMult X h Q (u : Space 3) : ℝ)) t) ≤
        (g_r (u, t)) ^ ((3 : ℝ) / 2) := by
    intro u t
    have h1 : ∀ Q ∈ X,
        (Icc (piProj (u : Space 3) Q - h) (piProj (u : Space 3) Q + h)).indicator
          (fun _ => Real.sqrt (projMult X h Q (u : Space 3) : ℝ)) t ≤
        Real.sqrt (g_r (u, t)) *
          (Icc (piProj (u : Space 3) Q - h) (piProj (u : Space 3) Q + h)).indicator (fun _ => (1 : ℝ)) t := by
      intro Q hQ
      by_cases ht : t ∈ Icc (piProj (u : Space 3) Q - h) (piProj (u : Space 3) Q + h)
      · rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht, mul_one]
        refine Real.sqrt_le_sqrt ?_
        have habs_tQ : |t - piProj (u : Space 3) Q| ≤ h :=
          abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
        have hmult_le : (projMult X h Q (u : Space 3) : ℝ) ≤ g_r (u, t) := by
          unfold projMult g_r
          rw [Finset.card_eq_sum_ones, Nat.cast_sum]
          simp only [Nat.cast_one]
          have hsub : X.filter (fun Q' => |piProj (u : Space 3) (Q' - Q)| ≤ h) ⊆ X :=
            Finset.filter_subset _ _
          calc
            (∑ Q' ∈ X.filter (fun Q' => |piProj (u : Space 3) (Q' - Q)| ≤ h), (1 : ℝ))
                ≤ ∑ Q' ∈ X.filter (fun Q' => |piProj (u : Space 3) (Q' - Q)| ≤ h),
                    psiReal ((t - piProj (u : Space 3) Q') / h) := by
              refine Finset.sum_le_sum fun Q' hQ' => ?_
              have hdiff : |piProj (u : Space 3) Q' - piProj (u : Space 3) Q| ≤ h := by
                simpa [piProj_sub_m3] using (Finset.mem_filter.mp hQ').2
              have htri : |t - piProj (u : Space 3) Q'| ≤ 2 * h := by
                calc
                  |t - piProj (u : Space 3) Q'|
                      = |(t - piProj (u : Space 3) Q) - (piProj (u : Space 3) Q' - piProj (u : Space 3) Q)| := by ring_nf
                  _ ≤ |t - piProj (u : Space 3) Q| + |piProj (u : Space 3) Q' - piProj (u : Space 3) Q| :=
                      abs_sub _ _
                  _ ≤ h + h := add_le_add habs_tQ hdiff
                  _ = 2 * h := by ring
              refine psiReal_ge_one ?_
              rw [abs_div, abs_of_pos hh_pos, div_le_iff₀ hh_pos]
              exact htri
            _ ≤ ∑ Q' ∈ X, psiReal ((t - piProj (u : Space 3) Q') / h) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => psiReal_nonneg _
        exact hmult_le
      · rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem ht, mul_zero]
    have h2 : (∑ Q ∈ X, (Icc (piProj (u : Space 3) Q - h) (piProj (u : Space 3) Q + h)).indicator
        (fun _ => (1 : ℝ)) t) ≤ g_r (u, t) := by
      refine Finset.sum_le_sum fun Q _ => ?_
      by_cases ht : t ∈ Icc (piProj (u : Space 3) Q - h) (piProj (u : Space 3) Q + h)
      · rw [Set.indicator_of_mem ht]
        refine psiReal_ge_one ?_
        have habs_tQ : |t - piProj (u : Space 3) Q| ≤ h :=
          abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
        rw [abs_div, abs_of_pos hh_pos, div_le_iff₀ hh_pos]
        linarith
      · rw [Set.indicator_of_notMem ht]
        exact psiReal_nonneg _
    calc
      (∑ Q ∈ X, (Icc (piProj (u : Space 3) Q - h) (piProj (u : Space 3) Q + h)).indicator
          (fun _ => Real.sqrt (projMult X h Q (u : Space 3) : ℝ)) t)
          ≤ ∑ Q ∈ X, Real.sqrt (g_r (u, t)) *
              (Icc (piProj (u : Space 3) Q - h) (piProj (u : Space 3) Q + h)).indicator (fun _ => (1 : ℝ)) t :=
            Finset.sum_le_sum h1
      _ = Real.sqrt (g_r (u, t)) *
            ∑ Q ∈ X, (Icc (piProj (u : Space 3) Q - h) (piProj (u : Space 3) Q + h)).indicator (fun _ => (1 : ℝ)) t := by
          rw [Finset.mul_sum]
      _ ≤ Real.sqrt (g_r (u, t)) * g_r (u, t) :=
          mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _)
      _ = (g_r (u, t)) ^ ((3 : ℝ) / 2) := by
          rw [Real.sqrt_eq_rpow]
          have hnn := hg_r_nn (u, t)
          conv_lhs => arg 2; rw [show g_r (u, t) = g_r (u, t) ^ (1 : ℝ) from (Real.rpow_one _).symm]
          rw [← Real.rpow_add' hnn (by norm_num)]
          norm_num
  have hlower_slice : ∀ u : Metric.sphere (0 : Space 3) 1,
      ENNReal.ofReal (2 * h * ∑ Q ∈ X, Real.sqrt (projMult X h Q (u : Space 3) : ℝ)) ≤
        ∫⁻ t : ℝ, ‖g_h (u, t)‖ₑ ^ ((3 : ℝ) / 2) ∂volume := by
    intro u
    have hint_lhs : ∀ Q ∈ X, Integrable
        ((Icc (piProj (u : Space 3) Q - h) (piProj (u : Space 3) Q + h)).indicator
          (fun _ => Real.sqrt (projMult X h Q (u : Space 3) : ℝ))) volume := by
      intro Q _
      exact (integrableOn_const (by simp)).integrable_indicator measurableSet_Icc
    have hsum_int : ∫ t : ℝ, (∑ Q ∈ X,
        (Icc (piProj (u : Space 3) Q - h) (piProj (u : Space 3) Q + h)).indicator
          (fun _ => Real.sqrt (projMult X h Q (u : Space 3) : ℝ)) t) =
        2 * h * ∑ Q ∈ X, Real.sqrt (projMult X h Q (u : Space 3) : ℝ) := by
      rw [integral_finset_sum_m3 X hint_lhs, Finset.mul_sum]
      refine Finset.sum_congr rfl fun Q _ => ?_
      rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
        Real.volume_real_Icc_of_le (by linarith)]
      ring
    rw [← hsum_int, ofReal_integral_eq_lintegral_ofReal (integrable_finset_sum_m3 X hint_lhs)
      (Eventually.of_forall fun t => Finset.sum_nonneg fun Q _ =>
        Set.indicator_nonneg (fun _ _ => Real.sqrt_nonneg _) _)]
    refine lintegral_mono fun t => ?_
    rw [← ofReal_norm_eq_eNorm_m3, hg_h_norm,
      ENNReal.ofReal_rpow_of_nonneg (hg_r_nn (u, t)) (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (hlower_pt u t)
  have hmeas_mult : ∀ Q ∈ X, Measurable (fun u : Metric.sphere (0 : Space 3) 1 =>
      Real.sqrt (projMult X h Q (u : Space 3) : ℝ)) := by
    intro Q _
    refine Real.continuous_sqrt.measurable.comp ?_
    have heq : (fun u : Metric.sphere (0 : Space 3) 1 => (projMult X h Q (u : Space 3) : ℝ)) =
        fun u : Metric.sphere (0 : Space 3) 1 =>
          ∑ Q' ∈ X, (if |piProj (u : Space 3) (Q' - Q)| ≤ h then (1 : ℝ) else 0) := by
      ext u
      unfold projMult
      rw [← Finset.sum_boole]
    rw [heq]
    refine Finset.measurable_sum X fun Q' _ => ?_
    have hcont : Continuous (fun u : Metric.sphere (0 : Space 3) 1 => |piProj (u : Space 3) (Q' - Q)|) :=
      (continuous_const.add (continuous_const.inner continuous_subtypeVal)).abs
    exact Measurable.ite (isClosed_le hcont continuous_const).measurableSet
      measurable_const measurable_const
  have hint_mult : Integrable (fun u : Metric.sphere (0 : Space 3) 1 =>
      ∑ Q ∈ X, Real.sqrt (projMult X h Q (u : Space 3) : ℝ)) μ := by
    have hmeas : Measurable (fun u : Metric.sphere (0 : Space 3) 1 =>
        ∑ Q ∈ X, Real.sqrt (projMult X h Q (u : Space 3) : ℝ)) :=
      Finset.measurable_sum X hmeas_mult
    refine Integrable.of_bound hmeas.aestronglyMeasurable ((X.card : ℝ) * Real.sqrt (X.card : ℝ)) ?_
    refine Eventually.of_forall fun u => ?_
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun Q _ => Real.sqrt_nonneg _)]
    calc
      ∑ Q ∈ X, Real.sqrt (projMult X h Q (u : Space 3) : ℝ)
          ≤ ∑ _Q ∈ X, Real.sqrt (X.card : ℝ) := by
        refine Finset.sum_le_sum fun Q _ => Real.sqrt_le_sqrt ?_
        exact_mod_cast Finset.card_filter_le X _
      _ = (X.card : ℝ) * Real.sqrt (X.card : ℝ) := by simp
  have hlower_global :
      ENNReal.ofReal (2 * h * ∫ u : Metric.sphere (0 : Space 3) 1,
          (∑ Q ∈ X, Real.sqrt (projMult X h Q (u : Space 3) : ℝ)) ∂μ) ≤
        (eLpNorm g_h (ENNReal.ofReal ((3 : ℝ) / 2)) (μ.prod volume)) ^ ((3 : ℝ) / 2) := by
    have hp0 : ENNReal.ofReal ((3 : ℝ) / 2) ≠ 0 := by simp [ENNReal.ofReal_eq_zero]
    have hptop : ENNReal.ofReal ((3 : ℝ) / 2) ≠ ⊤ := ENNReal.ofReal_ne_top
    have hp_toReal : (ENNReal.ofReal ((3 : ℝ) / 2)).toReal = (3 : ℝ) / 2 :=
      ENNReal.toReal_ofReal (by norm_num)
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop hg_h_cont.aestronglyMeasurable, hp_toReal,
      ← ENNReal.rpow_mul, show (1 : ℝ) / ((3 : ℝ) / 2) * ((3 : ℝ) / 2) = 1 by norm_num,
      ENNReal.rpow_one, lintegral_prod _ (hg_h_cont.aestronglyMeasurable.eNorm.pow_const _)]
    rw [← integral_const_mul,
      ofReal_integral_eq_lintegral_ofReal (hint_mult.const_mul _)
        (Eventually.of_forall fun u => mul_nonneg (by positivity)
          (Finset.sum_nonneg fun Q _ => Real.sqrt_nonneg _))]
    exact lintegral_mono hlower_slice
  -- Step B: Decompose `g_h = ∑ l ∈ range l₀, g_{h,l} + g_{h,low}` via `psiSchwartz_telescoping`
  let g_high : ℕ → Metric.sphere (0 : Space 3) 1 × ℝ → ℂ := fun l z =>
    (((2 : ℝ) ^ l)⁻¹ : ℂ) * ∑ Q ∈ X, phiHigh l ((z.2 - piProj (z.1 : Space 3) Q) / ((2 : ℝ) ^ l * h))
  let g_low : Metric.sphere (0 : Space 3) 1 × ℝ → ℂ := fun z =>
    (((2 : ℝ) ^ l₀)⁻¹ : ℂ) * ∑ Q ∈ X, phiLow l₀ ((z.2 - piProj (z.1 : Space 3) Q) / ((2 : ℝ) ^ l₀ * h))
  have hg_decomp : g_h = fun z => (∑ l ∈ Finset.range l₀, g_high l z) + g_low z := by
    ext z
    simp only [g_h, g_high, g_low]
    have htele : ∀ Q ∈ X,
        psiSchwartz ((z.2 - piProj (z.1 : Space 3) Q) / h) =
          (∑ l ∈ Finset.range l₀,
            (((2 : ℝ) ^ l)⁻¹ : ℂ) * phiHigh l ((z.2 - piProj (z.1 : Space 3) Q) / ((2 : ℝ) ^ l * h))) +
          (((2 : ℝ) ^ l₀)⁻¹ : ℂ) * phiLow l₀ ((z.2 - piProj (z.1 : Space 3) Q) / ((2 : ℝ) ^ l₀ * h)) := by
      intro Q _
      have h1 := psiSchwartz_telescoping l₀ ((z.2 - piProj (z.1 : Space 3) Q) / h)
      have hdiv : ∀ l : ℕ, ((2 : ℝ) ^ l)⁻¹ * ((z.2 - piProj (z.1 : Space 3) Q) / h) =
          (z.2 - piProj (z.1 : Space 3) Q) / ((2 : ℝ) ^ l * h) := fun l => by
        rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring
      simpa [hdiv] using h1
    rw [Finset.sum_congr rfl htele, Finset.sum_add_distrib, Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
  have hcont_g_high : ∀ l : ℕ, Continuous (g_high l) := by
    intro l
    refine continuous_const.mul (continuous_finset_sum_m3 X fun Q _ => ?_)
    have hpi : Continuous (fun u : Metric.sphere (0 : Space 3) 1 => piProj (u : Space 3) Q) :=
      continuous_const.add (continuous_const.inner continuous_subtypeVal)
    exact (phiHigh l).continuous.comp ((continuous_snd.sub (hpi.comp continuous_fst)).div_const _)
  have hcont_g_low : Continuous g_low := by
    refine continuous_const.mul (continuous_finset_sum_m3 X fun Q _ => ?_)
    have hpi : Continuous (fun u : Metric.sphere (0 : Space 3) 1 => piProj (u : Space 3) Q) :=
      continuous_const.add (continuous_const.inner continuous_subtypeVal)
    exact (phiLow l₀).continuous.comp ((continuous_snd.sub (hpi.comp continuous_fst)).div_const _)
  -- Step C: Bound each dyadic high piece `g_high l` (`l < l₀`)
  have hhigh_bound : ∀ l ∈ Finset.range l₀,
      eLpNorm (g_high l) (ENNReal.ofReal ((3 : ℝ) / 2)) (μ.prod volume) ≤
        ENNReal.ofReal ((C_high / 3) * lLog T ^ ((2 : ℝ) / 3) * h *
          D ^ ((1 : ℝ) / 3) * (X.card : ℝ) ^ ((2 : ℝ) / 3)) := by
    intro l hl
    have hl_lt' : l < l₀ := Finset.mem_range.mp hl
    let h_l : ℝ := (2 : ℝ) ^ l * h
    have hh_l_ge1 : 1 ≤ h_l := by
      have : (1 : ℝ) ≤ (2 : ℝ) ^ l := one_le_pow₀ (by norm_num)
      nlinarith
    have hh_l_pos : 0 < h_l := by linarith
    have hh_l_le : h_l ≤ C' * T := by
      have hltT : h_l < T := hl_lt l hl_lt'
      have hCT : T ≤ C' * T := by nlinarith
      linarith
    -- Greedy coloring into `K = ⌊C * D * h_l⌋ + 1` color classes
    let K : ℕ := Nat.floor (C * D * h_l) + 1
    obtain ⟨col, hcol_lt, hcol_sep⟩ := exists_greedy_coloring hh_l_ge1 hh_l_le X hFrost
    have hK_le : (K : ℝ) ≤ 2 * C * D * h_l := by
      have h1 : (Nat.floor (C * D * h_l) : ℝ) ≤ C * D * h_l := Nat.floor_le (by positivity)
      have h2 : (1 : ℝ) ≤ C * D * h_l := by
        have hCD : 1 ≤ C * D := by nlinarith
        nlinarith
      have hK_cast : (K : ℝ) = (Nat.floor (C * D * h_l) : ℝ) + 1 := by simp [K]
      linarith
    -- Split `g_high l` by color class `k ∈ range K`
    let classFn : ℕ → Metric.sphere (0 : Space 3) 1 × ℝ → ℂ := fun k z =>
      ∑ Q ∈ X.filter (fun P => col P = k), phiHigh l ((z.2 - piProj (z.1 : Space 3) Q) / h_l)
    have hsplit : g_high l = fun z => (((2 : ℝ) ^ l)⁻¹ : ℂ) • ∑ k ∈ Finset.range K, classFn k z := by
      ext z
      simp only [g_high, classFn, h_l, smul_eq_mul]
      congr 1
      have hpart := Finset.sum_fiberwise_of_maps_to (s := X) (t := Finset.range K) (g := col)
        (fun Q hQ => Finset.mem_range.mpr (hcol_lt Q hQ))
        (fun Q => phiHigh l ((z.2 - piProj (z.1 : Space 3) Q) / ((2 : ℝ) ^ l * h)))
      exact hpart.symm
    have hcont_class : ∀ k : ℕ, Continuous (classFn k) := by
      intro k
      refine continuous_finset_sum_m3 _ fun Q _ => ?_
      have hpi : Continuous (fun u : Metric.sphere (0 : Space 3) 1 => piProj (u : Space 3) Q) :=
        continuous_const.add (continuous_const.inner continuous_subtypeVal)
      exact (phiHigh l).continuous.comp ((continuous_snd.sub (hpi.comp continuous_fst)).div_const h_l)
    -- Bound each color class `k` via scaling + `hRS_bound`
    have hclass_bound : ∀ k ∈ Finset.range K,
        eLpNorm (classFn k) (ENNReal.ofReal ((3 : ℝ) / 2)) (μ.prod volume) ≤
          ENNReal.ofReal (h_l ^ ((2 : ℝ) / 3) * C_RS * K_M * (C_lC * lLog T) ^ ((2 : ℝ) / 3) *
            ((X.filter (fun P => col P = k)).card : ℝ) ^ ((2 : ℝ) / 3)) := by
      intro k _
      let X_k : Finset (Param 3) := X.filter (fun P => col P = k)
      let scaleMap : Param 3 → Param 3 := fun Q => (h_l⁻¹ • Q.1, h_l⁻¹ * Q.2)
      have hscale_inj : Function.Injective scaleMap := by
        intro P₁ P₂ heq
        have h1 : h_l⁻¹ • P₁.1 = h_l⁻¹ • P₂.1 := congrArg Prod.fst heq
        have h2 : h_l⁻¹ * P₁.2 = h_l⁻¹ * P₂.2 := congrArg Prod.snd heq
        have hinv_ne : h_l⁻¹ ≠ 0 := inv_ne_zero (ne_of_gt hh_l_pos)
        exact Prod.ext (smul_right_injective _ hinv_ne h1) (mul_left_cancel₀ hinv_ne h2)
      let Pset_k : Finset (Param 3) := X_k.image scaleMap
      have hPset_card : Pset_k.card = X_k.card := Finset.card_image_of_injective X_k hscale_inj
      have hPset_sep : IsParamSeparated 1 Pset_k := by
        intro P₁ hP₁ P₂ hP₂ hne
        obtain ⟨Q₁, hQ₁, rfl⟩ := Finset.mem_image.mp hP₁
        obtain ⟨Q₂, hQ₂, rfl⟩ := Finset.mem_image.mp hP₂
        have hQne : Q₁ ≠ Q₂ := fun h => hne (congrArg scaleMap h)
        have hsep := hcol_sep Q₁ (Finset.mem_filter.mp hQ₁).1 Q₂ (Finset.mem_filter.mp hQ₂).1
          hQne ((Finset.mem_filter.mp hQ₁).2.trans (Finset.mem_filter.mp hQ₂).2.symm)
        have hdiff : scaleMap Q₁ - scaleMap Q₂ = (h_l⁻¹ • (Q₁ - Q₂).1, h_l⁻¹ * (Q₁ - Q₂).2) := by
          ext <;> simp [scaleMap, smul_sub, mul_sub]
        rw [hdiff, euclidParamNorm_smul_m3 (by positivity)]
        calc
          (1 : ℝ) = h_l⁻¹ * h_l := (inv_mul_cancel₀ (ne_of_gt hh_l_pos)).symm
          _ ≤ h_l⁻¹ * euclidParamNorm (Q₁ - Q₂) :=
            mul_le_mul_of_nonneg_left hsep (by positivity)
      let Z : ℝ := max 2 (2 * C * T / h_l)
      have hZ_ge2 : 2 ≤ Z := le_max_left _ _
      have hZ_le : Z ≤ 2 * C * T := by
        refine max_le (by nlinarith) ?_
        exact div_le_self (by positivity) hh_l_ge1
      have hPset_ball : ∀ P ∈ Pset_k, P ∈ paramBall 0 Z := by
        intro P hP
        obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp hP
        have hQb : euclidParamNorm (Q - 0) < C * T := hXball Q (Finset.mem_filter.mp hQ).1
        simp only [sub_zero] at hQb
        change euclidParamNorm (scaleMap Q - 0) < Z
        rw [sub_zero, euclidParamNorm_smul_m3 (by positivity)]
        have hlt : h_l⁻¹ * euclidParamNorm Q < C * T / h_l := by
          rw [div_eq_inv_mul]
          exact mul_lt_mul_of_pos_left hQb (by positivity)
        have hlt2 : C * T / h_l < 2 * C * T / h_l :=
          div_lt_div_of_pos_right (by nlinarith) hh_l_pos
        exact lt_of_lt_of_le (lt_trans hlt hlt2) (le_max_right _ _)
      -- Rewrite `classFn k` as scaled `F_k (z.1, z.2 / h_l)`
      let F_k : Metric.sphere (0 : Space 3) 1 × ℝ → ℂ := fun z =>
        ∑ P ∈ Pset_k, ((K_M : ℂ)) * (((K_M⁻¹ : ℂ) • phiHigh l) (z.2 - piProj (z.1 : Space 3) P))
      have hclass_eq : classFn k = fun z => F_k (z.1, z.2 / h_l) := by
        ext z
        simp only [classFn, F_k, Pset_k]
        rw [Finset.sum_image (fun x _ y _ h => hscale_inj h)]
        refine Finset.sum_congr rfl fun Q _ => ?_
        simp only [SchwartzMap.smul_apply, smul_eq_mul]
        have hK_cancel : (K_M : ℂ) * ((K_M⁻¹ : ℂ) * phiHigh l (z.2 / h_l - piProj (z.1 : Space 3) (scaleMap Q))) =
            phiHigh l (z.2 / h_l - piProj (z.1 : Space 3) (scaleMap Q)) := by
          rw [← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (ne_of_gt hK_M_pos)), one_mul]
        rw [hK_cancel]
        congr 1
        simp only [scaleMap, piProj_smul_m3]
        field_simp [ne_of_gt hh_l_pos]
      have hF_k_cont : Continuous F_k := by
        refine continuous_finset_sum_m3 Pset_k fun P _ => continuous_const.mul ?_
        have hpi : Continuous (fun u : Metric.sphere (0 : Space 3) 1 => piProj (u : Space 3) P) :=
          continuous_const.add (continuous_const.inner continuous_subtypeVal)
        exact ((K_M⁻¹ : ℂ) • phiHigh l).continuous.comp (continuous_snd.sub (hpi.comp continuous_fst))
      rw [hclass_eq, eLpNorm_scale_snd hh_l_pos F_k hF_k_cont.aestronglyMeasurable]
      -- Apply `hRS_bound` to `phiTilde := K_M⁻¹ • phiHigh l`
      let phiTilde : 𝓢(ℝ, ℂ) := (K_M⁻¹ : ℂ) • phiHigh l
      have hphiTilde_fourier : ∀ r : ℝ, (∫ t : ℝ, phiTilde t * ePhase (-(t * r))) =
          (K_M⁻¹ : ℂ) * (∫ t : ℝ, phiHigh l t * ePhase (-(t * r))) := by
        intro r
        simp only [phiTilde, smul_apply, smul_eq_mul, mul_assoc, integral_const_mul]
      have hphiTilde_supp : ∀ ρ : ℝ, (∫ t : ℝ, phiTilde t * ePhase (-(t * ρ))) ≠ 0 →
          (1 / 8 : ℝ) ≤ |ρ| ∧ |ρ| ≤ 1 / 2 := by
        intro ρ hρ
        rw [hphiTilde_fourier] at hρ
        exact phiHatHigh_support_bounds l (right_ne_zero_of_mul hρ)
      have hphiTilde_CM : ∀ j ≤ M, ∀ ρ : ℝ,
          ‖iteratedDeriv j (fun r => ∫ t : ℝ, phiTilde t * ePhase (-(t * r))) ρ‖ ≤ 1 := by
        intro j hj ρ
        have heq_f : (fun r => ∫ t : ℝ, phiTilde t * ePhase (-(t * r))) =
            fun r => (K_M⁻¹ : ℂ) * (∫ t : ℝ, phiHigh l t * ePhase (-(t * r))) :=
          funext hphiTilde_fourier
        rw [heq_f, iteratedDeriv_const_mul_field, norm_mul, norm_inv, Complex.norm_real,
          Real.norm_of_nonneg (le_of_lt hK_M_pos)]
        calc
          K_M⁻¹ * ‖iteratedDeriv j (fun r => ∫ t : ℝ, phiHigh l t * ePhase (-(t * r))) ρ‖
              ≤ K_M⁻¹ * K_M := mul_le_mul_of_nonneg_left (hK_M_bound l j hj ρ) (by positivity)
          _ = 1 := inv_mul_cancel₀ (ne_of_gt hK_M_pos)
      have hRS_app := hRS_bound phiTilde hphiTilde_supp hphiTilde_CM Z 0 Pset_k (fun _ => (K_M : ℂ)) hZ_ge2 hPset_sep hPset_ball
      rw [pCrit_three, qCrit_three] at hRS_app
      have hsum_a : (∑ _P ∈ Pset_k, ‖(K_M : ℂ)‖ ^ ((3 : ℝ) / 2)) ^ (1 / ((3 : ℝ) / 2)) =
          K_M * (X_k.card : ℝ) ^ ((2 : ℝ) / 3) := by
        rw [Finset.sum_const, nsmul_eq_mul, Complex.norm_real,
          Real.norm_of_nonneg (le_of_lt hK_M_pos), hPset_card,
          show (1 : ℝ) / ((3 : ℝ) / 2) = (2 : ℝ) / 3 by norm_num,
          Real.mul_rpow (Nat.cast_nonneg _) (by positivity),
          ← Real.rpow_mul (le_of_lt hK_M_pos)]
        norm_num
        ring
      rw [hsum_a] at hRS_app
      have hlLogZ_le : lLog Z ≤ C_lC * lLog T := by
        have h1 : lLog Z ≤ lLog (2 * C * T) := by
          unfold lLog
          have hlog_mono : Real.log (2 + Z) ≤ Real.log (2 + 2 * C * T) :=
            Real.log_le_log (by linarith [hZ_ge2]) (by linarith [hZ_le])
          linarith
        have h2 : lLog (2 * C * T) ≤ C_lC * lLog T := by
          unfold lLog
          have hlog_sub : Real.log (2 + 2 * C * T) ≤ Real.log (2 * C) + Real.log (2 + T) := by
            rw [← Real.log_mul (by positivity) (by linarith)]
            exact Real.log_le_log (by positivity) (by nlinarith)
          have hlog_nn : 0 ≤ Real.log (2 + T) := Real.log_nonneg (by linarith)
          have hlog2C_nn : 0 ≤ Real.log (2 * C) := Real.log_nonneg (by linarith)
          simp only [C_lC]
          nlinarith
        exact le_trans h1 h2
      have hlLogZ_nn : 0 ≤ lLog Z := by
        unfold lLog
        linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ 2 + Z)]
      calc
        ENNReal.ofReal (h_l ^ ((2 : ℝ) / 3)) *
            eLpNorm F_k (ENNReal.ofReal ((3 : ℝ) / 2)) (μ.prod volume)
            ≤ ENNReal.ofReal (h_l ^ ((2 : ℝ) / 3)) *
              ENNReal.ofReal (C_RS * lLog Z ^ ((2 : ℝ) / 3) * (K_M * (X_k.card : ℝ) ^ ((2 : ℝ) / 3))) := by
              gcongr
        _ = ENNReal.ofReal (h_l ^ ((2 : ℝ) / 3) *
              (C_RS * lLog Z ^ ((2 : ℝ) / 3) * (K_M * (X_k.card : ℝ) ^ ((2 : ℝ) / 3)))) := by
            rw [← ENNReal.ofReal_mul (by positivity)]
        _ ≤ ENNReal.ofReal (h_l ^ ((2 : ℝ) / 3) * C_RS * K_M * (C_lC * lLog T) ^ ((2 : ℝ) / 3) *
              (X_k.card : ℝ) ^ ((2 : ℝ) / 3)) := by
            refine ENNReal.ofReal_le_ofReal ?_
            have hrpow : lLog Z ^ ((2 : ℝ) / 3) ≤ (C_lC * lLog T) ^ ((2 : ℝ) / 3) :=
              Real.rpow_le_rpow hlLogZ_nn hlLogZ_le (by norm_num)
            have hfact : h_l ^ ((2 : ℝ) / 3) * C_RS * K_M * (X_k.card : ℝ) ^ ((2 : ℝ) / 3) ≥ 0 := by
              positivity
            nlinarith
    -- Combine color classes by triangle inequality + finite Hölder
    have hsplit_pi : g_high l = (((2 : ℝ) ^ l)⁻¹ : ℂ) • (∑ k ∈ Finset.range K, classFn k) := by
      ext z
      rw [hsplit]
      simp [Pi.smul_apply, Finset.sum_apply]
    rw [hsplit_pi, eLpNorm_const_smul]
    have hsum_le : eLpNorm (∑ k ∈ Finset.range K, classFn k)
        (ENNReal.ofReal ((3 : ℝ) / 2)) (μ.prod volume) ≤
        ∑ k ∈ Finset.range K, eLpNorm (classFn k) (ENNReal.ofReal ((3 : ℝ) / 2)) (μ.prod volume) :=
      eLpNorm_sum_le (by
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (by norm_num))
    have hnorm_2l : ‖(((2 : ℝ) ^ l)⁻¹ : ℂ)‖ₑ = ENNReal.ofReal (((2 : ℝ) ^ l)⁻¹) := by
      rw [← ofReal_norm_eq_eNorm_m3]
      simp [norm_inv, norm_pow]
    rw [hnorm_2l]
    have hsum_cards : (∑ k ∈ Finset.range K, ((X.filter (fun P => col P = k)).card : ℝ)) = (X.card : ℝ) := by
      have h := Finset.sum_fiberwise_of_maps_to (s := X) (t := Finset.range K) (g := col)
        (fun Q hQ => Finset.mem_range.mpr (hcol_lt Q hQ)) (fun _ => (1 : ℝ))
      simpa using h
    have hholder := sum_rpow_two_thirds_le (Finset.range K)
      (fun k => ((X.filter (fun P => col P = k)).card : ℝ))
      (fun k _ => Nat.cast_nonneg _)
    rw [Finset.card_range, hsum_cards] at hholder
    have hlLogT_nn : 0 ≤ lLog T := by
      unfold lLog; linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ 2 + T)]
    calc
      ENNReal.ofReal (((2 : ℝ) ^ l)⁻¹) *
          eLpNorm (∑ k ∈ Finset.range K, classFn k)
            (ENNReal.ofReal ((3 : ℝ) / 2)) (μ.prod volume)
          ≤ ENNReal.ofReal (((2 : ℝ) ^ l)⁻¹) *
              ∑ k ∈ Finset.range K, eLpNorm (classFn k) (ENNReal.ofReal ((3 : ℝ) / 2)) (μ.prod volume) :=
            mul_le_mul' le_rfl hsum_le
      _ ≤ ENNReal.ofReal (((2 : ℝ) ^ l)⁻¹) *
            ∑ k ∈ Finset.range K,
              ENNReal.ofReal (h_l ^ ((2 : ℝ) / 3) * C_RS * K_M * (C_lC * lLog T) ^ ((2 : ℝ) / 3) *
                ((X.filter (fun P => col P = k)).card : ℝ) ^ ((2 : ℝ) / 3)) :=
            mul_le_mul' le_rfl (Finset.sum_le_sum hclass_bound)
      _ = ENNReal.ofReal (((2 : ℝ) ^ l)⁻¹ *
            (h_l ^ ((2 : ℝ) / 3) * C_RS * K_M * (C_lC * lLog T) ^ ((2 : ℝ) / 3) *
              ∑ k ∈ Finset.range K, ((X.filter (fun P => col P = k)).card : ℝ) ^ ((2 : ℝ) / 3))) := by
            rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ => by positivity), ← Finset.mul_sum,
              ← ENNReal.ofReal_mul (by positivity)]
      _ ≤ ENNReal.ofReal ((C_high / 3) * lLog T ^ ((2 : ℝ) / 3) * h *
            D ^ ((1 : ℝ) / 3) * (X.card : ℝ) ^ ((2 : ℝ) / 3)) := by
            refine ENNReal.ofReal_le_ofReal ?_
            have hK_rpow : (K : ℝ) ^ ((1 : ℝ) / 3) ≤ (2 * C * D * h_l) ^ ((1 : ℝ) / 3) :=
              Real.rpow_le_rpow (Nat.cast_nonneg _) hK_le (by norm_num)
            have hcancel : ((2 : ℝ) ^ l)⁻¹ * h_l ^ ((2 : ℝ) / 3) * h_l ^ ((1 : ℝ) / 3) = h := by
              rw [mul_assoc, ← Real.rpow_add hh_l_pos, show (2 : ℝ) / 3 + 1 / 3 = 1 by norm_num,
                Real.rpow_one]
              simp only [h_l]
              field_simp [pow_ne_zero l (by norm_num : (2 : ℝ) ≠ 0)]
            have hsplit_K : (2 * C * D * h_l) ^ ((1 : ℝ) / 3) =
                (2 * C) ^ ((1 : ℝ) / 3) * D ^ ((1 : ℝ) / 3) * h_l ^ ((1 : ℝ) / 3) := by
              rw [Real.mul_rpow (by positivity) (le_of_lt hh_l_pos),
                Real.mul_rpow (by positivity) (le_of_lt hD_pos)]
            have hsplit_lC : (C_lC * lLog T) ^ ((2 : ℝ) / 3) =
                C_lC ^ ((2 : ℝ) / 3) * lLog T ^ ((2 : ℝ) / 3) :=
              Real.mul_rpow (le_of_lt hC_lC_pos) hlLogT_nn
            have hstep1 : ((2 : ℝ) ^ l)⁻¹ *
                (h_l ^ ((2 : ℝ) / 3) * C_RS * K_M * (C_lC * lLog T) ^ ((2 : ℝ) / 3) *
                  ∑ k ∈ Finset.range K, ((X.filter (fun P => col P = k)).card : ℝ) ^ ((2 : ℝ) / 3)) ≤
                ((2 : ℝ) ^ l)⁻¹ *
                (h_l ^ ((2 : ℝ) / 3) * C_RS * K_M * (C_lC * lLog T) ^ ((2 : ℝ) / 3) *
                  ((2 * C * D * h_l) ^ ((1 : ℝ) / 3) * (X.card : ℝ) ^ ((2 : ℝ) / 3))) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              exact le_trans hholder (mul_le_mul_of_nonneg_right hK_rpow (by positivity))
            refine le_trans hstep1 (le_of_eq ?_)
            rw [hsplit_K, hsplit_lC]
            simp only [C_high]
            calc
              ((2 : ℝ) ^ l)⁻¹ *
                (h_l ^ ((2 : ℝ) / 3) * C_RS * K_M * (C_lC ^ ((2 : ℝ) / 3) * lLog T ^ ((2 : ℝ) / 3)) *
                  ((2 * C) ^ ((1 : ℝ) / 3) * D ^ ((1 : ℝ) / 3) * h_l ^ ((1 : ℝ) / 3) *
                    (X.card : ℝ) ^ ((2 : ℝ) / 3)))
                  = (((2 : ℝ) ^ l)⁻¹ * h_l ^ ((2 : ℝ) / 3) * h_l ^ ((1 : ℝ) / 3)) *
                    (C_RS * K_M * C_lC ^ ((2 : ℝ) / 3) * (2 * C) ^ ((1 : ℝ) / 3) *
                      lLog T ^ ((2 : ℝ) / 3) * D ^ ((1 : ℝ) / 3) * (X.card : ℝ) ^ ((2 : ℝ) / 3)) := by ring
              _ = h * (C_RS * K_M * C_lC ^ ((2 : ℝ) / 3) * (2 * C) ^ ((1 : ℝ) / 3) *
                    lLog T ^ ((2 : ℝ) / 3) * D ^ ((1 : ℝ) / 3) * (X.card : ℝ) ^ ((2 : ℝ) / 3)) := by
                  rw [hcancel]
              _ = (3 * C_RS * K_M * C_lC ^ ((2 : ℝ) / 3) * (2 * C) ^ ((1 : ℝ) / 3)) / 3 *
                    lLog T ^ ((2 : ℝ) / 3) * h * D ^ ((1 : ℝ) / 3) * (X.card : ℝ) ^ ((2 : ℝ) / 3) := by ring
  -- Step D: Bound the low-frequency piece `g_low` via triangle inequality + translation invariance
  have hlow_bound :
      eLpNorm g_low (ENNReal.ofReal ((3 : ℝ) / 2)) (μ.prod volume) ≤
        ENNReal.ofReal (C_low_tot * h * D ^ ((1 : ℝ) / 3) * (X.card : ℝ) ^ ((2 : ℝ) / 3)) := by
    let h_l0 : ℝ := (2 : ℝ) ^ l₀ * h
    have hh_l0_pos : 0 < h_l0 := by positivity
    let lowTerm : Param 3 → Metric.sphere (0 : Space 3) 1 × ℝ → ℂ := fun Q z =>
      phiLow l₀ ((z.2 - piProj (z.1 : Space 3) Q) / h_l0)
    have hlow_smul : g_low = (((2 : ℝ) ^ l₀)⁻¹ : ℂ) • (∑ Q ∈ X, lowTerm Q) := by
      ext z
      simp [g_low, lowTerm, h_l0, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    rw [hlow_smul, eLpNorm_const_smul]
    have hnorm_2l0 : ‖(((2 : ℝ) ^ l₀)⁻¹ : ℂ)‖ₑ = ENNReal.ofReal (((2 : ℝ) ^ l₀)⁻¹) := by
      rw [← ofReal_norm_eq_eNorm_m3]
      simp [norm_inv, norm_pow]
    rw [hnorm_2l0]
    have hsum_le : eLpNorm (∑ Q ∈ X, lowTerm Q)
        (ENNReal.ofReal ((3 : ℝ) / 2)) (μ.prod volume) ≤
        ∑ Q ∈ X, eLpNorm (lowTerm Q)
          (ENNReal.ofReal ((3 : ℝ) / 2)) (μ.prod volume) :=
      eLpNorm_sum_le (by
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (by norm_num))
    have hμ_rpow : (μ Set.univ) ^ ((2 : ℝ) / 3) = ENNReal.ofReal S_vol := by
      rw [← ENNReal.ofReal_toReal (ne_of_lt hμ_fin),
        ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by norm_num)]
    have hterm_le : ∀ Q ∈ X,
        eLpNorm (lowTerm Q)
          (ENNReal.ofReal ((3 : ℝ) / 2)) (μ.prod volume) ≤
          ENNReal.ofReal (S_vol * h_l0 ^ ((2 : ℝ) / 3) * C_low) := by
      intro Q _
      change eLpNorm (fun z : Metric.sphere (0 : Space 3) 1 × ℝ =>
            phiLow l₀ ((z.2 - piProj (z.1 : Space 3) Q) / h_l0))
          (ENNReal.ofReal ((3 : ℝ) / 2)) (μ.prod volume) ≤ _
      rw [eLpNorm_single_profile hh_l0_pos (phiLow l₀) Q, hμ_rpow]
      calc
        ENNReal.ofReal S_vol * ENNReal.ofReal (h_l0 ^ ((2 : ℝ) / 3)) *
            eLpNorm (fun s : ℝ => phiLow l₀ s) (ENNReal.ofReal ((3 : ℝ) / 2)) volume
            ≤ ENNReal.ofReal S_vol * ENNReal.ofReal (h_l0 ^ ((2 : ℝ) / 3)) * ENNReal.ofReal C_low :=
              mul_le_mul' le_rfl (hC_low_bound l₀)
        _ = ENNReal.ofReal (S_vol * h_l0 ^ ((2 : ℝ) / 3) * C_low) := by
            rw [← ENNReal.ofReal_mul hS_vol_nn, ← ENNReal.ofReal_mul (by positivity)]
    -- Use `N ≤ C^2 * D * T ≤ C^2 * D * h_l0` from Frostman at `x = 0, r = C * T`
    have hN_le : (X.card : ℝ) ≤ C ^ 2 * D * h_l0 := by
      have hCT_ge1 : 1 ≤ C * T := by nlinarith
      have hCT_le : C * T ≤ C' * T := by nlinarith
      have hfb := hFrost 0 (C * T) hCT_ge1 hCT_le
      have hfilt : X.filter (fun P => euclidParamNorm (P - 0) < C * T) = X :=
        Finset.filter_true_of_mem fun Q hQ => hXball Q hQ
      rw [hfilt] at hfb
      have h1 : (X.card : ℝ) ≤ C ^ 2 * D * T := by nlinarith
      have h2 : C ^ 2 * D * T ≤ C ^ 2 * D * h_l0 :=
        mul_le_mul_of_nonneg_left hl0_ge (by positivity)
      exact le_trans h1 h2
    calc
      ENNReal.ofReal (((2 : ℝ) ^ l₀)⁻¹) *
          eLpNorm (∑ Q ∈ X, lowTerm Q)
            (ENNReal.ofReal ((3 : ℝ) / 2)) (μ.prod volume)
          ≤ ENNReal.ofReal (((2 : ℝ) ^ l₀)⁻¹) *
              ∑ Q ∈ X, ENNReal.ofReal (S_vol * h_l0 ^ ((2 : ℝ) / 3) * C_low) :=
            mul_le_mul' le_rfl (le_trans hsum_le (Finset.sum_le_sum hterm_le))
      _ = ENNReal.ofReal (((2 : ℝ) ^ l₀)⁻¹ * ((X.card : ℝ) * (S_vol * h_l0 ^ ((2 : ℝ) / 3) * C_low))) := by
            rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
              ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
      _ ≤ ENNReal.ofReal (C_low_tot * h * D ^ ((1 : ℝ) / 3) * (X.card : ℝ) ^ ((2 : ℝ) / 3)) := by
            refine ENNReal.ofReal_le_ofReal ?_
            have hN_split : (X.card : ℝ) = (X.card : ℝ) ^ ((1 : ℝ) / 3) * (X.card : ℝ) ^ ((2 : ℝ) / 3) := by
              rw [← Real.rpow_add hN_pos]; norm_num
            have hN13 : (X.card : ℝ) ^ ((1 : ℝ) / 3) ≤
                (C ^ 2) ^ ((1 : ℝ) / 3) * D ^ ((1 : ℝ) / 3) * h_l0 ^ ((1 : ℝ) / 3) := by
              calc
                (X.card : ℝ) ^ ((1 : ℝ) / 3) ≤ (C ^ 2 * D * h_l0) ^ ((1 : ℝ) / 3) :=
                  Real.rpow_le_rpow (le_of_lt hN_pos) hN_le (by norm_num)
                _ = (C ^ 2) ^ ((1 : ℝ) / 3) * D ^ ((1 : ℝ) / 3) * h_l0 ^ ((1 : ℝ) / 3) := by
                  rw [Real.mul_rpow (by positivity) (le_of_lt hh_l0_pos),
                    Real.mul_rpow (by positivity) (le_of_lt hD_pos)]
            have hcancel : ((2 : ℝ) ^ l₀)⁻¹ * h_l0 ^ ((2 : ℝ) / 3) * h_l0 ^ ((1 : ℝ) / 3) = h := by
              rw [mul_assoc, ← Real.rpow_add hh_l0_pos, show (2 : ℝ) / 3 + 1 / 3 = 1 by norm_num,
                Real.rpow_one]
              simp only [h_l0]
              field_simp [pow_ne_zero l₀ (by norm_num : (2 : ℝ) ≠ 0)]
            conv_lhs => rw [hN_split]
            calc
              ((2 : ℝ) ^ l₀)⁻¹ *
                ((X.card : ℝ) ^ ((1 : ℝ) / 3) * (X.card : ℝ) ^ ((2 : ℝ) / 3) *
                  (S_vol * h_l0 ^ ((2 : ℝ) / 3) * C_low))
                  ≤ ((2 : ℝ) ^ l₀)⁻¹ *
                    (((C ^ 2) ^ ((1 : ℝ) / 3) * D ^ ((1 : ℝ) / 3) * h_l0 ^ ((1 : ℝ) / 3)) *
                      (X.card : ℝ) ^ ((2 : ℝ) / 3) * (S_vol * h_l0 ^ ((2 : ℝ) / 3) * C_low)) := by
                    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                    exact mul_le_mul_of_nonneg_right hN13 (by positivity)
              _ = (((2 : ℝ) ^ l₀)⁻¹ * h_l0 ^ ((2 : ℝ) / 3) * h_l0 ^ ((1 : ℝ) / 3)) *
                    (S_vol * C_low * (C ^ 2) ^ ((1 : ℝ) / 3) *
                      D ^ ((1 : ℝ) / 3) * (X.card : ℝ) ^ ((2 : ℝ) / 3)) := by ring
              _ = C_low_tot * h * D ^ ((1 : ℝ) / 3) * (X.card : ℝ) ^ ((2 : ℝ) / 3) := by
                    rw [hcancel]; simp only [C_low_tot]; ring
  -- Step E: Combine high + low into `‖g_h‖_{3/2}`, raise to `3/2`, divide by `2 * h`
  have hlLogT_ge1 : 1 ≤ lLog T := by
    unfold lLog
    linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ 2 + T)]
  have hgh_norm_le :
      eLpNorm g_h (ENNReal.ofReal ((3 : ℝ) / 2)) (μ.prod volume) ≤
        ENNReal.ofReal (C_tot * lLog T ^ ((5 : ℝ) / 3) * h *
          D ^ ((1 : ℝ) / 3) * (X.card : ℝ) ^ ((2 : ℝ) / 3)) := by
    have hp_ge1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal ((3 : ℝ) / 2) := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (by norm_num)
    have htri1 : eLpNorm g_h (ENNReal.ofReal ((3 : ℝ) / 2)) (μ.prod volume) ≤
        eLpNorm (∑ l ∈ Finset.range l₀, g_high l)
          (ENNReal.ofReal ((3 : ℝ) / 2)) (μ.prod volume) +
        eLpNorm g_low (ENNReal.ofReal ((3 : ℝ) / 2)) (μ.prod volume) := by
      have hpi : g_h = (∑ l ∈ Finset.range l₀, g_high l) + g_low := by
        ext z; rw [hg_decomp]; simp [Finset.sum_apply]
      rw [hpi]
      exact eLpNorm_add_le hp_ge1
    have htri2 : eLpNorm (∑ l ∈ Finset.range l₀, g_high l)
        (ENNReal.ofReal ((3 : ℝ) / 2)) (μ.prod volume) ≤
        ∑ l ∈ Finset.range l₀, eLpNorm (g_high l) (ENNReal.ofReal ((3 : ℝ) / 2)) (μ.prod volume) :=
      eLpNorm_sum_le hp_ge1
    have hhigh_sum : ∑ l ∈ Finset.range l₀,
        eLpNorm (g_high l) (ENNReal.ofReal ((3 : ℝ) / 2)) (μ.prod volume) ≤
        ENNReal.ofReal (C_high * lLog T ^ ((5 : ℝ) / 3) * h *
          D ^ ((1 : ℝ) / 3) * (X.card : ℝ) ^ ((2 : ℝ) / 3)) := by
      calc
        ∑ l ∈ Finset.range l₀, eLpNorm (g_high l) (ENNReal.ofReal ((3 : ℝ) / 2)) (μ.prod volume)
            ≤ ∑ _l ∈ Finset.range l₀,
                ENNReal.ofReal ((C_high / 3) * lLog T ^ ((2 : ℝ) / 3) * h *
                  D ^ ((1 : ℝ) / 3) * (X.card : ℝ) ^ ((2 : ℝ) / 3)) :=
              Finset.sum_le_sum hhigh_bound
        _ = ENNReal.ofReal ((l₀ : ℝ) * ((C_high / 3) * lLog T ^ ((2 : ℝ) / 3) * h *
              D ^ ((1 : ℝ) / 3) * (X.card : ℝ) ^ ((2 : ℝ) / 3))) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
                ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        _ ≤ ENNReal.ofReal (C_high * lLog T ^ ((5 : ℝ) / 3) * h *
              D ^ ((1 : ℝ) / 3) * (X.card : ℝ) ^ ((2 : ℝ) / 3)) := by
              refine ENNReal.ofReal_le_ofReal ?_
              have hlpow : lLog T * lLog T ^ ((2 : ℝ) / 3) = lLog T ^ ((5 : ℝ) / 3) := by
                conv_lhs => arg 1; rw [show lLog T = lLog T ^ (1 : ℝ) from (Real.rpow_one _).symm]
                rw [← Real.rpow_add (by linarith)]
                norm_num
              calc
                (l₀ : ℝ) * ((C_high / 3) * lLog T ^ ((2 : ℝ) / 3) * h *
                    D ^ ((1 : ℝ) / 3) * (X.card : ℝ) ^ ((2 : ℝ) / 3))
                    ≤ (3 * lLog T) * ((C_high / 3) * lLog T ^ ((2 : ℝ) / 3) * h *
                      D ^ ((1 : ℝ) / 3) * (X.card : ℝ) ^ ((2 : ℝ) / 3)) :=
                      mul_le_mul_of_nonneg_right hl0_card_le (by positivity)
                _ = C_high * (lLog T * lLog T ^ ((2 : ℝ) / 3)) * h *
                      D ^ ((1 : ℝ) / 3) * (X.card : ℝ) ^ ((2 : ℝ) / 3) := by ring
                _ = C_high * lLog T ^ ((5 : ℝ) / 3) * h *
                      D ^ ((1 : ℝ) / 3) * (X.card : ℝ) ^ ((2 : ℝ) / 3) := by rw [hlpow]
    calc
      eLpNorm g_h (ENNReal.ofReal ((3 : ℝ) / 2)) (μ.prod volume)
          ≤ ENNReal.ofReal (C_high * lLog T ^ ((5 : ℝ) / 3) * h *
              D ^ ((1 : ℝ) / 3) * (X.card : ℝ) ^ ((2 : ℝ) / 3)) +
            ENNReal.ofReal (C_low_tot * h * D ^ ((1 : ℝ) / 3) * (X.card : ℝ) ^ ((2 : ℝ) / 3)) :=
            le_trans htri1 (add_le_add (le_trans htri2 hhigh_sum) hlow_bound)
      _ = ENNReal.ofReal (C_high * lLog T ^ ((5 : ℝ) / 3) * h *
              D ^ ((1 : ℝ) / 3) * (X.card : ℝ) ^ ((2 : ℝ) / 3) +
            C_low_tot * h * D ^ ((1 : ℝ) / 3) * (X.card : ℝ) ^ ((2 : ℝ) / 3)) := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      _ ≤ ENNReal.ofReal (C_tot * lLog T ^ ((5 : ℝ) / 3) * h *
            D ^ ((1 : ℝ) / 3) * (X.card : ℝ) ^ ((2 : ℝ) / 3)) := by
            refine ENNReal.ofReal_le_ofReal ?_
            have h1_le : (1 : ℝ) ≤ lLog T ^ ((5 : ℝ) / 3) :=
              Real.one_le_rpow hlLogT_ge1 (by norm_num)
            have hlow_nn : 0 ≤ C_low_tot * h * D ^ ((1 : ℝ) / 3) * (X.card : ℝ) ^ ((2 : ℝ) / 3) := by
              positivity
            simp only [C_tot]
            nlinarith
  -- Step F: Raise to `3/2`, match with `hlower_global`, divide by `2 * h`, absorb `lLog T^{5/2}`
  have hfinal_enn :
      ENNReal.ofReal (2 * h * ∫ u : Metric.sphere (0 : Space 3) 1,
          (∑ Q ∈ X, Real.sqrt (projMult X h Q (u : Space 3) : ℝ)) ∂μ) ≤
        ENNReal.ofReal ((C_tot * lLog T ^ ((5 : ℝ) / 3) * h *
          D ^ ((1 : ℝ) / 3) * (X.card : ℝ) ^ ((2 : ℝ) / 3)) ^ ((3 : ℝ) / 2)) := by
    calc
      ENNReal.ofReal (2 * h * ∫ u : Metric.sphere (0 : Space 3) 1,
          (∑ Q ∈ X, Real.sqrt (projMult X h Q (u : Space 3) : ℝ)) ∂μ)
          ≤ (eLpNorm g_h (ENNReal.ofReal ((3 : ℝ) / 2)) (μ.prod volume)) ^ ((3 : ℝ) / 2) :=
            hlower_global
      _ ≤ (ENNReal.ofReal (C_tot * lLog T ^ ((5 : ℝ) / 3) * h *
            D ^ ((1 : ℝ) / 3) * (X.card : ℝ) ^ ((2 : ℝ) / 3))) ^ ((3 : ℝ) / 2) :=
            ENNReal.rpow_le_rpow hgh_norm_le (by norm_num)
      _ = ENNReal.ofReal ((C_tot * lLog T ^ ((5 : ℝ) / 3) * h *
            D ^ ((1 : ℝ) / 3) * (X.card : ℝ) ^ ((2 : ℝ) / 3)) ^ ((3 : ℝ) / 2)) :=
            ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)
  have hfinal_real :
      2 * h * ∫ u : Metric.sphere (0 : Space 3) 1,
          (∑ Q ∈ X, Real.sqrt (projMult X h Q (u : Space 3) : ℝ)) ∂μ ≤
        (C_tot * lLog T ^ ((5 : ℝ) / 3) * h *
          D ^ ((1 : ℝ) / 3) * (X.card : ℝ) ^ ((2 : ℝ) / 3)) ^ ((3 : ℝ) / 2) := by
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hfinal_enn
  have hrhs_simp :
      (C_tot * lLog T ^ ((5 : ℝ) / 3) * h *
        D ^ ((1 : ℝ) / 3) * (X.card : ℝ) ^ ((2 : ℝ) / 3)) ^ ((3 : ℝ) / 2) =
      (2 * h) * ((C_tot ^ ((3 : ℝ) / 2) / 2) * lLog T ^ ((5 : ℝ) / 2) *
        (X.card : ℝ) * Real.sqrt (D * h)) := by
    have hlLogT_nn : 0 ≤ lLog T := by linarith
    have hp1 : 0 ≤ C_tot * lLog T ^ ((5 : ℝ) / 3) := mul_nonneg (le_of_lt hC_tot_pos) (Real.rpow_nonneg hlLogT_nn _)
    have hp2 : 0 ≤ C_tot * lLog T ^ ((5 : ℝ) / 3) * h := mul_nonneg hp1 (le_of_lt hh_pos)
    have hp3 : 0 ≤ C_tot * lLog T ^ ((5 : ℝ) / 3) * h * D ^ ((1 : ℝ) / 3) :=
      mul_nonneg hp2 (Real.rpow_nonneg (le_of_lt hD_pos) _)
    rw [Real.mul_rpow hp3 (Real.rpow_nonneg (le_of_lt hN_pos) _),
      Real.mul_rpow hp2 (Real.rpow_nonneg (le_of_lt hD_pos) _),
      Real.mul_rpow hp1 (le_of_lt hh_pos),
      Real.mul_rpow (le_of_lt hC_tot_pos) (Real.rpow_nonneg hlLogT_nn _),
      ← Real.rpow_mul hlLogT_nn, ← Real.rpow_mul (le_of_lt hD_pos), ← Real.rpow_mul (le_of_lt hN_pos)]
    have hexp1 : ((5 : ℝ) / 3) * ((3 : ℝ) / 2) = (5 : ℝ) / 2 := by norm_num
    have hexp2 : ((1 : ℝ) / 3) * ((3 : ℝ) / 2) = (1 : ℝ) / 2 := by norm_num
    have hexp3 : ((2 : ℝ) / 3) * ((3 : ℝ) / 2) = 1 := by norm_num
    rw [hexp1, hexp2, hexp3, Real.rpow_one]
    have hh32 : h ^ ((3 : ℝ) / 2) = h * Real.sqrt h := by
      rw [Real.sqrt_eq_rpow]
      conv_rhs => arg 1; rw [show h = h ^ (1 : ℝ) from (Real.rpow_one _).symm]
      rw [← Real.rpow_add hh_pos]
      norm_num
    have hD12 : D ^ ((1 : ℝ) / 2) = Real.sqrt D := (Real.sqrt_eq_rpow D).symm
    rw [hh32, hD12, Real.sqrt_mul (le_of_lt hD_pos)]
    ring
  rw [hrhs_simp] at hfinal_real
  have hdiv := le_of_mul_le_mul_left hfinal_real (by positivity : 0 < 2 * h)
  have habsorb := hC_log_bound T hT
  calc
    ∫ u : Metric.sphere (0 : Space 3) 1,
        (∑ Q ∈ X, Real.sqrt (projMult X h Q (u : Space 3) : ℝ)) ∂μ
        ≤ (C_tot ^ ((3 : ℝ) / 2) / 2) * lLog T ^ ((5 : ℝ) / 2) * (X.card : ℝ) * Real.sqrt (D * h) := hdiv
    _ ≤ (C_tot ^ ((3 : ℝ) / 2) / 2) * (C_log * T ^ ε) * (X.card : ℝ) * Real.sqrt (D * h) := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
        refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
        exact mul_le_mul_of_nonneg_left habsorb (by positivity)
    _ = C_mult * T ^ ε * (X.card : ℝ) * Real.sqrt (D * h) := by
        simp only [C_mult]; ring

end

end ZeroLossLocalSmoothing.Proofs
