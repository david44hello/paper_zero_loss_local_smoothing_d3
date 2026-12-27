-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ZeroLossLocalSmoothing.Proofs.Wave2Interfaces
public import ZeroLossLocalSmoothing.Proofs.StationaryPhase
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.Analytic.Binomial
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Section 8: Zero-Loss Local Smoothing in All Dimensions `d ≥ 3`

Deduces Theorem 1.2(i) (`thm_1_2_i_zero_loss_local_smoothing`) from `ContAnnularProp d p`
(Corollary 7.1, eq. (7.2)) for all `1 < p < pCrit d`:
- Lemma 8.1 (`lem:ls-sqfn`): space-time square function bound in `L^r` and `L^{r, 1}`
- Lemma 8.2 (`lem:ls-single`): single-scale rescaled half-wave bound from `ContAnnularProp`
- Proposition 8.3 (`prop:ls-lorentz`): Lorentz `L^{p, 1} → B^{-s_+(q)}_{p, p}` bound via
  space-time Whitney decomposition
- Section 8.4: Stein--Weiss weighted real interpolation and duality -> Theorem 1.2(i)
-/

@[expose] public section

open Finset MeasureTheory Set
open scoped ENNReal ContDiff Pointwise

namespace ZeroLossLocalSmoothing.Proofs

noncomputable section

/-! ### Elementary `ℝ≥0∞` and `lintegral` inequalities -/

/-- Countable superadditivity of the lower integral. No measurability is needed. -/
private lemma tsum_lintegral_le {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (F : ℕ → α → ℝ≥0∞) : ∑' k, ∫⁻ x, F k x ∂μ ≤ ∫⁻ x, ∑' k, F k x ∂μ := by
  have h : ∀ n : ℕ, ∑ k ∈ Finset.range n, ∫⁻ x, F k x ∂μ ≤
      ∫⁻ x, ∑ k ∈ Finset.range n, F k x ∂μ := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      simp only [Finset.sum_range_succ]
      exact (add_le_add ih le_rfl).trans (le_lintegral_add _ _)
  refine ENNReal.tsum_le_of_sum_range_le fun n => ?_
  exact (h n).trans (lintegral_mono fun x => ENNReal.sum_le_tsum _)

/-! ### The phase, and the Fourier transform of Schwartz data -/

private lemma ePhase_eq (t : ℝ) :
    ePhase t = Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I) := by
  unfold ePhase
  congr 1
  push_cast
  ring

private lemma norm_ePhase (t : ℝ) : ‖ePhase t‖ = 1 := by
  rw [ePhase_eq]
  exact Complex.norm_exp_ofReal_mul_I _

private lemma continuous_ePhase : Continuous ePhase := by
  unfold ePhase
  exact Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)

/-- The Fourier transform of a Schwartz function is again (given by) a Schwartz function. -/
private lemma exists_schwartz_fourierTransform {d : ℕ} (f : SchwartzMap (Space d) ℂ) :
    ∃ g : SchwartzMap (Space d) ℂ, ∀ ξ, fourierTransform (fun x => f x) ξ = g ξ := by
  refine ⟨FourierTransform.fourier f, fun ξ => ?_⟩
  have h1 : (FourierTransform.fourier f : SchwartzMap (Space d) ℂ) ξ =
      FourierTransform.fourier (f : Space d → ℂ) ξ :=
    congrFun (SchwartzMap.fourier_coe f) ξ
  rw [h1, Real.fourier_eq']
  unfold fourierTransform
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  have h2 : ePhase (-inner ℝ x ξ) =
      Complex.exp (((-2 * Real.pi * inner ℝ x ξ : ℝ) : ℂ) * Complex.I) := by
    have h3 : (2 * Real.pi * (-inner ℝ x ξ) : ℝ) = -2 * Real.pi * inner ℝ x ξ := by ring
    rw [ePhase_eq, h3]
  show f x * ePhase (-inner ℝ x ξ) =
    Complex.exp (((-2 * Real.pi * inner ℝ x ξ : ℝ) : ℂ) * Complex.I) • f x
  rw [h2, smul_eq_mul]
  exact mul_comm _ _

/-- `ℱ⁻¹[g]` is strongly measurable as soon as `g` is. -/
private lemma stronglyMeasurable_invFourierTransform {d : ℕ} {g : Space d → ℂ}
    (hg : StronglyMeasurable g) : StronglyMeasurable (invFourierTransform g) := by
  have h1 : Continuous fun z : Space d × Space d => (inner ℝ z.1 z.2 : ℝ) := by fun_prop
  have h2 : Continuous fun z : Space d × Space d => ePhase (inner ℝ z.1 z.2) :=
    continuous_ePhase.comp h1
  have h3 : StronglyMeasurable (fun z : Space d × Space d => g z.2) :=
    hg.comp_measurable measurable_snd
  have h : StronglyMeasurable
      (fun z : Space d × Space d => g z.2 * ePhase (inner ℝ z.1 z.2)) :=
    h3.mul h2.stronglyMeasurable
  exact h.integral_prod_right'

private lemma contDiffAt_norm_of_ne_zero {d : ℕ} {ξ : Space d} (hξ : ξ ≠ 0) :
    ContDiffAt ℝ (∞ : WithTop ℕ∞) (fun x : Space d => ‖x‖) ξ := by
  have hsq_eq : ∀ x : Space d, ∑ i : Fin d, (x i) ^ 2 = ‖x‖ ^ 2 := by
    intro x
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.norm_eq_abs, sq_abs]
  have hnorm_eq : (fun x : Space d => ‖x‖) = fun x => (∑ i : Fin d, (x i) ^ 2) ^ (1 / 2 : ℝ) := by
    funext x
    symm
    rw [hsq_eq x, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg x)]
    have h1 : ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 := by norm_num
    rw [h1, Real.rpow_one]
  have hsq_smooth : ContDiff ℝ (∞ : WithTop ℕ∞) (fun x : Space d => ∑ i : Fin d, (x i) ^ 2) := by
    have haux : ∀ s : Finset (Fin d),
        ContDiff ℝ (∞ : WithTop ℕ∞) (fun x : Space d => ∑ i ∈ s, (x i) ^ 2) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using (contDiff_const : ContDiff ℝ (∞ : WithTop ℕ∞) (fun _ : Space d => (0 : ℝ)))
      | @insert i s hi ih =>
        have heq : (fun x : Space d => ∑ j ∈ insert i s, (x j) ^ 2) =
            fun x => (EuclideanSpace.proj i x) * (EuclideanSpace.proj i x) + ∑ j ∈ s, (x j) ^ 2 := by
          funext x; rw [Finset.sum_insert hi, sq]; rfl
        rw [heq]
        exact ((EuclideanSpace.proj i).contDiff.mul (EuclideanSpace.proj i).contDiff).add ih
    exact haux Finset.univ
  have hsq_ne : (∑ i : Fin d, (ξ i) ^ 2) ≠ 0 := by
    rw [hsq_eq ξ]
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hξ)
  rw [hnorm_eq]
  have hrpow : ContDiffAt ℝ (∞ : WithTop ℕ∞) (fun t : ℝ => t ^ (1 / 2 : ℝ)) (∑ i : Fin d, (ξ i) ^ 2) :=
    contDiffAt_infty.mpr fun _ => Real.contDiffAt_rpow_const (Or.inl hsq_ne)
  exact hrpow.comp ξ hsq_smooth.contDiffAt

private lemma contDiff_norm_sq {d : ℕ} :
    ContDiff ℝ (∞ : WithTop ℕ∞) (fun x : Space d => ‖x‖ ^ 2) := by
  have hsq_eq : (fun x : Space d => ‖x‖ ^ 2) = fun x => ∑ i : Fin d, (x i) ^ 2 := by
    funext x
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.norm_eq_abs, sq_abs]
  rw [hsq_eq]
  have haux : ∀ s : Finset (Fin d),
      ContDiff ℝ (∞ : WithTop ℕ∞) (fun x : Space d => ∑ i ∈ s, (x i) ^ 2) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using (contDiff_const : ContDiff ℝ (∞ : WithTop ℕ∞) (fun _ : Space d => (0 : ℝ)))
    | @insert i s hi ih =>
      have heq : (fun x : Space d => ∑ j ∈ insert i s, (x j) ^ 2) =
          fun x => (EuclideanSpace.proj i x) * (EuclideanSpace.proj i x) + ∑ j ∈ s, (x j) ^ 2 := by
        funext x; rw [Finset.sum_insert hi, sq]; rfl
      rw [heq]
      exact ((EuclideanSpace.proj i).contDiff.mul (EuclideanSpace.proj i).contDiff).add ih
  exact haux Finset.univ

/-! ### The low-frequency symbol `σ₀ = 1 - ∑_{k ≥ 1} η(2^{-k} ·)` -/

/-- Symbol of the low-frequency piece `P₀`. -/
private def lowSymbol {d : ℕ} (part : RadialDyadicPartition d) (ξ : Space d) : ℂ :=
  1 - ∑' j : ℕ, part.η ((2 : ℝ) ^ (-((j + 1 : ℕ) : ℤ)) • ξ)

private lemma eta_eq_zero_of_norm_le {d : ℕ} (part : RadialDyadicPartition d) {ξ : Space d}
    (h : ‖ξ‖ ≤ 1 / 2) : part.η ξ = 0 := by
  by_contra hne
  have h1 : (1 / 2 : ℝ) < ‖ξ‖ ∧ ‖ξ‖ < 2 :=
    part.supp_annulus (subset_tsupport _ (Function.mem_support.mpr hne))
  exact absurd h1.1 (not_lt.mpr h)

private lemma eta_eq_zero_of_le_norm {d : ℕ} (part : RadialDyadicPartition d) {ξ : Space d}
    (h : 2 ≤ ‖ξ‖) : part.η ξ = 0 := by
  by_contra hne
  have h1 : (1 / 2 : ℝ) < ‖ξ‖ ∧ ‖ξ‖ < 2 :=
    part.supp_annulus (subset_tsupport _ (Function.mem_support.mpr hne))
  exact absurd h1.2 (not_lt.mpr h)

private lemma norm_two_zpow_smul {d : ℕ} (n : ℤ) (ξ : Space d) :
    ‖(2 : ℝ) ^ n • ξ‖ = (2 : ℝ) ^ n * ‖ξ‖ := by
  have h : (0 : ℝ) ≤ (2 : ℝ) ^ n := by positivity
  rw [norm_smul, Real.norm_of_nonneg h]

private lemma eta_bounded {d : ℕ} (part : RadialDyadicPartition d) :
    ∃ M : ℝ, ∀ ξ, ‖part.η ξ‖ ≤ M := by
  have hc : HasCompactSupport part.η := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : Space d) 2) fun ξ hξ => ?_
    have h1 : (1 / 2 : ℝ) < ‖ξ‖ ∧ ‖ξ‖ < 2 := part.supp_annulus (subset_tsupport _ hξ)
    rw [mem_closedBall_zero_iff]
    exact h1.2.le
  exact part.smooth.continuous.bounded_above_of_compact_support hc

private lemma natSucc_int_injective :
    Function.Injective (fun j : ℕ => ((j + 1 : ℕ) : ℤ)) := by
  intro a b h
  have h' : ((a + 1 : ℕ) : ℤ) = ((b + 1 : ℕ) : ℤ) := h
  omega

private lemma summable_eta_nat {d : ℕ} (part : RadialDyadicPartition d) (ξ : Space d) :
    Summable (fun j : ℕ => part.η ((2 : ℝ) ^ (-((j + 1 : ℕ) : ℤ)) • ξ)) := by
  by_cases hξ : ξ = 0
  · have h0 : (fun j : ℕ => part.η ((2 : ℝ) ^ (-((j + 1 : ℕ) : ℤ)) • ξ)) = fun _ => 0 := by
      funext j
      rw [hξ, smul_zero]
      exact eta_eq_zero_of_norm_le part (by rw [norm_zero]; norm_num)
    rw [h0]
    exact summable_zero
  · exact (part.partition ξ hξ).summable.comp_injective natSucc_int_injective

/-- `σ₀` vanishes on `‖ξ‖ ≥ 2`. -/
private lemma lowSymbol_eq_zero {d : ℕ} (part : RadialDyadicPartition d) {ξ : Space d}
    (h : 2 ≤ ‖ξ‖) : lowSymbol part ξ = 0 := by
  have hξ : ξ ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at h
    linarith
  have hout : ∀ k : ℤ, k ∉ Set.range (fun j : ℕ => ((j + 1 : ℕ) : ℤ)) →
      part.η ((2 : ℝ) ^ (-k) • ξ) = 0 := by
    intro k hk
    have hk0 : k ≤ 0 := by
      by_contra hlt
      apply hk
      refine ⟨(k - 1).toNat, ?_⟩
      show (((k - 1).toNat + 1 : ℕ) : ℤ) = k
      omega
    apply eta_eq_zero_of_le_norm
    rw [norm_two_zpow_smul]
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (-k) := one_le_zpow₀ (by norm_num) (by omega)
    nlinarith [mul_le_mul_of_nonneg_right h1 (norm_nonneg ξ)]
  have hs : HasSum (fun j : ℕ => part.η ((2 : ℝ) ^ (-((j + 1 : ℕ) : ℤ)) • ξ)) 1 :=
    (natSucc_int_injective.hasSum_iff
      (f := fun k : ℤ => part.η ((2 : ℝ) ^ (-k) • ξ)) hout).mpr (part.partition ξ hξ)
  unfold lowSymbol
  rw [hs.tsum_eq, sub_self]

/-- On `‖ξ‖ ≤ 2` only the term `k = 1` of the defining series of `σ₀` survives. -/
private lemma lowSymbol_eq_of_norm_le {d : ℕ} (part : RadialDyadicPartition d) {ξ : Space d}
    (h : ‖ξ‖ ≤ 2) : lowSymbol part ξ = 1 - part.η ((2 : ℝ) ^ (-1 : ℤ) • ξ) := by
  have hs : ∑' j : ℕ, part.η ((2 : ℝ) ^ (-((j + 1 : ℕ) : ℤ)) • ξ) =
      part.η ((2 : ℝ) ^ (-((0 + 1 : ℕ) : ℤ)) • ξ) := by
    refine tsum_eq_single 0 fun j hj => ?_
    show part.η ((2 : ℝ) ^ (-((j + 1 : ℕ) : ℤ)) • ξ) = 0
    apply eta_eq_zero_of_norm_le
    rw [norm_two_zpow_smul]
    have h1 : (2 : ℝ) ^ (-((j + 1 : ℕ) : ℤ)) ≤ (2 : ℝ) ^ (-2 : ℤ) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    have h2 : (2 : ℝ) ^ (-2 : ℤ) = 1 / 4 := by norm_num
    rw [h2] at h1
    nlinarith [mul_le_mul_of_nonneg_right h1 (norm_nonneg ξ)]
  have he : (-((0 + 1 : ℕ) : ℤ)) = -1 := by norm_num
  unfold lowSymbol
  rw [hs, he]

private lemma lowSymbol_bounded {d : ℕ} (part : RadialDyadicPartition d) :
    ∃ B : ℝ, ∀ ξ, ‖lowSymbol part ξ‖ ≤ B := by
  obtain ⟨M, hM⟩ := eta_bounded part
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  refine ⟨1 + M, fun ξ => ?_⟩
  rcases le_total 2 ‖ξ‖ with h | h
  · rw [lowSymbol_eq_zero part h, norm_zero]
    linarith
  · rw [lowSymbol_eq_of_norm_le part h]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one]
    linarith [hM ((2 : ℝ) ^ (-1 : ℤ) • ξ)]

private lemma stronglyMeasurable_lowSymbol {d : ℕ} (part : RadialDyadicPartition d) :
    StronglyMeasurable (lowSymbol part) := by
  have hc : ∀ n : ℕ, Continuous (fun ξ : Space d =>
      ∑ j ∈ Finset.range n, part.η ((2 : ℝ) ^ (-((j + 1 : ℕ) : ℤ)) • ξ)) := by
    intro n
    exact continuous_finsetSum _ fun j _ =>
      part.smooth.continuous.comp (continuous_const_smul _)
  have hlim : Filter.Tendsto
      (fun (n : ℕ) (ξ : Space d) =>
        ∑ j ∈ Finset.range n, part.η ((2 : ℝ) ^ (-((j + 1 : ℕ) : ℤ)) • ξ))
      Filter.atTop
      (nhds (fun ξ : Space d =>
        ∑' j : ℕ, part.η ((2 : ℝ) ^ (-((j + 1 : ℕ) : ℤ)) • ξ))) := by
    rw [tendsto_pi_nhds]
    exact fun ξ => (summable_eta_nat part ξ).hasSum.tendsto_sum_nat
  have hS : StronglyMeasurable
      (fun ξ : Space d => ∑' j : ℕ, part.η ((2 : ℝ) ^ (-((j + 1 : ℕ) : ℤ)) • ξ)) :=
    stronglyMeasurable_of_tendsto Filter.atTop (fun n => (hc n).stronglyMeasurable) hlim
  have h1 : StronglyMeasurable (fun _ : Space d => (1 : ℂ)) := stronglyMeasurable_const
  exact h1.sub hS

/-! ### Measurability of the Littlewood--Paley pieces -/

private lemma stronglyMeasurable_fourierTransform_schwartz {d : ℕ}
    (f : SchwartzMap (Space d) ℂ) :
    StronglyMeasurable (fun ξ => fourierTransform (fun x => f x) ξ) := by
  obtain ⟨g, hg⟩ := exists_schwartz_fourierTransform f
  have h : (fun ξ => fourierTransform (fun x => f x) ξ) = fun ξ => g ξ := funext hg
  rw [h]
  exact g.continuous.stronglyMeasurable

private lemma stronglyMeasurable_inhomLPPiece {d : ℕ} (part : RadialDyadicPartition d) (k : ℕ)
    (f : SchwartzMap (Space d) ℂ) : StronglyMeasurable (inhomLPPiece part k f) := by
  have hF := stronglyMeasurable_fourierTransform_schwartz f
  unfold inhomLPPiece
  split_ifs with hk
  · exact stronglyMeasurable_invFourierTransform ((stronglyMeasurable_lowSymbol part).mul hF)
  · have hη : Continuous (fun ξ : Space d => part.η ((2 : ℝ) ^ (-(k : ℤ)) • ξ)) :=
      part.smooth.continuous.comp (continuous_const_smul _)
    unfold freqProj
    exact stronglyMeasurable_invFourierTransform (hη.stronglyMeasurable.mul hF)

/-! ### Part 1: splitting of the half-wave into low and high frequencies -/

/-- `e^{it|D|} P₀ f`. -/
private def lowWave {d : ℕ} (part : RadialDyadicPartition d) (f : SchwartzMap (Space d) ℂ)
    (t : ℝ) : Space d → ℂ :=
  invFourierTransform (fun ξ =>
    ePhase (t * ‖ξ‖) * (lowSymbol part ξ * fourierTransform (fun x => f x) ξ))

/-- `e^{it|D|} (f - P₀ f) = ∑_{k ≥ 1} e^{it|D|} P_k f`. -/
private def highWave {d : ℕ} (part : RadialDyadicPartition d) (f : SchwartzMap (Space d) ℂ)
    (t : ℝ) : Space d → ℂ :=
  invFourierTransform (fun ξ =>
    ePhase (t * ‖ξ‖) * ((1 - lowSymbol part ξ) * fourierTransform (fun x => f x) ξ))

/-- A bounded measurable symbol times `f̂` times the two phases is integrable. -/
private lemma integrable_symbol_mul {d : ℕ} (f : SchwartzMap (Space d) ℂ) {m : Space d → ℂ}
    (hm : StronglyMeasurable m) {B : ℝ} (hB : ∀ ξ, ‖m ξ‖ ≤ B) (t : ℝ) (x : Space d) :
    Integrable (fun ξ : Space d =>
      ePhase (t * ‖ξ‖) * (m ξ * fourierTransform (fun y => f y) ξ) *
        ePhase (inner ℝ x ξ)) volume := by
  obtain ⟨g, hg⟩ := exists_schwartz_fourierTransform f
  have h1 : Continuous (fun ξ : Space d => ePhase (t * ‖ξ‖)) :=
    continuous_ePhase.comp (continuous_const.mul continuous_norm)
  have hin : Continuous (fun ξ : Space d => (inner ℝ x ξ : ℝ)) := by fun_prop
  have h2 : Continuous (fun ξ : Space d => ePhase (inner ℝ x ξ)) :=
    continuous_ePhase.comp hin
  have hgi : Integrable (fun ξ : Space d => g ξ) volume := g.integrable
  have hsm : StronglyMeasurable (fun ξ : Space d =>
      ePhase (t * ‖ξ‖) * m ξ * ePhase (inner ℝ x ξ)) :=
    (h1.stronglyMeasurable.mul hm).mul h2.stronglyMeasurable
  have hbd : ∀ ξ : Space d, ‖ePhase (t * ‖ξ‖) * m ξ * ePhase (inner ℝ x ξ)‖ ≤ B := by
    intro ξ
    rw [norm_mul, norm_mul, norm_ePhase, norm_ePhase, one_mul, mul_one]
    exact hB ξ
  have h3 : Integrable (fun ξ : Space d =>
      (ePhase (t * ‖ξ‖) * m ξ * ePhase (inner ℝ x ξ)) * g ξ) volume :=
    hgi.bdd_mul (c := B) hsm.aestronglyMeasurable (Filter.Eventually.of_forall hbd)
  refine h3.congr (Filter.Eventually.of_forall fun ξ => ?_)
  show (ePhase (t * ‖ξ‖) * m ξ * ePhase (inner ℝ x ξ)) * g ξ =
    ePhase (t * ‖ξ‖) * (m ξ * fourierTransform (fun y => f y) ξ) * ePhase (inner ℝ x ξ)
  rw [hg ξ]
  ring

private lemma halfWave_eq_low_add_high {d : ℕ} (part : RadialDyadicPartition d)
    (f : SchwartzMap (Space d) ℂ) (t : ℝ) (x : Space d) :
    halfWave t (fun y => f y) x = lowWave part f t x + highWave part f t x := by
  obtain ⟨B, hB⟩ := lowSymbol_bounded part
  have hσ := stronglyMeasurable_lowSymbol part
  have i1 := integrable_symbol_mul f hσ hB t x
  have h1 : StronglyMeasurable (fun _ : Space d => (1 : ℂ)) := stronglyMeasurable_const
  have hσ' : StronglyMeasurable (fun ξ : Space d => 1 - lowSymbol part ξ) := h1.sub hσ
  have hB' : ∀ ξ : Space d, ‖1 - lowSymbol part ξ‖ ≤ 1 + B := by
    intro ξ
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one]
    linarith [hB ξ]
  have i2 := integrable_symbol_mul f hσ' hB' t x
  refine Eq.trans ?_ (integral_add i1 i2)
  show (∫ ξ : Space d,
    ePhase (t * ‖ξ‖) * fourierTransform (fun y => f y) ξ * ePhase (inner ℝ x ξ)) = _
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  show ePhase (t * ‖ξ‖) * fourierTransform (fun y => f y) ξ * ePhase (inner ℝ x ξ) =
    ePhase (t * ‖ξ‖) * (lowSymbol part ξ * fourierTransform (fun y => f y) ξ) *
        ePhase (inner ℝ x ξ) +
      ePhase (t * ‖ξ‖) * ((1 - lowSymbol part ξ) * fourierTransform (fun y => f y) ξ) *
        ePhase (inner ℝ x ξ)
  ring

/-! ### Kernels: multipliers as convolutions, and Young's inequality -/

private lemma fourierTransform_eq {d : ℕ} (f : Space d → ℂ) :
    fourierTransform f = FourierTransform.fourier f := by
  funext ξ
  rw [Real.fourier_eq']
  unfold fourierTransform
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  have h3 : (2 * Real.pi * (-inner ℝ x ξ) : ℝ) = -2 * Real.pi * inner ℝ x ξ := by ring
  show f x * ePhase (-inner ℝ x ξ) =
    Complex.exp (((-2 * Real.pi * inner ℝ x ξ : ℝ) : ℂ) * Complex.I) • f x
  rw [ePhase_eq, h3, smul_eq_mul]
  exact mul_comm _ _

private lemma invFourierTransform_eq {d : ℕ} (g : Space d → ℂ) :
    invFourierTransform g = FourierTransformInv.fourierInv g := by
  funext x
  rw [Real.fourierInv_eq']
  unfold invFourierTransform
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  show g ξ * ePhase (inner ℝ x ξ) =
    Complex.exp (((2 * Real.pi * inner ℝ ξ x : ℝ) : ℂ) * Complex.I) • g ξ
  rw [ePhase_eq, real_inner_comm, smul_eq_mul]
  exact mul_comm _ _

/-- Inversion for Schwartz functions, in the notation of this project. -/
private lemma fourierTransform_fourierInv {d : ℕ} (ψ : SchwartzMap (Space d) ℂ) (ξ : Space d) :
    fourierTransform (fun x => (FourierTransformInv.fourierInv ψ : SchwartzMap (Space d) ℂ) x) ξ
      = ψ ξ := by
  have h1 := fourierTransform_eq
    (fun x => (FourierTransformInv.fourierInv ψ : SchwartzMap (Space d) ℂ) x)
  rw [h1]
  have h2 := congrFun (SchwartzMap.fourier_coe
    (FourierTransformInv.fourierInv ψ : SchwartzMap (Space d) ℂ)) ξ
  refine Eq.trans h2.symm ?_
  rw [FourierTransform.fourier_fourierInv_eq]

private lemma invFourierTransform_fourier {d : ℕ} (g : SchwartzMap (Space d) ℂ) (x : Space d) :
    invFourierTransform (fourierTransform (fun y => g y)) x = g x := by
  have h1 : fourierTransform (fun y => g y) =
      fun ξ => (FourierTransform.fourier g : SchwartzMap (Space d) ℂ) ξ := by
    rw [fourierTransform_eq]
    exact (SchwartzMap.fourier_coe g).symm
  rw [h1, invFourierTransform_eq]
  have h2 := congrFun (SchwartzMap.fourierInv_coe
    (FourierTransform.fourier g : SchwartzMap (Space d) ℂ)) x
  refine Eq.trans h2.symm ?_
  rw [FourierTransform.fourierInv_fourier_eq]

/-- The averaging operator `h ↦ ∫ k(y) h(· - r y) dy`. -/
private def avgOp {d : ℕ} (k : Space d → ℂ) (r : ℝ) (h : Space d → ℂ) (x : Space d) : ℂ :=
  ∫ y : Space d, k y * h (x - r • y)

private lemma ePhase_add (s t : ℝ) : ePhase (s + t) = ePhase s * ePhase t := by
  unfold ePhase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- `ℱ⁻¹[k̂(r ·) G] = ∫ k(y) ℱ⁻¹[G](· - r y) dy`. -/
private lemma invFourierTransform_mul_eq_avgOp {d : ℕ} (k : SchwartzMap (Space d) ℂ) (r : ℝ)
    {G : Space d → ℂ} (hG : Integrable G volume) (x : Space d) :
    invFourierTransform (fun ξ => fourierTransform (fun y => k y) (r • ξ) * G ξ) x =
      avgOp (fun y => k y) r (invFourierTransform G) x := by
  have hint : Integrable (Function.uncurry fun (y : Space d) (ξ : Space d) =>
      ePhase (inner ℝ (x - r • y) ξ) * (k y * G ξ)) (volume.prod volume) := by
    have h1 : Integrable (fun z : Space d × Space d => k z.1 * G z.2) (volume.prod volume) :=
      k.integrable.mul_prod hG
    have hc : Continuous fun z : Space d × Space d => (inner ℝ (x - r • z.1) z.2 : ℝ) := by
      fun_prop
    have h2 := h1.bdd_mul (f := fun z : Space d × Space d => ePhase (inner ℝ (x - r • z.1) z.2))
      (c := 1) (continuous_ePhase.comp hc).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => (norm_ePhase _).le)
    exact h2
  have hswap : (∫ y : Space d, ∫ ξ : Space d,
      ePhase (inner ℝ (x - r • y) ξ) * (k y * G ξ)) =
      ∫ ξ : Space d, ∫ y : Space d, ePhase (inner ℝ (x - r • y) ξ) * (k y * G ξ) :=
    integral_integral_swap hint
  have hL : avgOp (fun y => k y) r (invFourierTransform G) x =
      ∫ y : Space d, ∫ ξ : Space d, ePhase (inner ℝ (x - r • y) ξ) * (k y * G ξ) := by
    unfold avgOp invFourierTransform
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    show k y * ∫ ξ : Space d, G ξ * ePhase (inner ℝ (x - r • y) ξ) = _
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    show k y * (G ξ * ePhase (inner ℝ (x - r • y) ξ)) =
      ePhase (inner ℝ (x - r • y) ξ) * (k y * G ξ)
    ring
  rw [hL, hswap]
  unfold invFourierTransform fourierTransform
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  show (∫ y : Space d, k y * ePhase (-inner ℝ y (r • ξ))) * G ξ * ePhase (inner ℝ x ξ) =
    ∫ y : Space d, ePhase (inner ℝ (x - r • y) ξ) * (k y * G ξ)
  rw [mul_assoc, ← integral_mul_const]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  have he : (inner ℝ (x - r • y) ξ : ℝ) = -inner ℝ y (r • ξ) + inner ℝ x ξ := by
    rw [inner_sub_left, real_inner_smul_left, real_inner_smul_right]
    ring
  show k y * ePhase (-inner ℝ y (r • ξ)) * (G ξ * ePhase (inner ℝ x ξ)) =
    ePhase (inner ℝ (x - r • y) ξ) * (k y * G ξ)
  rw [he, ePhase_add]
  ring

/-- **Young's inequality** `‖∫ k(y) h(· - r y) dy‖_q ≤ ‖k‖_1 ‖h‖_q`, as lower integrals. -/
private lemma lintegral_avgOp_rpow_le {d : ℕ} {k h : Space d → ℂ} (hk : Continuous k)
    (hh : StronglyMeasurable h) (r : ℝ) {q : ℝ} (hq : 1 < q) :
    ∫⁻ x : Space d, ‖avgOp k r h x‖ₑ ^ q ≤
      (∫⁻ y : Space d, ‖k y‖ₑ) ^ q * ∫⁻ x : Space d, ‖h x‖ₑ ^ q := by
  have hq0 : 0 < q := by linarith
  have hpq : (Real.conjExponent q).HolderConjugate q := (Real.HolderConjugate.conjExponent hq).symm
  set p := Real.conjExponent q with hp
  have hp0 : 0 < p := hpq.pos
  have hkm : Measurable fun y : Space d => ‖k y‖ₑ := hk.measurable.enorm
  have hhm : Measurable fun y : Space d => ‖h y‖ₑ := hh.measurable.enorm
  have hsum : 1 / p + 1 / q = 1 := by
    have := hpq.inv_add_inv_eq_one
    simpa [one_div] using this
  have hpt : ∀ x : Space d, ‖avgOp k r h x‖ₑ ^ q ≤
      (∫⁻ y : Space d, ‖k y‖ₑ) ^ (q / p) *
        ∫⁻ y : Space d, ‖k y‖ₑ * ‖h (x - r • y)‖ₑ ^ q := by
    intro x
    have hxm : Measurable fun y : Space d => ‖h (x - r • y)‖ₑ :=
      hhm.comp (by fun_prop : Measurable fun y : Space d => x - r • y)
    have h1 : ‖avgOp k r h x‖ₑ ≤ ∫⁻ y : Space d, ‖k y‖ₑ * ‖h (x - r • y)‖ₑ := by
      unfold avgOp
      refine (enorm_integral_le_lintegral_enorm _).trans (le_of_eq ?_)
      exact lintegral_congr fun y => enorm_mul _ _
    have h2 : ∫⁻ y : Space d, ‖k y‖ₑ * ‖h (x - r • y)‖ₑ ≤
        (∫⁻ y : Space d, (‖k y‖ₑ ^ (1 / p)) ^ p) ^ (1 / p) *
          (∫⁻ y : Space d, (‖k y‖ₑ ^ (1 / q) * ‖h (x - r • y)‖ₑ) ^ q) ^ (1 / q) := by
      refine le_trans (le_of_eq ?_) (ENNReal.lintegral_mul_le_Lp_mul_Lq volume hpq
        (hkm.pow_const (1 / p)).aemeasurable ((hkm.pow_const (1 / q)).mul hxm).aemeasurable)
      refine lintegral_congr fun y => ?_
      show ‖k y‖ₑ * ‖h (x - r • y)‖ₑ =
        ‖k y‖ₑ ^ (1 / p) * (‖k y‖ₑ ^ (1 / q) * ‖h (x - r • y)‖ₑ)
      rw [← mul_assoc, ← ENNReal.rpow_add_of_nonneg _ _ (one_div_pos.mpr hp0).le
        (one_div_pos.mpr hq0).le, hsum, ENNReal.rpow_one]
    have h3 : ∀ y : Space d, (‖k y‖ₑ ^ (1 / p)) ^ p = ‖k y‖ₑ := fun y => by
      rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
    have h4 : ∀ y : Space d, (‖k y‖ₑ ^ (1 / q) * ‖h (x - r • y)‖ₑ) ^ q =
        ‖k y‖ₑ * ‖h (x - r • y)‖ₑ ^ q := fun y => by
      rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ← ENNReal.rpow_mul,
        one_div_mul_cancel hq0.ne', ENNReal.rpow_one]
    rw [lintegral_congr h3, lintegral_congr h4] at h2
    refine (ENNReal.rpow_le_rpow (h1.trans h2) hq0.le).trans (le_of_eq ?_)
    rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      one_div_mul_cancel hq0.ne', ENNReal.rpow_one, one_div_mul_eq_div]
  have hF : Measurable (Function.uncurry fun (x y : Space d) =>
      ‖k y‖ₑ * ‖h (x - r • y)‖ₑ ^ q) := by
    have h1 : Measurable fun z : Space d × Space d => z.1 - r • z.2 := by fun_prop
    exact (hkm.comp measurable_snd).mul ((hhm.comp h1).pow_const q)
  have hin : ∀ x : Space d, Measurable fun y : Space d => ‖k y‖ₑ * ‖h (x - r • y)‖ₑ ^ q :=
    fun x => hF.comp measurable_prodMk_left
  have hexp : q / p + 1 = q := by
    have h1 : 1 / p = 1 - 1 / q := by linarith
    have h2 : q / p = q * (1 / p) := by ring
    have h3 : q * (1 / q) = 1 := mul_one_div_cancel hq0.ne'
    rw [h2, h1]
    linear_combination -h3
  calc ∫⁻ x : Space d, ‖avgOp k r h x‖ₑ ^ q
      ≤ ∫⁻ x : Space d, (∫⁻ y : Space d, ‖k y‖ₑ) ^ (q / p) *
          ∫⁻ y : Space d, ‖k y‖ₑ * ‖h (x - r • y)‖ₑ ^ q := lintegral_mono hpt
    _ = (∫⁻ y : Space d, ‖k y‖ₑ) ^ (q / p) *
          ∫⁻ x : Space d, ∫⁻ y : Space d, ‖k y‖ₑ * ‖h (x - r • y)‖ₑ ^ q :=
        lintegral_const_mul _ hF.lintegral_prod_right'
    _ = (∫⁻ y : Space d, ‖k y‖ₑ) ^ (q / p) *
          ∫⁻ y : Space d, ∫⁻ x : Space d, ‖k y‖ₑ * ‖h (x - r • y)‖ₑ ^ q := by
        rw [lintegral_lintegral_swap hF.aemeasurable]
    _ = (∫⁻ y : Space d, ‖k y‖ₑ) ^ (q / p) *
          ∫⁻ y : Space d, ‖k y‖ₑ * ∫⁻ x : Space d, ‖h x‖ₑ ^ q := by
        congr 1
        refine lintegral_congr fun y => ?_
        rw [lintegral_const_mul' _ _ enorm_ne_top]
        congr 1
        exact lintegral_sub_right_eq_self (fun x : Space d => ‖h x‖ₑ ^ q) (r • y)
    _ = (∫⁻ y : Space d, ‖k y‖ₑ) ^ (q / p) * (∫⁻ y : Space d, ‖k y‖ₑ) *
          ∫⁻ x : Space d, ‖h x‖ₑ ^ q := by
        rw [lintegral_mul_const _ hkm, mul_assoc]
    _ = (∫⁻ y : Space d, ‖k y‖ₑ) ^ q * ∫⁻ x : Space d, ‖h x‖ₑ ^ q := by
        congr 1
        have h1 := ENNReal.rpow_add_of_nonneg (x := ∫⁻ y : Space d, ‖k y‖ₑ) (q / p) 1
          (div_pos hq0 hp0).le zero_le_one
        rw [hexp, ENNReal.rpow_one] at h1
        exact h1.symm

private lemma eLpNorm_eq_lintegral {d : ℕ} {F : Space d → ℂ} (hF : StronglyMeasurable F)
    {q : ℝ} (hq : 0 < q) :
    eLpNorm F (ENNReal.ofReal q) volume = (∫⁻ x : Space d, ‖F x‖ₑ ^ q) ^ (1 / q) := by
  have hne : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr hq).ne'
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hne ENNReal.ofReal_ne_top hF.aestronglyMeasurable,
    ENNReal.toReal_ofReal hq.le]

private lemma eLpNorm_rpow_eq_lintegral {d : ℕ} {F : Space d → ℂ} (hF : StronglyMeasurable F)
    {q : ℝ} (hq : 0 < q) :
    eLpNorm F (ENNReal.ofReal q) volume ^ q = ∫⁻ x : Space d, ‖F x‖ₑ ^ q := by
  rw [eLpNorm_eq_lintegral hF hq, ← ENNReal.rpow_mul, one_div_mul_cancel hq.ne',
    ENNReal.rpow_one]

private lemma eLpNorm_multiplier_le {d : ℕ} (k : SchwartzMap (Space d) ℂ) (r : ℝ)
    {G : Space d → ℂ} (hG : Integrable G volume) (hGm : StronglyMeasurable G)
    {q : ℝ} (hq : 1 < q) :
    eLpNorm (invFourierTransform
        (fun ξ => fourierTransform (fun y => k y) (r • ξ) * G ξ)) (ENNReal.ofReal q) volume ≤
      (∫⁻ y : Space d, ‖k y‖ₑ) * eLpNorm (invFourierTransform G) (ENNReal.ofReal q) volume := by
  have hq0 : 0 < q := by linarith
  have hm1 : StronglyMeasurable
      (fun ξ : Space d => fourierTransform (fun y => k y) (r • ξ) * G ξ) :=
    ((stronglyMeasurable_fourierTransform_schwartz k).comp_measurable
      (measurable_const_smul r)).mul hGm
  have hGi := stronglyMeasurable_invFourierTransform hGm
  have h1 : (∫⁻ x : Space d, ‖invFourierTransform
      (fun ξ => fourierTransform (fun y => k y) (r • ξ) * G ξ) x‖ₑ ^ q) ≤
      (∫⁻ y : Space d, ‖k y‖ₑ) ^ q * ∫⁻ x : Space d, ‖invFourierTransform G x‖ₑ ^ q := by
    refine le_trans (le_of_eq (lintegral_congr fun x => ?_))
      (lintegral_avgOp_rpow_le k.continuous hGi r hq)
    rw [invFourierTransform_mul_eq_avgOp k r hG x]
  rw [eLpNorm_eq_lintegral (stronglyMeasurable_invFourierTransform hm1) hq0,
    eLpNorm_eq_lintegral hGi hq0]
  refine (ENNReal.rpow_le_rpow h1 (one_div_pos.mpr hq0).le).trans (le_of_eq ?_)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.mpr hq0).le, ← ENNReal.rpow_mul,
    mul_one_div_cancel hq0.ne', ENNReal.rpow_one]

private lemma lintegral_enorm_schwartz_lt_top {d : ℕ} (k : SchwartzMap (Space d) ℂ) :
    ∫⁻ y : Space d, ‖k y‖ₑ < ⊤ := by
  have h : Integrable (fun y : Space d => k y) volume := k.integrable
  rw [← ofReal_integral_norm_eq_lintegral_enorm h]
  exact ENNReal.ofReal_lt_top

/-! ### Sums of symbols -/

private lemma invFourierTransform_const_mul {d : ℕ} (c : ℂ) (G : Space d → ℂ) :
    invFourierTransform (fun ξ => c * G ξ) = c • invFourierTransform G := by
  funext x
  show (∫ ξ : Space d, c * G ξ * ePhase (inner ℝ x ξ)) =
    c * ∫ ξ : Space d, G ξ * ePhase (inner ℝ x ξ)
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  show c * G ξ * ePhase (inner ℝ x ξ) = c * (G ξ * ePhase (inner ℝ x ξ))
  ring

private lemma integrable_mul_ePhase {d : ℕ} {G : Space d → ℂ} (hG : Integrable G volume)
    (x : Space d) : Integrable (fun ξ : Space d => G ξ * ePhase (inner ℝ x ξ)) volume := by
  have hin : Continuous (fun ξ : Space d => (inner ℝ x ξ : ℝ)) := by fun_prop
  exact hG.mul_bdd (c := 1) (continuous_ePhase.comp hin).aestronglyMeasurable
    (Filter.Eventually.of_forall fun z => (norm_ePhase _).le)

/-- The triangle inequality for `ℱ⁻¹` of a dominated series of symbols. -/
private lemma eLpNorm_invFourierTransform_hasSum_le {d : ℕ} {q : ℝ} (hq : 1 ≤ q)
    {G : ℕ → Space d → ℂ} {S : Space d → ℂ} {c : ℕ → ℝ} {h : Space d → ℝ}
    (hGm : ∀ j, StronglyMeasurable (G j)) (hSm : StronglyMeasurable S)
    (hc : Summable c) (hc0 : ∀ j, 0 ≤ c j) (hh : Integrable h volume) (hh0 : ∀ ξ, 0 ≤ h ξ)
    (hb : ∀ j ξ, ‖G j ξ‖ ≤ c j * h ξ) (hs : ∀ ξ, HasSum (fun j => G j ξ) (S ξ)) :
    eLpNorm (invFourierTransform S) (ENNReal.ofReal q) volume ≤
      ∑' j, eLpNorm (invFourierTransform (G j)) (ENNReal.ofReal q) volume := by
  have hGi : ∀ j, Integrable (G j) volume := fun j =>
    (hh.const_mul (c j)).mono' (hGm j).aestronglyMeasurable
      (Filter.Eventually.of_forall (hb j))
  have hpart : ∀ (n : ℕ) (x : Space d),
      (∑ j ∈ Finset.range n, invFourierTransform (G j)) x =
        ∫ ξ : Space d, ∑ j ∈ Finset.range n, G j ξ * ePhase (inner ℝ x ξ) := by
    intro n x
    rw [Finset.sum_apply, integral_finsetSum _ fun j _ => integrable_mul_ePhase (hGi j) x]
    rfl
  have hq1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := by
    rw [ENNReal.one_le_ofReal]
    exact hq
  have hlim : ∀ x : Space d, Filter.Tendsto
      (fun n : ℕ => (∑ j ∈ Finset.range n, invFourierTransform (G j)) x) Filter.atTop
      (nhds (invFourierTransform S x)) := by
    intro x
    simp only [hpart]
    unfold invFourierTransform
    refine tendsto_integral_of_dominated_convergence (fun ξ => (∑' j, c j) * h ξ)
      (fun n => ?_) (hh.const_mul _) (fun n => Filter.Eventually.of_forall fun ξ => ?_)
      (Filter.Eventually.of_forall fun ξ => ?_)
    · exact (integrable_finsetSum _ fun j _ =>
        integrable_mul_ePhase (hGi j) x).aestronglyMeasurable
    · calc ‖∑ j ∈ Finset.range n, G j ξ * ePhase (inner ℝ x ξ)‖
          ≤ ∑ j ∈ Finset.range n, ‖G j ξ * ePhase (inner ℝ x ξ)‖ := norm_sum_le _ _
        _ ≤ ∑ j ∈ Finset.range n, c j * h ξ := by
            refine Finset.sum_le_sum fun j _ => ?_
            rw [norm_mul, norm_ePhase, mul_one]
            exact hb j ξ
        _ = (∑ j ∈ Finset.range n, c j) * h ξ := (Finset.sum_mul _ _ _).symm
        _ ≤ (∑' j, c j) * h ξ :=
            mul_le_mul_of_nonneg_right (hc.sum_le_tsum _ fun j _ => hc0 j) (hh0 ξ)
    · exact ((hs ξ).mul_right (ePhase (inner ℝ x ξ))).tendsto_sum_nat
  have hSn : ∀ n : ℕ, AEStronglyMeasurable
      (∑ j ∈ Finset.range n, invFourierTransform (G j)) volume := fun n =>
    Finset.aestronglyMeasurable_sum _ fun j _ =>
      (stronglyMeasurable_invFourierTransform (hGm j)).aestronglyMeasurable
  refine (Lp.eLpNorm_lim_le_liminf_eLpNorm hSn _
    (stronglyMeasurable_invFourierTransform hSm).aestronglyMeasurable
    (Filter.Eventually.of_forall hlim)).trans ?_
  refine Filter.liminf_le_of_frequently_le' (Filter.Frequently.of_forall fun n => ?_)
  exact (eLpNorm_sum_le hq1).trans (ENNReal.sum_le_tsum _)

/-! ### Part 2: `besovNorm ≤ C₂ * sobolevNorm` via Marcinkiewicz truncation -/

private lemma hasCompactSupport_lowSymbol {d : ℕ} (part : RadialDyadicPartition d) :
    HasCompactSupport (lowSymbol part) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Space d) 2) ?_
  intro ξ hξ
  rw [mem_closedBall_zero_iff]
  by_contra h
  exact Function.mem_support.mp hξ (lowSymbol_eq_zero part (not_le.mp h).le)

private lemma contDiff_lowSymbol {d : ℕ} (part : RadialDyadicPartition d) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (lowSymbol part) := by
  rw [contDiff_iff_contDiffAt]
  intro ξ
  by_cases h : ‖ξ‖ < 3
  · have hev : lowSymbol part =ᶠ[nhds ξ]
        fun y => 1 - part.η ((2 : ℝ) ^ (-1 : ℤ) • y) - part.η ((2 : ℝ) ^ (-2 : ℤ) • y) := by
      have hopen : IsOpen (Metric.ball (0 : Space d) 3) := Metric.isOpen_ball
      have hmem : Metric.ball (0 : Space d) 3 ∈ nhds ξ :=
        hopen.mem_nhds (by simpa [Metric.mem_ball, dist_zero_right] using h)
      filter_upwards [hmem] with y hy
      rw [Metric.mem_ball, dist_zero_right] at hy
      have htsum : ∑' j : ℕ, part.η ((2 : ℝ) ^ (-((j + 1 : ℕ) : ℤ)) • y) =
          part.η ((2 : ℝ) ^ (-1 : ℤ) • y) + part.η ((2 : ℝ) ^ (-2 : ℤ) • y) := by
        have hzero : ∀ j : ℕ, j ∉ ({0, 1} : Finset ℕ) →
            part.η ((2 : ℝ) ^ (-((j + 1 : ℕ) : ℤ)) • y) = 0 := by
          intro j hj
          have hj2 : 2 ≤ j := by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
            omega
          apply eta_eq_zero_of_norm_le
          rw [norm_two_zpow_smul]
          have h1 : (2 : ℝ) ^ (-((j + 1 : ℕ) : ℤ)) ≤ (2 : ℝ) ^ (-3 : ℤ) :=
            zpow_le_zpow_right₀ (by norm_num) (by omega)
          have h2 : (2 : ℝ) ^ (-3 : ℤ) = 1 / 8 := by norm_num
          rw [h2] at h1
          nlinarith [norm_nonneg y]
        rw [tsum_eq_sum hzero]
        simp [Finset.sum_pair (by norm_num : (0 : ℕ) ≠ 1)]
      unfold lowSymbol
      rw [htsum]
      ring
    have hs1 : ContDiff ℝ (∞ : WithTop ℕ∞) (fun y : Space d => part.η ((2 : ℝ) ^ (-1 : ℤ) • y)) :=
      part.smooth.comp (contDiff_const_smul _)
    have hs2 : ContDiff ℝ (∞ : WithTop ℕ∞) (fun y : Space d => part.η ((2 : ℝ) ^ (-2 : ℤ) • y)) :=
      part.smooth.comp (contDiff_const_smul _)
    have hs : ContDiff ℝ (∞ : WithTop ℕ∞)
        (fun y : Space d => 1 - part.η ((2 : ℝ) ^ (-1 : ℤ) • y) - part.η ((2 : ℝ) ^ (-2 : ℤ) • y)) :=
      (contDiff_const.sub hs1).sub hs2
    exact hs.contDiffAt.congr_of_eventuallyEq hev
  · have h2 : 2 < ‖ξ‖ := by linarith [not_lt.mp h]
    have hev : lowSymbol part =ᶠ[nhds ξ] fun _ => 0 := by
      have hopen : IsOpen {y : Space d | 2 < ‖y‖} := isOpen_lt continuous_const continuous_norm
      filter_upwards [hopen.mem_nhds h2] with y hy
      exact lowSymbol_eq_zero part hy.le
    exact contDiffAt_const.congr_of_eventuallyEq hev

private def sobolevWeight {d : ℕ} (s : ℝ) (ξ : Space d) : ℂ :=
  (((1 + 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)

private lemma sobolevWeight_pos {d : ℕ} (ξ : Space d) :
    0 < 1 + 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 := by positivity

private lemma contDiff_sobolevWeight {d : ℕ} (s : ℝ) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (sobolevWeight (d := d) s) := by
  have hinner : ContDiff ℝ (∞ : WithTop ℕ∞) (fun ξ : Space d => 1 + 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) :=
    contDiff_const.add (contDiff_const.mul contDiff_norm_sq)
  have hreal : ContDiff ℝ (∞ : WithTop ℕ∞)
      (fun ξ : Space d => (1 + 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) ^ (s / 2)) := by
    rw [contDiff_iff_contDiffAt]
    intro ξ
    have hrpow : ContDiffAt ℝ (∞ : WithTop ℕ∞) (fun t : ℝ => t ^ (s / 2))
        (1 + 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) :=
      contDiffAt_infty.mpr fun _ => Real.contDiffAt_rpow_const (Or.inl (sobolevWeight_pos ξ).ne')
    exact hrpow.comp ξ hinner.contDiffAt
  exact Complex.ofRealCLM.contDiff.comp hreal

private lemma sobolevWeight_neg_mul {d : ℕ} (s : ℝ) (ξ : Space d) :
    sobolevWeight (-s) ξ * sobolevWeight s ξ = 1 := by
  unfold sobolevWeight
  rw [← Complex.ofReal_mul, ← Real.rpow_add (sobolevWeight_pos ξ)]
  have h : -s / 2 + s / 2 = 0 := by ring
  rw [h, Real.rpow_zero, Complex.ofReal_one]

private lemma integrable_sobolevWeight_mul_fourier {d : ℕ} (s : ℝ) (f : SchwartzMap (Space d) ℂ) :
    Integrable (fun ξ : Space d => sobolevWeight s ξ * fourierTransform (fun x => f x) ξ) volume := by
  obtain ⟨g, hg⟩ := exists_schwartz_fourierTransform f
  have hsm : StronglyMeasurable (fun ξ : Space d => sobolevWeight s ξ * g ξ) :=
    (contDiff_sobolevWeight s).continuous.stronglyMeasurable.mul g.continuous.stronglyMeasurable
  set N : ℕ := Nat.ceil |s| with hN
  have hNge : |s| ≤ (N : ℝ) := Nat.le_ceil |s|
  have hC : ∃ C : ℝ, 0 < C ∧ ∀ ξ : Space d, ‖sobolevWeight s ξ‖ ≤ C * (1 + ‖ξ‖) ^ N := by
    refine ⟨(1 + 4 * Real.pi ^ 2) ^ (|s| / 2 + 1), by positivity, fun ξ => ?_⟩
    unfold sobolevWeight
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (sobolevWeight_pos ξ).le _)]
    have h1 : 1 ≤ 1 + 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 := by
      have : 0 ≤ 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 := by positivity
      linarith
    have h2 : (1 + 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) ^ (s / 2) ≤
        (1 + 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) ^ (|s| / 2) := by
      refine Real.rpow_le_rpow_of_exponent_le h1 ?_
      linarith [le_abs_self s]
    have h3 : 1 + 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 ≤ (1 + 4 * Real.pi ^ 2) * (1 + ‖ξ‖) ^ 2 := by
      have hnn : 0 ≤ ‖ξ‖ := norm_nonneg ξ
      have hpi : 0 ≤ 4 * Real.pi ^ 2 := by positivity
      nlinarith
    have h4 : (1 + 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) ^ (|s| / 2) ≤
        ((1 + 4 * Real.pi ^ 2) * (1 + ‖ξ‖) ^ 2) ^ (|s| / 2) :=
      Real.rpow_le_rpow (sobolevWeight_pos ξ).le h3 (by positivity)
    rw [Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_natCast (1 + ‖ξ‖) 2, ← Real.rpow_mul (by positivity)] at h4
    have h5 : ((2 : ℕ) : ℝ) * (|s| / 2) = |s| := by push_cast; ring
    rw [h5] at h4
    have h6 : (1 + ‖ξ‖) ^ |s| ≤ (1 + ‖ξ‖) ^ (N : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg ξ]) hNge
    rw [Real.rpow_natCast] at h6
    have h7 : (1 + 4 * Real.pi ^ 2) ^ (|s| / 2) ≤ (1 + 4 * Real.pi ^ 2) ^ (|s| / 2 + 1) :=
      Real.rpow_le_rpow_of_exponent_le (by nlinarith [sq_nonneg Real.pi] : (1 : ℝ) ≤ 1 + 4 * Real.pi ^ 2) (by linarith)
    exact (h2.trans h4).trans (mul_le_mul h7 h6 (by positivity) (by positivity))
  obtain ⟨C, _, hC⟩ := hC
  have hdom : Integrable (fun ξ : Space d => C * ((1 + ‖ξ‖) ^ N * ‖g ξ‖)) volume := by
    have h1 := g.integrable_pow_mul volume N
    have h2 : Integrable (fun ξ : Space d => (2 : ℝ) ^ N * (‖g ξ‖ + ‖ξ‖ ^ N * ‖g ξ‖)) volume :=
      (g.integrable.norm.add h1).const_mul _
    refine (h2.const_mul C).mono' (by fun_prop) (Filter.Eventually.of_forall fun ξ => ?_)
    have hnn : 0 ≤ ‖ξ‖ := norm_nonneg ξ
    have hgn : 0 ≤ ‖g ξ‖ := norm_nonneg _
    have hpow : (1 + ‖ξ‖) ^ N ≤ (2 : ℝ) ^ N * (1 + ‖ξ‖ ^ N) := by
      rcases le_total ‖ξ‖ 1 with hle | hge
      · calc (1 + ‖ξ‖) ^ N ≤ (2 : ℝ) ^ N := pow_le_pow_left₀ (by positivity) (by linarith) N
          _ = (2 : ℝ) ^ N * 1 := (mul_one _).symm
          _ ≤ (2 : ℝ) ^ N * (1 + ‖ξ‖ ^ N) := by gcongr; linarith [pow_nonneg hnn N]
      · calc (1 + ‖ξ‖) ^ N ≤ (2 * ‖ξ‖) ^ N := pow_le_pow_left₀ (by positivity) (by linarith) N
          _ = (2 : ℝ) ^ N * ‖ξ‖ ^ N := mul_pow 2 ‖ξ‖ N
          _ ≤ (2 : ℝ) ^ N * (1 + ‖ξ‖ ^ N) := by gcongr; linarith
    rw [Real.norm_of_nonneg (by positivity)]
    have hC0 : 0 ≤ C := by
      have := (norm_nonneg (sobolevWeight s (0 : Space d))).trans (hC 0)
      simpa using this
    nlinarith [mul_le_mul_of_nonneg_right hpow hgn]
  have hint_g : Integrable (fun ξ : Space d => sobolevWeight s ξ * g ξ) volume := by
    refine hdom.mono' hsm.aestronglyMeasurable (Filter.Eventually.of_forall fun ξ => ?_)
    rw [norm_mul]
    calc ‖sobolevWeight s ξ‖ * ‖g ξ‖ ≤ (C * (1 + ‖ξ‖) ^ N) * ‖g ξ‖ :=
          mul_le_mul_of_nonneg_right (hC ξ) (norm_nonneg _)
      _ = C * ((1 + ‖ξ‖) ^ N * ‖g ξ‖) := by ring
  exact hint_g.congr (Filter.Eventually.of_forall fun ξ => by dsimp only; rw [hg ξ])

/-- Low-frequency piece `‖P₀ f‖_q ≤ C₀ ‖f‖_{L^q_s}` for `q > 1`. -/
private lemma besov_piece_zero_le_sobolev (d : ℕ) (part : RadialDyadicPartition d)
    (s q : ℝ) (hq : 1 < q) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : SchwartzMap (Space d) ℂ,
      eLpNorm (inhomLPPiece part 0 f) (ENNReal.ofReal q) volume ≤
        ENNReal.ofReal C * sobolevNorm s q f := by
  have hψ_cpt : HasCompactSupport (fun ξ : Space d => lowSymbol part ξ * sobolevWeight (-s) ξ) :=
    (hasCompactSupport_lowSymbol part).mul_right
  have hψ_sm : ContDiff ℝ (∞ : WithTop ℕ∞)
      (fun ξ : Space d => lowSymbol part ξ * sobolevWeight (-s) ξ) :=
    (contDiff_lowSymbol part).mul (contDiff_sobolevWeight (-s))
  let ψ : SchwartzMap (Space d) ℂ := hψ_cpt.toSchwartzMap hψ_sm
  let k : SchwartzMap (Space d) ℂ := FourierTransformInv.fourierInv ψ
  have hk_lt : ∫⁻ y : Space d, ‖k y‖ₑ < ⊤ := lintegral_enorm_schwartz_lt_top k
  set C : ℝ := (∫⁻ y : Space d, ‖k y‖ₑ).toReal + 1 with hCdef
  refine ⟨C, by positivity, fun f => ?_⟩
  let G : Space d → ℂ := fun ξ => sobolevWeight s ξ * fourierTransform (fun x => f x) ξ
  have hGi : Integrable G volume := integrable_sobolevWeight_mul_fourier s f
  have hGm : StronglyMeasurable G :=
    (contDiff_sobolevWeight s).continuous.stronglyMeasurable.mul
      (stronglyMeasurable_fourierTransform_schwartz f)
  have heq : inhomLPPiece part 0 f =
      invFourierTransform (fun ξ => fourierTransform (fun y => k y) ((1 : ℝ) • ξ) * G ξ) := by
    funext x
    unfold inhomLPPiece
    rw [if_pos rfl]
    unfold invFourierTransform
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    dsimp only
    rw [one_smul, fourierTransform_fourierInv ψ ξ]
    show (lowSymbol part ξ * fourierTransform (fun x => f x) ξ) * ePhase (inner ℝ x ξ) =
      (lowSymbol part ξ * sobolevWeight (-s) ξ) *
        (sobolevWeight s ξ * fourierTransform (fun x => f x) ξ) * ePhase (inner ℝ x ξ)
    have hmul := sobolevWeight_neg_mul s ξ
    calc (lowSymbol part ξ * fourierTransform (fun x => f x) ξ) * ePhase (inner ℝ x ξ)
        = lowSymbol part ξ * 1 * fourierTransform (fun x => f x) ξ * ePhase (inner ℝ x ξ) := by ring
      _ = lowSymbol part ξ * (sobolevWeight (-s) ξ * sobolevWeight s ξ) *
            fourierTransform (fun x => f x) ξ * ePhase (inner ℝ x ξ) := by rw [hmul]
      _ = _ := by ring
  rw [heq]
  refine (eLpNorm_multiplier_le k 1 hGi hGm hq).trans ?_
  refine mul_le_mul' ?_ le_rfl
  rw [← ENNReal.ofReal_toReal hk_lt.ne]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-- `L¹` Young inequality for `avgOp`. -/
private lemma lintegral_avgOp_one_le {d : ℕ} {k h : Space d → ℂ} (hk : Continuous k)
    (hh : StronglyMeasurable h) (r : ℝ) :
    ∫⁻ x : Space d, ‖avgOp k r h x‖ₑ ≤
      (∫⁻ y : Space d, ‖k y‖ₑ) * ∫⁻ x : Space d, ‖h x‖ₑ := by
  have hkm : Measurable fun y : Space d => ‖k y‖ₑ := hk.measurable.enorm
  have hhm : Measurable fun y : Space d => ‖h y‖ₑ := hh.measurable.enorm
  have hF : Measurable (Function.uncurry fun (x y : Space d) =>
      ‖k y‖ₑ * ‖h (x - r • y)‖ₑ) := by
    have h1 : Measurable fun z : Space d × Space d => z.1 - r • z.2 := by fun_prop
    exact (hkm.comp measurable_snd).mul (hhm.comp h1)
  calc ∫⁻ x : Space d, ‖avgOp k r h x‖ₑ
      ≤ ∫⁻ x : Space d, ∫⁻ y : Space d, ‖k y‖ₑ * ‖h (x - r • y)‖ₑ := by
        refine lintegral_mono fun x => ?_
        unfold avgOp
        refine (enorm_integral_le_lintegral_enorm _).trans (le_of_eq ?_)
        exact lintegral_congr fun y => enorm_mul _ _
    _ = ∫⁻ y : Space d, ∫⁻ x : Space d, ‖k y‖ₑ * ‖h (x - r • y)‖ₑ :=
        lintegral_lintegral_swap hF.aemeasurable
    _ = ∫⁻ y : Space d, ‖k y‖ₑ * ∫⁻ x : Space d, ‖h x‖ₑ := by
        refine lintegral_congr fun y => ?_
        rw [lintegral_const_mul' _ _ enorm_ne_top]
        congr 1
        exact lintegral_sub_right_eq_self (fun x : Space d => ‖h x‖ₑ) (r • y)
    _ = (∫⁻ y : Space d, ‖k y‖ₑ) * ∫⁻ x : Space d, ‖h x‖ₑ :=
        lintegral_mul_const _ hkm

/-- Dyadic Sobolev multiplier symbol `m_k(ζ) = η(ζ) (2^{-2k} + 4π²‖ζ‖²)^{-s/2}` for `k ≥ 1`. -/
private def dyadicSobolevSymFn {d : ℕ} (part : RadialDyadicPartition d) (s : ℝ) (k : ℕ)
    (ζ : Space d) : ℂ :=
  part.η ζ * ((((2 : ℝ) ^ (-2 * (k : ℤ)) + 4 * Real.pi ^ 2 * ‖ζ‖ ^ 2) ^ (-s / 2) : ℝ) : ℂ)

private lemma hasCompactSupport_dyadicSobolevSymFn {d : ℕ} (part : RadialDyadicPartition d)
    (s : ℝ) (k : ℕ) : HasCompactSupport (dyadicSobolevSymFn part s k) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Space d) 2) ?_
  intro ζ hζ
  rw [mem_closedBall_zero_iff]
  by_contra h
  refine Function.mem_support.mp hζ ?_
  unfold dyadicSobolevSymFn
  rw [eta_eq_zero_of_le_norm part (not_le.mp h).le, zero_mul]

private lemma contDiff_dyadicSobolevSymFn {d : ℕ} (part : RadialDyadicPartition d)
    (s : ℝ) (k : ℕ) : ContDiff ℝ (∞ : WithTop ℕ∞) (dyadicSobolevSymFn part s k) := by
  have hpos : ∀ ζ : Space d, 0 < (2 : ℝ) ^ (-2 * (k : ℤ)) + 4 * Real.pi ^ 2 * ‖ζ‖ ^ 2 := by
    intro ζ; positivity
  have hinner : ContDiff ℝ (∞ : WithTop ℕ∞)
      (fun ζ : Space d => (2 : ℝ) ^ (-2 * (k : ℤ)) + 4 * Real.pi ^ 2 * ‖ζ‖ ^ 2) :=
    contDiff_const.add (contDiff_const.mul contDiff_norm_sq)
  have hreal : ContDiff ℝ (∞ : WithTop ℕ∞)
      (fun ζ : Space d => ((2 : ℝ) ^ (-2 * (k : ℤ)) + 4 * Real.pi ^ 2 * ‖ζ‖ ^ 2) ^ (-s / 2)) := by
    rw [contDiff_iff_contDiffAt]
    intro ζ
    have hrpow : ContDiffAt ℝ (∞ : WithTop ℕ∞) (fun t : ℝ => t ^ (-s / 2))
        ((2 : ℝ) ^ (-2 * (k : ℤ)) + 4 * Real.pi ^ 2 * ‖ζ‖ ^ 2) :=
      contDiffAt_infty.mpr fun _ => Real.contDiffAt_rpow_const (Or.inl (hpos ζ).ne')
    exact hrpow.comp ζ hinner.contDiffAt
  exact part.smooth.mul (Complex.ofRealCLM.contDiff.comp hreal)

private def dyadicSobolevSym {d : ℕ} (part : RadialDyadicPartition d) (s : ℝ) (k : ℕ) :
    SchwartzMap (Space d) ℂ :=
  (hasCompactSupport_dyadicSobolevSymFn part s k).toSchwartzMap
    (contDiff_dyadicSobolevSymFn part s k)

private def dyadicSobolevKernel {d : ℕ} (part : RadialDyadicPartition d) (s : ℝ) (k : ℕ) :
    SchwartzMap (Space d) ℂ :=
  FourierTransformInv.fourierInv (dyadicSobolevSym part s k)

/-- Smooth cutoff `b(ζ) = η(2ζ) + η(ζ) + η(2⁻¹ζ)` equal to `1` on `1/2 < ‖ζ‖ < 2` and supported
in `1/4 < ‖ζ‖ < 4`. -/
private def bumpAnnulus {d : ℕ} (part : RadialDyadicPartition d) (ζ : Space d) : ℂ :=
  part.η ((2 : ℝ) ^ (1 : ℤ) • ζ) + part.η ((2 : ℝ) ^ (0 : ℤ) • ζ) +
    part.η ((2 : ℝ) ^ (-1 : ℤ) • ζ)

private lemma bumpAnnulus_eq_one {d : ℕ} (part : RadialDyadicPartition d) {ζ : Space d}
    (hlo : (1 / 2 : ℝ) < ‖ζ‖) (hhi : ‖ζ‖ < 2) : bumpAnnulus part ζ = 1 := by
  have hζ : ζ ≠ 0 := by intro h; rw [h, norm_zero] at hlo; linarith
  have hzero : ∀ j : ℤ, j ∉ ({-1, 0, 1} : Finset ℤ) → part.η ((2 : ℝ) ^ (-j) • ζ) = 0 := by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    by_cases hpos : 2 ≤ j
    · apply eta_eq_zero_of_norm_le
      rw [norm_two_zpow_smul]
      have h1 : (2 : ℝ) ^ (-j) ≤ (2 : ℝ) ^ (-2 : ℤ) :=
        zpow_le_zpow_right₀ (by norm_num) (by omega)
      have h2 : (2 : ℝ) ^ (-2 : ℤ) = 1 / 4 := by norm_num
      rw [h2] at h1
      nlinarith [norm_nonneg ζ]
    · have hneg : j ≤ -2 := by omega
      apply eta_eq_zero_of_le_norm
      rw [norm_two_zpow_smul]
      have h1 : (4 : ℝ) ≤ (2 : ℝ) ^ (-j) := by
        have h2 : (2 : ℝ) ^ (2 : ℤ) ≤ (2 : ℝ) ^ (-j) :=
          zpow_le_zpow_right₀ (by norm_num) (by omega)
        have h24 : (2 : ℝ) ^ (2 : ℤ) = 4 := by norm_num
        linarith
      nlinarith
  have hsum := (part.partition ζ hζ).tsum_eq
  rw [tsum_eq_sum hzero] at hsum
  have hfin : ∑ j ∈ ({-1, 0, 1} : Finset ℤ), part.η ((2 : ℝ) ^ (-j) • ζ) = bumpAnnulus part ζ := by
    unfold bumpAnnulus
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [neg_neg, neg_zero]
    ring
  rw [← hfin, hsum]

private lemma bumpAnnulus_eq_zero_of_norm_le {d : ℕ} (part : RadialDyadicPartition d) {ζ : Space d}
    (h : ‖ζ‖ ≤ 1 / 4) : bumpAnnulus part ζ = 0 := by
  unfold bumpAnnulus
  have h1 : part.η ((2 : ℝ) ^ (1 : ℤ) • ζ) = 0 := by
    apply eta_eq_zero_of_norm_le; rw [norm_two_zpow_smul]; norm_num; linarith
  have h2 : part.η ((2 : ℝ) ^ (0 : ℤ) • ζ) = 0 := by
    apply eta_eq_zero_of_norm_le; rw [norm_two_zpow_smul]; norm_num; linarith
  have h3 : part.η ((2 : ℝ) ^ (-1 : ℤ) • ζ) = 0 := by
    apply eta_eq_zero_of_norm_le; rw [norm_two_zpow_smul]; norm_num; linarith
  rw [h1, h2, h3]; ring

private lemma bumpAnnulus_eq_zero_of_le_norm {d : ℕ} (part : RadialDyadicPartition d) {ζ : Space d}
    (h : 4 ≤ ‖ζ‖) : bumpAnnulus part ζ = 0 := by
  unfold bumpAnnulus
  have h1 : part.η ((2 : ℝ) ^ (1 : ℤ) • ζ) = 0 := by
    apply eta_eq_zero_of_le_norm; rw [norm_two_zpow_smul]; norm_num; linarith
  have h2 : part.η ((2 : ℝ) ^ (0 : ℤ) • ζ) = 0 := by
    apply eta_eq_zero_of_le_norm; rw [norm_two_zpow_smul]; norm_num; linarith
  have h3 : part.η ((2 : ℝ) ^ (-1 : ℤ) • ζ) = 0 := by
    apply eta_eq_zero_of_le_norm; rw [norm_two_zpow_smul]; norm_num; linarith
  rw [h1, h2, h3]; ring

/-- Uniform `L¹` bound for the dyadic Sobolev kernels `K_k` (`k ≥ 1`) via the binomial series. -/
private lemma uniform_L1_bound_dyadicSobolevKernel (d : ℕ) (part : RadialDyadicPartition d)
    (s : ℝ) :
    ∃ A : ℝ, 0 < A ∧ ∀ k : ℕ, 1 ≤ k →
      ∫⁻ y : Space d, ‖dyadicSobolevKernel part s k y‖ₑ ≤ ENNReal.ofReal A := by
  have ha0_cpt : HasCompactSupport
      (fun ζ : Space d => part.η ζ * (((4 * Real.pi ^ 2 * ‖ζ‖ ^ 2) ^ (-s / 2) : ℝ) : ℂ)) := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Space d) 2) ?_
    intro ζ hζ
    rw [mem_closedBall_zero_iff]
    by_contra h
    exact Function.mem_support.mp hζ (by rw [eta_eq_zero_of_le_norm part (not_le.mp h).le, zero_mul])
  have ha0_sm : ContDiff ℝ (∞ : WithTop ℕ∞)
      (fun ζ : Space d => part.η ζ * (((4 * Real.pi ^ 2 * ‖ζ‖ ^ 2) ^ (-s / 2) : ℝ) : ℂ)) := by
    rw [contDiff_iff_contDiffAt]
    intro ζ
    by_cases h : ‖ζ‖ < 1 / 2
    · have hev : (fun y : Space d => part.η y * (((4 * Real.pi ^ 2 * ‖y‖ ^ 2) ^ (-s / 2) : ℝ) : ℂ))
          =ᶠ[nhds ζ] fun _ => 0 := by
        filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds h] with y hy
        rw [eta_eq_zero_of_norm_le part hy.le, zero_mul]
      exact contDiffAt_const.congr_of_eventuallyEq hev
    · have hne : 4 * Real.pi ^ 2 * ‖ζ‖ ^ 2 ≠ 0 := by
        have h1 : 1 / 2 ≤ ‖ζ‖ := not_lt.mp h
        positivity
      have h1 : ContDiffAt ℝ (∞ : WithTop ℕ∞)
          (fun y : Space d => (4 * Real.pi ^ 2 * ‖y‖ ^ 2) ^ (-s / 2)) ζ := by
        have hrpow : ContDiffAt ℝ (∞ : WithTop ℕ∞) (fun t : ℝ => t ^ (-s / 2))
            (4 * Real.pi ^ 2 * ‖ζ‖ ^ 2) :=
          contDiffAt_infty.mpr fun _ => Real.contDiffAt_rpow_const (Or.inl hne)
        exact hrpow.comp ζ ((contDiff_const (c := 4 * Real.pi ^ 2)).mul contDiff_norm_sq).contDiffAt
      exact part.smooth.contDiffAt.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp ζ h1)
  have hw_cpt : HasCompactSupport
      (fun ζ : Space d => bumpAnnulus part ζ * (((4 * Real.pi ^ 2 * ‖ζ‖ ^ 2)⁻¹ : ℝ) : ℂ)) := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Space d) 4) ?_
    intro ζ hζ
    rw [mem_closedBall_zero_iff]
    by_contra h
    exact Function.mem_support.mp hζ
      (by rw [bumpAnnulus_eq_zero_of_le_norm part (not_le.mp h).le, zero_mul])
  have hw_sm : ContDiff ℝ (∞ : WithTop ℕ∞)
      (fun ζ : Space d => bumpAnnulus part ζ * (((4 * Real.pi ^ 2 * ‖ζ‖ ^ 2)⁻¹ : ℝ) : ℂ)) := by
    have hb_sm : ContDiff ℝ (∞ : WithTop ℕ∞) (bumpAnnulus part) := by
      unfold bumpAnnulus
      exact ((part.smooth.comp (contDiff_const_smul _)).add
        (part.smooth.comp (contDiff_const_smul _))).add
        (part.smooth.comp (contDiff_const_smul _))
    rw [contDiff_iff_contDiffAt]
    intro ζ
    by_cases h : ‖ζ‖ < 1 / 4
    · have hev : (fun y : Space d => bumpAnnulus part y * (((4 * Real.pi ^ 2 * ‖y‖ ^ 2)⁻¹ : ℝ) : ℂ))
          =ᶠ[nhds ζ] fun _ => 0 := by
        filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds h] with y hy
        rw [bumpAnnulus_eq_zero_of_norm_le part hy.le, zero_mul]
      exact contDiffAt_const.congr_of_eventuallyEq hev
    · have hne : 4 * Real.pi ^ 2 * ‖ζ‖ ^ 2 ≠ 0 := by
        have h1 : 1 / 4 ≤ ‖ζ‖ := not_lt.mp h
        positivity
      have h1 : ContDiffAt ℝ (∞ : WithTop ℕ∞)
          (fun y : Space d => (4 * Real.pi ^ 2 * ‖y‖ ^ 2)⁻¹) ζ :=
        (contDiff_const.mul contDiff_norm_sq).contDiffAt.inv hne
      exact hb_sm.contDiffAt.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp ζ h1)
  let a0 : SchwartzMap (Space d) ℂ := ha0_cpt.toSchwartzMap ha0_sm
  let w : SchwartzMap (Space d) ℂ := hw_cpt.toSchwartzMap hw_sm
  let Ka : SchwartzMap (Space d) ℂ := FourierTransformInv.fourierInv a0
  let Kw : SchwartzMap (Space d) ℂ := FourierTransformInv.fourierInv w
  have hKa_lt : ∫⁻ y : Space d, ‖Ka y‖ₑ < ⊤ := lintegral_enorm_schwartz_lt_top Ka
  have hKw_lt : ∫⁻ y : Space d, ‖Kw y‖ₑ < ⊤ := lintegral_enorm_schwartz_lt_top Kw
  set Aa : ℝ := (∫⁻ y : Space d, ‖Ka y‖ₑ).toReal with hAa
  set Mw : ℝ := (∫⁻ y : Space d, ‖Kw y‖ₑ).toReal with hMw
  have hAa0 : 0 ≤ Aa := ENNReal.toReal_nonneg
  have hMw0 : 0 ≤ Mw := ENNReal.toReal_nonneg
  -- Bound on `L¹` norm of `ℱ⁻¹[a0 * w^n]` by induction using `L¹` Young
  have hpow_L1 : ∀ n : ℕ,
      ∫⁻ y : Space d, ‖invFourierTransform (fun ζ => a0 ζ * (w ζ) ^ n) y‖ₑ ≤
        ENNReal.ofReal (Aa * Mw ^ n) := by
    intro n
    induction n with
    | zero =>
      have heq : invFourierTransform (fun ζ => a0 ζ * (w ζ) ^ 0) = fun y => Ka y := by
        funext y
        simp only [pow_zero, mul_one, invFourierTransform_eq]
        exact (congrFun (SchwartzMap.fourierInv_coe a0) y).symm
      rw [heq, pow_zero, mul_one, hAa, ENNReal.ofReal_toReal hKa_lt.ne]
    | succ n ih =>
      have hGint : Integrable (fun ζ : Space d => a0 ζ * (w ζ) ^ n) volume := by
        have hbd : ∃ M : ℝ, ∀ ζ, ‖(w ζ) ^ n‖ ≤ M := by
          obtain ⟨M0, hM0⟩ := w.continuous.bounded_above_of_compact_support hw_cpt
          refine ⟨(max M0 0) ^ n, fun ζ => ?_⟩
          rw [norm_pow]
          exact pow_le_pow_left₀ (norm_nonneg _) ((hM0 ζ).trans (le_max_left _ _)) n
        obtain ⟨M, hM⟩ := hbd
        exact a0.integrable.mul_bdd (c := M) (w.continuous.pow n).aestronglyMeasurable
          (Filter.Eventually.of_forall hM)
      have hGsm : StronglyMeasurable (fun ζ : Space d => a0 ζ * (w ζ) ^ n) :=
        a0.continuous.stronglyMeasurable.mul (w.continuous.pow n).stronglyMeasurable
      have heq : invFourierTransform (fun ζ => a0 ζ * (w ζ) ^ (n + 1)) =
          avgOp (fun y => Kw y) 1 (invFourierTransform (fun ζ => a0 ζ * (w ζ) ^ n)) := by
        funext y
        rw [← invFourierTransform_mul_eq_avgOp Kw 1 hGint y]
        unfold invFourierTransform
        refine integral_congr_ae (Filter.Eventually.of_forall fun ζ => ?_)
        dsimp only
        rw [one_smul, fourierTransform_fourierInv w ζ, pow_succ']
        ring
      rw [heq]
      refine (lintegral_avgOp_one_le Kw.continuous (stronglyMeasurable_invFourierTransform hGsm) 1).trans ?_
      rw [← ENNReal.ofReal_toReal hKw_lt.ne, ← hMw]
      refine (mul_le_mul' le_rfl ih).trans (le_of_eq ?_)
      rw [← ENNReal.ofReal_mul hMw0, pow_succ']
      congr 1; ring
  -- Binomial series summability at `r = 1/2`
  have hfps : HasFPowerSeriesOnBall (fun x : ℝ => (1 + x) ^ (-s / 2))
      (binomialSeries ℝ (-s / 2)) 0 1 :=
    Real.one_add_rpow_hasFPowerSeriesOnBall_zero
  have hsum_bin : Summable (fun n : ℕ => ‖Ring.choose (-s / 2) n‖ * (1 / 2 : ℝ) ^ n) := by
    have hrad : (‖(1 / 2 : ℝ)‖ₑ : ℝ≥0∞) < (binomialSeries ℝ (-s / 2)).radius := by
      rw [Real.eNorm_eq_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      exact lt_of_lt_of_le (ENNReal.ofReal_lt_one.mpr (by norm_num)) hfps.r_le
    have hmem : (1 / 2 : ℝ) ∈ Metric.eball (0 : ℝ) (binomialSeries ℝ (-s / 2)).radius := by
      rw [Metric.mem_eball, edist_zero_right]
      exact hrad
    have hs := (binomialSeries ℝ (-s / 2)).summable_norm_apply hmem
    refine hs.congr fun n => ?_
    rw [binomialSeries_apply, smul_eq_mul, List.ofFn_const, List.prod_replicate,
      norm_mul, norm_pow, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  -- Pick `k0` large enough that `2^{-2 k0} * (Mw + 1) ≤ 1/2`
  obtain ⟨k0, hk0⟩ : ∃ k0 : ℕ, 1 ≤ k0 ∧ (2 : ℝ) ^ (-2 * (k0 : ℤ)) * (Mw + 1) ≤ 1 / 2 := by
    have hlim : Filter.Tendsto (fun k : ℕ => (1 / 4 : ℝ) ^ k * (Mw + 1)) Filter.atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4)
        (by norm_num : (1 / 4 : ℝ) < 1)).mul_const (Mw + 1)
    have hev := (hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).and
      (Filter.eventually_ge_atTop 1)
    obtain ⟨k0, hk0_lt, hk0_ge⟩ := hev.exists
    refine ⟨k0, hk0_ge, ?_⟩
    have hpow_eq : (2 : ℝ) ^ (-2 * (k0 : ℤ)) = (1 / 4 : ℝ) ^ k0 := by
      rw [zpow_mul, zpow_natCast]
      norm_num
    rw [hpow_eq]; exact hk0_lt.le
  -- Bound for `k ≥ k0`
  set Ainf : ℝ := Aa * ∑' n : ℕ, ‖Ring.choose (-s / 2) n‖ * (1 / 2 : ℝ) ^ n with hAinf
  have htail : ∀ k : ℕ, k0 ≤ k →
      ∫⁻ y : Space d, ‖dyadicSobolevKernel part s k y‖ₑ ≤ ENNReal.ofReal Ainf := by
    intro k hk
    have hfac : (2 : ℝ) ^ (-2 * (k : ℤ)) * (Mw + 1) ≤ 1 / 2 := by
      have h1 : (2 : ℝ) ^ (-2 * (k : ℤ)) ≤ (2 : ℝ) ^ (-2 * (k0 : ℤ)) :=
        zpow_le_zpow_right₀ (by norm_num) (by omega)
      exact (mul_le_mul_of_nonneg_right h1 (by linarith)).trans hk0.2
    have hfac_Mw : (2 : ℝ) ^ (-2 * (k : ℤ)) * Mw ≤ 1 / 2 :=
      (mul_le_mul_of_nonneg_left (by linarith : Mw ≤ Mw + 1) (by positivity)).trans hfac
    have hfac_one : (2 : ℝ) ^ (-2 * (k : ℤ)) ≤ 1 / 2 := by
      have : (2 : ℝ) ^ (-2 * (k : ℤ)) * 1 ≤ (2 : ℝ) ^ (-2 * (k : ℤ)) * (Mw + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith
    -- Pointwise binomial expansion of `dyadicSobolevSym part s k ζ`
    let rk2 : ℝ := (2 : ℝ) ^ (-2 * (k : ℤ))
    have hrk2_pos : 0 < rk2 := by positivity
    have hpt : ∀ ζ : Space d,
        HasSum (fun n : ℕ => (((Ring.choose (-s / 2) n * rk2 ^ n : ℝ)) : ℂ) *
          (a0 ζ * (w ζ) ^ n)) (dyadicSobolevSym part s k ζ) := by
      intro ζ
      by_cases hη : part.η ζ = 0
      · have h0 : dyadicSobolevSym part s k ζ = 0 := by
          show dyadicSobolevSymFn part s k ζ = 0
          unfold dyadicSobolevSymFn; rw [hη, zero_mul]
        have ha0 : a0 ζ = 0 := by
          show part.η ζ * _ = 0; rw [hη, zero_mul]
        rw [h0]
        simp only [ha0, zero_mul, mul_zero]
        exact hasSum_zero
      · have hsupp := part.supp_annulus (subset_tsupport _ (Function.mem_support.mpr hη))
        have h4pi : 1 ≤ 4 * Real.pi ^ 2 * ‖ζ‖ ^ 2 := by
          have hpi2 : (4 : ℝ) ≤ Real.pi ^ 2 := by nlinarith [Real.two_le_pi]
          have hζ2 : (1 / 4 : ℝ) ≤ ‖ζ‖ ^ 2 := by nlinarith [hsupp.1]
          nlinarith
        have hu_nn : 0 ≤ rk2 * (4 * Real.pi ^ 2 * ‖ζ‖ ^ 2)⁻¹ := by positivity
        have hu_le : rk2 * (4 * Real.pi ^ 2 * ‖ζ‖ ^ 2)⁻¹ ≤ 1 / 2 := by
          have hinv : (4 * Real.pi ^ 2 * ‖ζ‖ ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h4pi
          nlinarith [hfac_one]
        set u : ℝ := rk2 * (4 * Real.pi ^ 2 * ‖ζ‖ ^ 2)⁻¹ with hu
        have hu_mem : u ∈ Metric.eball (0 : ℝ) 1 := by
          rw [Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal hu_nn]
          exact (ENNReal.ofReal_lt_one).mpr (by linarith)
        have hhs := hfps.hasSum hu_mem
        simp only [zero_add] at hhs
        have hhs' : HasSum (fun n : ℕ => Ring.choose (-s / 2) n * u ^ n) ((1 + u) ^ (-s / 2)) := by
          refine hhs.congr_fun fun n => ?_
          rw [binomialSeries_apply, smul_eq_mul, List.ofFn_const, List.prod_replicate]
        have hhsC : HasSum (fun n : ℕ => (((Ring.choose (-s / 2) n * u ^ n : ℝ)) : ℂ))
            ((((1 + u) ^ (-s / 2) : ℝ)) : ℂ) :=
          Complex.ofRealCLM.hasSum hhs'
        have hmul := hhsC.mul_right (a0 ζ)
        have htarget : ((((1 + u) ^ (-s / 2) : ℝ)) : ℂ) * a0 ζ = dyadicSobolevSym part s k ζ := by
          show _ * (part.η ζ * (((4 * Real.pi ^ 2 * ‖ζ‖ ^ 2) ^ (-s / 2) : ℝ) : ℂ)) =
            part.η ζ * (((rk2 + 4 * Real.pi ^ 2 * ‖ζ‖ ^ 2) ^ (-s / 2) : ℝ) : ℂ)
          have hreal : (1 + u) ^ (-s / 2) * (4 * Real.pi ^ 2 * ‖ζ‖ ^ 2) ^ (-s / 2) =
              (rk2 + 4 * Real.pi ^ 2 * ‖ζ‖ ^ 2) ^ (-s / 2) := by
            have h1u : 0 ≤ 1 + u := by linarith [hu_nn]
            have h4p : 0 ≤ 4 * Real.pi ^ 2 * ‖ζ‖ ^ 2 := by linarith [h4pi]
            rw [← Real.mul_rpow h1u h4p]
            have hbase : (1 + u) * (4 * Real.pi ^ 2 * ‖ζ‖ ^ 2) = rk2 + 4 * Real.pi ^ 2 * ‖ζ‖ ^ 2 := by
              have hne : (4 * Real.pi ^ 2 * ‖ζ‖ ^ 2) ≠ 0 := by linarith [h4pi]
              have hcancel : u * (4 * Real.pi ^ 2 * ‖ζ‖ ^ 2) = rk2 := by
                rw [hu, mul_assoc, inv_mul_cancel₀ hne, mul_one]
              linarith
            rw [hbase]
          calc ((((1 + u) ^ (-s / 2) : ℝ)) : ℂ) *
                (part.η ζ * (((4 * Real.pi ^ 2 * ‖ζ‖ ^ 2) ^ (-s / 2) : ℝ) : ℂ))
              = part.η ζ * ((((1 + u) ^ (-s / 2) * (4 * Real.pi ^ 2 * ‖ζ‖ ^ 2) ^ (-s / 2) : ℝ)) : ℂ) := by
                push_cast; ring
            _ = _ := by rw [hreal]
        rw [htarget] at hmul
        refine hmul.congr_fun fun n => ?_
        have hwb : w ζ = (((4 * Real.pi ^ 2 * ‖ζ‖ ^ 2)⁻¹ : ℝ) : ℂ) := by
          show bumpAnnulus part ζ * _ = _
          rw [bumpAnnulus_eq_one part hsupp.1 hsupp.2, one_mul]
        rw [hwb, hu]
        push_cast
        rw [mul_pow]
        ring
    -- Dominated convergence for `K_k y = ∑' n, c_n * ℱ⁻¹[a0 * w^n](y)`
    have hdom : ∀ (n : ℕ) (ζ : Space d),
        ‖(((Ring.choose (-s / 2) n * rk2 ^ n : ℝ)) : ℂ) *
          (a0 ζ * (w ζ) ^ n)‖ ≤
          (‖Ring.choose (-s / 2) n‖ * (1 / 2 : ℝ) ^ n) * ‖a0 ζ‖ := by
      intro n ζ
      by_cases hη : part.η ζ = 0
      · have ha0 : a0 ζ = 0 := by show part.η ζ * _ = 0; rw [hη, zero_mul]
        simp [ha0]
      · have hsupp := part.supp_annulus (subset_tsupport _ (Function.mem_support.mpr hη))
        have h4pi : 1 ≤ 4 * Real.pi ^ 2 * ‖ζ‖ ^ 2 := by
          have hpi2 : (4 : ℝ) ≤ Real.pi ^ 2 := by nlinarith [Real.two_le_pi]
          have hζ2 : (1 / 4 : ℝ) ≤ ‖ζ‖ ^ 2 := by nlinarith [hsupp.1]
          nlinarith
        have hwn : ‖w ζ‖ ≤ 1 := by
          show ‖bumpAnnulus part ζ * (((4 * Real.pi ^ 2 * ‖ζ‖ ^ 2)⁻¹ : ℝ) : ℂ)‖ ≤ 1
          rw [bumpAnnulus_eq_one part hsupp.1 hsupp.2, one_mul, Complex.norm_real,
            Real.norm_of_nonneg (by positivity)]
          exact inv_le_one_of_one_le₀ h4pi
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (pow_nonneg hrk2_pos.le n), norm_pow, ← Real.norm_eq_abs]
        have h1 : rk2 ^ n ≤ (1 / 2 : ℝ) ^ n := pow_le_pow_left₀ hrk2_pos.le hfac_one n
        have h2 : ‖w ζ‖ ^ n ≤ 1 := pow_le_one₀ (norm_nonneg _) hwn
        have h3 : rk2 ^ n * ‖w ζ‖ ^ n ≤ (1 / 2 : ℝ) ^ n :=
          calc rk2 ^ n * ‖w ζ‖ ^ n ≤ rk2 ^ n * 1 :=
                mul_le_mul_of_nonneg_left h2 (pow_nonneg hrk2_pos.le n)
            _ = rk2 ^ n := mul_one _
            _ ≤ (1 / 2 : ℝ) ^ n := h1
        calc ‖Ring.choose (-s / 2) n‖ * rk2 ^ n * (‖a0 ζ‖ * ‖w ζ‖ ^ n)
            = ‖Ring.choose (-s / 2) n‖ * (rk2 ^ n * ‖w ζ‖ ^ n) * ‖a0 ζ‖ := by ring
          _ ≤ ‖Ring.choose (-s / 2) n‖ * (1 / 2 : ℝ) ^ n * ‖a0 ζ‖ := by gcongr
    have hK_le : ∫⁻ y : Space d, ‖dyadicSobolevKernel part s k y‖ₑ ≤
        ∑' n : ℕ, ∫⁻ y : Space d,
          ‖invFourierTransform (fun ζ =>
            (((Ring.choose (-s / 2) n * rk2 ^ n : ℝ)) : ℂ) *
              (a0 ζ * (w ζ) ^ n)) y‖ₑ := by
      have hK_eq : ∀ y : Space d, dyadicSobolevKernel part s k y =
          invFourierTransform (fun ζ => dyadicSobolevSym part s k ζ) y := fun y => by
        rw [invFourierTransform_eq]
        exact congrFun (SchwartzMap.fourierInv_coe (dyadicSobolevSym part s k)) y
      simp_rw [hK_eq]
      have h1 := eLpNorm_invFourierTransform_hasSum_le (q := 1) le_rfl
        (G := fun n ζ => (((Ring.choose (-s / 2) n * rk2 ^ n : ℝ)) : ℂ) *
          (a0 ζ * (w ζ) ^ n))
        (S := fun ζ => dyadicSobolevSym part s k ζ)
        (c := fun n => ‖Ring.choose (-s / 2) n‖ * (1 / 2 : ℝ) ^ n)
        (h := fun ζ => ‖a0 ζ‖)
        (fun n => stronglyMeasurable_const.mul
          (a0.continuous.stronglyMeasurable.mul (w.continuous.pow n).stronglyMeasurable))
        (dyadicSobolevSym part s k).continuous.stronglyMeasurable
        hsum_bin (fun n => by positivity) a0.integrable.norm (fun _ => norm_nonneg _)
        hdom hpt
      have hto1 : ∀ {F : Space d → ℂ}, StronglyMeasurable F →
          eLpNorm F (ENNReal.ofReal 1) volume = ∫⁻ y : Space d, ‖F y‖ₑ := fun hF => by
        rw [eLpNorm_eq_lintegral hF one_pos]
        simp
      rw [hto1 (stronglyMeasurable_invFourierTransform
        (dyadicSobolevSym part s k).continuous.stronglyMeasurable)] at h1
      refine h1.trans (le_of_eq (tsum_congr fun n => ?_))
      exact hto1 (stronglyMeasurable_invFourierTransform
        (stronglyMeasurable_const.mul
          (a0.continuous.stronglyMeasurable.mul (w.continuous.pow n).stronglyMeasurable)))
    refine hK_le.trans ?_
    have hterm : ∀ n : ℕ,
        ∫⁻ y : Space d,
          ‖invFourierTransform (fun ζ =>
            (((Ring.choose (-s / 2) n * rk2 ^ n : ℝ)) : ℂ) *
              (a0 ζ * (w ζ) ^ n)) y‖ₑ ≤
          ENNReal.ofReal (Aa * (‖Ring.choose (-s / 2) n‖ * (1 / 2 : ℝ) ^ n)) := by
      intro n
      rw [invFourierTransform_const_mul]
      have heq : (fun y : Space d =>
          ‖((((Ring.choose (-s / 2) n * rk2 ^ n : ℝ)) : ℂ) •
            invFourierTransform (fun ζ => a0 ζ * (w ζ) ^ n)) y‖ₑ) =
          fun y => ‖(((Ring.choose (-s / 2) n * rk2 ^ n : ℝ)) : ℂ)‖ₑ *
            ‖invFourierTransform (fun ζ => a0 ζ * (w ζ) ^ n) y‖ₑ := by
        funext y; simp [eNorm_mul]
      rw [heq, lintegral_const_mul' _ _ eNorm_ne_top]
      refine (mul_le_mul' le_rfl (hpow_L1 n)).trans ?_
      rw [← ofReal_norm, Complex.norm_real, norm_mul,
        Real.norm_of_nonneg (pow_nonneg hrk2_pos.le n), ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hpow_le : rk2 ^ n * Mw ^ n ≤ (1 / 2 : ℝ) ^ n := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (by positivity) hfac_Mw n
      calc ‖Ring.choose (-s / 2) n‖ * rk2 ^ n * (Aa * Mw ^ n)
          = Aa * (‖Ring.choose (-s / 2) n‖ * (rk2 ^ n * Mw ^ n)) := by ring
        _ ≤ Aa * (‖Ring.choose (-s / 2) n‖ * (1 / 2 : ℝ) ^ n) := by gcongr
    refine (tsum_le_tsum hterm).trans ?_
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) (hsum_bin.mul_left Aa),
      tsum_mul_left]
  -- Combine with the finitely many `1 ≤ k < k0`
  set Afin : ℝ := ∑ k ∈ Finset.range k0,
    (∫⁻ y : Space d, ‖dyadicSobolevKernel part s k y‖ₑ).toReal with hAfin
  refine ⟨max Afin Ainf + 1, by
    have h1 : 0 ≤ Ainf := mul_nonneg hAa0 (tsum_nonneg fun n => by positivity)
    linarith [le_max_right Afin Ainf], fun k _ => ?_⟩
  by_cases hlt : k < k0
  · have hlt_top := lintegral_enorm_schwartz_lt_top (dyadicSobolevKernel part s k)
    rw [← ENNReal.ofReal_toReal hlt_top.ne]
    refine ENNReal.ofReal_le_ofReal ?_
    have hle : (∫⁻ y : Space d, ‖dyadicSobolevKernel part s k y‖ₑ).toReal ≤ Afin :=
      Finset.single_le_sum (f := fun j => (∫⁻ y : Space d, ‖dyadicSobolevKernel part s j y‖ₑ).toReal)
        (fun j _ => ENNReal.toReal_nonneg) (Finset.mem_range.mpr hlt)
    linarith [le_max_left Afin Ainf]
  · exact (htail k (not_lt.mp hlt)).trans (ENNReal.ofReal_le_ofReal (by linarith [le_max_right Afin Ainf]))

/-- Uniform `L² → ℓ²(L²)` bound for the dyadic Sobolev operators `avgOp K_k 2^{-k}`. -/
private lemma uniform_L2_sq_bound_dyadicSobolev (d : ℕ) (part : RadialDyadicPartition d)
    (s : ℝ) :
    ∃ B : ℝ, 0 < B ∧ ∀ (h : Space d → ℂ), StronglyMeasurable h → MemLp h 2 volume →
      ∑' k : ℕ, ∫⁻ x : Space d,
          ‖avgOp (fun y => dyadicSobolevKernel part s (k + 1) y)
              ((2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ))) h x‖ₑ ^ (2 : ℝ) ≤
        ENNReal.ofReal B * ∫⁻ x : Space d, ‖h x‖ₑ ^ (2 : ℝ) := by
  -- Pointwise uniform bound on `‖dyadicSobolevSym part s (k + 1) ζ‖`
  obtain ⟨Mη, hMη⟩ := eta_bounded part
  have hMη0 : 0 ≤ Mη := (norm_nonneg _).trans (hMη 0)
  set Cw : ℝ := max ((Real.pi ^ 2) ^ (-s / 2)) ((1 + 16 * Real.pi ^ 2) ^ (-s / 2)) with hCw
  have hCw0 : 0 ≤ Cw := le_trans (by positivity) (le_max_left _ _)
  have hsym_bd : ∀ (k : ℕ) (ζ : Space d), 1 ≤ k →
      ‖dyadicSobolevSym part s k ζ‖ ≤ Mη * Cw := by
    intro k ζ hk
    by_cases hη : part.η ζ = 0
    · show ‖dyadicSobolevSymFn part s k ζ‖ ≤ _
      unfold dyadicSobolevSymFn; rw [hη, zero_mul, norm_zero]; positivity
    · have hsupp := part.supp_annulus (subset_tsupport _ (Function.mem_support.mpr hη))
      show ‖part.η ζ * ((((2 : ℝ) ^ (-2 * (k : ℤ)) + 4 * Real.pi ^ 2 * ‖ζ‖ ^ 2) ^ (-s / 2) : ℝ) : ℂ)‖ ≤ _
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have hlo : Real.pi ^ 2 ≤ (2 : ℝ) ^ (-2 * (k : ℤ)) + 4 * Real.pi ^ 2 * ‖ζ‖ ^ 2 := by
        have h1 : (1 / 4 : ℝ) ≤ ‖ζ‖ ^ 2 := by nlinarith [hsupp.1]
        have h2 : (0 : ℝ) ≤ (2 : ℝ) ^ (-2 * (k : ℤ)) := by positivity
        nlinarith [Real.pi_pos]
      have hhi : (2 : ℝ) ^ (-2 * (k : ℤ)) + 4 * Real.pi ^ 2 * ‖ζ‖ ^ 2 ≤ 1 + 16 * Real.pi ^ 2 := by
        have h1 : ‖ζ‖ ^ 2 ≤ 4 := by nlinarith [hsupp.2, norm_nonneg ζ]
        have h2 : (2 : ℝ) ^ (-2 * (k : ℤ)) ≤ 1 := by
          have : -2 * (k : ℤ) ≤ 0 := by omega
          exact zpow_le_one_of_nonpos₀ (by norm_num) this
        nlinarith [Real.pi_pos]
      have hpow_le : ((2 : ℝ) ^ (-2 * (k : ℤ)) + 4 * Real.pi ^ 2 * ‖ζ‖ ^ 2) ^ (-s / 2) ≤ Cw := by
        rcases le_total (-s / 2) 0 with hneg | hpos
        · exact (Real.rpow_le_rpow_of_nonpos (by positivity) hlo hneg).trans (le_max_left _ _)
        · exact (Real.rpow_le_rpow (by positivity) hhi hpos).trans (le_max_right _ _)
      exact mul_le_mul (hMη ζ) hpow_le (by positivity) hMη0
  -- Finite overlap: at most 2 values of `k : ℕ` have `part.η (2^{-(k+1)} • ξ) ≠ 0`
  have hoverlap : ∀ (N : ℕ) (ξ : Space d),
      ∑ k ∈ Finset.range N,
        ‖dyadicSobolevSym part s (k + 1) ((2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) • ξ)‖ ^ 2 ≤
        2 * (Mη * Cw) ^ 2 := by
    intro N ξ
    let S := (Finset.range N).filter fun k =>
      dyadicSobolevSym part s (k + 1) ((2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) • ξ) ≠ 0
    have hcard : S.card ≤ 2 := by
      by_contra hgt
      have h3 : 3 ≤ S.card := by omega
      have hne : S.Nonempty := Finset.card_pos.mp (by omega)
      let kmin := S.min' hne
      let kmax := S.max' hne
      have hmin_mem : kmin ∈ S := Finset.min'_mem S hne
      have hmax_mem : kmax ∈ S := Finset.max'_mem S hne
      have hdiff : kmin + 2 ≤ kmax := by
        have hsub : S ⊆ Finset.Icc kmin kmax := fun k hk =>
          Finset.mem_Icc.mpr ⟨Finset.min'_le S k hk, Finset.le_max' S k hk⟩
        have hc := Finset.card_le_card hsub
        rw [Nat.card_Icc] at hc
        omega
      have hsupp_of : ∀ k ∈ S, (1 / 2 : ℝ) < (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) * ‖ξ‖ ∧
          (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) * ‖ξ‖ < 2 := by
        intro k hk
        have hne' := (Finset.mem_filter.mp hk).2
        have hηne : part.η ((2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) • ξ) ≠ 0 := by
          intro hz; apply hne'
          show dyadicSobolevSymFn part s (k + 1) _ = 0
          unfold dyadicSobolevSymFn; rw [hz, zero_mul]
        have hs := part.supp_annulus (subset_tsupport _ (Function.mem_support.mpr hηne))
        simpa [norm_two_zpow_smul] using hs
      have hlo := (hsupp_of kmax hmax_mem).1
      have hhi := (hsupp_of kmin hmin_mem).2
      have h4 : (2 : ℝ) ^ (-((kmax + 1 : ℕ) : ℤ)) * 4 ≤ (2 : ℝ) ^ (-((kmin + 1 : ℕ) : ℤ)) := by
        have h4eq : (4 : ℝ) = (2 : ℝ) ^ (2 : ℤ) := by norm_num
        rw [h4eq, ← zpow_add₀ (by norm_num)]
        exact zpow_le_zpow_right₀ (by norm_num) (by omega)
      nlinarith [norm_nonneg ξ]
    calc ∑ k ∈ Finset.range N,
          ‖dyadicSobolevSym part s (k + 1) ((2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) • ξ)‖ ^ 2
        = ∑ k ∈ S,
          ‖dyadicSobolevSym part s (k + 1) ((2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) • ξ)‖ ^ 2 := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun k _ => ?_
            split_ifs with hne
            · rfl
            · push_neg at hne; rw [hne, norm_zero, zero_pow two_ne_zero]
      _ ≤ ∑ _k ∈ S, (Mη * Cw) ^ 2 := by
            refine Finset.sum_le_sum fun k _ =>
              pow_le_pow_left₀ (norm_nonneg _) (hsym_bd (k + 1) _ (by omega)) 2
      _ = (S.card : ℝ) * (Mη * Cw) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 2 * (Mη * Cw) ^ 2 := by
            have hc : (S.card : ℝ) ≤ 2 := by exact_mod_cast hcard
            gcongr
  -- Plancherel bound on Schwartz functions `φ`
  set B0 : ℝ := 2 * (Mη * Cw) ^ 2 + 1 with hB0
  have hschwartz : ∀ (N : ℕ) (φ : SchwartzMap (Space d) ℂ),
      ∑ k ∈ Finset.range N,
        ∫⁻ x : Space d, ‖avgOp (fun y => dyadicSobolevKernel part s (k + 1) y)
            ((2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ))) (fun x => φ x) x‖ₑ ^ (2 : ℝ) ≤
        ENNReal.ofReal B0 * ∫⁻ x : Space d, ‖φ x‖ₑ ^ (2 : ℝ) := by
    intro N φ
    have hterm_eq : ∀ k : ℕ,
        ∫⁻ x : Space d, ‖avgOp (fun y => dyadicSobolevKernel part s (k + 1) y)
            ((2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ))) (fun x => φ x) x‖ₑ ^ (2 : ℝ) =
        ENNReal.ofReal (∫ ξ : Space d,
          ‖dyadicSobolevSym part s (k + 1) ((2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) • ξ)‖ ^ 2 *
            ‖(FourierTransform.fourier φ : SchwartzMap (Space d) ℂ) ξ‖ ^ 2) := by
      intro k
      let r : ℝ := (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ))
      have hψ_cpt : HasCompactSupport (fun ξ : Space d =>
          dyadicSobolevSym part s (k + 1) (r • ξ) *
            (FourierTransform.fourier φ : SchwartzMap (Space d) ℂ) ξ) := by
        have hr0 : r ≠ 0 := by positivity
        refine HasCompactSupport.of_support_subset_isCompact
          (isCompact_closedBall (0 : Space d) (2 * r⁻¹)) fun ξ hξ => ?_
        rw [mem_closedBall_zero_iff]
        by_contra hgt
        refine Function.mem_support.mp hξ ?_
        have hnorm : 2 ≤ ‖r • ξ‖ := by
          rw [norm_smul, Real.norm_of_nonneg (by positivity)]
          have h1 : 2 * r⁻¹ < ‖ξ‖ := not_le.mp hgt
          have h2 : r * (2 * r⁻¹) ≤ r * ‖ξ‖ := mul_le_mul_of_nonneg_left h1.le (by positivity)
          have h3 : r * (2 * r⁻¹) = 2 := by field_simp
          linarith
        have h0 : dyadicSobolevSym part s (k + 1) (r • ξ) = 0 := by
          show dyadicSobolevSymFn part s (k + 1) (r • ξ) = 0
          unfold dyadicSobolevSymFn
          rw [eta_eq_zero_of_le_norm part hnorm, zero_mul]
        rw [h0, zero_mul]
      have hψ_sm : ContDiff ℝ (∞ : WithTop ℕ∞) (fun ξ : Space d =>
          dyadicSobolevSym part s (k + 1) (r • ξ) *
            (FourierTransform.fourier φ : SchwartzMap (Space d) ℂ) ξ) :=
        ((dyadicSobolevSym part s (k + 1)).smooth'.comp (contDiff_const_smul r)).mul
          (FourierTransform.fourier φ).smooth'
      let Ψ : SchwartzMap (Space d) ℂ := hψ_cpt.toSchwartzMap hψ_sm
      have havg_eq : avgOp (fun y => dyadicSobolevKernel part s (k + 1) y) r (fun x => φ x) =
          fun x => (FourierTransformInv.fourierInv Ψ : SchwartzMap (Space d) ℂ) x := by
        funext x
        have hGint : Integrable (fun ξ : Space d => fourierTransform (fun y => φ y) ξ) volume := by
          obtain ⟨g, hg⟩ := exists_schwartz_fourierTransform φ
          exact g.integrable.congr (Filter.Eventually.of_forall fun ξ => (hg ξ).symm)
        have hφ_inv : invFourierTransform (fourierTransform (fun y => φ y)) = fun y => φ y :=
          funext (invFourierTransform_fourier φ)
        rw [← hφ_inv, ← invFourierTransform_mul_eq_avgOp (dyadicSobolevKernel part s (k + 1)) r hGint x]
        have hsym_eq : (fun ξ : Space d =>
            fourierTransform (fun y => dyadicSobolevKernel part s (k + 1) y) (r • ξ) *
              fourierTransform (fun y => φ y) ξ) = fun ξ => Ψ ξ := by
          funext ξ
          have hft : fourierTransform (fun y => dyadicSobolevKernel part s (k + 1) y) (r • ξ) =
              dyadicSobolevSym part s (k + 1) (r • ξ) :=
            fourierTransform_fourierInv (dyadicSobolevSym part s (k + 1)) (r • ξ)
          rw [hft, fourierTransform_eq]
          have hfc := congrFun (SchwartzMap.fourier_coe φ) ξ
          rw [← hfc]; rfl
        rw [hsym_eq, invFourierTransform_eq]
        exact (congrFun (SchwartzMap.fourierInv_coe Ψ) x).symm
      rw [havg_eq]
      have hint_sq : Integrable (fun x : Space d =>
          ‖(FourierTransformInv.fourierInv Ψ : SchwartzMap (Space d) ℂ) x‖ ^ 2) volume := by
        have hmem := (FourierTransformInv.fourierInv Ψ).memLp (p := 2) (by norm_num) (μ := volume)
        simpa [Real.rpow_two] using hmem.integrable_norm_rpow (by norm_num) (by norm_num)
      have hlin_eq : ∫⁻ x : Space d,
          ‖(FourierTransformInv.fourierInv Ψ : SchwartzMap (Space d) ℂ) x‖ₑ ^ (2 : ℝ) =
          ENNReal.ofReal (∫ x : Space d,
            ‖(FourierTransformInv.fourierInv Ψ : SchwartzMap (Space d) ℂ) x‖ ^ 2) := by
        rw [ofReal_integral_eq_lintegral_ofReal hint_sq (Filter.Eventually.of_forall fun _ => sq_nonneg _)]
        refine lintegral_congr fun x => ?_
        rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num),
          Real.rpow_two]
      rw [hlin_eq, SchwartzMap.integral_norm_sq_fourierInv Ψ]
      congr 1
      refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
      show ‖dyadicSobolevSym part s (k + 1) (r • ξ) *
          (FourierTransform.fourier φ : SchwartzMap (Space d) ℂ) ξ‖ ^ 2 = _
      rw [norm_mul, mul_pow]
    simp_rw [hterm_eq]
    have hfi : ∀ k : ℕ, Integrable (fun ξ : Space d =>
        ‖dyadicSobolevSym part s (k + 1) ((2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) • ξ)‖ ^ 2 *
          ‖(FourierTransform.fourier φ : SchwartzMap (Space d) ℂ) ξ‖ ^ 2) volume := by
      intro k
      have hmem := (FourierTransform.fourier φ).memLp (p := 2) (by norm_num) (μ := volume)
      have hsq : Integrable (fun ξ : Space d =>
          ‖(FourierTransform.fourier φ : SchwartzMap (Space d) ℂ) ξ‖ ^ 2) volume := by
        simpa [Real.rpow_two] using hmem.integrable_norm_rpow (by norm_num) (by norm_num)
      refine (hsq.const_mul ((Mη * Cw) ^ 2)).mono' (by fun_prop) (Filter.Eventually.of_forall fun ξ => ?_)
      rw [Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) (hsym_bd (k + 1) _ (by omega)) 2) (sq_nonneg _)
    rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ => integral_nonneg fun _ => by positivity),
      ← integral_finsetSum _ fun k _ => hfi k]
    have hphi_sq : Integrable (fun ξ : Space d =>
        ‖(FourierTransform.fourier φ : SchwartzMap (Space d) ℂ) ξ‖ ^ 2) volume := by
      have hmem := (FourierTransform.fourier φ).memLp (p := 2) (by norm_num) (μ := volume)
      simpa [Real.rpow_two] using hmem.integrable_norm_rpow (by norm_num) (by norm_num)
    have hle_real : (∫ ξ : Space d, ∑ k ∈ Finset.range N,
        ‖dyadicSobolevSym part s (k + 1) ((2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) • ξ)‖ ^ 2 *
          ‖(FourierTransform.fourier φ : SchwartzMap (Space d) ℂ) ξ‖ ^ 2) ≤
        B0 * ∫ x : Space d, ‖φ x‖ ^ 2 := by
      rw [← SchwartzMap.integral_norm_sq_fourier φ, ← integral_const_mul]
      refine integral_mono (integrable_finsetSum _ fun k _ => hfi k) (hphi_sq.const_mul B0) fun ξ => ?_
      rw [← Finset.sum_mul]
      have h1 := hoverlap N ξ
      have h2 : 2 * (Mη * Cw) ^ 2 ≤ B0 := by linarith
      exact mul_le_mul_of_nonneg_right (h1.trans h2) (sq_nonneg _)
    refine (ENNReal.ofReal_le_ofReal hle_real).trans (le_of_eq ?_)
    have hphi_int : Integrable (fun x : Space d => ‖φ x‖ ^ 2) volume := by
      have hmem := φ.memLp (p := 2) (by norm_num) (μ := volume)
      simpa [Real.rpow_two] using hmem.integrable_norm_rpow (by norm_num) (by norm_num)
    rw [ENNReal.ofReal_mul (by positivity),
      ofReal_integral_eq_lintegral_ofReal hphi_int (Filter.Eventually.of_forall fun _ => sq_nonneg _)]
    congr 1
    refine lintegral_congr fun x => ?_
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num),
      Real.rpow_two]
  -- Helper: `eLpNorm F 2 volume ^ 2 = ∫⁻ x, ‖F x‖ₑ ^ 2`
  have eLpNorm_two_rpow_two : ∀ {F : Space d → ℂ}, StronglyMeasurable F →
      eLpNorm F 2 volume ^ (2 : ℝ) = ∫⁻ x : Space d, ‖F x‖ₑ ^ (2 : ℝ) := fun hF => by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hF.aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat, one_div]
    rw [← ENNReal.rpow_mul, inv_mul_cancel₀ (by norm_num), ENNReal.rpow_one]
  -- Extend from Schwartz functions to any `StronglyMeasurable` `h ∈ L²` via `MemLp.exist_eLpNorm_sub_le`
  obtain ⟨A, hA_pos, hA_bd⟩ := uniform_L1_bound_dyadicSobolevKernel d part s
  refine ⟨2 * B0, by positivity, fun h hh_sm hh => ?_⟩
  refine ENNReal.tsum_le_of_sum_range_le fun N => ?_
  have hfin : ∀ ε : ℝ, 0 < ε →
      ∑ k ∈ Finset.range N,
        ∫⁻ x : Space d, ‖avgOp (fun y => dyadicSobolevKernel part s (k + 1) y)
            ((2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ))) h x‖ₑ ^ (2 : ℝ) ≤
        ENNReal.ofReal (2 * B0) * (∫⁻ x : Space d, ‖h x‖ₑ ^ (2 : ℝ)) + ENNReal.ofReal ε := by
    intro ε hε
    set Nh : ℝ := (eLpNorm h 2 volume).toReal with hNh
    have hNh_lt : eLpNorm h 2 volume < ⊤ := hh.eLpNorm_lt_top
    have hNh0 : 0 ≤ Nh := ENNReal.toReal_nonneg
    set Mcoeff : ℝ := 2 * B0 * (2 * Nh + 1) + 2 * (N : ℝ) * A ^ 2 + 1 with hMcoeff
    have hMcoeff_pos : 0 < Mcoeff := by positivity
    set δ : ℝ := min 1 (ε / Mcoeff) with hδ
    have hδ_pos : 0 < δ := lt_min one_pos (div_pos hε hMcoeff_pos)
    obtain ⟨g0, hg0_cpt, hg0_sm, hg0_approx⟩ :=
      hh.exist_eLpNorm_sub_le (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) (by norm_num : (1 : ℝ≥0∞) ≤ 2) hδ_pos
    let φ : SchwartzMap (Space d) ℂ := hg0_cpt.toSchwartzMap hg0_sm
    have hdiff_sm : StronglyMeasurable (h - fun x => φ x) :=
      hh_sm.sub φ.continuous.stronglyMeasurable
    have hdiff_mem : MemLp (h - fun x => φ x) 2 volume :=
      hh.sub (φ.memLp (p := 2) (by norm_num) (μ := volume))
    have h2eq : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
    have hsplit : ∀ (k : ℕ) (x : Space d),
        ‖avgOp (fun y => dyadicSobolevKernel part s (k + 1) y)
            ((2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ))) h x‖ₑ ^ (2 : ℝ) ≤
        2 * ‖avgOp (fun y => dyadicSobolevKernel part s (k + 1) y)
            ((2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ))) (fun x => φ x) x‖ₑ ^ (2 : ℝ) +
        2 * ‖avgOp (fun y => dyadicSobolevKernel part s (k + 1) y)
            ((2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ))) (h - fun x => φ x) x‖ₑ ^ (2 : ℝ) := by
      intro k x
      let K := dyadicSobolevKernel part s (k + 1)
      let r : ℝ := (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ))
      have hint1 : Integrable (fun y : Space d => K y * φ (x - r • y)) volume := by
        obtain ⟨Mφ, hMφ⟩ := φ.continuous.bounded_above_of_compact_support hg0_cpt
        exact K.integrable.mul_bdd (c := Mφ) (φ.continuous.comp (by fun_prop)).aestronglyMeasurable
          (Filter.Eventually.of_forall fun y => hMφ _)
      have hint2 : Integrable (fun y : Space d => K y * (h - fun z => φ z) (x - r • y)) volume := by
        have hK2 : MemLp (fun y : Space d => K y) 2 volume := K.memLp (p := 2) (by norm_num) (μ := volume)
        have hshift_sm : StronglyMeasurable (fun y : Space d => (h - fun z => φ z) (x - r • y)) :=
          hdiff_sm.comp_measurable (by fun_prop)
        have hshift : MemLp (fun y : Space d => (h - fun z => φ z) (x - r • y)) 2 volume := by
          rw [memLp_iff_eLpNorm_of_pos (by norm_num),
            eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hshift_sm.aestronglyMeasurable]
          simp only [ENNReal.toReal_ofNat, one_div]
          have hrne : r ≠ 0 := by positivity
          have hchg : ∫⁻ y : Space d, ‖(h - fun z => φ z) (x - r • y)‖ₑ ^ (2 : ℝ) =
              ENNReal.ofReal ((r⁻¹) ^ d) *
                ∫⁻ z : Space d, ‖(h - fun w => φ w) z‖ₑ ^ (2 : ℝ) := by
            have hrpos : 0 < r := by positivity
            have hmap : Measure.map (fun y : Space d => r • y) (volume : Measure (Space d)) =
                ENNReal.ofReal ((r⁻¹) ^ d) • (volume : Measure (Space d)) := by
              ext s hs
              rw [Measure.map_apply (continuous_const_smul r).measurable hs, Measure.smul_apply, smul_eq_mul]
              have hpre : (fun y : Space d => r • y) ⁻¹' s = r⁻¹ • s := by
                ext y; constructor
                · intro hy; exact ⟨r • y, hy, inv_smul_smul₀ hrpos.ne' y⟩
                · rintro ⟨w, hw, rfl⟩; simpa [smul_inv_smul₀ hrpos.ne'] using hw
              rw [hpre, (volume : Measure (Space d)).addHaar_smul_of_nonneg (inv_nonneg.mpr hrpos.le) s]
              have hdim : Module.finrank ℝ (Space d) = d := by simp
              rw [hdim]
            have hmeas : Measurable (fun z : Space d => ‖(h - fun w => φ w) (x - z)‖ₑ ^ (2 : ℝ)) :=
              (hdiff_sm.comp_measurable (by fun_prop)).measurable.eNorm.pow_const 2
            calc ∫⁻ y : Space d, ‖(h - fun z => φ z) (x - r • y)‖ₑ ^ (2 : ℝ)
                = ∫⁻ z : Space d, ‖(h - fun w => φ w) (x - z)‖ₑ ^ (2 : ℝ)
                    ∂(Measure.map (fun y : Space d => r • y) volume) :=
                  (lintegral_map hmeas (continuous_const_smul r).measurable).symm
              _ = ENNReal.ofReal ((r⁻¹) ^ d) *
                    ∫⁻ z : Space d, ‖(h - fun w => φ w) (x - z)‖ₑ ^ (2 : ℝ) := by
                  rw [hmap, lintegral_smul_measure, smul_eq_mul]
              _ = ENNReal.ofReal ((r⁻¹) ^ d) *
                    ∫⁻ z : Space d, ‖(h - fun w => φ w) z‖ₑ ^ (2 : ℝ) := by
                  congr 1
                  exact lintegral_sub_left_eq_self (fun z : Space d => ‖(h - fun w => φ w) z‖ₑ ^ (2 : ℝ)) x
          rw [hchg]
          have hd_lt : ∫⁻ z : Space d, ‖(h - fun w => φ w) z‖ₑ ^ (2 : ℝ) < ⊤ := by
            rw [← eLpNorm_two_rpow_two hdiff_sm]
            exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) hdiff_mem.eLpNorm_lt_top.ne
          exact ENNReal.rpow_lt_top_of_nonneg (by norm_num)
            (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hd_lt).ne
        exact hK2.integrable_mul hshift
      have hadd : avgOp (fun y => K y) r h x =
          avgOp (fun y => K y) r (fun z => φ z) x +
            avgOp (fun y => K y) r (h - fun z => φ z) x := by
        unfold avgOp
        rw [← integral_add hint1 hint2]
        refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
        simp only [Pi.sub_apply]
        ring
      rw [hadd]
      have htri : ‖avgOp (fun y => K y) r (fun z => φ z) x +
          avgOp (fun y => K y) r (h - fun z => φ z) x‖ₑ ≤
          ‖avgOp (fun y => K y) r (fun z => φ z) x‖ₑ +
            ‖avgOp (fun y => K y) r (h - fun z => φ z) x‖ₑ := eNorm_add_le _ _
      refine (ENNReal.rpow_le_rpow htri (by norm_num)).trans ?_
      have h2 : ∀ a b : ℝ≥0∞, (a + b) ^ (2 : ℝ) ≤ 2 * a ^ (2 : ℝ) + 2 * b ^ (2 : ℝ) := by
        intro a b
        by_cases ha : a = ⊤
        · subst ha
          have htop : (⊤ : ℝ≥0∞) ^ (2 : ℝ) = ⊤ := ENNReal.top_rpow_of_pos (by norm_num)
          rw [top_add, htop, ENNReal.mul_top (by norm_num), top_add]
        by_cases hb : b = ⊤
        · subst hb
          have htop : (⊤ : ℝ≥0∞) ^ (2 : ℝ) = ⊤ := ENNReal.top_rpow_of_pos (by norm_num)
          rw [add_top, htop, ENNReal.mul_top (by norm_num), add_top]
        rw [← ENNReal.ofReal_toReal ha, ← ENNReal.ofReal_toReal hb,
          ← ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
          ENNReal.ofReal_rpow_of_nonneg (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) (by norm_num),
          ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by norm_num),
          ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by norm_num),
          h2eq, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        simp only [Real.rpow_two]
        nlinarith [sq_nonneg (a.toReal - b.toReal)]
      exact h2 _ _
    have hsum_le : ∑ k ∈ Finset.range N,
        ∫⁻ x : Space d, ‖avgOp (fun y => dyadicSobolevKernel part s (k + 1) y)
            ((2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ))) h x‖ₑ ^ (2 : ℝ) ≤
        2 * (∑ k ∈ Finset.range N,
          ∫⁻ x : Space d, ‖avgOp (fun y => dyadicSobolevKernel part s (k + 1) y)
              ((2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ))) (fun x => φ x) x‖ₑ ^ (2 : ℝ)) +
        2 * (∑ k ∈ Finset.range N,
          ∫⁻ x : Space d, ‖avgOp (fun y => dyadicSobolevKernel part s (k + 1) y)
              ((2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ))) (h - fun x => φ x) x‖ₑ ^ (2 : ℝ)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun k _ => ?_
      refine (lintegral_mono (hsplit k)).trans ?_
      have hsm1 : StronglyMeasurable (avgOp (fun y => dyadicSobolevKernel part s (k + 1) y)
          ((2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ))) (fun x => φ x)) := by
        have hF : Continuous (fun z : Space d × Space d =>
            dyadicSobolevKernel part s (k + 1) z.2 *
              φ (z.1 - (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) • z.2)) :=
          ((dyadicSobolevKernel part s (k + 1)).continuous.comp continuous_snd).mul
            (φ.continuous.comp (continuous_fst.sub ((continuous_const_smul _).comp continuous_snd)))
        exact hF.stronglyMeasurable.integral_prod_right'
      have hadd_m : AEMeasurable (fun x : Space d =>
          2 * ‖avgOp (fun y => dyadicSobolevKernel part s (k + 1) y)
              ((2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ))) (fun z => φ z) x‖ₑ ^ (2 : ℝ)) volume :=
        (measurable_const.mul (hsm1.measurable.eNorm.pow_const 2)).aemeasurable
      rw [lintegral_add_left' hadd_m, lintegral_const_mul' _ _ (by norm_num),
        lintegral_const_mul' _ _ (by norm_num)]
    have hφ_L2 : ∫⁻ x : Space d, ‖φ x‖ₑ ^ (2 : ℝ) ≤
        (∫⁻ x : Space d, ‖h x‖ₑ ^ (2 : ℝ)) + ENNReal.ofReal ((2 * Nh + 1) * δ) := by
      rw [← eLpNorm_two_rpow_two φ.continuous.stronglyMeasurable, ← eLpNorm_two_rpow_two hh_sm]
      have htri : eLpNorm (fun x => φ x) 2 volume ≤
          eLpNorm h 2 volume + eLpNorm (h - fun x => φ x) 2 volume := by
        have hsub : (fun x => φ x) = h + (-(h - fun x => φ x)) := by
          funext x
          change φ x = h x + -(h x - φ x)
          ring
        have hadd := eLpNorm_add_le (f := h) (g := -(h - fun x => φ x)) (p := 2) (μ := volume)
          (by norm_num : (1 : ℝ≥0∞) ≤ 2)
        have hneg : eLpNorm (-(h - fun x => φ x)) 2 volume = eLpNorm (h - fun x => φ x) 2 volume := by
          simp only [eLpNorm_neg]
        rw [hneg, ← hsub] at hadd
        exact hadd
      have htri2 : eLpNorm (fun x => φ x) 2 volume ≤ ENNReal.ofReal (Nh + δ) := by
        refine htri.trans ?_
        rw [ENNReal.ofReal_add hNh0 hδ_pos.le, hNh, ENNReal.ofReal_toReal hNh_lt.ne]
        exact add_le_add le_rfl hg0_approx
      refine (ENNReal.rpow_le_rpow htri2 (by norm_num)).trans ?_
      have hNh_eq : eLpNorm h 2 volume ^ (2 : ℝ) = ENNReal.ofReal (Nh ^ 2) := by
        conv_lhs => rw [← ENNReal.ofReal_toReal hNh_lt.ne]
        rw [← hNh, ENNReal.ofReal_rpow_of_nonneg hNh0 (by norm_num), Real.rpow_two]
      rw [hNh_eq, ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), Real.rpow_two,
        ← ENNReal.ofReal_add (sq_nonneg Nh) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hδ1 : δ ≤ 1 := min_le_left _ _
      nlinarith
    have hdiff_L2 : ∑ k ∈ Finset.range N,
        ∫⁻ x : Space d, ‖avgOp (fun y => dyadicSobolevKernel part s (k + 1) y)
            ((2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ))) (h - fun x => φ x) x‖ₑ ^ (2 : ℝ) ≤
        ENNReal.ofReal ((N : ℝ) * A ^ 2 * δ ^ 2) := by
      have hdiff_eq : ∫⁻ x : Space d, ‖(h - fun x => φ x) x‖ₑ ^ (2 : ℝ) ≤
          ENNReal.ofReal (δ ^ 2) := by
        rw [← eLpNorm_two_rpow_two hdiff_sm]
        refine (ENNReal.rpow_le_rpow hg0_approx (by norm_num)).trans (le_of_eq ?_)
        rw [ENNReal.ofReal_rpow_of_nonneg hδ_pos.le (by norm_num), Real.rpow_two]
      have hterm_diff : ∀ k ∈ Finset.range N,
          ∫⁻ x : Space d, ‖avgOp (fun y => dyadicSobolevKernel part s (k + 1) y)
              ((2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ))) (h - fun x => φ x) x‖ₑ ^ (2 : ℝ) ≤
            ENNReal.ofReal (A ^ 2 * δ ^ 2) := by
        intro k _
        refine (lintegral_avgOp_rpow_le (dyadicSobolevKernel part s (k + 1)).continuous hdiff_sm
          ((2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ))) (by norm_num)).trans ?_
        refine (mul_le_mul' (ENNReal.rpow_le_rpow (hA_bd (k + 1) (by omega)) (by norm_num))
          hdiff_eq).trans (le_of_eq ?_)
        rw [ENNReal.ofReal_rpow_of_nonneg hA_pos.le (by norm_num), Real.rpow_two,
          ← ENNReal.ofReal_mul (by positivity)]
      refine (Finset.sum_le_sum hterm_diff).trans ?_
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        show ((N : ℕ) : ℝ≥0∞) = ENNReal.ofReal (N : ℝ) by rw [ENNReal.ofReal_natCast],
        ← ENNReal.ofReal_mul (Nat.cast_nonneg N)]
      refine ENNReal.ofReal_le_ofReal (le_of_eq ?_); ring
    refine hsum_le.trans ?_
    refine (add_le_add (mul_le_mul' le_rfl ((hschwartz N φ).trans (mul_le_mul' le_rfl hφ_L2)))
      (mul_le_mul' le_rfl hdiff_L2)).trans ?_
    rw [mul_add (ENNReal.ofReal B0), mul_add (2 : ℝ≥0∞), add_assoc]
    refine add_le_add ?_ ?_
    · rw [← mul_assoc, show (2 : ℝ≥0∞) * ENNReal.ofReal B0 = ENNReal.ofReal (2 * B0) by
        rw [h2eq, ← ENNReal.ofReal_mul (by norm_num)]]
    · rw [← mul_assoc, show (2 : ℝ≥0∞) * ENNReal.ofReal B0 = ENNReal.ofReal (2 * B0) by
          rw [h2eq, ← ENNReal.ofReal_mul (by norm_num)],
        ← ENNReal.ofReal_mul (by positivity),
        show (2 : ℝ≥0∞) * ENNReal.ofReal ((N : ℝ) * A ^ 2 * δ ^ 2) =
          ENNReal.ofReal (2 * ((N : ℝ) * A ^ 2 * δ ^ 2)) by
          rw [h2eq, ← ENNReal.ofReal_mul (by norm_num)],
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hδ1 : δ ≤ 1 := min_le_left _ _
      have hδe : δ ≤ ε / Mcoeff := min_le_right _ _
      have hδsq : δ ^ 2 ≤ δ := by nlinarith
      have hlin : 2 * B0 * ((2 * Nh + 1) * δ) + 2 * ((N : ℝ) * A ^ 2 * δ ^ 2) ≤ Mcoeff * δ := by
        rw [hMcoeff]
        nlinarith [mul_nonneg (Nat.cast_nonneg N) (sq_nonneg A)]
      have hme : Mcoeff * δ ≤ ε := by
        have := mul_le_mul_of_nonneg_left hδe hMcoeff_pos.le
        rwa [mul_div_cancel₀ _ hMcoeff_pos.ne'] at this
      exact hlin.trans hme
  have hbound_ne_top : ENNReal.ofReal (2 * B0) * (∫⁻ x : Space d, ‖h x‖ₑ ^ (2 : ℝ)) ≠ ⊤ := by
    rw [← eLpNorm_two_rpow_two hh_sm]
    exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hh.eLpNorm_lt_top.ne)).ne
  exact ENNReal.le_of_forall_pos_le_add fun ε hε _ => by
    have h0 := hfin (ε : ℝ) (NNReal.coe_pos.mpr hε)
    rwa [ENNReal.ofReal_coe_nnreal] at h0

/-- Abstract Marcinkiewicz interpolation for a sequence of convolution-averaging operators
`h ↦ avgOp (K k) (r k) h` with uniform `L¹` kernel bound `A` and `L² → ℓ²(L²)` bound `B`. -/
private lemma marcinkiewicz_avgOp_bound {d : ℕ} {q A B : ℝ} (hq : 2 < q) (hA_pos : 0 < A)
    (hB_pos : 0 < B) (K : ℕ → SchwartzMap (Space d) ℂ) (r : ℕ → ℝ)
    (hA_bd : ∀ k : ℕ, ∫⁻ y : Space d, ‖K k y‖ₑ ≤ ENNReal.ofReal A)
    (hB_bd : ∀ (h : Space d → ℂ), StronglyMeasurable h → MemLp h 2 volume →
      ∑' k : ℕ, ∫⁻ x : Space d, ‖avgOp (fun y => K k y) (r k) h x‖ₑ ^ (2 : ℝ) ≤
        ENNReal.ofReal B * ∫⁻ x : Space d, ‖h x‖ₑ ^ (2 : ℝ))
    {g : Space d → ℂ} (hgm : StronglyMeasurable g) (hg_bd : ∃ Mg : ℝ, ∀ x : Space d, ‖g x‖ ≤ Mg)
    (hg_lt : ∫⁻ x : Space d, ‖g x‖ₑ ^ q < ⊤)
    (hFk_sm : ∀ k : ℕ, StronglyMeasurable (avgOp (fun y => K k y) (r k) g)) :
    ∑' k : ℕ, ∫⁻ x : Space d, ‖avgOp (fun y => K k y) (r k) g x‖ₑ ^ q ≤
      ENNReal.ofReal (B / ((q - 2) * (min ((3 * A) ^ (3 - q)) ((2 * A) ^ (3 - q)) / (24 * A)))) *
        ∫⁻ x : Space d, ‖g x‖ₑ ^ q := by
  set c_low : ℝ := min ((3 * A) ^ (3 - q)) ((2 * A) ^ (3 - q)) / (24 * A) with hc_low
  have hq0 : 0 < q := by linarith
  have hc_low_pos : 0 < c_low := by
    have h1 : 0 < (3 * A) ^ (3 - q) := Real.rpow_pos_of_pos (by positivity) _
    have h2 : 0 < (2 * A) ^ (3 - q) := Real.rpow_pos_of_pos (by positivity) _
    exact div_pos (lt_min h1 h2) (by positivity)
  let hlo : ℝ → Space d → ℂ := fun t => Set.indicator {x : Space d | ‖g x‖ ≤ t} g
  let hhi : ℝ → Space d → ℂ := fun t => Set.indicator {x : Space d | t < ‖g x‖} g
  obtain ⟨Mg, hMg⟩ := hg_bd
  have hpt_trunc : ∀ (k : ℕ) (t : ℝ) (x : Space d), 0 < t →
      ENNReal.ofReal ((max (‖avgOp (fun y => K k y) (r k) g x‖ - A * t) 0) ^ 2) ≤
      ‖avgOp (fun y => K k y) (r k) (hhi t) x‖ₑ ^ (2 : ℝ) := by
    intro k t x ht
    have hset : MeasurableSet {z : Space d | ‖g z‖ ≤ t} :=
      measurableSet_le hgm.norm.measurable measurable_const
    have hset' : MeasurableSet {z : Space d | t < ‖g z‖} :=
      measurableSet_lt measurable_const hgm.norm.measurable
    have hint1 : Integrable (fun y : Space d => K k y * hlo t (x - r k • y)) volume := by
      refine (K k).integrable.mul_bdd (c := t)
        ((hgm.indicator hset).comp_measurable (by fun_prop)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun y => ?_)
      by_cases hm : ‖g (x - r k • y)‖ ≤ t
      · simp [hlo, Set.indicator_of_mem (show x - r k • y ∈ {z | ‖g z‖ ≤ t} from hm), hm]
      · simp [hlo, Set.indicator_of_notMem (show x - r k • y ∉ {z | ‖g z‖ ≤ t} from hm), ht.le]
    have hint2 : Integrable (fun y : Space d => K k y * hhi t (x - r k • y)) volume := by
      refine (K k).integrable.mul_bdd (c := max Mg 0)
        ((hgm.indicator hset').comp_measurable (by fun_prop)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun y => ?_)
      by_cases hm : t < ‖g (x - r k • y)‖
      · simp [hhi, Set.indicator_of_mem (show x - r k • y ∈ {z | t < ‖g z‖} from hm)]
        exact Or.inl (hMg _)
      · simp [hhi, Set.indicator_of_notMem (show x - r k • y ∉ {z | t < ‖g z‖} from hm)]
    have hadd : avgOp (fun y => K k y) (r k) g x =
        avgOp (fun y => K k y) (r k) (hlo t) x + avgOp (fun y => K k y) (r k) (hhi t) x := by
      unfold avgOp
      rw [← integral_add hint1 hint2]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      have hg_split : g (x - r k • y) = hlo t (x - r k • y) + hhi t (x - r k • y) := by
        by_cases hm : ‖g (x - r k • y)‖ ≤ t
        · have hnm : ¬ (t < ‖g (x - r k • y)‖) := not_lt.mpr hm
          simp [hlo, hhi, Set.indicator_of_mem (show x - r k • y ∈ {z | ‖g z‖ ≤ t} from hm),
            Set.indicator_of_notMem (show x - r k • y ∉ {z | t < ‖g z‖} from hnm)]
        · have hlt : t < ‖g (x - r k • y)‖ := not_le.mp hm
          simp [hlo, hhi, Set.indicator_of_notMem (show x - r k • y ∉ {z | ‖g z‖ ≤ t} from hm),
            Set.indicator_of_mem (show x - r k • y ∈ {z | t < ‖g z‖} from hlt)]
      dsimp only
      rw [hg_split, mul_add]
    have hlo_bd : ‖avgOp (fun y => K k y) (r k) (hlo t) x‖ ≤ A * t := by
      have h1 : ‖avgOp (fun y => K k y) (r k) (hlo t) x‖ₑ ≤ ENNReal.ofReal (A * t) := by
        unfold avgOp
        refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
        have h2 : ∫⁻ y : Space d, ‖K k y * hlo t (x - r k • y)‖ₑ ≤
            (∫⁻ y : Space d, ‖K k y‖ₑ) * ENNReal.ofReal t := by
          rw [← lintegral_mul_const _ (K k).continuous.measurable.eNorm]
          refine lintegral_mono fun y => ?_
          rw [eNorm_mul]
          refine mul_le_mul' le_rfl ?_
          rw [← ofReal_norm]
          refine ENNReal.ofReal_le_ofReal ?_
          by_cases hm : ‖g (x - r k • y)‖ ≤ t
          · simp [hlo, Set.indicator_of_mem (show x - r k • y ∈ {z | ‖g z‖ ≤ t} from hm), hm]
          · simp [hlo, Set.indicator_of_notMem (show x - r k • y ∉ {z | ‖g z‖ ≤ t} from hm), ht.le]
        refine h2.trans ?_
        rw [ENNReal.ofReal_mul hA_pos.le]
        exact mul_le_mul' (hA_bd k) le_rfl
      rw [← ofReal_norm] at h1
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h1
    have hsub : max (‖avgOp (fun y => K k y) (r k) g x‖ - A * t) 0 ≤
        ‖avgOp (fun y => K k y) (r k) (hhi t) x‖ := by
      refine max_le ?_ (norm_nonneg _)
      have htri : ‖avgOp (fun y => K k y) (r k) g x‖ ≤
          ‖avgOp (fun y => K k y) (r k) (hlo t) x‖ + ‖avgOp (fun y => K k y) (r k) (hhi t) x‖ := by
        rw [hadd]; exact norm_add_le _ _
      linarith
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num), Real.rpow_two]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (le_max_right _ _) hsub 2)
  have hlc_low : ∀ a : ℝ, 0 ≤ a →
      ENNReal.ofReal (c_low * a ^ q) ≤
        ∫⁻ t in Ioi (0 : ℝ),
          ENNReal.ofReal (t ^ (q - 3)) * ENNReal.ofReal ((max (a - A * t) 0) ^ 2) := by
    intro a ha
    rcases ha.eq_or_lt with rfl | ha_pos
    · rw [Real.zero_rpow hq0.ne', mul_zero, ENNReal.ofReal_zero]; exact bot_le
    have hsub : Icc (a / (3 * A)) (a / (2 * A)) ⊆ Ioi (0 : ℝ) := fun t ht =>
      lt_of_lt_of_le (div_pos ha_pos (by positivity)) ht.1
    refine le_trans ?_ (lintegral_mono_set hsub)
    have hconst : ∀ t ∈ Icc (a / (3 * A)) (a / (2 * A)),
        ENNReal.ofReal (min ((3 * A) ^ (3 - q)) ((2 * A) ^ (3 - q)) * a ^ (q - 3) * (a ^ 2 / 4)) ≤
        ENNReal.ofReal (t ^ (q - 3)) * ENNReal.ofReal ((max (a - A * t) 0) ^ 2) := by
      intro t ht
      have ht_pos : 0 < t := lt_of_lt_of_le (div_pos ha_pos (by positivity)) ht.1
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg ht_pos.le _)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 : min ((3 * A) ^ (3 - q)) ((2 * A) ^ (3 - q)) * a ^ (q - 3) ≤ t ^ (q - 3) := by
        rcases le_total 0 (q - 3) with hge | hle
        · have h2 : (a / (3 * A)) ^ (q - 3) ≤ t ^ (q - 3) :=
            Real.rpow_le_rpow (by positivity) ht.1 hge
          have h3 : (a / (3 * A)) ^ (q - 3) = (3 * A) ^ (3 - q) * a ^ (q - 3) := by
            rw [Real.div_rpow ha_pos.le (by positivity), div_eq_mul_inv,
              ← Real.rpow_neg (by positivity), show -(q - 3) = 3 - q by ring, mul_comm]
          rw [h3] at h2
          exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans h2
        · have h2 : (a / (2 * A)) ^ (q - 3) ≤ t ^ (q - 3) :=
            Real.rpow_le_rpow_of_nonpos ht_pos ht.2 hle
          have h3 : (a / (2 * A)) ^ (q - 3) = (2 * A) ^ (3 - q) * a ^ (q - 3) := by
            rw [Real.div_rpow ha_pos.le (by positivity), div_eq_mul_inv,
              ← Real.rpow_neg (by positivity), show -(q - 3) = 3 - q by ring, mul_comm]
          rw [h3] at h2
          exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans h2
      have h2 : a / 2 ≤ max (a - A * t) 0 := by
        refine le_trans ?_ (le_max_left _ _)
        have : A * t ≤ a / 2 := by
          have := mul_le_mul_of_nonneg_left ht.2 hA_pos.le
          have he : A * (a / (2 * A)) = a / 2 := by field_simp
          linarith
        linarith
      have h3 : a ^ 2 / 4 ≤ (max (a - A * t) 0) ^ 2 := by
        have := pow_le_pow_left₀ (by positivity) h2 2
        linarith
      exact mul_le_mul h1 h3 (by positivity) (by positivity)
    refine le_trans ?_ (setLIntegral_mono' measurableSet_Icc hconst)
    rw [setLIntegral_const, Real.volume_Icc, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    have hlen : a / (2 * A) - a / (3 * A) = a / (6 * A) := by field_simp; ring
    rw [hlen]
    have hpow : a ^ (q - 3) * a ^ 2 * a = a ^ q := by
      rw [← Real.rpow_natCast a 2, ← Real.rpow_add ha_pos, ← Real.rpow_add_one ha_pos.ne']
      congr 1; ring
    calc c_low * a ^ q
        = min ((3 * A) ^ (3 - q)) ((2 * A) ^ (3 - q)) / (24 * A) * (a ^ (q - 3) * a ^ 2 * a) := by
          rw [hpow]
      _ = min ((3 * A) ^ (3 - q)) ((2 * A) ^ (3 - q)) * a ^ (q - 3) * (a ^ 2 / 4) * (a / (6 * A)) := by
          ring
  have hstep1 : ENNReal.ofReal c_low *
      ∑' k : ℕ, ∫⁻ x : Space d, ‖avgOp (fun y => K k y) (r k) g x‖ₑ ^ q ≤
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (q - 3)) *
        ∑' k : ℕ, ∫⁻ x : Space d, ‖avgOp (fun y => K k y) (r k) (hhi t) x‖ₑ ^ (2 : ℝ) := by
    rw [← ENNReal.tsum_mul_left]
    have hle_sum : ∑' k : ℕ, ENNReal.ofReal c_low *
        ∫⁻ x : Space d, ‖avgOp (fun y => K k y) (r k) g x‖ₑ ^ q ≤
        ∑' k : ℕ, ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (q - 3)) *
          ∫⁻ x : Space d, ‖avgOp (fun y => K k y) (r k) (hhi t) x‖ₑ ^ (2 : ℝ) := by
      refine tsum_le_tsum fun k => ?_
      let Fk : Space d → ℂ := avgOp (fun y => K k y) (r k) g
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      have h1 : ∫⁻ x : Space d, ENNReal.ofReal c_low * ‖Fk x‖ₑ ^ q ≤
          ∫⁻ x : Space d, ∫⁻ t in Ioi (0 : ℝ),
            ENNReal.ofReal (t ^ (q - 3)) * ENNReal.ofReal ((max (‖Fk x‖ - A * t) 0) ^ 2) := by
        refine lintegral_mono fun x => ?_
        rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq0.le,
          ← ENNReal.ofReal_mul hc_low_pos.le]
        exact hlc_low ‖Fk x‖ (norm_nonneg _)
      refine h1.trans ?_
      have hmeas_xt : Measurable (Function.uncurry fun (x : Space d) (t : ℝ) =>
          ENNReal.ofReal (t ^ (q - 3)) * ENNReal.ofReal ((max (‖Fk x‖ - A * t) 0) ^ 2)) := by
        have hm1 : Measurable fun z : Space d × ℝ => ENNReal.ofReal (z.2 ^ (q - 3)) :=
          ENNReal.measurable_ofReal.comp (measurable_snd.pow_const _)
        have hm2 : Measurable fun z : Space d × ℝ =>
            ENNReal.ofReal ((max (‖Fk z.1‖ - A * z.2) 0) ^ 2) :=
          ENNReal.measurable_ofReal.comp
            (((((hFk_sm k).norm.measurable.comp measurable_fst).sub
              (measurable_const.mul measurable_snd)).max measurable_const).pow_const 2)
        exact hm1.mul hm2
      rw [lintegral_lintegral_swap hmeas_xt.aemeasurable]
      refine setLIntegral_mono' measurableSet_Ioi fun t ht => ?_
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono fun x => mul_le_mul' le_rfl (hpt_trunc k t x ht)
    refine hle_sum.trans ?_
    refine (tsum_lintegral_le _ _).trans (setLIntegral_mono' measurableSet_Ioi fun t _ => ?_)
    rw [← ENNReal.tsum_mul_left]
  have hstep2 : ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (q - 3)) *
      ∑' k : ℕ, ∫⁻ x : Space d, ‖avgOp (fun y => K k y) (r k) (hhi t) x‖ₑ ^ (2 : ℝ) ≤
      ENNReal.ofReal B * ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (q - 3)) *
        ∫⁻ x : Space d, ‖hhi t x‖ₑ ^ (2 : ℝ) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' measurableSet_Ioi fun t ht => ?_
    have hset' : MeasurableSet {z : Space d | t < ‖g z‖} :=
      measurableSet_lt measurable_const hgm.norm.measurable
    have hhhi_sm : StronglyMeasurable (hhi t) := hgm.indicator hset'
    have hhhi_mem : MemLp (hhi t) 2 volume := by
      rw [memLp_iff_eLpNorm_of_pos (by norm_num),
        eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hhhi_sm.aestronglyMeasurable]
      simp only [ENNReal.toReal_ofNat, one_div]
      have hbd2 : ∫⁻ x : Space d, ‖hhi t x‖ₑ ^ (2 : ℝ) ≤
          ENNReal.ofReal (t ^ (2 - q)) * ∫⁻ x : Space d, ‖g x‖ₑ ^ q := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_mono fun x => ?_
        by_cases hm : t < ‖g x‖
        · simp only [hhi, Set.indicator_of_mem (show x ∈ {z | t < ‖g z‖} from hm)]
          rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num),
            ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq0.le,
            ← ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _)]
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 : t ^ (q - 2) ≤ ‖g x‖ ^ (q - 2) :=
            Real.rpow_le_rpow ht.le hm.le (by linarith)
          have h2 : ‖g x‖ ^ (2 : ℝ) * t ^ (q - 2) ≤ ‖g x‖ ^ q := by
            calc ‖g x‖ ^ (2 : ℝ) * t ^ (q - 2) ≤ ‖g x‖ ^ (2 : ℝ) * ‖g x‖ ^ (q - 2) :=
                  mul_le_mul_of_nonneg_left h1 (by positivity)
              _ = ‖g x‖ ^ q := by
                  rw [← Real.rpow_add (ht.trans hm)]; congr 1; ring
          have h3 : t ^ (2 - q) * t ^ (q - 2) = 1 := by
            rw [← Real.rpow_add ht]; simp
          have h2q : 0 ≤ t ^ (2 - q) := Real.rpow_nonneg ht.le _
          calc ‖g x‖ ^ (2 : ℝ) = (t ^ (2 - q) * t ^ (q - 2)) * ‖g x‖ ^ (2 : ℝ) := by
                rw [h3, one_mul]
            _ = t ^ (2 - q) * (‖g x‖ ^ (2 : ℝ) * t ^ (q - 2)) := by ring
            _ ≤ t ^ (2 - q) * ‖g x‖ ^ q := mul_le_mul_of_nonneg_left h2 h2q
        · simp [hhi, Set.indicator_of_notMem (show x ∉ {z | t < ‖g z‖} from hm)]
      exact ENNReal.rpow_lt_top_of_nonneg (by norm_num)
        (lt_of_le_of_lt hbd2 (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hg_lt)).ne
    calc ENNReal.ofReal (t ^ (q - 3)) *
          ∑' k : ℕ, ∫⁻ x : Space d, ‖avgOp (fun y => K k y) (r k) (hhi t) x‖ₑ ^ (2 : ℝ)
        ≤ ENNReal.ofReal (t ^ (q - 3)) *
            (ENNReal.ofReal B * ∫⁻ x : Space d, ‖hhi t x‖ₑ ^ (2 : ℝ)) :=
          mul_le_mul' le_rfl (hB_bd (hhi t) hhhi_sm hhhi_mem)
      _ = ENNReal.ofReal B *
            (ENNReal.ofReal (t ^ (q - 3)) * ∫⁻ x : Space d, ‖hhi t x‖ₑ ^ (2 : ℝ)) := by ring
  have hstep3 : ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (q - 3)) *
      ∫⁻ x : Space d, ‖hhi t x‖ₑ ^ (2 : ℝ) =
      ENNReal.ofReal (1 / (q - 2)) * ∫⁻ x : Space d, ‖g x‖ₑ ^ q := by
    have hmeas_tx : Measurable (Function.uncurry fun (t : ℝ) (x : Space d) =>
        ENNReal.ofReal (t ^ (q - 3)) * ‖hhi t x‖ₑ ^ (2 : ℝ)) := by
      have h1 : (Function.uncurry fun (t : ℝ) (x : Space d) =>
          ENNReal.ofReal (t ^ (q - 3)) * ‖hhi t x‖ₑ ^ (2 : ℝ)) =
          Set.indicator {z : ℝ × Space d | z.1 < ‖g z.2‖}
            (fun z => ENNReal.ofReal (z.1 ^ (q - 3)) * ‖g z.2‖ₑ ^ (2 : ℝ)) := by
        funext ⟨t, x⟩
        by_cases hm : t < ‖g x‖
        · simp [hhi, Set.indicator_of_mem (show x ∈ {z | t < ‖g z‖} from hm),
            Set.indicator_of_mem (show (t, x) ∈ {z : ℝ × Space d | z.1 < ‖g z.2‖} from hm)]
        · simp [hhi, Set.indicator_of_notMem (show x ∉ {z | t < ‖g z‖} from hm),
            Set.indicator_of_notMem (show (t, x) ∉ {z : ℝ × Space d | z.1 < ‖g z.2‖} from hm)]
      rw [h1]
      have hms : MeasurableSet {z : ℝ × Space d | z.1 < ‖g z.2‖} :=
        measurableSet_lt measurable_fst (hgm.norm.measurable.comp measurable_snd)
      exact ((ENNReal.measurable_ofReal.comp (measurable_fst.pow_const _)).mul
        ((hgm.measurable.eNorm.comp measurable_snd).pow_const 2)).indicator hms
    have hrew : (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (q - 3)) *
        ∫⁻ x : Space d, ‖hhi t x‖ₑ ^ (2 : ℝ)) =
        ∫⁻ t in Ioi (0 : ℝ), ∫⁻ x : Space d,
          ENNReal.ofReal (t ^ (q - 3)) * ‖hhi t x‖ₑ ^ (2 : ℝ) := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    rw [hrew, lintegral_lintegral_swap hmeas_tx.aemeasurable, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun x => ?_
    have hinner : (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (q - 3)) * ‖hhi t x‖ₑ ^ (2 : ℝ)) =
        (∫⁻ t in Ioo (0 : ℝ) ‖g x‖, ENNReal.ofReal (t ^ (q - 3))) * ‖g x‖ₑ ^ (2 : ℝ) := by
      have hm_pow : Measurable (fun t : ℝ => ENNReal.ofReal (t ^ (q - 3))) :=
        ENNReal.measurable_ofReal.comp (measurable_id.pow_const (q - 3))
      rw [← lintegral_mul_const _ hm_pow, ← lintegral_indicator measurableSet_Ioi,
        ← lintegral_indicator measurableSet_Ioo]
      refine lintegral_congr fun t => ?_
      by_cases ht0 : 0 < t
      · by_cases htg : t < ‖g x‖
        · simp [hhi, Set.indicator_of_mem (show t ∈ Ioi (0 : ℝ) from ht0),
            Set.indicator_of_mem (show x ∈ {z | t < ‖g z‖} from htg),
            Set.indicator_of_mem (show t ∈ Ioo 0 ‖g x‖ from ⟨ht0, htg⟩)]
        · simp [hhi, Set.indicator_of_mem (show t ∈ Ioi (0 : ℝ) from ht0),
            Set.indicator_of_notMem (show x ∉ {z | t < ‖g z‖} from htg),
            Set.indicator_of_notMem (show t ∉ Ioo 0 ‖g x‖ from fun h => htg h.2)]
      · simp [Set.indicator_of_notMem (show t ∉ Ioi (0 : ℝ) from ht0),
          Set.indicator_of_notMem (show t ∉ Ioo 0 ‖g x‖ from fun h => ht0 h.1)]
    rw [hinner]
    rcases (norm_nonneg (g x)).eq_or_lt with h0 | hpos
    · rw [← ofReal_norm, ← h0, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_pos (by norm_num),
        ENNReal.zero_rpow_of_pos hq0, mul_zero, mul_zero]
    have hint_rpow : ∫⁻ t in Ioo (0 : ℝ) ‖g x‖, ENNReal.ofReal (t ^ (q - 3)) =
        ENNReal.ofReal (‖g x‖ ^ (q - 2) / (q - 2)) := by
      have hint_ioc : IntegrableOn (fun t : ℝ => t ^ (q - 3)) (Ioc 0 ‖g x‖) volume :=
        (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < q - 3)).1
      have hint_ioo : IntegrableOn (fun t : ℝ => t ^ (q - 3)) (Ioo 0 ‖g x‖) volume :=
        hint_ioc.mono_set Ioo_subset_Ioc_self
      have hae_nn : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) ‖g x‖), 0 ≤ t ^ (q - 3) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        exact Real.rpow_nonneg ht.1.le _
      rw [← ofReal_integral_eq_lintegral_ofReal hint_ioo hae_nn]
      congr 1
      rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hpos.le,
        integral_rpow (Or.inl (by linarith : -1 < q - 3))]
      have h1 : q - 3 + 1 = q - 2 := by ring
      rw [h1, Real.zero_rpow (by linarith), sub_zero]
    rw [hint_rpow, ← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg hpos.le (by norm_num),
      ENNReal.ofReal_rpow_of_nonneg hpos.le hq0.le, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have h2 : ‖g x‖ ^ (q - 2) * ‖g x‖ ^ (2 : ℝ) = ‖g x‖ ^ q := by
      rw [← Real.rpow_add hpos]; congr 1; ring
    calc ‖g x‖ ^ (q - 2) / (q - 2) * ‖g x‖ ^ (2 : ℝ)
        = 1 / (q - 2) * (‖g x‖ ^ (q - 2) * ‖g x‖ ^ (2 : ℝ)) := by ring
      _ = 1 / (q - 2) * ‖g x‖ ^ q := by rw [h2]
  have hcomb := (hstep1.trans hstep2).trans (by rw [hstep3])
  have hmul_inv := mul_le_mul' (le_refl (ENNReal.ofReal c_low⁻¹)) hcomb
  rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hc_low_pos.le),
    inv_mul_cancel₀ hc_low_pos.ne', ENNReal.ofReal_one, one_mul] at hmul_inv
  refine hmul_inv.trans (le_of_eq ?_)
  rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hc_low_pos.le),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  field_simp

private lemma dyadicSobolev_avgOp_eq {d : ℕ} (part : RadialDyadicPartition d) (s : ℝ)
    (f : SchwartzMap (Space d) ℂ) (k : ℕ) :
    avgOp (fun y => dyadicSobolevKernel part s (k + 1) y)
        ((2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)))
        (invFourierTransform (fun ξ => sobolevWeight s ξ * fourierTransform (fun x => f x) ξ)) =
    (((2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * s) : ℝ) : ℂ) • inhomLPPiece part (k + 1) f := by
  let r : ℝ := (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ))
  have hGi : Integrable (fun ξ => sobolevWeight s ξ * fourierTransform (fun x => f x) ξ) volume :=
    integrable_sobolevWeight_mul_fourier s f
  funext x
  rw [← invFourierTransform_mul_eq_avgOp (dyadicSobolevKernel part s (k + 1)) r hGi x]
  unfold inhomLPPiece
  rw [if_neg (Nat.succ_ne_zero k)]
  unfold freqProj
  rw [← congrFun (invFourierTransform_const_mul _ _) x]
  unfold invFourierTransform
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  dsimp only
  have hft : fourierTransform (fun y => dyadicSobolevKernel part s (k + 1) y) (r • ξ) =
      dyadicSobolevSym part s (k + 1) (r • ξ) :=
    fourierTransform_fourierInv (dyadicSobolevSym part s (k + 1)) (r • ξ)
  rw [hft]
  show (part.η (r • ξ) *
      ((((2 : ℝ) ^ (-2 * ((k + 1 : ℕ) : ℤ)) + 4 * Real.pi ^ 2 * ‖r • ξ‖ ^ 2) ^ (-s / 2) : ℝ) : ℂ)) *
      (sobolevWeight s ξ * fourierTransform (fun y => f y) ξ) * ePhase (inner ℝ x ξ) =
    (((2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * s) : ℝ) : ℂ) *
      (part.η (r • ξ) * fourierTransform (fun y => f y) ξ) * ePhase (inner ℝ x ξ)
  have hreal : ((2 : ℝ) ^ (-2 * ((k + 1 : ℕ) : ℤ)) + 4 * Real.pi ^ 2 * ‖r • ξ‖ ^ 2) ^ (-s / 2) *
      (1 + 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) ^ (s / 2) = (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * s) := by
    have hr2 : ‖r • ξ‖ ^ 2 = (2 : ℝ) ^ (-2 * ((k + 1 : ℕ) : ℤ)) * ‖ξ‖ ^ 2 := by
      rw [norm_two_zpow_smul, mul_pow]
      congr 1
      rw [← zpow_natCast, ← zpow_mul]
      congr 1; ring
    rw [hr2, show (2 : ℝ) ^ (-2 * ((k + 1 : ℕ) : ℤ)) +
        4 * Real.pi ^ 2 * ((2 : ℝ) ^ (-2 * ((k + 1 : ℕ) : ℤ)) * ‖ξ‖ ^ 2) =
        (2 : ℝ) ^ (-2 * ((k + 1 : ℕ) : ℤ)) * (1 + 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) by ring,
      Real.mul_rpow (by positivity) (by positivity), mul_assoc,
      ← Real.rpow_add (sobolevWeight_pos ξ)]
    have h0 : -s / 2 + s / 2 = 0 := by ring
    rw [h0, Real.rpow_zero, mul_one]
    rw [← Real.rpow_intCast, ← Real.rpow_mul (by norm_num)]
    congr 1
    push_cast; ring
  unfold sobolevWeight
  calc (part.η (r • ξ) *
          ((((2 : ℝ) ^ (-2 * ((k + 1 : ℕ) : ℤ)) + 4 * Real.pi ^ 2 * ‖r • ξ‖ ^ 2) ^ (-s / 2) : ℝ) : ℂ)) *
          ((((1 + 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) *
            fourierTransform (fun y => f y) ξ) * ePhase (inner ℝ x ξ)
      = ((((2 : ℝ) ^ (-2 * ((k + 1 : ℕ) : ℤ)) + 4 * Real.pi ^ 2 * ‖r • ξ‖ ^ 2) ^ (-s / 2) *
          (1 + 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) *
          (part.η (r • ξ) * fourierTransform (fun y => f y) ξ) * ePhase (inner ℝ x ξ) := by
        push_cast; ring
    _ = _ := by rw [hreal]

private lemma tsum_zero_add_rpow_le {a : ℕ → ℝ≥0∞} {C0 C1 q : ℝ} (hq : 0 < q) (hC0 : 0 < C0)
    (hC1 : 0 < C1) {G : ℝ≥0∞} (h0 : a 0 ≤ ENNReal.ofReal (C0 ^ q) * G ^ q)
    (h1 : ∑' k : ℕ, a (k + 1) ≤ ENNReal.ofReal C1 * G ^ q) :
    (∑' k : ℕ, a k) ^ (1 / q) ≤ ENNReal.ofReal ((C0 ^ q + C1) ^ (1 / q)) * G := by
  have hsum : ∑' k : ℕ, a k = a 0 + ∑' k : ℕ, a (k + 1) := by
    rw [ENNReal.tsum_eq_iSup_nat, ENNReal.tsum_eq_iSup_nat, ENNReal.add_iSup]
    refine le_antisymm (iSup_le fun n => ?_) (iSup_le fun n => ?_)
    · cases n with
      | zero => simp
      | succ n =>
        refine le_iSup_of_le n ?_
        rw [Finset.sum_range_succ', add_comm]
    · refine le_iSup_of_le (n + 1) ?_
      rw [Finset.sum_range_succ', add_comm]
  have hC0q : 0 < C0 ^ q := Real.rpow_pos_of_pos hC0 q
  have hcomb : ∑' k : ℕ, a k ≤ ENNReal.ofReal (C0 ^ q + C1) * G ^ q := by
    rw [hsum]
    calc a 0 + ∑' k : ℕ, a (k + 1)
        ≤ ENNReal.ofReal (C0 ^ q) * G ^ q + ENNReal.ofReal C1 * G ^ q := add_le_add h0 h1
      _ = (ENNReal.ofReal (C0 ^ q) + ENNReal.ofReal C1) * G ^ q := (add_mul _ _ _).symm
      _ = ENNReal.ofReal (C0 ^ q + C1) * G ^ q := by rw [← ENNReal.ofReal_add hC0q.le hC1.le]
  calc (∑' k : ℕ, a k) ^ (1 / q)
      ≤ (ENNReal.ofReal (C0 ^ q + C1) * G ^ q) ^ (1 / q) :=
        ENNReal.rpow_le_rpow hcomb (one_div_pos.mpr hq).le
    _ = ENNReal.ofReal (C0 ^ q + C1) ^ (1 / q) * (G ^ q) ^ (1 / q) :=
        ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.mpr hq).le
    _ = ENNReal.ofReal ((C0 ^ q + C1) ^ (1 / q)) * G := by
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (one_div_pos.mpr hq).le,
          ← ENNReal.rpow_mul, mul_one_div_cancel hq.ne', ENNReal.rpow_one]

private lemma besov_le_sobolev_aux {d : ℕ} (part : RadialDyadicPartition d)
    {s q C0 A B : ℝ} (hq : 2 < q) (hC0 : 0 < C0) (hA_pos : 0 < A) (hB_pos : 0 < B)
    (K : ℕ → SchwartzMap (Space d) ℂ) (r : ℕ → ℝ)
    (hA_bd : ∀ k : ℕ, ∫⁻ y : Space d, ‖K k y‖ₑ ≤ ENNReal.ofReal A)
    (hB_bd : ∀ (h : Space d → ℂ), StronglyMeasurable h → MemLp h 2 volume →
      ∑' k : ℕ, ∫⁻ x : Space d, ‖avgOp (fun y => K k y) (r k) h x‖ₑ ^ (2 : ℝ) ≤
        ENNReal.ofReal B * ∫⁻ x : Space d, ‖h x‖ₑ ^ (2 : ℝ))
    (f : SchwartzMap (Space d) ℂ) (g : Space d → ℂ)
    (hgm0 : StronglyMeasurable g)
    (hg_bd0 : ∃ Mg : ℝ, ∀ x : Space d, ‖g x‖ ≤ Mg)
    (hp0_0 : eLpNorm (inhomLPPiece part 0 f) (ENNReal.ofReal q) volume ≤
      ENNReal.ofReal C0 * eLpNorm g (ENNReal.ofReal q) volume)
    (hpiece_fun0 : ∀ k : ℕ,
      avgOp (fun y => K k y) (r k) g =
      (((2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * s) : ℝ) : ℂ) • inhomLPPiece part (k + 1) f) :
    besovNorm part s q q f ≤
      ENNReal.ofReal ((C0 ^ q + B / ((q - 2) * (min ((3 * A) ^ (3 - q)) ((2 * A) ^ (3 - q)) / (24 * A)))) ^ (1 / q)) *
        eLpNorm g (ENNReal.ofReal q) volume := by
  set c_low : ℝ := min ((3 * A) ^ (3 - q)) ((2 * A) ^ (3 - q)) / (24 * A) with hc_low
  have hq0 : 0 < q := by linarith
  have hc_low_pos : 0 < c_low := by
    have h1 : 0 < (3 * A) ^ (3 - q) := Real.rpow_pos_of_pos (by positivity) _
    have h2 : 0 < (2 * A) ^ (3 - q) := Real.rpow_pos_of_pos (by positivity) _
    exact div_pos (lt_min h1 h2) (by positivity)
  have hC_hi_q_pos : 0 < B / ((q - 2) * c_low) := div_pos hB_pos (mul_pos (by linarith) hc_low_pos)
  have hC_pos : 0 < (C0 ^ q + B / ((q - 2) * c_low)) ^ (1 / q) :=
    Real.rpow_pos_of_pos (add_pos (Real.rpow_pos_of_pos hC0 q) hC_hi_q_pos) _
  by_cases htop : eLpNorm g (ENNReal.ofReal q) volume = ⊤
  · rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hC_pos).ne']
    exact le_top
  have hg_lt : ∫⁻ x : Space d, ‖g x‖ₑ ^ q < ⊤ := by
    rw [← eLpNorm_rpow_eq_lintegral hgm0 hq0]
    exact ENNReal.rpow_lt_top_of_nonneg hq0.le htop
  have hpiece_eq : ∀ k : ℕ,
      (ENNReal.ofReal ((2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * s)) *
        eLpNorm (inhomLPPiece part (k + 1) f) (ENNReal.ofReal q) volume) ^ q =
      ∫⁻ x : Space d, ‖avgOp (fun y => K k y) (r k) g x‖ₑ ^ q := by
    intro k
    have hsm : StronglyMeasurable (avgOp (fun y => K k y) (r k) g) := by
      rw [hpiece_fun0 k]
      exact (stronglyMeasurable_inhomLPPiece part (k + 1) f).const_smul _
    rw [← eLpNorm_rpow_eq_lintegral hsm hq0, hpiece_fun0 k, eLpNorm_const_smul]
    congr 1
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hhigh : ∑' k : ℕ, ∫⁻ x : Space d, ‖avgOp (fun y => K k y) (r k) g x‖ₑ ^ q ≤
      ENNReal.ofReal (B / ((q - 2) * c_low)) * eLpNorm g (ENNReal.ofReal q) volume ^ q := by
    rw [eLpNorm_rpow_eq_lintegral hgm0 hq0]
    exact marcinkiewicz_avgOp_bound hq hA_pos hB_pos K r hA_bd hB_bd hgm0 hg_bd0 hg_lt
      (fun k => by rw [hpiece_fun0 k]; exact (stronglyMeasurable_inhomLPPiece part (k + 1) f).const_smul _)
  have hzero : (ENNReal.ofReal ((2 : ℝ) ^ (((0 : ℕ) : ℝ) * s)) *
      eLpNorm (inhomLPPiece part 0 f) (ENNReal.ofReal q) volume) ^ q ≤
      ENNReal.ofReal (C0 ^ q) * eLpNorm g (ENNReal.ofReal q) volume ^ q := by
    rw [Nat.cast_zero, zero_mul, Real.rpow_zero, ENNReal.ofReal_one, one_mul]
    calc (eLpNorm (inhomLPPiece part 0 f) (ENNReal.ofReal q) volume) ^ q
        ≤ (ENNReal.ofReal C0 * eLpNorm g (ENNReal.ofReal q) volume) ^ q :=
          ENNReal.rpow_le_rpow hp0_0 hq0.le
      _ = ENNReal.ofReal (C0 ^ q) * eLpNorm g (ENNReal.ofReal q) volume ^ q := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ENNReal.ofReal_rpow_of_nonneg hC0.le hq0.le]
  have hhi : ∑' k : ℕ, (ENNReal.ofReal ((2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * s)) *
      eLpNorm (inhomLPPiece part (k + 1) f) (ENNReal.ofReal q) volume) ^ q ≤
      ENNReal.ofReal (B / ((q - 2) * c_low)) * eLpNorm g (ENNReal.ofReal q) volume ^ q := by
    simp_rw [hpiece_eq]
    exact hhigh
  exact tsum_zero_add_rpow_le hq0 hC0 hC_hi_q_pos hzero hhi

/-- **Part 2**: `(∑_k (2^{ks} ‖P_k f‖_q)^q)^{1/q} ≤ C ‖f‖_{L^q_s}` for `2 < q < ∞`. -/
private lemma besov_le_sobolev (d : ℕ) (_hd : 3 ≤ d) (part : RadialDyadicPartition d)
    (s q : ℝ) (hq : 2 < q) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : SchwartzMap (Space d) ℂ,
      besovNorm part s q q f ≤ ENNReal.ofReal C * sobolevNorm s q f := by
  have hq1 : 1 < q := by linarith
  obtain ⟨C0, hC0, hpiece0⟩ := besov_piece_zero_le_sobolev d part s q hq1
  obtain ⟨A, hA_pos, hA_bd⟩ := uniform_L1_bound_dyadicSobolevKernel d part s
  obtain ⟨B, hB_pos, hB_bd⟩ := uniform_L2_sq_bound_dyadicSobolev d part s
  let c_low : ℝ := min ((3 * A) ^ (3 - q)) ((2 * A) ^ (3 - q)) / (24 * A)
  have hc_low_pos : 0 < c_low := by
    have h1 : 0 < (3 * A) ^ (3 - q) := Real.rpow_pos_of_pos (by positivity) _
    have h2 : 0 < (2 * A) ^ (3 - q) := Real.rpow_pos_of_pos (by positivity) _
    exact div_pos (lt_min h1 h2) (by positivity)
  have hC_pos : 0 < (C0 ^ q + B / ((q - 2) * c_low)) ^ (1 / q) :=
    Real.rpow_pos_of_pos (add_pos (Real.rpow_pos_of_pos hC0 q) (div_pos hB_pos (mul_pos (by linarith) hc_low_pos))) _
  refine ⟨(C0 ^ q + B / ((q - 2) * c_low)) ^ (1 / q), hC_pos, fun f => ?_⟩
  have hGm : StronglyMeasurable
      (fun ξ : Space d => sobolevWeight s ξ * fourierTransform (fun x => f x) ξ) :=
    (contDiff_sobolevWeight s).continuous.stronglyMeasurable.mul
      (stronglyMeasurable_fourierTransform_schwartz f)
  have hgm0 : StronglyMeasurable
      (invFourierTransform (fun ξ : Space d => sobolevWeight s ξ * fourierTransform (fun x => f x) ξ)) :=
    stronglyMeasurable_invFourierTransform hGm
  have hg_bd0 : ∃ Mg : ℝ, ∀ x : Space d,
      ‖invFourierTransform (fun ξ : Space d => sobolevWeight s ξ * fourierTransform (fun x => f x) ξ) x‖ ≤ Mg := by
    refine ⟨∫ ξ : Space d, ‖sobolevWeight s ξ * fourierTransform (fun x => f x) ξ‖, fun x => ?_⟩
    unfold invFourierTransform
    calc ‖∫ ξ : Space d, sobolevWeight s ξ * fourierTransform (fun x => f x) ξ * ePhase (inner ℝ x ξ)‖
        ≤ ∫ ξ : Space d, ‖sobolevWeight s ξ * fourierTransform (fun x => f x) ξ * ePhase (inner ℝ x ξ)‖ :=
          norm_integral_le_integral_norm _
      _ = ∫ ξ : Space d, ‖sobolevWeight s ξ * fourierTransform (fun x => f x) ξ‖ := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
          dsimp only
          rw [norm_mul, norm_ePhase, mul_one]
  have hsob_eq0 : sobolevNorm s q f =
      eLpNorm (invFourierTransform (fun ξ : Space d => sobolevWeight s ξ * fourierTransform (fun x => f x) ξ))
        (ENNReal.ofReal q) volume := by
    unfold sobolevNorm sobolevWeight
    rfl
  rw [hsob_eq0]
  have hp0_0 : eLpNorm (inhomLPPiece part 0 f) (ENNReal.ofReal q) volume ≤
      ENNReal.ofReal C0 * eLpNorm
        (invFourierTransform (fun ξ : Space d => sobolevWeight s ξ * fourierTransform (fun x => f x) ξ))
        (ENNReal.ofReal q) volume := by
    rw [← hsob_eq0]
    exact hpiece0 f
  exact besov_le_sobolev_aux part hq hC0 hA_pos hB_pos
    (fun k => dyadicSobolevKernel part s (k + 1))
    (fun k => (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)))
    (fun k => hA_bd (k + 1) (by omega)) hB_bd f _ hgm0 hg_bd0 hp0_0
    (dyadicSobolev_avgOp_eq part s f)

/-! ### Low frequencies -/

/-- `ζ ↦ ‖ζ‖ η(ζ)` as a Schwartz function. -/
private lemma exists_schwartz_norm_mul_eta {d : ℕ} (part : RadialDyadicPartition d) :
    ∃ ψ : SchwartzMap (Space d) ℂ, ∀ ζ, ψ ζ = ((‖ζ‖ : ℝ) : ℂ) * part.η ζ := by
  have hc : HasCompactSupport fun ζ : Space d => ((‖ζ‖ : ℝ) : ℂ) * part.η ζ := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : Space d) 2) fun ζ hζ => ?_
    rw [mem_closedBall_zero_iff]
    by_contra h
    refine Function.mem_support.mp hζ ?_
    show ((‖ζ‖ : ℝ) : ℂ) * part.η ζ = 0
    rw [eta_eq_zero_of_le_norm part (not_le.mp h).le, mul_zero]
  have hs : ContDiff ℝ (∞ : WithTop ℕ∞) fun ζ : Space d => ((‖ζ‖ : ℝ) : ℂ) * part.η ζ := by
    rw [contDiff_iff_contDiffAt]
    intro ζ
    by_cases h0 : ζ = 0
    · have hev : (fun ζ : Space d => ((‖ζ‖ : ℝ) : ℂ) * part.η ζ) =ᶠ[nhds ζ] fun _ => 0 := by
        have hb : Metric.ball (0 : Space d) (1 / 2) ∈ nhds ζ := by
          rw [h0]
          exact Metric.ball_mem_nhds _ (by norm_num)
        filter_upwards [hb] with y hy
        rw [mem_ball_zero_iff] at hy
        rw [eta_eq_zero_of_norm_le part hy.le, mul_zero]
      exact contDiffAt_const.congr_of_eventuallyEq hev
    · have h1 : ContDiffAt ℝ (∞ : WithTop ℕ∞) (fun ζ : Space d => ((‖ζ‖ : ℝ) : ℂ)) ζ :=
        Complex.ofRealCLM.contDiff.contDiffAt.comp ζ (contDiffAt_norm_of_ne_zero h0)
      exact h1.mul part.smooth.contDiffAt
  exact ⟨hc.toSchwartzMap hs, fun ζ => rfl⟩

/-- `r_j = 2^{j-1}`. -/
private def lowScale (j : ℕ) : ℝ := (2 : ℝ) ^ ((j : ℤ) - 1)

private lemma lowScale_pos (j : ℕ) : 0 < lowScale j := by
  unfold lowScale
  positivity

private lemma lowScale_inv (j : ℕ) : (lowScale j)⁻¹ = 2 * (1 / 2 : ℝ) ^ j := by
  unfold lowScale
  rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast, zpow_one, inv_div, one_div, inv_pow]
  exact div_eq_mul_inv _ _

/-- For `0 < ‖ξ‖ ≤ 2` only the scales `2^{1-j}`, `j ≥ 0`, occur in the partition of unity. -/
private lemma hasSum_eta_lowScale {d : ℕ} (part : RadialDyadicPartition d) {ξ : Space d}
    (h0 : ξ ≠ 0) (h : ‖ξ‖ ≤ 2) : HasSum (fun j : ℕ => part.η (lowScale j • ξ)) 1 := by
  have hinj : Function.Injective (fun j : ℕ => 1 - (j : ℤ)) := by
    intro a b hab
    have h' : 1 - (a : ℤ) = 1 - (b : ℤ) := hab
    omega
  have hout : ∀ k : ℤ, k ∉ Set.range (fun j : ℕ => 1 - (j : ℤ)) →
      part.η ((2 : ℝ) ^ (-k) • ξ) = 0 := by
    intro k hk
    have hk0 : 2 ≤ k := by
      by_contra hlt
      apply hk
      refine ⟨(1 - k).toNat, ?_⟩
      show 1 - (((1 - k).toNat : ℕ) : ℤ) = k
      omega
    apply eta_eq_zero_of_norm_le
    rw [norm_two_zpow_smul]
    have h1 : (2 : ℝ) ^ (-k) ≤ (2 : ℝ) ^ (-2 : ℤ) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    have h2 : (2 : ℝ) ^ (-2 : ℤ) = 1 / 4 := by norm_num
    rw [h2] at h1
    nlinarith [mul_le_mul_of_nonneg_right h1 (norm_nonneg ξ)]
  have hs := (hinj.hasSum_iff
    (f := fun k : ℤ => part.η ((2 : ℝ) ^ (-k) • ξ)) hout).mpr (part.partition ξ h0)
  have he : (fun j : ℕ => part.η (lowScale j • ξ)) =
      (fun k : ℤ => part.η ((2 : ℝ) ^ (-k) • ξ)) ∘ (fun j : ℕ => 1 - (j : ℤ)) := by
    funext j
    show part.η (lowScale j • ξ) = part.η ((2 : ℝ) ^ (-(1 - (j : ℤ))) • ξ)
    unfold lowScale
    rw [neg_sub]
  rw [he]
  exact hs

/-- The symbols `‖ξ‖^n σ₀(ξ) f̂(ξ)`. -/
private def lowSym {d : ℕ} (part : RadialDyadicPartition d) (f : SchwartzMap (Space d) ℂ)
    (n : ℕ) (ξ : Space d) : ℂ :=
  (((‖ξ‖ ^ n : ℝ)) : ℂ) * (lowSymbol part ξ * fourierTransform (fun x => f x) ξ)

private lemma stronglyMeasurable_lowSym {d : ℕ} (part : RadialDyadicPartition d)
    (f : SchwartzMap (Space d) ℂ) (n : ℕ) : StronglyMeasurable (lowSym part f n) := by
  have h1 : Continuous fun ξ : Space d => (((‖ξ‖ ^ n : ℝ)) : ℂ) :=
    Complex.continuous_ofReal.comp (continuous_norm.pow n)
  exact h1.stronglyMeasurable.mul
    ((stronglyMeasurable_lowSymbol part).mul (stronglyMeasurable_fourierTransform_schwartz f))

/-- A majorant of `σ₀ f̂`. -/
private lemma exists_low_majorant {d : ℕ} (part : RadialDyadicPartition d)
    (f : SchwartzMap (Space d) ℂ) :
    ∃ h : Space d → ℝ, Integrable h volume ∧ (∀ ξ, 0 ≤ h ξ) ∧
      ∀ n ξ, ‖lowSym part f n ξ‖ ≤ 2 ^ n * h ξ := by
  obtain ⟨B, hB⟩ := lowSymbol_bounded part
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  obtain ⟨g, hg⟩ := exists_schwartz_fourierTransform f
  have hgi : Integrable (fun ξ : Space d => g ξ) volume := g.integrable
  refine ⟨fun ξ => B * ‖g ξ‖, hgi.norm.const_mul B, fun ξ => by positivity, fun n ξ => ?_⟩
  show ‖(((‖ξ‖ ^ n : ℝ)) : ℂ) * (lowSymbol part ξ * fourierTransform (fun x => f x) ξ)‖ ≤ _
  rcases le_total 2 ‖ξ‖ with h | h
  · rw [lowSymbol_eq_zero part h, zero_mul, mul_zero, norm_zero]
    exact mul_nonneg (by positivity) (mul_nonneg hB0 (norm_nonneg _))
  · rw [norm_mul, norm_mul, hg ξ, Complex.norm_real,
      Real.norm_of_nonneg (pow_nonneg (norm_nonneg ξ) n)]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) h n)
      (mul_le_mul_of_nonneg_right (hB ξ) (norm_nonneg _)) (by positivity) (by positivity)

private lemma integrable_lowSym {d : ℕ} (part : RadialDyadicPartition d)
    (f : SchwartzMap (Space d) ℂ) (n : ℕ) : Integrable (lowSym part f n) volume := by
  obtain ⟨h, hh, -, hb⟩ := exists_low_majorant part f
  exact (hh.const_mul (2 ^ n)).mono' (stronglyMeasurable_lowSym part f n).aestronglyMeasurable
    (Filter.Eventually.of_forall (hb n))

/-- **Bernstein's inequality** `‖|D|^{n+1} P₀ f‖_q ≤ A ‖|D|^n P₀ f‖_q`. -/
private lemma bernstein_step (d : ℕ) (part : RadialDyadicPartition d) (q : ℝ) (hq : 1 < q) :
    ∃ A : ℝ, 0 < A ∧ ∀ (f : SchwartzMap (Space d) ℂ) (n : ℕ),
      eLpNorm (invFourierTransform (lowSym part f (n + 1))) (ENNReal.ofReal q) volume ≤
        ENNReal.ofReal A *
          eLpNorm (invFourierTransform (lowSym part f n)) (ENNReal.ofReal q) volume := by
  obtain ⟨ψ, hψ⟩ := exists_schwartz_norm_mul_eta part
  obtain ⟨M, hM⟩ := eta_bounded part
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  set k : SchwartzMap (Space d) ℂ := FourierTransformInv.fourierInv ψ with hk
  have hkψ : ∀ ζ, fourierTransform (fun y => k y) ζ = ((‖ζ‖ : ℝ) : ℂ) * part.η ζ := fun ζ => by
    rw [hk, fourierTransform_fourierInv, hψ]
  set κ : ℝ≥0∞ := ∫⁻ y : Space d, ‖k y‖ₑ with hκ
  have hκt : κ ≠ ⊤ := (lintegral_enorm_schwartz_lt_top k).ne
  refine ⟨4 * κ.toReal + 1, by positivity, fun f n => ?_⟩
  obtain ⟨h, hh, hh0, hb⟩ := exists_low_majorant part f
  set N : ℝ≥0∞ := eLpNorm (invFourierTransform (lowSym part f n)) (ENNReal.ofReal q) volume
    with hN
  let G : ℕ → Space d → ℂ := fun j ξ =>
    (((lowScale j)⁻¹ : ℝ) : ℂ) *
      (fourierTransform (fun y => k y) (lowScale j • ξ) * lowSym part f n ξ)
  have hinner : ∀ j, StronglyMeasurable fun ξ : Space d =>
      fourierTransform (fun y => k y) (lowScale j • ξ) * lowSym part f n ξ := fun j =>
    ((stronglyMeasurable_fourierTransform_schwartz k).comp_measurable
      (measurable_const_smul (lowScale j))).mul (stronglyMeasurable_lowSym part f n)
  have hGm : ∀ j, StronglyMeasurable (G j) := fun j => stronglyMeasurable_const.mul (hinner j)
  have hηb : ∀ ζ : Space d, ‖((‖ζ‖ : ℝ) : ℂ) * part.η ζ‖ ≤ 2 * M := by
    intro ζ
    rcases le_total 2 ‖ζ‖ with h2 | h2
    · rw [eta_eq_zero_of_le_norm part h2, mul_zero, norm_zero]
      positivity
    · rw [norm_mul, Complex.norm_real, norm_norm]
      exact mul_le_mul h2 (hM ζ) (norm_nonneg _) (by norm_num)
  have hGb : ∀ j ξ, ‖G j ξ‖ ≤ (1 / 2 : ℝ) ^ j * (2 * (2 * M) * (2 ^ n * h ξ)) := by
    intro j ξ
    show ‖(((lowScale j)⁻¹ : ℝ) : ℂ) *
      (fourierTransform (fun y => k y) (lowScale j • ξ) * lowSym part f n ξ)‖ ≤ _
    have h3 : (0 : ℝ) ≤ 2 * (1 / 2 : ℝ) ^ j := by positivity
    rw [norm_mul, norm_mul, Complex.norm_real, lowScale_inv, hkψ, Real.norm_of_nonneg h3]
    have h1 := mul_le_mul (hηb (lowScale j • ξ)) (hb n ξ) (norm_nonneg _) (by positivity)
    have h2 := mul_le_mul_of_nonneg_left h1 h3
    refine h2.trans (le_of_eq ?_)
    ring
  have hterm : ∀ (j : ℕ) (ξ : Space d),
      G j ξ = part.η (lowScale j • ξ) * lowSym part f (n + 1) ξ := by
    intro j ξ
    have hr := lowScale_pos j
    show (((lowScale j)⁻¹ : ℝ) : ℂ) *
      (fourierTransform (fun y => k y) (lowScale j • ξ) *
        ((((‖ξ‖ ^ n : ℝ)) : ℂ) * (lowSymbol part ξ * fourierTransform (fun x => f x) ξ))) =
      part.η (lowScale j • ξ) *
        ((((‖ξ‖ ^ (n + 1) : ℝ)) : ℂ) * (lowSymbol part ξ * fourierTransform (fun x => f x) ξ))
    rw [hkψ, norm_smul, Real.norm_of_nonneg hr.le]
    have hrC : ((lowScale j : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
    have h1 : ((lowScale j : ℝ) : ℂ)⁻¹ * ((lowScale j : ℝ) : ℂ) = 1 := inv_mul_cancel₀ hrC
    push_cast
    linear_combination (((‖ξ‖ : ℝ) : ℂ) * part.η (lowScale j • ξ) * (((‖ξ‖ : ℝ) : ℂ) ^ n *
      (lowSymbol part ξ * fourierTransform (fun x => f x) ξ))) * h1
  have hsum : ∀ ξ, HasSum (fun j => G j ξ) (lowSym part f (n + 1) ξ) := by
    intro ξ
    simp only [hterm]
    by_cases hz : lowSym part f (n + 1) ξ = 0
    · rw [hz]
      simp only [mul_zero]
      exact hasSum_zero
    · have h0 : ξ ≠ 0 := by
        intro h0
        apply hz
        show (((‖ξ‖ ^ (n + 1) : ℝ)) : ℂ) * _ = 0
        rw [h0, norm_zero, zero_pow (Nat.succ_ne_zero n), Complex.ofReal_zero, zero_mul]
      have h2 : ‖ξ‖ ≤ 2 := by
        by_contra h2
        apply hz
        show (((‖ξ‖ ^ (n + 1) : ℝ)) : ℂ) * (lowSymbol part ξ * _) = 0
        rw [lowSymbol_eq_zero part (not_le.mp h2).le, zero_mul, mul_zero]
      have h3 := (hasSum_eta_lowScale part h0 h2).mul_right (lowSym part f (n + 1) ξ)
      rwa [one_mul] at h3
  have hmain := eLpNorm_invFourierTransform_hasSum_le hq.le
    (c := fun j : ℕ => (1 / 2 : ℝ) ^ j) (h := fun ξ => 2 * (2 * M) * (2 ^ n * h ξ)) hGm
    (stronglyMeasurable_lowSym part f (n + 1)) summable_geometric_two
    (fun j => pow_nonneg (by norm_num) j) ((hh.const_mul (2 ^ n)).const_mul (2 * (2 * M)))
    (fun ξ => mul_nonneg (by positivity) (mul_nonneg (by positivity) (hh0 ξ))) hGb hsum
  have hj : ∀ j, eLpNorm (invFourierTransform (G j)) (ENNReal.ofReal q) volume ≤
      ENNReal.ofReal (2 * (1 / 2 : ℝ) ^ j) * (κ * N) := by
    intro j
    have h1 : invFourierTransform (G j) = (((lowScale j)⁻¹ : ℝ) : ℂ) •
        invFourierTransform (fun ξ =>
          fourierTransform (fun y => k y) (lowScale j • ξ) * lowSym part f n ξ) :=
      invFourierTransform_const_mul _ _
    rw [h1]
    refine eLpNorm_const_smul_le.trans (mul_le_mul' (le_of_eq ?_)
      (eLpNorm_multiplier_le k _ (integrable_lowSym part f n)
        (stronglyMeasurable_lowSym part f n) hq))
    have h3 : (0 : ℝ) ≤ 2 * (1 / 2 : ℝ) ^ j := by positivity
    rw [← ofReal_norm, Complex.norm_real, lowScale_inv, Real.norm_of_nonneg h3]
  have hgeo : ∑' j : ℕ, ENNReal.ofReal (2 * (1 / 2 : ℝ) ^ j) = ENNReal.ofReal 4 := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity)
      (summable_geometric_two.mul_left 2), tsum_mul_left, tsum_geometric_two]
    norm_num
  calc eLpNorm (invFourierTransform (lowSym part f (n + 1))) (ENNReal.ofReal q) volume
      ≤ ∑' j, ENNReal.ofReal (2 * (1 / 2 : ℝ) ^ j) * (κ * N) :=
        hmain.trans (ENNReal.tsum_le_tsum hj)
    _ = ENNReal.ofReal 4 * (κ * N) := by rw [ENNReal.tsum_mul_right, hgeo]
    _ = ENNReal.ofReal (4 * κ.toReal) * N := by
        rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_toReal hκt, mul_assoc]
    _ ≤ ENNReal.ofReal (4 * κ.toReal + 1) * N :=
        mul_le_mul' (ENNReal.ofReal_le_ofReal (by linarith)) le_rfl

private lemma lowSym_zero_eq {d : ℕ} (part : RadialDyadicPartition d)
    (f : SchwartzMap (Space d) ℂ) :
    invFourierTransform (lowSym part f 0) = inhomLPPiece part 0 f := by
  have h1 : lowSym part f 0 =
      fun ξ => lowSymbol part ξ * fourierTransform (fun x => f x) ξ := by
    funext ξ
    show (((‖ξ‖ ^ 0 : ℝ)) : ℂ) * (lowSymbol part ξ * fourierTransform (fun x => f x) ξ) = _
    rw [pow_zero, Complex.ofReal_one, one_mul]
  rw [h1]
  unfold inhomLPPiece
  rw [if_pos rfl]
  rfl

/-- `‖e^{it|D|} P₀ f‖_q ≤ C ‖P₀ f‖_q` uniformly for `|t| ≤ 2`, by the power series. -/
private lemma lowWave_fixed_time (d : ℕ) (part : RadialDyadicPartition d) (q : ℝ) (hq : 1 < q) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : SchwartzMap (Space d) ℂ) (t : ℝ), |t| ≤ 2 →
      eLpNorm (lowWave part f t) (ENNReal.ofReal q) volume ≤
        ENNReal.ofReal C * eLpNorm (inhomLPPiece part 0 f) (ENNReal.ofReal q) volume := by
  obtain ⟨A, hA, hstep⟩ := bernstein_step d part q hq
  refine ⟨∑' n : ℕ, (4 * Real.pi * A) ^ n / (n.factorial : ℝ), ?_, fun f t ht => ?_⟩
  · have hs := Real.summable_pow_div_factorial (4 * Real.pi * A)
    have hpi := Real.pi_pos
    refine hs.tsum_pos (fun n => by positivity) 0 ?_
    simp
  have hpi := Real.pi_pos
  set N : ℝ≥0∞ := eLpNorm (inhomLPPiece part 0 f) (ENNReal.ofReal q) volume with hN
  have hpow : ∀ n : ℕ, eLpNorm (invFourierTransform (lowSym part f n)) (ENNReal.ofReal q) volume ≤
      ENNReal.ofReal (A ^ n) * N := by
    intro n
    induction n with
    | zero => rw [lowSym_zero_eq, pow_zero, ENNReal.ofReal_one, one_mul]
    | succ n ih =>
      refine (hstep f n).trans ((mul_le_mul' le_rfl ih).trans (le_of_eq ?_))
      rw [← mul_assoc, ← ENNReal.ofReal_mul hA.le, pow_succ']
  let c : ℕ → ℂ := fun n => (2 * Real.pi * Complex.I * (t : ℂ)) ^ n / (n.factorial : ℂ)
  have hc : ∀ n, ‖c n‖ ≤ (4 * Real.pi) ^ n / (n.factorial : ℝ) := by
    intro n
    show ‖(2 * Real.pi * Complex.I * (t : ℂ)) ^ n / (n.factorial : ℂ)‖ ≤ _
    have h1 : ‖(2 * Real.pi * Complex.I * (t : ℂ) : ℂ)‖ ≤ 4 * Real.pi := by
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Complex.norm_real,
        Complex.norm_two, Real.norm_of_nonneg hpi.le, Real.norm_eq_abs]
      nlinarith
    rw [norm_div, norm_pow, Complex.norm_natCast]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) h1 n) (by positivity)
  obtain ⟨h, hh, hh0, hb⟩ := exists_low_majorant part f
  have hSm : StronglyMeasurable fun ξ : Space d =>
      ePhase (t * ‖ξ‖) * (lowSymbol part ξ * fourierTransform (fun x => f x) ξ) := by
    have h1 : Continuous (fun ξ : Space d => ePhase (t * ‖ξ‖)) :=
      continuous_ePhase.comp (continuous_const.mul continuous_norm)
    exact h1.stronglyMeasurable.mul
      ((stronglyMeasurable_lowSymbol part).mul (stronglyMeasurable_fourierTransform_schwartz f))
  have hsum : ∀ ξ : Space d, HasSum (fun n => c n * lowSym part f n ξ)
      (ePhase (t * ‖ξ‖) * (lowSymbol part ξ * fourierTransform (fun x => f x) ξ)) := by
    intro ξ
    have h1 := NormedSpace.expSeries_div_hasSum_exp
      (2 * Real.pi * Complex.I * ((t * ‖ξ‖ : ℝ) : ℂ))
    rw [← Complex.exp_eq_exp_ℂ] at h1
    have h2 := h1.mul_right (lowSymbol part ξ * fourierTransform (fun x => f x) ξ)
    refine h2.congr_fun fun n => ?_
    show (2 * Real.pi * Complex.I * (t : ℂ)) ^ n / (n.factorial : ℂ) *
      ((((‖ξ‖ ^ n : ℝ)) : ℂ) * (lowSymbol part ξ * fourierTransform (fun x => f x) ξ)) =
      (2 * Real.pi * Complex.I * ((t * ‖ξ‖ : ℝ) : ℂ)) ^ n / (n.factorial : ℂ) *
        (lowSymbol part ξ * fourierTransform (fun x => f x) ξ)
    push_cast
    ring
  have hmain := eLpNorm_invFourierTransform_hasSum_le (q := q) hq.le
    (G := fun n ξ => c n * lowSym part f n ξ) (c := fun n => (8 * Real.pi) ^ n / (n.factorial : ℝ))
    (h := h) (fun n => stronglyMeasurable_const.mul (stronglyMeasurable_lowSym part f n)) hSm
    (Real.summable_pow_div_factorial (8 * Real.pi)) (fun n => by positivity) hh hh0
    (fun n ξ => by
      rw [norm_mul]
      refine (mul_le_mul (hc n) (hb n ξ) (norm_nonneg _) (by positivity)).trans (le_of_eq ?_)
      have h8 : (8 * Real.pi) ^ n = (4 * Real.pi) ^ n * 2 ^ n := by
        rw [← mul_pow]
        ring
      rw [h8]
      ring) hsum
  refine hmain.trans ?_
  rw [ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity)
    (Real.summable_pow_div_factorial (4 * Real.pi * A)), ← ENNReal.tsum_mul_right]
  refine ENNReal.tsum_le_tsum fun n => ?_
  rw [invFourierTransform_const_mul]
  have hcn : ‖c n‖ₑ ≤ ENNReal.ofReal ((4 * Real.pi) ^ n / (n.factorial : ℝ)) := by
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hc n)
  have hreal : (4 * Real.pi) ^ n / (n.factorial : ℝ) * A ^ n =
      (4 * Real.pi * A) ^ n / (n.factorial : ℝ) := by
    rw [mul_pow (4 * Real.pi) A n]
    ring
  have h0 : (0 : ℝ) ≤ (4 * Real.pi) ^ n / (n.factorial : ℝ) := by positivity
  refine eLpNorm_const_smul_le.trans ((mul_le_mul' hcn (hpow n)).trans (le_of_eq ?_))
  rw [← mul_assoc, ← ENNReal.ofReal_mul h0, hreal]

private lemma stronglyMeasurable_lowWave {d : ℕ} (part : RadialDyadicPartition d)
    (f : SchwartzMap (Space d) ℂ) :
    StronglyMeasurable (fun z : Space d × ℝ => lowWave part f z.2 z.1) := by
  have h1 : Continuous fun w : (Space d × ℝ) × Space d => ePhase (w.1.2 * ‖w.2‖) :=
    continuous_ePhase.comp (by fun_prop)
  have h2 : Continuous fun w : (Space d × ℝ) × Space d => ePhase (inner ℝ w.1.1 w.2) :=
    continuous_ePhase.comp (by fun_prop)
  have h3 : StronglyMeasurable fun w : (Space d × ℝ) × Space d =>
      lowSymbol part w.2 * fourierTransform (fun x => f x) w.2 :=
    ((stronglyMeasurable_lowSymbol part).mul
      (stronglyMeasurable_fourierTransform_schwartz f)).comp_measurable measurable_snd
  exact ((h1.stronglyMeasurable.mul h3).mul h2.stronglyMeasurable).integral_prod_right'

/-- Low frequencies: `‖e^{it|D|} P₀ f‖_{L^q(ℝ^d × [1, 2])} ≤ C ‖P₀ f‖_q`. -/
private lemma low_freq_halfWave_bound (d : ℕ) (hd : 3 ≤ d) (part : RadialDyadicPartition d)
    (q : ℝ) (hq : 2 < q) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : SchwartzMap (Space d) ℂ,
      eLpNorm (fun z : Space d × ℝ => lowWave part f z.2 z.1)
        (ENNReal.ofReal q) (volume.prod (volume.restrict (Icc 1 2))) ≤
      ENNReal.ofReal C * eLpNorm (inhomLPPiece part 0 f) (ENNReal.ofReal q) volume := by
  have hq0 : 0 < q := by linarith
  obtain ⟨C, hC, hfix⟩ := lowWave_fixed_time d part q (by linarith)
  refine ⟨C, hC, fun f => ?_⟩
  set N : ℝ≥0∞ := ENNReal.ofReal C *
    eLpNorm (inhomLPPiece part 0 f) (ENNReal.ofReal q) volume with hN
  have hne : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr hq0).ne'
  have hm := stronglyMeasurable_lowWave part f
  have hslice : ∀ t : ℝ, StronglyMeasurable (lowWave part f t) := fun t =>
    hm.comp_measurable (measurable_prodMk_right (y := t))
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hne ENNReal.ofReal_ne_top hm.aestronglyMeasurable,
    ENNReal.toReal_ofReal hq0.le]
  have hbound : ∫⁻ z : Space d × ℝ, ‖lowWave part f z.2 z.1‖ₑ ^ q
      ∂(volume.prod (volume.restrict (Icc 1 2))) ≤ N ^ q := by
    rw [lintegral_prod_symm _ (hm.measurable.enorm.pow_const q).aemeasurable]
    calc ∫⁻ t in Icc (1 : ℝ) 2, ∫⁻ x : Space d, ‖lowWave part f t x‖ₑ ^ q
        ≤ ∫⁻ _t in Icc (1 : ℝ) 2, N ^ q := by
          refine setLIntegral_mono' measurableSet_Icc fun t ht => ?_
          rw [← eLpNorm_rpow_eq_lintegral (hslice t) hq0]
          refine ENNReal.rpow_le_rpow (hfix f t ?_) hq0.le
          rw [abs_le]
          constructor <;> linarith [ht.1, ht.2]
      _ = N ^ q := by
          rw [setLIntegral_const, Real.volume_Icc]
          norm_num
  refine (ENNReal.rpow_le_rpow hbound (one_div_pos.mpr hq0).le).trans (le_of_eq ?_)
  rw [← ENNReal.rpow_mul, mul_one_div_cancel hq0.ne', ENNReal.rpow_one]

/-! ### High frequencies: Section 8 (`wave1_bound`, Lemma 8.2, Kernel Decay, Lemma 8.1, Prop 8.3, Stein--Weiss, Duality) -/

/-- The `k = 1` high-frequency piece `e^{it|D|} P₁ f`. -/
private def wave1 {d : ℕ} (part : RadialDyadicPartition d) (f : SchwartzMap (Space d) ℂ)
    (t : ℝ) : Space d → ℂ :=
  invFourierTransform (fun ξ =>
    ePhase (t * ‖ξ‖) * (part.η ((2 : ℝ) ^ (-1 : ℤ) • ξ) * fourierTransform (fun x => f x) ξ))

/-- The `k ≥ 2` high-frequency piece `∑_{k ≥ 2} e^{it|D|} P_k f`. -/
private def highWaveGe2 {d : ℕ} (part : RadialDyadicPartition d) (f : SchwartzMap (Space d) ℂ)
    (t : ℝ) : Space d → ℂ :=
  invFourierTransform (fun ξ =>
    ePhase (t * ‖ξ‖) *
      ((∑' j : ℕ, part.η ((2 : ℝ) ^ (-((j + 2 : ℕ) : ℤ)) • ξ)) *
        fourierTransform (fun x => f x) ξ))

private lemma one_sub_lowSymbol_eq {d : ℕ} (part : RadialDyadicPartition d) (ξ : Space d) :
    1 - lowSymbol part ξ =
      part.η ((2 : ℝ) ^ (-1 : ℤ) • ξ) +
        ∑' j : ℕ, part.η ((2 : ℝ) ^ (-((j + 2 : ℕ) : ℤ)) • ξ) := by
  unfold lowSymbol
  rw [sub_sub_cancel]
  exact (summable_eta_nat part ξ).tsum_eq_zero_add

private lemma highWave_eq_wave1_add_ge2 {d : ℕ} (part : RadialDyadicPartition d)
    (f : SchwartzMap (Space d) ℂ) (t : ℝ) (x : Space d) :
    highWave part f t x = wave1 part f t x + highWaveGe2 part f t x := by
  obtain ⟨Mη, hMη⟩ := eta_bounded part
  obtain ⟨M0, hM0⟩ := lowSymbol_bounded part
  have hsm1 : StronglyMeasurable fun ξ : Space d => part.η ((2 : ℝ) ^ (-1 : ℤ) • ξ) :=
    (part.smooth.continuous.comp (continuous_const_smul _)).stronglyMeasurable
  have hsm2 : StronglyMeasurable fun ξ : Space d =>
      ∑' j : ℕ, part.η ((2 : ℝ) ^ (-((j + 2 : ℕ) : ℤ)) • ξ) := by
    have hts : (fun ξ : Space d => ∑' j : ℕ, part.η ((2 : ℝ) ^ (-((j + 2 : ℕ) : ℤ)) • ξ)) =
        fun ξ => (1 - lowSymbol part ξ) - part.η ((2 : ℝ) ^ (-1 : ℤ) • ξ) := by
      funext ξ; have h := one_sub_lowSymbol_eq part ξ; linear_combination -h
    rw [hts]
    exact (stronglyMeasurable_const.sub (stronglyMeasurable_lowSymbol part)).sub hsm1
  have hint1 : Integrable (fun ξ : Space d =>
      ePhase (t * ‖ξ‖) * (part.η ((2 : ℝ) ^ (-1 : ℤ) • ξ) * fourierTransform (fun x => f x) ξ) *
        ePhase (inner ℝ x ξ)) volume :=
    integrable_symbol_mul f hsm1 (B := Mη) (fun ξ => hMη _) t x
  have hint2 : Integrable (fun ξ : Space d =>
      ePhase (t * ‖ξ‖) * ((∑' j : ℕ, part.η ((2 : ℝ) ^ (-((j + 2 : ℕ) : ℤ)) • ξ)) *
        fourierTransform (fun x => f x) ξ) * ePhase (inner ℝ x ξ)) volume :=
    integrable_symbol_mul f hsm2 (B := 1 + M0 + Mη) (fun ξ => by
      have heq : ∑' j : ℕ, part.η ((2 : ℝ) ^ (-((j + 2 : ℕ) : ℤ)) • ξ) =
          (1 - lowSymbol part ξ) - part.η ((2 : ℝ) ^ (-1 : ℤ) • ξ) := by
        have h := one_sub_lowSymbol_eq part ξ; linear_combination -h
      rw [heq]
      refine (norm_sub_le _ _).trans ?_
      have hsub : ‖1 - lowSymbol part ξ‖ ≤ 1 + M0 := by
        refine (norm_sub_le _ _).trans ?_; rw [norm_one]; linarith [hM0 ξ]
      linarith [hMη ((2 : ℝ) ^ (-1 : ℤ) • ξ)]) t x
  unfold highWave wave1 highWaveGe2 invFourierTransform
  rw [← integral_add hint1 hint2]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  dsimp only
  rw [one_sub_lowSymbol_eq part ξ]; ring

/-- `e^{it|D|} P₁ f` obeys a trivial `L^q` bound on `ℝ^d × [1, 2]` via the power series of
`e^{2πit|ξ|}` and the fixed reproducing symbol `ξ ↦ |ξ| b(2⁻¹ ξ)`. -/
private lemma wave1_bound (d : ℕ) (part : RadialDyadicPartition d) (q : ℝ) (hq : 2 < q) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : SchwartzMap (Space d) ℂ,
      eLpNorm (fun z : Space d × ℝ => wave1 part f z.2 z.1)
        (ENNReal.ofReal q) (volume.prod (volume.restrict (Icc 1 2))) ≤
      ENNReal.ofReal C * eLpNorm (inhomLPPiece part 1 f) (ENNReal.ofReal q) volume := by
  have hq0 : 0 < q := by linarith
  have hq1 : 1 < q := by linarith
  have hψ_cpt : HasCompactSupport
      (fun ξ : Space d => ((‖ξ‖ : ℝ) : ℂ) * bumpAnnulus part ((2 : ℝ) ^ (-1 : ℤ) • ξ)) := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Space d) 8) ?_
    intro ξ hξ
    rw [mem_closedBall_zero_iff]
    by_contra h
    refine Function.mem_support.mp hξ ?_
    have h4 : 4 ≤ ‖(2 : ℝ) ^ (-1 : ℤ) • ξ‖ := by
      rw [norm_two_zpow_smul]; norm_num; linarith [not_le.mp h]
    rw [bumpAnnulus_eq_zero_of_le_norm part h4, mul_zero]
  have hψ_sm : ContDiff ℝ (∞ : WithTop ℕ∞)
      (fun ξ : Space d => ((‖ξ‖ : ℝ) : ℂ) * bumpAnnulus part ((2 : ℝ) ^ (-1 : ℤ) • ξ)) := by
    have hb_sm : ContDiff ℝ (∞ : WithTop ℕ∞)
        (fun ξ : Space d => bumpAnnulus part ((2 : ℝ) ^ (-1 : ℤ) • ξ)) := by
      have h0 : ContDiff ℝ (∞ : WithTop ℕ∞) (bumpAnnulus part) := by
        unfold bumpAnnulus
        exact ((part.smooth.comp (contDiff_const_smul _)).add
          (part.smooth.comp (contDiff_const_smul _))).add
          (part.smooth.comp (contDiff_const_smul _))
      exact h0.comp (contDiff_const_smul _)
    rw [contDiff_iff_contDiffAt]
    intro ξ
    by_cases h0 : ξ = 0
    · have hev : (fun y : Space d => ((‖y‖ : ℝ) : ℂ) * bumpAnnulus part ((2 : ℝ) ^ (-1 : ℤ) • y))
          =ᶠ[nhds ξ] fun _ => 0 := by
        have hb : Metric.ball (0 : Space d) (1 / 2) ∈ nhds ξ := by
          rw [h0]; exact Metric.ball_mem_nhds _ (by norm_num)
        filter_upwards [hb] with y hy
        rw [mem_ball_zero_iff] at hy
        have hle : ‖(2 : ℝ) ^ (-1 : ℤ) • y‖ ≤ 1 / 4 := by
          rw [norm_two_zpow_smul]; norm_num; linarith
        rw [bumpAnnulus_eq_zero_of_norm_le part hle, mul_zero]
      exact contDiffAt_const.congr_of_eventuallyEq hev
    · exact (Complex.ofRealCLM.contDiff.contDiffAt.comp ξ (contDiffAt_norm_of_ne_zero h0)).mul
        hb_sm.contDiffAt
  let ψ1 : SchwartzMap (Space d) ℂ := hψ_cpt.toSchwartzMap hψ_sm
  let k1 : SchwartzMap (Space d) ℂ := FourierTransformInv.fourierInv ψ1
  have hk1_lt : ∫⁻ y : Space d, ‖k1 y‖ₑ < ⊤ := lintegral_enorm_schwartz_lt_top k1
  set A : ℝ := (∫⁻ y : Space d, ‖k1 y‖ₑ).toReal + 1 with hA
  have hA_pos : 0 < A := by positivity
  set C : ℝ := ∑' n : ℕ, (4 * Real.pi * A) ^ n / (n.factorial : ℝ) with hC
  have hC_pos : 0 < C := by
    refine (Real.summable_pow_div_factorial (4 * Real.pi * A)).tsum_pos (fun n => by positivity) 0 ?_
    simp
  refine ⟨C, hC_pos, fun f => ?_⟩
  let G1 : ℕ → Space d → ℂ := fun n ξ =>
    (((‖ξ‖ ^ n : ℝ) : ℂ)) * (part.η ((2 : ℝ) ^ (-1 : ℤ) • ξ) * fourierTransform (fun x => f x) ξ)
  have hG1_sm : ∀ n, StronglyMeasurable (G1 n) := fun n =>
    (Complex.continuous_ofReal.comp (continuous_norm.pow n)).stronglyMeasurable.mul
      ((part.smooth.continuous.comp (continuous_const_smul _)).stronglyMeasurable.mul
        (stronglyMeasurable_fourierTransform_schwartz f))
  obtain ⟨Mη, hMη⟩ := eta_bounded part
  have hMη0 : 0 ≤ Mη := (norm_nonneg _).trans (hMη 0)
  obtain ⟨gf, hgf⟩ := exists_schwartz_fourierTransform f
  have hG1_bd : ∀ n ξ, ‖G1 n ξ‖ ≤ (4 : ℝ) ^ n * (Mη * ‖gf ξ‖) := by
    intro n ξ
    by_cases hη : part.η ((2 : ℝ) ^ (-1 : ℤ) • ξ) = 0
    · show ‖(((‖ξ‖ ^ n : ℝ) : ℂ)) * (part.η ((2 : ℝ) ^ (-1 : ℤ) • ξ) * _)‖ ≤ _
      rw [hη, zero_mul, mul_zero, norm_zero]; positivity
    · have hs : (1 / 2 : ℝ) < ‖(2 : ℝ) ^ (-1 : ℤ) • ξ‖ ∧ ‖(2 : ℝ) ^ (-1 : ℤ) • ξ‖ < 2 :=
        part.supp_annulus (subset_tsupport _ (Function.mem_support.mpr hη))
      rw [norm_two_zpow_smul] at hs
      have hξ4 : ‖ξ‖ ≤ 4 := by
        have h1 : (2 : ℝ) ^ (-1 : ℤ) = 1 / 2 := by norm_num
        rw [h1] at hs
        linarith [hs.2]
      show ‖(((‖ξ‖ ^ n : ℝ) : ℂ)) * (part.η ((2 : ℝ) ^ (-1 : ℤ) • ξ) * fourierTransform (fun x => f x) ξ)‖ ≤ _
      rw [hgf ξ, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) n)]
      exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hξ4 n)
        (mul_le_mul_of_nonneg_right (hMη _) (norm_nonneg _)) (by positivity) (by positivity)
  have hG1_int : ∀ n, Integrable (G1 n) volume := by
    intro n
    exact ((gf.integrable.norm.const_mul Mη).const_mul (4 ^ n)).mono' (hG1_sm n).aestronglyMeasurable
      (Filter.Eventually.of_forall (hG1_bd n))
  have hpow : ∀ n : ℕ,
      eLpNorm (invFourierTransform (G1 n)) (ENNReal.ofReal q) volume ≤
        ENNReal.ofReal (A ^ n) * eLpNorm (inhomLPPiece part 1 f) (ENNReal.ofReal q) volume := by
    intro n
    induction n with
    | zero =>
      have heq : invFourierTransform (G1 0) = inhomLPPiece part 1 f := by
        funext x; unfold inhomLPPiece; simp only [one_ne_zero, ↓reduceIte]
        unfold freqProj invFourierTransform
        refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
        dsimp only [G1]; simp
      rw [heq, pow_zero, ENNReal.ofReal_one, one_mul]
    | succ n ih =>
      have heq : G1 (n + 1) = fun ξ => fourierTransform (fun y => k1 y) ((1 : ℝ) • ξ) * G1 n ξ := by
        funext ξ
        rw [one_smul, fourierTransform_fourierInv ψ1 ξ]
        by_cases hη : part.η ((2 : ℝ) ^ (-1 : ℤ) • ξ) = 0
        · show G1 (n + 1) ξ = ψ1 ξ * G1 n ξ
          have h0 : G1 (n + 1) ξ = 0 := by show _ * (part.η _ * _) = 0; rw [hη, zero_mul, mul_zero]
          have h1 : G1 n ξ = 0 := by show _ * (part.η _ * _) = 0; rw [hη, zero_mul, mul_zero]
          rw [h0, h1, mul_zero]
        · have hs := part.supp_annulus (subset_tsupport _ (Function.mem_support.mpr hη))
          have hb1 : bumpAnnulus part ((2 : ℝ) ^ (-1 : ℤ) • ξ) = 1 := bumpAnnulus_eq_one part hs.1 hs.2
          show (((‖ξ‖ ^ (n + 1) : ℝ) : ℂ)) * _ =
            (((‖ξ‖ : ℝ) : ℂ) * bumpAnnulus part ((2 : ℝ) ^ (-1 : ℤ) • ξ)) * ((((‖ξ‖ ^ n : ℝ) : ℂ)) * _)
          rw [hb1, mul_one, pow_succ']
          push_cast; ring
      rw [heq]
      refine (eLpNorm_multiplier_le k1 1 (hG1_int n) (hG1_sm n) hq1).trans ?_
      have hk1_le : ∫⁻ y : Space d, ‖k1 y‖ₑ ≤ ENNReal.ofReal A := by
        rw [← ENNReal.ofReal_toReal hk1_lt.ne]
        exact ENNReal.ofReal_le_ofReal (by linarith)
      refine (mul_le_mul' hk1_le ih).trans (le_of_eq ?_)
      rw [← mul_assoc, ← ENNReal.ofReal_mul hA_pos.le, pow_succ']
  have hfix : ∀ t : ℝ, |t| ≤ 2 →
      eLpNorm (wave1 part f t) (ENNReal.ofReal q) volume ≤
        ENNReal.ofReal C * eLpNorm (inhomLPPiece part 1 f) (ENNReal.ofReal q) volume := by
    intro t ht
    let c : ℕ → ℂ := fun n => (2 * Real.pi * Complex.I * (t : ℂ)) ^ n / (n.factorial : ℂ)
    have hpi := Real.pi_pos
    have hc : ∀ n, ‖c n‖ ≤ (4 * Real.pi) ^ n / (n.factorial : ℝ) := by
      intro n
      have h1 : ‖(2 * Real.pi * Complex.I * (t : ℂ) : ℂ)‖ ≤ 4 * Real.pi := by
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Complex.norm_real,
          Complex.norm_two, Real.norm_of_nonneg hpi.le, Real.norm_eq_abs]
        nlinarith
      show ‖(2 * Real.pi * Complex.I * (t : ℂ)) ^ n / (n.factorial : ℂ)‖ ≤ _
      rw [norm_div, norm_pow, Complex.norm_natCast]
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) h1 n) (by positivity)
    have hSm : StronglyMeasurable fun ξ : Space d =>
        ePhase (t * ‖ξ‖) * (part.η ((2 : ℝ) ^ (-1 : ℤ) • ξ) * fourierTransform (fun x => f x) ξ) :=
      (continuous_ePhase.comp (continuous_const.mul continuous_norm)).stronglyMeasurable.mul
        ((part.smooth.continuous.comp (continuous_const_smul _)).stronglyMeasurable.mul
          (stronglyMeasurable_fourierTransform_schwartz f))
    have hsum : ∀ ξ : Space d, HasSum (fun n => c n * G1 n ξ)
        (ePhase (t * ‖ξ‖) * (part.η ((2 : ℝ) ^ (-1 : ℤ) • ξ) * fourierTransform (fun x => f x) ξ)) := by
      intro ξ
      have h1 := NormedSpace.expSeries_div_hasSum_exp
        (2 * Real.pi * Complex.I * ((t * ‖ξ‖ : ℝ) : ℂ))
      rw [← Complex.exp_eq_exp_ℂ] at h1
      have h2 := h1.mul_right (part.η ((2 : ℝ) ^ (-1 : ℤ) • ξ) * fourierTransform (fun x => f x) ξ)
      refine h2.congr_fun fun n => ?_
      show (2 * Real.pi * Complex.I * (t : ℂ)) ^ n / (n.factorial : ℂ) *
        ((((‖ξ‖ ^ n : ℝ) : ℂ)) * (part.η ((2 : ℝ) ^ (-1 : ℤ) • ξ) * fourierTransform (fun x => f x) ξ)) = _
      push_cast; ring
    have hbd_term : ∀ n ξ, ‖c n * G1 n ξ‖ ≤ (16 * Real.pi) ^ n / (n.factorial : ℝ) * (Mη * ‖gf ξ‖) := by
      intro n ξ
      rw [norm_mul]
      refine (mul_le_mul (hc n) (hG1_bd n ξ) (norm_nonneg _) (by positivity)).trans (le_of_eq ?_)
      have h16 : (16 * Real.pi) ^ n = (4 * Real.pi) ^ n * 4 ^ n := by
        rw [← mul_pow]; congr 1; ring
      rw [h16]; ring
    have hmain := eLpNorm_invFourierTransform_hasSum_le (q := q) hq1.le
      (G := fun n ξ => c n * G1 n ξ) (c := fun n => (16 * Real.pi) ^ n / (n.factorial : ℝ))
      (h := fun ξ => Mη * ‖gf ξ‖) (fun n => stronglyMeasurable_const.mul (hG1_sm n)) hSm
      (Real.summable_pow_div_factorial (16 * Real.pi)) (fun n => by positivity)
      (gf.integrable.norm.const_mul Mη) (fun _ => by positivity) hbd_term hsum
    refine hmain.trans ?_
    rw [hC, ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity)
      (Real.summable_pow_div_factorial (4 * Real.pi * A)), ← ENNReal.tsum_mul_right]
    refine tsum_le_tsum fun n => ?_
    rw [invFourierTransform_const_mul]
    have hcn : ‖c n‖ₑ ≤ ENNReal.ofReal ((4 * Real.pi) ^ n / (n.factorial : ℝ)) := by
      rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hc n)
    have hreal : (4 * Real.pi) ^ n / (n.factorial : ℝ) * A ^ n =
        (4 * Real.pi * A) ^ n / (n.factorial : ℝ) := by rw [mul_pow (4 * Real.pi) A n]; ring
    refine eLpNorm_const_smul_le.trans ((mul_le_mul' hcn (hpow n)).trans (le_of_eq ?_))
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), hreal]
  have hm : StronglyMeasurable (fun z : Space d × ℝ => wave1 part f z.2 z.1) := by
    have h1 : Continuous fun w : (Space d × ℝ) × Space d => ePhase (w.1.2 * ‖w.2‖) :=
      continuous_ePhase.comp (by fun_prop)
    have h2 : Continuous fun w : (Space d × ℝ) × Space d => ePhase (inner ℝ w.1.1 w.2) :=
      continuous_ePhase.comp (by fun_prop)
    have h3 : StronglyMeasurable fun w : (Space d × ℝ) × Space d =>
        part.η ((2 : ℝ) ^ (-1 : ℤ) • w.2) * fourierTransform (fun x => f x) w.2 :=
      ((part.smooth.continuous.comp (continuous_const_smul _)).stronglyMeasurable.mul
        (stronglyMeasurable_fourierTransform_schwartz f)).comp_measurable measurable_snd
    exact ((h1.stronglyMeasurable.mul h3).mul h2.stronglyMeasurable).integral_prod_right'
  have hslice : ∀ t : ℝ, StronglyMeasurable (wave1 part f t) := by
    intro t
    exact hm.comp_measurable (measurable_prodMk_right (y := t))
  have hne : ENNReal.ofReal q ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr hq0)
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hne ENNReal.ofReal_ne_top hm.aestronglyMeasurable]
  rw [ENNReal.toReal_ofReal hq0.le]
  have hbound : ∫⁻ z : Space d × ℝ, ‖wave1 part f z.2 z.1‖ₑ ^ q
      ∂(volume.prod (volume.restrict (Icc 1 2))) ≤
      (ENNReal.ofReal C * eLpNorm (inhomLPPiece part 1 f) (ENNReal.ofReal q) volume) ^ q := by
    rw [lintegral_prod_symm _ (hm.measurable.eNorm.pow_const q).aemeasurable]
    calc ∫⁻ t in Icc (1 : ℝ) 2, ∫⁻ x : Space d, ‖wave1 part f t x‖ₑ ^ q
        ≤ ∫⁻ _t in Icc (1 : ℝ) 2,
            (ENNReal.ofReal C * eLpNorm (inhomLPPiece part 1 f) (ENNReal.ofReal q) volume) ^ q := by
          refine setLIntegral_mono' measurableSet_Icc fun t ht => ?_
          rw [← eLpNorm_rpow_eq_lintegral (hslice t) hq0]
          refine ENNReal.rpow_le_rpow (hfix t ?_) hq0.le
          rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
      _ = (ENNReal.ofReal C * eLpNorm (inhomLPPiece part 1 f) (ENNReal.ofReal q) volume) ^ q := by
          rw [setLIntegral_const, Real.volume_Icc]; norm_num
  refine (ENNReal.rpow_le_rpow hbound (one_div_pos.mpr hq0).le).trans (le_of_eq ?_)
  rw [← ENNReal.rpow_mul, mul_one_div_cancel hq0.ne', ENNReal.rpow_one]

/-! ### Scaling helpers on `Space d` and `ℝ` -/

private lemma map_smul_volume_space (d : ℕ) {c : ℝ} (hc : 0 < c) :
    Measure.map (fun x : Space d => c • x) (volume : Measure (Space d)) =
      ENNReal.ofReal ((c⁻¹) ^ d) • (volume : Measure (Space d)) := by
  ext s hs
  rw [Measure.map_apply (continuous_const_smul c).measurable hs, Measure.smul_apply, smul_eq_mul]
  have hpre : (fun x : Space d => c • x) ⁻¹' s = c⁻¹ • s := by
    ext x
    constructor
    · intro hx; exact ⟨c • x, hx, inv_smul_smul₀ hc.ne' x⟩
    · rintro ⟨y, hy, rfl⟩; simpa [smul_inv_smul₀ hc.ne'] using hy
  rw [hpre, (volume : Measure (Space d)).addHaar_smul_of_nonneg (inv_nonneg.mpr hc.le) s]
  have hdim : Module.finrank ℝ (Space d) = d := by simp
  rw [hdim]

private lemma lintegral_comp_smul_space (d : ℕ) {c : ℝ} (hc : 0 < c)
    (f : Space d → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x : Space d, f (c • x)) = ENNReal.ofReal ((c⁻¹) ^ d) * ∫⁻ y : Space d, f y := by
  rw [← lintegral_map hf (continuous_const_smul c).measurable, map_smul_volume_space d hc,
    lintegral_smul_measure, smul_eq_mul]

private lemma integral_comp_smul_space (d : ℕ) {c : ℝ} (hc : 0 < c)
    (f : Space d → ℂ) (hf : StronglyMeasurable f) :
    (∫ x : Space d, f (c • x)) = (((c⁻¹) ^ d : ℝ) : ℂ) * ∫ y : Space d, f y := by
  rw [← integral_map (continuous_const_smul c).measurable.aemeasurable hf.aestronglyMeasurable,
    map_smul_volume_space d hc, integral_smul_measure,
    ENNReal.toReal_ofReal (pow_nonneg (inv_nonneg.mpr hc.le) d), Complex.real_smul]

private lemma eLpNorm_comp_smul_space (d : ℕ) {c p : ℝ} (hc : 0 < c) (hp : 0 < p)
    (f : Space d → ℂ) (hf : StronglyMeasurable f) :
    eLpNorm (fun x : Space d => f (c • x)) (ENNReal.ofReal p) volume =
      ENNReal.ofReal (c ^ (-(d : ℝ) / p)) * eLpNorm f (ENNReal.ofReal p) volume := by
  have hne : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  have hfc : StronglyMeasurable (fun x : Space d => f (c • x)) :=
    hf.comp_measurable (continuous_const_smul c).measurable
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hne ENNReal.ofReal_ne_top hfc.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hne ENNReal.ofReal_ne_top hf.aestronglyMeasurable,
    ENNReal.toReal_ofReal hp.le,
    lintegral_comp_smul_space d hc (fun y => ‖f y‖ₑ ^ p) (hf.measurable.eNorm.pow_const p),
    ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.mpr hp).le,
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (one_div_pos.mpr hp).le]
  congr 2
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
    Real.inv_rpow hc.le, ← Real.rpow_neg hc.le]
  congr 1; ring

private lemma map_mul_volume_real {c : ℝ} (hc : 0 < c) :
    Measure.map (fun t : ℝ => c * t) (volume : Measure ℝ) =
      ENNReal.ofReal c⁻¹ • (volume : Measure ℝ) := by
  have hm : Measurable (fun t : ℝ => c * t) := (continuous_const.mul continuous_id).measurable
  ext s hs
  rw [Measure.map_apply hm hs, smul_apply, smul_eq_mul]
  have hpre : (fun t : ℝ => c * t) ⁻¹' s = c⁻¹ • s := by
    ext t; constructor
    · intro ht; exact ⟨c * t, ht, by simp [smul_eq_mul, inv_mul_cancel_left₀ hc.ne']⟩
    · rintro ⟨y, hy, rfl⟩; simpa [smul_eq_mul, mul_inv_cancel_left₀ hc.ne'] using hy
  rw [hpre, (volume : Measure ℝ).addHaar_smul_of_nonneg (inv_nonneg.mpr hc.le) s]
  simp

private lemma lintegral_comp_mul_real {c : ℝ} (hc : 0 < c) (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ t : ℝ, f (c * t)) = ENNReal.ofReal c⁻¹ * ∫⁻ r : ℝ, f r := by
  have hm : Measurable (fun t : ℝ => c * t) := (continuous_const.mul continuous_id).measurable
  rw [← lintegral_map hf hm, map_mul_volume_real hc, lintegral_smul_measure, smul_eq_mul]

private lemma integral_comp_mul_real {c : ℝ} (hc : 0 < c) (f : ℝ → ℂ) (hf : StronglyMeasurable f) :
    (∫ t : ℝ, f (c * t)) = ((c⁻¹ : ℝ) : ℂ) * ∫ r : ℝ, f r := by
  have hm : Measurable (fun t : ℝ => c * t) := (continuous_const.mul continuous_id).measurable
  rw [← integral_map hm.aemeasurable hf.aestronglyMeasurable,
    map_mul_volume_real hc, integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr hc.le),
    Complex.real_smul]

/-! ### Annular profile `annulusChi`, Lemma 8.2 (`lem_ls_single`), and kernel decay -/

/-- Radial profile `χ(ρ) = ρ^{(d-1)/2} bumpAnnulus part (ρ e₀)` for `ρ > 0`. -/
private def annulusChi (d : ℕ) (hd : 3 ≤ d) (part : RadialDyadicPartition d) (ρ : ℝ) : ℂ :=
  if 0 < ρ then
    ((ρ ^ sDecay d : ℝ) : ℂ) * bumpAnnulus part (ρ • EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ))
  else 0

private lemma bumpAnnulus_radial {d : ℕ} (part : RadialDyadicPartition d)
    {ξ₁ ξ₂ : Space d} (h : ‖ξ₁‖ = ‖ξ₂‖) : bumpAnnulus part ξ₁ = bumpAnnulus part ξ₂ := by
  unfold bumpAnnulus
  congr 1
  · congr 1
    · exact part.radial _ _ (by rw [norm_two_zpow_smul, norm_two_zpow_smul, h])
    · exact part.radial _ _ (by rw [norm_two_zpow_smul, norm_two_zpow_smul, h])
  · exact part.radial _ _ (by rw [norm_two_zpow_smul, norm_two_zpow_smul, h])

private lemma annulusChi_props (d : ℕ) (hd : 3 ≤ d) (part : RadialDyadicPartition d) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (annulusChi d hd part) ∧
    HasCompactSupport (annulusChi d hd part) ∧
    tsupport (annulusChi d hd part) ⊆ Ioi (0 : ℝ) := by
  let e0 : Space d := EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)
  have he0_norm : ‖e0‖ = 1 := by simp [e0]
  have hlo : ∀ ρ : ℝ, ρ ≤ 1 / 4 → annulusChi d hd part ρ = 0 := by
    intro ρ hρ; unfold annulusChi; split_ifs with hp
    · have hn : ‖ρ • e0‖ ≤ 1 / 4 := by
        rw [norm_smul, he0_norm, mul_one, Real.norm_of_nonneg hp.le]; exact hρ
      rw [bumpAnnulus_eq_zero_of_norm_le part hn, mul_zero]
    · rfl
  have hhi : ∀ ρ : ℝ, 4 ≤ ρ → annulusChi d hd part ρ = 0 := by
    intro ρ hρ; unfold annulusChi; split_ifs with hp
    · have hn : 4 ≤ ‖ρ • e0‖ := by
        rw [norm_smul, he0_norm, mul_one, Real.norm_of_nonneg hp.le]; exact hρ
      rw [bumpAnnulus_eq_zero_of_le_norm part hn, mul_zero]
    · rfl
  refine ⟨?_, ?_, ?_⟩
  · have hb_sm : ContDiff ℝ (∞ : WithTop ℕ∞) (bumpAnnulus part) := by
      unfold bumpAnnulus
      exact ((part.smooth.comp (contDiff_const_smul _)).add
        (part.smooth.comp (contDiff_const_smul _))).add
        (part.smooth.comp (contDiff_const_smul _))
    rw [contDiff_iff_contDiffAt]
    intro ρ
    by_cases hρ : ρ < 1 / 4
    · have hev : annulusChi d hd part =ᶠ[nhds ρ] fun _ => 0 := by
        filter_upwards [(isOpen_lt continuous_id continuous_const).mem_nhds hρ] with r hr
        exact hlo r hr.le
      exact contDiffAt_const.congr_of_eventuallyEq hev
    · have hpos : 0 < ρ := by linarith [not_lt.mp hρ]
      have hev : annulusChi d hd part =ᶠ[nhds ρ]
          fun r => ((r ^ sDecay d : ℝ) : ℂ) * bumpAnnulus part (r • e0) := by
        filter_upwards [(isOpen_lt continuous_const continuous_id).mem_nhds hpos] with r hr
        have hr' : 0 < r := hr
        simp [annulusChi, hr', e0]
      have hrpow : ContDiffAt ℝ (∞ : WithTop ℕ∞) (fun r : ℝ => r ^ sDecay d) ρ :=
        contDiffAt_infty.mpr fun _ => Real.contDiffAt_rpow_const (Or.inl hpos.ne')
      have hsm1 : ContDiffAt ℝ (∞ : WithTop ℕ∞) (fun r : ℝ => ((r ^ sDecay d : ℝ) : ℂ)) ρ :=
        Complex.ofRealCLM.contDiff.contDiffAt.comp ρ hrpow
      have hsm2 : ContDiffAt ℝ (∞ : WithTop ℕ∞) (fun r : ℝ => bumpAnnulus part (r • e0)) ρ := by
        have hlin : ContDiff ℝ (∞ : WithTop ℕ∞) (fun r : ℝ => r • e0) :=
          (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) e0).contDiff
        exact hb_sm.contDiffAt.comp ρ hlin.contDiffAt
      exact (hsm1.mul hsm2).congr_of_eventuallyEq hev
  · refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := 1 / 4) (b := 4)) ?_
    intro ρ hρ; constructor
    · by_contra h; exact Function.mem_support.mp hρ (hlo ρ (not_le.mp h).le)
    · by_contra h; exact Function.mem_support.mp hρ (hhi ρ (not_le.mp h).le)
  · refine (closure_minimal (fun ρ hρ => ?_) (isClosed_Ici (a := (1 / 4 : ℝ)))).trans
      (fun ρ hρ => lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 4) hρ)
    by_contra h
    exact Function.mem_support.mp hρ (hlo ρ (not_le.mp h).le)

/-- Exact rescaling identity for `halfWaveAtom (annulusChi d hd part)`. -/
private lemma halfWaveAtom_annulusChi_eq (d : ℕ) (hd : 3 ≤ d) (part : RadialDyadicPartition d)
    {r : ℝ} (hr : 0 < r) (y x : Space d) :
    ((r ^ (-sDecay d) : ℝ) : ℂ) * halfWaveAtom (annulusChi d hd part) (y, r) x =
      invFourierTransform (fun ζ : Space d =>
        bumpAnnulus part ζ * ePhase (-(‖ζ‖ * r + inner ℝ y ζ))) x := by
  unfold halfWaveAtom invFourierTransform
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ζ => ?_)
  by_cases hζ : ‖ζ‖ = 0
  · have hb0 : bumpAnnulus part ζ = 0 := bumpAnnulus_eq_zero_of_norm_le part (by linarith)
    simp [hζ, hb0]
  · have hζ_pos : 0 < ‖ζ‖ := lt_of_le_of_ne (norm_nonneg ζ) (Ne.symm hζ)
    have he0 : ‖‖ζ‖ • EuclideanSpace.single (⟨0, by omega⟩ : Fin d) (1 : ℝ)‖ = ‖ζ‖ := by
      rw [norm_smul, Real.norm_of_nonneg hζ_pos.le]; simp
    have hrad := bumpAnnulus_radial part he0
    have hpow : r ^ (-sDecay d) * (r / ‖ζ‖) ^ sDecay d * ‖ζ‖ ^ sDecay d = 1 := by
      rw [Real.div_rpow hr.le hζ_pos.le, mul_div_assoc', ← Real.rpow_add hr, neg_add_cancel,
        Real.rpow_zero, one_div, inv_mul_cancel₀ (Real.rpow_pos_of_pos hζ_pos _).ne']
    simp only [hζ, ↓reduceIte, annulusChi, hζ_pos, Complex.real_smul]
    rw [hrad]
    have hmul : ((r ^ (-sDecay d) : ℝ) : ℂ) *
        ((((r / ‖ζ‖) ^ sDecay d : ℝ) : ℂ) *
          ((((‖ζ‖ ^ sDecay d : ℝ) : ℂ) * bumpAnnulus part ζ) *
            ePhase (-(‖ζ‖ * r + inner ℝ y ζ))) * ePhase (inner ℝ x ζ)) =
        (((r ^ (-sDecay d) * (r / ‖ζ‖) ^ sDecay d * ‖ζ‖ ^ sDecay d : ℝ) : ℂ)) *
          (bumpAnnulus part ζ * ePhase (-(‖ζ‖ * r + inner ℝ y ζ)) * ePhase (inner ℝ x ζ)) := by
      push_cast; ring
    rw [hmul, hpow, Complex.ofReal_one, one_mul]

/-- The single-scale rescaled half-wave operator `\widetilde{T}_k h`. -/
private def tildeHalfWaveOp {d : ℕ} (part : RadialDyadicPartition d) (k : ℕ)
    (h : Space d × ℝ → ℂ) (x : Space d) : ℂ :=
  ∫ t in Icc (99 / 100 : ℝ) (201 / 100),
    invFourierTransform (fun ξ =>
      ePhase (-(t * ‖ξ‖)) * (bumpAnnulus part ((2 : ℝ) ^ (-(k : ℤ)) • ξ) *
        fourierTransform (fun y => h (y, t)) ξ)) x

/-- The convolution kernel `K_k^\circ(z, t)` of `e^{-it|D|} \widetilde{P}_k^\circ`. -/
private def tildeWaveKernel {d : ℕ} (part : RadialDyadicPartition d) (k : ℕ)
    (z : Space d) (t : ℝ) : ℂ :=
  invFourierTransform (fun ξ : Space d =>
    ePhase (-(t * ‖ξ‖)) * bumpAnnulus part ((2 : ℝ) ^ (-(k : ℤ)) • ξ)) z

/-- Exact relation between `tildeWaveKernel` and `halfWaveAtom (annulusChi d hd part)`. -/
private lemma tildeWaveKernel_eq_halfWaveAtom (d : ℕ) (hd : 3 ≤ d) (part : RadialDyadicPartition d)
    (k : ℕ) {t : ℝ} (ht : 0 < t) (z : Space d) :
    tildeWaveKernel part k z t =
      ((((2 : ℝ) ^ (k : ℤ)) ^ d * (((2 : ℝ) ^ (k : ℤ) * t) ^ (-sDecay d)) : ℝ) : ℂ) *
        halfWaveAtom (annulusChi d hd part) (0, (2 : ℝ) ^ (k : ℤ) * t) ((2 : ℝ) ^ (k : ℤ) • z) := by
  let s : ℝ := (2 : ℝ) ^ (k : ℤ)
  have hs : 0 < s := by positivity
  have hst : 0 < s * t := mul_pos hs ht
  have h1 := halfWaveAtom_annulusChi_eq d hd part hst 0 (s • z)
  have h2 : invFourierTransform (fun ζ : Space d =>
      bumpAnnulus part ζ * ePhase (-(‖ζ‖ * (s * t) + inner ℝ 0 ζ))) (s • z) =
      (((s⁻¹) ^ d : ℝ) : ℂ) * tildeWaveKernel part k z t := by
    have hsm : StronglyMeasurable fun ξ : Space d =>
        ePhase (-(t * ‖ξ‖)) * bumpAnnulus part ((2 : ℝ) ^ (-(k : ℤ)) • ξ) *
          ePhase (inner ℝ z ξ) := by
      have hb_c : Continuous (bumpAnnulus part) := by
        unfold bumpAnnulus
        exact ((part.smooth.continuous.comp (continuous_const_smul _)).add
          (part.smooth.continuous.comp (continuous_const_smul _))).add
          (part.smooth.continuous.comp (continuous_const_smul _))
      exact ((continuous_ePhase.comp (by fun_prop)).mul
        (hb_c.comp (continuous_const_smul _))).stronglyMeasurable.mul
        (continuous_ePhase.comp (by fun_prop)).stronglyMeasurable
    have hchg := integral_comp_smul_space d hs _ hsm
    unfold tildeWaveKernel invFourierTransform
    rw [← hchg]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ζ => ?_)
    have hinv : (2 : ℝ) ^ (-(k : ℤ)) • (s • ζ) = ζ := by
      rw [smul_smul, show (2 : ℝ) ^ (-(k : ℤ)) * s = 1 by
        dsimp only [s]; rw [← zpow_add₀ (by norm_num)]; simp, one_smul]
    have hnorm : ‖s • ζ‖ = s * ‖ζ‖ := by rw [norm_smul, Real.norm_of_nonneg hs.le]
    have hinn : inner ℝ z (s • ζ) = inner ℝ (s • z) ζ := by
      rw [real_inner_smul_right, real_inner_smul_left]
    simp only [inner_zero_left, add_zero, hinv, hnorm, hinn]
    have harg : -(t * (s * ‖ζ‖)) = -(‖ζ‖ * (s * t)) := by ring
    rw [harg]; ring
  rw [h2] at h1
  have hmul := congrArg (fun w : ℂ => ((s ^ d : ℝ) : ℂ) * w) h1
  have hcancel : ((s ^ d : ℝ) : ℂ) * (((s⁻¹) ^ d : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← mul_pow, mul_inv_cancel₀ hs.ne', one_pow, Complex.ofReal_one]
  rw [← mul_assoc (((s ^ d : ℝ) : ℂ)) (((s⁻¹) ^ d : ℝ) : ℂ), hcancel, one_mul] at hmul
  rw [← hmul]
  dsimp only [s]
  push_cast; ring

/-- Convolution representation of `tildeHalfWaveOp part k h` using `tildeWaveKernel`. -/
private lemma tildeHalfWaveOp_eq_kernel_integral {d : ℕ} (part : RadialDyadicPartition d) (k : ℕ)
    (h : Space d × ℝ → ℂ) (hh_sm : StronglyMeasurable h)
    (hbd : ∃ M R : ℝ, 0 < R ∧ (∀ z, ‖h z‖ ≤ M) ∧
      (∀ y t, h (y, t) ≠ 0 → ‖y‖ ≤ R ∧ t ∈ Icc (99 / 100 : ℝ) (201 / 100)))
    (x : Space d) :
    tildeHalfWaveOp part k h x =
      ∫ t in Icc (99 / 100 : ℝ) (201 / 100),
        ∫ y : Space d, tildeWaveKernel part k (x - y) t * h (y, t) := by
  obtain ⟨M, R, hR, hM, hsupp⟩ := hbd
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM (0, 0))
  obtain ⟨Mη, hMη⟩ := eta_bounded part
  have hMη0 : 0 ≤ Mη := (norm_nonneg _).trans (hMη 0)
  have hb_c : Continuous (bumpAnnulus part) := by
    unfold bumpAnnulus
    exact ((part.smooth.continuous.comp (continuous_const_smul _)).add
      (part.smooth.continuous.comp (continuous_const_smul _))).add
      (part.smooth.continuous.comp (continuous_const_smul _))
  have hb_bd : ∀ ζ : Space d, ‖bumpAnnulus part ζ‖ ≤ 3 * Mη := by
    intro ζ; unfold bumpAnnulus
    refine (norm_add_le _ _).trans ?_
    refine (add_le_add (norm_add_le _ _) le_rfl).trans ?_
    linarith [hMη ((2 : ℝ) ^ (1 : ℤ) • ζ), hMη ((2 : ℝ) ^ (0 : ℤ) • ζ), hMη ((2 : ℝ) ^ (-1 : ℤ) • ζ)]
  unfold tildeHalfWaveOp
  refine setIntegral_congr_fun measurableSet_Icc fun t _ => ?_
  let s : ℝ := (2 : ℝ) ^ (k : ℤ)
  have hs : 0 < s := by positivity
  -- Fubini on `(ξ, y) ∈ Space d × Space d`
  have hint_prod : Integrable (fun p : Space d × Space d =>
      (ePhase (-(t * ‖p.1‖)) * bumpAnnulus part ((2 : ℝ) ^ (-(k : ℤ)) • p.1) *
        ePhase (inner ℝ x p.1)) * (h (p.2, t) * ePhase (-inner ℝ p.2 p.1)))
      (volume.prod volume) := by
    have hmeas : StronglyMeasurable fun p : Space d × Space d =>
        (ePhase (-(t * ‖p.1‖)) * bumpAnnulus part ((2 : ℝ) ^ (-(k : ℤ)) • p.1) *
          ePhase (inner ℝ x p.1)) * (h (p.2, t) * ePhase (-inner ℝ p.2 p.1)) := by
      have h1 : Continuous fun p : Space d × Space d =>
          ePhase (-(t * ‖p.1‖)) * bumpAnnulus part ((2 : ℝ) ^ (-(k : ℤ)) • p.1) *
            ePhase (inner ℝ x p.1) :=
        ((continuous_ePhase.comp (by fun_prop)).mul
          (hb_c.comp (by fun_prop))).mul (continuous_ePhase.comp (by fun_prop))
      have h2 : StronglyMeasurable fun p : Space d × Space d => h (p.2, t) :=
        hh_sm.comp_measurable (measurable_snd.prodMk measurable_const)
      exact h1.stronglyMeasurable.mul (h2.mul (continuous_ePhase.comp (by fun_prop)).stronglyMeasurable)
    have hdom1 : Integrable (fun ξ : Space d =>
        (Metric.closedBall (0 : Space d) (4 * s)).indicator (fun _ => 3 * Mη) ξ) volume :=
      (integrableOn_const (hs := (isCompact_closedBall (0 : Space d) (4 * s)).measure_lt_top.ne)).integrable_indicator
        measurableSet_closedBall
    have hdom2 : Integrable (fun y : Space d =>
        (Metric.closedBall (0 : Space d) R).indicator (fun _ => M) y) volume :=
      (integrableOn_const (hs := (isCompact_closedBall (0 : Space d) R).measure_lt_top.ne)).integrable_indicator
        measurableSet_closedBall
    have hdom : Integrable (fun p : Space d × Space d =>
        ((Metric.closedBall (0 : Space d) (4 * s)).indicator (fun _ => 3 * Mη) p.1) *
        ((Metric.closedBall (0 : Space d) R).indicator (fun _ => M) p.2)) (volume.prod volume) :=
      hdom1.mul_prod hdom2
    refine hdom.mono' hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun ⟨ξ, y⟩ => ?_)
    rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_ePhase, norm_ePhase, norm_ePhase,
      one_mul, mul_one, mul_one]
    by_cases hξ : ‖ξ‖ ≤ 4 * s
    · by_cases hy : ‖y‖ ≤ R
      · simp only [Set.indicator_of_mem (mem_closedBall_zero_iff.mpr hξ),
          Set.indicator_of_mem (mem_closedBall_zero_iff.mpr hy)]
        exact mul_le_mul (hb_bd _) (hM _) (norm_nonneg _) (by positivity)
      · have hy0 : h (y, t) = 0 := by
          by_contra hne; exact hy (hsupp y t hne).1
        rw [hy0, norm_zero, mul_zero]
        exact mul_nonneg (Set.indicator_nonneg (fun _ _ => by positivity) _)
          (Set.indicator_nonneg (fun _ _ => hM0) _)
    · have hξ0 : bumpAnnulus part ((2 : ℝ) ^ (-(k : ℤ)) • ξ) = 0 := by
        apply bumpAnnulus_eq_zero_of_le_norm part
        rw [norm_two_zpow_smul]
        have hlt : 4 * s < ‖ξ‖ := not_le.mp hξ
        have hmul : (2 : ℝ) ^ (-(k : ℤ)) * s = 1 := by
          dsimp only [s]; rw [← zpow_add₀ (by norm_num)]; simp
        nlinarith [show (0 : ℝ) < (2 : ℝ) ^ (-(k : ℤ)) by positivity]
      rw [hξ0, norm_zero, zero_mul]
      exact mul_nonneg (Set.indicator_nonneg (fun _ _ => by positivity) _)
        (Set.indicator_nonneg (fun _ _ => hM0) _)
  unfold invFourierTransform fourierTransform tildeWaveKernel
  calc ∫ ξ : Space d, ePhase (-(t * ‖ξ‖)) * (bumpAnnulus part ((2 : ℝ) ^ (-(k : ℤ)) • ξ) *
        (∫ y : Space d, h (y, t) * ePhase (-inner ℝ y ξ))) * ePhase (inner ℝ x ξ)
      = ∫ ξ : Space d, ∫ y : Space d,
          (ePhase (-(t * ‖ξ‖)) * bumpAnnulus part ((2 : ℝ) ^ (-(k : ℤ)) • ξ) *
            ePhase (inner ℝ x ξ)) * (h (y, t) * ePhase (-inner ℝ y ξ)) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
        dsimp only
        rw [integral_const_mul]; ring
    _ = ∫ y : Space d, ∫ ξ : Space d,
          (ePhase (-(t * ‖ξ‖)) * bumpAnnulus part ((2 : ℝ) ^ (-(k : ℤ)) • ξ) *
            ePhase (inner ℝ x ξ)) * (h (y, t) * ePhase (-inner ℝ y ξ)) :=
        integral_integral_swap hint_prod
    _ = ∫ y : Space d, (∫ ξ : Space d, ePhase (-(t * ‖ξ‖)) *
          bumpAnnulus part ((2 : ℝ) ^ (-(k : ℤ)) • ξ) * ePhase (inner ℝ (x - y) ξ)) * h (y, t) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
        dsimp only
        rw [← integral_mul_const]
        refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
        have he : ePhase (inner ℝ x ξ) * ePhase (-inner ℝ y ξ) = ePhase (inner ℝ (x - y) ξ) := by
          rw [← ePhase_add, inner_sub_left, sub_eq_add_neg]
        calc (ePhase (-(t * ‖ξ‖)) * bumpAnnulus part ((2 : ℝ) ^ (-(k : ℤ)) • ξ) *
                ePhase (inner ℝ x ξ)) * (h (y, t) * ePhase (-inner ℝ y ξ))
            = ePhase (-(t * ‖ξ‖)) * bumpAnnulus part ((2 : ℝ) ^ (-(k : ℤ)) • ξ) *
                (ePhase (inner ℝ x ξ) * ePhase (-inner ℝ y ξ)) * h (y, t) := by ring
          _ = ePhase (-(t * ‖ξ‖)) * bumpAnnulus part ((2 : ℝ) ^ (-(k : ℤ)) • ξ) *
                ePhase (inner ℝ (x - y) ξ) * h (y, t) := by rw [he]

/-- **Lemma 8.2 (`lem:ls-single`)**: Single-scale rescaled half-wave bound deduced directly
from `ContAnnularProp d p₁` (Corollary 7.1). -/
private lemma lem_ls_single (d : ℕ) (hd : 3 ≤ d) (part : RadialDyadicPartition d)
    (p₁ : ℝ) (hp₁1 : 1 < p₁) (hp₁c : p₁ < pCrit d) (hCont : ContAnnularProp d p₁) :
    ∃ C : ℝ, 0 < C ∧ ∀ (k : ℕ), 1 ≤ k →
      ∀ (h : Space d × ℝ → ℂ), StronglyMeasurable h →
        (∃ M R : ℝ, 0 < R ∧ (∀ z, ‖h z‖ ≤ M) ∧
          (∀ y t, h (y, t) ≠ 0 → ‖y‖ ≤ R ∧ t ∈ Icc (99 / 100 : ℝ) (201 / 100))) →
        eLpNorm (tildeHalfWaveOp part k h) (ENNReal.ofReal p₁) volume ≤
          ENNReal.ofReal (C * (2 : ℝ) ^ ((k : ℝ) * sPlus d (Real.conjExponent p₁))) *
            eLpNorm h (ENNReal.ofReal p₁) (volume.prod volume) := by
  have hp₁0 : 0 < p₁ := by linarith
  obtain ⟨hχ_sm, hχ_cpt, hχ_supp⟩ := annulusChi_props d hd part
  obtain ⟨C0, hC0_pos, _, hCont_hw⟩ := hCont (annulusChi d hd part) hχ_sm hχ_cpt hχ_supp
  set Cscale : ℝ := (99 / 100 : ℝ) ^ (-sDecay d) * (201 / 100 : ℝ) ^ (((d : ℝ) - 1) / p₁) with hCscale
  have hCscale_pos : 0 < Cscale := by positivity
  refine ⟨C0 * Cscale, mul_pos hC0_pos hCscale_pos, fun k hk h hh_sm hbd => ?_⟩
  obtain ⟨M, R, hR, hM, hsupp⟩ := hbd
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM (0, 0))
  let s : ℝ := (2 : ℝ) ^ (k : ℤ)
  have hs : 0 < s := by positivity
  have hs2 : 2 ≤ s := by
    have : (2 : ℝ) ^ (1 : ℤ) ≤ (2 : ℝ) ^ (k : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    simpa [s] using this
  let H : Space d × ℝ → ℂ := fun z =>
    if 1 ≤ z.2 then ((z.2 ^ (-sDecay d) : ℝ) : ℂ) * h (s⁻¹ • z.1, s⁻¹ * z.2) else 0
  have hH_sm : StronglyMeasurable H := by
    have h1 : StronglyMeasurable fun z : Space d × ℝ => ((z.2 ^ (-sDecay d) : ℝ) : ℂ) :=
      (Complex.continuous_ofReal.measurable.comp (measurable_snd.pow_const (-sDecay d))).stronglyMeasurable
    have h2 : StronglyMeasurable fun z : Space d × ℝ => h (s⁻¹ • z.1, s⁻¹ * z.2) :=
      hh_sm.comp_measurable
        (((continuous_const_smul s⁻¹).measurable.comp measurable_fst).prodMk
          ((continuous_const.mul continuous_id : Continuous (fun t : ℝ => s⁻¹ * t)).measurable.comp measurable_snd))
    exact StronglyMeasurable.ite (measurableSet_le measurable_const measurable_snd) (h1.mul h2)
      stronglyMeasurable_const
  -- Exact identity: `tildeHalfWaveOp part k h x = s⁻¹ * (∫ r in Ici 1, ∫ y, H (y, r) * halfWaveAtom χ (y, r) (s • x))`
  let F : Space d → ℂ := fun w =>
    ∫ r in Ici (1 : ℝ), ∫ y : Space d, H (y, r) * halfWaveAtom (annulusChi d hd part) (y, r) w
  have hident : ∀ x : Space d, tildeHalfWaveOp part k h x = ((s⁻¹ : ℝ) : ℂ) * F (s • x) := by
    intro x
    rw [tildeHalfWaveOp_eq_kernel_integral part k h hh_sm ⟨M, R, hR, hM, hsupp⟩ x]
    -- Rewrite inner integral by changing variables `y ↦ s⁻¹ • y`, `t ↦ s⁻¹ * r`
    have hinner : ∀ t : ℝ, t ∈ Icc (99 / 100 : ℝ) (201 / 100) →
        (∫ y : Space d, tildeWaveKernel part k (x - y) t * h (y, t)) =
          ((s ^ (-d : ℤ) : ℝ) : ℂ) * ((s ^ d : ℝ) : ℂ) *
            ∫ y : Space d, H (y, s * t) * halfWaveAtom (annulusChi d hd part) (y, s * t) (s • x) := by
      intro t ht
      have ht_pos : 0 < t := by linarith [ht.1]
      have hst1 : 1 ≤ s * t := by nlinarith [ht.1]
      have hst_pos : 0 < s * t := by linarith
      have hsm_y : StronglyMeasurable fun y : Space d =>
          H (y, s * t) * halfWaveAtom (annulusChi d hd part) (y, s * t) (s • x) := by
        have hA : StronglyMeasurable fun y : Space d => H (y, s * t) :=
          hH_sm.comp_measurable (measurable_id.prodMk measurable_const)
        have hB : StronglyMeasurable fun y : Space d =>
            halfWaveAtom (annulusChi d hd part) (y, s * t) (s • x) := by
          unfold halfWaveAtom invFourierTransform
          have hsm_all : StronglyMeasurable fun p : Space d × Space d =>
              (if ‖p.2‖ = 0 then (0 : ℂ)
               else (((s * t) / ‖p.2‖) ^ sDecay d : ℝ) •
                 (annulusChi d hd part ‖p.2‖ * ePhase (-(‖p.2‖ * (s * t) + inner ℝ p.1 p.2)))) *
                ePhase (inner ℝ (s • x) p.2) := by
            have h1 : StronglyMeasurable fun p : Space d × Space d =>
                (((s * t) / ‖p.2‖) ^ sDecay d : ℝ) :=
              ((measurable_const.div (continuous_norm.measurable.comp measurable_snd)).pow_const _).stronglyMeasurable
            have h2 : StronglyMeasurable fun p : Space d × Space d =>
                annulusChi d hd part ‖p.2‖ * ePhase (-(‖p.2‖ * (s * t) + inner ℝ p.1 p.2)) :=
              (hχ_sm.continuous.comp (continuous_norm.comp continuous_snd)).stronglyMeasurable.mul
                (continuous_ePhase.comp (by fun_prop)).stronglyMeasurable
            exact (StronglyMeasurable.ite
              (measurableSet_eq_fun (continuous_norm.measurable.comp measurable_snd) measurable_const)
              stronglyMeasurable_const (h1.smul h2)).mul
              (continuous_ePhase.comp (by fun_prop)).stronglyMeasurable
          exact hsm_all.integral_prod_right'
        exact hA.mul hB
      have hchg := integral_comp_smul_space d hs _ hsm_y
      have hcancel : ((s ^ (-d : ℤ) : ℝ) : ℂ) * ((s ^ d : ℝ) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_pos hs d).ne',
          Complex.ofReal_one]
      rw [hcancel, one_mul]
      -- Wait: `∫ y', H (s • y', s * t) * F_{(s • y', s * t)}(s • x) = (s⁻¹)^d * ∫ y, H (y, s * t) * F_{(y, s * t)}(s • x)`
      -- And `tildeWaveKernel part k (x - y') t = s^d * (s * t)^{-sDecay d} * F_{(0, s*t)}(s • (x - y'))`
      -- `= s^d * (s * t)^{-sDecay d} * F_{(s • y', s*t)}(s • x)`!
      have hshift : ∀ y' : Space d,
          halfWaveAtom (annulusChi d hd part) (0, s * t) (s • (x - y')) =
            halfWaveAtom (annulusChi d hd part) (s • y', s * t) (s • x) := by
        intro y'
        unfold halfWaveAtom invFourierTransform
        refine integral_congr_ae (Filter.Eventually.of_forall fun ζ => ?_)
        by_cases hζ : ‖ζ‖ = 0
        · simp [hζ]
        · simp only [hζ, ↓reduceIte, inner_zero_left, add_zero, smul_sub, inner_sub_left,
            Complex.real_smul]
          have he : ePhase (-(‖ζ‖ * (s * t))) * ePhase (inner ℝ (s • x) ζ - inner ℝ (s • y') ζ) =
              ePhase (-(‖ζ‖ * (s * t) + inner ℝ (s • y') ζ)) * ePhase (inner ℝ (s • x) ζ) := by
            rw [← ePhase_add, ← ePhase_add]; congr 1; ring
          calc (((s * t / ‖ζ‖) ^ sDecay d : ℝ) : ℂ) *
                (annulusChi d hd part ‖ζ‖ * ePhase (-(‖ζ‖ * (s * t)))) *
                ePhase (inner ℝ (s • x) ζ - inner ℝ (s • y') ζ)
              = (((s * t / ‖ζ‖) ^ sDecay d : ℝ) : ℂ) * annulusChi d hd part ‖ζ‖ *
                  (ePhase (-(‖ζ‖ * (s * t))) * ePhase (inner ℝ (s • x) ζ - inner ℝ (s • y') ζ)) := by ring
            _ = (((s * t / ‖ζ‖) ^ sDecay d : ℝ) : ℂ) * annulusChi d hd part ‖ζ‖ *
                  (ePhase (-(‖ζ‖ * (s * t) + inner ℝ (s • y') ζ)) * ePhase (inner ℝ (s • x) ζ)) := by rw [he]
            _ = (((s * t / ‖ζ‖) ^ sDecay d : ℝ) : ℂ) *
                  (annulusChi d hd part ‖ζ‖ * ePhase (-(‖ζ‖ * (s * t) + inner ℝ (s • y') ζ))) *
                  ePhase (inner ℝ (s • x) ζ) := by ring
      have hintegrand : ∀ y' : Space d,
          tildeWaveKernel part k (x - y') t * h (y', t) =
            ((s ^ d : ℝ) : ℂ) *
              (H (s • y', s * t) * halfWaveAtom (annulusChi d hd part) (s • y', s * t) (s • x)) := by
        intro y'
        rw [tildeWaveKernel_eq_halfWaveAtom d hd part k ht_pos (x - y'), hshift y']
        have hHval : H (s • y', s * t) = (((s * t) ^ (-sDecay d) : ℝ) : ℂ) * h (y', t) := by
          simp only [H, hst1, ↓reduceIte, inv_smul_smul₀ hs.ne', inv_mul_cancel_left₀ hs.ne']
        rw [hHval]; dsimp only [s]; push_cast; ring
      simp_rw [hintegrand]
      rw [integral_const_mul, hchg, ← mul_assoc, ← Complex.ofReal_mul, ← mul_pow,
        mul_inv_cancel₀ hs.ne', one_pow, Complex.ofReal_one, one_mul]
    -- Integrate over `t ∈ [99/100, 201/100]` and change variables `r = s * t`
    let G : ℝ → ℂ := fun r =>
      ∫ y : Space d, H (y, r) * halfWaveAtom (annulusChi d hd part) (y, r) (s • x)
    have hG_zero : ∀ r : ℝ, r ∉ Icc (s * (99 / 100)) (s * (201 / 100)) → G r = 0 := by
      intro r hr
      dsimp only [G]
      have h0 : ∀ y : Space d, H (y, r) = 0 := by
        intro y; simp only [H]; split_ifs with hr1
        · have hh0 : h (s⁻¹ • y, s⁻¹ * r) = 0 := by
            by_contra hne
            have hmem := (hsupp (s⁻¹ • y) (s⁻¹ * r) hne).2
            apply hr
            constructor
            · have := mul_le_mul_of_nonneg_left hmem.1 hs.le
              rwa [mul_inv_cancel_left₀ hs.ne'] at this
            · have := mul_le_mul_of_nonneg_left hmem.2 hs.le
              rwa [mul_inv_cancel_left₀ hs.ne'] at this
          rw [hh0, mul_zero]
        · rfl
      simp [h0]
    have hG_sm : StronglyMeasurable G := by
      -- `G r = ∫ y, H (y, r) * halfWaveAtom χ (y, r) (s • x)`
      have hB : StronglyMeasurable fun p : ℝ × Space d =>
          halfWaveAtom (annulusChi d hd part) (p.2, p.1) (s • x) := by
        unfold halfWaveAtom invFourierTransform
        have hsm_all : StronglyMeasurable fun q : (ℝ × Space d) × Space d =>
            (if ‖q.2‖ = 0 then (0 : ℂ)
             else ((q.1.1 / ‖q.2‖) ^ sDecay d : ℝ) •
               (annulusChi d hd part ‖q.2‖ * ePhase (-(‖q.2‖ * q.1.1 + inner ℝ q.1.2 q.2)))) *
              ePhase (inner ℝ (s • x) q.2) := by
          have h1 : StronglyMeasurable fun q : (ℝ × Space d) × Space d =>
              ((q.1.1 / ‖q.2‖) ^ sDecay d : ℝ) :=
            ((measurable_fst.comp measurable_fst).div (continuous_norm.measurable.comp measurable_snd)).pow_const _ |>.stronglyMeasurable
          have h2 : StronglyMeasurable fun q : (ℝ × Space d) × Space d =>
              annulusChi d hd part ‖q.2‖ * ePhase (-(‖q.2‖ * q.1.1 + inner ℝ q.1.2 q.2)) :=
            (hχ_sm.continuous.comp (continuous_norm.comp continuous_snd)).stronglyMeasurable.mul
              (continuous_ePhase.comp (by fun_prop)).stronglyMeasurable
          exact (StronglyMeasurable.ite (measurableSet_eq_fun (continuous_norm.measurable.comp measurable_snd) measurable_const)
            stronglyMeasurable_const (h1.smul h2)).mul
            (continuous_ePhase.comp (by fun_prop)).stronglyMeasurable
        exact hsm_all.integral_prod_right'
      have hA : StronglyMeasurable fun p : ℝ × Space d => H (p.2, p.1) :=
        hH_sm.comp_measurable (measurable_snd.prodMk measurable_fst)
      exact (hA.mul hB).integral_prod_right'
    have hIcc_eq : ∫ t in Icc (99 / 100 : ℝ) (201 / 100), G (s * t) =
        ((s⁻¹ : ℝ) : ℂ) * ∫ r in Ici (1 : ℝ), G r := by
      have h1 : (∫ t in Icc (99 / 100 : ℝ) (201 / 100), G (s * t)) = ∫ t : ℝ, G (s * t) := by
        rw [← integral_indicator measurableSet_Icc]
        refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
        by_cases ht : t ∈ Icc (99 / 100 : ℝ) (201 / 100)
        · rw [Set.indicator_of_mem ht]
        · rw [Set.indicator_of_notMem ht]
          symm; apply hG_zero
          intro hm; apply ht
          constructor
          · nlinarith [hm.1]
          · nlinarith [hm.2]
      have h2 : (∫ r in Ici (1 : ℝ), G r) = ∫ r : ℝ, G r := by
        rw [← integral_indicator measurableSet_Ici]
        refine integral_congr_ae (Filter.Eventually.of_forall fun r => ?_)
        by_cases hr : r ∈ Ici (1 : ℝ)
        · rw [Set.indicator_of_mem hr]
        · rw [Set.indicator_of_notMem hr]
          symm; apply hG_zero
          intro hm; apply hr
          show 1 ≤ r; nlinarith [hm.1]
      rw [h1, h2]
      exact integral_comp_mul_real hs G hG_sm
    calc ∫ t in Icc (99 / 100 : ℝ) (201 / 100),
          ∫ y : Space d, tildeWaveKernel part k (x - y) t * h (y, t)
        = ∫ t in Icc (99 / 100 : ℝ) (201 / 100), G (s * t) := by
          refine setIntegral_congr_fun measurableSet_Icc fun t ht => ?_
          have h := hinner t ht
          have hcancel : ((s ^ (-d : ℤ) : ℝ) : ℂ) * ((s ^ d : ℝ) : ℂ) = 1 := by
            rw [← Complex.ofReal_mul, zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_pos hs d).ne',
              Complex.ofReal_one]
          rw [hcancel, one_mul] at h
          exact h
      _ = ((s⁻¹ : ℝ) : ℂ) * F (s • x) := hIcc_eq
  -- Apply `hCont_hw` to `H`
  have hH_bd : ∃ MH R₁ R₂ : ℝ, 1 ≤ R₁ ∧ R₁ < R₂ ∧
      (∀ z, ‖H z‖ ≤ MH) ∧
      (∀ y r, H (y, r) ≠ 0 → ‖y‖ ≤ R₂ ∧ r ∈ Icc R₁ R₂) := by
    refine ⟨M, s * (99 / 100), max (s * R) (s * (201 / 100)) + 1, by nlinarith, ?_, ?_, ?_⟩
    · have : s * (99 / 100) < s * (201 / 100) := by nlinarith
      linarith [le_max_right (s * R) (s * (201 / 100))]
    · intro ⟨y, r⟩
      simp only [H]; split_ifs with hr1
      · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        have hr_le : r ^ (-sDecay d) ≤ 1 := by
          refine Real.rpow_le_one_of_one_le_of_nonpos hr1 ?_
          have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
          unfold sDecay; linarith
        calc r ^ (-sDecay d) * ‖h (s⁻¹ • y, s⁻¹ * r)‖
            ≤ 1 * M := mul_le_mul hr_le (hM _) (norm_nonneg _) zero_le_one
          _ = M := one_mul M
      · rw [norm_zero]; exact hM0
    · intro y r hne
      simp only [H] at hne
      have hr1 : 1 ≤ r := by by_contra hc; simp [hc] at hne
      simp only [hr1, ↓reduceIte] at hne
      have hhne : h (s⁻¹ • y, s⁻¹ * r) ≠ 0 := fun h0 => hne (by simp [h0])
      obtain ⟨hyR, hrI⟩ := hsupp (s⁻¹ • y) (s⁻¹ * r) hhne
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs.le)] at hyR
      refine ⟨?_, ?_, ?_⟩
      · have := mul_le_mul_of_nonneg_left hyR hs.le
        rw [← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul] at this
        linarith [le_max_left (s * R) (s * (201 / 100))]
      · have := mul_le_mul_of_nonneg_left hrI.1 hs.le
        rwa [mul_inv_cancel_left₀ hs.ne'] at this
      · have := mul_le_mul_of_nonneg_left hrI.2 hs.le
        rw [mul_inv_cancel_left₀ hs.ne'] at this
        linarith [le_max_right (s * R) (s * (201 / 100))]
  have hCont_applied := hCont_hw H hH_sm.aestronglyMeasurable hH_bd
  -- Measure-theoretic measurability of `F`
  have hF_sm : StronglyMeasurable F := by
    have hsm_all : StronglyMeasurable fun p : (Space d × ℝ) × Space d =>
        H (p.2, p.1.2) * halfWaveAtom (annulusChi d hd part) (p.2, p.1.2) p.1.1 := by
      have hA : StronglyMeasurable fun p : (Space d × ℝ) × Space d => H (p.2, p.1.2) :=
        hH_sm.comp_measurable (measurable_snd.prodMk (measurable_snd.comp measurable_fst))
      have hB : StronglyMeasurable fun p : (Space d × ℝ) × Space d =>
          halfWaveAtom (annulusChi d hd part) (p.2, p.1.2) p.1.1 := by
        unfold halfWaveAtom invFourierTransform
        have hinner : StronglyMeasurable fun q : ((Space d × ℝ) × Space d) × Space d =>
            (if ‖q.2‖ = 0 then (0 : ℂ)
             else ((q.1.1.2 / ‖q.2‖) ^ sDecay d : ℝ) •
               (annulusChi d hd part ‖q.2‖ * ePhase (-(‖q.2‖ * q.1.1.2 + inner ℝ q.1.2 q.2)))) *
              ePhase (inner ℝ q.1.1.1 q.2) := by
          have h1 : StronglyMeasurable fun q : ((Space d × ℝ) × Space d) × Space d =>
              ((q.1.1.2 / ‖q.2‖) ^ sDecay d : ℝ) :=
            (((measurable_snd.comp (measurable_fst.comp measurable_fst)).div
              (continuous_norm.measurable.comp measurable_snd)).pow_const _).stronglyMeasurable
          have h2 : StronglyMeasurable fun q : ((Space d × ℝ) × Space d) × Space d =>
              annulusChi d hd part ‖q.2‖ * ePhase (-(‖q.2‖ * q.1.1.2 + inner ℝ q.1.2 q.2)) :=
            (hχ_sm.continuous.comp (continuous_norm.comp continuous_snd)).stronglyMeasurable.mul
              (continuous_ePhase.comp (by fun_prop)).stronglyMeasurable
          exact (StronglyMeasurable.ite (measurableSet_eq_fun (continuous_norm.measurable.comp measurable_snd) measurable_const)
            stronglyMeasurable_const (h1.smul h2)).mul
            (continuous_ePhase.comp (by fun_prop)).stronglyMeasurable
        exact hinner.integral_prod_right'
      exact hA.mul hB
    exact (hsm_all.integral_prod_right' (ν := volume)).integral_prod_right' (ν := volume.restrict (Ici 1))
  -- Now rescale `eLpNorm (tildeHalfWaveOp part k h)` and bound the RHS integral
  have hfun_eq : tildeHalfWaveOp part k h = ((s⁻¹ : ℝ) : ℂ) • (fun x => F (s • x)) := by
    funext x; rw [hident x]; simp [Pi.smul_apply, smul_eq_mul]
  rw [hfun_eq]
  have hstep1 : eLpNorm (((s⁻¹ : ℝ) : ℂ) • fun x : Space d => F (s • x)) (ENNReal.ofReal p₁) volume ≤
      ENNReal.ofReal (s⁻¹ * s ^ (-(d : ℝ) / p₁)) * eLpNorm F (ENNReal.ofReal p₁) volume := by
    refine eLpNorm_const_smul_le.trans ?_
    rw [eLpNorm_comp_smul_space d hs hp₁0 F hF_sm, ← mul_assoc,
      ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hs.le),
      ← ENNReal.ofReal_mul (inv_nonneg.mpr hs.le)]
  -- Bound the weighted `H` integral in terms of `eLpNorm h p₁`
  have hstep2 : (∫⁻ r in Ici (1 : ℝ),
      ENNReal.ofReal (r ^ (d - 1)) *
        ∫⁻ y : Space d, (ENNReal.ofReal ‖H (y, r)‖) ^ p₁) ^ (1 / p₁) ≤
      ENNReal.ofReal (Cscale * s ^ (-sDecay d + (2 * (d : ℝ)) / p₁)) *
        eLpNorm h (ENNReal.ofReal p₁) (volume.prod volume) := by
    have hinner_bd : ∀ r : ℝ, 1 ≤ r →
        ENNReal.ofReal (r ^ (d - 1)) *
          ∫⁻ y : Space d, (ENNReal.ofReal ‖H (y, r)‖) ^ p₁ ≤
        ENNReal.ofReal (((201 / 100 : ℝ) * s) ^ (d - 1) * ((99 / 100 : ℝ) * s) ^ (-sDecay d * p₁) * s ^ d) *
          ∫⁻ y : Space d, ‖h (y, s⁻¹ * r)‖ₑ ^ p₁ := by
      intro r hr1
      by_cases hmem : s⁻¹ * r ∈ Icc (99 / 100 : ℝ) (201 / 100)
      · have hr_lo : (99 / 100 : ℝ) * s ≤ r := by
          have := mul_le_mul_of_nonneg_left hmem.1 hs.le
          rw [mul_inv_cancel_left₀ hs.ne'] at this; linarith
        have hr_hi : r ≤ (201 / 100 : ℝ) * s := by
          have := mul_le_mul_of_nonneg_left hmem.2 hs.le
          rw [mul_inv_cancel_left₀ hs.ne'] at this; linarith
        have hch : ∫⁻ y : Space d, (ENNReal.ofReal ‖H (y, r)‖) ^ p₁ =
            ENNReal.ofReal (s ^ d * r ^ (-sDecay d * p₁)) *
              ∫⁻ y : Space d, ‖h (y, s⁻¹ * r)‖ₑ ^ p₁ := by
          have hmeas : Measurable fun y : Space d => ‖h (y, s⁻¹ * r)‖ₑ ^ p₁ :=
            ((hh_sm.comp_measurable (measurable_id.prodMk measurable_const)).measurable.eNorm).pow_const p₁
          have h1 := lintegral_comp_smul_space d (inv_pos.mpr hs) _ hmeas
          rw [inv_inv] at h1
          have heq : (fun y : Space d => (ENNReal.ofReal ‖H (y, r)‖) ^ p₁) =
              fun y => ENNReal.ofReal (r ^ (-sDecay d * p₁)) * ‖h (s⁻¹ • y, s⁻¹ * r)‖ₑ ^ p₁ := by
            funext y
            simp only [H, hr1, ↓reduceIte]
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
              ENNReal.ofReal_mul (by positivity),
              ENNReal.mul_rpow_of_nonneg _ _ hp₁0.le,
              ENNReal.ofReal_rpow_of_nonneg (by positivity) hp₁0.le,
              ← Real.rpow_mul (by linarith), ofReal_norm]
          have hm1 : Measurable fun y : Space d => ‖h (s⁻¹ • y, s⁻¹ * r)‖ₑ ^ p₁ :=
            hmeas.comp (continuous_const_smul s⁻¹).measurable
          rw [heq, lintegral_const_mul _ hm1, h1,
            ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), mul_comm (r ^ (-sDecay d * p₁))]
        rw [hch, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
        refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
        have h1 : r ^ (d - 1) ≤ ((201 / 100 : ℝ) * s) ^ (d - 1) :=
          pow_le_pow_left₀ (by linarith) hr_hi (d - 1)
        have h2 : r ^ (-sDecay d * p₁) ≤ ((99 / 100 : ℝ) * s) ^ (-sDecay d * p₁) := by
          refine Real.rpow_le_rpow_of_nonpos (by positivity) hr_lo ?_
          have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
          have hspos : (0 : ℝ) < sDecay d := by unfold sDecay; linarith
          nlinarith
        calc r ^ (d - 1) * (s ^ d * r ^ (-sDecay d * p₁))
            = r ^ (d - 1) * r ^ (-sDecay d * p₁) * s ^ d := by ring
          _ ≤ ((201 / 100 : ℝ) * s) ^ (d - 1) * ((99 / 100 : ℝ) * s) ^ (-sDecay d * p₁) * s ^ d := by
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul h1 h2 (by positivity) (by positivity)) (by positivity)
      · have hzero : ∀ y : Space d, H (y, r) = 0 := by
          intro y; simp only [H, hr1, ↓reduceIte]
          have hh0 : h (s⁻¹ • y, s⁻¹ * r) = 0 := by
            by_contra hne; exact hmem (hsupp _ _ hne).2
          rw [hh0, mul_zero]
        simp [hzero, ENNReal.zero_rpow_of_pos hp₁0]
    have hfull : ∫⁻ r in Ici (1 : ℝ),
        ENNReal.ofReal (r ^ (d - 1)) *
          ∫⁻ y : Space d, (ENNReal.ofReal ‖H (y, r)‖) ^ p₁ ≤
        ENNReal.ofReal (((201 / 100 : ℝ) * s) ^ (d - 1) *
            ((99 / 100 : ℝ) * s) ^ (-sDecay d * p₁) * s ^ d * s) *
          ∫⁻ z : Space d × ℝ, ‖h z‖ₑ ^ p₁ := by
      have hmeas_r : Measurable fun t : ℝ => ∫⁻ y : Space d, ‖h (y, t)‖ₑ ^ p₁ :=
        (hh_sm.measurable.eNorm.pow_const p₁).lintegral_prod_left'
      calc ∫⁻ r in Ici (1 : ℝ), ENNReal.ofReal (r ^ (d - 1)) *
              ∫⁻ y : Space d, (ENNReal.ofReal ‖H (y, r)‖) ^ p₁
          ≤ ∫⁻ r in Ici (1 : ℝ),
              ENNReal.ofReal (((201 / 100 : ℝ) * s) ^ (d - 1) *
                ((99 / 100 : ℝ) * s) ^ (-sDecay d * p₁) * s ^ d) *
              ∫⁻ y : Space d, ‖h (y, s⁻¹ * r)‖ₑ ^ p₁ :=
            setLIntegral_mono' measurableSet_Ici hinner_bd
        _ ≤ ∫⁻ r : ℝ,
              ENNReal.ofReal (((201 / 100 : ℝ) * s) ^ (d - 1) *
                ((99 / 100 : ℝ) * s) ^ (-sDecay d * p₁) * s ^ d) *
              ∫⁻ y : Space d, ‖h (y, s⁻¹ * r)‖ₑ ^ p₁ :=
            setLIntegral_le_lintegral _ _
        _ = ENNReal.ofReal (((201 / 100 : ℝ) * s) ^ (d - 1) *
              ((99 / 100 : ℝ) * s) ^ (-sDecay d * p₁) * s ^ d) *
              (ENNReal.ofReal s * ∫⁻ t : ℝ, ∫⁻ y : Space d, ‖h (y, t)‖ₑ ^ p₁) := by
            have hmr : Measurable (fun r : ℝ => ∫⁻ y : Space d, ‖h (y, s⁻¹ * r)‖ₑ ^ p₁) :=
              hmeas_r.comp (continuous_const.mul continuous_id : Continuous (fun r : ℝ => s⁻¹ * r)).measurable
            rw [lintegral_const_mul _ hmr,
              lintegral_comp_mul_real (inv_pos.mpr hs) _ hmeas_r, inv_inv]
        _ = ENNReal.ofReal (((201 / 100 : ℝ) * s) ^ (d - 1) *
              ((99 / 100 : ℝ) * s) ^ (-sDecay d * p₁) * s ^ d * s) *
              ∫⁻ z : Space d × ℝ, ‖h z‖ₑ ^ p₁ ∂(volume.prod volume) := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
              ← lintegral_prod_symm _ (hh_sm.measurable.eNorm.pow_const p₁).aemeasurable]
    have hne : ENNReal.ofReal p₁ ≠ 0 := (ENNReal.ofReal_pos.mpr hp₁0).ne'
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hne ENNReal.ofReal_ne_top hh_sm.aestronglyMeasurable,
      ENNReal.toReal_ofReal hp₁0.le]
    refine (ENNReal.rpow_le_rpow hfull (one_div_pos.mpr hp₁0).le).trans (le_of_eq ?_)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.mpr hp₁0).le,
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (one_div_pos.mpr hp₁0).le]
    congr 2
    rw [hCscale]
    have hd1 : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
    have h_eq : (((201 / 100 : ℝ) * s) ^ (d - 1) *
          ((99 / 100 : ℝ) * s) ^ (-sDecay d * p₁) * s ^ d * s) =
        ((201 / 100 : ℝ) ^ ((d : ℝ) - 1) * (99 / 100 : ℝ) ^ (-sDecay d * p₁)) *
          s ^ (-sDecay d * p₁ + 2 * (d : ℝ)) := by
      rw [mul_pow, Real.mul_rpow (by norm_num) hs.le,
        ← Real.rpow_natCast (201 / 100 : ℝ), ← Real.rpow_natCast s (d - 1),
        ← Real.rpow_natCast s d, hd1]
      have hs1 : s = s ^ (1 : ℝ) := (Real.rpow_one s).symm
      conv_lhs => rhs; rw [hs1]
      have hsp : s ^ ((d : ℝ) - 1) * s ^ (-sDecay d * p₁) * s ^ (d : ℝ) * s ^ (1 : ℝ) =
          s ^ (-sDecay d * p₁ + 2 * (d : ℝ)) := by
        rw [← Real.rpow_add hs, ← Real.rpow_add hs, ← Real.rpow_add hs]; congr 1; ring
      calc (201 / 100 : ℝ) ^ ((d : ℝ) - 1) * s ^ ((d : ℝ) - 1) *
            ((99 / 100 : ℝ) ^ (-sDecay d * p₁) * s ^ (-sDecay d * p₁)) * s ^ (d : ℝ) * s ^ (1 : ℝ)
          = (201 / 100 : ℝ) ^ ((d : ℝ) - 1) * (99 / 100 : ℝ) ^ (-sDecay d * p₁) *
              (s ^ ((d : ℝ) - 1) * s ^ (-sDecay d * p₁) * s ^ (d : ℝ) * s ^ (1 : ℝ)) := by ring
        _ = _ := by rw [hsp]
    rw [h_eq, Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num), ← Real.rpow_mul hs.le]
    have hex1 : (-sDecay d * p₁) * (1 / p₁) = -sDecay d := by field_simp [hp₁0.ne']
    have hex2 : ((d : ℝ) - 1) * (1 / p₁) = ((d : ℝ) - 1) / p₁ := by ring
    have hex3 : (-sDecay d * p₁ + 2 * (d : ℝ)) * (1 / p₁) = -sDecay d + 2 * (d : ℝ) / p₁ := by
      field_simp [hp₁0.ne']
    rw [hex1, hex2, hex3]; ring
  -- Combine `hstep1`, `hCont_applied`, `hstep2` and verify exact exponent `sPlus d (conjExponent p₁)`
  refine hstep1.trans ((mul_le_mul' le_rfl (hCont_applied.trans (mul_le_mul' le_rfl hstep2))).trans (le_of_eq ?_))
  rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  have hconj : 1 / p₁ + 1 / Real.conjExponent p₁ = 1 := by
    unfold Real.conjExponent
    have hp1sub : p₁ - 1 ≠ 0 := (sub_pos.mpr hp₁1).ne'
    field_simp [hp₁0.ne', hp1sub]; ring
  have hexp_eq : -1 + -(d : ℝ) / p₁ + (-sDecay d + 2 * (d : ℝ) / p₁) = sPlus d (Real.conjExponent p₁) := by
    unfold sPlus sDecay
    have hq1 : (d : ℝ) / Real.conjExponent p₁ = (d : ℝ) - (d : ℝ) / p₁ := by
      have hmul := congrArg (fun x => (d : ℝ) * x) hconj
      ring_nf at hmul ⊢; linarith
    rw [hq1]; ring
  have hs_rpow : s⁻¹ * s ^ (-(d : ℝ) / p₁) * s ^ (-sDecay d + 2 * (d : ℝ) / p₁) =
      (2 : ℝ) ^ ((k : ℝ) * sPlus d (Real.conjExponent p₁)) := by
    have hinv : s⁻¹ = s ^ (-1 : ℝ) := (Real.rpow_neg_one s).symm
    rw [hinv, ← Real.rpow_add hs, ← Real.rpow_add hs, hexp_eq]
    dsimp only [s]
    rw [← Real.rpow_intCast, ← Real.rpow_mul (by norm_num)]; simp
  calc s⁻¹ * s ^ (-(d : ℝ) / p₁) * C0 * (Cscale * s ^ (-sDecay d + 2 * (d : ℝ) / p₁))
      = C0 * Cscale * (s⁻¹ * s ^ (-(d : ℝ) / p₁) * s ^ (-sDecay d + 2 * (d : ℝ) / p₁)) := by ring
    _ = C0 * Cscale * (2 : ℝ) ^ ((k : ℝ) * sPlus d (Real.conjExponent p₁)) := by rw [hs_rpow]

/-! ### Rapid kernel decay and spherical shell tail `L¹` bound for `tildeWaveKernel` -/

private lemma volume_ball_space (d : ℕ) (hd : 1 ≤ d) {r : ℝ} (hr : 0 ≤ r) :
    volume (Metric.ball (0 : Space d) r) =
      ENNReal.ofReal ((Real.sqrt Real.pi ^ d / Real.Gamma ((d : ℝ) / 2 + 1)) * r ^ d) := by
  rcases hr.eq_or_lt with rfl | hr_pos
  · simp [zero_pow (by omega : d ≠ 0)]
  · haveI : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
    rw [EuclideanSpace.volume_ball]
    simp only [Fintype.card_fin]
    rw [← ENNReal.ofReal_pow hr, ← ENNReal.ofReal_mul (pow_nonneg hr d), mul_comm (r ^ d)]

private lemma pow_sub_pow_le_mul_sub {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (d : ℕ) :
    b ^ d - a ^ d ≤ (d : ℝ) * b ^ (d - 1) * (b - a) := by
  induction d with
  | zero => simp
  | succ n ih =>
    cases n with
    | zero => simp
    | succ m =>
      have h1 : b ^ (m + 2) - a ^ (m + 2) =
          b * (b ^ (m + 1) - a ^ (m + 1)) + a ^ (m + 1) * (b - a) := by ring
      rw [h1]
      have h2 : b * (b ^ (m + 1) - a ^ (m + 1)) ≤ b * (((m + 1 : ℕ) : ℝ) * b ^ m * (b - a)) :=
        mul_le_mul_of_nonneg_left ih (by linarith)
      have h3 : a ^ (m + 1) * (b - a) ≤ b ^ (m + 1) * (b - a) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha hab (m + 1)) (by linarith)
      have h4 : b * (((m + 1 : ℕ) : ℝ) * b ^ m * (b - a)) + b ^ (m + 1) * (b - a) =
          (((m + 2 : ℕ) : ℝ) * b ^ (m + 1) * (b - a)) := by push_cast; ring
      simp only [Nat.add_sub_cancel]
      linarith

private lemma volume_norm_Icc_le (d : ℕ) (hd : 1 ≤ d) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    volume {z : Space d | a ≤ ‖z‖ ∧ ‖z‖ ≤ b} ≤
      ENNReal.ofReal ((d : ℝ) * (Real.sqrt Real.pi ^ d / Real.Gamma ((d : ℝ) / 2 + 1)) *
        b ^ (d - 1) * (b - a)) := by
  set c_d : ℝ := Real.sqrt Real.pi ^ d / Real.Gamma ((d : ℝ) / 2 + 1) with hc_d
  have hc_pos : 0 < c_d := div_pos (pow_pos (Real.sqrt_pos.mpr Real.pi_pos) d)
    (Real.Gamma_pos_of_pos (by positivity))
  -- For every `ε > 0`, `{a ≤ ‖z‖ ≤ b} ⊆ ball 0 (b + ε) \ ball 0 a`
  have hε : ∀ ε : ℝ, 0 < ε →
      volume {z : Space d | a ≤ ‖z‖ ∧ ‖z‖ ≤ b} ≤
        ENNReal.ofReal (c_d * ((b + ε) ^ d - a ^ d)) := by
    intro ε hε_pos
    have hsub : {z : Space d | a ≤ ‖z‖ ∧ ‖z‖ ≤ b} ⊆
        Metric.ball (0 : Space d) (b + ε) \ Metric.ball (0 : Space d) a := by
      intro z hz
      simp only [Set.mem_diff, Metric.mem_ball, dist_zero_right, not_lt]
      exact ⟨by linarith [hz.2], hz.1⟩
    have hba : Metric.ball (0 : Space d) a ⊆ Metric.ball (0 : Space d) (b + ε) :=
      Metric.ball_subset_ball (by linarith)
    refine (measure_mono hsub).trans ?_
    rw [measure_diff hba Metric.isOpen_ball.nullMeasurableSet
      (by rw [volume_ball_space d hd ha]; exact ENNReal.ofReal_ne_top),
      volume_ball_space d hd (by linarith), volume_ball_space d hd ha,
      ← ENNReal.ofReal_sub _ (by positivity)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq (by ring))
  have hlim : volume {z : Space d | a ≤ ‖z‖ ∧ ‖z‖ ≤ b} ≤ ENNReal.ofReal (c_d * (b ^ d - a ^ d)) := by
    have htend : Filter.Tendsto (fun n : ℕ => ENNReal.ofReal (c_d * ((b + 1 / ((n : ℝ) + 1)) ^ d - a ^ d)))
        Filter.atTop (nhds (ENNReal.ofReal (c_d * (b ^ d - a ^ d)))) := by
      refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
      have h0 : Filter.Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) Filter.atTop (nhds 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have h1 : Filter.Tendsto (fun n : ℕ => b + 1 / ((n : ℝ) + 1)) Filter.atTop (nhds (b + 0)) :=
        tendsto_const_nhds.add h0
      rw [add_zero] at h1
      exact ((h1.pow d).sub tendsto_const_nhds).const_mul c_d
    exact ge_of_tendsto htend (Filter.Eventually.of_forall fun n => hε _ (by positivity))
  refine hlim.trans (ENNReal.ofReal_le_ofReal ?_)
  have := mul_le_mul_of_nonneg_left (pow_sub_pow_le_mul_sub ha hab d) hc_pos.le
  linarith

private lemma volume_sphericalShell_le (d : ℕ) (hd : 1 ≤ d) (x0 : Space d) {t r : ℝ}
    (ht : 0 ≤ t) (hr : 0 ≤ r) :
    volume {x : Space d | |‖x - x0‖ - t| ≤ r} ≤
      ENNReal.ofReal (2 * (d : ℝ) * (Real.sqrt Real.pi ^ d / Real.Gamma ((d : ℝ) / 2 + 1)) *
        (t + r) ^ (d - 1) * r) := by
  have hshift : volume {x : Space d | |‖x - x0‖ - t| ≤ r} =
      volume {z : Space d | |‖z‖ - t| ≤ r} := by
    have heq : {x : Space d | |‖x - x0‖ - t| ≤ r} = (fun x => x + (-x0)) ⁻¹' {z : Space d | |‖z‖ - t| ≤ r} := by
      ext x; simp [sub_eq_add_neg]
    rw [heq, measure_preimage_add_right]
  rw [hshift]
  have hsub : {z : Space d | |‖z‖ - t| ≤ r} ⊆ {z : Space d | max 0 (t - r) ≤ ‖z‖ ∧ ‖z‖ ≤ t + r} := by
    intro z hz
    rw [Set.mem_setOf_eq, abs_le] at hz
    exact ⟨max_le (norm_nonneg z) (by linarith [hz.1]), by linarith [hz.2]⟩
  refine (measure_mono hsub).trans ((volume_norm_Icc_le d hd (le_max_left 0 _)
    (max_le (by linarith) (by linarith))).trans (ENNReal.ofReal_le_ofReal ?_))
  have hdiff : t + r - max 0 (t - r) ≤ 2 * r := by
    have : t - r ≤ max 0 (t - r) := le_max_right _ _
    linarith
  have hc : 0 ≤ (d : ℝ) * (Real.sqrt Real.pi ^ d / Real.Gamma ((d : ℝ) / 2 + 1)) * (t + r) ^ (d - 1) := by
    have := Real.Gamma_pos_of_pos (by positivity : (0 : ℝ) < (d : ℝ) / 2 + 1)
    positivity
  calc (d : ℝ) * (Real.sqrt Real.pi ^ d / Real.Gamma ((d : ℝ) / 2 + 1)) * (t + r) ^ (d - 1) *
        (t + r - max 0 (t - r))
      ≤ (d : ℝ) * (Real.sqrt Real.pi ^ d / Real.Gamma ((d : ℝ) / 2 + 1)) * (t + r) ^ (d - 1) * (2 * r) :=
        mul_le_mul_of_nonneg_left hdiff hc
    _ = 2 * (d : ℝ) * (Real.sqrt Real.pi ^ d / Real.Gamma ((d : ℝ) / 2 + 1)) * (t + r) ^ (d - 1) * r := by ring

/-- Pointwise rapid decay of `tildeWaveKernel part k z t` from `StationaryPhase.lem_2_2_FP_asymp`. -/
private lemma tildeWaveKernel_decay (d : ℕ) (hd : 3 ≤ d) (part : RadialDyadicPartition d) (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (k : ℕ), 1 ≤ k → ∀ (t : ℝ), t ∈ Icc (99 / 100 : ℝ) (201 / 100) →
      ∀ z : Space d,
        ‖tildeWaveKernel part k z t‖ ≤
          C * ((2 : ℝ) ^ (k : ℤ)) ^ (((d : ℝ) + 1) / 2) *
            (1 + (2 : ℝ) ^ (k : ℤ) * |‖z‖ - t|) ^ (-(N : ℝ)) := by
  obtain ⟨hχ_sm, hχ_cpt, hχ_supp⟩ := annulusChi_props d hd part
  have hFP := (lem_2_2_FP_asymp d hd (lem_2_1_sigma_expansion d hd)
    (annulusChi d hd part) hχ_sm hχ_cpt hχ_supp).1 N
  obtain ⟨C0, hC0_pos, hbd⟩ := hFP
  refine ⟨C0 * (99 / 100 : ℝ) ^ (-sDecay d), by positivity, fun k hk t ht z => ?_⟩
  let s : ℝ := (2 : ℝ) ^ (k : ℤ)
  have hs : 0 < s := by positivity
  have hs2 : 2 ≤ s := by
    have : (2 : ℝ) ^ (1 : ℤ) ≤ (2 : ℝ) ^ (k : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    simpa [s] using this
  have ht_pos : 0 < t := by linarith [ht.1]
  have hst1 : 1 ≤ s * t := by nlinarith [ht.1]
  rw [tildeWaveKernel_eq_halfWaveAtom d hd part k ht_pos z, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]
  have h1 := hbd (0, s * t) hst1 (s • z)
  have hdist : |‖s • z - 0‖ - s * t| = s * |‖z‖ - t| := by
    rw [sub_zero, norm_smul, Real.norm_of_nonneg hs.le, ← mul_sub, abs_mul,
      abs_of_pos hs]
  rw [hdist] at h1
  have hst_pow : (s * t) ^ (-sDecay d) ≤ (99 / 100 : ℝ) ^ (-sDecay d) * s ^ (-sDecay d) := by
    rw [Real.mul_rpow hs.le ht_pos.le, mul_comm (s ^ (-sDecay d))]
    refine mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos (by norm_num) ht.1 ?_) (by positivity)
    have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    unfold sDecay; linarith
  have hs_pow : s ^ d * s ^ (-sDecay d) = s ^ (((d : ℝ) + 1) / 2) := by
    rw [← Real.rpow_natCast s d, ← Real.rpow_add hs]; congr 1; unfold sDecay; ring
  calc s ^ d * (s * t) ^ (-sDecay d) * ‖halfWaveAtom (annulusChi d hd part) (0, s * t) (s • z)‖
      ≤ s ^ d * ((99 / 100 : ℝ) ^ (-sDecay d) * s ^ (-sDecay d)) *
          (C0 * (1 + s * |‖z‖ - t|) ^ (-(N : ℝ))) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hst_pow (by positivity)) h1 (norm_nonneg _) (by positivity)
    _ = C0 * (99 / 100 : ℝ) ^ (-sDecay d) * (s ^ d * s ^ (-sDecay d)) *
          (1 + s * |‖z‖ - t|) ^ (-(N : ℝ)) := by ring
    _ = C0 * (99 / 100 : ℝ) ^ (-sDecay d) * s ^ (((d : ℝ) + 1) / 2) *
          (1 + s * |‖z‖ - t|) ^ (-(N : ℝ)) := by rw [hs_pow]

/-- Tail `L¹` integral bound for `tildeWaveKernel` outside `{|‖z‖ - t| < R}` when `2^k R ≥ 1`. -/
private lemma lintegral_tildeWaveKernel_tail_le (d : ℕ) (hd : 3 ≤ d) (part : RadialDyadicPartition d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (k : ℕ), 1 ≤ k → ∀ (t : ℝ), t ∈ Icc (99 / 100 : ℝ) (201 / 100) →
      ∀ (R : ℝ), 1 ≤ (2 : ℝ) ^ (k : ℤ) * R →
        ∫⁻ z in {z : Space d | R ≤ |‖z‖ - t|}, ‖tildeWaveKernel part k z t‖ₑ ≤
          ENNReal.ofReal (C * ((2 : ℝ) ^ (k : ℤ)) ^ (((d : ℝ) - 1) / 2) *
            ((2 : ℝ) ^ (k : ℤ) * R) ^ (-((d : ℝ) + 2))) := by
  obtain ⟨C0, hC0_pos, hdec⟩ := tildeWaveKernel_decay d hd part (2 * d + 2)
  set c_sph : ℝ := 2 * (d : ℝ) * (Real.sqrt Real.pi ^ d / Real.Gamma ((d : ℝ) / 2 + 1)) with hc_sph
  have hc_sph_pos : 0 < c_sph := by
    have := Real.Gamma_pos_of_pos (by positivity : (0 : ℝ) < (d : ℝ) / 2 + 1)
    positivity
  set C : ℝ := C0 * c_sph * (3 : ℝ) ^ (d - 1) * 8 * 2 with hC
  refine ⟨C, by positivity, fun k hk t ht R hR => ?_⟩
  let s : ℝ := (2 : ℝ) ^ (k : ℤ)
  have hs : 0 < s := by positivity
  have hs2 : 2 ≤ s := by
    have : (2 : ℝ) ^ (1 : ℤ) ≤ (2 : ℝ) ^ (k : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    simpa [s] using this
  have hR_pos : 0 < R := by nlinarith
  have ht_pos : 0 < t := by linarith [ht.1]
  have hcov : {z : Space d | R ≤ |‖z‖ - t|} ⊆
      ⋃ j : ℕ, {z : Space d | (2 : ℝ) ^ j * R ≤ |‖z‖ - t| ∧ |‖z‖ - t| ≤ (2 : ℝ) ^ (j + 1) * R} := by
    intro z hz
    rw [Set.mem_setOf_eq] at hz
    have hratio : 1 ≤ |‖z‖ - t| / R := (one_le_div hR_pos).mpr hz
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    let L : ℝ := Real.log (|‖z‖ - t| / R) / Real.log 2
    let j : ℕ := Nat.floor L
    refine Set.mem_iUnion.mpr ⟨j, ?_, ?_⟩
    · have hlog_nn : 0 ≤ L := div_nonneg (Real.log_nonneg hratio) hlog2.le
      have h1 : (j : ℝ) ≤ L := Nat.floor_le hlog_nn
      have h2 : (2 : ℝ) ^ j ≤ |‖z‖ - t| / R := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
        have hmul : Real.log 2 * (j : ℝ) ≤ Real.log (|‖z‖ - t| / R) := by
          have := mul_le_mul_of_nonneg_left h1 hlog2.le
          rwa [mul_div_cancel₀ _ hlog2.ne'] at this
        calc Real.exp (Real.log 2 * (j : ℝ))
            ≤ Real.exp (Real.log (|‖z‖ - t| / R)) := Real.exp_le_exp.mpr hmul
          _ = |‖z‖ - t| / R := Real.exp_log (by positivity)
      exact (le_div_iff₀ hR_pos).mp h2
    · have h1 : L < (j : ℝ) + 1 := Nat.lt_floor_add_one L
      have h2 : |‖z‖ - t| / R ≤ (2 : ℝ) ^ (j + 1) := by
        rw [← Real.rpow_natCast, Nat.cast_add, Nat.cast_one,
          Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
        have hmul : Real.log (|‖z‖ - t| / R) ≤ Real.log 2 * ((j : ℝ) + 1) := by
          have := mul_le_mul_of_nonneg_left h1.le hlog2.le
          rwa [mul_div_cancel₀ _ hlog2.ne'] at this
        calc |‖z‖ - t| / R
            = Real.exp (Real.log (|‖z‖ - t| / R)) := (Real.exp_log (by positivity)).symm
          _ ≤ Real.exp (Real.log 2 * ((j : ℝ) + 1)) := Real.exp_le_exp.mpr hmul
      exact (div_le_iff₀ hR_pos).mp h2
  refine (lintegral_mono_set hcov).trans ((lintegral_iUnion_le _ _).trans ?_)
  have hterm : ∀ j : ℕ,
      ∫⁻ z in {z : Space d | (2 : ℝ) ^ j * R ≤ |‖z‖ - t| ∧ |‖z‖ - t| ≤ (2 : ℝ) ^ (j + 1) * R},
        ‖tildeWaveKernel part k z t‖ₑ ≤
      ENNReal.ofReal (C0 * c_sph * (3 : ℝ) ^ (d - 1) * 8 * s ^ (((d : ℝ) - 1) / 2) *
        (s * R) ^ (-((d : ℝ) + 2)) * (1 / 2 : ℝ) ^ j) := by
    intro j
    let rj : ℝ := (2 : ℝ) ^ j * R
    have hrj_pos : 0 < rj := by positivity
    have hsrj_ge1 : 1 ≤ s * rj := by
      have h2j : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
      calc (1 : ℝ) ≤ s * R := hR
        _ = 1 * (s * R) := (one_mul _).symm
        _ ≤ (2 : ℝ) ^ j * (s * R) := mul_le_mul_of_nonneg_right h2j (by positivity)
        _ = s * rj := by dsimp only [rj]; ring
    have hpt : ∀ z ∈ {z : Space d | rj ≤ |‖z‖ - t| ∧ |‖z‖ - t| ≤ 2 * rj},
        ‖tildeWaveKernel part k z t‖ₑ ≤
          ENNReal.ofReal (C0 * s ^ (((d : ℝ) + 1) / 2) * (1 + s * rj) ^ (-(((2 * d + 2 : ℕ) : ℝ)))) := by
      intro z hz
      rw [← ofReal_norm]
      refine ENNReal.ofReal_le_ofReal ((hdec k hk t ht z).trans ?_)
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith [hz.1]) (neg_nonpos.mpr (by positivity))
    have hset_eq : {z : Space d | (2 : ℝ) ^ j * R ≤ |‖z‖ - t| ∧ |‖z‖ - t| ≤ (2 : ℝ) ^ (j + 1) * R} =
        {z : Space d | rj ≤ |‖z‖ - t| ∧ |‖z‖ - t| ≤ 2 * rj} := by
      ext z; dsimp only [rj]; rw [pow_succ', mul_assoc]
    rw [hset_eq]
    have hvol : volume {z : Space d | rj ≤ |‖z‖ - t| ∧ |‖z‖ - t| ≤ 2 * rj} ≤
        ENNReal.ofReal (c_sph * (t + 2 * rj) ^ (d - 1) * (2 * rj)) := by
      have hsub : {z : Space d | rj ≤ |‖z‖ - t| ∧ |‖z‖ - t| ≤ 2 * rj} ⊆
          {z : Space d | |‖z - 0‖ - t| ≤ 2 * rj} := fun z hz => by simpa using hz.2
      exact (measure_mono hsub).trans (volume_sphericalShell_le d (by omega) 0 ht_pos.le (by positivity))
    have hmeas_shell : MeasurableSet {z : Space d | rj ≤ |‖z‖ - t| ∧ |‖z‖ - t| ≤ 2 * rj} := by
      have hc : Continuous (fun z : Space d => |‖z‖ - t|) := (continuous_norm.sub continuous_const).abs
      exact (measurableSet_le measurable_const hc.measurable).inter
        (measurableSet_le hc.measurable measurable_const)
    calc ∫⁻ z in {z : Space d | rj ≤ |‖z‖ - t| ∧ |‖z‖ - t| ≤ 2 * rj}, ‖tildeWaveKernel part k z t‖ₑ
        ≤ ∫⁻ _z in {z : Space d | rj ≤ |‖z‖ - t| ∧ |‖z‖ - t| ≤ 2 * rj},
            ENNReal.ofReal (C0 * s ^ (((d : ℝ) + 1) / 2) * (1 + s * rj) ^ (-(((2 * d + 2 : ℕ) : ℝ)))) :=
          setLIntegral_mono' hmeas_shell hpt
      _ = ENNReal.ofReal (C0 * s ^ (((d : ℝ) + 1) / 2) * (1 + s * rj) ^ (-(((2 * d + 2 : ℕ) : ℝ)))) *
            volume {z : Space d | rj ≤ |‖z‖ - t| ∧ |‖z‖ - t| ≤ 2 * rj} := by
          rw [setLIntegral_const]
      _ ≤ ENNReal.ofReal (C0 * s ^ (((d : ℝ) + 1) / 2) * (1 + s * rj) ^ (-(((2 * d + 2 : ℕ) : ℝ)))) *
            ENNReal.ofReal (c_sph * (t + 2 * rj) ^ (d - 1) * (2 * rj)) :=
          mul_le_mul' le_rfl hvol
      _ = ENNReal.ofReal (C0 * s ^ (((d : ℝ) + 1) / 2) * (1 + s * rj) ^ (-(((2 * d + 2 : ℕ) : ℝ))) *
            (c_sph * (t + 2 * rj) ^ (d - 1) * (2 * rj))) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
      _ ≤ ENNReal.ofReal (C0 * c_sph * (3 : ℝ) ^ (d - 1) * 8 * s ^ (((d : ℝ) - 1) / 2) *
            (s * R) ^ (-((d : ℝ) + 2)) * (1 / 2 : ℝ) ^ j) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have ht3 : t + 2 * rj ≤ 3 * (1 + s * rj) := by nlinarith [ht.2]
          have hpow_tr : (t + 2 * rj) ^ (d - 1) ≤ (3 : ℝ) ^ (d - 1) * (1 + s * rj) ^ ((d : ℝ) - 1) := by
            calc (t + 2 * rj) ^ (d - 1)
                ≤ (3 * (1 + s * rj)) ^ (d - 1) := pow_le_pow_left₀ (by positivity) ht3 (d - 1)
              _ = (3 : ℝ) ^ (d - 1) * (1 + s * rj) ^ (d - 1) := mul_pow _ _ _
              _ = (3 : ℝ) ^ (d - 1) * (1 + s * rj) ^ ((d : ℝ) - 1) := by
                  rw [← Real.rpow_natCast (1 + s * rj) (d - 1), Nat.cast_sub (by omega), Nat.cast_one]
          have h2rj : 2 * rj ≤ 2 * s⁻¹ * (1 + s * rj) := by
            have : s⁻¹ * (s * rj) = rj := inv_mul_cancel_left₀ hs.ne' rj
            nlinarith [inv_pos.mpr hs]
          have h1srj : (1 + s * rj) ^ (-(((2 * d + 2 : ℕ) : ℝ))) * (1 + s * rj) ^ ((d : ℝ) - 1) *
              (1 + s * rj) = (1 + s * rj) ^ (-((d : ℝ) + 2)) := by
            have h1 : (1 + s * rj) = (1 + s * rj) ^ (1 : ℝ) := (Real.rpow_one _).symm
            conv_lhs => rhs; rw [h1]
            rw [← Real.rpow_add (by positivity), ← Real.rpow_add (by positivity)]
            congr 1; push_cast; ring
          have hdecay : (1 + s * rj) ^ (-((d : ℝ) + 2)) ≤ (s * R) ^ (-((d : ℝ) + 2)) * (1 / 2 : ℝ) ^ j := by
            have hle : (2 : ℝ) ^ j * (s * R) ≤ 1 + s * rj := by dsimp only [rj]; linarith
            calc (1 + s * rj) ^ (-((d : ℝ) + 2))
                ≤ ((2 : ℝ) ^ j * (s * R)) ^ (-((d : ℝ) + 2)) :=
                  Real.rpow_le_rpow_of_nonpos (by positivity) hle (neg_nonpos.mpr (by positivity))
              _ = ((2 : ℝ) ^ j) ^ (-((d : ℝ) + 2)) * (s * R) ^ (-((d : ℝ) + 2)) :=
                  Real.mul_rpow (by positivity) (by positivity)
              _ ≤ (1 / 2 : ℝ) ^ j * (s * R) ^ (-((d : ℝ) + 2)) := by
                  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                  rw [← Real.rpow_natCast (2 : ℝ) j, ← Real.rpow_mul (by norm_num)]
                  have hhalf : (1 / 2 : ℝ) ^ j = (2 : ℝ) ^ (-(j : ℝ)) := by
                    rw [one_div, inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg (by norm_num)]
                  rw [hhalf]
                  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
              _ = (s * R) ^ (-((d : ℝ) + 2)) * (1 / 2 : ℝ) ^ j := mul_comm _ _
          have hs_red : s ^ (((d : ℝ) + 1) / 2) * s⁻¹ = s ^ (((d : ℝ) - 1) / 2) := by
            rw [← Real.rpow_neg_one s, ← Real.rpow_add hs]; congr 1; ring
          calc C0 * s ^ (((d : ℝ) + 1) / 2) * (1 + s * rj) ^ (-(((2 * d + 2 : ℕ) : ℝ))) *
                (c_sph * (t + 2 * rj) ^ (d - 1) * (2 * rj))
              ≤ C0 * s ^ (((d : ℝ) + 1) / 2) * (1 + s * rj) ^ (-(((2 * d + 2 : ℕ) : ℝ))) *
                (c_sph * ((3 : ℝ) ^ (d - 1) * (1 + s * rj) ^ ((d : ℝ) - 1)) * (2 * s⁻¹ * (1 + s * rj))) := by
                  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                  exact mul_le_mul (mul_le_mul_of_nonneg_left hpow_tr hc_sph_pos.le) h2rj (by positivity) (by positivity)
            _ = C0 * c_sph * (3 : ℝ) ^ (d - 1) * 2 * (s ^ (((d : ℝ) + 1) / 2) * s⁻¹) *
                  ((1 + s * rj) ^ (-(((2 * d + 2 : ℕ) : ℝ))) * (1 + s * rj) ^ ((d : ℝ) - 1) * (1 + s * rj)) := by ring
            _ = C0 * c_sph * (3 : ℝ) ^ (d - 1) * 2 * s ^ (((d : ℝ) - 1) / 2) *
                  (1 + s * rj) ^ (-((d : ℝ) + 2)) := by rw [hs_red, h1srj]
            _ ≤ C0 * c_sph * (3 : ℝ) ^ (d - 1) * 8 * s ^ (((d : ℝ) - 1) / 2) *
                  ((s * R) ^ (-((d : ℝ) + 2)) * (1 / 2 : ℝ) ^ j) := by
                  have hle28 : C0 * c_sph * (3 : ℝ) ^ (d - 1) * 2 * s ^ (((d : ℝ) - 1) / 2) ≤
                      C0 * c_sph * (3 : ℝ) ^ (d - 1) * 8 * s ^ (((d : ℝ) - 1) / 2) := by
                    have : 0 ≤ C0 * c_sph * (3 : ℝ) ^ (d - 1) * s ^ (((d : ℝ) - 1) / 2) := by positivity
                    linarith
                  exact mul_le_mul hle28 hdecay (by positivity) (by positivity)
            _ = _ := by ring
  refine (tsum_le_tsum hterm).trans ?_
  have hsum_geom : ∑' j : ℕ, (1 / 2 : ℝ) ^ j = 2 := by
    rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
  have htsum : ∑' j : ℕ, ENNReal.ofReal (C0 * c_sph * (3 : ℝ) ^ (d - 1) * 8 *
        s ^ (((d : ℝ) - 1) / 2) * (s * R) ^ (-((d : ℝ) + 2)) * (1 / 2 : ℝ) ^ j) =
      ENNReal.ofReal (C * s ^ (((d : ℝ) - 1) / 2) * (s * R) ^ (-((d : ℝ) + 2))) := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity)
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _),
      tsum_mul_left, hsum_geom, hC]
    congr 1; ring
  exact le_of_eq htsum

/-! ### Temporal mollifier `φ`, adjusted multiplier `η̃`, space-time pieces `g_k`, and exact identity -/

private def tempBump : ContDiffBump (0 : ℝ) :=
  ⟨1 / 200, 1 / 101, by norm_num, by norm_num⟩

private def tempBumpEven (t : ℝ) : ℝ :=
  tempBump t + tempBump (-t)

private lemma tempBumpEven_smooth : ContDiff ℝ (∞ : WithTop ℕ∞) tempBumpEven :=
  tempBump.contDiff.add (tempBump.contDiff.comp contDiff_neg)

private lemma tempBumpEven_nonneg (t : ℝ) : 0 ≤ tempBumpEven t :=
  add_nonneg tempBump.nonneg tempBump.nonneg

private lemma tempBumpEven_even (t : ℝ) : tempBumpEven (-t) = tempBumpEven t := by
  unfold tempBumpEven; rw [neg_neg, add_comm]

private lemma tempBumpEven_eq_zero_of_abs (t : ℝ) (ht : (1 / 100 : ℝ) ≤ |t|) :
    tempBumpEven t = 0 := by
  have h1 : tempBump t = 0 := by
    apply tempBump.zero_of_le_dist
    rw [Real.dist_eq, sub_zero]
    have : tempBump.rOut = 1 / 101 := rfl
    linarith
  have h2 : tempBump (-t) = 0 := by
    apply tempBump.zero_of_le_dist
    rw [Real.dist_eq, sub_zero, abs_neg]
    have : tempBump.rOut = 1 / 101 := rfl
    linarith
  unfold tempBumpEven; rw [h1, h2, add_zero]

private lemma tempBumpEven_hasCompactSupport : HasCompactSupport tempBumpEven := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -(1 / 100 : ℝ)) (b := 1 / 100)) ?_
  intro t ht
  by_contra h
  refine Function.mem_support.mp ht (tempBumpEven_eq_zero_of_abs t ?_)
  rw [Set.mem_Icc] at h
  rcases le_or_gt (1 / 100 : ℝ) |t| with hle | hlt
  · exact hle
  · exfalso; apply h; rw [abs_lt] at hlt; exact ⟨hlt.1.le, hlt.2.le⟩

private lemma tempBumpEven_integral_pos : 0 < ∫ t : ℝ, tempBumpEven t := by
  have hint : Integrable tempBumpEven volume :=
    tempBumpEven_smooth.continuous.integrable_of_hasCompactSupport tempBumpEven_hasCompactSupport
  have hge : ∀ t : ℝ, (Icc (-(1 / 200 : ℝ)) (1 / 200)).indicator (fun _ => (1 : ℝ)) t ≤ tempBumpEven t := by
    intro t
    by_cases ht : t ∈ Icc (-(1 / 200 : ℝ)) (1 / 200)
    · rw [Set.indicator_of_mem ht]
      have h1 : tempBump t = 1 := by
        apply tempBump.one_of_mem_closedBall
        rw [Real.closedBall_eq_Icc, zero_sub, zero_add]
        exact ht
      have h2 : 0 ≤ tempBump (-t) := tempBump.nonneg
      unfold tempBumpEven; linarith
    · rw [Set.indicator_of_notMem ht]; exact tempBumpEven_nonneg t
  have hind : Integrable ((Icc (-(1 / 200 : ℝ)) (1 / 200)).indicator (fun _ => (1 : ℝ))) volume :=
    (integrableOn_const (hs := (isCompact_Icc (a := -(1 / 200 : ℝ)) (b := 1 / 200)).measure_lt_top.ne)).integrable_indicator
      measurableSet_Icc
  have hle := integral_mono hind hint hge
  rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, mul_one,
    Measure.real_def, Real.volume_Icc] at hle
  have hpos : (0 : ℝ) < (ENNReal.ofReal ((1 / 200 : ℝ) - -(1 / 200 : ℝ))).toReal := by
    rw [ENNReal.toReal_ofReal (by norm_num)]; norm_num
  linarith

/-- Smooth nonnegative even temporal mollifier `φ ∈ C_c^∞((-1/100, 1/100))` with `∫ φ = 1`. -/
private def tempMollifier (t : ℝ) : ℝ :=
  (∫ s : ℝ, tempBumpEven s)⁻¹ * tempBumpEven t

private lemma tempMollifier_smooth : ContDiff ℝ (∞ : WithTop ℕ∞) tempMollifier :=
  contDiff_const.mul tempBumpEven_smooth

private lemma tempMollifier_nonneg (t : ℝ) : 0 ≤ tempMollifier t :=
  mul_nonneg (inv_nonneg.mpr tempBumpEven_integral_pos.le) (tempBumpEven_nonneg t)

private lemma tempMollifier_even (t : ℝ) : tempMollifier (-t) = tempMollifier t := by
  unfold tempMollifier; rw [tempBumpEven_even]

private lemma tempMollifier_eq_zero_of_abs (t : ℝ) (ht : (1 / 100 : ℝ) ≤ |t|) :
    tempMollifier t = 0 := by
  unfold tempMollifier; rw [tempBumpEven_eq_zero_of_abs t ht, mul_zero]

private lemma tempMollifier_hasCompactSupport : HasCompactSupport tempMollifier :=
  tempBumpEven_hasCompactSupport.mul_left

private lemma tempMollifier_integrable : Integrable tempMollifier volume :=
  tempMollifier_smooth.continuous.integrable_of_hasCompactSupport tempMollifier_hasCompactSupport

private lemma tempMollifier_integral : ∫ t : ℝ, tempMollifier t = 1 := by
  unfold tempMollifier
  rw [integral_const_mul, inv_mul_cancel₀ tempBumpEven_integral_pos.ne']

/-- Real-valued Fourier transform `φ̂(τ) = ∫ φ(t) cos(2π τ t) dt` of the even mollifier `φ`. -/
private def tempMollifierHat (τ : ℝ) : ℝ :=
  ∫ t : ℝ, tempMollifier t * Real.cos (2 * Real.pi * τ * t)

private lemma tempMollifier_fourier_eq (τ : ℝ) :
    (∫ t : ℝ, (tempMollifier t : ℂ) * ePhase (-(t * τ))) = (tempMollifierHat τ : ℂ) := by
  have hint : Integrable (fun t : ℝ => (tempMollifier t : ℂ) * ePhase (-(t * τ))) volume := by
    refine tempMollifier_integrable.norm.mono' ?_ (Filter.Eventually.of_forall fun t => ?_)
    · exact (Complex.continuous_ofReal.comp tempMollifier_smooth.continuous).stronglyMeasurable.mul
        (continuous_ePhase.comp (by fun_prop)).stronglyMeasurable |>.aestronglyMeasurable
    · rw [norm_mul, Complex.norm_real, norm_ePhase, mul_one]
  have hneg : (∫ t : ℝ, (tempMollifier t : ℂ) * ePhase (t * τ)) =
      ∫ t : ℝ, (tempMollifier t : ℂ) * ePhase (-(t * τ)) := by
    have h1 := integral_neg_eq_self (fun t : ℝ => (tempMollifier t : ℂ) * ePhase (-(t * τ)))
    rw [← h1]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    dsimp only
    rw [tempMollifier_even]; ring_nf
  have hsum : (2 : ℂ) * (∫ t : ℝ, (tempMollifier t : ℂ) * ePhase (-(t * τ))) =
      ∫ t : ℝ, ((2 * (tempMollifier t * Real.cos (2 * Real.pi * τ * t)) : ℝ) : ℂ) := by
    have h2 : (2 : ℂ) * (∫ t : ℝ, (tempMollifier t : ℂ) * ePhase (-(t * τ))) =
        (∫ t : ℝ, (tempMollifier t : ℂ) * ePhase (-(t * τ))) +
        (∫ t : ℝ, (tempMollifier t : ℂ) * ePhase (t * τ)) := by
      rw [hneg]; ring
    rw [h2, ← integral_add hint (hint.comp_neg.congr (Filter.Eventually.of_forall fun t => by
      simp [tempMollifier_even, neg_mul]))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    have hcos : ePhase (-(t * τ)) + ePhase (t * τ) = ((2 * Real.cos (2 * Real.pi * τ * t) : ℝ) : ℂ) := by
      rw [ePhase_eq, ePhase_eq]
      have harg : (2 * Real.pi * -(t * τ) : ℝ) = -(2 * Real.pi * τ * t) := by ring
      have harg2 : (2 * Real.pi * (t * τ) : ℝ) = 2 * Real.pi * τ * t := by ring
      rw [harg, harg2]
      push_cast
      rw [Complex.cos]
      ring
    calc (tempMollifier t : ℂ) * ePhase (-(t * τ)) + (tempMollifier t : ℂ) * ePhase (t * τ)
        = (tempMollifier t : ℂ) * (ePhase (-(t * τ)) + ePhase (t * τ)) := by ring
      _ = (tempMollifier t : ℂ) * ((2 * Real.cos (2 * Real.pi * τ * t) : ℝ) : ℂ) := by rw [hcos]
      _ = ((2 * (tempMollifier t * Real.cos (2 * Real.pi * τ * t)) : ℝ) : ℂ) := by push_cast; ring
  have hint_real : Integrable (fun t : ℝ => 2 * (tempMollifier t * Real.cos (2 * Real.pi * τ * t))) volume := by
    refine (tempMollifier_integrable.const_mul 2).mono'
      (continuous_const.mul (tempMollifier_smooth.continuous.mul (Real.continuous_cos.comp (by fun_prop)))).stronglyMeasurable.aestronglyMeasurable
      (Filter.Eventually.of_forall fun t => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_nonneg (tempMollifier_nonneg t)]
    exact mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_right (tempMollifier_nonneg t) (Real.abs_cos_le_one _)) (by norm_num)
  have hreal : (∫ t : ℝ, ((2 * (tempMollifier t * Real.cos (2 * Real.pi * τ * t)) : ℝ) : ℂ)) =
      ((2 * tempMollifierHat τ : ℝ) : ℂ) := by
    have hcomm := Complex.ofRealCLM.integral_comp_comm hint_real
    change (∫ t : ℝ, Complex.ofRealCLM (2 * (tempMollifier t * Real.cos (2 * Real.pi * τ * t)))) = _
    rw [hcomm, integral_const_mul]; rfl
  rw [hreal] at hsum
  have hcancel : (2 : ℂ) ≠ 0 := by norm_num
  apply mul_left_cancel₀ hcancel
  rw [hsum]; push_cast; ring

private lemma tempMollifierHat_smooth : ContDiff ℝ (∞ : WithTop ℕ∞) tempMollifierHat := by
  let φ_sch : SchwartzMap ℝ ℂ :=
    (tempMollifier_hasCompactSupport.comp_left (g := Complex.ofRealCLM) rfl).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp tempMollifier_smooth)
  have hfourier_eq : ∀ τ : ℝ, ((FourierTransform.fourier φ_sch : SchwartzMap ℝ ℂ) τ).re = tempMollifierHat τ := by
    intro τ
    have h1 : (FourierTransform.fourier φ_sch : SchwartzMap ℝ ℂ) τ =
        FourierTransform.fourier (φ_sch : ℝ → ℂ) τ :=
      congrFun (SchwartzMap.fourier_coe φ_sch) τ
    rw [h1, Real.fourier_eq']
    have h2 : (∫ t : ℝ, Complex.exp (((-2 * Real.pi * inner ℝ t τ : ℝ) : ℂ) * Complex.I) • (φ_sch t)) =
        ∫ t : ℝ, (tempMollifier t : ℂ) * ePhase (-(t * τ)) := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
      have harg : (2 * Real.pi * -(t * τ) : ℝ) = -2 * Real.pi * inner ℝ t τ := by
        simp [RCLike.inner_apply]; ring
      dsimp only
      rw [smul_eq_mul, ePhase_eq, harg, mul_comm]; rfl
    rw [h2, tempMollifier_fourier_eq τ, Complex.ofReal_re]
  have hfn : tempMollifierHat = fun τ => Complex.reCLM ((FourierTransform.fourier φ_sch : SchwartzMap ℝ ℂ) τ) := by
    funext τ; exact (hfourier_eq τ).symm
  rw [hfn]
  exact Complex.reCLM.contDiff.comp ((FourierTransform.fourier φ_sch).smooth ⊤)

private lemma tempMollifierHat_ge_half {τ : ℝ} (hτ : |τ| ≤ 10) :
    (1 / 2 : ℝ) ≤ tempMollifierHat τ := by
  have hle : ∀ t : ℝ, (1 / 2 : ℝ) * tempMollifier t ≤ tempMollifier t * Real.cos (2 * Real.pi * τ * t) := by
    intro t
    by_cases ht : (1 / 100 : ℝ) ≤ |t|
    · rw [tempMollifier_eq_zero_of_abs t ht, mul_zero, zero_mul]
    · have ht_lt : |t| < 1 / 100 := not_le.mp ht
      have habs : |2 * Real.pi * τ * t| ≤ Real.pi / 3 := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
          abs_of_pos Real.pi_pos]
        have h1 : |τ| * |t| ≤ 10 * (1 / 100) :=
          mul_le_mul hτ ht_lt.le (abs_nonneg t) (by norm_num)
        nlinarith [Real.pi_pos]
      have hcos : (1 / 2 : ℝ) ≤ Real.cos (2 * Real.pi * τ * t) := by
        rw [← Real.cos_pi_div_three, ← Real.cos_abs (2 * Real.pi * τ * t)]
        exact Real.strictAntiOn_cos.antitoneOn
          ⟨abs_nonneg _, habs.trans (by linarith [Real.pi_pos])⟩
          ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ habs
      have hnn := tempMollifier_nonneg t
      nlinarith
  have hint1 : Integrable (fun t : ℝ => (1 / 2 : ℝ) * tempMollifier t) volume :=
    tempMollifier_integrable.const_mul _
  have hint2 : Integrable (fun t : ℝ => tempMollifier t * Real.cos (2 * Real.pi * τ * t)) volume := by
    refine tempMollifier_integrable.mono'
      (tempMollifier_smooth.continuous.mul (Real.continuous_cos.comp (by fun_prop))).stronglyMeasurable.aestronglyMeasurable
      (Filter.Eventually.of_forall fun t => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (tempMollifier_nonneg t)]
    exact mul_le_of_le_one_right (tempMollifier_nonneg t) (Real.abs_cos_le_one _)
  calc (1 / 2 : ℝ) = (1 / 2 : ℝ) * ∫ t : ℝ, tempMollifier t := by rw [tempMollifier_integral, mul_one]
    _ = ∫ t : ℝ, (1 / 2 : ℝ) * tempMollifier t := (integral_const_mul _ _).symm
    _ ≤ ∫ t : ℝ, tempMollifier t * Real.cos (2 * Real.pi * τ * t) := integral_mono hint1 hint2 hle

/-- Adjusted smooth radial annular symbol `η̃(ξ) = conj(η(ξ)) / φ̂(‖ξ‖)`. -/
private def etaTildeFn {d : ℕ} (part : RadialDyadicPartition d) (ξ : Space d) : ℂ :=
  starRingEnd ℂ (part.η ξ) / (tempMollifierHat ‖ξ‖ : ℂ)

private lemma etaTildeFn_props {d : ℕ} (part : RadialDyadicPartition d) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (etaTildeFn part) ∧
    HasCompactSupport (etaTildeFn part) := by
  have hsupp_sub : Function.support (etaTildeFn part) ⊆ Metric.closedBall (0 : Space d) 2 := by
    intro ξ hξ
    rw [mem_closedBall_zero_iff]
    by_contra h
    refine Function.mem_support.mp hξ ?_
    unfold etaTildeFn
    rw [eta_eq_zero_of_le_norm part (not_le.mp h).le, map_zero, zero_div]
  refine ⟨?_, HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 2) hsupp_sub⟩
  rw [contDiff_iff_contDiffAt]
  intro ξ
  by_cases hξ : ‖ξ‖ < 1 / 2
  · have hev : etaTildeFn part =ᶠ[nhds ξ] fun _ => 0 := by
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hξ] with y hy
      unfold etaTildeFn; rw [eta_eq_zero_of_norm_le part hy.le, map_zero, zero_div]
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · by_cases hξ2 : 2 < ‖ξ‖
    · have hev : etaTildeFn part =ᶠ[nhds ξ] fun _ => 0 := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hξ2] with y hy
        unfold etaTildeFn; rw [eta_eq_zero_of_le_norm part hy.le, map_zero, zero_div]
      exact contDiffAt_const.congr_of_eventuallyEq hev
    · have hne0 : ξ ≠ 0 := by
        intro h0; rw [h0, norm_zero] at hξ; linarith [not_lt.mp hξ]
      have hle10 : |‖ξ‖| ≤ 10 := by
        rw [abs_of_nonneg (norm_nonneg ξ)]; linarith [not_lt.mp hξ2]
      have hdenom_ne : tempMollifierHat ‖ξ‖ ≠ 0 := by
        linarith [tempMollifierHat_ge_half hle10]
      have hnum : ContDiffAt ℝ (∞ : WithTop ℕ∞) (fun y : Space d => starRingEnd ℂ (part.η y)) ξ :=
        (Complex.conjCLE.contDiff.comp part.smooth).contDiffAt
      have hden_inv : ContDiffAt ℝ (∞ : WithTop ℕ∞) (fun y : Space d => (tempMollifierHat ‖y‖)⁻¹) ξ :=
        (tempMollifierHat_smooth.contDiffAt.comp ξ (contDiffAt_norm_of_ne_zero hne0)).inv hdenom_ne
      have hden_c : ContDiffAt ℝ (∞ : WithTop ℕ∞) (fun y : Space d => Complex.ofReal ((tempMollifierHat ‖y‖)⁻¹)) ξ :=
        Complex.ofRealCLM.contDiff.contDiffAt.comp ξ hden_inv
      have hmul_eq : etaTildeFn part = fun y => starRingEnd ℂ (part.η y) * Complex.ofReal ((tempMollifierHat ‖y‖)⁻¹) := by
        funext y; unfold etaTildeFn; rw [div_eq_mul_inv, Complex.ofReal_inv]
      rw [hmul_eq]
      exact hnum.mul hden_c

private def etaTildeSchwartz {d : ℕ} (part : RadialDyadicPartition d) : SchwartzMap (Space d) ℂ :=
  (etaTildeFn_props part).2.toSchwartzMap (etaTildeFn_props part).1

private def etaTildeKernel {d : ℕ} (part : RadialDyadicPartition d) : SchwartzMap (Space d) ℂ :=
  FourierTransformInv.fourierInv (etaTildeSchwartz part)

/-- Dual half-wave operator `T_k g(x) = ∫_{[1,2]} e^{-it|D|} P_k^* g(·, t)(x) dt` with symbol `conj(η(2^{-k} ξ))`. -/
private def dualWaveOp {d : ℕ} (part : RadialDyadicPartition d) (k : ℕ)
    (g : Space d × ℝ → ℂ) (x : Space d) : ℂ :=
  ∫ t in Icc (1 : ℝ) 2,
    invFourierTransform (fun ξ =>
      ePhase (-(t * ‖ξ‖)) * (starRingEnd ℂ (part.η ((2 : ℝ) ^ (-(k : ℤ)) • ξ)) *
        fourierTransform (fun y => g (y, t)) ξ)) x

/-- Space-time mollified dyadic piece `g_k(x, t) = (K̃_k *_{x, t} g)(x, t)`. -/
private def stPiece {d : ℕ} (part : RadialDyadicPartition d) (k : ℕ)
    (g : Space d × ℝ → ℂ) (z : Space d × ℝ) : ℂ :=
  ∫ y : Space d, ∫ s : ℝ,
    ((((2 : ℝ) ^ (k : ℤ)) ^ d : ℝ) : ℂ) * etaTildeKernel part ((2 : ℝ) ^ (k : ℤ) • (z.1 - y)) *
      ((((2 : ℝ) ^ (k : ℤ) * tempMollifier ((2 : ℝ) ^ (k : ℤ) * (z.2 - s)) : ℝ) : ℂ)) * g (y, s)

/-- `stPiece part k g` vanishes outside `t ∈ [0.99, 2.01]` whenever `supp_t g ⊆ [1, 2]` and `k ≥ 1`. -/
private lemma stPiece_support_time {d : ℕ} (part : RadialDyadicPartition d) {k : ℕ} (hk : 1 ≤ k)
    {g : Space d × ℝ → ℂ} (hg_t : ∀ y s, g (y, s) ≠ 0 → s ∈ Icc (1 : ℝ) 2)
    {x : Space d} {t : ℝ} (ht : t ∉ Icc (99 / 100 : ℝ) (201 / 100)) :
    stPiece part k g (x, t) = 0 := by
  have hs1 : (1 : ℝ) ≤ (2 : ℝ) ^ (k : ℤ) := one_le_zpow₀ (by norm_num) (by omega)
  have hzero : ∀ y : Space d, ∀ s : ℝ,
      ((((2 : ℝ) ^ (k : ℤ)) ^ d : ℝ) : ℂ) * etaTildeKernel part ((2 : ℝ) ^ (k : ℤ) • (x - y)) *
        ((((2 : ℝ) ^ (k : ℤ) * tempMollifier ((2 : ℝ) ^ (k : ℤ) * (t - s)) : ℝ) : ℂ)) * g (y, s) = 0 := by
    intro y s
    by_cases hgs : g (y, s) = 0
    · rw [hgs, mul_zero]
    · have hs_mem := hg_t y s hgs
      have habs : (1 / 100 : ℝ) ≤ |(2 : ℝ) ^ (k : ℤ) * (t - s)| := by
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ (k : ℤ))]
        have hts : (1 / 100 : ℝ) ≤ |t - s| := by
          by_contra hlt
          have hlt' := not_le.mp hlt
          rw [abs_lt] at hlt'
          apply ht
          exact ⟨by linarith [hs_mem.1], by linarith [hs_mem.2]⟩
        nlinarith
      rw [tempMollifier_eq_zero_of_abs _ habs, mul_zero, Complex.ofReal_zero, mul_zero, zero_mul]
  unfold stPiece
  simp only [hzero, integral_zero]

/-- Exact identity (8.3): `dualWaveOp part k g x = tildeHalfWaveOp part k (stPiece part k g) x`
for bounded compactly supported `g` supported in `ℝ^d × [1, 2]` and `k ≥ 1`. -/
private lemma dualWaveOp_eq_tildeHalfWaveOp_stPiece {d : ℕ} (part : RadialDyadicPartition d)
    {k : ℕ} (hk : 1 ≤ k) {g : Space d × ℝ → ℂ} (hg_sm : StronglyMeasurable g)
    (hg_bd : ∃ M R : ℝ, 0 < R ∧ (∀ z, ‖g z‖ ≤ M) ∧
      (∀ y s, g (y, s) ≠ 0 → ‖y‖ ≤ R ∧ s ∈ Icc (1 : ℝ) 2))
    (x : Space d) :
    dualWaveOp part k g x = tildeHalfWaveOp part k (stPiece part k g) x := by
  obtain ⟨M, R, hR, hM, hsupp⟩ := hg_bd
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM (0, 0))
  let s : ℝ := (2 : ℝ) ^ (k : ℤ)
  have hs : 0 < s := by positivity
  have hs1 : 1 ≤ s := one_le_zpow₀ (by norm_num) (by omega)
  let Kx : SchwartzMap (Space d) ℂ := etaTildeKernel part
  have hKx_int : Integrable (fun u : Space d => ‖Kx u‖) volume := Kx.integrable.norm
  -- Spatial Fourier transform of `stPiece part k g (·, t)` at `ξ`:
  -- `ℱ_x [stPiece k g (·, t)] (ξ) = η̃(2^{-k} ξ) * ∫ s', φ_k(t - s') * ĝ(ξ, s') ds'`
  have hFT_stPiece : ∀ (t : ℝ) (ξ : Space d),
      fourierTransform (fun y => stPiece part k g (y, t)) ξ =
        etaTildeFn part ((2 : ℝ) ^ (-(k : ℤ)) • ξ) *
          ∫ r : ℝ, ((s * tempMollifier (s * (t - r)) : ℝ) : ℂ) *
            fourierTransform (fun y => g (y, r)) ξ := by
    intro t ξ
    -- Use Fubini on `(y, w, r) ∈ Space d × Space d × ℝ` via `y = w + u`
    have hphi_bd : ∃ Mφ : ℝ, ∀ u : ℝ, ‖tempMollifier u‖ ≤ Mφ := by
      obtain ⟨Mφ, hMφ⟩ := tempMollifier_smooth.continuous.bounded_above_of_compact_support
        tempMollifier_hasCompactSupport
      exact ⟨Mφ, hMφ⟩
    obtain ⟨Mφ, hMφ⟩ := hphi_bd
    have hMφ0 : 0 ≤ Mφ := (norm_nonneg _).trans (hMφ 0)
    -- Step 1: rewrite inner `∫ y, stPiece (y, t) * e(-⟨y, ξ⟩)` by swapping `y` with `(w, r)`
    have hprod_int : Integrable (fun p : Space d × (Space d × ℝ) =>
        (((s ^ d : ℝ) : ℂ) * Kx (s • (p.1 - p.2.1)) *
          ((s * tempMollifier (s * (t - p.2.2)) : ℝ) : ℂ) * g (p.2.1, p.2.2)) *
          ePhase (-inner ℝ p.1 ξ))
        (volume.prod (volume.prod volume)) := by
      have hsm : StronglyMeasurable fun p : Space d × (Space d × ℝ) =>
          (((s ^ d : ℝ) : ℂ) * Kx (s • (p.1 - p.2.1)) *
            ((s * tempMollifier (s * (t - p.2.2)) : ℝ) : ℂ) * g (p.2.1, p.2.2)) *
            ePhase (-inner ℝ p.1 ξ) := by
        have h1 : Continuous fun p : Space d × (Space d × ℝ) => Kx (s • (p.1 - p.2.1)) :=
          Kx.continuous.comp (by fun_prop)
        have h2 : Continuous fun p : Space d × (Space d × ℝ) =>
            ((s * tempMollifier (s * (t - p.2.2)) : ℝ) : ℂ) :=
          Complex.continuous_ofReal.comp (continuous_const.mul (tempMollifier_smooth.continuous.comp (by fun_prop)))
        have h3 : StronglyMeasurable fun p : Space d × (Space d × ℝ) => g (p.2.1, p.2.2) :=
          hg_sm.comp_measurable measurable_snd
        exact (((stronglyMeasurable_const.mul h1.stronglyMeasurable).mul h2.stronglyMeasurable).mul h3).mul
          (continuous_ePhase.comp (by fun_prop)).stronglyMeasurable
      -- Check integrability by `integrable_prod_iff` (swap `p.1` and `p.2`!)
      rw [integrable_prod_iff hsm.aestronglyMeasurable]
      -- Wait: better to use `integrable_prod_iff'` (integrate `p.1` first for fixed `p.2`!)
      have hdom : Integrable (fun p : Space d × (Space d × ℝ) =>
          (s ^ d * ‖Kx (s • (p.1 - p.2.1))‖) *
            ((Metric.closedBall (0 : Space d) R).indicator (fun _ => s * Mφ * M) p.2.1 *
              (Icc (1 : ℝ) 2).indicator (fun _ => (1 : ℝ)) p.2.2))
          (volume.prod (volume.prod volume)) := by
        have hmeas_d : StronglyMeasurable fun p : Space d × (Space d × ℝ) =>
            (s ^ d * ‖Kx (s • (p.1 - p.2.1))‖) *
              ((Metric.closedBall (0 : Space d) R).indicator (fun _ => s * Mφ * M) p.2.1 *
                (Icc (1 : ℝ) 2).indicator (fun _ => (1 : ℝ)) p.2.2) := by
          have ha : Continuous fun p : Space d × (Space d × ℝ) => s ^ d * ‖Kx (s • (p.1 - p.2.1))‖ :=
            continuous_const.mul (continuous_norm.comp (Kx.continuous.comp (by fun_prop)))
          have hb : StronglyMeasurable fun p : Space d × (Space d × ℝ) =>
              (Metric.closedBall (0 : Space d) R).indicator (fun _ => s * Mφ * M) p.2.1 :=
            (stronglyMeasurable_const.indicator measurableSet_closedBall).comp_measurable
              (measurable_fst.comp measurable_snd)
          have hc : StronglyMeasurable fun p : Space d × (Space d × ℝ) =>
              (Icc (1 : ℝ) 2).indicator (fun _ => (1 : ℝ)) p.2.2 :=
            (stronglyMeasurable_const.indicator measurableSet_Icc).comp_measurable
              (measurable_snd.comp measurable_snd)
          exact ha.stronglyMeasurable.mul (hb.mul hc)
        rw [integrable_prod_iff' hmeas_d.aestronglyMeasurable]
        have hKx_sc : ∀ w : Space d, Integrable (fun y : Space d => s ^ d * ‖Kx (s • (y - w))‖) volume := by
          intro w
          have h1 : Integrable (fun u : Space d => ‖Kx (s • u)‖) volume := by
            have hlin : ∫⁻ u : Space d, ‖‖Kx (s • u)‖‖ₑ < ⊤ := by
              have hm : Measurable (fun u : Space d => ‖‖Kx u‖‖ₑ) :=
                (continuous_norm.comp Kx.continuous).measurable.eNorm
              rw [lintegral_comp_smul_space d hs _ hm]
              refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
              simpa [eNorm_norm] using lintegral_enorm_schwartz_lt_top Kx
            exact ⟨(continuous_norm.comp (Kx.continuous.comp (continuous_const_smul s))).aestronglyMeasurable,
              by simpa [HasFiniteIntegral] using hlin⟩
          exact (h1.comp_sub_right w).const_mul (s ^ d)
        constructor
        · refine Filter.Eventually.of_forall fun ⟨w, r⟩ => by
            dsimp only
            exact (hKx_sc w).mul_const _
        · have hint_w : Integrable (fun w : Space d =>
              (Metric.closedBall (0 : Space d) R).indicator (fun _ => s * Mφ * M) w) volume :=
            (integrableOn_const (hs := (isCompact_closedBall (0 : Space d) R).measure_lt_top.ne)).integrable_indicator
              measurableSet_closedBall
          have hint_r : Integrable (fun r : ℝ => (Icc (1 : ℝ) 2).indicator (fun _ => (1 : ℝ)) r) volume :=
            (integrableOn_const (hs := (isCompact_Icc (a := (1 : ℝ)) (b := 2)).measure_lt_top.ne)).integrable_indicator
              measurableSet_Icc
          have hC : ∀ w : Space d, ∫ y : Space d, s ^ d * ‖Kx (s • (y - w))‖ = ∫ u : Space d, ‖Kx u‖ := by
            intro w
            rw [integral_const_mul, integral_sub_right_eq_self (fun u => ‖Kx (s • u)‖) w]
            have hsm_r : StronglyMeasurable (fun u : Space d => (‖Kx u‖ : ℂ)) :=
              (Complex.continuous_ofReal.comp (continuous_norm.comp Kx.continuous)).stronglyMeasurable
            have hint_s : Integrable (fun u : Space d => ‖Kx (s • u)‖) volume := by
              have h1 := (hKx_sc 0).div_const (s ^ d)
              exact h1.congr (Filter.Eventually.of_forall fun u => by simp [mul_div_cancel_left₀ _ (pow_pos hs d).ne'])
            have hc := integral_comp_smul_space d hs _ hsm_r
            have hr := congrArg Complex.re hc
            have hcomm1 : (∫ u : Space d, (‖Kx (s • u)‖ : ℂ)).re = ∫ u : Space d, ‖Kx (s • u)‖ := by
              have := Complex.ofRealCLM.integral_comp_comm hint_s
              change (∫ u : Space d, Complex.ofRealCLM ‖Kx (s • u)‖).re = _
              rw [this]; rfl
            have hcomm2 : (∫ u : Space d, (‖Kx u‖ : ℂ)).re = ∫ u : Space d, ‖Kx u‖ := by
              have := Complex.ofRealCLM.integral_comp_comm hKx_int
              change (∫ u : Space d, Complex.ofRealCLM ‖Kx u‖).re = _
              rw [this]; rfl
            simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
              hcomm1, hcomm2] at hr
            rw [hr, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hs.ne', one_pow, one_mul]
          refine ((hint_w.mul_prod hint_r).const_mul (∫ u : Space d, ‖Kx u‖)).congr
            (Filter.Eventually.of_forall fun ⟨w, r⟩ => ?_)
          have hnn : 0 ≤ (Metric.closedBall (0 : Space d) R).indicator (fun _ => s * Mφ * M) w *
              (Icc (1 : ℝ) 2).indicator (fun _ => (1 : ℝ)) r :=
            mul_nonneg (Set.indicator_nonneg (fun _ _ => by positivity) _)
              (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
          have heq : (∫ y : Space d,
              ‖s ^ d * ‖Kx (s • (y - w))‖ *
                ((Metric.closedBall (0 : Space d) R).indicator (fun _ => s * Mφ * M) w *
                  (Icc (1 : ℝ) 2).indicator (fun _ => (1 : ℝ)) r)‖) =
              (∫ u : Space d, ‖Kx u‖) *
                ((Metric.closedBall (0 : Space d) R).indicator (fun _ => s * Mφ * M) w *
                  (Icc (1 : ℝ) 2).indicator (fun _ => (1 : ℝ)) r) := by
            calc ∫ y : Space d, ‖s ^ d * ‖Kx (s • (y - w))‖ *
                  ((Metric.closedBall (0 : Space d) R).indicator (fun _ => s * Mφ * M) w *
                    (Icc (1 : ℝ) 2).indicator (fun _ => (1 : ℝ)) r)‖
                = ∫ y : Space d, (s ^ d * ‖Kx (s • (y - w))‖) *
                    ((Metric.closedBall (0 : Space d) R).indicator (fun _ => s * Mφ * M) w *
                      (Icc (1 : ℝ) 2).indicator (fun _ => (1 : ℝ)) r) := by
                  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
                  dsimp only
                  rw [Real.norm_of_nonneg (mul_nonneg (by positivity) hnn)]
              _ = (∫ y : Space d, s ^ d * ‖Kx (s • (y - w))‖) * _ := integral_mul_const _ _
              _ = _ := by rw [hC w]
          exact heq.symm
      -- Now apply `hdom.mono'`
      exact (integrable_prod_iff hsm.aestronglyMeasurable).mp (hdom.mono' hsm.aestronglyMeasurable
        (Filter.Eventually.of_forall fun ⟨y, w, r⟩ => by
          rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_ePhase, mul_one,
            Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (by positivity),
            Real.norm_of_nonneg (mul_nonneg hs.le (tempMollifier_nonneg _))]
          by_cases hgw : g (w, r) = 0
          · rw [hgw, norm_zero, mul_zero]
            exact mul_nonneg (by positivity)
              (mul_nonneg (Set.indicator_nonneg (fun _ _ => by positivity) _)
                (Set.indicator_nonneg (fun _ _ => zero_le_one) _))
          · obtain ⟨hwR, hrI⟩ := hsupp w r hgw
            simp only [Set.indicator_of_mem (mem_closedBall_zero_iff.mpr hwR),
              Set.indicator_of_mem hrI, mul_one]
            have hφle : tempMollifier (s * (t - r)) ≤ Mφ := by
              have := hMφ (s * (t - r)); rwa [Real.norm_of_nonneg (tempMollifier_nonneg _)] at this
            calc s ^ d * ‖Kx (s • (y - w))‖ * (s * tempMollifier (s * (t - r))) * ‖g (w, r)‖
                = (s ^ d * ‖Kx (s • (y - w))‖) * (s * tempMollifier (s * (t - r)) * ‖g (w, r)‖) := by ring
              _ ≤ (s ^ d * ‖Kx (s • (y - w))‖) * (s * Mφ * M) :=
                  mul_le_mul_of_nonneg_left
                    (mul_le_mul (mul_le_mul_of_nonneg_left hφle hs.le) (hM _) (norm_nonneg _) (by positivity))
                    (by positivity)))
    -- Swap `y` with `(w, r)` using `integral_integral_swap`
    have hft_Kx : ∀ w : Space d,
        (∫ y : Space d, (((s ^ d : ℝ) : ℂ) * Kx (s • (y - w))) * ePhase (-inner ℝ y ξ)) =
          etaTildeFn part ((2 : ℝ) ^ (-(k : ℤ)) • ξ) * ePhase (-inner ℝ w ξ) := by
      intro w
      have hsm_u : StronglyMeasurable fun u : Space d =>
          Kx u * ePhase (-inner ℝ u ((2 : ℝ) ^ (-(k : ℤ)) • ξ)) :=
        Kx.continuous.stronglyMeasurable.mul (continuous_ePhase.comp (by fun_prop)).stronglyMeasurable
      have hchg := integral_comp_smul_space d hs _ hsm_u
      have h1 : (∫ y : Space d, (((s ^ d : ℝ) : ℂ) * Kx (s • (y - w))) * ePhase (-inner ℝ y ξ)) =
          (((s ^ d : ℝ) : ℂ) * ePhase (-inner ℝ w ξ)) *
            ∫ u : Space d, Kx (s • u) * ePhase (-inner ℝ (s • u) ((2 : ℝ) ^ (-(k : ℤ)) • ξ)) := by
        rw [← integral_const_mul, ← integral_add_right_eq_self _ w]
        refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
        dsimp only
        have hsub : u + w - w = u := add_sub_cancel_right u w
        have hinn : inner ℝ (s • u) ((2 : ℝ) ^ (-(k : ℤ)) • ξ) = inner ℝ u ξ := by
          rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc,
            show s * (2 : ℝ) ^ (-(k : ℤ)) = 1 by dsimp only [s]; rw [← zpow_add₀ (by norm_num)]; simp,
            one_mul]
        have he : ePhase (-inner ℝ w ξ) * ePhase (-inner ℝ u ξ) = ePhase (-inner ℝ (u + w) ξ) := by
          rw [← ePhase_add, inner_add_left]; congr 1; ring
        rw [hsub, hinn]
        calc (((s ^ d : ℝ) : ℂ) * Kx (s • u)) * ePhase (-inner ℝ (u + w) ξ)
            = (((s ^ d : ℝ) : ℂ) * Kx (s • u)) * (ePhase (-inner ℝ w ξ) * ePhase (-inner ℝ u ξ)) := by rw [he]
          _ = (((s ^ d : ℝ) : ℂ) * ePhase (-inner ℝ w ξ)) * (Kx (s • u) * ePhase (-inner ℝ u ξ)) := by ring
      rw [h1, hchg]
      have hft_eq : (∫ u : Space d, Kx u * ePhase (-inner ℝ u ((2 : ℝ) ^ (-(k : ℤ)) • ξ))) =
          etaTildeFn part ((2 : ℝ) ^ (-(k : ℤ)) • ξ) := by
        exact fourierTransform_fourierInv (etaTildeSchwartz part) ((2 : ℝ) ^ (-(k : ℤ)) • ξ)
      rw [hft_eq]
      have hcancel : ((s ^ d : ℝ) : ℂ) * (((s⁻¹) ^ d : ℝ) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, ← mul_pow, mul_inv_cancel₀ hs.ne', one_pow, Complex.ofReal_one]
      calc (((s ^ d : ℝ) : ℂ) * ePhase (-inner ℝ w ξ)) *
            ((((s⁻¹) ^ d : ℝ) : ℂ) * etaTildeFn part ((2 : ℝ) ^ (-(k : ℤ)) • ξ))
          = (((s ^ d : ℝ) : ℂ) * (((s⁻¹) ^ d : ℝ) : ℂ)) *
              (etaTildeFn part ((2 : ℝ) ^ (-(k : ℤ)) • ξ) * ePhase (-inner ℝ w ξ)) := by ring
        _ = _ := by rw [hcancel, one_mul]
    -- Collapse the triple integral using `integral_integral_swap` and `integral_prod`
    unfold fourierTransform stPiece
    have hrew1 : ∀ y : Space d,
        (∫ w : Space d, ∫ r : ℝ,
          (((s ^ d : ℝ) : ℂ) * Kx (s • (y - w)) *
            ((s * tempMollifier (s * (t - r)) : ℝ) : ℂ) * g (w, r))) * ePhase (-inner ℝ y ξ) =
        ∫ q : Space d × ℝ,
          (((s ^ d : ℝ) : ℂ) * Kx (s • (y - q.1)) *
            ((s * tempMollifier (s * (t - q.2)) : ℝ) : ℂ) * g (q.1, q.2)) * ePhase (-inner ℝ y ξ) := by
      intro y
      rw [← integral_mul_const]
      have hint_y : Integrable (fun q : Space d × ℝ =>
          (((s ^ d : ℝ) : ℂ) * Kx (s • (y - q.1)) *
            ((s * tempMollifier (s * (t - q.2)) : ℝ) : ℂ) * g (q.1, q.2)) * ePhase (-inner ℝ y ξ))
          (volume.prod volume) := by
        have hKx_bd : ∃ MK : ℝ, ∀ u : Space d, ‖Kx u‖ ≤ MK := by
          obtain ⟨C, hC⟩ := Kx.decay' 0 0
          refine ⟨C, fun u => ?_⟩
          have h := hC u
          simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at h
          exact h
        obtain ⟨MK, hMK⟩ := hKx_bd
        have hMK0 : 0 ≤ MK := (norm_nonneg _).trans (hMK 0)
        have hdom_q : Integrable (fun q : Space d × ℝ =>
            (Metric.closedBall (0 : Space d) R).indicator (fun _ => s ^ d * MK * s * Mφ * M) q.1 *
              (Icc (1 : ℝ) 2).indicator (fun _ => (1 : ℝ)) q.2) (volume.prod volume) :=
          ((integrableOn_const (hs := (isCompact_closedBall (0 : Space d) R).measure_lt_top.ne)).integrable_indicator
            measurableSet_closedBall).mul_prod
            ((integrableOn_const (hs := (isCompact_Icc (a := (1 : ℝ)) (b := 2)).measure_lt_top.ne)).integrable_indicator
              measurableSet_Icc)
        refine hdom_q.mono' ?_ (Filter.Eventually.of_forall fun ⟨w, r⟩ => ?_)
        · have h1 : Continuous fun q : Space d × ℝ => Kx (s • (y - q.1)) := Kx.continuous.comp (by fun_prop)
          have h2 : Continuous fun q : Space d × ℝ => ((s * tempMollifier (s * (t - q.2)) : ℝ) : ℂ) :=
            Complex.continuous_ofReal.comp (continuous_const.mul (tempMollifier_smooth.continuous.comp (by fun_prop)))
          exact ((((stronglyMeasurable_const.mul h1.stronglyMeasurable).mul h2.stronglyMeasurable).mul hg_sm).mul
            stronglyMeasurable_const).aestronglyMeasurable
        · rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_ePhase, mul_one,
            Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (by positivity),
            Real.norm_of_nonneg (mul_nonneg hs.le (tempMollifier_nonneg _))]
          by_cases hgw : g (w, r) = 0
          · rw [hgw, norm_zero, mul_zero]
            exact mul_nonneg (Set.indicator_nonneg (fun _ _ => by positivity) _)
              (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
          · obtain ⟨hwR, hrI⟩ := hsupp w r hgw
            simp only [Set.indicator_of_mem (mem_closedBall_zero_iff.mpr hwR), Set.indicator_of_mem hrI, mul_one]
            have hφle : tempMollifier (s * (t - r)) ≤ Mφ := by
              have := hMφ (s * (t - r)); rwa [Real.norm_of_nonneg (tempMollifier_nonneg _)] at this
            have hstep : s ^ d * ‖Kx (s • (y - w))‖ * (s * tempMollifier (s * (t - r))) ≤ s ^ d * MK * (s * Mφ) :=
              mul_le_mul (mul_le_mul_of_nonneg_left (hMK _) (by positivity))
                (mul_le_mul_of_nonneg_left hφle hs.le) (mul_nonneg hs.le (tempMollifier_nonneg _)) (by positivity)
            calc s ^ d * ‖Kx (s • (y - w))‖ * (s * tempMollifier (s * (t - r))) * ‖g (w, r)‖
                ≤ s ^ d * MK * (s * Mφ) * M :=
                  mul_le_mul hstep (hM _) (norm_nonneg _) (by positivity)
              _ = s ^ d * MK * s * Mφ * M := by ring
      rw [Measure.volume_eq_prod, integral_prod _ hint_y]
      refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
      dsimp only
      rw [← integral_mul_const]
    have hrew2 : (∫ y : Space d,
        (∫ w : Space d, ∫ r : ℝ,
          (((s ^ d : ℝ) : ℂ) * Kx (s • (y - w)) *
            ((s * tempMollifier (s * (t - r)) : ℝ) : ℂ) * g (w, r))) * ePhase (-inner ℝ y ξ)) =
        ∫ q : Space d × ℝ,
          (etaTildeFn part ((2 : ℝ) ^ (-(k : ℤ)) • ξ) * ePhase (-inner ℝ q.1 ξ)) *
            (((s * tempMollifier (s * (t - q.2)) : ℝ) : ℂ) * g (q.1, q.2)) := by
      simp_rw [hrew1]
      rw [integral_integral_swap hprod_int]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ⟨w, r⟩ => ?_)
      dsimp only
      have hpull : (∫ y : Space d,
          (((s ^ d : ℝ) : ℂ) * Kx (s • (y - w)) *
            ((s * tempMollifier (s * (t - r)) : ℝ) : ℂ) * g (w, r)) * ePhase (-inner ℝ y ξ)) =
          (∫ y : Space d, (((s ^ d : ℝ) : ℂ) * Kx (s • (y - w))) * ePhase (-inner ℝ y ξ)) *
            (((s * tempMollifier (s * (t - r)) : ℝ) : ℂ) * g (w, r)) := by
        rw [← integral_mul_const]
        refine integral_congr_ae (Filter.Eventually.of_forall fun y => by ring)
      rw [hpull, hft_Kx w]
    rw [hrew2]
    -- Use `integral_prod_symm` to integrate `w` inside `r`
    have hint_qr : Integrable (fun q : Space d × ℝ =>
        (etaTildeFn part ((2 : ℝ) ^ (-(k : ℤ)) • ξ) * ePhase (-inner ℝ q.1 ξ)) *
          (((s * tempMollifier (s * (t - q.2)) : ℝ) : ℂ) * g (q.1, q.2))) (volume.prod volume) := by
      have hdom_qr : Integrable (fun q : Space d × ℝ =>
          (Metric.closedBall (0 : Space d) R).indicator
            (fun _ => ‖etaTildeFn part ((2 : ℝ) ^ (-(k : ℤ)) • ξ)‖ * s * Mφ * M) q.1 *
            (Icc (1 : ℝ) 2).indicator (fun _ => (1 : ℝ)) q.2) (volume.prod volume) :=
        ((integrableOn_const (hs := (isCompact_closedBall (0 : Space d) R).measure_lt_top.ne)).integrable_indicator
          measurableSet_closedBall).mul_prod
          ((integrableOn_const (hs := (isCompact_Icc (a := (1 : ℝ)) (b := 2)).measure_lt_top.ne)).integrable_indicator
            measurableSet_Icc)
      refine hdom_qr.mono' ?_ (Filter.Eventually.of_forall fun ⟨w, r⟩ => ?_)
      · have h1 : Continuous fun q : Space d × ℝ =>
            etaTildeFn part ((2 : ℝ) ^ (-(k : ℤ)) • ξ) * ePhase (-inner ℝ q.1 ξ) :=
          continuous_const.mul (continuous_ePhase.comp (by fun_prop))
        have h2 : Continuous fun q : Space d × ℝ => ((s * tempMollifier (s * (t - q.2)) : ℝ) : ℂ) :=
          Complex.continuous_ofReal.comp (continuous_const.mul (tempMollifier_smooth.continuous.comp (by fun_prop)))
        exact (h1.stronglyMeasurable.mul (h2.stronglyMeasurable.mul hg_sm)).aestronglyMeasurable
      · rw [norm_mul, norm_mul, norm_mul, norm_ePhase, mul_one,
          Complex.norm_real, Real.norm_of_nonneg (mul_nonneg hs.le (tempMollifier_nonneg _))]
        by_cases hgw : g (w, r) = 0
        · rw [hgw, norm_zero, mul_zero, mul_zero]
          exact mul_nonneg (Set.indicator_nonneg (fun _ _ => by positivity) _)
            (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
        · obtain ⟨hwR, hrI⟩ := hsupp w r hgw
          simp only [Set.indicator_of_mem (mem_closedBall_zero_iff.mpr hwR), Set.indicator_of_mem hrI, mul_one]
          have hφle : tempMollifier (s * (t - r)) ≤ Mφ := by
            have := hMφ (s * (t - r)); rwa [Real.norm_of_nonneg (tempMollifier_nonneg _)] at this
          calc ‖etaTildeFn part ((2 : ℝ) ^ (-(k : ℤ)) • ξ)‖ * (s * tempMollifier (s * (t - r)) * ‖g (w, r)‖)
              ≤ ‖etaTildeFn part ((2 : ℝ) ^ (-(k : ℤ)) • ξ)‖ * (s * Mφ * M) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul (mul_le_mul_of_nonneg_left hφle hs.le) (hM _) (norm_nonneg _) (by positivity))
                  (norm_nonneg _)
            _ = _ := by ring
    rw [Measure.volume_eq_prod, integral_prod_symm _ hint_qr]
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun r => ?_)
    dsimp only
    rw [← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun w => by ring)
  -- Step 2: Plug `hFT_stPiece` into `tildeHalfWaveOp part k (stPiece part k g) x` and swap `(t, ξ)` and `(t, r)`!
  -- First show `∫ t in Icc (99/100) (201/100), e(-t ‖ξ‖) * ∫ r, φ_k(t - r) * ĝ(ξ, r) dr = φ̂(2^{-k} ‖ξ‖) * ∫ r in Icc 1 2, e(-r ‖ξ‖) * ĝ(ξ, r) dr`
  have htime_conv : ∀ ξ : Space d,
      (∫ t in Icc (99 / 100 : ℝ) (201 / 100),
        ePhase (-(t * ‖ξ‖)) *
          ∫ r : ℝ, ((s * tempMollifier (s * (t - r)) : ℝ) : ℂ) *
            fourierTransform (fun y => g (y, r)) ξ) =
      (tempMollifierHat (s⁻¹ * ‖ξ‖) : ℂ) *
        ∫ r in Icc (1 : ℝ) 2, ePhase (-(r * ‖ξ‖)) * fourierTransform (fun y => g (y, r)) ξ := by
    intro ξ
    have hghat_bd : ∃ Mg : ℝ, 0 ≤ Mg ∧ ∀ r : ℝ, ‖fourierTransform (fun y => g (y, r)) ξ‖ ≤ Mg := by
      refine ⟨M * (volume (Metric.closedBall (0 : Space d) R)).toReal, by positivity, fun r => ?_⟩
      unfold fourierTransform
      refine (norm_integral_le_integral_norm _).trans ?_
      have hdom : Integrable (fun y : Space d => (Metric.closedBall (0 : Space d) R).indicator (fun _ => M) y) volume :=
        (integrableOn_const (hs := (isCompact_closedBall (0 : Space d) R).measure_lt_top.ne)).integrable_indicator
          measurableSet_closedBall
      have hint_y : Integrable (fun y : Space d => ‖g (y, r) * ePhase (-inner ℝ y ξ)‖) volume := by
        refine hdom.mono' ?_ (Filter.Eventually.of_forall fun y => ?_)
        · exact ((hg_sm.comp_measurable (measurable_id.prodMk measurable_const)).mul
            (continuous_ePhase.comp (by fun_prop)).stronglyMeasurable).norm.aestronglyMeasurable
        · rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul, norm_ePhase, mul_one]
          by_cases hgy : g (y, r) = 0
          · rw [hgy, norm_zero]; exact Set.indicator_nonneg (fun _ _ => hM0) _
          · rw [Set.indicator_of_mem (mem_closedBall_zero_iff.mpr (hsupp y r hgy).1)]; exact hM _
      refine (integral_mono hint_y hdom fun y => ?_).trans (le_of_eq ?_)
      · rw [norm_mul, norm_ePhase, mul_one]
        by_cases hgy : g (y, r) = 0
        · rw [hgy, norm_zero]; exact Set.indicator_nonneg (fun _ _ => hM0) _
        · rw [Set.indicator_of_mem (mem_closedBall_zero_iff.mpr (hsupp y r hgy).1)]; exact hM _
      · rw [integral_indicator measurableSet_closedBall, setIntegral_const, smul_eq_mul,
          Measure.real_def, mul_comm]
    obtain ⟨Mg, hMg0, hMg⟩ := hghat_bd
    have hghat_zero : ∀ r : ℝ, r ∉ Icc (1 : ℝ) 2 → fourierTransform (fun y => g (y, r)) ξ = 0 := by
      intro r hr; unfold fourierTransform
      have h0 : ∀ y : Space d, g (y, r) = 0 := fun y => by
        by_contra hne; exact hr (hsupp y r hne).2
      simp [h0]
    have hghat_sm : StronglyMeasurable fun r : ℝ => fourierTransform (fun y => g (y, r)) ξ := by
      unfold fourierTransform
      have hphase : Continuous fun p : ℝ × Space d => ePhase (-inner ℝ p.2 ξ) :=
        continuous_ePhase.comp (continuous_neg.comp (continuous_inner.comp (continuous_snd.prodMk continuous_const)))
      exact ((hg_sm.comp_measurable (measurable_snd.prodMk measurable_fst)).mul
        hphase.stronglyMeasurable).integral_prod_right'
    -- First extend `∫ t in Icc (99/100) (201/100)` to `∫ t : ℝ` since integrand vanishes outside `[99/100, 201/100]`
    have hext_t : (∫ t in Icc (99 / 100 : ℝ) (201 / 100),
        ePhase (-(t * ‖ξ‖)) *
          ∫ r : ℝ, ((s * tempMollifier (s * (t - r)) : ℝ) : ℂ) *
            fourierTransform (fun y => g (y, r)) ξ) =
        ∫ t : ℝ, ePhase (-(t * ‖ξ‖)) *
          ∫ r : ℝ, ((s * tempMollifier (s * (t - r)) : ℝ) : ℂ) *
            fourierTransform (fun y => g (y, r)) ξ := by
      rw [← integral_indicator measurableSet_Icc]
      refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
      by_cases ht : t ∈ Icc (99 / 100 : ℝ) (201 / 100)
      · rw [Set.indicator_of_mem ht]
      · rw [Set.indicator_of_notMem ht]; symm
        have h0 : ∀ r : ℝ, ((s * tempMollifier (s * (t - r)) : ℝ) : ℂ) *
            fourierTransform (fun y => g (y, r)) ξ = 0 := by
          intro r
          by_cases hr : r ∈ Icc (1 : ℝ) 2
          · have habs : (1 / 100 : ℝ) ≤ |s * (t - r)| := by
              rw [abs_mul, abs_of_pos hs]
              have hts : (1 / 100 : ℝ) ≤ |t - r| := by
                by_contra hlt; have hlt' := not_le.mp hlt; rw [abs_lt] at hlt'
                exact ht ⟨by linarith [hr.1], by linarith [hr.2]⟩
              nlinarith
            rw [tempMollifier_eq_zero_of_abs _ habs, mul_zero, Complex.ofReal_zero, zero_mul]
          · rw [hghat_zero r hr, mul_zero]
        simp only [h0, integral_zero, mul_zero]
    rw [hext_t]
    obtain ⟨Mφ, hMφ⟩ := tempMollifier_smooth.continuous.bounded_above_of_compact_support
      tempMollifier_hasCompactSupport
    have hMφ0 : 0 ≤ Mφ := (norm_nonneg _).trans (hMφ 0)
    have htr_int : Integrable (fun p : ℝ × ℝ =>
        ePhase (-(p.1 * ‖ξ‖)) * (((s * tempMollifier (s * (p.1 - p.2)) : ℝ) : ℂ) *
          fourierTransform (fun y => g (y, p.2)) ξ)) (volume.prod volume) := by
      have hdom : Integrable (fun p : ℝ × ℝ =>
          (Icc (99 / 100 : ℝ) (201 / 100)).indicator (fun _ => s * Mφ * Mg) p.1 *
            (Icc (1 : ℝ) 2).indicator (fun _ => (1 : ℝ)) p.2) (volume.prod volume) :=
        ((integrableOn_const (hs := (isCompact_Icc (a := (99 / 100 : ℝ)) (b := 201 / 100)).measure_lt_top.ne)).integrable_indicator
          measurableSet_Icc).mul_prod
          ((integrableOn_const (hs := (isCompact_Icc (a := (1 : ℝ)) (b := 2)).measure_lt_top.ne)).integrable_indicator
            measurableSet_Icc)
      refine hdom.mono' ?_ (Filter.Eventually.of_forall fun ⟨t, r⟩ => ?_)
      · exact ((continuous_ePhase.comp (by fun_prop)).stronglyMeasurable.mul
          ((Complex.continuous_ofReal.comp (continuous_const.mul
            (tempMollifier_smooth.continuous.comp (by fun_prop)))).stronglyMeasurable.mul
            (hghat_sm.comp_measurable measurable_snd))).aestronglyMeasurable
      · rw [norm_mul, norm_mul, norm_ePhase, one_mul, Complex.norm_real,
          Real.norm_of_nonneg (mul_nonneg hs.le (tempMollifier_nonneg _))]
        by_cases hr : r ∈ Icc (1 : ℝ) 2
        · by_cases ht : t ∈ Icc (99 / 100 : ℝ) (201 / 100)
          · simp only [Set.indicator_of_mem ht, Set.indicator_of_mem hr, mul_one]
            have hφle : tempMollifier (s * (t - r)) ≤ Mφ := by
              have := hMφ (s * (t - r)); rwa [Real.norm_of_nonneg (tempMollifier_nonneg _)] at this
            exact mul_le_mul (mul_le_mul_of_nonneg_left hφle hs.le) (hMg r) (norm_nonneg _) (by positivity)
          · have habs : (1 / 100 : ℝ) ≤ |s * (t - r)| := by
              rw [abs_mul, abs_of_pos hs]
              have hts : (1 / 100 : ℝ) ≤ |t - r| := by
                by_contra hlt; have hlt' := not_le.mp hlt; rw [abs_lt] at hlt'
                exact ht ⟨by linarith [hr.1], by linarith [hr.2]⟩
              nlinarith
            rw [tempMollifier_eq_zero_of_abs _ habs, mul_zero, zero_mul]
            exact mul_nonneg (Set.indicator_nonneg (fun _ _ => by positivity) _)
              (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
        · rw [hghat_zero r hr, norm_zero, mul_zero]
          exact mul_nonneg (Set.indicator_nonneg (fun _ _ => by positivity) _)
            (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
    calc ∫ t : ℝ, ePhase (-(t * ‖ξ‖)) *
          ∫ r : ℝ, ((s * tempMollifier (s * (t - r)) : ℝ) : ℂ) *
            fourierTransform (fun y => g (y, r)) ξ
        = ∫ t : ℝ, ∫ r : ℝ, ePhase (-(t * ‖ξ‖)) *
            (((s * tempMollifier (s * (t - r)) : ℝ) : ℂ) *
              fourierTransform (fun y => g (y, r)) ξ) := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
          exact (integral_const_mul _ _).symm
      _ = ∫ r : ℝ, ∫ t : ℝ, ePhase (-(t * ‖ξ‖)) *
            (((s * tempMollifier (s * (t - r)) : ℝ) : ℂ) *
              fourierTransform (fun y => g (y, r)) ξ) := integral_integral_swap htr_int
      _ = ∫ r : ℝ, (tempMollifierHat (s⁻¹ * ‖ξ‖) : ℂ) *
            (ePhase (-(r * ‖ξ‖)) * fourierTransform (fun y => g (y, r)) ξ) := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun r => ?_)
          dsimp only
          have hinner : (∫ t : ℝ, ePhase (-(t * ‖ξ‖)) *
              (((s * tempMollifier (s * (t - r)) : ℝ) : ℂ) *
                fourierTransform (fun y => g (y, r)) ξ)) =
              (∫ u : ℝ, ((s * tempMollifier (s * u) : ℝ) : ℂ) * ePhase (-(u * ‖ξ‖))) *
                (ePhase (-(r * ‖ξ‖)) * fourierTransform (fun y => g (y, r)) ξ) := by
            rw [← integral_mul_const, ← integral_add_right_eq_self _ r]
            refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
            dsimp only
            rw [add_sub_cancel_right]
            have he : ePhase (-(u * ‖ξ‖)) * ePhase (-(r * ‖ξ‖)) = ePhase (-((u + r) * ‖ξ‖)) := by
              rw [← ePhase_add]; congr 1; ring
            calc ePhase (-((u + r) * ‖ξ‖)) * (((s * tempMollifier (s * u) : ℝ) : ℂ) *
                    fourierTransform (fun y => g (y, r)) ξ)
                = (ePhase (-(u * ‖ξ‖)) * ePhase (-(r * ‖ξ‖))) *
                    (((s * tempMollifier (s * u) : ℝ) : ℂ) *
                      fourierTransform (fun y => g (y, r)) ξ) := by rw [he]
              _ = _ := by ring
          rw [hinner]
          congr 1
          have hsm_v : StronglyMeasurable fun v : ℝ =>
              (tempMollifier v : ℂ) * ePhase (-(v * (s⁻¹ * ‖ξ‖))) :=
            (Complex.continuous_ofReal.comp tempMollifier_smooth.continuous).stronglyMeasurable.mul
              (continuous_ePhase.comp (by fun_prop)).stronglyMeasurable
          have hchg := integral_comp_mul_real hs _ hsm_v
          have hrew : (∫ u : ℝ, ((s * tempMollifier (s * u) : ℝ) : ℂ) * ePhase (-(u * ‖ξ‖))) =
              ((s : ℝ) : ℂ) * ∫ u : ℝ, (tempMollifier (s * u) : ℂ) * ePhase (-(s * u * (s⁻¹ * ‖ξ‖))) := by
            rw [← integral_const_mul]
            refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
            dsimp only
            have harg : s * u * (s⁻¹ * ‖ξ‖) = u * ‖ξ‖ := by field_simp [hs.ne']
            rw [harg]; push_cast; ring
          rw [hrew, hchg, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hs.ne',
            Complex.ofReal_one, one_mul, tempMollifier_fourier_eq]
      _ = (tempMollifierHat (s⁻¹ * ‖ξ‖) : ℂ) *
            ∫ r in Icc (1 : ℝ) 2, ePhase (-(r * ‖ξ‖)) * fourierTransform (fun y => g (y, r)) ξ := by
          rw [integral_const_mul]
          congr 1
          rw [← integral_indicator measurableSet_Icc]
          refine integral_congr_ae (Filter.Eventually.of_forall fun r => ?_)
          by_cases hr : r ∈ Icc (1 : ℝ) 2
          · rw [Set.indicator_of_mem hr]
          · rw [Set.indicator_of_notMem hr]
            dsimp only; rw [hghat_zero r hr, mul_zero]
  -- Step 3: Now swap `t` and `ξ` in both `dualWaveOp` and `tildeHalfWaveOp`!
  -- Both integrals over `(t, ξ)` have bounded integrands supported on compact `t`-interval × compact `ξ`-ball!
  have hghat_bd_all : ∃ Mg : ℝ, 0 ≤ Mg ∧ ∀ r : ℝ, ∀ ξ : Space d,
      ‖fourierTransform (fun y => g (y, r)) ξ‖ ≤ Mg := by
    refine ⟨M * (volume (Metric.closedBall (0 : Space d) R)).toReal, by positivity, fun r ξ => ?_⟩
    unfold fourierTransform
    refine (norm_integral_le_integral_norm _).trans ?_
    have hdom : Integrable (fun y : Space d => (Metric.closedBall (0 : Space d) R).indicator (fun _ => M) y) volume :=
      (integrableOn_const (hs := (isCompact_closedBall (0 : Space d) R).measure_lt_top.ne)).integrable_indicator
        measurableSet_closedBall
    have hint_y : Integrable (fun y : Space d => ‖g (y, r) * ePhase (-inner ℝ y ξ)‖) volume := by
      refine hdom.mono' ?_ (Filter.Eventually.of_forall fun y => ?_)
      · exact ((hg_sm.comp_measurable (measurable_id.prodMk measurable_const)).mul
          (continuous_ePhase.comp (by fun_prop)).stronglyMeasurable).norm.aestronglyMeasurable
      · rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul, norm_ePhase, mul_one]
        by_cases hgy : g (y, r) = 0
        · rw [hgy, norm_zero]; exact Set.indicator_nonneg (fun _ _ => hM0) _
        · rw [Set.indicator_of_mem (mem_closedBall_zero_iff.mpr (hsupp y r hgy).1)]; exact hM _
    refine (integral_mono hint_y hdom fun y => ?_).trans (le_of_eq ?_)
    · rw [norm_mul, norm_ePhase, mul_one]
      by_cases hgy : g (y, r) = 0
      · rw [hgy, norm_zero]; exact Set.indicator_nonneg (fun _ _ => hM0) _
      · rw [Set.indicator_of_mem (mem_closedBall_zero_iff.mpr (hsupp y r hgy).1)]; exact hM _
    · rw [integral_indicator measurableSet_closedBall, setIntegral_const, smul_eq_mul,
        Measure.real_def, mul_comm]
  obtain ⟨Mg, hMg0, hMg⟩ := hghat_bd_all
  obtain ⟨Mη, hMη⟩ := eta_bounded part
  have hMη0 : 0 ≤ Mη := (norm_nonneg _).trans (hMη 0)
  have hghat_sm2 : StronglyMeasurable fun p : ℝ × Space d => fourierTransform (fun y => g (y, p.1)) p.2 := by
    unfold fourierTransform
    have hphase : Continuous fun q : (ℝ × Space d) × Space d => ePhase (-inner ℝ q.2 q.1.2) :=
      continuous_ePhase.comp (continuous_neg.comp (continuous_inner.comp (continuous_snd.prodMk (continuous_snd.comp continuous_fst))))
    exact ((hg_sm.comp_measurable (measurable_snd.prodMk (measurable_fst.comp measurable_fst))).mul
      hphase.stronglyMeasurable).integral_prod_right'
  have hint_dual : Integrable (fun p : ℝ × Space d =>
      ePhase (-(p.1 * ‖p.2‖)) * (starRingEnd ℂ (part.η ((2 : ℝ) ^ (-(k : ℤ)) • p.2)) *
        fourierTransform (fun y => g (y, p.1)) p.2) * ePhase (inner ℝ x p.2))
      ((volume.restrict (Icc (1 : ℝ) 2)).prod volume) := by
    have hdom : Integrable (fun p : ℝ × Space d =>
        (1 : ℝ) * (Metric.closedBall (0 : Space d) (2 * s)).indicator (fun _ => Mη * Mg) p.2)
        ((volume.restrict (Icc (1 : ℝ) 2)).prod volume) :=
      (integrableOn_const (hs := (isCompact_Icc (a := (1 : ℝ)) (b := 2)).measure_lt_top.ne)).mul_prod
        ((integrableOn_const (hs := (isCompact_closedBall (0 : Space d) (2 * s)).measure_lt_top.ne)).integrable_indicator
          measurableSet_closedBall)
    refine hdom.mono' ?_ (Filter.Eventually.of_forall fun ⟨t, ξ⟩ => ?_)
    · exact (((continuous_ePhase.comp (by fun_prop)).stronglyMeasurable.mul
        (((Complex.conjCLE.continuous.comp (part.smooth.continuous.comp (by fun_prop))).stronglyMeasurable).mul
          hghat_sm2)).mul (continuous_ePhase.comp (by fun_prop)).stronglyMeasurable).aestronglyMeasurable
    · rw [norm_mul, norm_mul, norm_mul, norm_ePhase, norm_ePhase, one_mul, mul_one,
        starRingEnd_apply, norm_star, one_mul]
      by_cases hξ : ‖ξ‖ ≤ 2 * s
      · rw [Set.indicator_of_mem (mem_closedBall_zero_iff.mpr hξ)]
        exact mul_le_mul (hMη _) (hMg t ξ) (norm_nonneg _) hMη0
      · have h0 : part.η ((2 : ℝ) ^ (-(k : ℤ)) • ξ) = 0 := by
          apply eta_eq_zero_of_le_norm part
          rw [norm_two_zpow_smul]
          have hmul : (2 : ℝ) ^ (-(k : ℤ)) * s = 1 := by
            dsimp only [s]; rw [← zpow_add₀ (by norm_num)]; simp
          nlinarith [not_le.mp hξ, show (0 : ℝ) < (2 : ℝ) ^ (-(k : ℤ)) by positivity]
        rw [h0, norm_zero, zero_mul]
        exact Set.indicator_nonneg (fun _ _ => by positivity) _
  have hint_tilde : Integrable (fun p : ℝ × Space d =>
      ePhase (-(p.1 * ‖p.2‖)) * (bumpAnnulus part ((2 : ℝ) ^ (-(k : ℤ)) • p.2) *
        (etaTildeFn part ((2 : ℝ) ^ (-(k : ℤ)) • p.2) *
          ∫ r : ℝ, ((s * tempMollifier (s * (p.1 - r)) : ℝ) : ℂ) *
            fourierTransform (fun y => g (y, r)) p.2)) * ePhase (inner ℝ x p.2))
      ((volume.restrict (Icc (99 / 100 : ℝ) (201 / 100))).prod volume) := by
    obtain ⟨Mηt, hMηt⟩ := (etaTildeFn_props part).1.continuous.bounded_above_of_compact_support
      (etaTildeFn_props part).2
    have hMηt0 : 0 ≤ Mηt := (norm_nonneg _).trans (hMηt 0)
    have hb_bd : ∀ ζ : Space d, ‖bumpAnnulus part ζ‖ ≤ 3 * Mη := by
      intro ζ; unfold bumpAnnulus
      refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
      linarith [hMη ((2 : ℝ) ^ (1 : ℤ) • ζ), hMη ((2 : ℝ) ^ (0 : ℤ) • ζ), hMη ((2 : ℝ) ^ (-1 : ℤ) • ζ)]
    have hb_c : Continuous (bumpAnnulus part) := by
      unfold bumpAnnulus
      exact ((part.smooth.continuous.comp (continuous_const_smul _)).add
        (part.smooth.continuous.comp (continuous_const_smul _))).add
        (part.smooth.continuous.comp (continuous_const_smul _))
    have hdom : Integrable (fun p : ℝ × Space d =>
        (1 : ℝ) * (Metric.closedBall (0 : Space d) (2 * s)).indicator
          (fun _ => 3 * Mη * Mηt * Mg) p.2)
        ((volume.restrict (Icc (99 / 100 : ℝ) (201 / 100))).prod volume) :=
      (integrableOn_const (hs := (isCompact_Icc (a := (99 / 100 : ℝ)) (b := 201 / 100)).measure_lt_top.ne)).mul_prod
        ((integrableOn_const (hs := (isCompact_closedBall (0 : Space d) (2 * s)).measure_lt_top.ne)).integrable_indicator
          measurableSet_closedBall)
    refine hdom.mono' ?_ (Filter.Eventually.of_forall fun ⟨t, ξ⟩ => ?_)
    · have hinner_sm : StronglyMeasurable fun p : ℝ × Space d =>
          ∫ r : ℝ, ((s * tempMollifier (s * (p.1 - r)) : ℝ) : ℂ) *
            fourierTransform (fun y => g (y, r)) p.2 := by
        have hc_phi : Continuous fun q : (ℝ × Space d) × ℝ =>
            ((s * tempMollifier (s * (q.1.1 - q.2)) : ℝ) : ℂ) :=
          Complex.continuous_ofReal.comp (continuous_const.mul
            (tempMollifier_smooth.continuous.comp (continuous_const.mul
              ((continuous_fst.comp continuous_fst).sub continuous_snd))))
        exact (hc_phi.stronglyMeasurable.mul
          (hghat_sm2.comp_measurable (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))).integral_prod_right'
      exact (((continuous_ePhase.comp (by fun_prop)).stronglyMeasurable.mul
        ((hb_c.comp (by fun_prop)).stronglyMeasurable.mul
          (((etaTildeFn_props part).1.continuous.comp (by fun_prop)).stronglyMeasurable.mul
            hinner_sm))).mul (continuous_ePhase.comp (by fun_prop)).stronglyMeasurable).aestronglyMeasurable
    · rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_ePhase, norm_ePhase, one_mul, mul_one, one_mul]
      by_cases hξ : ‖ξ‖ ≤ 2 * s
      · rw [Set.indicator_of_mem (mem_closedBall_zero_iff.mpr hξ)]
        have hint_r_bd : ‖∫ r : ℝ, ((s * tempMollifier (s * (t - r)) : ℝ) : ℂ) *
            fourierTransform (fun y => g (y, r)) ξ‖ ≤ Mg := by
          refine (norm_integral_le_integral_norm _).trans ?_
          have h1 : Integrable (fun r : ℝ => s * tempMollifier (s * (t - r)) * Mg) volume := by
            have hsm_r : Integrable (fun r : ℝ => tempMollifier (s * r)) volume := by
              have hlin : ∫⁻ r : ℝ, ‖tempMollifier (s * r)‖ₑ < ⊤ := by
                rw [lintegral_comp_mul_real hs _ tempMollifier_smooth.continuous.measurable.eNorm]
                exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top tempMollifier_integrable.2
              exact ⟨(tempMollifier_smooth.continuous.comp (by fun_prop)).aestronglyMeasurable,
                by simpa [HasFiniteIntegral] using hlin⟩
            have hneg := hsm_r.comp_neg
            have hsh := hneg.comp_sub_right t
            have heq : (fun r : ℝ => tempMollifier (s * (-(r - t)))) = fun r => tempMollifier (s * (t - r)) := by
              funext r; congr 1; ring
            rw [heq] at hsh
            exact (hsh.const_mul s).mul_const Mg
          have h2 : Integrable (fun r : ℝ => ‖((s * tempMollifier (s * (t - r)) : ℝ) : ℂ) *
              fourierTransform (fun y => g (y, r)) ξ‖) volume := by
            refine h1.mono' ?_ (Filter.Eventually.of_forall fun r => ?_)
            · exact ((Complex.continuous_ofReal.comp (continuous_const.mul
                (tempMollifier_smooth.continuous.comp (by fun_prop)))).stronglyMeasurable.mul
                (hghat_sm2.comp_measurable (measurable_id.prodMk measurable_const))).norm.aestronglyMeasurable
            · rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul, Complex.norm_real,
                Real.norm_of_nonneg (mul_nonneg hs.le (tempMollifier_nonneg _))]
              exact mul_le_mul_of_nonneg_left (hMg r ξ) (mul_nonneg hs.le (tempMollifier_nonneg _))
          refine (integral_mono h2 h1 fun r => ?_).trans (le_of_eq ?_)
          · rw [norm_mul, Complex.norm_real,
              Real.norm_of_nonneg (mul_nonneg hs.le (tempMollifier_nonneg _))]
            exact mul_le_mul_of_nonneg_left (hMg r ξ) (mul_nonneg hs.le (tempMollifier_nonneg _))
          · rw [integral_mul_const, integral_const_mul]
            have hphi1 : ∫ r : ℝ, tempMollifier (s * (t - r)) = s⁻¹ := by
              have hsub : (fun r : ℝ => tempMollifier (s * (t - r))) =
                  fun r => (fun u => tempMollifier (s * -u)) (r - t) := by
                funext r; congr 1; ring
              rw [hsub, integral_sub_right_eq_self (fun u => tempMollifier (s * -u)) t]
              have hev : (fun u : ℝ => tempMollifier (s * -u)) = fun u => tempMollifier (s * u) := by
                funext u; rw [mul_neg, tempMollifier_even]
              rw [hev]
              have hc := integral_comp_mul_real hs (fun u => (tempMollifier u : ℂ))
                (Complex.continuous_ofReal.comp tempMollifier_smooth.continuous).stronglyMeasurable
              have hsm_s : Integrable (fun u : ℝ => tempMollifier (s * u)) volume := by
                have hlin : ∫⁻ u : ℝ, ‖tempMollifier (s * u)‖ₑ < ⊤ := by
                  rw [lintegral_comp_mul_real hs _ tempMollifier_smooth.continuous.measurable.eNorm]
                  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top tempMollifier_integrable.2
                exact ⟨(tempMollifier_smooth.continuous.comp (by fun_prop)).aestronglyMeasurable,
                  by simpa [HasFiniteIntegral] using hlin⟩
              have hcomm1 : (∫ u : ℝ, (tempMollifier (s * u) : ℂ)).re = ∫ u : ℝ, tempMollifier (s * u) := by
                have := Complex.ofRealCLM.integral_comp_comm hsm_s
                change (∫ u : ℝ, Complex.ofRealCLM (tempMollifier (s * u))).re = _
                rw [this]; rfl
              have hcomm2 : (∫ u : ℝ, (tempMollifier u : ℂ)).re = ∫ u : ℝ, tempMollifier u := by
                have := Complex.ofRealCLM.integral_comp_comm tempMollifier_integrable
                change (∫ u : ℝ, Complex.ofRealCLM (tempMollifier u)).re = _
                rw [this]; rfl
              have hr := congrArg Complex.re hc
              simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
                zero_mul, sub_zero, hcomm1, hcomm2] at hr
              rw [hr, tempMollifier_integral, mul_one]
            rw [hphi1, mul_inv_cancel₀ hs.ne', one_mul]
        calc ‖bumpAnnulus part ((2 : ℝ) ^ (-(k : ℤ)) • ξ)‖ *
              (‖etaTildeFn part ((2 : ℝ) ^ (-(k : ℤ)) • ξ)‖ *
                ‖∫ r : ℝ, ((s * tempMollifier (s * (t - r)) : ℝ) : ℂ) *
                  fourierTransform (fun y => g (y, r)) ξ‖)
            ≤ (3 * Mη) * (Mηt * Mg) :=
              mul_le_mul (hb_bd _)
                (mul_le_mul (hMηt _) hint_r_bd (norm_nonneg _) hMηt0) (by positivity) (by positivity)
          _ = 3 * Mη * Mηt * Mg := by ring
      · have h0 : etaTildeFn part ((2 : ℝ) ^ (-(k : ℤ)) • ξ) = 0 := by
          unfold etaTildeFn
          have hη0 : part.η ((2 : ℝ) ^ (-(k : ℤ)) • ξ) = 0 := by
            apply eta_eq_zero_of_le_norm part
            rw [norm_two_zpow_smul]
            have hmul : (2 : ℝ) ^ (-(k : ℤ)) * s = 1 := by
              dsimp only [s]; rw [← zpow_add₀ (by norm_num)]; simp
            nlinarith [not_le.mp hξ, show (0 : ℝ) < (2 : ℝ) ^ (-(k : ℤ)) by positivity]
          rw [hη0, map_zero, zero_div]
        rw [h0, norm_zero, zero_mul, mul_zero]
        exact Set.indicator_nonneg (fun _ _ => by positivity) _
  -- Finish by swapping both integrals and applying `htime_conv`
  unfold dualWaveOp tildeHalfWaveOp invFourierTransform
  simp_rw [hFT_stPiece]
  conv_lhs => rw [integral_integral_swap hint_dual]
  conv_rhs => rw [integral_integral_swap hint_tilde]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  dsimp only
  have h1 : (∫ t in Icc (1 : ℝ) 2,
      ePhase (-(t * ‖ξ‖)) * (starRingEnd ℂ (part.η ((2 : ℝ) ^ (-(k : ℤ)) • ξ)) *
        fourierTransform (fun y => g (y, t)) ξ) * ePhase (inner ℝ x ξ)) =
      (starRingEnd ℂ (part.η ((2 : ℝ) ^ (-(k : ℤ)) • ξ)) * ePhase (inner ℝ x ξ)) *
        ∫ t in Icc (1 : ℝ) 2, ePhase (-(t * ‖ξ‖)) * fourierTransform (fun y => g (y, t)) ξ := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Icc fun t _ => by ring
  have h2 : (∫ t in Icc (99 / 100 : ℝ) (201 / 100),
      ePhase (-(t * ‖ξ‖)) * (bumpAnnulus part ((2 : ℝ) ^ (-(k : ℤ)) • ξ) *
        (etaTildeFn part ((2 : ℝ) ^ (-(k : ℤ)) • ξ) *
          ∫ r : ℝ, ((s * tempMollifier (s * (t - r)) : ℝ) : ℂ) *
            fourierTransform (fun y => g (y, r)) ξ)) * ePhase (inner ℝ x ξ)) =
      (bumpAnnulus part ((2 : ℝ) ^ (-(k : ℤ)) • ξ) * etaTildeFn part ((2 : ℝ) ^ (-(k : ℤ)) • ξ) *
        ePhase (inner ℝ x ξ)) *
        ∫ t in Icc (99 / 100 : ℝ) (201 / 100),
          ePhase (-(t * ‖ξ‖)) * ∫ r : ℝ, ((s * tempMollifier (s * (t - r)) : ℝ) : ℂ) *
            fourierTransform (fun y => g (y, r)) ξ := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Icc fun t _ => by ring
  rw [h1, h2, htime_conv ξ]
  -- Now compare `starRingEnd ℂ (part.η ζ)` with `bumpAnnulus part ζ * etaTildeFn part ζ * tempMollifierHat ‖ζ‖`!
  have hsym : bumpAnnulus part ((2 : ℝ) ^ (-(k : ℤ)) • ξ) *
      etaTildeFn part ((2 : ℝ) ^ (-(k : ℤ)) • ξ) * (tempMollifierHat (s⁻¹ * ‖ξ‖) : ℂ) =
      starRingEnd ℂ (part.η ((2 : ℝ) ^ (-(k : ℤ)) • ξ)) := by
    by_cases hη : part.η ((2 : ℝ) ^ (-(k : ℤ)) • ξ) = 0
    · unfold etaTildeFn; rw [hη, map_zero, zero_div, mul_zero, zero_mul]
    · have hsupp_η := part.supp_annulus (subset_tsupport _ (Function.mem_support.mpr hη))
      have hb1 : bumpAnnulus part ((2 : ℝ) ^ (-(k : ℤ)) • ξ) = 1 :=
        bumpAnnulus_eq_one part hsupp_η.1 hsupp_η.2
      have hnorm_eq : ‖(2 : ℝ) ^ (-(k : ℤ)) • ξ‖ = s⁻¹ * ‖ξ‖ := by
        rw [norm_two_zpow_smul]; dsimp only [s]; rw [zpow_neg]
      have hle10 : |s⁻¹ * ‖ξ‖| ≤ 10 := by
        rw [abs_of_nonneg (by positivity), ← hnorm_eq]; linarith [hsupp_η.2]
      have hne0 : (tempMollifierHat (s⁻¹ * ‖ξ‖) : ℂ) ≠ 0 := by
        rw [Complex.ofReal_ne_zero]; linarith [tempMollifierHat_ge_half hle10]
      unfold etaTildeFn
      rw [hb1, one_mul, hnorm_eq, div_mul_cancel₀ _ hne0]
  calc starRingEnd ℂ (part.η ((2 : ℝ) ^ (-(k : ℤ)) • ξ)) * ePhase (inner ℝ x ξ) *
        ∫ t in Icc (1 : ℝ) 2, ePhase (-(t * ‖ξ‖)) * fourierTransform (fun y => g (y, t)) ξ
      = (bumpAnnulus part ((2 : ℝ) ^ (-(k : ℤ)) • ξ) * etaTildeFn part ((2 : ℝ) ^ (-(k : ℤ)) • ξ) *
          (tempMollifierHat (s⁻¹ * ‖ξ‖) : ℂ)) * ePhase (inner ℝ x ξ) *
        ∫ t in Icc (1 : ℝ) 2, ePhase (-(t * ‖ξ‖)) * fourierTransform (fun y => g (y, t)) ξ := by
          rw [hsym]
    _ = _ := by ring

/-! ### Dyadic cubes in `ℝ^{d+1}` (`Space d × ℝ`) and generic maximal dyadic cubes -/

/-- Lattice index for a dyadic cube in `Space d × ℝ ≅ ℝ^{d+1}`. -/
private abbrev STIdx (d : ℕ) := (Fin d → ℤ) × ℤ

/-- Dyadic cube of side `2^{-m}` in `Space d × ℝ` indexed by `(m, ν)`. -/
private def stCube (d : ℕ) (m : ℤ) (ν : STIdx d) : Set (Space d × ℝ) :=
  {z : Space d × ℝ |
    (∀ i : Fin d, (ν.1 i : ℝ) * (2 : ℝ) ^ (-m) ≤ z.1 i ∧ z.1 i < ((ν.1 i : ℝ) + 1) * (2 : ℝ) ^ (-m)) ∧
    ((ν.2 : ℝ) * (2 : ℝ) ^ (-m) ≤ z.2 ∧ z.2 < ((ν.2 : ℝ) + 1) * (2 : ℝ) ^ (-m))}

private def stCubeIdx (d : ℕ) (m : ℤ) (z : Space d × ℝ) : STIdx d :=
  (fun i => ⌊z.1 i * (2 : ℝ) ^ m⌋, ⌊z.2 * (2 : ℝ) ^ m⌋)

private def stCubeCenter (d : ℕ) (m : ℤ) (ν : STIdx d) : Space d × ℝ :=
  ((WithLp.equiv 2 (Fin d → ℝ)).symm (fun i => ((ν.1 i : ℝ) + 1 / 2) * (2 : ℝ) ^ (-m)),
    ((ν.2 : ℝ) + 1 / 2) * (2 : ℝ) ^ (-m))

private lemma mem_stCube_self (d : ℕ) (m : ℤ) (z : Space d × ℝ) :
    z ∈ stCube d m (stCubeIdx d m z) := by
  have h2m : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have h2nm : (0 : ℝ) < (2 : ℝ) ^ (-m) := by positivity
  have hinv : (2 : ℝ) ^ m * (2 : ℝ) ^ (-m) = 1 := by
    rw [← zpow_add₀ (by norm_num), add_neg_cancel, zpow_zero]
  refine ⟨fun i => ?_, ?_⟩
  · dsimp only [stCubeIdx]
    have hlo := Int.floor_le (z.1 i * (2 : ℝ) ^ m)
    have hhi := Int.lt_floor_add_one (z.1 i * (2 : ℝ) ^ m)
    have hz1 : z.1 i * (2 : ℝ) ^ m * (2 : ℝ) ^ (-m) = z.1 i := by rw [mul_assoc, hinv, mul_one]
    exact ⟨by have := mul_le_mul_of_nonneg_right hlo h2nm.le; linarith,
           by have := mul_lt_mul_of_pos_right hhi h2nm; linarith⟩
  · dsimp only [stCubeIdx]
    have hlo := Int.floor_le (z.2 * (2 : ℝ) ^ m)
    have hhi := Int.lt_floor_add_one (z.2 * (2 : ℝ) ^ m)
    have hz2 : z.2 * (2 : ℝ) ^ m * (2 : ℝ) ^ (-m) = z.2 := by rw [mul_assoc, hinv, mul_one]
    exact ⟨by have := mul_le_mul_of_nonneg_right hlo h2nm.le; linarith,
           by have := mul_lt_mul_of_pos_right hhi h2nm; linarith⟩

private lemma stCubeIdx_of_mem {d : ℕ} {m : ℤ} {ν : STIdx d} {z : Space d × ℝ}
    (hz : z ∈ stCube d m ν) : stCubeIdx d m z = ν := by
  have h2m : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hinv : (2 : ℝ) ^ (-m) * (2 : ℝ) ^ m = 1 := by
    rw [← zpow_add₀ (by norm_num), neg_add_cancel, zpow_zero]
  ext i
  · dsimp only [stCubeIdx]
    rw [Int.floor_eq_iff]
    have h1 := (hz.1 i).1
    have h2 := (hz.1 i).2
    exact ⟨by have := mul_le_mul_of_nonneg_right h1 h2m.le; rw [mul_assoc, hinv, mul_one] at this; exact this,
           by have := mul_lt_mul_of_pos_right h2 h2m; rw [mul_assoc, hinv, mul_one] at this; exact this⟩
  · dsimp only [stCubeIdx]
    rw [Int.floor_eq_iff]
    have h1 := hz.2.1
    have h2 := hz.2.2
    exact ⟨by have := mul_le_mul_of_nonneg_right h1 h2m.le; rw [mul_assoc, hinv, mul_one] at this; exact this,
           by have := mul_lt_mul_of_pos_right h2 h2m; rw [mul_assoc, hinv, mul_one] at this; exact this⟩

private lemma stCube_disjoint_of_ne {d : ℕ} {m : ℤ} {ν₁ ν₂ : STIdx d} (h : ν₁ ≠ ν₂) :
    Disjoint (stCube d m ν₁) (stCube d m ν₂) := by
  rw [Set.disjoint_left]
  intro z h1 h2
  exact h ((stCubeIdx_of_mem h1).symm.trans (stCubeIdx_of_mem h2))

private lemma stCube_eq_prod (d : ℕ) (m : ℤ) (ν : STIdx d) :
    stCube d m ν =
      ((@WithLp.ofLp 2 (Fin d → ℝ)) ⁻¹'
        Set.univ.pi (fun i : Fin d => Ico ((ν.1 i : ℝ) * (2 : ℝ) ^ (-m)) (((ν.1 i : ℝ) + 1) * (2 : ℝ) ^ (-m)))) ×ˢ
      Ico ((ν.2 : ℝ) * (2 : ℝ) ^ (-m)) (((ν.2 : ℝ) + 1) * (2 : ℝ) ^ (-m)) := by
  ext ⟨x, t⟩
  simp [stCube, Set.mem_prod, Set.mem_pi, Set.mem_Ico]

private lemma stCube_measurableSet (d : ℕ) (m : ℤ) (ν : STIdx d) :
    MeasurableSet (stCube d m ν) := by
  rw [stCube_eq_prod]
  refine (MeasurableSet.preimage (MeasurableSet.univ_pi fun _ => measurableSet_Ico)
    (PiLp.continuous_ofLp 2 (fun _ : Fin d => ℝ)).measurable).prod measurableSet_Ico

private lemma volume_stCube (d : ℕ) (m : ℤ) (ν : STIdx d) :
    (volume.prod volume) (stCube d m ν) = ENNReal.ofReal (((2 : ℝ) ^ (-m)) ^ (d + 1)) := by
  rw [stCube_eq_prod, Measure.prod_prod]
  have hmp := PiLp.volume_preserving_ofLp (Fin d)
  rw [hmp.measure_preimage (MeasurableSet.univ_pi fun _ => measurableSet_Ico).nullMeasurableSet,
    MeasureTheory.volume_pi_pi]
  have hlen : ∀ a : ℤ, ((a : ℝ) + 1) * (2 : ℝ) ^ (-m) - (a : ℝ) * (2 : ℝ) ^ (-m) = (2 : ℝ) ^ (-m) := by
    intro a; ring
  simp only [Real.volume_Ico, hlen, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity), pow_succ]

private lemma stCube_subset_of_le_of_inter {d : ℕ} {m₁ m₂ : ℤ} {ν₁ ν₂ : STIdx d}
    (hle : m₁ ≤ m₂) {z : Space d × ℝ} (h1 : z ∈ stCube d m₁ ν₁) (h2 : z ∈ stCube d m₂ ν₂) :
    stCube d m₂ ν₂ ⊆ stCube d m₁ ν₁ := by
  have hk_nn : 0 ≤ m₂ - m₁ := by omega
  let k : ℕ := (m₂ - m₁).toNat
  have hk_eq : (k : ℤ) = m₂ - m₁ := Int.toNat_of_nonneg hk_nn
  have hscale : (2 : ℝ) ^ (-m₁) = ((2 ^ k : ℕ) : ℝ) * (2 : ℝ) ^ (-m₂) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast, ← zpow_add₀ (by norm_num)]
    congr 1; omega
  have h1d : ∀ (a b : ℤ) (x y : ℝ),
      (a : ℝ) * (2 : ℝ) ^ (-m₁) ≤ x ∧ x < ((a : ℝ) + 1) * (2 : ℝ) ^ (-m₁) →
      (b : ℝ) * (2 : ℝ) ^ (-m₂) ≤ x ∧ x < ((b : ℝ) + 1) * (2 : ℝ) ^ (-m₂) →
      (b : ℝ) * (2 : ℝ) ^ (-m₂) ≤ y ∧ y < ((b : ℝ) + 1) * (2 : ℝ) ^ (-m₂) →
      (a : ℝ) * (2 : ℝ) ^ (-m₁) ≤ y ∧ y < ((a : ℝ) + 1) * (2 : ℝ) ^ (-m₁) := by
    intro a b x y hx1 hx2 hy2
    have h2nm2 : (0 : ℝ) < (2 : ℝ) ^ (-m₂) := by positivity
    rw [hscale] at hx1 ⊢
    have hlo_int : a * (2 ^ k : ℤ) ≤ b := by
      have hlt : ((a * (2 ^ k : ℤ) : ℤ) : ℝ) < ((b + 1 : ℤ) : ℝ) := by
        push_cast
        have h1' : (a : ℝ) * ((2 ^ k : ℕ) : ℝ) * (2 : ℝ) ^ (-m₂) < ((b : ℝ) + 1) * (2 : ℝ) ^ (-m₂) := by
          linarith [hx1.1, hx2.2]
        have := (mul_lt_mul_iff_left₀ h2nm2).mp h1'
        simpa using this
      exact Int.le_of_lt_add_one (Int.cast_lt.mp hlt)
    have hhi_int : b + 1 ≤ (a + 1) * (2 ^ k : ℤ) := by
      have hlt : (b : ℝ) < (((a + 1) * (2 ^ k : ℤ) : ℤ) : ℝ) := by
        push_cast
        have h2' : (b : ℝ) * (2 : ℝ) ^ (-m₂) < ((a : ℝ) + 1) * ((2 ^ k : ℕ) : ℝ) * (2 : ℝ) ^ (-m₂) := by
          linarith [hx2.1, hx1.2]
        have := (mul_lt_mul_iff_left₀ h2nm2).mp h2'
        simpa using this
      exact Int.add_one_le_iff.mpr (Int.cast_lt.mp hlt)
    have hlo_r : (a : ℝ) * ((2 ^ k : ℕ) : ℝ) ≤ (b : ℝ) := by exact_mod_cast hlo_int
    have hhi_r : (b : ℝ) + 1 ≤ ((a : ℝ) + 1) * ((2 ^ k : ℕ) : ℝ) := by exact_mod_cast hhi_int
    exact ⟨by nlinarith [mul_le_mul_of_nonneg_right hlo_r h2nm2.le, hy2.1],
           by nlinarith [mul_le_mul_of_nonneg_right hhi_r h2nm2.le, hy2.2]⟩
  intro w hw
  exact ⟨fun i => h1d (ν₁.1 i) (ν₂.1 i) (z.1 i) (w.1 i) (h1.1 i) (h2.1 i) (hw.1 i),
         h1d ν₁.2 ν₂.2 z.2 w.2 h1.2 h2.2 hw.2⟩

/-- Generic maximal dyadic cube predicate: `P m ν` holds and no strictly larger dyadic cube
containing `stCube d m ν` satisfies `P`. -/
private def IsMaxCube {d : ℕ} (P : ℤ → STIdx d → Prop) (m : ℤ) (ν : STIdx d) : Prop :=
  P m ν ∧ ∀ m' : ℤ, m' < m → ∀ ν' : STIdx d, stCube d m ν ⊆ stCube d m' ν' → ¬ P m' ν'

private lemma isMaxCube_disjoint {d : ℕ} {P : ℤ → STIdx d → Prop}
    {m₁ m₂ : ℤ} {ν₁ ν₂ : STIdx d}
    (h1 : IsMaxCube P m₁ ν₁) (h2 : IsMaxCube P m₂ ν₂)
    (hne : (m₁, ν₁) ≠ (m₂, ν₂)) :
    Disjoint (stCube d m₁ ν₁) (stCube d m₂ ν₂) := by
  rw [Set.disjoint_left]
  intro z hz1 hz2
  rcases lt_trichotomy m₁ m₂ with hlt | heq | hgt
  · exact h2.2 m₁ hlt ν₁ (stCube_subset_of_le_of_inter hlt.le hz1 hz2) h1.1
  · subst heq
    have hν : ν₁ = ν₂ := (stCubeIdx_of_mem hz1).symm.trans (stCubeIdx_of_mem hz2)
    exact hne (by rw [hν])
  · exact h1.2 m₂ hgt ν₂ (stCube_subset_of_le_of_inter hgt.le hz2 hz1) h2.1

private lemma exists_unique_maxCube_containing {d : ℕ} {P : ℤ → STIdx d → Prop}
    {m₀ : ℤ} (hno : ∀ m : ℤ, m ≤ m₀ → ∀ ν : STIdx d, ¬ P m ν)
    {m : ℤ} {ν : STIdx d} (hP : P m ν) :
    ∃! p : ℤ × STIdx d, p.1 ≤ m ∧ stCube d m ν ⊆ stCube d p.1 p.2 ∧ IsMaxCube P p.1 p.2 := by
  have hm_gt : m₀ < m := by
    by_contra h; exact hno m (not_lt.mp h) ν hP
  -- Find minimal `m' ∈ (m₀, m]` such that the unique scale-`m'` ancestor of `(m, ν)` satisfies `P`
  let z0 : Space d × ℝ := stCubeCenter d m ν
  have hz0 : z0 ∈ stCube d m ν := by
    have h2nm : (0 : ℝ) < (2 : ℝ) ^ (-m) := by positivity
    refine ⟨fun i => ?_, ?_⟩
    · change ((ν.1 i : ℝ) * (2 : ℝ) ^ (-m) ≤ ((ν.1 i : ℝ) + 1 / 2) * (2 : ℝ) ^ (-m) ∧
        ((ν.1 i : ℝ) + 1 / 2) * (2 : ℝ) ^ (-m) < ((ν.1 i : ℝ) + 1) * (2 : ℝ) ^ (-m))
      exact ⟨by nlinarith, by nlinarith⟩
    · simp only [z0, stCubeCenter]
      exact ⟨by nlinarith, by nlinarith⟩
  have hex_nat : ∃ k : ℕ, P (m₀ + 1 + (k : ℤ)) (stCubeIdx d (m₀ + 1 + (k : ℤ)) z0) := by
    refine ⟨(m - (m₀ + 1)).toNat, ?_⟩
    have hm_eq : m₀ + 1 + ((m - (m₀ + 1)).toNat : ℤ) = m := by omega
    rw [hm_eq, stCubeIdx_of_mem hz0]; exact hP
  classical
  let kmin : ℕ := Nat.find hex_nat
  let m' : ℤ := m₀ + 1 + (kmin : ℤ)
  let ν' : STIdx d := stCubeIdx d m' z0
  have hPm' : P m' ν' := Nat.find_spec hex_nat
  have hm'_le : m' ≤ m := by
    have h1 : kmin ≤ (m - (m₀ + 1)).toNat := Nat.find_min' hex_nat (by
      have hm_eq : m₀ + 1 + ((m - (m₀ + 1)).toNat : ℤ) = m := by omega
      rw [hm_eq, stCubeIdx_of_mem hz0]; exact hP)
    omega
  have hsub : stCube d m ν ⊆ stCube d m' ν' :=
    stCube_subset_of_le_of_inter hm'_le (mem_stCube_self d m' z0) hz0
  have hmax : IsMaxCube P m' ν' := by
    refine ⟨hPm', fun m'' hm'' ν'' hsub'' hPm'' => ?_⟩
    by_cases hle0 : m'' ≤ m₀
    · exact hno m'' hle0 ν'' hPm''
    · have hm''_gt : m₀ < m'' := not_le.mp hle0
      have hz0_in : z0 ∈ stCube d m'' ν'' := hsub'' (hsub hz0)
      have hν''_eq : ν'' = stCubeIdx d m'' z0 := (stCubeIdx_of_mem hz0_in).symm
      let k'' : ℕ := (m'' - (m₀ + 1)).toNat
      have hk''_lt : k'' < kmin := by omega
      have hm''_eq : m₀ + 1 + (k'' : ℤ) = m'' := by omega
      have hcontr := Nat.find_min hex_nat hk''_lt
      rw [hm''_eq, ← hν''_eq] at hcontr
      exact hcontr hPm''
  refine ⟨(m', ν'), ⟨hm'_le, hsub, hmax⟩, ?_⟩
  rintro ⟨m₁, ν₁⟩ ⟨_, hsub₁, hmax₁⟩
  by_contra hne
  have hdisj := isMaxCube_disjoint hmax₁ hmax hne
  exact Set.disjoint_left.mp hdisj (hsub₁ hz0) (hsub hz0)

/-! ### Space-time square function `S(g)` and Lemma 8.1 (Strong `(2, 2)` and Weak `(1, 1)`) -/

/-- Squared `L²` average of `g_k` on the dyadic cube `stCube d k ν`. -/
private def stCubeAvgSq {d : ℕ} (part : RadialDyadicPartition d) (k : ℕ)
    (g : Space d × ℝ → ℂ) (ν : STIdx d) : ℝ≥0∞ :=
  ((volume.prod volume) (stCube d (k : ℤ) ν))⁻¹ *
    ∫⁻ w in stCube d (k : ℤ) ν, ‖stPiece part k g w‖ₑ ^ (2 : ℝ) ∂(volume.prod volume)

/-- Squared space-time square function `S(g)(x, t)²`. -/
private def stSqFnSq {d : ℕ} (part : RadialDyadicPartition d)
    (g : Space d × ℝ → ℂ) (z : Space d × ℝ) : ℝ≥0∞ :=
  ∑' k : ℕ, stCubeAvgSq part (k + 1) g (stCubeIdx d ((k + 1 : ℕ) : ℤ) z)

/-- Space-time square function `S(g)(x, t) = (S(g)²)^{1/2}` taking values in `ℝ≥0∞`. -/
private def stSqFn {d : ℕ} (part : RadialDyadicPartition d)
    (g : Space d × ℝ → ℂ) (z : Space d × ℝ) : ℝ≥0∞ :=
  (stSqFnSq part g z) ^ (1 / 2 : ℝ)

private lemma measurable_stCubeIdx (d : ℕ) (m : ℤ) :
    Measurable (stCubeIdx d m) := by
  intro s _
  rw [← Set.biUnion_of_singleton s, Set.preimage_iUnion₂]
  refine MeasurableSet.biUnion (Set.to_countable s) fun ν _ => ?_
  have hpre : stCubeIdx d m ⁻¹' {ν} = stCube d m ν := by
    ext z; simp only [Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨fun h => h ▸ mem_stCube_self d m z, stCubeIdx_of_mem⟩
  rw [hpre]
  exact stCube_measurableSet d m ν

private lemma measurable_stSqFnSq {d : ℕ} (part : RadialDyadicPartition d) (g : Space d × ℝ → ℂ) :
    Measurable (stSqFnSq part g) := by
  have hm_k : ∀ k : ℕ, Measurable fun z : Space d × ℝ =>
      stCubeAvgSq part (k + 1) g (stCubeIdx d ((k + 1 : ℕ) : ℤ) z) := fun k =>
    (measurable_of_countable (stCubeAvgSq part (k + 1) g)).comp (measurable_stCubeIdx d ((k + 1 : ℕ) : ℤ))
  have heq : stSqFnSq part g = fun z => ⨆ n : ℕ, ∑ k ∈ Finset.range n,
      stCubeAvgSq part (k + 1) g (stCubeIdx d ((k + 1 : ℕ) : ℤ) z) := by
    funext z; exact ENNReal.tsum_eq_iSup_nat
  rw [heq]
  exact Measurable.iSup fun n => Finset.measurable_sum _ fun k _ => hm_k k

private lemma measurable_stSqFn {d : ℕ} (part : RadialDyadicPartition d) (g : Space d × ℝ → ℂ) :
    Measurable (stSqFn part g) :=
  (measurable_stSqFnSq part g).pow_const (1 / 2 : ℝ)

private lemma lintegral_stSqFnSq_eq {d : ℕ} (part : RadialDyadicPartition d) (g : Space d × ℝ → ℂ) :
    ∫⁻ z : Space d × ℝ, stSqFnSq part g z ∂(volume.prod volume) =
      ∑' k : ℕ, ∫⁻ w : Space d × ℝ, ‖stPiece part (k + 1) g w‖ₑ ^ (2 : ℝ) ∂(volume.prod volume) := by
  have hm_k : ∀ k : ℕ, Measurable fun z : Space d × ℝ =>
      stCubeAvgSq part (k + 1) g (stCubeIdx d ((k + 1 : ℕ) : ℤ) z) := fun k =>
    (measurable_of_countable (stCubeAvgSq part (k + 1) g)).comp (measurable_stCubeIdx d ((k + 1 : ℕ) : ℤ))
  unfold stSqFnSq
  rw [lintegral_tsum fun k => (hm_k k).aemeasurable]
  congr 1; funext k
  have huniv : (Set.univ : Set (Space d × ℝ)) = ⋃ ν : STIdx d, stCube d ((k + 1 : ℕ) : ℤ) ν := by
    ext z; simp only [Set.mem_univ, Set.mem_iUnion, true_iff]
    exact ⟨stCubeIdx d ((k + 1 : ℕ) : ℤ) z, mem_stCube_self d _ z⟩
  have hdisj : Pairwise (Function.onFun Disjoint (stCube d ((k + 1 : ℕ) : ℤ))) :=
    fun _ _ h => stCube_disjoint_of_ne h
  have hmeas : ∀ ν : STIdx d, MeasurableSet (stCube d ((k + 1 : ℕ) : ℤ) ν) :=
    fun ν => stCube_measurableSet d _ ν
  calc ∫⁻ z : Space d × ℝ, stCubeAvgSq part (k + 1) g (stCubeIdx d ((k + 1 : ℕ) : ℤ) z)
        ∂(volume.prod volume)
      = ∫⁻ z in (Set.univ : Set (Space d × ℝ)),
          stCubeAvgSq part (k + 1) g (stCubeIdx d ((k + 1 : ℕ) : ℤ) z) ∂(volume.prod volume) := by
        rw [Measure.restrict_univ]
    _ = ∑' ν : STIdx d, ∫⁻ z in stCube d ((k + 1 : ℕ) : ℤ) ν,
          stCubeAvgSq part (k + 1) g (stCubeIdx d ((k + 1 : ℕ) : ℤ) z) ∂(volume.prod volume) := by
        rw [huniv, lintegral_iUnion hmeas hdisj]
    _ = ∑' ν : STIdx d, ∫⁻ w in stCube d ((k + 1 : ℕ) : ℤ) ν,
          ‖stPiece part (k + 1) g w‖ₑ ^ (2 : ℝ) ∂(volume.prod volume) := by
        congr 1; funext ν
        have hconst : ∫⁻ z in stCube d ((k + 1 : ℕ) : ℤ) ν,
            stCubeAvgSq part (k + 1) g (stCubeIdx d ((k + 1 : ℕ) : ℤ) z) ∂(volume.prod volume) =
            stCubeAvgSq part (k + 1) g ν * (volume.prod volume) (stCube d ((k + 1 : ℕ) : ℤ) ν) := by
          rw [setLIntegral_congr_fun (hmeas ν) (fun z hz => by rw [stCubeIdx_of_mem hz]),
            setLIntegral_const]
        rw [hconst]
        unfold stCubeAvgSq
        have hvol_ne0 : (volume.prod volume) (stCube d ((k + 1 : ℕ) : ℤ) ν) ≠ 0 := by
          rw [volume_stCube]; exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
        have hvol_netop : (volume.prod volume) (stCube d ((k + 1 : ℕ) : ℤ) ν) ≠ ⊤ := by
          rw [volume_stCube]; exact ENNReal.ofReal_ne_top
        rw [mul_comm, ← mul_assoc, ENNReal.mul_inv_cancel hvol_ne0 hvol_netop, one_mul]
    _ = ∫⁻ w : Space d × ℝ, ‖stPiece part (k + 1) g w‖ₑ ^ (2 : ℝ) ∂(volume.prod volume) := by
        rw [← lintegral_iUnion hmeas hdisj, ← huniv, Measure.restrict_univ]

/-- Spatial Plancherel `L² → ℓ²(L²)` bound for `avgOp (etaTildeKernel part) (2^{-(k+1)})`. -/
private lemma uniform_L2_sq_bound_etaTilde (d : ℕ) (part : RadialDyadicPartition d) :
    ∃ B : ℝ, 0 < B ∧ ∀ (h : Space d → ℂ), StronglyMeasurable h → MemLp h 2 volume →
      ∑' k : ℕ, ∫⁻ x : Space d,
          ‖avgOp (fun y => etaTildeKernel part y) ((2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ))) h x‖ₑ ^ (2 : ℝ) ≤
        ENNReal.ofReal B * ∫⁻ x : Space d, ‖h x‖ₑ ^ (2 : ℝ) := by
  let K : SchwartzMap (Space d) ℂ := etaTildeKernel part
  let ηt : SchwartzMap (Space d) ℂ := etaTildeSchwartz part
  obtain ⟨Mη, hMη⟩ := (etaTildeFn_props part).1.continuous.bounded_above_of_compact_support
    (etaTildeFn_props part).2
  have hMη0 : 0 ≤ Mη := (norm_nonneg _).trans (hMη 0)
  have hoverlap : ∀ (N : ℕ) (ξ : Space d),
      ∑ k ∈ Finset.range N, ‖ηt ((2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) • ξ)‖ ^ 2 ≤ 2 * Mη ^ 2 := by
    intro N ξ
    let S := (Finset.range N).filter fun k => ηt ((2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) • ξ) ≠ 0
    have hcard : S.card ≤ 2 := by
      by_contra hgt
      have h3 : 3 ≤ S.card := by omega
      have hne : S.Nonempty := Finset.card_pos.mp (by omega)
      let kmin := S.min' hne
      let kmax := S.max' hne
      have hdiff : kmin + 2 ≤ kmax := by
        have hsub : S ⊆ Finset.Icc kmin kmax := fun k hk =>
          Finset.mem_Icc.mpr ⟨Finset.min'_le S k hk, Finset.le_max' S k hk⟩
        have hc := Finset.card_le_card hsub
        rw [Nat.card_Icc] at hc; omega
      have hsupp_of : ∀ k ∈ S, (1 / 2 : ℝ) < (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) * ‖ξ‖ ∧
          (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) * ‖ξ‖ < 2 := by
        intro k hk
        have hne' := (Finset.mem_filter.mp hk).2
        have hηne : part.η ((2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) • ξ) ≠ 0 := by
          intro hz; apply hne'
          show etaTildeFn part _ = 0
          unfold etaTildeFn; rw [hz, map_zero, zero_div]
        have hs := part.supp_annulus (subset_tsupport _ (Function.mem_support.mpr hηne))
        simpa [norm_two_zpow_smul] using hs
      have hlo := (hsupp_of kmax (Finset.max'_mem S hne)).1
      have hhi := (hsupp_of kmin (Finset.min'_mem S hne)).2
      have h4 : (2 : ℝ) ^ (-((kmax + 1 : ℕ) : ℤ)) * 4 ≤ (2 : ℝ) ^ (-((kmin + 1 : ℕ) : ℤ)) := by
        have h4eq : (4 : ℝ) = (2 : ℝ) ^ (2 : ℤ) := by norm_num
        rw [h4eq, ← zpow_add₀ (by norm_num)]
        exact zpow_le_zpow_right₀ (by norm_num) (by omega)
      nlinarith [norm_nonneg ξ]
    calc ∑ k ∈ Finset.range N, ‖ηt ((2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) • ξ)‖ ^ 2
        = ∑ k ∈ S, ‖ηt ((2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) • ξ)‖ ^ 2 := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun k _ => ?_
          split_ifs with hne
          · rfl
          · push Not at hne; rw [hne, norm_zero, zero_pow two_ne_zero]
      _ ≤ ∑ _k ∈ S, Mη ^ 2 := Finset.sum_le_sum fun k _ =>
          pow_le_pow_left₀ (norm_nonneg _) (hMη _) 2
      _ = (S.card : ℝ) * Mη ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 2 * Mη ^ 2 := by
          have hc : (S.card : ℝ) ≤ 2 := by exact_mod_cast hcard
          gcongr
  set B0 : ℝ := 2 * Mη ^ 2 + 1 with hB0
  have hschwartz : ∀ (N : ℕ) (φ : SchwartzMap (Space d) ℂ),
      ∑ k ∈ Finset.range N,
        ∫⁻ x : Space d, ‖avgOp (fun y => K y) ((2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ))) (fun x => φ x) x‖ₑ ^ (2 : ℝ) ≤
        ENNReal.ofReal B0 * ∫⁻ x : Space d, ‖φ x‖ₑ ^ (2 : ℝ) := by
    intro N φ
    have hterm_eq : ∀ k : ℕ,
        ∫⁻ x : Space d, ‖avgOp (fun y => K y) ((2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ))) (fun x => φ x) x‖ₑ ^ (2 : ℝ) =
        ENNReal.ofReal (∫ ξ : Space d,
          ‖ηt ((2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) • ξ)‖ ^ 2 *
            ‖(FourierTransform.fourier φ : SchwartzMap (Space d) ℂ) ξ‖ ^ 2) := by
      intro k
      let r : ℝ := (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ))
      have hψ_cpt : HasCompactSupport (fun ξ : Space d =>
          ηt (r • ξ) * (FourierTransform.fourier φ : SchwartzMap (Space d) ℂ) ξ) := by
        have hr0 : r ≠ 0 := by positivity
        refine HasCompactSupport.of_support_subset_isCompact
          (isCompact_closedBall (0 : Space d) (2 * r⁻¹)) fun ξ hξ => ?_
        rw [mem_closedBall_zero_iff]
        by_contra hgt
        refine Function.mem_support.mp hξ ?_
        have hnorm : 2 ≤ ‖r • ξ‖ := by
          rw [norm_smul, Real.norm_of_nonneg (by positivity)]
          have h1 : 2 * r⁻¹ < ‖ξ‖ := not_le.mp hgt
          have h2 : r * (2 * r⁻¹) ≤ r * ‖ξ‖ := mul_le_mul_of_nonneg_left h1.le (by positivity)
          have h3 : r * (2 * r⁻¹) = 2 := by field_simp
          linarith
        have h0 : ηt (r • ξ) = 0 := by
          show etaTildeFn part (r • ξ) = 0
          unfold etaTildeFn; rw [eta_eq_zero_of_le_norm part hnorm, map_zero, zero_div]
        rw [h0, zero_mul]
      have hψ_sm : ContDiff ℝ (∞ : WithTop ℕ∞) (fun ξ : Space d =>
          ηt (r • ξ) * (FourierTransform.fourier φ : SchwartzMap (Space d) ℂ) ξ) :=
        ((ηt.smooth ⊤).comp (contDiff_const_smul r)).mul ((FourierTransform.fourier φ).smooth ⊤)
      let Ψ : SchwartzMap (Space d) ℂ := hψ_cpt.toSchwartzMap hψ_sm
      have havg_eq : avgOp (fun y => K y) r (fun x => φ x) =
          fun x => (FourierTransformInv.fourierInv Ψ : SchwartzMap (Space d) ℂ) x := by
        funext x
        have hG_int : Integrable (fun ξ : Space d => fourierTransform (fun y => φ y) ξ) volume := by
          obtain ⟨g, hg⟩ := exists_schwartz_fourierTransform φ
          exact g.integrable.congr (Filter.Eventually.of_forall fun ξ => (hg ξ).symm)
        have hG_sm : StronglyMeasurable (fun ξ : Space d => fourierTransform (fun y => φ y) ξ) :=
          stronglyMeasurable_fourierTransform_schwartz φ
        have hinv_eq : invFourierTransform (fun ξ : Space d => fourierTransform (fun y => φ y) ξ) =
            fun y => φ y := by
          funext y
          rw [invFourierTransform_eq]
          have hfc : (fun ξ => fourierTransform (fun y => φ y) ξ) =
              fun ξ => (FourierTransform.fourier φ : SchwartzMap (Space d) ℂ) ξ := by
            funext ξ; rw [fourierTransform_eq]; exact (congrFun (SchwartzMap.fourier_coe φ) ξ).symm
          rw [hfc]
          have h1 := congrFun (SchwartzMap.fourierInv_coe (FourierTransform.fourier φ)) y
          rw [← h1, FourierTransform.fourierInv_fourier_eq]
        rw [← hinv_eq, ← invFourierTransform_mul_eq_avgOp K r hG_int x]
        have hsym_eq : (fun ξ : Space d => fourierTransform (fun y => K y) (r • ξ) *
            fourierTransform (fun y => φ y) ξ) = fun ξ => Ψ ξ := by
          funext ξ
          have hft : fourierTransform (fun y => K y) (r • ξ) = ηt (r • ξ) :=
            fourierTransform_fourierInv ηt (r • ξ)
          rw [hft, fourierTransform_eq]
          have hfc := congrFun (SchwartzMap.fourier_coe φ) ξ
          rw [← hfc]; rfl
        rw [hsym_eq, invFourierTransform_eq]
        exact (congrFun (SchwartzMap.fourierInv_coe Ψ) x).symm
      rw [havg_eq]
      have hint_sq : Integrable (fun x : Space d =>
          ‖(FourierTransformInv.fourierInv Ψ : SchwartzMap (Space d) ℂ) x‖ ^ 2) volume := by
        have hmem := (FourierTransformInv.fourierInv Ψ).memLp (p := 2) (by norm_num) (μ := volume)
        simpa [Real.rpow_two] using hmem.integrable_norm_rpow (by norm_num) (by norm_num)
      have hlin_eq : ∫⁻ x : Space d,
          ‖(FourierTransformInv.fourierInv Ψ : SchwartzMap (Space d) ℂ) x‖ₑ ^ (2 : ℝ) =
          ENNReal.ofReal (∫ x : Space d,
            ‖(FourierTransformInv.fourierInv Ψ : SchwartzMap (Space d) ℂ) x‖ ^ 2) := by
        rw [ofReal_integral_eq_lintegral_ofReal hint_sq (Filter.Eventually.of_forall fun _ => sq_nonneg _)]
        refine lintegral_congr fun x => ?_
        rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num), Real.rpow_two]
      rw [hlin_eq, SchwartzMap.integral_norm_sq_fourierInv Ψ]
      congr 1
      refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
      show ‖ηt (r • ξ) * (FourierTransform.fourier φ : SchwartzMap (Space d) ℂ) ξ‖ ^ 2 = _
      rw [norm_mul, mul_pow]
    simp_rw [hterm_eq]
    have hphi_sq : Integrable (fun ξ : Space d =>
        ‖(FourierTransform.fourier φ : SchwartzMap (Space d) ℂ) ξ‖ ^ 2) volume := by
      have hmem := (FourierTransform.fourier φ).memLp (p := 2) (by norm_num) (μ := volume)
      simpa [Real.rpow_two] using hmem.integrable_norm_rpow (by norm_num) (by norm_num)
    have hfi : ∀ k : ℕ, Integrable (fun ξ : Space d =>
        ‖ηt ((2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) • ξ)‖ ^ 2 *
          ‖(FourierTransform.fourier φ : SchwartzMap (Space d) ℂ) ξ‖ ^ 2) volume := fun k =>
      (hphi_sq.const_mul (Mη ^ 2)).mono' (by fun_prop) (Filter.Eventually.of_forall fun ξ => by
        rw [Real.norm_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hMη _) 2) (sq_nonneg _))
    rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ => integral_nonneg fun _ => by positivity),
      ← integral_finsetSum _ fun k _ => hfi k]
    have hle_real : (∫ ξ : Space d, ∑ k ∈ Finset.range N,
        ‖ηt ((2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) • ξ)‖ ^ 2 *
          ‖(FourierTransform.fourier φ : SchwartzMap (Space d) ℂ) ξ‖ ^ 2) ≤
        B0 * ∫ x : Space d, ‖φ x‖ ^ 2 := by
      rw [← SchwartzMap.integral_norm_sq_fourier φ, ← integral_const_mul]
      refine integral_mono (integrable_finsetSum _ fun k _ => hfi k) (hphi_sq.const_mul B0) fun ξ => ?_
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right ((hoverlap N ξ).trans (by linarith)) (sq_nonneg _)
    refine (ENNReal.ofReal_le_ofReal hle_real).trans (le_of_eq ?_)
    have hphi_int : Integrable (fun x : Space d => ‖φ x‖ ^ 2) volume := by
      have hmem := φ.memLp (p := 2) (by norm_num) (μ := volume)
      simpa [Real.rpow_two] using hmem.integrable_norm_rpow (by norm_num) (by norm_num)
    rw [ENNReal.ofReal_mul (by positivity),
      ofReal_integral_eq_lintegral_ofReal hphi_int (Filter.Eventually.of_forall fun _ => sq_nonneg _)]
    congr 1; refine lintegral_congr fun x => ?_
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num), Real.rpow_two]
  -- Extend from Schwartz functions to any `StronglyMeasurable` `h ∈ L²`
  have hK_lt : ∫⁻ y : Space d, ‖K y‖ₑ < ⊤ := lintegral_enorm_schwartz_lt_top K
  set A : ℝ := (∫⁻ y : Space d, ‖K y‖ₑ).toReal + 1 with hA
  have hA_pos : 0 < A := by positivity
  have hA_bd : ∫⁻ y : Space d, ‖K y‖ₑ ≤ ENNReal.ofReal A := by
    rw [← ENNReal.ofReal_toReal hK_lt.ne]; exact ENNReal.ofReal_le_ofReal (by linarith)
  have eLpNorm_two_rpow_two : ∀ {F : Space d → ℂ}, StronglyMeasurable F →
      eLpNorm F 2 volume ^ (2 : ℝ) = ∫⁻ x : Space d, ‖F x‖ₑ ^ (2 : ℝ) := fun hF => by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hF.aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat, one_div]
    rw [← ENNReal.rpow_mul, inv_mul_cancel₀ (by norm_num), ENNReal.rpow_one]
  refine ⟨2 * B0, by positivity, fun h hh_sm hh => ?_⟩
  refine ENNReal.tsum_le_of_sum_range_le fun N => ?_
  have hfin : ∀ ε : ℝ, 0 < ε →
      ∑ k ∈ Finset.range N,
        ∫⁻ x : Space d, ‖avgOp (fun y => K y) ((2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ))) h x‖ₑ ^ (2 : ℝ) ≤
        ENNReal.ofReal (2 * B0) * (∫⁻ x : Space d, ‖h x‖ₑ ^ (2 : ℝ)) + ENNReal.ofReal ε := by
    intro ε hε
    set Nh : ℝ := (eLpNorm h 2 volume).toReal with hNh
    have hNh_lt : eLpNorm h 2 volume < ⊤ := hh.eLpNorm_lt_top
    have hNh0 : 0 ≤ Nh := ENNReal.toReal_nonneg
    set Mcoeff : ℝ := 2 * B0 * (2 * Nh + 1) + 2 * (N : ℝ) * A ^ 2 + 1 with hMcoeff
    have hMcoeff_pos : 0 < Mcoeff := by positivity
    set δ : ℝ := min 1 (ε / Mcoeff) with hδ
    have hδ_pos : 0 < δ := lt_min one_pos (div_pos hε hMcoeff_pos)
    obtain ⟨g0, hg0_cpt, hg0_sm, hg0_approx⟩ :=
      hh.exist_eLpNorm_sub_le (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) (by norm_num : (1 : ℝ≥0∞) ≤ 2) hδ_pos
    let φ : SchwartzMap (Space d) ℂ := hg0_cpt.toSchwartzMap hg0_sm
    have hdiff_sm : StronglyMeasurable (h - fun x => φ x) := hh_sm.sub φ.continuous.stronglyMeasurable
    have hdiff_mem : MemLp (h - fun x => φ x) 2 volume := hh.sub (φ.memLp (p := 2) (by norm_num) (μ := volume))
    have h2eq : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
    have hsplit : ∀ (k : ℕ) (x : Space d),
        ‖avgOp (fun y => K y) ((2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ))) h x‖ₑ ^ (2 : ℝ) ≤
        2 * ‖avgOp (fun y => K y) ((2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ))) (fun x => φ x) x‖ₑ ^ (2 : ℝ) +
        2 * ‖avgOp (fun y => K y) ((2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ))) (h - fun x => φ x) x‖ₑ ^ (2 : ℝ) := by
      intro k x
      let r : ℝ := (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ))
      have hrpos : 0 < r := by positivity
      have hint1 : Integrable (fun y : Space d => K y * φ (x - r • y)) volume := by
        obtain ⟨Mφ, hMφ⟩ := φ.continuous.bounded_above_of_compact_support hg0_cpt
        exact K.integrable.mul_bdd (c := Mφ) (φ.continuous.comp (by fun_prop)).aestronglyMeasurable
          (Filter.Eventually.of_forall fun y => hMφ _)
      have hint2 : Integrable (fun y : Space d => K y * (h - fun z => φ z) (x - r • y)) volume := by
        have hK2 : MemLp (fun y : Space d => K y) 2 volume := K.memLp (p := 2) (by norm_num) (μ := volume)
        have hshift_sm : StronglyMeasurable (fun y : Space d => (h - fun z => φ z) (x - r • y)) :=
          hdiff_sm.comp_measurable (by fun_prop)
        have hshift : MemLp (fun y : Space d => (h - fun z => φ z) (x - r • y)) 2 volume := by
          rw [memLp_iff_eLpNorm_of_pos (by norm_num),
            eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hshift_sm.aestronglyMeasurable]
          simp only [ENNReal.toReal_ofNat, one_div]
          have hchg : ∫⁻ y : Space d, ‖(h - fun z => φ z) (x - r • y)‖ₑ ^ (2 : ℝ) =
              ENNReal.ofReal ((r⁻¹) ^ d) * ∫⁻ z : Space d, ‖(h - fun w => φ w) z‖ₑ ^ (2 : ℝ) := by
            have hmeas : Measurable (fun z : Space d => ‖(h - fun w => φ w) (x - z)‖ₑ ^ (2 : ℝ)) :=
              (hdiff_sm.comp_measurable (continuous_const.sub continuous_id).measurable).measurable.eNorm.pow_const 2
            have h1 := lintegral_comp_smul_space d hrpos _ hmeas
            rw [h1, lintegral_sub_left_eq_self (fun z : Space d => ‖(h - fun w => φ w) z‖ₑ ^ (2 : ℝ)) x]
          rw [hchg]
          have hd_lt : ∫⁻ z : Space d, ‖(h - fun w => φ w) z‖ₑ ^ (2 : ℝ) < ⊤ := by
            rw [← eLpNorm_two_rpow_two hdiff_sm]
            exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) hdiff_mem.eLpNorm_lt_top.ne
          exact ENNReal.rpow_lt_top_of_nonneg (by norm_num)
            (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hd_lt).ne
        exact hK2.integrable_mul hshift
      have hadd : avgOp (fun y => K y) r h x =
          avgOp (fun y => K y) r (fun z => φ z) x + avgOp (fun y => K y) r (h - fun z => φ z) x := by
        unfold avgOp; rw [← integral_add hint1 hint2]
        refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
        simp only [Pi.sub_apply]; ring
      rw [hadd]
      have hsq' : ∀ u v : ℂ, ‖u + v‖ₑ ^ (2 : ℝ) ≤ 2 * ‖u‖ₑ ^ (2 : ℝ) + 2 * ‖v‖ₑ ^ (2 : ℝ) := by
        intro u v
        rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm,
          ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num),
          ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num),
          ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num),
          Real.rpow_two, Real.rpow_two, Real.rpow_two, h2eq,
          ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
          ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have htri : ‖u + v‖ ≤ ‖u‖ + ‖v‖ := norm_add_le u v
        nlinarith [sq_nonneg (‖u‖ - ‖v‖), norm_nonneg (u + v), norm_nonneg u, norm_nonneg v]
      exact hsq' _ _
    have hsum_le : ∑ k ∈ Finset.range N,
          ∫⁻ x : Space d, ‖avgOp (fun y => K y) ((2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ))) h x‖ₑ ^ (2 : ℝ) ≤
        2 * (∑ k ∈ Finset.range N,
          ∫⁻ x : Space d, ‖avgOp (fun y => K y) ((2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ))) (fun z => φ z) x‖ₑ ^ (2 : ℝ)) +
        2 * (∑ k ∈ Finset.range N,
          ∫⁻ x : Space d, ‖avgOp (fun y => K y) ((2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ))) (h - fun z => φ z) x‖ₑ ^ (2 : ℝ)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun k _ => ?_
      refine (lintegral_mono (hsplit k)).trans ?_
      have hsm1 : StronglyMeasurable (avgOp (fun y => K y) ((2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ))) (fun x => φ x)) := by
        have hF : Continuous (fun z : Space d × Space d =>
            K z.2 * φ (z.1 - (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) • z.2)) :=
          (K.continuous.comp continuous_snd).mul
            (φ.continuous.comp (continuous_fst.sub ((continuous_const_smul _).comp continuous_snd)))
        exact hF.stronglyMeasurable.integral_prod_right'
      have hadd_m : AEMeasurable (fun x : Space d =>
          2 * ‖avgOp (fun y => K y) ((2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ))) (fun z => φ z) x‖ₑ ^ (2 : ℝ)) volume :=
        (measurable_const.mul (hsm1.measurable.eNorm.pow_const 2)).aemeasurable
      rw [lintegral_add_left' hadd_m, lintegral_const_mul' _ _ (by norm_num),
        lintegral_const_mul' _ _ (by norm_num)]
    have hφ_L2 : ∫⁻ x : Space d, ‖φ x‖ₑ ^ (2 : ℝ) ≤
        (∫⁻ x : Space d, ‖h x‖ₑ ^ (2 : ℝ)) + ENNReal.ofReal ((2 * Nh + 1) * δ) := by
      rw [← eLpNorm_two_rpow_two φ.continuous.stronglyMeasurable, ← eLpNorm_two_rpow_two hh_sm]
      have htri : eLpNorm (fun x => φ x) 2 volume ≤
          eLpNorm h 2 volume + eLpNorm (h - fun x => φ x) 2 volume := by
        have hsub : (fun x => φ x) = h + (-(h - fun x => φ x)) := by
          funext x; change φ x = h x + -(h x - φ x); ring
        have hadd := eLpNorm_add_le (f := h) (g := -(h - fun x => φ x)) (p := 2) (μ := volume)
          (by norm_num : (1 : ℝ≥0∞) ≤ 2)
        have hneg : eLpNorm (-(h - fun x => φ x)) 2 volume = eLpNorm (h - fun x => φ x) 2 volume := by
          simp only [eLpNorm_neg]
        rw [hneg, ← hsub] at hadd; exact hadd
      have htri2 : eLpNorm (fun x => φ x) 2 volume ≤ ENNReal.ofReal (Nh + δ) := by
        refine htri.trans ?_
        rw [ENNReal.ofReal_add hNh0 hδ_pos.le, hNh, ENNReal.ofReal_toReal hNh_lt.ne]
        exact add_le_add le_rfl hg0_approx
      refine (ENNReal.rpow_le_rpow htri2 (by norm_num)).trans ?_
      have hNh_eq : eLpNorm h 2 volume ^ (2 : ℝ) = ENNReal.ofReal (Nh ^ 2) := by
        conv_lhs => rw [← ENNReal.ofReal_toReal hNh_lt.ne]
        rw [← hNh, ENNReal.ofReal_rpow_of_nonneg hNh0 (by norm_num), Real.rpow_two]
      rw [hNh_eq, ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), Real.rpow_two,
        ← ENNReal.ofReal_add (sq_nonneg Nh) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hδ1 : δ ≤ 1 := min_le_left _ _
      nlinarith
    have hdiff_L2 : ∑ k ∈ Finset.range N,
        ∫⁻ x : Space d, ‖avgOp (fun y => K y) ((2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ))) (h - fun x => φ x) x‖ₑ ^ (2 : ℝ) ≤
        ENNReal.ofReal ((N : ℝ) * A ^ 2 * δ ^ 2) := by
      have hdiff_eq : ∫⁻ x : Space d, ‖(h - fun x => φ x) x‖ₑ ^ (2 : ℝ) ≤ ENNReal.ofReal (δ ^ 2) := by
        rw [← eLpNorm_two_rpow_two hdiff_sm]
        refine (ENNReal.rpow_le_rpow hg0_approx (by norm_num)).trans (le_of_eq ?_)
        rw [ENNReal.ofReal_rpow_of_nonneg hδ_pos.le (by norm_num), Real.rpow_two]
      have hterm_diff : ∀ k ∈ Finset.range N,
          ∫⁻ x : Space d, ‖avgOp (fun y => K y) ((2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ))) (h - fun x => φ x) x‖ₑ ^ (2 : ℝ) ≤
            ENNReal.ofReal (A ^ 2 * δ ^ 2) := by
        intro k _
        refine (lintegral_avgOp_rpow_le K.continuous hdiff_sm
          ((2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ))) (by norm_num)).trans ?_
        refine (mul_le_mul' (ENNReal.rpow_le_rpow hA_bd (by norm_num)) hdiff_eq).trans (le_of_eq ?_)
        rw [ENNReal.ofReal_rpow_of_nonneg hA_pos.le (by norm_num), Real.rpow_two,
          ← ENNReal.ofReal_mul (by positivity)]
      refine (Finset.sum_le_sum hterm_diff).trans ?_
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        show ((N : ℕ) : ℝ≥0∞) = ENNReal.ofReal (N : ℝ) by rw [ENNReal.ofReal_natCast],
        ← ENNReal.ofReal_mul (Nat.cast_nonneg N)]
      refine ENNReal.ofReal_le_ofReal (le_of_eq ?_); ring
    refine hsum_le.trans ?_
    refine (add_le_add (mul_le_mul' le_rfl ((hschwartz N φ).trans (mul_le_mul' le_rfl hφ_L2)))
      (mul_le_mul' le_rfl hdiff_L2)).trans ?_
    rw [mul_add (ENNReal.ofReal B0), mul_add (2 : ℝ≥0∞), add_assoc]
    refine add_le_add ?_ ?_
    · rw [← mul_assoc, show (2 : ℝ≥0∞) * ENNReal.ofReal B0 = ENNReal.ofReal (2 * B0) by
        rw [h2eq, ← ENNReal.ofReal_mul (by norm_num)]]
    · rw [← mul_assoc, show (2 : ℝ≥0∞) * ENNReal.ofReal B0 = ENNReal.ofReal (2 * B0) by
          rw [h2eq, ← ENNReal.ofReal_mul (by norm_num)],
        ← ENNReal.ofReal_mul (by positivity),
        show (2 : ℝ≥0∞) * ENNReal.ofReal ((N : ℝ) * A ^ 2 * δ ^ 2) =
          ENNReal.ofReal (2 * ((N : ℝ) * A ^ 2 * δ ^ 2)) by
          rw [h2eq, ← ENNReal.ofReal_mul (by norm_num)],
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hδ1 : δ ≤ 1 := min_le_left _ _
      have hδ2 : δ ≤ ε / Mcoeff := min_le_right _ _
      have hδsq : δ ^ 2 ≤ δ := by nlinarith
      have hmul : Mcoeff * δ ≤ ε := (le_div_iff₀' hMcoeff_pos).mp hδ2
      have hN0 : (0 : ℝ) ≤ (N : ℝ) * A ^ 2 := by positivity
      nlinarith
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  have h0 := hfin (ε : ℝ) (NNReal.coe_pos.mpr hε)
  rwa [ENNReal.ofReal_coe_nnreal] at h0

private lemma stronglyMeasurable_stPiece {d : ℕ} (part : RadialDyadicPartition d) (k : ℕ)
    {g : Space d × ℝ → ℂ} (hg_sm : StronglyMeasurable g) :
    StronglyMeasurable (stPiece part k g) := by
  let s : ℝ := (2 : ℝ) ^ (k : ℤ)
  let K : SchwartzMap (Space d) ℂ := etaTildeKernel part
  have hc1 : Continuous fun q : ((Space d × ℝ) × Space d) × ℝ =>
      K (s • (q.1.1.1 - q.1.2)) :=
    K.continuous.comp (continuous_const_smul s |>.comp
      ((continuous_fst.comp (continuous_fst.comp continuous_fst)).sub
        (continuous_snd.comp continuous_fst)))
  have hc2 : Continuous fun q : ((Space d × ℝ) × Space d) × ℝ =>
      ((s * tempMollifier (s * (q.1.1.2 - q.2)) : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (continuous_const.mul
      (tempMollifier_smooth.continuous.comp (continuous_const.mul
        ((continuous_snd.comp (continuous_fst.comp continuous_fst)).sub continuous_snd))))
  have hg' : StronglyMeasurable fun q : ((Space d × ℝ) × Space d) × ℝ => g (q.1.2, q.2) :=
    hg_sm.comp_measurable ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  have hall : StronglyMeasurable fun q : ((Space d × ℝ) × Space d) × ℝ =>
      (((s ^ d : ℝ) : ℂ) * K (s • (q.1.1.1 - q.1.2)) *
        ((s * tempMollifier (s * (q.1.1.2 - q.2)) : ℝ) : ℂ)) * g (q.1.2, q.2) :=
    ((stronglyMeasurable_const.mul hc1.stronglyMeasurable).mul hc2.stronglyMeasurable).mul hg'
  exact hall.integral_prod_right'.integral_prod_right'

/-- **Lemma 8.1 (Strong `(2, 2)`)**: For any `g ∈ L¹ ∩ L²(Space d × ℝ)`,
`∫ S(g)² ≤ B₂ ∫ |g|²`. -/
private lemma stSqFn_L2_bound (d : ℕ) (part : RadialDyadicPartition d) :
    ∃ B₂ : ℝ, 0 < B₂ ∧ ∀ (g : Space d × ℝ → ℂ), StronglyMeasurable g →
      Integrable g (volume.prod volume) → MemLp g 2 (volume.prod volume) →
      ∫⁻ z : Space d × ℝ, stSqFnSq part g z ∂(volume.prod volume) ≤
        ENNReal.ofReal B₂ * ∫⁻ z : Space d × ℝ, ‖g z‖ₑ ^ (2 : ℝ) ∂(volume.prod volume) := by
  obtain ⟨B₂, hB₂_pos, hplanch⟩ := uniform_L2_sq_bound_etaTilde d part
  refine ⟨B₂, hB₂_pos, fun g hg_sm hg_int hg_mem2 => ?_⟩
  rw [lintegral_stSqFnSq_eq]
  let K : SchwartzMap (Space d) ℂ := etaTildeKernel part
  have hK_bd : ∃ MK : ℝ, 0 ≤ MK ∧ ∀ u : Space d, ‖K u‖ ≤ MK := by
    obtain ⟨C, hC⟩ := K.decay' 0 0
    have hC' : ∀ u : Space d, ‖K u‖ ≤ C := fun u => by
      have h := hC u; simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at h; exact h
    exact ⟨C, (norm_nonneg _).trans (hC' 0), hC'⟩
  obtain ⟨MK, hMK0, hMK⟩ := hK_bd
  obtain ⟨Mφ, hMφ⟩ := tempMollifier_smooth.continuous.bounded_above_of_compact_support tempMollifier_hasCompactSupport
  have hMφ0 : 0 ≤ Mφ := (norm_nonneg _).trans (hMφ 0)
  have hstep_k : ∀ k : ℕ,
      ∫⁻ z : Space d × ℝ, ‖stPiece part (k + 1) g z‖ₑ ^ (2 : ℝ) ∂(volume.prod volume) ≤
      ∫⁻ r : ℝ, ∫⁻ x : Space d,
        ‖avgOp (fun u => K u) ((2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ))) (fun y => g (y, r)) x‖ₑ ^ (2 : ℝ) := by
    intro k
    let s : ℝ := (2 : ℝ) ^ ((k + 1 : ℕ) : ℤ)
    have hs : 0 < s := by positivity
    have hpt_eq : ∀ (x : Space d) (t : ℝ),
        stPiece part (k + 1) g (x, t) =
          ∫ r : ℝ, ((s * tempMollifier (s * (t - r)) : ℝ) : ℂ) *
            avgOp (fun u => K u) ((2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ))) (fun y => g (y, r)) x := by
      intro x t
      have hint_yr : Integrable (fun q : Space d × ℝ =>
          (((s ^ d : ℝ) : ℂ) * K (s • (x - q.1)) *
            ((s * tempMollifier (s * (t - q.2)) : ℝ) : ℂ)) * g (q.1, q.2)) (volume.prod volume) := by
        refine (hg_int.norm.const_mul (s ^ d * MK * s * Mφ)).mono' ?_ (Filter.Eventually.of_forall fun ⟨y, r⟩ => ?_)
        · have h1 : Continuous fun q : Space d × ℝ => K (s • (x - q.1)) :=
            K.continuous.comp ((continuous_const_smul s).comp (continuous_const.sub continuous_fst))
          have h2 : Continuous fun q : Space d × ℝ => ((s * tempMollifier (s * (t - q.2)) : ℝ) : ℂ) :=
            Complex.continuous_ofReal.comp (continuous_const.mul
              (tempMollifier_smooth.continuous.comp (continuous_const.mul (continuous_const.sub continuous_snd))))
          exact (((stronglyMeasurable_const.mul h1.stronglyMeasurable).mul h2.stronglyMeasurable).mul hg_sm).aestronglyMeasurable
        · rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
            Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (mul_nonneg hs.le (tempMollifier_nonneg _))]
          have hφle : tempMollifier (s * (t - r)) ≤ Mφ := by
            have := hMφ (s * (t - r)); rwa [Real.norm_of_nonneg (tempMollifier_nonneg _)] at this
          have hstep : s ^ d * ‖K (s • (x - y))‖ * (s * tempMollifier (s * (t - r))) ≤ s ^ d * MK * (s * Mφ) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (hMK _) (by positivity))
              (mul_le_mul_of_nonneg_left hφle hs.le) (mul_nonneg hs.le (tempMollifier_nonneg _)) (by positivity)
          calc s ^ d * ‖K (s • (x - y))‖ * (s * tempMollifier (s * (t - r))) * ‖g (y, r)‖
              ≤ s ^ d * MK * (s * Mφ) * ‖g (y, r)‖ := mul_le_mul_of_nonneg_right hstep (norm_nonneg _)
            _ = s ^ d * MK * s * Mφ * ‖g (y, r)‖ := by ring
      unfold stPiece
      rw [integral_integral_swap hint_yr]
      refine integral_congr_ae (Filter.Eventually.of_forall fun r => ?_)
      dsimp only
      have hpull : (∫ y : Space d,
          (((s ^ d : ℝ) : ℂ) * K (s • (x - y)) *
            ((s * tempMollifier (s * (t - r)) : ℝ) : ℂ)) * g (y, r)) =
          ((s * tempMollifier (s * (t - r)) : ℝ) : ℂ) *
            (((s ^ d : ℝ) : ℂ) * ∫ y : Space d, K (s • (x - y)) * g (y, r)) := by
        rw [← integral_const_mul, ← integral_const_mul]
        refine integral_congr_ae (Filter.Eventually.of_forall fun y => by ring)
      rw [hpull]; congr 1
      have hsm_u : StronglyMeasurable fun u : Space d => K u * g (x - s⁻¹ • u, r) :=
        K.continuous.stronglyMeasurable.mul
          (hg_sm.comp_measurable ((continuous_const.sub (continuous_const_smul s⁻¹)).measurable.prodMk measurable_const))
      have hchg := integral_comp_smul_space d hs _ hsm_u
      have hsub_eq : (∫ y : Space d, K (s • (x - y)) * g (y, r)) =
          ∫ w : Space d, K (s • w) * g (x - s⁻¹ • (s • w), r) := by
        have h1 : (∫ w : Space d, K (s • w) * g (x - s⁻¹ • (s • w), r)) =
            ∫ w : Space d, K (s • w) * g (x - w, r) :=
          integral_congr_ae (Filter.Eventually.of_forall fun w => by dsimp only; rw [inv_smul_smul₀ hs.ne'])
        rw [h1, ← integral_sub_left_eq_self (fun w => K (s • w) * g (x - w, r)) volume x]
        refine integral_congr_ae (Filter.Eventually.of_forall fun y => by dsimp only; rw [sub_sub_cancel])
      rw [hsub_eq, hchg, ← mul_assoc, ← Complex.ofReal_mul, ← mul_pow, mul_inv_cancel₀ hs.ne',
        one_pow, Complex.ofReal_one, one_mul]
      unfold avgOp
      refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
      have hinv_s : s⁻¹ = (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) := by dsimp only [s]; rw [zpow_neg]
      rw [hinv_s]
    have hphi_lin : ∫⁻ r : ℝ, ENNReal.ofReal (tempMollifier r) = 1 := by
      rw [← ofReal_integral_eq_lintegral_ofReal tempMollifier_integrable (Filter.Eventually.of_forall tempMollifier_nonneg),
        tempMollifier_integral, ENNReal.ofReal_one]
    have hphi_int_one : ∀ t : ℝ, ∫⁻ r : ℝ, ENNReal.ofReal (s * tempMollifier (s * (t - r))) = 1 := by
      intro t
      have hsub : (fun r : ℝ => ENNReal.ofReal (s * tempMollifier (s * (t - r)))) =
          fun r => (fun u => ENNReal.ofReal (s * tempMollifier (s * (-u)))) (r - t) := by
        funext r; congr 2; ring
      rw [hsub, lintegral_sub_right_eq_self (fun u => ENNReal.ofReal (s * tempMollifier (s * (-u)))) t]
      have hev : (fun u : ℝ => ENNReal.ofReal (s * tempMollifier (s * (-u)))) =
          fun u => ENNReal.ofReal s * ENNReal.ofReal (tempMollifier (s * u)) := by
        funext u; rw [mul_neg, tempMollifier_even, ENNReal.ofReal_mul hs.le]
      have hm_s : Measurable fun u : ℝ => ENNReal.ofReal (tempMollifier (s * u)) :=
        (ENNReal.continuous_ofReal.comp
          (tempMollifier_smooth.continuous.comp (continuous_const.mul continuous_id))).measurable
      have hm_r : Measurable fun u : ℝ => ENNReal.ofReal (tempMollifier u) :=
        ENNReal.continuous_ofReal.measurable.comp tempMollifier_smooth.continuous.measurable
      rw [hev, lintegral_const_mul _ hm_s,
        lintegral_comp_mul_real hs (fun u : ℝ => ENNReal.ofReal (tempMollifier u)) hm_r,
        ← mul_assoc, ← ENNReal.ofReal_mul hs.le, mul_inv_cancel₀ hs.ne', ENNReal.ofReal_one, one_mul, hphi_lin]
    have hcs : ∀ (x : Space d) (t : ℝ),
        ‖stPiece part (k + 1) g (x, t)‖ₑ ^ (2 : ℝ) ≤
          ∫⁻ r : ℝ, ENNReal.ofReal (s * tempMollifier (s * (t - r))) *
            ‖avgOp (fun u => K u) ((2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ))) (fun y => g (y, r)) x‖ₑ ^ (2 : ℝ) := by
      intro x t
      rw [hpt_eq x t]
      have h1 : ‖∫ r : ℝ, ((s * tempMollifier (s * (t - r)) : ℝ) : ℂ) *
            avgOp (fun u => K u) ((2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ))) (fun y => g (y, r)) x‖ₑ ≤
          ∫⁻ r : ℝ, ENNReal.ofReal (s * tempMollifier (s * (t - r))) *
            ‖avgOp (fun u => K u) ((2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ))) (fun y => g (y, r)) x‖ₑ := by
        refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun r => ?_)
        rw [eNorm_mul, ← ofReal_norm, Complex.norm_real,
          Real.norm_of_nonneg (mul_nonneg hs.le (tempMollifier_nonneg _))]
      let w : ℝ → ℝ≥0∞ := fun r => ENNReal.ofReal (s * tempMollifier (s * (t - r)))
      let F : ℝ → ℝ≥0∞ := fun r =>
        ‖avgOp (fun u => K u) ((2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ))) (fun y => g (y, r)) x‖ₑ
      have hw_m : Measurable w :=
        (ENNReal.continuous_ofReal.comp (continuous_const.mul
          (tempMollifier_smooth.continuous.comp (continuous_const.mul (continuous_const.sub continuous_id))))).measurable
      have hF_m : Measurable F := by
        have havg_sm : StronglyMeasurable fun r : ℝ =>
            avgOp (fun u => K u) ((2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ))) (fun y => g (y, r)) x := by
          unfold avgOp
          exact ((K.continuous.stronglyMeasurable.comp_measurable measurable_snd).mul
            (hg_sm.comp_measurable
              ((continuous_const.sub (continuous_const_smul _)).measurable.comp measurable_snd |>.prodMk
                measurable_fst))).integral_prod_right'
        exact havg_sm.measurable.eNorm
      have hprod : (∫⁻ r : ℝ, w r * F r) ≤
          (∫⁻ r : ℝ, (w r ^ (1 / 2 : ℝ)) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) *
          (∫⁻ r : ℝ, (w r ^ (1 / 2 : ℝ) * F r) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
        have heq : (fun r : ℝ => w r * F r) = fun r => (w r ^ (1 / 2 : ℝ)) * (w r ^ (1 / 2 : ℝ) * F r) := by
          funext r; rw [← mul_assoc, ← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
          norm_num
        rw [heq]
        exact ENNReal.lintegral_mul_le_Lp_mul_Lq volume Real.HolderConjugate.two_two
          (hw_m.pow_const _).aemeasurable ((hw_m.pow_const _).mul hF_m).aemeasurable
      have hw2 : ∀ r : ℝ, (w r ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = w r := fun r => by
        rw [← ENNReal.rpow_mul]; norm_num
      have hwF2 : ∀ r : ℝ, (w r ^ (1 / 2 : ℝ) * F r) ^ (2 : ℝ) = w r * F r ^ (2 : ℝ) := fun r => by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), hw2 r]
      simp_rw [hw2, hwF2] at hprod
      rw [hphi_int_one t, ENNReal.one_rpow, one_mul] at hprod
      calc ‖∫ r : ℝ, ((s * tempMollifier (s * (t - r)) : ℝ) : ℂ) *
              avgOp (fun u => K u) ((2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ))) (fun y => g (y, r)) x‖ₑ ^ (2 : ℝ)
          ≤ (∫⁻ r : ℝ, w r * F r) ^ (2 : ℝ) := ENNReal.rpow_le_rpow h1 (by norm_num)
        _ ≤ ((∫⁻ r : ℝ, w r * F r ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) ^ (2 : ℝ) :=
            ENNReal.rpow_le_rpow hprod (by norm_num)
        _ = ∫⁻ r : ℝ, w r * F r ^ (2 : ℝ) := by rw [← ENNReal.rpow_mul]; norm_num
    have hsm_st : StronglyMeasurable (stPiece part (k + 1) g) :=
      stronglyMeasurable_stPiece part (k + 1) hg_sm
    rw [lintegral_prod _ (hsm_st.measurable.eNorm.pow_const 2).aemeasurable]
    have hphi_t_one : ∀ r : ℝ, ∫⁻ t : ℝ, ENNReal.ofReal (s * tempMollifier (s * (t - r))) = 1 := by
      intro r
      rw [lintegral_sub_right_eq_self (fun u => ENNReal.ofReal (s * tempMollifier (s * u))) r]
      have heq : (fun u : ℝ => ENNReal.ofReal (s * tempMollifier (s * u))) =
          fun u => ENNReal.ofReal s * ENNReal.ofReal (tempMollifier (s * u)) :=
        funext fun u => ENNReal.ofReal_mul hs.le
      have hm_s : Measurable fun u : ℝ => ENNReal.ofReal (tempMollifier (s * u)) :=
        (ENNReal.continuous_ofReal.comp
          (tempMollifier_smooth.continuous.comp (continuous_const.mul continuous_id))).measurable
      have hm_r : Measurable fun u : ℝ => ENNReal.ofReal (tempMollifier u) :=
        ENNReal.continuous_ofReal.measurable.comp tempMollifier_smooth.continuous.measurable
      rw [heq, lintegral_const_mul _ hm_s,
        lintegral_comp_mul_real hs (fun u : ℝ => ENNReal.ofReal (tempMollifier u)) hm_r,
        ← mul_assoc, ← ENNReal.ofReal_mul hs.le, mul_inv_cancel₀ hs.ne', ENNReal.ofReal_one, one_mul, hphi_lin]
    have havg_m2 : Measurable fun p : Space d × ℝ =>
        ‖avgOp (fun u => K u) ((2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ))) (fun y => g (y, p.2)) p.1‖ₑ ^ (2 : ℝ) := by
      have havg_sm2 : StronglyMeasurable fun p : Space d × ℝ =>
          avgOp (fun u => K u) ((2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ))) (fun y => g (y, p.2)) p.1 := by
        unfold avgOp
        exact ((K.continuous.stronglyMeasurable.comp_measurable measurable_snd).mul
          (hg_sm.comp_measurable
            (((continuous_fst.comp continuous_fst).sub (continuous_const_smul _ |>.comp continuous_snd)).measurable.prodMk
              (measurable_snd.comp measurable_fst)))).integral_prod_right'
      exact havg_sm2.measurable.eNorm.pow_const 2
    calc ∫⁻ x : Space d, ∫⁻ t : ℝ, ‖stPiece part (k + 1) g (x, t)‖ₑ ^ (2 : ℝ)
        ≤ ∫⁻ x : Space d, ∫⁻ t : ℝ, ∫⁻ r : ℝ,
            ENNReal.ofReal (s * tempMollifier (s * (t - r))) *
              ‖avgOp (fun u => K u) ((2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ))) (fun y => g (y, r)) x‖ₑ ^ (2 : ℝ) :=
          lintegral_mono fun x => lintegral_mono fun t => hcs x t
      _ = ∫⁻ x : Space d, ∫⁻ r : ℝ,
            (∫⁻ t : ℝ, ENNReal.ofReal (s * tempMollifier (s * (t - r)))) *
              ‖avgOp (fun u => K u) ((2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ))) (fun y => g (y, r)) x‖ₑ ^ (2 : ℝ) := by
          refine lintegral_congr fun x => ?_
          have hm_phi : Measurable fun p : ℝ × ℝ =>
              ENNReal.ofReal (s * tempMollifier (s * (p.1 - p.2))) :=
            (ENNReal.continuous_ofReal.comp (continuous_const.mul
              (tempMollifier_smooth.continuous.comp (continuous_const.mul (continuous_fst.sub continuous_snd))))).measurable
          have hm_tr : Measurable fun p : ℝ × ℝ =>
              ENNReal.ofReal (s * tempMollifier (s * (p.1 - p.2))) *
                ‖avgOp (fun u => K u) ((2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ))) (fun y => g (y, p.2)) x‖ₑ ^ (2 : ℝ) :=
            hm_phi.mul (havg_m2.comp (measurable_const.prodMk measurable_snd))
          rw [lintegral_lintegral_swap hm_tr.aemeasurable]
          refine lintegral_congr fun r => ?_
          have hm_t : Measurable fun t : ℝ => ENNReal.ofReal (s * tempMollifier (s * (t - r))) :=
            (ENNReal.continuous_ofReal.comp (continuous_const.mul
              (tempMollifier_smooth.continuous.comp (continuous_const.mul (continuous_id.sub continuous_const))))).measurable
          rw [lintegral_mul_const _ hm_t]
      _ = ∫⁻ r : ℝ, ∫⁻ x : Space d,
            ‖avgOp (fun u => K u) ((2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ))) (fun y => g (y, r)) x‖ₑ ^ (2 : ℝ) := by
          simp_rw [hphi_t_one, one_mul]
          exact lintegral_lintegral_swap havg_m2.aemeasurable
  -- Sum over `k : ℕ` and apply `hplanch` slicewise in `r`!
  have hslice_mem2 : ∀ᵐ r : ℝ ∂volume, MemLp (fun y : Space d => g (y, r)) 2 volume := by
    have hlt : ∫⁻ z : Space d × ℝ, ‖g z‖ₑ ^ (2 : ℝ) ∂(volume.prod volume) < ⊤ := by
      have h2 := hg_mem2.eLpNorm_lt_top
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hg_sm.aestronglyMeasurable] at h2
      simp only [ENNReal.toReal_ofNat, one_div] at h2
      have := ENNReal.rpow_lt_top_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) h2.ne
      rwa [← ENNReal.rpow_mul, inv_mul_cancel₀ (by norm_num), ENNReal.rpow_one] at this
    rw [lintegral_prod_symm _ (hg_sm.measurable.eNorm.pow_const 2).aemeasurable] at hlt
    filter_upwards [ae_lt_top ((hg_sm.measurable.eNorm.pow_const 2).lintegral_prod_left') hlt.ne] with r hr
    have hsm_r : StronglyMeasurable fun y : Space d => g (y, r) :=
      hg_sm.comp_measurable (measurable_id.prodMk measurable_const)
    rw [memLp_iff_eLpNorm_of_pos (by norm_num),
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hsm_r.aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat, one_div]
    exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) hr.ne
  calc ∑' k : ℕ, ∫⁻ z : Space d × ℝ, ‖stPiece part (k + 1) g z‖ₑ ^ (2 : ℝ) ∂(volume.prod volume)
      ≤ ∑' k : ℕ, ∫⁻ r : ℝ, ∫⁻ x : Space d,
          ‖avgOp (fun u => K u) ((2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ))) (fun y => g (y, r)) x‖ₑ ^ (2 : ℝ) :=
        tsum_le_tsum hstep_k
    _ = ∫⁻ r : ℝ, ∑' k : ℕ, ∫⁻ x : Space d,
          ‖avgOp (fun u => K u) ((2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ))) (fun y => g (y, r)) x‖ₑ ^ (2 : ℝ) := by
        rw [lintegral_tsum]
        intro k
        have havg_sm2 : StronglyMeasurable fun p : Space d × ℝ =>
            avgOp (fun u => K u) ((2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ))) (fun y => g (y, p.2)) p.1 := by
          unfold avgOp
          exact ((K.continuous.stronglyMeasurable.comp_measurable measurable_snd).mul
            (hg_sm.comp_measurable
              (((continuous_fst.comp continuous_fst).sub (continuous_const_smul _ |>.comp continuous_snd)).measurable.prodMk
                (measurable_snd.comp measurable_fst)))).integral_prod_right'
        exact (havg_sm2.measurable.eNorm.pow_const 2).lintegral_prod_left'.aemeasurable
    _ ≤ ∫⁻ r : ℝ, ENNReal.ofReal B₂ * ∫⁻ y : Space d, ‖g (y, r)‖ₑ ^ (2 : ℝ) := by
        refine lintegral_mono_ae ?_
        filter_upwards [hslice_mem2] with r hr
        exact hplanch (fun y => g (y, r))
          (hg_sm.comp_measurable (measurable_id.prodMk measurable_const)) hr
    _ = ENNReal.ofReal B₂ * ∫⁻ z : Space d × ℝ, ‖g z‖ₑ ^ (2 : ℝ) ∂(volume.prod volume) := by
        rw [lintegral_const_mul _ (hg_sm.measurable.eNorm.pow_const 2).lintegral_prod_left',
          ← lintegral_prod_symm _ (hg_sm.measurable.eNorm.pow_const 2).aemeasurable]

/-! ### Space-time distance `stDist`, kernel decay/Lipschitz, and Weak `(1, 1)` of `stSqFn` -/

/-- Space-time metric `stDist (x, t) (y, s) = max ‖x - y‖ |t - s|` on `Space d × ℝ`. -/
private def stDist {d : ℕ} (z w : Space d × ℝ) : ℝ :=
  max ‖z.1 - w.1‖ |z.2 - w.2|

private lemma stDist_nonneg {d : ℕ} (z w : Space d × ℝ) : 0 ≤ stDist z w :=
  le_trans (norm_nonneg _) (le_max_left _ _)

private lemma stDist_comm {d : ℕ} (z w : Space d × ℝ) : stDist z w = stDist w z := by
  unfold stDist; rw [norm_sub_rev, abs_sub_comm]

private lemma stDist_triangle {d : ℕ} (z u w : Space d × ℝ) :
    stDist z w ≤ stDist z u + stDist u w := by
  unfold stDist
  refine max_le ?_ ?_
  · calc ‖z.1 - w.1‖ ≤ ‖z.1 - u.1‖ + ‖u.1 - w.1‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ max ‖z.1 - u.1‖ |z.2 - u.2| + max ‖u.1 - w.1‖ |u.2 - w.2| :=
        add_le_add (le_max_left _ _) (le_max_left _ _)
  · calc |z.2 - w.2| ≤ |z.2 - u.2| + |u.2 - w.2| := abs_sub_le _ _ _
      _ ≤ max ‖z.1 - u.1‖ |z.2 - u.2| + max ‖u.1 - w.1‖ |u.2 - w.2| :=
        add_le_add (le_max_right _ _) (le_max_right _ _)

private lemma stDist_le_of_mem_stCube (d : ℕ) (hd : 1 ≤ d) {m : ℤ} {ν : STIdx d}
    {z w : Space d × ℝ} (hz : z ∈ stCube d m ν) (hw : w ∈ stCube d m ν) :
    stDist z w ≤ Real.sqrt d * (2 : ℝ) ^ (-m) := by
  have h2nm : (0 : ℝ) < (2 : ℝ) ^ (-m) := by positivity
  have hd1 : (1 : ℝ) ≤ Real.sqrt d := by
    rw [Real.one_le_sqrt]; exact_mod_cast hd
  unfold stDist
  refine max_le ?_ ?_
  · rw [EuclideanSpace.norm_eq]
    have hsq : ∑ i : Fin d, ‖(z.1 - w.1) i‖ ^ 2 ≤ (d : ℝ) * ((2 : ℝ) ^ (-m)) ^ 2 := by
      calc ∑ i : Fin d, ‖(z.1 - w.1) i‖ ^ 2
          ≤ ∑ _i : Fin d, ((2 : ℝ) ^ (-m)) ^ 2 := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [Real.norm_eq_abs]
            have hhi : |z.1 i - w.1 i| ≤ (2 : ℝ) ^ (-m) := by
              rw [abs_le]; constructor <;> linarith [(hz.1 i).1, (hz.1 i).2, (hw.1 i).1, (hw.1 i).2]
            exact pow_le_pow_left₀ (abs_nonneg _) hhi 2
        _ = (d : ℝ) * ((2 : ℝ) ^ (-m)) ^ 2 := by simp
    calc Real.sqrt (∑ i : Fin d, ‖(z.1 - w.1) i‖ ^ 2)
        ≤ Real.sqrt ((d : ℝ) * ((2 : ℝ) ^ (-m)) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = Real.sqrt d * (2 : ℝ) ^ (-m) := by
          rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq h2nm.le]
  · have h2 : |z.2 - w.2| ≤ (2 : ℝ) ^ (-m) := by
      rw [abs_le]; constructor <;> linarith [hz.2.1, hz.2.2, hw.2.1, hw.2.2]
    nlinarith

private lemma volume_stDist_le (d : ℕ) (hd : 1 ≤ d) (c : Space d × ℝ) {r : ℝ} (hr : 0 ≤ r) :
    (volume.prod volume) {z : Space d × ℝ | stDist z c ≤ r} ≤
      ENNReal.ofReal ((2 * (Real.sqrt Real.pi ^ d / Real.Gamma ((d : ℝ) / 2 + 1)) * 2 ^ d) *
        r ^ (d + 1)) := by
  rcases hr.eq_or_lt with rfl | hr_pos
  · have hsub : {z : Space d × ℝ | stDist z c ≤ 0} ⊆ {c.1} ×ˢ {c.2} := by
      intro z hz
      have h1 : ‖z.1 - c.1‖ ≤ 0 := le_trans (le_max_left _ _) hz
      have h2 : |z.2 - c.2| ≤ 0 := le_trans (le_max_right _ _) hz
      exact ⟨sub_eq_zero.mp (norm_le_zero_iff.mp h1), sub_eq_zero.mp (abs_nonpos_iff.mp h2)⟩
    refine (measure_mono hsub).trans ?_
    rw [Measure.prod_prod, Real.volume_singleton, mul_zero]; exact bot_le
  · have hsub : {z : Space d × ℝ | stDist z c ≤ r} ⊆
        Metric.ball c.1 (2 * r) ×ˢ Icc (c.2 - r) (c.2 + r) := by
      intro z hz
      have h1 : ‖z.1 - c.1‖ ≤ r := le_trans (le_max_left _ _) hz
      have h2 : |z.2 - c.2| ≤ r := le_trans (le_max_right _ _) hz
      rw [abs_le] at h2
      exact ⟨by rw [Metric.mem_ball, dist_eq_norm]; linarith, ⟨by linarith, by linarith⟩⟩
    refine (measure_mono hsub).trans ?_
    rw [Measure.prod_prod]
    have hshift : volume (Metric.ball c.1 (2 * r)) = volume (Metric.ball (0 : Space d) (2 * r)) := by
      have heq : Metric.ball c.1 (2 * r) = (fun x => x + (-c.1)) ⁻¹' Metric.ball (0 : Space d) (2 * r) := by
        ext x; simp [Metric.mem_ball, dist_eq_norm, sub_eq_add_neg]
      rw [heq, measure_preimage_add_right]
    rw [hshift, volume_ball_space d hd (by linarith), Real.volume_Icc,
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    have hlen : c.2 + r - (c.2 - r) = 2 * r := by ring
    rw [hlen, mul_pow, pow_succ]; ring

private lemma lintegral_stDist_tail_le (d : ℕ) (hd : 1 ≤ d) (c : Space d × ℝ)
    {α : ℝ} (hα : 0 < α) {r : ℝ} (hr : 0 < r) :
    ∫⁻ z in {z : Space d × ℝ | r ≤ stDist z c},
        ENNReal.ofReal ((stDist z c) ^ (-((d + 1 : ℝ) + α))) ∂(volume.prod volume) ≤
      ENNReal.ofReal ((2 * (Real.sqrt Real.pi ^ d / Real.Gamma ((d : ℝ) / 2 + 1)) * 2 ^ d *
          (2 : ℝ) ^ (d + 1) / (1 - (2 : ℝ) ^ (-α))) * r ^ (-α)) := by
  set c_vol : ℝ := 2 * (Real.sqrt Real.pi ^ d / Real.Gamma ((d : ℝ) / 2 + 1)) * 2 ^ d with hc_vol
  have hc_vol_pos : 0 < c_vol := by
    have := Real.Gamma_pos_of_pos (by positivity : (0 : ℝ) < (d : ℝ) / 2 + 1); positivity
  have h2na_lt1 : (2 : ℝ) ^ (-α) < 1 := by
    rw [← Real.rpow_zero (2 : ℝ)]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
  have hcov : {z : Space d × ℝ | r ≤ stDist z c} ⊆
      ⋃ j : ℕ, {z : Space d × ℝ | (2 : ℝ) ^ j * r ≤ stDist z c ∧ stDist z c ≤ (2 : ℝ) ^ (j + 1) * r} := by
    intro z hz
    have hratio : 1 ≤ stDist z c / r := (one_le_div hr).mpr hz
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    let L : ℝ := Real.log (stDist z c / r) / Real.log 2
    let j : ℕ := Nat.floor L
    refine Set.mem_iUnion.mpr ⟨j, ?_, ?_⟩
    · have h1 : (j : ℝ) ≤ L := Nat.floor_le (div_nonneg (Real.log_nonneg hratio) hlog2.le)
      have h2 : (2 : ℝ) ^ j ≤ stDist z c / r := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
        have hmul : Real.log 2 * (j : ℝ) ≤ Real.log (stDist z c / r) := by
          have := mul_le_mul_of_nonneg_left h1 hlog2.le
          rwa [mul_div_cancel₀ _ hlog2.ne'] at this
        calc Real.exp (Real.log 2 * (j : ℝ)) ≤ Real.exp (Real.log (stDist z c / r)) := Real.exp_le_exp.mpr hmul
          _ = stDist z c / r := Real.exp_log (by positivity)
      exact (le_div_iff₀ hr).mp h2
    · have h1 : L < (j : ℝ) + 1 := Nat.lt_floor_add_one L
      have h2 : stDist z c / r ≤ (2 : ℝ) ^ (j + 1) := by
        rw [← Real.rpow_natCast, Nat.cast_add, Nat.cast_one, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
        have hmul : Real.log (stDist z c / r) ≤ Real.log 2 * ((j : ℝ) + 1) := by
          have := mul_le_mul_of_nonneg_left h1.le hlog2.le
          rwa [mul_div_cancel₀ _ hlog2.ne'] at this
        calc stDist z c / r = Real.exp (Real.log (stDist z c / r)) := (Real.exp_log (by positivity)).symm
          _ ≤ Real.exp (Real.log 2 * ((j : ℝ) + 1)) := Real.exp_le_exp.mpr hmul
      exact (div_le_iff₀ hr).mp h2
  refine (lintegral_mono_set hcov).trans ((lintegral_iUnion_le _ _).trans ?_)
  have hst_c : Continuous fun z : Space d × ℝ => stDist z c :=
    ((continuous_norm.comp (continuous_fst.sub continuous_const)).max
      ((continuous_snd.sub continuous_const).abs))
  have hterm : ∀ j : ℕ,
      ∫⁻ z in {z : Space d × ℝ | (2 : ℝ) ^ j * r ≤ stDist z c ∧ stDist z c ≤ (2 : ℝ) ^ (j + 1) * r},
        ENNReal.ofReal ((stDist z c) ^ (-((d + 1 : ℝ) + α))) ∂(volume.prod volume) ≤
      ENNReal.ofReal (c_vol * (2 : ℝ) ^ (d + 1) * r ^ (-α) * ((2 : ℝ) ^ (-α)) ^ j) := by
    intro j
    let rj : ℝ := (2 : ℝ) ^ j * r
    have hrj_pos : 0 < rj := by positivity
    have hmeas_j : MeasurableSet {z : Space d × ℝ | (2 : ℝ) ^ j * r ≤ stDist z c ∧ stDist z c ≤ (2 : ℝ) ^ (j + 1) * r} :=
      (measurableSet_le measurable_const hst_c.measurable).inter
        (measurableSet_le hst_c.measurable measurable_const)
    have hpt : ∀ z ∈ {z : Space d × ℝ | (2 : ℝ) ^ j * r ≤ stDist z c ∧ stDist z c ≤ (2 : ℝ) ^ (j + 1) * r},
        ENNReal.ofReal ((stDist z c) ^ (-((d + 1 : ℝ) + α))) ≤ ENNReal.ofReal (rj ^ (-((d + 1 : ℝ) + α))) := by
      intro z hz
      exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos hrj_pos hz.1 (neg_nonpos.mpr (by positivity)))
    have hvol : (volume.prod volume) {z : Space d × ℝ | (2 : ℝ) ^ j * r ≤ stDist z c ∧ stDist z c ≤ (2 : ℝ) ^ (j + 1) * r} ≤
        ENNReal.ofReal (c_vol * (2 * rj) ^ (d + 1)) := by
      have hsub : {z : Space d × ℝ | (2 : ℝ) ^ j * r ≤ stDist z c ∧ stDist z c ≤ (2 : ℝ) ^ (j + 1) * r} ⊆
          {z : Space d × ℝ | stDist z c ≤ 2 * rj} := fun z hz => by
        dsimp only [rj]; rw [← mul_assoc, ← pow_succ']; exact hz.2
      exact (measure_mono hsub).trans (volume_stDist_le d hd c (by positivity))
    calc ∫⁻ z in {z : Space d × ℝ | (2 : ℝ) ^ j * r ≤ stDist z c ∧ stDist z c ≤ (2 : ℝ) ^ (j + 1) * r},
          ENNReal.ofReal ((stDist z c) ^ (-((d + 1 : ℝ) + α))) ∂(volume.prod volume)
        ≤ ENNReal.ofReal (rj ^ (-((d + 1 : ℝ) + α))) *
            (volume.prod volume) {z : Space d × ℝ | (2 : ℝ) ^ j * r ≤ stDist z c ∧ stDist z c ≤ (2 : ℝ) ^ (j + 1) * r} := by
          rw [← setLIntegral_const]
          exact setLIntegral_mono' hmeas_j hpt
      _ ≤ ENNReal.ofReal (rj ^ (-((d + 1 : ℝ) + α))) * ENNReal.ofReal (c_vol * (2 * rj) ^ (d + 1)) :=
          mul_le_mul' le_rfl hvol
      _ = ENNReal.ofReal (c_vol * (2 : ℝ) ^ (d + 1) * r ^ (-α) * ((2 : ℝ) ^ (-α)) ^ j) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          have hrj_pow : rj ^ (-((d + 1 : ℝ) + α)) * rj ^ (d + 1) = rj ^ (-α) := by
            rw [← Real.rpow_natCast rj (d + 1), ← Real.rpow_add hrj_pos]
            congr 1; push_cast; ring
          have hrj_split : rj ^ (-α) = r ^ (-α) * ((2 : ℝ) ^ (-α)) ^ j := by
            dsimp only [rj]
            rw [Real.mul_rpow (by positivity) hr.le, ← Real.rpow_natCast (2 : ℝ) j,
              ← Real.rpow_mul (by norm_num), mul_comm (j : ℝ), Real.rpow_mul (by norm_num),
              Real.rpow_natCast, mul_comm]
          rw [mul_pow (2 : ℝ) rj (d + 1)]
          calc rj ^ (-((d + 1 : ℝ) + α)) * (c_vol * ((2 : ℝ) ^ (d + 1) * rj ^ (d + 1)))
              = c_vol * (2 : ℝ) ^ (d + 1) * (rj ^ (-((d + 1 : ℝ) + α)) * rj ^ (d + 1)) := by ring
            _ = c_vol * (2 : ℝ) ^ (d + 1) * rj ^ (-α) := by rw [hrj_pow]
            _ = c_vol * (2 : ℝ) ^ (d + 1) * r ^ (-α) * ((2 : ℝ) ^ (-α)) ^ j := by rw [hrj_split]; ring
  refine (tsum_le_tsum hterm).trans ?_
  have hsum := tsum_geometric_of_lt_one (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (-α)) h2na_lt1
  have hsbl := summable_geometric_of_lt_one (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (-α)) h2na_lt1
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity) (hsbl.mul_left _),
    tsum_mul_left, hsum]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  ring

/-- Decay and Lipschitz difference bounds for the space-time mollifier kernel
`Φ(u, τ) = etaTildeKernel part u * tempMollifier τ`. -/
private lemma stKernel_bounds (d : ℕ) (part : RadialDyadicPartition d) :
    ∃ C₀ C₁ : ℝ, 0 < C₀ ∧ 0 < C₁ ∧
      (∀ (u : Space d) (τ : ℝ),
        ‖etaTildeKernel part u * (tempMollifier τ : ℂ)‖ ≤
          C₀ * (1 + stDist (u, τ) (0, 0)) ^ (-((d : ℝ) + 2))) ∧
      (∀ (u y : Space d) (τ s : ℝ),
        ‖etaTildeKernel part (u - y) * (tempMollifier (τ - s) : ℂ) -
          etaTildeKernel part u * (tempMollifier τ : ℂ)‖ ≤
          C₁ * stDist (y, s) (0, 0)) ∧
      (∀ (u y : Space d) (τ s : ℝ),
        2 * stDist (y, s) (0, 0) ≤ stDist (u, τ) (0, 0) →
        ‖etaTildeKernel part (u - y) * (tempMollifier (τ - s) : ℂ) -
          etaTildeKernel part u * (tempMollifier τ : ℂ)‖ ≤
          C₁ * stDist (y, s) (0, 0) * (1 + stDist (u, τ) (0, 0)) ^ (-((d : ℝ) + 3))) := by
  let K : SchwartzMap (Space d) ℂ := etaTildeKernel part
  -- Decay of `K` and `fderiv ℝ K`
  have hK0 : ∃ A₀ : ℝ, 0 < A₀ ∧ ∀ u : Space d, ‖K u‖ ≤ A₀ * (1 + ‖u‖) ^ (-((d : ℝ) + 3)) := by
    obtain ⟨C1, hC1⟩ := K.decay' 0 0
    obtain ⟨C2, hC2⟩ := K.decay' (d + 3) 0
    refine ⟨max C1 C2 * 2 ^ (d + 3) + 1, by
      have h0 := hC1 0; simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at h0
      have : 0 ≤ max C1 C2 := le_trans ((norm_nonneg _).trans h0) (le_max_left _ _)
      positivity, fun u => ?_⟩
    have h1 : ‖K u‖ ≤ max C1 C2 := by
      have := hC1 u; simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at this
      exact this.trans (le_max_left _ _)
    have h2 : ‖u‖ ^ (d + 3) * ‖K u‖ ≤ max C1 C2 := by
      have := hC2 u; simp only [norm_iteratedFDeriv_zero] at this
      exact this.trans (le_max_right _ _)
    have hM0 : 0 ≤ max C1 C2 := (norm_nonneg _).trans h1
    rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv,
      le_div_iff₀ (Real.rpow_pos_of_pos (by positivity) _)]
    have hpow : (1 + ‖u‖) ^ ((d : ℝ) + 3) = (1 + ‖u‖) ^ (d + 3) := by
      rw [← Real.rpow_natCast]; push_cast; rfl
    rw [hpow]
    by_cases hu : ‖u‖ ≤ 1
    · have hle2 : (1 + ‖u‖) ^ (d + 3) ≤ 2 ^ (d + 3) := pow_le_pow_left₀ (by positivity) (by linarith) _
      calc ‖K u‖ * (1 + ‖u‖) ^ (d + 3)
          ≤ max C1 C2 * 2 ^ (d + 3) := mul_le_mul h1 hle2 (by positivity) hM0
        _ ≤ max C1 C2 * 2 ^ (d + 3) + 1 := by linarith
    · have hu1 : 1 ≤ ‖u‖ := (not_le.mp hu).le
      have hle2 : (1 + ‖u‖) ^ (d + 3) ≤ (2 * ‖u‖) ^ (d + 3) :=
        pow_le_pow_left₀ (by positivity) (by linarith) _
      rw [mul_pow] at hle2
      calc ‖K u‖ * (1 + ‖u‖) ^ (d + 3)
          ≤ ‖K u‖ * (2 ^ (d + 3) * ‖u‖ ^ (d + 3)) := mul_le_mul_of_nonneg_left hle2 (norm_nonneg _)
        _ = (‖u‖ ^ (d + 3) * ‖K u‖) * 2 ^ (d + 3) := by ring
        _ ≤ max C1 C2 * 2 ^ (d + 3) := mul_le_mul_of_nonneg_right h2 (by positivity)
        _ ≤ max C1 C2 * 2 ^ (d + 3) + 1 := by linarith
  have hK1 : ∃ A₁ : ℝ, 0 < A₁ ∧ ∀ u : Space d, ‖fderiv ℝ K u‖ ≤ A₁ * (1 + ‖u‖) ^ (-((d : ℝ) + 3)) := by
    obtain ⟨C1, hC1⟩ := K.decay' 0 1
    obtain ⟨C2, hC2⟩ := K.decay' (d + 3) 1
    refine ⟨max C1 C2 * 2 ^ (d + 3) + 1, by
      have h0 := hC1 0; simp only [pow_zero, one_mul, norm_iteratedFDeriv_one] at h0
      have : 0 ≤ max C1 C2 := le_trans ((norm_nonneg _).trans h0) (le_max_left _ _)
      positivity, fun u => ?_⟩
    have h1 : ‖fderiv ℝ K u‖ ≤ max C1 C2 := by
      have := hC1 u; simp only [pow_zero, one_mul, norm_iteratedFDeriv_one] at this
      exact this.trans (le_max_left _ _)
    have h2 : ‖u‖ ^ (d + 3) * ‖fderiv ℝ K u‖ ≤ max C1 C2 := by
      have := hC2 u; simp only [norm_iteratedFDeriv_one] at this
      exact this.trans (le_max_right _ _)
    have hM0 : 0 ≤ max C1 C2 := (norm_nonneg _).trans h1
    rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos (by positivity) _)]
    have hpow : (1 + ‖u‖) ^ ((d : ℝ) + 3) = (1 + ‖u‖) ^ (d + 3) := by
      rw [← Real.rpow_natCast]; push_cast; rfl
    rw [hpow]
    by_cases hu : ‖u‖ ≤ 1
    · have hle2 : (1 + ‖u‖) ^ (d + 3) ≤ 2 ^ (d + 3) := pow_le_pow_left₀ (by positivity) (by linarith) _
      calc ‖fderiv ℝ K u‖ * (1 + ‖u‖) ^ (d + 3)
          ≤ max C1 C2 * 2 ^ (d + 3) := mul_le_mul h1 hle2 (by positivity) hM0
        _ ≤ max C1 C2 * 2 ^ (d + 3) + 1 := by linarith
    · have hu1 : 1 ≤ ‖u‖ := (not_le.mp hu).le
      have hle2 : (1 + ‖u‖) ^ (d + 3) ≤ (2 * ‖u‖) ^ (d + 3) :=
        pow_le_pow_left₀ (by positivity) (by linarith) _
      rw [mul_pow] at hle2
      calc ‖fderiv ℝ K u‖ * (1 + ‖u‖) ^ (d + 3)
          ≤ ‖fderiv ℝ K u‖ * (2 ^ (d + 3) * ‖u‖ ^ (d + 3)) := mul_le_mul_of_nonneg_left hle2 (norm_nonneg _)
        _ = (‖u‖ ^ (d + 3) * ‖fderiv ℝ K u‖) * 2 ^ (d + 3) := by ring
        _ ≤ max C1 C2 * 2 ^ (d + 3) := mul_le_mul_of_nonneg_right h2 (by positivity)
        _ ≤ max C1 C2 * 2 ^ (d + 3) + 1 := by linarith
  obtain ⟨A₀, hA₀_pos, hA₀⟩ := hK0
  obtain ⟨A₁, hA₁_pos, hA₁⟩ := hK1
  obtain ⟨Mφ, hMφ⟩ := tempMollifier_smooth.continuous.bounded_above_of_compact_support tempMollifier_hasCompactSupport
  have hMφ0 : 0 ≤ Mφ := (norm_nonneg _).trans (hMφ 0)
  have hφ_deriv_cpt : HasCompactSupport (deriv tempMollifier) :=
    tempMollifier_hasCompactSupport.deriv
  have hφ_deriv_c : Continuous (deriv tempMollifier) :=
    (tempMollifier_smooth.continuous_deriv (by simp))
  obtain ⟨Mφ', hMφ'⟩ := hφ_deriv_c.bounded_above_of_compact_support hφ_deriv_cpt
  have hMφ'0 : 0 ≤ Mφ' := (norm_nonneg _).trans (hMφ' 0)
  set C₀ : ℝ := A₀ * (Mφ + 1) * 2 ^ (d + 3) with hC₀
  set C₁ : ℝ := (A₁ * (Mφ + 1) + A₀ * (Mφ' + 1)) * 2 ^ (d + 3) with hC₁
  refine ⟨C₀, C₁, by positivity, by positivity, ?_, ?_, ?_⟩
  · -- Part 1: Pointwise decay
    intro u τ
    have hst_nn : 0 ≤ stDist (u, τ) (0, 0) := stDist_nonneg _ _
    have hst1_pos : 0 < 1 + stDist (u, τ) (0, 0) := by linarith
    by_cases hτ : (1 / 100 : ℝ) ≤ |τ|
    · rw [tempMollifier_eq_zero_of_abs τ hτ, Complex.ofReal_zero, mul_zero, norm_zero]; positivity
    · have hτ_lt : |τ| < 1 / 100 := not_le.mp hτ
      have hst_le : 1 + stDist (u, τ) (0, 0) ≤ 2 * (1 + ‖u‖) := by
        unfold stDist; simp only [sub_zero]
        have hm : max ‖u‖ |τ| ≤ 1 + ‖u‖ := max_le (by linarith) (by linarith [norm_nonneg u])
        linarith [norm_nonneg u]
      rw [norm_mul, Complex.norm_real]
      have hdec1 : (1 + ‖u‖) ^ (-((d : ℝ) + 3)) ≤ (2 : ℝ) ^ (d + 3) * (1 + stDist (u, τ) (0, 0)) ^ (-((d : ℝ) + 2)) := by
        have h1 : (1 + ‖u‖) ^ (-((d : ℝ) + 3)) ≤ (1 + ‖u‖) ^ (-((d : ℝ) + 2)) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg u]) (by linarith)
        have h2 : ((1 + stDist (u, τ) (0, 0)) / 2) ^ (-((d : ℝ) + 2)) =
            (2 : ℝ) ^ ((d : ℝ) + 2) * (1 + stDist (u, τ) (0, 0)) ^ (-((d : ℝ) + 2)) := by
          rw [Real.div_rpow hst1_pos.le (by norm_num), div_eq_mul_inv,
            ← Real.rpow_neg (by norm_num), neg_neg, mul_comm]
        have h3 : (1 + ‖u‖) ^ (-((d : ℝ) + 2)) ≤ ((1 + stDist (u, τ) (0, 0)) / 2) ^ (-((d : ℝ) + 2)) :=
          Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (neg_nonpos.mpr (by positivity))
        have h4 : (2 : ℝ) ^ ((d : ℝ) + 2) ≤ (2 : ℝ) ^ (d + 3) := by
          rw [← Real.rpow_natCast (2 : ℝ) (d + 3)]
          exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith)
        calc (1 + ‖u‖) ^ (-((d : ℝ) + 3)) ≤ (1 + ‖u‖) ^ (-((d : ℝ) + 2)) := h1
          _ ≤ (2 : ℝ) ^ ((d : ℝ) + 2) * (1 + stDist (u, τ) (0, 0)) ^ (-((d : ℝ) + 2)) := by rw [← h2]; exact h3
          _ ≤ (2 : ℝ) ^ (d + 3) * (1 + stDist (u, τ) (0, 0)) ^ (-((d : ℝ) + 2)) :=
              mul_le_mul_of_nonneg_right h4 (by positivity)
      calc ‖K u‖ * ‖tempMollifier τ‖
          ≤ (A₀ * (1 + ‖u‖) ^ (-((d : ℝ) + 3))) * (Mφ + 1) :=
            mul_le_mul (hA₀ u) (by linarith [hMφ τ]) (norm_nonneg _) (by positivity)
        _ ≤ (A₀ * ((2 : ℝ) ^ (d + 3) * (1 + stDist (u, τ) (0, 0)) ^ (-((d : ℝ) + 2)))) * (Mφ + 1) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdec1 hA₀_pos.le) (by positivity)
        _ = C₀ * (1 + stDist (u, τ) (0, 0)) ^ (-((d : ℝ) + 2)) := by rw [hC₀]; ring
  · -- Part 2: Global Lipschitz bound
    intro u y τ s
    have hsplit : K (u - y) * (tempMollifier (τ - s) : ℂ) - K u * (tempMollifier τ : ℂ) =
        (K (u - y) - K u) * (tempMollifier (τ - s) : ℂ) + K u * ((tempMollifier (τ - s) - tempMollifier τ : ℝ) : ℂ) := by
      push_cast; ring
    rw [hsplit]
    have hK_lip : ‖K (u - y) - K u‖ ≤ A₁ * ‖y‖ := by
      have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := K) (C := A₁)
        (fun x _ => (K.smooth ⊤).differentiable (by simp) x)
        (fun x _ => (hA₁ x).trans (by
          have h1 : (1 + ‖x‖) ^ (-((d : ℝ) + 3)) ≤ 1 :=
            Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg x]) (neg_nonpos.mpr (by positivity))
          nlinarith))
        convex_univ (Set.mem_univ u) (Set.mem_univ (u - y))
      simpa [sub_sub_cancel_left, norm_neg] using hmvt
    have hφ_lip : |tempMollifier (τ - s) - tempMollifier τ| ≤ Mφ' * |s| := by
      have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (f := tempMollifier) (C := Mφ')
        (fun x _ => (tempMollifier_smooth.differentiable (by simp)) x)
        (fun x _ => hMφ' x) convex_univ (Set.mem_univ τ) (Set.mem_univ (τ - s))
      simpa [Real.norm_eq_abs, sub_sub_cancel_left, abs_neg] using hmvt
    have hK_bd : ‖K u‖ ≤ A₀ := (hA₀ u).trans (by
      have h1 : (1 + ‖u‖) ^ (-((d : ℝ) + 3)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg u]) (neg_nonpos.mpr (by positivity))
      nlinarith)
    have hy_le : ‖y‖ ≤ stDist (y, s) (0, 0) := by unfold stDist; simp [le_max_left]
    have hs_le : |s| ≤ stDist (y, s) (0, 0) := by unfold stDist; simp [le_max_right]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs]
    have h2ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (d + 3) := one_le_pow₀ (by norm_num)
    calc ‖K (u - y) - K u‖ * ‖tempMollifier (τ - s)‖ + ‖K u‖ * |tempMollifier (τ - s) - tempMollifier τ|
        ≤ (A₁ * ‖y‖) * (Mφ + 1) + A₀ * (Mφ' * |s|) :=
          add_le_add (mul_le_mul hK_lip (by linarith [hMφ (τ - s)]) (norm_nonneg _) (by positivity))
            (mul_le_mul hK_bd hφ_lip (abs_nonneg _) hA₀_pos.le)
      _ ≤ (A₁ * stDist (y, s) (0, 0)) * (Mφ + 1) + A₀ * ((Mφ' + 1) * stDist (y, s) (0, 0)) :=
          add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hy_le hA₁_pos.le) (by positivity))
            (mul_le_mul_of_nonneg_left (mul_le_mul (by linarith) hs_le (abs_nonneg _) (by positivity)) hA₀_pos.le)
      _ = (A₁ * (Mφ + 1) + A₀ * (Mφ' + 1)) * 1 * stDist (y, s) (0, 0) := by ring
      _ ≤ (A₁ * (Mφ + 1) + A₀ * (Mφ' + 1)) * (2 : ℝ) ^ (d + 3) * stDist (y, s) (0, 0) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2ge1 (by positivity)) (stDist_nonneg _ _)
      _ = C₁ * stDist (y, s) (0, 0) := by rw [hC₁]
  · -- Part 3: Far-field Lipschitz bound when `2 * stDist (y, s) 0 ≤ stDist (u, τ) 0`
    intro u y τ s hfar
    have hst_nn : 0 ≤ stDist (u, τ) (0, 0) := stDist_nonneg _ _
    have hst1_pos : 0 < 1 + stDist (u, τ) (0, 0) := by linarith
    have hys_nn : 0 ≤ stDist (y, s) (0, 0) := stDist_nonneg _ _
    have hsplit : K (u - y) * (tempMollifier (τ - s) : ℂ) - K u * (tempMollifier τ : ℂ) =
        (K (u - y) - K u) * (tempMollifier (τ - s) : ℂ) + K u * ((tempMollifier (τ - s) - tempMollifier τ : ℝ) : ℂ) := by
      push_cast; ring
    rw [hsplit]
    have hy_le : ‖y‖ ≤ stDist (y, s) (0, 0) := by unfold stDist; simp [le_max_left]
    have hs_le : |s| ≤ stDist (y, s) (0, 0) := by unfold stDist; simp [le_max_right]
    have hseg_lb : (|τ - s| < 1 / 100 ∨ |τ| < 1 / 100) →
        ∀ w ∈ segment ℝ u (u - y), 1 + stDist (u, τ) (0, 0) ≤ 2 * (1 + ‖w‖) := by
      intro hτ_small w hw
      have hτ_bd : |τ| ≤ stDist (y, s) (0, 0) + 1 / 100 := by
        rcases hτ_small with h1 | h2
        · have : |τ| ≤ |τ - s| + |s| := by
            have := abs_add_le (τ - s) s; rwa [sub_add_cancel] at this
          linarith
        · linarith [hys_nn]
      have hw_dist : ‖w - u‖ ≤ ‖y‖ := by
        rw [segment_eq_image'] at hw
        rcases hw with ⟨θ, hθ, rfl⟩
        have heq : u + θ • (u - y - u) - u = θ • (-y) := by abel
        rw [heq, norm_smul, norm_neg, Real.norm_of_nonneg hθ.1]
        exact mul_le_of_le_one_left (norm_nonneg y) hθ.2
      by_cases hst1 : stDist (u, τ) (0, 0) ≤ 1
      · linarith [norm_nonneg w]
      · have hst_gt1 : 1 < stDist (u, τ) (0, 0) := not_le.mp hst1
        have hmax_eq : stDist (u, τ) (0, 0) = ‖u‖ := by
          unfold stDist; simp only [sub_zero]
          have hτ_lt_st : |τ| < stDist (u, τ) (0, 0) := by linarith
          rcases max_choice ‖u‖ |τ| with h | h
          · exact h
          · exfalso; unfold stDist at hτ_lt_st; simp only [sub_zero] at hτ_lt_st; linarith
        have hu_w : (1 / 2 : ℝ) * ‖u‖ ≤ ‖w‖ := by
          have htri : ‖u‖ ≤ ‖w‖ + ‖w - u‖ := by
            have := norm_sub_le w (w - u); rwa [sub_sub_cancel] at this
          linarith
        linarith
    -- Term 1
    have hT1 : ‖(K (u - y) - K u) * (tempMollifier (τ - s) : ℂ)‖ ≤
        A₁ * (Mφ + 1) * (2 : ℝ) ^ (d + 3) * stDist (y, s) (0, 0) * (1 + stDist (u, τ) (0, 0)) ^ (-((d : ℝ) + 3)) := by
      by_cases hτs : (1 / 100 : ℝ) ≤ |τ - s|
      · rw [tempMollifier_eq_zero_of_abs (τ - s) hτs, Complex.ofReal_zero, mul_zero, norm_zero]
        positivity
      · have hτs_lt : |τ - s| < 1 / 100 := not_le.mp hτs
        have hbd_seg : ∀ w ∈ segment ℝ u (u - y),
            ‖fderiv ℝ K w‖ ≤ A₁ * (2 : ℝ) ^ (d + 3) * (1 + stDist (u, τ) (0, 0)) ^ (-((d : ℝ) + 3)) := by
          intro w hw
          refine (hA₁ w).trans ?_
          have hlb := hseg_lb (Or.inl hτs_lt) w hw
          have hpow : (1 + ‖w‖) ^ (-((d : ℝ) + 3)) ≤ (2 : ℝ) ^ (d + 3) * (1 + stDist (u, τ) (0, 0)) ^ (-((d : ℝ) + 3)) := by
            have h1 := Real.rpow_le_rpow_of_nonpos (by linarith)
              (show (1 + stDist (u, τ) (0, 0)) / 2 ≤ 1 + ‖w‖ by linarith)
              (neg_nonpos.mpr (by positivity : (0 : ℝ) ≤ (d : ℝ) + 3))
            rw [Real.div_rpow hst1_pos.le (by norm_num), div_eq_mul_inv,
              ← Real.rpow_neg (by norm_num), neg_neg] at h1
            have h2 : (2 : ℝ) ^ ((d : ℝ) + 3) = (2 : ℝ) ^ (d + 3) := by
              rw [← Real.rpow_natCast]; push_cast; rfl
            rw [h2, mul_comm] at h1; exact h1
          calc A₁ * (1 + ‖w‖) ^ (-((d : ℝ) + 3))
              ≤ A₁ * ((2 : ℝ) ^ (d + 3) * (1 + stDist (u, τ) (0, 0)) ^ (-((d : ℝ) + 3))) :=
                mul_le_mul_of_nonneg_left hpow hA₁_pos.le
            _ = _ := by ring
        have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := K)
          (C := A₁ * (2 : ℝ) ^ (d + 3) * (1 + stDist (u, τ) (0, 0)) ^ (-((d : ℝ) + 3)))
          (fun w _ => (K.smooth ⊤).differentiable (by simp) w) hbd_seg
          (convex_segment u (u - y)) (left_mem_segment ℝ u (u - y)) (right_mem_segment ℝ u (u - y))
        simp only [sub_sub_cancel_left, norm_neg] at hmvt
        rw [norm_mul, Complex.norm_real]
        calc ‖K (u - y) - K u‖ * ‖tempMollifier (τ - s)‖
            ≤ (A₁ * (2 : ℝ) ^ (d + 3) * (1 + stDist (u, τ) (0, 0)) ^ (-((d : ℝ) + 3)) * ‖y‖) * (Mφ + 1) :=
              mul_le_mul hmvt (by linarith [hMφ (τ - s)]) (norm_nonneg _) (by positivity)
          _ ≤ (A₁ * (2 : ℝ) ^ (d + 3) * (1 + stDist (u, τ) (0, 0)) ^ (-((d : ℝ) + 3)) * stDist (y, s) (0, 0)) * (Mφ + 1) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hy_le (by positivity)) (by positivity)
          _ = _ := by ring
    -- Term 2
    have hT2 : ‖K u * ((tempMollifier (τ - s) - tempMollifier τ : ℝ) : ℂ)‖ ≤
        A₀ * (Mφ' + 1) * (2 : ℝ) ^ (d + 3) * stDist (y, s) (0, 0) * (1 + stDist (u, τ) (0, 0)) ^ (-((d : ℝ) + 3)) := by
      by_cases hboth : (1 / 100 : ℝ) ≤ |τ - s| ∧ (1 / 100 : ℝ) ≤ |τ|
      · rw [tempMollifier_eq_zero_of_abs (τ - s) hboth.1, tempMollifier_eq_zero_of_abs τ hboth.2,
          sub_self, Complex.ofReal_zero, mul_zero, norm_zero]
        positivity
      · have hor : |τ - s| < 1 / 100 ∨ |τ| < 1 / 100 := by
          by_contra h; push Not at h; exact hboth h
        have hlb := hseg_lb hor u (left_mem_segment ℝ u (u - y))
        have hpow : (1 + ‖u‖) ^ (-((d : ℝ) + 3)) ≤ (2 : ℝ) ^ (d + 3) * (1 + stDist (u, τ) (0, 0)) ^ (-((d : ℝ) + 3)) := by
          have h1 := Real.rpow_le_rpow_of_nonpos (by linarith)
            (show (1 + stDist (u, τ) (0, 0)) / 2 ≤ 1 + ‖u‖ by linarith)
            (neg_nonpos.mpr (by positivity : (0 : ℝ) ≤ (d : ℝ) + 3))
          rw [Real.div_rpow hst1_pos.le (by norm_num), div_eq_mul_inv,
            ← Real.rpow_neg (by norm_num), neg_neg] at h1
          have h2 : (2 : ℝ) ^ ((d : ℝ) + 3) = (2 : ℝ) ^ (d + 3) := by
            rw [← Real.rpow_natCast]; push_cast; rfl
          rw [h2, mul_comm] at h1; exact h1
        have hφ_lip : |tempMollifier (τ - s) - tempMollifier τ| ≤ Mφ' * |s| := by
          have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (f := tempMollifier) (C := Mφ')
            (fun x _ => (tempMollifier_smooth.differentiable (by simp)) x)
            (fun x _ => hMφ' x) convex_univ (Set.mem_univ τ) (Set.mem_univ (τ - s))
          simpa [Real.norm_eq_abs, sub_sub_cancel_left, abs_neg] using hmvt
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        calc ‖K u‖ * |tempMollifier (τ - s) - tempMollifier τ|
            ≤ (A₀ * ((2 : ℝ) ^ (d + 3) * (1 + stDist (u, τ) (0, 0)) ^ (-((d : ℝ) + 3)))) *
                ((Mφ' + 1) * stDist (y, s) (0, 0)) :=
              mul_le_mul ((hA₀ u).trans (mul_le_mul_of_nonneg_left hpow hA₀_pos.le))
                (hφ_lip.trans (mul_le_mul (by linarith) hs_le (abs_nonneg _) (by positivity)))
                (abs_nonneg _) (by positivity)
          _ = _ := by ring
    refine (norm_add_le _ _).trans ((add_le_add hT1 hT2).trans (le_of_eq ?_))
    rw [hC₁]; ring

/-- Uniform pointwise bound on `‖stPiece part (k + 1) b w‖ₑ` for `w` in the scale-`k+1` cube of `z`
when `b` is supported on a single dyadic cube `Q = stCube d m ν` with `∫ b = 0` and `z` is outside
the enlarged ball `{z | stDist z c_Q ≤ 4 * √d * 2^{-m}}`. -/
private lemma stPiece_badCube_bound (d : ℕ) (hd : 3 ≤ d) (part : RadialDyadicPartition d) :
    ∃ C_bad : ℝ, 0 < C_bad ∧ ∀ (m : ℤ) (ν : STIdx d) (b : Space d × ℝ → ℂ),
      StronglyMeasurable b → Integrable b (volume.prod volume) →
      (∀ w, w ∉ stCube d m ν → b w = 0) →
      (∫ w : Space d × ℝ, b w ∂(volume.prod volume) = 0) →
      ∃ M : ℕ → Space d × ℝ → ℝ≥0∞,
        (∀ k, Measurable (M k)) ∧
        (∀ (k : ℕ) (z w : Space d × ℝ),
          4 * Real.sqrt d * (2 : ℝ) ^ (-m) ≤ stDist z (stCubeCenter d m ν) →
          w ∈ stCube d ((k + 1 : ℕ) : ℤ) (stCubeIdx d ((k + 1 : ℕ) : ℤ) z) →
          ‖stPiece part (k + 1) b w‖ₑ ≤ M k z) ∧
        (∑' k : ℕ, ∫⁻ z in {z : Space d × ℝ | 4 * Real.sqrt d * (2 : ℝ) ^ (-m) ≤ stDist z (stCubeCenter d m ν)},
            M k z ∂(volume.prod volume) ≤
          ENNReal.ofReal C_bad * ∫⁻ w : Space d × ℝ, ‖b w‖ₑ ∂(volume.prod volume)) := by
  obtain ⟨C₀, C₁, hC₀_pos, hC₁_pos, hdec, hlip, hlip_far⟩ := stKernel_bounds d part
  set c_vol : ℝ := 2 * (Real.sqrt Real.pi ^ d / Real.Gamma ((d : ℝ) / 2 + 1)) * 2 ^ d with hc_vol
  have hc_vol_pos : 0 < c_vol := by
    have := Real.Gamma_pos_of_pos (by positivity : (0 : ℝ) < (d : ℝ) / 2 + 1); positivity
  set C_tail1 : ℝ := c_vol * (2 : ℝ) ^ (d + 1) / (1 - (2 : ℝ) ^ (-1 : ℝ)) with hCt1
  set C_tail2 : ℝ := c_vol * (2 : ℝ) ^ (d + 1) / (1 - (2 : ℝ) ^ (-2 : ℝ)) with hCt2
  have hCt1_pos : 0 < C_tail1 := by
    have h1 : (2 : ℝ) ^ (-1 : ℝ) < 1 := by norm_num
    exact div_pos (by positivity) (by linarith)
  have hCt2_pos : 0 < C_tail2 := by
    have h2 : (2 : ℝ) ^ (-2 : ℝ) < 1 := by norm_num
    exact div_pos (by positivity) (by linarith)
  set C_A : ℝ := C₀ * (2 : ℝ) ^ (d + 2) * C_tail1 * 2 with hCA
  set C_B1 : ℝ := C₁ * Real.sqrt d * c_vol * (4 * Real.sqrt d) ^ (d + 1) with hCB1
  set C_B2 : ℝ := C₁ * Real.sqrt d * (2 : ℝ) ^ (d + 3) * C_tail2 * (4 * Real.sqrt d) ^ (-2 : ℝ) with hCB2
  set C_bad : ℝ := C_A + (C_B1 + C_B2) * 2 with hCbad
  refine ⟨C_bad, by positivity, fun m ν b hb_sm hb_int hb_supp hb_zero => ?_⟩
  let cQ : Space d × ℝ := stCubeCenter d m ν
  have hcQ_mem : cQ ∈ stCube d m ν := by
    have h2nm : (0 : ℝ) < (2 : ℝ) ^ (-m) := by positivity
    refine ⟨fun i => ?_, ?_⟩
    · change ((ν.1 i : ℝ) * (2 : ℝ) ^ (-m) ≤ ((ν.1 i : ℝ) + 1 / 2) * (2 : ℝ) ^ (-m) ∧
        ((ν.1 i : ℝ) + 1 / 2) * (2 : ℝ) ^ (-m) < ((ν.1 i : ℝ) + 1) * (2 : ℝ) ^ (-m))
      exact ⟨by nlinarith, by nlinarith⟩
    · simp only [cQ, stCubeCenter]; exact ⟨by nlinarith, by nlinarith⟩
  let ℓ : ℝ := (2 : ℝ) ^ (-m)
  have hℓ_pos : 0 < ℓ := by positivity
  let Ib : ℝ≥0∞ := ∫⁻ w : Space d × ℝ, ‖b w‖ₑ ∂(volume.prod volume)
  have hst_c : Continuous fun z : Space d × ℝ => stDist z cQ :=
    ((continuous_norm.comp (continuous_fst.sub continuous_const)).max
      ((continuous_snd.sub continuous_const).abs))
  -- Define `M k z`:
  -- If `m ≤ (k + 1 : ℤ)` (Case A, small scale `2^{-(k+1)} ≤ ℓ`):
  --   `M k z = ENNReal.ofReal (C₀ * 2^{d+2} * 2^{-(k+1)} * (stDist z cQ)^{-(d+2)}) * Ib`
  -- If `(k + 1 : ℤ) < m` (Case B, large scale `2^{-(k+1)} > ℓ`):
  --   if `stDist z cQ ≤ 4 * √d * 2^{-(k+1)}` then `ENNReal.ofReal (C₁ * √d * ℓ * (2^{k+1})^{d+2}) * Ib`
  --   else `ENNReal.ofReal (C₁ * √d * 2^{d+3} * ℓ * 2^{-(k+1)} * (stDist z cQ)^{-(d+3)}) * Ib`
  let M : ℕ → Space d × ℝ → ℝ≥0∞ := fun k z =>
    let s : ℝ := (2 : ℝ) ^ ((k + 1 : ℕ) : ℤ)
    if m ≤ ((k + 1 : ℕ) : ℤ) then
      ENNReal.ofReal (C₀ * (2 : ℝ) ^ (d + 2) * s⁻¹ * (stDist z cQ) ^ (-((d : ℝ) + 2))) * Ib
    else if stDist z cQ < 4 * Real.sqrt d * s⁻¹ then
      ENNReal.ofReal (C₁ * Real.sqrt d * ℓ * s ^ (d + 2)) * Ib
    else
      ENNReal.ofReal (C₁ * Real.sqrt d * (2 : ℝ) ^ (d + 3) * ℓ * s⁻¹ * (stDist z cQ) ^ (-((d : ℝ) + 3))) * Ib
  have hM_meas : ∀ k : ℕ, Measurable (M k) := by
    intro k
    dsimp only [M]
    split_ifs with hmk
    · exact ((ENNReal.continuous_ofReal.measurable.comp
        (measurable_const.mul (hst_c.measurable.pow_const _))).mul measurable_const)
    · refine Measurable.ite (measurableSet_lt hst_c.measurable measurable_const) measurable_const ?_
      exact ((ENNReal.continuous_ofReal.measurable.comp
        (measurable_const.mul (hst_c.measurable.pow_const _))).mul measurable_const)
  -- Express `stPiece part (k + 1) b w` as a product integral over `Space d × ℝ`
  have hst_prod : ∀ (k : ℕ) (w : Space d × ℝ),
      stPiece part (k + 1) b w =
        ∫ q : Space d × ℝ,
          ((((2 : ℝ) ^ ((k + 1 : ℕ) : ℤ)) ^ (d + 1) : ℝ) : ℂ) *
            (etaTildeKernel part ((2 : ℝ) ^ ((k + 1 : ℕ) : ℤ) • (w.1 - q.1)) *
              (tempMollifier ((2 : ℝ) ^ ((k + 1 : ℕ) : ℤ) * (w.2 - q.2)) : ℂ)) * b q
        ∂(volume.prod volume) := by
    intro k w
    let s : ℝ := (2 : ℝ) ^ ((k + 1 : ℕ) : ℤ)
    have hs : 0 < s := by positivity
    have hint_q : Integrable (fun q : Space d × ℝ =>
        (((s ^ (d + 1) : ℝ) : ℂ) *
          (etaTildeKernel part (s • (w.1 - q.1)) * (tempMollifier (s * (w.2 - q.2)) : ℂ))) * b q)
        (volume.prod volume) := by
      refine (hb_int.norm.const_mul (s ^ (d + 1) * C₀)).mono' ?_ (Filter.Eventually.of_forall fun q => ?_)
      · have hc1 : Continuous fun q : Space d × ℝ => etaTildeKernel part (s • (w.1 - q.1)) :=
          (etaTildeKernel part).continuous.comp ((continuous_const_smul s).comp (continuous_const.sub continuous_fst))
        have hc2 : Continuous fun q : Space d × ℝ => (tempMollifier (s * (w.2 - q.2)) : ℂ) :=
          Complex.continuous_ofReal.comp (tempMollifier_smooth.continuous.comp
            (continuous_const.mul (continuous_const.sub continuous_snd)))
        exact ((stronglyMeasurable_const.mul (hc1.stronglyMeasurable.mul hc2.stronglyMeasurable)).mul hb_sm).aestronglyMeasurable
      · rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        have hle1 : (1 + stDist (s • (w.1 - q.1), s * (w.2 - q.2)) (0, 0)) ^ (-((d : ℝ) + 2)) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos
            (by linarith [stDist_nonneg (s • (w.1 - q.1), s * (w.2 - q.2)) (0, 0)])
            (neg_nonpos.mpr (by positivity))
        have h1 : ‖etaTildeKernel part (s • (w.1 - q.1)) * (tempMollifier (s * (w.2 - q.2)) : ℂ)‖ ≤ C₀ :=
          (hdec (s • (w.1 - q.1)) (s * (w.2 - q.2))).trans (mul_le_of_le_one_right hC₀_pos.le hle1)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by positivity)) (norm_nonneg _)
    rw [integral_prod _ hint_q]
    unfold stPiece
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    refine integral_congr_ae (Filter.Eventually.of_forall fun r => ?_)
    dsimp only [s]; push_cast; rw [pow_succ]; ring
  -- Cancellation form: `stPiece part (k + 1) b w = ∫ q, s^{d+1} * (Φ(s(w - q)) - Φ(s(w - cQ))) * b q`
  have hst_cancel : ∀ (k : ℕ) (w : Space d × ℝ),
      stPiece part (k + 1) b w =
        ∫ q : Space d × ℝ,
          ((((2 : ℝ) ^ ((k + 1 : ℕ) : ℤ)) ^ (d + 1) : ℝ) : ℂ) *
            (etaTildeKernel part ((2 : ℝ) ^ ((k + 1 : ℕ) : ℤ) • (w.1 - q.1)) *
                (tempMollifier ((2 : ℝ) ^ ((k + 1 : ℕ) : ℤ) * (w.2 - q.2)) : ℂ) -
              etaTildeKernel part ((2 : ℝ) ^ ((k + 1 : ℕ) : ℤ) • (w.1 - cQ.1)) *
                (tempMollifier ((2 : ℝ) ^ ((k + 1 : ℕ) : ℤ) * (w.2 - cQ.2)) : ℂ)) * b q
        ∂(volume.prod volume) := by
    intro k w
    let s : ℝ := (2 : ℝ) ^ ((k + 1 : ℕ) : ℤ)
    have hs : 0 < s := by positivity
    rw [hst_prod k w]
    have hconst_zero : (∫ q : Space d × ℝ,
        ((((s ^ (d + 1) : ℝ) : ℂ) *
          (etaTildeKernel part (s • (w.1 - cQ.1)) * (tempMollifier (s * (w.2 - cQ.2)) : ℂ))) * b q)
        ∂(volume.prod volume)) = 0 := by
      rw [integral_const_mul, hb_zero, mul_zero]
    rw [← sub_zero (∫ q : Space d × ℝ, _ ∂(volume.prod volume)), ← hconst_zero]
    have hint1 : Integrable (fun q : Space d × ℝ =>
        (((s ^ (d + 1) : ℝ) : ℂ) *
          (etaTildeKernel part (s • (w.1 - q.1)) * (tempMollifier (s * (w.2 - q.2)) : ℂ))) * b q)
        (volume.prod volume) := by
      refine (hb_int.norm.const_mul (s ^ (d + 1) * C₀)).mono' ?_ (Filter.Eventually.of_forall fun q => ?_)
      · have hc1 : Continuous fun q : Space d × ℝ => etaTildeKernel part (s • (w.1 - q.1)) :=
          (etaTildeKernel part).continuous.comp ((continuous_const_smul s).comp (continuous_const.sub continuous_fst))
        have hc2 : Continuous fun q : Space d × ℝ => (tempMollifier (s * (w.2 - q.2)) : ℂ) :=
          Complex.continuous_ofReal.comp (tempMollifier_smooth.continuous.comp
            (continuous_const.mul (continuous_const.sub continuous_snd)))
        exact ((stronglyMeasurable_const.mul (hc1.stronglyMeasurable.mul hc2.stronglyMeasurable)).mul hb_sm).aestronglyMeasurable
      · rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        have hle1 : (1 + stDist (s • (w.1 - q.1), s * (w.2 - q.2)) (0, 0)) ^ (-((d : ℝ) + 2)) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos
            (by linarith [stDist_nonneg (s • (w.1 - q.1), s * (w.2 - q.2)) (0, 0)])
            (neg_nonpos.mpr (by positivity))
        have h1 : ‖etaTildeKernel part (s • (w.1 - q.1)) * (tempMollifier (s * (w.2 - q.2)) : ℂ)‖ ≤ C₀ :=
          (hdec (s • (w.1 - q.1)) (s * (w.2 - q.2))).trans (mul_le_of_le_one_right hC₀_pos.le hle1)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by positivity)) (norm_nonneg _)
    have hint2 : Integrable (fun q : Space d × ℝ =>
        (((s ^ (d + 1) : ℝ) : ℂ) *
          (etaTildeKernel part (s • (w.1 - cQ.1)) * (tempMollifier (s * (w.2 - cQ.2)) : ℂ))) * b q)
        (volume.prod volume) := hb_int.const_mul _
    rw [← integral_sub hint1 hint2]
    refine integral_congr_ae (Filter.Eventually.of_forall fun q => by ring)
  -- Pointwise domination `‖stPiece part (k + 1) b w‖ₑ ≤ M k z`
  have hpt_M : ∀ (k : ℕ) (z w : Space d × ℝ),
      4 * Real.sqrt d * ℓ ≤ stDist z cQ →
      w ∈ stCube d ((k + 1 : ℕ) : ℤ) (stCubeIdx d ((k + 1 : ℕ) : ℤ) z) →
      ‖stPiece part (k + 1) b w‖ₑ ≤ M k z := by
    intro k z w hz_far hw_cube
    let s : ℝ := (2 : ℝ) ^ ((k + 1 : ℕ) : ℤ)
    have hs : 0 < s := by positivity
    have hs_inv : s⁻¹ = (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) := by dsimp only [s]; rw [zpow_neg]
    have hwz : stDist w z ≤ Real.sqrt d * s⁻¹ := by
      rw [hs_inv]; exact stDist_le_of_mem_stCube d (by omega) hw_cube (mem_stCube_self d _ z)
    have hsqrt_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < d))
    have hst_pos : 0 < stDist z cQ := by nlinarith
    dsimp only [M]
    split_ifs with hmk hnear
    · -- Case A: `m ≤ k + 1`, so `s⁻¹ ≤ ℓ`
      have hsinv_le : s⁻¹ ≤ ℓ := by
        rw [hs_inv]; exact zpow_le_zpow_right₀ (by norm_num) (by omega)
      rw [hst_prod k w]
      refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
      rw [← lintegral_const_mul _ hb_sm.measurable.eNorm]
      refine lintegral_mono fun q => ?_
      by_cases hq : q ∈ stCube d m ν
      · have hqc : stDist q cQ ≤ Real.sqrt d * ℓ := stDist_le_of_mem_stCube d (by omega) hq hcQ_mem
        have hwz' : stDist w z ≤ Real.sqrt d * ℓ :=
          hwz.trans (mul_le_mul_of_nonneg_left hsinv_le hsqrt_pos.le)
        have hwq_lb : (1 / 2 : ℝ) * stDist z cQ ≤ stDist w q := by
          have h1 := stDist_triangle z w cQ
          have h2 := stDist_triangle w q cQ
          rw [stDist_comm z w] at h1
          linarith
        have hscaled : stDist (s • (w.1 - q.1), s * (w.2 - q.2)) (0, 0) = s * stDist w q := by
          unfold stDist; simp only [sub_zero, norm_smul, abs_mul, Real.norm_of_nonneg hs.le, abs_of_pos hs]
          exact (mul_max_of_nonneg _ _ hs.le).symm
        rw [eNorm_mul, ← ofReal_norm]
        refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        have hd1 := hdec (s • (w.1 - q.1)) (s * (w.2 - q.2))
        rw [hscaled] at hd1
        have hlb : (s * ((1 / 2 : ℝ) * stDist z cQ)) ≤ 1 + s * stDist w q := by nlinarith
        have hpow : (1 + s * stDist w q) ^ (-((d : ℝ) + 2)) ≤
            (2 : ℝ) ^ (d + 2) * s ^ (-((d : ℝ) + 2)) * (stDist z cQ) ^ (-((d : ℝ) + 2)) := by
          have h1 := Real.rpow_le_rpow_of_nonpos (z := -((d : ℝ) + 2)) (by positivity) hlb (neg_nonpos.mpr (by positivity))
          rw [Real.mul_rpow hs.le (by positivity), Real.mul_rpow (by norm_num) hst_pos.le] at h1
          have h2 : (1 / 2 : ℝ) ^ (-((d : ℝ) + 2)) = (2 : ℝ) ^ (d + 2) := by
            rw [one_div, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num), inv_inv,
              ← Real.rpow_natCast (2 : ℝ) (d + 2)]; push_cast; rfl
          rw [h2] at h1
          calc (1 + s * stDist w q) ^ (-((d : ℝ) + 2))
              ≤ s ^ (-((d : ℝ) + 2)) * ((2 : ℝ) ^ (d + 2) * (stDist z cQ) ^ (-((d : ℝ) + 2))) := h1
            _ = _ := by ring
        have hs_red : s ^ (d + 1) * s ^ (-((d : ℝ) + 2)) = s⁻¹ := by
          rw [← Real.rpow_natCast s (d + 1), ← Real.rpow_add hs, ← Real.rpow_neg_one s]
          congr 1; push_cast; ring
        calc s ^ (d + 1) * ‖etaTildeKernel part (s • (w.1 - q.1)) * (tempMollifier (s * (w.2 - q.2)) : ℂ)‖
            ≤ s ^ (d + 1) * (C₀ * ((2 : ℝ) ^ (d + 2) * s ^ (-((d : ℝ) + 2)) * (stDist z cQ) ^ (-((d : ℝ) + 2)))) :=
              mul_le_mul_of_nonneg_left (hd1.trans (mul_le_mul_of_nonneg_left hpow hC₀_pos.le)) (by positivity)
          _ = C₀ * (2 : ℝ) ^ (d + 2) * (s ^ (d + 1) * s ^ (-((d : ℝ) + 2))) * (stDist z cQ) ^ (-((d : ℝ) + 2)) := by ring
          _ = C₀ * (2 : ℝ) ^ (d + 2) * s⁻¹ * (stDist z cQ) ^ (-((d : ℝ) + 2)) := by rw [hs_red]
      · rw [hb_supp q hq, mul_zero, eNorm_zero, mul_zero]
    · -- Case B1: `k + 1 < m` and `stDist z cQ < 4 * √d * s⁻¹` (near field, global Lipschitz)
      rw [hst_cancel k w]
      refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
      rw [← lintegral_const_mul _ hb_sm.measurable.eNorm]
      refine lintegral_mono fun q => ?_
      by_cases hq : q ∈ stCube d m ν
      · have hqc : stDist q cQ ≤ Real.sqrt d * ℓ := stDist_le_of_mem_stCube d (by omega) hq hcQ_mem
        rw [eNorm_mul, ← ofReal_norm]
        refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        have hsub1 : s • (w.1 - q.1) = s • (w.1 - cQ.1) - s • (q.1 - cQ.1) := by
          rw [← smul_sub]; congr 1; abel
        have hsub2 : s * (w.2 - q.2) = s * (w.2 - cQ.2) - s * (q.2 - cQ.2) := by ring
        rw [hsub1, hsub2]
        have hl := hlip (s • (w.1 - cQ.1)) (s • (q.1 - cQ.1)) (s * (w.2 - cQ.2)) (s * (q.2 - cQ.2))
        have hsc : stDist (s • (q.1 - cQ.1), s * (q.2 - cQ.2)) (0, 0) = s * stDist q cQ := by
          unfold stDist; simp only [sub_zero, norm_smul, abs_mul, Real.norm_of_nonneg hs.le, abs_of_pos hs]
          exact (mul_max_of_nonneg _ _ hs.le).symm
        rw [hsc] at hl
        have hstep1 : ‖etaTildeKernel part (s • (w.1 - cQ.1) - s • (q.1 - cQ.1)) *
              (tempMollifier (s * (w.2 - cQ.2) - s * (q.2 - cQ.2)) : ℂ) -
            etaTildeKernel part (s • (w.1 - cQ.1)) * (tempMollifier (s * (w.2 - cQ.2)) : ℂ)‖ ≤
            C₁ * (s * (Real.sqrt d * ℓ)) :=
          hl.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hqc hs.le) hC₁_pos.le)
        refine (mul_le_mul_of_nonneg_left hstep1 (by positivity)).trans (le_of_eq ?_)
        rw [pow_succ]; ring
      · rw [hb_supp q hq, mul_zero, eNorm_zero, mul_zero]
    · -- Case B2: `k + 1 < m` and `4 * √d * s⁻¹ ≤ stDist z cQ` (far field Lipschitz)
      have hℓ_le : ℓ ≤ s⁻¹ := by
        rw [hs_inv]; exact zpow_le_zpow_right₀ (by norm_num) (by omega)
      have hz_far_s : 4 * Real.sqrt d * s⁻¹ ≤ stDist z cQ := not_lt.mp hnear
      rw [hst_cancel k w]
      refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
      rw [← lintegral_const_mul _ hb_sm.measurable.eNorm]
      refine lintegral_mono fun q => ?_
      by_cases hq : q ∈ stCube d m ν
      · have hqc : stDist q cQ ≤ Real.sqrt d * ℓ := stDist_le_of_mem_stCube d (by omega) hq hcQ_mem
        have hwc_lb : (1 / 2 : ℝ) * stDist z cQ ≤ stDist w cQ := by
          have h1 := stDist_triangle z w cQ
          rw [stDist_comm z w] at h1; linarith
        have hsc1 : stDist (s • (q.1 - cQ.1), s * (q.2 - cQ.2)) (0, 0) = s * stDist q cQ := by
          unfold stDist; simp only [sub_zero, norm_smul, abs_mul, Real.norm_of_nonneg hs.le, abs_of_pos hs]
          exact (mul_max_of_nonneg _ _ hs.le).symm
        have hsc2 : stDist (s • (w.1 - cQ.1), s * (w.2 - cQ.2)) (0, 0) = s * stDist w cQ := by
          unfold stDist; simp only [sub_zero, norm_smul, abs_mul, Real.norm_of_nonneg hs.le, abs_of_pos hs]
          exact (mul_max_of_nonneg _ _ hs.le).symm
        have hfar_cond : 2 * stDist (s • (q.1 - cQ.1), s * (q.2 - cQ.2)) (0, 0) ≤
            stDist (s • (w.1 - cQ.1), s * (w.2 - cQ.2)) (0, 0) := by
          rw [hsc1, hsc2]
          have h2 : 2 * stDist q cQ ≤ stDist w cQ := by
            have : Real.sqrt d * ℓ ≤ Real.sqrt d * s⁻¹ := mul_le_mul_of_nonneg_left hℓ_le hsqrt_pos.le
            linarith
          nlinarith
        rw [eNorm_mul, ← ofReal_norm]
        refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        have hsub1 : s • (w.1 - q.1) = s • (w.1 - cQ.1) - s • (q.1 - cQ.1) := by
          rw [← smul_sub]; congr 1; abel
        have hsub2 : s * (w.2 - q.2) = s * (w.2 - cQ.2) - s * (q.2 - cQ.2) := by ring
        rw [hsub1, hsub2]
        have hl := hlip_far (s • (w.1 - cQ.1)) (s • (q.1 - cQ.1)) (s * (w.2 - cQ.2)) (s * (q.2 - cQ.2)) hfar_cond
        rw [hsc1, hsc2] at hl
        have hpow : (1 + s * stDist w cQ) ^ (-((d : ℝ) + 3)) ≤
            (2 : ℝ) ^ (d + 3) * s ^ (-((d : ℝ) + 3)) * (stDist z cQ) ^ (-((d : ℝ) + 3)) := by
          have hlb : s * ((1 / 2 : ℝ) * stDist z cQ) ≤ 1 + s * stDist w cQ := by nlinarith
          have h1 := Real.rpow_le_rpow_of_nonpos (z := -((d : ℝ) + 3)) (by positivity) hlb (neg_nonpos.mpr (by positivity))
          rw [Real.mul_rpow hs.le (by positivity), Real.mul_rpow (by norm_num) hst_pos.le] at h1
          have h2 : (1 / 2 : ℝ) ^ (-((d : ℝ) + 3)) = (2 : ℝ) ^ (d + 3) := by
            rw [one_div, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num), inv_inv,
              ← Real.rpow_natCast (2 : ℝ) (d + 3)]; push_cast; rfl
          rw [h2] at h1
          calc (1 + s * stDist w cQ) ^ (-((d : ℝ) + 3))
              ≤ s ^ (-((d : ℝ) + 3)) * ((2 : ℝ) ^ (d + 3) * (stDist z cQ) ^ (-((d : ℝ) + 3))) := h1
            _ = _ := by ring
        have hs_red : s ^ (d + 1) * s * s ^ (-((d : ℝ) + 3)) = s⁻¹ := by
          have h1 : s ^ (d + 1) * s = s ^ ((d : ℝ) + 2) := by
            rw [← pow_succ, ← Real.rpow_natCast]; congr 1; push_cast; ring
          rw [h1, ← Real.rpow_add hs, ← Real.rpow_neg_one s]; congr 1; ring
        have hwc_nn : 0 ≤ stDist w cQ := stDist_nonneg _ _
        have hstep1 : C₁ * (s * stDist q cQ) * (1 + s * stDist w cQ) ^ (-((d : ℝ) + 3)) ≤
            C₁ * (s * (Real.sqrt d * ℓ)) *
              ((2 : ℝ) ^ (d + 3) * s ^ (-((d : ℝ) + 3)) * (stDist z cQ) ^ (-((d : ℝ) + 3))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hqc hs.le) hC₁_pos.le)
            hpow (Real.rpow_nonneg (by positivity) _) (by positivity)
        refine (mul_le_mul_of_nonneg_left (hl.trans hstep1) (by positivity)).trans (le_of_eq ?_)
        calc s ^ (d + 1) * (C₁ * (s * (Real.sqrt d * ℓ)) *
              ((2 : ℝ) ^ (d + 3) * s ^ (-((d : ℝ) + 3)) * (stDist z cQ) ^ (-((d : ℝ) + 3))))
            = C₁ * Real.sqrt d * (2 : ℝ) ^ (d + 3) * ℓ * (s ^ (d + 1) * s * s ^ (-((d : ℝ) + 3))) *
                (stDist z cQ) ^ (-((d : ℝ) + 3)) := by ring
          _ = _ := by rw [hs_red]
      · rw [hb_supp q hq, mul_zero, eNorm_zero, mul_zero]
  -- Integrate `M k z` over `{z | 4 * √d * ℓ ≤ stDist z cQ}` and sum over `k : ℕ`
  refine ⟨M, hM_meas, hpt_M, ?_⟩
  let Sfar : Set (Space d × ℝ) := {z : Space d × ℝ | 4 * Real.sqrt d * ℓ ≤ stDist z cQ}
  have hsqrt_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < d))
  have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt d := by rw [Real.one_le_sqrt]; exact_mod_cast (by omega : 1 ≤ d)
  -- Termwise bound for `∫⁻ z in Sfar, M k z`:
  have hterm_int : ∀ k : ℕ,
      ∫⁻ z in Sfar, M k z ∂(volume.prod volume) ≤
        (if m ≤ ((k + 1 : ℕ) : ℤ) then
          ENNReal.ofReal (C₀ * (2 : ℝ) ^ (d + 2) * C_tail1 * ((2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) * ℓ⁻¹))
        else
          ENNReal.ofReal ((C_B1 + C_B2) * (ℓ * (2 : ℝ) ^ ((k + 1 : ℕ) : ℤ)))) * Ib := by
    intro k
    let s : ℝ := (2 : ℝ) ^ ((k + 1 : ℕ) : ℤ)
    have hs : 0 < s := by positivity
    have hsinv : s⁻¹ = (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) := by dsimp only [s]; rw [zpow_neg]
    dsimp only [M]
    split_ifs with hmk
    · -- Case A: `m ≤ k + 1`
      have hm1 : Measurable fun z : Space d × ℝ =>
          ENNReal.ofReal (C₀ * (2 : ℝ) ^ (d + 2) * s⁻¹ * (stDist z cQ) ^ (-((d : ℝ) + 2))) :=
        ENNReal.continuous_ofReal.measurable.comp (measurable_const.mul (hst_c.measurable.pow_const _))
      rw [lintegral_mul_const _ hm1]
      refine mul_le_mul' ?_ le_rfl
      have hpull : (fun z : Space d × ℝ =>
          ENNReal.ofReal (C₀ * (2 : ℝ) ^ (d + 2) * s⁻¹ * (stDist z cQ) ^ (-((d : ℝ) + 2)))) =
          fun z => ENNReal.ofReal (C₀ * (2 : ℝ) ^ (d + 2) * s⁻¹) *
            ENNReal.ofReal ((stDist z cQ) ^ (-((d + 1 : ℝ) + 1))) := by
        funext z
        rw [ENNReal.ofReal_mul (by positivity)]
        congr 3; ring
      have hm_tail1 : Measurable fun z : Space d × ℝ =>
          ENNReal.ofReal ((stDist z cQ) ^ (-((d + 1 : ℝ) + 1))) :=
        ENNReal.continuous_ofReal.measurable.comp (hst_c.measurable.pow_const _)
      rw [hpull, lintegral_const_mul _ hm_tail1]
      have htail := lintegral_stDist_tail_le d (by omega) cQ (α := 1) one_pos (by positivity : 0 < 4 * Real.sqrt d * ℓ)
      refine (mul_le_mul' le_rfl htail).trans ?_
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 : (4 * Real.sqrt d * ℓ) ^ (-1 : ℝ) ≤ ℓ⁻¹ := by
        rw [Real.rpow_neg_one]; exact inv_anti₀ hℓ_pos (by nlinarith)
      rw [← hsinv, ← hc_vol, ← hCt1]
      calc C₀ * (2 : ℝ) ^ (d + 2) * s⁻¹ * (C_tail1 * (4 * Real.sqrt d * ℓ) ^ (-1 : ℝ))
          ≤ C₀ * (2 : ℝ) ^ (d + 2) * s⁻¹ * (C_tail1 * ℓ⁻¹) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hCt1_pos.le) (by positivity)
        _ = C₀ * (2 : ℝ) ^ (d + 2) * C_tail1 * (s⁻¹ * ℓ⁻¹) := by ring
    · -- Case B: `k + 1 < m`
      let S1 : Set (Space d × ℝ) := {z : Space d × ℝ | stDist z cQ < 4 * Real.sqrt d * s⁻¹}
      let S2 : Set (Space d × ℝ) := {z : Space d × ℝ | 4 * Real.sqrt d * s⁻¹ ≤ stDist z cQ}
      have hS1_m : MeasurableSet S1 := measurableSet_lt hst_c.measurable measurable_const
      have hpt_sum : ∀ z : Space d × ℝ,
          (if stDist z cQ < 4 * Real.sqrt d * s⁻¹ then
            ENNReal.ofReal (C₁ * Real.sqrt d * ℓ * s ^ (d + 2)) * Ib
          else
            ENNReal.ofReal (C₁ * Real.sqrt d * (2 : ℝ) ^ (d + 3) * ℓ * s⁻¹ * (stDist z cQ) ^ (-((d : ℝ) + 3))) * Ib) ≤
          S1.indicator (fun _ => ENNReal.ofReal (C₁ * Real.sqrt d * ℓ * s ^ (d + 2)) * Ib) z +
          S2.indicator (fun z => ENNReal.ofReal (C₁ * Real.sqrt d * (2 : ℝ) ^ (d + 3) * ℓ * s⁻¹ *
            (stDist z cQ) ^ (-((d : ℝ) + 3))) * Ib) z := by
        intro z
        split_ifs with hlt
        · rw [Set.indicator_of_mem hlt]; exact le_self_add
        · rw [Set.indicator_of_mem (show z ∈ S2 from not_lt.mp hlt)]; exact le_add_self
      have hS1_int : ∫⁻ z in Sfar,
          S1.indicator (fun _ => ENNReal.ofReal (C₁ * Real.sqrt d * ℓ * s ^ (d + 2)) * Ib) z ∂(volume.prod volume) ≤
          ENNReal.ofReal (C_B1 * (ℓ * s)) * Ib := by
        calc ∫⁻ z in Sfar, S1.indicator (fun _ => ENNReal.ofReal (C₁ * Real.sqrt d * ℓ * s ^ (d + 2)) * Ib) z
              ∂(volume.prod volume)
            ≤ ∫⁻ z : Space d × ℝ, S1.indicator (fun _ => ENNReal.ofReal (C₁ * Real.sqrt d * ℓ * s ^ (d + 2)) * Ib) z
              ∂(volume.prod volume) := setLIntegral_le_lintegral _ _
          _ = ENNReal.ofReal (C₁ * Real.sqrt d * ℓ * s ^ (d + 2)) * Ib * (volume.prod volume) S1 := by
              rw [lintegral_indicator hS1_m, setLIntegral_const]
          _ ≤ ENNReal.ofReal (C₁ * Real.sqrt d * ℓ * s ^ (d + 2)) * Ib *
                ENNReal.ofReal (c_vol * (4 * Real.sqrt d * s⁻¹) ^ (d + 1)) := by
              have hsub1 : S1 ⊆ {z : Space d × ℝ | stDist z cQ ≤ 4 * Real.sqrt d * s⁻¹} :=
                fun z hz => show stDist z cQ ≤ 4 * Real.sqrt d * s⁻¹ from
                  le_of_lt (show stDist z cQ < 4 * Real.sqrt d * s⁻¹ from hz)
              refine mul_le_mul' le_rfl ((measure_mono hsub1).trans
                (volume_stDist_le d (by omega) cQ (by positivity)))
          _ = ENNReal.ofReal (C_B1 * (ℓ * s)) * Ib := by
              rw [mul_right_comm, ← ENNReal.ofReal_mul (by positivity)]
              congr 2
              rw [hCB1, mul_pow (4 * Real.sqrt d) s⁻¹ (d + 1)]
              have hs_cancel : s ^ (d + 2) * (s⁻¹) ^ (d + 1) = s := by
                rw [pow_succ, mul_assoc, mul_comm s, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hs.ne', one_pow, one_mul]
              calc C₁ * Real.sqrt d * ℓ * s ^ (d + 2) * (c_vol * ((4 * Real.sqrt d) ^ (d + 1) * (s⁻¹) ^ (d + 1)))
                  = C₁ * Real.sqrt d * c_vol * (4 * Real.sqrt d) ^ (d + 1) * (ℓ * (s ^ (d + 2) * (s⁻¹) ^ (d + 1))) := by ring
                _ = C₁ * Real.sqrt d * c_vol * (4 * Real.sqrt d) ^ (d + 1) * (ℓ * s) := by rw [hs_cancel]
      have hS2_int : ∫⁻ z in Sfar,
          S2.indicator (fun z => ENNReal.ofReal (C₁ * Real.sqrt d * (2 : ℝ) ^ (d + 3) * ℓ * s⁻¹ *
            (stDist z cQ) ^ (-((d : ℝ) + 3))) * Ib) z ∂(volume.prod volume) ≤
          ENNReal.ofReal (C_B2 * (ℓ * s)) * Ib := by
        have hS2_m : MeasurableSet S2 := measurableSet_le measurable_const hst_c.measurable
        calc ∫⁻ z in Sfar, S2.indicator (fun z => ENNReal.ofReal (C₁ * Real.sqrt d * (2 : ℝ) ^ (d + 3) * ℓ * s⁻¹ *
                (stDist z cQ) ^ (-((d : ℝ) + 3))) * Ib) z ∂(volume.prod volume)
            ≤ ∫⁻ z : Space d × ℝ, S2.indicator (fun z => ENNReal.ofReal (C₁ * Real.sqrt d * (2 : ℝ) ^ (d + 3) * ℓ * s⁻¹ *
                (stDist z cQ) ^ (-((d : ℝ) + 3))) * Ib) z ∂(volume.prod volume) := setLIntegral_le_lintegral _ _
          _ = (∫⁻ z in S2, ENNReal.ofReal (C₁ * Real.sqrt d * (2 : ℝ) ^ (d + 3) * ℓ * s⁻¹ *
                (stDist z cQ) ^ (-((d : ℝ) + 3))) ∂(volume.prod volume)) * Ib := by
              have hm_s2 : Measurable fun z : Space d × ℝ =>
                  ENNReal.ofReal (C₁ * Real.sqrt d * (2 : ℝ) ^ (d + 3) * ℓ * s⁻¹ *
                    (stDist z cQ) ^ (-((d : ℝ) + 3))) :=
                ENNReal.continuous_ofReal.measurable.comp (measurable_const.mul (hst_c.measurable.pow_const _))
              rw [lintegral_indicator hS2_m, lintegral_mul_const _ hm_s2]
          _ ≤ ENNReal.ofReal (C_B2 * (ℓ * s)) * Ib := by
              refine mul_le_mul' ?_ le_rfl
              have hpull : (fun z : Space d × ℝ =>
                  ENNReal.ofReal (C₁ * Real.sqrt d * (2 : ℝ) ^ (d + 3) * ℓ * s⁻¹ *
                    (stDist z cQ) ^ (-((d : ℝ) + 3)))) =
                  fun z => ENNReal.ofReal (C₁ * Real.sqrt d * (2 : ℝ) ^ (d + 3) * ℓ * s⁻¹) *
                    ENNReal.ofReal ((stDist z cQ) ^ (-((d + 1 : ℝ) + 2))) := by
                funext z; rw [ENNReal.ofReal_mul (by positivity)]; congr 3; ring
              have hm_tail2 : Measurable fun z : Space d × ℝ =>
                  ENNReal.ofReal ((stDist z cQ) ^ (-((d + 1 : ℝ) + 2))) :=
                ENNReal.continuous_ofReal.measurable.comp (hst_c.measurable.pow_const _)
              rw [hpull, lintegral_const_mul _ hm_tail2]
              have htail := lintegral_stDist_tail_le d (by omega) cQ (α := 2) (by norm_num)
                (by positivity : 0 < 4 * Real.sqrt d * s⁻¹)
              refine (mul_le_mul' le_rfl htail).trans ?_
              rw [← ENNReal.ofReal_mul (by positivity)]
              refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
              rw [← hc_vol, ← hCt2, hCB2, Real.mul_rpow (by positivity) (by positivity),
                Real.inv_rpow hs.le, ← Real.rpow_neg hs.le, neg_neg, Real.rpow_two]
              have hs_cancel : s⁻¹ * s ^ 2 = s := by rw [sq, inv_mul_cancel_left₀ hs.ne']
              calc C₁ * Real.sqrt d * (2 : ℝ) ^ (d + 3) * ℓ * s⁻¹ *
                    (C_tail2 * ((4 * Real.sqrt d) ^ (-2 : ℝ) * s ^ 2))
                  = C₁ * Real.sqrt d * (2 : ℝ) ^ (d + 3) * C_tail2 * (4 * Real.sqrt d) ^ (-2 : ℝ) *
                      (ℓ * (s⁻¹ * s ^ 2)) := by ring
                _ = _ := by rw [hs_cancel]
      refine (lintegral_mono hpt_sum).trans ?_
      rw [lintegral_add_left (measurable_const.indicator hS1_m)]
      refine (add_le_add hS1_int hS2_int).trans (le_of_eq ?_)
      rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 2; ring
  -- Sum `hterm_int` over `k : ℕ`: geometric series for `m ≤ k + 1` and `k + 1 < m`!
  refine (tsum_le_tsum hterm_int).trans ?_
  rw [ENNReal.tsum_mul_right]
  refine mul_le_mul' ?_ le_rfl
  -- Split `∑' k` into `m ≤ k + 1` and `k + 1 < m`
  have hsplit_sum : (∑' k : ℕ, if m ≤ ((k + 1 : ℕ) : ℤ) then
        ENNReal.ofReal (C₀ * (2 : ℝ) ^ (d + 2) * C_tail1 * ((2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) * ℓ⁻¹))
      else ENNReal.ofReal ((C_B1 + C_B2) * (ℓ * (2 : ℝ) ^ ((k + 1 : ℕ) : ℤ)))) ≤
      (∑' k : ℕ, if m ≤ ((k + 1 : ℕ) : ℤ) then
        ENNReal.ofReal (C₀ * (2 : ℝ) ^ (d + 2) * C_tail1 * ((2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) * ℓ⁻¹)) else 0) +
      (∑' k : ℕ, if ((k + 1 : ℕ) : ℤ) < m then
        ENNReal.ofReal ((C_B1 + C_B2) * (ℓ * (2 : ℝ) ^ ((k + 1 : ℕ) : ℤ))) else 0) := by
    rw [← ENNReal.tsum_add]
    refine tsum_le_tsum fun k => ?_
    by_cases hmk : m ≤ ((k + 1 : ℕ) : ℤ)
    · have hnot : ¬ (((k + 1 : ℕ) : ℤ) < m) := not_lt.mpr hmk
      simp only [hmk, hnot, ↓reduceIte, add_zero, le_rfl]
    · have hlt : ((k + 1 : ℕ) : ℤ) < m := not_le.mp hmk
      simp only [hmk, hlt, ↓reduceIte, zero_add, le_rfl]
  refine hsplit_sum.trans ?_
  have hsumA : (∑' k : ℕ, if m ≤ ((k + 1 : ℕ) : ℤ) then
        ENNReal.ofReal (C₀ * (2 : ℝ) ^ (d + 2) * C_tail1 * ((2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) * ℓ⁻¹)) else 0) ≤
      ENNReal.ofReal C_A := by
    have hfin : ∀ N : ℕ,
        ∑ k ∈ Finset.range N, (if m ≤ ((k + 1 : ℕ) : ℤ) then
          ENNReal.ofReal (C₀ * (2 : ℝ) ^ (d + 2) * C_tail1 * ((2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) * ℓ⁻¹)) else 0) ≤
        ENNReal.ofReal C_A := by
      intro N
      have hterm_le : ∀ k : ℕ, (if m ≤ ((k + 1 : ℕ) : ℤ) then
            ENNReal.ofReal (C₀ * (2 : ℝ) ^ (d + 2) * C_tail1 * ((2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) * ℓ⁻¹)) else 0) =
          (if m ≤ ((k + 1 : ℕ) : ℤ) then
            ENNReal.ofReal (C₀ * (2 : ℝ) ^ (d + 2) * C_tail1 * (1 / 2 : ℝ) ^ ((k + 1 : ℤ) - m).toNat) else 0) := by
        intro k; split_ifs with hmk
        · congr 2
          have h1 : (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) * ℓ⁻¹ = (1 / 2 : ℝ) ^ ((k + 1 : ℤ) - m).toNat := by
            dsimp only [ℓ]; rw [← zpow_neg, neg_neg, ← zpow_add₀ (by norm_num),
              one_div, inv_pow, ← zpow_natCast, ← zpow_neg]
            congr 1; omega
          rw [h1]
        · rfl
      simp_rw [hterm_le]
      let f : ℕ → ℕ := fun k => (((k + 1 : ℕ) : ℤ) - m).toNat
      let G : ℕ → ℝ≥0∞ := fun r => ENNReal.ofReal (C₀ * (2 : ℝ) ^ (d + 2) * C_tail1 * (1 / 2 : ℝ) ^ r)
      have hinj : ∀ a ∈ (Finset.range N).filter (fun k => m ≤ ((k + 1 : ℕ) : ℤ)),
          ∀ b ∈ (Finset.range N).filter (fun k => m ≤ ((k + 1 : ℕ) : ℤ)), f a = f b → a = b := by
        intro a ha b hb hab
        have ha' := (Finset.mem_filter.mp ha).2
        have hb' := (Finset.mem_filter.mp hb).2
        dsimp only [f] at hab
        omega
      calc ∑ k ∈ Finset.range N, (if m ≤ ((k + 1 : ℕ) : ℤ) then G (f k) else 0)
          = ∑ k ∈ (Finset.range N).filter (fun k => m ≤ ((k + 1 : ℕ) : ℤ)), G (f k) := by
            rw [Finset.sum_filter]
        _ = ∑ r ∈ ((Finset.range N).filter (fun k => m ≤ ((k + 1 : ℕ) : ℤ))).image f, G r :=
            (Finset.sum_image hinj).symm
        _ ≤ ∑' r : ℕ, G r := by
            rw [tsum_eq_iSup_sum]
            exact le_iSup (fun t : Finset ℕ => ∑ r ∈ t, G r) _
        _ = ENNReal.ofReal C_A := by
            dsimp only [G]
            rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity)
              ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _),
              tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num), hCA]
            congr 1; norm_num
    exact ENNReal.tsum_le_of_sum_range_le hfin
  have hsumB : (∑' k : ℕ, if ((k + 1 : ℕ) : ℤ) < m then
        ENNReal.ofReal ((C_B1 + C_B2) * (ℓ * (2 : ℝ) ^ ((k + 1 : ℕ) : ℤ))) else 0) ≤
      ENNReal.ofReal ((C_B1 + C_B2) * 2) := by
    have hfin : ∀ N : ℕ,
        ∑ k ∈ Finset.range N, (if ((k + 1 : ℕ) : ℤ) < m then
          ENNReal.ofReal ((C_B1 + C_B2) * (ℓ * (2 : ℝ) ^ ((k + 1 : ℕ) : ℤ))) else 0) ≤
        ENNReal.ofReal ((C_B1 + C_B2) * 2) := by
      intro N
      let f : ℕ → ℕ := fun k => (m - ((k + 1 : ℕ) : ℤ)).toNat
      let G : ℕ → ℝ≥0∞ := fun r => ENNReal.ofReal ((C_B1 + C_B2) * (1 / 2 : ℝ) ^ r)
      have hterm_le : ∀ k : ℕ, (if ((k + 1 : ℕ) : ℤ) < m then
            ENNReal.ofReal ((C_B1 + C_B2) * (ℓ * (2 : ℝ) ^ ((k + 1 : ℕ) : ℤ))) else 0) =
          (if ((k + 1 : ℕ) : ℤ) < m then G (f k) else 0) := by
        intro k; split_ifs with hlt
        · dsimp only [G]; congr 2
          have h1 : ℓ * (2 : ℝ) ^ ((k + 1 : ℕ) : ℤ) = (1 / 2 : ℝ) ^ f k := by
            dsimp only [ℓ, f]; rw [← zpow_add₀ (by norm_num), one_div, inv_pow, ← zpow_natCast, ← zpow_neg]
            congr 1; omega
          rw [h1]
        · rfl
      simp_rw [hterm_le]
      have hinj : ∀ a ∈ (Finset.range N).filter (fun k => ((k + 1 : ℕ) : ℤ) < m),
          ∀ b ∈ (Finset.range N).filter (fun k => ((k + 1 : ℕ) : ℤ) < m), f a = f b → a = b := by
        intro a ha b hb hab
        have ha' := (Finset.mem_filter.mp ha).2
        have hb' := (Finset.mem_filter.mp hb).2
        dsimp only [f] at hab
        omega
      calc ∑ k ∈ Finset.range N, (if ((k + 1 : ℕ) : ℤ) < m then G (f k) else 0)
          = ∑ k ∈ (Finset.range N).filter (fun k => ((k + 1 : ℕ) : ℤ) < m), G (f k) := by rw [Finset.sum_filter]
        _ = ∑ r ∈ ((Finset.range N).filter (fun k => ((k + 1 : ℕ) : ℤ) < m)).image f, G r :=
            (Finset.sum_image hinj).symm
        _ ≤ ∑' r : ℕ, G r := by
            rw [tsum_eq_iSup_sum]
            exact le_iSup (fun t : Finset ℕ => ∑ r ∈ t, G r) _
        _ = ENNReal.ofReal ((C_B1 + C_B2) * 2) := by
            dsimp only [G]
            rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity)
              ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _),
              tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
            congr 1; norm_num
    exact ENNReal.tsum_le_of_sum_range_le hfin
  refine (add_le_add hsumA hsumB).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), hCbad]

end

end ZeroLossLocalSmoothing.Proofs
