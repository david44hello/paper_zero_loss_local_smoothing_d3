-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ZeroLossLocalSmoothing.Defs
public import Mathlib.Analysis.Normed.Operator.Extend
public import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-!
# Analytic Extensions and Canonical Representatives

Provides:
1. **`exists_unique_bounded_extension_sphereConvOp` (Theorem 1.1(ii) bounded extension)**:
   Given the dense-domain `L^p(ν) → L^p(ℝ^d)` estimate for `sphereConvOp ψ` on bounded
   measurable compactly supported data `h` on `ℝ^d × (0, ∞)` (where
   `dν(y, r) = 1_{r > 0} r^{d-1} dy dr`), constructs the **unique** bounded linear operator
   `T : Lp ℂ (ENNReal.ofReal p) (sphInputMeasure d) →L[ℂ] Lp ℂ (ENNReal.ofReal p) volume`
   with `‖T‖ ≤ C` agreeing almost everywhere with `sphereConvOp ψ h` on the dense domain.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace ZeroLossLocalSmoothing.Proofs

noncomputable section

/-- The weighted input measure `dν(y, r) = 1_{r > 0} r^{d-1} dy dr` on `ℝ^d × ℝ`
appearing on the right-hand side of Theorem 1.1(ii) (`thm:sph`(ii)). -/
def sphInputMeasure (d : ℕ) : Measure (Space d × ℝ) :=
  (volume : Measure (Space d)).prod
    (((volume : Measure ℝ).restrict (Ioi (0 : ℝ))).withDensity
      (fun r : ℝ => ENNReal.ofReal (r ^ (d - 1))))

/-- Predicate for bounded measurable data supported in a compact cylinder
`‖y‖ ≤ R₂, r ∈ [R₁, R₂]` separated from `r = 0`. -/
def IsDenseSphData {d : ℕ} (h : Space d × ℝ → ℂ) : Prop :=
  AEStronglyMeasurable h (volume.prod volume) ∧
  ∃ M R₁ R₂ : ℝ, 0 < R₁ ∧ R₁ < R₂ ∧
    (∀ z, ‖h z‖ ≤ M) ∧
    (∀ y r, h (y, r) ≠ 0 → ‖y‖ ≤ R₂ ∧ r ∈ Icc R₁ R₂)

private lemma sigmaFinite_sphRadial (d : ℕ) :
    SigmaFinite (((volume : Measure ℝ).restrict (Ioi (0 : ℝ))).withDensity
      (fun r : ℝ => ENNReal.ofReal (r ^ (d - 1)))) := by
  haveI : IsLocallyFiniteMeasure (((volume : Measure ℝ).restrict (Ioi (0 : ℝ))).withDensity
      (fun r : ℝ => ENNReal.ofReal (r ^ (d - 1)))) := by
    constructor
    intro r
    refine ⟨Metric.ball r 1, Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one), ?_⟩
    rw [withDensity_apply _ measurableSet_ball]
    have hle : ∀ t ∈ Metric.ball r 1,
        ENNReal.ofReal (t ^ (d - 1)) ≤ ENNReal.ofReal ((|r| + 1) ^ (d - 1)) := by
      intro t ht
      apply ENNReal.ofReal_le_ofReal
      by_cases ht0 : 0 ≤ t
      · apply pow_le_pow_left₀ ht0
        have hdist : |t - r| < 1 := by simpa [Real.dist_eq] using Metric.mem_ball.mp ht
        have h1 : t ≤ |r| + 1 := by
          have := abs_sub_abs_le_abs_sub t r
          rw [abs_of_nonneg ht0] at this
          linarith
        exact h1
      · by_cases hodd : Odd (d - 1)
        · exact (hodd.pow_nonpos (le_of_not_ge ht0)).trans (pow_nonneg (by positivity) _)
        · have heven : Even (d - 1) := Nat.not_odd_iff_even.mp hodd
          have habs : |t| ≤ |r| + 1 := by
            have hdist : |t - r| < 1 := by simpa [Real.dist_eq] using Metric.mem_ball.mp ht
            have := abs_sub_abs_le_abs_sub t r
            linarith
          have hpow : t ^ (d - 1) = |t| ^ (d - 1) := by
            rcases heven with ⟨k, hk⟩
            rw [hk, ← two_mul, pow_mul, pow_mul, sq_abs]
          rw [hpow]
          exact pow_le_pow_left₀ (abs_nonneg t) habs _
    calc ∫⁻ t in Metric.ball r 1, ENNReal.ofReal (t ^ (d - 1))
          ∂((volume : Measure ℝ).restrict (Ioi (0 : ℝ)))
        ≤ ∫⁻ _ in Metric.ball r 1, ENNReal.ofReal ((|r| + 1) ^ (d - 1))
            ∂((volume : Measure ℝ).restrict (Ioi (0 : ℝ))) :=
          setLIntegral_mono' measurableSet_ball fun t ht => hle t ht
      _ = ENNReal.ofReal ((|r| + 1) ^ (d - 1)) *
            ((volume : Measure ℝ).restrict (Ioi (0 : ℝ))) (Metric.ball r 1) := by
          simp [setLIntegral_const]
      _ ≤ ENNReal.ofReal ((|r| + 1) ^ (d - 1)) * volume (Metric.ball r 1) := by
          gcongr
          exact Measure.restrict_le_self
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top
  exact sigmaFinite_of_locallyFinite

private lemma lintegral_sphInputMeasure_eq {d : ℕ} (f : Space d × ℝ → ℝ≥0∞)
    (hf : Measurable f) :
    ∫⁻ z, f z ∂(sphInputMeasure d) =
      ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (d - 1)) * ∫⁻ y : Space d, f (y, r) := by
  haveI : SigmaFinite (((volume : Measure ℝ).restrict (Ioi (0 : ℝ))).withDensity
      (fun r : ℝ => ENNReal.ofReal (r ^ (d - 1)))) := sigmaFinite_sphRadial d
  rw [sphInputMeasure, lintegral_prod_symm _ hf.aemeasurable]
  rw [lintegral_withDensity_eq_lintegral_mul]
  · refine setLIntegral_congr_fun measurableSet_Ioi (fun r _ => rfl)
  · exact (continuous_pow (d - 1)).measurable.ennreal_ofReal
  · exact hf.lintegral_prod_left'

private lemma eLpNorm_sphInputMeasure_eq {d : ℕ} {p : ℝ} (hp : 0 < p)
    {h : Space d × ℝ → ℂ} (hh : AEStronglyMeasurable h (sphInputMeasure d)) :
    eLpNorm h (ENNReal.ofReal p) (sphInputMeasure d) =
      (∫⁻ r in Ioi (0 : ℝ),
        ENNReal.ofReal (r ^ (d - 1)) *
          ∫⁻ y : Space d, (ENNReal.ofReal ‖h (y, r)‖) ^ p) ^ (1 / p) := by
  have hp_ne0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  have hp_top : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  have hpt : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp.le
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 hp_top hh, hpt]
  congr 1
  let g := hh.mk h
  have hg_meas : Measurable (fun z => ‖g z‖ₑ ^ p) :=
    hh.stronglyMeasurable_mk.measurable.enorm.pow_const p
  have h_ae : h =ᵐ[sphInputMeasure d] g := hh.ae_eq_mk
  have h1 : ∫⁻ z, ‖h z‖ₑ ^ p ∂(sphInputMeasure d) = ∫⁻ z, ‖g z‖ₑ ^ p ∂(sphInputMeasure d) := by
    refine lintegral_congr_ae (h_ae.mono fun z hz => ?_)
    simp [hz]
  rw [h1, lintegral_sphInputMeasure_eq _ hg_meas]
  haveI : SigmaFinite (((volume : Measure ℝ).restrict (Ioi (0 : ℝ))).withDensity
      (fun r : ℝ => ENNReal.ofReal (r ^ (d - 1)))) := sigmaFinite_sphRadial d
  have h_ae_r : ∀ᵐ r ∂(((volume : Measure ℝ).restrict (Ioi (0 : ℝ))).withDensity
      (fun r : ℝ => ENNReal.ofReal (r ^ (d - 1)))),
      ∀ᵐ y ∂(volume : Measure (Space d)), h (y, r) = g (y, r) := by
    have hswap : ∀ᵐ z : ℝ × Space d ∂((((volume : Measure ℝ).restrict (Ioi (0 : ℝ))).withDensity
        (fun r : ℝ => ENNReal.ofReal (r ^ (d - 1)))).prod (volume : Measure (Space d))),
        h (z.2, z.1) = g (z.2, z.1) := by
      have hmp := Measure.measurePreserving_swap
        (μ := (((volume : Measure ℝ).restrict (Ioi (0 : ℝ))).withDensity
          (fun r : ℝ => ENNReal.ofReal (r ^ (d - 1)))))
        (ν := (volume : Measure (Space d)))
      exact hmp.quasiMeasurePreserving.ae (h_ae.mono fun z hz => hz)
    exact Measure.ae_ae_of_ae_prod hswap
  have h_ae_r' : ∀ᵐ r ∂((volume : Measure ℝ).restrict (Ioi (0 : ℝ))),
      ∀ᵐ y ∂(volume : Measure (Space d)), h (y, r) = g (y, r) := by
    rw [ae_withDensity_iff ((continuous_pow (d - 1)).measurable.ennreal_ofReal)] at h_ae_r
    filter_upwards [h_ae_r, ae_restrict_mem measurableSet_Ioi] with r hr hr_pos
    apply hr
    exact (ENNReal.ofReal_pos.mpr (pow_pos hr_pos _)).ne'
  refine lintegral_congr_ae ?_
  filter_upwards [h_ae_r', ae_restrict_mem measurableSet_Ioi] with r hr _
  congr 1
  refine lintegral_congr_ae (hr.mono fun y hy => ?_)
  dsimp only
  rw [← hy]
  congr 1
  rw [ENNReal.ofReal_eq_coe_nnreal (norm_nonneg _)]
  rfl

private lemma aestronglyMeasurable_sphInput_of_prod {d : ℕ} {h : Space d × ℝ → ℂ}
    (hh : AEStronglyMeasurable h (volume.prod volume)) :
    AEStronglyMeasurable h (sphInputMeasure d) := by
  haveI : SigmaFinite (((volume : Measure ℝ).restrict (Ioi (0 : ℝ))).withDensity
      (fun r : ℝ => ENNReal.ofReal (r ^ (d - 1)))) := sigmaFinite_sphRadial d
  have h_ac_r : (((volume : Measure ℝ).restrict (Ioi (0 : ℝ))).withDensity
      (fun r : ℝ => ENNReal.ofReal (r ^ (d - 1)))) ≪ (volume : Measure ℝ) :=
    (withDensity_absolutelyContinuous _ _).trans Measure.restrict_le_self.absolutelyContinuous
  have h_ac : sphInputMeasure d ≪ (volume : Measure (Space d)).prod (volume : Measure ℝ) :=
    Measure.AbsolutelyContinuous.rfl.prod h_ac_r
  exact hh.mono_ac h_ac

private lemma memLp_of_isDenseSphData {d : ℕ} {p : ℝ} (hp : 0 < p)
    {h : Space d × ℝ → ℂ} (hh : IsDenseSphData h) :
    MemLp h (ENNReal.ofReal p) (sphInputMeasure d) := by
  rcases hh with ⟨hmeas, M, R₁, R₂, hR₁, hR₁₂, hM, hsupp⟩
  have hmeas' : AEStronglyMeasurable h (sphInputMeasure d) :=
    aestronglyMeasurable_sphInput_of_prod hmeas
  have hp_ne0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  refine (memLp_iff_eLpNorm_of_ne_zero hp_ne0).mpr ?_
  have hlt : eLpNorm h (ENNReal.ofReal p) (sphInputMeasure d) < ⊤ := by
    rw [eLpNorm_sphInputMeasure_eq hp hmeas']
    apply ENNReal.rpow_lt_top_of_nonneg (by positivity)
    have h_inner : ∀ r ∈ Ioi (0 : ℝ),
        ENNReal.ofReal (r ^ (d - 1)) * ∫⁻ y : Space d, (ENNReal.ofReal ‖h (y, r)‖) ^ p ≤
          (Icc R₁ R₂).indicator
            (fun _ => ENNReal.ofReal (R₂ ^ (d - 1)) *
              ((ENNReal.ofReal (max M 0)) ^ p * volume (Metric.closedBall (0 : Space d) R₂))) r := by
      intro r hr_pos
      by_cases hr : r ∈ Icc R₁ R₂
      · rw [indicator_of_mem hr]
        have h1 : ENNReal.ofReal (r ^ (d - 1)) ≤ ENNReal.ofReal (R₂ ^ (d - 1)) :=
          ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hr_pos.le hr.2 _)
        have h2 : ∫⁻ y : Space d, (ENNReal.ofReal ‖h (y, r)‖) ^ p ≤
            (ENNReal.ofReal (max M 0)) ^ p * volume (Metric.closedBall (0 : Space d) R₂) := by
          calc ∫⁻ y : Space d, (ENNReal.ofReal ‖h (y, r)‖) ^ p
              ≤ ∫⁻ y : Space d, (Metric.closedBall (0 : Space d) R₂).indicator
                  (fun _ => (ENNReal.ofReal (max M 0)) ^ p) y := by
                refine lintegral_mono fun y => ?_
                by_cases hy : y ∈ Metric.closedBall (0 : Space d) R₂
                · rw [indicator_of_mem hy]
                  exact ENNReal.rpow_le_rpow
                    (ENNReal.ofReal_le_ofReal ((hM (y, r)).trans (le_max_left M 0))) hp.le
                · rw [indicator_of_notMem hy]
                  have hzero : h (y, r) = 0 := by
                    by_contra hne
                    have hle := (hsupp y r hne).1
                    exact hy (by simpa [Metric.mem_closedBall, dist_zero_right] using hle)
                  simp [hzero, ENNReal.zero_rpow_of_pos hp]
            _ = (ENNReal.ofReal (max M 0)) ^ p * volume (Metric.closedBall (0 : Space d) R₂) := by
                rw [lintegral_indicator Metric.isClosed_closedBall.measurableSet, setLIntegral_const]
        exact mul_le_mul' h1 h2
      · rw [indicator_of_notMem hr]
        have hzero : ∀ y : Space d, h (y, r) = 0 := fun y => by
          by_contra hne
          exact hr (hsupp y r hne).2
        simp [hzero, ENNReal.zero_rpow_of_pos hp]
    have hfin_const :
        ENNReal.ofReal (R₂ ^ (d - 1)) *
          ((ENNReal.ofReal (max M 0)) ^ p * volume (Metric.closedBall (0 : Space d) R₂)) < ⊤ :=
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hp.le ENNReal.ofReal_ne_top)
          measure_closedBall_lt_top)
    have hlt_int : ∫⁻ r in Ioi (0 : ℝ),
        ENNReal.ofReal (r ^ (d - 1)) * ∫⁻ y : Space d, (ENNReal.ofReal ‖h (y, r)‖) ^ p < ⊤ := by
      calc ∫⁻ r in Ioi (0 : ℝ),
            ENNReal.ofReal (r ^ (d - 1)) * ∫⁻ y : Space d, (ENNReal.ofReal ‖h (y, r)‖) ^ p
          ≤ ∫⁻ r in Ioi (0 : ℝ), (Icc R₁ R₂).indicator
              (fun _ => ENNReal.ofReal (R₂ ^ (d - 1)) *
                ((ENNReal.ofReal (max M 0)) ^ p * volume (Metric.closedBall (0 : Space d) R₂))) r :=
            setLIntegral_mono' measurableSet_Ioi h_inner
        _ ≤ ∫⁻ r : ℝ, (Icc R₁ R₂).indicator
              (fun _ => ENNReal.ofReal (R₂ ^ (d - 1)) *
                ((ENNReal.ofReal (max M 0)) ^ p * volume (Metric.closedBall (0 : Space d) R₂))) r :=
            setLIntegral_le_lintegral _ _
        _ = ENNReal.ofReal (R₂ ^ (d - 1)) *
              ((ENNReal.ofReal (max M 0)) ^ p * volume (Metric.closedBall (0 : Space d) R₂)) *
              volume (Icc R₁ R₂) := by
            rw [lintegral_indicator measurableSet_Icc, setLIntegral_const]
        _ < ⊤ := ENNReal.mul_lt_top hfin_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)
    exact hlt_int.ne
  exact hlt

private lemma isDenseSphData_zero {d : ℕ} : IsDenseSphData (d := d) (fun _ => 0) := by
  refine ⟨aestronglyMeasurable_const, 0, 1, 2, zero_lt_one, by norm_num, ?_, ?_⟩
  · intro _; simp
  · intro _ _ h; exact absurd rfl h

private lemma isDenseSphData_add {d : ℕ} {h₁ h₂ : Space d × ℝ → ℂ}
    (hh₁ : IsDenseSphData h₁) (hh₂ : IsDenseSphData h₂) :
    IsDenseSphData (fun z => h₁ z + h₂ z) := by
  rcases hh₁ with ⟨hm₁, M₁, R₁, R₂, hR₁, hR₁₂, hM₁, hs₁⟩
  rcases hh₂ with ⟨hm₂, M₂, S₁, S₂, hS₁, hS₁₂, hM₂, hs₂⟩
  refine ⟨hm₁.add hm₂, M₁ + M₂, min R₁ S₁, max R₂ S₂, lt_min hR₁ hS₁,
    lt_of_le_of_lt (min_le_left _ _) (lt_of_lt_of_le hR₁₂ (le_max_left _ _)), ?_, ?_⟩
  · intro z
    exact (norm_add_le _ _).trans (add_le_add (hM₁ z) (hM₂ z))
  · intro y r hne
    by_cases h1 : h₁ (y, r) ≠ 0
    · obtain ⟨hy, hr⟩ := hs₁ y r h1
      exact ⟨hy.trans (le_max_left _ _), ⟨(min_le_left _ _).trans hr.1, hr.2.trans (le_max_left _ _)⟩⟩
    · push_neg at h1
      have h2 : h₂ (y, r) ≠ 0 := by intro h2; exact hne (by simp [h1, h2])
      obtain ⟨hy, hr⟩ := hs₂ y r h2
      exact ⟨hy.trans (le_max_right _ _), ⟨(min_le_right _ _).trans hr.1, hr.2.trans (le_max_right _ _)⟩⟩

private lemma isDenseSphData_smul {d : ℕ} (c : ℂ) {h : Space d × ℝ → ℂ}
    (hh : IsDenseSphData h) :
    IsDenseSphData (fun z => c * h z) := by
  rcases hh with ⟨hm, M, R₁, R₂, hR₁, hR₁₂, hM, hs⟩
  refine ⟨aestronglyMeasurable_const.mul hm, ‖c‖ * max M 0, R₁, R₂, hR₁, hR₁₂, ?_, ?_⟩
  · intro z
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left ((hM z).trans (le_max_left M 0)) (norm_nonneg c)
  · intro y r hne
    exact hs y r (right_ne_zero_of_mul hne)

private lemma isDenseSphData_sub {d : ℕ} {h₁ h₂ : Space d × ℝ → ℂ}
    (hh₁ : IsDenseSphData h₁) (hh₂ : IsDenseSphData h₂) :
    IsDenseSphData (fun z => h₁ z - h₂ z) := by
  simpa [sub_eq_add_neg] using isDenseSphData_add hh₁ (isDenseSphData_smul (-1 : ℂ) hh₂)

private lemma sphereConvKernel_eq {d : ℕ} (ψ : SchwartzMap (Space d) ℂ) (w : Space d) (r : ℝ) :
    (∫ z : Space d, ψ (w - z) ∂(sphereMeasure d r)) =
      ((max (r ^ (d - 1)) 0 : ℝ) : ℂ) *
        ∫ u : Metric.sphere (0 : Space d) 1,
          ψ (w - r • (u : Space d)) ∂(volume : Measure (Space d)).toSphere := by
  rw [sphereMeasure, integral_smul_measure]
  have h1 : (ENNReal.ofReal (r ^ (d - 1))).toReal = max (r ^ (d - 1)) 0 :=
    ENNReal.toReal_ofReal'
  rw [h1, Complex.real_smul]
  congr 1
  exact integral_map
    ((continuous_const_smul r).comp continuous_subtypeVal).measurable.aemeasurable
    (ψ.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable

private lemma sphereConvKernel_continuous_prod {d : ℕ} (ψ : SchwartzMap (Space d) ℂ) :
    Continuous (fun p : Space d × ℝ =>
      ∫ z : Space d, ψ (p.1 - z) ∂(sphereMeasure d p.2)) := by
  have heq : (fun p : Space d × ℝ => ∫ z : Space d, ψ (p.1 - z) ∂(sphereMeasure d p.2)) =
      (fun p : Space d × ℝ =>
        ((max (p.2 ^ (d - 1)) 0 : ℝ) : ℂ) *
          ∫ u : Metric.sphere (0 : Space d) 1,
            ψ (p.1 - p.2 • (u : Space d)) ∂(volume : Measure (Space d)).toSphere) := by
    ext ⟨w, r⟩
    exact sphereConvKernel_eq ψ w r
  rw [heq]
  apply Continuous.mul
  · exact Complex.continuous_ofReal.comp (((continuous_pow (d - 1)).comp continuous_snd).max continuous_const)
  · obtain ⟨B₀, hB₀⟩ := ψ.decay' 0 0
    refine continuous_of_dominated (bound := fun _ => max B₀ 0) ?_ ?_ (integrable_const _) ?_
    · intro ⟨w, r⟩
      exact (ψ.continuous.comp (continuous_const.sub
        ((continuous_const_smul r).comp continuous_subtypeVal))).aestronglyMeasurable
    · intro ⟨w, r⟩
      refine ae_of_all _ fun u => ?_
      have := hB₀ (w - r • (u : Space d))
      simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at this
      exact this.trans (le_max_left _ _)
    · refine ae_of_all _ fun u => ?_
      exact ψ.continuous.comp (continuous_fst.sub (continuous_snd.smul continuous_const))

private lemma sphereConvKernel_bound {d : ℕ} (ψ : SchwartzMap (Space d) ℂ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ r : ℝ, 0 < r → ∀ w : Space d,
      ‖∫ z : Space d, ψ (w - z) ∂(sphereMeasure d r)‖ ≤ B * r ^ (d - 1) := by
  obtain ⟨B₀, hB₀⟩ := ψ.decay' 0 0
  have hB0_nn : 0 ≤ max B₀ 0 := le_max_right _ _
  let Svol : ℝ := ((volume : Measure (Space d)).toSphere Set.univ).toReal
  refine ⟨max B₀ 0 * Svol, mul_nonneg hB0_nn ENNReal.toReal_nonneg, fun r hr w => ?_⟩
  rw [sphereConvKernel_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    max_eq_left (pow_nonneg hr.le _), abs_of_nonneg (pow_nonneg hr.le _)]
  have hpt : ∀ u : Metric.sphere (0 : Space d) 1, ‖ψ (w - r • (u : Space d))‖ ≤ max B₀ 0 := fun u => by
    have := hB₀ (w - r • (u : Space d))
    simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at this
    exact this.trans (le_max_left _ _)
  have hint : ‖∫ u : Metric.sphere (0 : Space d) 1,
      ψ (w - r • (u : Space d)) ∂(volume : Measure (Space d)).toSphere‖ ≤ Svol * max B₀ 0 := by
    calc ‖∫ u : Metric.sphere (0 : Space d) 1,
            ψ (w - r • (u : Space d)) ∂(volume : Measure (Space d)).toSphere‖
        ≤ ∫ u : Metric.sphere (0 : Space d) 1,
            ‖ψ (w - r • (u : Space d))‖ ∂(volume : Measure (Space d)).toSphere :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ _ : Metric.sphere (0 : Space d) 1,
            max B₀ 0 ∂(volume : Measure (Space d)).toSphere :=
          integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
            (integrable_const _) (ae_of_all _ hpt)
      _ = Svol * max B₀ 0 := by rw [integral_const, smul_eq_mul, Measure.real]
  calc r ^ (d - 1) * ‖∫ u : Metric.sphere (0 : Space d) 1,
          ψ (w - r • (u : Space d)) ∂(volume : Measure (Space d)).toSphere‖
      ≤ r ^ (d - 1) * (Svol * max B₀ 0) :=
        mul_le_mul_of_nonneg_left hint (pow_nonneg hr.le _)
    _ = max B₀ 0 * Svol * r ^ (d - 1) := by ring

private lemma sphereConvOp_integrable_prod {d : ℕ} (ψ : SchwartzMap (Space d) ℂ)
    {h : Space d × ℝ → ℂ} (hh : IsDenseSphData h) (x : Space d) :
    Integrable
      (fun p : Space d × ℝ => (∫ z : Space d, ψ (x - p.1 - z) ∂(sphereMeasure d p.2)) * h p)
      ((volume : Measure (Space d)).prod ((volume : Measure ℝ).restrict (Ioi (0 : ℝ)))) := by
  rcases hh with ⟨hmeas, M, R₁, R₂, hR₁, hR₁₂, hM, hsupp⟩
  obtain ⟨B, hB0, hB⟩ := sphereConvKernel_bound ψ
  have hcont : Continuous (fun p : Space d × ℝ =>
      ∫ z : Space d, ψ (x - p.1 - z) ∂(sphereMeasure d p.2)) :=
    (sphereConvKernel_continuous_prod ψ).comp ((continuous_const.sub continuous_fst).prodMk continuous_snd)
  have hmeas_prod : AEStronglyMeasurable
      (fun p : Space d × ℝ => (∫ z : Space d, ψ (x - p.1 - z) ∂(sphereMeasure d p.2)) * h p)
      ((volume : Measure (Space d)).prod ((volume : Measure ℝ).restrict (Ioi (0 : ℝ)))) := by
    have h_ac : (volume : Measure (Space d)).prod ((volume : Measure ℝ).restrict (Ioi (0 : ℝ))) ≪
        (volume : Measure (Space d)).prod (volume : Measure ℝ) :=
      Measure.AbsolutelyContinuous.rfl.prod Measure.restrict_le_self.absolutelyContinuous
    exact hcont.aestronglyMeasurable.mul (hmeas.mono_ac h_ac)
  let S : Set (Space d × ℝ) := Metric.closedBall (0 : Space d) R₂ ×ˢ Icc R₁ R₂
  have hS_meas : MeasurableSet S := Metric.isClosed_closedBall.measurableSet.prod measurableSet_Icc
  have hS_fin : ((volume : Measure (Space d)).prod ((volume : Measure ℝ).restrict (Ioi (0 : ℝ)))) S < ⊤ := by
    rw [Measure.prod_prod]
    apply ENNReal.mul_lt_top measure_closedBall_lt_top
    calc ((volume : Measure ℝ).restrict (Ioi (0 : ℝ))) (Icc R₁ R₂)
        ≤ volume (Icc R₁ R₂) := Measure.restrict_le_self _
      _ < ⊤ := by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top
  refine Integrable.mono'
    (g := S.indicator (fun _ => B * R₂ ^ (d - 1) * max M 0))
    ((integrable_indicator_iff hS_meas).mpr (integrableOn_const hS_fin.ne))
    hmeas_prod ?_
  have h_ae_pos : ∀ᵐ p ∂((volume : Measure (Space d)).prod ((volume : Measure ℝ).restrict (Ioi (0 : ℝ)))),
      0 < p.2 := by
    have : ∀ᵐ r ∂((volume : Measure ℝ).restrict (Ioi (0 : ℝ))), 0 < r :=
      ae_restrict_mem measurableSet_Ioi
    exact Measure.ae_prod_iff_ae_ae (p := fun p : Space d × ℝ => 0 < p.2)
      (measurableSet_lt measurable_const measurable_snd) |>.mpr
      (ae_of_all _ fun _ => this)
  filter_upwards [h_ae_pos] with ⟨y, r⟩ hr_pos
  by_cases hmem : (y, r) ∈ S
  · rw [indicator_of_mem hmem, norm_mul]
    have hr_le : r ≤ R₂ := hmem.2.2
    have h1 := hB r hr_pos (x - y)
    have h2 : B * r ^ (d - 1) ≤ B * R₂ ^ (d - 1) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr_pos.le hr_le _) hB0
    exact mul_le_mul (h1.trans h2) ((hM (y, r)).trans (le_max_left _ _)) (norm_nonneg _)
      (mul_nonneg hB0 (pow_nonneg (hR₁.trans hR₁₂).le _))
  · rw [indicator_of_notMem hmem]
    have hz : h (y, r) = 0 := by
      by_contra hne
      obtain ⟨hy, hr⟩ := hsupp y r hne
      exact hmem ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hy, hr⟩
    simp [hz]

private lemma sphereConvOp_eq_prod_integral {d : ℕ} (ψ : SchwartzMap (Space d) ℂ)
    {h : Space d × ℝ → ℂ} (hh : IsDenseSphData h) (x : Space d) :
    sphereConvOp (fun u => ψ u) h x =
      ∫ p : Space d × ℝ,
        (∫ z : Space d, ψ (x - p.1 - z) ∂(sphereMeasure d p.2)) * h p
        ∂((volume : Measure (Space d)).prod ((volume : Measure ℝ).restrict (Ioi (0 : ℝ)))) := by
  have hint := sphereConvOp_integrable_prod ψ hh x
  rw [sphereConvOp, integral_prod_symm _ hint]

private lemma sphereConvOp_continuous {d : ℕ} (ψ : SchwartzMap (Space d) ℂ)
    {h : Space d × ℝ → ℂ} (hh : IsDenseSphData h) :
    Continuous (sphereConvOp (fun u => ψ u) h) := by
  have heq : sphereConvOp (fun u => ψ u) h = fun x : Space d =>
      ∫ p : Space d × ℝ,
        (∫ z : Space d, ψ (x - p.1 - z) ∂(sphereMeasure d p.2)) * h p
        ∂((volume : Measure (Space d)).prod ((volume : Measure ℝ).restrict (Ioi (0 : ℝ)))) := by
    ext x
    exact sphereConvOp_eq_prod_integral ψ hh x
  rw [heq]
  rcases hh with ⟨hmeas, M, R₁, R₂, hR₁, hR₁₂, hM, hsupp⟩
  obtain ⟨B, hB0, hB⟩ := sphereConvKernel_bound ψ
  let μp := (volume : Measure (Space d)).prod ((volume : Measure ℝ).restrict (Ioi (0 : ℝ)))
  let S : Set (Space d × ℝ) := Metric.closedBall (0 : Space d) R₂ ×ˢ Icc R₁ R₂
  have hS_meas : MeasurableSet S := Metric.isClosed_closedBall.measurableSet.prod measurableSet_Icc
  have hS_fin : μp S < ⊤ := by
    rw [Measure.prod_prod]
    apply ENNReal.mul_lt_top measure_closedBall_lt_top
    calc ((volume : Measure ℝ).restrict (Ioi (0 : ℝ))) (Icc R₁ R₂)
        ≤ volume (Icc R₁ R₂) := Measure.restrict_le_self _
      _ < ⊤ := by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top
  refine continuous_of_dominated
    (bound := S.indicator (fun _ => B * R₂ ^ (d - 1) * max M 0)) ?_ ?_
    ((integrable_indicator_iff hS_meas).mpr (integrableOn_const hS_fin.ne)) ?_
  · intro x
    have h_ac : μp ≪ (volume : Measure (Space d)).prod (volume : Measure ℝ) :=
      Measure.AbsolutelyContinuous.rfl.prod Measure.restrict_le_self.absolutelyContinuous
    have hcont : Continuous (fun p : Space d × ℝ =>
        ∫ z : Space d, ψ (x - p.1 - z) ∂(sphereMeasure d p.2)) :=
      (sphereConvKernel_continuous_prod ψ).comp ((continuous_const.sub continuous_fst).prodMk continuous_snd)
    exact hcont.aestronglyMeasurable.mul (hmeas.mono_ac h_ac)
  · intro x
    have h_ae_pos : ∀ᵐ p ∂μp, 0 < p.2 := by
      have : ∀ᵐ r ∂((volume : Measure ℝ).restrict (Ioi (0 : ℝ))), 0 < r :=
        ae_restrict_mem measurableSet_Ioi
      exact Measure.ae_prod_iff_ae_ae (p := fun p : Space d × ℝ => 0 < p.2)
        (measurableSet_lt measurable_const measurable_snd) |>.mpr
        (ae_of_all _ fun _ => this)
    filter_upwards [h_ae_pos] with ⟨y, r⟩ hr_pos
    by_cases hmem : (y, r) ∈ S
    · rw [indicator_of_mem hmem, norm_mul]
      have h1 := hB r hr_pos (x - y)
      have h2 : B * r ^ (d - 1) ≤ B * R₂ ^ (d - 1) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr_pos.le hmem.2.2 _) hB0
      exact mul_le_mul (h1.trans h2) ((hM (y, r)).trans (le_max_left _ _)) (norm_nonneg _)
        (mul_nonneg hB0 (pow_nonneg (hR₁.trans hR₁₂).le _))
    · rw [indicator_of_notMem hmem]
      have hz : h (y, r) = 0 := by
        by_contra hne
        obtain ⟨hy, hr⟩ := hsupp y r hne
        exact hmem ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hy, hr⟩
      simp [hz]
  · refine ae_of_all _ fun ⟨y, r⟩ => ?_
    have hcont : Continuous (fun x : Space d =>
        ∫ z : Space d, ψ (x - y - z) ∂(sphereMeasure d r)) :=
      (sphereConvKernel_continuous_prod ψ).comp ((continuous_id.sub continuous_const).prodMk continuous_const)
    exact hcont.mul continuous_const

private lemma sphereConvOp_add {d : ℕ} (ψ : SchwartzMap (Space d) ℂ)
    {h₁ h₂ : Space d × ℝ → ℂ} (hh₁ : IsDenseSphData h₁) (hh₂ : IsDenseSphData h₂) (x : Space d) :
    sphereConvOp (fun u => ψ u) (fun z => h₁ z + h₂ z) x =
      sphereConvOp (fun u => ψ u) h₁ x + sphereConvOp (fun u => ψ u) h₂ x := by
  rw [sphereConvOp_eq_prod_integral ψ (isDenseSphData_add hh₁ hh₂) x,
      sphereConvOp_eq_prod_integral ψ hh₁ x,
      sphereConvOp_eq_prod_integral ψ hh₂ x]
  simp_rw [mul_add]
  exact integral_add (sphereConvOp_integrable_prod ψ hh₁ x) (sphereConvOp_integrable_prod ψ hh₂ x)

private lemma sphereConvOp_smul {d : ℕ} (ψ : SchwartzMap (Space d) ℂ) (c : ℂ)
    {h : Space d × ℝ → ℂ} (hh : IsDenseSphData h) (x : Space d) :
    sphereConvOp (fun u => ψ u) (fun z => c * h z) x =
      c * sphereConvOp (fun u => ψ u) h x := by
  rw [sphereConvOp_eq_prod_integral ψ (isDenseSphData_smul c hh) x,
      sphereConvOp_eq_prod_integral ψ hh x]
  have hrew : (fun p : Space d × ℝ =>
      (∫ z : Space d, ψ (x - p.1 - z) ∂(sphereMeasure d p.2)) * (c * h p)) =
      (fun p : Space d × ℝ =>
        c * ((∫ z : Space d, ψ (x - p.1 - z) ∂(sphereMeasure d p.2)) * h p)) := by
    ext p; ring
  rw [hrew, integral_const_mul]

/-- **Bounded extension of `sphereConvOp ψ` (Theorem 1.1(ii)):**
Given the uniform `L^p(ν) → L^p(ℝ^d)` estimate on the dense subspace of bounded measurable
compactly supported data `h` on `ℝ^d × (0, ∞)`, there exists a **unique** bounded linear
operator `T : Lp ℂ (ENNReal.ofReal p) (sphInputMeasure d) →L[ℂ] Lp ℂ (ENNReal.ofReal p) volume`
with `‖T‖ ≤ C` agreeing almost everywhere with `sphereConvOp ψ h` for every dense datum `h`. -/
theorem exists_unique_bounded_extension_sphereConvOp
    (d : ℕ) (p : ℝ) (hp1 : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)]
    (ψ : SchwartzMap (Space d) ℂ) (C : ℝ) (hC : 0 < C)
    (h_dense : ∀ (h : Space d × ℝ → ℂ),
      IsDenseSphData h →
      eLpNorm (sphereConvOp (fun x => ψ x) h) (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal C *
          (∫⁻ r in Ioi (0 : ℝ),
            ENNReal.ofReal (r ^ (d - 1)) *
              ∫⁻ y : Space d, (ENNReal.ofReal ‖h (y, r)‖) ^ p) ^ (1 / p)) :
    ∃! T : Lp ℂ (ENNReal.ofReal p) (sphInputMeasure d) →L[ℂ]
        Lp ℂ (ENNReal.ofReal p) (volume : Measure (Space d)),
      ‖T‖ ≤ C ∧
      ∀ (h : Space d × ℝ → ℂ) (hh : IsDenseSphData h)
        (hh_mem : MemLp h (ENNReal.ofReal p) (sphInputMeasure d)),
        ((T (hh_mem.toLp h) : Lp ℂ (ENNReal.ofReal p) (volume : Measure (Space d))) :
          Space d → ℂ) =ᵐ[volume] sphereConvOp (fun x => ψ x) h := by
  have hp0 : 0 < p := by linarith
  have hp_ne0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  have hp_top : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  let q : ℝ≥0∞ := ENNReal.ofReal p
  let ν : Measure (Space d × ℝ) := sphInputMeasure d
  have h_bound_Lp : ∀ (h : Space d × ℝ → ℂ), IsDenseSphData h →
      eLpNorm (sphereConvOp (fun x => ψ x) h) q volume ≤
        ENNReal.ofReal C * eLpNorm h q ν := by
    intro h hh
    have hmeas' := aestronglyMeasurable_sphInput_of_prod hh.1
    rw [eLpNorm_sphInputMeasure_eq hp0 hmeas']
    exact h_dense h hh
  have h_memLp_out : ∀ (h : Space d × ℝ → ℂ), IsDenseSphData h →
      MemLp (sphereConvOp (fun x => ψ x) h) q volume := by
    intro h hh
    have hin := memLp_of_isDenseSphData hp0 hh
    refine (memLp_iff_eLpNorm_of_ne_zero hp_ne0).mpr ?_
    exact (h_bound_Lp h hh).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hin.eLpNorm_lt_top)
  -- Define the dense submodule D of Lp ℂ q ν consisting of classes represented by IsDenseSphData
  let D : Submodule ℂ (Lp ℂ q ν) :=
    { carrier := {f : Lp ℂ q ν | ∃ h : Space d × ℝ → ℂ, IsDenseSphData h ∧ (f : Space d × ℝ → ℂ) =ᵐ[ν] h}
      zero_mem' := ⟨fun _ => 0, isDenseSphData_zero, Lp.coeFn_zero ℂ q ν⟩
      add_mem' := by
        rintro f₁ f₂ ⟨h₁, hh₁, h1ae⟩ ⟨h₂, hh₂, h2ae⟩
        refine ⟨fun z => h₁ z + h₂ z, isDenseSphData_add hh₁ hh₂, ?_⟩
        filter_upwards [Lp.coeFn_add f₁ f₂, h1ae, h2ae] with z hz h1z h2z
        rw [hz, Pi.add_apply, h1z, h2z]
      smul_mem' := by
        rintro c f ⟨h, hh, hae⟩
        refine ⟨fun z => c * h z, isDenseSphData_smul c hh, ?_⟩
        filter_upwards [Lp.coeFn_smul c f, hae] with z hz h1z
        rw [hz, Pi.smul_apply, smul_eq_mul, h1z] }
  -- Well-definedness on equal-a.e. dense representatives
  have h_ae_congr : ∀ {h₁ h₂ : Space d × ℝ → ℂ}, IsDenseSphData h₁ → IsDenseSphData h₂ →
      h₁ =ᵐ[ν] h₂ → sphereConvOp (fun x => ψ x) h₁ =ᵐ[volume] sphereConvOp (fun x => ψ x) h₂ := by
    intro h₁ h₂ hh₁ hh₂ hae
    have hsub := isDenseSphData_sub hh₁ hh₂
    have hzero_in : eLpNorm (fun z => h₁ z - h₂ z) q ν = 0 := by
      have hae0 : (fun z => h₁ z - h₂ z) =ᵐ[ν] 0 :=
        hae.mono fun z hz => by simp [hz]
      rw [eLpNorm_congr_ae hae0, eLpNorm_zero]
    have hzero_out : eLpNorm (sphereConvOp (fun x => ψ x) (fun z => h₁ z - h₂ z)) q volume = 0 := by
      have hle := h_bound_Lp _ hsub
      rw [hzero_in, mul_zero] at hle
      exact le_antisymm hle bot_le
    have hae_sub : sphereConvOp (fun x => ψ x) (fun z => h₁ z - h₂ z) =ᵐ[volume] 0 :=
      (eLpNorm_eq_zero_iff hp_ne0).mp hzero_out
    filter_upwards [hae_sub] with x hx
    have hlin : sphereConvOp (fun x => ψ x) (fun z => h₁ z - h₂ z) x =
        sphereConvOp (fun x => ψ x) h₁ x - sphereConvOp (fun x => ψ x) h₂ x := by
      have hsm := sphereConvOp_smul ψ (-1 : ℂ) hh₂ x
      have hadd := sphereConvOp_add ψ hh₁ (isDenseSphData_smul (-1 : ℂ) hh₂) x
      simpa [sub_eq_add_neg] using hadd.trans (by rw [hsm]; ring)
    exact sub_eq_zero.mp (hlin.symm.trans hx)
  -- Linear map T₀ : D →ₗ[ℂ] Lp ℂ q volume
  let T₀_fun : D → Lp ℂ q volume := fun f =>
    (h_memLp_out f.2.choose f.2.choose_spec.1).toLp (sphereConvOp (fun x => ψ x) f.2.choose)
  have hT₀_eq : ∀ (f : D) (h : Space d × ℝ → ℂ) (hh : IsDenseSphData h),
      ((f : Lp ℂ q ν) : Space d × ℝ → ℂ) =ᵐ[ν] h →
      T₀_fun f = (h_memLp_out h hh).toLp (sphereConvOp (fun x => ψ x) h) := by
    intro f h hh hae
    apply Lp.ext
    have hae_rep : f.2.choose =ᵐ[ν] h := f.2.choose_spec.2.symm.trans hae
    exact (MemLp.coeFn_toLp _).trans
      ((h_ae_congr f.2.choose_spec.1 hh hae_rep).trans (MemLp.coeFn_toLp _).symm)
  let T₀ : D →ₗ[ℂ] Lp ℂ q volume :=
    { toFun := T₀_fun
      map_add' := fun f₁ f₂ => by
        let h₁ := f₁.2.choose
        let h₂ := f₂.2.choose
        have hh₁ := f₁.2.choose_spec.1
        have hh₂ := f₂.2.choose_spec.1
        have hae12 : (((f₁ + f₂ : D) : Lp ℂ q ν) : Space d × ℝ → ℂ) =ᵐ[ν] fun z => h₁ z + h₂ z := by
          filter_upwards [Lp.coeFn_add (f₁ : Lp ℂ q ν) (f₂ : Lp ℂ q ν),
            f₁.2.choose_spec.2, f₂.2.choose_spec.2] with z hz h1z h2z
          rw [Submodule.coe_add, hz, Pi.add_apply, h1z, h2z]
        rw [hT₀_eq (f₁ + f₂) (fun z => h₁ z + h₂ z) (isDenseSphData_add hh₁ hh₂) hae12]
        apply Lp.ext
        filter_upwards [MemLp.coeFn_toLp (h_memLp_out _ (isDenseSphData_add hh₁ hh₂)),
          Lp.coeFn_add (T₀_fun f₁) (T₀_fun f₂),
          MemLp.coeFn_toLp (h_memLp_out h₁ hh₁),
          MemLp.coeFn_toLp (h_memLp_out h₂ hh₂)] with x hx hadd hx1 hx2
        rw [hx, hadd, Pi.add_apply, hx1, hx2]
        exact sphereConvOp_add ψ hh₁ hh₂ x
      map_smul' := fun c f => by
        let h := f.2.choose
        have hh := f.2.choose_spec.1
        have haec : (((c • f : D) : Lp ℂ q ν) : Space d × ℝ → ℂ) =ᵐ[ν] fun z => c * h z := by
          filter_upwards [Lp.coeFn_smul c (f : Lp ℂ q ν), f.2.choose_spec.2] with z hz h1z
          rw [Submodule.coe_smul, hz, Pi.smul_apply, smul_eq_mul, h1z]
        rw [hT₀_eq (c • f) (fun z => c * h z) (isDenseSphData_smul c hh) haec]
        apply Lp.ext
        filter_upwards [MemLp.coeFn_toLp (h_memLp_out _ (isDenseSphData_smul c hh)),
          Lp.coeFn_smul c (T₀_fun f),
          MemLp.coeFn_toLp (h_memLp_out h hh)] with x hx hsm hx1
        simp only [RingHom.id_apply] at hsm ⊢
        rw [hx, hsm, Pi.smul_apply, smul_eq_mul, hx1]
        exact sphereConvOp_smul ψ c hh x }
  -- Bound ‖T₀ f‖ ≤ C * ‖f‖
  have hT₀_bound : ∀ f : D, ‖T₀ f‖ ≤ C * ‖f‖ := by
    intro f
    let h := f.2.choose
    have hh := f.2.choose_spec.1
    have hae := f.2.choose_spec.2
    have hnorm_out : ‖T₀ f‖ = (eLpNorm (sphereConvOp (fun x => ψ x) h) q volume).toReal := by
      change ‖(h_memLp_out h hh).toLp (sphereConvOp (fun x => ψ x) h)‖ = _
      rw [Lp.norm_def, eLpNorm_congr_ae (MemLp.coeFn_toLp _)]
    have hnorm_in : ‖f‖ = (eLpNorm h q ν).toReal := by
      change ‖(f : Lp ℂ q ν)‖ = _
      rw [Lp.norm_def, eLpNorm_congr_ae hae]
    rw [hnorm_out, hnorm_in]
    have hle := h_bound_Lp h hh
    have hfin_in : eLpNorm h q ν ≠ ⊤ := (memLp_of_isDenseSphData hp0 hh).eLpNorm_lt_top.ne
    have hfin_rhs : ENNReal.ofReal C * eLpNorm h q ν ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin_in
    calc (eLpNorm (sphereConvOp (fun x => ψ x) h) q volume).toReal
        ≤ (ENNReal.ofReal C * eLpNorm h q ν).toReal := ENNReal.toReal_mono hfin_rhs hle
      _ = C * (eLpNorm h q ν).toReal := by
          rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC.le]
  let T₀_clm : D →L[ℂ] Lp ℂ q volume := T₀.mkContinuous C hT₀_bound
  have hT₀_opNorm : ‖T₀_clm‖ ≤ C := LinearMap.mkContinuous_norm_le T₀ hC.le hT₀_bound
  -- Show D is dense in Lp ℂ q ν
  have hD_dense : DenseRange D.subtypeL := by
    rw [DenseRange, Submodule.coe_subtypeL, Submodule.coe_subtype, Subtype.range_coe_subtype]
    intro f
    rw [Metric.mem_closure_iff]
    intro ε hε
    let g := (Lp.aestronglyMeasurable f).mk f
    have hg_meas : StronglyMeasurable g := (Lp.aestronglyMeasurable f).stronglyMeasurable_mk
    have hf_eq_g : (f : Space d × ℝ → ℂ) =ᵐ[ν] g := (Lp.aestronglyMeasurable f).ae_eq_mk
    let trunc : ℕ → Space d × ℝ → ℂ := fun n z =>
      if ‖z.1‖ ≤ (n + 2 : ℝ) ∧ z.2 ∈ Icc (1 / (n + 2 : ℝ)) (n + 2 : ℝ) ∧ ‖g z‖ ≤ (n + 2 : ℝ)
      then g z else 0
    have htrunc_dense : ∀ n : ℕ, IsDenseSphData (trunc n) := by
      intro n
      have hset : MeasurableSet {z : Space d × ℝ |
          ‖z.1‖ ≤ (n + 2 : ℝ) ∧ z.2 ∈ Icc (1 / (n + 2 : ℝ)) (n + 2 : ℝ) ∧ ‖g z‖ ≤ (n + 2 : ℝ)} := by
        have h1 : MeasurableSet {z : Space d × ℝ | ‖z.1‖ ≤ (n + 2 : ℝ)} :=
          (isClosed_le continuous_fst.norm continuous_const).measurableSet
        have h2 : MeasurableSet {z : Space d × ℝ | z.2 ∈ Icc (1 / (n + 2 : ℝ)) (n + 2 : ℝ)} :=
          measurableSet_Icc.preimage measurable_snd
        have h3 : MeasurableSet {z : Space d × ℝ | ‖g z‖ ≤ (n + 2 : ℝ)} :=
          measurableSet_Iic.preimage hg_meas.measurable.norm
        exact h1.inter (h2.inter h3)
      refine ⟨(hg_meas.piecewise hset stronglyMeasurable_const).aestronglyMeasurable,
        (n + 2 : ℝ), 1 / (n + 2 : ℝ), (n + 2 : ℝ), by positivity, ?_, ?_, ?_⟩
      · have hn : (2 : ℝ) ≤ (n + 2 : ℝ) := by exact_mod_cast Nat.le_add_left 2 n
        calc 1 / (n + 2 : ℝ) ≤ 1 / 2 := by gcongr
          _ < 2 := by norm_num
          _ ≤ (n + 2 : ℝ) := hn
      · intro z
        dsimp only [trunc]
        split_ifs with hcond
        · exact hcond.2.2
        · simp; positivity
      · intro y r hne
        dsimp only [trunc] at hne
        split_ifs at hne with hcond
        · exact ⟨hcond.1, hcond.2.1⟩
        · exact absurd rfl hne
    -- Dominated convergence: ∫⁻ z, ‖trunc n z - g z‖ₑ^p ∂ν → 0
    have hdom_int : ∫⁻ z, ‖g z‖ₑ ^ p ∂ν ≠ ⊤ := by
      have hfin : eLpNorm g q ν < ⊤ := by
        rw [← eLpNorm_congr_ae hf_eq_g]
        exact Lp.eLpNorm_lt_top f
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 hp_top hg_meas.aestronglyMeasurable,
        ENNReal.toReal_ofReal hp0.le] at hfin
      intro htop
      rw [htop, ENNReal.top_rpow_of_pos (by positivity)] at hfin
      exact lt_irrefl ⊤ hfin
    have h_ae_pos : ∀ᵐ z ∂ν, 0 < z.2 := by
      have : SigmaFinite (((volume : Measure ℝ).restrict (Ioi (0 : ℝ))).withDensity
          (fun r : ℝ => ENNReal.ofReal (r ^ (d - 1)))) := sigmaFinite_sphRadial d
      have h1 : ∀ᵐ r ∂(((volume : Measure ℝ).restrict (Ioi (0 : ℝ))).withDensity
          (fun r : ℝ => ENNReal.ofReal (r ^ (d - 1)))), 0 < r := by
        rw [ae_withDensity_iff ((continuous_pow (d - 1)).measurable.ennreal_ofReal)]
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr _
        exact hr
      exact Measure.ae_prod_iff_ae_ae (p := fun p : Space d × ℝ => 0 < p.2)
        (measurableSet_lt measurable_const measurable_snd) |>.mpr
        (ae_of_all _ fun _ => h1)
    have htend : Tendsto (fun n : ℕ => ∫⁻ z, ‖trunc n z - g z‖ₑ ^ p ∂ν) atTop (𝓝 0) := by
      have h0 : (0 : ℝ≥0∞) = ∫⁻ _ : Space d × ℝ, (0 : ℝ≥0∞) ∂ν := by simp
      rw [h0]
      refine tendsto_lintegral_of_dominated_convergence (bound := fun z => ‖g z‖ₑ ^ p) ?_ ?_ ?_ ?_
      · intro n
        have hset : MeasurableSet {z : Space d × ℝ |
            ‖z.1‖ ≤ (n + 2 : ℝ) ∧ z.2 ∈ Icc (1 / (n + 2 : ℝ)) (n + 2 : ℝ) ∧ ‖g z‖ ≤ (n + 2 : ℝ)} := by
          have h1 : MeasurableSet {z : Space d × ℝ | ‖z.1‖ ≤ (n + 2 : ℝ)} :=
            (isClosed_le continuous_fst.norm continuous_const).measurableSet
          have h2 : MeasurableSet {z : Space d × ℝ | z.2 ∈ Icc (1 / (n + 2 : ℝ)) (n + 2 : ℝ)} :=
            measurableSet_Icc.preimage measurable_snd
          have h3 : MeasurableSet {z : Space d × ℝ | ‖g z‖ ≤ (n + 2 : ℝ)} :=
            measurableSet_Iic.preimage hg_meas.measurable.norm
          exact h1.inter (h2.inter h3)
        exact ((hg_meas.piecewise hset stronglyMeasurable_const).sub hg_meas).measurable.enorm.pow_const p
      · intro n
        refine ae_of_all _ fun z => ?_
        dsimp only [trunc]
        split_ifs
        · simp [ENNReal.zero_rpow_of_pos hp0]
        · simp
      · exact hdom_int
      · filter_upwards [h_ae_pos] with ⟨y, r⟩ hr_pos
        refine tendsto_atTop_of_eventually_const (i₀ := max (Nat.ceil ‖y‖)
          (max (Nat.ceil r) (max (Nat.ceil (1 / r)) (Nat.ceil ‖g (y, r)‖)))) fun n hn => ?_
        have hn1 : ‖y‖ ≤ (n + 2 : ℝ) := by
          have : ‖y‖ ≤ (Nat.ceil ‖y‖ : ℝ) := Nat.le_ceil _
          have : (Nat.ceil ‖y‖ : ℝ) ≤ n := by exact_mod_cast (le_trans (le_max_left _ _) hn)
          linarith
        have hn2 : r ≤ (n + 2 : ℝ) := by
          have : r ≤ (Nat.ceil r : ℝ) := Nat.le_ceil _
          have : (Nat.ceil r : ℝ) ≤ n := by
            exact_mod_cast (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn)
          linarith
        have hn3 : 1 / (n + 2 : ℝ) ≤ r := by
          have h1 : 1 / r ≤ (Nat.ceil (1 / r) : ℝ) := Nat.le_ceil _
          have h2 : (Nat.ceil (1 / r) : ℝ) ≤ n := by
            exact_mod_cast (le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) hn)
          have h3 : 1 / r ≤ (n + 2 : ℝ) := by linarith
          rw [div_le_iff₀ (by positivity)]
          have h4 := (div_le_iff₀ hr_pos).mp h3
          linarith
        have hn4 : ‖g (y, r)‖ ≤ (n + 2 : ℝ) := by
          have : ‖g (y, r)‖ ≤ (Nat.ceil ‖g (y, r)‖ : ℝ) := Nat.le_ceil _
          have : (Nat.ceil ‖g (y, r)‖ : ℝ) ≤ n := by
            exact_mod_cast (le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) hn)
          linarith
        have hcond : ‖y‖ ≤ (n + 2 : ℝ) ∧ r ∈ Icc (1 / (n + 2 : ℝ)) (n + 2 : ℝ) ∧ ‖g (y, r)‖ ≤ (n + 2 : ℝ) :=
          ⟨hn1, ⟨hn3, hn2⟩, hn4⟩
        have htr : trunc n (y, r) = g (y, r) := if_pos hcond
        rw [htr, sub_self, eNorm_zero, ENNReal.zero_rpow_of_pos hp0]
    have hε_pos_enn : (0 : ℝ≥0∞) < ENNReal.ofReal (ε ^ p) := ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hε p)
    have hev := (tendsto_order.mp htend).2 (ENNReal.ofReal (ε ^ p)) hε_pos_enn
    rcases hev.exists with ⟨n, hn_lt⟩
    let fn_mem := memLp_of_isDenseSphData hp0 (htrunc_dense n)
    let fn : Lp ℂ q ν := fn_mem.toLp (trunc n)
    refine ⟨fn, ⟨trunc n, htrunc_dense n, MemLp.coeFn_toLp fn_mem⟩, ?_⟩
    rw [dist_comm, dist_eq_norm, Lp.norm_def]
    have hdiff_ae : ((fn - f : Lp ℂ q ν) : Space d × ℝ → ℂ) =ᵐ[ν] fun z => trunc n z - g z := by
      filter_upwards [Lp.coeFn_sub fn f, MemLp.coeFn_toLp fn_mem, hf_eq_g] with z hz h1 h2
      rw [hz, Pi.sub_apply, h1, h2]
    have hdiff_meas : AEStronglyMeasurable (fun z => trunc n z - g z) ν :=
      (aestronglyMeasurable_sphInput_of_prod (htrunc_dense n).1).sub hg_meas.aestronglyMeasurable
    rw [eLpNorm_congr_ae hdiff_ae, eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 hp_top hdiff_meas,
      ENNReal.toReal_ofReal hp0.le]
    have hlt_eps : (∫⁻ z, ‖trunc n z - g z‖ₑ ^ p ∂ν) ^ (1 / p) < ENNReal.ofReal ε := by
      calc (∫⁻ z, ‖trunc n z - g z‖ₑ ^ p ∂ν) ^ (1 / p)
          < (ENNReal.ofReal (ε ^ p)) ^ (1 / p) :=
            ENNReal.rpow_lt_rpow hn_lt (by positivity)
        _ = ENNReal.ofReal ((ε ^ p) ^ (1 / p)) := by
            rw [← ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hε.le p) (by positivity)]
        _ = ENNReal.ofReal ε := by
            rw [← Real.rpow_mul hε.le, mul_one_div_cancel hp0.ne', Real.rpow_one]
    exact (ENNReal.toReal_lt_toReal (lt_trans hlt_eps ENNReal.ofReal_lt_top).ne ENNReal.ofReal_ne_top).mpr hlt_eps
      |>.trans_eq (ENNReal.toReal_ofReal hε.le)
  -- Extend T₀_clm along D.subtypeL
  have hsub_iso : ∀ x : D, ‖x‖ ≤ (1 : ℝ≥0) * ‖D.subtypeL x‖ := fun x => by simp
  have hsub_unif : IsUniformInducing D.subtypeL :=
    (D.subtypeL.isUniformEmbedding_of_bound hsub_iso).isUniformInducing
  let T : Lp ℂ q ν →L[ℂ] Lp ℂ q volume := T₀_clm.extend D.subtypeL
  refine ⟨T, ⟨?_, ?_⟩, ?_⟩
  · have hop := ContinuousLinearMap.opNorm_extend_le T₀_clm hD_dense hsub_iso
    simp only [NNReal.coe_one, one_mul] at hop
    exact hop.trans hT₀_opNorm
  · intro h hh hh_mem
    let fD : D := ⟨hh_mem.toLp h, ⟨h, hh, MemLp.coeFn_toLp hh_mem⟩⟩
    have hTeq : T (hh_mem.toLp h) = T₀_clm fD :=
      T₀_clm.extend_eq hD_dense hsub_unif fD
    rw [hTeq]
    have hT0eq : T₀_clm fD = (h_memLp_out h hh).toLp (sphereConvOp (fun x => ψ x) h) :=
      hT₀_eq fD h hh (MemLp.coeFn_toLp hh_mem)
    rw [hT0eq]
    exact MemLp.coeFn_toLp (h_memLp_out h hh)
  · rintro T' ⟨_, hT'⟩
    apply ContinuousLinearMap.ext
    intro f
    have h_eq_on : ∀ x : D, T' (D.subtypeL x) = T (D.subtypeL x) := fun x => by
      let h := x.2.choose
      have hh := x.2.choose_spec.1
      have hae := x.2.choose_spec.2
      have hmem := memLp_of_isDenseSphData hp0 hh
      have hx_eq : (x : Lp ℂ q ν) = hmem.toLp h := Lp.ext (hae.trans (MemLp.coeFn_toLp hmem).symm)
      change T' (x : Lp ℂ q ν) = T (x : Lp ℂ q ν)
      rw [hx_eq]
      apply Lp.ext
      have h1 := hT' h hh hmem
      have h2 : ((T (hmem.toLp h) : Lp ℂ q volume) : Space d → ℂ) =ᵐ[volume]
          sphereConvOp (fun u => ψ u) h := by
        let fD : D := ⟨hmem.toLp h, ⟨h, hh, MemLp.coeFn_toLp hmem⟩⟩
        have hTeq : T (hmem.toLp h) = T₀_clm fD :=
          T₀_clm.extend_eq hD_dense hsub_unif fD
        rw [hTeq]
        have hT0eq : T₀_clm fD = (h_memLp_out h hh).toLp (sphereConvOp (fun u => ψ u) h) :=
          hT₀_eq fD h hh (MemLp.coeFn_toLp hmem)
        rw [hT0eq]
        exact MemLp.coeFn_toLp (h_memLp_out h hh)
      exact h1.trans h2.symm
    have hclosed : IsClosed {y : Lp ℂ q ν | T' y = T y} :=
      isClosed_eq T'.continuous T.continuous
    have hmem : f ∈ closure (Set.range D.subtypeL) := hD_dense f
    exact hclosed.closure_subset_iff.mpr (by rintro _ ⟨x, rfl⟩; exact h_eq_on x) hmem

end

end ZeroLossLocalSmoothing.Proofs
