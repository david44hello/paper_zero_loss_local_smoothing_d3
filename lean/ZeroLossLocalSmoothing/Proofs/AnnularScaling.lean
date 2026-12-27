-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ZeroLossLocalSmoothing.Inputs
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.MeasureTheory.Function.LpSeminorm.Monotonicity
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# From the unit-time annular estimate to (LS)

We use the phase and product volume of Section 2.1. Dilation transfers the estimate
from frequency R on [1, 2] to frequency one on [R, 2R]. Conjugation reflects the
cutoff in frequency, so the argument works also for nonradial complex cutoffs.
-/

@[expose] public section

open MeasureTheory Set Filter FourierTransform
open scoped ENNReal ContDiff FourierTransform SchwartzMap ComplexConjugate

namespace ZeroLossLocalSmoothing

noncomputable section

namespace AnnularScaling

variable {d : ℕ}

private lemma fourier_eq (f : Space d → ℂ) (ξ : Space d) :
    𝓕 f ξ = fourierTransform f ξ := by
  simp only [Real.fourier_eq, Circle.smul_def, smul_eq_mul, Real.fourierChar_apply,
    fourierTransform, ePhase]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [mul_comm]
  congr 2
  push_cast
  ring

private lemma fourierInv_eq (f : Space d → ℂ) (x : Space d) :
    𝓕⁻ f x = invFourierTransform f x := by
  simp only [Real.fourierInv_eq, Circle.smul_def, smul_eq_mul, Real.fourierChar_apply,
    invFourierTransform, ePhase]
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  dsimp only
  rw [mul_comm]
  congr 2
  rw [real_inner_comm]
  push_cast
  ring

/-- Fourier inversion eliminates the intermediate projection on Schwartz data. -/
private lemma fourier_projection {χ : Space d → ℂ} (hχ : ContDiff ℝ ∞ χ)
    (hc : HasCompactSupport χ) (g : 𝓢(Space d, ℂ)) (ξ : Space d) :
    fourierTransform (freqProj χ g) ξ = χ ξ * fourierTransform g ξ := by
  let m : Space d → ℂ := fun η => χ η * (𝓕 g : 𝓢(Space d, ℂ)) η
  have hmc : HasCompactSupport m := hc.mul_right
  have hms : ContDiff ℝ ∞ m := hχ.mul ((𝓕 g : 𝓢(Space d, ℂ)).smooth ⊤)
  let u := hmc.toSchwartzMap hms
  have hp : freqProj χ g = ⇑(𝓕⁻ u : 𝓢(Space d, ℂ)) := by
    funext x
    rw [freqProj, SchwartzMap.fourierInv_coe, fourierInv_eq]
    congr 1
    funext η
    rw [← fourier_eq, ← SchwartzMap.fourier_coe]
    rfl
  rw [hp, ← fourier_eq, ← SchwartzMap.fourier_coe, fourier_fourierInv_eq]
  change χ ξ * (𝓕 g : 𝓢(Space d, ℂ)) ξ = _
  rw [SchwartzMap.fourier_coe, fourier_eq]

/-- Schwartz dilation g_R(X) = g(RX). -/
private def dilate {R : ℝ} (hR : 0 < R) (g : 𝓢(Space d, ℂ)) : 𝓢(Space d, ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (LinearEquiv.smulOfNeZero ℝ (Space d) R hR.ne').toContinuousLinearEquiv g

private lemma dilate_apply {R : ℝ} (hR : 0 < R) (g : 𝓢(Space d, ℂ)) (x : Space d) :
    dilate hR g x = g (R • x) := rfl

private lemma fourier_dilate {R : ℝ} (hR : 0 < R) (g : 𝓢(Space d, ℂ)) (ξ : Space d) :
    fourierTransform (dilate hR g) (R • ξ) =
      (R ^ Module.finrank ℝ (Space d))⁻¹ • fourierTransform g ξ := by
  unfold fourierTransform
  rw [← Measure.integral_comp_smul_of_nonneg volume
    (fun x => g x * ePhase (-inner ℝ x ξ)) R (hR := hR.le)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [dilate_apply, real_inner_smul_left, real_inner_smul_right]

/-- The Jacobian of the frequency substitution cancels that of the dilated datum. -/
private lemma wave_dilate {χ : Space d → ℂ} (hχ : ContDiff ℝ ∞ χ)
    (hc : HasCompactSupport χ) {R : ℝ} (hR : 0 < R)
    (g : 𝓢(Space d, ℂ)) (x : Space d) (t : ℝ) :
    halfWave t (freqProj (fun ξ => χ (R⁻¹ • ξ)) (dilate hR g)) x =
      halfWave (R * t) (freqProj χ g) (R • x) := by
  have hχ' : ContDiff ℝ ∞ (fun ξ => χ (R⁻¹ • ξ)) :=
    hχ.comp (contDiff_id.const_smul R⁻¹)
  have hc' := hc.comp_smul (inv_ne_zero hR.ne')
  unfold halfWave invFourierTransform
  simp_rw [fourier_projection hχ' hc', fourier_projection hχ hc]
  let F := fun ξ : Space d =>
    ePhase (t * ‖ξ‖) * (χ (R⁻¹ • ξ) * fourierTransform (dilate hR g) ξ) *
      ePhase (inner ℝ x ξ)
  have hsub : (∫ ξ, F ξ) = R ^ Module.finrank ℝ (Space d) • ∫ ξ, F (R • ξ) := by
    rw [Measure.integral_comp_smul_of_nonneg volume F R (hR := hR.le),
      smul_inv_smul₀ (pow_ne_zero _ hR.ne')]
  rw [hsub, ← integral_smul]
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  dsimp only [F]
  rw [inv_smul_smul₀ hR.ne', fourier_dilate hR, real_inner_smul_left,
    real_inner_smul_right, norm_smul, Real.norm_of_nonneg hR.le,
    show t * (R * ‖ξ‖) = R * t * ‖ξ‖ by ring, ← smul_mul_assoc, ← mul_smul_comm,
    ← mul_smul_comm, smul_inv_smul₀ (pow_ne_zero _ hR.ne')]

/-- Pull back the restricted measure by the inverse dilation. Using a measurable
embedding lets us change variables in the extended norm without a finiteness premise. -/
private lemma norm_dilate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasureSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    [Measure.IsAddHaarMeasure (volume : Measure E)]
    {R q : ℝ} (hR : 0 < R) (hq : 0 < q) (s : Set E) (F : E → ℂ) :
    eLpNorm F (ENNReal.ofReal q) (volume.restrict ((fun x : E => R⁻¹ • x) ⁻¹' s)) =
      ENNReal.ofReal (R ^ ((Module.finrank ℝ E : ℝ) * (1 / q))) *
        eLpNorm (fun x => F (R • x)) (ENNReal.ofReal q) (volume.restrict s) := by
  have he : MeasurableEmbedding (fun x : E => R⁻¹ • x) :=
    (Homeomorph.smulOfNeZero R⁻¹ (inv_ne_zero hR.ne') (α := E)).toMeasurableEquiv.measurableEmbedding
  have hm := he.eLpNorm_map_measure (g := fun x => F (R • x)) (p := ENNReal.ofReal q)
    (μ := volume.restrict ((fun x : E => R⁻¹ • x) ⁻¹' s))
  rw [← he.restrict_map, Measure.map_addHaar_smul volume (inv_ne_zero hR.ne'),
    inv_pow, inv_inv, abs_of_pos (pow_pos hR _), Measure.restrict_smul,
    eLpNorm_smul_measure_of_ne_zero_of_ne_top (ENNReal.ofReal_pos.mpr hq).ne'
      ENNReal.ofReal_ne_top, ENNReal.toReal_div, ENNReal.toReal_one,
    ENNReal.toReal_ofReal hq.le, ENNReal.ofReal_rpow_of_pos (pow_pos hR _),
    ← Real.rpow_natCast_mul hR.le] at hm
  simpa only [Function.comp_def, smul_inv_smul₀ hR.ne', smul_eq_mul] using hm.symm

/-- Equivalently, the norm of g_R is R^(-d/q) times the norm of g. -/
private lemma norm_space {R q : ℝ} (hR : 0 < R) (hq : 0 < q) (g : 𝓢(Space d, ℂ)) :
    eLpNorm (fun x => g x) (ENNReal.ofReal q) volume =
      ENNReal.ofReal (R ^ ((d : ℝ) * (1 / q))) *
        eLpNorm (fun x => dilate hR g x) (ENNReal.ofReal q) volume := by
  simpa only [preimage_univ, Measure.restrict_univ, Space, finrank_euclideanSpace_fin,
    dilate_apply] using norm_dilate hR hq univ (fun x => g x)

private lemma slab_volume (a b : ℝ) :
    (volume : Measure (Space d)).prod (volume.restrict (Icc a b)) =
      volume.restrict (univ ×ˢ Icc a b) := by
  rw [Measure.volume_eq_prod (Space d) ℝ, ← Measure.prod_restrict, Measure.restrict_univ]

/-- The joint dilation contributes R^((d+1)/q) in the spacetime norm. -/
private lemma norm_spacetime {R q : ℝ} (hR : 0 < R) (hq : 0 < q) (F : Space d × ℝ → ℂ) :
    eLpNorm F (ENNReal.ofReal q) (volume.prod (volume.restrict (Icc R (2 * R)))) =
      ENNReal.ofReal (R ^ (((d : ℝ) + 1) * (1 / q))) *
        eLpNorm (fun z : Space d × ℝ => F (R • z.1, R * z.2)) (ENNReal.ofReal q)
          (volume.prod (volume.restrict (Icc (1 : ℝ) 2))) := by
  have pre : (fun z : Space d × ℝ => R⁻¹ • z) ⁻¹' (univ ×ˢ Icc (1 : ℝ) 2) =
      univ ×ˢ Icc R (2 * R) := by
    ext z
    simp only [mem_preimage, mem_prod, mem_univ, true_and, mem_Icc, Prod.smul_snd,
      smul_eq_mul, le_inv_mul_iff₀ hR, inv_mul_le_iff₀ hR, mul_one, mul_comm R (2 : ℝ)]
  have : Measure.IsAddHaarMeasure (volume : Measure (Space d × ℝ)) := by
    rw [Measure.volume_eq_prod]
    infer_instance
  rw [slab_volume, slab_volume, ← pre, norm_dilate hR hq]
  simp only [Module.finrank_prod, Space, finrank_euclideanSpace_fin, Module.finrank_self,
    Nat.cast_add, Nat.cast_one]
  rfl

/-- Conjugation in physical space conjugates and reflects the Fourier symbol. -/
private def reflect (χ : Space d → ℂ) (ξ : Space d) : ℂ := conj (χ (-ξ))

private lemma reflect_admissible {χ : Space d → ℂ} (hχ : ContDiff ℝ ∞ χ)
    (hc : HasCompactSupport χ) (hz : 0 ∉ tsupport χ) :
    ContDiff ℝ ∞ (reflect χ) ∧ HasCompactSupport (reflect χ) ∧ 0 ∉ tsupport (reflect χ) := by
  refine ⟨Complex.conjCLE.contDiff.comp (hχ.comp contDiff_id.neg), ?_, ?_⟩
  · exact (hc.comp_homeomorph (Homeomorph.neg _)).comp_left (map_zero (conj : ℂ →+* ℂ))
  · rw [notMem_tsupport_iff_eventuallyEq] at hz ⊢
    have ht : Tendsto (fun ξ : Space d => -ξ) (nhds 0) (nhds 0) := by
      simpa using (continuous_neg.tendsto (0 : Space d))
    filter_upwards [hz.comp_tendsto ht] with ξ hξ
    change χ (-ξ) = 0 at hξ
    simp only [reflect, hξ, map_zero, Pi.zero_apply]

private def conjugate (g : 𝓢(Space d, ℂ)) : 𝓢(Space d, ℂ) :=
  SchwartzMap.postcompCLM Complex.conjCLE.toContinuousLinearMap g

private lemma conj_phase (s : ℝ) : conj (ePhase s) = ePhase (-s) := by
  rw [ePhase, ← Complex.exp_conj, ePhase]
  simp [map_ofNat]

private lemma fourier_conjugate (g : 𝓢(Space d, ℂ)) (ξ : Space d) :
    fourierTransform (conjugate g) ξ = conj (fourierTransform g (-ξ)) := by
  unfold fourierTransform
  rw [← integral_conj]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [map_mul, conj_phase, inner_neg_right, neg_neg]
  rfl

private lemma wave_conjugate {χ : Space d → ℂ} (hχ : ContDiff ℝ ∞ χ)
    (hc : HasCompactSupport χ) (hr : ContDiff ℝ ∞ (reflect χ))
    (hrc : HasCompactSupport (reflect χ)) (g : 𝓢(Space d, ℂ)) (x : Space d) (t : ℝ) :
    halfWave t (freqProj (reflect χ) (conjugate g)) x =
      conj (halfWave (-t) (freqProj χ g) x) := by
  unfold halfWave invFourierTransform
  simp_rw [fourier_projection hr hrc, fourier_projection hχ hc]
  rw [← integral_conj, ← integral_neg_eq_self (μ := volume)]
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  simp only [fourier_conjugate, reflect, neg_neg, norm_neg, inner_neg_right, map_mul,
    conj_phase, neg_mul]

/-- Keep the data norm on both sides in dilated coordinates. This way we need
only multiplication of extended norms, even if the common factor vanishes. -/
private lemma scale_factor (d : ℕ) {C M R L q : ℝ} (hC : 0 < C) (hM : C ≤ M)
    (hR : 0 < R) (hL : 0 ≤ L) (N : ℝ≥0∞) :
    ENNReal.ofReal (R ^ (((d : ℝ) + 1) * (1 / q))) * (ENNReal.ofReal (C * L) * N) ≤
      ENNReal.ofReal (M * R ^ (1 / q) * L) *
        (ENNReal.ofReal (R ^ ((d : ℝ) * (1 / q))) * N) := by
  have hM' := hC.trans_le hM
  rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), add_mul, one_mul, Real.rpow_add hR]
  refine mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) zero_le
  calc
    _ ≤ R ^ ((d : ℝ) * (1 / q)) * R ^ (1 / q) * (M * L) := by gcongr
    _ = _ := by ring

private lemma scaled_positive (hd : 3 ≤ d) (h : UnitTimeAnnular d)
    {χ : Space d → ℂ} (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (hz : 0 ∉ tsupport χ) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℝ, C ≤ M → ∀ R : ℝ, 2 ≤ R → ∀ g : 𝓢(Space d, ℂ),
      eLpNorm (fun z : Space d × ℝ => halfWave z.2 (freqProj χ g) z.1)
          (ENNReal.ofReal (qCrit d)) (volume.prod (volume.restrict (Icc R (2 * R)))) ≤
        ENNReal.ofReal (M * R ^ (1 / qCrit d) * lLog R ^ (2 / qCrit d)) *
          eLpNorm (fun x => g x) (ENNReal.ofReal (qCrit d)) volume := by
  obtain ⟨C, hC, hu⟩ := h (by omega) χ hχ hc hz
  refine ⟨C, hC, ?_⟩
  intro M hM R hR g
  have hR' : 0 < R := by linarith
  have hq : 0 < qCrit d := by
    have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
    exact div_pos (by linarith) (by linarith)
  have hL : 0 ≤ lLog R := add_nonneg zero_le_one (Real.log_nonneg (by linarith))
  rw [norm_spacetime hR' hq]
  simp only [← wave_dilate hχ hc hR']
  refine le_trans (mul_le_mul_of_nonneg_left (hu R hR (dilate hR' g)) zero_le) ?_
  rw [norm_space hR' hq g]
  exact scale_factor d hC hM hR' (Real.rpow_nonneg hL _) _

private lemma norm_conjugate {α : Type*} [MeasurableSpace α] (f : α → ℂ)
    (p : ℝ≥0∞) (μ : Measure α) :
    eLpNorm (fun x => conj (f x)) p μ = eLpNorm f p μ :=
  eLpNorm_conj f p μ

end AnnularScaling

open AnnularScaling in
/-- Section 2.1, equation (LS). Rescale the positive estimate and recover the
negative sign by conjugating the datum and reflecting and conjugating the cutoff. -/
theorem criticalAnnularLocalSmoothing_of_unitTimeAnnular {d : ℕ}
    (hd : 3 ≤ d) (h : UnitTimeAnnular d) : CriticalAnnularLocalSmoothing d := by
  intro _ χ hχ hc hz
  obtain ⟨hr, hrc, hrz⟩ := reflect_admissible hχ hc hz
  obtain ⟨C, hC, hp⟩ := scaled_positive hd h hχ hc hz
  obtain ⟨D, _, hn⟩ := scaled_positive hd h hr hrc hrz
  refine ⟨max C D, hC.trans_le (le_max_left _ _), ?_⟩
  intro R hR σ hσ g
  rcases hσ with rfl | rfl
  · simpa only [Int.cast_one, one_mul] using hp _ (le_max_left C D) R hR g
  · have hb := hn _ (le_max_right C D) R hR (conjugate g)
    simp_rw [wave_conjugate hχ hc hr hrc] at hb
    have hg : (fun x => conjugate g x) = (fun x => conj (g x)) := rfl
    rw [hg, norm_conjugate, norm_conjugate] at hb
    simpa only [Int.cast_neg, Int.cast_one, neg_one_mul] using hb

end

end ZeroLossLocalSmoothing
