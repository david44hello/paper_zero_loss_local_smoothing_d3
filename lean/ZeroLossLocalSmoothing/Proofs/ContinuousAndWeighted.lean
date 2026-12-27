-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ZeroLossLocalSmoothing.Proofs.ContinuousAnnular
import all ZeroLossLocalSmoothing.Proofs.ContinuousAnnular
public import ZeroLossLocalSmoothing.Proofs.Wave2Interfaces
public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.Fourier.Convolution
public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.PSeries
public import Mathlib.MeasureTheory.Constructions.HaarToSphere

@[expose] public section

open Finset MeasureTheory Set
open scoped ENNReal ContDiff Pointwise FourierTransform

namespace ZeroLossLocalSmoothing.Proofs

noncomputable section

/-! ### 5. Section 7.3 Helpers and Proof (`thm_1_1_iii_from_discrete`) -/

private lemma exists_radial_cutoff_nhds {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ χ : ℝ → ℂ,
      ContDiff ℝ (∞ : WithTop ℕ∞) χ ∧ HasCompactSupport χ ∧
      tsupport χ ⊆ Ioi (0 : ℝ) ∧
      ∀ ρ ∈ Icc (3 * a / 4) (5 * b / 4), χ ρ = 1 := by
  obtain ⟨χ₀, _, hχ₀_sm, hχ₀_cpt, hχ₀_Ioo, _, hχ₀_one, _, _, _, _⟩ :=
    exists_nested_real_cutoffs (a := 3 * a / 4) (b := 5 * b / 4) (by linarith) (by linarith)
  refine ⟨χ₀, hχ₀_sm, hχ₀_cpt, ?_, hχ₀_one⟩
  intro ρ hρ
  have h := hχ₀_Ioo hρ
  exact show 0 < ρ by linarith [h.1]

private lemma radial_reproducing_conv {d : ℕ} {p a b : ℝ} (hp1 : 1 < p) (hp2 : p < 2)
    (ha : 0 < a) (hab : a < b)
    {χ : ℝ → ℂ} (hχ_smooth : ContDiff ℝ (∞ : WithTop ℕ∞) χ)
    (hχ_cpt : HasCompactSupport χ) (hχ_supp : tsupport χ ⊆ Ioi (0 : ℝ))
    (hχ_one : ∀ ρ ∈ Icc (3 * a / 4) (5 * b / 4), χ ρ = 1)
    {K : Space d → ℂ} (hK_meas : AEStronglyMeasurable K volume)
    (hK_Lp : eLpNorm K (ENNReal.ofReal p) volume < ⊤)
    (hK_supp : DistFourierSuppIn K {ξ : Space d | a ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ b}) :
    K =ᵐ[volume]
      (fun x : Space d =>
        ∫ z : Space d, invFourierTransform (fun ξ : Space d => χ ‖ξ‖) (x - z) * K z) := by
  have hp0 : 0 < p := by linarith
  have hp_ge1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp1.le
  obtain ⟨hχ_rad_sm, hχ_rad_cpt⟩ := contDiff_radial_of_tsupport_Ioi (d := d) hχ_smooth hχ_cpt hχ_supp
  let Kχ : Space d → ℂ := invFourierTransform (fun ξ : Space d => χ ‖ξ‖)
  have hKχ_int : Integrable Kχ volume := smooth_compact_invFourier_integrable_cw hχ_rad_sm hχ_rad_cpt
  obtain ⟨hKχ_cont, C_Kχ, hCKχ_nn, hKχ_bdd⟩ :=
    invFourierTransform_continuous_and_bound hχ_rad_sm.continuous hχ_rad_cpt
  let K₀ : Space d → ℂ := hK_meas.mk K
  have hK₀_sm : StronglyMeasurable K₀ := hK_meas.stronglyMeasurable_mk
  have hK₀_ae : K =ᵐ[volume] K₀ := hK_meas.ae_eq_mk
  let L : Space d → ℂ := fun x => ∫ z : Space d, Kχ (x - z) * K z
  have hL_eq : L = fun x => ∫ z : Space d, Kχ (x - z) * K₀ z := by
    funext x; refine integral_congr_ae ?_; filter_upwards [hK₀_ae] with z hz; rw [hz]
  have hL_sm : StronglyMeasurable L := by
    rw [hL_eq]
    exact ((hKχ_cont.comp (continuous_fst.sub continuous_snd)).stronglyMeasurable.mul
      (hK₀_sm.comp_measurable measurable_snd)).integral_prod_right'
  have hK_memLp : MemLp K (ENNReal.ofReal p) volume :=
    (memLp_iff_eLpNorm_of_pos (ENNReal.ofReal_pos.mpr hp0)).mpr hK_Lp
  have hK_locInt : LocallyIntegrable K volume := hK_memLp.locallyIntegrable hp_ge1
  have hL_Lp : eLpNorm L (ENNReal.ofReal p) volume < ⊤ := by
    have hY := young_conv_eLpNorm_le hp1 hKχ_cont.aestronglyMeasurable hK_meas
    refine lt_of_le_of_lt hY (ENNReal.mul_lt_top ?_ hK_Lp)
    have h1 : (∫⁻ w : Space d, ENNReal.ofReal ‖Kχ w‖) = ∫⁻ w : Space d, ‖Kχ w‖ₑ := by
      congr 1; funext w; exact ofReal_norm_eq_enorm' _
    rw [h1]; exact hKχ_int.2
  have hL_locInt : LocallyIntegrable L volume :=
    ((memLp_iff_eLpNorm_of_pos (ENNReal.ofReal_pos.mpr hp0)).mpr hL_Lp).locallyIntegrable hp_ge1
  refine ae_eq_of_integral_contDiff_smul_eq hK_locInt hL_locInt ?_
  intro g hg_sm hg_cpt
  let gC : Space d → ℂ := fun x => ((g x : ℝ) : ℂ)
  have hgC_sm : ContDiff ℝ (∞ : WithTop ℕ∞) gC := Complex.ofRealCLM.contDiff.comp hg_sm
  have hgC_cpt : HasCompactSupport gC := hg_cpt.comp_left Complex.ofReal_zero
  let ψs : SchwartzMap (Space d) ℂ := hgC_cpt.toSchwartzMap hgC_sm
  let φ₀ : SchwartzMap (Space d) ℂ := 𝓕⁻ ψs
  let χφ_fn : Space d → ℂ := fun ξ => χ ‖ξ‖ * φ₀ ξ
  have hχφ_sm : ContDiff ℝ (∞ : WithTop ℕ∞) χφ_fn := hχ_rad_sm.mul (φ₀.smooth ⊤)
  have hχφ_cpt : HasCompactSupport χφ_fn :=
    hχ_rad_cpt.of_isClosed_subset (isClosed_tsupport _) (closure_mono fun ξ hξ h0 => hξ (by simp [χφ_fn, h0]))
  let χφs : SchwartzMap (Space d) ℂ := hχφ_cpt.toSchwartzMap hχφ_sm
  let φ : SchwartzMap (Space d) ℂ := φ₀ - χφs
  have hdisj : Disjoint (tsupport (fun ξ : Space d => φ ξ)) {ξ : Space d | a ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ b} := by
    rw [Set.disjoint_left]
    intro ξ hξ hmem
    have hopen : IsOpen {η : Space d | 3 * a / 4 < ‖η‖ ∧ ‖η‖ < 5 * b / 4} :=
      (isOpen_Ioi.preimage continuous_norm).inter (isOpen_Iio.preimage continuous_norm)
    have hξ_in : ξ ∈ {η : Space d | 3 * a / 4 < ‖η‖ ∧ ‖η‖ < 5 * b / 4} :=
      ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
    have hzero : ∀ η ∈ {η : Space d | 3 * a / 4 < ‖η‖ ∧ ‖η‖ < 5 * b / 4}, φ η = 0 := by
      intro η hη
      have h1 : χ ‖η‖ = 1 := hχ_one ‖η‖ ⟨hη.1.le, hη.2.le⟩
      change φ₀ η - χ ‖η‖ * φ₀ η = 0
      rw [h1, one_mul, sub_self]
    have hnot : ξ ∉ tsupport (fun η : Space d => φ η) :=
      notMem_tsupport_iff_eventuallyEq.mpr (Filter.eventually_of_mem (hopen.mem_nhds hξ_in) hzero)
    exact hnot hξ
  have hzero_pair : ∫ x : Space d, K x * fourierTransform (fun ξ => φ ξ) x = 0 := hK_supp φ hdisj
  have hft_φ₀ : ∀ x : Space d, fourierTransform (fun ξ => φ₀ ξ) x = gC x := by
    intro x
    rw [fourierTransform_eq_mathlib_fourier]
    change (𝓕 (φ₀ : Space d → ℂ)) x = ψs x
    rw [← SchwartzMap.fourier_coe φ₀, FourierTransform.fourier_fourierInv_eq ψs]
  have hft_χφ : ∀ x : Space d, fourierTransform (fun ξ => χφs ξ) x = ∫ y : Space d, gC y * Kχ (y - x) := by
    intro x
    have hφ₀_eq : ∀ ξ : Space d, φ₀ ξ = invFourierTransform gC ξ := by
      intro ξ
      rw [invFourierTransform_eq_mathlib_fourierInv]
      exact congrFun (SchwartzMap.fourierInv_coe ψs) ξ
    unfold fourierTransform
    have h1 : (fun ξ : Space d => χφs ξ * ePhase (-inner ℝ ξ x)) =
        fun ξ => ∫ y : Space d, χ ‖ξ‖ * gC y * ePhase (inner ℝ (y - x) ξ) := by
      funext ξ
      change (χ ‖ξ‖ * φ₀ ξ) * ePhase (-inner ℝ ξ x) = _
      rw [hφ₀_eq ξ]
      unfold invFourierTransform
      rw [mul_assoc, mul_comm (∫ y : Space d, gC y * ePhase (inner ℝ ξ y)), ← mul_assoc, ← integral_const_mul]
      congr 1; funext y
      rw [inner_sub_left, sub_eq_add_neg, ePhase_add, real_inner_comm ξ y, real_inner_comm ξ x]; ring
    rw [h1]
    let H : Space d → Space d → ℂ := fun ξ y => χ ‖ξ‖ * gC y * ePhase (inner ℝ (y - x) ξ)
    have hH_cont : Continuous (Function.uncurry H) :=
      ((hχ_rad_sm.continuous.comp continuous_fst).mul (hgC_sm.continuous.comp continuous_snd)).mul
        (continuous_ePhase.comp ((continuous_snd.sub continuous_const).inner continuous_fst))
    have hH_int : Integrable (Function.uncurry H) (volume.prod volume) := by
      refine ⟨hH_cont.aestronglyMeasurable, ?_⟩
      change ∫⁻ p : Space d × Space d, ‖Function.uncurry H p‖ₑ ∂(volume.prod volume) < ⊤
      have hH_meas : Measurable (fun p : Space d × Space d => ‖Function.uncurry H p‖ₑ) := by
        have heq : (fun p : Space d × Space d => ‖Function.uncurry H p‖ₑ) =
            fun p => ENNReal.ofReal ‖Function.uncurry H p‖ := funext fun p => (ofReal_norm_eq_enorm' _).symm
        rw [heq]; exact ENNReal.continuous_ofReal.measurable.comp hH_cont.norm.measurable
      rw [lintegral_prod _ hH_meas.aemeasurable]
      have hpt : ∀ ξ y : Space d, ‖Function.uncurry H (ξ, y)‖ₑ = ‖χ ‖ξ‖‖ₑ * ‖gC y‖ₑ := fun ξ y => by
        dsimp only [Function.uncurry, H]
        rw [← ofReal_norm_eq_enorm', norm_mul, norm_mul, norm_ePhase, mul_one,
            ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm_eq_enorm', ofReal_norm_eq_enorm']
      have hinner : ∀ ξ : Space d, ∫⁻ y : Space d, ‖Function.uncurry H (ξ, y)‖ₑ =
          ‖χ ‖ξ‖‖ₑ * ∫⁻ y : Space d, ‖gC y‖ₑ := fun ξ => by
        simp_rw [hpt ξ]
        exact lintegral_const_mul' _ _ (by rw [← ofReal_norm_eq_enorm']; exact ENNReal.ofReal_ne_top)
      simp_rw [hinner]
      have hχ_enorm : Measurable (fun ξ : Space d => ‖χ ‖ξ‖‖ₑ) := by
        have heq : (fun ξ : Space d => ‖χ ‖ξ‖‖ₑ) = fun ξ => ENNReal.ofReal ‖χ ‖ξ‖‖ :=
          funext fun ξ => (ofReal_norm_eq_enorm' _).symm
        rw [heq]; exact ENNReal.continuous_ofReal.measurable.comp hχ_rad_sm.continuous.norm.measurable
      rw [lintegral_mul_const _ hχ_enorm]
      exact ENNReal.mul_lt_top (hχ_rad_sm.continuous.integrable_of_hasCompactSupport hχ_rad_cpt).2
        (hgC_sm.continuous.integrable_of_hasCompactSupport hgC_cpt).2
    rw [integral_integral_swap hH_int]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    dsimp only [H, Kχ, invFourierTransform]
    rw [← integral_const_mul]
    congr 1; funext ξ; ring
  have hft_φ : ∀ x : Space d, fourierTransform (fun ξ => φ ξ) x = gC x - ∫ y : Space d, gC y * Kχ (y - x) := by
    intro x
    have hsub : (fun ξ : Space d => φ ξ * ePhase (-inner ℝ ξ x)) =
        fun ξ => φ₀ ξ * ePhase (-inner ℝ ξ x) - χφs ξ * ePhase (-inner ℝ ξ x) := by
      funext ξ; change (φ₀ ξ - χφs ξ) * _ = _; ring
    have hint1 : Integrable (fun ξ : Space d => φ₀ ξ * ePhase (-inner ℝ ξ x)) volume :=
      φ₀.integrable.norm.mono' ((φ₀.continuous.mul
        (continuous_ePhase.comp (continuous_id.inner continuous_const).neg)).aestronglyMeasurable)
        (ae_of_all _ fun ξ => by simp [norm_mul, norm_ePhase])
    have hint2 : Integrable (fun ξ : Space d => χφs ξ * ePhase (-inner ℝ ξ x)) volume :=
      χφs.integrable.norm.mono' ((χφs.continuous.mul
        (continuous_ePhase.comp (continuous_id.inner continuous_const).neg)).aestronglyMeasurable)
        (ae_of_all _ fun ξ => by simp [norm_mul, norm_ePhase])
    unfold fourierTransform
    rw [hsub, integral_sub hint1 hint2]
    exact congrArg₂ (· - ·) (hft_φ₀ x) (hft_χφ x)
  have hprod_int : Integrable (fun p : Space d × Space d => gC p.1 * Kχ (p.1 - p.2) * K₀ p.2)
      (volume.prod volume) := by
    have hq_pos : 0 < p / (p - 1) := by have := one_lt_conj_exp hp1; linarith
    have hpq : p.HolderConjugate (p / (p - 1)) := holderConjugate_div hp1
    have hmeas_prod : StronglyMeasurable (fun p : Space d × Space d => gC p.1 * Kχ (p.1 - p.2) * K₀ p.2) :=
      ((hgC_sm.continuous.comp continuous_fst).stronglyMeasurable.mul
        (hKχ_cont.comp (continuous_fst.sub continuous_snd)).stronglyMeasurable).mul
        (hK₀_sm.comp_measurable measurable_snd)
    refine ⟨hmeas_prod.aestronglyMeasurable, ?_⟩
    change ∫⁻ p : Space d × Space d, ‖gC p.1 * Kχ (p.1 - p.2) * K₀ p.2‖ₑ ∂(volume.prod volume) < ⊤
    have hnorm_meas : Measurable (fun p : Space d × Space d => ‖gC p.1 * Kχ (p.1 - p.2) * K₀ p.2‖ₑ) := by
      have heq : (fun p : Space d × Space d => ‖gC p.1 * Kχ (p.1 - p.2) * K₀ p.2‖ₑ) =
          fun p => ENNReal.ofReal ‖gC p.1 * Kχ (p.1 - p.2) * K₀ p.2‖ :=
        funext fun p => (ofReal_norm_eq_enorm' _).symm
      rw [heq]; exact ENNReal.continuous_ofReal.measurable.comp hmeas_prod.norm.measurable
    rw [lintegral_prod_symm _ hnorm_meas.aemeasurable]
    let Φ : Space d → ℝ≥0∞ := fun z => ∫⁻ y : Space d, ‖gC y‖ₑ * ‖Kχ (y - z)‖ₑ
    have hinner_eq : ∀ z : Space d,
        ∫⁻ y : Space d, ‖gC y * Kχ (y - z) * K₀ z‖ₑ = ‖K₀ z‖ₑ * Φ z := by
      intro z
      have hpt : ∀ y : Space d, ‖gC y * Kχ (y - z) * K₀ z‖ₑ = ‖K₀ z‖ₑ * (‖gC y‖ₑ * ‖Kχ (y - z)‖ₑ) := fun y => by
        rw [← ofReal_norm_eq_enorm', norm_mul, norm_mul, ENNReal.ofReal_mul (mul_nonneg (norm_nonneg _) (norm_nonneg _)),
            ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm_eq_enorm', ofReal_norm_eq_enorm', ofReal_norm_eq_enorm']
        ring
      simp_rw [hpt]
      exact lintegral_const_mul' _ _ (by rw [← ofReal_norm_eq_enorm']; exact ENNReal.ofReal_ne_top)
    simp_rw [hinner_eq]
    have hΦ_meas : Measurable Φ := by
      refine Measurable.lintegral_prod_left ?_
      have h1 : Measurable (fun p : Space d × Space d => ‖gC p.1‖ₑ) := by
        have heq : (fun p : Space d × Space d => ‖gC p.1‖ₑ) = fun p => ENNReal.ofReal ‖gC p.1‖ :=
          funext fun p => (ofReal_norm_eq_enorm' _).symm
        rw [heq]; exact ENNReal.continuous_ofReal.measurable.comp (hgC_sm.continuous.comp continuous_fst).norm.measurable
      have h2 : Measurable (fun p : Space d × Space d => ‖Kχ (p.1 - p.2)‖ₑ) := by
        have heq : (fun p : Space d × Space d => ‖Kχ (p.1 - p.2)‖ₑ) = fun p => ENNReal.ofReal ‖Kχ (p.1 - p.2)‖ :=
          funext fun p => (ofReal_norm_eq_enorm' _).symm
        rw [heq]; exact ENNReal.continuous_ofReal.measurable.comp (hKχ_cont.comp (continuous_fst.sub continuous_snd)).norm.measurable
      exact h1.mul h2
    have hK₀_enorm : Measurable (fun z : Space d => ‖K₀ z‖ₑ) := by
      have heq : (fun z : Space d => ‖K₀ z‖ₑ) = fun z => ENNReal.ofReal ‖K₀ z‖ :=
        funext fun z => (ofReal_norm_eq_enorm' _).symm
      rw [heq]; exact ENNReal.continuous_ofReal.measurable.comp hK₀_sm.norm.measurable
    have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hpq hK₀_enorm.aemeasurable hΦ_meas.aemeasurable
    refine lt_of_le_of_lt hhold (ENNReal.mul_lt_top ?_ ?_)
    · have hp0_e : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
      have hK_eq : (∫⁻ z : Space d, ‖K₀ z‖ₑ ^ p) ^ (1 / p) = eLpNorm K (ENNReal.ofReal p) volume := by
        rw [eLpNorm_congr_ae hK₀_ae, eLpNorm_eq_eLpNorm' hp0_e ENNReal.ofReal_ne_top hK₀_sm.aestronglyMeasurable,
            ENNReal.toReal_ofReal hp0.le]; rfl
      rw [hK_eq]; exact hK_Lp
    · obtain ⟨M_g, hMg⟩ := hgC_cpt.exists_bound_of_continuousOn hgC_sm.continuous.continuousOn
      let Mg' : ℝ := max M_g 0
      have hg_bdd : ∀ y : Space d, ‖gC y‖ ≤ Mg' := fun y => by
        by_cases hy : y ∈ tsupport gC
        · exact (hMg y hy).trans (le_max_left _ _)
        · rw [image_eq_zero_of_notMem_tsupport hy, norm_zero]; exact le_max_right _ _
      have hΦ_bdd : ∀ z : Space d, Φ z ≤ ENNReal.ofReal Mg' * ∫⁻ w : Space d, ‖Kχ w‖ₑ := by
        intro z
        calc Φ z ≤ ∫⁻ y : Space d, ENNReal.ofReal Mg' * ‖Kχ (y - z)‖ₑ :=
              lintegral_mono fun y => mul_le_mul' (by rw [← ofReal_norm_eq_enorm']; exact ENNReal.ofReal_le_ofReal (hg_bdd y)) le_rfl
          _ = ENNReal.ofReal Mg' * ∫⁻ y : Space d, ‖Kχ (y - z)‖ₑ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
          _ = ENNReal.ofReal Mg' * ∫⁻ w : Space d, ‖Kχ w‖ₑ := by
              congr 1; exact lintegral_sub_right_eq_self (fun w => ‖Kχ w‖ₑ) z
      have hΦ_L1 : ∫⁻ z : Space d, Φ z < ⊤ := by
        have h1 : ∫⁻ z : Space d, Φ z = (∫⁻ y : Space d, ‖gC y‖ₑ) * (∫⁻ w : Space d, ‖Kχ w‖ₑ) := by
          dsimp only [Φ]
          have hm : Measurable (Function.uncurry fun z y : Space d => ‖gC y‖ₑ * ‖Kχ (y - z)‖ₑ) := by
            have h1 : Measurable (fun p : Space d × Space d => ‖gC p.2‖ₑ) := by
              have heq : (fun p : Space d × Space d => ‖gC p.2‖ₑ) = fun p => ENNReal.ofReal ‖gC p.2‖ :=
                funext fun p => (ofReal_norm_eq_enorm' _).symm
              rw [heq]; exact ENNReal.continuous_ofReal.measurable.comp (hgC_sm.continuous.comp continuous_snd).norm.measurable
            have h2 : Measurable (fun p : Space d × Space d => ‖Kχ (p.2 - p.1)‖ₑ) := by
              have heq : (fun p : Space d × Space d => ‖Kχ (p.2 - p.1)‖ₑ) = fun p => ENNReal.ofReal ‖Kχ (p.2 - p.1)‖ :=
                funext fun p => (ofReal_norm_eq_enorm' _).symm
              rw [heq]; exact ENNReal.continuous_ofReal.measurable.comp (hKχ_cont.comp (continuous_snd.sub continuous_fst)).norm.measurable
            exact h1.mul h2
          rw [lintegral_lintegral_swap hm.aemeasurable]
          have hin : ∀ y : Space d, ∫⁻ z : Space d, ‖gC y‖ₑ * ‖Kχ (y - z)‖ₑ = ‖gC y‖ₑ * ∫⁻ w : Space d, ‖Kχ w‖ₑ := by
            intro y
            rw [lintegral_const_mul' _ _ (by rw [← ofReal_norm_eq_enorm']; exact ENNReal.ofReal_ne_top)]
            congr 1
            have hsub : ∫⁻ z : Space d, ‖Kχ (y - z)‖ₑ = ∫⁻ z : Space d, ‖Kχ (-(z - y))‖ₑ := by
              congr 1; funext z; rw [neg_sub]
            rw [hsub, lintegral_sub_right_eq_self (fun w => ‖Kχ (-w)‖ₑ) y]
            exact lintegral_neg_eq_self (fun w => ‖Kχ w‖ₑ)
          simp_rw [hin]
          have hg_enorm : Measurable (fun y : Space d => ‖gC y‖ₑ) := by
            have heq : (fun y : Space d => ‖gC y‖ₑ) = fun y => ENNReal.ofReal ‖gC y‖ :=
              funext fun y => (ofReal_norm_eq_enorm' _).symm
            rw [heq]; exact ENNReal.continuous_ofReal.measurable.comp hgC_sm.continuous.norm.measurable
          exact lintegral_mul_const _ hg_enorm
        rw [h1]
        exact ENNReal.mul_lt_top (hgC_sm.continuous.integrable_of_hasCompactSupport hgC_cpt).2 hKχ_int.2
      let B : ℝ≥0∞ := ENNReal.ofReal Mg' * ∫⁻ w : Space d, ‖Kχ w‖ₑ
      have hB_lt : B < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hKχ_int.2
      have hq1 : 1 < p / (p - 1) := one_lt_conj_exp hp1
      have hpow_le : ∫⁻ z : Space d, Φ z ^ (p / (p - 1)) ≤ B ^ (p / (p - 1) - 1) * ∫⁻ z : Space d, Φ z := by
        rw [← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by linarith) hB_lt.ne)]
        refine lintegral_mono fun z => ?_
        have hsplit : p / (p - 1) = (p / (p - 1) - 1) + 1 := by ring
        have hnn : 0 ≤ p / (p - 1) - 1 := by linarith
        conv_lhs => rw [hsplit]
        rw [ENNReal.rpow_add_of_nonneg (x := Φ z) _ _ hnn zero_le_one, ENNReal.rpow_one]
        exact mul_le_mul' (ENNReal.rpow_le_rpow (hΦ_bdd z) hnn) le_rfl
      have hfin : ∫⁻ z : Space d, Φ z ^ (p / (p - 1)) < ⊤ :=
        lt_of_le_of_lt hpow_le (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by linarith) hB_lt.ne) hΦ_L1)
      exact ENNReal.rpow_lt_top_of_nonneg (by positivity) hfin.ne
  have hswap : ∫ y : Space d, gC y * L y = ∫ x : Space d, K x * (∫ y : Space d, gC y * Kχ (y - x)) := by
    have hlhs : ∫ y : Space d, gC y * L y = ∫ y : Space d, ∫ x : Space d, gC y * Kχ (y - x) * K₀ x := by
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      dsimp only
      rw [hL_eq]
      dsimp only
      rw [← integral_const_mul]
      congr 1; funext x; ring
    have hrhs : ∫ x : Space d, K x * (∫ y : Space d, gC y * Kχ (y - x)) =
        ∫ x : Space d, ∫ y : Space d, gC y * Kχ (y - x) * K₀ x := by
      refine integral_congr_ae ?_
      filter_upwards [hK₀_ae] with x hx
      rw [hx, mul_comm, ← integral_mul_const]
    rw [hlhs, hrhs, integral_integral_swap hprod_int]
  have hint_gK : Integrable (fun x : Space d => K x * gC x) volume := by
    have := hK_locInt.integrable_smul_left_of_hasCompactSupport hg_sm.continuous hg_cpt
    refine this.congr (ae_of_all _ fun x => ?_)
    simp only [Complex.real_smul, gC, mul_comm]
  have hint_gL : Integrable (fun x : Space d => K x * (∫ y : Space d, gC y * Kχ (y - x))) volume := by
    have h1 := hprod_int.integral_prod_right
    refine h1.congr ?_
    filter_upwards [hK₀_ae] with x hx
    rw [hx, integral_mul_const, mul_comm]
  have hdiff_zero :
      (∫ x : Space d, K x * gC x) - (∫ x : Space d, K x * (∫ y : Space d, gC y * Kχ (y - x))) = 0 := by
    rw [← integral_sub hint_gK hint_gL]
    calc ∫ x : Space d, (K x * gC x - K x * ∫ y : Space d, gC y * Kχ (y - x))
        = ∫ x : Space d, K x * fourierTransform (fun ξ => φ ξ) x := by
          refine integral_congr_ae (ae_of_all _ fun x => ?_)
          dsimp only
          rw [hft_φ x]; ring
      _ = 0 := hzero_pair
  have hEq : ∫ x : Space d, gC x * K x = ∫ y : Space d, gC y * L y := by
    rw [hswap]
    have hcomm : ∫ x : Space d, gC x * K x = ∫ x : Space d, K x * gC x := by
      congr 1; funext x; ring
    rw [hcomm]
    exact sub_eq_zero.mp hdiff_zero
  simpa only [Complex.real_smul, gC] using hEq

private lemma convWithMeasure_ae_congr {d : ℕ} {K₁ K₂ : Space d → ℂ}
    (hK : K₁ =ᵐ[volume] K₂) (μ : LocallyFiniteComplexMeasure d) :
    convWithMeasure K₁ μ =ᵐ[volume] convWithMeasure K₂ μ := by
  classical
  haveI : IsFiniteMeasureOnCompacts μ.variation := μ.isFiniteOnCompacts
  let S : Set (Space d) := {z : Space d | K₁ z ≠ K₂ z}
  let N : Set (Space d) := toMeasurable volume S
  have hN_meas : MeasurableSet N := measurableSet_toMeasurable volume S
  have hSN : S ⊆ N := subset_toMeasurable volume S
  have hN_vol : volume N = 0 := by
    rw [measure_toMeasurable S]
    exact ae_iff.mp hK
  let F : Space d × Space d → ℝ≥0∞ := fun p => N.indicator (fun _ => (1 : ℝ≥0∞)) (p.1 - p.2)
  have hF_meas : Measurable F :=
    measurable_const.indicator (hN_meas.preimage (continuous_fst.sub continuous_snd).measurable)
  have hswap : ∫⁻ x : Space d, (∫⁻ y : Space d, F (x, y) ∂μ.variation) ∂volume = 0 := by
    rw [lintegral_lintegral_swap (f := fun x y => F (x, y)) hF_meas.aemeasurable]
    have hinner : ∀ y : Space d, ∫⁻ x : Space d, F (x, y) ∂volume = 0 := by
      intro y
      have heq : (fun x : Space d => F (x, y)) =
          fun x : Space d => N.indicator (fun _ => (1 : ℝ≥0∞)) (-y + x) := by
        funext x
        simp only [F, sub_eq_neg_add]
      rw [heq, lintegral_add_left_eq_self (fun x => N.indicator (fun _ => (1 : ℝ≥0∞)) x) (-y)]
      rw [lintegral_indicator hN_meas, lintegral_const, Measure.restrict_apply_univ, hN_vol,
        mul_zero]
    simp [hinner]
  have hae_x : ∀ᵐ x ∂volume, ∫⁻ y : Space d, F (x, y) ∂μ.variation = 0 :=
    (lintegral_eq_zero_iff hF_meas.lintegral_prod_right').mp hswap
  filter_upwards [hae_x] with x hx
  have hFx_meas : Measurable (fun y : Space d => F (x, y)) :=
    hF_meas.comp (continuous_const.prodMk continuous_id).measurable
  have hae_y : ∀ᵐ y ∂μ.variation, F (x, y) = 0 :=
    (lintegral_eq_zero_iff hFx_meas).mp hx
  unfold convWithMeasure
  refine integral_congr_ae ?_
  filter_upwards [hae_y] with y hy
  have hnotN : x - y ∉ N := by
    intro hmem
    have h1 : F (x, y) = 1 := by simp [F, Set.indicator_apply, hmem]
    rw [h1] at hy
    exact one_ne_zero hy
  have heq : K₁ (x - y) = K₂ (x - y) := by
    by_contra hne
    exact hnotN (hSN hne)
  rw [heq]

private lemma unitCellNorm_le_of_le {d : ℕ} {p q : ℝ} (hp0 : 0 < p) (hpq : p ≤ q)
    (μ : LocallyFiniteComplexMeasure d) :
    unitCellNorm q μ ≤ unitCellNorm p μ := by
  have hq0 : 0 < q := lt_of_lt_of_le hp0 hpq
  unfold unitCellNorm
  set S : ℝ≥0∞ := ∑' ν : Fin d → ℤ, (μ.variation (unitCube d ν)) ^ p
  by_cases hS_top : S = ⊤
  · rw [hS_top, ENNReal.top_rpow_of_pos (by positivity)]
    exact le_top
  by_cases hS_zero : S = 0
  · have hall : ∀ ν : Fin d → ℤ, (μ.variation (unitCube d ν)) ^ p = 0 := by
      intro ν
      have hle : (μ.variation (unitCube d ν)) ^ p ≤ S :=
        ENNReal.le_tsum (f := fun ν : Fin d → ℤ => (μ.variation (unitCube d ν)) ^ p) ν
      rw [hS_zero, nonpos_iff_eq_zero] at hle
      exact hle
    have hq_zero : ∀ ν : Fin d → ℤ, (μ.variation (unitCube d ν)) ^ q = 0 := by
      intro ν
      have h0 : μ.variation (unitCube d ν) = 0 := by
        have h := hall ν
        rw [ENNReal.rpow_eq_zero_iff] at h
        rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact h1
        · linarith
      rw [h0, ENNReal.zero_rpow_of_pos hq0]
    simp_rw [hq_zero]
    rw [tsum_zero, ENNReal.zero_rpow_of_pos (by positivity)]
    exact zero_le
  have hS1p_ne_top : S ^ (1 / p) ≠ ⊤ := by
    intro h
    rw [ENNReal.rpow_eq_top_iff] at h
    rcases h with ⟨_, hlt⟩ | ⟨htop, _⟩
    · have : 0 < 1 / p := by positivity
      linarith
    · exact hS_top htop
  have hS1p_ne_zero : S ^ (1 / p) ≠ 0 := by
    intro h
    rw [ENNReal.rpow_eq_zero_iff] at h
    rcases h with ⟨h0, _⟩ | ⟨htop, _⟩
    · exact hS_zero h0
    · exact hS_top htop
  have hterm : ∀ ν : Fin d → ℤ,
      (μ.variation (unitCube d ν)) ^ q ≤
        (μ.variation (unitCube d ν)) ^ p * (S ^ (1 / p)) ^ (q - p) := by
    intro ν
    by_cases h0 : μ.variation (unitCube d ν) = 0
    · rw [h0, ENNReal.zero_rpow_of_pos hq0]
      exact zero_le
    have hle_p : (μ.variation (unitCube d ν)) ^ p ≤ S :=
      ENNReal.le_tsum (f := fun ν : Fin d → ℤ => (μ.variation (unitCube d ν)) ^ p) ν
    have hne_top : μ.variation (unitCube d ν) ≠ ⊤ := by
      intro htop
      rw [htop, ENNReal.top_rpow_of_pos hp0, top_le_iff] at hle_p
      exact hS_top hle_p
    have hle : μ.variation (unitCube d ν) ≤ S ^ (1 / p) := by
      have h1 := ENNReal.rpow_le_rpow hle_p (by positivity : (0 : ℝ) ≤ 1 / p)
      rw [one_div, ENNReal.rpow_rpow_inv hp0.ne', ← one_div] at h1
      exact h1
    have hsplit : (μ.variation (unitCube d ν)) ^ q =
        (μ.variation (unitCube d ν)) ^ p * (μ.variation (unitCube d ν)) ^ (q - p) := by
      rw [← ENNReal.rpow_add p (q - p) h0 hne_top, add_sub_cancel]
    rw [hsplit]
    exact mul_le_mul' le_rfl (ENNReal.rpow_le_rpow hle (sub_nonneg.mpr hpq))
  have hsum : ∑' ν : Fin d → ℤ, (μ.variation (unitCube d ν)) ^ q ≤ (S ^ (1 / p)) ^ q := by
    calc ∑' ν : Fin d → ℤ, (μ.variation (unitCube d ν)) ^ q
        ≤ ∑' ν : Fin d → ℤ, (μ.variation (unitCube d ν)) ^ p * (S ^ (1 / p)) ^ (q - p) :=
          ENNReal.tsum_le_tsum hterm
      _ = S * (S ^ (1 / p)) ^ (q - p) := ENNReal.tsum_mul_right
      _ = (S ^ (1 / p)) ^ p * (S ^ (1 / p)) ^ (q - p) := by
          rw [one_div, ENNReal.rpow_inv_rpow hp0.ne']
      _ = (S ^ (1 / p)) ^ q := by
          rw [← ENNReal.rpow_add p (q - p) hS1p_ne_zero hS1p_ne_top, add_sub_cancel]
  calc (∑' ν : Fin d → ℤ, (μ.variation (unitCube d ν)) ^ q) ^ (1 / q)
      ≤ ((S ^ (1 / p)) ^ q) ^ (1 / q) := ENNReal.rpow_le_rpow hsum (by positivity)
    _ = S ^ (1 / p) := by rw [one_div q, ENNReal.rpow_rpow_inv hq0.ne']

private lemma invFourierTransform_radial_decay {d : ℕ}
    {χ : ℝ → ℂ} (hχ_smooth : ContDiff ℝ (∞ : WithTop ℕ∞) χ)
    (hχ_cpt : HasCompactSupport χ) (hχ_supp : tsupport χ ⊆ Ioi (0 : ℝ))
    (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ w : Space d,
      ‖invFourierTransform (fun ξ : Space d => χ ‖ξ‖) w‖ ≤
        C * (1 + ‖w‖) ^ (-(N : ℝ)) := by
  obtain ⟨hsm, hcpt⟩ := contDiff_radial_of_tsupport_Ioi (d := d) hχ_smooth hχ_cpt hχ_supp
  exact smooth_compact_invFourier_decay hsm hcpt N

private lemma rpow_neg_two_d_le_of_le_mul {d : ℕ} {A B C : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (h : A ≤ C * B) :
    B ^ (-(2 * (d : ℝ))) ≤ C ^ (2 * (d : ℝ)) * A ^ (-(2 * (d : ℝ))) := by
  have h1 : (C * B) ^ (-(2 * (d : ℝ))) ≤ A ^ (-(2 * (d : ℝ))) :=
    Real.rpow_le_rpow_of_nonpos hA h (neg_nonpos.mpr (by positivity))
  rw [Real.mul_rpow hC.le hB.le] at h1
  have h2 := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hC.le (2 * (d : ℝ)))
  rw [← mul_assoc, ← Real.rpow_add hC, add_neg_cancel, Real.rpow_zero, one_mul] at h2
  exact h2

private lemma sum_piFinset_prod_eq_pow (d : ℕ) (t : Finset ℤ) (g : ℤ → ℝ) :
    ∑ m ∈ Fintype.piFinset (fun _ : Fin d => t), ∏ i : Fin d, g (m i) = (∑ k ∈ t, g k) ^ d := by
  classical
  induction d with
  | zero =>
    have hcard : Fintype.piFinset (fun _ : Fin 0 => t) = {Fin.elim0} := by
      ext m
      simp only [Fintype.mem_piFinset, Finset.mem_singleton]
      constructor
      · intro _; funext i; exact Fin.elim0 i
      · intro _ i; exact Fin.elim0 i
    rw [hcard, Finset.sum_singleton]
    simp
  | succ d ih =>
    let e : ℤ × (Fin d → ℤ) → (Fin (d + 1) → ℤ) := fun p => Fin.cons p.1 p.2
    have he_inj : ∀ p₁ ∈ t ×ˢ Fintype.piFinset (fun _ : Fin d => t),
        ∀ p₂ ∈ t ×ˢ Fintype.piFinset (fun _ : Fin d => t), e p₁ = e p₂ → p₁ = p₂ := by
      intro p₁ _ p₂ _ h
      have h0 : p₁.1 = p₂.1 := by simpa [e] using congrFun h 0
      have htl : p₁.2 = p₂.2 := by
        funext i
        simpa [e] using congrFun h i.succ
      exact Prod.ext h0 htl
    have he_mem : ∀ p ∈ t ×ˢ Fintype.piFinset (fun _ : Fin d => t),
        e p ∈ Fintype.piFinset (fun _ : Fin (d + 1) => t) := by
      intro p hp
      simp only [Finset.mem_product, Fintype.mem_piFinset] at hp ⊢
      intro i
      refine Fin.cases ?_ ?_ i
      · simpa [e] using hp.1
      · intro j; simpa [e] using hp.2 j
    have he_surj : ∀ m ∈ Fintype.piFinset (fun _ : Fin (d + 1) => t),
        ∃ p ∈ t ×ˢ Fintype.piFinset (fun _ : Fin d => t), e p = m := by
      intro m hm
      simp only [Fintype.mem_piFinset] at hm
      refine ⟨(m 0, fun j : Fin d => m j.succ), ?_, ?_⟩
      · simp only [Finset.mem_product, Fintype.mem_piFinset]
        exact ⟨hm 0, fun j => hm j.succ⟩
      · funext i
        refine Fin.cases ?_ ?_ i
        · simp [e]
        · intro j; simp [e]
    have hbij :
        ∑ m ∈ Fintype.piFinset (fun _ : Fin (d + 1) => t), ∏ i : Fin (d + 1), g (m i) =
          ∑ p ∈ t ×ˢ Fintype.piFinset (fun _ : Fin d => t), ∏ i : Fin (d + 1), g (e p i) := by
      symm
      exact Finset.sum_nbij e he_mem he_inj
        (fun m hm => by rcases he_surj m hm with ⟨p, hp, rfl⟩; exact ⟨p, hp, rfl⟩)
        (fun _ _ => rfl)
    rw [hbij, Finset.sum_product]
    have hterm : ∀ k : ℤ, ∀ m : Fin d → ℤ,
        (∏ i : Fin (d + 1), g (e (k, m) i)) = g k * ∏ j : Fin d, g (m j) := fun k m => by
      rw [Fin.prod_univ_succ]
      simp [e]
    simp_rw [hterm, ← Finset.mul_sum, ih, ← Finset.sum_mul, pow_succ']

private lemma tsum_intVec_decay_le (d : ℕ) :
    ∃ S : ℝ, 0 < S ∧
      (∑' m : Fin d → ℤ, ENNReal.ofReal ((1 + ‖intVec d m‖) ^ (-(2 * (d : ℝ))))) ≤
        ENNReal.ofReal S := by
  classical
  refine ⟨(5 : ℝ) ^ d, by positivity, ?_⟩
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun s => ?_
  let N : ℕ := s.sup fun m => Finset.univ.sup fun i : Fin d => (m i).natAbs
  let M_N : Finset (Fin d → ℤ) := Fintype.piFinset fun _ : Fin d => Finset.Icc (-(N : ℤ)) (N : ℤ)
  have hsub : s ⊆ M_N := by
    intro m hm
    simp only [M_N, Fintype.mem_piFinset, Finset.mem_Icc]
    intro i
    have h1 : (m i).natAbs ≤ Finset.univ.sup fun j : Fin d => (m j).natAbs :=
      Finset.le_sup (f := fun j : Fin d => (m j).natAbs) (Finset.mem_univ i)
    have h2 : (Finset.univ.sup fun j : Fin d => (m j).natAbs) ≤ N :=
      Finset.le_sup (f := fun m : Fin d → ℤ => Finset.univ.sup fun j : Fin d => (m j).natAbs) hm
    omega
  have hpt : ∀ m : Fin d → ℤ,
      (1 + ‖intVec d m‖) ^ (-(2 * (d : ℝ))) ≤ ∏ i : Fin d, (1 + |(m i : ℝ)|) ^ (-2 : ℝ) := by
    intro m
    have hprod_le_aux : ∀ t : Finset (Fin d),
        ∏ i ∈ t, (1 + |(m i : ℝ)|) ^ 2 ≤ ∏ _i ∈ t, (1 + ‖intVec d m‖) ^ 2 := by
      intro t
      induction t using Finset.induction_on with
      | empty => simp
      | @insert i t hit ih =>
        rw [Finset.prod_insert hit, Finset.prod_insert hit]
        have hi : |(m i : ℝ)| ≤ ‖intVec d m‖ := by
          rw [← Real.norm_eq_abs, ← intVec_apply m i]
          exact PiLp.norm_apply_le (intVec d m) i
        have hsq : (1 + |(m i : ℝ)|) ^ 2 ≤ (1 + ‖intVec d m‖) ^ 2 := by
          nlinarith [abs_nonneg (m i : ℝ), norm_nonneg (intVec d m)]
        exact mul_le_mul hsq ih (Finset.prod_nonneg fun _ _ => by positivity) (by positivity)
    have hprod_le :
        ∏ i : Fin d, (1 + |(m i : ℝ)|) ^ 2 ≤ (1 + ‖intVec d m‖) ^ (2 * d) := by
      calc ∏ i : Fin d, (1 + |(m i : ℝ)|) ^ 2
          ≤ ∏ _i : Fin d, (1 + ‖intVec d m‖) ^ 2 := hprod_le_aux Finset.univ
        _ = ((1 + ‖intVec d m‖) ^ 2) ^ d := by rw [Finset.prod_const, Finset.card_fin]
        _ = (1 + ‖intVec d m‖) ^ (2 * d) := by rw [← pow_mul]
    have hprod_pos : 0 < ∏ i : Fin d, (1 + |(m i : ℝ)|) ^ 2 :=
      Finset.prod_pos fun i _ => by positivity
    have hinv : ((1 + ‖intVec d m‖) ^ (2 * d))⁻¹ ≤ (∏ i : Fin d, (1 + |(m i : ℝ)|) ^ 2)⁻¹ :=
      inv_anti₀ hprod_pos hprod_le
    have hlhs : (1 + ‖intVec d m‖) ^ (-(2 * (d : ℝ))) = ((1 + ‖intVec d m‖) ^ (2 * d))⁻¹ := by
      have hexp : -(2 * (d : ℝ)) = -((2 * d : ℕ) : ℝ) := by push_cast; ring
      rw [hexp, Real.rpow_neg (by positivity), Real.rpow_natCast]
    have hrhs : (∏ i : Fin d, (1 + |(m i : ℝ)|) ^ 2)⁻¹ =
        ∏ i : Fin d, (1 + |(m i : ℝ)|) ^ (-2 : ℝ) := by
      rw [← Finset.prod_inv_distrib]
      refine Finset.prod_congr rfl fun i _ => (rpow_neg_two_eq_inv_sq (by positivity)).symm
    rw [hlhs, ← hrhs]
    exact hinv
  calc ∑ m ∈ s, ENNReal.ofReal ((1 + ‖intVec d m‖) ^ (-(2 * (d : ℝ))))
      ≤ ∑ m ∈ M_N, ENNReal.ofReal ((1 + ‖intVec d m‖) ^ (-(2 * (d : ℝ)))) :=
        Finset.sum_le_sum_of_subset hsub
    _ = ENNReal.ofReal (∑ m ∈ M_N, (1 + ‖intVec d m‖) ^ (-(2 * (d : ℝ)))) :=
        (ENNReal.ofReal_sum_of_nonneg fun m _ => Real.rpow_nonneg (by positivity) _).symm
    _ ≤ ENNReal.ofReal ((5 : ℝ) ^ d) := by
        refine ENNReal.ofReal_le_ofReal ?_
        calc ∑ m ∈ M_N, (1 + ‖intVec d m‖) ^ (-(2 * (d : ℝ)))
            ≤ ∑ m ∈ M_N, ∏ i : Fin d, (1 + |(m i : ℝ)|) ^ (-2 : ℝ) :=
              Finset.sum_le_sum fun m _ => hpt m
          _ = (∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (1 + |(k : ℝ)|) ^ (-2 : ℝ)) ^ d :=
              sum_piFinset_prod_eq_pow d (Finset.Icc (-(N : ℤ)) (N : ℤ))
                (fun k => (1 + |(k : ℝ)|) ^ (-2 : ℝ))
          _ ≤ (5 : ℝ) ^ d := by
              refine pow_le_pow_left₀
                (Finset.sum_nonneg fun k _ => Real.rpow_nonneg (by positivity) _) ?_ d
              have h := sum_Icc_inv_one_add_abs_sq_le N
              have hnn : (0 : ℝ) ≤ 4 / ((N : ℝ) + 2) := by positivity
              linarith

private lemma tsum_holder_le {d : ℕ} {p : ℝ} (hp1 : 1 < p)
    (u v : (Fin d → ℤ) → ℝ≥0∞) :
    ∑' ν : Fin d → ℤ, u ν * v ν ≤
      (∑' ν : Fin d → ℤ, u ν ^ p) ^ (1 / p) *
        (∑' ν : Fin d → ℤ, v ν ^ (p / (p - 1))) ^ (1 / (p / (p - 1))) := by
  let q : ℝ := p / (p - 1)
  have hpq : p.HolderConjugate q := holderConjugate_div hp1
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := hpq.symm.pos
  have hu_meas : Measurable u := by
    intro s _
    rw [← Set.biUnion_of_singleton (u ⁻¹' s)]
    exact MeasurableSet.biUnion (Set.to_countable _) fun x _ => measurableSet_singleton x
  set A : ℝ≥0∞ := ∑' ν : Fin d → ℤ, u ν ^ p
  set B : ℝ≥0∞ := ∑' ν : Fin d → ℤ, v ν ^ q
  by_cases hA0 : A = 0
  · have hu0 : ∀ ν : Fin d → ℤ, u ν = 0 := by
      intro ν
      have hle : u ν ^ p ≤ A := ENNReal.le_tsum (f := fun ν => u ν ^ p) ν
      rw [hA0, nonpos_iff_eq_zero, ENNReal.rpow_eq_zero_iff] at hle
      rcases hle with ⟨h, _⟩ | ⟨_, hneg⟩
      · exact h
      · linarith
    simp [hu0]
  by_cases hB0 : B = 0
  · have hv0 : ∀ ν : Fin d → ℤ, v ν = 0 := by
      intro ν
      have hle : v ν ^ q ≤ B := ENNReal.le_tsum (f := fun ν => v ν ^ q) ν
      rw [hB0, nonpos_iff_eq_zero, ENNReal.rpow_eq_zero_iff] at hle
      rcases hle with ⟨h, _⟩ | ⟨_, hneg⟩
      · exact h
      · linarith
    simp [hv0]
  by_cases hAtop : A = ⊤
  · have hB_pos : B ^ (1 / q) ≠ 0 := by
      intro h
      rw [ENNReal.rpow_eq_zero_iff] at h
      rcases h with ⟨h0, _⟩ | ⟨_, hneg⟩
      · exact hB0 h0
      · have : 0 < 1 / q := by positivity
        linarith
    rw [hAtop, ENNReal.top_rpow_of_pos (by positivity), ENNReal.top_mul hB_pos]
    exact le_top
  by_cases hBtop : B = ⊤
  · have hA_pos : A ^ (1 / p) ≠ 0 := by
      intro h
      rw [ENNReal.rpow_eq_zero_iff] at h
      rcases h with ⟨h0, _⟩ | ⟨_, hneg⟩
      · exact hA0 h0
      · have : 0 < 1 / p := by positivity
        linarith
    rw [hBtop, ENNReal.top_rpow_of_pos (by positivity), ENNReal.mul_top hA_pos]
    exact le_top
  have h1 := ENNReal.lintegral_mul_le_Lp_mul_Lq_of_ne_zero_of_ne_top (μ := Measure.count) hpq
    hu_meas.aemeasurable
    (by rwa [lintegral_count]) (by rwa [lintegral_count])
    (by rwa [lintegral_count]) (by rwa [lintegral_count])
  simp_rw [Pi.mul_apply] at h1
  rw [lintegral_count, lintegral_count, lintegral_count] at h1
  exact h1

private lemma discrete_young_tsum_le {d : ℕ} {p : ℝ} (hp1 : 1 < p)
    (a b : (Fin d → ℤ) → ℝ≥0∞) :
    (∑' m : Fin d → ℤ, (∑' ν : Fin d → ℤ, a (m - ν) * b ν) ^ p) ^ (1 / p) ≤
      (∑' k : Fin d → ℤ, a k) * (∑' ν : Fin d → ℤ, b ν ^ p) ^ (1 / p) := by
  have hp0 : 0 < p := by linarith
  let q : ℝ := p / (p - 1)
  have hpq : p.HolderConjugate q := holderConjugate_div hp1
  have hq0 : 0 < q := hpq.symm.pos
  have h1p1q : 1 / p + 1 / q = 1 := by
    dsimp only [q]
    have h1 : p - 1 ≠ 0 := by linarith
    have h2 : p ≠ 0 := by linarith
    field_simp
    ring
  have hpq_add : p / q + 1 = p := by
    dsimp only [q]
    have h1 : p - 1 ≠ 0 := by linarith
    have h2 : p ≠ 0 := by linarith
    field_simp
    ring
  set A : ℝ≥0∞ := ∑' k : Fin d → ℤ, a k
  set B : ℝ≥0∞ := (∑' ν : Fin d → ℤ, b ν ^ p) ^ (1 / p)
  by_cases hA0 : A = 0
  · have ha0 : ∀ k, a k = 0 := fun k => by
      have hle : a k ≤ A := ENNReal.le_tsum (f := a) k
      rwa [hA0, nonpos_iff_eq_zero] at hle
    simp [ha0, ENNReal.zero_rpow_of_pos hp0, ENNReal.zero_rpow_of_pos (inv_pos.mpr hp0)]
  by_cases hB0 : B = 0
  · have hBp0 : ∑' ν : Fin d → ℤ, b ν ^ p = 0 := by
      have h1 : B ^ p = 0 := by rw [hB0, ENNReal.zero_rpow_of_pos hp0]
      dsimp only [B] at h1
      rwa [one_div, ENNReal.rpow_inv_rpow hp0.ne'] at h1
    have hb0 : ∀ ν, b ν = 0 := fun ν => by
      have hle : b ν ^ p ≤ ∑' ν : Fin d → ℤ, b ν ^ p := ENNReal.le_tsum (f := fun ν => b ν ^ p) ν
      rw [hBp0, nonpos_iff_eq_zero, ENNReal.rpow_eq_zero_iff] at hle
      rcases hle with ⟨h, _⟩ | ⟨_, hneg⟩
      · exact h
      · linarith
    simp [hb0, ENNReal.zero_rpow_of_pos hp0, ENNReal.zero_rpow_of_pos (inv_pos.mpr hp0)]
  by_cases hAtop : A = ⊤
  · rw [hAtop, ENNReal.top_mul hB0]
    exact le_top
  by_cases hBtop : B = ⊤
  · rw [hBtop, ENNReal.mul_top hA0]
    exact le_top
  have hshift_a : ∀ m : Fin d → ℤ, ∑' ν : Fin d → ℤ, a (m - ν) = A := fun m =>
    (Equiv.subLeft m).tsum_eq a
  have hpt : ∀ m : Fin d → ℤ,
      (∑' ν : Fin d → ℤ, a (m - ν) * b ν) ^ p ≤
        A ^ (p / q) * ∑' ν : Fin d → ℤ, a (m - ν) * b ν ^ p := by
    intro m
    let u : (Fin d → ℤ) → ℝ≥0∞ := fun ν => a (m - ν) ^ (1 / p) * b ν
    let v : (Fin d → ℤ) → ℝ≥0∞ := fun ν => a (m - ν) ^ (1 / q)
    have hsplit : ∀ ν : Fin d → ℤ, a (m - ν) * b ν = u ν * v ν := by
      intro ν
      dsimp only [u, v]
      have ha_ne_top : a (m - ν) ≠ ⊤ := by
        intro htop
        have hle : a (m - ν) ≤ A := ENNReal.le_tsum (f := a) (m - ν)
        rw [htop, top_le_iff] at hle
        exact hAtop hle
      have hmul : a (m - ν) ^ (1 / p) * a (m - ν) ^ (1 / q) = a (m - ν) := by
        by_cases ha0' : a (m - ν) = 0
        · rw [ha0', ENNReal.zero_rpow_of_pos (by positivity), zero_mul]
        · rw [← ENNReal.rpow_add (1 / p) (1 / q) ha0' ha_ne_top, h1p1q, ENNReal.rpow_one]
      calc a (m - ν) * b ν
          = (a (m - ν) ^ (1 / p) * a (m - ν) ^ (1 / q)) * b ν := by rw [hmul]
        _ = a (m - ν) ^ (1 / p) * b ν * a (m - ν) ^ (1 / q) := by ring
    have hup : ∀ ν, u ν ^ p = a (m - ν) * b ν ^ p := fun ν => by
      dsimp only [u]
      rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, one_div, ENNReal.rpow_inv_rpow hp0.ne']
    have hvq : ∀ ν, v ν ^ q = a (m - ν) := fun ν => by
      dsimp only [v]
      rw [one_div, ENNReal.rpow_inv_rpow hq0.ne']
    have hhold : ∑' ν : Fin d → ℤ, u ν * v ν ≤
        (∑' ν : Fin d → ℤ, u ν ^ p) ^ (1 / p) * (∑' ν : Fin d → ℤ, v ν ^ q) ^ (1 / q) :=
      tsum_holder_le hp1 u v
    simp_rw [← hsplit, hup, hvq] at hhold
    rw [hshift_a m] at hhold
    have hpow := ENNReal.rpow_le_rpow hhold hp0.le
    have hqp : q⁻¹ * p = p / q := by ring
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, one_div, one_div, ENNReal.rpow_inv_rpow hp0.ne',
        ← ENNReal.rpow_mul, hqp, mul_comm] at hpow
    exact hpow
  have hsum : ∑' m : Fin d → ℤ, (∑' ν : Fin d → ℤ, a (m - ν) * b ν) ^ p ≤
      A ^ p * ∑' ν : Fin d → ℤ, b ν ^ p := by
    calc ∑' m : Fin d → ℤ, (∑' ν : Fin d → ℤ, a (m - ν) * b ν) ^ p
        ≤ ∑' m : Fin d → ℤ, A ^ (p / q) * ∑' ν : Fin d → ℤ, a (m - ν) * b ν ^ p :=
          ENNReal.tsum_le_tsum hpt
      _ = A ^ (p / q) * ∑' m : Fin d → ℤ, ∑' ν : Fin d → ℤ, a (m - ν) * b ν ^ p :=
          ENNReal.tsum_mul_left
      _ = A ^ (p / q) * ∑' ν : Fin d → ℤ, ∑' m : Fin d → ℤ, a (m - ν) * b ν ^ p := by
          rw [ENNReal.tsum_comm]
      _ = A ^ (p / q) * ∑' ν : Fin d → ℤ, A * b ν ^ p := by
          congr 1; refine tsum_congr fun ν => ?_
          rw [ENNReal.tsum_mul_right]
          congr 1
          exact (Equiv.subRight ν).tsum_eq a
      _ = (A ^ (p / q) * A) * ∑' ν : Fin d → ℤ, b ν ^ p := by
          rw [ENNReal.tsum_mul_left, mul_assoc]
      _ = A ^ p * ∑' ν : Fin d → ℤ, b ν ^ p := by
          congr 1
          calc A ^ (p / q) * A = A ^ (p / q) * A ^ (1 : ℝ) := by rw [ENNReal.rpow_one]
            _ = A ^ (p / q + 1) := (ENNReal.rpow_add (p / q) 1 hA0 hAtop).symm
            _ = A ^ p := by rw [hpq_add]
  calc (∑' m : Fin d → ℤ, (∑' ν : Fin d → ℤ, a (m - ν) * b ν) ^ p) ^ (1 / p)
      ≤ (A ^ p * ∑' ν : Fin d → ℤ, b ν ^ p) ^ (1 / p) := ENNReal.rpow_le_rpow hsum (by positivity)
    _ = A * B := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
        congr 1
        rw [one_div, ENNReal.rpow_rpow_inv hp0.ne']

private lemma norm_sub_intVec_le_of_unitCube {d : ℕ} {m : Fin d → ℤ} {x : Space d}
    (hx : x ∈ unitCube d m) : ‖x - intVec d m‖ ≤ Real.sqrt d := by
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt ?_
  calc ∑ i : Fin d, ‖(x - intVec d m) i‖ ^ 2
      ≤ ∑ _i : Fin d, (1 : ℝ) := by
        refine Finset.sum_le_sum fun i _ => ?_
        have hi := hx i
        rw [PiLp.sub_apply, intVec_apply, Real.norm_eq_abs, abs_of_nonneg (by linarith [hi.1])]
        nlinarith [hi.1, hi.2]
    _ = (d : ℝ) := by simp

private lemma lintegral_eq_tsum_unitCube {d : ℕ} (g : Space d → ℝ≥0∞) (μ₀ : Measure (Space d)) :
    ∫⁻ y : Space d, g y ∂μ₀ = ∑' ν : Fin d → ℤ, ∫⁻ y in unitCube d ν, g y ∂μ₀ := by
  conv_lhs => rw [← Measure.restrict_univ (μ := μ₀), ← iUnion_unitCube d]
  exact lintegral_iUnion (measurableSet_unitCube d) (unitCube_pairwiseDisjoint d) g

private lemma smooth_compact_invFourier_L1_bound {d : ℕ}
    {g : Space d → ℂ} (hg_smooth : ContDiff ℝ (∞ : WithTop ℕ∞) g)
    (hg_cpt : HasCompactSupport g) :
    ∃ C : ℝ, 0 < C ∧
      ∫⁻ x : Space d, ENNReal.ofReal ‖invFourierTransform g x‖ ≤ ENNReal.ofReal C := by
  obtain ⟨C₀, hC₀, hdec_raw⟩ := smooth_compact_invFourier_decay hg_smooth hg_cpt (2 * d)
  have hdec : ∀ w : Space d, ‖invFourierTransform g w‖ ≤ C₀ * (1 + ‖w‖) ^ (-(2 * (d : ℝ))) :=
    fun w => by simpa [Nat.cast_mul, Nat.cast_ofNat] using hdec_raw w
  obtain ⟨S, hS_pos, hS_le⟩ := tsum_intVec_decay_le d
  let K_d : ℝ := (1 + Real.sqrt d) ^ (2 * (d : ℝ))
  have hKd_pos : 0 < K_d := Real.rpow_pos_of_pos (by positivity) _
  refine ⟨C₀ * K_d * S, by positivity, ?_⟩
  rw [lintegral_eq_tsum_unitCube _ volume]
  have hcube : ∀ m : Fin d → ℤ,
      ∫⁻ x in unitCube d m, ENNReal.ofReal ‖invFourierTransform g x‖ ≤
        ENNReal.ofReal (C₀ * K_d) * ENNReal.ofReal ((1 + ‖intVec d m‖) ^ (-(2 * (d : ℝ)))) := by
    intro m
    calc ∫⁻ x in unitCube d m, ENNReal.ofReal ‖invFourierTransform g x‖
        ≤ ∫⁻ _ in unitCube d m,
            ENNReal.ofReal (C₀ * K_d) * ENNReal.ofReal ((1 + ‖intVec d m‖) ^ (-(2 * (d : ℝ)))) := by
          refine setLIntegral_mono_ae' (measurableSet_unitCube d m) ?_
          filter_upwards with x hx
          have hdist : 1 + ‖intVec d m‖ ≤ (1 + Real.sqrt d) * (1 + ‖x‖) := by
            have hn : ‖intVec d m - x‖ ≤ Real.sqrt d := by
              rw [norm_sub_rev]; exact norm_sub_intVec_le_of_unitCube hx
            have htri : ‖intVec d m‖ ≤ ‖intVec d m - x‖ + ‖x‖ := by
              have heq : intVec d m = (intVec d m - x) + x := by abel
              conv_lhs => rw [heq]
              exact norm_add_le _ _
            nlinarith [Real.sqrt_nonneg d, norm_nonneg x]
          have hpow := rpow_neg_two_d_le_of_le_mul (d := d)
            (by positivity) (by positivity) (by positivity) hdist
          rw [← ENNReal.ofReal_mul (mul_nonneg hC₀.le hKd_pos.le)]
          refine ENNReal.ofReal_le_ofReal ?_
          calc ‖invFourierTransform g x‖
              ≤ C₀ * (1 + ‖x‖) ^ (-(2 * (d : ℝ))) := hdec x
            _ ≤ C₀ * (K_d * (1 + ‖intVec d m‖) ^ (-(2 * (d : ℝ)))) :=
                mul_le_mul_of_nonneg_left hpow hC₀.le
            _ = (C₀ * K_d) * (1 + ‖intVec d m‖) ^ (-(2 * (d : ℝ))) := by ring
      _ = ENNReal.ofReal (C₀ * K_d) * ENNReal.ofReal ((1 + ‖intVec d m‖) ^ (-(2 * (d : ℝ)))) := by
          rw [lintegral_const, Measure.restrict_apply_univ, volume_unitCube m, mul_one]
  calc ∑' m : Fin d → ℤ, ∫⁻ x in unitCube d m, ENNReal.ofReal ‖invFourierTransform g x‖
      ≤ ∑' m : Fin d → ℤ,
          ENNReal.ofReal (C₀ * K_d) * ENNReal.ofReal ((1 + ‖intVec d m‖) ^ (-(2 * (d : ℝ)))) :=
        ENNReal.tsum_le_tsum hcube
    _ = ENNReal.ofReal (C₀ * K_d) *
          ∑' m : Fin d → ℤ, ENNReal.ofReal ((1 + ‖intVec d m‖) ^ (-(2 * (d : ℝ)))) :=
        ENNReal.tsum_mul_left
    _ ≤ ENNReal.ofReal (C₀ * K_d) * ENNReal.ofReal S := mul_le_mul' le_rfl hS_le
    _ = ENNReal.ofReal (C₀ * K_d * S) := (ENNReal.ofReal_mul (mul_nonneg hC₀.le hKd_pos.le)).symm

private lemma smooth_compact_invFourier_integrable {d : ℕ}
    {g : Space d → ℂ} (hg_smooth : ContDiff ℝ (∞ : WithTop ℕ∞) g)
    (hg_cpt : HasCompactSupport g) :
    Integrable (invFourierTransform g) volume := by
  obtain ⟨hcont, _⟩ := invFourierTransform_continuous_and_bound hg_smooth.continuous hg_cpt
  obtain ⟨C, _, hL1⟩ := smooth_compact_invFourier_L1_bound hg_smooth hg_cpt
  refine ⟨hcont.aestronglyMeasurable, ?_⟩
  change ∫⁻ x : Space d, ‖invFourierTransform g x‖ₑ < ⊤
  have heq : (fun x : Space d => ‖invFourierTransform g x‖ₑ) =
      fun x => ENNReal.ofReal ‖invFourierTransform g x‖ := by
    funext x; exact (ofReal_norm_eq_enorm' _).symm
  rw [heq]
  exact lt_of_le_of_lt hL1 ENNReal.ofReal_lt_top

private lemma decay_conv_measure_Lp_bound (d : ℕ) {p : ℝ} (hp1 : 1 < p) :
    ∃ C_d : ℝ, 0 < C_d ∧
      ∀ (F : Space d → ℂ), StronglyMeasurable F →
        ∀ (C_F : ℝ), 0 ≤ C_F →
          (∀ w : Space d, ‖F w‖ ≤ C_F * (1 + ‖w‖) ^ (-(2 * (d : ℝ)))) →
          ∀ (μ : LocallyFiniteComplexMeasure d),
            eLpNorm (convWithMeasure F μ) (ENNReal.ofReal p) volume ≤
              ENNReal.ofReal (C_d * C_F) * unitCellNorm p μ := by
  have hp0 : 0 < p := by linarith
  have hp0_e : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  have hp_top_e : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  obtain ⟨S, hS_pos, hS_le⟩ := tsum_intVec_decay_le d
  let K_d : ℝ := (1 + 2 * Real.sqrt d) ^ (2 * (d : ℝ))
  have hKd_pos : 0 < K_d := Real.rpow_pos_of_pos (by positivity) _
  refine ⟨K_d * S, mul_pos hKd_pos hS_pos, ?_⟩
  intro F hF_sm C_F hCF_nn hF_decay μ
  haveI : IsFiniteMeasureOnCompacts μ.variation := μ.isFiniteOnCompacts
  have hconv_sm : StronglyMeasurable (convWithMeasure F μ) :=
    ((hF_sm.comp_measurable (continuous_fst.sub continuous_snd).measurable).mul
      (μ.measurable_density.stronglyMeasurable.comp_measurable measurable_snd)).integral_prod_right'
  let a : (Fin d → ℤ) → ℝ≥0∞ := fun k => ENNReal.ofReal ((1 + ‖intVec d k‖) ^ (-(2 * (d : ℝ))))
  let b : (Fin d → ℤ) → ℝ≥0∞ := fun ν => μ.variation (unitCube d ν)
  have hpt_x : ∀ m : Fin d → ℤ, ∀ x ∈ unitCube d m,
      ‖convWithMeasure F μ x‖ₑ ≤ ENNReal.ofReal (C_F * K_d) * ∑' ν : Fin d → ℤ, a (m - ν) * b ν := by
    intro m x hx
    calc ‖convWithMeasure F μ x‖ₑ
        ≤ ∫⁻ y : Space d, ‖F (x - y) * μ.density y‖ₑ ∂μ.variation :=
          enorm_integral_le_lintegral_enorm' _
      _ = ∫⁻ y : Space d, ‖F (x - y)‖ₑ ∂μ.variation := by
          refine lintegral_congr fun y => ?_
          rw [← ofReal_norm_eq_enorm', norm_mul, μ.norm_density y, mul_one, ofReal_norm_eq_enorm']
      _ = ∑' ν : Fin d → ℤ, ∫⁻ y in unitCube d ν, ‖F (x - y)‖ₑ ∂μ.variation :=
          lintegral_eq_tsum_unitCube _ _
      _ ≤ ∑' ν : Fin d → ℤ, ENNReal.ofReal (C_F * K_d) * (a (m - ν) * b ν) := by
          refine ENNReal.tsum_le_tsum fun ν => ?_
          calc ∫⁻ y in unitCube d ν, ‖F (x - y)‖ₑ ∂μ.variation
              ≤ ∫⁻ _ in unitCube d ν, ENNReal.ofReal (C_F * K_d) * a (m - ν) ∂μ.variation := by
                refine setLIntegral_mono_ae' (measurableSet_unitCube d ν) ?_
                filter_upwards with y hy
                rw [← ofReal_norm_eq_enorm']
                have htri : intVec d (m - ν) = (intVec d m - x) + (x - y) + (y - intVec d ν) := by
                  have h1 : intVec d (m - ν) = intVec d m - intVec d ν := by
                    ext i; simp [intVec_apply]
                  rw [h1]; abel
                have hdist : 1 + ‖intVec d (m - ν)‖ ≤ (1 + 2 * Real.sqrt d) * (1 + ‖x - y‖) := by
                  have hn1 : ‖intVec d m - x‖ ≤ Real.sqrt d := by
                    rw [norm_sub_rev]; exact norm_sub_intVec_le_of_unitCube hx
                  have hn2 : ‖y - intVec d ν‖ ≤ Real.sqrt d := norm_sub_intVec_le_of_unitCube hy
                  have hnorm : ‖intVec d (m - ν)‖ ≤ 2 * Real.sqrt d + ‖x - y‖ := by
                    calc ‖intVec d (m - ν)‖
                        = ‖(intVec d m - x) + (x - y) + (y - intVec d ν)‖ := by rw [htri]
                      _ ≤ ‖(intVec d m - x) + (x - y)‖ + ‖y - intVec d ν‖ := norm_add_le _ _
                      _ ≤ (‖intVec d m - x‖ + ‖x - y‖) + ‖y - intVec d ν‖ :=
                          add_le_add (norm_add_le _ _) le_rfl
                      _ ≤ 2 * Real.sqrt d + ‖x - y‖ := by linarith
                  nlinarith [Real.sqrt_nonneg d, norm_nonneg (x - y)]
                have hdec := rpow_neg_two_d_le_of_le_mul (d := d)
                  (by positivity) (by positivity) (by positivity) hdist
                have hbound : ‖F (x - y)‖ ≤ (C_F * K_d) * (1 + ‖intVec d (m - ν)‖) ^ (-(2 * (d : ℝ))) := by
                  calc ‖F (x - y)‖
                      ≤ C_F * (1 + ‖x - y‖) ^ (-(2 * (d : ℝ))) := hF_decay (x - y)
                    _ ≤ C_F * (K_d * (1 + ‖intVec d (m - ν)‖) ^ (-(2 * (d : ℝ)))) :=
                        mul_le_mul_of_nonneg_left hdec hCF_nn
                    _ = (C_F * K_d) * (1 + ‖intVec d (m - ν)‖) ^ (-(2 * (d : ℝ))) := by ring
                rw [← ENNReal.ofReal_mul (mul_nonneg hCF_nn hKd_pos.le)]
                exact ENNReal.ofReal_le_ofReal hbound
            _ = ENNReal.ofReal (C_F * K_d) * (a (m - ν) * b ν) := by
                rw [lintegral_const, Measure.restrict_apply_univ, mul_assoc]
      _ = ENNReal.ofReal (C_F * K_d) * ∑' ν : Fin d → ℤ, a (m - ν) * b ν := ENNReal.tsum_mul_left
  have hlint : ∫⁻ x : Space d, ‖convWithMeasure F μ x‖ₑ ^ p ≤
      (ENNReal.ofReal (C_F * K_d)) ^ p *
        ∑' m : Fin d → ℤ, (∑' ν : Fin d → ℤ, a (m - ν) * b ν) ^ p := by
    rw [lintegral_eq_tsum_unitCube _ volume, ← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun m => ?_
    calc ∫⁻ x in unitCube d m, ‖convWithMeasure F μ x‖ₑ ^ p
        ≤ ∫⁻ _ in unitCube d m,
            (ENNReal.ofReal (C_F * K_d)) ^ p * (∑' ν : Fin d → ℤ, a (m - ν) * b ν) ^ p := by
          refine setLIntegral_mono_ae' (measurableSet_unitCube d m) ?_
          filter_upwards with x hx
          rw [← ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
          exact ENNReal.rpow_le_rpow (hpt_x m x hx) hp0.le
      _ = (ENNReal.ofReal (C_F * K_d)) ^ p * (∑' ν : Fin d → ℤ, a (m - ν) * b ν) ^ p := by
          rw [lintegral_const, Measure.restrict_apply_univ, volume_unitCube m, mul_one]
  rw [eLpNorm_eq_eLpNorm' hp0_e hp_top_e hconv_sm.aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le]
  calc (∫⁻ x : Space d, ‖convWithMeasure F μ x‖ₑ ^ p) ^ (1 / p)
      ≤ ((ENNReal.ofReal (C_F * K_d)) ^ p *
          ∑' m : Fin d → ℤ, (∑' ν : Fin d → ℤ, a (m - ν) * b ν) ^ p) ^ (1 / p) :=
        ENNReal.rpow_le_rpow hlint (by positivity)
    _ = ENNReal.ofReal (C_F * K_d) *
          (∑' m : Fin d → ℤ, (∑' ν : Fin d → ℤ, a (m - ν) * b ν) ^ p) ^ (1 / p) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), one_div, ENNReal.rpow_rpow_inv hp0.ne']
    _ ≤ ENNReal.ofReal (C_F * K_d) *
          ((∑' k : Fin d → ℤ, a k) * (∑' ν : Fin d → ℤ, b ν ^ p) ^ (1 / p)) :=
        mul_le_mul' le_rfl (discrete_young_tsum_le hp1 a b)
    _ ≤ ENNReal.ofReal (C_F * K_d) * (ENNReal.ofReal S * unitCellNorm p μ) :=
        mul_le_mul' le_rfl (mul_le_mul' hS_le le_rfl)
    _ = ENNReal.ofReal ((K_d * S) * C_F) * unitCellNorm p μ := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (mul_nonneg hCF_nn hKd_pos.le)]
        congr 2; ring

private lemma inner_kernel_conv_measure_bound {d : ℕ} (hd : 3 ≤ d) {p : ℝ} (hp1 : 1 < p)
    {χ : ℝ → ℂ} (hχ_smooth : ContDiff ℝ (∞ : WithTop ℕ∞) χ)
    (hχ_cpt : HasCompactSupport χ) (hχ_supp : tsupport χ ⊆ Ioi (0 : ℝ)) :
    ∃ C_in : ℝ, 0 < C_in ∧
      ∀ (K : Space d → ℂ),
        AEStronglyMeasurable K volume →
        eLpNorm K (ENNReal.ofReal p) volume < ⊤ →
        ∀ (μ : LocallyFiniteComplexMeasure d),
          unitCellNorm p μ < ⊤ →
          eLpNorm
            (convWithMeasure
              (fun x : Space d =>
                ∫ z : Space d,
                  invFourierTransform (fun ξ : Space d => χ ‖ξ‖) (x - z) *
                    (if ‖z‖ < 1 then K z else 0)) μ)
            (ENNReal.ofReal p) volume ≤
            ENNReal.ofReal C_in * eLpNorm K (ENNReal.ofReal p) volume * unitCellNorm p μ := by
  classical
  have hp0 : 0 < p := by linarith
  have hp0_e : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  have hp_top_e : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  obtain ⟨hKχ_cont, _⟩ := invFourierTransform_radial_continuous_and_bound hχ_smooth hχ_cpt hχ_supp
  obtain ⟨C_χ, hCχ_pos, hχ_dec_raw⟩ :=
    invFourierTransform_radial_decay (d := d) hχ_smooth hχ_cpt hχ_supp (2 * d)
  have hχ_dec : ∀ w : Space d,
      ‖invFourierTransform (fun ξ : Space d => χ ‖ξ‖) w‖ ≤ C_χ * (1 + ‖w‖) ^ (-(2 * (d : ℝ))) :=
    fun w => by simpa [Nat.cast_mul, Nat.cast_ofNat] using hχ_dec_raw w
  obtain ⟨C_d, hCd_pos, hDecay⟩ := decay_conv_measure_Lp_bound d hp1
  let Q : Finset (Fin d → ℤ) := Fintype.piFinset fun _ : Fin d => Finset.Icc (-1 : ℤ) 0
  let B_box : Set (Space d) := ⋃ m ∈ Q, unitCube d m
  have h0Q : (0 : Fin d → ℤ) ∈ Q := by
    simp only [Q, Fintype.mem_piFinset, Pi.zero_apply, Finset.mem_Icc]
    intro _; omega
  have hQ_ge1 : (1 : ℝ) ≤ (Q.card : ℝ) := by
    exact_mod_cast Finset.one_le_card.mpr ⟨0, h0Q⟩
  have hQ_pos : (0 : ℝ) < (Q.card : ℝ) := by linarith
  have hvol_Bbox : volume B_box = ENNReal.ofReal (Q.card : ℝ) := by
    calc volume B_box
        = ∫⁻ _ in B_box, (1 : ℝ≥0∞) := by rw [lintegral_const, Measure.restrict_apply_univ, one_mul]
      _ = ∑ m ∈ Q, ∫⁻ _ in unitCube d m, (1 : ℝ≥0∞) :=
          setLIntegral_biUnion_finset_eq Q (unitCube_pairwiseDisjoint d)
            (fun m _ => measurableSet_unitCube d m) measurable_const
      _ = ∑ _m ∈ Q, (1 : ℝ≥0∞) :=
          Finset.sum_congr rfl fun m _ => by
            rw [lintegral_const, Measure.restrict_apply_univ, one_mul, volume_unitCube m]
      _ = (Q.card : ℝ≥0∞) := by simp
      _ = ENNReal.ofReal (Q.card : ℝ) := (ENNReal.ofReal_natCast Q.card).symm
  have hB_sub : {z : Space d | ‖z‖ < 1} ⊆ B_box := by
    intro z hz
    simp only [B_box, Set.mem_iUnion, exists_prop]
    refine ⟨fun i : Fin d => ⌊z i⌋, ?_, fun i => ⟨Int.floor_le (z i), Int.lt_floor_add_one (z i)⟩⟩
    simp only [Q, Fintype.mem_piFinset, Finset.mem_Icc]
    intro i
    have hcoord : |z i| < 1 := by
      rw [← Real.norm_eq_abs]
      exact lt_of_le_of_lt (PiLp.norm_apply_le z i) hz
    have habs := abs_lt.mp hcoord
    have h1 : (⌊z i⌋ : ℝ) < 1 := lt_of_le_of_lt (Int.floor_le (z i)) habs.2
    have h2 : (-1 : ℝ) < (⌊z i⌋ : ℝ) + 1 := lt_trans habs.1 (Int.lt_floor_add_one (z i))
    have h1' : ⌊z i⌋ < 1 := by exact_mod_cast h1
    have h2' : (-1 : ℤ) < ⌊z i⌋ + 1 := by exact_mod_cast h2
    omega
  let C_2 : ℝ := (2 : ℝ) ^ (2 * (d : ℝ))
  have hC2_pos : 0 < C_2 := Real.rpow_pos_of_pos two_pos _
  refine ⟨C_d * (C_χ * C_2 * (Q.card : ℝ)), by positivity, ?_⟩
  intro K hK_meas hK_Lp μ _
  let K₀ : Space d → ℂ := hK_meas.mk K
  have hK₀_sm : StronglyMeasurable K₀ := hK_meas.stronglyMeasurable_mk
  have hK₀_ae : K =ᵐ[volume] K₀ := hK_meas.ae_eq_mk
  let S_in : Set (Space d) := {z : Space d | ‖z‖ < 1}
  have hSin_meas : MeasurableSet S_in := measurableSet_Iio.preimage continuous_norm.measurable
  let F_in : Space d → ℂ := fun x =>
    ∫ z : Space d,
      invFourierTransform (fun ξ : Space d => χ ‖ξ‖) (x - z) * (if ‖z‖ < 1 then K z else 0)
  have hFin_eq : F_in = fun x : Space d =>
      ∫ z : Space d,
        invFourierTransform (fun ξ : Space d => χ ‖ξ‖) (x - z) * S_in.indicator K₀ z := by
    funext x
    refine integral_congr_ae ?_
    filter_upwards [hK₀_ae] with z hz
    by_cases hlt : ‖z‖ < 1
    · simp [S_in, Set.indicator_apply, hlt, hz]
    · simp [S_in, Set.indicator_apply, hlt]
  have hFin_sm : StronglyMeasurable F_in := by
    rw [hFin_eq]
    exact ((hKχ_cont.comp (continuous_fst.sub continuous_snd)).stronglyMeasurable.mul
      ((hK₀_sm.indicator hSin_meas).comp_measurable measurable_snd)).integral_prod_right'
  have hK₀_enorm : Measurable (fun z : Space d => ‖K₀ z‖ₑ) := by
    have heq : (fun z : Space d => ‖K₀ z‖ₑ) = fun z => ENNReal.ofReal ‖K₀ z‖ := by
      funext z; exact (ofReal_norm_eq_enorm' _).symm
    rw [heq]
    exact ENNReal.continuous_ofReal.measurable.comp (continuous_norm.measurable.comp hK₀_sm.measurable)
  have hK_L1_ball :
      ∫⁻ z in S_in, ‖K₀ z‖ₑ ≤ ENNReal.ofReal (Q.card : ℝ) * eLpNorm K (ENNReal.ofReal p) volume := by
    let μ_box : Measure (Space d) := (ENNReal.ofReal (Q.card : ℝ))⁻¹ • volume.restrict B_box
    have hμ_le1 : μ_box Set.univ ≤ 1 := by
      rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ, hvol_Bbox,
          ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hQ_pos).ne' ENNReal.ofReal_ne_top]
    have hj := lintegral_rpow_le_of_measure_le_one hμ_le1 hp1 hK₀_enorm.aemeasurable
    simp only [μ_box, lintegral_smul_measure, smul_eq_mul] at hj
    have hj_rpow := ENNReal.rpow_le_rpow hj (by positivity : (0 : ℝ) ≤ 1 / p)
    rw [one_div, ENNReal.rpow_rpow_inv hp0.ne',
        ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.mpr hp0.le)] at hj_rpow
    have hinv_le1 : (ENNReal.ofReal (Q.card : ℝ))⁻¹ ^ p⁻¹ ≤ 1 := by
      have h1 : (ENNReal.ofReal (Q.card : ℝ))⁻¹ ≤ 1 := by
        rw [ENNReal.inv_le_one, ← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal hQ_ge1
      calc (ENNReal.ofReal (Q.card : ℝ))⁻¹ ^ p⁻¹
          ≤ (1 : ℝ≥0∞) ^ p⁻¹ := ENNReal.rpow_le_rpow h1 (inv_nonneg.mpr hp0.le)
        _ = 1 := ENNReal.one_rpow _
    have hBbox_le : ∫⁻ z in B_box, ‖K₀ z‖ₑ ≤
        ENNReal.ofReal (Q.card : ℝ) * (∫⁻ z : Space d, ‖K₀ z‖ₑ ^ p) ^ p⁻¹ := by
      have hmul := mul_le_mul' (le_refl (ENNReal.ofReal (Q.card : ℝ))) hj_rpow
      rw [← mul_assoc,
          ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hQ_pos).ne' ENNReal.ofReal_ne_top,
          one_mul] at hmul
      refine le_trans hmul (mul_le_mul' le_rfl ?_)
      calc (ENNReal.ofReal (Q.card : ℝ))⁻¹ ^ p⁻¹ * (∫⁻ z in B_box, ‖K₀ z‖ₑ ^ p) ^ p⁻¹
          ≤ 1 * (∫⁻ z : Space d, ‖K₀ z‖ₑ ^ p) ^ p⁻¹ :=
            mul_le_mul' hinv_le1 (ENNReal.rpow_le_rpow (setLIntegral_le_lintegral B_box _)
              (inv_nonneg.mpr hp0.le))
        _ = (∫⁻ z : Space d, ‖K₀ z‖ₑ ^ p) ^ p⁻¹ := one_mul _
    have hLp_eq : (∫⁻ z : Space d, ‖K₀ z‖ₑ ^ p) ^ p⁻¹ = eLpNorm K (ENNReal.ofReal p) volume := by
      rw [eLpNorm_congr_ae hK₀_ae, eLpNorm_eq_eLpNorm' hp0_e hp_top_e hK₀_sm.aestronglyMeasurable,
          ENNReal.toReal_ofReal hp0.le]
      simp only [eLpNorm', one_div]
    rw [hLp_eq] at hBbox_le
    exact le_trans (lintegral_mono_set hB_sub) hBbox_le
  let M_K : ℝ := (eLpNorm K (ENNReal.ofReal p) volume).toReal
  have hMK_nn : 0 ≤ M_K := ENNReal.toReal_nonneg
  have hMK_eq : eLpNorm K (ENNReal.ofReal p) volume = ENNReal.ofReal M_K :=
    (ENNReal.ofReal_toReal hK_Lp.ne).symm
  have hFin_decay : ∀ w : Space d,
      ‖F_in w‖ ≤ (C_χ * C_2 * (Q.card : ℝ) * M_K) * (1 + ‖w‖) ^ (-(2 * (d : ℝ))) := by
    intro w
    have hpt_e : ‖F_in w‖ₑ ≤
        ENNReal.ofReal ((C_χ * C_2 * (Q.card : ℝ) * M_K) * (1 + ‖w‖) ^ (-(2 * (d : ℝ)))) := by
      rw [hFin_eq]
      calc ‖∫ z : Space d,
              invFourierTransform (fun ξ : Space d => χ ‖ξ‖) (w - z) * S_in.indicator K₀ z‖ₑ
          ≤ ∫⁻ z : Space d,
              ‖invFourierTransform (fun ξ : Space d => χ ‖ξ‖) (w - z) * S_in.indicator K₀ z‖ₑ :=
            enorm_integral_le_lintegral_enorm' _
        _ = ∫⁻ z in S_in,
              ‖invFourierTransform (fun ξ : Space d => χ ‖ξ‖) (w - z)‖ₑ * ‖K₀ z‖ₑ := by
            rw [← lintegral_indicator hSin_meas]
            congr 1; funext z
            by_cases hz : z ∈ S_in
            · simp only [Set.indicator_apply, if_pos hz]
              rw [← ofReal_norm_eq_enorm', norm_mul, ENNReal.ofReal_mul (norm_nonneg _),
                  ofReal_norm_eq_enorm', ofReal_norm_eq_enorm']
            · simp [Set.indicator_apply, hz]
        _ ≤ ∫⁻ z in S_in,
              ENNReal.ofReal (C_χ * C_2 * (1 + ‖w‖) ^ (-(2 * (d : ℝ)))) * ‖K₀ z‖ₑ := by
            refine setLIntegral_mono_ae' hSin_meas ?_
            filter_upwards with z hz
            refine mul_le_mul' ?_ le_rfl
            rw [← ofReal_norm_eq_enorm']
            have hdist : 1 + ‖w‖ ≤ 2 * (1 + ‖w - z‖) := by
              have htri : ‖w‖ ≤ ‖w - z‖ + ‖z‖ := by
                simpa [sub_add_cancel] using norm_add_le (w - z) z
              have hz1 : ‖z‖ < 1 := hz
              linarith [norm_nonneg (w - z)]
            have hdec := rpow_neg_two_d_le_of_le_mul (d := d)
              (by positivity) (by positivity) two_pos hdist
            refine ENNReal.ofReal_le_ofReal ?_
            calc ‖invFourierTransform (fun ξ : Space d => χ ‖ξ‖) (w - z)‖
                ≤ C_χ * (1 + ‖w - z‖) ^ (-(2 * (d : ℝ))) := hχ_dec (w - z)
              _ ≤ C_χ * (C_2 * (1 + ‖w‖) ^ (-(2 * (d : ℝ)))) :=
                  mul_le_mul_of_nonneg_left hdec hCχ_pos.le
              _ = C_χ * C_2 * (1 + ‖w‖) ^ (-(2 * (d : ℝ))) := by ring
        _ = ENNReal.ofReal (C_χ * C_2 * (1 + ‖w‖) ^ (-(2 * (d : ℝ)))) * ∫⁻ z in S_in, ‖K₀ z‖ₑ :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ ≤ ENNReal.ofReal (C_χ * C_2 * (1 + ‖w‖) ^ (-(2 * (d : ℝ)))) *
              (ENNReal.ofReal (Q.card : ℝ) * ENNReal.ofReal M_K) := by
            rw [← hMK_eq]
            exact mul_le_mul' le_rfl hK_L1_ball
        _ = ENNReal.ofReal ((C_χ * C_2 * (Q.card : ℝ) * M_K) * (1 + ‖w‖) ^ (-(2 * (d : ℝ)))) := by
            rw [← ENNReal.ofReal_mul hQ_pos.le,
                ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hCχ_pos.le hC2_pos.le)
                  (Real.rpow_nonneg (by positivity) _))]
            congr 1; ring
    rw [← ofReal_norm_eq_enorm'] at hpt_e
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hpt_e
  have hres := hDecay F_in hFin_sm (C_χ * C_2 * (Q.card : ℝ) * M_K) (by positivity) hFin_decay μ
  refine le_trans hres (le_of_eq ?_)
  rw [hMK_eq, ← ENNReal.ofReal_mul (by positivity : 0 ≤ C_d * (C_χ * C_2 * (Q.card : ℝ)))]
  congr 2; ring

private lemma polar_lintegral_eq {d : ℕ} (hd : 3 ≤ d) {g : Space d → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ z : Space d, g z =
      ∫⁻ u : Metric.sphere (0 : Space d) 1,
        (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (d - 1)) * g (r • (u : Space d)))
          ∂(volume : Measure (Space d)).toSphere := by
  haveI : Nontrivial (Space d) :=
    ⟨⟨EuclideanSpace.single (⟨0, by omega⟩ : Fin d) (1 : ℝ), 0, fun h => by
      have h1 := congrArg (fun v : Space d => v ⟨0, by omega⟩) h; simp at h1⟩⟩
  have hdim : Module.finrank ℝ (Space d) = d := by simp [Space]
  have h1 : ∫⁻ z : Space d, g z =
      ∫⁻ z : ({(0 : Space d)}ᶜ : Set (Space d)), g z.1
        ∂((volume : Measure (Space d)).comap Subtype.val) := by
    rw [lintegral_subtype_comap (measurableSet_singleton _).compl g, restrict_compl_singleton]
  have hmp : MeasurePreserving (homeomorphUnitSphereProd (Space d))
      ((volume : Measure (Space d)).comap Subtype.val)
      ((volume : Measure (Space d)).toSphere.prod (Measure.volumeIoiPow (d - 1))) := by
    simpa [hdim] using (volume : Measure (Space d)).measurePreserving_homeomorphUnitSphereProd
  let F : Metric.sphere (0 : Space d) 1 × Ioi (0 : ℝ) → ℝ≥0∞ := fun q => g (q.2.1 • q.1.1)
  have hF_meas : Measurable F :=
    hg.comp ((continuous_subtypeVal.comp continuous_snd).smul
      (continuous_subtypeVal.comp continuous_fst)).measurable
  have h2 : ∫⁻ z : ({(0 : Space d)}ᶜ : Set (Space d)), g z.1
        ∂((volume : Measure (Space d)).comap Subtype.val) =
      ∫⁻ q : Metric.sphere (0 : Space d) 1 × Ioi (0 : ℝ), F q
        ∂((volume : Measure (Space d)).toSphere.prod (Measure.volumeIoiPow (d - 1))) := by
    have hcomp : (fun z : ({(0 : Space d)}ᶜ : Set (Space d)) => g z.1) =
        F ∘ homeomorphUnitSphereProd (Space d) := by
      funext z
      simp only [F, Function.comp, homeomorphUnitSphereProd_apply_fst_coe,
        homeomorphUnitSphereProd_apply_snd_coe, smul_inv_smul₀ (norm_ne_zero_iff.mpr z.2)]
    rw [hcomp]
    exact hmp.lintegral_comp_emb (Homeomorph.measurableEmbedding _) F
  rw [h1, h2, lintegral_prod _ hF_meas.aemeasurable]
  refine lintegral_congr fun u => ?_
  dsimp only [F]
  have hm1 : Measurable (fun r : Ioi (0 : ℝ) => ENNReal.ofReal (r.1 ^ (d - 1))) :=
    ENNReal.continuous_ofReal.measurable.comp (continuous_subtypeVal.pow (d - 1)).measurable
  have hm2 : Measurable (fun r : Ioi (0 : ℝ) => g (r.1 • (u : Space d))) :=
    hg.comp (continuous_subtypeVal.smul continuous_const).measurable
  rw [Measure.volumeIoiPow, lintegral_withDensity_eq_lintegral_mul _ hm1 hm2]
  exact lintegral_subtype_comap measurableSet_Ioi
    (fun r : ℝ => ENNReal.ofReal (r ^ (d - 1)) * g (r • (u : Space d)))

private lemma polar_integral_eq {d : ℕ} (hd : 3 ≤ d) {g : Space d → ℂ} (hg : Integrable g volume) :
    ∫ z : Space d, g z =
      ∫ r in Ioi (0 : ℝ), (r ^ (d - 1)) •
        (∫ u : Metric.sphere (0 : Space d) 1, g (r • (u : Space d))
          ∂(volume : Measure (Space d)).toSphere) := by
  haveI : Nontrivial (Space d) :=
    ⟨⟨EuclideanSpace.single (⟨0, by omega⟩ : Fin d) (1 : ℝ), 0, fun h => by
      have h1 := congrArg (fun v : Space d => v ⟨0, by omega⟩) h; simp at h1⟩⟩
  have hdim : Module.finrank ℝ (Space d) = d := by simp [Space]
  have h1 : ∫ z : Space d, g z =
      ∫ z : ({(0 : Space d)}ᶜ : Set (Space d)), g z.1
        ∂((volume : Measure (Space d)).comap Subtype.val) := by
    rw [integral_subtype_comap (measurableSet_singleton _).compl g, restrict_compl_singleton]
  have hmp : MeasurePreserving (homeomorphUnitSphereProd (Space d))
      ((volume : Measure (Space d)).comap Subtype.val)
      ((volume : Measure (Space d)).toSphere.prod (Measure.volumeIoiPow (d - 1))) := by
    simpa [hdim] using (volume : Measure (Space d)).measurePreserving_homeomorphUnitSphereProd
  let F : Metric.sphere (0 : Space d) 1 × Ioi (0 : ℝ) → ℂ := fun q => g (q.2.1 • q.1.1)
  have hcomp : (fun z : ({(0 : Space d)}ᶜ : Set (Space d)) => g z.1) =
      F ∘ homeomorphUnitSphereProd (Space d) := by
    funext z
    simp only [F, Function.comp, homeomorphUnitSphereProd_apply_fst_coe,
      homeomorphUnitSphereProd_apply_snd_coe, smul_inv_smul₀ (norm_ne_zero_iff.mpr z.2)]
  have hg_comap : Integrable (fun z : ({(0 : Space d)}ᶜ : Set (Space d)) => g z.1)
      ((volume : Measure (Space d)).comap Subtype.val) := by
    change Integrable (g ∘ Subtype.val) ((volume : Measure (Space d)).comap Subtype.val)
    rw [← integrableOn_iff_comap_subtypeVal (measurableSet_singleton _).compl]
    exact hg.integrableOn
  have hF_int : Integrable F
      ((volume : Measure (Space d)).toSphere.prod (Measure.volumeIoiPow (d - 1))) := by
    rw [hcomp] at hg_comap
    exact (hmp.integrable_comp_emb (Homeomorph.measurableEmbedding _)).mp hg_comap
  have h2 : ∫ z : ({(0 : Space d)}ᶜ : Set (Space d)), g z.1
        ∂((volume : Measure (Space d)).comap Subtype.val) =
      ∫ q : Metric.sphere (0 : Space d) 1 × Ioi (0 : ℝ), F q
        ∂((volume : Measure (Space d)).toSphere.prod (Measure.volumeIoiPow (d - 1))) := by
    rw [hcomp]
    exact hmp.integral_comp (Homeomorph.measurableEmbedding _) F
  rw [h1, h2, integral_prod_symm _ hF_int]
  simp only [Measure.volumeIoiPow, ENNReal.ofReal]
  rw [integral_withDensity_eq_integral_smul ((measurable_subtypeVal.pow_const (d - 1)).real_toNNReal),
      integral_subtype_comap measurableSet_Ioi
        (fun r : ℝ => Real.toNNReal (r ^ (d - 1)) •
          ∫ u : Metric.sphere (0 : Space d) 1, g (r • (u : Space d))
            ∂(volume : Measure (Space d)).toSphere)]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  rw [NNReal.smul_def, Real.coe_toNNReal _ (pow_nonneg hr.out.le _)]

private lemma eLpNorm_finset_sum_le_of_one_lt {d : ℕ} {ι : Type*} {p : ℝ} (hp1 : 1 < p)
    (s : Finset ι) (f : ι → Space d → ℂ)
    (hf : ∀ i ∈ s, AEStronglyMeasurable (f i) volume) :
    eLpNorm (fun x : Space d => ∑ i ∈ s, f i x) (ENNReal.ofReal p) volume ≤
      ∑ i ∈ s, eLpNorm (f i) (ENNReal.ofReal p) volume := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hfa : AEStronglyMeasurable (f a) volume := hf a (Finset.mem_insert_self a s)
    have hfs : AEStronglyMeasurable (fun x : Space d => ∑ i ∈ s, f i x) volume :=
      Finset.aestronglyMeasurable_fun_sum s fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hsum_eq : (fun x : Space d => ∑ i ∈ insert a s, f i x) =
        fun x => f a x + ∑ i ∈ s, f i x := by
      funext x; exact Finset.sum_insert ha
    rw [hsum_eq, Finset.sum_insert ha]
    exact (eLpNorm_add_le_of_one_lt hp1 hfa hfs).trans
      (add_le_add le_rfl (ih fun i hi => hf i (Finset.mem_insert_of_mem hi)))

private lemma radial_profile_of_ae_radial {d : ℕ} (hd : 3 ≤ d) {p : ℝ} (hp1 : 1 < p)
    {K : Space d → ℂ} (hK_meas : AEStronglyMeasurable K volume)
    (hK_rad : ∀ x₁ x₂ : Space d, ‖x₁‖ = ‖x₂‖ → K x₁ = K x₂) :
    ∃ k₀ : ℝ → ℂ,
      StronglyMeasurable k₀ ∧
      (K =ᵐ[volume] fun z : Space d => k₀ ‖z‖) ∧
      (∫⁻ r in Ici (1 : ℝ), ENNReal.ofReal (r ^ (d - 1)) * ‖k₀ r‖ₑ ^ p ≤
        ((volume : Measure (Space d)).toSphere Set.univ)⁻¹ *
          (eLpNorm K (ENNReal.ofReal p) volume) ^ p) := by
  haveI : Nontrivial (Space d) :=
    ⟨⟨EuclideanSpace.single (⟨0, by omega⟩ : Fin d) (1 : ℝ), 0, fun h => by
      have h1 := congrArg (fun v : Space d => v ⟨0, by omega⟩) h; simp at h1⟩⟩
  have hp0 : 0 < p := by linarith
  have hp0_e : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  have hp_top_e : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  let ω_sph : ℝ≥0∞ := (volume : Measure (Space d)).toSphere Set.univ
  have hω_pos : 0 < ω_sph := by
    rw [pos_iff_ne_zero]
    intro h0
    change (volume : Measure (Space d)).toSphere Set.univ = 0 at h0
    exact (Measure.toSphere_ne_zero (μ := (volume : Measure (Space d))))
      (Measure.measure_univ_eq_zero.mp h0)
  have hω_ne_top : ω_sph ≠ ⊤ := measure_ne_top _ _
  let K₀ : Space d → ℂ := hK_meas.mk K
  have hK₀_sm : StronglyMeasurable K₀ := hK_meas.stronglyMeasurable_mk
  have hK₀_ae : K =ᵐ[volume] K₀ := hK_meas.ae_eq_mk
  obtain ⟨u₀, hu₀⟩ : ∃ u₀ : Metric.sphere (0 : Space d) 1,
      ∀ᵐ r ∂((volume : Measure ℝ).restrict (Ioi (0 : ℝ))),
        K (r • (u₀ : Space d)) = K₀ (r • (u₀ : Space d)) := by
    have hnull : volume {z : Space d | K z ≠ K₀ z} = 0 := hK₀_ae
    obtain ⟨E, hE_sub, hE_meas, hE_vol⟩ := exists_measurable_superset_of_null hnull
    have hlint0 : ∫⁻ z : Space d, E.indicator (fun _ => (1 : ℝ≥0∞)) z = 0 := by
      rw [lintegral_indicator hE_meas, setLIntegral_const, one_mul, hE_vol]
    rw [polar_lintegral_eq hd (measurable_const.indicator hE_meas)] at hlint0
    have hmeas_inner : Measurable (fun u : Metric.sphere (0 : Space d) 1 =>
        ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (d - 1)) * E.indicator (fun _ => (1 : ℝ≥0∞)) (r • (u : Space d))) := by
      have hm2 : Measurable (fun p : Metric.sphere (0 : Space d) 1 × ℝ =>
          ENNReal.ofReal (p.2 ^ (d - 1)) * E.indicator (fun _ => (1 : ℝ≥0∞)) (p.2 • (p.1 : Space d))) :=
        (ENNReal.continuous_ofReal.measurable.comp (continuous_snd.pow (d - 1)).measurable).mul
          ((measurable_const.indicator hE_meas).comp
            (continuous_snd.smul (continuous_subtypeVal.comp continuous_fst)).measurable)
      exact hm2.lintegral_prod_right'
    have hae_u : ∀ᵐ (u : Metric.sphere (0 : Space d) 1) ∂(volume : Measure (Space d)).toSphere,
        ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (d - 1)) * E.indicator (fun _ => (1 : ℝ≥0∞)) (r • (u : Space d)) = 0 :=
      (lintegral_eq_zero_iff hmeas_inner).mp hlint0
    haveI : Filter.NeBot (ae (volume : Measure (Space d)).toSphere) :=
      ae_neBot.mpr (Measure.toSphere_ne_zero (μ := (volume : Measure (Space d))))
    obtain ⟨u₀, hu₀_zero⟩ := hae_u.exists
    refine ⟨u₀, ?_⟩
    have hm_r : Measurable (fun r : ℝ =>
        ENNReal.ofReal (r ^ (d - 1)) * E.indicator (fun _ => (1 : ℝ≥0∞)) (r • (u₀ : Space d))) :=
      (ENNReal.continuous_ofReal.measurable.comp (continuous_id.pow (d - 1)).measurable).mul
        ((measurable_const.indicator hE_meas).comp (continuous_id.smul continuous_const).measurable)
    have hae_r := (lintegral_eq_zero_iff hm_r).mp hu₀_zero
    filter_upwards [hae_r, ae_restrict_mem measurableSet_Ioi] with r hr hr_pos
    have hpos_pow : ENNReal.ofReal (r ^ (d - 1)) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (pow_pos hr_pos _)).ne'
    have hind0 : E.indicator (fun _ => (1 : ℝ≥0∞)) (r • (u₀ : Space d)) = 0 :=
      (mul_eq_zero.mp hr).resolve_left hpos_pow
    by_contra hne_k
    have hmemE : r • (u₀ : Space d) ∈ E := hE_sub hne_k
    rw [Set.indicator_of_mem hmemE] at hind0
    exact one_ne_zero hind0
  let k₀ : ℝ → ℂ := fun r => K₀ (r • (u₀ : Space d))
  have hk₀_sm : StronglyMeasurable k₀ :=
    hK₀_sm.comp_measurable (continuous_id.smul continuous_const).measurable
  have hk₀_enorm : Measurable (fun r : ℝ => ‖k₀ r‖ₑ) := by
    have heq : (fun r : ℝ => ‖k₀ r‖ₑ) = fun r => ENNReal.ofReal ‖k₀ r‖ :=
      funext fun r => (ofReal_norm_eq_enorm' _).symm
    rw [heq]
    exact ENNReal.continuous_ofReal.measurable.comp (continuous_norm.measurable.comp hk₀_sm.measurable)
  have hK_eq_k₀_ae : K =ᵐ[volume] fun z : Space d => k₀ ‖z‖ := by
    have hnull_r : (volume : Measure ℝ).restrict (Ioi (0 : ℝ))
        {r : ℝ | K (r • (u₀ : Space d)) ≠ k₀ r} = 0 := hu₀
    obtain ⟨Er, hEr_sub, hEr_meas, hEr_vol⟩ := exists_measurable_superset_of_null hnull_r
    let Ez1 : Set (Space d) := (fun z : Space d => ‖z‖) ⁻¹' Er
    have hEz1_meas : MeasurableSet Ez1 := hEr_meas.preimage continuous_norm.measurable
    let Ez : Set (Space d) := {0} ∪ Ez1
    have hEz_vol : volume Ez = 0 := by
      have h0 : volume ({(0 : Space d)} : Set (Space d)) = 0 := measure_singleton 0
      have h1 : volume Ez1 = 0 := by
        have hind : volume Ez1 = ∫⁻ z : Space d, Ez1.indicator (fun _ => (1 : ℝ≥0∞)) z := by
          rw [lintegral_indicator hEz1_meas, setLIntegral_const, one_mul]
        rw [hind, polar_lintegral_eq hd (measurable_const.indicator hEz1_meas)]
        have hinner0 : ∀ u : Metric.sphere (0 : Space d) 1,
            ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (d - 1)) *
              Ez1.indicator (fun _ => (1 : ℝ≥0∞)) (r • (u : Space d)) = 0 := by
          intro u
          have hae0 : (fun r : ℝ => ENNReal.ofReal (r ^ (d - 1)) *
              Ez1.indicator (fun _ => (1 : ℝ≥0∞)) (r • (u : Space d))) =ᵐ[volume.restrict (Ioi (0 : ℝ))]
              fun _ => (0 : ℝ≥0∞) := by
            have hEr_ae : ∀ᵐ r ∂(volume.restrict (Ioi (0 : ℝ))), r ∉ Er := by
              rw [ae_iff]; simpa using hEr_vol
            filter_upwards [hEr_ae, ae_restrict_mem measurableSet_Ioi] with r hr_not hr_pos
            have hnorm_eq : ‖r • (u : Space d)‖ = r := by
              rw [norm_smul, Real.norm_of_nonneg hr_pos.le, norm_eq_of_mem_sphere u, mul_one]
            have hnot_mem : r • (u : Space d) ∉ Ez1 := by
              simp [Ez1, hnorm_eq, hr_not]
            rw [Set.indicator_of_notMem hnot_mem, mul_zero]
          rw [lintegral_congr_ae hae0, lintegral_zero]
        simp [hinner0]
      exact le_antisymm ((measure_union_le _ _).trans (by rw [h0, h1, add_zero])) bot_le
    filter_upwards [compl_mem_ae_iff.mpr hEz_vol] with z hz
    have hnorm_not : ‖z‖ ∉ Er := fun h => hz (Or.inr h)
    have hK_eq_u0 : K z = K (‖z‖ • (u₀ : Space d)) := by
      apply hK_rad
      rw [norm_smul, Real.norm_of_nonneg (norm_nonneg z), norm_eq_of_mem_sphere u₀, mul_one]
    rw [hK_eq_u0]
    by_contra hne
    exact hnorm_not (hEr_sub hne)
  refine ⟨k₀, hk₀_sm, hK_eq_k₀_ae, ?_⟩
  have hK_polar : (eLpNorm K (ENNReal.ofReal p) volume) ^ p =
      ω_sph * ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (d - 1)) * ‖k₀ r‖ₑ ^ p := by
    have hrad_sm : StronglyMeasurable (fun z : Space d => k₀ ‖z‖) :=
      hk₀_sm.comp_measurable continuous_norm.measurable
    rw [eLpNorm_congr_ae hK_eq_k₀_ae, eLpNorm_eq_eLpNorm' hp0_e hp_top_e hrad_sm.aestronglyMeasurable,
        ENNReal.toReal_ofReal hp0.le]
    change ((∫⁻ z : Space d, ‖k₀ ‖z‖‖ₑ ^ p) ^ (1 / p)) ^ p = _
    rw [one_div, ENNReal.rpow_inv_rpow hp0.ne']
    have hm_kp : Measurable (fun z : Space d => ‖k₀ ‖z‖‖ₑ ^ p) :=
      (hk₀_enorm.comp continuous_norm.measurable).pow_const p
    rw [polar_lintegral_eq hd hm_kp]
    have hconst : ∀ u : Metric.sphere (0 : Space d) 1,
        (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (d - 1)) * ‖k₀ ‖r • (u : Space d)‖‖ₑ ^ p) =
        ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (d - 1)) * ‖k₀ r‖ₑ ^ p := by
      intro u
      refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
      rw [norm_smul, Real.norm_of_nonneg hr.out.le, norm_eq_of_mem_sphere u, mul_one]
    simp_rw [hconst]
    rw [lintegral_const, mul_comm]
  rw [hK_polar, ← mul_assoc, ENNReal.inv_mul_cancel hω_pos.ne' hω_ne_top, one_mul]
  exact lintegral_mono_set fun r hr => lt_of_lt_of_le zero_lt_one hr

private lemma outer_conv_parity_disc_step {d : ℕ} {p : ℝ} (hp1 : 1 < p)
    {χ : ℝ → ℂ} {C_disc : ℝ} (hC_disc_pos : 0 < C_disc)
    (hDisc : ∀ (Pset : Finset (Param d)), IsParamSeparated 1 Pset →
      (∀ P ∈ Pset, 1 ≤ P.2) →
      ∀ (c : Param d → ℂ),
        (eLpNorm (fun x => ∑ P ∈ Pset, c P * smoothedSphereMeasure χ P x)
            (ENNReal.ofReal p) volume) ^ p ≤
          ENNReal.ofReal (C_disc * ∑ P ∈ Pset, P.2 ^ (d - 1) * ‖c P‖ ^ p))
    (k₀ : ℝ → ℂ) (μ : LocallyFiniteComplexMeasure d)
    (hμ_cube_fin : ∀ ν : Fin d → ℤ, μ.variation (unitCube d ν) < ⊤)
    (N : ℕ) (M_eps : Finset (Fin d → ℤ))
    (hM_par : ∀ ν₁ ∈ M_eps, ∀ ν₂ ∈ M_eps, ∀ i : Fin d, ν₁ i % 2 = ν₂ i % 2)
    (Y : M_eps → Space d) (hY : ∀ ν : M_eps, Y ν ∈ unitCube d ν.1)
    {v : ℝ} (hv : v ∈ Ico (0 : ℝ) 1)
    (F : Space d → ℂ) (hF_sm : StronglyMeasurable F)
    (hF_eq : ∀ x : Space d, F x =
      ∑ ν : M_eps, ∑ n ∈ Finset.Icc 1 N,
        (((μ.variation (unitCube d ν.1)).toReal : ℂ) * k₀ ((n : ℝ) + v) * μ.density (Y ν)) *
          smoothedSphereMeasure χ (Y ν, (n : ℝ) + v) x) :
    ∫⁻ x : Space d, ‖F x‖ₑ ^ p ≤
      ENNReal.ofReal C_disc * (∑ ν : M_eps, (μ.variation (unitCube d ν.1)) ^ p) *
        (∑ n ∈ Finset.Icc 1 N, ENNReal.ofReal (((n : ℝ) + v) ^ (d - 1)) * ‖k₀ ((n : ℝ) + v)‖ₑ ^ p) := by
  classical
  have hp0 : 0 < p := by linarith
  have hp0_e : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  have hp_top_e : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  let idx : Finset (M_eps × ℕ) := Finset.univ ×ˢ Finset.Icc 1 N
  let ι : M_eps × ℕ → Param d := fun q => (Y q.1, (q.2 : ℝ) + v)
  have hι_inj : Set.InjOn ι (idx : Set (M_eps × ℕ)) := by
    intro q₁ _ q₂ _ hEq
    have h1 : Y q₁.1 = Y q₂.1 := congrArg Prod.fst hEq
    have h2 : (q₁.2 : ℝ) + v = (q₂.2 : ℝ) + v := congrArg Prod.snd hEq
    have hν : q₁.1 = q₂.1 := by
      by_contra hne
      have hne1 : q₁.1.1 ≠ q₂.1.1 := fun h => hne (Subtype.ext h)
      exact Set.disjoint_left.mp (unitCube_pairwiseDisjoint d hne1) (hY q₁.1) (h1 ▸ hY q₂.1)
    have hn : q₁.2 = q₂.2 := by
      have : (q₁.2 : ℝ) = (q₂.2 : ℝ) := by linarith
      exact_mod_cast this
    exact Prod.ext hν hn
  let Pset : Finset (Param d) := idx.image ι
  have hSep : IsParamSeparated 1 Pset := by
    intro P₁ hP₁ P₂ hP₂ hne
    rcases Finset.mem_image.mp hP₁ with ⟨q₁, _, rfl⟩
    rcases Finset.mem_image.mp hP₂ with ⟨q₂, _, rfl⟩
    have hq_ne : q₁ ≠ q₂ := fun h => hne (by rw [h])
    unfold euclidParamNorm
    simp only [Prod.fst_sub, Prod.snd_sub, ι]
    have hsq : (1 : ℝ) ≤ ‖Y q₁.1 - Y q₂.1‖ ^ 2 + (((q₁.2 : ℝ) + v) - ((q₂.2 : ℝ) + v)) ^ 2 := by
      by_cases hν : q₁.1 = q₂.1
      · have hn_ne : q₁.2 ≠ q₂.2 := fun h => hq_ne (Prod.ext hν h)
        have hdiff : (1 : ℝ) ≤ |(q₁.2 : ℝ) - (q₂.2 : ℝ)| := by
          have hgap : q₁.2 + 1 ≤ q₂.2 ∨ q₂.2 + 1 ≤ q₁.2 := by omega
          rcases hgap with h | h
          · have hc : (q₁.2 : ℝ) + 1 ≤ (q₂.2 : ℝ) := by exact_mod_cast h
            rw [abs_of_nonpos (by linarith : (q₁.2 : ℝ) - (q₂.2 : ℝ) ≤ 0)]; linarith
          · have hc : (q₂.2 : ℝ) + 1 ≤ (q₁.2 : ℝ) := by exact_mod_cast h
            rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ (q₁.2 : ℝ) - (q₂.2 : ℝ))]; linarith
        have hsub : ((q₁.2 : ℝ) + v) - ((q₂.2 : ℝ) + v) = (q₁.2 : ℝ) - (q₂.2 : ℝ) := by ring
        have hsq1 : (1 : ℝ) ≤ ((q₁.2 : ℝ) - (q₂.2 : ℝ)) ^ 2 := by
          rw [← sq_abs]; nlinarith [hdiff]
        rw [hsub]
        linarith [hsq1, sq_nonneg ‖Y q₁.1 - Y q₂.1‖]
      · have hne1 : q₁.1.1 ≠ q₂.1.1 := fun h => hν (Subtype.ext h)
        have hnorm1 : 1 ≤ ‖Y q₁.1 - Y q₂.1‖ :=
          parity_cubes_separated (hM_par q₁.1.1 q₁.1.2 q₂.1.1 q₂.1.2) hne1 (hY q₁.1) (hY q₂.1)
        nlinarith [sq_nonneg (((q₁.2 : ℝ) + v) - ((q₂.2 : ℝ) + v))]
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (‖Y q₁.1 - Y q₂.1‖ ^ 2 + (((q₁.2 : ℝ) + v) - ((q₂.2 : ℝ) + v)) ^ 2) :=
          Real.sqrt_le_sqrt hsq
  have hP_r : ∀ P ∈ Pset, 1 ≤ P.2 := by
    intro P hP
    rcases Finset.mem_image.mp hP with ⟨q, hq, rfl⟩
    have hn1 : (1 : ℝ) ≤ (q.2 : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_product.mp hq).2).1
    dsimp only [ι]; linarith [hv.1]
  let c_P : Param d → ℂ := fun P =>
    if h : ∃ q ∈ idx, ι q = P then
      let q := Classical.choose h
      ((μ.variation (unitCube d q.1.1)).toReal : ℂ) * k₀ ((q.2 : ℝ) + v) * μ.density (Y q.1)
    else 0
  have hc_eq : ∀ q ∈ idx, c_P (ι q) =
      ((μ.variation (unitCube d q.1.1)).toReal : ℂ) * k₀ ((q.2 : ℝ) + v) * μ.density (Y q.1) := by
    intro q hq
    have hex : ∃ q' ∈ idx, ι q' = ι q := ⟨q, hq, rfl⟩
    simp only [c_P, dif_pos hex]
    have hspec := Classical.choose_spec hex
    have heq_q : Classical.choose hex = q := hι_inj hspec.1 hq hspec.2
    rw [heq_q]
  have hF_eq_Pset : F = fun x => ∑ P ∈ Pset, c_P P * smoothedSphereMeasure χ P x := by
    funext x
    rw [hF_eq x]
    dsimp only [Pset]
    rw [Finset.sum_image (fun a ha b hb hab => hι_inj ha hb hab), Finset.sum_product]
    refine Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun n hn => ?_
    have hmem : (ν, n) ∈ idx := Finset.mem_product.mpr ⟨Finset.mem_univ _, hn⟩
    rw [hc_eq (ν, n) hmem]
  have hlhs : ∫⁻ x : Space d, ‖F x‖ₑ ^ p =
      (eLpNorm (fun x => ∑ P ∈ Pset, c_P P * smoothedSphereMeasure χ P x) (ENNReal.ofReal p) volume) ^ p := by
    rw [← hF_eq_Pset, eLpNorm_eq_eLpNorm' hp0_e hp_top_e hF_sm.aestronglyMeasurable,
        ENNReal.toReal_ofReal hp0.le]
    change ∫⁻ x : Space d, ‖F x‖ₑ ^ p = ((∫⁻ x : Space d, ‖F x‖ₑ ^ p) ^ (1 / p)) ^ p
    rw [one_div, ENNReal.rpow_inv_rpow hp0.ne']
  rw [hlhs]
  refine le_trans (hDisc Pset hSep hP_r c_P) (le_of_eq ?_)
  rw [ENNReal.ofReal_mul hC_disc_pos.le,
      ENNReal.ofReal_sum_of_nonneg (s := Pset) (f := fun P : Param d => P.2 ^ (d - 1) * ‖c_P P‖ ^ p)
        (fun P hP => mul_nonneg (pow_nonneg (by linarith [hP_r P hP]) _) (Real.rpow_nonneg (norm_nonneg _) _)),
      mul_assoc]
  congr 1
  dsimp only [Pset]
  rw [Finset.sum_image (fun a ha b hb hab => hι_inj ha hb hab), Finset.sum_product, Finset.sum_mul]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hmem : (ν, n) ∈ idx := Finset.mem_product.mpr ⟨Finset.mem_univ _, hn⟩
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
  rw [hc_eq (ν, n) hmem]
  dsimp only [ι]
  rw [norm_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg ENNReal.toReal_nonneg, μ.norm_density (Y ν), mul_one,
      Real.mul_rpow ENNReal.toReal_nonneg (norm_nonneg _),
      ENNReal.ofReal_mul (pow_nonneg (by linarith [hv.1]) _),
      ENNReal.ofReal_mul (Real.rpow_nonneg ENNReal.toReal_nonneg _),
      ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hp0.le,
      ENNReal.ofReal_toReal (hμ_cube_fin ν.1).ne,
      ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le,
      ofReal_norm_eq_enorm']
  ring

private lemma outer_conv_parity_bound {d : ℕ} (hd : 3 ≤ d) {p : ℝ} (hp1 : 1 < p)
    {χ : ℝ → ℂ} (hχ_smooth : ContDiff ℝ (∞ : WithTop ℕ∞) χ)
    (hχ_cpt : HasCompactSupport χ) (hχ_supp : tsupport χ ⊆ Ioi (0 : ℝ))
    {C_disc : ℝ} (hC_disc_pos : 0 < C_disc)
    (hDisc : ∀ (Pset : Finset (Param d)), IsParamSeparated 1 Pset →
      (∀ P ∈ Pset, 1 ≤ P.2) →
      ∀ (c : Param d → ℂ),
        (eLpNorm (fun x => ∑ P ∈ Pset, c P * smoothedSphereMeasure χ P x)
            (ENNReal.ofReal p) volume) ^ p ≤
          ENNReal.ofReal (C_disc * ∑ P ∈ Pset, P.2 ^ (d - 1) * ‖c P‖ ^ p))
    (k₀ : ℝ → ℂ) (hk₀_sm : StronglyMeasurable k₀)
    (hk₀_Lp_fin : ∫⁻ r in Ici (1 : ℝ), ENNReal.ofReal (r ^ (d - 1)) * ‖k₀ r‖ₑ ^ p < ⊤)
    (μ : LocallyFiniteComplexMeasure d)
    (hμ_cube_fin : ∀ ν : Fin d → ℤ, μ.variation (unitCube d ν) < ⊤)
    (N : ℕ) (M_eps : Finset (Fin d → ℤ))
    (hM_par : ∀ ν₁ ∈ M_eps, ∀ ν₂ ∈ M_eps, ∀ i : Fin d, ν₁ i % 2 = ν₂ i % 2) :
    let I_N : Set ℝ := ⋃ n ∈ Finset.Icc 1 N, Ico (n : ℝ) ((n : ℝ) + 1)
    let H_eps : Space d → ℂ := fun x =>
      ∑ ν ∈ M_eps, ∫ y in unitCube d ν,
        (∫ r in I_N, k₀ r * smoothedSphereMeasure χ (y, r) x) * μ.density y ∂μ.variation
    StronglyMeasurable H_eps ∧
    ∫⁻ x : Space d, ‖H_eps x‖ₑ ^ p ≤
      ENNReal.ofReal C_disc * (unitCellNorm p μ) ^ p *
        ∫⁻ r in Ici (1 : ℝ), ENNReal.ofReal (r ^ (d - 1)) * ‖k₀ r‖ₑ ^ p := by
  classical
  haveI : IsFiniteMeasureOnCompacts μ.variation := μ.isFiniteOnCompacts
  have hp0 : 0 < p := by linarith
  have hp0_e : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  have hp_top_e : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  obtain ⟨hKχ_cont, C_Kχ, hCKχ_nn, hCKχ⟩ :=
    invFourierTransform_radial_continuous_and_bound hχ_smooth hχ_cpt hχ_supp
  let Kχ : Space d → ℂ := invFourierTransform (fun ξ : Space d => χ ‖ξ‖)
  let ω_sph : ℝ≥0∞ := (volume : Measure (Space d)).toSphere Set.univ
  have hk₀_enorm : Measurable (fun r : ℝ => ‖k₀ r‖ₑ) := by
    have heq : (fun r : ℝ => ‖k₀ r‖ₑ) = fun r => ENNReal.ofReal ‖k₀ r‖ :=
      funext fun r => (ofReal_norm_eq_enorm' _).symm
    rw [heq]; exact ENNReal.continuous_ofReal.measurable.comp (continuous_norm.measurable.comp hk₀_sm.measurable)
  let I_N : Set ℝ := ⋃ n ∈ Finset.Icc 1 N, Ico (n : ℝ) ((n : ℝ) + 1)
  have hIN_meas : MeasurableSet I_N := Finset.measurableSet_biUnion _ fun _ _ => measurableSet_Ico
  have hIN_sub_Ici : I_N ⊆ Ici (1 : ℝ) := fun r hr => by
    simp only [I_N, Set.mem_iUnion, exists_prop, Finset.mem_Icc, Set.mem_Ico] at hr
    rcases hr with ⟨n, ⟨hn1, _⟩, hr1, _⟩
    have hn1' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    exact le_trans hn1' hr1
  have hIN_fin : volume I_N < ⊤ :=
    lt_of_le_of_lt (measure_biUnion_finset_le _ _)
      (ENNReal.sum_lt_top.mpr fun _ _ => by rw [Real.volume_Ico]; exact ENNReal.ofReal_lt_top)
  have hk₀_int_IN : IntegrableOn k₀ I_N volume := by
    refine ⟨hk₀_sm.aestronglyMeasurable, ?_⟩
    show ∫⁻ r in I_N, ‖k₀ r‖ₑ < ⊤
    have hpt : ∀ r ∈ I_N, ‖k₀ r‖ₑ ≤ 1 + ENNReal.ofReal (r ^ (d - 1)) * ‖k₀ r‖ₑ ^ p := by
      intro r hr
      have hr1 : 1 ≤ r := hIN_sub_Ici hr
      have hpow1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (r ^ (d - 1)) := by
        rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (one_le_pow₀ hr1)
      by_cases hle1 : ‖k₀ r‖ₑ ≤ 1
      · exact hle1.trans le_self_add
      · have hgt1 : 1 ≤ ‖k₀ r‖ₑ := le_of_not_ge hle1
        have hpow : ‖k₀ r‖ₑ ≤ ‖k₀ r‖ₑ ^ p := by
          calc ‖k₀ r‖ₑ = ‖k₀ r‖ₑ ^ (1 : ℝ) := (ENNReal.rpow_one _).symm
            _ ≤ ‖k₀ r‖ₑ ^ p := ENNReal.rpow_le_rpow_of_exponent_le hgt1 hp1.le
        exact le_add_left (hpow.trans (by simpa using mul_le_mul' hpow1 (le_refl (‖k₀ r‖ₑ ^ p))))
    calc ∫⁻ r in I_N, ‖k₀ r‖ₑ
        ≤ ∫⁻ r in I_N, (1 + ENNReal.ofReal (r ^ (d - 1)) * ‖k₀ r‖ₑ ^ p) :=
          setLIntegral_mono_ae' hIN_meas (ae_of_all _ hpt)
      _ = volume I_N + ∫⁻ r in I_N, ENNReal.ofReal (r ^ (d - 1)) * ‖k₀ r‖ₑ ^ p := by
          rw [lintegral_add_left measurable_const, lintegral_const, Measure.restrict_apply_univ, one_mul]
      _ ≤ volume I_N + ∫⁻ r in Ici (1 : ℝ), ENNReal.ofReal (r ^ (d - 1)) * ‖k₀ r‖ₑ ^ p :=
          add_le_add le_rfl (lintegral_mono_set hIN_sub_Ici)
      _ < ⊤ := ENNReal.add_lt_top.mpr ⟨hIN_fin, hk₀_Lp_fin⟩
  let Sm1 : Param d → Space d → ℂ := fun P x =>
    ((max 1 P.2) ^ (d - 1)) •
      ∫ u : Metric.sphere (0 : Space d) 1,
        Kχ (x - P.1 - (max 1 P.2) • (u : Space d))
        ∂(volume : Measure (Space d)).toSphere
  have hSm1_cont : Continuous (fun q : Param d × Space d => Sm1 q.1 q.2) := by
    have hmap : Continuous (fun q : Param d × Space d => ((q.1.1, max 1 q.1.2), q.2)) :=
      ((continuous_fst.comp continuous_fst).prodMk
        (continuous_const.max (continuous_snd.comp continuous_fst))).prodMk continuous_snd
    exact (smoothedSphereMeasure_formula_continuous hχ_smooth hχ_cpt hχ_supp).comp hmap
  have hSm_eq_ge1 : ∀ (y : Space d) (r : ℝ), 1 ≤ r → ∀ x : Space d,
      smoothedSphereMeasure χ (y, r) x = Sm1 (y, r) x := fun y r hr x => by
    dsimp only [Sm1]; rw [max_eq_right hr]
    exact smoothedSphereMeasure_eq_sphere_integral hχ_smooth hχ_cpt hχ_supp (by linarith) x
  let B_Sm : ℝ := ((N : ℝ) + 1) ^ (d - 1) * ω_sph.toReal * C_Kχ
  have hBSm_nn : 0 ≤ B_Sm := mul_nonneg (mul_nonneg (by positivity) ENNReal.toReal_nonneg) hCKχ_nn
  have hSm_bdd_N : ∀ (y : Space d) (r : ℝ), r ∈ I_N → ∀ x : Space d,
      ‖smoothedSphereMeasure χ (y, r) x‖ ≤ B_Sm := by
    intro y r hr x
    have hr1 : 1 ≤ r := hIN_sub_Ici hr
    have hr_le : r ≤ (N : ℝ) + 1 := by
      simp only [I_N, Set.mem_iUnion, exists_prop, Finset.mem_Icc, Set.mem_Ico] at hr
      rcases hr with ⟨n, ⟨_, hnN⟩, _, hr2⟩
      have hnN' : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast hnN
      linarith
    rw [smoothedSphereMeasure_eq_sphere_integral hχ_smooth hχ_cpt hχ_supp (by linarith) x,
        norm_smul, Real.norm_of_nonneg (pow_nonneg (by linarith) _)]
    have hint_le : ‖∫ u : Metric.sphere (0 : Space d) 1, Kχ (x - y - r • (u : Space d))
        ∂(volume : Measure (Space d)).toSphere‖ ≤ ω_sph.toReal * C_Kχ := by
      calc _ ≤ ∫ u : Metric.sphere (0 : Space d) 1, ‖Kχ (x - y - r • (u : Space d))‖
            ∂(volume : Measure (Space d)).toSphere := norm_integral_le_integral_norm _
        _ ≤ ∫ _ : Metric.sphere (0 : Space d) 1, C_Kχ ∂(volume : Measure (Space d)).toSphere :=
            integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) (integrable_const _)
              (ae_of_all _ fun u => hCKχ _)
        _ = ω_sph.toReal * C_Kχ := by rw [integral_const, smul_eq_mul]; rfl
    calc r ^ (d - 1) * ‖∫ u : Metric.sphere (0 : Space d) 1, Kχ (x - y - r • (u : Space d))
            ∂(volume : Measure (Space d)).toSphere‖
        ≤ ((N : ℝ) + 1) ^ (d - 1) * (ω_sph.toReal * C_Kχ) :=
          mul_le_mul (pow_le_pow_left₀ (by linarith) hr_le _) hint_le (norm_nonneg _) (by positivity)
      _ = B_Sm := by dsimp [B_Sm]; ring
  let w_ν : M_eps → ℝ≥0∞ := fun ν => μ.variation (unitCube d ν.1)
  let ρ_ν : M_eps → Measure (Space d) := fun ν =>
    if w_ν ν = 0 then Measure.dirac (intVec d ν.1)
    else (w_ν ν)⁻¹ • μ.variation.restrict (unitCube d ν.1)
  haveI hρ_prob : ∀ ν : M_eps, IsProbabilityMeasure (ρ_ν ν) := by
    intro ν; dsimp only [ρ_ν]; split_ifs with hw0
    · infer_instance
    · exact ⟨by rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
        ENNReal.inv_mul_cancel hw0 (hμ_cube_fin ν.1).ne]⟩
  have hρ_mem : ∀ ν : M_eps, ∀ᵐ y ∂(ρ_ν ν), y ∈ unitCube d ν.1 := by
    intro ν; dsimp only [ρ_ν]; split_ifs with hw0
    · exact (ae_dirac_iff (measurableSet_unitCube d ν.1)).mpr (fun i => by simp [intVec_apply])
    · exact Measure.ae_smul_measure (ae_restrict_mem (measurableSet_unitCube d ν.1)) _
  have hρ_int_eq : ∀ (ν : M_eps) (f : Space d → ℂ),
      ∫ y in unitCube d ν.1, f y ∂μ.variation = (w_ν ν).toReal • ∫ y : Space d, f y ∂(ρ_ν ν) := by
    intro ν f; dsimp only [ρ_ν]; split_ifs with hw0
    · have hzero : μ.variation.restrict (unitCube d ν.1) = 0 := Measure.restrict_eq_zero.mpr hw0
      rw [hzero, integral_zero_measure, hw0, ENNReal.toReal_zero, zero_smul]
    · rw [integral_smul_measure, ENNReal.toReal_inv, smul_smul,
          mul_inv_cancel₀ (ENNReal.toReal_pos hw0 (hμ_cube_fin ν.1).ne).ne', one_smul]
  let ρ : Measure (M_eps → Space d) := Measure.pi ρ_ν
  haveI : IsProbabilityMeasure ρ := inferInstance
  let G : (M_eps → Space d) → ℝ → Space d → ℂ := fun Y v x =>
    ∑ ν : M_eps, ∑ n ∈ Finset.Icc 1 N,
      (((w_ν ν).toReal : ℂ) * k₀ ((n : ℝ) + v) * μ.density (Y ν)) * Sm1 (Y ν, (n : ℝ) + v) x
  have hG_sm : StronglyMeasurable (fun q : ((Space d × ℝ) × (M_eps → Space d)) => G q.2 q.1.2 q.1.1) := by
    refine stronglyMeasurable_finset_sum Finset.univ fun ν _ => ?_
    refine stronglyMeasurable_finset_sum (Finset.Icc 1 N) fun n _ => ?_
    have harg_k : Continuous (fun q : ((Space d × ℝ) × (M_eps → Space d)) => (n : ℝ) + q.1.2) :=
      continuous_const.add (continuous_snd.comp continuous_fst)
    have harg_Y : Continuous (fun q : ((Space d × ℝ) × (M_eps → Space d)) => q.2 ν) :=
      (continuous_apply ν).comp continuous_snd
    have hcont_sm : Continuous (fun q : ((Space d × ℝ) × (M_eps → Space d)) =>
        Sm1 (q.2 ν, (n : ℝ) + q.1.2) q.1.1) :=
      hSm1_cont.comp ((harg_Y.prodMk harg_k).prodMk (continuous_fst.comp continuous_fst))
    exact ((stronglyMeasurable_const.mul (hk₀_sm.comp_measurable harg_k.measurable)).mul
      (μ.measurable_density.stronglyMeasurable.comp_measurable harg_Y.measurable)).mul
      hcont_sm.stronglyMeasurable
  have hdisj_Ico : Pairwise (fun n₁ n₂ : ℕ =>
      Disjoint (Ico (n₁ : ℝ) ((n₁ : ℝ) + 1)) (Ico (n₂ : ℝ) ((n₂ : ℝ) + 1))) := by
    intro n₁ n₂ hne
    rw [Set.disjoint_left]; intro r h1 h2
    have hlt1 : (n₁ : ℝ) < (n₂ : ℝ) + 1 := lt_of_le_of_lt h1.1 h2.2
    have hlt2 : (n₂ : ℝ) < (n₁ : ℝ) + 1 := lt_of_le_of_lt h2.1 h1.2
    have : n₁ < n₂ + 1 := by exact_mod_cast hlt1
    have : n₂ < n₁ + 1 := by exact_mod_cast hlt2
    omega
  have hHeps_repr : ∀ x : Space d,
      (∑ ν ∈ M_eps, ∫ y in unitCube d ν,
        (∫ r in I_N, k₀ r * smoothedSphereMeasure χ (y, r) x) * μ.density y ∂μ.variation) =
      ∫ v in Ico (0 : ℝ) 1, ∫ Y : M_eps → Space d, G Y v x ∂ρ := by
    intro x
    have hterm_ν : ∀ ν : M_eps,
        (∫ y in unitCube d ν.1,
          (∫ r in I_N, k₀ r * smoothedSphereMeasure χ (y, r) x) * μ.density y ∂μ.variation) =
        ∫ v in Ico (0 : ℝ) 1, ∫ Y : M_eps → Space d,
          (∑ n ∈ Finset.Icc 1 N,
            (((w_ν ν).toReal : ℂ) * k₀ ((n : ℝ) + v) * μ.density (Y ν)) *
              Sm1 (Y ν, (n : ℝ) + v) x) ∂ρ := by
      intro ν
      let f_ν : Space d → ℝ → ℂ := fun y v =>
        ∑ n ∈ Finset.Icc 1 N, (k₀ ((n : ℝ) + v) * μ.density y) * Sm1 (y, (n : ℝ) + v) x
      have hinner_eq : ∀ y : Space d,
          (∫ r in I_N, k₀ r * smoothedSphereMeasure χ (y, r) x) * μ.density y =
            ∫ v in Ico (0 : ℝ) 1, f_ν y v := by
        intro y
        have hint_n : ∀ n ∈ Finset.Icc 1 N, IntegrableOn
            (fun r : ℝ => k₀ r * smoothedSphereMeasure χ (y, r) x)
            (Ico (n : ℝ) ((n : ℝ) + 1)) volume := by
          intro n hn
          have hsub : Ico (n : ℝ) ((n : ℝ) + 1) ⊆ I_N :=
            Set.subset_biUnion_of_mem (u := fun k : ℕ => Ico (k : ℝ) ((k : ℝ) + 1)) hn
          refine ((hk₀_int_IN.mono_set hsub).norm.const_mul B_Sm).mono' ?_ ?_
          · have hcont_y : Continuous (fun r : ℝ => Sm1 (y, r) x) :=
              hSm1_cont.comp ((continuous_const.prodMk continuous_id).prodMk continuous_const)
            refine (hk₀_sm.mul hcont_y.stronglyMeasurable).aestronglyMeasurable.congr ?_
            filter_upwards [ae_restrict_mem measurableSet_Ico] with r hr
            rw [hSm_eq_ge1 y r (hIN_sub_Ici (hsub hr)) x]; rfl
          · filter_upwards [ae_restrict_mem measurableSet_Ico] with r hr
            rw [norm_mul, mul_comm]
            exact mul_le_mul_of_nonneg_right (hSm_bdd_N y r (hsub hr) x) (norm_nonneg _)
        rw [(setIntegral_biUnion_finset_aux (Finset.Icc 1 N) hdisj_Ico
            (fun _ _ => measurableSet_Ico) hint_n).2, Finset.sum_mul]
        have hshift_n : ∀ n ∈ Finset.Icc 1 N,
            (∫ r in Ico (n : ℝ) ((n : ℝ) + 1), k₀ r * smoothedSphereMeasure χ (y, r) x) * μ.density y =
            ∫ v in Ico (0 : ℝ) 1, (k₀ ((n : ℝ) + v) * μ.density y) * Sm1 (y, (n : ℝ) + v) x := by
          intro n hn
          rw [← integral_mul_const, setIntegral_Ico_shift n]
          refine setIntegral_congr_fun measurableSet_Ico fun v hv => ?_
          have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
          rw [hSm_eq_ge1 y ((n : ℝ) + v) (by linarith [hv.1]) x]; ring
        rw [Finset.sum_congr rfl hshift_n]
        refine (integral_finset_sum_of_integrable (Finset.Icc 1 N) fun n hn => ?_).symm
        have hsub : Ico (n : ℝ) ((n : ℝ) + 1) ⊆ I_N :=
          Set.subset_biUnion_of_mem (u := fun k : ℕ => Ico (k : ℝ) ((k : ℝ) + 1)) hn
        have hk_sh : IntegrableOn (fun v : ℝ => k₀ ((n : ℝ) + v)) (Ico (0 : ℝ) 1) volume := by
          refine ⟨(hk₀_sm.comp_measurable (continuous_const.add continuous_id).measurable).aestronglyMeasurable, ?_⟩
          show ∫⁻ v in Ico (0 : ℝ) 1, ‖k₀ ((n : ℝ) + v)‖ₑ < ⊤
          rw [← setLIntegral_Ico_shift n (fun r => ‖k₀ r‖ₑ)]
          exact (hk₀_int_IN.mono_set hsub).2
        have hcont_n : Continuous (fun v : ℝ => Sm1 (y, (n : ℝ) + v) x) :=
          hSm1_cont.comp ((continuous_const.prodMk (continuous_const.add continuous_id)).prodMk continuous_const)
        refine (hk_sh.norm.const_mul B_Sm).mono' ?_ ?_
        · exact (((hk₀_sm.comp_measurable (continuous_const.add continuous_id).measurable).mul
            stronglyMeasurable_const).mul hcont_n.stronglyMeasurable).aestronglyMeasurable
        · filter_upwards [ae_restrict_mem measurableSet_Ico] with v hv
          have hr_mem : (n : ℝ) + v ∈ I_N := hsub ⟨by linarith [hv.1], by linarith [hv.2]⟩
          rw [← hSm_eq_ge1 y ((n : ℝ) + v) (hIN_sub_Ici hr_mem) x, norm_mul, norm_mul,
              μ.norm_density y, mul_one, mul_comm]
          exact mul_le_mul_of_nonneg_right (hSm_bdd_N y ((n : ℝ) + v) hr_mem x) (norm_nonneg _)
      have hsm_f : StronglyMeasurable (Function.uncurry f_ν) := by
        refine stronglyMeasurable_finset_sum (Finset.Icc 1 N) fun n _ => ?_
        have hcont_fn : Continuous (fun q : Space d × ℝ => Sm1 (q.1, (n : ℝ) + q.2) x) :=
          hSm1_cont.comp ((continuous_fst.prodMk (continuous_const.add continuous_snd)).prodMk continuous_const)
        exact ((hk₀_sm.comp_measurable (continuous_const.add continuous_snd).measurable).mul
          (μ.measurable_density.stronglyMeasurable.comp_measurable measurable_fst)).mul
          hcont_fn.stronglyMeasurable
      have hf_prod_int : Integrable (Function.uncurry f_ν)
          ((μ.variation.restrict (unitCube d ν.1)).prod (volume.restrict (Ico (0 : ℝ) 1))) := by
        refine ⟨hsm_f.aestronglyMeasurable, ?_⟩
        show ∫⁻ q : Space d × ℝ, ‖f_ν q.1 q.2‖ₑ
          ∂((μ.variation.restrict (unitCube d ν.1)).prod (volume.restrict (Ico (0 : ℝ) 1))) < ⊤
        have hm_norm : Measurable (fun q : Space d × ℝ => ‖f_ν q.1 q.2‖ₑ) := by
          have heq : (fun q : Space d × ℝ => ‖f_ν q.1 q.2‖ₑ) = fun q => ENNReal.ofReal ‖f_ν q.1 q.2‖ :=
            funext fun q => (ofReal_norm_eq_enorm' _).symm
          rw [heq]; exact ENNReal.continuous_ofReal.measurable.comp hsm_f.norm.measurable
        rw [lintegral_prod _ hm_norm.aemeasurable]
        have hbound_y : ∀ y : Space d,
            ∫⁻ v in Ico (0 : ℝ) 1, ‖f_ν y v‖ₑ ≤
              ENNReal.ofReal B_Sm * ∑ n ∈ Finset.Icc 1 N, ∫⁻ v in Ico (0 : ℝ) 1, ‖k₀ ((n : ℝ) + v)‖ₑ := by
          intro y
          calc ∫⁻ v in Ico (0 : ℝ) 1, ‖f_ν y v‖ₑ
              ≤ ∫⁻ v in Ico (0 : ℝ) 1, ENNReal.ofReal B_Sm * ∑ n ∈ Finset.Icc 1 N, ‖k₀ ((n : ℝ) + v)‖ₑ := by
                refine setLIntegral_mono_ae' measurableSet_Ico (ae_of_all _ fun v hv => ?_)
                calc ‖f_ν y v‖ₑ
                    ≤ ∑ n ∈ Finset.Icc 1 N, ‖(k₀ ((n : ℝ) + v) * μ.density y) * Sm1 (y, (n : ℝ) + v) x‖ₑ :=
                      enorm_sum_le _ _
                  _ ≤ ∑ n ∈ Finset.Icc 1 N, ENNReal.ofReal B_Sm * ‖k₀ ((n : ℝ) + v)‖ₑ := by
                      refine Finset.sum_le_sum fun n hn => ?_
                      have hr_mem : (n : ℝ) + v ∈ I_N :=
                        Set.subset_biUnion_of_mem (u := fun k : ℕ => Ico (k : ℝ) ((k : ℝ) + 1)) hn
                          ⟨by linarith [hv.1], by linarith [hv.2]⟩
                      rw [← hSm_eq_ge1 y ((n : ℝ) + v) (hIN_sub_Ici hr_mem) x, ← ofReal_norm_eq_enorm',
                          norm_mul, norm_mul, μ.norm_density y, mul_one, mul_comm,
                          ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm_eq_enorm', ofReal_norm_eq_enorm']
                      exact mul_le_mul' (by rw [← ofReal_norm_eq_enorm']; exact ENNReal.ofReal_le_ofReal (hSm_bdd_N y _ hr_mem x)) le_rfl
                  _ = ENNReal.ofReal B_Sm * ∑ n ∈ Finset.Icc 1 N, ‖k₀ ((n : ℝ) + v)‖ₑ :=
                      (Finset.mul_sum _ _ _).symm
            _ = ENNReal.ofReal B_Sm * ∑ n ∈ Finset.Icc 1 N, ∫⁻ v in Ico (0 : ℝ) 1, ‖k₀ ((n : ℝ) + v)‖ₑ := by
                have hm_k : ∀ n ∈ Finset.Icc 1 N, Measurable (fun v : ℝ => ‖k₀ ((n : ℝ) + v)‖ₑ) :=
                  fun n _ => hk₀_enorm.comp (continuous_const.add continuous_id).measurable
                rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
                    lintegral_finset_sum_of_measurable (Finset.Icc 1 N) hm_k]
        calc ∫⁻ y in unitCube d ν.1, (∫⁻ v in Ico (0 : ℝ) 1, ‖f_ν y v‖ₑ) ∂μ.variation
            ≤ ∫⁻ _ in unitCube d ν.1,
                (ENNReal.ofReal B_Sm * ∑ n ∈ Finset.Icc 1 N, ∫⁻ v in Ico (0 : ℝ) 1, ‖k₀ ((n : ℝ) + v)‖ₑ) ∂μ.variation :=
              lintegral_mono hbound_y
          _ = w_ν ν * (ENNReal.ofReal B_Sm * ∑ n ∈ Finset.Icc 1 N, ∫⁻ v in Ico (0 : ℝ) 1, ‖k₀ ((n : ℝ) + v)‖ₑ) := by
              rw [lintegral_const, Measure.restrict_apply_univ, mul_comm]
          _ < ⊤ := by
              refine ENNReal.mul_lt_top (hμ_cube_fin ν.1)
                (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.sum_lt_top.mpr fun n hn => ?_))
              rw [← setLIntegral_Ico_shift n (fun r => ‖k₀ r‖ₑ)]
              exact (hk₀_int_IN.mono_set
                (Set.subset_biUnion_of_mem (u := fun k : ℕ => Ico (k : ℝ) ((k : ℝ) + 1)) hn)).2
      simp_rw [hinner_eq]
      rw [integral_integral_swap hf_prod_int]
      refine setIntegral_congr_fun measurableSet_Ico fun v _ => ?_
      rw [hρ_int_eq ν (fun y => f_ν y v)]
      have hmp_eval := measurePreserving_eval ρ_ν ν
      have hsm_fv : StronglyMeasurable (fun y : Space d => f_ν y v) :=
        hsm_f.comp_measurable (continuous_id.prodMk continuous_const).measurable
      have heval_eq : ∫ y : Space d, f_ν y v ∂(ρ_ν ν) = ∫ Y : M_eps → Space d, f_ν (Y ν) v ∂ρ := by
        have hmap : Measure.map (fun Y : M_eps → Space d => Y ν) ρ = ρ_ν ν := hmp_eval.map_eq
        conv_lhs => rw [← hmap]
        exact integral_map (μ := ρ) (continuous_apply ν).measurable.aemeasurable
          hsm_fv.aestronglyMeasurable
      rw [heval_eq, ← integral_smul]
      congr 1; funext Y
      rw [Complex.real_smul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_; ring
    rw [← Finset.sum_coe_sort M_eps]
    simp_rw [hterm_ν]
    have hint_v : ∀ ν ∈ (Finset.univ : Finset M_eps),
        IntegrableOn (fun v : ℝ => ∫ Y : M_eps → Space d,
          (∑ n ∈ Finset.Icc 1 N,
            (((w_ν ν).toReal : ℂ) * k₀ ((n : ℝ) + v) * μ.density (Y ν)) *
              Sm1 (Y ν, (n : ℝ) + v) x) ∂ρ) (Ico (0 : ℝ) 1) volume := by
      intro ν _
      let hC_ν : ℝ := (w_ν ν).toReal * B_Sm
      have hdom_int : IntegrableOn (fun v : ℝ => hC_ν * ∑ n ∈ Finset.Icc 1 N, ‖k₀ ((n : ℝ) + v)‖)
          (Ico (0 : ℝ) 1) volume := by
        have hsum_int : ∀ s : Finset ℕ, (∀ n ∈ s, n ∈ Finset.Icc 1 N) →
            IntegrableOn (fun v : ℝ => ∑ n ∈ s, ‖k₀ ((n : ℝ) + v)‖) (Ico (0 : ℝ) 1) volume := by
          intro s
          induction s using Finset.induction_on with
          | empty => intro _; simp [integrableOn_zero]
          | @insert a s ha ih =>
            intro hs
            have ha_mem : a ∈ Finset.Icc 1 N := hs a (Finset.mem_insert_self a s)
            have ha_int : IntegrableOn (fun v : ℝ => ‖k₀ ((a : ℝ) + v)‖) (Ico (0 : ℝ) 1) volume := by
              refine ⟨(hk₀_sm.comp_measurable (continuous_const.add continuous_id).measurable).norm.aestronglyMeasurable, ?_⟩
              show ∫⁻ v in Ico (0 : ℝ) 1, ‖‖k₀ ((a : ℝ) + v)‖‖ₑ < ⊤
              have heq : (fun v : ℝ => ‖‖k₀ ((a : ℝ) + v)‖‖ₑ) = fun v => ‖k₀ ((a : ℝ) + v)‖ₑ := by
                funext v; rw [Real.enorm_eq_ofReal (norm_nonneg _), ofReal_norm_eq_enorm']
              rw [heq, ← setLIntegral_Ico_shift a (fun r => ‖k₀ r‖ₑ)]
              exact (hk₀_int_IN.mono_set
                (Set.subset_biUnion_of_mem (u := fun k : ℕ => Ico (k : ℝ) ((k : ℝ) + 1)) ha_mem)).2
            have heq_s : (fun v : ℝ => ∑ n ∈ insert a s, ‖k₀ ((n : ℝ) + v)‖) =
                fun v => ‖k₀ ((a : ℝ) + v)‖ + ∑ n ∈ s, ‖k₀ ((n : ℝ) + v)‖ := by
              funext v; exact Finset.sum_insert ha
            rw [heq_s]
            exact ha_int.add (ih fun n hn => hs n (Finset.mem_insert_of_mem hn))
        exact (hsum_int (Finset.Icc 1 N) fun _ h => h).const_mul hC_ν
      have hsm_pair : StronglyMeasurable (fun q : ℝ × (M_eps → Space d) =>
          ∑ n ∈ Finset.Icc 1 N,
            (((w_ν ν).toReal : ℂ) * k₀ ((n : ℝ) + q.1) * μ.density (q.2 ν)) *
              Sm1 (q.2 ν, (n : ℝ) + q.1) x) := by
        refine stronglyMeasurable_finset_sum (Finset.Icc 1 N) fun n _ => ?_
        have harg_p : Continuous (fun q : ℝ × (M_eps → Space d) => ((q.2 ν, (n : ℝ) + q.1), x)) :=
          (((continuous_apply ν).comp continuous_snd).prodMk
            (continuous_const.add continuous_fst)).prodMk continuous_const
        have hcont_p : Continuous (fun q : ℝ × (M_eps → Space d) => Sm1 (q.2 ν, (n : ℝ) + q.1) x) :=
          hSm1_cont.comp harg_p
        exact ((stronglyMeasurable_const.mul
          (hk₀_sm.comp_measurable (continuous_const.add continuous_fst).measurable)).mul
          (μ.measurable_density.stronglyMeasurable.comp_measurable
            ((continuous_apply ν).comp continuous_snd).measurable)).mul hcont_p.stronglyMeasurable
      refine hdom_int.mono' hsm_pair.integral_prod_right'.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ico] with v hv
      calc ‖∫ Y : M_eps → Space d, _ ∂ρ‖
          ≤ ∫ Y : M_eps → Space d, ‖_‖ ∂ρ := norm_integral_le_integral_norm _
        _ ≤ ∫ _ : M_eps → Space d, (hC_ν * ∑ n ∈ Finset.Icc 1 N, ‖k₀ ((n : ℝ) + v)‖) ∂ρ := by
            refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) (integrable_const _)
              (ae_of_all _ fun Y => ?_)
            calc ‖∑ n ∈ Finset.Icc 1 N, _‖
                ≤ ∑ n ∈ Finset.Icc 1 N, ‖_‖ := norm_sum_le _ _
              _ ≤ ∑ n ∈ Finset.Icc 1 N, hC_ν * ‖k₀ ((n : ℝ) + v)‖ := by
                  refine Finset.sum_le_sum fun n hn => ?_
                  have hr_mem : (n : ℝ) + v ∈ I_N :=
                    Set.subset_biUnion_of_mem (u := fun k : ℕ => Ico (k : ℝ) ((k : ℝ) + 1)) hn
                      ⟨by linarith [hv.1], by linarith [hv.2]⟩
                  rw [← hSm_eq_ge1 (Y ν) ((n : ℝ) + v) (hIN_sub_Ici hr_mem) x,
                      norm_mul, norm_mul, norm_mul, Complex.norm_real,
                      Real.norm_of_nonneg ENNReal.toReal_nonneg, μ.norm_density (Y ν), mul_one]
                  calc (w_ν ν).toReal * ‖k₀ ((n : ℝ) + v)‖ * ‖smoothedSphereMeasure χ (Y ν, (n : ℝ) + v) x‖
                      ≤ (w_ν ν).toReal * ‖k₀ ((n : ℝ) + v)‖ * B_Sm :=
                        mul_le_mul_of_nonneg_left (hSm_bdd_N (Y ν) _ hr_mem x) (by positivity)
                    _ = hC_ν * ‖k₀ ((n : ℝ) + v)‖ := by dsimp [hC_ν]; ring
              _ = hC_ν * ∑ n ∈ Finset.Icc 1 N, ‖k₀ ((n : ℝ) + v)‖ := (Finset.mul_sum _ _ _).symm
        _ = hC_ν * ∑ n ∈ Finset.Icc 1 N, ‖k₀ ((n : ℝ) + v)‖ := by
            rw [integral_const, probReal_univ, one_smul]
    rw [← integral_finset_sum_of_integrable Finset.univ hint_v]
    refine setIntegral_congr_fun measurableSet_Ico fun v hv => ?_
    refine (integral_finset_sum_of_integrable Finset.univ fun ν _ => ?_).symm
    let B_ν : ℝ := (w_ν ν).toReal * B_Sm * ∑ n ∈ Finset.Icc 1 N, ‖k₀ ((n : ℝ) + v)‖
    refine (integrable_const B_ν).mono' ?_ (ae_of_all _ fun Y => ?_)
    · refine (stronglyMeasurable_finset_sum (Finset.Icc 1 N) fun n _ => ?_).aestronglyMeasurable
      have harg_Y : Continuous (fun Y : M_eps → Space d => ((Y ν, (n : ℝ) + v), x)) :=
        ((continuous_apply ν).prodMk continuous_const).prodMk continuous_const
      have hcont_Y : Continuous (fun Y : M_eps → Space d => Sm1 (Y ν, (n : ℝ) + v) x) :=
        hSm1_cont.comp harg_Y
      exact ((stronglyMeasurable_const.mul stronglyMeasurable_const).mul
        (μ.measurable_density.stronglyMeasurable.comp_measurable (continuous_apply ν).measurable)).mul
        hcont_Y.stronglyMeasurable
    · calc ‖∑ n ∈ Finset.Icc 1 N, _‖
          ≤ ∑ n ∈ Finset.Icc 1 N, ‖_‖ := norm_sum_le _ _
        _ ≤ ∑ n ∈ Finset.Icc 1 N, (w_ν ν).toReal * B_Sm * ‖k₀ ((n : ℝ) + v)‖ := by
            refine Finset.sum_le_sum fun n hn => ?_
            have hr_mem : (n : ℝ) + v ∈ I_N :=
              Set.subset_biUnion_of_mem (u := fun k : ℕ => Ico (k : ℝ) ((k : ℝ) + 1)) hn
                ⟨by linarith [hv.1], by linarith [hv.2]⟩
            rw [← hSm_eq_ge1 (Y ν) ((n : ℝ) + v) (hIN_sub_Ici hr_mem) x,
                norm_mul, norm_mul, norm_mul, Complex.norm_real,
                Real.norm_of_nonneg ENNReal.toReal_nonneg, μ.norm_density (Y ν), mul_one]
            calc (w_ν ν).toReal * ‖k₀ ((n : ℝ) + v)‖ * ‖smoothedSphereMeasure χ (Y ν, (n : ℝ) + v) x‖
                ≤ (w_ν ν).toReal * ‖k₀ ((n : ℝ) + v)‖ * B_Sm :=
                  mul_le_mul_of_nonneg_left (hSm_bdd_N (Y ν) _ hr_mem x) (by positivity)
              _ = (w_ν ν).toReal * B_Sm * ‖k₀ ((n : ℝ) + v)‖ := by ring
        _ = B_ν := by dsimp [B_ν]; rw [← Finset.mul_sum]
  dsimp only
  have hHeps_sm : StronglyMeasurable (fun x : Space d =>
      ∑ ν ∈ M_eps, ∫ y in unitCube d ν,
        (∫ r in I_N, k₀ r * smoothedSphereMeasure χ (y, r) x) * μ.density y ∂μ.variation) := by
    rw [funext hHeps_repr]
    exact hG_sm.integral_prod_right'.integral_prod_right'
  refine ⟨hHeps_sm, ?_⟩
  have hY_ae : ∀ᵐ Y ∂ρ, ∀ ν : M_eps, Y ν ∈ unitCube d ν.1 :=
    ae_all_iff.mpr fun ν => (measurePreserving_eval ρ_ν ν).quasiMeasurePreserving.ae (hρ_mem ν)
  have hG_disc : ∀ Y : M_eps → Space d, (∀ ν : M_eps, Y ν ∈ unitCube d ν.1) →
      ∀ v ∈ Ico (0 : ℝ) 1,
        ∫⁻ x : Space d, ‖G Y v x‖ₑ ^ p ≤
          ENNReal.ofReal C_disc * (∑ ν : M_eps, w_ν ν ^ p) *
            (∑ n ∈ Finset.Icc 1 N, ENNReal.ofReal (((n : ℝ) + v) ^ (d - 1)) * ‖k₀ ((n : ℝ) + v)‖ₑ ^ p) := by
    intro Y hY v hv
    have hGx_sm : StronglyMeasurable (fun x : Space d => G Y v x) := by
      refine stronglyMeasurable_finset_sum Finset.univ fun ν _ =>
        stronglyMeasurable_finset_sum (Finset.Icc 1 N) fun n _ => ?_
      have hcont_x : Continuous (fun x : Space d => Sm1 (Y ν, (n : ℝ) + v) x) :=
        hSm1_cont.comp (continuous_const.prodMk continuous_id)
      exact stronglyMeasurable_const.mul hcont_x.stronglyMeasurable
    have hFx_eq : ∀ x : Space d, G Y v x =
        ∑ ν : M_eps, ∑ n ∈ Finset.Icc 1 N,
          (((μ.variation (unitCube d ν.1)).toReal : ℂ) * k₀ ((n : ℝ) + v) * μ.density (Y ν)) *
            smoothedSphereMeasure χ (Y ν, (n : ℝ) + v) x := by
      intro x
      dsimp only [G, w_ν]
      refine Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun n hn => ?_
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
      rw [hSm_eq_ge1 (Y ν) ((n : ℝ) + v) (by linarith [hv.1]) x]
    exact outer_conv_parity_disc_step hp1 hC_disc_pos hDisc k₀ μ hμ_cube_fin N M_eps hM_par Y hY hv
      (fun x => G Y v x) hGx_sm hFx_eq
  have hG_enorm_m : Measurable (fun q : ((Space d × ℝ) × (M_eps → Space d)) => ‖G q.2 q.1.2 q.1.1‖ₑ ^ p) := by
    have heq : (fun q : ((Space d × ℝ) × (M_eps → Space d)) => ‖G q.2 q.1.2 q.1.1‖ₑ ^ p) =
        fun q => (ENNReal.ofReal ‖G q.2 q.1.2 q.1.1‖) ^ p :=
      funext fun q => by rw [ofReal_norm_eq_enorm']
    rw [heq]
    exact (ENNReal.continuous_ofReal.measurable.comp hG_sm.norm.measurable).pow_const p
  have hpt_x : ∀ x : Space d,
      ‖∑ ν ∈ M_eps, ∫ y in unitCube d ν,
        (∫ r in I_N, k₀ r * smoothedSphereMeasure χ (y, r) x) * μ.density y ∂μ.variation‖ₑ ^ p ≤
      ∫⁻ v in Ico (0 : ℝ) 1, (∫⁻ Y : M_eps → Space d, ‖G Y v x‖ₑ ^ p ∂ρ) := by
    intro x
    rw [hHeps_repr x]
    have hvol_Ico : (volume.restrict (Ico (0 : ℝ) 1)) Set.univ ≤ 1 := by
      rw [Measure.restrict_apply_univ, Real.volume_Ico]; norm_num
    have hρ_univ : ρ Set.univ ≤ 1 := by rw [measure_univ]
    have hm_v : Measurable (fun v : ℝ => ‖∫ Y : M_eps → Space d, G Y v x ∂ρ‖ₑ) := by
      have hsm_vY : StronglyMeasurable (fun q : ℝ × (M_eps → Space d) => G q.2 q.1 x) := by
        refine stronglyMeasurable_finset_sum Finset.univ fun ν _ =>
          stronglyMeasurable_finset_sum (Finset.Icc 1 N) fun n _ => ?_
        have harg : Continuous (fun q : ℝ × (M_eps → Space d) => ((q.2 ν, (n : ℝ) + q.1), x)) :=
          (((continuous_apply ν).comp continuous_snd).prodMk
            (continuous_const.add continuous_fst)).prodMk continuous_const
        have hcont : Continuous (fun q : ℝ × (M_eps → Space d) => Sm1 (q.2 ν, (n : ℝ) + q.1) x) :=
          hSm1_cont.comp harg
        exact ((stronglyMeasurable_const.mul
          (hk₀_sm.comp_measurable (continuous_const.add continuous_fst).measurable)).mul
          (μ.measurable_density.stronglyMeasurable.comp_measurable
            ((continuous_apply ν).comp continuous_snd).measurable)).mul hcont.stronglyMeasurable
      have hsm_vx : StronglyMeasurable (fun v : ℝ => ∫ Y : M_eps → Space d, G Y v x ∂ρ) :=
        hsm_vY.integral_prod_right'
      have heq : (fun v : ℝ => ‖∫ Y : M_eps → Space d, G Y v x ∂ρ‖ₑ) =
          fun v => ENNReal.ofReal ‖∫ Y : M_eps → Space d, G Y v x ∂ρ‖ :=
        funext fun v => (ofReal_norm_eq_enorm' _).symm
      rw [heq]; exact ENNReal.continuous_ofReal.measurable.comp hsm_vx.norm.measurable
    calc ‖∫ v in Ico (0 : ℝ) 1, ∫ Y : M_eps → Space d, G Y v x ∂ρ‖ₑ ^ p
        ≤ (∫⁻ v in Ico (0 : ℝ) 1, ‖∫ Y : M_eps → Space d, G Y v x ∂ρ‖ₑ) ^ p :=
          ENNReal.rpow_le_rpow (enorm_integral_le_lintegral_enorm' _) hp0.le
      _ ≤ ∫⁻ v in Ico (0 : ℝ) 1, ‖∫ Y : M_eps → Space d, G Y v x ∂ρ‖ₑ ^ p :=
          lintegral_rpow_le_of_measure_le_one hvol_Ico hp1 hm_v.aemeasurable
      _ ≤ ∫⁻ v in Ico (0 : ℝ) 1, (∫⁻ Y : M_eps → Space d, ‖G Y v x‖ₑ ^ p ∂ρ) := by
          refine lintegral_mono fun v => ?_
          have hm_Y : Measurable (fun Y : M_eps → Space d => ‖G Y v x‖ₑ) := by
            have hsm_Y : StronglyMeasurable (fun Y : M_eps → Space d => G Y v x) := by
              refine stronglyMeasurable_finset_sum Finset.univ fun ν _ =>
                stronglyMeasurable_finset_sum (Finset.Icc 1 N) fun n _ => ?_
              have harg : Continuous (fun Y : M_eps → Space d => ((Y ν, (n : ℝ) + v), x)) :=
                ((continuous_apply ν).prodMk continuous_const).prodMk continuous_const
              have hcont : Continuous (fun Y : M_eps → Space d => Sm1 (Y ν, (n : ℝ) + v) x) :=
                hSm1_cont.comp harg
              exact ((stronglyMeasurable_const.mul stronglyMeasurable_const).mul
                (μ.measurable_density.stronglyMeasurable.comp_measurable (continuous_apply ν).measurable)).mul
                hcont.stronglyMeasurable
            have heq : (fun Y => ‖G Y v x‖ₑ) = fun Y => ENNReal.ofReal ‖G Y v x‖ :=
              funext fun Y => (ofReal_norm_eq_enorm' _).symm
            rw [heq]; exact ENNReal.continuous_ofReal.measurable.comp hsm_Y.norm.measurable
          calc ‖∫ Y : M_eps → Space d, G Y v x ∂ρ‖ₑ ^ p
              ≤ (∫⁻ Y : M_eps → Space d, ‖G Y v x‖ₑ ∂ρ) ^ p :=
                ENNReal.rpow_le_rpow (enorm_integral_le_lintegral_enorm' _) hp0.le
            _ ≤ ∫⁻ Y : M_eps → Space d, ‖G Y v x‖ₑ ^ p ∂ρ :=
                lintegral_rpow_le_of_measure_le_one hρ_univ hp1 hm_Y.aemeasurable
  have hswap1 :
      (∫⁻ x : Space d, ∫⁻ v in Ico (0 : ℝ) 1, (∫⁻ Y : M_eps → Space d, ‖G Y v x‖ₑ ^ p ∂ρ)) =
      ∫⁻ v in Ico (0 : ℝ) 1, (∫⁻ Y : M_eps → Space d, (∫⁻ x : Space d, ‖G Y v x‖ₑ ^ p) ∂ρ) := by
    have hm_xv : Measurable (fun q : Space d × ℝ => ∫⁻ Y : M_eps → Space d, ‖G Y q.2 q.1‖ₑ ^ p ∂ρ) :=
      hG_enorm_m.lintegral_prod_right'
    rw [lintegral_lintegral_swap hm_xv.aemeasurable]
    refine lintegral_congr fun v => ?_
    have hsm_xY : StronglyMeasurable (fun q : Space d × (M_eps → Space d) => G q.2 v q.1) := by
      refine stronglyMeasurable_finset_sum Finset.univ fun ν _ =>
        stronglyMeasurable_finset_sum (Finset.Icc 1 N) fun n _ => ?_
      have harg : Continuous (fun q : Space d × (M_eps → Space d) => ((q.2 ν, (n : ℝ) + v), q.1)) :=
        (((continuous_apply ν).comp continuous_snd).prodMk continuous_const).prodMk continuous_fst
      have hcont : Continuous (fun q : Space d × (M_eps → Space d) => Sm1 (q.2 ν, (n : ℝ) + v) q.1) :=
        hSm1_cont.comp harg
      exact ((stronglyMeasurable_const.mul stronglyMeasurable_const).mul
        (μ.measurable_density.stronglyMeasurable.comp_measurable
          ((continuous_apply ν).comp continuous_snd).measurable)).mul hcont.stronglyMeasurable
    have hm_xY : Measurable (fun q : Space d × (M_eps → Space d) => ‖G q.2 v q.1‖ₑ ^ p) := by
      have heq : (fun q : Space d × (M_eps → Space d) => ‖G q.2 v q.1‖ₑ ^ p) =
          fun q => (ENNReal.ofReal ‖G q.2 v q.1‖) ^ p :=
        funext fun q => by rw [ofReal_norm_eq_enorm']
      rw [heq]; exact (ENNReal.continuous_ofReal.measurable.comp hsm_xY.norm.measurable).pow_const p
    exact lintegral_lintegral_swap hm_xY.aemeasurable
  have hw_sum_le : ∑ ν : M_eps, w_ν ν ^ p ≤ (unitCellNorm p μ) ^ p := by
    unfold unitCellNorm
    rw [one_div, ENNReal.rpow_inv_rpow hp0.ne']
    have h1 : (∑ ν : M_eps, w_ν ν ^ p) = ∑ ν ∈ M_eps, (μ.variation (unitCube d ν)) ^ p :=
      Finset.sum_coe_sort M_eps (fun ν => (μ.variation (unitCube d ν)) ^ p)
    rw [h1]
    exact ENNReal.sum_le_tsum M_eps
  have hI_sum_eq :
      (∫⁻ v in Ico (0 : ℝ) 1,
        ∑ n ∈ Finset.Icc 1 N, ENNReal.ofReal (((n : ℝ) + v) ^ (d - 1)) * ‖k₀ ((n : ℝ) + v)‖ₑ ^ p) =
      ∫⁻ r in I_N, ENNReal.ofReal (r ^ (d - 1)) * ‖k₀ r‖ₑ ^ p := by
    have hm_n : ∀ n ∈ Finset.Icc 1 N,
        Measurable (fun v : ℝ => ENNReal.ofReal (((n : ℝ) + v) ^ (d - 1)) * ‖k₀ ((n : ℝ) + v)‖ₑ ^ p) :=
      fun n _ =>
        (ENNReal.continuous_ofReal.measurable.comp
          ((continuous_const.add continuous_id).pow (d - 1)).measurable).mul
          ((hk₀_enorm.comp (continuous_const.add continuous_id).measurable).pow_const p)
    rw [lintegral_finset_sum_of_measurable (Finset.Icc 1 N) hm_n]
    have hsh : ∀ n ∈ Finset.Icc 1 N,
        (∫⁻ v in Ico (0 : ℝ) 1, ENNReal.ofReal (((n : ℝ) + v) ^ (d - 1)) * ‖k₀ ((n : ℝ) + v)‖ₑ ^ p) =
        ∫⁻ r in Ico (n : ℝ) ((n : ℝ) + 1), ENNReal.ofReal (r ^ (d - 1)) * ‖k₀ r‖ₑ ^ p :=
      fun n _ => (setLIntegral_Ico_shift n (fun r => ENNReal.ofReal (r ^ (d - 1)) * ‖k₀ r‖ₑ ^ p)).symm
    rw [Finset.sum_congr rfl hsh]
    exact (setLIntegral_biUnion_finset_eq (Finset.Icc 1 N) hdisj_Ico
      (fun _ _ => measurableSet_Ico)
      ((ENNReal.continuous_ofReal.measurable.comp (continuous_id.pow (d - 1)).measurable).mul
        (hk₀_enorm.pow_const p))).symm
  calc ∫⁻ x : Space d,
        ‖∑ ν ∈ M_eps, ∫ y in unitCube d ν,
          (∫ r in I_N, k₀ r * smoothedSphereMeasure χ (y, r) x) * μ.density y ∂μ.variation‖ₑ ^ p
      ≤ ∫⁻ x : Space d, ∫⁻ v in Ico (0 : ℝ) 1, (∫⁻ Y : M_eps → Space d, ‖G Y v x‖ₑ ^ p ∂ρ) :=
        lintegral_mono hpt_x
    _ = ∫⁻ v in Ico (0 : ℝ) 1, (∫⁻ Y : M_eps → Space d, (∫⁻ x : Space d, ‖G Y v x‖ₑ ^ p) ∂ρ) := hswap1
    _ ≤ ∫⁻ v in Ico (0 : ℝ) 1, (∫⁻ _ : M_eps → Space d,
          (ENNReal.ofReal C_disc * (∑ ν : M_eps, w_ν ν ^ p) *
            ∑ n ∈ Finset.Icc 1 N, ENNReal.ofReal (((n : ℝ) + v) ^ (d - 1)) * ‖k₀ ((n : ℝ) + v)‖ₑ ^ p) ∂ρ) := by
        refine setLIntegral_mono_ae' measurableSet_Ico (ae_of_all _ fun v hv => ?_)
        refine lintegral_mono_ae ?_
        filter_upwards [hY_ae] with Y hY
        exact hG_disc Y hY v hv
    _ = ENNReal.ofReal C_disc * (∑ ν : M_eps, w_ν ν ^ p) *
          ∫⁻ r in I_N, ENNReal.ofReal (r ^ (d - 1)) * ‖k₀ r‖ₑ ^ p := by
        simp_rw [lintegral_const, measure_univ, mul_one]
        rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          (ENNReal.sum_lt_top.mpr fun ν _ =>
            ENNReal.rpow_lt_top_of_nonneg hp0.le (hμ_cube_fin ν.1).ne).ne),
          hI_sum_eq]
    _ ≤ ENNReal.ofReal C_disc * (unitCellNorm p μ) ^ p *
          ∫⁻ r in Ici (1 : ℝ), ENNReal.ofReal (r ^ (d - 1)) * ‖k₀ r‖ₑ ^ p :=
        mul_le_mul' (mul_le_mul' le_rfl hw_sum_le) (lintegral_mono_set hIN_sub_Ici)

private lemma outer_kernel_conv_measure_bound {d : ℕ} (hd : 3 ≤ d) {p : ℝ} (hp1 : 1 < p)
    (hp2 : p < 2)
    (hSph : DiscreteSphereBound d p)
    {χ : ℝ → ℂ} (hχ_smooth : ContDiff ℝ (∞ : WithTop ℕ∞) χ)
    (hχ_cpt : HasCompactSupport χ) (hχ_supp : tsupport χ ⊆ Ioi (0 : ℝ)) :
    ∃ C_out : ℝ, 0 < C_out ∧
      ∀ (K : Space d → ℂ),
        AEStronglyMeasurable K volume →
        (∀ x₁ x₂ : Space d, ‖x₁‖ = ‖x₂‖ → K x₁ = K x₂) →
        eLpNorm K (ENNReal.ofReal p) volume < ⊤ →
        ∀ (μ : LocallyFiniteComplexMeasure d),
          unitCellNorm p μ < ⊤ →
          eLpNorm
            (convWithMeasure
              (fun x : Space d =>
                ∫ z : Space d,
                  invFourierTransform (fun ξ : Space d => χ ‖ξ‖) (x - z) *
                    (if 1 ≤ ‖z‖ then K z else 0)) μ)
            (ENNReal.ofReal p) volume ≤
            ENNReal.ofReal C_out * eLpNorm K (ENNReal.ofReal p) volume * unitCellNorm p μ := by
  classical
  haveI : Nontrivial (Space d) :=
    ⟨⟨EuclideanSpace.single (⟨0, by omega⟩ : Fin d) (1 : ℝ), 0, fun h => by
      have h1 := congrArg (fun v : Space d => v ⟨0, by omega⟩) h; simp at h1⟩⟩
  have hp0 : 0 < p := by linarith
  have hp0_e : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  have hp_top_e : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  let q : ℝ := p / (p - 1)
  have hq1 : 1 < q := one_lt_conj_exp hp1
  have hp_le_q : p ≤ q := by dsimp only [q]; rw [le_div_iff₀ (by linarith)]; nlinarith
  obtain ⟨C_disc, hC_disc_pos, hDisc⟩ := hSph χ hχ_smooth hχ_cpt hχ_supp
  obtain ⟨hKχ_cont, C_Kχ, hCKχ_nn, hCKχ⟩ :=
    invFourierTransform_radial_continuous_and_bound hχ_smooth hχ_cpt hχ_supp
  obtain ⟨C_χ, hCχ_pos, hχ_dec_raw⟩ :=
    invFourierTransform_radial_decay (d := d) hχ_smooth hχ_cpt hχ_supp (2 * d)
  let Kχ : Space d → ℂ := invFourierTransform (fun ξ : Space d => χ ‖ξ‖)
  have hχ_dec : ∀ w : Space d, ‖Kχ w‖ ≤ C_χ * (1 + ‖w‖) ^ (-(2 * (d : ℝ))) :=
    fun w => by simpa [Nat.cast_mul, Nat.cast_ofNat] using hχ_dec_raw w
  obtain ⟨S_dec, hS_dec_pos, hS_dec_le⟩ := tsum_intVec_decay_le d
  let ω_sph : ℝ≥0∞ := (volume : Measure (Space d)).toSphere Set.univ
  have hω_pos : 0 < ω_sph := by
    rw [pos_iff_ne_zero]; intro h0
    exact (Measure.toSphere_ne_zero (μ := (volume : Measure (Space d))))
      ((Measure.measure_univ_eq_zero (μ := (volume : Measure (Space d)).toSphere)).mp h0)
  have hω_ne_top : ω_sph ≠ ⊤ := measure_ne_top _ _
  have hω_real_pos : 0 < ω_sph.toReal := ENNReal.toReal_pos hω_pos.ne' hω_ne_top
  let C_par : ℝ := (C_disc / ω_sph.toReal) ^ (1 / p)
  have hCpar_pos : 0 < C_par := Real.rpow_pos_of_pos (div_pos hC_disc_pos hω_real_pos) _
  let C_out : ℝ := (2 : ℝ) ^ d * C_par
  have hCout_pos : 0 < C_out := mul_pos (pow_pos two_pos d) hCpar_pos
  refine ⟨C_out, hCout_pos, ?_⟩
  intro K hK_meas hK_rad hK_Lp μ hμ
  haveI : IsFiniteMeasureOnCompacts μ.variation := μ.isFiniteOnCompacts
  let K₀ : Space d → ℂ := hK_meas.mk K
  have hK₀_sm : StronglyMeasurable K₀ := hK_meas.stronglyMeasurable_mk
  have hK₀_ae : K =ᵐ[volume] K₀ := hK_meas.ae_eq_mk
  have hK₀_enorm : Measurable (fun z : Space d => ‖K₀ z‖ₑ) := by
    have heq : (fun z : Space d => ‖K₀ z‖ₑ) = fun z => ENNReal.ofReal ‖K₀ z‖ :=
      funext fun z => (ofReal_norm_eq_enorm' _).symm
    rw [heq]; exact ENNReal.continuous_ofReal.measurable.comp (continuous_norm.measurable.comp hK₀_sm.measurable)
  obtain ⟨k₀, hk₀_sm, hK_eq_k₀_ae, hk₀_Lp_bound⟩ := radial_profile_of_ae_radial hd hp1 hK_meas hK_rad
  have hk₀_enorm : Measurable (fun r : ℝ => ‖k₀ r‖ₑ) := by
    have heq : (fun r : ℝ => ‖k₀ r‖ₑ) = fun r => ENNReal.ofReal ‖k₀ r‖ :=
      funext fun r => (ofReal_norm_eq_enorm' _).symm
    rw [heq]; exact ENNReal.continuous_ofReal.measurable.comp (continuous_norm.measurable.comp hk₀_sm.measurable)
  have hk₀_Lp_fin : ∫⁻ r in Ici (1 : ℝ), ENNReal.ofReal (r ^ (d - 1)) * ‖k₀ r‖ₑ ^ p < ⊤ := by
    have hK_p_ne_top : (eLpNorm K (ENNReal.ofReal p) volume) ^ p ≠ ⊤ := by
      intro h; rw [ENNReal.rpow_eq_top_iff] at h
      rcases h with ⟨_, hlt⟩ | ⟨htop, _⟩
      · linarith
      · exact hK_Lp.ne htop
    exact lt_of_le_of_lt hk₀_Lp_bound
      (ENNReal.mul_lt_top (ENNReal.inv_ne_top.mpr hω_pos.ne').lt_top hK_p_ne_top.lt_top)
  let S_out : Set (Space d) := {z : Space d | 1 ≤ ‖z‖}
  have hSout_meas : MeasurableSet S_out := measurableSet_Ici.preimage continuous_norm.measurable
  let F_out : Space d → ℂ := fun w =>
    ∫ z : Space d, Kχ (w - z) * (if 1 ≤ ‖z‖ then K z else 0)
  have hFout_eq : F_out = fun w : Space d =>
      ∫ z : Space d, Kχ (w - z) * S_out.indicator K₀ z := by
    funext w
    refine integral_congr_ae ?_
    filter_upwards [hK₀_ae] with z hz
    by_cases hge : 1 ≤ ‖z‖
    · have hmem : z ∈ S_out := hge
      simp [Set.indicator_of_mem hmem, hge, hz]
    · have hnot : z ∉ S_out := hge
      simp [Set.indicator_of_notMem hnot, hge]
  have hFout_sm : StronglyMeasurable F_out := by
    rw [hFout_eq]
    exact ((hKχ_cont.comp (continuous_fst.sub continuous_snd)).stronglyMeasurable.mul
      ((hK₀_sm.indicator hSout_meas).comp_measurable measurable_snd)).integral_prod_right'
  have hconv_out_sm : StronglyMeasurable (convWithMeasure F_out μ) :=
    ((hFout_sm.comp_measurable (continuous_fst.sub continuous_snd).measurable).mul
      (μ.measurable_density.stronglyMeasurable.comp_measurable measurable_snd)).integral_prod_right'
  -- Fubini / `L¹` integrability bound for every `x` and `y` (using `p < 2`).
  let a_dec : (Fin d → ℤ) → ℝ≥0∞ := fun l => ENNReal.ofReal ((1 + ‖intVec d l‖) ^ (-(2 * (d : ℝ))))
  let b_K : (Fin d → ℤ) → ℝ≥0∞ := fun k => ∫⁻ z in unitCube d k, ‖K₀ z‖ₑ
  have hbK_lp : (∑' k : Fin d → ℤ, b_K k ^ p) ^ (1 / p) ≤ eLpNorm K (ENNReal.ofReal p) volume := by
    have hcube_le : ∀ k : Fin d → ℤ, b_K k ^ p ≤ ∫⁻ z in unitCube d k, ‖K₀ z‖ₑ ^ p := fun k =>
      lintegral_rpow_le_of_measure_le_one (by rw [Measure.restrict_apply_univ, volume_unitCube k]) hp1
        hK₀_enorm.aemeasurable
    have hsum : ∑' k : Fin d → ℤ, b_K k ^ p ≤ ∫⁻ z : Space d, ‖K₀ z‖ₑ ^ p := by
      rw [lintegral_eq_tsum_unitCube _ volume]; exact tsum_le_tsum hcube_le
    have hLp_eq : (∫⁻ z : Space d, ‖K₀ z‖ₑ ^ p) ^ (1 / p) = eLpNorm K (ENNReal.ofReal p) volume := by
      rw [eLpNorm_congr_ae hK₀_ae, eLpNorm_eq_eLpNorm' hp0_e hp_top_e hK₀_sm.aestronglyMeasurable,
          ENNReal.toReal_ofReal hp0.le]; rfl
    rw [← hLp_eq]; exact ENNReal.rpow_le_rpow hsum (by positivity)
  have ha_q_le : ∑' l : Fin d → ℤ, a_dec l ^ q ≤ ENNReal.ofReal S_dec := by
    refine le_trans (tsum_le_tsum fun l => ?_) hS_dec_le
    have hr_pos : 0 < (1 + ‖intVec d l‖) ^ (-(2 * (d : ℝ))) := Real.rpow_pos_of_pos (by positivity) _
    have hr_le1 : (1 + ‖intVec d l‖) ^ (-(2 * (d : ℝ))) ≤ 1 := by
      have h1 : (1 : ℝ) ≤ 1 + ‖intVec d l‖ := by linarith [norm_nonneg (intVec d l)]
      calc (1 + ‖intVec d l‖) ^ (-(2 * (d : ℝ)))
          ≤ (1 : ℝ) ^ (-(2 * (d : ℝ))) :=
            Real.rpow_le_rpow_of_nonpos zero_lt_one h1 (neg_nonpos.mpr (by positivity))
        _ = 1 := Real.one_rpow _
    dsimp only [a_dec]; rw [ENNReal.ofReal_rpow_of_pos hr_pos]
    refine ENNReal.ofReal_le_ofReal ?_
    calc ((1 + ‖intVec d l‖) ^ (-(2 * (d : ℝ)))) ^ q
        ≤ ((1 + ‖intVec d l‖) ^ (-(2 * (d : ℝ)))) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge hr_pos hr_le1 hq1.le
      _ = (1 + ‖intVec d l‖) ^ (-(2 * (d : ℝ))) := Real.rpow_one _
  have hfin_w : ∀ w : Space d, ∫⁻ z : Space d, ‖Kχ (w - z) * K₀ z‖ₑ < ⊤ := by
    intro w
    let m_w : Fin d → ℤ := fun i => ⌊w i⌋
    have hw_mem : w ∈ unitCube d m_w := fun i => ⟨Int.floor_le (w i), Int.lt_floor_add_one (w i)⟩
    let K_2 : ℝ := (1 + 2 * Real.sqrt d) ^ (2 * (d : ℝ))
    have hK2_pos : 0 < K_2 := Real.rpow_pos_of_pos (by positivity) _
    have hle_sum : ∫⁻ z : Space d, ‖Kχ (w - z) * K₀ z‖ₑ ≤
        ENNReal.ofReal (C_χ * K_2) * ∑' k : Fin d → ℤ, b_K k * a_dec (m_w - k) := by
      rw [lintegral_eq_tsum_unitCube _ volume, ← ENNReal.tsum_mul_left]
      refine tsum_le_tsum fun k => ?_
      calc ∫⁻ z in unitCube d k, ‖Kχ (w - z) * K₀ z‖ₑ
          ≤ ∫⁻ z in unitCube d k, ENNReal.ofReal (C_χ * K_2) * a_dec (m_w - k) * ‖K₀ z‖ₑ := by
            refine setLIntegral_mono_ae' (measurableSet_unitCube d k) (ae_of_all _ fun z hz => ?_)
            rw [← ofReal_norm_eq_enorm', norm_mul, ENNReal.ofReal_mul (norm_nonneg _),
                ofReal_norm_eq_enorm', ofReal_norm_eq_enorm']
            refine mul_le_mul' ?_ le_rfl
            have htri : intVec d (m_w - k) = (intVec d m_w - w) + (w - z) + (z - intVec d k) := by
              have h1 : intVec d (m_w - k) = intVec d m_w - intVec d k := by ext i; simp [intVec_apply]
              rw [h1]; abel
            have hdist : 1 + ‖intVec d (m_w - k)‖ ≤ (1 + 2 * Real.sqrt d) * (1 + ‖w - z‖) := by
              have hn1 : ‖intVec d m_w - w‖ ≤ Real.sqrt d := by
                rw [norm_sub_rev]; exact norm_sub_intVec_le_of_unitCube hw_mem
              have hn2 : ‖z - intVec d k‖ ≤ Real.sqrt d := norm_sub_intVec_le_of_unitCube hz
              have hnorm : ‖intVec d (m_w - k)‖ ≤ 2 * Real.sqrt d + ‖w - z‖ := by
                calc ‖intVec d (m_w - k)‖
                    = ‖(intVec d m_w - w) + (w - z) + (z - intVec d k)‖ := by rw [htri]
                  _ ≤ ‖(intVec d m_w - w) + (w - z)‖ + ‖z - intVec d k‖ := norm_add_le _ _
                  _ ≤ (‖intVec d m_w - w‖ + ‖w - z‖) + ‖z - intVec d k‖ :=
                      add_le_add (norm_add_le _ _) le_rfl
                  _ ≤ 2 * Real.sqrt d + ‖w - z‖ := by linarith
              nlinarith [Real.sqrt_nonneg d, norm_nonneg (w - z)]
            have hdec := rpow_neg_two_d_le_of_le_mul (d := d)
              (by positivity) (by positivity) (by positivity) hdist
            rw [← ofReal_norm_eq_enorm', ← ENNReal.ofReal_mul (mul_nonneg hCχ_pos.le hK2_pos.le)]
            refine ENNReal.ofReal_le_ofReal ?_
            calc ‖Kχ (w - z)‖
                ≤ C_χ * (1 + ‖w - z‖) ^ (-(2 * (d : ℝ))) := hχ_dec (w - z)
              _ ≤ C_χ * (K_2 * (1 + ‖intVec d (m_w - k)‖) ^ (-(2 * (d : ℝ)))) :=
                  mul_le_mul_of_nonneg_left hdec hCχ_pos.le
              _ = (C_χ * K_2) * (1 + ‖intVec d (m_w - k)‖) ^ (-(2 * (d : ℝ))) := by ring
        _ = ENNReal.ofReal (C_χ * K_2) * (b_K k * a_dec (m_w - k)) := by
            rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)]
            ring
    have hhold := tsum_holder_le hp1 b_K (fun k => a_dec (m_w - k))
    have hshift_aq : ∑' k : Fin d → ℤ, a_dec (m_w - k) ^ q = ∑' l : Fin d → ℤ, a_dec l ^ q :=
      (Equiv.subLeft m_w).tsum_eq (fun l => a_dec l ^ q)
    rw [hshift_aq] at hhold
    have hS_rpow_lt : (ENNReal.ofReal S_dec) ^ (1 / q) < ⊤ := by
      rw [ENNReal.ofReal_rpow_of_pos hS_dec_pos]; exact ENNReal.ofReal_lt_top
    exact lt_of_le_of_lt hle_sum
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (lt_of_le_of_lt (le_trans hhold (mul_le_mul' hbK_lp (ENNReal.rpow_le_rpow ha_q_le (by positivity))))
          (ENNReal.mul_lt_top hK_Lp hS_rpow_lt)))
  have hFout_polar : ∀ (x y : Space d),
      F_out (x - y) = ∫ r in Ici (1 : ℝ), k₀ r * smoothedSphereMeasure χ (y, r) x := by
    intro x y
    let g_xy : Space d → ℂ := fun z => Kχ (x - y - z) * S_out.indicator (fun z => k₀ ‖z‖) z
    have hK₀_eq_k₀_ae : K₀ =ᵐ[volume] fun z : Space d => k₀ ‖z‖ := hK₀_ae.symm.trans hK_eq_k₀_ae
    have hg_int : Integrable g_xy volume := by
      have hg_sm : StronglyMeasurable g_xy :=
        (hKχ_cont.comp (continuous_const.sub continuous_id)).stronglyMeasurable.mul
          ((hk₀_sm.comp_measurable continuous_norm.measurable).indicator hSout_meas)
      refine ⟨hg_sm.aestronglyMeasurable, ?_⟩
      show ∫⁻ z : Space d, ‖g_xy z‖ₑ < ⊤
      refine lt_of_le_of_lt ?_ (hfin_w (x - y))
      have hae_le : (fun z : Space d => ‖g_xy z‖ₑ) ≤ᵐ[volume] fun z => ‖Kχ (x - y - z) * K₀ z‖ₑ := by
        filter_upwards [hK₀_eq_k₀_ae] with z hz
        dsimp only [g_xy]
        by_cases hge : z ∈ S_out
        · rw [Set.indicator_of_mem hge, ← hz]
        · rw [Set.indicator_of_notMem hge, mul_zero, enorm_zero]; exact bot_le
      exact lintegral_mono_ae hae_le
    have hF_eq_g : F_out (x - y) = ∫ z : Space d, g_xy z := by
      rw [hFout_eq]
      refine integral_congr_ae ?_
      filter_upwards [hK₀_eq_k₀_ae] with z hz
      by_cases hge : z ∈ S_out
      · simp [g_xy, Set.indicator_of_mem hge, hz]
      · simp [g_xy, Set.indicator_of_notMem hge]
    rw [hF_eq_g, polar_integral_eq hd hg_int, ← integral_indicator measurableSet_Ioi,
        ← integral_indicator measurableSet_Ici]
    refine integral_congr_ae (ae_of_all _ fun r => ?_)
    by_cases hr1 : 1 ≤ r
    · have hr0 : 0 < r := lt_of_lt_of_le zero_lt_one hr1
      have hmem0 : r ∈ Ioi (0 : ℝ) := hr0
      have hmem1 : r ∈ Ici (1 : ℝ) := hr1
      rw [Set.indicator_of_mem hmem0, Set.indicator_of_mem hmem1]
      have hinner : (∫ u : Metric.sphere (0 : Space d) 1, g_xy (r • (u : Space d))
          ∂(volume : Measure (Space d)).toSphere) =
          k₀ r * ∫ u : Metric.sphere (0 : Space d) 1, Kχ (x - y - r • (u : Space d))
            ∂(volume : Measure (Space d)).toSphere := by
        rw [← integral_const_mul]
        congr 1; funext u
        have hnorm_ru : ‖r • (u : Space d)‖ = r := by
          rw [norm_smul, Real.norm_of_nonneg hr0.le, norm_eq_of_mem_sphere u, mul_one]
        have hmem : r • (u : Space d) ∈ S_out := by simpa [S_out, hnorm_ru] using hr1
        simp only [g_xy, Set.indicator_of_mem hmem, hnorm_ru, mul_comm]
      rw [hinner, smoothedSphereMeasure_eq_sphere_integral hχ_smooth hχ_cpt hχ_supp (P := (y, r)) hr0.le x]
      simp only [Complex.real_smul, Kχ]; ring
    · have hnot1 : r ∉ Ici (1 : ℝ) := hr1
      rw [Set.indicator_of_notMem hnot1]
      by_cases hr0 : 0 < r
      · have hmem0 : r ∈ Ioi (0 : ℝ) := hr0
        rw [Set.indicator_of_mem hmem0]
        have hzero : (fun u : Metric.sphere (0 : Space d) 1 => g_xy (r • (u : Space d))) = fun _ => 0 := by
          funext u
          have hnorm_ru : ‖r • (u : Space d)‖ = r := by
            rw [norm_smul, Real.norm_of_nonneg hr0.le, norm_eq_of_mem_sphere u, mul_one]
          have hnot : r • (u : Space d) ∉ S_out := by simpa [S_out, hnorm_ru] using hr1
          simp [g_xy, Set.indicator_of_notMem hnot]
        rw [hzero, integral_zero, smul_zero]
      · have hnot0 : r ∉ Ioi (0 : ℝ) := hr0
        rw [Set.indicator_of_notMem hnot0]
  have hfin_outer : ∀ x : Space d,
      ∫⁻ y : Space d, (∫⁻ z : Space d, ‖Kχ (x - y - z)‖ₑ * ‖K₀ z‖ₑ) ∂μ.variation < ⊤ := by
    intro x
    let m_x : Fin d → ℤ := fun i => ⌊x i⌋
    have hx_mem : x ∈ unitCube d m_x := fun i => ⟨Int.floor_le (x i), Int.lt_floor_add_one (x i)⟩
    let K_3 : ℝ := (1 + 3 * Real.sqrt d) ^ (2 * (d : ℝ))
    have hK3_pos : 0 < K_3 := Real.rpow_pos_of_pos (by positivity) _
    let c_μ : (Fin d → ℤ) → ℝ≥0∞ := fun ν => μ.variation (unitCube d ν)
    have hstep1 :
        ∫⁻ y : Space d, (∫⁻ z : Space d, ‖Kχ (x - y - z)‖ₑ * ‖K₀ z‖ₑ) ∂μ.variation ≤
          ENNReal.ofReal (C_χ * K_3) *
            ∑' ν : Fin d → ℤ, (∑' k : Fin d → ℤ, a_dec ((m_x - ν) - k) * b_K k) * c_μ ν := by
      rw [lintegral_eq_tsum_unitCube _ μ.variation, ← ENNReal.tsum_mul_left]
      refine tsum_le_tsum fun ν => ?_
      have hinner_y : ∀ y ∈ unitCube d ν,
          ∫⁻ z : Space d, ‖Kχ (x - y - z)‖ₑ * ‖K₀ z‖ₑ ≤
            ENNReal.ofReal (C_χ * K_3) * ∑' k : Fin d → ℤ, a_dec ((m_x - ν) - k) * b_K k := by
        intro y hy
        rw [lintegral_eq_tsum_unitCube _ volume, ← ENNReal.tsum_mul_left]
        refine tsum_le_tsum fun k => ?_
        calc ∫⁻ z in unitCube d k, ‖Kχ (x - y - z)‖ₑ * ‖K₀ z‖ₑ
            ≤ ∫⁻ z in unitCube d k, ENNReal.ofReal (C_χ * K_3) * a_dec ((m_x - ν) - k) * ‖K₀ z‖ₑ := by
              refine setLIntegral_mono_ae' (measurableSet_unitCube d k) (ae_of_all _ fun z hz => ?_)
              refine mul_le_mul' ?_ le_rfl
              rw [← ofReal_norm_eq_enorm']
              have htri : intVec d ((m_x - ν) - k) =
                  (intVec d m_x - x) + (x - y - z) + (y - intVec d ν) + (z - intVec d k) := by
                have h1 : intVec d ((m_x - ν) - k) = intVec d m_x - intVec d ν - intVec d k := by
                  ext i; simp [intVec_apply]
                rw [h1]; abel
              have hdist : 1 + ‖intVec d ((m_x - ν) - k)‖ ≤
                  (1 + 3 * Real.sqrt d) * (1 + ‖x - y - z‖) := by
                have hn1 : ‖intVec d m_x - x‖ ≤ Real.sqrt d := by
                  rw [norm_sub_rev]; exact norm_sub_intVec_le_of_unitCube hx_mem
                have hn2 : ‖y - intVec d ν‖ ≤ Real.sqrt d := norm_sub_intVec_le_of_unitCube hy
                have hn3 : ‖z - intVec d k‖ ≤ Real.sqrt d := norm_sub_intVec_le_of_unitCube hz
                have hnorm : ‖intVec d ((m_x - ν) - k)‖ ≤ 3 * Real.sqrt d + ‖x - y - z‖ := by
                  calc ‖intVec d ((m_x - ν) - k)‖
                      = ‖(intVec d m_x - x) + (x - y - z) + (y - intVec d ν) + (z - intVec d k)‖ := by rw [htri]
                    _ ≤ ‖(intVec d m_x - x) + (x - y - z) + (y - intVec d ν)‖ + ‖z - intVec d k‖ := norm_add_le _ _
                    _ ≤ (‖(intVec d m_x - x) + (x - y - z)‖ + ‖y - intVec d ν‖) + ‖z - intVec d k‖ :=
                        add_le_add (norm_add_le _ _) le_rfl
                    _ ≤ ((‖intVec d m_x - x‖ + ‖x - y - z‖) + ‖y - intVec d ν‖) + ‖z - intVec d k‖ :=
                        add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl
                    _ ≤ 3 * Real.sqrt d + ‖x - y - z‖ := by linarith
                nlinarith [Real.sqrt_nonneg d, norm_nonneg (x - y - z)]
              have hdec := rpow_neg_two_d_le_of_le_mul (d := d)
                (by positivity) (by positivity) (by positivity) hdist
              rw [← ENNReal.ofReal_mul (mul_nonneg hCχ_pos.le hK3_pos.le)]
              refine ENNReal.ofReal_le_ofReal ?_
              calc ‖Kχ (x - y - z)‖
                  ≤ C_χ * (1 + ‖x - y - z‖) ^ (-(2 * (d : ℝ))) := hχ_dec (x - y - z)
                _ ≤ C_χ * (K_3 * (1 + ‖intVec d ((m_x - ν) - k)‖) ^ (-(2 * (d : ℝ)))) :=
                    mul_le_mul_of_nonneg_left hdec hCχ_pos.le
                _ = (C_χ * K_3) * (1 + ‖intVec d ((m_x - ν) - k)‖) ^ (-(2 * (d : ℝ))) := by ring
          _ = ENNReal.ofReal (C_χ * K_3) * (a_dec ((m_x - ν) - k) * b_K k) := by
              rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top),
                  mul_assoc]
      calc ∫⁻ y in unitCube d ν, (∫⁻ z : Space d, ‖Kχ (x - y - z)‖ₑ * ‖K₀ z‖ₑ) ∂μ.variation
          ≤ ∫⁻ _ in unitCube d ν,
              ENNReal.ofReal (C_χ * K_3) * ∑' k : Fin d → ℤ, a_dec ((m_x - ν) - k) * b_K k ∂μ.variation :=
            setLIntegral_mono_ae' (measurableSet_unitCube d ν) (ae_of_all _ hinner_y)
        _ = ENNReal.ofReal (C_χ * K_3) * ((∑' k : Fin d → ℤ, a_dec ((m_x - ν) - k) * b_K k) * c_μ ν) := by
            rw [lintegral_const, Measure.restrict_apply_univ, mul_assoc]
    have hhold := tsum_holder_le hp1 (fun ν => ∑' k : Fin d → ℤ, a_dec ((m_x - ν) - k) * b_K k) c_μ
    have hshift_ab :
        (∑' ν : Fin d → ℤ, (∑' k : Fin d → ℤ, a_dec ((m_x - ν) - k) * b_K k) ^ p) ^ (1 / p) =
          (∑' ν' : Fin d → ℤ, (∑' k : Fin d → ℤ, a_dec (ν' - k) * b_K k) ^ p) ^ (1 / p) := by
      congr 1; exact (Equiv.subLeft m_x).tsum_eq (fun ν' => (∑' k : Fin d → ℤ, a_dec (ν' - k) * b_K k) ^ p)
    rw [hshift_ab] at hhold
    have hfirst_lt : (∑' ν' : Fin d → ℤ, (∑' k : Fin d → ℤ, a_dec (ν' - k) * b_K k) ^ p) ^ (1 / p) < ⊤ :=
      lt_of_le_of_lt (le_trans (discrete_young_tsum_le hp1 a_dec b_K) (mul_le_mul' hS_dec_le hbK_lp))
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hK_Lp)
    have hsecond_lt : (∑' ν : Fin d → ℤ, c_μ ν ^ q) ^ (1 / q) < ⊤ :=
      lt_of_le_of_lt (unitCellNorm_le_of_le hp0 hp_le_q μ) hμ
    exact lt_of_le_of_lt hstep1
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (lt_of_le_of_lt hhold (ENNReal.mul_lt_top hfirst_lt hsecond_lt)))
  have hμ_cube_fin : ∀ ν : Fin d → ℤ, μ.variation (unitCube d ν) < ⊤ := by
    intro ν; by_contra h; rw [not_lt, top_le_iff] at h
    have hle : (μ.variation (unitCube d ν)) ^ p ≤ (unitCellNorm p μ) ^ p := by
      unfold unitCellNorm; rw [one_div, ENNReal.rpow_inv_rpow hp0.ne']
      exact ENNReal.le_tsum (f := fun ν => (μ.variation (unitCube d ν)) ^ p) ν
    rw [h, ENNReal.top_rpow_of_pos hp0, top_le_iff] at hle
    have hμp_ne : (unitCellNorm p μ) ^ p ≠ ⊤ := by
      intro ht; rw [ENNReal.rpow_eq_top_iff] at ht
      rcases ht with ⟨_, hlt⟩ | ⟨htop, _⟩
      · linarith
      · exact hμ.ne htop
    exact hμp_ne hle
  let M_N : ℕ → Finset (Fin d → ℤ) := fun N =>
    Fintype.piFinset fun _ : Fin d => Finset.Icc (-(N : ℤ)) (N : ℤ)
  let I_N : ℕ → Set ℝ := fun N => ⋃ n ∈ Finset.Icc 1 N, Ico (n : ℝ) ((n : ℝ) + 1)
  have hIN_meas : ∀ N : ℕ, MeasurableSet (I_N N) := fun N =>
    Finset.measurableSet_biUnion _ fun _ _ => measurableSet_Ico
  have hIN_sub_Ici : ∀ N : ℕ, I_N N ⊆ Ici (1 : ℝ) := fun N r hr => by
    simp only [I_N, Set.mem_iUnion, exists_prop, Finset.mem_Icc, Set.mem_Ico] at hr
    rcases hr with ⟨n, ⟨hn1, _⟩, hr1, _⟩
    have hn1' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    exact le_trans hn1' hr1
  have hIN_fin : ∀ N : ℕ, volume (I_N N) < ⊤ := fun N =>
    lt_of_le_of_lt (measure_biUnion_finset_le _ _)
      (ENNReal.sum_lt_top.mpr fun _ _ => by rw [Real.volume_Ico]; exact ENNReal.ofReal_lt_top)
  have hk₀_int_IN : ∀ N : ℕ, IntegrableOn k₀ (I_N N) volume := by
    intro N; refine ⟨hk₀_sm.aestronglyMeasurable, ?_⟩
    show ∫⁻ r in I_N N, ‖k₀ r‖ₑ < ⊤
    have hpt : ∀ r ∈ I_N N, ‖k₀ r‖ₑ ≤ 1 + ENNReal.ofReal (r ^ (d - 1)) * ‖k₀ r‖ₑ ^ p := by
      intro r hr
      have hr1 : 1 ≤ r := hIN_sub_Ici N hr
      have hpow1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (r ^ (d - 1)) := by
        rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (one_le_pow₀ hr1)
      by_cases hle1 : ‖k₀ r‖ₑ ≤ 1
      · exact hle1.trans le_self_add
      · have hgt1 : 1 ≤ ‖k₀ r‖ₑ := le_of_not_ge hle1
        have hpow : ‖k₀ r‖ₑ ≤ ‖k₀ r‖ₑ ^ p := by
          calc ‖k₀ r‖ₑ = ‖k₀ r‖ₑ ^ (1 : ℝ) := (ENNReal.rpow_one _).symm
            _ ≤ ‖k₀ r‖ₑ ^ p := ENNReal.rpow_le_rpow_of_exponent_le hgt1 hp1.le
        exact le_add_left (hpow.trans (by simpa using mul_le_mul' hpow1 (le_refl (‖k₀ r‖ₑ ^ p))))
    calc ∫⁻ r in I_N N, ‖k₀ r‖ₑ
        ≤ ∫⁻ r in I_N N, (1 + ENNReal.ofReal (r ^ (d - 1)) * ‖k₀ r‖ₑ ^ p) :=
          setLIntegral_mono_ae' (hIN_meas N) (ae_of_all _ hpt)
      _ = volume (I_N N) + ∫⁻ r in I_N N, ENNReal.ofReal (r ^ (d - 1)) * ‖k₀ r‖ₑ ^ p := by
          rw [lintegral_add_left measurable_const, lintegral_const, Measure.restrict_apply_univ, one_mul]
      _ ≤ volume (I_N N) + ∫⁻ r in Ici (1 : ℝ), ENNReal.ofReal (r ^ (d - 1)) * ‖k₀ r‖ₑ ^ p :=
          add_le_add le_rfl (lintegral_mono_set (hIN_sub_Ici N))
      _ < ⊤ := ENNReal.add_lt_top.mpr ⟨hIN_fin N, hk₀_Lp_fin⟩
  let Sm1 : Param d → Space d → ℂ := fun P x =>
    ((max 1 P.2) ^ (d - 1)) •
      ∫ u : Metric.sphere (0 : Space d) 1,
        Kχ (x - P.1 - (max 1 P.2) • (u : Space d))
        ∂(volume : Measure (Space d)).toSphere
  have hSm1_cont : Continuous (fun q : Param d × Space d => Sm1 q.1 q.2) := by
    have hmap : Continuous (fun q : Param d × Space d => ((q.1.1, max 1 q.1.2), q.2)) :=
      ((continuous_fst.comp continuous_fst).prodMk
        (continuous_const.max (continuous_snd.comp continuous_fst))).prodMk continuous_snd
    exact (smoothedSphereMeasure_formula_continuous hχ_smooth hχ_cpt hχ_supp).comp hmap
  have hSm_eq_ge1 : ∀ (y : Space d) (r : ℝ), 1 ≤ r → ∀ x : Space d,
      smoothedSphereMeasure χ (y, r) x = Sm1 (y, r) x := fun y r hr x => by
    dsimp only [Sm1]; rw [max_eq_right hr]
    exact smoothedSphereMeasure_eq_sphere_integral hχ_smooth hχ_cpt hχ_supp (by linarith) x
  have hSm_bdd_N : ∀ (N : ℕ) (y : Space d) (r : ℝ), r ∈ I_N N → ∀ x : Space d,
      ‖smoothedSphereMeasure χ (y, r) x‖ ≤ ((N : ℝ) + 1) ^ (d - 1) * ω_sph.toReal * C_Kχ := by
    intro N y r hr x
    have hr1 : 1 ≤ r := hIN_sub_Ici N hr
    have hr_le : r ≤ (N : ℝ) + 1 := by
      simp only [I_N, Set.mem_iUnion, exists_prop, Finset.mem_Icc, Set.mem_Ico] at hr
      rcases hr with ⟨n, ⟨_, hnN⟩, _, hr2⟩
      have hnN' : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast hnN
      linarith
    rw [smoothedSphereMeasure_eq_sphere_integral hχ_smooth hχ_cpt hχ_supp (by linarith) x,
        norm_smul, Real.norm_of_nonneg (pow_nonneg (by linarith) _)]
    have hint_le : ‖∫ u : Metric.sphere (0 : Space d) 1, Kχ (x - y - r • (u : Space d))
        ∂(volume : Measure (Space d)).toSphere‖ ≤ ω_sph.toReal * C_Kχ := by
      calc _ ≤ ∫ u : Metric.sphere (0 : Space d) 1, ‖Kχ (x - y - r • (u : Space d))‖
            ∂(volume : Measure (Space d)).toSphere := norm_integral_le_integral_norm _
        _ ≤ ∫ _ : Metric.sphere (0 : Space d) 1, C_Kχ ∂(volume : Measure (Space d)).toSphere :=
            integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) (integrable_const _)
              (ae_of_all _ fun u => hCKχ _)
        _ = ω_sph.toReal * C_Kχ := by rw [integral_const, smul_eq_mul]; rfl
    calc r ^ (d - 1) * ‖∫ u : Metric.sphere (0 : Space d) 1, Kχ (x - y - r • (u : Space d))
            ∂(volume : Measure (Space d)).toSphere‖
        ≤ ((N : ℝ) + 1) ^ (d - 1) * (ω_sph.toReal * C_Kχ) :=
          mul_le_mul (pow_le_pow_left₀ (by linarith) hr_le _) hint_le (norm_nonneg _) (by positivity)
      _ = ((N : ℝ) + 1) ^ (d - 1) * ω_sph.toReal * C_Kχ := by ring
  let H_N : ℕ → Space d → ℂ := fun N x =>
    ∫ y in ⋃ ν ∈ M_N N, unitCube d ν,
      (∫ r in I_N N, k₀ r * smoothedSphereMeasure χ (y, r) x) * μ.density y ∂μ.variation
  have hHN_bound_and_sm : ∀ N : ℕ,
      StronglyMeasurable (H_N N) ∧
      eLpNorm (H_N N) (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal C_out * eLpNorm K (ENNReal.ofReal p) volume * unitCellNorm p μ := by
    intro N
    let M_Nε : (Fin d → Bool) → Finset (Fin d → ℤ) := fun ε =>
      (M_N N).filter (fun ν => ∀ i : Fin d, decide (ν i % 2 = 0) = ε i)
    let H_eps : (Fin d → Bool) → Space d → ℂ := fun ε x =>
      ∑ ν ∈ M_Nε ε, ∫ y in unitCube d ν,
        (∫ r in I_N N, k₀ r * smoothedSphereMeasure χ (y, r) x) * μ.density y ∂μ.variation
    have hHN_eq_sum : H_N N = fun x : Space d => ∑ ε : Fin d → Bool, H_eps ε x := by
      funext x
      have hInt_cube : ∀ ν ∈ M_N N, IntegrableOn
          (fun y : Space d => (∫ r in I_N N, k₀ r * smoothedSphereMeasure χ (y, r) x) * μ.density y)
          (unitCube d ν) μ.variation := by
        intro ν _
        have hcont_sm : Continuous (fun q : Space d × ℝ => Sm1 (q.1, q.2) x) :=
          hSm1_cont.comp ((continuous_fst.prodMk continuous_snd).prodMk continuous_const)
        have hsm_int : StronglyMeasurable (fun y : Space d =>
            ∫ r in I_N N, k₀ r * smoothedSphereMeasure χ (y, r) x) := by
          have heq : (fun y : Space d => ∫ r in I_N N, k₀ r * smoothedSphereMeasure χ (y, r) x) =
              fun y => ∫ r in I_N N, k₀ r * Sm1 (y, r) x := by
            funext y; exact setIntegral_congr_fun (hIN_meas N) fun r hr => by rw [hSm_eq_ge1 y r (hIN_sub_Ici N hr) x]
          rw [heq]; exact ((hk₀_sm.comp_measurable measurable_snd).mul hcont_sm.stronglyMeasurable).integral_prod_right'
        let hC_int : ℝ := ((N : ℝ) + 1) ^ (d - 1) * ω_sph.toReal * C_Kχ * ∫ r in I_N N, ‖k₀ r‖
        refine (integrableOn_const (hs := (hμ_cube_fin ν).ne) (C := hC_int)).mono'
          (hsm_int.mul μ.measurable_density.stronglyMeasurable).aestronglyMeasurable ?_
        filter_upwards with y
        rw [norm_mul, μ.norm_density y, mul_one]
        calc ‖∫ r in I_N N, k₀ r * smoothedSphereMeasure χ (y, r) x‖
            ≤ ∫ r in I_N N, ‖k₀ r * smoothedSphereMeasure χ (y, r) x‖ := norm_integral_le_integral_norm _
          _ ≤ ∫ r in I_N N, (((N : ℝ) + 1) ^ (d - 1) * ω_sph.toReal * C_Kχ) * ‖k₀ r‖ := by
              refine setIntegral_mono_on ?_ ((hk₀_int_IN N).norm.const_mul _) (hIN_meas N) fun r hr => ?_
              · refine ((hk₀_int_IN N).norm.const_mul (((N : ℝ) + 1) ^ (d - 1) * ω_sph.toReal * C_Kχ)).mono' ?_ ?_
                · have hcont_y : Continuous (fun r : ℝ => Sm1 (y, r) x) :=
                    hSm1_cont.comp ((continuous_const.prodMk continuous_id).prodMk continuous_const)
                  refine (hk₀_sm.mul hcont_y.stronglyMeasurable).norm.aestronglyMeasurable.congr ?_
                  filter_upwards [ae_restrict_mem (hIN_meas N)] with r hr
                  rw [hSm_eq_ge1 y r (hIN_sub_Ici N hr) x]; rfl
                · filter_upwards [ae_restrict_mem (hIN_meas N)] with r hr
                  rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul, mul_comm]
                  exact mul_le_mul_of_nonneg_right (hSm_bdd_N N y r hr x) (norm_nonneg _)
              · rw [norm_mul, mul_comm]
                exact mul_le_mul_of_nonneg_right (hSm_bdd_N N y r hr x) (norm_nonneg _)
          _ = hC_int := by rw [integral_const_mul]
      have hsplit1 : H_N N x = ∑ ν ∈ M_N N, ∫ y in unitCube d ν,
          (∫ r in I_N N, k₀ r * smoothedSphereMeasure χ (y, r) x) * μ.density y ∂μ.variation :=
        (setIntegral_biUnion_finset_aux (M_N N) (unitCube_pairwiseDisjoint d)
          (fun ν _ => measurableSet_unitCube d ν) hInt_cube).2
      rw [hsplit1]
      have hbiUnion : M_N N = Finset.biUnion Finset.univ M_Nε := by
        ext ν; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, M_Nε, Finset.mem_filter]
        exact ⟨fun h => ⟨fun i => decide (ν i % 2 = 0), h, fun _ => rfl⟩, fun ⟨_, h, _⟩ => h⟩
      have hdisj_eps : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin d → Bool))) M_Nε := by
        intro ε₁ _ ε₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
        intro ν h1 h2; apply hne; funext i
        rw [← (Finset.mem_filter.mp h1).2 i, (Finset.mem_filter.mp h2).2 i]
      conv_lhs => rw [hbiUnion]
      exact Finset.sum_biUnion hdisj_eps
    have hHeps_prop : ∀ ε : Fin d → Bool,
        StronglyMeasurable (H_eps ε) ∧
        eLpNorm (H_eps ε) (ENNReal.ofReal p) volume ≤
          ENNReal.ofReal C_par * eLpNorm K (ENNReal.ofReal p) volume * unitCellNorm p μ := by
      intro ε
      have hpar_ε : ∀ ν₁ ∈ M_Nε ε, ∀ ν₂ ∈ M_Nε ε, ∀ i : Fin d, ν₁ i % 2 = ν₂ i % 2 := by
        intro ν₁ h1 ν₂ h2 i
        have he1 := (Finset.mem_filter.mp h1).2 i
        have he2 := (Finset.mem_filter.mp h2).2 i
        have hiff : (ν₁ i % 2 = 0) ↔ (ν₂ i % 2 = 0) := by
          simpa using congrArg (· = true) (he1.trans he2.symm)
        rcases Int.emod_two_eq_zero_or_one (ν₁ i) with hm1 | hm1 <;>
        rcases Int.emod_two_eq_zero_or_one (ν₂ i) with hm2 | hm2 <;> simp_all <;> omega
      obtain ⟨hsm_ε, hlint_ε⟩ := outer_conv_parity_bound hd hp1 hχ_smooth hχ_cpt hχ_supp
        hC_disc_pos hDisc k₀ hk₀_sm hk₀_Lp_fin μ hμ_cube_fin N (M_Nε ε) hpar_ε
      refine ⟨hsm_ε, ?_⟩
      rw [eLpNorm_eq_eLpNorm' hp0_e hp_top_e hsm_ε.aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le]
      have hlint_bound : ∫⁻ x : Space d, ‖H_eps ε x‖ₑ ^ p ≤
          ENNReal.ofReal C_disc * (unitCellNorm p μ) ^ p *
            (ω_sph⁻¹ * (eLpNorm K (ENNReal.ofReal p) volume) ^ p) :=
        hlint_ε.trans (mul_le_mul' le_rfl hk₀_Lp_bound)
      calc (∫⁻ x : Space d, ‖H_eps ε x‖ₑ ^ p) ^ (1 / p)
          ≤ (ENNReal.ofReal C_disc * (unitCellNorm p μ) ^ p *
              (ω_sph⁻¹ * (eLpNorm K (ENNReal.ofReal p) volume) ^ p)) ^ (1 / p) :=
            ENNReal.rpow_le_rpow hlint_bound (by positivity)
        _ = (ENNReal.ofReal C_disc * ω_sph⁻¹) ^ (1 / p) *
              eLpNorm K (ENNReal.ofReal p) volume * unitCellNorm p μ := by
            have hrearr : ENNReal.ofReal C_disc * (unitCellNorm p μ) ^ p *
                (ω_sph⁻¹ * (eLpNorm K (ENNReal.ofReal p) volume) ^ p) =
                (ENNReal.ofReal C_disc * ω_sph⁻¹) *
                  ((eLpNorm K (ENNReal.ofReal p) volume) ^ p * (unitCellNorm p μ) ^ p) := by ring
            rw [hrearr, ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
                ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
                ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
                one_div, ENNReal.rpow_rpow_inv hp0.ne', ENNReal.rpow_rpow_inv hp0.ne']
            ring
        _ = ENNReal.ofReal C_par * eLpNorm K (ENNReal.ofReal p) volume * unitCellNorm p μ := by
            congr 2
            have hω_eq : ω_sph = ENNReal.ofReal ω_sph.toReal := (ENNReal.ofReal_toReal hω_ne_top).symm
            rw [hω_eq, ← ENNReal.ofReal_inv_of_pos hω_real_pos,
                ← ENNReal.ofReal_mul hC_disc_pos.le, ← div_eq_mul_inv,
                ENNReal.ofReal_rpow_of_pos (div_pos hC_disc_pos hω_real_pos)]
    have hHN_sm : StronglyMeasurable (H_N N) := by
      rw [hHN_eq_sum]
      exact stronglyMeasurable_finset_sum Finset.univ fun ε _ => (hHeps_prop ε).1
    refine ⟨hHN_sm, ?_⟩
    rw [hHN_eq_sum]
    calc eLpNorm (fun x : Space d => ∑ ε : Fin d → Bool, H_eps ε x) (ENNReal.ofReal p) volume
        ≤ ∑ ε : Fin d → Bool, eLpNorm (H_eps ε) (ENNReal.ofReal p) volume :=
          eLpNorm_finset_sum_le_of_one_lt hp1 Finset.univ H_eps fun ε _ => (hHeps_prop ε).1.aestronglyMeasurable
      _ ≤ ∑ _ε : Fin d → Bool, ENNReal.ofReal C_par * eLpNorm K (ENNReal.ofReal p) volume * unitCellNorm p μ :=
          Finset.sum_le_sum fun ε _ => (hHeps_prop ε).2
      _ = ENNReal.ofReal C_out * eLpNorm K (ENNReal.ofReal p) volume * unitCellNorm p μ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
              nsmul_eq_mul, ← mul_assoc, ← mul_assoc, Nat.cast_pow, Nat.cast_ofNat]
          congr 2
          rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_pow zero_le_two,
              ← ENNReal.ofReal_mul (pow_nonneg zero_le_two d)]
  have hHN_tendsto : ∀ x : Space d,
      Filter.Tendsto (fun N : ℕ => H_N N x) Filter.atTop (nhds (convWithMeasure F_out μ x)) := by
    intro x
    let dom_y : Space d → ℝ := fun y => (∫⁻ z : Space d, ‖Kχ (x - y - z)‖ₑ * ‖K₀ z‖ₑ).toReal
    have hdom_meas : Measurable (fun y : Space d => ∫⁻ z : Space d, ‖Kχ (x - y - z)‖ₑ * ‖K₀ z‖ₑ) := by
      have hm2 : Measurable (fun q : Space d × Space d => ‖Kχ (x - q.1 - q.2)‖ₑ * ‖K₀ q.2‖ₑ) := by
        have h1 : Measurable (fun q : Space d × Space d => ‖Kχ (x - q.1 - q.2)‖ₑ) := by
          have heq : (fun q : Space d × Space d => ‖Kχ (x - q.1 - q.2)‖ₑ) =
              fun q => ENNReal.ofReal ‖Kχ (x - q.1 - q.2)‖ :=
            funext fun q => (ofReal_norm_eq_enorm' _).symm
          rw [heq]; exact ENNReal.continuous_ofReal.measurable.comp
            (hKχ_cont.comp ((continuous_const.sub continuous_fst).sub continuous_snd)).norm.measurable
        exact h1.mul (hK₀_enorm.comp measurable_snd)
      exact hm2.lintegral_prod_right'
    have hdom_int : Integrable dom_y μ.variation := by
      refine ⟨(ENNReal.measurable_toReal.comp hdom_meas).aestronglyMeasurable, ?_⟩
      show ∫⁻ y : Space d, ‖dom_y y‖ₑ ∂μ.variation < ⊤
      refine lt_of_le_of_lt (lintegral_mono fun y => ?_) (hfin_outer x)
      rw [Real.enorm_eq_ofReal ENNReal.toReal_nonneg]
      exact ENNReal.ofReal_toReal_le
    have hdom_lt_top : ∀ᵐ y ∂μ.variation, (∫⁻ z : Space d, ‖Kχ (x - y - z)‖ₑ * ‖K₀ z‖ₑ) < ⊤ :=
      ae_lt_top hdom_meas (hfin_outer x).ne
    have hK₀_eq_k₀_ae : K₀ =ᵐ[volume] fun z : Space d => k₀ ‖z‖ := hK₀_ae.symm.trans hK_eq_k₀_ae
    have hpolar_dom : ∀ y : Space d,
        ∫⁻ r in Ici (1 : ℝ), ‖k₀ r * smoothedSphereMeasure χ (y, r) x‖ₑ ≤
          ∫⁻ z : Space d, ‖Kχ (x - y - z)‖ₑ * ‖K₀ z‖ₑ := by
      intro y
      have h1 : ∫⁻ r in Ici (1 : ℝ), ‖k₀ r * smoothedSphereMeasure χ (y, r) x‖ₑ ≤
          ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (d - 1)) *
            (∫⁻ u : Metric.sphere (0 : Space d) 1, ‖Kχ (x - y - r • (u : Space d))‖ₑ * ‖k₀ r‖ₑ
              ∂(volume : Measure (Space d)).toSphere) := by
        refine le_trans ?_ (lintegral_mono_set (show Ici (1 : ℝ) ⊆ Ioi (0 : ℝ) from fun r hr => lt_of_lt_of_le zero_lt_one hr))
        refine setLIntegral_mono_ae' measurableSet_Ici (ae_of_all _ fun r hr => ?_)
        have hr0 : 0 < r := lt_of_lt_of_le zero_lt_one hr
        rw [smoothedSphereMeasure_eq_sphere_integral hχ_smooth hχ_cpt hχ_supp (P := (y, r)) hr0.le x,
            ← ofReal_norm_eq_enorm', norm_mul, norm_smul, Real.norm_of_nonneg (pow_nonneg hr0.le _),
            ENNReal.ofReal_mul (norm_nonneg _), ENNReal.ofReal_mul (pow_nonneg hr0.le _),
            ofReal_norm_eq_enorm', ofReal_norm_eq_enorm', mul_left_comm]
        refine mul_le_mul' le_rfl ?_
        calc ‖k₀ r‖ₑ * ‖∫ u : Metric.sphere (0 : Space d) 1, Kχ (x - y - r • (u : Space d))
                ∂(volume : Measure (Space d)).toSphere‖ₑ
            ≤ ‖k₀ r‖ₑ * ∫⁻ u : Metric.sphere (0 : Space d) 1, ‖Kχ (x - y - r • (u : Space d))‖ₑ
                ∂(volume : Measure (Space d)).toSphere :=
              mul_le_mul' le_rfl (enorm_integral_le_lintegral_enorm' _)
          _ = ∫⁻ u : Metric.sphere (0 : Space d) 1, ‖Kχ (x - y - r • (u : Space d))‖ₑ * ‖k₀ r‖ₑ
                ∂(volume : Measure (Space d)).toSphere := by
              rw [← lintegral_const_mul' _ _ enorm_ne_top]
              congr 1; funext u; rw [mul_comm]
      have h2 : (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (d - 1)) *
            (∫⁻ u : Metric.sphere (0 : Space d) 1, ‖Kχ (x - y - r • (u : Space d))‖ₑ * ‖k₀ r‖ₑ
              ∂(volume : Measure (Space d)).toSphere)) =
          ∫⁻ z : Space d, ‖Kχ (x - y - z)‖ₑ * ‖k₀ ‖z‖‖ₑ := by
        have hm_z : Measurable (fun z : Space d => ‖Kχ (x - y - z)‖ₑ * ‖k₀ ‖z‖‖ₑ) := by
          have h1' : Measurable (fun z : Space d => ‖Kχ (x - y - z)‖ₑ) := by
            have heq : (fun z => ‖Kχ (x - y - z)‖ₑ) = fun z => ENNReal.ofReal ‖Kχ (x - y - z)‖ :=
              funext fun z => (ofReal_norm_eq_enorm' _).symm
            rw [heq]; exact ENNReal.continuous_ofReal.measurable.comp
              (hKχ_cont.comp (continuous_const.sub continuous_id)).norm.measurable
          exact h1'.mul (hk₀_enorm.comp continuous_norm.measurable)
        rw [polar_lintegral_eq hd hm_z]
        have hm_ur : Measurable (fun q : Metric.sphere (0 : Space d) 1 × ℝ =>
            ENNReal.ofReal (q.2 ^ (d - 1)) * (‖Kχ (x - y - q.2 • (q.1 : Space d))‖ₑ * ‖k₀ q.2‖ₑ)) := by
          have h1' : Measurable (fun q : Metric.sphere (0 : Space d) 1 × ℝ => ‖Kχ (x - y - q.2 • (q.1 : Space d))‖ₑ) := by
            have heq : (fun q : Metric.sphere (0 : Space d) 1 × ℝ => ‖Kχ (x - y - q.2 • (q.1 : Space d))‖ₑ) =
                fun q => ENNReal.ofReal ‖Kχ (x - y - q.2 • (q.1 : Space d))‖ :=
              funext fun q => (ofReal_norm_eq_enorm' _).symm
            rw [heq]; exact ENNReal.continuous_ofReal.measurable.comp
              (hKχ_cont.comp (continuous_const.sub
                (continuous_snd.smul (continuous_subtypeVal.comp continuous_fst)))).norm.measurable
          exact (ENNReal.continuous_ofReal.measurable.comp (continuous_snd.pow (d - 1)).measurable).mul
            (h1'.mul (hk₀_enorm.comp continuous_snd.measurable))
        have hrhs : (∫⁻ u : Metric.sphere (0 : Space d) 1,
              (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (d - 1)) *
                (‖Kχ (x - y - r • (u : Space d))‖ₑ * ‖k₀ ‖r • (u : Space d)‖‖ₑ))
              ∂(volume : Measure (Space d)).toSphere) =
            ∫⁻ u : Metric.sphere (0 : Space d) 1,
              (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (d - 1)) *
                (‖Kχ (x - y - r • (u : Space d))‖ₑ * ‖k₀ r‖ₑ))
              ∂(volume : Measure (Space d)).toSphere := by
          refine lintegral_congr fun u => setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
          rw [norm_smul, Real.norm_of_nonneg hr.out.le, norm_eq_of_mem_sphere u, mul_one]
        rw [hrhs, lintegral_lintegral_swap hm_ur.aemeasurable]
        refine lintegral_congr fun r => ?_
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      have h3 : (∫⁻ z : Space d, ‖Kχ (x - y - z)‖ₑ * ‖k₀ ‖z‖‖ₑ) =
          ∫⁻ z : Space d, ‖Kχ (x - y - z)‖ₑ * ‖K₀ z‖ₑ := by
        refine lintegral_congr_ae ?_
        filter_upwards [hK₀_eq_k₀_ae] with z hz; rw [hz]
      exact h1.trans (by rw [h2, h3])
    let g_N : ℕ → Space d → ℂ := fun N y =>
      (⋃ ν ∈ M_N N, unitCube d ν).indicator
        (fun y => (∫ r in I_N N, k₀ r * smoothedSphereMeasure χ (y, r) x) * μ.density y) y
    have hHN_eq_ind : ∀ N : ℕ, H_N N x = ∫ y : Space d, g_N N y ∂μ.variation := fun N =>
      (integral_indicator (Finset.measurableSet_biUnion _ fun ν _ => measurableSet_unitCube d ν)).symm
    simp_rw [hHN_eq_ind]
    unfold convWithMeasure
    refine tendsto_integral_of_dominated_convergence dom_y ?_ hdom_int ?_ ?_
    · intro N
      have hcont_sm : Continuous (fun q : Space d × ℝ => Sm1 (q.1, q.2) x) :=
        hSm1_cont.comp ((continuous_fst.prodMk continuous_snd).prodMk continuous_const)
      have hsm_int : StronglyMeasurable (fun y : Space d =>
          ∫ r in I_N N, k₀ r * smoothedSphereMeasure χ (y, r) x) := by
        have heq : (fun y : Space d => ∫ r in I_N N, k₀ r * smoothedSphereMeasure χ (y, r) x) =
            fun y => ∫ r in I_N N, k₀ r * Sm1 (y, r) x := by
          funext y; exact setIntegral_congr_fun (hIN_meas N) fun r hr => by rw [hSm_eq_ge1 y r (hIN_sub_Ici N hr) x]
        rw [heq]; exact ((hk₀_sm.comp_measurable measurable_snd).mul hcont_sm.stronglyMeasurable).integral_prod_right'
      exact ((hsm_int.mul μ.measurable_density.stronglyMeasurable).indicator
        (Finset.measurableSet_biUnion _ fun ν _ => measurableSet_unitCube d ν)).aestronglyMeasurable
    · intro N
      filter_upwards [hdom_lt_top] with y hy_fin
      dsimp only [g_N, dom_y]
      by_cases hy : y ∈ ⋃ ν ∈ M_N N, unitCube d ν
      · rw [Set.indicator_of_mem hy, norm_mul, μ.norm_density y, mul_one]
        have hle_e : ‖∫ r in I_N N, k₀ r * smoothedSphereMeasure χ (y, r) x‖ₑ ≤
            ∫⁻ z : Space d, ‖Kχ (x - y - z)‖ₑ * ‖K₀ z‖ₑ :=
          (enorm_integral_le_lintegral_enorm' _).trans
            ((lintegral_mono_set (hIN_sub_Ici N)).trans (hpolar_dom y))
        rw [← ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg, ofReal_norm_eq_enorm',
            ENNReal.ofReal_toReal hy_fin.ne]
        exact hle_e
      · rw [Set.indicator_of_notMem hy, norm_zero]
        exact ENNReal.toReal_nonneg
    · filter_upwards [hdom_lt_top] with y hy_fin
      rw [hFout_polar x y]
      have hN₀ : ∃ N₀ : ℕ, ∀ N ≥ N₀, y ∈ ⋃ ν ∈ M_N N, unitCube d ν := by
        refine ⟨⌈‖y‖⌉₊ + 1, fun N hN => ?_⟩
        simp only [Set.mem_iUnion, exists_prop]
        refine ⟨fun i => ⌊y i⌋, ?_, fun i => ⟨Int.floor_le (y i), Int.lt_floor_add_one (y i)⟩⟩
        simp only [M_N, Fintype.mem_piFinset, Finset.mem_Icc]
        intro i
        have hcoord : |y i| ≤ ‖y‖ := by rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le y i
        have hN_gt : ‖y‖ < (N : ℝ) := by
          have h1 : ‖y‖ ≤ (⌈‖y‖⌉₊ : ℝ) := Nat.le_ceil _
          have h2 : ((⌈‖y‖⌉₊ + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
          push_cast at h2; linarith
        have hlo : -((N : ℤ) : ℝ) < (⌊y i⌋ : ℝ) + 1 := by
          have := abs_le.mp hcoord
          have hcast : ((N : ℤ) : ℝ) = (N : ℝ) := Int.cast_natCast N
          linarith [Int.lt_floor_add_one (y i)]
        have hhi : (⌊y i⌋ : ℝ) < (N : ℝ) := by
          have := abs_le.mp hcoord; linarith [Int.floor_le (y i)]
        have hlo' : -(N : ℤ) < ⌊y i⌋ + 1 := by exact_mod_cast hlo
        have hhi' : ⌊y i⌋ < (N : ℤ) := by exact_mod_cast hhi
        omega
      rcases hN₀ with ⟨N₀, hN₀⟩
      have hev_gN : (fun N : ℕ => g_N N y) =ᶠ[Filter.atTop]
          fun N => (∫ r in I_N N, k₀ r * smoothedSphereMeasure χ (y, r) x) * μ.density y := by
        filter_upwards [Filter.eventually_ge_atTop N₀] with N hN
        dsimp only [g_N]; rw [Set.indicator_of_mem (hN₀ N hN)]
      refine Filter.Tendsto.congr' hev_gN.symm ?_
      refine Filter.Tendsto.mul_const (μ.density y) ?_
      have hcont_y : Continuous (fun r : ℝ => Sm1 (y, r) x) :=
        hSm1_cont.comp ((continuous_const.prodMk continuous_id).prodMk continuous_const)
      have hdom_r_int : IntegrableOn (fun r : ℝ => ‖k₀ r * smoothedSphereMeasure χ (y, r) x‖) (Ici (1 : ℝ)) volume := by
        have haesm : AEStronglyMeasurable (fun r : ℝ => ‖k₀ r * smoothedSphereMeasure χ (y, r) x‖)
            (volume.restrict (Ici (1 : ℝ))) := by
          refine (hk₀_sm.mul hcont_y.stronglyMeasurable).norm.aestronglyMeasurable.congr ?_
          filter_upwards [ae_restrict_mem measurableSet_Ici] with r hr
          rw [hSm_eq_ge1 y r hr x]; rfl
        refine ⟨haesm, ?_⟩
        show ∫⁻ r in Ici (1 : ℝ), ‖‖k₀ r * smoothedSphereMeasure χ (y, r) x‖‖ₑ < ⊤
        have heq : (fun r : ℝ => ‖‖k₀ r * smoothedSphereMeasure χ (y, r) x‖‖ₑ) =
            fun r => ‖k₀ r * smoothedSphereMeasure χ (y, r) x‖ₑ := by
          funext r; rw [Real.enorm_eq_ofReal (norm_nonneg _), ofReal_norm_eq_enorm']
        rw [heq]; exact lt_of_le_of_lt (hpolar_dom y) hy_fin
      have hrewrite : ∀ N : ℕ, (∫ r in I_N N, k₀ r * smoothedSphereMeasure χ (y, r) x) =
          ∫ r in Ici (1 : ℝ), (I_N N).indicator (fun r => k₀ r * smoothedSphereMeasure χ (y, r) x) r := fun N => by
        rw [setIntegral_indicator (hIN_meas N), Set.inter_eq_right.mpr (hIN_sub_Ici N)]
      simp_rw [hrewrite]
      refine tendsto_integral_of_dominated_convergence (fun r : ℝ => ‖k₀ r * smoothedSphereMeasure χ (y, r) x‖)
        ?_ hdom_r_int ?_ ?_
      · intro N
        refine ((hk₀_sm.mul hcont_y.stronglyMeasurable).indicator (hIN_meas N)).aestronglyMeasurable.congr ?_
        filter_upwards [ae_restrict_mem measurableSet_Ici] with r hr
        by_cases hmem : r ∈ I_N N
        · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem, hSm_eq_ge1 y r hr x]; rfl
        · rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem]
      · intro N
        filter_upwards with r
        by_cases hmem : r ∈ I_N N
        · rw [Set.indicator_of_mem hmem]
        · rw [Set.indicator_of_notMem hmem, norm_zero]; exact norm_nonneg _
      · filter_upwards [ae_restrict_mem measurableSet_Ici] with r hr
        have hr1 : (1 : ℝ) ≤ r := hr
        have hfl_ge1 : 1 ≤ ⌊r⌋₊ := Nat.le_floor (by exact_mod_cast hr1)
        have hr0 : (0 : ℝ) ≤ r := le_trans zero_le_one hr1
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [Filter.eventually_ge_atTop ⌊r⌋₊] with N hN
        have hmem : r ∈ I_N N := by
          simp only [I_N, Set.mem_iUnion, exists_prop, Finset.mem_Icc, Set.mem_Ico]
          exact ⟨⌊r⌋₊, ⟨hfl_ge1, hN⟩, Nat.floor_le hr0, Nat.lt_floor_add_one r⟩
        rw [Set.indicator_of_mem hmem]
  rw [eLpNorm_eq_eLpNorm' hp0_e hp_top_e hconv_out_sm.aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le]
  let RHS : ℝ≥0∞ := ENNReal.ofReal C_out * eLpNorm K (ENNReal.ofReal p) volume * unitCellNorm p μ
  have hFatou : ∫⁻ x : Space d, ‖convWithMeasure F_out μ x‖ₑ ^ p ≤ RHS ^ p := by
    have hlim_pt : ∀ x : Space d,
        ‖convWithMeasure F_out μ x‖ₑ ^ p =
          Filter.liminf (fun N : ℕ => ‖H_N N x‖ₑ ^ p) Filter.atTop := by
      intro x
      have ht1 : Filter.Tendsto (fun N : ℕ => ‖H_N N x‖ₑ) Filter.atTop
          (nhds ‖convWithMeasure F_out μ x‖ₑ) :=
        continuous_enorm.continuousAt.tendsto.comp (hHN_tendsto x)
      have ht2 : Filter.Tendsto (fun N : ℕ => ‖H_N N x‖ₑ ^ p) Filter.atTop
          (nhds (‖convWithMeasure F_out μ x‖ₑ ^ p)) :=
        (ENNReal.continuous_rpow_const.continuousAt).tendsto.comp ht1
      exact ht2.liminf_eq.symm
    have hm_N : ∀ N : ℕ, Measurable (fun x : Space d => ‖H_N N x‖ₑ ^ p) := fun N => by
      have heq : (fun x : Space d => ‖H_N N x‖ₑ ^ p) = fun x => (ENNReal.ofReal ‖H_N N x‖) ^ p :=
        funext fun x => by rw [ofReal_norm_eq_enorm']
      rw [heq]
      exact (ENNReal.continuous_ofReal.measurable.comp (hHN_bound_and_sm N).1.norm.measurable).pow_const p
    calc ∫⁻ x : Space d, ‖convWithMeasure F_out μ x‖ₑ ^ p
        = ∫⁻ x : Space d, Filter.liminf (fun N : ℕ => ‖H_N N x‖ₑ ^ p) Filter.atTop :=
          lintegral_congr hlim_pt
      _ ≤ Filter.liminf (fun N : ℕ => ∫⁻ x : Space d, ‖H_N N x‖ₑ ^ p) Filter.atTop :=
          lintegral_liminf_le hm_N
      _ ≤ RHS ^ p := by
          refine Filter.liminf_le_of_le (by isBoundedDefault) fun b hb => ?_
          rcases hb.exists with ⟨N, hN_le⟩
          refine hN_le.trans ?_
          have hNp := ENNReal.rpow_le_rpow (hHN_bound_and_sm N).2 hp0.le
          rw [eLpNorm_eq_eLpNorm' hp0_e hp_top_e (hHN_bound_and_sm N).1.aestronglyMeasurable,
              ENNReal.toReal_ofReal hp0.le] at hNp
          change ((∫⁻ x : Space d, ‖H_N N x‖ₑ ^ p) ^ (1 / p)) ^ p ≤ RHS ^ p at hNp
          rwa [one_div, ENNReal.rpow_inv_rpow hp0.ne'] at hNp
  calc (∫⁻ x : Space d, ‖convWithMeasure F_out μ x‖ₑ ^ p) ^ (1 / p)
      ≤ (RHS ^ p) ^ (1 / p) := ENNReal.rpow_le_rpow hFatou (by positivity)
    _ = RHS := by rw [one_div, ENNReal.rpow_rpow_inv hp0.ne']

private lemma conv_reproducing_split_in_out {d : ℕ} {p : ℝ} (hp1 : 1 < p) (hp2 : p < 2)
    {χ : ℝ → ℂ} (hχ_smooth : ContDiff ℝ (∞ : WithTop ℕ∞) χ)
    (hχ_cpt : HasCompactSupport χ) (hχ_supp : tsupport χ ⊆ Ioi (0 : ℝ))
    {K : Space d → ℂ} (hK_meas : AEStronglyMeasurable K volume)
    (hK_Lp : eLpNorm K (ENNReal.ofReal p) volume < ⊤)
    (μ : LocallyFiniteComplexMeasure d) (hμ : unitCellNorm p μ < ⊤) :
    (∀ x : Space d,
      convWithMeasure
        (fun y : Space d =>
          ∫ z : Space d, invFourierTransform (fun ξ : Space d => χ ‖ξ‖) (y - z) * K z) μ x =
      convWithMeasure
        (fun y : Space d =>
          ∫ z : Space d,
            invFourierTransform (fun ξ : Space d => χ ‖ξ‖) (y - z) *
              (if ‖z‖ < 1 then K z else 0)) μ x +
      convWithMeasure
        (fun y : Space d =>
          ∫ z : Space d,
            invFourierTransform (fun ξ : Space d => χ ‖ξ‖) (y - z) *
              (if 1 ≤ ‖z‖ then K z else 0)) μ x) ∧
    AEStronglyMeasurable
      (convWithMeasure
        (fun y : Space d =>
          ∫ z : Space d,
            invFourierTransform (fun ξ : Space d => χ ‖ξ‖) (y - z) *
              (if ‖z‖ < 1 then K z else 0)) μ) volume ∧
    AEStronglyMeasurable
      (convWithMeasure
        (fun y : Space d =>
          ∫ z : Space d,
            invFourierTransform (fun ξ : Space d => χ ‖ξ‖) (y - z) *
              (if 1 ≤ ‖z‖ then K z else 0)) μ) volume := by
  classical
  haveI : IsFiniteMeasureOnCompacts μ.variation := μ.isFiniteOnCompacts
  have hp0 : 0 < p := by linarith
  have hp0_e : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  have hp_top_e : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  let q : ℝ := p / (p - 1)
  have hq1 : 1 < q := one_lt_conj_exp hp1
  have hq0 : 0 < q := by linarith
  have hp_le_q : p ≤ q := by
    dsimp only [q]
    rw [le_div_iff₀ (by linarith)]
    nlinarith
  obtain ⟨hKχ_cont, _⟩ := invFourierTransform_radial_continuous_and_bound hχ_smooth hχ_cpt hχ_supp
  obtain ⟨C_χ, hCχ_pos, hχ_dec_raw⟩ :=
    invFourierTransform_radial_decay (d := d) hχ_smooth hχ_cpt hχ_supp (2 * d)
  let Kχ : Space d → ℂ := invFourierTransform (fun ξ : Space d => χ ‖ξ‖)
  have hχ_dec : ∀ w : Space d, ‖Kχ w‖ ≤ C_χ * (1 + ‖w‖) ^ (-(2 * (d : ℝ))) :=
    fun w => by simpa [Nat.cast_mul, Nat.cast_ofNat] using hχ_dec_raw w
  obtain ⟨S, hS_pos, hS_le⟩ := tsum_intVec_decay_le d
  let K₀ : Space d → ℂ := hK_meas.mk K
  have hK₀_sm : StronglyMeasurable K₀ := hK_meas.stronglyMeasurable_mk
  have hK₀_ae : K =ᵐ[volume] K₀ := hK_meas.ae_eq_mk
  have hK₀_enorm : Measurable (fun z : Space d => ‖K₀ z‖ₑ) := by
    have heq : (fun z : Space d => ‖K₀ z‖ₑ) = fun z => ENNReal.ofReal ‖K₀ z‖ := by
      funext z; exact (ofReal_norm_eq_enorm' _).symm
    rw [heq]
    exact ENNReal.continuous_ofReal.measurable.comp (continuous_norm.measurable.comp hK₀_sm.measurable)
  let S_in : Set (Space d) := {z : Space d | ‖z‖ < 1}
  let S_out : Set (Space d) := {z : Space d | 1 ≤ ‖z‖}
  have hSin_meas : MeasurableSet S_in := measurableSet_Iio.preimage continuous_norm.measurable
  have hSout_meas : MeasurableSet S_out := measurableSet_Ici.preimage continuous_norm.measurable
  let F_full : Space d → ℂ := fun y => ∫ z : Space d, Kχ (y - z) * K z
  let F_in : Space d → ℂ := fun y => ∫ z : Space d, Kχ (y - z) * (if ‖z‖ < 1 then K z else 0)
  let F_out : Space d → ℂ := fun y => ∫ z : Space d, Kχ (y - z) * (if 1 ≤ ‖z‖ then K z else 0)
  have hFin_eq : F_in = fun y : Space d => ∫ z : Space d, Kχ (y - z) * S_in.indicator K₀ z := by
    funext y
    refine integral_congr_ae ?_
    filter_upwards [hK₀_ae] with z hz
    by_cases hlt : ‖z‖ < 1
    · simp [S_in, Set.indicator_apply, hlt, hz]
    · simp [S_in, Set.indicator_apply, hlt]
  have hFout_eq : F_out = fun y : Space d => ∫ z : Space d, Kχ (y - z) * S_out.indicator K₀ z := by
    funext y
    refine integral_congr_ae ?_
    filter_upwards [hK₀_ae] with z hz
    by_cases hge : 1 ≤ ‖z‖
    · simp [S_out, Set.indicator_apply, hge, hz]
    · simp [S_out, Set.indicator_apply, hge]
  have hFin_sm : StronglyMeasurable F_in := by
    rw [hFin_eq]
    exact ((hKχ_cont.comp (continuous_fst.sub continuous_snd)).stronglyMeasurable.mul
      ((hK₀_sm.indicator hSin_meas).comp_measurable measurable_snd)).integral_prod_right'
  have hFout_sm : StronglyMeasurable F_out := by
    rw [hFout_eq]
    exact ((hKχ_cont.comp (continuous_fst.sub continuous_snd)).stronglyMeasurable.mul
      ((hK₀_sm.indicator hSout_meas).comp_measurable measurable_snd)).integral_prod_right'
  have hconv_in_sm : StronglyMeasurable (convWithMeasure F_in μ) :=
    ((hFin_sm.comp_measurable (continuous_fst.sub continuous_snd).measurable).mul
      (μ.measurable_density.stronglyMeasurable.comp_measurable measurable_snd)).integral_prod_right'
  have hconv_out_sm : StronglyMeasurable (convWithMeasure F_out μ) :=
    ((hFout_sm.comp_measurable (continuous_fst.sub continuous_snd).measurable).mul
      (μ.measurable_density.stronglyMeasurable.comp_measurable measurable_snd)).integral_prod_right'
  let a : (Fin d → ℤ) → ℝ≥0∞ := fun l => ENNReal.ofReal ((1 + ‖intVec d l‖) ^ (-(2 * (d : ℝ))))
  let b : (Fin d → ℤ) → ℝ≥0∞ := fun k => ∫⁻ z in unitCube d k, ‖K₀ z‖ₑ
  have hb_lp : (∑' k : Fin d → ℤ, b k ^ p) ^ (1 / p) ≤ eLpNorm K (ENNReal.ofReal p) volume := by
    have hcube_le : ∀ k : Fin d → ℤ, b k ^ p ≤ ∫⁻ z in unitCube d k, ‖K₀ z‖ₑ ^ p := by
      intro k
      have hvol1 : (volume.restrict (unitCube d k)) Set.univ ≤ 1 := by
        rw [Measure.restrict_apply_univ, volume_unitCube k]
      exact lintegral_rpow_le_of_measure_le_one hvol1 hp1 hK₀_enorm.aemeasurable
    have hsum : ∑' k : Fin d → ℤ, b k ^ p ≤ ∫⁻ z : Space d, ‖K₀ z‖ₑ ^ p := by
      rw [lintegral_eq_tsum_unitCube _ volume]
      exact ENNReal.tsum_le_tsum hcube_le
    have hLp_eq : (∫⁻ z : Space d, ‖K₀ z‖ₑ ^ p) ^ (1 / p) = eLpNorm K (ENNReal.ofReal p) volume := by
      rw [eLpNorm_congr_ae hK₀_ae, eLpNorm_eq_eLpNorm' hp0_e hp_top_e hK₀_sm.aestronglyMeasurable,
          ENNReal.toReal_ofReal hp0.le]
      rfl
    rw [← hLp_eq]
    exact ENNReal.rpow_le_rpow hsum (by positivity)
  have ha_q_le : ∑' l : Fin d → ℤ, a l ^ q ≤ ENNReal.ofReal S := by
    refine le_trans (ENNReal.tsum_le_tsum fun l => ?_) hS_le
    have hr_pos : 0 < (1 + ‖intVec d l‖) ^ (-(2 * (d : ℝ))) := Real.rpow_pos_of_pos (by positivity) _
    have hr_le1 : (1 + ‖intVec d l‖) ^ (-(2 * (d : ℝ))) ≤ 1 := by
      have h1 : (1 : ℝ) ≤ 1 + ‖intVec d l‖ := by linarith [norm_nonneg (intVec d l)]
      calc (1 + ‖intVec d l‖) ^ (-(2 * (d : ℝ)))
          ≤ (1 : ℝ) ^ (-(2 * (d : ℝ))) :=
            Real.rpow_le_rpow_of_nonpos zero_lt_one h1 (neg_nonpos.mpr (by positivity))
        _ = 1 := Real.one_rpow _
    dsimp only [a]
    rw [ENNReal.ofReal_rpow_of_pos hr_pos]
    refine ENNReal.ofReal_le_ofReal ?_
    calc ((1 + ‖intVec d l‖) ^ (-(2 * (d : ℝ)))) ^ q
        ≤ ((1 + ‖intVec d l‖) ^ (-(2 * (d : ℝ)))) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge hr_pos hr_le1 hq1.le
      _ = (1 + ‖intVec d l‖) ^ (-(2 * (d : ℝ))) := Real.rpow_one _
  have hF_split : ∀ y : Space d, F_full y = F_in y + F_out y := by
    intro y
    let m_y : Fin d → ℤ := fun i => ⌊y i⌋
    have hy_mem : y ∈ unitCube d m_y := fun i => ⟨Int.floor_le (y i), Int.lt_floor_add_one (y i)⟩
    let K_2 : ℝ := (1 + 2 * Real.sqrt d) ^ (2 * (d : ℝ))
    have hK2_pos : 0 < K_2 := Real.rpow_pos_of_pos (by positivity) _
    have hfin_y : ∫⁻ z : Space d, ‖Kχ (y - z) * K₀ z‖ₑ < ⊤ := by
      have hle_sum : ∫⁻ z : Space d, ‖Kχ (y - z) * K₀ z‖ₑ ≤
          ENNReal.ofReal (C_χ * K_2) * ∑' k : Fin d → ℤ, b k * a (m_y - k) := by
        rw [lintegral_eq_tsum_unitCube _ volume, ← ENNReal.tsum_mul_left]
        refine ENNReal.tsum_le_tsum fun k => ?_
        calc ∫⁻ z in unitCube d k, ‖Kχ (y - z) * K₀ z‖ₑ
            ≤ ∫⁻ z in unitCube d k, ENNReal.ofReal (C_χ * K_2) * a (m_y - k) * ‖K₀ z‖ₑ := by
              refine setLIntegral_mono_ae' (measurableSet_unitCube d k) ?_
              filter_upwards with z hz
              rw [← ofReal_norm_eq_enorm', norm_mul, ENNReal.ofReal_mul (norm_nonneg _),
                  ofReal_norm_eq_enorm', ofReal_norm_eq_enorm']
              refine mul_le_mul' ?_ le_rfl
              have htri : intVec d (m_y - k) = (intVec d m_y - y) + (y - z) + (z - intVec d k) := by
                have h1 : intVec d (m_y - k) = intVec d m_y - intVec d k := by
                  ext i; simp [intVec_apply]
                rw [h1]; abel
              have hdist : 1 + ‖intVec d (m_y - k)‖ ≤ (1 + 2 * Real.sqrt d) * (1 + ‖y - z‖) := by
                have hn1 : ‖intVec d m_y - y‖ ≤ Real.sqrt d := by
                  rw [norm_sub_rev]; exact norm_sub_intVec_le_of_unitCube hy_mem
                have hn2 : ‖z - intVec d k‖ ≤ Real.sqrt d := norm_sub_intVec_le_of_unitCube hz
                have hnorm : ‖intVec d (m_y - k)‖ ≤ 2 * Real.sqrt d + ‖y - z‖ := by
                  calc ‖intVec d (m_y - k)‖
                      = ‖(intVec d m_y - y) + (y - z) + (z - intVec d k)‖ := by rw [htri]
                    _ ≤ ‖(intVec d m_y - y) + (y - z)‖ + ‖z - intVec d k‖ := norm_add_le _ _
                    _ ≤ (‖intVec d m_y - y‖ + ‖y - z‖) + ‖z - intVec d k‖ :=
                        add_le_add (norm_add_le _ _) le_rfl
                    _ ≤ 2 * Real.sqrt d + ‖y - z‖ := by linarith
                nlinarith [Real.sqrt_nonneg d, norm_nonneg (y - z)]
              have hdec := rpow_neg_two_d_le_of_le_mul (d := d)
                (by positivity) (by positivity) (by positivity) hdist
              rw [← ofReal_norm_eq_enorm', ← ENNReal.ofReal_mul (mul_nonneg hCχ_pos.le hK2_pos.le)]
              refine ENNReal.ofReal_le_ofReal ?_
              calc ‖Kχ (y - z)‖
                  ≤ C_χ * (1 + ‖y - z‖) ^ (-(2 * (d : ℝ))) := hχ_dec (y - z)
                _ ≤ C_χ * (K_2 * (1 + ‖intVec d (m_y - k)‖) ^ (-(2 * (d : ℝ)))) :=
                    mul_le_mul_of_nonneg_left hdec hCχ_pos.le
                _ = (C_χ * K_2) * (1 + ‖intVec d (m_y - k)‖) ^ (-(2 * (d : ℝ))) := by ring
          _ = ENNReal.ofReal (C_χ * K_2) * (b k * a (m_y - k)) := by
              rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)]
              ring
      have hhold : ∑' k : Fin d → ℤ, b k * a (m_y - k) ≤
          (∑' k : Fin d → ℤ, b k ^ p) ^ (1 / p) * (∑' k : Fin d → ℤ, a (m_y - k) ^ q) ^ (1 / q) :=
        tsum_holder_le hp1 b (fun k => a (m_y - k))
      have hshift_aq : ∑' k : Fin d → ℤ, a (m_y - k) ^ q = ∑' l : Fin d → ℤ, a l ^ q :=
        (Equiv.subLeft m_y).tsum_eq (fun l => a l ^ q)
      rw [hshift_aq] at hhold
      have hS_rpow_lt : (ENNReal.ofReal S) ^ (1 / q) < ⊤ := by
        rw [ENNReal.ofReal_rpow_of_pos hS_pos]
        exact ENNReal.ofReal_lt_top
      have hsum_lt : ∑' k : Fin d → ℤ, b k * a (m_y - k) < ⊤ :=
        lt_of_le_of_lt (le_trans hhold
          (mul_le_mul' hb_lp (ENNReal.rpow_le_rpow ha_q_le (by positivity))))
          (ENNReal.mul_lt_top hK_Lp hS_rpow_lt)
      exact lt_of_le_of_lt hle_sum (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hsum_lt)
    have hfull_int : Integrable (fun z : Space d => Kχ (y - z) * K₀ z) volume :=
      ⟨((hKχ_cont.comp (continuous_const.sub continuous_id)).stronglyMeasurable.mul hK₀_sm).aestronglyMeasurable,
        hfin_y⟩
    have hin_int : Integrable (fun z : Space d => Kχ (y - z) * (if ‖z‖ < 1 then K z else 0)) volume := by
      have hae : (fun z : Space d => Kχ (y - z) * S_in.indicator K₀ z) =ᵐ[volume]
          (fun z : Space d => Kχ (y - z) * (if ‖z‖ < 1 then K z else 0)) := by
        filter_upwards [hK₀_ae] with z hz
        by_cases hlt : ‖z‖ < 1
        · simp [S_in, Set.indicator_apply, hlt, hz]
        · simp [S_in, Set.indicator_apply, hlt]
      refine hfull_int.norm.mono'
        (((hKχ_cont.comp (continuous_const.sub continuous_id)).stronglyMeasurable.mul
          (hK₀_sm.indicator hSin_meas)).aestronglyMeasurable.congr hae) ?_
      filter_upwards [hK₀_ae] with z hz
      by_cases hlt : ‖z‖ < 1
      · simp [hlt, hz]
      · simp [hlt]; positivity
    have hout_int : Integrable (fun z : Space d => Kχ (y - z) * (if 1 ≤ ‖z‖ then K z else 0)) volume := by
      have hae : (fun z : Space d => Kχ (y - z) * S_out.indicator K₀ z) =ᵐ[volume]
          (fun z : Space d => Kχ (y - z) * (if 1 ≤ ‖z‖ then K z else 0)) := by
        filter_upwards [hK₀_ae] with z hz
        by_cases hge : 1 ≤ ‖z‖
        · simp [S_out, Set.indicator_apply, hge, hz]
        · simp [S_out, Set.indicator_apply, hge]
      refine hfull_int.norm.mono'
        (((hKχ_cont.comp (continuous_const.sub continuous_id)).stronglyMeasurable.mul
          (hK₀_sm.indicator hSout_meas)).aestronglyMeasurable.congr hae) ?_
      filter_upwards [hK₀_ae] with z hz
      by_cases hge : 1 ≤ ‖z‖
      · simp [hge, hz]
      · simp [hge]; positivity
    have hadd_pt : (fun z : Space d => Kχ (y - z) * K z) =
        fun z => Kχ (y - z) * (if ‖z‖ < 1 then K z else 0) +
          Kχ (y - z) * (if 1 ≤ ‖z‖ then K z else 0) := by
      funext z
      by_cases hlt : ‖z‖ < 1
      · rw [if_pos hlt, if_neg (not_le.mpr hlt), mul_zero, add_zero]
      · rw [if_neg hlt, if_pos (not_lt.mp hlt), mul_zero, zero_add]
    change ∫ z : Space d, Kχ (y - z) * K z = _
    rw [hadd_pt, integral_add hin_int hout_int]
  refine ⟨?_, hconv_in_sm.aestronglyMeasurable, hconv_out_sm.aestronglyMeasurable⟩
  intro x
  let m_x : Fin d → ℤ := fun i => ⌊x i⌋
  have hx_mem : x ∈ unitCube d m_x := fun i => ⟨Int.floor_le (x i), Int.lt_floor_add_one (x i)⟩
  let K_3 : ℝ := (1 + 3 * Real.sqrt d) ^ (2 * (d : ℝ))
  have hK3_pos : 0 < K_3 := Real.rpow_pos_of_pos (by positivity) _
  let c : (Fin d → ℤ) → ℝ≥0∞ := fun ν => μ.variation (unitCube d ν)
  have hfin_outer :
      ∫⁻ y : Space d, (∫⁻ z : Space d, ‖Kχ (x - y - z)‖ₑ * ‖K₀ z‖ₑ) ∂μ.variation < ⊤ := by
    have hstep1 :
        ∫⁻ y : Space d, (∫⁻ z : Space d, ‖Kχ (x - y - z)‖ₑ * ‖K₀ z‖ₑ) ∂μ.variation ≤
          ENNReal.ofReal (C_χ * K_3) *
            ∑' ν : Fin d → ℤ, (∑' k : Fin d → ℤ, a ((m_x - ν) - k) * b k) * c ν := by
      rw [lintegral_eq_tsum_unitCube _ μ.variation, ← ENNReal.tsum_mul_left]
      refine ENNReal.tsum_le_tsum fun ν => ?_
      have hinner_y : ∀ y ∈ unitCube d ν,
          ∫⁻ z : Space d, ‖Kχ (x - y - z)‖ₑ * ‖K₀ z‖ₑ ≤
            ENNReal.ofReal (C_χ * K_3) * ∑' k : Fin d → ℤ, a ((m_x - ν) - k) * b k := by
        intro y hy
        rw [lintegral_eq_tsum_unitCube _ volume, ← ENNReal.tsum_mul_left]
        refine ENNReal.tsum_le_tsum fun k => ?_
        calc ∫⁻ z in unitCube d k, ‖Kχ (x - y - z)‖ₑ * ‖K₀ z‖ₑ
            ≤ ∫⁻ z in unitCube d k, ENNReal.ofReal (C_χ * K_3) * a ((m_x - ν) - k) * ‖K₀ z‖ₑ := by
              refine setLIntegral_mono_ae' (measurableSet_unitCube d k) ?_
              filter_upwards with z hz
              refine mul_le_mul' ?_ le_rfl
              rw [← ofReal_norm_eq_enorm']
              have htri : intVec d ((m_x - ν) - k) =
                  (intVec d m_x - x) + (x - y - z) + (y - intVec d ν) + (z - intVec d k) := by
                have h1 : intVec d ((m_x - ν) - k) = intVec d m_x - intVec d ν - intVec d k := by
                  ext i; simp [intVec_apply]
                rw [h1]; abel
              have hdist : 1 + ‖intVec d ((m_x - ν) - k)‖ ≤
                  (1 + 3 * Real.sqrt d) * (1 + ‖x - y - z‖) := by
                have hn1 : ‖intVec d m_x - x‖ ≤ Real.sqrt d := by
                  rw [norm_sub_rev]; exact norm_sub_intVec_le_of_unitCube hx_mem
                have hn2 : ‖y - intVec d ν‖ ≤ Real.sqrt d := norm_sub_intVec_le_of_unitCube hy
                have hn3 : ‖z - intVec d k‖ ≤ Real.sqrt d := norm_sub_intVec_le_of_unitCube hz
                have hnorm : ‖intVec d ((m_x - ν) - k)‖ ≤ 3 * Real.sqrt d + ‖x - y - z‖ := by
                  calc ‖intVec d ((m_x - ν) - k)‖
                      = ‖(intVec d m_x - x) + (x - y - z) + (y - intVec d ν) + (z - intVec d k)‖ := by
                        rw [htri]
                    _ ≤ ‖(intVec d m_x - x) + (x - y - z) + (y - intVec d ν)‖ + ‖z - intVec d k‖ :=
                        norm_add_le _ _
                    _ ≤ (‖(intVec d m_x - x) + (x - y - z)‖ + ‖y - intVec d ν‖) + ‖z - intVec d k‖ :=
                        add_le_add (norm_add_le _ _) le_rfl
                    _ ≤ ((‖intVec d m_x - x‖ + ‖x - y - z‖) + ‖y - intVec d ν‖) + ‖z - intVec d k‖ :=
                        add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl
                    _ ≤ 3 * Real.sqrt d + ‖x - y - z‖ := by linarith
                nlinarith [Real.sqrt_nonneg d, norm_nonneg (x - y - z)]
              have hdec := rpow_neg_two_d_le_of_le_mul (d := d)
                (by positivity) (by positivity) (by positivity) hdist
              rw [← ENNReal.ofReal_mul (mul_nonneg hCχ_pos.le hK3_pos.le)]
              refine ENNReal.ofReal_le_ofReal ?_
              calc ‖Kχ (x - y - z)‖
                  ≤ C_χ * (1 + ‖x - y - z‖) ^ (-(2 * (d : ℝ))) := hχ_dec (x - y - z)
                _ ≤ C_χ * (K_3 * (1 + ‖intVec d ((m_x - ν) - k)‖) ^ (-(2 * (d : ℝ)))) :=
                    mul_le_mul_of_nonneg_left hdec hCχ_pos.le
                _ = (C_χ * K_3) * (1 + ‖intVec d ((m_x - ν) - k)‖) ^ (-(2 * (d : ℝ))) := by ring
          _ = ENNReal.ofReal (C_χ * K_3) * (a ((m_x - ν) - k) * b k) := by
              rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top),
                  mul_assoc]
      calc ∫⁻ y in unitCube d ν, (∫⁻ z : Space d, ‖Kχ (x - y - z)‖ₑ * ‖K₀ z‖ₑ) ∂μ.variation
          ≤ ∫⁻ _ in unitCube d ν,
              ENNReal.ofReal (C_χ * K_3) * ∑' k : Fin d → ℤ, a ((m_x - ν) - k) * b k ∂μ.variation := by
            refine setLIntegral_mono_ae' (measurableSet_unitCube d ν) ?_
            filter_upwards with y hy
            exact hinner_y y hy
        _ = ENNReal.ofReal (C_χ * K_3) * ((∑' k : Fin d → ℤ, a ((m_x - ν) - k) * b k) * c ν) := by
            rw [lintegral_const, Measure.restrict_apply_univ, mul_assoc]
    have hhold : ∑' ν : Fin d → ℤ, (∑' k : Fin d → ℤ, a ((m_x - ν) - k) * b k) * c ν ≤
        (∑' ν : Fin d → ℤ, (∑' k : Fin d → ℤ, a ((m_x - ν) - k) * b k) ^ p) ^ (1 / p) *
          (∑' ν : Fin d → ℤ, c ν ^ q) ^ (1 / q) :=
      tsum_holder_le hp1 (fun ν => ∑' k : Fin d → ℤ, a ((m_x - ν) - k) * b k) c
    have hshift_ab :
        (∑' ν : Fin d → ℤ, (∑' k : Fin d → ℤ, a ((m_x - ν) - k) * b k) ^ p) ^ (1 / p) =
          (∑' ν' : Fin d → ℤ, (∑' k : Fin d → ℤ, a (ν' - k) * b k) ^ p) ^ (1 / p) := by
      congr 1
      exact (Equiv.subLeft m_x).tsum_eq (fun ν' => (∑' k : Fin d → ℤ, a (ν' - k) * b k) ^ p)
    rw [hshift_ab] at hhold
    have hfirst_lt : (∑' ν' : Fin d → ℤ, (∑' k : Fin d → ℤ, a (ν' - k) * b k) ^ p) ^ (1 / p) < ⊤ :=
      lt_of_le_of_lt
        (le_trans (discrete_young_tsum_le hp1 a b) (mul_le_mul' hS_le hb_lp))
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hK_Lp)
    have hsecond_lt : (∑' ν : Fin d → ℤ, c ν ^ q) ^ (1 / q) < ⊤ :=
      lt_of_le_of_lt (unitCellNorm_le_of_le hp0 hp_le_q μ) hμ
    exact lt_of_le_of_lt hstep1
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (lt_of_le_of_lt hhold (ENNReal.mul_lt_top hfirst_lt hsecond_lt)))
  have hFin_y_int : Integrable (fun y : Space d => F_in (x - y) * μ.density y) μ.variation := by
    refine ⟨((hFin_sm.comp_measurable (continuous_const.sub continuous_id).measurable).mul
      μ.measurable_density.stronglyMeasurable).aestronglyMeasurable, ?_⟩
    show ∫⁻ y : Space d, ‖F_in (x - y) * μ.density y‖ₑ ∂μ.variation < ⊤
    refine lt_of_le_of_lt (lintegral_mono fun y => ?_) hfin_outer
    rw [← ofReal_norm_eq_enorm', norm_mul, μ.norm_density y, mul_one, ofReal_norm_eq_enorm', hFin_eq]
    refine le_trans (enorm_integral_le_lintegral_enorm' _) (lintegral_mono fun z => ?_)
    rw [← ofReal_norm_eq_enorm', norm_mul, ENNReal.ofReal_mul (norm_nonneg _),
        ofReal_norm_eq_enorm', ofReal_norm_eq_enorm']
    refine mul_le_mul' le_rfl ?_
    by_cases hz : z ∈ S_in
    · simp [Set.indicator_apply, hz]
    · simp [Set.indicator_apply, hz]
  have hFout_y_int : Integrable (fun y : Space d => F_out (x - y) * μ.density y) μ.variation := by
    refine ⟨((hFout_sm.comp_measurable (continuous_const.sub continuous_id).measurable).mul
      μ.measurable_density.stronglyMeasurable).aestronglyMeasurable, ?_⟩
    show ∫⁻ y : Space d, ‖F_out (x - y) * μ.density y‖ₑ ∂μ.variation < ⊤
    refine lt_of_le_of_lt (lintegral_mono fun y => ?_) hfin_outer
    rw [← ofReal_norm_eq_enorm', norm_mul, μ.norm_density y, mul_one, ofReal_norm_eq_enorm', hFout_eq]
    refine le_trans (enorm_integral_le_lintegral_enorm' _) (lintegral_mono fun z => ?_)
    rw [← ofReal_norm_eq_enorm', norm_mul, ENNReal.ofReal_mul (norm_nonneg _),
        ofReal_norm_eq_enorm', ofReal_norm_eq_enorm']
    refine mul_le_mul' le_rfl ?_
    by_cases hz : z ∈ S_out
    · simp [Set.indicator_apply, hz]
    · simp [Set.indicator_apply, hz]
  change convWithMeasure F_full μ x = convWithMeasure F_in μ x + convWithMeasure F_out μ x
  unfold convWithMeasure
  have heq_y : (fun y : Space d => F_full (x - y) * μ.density y) =
      fun y => F_in (x - y) * μ.density y + F_out (x - y) * μ.density y := by
    funext y
    rw [hF_split (x - y), add_mul]
  rw [heq_y, integral_add hFin_y_int hFout_y_int]

private lemma graph_pushforward_measure {d : ℕ} (hd : 3 ≤ d) {p : ℝ} (hp1 : 1 < p)
    (Γ : Space (d - 1) → ℝ) (hΓ_meas : Measurable Γ)
    (g : Space (d - 1) → ℂ) (hg_meas : AEStronglyMeasurable g volume)
    (hg_Lp : eLpNorm g (ENNReal.ofReal p) volume < ⊤) :
    ∃ μ : LocallyFiniteComplexMeasure d,
      unitCellNorm p μ ≤ eLpNorm g (ENNReal.ofReal p) volume ∧
      ∀ (K : Space d → ℂ), AEStronglyMeasurable K volume →
        (fun x : Space d => ∫ u : Space (d - 1), K (x - embedGraph d Γ u) * g u) =ᵐ[volume]
          convWithMeasure K μ := by
  classical
  have hp0 : 0 < p := by linarith
  have hp0_e : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  have hp_top_e : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  let g₀ : Space (d - 1) → ℂ := hg_meas.mk g
  have hg₀_sm : StronglyMeasurable g₀ := hg_meas.stronglyMeasurable_mk
  have hg₀_ae : g =ᵐ[volume] g₀ := hg_meas.ae_eq_mk
  let w : Space (d - 1) → NNReal := fun u => ‖g₀ u‖₊
  have hw_meas : Measurable w := continuous_nnnorm.measurable.comp hg₀_sm.measurable
  let ν_base : Measure (Space (d - 1)) := volume.withDensity (fun u => (w u : ℝ≥0∞))
  let Φ : Space (d - 1) → Space d := embedGraph d Γ
  have hΦ_meas : Measurable Φ := measurable_embedGraph d Γ hΓ_meas
  let var : Measure (Space d) := Measure.map Φ ν_base
  let dens : Space d → ℂ := fun x =>
    if g₀ (projFirst d x) = 0 then 1 else g₀ (projFirst d x) / ((‖g₀ (projFirst d x)‖ : ℝ) : ℂ)
  have hdens_meas : Measurable dens := by
    have hgp : Measurable (fun x : Space d => g₀ (projFirst d x)) :=
      hg₀_sm.measurable.comp (continuous_projFirst d).measurable
    have hS0 : MeasurableSet {x : Space d | g₀ (projFirst d x) = 0} :=
      (measurableSet_singleton (0 : ℂ)).preimage hgp
    exact Measurable.ite hS0 measurable_const
      (hgp.div (Complex.continuous_ofReal.measurable.comp (continuous_norm.measurable.comp hgp)))
  have hdens_norm : ∀ x : Space d, ‖dens x‖ = 1 := by
    intro x
    dsimp only [dens]
    split_ifs with h0
    · exact norm_one
    · rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
          div_self (norm_ne_zero_iff.mpr h0)]
  have hwnorm_dens : ∀ u : Space (d - 1), ((w u : ℝ) : ℂ) * dens (Φ u) = g₀ u := by
    intro u
    dsimp only [w, dens, Φ]
    rw [projFirst_embedGraph]
    split_ifs with h0
    · simp [h0]
    · rw [coe_nnnorm, mul_comm,
          div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h0))]
  have hE_bound : ∀ ν : Fin d → ℤ,
      (var (unitCube d ν)) ^ p ≤ ∫⁻ u in Φ ⁻¹' unitCube d ν, (w u : ℝ≥0∞) ^ p := by
    intro ν
    have hE_meas : MeasurableSet (Φ ⁻¹' unitCube d ν) := hΦ_meas (measurableSet_unitCube d ν)
    have hvar_eq : var (unitCube d ν) = ∫⁻ u in Φ ⁻¹' unitCube d ν, (w u : ℝ≥0∞) := by
      rw [Measure.map_apply hΦ_meas (measurableSet_unitCube d ν), withDensity_apply _ hE_meas]
    rw [hvar_eq]
    let ν' : Fin (d - 1) → ℤ := fun j => ν ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.sub_le d 1)⟩
    have hsub : Φ ⁻¹' unitCube d ν ⊆ unitCube (d - 1) ν' := by
      intro u hu j
      have hj := hu ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.sub_le d 1)⟩
      have heq : Φ u ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.sub_le d 1)⟩ = u j := by
        change (if h : j.val < d - 1 then u ⟨j.val, h⟩ else Γ u) = u j
        simp [j.isLt]
      simpa only [heq, ν'] using hj
    have hvol_le : (volume.restrict (Φ ⁻¹' unitCube d ν)) Set.univ ≤ 1 := by
      rw [Measure.restrict_apply_univ]
      calc volume (Φ ⁻¹' unitCube d ν)
          ≤ volume (unitCube (d - 1) ν') := measure_mono hsub
        _ = 1 := volume_unitCube ν'
    exact lintegral_rpow_le_of_measure_le_one hvol_le hp1
      (ENNReal.continuous_coe.measurable.comp hw_meas).aemeasurable
  have hLp_eq : ∫⁻ u : Space (d - 1), (w u : ℝ≥0∞) ^ p =
      (eLpNorm g (ENNReal.ofReal p) volume) ^ p := by
    rw [eLpNorm_congr_ae hg₀_ae, eLpNorm_eq_eLpNorm' hp0_e hp_top_e hg₀_sm.aestronglyMeasurable,
        ENNReal.toReal_ofReal hp0.le]
    change ∫⁻ u : Space (d - 1), (w u : ℝ≥0∞) ^ p = ((∫⁻ u : Space (d - 1), ‖g₀ u‖ₑ ^ p) ^ (1 / p)) ^ p
    rw [one_div, ENNReal.rpow_inv_rpow hp0.ne']
    rfl
  have hsum_le : ∑' ν : Fin d → ℤ, (var (unitCube d ν)) ^ p ≤
      (eLpNorm g (ENNReal.ofReal p) volume) ^ p := by
    rw [ENNReal.tsum_eq_iSup_sum]
    refine iSup_le fun s => ?_
    have hdisj : Pairwise (fun ν₁ ν₂ : Fin d → ℤ => Disjoint (Φ ⁻¹' unitCube d ν₁) (Φ ⁻¹' unitCube d ν₂)) :=
      fun _ _ hne => (unitCube_pairwiseDisjoint d hne).preimage Φ
    have hmeas_wp : Measurable (fun u : Space (d - 1) => (w u : ℝ≥0∞) ^ p) :=
      (ENNReal.continuous_coe.measurable.comp hw_meas).pow_const p
    calc ∑ ν ∈ s, (var (unitCube d ν)) ^ p
        ≤ ∑ ν ∈ s, ∫⁻ u in Φ ⁻¹' unitCube d ν, (w u : ℝ≥0∞) ^ p :=
          Finset.sum_le_sum fun ν _ => hE_bound ν
      _ = ∫⁻ u in ⋃ ν ∈ s, Φ ⁻¹' unitCube d ν, (w u : ℝ≥0∞) ^ p :=
          (setLIntegral_biUnion_finset_eq s hdisj
            (fun ν _ => hΦ_meas (measurableSet_unitCube d ν)) hmeas_wp).symm
      _ ≤ ∫⁻ u : Space (d - 1), (w u : ℝ≥0∞) ^ p := setLIntegral_le_lintegral _ _
      _ = (eLpNorm g (ENNReal.ofReal p) volume) ^ p := hLp_eq
  have hLp_p_ne_top : (eLpNorm g (ENNReal.ofReal p) volume) ^ p ≠ ⊤ := by
    intro h
    rw [ENNReal.rpow_eq_top_iff] at h
    rcases h with ⟨_, hlt⟩ | ⟨htop, _⟩
    · linarith
    · exact hg_Lp.ne htop
  have hvar_lt_top : ∀ ν : Fin d → ℤ, var (unitCube d ν) < ⊤ := by
    intro ν
    by_contra h
    rw [not_lt, top_le_iff] at h
    have hle : (var (unitCube d ν)) ^ p ≤ (eLpNorm g (ENNReal.ofReal p) volume) ^ p :=
      le_trans (hE_bound ν) (le_trans (setLIntegral_le_lintegral _ _) (le_of_eq hLp_eq))
    rw [h, ENNReal.top_rpow_of_pos hp0, top_le_iff] at hle
    exact hLp_p_ne_top hle
  have hfin_cpt : IsFiniteMeasureOnCompacts var := by
    constructor
    intro K hK_cpt
    obtain ⟨R, hR⟩ := hK_cpt.exists_bound_of_continuousOn
      (continuous_id : Continuous (fun x : Space d => x)).continuousOn
    let R' : ℝ := max R 0
    let N : ℕ := ⌈R'⌉₊ + 1
    let M_N : Finset (Fin d → ℤ) := Fintype.piFinset fun _ : Fin d => Finset.Icc (-(N : ℤ)) (N : ℤ)
    have hK_sub : K ⊆ ⋃ m ∈ M_N, unitCube d m := by
      intro x hx
      have hxR : ‖x‖ ≤ R' := le_trans (hR x hx) (le_max_left R 0)
      simp only [Set.mem_iUnion, exists_prop]
      refine ⟨fun i : Fin d => ⌊x i⌋, ?_, fun i => ⟨Int.floor_le (x i), Int.lt_floor_add_one (x i)⟩⟩
      simp only [M_N, Fintype.mem_piFinset, Finset.mem_Icc]
      intro i
      have hcoord : |x i| ≤ R' := by
        rw [← Real.norm_eq_abs]
        exact le_trans (PiLp.norm_apply_le x i) hxR
      have hRN : R' < (N : ℝ) := by
        have h1 : R' ≤ (⌈R'⌉₊ : ℝ) := Nat.le_ceil R'
        have h2 : (⌈R'⌉₊ : ℝ) < (N : ℝ) := by simp only [N, Nat.cast_add, Nat.cast_one]; linarith
        linarith
      have hlo : -((N : ℤ) : ℝ) < (⌊x i⌋ : ℝ) + 1 := by
        have := abs_le.mp hcoord
        have hcast : ((N : ℤ) : ℝ) = (N : ℝ) := Int.cast_natCast N
        linarith [Int.lt_floor_add_one (x i)]
      have hhi : (⌊x i⌋ : ℝ) < (N : ℝ) := by
        have := abs_le.mp hcoord
        linarith [Int.floor_le (x i)]
      have hlo' : -(N : ℤ) < ⌊x i⌋ + 1 := by exact_mod_cast hlo
      have hhi' : ⌊x i⌋ < (N : ℤ) := by exact_mod_cast hhi
      omega
    have hunion_lt : ∀ s : Finset (Fin d → ℤ), var (⋃ m ∈ s, unitCube d m) < ⊤ := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert m s _ ih =>
        have hunion : (⋃ k ∈ insert m s, unitCube d k) = unitCube d m ∪ ⋃ k ∈ s, unitCube d k := by
          ext x; simp [Set.mem_iUnion]
        rw [hunion]
        exact lt_of_le_of_lt (measure_union_le _ _) (ENNReal.add_lt_top.mpr ⟨hvar_lt_top m, ih⟩)
    exact lt_of_le_of_lt (measure_mono hK_sub) (hunion_lt M_N)
  let μ : LocallyFiniteComplexMeasure d := ⟨var, hfin_cpt, dens, hdens_meas, hdens_norm⟩
  refine ⟨μ, ?_, ?_⟩
  · unfold unitCellNorm
    calc (∑' ν : Fin d → ℤ, (var (unitCube d ν)) ^ p) ^ (1 / p)
        ≤ ((eLpNorm g (ENNReal.ofReal p) volume) ^ p) ^ (1 / p) :=
          ENNReal.rpow_le_rpow hsum_le (by positivity)
      _ = eLpNorm g (ENNReal.ofReal p) volume := by
          rw [one_div, ENNReal.rpow_rpow_inv hp0.ne']
  · intro K hK_meas
    let K₀ : Space d → ℂ := hK_meas.mk K
    have hK₀_sm : StronglyMeasurable K₀ := hK_meas.stronglyMeasurable_mk
    have hK₀_ae : K =ᵐ[volume] K₀ := hK_meas.ae_eq_mk
    have hconv_ae : convWithMeasure K μ =ᵐ[volume] convWithMeasure K₀ μ :=
      convWithMeasure_ae_congr hK₀_ae μ
    have hconv_pt : ∀ x : Space d,
        convWithMeasure K₀ μ x = ∫ u : Space (d - 1), K₀ (x - Φ u) * g₀ u := by
      intro x
      unfold convWithMeasure
      change ∫ y : Space d, K₀ (x - y) * dens y ∂(Measure.map Φ ν_base) = _
      have hfm : StronglyMeasurable (fun y : Space d => K₀ (x - y) * dens y) :=
        (hK₀_sm.comp_measurable (continuous_const.sub continuous_id).measurable).mul
          hdens_meas.stronglyMeasurable
      rw [integral_map_of_stronglyMeasurable hΦ_meas hfm]
      change ∫ u : Space (d - 1), K₀ (x - Φ u) * dens (Φ u)
          ∂(volume.withDensity fun u => (w u : ℝ≥0∞)) = _
      rw [integral_withDensity_eq_integral_smul hw_meas]
      congr 1; funext u
      rw [NNReal.smul_def, Complex.real_smul, ← mul_assoc, mul_comm ((w u : ℝ) : ℂ), mul_assoc,
          hwnorm_dens u]
    have hgraph_ae :
        (fun x : Space d => ∫ u : Space (d - 1), K (x - Φ u) * g u) =ᵐ[volume]
          (fun x : Space d => ∫ u : Space (d - 1), K₀ (x - Φ u) * g₀ u) := by
      let S_K : Set (Space d) := {z : Space d | K z ≠ K₀ z}
      let N_K : Set (Space d) := toMeasurable volume S_K
      have hNK_meas : MeasurableSet N_K := measurableSet_toMeasurable volume S_K
      have hSKN : S_K ⊆ N_K := subset_toMeasurable volume S_K
      have hNK_vol : volume N_K = 0 := by rw [measure_toMeasurable S_K]; exact ae_iff.mp hK₀_ae
      let F_K : Space d × Space (d - 1) → ℝ≥0∞ :=
        fun q => N_K.indicator (fun _ => (1 : ℝ≥0∞)) (q.1 - Φ q.2)
      have hFK_meas : Measurable F_K :=
        measurable_const.indicator
          (hNK_meas.preimage
            ((continuous_fst.sub continuous_snd).measurable.comp
              (measurable_fst.prodMk (hΦ_meas.comp measurable_snd))))
      have hswap_K : ∫⁻ x : Space d, ∫⁻ u : Space (d - 1), F_K (x, u) = 0 := by
        rw [lintegral_lintegral_swap (f := fun x u => F_K (x, u)) hFK_meas.aemeasurable]
        have hinner : ∀ u : Space (d - 1), ∫⁻ x : Space d, F_K (x, u) = 0 := by
          intro u
          have heq : (fun x : Space d => F_K (x, u)) =
              fun x : Space d => N_K.indicator (fun _ => (1 : ℝ≥0∞)) (-(Φ u) + x) := by
            funext x; simp only [F_K, sub_eq_neg_add]
          rw [heq, lintegral_add_left_eq_self (fun x => N_K.indicator (fun _ => (1 : ℝ≥0∞)) x) (-(Φ u)),
              lintegral_indicator hNK_meas, lintegral_const, Measure.restrict_apply_univ, hNK_vol,
              mul_zero]
        simp [hinner]
      have hae_x : ∀ᵐ x ∂volume, ∫⁻ u : Space (d - 1), F_K (x, u) = 0 :=
        (lintegral_eq_zero_iff hFK_meas.lintegral_prod_right').mp hswap_K
      filter_upwards [hae_x] with x hx
      have hFKx_meas : Measurable (fun u : Space (d - 1) => F_K (x, u)) :=
        hFK_meas.comp (measurable_const.prodMk measurable_id)
      have hae_u : ∀ᵐ u ∂volume, F_K (x, u) = 0 := (lintegral_eq_zero_iff hFKx_meas).mp hx
      refine integral_congr_ae ?_
      filter_upwards [hae_u, hg₀_ae] with u hu hgu
      have hKeq : K (x - Φ u) = K₀ (x - Φ u) := by
        by_contra hne
        have h1 : F_K (x, u) = 1 := by simp [F_K, Set.indicator_apply, hSKN hne]
        rw [h1] at hu
        exact one_ne_zero hu
      rw [hKeq, hgu]
    exact hgraph_ae.trans ((Filter.EventuallyEq.of_eq (funext hconv_pt).symm).trans hconv_ae.symm)

/-- **Section 7.3 (Theorem 1.1(iii))**: Unit-cell singular measures and measurable
hypersurface graphs from `DiscreteSphereBound d p`. -/
theorem thm_1_1_iii_from_discrete
    (d : ℕ) (hd : 3 ≤ d) (p a b : ℝ) (hp1 : 1 < p) (hpc : p < pCrit d)
    (ha : 0 < a) (hab : a < b)
    (hSph : DiscreteSphereBound d p) :
    ∃ C : ℝ, 0 < C ∧
      (∀ (K : Space d → ℂ),
        AEStronglyMeasurable K volume →
        (∀ x₁ x₂ : Space d, ‖x₁‖ = ‖x₂‖ → K x₁ = K x₂) →
        eLpNorm K (ENNReal.ofReal p) volume < ⊤ →
        DistFourierSuppIn K {ξ : Space d | a ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ b} →
        ∀ (μ : LocallyFiniteComplexMeasure d),
          unitCellNorm p μ < ⊤ →
          eLpNorm (convWithMeasure K μ) (ENNReal.ofReal p) volume ≤
            ENNReal.ofReal C * eLpNorm K (ENNReal.ofReal p) volume * unitCellNorm p μ) ∧
      (∀ (K : Space d → ℂ),
        AEStronglyMeasurable K volume →
        (∀ x₁ x₂ : Space d, ‖x₁‖ = ‖x₂‖ → K x₁ = K x₂) →
        eLpNorm K (ENNReal.ofReal p) volume < ⊤ →
        DistFourierSuppIn K {ξ : Space d | a ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ b} →
        ∀ (Γ : Space (d - 1) → ℝ), Measurable Γ →
        ∀ (g : Space (d - 1) → ℂ),
          AEStronglyMeasurable g volume →
          eLpNorm g (ENNReal.ofReal p) volume < ⊤ →
          eLpNorm (fun x : Space d =>
              ∫ u : Space (d - 1), K (x - embedGraph d Γ u) * g u)
            (ENNReal.ofReal p) volume ≤
            ENNReal.ofReal C * eLpNorm K (ENNReal.ofReal p) volume *
              eLpNorm g (ENNReal.ofReal p) volume) := by
  have hp2 : p < 2 := lt_trans hpc (pCrit_lt_two hd)
  obtain ⟨χ, hχ_smooth, hχ_cpt, hχ_supp, hχ_one⟩ := exists_radial_cutoff_nhds ha hab
  obtain ⟨C_in, hC_in_pos, hIn⟩ :=
    inner_kernel_conv_measure_bound hd hp1 hχ_smooth hχ_cpt hχ_supp
  obtain ⟨C_out, hC_out_pos, hOut⟩ :=
    outer_kernel_conv_measure_bound hd hp1 hp2 hSph hχ_smooth hχ_cpt hχ_supp
  have hMeasBound :
      ∀ (K : Space d → ℂ),
        AEStronglyMeasurable K volume →
        (∀ x₁ x₂ : Space d, ‖x₁‖ = ‖x₂‖ → K x₁ = K x₂) →
        eLpNorm K (ENNReal.ofReal p) volume < ⊤ →
        DistFourierSuppIn K {ξ : Space d | a ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ b} →
        ∀ (μ : LocallyFiniteComplexMeasure d),
          unitCellNorm p μ < ⊤ →
          eLpNorm (convWithMeasure K μ) (ENNReal.ofReal p) volume ≤
            ENNReal.ofReal (C_in + C_out) * eLpNorm K (ENNReal.ofReal p) volume *
              unitCellNorm p μ := by
    intro K hK_meas hK_rad hK_Lp hK_supp μ hμ
    have hK_eq := radial_reproducing_conv hp1 hp2 ha hab hχ_smooth hχ_cpt hχ_supp hχ_one
      hK_meas hK_Lp hK_supp
    have hconv_eq := convWithMeasure_ae_congr hK_eq μ
    rw [eLpNorm_congr_ae hconv_eq]
    obtain ⟨hsplit, hmeas_in, hmeas_out⟩ :=
      conv_reproducing_split_in_out hp1 hp2 hχ_smooth hχ_cpt hχ_supp hK_meas hK_Lp μ hμ
    have hfun_eq :
        convWithMeasure
          (fun y : Space d =>
            ∫ z : Space d, invFourierTransform (fun ξ : Space d => χ ‖ξ‖) (y - z) * K z) μ =
        (fun x : Space d =>
          convWithMeasure
            (fun y : Space d =>
              ∫ z : Space d,
                invFourierTransform (fun ξ : Space d => χ ‖ξ‖) (y - z) *
                  (if ‖z‖ < 1 then K z else 0)) μ x +
          convWithMeasure
            (fun y : Space d =>
              ∫ z : Space d,
                invFourierTransform (fun ξ : Space d => χ ‖ξ‖) (y - z) *
                  (if 1 ≤ ‖z‖ then K z else 0)) μ x) := funext hsplit
    rw [hfun_eq]
    calc eLpNorm _ (ENNReal.ofReal p) volume
        ≤ eLpNorm _ (ENNReal.ofReal p) volume + eLpNorm _ (ENNReal.ofReal p) volume :=
          eLpNorm_add_le_of_one_lt hp1 hmeas_in hmeas_out
      _ ≤ ENNReal.ofReal C_in * eLpNorm K (ENNReal.ofReal p) volume * unitCellNorm p μ +
          ENNReal.ofReal C_out * eLpNorm K (ENNReal.ofReal p) volume * unitCellNorm p μ :=
          add_le_add (hIn K hK_meas hK_Lp μ hμ) (hOut K hK_meas hK_rad hK_Lp μ hμ)
      _ = ENNReal.ofReal (C_in + C_out) * eLpNorm K (ENNReal.ofReal p) volume *
            unitCellNorm p μ := by
          rw [ENNReal.ofReal_add hC_in_pos.le hC_out_pos.le, add_mul, add_mul]
  refine ⟨C_in + C_out, add_pos hC_in_pos hC_out_pos, hMeasBound, ?_⟩
  intro K hK_meas hK_rad hK_Lp hK_supp Γ hΓ_meas g hg_meas hg_Lp
  obtain ⟨μ, hμ_norm, hμ_conv⟩ := graph_pushforward_measure hd hp1 Γ hΓ_meas g hg_meas hg_Lp
  have hμ_fin : unitCellNorm p μ < ⊤ := lt_of_le_of_lt hμ_norm hg_Lp
  rw [eLpNorm_congr_ae (hμ_conv K hK_meas)]
  exact le_trans (hMeasBound K hK_meas hK_rad hK_Lp hK_supp μ hμ_fin)
    (mul_le_mul' le_rfl hμ_norm)

/-! ### 6. Section 7.4 Helpers and Proof (`thm_1_2_ii_from_discrete`) -/

private lemma exists_radial_cutoff_on_tsupport {d : ℕ}
    (χ : Space d → ℂ) (hχ_cpt : HasCompactSupport χ) (hχ_zero : (0 : Space d) ∉ tsupport χ) :
    ∃ χ₀ : ℝ → ℂ,
      ContDiff ℝ (∞ : WithTop ℕ∞) χ₀ ∧ HasCompactSupport χ₀ ∧
      tsupport χ₀ ⊆ Ioi (0 : ℝ) ∧
      (∀ ρ : ℝ, starRingEnd ℂ (χ₀ ρ) = χ₀ ρ) ∧
      (∀ ξ ∈ tsupport χ, χ₀ ‖ξ‖ = 1) := by
  by_cases hne : (tsupport χ).Nonempty
  · obtain ⟨ξ_min, hmin_mem, hmin⟩ := hχ_cpt.exists_isMinOn hne continuous_norm.continuousOn
    obtain ⟨ξ_max, hmax_mem, hmax⟩ := hχ_cpt.exists_isMaxOn hne continuous_norm.continuousOn
    have hmin_ne : ξ_min ≠ 0 := fun h => hχ_zero (h ▸ hmin_mem)
    have ha : 0 < ‖ξ_min‖ := norm_pos_iff.mpr hmin_ne
    have hle : ‖ξ_min‖ ≤ ‖ξ_max‖ := hmin hmax_mem
    obtain ⟨χ₀, _, hχ₀_sm, hχ₀_cpt, hχ₀_Ioo, hχ₀_real, hχ₀_one, _, _, _, _⟩ :=
      exists_nested_real_cutoffs (a := ‖ξ_min‖) (b := ‖ξ_max‖ + 1) ha (by linarith)
    refine ⟨χ₀, hχ₀_sm, hχ₀_cpt, ?_, hχ₀_real, ?_⟩
    · intro ρ hρ
      have h := hχ₀_Ioo hρ
      exact show 0 < ρ by linarith [h.1]
    · intro ξ hξ
      have hle_max : ‖ξ‖ ≤ ‖ξ_max‖ := hmax hξ
      exact hχ₀_one ‖ξ‖ ⟨hmin hξ, by linarith⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    obtain ⟨χ₀, _, hχ₀_sm, hχ₀_cpt, hχ₀_Ioo, hχ₀_real, _, _, _, _, _⟩ :=
      exists_nested_real_cutoffs (a := 1) (b := 2) (by norm_num) (by norm_num)
    refine ⟨χ₀, hχ₀_sm, hχ₀_cpt, ?_, hχ₀_real, ?_⟩
    · intro ρ hρ
      have h := hχ₀_Ioo hρ
      exact show 0 < ρ by linarith [h.1]
    · intro ξ hξ
      rw [hne] at hξ
      exact False.elim hξ

private lemma rpow_mul_cutoff_props (s : ℝ) {χ₀ : ℝ → ℂ}
    (hχ₀_smooth : ContDiff ℝ (∞ : WithTop ℕ∞) χ₀)
    (hχ₀_cpt : HasCompactSupport χ₀) (hχ₀_supp : tsupport χ₀ ⊆ Ioi (0 : ℝ)) :
    let χt₀ : ℝ → ℂ := fun ρ => ((ρ ^ s : ℝ) : ℂ) * χ₀ ρ
    ContDiff ℝ (∞ : WithTop ℕ∞) χt₀ ∧ HasCompactSupport χt₀ ∧ tsupport χt₀ ⊆ Ioi (0 : ℝ) := by
  dsimp only
  let χt₀ : ℝ → ℂ := fun ρ => ((ρ ^ s : ℝ) : ℂ) * χ₀ ρ
  have hts_sub : tsupport χt₀ ⊆ tsupport χ₀ :=
    closure_mono fun ρ hρ h0 => hρ (by simp [χt₀, h0])
  refine ⟨?_, hχ₀_cpt.of_isClosed_subset (isClosed_tsupport χt₀) hts_sub, hts_sub.trans hχ₀_supp⟩
  rw [contDiff_iff_contDiffAt]
  intro ρ
  by_cases hρ : ρ ∈ tsupport χ₀
  · have hρ_ne : ρ ≠ 0 := ne_of_gt (hχ₀_supp hρ)
    have hrpow : ContDiffAt ℝ (∞ : WithTop ℕ∞) (fun t : ℝ => t ^ s) ρ :=
      (contDiffWithinAt_id.rpow_const_of_ne hρ_ne).contDiffAt Filter.univ_mem
    exact (Complex.ofRealCLM.contDiff.contDiffAt.comp ρ hrpow).mul hχ₀_smooth.contDiffAt
  · have hopen : IsOpen (tsupport χ₀)ᶜ := (isClosed_tsupport χ₀).isOpen_compl
    have hev : χt₀ =ᶠ[nhds ρ] fun _ => (0 : ℂ) := by
      filter_upwards [hopen.mem_nhds hρ] with t ht
      have h0 : χ₀ t = 0 := by
        by_contra hne
        exact ht (subset_tsupport χ₀ hne)
      simp [χt₀, h0]
    exact contDiffAt_const.congr_of_eventuallyEq hev

private lemma freqProj_eLpNorm_le (d : ℕ) (q : ℝ) (hq1 : 1 < q)
    (χ : Space d → ℂ) (hχ_smooth : ContDiff ℝ (∞ : WithTop ℕ∞) χ)
    (hχ_cpt : HasCompactSupport χ) :
    ∃ C_χ : ℝ, 0 < C_χ ∧
      ∀ (f : SchwartzMap (Space d) ℂ),
        eLpNorm (freqProj χ (fun x => f x)) (ENNReal.ofReal q) volume ≤
          ENNReal.ofReal C_χ * eLpNorm (fun x => f x) (ENNReal.ofReal q) volume := by
  obtain ⟨hK_cont, _⟩ := invFourierTransform_continuous_and_bound hχ_smooth.continuous hχ_cpt
  obtain ⟨C_χ, hC_χ, hK_L1⟩ := smooth_compact_invFourier_L1_bound hχ_smooth hχ_cpt
  have hχ_int : Integrable χ volume := hχ_smooth.continuous.integrable_of_hasCompactSupport hχ_cpt
  refine ⟨C_χ, hC_χ, fun f => ?_⟩
  have hf_cont : Continuous (fun x => f x) := (f.smooth ⊤).continuous
  have hconv : freqProj χ (fun x => f x) =
      fun x => ∫ z : Space d, invFourierTransform χ (x - z) * f z := by
    funext x
    exact (conv_invFourier_eq_invFourier_mul_of_cont hχ_smooth.continuous hχ_int hf_cont
      f.integrable x).symm
  rw [hconv]
  exact le_trans
    (young_conv_eLpNorm_le hq1 hK_cont.aestronglyMeasurable hf_cont.aestronglyMeasurable)
    (mul_le_mul' hK_L1 le_rfl)

private lemma integral_halfWaveAtom_mul_freqProj {d : ℕ}
    {χ : Space d → ℂ} (hχ_smooth : ContDiff ℝ (∞ : WithTop ℕ∞) χ)
    (hχ_cpt : HasCompactSupport χ) (hχ_zero : (0 : Space d) ∉ tsupport χ)
    {χ₀ : ℝ → ℂ} (hχ₀_smooth : ContDiff ℝ (∞ : WithTop ℕ∞) χ₀)
    (hχ₀_cpt : HasCompactSupport χ₀) (hχ₀_supp : tsupport χ₀ ⊆ Ioi (0 : ℝ))
    (hχ₀_real : ∀ ρ : ℝ, starRingEnd ℂ (χ₀ ρ) = χ₀ ρ)
    (hχ₀_one : ∀ ξ ∈ tsupport χ, χ₀ ‖ξ‖ = 1)
    (f : SchwartzMap (Space d) ℂ)
    (P : Param d) (hP_r : 1 ≤ P.2) :
    Integrable (fun x : Space d =>
        halfWaveAtom (fun ρ => ((ρ ^ sDecay d : ℝ) : ℂ) * χ₀ ρ) P x *
          starRingEnd ℂ (freqProj χ (fun z => f z) x)) volume ∧
      ∫ x : Space d,
          halfWaveAtom (fun ρ => ((ρ ^ sDecay d : ℝ) : ℂ) * χ₀ ρ) P x *
            starRingEnd ℂ (freqProj χ (fun z => f z) x) =
        ((P.2 ^ sDecay d : ℝ) : ℂ) *
          starRingEnd ℂ (halfWave P.2 (freqProj χ (fun z => f z)) P.1) := by
  let g₁ : Space d → ℂ := fun ξ =>
    ((P.2 ^ sDecay d : ℝ) : ℂ) * χ₀ ‖ξ‖ * ePhase (-(‖ξ‖ * P.2 + inner ℝ P.1 ξ))
  let g₂ : Space d → ℂ := fun ξ => χ ξ * fourierTransform (fun z => f z) ξ
  have hχ₀_0 : χ₀ 0 = 0 := by
    by_contra hne
    have hpos : (0 : ℝ) < 0 := hχ₀_supp (subset_tsupport χ₀ hne)
    exact lt_irrefl 0 hpos
  have hHW_eq : halfWaveAtom (fun ρ => ((ρ ^ sDecay d : ℝ) : ℂ) * χ₀ ρ) P =
      invFourierTransform g₁ := by
    funext x
    unfold halfWaveAtom invFourierTransform
    congr 1; funext ξ
    congr 1
    by_cases h0 : ‖ξ‖ = 0
    · simp [g₁, h0, hχ₀_0]
    · have hξ_pos : 0 < ‖ξ‖ := lt_of_le_of_ne (norm_nonneg ξ) (Ne.symm h0)
      have hP_pos : 0 < P.2 := by linarith
      have hrpow : (P.2 / ‖ξ‖) ^ sDecay d * ‖ξ‖ ^ sDecay d = P.2 ^ sDecay d := by
        rw [← Real.mul_rpow (div_nonneg hP_pos.le hξ_pos.le) hξ_pos.le, div_mul_cancel₀ _ h0]
      dsimp only
      rw [if_neg h0, Complex.real_smul]
      dsimp only [g₁]
      calc (((P.2 / ‖ξ‖) ^ sDecay d : ℝ) : ℂ) *
            ((((‖ξ‖ ^ sDecay d : ℝ) : ℂ) * χ₀ ‖ξ‖) * ePhase (-(‖ξ‖ * P.2 + inner ℝ P.1 ξ)))
          = ((((P.2 / ‖ξ‖) ^ sDecay d * ‖ξ‖ ^ sDecay d : ℝ) : ℂ) * χ₀ ‖ξ‖) *
              ePhase (-(‖ξ‖ * P.2 + inner ℝ P.1 ξ)) := by push_cast; ring
        _ = ((P.2 ^ sDecay d : ℝ) : ℂ) * χ₀ ‖ξ‖ * ePhase (-(‖ξ‖ * P.2 + inner ℝ P.1 ξ)) := by
            rw [hrpow]
  obtain ⟨hχ₀_rad_sm, hχ₀_rad_cpt⟩ :=
    contDiff_radial_of_tsupport_Ioi (d := d) hχ₀_smooth hχ₀_cpt hχ₀_supp
  obtain ⟨a₀, _, ha₀, _, hχ₀_Ioo⟩ := exists_Ioo_bounds_of_compact_subset_Ioi hχ₀_cpt hχ₀_supp
  have hg₁_cpt : HasCompactSupport g₁ := by
    have hsub : tsupport g₁ ⊆ tsupport (fun ξ : Space d => χ₀ ‖ξ‖) :=
      closure_mono fun ξ hξ h0 => hξ (by simp [g₁, h0])
    exact hχ₀_rad_cpt.of_isClosed_subset (isClosed_tsupport g₁) hsub
  have hg₁_smooth : ContDiff ℝ (∞ : WithTop ℕ∞) g₁ := by
    rw [contDiff_iff_contDiffAt]
    intro ξ
    by_cases hξ : ξ = 0
    · subst hξ
      have hev : g₁ =ᶠ[nhds (0 : Space d)] fun _ => (0 : ℂ) := by
        filter_upwards [Metric.ball_mem_nhds (0 : Space d) ha₀] with x hx
        rw [Metric.mem_ball, dist_zero_right] at hx
        have h0 : χ₀ ‖x‖ = 0 := by
          by_contra hne
          have hlt := (hχ₀_Ioo (subset_tsupport χ₀ hne)).1
          linarith
        simp [g₁, h0]
      exact contDiffAt_const.congr_of_eventuallyEq hev
    · let innerP : Space d →L[ℝ] ℝ :=
        { toFun := fun x => inner ℝ P.1 x
          map_add' := fun x y => inner_add_right P.1 x y
          map_smul' := fun r x => by simp only [inner_smul_right, RingHom.id_apply, smul_eq_mul]
          cont := continuous_const.inner continuous_id }
      have hphase_arg : ContDiffAt ℝ (∞ : WithTop ℕ∞)
          (fun x : Space d => -(‖x‖ * P.2 + inner ℝ P.1 x)) ξ :=
        (((contDiffAt_norm_of_ne_zero hξ).mul contDiffAt_const).add innerP.contDiff.contDiffAt).neg
      have hphase_sm : ContDiffAt ℝ (∞ : WithTop ℕ∞)
          (fun x : Space d => ePhase (-(‖x‖ * P.2 + inner ℝ P.1 x))) ξ :=
        contDiff_ePhase.contDiffAt.comp ξ hphase_arg
      exact (contDiffAt_const.mul hχ₀_rad_sm.contDiffAt).mul hphase_sm
  have hg₂_cpt : HasCompactSupport g₂ := by
    have hsub : tsupport g₂ ⊆ tsupport χ :=
      closure_mono fun ξ hξ h0 => hξ (by simp [g₂, h0])
    exact hχ_cpt.of_isClosed_subset (isClosed_tsupport g₂) hsub
  have hg₂_smooth : ContDiff ℝ (∞ : WithTop ℕ∞) g₂ :=
    hχ_smooth.mul (schwartz_fourier_contDiff f)
  have hg₂_int : Integrable g₂ volume := hg₂_smooth.continuous.integrable_of_hasCompactSupport hg₂_cpt
  have hK₁_int : Integrable (invFourierTransform g₁) volume :=
    smooth_compact_invFourier_integrable hg₁_smooth hg₁_cpt
  obtain ⟨hK₁_cont, _⟩ := invFourierTransform_continuous_and_bound hg₁_smooth.continuous hg₁_cpt
  obtain ⟨hK₂_cont, C₂, hC₂_nn, hK₂_bound⟩ :=
    invFourierTransform_continuous_and_bound hg₂_smooth.continuous hg₂_cpt
  have hint_prod : Integrable
      (fun x : Space d => invFourierTransform g₁ x * starRingEnd ℂ (invFourierTransform g₂ x)) volume := by
    refine ⟨(hK₁_cont.mul (continuous_star.comp hK₂_cont)).aestronglyMeasurable, ?_⟩
    change ∫⁻ x : Space d, ‖invFourierTransform g₁ x * starRingEnd ℂ (invFourierTransform g₂ x)‖ₑ < ⊤
    have hle : ∫⁻ x : Space d, ‖invFourierTransform g₁ x * starRingEnd ℂ (invFourierTransform g₂ x)‖ₑ ≤
        ENNReal.ofReal C₂ * ∫⁻ x : Space d, ‖invFourierTransform g₁ x‖ₑ := by
      calc ∫⁻ x : Space d, ‖invFourierTransform g₁ x * starRingEnd ℂ (invFourierTransform g₂ x)‖ₑ
          ≤ ∫⁻ x : Space d, ENNReal.ofReal C₂ * ‖invFourierTransform g₁ x‖ₑ := by
            refine lintegral_mono fun x => ?_
            rw [← ofReal_norm_eq_enorm', norm_mul, Complex.norm_conj,
                ← ofReal_norm_eq_enorm', ← ENNReal.ofReal_mul hC₂_nn, mul_comm]
            exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hK₂_bound x) (norm_nonneg _))
        _ = ENNReal.ofReal C₂ * ∫⁻ x : Space d, ‖invFourierTransform g₁ x‖ₑ :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    exact lt_of_le_of_lt hle (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hK₁_int.2)
  refine ⟨?_, ?_⟩
  · rw [hHW_eq]
    exact hint_prod
  · rw [hHW_eq]
    have hconj_K₂ : ∀ x : Space d,
        starRingEnd ℂ (invFourierTransform g₂ x) =
          ∫ η : Space d, starRingEnd ℂ (g₂ η) * ePhase (-inner ℝ x η) := by
      intro x
      have hint_x : Integrable (fun η : Space d => g₂ η * ePhase (inner ℝ x η)) volume := by
        refine hg₂_int.norm.mono'
          (hg₂_smooth.continuous.mul
            (continuous_ePhase.comp (continuous_const.inner continuous_id))).aestronglyMeasurable ?_
        filter_upwards with η
        simp [norm_mul, norm_ePhase]
      unfold invFourierTransform
      rw [integral_conj_eq hint_x]
      congr 1; funext η
      rw [map_mul, ePhase_conj]
    let H : Space d → Space d → ℂ := fun x η =>
      invFourierTransform g₁ x * (starRingEnd ℂ (g₂ η) * ePhase (-inner ℝ x η))
    have hH_cont : Continuous (Function.uncurry H) :=
      (hK₁_cont.comp continuous_fst).mul
        (((continuous_star.comp hg₂_smooth.continuous).comp continuous_snd).mul
          (continuous_ePhase.comp (continuous_fst.inner continuous_snd).neg))
    have hH_enorm_meas : Measurable (fun p : Space d × Space d => ‖Function.uncurry H p‖ₑ) := by
      have heq : (fun p : Space d × Space d => ‖Function.uncurry H p‖ₑ) =
          fun p => ENNReal.ofReal ‖Function.uncurry H p‖ := by
        funext p; exact (ofReal_norm_eq_enorm' _).symm
      rw [heq]
      exact ENNReal.continuous_ofReal.measurable.comp (continuous_norm.comp hH_cont).measurable
    have hH_fin : ∫⁻ p : Space d × Space d, ‖Function.uncurry H p‖ₑ ∂(volume.prod volume) < ⊤ := by
      rw [lintegral_prod _ hH_enorm_meas.aemeasurable]
      have hpt : ∀ x η : Space d, ‖Function.uncurry H (x, η)‖ₑ = ‖invFourierTransform g₁ x‖ₑ * ‖g₂ η‖ₑ := by
        intro x η
        dsimp only [Function.uncurry, H]
        rw [← ofReal_norm_eq_enorm', norm_mul, norm_mul, Complex.norm_conj, norm_ePhase, mul_one,
            ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm_eq_enorm', ofReal_norm_eq_enorm']
      have hinner : ∀ x : Space d,
          (∫⁻ η : Space d, ‖Function.uncurry H (x, η)‖ₑ) =
            ‖invFourierTransform g₁ x‖ₑ * ∫⁻ η : Space d, ‖g₂ η‖ₑ := by
        intro x
        simp_rw [hpt x]
        have hne : ‖invFourierTransform g₁ x‖ₑ ≠ ⊤ := by
          rw [← ofReal_norm_eq_enorm']; exact ENNReal.ofReal_ne_top
        exact lintegral_const_mul' _ _ hne
      simp_rw [hinner]
      have hK₁_enorm : Measurable (fun x : Space d => ‖invFourierTransform g₁ x‖ₑ) := by
        have heq : (fun x : Space d => ‖invFourierTransform g₁ x‖ₑ) =
            fun x => ENNReal.ofReal ‖invFourierTransform g₁ x‖ := by
          funext x; exact (ofReal_norm_eq_enorm' _).symm
        rw [heq]
        exact ENNReal.continuous_ofReal.measurable.comp (continuous_norm.comp hK₁_cont).measurable
      rw [lintegral_mul_const _ hK₁_enorm]
      exact ENNReal.mul_lt_top hK₁_int.2 hg₂_int.2
    have hH_int : Integrable (Function.uncurry H) (volume.prod volume) :=
      ⟨hH_cont.aestronglyMeasurable, hH_fin⟩
    have hpt_alg : ∀ η : Space d,
        starRingEnd ℂ (g₂ η) * g₁ η =
          ((P.2 ^ sDecay d : ℝ) : ℂ) *
            starRingEnd ℂ ((ePhase (P.2 * ‖η‖) * g₂ η) * ePhase (inner ℝ P.1 η)) := by
      intro η
      dsimp only [g₁, g₂]
      have hχ_mul : starRingEnd ℂ (χ η) * χ₀ ‖η‖ = starRingEnd ℂ (χ η) := by
        by_cases h0 : χ η = 0
        · simp [h0]
        · rw [hχ₀_one η (subset_tsupport χ h0), mul_one]
      have hph : ePhase (-(‖η‖ * P.2 + inner ℝ P.1 η)) =
          starRingEnd ℂ (ePhase (P.2 * ‖η‖) * ePhase (inner ℝ P.1 η)) := by
        rw [map_mul, ePhase_conj, ePhase_conj, ← ePhase_add]
        congr 1; ring
      simp only [hph, map_mul]
      calc starRingEnd ℂ (χ η) * starRingEnd ℂ (fourierTransform (fun z => f z) η) *
            (((P.2 ^ sDecay d : ℝ) : ℂ) * χ₀ ‖η‖ *
              (starRingEnd ℂ (ePhase (P.2 * ‖η‖)) * starRingEnd ℂ (ePhase (inner ℝ P.1 η))))
          = ((P.2 ^ sDecay d : ℝ) : ℂ) * (starRingEnd ℂ (χ η) * χ₀ ‖η‖) *
              starRingEnd ℂ (fourierTransform (fun z => f z) η) *
              (starRingEnd ℂ (ePhase (P.2 * ‖η‖)) * starRingEnd ℂ (ePhase (inner ℝ P.1 η))) := by ring
        _ = ((P.2 ^ sDecay d : ℝ) : ℂ) * starRingEnd ℂ (χ η) *
              starRingEnd ℂ (fourierTransform (fun z => f z) η) *
              (starRingEnd ℂ (ePhase (P.2 * ‖η‖)) * starRingEnd ℂ (ePhase (inner ℝ P.1 η))) := by
              rw [hχ_mul]
        _ = ((P.2 ^ sDecay d : ℝ) : ℂ) *
              (starRingEnd ℂ (ePhase (P.2 * ‖η‖)) *
                (starRingEnd ℂ (χ η) * starRingEnd ℂ (fourierTransform (fun z => f z) η)) *
                starRingEnd ℂ (ePhase (inner ℝ P.1 η))) := by ring
    have hint_hw : Integrable
        (fun η : Space d => (ePhase (P.2 * ‖η‖) * g₂ η) * ePhase (inner ℝ P.1 η)) volume := by
      refine hg₂_int.norm.mono'
        (((continuous_ePhase.comp (continuous_const.mul continuous_norm)).mul hg₂_smooth.continuous).mul
          (continuous_ePhase.comp (continuous_const.inner continuous_id))).aestronglyMeasurable ?_
      filter_upwards with η
      simp [norm_mul, norm_ePhase]
    have hhw_eq : halfWave P.2 (freqProj χ (fun z => f z)) P.1 =
        ∫ η : Space d, (ePhase (P.2 * ‖η‖) * g₂ η) * ePhase (inner ℝ P.1 η) := by
      unfold halfWave invFourierTransform freqProj
      refine integral_congr_ae (ae_of_all _ fun η => ?_)
      change (ePhase (P.2 * ‖η‖) * fourierTransform (invFourierTransform g₂) η) * ePhase (inner ℝ P.1 η) = _
      rw [fourier_invFourier_of_smooth_compact hg₂_smooth hg₂_cpt η]
    calc ∫ x : Space d, invFourierTransform g₁ x * starRingEnd ℂ (freqProj χ (fun z => f z) x)
        = ∫ x : Space d, ∫ η : Space d, H x η := by
          refine integral_congr_ae (ae_of_all _ fun x => ?_)
          change invFourierTransform g₁ x * starRingEnd ℂ (invFourierTransform g₂ x) = _
          rw [hconj_K₂ x, ← integral_const_mul]
      _ = ∫ η : Space d, ∫ x : Space d, H x η :=
          integral_integral_swap hH_int
      _ = ∫ η : Space d, starRingEnd ℂ (g₂ η) * fourierTransform (invFourierTransform g₁) η := by
          refine integral_congr_ae (ae_of_all _ fun η => ?_)
          have hre : ∀ x : Space d,
              H x η = starRingEnd ℂ (g₂ η) * (invFourierTransform g₁ x * ePhase (-inner ℝ x η)) :=
            fun x => by dsimp only [H]; ring
          simp_rw [hre]
          rw [integral_const_mul]
          rfl
      _ = ∫ η : Space d, starRingEnd ℂ (g₂ η) * g₁ η := by
          refine integral_congr_ae (ae_of_all _ fun η => ?_)
          dsimp only
          rw [fourier_invFourier_of_smooth_compact hg₁_smooth hg₁_cpt η]
      _ = ∫ η : Space d,
            ((P.2 ^ sDecay d : ℝ) : ℂ) *
              starRingEnd ℂ ((ePhase (P.2 * ‖η‖) * g₂ η) * ePhase (inner ℝ P.1 η)) := by
          refine integral_congr_ae (ae_of_all _ fun η => hpt_alg η)
      _ = ((P.2 ^ sDecay d : ℝ) : ℂ) *
            ∫ η : Space d, starRingEnd ℂ ((ePhase (P.2 * ‖η‖) * g₂ η) * ePhase (inner ℝ P.1 η)) :=
          integral_const_mul _ _
      _ = ((P.2 ^ sDecay d : ℝ) : ℂ) *
            starRingEnd ℂ (∫ η : Space d, (ePhase (P.2 * ‖η‖) * g₂ η) * ePhase (inner ℝ P.1 η)) := by
          rw [← integral_conj_eq hint_hw]
      _ = ((P.2 ^ sDecay d : ℝ) : ℂ) *
            starRingEnd ℂ (halfWave P.2 (freqProj χ (fun z => f z)) P.1) := by
          rw [← hhw_eq]

private lemma discrete_dual_halfWave_bound {d : ℕ} (hd : 3 ≤ d) {q : ℝ} (hq1 : 1 < q)
    {χ : Space d → ℂ} (hχ_smooth : ContDiff ℝ (∞ : WithTop ℕ∞) χ)
    (hχ_cpt : HasCompactSupport χ) (hχ_zero : (0 : Space d) ∉ tsupport χ)
    {χ₀ : ℝ → ℂ} (hχ₀_smooth : ContDiff ℝ (∞ : WithTop ℕ∞) χ₀)
    (hχ₀_cpt : HasCompactSupport χ₀) (hχ₀_supp : tsupport χ₀ ⊆ Ioi (0 : ℝ))
    (hχ₀_real : ∀ ρ : ℝ, starRingEnd ℂ (χ₀ ρ) = χ₀ ρ)
    (hχ₀_one : ∀ ξ ∈ tsupport χ, χ₀ ‖ξ‖ = 1)
    {C_hw : ℝ} (hC_hw : 0 < C_hw)
    (hHW_bound : ∀ (Pset : Finset (Param d)), IsParamSeparated 1 Pset →
      (∀ P ∈ Pset, 1 ≤ P.2) →
      ∀ (c : Param d → ℂ),
        (eLpNorm
          (fun x => ∑ P ∈ Pset, c P * halfWaveAtom (fun ρ => ((ρ ^ sDecay d : ℝ) : ℂ) * χ₀ ρ) P x)
          (ENNReal.ofReal (q / (q - 1))) volume) ^ (q / (q - 1)) ≤
          ENNReal.ofReal (C_hw * ∑ P ∈ Pset, P.2 ^ (d - 1) * ‖c P‖ ^ (q / (q - 1))))
    (f : SchwartzMap (Space d) ℂ)
    (Pset : Finset (Param d)) (hSep : IsParamSeparated 1 Pset)
    (hP_r : ∀ P ∈ Pset, 1 ≤ P.2) :
    ∑ P ∈ Pset,
      ENNReal.ofReal (P.2 ^ (((d : ℝ) - 1) * (1 - q / 2))) *
        (ENNReal.ofReal ‖halfWave P.2 (freqProj χ (fun x => f x)) P.1‖) ^ q ≤
      ENNReal.ofReal (C_hw ^ (q - 1)) *
        (eLpNorm (freqProj χ (fun x => f x)) (ENNReal.ofReal q) volume) ^ q := by
  let p : ℝ := q / (q - 1)
  have hp1 : 1 < p := one_lt_conj_exp hq1
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  have hpq : p.HolderConjugate q := (holderConjugate_div hq1).symm
  have hp0_e : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  have hp_top_e : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  have hq0_e : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr hq0).ne'
  have hq_top_e : ENNReal.ofReal q ≠ ⊤ := ENNReal.ofReal_ne_top
  let χt₀ : ℝ → ℂ := fun ρ => ((ρ ^ sDecay d : ℝ) : ℂ) * χ₀ ρ
  let F : Space d → ℂ := freqProj χ (fun x => f x)
  let a : Param d → ℂ := fun P => halfWave P.2 F P.1
  let w : Param d → ℝ := fun P => P.2 ^ (((d : ℝ) - 1) * (1 - q / 2))
  let S : ℝ := ∑ P ∈ Pset, w P * ‖a P‖ ^ q
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun P hP =>
    mul_nonneg (Real.rpow_nonneg (by linarith [hP_r P hP]) _) (Real.rpow_nonneg (norm_nonneg _) _)
  have hLHS_eq :
      ∑ P ∈ Pset, ENNReal.ofReal (w P) * (ENNReal.ofReal ‖a P‖) ^ q = ENNReal.ofReal S := by
    rw [ENNReal.ofReal_sum_of_nonneg fun P hP =>
          mul_nonneg (Real.rpow_nonneg (by linarith [hP_r P hP]) _) (Real.rpow_nonneg (norm_nonneg _) _)]
    refine Finset.sum_congr rfl fun P hP => ?_
    rw [ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq0.le,
        ← ENNReal.ofReal_mul (Real.rpow_nonneg (by linarith [hP_r P hP]) _)]
  change ∑ P ∈ Pset, ENNReal.ofReal (w P) * (ENNReal.ofReal ‖a P‖) ^ q ≤
    ENNReal.ofReal (C_hw ^ (q - 1)) * (eLpNorm F (ENNReal.ofReal q) volume) ^ q
  rw [hLHS_eq]
  by_cases hS0 : S = 0
  · rw [hS0, ENNReal.ofReal_zero]; exact zero_le
  have hS_pos : 0 < S := lt_of_le_of_ne hS_nn (Ne.symm hS0)
  by_cases hFtop : eLpNorm F (ENNReal.ofReal q) volume = ⊤
  · rw [hFtop, ENNReal.top_rpow_of_pos hq0,
        ENNReal.mul_top (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hC_hw _)).ne']
    exact le_top
  let c : Param d → ℂ := fun P =>
    if a P = 0 then 0
    else ((w P * P.2 ^ (-sDecay d) * ‖a P‖ ^ (q - 1) : ℝ) : ℂ) * (a P / ((‖a P‖ : ℝ) : ℂ))
  have hc_term : ∀ P ∈ Pset,
      c P * (((P.2 ^ sDecay d : ℝ) : ℂ) * starRingEnd ℂ (a P)) = ((w P * ‖a P‖ ^ q : ℝ) : ℂ) := by
    intro P hP
    have hP_pos : 0 < P.2 := by linarith [hP_r P hP]
    dsimp only [c]
    split_ifs with ha0
    · rw [ha0, zero_mul, norm_zero, Real.zero_rpow hq0.ne', mul_zero, Complex.ofReal_zero]
    · have hna_pos : 0 < ‖a P‖ := norm_pos_iff.mpr ha0
      have hna_ne : ((‖a P‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hna_pos.ne'
      have hmul_conj : a P * starRingEnd ℂ (a P) = ((‖a P‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have hdiv_conj : a P / ((‖a P‖ : ℝ) : ℂ) * starRingEnd ℂ (a P) = ((‖a P‖ : ℝ) : ℂ) := by
        rw [div_mul_eq_mul_div, hmul_conj, sq, Complex.ofReal_mul, mul_div_cancel_right₀ _ hna_ne]
      have hr_cancel : P.2 ^ (-sDecay d) * P.2 ^ sDecay d = 1 := by
        rw [← Real.rpow_add hP_pos, neg_add_cancel, Real.rpow_zero]
      have hq_exp : ‖a P‖ ^ (q - 1) * ‖a P‖ = ‖a P‖ ^ q := by
        rw [← Real.rpow_add_one hna_pos.ne', sub_add_cancel]
      calc (((w P * P.2 ^ (-sDecay d) * ‖a P‖ ^ (q - 1) : ℝ) : ℂ) * (a P / ((‖a P‖ : ℝ) : ℂ))) *
              (((P.2 ^ sDecay d : ℝ) : ℂ) * starRingEnd ℂ (a P))
          = ((w P * (P.2 ^ (-sDecay d) * P.2 ^ sDecay d) * ‖a P‖ ^ (q - 1) : ℝ) : ℂ) *
              (a P / ((‖a P‖ : ℝ) : ℂ) * starRingEnd ℂ (a P)) := by push_cast; ring
        _ = ((w P * 1 * ‖a P‖ ^ (q - 1) : ℝ) : ℂ) * ((‖a P‖ : ℝ) : ℂ) := by rw [hr_cancel, hdiv_conj]
        _ = ((w P * (‖a P‖ ^ (q - 1) * ‖a P‖) : ℝ) : ℂ) := by push_cast; ring
        _ = ((w P * ‖a P‖ ^ q : ℝ) : ℂ) := by rw [hq_exp]
  have hc_norm : ∀ P ∈ Pset, P.2 ^ (d - 1) * ‖c P‖ ^ p = w P * ‖a P‖ ^ q := by
    intro P hP
    have hP_pos : 0 < P.2 := by linarith [hP_r P hP]
    dsimp only [c]
    split_ifs with ha0
    · rw [ha0, norm_zero, Real.zero_rpow hp0.ne', Real.zero_rpow hq0.ne', mul_zero, mul_zero]
    · have hna_pos : 0 < ‖a P‖ := norm_pos_iff.mpr ha0
      have hnn : 0 ≤ w P * P.2 ^ (-sDecay d) * ‖a P‖ ^ (q - 1) :=
        mul_nonneg (mul_nonneg (Real.rpow_nonneg hP_pos.le _) (Real.rpow_nonneg hP_pos.le _))
          (Real.rpow_nonneg hna_pos.le _)
      have hnorm_c : ‖((w P * P.2 ^ (-sDecay d) * ‖a P‖ ^ (q - 1) : ℝ) : ℂ) *
          (a P / ((‖a P‖ : ℝ) : ℂ))‖ = w P * P.2 ^ (-sDecay d) * ‖a P‖ ^ (q - 1) := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn,
            norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hna_pos.le,
            div_self hna_pos.ne', mul_one]
      rw [hnorm_c]
      have hwp : w P * P.2 ^ (-sDecay d) = P.2 ^ (((d : ℝ) - 1) * (1 - q / 2) - sDecay d) := by
        dsimp only [w]
        rw [← Real.rpow_add hP_pos]
        congr 1
      rw [hwp, Real.mul_rpow (Real.rpow_nonneg hP_pos.le _) (Real.rpow_nonneg hna_pos.le _),
          ← Real.rpow_mul hP_pos.le, ← Real.rpow_mul hna_pos.le, ← mul_assoc]
      have hd1 : P.2 ^ (d - 1) = P.2 ^ ((d : ℝ) - 1) := by
        rw [← Real.rpow_natCast]
        congr 1
        have h1 : 1 ≤ d := by omega
        rw [Nat.cast_sub h1, Nat.cast_one]
      rw [hd1, ← Real.rpow_add hP_pos]
      have hexp1 : ((d : ℝ) - 1) + (((d : ℝ) - 1) * (1 - q / 2) - sDecay d) * p =
          ((d : ℝ) - 1) * (1 - q / 2) := weighted_ls_exponent d hq1
      have hexp2 : (q - 1) * p = q := by
        dsimp only [p]
        have hq1_ne : q - 1 ≠ 0 := by linarith
        field_simp
      rw [hexp1, hexp2]
  let G : Space d → ℂ := fun x => ∑ P ∈ Pset, c P * halfWaveAtom χt₀ P x
  have hS_int : ((S : ℝ) : ℂ) = ∫ x : Space d, G x * starRingEnd ℂ (F x) := by
    have hparse : ∀ P ∈ Pset,
        Integrable (fun x : Space d => halfWaveAtom χt₀ P x * starRingEnd ℂ (F x)) volume ∧
        ∫ x : Space d, halfWaveAtom χt₀ P x * starRingEnd ℂ (F x) =
          ((P.2 ^ sDecay d : ℝ) : ℂ) * starRingEnd ℂ (a P) := fun P hP =>
      integral_halfWaveAtom_mul_freqProj hχ_smooth hχ_cpt hχ_zero
        hχ₀_smooth hχ₀_cpt hχ₀_supp hχ₀_real hχ₀_one f P (hP_r P hP)
    calc ((S : ℝ) : ℂ)
        = ∑ P ∈ Pset, ((w P * ‖a P‖ ^ q : ℝ) : ℂ) := by simp [S]
      _ = ∑ P ∈ Pset, c P * (((P.2 ^ sDecay d : ℝ) : ℂ) * starRingEnd ℂ (a P)) :=
          Finset.sum_congr rfl fun P hP => (hc_term P hP).symm
      _ = ∑ P ∈ Pset, c P * ∫ x : Space d, halfWaveAtom χt₀ P x * starRingEnd ℂ (F x) :=
          Finset.sum_congr rfl fun P hP => by rw [(hparse P hP).2]
      _ = ∑ P ∈ Pset, ∫ x : Space d, c P * (halfWaveAtom χt₀ P x * starRingEnd ℂ (F x)) :=
          Finset.sum_congr rfl fun P _ => (integral_const_mul _ _).symm
      _ = ∫ x : Space d, ∑ P ∈ Pset, c P * (halfWaveAtom χt₀ P x * starRingEnd ℂ (F x)) :=
          (integral_finset_sum_of_integrable Pset fun P hP => (hparse P hP).1.const_mul (c P)).symm
      _ = ∫ x : Space d, G x * starRingEnd ℂ (F x) := by
          congr 1; funext x
          dsimp only [G]
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun P _ => by ring
  obtain ⟨hχt₀_sm, _, hχt₀_supp⟩ := rpow_mul_cutoff_props (sDecay d) hχ₀_smooth hχ₀_cpt hχ₀_supp
  have hχt₀_zero : χt₀ 0 = 0 := by
    by_contra hne
    exact lt_irrefl (0 : ℝ) (hχt₀_supp (subset_tsupport χt₀ hne))
  have hG_sm : StronglyMeasurable G := by
    refine stronglyMeasurable_finset_sum Pset fun P _ => stronglyMeasurable_const.mul ?_
    have heq : halfWaveAtom χt₀ P = fun x : Space d =>
        ∫ ξ : Space d,
          ((((P.2 / ‖ξ‖) ^ sDecay d : ℝ) : ℂ) *
            (χt₀ ‖ξ‖ * ePhase (-(‖ξ‖ * P.2 + inner ℝ P.1 ξ)))) *
            ePhase (inner ℝ x ξ) := by
      funext x
      unfold halfWaveAtom invFourierTransform
      congr 1; funext ξ
      by_cases h0 : ‖ξ‖ = 0
      · simp [h0, hχt₀_zero]
      · simp [h0, Complex.real_smul]
    rw [heq]
    have hmeas : Measurable (fun q : Space d × Space d =>
        ((((P.2 / ‖q.2‖) ^ sDecay d : ℝ) : ℂ) *
          (χt₀ ‖q.2‖ * ePhase (-(‖q.2‖ * P.2 + inner ℝ P.1 q.2)))) *
          ePhase (inner ℝ q.1 q.2)) :=
      ((Complex.continuous_ofReal.measurable.comp
          ((measurable_const.div (continuous_norm.comp continuous_snd).measurable).pow_const
            (sDecay d))).mul
        (((hχt₀_sm.continuous.comp (continuous_norm.comp continuous_snd)).measurable).mul
          (continuous_ePhase.comp
            (((continuous_norm.comp continuous_snd).mul continuous_const).add
              (continuous_const.inner continuous_snd)).neg).measurable)).mul
        (continuous_ePhase.comp (continuous_fst.inner continuous_snd)).measurable
    exact hmeas.stronglyMeasurable.integral_prod_right'
  have hF_sm : StronglyMeasurable F := by
    have h1 : StronglyMeasurable (fun ξ : Space d => fourierTransform (fun x => f x) ξ) := by
      unfold fourierTransform
      have hcont : Continuous (fun q : Space d × Space d => f q.2 * ePhase (-inner ℝ q.2 q.1)) :=
        (f.continuous.comp continuous_snd).mul
          (continuous_ePhase.comp (continuous_snd.inner continuous_fst).neg)
      exact hcont.stronglyMeasurable.integral_prod_right'
    unfold F freqProj invFourierTransform
    have hsm : StronglyMeasurable (fun q : Space d × Space d =>
        (χ q.2 * fourierTransform (fun x => f x) q.2) * ePhase (inner ℝ q.1 q.2)) :=
      (((hχ_smooth.continuous.comp continuous_snd).stronglyMeasurable.mul
        (h1.comp_measurable measurable_snd)).mul
        (continuous_ePhase.comp (continuous_fst.inner continuous_snd)).stronglyMeasurable)
    exact hsm.integral_prod_right'
  have hG_enorm : Measurable (fun x : Space d => ‖G x‖ₑ) := by
    have heq : (fun x : Space d => ‖G x‖ₑ) = fun x => ENNReal.ofReal ‖G x‖ := by
      funext x; exact (ofReal_norm_eq_enorm' _).symm
    rw [heq]
    exact ENNReal.continuous_ofReal.measurable.comp (continuous_norm.measurable.comp hG_sm.measurable)
  have hF_enorm : Measurable (fun x : Space d => ‖F x‖ₑ) := by
    have heq : (fun x : Space d => ‖F x‖ₑ) = fun x => ENNReal.ofReal ‖F x‖ := by
      funext x; exact (ofReal_norm_eq_enorm' _).symm
    rw [heq]
    exact ENNReal.continuous_ofReal.measurable.comp (continuous_norm.measurable.comp hF_sm.measurable)
  have hG_bound_p : (eLpNorm G (ENNReal.ofReal p) volume) ^ p ≤ ENNReal.ofReal (C_hw * S) := by
    have h1 : (eLpNorm G (ENNReal.ofReal p) volume) ^ p ≤
        ENNReal.ofReal (C_hw * ∑ P ∈ Pset, P.2 ^ (d - 1) * ‖c P‖ ^ p) :=
      hHW_bound Pset hSep hP_r c
    have hsum_c : ∑ P ∈ Pset, P.2 ^ (d - 1) * ‖c P‖ ^ p = S :=
      Finset.sum_congr rfl hc_norm
    rwa [hsum_c] at h1
  have hGp_eq : ∫⁻ x : Space d, ‖G x‖ₑ ^ p = (eLpNorm G (ENNReal.ofReal p) volume) ^ p := by
    rw [eLpNorm_eq_eLpNorm' hp0_e hp_top_e hG_sm.aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le]
    change ∫⁻ x : Space d, ‖G x‖ₑ ^ p = ((∫⁻ x : Space d, ‖G x‖ₑ ^ p) ^ (1 / p)) ^ p
    rw [one_div, ENNReal.rpow_inv_rpow hp0.ne']
  have hFq_eq : ∫⁻ x : Space d, ‖F x‖ₑ ^ q = (eLpNorm F (ENNReal.ofReal q) volume) ^ q := by
    rw [eLpNorm_eq_eLpNorm' hq0_e hq_top_e hF_sm.aestronglyMeasurable, ENNReal.toReal_ofReal hq0.le]
    change ∫⁻ x : Space d, ‖F x‖ₑ ^ q = ((∫⁻ x : Space d, ‖F x‖ₑ ^ q) ^ (1 / q)) ^ q
    rw [one_div, ENNReal.rpow_inv_rpow hq0.ne']
  have hGp_ne_top : (∫⁻ x : Space d, ‖G x‖ₑ ^ p) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hGp_eq ▸ hG_bound_p)
  have hFq_ne_top : (∫⁻ x : Space d, ‖F x‖ₑ ^ q) ≠ ⊤ := by
    rw [hFq_eq]
    intro h
    rw [ENNReal.rpow_eq_top_iff] at h
    rcases h with ⟨_, hlt⟩ | ⟨htop, _⟩
    · linarith
    · exact hFtop htop
  have hS_le_int : ENNReal.ofReal S ≤ ∫⁻ x : Space d, ‖G x‖ₑ * ‖F x‖ₑ := by
    have hnorm_S : ENNReal.ofReal S = ‖((S : ℝ) : ℂ)‖ₑ := by
      rw [← ofReal_norm_eq_enorm', Complex.norm_real, Real.norm_eq_abs, abs_of_pos hS_pos]
    rw [hnorm_S, hS_int]
    refine le_trans (enorm_integral_le_lintegral_enorm' _) (le_of_eq ?_)
    congr 1; funext x
    rw [← ofReal_norm_eq_enorm', norm_mul, Complex.norm_conj, ENNReal.ofReal_mul (norm_nonneg _),
        ofReal_norm_eq_enorm', ofReal_norm_eq_enorm']
  have hGp_ne_zero : (∫⁻ x : Space d, ‖G x‖ₑ ^ p) ≠ 0 := by
    intro h0
    have hae0 : (fun x : Space d => ‖G x‖ₑ) =ᵐ[volume] 0 :=
      ENNReal.ae_eq_zero_of_lintegral_rpow_eq_zero hp0.le hG_enorm.aemeasurable h0
    have hmul0 : ∫⁻ x : Space d, ‖G x‖ₑ * ‖F x‖ₑ = 0 := by
      have hae_m : (fun x : Space d => ‖G x‖ₑ * ‖F x‖ₑ) =ᵐ[volume] fun _ => 0 := by
        filter_upwards [hae0] with x hx
        simp only [Pi.zero_apply] at hx
        rw [hx, zero_mul]
      rw [lintegral_congr_ae hae_m, lintegral_zero]
    rw [hmul0] at hS_le_int
    exact not_lt_of_ge hS_le_int (ENNReal.ofReal_pos.mpr hS_pos)
  have hFq_ne_zero : (∫⁻ x : Space d, ‖F x‖ₑ ^ q) ≠ 0 := by
    intro h0
    have hae0 : (fun x : Space d => ‖F x‖ₑ) =ᵐ[volume] 0 :=
      ENNReal.ae_eq_zero_of_lintegral_rpow_eq_zero hq0.le hF_enorm.aemeasurable h0
    have hmul0 : ∫⁻ x : Space d, ‖G x‖ₑ * ‖F x‖ₑ = 0 := by
      have hae_m : (fun x : Space d => ‖G x‖ₑ * ‖F x‖ₑ) =ᵐ[volume] fun _ => 0 := by
        filter_upwards [hae0] with x hx
        simp only [Pi.zero_apply] at hx
        rw [hx, mul_zero]
      rw [lintegral_congr_ae hae_m, lintegral_zero]
    rw [hmul0] at hS_le_int
    exact not_lt_of_ge hS_le_int (ENNReal.ofReal_pos.mpr hS_pos)
  have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq_of_ne_zero_of_ne_top hpq
    hG_enorm.aemeasurable hGp_ne_top hFq_ne_top hGp_ne_zero hFq_ne_zero
  have hS_le_prod :
      ENNReal.ofReal S ≤
        eLpNorm G (ENNReal.ofReal p) volume * eLpNorm F (ENNReal.ofReal q) volume := by
    refine le_trans hS_le_int (le_trans hhold (le_of_eq ?_))
    rw [eLpNorm_eq_eLpNorm' hp0_e hp_top_e hG_sm.aestronglyMeasurable,
        eLpNorm_eq_eLpNorm' hq0_e hq_top_e hF_sm.aestronglyMeasurable,
        ENNReal.toReal_ofReal hp0.le, ENNReal.toReal_ofReal hq0.le]
    rfl
  have hG_lp : eLpNorm G (ENNReal.ofReal p) volume ≤ ENNReal.ofReal (C_hw ^ (1 / p) * S ^ (1 / p)) := by
    have h1 := ENNReal.rpow_le_rpow hG_bound_p (by positivity : (0 : ℝ) ≤ 1 / p)
    rw [one_div, ENNReal.rpow_rpow_inv hp0.ne', ENNReal.ofReal_rpow_of_pos (mul_pos hC_hw hS_pos),
        ← one_div, Real.mul_rpow hC_hw.le hS_pos.le] at h1
    exact h1
  let M_F : ℝ := (eLpNorm F (ENNReal.ofReal q) volume).toReal
  have hMF_nn : 0 ≤ M_F := ENNReal.toReal_nonneg
  have hMF_eq : eLpNorm F (ENNReal.ofReal q) volume = ENNReal.ofReal M_F :=
    (ENNReal.ofReal_toReal hFtop).symm
  have hS_real_e : ENNReal.ofReal S ≤ ENNReal.ofReal (C_hw ^ (1 / p) * S ^ (1 / p) * M_F) := by
    calc ENNReal.ofReal S
        ≤ ENNReal.ofReal (C_hw ^ (1 / p) * S ^ (1 / p)) * ENNReal.ofReal M_F := by
          rw [← hMF_eq]
          exact le_trans hS_le_prod (mul_le_mul' hG_lp le_rfl)
      _ = ENNReal.ofReal (C_hw ^ (1 / p) * S ^ (1 / p) * M_F) :=
          (ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg hC_hw.le _) (Real.rpow_nonneg hS_pos.le _))).symm
  have hS_real : S ≤ C_hw ^ (1 / p) * S ^ (1 / p) * M_F :=
    (ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg (mul_nonneg (Real.rpow_nonneg hC_hw.le _) (Real.rpow_nonneg hS_pos.le _)) hMF_nn)).mp
      hS_real_e
  have h1p1q : 1 / p + 1 / q = 1 := by
    dsimp only [p]
    have h1 : q - 1 ≠ 0 := by linarith
    have h2 : q ≠ 0 := by linarith
    field_simp
    ring
  have hSq_le : S ^ (1 / q) ≤ C_hw ^ (1 / p) * M_F := by
    have hS_split : S = S ^ (1 / q) * S ^ (1 / p) := by
      rw [← Real.rpow_add hS_pos, add_comm, h1p1q, Real.rpow_one]
    have hmul : S ^ (1 / q) * S ^ (1 / p) ≤ (C_hw ^ (1 / p) * M_F) * S ^ (1 / p) :=
      calc S ^ (1 / q) * S ^ (1 / p)
          = S := hS_split.symm
        _ ≤ C_hw ^ (1 / p) * S ^ (1 / p) * M_F := hS_real
        _ = (C_hw ^ (1 / p) * M_F) * S ^ (1 / p) := by ring
    exact le_of_mul_le_mul_right hmul (Real.rpow_pos_of_pos hS_pos _)
  have hS_final : S ≤ C_hw ^ (q - 1) * M_F ^ q := by
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hS_pos.le _) hSq_le hq0.le
    rw [← Real.rpow_mul hS_pos.le, one_div_mul_cancel hq0.ne', Real.rpow_one,
        Real.mul_rpow (Real.rpow_nonneg hC_hw.le _) hMF_nn,
        ← Real.rpow_mul hC_hw.le] at hpow
    have hqp : 1 / p * q = q - 1 := by
      dsimp only [p]
      have h1 : q - 1 ≠ 0 := by linarith
      have h2 : q ≠ 0 := by linarith
      field_simp
    rwa [hqp] at hpow
  calc ENNReal.ofReal S
      ≤ ENNReal.ofReal (C_hw ^ (q - 1) * M_F ^ q) := ENNReal.ofReal_le_ofReal hS_final
    _ = ENNReal.ofReal (C_hw ^ (q - 1)) * ENNReal.ofReal (M_F ^ q) :=
        ENNReal.ofReal_mul (Real.rpow_nonneg hC_hw.le _)
    _ = ENNReal.ofReal (C_hw ^ (q - 1)) * (eLpNorm F (ENNReal.ofReal q) volume) ^ q := by
        rw [← ENNReal.ofReal_rpow_of_nonneg hMF_nn hq0.le, ← hMF_eq]

private lemma measurable_lintegral_fst {d : ℕ} {F : Space d × ℝ → ℝ≥0∞}
    (hF : Measurable F) : Measurable (fun r : ℝ => ∫⁻ y : Space d, F (y, r)) :=
  hF.lintegral_prod_left'

private lemma lintegral_Ioi_one_le_of_lattice_sum_bound {d : ℕ}
    (F : Space d × ℝ → ℝ≥0∞) (B : ℝ≥0∞)
    (hF_meas : Measurable F)
    (hbound : ∀ (N : ℕ) (u : Space d), u ∈ unitCube d 0 → ∀ (v : ℝ), v ∈ Ico (0 : ℝ) 1 →
      ∑ p ∈ (Fintype.piFinset fun _ : Fin d => Finset.Icc (-(N : ℤ)) (N : ℤ)) ×ˢ Finset.Icc 1 N,
        F (intVec d p.1 + u, (p.2 : ℝ) + v) ≤ B) :
    ∫⁻ r in Ioi (1 : ℝ), ∫⁻ y : Space d, F (y, r) ≤ B := by
  classical
  let M : ℕ → Finset (Fin d → ℤ) := fun N =>
    Fintype.piFinset fun _ : Fin d => Finset.Icc (-(N : ℤ)) (N : ℤ)
  let A : ℕ → Set (Space d) := fun N => ⋃ m ∈ M N, unitCube d m
  let I : ℕ → Set ℝ := fun N => ⋃ n ∈ Finset.Icc 1 N, Ico (n : ℝ) ((n : ℝ) + 1)
  have hM_mono : Monotone M := fun N₁ N₂ hN m hm => by
    simp only [M, Fintype.mem_piFinset, Finset.mem_Icc] at hm ⊢
    intro i; have hi := hm i; omega
  have hA_mono : Monotone A := fun N₁ N₂ hN x hx => by
    simp only [A, Set.mem_iUnion, exists_prop] at hx ⊢
    rcases hx with ⟨m, hm, hxm⟩
    exact ⟨m, hM_mono hN hm, hxm⟩
  have hI_mono : Monotone I := fun N₁ N₂ hN r hr => by
    simp only [I, Set.mem_iUnion, exists_prop] at hr ⊢
    rcases hr with ⟨n, hn, hrn⟩
    simp only [Finset.mem_Icc] at hn
    exact ⟨n, Finset.mem_Icc.mpr ⟨hn.1, le_trans hn.2 hN⟩, hrn⟩
  have hA_meas : ∀ N, MeasurableSet (A N) := fun N =>
    MeasurableSet.iUnion fun m => MeasurableSet.iUnion fun _ => measurableSet_unitCube d m
  have hI_meas : ∀ N, MeasurableSet (I N) := fun N =>
    MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun _ => measurableSet_Ico
  have hA_lint_meas : ∀ N, Measurable (fun r : ℝ => ∫⁻ y in A N, F (y, r)) := by
    intro N
    have heq : (fun r : ℝ => ∫⁻ y in A N, F (y, r)) =
        (fun r : ℝ => ∫⁻ y : Space d, (A N ×ˢ (Set.univ : Set ℝ)).indicator F (y, r)) := by
      funext r
      rw [← lintegral_indicator (hA_meas N)]
      congr 1; funext y
      by_cases hy : y ∈ A N
      · simp [Set.indicator_apply, hy]
      · simp [Set.indicator_apply, hy]
    rw [heq]
    exact measurable_lintegral_fst (hF_meas.indicator ((hA_meas N).prod MeasurableSet.univ))
  let G : ℕ → ℝ → ℝ≥0∞ := fun N r => (I N).indicator (fun r => ∫⁻ y in A N, F (y, r)) r
  have hG_meas : ∀ N, Measurable (G N) := fun N => (hA_lint_meas N).indicator (hI_meas N)
  have hG_mono : Monotone G := by
    intro N₁ N₂ hN r
    simp only [G, Set.indicator_apply]
    split_ifs with h1 h2
    · exact lintegral_mono_set (hA_mono hN)
    · exact absurd (hI_mono hN h1) h2
    · exact zero_le
    · exact le_rfl
  have hpointwise : ∀ r : ℝ,
      (Ioi (1 : ℝ)).indicator (fun r => ∫⁻ y : Space d, F (y, r)) r ≤ ⨆ N : ℕ, G N r := by
    intro r
    simp only [Set.indicator_apply]
    split_ifs with hr
    · have hr_pos : (0 : ℝ) ≤ r := by linarith [Set.mem_Ioi.mp hr]
      let n₀ : ℕ := Nat.floor r
      have hn₀_ge : 1 ≤ n₀ := Nat.le_floor (by simpa using le_of_lt (Set.mem_Ioi.mp hr))
      have hr_mem_I : ∀ N : ℕ, r ∈ I (N + n₀) := fun N => by
        simp only [I, Set.mem_iUnion, exists_prop]
        exact ⟨n₀, Finset.mem_Icc.mpr ⟨hn₀_ge, Nat.le_add_left n₀ N⟩,
          Nat.floor_le hr_pos, Nat.lt_floor_add_one r⟩
      have hFr_meas : Measurable (fun y : Space d => F (y, r)) :=
        hF_meas.comp (continuous_id.prodMk continuous_const).measurable
      have hle_y : ∀ y : Space d,
          F (y, r) ≤ ⨆ N : ℕ, (A (N + n₀)).indicator (fun y => F (y, r)) y := by
        intro y
        let N₀ : ℕ := Finset.univ.sup (fun i : Fin d => (⌊y i⌋).natAbs)
        have hy_mem : y ∈ A (N₀ + n₀) := by
          simp only [A, Set.mem_iUnion, exists_prop]
          refine ⟨fun i : Fin d => ⌊y i⌋, ?_, ?_⟩
          · simp only [M, Fintype.mem_piFinset, Finset.mem_Icc]
            intro i
            have hle : (⌊y i⌋).natAbs ≤ N₀ :=
              Finset.le_sup (f := fun i : Fin d => (⌊y i⌋).natAbs) (Finset.mem_univ i)
            omega
          · intro i
            exact ⟨Int.floor_le (y i), Int.lt_floor_add_one (y i)⟩
        calc F (y, r)
            = (A (N₀ + n₀)).indicator (fun y => F (y, r)) y := by
              rw [Set.indicator_apply, if_pos hy_mem]
          _ ≤ ⨆ N : ℕ, (A (N + n₀)).indicator (fun y => F (y, r)) y :=
              le_iSup (fun N : ℕ => (A (N + n₀)).indicator (fun y => F (y, r)) y) N₀
      have hmono_y : Monotone (fun N : ℕ => fun y : Space d =>
          (A (N + n₀)).indicator (fun y => F (y, r)) y) := by
        intro N₁ N₂ hN y
        simp only [Set.indicator_apply]
        split_ifs with h1 h2
        · exact le_rfl
        · exact absurd (hA_mono (Nat.add_le_add_right hN n₀) h1) h2
        · exact zero_le
        · exact le_rfl
      calc ∫⁻ y : Space d, F (y, r)
          ≤ ∫⁻ y : Space d, ⨆ N : ℕ, (A (N + n₀)).indicator (fun y => F (y, r)) y :=
            lintegral_mono hle_y
        _ = ⨆ N : ℕ, ∫⁻ y : Space d, (A (N + n₀)).indicator (fun y => F (y, r)) y :=
            lintegral_iSup (fun N => hFr_meas.indicator (hA_meas (N + n₀))) hmono_y
        _ = ⨆ N : ℕ, G (N + n₀) r :=
            iSup_congr fun N => by
              rw [lintegral_indicator (hA_meas (N + n₀))]
              simp only [G, Set.indicator_apply, if_pos (hr_mem_I N)]
        _ ≤ ⨆ N : ℕ, G N r := iSup_le fun N => le_iSup (fun k => G k r) (N + n₀)
    · exact zero_le
  have hIco_disj : Pairwise (fun n₁ n₂ : ℕ =>
      Disjoint (Ico (n₁ : ℝ) ((n₁ : ℝ) + 1)) (Ico (n₂ : ℝ) ((n₂ : ℝ) + 1))) := by
    intro n₁ n₂ hne
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    have hlt1 : (n₁ : ℝ) < (n₂ : ℝ) + 1 := lt_of_le_of_lt hx₁.1 hx₂.2
    have hlt2 : (n₂ : ℝ) < (n₁ : ℝ) + 1 := lt_of_le_of_lt hx₂.1 hx₁.2
    have h1 : n₁ < n₂ + 1 := by exact_mod_cast hlt1
    have h2 : n₂ < n₁ + 1 := by exact_mod_cast hlt2
    omega
  have hN_bound : ∀ N : ℕ, ∫⁻ r : ℝ, G N r ≤ B := by
    intro N
    rw [lintegral_indicator (hI_meas N)]
    rw [setLIntegral_biUnion_finset_eq (Finset.Icc 1 N) hIco_disj
          (fun _ _ => measurableSet_Ico) (hA_lint_meas N)]
    simp_rw [setLIntegral_Ico_shift]
    have hmeas_shift : ∀ n ∈ Finset.Icc 1 N,
        Measurable (fun v : ℝ => ∫⁻ y in A N, F (y, (n : ℝ) + v)) :=
      fun n _ => (hA_lint_meas N).comp (continuous_const.add continuous_id).measurable
    rw [← lintegral_finset_sum_of_measurable (Finset.Icc 1 N) hmeas_shift]
    have hsum_eq : ∀ v : ℝ,
        (∑ n ∈ Finset.Icc 1 N, ∫⁻ y in A N, F (y, (n : ℝ) + v)) =
          ∫⁻ u in unitCube d 0,
            ∑ p ∈ M N ×ˢ Finset.Icc 1 N, F (intVec d p.1 + u, (p.2 : ℝ) + v) := by
      intro v
      have h1 : ∀ n ∈ Finset.Icc 1 N,
          ∫⁻ y in A N, F (y, (n : ℝ) + v) =
            ∫⁻ u in unitCube d 0, ∑ m ∈ M N, F (intVec d m + u, (n : ℝ) + v) := by
        intro n _
        have hFv : Measurable (fun y : Space d => F (y, (n : ℝ) + v)) :=
          hF_meas.comp (continuous_id.prodMk continuous_const).measurable
        rw [setLIntegral_biUnion_finset_eq (M N) (unitCube_pairwiseDisjoint d)
              (fun m _ => measurableSet_unitCube d m) hFv]
        rw [Finset.sum_congr rfl fun m _ =>
          setLIntegral_unitCube_shift m (fun y => F (y, (n : ℝ) + v))]
        have hmeas_m : ∀ m ∈ M N,
            Measurable (fun u : Space d => F (intVec d m + u, (n : ℝ) + v)) :=
          fun m _ => hF_meas.comp
            ((continuous_const.add continuous_id).prodMk continuous_const).measurable
        rw [← lintegral_finset_sum_of_measurable (M N) hmeas_m]
      rw [Finset.sum_congr rfl h1]
      have hmeas_n : ∀ n ∈ Finset.Icc 1 N,
          Measurable (fun u : Space d => ∑ m ∈ M N, F (intVec d m + u, (n : ℝ) + v)) :=
        fun n _ => measurable_finset_sum (M N) fun m _ =>
          hF_meas.comp ((continuous_const.add continuous_id).prodMk continuous_const).measurable
      rw [← lintegral_finset_sum_of_measurable (Finset.Icc 1 N) hmeas_n]
      congr 1; funext u
      rw [Finset.sum_comm]
      exact (Finset.sum_product (s := M N) (t := Finset.Icc 1 N)
        (f := fun p : (Fin d → ℤ) × ℕ => F (intVec d p.1 + u, (p.2 : ℝ) + v))).symm
    simp_rw [hsum_eq]
    have hstep_v : ∀ v ∈ Ico (0 : ℝ) 1,
        ∫⁻ u in unitCube d 0,
          ∑ p ∈ M N ×ˢ Finset.Icc 1 N, F (intVec d p.1 + u, (p.2 : ℝ) + v) ≤ B := by
      intro v hv
      calc ∫⁻ u in unitCube d 0,
              ∑ p ∈ M N ×ˢ Finset.Icc 1 N, F (intVec d p.1 + u, (p.2 : ℝ) + v)
          = ∫⁻ u, (unitCube d 0).indicator
              (fun u => ∑ p ∈ M N ×ˢ Finset.Icc 1 N, F (intVec d p.1 + u, (p.2 : ℝ) + v)) u :=
            (lintegral_indicator (measurableSet_unitCube d 0) _).symm
        _ ≤ ∫⁻ u, (unitCube d 0).indicator (fun _ => B) u := by
            refine lintegral_mono fun u => ?_
            simp only [Set.indicator_apply]
            split_ifs with hu
            · exact hbound N u hu v hv
            · exact le_rfl
        _ = ∫⁻ _ in unitCube d 0, B := lintegral_indicator (measurableSet_unitCube d 0) _
        _ = B := by rw [lintegral_const, Measure.restrict_apply_univ, volume_unitCube_zero, mul_one]
    calc ∫⁻ v in Ico (0 : ℝ) 1,
            ∫⁻ u in unitCube d 0,
              ∑ p ∈ M N ×ˢ Finset.Icc 1 N, F (intVec d p.1 + u, (p.2 : ℝ) + v)
        = ∫⁻ v, (Ico (0 : ℝ) 1).indicator _ v := (lintegral_indicator measurableSet_Ico _).symm
      _ ≤ ∫⁻ v, (Ico (0 : ℝ) 1).indicator (fun _ => B) v := by
          refine lintegral_mono fun v => ?_
          simp only [Set.indicator_apply]
          split_ifs with hv
          · exact hstep_v v hv
          · exact le_rfl
      _ = ∫⁻ _ in Ico (0 : ℝ) 1, B := lintegral_indicator measurableSet_Ico _
      _ = B := by rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ico, sub_zero,
                      ENNReal.ofReal_one, mul_one]
  calc ∫⁻ r in Ioi (1 : ℝ), ∫⁻ y : Space d, F (y, r)
      = ∫⁻ r : ℝ, (Ioi (1 : ℝ)).indicator (fun r => ∫⁻ y : Space d, F (y, r)) r :=
        (lintegral_indicator measurableSet_Ioi _).symm
    _ ≤ ∫⁻ r : ℝ, ⨆ N : ℕ, G N r := lintegral_mono hpointwise
    _ = ⨆ N : ℕ, ∫⁻ r : ℝ, G N r := lintegral_iSup hG_meas hG_mono
    _ ≤ B := iSup_le hN_bound

private lemma measurable_weighted_halfWave_freqProj {d : ℕ} (q : ℝ)
    {χ : Space d → ℂ} (hχ_smooth : ContDiff ℝ (∞ : WithTop ℕ∞) χ)
    (hχ_cpt : HasCompactSupport χ) (f : SchwartzMap (Space d) ℂ) :
    Measurable (fun z : Space d × ℝ =>
      ENNReal.ofReal (z.2 ^ (((d : ℝ) - 1) * (1 - q / 2))) *
        (ENNReal.ofReal ‖halfWave z.2 (freqProj χ (fun x => f x)) z.1‖) ^ q) := by
  have h1 : StronglyMeasurable (fun ξ : Space d => fourierTransform (fun x => f x) ξ) := by
    unfold fourierTransform
    have hcont : Continuous (fun p : Space d × Space d => f p.2 * ePhase (-inner ℝ p.2 p.1)) :=
      (f.continuous.comp continuous_snd).mul
        (continuous_ePhase.comp (continuous_snd.inner continuous_fst).neg)
    exact hcont.stronglyMeasurable.integral_prod_right'
  have h2 : StronglyMeasurable (freqProj χ (fun x => f x)) := by
    unfold freqProj invFourierTransform
    have hsm : StronglyMeasurable (fun p : Space d × Space d =>
        (χ p.2 * fourierTransform (fun x => f x) p.2) * ePhase (inner ℝ p.1 p.2)) :=
      (((hχ_smooth.continuous.comp continuous_snd).stronglyMeasurable.mul
        (h1.comp_measurable measurable_snd)).mul
        (continuous_ePhase.comp (continuous_fst.inner continuous_snd)).stronglyMeasurable)
    exact hsm.integral_prod_right'
  have h3 : StronglyMeasurable (fourierTransform (freqProj χ (fun x => f x))) := by
    unfold fourierTransform
    have hsm : StronglyMeasurable (fun p : Space d × Space d =>
        freqProj χ (fun x => f x) p.2 * ePhase (-inner ℝ p.2 p.1)) :=
      (h2.comp_measurable measurable_snd).mul
        (continuous_ePhase.comp (continuous_snd.inner continuous_fst).neg).stronglyMeasurable
    exact hsm.integral_prod_right'
  have h4 : StronglyMeasurable (fun z : Space d × ℝ =>
      halfWave z.2 (freqProj χ (fun x => f x)) z.1) := by
    unfold halfWave invFourierTransform
    have hsm : StronglyMeasurable (fun p : (Space d × ℝ) × Space d =>
        (ePhase (p.1.2 * ‖p.2‖) * fourierTransform (freqProj χ (fun x => f x)) p.2) *
          ePhase (inner ℝ p.1.1 p.2)) :=
      (((continuous_ePhase.comp ((continuous_snd.comp continuous_fst).mul
            (continuous_norm.comp continuous_snd))).stronglyMeasurable.mul
        (h3.comp_measurable measurable_snd)).mul
        (continuous_ePhase.comp
          ((continuous_fst.comp continuous_fst).inner continuous_snd)).stronglyMeasurable)
    exact hsm.integral_prod_right'
  exact (ENNReal.continuous_ofReal.measurable.comp (measurable_snd.pow_const _)).mul
    ((ENNReal.continuous_ofReal.measurable.comp (continuous_norm.measurable.comp h4.measurable)).pow_const q)

/-- **Section 7.4 (Theorem 1.2(ii))**: Global-in-time weighted local smoothing by
duality of `DiscreteHalfWaveBound d (q / (q - 1))`. -/
theorem thm_1_2_ii_from_discrete
    (d : ℕ) (hd : 3 ≤ d) (q : ℝ) (hqc : qCrit d < q)
    (hHW : DiscreteHalfWaveBound d (q / (q - 1)))
    (χ : Space d → ℂ) (hχ_smooth : ContDiff ℝ (∞ : WithTop ℕ∞) χ)
    (hχ_cpt : HasCompactSupport χ) (hχ_zero : (0 : Space d) ∉ tsupport χ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (f : SchwartzMap (Space d) ℂ),
        ∫⁻ r in Ioi (1 : ℝ),
          ENNReal.ofReal (r ^ (((d : ℝ) - 1) * (1 - q / 2))) *
            ∫⁻ y : Space d,
              (ENNReal.ofReal ‖halfWave r (freqProj χ (fun x => f x)) y‖) ^ q ≤
          ENNReal.ofReal C * (eLpNorm (fun x => f x) (ENNReal.ofReal q) volume) ^ q := by
  have hq1 : 1 < q := one_lt_q_of_gt_qCrit hd hqc
  have hq0 : 0 < q := by linarith
  obtain ⟨χ₀, hχ₀_smooth, hχ₀_cpt, hχ₀_supp, hχ₀_real, hχ₀_one⟩ :=
    exists_radial_cutoff_on_tsupport χ hχ_cpt hχ_zero
  obtain ⟨hχt₀_smooth, hχt₀_cpt, hχt₀_supp⟩ :=
    rpow_mul_cutoff_props (sDecay d) hχ₀_smooth hχ₀_cpt hχ₀_supp
  obtain ⟨C_hw, hC_hw_pos, hHW_bound⟩ :=
    hHW (fun ρ => ((ρ ^ sDecay d : ℝ) : ℂ) * χ₀ ρ) hχt₀_smooth hχt₀_cpt hχt₀_supp
  obtain ⟨C_χ, hC_χ_pos, hProj_bound⟩ := freqProj_eLpNorm_le d q hq1 χ hχ_smooth hχ_cpt
  let C : ℝ := C_hw ^ (q - 1) * C_χ ^ q
  have hC_pos : 0 < C :=
    mul_pos (Real.rpow_pos_of_pos hC_hw_pos _) (Real.rpow_pos_of_pos hC_χ_pos _)
  refine ⟨C, hC_pos, ?_⟩
  intro f
  have hpull :
      (∫⁻ r in Ioi (1 : ℝ),
        ENNReal.ofReal (r ^ (((d : ℝ) - 1) * (1 - q / 2))) *
          ∫⁻ y : Space d,
            (ENNReal.ofReal ‖halfWave r (freqProj χ (fun x => f x)) y‖) ^ q) =
      ∫⁻ r in Ioi (1 : ℝ), ∫⁻ y : Space d,
        ENNReal.ofReal (r ^ (((d : ℝ) - 1) * (1 - q / 2))) *
          (ENNReal.ofReal ‖halfWave r (freqProj χ (fun x => f x)) y‖) ^ q :=
    lintegral_congr fun r => (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
  rw [hpull]
  let F : Space d × ℝ → ℝ≥0∞ := fun z =>
    ENNReal.ofReal (z.2 ^ (((d : ℝ) - 1) * (1 - q / 2))) *
      (ENNReal.ofReal ‖halfWave z.2 (freqProj χ (fun x => f x)) z.1‖) ^ q
  change ∫⁻ r in Ioi (1 : ℝ), ∫⁻ y : Space d, F (y, r) ≤ _
  refine lintegral_Ioi_one_le_of_lattice_sum_bound F
    (ENNReal.ofReal C * (eLpNorm (fun x => f x) (ENNReal.ofReal q) volume) ^ q)
    (measurable_weighted_halfWave_freqProj q hχ_smooth hχ_cpt f) ?_
  intro N u _ v hv
  let S_N : Finset ((Fin d → ℤ) × ℕ) :=
    (Fintype.piFinset fun _ : Fin d => Finset.Icc (-(N : ℤ)) (N : ℤ)) ×ˢ Finset.Icc 1 N
  let ι : (Fin d → ℤ) × ℕ → Param d := fun p => (intVec d p.1 + u, (p.2 : ℝ) + v)
  let Pset : Finset (Param d) := S_N.image ι
  have hsum_eq : ∑ p ∈ S_N, F (ι p) = ∑ P ∈ Pset, F P :=
    (Finset.sum_image (fun a _ b _ hab => lattice_param_injective u v hab)).symm
  rw [hsum_eq]
  have hSep : IsParamSeparated 1 Pset := lattice_param_separated u v S_N
  have hP_r : ∀ P ∈ Pset, 1 ≤ P.2 := by
    intro P hP
    rcases Finset.mem_image.mp hP with ⟨⟨m, n⟩, hmn, rfl⟩
    have hn : 1 ≤ n := (Finset.mem_Icc.mp (Finset.mem_product.mp hmn).2).1
    have hn' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith [hv.1]
  have hdual := discrete_dual_halfWave_bound hd hq1 hχ_smooth hχ_cpt hχ_zero
    hχ₀_smooth hχ₀_cpt hχ₀_supp hχ₀_real hχ₀_one hC_hw_pos hHW_bound f Pset hSep hP_r
  have hproj_q :
      (eLpNorm (freqProj χ (fun x => f x)) (ENNReal.ofReal q) volume) ^ q ≤
        ENNReal.ofReal (C_χ ^ q) * (eLpNorm (fun x => f x) (ENNReal.ofReal q) volume) ^ q := by
    have h1 := ENNReal.rpow_le_rpow (hProj_bound f) hq0.le
    rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ENNReal.ofReal_rpow_of_pos hC_χ_pos] at h1
    exact h1
  calc ∑ P ∈ Pset, F P
      ≤ ENNReal.ofReal (C_hw ^ (q - 1)) *
          (eLpNorm (freqProj χ (fun x => f x)) (ENNReal.ofReal q) volume) ^ q := hdual
    _ ≤ ENNReal.ofReal (C_hw ^ (q - 1)) *
          (ENNReal.ofReal (C_χ ^ q) * (eLpNorm (fun x => f x) (ENNReal.ofReal q) volume) ^ q) :=
        mul_le_mul' le_rfl hproj_q
    _ = ENNReal.ofReal C * (eLpNorm (fun x => f x) (ENNReal.ofReal q) volume) ^ q := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_pos_of_pos hC_hw_pos _).le]

end

end ZeroLossLocalSmoothing.Proofs
