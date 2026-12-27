-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ZeroLossLocalSmoothing.Defs
public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-!
# Section 9.5 (Part 2): Triviality of `L^p → L^{p,q}` Radial Multipliers for `0 < q < p`

Proves unconditionally (zero external inputs) the second conjunct of Theorem 1.4(i):
for every `d ≥ 3`, `1 < p < pCrit d`, `0 < q < p`, and bounded measurable `m₀ : ℝ → ℂ`,
if `radialMultiplierOpNorm d m₀ p q < ⊤` then `m₀ ‖·‖ = 0` a.e. on `ℝ^d`.
-/

@[expose] public section

open Finset MeasureTheory Set Filter Topology SchwartzMap FourierTransform
open scoped ENNReal ContDiff RealInnerProductSpace

namespace ZeroLossLocalSmoothing.Proofs

noncomputable section

private lemma ofReal_norm_eq_eNorm_aux {E : Type*} [SeminormedAddCommGroup E] (x : E) :
    ENNReal.ofReal ‖x‖ = ‖x‖ₑ := by
  rw [ENNReal.ofReal_eq_coe_nnreal (norm_nonneg x)]
  rfl

private lemma fourierTransform_eq_fourier {d : ℕ} (f : Space d → ℂ) (ξ : Space d) :
    fourierTransform f ξ = 𝓕 f ξ := by
  simp only [fourierTransform, Real.fourier_eq, Circle.smul_def, Real.fourierChar_apply, ePhase]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [smul_eq_mul, mul_comm]
  congr 1
  congr 1
  push_cast
  ring

private lemma invFourierTransform_eq_fourierInv {d : ℕ} (g : Space d → ℂ) (x : Space d) :
    invFourierTransform g x = 𝓕⁻ g x := by
  simp only [invFourierTransform, Real.fourierInv_eq, Circle.smul_def, Real.fourierChar_apply,
    ePhase]
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  dsimp only
  rw [smul_eq_mul, mul_comm, real_inner_comm]
  congr 1
  congr 1
  push_cast
  ring

private lemma ePhase_norm (t : ℝ) : ‖ePhase t‖ = 1 := by
  rw [ePhase]
  have hre : (2 * Real.pi * Complex.I * (t : ℂ)).re = 0 := by
    simp [Complex.mul_re]
  rw [Complex.norm_exp, hre, Real.exp_zero]

private lemma ePhase_add (a b : ℝ) : ePhase (a + b) = ePhase a * ePhase b := by
  simp only [ePhase, Complex.ofReal_add, mul_add, Complex.exp_add]

private lemma continuous_invFourierTransform {d : ℕ} {g : Space d → ℂ}
    (hg1 : Integrable g volume) : Continuous (invFourierTransform g) := by
  have heq : invFourierTransform g = 𝓕⁻ g := funext (invFourierTransform_eq_fourierInv g)
  rw [heq]
  have hcont_bilin : Continuous (fun p : Space d × Space d => ((-innerₗ (Space d)) p.1) p.2) := by
    change Continuous (fun p : Space d × Space d => -(inner ℝ p.1 p.2))
    exact continuous_inner.neg
  exact VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar hcont_bilin hg1

/-- Agreement of `invFourierTransform g` with the `L^2` Plancherel inverse Fourier transform
`𝓕⁻ (hg2.toLp g)` for any `g ∈ L¹ ∩ L²(ℝ^d)`. -/
private lemma invFourierTransform_ae_eq_L2 {d : ℕ} (g : Space d → ℂ)
    (hg1 : Integrable g volume) (hg2 : MemLp g 2 volume) :
    invFourierTransform g =ᵐ[volume] ((𝓕⁻ (hg2.toLp g) : Lp ℂ 2 volume) : Space d → ℂ) := by
  let H_Lp : Lp ℂ 2 volume := 𝓕⁻ (hg2.toLp g)
  let H : Space d → ℂ := (H_Lp : Space d → ℂ)
  have hcont_inv : Continuous (invFourierTransform g) := continuous_invFourierTransform hg1
  have hloc_diff : LocallyIntegrable (fun x => invFourierTransform g x - H x) volume :=
    hcont_inv.locallyIntegrable.sub ((Lp.memLp H_Lp).locallyIntegrable (by norm_num))
  have hzero : (fun x => invFourierTransform g x - H x) =ᵐ[volume] 0 := by
    refine ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc_diff ?_
    intro φ hφ_smooth hφ_cpt
    let ψ : 𝓢(Space d, ℂ) :=
      (hφ_cpt.comp_left (g := Complex.ofRealCLM) rfl).toSchwartzMap
        (Complex.ofRealCLM.contDiff.comp hφ_smooth)
    have hψ_apply : ∀ x : Space d, ψ x = (φ x : ℂ) := fun _ => rfl
    have h1 : ∫ x : Space d, φ x • H x = ∫ ξ : Space d, (𝓕⁻ ψ) ξ * g ξ := by
      have htd : (Lp.toTemperedDistributionCLM ℂ volume 2 H_Lp) ψ =
          ∫ x : Space d, ψ x • H x := by
        simp [H]
      have htd2 : (Lp.toTemperedDistributionCLM ℂ volume 2 H_Lp) ψ =
          (Lp.toTemperedDistributionCLM ℂ volume 2 (hg2.toLp g)) (𝓕⁻ ψ) := by
        change ((𝓕⁻ (hg2.toLp g) : Lp ℂ 2 volume) : 𝓢'(Space d, ℂ)) ψ = _
        rw [← Lp.fourierInv_toTemperedDistribution_eq]
        rfl
      have htd3 : (Lp.toTemperedDistributionCLM ℂ volume 2 (hg2.toLp g)) (𝓕⁻ ψ) =
          ∫ ξ : Space d, (𝓕⁻ ψ) ξ * g ξ := by
        simp only [Lp.toTemperedDistributionCLM_apply, Lp.toTemperedDistribution_apply]
        refine integral_congr_ae ?_
        filter_upwards [hg2.coeFn_toLp] with ξ hξ
        simp [smul_eq_mul, hξ]
      have hsmul : ∀ x : Space d, φ x • H x = ψ x • H x := fun x => by
        rw [hψ_apply, Complex.real_smul, smul_eq_mul]
      simp_rw [hsmul]
      rw [← htd, htd2, htd3]
    have h2 : ∫ x : Space d, φ x • invFourierTransform g x = ∫ ξ : Space d, (𝓕⁻ ψ) ξ * g ξ := by
      have hsmul : ∀ x : Space d, φ x • invFourierTransform g x =
          ∫ ξ : Space d, ψ x * g ξ * ePhase (inner ℝ x ξ) := by
        intro x
        rw [Complex.real_smul, ← hψ_apply, invFourierTransform, ← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun ξ => by ring)
      simp_rw [hsmul]
      have hint_prod : Integrable (fun p : Space d × Space d =>
          ψ p.1 * g p.2 * ePhase (inner ℝ p.1 p.2)) (volume.prod volume) := by
        have hmeas : AEStronglyMeasurable
            (fun p : Space d × Space d => ψ p.1 * g p.2 * ePhase (inner ℝ p.1 p.2))
            (volume.prod volume) := by
          have hm1 : AEStronglyMeasurable (fun p : Space d × Space d => ψ p.1) (volume.prod volume) :=
            ψ.continuous.aestronglyMeasurable.comp_fst
          have hm2 : AEStronglyMeasurable (fun p : Space d × Space d => g p.2) (volume.prod volume) :=
            hg1.aestronglyMeasurable.comp_snd
          have hm3 : Continuous (fun p : Space d × Space d => ePhase (inner ℝ p.1 p.2)) := by
            unfold ePhase
            fun_prop
          exact (hm1.mul hm2).mul hm3.aestronglyMeasurable
        refine Integrable.mono' ((ψ.integrable (μ := volume)).norm.mul_prod hg1.norm) hmeas ?_
        refine Eventually.of_forall fun p => ?_
        simp [ePhase_norm]
      rw [integral_integral_swap hint_prod]
      refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
      dsimp only
      have hψinv : (𝓕⁻ ψ) ξ = ∫ x : Space d, ψ x * ePhase (inner ℝ x ξ) := by
        have h := invFourierTransform_eq_fourierInv (fun x => ψ x) ξ
        rw [← SchwartzMap.fourierInv_coe] at h
        simpa [invFourierTransform, real_inner_comm] using h.symm
      rw [hψinv, ← integral_mul_const]
      refine integral_congr_ae (Eventually.of_forall fun x => by ring)
    have hint1 : Integrable (fun x : Space d => φ x • invFourierTransform g x) volume :=
      (hφ_smooth.continuous.smul hcont_inv).integrable_of_hasCompactSupport hφ_cpt.smul_right
    have hint2 : Integrable (fun x : Space d => φ x • H x) volume := by
      have hlocH : LocallyIntegrable H volume := (Lp.memLp H_Lp).locallyIntegrable (by norm_num)
      obtain ⟨M, hM⟩ := hφ_cpt.exists_bound_of_continuous hφ_smooth.continuous
      have hsupp : Function.support (fun x => φ x • H x) ⊆ tsupport φ := by
        intro x hx
        apply subset_tsupport φ
        intro h0
        exact hx (by simp [h0])
      refine (integrableOn_iff_integrable_of_support_subset hsupp).mp ?_
      have hH_on : IntegrableOn H (tsupport φ) volume :=
        hlocH.integrableOn_isCompact hφ_cpt.isCompact
      exact (hH_on.norm.const_mul (max M 0)).mono'
        (hφ_smooth.continuous.aestronglyMeasurable.restrict.smul (Lp.aestronglyMeasurable _).restrict)
        (Eventually.of_forall fun x => by
          rw [norm_smul]
          exact mul_le_mul_of_nonneg_right (le_trans (hM x) (le_max_left _ _)) (norm_nonneg _))
    have hsub_eq : (fun x : Space d => φ x • (invFourierTransform g x - H x)) =
        fun x => φ x • invFourierTransform g x - φ x • H x := by
      ext x; rw [smul_sub]
    rw [hsub_eq, integral_sub hint1 hint2, h2, h1, sub_self]
  filter_upwards [hzero] with x hx
  exact sub_eq_zero.mp hx

/-- Linearity and translation equivariance of `radialMultiplierOp m₀` on Schwartz functions. -/
private lemma radialMultiplierOp_integrable {d : ℕ} (m₀ : ℝ → ℂ)
    (hm_meas : Measurable m₀) (M : ℝ) (hm_bdd : ∀ r : ℝ, ‖m₀ r‖ ≤ M)
    (f : 𝓢(Space d, ℂ)) (x : Space d) :
    Integrable (fun ξ : Space d => m₀ ‖ξ‖ * fourierTransform (fun y => f y) ξ * ePhase (inner ℝ x ξ)) volume := by
  have hfhat : (fun ξ : Space d => m₀ ‖ξ‖ * fourierTransform (fun y => f y) ξ * ePhase (inner ℝ x ξ)) =
      fun ξ => m₀ ‖ξ‖ * (𝓕 f) ξ * ePhase (inner ℝ x ξ) := by
    ext ξ; rw [fourierTransform_eq_fourier]; rfl
  rw [hfhat]
  have hmeas : AEStronglyMeasurable
      (fun ξ : Space d => m₀ ‖ξ‖ * (𝓕 f) ξ * ePhase (inner ℝ x ξ)) volume := by
    have hm1 : Measurable (fun ξ : Space d => m₀ ‖ξ‖) := hm_meas.comp continuous_norm.measurable
    have hm2 : Continuous (fun ξ : Space d => (𝓕 f) ξ) := (𝓕 f).continuous
    have hm3 : Continuous (fun ξ : Space d => ePhase (inner ℝ x ξ)) := by unfold ePhase; fun_prop
    exact (hm1.aestronglyMeasurable.mul hm2.aestronglyMeasurable).mul hm3.aestronglyMeasurable
  refine ((𝓕 f).integrable (μ := volume)).norm.const_mul (max M 0) |>.mono' hmeas ?_
  refine Eventually.of_forall fun ξ => ?_
  rw [norm_mul, norm_mul, ePhase_norm, mul_one]
  exact mul_le_mul_of_nonneg_right (le_trans (hm_bdd ‖ξ‖) (le_max_left _ _)) (norm_nonneg _)

private lemma radialMultiplierOp_continuous {d : ℕ} (m₀ : ℝ → ℂ)
    (hm_meas : Measurable m₀) (M : ℝ) (hm_bdd : ∀ r : ℝ, ‖m₀ r‖ ≤ M)
    (f : 𝓢(Space d, ℂ)) : Continuous (radialMultiplierOp m₀ f) := by
  refine continuous_invFourierTransform ?_
  have hfhat : (fun ξ : Space d => m₀ ‖ξ‖ * fourierTransform (fun y => f y) ξ) =
      fun ξ => m₀ ‖ξ‖ * (𝓕 f) ξ := by
    ext ξ; rw [fourierTransform_eq_fourier]; rfl
  rw [hfhat]
  refine ((𝓕 f).integrable (μ := volume)).norm.const_mul (max M 0) |>.mono'
    ((hm_meas.comp continuous_norm.measurable).aestronglyMeasurable.mul
      (𝓕 f).continuous.aestronglyMeasurable) ?_
  refine Eventually.of_forall fun ξ => ?_
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (le_trans (hm_bdd ‖ξ‖) (le_max_left _ _)) (norm_nonneg _)

private lemma radialMultiplierOp_add {d : ℕ} (m₀ : ℝ → ℂ)
    (hm_meas : Measurable m₀) (M : ℝ) (hm_bdd : ∀ r : ℝ, ‖m₀ r‖ ≤ M)
    (f₁ f₂ : 𝓢(Space d, ℂ)) (x : Space d) :
    radialMultiplierOp m₀ (f₁ + f₂) x =
      radialMultiplierOp m₀ f₁ x + radialMultiplierOp m₀ f₂ x := by
  have hadd_f : ∀ ξ : Space d, fourierTransform (fun y => (f₁ + f₂) y) ξ =
      fourierTransform (fun y => f₁ y) ξ + fourierTransform (fun y => f₂ y) ξ := by
    intro ξ
    rw [fourierTransform_eq_fourier, fourierTransform_eq_fourier, fourierTransform_eq_fourier]
    change (𝓕 (f₁ + f₂)) ξ = (𝓕 f₁) ξ + (𝓕 f₂) ξ
    rw [FourierAdd.fourier_add]; rfl
  simp only [radialMultiplierOp, invFourierTransform]
  rw [← integral_add (radialMultiplierOp_integrable m₀ hm_meas M hm_bdd f₁ x)
      (radialMultiplierOp_integrable m₀ hm_meas M hm_bdd f₂ x)]
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  dsimp only
  rw [hadd_f ξ]
  ring

private lemma radialMultiplierOp_smul {d : ℕ} (m₀ : ℝ → ℂ)
    (c : ℂ) (f : 𝓢(Space d, ℂ)) (x : Space d) :
    radialMultiplierOp m₀ (c • f) x = c * radialMultiplierOp m₀ f x := by
  have hsmul_f : ∀ ξ : Space d, fourierTransform (fun y => (c • f) y) ξ =
      c * fourierTransform (fun y => f y) ξ := by
    intro ξ
    rw [fourierTransform_eq_fourier, fourierTransform_eq_fourier]
    change (𝓕 (c • f)) ξ = c * (𝓕 f) ξ
    rw [FourierSMul.fourier_smul]; rfl
  simp only [radialMultiplierOp, invFourierTransform]
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  dsimp only
  rw [hsmul_f ξ]
  ring

private lemma radialMultiplierOp_sum {d : ℕ} {ι : Type*} (m₀ : ℝ → ℂ)
    (hm_meas : Measurable m₀) (M : ℝ) (hm_bdd : ∀ r : ℝ, ‖m₀ r‖ ≤ M)
    (s : Finset ι) (F : ι → 𝓢(Space d, ℂ)) (x : Space d) :
    radialMultiplierOp m₀ (∑ i ∈ s, F i) x = ∑ i ∈ s, radialMultiplierOp m₀ (F i) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [radialMultiplierOp, invFourierTransform, fourierTransform]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, radialMultiplierOp_add m₀ hm_meas M hm_bdd, ih, Finset.sum_insert ha]

private lemma radialMultiplierOp_translate {d : ℕ} (m₀ : ℝ → ℂ)
    (a : Space d) (f : 𝓢(Space d, ℂ)) (x : Space d) :
    radialMultiplierOp m₀ (SchwartzMap.compSubConstCLM ℂ a f) x =
      radialMultiplierOp m₀ f (x - a) := by
  have hft : ∀ ξ : Space d,
      fourierTransform (fun y => (SchwartzMap.compSubConstCLM ℂ a f) y) ξ =
        ePhase (-inner ℝ a ξ) * fourierTransform (fun y => f y) ξ := by
    intro ξ
    simp only [fourierTransform, SchwartzMap.compSubConstCLM_apply]
    have hch := MeasureTheory.integral_sub_right_eq_self (μ := volume)
      (fun y : Space d => f y * ePhase (-inner ℝ (y + a) ξ)) a
    have heq : (fun y : Space d => f (y - a) * ePhase (-inner ℝ y ξ)) =
        fun y => f (y - a) * ePhase (-inner ℝ ((y - a) + a) ξ) := by
      ext y; simp
    rw [heq]
    have hch' : (∫ y : Space d, f (y - a) * ePhase (-inner ℝ (y - a + a) ξ)) =
        ∫ y : Space d, f y * ePhase (-inner ℝ (y + a) ξ) := hch
    rw [hch', ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only
    rw [inner_add_left, neg_add, ePhase_add]
    ring
  simp only [radialMultiplierOp, invFourierTransform]
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  dsimp only
  rw [hft ξ, inner_sub_left, sub_eq_add_neg, ePhase_add]
  ring

/-- Existence of a Schwartz function `f` such that `h := radialMultiplierOp m₀ f` lies in `L²(ℝ^d)`
and `volume {x | 2 < ‖h x‖}` is positive and finite, assuming `m₀ ‖·‖` is not a.e. zero. -/
private lemma exists_nonzero_multiplier_image {d : ℕ} (m₀ : ℝ → ℂ)
    (hm_meas : Measurable m₀) (M : ℝ) (hm_bdd : ∀ r : ℝ, ‖m₀ r‖ ≤ M)
    (hne : ¬ ((fun ξ : Space d => m₀ ‖ξ‖) =ᵐ[volume] 0)) :
    ∃ f : 𝓢(Space d, ℂ),
      MemLp (radialMultiplierOp m₀ f) 2 volume ∧
      0 < volume {x : Space d | (2 : ℝ) < ‖radialMultiplierOp m₀ f x‖} ∧
      volume {x : Space d | (2 : ℝ) < ‖radialMultiplierOp m₀ f x‖} < ⊤ := by
  have hexR : ∃ R : ℕ, 1 ≤ R ∧
      ¬ (∀ᵐ ξ ∂volume, ξ ∈ Metric.ball (0 : Space d) R → m₀ ‖ξ‖ = 0) := by
    by_contra hall
    push Not at hall
    apply hne
    have hcov : ∀ᵐ ξ ∂volume, ∀ R : ℕ, 1 ≤ R → ξ ∈ Metric.ball (0 : Space d) R → m₀ ‖ξ‖ = 0 := by
      rw [ae_all_iff]
      intro R
      by_cases hR : 1 ≤ R
      · filter_upwards [hall R hR] with ξ hξ _ hball using hξ hball
      · exact Eventually.of_forall fun _ h => (hR h).elim
    filter_upwards [hcov] with ξ hξ
    obtain ⟨n, hn⟩ := exists_nat_gt ‖ξ‖
    have hR1 : 1 ≤ n + 1 := by omega
    have hball : ξ ∈ Metric.ball (0 : Space d) (n + 1 : ℕ) := by
      rw [Metric.mem_ball, dist_zero_right]
      push_cast; linarith
    exact hξ (n + 1) hR1 hball
  obtain ⟨R, hR1, hR_ne⟩ := hexR
  let bump : ContDiffBump (0 : Space d) := ⟨(R : ℝ), (R : ℝ) + 1, by positivity, by linarith⟩
  let φ_fun : Space d → ℂ := fun ξ => (bump ξ : ℂ)
  have hφ_cpt : HasCompactSupport φ_fun :=
    bump.hasCompactSupport.comp_left (g := Complex.ofRealCLM) rfl
  have hφ_smooth : ContDiff ℝ (∞ : WithTop ℕ∞) φ_fun :=
    Complex.ofRealCLM.contDiff.comp bump.contDiff
  let φ : 𝓢(Space d, ℂ) := hφ_cpt.toSchwartzMap hφ_smooth
  let f₀ : 𝓢(Space d, ℂ) := 𝓕⁻ φ
  have hf₀_hat : ∀ ξ : Space d, fourierTransform (fun x => f₀ x) ξ = φ ξ := by
    intro ξ
    rw [fourierTransform_eq_fourier]
    change (𝓕 (𝓕⁻ φ)) ξ = φ ξ
    rw [fourier_fourierInv_eq]
  let g : Space d → ℂ := fun ξ => m₀ ‖ξ‖ * φ ξ
  have hg_meas : AEStronglyMeasurable g volume :=
    (hm_meas.comp continuous_norm.measurable).aestronglyMeasurable.mul φ.continuous.aestronglyMeasurable
  have hg1 : Integrable g volume := by
    refine (φ.integrable (μ := volume)).norm.const_mul (max M 0) |>.mono' hg_meas ?_
    refine Eventually.of_forall fun ξ => ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (le_trans (hm_bdd ‖ξ‖) (le_max_left _ _)) (norm_nonneg _)
  have hg2 : MemLp g 2 volume := by
    refine ((φ.memLp 2 (by norm_num) volume).norm.const_mul (max M 0)).mono' hg_meas ?_
    refine Eventually.of_forall fun ξ => ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (le_trans (hm_bdd ‖ξ‖) (le_max_left _ _)) (norm_nonneg _)
  have hg_ne_zero : ¬ (g =ᵐ[volume] 0) := by
    intro h0
    apply hR_ne
    filter_upwards [h0] with ξ hξ hball
    have hb1 : bump ξ = 1 := bump.one_of_mem_closedBall (Metric.ball_subset_closedBall hball)
    have hφ1 : φ ξ = 1 := by change (bump ξ : ℂ) = 1; rw [hb1]; simp
    have hmul : m₀ ‖ξ‖ * 1 = 0 := by simpa [g, hφ1] using hξ
    simpa using hmul
  have hOp_eq : radialMultiplierOp m₀ f₀ = invFourierTransform g := by
    ext x
    simp only [radialMultiplierOp, invFourierTransform, g]
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    dsimp only; rw [hf₀_hat ξ]
  have hOp_ae : radialMultiplierOp m₀ f₀ =ᵐ[volume] ((𝓕⁻ (hg2.toLp g) : Lp ℂ 2 volume) : Space d → ℂ) := by
    rw [hOp_eq]
    exact invFourierTransform_ae_eq_L2 g hg1 hg2
  have hOp_L2 : MemLp (radialMultiplierOp m₀ f₀) 2 volume :=
    (Lp.memLp (𝓕⁻ (hg2.toLp g) : Lp ℂ 2 volume)).ae_eq hOp_ae.symm
  have hOp_ne0 : ¬ (radialMultiplierOp m₀ f₀ =ᵐ[volume] 0) := by
    intro h0
    have hH0 : (𝓕⁻ (hg2.toLp g) : Lp ℂ 2 volume) = 0 := by
      rw [Lp.eq_zero_iff_ae_eq_zero]
      exact hOp_ae.symm.trans h0
    have hG0 : hg2.toLp g = 0 := by
      have hnorm : ‖hg2.toLp g‖ = 0 := by
        have := (Lp.fourierTransformₗᵢ (Space d) ℂ).symm.norm_map (hg2.toLp g)
        change ‖(𝓕⁻ (hg2.toLp g) : Lp ℂ 2 volume)‖ = ‖hg2.toLp g‖ at this
        rw [hH0, norm_zero] at this
        exact this.symm
      exact norm_eq_zero.mp hnorm
    apply hg_ne_zero
    exact hg2.coeFn_toLp.symm.trans (Lp.eq_zero_iff_ae_eq_zero.mp hG0)
  have hex_c : ∃ n : ℕ, 0 < volume {x : Space d | (1 : ℝ) / ((n : ℝ) + 1) < ‖radialMultiplierOp m₀ f₀ x‖} := by
    by_contra hall
    push Not at hall
    apply hOp_ne0
    have hnull : volume {x : Space d | radialMultiplierOp m₀ f₀ x ≠ 0} = 0 := by
      have hsub : {x : Space d | radialMultiplierOp m₀ f₀ x ≠ 0} ⊆
          ⋃ n : ℕ, {x : Space d | (1 : ℝ) / ((n : ℝ) + 1) < ‖radialMultiplierOp m₀ f₀ x‖} := by
        intro x hx
        have hpos : 0 < ‖radialMultiplierOp m₀ f₀ x‖ := norm_pos_iff.mpr hx
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
        exact Set.mem_iUnion.mpr ⟨n, by exact_mod_cast hn⟩
      refine measure_mono_null hsub (measure_iUnion_null fun n => ?_)
      exact le_antisymm (hall n) zero_le
    exact ae_iff.mpr hnull
  obtain ⟨n, hn_pos⟩ := hex_c
  let scale : ℝ := 2 * ((n : ℝ) + 1)
  have hscale_pos : 0 < scale := by positivity
  refine ⟨(scale : ℂ) • f₀, ?_, ?_, ?_⟩
  · have heq : radialMultiplierOp m₀ ((scale : ℂ) • f₀) =
        fun x => (scale : ℂ) * radialMultiplierOp m₀ f₀ x :=
      funext (radialMultiplierOp_smul m₀ (scale : ℂ) f₀)
    rw [heq]
    exact hOp_L2.const_mul (scale : ℂ)
  · have hsub : {x : Space d | (1 : ℝ) / ((n : ℝ) + 1) < ‖radialMultiplierOp m₀ f₀ x‖} ⊆
        {x : Space d | (2 : ℝ) < ‖radialMultiplierOp m₀ ((scale : ℂ) • f₀) x‖} := by
      intro x hx
      rw [Set.mem_ofPred_eq, radialMultiplierOp_smul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (le_of_lt hscale_pos)]
      have h1 : (2 : ℝ) = scale * (1 / ((n : ℝ) + 1)) := by
        dsimp only [scale]; field_simp
      rw [h1]
      exact mul_lt_mul_of_pos_left hx hscale_pos
    exact lt_of_lt_of_le hn_pos (measure_mono hsub)
  · have hL2 : MemLp (radialMultiplierOp m₀ ((scale : ℂ) • f₀)) 2 volume := by
      have heq : radialMultiplierOp m₀ ((scale : ℂ) • f₀) =
          fun x => (scale : ℂ) * radialMultiplierOp m₀ f₀ x :=
        funext (radialMultiplierOp_smul m₀ (scale : ℂ) f₀)
      rw [heq]
      exact hOp_L2.const_mul (scale : ℂ)
    have hmarkov := mul_meas_ge_le_lintegral₀ (hL2.aestronglyMeasurable.eNorm.pow_const (2 : ℝ))
      (ENNReal.ofReal (4 : ℝ))
    have hsub : {x : Space d | (2 : ℝ) < ‖radialMultiplierOp m₀ ((scale : ℂ) • f₀) x‖} ⊆
        {x : Space d | ENNReal.ofReal (4 : ℝ) ≤ ‖radialMultiplierOp m₀ ((scale : ℂ) • f₀) x‖ₑ ^ (2 : ℝ)} := by
      intro x hx
      rw [Set.mem_ofPred_eq] at hx ⊢
      have h4 : ENNReal.ofReal (4 : ℝ) = (ENNReal.ofReal (2 : ℝ)) ^ (2 : ℝ) := by
        rw [ENNReal.ofReal_rpow_of_nonneg (by norm_num) (by norm_num)]
        norm_num
      rw [h4, ← ofReal_norm_eq_eNorm_aux]
      exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (le_of_lt hx)) (by norm_num)
    have hlt_int : ∫⁻ x : Space d, ‖radialMultiplierOp m₀ ((scale : ℂ) • f₀) x‖ₑ ^ (2 : ℝ) < ⊤ := by
      have h := hL2.eLpNorm_lt_top
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hL2.aestronglyMeasurable] at h
      simp only [ENNReal.toReal_ofNat] at h
      by_contra htop
      rw [not_lt, top_le_iff] at htop
      rw [htop, ENNReal.top_rpow_of_pos (by norm_num)] at h
      exact lt_irrefl ⊤ h
    have h4_ne : ENNReal.ofReal (4 : ℝ) ≠ 0 := by simp
    have hmul_lt : ENNReal.ofReal (4 : ℝ) *
        volume {x : Space d | (2 : ℝ) < ‖radialMultiplierOp m₀ ((scale : ℂ) • f₀) x‖} < ⊤ := by
      refine lt_of_le_of_lt ?_ (lt_of_le_of_lt hmarkov hlt_int)
      gcongr
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.mul_top h4_ne] at hmul_lt
    exact lt_irrefl ⊤ hmul_lt

/-- Tail shrinkage of `L^r` norm outside balls `Metric.ball 0 R` as `R → ∞`. -/
private lemma exists_ball_tail_eLpNorm_lt {d : ℕ} {f : Space d → ℂ} {r : ℝ}
    (hr : 1 ≤ r) (hf : MemLp f (ENNReal.ofReal r) volume) (ε : ℝ) (hε : 0 < ε) :
    ∃ R : ℝ, 1 ≤ R ∧
      eLpNorm ((Metric.ball (0 : Space d) R)ᶜ.indicator f) (ENNReal.ofReal r) volume ≤
        ENNReal.ofReal ε := by
  have hr_pos : 0 < r := by linarith
  have hr0 : ENNReal.ofReal r ≠ 0 := by simp [hr_pos]
  have hrtop : ENNReal.ofReal r ≠ ⊤ := ENNReal.ofReal_ne_top
  have hint : Integrable (fun x : Space d => ‖f x‖ ^ r) volume := by
    simpa [ENNReal.toReal_ofReal (le_of_lt hr_pos)] using hf.integrable_norm_rpow hr0 hrtop
  have htend : Tendsto (fun n : ℕ => ∫ x : Space d,
      ((Metric.ball (0 : Space d) (n : ℝ))ᶜ.indicator (fun y => ‖f y‖ ^ r)) x)
      atTop (nhds 0) := by
    have h0 : (0 : ℝ) = ∫ _x : Space d, (0 : ℝ) := by simp
    rw [h0]
    refine tendsto_integral_of_dominated_convergence (fun x => ‖f x‖ ^ r) ?_ hint ?_ ?_
    · intro n
      exact hint.aestronglyMeasurable.indicator measurableSet_ball.compl
    · intro n
      refine Eventually.of_forall fun x => ?_
      by_cases hx : x ∈ (Metric.ball (0 : Space d) (n : ℝ))ᶜ
      · rw [Set.indicator_of_mem hx, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      · rw [Set.indicator_of_notMem hx, norm_zero]
        exact Real.rpow_nonneg (norm_nonneg _) _
    · refine Eventually.of_forall fun x => ?_
      refine tendsto_atTop_of_eventually_const (i₀ := Nat.floor ‖x‖ + 1) ?_
      intro n hn
      have hmem : x ∈ Metric.ball (0 : Space d) (n : ℝ) := by
        rw [Metric.mem_ball, dist_zero_right]
        have h1 : ‖x‖ < (Nat.floor ‖x‖ : ℝ) + 1 := Nat.lt_floor_add_one ‖x‖
        have h2 : (Nat.floor ‖x‖ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      simp [hmem]
  have hev := (Metric.tendsto_atTop.mp htend) (ε ^ r) (Real.rpow_pos_of_pos hε r)
  obtain ⟨N₀, hN₀⟩ := hev
  let n : ℕ := max N₀ 1
  refine ⟨(n : ℝ), by exact_mod_cast le_max_right N₀ 1, ?_⟩
  have hlt : ∫ x : Space d, ((Metric.ball (0 : Space d) (n : ℝ))ᶜ.indicator (fun y => ‖f y‖ ^ r)) x <
      ε ^ r := by
    have hd := hN₀ n (le_max_left N₀ 1)
    rw [Real.dist_eq, sub_zero] at hd
    exact lt_of_le_of_lt (le_abs_self _) hd
  have hmeas_ind : AEStronglyMeasurable ((Metric.ball (0 : Space d) (n : ℝ))ᶜ.indicator f) volume :=
    hf.aestronglyMeasurable.indicator measurableSet_ball.compl
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hr0 hrtop hmeas_ind, ENNReal.toReal_ofReal (le_of_lt hr_pos)]
  have hlint : ∫⁻ x : Space d,
      ‖((Metric.ball (0 : Space d) (n : ℝ))ᶜ.indicator f) x‖ₑ ^ r ≤ ENNReal.ofReal (ε ^ r) := by
    have heq : (fun x : Space d => ‖((Metric.ball (0 : Space d) (n : ℝ))ᶜ.indicator f) x‖ₑ ^ r) =
        fun x => ENNReal.ofReal (((Metric.ball (0 : Space d) (n : ℝ))ᶜ.indicator (fun y => ‖f y‖ ^ r)) x) := by
      ext x
      by_cases hx : x ∈ (Metric.ball (0 : Space d) (n : ℝ))ᶜ
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, ← ofReal_norm_eq_eNorm_aux,
          ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (le_of_lt hr_pos)]
      · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, eNorm_zero,
          ENNReal.zero_rpow_of_pos hr_pos, ENNReal.ofReal_zero]
    rw [heq]
    have hint_ind : Integrable
        ((Metric.ball (0 : Space d) (n : ℝ))ᶜ.indicator (fun y => ‖f y‖ ^ r)) volume :=
      hint.indicator measurableSet_ball.compl
    rw [← ofReal_integral_eq_lintegral_ofReal hint_ind
      (Eventually.of_forall fun x => by
        by_cases hx : x ∈ (Metric.ball (0 : Space d) (n : ℝ))ᶜ
        · rw [Set.indicator_of_mem hx]; exact Real.rpow_nonneg (norm_nonneg _) _
        · rw [Set.indicator_of_notMem hx]; exact le_rfl)]
    exact ENNReal.ofReal_le_ofReal (le_of_lt hlt)
  calc
    (∫⁻ x : Space d, ‖((Metric.ball (0 : Space d) (n : ℝ))ᶜ.indicator f) x‖ₑ ^ r) ^ (1 / r)
      ≤ (ENNReal.ofReal (ε ^ r)) ^ (1 / r) := ENNReal.rpow_le_rpow hlint (by positivity)
    _ = ENNReal.ofReal ((ε ^ r) ^ (1 / r)) :=
        ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (le_of_lt hε) r) (by positivity)
    _ = ENNReal.ofReal ε := by
        rw [← Real.rpow_mul (le_of_lt hε), mul_one_div_cancel (ne_of_gt hr_pos), Real.rpow_one]

/-- `L^p` upper bound for the shifted test packet `f_N`. -/
private lemma fN_eLpNorm_upper {d : ℕ} {p R R₃ : ℝ} (hp1 : 1 < p) (hR_pos : 0 < R) (hR_ge3 : R₃ ≤ R)
    (N : ℕ) (hN1 : 1 ≤ N)
    (M_j : ℕ → ℕ) (hMj_le : ∀ j : ℕ, (M_j j : ℝ) ≤ (2 : ℝ) ^ ((j : ℝ) * p))
    (Idx : Finset (ℕ × ℕ))
    (hIdx_eq : Idx = (Finset.Icc 1 N).biUnion (fun j => (Finset.range (M_j j)).image (fun k => (j, k))))
    (hIdx_pos : 1 ≤ Idx.card)
    (center : ℕ × ℕ → Space d)
    (hcenter_sep : ∀ p₁ ∈ Idx, ∀ p₂ ∈ Idx, p₁ ≠ p₂ → 5 * R ≤ ‖center p₁ - center p₂‖)
    (f : 𝓢(Space d, ℂ))
    (hf_tail : eLpNorm ((Metric.ball (0 : Space d) R₃)ᶜ.indicator (fun x => f x)) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal ((eLpNorm (fun x => f x) (ENNReal.ofReal p) volume).toReal / (Idx.card : ℝ))) :
    let f_N : 𝓢(Space d, ℂ) :=
      ∑ p_idx ∈ Idx, (((2 : ℝ) ^ (-(p_idx.1 : ℝ)) : ℝ) : ℂ) • SchwartzMap.compSubConstCLM ℂ (center p_idx) f
    eLpNorm (fun x => f_N x) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal (2 * (N : ℝ) ^ (1 / p) *
        (eLpNorm (fun x => f x) (ENNReal.ofReal p) volume).toReal) := by
  intro f_N
  let f_main : Space d → ℂ := fun x =>
    ∑ p_idx ∈ Idx, (((2 : ℝ) ^ (-(p_idx.1 : ℝ)) : ℝ) : ℂ) *
      ((Metric.ball (0 : Space d) R).indicator (fun y => f y)) (x - center p_idx)
  let f_tail_sum : Space d → ℂ := fun x =>
    ∑ p_idx ∈ Idx, (((2 : ℝ) ^ (-(p_idx.1 : ℝ)) : ℝ) : ℂ) *
      ((Metric.ball (0 : Space d) R)ᶜ.indicator (fun y => f y)) (x - center p_idx)
  have hfN_split : (fun x => f_N x) = f_main + f_tail_sum := by
    ext x
    simp only [f_N, f_main, f_tail_sum, Pi.add_apply, sum_apply,
      smul_apply, SchwartzMap.compSubConstCLM_apply, smul_eq_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p_idx _ => ?_
    rw [← mul_add]
    by_cases hx : x - center p_idx ∈ Metric.ball (0 : Space d) R
    · simp [hx]
    · simp [hx]
  have hp_pos : 0 < p := by linarith
  have hp_ge1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (le_of_lt hp1)
  have hp0 : ENNReal.ofReal p ≠ 0 := by simp [hp_pos]
  have hptop : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  have hf_norm_lt : eLpNorm (fun x => f x) (ENNReal.ofReal p) volume < ⊤ :=
    (f.memLp (ENNReal.ofReal p) hp0 volume).eLpNorm_lt_top
  have hmain_meas : AEStronglyMeasurable f_main volume := by
    refine Finset.aestronglyMeasurable_fun_sum Idx fun p_idx _ => ?_
    have h1 : AEStronglyMeasurable ((Metric.ball (0 : Space d) R).indicator (fun y => f y)) volume :=
      f.continuous.aestronglyMeasurable.indicator measurableSet_ball
    exact aestronglyMeasurable_const.mul
      (h1.comp_measurePreserving (measurePreserving_sub_right volume (center p_idx)))
  have htail_meas : AEStronglyMeasurable f_tail_sum volume := by
    refine Finset.aestronglyMeasurable_fun_sum Idx fun p_idx _ => ?_
    have h1 : AEStronglyMeasurable ((Metric.ball (0 : Space d) R)ᶜ.indicator (fun y => f y)) volume :=
      f.continuous.aestronglyMeasurable.indicator measurableSet_ball.compl
    exact aestronglyMeasurable_const.mul
      (h1.comp_measurePreserving (measurePreserving_sub_right volume (center p_idx)))
  have hmain_le : eLpNorm f_main (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal ((N : ℝ) ^ (1 / p) *
        (eLpNorm (fun x => f x) (ENNReal.ofReal p) volume).toReal) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop hmain_meas,
      ENNReal.toReal_ofReal (le_of_lt hp_pos)]
    have hpw : ∀ x : Space d,
        ‖f_main x‖ₑ ^ p = ∑ p_idx ∈ Idx,
          (ENNReal.ofReal ((2 : ℝ) ^ (-(p_idx.1 : ℝ))) *
            ‖((Metric.ball (0 : Space d) R).indicator (fun y => f y)) (x - center p_idx)‖ₑ) ^ p := by
      intro x
      by_cases hex : ∃ p₀ ∈ Idx, x - center p₀ ∈ Metric.ball (0 : Space d) R
      · obtain ⟨p₀, hp₀, hmem₀⟩ := hex
        have huniq : ∀ p' ∈ Idx, p' ≠ p₀ → x - center p' ∉ Metric.ball (0 : Space d) R := by
          intro p' hp' hne' hmem'
          rw [Metric.mem_ball, dist_zero_right] at hmem₀ hmem'
          have hsep := hcenter_sep p' hp' p₀ hp₀ hne'
          have htri : ‖center p' - center p₀‖ ≤ ‖x - center p₀‖ + ‖x - center p'‖ := by
            calc
              ‖center p' - center p₀‖ = ‖(x - center p₀) - (x - center p')‖ := by abel_nf
              _ ≤ ‖x - center p₀‖ + ‖x - center p'‖ := norm_sub_le _ _
          linarith
        have hlhs : f_main x = (((2 : ℝ) ^ (-(p₀.1 : ℝ)) : ℝ) : ℂ) *
            ((Metric.ball (0 : Space d) R).indicator (fun y => f y)) (x - center p₀) := by
          dsimp only [f_main]
          rw [Finset.sum_eq_single p₀]
          · intro p' hp' hne'
            simp [Set.indicator_of_notMem (huniq p' hp' hne')]
          · intro hnot; exact (hnot hp₀).elim
        have hrhs : ∑ p_idx ∈ Idx,
            (ENNReal.ofReal ((2 : ℝ) ^ (-(p_idx.1 : ℝ))) *
              ‖((Metric.ball (0 : Space d) R).indicator (fun y => f y)) (x - center p_idx)‖ₑ) ^ p =
            (ENNReal.ofReal ((2 : ℝ) ^ (-(p₀.1 : ℝ))) *
              ‖((Metric.ball (0 : Space d) R).indicator (fun y => f y)) (x - center p₀)‖ₑ) ^ p := by
          rw [Finset.sum_eq_single p₀]
          · intro p' hp' hne'
            rw [Set.indicator_of_notMem (huniq p' hp' hne'), eNorm_zero, mul_zero,
              ENNReal.zero_rpow_of_pos hp_pos]
          · intro hnot; exact (hnot hp₀).elim
        rw [hlhs, hrhs, eNorm_mul]
        congr 2
        rw [← ofReal_norm_eq_eNorm_aux, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      · push Not at hex
        have hlhs : f_main x = 0 := by
          dsimp only [f_main]
          refine Finset.sum_eq_zero fun p' hp' => ?_
          simp [Set.indicator_of_notMem (hex p' hp')]
        have hrhs : ∑ p_idx ∈ Idx,
            (ENNReal.ofReal ((2 : ℝ) ^ (-(p_idx.1 : ℝ))) *
              ‖((Metric.ball (0 : Space d) R).indicator (fun y => f y)) (x - center p_idx)‖ₑ) ^ p = 0 := by
          refine Finset.sum_eq_zero fun p' hp' => ?_
          rw [Set.indicator_of_notMem (hex p' hp'), eNorm_zero, mul_zero,
            ENNReal.zero_rpow_of_pos hp_pos]
        rw [hlhs, hrhs, eNorm_zero, ENNReal.zero_rpow_of_pos hp_pos]
    simp_rw [hpw]
    have hsum_lint : ∫⁻ x : Space d, ∑ p_idx ∈ Idx,
          (ENNReal.ofReal ((2 : ℝ) ^ (-(p_idx.1 : ℝ))) *
            ‖((Metric.ball (0 : Space d) R).indicator (fun y => f y)) (x - center p_idx)‖ₑ) ^ p =
        ∑ p_idx ∈ Idx, ∫⁻ x : Space d,
          (ENNReal.ofReal ((2 : ℝ) ^ (-(p_idx.1 : ℝ))) *
            ‖((Metric.ball (0 : Space d) R).indicator (fun y => f y)) (x - center p_idx)‖ₑ) ^ p := by
      classical
      suffices ∀ S : Finset (ℕ × ℕ),
          ∫⁻ x : Space d, ∑ p_idx ∈ S,
            (ENNReal.ofReal ((2 : ℝ) ^ (-(p_idx.1 : ℝ))) *
              ‖((Metric.ball (0 : Space d) R).indicator (fun y => f y)) (x - center p_idx)‖ₑ) ^ p =
          ∑ p_idx ∈ S, ∫⁻ x : Space d,
            (ENNReal.ofReal ((2 : ℝ) ^ (-(p_idx.1 : ℝ))) *
              ‖((Metric.ball (0 : Space d) R).indicator (fun y => f y)) (x - center p_idx)‖ₑ) ^ p from
        this Idx
      intro S
      induction S using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        rw [lintegral_add_left ?_, ih]
        exact (((f.continuous.measurable.indicator measurableSet_ball).comp
          (measurable_id.sub measurable_const)).eNorm.const_mul _).pow_const p
    rw [hsum_lint]
    have hterm_le : ∀ p_idx ∈ Idx,
        ∫⁻ x : Space d,
          (ENNReal.ofReal ((2 : ℝ) ^ (-(p_idx.1 : ℝ))) *
            ‖((Metric.ball (0 : Space d) R).indicator (fun y => f y)) (x - center p_idx)‖ₑ) ^ p ≤
        ENNReal.ofReal ((2 : ℝ) ^ (-(p_idx.1 : ℝ) * p)) *
          (eLpNorm (fun x => f x) (ENNReal.ofReal p) volume) ^ p := by
      intro p_idx _
      have hmul_pow : ∀ x : Space d,
          (ENNReal.ofReal ((2 : ℝ) ^ (-(p_idx.1 : ℝ))) *
            ‖((Metric.ball (0 : Space d) R).indicator (fun y => f y)) (x - center p_idx)‖ₑ) ^ p =
          ENNReal.ofReal ((2 : ℝ) ^ (-(p_idx.1 : ℝ) * p)) *
            ‖((Metric.ball (0 : Space d) R).indicator (fun y => f y)) (x - center p_idx)‖ₑ ^ p := by
        intro x
        rw [ENNReal.mul_rpow_of_nonneg _ _ (le_of_lt hp_pos),
          ENNReal.ofReal_rpow_of_nonneg (by positivity) (le_of_lt hp_pos),
          ← Real.rpow_mul (by norm_num)]
      simp_rw [hmul_pow]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      gcongr
      have hshift : ∫⁻ x : Space d,
          ‖((Metric.ball (0 : Space d) R).indicator (fun y => f y)) (x - center p_idx)‖ₑ ^ p =
          ∫⁻ y : Space d, ‖((Metric.ball (0 : Space d) R).indicator (fun z => f z)) y‖ₑ ^ p :=
        lintegral_sub_right_eq_self
          (fun y => ‖((Metric.ball (0 : Space d) R).indicator (fun z => f z)) y‖ₑ ^ p) (center p_idx)
      rw [hshift]
      have hle_f : ∫⁻ y : Space d, ‖((Metric.ball (0 : Space d) R).indicator (fun z => f z)) y‖ₑ ^ p ≤
          ∫⁻ y : Space d, ‖f y‖ₑ ^ p := by
        refine lintegral_mono fun y => ?_
        by_cases hy : y ∈ Metric.ball (0 : Space d) R
        · simp [hy]
        · simp [hy, ENNReal.zero_rpow_of_pos hp_pos]
      refine le_trans hle_f ?_
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop f.continuous.aestronglyMeasurable,
        ENNReal.toReal_ofReal (le_of_lt hp_pos),
        ← ENNReal.rpow_mul, one_div_mul_cancel (ne_of_gt hp_pos), ENNReal.rpow_one]
    have hsum_le : ∑ p_idx ∈ Idx,
        ENNReal.ofReal ((2 : ℝ) ^ (-(p_idx.1 : ℝ) * p)) *
          (eLpNorm (fun x => f x) (ENNReal.ofReal p) volume) ^ p ≤
        ENNReal.ofReal (N : ℝ) * (eLpNorm (fun x => f x) (ENNReal.ofReal p) volume) ^ p := by
      rw [← Finset.sum_mul]
      gcongr
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [hIdx_eq, Finset.sum_biUnion]
      · calc
          ∑ j ∈ Finset.Icc 1 N, ∑ p_idx ∈ (Finset.range (M_j j)).image (fun k => (j, k)),
              (2 : ℝ) ^ (-(p_idx.1 : ℝ) * p)
            = ∑ j ∈ Finset.Icc 1 N, (M_j j : ℝ) * (2 : ℝ) ^ (-(j : ℝ) * p) := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.sum_image (fun a _ b _ h => (Prod.mk.inj h).2)]
              simp
          _ ≤ ∑ j ∈ Finset.Icc 1 N, (2 : ℝ) ^ ((j : ℝ) * p) * (2 : ℝ) ^ (-(j : ℝ) * p) := by
              refine Finset.sum_le_sum fun j _ =>
                mul_le_mul_of_nonneg_right (hMj_le j) (by positivity)
          _ = ∑ _j ∈ Finset.Icc 1 N, (1 : ℝ) := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [← Real.rpow_add (by norm_num)]
              have : (j : ℝ) * p + -(j : ℝ) * p = 0 := by ring
              rw [this, Real.rpow_zero]
          _ = (N : ℝ) := by
              rw [Finset.sum_const, nsmul_eq_mul, mul_one, Nat.card_Icc]
              exact_mod_cast (show N + 1 - 1 = N by omega)
      · intro j₁ _ j₂ _ hne12
        rw [Function.onFun, Finset.disjoint_left]
        intro p hp1' hp2'
        rcases Finset.mem_image.mp hp1' with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp hp2' with ⟨_, _, hEq⟩
        exact hne12 (Prod.mk.inj hEq).1.symm
    have htot : (∑ p_idx ∈ Idx, ∫⁻ x : Space d,
        (ENNReal.ofReal ((2 : ℝ) ^ (-(p_idx.1 : ℝ))) *
          ‖((Metric.ball (0 : Space d) R).indicator (fun y => f y)) (x - center p_idx)‖ₑ) ^ p) ^ (1 / p) ≤
        (ENNReal.ofReal (N : ℝ) * (eLpNorm (fun x => f x) (ENNReal.ofReal p) volume) ^ p) ^ (1 / p) :=
      ENNReal.rpow_le_rpow (le_trans (Finset.sum_le_sum hterm_le) hsum_le) (by positivity)
    refine le_trans htot ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ← ENNReal.rpow_mul, mul_one_div_cancel (ne_of_gt hp_pos), ENNReal.rpow_one,
      ENNReal.ofReal_rpow_of_nonneg (Nat.cast_nonneg N) (by positivity),
      ENNReal.ofReal_mul (Real.rpow_nonneg (Nat.cast_nonneg N) _),
      ENNReal.ofReal_toReal hf_norm_lt.ne]
  have htail_le : eLpNorm f_tail_sum (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal (eLpNorm (fun x => f x) (ENNReal.ofReal p) volume).toReal := by
    let ε_f : ℝ := (eLpNorm (fun x => f x) (ENNReal.ofReal p) volume).toReal / (Idx.card : ℝ)
    have hsum_tri : eLpNorm f_tail_sum (ENNReal.ofReal p) volume ≤
        ∑ p_idx ∈ Idx, eLpNorm (fun x => (((2 : ℝ) ^ (-(p_idx.1 : ℝ)) : ℝ) : ℂ) *
          ((Metric.ball (0 : Space d) R)ᶜ.indicator (fun y => f y)) (x - center p_idx))
          (ENNReal.ofReal p) volume := by
      have heq_f : f_tail_sum = ∑ p_idx ∈ Idx, fun x => (((2 : ℝ) ^ (-(p_idx.1 : ℝ)) : ℝ) : ℂ) *
          ((Metric.ball (0 : Space d) R)ᶜ.indicator (fun y => f y)) (x - center p_idx) := by
        ext x; simp [f_tail_sum]
      rw [heq_f]
      exact eLpNorm_sum_le hp_ge1
    have hterm : ∀ p_idx ∈ Idx,
        eLpNorm (fun x => (((2 : ℝ) ^ (-(p_idx.1 : ℝ)) : ℝ) : ℂ) *
          ((Metric.ball (0 : Space d) R)ᶜ.indicator (fun y => f y)) (x - center p_idx))
          (ENNReal.ofReal p) volume ≤ ENNReal.ofReal ε_f := by
      intro p_idx _
      have hsmul : eLpNorm (fun x => (((2 : ℝ) ^ (-(p_idx.1 : ℝ)) : ℝ) : ℂ) *
          ((Metric.ball (0 : Space d) R)ᶜ.indicator (fun y => f y)) (x - center p_idx))
          (ENNReal.ofReal p) volume =
          ‖(((2 : ℝ) ^ (-(p_idx.1 : ℝ)) : ℝ) : ℂ)‖ₑ *
            eLpNorm (fun x => ((Metric.ball (0 : Space d) R)ᶜ.indicator (fun y => f y)) (x - center p_idx))
              (ENNReal.ofReal p) volume :=
        eLpNorm_const_smul ((((2 : ℝ) ^ (-(p_idx.1 : ℝ)) : ℝ) : ℂ)) _ _ _
      rw [hsmul]
      have hshift :
          eLpNorm ((Metric.ball (0 : Space d) R)ᶜ.indicator (fun y => f y) ∘ (· - center p_idx))
            (ENNReal.ofReal p) volume =
          eLpNorm ((Metric.ball (0 : Space d) R)ᶜ.indicator (fun y => f y))
            (ENNReal.ofReal p) volume :=
        eLpNorm_comp_measurePreserving
          (f.continuous.aestronglyMeasurable.indicator measurableSet_ball.compl)
          (measurePreserving_sub_right volume (center p_idx))
      change ‖(((2 : ℝ) ^ (-(p_idx.1 : ℝ)) : ℝ) : ℂ)‖ₑ *
        eLpNorm ((Metric.ball (0 : Space d) R)ᶜ.indicator (fun y => f y) ∘ (· - center p_idx))
          (ENNReal.ofReal p) volume ≤ _
      rw [hshift]
      have hcoef_le1 : ‖(((2 : ℝ) ^ (-(p_idx.1 : ℝ)) : ℝ) : ℂ)‖ₑ ≤ 1 := by
        rw [← ofReal_norm_eq_eNorm_aux, Complex.norm_real, Real.norm_of_nonneg (by positivity),
          ← ENNReal.ofReal_one]
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 : (2 : ℝ) ^ (-(p_idx.1 : ℝ)) ≤ (2 : ℝ) ^ (0 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) p_idx.1])
        simpa using h1
      have hmono_R : eLpNorm ((Metric.ball (0 : Space d) R)ᶜ.indicator (fun y => f y))
          (ENNReal.ofReal p) volume ≤
          eLpNorm ((Metric.ball (0 : Space d) R₃)ᶜ.indicator (fun y => f y))
          (ENNReal.ofReal p) volume := by
        refine eLpNorm_mono_eNorm (f.continuous.aestronglyMeasurable.indicator measurableSet_ball.compl) fun y => ?_
        by_cases hy : y ∈ (Metric.ball (0 : Space d) R)ᶜ
        · have hy3 : y ∈ (Metric.ball (0 : Space d) R₃)ᶜ :=
            Set.compl_subset_compl.mpr (Metric.ball_subset_ball hR_ge3) hy
          simp [hy, hy3]
        · simp [hy]
      calc
        ‖(((2 : ℝ) ^ (-(p_idx.1 : ℝ)) : ℝ) : ℂ)‖ₑ *
            eLpNorm ((Metric.ball (0 : Space d) R)ᶜ.indicator (fun y => f y))
              (ENNReal.ofReal p) volume
          ≤ 1 * ENNReal.ofReal ε_f := by gcongr; exact le_trans hmono_R hf_tail
        _ = ENNReal.ofReal ε_f := one_mul _
    have hMtot_pos : (0 : ℝ) < (Idx.card : ℝ) := by exact_mod_cast (by omega : 0 < Idx.card)
    calc
      eLpNorm f_tail_sum (ENNReal.ofReal p) volume
        ≤ ∑ p_idx ∈ Idx, eLpNorm (fun x => (((2 : ℝ) ^ (-(p_idx.1 : ℝ)) : ℝ) : ℂ) *
            ((Metric.ball (0 : Space d) R)ᶜ.indicator (fun y => f y)) (x - center p_idx))
            (ENNReal.ofReal p) volume := hsum_tri
      _ ≤ ∑ _p_idx ∈ Idx, ENNReal.ofReal ε_f := Finset.sum_le_sum hterm
      _ = (Idx.card : ENNReal) * ENNReal.ofReal ε_f := by simp
      _ = ENNReal.ofReal ((Idx.card : ℝ) * ε_f) := by
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      _ = ENNReal.ofReal (eLpNorm (fun x => f x) (ENNReal.ofReal p) volume).toReal := by
          congr 1; dsimp only [ε_f]; field_simp [ne_of_gt hMtot_pos]
  rw [hfN_split]
  calc
    eLpNorm (f_main + f_tail_sum) (ENNReal.ofReal p) volume
      ≤ eLpNorm f_main (ENNReal.ofReal p) volume +
          eLpNorm f_tail_sum (ENNReal.ofReal p) volume :=
        eLpNorm_add_le hp_ge1
    _ ≤ ENNReal.ofReal ((N : ℝ) ^ (1 / p) *
          (eLpNorm (fun x => f x) (ENNReal.ofReal p) volume).toReal) +
        ENNReal.ofReal (eLpNorm (fun x => f x) (ENNReal.ofReal p) volume).toReal :=
        add_le_add hmain_le htail_le
    _ = ENNReal.ofReal (((N : ℝ) ^ (1 / p) + 1) *
          (eLpNorm (fun x => f x) (ENNReal.ofReal p) volume).toReal) := by
        rw [← ENNReal.ofReal_add (by positivity) ENNReal.toReal_nonneg]; ring_nf
    _ ≤ ENNReal.ofReal (2 * (N : ℝ) ^ (1 / p) *
          (eLpNorm (fun x => f x) (ENNReal.ofReal p) volume).toReal) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 : (1 : ℝ) ≤ (N : ℝ) ^ (1 / p) :=
          Real.one_le_rpow (by exact_mod_cast hN1) (by positivity)
        have hnn : 0 ≤ (eLpNorm (fun x => f x) (ENNReal.ofReal p) volume).toReal :=
          ENNReal.toReal_nonneg
        nlinarith

/-- Lower bound on the `L^{p, q}` Lorentz quasi-norm of `radialMultiplierOp m₀ f_N`. -/
private lemma fN_eLorentzNorm_lower {d : ℕ}
    {m₀ : ℝ → ℂ} (hm_meas : Measurable m₀) (M_m : ℝ) (hm_bdd : ∀ r : ℝ, ‖m₀ r‖ ≤ M_m)
    {p δ R R₂ : ℝ} (hp1 : 1 < p) (hδ_pos : 0 < δ) (hR_pos : 0 < R) (hR_ge2 : R₂ ≤ R)
    {q : ℝ≥0∞} (hq0 : 0 < q) (hq_ne_top : q ≠ ⊤)
    (N : ℕ) (hN1 : 1 ≤ N)
    (M_j : ℕ → ℕ) (hMj_ge : ∀ j ∈ Finset.Icc 1 N, (1 / 2 : ℝ) * (2 : ℝ) ^ ((j : ℝ) * p) ≤ (M_j j : ℝ))
    (Idx : Finset (ℕ × ℕ))
    (hIdx_eq : Idx = (Finset.Icc 1 N).biUnion (fun j => (Finset.range (M_j j)).image (fun k => (j, k))))
    (hIdx_pos : 1 ≤ Idx.card)
    (center : ℕ × ℕ → Space d)
    (hcenter_sep : ∀ p₁ ∈ Idx, ∀ p₂ ∈ Idx, p₁ ≠ p₂ → 5 * R ≤ ‖center p₁ - center p₂‖)
    (f : 𝓢(Space d, ℂ))
    (hh_L2 : MemLp (radialMultiplierOp m₀ f) 2 volume)
    (hEcore_ge : ENNReal.ofReal (δ / 2) ≤
      volume ({x : Space d | (2 : ℝ) < ‖radialMultiplierOp m₀ f x‖} ∩ Metric.ball (0 : Space d) R))
    (hh_tail : eLpNorm ((Metric.ball (0 : Space d) R₂)ᶜ.indicator (radialMultiplierOp m₀ f)) 2 volume ≤
      ENNReal.ofReal ((2 : ℝ) ^ (-(N : ℝ) - 2) * Real.sqrt δ / (Idx.card : ℝ))) :
    let f_N : 𝓢(Space d, ℂ) :=
      ∑ p_idx ∈ Idx, (((2 : ℝ) ^ (-(p_idx.1 : ℝ)) : ℝ) : ℂ) • SchwartzMap.compSubConstCLM ℂ (center p_idx) f
    let c₀ : ℝ := (1 / 2 : ℝ) * ((7 / 32 : ℝ) * δ) ^ (1 / p)
    let c₁ : ℝ := c₀ * (1 / 2 : ℝ) ^ (1 / q.toReal)
    ENNReal.ofReal (c₁ * (N : ℝ) ^ (1 / q.toReal)) ≤
      eLorentzNorm (radialMultiplierOp m₀ f_N) p q volume := by
  intro f_N c₀ c₁
  let h : Space d → ℂ := radialMultiplierOp m₀ f
  have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq0.ne' hq_ne_top
  have hc₀_pos : 0 < c₀ := by dsimp only [c₀]; positivity
  have hMtot_pos : (0 : ℝ) < (Idx.card : ℝ) := by exact_mod_cast (by omega : 0 < Idx.card)
  let ε_h : ℝ := (2 : ℝ) ^ (-(N : ℝ) - 2) * Real.sqrt δ / (Idx.card : ℝ)
  have hTm_fN : ∀ x : Space d,
      radialMultiplierOp m₀ f_N x =
        ∑ p_idx ∈ Idx, (((2 : ℝ) ^ (-(p_idx.1 : ℝ)) : ℝ) : ℂ) * h (x - center p_idx) := by
    intro x
    dsimp only [f_N]
    rw [radialMultiplierOp_sum m₀ hm_meas M_m hm_bdd]
    refine Finset.sum_congr rfl fun p_idx _ => ?_
    rw [radialMultiplierOp_smul, radialMultiplierOp_translate]
  let E_core : Set (Space d) := {x : Space d | (2 : ℝ) < ‖h x‖} ∩ Metric.ball (0 : Space d) R
  have hEcore_meas : MeasurableSet E_core :=
    (measurableSet_lt measurable_const (radialMultiplierOp_continuous m₀ hm_meas M_m hm_bdd f).norm.measurable).inter
      measurableSet_ball
  let E_set : ℕ × ℕ → Set (Space d) := fun p_idx => (fun y => y - center p_idx) ⁻¹' E_core
  have hEset_meas : ∀ p_idx, MeasurableSet (E_set p_idx) := fun p_idx =>
    hEcore_meas.preimage (measurable_id.sub measurable_const)
  have hEset_vol : ∀ p_idx, volume (E_set p_idx) = volume E_core := fun p_idx =>
    (measurePreserving_sub_right volume (center p_idx)).measure_preimage hEcore_meas.nullMeasurableSet
  have hEset_disj : Set.PairwiseDisjoint (Idx : Set (ℕ × ℕ)) E_set := by
    intro p₁ hp₁ p₂ hp₂ hne12
    rw [Function.onFun, Set.disjoint_left]
    intro x hx1 hx2
    have hd1 : ‖x - center p₁‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hx1.2
    have hd2 : ‖x - center p₂‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hx2.2
    have hsep := hcenter_sep p₁ hp₁ p₂ hp₂ hne12
    have htri : ‖center p₁ - center p₂‖ ≤ ‖x - center p₂‖ + ‖x - center p₁‖ := by
      calc
        ‖center p₁ - center p₂‖ = ‖(x - center p₂) - (x - center p₁)‖ := by abel_nf
        _ ≤ ‖x - center p₂‖ + ‖x - center p₁‖ := norm_sub_le _ _
    linarith
  have hgood_meas : ∀ p_idx ∈ Idx,
      ENNReal.ofReal ((7 / 16 : ℝ) * δ) ≤
        volume (E_set p_idx ∩ {x : Space d | (2 : ℝ) ^ (-(p_idx.1 : ℝ)) ≤ ‖radialMultiplierOp m₀ f_N x‖}) := by
    intro p_idx hp_idx
    let g_err : Space d → ℂ := fun x =>
      ∑ q_idx ∈ Idx.erase p_idx,
        (((2 : ℝ) ^ (-(q_idx.1 : ℝ)) : ℝ) : ℂ) * h (x - center q_idx)
    let B_bad : Set (Space d) := E_set p_idx ∩ {x : Space d | (2 : ℝ) ^ (-(p_idx.1 : ℝ)) < ‖g_err x‖}
    have hL2_gerr : eLpNorm ((E_set p_idx).indicator g_err) 2 volume ≤
        ENNReal.ofReal ((2 : ℝ) ^ (-(N : ℝ) - 2) * Real.sqrt δ) := by
      have hterm_g : ∀ q_idx ∈ Idx.erase p_idx,
          eLpNorm ((E_set p_idx).indicator (fun x =>
            (((2 : ℝ) ^ (-(q_idx.1 : ℝ)) : ℝ) : ℂ) * h (x - center q_idx))) 2 volume ≤
          ENNReal.ofReal ε_h := by
        intro q_idx hq_idx
        have hq_mem : q_idx ∈ Idx := Finset.mem_of_mem_erase hq_idx
        have hq_ne : q_idx ≠ p_idx := Finset.ne_of_mem_erase hq_idx
        have hsub_compl : ∀ x ∈ E_set p_idx, x - center q_idx ∈ (Metric.ball (0 : Space d) R₂)ᶜ := by
          intro x hx hmem
          have hd1 : ‖x - center p_idx‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hx.2
          have hd2 : ‖x - center q_idx‖ < R₂ := by simpa [Metric.mem_ball, dist_zero_right] using hmem
          have hsep := hcenter_sep q_idx hq_mem p_idx hp_idx hq_ne
          have htri : ‖center q_idx - center p_idx‖ ≤ ‖x - center p_idx‖ + ‖x - center q_idx‖ := by
            calc
              ‖center q_idx - center p_idx‖ = ‖(x - center p_idx) - (x - center q_idx)‖ := by abel_nf
              _ ≤ ‖x - center p_idx‖ + ‖x - center q_idx‖ := norm_sub_le _ _
          linarith
        have hpt : ∀ x : Space d,
            ‖((E_set p_idx).indicator (fun y =>
              (((2 : ℝ) ^ (-(q_idx.1 : ℝ)) : ℝ) : ℂ) * h (y - center q_idx))) x‖ ≤
            ‖((Metric.ball (0 : Space d) R₂)ᶜ.indicator h) (x - center q_idx)‖ := by
          intro x
          by_cases hx : x ∈ E_set p_idx
          · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (hsub_compl x hx), norm_mul,
              Complex.norm_real, Real.norm_of_nonneg (by positivity)]
            have hc1 : (2 : ℝ) ^ (-(q_idx.1 : ℝ)) ≤ 1 := by
              have := Real.rpow_le_rpow_of_exponent_le (x := (2 : ℝ)) (by norm_num)
                (show -(q_idx.1 : ℝ) ≤ 0 by linarith [Nat.cast_nonneg (α := ℝ) q_idx.1])
              simpa using this
            calc
              (2 : ℝ) ^ (-(q_idx.1 : ℝ)) * ‖h (x - center q_idx)‖
                ≤ 1 * ‖h (x - center q_idx)‖ := mul_le_mul_of_nonneg_right hc1 (norm_nonneg _)
              _ = ‖h (x - center q_idx)‖ := one_mul _
          · simp [hx]
        have hmono : eLpNorm ((E_set p_idx).indicator (fun y =>
              (((2 : ℝ) ^ (-(q_idx.1 : ℝ)) : ℝ) : ℂ) * h (y - center q_idx))) 2 volume ≤
            eLpNorm (fun x => ((Metric.ball (0 : Space d) R₂)ᶜ.indicator h) (x - center q_idx)) 2 volume := by
          refine eLpNorm_mono_eNorm
            ((aestronglyMeasurable_const.mul
              (hh_L2.aestronglyMeasurable.comp_measurePreserving
                (measurePreserving_sub_right volume (center q_idx)))).indicator (hEset_meas p_idx))
            fun x => ?_
          rw [← ofReal_norm_eq_eNorm_aux, ← ofReal_norm_eq_eNorm_aux]
          exact ENNReal.ofReal_le_ofReal (hpt x)
        have hshift :
            eLpNorm ((Metric.ball (0 : Space d) R₂)ᶜ.indicator h ∘ (· - center q_idx)) 2 volume =
            eLpNorm ((Metric.ball (0 : Space d) R₂)ᶜ.indicator h) 2 volume :=
          eLpNorm_comp_measurePreserving
            (hh_L2.aestronglyMeasurable.indicator measurableSet_ball.compl)
            (measurePreserving_sub_right volume (center q_idx))
        refine le_trans hmono ?_
        change eLpNorm ((Metric.ball (0 : Space d) R₂)ᶜ.indicator h ∘ (· - center q_idx)) 2 volume ≤ _
        rw [hshift]
        exact hh_tail
      have hind_eq : (E_set p_idx).indicator g_err =
          fun x => ∑ q_idx ∈ Idx.erase p_idx,
            (E_set p_idx).indicator (fun y =>
              (((2 : ℝ) ^ (-(q_idx.1 : ℝ)) : ℝ) : ℂ) * h (y - center q_idx)) x := by
        ext x
        by_cases hx : x ∈ E_set p_idx
        · simp [g_err, hx]
        · simp [hx]
      rw [hind_eq]
      have htri : eLpNorm (fun x => ∑ q_idx ∈ Idx.erase p_idx,
          (E_set p_idx).indicator (fun y =>
            (((2 : ℝ) ^ (-(q_idx.1 : ℝ)) : ℝ) : ℂ) * h (y - center q_idx)) x) 2 volume ≤
          ∑ q_idx ∈ Idx.erase p_idx, eLpNorm ((E_set p_idx).indicator (fun y =>
            (((2 : ℝ) ^ (-(q_idx.1 : ℝ)) : ℝ) : ℂ) * h (y - center q_idx))) 2 volume := by
        have heq_g : (fun x => ∑ q_idx ∈ Idx.erase p_idx,
            (E_set p_idx).indicator (fun y =>
              (((2 : ℝ) ^ (-(q_idx.1 : ℝ)) : ℝ) : ℂ) * h (y - center q_idx)) x) =
            ∑ q_idx ∈ Idx.erase p_idx, (E_set p_idx).indicator (fun y =>
              (((2 : ℝ) ^ (-(q_idx.1 : ℝ)) : ℝ) : ℂ) * h (y - center q_idx)) := by
          ext x; simp
        rw [heq_g]
        exact eLpNorm_sum_le (by norm_num)
      calc
        eLpNorm (fun x => ∑ q_idx ∈ Idx.erase p_idx,
            (E_set p_idx).indicator (fun y =>
              (((2 : ℝ) ^ (-(q_idx.1 : ℝ)) : ℝ) : ℂ) * h (y - center q_idx)) x) 2 volume
          ≤ ∑ q_idx ∈ Idx.erase p_idx, eLpNorm ((E_set p_idx).indicator (fun y =>
              (((2 : ℝ) ^ (-(q_idx.1 : ℝ)) : ℝ) : ℂ) * h (y - center q_idx))) 2 volume := htri
        _ ≤ ∑ _q_idx ∈ Idx.erase p_idx, ENNReal.ofReal ε_h := Finset.sum_le_sum hterm_g
        _ = ((Idx.erase p_idx).card : ENNReal) * ENNReal.ofReal ε_h := by simp
        _ ≤ (Idx.card : ENNReal) * ENNReal.ofReal ε_h := by
            gcongr; exact Finset.erase_subset _ _
        _ = ENNReal.ofReal ((Idx.card : ℝ) * ε_h) := by
            rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        _ = ENNReal.ofReal ((2 : ℝ) ^ (-(N : ℝ) - 2) * Real.sqrt δ) := by
            congr 1; dsimp only [ε_h]; field_simp [ne_of_gt hMtot_pos]
    have hBbad_le : volume B_bad ≤ ENNReal.ofReal (δ / 16) := by
      have hg_meas : AEStronglyMeasurable ((E_set p_idx).indicator g_err) volume :=
        (Finset.aestronglyMeasurable_fun_sum (Idx.erase p_idx) fun q_idx _ =>
          aestronglyMeasurable_const.mul
            (hh_L2.aestronglyMeasurable.comp_measurePreserving
              (measurePreserving_sub_right volume (center q_idx)))).indicator (hEset_meas p_idx)
      have hmarkov := mul_meas_ge_le_lintegral₀ (hg_meas.eNorm.pow_const (2 : ℝ))
        (ENNReal.ofReal (((2 : ℝ) ^ (-(p_idx.1 : ℝ))) ^ 2))
      have hsub_B : B_bad ⊆
          {x : Space d | ENNReal.ofReal (((2 : ℝ) ^ (-(p_idx.1 : ℝ))) ^ 2) ≤
            ‖((E_set p_idx).indicator g_err) x‖ₑ ^ (2 : ℝ)} := by
        intro x hx
        rw [Set.mem_ofPred_eq, Set.indicator_of_mem hx.1, ← ofReal_norm_eq_eNorm_aux,
          ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [Real.rpow_two]
        exact pow_le_pow_left₀ (by positivity) (le_of_lt hx.2) 2
      have hlint_le : ∫⁻ x : Space d, ‖((E_set p_idx).indicator g_err) x‖ₑ ^ (2 : ℝ) ≤
          ENNReal.ofReal (((2 : ℝ) ^ (-(N : ℝ) - 2) * Real.sqrt δ) ^ 2) := by
        have h1 := ENNReal.rpow_le_rpow hL2_gerr (by norm_num : (0 : ℝ) ≤ 2)
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hg_meas] at h1
        simp only [ENNReal.toReal_ofNat] at h1
        rw [← ENNReal.rpow_mul, one_div_mul_cancel (by norm_num), ENNReal.rpow_one] at h1
        rwa [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), Real.rpow_two] at h1
      have hmul : ENNReal.ofReal (((2 : ℝ) ^ (-(p_idx.1 : ℝ))) ^ 2) * volume B_bad ≤
          ENNReal.ofReal (((2 : ℝ) ^ (-(N : ℝ) - 2) * Real.sqrt δ) ^ 2) := by
        refine le_trans ?_ (le_trans hmarkov hlint_le)
        gcongr
      have hp1_le_N : (p_idx.1 : ℝ) ≤ (N : ℝ) := by
        rw [hIdx_eq] at hp_idx
        rcases Finset.mem_biUnion.mp hp_idx with ⟨j, hj, hp_im⟩
        rcases Finset.mem_image.mp hp_im with ⟨_, _, hEq⟩
        have hjN := (Finset.mem_Icc.mp hj).2
        have h1 : p_idx.1 = j := (Prod.mk.inj hEq).1.symm
        rw [h1]
        exact_mod_cast hjN
      have hratio_sq : ((2 : ℝ) ^ (-(N : ℝ) - 2) * Real.sqrt δ) ^ 2 ≤
          ((2 : ℝ) ^ (-(p_idx.1 : ℝ))) ^ 2 * (δ / 16) := by
        rw [mul_pow, Real.sq_sqrt (le_of_lt hδ_pos)]
        have hpow_le : ((2 : ℝ) ^ (-(N : ℝ) - 2)) ^ 2 ≤ ((2 : ℝ) ^ (-(p_idx.1 : ℝ))) ^ 2 * (1 / 16) := by
          have h1 : ((2 : ℝ) ^ (-(N : ℝ) - 2)) ^ 2 = (2 : ℝ) ^ (-2 * (N : ℝ) - 4) := by
            rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num)]; congr 1; ring
          have h2 : ((2 : ℝ) ^ (-(p_idx.1 : ℝ))) ^ 2 * (1 / 16) = (2 : ℝ) ^ (-2 * (p_idx.1 : ℝ) - 4) := by
            rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num),
              show (1 / 16 : ℝ) = (2 : ℝ) ^ (-4 : ℝ) by norm_num, ← Real.rpow_add (by norm_num)]
            congr 1; ring
          rw [h1, h2]
          exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        nlinarith
      have hpos_a : 0 < ((2 : ℝ) ^ (-(p_idx.1 : ℝ))) ^ 2 := by positivity
      have hmul2 : ENNReal.ofReal (((2 : ℝ) ^ (-(p_idx.1 : ℝ))) ^ 2) * volume B_bad ≤
          ENNReal.ofReal (((2 : ℝ) ^ (-(p_idx.1 : ℝ))) ^ 2) * ENNReal.ofReal (δ / 16) := by
        rw [← ENNReal.ofReal_mul (le_of_lt hpos_a)]
        exact le_trans hmul (ENNReal.ofReal_le_ofReal hratio_sq)
      exact (ENNReal.mul_le_mul_iff_right (by simp) ENNReal.ofReal_ne_top).mp hmul2
    have hsub_good : E_set p_idx \ B_bad ⊆
        E_set p_idx ∩ {x : Space d | (2 : ℝ) ^ (-(p_idx.1 : ℝ)) ≤ ‖radialMultiplierOp m₀ f_N x‖} := by
      intro x hx
      refine ⟨hx.1, ?_⟩
      rw [Set.mem_ofPred_eq, hTm_fN x, ← Finset.add_sum_erase _ _ hp_idx]
      have hnotB : ¬ ((2 : ℝ) ^ (-(p_idx.1 : ℝ)) < ‖g_err x‖) := fun hlt => hx.2 ⟨hx.1, hlt⟩
      have hg_le : ‖g_err x‖ ≤ (2 : ℝ) ^ (-(p_idx.1 : ℝ)) := le_of_not_gt hnotB
      have hh_gt : (2 : ℝ) < ‖h (x - center p_idx)‖ := hx.1.1
      have hmain_gt : 2 * (2 : ℝ) ^ (-(p_idx.1 : ℝ)) <
          ‖(((2 : ℝ) ^ (-(p_idx.1 : ℝ)) : ℝ) : ℂ) * h (x - center p_idx)‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        have : 0 < (2 : ℝ) ^ (-(p_idx.1 : ℝ)) := by positivity
        nlinarith
      have hrev := norm_sub_norm_le
        ((((2 : ℝ) ^ (-(p_idx.1 : ℝ)) : ℝ) : ℂ) * h (x - center p_idx)) (-g_err x)
      rw [sub_neg_eq_add, norm_neg] at hrev
      change (2 : ℝ) ^ (-(p_idx.1 : ℝ)) ≤
        ‖(((2 : ℝ) ^ (-(p_idx.1 : ℝ)) : ℝ) : ℂ) * h (x - center p_idx) + g_err x‖
      linarith
    have hvol_diff : ENNReal.ofReal ((7 / 16 : ℝ) * δ) ≤ volume (E_set p_idx \ B_bad) := by
      have hadd : volume (E_set p_idx) ≤ volume (E_set p_idx \ B_bad) + volume B_bad := by
        calc
          volume (E_set p_idx) ≤ volume ((E_set p_idx \ B_bad) ∪ B_bad) :=
            measure_mono (fun x hx => by by_cases hB : x ∈ B_bad <;> simp [hx, hB])
          _ ≤ volume (E_set p_idx \ B_bad) + volume B_bad := measure_union_le _ _
      have hE_ge' : ENNReal.ofReal (δ / 2) ≤ volume (E_set p_idx \ B_bad) + ENNReal.ofReal (δ / 16) := by
        refine le_trans (by rw [hEset_vol]; exact hEcore_ge) (le_trans hadd ?_)
        gcongr
      have hsplit : ENNReal.ofReal (δ / 2) = ENNReal.ofReal ((7 / 16 : ℝ) * δ) + ENNReal.ofReal (δ / 16) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
      rw [hsplit] at hE_ge'
      exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp hE_ge'
    exact le_trans hvol_diff (measure_mono hsub_good)
  unfold eLorentzNorm
  rw [ite_eq_right (by push Not; exact ⟨by linarith, hq0.ne'⟩), ite_eq_right hq_ne_top]
  let I_int : ℕ → Set ℝ := fun j => Ico ((2 : ℝ) ^ (-(j : ℝ) - 1)) ((2 : ℝ) ^ (-(j : ℝ)))
  have hI_meas : ∀ j, MeasurableSet (I_int j) := fun _ => measurableSet_Ico
  have hI_sub : ∀ j ∈ Finset.Icc 1 N, I_int j ⊆ Ioi (0 : ℝ) := by
    intro j _ t ht
    exact lt_of_lt_of_le (by positivity) ht.1
  have hI_disj : Set.PairwiseDisjoint (Finset.Icc 1 N : Set ℕ) I_int := by
    intro j₁ _ j₂ _ hne12
    rw [Function.onFun, Set.disjoint_left]
    intro t ht1 ht2
    rcases lt_or_gt_of_ne hne12 with hlt | hgt
    · have hj : (j₁ : ℝ) + 1 ≤ (j₂ : ℝ) := by exact_mod_cast hlt
      have hpow : (2 : ℝ) ^ (-(j₂ : ℝ)) ≤ (2 : ℝ) ^ (-(j₁ : ℝ) - 1) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      linarith [ht1.1, ht2.2]
    · have hj : (j₂ : ℝ) + 1 ≤ (j₁ : ℝ) := by exact_mod_cast hgt
      have hpow : (2 : ℝ) ^ (-(j₁ : ℝ)) ≤ (2 : ℝ) ^ (-(j₂ : ℝ) - 1) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      linarith [ht2.1, ht1.2]
  have hpiece : ∀ j ∈ Finset.Icc 1 N,
      ENNReal.ofReal (c₀ ^ q.toReal / 2) ≤
        ∫⁻ t in I_int j,
          (ENNReal.ofReal t *
            (volume {x : Space d | t < ‖radialMultiplierOp m₀ f_N x‖}) ^ (1 / p)) ^ q.toReal *
            (ENNReal.ofReal t)⁻¹ := by
    intro j hj
    have hmeas_level : ∀ t ∈ I_int j,
        ENNReal.ofReal ((7 / 32 : ℝ) * δ * (2 : ℝ) ^ ((j : ℝ) * p)) ≤
          volume {x : Space d | t < ‖radialMultiplierOp m₀ f_N x‖} := by
      intro t ht
      let S_j : Finset (ℕ × ℕ) := (Finset.range (M_j j)).image (fun k => (j, k))
      have hSj_sub : S_j ⊆ Idx := by
        intro p_idx hp_idx
        rw [hIdx_eq]
        exact Finset.mem_biUnion.mpr ⟨j, hj, hp_idx⟩
      have hsub_t : (⋃ p_idx ∈ (S_j : Set (ℕ × ℕ)),
          (E_set p_idx ∩ {x : Space d | (2 : ℝ) ^ (-(p_idx.1 : ℝ)) ≤ ‖radialMultiplierOp m₀ f_N x‖})) ⊆
          {x : Space d | t < ‖radialMultiplierOp m₀ f_N x‖} := by
        intro x hx
        rcases Set.mem_iUnion₂.mp hx with ⟨p_idx, hp_idx, _, hge⟩
        rcases Finset.mem_image.mp hp_idx with ⟨k, _, rfl⟩
        exact lt_of_lt_of_le ht.2 hge
      have hdisj_G : Set.PairwiseDisjoint (S_j : Set (ℕ × ℕ)) (fun p_idx =>
          E_set p_idx ∩ {x : Space d | (2 : ℝ) ^ (-(p_idx.1 : ℝ)) ≤ ‖radialMultiplierOp m₀ f_N x‖}) := by
        intro a ha b hb hab
        exact (hEset_disj (hSj_sub ha) (hSj_sub hb) hab).mono Set.inter_subset_left Set.inter_subset_left
      have hmeas_G : ∀ p_idx ∈ S_j,
          MeasurableSet (E_set p_idx ∩ {x : Space d | (2 : ℝ) ^ (-(p_idx.1 : ℝ)) ≤ ‖radialMultiplierOp m₀ f_N x‖}) :=
        fun p_idx _ => (hEset_meas p_idx).inter (measurableSet_le measurable_const
          (radialMultiplierOp_continuous m₀ hm_meas M_m hm_bdd f_N).norm.measurable)
      have hvol_biUnion : volume (⋃ p_idx ∈ (S_j : Set (ℕ × ℕ)),
          (E_set p_idx ∩ {x : Space d | (2 : ℝ) ^ (-(p_idx.1 : ℝ)) ≤ ‖radialMultiplierOp m₀ f_N x‖})) =
          ∑ p_idx ∈ S_j, volume (E_set p_idx ∩ {x : Space d | (2 : ℝ) ^ (-(p_idx.1 : ℝ)) ≤ ‖radialMultiplierOp m₀ f_N x‖}) :=
        measure_biUnion_finset hdisj_G hmeas_G
      have hcard_Sj : S_j.card = M_j j := by
        rw [Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).2), Finset.card_range]
      calc
        ENNReal.ofReal ((7 / 32 : ℝ) * δ * (2 : ℝ) ^ ((j : ℝ) * p))
          ≤ ENNReal.ofReal ((M_j j : ℝ) * ((7 / 16 : ℝ) * δ)) := by
            refine ENNReal.ofReal_le_ofReal ?_
            have := hMj_ge j hj
            nlinarith
        _ = (S_j.card : ENNReal) * ENNReal.ofReal ((7 / 16 : ℝ) * δ) := by
            rw [hcard_Sj, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        _ = ∑ _p_idx ∈ S_j, ENNReal.ofReal ((7 / 16 : ℝ) * δ) := by simp
        _ ≤ ∑ p_idx ∈ S_j, volume (E_set p_idx ∩
              {x : Space d | (2 : ℝ) ^ (-(p_idx.1 : ℝ)) ≤ ‖radialMultiplierOp m₀ f_N x‖}) :=
            Finset.sum_le_sum fun p_idx hp_idx => hgood_meas p_idx (hSj_sub hp_idx)
        _ = volume (⋃ p_idx ∈ (S_j : Set (ℕ × ℕ)),
              (E_set p_idx ∩ {x : Space d | (2 : ℝ) ^ (-(p_idx.1 : ℝ)) ≤ ‖radialMultiplierOp m₀ f_N x‖})) :=
            hvol_biUnion.symm
        _ ≤ volume {x : Space d | t < ‖radialMultiplierOp m₀ f_N x‖} := measure_mono hsub_t
    have hpt_int : ∀ t ∈ I_int j,
        ENNReal.ofReal (c₀ ^ q.toReal) * (ENNReal.ofReal ((2 : ℝ) ^ (-(j : ℝ))))⁻¹ ≤
        (ENNReal.ofReal t *
          (volume {x : Space d | t < ‖radialMultiplierOp m₀ f_N x‖}) ^ (1 / p)) ^ q.toReal *
          (ENNReal.ofReal t)⁻¹ := by
      intro t ht
      have hfac1 : ENNReal.ofReal c₀ ≤
          ENNReal.ofReal t * (volume {x : Space d | t < ‖radialMultiplierOp m₀ f_N x‖}) ^ (1 / p) := by
        have h2m : (2 : ℝ) ^ (-(j : ℝ) - 1) = (1 / 2 : ℝ) * (2 : ℝ) ^ (-(j : ℝ)) := by
          rw [show -(j : ℝ) - 1 = (-1 : ℝ) + -(j : ℝ) by ring, Real.rpow_add (by norm_num)]
          norm_num
        have hc₀_eq : c₀ = (2 : ℝ) ^ (-(j : ℝ) - 1) * ((7 / 32 : ℝ) * δ * (2 : ℝ) ^ ((j : ℝ) * p)) ^ (1 / p) := by
          rw [Real.mul_rpow (by positivity) (by positivity),
            ← Real.rpow_mul (by norm_num), mul_assoc, mul_one_div_cancel (by linarith), mul_one, h2m]
          have hcancel : (2 : ℝ) ^ (-(j : ℝ)) * (2 : ℝ) ^ (j : ℝ) = 1 := by
            rw [← Real.rpow_add (by norm_num), neg_add_cancel, Real.rpow_zero]
          dsimp only [c₀]
          calc
            (1 / 2 : ℝ) * ((7 / 32 : ℝ) * δ) ^ (1 / p)
              = (1 / 2 : ℝ) * ((2 : ℝ) ^ (-(j : ℝ)) * (2 : ℝ) ^ (j : ℝ)) * ((7 / 32 : ℝ) * δ) ^ (1 / p) := by
                rw [hcancel, mul_one]
            _ = (1 / 2 : ℝ) * (2 : ℝ) ^ (-(j : ℝ)) * (((7 / 32 : ℝ) * δ) ^ (1 / p) * (2 : ℝ) ^ (j : ℝ)) := by ring
        rw [hc₀_eq, ENNReal.ofReal_mul (by positivity)]
        refine mul_le_mul' (ENNReal.ofReal_le_ofReal ht.1) ?_
        rw [← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]
        exact ENNReal.rpow_le_rpow (hmeas_level t ht) (by positivity)
      have hfac2 : (ENNReal.ofReal ((2 : ℝ) ^ (-(j : ℝ))))⁻¹ ≤ (ENNReal.ofReal t)⁻¹ :=
        ENNReal.inv_le_inv.mpr (ENNReal.ofReal_le_ofReal (le_of_lt ht.2))
      have hpow_c0 : ENNReal.ofReal (c₀ ^ q.toReal) = (ENNReal.ofReal c₀) ^ q.toReal :=
        (ENNReal.ofReal_rpow_of_nonneg (le_of_lt hc₀_pos) (le_of_lt hq_pos)).symm
      rw [hpow_c0]
      gcongr
    calc
      ENNReal.ofReal (c₀ ^ q.toReal / 2)
        = (ENNReal.ofReal (c₀ ^ q.toReal) * (ENNReal.ofReal ((2 : ℝ) ^ (-(j : ℝ))))⁻¹) *
            volume (I_int j) := by
          rw [Real.volume_Ico]
          have h2m : (2 : ℝ) ^ (-(j : ℝ) - 1) = (1 / 2 : ℝ) * (2 : ℝ) ^ (-(j : ℝ)) := by
            rw [show -(j : ℝ) - 1 = (-1 : ℝ) + -(j : ℝ) by ring, Real.rpow_add (by norm_num)]
            norm_num
          have hlen : (2 : ℝ) ^ (-(j : ℝ)) - (2 : ℝ) ^ (-(j : ℝ) - 1) = (1 / 2 : ℝ) * (2 : ℝ) ^ (-(j : ℝ)) := by
            linarith
          have h2pos : (0 : ℝ) < (2 : ℝ) ^ (-(j : ℝ)) := by positivity
          have hcancel : (ENNReal.ofReal ((2 : ℝ) ^ (-(j : ℝ))))⁻¹ *
              (ENNReal.ofReal (1 / 2 : ℝ) * ENNReal.ofReal ((2 : ℝ) ^ (-(j : ℝ)))) =
              ENNReal.ofReal (1 / 2 : ℝ) := by
            rw [mul_left_comm, ENNReal.inv_mul_cancel (by simp) ENNReal.ofReal_ne_top, mul_one]
          rw [hlen, ENNReal.ofReal_mul (by norm_num), mul_assoc, hcancel,
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
      _ = ∫⁻ _t in I_int j,
            ENNReal.ofReal (c₀ ^ q.toReal) * (ENNReal.ofReal ((2 : ℝ) ^ (-(j : ℝ))))⁻¹ := by
          rw [setLIntegral_const]
      _ ≤ ∫⁻ t in I_int j,
            (ENNReal.ofReal t *
              (volume {x : Space d | t < ‖radialMultiplierOp m₀ f_N x‖}) ^ (1 / p)) ^ q.toReal *
              (ENNReal.ofReal t)⁻¹ :=
          setLIntegral_mono' (hI_meas j) hpt_int
  have hsum_int : ENNReal.ofReal ((N : ℝ) * (c₀ ^ q.toReal / 2)) ≤
      ∫⁻ t in Ioi (0 : ℝ),
        (ENNReal.ofReal t *
          (volume {x : Space d | t < ‖radialMultiplierOp m₀ f_N x‖}) ^ (1 / p)) ^ q.toReal *
          (ENNReal.ofReal t)⁻¹ := by
    have hsub_u : (⋃ j ∈ (Finset.Icc 1 N : Set ℕ), I_int j) ⊆ Ioi (0 : ℝ) :=
      Set.iUnion₂_subset hI_sub
    calc
      ENNReal.ofReal ((N : ℝ) * (c₀ ^ q.toReal / 2))
        = ((Finset.Icc 1 N).card : ENNReal) * ENNReal.ofReal (c₀ ^ q.toReal / 2) := by
          rw [Nat.card_Icc, show N + 1 - 1 = N by omega,
            ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      _ = ∑ _j ∈ Finset.Icc 1 N, ENNReal.ofReal (c₀ ^ q.toReal / 2) := by simp
      _ ≤ ∑ j ∈ Finset.Icc 1 N, ∫⁻ t in I_int j,
            (ENNReal.ofReal t *
              (volume {x : Space d | t < ‖radialMultiplierOp m₀ f_N x‖}) ^ (1 / p)) ^ q.toReal *
              (ENNReal.ofReal t)⁻¹ := Finset.sum_le_sum hpiece
      _ = ∫⁻ t in ⋃ j ∈ (Finset.Icc 1 N : Set ℕ), I_int j,
            (ENNReal.ofReal t *
              (volume {x : Space d | t < ‖radialMultiplierOp m₀ f_N x‖}) ^ (1 / p)) ^ q.toReal *
              (ENNReal.ofReal t)⁻¹ :=
          (lintegral_biUnion_finset hI_disj (fun j _ => hI_meas j) _).symm
      _ ≤ ∫⁻ t in Ioi (0 : ℝ),
            (ENNReal.ofReal t *
              (volume {x : Space d | t < ‖radialMultiplierOp m₀ f_N x‖}) ^ (1 / p)) ^ q.toReal *
              (ENNReal.ofReal t)⁻¹ :=
          lintegral_mono_set hsub_u
  calc
    ENNReal.ofReal (c₁ * (N : ℝ) ^ (1 / q.toReal))
      = (ENNReal.ofReal ((N : ℝ) * (c₀ ^ q.toReal / 2))) ^ (1 / q.toReal) := by
        have hrhs_eq : ((N : ℝ) * (c₀ ^ q.toReal / 2)) ^ (1 / q.toReal) = c₁ * (N : ℝ) ^ (1 / q.toReal) := by
          have h1 : (c₀ ^ q.toReal / 2) ^ (1 / q.toReal) = c₁ := by
            rw [div_eq_mul_inv, Real.mul_rpow (Real.rpow_nonneg (le_of_lt hc₀_pos) _) (by positivity),
              ← Real.rpow_mul (le_of_lt hc₀_pos), mul_one_div_cancel (ne_of_gt hq_pos),
              Real.rpow_one, ← one_div]
          rw [Real.mul_rpow (Nat.cast_nonneg N) (by positivity), h1, mul_comm]
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity), hrhs_eq]
    _ ≤ (∫⁻ t in Ioi (0 : ℝ),
          (ENNReal.ofReal t *
            (volume {x : Space d | t < ‖radialMultiplierOp m₀ f_N x‖}) ^ (1 / p)) ^ q.toReal *
            (ENNReal.ofReal t)⁻¹) ^ (1 / q.toReal) :=
        ENNReal.rpow_le_rpow hsum_int (by positivity)

/-- **Theorem 1.4(i) triviality branch (`0 < q < p`)**: Every bounded measurable radial
Fourier multiplier mapping `L^p(ℝ^d)` boundedly into `L^{p,q}(ℝ^d)` with `0 < q < p`
vanishes almost everywhere. -/
theorem thm_1_4_i_trivial_part
    (d : ℕ) (hd : 3 ≤ d)
    (p : ℝ) (hp1 : 1 < p) (_hpc : p < pCrit d)
    (q : ℝ≥0∞) (hq0 : 0 < q) (hqp : q < ENNReal.ofReal p)
    (m₀ : ℝ → ℂ) (hm_meas : Measurable m₀) (hm_bdd : ∃ M : ℝ, ∀ r : ℝ, ‖m₀ r‖ ≤ M)
    (hfin : radialMultiplierOpNorm d m₀ p q < ⊤) :
    (fun ξ : Space d => m₀ ‖ξ‖) =ᵐ[volume] 0 := by
  by_contra hne
  obtain ⟨M_m, hm_bdd⟩ := hm_bdd
  obtain ⟨f, hh_L2, hE_pos, hE_lt⟩ := exists_nonzero_multiplier_image m₀ hm_meas M_m hm_bdd hne
  let E : Set (Space d) := {x : Space d | (2 : ℝ) < ‖radialMultiplierOp m₀ f x‖}
  have hδ_pos : 0 < (volume E).toReal := ENNReal.toReal_pos hE_pos.ne' hE_lt.ne
  let δ : ℝ := (volume E).toReal
  have hp0 : ENNReal.ofReal p ≠ 0 := by simp [show 0 < p by linarith]
  have hf_Lp : MemLp (fun x => f x) (ENNReal.ofReal p) volume :=
    f.memLp (ENNReal.ofReal p) hp0 volume
  have hf_norm_lt : eLpNorm (fun x => f x) (ENNReal.ofReal p) volume < ⊤ := hf_Lp.eLpNorm_lt_top
  have hq_ne_top : q ≠ ⊤ := ne_of_lt (lt_trans hqp ENNReal.ofReal_lt_top)
  have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq0.ne' hq_ne_top
  have hq_lt_p : q.toReal < p := by
    have h1 := (ENNReal.toReal_lt_toReal hq_ne_top ENNReal.ofReal_ne_top).mpr hqp
    rwa [ENNReal.toReal_ofReal (by linarith)] at h1
  have hexp_pos : 0 < 1 / q.toReal - 1 / p := by
    rw [sub_pos]
    exact one_div_lt_one_div_of_lt hq_pos hq_lt_p
  let C_op : ℝ := (radialMultiplierOpNorm d m₀ p q).toReal
  have hCop_nn : 0 ≤ C_op := ENNReal.toReal_nonneg
  let c₀ : ℝ := (1 / 2 : ℝ) * ((7 / 32 : ℝ) * δ) ^ (1 / p)
  have hc₀_pos : 0 < c₀ := by positivity
  let c₁ : ℝ := c₀ * (1 / 2 : ℝ) ^ (1 / q.toReal)
  have hc₁_pos : 0 < c₁ := by positivity
  let ratio : ℝ := (C_op * 2 * (eLpNorm (fun x => f x) (ENNReal.ofReal p) volume).toReal + 1) / c₁
  have hratio_pos : 0 < ratio := by positivity
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (ratio ^ (1 / (1 / q.toReal - 1 / p)))
  let N : ℕ := max N₀ 1
  have hN1 : 1 ≤ N := le_max_right N₀ 1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN_contra :
      C_op * (2 * (N : ℝ) ^ (1 / p) * (eLpNorm (fun x => f x) (ENNReal.ofReal p) volume).toReal) <
      c₁ * (N : ℝ) ^ (1 / q.toReal) := by
    have hN_gt : ratio ^ (1 / (1 / q.toReal - 1 / p)) < (N : ℝ) :=
      lt_of_lt_of_le hN₀ (by exact_mod_cast le_max_left N₀ 1)
    have hpow := Real.rpow_lt_rpow (Real.rpow_nonneg (le_of_lt hratio_pos) _) hN_gt hexp_pos
    rw [← Real.rpow_mul (le_of_lt hratio_pos), one_div_mul_cancel (ne_of_gt hexp_pos),
      Real.rpow_one] at hpow
    have hNpow : (N : ℝ) ^ (1 / q.toReal - 1 / p) =
        (N : ℝ) ^ (1 / q.toReal) / (N : ℝ) ^ (1 / p) := Real.rpow_sub hN_pos _ _
    rw [hNpow, lt_div_iff₀ (Real.rpow_pos_of_pos hN_pos _)] at hpow
    have hmul : C_op * 2 * (eLpNorm (fun x => f x) (ENNReal.ofReal p) volume).toReal + 1 =
        ratio * c₁ := by dsimp only [ratio]; field_simp [ne_of_gt hc₁_pos]
    have hN1p : (1 : ℝ) ≤ (N : ℝ) ^ (1 / p) :=
      Real.one_le_rpow (by exact_mod_cast hN1) (by positivity)
    have hstep1 : (C_op * 2 * (eLpNorm (fun x => f x) (ENNReal.ofReal p) volume).toReal) *
        (N : ℝ) ^ (1 / p) < (ratio * c₁) * (N : ℝ) ^ (1 / p) := by
      rw [← hmul]
      nlinarith
    have hstep2 : (ratio * c₁) * (N : ℝ) ^ (1 / p) < c₁ * (N : ℝ) ^ (1 / q.toReal) := by
      have := mul_lt_mul_of_pos_left hpow hc₁_pos
      linarith
    linarith
  let M_j : ℕ → ℕ := fun j => Nat.floor ((2 : ℝ) ^ ((j : ℝ) * p))
  have hMj_ge : ∀ j ∈ Finset.Icc 1 N, (1 / 2 : ℝ) * (2 : ℝ) ^ ((j : ℝ) * p) ≤ (M_j j : ℝ) := by
    intro j hj
    have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hj).1
    have hpow2 : (2 : ℝ) ≤ (2 : ℝ) ^ ((j : ℝ) * p) := by
      calc
        (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
        _ ≤ (2 : ℝ) ^ ((j : ℝ) * p) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
    have hfl := Nat.sub_one_lt_floor ((2 : ℝ) ^ ((j : ℝ) * p))
    dsimp only [M_j]
    linarith
  have hMj_le : ∀ j : ℕ, (M_j j : ℝ) ≤ (2 : ℝ) ^ ((j : ℝ) * p) := fun j =>
    Nat.floor_le (Real.rpow_nonneg (by norm_num) _)
  let Idx : Finset (ℕ × ℕ) :=
    (Finset.Icc 1 N).biUnion (fun j => (Finset.range (M_j j)).image (fun k => (j, k)))
  have hIdx_pos : 1 ≤ Idx.card := by
    have h1mem : (1 : ℕ) ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨le_rfl, hN1⟩
    have hM1 : 1 ≤ M_j 1 := by
      have := hMj_ge 1 h1mem
      have h2p : (2 : ℝ) ≤ (2 : ℝ) ^ ((1 : ℝ) * p) := by
        rw [one_mul]
        calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
          _ ≤ (2 : ℝ) ^ p := Real.rpow_le_rpow_of_exponent_le (by norm_num) (le_of_lt hp1)
      have hM1R : (1 : ℝ) ≤ (M_j 1 : ℝ) := by linarith
      exact_mod_cast hM1R
    have hmem : (1, 0) ∈ Idx := Finset.mem_biUnion.mpr ⟨1, h1mem,
      Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩⟩
    exact Finset.card_pos.mpr ⟨(1, 0), hmem⟩
  have hMtot_pos : (0 : ℝ) < (Idx.card : ℝ) := by exact_mod_cast (by omega : 0 < Idx.card)
  have hexR₁ : ∃ R₁ : ℝ, 1 ≤ R₁ ∧
      ENNReal.ofReal (δ / 2) ≤ volume (E ∩ Metric.ball (0 : Space d) R₁) := by
    have hmono : Tendsto (fun n : ℕ => volume (E ∩ Metric.ball (0 : Space d) (n : ℝ)))
        atTop (nhds (volume (⋃ n : ℕ, E ∩ Metric.ball (0 : Space d) (n : ℝ)))) :=
      MeasureTheory.tendsto_measure_iUnion_atTop (fun a b hab =>
        Set.inter_subset_inter_right E (Metric.ball_subset_ball (by exact_mod_cast hab)))
    have hunion : (⋃ n : ℕ, E ∩ Metric.ball (0 : Space d) (n : ℝ)) = E := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_inter_iff, Metric.mem_ball, dist_zero_right]
      constructor
      · rintro ⟨_, hx, _⟩; exact hx
      · intro hx
        obtain ⟨n, hn⟩ := exists_nat_gt ‖x‖
        exact ⟨n, hx, hn⟩
    rw [hunion] at hmono
    have hlt_E : ENNReal.ofReal (δ / 2) < volume E := by
      rw [← ENNReal.ofReal_toReal hE_lt.ne]
      exact (ENNReal.ofReal_lt_ofReal_iff hδ_pos).mpr (by dsimp only [δ]; linarith)
    obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.mp (hmono.eventually (isOpen_Ioi.mem_nhds hlt_E))
    refine ⟨(max n₀ 1 : ℕ), by exact_mod_cast le_max_right n₀ 1, ?_⟩
    exact le_of_lt (hn₀ (max n₀ 1) (le_max_left n₀ 1))
  obtain ⟨R₁, hR₁_1, hE_ball⟩ := hexR₁
  obtain ⟨R₂, hR₂_1, hh_tail⟩ := exists_ball_tail_eLpNorm_lt (r := 2) (by norm_num)
    (by simpa using hh_L2) ((2 : ℝ) ^ (-(N : ℝ) - 2) * Real.sqrt δ / (Idx.card : ℝ)) (by positivity)
  have hf_norm_pos : 0 < eLpNorm (fun x => f x) (ENNReal.ofReal p) volume := by
    by_contra h0
    rw [not_lt, nonpos_iff_eq_zero] at h0
    have hf0 : (fun x => f x) =ᵐ[volume] 0 :=
      (eLpNorm_eq_zero_iff hp0).mp h0
    have hft0 : ∀ ξ : Space d, fourierTransform (fun x => f x) ξ = 0 := fun ξ => by
      simp only [fourierTransform]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hf0] with x hx; simp [hx]
    have hh0 : ∀ x : Space d, radialMultiplierOp m₀ f x = 0 := fun x => by
      simp [radialMultiplierOp, invFourierTransform, hft0]
    have hE_emp : {x : Space d | (2 : ℝ) < ‖radialMultiplierOp m₀ f x‖} = ∅ := by
      ext x; simp [hh0 x]
    rw [hE_emp, measure_empty] at hE_pos
    exact lt_irrefl 0 hE_pos
  have hnf_pos : 0 < (eLpNorm (fun x => f x) (ENNReal.ofReal p) volume).toReal :=
    ENNReal.toReal_pos hf_norm_pos.ne' hf_norm_lt.ne
  obtain ⟨R₃, hR₃_1, hf_tail⟩ := exists_ball_tail_eLpNorm_lt (r := p) (le_of_lt hp1)
    hf_Lp ((eLpNorm (fun x => f x) (ENNReal.ofReal p) volume).toReal / (Idx.card : ℝ)) (by positivity)
  let R : ℝ := max (max R₁ R₂) R₃
  have hR_ge1 : R₁ ≤ R := le_trans (le_max_left _ _) (le_max_left _ _)
  have hR_ge2 : R₂ ≤ R := le_trans (le_max_right _ _) (le_max_left _ _)
  have hR_ge3 : R₃ ≤ R := le_max_right _ _
  have hR_pos : 0 < R := by linarith
  have hd0 : 0 < d := by omega
  let e₀ : Space d := EuclideanSpace.single ⟨0, hd0⟩ (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [e₀]
  let enumEquiv : Idx ≃ Fin Idx.card := Idx.equivFin
  let center : ℕ × ℕ → Space d := fun p_idx =>
    if hp : p_idx ∈ Idx then ((5 * R * ((enumEquiv ⟨p_idx, hp⟩).val : ℝ)) • e₀) else 0
  have hcenter_sep : ∀ p₁ ∈ Idx, ∀ p₂ ∈ Idx, p₁ ≠ p₂ → 5 * R ≤ ‖center p₁ - center p₂‖ := by
    intro p₁ hp₁ p₂ hp₂ hne_p
    simp only [center, dite_eq_left hp₁, dite_eq_left hp₂]
    rw [← sub_smul, norm_smul, he₀_norm, mul_one, Real.norm_eq_abs]
    have hval_ne : (enumEquiv ⟨p₁, hp₁⟩).val ≠ (enumEquiv ⟨p₂, hp₂⟩).val := by
      intro heq
      exact hne_p (congrArg Subtype.val (enumEquiv.injective (Fin.ext heq)))
    have hge1 : (1 : ℝ) ≤ |((enumEquiv ⟨p₁, hp₁⟩).val : ℝ) - ((enumEquiv ⟨p₂, hp₂⟩).val : ℝ)| := by
      rcases lt_or_gt_of_ne hval_ne with hlt | hgt
      · have : ((enumEquiv ⟨p₁, hp₁⟩).val : ℝ) + 1 ≤ ((enumEquiv ⟨p₂, hp₂⟩).val : ℝ) := by
          exact_mod_cast hlt
        rw [abs_of_neg (by linarith)]; linarith
      · have : ((enumEquiv ⟨p₂, hp₂⟩).val : ℝ) + 1 ≤ ((enumEquiv ⟨p₁, hp₁⟩).val : ℝ) := by
          exact_mod_cast hgt
        rw [abs_of_pos (by linarith)]; linarith
    have hfac : 5 * R * ((enumEquiv ⟨p₁, hp₁⟩).val : ℝ) - 5 * R * ((enumEquiv ⟨p₂, hp₂⟩).val : ℝ) =
        (5 * R) * (((enumEquiv ⟨p₁, hp₁⟩).val : ℝ) - ((enumEquiv ⟨p₂, hp₂⟩).val : ℝ)) := by ring
    rw [hfac, abs_mul, abs_of_pos (by positivity)]
    nlinarith
  let f_N : 𝓢(Space d, ℂ) :=
    ∑ p_idx ∈ Idx, (((2 : ℝ) ^ (-(p_idx.1 : ℝ)) : ℝ) : ℂ) • SchwartzMap.compSubConstCLM ℂ (center p_idx) f
  have hfN_Lp_le : eLpNorm (fun x => f_N x) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal (2 * (N : ℝ) ^ (1 / p) *
        (eLpNorm (fun x => f x) (ENNReal.ofReal p) volume).toReal) :=
    fN_eLpNorm_upper hp1 hR_pos hR_ge3 N hN1 M_j hMj_le Idx rfl hIdx_pos
      center hcenter_sep f hf_tail
  have hEcore_ge : ENNReal.ofReal (δ / 2) ≤ volume (E ∩ Metric.ball (0 : Space d) R) :=
    le_trans hE_ball (measure_mono (Set.inter_subset_inter_right E (Metric.ball_subset_ball hR_ge1)))
  have hLor_ge : ENNReal.ofReal (c₁ * (N : ℝ) ^ (1 / q.toReal)) ≤
      eLorentzNorm (radialMultiplierOp m₀ f_N) p q volume :=
    fN_eLorentzNorm_lower hm_meas M_m hm_bdd hp1 hδ_pos hR_pos hR_ge2 hq0 hq_ne_top
      N hN1 M_j hMj_ge Idx rfl hIdx_pos center hcenter_sep f hh_L2 hEcore_ge (by simpa using hh_tail)
  have hfN_pos : 0 < eLpNorm (fun x => f_N x) (ENNReal.ofReal p) volume := by
    by_contra h0
    rw [not_lt, nonpos_iff_eq_zero] at h0
    have hfN0 : (fun x => f_N x) =ᵐ[volume] 0 :=
      (eLpNorm_eq_zero_iff hp0).mp h0
    have hft0 : ∀ ξ : Space d, fourierTransform (fun x => f_N x) ξ = 0 := fun ξ => by
      simp only [fourierTransform]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hfN0] with x hx; simp [hx]
    have hTm0 : radialMultiplierOp m₀ f_N = 0 := by
      ext x; simp [radialMultiplierOp, invFourierTransform, hft0]
    have hLor0 : eLorentzNorm (radialMultiplierOp m₀ f_N) p q volume = 0 := by
      rw [hTm0]
      unfold eLorentzNorm
      rw [ite_eq_right (by push Not; exact ⟨by linarith, hq0.ne'⟩), ite_eq_right hq_ne_top]
      have hzero_int : ∀ t ∈ Ioi (0 : ℝ),
          (ENNReal.ofReal t * (volume {x : Space d | t < ‖(0 : Space d → ℂ) x‖}) ^ (1 / p)) ^ q.toReal *
            (ENNReal.ofReal t)⁻¹ = 0 := by
        intro t ht
        have hemp : {x : Space d | t < ‖(0 : Space d → ℂ) x‖} = ∅ := by
          ext x; simp; exact le_of_lt ht
        rw [hemp, measure_empty, ENNReal.zero_rpow_of_pos (by positivity), mul_zero,
          ENNReal.zero_rpow_of_pos hq_pos, zero_mul]
      rw [setLIntegral_congr_fun measurableSet_Ioi hzero_int, lintegral_zero,
        ENNReal.zero_rpow_of_pos (by positivity)]
    rw [hLor0] at hLor_ge
    have hpos_c : (0 : ENNReal) < ENNReal.ofReal (c₁ * (N : ℝ) ^ (1 / q.toReal)) := by
      simp [mul_pos hc₁_pos (Real.rpow_pos_of_pos hN_pos _)]
    exact not_lt_of_ge hLor_ge hpos_c
  have hfN_lt : eLpNorm (fun x => f_N x) (ENNReal.ofReal p) volume < ⊤ :=
    (f_N.memLp (ENNReal.ofReal p) hp0 volume).eLpNorm_lt_top
  have hdiv_le : eLorentzNorm (radialMultiplierOp m₀ f_N) p q volume /
      eLpNorm (fun x => f_N x) (ENNReal.ofReal p) volume ≤ radialMultiplierOpNorm d m₀ p q := by
    unfold radialMultiplierOpNorm
    exact le_iSup_of_le f_N (le_iSup_of_le hfN_pos le_rfl)
  have hLor_le : eLorentzNorm (radialMultiplierOp m₀ f_N) p q volume ≤
      radialMultiplierOpNorm d m₀ p q * eLpNorm (fun x => f_N x) (ENNReal.ofReal p) volume :=
    (ENNReal.div_le_iff_le_mul (Or.inl hfN_pos.ne') (Or.inl hfN_lt.ne)).mp hdiv_le
  have hfinal_enn : ENNReal.ofReal (c₁ * (N : ℝ) ^ (1 / q.toReal)) ≤
      ENNReal.ofReal (C_op * (2 * (N : ℝ) ^ (1 / p) *
        (eLpNorm (fun x => f x) (ENNReal.ofReal p) volume).toReal)) := by
    calc
      ENNReal.ofReal (c₁ * (N : ℝ) ^ (1 / q.toReal))
        ≤ eLorentzNorm (radialMultiplierOp m₀ f_N) p q volume := hLor_ge
      _ ≤ radialMultiplierOpNorm d m₀ p q * eLpNorm (fun x => f_N x) (ENNReal.ofReal p) volume := hLor_le
      _ ≤ ENNReal.ofReal C_op * ENNReal.ofReal (2 * (N : ℝ) ^ (1 / p) *
            (eLpNorm (fun x => f x) (ENNReal.ofReal p) volume).toReal) := by
          rw [ENNReal.ofReal_toReal hfin.ne]
          gcongr
      _ = ENNReal.ofReal (C_op * (2 * (N : ℝ) ^ (1 / p) *
            (eLpNorm (fun x => f x) (ENNReal.ofReal p) volume).toReal)) :=
          (ENNReal.ofReal_mul hCop_nn).symm
  have hfinal_real : c₁ * (N : ℝ) ^ (1 / q.toReal) ≤
      C_op * (2 * (N : ℝ) ^ (1 / p) *
        (eLpNorm (fun x => f x) (ENNReal.ofReal p) volume).toReal) :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hfinal_enn
  linarith

end

end ZeroLossLocalSmoothing.Proofs
