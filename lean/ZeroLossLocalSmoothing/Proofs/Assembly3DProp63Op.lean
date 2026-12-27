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

namespace ZeroLossLocalSmoothing.Proofs.Assembly3DProp63Op

noncomputable section

/-! ### 0. Shared Definitions & 3D Fourier / Plancherel Utilities -/

private lemma ePhase_norm (t : ℝ) : ‖ePhase t‖ = 1 := by
  rw [ePhase]
  have hre : (2 * Real.pi * Complex.I * (t : ℂ)).re = 0 := by simp [Complex.mul_re]
  rw [Complex.norm_exp, hre, Real.exp_zero]

private lemma ePhase_add (a b : ℝ) : ePhase (a + b) = ePhase a * ePhase b := by
  simp only [ePhase, Complex.ofReal_add, mul_add, Complex.exp_add]

private lemma ePhase_zero : ePhase 0 = 1 := by
  simp [ePhase]

private lemma ePhase_conj (t : ℝ) : starRingEnd ℂ (ePhase t) = ePhase (-t) := by
  simp only [ePhase, ← Complex.exp_conj]
  congr 1
  simp [Complex.conj_ofReal, Complex.conj_I, map_ofNat]

private lemma continuous_ePhase : Continuous ePhase := by
  unfold ePhase; fun_prop

def polarDensity (P : Param 3) (h : ℝ → Space 3 → ℂ)
    (p : Metric.sphere (0 : Space 3) 1 × ℝ) : ℂ :=
  ((P.2 : ℝ) : ℂ) * ePhase (-(p.2 * piProj (p.1 : Space 3) P)) * h p.2 (p.1 : Space 3)

def HasAmpBoundJ (J : ℕ) (A C : ℝ) (h : ℝ → Space 3 → ℂ) : Prop :=
  (∀ a b : ℕ, a + b ≤ J → ∀ ρ : ℝ, ∀ u : Space 3, u ∈ unitSphere 3 →
    ‖iteratedDeriv a (fun r => iteratedFDeriv ℝ b (h r) u) ρ‖ ≤ C * A ^ b) ∧
  ContDiff ℝ (∞ : WithTop ℕ∞) (fun p : ℝ × Space 3 => h p.1 p.2)

def S_norm_sq (J_ord : ℕ) (A : ℝ) (h : ℝ → Space 3 → ℂ) : ℝ :=
  ∑ a ∈ Finset.range (J_ord + 1), ∑ b ∈ Finset.range (J_ord + 1 - a),
    A ^ (-(2 * b : ℤ)) *
      ∫ ρ : ℝ, ∫ ω_sph : Metric.sphere (0 : Space 3) 1,
        ‖iteratedDeriv a (fun r => iteratedFDeriv ℝ b (h r) (ω_sph : Space 3)) ρ‖ ^ 2
          ∂(volume : Measure (Space 3)).toSphere

lemma S_norm_sq_nonneg (J_ord : ℕ) (A : ℝ) (hA : 0 ≤ A) (h : ℝ → Space 3 → ℂ) :
    0 ≤ S_norm_sq J_ord A h := by
  refine Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => ?_
  refine mul_nonneg (zpow_nonneg hA _) ?_
  exact integral_nonneg fun ρ => integral_nonneg fun _ => sq_nonneg _

lemma S_norm_sq_mono_A (J_ord : ℕ) {A₁ A₂ : ℝ} (hA₁ : 0 < A₁) (hA₁₂ : A₁ ≤ A₂)
    (h : ℝ → Space 3 → ℂ) :
    S_norm_sq J_ord A₂ h ≤ S_norm_sq J_ord A₁ h := by
  refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
  refine mul_le_mul_of_nonneg_right ?_ (integral_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _)
  rw [zpow_neg, zpow_neg, show (2 * (b : ℤ)) = ((2 * b : ℕ) : ℤ) by push_cast; rfl,
    zpow_natCast, zpow_natCast]
  exact inv_anti₀ (pow_pos hA₁ _) (pow_le_pow_left₀ hA₁.le hA₁₂ _)

lemma S_norm_sq_mono_J {J₁ J₂ : ℕ} (hJ : J₁ ≤ J₂) {A : ℝ} (hA : 0 ≤ A)
    (h : ℝ → Space 3 → ℂ) :
    S_norm_sq J₁ A h ≤ S_norm_sq J₂ A h := by
  unfold S_norm_sq
  have h1 :
      ∑ a ∈ Finset.range (J₁ + 1), ∑ b ∈ Finset.range (J₁ + 1 - a),
        A ^ (-(2 * b : ℤ)) *
          ∫ ρ : ℝ, ∫ ω_sph : Metric.sphere (0 : Space 3) 1,
            ‖iteratedDeriv a (fun r => iteratedFDeriv ℝ b (h r) (ω_sph : Space 3)) ρ‖ ^ 2
              ∂(volume : Measure (Space 3)).toSphere ≤
      ∑ a ∈ Finset.range (J₁ + 1), ∑ b ∈ Finset.range (J₂ + 1 - a),
        A ^ (-(2 * b : ℤ)) *
          ∫ ρ : ℝ, ∫ ω_sph : Metric.sphere (0 : Space 3) 1,
            ‖iteratedDeriv a (fun r => iteratedFDeriv ℝ b (h r) (ω_sph : Space 3)) ρ‖ ^ 2
              ∂(volume : Measure (Space 3)).toSphere :=
    Finset.sum_le_sum fun a _ =>
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
        (fun b _ _ => mul_nonneg (zpow_nonneg hA _)
          (integral_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _))
  refine h1.trans ?_
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
    (fun a _ _ => Finset.sum_nonneg fun b _ =>
      mul_nonneg (zpow_nonneg hA _) (integral_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _))

/-- Pointwise equality between `fourierTransform` and Mathlib's `𝓕` on `Space 3`. -/
lemma fourierTransform_eq_fourier_3d (f : Space 3 → ℂ) (ξ : Space 3) :
    fourierTransform f ξ = 𝓕 f ξ := by
  simp only [fourierTransform, Real.fourier_eq, Circle.smul_def, Real.fourierChar_apply, ePhase]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  dsimp only
  rw [smul_eq_mul, mul_comm]
  congr 2
  push_cast
  ring

/-- Pointwise equality between `invFourierTransform` and Mathlib's `𝓕⁻` on `Space 3`. -/
lemma invFourierTransform_eq_fourierInv_3d (g : Space 3 → ℂ) (x : Space 3) :
    invFourierTransform g x = 𝓕⁻ g x := by
  simp only [invFourierTransform, Real.fourierInv_eq, Circle.smul_def, Real.fourierChar_apply, ePhase]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  dsimp only
  rw [smul_eq_mul, mul_comm, real_inner_comm]
  congr 2
  push_cast
  ring

lemma continuous_fourier_3d {f : Space 3 → ℂ} (hf1 : Integrable f volume) :
    Continuous (𝓕 f) := by
  exact VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner hf1

lemma continuous_fourierInv_3d {g : Space 3 → ℂ} (hg1 : Integrable g volume) :
    Continuous (𝓕⁻ g) := by
  exact VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner.neg hg1

private lemma fourierInv_ae_eq_L2_3d (g : Space 3 → ℂ)
    (hg1 : Integrable g volume) (hg2 : MemLp g 2 volume) :
    𝓕⁻ g =ᵐ[volume] ((𝓕⁻ (hg2.toLp g) : Lp ℂ 2 volume) : Space 3 → ℂ) := by
  let H_Lp : Lp ℂ 2 volume := 𝓕⁻ (hg2.toLp g)
  let H : Space 3 → ℂ := (H_Lp : Space 3 → ℂ)
  have hcont_inv : Continuous (𝓕⁻ g) := continuous_fourierInv_3d hg1
  have hloc_diff : LocallyIntegrable (fun x => 𝓕⁻ g x - H x) volume :=
    hcont_inv.locallyIntegrable.sub ((Lp.memLp H_Lp).locallyIntegrable (by norm_num))
  have hzero : (fun x => 𝓕⁻ g x - H x) =ᵐ[volume] 0 := by
    refine ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc_diff ?_
    intro φ hφ_smooth hφ_cpt
    let ψ : SchwartzMap (Space 3) ℂ :=
      (hφ_cpt.comp_left (g := Complex.ofRealCLM) rfl).toSchwartzMap
        (Complex.ofRealCLM.contDiff.comp hφ_smooth)
    have hψ_apply : ∀ x : Space 3, ψ x = (φ x : ℂ) := fun _ => rfl
    have h1 : ∫ x : Space 3, φ x • H x = ∫ ξ : Space 3, (𝓕⁻ ψ) ξ * g ξ := by
      have htd : (Lp.toTemperedDistributionCLM ℂ volume 2 H_Lp) ψ =
          ∫ x : Space 3, ψ x • H x := by simp [H]
      have htd2 : (Lp.toTemperedDistributionCLM ℂ volume 2 H_Lp) ψ =
          (Lp.toTemperedDistributionCLM ℂ volume 2 (hg2.toLp g)) (𝓕⁻ ψ) := by
        change ((𝓕⁻ (hg2.toLp g) : Lp ℂ 2 volume) : TemperedDistribution (Space 3) ℂ) ψ = _
        rw [← Lp.fourierInv_toTemperedDistribution_eq]
        rfl
      have htd3 : (Lp.toTemperedDistributionCLM ℂ volume 2 (hg2.toLp g)) (𝓕⁻ ψ) =
          ∫ ξ : Space 3, (𝓕⁻ ψ) ξ * g ξ := by
        simp only [Lp.toTemperedDistributionCLM_apply, Lp.toTemperedDistribution_apply]
        refine integral_congr_ae ?_
        filter_upwards [hg2.coeFn_toLp] with ξ hξ
        simp [smul_eq_mul, hξ]
      have hsmul : ∀ x : Space 3, φ x • H x = ψ x • H x := fun x => by
        rw [hψ_apply, Complex.real_smul, smul_eq_mul]
      simp_rw [hsmul]
      rw [← htd, htd2, htd3]
    have h2 : ∫ x : Space 3, φ x • 𝓕⁻ g x = ∫ ξ : Space 3, (𝓕⁻ ψ) ξ * g ξ := by
      have hsmul : ∀ x : Space 3, φ x • 𝓕⁻ g x =
          ∫ ξ : Space 3, ψ x * g ξ * ePhase (inner ℝ x ξ) := by
        intro x
        rw [Complex.real_smul, ← hψ_apply, ← invFourierTransform_eq_fourierInv_3d,
          invFourierTransform, ← integral_const_mul]
        refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => by ring)
      simp_rw [hsmul]
      have hint_prod : Integrable (fun p : Space 3 × Space 3 =>
          ψ p.1 * g p.2 * ePhase (inner ℝ p.1 p.2)) (volume.prod volume) := by
        have hmeas : AEStronglyMeasurable
            (fun p : Space 3 × Space 3 => ψ p.1 * g p.2 * ePhase (inner ℝ p.1 p.2))
            (volume.prod volume) :=
          ((ψ.continuous.aestronglyMeasurable.comp_fst.mul
            hg1.aestronglyMeasurable.comp_snd).mul
            (continuous_ePhase.comp continuous_inner).aestronglyMeasurable)
        refine Integrable.mono' ((ψ.integrable (μ := volume)).norm.mul_prod hg1.norm) hmeas ?_
        refine Filter.Eventually.of_forall fun p => by simp [ePhase_norm]
      rw [integral_integral_swap hint_prod]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
      dsimp only
      have hψinv : (𝓕⁻ ψ) ξ = ∫ x : Space 3, ψ x * ePhase (inner ℝ x ξ) := by
        have h := invFourierTransform_eq_fourierInv_3d (fun x => ψ x) ξ
        rw [← SchwartzMap.fourierInv_coe] at h
        simpa [invFourierTransform, real_inner_comm] using h.symm
      rw [hψinv, ← integral_mul_const]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => by ring)
    have hint1 : Integrable (fun x : Space 3 => φ x • 𝓕⁻ g x) volume :=
      (hφ_smooth.continuous.smul hcont_inv).integrable_of_hasCompactSupport hφ_cpt.smul_right
    have hint2 : Integrable (fun x : Space 3 => φ x • H x) volume := by
      have hlocH : LocallyIntegrable H volume := (Lp.memLp H_Lp).locallyIntegrable (by norm_num)
      obtain ⟨M, hM⟩ := hφ_cpt.exists_bound_of_continuous hφ_smooth.continuous
      have hsupp : Function.support (fun x => φ x • H x) ⊆ tsupport φ := by
        intro x hx; apply subset_tsupport φ; intro h0; exact hx (by simp [h0])
      refine (integrableOn_iff_integrable_of_support_subset hsupp).mp ?_
      have hH_on : IntegrableOn H (tsupport φ) volume :=
        hlocH.integrableOn_isCompact hφ_cpt.isCompact
      exact (hH_on.norm.const_mul (max M 0)).mono'
        (hφ_smooth.continuous.aestronglyMeasurable.restrict.smul (Lp.aestronglyMeasurable _).restrict)
        (Filter.Eventually.of_forall fun x => by
          rw [norm_smul]
          exact mul_le_mul_of_nonneg_right (le_trans (hM x) (le_max_left _ _)) (norm_nonneg _))
    have hsub_eq : (fun x : Space 3 => φ x • (𝓕⁻ g x - H x)) =
        fun x => φ x • 𝓕⁻ g x - φ x • H x := by ext x; rw [smul_sub]
    rw [hsub_eq, integral_sub hint1 hint2, h2, h1, sub_self]
  filter_upwards [hzero] with x hx
  exact sub_eq_zero.mp hx

private lemma fourier_ae_eq_L2_3d (f : Space 3 → ℂ)
    (hf1 : Integrable f volume) (hf2 : MemLp f 2 volume) :
    𝓕 f =ᵐ[volume] ((𝓕 (hf2.toLp f) : Lp ℂ 2 volume) : Space 3 → ℂ) := by
  let H_Lp : Lp ℂ 2 volume := 𝓕 (hf2.toLp f)
  let H : Space 3 → ℂ := (H_Lp : Space 3 → ℂ)
  have hcont_f : Continuous (𝓕 f) := continuous_fourier_3d hf1
  have hloc_diff : LocallyIntegrable (fun ξ => 𝓕 f ξ - H ξ) volume :=
    hcont_f.locallyIntegrable.sub ((Lp.memLp H_Lp).locallyIntegrable (by norm_num))
  have hzero : (fun ξ => 𝓕 f ξ - H ξ) =ᵐ[volume] 0 := by
    refine ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc_diff ?_
    intro φ hφ_smooth hφ_cpt
    let ψ : SchwartzMap (Space 3) ℂ :=
      (hφ_cpt.comp_left (g := Complex.ofRealCLM) rfl).toSchwartzMap
        (Complex.ofRealCLM.contDiff.comp hφ_smooth)
    have hψ_apply : ∀ ξ : Space 3, ψ ξ = (φ ξ : ℂ) := fun _ => rfl
    have h1 : ∫ ξ : Space 3, φ ξ • H ξ = ∫ x : Space 3, (𝓕 ψ) x * f x := by
      have htd : (Lp.toTemperedDistributionCLM ℂ volume 2 H_Lp) ψ =
          ∫ ξ : Space 3, ψ ξ • H ξ := by simp [H]
      have htd2 : (Lp.toTemperedDistributionCLM ℂ volume 2 H_Lp) ψ =
          (Lp.toTemperedDistributionCLM ℂ volume 2 (hf2.toLp f)) (𝓕 ψ) := by
        change ((𝓕 (hf2.toLp f) : Lp ℂ 2 volume) : TemperedDistribution (Space 3) ℂ) ψ = _
        rw [← Lp.fourier_toTemperedDistribution_eq]
        rfl
      have htd3 : (Lp.toTemperedDistributionCLM ℂ volume 2 (hf2.toLp f)) (𝓕 ψ) =
          ∫ x : Space 3, (𝓕 ψ) x * f x := by
        simp only [Lp.toTemperedDistributionCLM_apply, Lp.toTemperedDistribution_apply]
        refine integral_congr_ae ?_
        filter_upwards [hf2.coeFn_toLp] with x hx
        simp [smul_eq_mul, hx]
      have hsmul : ∀ ξ : Space 3, φ ξ • H ξ = ψ ξ • H ξ := fun ξ => by
        rw [hψ_apply, Complex.real_smul, smul_eq_mul]
      simp_rw [hsmul]
      rw [← htd, htd2, htd3]
    have h2 : ∫ ξ : Space 3, φ ξ • 𝓕 f ξ = ∫ x : Space 3, (𝓕 ψ) x * f x := by
      have hsmul : ∀ ξ : Space 3, φ ξ • 𝓕 f ξ =
          ∫ x : Space 3, ψ ξ * f x * ePhase (-inner ℝ x ξ) := by
        intro ξ
        rw [Complex.real_smul, ← hψ_apply, ← fourierTransform_eq_fourier_3d,
          fourierTransform, ← integral_const_mul]
        refine integral_congr_ae (Filter.Eventually.of_forall fun x => by ring)
      simp_rw [hsmul]
      have hint_prod : Integrable (fun p : Space 3 × Space 3 =>
          ψ p.1 * f p.2 * ePhase (-inner ℝ p.2 p.1)) (volume.prod volume) := by
        have hmeas : AEStronglyMeasurable
            (fun p : Space 3 × Space 3 => ψ p.1 * f p.2 * ePhase (-inner ℝ p.2 p.1))
            (volume.prod volume) :=
          ((ψ.continuous.aestronglyMeasurable.comp_fst.mul
            hf1.aestronglyMeasurable.comp_snd).mul
            (continuous_ePhase.comp (continuous_inner.comp (continuous_snd.prodMk continuous_fst)).neg).aestronglyMeasurable)
        refine Integrable.mono' ((ψ.integrable (μ := volume)).norm.mul_prod hf1.norm) hmeas ?_
        refine Filter.Eventually.of_forall fun p => by simp [ePhase_norm]
      rw [integral_integral_swap hint_prod]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      dsimp only
      have hψf : (𝓕 ψ) x = ∫ ξ : Space 3, ψ ξ * ePhase (-inner ℝ x ξ) := by
        have h := fourierTransform_eq_fourier_3d (fun ξ => ψ ξ) x
        rw [← SchwartzMap.fourier_coe] at h
        simpa [fourierTransform, real_inner_comm] using h.symm
      rw [hψf, ← integral_mul_const]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => by ring)
    have hint1 : Integrable (fun ξ : Space 3 => φ ξ • 𝓕 f ξ) volume :=
      (hφ_smooth.continuous.smul hcont_f).integrable_of_hasCompactSupport hφ_cpt.smul_right
    have hint2 : Integrable (fun ξ : Space 3 => φ ξ • H ξ) volume := by
      have hlocH : LocallyIntegrable H volume := (Lp.memLp H_Lp).locallyIntegrable (by norm_num)
      obtain ⟨M, hM⟩ := hφ_cpt.exists_bound_of_continuous hφ_smooth.continuous
      have hsupp : Function.support (fun ξ => φ ξ • H ξ) ⊆ tsupport φ := by
        intro ξ hξ; apply subset_tsupport φ; intro h0; exact hξ (by simp [h0])
      refine (integrableOn_iff_integrable_of_support_subset hsupp).mp ?_
      have hH_on : IntegrableOn H (tsupport φ) volume :=
        hlocH.integrableOn_isCompact hφ_cpt.isCompact
      exact (hH_on.norm.const_mul (max M 0)).mono'
        (hφ_smooth.continuous.aestronglyMeasurable.restrict.smul (Lp.aestronglyMeasurable _).restrict)
        (Filter.Eventually.of_forall fun ξ => by
          rw [norm_smul]
          exact mul_le_mul_of_nonneg_right (le_trans (hM ξ) (le_max_left _ _)) (norm_nonneg _))
    have hsub_eq : (fun ξ : Space 3 => φ ξ • (𝓕 f ξ - H ξ)) =
        fun ξ => φ ξ • 𝓕 f ξ - φ ξ • H ξ := by ext ξ; rw [smul_sub]
    rw [hsub_eq, integral_sub hint1 hint2, h2, h1, sub_self]
  filter_upwards [hzero] with ξ hξ
  exact sub_eq_zero.mp hξ

private lemma L2_norm_sq_eq_integral_3d (F : Lp ℂ 2 (volume : Measure (Space 3))) :
    ‖F‖ ^ 2 = ∫ x : Space 3, ‖(F : Space 3 → ℂ) x‖ ^ 2 := by
  have h1 : ((‖F‖ ^ 2 : ℝ) : ℂ) = inner ℂ F F := by
    rw [inner_self_eq_norm_sq_to_K F]; simp
  have h2 : inner ℂ F F = ∫ x : Space 3, ((‖(F : Space 3 → ℂ) x‖ ^ 2 : ℝ) : ℂ) := by
    rw [L2.inner_def]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp only
    rw [inner_self_eq_norm_sq_to_K ((F : Space 3 → ℂ) x)]; simp
  have h3 : (∫ x : Space 3, ((‖(F : Space 3 → ℂ) x‖ ^ 2 : ℝ) : ℂ)) =
      ((∫ x : Space 3, ‖(F : Space 3 → ℂ) x‖ ^ 2 : ℝ) : ℂ) :=
    integral_ofReal
  exact Complex.ofReal_injective (h1.trans (h2.trans h3))

lemma integral_norm_sq_fourierInv_3d (g : Space 3 → ℂ)
    (hg1 : Integrable g volume) (hg2 : MemLp g 2 volume) :
    (∫ x : Space 3, ‖𝓕⁻ g x‖ ^ 2) = ∫ ξ : Space 3, ‖g ξ‖ ^ 2 := by
  have hae := fourierInv_ae_eq_L2_3d g hg1 hg2
  have h1 : (∫ x : Space 3, ‖𝓕⁻ g x‖ ^ 2) = ‖(𝓕⁻ (hg2.toLp g) : Lp ℂ 2 volume)‖ ^ 2 := by
    rw [L2_norm_sq_eq_integral_3d]
    exact integral_congr_ae (hae.mono fun x hx => by dsimp only; rw [hx])
  have h2 : ‖(𝓕⁻ (hg2.toLp g) : Lp ℂ 2 volume)‖ = ‖hg2.toLp g‖ :=
    (Lp.fourierTransformₗᵢ (Space 3) ℂ).symm.norm_map (hg2.toLp g)
  have h3 : ‖hg2.toLp g‖ ^ 2 = ∫ ξ : Space 3, ‖g ξ‖ ^ 2 := by
    rw [L2_norm_sq_eq_integral_3d]
    exact integral_congr_ae (hg2.coeFn_toLp.mono fun ξ hξ => by dsimp only; rw [hξ])
  rw [h1, h2, h3]

lemma integral_norm_sq_fourier_3d (f : Space 3 → ℂ)
    (hf1 : Integrable f volume) (hf2 : MemLp f 2 volume) :
    (∫ ξ : Space 3, ‖𝓕 f ξ‖ ^ 2) = ∫ x : Space 3, ‖f x‖ ^ 2 := by
  have hae := fourier_ae_eq_L2_3d f hf1 hf2
  have h1 : (∫ ξ : Space 3, ‖𝓕 f ξ‖ ^ 2) = ‖(𝓕 (hf2.toLp f) : Lp ℂ 2 volume)‖ ^ 2 := by
    rw [L2_norm_sq_eq_integral_3d]
    exact integral_congr_ae (hae.mono fun ξ hξ => by dsimp only; rw [hξ])
  have h2 : ‖(𝓕 (hf2.toLp f) : Lp ℂ 2 volume)‖ = ‖hf2.toLp f‖ :=
    Lp.norm_fourier_eq (hf2.toLp f)
  have h3 : ‖hf2.toLp f‖ ^ 2 = ∫ x : Space 3, ‖f x‖ ^ 2 := by
    rw [L2_norm_sq_eq_integral_3d]
    exact integral_congr_ae (hf2.coeFn_toLp.mono fun x hx => by dsimp only; rw [hx])
  rw [h1, h2, h3]

private lemma integral_inner_fourier_3d (f g : Space 3 → ℂ)
    (hf1 : Integrable f volume) (hf2 : MemLp f 2 volume)
    (hg1 : Integrable g volume) (hg2 : MemLp g 2 volume) :
    (∫ ξ : Space 3, starRingEnd ℂ (𝓕 f ξ) * 𝓕 g ξ) =
      ∫ x : Space 3, starRingEnd ℂ (f x) * g x := by
  have hf_ae := fourier_ae_eq_L2_3d f hf1 hf2
  have hg_ae := fourier_ae_eq_L2_3d g hg1 hg2
  have h1 : (∫ ξ : Space 3, starRingEnd ℂ (𝓕 f ξ) * 𝓕 g ξ) =
      inner ℂ (𝓕 (hf2.toLp f) : Lp ℂ 2 volume) (𝓕 (hg2.toLp g) : Lp ℂ 2 volume) := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hf_ae, hg_ae] with ξ h1 h2
    simp [h1, h2, mul_comm]
  have h2 : inner ℂ (𝓕 (hf2.toLp f) : Lp ℂ 2 volume) (𝓕 (hg2.toLp g) : Lp ℂ 2 volume) =
      inner ℂ (hf2.toLp f) (hg2.toLp g) :=
    (Lp.fourierTransformₗᵢ (Space 3) ℂ).inner_map_map (hf2.toLp f) (hg2.toLp g)
  have h3 : inner ℂ (hf2.toLp f) (hg2.toLp g) = ∫ x : Space 3, starRingEnd ℂ (f x) * g x := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hf2.coeFn_toLp, hg2.coeFn_toLp] with x h1 h2
    simp [h1, h2, mul_comm]
  rw [h1, h2, h3]

lemma fourierInv_fourier_eq_of_L1_L2 (f : Space 3 → ℂ)
    (hf_cont : Continuous f) (hf1 : Integrable f volume) (hf2 : MemLp f 2 volume)
    (hFf1 : Integrable (𝓕 f) volume) :
    ∀ u : Space 3, 𝓕⁻ (𝓕 f) u = f u := by
  have hFf2 : MemLp (𝓕 f) 2 volume := by
    have hae := fourier_ae_eq_L2_3d f hf1 hf2
    exact (Lp.memLp (𝓕 (hf2.toLp f) : Lp ℂ 2 volume)).ae_eq hae.symm
  have h1 : 𝓕⁻ (𝓕 f) =ᵐ[volume] ((𝓕⁻ (hFf2.toLp (𝓕 f)) : Lp ℂ 2 volume) : Space 3 → ℂ) :=
    fourierInv_ae_eq_L2_3d (𝓕 f) hFf1 hFf2
  have hEq_Lp : hFf2.toLp (𝓕 f) = (𝓕 (hf2.toLp f) : Lp ℂ 2 volume) := by
    apply Lp.ext
    exact hFf2.coeFn_toLp.trans (fourier_ae_eq_L2_3d f hf1 hf2)
  have h2 : 𝓕⁻ (hFf2.toLp (𝓕 f)) = hf2.toLp f := by
    rw [hEq_Lp]
    exact (Lp.fourierTransformₗᵢ (Space 3) ℂ).symm_apply_apply (hf2.toLp f)
  have hae : 𝓕⁻ (𝓕 f) =ᵐ[volume] f := by
    refine h1.trans ?_
    rw [h2]
    exact hf2.coeFn_toLp
  have hcont_lhs : Continuous (𝓕⁻ (𝓕 f)) := continuous_fourierInv_3d hFf1
  intro u
  by_contra hne
  have hopen : IsOpen {x : Space 3 | 𝓕⁻ (𝓕 f) x ≠ f x} := isOpen_ne_fun hcont_lhs hf_cont
  have hpos : 0 < volume {x : Space 3 | 𝓕⁻ (𝓕 f) x ≠ f x} :=
    hopen.measure_pos volume ⟨u, hne⟩
  have hzero : volume {x : Space 3 | 𝓕⁻ (𝓕 f) x ≠ f x} = 0 := hae
  exact hpos.ne' hzero

/-! ### 1. Block 1: Bandlimited Nonnegative Mollifier `ζ` and Smoothed Cutoffs `b_Ω` -/

/-- Scaling of `Space 3` Lebesgue integral: `∫ u, f (K⁻¹ • u) = K^3 * ∫ w, f w`. -/
private lemma integral_comp_inv_smul_3d {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : ℝ) (hK : 0 < K) (f : Space 3 → E) :
    (∫ u : Space 3, f (K⁻¹ • u)) = (K ^ (3 : ℕ)) • ∫ w : Space 3, f w := by
  have h := Measure.integral_comp_smul (μ := (volume : Measure (Space 3))) (f := f) (K⁻¹)
  simp only [finrank_euclideanSpace_fin, inv_pow, abs_inv, inv_inv, abs_of_pos (pow_pos hK 3)] at h
  exact h

private lemma integrable_finset_sum' {α ι E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] (s : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x => ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hrew : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      ext x; rw [Finset.sum_insert ha]
    rw [hrew]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum' {α ι E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (s : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hrew : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      ext x; rw [Finset.sum_insert ha]
    rw [hrew, integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum' s fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi), Finset.sum_insert ha]

lemma sq_sum_le_card_mul_sum_sq {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, f i ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) f
  simpa using h

/-- **Block 1a**: Existence of the smooth, nonnegative, unit-mass, rapidly-decaying,
compactly-Fourier-supported mollifier `ζ : Space 3 → ℝ`. -/
lemma exists_mollifier_zeta :
    ∃ ζ : Space 3 → ℝ,
      (∀ u, 0 ≤ ζ u) ∧
      ContDiff ℝ (∞ : WithTop ℕ∞) ζ ∧
      Integrable ζ volume ∧
      (∫ u : Space 3, ζ u) = 1 ∧
      Integrable (fun u : Space 3 => ‖fderiv ℝ ζ u‖) volume ∧
      (∀ M : ℕ, ∃ C_M : ℝ, 0 < C_M ∧
        ∀ R : ℝ, 1 ≤ R → ∫ u in {u : Space 3 | R ≤ ‖u‖}, ζ u ≤ C_M * R ^ (-(M : ℤ))) ∧
      (∀ ξ : Space 3, 1 ≤ ‖ξ‖ → fourierTransform (fun u => (ζ u : ℂ)) ξ = 0) := by
  let η₀ : ContDiffBump (0 : Space 3) := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩
  let η₀_C : Space 3 → ℂ := fun x => (η₀ x : ℂ)
  have hη₀_cd : ContDiff ℝ (∞ : WithTop ℕ∞) η₀_C := Complex.ofRealCLM.contDiff.comp η₀.contDiff
  have hη₀_cs : HasCompactSupport η₀_C := η₀.hasCompactSupport.comp_left (g := Complex.ofRealCLM) rfl
  let η₀_S : SchwartzMap (Space 3) ℂ := hη₀_cs.toSchwartzMap hη₀_cd
  have hη₀_apply : ∀ x : Space 3, η₀_S x = (η₀ x : ℂ) := fun _ => rfl
  -- Strict positivity of `I = ∫ ‖η₀_S x‖^2`
  let I : ℝ := ∫ x : Space 3, ‖η₀_S x‖ ^ 2
  have hI_int : Integrable (fun x : Space 3 => ‖η₀_S x‖ ^ 2) volume := by
    have hcont : Continuous (fun x : Space 3 => ‖η₀_S x‖ ^ 2) := (η₀_S.continuous.norm).pow 2
    have hcs : HasCompactSupport (fun x : Space 3 => ‖η₀_S x‖ ^ 2) := by
      refine HasCompactSupport.of_support_subset_isCompact hη₀_cs.isCompact fun x hx => ?_
      apply subset_tsupport η₀_C
      intro h0
      exact hx (by simp [η₀_S, h0])
    exact hcont.integrable_of_hasCompactSupport hcs
  have hI_pos : 0 < I := by
    have hge : ∫ x in Metric.ball (0 : Space 3) (1 / 8), (1 : ℝ) ≤ I := by
      have h1 : ∫ x in Metric.ball (0 : Space 3) (1 / 8), (1 : ℝ) =
          ∫ x in Metric.ball (0 : Space 3) (1 / 8), ‖η₀_S x‖ ^ 2 := by
        refine setIntegral_congr_fun measurableSet_ball fun x hx => ?_
        have hx_le : x ∈ Metric.closedBall (0 : Space 3) (1 / 8) := Metric.ball_subset_closedBall hx
        have h1x : η₀ x = 1 := η₀.one_of_mem_closedBall hx_le
        simp [hη₀_apply, h1x]
      rw [h1]
      exact setIntegral_le_integral hI_int (Filter.Eventually.of_forall fun _ => sq_nonneg _)
    have hvol : 0 < ∫ x in Metric.ball (0 : Space 3) (1 / 8), (1 : ℝ) := by
      rw [setIntegral_const, smul_eq_mul, mul_one]
      exact ENNReal.toReal_pos (Metric.measure_ball_pos volume (0 : Space 3) (by norm_num)).ne'
        measure_ball_lt_top.ne
    linarith
  -- Normalize in `L²`
  let c_norm : ℝ := (Real.sqrt I)⁻¹
  have hc_pos : 0 < c_norm := inv_pos.2 (Real.sqrt_pos.2 hI_pos)
  let η_S : SchwartzMap (Space 3) ℂ := c_norm • η₀_S
  have hη_supp : ∀ x : Space 3, (1 / 4 : ℝ) ≤ ‖x‖ → η_S x = 0 := by
    intro x hx
    have h0 : η₀ x = 0 := η₀.zero_of_le_dist (by rw [dist_zero_right]; exact hx)
    simp [η_S, hη₀_apply, h0]
  have hη_L2 : (∫ x : Space 3, ‖η_S x‖ ^ 2) = 1 := by
    have hrew : (fun x : Space 3 => ‖η_S x‖ ^ 2) = fun x => c_norm ^ 2 * ‖η₀_S x‖ ^ 2 := by
      ext x
      simp only [η_S, smul_apply, norm_smul, Real.norm_eq_abs, abs_of_pos hc_pos, mul_pow]
    rw [hrew, integral_const_mul]
    have hc2 : c_norm ^ 2 = I⁻¹ := by
      dsimp [c_norm]; rw [inv_pow, Real.sq_sqrt hI_pos.le]
    rw [hc2, inv_mul_cancel₀ hI_pos.ne']
  -- Inverse Fourier transform of `η_S`
  let φ_S : SchwartzMap (Space 3) ℂ := 𝓕⁻ η_S
  have hφ_fourier : 𝓕 (fun u : Space 3 => φ_S u) = fun ξ : Space 3 => η_S ξ := by
    ext ξ
    have h := congr_arg (fun g : SchwartzMap (Space 3) ℂ => g ξ)
      (FourierTransform.fourier_fourierInv_eq (E := SchwartzMap (Space 3) ℂ) (F := SchwartzMap (Space 3) ℂ) η_S)
    change 𝓕 (⇑φ_S) ξ = η_S ξ
    rw [← SchwartzMap.fourier_coe]
    exact h
  -- Define `ζ u := ‖φ_S u‖ ^ 2`
  let ζ : Space 3 → ℝ := fun u => ‖φ_S u‖ ^ 2
  have hζ_nn : ∀ u, 0 ≤ ζ u := fun _ => sq_nonneg _
  have hζ_cd : ContDiff ℝ (∞ : WithTop ℕ∞) ζ := by
    have hre : ContDiff ℝ (∞ : WithTop ℕ∞) (fun u => (φ_S u).re) :=
      Complex.reCLM.contDiff.comp (φ_S.smooth ⊤)
    have him : ContDiff ℝ (∞ : WithTop ℕ∞) (fun u => (φ_S u).im) :=
      Complex.imCLM.contDiff.comp (φ_S.smooth ⊤)
    have heq : ζ = fun u => (φ_S u).re ^ 2 + (φ_S u).im ^ 2 := by
      ext u; dsimp [ζ]; rw [Complex.sq_norm, Complex.normSq_apply]; ring
    rw [heq]
    exact (hre.pow 2).add (him.pow 2)
  have hφ_memLp2 : MemLp (fun u : Space 3 => φ_S u) 2 volume :=
    SchwartzMap.memLp φ_S 2 (by norm_num) volume
  have hζ_int : Integrable ζ volume := hφ_memLp2.norm.integrable_sq
  have hζ_mass : (∫ u : Space 3, ζ u) = 1 := by
    have h1 := integral_norm_sq_fourier_3d (fun u => φ_S u) (φ_S.integrable (μ := volume)) hφ_memLp2
    rw [hφ_fourier, hη_L2] at h1
    exact h1.symm
  -- Integrability of `‖fderiv ℝ ζ u‖`
  have hζ_grad_int : Integrable (fun u : Space 3 => ‖fderiv ℝ ζ u‖) volume := by
    have hre_f : ContDiff ℝ (∞ : WithTop ℕ∞) (fun u => (φ_S u).re) :=
      Complex.reCLM.contDiff.comp (φ_S.smooth ⊤)
    have him_f : ContDiff ℝ (∞ : WithTop ℕ∞) (fun u => (φ_S u).im) :=
      Complex.imCLM.contDiff.comp (φ_S.smooth ⊤)
    have hbound : ∀ u : Space 3, ‖fderiv ℝ ζ u‖ ≤ 2 * ‖φ_S u‖ * ‖fderiv ℝ (fun x => φ_S x) u‖ := by
      intro u
      have hhd_φ := (φ_S.smooth ⊤).differentiable (by simp) u |>.hasFDerivAt
      have hhd_re : HasFDerivAt (fun x => (φ_S x).re) (Complex.reCLM.comp (fderiv ℝ (fun x => φ_S x) u)) u :=
        Complex.reCLM.hasFDerivAt.comp u hhd_φ
      have hhd_im : HasFDerivAt (fun x => (φ_S x).im) (Complex.imCLM.comp (fderiv ℝ (fun x => φ_S x) u)) u :=
        Complex.imCLM.hasFDerivAt.comp u hhd_φ
      have hhd_ζ : HasFDerivAt ζ
          (((2 * (φ_S u).re) • (Complex.reCLM.comp (fderiv ℝ (fun x => φ_S x) u))) +
           ((2 * (φ_S u).im) • (Complex.imCLM.comp (fderiv ℝ (fun x => φ_S x) u)))) u := by
        have heq : ζ = fun x => (φ_S x).re * (φ_S x).re + (φ_S x).im * (φ_S x).im := by
          ext x; dsimp [ζ]; rw [Complex.sq_norm, Complex.normSq_apply]
        rw [heq]
        have h1 := hhd_re.mul hhd_re
        have h2 := hhd_im.mul hhd_im
        convert h1.add h2 using 1
        ext v
        change (2 * (φ_S u).re) * (fderiv ℝ (fun x => φ_S x) u v).re +
            (2 * (φ_S u).im) * (fderiv ℝ (fun x => φ_S x) u v).im =
          (φ_S u).re * (fderiv ℝ (fun x => φ_S x) u v).re +
            (φ_S u).re * (fderiv ℝ (fun x => φ_S x) u v).re +
          ((φ_S u).im * (fderiv ℝ (fun x => φ_S x) u v).im +
            (φ_S u).im * (fderiv ℝ (fun x => φ_S x) u v).im)
        ring
      rw [hhd_ζ.fderiv]
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
      change ‖(2 * (φ_S u).re) * (fderiv ℝ (fun x => φ_S x) u v).re +
        (2 * (φ_S u).im) * (fderiv ℝ (fun x => φ_S x) u v).im‖ ≤ _
      set z : ℂ := φ_S u
      set w : ℂ := fderiv ℝ (fun x => φ_S x) u v
      have hcs : |2 * z.re * w.re + 2 * z.im * w.im| ≤ 2 * ‖z‖ * ‖w‖ := by
        have hsq : (z.re * w.re + z.im * w.im) ^ 2 ≤ (z.re ^ 2 + z.im ^ 2) * (w.re ^ 2 + w.im ^ 2) := by
          nlinarith [sq_nonneg (z.re * w.im - z.im * w.re)]
        have hz : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
        have hw : w.re ^ 2 + w.im ^ 2 = ‖w‖ ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
        rw [hz, hw, ← mul_pow] at hsq
        have habs : |z.re * w.re + z.im * w.im| ≤ ‖z‖ * ‖w‖ := by
          rw [← sq_le_sq₀ (abs_nonneg _) (by positivity), sq_abs]; exact hsq
        calc |2 * z.re * w.re + 2 * z.im * w.im|
            = 2 * |z.re * w.re + z.im * w.im| := by
              rw [show 2 * z.re * w.re + 2 * z.im * w.im = 2 * (z.re * w.re + z.im * w.im) by ring,
                abs_mul, abs_of_pos (by norm_num)]
          _ ≤ 2 * (‖z‖ * ‖w‖) := by linarith
          _ = 2 * ‖z‖ * ‖w‖ := by ring
      calc ‖2 * z.re * w.re + 2 * z.im * w.im‖
          = |2 * z.re * w.re + 2 * z.im * w.im| := Real.norm_eq_abs _
        _ ≤ 2 * ‖z‖ * ‖w‖ := hcs
        _ ≤ 2 * ‖z‖ * (‖fderiv ℝ (fun x => φ_S x) u‖ * ‖v‖) := by
            refine mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ v) (by positivity)
        _ = 2 * ‖φ_S u‖ * ‖fderiv ℝ (fun x => φ_S x) u‖ * ‖v‖ := by ring
    obtain ⟨C1, hC1⟩ := φ_S.decay' 0 1
    have hφ_int : Integrable (fun u : Space 3 => ‖φ_S u‖) volume := (φ_S.integrable (μ := volume)).norm
    have hcont_g : Continuous (fun u : Space 3 => ‖fderiv ℝ ζ u‖) :=
      (hζ_cd.continuous_fderiv (by simp)).norm
    refine (hφ_int.const_mul (2 * max C1 0)).mono' hcont_g.aestronglyMeasurable
      (Filter.Eventually.of_forall fun u => ?_)
    have hd1 : ‖fderiv ℝ (fun x => φ_S x) u‖ ≤ max C1 0 := by
      have h := hC1 u
      rw [pow_zero, one_mul, norm_iteratedFDeriv_one] at h
      exact h.trans (le_max_left _ _)
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    calc ‖fderiv ℝ ζ u‖ ≤ 2 * ‖φ_S u‖ * ‖fderiv ℝ (fun x => φ_S x) u‖ := hbound u
      _ ≤ 2 * ‖φ_S u‖ * max C1 0 := mul_le_mul_of_nonneg_left hd1 (by positivity)
      _ = 2 * max C1 0 * ‖φ_S u‖ := by ring
  -- Rapid tail decay
  have hζ_tail : ∀ M : ℕ, ∃ C_M : ℝ, 0 < C_M ∧
      ∀ R : ℝ, 1 ≤ R → ∫ u in {u : Space 3 | R ≤ ‖u‖}, ζ u ≤ C_M * R ^ (-(M : ℤ)) := by
    intro M
    obtain ⟨C0, hC0⟩ := φ_S.decay' M 0
    have hφ_int : Integrable (fun u : Space 3 => ‖φ_S u‖) volume := (φ_S.integrable (μ := volume)).norm
    let I1 : ℝ := ∫ u : Space 3, ‖φ_S u‖
    have hI1_nn : 0 ≤ I1 := integral_nonneg fun _ => norm_nonneg _
    let C_M : ℝ := max C0 0 * I1 + 1
    refine ⟨C_M, by positivity, fun R hR => ?_⟩
    have hR_pos : 0 < R := by linarith
    have hpt : ∀ u ∈ {u : Space 3 | R ≤ ‖u‖}, ζ u ≤ (max C0 0 * R ^ (-(M : ℤ))) * ‖φ_S u‖ := by
      intro u hu
      have huM : R ^ M ≤ ‖u‖ ^ M := pow_le_pow_left₀ hR_pos.le hu M
      have hd := hC0 u
      rw [norm_iteratedFDeriv_zero] at hd
      have hφ_le : ‖φ_S u‖ ≤ max C0 0 * R ^ (-(M : ℤ)) := by
        rw [zpow_neg, zpow_natCast, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hR_pos M)]
        calc ‖φ_S u‖ * R ^ M = R ^ M * ‖φ_S u‖ := mul_comm _ _
          _ ≤ ‖u‖ ^ M * ‖φ_S u‖ := mul_le_mul_of_nonneg_right huM (norm_nonneg _)
          _ ≤ C0 := hd
          _ ≤ max C0 0 := le_max_left _ _
      calc ζ u = ‖φ_S u‖ * ‖φ_S u‖ := sq _
        _ ≤ (max C0 0 * R ^ (-(M : ℤ))) * ‖φ_S u‖ :=
          mul_le_mul_of_nonneg_right hφ_le (norm_nonneg _)
    have hmeas_s : MeasurableSet {u : Space 3 | R ≤ ‖u‖} :=
      isClosed_le continuous_const continuous_norm |>.measurableSet
    calc ∫ u in {u : Space 3 | R ≤ ‖u‖}, ζ u
        ≤ ∫ u in {u : Space 3 | R ≤ ‖u‖}, (max C0 0 * R ^ (-(M : ℤ))) * ‖φ_S u‖ :=
          setIntegral_mono_on hζ_int.integrableOn
            ((hφ_int.const_mul _).integrableOn) hmeas_s hpt
      _ = (max C0 0 * R ^ (-(M : ℤ))) * ∫ u in {u : Space 3 | R ≤ ‖u‖}, ‖φ_S u‖ :=
          integral_const_mul _ _
      _ ≤ (max C0 0 * R ^ (-(M : ℤ))) * I1 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact setIntegral_le_integral hφ_int (Filter.Eventually.of_forall fun _ => norm_nonneg _)
      _ = (max C0 0 * I1) * R ^ (-(M : ℤ)) := by ring
      _ ≤ C_M * R ^ (-(M : ℤ)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          dsimp [C_M]; linarith
  -- Compact Fourier support via Plancherel inner product identity
  have hζ_fsupp : ∀ ξ : Space 3, 1 ≤ ‖ξ‖ → fourierTransform (fun u => (ζ u : ℂ)) ξ = 0 := by
    intro ξ hξ
    let g_ξ : Space 3 → ℂ := fun u => φ_S u * ePhase (-inner ℝ u ξ)
    have hg_int : Integrable g_ξ volume := by
      refine (φ_S.integrable (μ := volume)).norm.mono'
        (φ_S.continuous.aestronglyMeasurable.mul
          (continuous_ePhase.comp (continuous_inner.comp (continuous_id.prodMk continuous_const)).neg).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun u => by simp [g_ξ, ePhase_norm])
    have hg_memLp2 : MemLp g_ξ 2 volume := by
      refine hφ_memLp2.norm.mono'
        (φ_S.continuous.aestronglyMeasurable.mul
          (continuous_ePhase.comp (continuous_inner.comp (continuous_id.prodMk continuous_const)).neg).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun u => by
          dsimp [g_ξ]; rw [norm_mul, ePhase_norm, mul_one])
    have hFg : ∀ η : Space 3, 𝓕 g_ξ η = η_S (η + ξ) := by
      intro η
      rw [← fourierTransform_eq_fourier_3d]
      have hrew : fourierTransform g_ξ η = fourierTransform (fun u => φ_S u) (η + ξ) := by
        unfold fourierTransform g_ξ
        refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
        dsimp only
        rw [mul_assoc, ← ePhase_add, inner_add_right]
        congr 2; ring
      rw [hrew, fourierTransform_eq_fourier_3d, hφ_fourier]
    have hrew_ft : fourierTransform (fun u => (ζ u : ℂ)) ξ =
        ∫ u : Space 3, starRingEnd ℂ (φ_S u) * g_ξ u := by
      unfold fourierTransform g_ξ ζ
      refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
      dsimp only
      have hnorm_sq : ((‖φ_S u‖ ^ 2 : ℝ) : ℂ) = starRingEnd ℂ (φ_S u) * φ_S u := by
        rw [Complex.conj_mul', Complex.ofReal_pow]
      rw [hnorm_sq]; ring
    rw [hrew_ft, ← integral_inner_fourier_3d (fun u => φ_S u) g_ξ
      (φ_S.integrable (μ := volume)) hφ_memLp2 hg_int hg_memLp2]
    refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun η => ?_)
    dsimp only
    have hφ_at : 𝓕 (fun u : Space 3 => φ_S u) η = η_S η := congr_fun hφ_fourier η
    rw [hφ_at, hFg]
    by_cases hη : (1 / 4 : ℝ) ≤ ‖η‖
    · rw [hη_supp η hη]; simp
    · push Not at hη
      have hsum : (1 / 4 : ℝ) ≤ ‖η + ξ‖ := by
        have htri := norm_sub_le (η + ξ) η
        rw [add_sub_cancel_left] at htri
        linarith
      rw [hη_supp (η + ξ) hsum]; simp
  exact ⟨ζ, hζ_nn, hζ_cd, hζ_int, hζ_mass, hζ_grad_int, hζ_tail, hζ_fsupp⟩

/-- Scaled mollifier `ζ_K(u) := K^{-3} ζ(K^{-1} u)`. -/
def zetaScaled (ζ : Space 3 → ℝ) (K : ℝ) (u : Space 3) : ℝ :=
  K ^ (-3 : ℤ) * ζ (K⁻¹ • u)

/-- Smoothed complement indicator `b_Ω(u) := 1 - ∫ y, ζ_K(u - y) * Ω.indicator 1 y`. -/
def bOmega (ζ : Space 3 → ℝ) (K : ℝ) (Ω : Set (Space 3)) (u : Space 3) : ℝ :=
  1 - ∫ y : Space 3, zetaScaled ζ K (u - y) * Ω.indicator (1 : Space 3 → ℝ) y

lemma zetaScaled_nonneg {ζ : Space 3 → ℝ} (hζ_nn : ∀ u, 0 ≤ ζ u) {K : ℝ} (hK : 0 < K) (u : Space 3) :
    0 ≤ zetaScaled ζ K u :=
  mul_nonneg (zpow_nonneg hK.le _) (hζ_nn _)

lemma zetaScaled_integrable {ζ : Space 3 → ℝ} (hζ_int : Integrable ζ volume) {K : ℝ} (hK : 0 < K) :
    Integrable (zetaScaled ζ K) volume := by
  unfold zetaScaled
  exact (hζ_int.comp_smul (inv_ne_zero hK.ne')).const_mul _

lemma zetaScaled_integral {ζ : Space 3 → ℝ} (hζ_mass : (∫ u : Space 3, ζ u) = 1)
    {K : ℝ} (hK : 0 < K) :
    (∫ u : Space 3, zetaScaled ζ K u) = 1 := by
  unfold zetaScaled
  rw [integral_const_mul, integral_comp_inv_smul_3d K hK ζ, hζ_mass, smul_eq_mul, mul_one]
  rw [zpow_neg, show (3 : ℤ) = ((3 : ℕ) : ℤ) from rfl, zpow_natCast, inv_mul_cancel₀ (pow_ne_zero 3 hK.ne')]

lemma bOmega_eq_sub_conv {ζ : Space 3 → ℝ} (K : ℝ) (Ω : Set (Space 3)) (u : Space 3) :
    bOmega ζ K Ω u = 1 - ∫ z : Space 3, zetaScaled ζ K z * Ω.indicator (1 : Space 3 → ℝ) (u - z) := by
  unfold bOmega
  congr 1
  have h := integral_sub_left_eq_self
    (fun y : Space 3 => zetaScaled ζ K y * Ω.indicator (1 : Space 3 → ℝ) (u - y)) volume u
  simpa [sub_sub_cancel] using h

lemma bOmega_mem_Icc {ζ : Space 3 → ℝ} (hζ_nn : ∀ u, 0 ≤ ζ u) (hζ_int : Integrable ζ volume)
    (hζ_mass : (∫ u : Space 3, ζ u) = 1) {K : ℝ} (hK : 0 < K)
    {Ω : Set (Space 3)} (hΩ_meas : MeasurableSet Ω) (u : Space 3) :
    0 ≤ bOmega ζ K Ω u ∧ bOmega ζ K Ω u ≤ 1 := by
  rw [bOmega_eq_sub_conv]
  have hz_int := zetaScaled_integrable hζ_int hK
  have hconv_nn : 0 ≤ ∫ z : Space 3, zetaScaled ζ K z * Ω.indicator (1 : Space 3 → ℝ) (u - z) := by
    refine integral_nonneg fun z => mul_nonneg (zetaScaled_nonneg hζ_nn hK z) ?_
    by_cases h : u - z ∈ Ω <;> simp [Set.indicator, h]
  have hconv_int : Integrable (fun z : Space 3 => zetaScaled ζ K z * Ω.indicator (1 : Space 3 → ℝ) (u - z)) volume := by
    have hmeas : AEStronglyMeasurable (fun z : Space 3 => Ω.indicator (1 : Space 3 → ℝ) (u - z)) volume :=
      (measurable_const.indicator hΩ_meas).comp (measurable_const.sub measurable_id) |>.aestronglyMeasurable
    refine hz_int.mono' (hz_int.aestronglyMeasurable.mul hmeas) (Filter.Eventually.of_forall fun z => ?_)
    rw [norm_mul, Real.norm_of_nonneg (zetaScaled_nonneg hζ_nn hK z)]
    by_cases h : u - z ∈ Ω <;> simp [Set.indicator, h, zetaScaled_nonneg hζ_nn hK z]
  have hconv_le1 : ∫ z : Space 3, zetaScaled ζ K z * Ω.indicator (1 : Space 3 → ℝ) (u - z) ≤ 1 := by
    calc ∫ z : Space 3, zetaScaled ζ K z * Ω.indicator (1 : Space 3 → ℝ) (u - z)
        ≤ ∫ z : Space 3, zetaScaled ζ K z := by
          refine integral_mono hconv_int hz_int fun z => ?_
          by_cases h : u - z ∈ Ω <;> simp [Set.indicator, h, zetaScaled_nonneg hζ_nn hK z]
      _ = 1 := zetaScaled_integral hζ_mass hK
  constructor <;> linarith

lemma bOmega_lipschitz {ζ : Space 3 → ℝ} (hζ_cd : ContDiff ℝ (∞ : WithTop ℕ∞) ζ)
    (hζ_int : Integrable ζ volume) (hζ_grad_int : Integrable (fun u : Space 3 => ‖fderiv ℝ ζ u‖) volume)
    {K : ℝ} (hK : 0 < K) {Ω : Set (Space 3)} (hΩ_meas : MeasurableSet Ω) (u v : Space 3) :
    |bOmega ζ K Ω u - bOmega ζ K Ω v| ≤ (∫ w : Space 3, ‖fderiv ℝ ζ w‖) * K⁻¹ * ‖u - v‖ := by
  have hz_int := zetaScaled_integrable hζ_int hK
  have hI_int : ∀ a : Space 3,
      Integrable (fun y : Space 3 => zetaScaled ζ K (a - y) * Ω.indicator (1 : Space 3 → ℝ) y) volume := by
    intro a
    have h1 : Integrable (fun y : Space 3 => zetaScaled ζ K (a - y)) volume :=
      hz_int.comp_sub_left a
    have hmeas : AEStronglyMeasurable (Ω.indicator (1 : Space 3 → ℝ)) volume :=
      (measurable_const.indicator hΩ_meas).aestronglyMeasurable
    refine h1.norm.mono' (h1.aestronglyMeasurable.mul hmeas) (Filter.Eventually.of_forall fun y => ?_)
    rw [norm_mul]
    by_cases h : y ∈ Ω <;> simp [Set.indicator, h]
  have hdiff : bOmega ζ K Ω u - bOmega ζ K Ω v =
      ∫ y : Space 3, (zetaScaled ζ K (v - y) - zetaScaled ζ K (u - y)) * Ω.indicator (1 : Space 3 → ℝ) y := by
    unfold bOmega
    rw [show (1 - ∫ y, zetaScaled ζ K (u - y) * Ω.indicator 1 y) -
            (1 - ∫ y, zetaScaled ζ K (v - y) * Ω.indicator 1 y) =
            (∫ y, zetaScaled ζ K (v - y) * Ω.indicator 1 y) -
            (∫ y, zetaScaled ζ K (u - y) * Ω.indicator 1 y) by ring]
    rw [← integral_sub (hI_int v) (hI_int u)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => by ring)
  -- Pointwise FTC bound for `|ζ_K(v - y) - ζ_K(u - y)|`
  have hz_cd : ContDiff ℝ (∞ : WithTop ℕ∞) (zetaScaled ζ K) :=
    contDiff_const.mul (hζ_cd.comp (contDiff_id.const_smul K⁻¹))
  have hfderiv_z : ∀ x : Space 3, ‖fderiv ℝ (zetaScaled ζ K) x‖ =
      K ^ (-4 : ℤ) * ‖fderiv ℝ ζ (K⁻¹ • x)‖ := by
    intro x
    have h1 : HasFDerivAt (fun w : Space 3 => K⁻¹ • w) (K⁻¹ • ContinuousLinearMap.id ℝ (Space 3)) x := by
      exact (hasFDerivAt_id x).const_smul K⁻¹
    have h2 : HasFDerivAt (zetaScaled ζ K)
        (K ^ (-3 : ℤ) • ((fderiv ℝ ζ (K⁻¹ • x)).comp (K⁻¹ • ContinuousLinearMap.id ℝ (Space 3)))) x :=
      ((hζ_cd.differentiable (by simp) (K⁻¹ • x)).hasFDerivAt.comp x h1).const_mul (K ^ (-3 : ℤ))
    have hfd : fderiv ℝ (zetaScaled ζ K) x = (K ^ (-4 : ℤ)) • fderiv ℝ ζ (K⁻¹ • x) := by
      rw [h2.fderiv]
      ext w
      change K ^ (-3 : ℤ) * fderiv ℝ ζ (K⁻¹ • x) (K⁻¹ • w) = K ^ (-4 : ℤ) * fderiv ℝ ζ (K⁻¹ • x) w
      rw [map_smul, smul_eq_mul]
      have hK4 : K ^ (-4 : ℤ) = K ^ (-3 : ℤ) * K⁻¹ := by
        rw [show (-4 : ℤ) = -3 + -1 by norm_num, zpow_add₀ hK.ne', zpow_neg_one]
      rw [hK4]; ring
    rw [hfd, norm_smul, Real.norm_of_nonneg (zpow_nonneg hK.le _)]
  have hftc : ∀ y : Space 3,
      |zetaScaled ζ K (v - y) - zetaScaled ζ K (u - y)| ≤
        (∫ t in (0 : ℝ)..1, ‖fderiv ℝ (zetaScaled ζ K) ((u - y) + t • (v - u))‖) * ‖u - v‖ := by
    intro y
    let γ : ℝ → Space 3 := fun t => (u - y) + t • (v - u)
    have hγ : ∀ t : ℝ, HasDerivAt γ (v - u) t := fun t => by
      have h1 : HasDerivAt (fun s : ℝ => s • (v - u)) (v - u) t := by
        simpa using (hasDerivAt_id t).smul_const (v - u)
      simpa [γ] using (hasDerivAt_const t (u - y)).fun_add h1
    have hF : ∀ t ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun s => zetaScaled ζ K (γ s))
          (fderiv ℝ (zetaScaled ζ K) (γ t) (v - u)) t := fun t _ =>
      (hz_cd.differentiable (by simp) (γ t)).hasFDerivAt.comp_hasDerivAt t (hγ t)
    have hcont_d : Continuous (fun t : ℝ => fderiv ℝ (zetaScaled ζ K) (γ t) (v - u)) :=
      ((hz_cd.continuous_fderiv (by simp)).comp
        (continuous_const.add (continuous_id.smul continuous_const))).clm_apply continuous_const
    have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hcont_d.intervalIntegrable 0 1)
    have hγ0 : γ 0 = u - y := by simp [γ]
    have hγ1 : γ 1 = v - y := by simp [γ]
    rw [hγ1, hγ0] at hsub
    rw [← hsub, ← Real.norm_eq_abs]
    calc ‖∫ t in (0 : ℝ)..1, fderiv ℝ (zetaScaled ζ K) (γ t) (v - u)‖
        ≤ ∫ t in (0 : ℝ)..1, ‖fderiv ℝ (zetaScaled ζ K) (γ t) (v - u)‖ :=
          intervalIntegral.norm_integral_le_integral_norm zero_le_one
      _ ≤ ∫ t in (0 : ℝ)..1, ‖fderiv ℝ (zetaScaled ζ K) (γ t)‖ * ‖u - v‖ := by
          refine intervalIntegral.integral_mono_on zero_le_one
            (hcont_d.norm.intervalIntegrable 0 1)
            ((((hz_cd.continuous_fderiv (by simp)).comp
              (continuous_const.add (continuous_id.smul continuous_const))).norm.mul continuous_const).intervalIntegrable 0 1)
            fun t _ => ?_
          have h1 := ContinuousLinearMap.le_opNorm (fderiv ℝ (zetaScaled ζ K) (γ t)) (v - u)
          rwa [norm_sub_rev] at h1
      _ = (∫ t in (0 : ℝ)..1, ‖fderiv ℝ (zetaScaled ζ K) (γ t)‖) * ‖u - v‖ :=
          intervalIntegral.integral_mul_const _ _
  -- Integrability of the joint `(y, t)` norm-gradient on `Space 3 × Ioc 0 1`
  have hgrad_z_int : Integrable (fun x : Space 3 => ‖fderiv ℝ (zetaScaled ζ K) x‖) volume := by
    simp_rw [hfderiv_z]
    exact (hζ_grad_int.comp_smul (inv_ne_zero hK.ne')).const_mul _
  have hgrad_z_integral : (∫ x : Space 3, ‖fderiv ℝ (zetaScaled ζ K) x‖) =
      (∫ w : Space 3, ‖fderiv ℝ ζ w‖) * K⁻¹ := by
    simp_rw [hfderiv_z]
    rw [integral_const_mul, integral_comp_inv_smul_3d K hK (fun w => ‖fderiv ℝ ζ w‖), smul_eq_mul]
    have hK_alg : K ^ (-4 : ℤ) * K ^ (3 : ℕ) = K⁻¹ := by
      rw [← zpow_natCast, ← zpow_add₀ hK.ne']; norm_num
    calc K ^ (-4 : ℤ) * (K ^ (3 : ℕ) * ∫ w : Space 3, ‖fderiv ℝ ζ w‖)
        = (K ^ (-4 : ℤ) * K ^ (3 : ℕ)) * ∫ w : Space 3, ‖fderiv ℝ ζ w‖ := by ring
      _ = (∫ w : Space 3, ‖fderiv ℝ ζ w‖) * K⁻¹ := by rw [hK_alg, mul_comm]
  have hprod_int : Integrable
      (fun p : Space 3 × ℝ => ‖fderiv ℝ (zetaScaled ζ K) ((u - p.1) + p.2 • (v - u))‖)
      (volume.prod (volume.restrict (Ioc (0 : ℝ) 1))) := by
    have hcont : Continuous (fun p : Space 3 × ℝ => ‖fderiv ℝ (zetaScaled ζ K) ((u - p.1) + p.2 • (v - u))‖) :=
      (hz_cd.continuous_fderiv (by simp)).norm.comp
        ((continuous_const.sub continuous_fst).add (continuous_snd.smul continuous_const))
    rw [integrable_prod_iff' hcont.aestronglyMeasurable]
    refine ⟨Filter.Eventually.of_forall fun t => ?_, ?_⟩
    · have hrew : (fun y : Space 3 => ‖fderiv ℝ (zetaScaled ζ K) ((u - y) + t • (v - u))‖) =
          fun y => ‖fderiv ℝ (zetaScaled ζ K) ((u + t • (v - u)) - y)‖ := by
        ext y; congr 2; abel
      rw [hrew]
      exact hgrad_z_int.comp_sub_left (u + t • (v - u))
    · have hconst : ∀ t : ℝ, (∫ y : Space 3, ‖‖fderiv ℝ (zetaScaled ζ K) ((u - y) + t • (v - u))‖‖) =
          ∫ x : Space 3, ‖fderiv ℝ (zetaScaled ζ K) x‖ := by
        intro t
        have hrew : (fun y : Space 3 => ‖‖fderiv ℝ (zetaScaled ζ K) ((u - y) + t • (v - u))‖‖) =
            fun y => ‖fderiv ℝ (zetaScaled ζ K) ((u + t • (v - u)) - y)‖ := by
          ext y; rw [Real.norm_of_nonneg (norm_nonneg _)]; congr 2; abel
        rw [hrew, integral_sub_left_eq_self (fun x => ‖fderiv ℝ (zetaScaled ζ K) x‖)]
      simp_rw [hconst]
      exact integrableOn_const (by simp)
  have hswap : (∫ y : Space 3, (∫ t in (0 : ℝ)..1, ‖fderiv ℝ (zetaScaled ζ K) ((u - y) + t • (v - u))‖)) =
      (∫ w : Space 3, ‖fderiv ℝ ζ w‖) * K⁻¹ := by
    simp_rw [intervalIntegral.integral_of_le zero_le_one]
    rw [integral_integral_swap hprod_int]
    have hinner : ∀ t : ℝ,
        (∫ y : Space 3, ‖fderiv ℝ (zetaScaled ζ K) ((u - y) + t • (v - u))‖) =
          (∫ w : Space 3, ‖fderiv ℝ ζ w‖) * K⁻¹ := by
      intro t
      have hrew : (fun y : Space 3 => ‖fderiv ℝ (zetaScaled ζ K) ((u - y) + t • (v - u))‖) =
          fun y => ‖fderiv ℝ (zetaScaled ζ K) ((u + t • (v - u)) - y)‖ := by
        ext y; congr 2; abel
      rw [hrew, integral_sub_left_eq_self (fun x => ‖fderiv ℝ (zetaScaled ζ K) x‖), hgrad_z_integral]
    simp_rw [hinner]
    rw [setIntegral_const, Measure.real_def, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one,
      ENNReal.toReal_one, one_smul]
  rw [hdiff, ← Real.norm_eq_abs]
  calc ‖∫ y : Space 3, (zetaScaled ζ K (v - y) - zetaScaled ζ K (u - y)) * Ω.indicator 1 y‖
      ≤ ∫ y : Space 3, ‖(zetaScaled ζ K (v - y) - zetaScaled ζ K (u - y)) * Ω.indicator 1 y‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ y : Space 3, (∫ t in (0 : ℝ)..1, ‖fderiv ℝ (zetaScaled ζ K) ((u - y) + t • (v - u))‖) * ‖u - v‖ := by
        refine integral_mono
          (((hI_int v).sub (hI_int u)).congr (Filter.Eventually.of_forall fun y => by
            change zetaScaled ζ K (v - y) * Ω.indicator 1 y - zetaScaled ζ K (u - y) * Ω.indicator 1 y =
              (zetaScaled ζ K (v - y) - zetaScaled ζ K (u - y)) * Ω.indicator 1 y
            ring)).norm
          (by
            have h1 := hprod_int.integral_prod_left
            simp_rw [intervalIntegral.integral_of_le zero_le_one]
            exact h1.mul_const ‖u - v‖)
          fun y => ?_
        rw [norm_mul, Real.norm_eq_abs]
        have hind : ‖Ω.indicator (1 : Space 3 → ℝ) y‖ ≤ 1 := by
          by_cases h : y ∈ Ω <;> simp [Set.indicator, h]
        calc |zetaScaled ζ K (v - y) - zetaScaled ζ K (u - y)| * ‖Ω.indicator 1 y‖
            ≤ |zetaScaled ζ K (v - y) - zetaScaled ζ K (u - y)| * 1 :=
              mul_le_mul_of_nonneg_left hind (abs_nonneg _)
          _ = |zetaScaled ζ K (v - y) - zetaScaled ζ K (u - y)| := mul_one _
          _ ≤ (∫ t in (0 : ℝ)..1, ‖fderiv ℝ (zetaScaled ζ K) ((u - y) + t • (v - u))‖) * ‖u - v‖ := hftc y
    _ = (∫ y : Space 3, ∫ t in (0 : ℝ)..1, ‖fderiv ℝ (zetaScaled ζ K) ((u - y) + t • (v - u))‖) * ‖u - v‖ :=
        integral_mul_const _ _
    _ = (∫ w : Space 3, ‖fderiv ℝ ζ w‖) * K⁻¹ * ‖u - v‖ := by rw [hswap]

lemma bOmega_le_tail_of_ball_subset {ζ : Space 3 → ℝ} (hζ_nn : ∀ u, 0 ≤ ζ u)
    (hζ_int : Integrable ζ volume) (hζ_mass : (∫ u : Space 3, ζ u) = 1)
    {M : ℕ} {C_M : ℝ}
    (hζ_tail : ∀ R : ℝ, 1 ≤ R → ∫ u in {u : Space 3 | R ≤ ‖u‖}, ζ u ≤ C_M * R ^ (-(M : ℤ)))
    {K R : ℝ} (hK : 0 < K) (hRK : K ≤ R)
    {Ω : Set (Space 3)} (hΩ_meas : MeasurableSet Ω) {u : Space 3}
    (hball : Metric.closedBall u R ⊆ Ω) :
    bOmega ζ K Ω u ≤ C_M * (R / K) ^ (-(M : ℤ)) := by
  have hz_int := zetaScaled_integrable hζ_int hK
  rw [bOmega_eq_sub_conv, ← zetaScaled_integral hζ_mass hK]
  have hconv_int : Integrable (fun z : Space 3 => zetaScaled ζ K z * Ω.indicator (1 : Space 3 → ℝ) (u - z)) volume := by
    have hmeas : AEStronglyMeasurable (fun z : Space 3 => Ω.indicator (1 : Space 3 → ℝ) (u - z)) volume :=
      (measurable_const.indicator hΩ_meas).comp (measurable_const.sub measurable_id) |>.aestronglyMeasurable
    refine hz_int.mono' (hz_int.aestronglyMeasurable.mul hmeas) (Filter.Eventually.of_forall fun z => ?_)
    rw [norm_mul, Real.norm_of_nonneg (zetaScaled_nonneg hζ_nn hK z)]
    by_cases h : u - z ∈ Ω <;> simp [Set.indicator, h, zetaScaled_nonneg hζ_nn hK z]
  rw [← integral_sub hz_int hconv_int]
  let S : Set (Space 3) := {z : Space 3 | R ≤ ‖z‖}
  have hS_meas : MeasurableSet S := (isClosed_le continuous_const continuous_norm).measurableSet
  have hpt : ∀ z : Space 3,
      zetaScaled ζ K z - zetaScaled ζ K z * Ω.indicator (1 : Space 3 → ℝ) (u - z) ≤
        S.indicator (zetaScaled ζ K) z := by
    intro z
    by_cases hz : R ≤ ‖z‖
    · have hzS : z ∈ S := hz
      rw [Set.indicator_of_mem hzS]
      have hnn : 0 ≤ zetaScaled ζ K z * Ω.indicator (1 : Space 3 → ℝ) (u - z) := by
        refine mul_nonneg (zetaScaled_nonneg hζ_nn hK z) ?_
        by_cases h : u - z ∈ Ω <;> simp [Set.indicator, h]
      linarith
    · push Not at hz
      have hmem : u - z ∈ Ω := hball (by
        rw [Metric.mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg]; exact hz.le)
      have hzS : z ∉ S := fun h => not_lt_of_ge h hz
      simp [Set.indicator_of_mem hmem, Set.indicator_of_notMem hzS]
  calc ∫ z : Space 3, (zetaScaled ζ K z - zetaScaled ζ K z * Ω.indicator (1 : Space 3 → ℝ) (u - z))
      ≤ ∫ z : Space 3, S.indicator (zetaScaled ζ K) z :=
        integral_mono (hz_int.sub hconv_int) (hz_int.indicator hS_meas) hpt
    _ = ∫ z in S, zetaScaled ζ K z := integral_indicator hS_meas
    _ = ∫ w in {w : Space 3 | R / K ≤ ‖w‖}, ζ w := by
        let S' : Set (Space 3) := {w : Space 3 | R / K ≤ ‖w‖}
        have hS'_meas : MeasurableSet S' := (isClosed_le continuous_const continuous_norm).measurableSet
        rw [← integral_indicator hS_meas, ← integral_indicator hS'_meas]
        have hrew : S.indicator (zetaScaled ζ K) =
            fun z => K ^ (-3 : ℤ) * S'.indicator ζ (K⁻¹ • z) := by
          ext z
          have hiff : z ∈ S ↔ K⁻¹ • z ∈ S' := by
            simp only [S, S', Set.mem_ofPred_eq, norm_smul, Real.norm_eq_abs,
              abs_of_pos (inv_pos.2 hK), div_eq_inv_mul]
            exact ⟨fun h => mul_le_mul_of_nonneg_left h (inv_pos.2 hK).le,
              fun h => by
                have := mul_le_mul_of_nonneg_left h hK.le
                rwa [mul_inv_cancel_left₀ hK.ne', mul_inv_cancel_left₀ hK.ne'] at this⟩
          by_cases h : z ∈ S
          · rw [Set.indicator_of_mem h, Set.indicator_of_mem (hiff.mp h)]; rfl
          · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (mt hiff.mpr h), mul_zero]
        rw [hrew, integral_const_mul, integral_comp_inv_smul_3d K hK (S'.indicator ζ), smul_eq_mul,
          ← mul_assoc]
        have hK1 : K ^ (-3 : ℤ) * K ^ (3 : ℕ) = 1 := by
          rw [zpow_neg, show (3 : ℤ) = ((3 : ℕ) : ℤ) from rfl, zpow_natCast,
            inv_mul_cancel₀ (pow_ne_zero 3 hK.ne')]
        rw [hK1, one_mul]
    _ ≤ C_M * (R / K) ^ (-(M : ℤ)) :=
        hζ_tail (R / K) ((one_le_div hK).2 hRK)

lemma one_sub_bOmega_le_tail_of_disjoint {ζ : Space 3 → ℝ} (hζ_nn : ∀ u, 0 ≤ ζ u)
    (hζ_int : Integrable ζ volume)
    {M : ℕ} {C_M : ℝ}
    (hζ_tail : ∀ R : ℝ, 1 ≤ R → ∫ u in {u : Space 3 | R ≤ ‖u‖}, ζ u ≤ C_M * R ^ (-(M : ℤ)))
    {K R : ℝ} (hK : 0 < K) (hRK : K ≤ R)
    {Ω : Set (Space 3)} (hΩ_meas : MeasurableSet Ω) {u : Space 3}
    (hdisj : Disjoint (Metric.closedBall u R) Ω) :
    1 - bOmega ζ K Ω u ≤ C_M * (R / K) ^ (-(M : ℤ)) := by
  have hz_int := zetaScaled_integrable hζ_int hK
  rw [bOmega_eq_sub_conv, sub_sub_cancel]
  have hconv_int : Integrable (fun z : Space 3 => zetaScaled ζ K z * Ω.indicator (1 : Space 3 → ℝ) (u - z)) volume := by
    have hmeas : AEStronglyMeasurable (fun z : Space 3 => Ω.indicator (1 : Space 3 → ℝ) (u - z)) volume :=
      (measurable_const.indicator hΩ_meas).comp (measurable_const.sub measurable_id) |>.aestronglyMeasurable
    refine hz_int.mono' (hz_int.aestronglyMeasurable.mul hmeas) (Filter.Eventually.of_forall fun z => ?_)
    rw [norm_mul, Real.norm_of_nonneg (zetaScaled_nonneg hζ_nn hK z)]
    by_cases h : u - z ∈ Ω <;> simp [Set.indicator, h, zetaScaled_nonneg hζ_nn hK z]
  let S : Set (Space 3) := {z : Space 3 | R ≤ ‖z‖}
  have hS_meas : MeasurableSet S := (isClosed_le continuous_const continuous_norm).measurableSet
  have hpt : ∀ z : Space 3,
      zetaScaled ζ K z * Ω.indicator (1 : Space 3 → ℝ) (u - z) ≤ S.indicator (zetaScaled ζ K) z := by
    intro z
    by_cases hz : R ≤ ‖z‖
    · rw [Set.indicator_of_mem (s := S) hz]
      by_cases h : u - z ∈ Ω <;> simp [Set.indicator, h, zetaScaled_nonneg hζ_nn hK z]
    · push Not at hz
      have hmem : u - z ∈ Metric.closedBall u R := by
        rw [Metric.mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg]; exact hz.le
      have hnot : u - z ∉ Ω := Set.disjoint_left.1 hdisj hmem
      have hzS : z ∉ S := fun h => not_lt_of_ge h hz
      simp [Set.indicator_of_notMem hnot, Set.indicator_of_notMem hzS]
  calc ∫ z : Space 3, zetaScaled ζ K z * Ω.indicator (1 : Space 3 → ℝ) (u - z)
      ≤ ∫ z : Space 3, S.indicator (zetaScaled ζ K) z :=
        integral_mono hconv_int (hz_int.indicator hS_meas) hpt
    _ = ∫ z in S, zetaScaled ζ K z := integral_indicator hS_meas
    _ = ∫ w in {w : Space 3 | R / K ≤ ‖w‖}, ζ w := by
        let S' : Set (Space 3) := {w : Space 3 | R / K ≤ ‖w‖}
        have hS'_meas : MeasurableSet S' := (isClosed_le continuous_const continuous_norm).measurableSet
        rw [← integral_indicator hS_meas, ← integral_indicator hS'_meas]
        have hrew : S.indicator (zetaScaled ζ K) =
            fun z => K ^ (-3 : ℤ) * S'.indicator ζ (K⁻¹ • z) := by
          ext z
          have hiff : z ∈ S ↔ K⁻¹ • z ∈ S' := by
            simp only [S, S', Set.mem_ofPred_eq, norm_smul, Real.norm_eq_abs,
              abs_of_pos (inv_pos.2 hK), div_eq_inv_mul]
            exact ⟨fun h => mul_le_mul_of_nonneg_left h (inv_pos.2 hK).le,
              fun h => by
                have := mul_le_mul_of_nonneg_left h hK.le
                rwa [mul_inv_cancel_left₀ hK.ne', mul_inv_cancel_left₀ hK.ne'] at this⟩
          by_cases h : z ∈ S
          · rw [Set.indicator_of_mem h, Set.indicator_of_mem (hiff.mp h)]; rfl
          · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (mt hiff.mpr h), mul_zero]
        rw [hrew, integral_const_mul, integral_comp_inv_smul_3d K hK (S'.indicator ζ), smul_eq_mul,
          ← mul_assoc]
        have hK1 : K ^ (-3 : ℤ) * K ^ (3 : ℕ) = 1 := by
          rw [zpow_neg, show (3 : ℤ) = ((3 : ℕ) : ℤ) from rfl, zpow_natCast,
            inv_mul_cancel₀ (pow_ne_zero 3 hK.ne')]
        rw [hK1, one_mul]
    _ ≤ C_M * (R / K) ^ (-(M : ℤ)) :=
        hζ_tail (R / K) ((one_le_div hK).2 hRK)

/-! ### 2. Block 2: Hemisphere Chart Coordinates and `sphere_hemisphere_integral` -/

/-- Jacobian factor `J_A(ρ, w) = ρ^{-2} (1 - ‖w‖² / (A ρ)²)^{-1/2}` on the hemisphere chart. -/
def J_A (A ρ : ℝ) (w : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ρ ^ (-2 : ℤ) * (1 - ‖w‖ ^ 2 / (A * ρ) ^ 2) ^ (-(1 / 2 : ℝ))

/-- Inverse hemisphere chart `ω_chart(A, ρ, θ, e₁, e₂, w) ∈ 𝕊²`. -/
def ω_chart (A ρ : ℝ) (θ e₁ e₂ : Space 3) (w : EuclideanSpace ℝ (Fin 2)) : Space 3 :=
  Real.sqrt (1 - ‖w‖ ^ 2 / (A * ρ) ^ 2) • θ + (A * ρ)⁻¹ • (w 0 • e₁ + w 1 • e₂)

/-- 2D polar coordinates on `Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R` (`R > 0`)
for any continuous function `G : EuclideanSpace ℝ (Fin 2) → ℂ`. -/
lemma integral_ball_polar_2d {R : ℝ} (hR : 0 < R)
    (G : EuclideanSpace ℝ (Fin 2) → ℂ)
    (hG : ContinuousOn G (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R)) :
    (∫ w in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R, G w) =
      ∫ r in (0 : ℝ)..R, (r : ℂ) *
        ∫ φ in (0 : ℝ)..(2 * Real.pi),
          G (WithLp.toLp 2 ![r * Real.cos φ, r * Real.sin φ]) := by
  let toL2 : (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
  have hmp_toL2 : MeasurePreserving toL2 volume volume := PiLp.volume_preserving_toLp (Fin 2)
  have hemb_toL2 : MeasurableEmbedding toL2 := (PiLp.homeomorph 2 (fun _ : Fin 2 => ℝ)).symm.measurableEmbedding
  let B2 : Set (Fin 2 → ℝ) := {x : Fin 2 → ℝ | x 0 ^ 2 + x 1 ^ 2 < R ^ 2}
  have hpre_B2 : toL2 ⁻¹' Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R = B2 := by
    ext x
    simp only [Set.mem_preimage, Metric.mem_ball, dist_zero_right, B2, Set.mem_ofPred_eq]
    have hnorm_sq : ‖toL2 x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [toL2, Real.norm_eq_abs, sq_abs]
    constructor
    · intro h; rw [← hnorm_sq]; exact sq_lt_sq' (by linarith [norm_nonneg (toL2 x)]) h
    · intro h; rw [← hnorm_sq] at h; nlinarith [norm_nonneg (toL2 x)]
  have hstep_pull : (∫ w in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R, G w) =
      ∫ x in B2, G (toL2 x) := by
    have h1 := hmp_toL2.setIntegral_preimage_emb hemb_toL2 G
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R)
    rw [hpre_B2] at h1
    exact h1.symm
  rw [hstep_pull]
  -- Define polar map `Φ : (Fin 2 → ℝ) → (Fin 2 → ℝ)` on `Box = (0, R) × (0, 2π)`
  let Φ : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun p => ![p 0 * Real.cos (p 1), p 0 * Real.sin (p 1)]
  let Box : Set (Fin 2 → ℝ) := Set.univ.pi ![Ioo (0 : ℝ) R, Ioo (0 : ℝ) (2 * Real.pi)]
  have hBox_meas : MeasurableSet Box :=
    MeasurableSet.univ_pi fun i => by fin_cases i <;> exact measurableSet_Ioo
  let M : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ := fun p =>
    !![Real.cos (p 1), -p 0 * Real.sin (p 1);
       Real.sin (p 1),  p 0 * Real.cos (p 1)]
  have hΦ_fderiv : ∀ p ∈ Box,
      HasFDerivWithinAt Φ ((M p).mulVecLin.toContinuousLinearMap) Box p := by
    intro p _
    let L_i : Fin 2 → (Fin 2 → ℝ) →L[ℝ] ℝ := fun i =>
      (ContinuousLinearMap.proj (R := ℝ) i).comp ((M p).mulVecLin.toContinuousLinearMap)
    have hpi : HasFDerivAt Φ (ContinuousLinearMap.pi L_i) p := by
      refine (hasFDerivAt_pi (𝕜 := ℝ) (φ := fun (i : Fin 2) (q : Fin 2 → ℝ) => Φ q i) (φ' := L_i)).2 (fun i => ?_)
      fin_cases i
      · have h0 : HasFDerivAt (fun q : Fin 2 → ℝ => q 0) (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) (0 : Fin 2)) p :=
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) (0 : Fin 2)).hasFDerivAt
        have h1 : HasFDerivAt (fun q : Fin 2 → ℝ => q 1) (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) (1 : Fin 2)) p :=
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) (1 : Fin 2)).hasFDerivAt
        have hcos : HasFDerivAt (fun q : Fin 2 → ℝ => Real.cos (q 1))
            ((-Real.sin (p 1)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) (1 : Fin 2)) p := by
          have hc := (Real.hasDerivAt_cos (p 1)).comp_hasFDerivAt p h1
          exact hc
        have hmul := h0.mul hcos
        have hfeq : (fun q : Fin 2 → ℝ => Φ q 0) = (fun q => q 0) * (fun q => Real.cos (q 1)) := by
          ext q; simp [Φ]
        have hleq : L_i 0 = p 0 • ((-Real.sin (p 1)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) (1 : Fin 2)) +
            Real.cos (p 1) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) (0 : Fin 2) := by
          ext v; simp [L_i, M, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
        change HasFDerivAt (fun q => Φ q 0) (L_i 0) p
        rw [hfeq, hleq]; exact hmul
      · have h0 : HasFDerivAt (fun q : Fin 2 → ℝ => q 0) (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) (0 : Fin 2)) p :=
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) (0 : Fin 2)).hasFDerivAt
        have h1 : HasFDerivAt (fun q : Fin 2 → ℝ => q 1) (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) (1 : Fin 2)) p :=
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) (1 : Fin 2)).hasFDerivAt
        have hsin : HasFDerivAt (fun q : Fin 2 → ℝ => Real.sin (q 1))
            ((Real.cos (p 1)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) (1 : Fin 2)) p := by
          have hs := (Real.hasDerivAt_sin (p 1)).comp_hasFDerivAt p h1
          exact hs
        have hmul := h0.mul hsin
        have hfeq : (fun q : Fin 2 → ℝ => Φ q 1) = (fun q => q 0) * (fun q => Real.sin (q 1)) := by
          ext q; simp [Φ]
        have hleq : L_i 1 = p 0 • ((Real.cos (p 1)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) (1 : Fin 2)) +
            Real.sin (p 1) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) (0 : Fin 2) := by
          ext v; simp [L_i, M, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
        change HasFDerivAt (fun q => Φ q 1) (L_i 1) p
        rw [hfeq, hleq]; exact hmul
    convert hpi.hasFDerivWithinAt using 1
    ext v i; rfl
  have hdet : ∀ p ∈ Box, |(((M p).mulVecLin).toContinuousLinearMap).det| = p 0 := by
    intro p hp
    have hp0 : 0 < p 0 := (hp 0 (Set.mem_univ _)).1
    have hd : (((M p).mulVecLin).toContinuousLinearMap).det = (M p).det := by
      change LinearMap.det (Matrix.toLin' (M p)) = (M p).det
      exact LinearMap.det_toLin' (M p)
    rw [hd]
    have hcalc : (M p).det = p 0 := by
      rw [Matrix.det_fin_two]
      simp only [M, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      have htr := Real.cos_sq_add_sin_sq (p 1)
      calc Real.cos (p 1) * (p 0 * Real.cos (p 1)) - -(p 0) * Real.sin (p 1) * Real.sin (p 1)
          = p 0 * (Real.cos (p 1) ^ 2 + Real.sin (p 1) ^ 2) := by ring
        _ = p 0 := by rw [htr, mul_one]
    rw [hcalc, abs_of_pos hp0]
  have hΦ_inj : Set.InjOn Φ Box := by
    intro p hp q hq hpq
    have hp0 : 0 < p 0 := (hp 0 (Set.mem_univ _)).1
    have hq0 : 0 < q 0 := (hq 0 (Set.mem_univ _)).1
    have hp1 : 0 < p 1 ∧ p 1 < 2 * Real.pi := hp 1 (Set.mem_univ _)
    have hq1 : 0 < q 1 ∧ q 1 < 2 * Real.pi := hq 1 (Set.mem_univ _)
    have hc : p 0 * Real.cos (p 1) = q 0 * Real.cos (q 1) := congr_fun hpq 0
    have hs : p 0 * Real.sin (p 1) = q 0 * Real.sin (q 1) := congr_fun hpq 1
    have hr_sq : p 0 ^ 2 = q 0 ^ 2 := by
      have h1 : (p 0 * Real.cos (p 1)) ^ 2 + (p 0 * Real.sin (p 1)) ^ 2 = p 0 ^ 2 := by
        calc _ = p 0 ^ 2 * (Real.cos (p 1) ^ 2 + Real.sin (p 1) ^ 2) := by ring
          _ = p 0 ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
      have h2 : (q 0 * Real.cos (q 1)) ^ 2 + (q 0 * Real.sin (q 1)) ^ 2 = q 0 ^ 2 := by
        calc _ = q 0 ^ 2 * (Real.cos (q 1) ^ 2 + Real.sin (q 1) ^ 2) := by ring
          _ = q 0 ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
      rw [← h1, ← h2, hc, hs]
    have hr_eq : p 0 = q 0 := by nlinarith
    have hcos_eq : Real.cos (p 1) = Real.cos (q 1) := mul_left_cancel₀ hp0.ne' (by rw [hc, hr_eq])
    have hsin_eq : Real.sin (p 1) = Real.sin (q 1) := mul_left_cancel₀ hp0.ne' (by rw [hs, hr_eq])
    have hφ_eq : p 1 = q 1 := by
      rcases lt_trichotomy (p 1) Real.pi with hp_lt | hp_eq | hp_gt
      · have hsin_p : 0 < Real.sin (p 1) := Real.sin_pos_of_pos_of_lt_pi hp1.1 hp_lt
        have hq_lt : q 1 < Real.pi := by
          by_contra hge; push Not at hge
          have hsin_q : Real.sin (q 1) ≤ 0 := by
            have h1 : Real.sin (q 1 - Real.pi) = -Real.sin (q 1) := Real.sin_sub_pi (q 1)
            have h2 : 0 ≤ Real.sin (q 1 - Real.pi) :=
              Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [hq1.2])
            linarith
          linarith
        exact Real.injOn_cos ⟨hp1.1.le, hp_lt.le⟩ ⟨hq1.1.le, hq_lt.le⟩ hcos_eq
      · have hsin_q : Real.sin (q 1) = 0 := by rw [← hsin_eq, hp_eq, Real.sin_pi]
        have hcos_q : Real.cos (q 1) = -1 := by rw [← hcos_eq, hp_eq, Real.cos_pi]
        rcases lt_trichotomy (q 1) Real.pi with hq_lt | hq_eq | hq_gt
        · exfalso; linarith [Real.sin_pos_of_pos_of_lt_pi hq1.1 hq_lt]
        · rw [hp_eq, hq_eq]
        · exfalso
          have hneg : Real.sin (q 1) < 0 := by
            have h1 : Real.sin (q 1 - Real.pi) = -Real.sin (q 1) := Real.sin_sub_pi (q 1)
            have h2 : 0 < Real.sin (q 1 - Real.pi) :=
              Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hq1.2])
            linarith
          linarith
      · have hsin_p : Real.sin (p 1) < 0 := by
          have h1 : Real.sin (p 1 - Real.pi) = -Real.sin (p 1) := Real.sin_sub_pi (p 1)
          have h2 : 0 < Real.sin (p 1 - Real.pi) :=
            Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hp1.2])
          linarith
        have hq_gt : Real.pi < q 1 := by
          by_contra hle; push Not at hle
          have hsin_q : 0 ≤ Real.sin (q 1) := Real.sin_nonneg_of_nonneg_of_le_pi hq1.1.le hle
          linarith
        have hcos2 : Real.cos (2 * Real.pi - p 1) = Real.cos (2 * Real.pi - q 1) := by
          rw [Real.cos_two_pi_sub, Real.cos_two_pi_sub, hcos_eq]
        have hsub := Real.injOn_cos
          ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hcos2
        linarith
    ext i; fin_cases i
    · exact hr_eq
    · exact hφ_eq
  have hΦ_img_ae : (Φ '' Box : Set (Fin 2 → ℝ)) =ᵐ[volume] B2 := by
    have hsub : Φ '' Box ⊆ B2 := by
      rintro _ ⟨p, hp, rfl⟩
      have hp0 : 0 < p 0 ∧ p 0 < R := hp 0 (Set.mem_univ _)
      simp only [B2, Set.mem_ofPred_eq, Φ, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      have hsq : (p 0 * Real.cos (p 1)) ^ 2 + (p 0 * Real.sin (p 1)) ^ 2 = p 0 ^ 2 := by
        calc _ = p 0 ^ 2 * (Real.cos (p 1) ^ 2 + Real.sin (p 1) ^ 2) := by ring
          _ = p 0 ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
      rw [hsq]
      nlinarith
    have hdiff_sub : B2 \ (Φ '' Box) ⊆ {x : Fin 2 → ℝ | x 1 = 0} := by
      intro x ⟨hxB, hxnot⟩
      by_contra hx1
      apply hxnot
      let r : ℝ := Real.sqrt (x 0 ^ 2 + x 1 ^ 2)
      have hr_sq : r ^ 2 = x 0 ^ 2 + x 1 ^ 2 := Real.sq_sqrt (by positivity)
      have hr_pos : 0 < r := Real.sqrt_pos.2 (by
        have : 0 < x 1 ^ 2 := sq_pos_of_ne_zero hx1
        linarith [sq_nonneg (x 0)])
      have hr_lt : r < R := by
        have hxB' : x 0 ^ 2 + x 1 ^ 2 < R ^ 2 := hxB
        nlinarith
      have hdiv_le : |x 0 / r| ≤ 1 := by
        rw [abs_div, abs_of_pos hr_pos, div_le_one hr_pos]
        nlinarith [sq_nonneg (x 1), sq_abs (x 0)]
      have hdiv_mem : x 0 / r ∈ Icc (-1 : ℝ) 1 := abs_le.1 hdiv_le
      have hdiv_lt : |x 0 / r| < 1 := by
        rw [abs_div, abs_of_pos hr_pos, div_lt_one hr_pos]
        have : 0 < x 1 ^ 2 := sq_pos_of_ne_zero hx1
        nlinarith [sq_abs (x 0)]
      let α : ℝ := Real.arccos (x 0 / r)
      have hα_pos : 0 < α := by
        rw [Real.arccos_pos]; linarith [(abs_lt.1 hdiv_lt).2]
      have hα_lt : α < Real.pi := by
        rw [Real.arccos_lt_pi]; linarith [(abs_lt.1 hdiv_lt).1]
      have hcos_α : Real.cos α = x 0 / r := Real.cos_arccos hdiv_mem.1 hdiv_mem.2
      have hsin_α : Real.sin α = |x 1| / r := by
        have hsin_nn : 0 ≤ Real.sin α := Real.sin_nonneg_of_nonneg_of_le_pi hα_pos.le hα_lt.le
        have hsq : Real.sin α ^ 2 = (|x 1| / r) ^ 2 := by
          rw [Real.sin_sq, hcos_α, div_pow, div_pow, sq_abs, one_sub_div (pow_ne_zero 2 hr_pos.ne'), hr_sq]
          ring
        nlinarith [div_nonneg (abs_nonneg (x 1)) hr_pos.le]
      rcases lt_or_gt_of_ne hx1 with hx1_neg | hx1_pos
      · refine ⟨![r, 2 * Real.pi - α], ?_, ?_⟩
        · intro i _; fin_cases i
          · change r ∈ Ioo 0 R; exact ⟨hr_pos, hr_lt⟩
          · change 2 * Real.pi - α ∈ Ioo 0 (2 * Real.pi)
            exact ⟨by linarith [hα_lt, Real.pi_pos], by linarith [hα_pos]⟩
        · ext i; fin_cases i
          · simp only [Φ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
              Real.cos_two_pi_sub, hcos_α]
            exact mul_div_cancel₀ (x 0) hr_pos.ne'
          · change Φ ![r, 2 * Real.pi - α] 1 = x 1
            simp only [Φ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
              Real.sin_two_pi_sub, hsin_α, abs_of_neg hx1_neg]
            field_simp [hr_pos.ne']
      · refine ⟨![r, α], ?_, ?_⟩
        · intro i _; fin_cases i
          · change r ∈ Ioo 0 R; exact ⟨hr_pos, hr_lt⟩
          · change α ∈ Ioo 0 (2 * Real.pi)
            exact ⟨hα_pos, by linarith [hα_lt, Real.pi_pos]⟩
        · ext i; fin_cases i
          · simp only [Φ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, hcos_α]
            exact mul_div_cancel₀ (x 0) hr_pos.ne'
          · change Φ ![r, α] 1 = x 1
            simp only [Φ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
              hsin_α, abs_of_pos hx1_pos]
            exact mul_div_cancel₀ (x 1) hr_pos.ne'
    have hline_null : volume ({x : Fin 2 → ℝ | x 1 = 0} : Set (Fin 2 → ℝ)) = 0 := by
      have hker : ({x : Fin 2 → ℝ | x 1 = 0} : Set (Fin 2 → ℝ)) =
          (LinearMap.ker (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1) : Set (Fin 2 → ℝ)) := by
        ext x; simp
      rw [hker]
      refine Measure.addHaar_submodule volume _ ?_
      intro htop
      have hmem : (Pi.single 1 (1 : ℝ) : Fin 2 → ℝ) ∈
          LinearMap.ker (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1) := by
        rw [htop]; trivial
      simp at hmem
    exact MeasureTheory.ae_eq_set.2 ⟨by simp [Set.sdiff_eq_empty.2 hsub],
      measure_mono_null hdiff_sub hline_null⟩
  rw [← setIntegral_congr_set hΦ_img_ae,
    integral_image_eq_integral_abs_det_fderiv_smul volume hBox_meas hΦ_fderiv hΦ_inj (fun x => G (toL2 x))]
  have hcongr : ∀ p ∈ Box,
      |(((M p).mulVecLin).toContinuousLinearMap).det| • G (toL2 (Φ p)) =
      ((p 0 : ℝ) : ℂ) * G (WithLp.toLp 2 ![p 0 * Real.cos (p 1), p 0 * Real.sin (p 1)]) := by
    intro p hp
    rw [hdet p hp, Complex.real_smul]
    rfl
  rw [setIntegral_congr_fun hBox_meas hcongr]
  -- Factor `Box = Ioo 0 R ×ˢ Ioo 0 (2π)` via `e2 : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ`
  let e2 : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ :=
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 => ℝ) 0).trans
      (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) (MeasurableEquiv.funUnique (Fin 1) ℝ))
  have hmp_e2 : MeasurePreserving e2 volume (volume.prod volume) :=
    (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 2 => ℝ) 0).trans
      (MeasurePreserving.prod (MeasurePreserving.id _) (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ))
  have hpre_box : e2 ⁻¹' (Ioo (0 : ℝ) R ×ˢ Ioo (0 : ℝ) (2 * Real.pi)) = Box := by
    ext p
    simp only [Set.mem_preimage, Set.mem_prod, Box, Set.mem_univ_pi]
    constructor
    · rintro ⟨h0, h1⟩ i; fin_cases i
      · exact h0
      · exact h1
    · intro h; exact ⟨h 0, h 1⟩
  let F2 : ℝ × ℝ → ℂ := fun z =>
    (z.1 : ℂ) * G (WithLp.toLp 2 ![z.1 * Real.cos z.2, z.1 * Real.sin z.2])
  have hrew : (∫ p in Box, ((p 0 : ℝ) : ℂ) *
      G (WithLp.toLp 2 ![p 0 * Real.cos (p 1), p 0 * Real.sin (p 1)])) =
      ∫ z in Ioo (0 : ℝ) R ×ˢ Ioo (0 : ℝ) (2 * Real.pi), F2 z := by
    have h1 := hmp_e2.setIntegral_preimage_emb e2.measurableEmbedding F2
      (Ioo (0 : ℝ) R ×ˢ Ioo (0 : ℝ) (2 * Real.pi))
    rw [hpre_box] at h1
    exact h1
  rw [hrew]
  change (∫ z : ℝ × ℝ, F2 z ∂((volume.prod volume).restrict (Ioo (0 : ℝ) R ×ˢ Ioo (0 : ℝ) (2 * Real.pi)))) = _
  rw [← Measure.prod_restrict]
  have hF2_cont : ContinuousOn F2 (Icc (0 : ℝ) R ×ˢ Icc (0 : ℝ) (2 * Real.pi)) := by
    have hmap_cont : Continuous (fun z : ℝ × ℝ =>
        WithLp.toLp 2 ![z.1 * Real.cos z.2, z.1 * Real.sin z.2]) :=
      (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
        fin_cases i
        · exact continuous_fst.mul (Real.continuous_cos.comp continuous_snd)
        · exact continuous_fst.mul (Real.continuous_sin.comp continuous_snd))
    have hmaps : Set.MapsTo (fun z : ℝ × ℝ => WithLp.toLp 2 ![z.1 * Real.cos z.2, z.1 * Real.sin z.2])
        (Icc (0 : ℝ) R ×ˢ Icc (0 : ℝ) (2 * Real.pi))
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R) := by
      intro z hz
      rw [Metric.mem_closedBall, dist_zero_right]
      have hsq : ‖WithLp.toLp 2 ![z.1 * Real.cos z.2, z.1 * Real.sin z.2]‖ ^ 2 = z.1 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one]
        calc (z.1 * Real.cos z.2) ^ 2 + (z.1 * Real.sin z.2) ^ 2
            = z.1 ^ 2 * (Real.cos z.2 ^ 2 + Real.sin z.2 ^ 2) := by ring
          _ = z.1 ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
      nlinarith [norm_nonneg (WithLp.toLp 2 ![z.1 * Real.cos z.2, z.1 * Real.sin z.2]), hz.1.1, hz.1.2]
    exact (Complex.continuous_ofReal.comp continuous_fst).continuousOn.mul
      (hG.comp hmap_cont.continuousOn hmaps)
  have hF2_int : Integrable F2 ((volume.restrict (Ioo (0 : ℝ) R)).prod (volume.restrict (Ioo (0 : ℝ) (2 * Real.pi)))) := by
    rw [Measure.prod_restrict]
    exact (hF2_cont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  rw [integral_prod F2 hF2_int]
  rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hR.le]
  have h2pi_nn : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  simp_rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le h2pi_nn]
  refine intervalIntegral.integral_congr fun r _ => ?_
  dsimp [F2]
  rw [intervalIntegral.integral_const_mul]

/-- **Block 2**: Hemisphere chart integral identity from Archimedes' theorem `hArch`. -/
lemma sphere_hemisphere_integral
    (hArch : ∀ (e₁ e₂ ν : Space 3),
      ‖e₁‖ = 1 → ‖e₂‖ = 1 → ‖ν‖ = 1 →
      inner ℝ e₁ e₂ = 0 → inner ℝ e₁ ν = 0 → inner ℝ e₂ ν = 0 →
      ∀ (f : Space 3 → ℂ), Continuous f →
      (∫ ω_sph : Metric.sphere (0 : Space 3) 1, f (ω_sph : Space 3)
          ∂(volume : Measure (Space 3)).toSphere) =
        ∫ u in (-1 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi),
          f (u • ν + Real.sqrt (1 - u ^ 2) • (Real.cos φ • e₁ + Real.sin φ • e₂)))
    {θ e₁ e₂ : Space 3}
    (hθ : ‖θ‖ = 1) (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1)
    (h12 : inner ℝ e₁ e₂ = 0) (h1θ : inner ℝ e₁ θ = 0) (h2θ : inner ℝ e₂ θ = 0)
    {A ρ : ℝ} (hA : 20 ≤ A) (hρ : 0 < ρ)
    (f : Space 3 → ℂ) (hf : Continuous f)
    (hsupp : ∀ u : Space 3, u ∈ unitSphere 3 → 2 / A < ‖u - θ‖ → f u = 0) :
    (∫ ω_sph : Metric.sphere (0 : Space 3) 1, f (ω_sph : Space 3)
        ∂(volume : Measure (Space 3)).toSphere) =
      ((A ^ (-2 : ℤ) : ℝ) : ℂ) *
        ∫ w : EuclideanSpace ℝ (Fin 2),
          (if ‖w‖ < A * ρ / 2 then ((J_A A ρ w : ℝ) : ℂ) * f (ω_chart A ρ θ e₁ e₂ w) else 0) := by
  have hA_pos : 0 < A := by linarith
  have hAρ_pos : 0 < A * ρ := mul_pos hA_pos hρ
  let F : ℝ → ℂ := fun u =>
    ∫ φ in (0 : ℝ)..(2 * Real.pi),
      f (u • θ + Real.sqrt (1 - u ^ 2) • (Real.cos φ • e₁ + Real.sin φ • e₂))
  rw [hArch e₁ e₂ θ he₁ he₂ hθ h12 h1θ h2θ f hf]
  change (∫ u in (-1 : ℝ)..1, F u) = _
  let u₀ : ℝ := Real.sqrt (3 / 4 : ℝ)
  have hu₀_pos : 0 < u₀ := Real.sqrt_pos.2 (by norm_num)
  have hu₀_lt1 : u₀ < 1 := by
    have : u₀ ^ 2 = 3 / 4 := Real.sq_sqrt (by norm_num)
    nlinarith
  have hu₀_lt_9_10 : u₀ < 9 / 10 := by
    have : u₀ ^ 2 = 3 / 4 := Real.sq_sqrt (by norm_num)
    nlinarith
  -- `F` is continuous on `[-1, 1]`
  have hF_cont : ContinuousOn F (Icc (-1 : ℝ) 1) := by
    let H : ℝ × ℝ → ℂ := fun p =>
      f (p.1 • θ + Real.sqrt (1 - p.1 ^ 2) • (Real.cos p.2 • e₁ + Real.sin p.2 • e₂))
    have hH_cont : Continuous H :=
      hf.comp ((continuous_fst.smul continuous_const).add
        ((Real.continuous_sqrt.comp (continuous_const.sub (continuous_fst.pow 2))).smul
          ((Real.continuous_cos.comp continuous_snd).smul continuous_const |>.add
           ((Real.continuous_sin.comp continuous_snd).smul continuous_const))))
    have hcont : Continuous F :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hH_cont 0 (2 * Real.pi)
    exact hcont.continuousOn
  -- `F u = 0` for `u ∈ [-1, u₀]`
  have hF_zero : ∀ u ∈ Icc (-1 : ℝ) u₀, F u = 0 := by
    intro u hu
    rw [show F u = ∫ φ in (0 : ℝ)..(2 * Real.pi), (0 : ℂ) from
      intervalIntegral.integral_congr fun φ _ => ?_]
    · exact intervalIntegral.integral_zero
    let v : Space 3 := u • θ + Real.sqrt (1 - u ^ 2) • (Real.cos φ • e₁ + Real.sin φ • e₂)
    have h1u : 0 ≤ 1 - u ^ 2 := by nlinarith [hu.1, hu.2, hu₀_lt1]
    have h21 : inner ℝ e₂ e₁ = 0 := by rw [real_inner_comm]; exact h12
    have hθ1 : inner ℝ θ e₁ = 0 := by rw [real_inner_comm]; exact h1θ
    have hθ2 : inner ℝ θ e₂ = 0 := by rw [real_inner_comm]; exact h2θ
    have hv_norm_sq : ‖v‖ ^ 2 = 1 := by
      have hcs_norm : ‖Real.cos φ • e₁ + Real.sin φ • e₂‖ ^ 2 = 1 := by
        rw [← real_inner_self_eq_norm_sq]
        simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
          real_inner_self_eq_norm_sq, h12, h21, norm_smul, Real.norm_eq_abs, he₁, he₂, mul_one, sq_abs]
        have htr := Real.cos_sq_add_sin_sq φ
        nlinarith
      rw [← real_inner_self_eq_norm_sq]
      dsimp [v]
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_self_eq_norm_sq, h1θ, h2θ, hθ1, hθ2]
      have hsq := Real.sq_sqrt h1u
      simp only [norm_smul, Real.norm_eq_abs, hθ, mul_one, mul_pow, sq_abs, hcs_norm]
      nlinarith
    have hv_sph : v ∈ unitSphere 3 := by
      rw [unitSphere, Metric.mem_sphere, dist_zero_right]
      nlinarith [norm_nonneg v]
    have hv_dist_sq : ‖v - θ‖ ^ 2 = 2 * (1 - u) := by
      rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hv_norm_sq, hθ]
      have hvθ : inner ℝ v θ = u := by
        dsimp [v]
        simp only [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, h1θ, h2θ, hθ]
        ring
      have hθv : inner ℝ θ v = u := by rw [real_inner_comm]; exact hvθ
      rw [hvθ, hθv]; ring
    have hgt : 2 / A < ‖v - θ‖ := by
      have hsq_lt : (2 / A) ^ 2 < ‖v - θ‖ ^ 2 := by
        rw [hv_dist_sq]
        have h1 : (2 / A) ^ 2 ≤ (2 / 20 : ℝ) ^ 2 := by
          gcongr
        have h2 : (2 / 20 : ℝ) ^ 2 < 2 * (1 - u) := by linarith [hu.2, hu₀_lt_9_10]
        linarith
      nlinarith [norm_nonneg (v - θ), div_nonneg (by norm_num : (0 : ℝ) ≤ 2) hA_pos.le]
    exact hsupp v hv_sph hgt
  -- Split `∫_{-1}^1 F = ∫_{-1}^{u₀} F + ∫_{u₀}^1 F = ∫_{u₀}^1 F`
  have hsplit : (∫ u in (-1 : ℝ)..1, F u) = ∫ u in u₀..1, F u := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      ((hF_cont.mono (Icc_subset_Icc_right hu₀_lt1.le)).intervalIntegrable_of_Icc (μ := volume) (by linarith))
      ((hF_cont.mono (Icc_subset_Icc_left (by linarith))).intervalIntegrable_of_Icc (μ := volume) hu₀_lt1.le)
    rw [← h1]
    have hz : (∫ u in (-1 : ℝ)..u₀, F u) = 0 := by
      rw [show (∫ u in (-1 : ℝ)..u₀, F u) = ∫ u in (-1 : ℝ)..u₀, (0 : ℂ) from
        intervalIntegral.integral_congr fun u hu => by
          rw [Set.uIcc_of_le (by linarith)] at hu
          exact hF_zero u hu]
      exact intervalIntegral.integral_zero
    rw [hz, zero_add]
  rw [hsplit]
  -- 1D change of variables `u = g(r) = √(1 - r² / (A ρ)²)` for `r ∈ [0, A ρ / 2]`
  let R : ℝ := A * ρ / 2
  have hR_pos : 0 < R := by dsimp [R]; positivity
  let g : ℝ → ℝ := fun r => Real.sqrt (1 - r ^ 2 / (A * ρ) ^ 2)
  let g' : ℝ → ℝ := fun r => -(r / (A * ρ) ^ 2) * (1 - r ^ 2 / (A * ρ) ^ 2) ^ (-(1 / 2 : ℝ))
  have hg_pos : ∀ r ∈ Icc (0 : ℝ) R, (3 / 4 : ℝ) ≤ 1 - r ^ 2 / (A * ρ) ^ 2 := by
    intro r hr
    have hr2 : r ^ 2 ≤ R ^ 2 := sq_le_sq' (by linarith [hr.1]) hr.2
    have hdiv : r ^ 2 / (A * ρ) ^ 2 ≤ 1 / 4 := by
      rw [div_le_iff₀ (sq_pos_of_pos hAρ_pos)]
      dsimp [R] at hr2; nlinarith
    linarith
  have hg_deriv : ∀ r ∈ uIcc (0 : ℝ) R, HasDerivAt g (g' r) r := by
    intro r hr
    rw [uIcc_of_le hR_pos.le] at hr
    have hpos : 0 < 1 - r ^ 2 / (A * ρ) ^ 2 := lt_of_lt_of_le (by norm_num) (hg_pos r hr)
    have h1 : HasDerivAt (fun t : ℝ => 1 - t ^ 2 / (A * ρ) ^ 2) (-(2 * r / (A * ρ) ^ 2)) r := by
      have hp : HasDerivAt (fun t : ℝ => t ^ 2) (2 * r) r := by
        simpa using hasDerivAt_pow 2 r
      have hsub := (hasDerivAt_const r (1 : ℝ)).fun_sub (hp.div_const ((A * ρ) ^ 2))
      simpa using hsub
    have h2 : HasDerivAt g ((-(2 * r / (A * ρ) ^ 2)) / (2 * Real.sqrt (1 - r ^ 2 / (A * ρ) ^ 2))) r :=
      h1.sqrt hpos.ne'
    convert h2 using 1
    dsimp [g']
    rw [Real.rpow_neg hpos.le, ← Real.sqrt_eq_rpow]
    field_simp [(Real.sqrt_pos.2 hpos).ne']
  have hg'_cont : ContinuousOn g' (uIcc (0 : ℝ) R) := by
    rw [uIcc_of_le hR_pos.le]
    refine ((continuous_id.div_const ((A * ρ) ^ 2)).neg.continuousOn).mul ?_
    refine ContinuousOn.rpow_const
      ((continuous_const.sub ((continuous_id.pow 2).div_const _)).continuousOn)
      fun r hr => Or.inl (lt_of_lt_of_le (by norm_num) (hg_pos r hr)).ne'
  have hF_cont_g : ContinuousOn F (g '' uIcc (0 : ℝ) R) := by
    refine hF_cont.mono ?_
    rintro _ ⟨r, hr, rfl⟩
    rw [uIcc_of_le hR_pos.le] at hr
    have hpos : 0 ≤ 1 - r ^ 2 / (A * ρ) ^ 2 := le_trans (by norm_num) (hg_pos r hr)
    have hle1 : 1 - r ^ 2 / (A * ρ) ^ 2 ≤ 1 := by
      have : 0 ≤ r ^ 2 / (A * ρ) ^ 2 := by positivity
      linarith
    exact ⟨by linarith [Real.sqrt_nonneg (1 - r ^ 2 / (A * ρ) ^ 2)],
      by rw [Real.sqrt_le_one]; exact hle1⟩
  have hcov : (∫ r in (0 : ℝ)..R, (g' r : ℂ) * F (g r)) = ∫ u in (g 0)..(g R), F u := by
    have hre := intervalIntegral.integral_comp_mul_deriv' hg_deriv hg'_cont
      (Complex.continuous_re.comp_continuousOn hF_cont_g)
    have him := intervalIntegral.integral_comp_mul_deriv' hg_deriv hg'_cont
      (Complex.continuous_im.comp_continuousOn hF_cont_g)
    apply Complex.ext
    · have hl : (∫ r in (0 : ℝ)..R, (g' r : ℂ) * F (g r)).re =
          ∫ r in (0 : ℝ)..R, g' r * (F (g r)).re := by
        have hint : IntervalIntegrable (fun r => (g' r : ℂ) * F (g r)) volume 0 R :=
          ((Complex.continuous_ofReal.comp_continuousOn hg'_cont).mul
            (hF_cont_g.comp (fun r hr => (hg_deriv r hr).continuousAt.continuousWithinAt)
              (Set.mapsTo_image g _))).intervalIntegrable
        simpa [Complex.mul_re] using (Complex.reCLM.intervalIntegral_comp_comm hint).symm
      have hr : (∫ u in (g 0)..(g R), F u).re = ∫ u in (g 0)..(g R), (F u).re := by
        have hint : IntervalIntegrable F volume (g 0) (g R) := by
          refine (hF_cont.mono ?_).intervalIntegrable
          rw [show g 0 = 1 by simp [g], show g R = u₀ by
            dsimp [g, R, u₀]; congr 1; field_simp [hAρ_pos.ne']; ring,
            uIcc_of_ge hu₀_lt1.le]
          exact Icc_subset_Icc_left (by linarith)
        exact (Complex.reCLM.intervalIntegral_comp_comm hint).symm
      rw [hl, hr]; simpa [Function.comp_def, mul_comm] using hre
    · have hl : (∫ r in (0 : ℝ)..R, (g' r : ℂ) * F (g r)).im =
          ∫ r in (0 : ℝ)..R, g' r * (F (g r)).im := by
        have hint : IntervalIntegrable (fun r => (g' r : ℂ) * F (g r)) volume 0 R :=
          ((Complex.continuous_ofReal.comp_continuousOn hg'_cont).mul
            (hF_cont_g.comp (fun r hr => (hg_deriv r hr).continuousAt.continuousWithinAt)
              (Set.mapsTo_image g _))).intervalIntegrable
        simpa [Complex.mul_im] using (Complex.imCLM.intervalIntegral_comp_comm hint).symm
      have hr : (∫ u in (g 0)..(g R), F u).im = ∫ u in (g 0)..(g R), (F u).im := by
        have hint : IntervalIntegrable F volume (g 0) (g R) := by
          refine (hF_cont.mono ?_).intervalIntegrable
          rw [show g 0 = 1 by simp [g], show g R = u₀ by
            dsimp [g, R, u₀]; congr 1; field_simp [hAρ_pos.ne']; ring,
            uIcc_of_ge hu₀_lt1.le]
          exact Icc_subset_Icc_left (by linarith)
        exact (Complex.imCLM.intervalIntegral_comp_comm hint).symm
      rw [hl, hr]; simpa [Function.comp_def, mul_comm] using him
  have hg0 : g 0 = 1 := by simp [g]
  have hgR : g R = u₀ := by
    dsimp [g, R, u₀]
    congr 1
    field_simp [hAρ_pos.ne']
    ring
  rw [hg0, hgR, intervalIntegral.integral_symm u₀ 1] at hcov
  have hneg : (∫ u in u₀..1, F u) = ∫ r in (0 : ℝ)..R, ((-g' r : ℝ) : ℂ) * F (g r) := by
    have h1 : (∫ u in u₀..1, F u) = -(∫ r in (0 : ℝ)..R, (g' r : ℂ) * F (g r)) := by
      rw [hcov, neg_neg]
    rw [h1, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun r _ => by push_cast; ring
  rw [hneg]
  -- Rewrite RHS using 2D polar coordinates on `Metric.ball 0 R`
  let G : EuclideanSpace ℝ (Fin 2) → ℂ := fun w => ((J_A A ρ w : ℝ) : ℂ) * f (ω_chart A ρ θ e₁ e₂ w)
  have hG_cont : ContinuousOn G (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R) := by
    have hpos_w : ∀ w ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R,
        (3 / 4 : ℝ) ≤ 1 - ‖w‖ ^ 2 / (A * ρ) ^ 2 := by
      intro w hw
      rw [Metric.mem_closedBall, dist_zero_right] at hw
      have hw2 : ‖w‖ ^ 2 ≤ R ^ 2 := sq_le_sq' (by linarith [norm_nonneg w]) hw
      have hdiv : ‖w‖ ^ 2 / (A * ρ) ^ 2 ≤ 1 / 4 := by
        rw [div_le_iff₀ (sq_pos_of_pos hAρ_pos)]
        dsimp [R] at hw2; nlinarith
      linarith
    have hJA_cont : ContinuousOn (J_A A ρ) (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R) := by
      unfold J_A
      refine continuousOn_const.mul ?_
      refine ContinuousOn.rpow_const
        ((continuous_const.sub ((continuous_norm.pow 2).div_const _)).continuousOn)
        fun w hw => Or.inl (lt_of_lt_of_le (by norm_num) (hpos_w w hw)).ne'
    have hω_cont : Continuous (ω_chart A ρ θ e₁ e₂) := by
      unfold ω_chart
      have h1 : Continuous (fun w : EuclideanSpace ℝ (Fin 2) =>
          Real.sqrt (1 - ‖w‖ ^ 2 / (A * ρ) ^ 2) • θ) :=
        (Real.continuous_sqrt.comp (continuous_const.sub ((continuous_norm.pow 2).div_const _))).smul
          continuous_const
      have h2 : Continuous (fun w : EuclideanSpace ℝ (Fin 2) =>
          (A * ρ)⁻¹ • (w 0 • e₁ + w 1 • e₂)) :=
        (((PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0).smul continuous_const).add
         ((PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1).smul continuous_const)).const_smul ((A * ρ)⁻¹)
      exact h1.add h2
    exact (Complex.continuous_ofReal.comp_continuousOn hJA_cont).mul
      (hf.comp hω_cont).continuousOn
  have hrhs_ball :
      (∫ w : EuclideanSpace ℝ (Fin 2),
        if ‖w‖ < R then G w else 0) = ∫ w in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R, G w := by
    rw [← integral_indicator measurableSet_ball]
    refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
    simp [Set.indicator, Metric.mem_ball, dist_zero_right]
  change (∫ r in (0 : ℝ)..R, ((-g' r : ℝ) : ℂ) * F (g r)) =
    ((A ^ (-2 : ℤ) : ℝ) : ℂ) * ∫ w : EuclideanSpace ℝ (Fin 2), if ‖w‖ < R then G w else 0
  rw [hrhs_ball, integral_ball_polar_2d hR_pos G hG_cont, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun r hr => ?_
  rw [uIcc_of_le hR_pos.le] at hr
  dsimp [F, G, g, g', J_A, ω_chart]
  have hsqrt_eq : Real.sqrt (1 - Real.sqrt (1 - r ^ 2 / (A * ρ) ^ 2) ^ 2) = r / (A * ρ) := by
    have hpos : 0 ≤ 1 - r ^ 2 / (A * ρ) ^ 2 := le_trans (by norm_num) (hg_pos r hr)
    rw [Real.sq_sqrt hpos, sub_sub_cancel, Real.sqrt_div (sq_nonneg r),
      Real.sqrt_sq hr.1, Real.sqrt_sq hAρ_pos.le]
  have hnorm_polar : ∀ φ : ℝ,
      ‖WithLp.toLp 2 ![r * Real.cos φ, r * Real.sin φ]‖ ^ 2 = r ^ 2 := by
    intro φ
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    calc (r * Real.cos φ) ^ 2 + (r * Real.sin φ) ^ 2
        = r ^ 2 * (Real.cos φ ^ 2 + Real.sin φ ^ 2) := by ring
      _ = r ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
  have hchart_eq : ∀ φ : ℝ,
      Real.sqrt (1 - ‖WithLp.toLp 2 ![r * Real.cos φ, r * Real.sin φ]‖ ^ 2 / (A * ρ) ^ 2) • θ +
        (A * ρ)⁻¹ • ((WithLp.toLp 2 ![r * Real.cos φ, r * Real.sin φ]) 0 • e₁ +
          (WithLp.toLp 2 ![r * Real.cos φ, r * Real.sin φ]) 1 • e₂) =
      Real.sqrt (1 - r ^ 2 / (A * ρ) ^ 2) • θ +
        Real.sqrt (1 - Real.sqrt (1 - r ^ 2 / (A * ρ) ^ 2) ^ 2) • (Real.cos φ • e₁ + Real.sin φ • e₂) := by
    intro φ
    rw [hnorm_polar φ, hsqrt_eq]
    congr 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
    have h1 : (A * ρ)⁻¹ * (r * Real.cos φ) = r / (A * ρ) * Real.cos φ := by ring
    have h2 : (A * ρ)⁻¹ * (r * Real.sin φ) = r / (A * ρ) * Real.sin φ := by ring
    rw [h1, h2]
  have hinner_eq :
      (∫ φ in (0 : ℝ)..(2 * Real.pi),
        ((ρ ^ (-2 : ℤ) * (1 - ‖WithLp.toLp 2 ![r * Real.cos φ, r * Real.sin φ]‖ ^ 2 / (A * ρ) ^ 2) ^
            (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
          f (Real.sqrt (1 - ‖WithLp.toLp 2 ![r * Real.cos φ, r * Real.sin φ]‖ ^ 2 / (A * ρ) ^ 2) • θ +
            (A * ρ)⁻¹ • ((r * Real.cos φ) • e₁ + (r * Real.sin φ) • e₂))) =
      ((ρ ^ (-2 : ℤ) * (1 - r ^ 2 / (A * ρ) ^ 2) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        ∫ φ in (0 : ℝ)..(2 * Real.pi),
          f (Real.sqrt (1 - r ^ 2 / (A * ρ) ^ 2) • θ +
            Real.sqrt (1 - Real.sqrt (1 - r ^ 2 / (A * ρ) ^ 2) ^ 2) • (Real.cos φ • e₁ + Real.sin φ • e₂)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun φ _ => ?_
    have hc := hchart_eq φ
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hc
    rw [hc, hnorm_polar φ]
  rw [hinner_eq]
  have hcoeff : ((-(-(r / (A * ρ) ^ 2) * (1 - r ^ 2 / (A * ρ) ^ 2) ^ (-(1 / 2 : ℝ))) : ℝ) : ℂ) =
      ((A ^ (-2 : ℤ) : ℝ) : ℂ) * (r : ℂ) *
        ((ρ ^ (-2 : ℤ) * (1 - r ^ 2 / (A * ρ) ^ 2) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
    norm_cast
    rw [neg_mul, neg_neg, zpow_negSucc, zpow_negSucc]
    field_simp [hA_pos.ne', hρ.ne']; ring
  rw [hcoeff]; ring

/-! ### 3. Block 3: Multiplier `M_op`, Sobolev Norms `Sob_sq`/`H_norm_sq`, and `lem_6_2_multiplier` -/

/-- Phase-space deletion multiplier `M_op b β v ξ := 𝓕 (u ↦ b(β + u) * 𝓕⁻ v u) ξ`. -/
def M_op (b : Space 3 → ℝ) (β : Space 3) (v : Space 3 → ℂ) (ξ : Space 3) : ℂ :=
  𝓕 (fun u : Space 3 => ((b (β + u) : ℝ) : ℂ) * 𝓕⁻ v u) ξ

/-- Order-`m` Sobolev norm squared `Sob_sq m v = ∫ (1 + ‖u‖²)^m ‖𝓕⁻ v u‖²`. -/
def Sob_sq (m : ℕ) (v : Space 3 → ℂ) : ℝ :=
  ∫ u : Space 3, (1 + ‖u‖ ^ 2) ^ m * ‖𝓕⁻ v u‖ ^ 2

/-- Order-`2 J'` Sobolev norm squared `H_norm_sq J' v = ∫ (1 + ‖u‖²)^{2 J'} ‖𝓕⁻ v u‖²`. -/
def H_norm_sq (J' : ℕ) (v : Space 3 → ℂ) : ℝ :=
  ∫ u : Space 3, (1 + ‖u‖ ^ 2) ^ (2 * J') * ‖𝓕⁻ v u‖ ^ 2

/-- Helmholtz operator `LapOp v = (I - (4π²)⁻¹ Δ) v` with symbol `1 + ‖u‖²`. -/
def LapOp (v : Space 3 → ℂ) (ξ : Space 3) : ℂ :=
  v ξ - ((4 * Real.pi ^ 2 : ℝ) : ℂ)⁻¹ *
    ∑ i : Fin 3, iteratedDeriv 2 (fun t : ℝ => v (ξ + t • EuclideanSpace.single i 1)) 0

lemma H_norm_sq_eq_Sob_sq (J' : ℕ) (v : Space 3 → ℂ) :
    H_norm_sq J' v = Sob_sq (2 * J') v := rfl

lemma Sob_sq_nonneg (m : ℕ) (v : Space 3 → ℂ) : 0 ≤ Sob_sq m v :=
  integral_nonneg fun _ => mul_nonneg (pow_nonneg (by positivity) _) (sq_nonneg _)

lemma H_norm_sq_nonneg (J' : ℕ) (v : Space 3 → ℂ) : 0 ≤ H_norm_sq J' v :=
  Sob_sq_nonneg (2 * J') v

/-- Weight integrability helper: `u ↦ (1 + ‖u‖^2) ^ (-2 : ℤ)` is integrable on `Space 3`. -/
private lemma integrable_inv_one_add_norm_sq_sq_3d :
    Integrable (fun u : Space 3 => (1 + ‖u‖ ^ 2) ^ (-2 : ℤ)) volume := by
  have h1 : Integrable (fun u : Space 3 => (1 + ‖u‖) ^ (-4 : ℝ)) volume :=
    integrable_one_add_norm (E := Space 3) (r := 4) (by rw [finrank_euclideanSpace_fin]; norm_num)
  have hcont : Continuous (fun u : Space 3 => (1 + ‖u‖ ^ 2) ^ (-2 : ℤ)) :=
    (continuous_const.add (continuous_norm.pow 2)).zpow₀ (-2) (fun u => Or.inl (by
      change 1 + ‖u‖ ^ 2 ≠ 0; linarith [sq_nonneg ‖u‖]))
  refine (h1.const_mul (4 : ℝ)).mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun u => ?_)
  have hpos1 : 0 < 1 + ‖u‖ ^ 2 := by positivity
  have hpos2 : 0 < 1 + ‖u‖ := by positivity
  rw [Real.norm_of_nonneg (zpow_nonneg hpos1.le _), zpow_neg, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl,
    zpow_natCast, show (-4 : ℝ) = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg hpos2.le, Real.rpow_natCast]
  have hineq : (1 + ‖u‖) ^ 4 ≤ 4 * (1 + ‖u‖ ^ 2) ^ 2 := by
    have h2 : (1 + ‖u‖) ^ 2 ≤ 2 * (1 + ‖u‖ ^ 2) := by nlinarith [sq_nonneg (1 - ‖u‖)]
    calc (1 + ‖u‖) ^ 4 = ((1 + ‖u‖) ^ 2) ^ 2 := by ring
      _ ≤ (2 * (1 + ‖u‖ ^ 2)) ^ 2 := sq_le_sq' (by linarith [sq_nonneg ‖u‖]) h2
      _ = 4 * (1 + ‖u‖ ^ 2) ^ 2 := by ring
  rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (pow_pos hpos1 2) (pow_pos hpos2 4)]
  linarith

/-- Decay tail integral in `ℝ³`: `∫_{‖u‖ ≥ R} (1 + ‖u‖²)^{-2 J'} du ≤ C * R^{3 - 4 J'}` for `R ≥ 1`, `J' ≥ 1`. -/
private lemma integral_tail_pow_le_3d :
    ∃ C_t : ℝ, 0 < C_t ∧
      ∀ (J' : ℕ) (R : ℝ), 1 ≤ J' → 1 ≤ R →
        ∫ u in {u : Space 3 | R ≤ ‖u‖}, (1 + ‖u‖ ^ 2) ^ (-(2 * J' : ℤ)) ≤
          C_t * R ^ ((3 : ℤ) - 4 * (J' : ℤ)) := by
  let S1 : Set (Space 3) := {w : Space 3 | 1 ≤ ‖w‖}
  have hS1_meas : MeasurableSet S1 := (isClosed_le continuous_const continuous_norm).measurableSet
  have hS1_int : IntegrableOn (fun w : Space 3 => ‖w‖ ^ (-4 : ℤ)) S1 volume := by
    refine (integrable_inv_one_add_norm_sq_sq_3d.const_mul 4).integrableOn.mono'
      (continuous_norm.measurable.pow_const (-4 : ℤ)).aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem hS1_meas] with w hw
    have hw_pos : 0 < ‖w‖ := lt_of_lt_of_le zero_lt_one hw
    rw [Real.norm_of_nonneg (zpow_nonneg hw_pos.le _), zpow_neg, zpow_neg,
      show (4 : ℤ) = ((4 : ℕ) : ℤ) from rfl, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl,
      zpow_natCast, zpow_natCast]
    have h1 : (1 + ‖w‖ ^ 2) ^ 2 ≤ 4 * ‖w‖ ^ 4 := by
      have hw1 : 1 ≤ ‖w‖ := hw
      have hsq : 1 ≤ ‖w‖ ^ 2 := by nlinarith
      nlinarith
    rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (pow_pos hw_pos 4) (by positivity)]
    linarith
  let I1 : ℝ := ∫ w in S1, ‖w‖ ^ (-4 : ℤ)
  have hI1_nn : 0 ≤ I1 := setIntegral_nonneg hS1_meas fun w _ => zpow_nonneg (norm_nonneg w) _
  refine ⟨I1 + 1, by positivity, fun J' R hJ1 hR => ?_⟩
  have hR_pos : 0 < R := by linarith
  let SR : Set (Space 3) := {u : Space 3 | R ≤ ‖u‖}
  have hSR_meas : MeasurableSet SR := (isClosed_le continuous_const continuous_norm).measurableSet
  have hSR_int4 : IntegrableOn (fun u : Space 3 => ‖u‖ ^ (-4 : ℤ)) SR volume := by
    have hrew : SR.indicator (fun u : Space 3 => ‖u‖ ^ (-4 : ℤ)) =
        fun u => R ^ (-4 : ℤ) * S1.indicator (fun w : Space 3 => ‖w‖ ^ (-4 : ℤ)) (R⁻¹ • u) := by
      ext u
      have hiff : u ∈ SR ↔ R⁻¹ • u ∈ S1 := by
        simp only [SR, S1, Set.mem_ofPred_eq, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hR_pos)]
        exact ⟨fun h => by rw [← inv_mul_cancel₀ hR_pos.ne']; exact mul_le_mul_of_nonneg_left h (inv_pos.2 hR_pos).le,
          fun h => by
            have := mul_le_mul_of_nonneg_left h hR_pos.le
            rwa [mul_one, mul_inv_cancel_left₀ hR_pos.ne'] at this⟩
      by_cases h : u ∈ SR
      · rw [Set.indicator_of_mem h, Set.indicator_of_mem (hiff.mp h), norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.2 hR_pos), mul_zpow, inv_zpow', neg_neg, ← mul_assoc,
          ← zpow_add₀ hR_pos.ne']; norm_num
      · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (mt hiff.mpr h), mul_zero]
    rw [← integrable_indicator_iff hSR_meas, hrew]
    exact (((integrable_indicator_iff hS1_meas).2 hS1_int).comp_smul (inv_ne_zero hR_pos.ne')).const_mul _
  have hSR_val : (∫ u in SR, ‖u‖ ^ (-4 : ℤ)) = R ^ (-1 : ℤ) * I1 := by
    rw [← integral_indicator hSR_meas]
    have hrew : SR.indicator (fun u : Space 3 => ‖u‖ ^ (-4 : ℤ)) =
        fun u => R ^ (-4 : ℤ) * S1.indicator (fun w : Space 3 => ‖w‖ ^ (-4 : ℤ)) (R⁻¹ • u) := by
      ext u
      have hiff : u ∈ SR ↔ R⁻¹ • u ∈ S1 := by
        simp only [SR, S1, Set.mem_ofPred_eq, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hR_pos)]
        exact ⟨fun h => by rw [← inv_mul_cancel₀ hR_pos.ne']; exact mul_le_mul_of_nonneg_left h (inv_pos.2 hR_pos).le,
          fun h => by
            have := mul_le_mul_of_nonneg_left h hR_pos.le
            rwa [mul_one, mul_inv_cancel_left₀ hR_pos.ne'] at this⟩
      by_cases h : u ∈ SR
      · rw [Set.indicator_of_mem h, Set.indicator_of_mem (hiff.mp h), norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.2 hR_pos), mul_zpow, inv_zpow', neg_neg, ← mul_assoc,
          ← zpow_add₀ hR_pos.ne']; norm_num
      · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (mt hiff.mpr h), mul_zero]
    rw [hrew, integral_const_mul, integral_comp_inv_smul_3d R hR_pos _, smul_eq_mul,
      integral_indicator hS1_meas, ← mul_assoc]
    have hR1 : R ^ (-4 : ℤ) * R ^ (3 : ℕ) = R ^ (-1 : ℤ) := by
      rw [← zpow_natCast, ← zpow_add₀ hR_pos.ne']; norm_num
    rw [hR1]
  have hpt : ∀ u ∈ SR,
      (1 + ‖u‖ ^ 2) ^ (-(2 * J' : ℤ)) ≤ R ^ ((4 : ℤ) - 4 * (J' : ℤ)) * ‖u‖ ^ (-4 : ℤ) := by
    intro u hu
    have hu_pos : 0 < ‖u‖ := lt_of_lt_of_le hR_pos hu
    have h1 : (1 + ‖u‖ ^ 2) ^ (-(2 * J' : ℤ)) ≤ (‖u‖ ^ 2) ^ (-(2 * J' : ℤ)) := by
      rw [zpow_neg, zpow_neg, show (2 * (J' : ℤ)) = ((2 * J' : ℕ) : ℤ) by push_cast; rfl,
        zpow_natCast, zpow_natCast]
      exact inv_anti₀ (pow_pos (sq_pos_of_pos hu_pos) _) (pow_le_pow_left₀ (sq_nonneg _) (by linarith) _)
    have h2 : (‖u‖ ^ 2) ^ (-(2 * J' : ℤ)) = ‖u‖ ^ ((4 : ℤ) - 4 * (J' : ℤ)) * ‖u‖ ^ (-4 : ℤ) := by
      rw [← zpow_natCast ‖u‖ 2, ← zpow_mul, ← zpow_add₀ hu_pos.ne']
      congr 1; ring
    have h3 : ‖u‖ ^ ((4 : ℤ) - 4 * (J' : ℤ)) ≤ R ^ ((4 : ℤ) - 4 * (J' : ℤ)) := by
      have hneg : ((4 : ℤ) - 4 * (J' : ℤ)) = -((4 * J' - 4 : ℕ) : ℤ) := by omega
      rw [hneg, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
      exact inv_anti₀ (pow_pos hR_pos _) (pow_le_pow_left₀ hR_pos.le hu _)
    calc (1 + ‖u‖ ^ 2) ^ (-(2 * J' : ℤ))
        ≤ (‖u‖ ^ 2) ^ (-(2 * J' : ℤ)) := h1
      _ = ‖u‖ ^ ((4 : ℤ) - 4 * (J' : ℤ)) * ‖u‖ ^ (-4 : ℤ) := h2
      _ ≤ R ^ ((4 : ℤ) - 4 * (J' : ℤ)) * ‖u‖ ^ (-4 : ℤ) :=
        mul_le_mul_of_nonneg_right h3 (zpow_nonneg hu_pos.le _)
  have hint_lhs : IntegrableOn (fun u : Space 3 => (1 + ‖u‖ ^ 2) ^ (-(2 * J' : ℤ))) SR volume := by
    have hcont : Continuous (fun u : Space 3 => (1 + ‖u‖ ^ 2) ^ (-(2 * J' : ℤ))) :=
      (continuous_const.add (continuous_norm.pow 2)).zpow₀ _ (fun u => Or.inl (by
        change 1 + ‖u‖ ^ 2 ≠ 0; linarith [sq_nonneg ‖u‖]))
    refine (hSR_int4.const_mul (R ^ ((4 : ℤ) - 4 * (J' : ℤ)))).mono' hcont.aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem hSR_meas] with u hu
    rw [Real.norm_of_nonneg (zpow_nonneg (by positivity) _)]
    exact hpt u hu
  calc ∫ u in SR, (1 + ‖u‖ ^ 2) ^ (-(2 * J' : ℤ))
      ≤ ∫ u in SR, R ^ ((4 : ℤ) - 4 * (J' : ℤ)) * ‖u‖ ^ (-4 : ℤ) :=
        setIntegral_mono_on hint_lhs (hSR_int4.const_mul _) hSR_meas hpt
    _ = R ^ ((4 : ℤ) - 4 * (J' : ℤ)) * ∫ u in SR, ‖u‖ ^ (-4 : ℤ) := integral_const_mul _ _
    _ = R ^ ((4 : ℤ) - 4 * (J' : ℤ)) * (R ^ (-1 : ℤ) * I1) := by rw [hSR_val]
    _ = I1 * R ^ ((3 : ℤ) - 4 * (J' : ℤ)) := by
        rw [← mul_assoc, ← zpow_add₀ hR_pos.ne', mul_comm]
        congr 2; ring
    _ ≤ (I1 + 1) * R ^ ((3 : ℤ) - 4 * (J' : ℤ)) :=
        mul_le_mul_of_nonneg_right (by linarith) (zpow_nonneg hR_pos.le _)

/-- Differentiating `𝓕 g` arbitrarily many times under the integral sign when `g` has
integrable polynomial moments `‖u‖^k * ‖g u‖`. -/
lemma fourier_contDiff_and_iteratedFDeriv
    (g : Space 3 → ℂ) (hg_meas : AEStronglyMeasurable g volume)
    (hg_mom : ∀ k : ℕ, Integrable (fun u : Space 3 => ‖u‖ ^ k * ‖g u‖) volume) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (𝓕 g) ∧
    (∀ (k : ℕ) (ξ : Space 3) (v : Fin k → Space 3),
      iteratedFDeriv ℝ k (𝓕 g) ξ v =
        ∫ u : Space 3,
          (∏ j : Fin k, (-2 * (Real.pi : ℂ) * Complex.I * (inner ℝ u (v j) : ℂ))) *
            g u * ePhase (-inner ℝ u ξ)) ∧
    (∀ (k : ℕ) (ξ : Space 3),
      ‖iteratedFDeriv ℝ k (𝓕 g) ξ‖ ≤
        (2 * Real.pi) ^ k * ∫ u : Space 3, ‖u‖ ^ k * ‖g u‖) := by
  let L_u : Space 3 → Space 3 →L[ℝ] ℂ := fun u =>
    ((-2 * (Real.pi : ℂ) * Complex.I)) • (Complex.ofRealCLM.comp (innerSL ℝ u))
  have hL_apply : ∀ u w : Space 3, L_u u w = -2 * (Real.pi : ℂ) * Complex.I * (inner ℝ u w : ℂ) := by
    intro u w; simp [L_u]
  have hL_norm : ∀ u : Space 3, ‖L_u u‖ ≤ 2 * Real.pi * ‖u‖ := by
    intro u
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
    rw [hL_apply, norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, Complex.norm_real]
    calc 2 * Real.pi * ‖inner ℝ u w‖ ≤ 2 * Real.pi * (‖u‖ * ‖w‖) :=
          mul_le_mul_of_nonneg_left (abs_real_inner_le_norm u w) (by positivity)
      _ = 2 * Real.pi * ‖u‖ * ‖w‖ := by ring
  let K : ∀ k : ℕ, Space 3 → ContinuousMultilinearMap ℝ (fun _ : Fin k => Space 3) ℂ := fun k u =>
    (ContinuousMultilinearMap.mkPiAlgebraFin ℝ k ℂ).compContinuousLinearMap (fun _ => L_u u)
  have hK_apply : ∀ k u v, K k u v = ∏ j : Fin k, (-2 * (Real.pi : ℂ) * Complex.I * (inner ℝ u (v j) : ℂ)) := by
    intro k u v
    simp [K, hL_apply, List.prod_ofFn]
  have hK_norm : ∀ k u, ‖K k u‖ ≤ (2 * Real.pi) ^ k * ‖u‖ ^ k := by
    intro k u
    refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v => ?_
    rw [hK_apply, norm_prod]
    calc ∏ j : Fin k, ‖-2 * (Real.pi : ℂ) * Complex.I * (inner ℝ u (v j) : ℂ)‖
        ≤ ∏ j : Fin k, (2 * Real.pi * ‖u‖ * ‖v j‖) := by
          gcongr with j _
          rw [← hL_apply]
          exact (ContinuousLinearMap.le_opNorm (L_u u) (v j)).trans
            (mul_le_mul_of_nonneg_right (hL_norm u) (norm_nonneg _))
      _ = (2 * Real.pi * ‖u‖) ^ k * ∏ j : Fin k, ‖v j‖ := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ = (2 * Real.pi) ^ k * ‖u‖ ^ k * ∏ j : Fin k, ‖v j‖ := by rw [mul_pow]
  have hL_cont : Continuous L_u := by
    let Φ_L : Space 3 →L[ℝ] (Space 3 →L[ℝ] ℂ) :=
      ((-2 * (Real.pi : ℂ) * Complex.I)) •
        ((ContinuousLinearMap.compL ℝ (Space 3) ℝ ℂ Complex.ofRealCLM).comp (innerSL ℝ))
    have hΦ_eq : L_u = Φ_L := by
      ext u w; simp [L_u, Φ_L]
    rw [hΦ_eq]
    exact Φ_L.continuous
  -- Continuity of `K k` via finite-dimensional / inductive `smulRight`
  have hK_step : ∀ (k : ℕ) (u : Space 3),
      continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => Space 3) ℂ (K (k + 1) u) =
        (L_u u).smulRight (K k u) := by
    intro k u
    ext w v
    simp only [continuousMultilinearCurryLeftEquiv_apply, ContinuousLinearMap.smulRight_apply,
      smul_apply, smul_eq_mul, hK_apply, hL_apply, Fin.prod_univ_succ,
      Fin.cons_zero, Fin.cons_succ]
  have hK_cont : ∀ k : ℕ, Continuous (K k) := by
    intro k
    induction k with
    | zero =>
      have hconst : K 0 = fun _ => K 0 0 := by
        ext u v; simp [hK_apply]
      rw [hconst]; exact continuous_const
    | succ k ih =>
      let eqv := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => Space 3) ℂ
      have hrew : K (k + 1) = fun u => eqv.symm ((L_u u).smulRight (K k u)) := by
        ext u; rw [← hK_step k u, eqv.symm_apply_apply]
      rw [hrew]
      refine eqv.symm.continuous.comp ?_
      have hbil : IsBoundedBilinearMap ℝ
          (fun p : (Space 3 →L[ℝ] ℂ) × ContinuousMultilinearMap ℝ (fun _ : Fin k => Space 3) ℂ =>
            p.1.smulRight p.2) :=
        { add_left := fun f₁ f₂ m => by ext x; simp [add_smul]
          smul_left := fun c f m => by ext x v; simp only [ContinuousLinearMap.smulRight_apply,
            smul_apply, Complex.real_smul, smul_eq_mul]; ring
          add_right := fun f m₁ m₂ => by ext x; simp [smul_add]
          smul_right := fun c f m => by ext x v; simp only [ContinuousLinearMap.smulRight_apply,
            smul_apply, Complex.real_smul, smul_eq_mul]; ring
          bound := ⟨1, zero_lt_one, fun f m => by
            rw [one_mul]
            refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
            simp only [ContinuousLinearMap.smulRight_apply, norm_smul]
            calc ‖f x‖ * ‖m‖ ≤ (‖f‖ * ‖x‖) * ‖m‖ :=
                  mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm f x) (norm_nonneg _)
              _ = ‖f‖ * ‖m‖ * ‖x‖ := by ring⟩ }
      exact hbil.continuous.comp (hL_cont.prodMk ih)
  let F : ∀ k : ℕ, Space 3 → ContinuousMultilinearMap ℝ (fun _ : Fin k => Space 3) ℂ := fun k ξ =>
    ∫ u : Space 3, (g u * ePhase (-inner ℝ u ξ)) • K k u
  have hint_F : ∀ (k : ℕ) (ξ : Space 3),
      Integrable (fun u : Space 3 => (g u * ePhase (-inner ℝ u ξ)) • K k u) volume := by
    intro k ξ
    have hmeas : AEStronglyMeasurable (fun u : Space 3 => (g u * ePhase (-inner ℝ u ξ)) • K k u) volume :=
      (hg_meas.mul (continuous_ePhase.comp (continuous_inner.comp (continuous_id.prodMk continuous_const)).neg).aestronglyMeasurable).smul
        (hK_cont k).aestronglyMeasurable
    refine ((hg_mom k).const_mul ((2 * Real.pi) ^ k)).mono' hmeas (Filter.Eventually.of_forall fun u => ?_)
    rw [norm_smul, norm_mul, ePhase_norm, mul_one]
    calc ‖g u‖ * ‖K k u‖ ≤ ‖g u‖ * ((2 * Real.pi) ^ k * ‖u‖ ^ k) :=
          mul_le_mul_of_nonneg_left (hK_norm k u) (norm_nonneg _)
      _ = (2 * Real.pi) ^ k * (‖u‖ ^ k * ‖g u‖) := by ring
  have hF_fderiv : ∀ (k : ℕ) (ξ : Space 3),
      HasFDerivAt (F k)
        (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => Space 3) ℂ (F (k + 1) ξ)) ξ := by
    intro k ξ
    let eqv := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => Space 3) ℂ
    -- Elementary quadratic remainder bound: `‖ePhase t - 1 - 2πi t‖ ≤ (2π |t|)^2`
    have hePhase_lin : ∀ τ : ℝ, ‖ePhase τ - 1‖ ≤ 2 * Real.pi * |τ| := by
      intro τ
      have hderiv : ∀ s ∈ Set.Icc (0 : ℝ) 1,
          HasDerivWithinAt (fun r : ℝ => ePhase (r * τ))
            (ePhase (s * τ) * (2 * (Real.pi : ℂ) * Complex.I * (τ : ℂ))) (Set.Icc 0 1) s := by
        intro s _
        have h1 : HasDerivAt (fun r : ℝ => 2 * (Real.pi : ℂ) * Complex.I * ((r * τ : ℝ) : ℂ))
            (2 * (Real.pi : ℂ) * Complex.I * (τ : ℂ)) s := by
          have hr : HasDerivAt (fun r : ℝ => ((r * τ : ℝ) : ℂ)) (τ : ℂ) s := by
            have := ((hasDerivAt_id s).mul_const τ).ofReal_comp
            simpa using this
          simpa [mul_assoc] using hr.const_mul (2 * (Real.pi : ℂ) * Complex.I)
        unfold ePhase
        exact h1.cexp.hasDerivWithinAt
      have hbd := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv
        (fun s _ => by
          rw [norm_mul, ePhase_norm, one_mul, norm_mul, norm_mul, norm_mul,
            Complex.norm_ofNat, Complex.norm_real, Complex.norm_I, Complex.norm_real,
            Real.norm_of_nonneg Real.pi_pos.le, mul_one, Real.norm_eq_abs])
        (convex_Icc 0 1) (Set.left_mem_Icc.2 zero_le_one) (Set.right_mem_Icc.2 zero_le_one)
      simpa [ePhase_zero] using hbd
    have hePhase_quad : ∀ t : ℝ,
        ‖ePhase t - 1 - 2 * (Real.pi : ℂ) * Complex.I * (t : ℂ)‖ ≤ (2 * Real.pi * |t|) ^ 2 := by
      intro t
      have hderiv : ∀ s ∈ Set.Icc (0 : ℝ) 1,
          HasDerivWithinAt
            (fun r : ℝ => ePhase (r * t) - 1 - 2 * (Real.pi : ℂ) * Complex.I * ((r * t : ℝ) : ℂ))
            ((ePhase (s * t) - 1) * (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ))) (Set.Icc 0 1) s := by
        intro s _
        have hr : HasDerivAt (fun r : ℝ => ((r * t : ℝ) : ℂ)) (t : ℂ) s := by
          have := ((hasDerivAt_id s).mul_const t).ofReal_comp
          simpa using this
        have hlin : HasDerivAt (fun r : ℝ => 2 * (Real.pi : ℂ) * Complex.I * ((r * t : ℝ) : ℂ))
            (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ)) s := by
          simpa [mul_assoc] using hr.const_mul (2 * (Real.pi : ℂ) * Complex.I)
        have hexp : HasDerivAt (fun r : ℝ => ePhase (r * t))
            (ePhase (s * t) * (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ))) s := by
          unfold ePhase; exact hlin.cexp
        have hsub := (hexp.sub_const (1 : ℂ)).sub hlin
        convert hsub.hasDerivWithinAt using 1
        ring
      have hbd := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv
        (fun s hs => by
          rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
            Complex.norm_I, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, mul_one,
            Real.norm_eq_abs]
          have h1 := hePhase_lin (s * t)
          have hst : |s * t| ≤ |t| := by
            rw [abs_mul, abs_of_nonneg hs.1]
            exact mul_le_of_le_one_left (abs_nonneg t) hs.2
          calc ‖ePhase (s * t) - 1‖ * (2 * Real.pi * |t|)
              ≤ (2 * Real.pi * |s * t|) * (2 * Real.pi * |t|) :=
                mul_le_mul_of_nonneg_right h1 (by positivity)
            _ ≤ (2 * Real.pi * |t|) * (2 * Real.pi * |t|) :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hst (by positivity)) (by positivity)
            _ = (2 * Real.pi * |t|) ^ 2 := by ring)
        (convex_Icc 0 1) (Set.left_mem_Icc.2 zero_le_one) (Set.right_mem_Icc.2 zero_le_one)
      simpa [ePhase_zero] using hbd
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    let M : ℝ := (2 * Real.pi) ^ (k + 2) * ∫ u : Space 3, ‖u‖ ^ (k + 2) * ‖g u‖
    have hM_nn : 0 ≤ M := mul_nonneg (by positivity)
      (integral_nonneg fun u => mul_nonneg (pow_nonneg (norm_nonneg u) _) (norm_nonneg _))
    have hrem_le : ∀ h : Space 3,
        ‖F k (ξ + h) - F k ξ - eqv (F (k + 1) ξ) h‖ ≤ M * ‖h‖ ^ 2 := by
      intro h
      refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v => ?_
      let evk : ContinuousMultilinearMap ℝ (fun _ : Fin k => Space 3) ℂ →L[ℝ] ℂ :=
        ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => Space 3) ℂ v
      let evk1 : ContinuousMultilinearMap ℝ (fun _ : Fin (k + 1) => Space 3) ℂ →L[ℝ] ℂ :=
        ContinuousMultilinearMap.apply ℝ (fun _ : Fin (k + 1) => Space 3) ℂ (Fin.cons h v)
      have h1 : (F k (ξ + h)) v = ∫ u : Space 3, (g u * ePhase (-inner ℝ u (ξ + h))) * K k u v := by
        simpa [F, evk] using (evk.integral_comp_comm (hint_F k (ξ + h))).symm
      have h2 : (F k ξ) v = ∫ u : Space 3, (g u * ePhase (-inner ℝ u ξ)) * K k u v := by
        simpa [F, evk] using (evk.integral_comp_comm (hint_F k ξ)).symm
      have h3 : (eqv (F (k + 1) ξ) h) v =
          ∫ u : Space 3, (g u * ePhase (-inner ℝ u ξ) * L_u u h) * K k u v := by
        have ha : (eqv (F (k + 1) ξ) h) v = (F (k + 1) ξ) (Fin.cons h v) := rfl
        rw [ha]
        have hb := (evk1.integral_comp_comm (hint_F (k + 1) ξ)).symm
        change _ = _
        rw [show (F (k + 1) ξ) (Fin.cons h v) = evk1 (F (k + 1) ξ) from rfl, hb]
        refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
        change (g u * ePhase (-inner ℝ u ξ)) * K (k + 1) u (Fin.cons h v) = _
        have hstep := congr_fun (congr_arg (fun f => f h) (hK_step k u)) v
        simp only [continuousMultilinearCurryLeftEquiv_apply, ContinuousLinearMap.smulRight_apply,
          smul_apply, smul_eq_mul] at hstep
        rw [hstep]; ring
      have hint1 : Integrable (fun u : Space 3 => (g u * ePhase (-inner ℝ u (ξ + h))) * K k u v) volume :=
        evk.integrable_comp (hint_F k (ξ + h))
      have hint2 : Integrable (fun u : Space 3 => (g u * ePhase (-inner ℝ u ξ)) * K k u v) volume :=
        evk.integrable_comp (hint_F k ξ)
      have hint3 : Integrable (fun u : Space 3 => (g u * ePhase (-inner ℝ u ξ) * L_u u h) * K k u v) volume := by
        have h3' := evk1.integrable_comp (hint_F (k + 1) ξ)
        refine h3'.congr (Filter.Eventually.of_forall fun u => ?_)
        change (g u * ePhase (-inner ℝ u ξ)) * K (k + 1) u (Fin.cons h v) = _
        have hstep := congr_fun (congr_arg (fun f => f h) (hK_step k u)) v
        simp only [continuousMultilinearCurryLeftEquiv_apply, ContinuousLinearMap.smulRight_apply,
          smul_apply, smul_eq_mul] at hstep
        rw [hstep]; ring
      have heval : (F k (ξ + h) - F k ξ - eqv (F (k + 1) ξ) h) v =
          ∫ u : Space 3,
            (g u * ePhase (-inner ℝ u ξ) * (ePhase (-inner ℝ u h) - 1 - L_u u h)) * K k u v := by
        simp only [sub_apply]
        rw [h1, h2, h3, ← integral_sub hint1 hint2]
        have hint12 : Integrable (fun u : Space 3 =>
            g u * ePhase (-inner ℝ u (ξ + h)) * K k u v - g u * ePhase (-inner ℝ u ξ) * K k u v) volume :=
          hint1.sub hint2
        rw [← integral_sub hint12 hint3]
        refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
        dsimp only
        have hph : ePhase (-inner ℝ u (ξ + h)) = ePhase (-inner ℝ u ξ) * ePhase (-inner ℝ u h) := by
          rw [inner_add_right, neg_add, ePhase_add]
        rw [hph]; ring
      rw [heval]
      have hdom : Integrable (fun u : Space 3 =>
          ((2 * Real.pi) ^ (k + 2) * ‖h‖ ^ 2 * ∏ i, ‖v i‖) * (‖u‖ ^ (k + 2) * ‖g u‖)) volume :=
        (hg_mom (k + 2)).const_mul _
      calc ‖∫ u : Space 3,
              (g u * ePhase (-inner ℝ u ξ) * (ePhase (-inner ℝ u h) - 1 - L_u u h)) * K k u v‖
          ≤ ∫ u : Space 3,
              ‖(g u * ePhase (-inner ℝ u ξ) * (ePhase (-inner ℝ u h) - 1 - L_u u h)) * K k u v‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ u : Space 3,
              ((2 * Real.pi) ^ (k + 2) * ‖h‖ ^ 2 * ∏ i, ‖v i‖) * (‖u‖ ^ (k + 2) * ‖g u‖) := by
            refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
              hdom (Filter.Eventually.of_forall fun u => ?_)
            dsimp only
            have hrem_u : ‖ePhase (-inner ℝ u h) - 1 - L_u u h‖ ≤
                (2 * Real.pi) ^ 2 * ‖u‖ ^ 2 * ‖h‖ ^ 2 := by
              have hLu : L_u u h = 2 * (Real.pi : ℂ) * Complex.I * ((-inner ℝ u h : ℝ) : ℂ) := by
                rw [hL_apply]; push_cast; ring
              rw [hLu]
              have hq := hePhase_quad (-inner ℝ u h)
              have habs : |-inner ℝ u h| ≤ ‖u‖ * ‖h‖ := by
                rw [abs_neg]; exact abs_real_inner_le_norm u h
              calc ‖ePhase (-inner ℝ u h) - 1 -
                      2 * (Real.pi : ℂ) * Complex.I * ((-inner ℝ u h : ℝ) : ℂ)‖
                  ≤ (2 * Real.pi * |-inner ℝ u h|) ^ 2 := hq
                _ ≤ (2 * Real.pi * (‖u‖ * ‖h‖)) ^ 2 := by
                    gcongr
                _ = (2 * Real.pi) ^ 2 * ‖u‖ ^ 2 * ‖h‖ ^ 2 := by ring
            have hKu : ‖K k u v‖ ≤ (2 * Real.pi) ^ k * ‖u‖ ^ k * ∏ i, ‖v i‖ := by
              calc ‖K k u v‖ ≤ ‖K k u‖ * ∏ i, ‖v i‖ := ContinuousMultilinearMap.le_opNorm _ v
                _ ≤ ((2 * Real.pi) ^ k * ‖u‖ ^ k) * ∏ i, ‖v i‖ :=
                    mul_le_mul_of_nonneg_right (hK_norm k u)
                      (Finset.prod_nonneg fun i _ => norm_nonneg (v i))
            rw [norm_mul, norm_mul, norm_mul, ePhase_norm, mul_one]
            calc ‖g u‖ * ‖ePhase (-inner ℝ u h) - 1 - L_u u h‖ * ‖K k u v‖
                ≤ ‖g u‖ * ((2 * Real.pi) ^ 2 * ‖u‖ ^ 2 * ‖h‖ ^ 2) *
                    ((2 * Real.pi) ^ k * ‖u‖ ^ k * ∏ i, ‖v i‖) := by
                  have hnn1 : 0 ≤ ‖g u‖ * ‖ePhase (-inner ℝ u h) - 1 - L_u u h‖ := by positivity
                  refine mul_le_mul (mul_le_mul_of_nonneg_left hrem_u (norm_nonneg _)) hKu
                    (norm_nonneg _) (by positivity)
              _ = ((2 * Real.pi) ^ (k + 2) * ‖h‖ ^ 2 * ∏ i, ‖v i‖) * (‖u‖ ^ (k + 2) * ‖g u‖) := by
                  rw [pow_add, pow_add]; ring
        _ = M * ‖h‖ ^ 2 * ∏ i, ‖v i‖ := by
            rw [integral_const_mul]; dsimp [M]; ring
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    refine Metric.eventually_nhds_iff.2 ⟨c / (M + 1), by positivity, fun h hh => ?_⟩
    rw [dist_zero_right] at hh
    calc ‖F k (ξ + h) - F k ξ - eqv (F (k + 1) ξ) h‖
        ≤ M * ‖h‖ ^ 2 := hrem_le h
      _ = (M * ‖h‖) * ‖h‖ := by ring
      _ ≤ c * ‖h‖ := by
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg h)
          have h1 : M * ‖h‖ ≤ (M + 1) * (c / (M + 1)) :=
            mul_le_mul (by linarith) hh.le (norm_nonneg h) (by positivity)
          rwa [mul_div_cancel₀ _ (by linarith : (M + 1 : ℝ) ≠ 0)] at h1
  -- Prove `iteratedFDeriv ℝ k (𝓕 g) = F k` and `ContDiff ℝ k (𝓕 g)` by induction on `k`
  have hiter_eq : ∀ k : ℕ, iteratedFDeriv ℝ k (𝓕 g) = F k := by
    intro k
    induction k with
    | zero =>
      ext ξ v
      rw [iteratedFDeriv_zero_apply, ← fourierTransform_eq_fourier_3d, fourierTransform]
      dsimp [F]
      let ev : ContinuousMultilinearMap ℝ (fun _ : Fin 0 => Space 3) ℂ →L[ℝ] ℂ :=
        ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => Space 3) ℂ v
      have h1 := ev.integral_comp_comm (hint_F 0 ξ)
      change _ = ev (∫ u : Space 3, (g u * ePhase (-inner ℝ u ξ)) • K 0 u)
      rw [← h1]
      refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
      simp [ev, hK_apply]
    | succ k ih =>
      ext ξ v
      rw [iteratedFDeriv_succ_apply_left, ih]
      have hfd := (hF_fderiv k ξ).fderiv
      rw [hfd, continuousMultilinearCurryLeftEquiv_apply]
      congr 1
      ext i
      exact Fin.cases rfl (fun _ => rfl) i
  have hcd : ContDiff ℝ (∞ : WithTop ℕ∞) (𝓕 g) := by
    rw [contDiff_infty]
    intro k
    refine contDiff_iff_continuous_differentiable.2 ⟨fun m _ => ?_, fun m _ => ?_⟩
    · rw [hiter_eq m]
      exact continuous_iff_continuousAt.2 fun ξ => (hF_fderiv m ξ).continuousAt
    · rw [hiter_eq m]
      exact fun ξ => (hF_fderiv m ξ).differentiableAt
  refine ⟨hcd, fun k ξ v => ?_, fun k ξ => ?_⟩
  · rw [hiter_eq k]
    dsimp [F]
    let ev : ContinuousMultilinearMap ℝ (fun _ : Fin k => Space 3) ℂ →L[ℝ] ℂ :=
      ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => Space 3) ℂ v
    have h1 := ev.integral_comp_comm (hint_F k ξ)
    change ev (∫ u : Space 3, (g u * ePhase (-inner ℝ u ξ)) • K k u) = _
    rw [← h1]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    simp [ev, hK_apply, mul_comm, mul_assoc, mul_left_comm]
  · rw [hiter_eq k]
    dsimp [F]
    calc ‖∫ u : Space 3, (g u * ePhase (-inner ℝ u ξ)) • K k u‖
        ≤ ∫ u : Space 3, ‖(g u * ePhase (-inner ℝ u ξ)) • K k u‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ u : Space 3, (2 * Real.pi) ^ k * (‖u‖ ^ k * ‖g u‖) := by
          refine integral_mono (hint_F k ξ).norm ((hg_mom k).const_mul _) fun u => ?_
          rw [norm_smul, norm_mul, ePhase_norm, mul_one]
          calc ‖g u‖ * ‖K k u‖ ≤ ‖g u‖ * ((2 * Real.pi) ^ k * ‖u‖ ^ k) :=
                mul_le_mul_of_nonneg_left (hK_norm k u) (norm_nonneg _)
            _ = (2 * Real.pi) ^ k * (‖u‖ ^ k * ‖g u‖) := by ring
      _ = (2 * Real.pi) ^ k * ∫ u : Space 3, ‖u‖ ^ k * ‖g u‖ := integral_const_mul _ _

/-- `L²` bound on `iteratedFDeriv ℝ k (𝓕 g)` in terms of weighted `L²` norm of `g`. -/
lemma integral_norm_iteratedFDeriv_fourier_sq_le
    (k : ℕ) (g : Space 3 → ℂ) (hg_meas : AEStronglyMeasurable g volume)
    (hg_mom : ∀ m : ℕ, Integrable (fun u : Space 3 => ‖u‖ ^ m * ‖g u‖) volume)
    (hg_sob : Integrable (fun u : Space 3 => (1 + ‖u‖ ^ 2) ^ k * ‖g u‖ ^ 2) volume) :
    (∫ ξ : Space 3, ‖iteratedFDeriv ℝ k (𝓕 g) ξ‖ ^ 2) ≤
      (6 * Real.pi) ^ (2 * k) * ∫ u : Space 3, (1 + ‖u‖ ^ 2) ^ k * ‖g u‖ ^ 2 := by
  have ⟨hcd, hform, hpt_bd⟩ := fourier_contDiff_and_iteratedFDeriv g hg_meas hg_mom
  let e : Fin 3 → Space 3 := fun i => EuclideanSpace.single i (1 : ℝ)
  -- Pointwise operator norm bound by summing over basis evaluations `α : Fin k → Fin 3`
  have hop_le : ∀ ξ : Space 3,
      ‖iteratedFDeriv ℝ k (𝓕 g) ξ‖ ≤
        ∑ α : Fin k → Fin 3, ‖iteratedFDeriv ℝ k (𝓕 g) ξ (fun j => e (α j))‖ := by
    intro ξ
    let M := iteratedFDeriv ℝ k (𝓕 g) ξ
    refine ContinuousMultilinearMap.opNorm_le_bound
      (Finset.sum_nonneg fun _ _ => norm_nonneg _) fun v => ?_
    have hv_exp : ∀ j : Fin k, v j = ∑ i : Fin 3, (v j i) • e i := by
      intro j
      ext r
      simp [e, EuclideanSpace.single, PiLp.ofLp_single, Pi.single_apply]
    have hM_exp : M v = ∑ α : Fin k → Fin 3,
        (∏ j : Fin k, v j (α j)) • M (fun j => e (α j)) := by
      have h1 : M v = M (fun j => ∑ i : Fin 3, (v j i) • e i) := by
        congr 1; funext j; exact hv_exp j
      rw [h1, ContinuousMultilinearMap.map_sum_finset]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [ContinuousMultilinearMap.map_smul_univ]
    rw [hM_exp]
    calc ‖∑ α : Fin k → Fin 3, (∏ j : Fin k, v j (α j)) • M (fun j => e (α j))‖
        ≤ ∑ α : Fin k → Fin 3, ‖(∏ j : Fin k, v j (α j)) • M (fun j => e (α j))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ α : Fin k → Fin 3, ‖M (fun j => e (α j))‖ * ∏ j : Fin k, ‖v j‖ := by
          refine Finset.sum_le_sum fun α _ => ?_
          rw [norm_smul, Real.norm_eq_abs, abs_prod, mul_comm]
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          gcongr with j _
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (v j) (α j)
      _ = (∑ α : Fin k → Fin 3, ‖M (fun j => e (α j))‖) * ∏ j : Fin k, ‖v j‖ :=
          (Finset.sum_mul _ _ _).symm
  -- For each `α : Fin k → Fin 3`, `ξ ↦ M ξ (e ∘ α)` is `𝓕 (g_α)`
  let g_α : (Fin k → Fin 3) → Space 3 → ℂ := fun α u =>
    (∏ j : Fin k, (-2 * (Real.pi : ℂ) * Complex.I * (u (α j) : ℂ))) * g u
  have hF_α : ∀ (α : Fin k → Fin 3) (ξ : Space 3),
      iteratedFDeriv ℝ k (𝓕 g) ξ (fun j => e (α j)) = 𝓕 (g_α α) ξ := by
    intro α ξ
    rw [hform k ξ (fun j => e (α j)), ← fourierTransform_eq_fourier_3d, fourierTransform]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    dsimp [g_α]
    have hinner : ∀ j : Fin k, inner ℝ u (e (α j)) = u (α j) := fun j => by
      simp [e, EuclideanSpace.inner_single_right]
    simp_rw [hinner]
  have hg_α_int : ∀ α : Fin k → Fin 3, Integrable (g_α α) volume := by
    intro α
    have hmeas : AEStronglyMeasurable (g_α α) volume := by
      have hpoly : Continuous (fun u : Space 3 =>
          ∏ j : Fin k, (-2 * (Real.pi : ℂ) * Complex.I * (u (α j) : ℂ))) := by
        fun_prop
      exact hpoly.aestronglyMeasurable.mul hg_meas
    refine ((hg_mom k).const_mul ((2 * Real.pi) ^ k)).mono' hmeas (Filter.Eventually.of_forall fun u => ?_)
    dsimp [g_α]
    rw [norm_mul, norm_prod]
    have hprod_le : ∏ j : Fin k, ‖-2 * (Real.pi : ℂ) * Complex.I * (u (α j) : ℂ)‖ ≤
        (2 * Real.pi) ^ k * ‖u‖ ^ k := by
      calc ∏ j : Fin k, ‖-2 * (Real.pi : ℂ) * Complex.I * (u (α j) : ℂ)‖
          ≤ ∏ _j : Fin k, (2 * Real.pi * ‖u‖) := by
            gcongr with j _
            rw [norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_real,
              Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, Complex.norm_real]
            exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le u (α j)) (by positivity)
        _ = (2 * Real.pi * ‖u‖) ^ k := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        _ = (2 * Real.pi) ^ k * ‖u‖ ^ k := mul_pow _ _ _
    calc (∏ j : Fin k, ‖-2 * (Real.pi : ℂ) * Complex.I * (u (α j) : ℂ)‖) * ‖g u‖
        ≤ ((2 * Real.pi) ^ k * ‖u‖ ^ k) * ‖g u‖ :=
          mul_le_mul_of_nonneg_right hprod_le (norm_nonneg _)
      _ = (2 * Real.pi) ^ k * (‖u‖ ^ k * ‖g u‖) := by ring
  have hg_α_L2 : ∀ α : Fin k → Fin 3, MemLp (g_α α) 2 volume := by
    intro α
    rw [memLp_two_iff_integrable_sq_norm (hg_α_int α).aestronglyMeasurable]
    refine (hg_sob.const_mul ((2 * Real.pi) ^ (2 * k))).mono'
      ((hg_α_int α).aestronglyMeasurable.norm.pow 2) (Filter.Eventually.of_forall fun u => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    dsimp [g_α]
    rw [norm_mul, norm_prod, mul_pow]
    have hprod_le : (∏ j : Fin k, ‖-2 * (Real.pi : ℂ) * Complex.I * (u (α j) : ℂ)‖) ^ 2 ≤
        (2 * Real.pi) ^ (2 * k) * (1 + ‖u‖ ^ 2) ^ k := by
      have h1 : ∏ j : Fin k, ‖-2 * (Real.pi : ℂ) * Complex.I * (u (α j) : ℂ)‖ ≤
          (2 * Real.pi) ^ k * ‖u‖ ^ k := by
        calc ∏ j : Fin k, ‖-2 * (Real.pi : ℂ) * Complex.I * (u (α j) : ℂ)‖
            ≤ ∏ _j : Fin k, (2 * Real.pi * ‖u‖) := by
              gcongr with j _
              rw [norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_real,
                Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, Complex.norm_real]
              exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le u (α j)) (by positivity)
          _ = (2 * Real.pi) ^ k * ‖u‖ ^ k := by
              rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow]
      calc (∏ j : Fin k, ‖-2 * (Real.pi : ℂ) * Complex.I * (u (α j) : ℂ)‖) ^ 2
          ≤ ((2 * Real.pi) ^ k * ‖u‖ ^ k) ^ 2 :=
            sq_le_sq' (by linarith [Finset.prod_nonneg (fun j (_ : j ∈ Finset.univ) => norm_nonneg (-2 * (Real.pi : ℂ) * Complex.I * (u (α j) : ℂ)))]) h1
        _ = (2 * Real.pi) ^ (2 * k) * (‖u‖ ^ 2) ^ k := by
            rw [mul_pow, ← pow_mul (2 * Real.pi) k 2, mul_comm k 2, ← pow_mul ‖u‖ k 2, mul_comm k 2, pow_mul ‖u‖ 2 k]
        _ ≤ (2 * Real.pi) ^ (2 * k) * (1 + ‖u‖ ^ 2) ^ k := by
            refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _) (by linarith) k) (by positivity)
    calc (∏ j : Fin k, ‖-2 * (Real.pi : ℂ) * Complex.I * (u (α j) : ℂ)‖) ^ 2 * ‖g u‖ ^ 2
        ≤ ((2 * Real.pi) ^ (2 * k) * (1 + ‖u‖ ^ 2) ^ k) * ‖g u‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hprod_le (sq_nonneg _)
      _ = (2 * Real.pi) ^ (2 * k) * ((1 + ‖u‖ ^ 2) ^ k * ‖g u‖ ^ 2) := by ring
  have hF_α_L2_int : ∀ α : Fin k → Fin 3, Integrable (fun ξ : Space 3 => ‖𝓕 (g_α α) ξ‖ ^ 2) volume := by
    intro α
    have hae := fourier_ae_eq_L2_3d (g_α α) (hg_α_int α) (hg_α_L2 α)
    exact ((Lp.memLp (𝓕 ((hg_α_L2 α).toLp (g_α α)) : Lp ℂ 2 volume)).ae_eq hae.symm).norm.integrable_sq
  -- Combine via Cauchy-Schwarz over `α : Fin k → Fin 3` (cardinality `3^k`)
  have hpt_sq : ∀ ξ : Space 3,
      ‖iteratedFDeriv ℝ k (𝓕 g) ξ‖ ^ 2 ≤
        ((3 : ℝ) ^ k) * ∑ α : Fin k → Fin 3, ‖𝓕 (g_α α) ξ‖ ^ 2 := by
    intro ξ
    have h1 := hop_le ξ
    simp_rw [hF_α] at h1
    have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin k → Fin 3)))
      (f := fun α => ‖𝓕 (g_α α) ξ‖)
    have hcard : ((Finset.univ : Finset (Fin k → Fin 3)).card : ℝ) = (3 : ℝ) ^ k := by
      simp [Fintype.card_fun, Fintype.card_fin]
    rw [hcard] at hcs
    calc ‖iteratedFDeriv ℝ k (𝓕 g) ξ‖ ^ 2
        ≤ (∑ α : Fin k → Fin 3, ‖𝓕 (g_α α) ξ‖) ^ 2 :=
          sq_le_sq' (by linarith [norm_nonneg (iteratedFDeriv ℝ k (𝓕 g) ξ)]) h1
      _ ≤ (3 : ℝ) ^ k * ∑ α : Fin k → Fin 3, ‖𝓕 (g_α α) ξ‖ ^ 2 := hcs
  have hint_lhs : Integrable (fun ξ : Space 3 => ‖iteratedFDeriv ℝ k (𝓕 g) ξ‖ ^ 2) volume := by
    have hcont : Continuous (fun ξ : Space 3 => ‖iteratedFDeriv ℝ k (𝓕 g) ξ‖ ^ 2) :=
      ((hcd.continuous_iteratedFDeriv (by simp)).norm).pow 2
    refine ((integrable_finset_sum' Finset.univ fun α _ => hF_α_L2_int α).const_mul ((3 : ℝ) ^ k)).mono'
      hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun ξ => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hpt_sq ξ
  calc ∫ ξ : Space 3, ‖iteratedFDeriv ℝ k (𝓕 g) ξ‖ ^ 2
      ≤ ∫ ξ : Space 3, (3 : ℝ) ^ k * ∑ α : Fin k → Fin 3, ‖𝓕 (g_α α) ξ‖ ^ 2 :=
        integral_mono hint_lhs ((integrable_finset_sum' Finset.univ fun α _ => hF_α_L2_int α).const_mul _) hpt_sq
    _ = (3 : ℝ) ^ k * ∑ α : Fin k → Fin 3, ∫ ξ : Space 3, ‖𝓕 (g_α α) ξ‖ ^ 2 := by
        rw [integral_const_mul, integral_finset_sum' Finset.univ fun α _ => hF_α_L2_int α]
    _ = (3 : ℝ) ^ k * ∑ α : Fin k → Fin 3, ∫ u : Space 3, ‖g_α α u‖ ^ 2 := by
        congr 1
        refine Finset.sum_congr rfl fun α _ => integral_norm_sq_fourier_3d (g_α α) (hg_α_int α) (hg_α_L2 α)
    _ ≤ (3 : ℝ) ^ k * ∑ _α : Fin k → Fin 3, ((2 * Real.pi) ^ (2 * k) * ∫ u : Space 3, (1 + ‖u‖ ^ 2) ^ k * ‖g u‖ ^ 2) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun α _ => ?_) (by positivity)
        rw [← integral_const_mul]
        refine integral_mono (hg_α_L2 α).norm.integrable_sq (hg_sob.const_mul _) fun u => ?_
        dsimp [g_α]
        rw [norm_mul, norm_prod, mul_pow]
        have h1 : (∏ j : Fin k, ‖-2 * (Real.pi : ℂ) * Complex.I * (u (α j) : ℂ)‖) ^ 2 ≤
            (2 * Real.pi) ^ (2 * k) * (1 + ‖u‖ ^ 2) ^ k := by
          have h0 : ∏ j : Fin k, ‖-2 * (Real.pi : ℂ) * Complex.I * (u (α j) : ℂ)‖ ≤
              (2 * Real.pi) ^ k * ‖u‖ ^ k := by
            calc ∏ j : Fin k, ‖-2 * (Real.pi : ℂ) * Complex.I * (u (α j) : ℂ)‖
                ≤ ∏ _j : Fin k, (2 * Real.pi * ‖u‖) := by
                  gcongr with j _
                  rw [norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_real,
                    Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, Complex.norm_real]
                  exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le u (α j)) (by positivity)
              _ = (2 * Real.pi) ^ k * ‖u‖ ^ k := by
                  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow]
          calc (∏ j : Fin k, ‖-2 * (Real.pi : ℂ) * Complex.I * (u (α j) : ℂ)‖) ^ 2
              ≤ ((2 * Real.pi) ^ k * ‖u‖ ^ k) ^ 2 :=
                sq_le_sq' (by linarith [Finset.prod_nonneg (fun j (_ : j ∈ Finset.univ) => norm_nonneg (-2 * (Real.pi : ℂ) * Complex.I * (u (α j) : ℂ)))]) h0
            _ = (2 * Real.pi) ^ (2 * k) * (‖u‖ ^ 2) ^ k := by
                rw [mul_pow, ← pow_mul (2 * Real.pi) k 2, mul_comm k 2, ← pow_mul ‖u‖ k 2, mul_comm k 2, pow_mul ‖u‖ 2 k]
            _ ≤ (2 * Real.pi) ^ (2 * k) * (1 + ‖u‖ ^ 2) ^ k :=
                mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _) (by linarith) k) (by positivity)
        calc (∏ j : Fin k, ‖-2 * (Real.pi : ℂ) * Complex.I * (u (α j) : ℂ)‖) ^ 2 * ‖g u‖ ^ 2
            ≤ ((2 * Real.pi) ^ (2 * k) * (1 + ‖u‖ ^ 2) ^ k) * ‖g u‖ ^ 2 :=
              mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
          _ = (2 * Real.pi) ^ (2 * k) * ((1 + ‖u‖ ^ 2) ^ k * ‖g u‖ ^ 2) := by ring
    _ = (6 * Real.pi) ^ (2 * k) * ∫ u : Space 3, (1 + ‖u‖ ^ 2) ^ k * ‖g u‖ ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        have h6 : (6 * Real.pi) ^ (2 * k) = (3 : ℝ) ^ k * ((3 : ℝ) ^ k * (2 * Real.pi) ^ (2 * k)) := by
          rw [show (6 * Real.pi : ℝ) = 3 * (2 * Real.pi) by ring, mul_pow,
            show (3 : ℝ) ^ (2 * k) = (3 : ℝ) ^ k * (3 : ℝ) ^ k by rw [← pow_add, two_mul]]
          ring
        rw [h6]; ring

/-- 1D IBP along coordinate `i : Fin 3` for `C_c^∞(Space 3)`:
`𝓕⁻ (∂_i v) u = (-2π i u_i) * 𝓕⁻ v u`. -/
private lemma fourierInv_deriv_coord_eq (i : Fin 3) (v : Space 3 → ℂ)
    (hv_cd : ContDiff ℝ (∞ : WithTop ℕ∞) v) (hv_cs : HasCompactSupport v) (u : Space 3) :
    𝓕⁻ (fun ξ : Space 3 => deriv (fun t : ℝ => v (ξ + t • EuclideanSpace.single i 1)) 0) u =
      (-2 * (Real.pi : ℂ) * Complex.I * (u i : ℂ)) * 𝓕⁻ v u := by
  let dv : Space 3 → ℂ := fun ξ => deriv (fun t : ℝ => v (ξ + t • EuclideanSpace.single i 1)) 0
  have hdv_eq : ∀ ξ : Space 3, dv ξ = fderiv ℝ v ξ (EuclideanSpace.single i 1) := by
    intro ξ
    have hpath : HasDerivAt (fun t : ℝ => ξ + t • EuclideanSpace.single i 1) (EuclideanSpace.single i 1) 0 := by
      simpa using (hasDerivAt_const (0 : ℝ) ξ).fun_add ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single i 1))
    have h0 : ξ + (0 : ℝ) • EuclideanSpace.single i 1 = ξ := by simp
    have hfd : HasFDerivAt v (fderiv ℝ v ξ) (ξ + (0 : ℝ) • EuclideanSpace.single i 1) := by
      rw [h0]; exact (hv_cd.differentiable (by simp) ξ).hasFDerivAt
    have hcomp := hfd.comp_hasDerivAt 0 hpath
    simpa [dv, Function.comp_def] using hcomp.deriv
  have hdv_cd : ContDiff ℝ (∞ : WithTop ℕ∞) dv := by
    have heq : dv = fun ξ => (ContinuousLinearMap.apply ℝ ℂ (EuclideanSpace.single i 1)) (fderiv ℝ v ξ) := by
      ext ξ; exact hdv_eq ξ
    rw [heq]
    exact (ContinuousLinearMap.apply ℝ ℂ (EuclideanSpace.single i 1)).contDiff.comp
      (hv_cd.fderiv_right (m := (∞ : WithTop ℕ∞)) (by simp))
  have hdv_cs : HasCompactSupport dv := by
    refine HasCompactSupport.of_support_subset_isCompact hv_cs.isCompact fun ξ hξ => ?_
    by_contra hnot
    apply hξ
    have hEq : v =ᶠ[nhds ξ] (fun _ => (0 : ℂ)) := by
      filter_upwards [hv_cs.isCompact.isClosed.isOpen_compl.mem_nhds hnot] with y hy
      exact image_eq_zero_of_notMem_tsupport hy
    rw [hdv_eq, hEq.fderiv_eq, fderiv_const_apply]; simp
  -- Choose `R > 0` with `tsupport v ⊆ closedBall 0 R`
  obtain ⟨R0, hR0⟩ := hv_cs.isCompact.isBounded.subset_closedBall (0 : Space 3)
  let R : ℝ := max R0 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hv_zero_out : ∀ ξ : Space 3, R < ‖ξ‖ → v ξ = 0 := by
    intro ξ hξ
    by_contra hne
    have hmem : ξ ∈ Metric.closedBall (0 : Space 3) R0 := hR0 (subset_tsupport v hne)
    rw [Metric.mem_closedBall, dist_zero_right] at hmem
    linarith [le_max_left R0 1]
  -- Split `Space 3 ≃ ℝ × (Fin 2 → ℝ)` along coordinate `i`
  let toL : (Fin 3 → ℝ) → Space 3 := (WithLp.equiv 2 (Fin 3 → ℝ)).symm
  have hmp_toL : MeasurePreserving toL volume volume := PiLp.volume_preserving_toLp (Fin 3)
  have hemb_toL : MeasurableEmbedding toL := (PiLp.homeomorph 2 (fun _ : Fin 3 => ℝ)).symm.measurableEmbedding
  let e_split : (Fin 3 → ℝ) ≃ᵐ ℝ × (Fin 2 → ℝ) := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) i
  have hmp_split : MeasurePreserving e_split volume (volume.prod volume) :=
    MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) i
  let Φ : ℝ × (Fin 2 → ℝ) → Space 3 := fun p => toL (e_split.symm p)
  have hmp_Φ : MeasurePreserving Φ (volume.prod volume) volume :=
    hmp_toL.comp hmp_split.symm
  have hemb_Φ : MeasurableEmbedding Φ := hemb_toL.comp e_split.symm.measurableEmbedding
  have hΦ_shift : ∀ (s t : ℝ) (y : Fin 2 → ℝ),
      Φ (s, y) + t • EuclideanSpace.single i 1 = Φ (s + t, y) := by
    intro s t y
    ext j
    simp only [Φ, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, EuclideanSpace.single,
      PiLp.ofLp_single, Pi.single_apply]
    change e_split.symm (s, y) j + t * (if j = i then 1 else 0) = e_split.symm (s + t, y) j
    by_cases hji : j = i
    · subst hji
      simp [e_split, MeasurableEquiv.piFinSuccAbove_symm_apply]
    · simp [e_split, MeasurableEquiv.piFinSuccAbove_symm_apply, hji]
      obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hji
      simp [Fin.insertNth_apply_succAbove]
  have hΦ_inner : ∀ (s : ℝ) (y : Fin 2 → ℝ),
      inner ℝ u (Φ (s, y)) = u i * s + ∑ j : Fin 2, u (i.succAbove j) * y j := by
    intro s y
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_succAbove _ i]
    congr 1
    · change (toL (e_split.symm (s, y))) i * u i = u i * s
      simp [toL, e_split, MeasurableEquiv.piFinSuccAbove_symm_apply, mul_comm]
    · refine Finset.sum_congr rfl fun j _ => ?_
      change (toL (e_split.symm (s, y))) (i.succAbove j) * u (i.succAbove j) = u (i.succAbove j) * y j
      simp [toL, e_split, MeasurableEquiv.piFinSuccAbove_symm_apply, mul_comm]
  rw [← invFourierTransform_eq_fourierInv_3d, ← invFourierTransform_eq_fourierInv_3d]
  unfold invFourierTransform
  rw [← hmp_Φ.integral_comp hemb_Φ (fun ξ => dv ξ * ePhase (inner ℝ u ξ)),
      ← hmp_Φ.integral_comp hemb_Φ (fun ξ => v ξ * ePhase (inner ℝ u ξ))]
  have hint_dv_p : Integrable (fun p : ℝ × (Fin 2 → ℝ) => dv (Φ p) * ePhase (inner ℝ u (Φ p)))
      (volume.prod volume) := by
    have hint_3d : Integrable (fun ξ : Space 3 => dv ξ * ePhase (inner ℝ u ξ)) volume :=
      ((hdv_cd.continuous.mul (continuous_ePhase.comp
        (continuous_inner.comp (continuous_const.prodMk continuous_id)))).integrable_of_hasCompactSupport
        hdv_cs.mul_right)
    exact (hmp_Φ.integrable_comp_emb hemb_Φ).2 hint_3d
  have hint_v_p : Integrable (fun p : ℝ × (Fin 2 → ℝ) => v (Φ p) * ePhase (inner ℝ u (Φ p)))
      (volume.prod volume) := by
    have hint_3d : Integrable (fun ξ : Space 3 => v ξ * ePhase (inner ℝ u ξ)) volume :=
      ((hv_cd.continuous.mul (continuous_ePhase.comp
        (continuous_inner.comp (continuous_const.prodMk continuous_id)))).integrable_of_hasCompactSupport
        hv_cs.mul_right)
    exact (hmp_Φ.integrable_comp_emb hemb_Φ).2 hint_3d
  rw [integral_prod_symm _ hint_dv_p, integral_prod_symm _ hint_v_p, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  let C_y : ℝ := ∑ j : Fin 2, u (i.succAbove j) * y j
  have h1d : ∀ s : ℝ, dv (Φ (s, y)) = deriv (fun r : ℝ => v (Φ (r, y))) s := by
    intro s
    dsimp [dv]
    have hrew : (fun t : ℝ => v (Φ (s, y) + t • EuclideanSpace.single i 1)) =
        fun t => v (Φ (s + t, y)) := funext fun t => by rw [hΦ_shift]
    rw [hrew]
    have hcd_line : ContDiff ℝ (∞ : WithTop ℕ∞) (fun r : ℝ => v (Φ (r, y))) := by
      have hΦ_line : (fun r : ℝ => v (Φ (r, y))) = fun r => v (Φ (0, y) + r • EuclideanSpace.single i 1) := by
        ext r; rw [hΦ_shift, zero_add]
      rw [hΦ_line]
      exact hv_cd.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
    have hadd0 : s + (0 : ℝ) = s := add_zero s
    have hline_d : HasDerivAt (fun r : ℝ => v (Φ (r, y))) (deriv (fun r : ℝ => v (Φ (r, y))) s) (s + 0) := by
      rw [hadd0]; exact (hcd_line.differentiable (by simp) s).hasDerivAt
    have hd := hline_d.comp_const_add s (0 : ℝ)
    simpa [Function.comp_def] using hd.deriv
  -- Rewrite both sides as interval integrals on `[-R-1, R+1]`
  let a : ℝ := -(R + 1)
  let b : ℝ := R + 1
  have hab : a ≤ b := by dsimp [a, b]; linarith
  have hline_zero : ∀ s : ℝ, s ∉ Icc (-R) R → v (Φ (s, y)) = 0 := by
    intro s hs
    have habs : R < |s| := by
      by_contra hle; push Not at hle; exact hs (abs_le.1 hle)
    have hnorm : R < ‖Φ (s, y)‖ := by
      have hle : |s| ≤ ‖Φ (s, y)‖ := by
        have h := PiLp.norm_apply_le (Φ (s, y)) i
        have hi : (Φ (s, y)) i = s := by
          change (toL (e_split.symm (s, y))) i = s
          simp [toL, e_split, MeasurableEquiv.piFinSuccAbove_symm_apply]
        rw [hi, Real.norm_eq_abs] at h
        exact h
      linarith
    exact hv_zero_out _ hnorm
  have hline_cd : ContDiff ℝ (∞ : WithTop ℕ∞) (fun r : ℝ => v (Φ (r, y))) := by
    have hΦ_line : (fun r : ℝ => v (Φ (r, y))) = fun r => v (Φ (0, y) + r • EuclideanSpace.single i 1) := by
      ext r; rw [hΦ_shift, zero_add]
    rw [hΦ_line]
    exact hv_cd.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
  have hderiv_zero : ∀ s : ℝ, s ∉ Icc (-R) R → deriv (fun r : ℝ => v (Φ (r, y))) s = 0 := by
    intro s hs
    have hEq : (fun r : ℝ => v (Φ (r, y))) =ᶠ[nhds s] (fun _ => (0 : ℂ)) := by
      filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hs] with r hr; exact hline_zero r hr
    rw [hEq.deriv_eq, deriv_const]
  have hint_L : (∫ s : ℝ, dv (Φ (s, y)) * ePhase (inner ℝ u (Φ (s, y)))) =
      ePhase C_y * ∫ s in a..b, deriv (fun r : ℝ => v (Φ (r, y))) s * ePhase (u i * s) := by
    have hrew : (fun s : ℝ => dv (Φ (s, y)) * ePhase (inner ℝ u (Φ (s, y)))) =
        fun s => ePhase C_y * (deriv (fun r : ℝ => v (Φ (r, y))) s * ePhase (u i * s)) := by
      ext s; rw [h1d s, hΦ_inner s y, ePhase_add]; ring
    rw [hrew, integral_const_mul, intervalIntegral.integral_of_le hab]
    congr 1
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun s hs => by
      have hnot : s ∉ Icc (-R) R := fun h => hs ⟨by dsimp [a]; linarith [h.1], by dsimp [b]; linarith [h.2]⟩
      simp [hderiv_zero s hnot]).symm
  have hint_R : (∫ s : ℝ, v (Φ (s, y)) * ePhase (inner ℝ u (Φ (s, y)))) =
      ePhase C_y * ∫ s in a..b, v (Φ (s, y)) * ePhase (u i * s) := by
    have hrew : (fun s : ℝ => v (Φ (s, y)) * ePhase (inner ℝ u (Φ (s, y)))) =
        fun s => ePhase C_y * (v (Φ (s, y)) * ePhase (u i * s)) := by
      ext s; rw [hΦ_inner s y, ePhase_add]; ring
    rw [hrew, integral_const_mul, intervalIntegral.integral_of_le hab]
    congr 1
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun s hs => by
      have hnot : s ∉ Icc (-R) R := fun h => hs ⟨by dsimp [a]; linarith [h.1], by dsimp [b]; linarith [h.2]⟩
      simp [hline_zero s hnot]).symm
  dsimp only
  rw [hint_L, hint_R]
  -- Apply FTC to `s ↦ v (Φ (s, y)) * ePhase (u i * s)` on `[a, b]`
  have hF_deriv : ∀ s ∈ uIcc a b,
      HasDerivAt (fun r : ℝ => v (Φ (r, y)) * ePhase (u i * r))
        (deriv (fun r : ℝ => v (Φ (r, y))) s * ePhase (u i * s) +
          (2 * (Real.pi : ℂ) * Complex.I * (u i : ℂ)) * (v (Φ (s, y)) * ePhase (u i * s))) s := by
    intro s _
    have h1 := (hline_cd.differentiable (by simp) s).hasDerivAt
    have h2 : HasDerivAt (fun r : ℝ => ePhase (u i * r))
        ((2 * (Real.pi : ℂ) * Complex.I * (u i : ℂ)) * ePhase (u i * s)) s := by
      unfold ePhase
      have hlin : HasDerivAt (fun r : ℝ => 2 * (Real.pi : ℂ) * Complex.I * ((u i * r : ℝ) : ℂ))
          (2 * (Real.pi : ℂ) * Complex.I * (u i : ℂ)) s := by
        have hrew : (fun r : ℝ => 2 * (Real.pi : ℂ) * Complex.I * ((u i * r : ℝ) : ℂ)) =
            fun r : ℝ => (2 * (Real.pi : ℂ) * Complex.I * (u i : ℂ)) * (r : ℂ) := by
          ext r; push_cast; ring
        rw [hrew]
        simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).const_mul
          (2 * (Real.pi : ℂ) * Complex.I * (u i : ℂ))
      simpa [mul_comm] using hlin.cexp
    convert h1.mul h2 using 1; ring
  have hint1 : IntervalIntegrable (fun s => deriv (fun r : ℝ => v (Φ (r, y))) s * ePhase (u i * s)) volume a b :=
    ((hline_cd.continuous_deriv (by simp)).mul
      (continuous_ePhase.comp (continuous_const.mul continuous_id))).intervalIntegrable a b
  have hint2 : IntervalIntegrable (fun s => v (Φ (s, y)) * ePhase (u i * s)) volume a b :=
    (hline_cd.continuous.mul
      (continuous_ePhase.comp (continuous_const.mul continuous_id))).intervalIntegrable a b
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv (hint1.add (hint2.const_mul _))
  rw [intervalIntegral.integral_add hint1 (hint2.const_mul _), intervalIntegral.integral_const_mul] at hftc
  have hvb : v (Φ (b, y)) = 0 := hline_zero b (fun h => by dsimp [b] at h; linarith [h.2])
  have hva : v (Φ (a, y)) = 0 := hline_zero a (fun h => by dsimp [a] at h; linarith [h.1])
  rw [hvb, hva, zero_mul, zero_mul, sub_self] at hftc
  have hsol : (∫ s in a..b, deriv (fun r : ℝ => v (Φ (r, y))) s * ePhase (u i * s)) =
      (-2 * (Real.pi : ℂ) * Complex.I * (u i : ℂ)) * ∫ s in a..b, v (Φ (s, y)) * ePhase (u i * s) := by
    have := eq_neg_of_add_eq_zero_left hftc
    rw [this]; ring
  rw [hsol]; ring

private lemma LapOp_contDiff_and_compactSupport (v : Space 3 → ℂ)
    (hv_cd : ContDiff ℝ (∞ : WithTop ℕ∞) v) (hv_cs : HasCompactSupport v) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (LapOp v) ∧ HasCompactSupport (LapOp v) := by
  have hd2_eq : ∀ (i : Fin 3) (ξ : Space 3),
      iteratedDeriv 2 (fun t : ℝ => v (ξ + t • EuclideanSpace.single i 1)) 0 =
        iteratedFDeriv ℝ 2 v ξ (fun _ => EuclideanSpace.single i 1) := by
    intro i ξ
    let e := EuclideanSpace.single i (1 : ℝ)
    have h1 : ∀ s : ℝ, deriv (fun t : ℝ => v (ξ + t • e)) s = fderiv ℝ v (ξ + s • e) e := by
      intro s
      have hpath : HasDerivAt (fun t : ℝ => ξ + t • e) e s := by
        simpa using (hasDerivAt_const s ξ).fun_add ((hasDerivAt_id s).smul_const e)
      exact ((hv_cd.differentiable (by simp) (ξ + s • e)).hasFDerivAt.comp_hasDerivAt s hpath).deriv
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    have hfn : deriv (fun t : ℝ => v (ξ + t • e)) = fun s => fderiv ℝ v (ξ + s • e) e := funext h1
    rw [hfn]
    have hpath0 : HasDerivAt (fun s : ℝ => ξ + s • e) e 0 := by
      simpa using (hasDerivAt_const (0 : ℝ) ξ).fun_add ((hasDerivAt_id (0 : ℝ)).smul_const e)
    have h0 : ξ + (0 : ℝ) • e = ξ := by simp
    have hfd : HasFDerivAt (fderiv ℝ v) (fderiv ℝ (fderiv ℝ v) ξ) (ξ + (0 : ℝ) • e) := by
      rw [h0]; exact ((hv_cd.fderiv_right (m := (∞ : WithTop ℕ∞)) (by simp)).differentiable (by simp) ξ).hasFDerivAt
    have hcomp := ((ContinuousLinearMap.apply ℝ ℂ e).hasFDerivAt.comp (ξ + (0 : ℝ) • e) hfd).comp_hasDerivAt 0 hpath0
    have hval : (ContinuousLinearMap.apply ℝ ℂ e) (fderiv ℝ (fderiv ℝ v) ξ e) =
        iteratedFDeriv ℝ 2 v ξ (fun _ => e) := by
      rw [ContinuousLinearMap.apply_apply, iteratedFDeriv_two_apply]
    simpa [Function.comp_def, zero_smul, add_zero, hval] using hcomp.deriv
  have hcd : ContDiff ℝ (∞ : WithTop ℕ∞) (LapOp v) := by
    have hrew : LapOp v = fun ξ => v ξ - ((4 * Real.pi ^ 2 : ℝ) : ℂ)⁻¹ *
        ∑ i : Fin 3, (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => Space 3) ℂ
          (fun _ => EuclideanSpace.single i 1)) (iteratedFDeriv ℝ 2 v ξ) := by
      ext ξ; unfold LapOp; simp_rw [hd2_eq]; rfl
    rw [hrew]
    refine hv_cd.sub (contDiff_const.mul (ContDiff.sum fun i _ => ?_))
    exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => Space 3) ℂ
      (fun _ => EuclideanSpace.single i 1)).contDiff.comp
      (hv_cd.iteratedFDeriv_right (m := (∞ : WithTop ℕ∞)) (by simp))
  have hcs : HasCompactSupport (LapOp v) := by
    refine HasCompactSupport.of_support_subset_isCompact hv_cs.isCompact fun ξ hξ => ?_
    by_contra hnot
    apply hξ
    have hEq : v =ᶠ[nhds ξ] (fun _ => (0 : ℂ)) := by
      filter_upwards [hv_cs.isCompact.isClosed.isOpen_compl.mem_nhds hnot] with y hy
      exact image_eq_zero_of_notMem_tsupport hy
    have hv0 : v ξ = 0 := hEq.self_of_nhds
    have hd0 : iteratedFDeriv ℝ 2 v ξ = 0 := by
      rw [(hEq.iteratedFDeriv ℝ 2).eq_of_nhds, iteratedFDeriv_const_of_ne (by norm_num)]; rfl
    unfold LapOp
    simp_rw [hd2_eq, hd0]
    simp [hv0]
  exact ⟨hcd, hcs⟩

private lemma fourierInv_LapOp_eq (v : Space 3 → ℂ)
    (hv_cd : ContDiff ℝ (∞ : WithTop ℕ∞) v) (hv_cs : HasCompactSupport v) (u : Space 3) :
    𝓕⁻ (LapOp v) u = ((1 + ‖u‖ ^ 2 : ℝ) : ℂ) * 𝓕⁻ v u := by
  let dv : Fin 3 → Space 3 → ℂ := fun i ξ => deriv (fun t : ℝ => v (ξ + t • EuclideanSpace.single i 1)) 0
  have hdv_cd : ∀ i : Fin 3, ContDiff ℝ (∞ : WithTop ℕ∞) (dv i) := by
    intro i
    have heq : dv i = fun ξ => (ContinuousLinearMap.apply ℝ ℂ (EuclideanSpace.single i 1)) (fderiv ℝ v ξ) := by
      ext ξ
      have hpath : HasDerivAt (fun t : ℝ => ξ + t • EuclideanSpace.single i 1) (EuclideanSpace.single i 1) 0 := by
        simpa using (hasDerivAt_const (0 : ℝ) ξ).fun_add ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single i 1))
      have h0 : ξ + (0 : ℝ) • EuclideanSpace.single i 1 = ξ := by simp
      have hfd : HasFDerivAt v (fderiv ℝ v ξ) (ξ + (0 : ℝ) • EuclideanSpace.single i 1) := by
        rw [h0]; exact (hv_cd.differentiable (by simp) ξ).hasFDerivAt
      simpa [dv, Function.comp_def] using (hfd.comp_hasDerivAt 0 hpath).deriv
    rw [heq]
    exact (ContinuousLinearMap.apply ℝ ℂ (EuclideanSpace.single i 1)).contDiff.comp
      (hv_cd.fderiv_right (m := (∞ : WithTop ℕ∞)) (by simp))
  have hdv_cs : ∀ i : Fin 3, HasCompactSupport (dv i) := by
    intro i
    refine HasCompactSupport.of_support_subset_isCompact hv_cs.isCompact fun ξ hξ => ?_
    by_contra hnot; apply hξ
    have hEq : v =ᶠ[nhds ξ] (fun _ => (0 : ℂ)) := by
      filter_upwards [hv_cs.isCompact.isClosed.isOpen_compl.mem_nhds hnot] with y hy
      exact image_eq_zero_of_notMem_tsupport hy
    have hpath : HasDerivAt (fun t : ℝ => ξ + t • EuclideanSpace.single i 1) (EuclideanSpace.single i 1) 0 := by
      simpa using (hasDerivAt_const (0 : ℝ) ξ).fun_add ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single i 1))
    have h0 : ξ + (0 : ℝ) • EuclideanSpace.single i 1 = ξ := by simp
    have hfd : HasFDerivAt v (fderiv ℝ v ξ) (ξ + (0 : ℝ) • EuclideanSpace.single i 1) := by
      rw [h0]; exact (hv_cd.differentiable (by simp) ξ).hasFDerivAt
    have h1 : deriv (fun t : ℝ => v (ξ + t • EuclideanSpace.single i 1)) 0 =
        fderiv ℝ v ξ (EuclideanSpace.single i 1) := by
      simpa [Function.comp_def] using (hfd.comp_hasDerivAt 0 hpath).deriv
    dsimp [dv]; rw [h1, hEq.fderiv_eq, fderiv_const_apply]; simp
  have hd2_eq : ∀ (i : Fin 3) (ξ : Space 3),
      iteratedDeriv 2 (fun t : ℝ => v (ξ + t • EuclideanSpace.single i 1)) 0 =
        deriv (fun t : ℝ => dv i (ξ + t • EuclideanSpace.single i 1)) 0 := by
    intro i ξ
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    congr 1
    ext t
    dsimp [dv]
    have hrew : (fun s : ℝ => v (ξ + t • EuclideanSpace.single i 1 + s • EuclideanSpace.single i 1)) =
        fun s => v (ξ + (t + s) • EuclideanSpace.single i 1) := by
      ext s; congr 1; rw [add_smul, add_assoc]
    rw [hrew]
    have hcd_line : ContDiff ℝ (∞ : WithTop ℕ∞) (fun r : ℝ => v (ξ + r • EuclideanSpace.single i 1)) :=
      hv_cd.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
    have hadd0 : t + (0 : ℝ) = t := add_zero t
    have hline_d : HasDerivAt (fun r : ℝ => v (ξ + r • EuclideanSpace.single i 1))
        (deriv (fun r : ℝ => v (ξ + r • EuclideanSpace.single i 1)) t) (t + 0) := by
      rw [hadd0]; exact (hcd_line.differentiable (by simp) t).hasDerivAt
    have hd := hline_d.comp_const_add t (0 : ℝ)
    simpa [Function.comp_def] using hd.deriv.symm
  have hd2_fi : ∀ i : Fin 3,
      𝓕⁻ (fun ξ : Space 3 => iteratedDeriv 2 (fun t : ℝ => v (ξ + t • EuclideanSpace.single i 1)) 0) u =
        (-4 * (Real.pi : ℂ) ^ 2 * ((u i) ^ 2 : ℂ)) * 𝓕⁻ v u := by
    intro i
    simp_rw [hd2_eq i]
    rw [fourierInv_deriv_coord_eq i (dv i) (hdv_cd i) (hdv_cs i) u,
      fourierInv_deriv_coord_eq i v hv_cd hv_cs u]
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    calc (-2 * (Real.pi : ℂ) * Complex.I * (u i : ℂ)) *
          ((-2 * (Real.pi : ℂ) * Complex.I * (u i : ℂ)) * 𝓕⁻ v u)
        = 4 * (Real.pi : ℂ) ^ 2 * Complex.I ^ 2 * (u i : ℂ) ^ 2 * 𝓕⁻ v u := by ring
      _ = (-4 * (Real.pi : ℂ) ^ 2 * ((u i) ^ 2 : ℂ)) * 𝓕⁻ v u := by rw [hI2]; ring
  -- Linearity of `𝓕⁻` on `LapOp v`
  rw [← invFourierTransform_eq_fourierInv_3d]
  unfold invFourierTransform LapOp
  have hint_v : Integrable (fun ξ : Space 3 => v ξ * ePhase (inner ℝ u ξ)) volume :=
    (hv_cd.continuous.mul (continuous_ePhase.comp
      (continuous_inner.comp (continuous_const.prodMk continuous_id)))).integrable_of_hasCompactSupport
      hv_cs.mul_right
  have hint_d2 : ∀ i : Fin 3,
      Integrable (fun ξ : Space 3 =>
        iteratedDeriv 2 (fun t : ℝ => v (ξ + t • EuclideanSpace.single i 1)) 0 * ePhase (inner ℝ u ξ))
        volume := by
    intro i
    simp_rw [hd2_eq i]
    have hdd_eq : ∀ ξ : Space 3,
        deriv (fun t : ℝ => dv i (ξ + t • EuclideanSpace.single i 1)) 0 =
          (ContinuousLinearMap.apply ℝ ℂ (EuclideanSpace.single i 1)) (fderiv ℝ (dv i) ξ) := by
      intro ξ
      have hpath : HasDerivAt (fun t : ℝ => ξ + t • EuclideanSpace.single i 1) (EuclideanSpace.single i 1) 0 := by
        simpa using (hasDerivAt_const (0 : ℝ) ξ).fun_add ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single i 1))
      have h0 : ξ + (0 : ℝ) • EuclideanSpace.single i 1 = ξ := by simp
      have hfd : HasFDerivAt (dv i) (fderiv ℝ (dv i) ξ) (ξ + (0 : ℝ) • EuclideanSpace.single i 1) := by
        rw [h0]; exact ((hdv_cd i).differentiable (by simp) ξ).hasFDerivAt
      exact (hfd.comp_hasDerivAt 0 hpath).deriv
    have hdd_cd : ContDiff ℝ (∞ : WithTop ℕ∞) (fun ξ => deriv (fun t : ℝ => dv i (ξ + t • EuclideanSpace.single i 1)) 0) := by
      rw [show (fun ξ => deriv (fun t : ℝ => dv i (ξ + t • EuclideanSpace.single i 1)) 0) =
          fun ξ => (ContinuousLinearMap.apply ℝ ℂ (EuclideanSpace.single i 1)) (fderiv ℝ (dv i) ξ) from funext hdd_eq]
      exact (ContinuousLinearMap.apply ℝ ℂ (EuclideanSpace.single i 1)).contDiff.comp
        ((hdv_cd i).fderiv_right (m := (∞ : WithTop ℕ∞)) (by simp))
    have hdd_cs : HasCompactSupport (fun ξ => deriv (fun t : ℝ => dv i (ξ + t • EuclideanSpace.single i 1)) 0) := by
      refine HasCompactSupport.of_support_subset_isCompact (hdv_cs i).isCompact fun ξ hξ => ?_
      by_contra hnot; apply hξ
      have hEq : dv i =ᶠ[nhds ξ] (fun _ => (0 : ℂ)) := by
        filter_upwards [(hdv_cs i).isCompact.isClosed.isOpen_compl.mem_nhds hnot] with y hy
        exact image_eq_zero_of_notMem_tsupport hy
      change deriv (fun t : ℝ => dv i (ξ + t • EuclideanSpace.single i 1)) 0 = 0
      rw [hdd_eq ξ, hEq.fderiv_eq, fderiv_const_apply]; simp
    exact (hdd_cd.continuous.mul (continuous_ePhase.comp
      (continuous_inner.comp (continuous_const.prodMk continuous_id)))).integrable_of_hasCompactSupport
      hdd_cs.mul_right
  have hrew : (fun ξ : Space 3 =>
      (v ξ - ((4 * Real.pi ^ 2 : ℝ) : ℂ)⁻¹ *
        ∑ i : Fin 3, iteratedDeriv 2 (fun t : ℝ => v (ξ + t • EuclideanSpace.single i 1)) 0) *
        ePhase (inner ℝ u ξ)) =
      fun ξ => v ξ * ePhase (inner ℝ u ξ) -
        ((4 * Real.pi ^ 2 : ℝ) : ℂ)⁻¹ *
          ∑ i : Fin 3, iteratedDeriv 2 (fun t : ℝ => v (ξ + t • EuclideanSpace.single i 1)) 0 * ePhase (inner ℝ u ξ) := by
    ext ξ; rw [sub_mul, mul_assoc, Finset.sum_mul]
  rw [hrew, integral_sub hint_v ((integrable_finset_sum' Finset.univ fun i _ => hint_d2 i).const_mul _),
    integral_const_mul, integral_finset_sum' Finset.univ fun i _ => hint_d2 i]
  have hconv : ∀ i : Fin 3,
      (∫ ξ : Space 3, iteratedDeriv 2 (fun t : ℝ => v (ξ + t • EuclideanSpace.single i 1)) 0 * ePhase (inner ℝ u ξ)) =
        (-4 * (Real.pi : ℂ) ^ 2 * ((u i) ^ 2 : ℂ)) * 𝓕⁻ v u := by
    intro i
    simpa [invFourierTransform, ← invFourierTransform_eq_fourierInv_3d] using hd2_fi i
  simp_rw [hconv]
  have hbase : (∫ ξ : Space 3, v ξ * ePhase (inner ℝ u ξ)) = 𝓕⁻ v u := by
    simpa [invFourierTransform] using invFourierTransform_eq_fourierInv_3d v u
  rw [hbase, ← Finset.sum_mul]
  have hnorm_sq : ‖u‖ ^ 2 = ∑ i : Fin 3, (u i) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; refine Finset.sum_congr rfl fun i _ => by simp [Real.norm_eq_abs, sq_abs]
  have hpi : ((4 * Real.pi ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by positivity)
  have hsum_alg : ((4 * Real.pi ^ 2 : ℝ) : ℂ)⁻¹ *
      (∑ i : Fin 3, (-4 * (Real.pi : ℂ) ^ 2 * ((u i) ^ 2 : ℂ))) = -((‖u‖ ^ 2 : ℝ) : ℂ) := by
    rw [hnorm_sq, Complex.ofReal_sum]
    have hfac : (∑ i : Fin 3, (-4 * (Real.pi : ℂ) ^ 2 * ((u i) ^ 2 : ℂ))) =
        (-((4 * Real.pi ^ 2 : ℝ) : ℂ)) * ∑ i : Fin 3, (((u i) ^ 2 : ℝ) : ℂ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by push_cast; ring
    rw [hfac, ← mul_assoc, mul_neg, inv_mul_cancel₀ hpi, neg_one_mul]
  rw [← mul_assoc, hsum_alg]
  push_cast; ring

private lemma fourierInv_LapOp_iter (m : ℕ) (v : Space 3 → ℂ)
    (hv_cd : ContDiff ℝ (∞ : WithTop ℕ∞) v) (hv_cs : HasCompactSupport v) (u : Space 3) :
    𝓕⁻ (LapOp^[m] v) u = (((1 + ‖u‖ ^ 2) ^ m : ℝ) : ℂ) * 𝓕⁻ v u := by
  induction m generalizing v with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply]
    obtain ⟨hcd1, hcs1⟩ := LapOp_contDiff_and_compactSupport v hv_cd hv_cs
    rw [ih (LapOp v) hcd1 hcs1, fourierInv_LapOp_eq v hv_cd hv_cs u]
    push_cast; ring

private lemma LapOp_iter_contDiff_and_compactSupport (m : ℕ) (v : Space 3 → ℂ)
    (hv_cd : ContDiff ℝ (∞ : WithTop ℕ∞) v) (hv_cs : HasCompactSupport v) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (LapOp^[m] v) ∧ HasCompactSupport (LapOp^[m] v) := by
  induction m generalizing v with
  | zero => exact ⟨hv_cd, hv_cs⟩
  | succ m ih =>
    rw [Function.iterate_succ_apply]
    obtain ⟨hcd1, hcs1⟩ := LapOp_contDiff_and_compactSupport v hv_cd hv_cs
    exact ih (LapOp v) hcd1 hcs1

/-- Exact Helmholtz identity `H_norm_sq J' v = ∫ ξ, ‖(LapOp^[J'] v) ξ‖ ^ 2` for `v ∈ C_c^∞(Space 3)`. -/
lemma H_norm_sq_eq_integral_LapOp_iter (J' : ℕ) (v : Space 3 → ℂ)
    (hv_cd : ContDiff ℝ (∞ : WithTop ℕ∞) v) (hv_cs : HasCompactSupport v) :
    H_norm_sq J' v = ∫ ξ : Space 3, ‖(LapOp^[J'] v) ξ‖ ^ 2 := by
  obtain ⟨hcd, hcs⟩ := LapOp_iter_contDiff_and_compactSupport J' v hv_cd hv_cs
  have h1 : Integrable (LapOp^[J'] v) volume := hcd.continuous.integrable_of_hasCompactSupport hcs
  have h2 : MemLp (LapOp^[J'] v) 2 volume := hcd.continuous.memLp_of_hasCompactSupport hcs
  rw [← integral_norm_sq_fourierInv_3d (LapOp^[J'] v) h1 h2]
  unfold H_norm_sq
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  dsimp only
  rw [fourierInv_LapOp_iter J' v hv_cd hv_cs u, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (pow_nonneg (by positivity) _), mul_pow, ← pow_mul, mul_comm J' 2]

/-- Pointwise derivative bound for `LapOp^[m] v` in terms of `iteratedFDeriv` of `v`. -/
private lemma norm_iteratedFDeriv_LapOp_iter_le (m : ℕ) :
    ∀ (k : ℕ) (v : Space 3 → ℂ), ContDiff ℝ (∞ : WithTop ℕ∞) v → ∀ ξ : Space 3,
      ‖iteratedFDeriv ℝ k (LapOp^[m] v) ξ‖ ≤
        ∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) * ‖iteratedFDeriv ℝ (k + 2 * j) v ξ‖ := by
  have hone : ∀ (k : ℕ) (w : Space 3 → ℂ), ContDiff ℝ (∞ : WithTop ℕ∞) w → ∀ ξ : Space 3,
      ‖iteratedFDeriv ℝ k (LapOp w) ξ‖ ≤
        ‖iteratedFDeriv ℝ k w ξ‖ + ‖iteratedFDeriv ℝ (k + 2) w ξ‖ := by
    intro k w hw ξ
    have hd2_eq : ∀ (i : Fin 3) (x : Space 3),
        iteratedDeriv 2 (fun t : ℝ => w (x + t • EuclideanSpace.single i 1)) 0 =
          iteratedFDeriv ℝ 2 w x (fun _ => EuclideanSpace.single i 1) := by
      intro i x
      let e := EuclideanSpace.single i (1 : ℝ)
      have h1 : ∀ s : ℝ, deriv (fun t : ℝ => w (x + t • e)) s = fderiv ℝ w (x + s • e) e := by
        intro s
        have hpath : HasDerivAt (fun t : ℝ => x + t • e) e s := by
          simpa using (hasDerivAt_const s x).fun_add ((hasDerivAt_id s).smul_const e)
        exact ((hw.differentiable (by simp) (x + s • e)).hasFDerivAt.comp_hasDerivAt s hpath).deriv
      rw [iteratedDeriv_succ, iteratedDeriv_one, show deriv (fun t : ℝ => w (x + t • e)) =
        fun s => fderiv ℝ w (x + s • e) e from funext h1]
      have hpath0 : HasDerivAt (fun s : ℝ => x + s • e) e 0 := by
        simpa using (hasDerivAt_const (0 : ℝ) x).fun_add ((hasDerivAt_id (0 : ℝ)).smul_const e)
      have h0 : x + (0 : ℝ) • e = x := by simp
      have hfd : HasFDerivAt (fderiv ℝ w) (fderiv ℝ (fderiv ℝ w) x) (x + (0 : ℝ) • e) := by
        rw [h0]; exact ((hw.fderiv_right (m := (∞ : WithTop ℕ∞)) (by simp)).differentiable (by simp) x).hasFDerivAt
      have hcomp := ((ContinuousLinearMap.apply ℝ ℂ e).hasFDerivAt.comp (x + (0 : ℝ) • e) hfd).comp_hasDerivAt 0 hpath0
      have hval : (ContinuousLinearMap.apply ℝ ℂ e) (fderiv ℝ (fderiv ℝ w) x e) =
          iteratedFDeriv ℝ 2 w x (fun _ => e) := by
        rw [ContinuousLinearMap.apply_apply, iteratedFDeriv_two_apply]
      simpa [Function.comp_def, zero_smul, add_zero, hval] using hcomp.deriv
    have hcd_i : ∀ i : Fin 3, ContDiff ℝ (∞ : WithTop ℕ∞)
        (fun x : Space 3 => iteratedFDeriv ℝ 2 w x (fun _ => EuclideanSpace.single i 1)) := fun i =>
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => Space 3) ℂ
        (fun _ => EuclideanSpace.single i 1)).contDiff.comp
        (hw.iteratedFDeriv_right (m := (∞ : WithTop ℕ∞)) (by simp))
    have hbound_i : ∀ i : Fin 3,
        ‖iteratedFDeriv ℝ k (fun x : Space 3 => iteratedFDeriv ℝ 2 w x (fun _ => EuclideanSpace.single i 1)) ξ‖ ≤
          ‖iteratedFDeriv ℝ (k + 2) w ξ‖ := by
      intro i
      let e := EuclideanSpace.single i (1 : ℝ)
      have he1 : ‖e‖ = 1 := by simp [e]
      have hstep : ∀ (n : ℕ) (f : Space 3 → ℂ), ContDiff ℝ (∞ : WithTop ℕ∞) f →
          ‖iteratedFDeriv ℝ n (fun x : Space 3 => fderiv ℝ f x e) ξ‖ ≤
            ‖iteratedFDeriv ℝ (n + 1) f ξ‖ := by
        intro n f hf
        let ev1 := ContinuousLinearMap.apply ℝ ℂ e
        have hcomp := ev1.iteratedFDeriv_comp_left
          ((hf.fderiv_right (m := (∞ : WithTop ℕ∞)) (by simp)).contDiffAt (x := ξ))
          (by simp : (n : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))
        change ‖iteratedFDeriv ℝ n (ev1 ∘ fderiv ℝ f) ξ‖ ≤ _
        rw [hcomp]
        refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _) fun v => ?_
        simp only [ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply,
          ev1, ContinuousLinearMap.apply_apply]
        have hsucc : iteratedFDeriv ℝ (n + 1) f ξ (Fin.snoc v e) =
            iteratedFDeriv ℝ n (fderiv ℝ f) ξ v e := by
          rw [iteratedFDeriv_succ_apply_right, Fin.init_snoc, Fin.snoc_last]
        rw [← hsucc]
        have hle := ContinuousMultilinearMap.le_opNorm (iteratedFDeriv ℝ (n + 1) f ξ) (Fin.snoc v e)
        rw [Fin.prod_univ_castSucc, Fin.snoc_last, he1, mul_one] at hle
        simpa [Fin.snoc_castSucc] using hle
      let w1 : Space 3 → ℂ := fun x => fderiv ℝ w x e
      have hw1_cd : ContDiff ℝ (∞ : WithTop ℕ∞) w1 :=
        (ContinuousLinearMap.apply ℝ ℂ e).contDiff.comp (hw.fderiv_right (m := (∞ : WithTop ℕ∞)) (by simp))
      have hw2_eq : (fun x : Space 3 => iteratedFDeriv ℝ 2 w x (fun _ => e)) =
          fun x => fderiv ℝ w1 x e := by
        ext x
        have h1 : fderiv ℝ w1 x = (ContinuousLinearMap.apply ℝ ℂ e).comp (fderiv ℝ (fderiv ℝ w) x) :=
          ((ContinuousLinearMap.apply ℝ ℂ e).hasFDerivAt.comp x
            (((hw.fderiv_right (m := (∞ : WithTop ℕ∞)) (by simp)).differentiable (by simp) x).hasFDerivAt)).fderiv
        rw [h1, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply, iteratedFDeriv_two_apply]
      rw [show (fun x : Space 3 => iteratedFDeriv ℝ 2 w x (fun _ => EuclideanSpace.single i 1)) =
        fun x => fderiv ℝ w1 x e from hw2_eq]
      exact (hstep k w1 hw1_cd).trans (hstep (k + 1) w hw)
    have hLap_rew : LapOp w = w - (fun x : Space 3 => ((4 * Real.pi ^ 2 : ℝ) : ℂ)⁻¹ •
        ∑ i : Fin 3, iteratedFDeriv ℝ 2 w x (fun _ => EuclideanSpace.single i 1)) := by
      ext x; unfold LapOp; simp_rw [hd2_eq]; simp
    have hcd_sum : ContDiff ℝ (∞ : WithTop ℕ∞)
        (fun x : Space 3 => ∑ i : Fin 3, iteratedFDeriv ℝ 2 w x (fun _ => EuclideanSpace.single i 1)) :=
      ContDiff.sum fun i _ => hcd_i i
    rw [hLap_rew, iteratedFDeriv_sub_apply (hw.contDiffAt.of_le (by simp))
      ((hcd_sum.const_smul _).contDiffAt.of_le (by simp))]
    have hsum_smul : iteratedFDeriv ℝ k (fun x : Space 3 => ((4 * Real.pi ^ 2 : ℝ) : ℂ)⁻¹ •
        ∑ i : Fin 3, iteratedFDeriv ℝ 2 w x (fun _ => EuclideanSpace.single i 1)) ξ =
        ((4 * Real.pi ^ 2 : ℝ) : ℂ)⁻¹ •
          ∑ i : Fin 3, iteratedFDeriv ℝ k
            (fun x : Space 3 => iteratedFDeriv ℝ 2 w x (fun _ => EuclideanSpace.single i 1)) ξ := by
      change iteratedFDeriv ℝ k (((4 * Real.pi ^ 2 : ℝ) : ℂ)⁻¹ •
        fun x : Space 3 => ∑ i : Fin 3, iteratedFDeriv ℝ 2 w x (fun _ => EuclideanSpace.single i 1)) ξ = _
      rw [iteratedFDeriv_const_smul_apply (hcd_sum.contDiffAt.of_le (by simp))]
      congr 1
      let f0 : Space 3 → ℂ := fun x => iteratedFDeriv ℝ 2 w x (fun _ => EuclideanSpace.single (0 : Fin 3) 1)
      let f1 : Space 3 → ℂ := fun x => iteratedFDeriv ℝ 2 w x (fun _ => EuclideanSpace.single (1 : Fin 3) 1)
      let f2 : Space 3 → ℂ := fun x => iteratedFDeriv ℝ 2 w x (fun _ => EuclideanSpace.single (2 : Fin 3) 1)
      have h3 : (fun x : Space 3 => ∑ i : Fin 3, iteratedFDeriv ℝ 2 w x (fun _ => EuclideanSpace.single i 1)) =
          (f0 + f1) + f2 := by
        ext x; simp [f0, f1, f2, Fin.sum_univ_three]
      have hcd01 : ContDiffAt ℝ (∞ : WithTop ℕ∞) (f0 + f1) ξ := (hcd_i 0).contDiffAt.add (hcd_i 1).contDiffAt
      rw [h3, iteratedFDeriv_add_apply (hcd01.of_le (by simp)) ((hcd_i 2).contDiffAt.of_le (by simp)),
        iteratedFDeriv_add_apply ((hcd_i 0).contDiffAt.of_le (by simp))
          ((hcd_i 1).contDiffAt.of_le (by simp)),
        Fin.sum_univ_three]
    rw [hsum_smul]
    calc ‖iteratedFDeriv ℝ k w ξ - ((4 * Real.pi ^ 2 : ℝ) : ℂ)⁻¹ •
            ∑ i : Fin 3, iteratedFDeriv ℝ k
              (fun x : Space 3 => iteratedFDeriv ℝ 2 w x (fun _ => EuclideanSpace.single i 1)) ξ‖
        ≤ ‖iteratedFDeriv ℝ k w ξ‖ +
            ‖((4 * Real.pi ^ 2 : ℝ) : ℂ)⁻¹ • ∑ i : Fin 3, iteratedFDeriv ℝ k
              (fun x : Space 3 => iteratedFDeriv ℝ 2 w x (fun _ => EuclideanSpace.single i 1)) ξ‖ :=
          norm_sub_le _ _
      _ ≤ ‖iteratedFDeriv ℝ k w ξ‖ + ‖iteratedFDeriv ℝ (k + 2) w ξ‖ := by
          refine add_le_add le_rfl ?_
          rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
          have hsum_le : ‖∑ i : Fin 3, iteratedFDeriv ℝ k
              (fun x : Space 3 => iteratedFDeriv ℝ 2 w x (fun _ => EuclideanSpace.single i 1)) ξ‖ ≤
              3 * ‖iteratedFDeriv ℝ (k + 2) w ξ‖ := by
            calc _ ≤ ∑ i : Fin 3, ‖iteratedFDeriv ℝ k
                    (fun x : Space 3 => iteratedFDeriv ℝ 2 w x (fun _ => EuclideanSpace.single i 1)) ξ‖ :=
                  norm_sum_le _ _
              _ ≤ ∑ _i : Fin 3, ‖iteratedFDeriv ℝ (k + 2) w ξ‖ := Finset.sum_le_sum fun i _ => hbound_i i
              _ = 3 * ‖iteratedFDeriv ℝ (k + 2) w ξ‖ := by simp
          have hpi3 : (4 * Real.pi ^ 2)⁻¹ * 3 ≤ 1 := by
            have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
            rw [inv_mul_le_iff₀ (by positivity), mul_one]; nlinarith
          calc (4 * Real.pi ^ 2)⁻¹ * ‖∑ i : Fin 3, iteratedFDeriv ℝ k
                (fun x : Space 3 => iteratedFDeriv ℝ 2 w x (fun _ => EuclideanSpace.single i 1)) ξ‖
              ≤ (4 * Real.pi ^ 2)⁻¹ * (3 * ‖iteratedFDeriv ℝ (k + 2) w ξ‖) :=
                mul_le_mul_of_nonneg_left hsum_le (by positivity)
            _ = ((4 * Real.pi ^ 2)⁻¹ * 3) * ‖iteratedFDeriv ℝ (k + 2) w ξ‖ := by ring
            _ ≤ 1 * ‖iteratedFDeriv ℝ (k + 2) w ξ‖ :=
                mul_le_mul_of_nonneg_right hpi3 (norm_nonneg _)
            _ = ‖iteratedFDeriv ℝ (k + 2) w ξ‖ := one_mul _
  induction m with
  | zero => intro k v _ ξ; simp
  | succ m ih =>
    intro k v hv ξ
    have hcd_m : ContDiff ℝ (∞ : WithTop ℕ∞) (LapOp^[m] v) := by
      clear ih
      induction m generalizing v with
      | zero => exact hv
      | succ n ihn =>
        rw [Function.iterate_succ_apply]
        have hLap_cd : ContDiff ℝ (∞ : WithTop ℕ∞) (LapOp v) := by
          have hd2_eq : ∀ (i : Fin 3) (x : Space 3),
              iteratedDeriv 2 (fun t : ℝ => v (x + t • EuclideanSpace.single i 1)) 0 =
                iteratedFDeriv ℝ 2 v x (fun _ => EuclideanSpace.single i 1) := by
            intro i x
            let e := EuclideanSpace.single i (1 : ℝ)
            have h1 : ∀ s : ℝ, deriv (fun t : ℝ => v (x + t • e)) s = fderiv ℝ v (x + s • e) e := by
              intro s
              have hpath : HasDerivAt (fun t : ℝ => x + t • e) e s := by
                simpa using (hasDerivAt_const s x).fun_add ((hasDerivAt_id s).smul_const e)
              exact ((hv.differentiable (by simp) (x + s • e)).hasFDerivAt.comp_hasDerivAt s hpath).deriv
            rw [iteratedDeriv_succ, iteratedDeriv_one, show deriv (fun t : ℝ => v (x + t • e)) =
              fun s => fderiv ℝ v (x + s • e) e from funext h1]
            have hpath0 : HasDerivAt (fun s : ℝ => x + s • e) e 0 := by
              simpa using (hasDerivAt_const (0 : ℝ) x).fun_add ((hasDerivAt_id (0 : ℝ)).smul_const e)
            have h0 : x + (0 : ℝ) • e = x := by simp
            have hfd : HasFDerivAt (fderiv ℝ v) (fderiv ℝ (fderiv ℝ v) x) (x + (0 : ℝ) • e) := by
              rw [h0]; exact ((hv.fderiv_right (m := (∞ : WithTop ℕ∞)) (by simp)).differentiable (by simp) x).hasFDerivAt
            have hcomp := ((ContinuousLinearMap.apply ℝ ℂ e).hasFDerivAt.comp (x + (0 : ℝ) • e) hfd).comp_hasDerivAt 0 hpath0
            have hval : (ContinuousLinearMap.apply ℝ ℂ e) (fderiv ℝ (fderiv ℝ v) x e) =
                iteratedFDeriv ℝ 2 v x (fun _ => e) := by
              rw [ContinuousLinearMap.apply_apply, iteratedFDeriv_two_apply]
            simpa [Function.comp_def, zero_smul, add_zero, hval] using hcomp.deriv
          have hrew : LapOp v = fun x => v x - ((4 * Real.pi ^ 2 : ℝ) : ℂ)⁻¹ *
              ∑ i : Fin 3, (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => Space 3) ℂ
                (fun _ => EuclideanSpace.single i 1)) (iteratedFDeriv ℝ 2 v x) := by
            ext x; unfold LapOp; simp_rw [hd2_eq]; rfl
          rw [hrew]
          exact hv.sub (contDiff_const.mul (ContDiff.sum fun i _ =>
            (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => Space 3) ℂ
              (fun _ => EuclideanSpace.single i 1)).contDiff.comp
              (hv.iteratedFDeriv_right (m := (∞ : WithTop ℕ∞)) (by simp))))
        exact ihn (LapOp v) hLap_cd
    rw [Function.iterate_succ_apply']
    refine (hone k (LapOp^[m] v) hcd_m ξ).trans ?_
    refine (add_le_add (ih k v hv ξ) (ih (k + 2) v hv ξ)).trans ?_
    -- Pascal's identity: `∑_{j=0}^m C(m,j) a_j + ∑_{j=0}^m C(m,j) a_{j+1} = ∑_{j=0}^{m+1} C(m+1,j) a_j`
    let a : ℕ → ℝ := fun j => ‖iteratedFDeriv ℝ (k + 2 * j) v ξ‖
    have hshift : (∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) * ‖iteratedFDeriv ℝ (k + 2 + 2 * j) v ξ‖) =
        ∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) * a (j + 1) := by
      refine Finset.sum_congr rfl fun j _ => by dsimp [a]; rw [show k + 2 + 2 * j = k + 2 * (j + 1) by omega]
    rw [hshift]
    change (∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) * a j) +
        (∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) * a (j + 1)) ≤
        ∑ j ∈ Finset.range (m + 2), ((m + 1).choose j : ℝ) * a j
    have hpascal : (∑ j ∈ Finset.range (m + 2), ((m + 1).choose j : ℝ) * a j) =
        (∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) * a j) +
        (∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) * a (j + 1)) := by
      rw [Finset.sum_range_succ' (fun j => ((m + 1).choose j : ℝ) * a j) (m + 1),
        Nat.choose_zero_right]
      rw [Finset.sum_range_succ (fun j => ((m + 1).choose (j + 1) : ℝ) * a (j + 1)) m,
        Nat.choose_self]
      have hmid2 : (∑ j ∈ Finset.range m, ((m + 1).choose (j + 1) : ℝ) * a (j + 1)) =
          (∑ j ∈ Finset.range m, (m.choose (j + 1) : ℝ) * a (j + 1)) +
          (∑ j ∈ Finset.range m, (m.choose j : ℝ) * a (j + 1)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => by
          rw [Nat.choose_succ_succ]; push_cast; ring
      rw [hmid2, Finset.sum_range_succ' (fun j => (m.choose j : ℝ) * a j) m, Nat.choose_zero_right,
        Finset.sum_range_succ (fun j => (m.choose j : ℝ) * a (j + 1)) m, Nat.choose_self]
      ring
    rw [hpascal]

set_option maxHeartbeats 800000 in
/-- For EVERY `m : ℕ` (even or odd!), `Sob_sq m v` is bounded by `C_sob * ∑_{k ≤ m} ∫ ‖D^k v‖²`. -/
lemma Sob_sq_le_sum_iteratedFDeriv_sq (m : ℕ) :
    ∃ C_sob : ℝ, 0 < C_sob ∧
      ∀ (v : Space 3 → ℂ), ContDiff ℝ (∞ : WithTop ℕ∞) v → HasCompactSupport v →
        Sob_sq m v ≤ C_sob * ∑ k ∈ Finset.range (m + 1), ∫ ξ : Space 3, ‖iteratedFDeriv ℝ k v ξ‖ ^ 2 := by
  let p : ℕ := m / 2
  let C_sob : ℝ := ((p + 1 : ℝ) * (4 : ℝ) ^ p) * 2
  refine ⟨C_sob, by positivity, fun v hv_cd hv_cs => ?_⟩
  obtain ⟨hLp_cd, hLp_cs⟩ := LapOp_iter_contDiff_and_compactSupport p v hv_cd hv_cs
  have hint_iter : ∀ k : ℕ, Integrable (fun ξ : Space 3 => ‖iteratedFDeriv ℝ k v ξ‖ ^ 2) volume := fun k =>
    ((continuous_pow 2).comp (hv_cd.continuous_iteratedFDeriv (by simp)).norm).integrable_of_hasCompactSupport
      ((hv_cs.iteratedFDeriv (𝕜 := ℝ) k).norm.comp_left (g := fun x : ℝ => x ^ 2) (by norm_num))
  have hbound_k : ∀ k : ℕ, k ≤ 1 →
      (∫ ξ : Space 3, ‖iteratedFDeriv ℝ k (LapOp^[p] v) ξ‖ ^ 2) ≤
        ((p + 1 : ℝ) * (4 : ℝ) ^ p) * ∑ l ∈ Finset.range (k + 2 * p + 1),
          ∫ ξ : Space 3, ‖iteratedFDeriv ℝ l v ξ‖ ^ 2 := by
    intro k hk
    have hpt : ∀ ξ : Space 3,
        ‖iteratedFDeriv ℝ k (LapOp^[p] v) ξ‖ ^ 2 ≤
          ((p + 1 : ℝ) * (4 : ℝ) ^ p) * ∑ l ∈ Finset.range (k + 2 * p + 1),
            ‖iteratedFDeriv ℝ l v ξ‖ ^ 2 := by
      intro ξ
      have h1 := norm_iteratedFDeriv_LapOp_iter_le p k v hv_cd ξ
      have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.range (p + 1))
        (f := fun j => (p.choose j : ℝ) * ‖iteratedFDeriv ℝ (k + 2 * j) v ξ‖)
      rw [Finset.card_range] at hcs
      have hch_le : ∀ j ∈ Finset.range (p + 1), ((p.choose j : ℝ)) ^ 2 ≤ (4 : ℝ) ^ p := by
        intro j _
        have hle : (p.choose j : ℝ) ≤ (2 : ℝ) ^ p := by
          exact_mod_cast Nat.choose_le_two_pow p j
        calc ((p.choose j : ℝ)) ^ 2 ≤ ((2 : ℝ) ^ p) ^ 2 :=
              sq_le_sq' (by linarith [Nat.cast_nonneg (α := ℝ) (p.choose j), pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) p]) hle
          _ = (4 : ℝ) ^ p := by rw [← pow_mul, mul_comm p 2, pow_mul]; norm_num
      have hsum_sub : (∑ j ∈ Finset.range (p + 1), ‖iteratedFDeriv ℝ (k + 2 * j) v ξ‖ ^ 2) ≤
          ∑ l ∈ Finset.range (k + 2 * p + 1), ‖iteratedFDeriv ℝ l v ξ‖ ^ 2 := by
        have hinj : Function.Injective (fun j : ℕ => k + 2 * j) := fun a b h => by dsimp only at h; omega
        rw [← Finset.sum_image (f := fun l => ‖iteratedFDeriv ℝ l v ξ‖ ^ 2) (fun a _ b _ h => hinj h)]
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun l hl => ?_) (fun _ _ _ => sq_nonneg _)
        rcases Finset.mem_image.1 hl with ⟨j, hj, rfl⟩
        rw [Finset.mem_range] at hj ⊢; omega
      calc ‖iteratedFDeriv ℝ k (LapOp^[p] v) ξ‖ ^ 2
          ≤ (∑ j ∈ Finset.range (p + 1), (p.choose j : ℝ) * ‖iteratedFDeriv ℝ (k + 2 * j) v ξ‖) ^ 2 :=
            sq_le_sq' (by linarith [norm_nonneg (iteratedFDeriv ℝ k (LapOp^[p] v) ξ)]) h1
        _ ≤ (p + 1 : ℝ) * ∑ j ∈ Finset.range (p + 1),
              ((p.choose j : ℝ) * ‖iteratedFDeriv ℝ (k + 2 * j) v ξ‖) ^ 2 := by
            simpa using hcs
        _ ≤ (p + 1 : ℝ) * ∑ j ∈ Finset.range (p + 1), (4 : ℝ) ^ p * ‖iteratedFDeriv ℝ (k + 2 * j) v ξ‖ ^ 2 := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj => ?_) (by positivity)
            rw [mul_pow]
            exact mul_le_mul_of_nonneg_right (hch_le j hj) (sq_nonneg _)
        _ = ((p + 1 : ℝ) * (4 : ℝ) ^ p) * ∑ j ∈ Finset.range (p + 1), ‖iteratedFDeriv ℝ (k + 2 * j) v ξ‖ ^ 2 := by
            rw [← Finset.mul_sum]; ring
        _ ≤ ((p + 1 : ℝ) * (4 : ℝ) ^ p) * ∑ l ∈ Finset.range (k + 2 * p + 1), ‖iteratedFDeriv ℝ l v ξ‖ ^ 2 :=
            mul_le_mul_of_nonneg_left hsum_sub (by positivity)
    have hint_L : Integrable (fun ξ : Space 3 => ‖iteratedFDeriv ℝ k (LapOp^[p] v) ξ‖ ^ 2) volume :=
      ((continuous_pow 2).comp (hLp_cd.continuous_iteratedFDeriv (by simp)).norm).integrable_of_hasCompactSupport
        ((hLp_cs.iteratedFDeriv (𝕜 := ℝ) k).norm.comp_left (g := fun x : ℝ => x ^ 2) (by norm_num))
    calc ∫ ξ : Space 3, ‖iteratedFDeriv ℝ k (LapOp^[p] v) ξ‖ ^ 2
        ≤ ∫ ξ : Space 3, ((p + 1 : ℝ) * (4 : ℝ) ^ p) *
            ∑ l ∈ Finset.range (k + 2 * p + 1), ‖iteratedFDeriv ℝ l v ξ‖ ^ 2 :=
          integral_mono hint_L ((integrable_finset_sum' _ fun l _ => hint_iter l).const_mul _) hpt
      _ = ((p + 1 : ℝ) * (4 : ℝ) ^ p) *
            ∑ l ∈ Finset.range (k + 2 * p + 1), ∫ ξ : Space 3, ‖iteratedFDeriv ℝ l v ξ‖ ^ 2 := by
          rw [integral_const_mul, integral_finset_sum' _ fun l _ => hint_iter l]
  rcases Nat.even_or_odd' m with ⟨q, rfl | rfl⟩
  · have hpq : p = q := by dsimp [p]; omega
    rw [← hpq, ← H_norm_sq_eq_Sob_sq, H_norm_sq_eq_integral_LapOp_iter p v hv_cd hv_cs]
    have h0 := hbound_k 0 (by norm_num)
    simp only [norm_iteratedFDeriv_zero, zero_add] at h0
    refine h0.trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _)
    dsimp [C_sob]; linarith [show (0 : ℝ) ≤ (p + 1 : ℝ) * (4 : ℝ) ^ p by positivity]
  · have hpq : p = q := by dsimp [p]; omega
    rw [← hpq]
    -- `Sob_sq (2 * p + 1) v = ∫ ‖LapOp^[p] v‖² + (4π²)⁻¹ ∑_i ∫ ‖∂_i (LapOp^[p] v)‖²`
    let w : Space 3 → ℂ := LapOp^[p] v
    let dw : Fin 3 → Space 3 → ℂ := fun i ξ => deriv (fun t : ℝ => w (ξ + t • EuclideanSpace.single i 1)) 0
    have hdw_eq : ∀ (i : Fin 3) (ξ : Space 3), dw i ξ = fderiv ℝ w ξ (EuclideanSpace.single i 1) := by
      intro i ξ
      have hpath : HasDerivAt (fun t : ℝ => ξ + t • EuclideanSpace.single i 1) (EuclideanSpace.single i 1) 0 := by
        simpa using (hasDerivAt_const (0 : ℝ) ξ).fun_add ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single i 1))
      have h0 : ξ + (0 : ℝ) • EuclideanSpace.single i 1 = ξ := by simp
      have hfd : HasFDerivAt w (fderiv ℝ w ξ) (ξ + (0 : ℝ) • EuclideanSpace.single i 1) := by
        rw [h0]; exact (hLp_cd.differentiable (by simp) ξ).hasFDerivAt
      simpa [dw, Function.comp_def] using (hfd.comp_hasDerivAt 0 hpath).deriv
    have hdw_cd : ∀ i : Fin 3, ContDiff ℝ (∞ : WithTop ℕ∞) (dw i) := fun i => by
      have heq : dw i = fun ξ => (ContinuousLinearMap.apply ℝ ℂ (EuclideanSpace.single i 1)) (fderiv ℝ w ξ) :=
        funext (hdw_eq i)
      rw [heq]
      exact (ContinuousLinearMap.apply ℝ ℂ (EuclideanSpace.single i 1)).contDiff.comp
        (hLp_cd.fderiv_right (m := (∞ : WithTop ℕ∞)) (by simp))
    have hdw_cs : ∀ i : Fin 3, HasCompactSupport (dw i) := fun i =>
      HasCompactSupport.of_support_subset_isCompact hLp_cs.isCompact fun ξ hξ => by
        by_contra hnot; apply hξ
        have hEq : w =ᶠ[nhds ξ] (fun _ => (0 : ℂ)) := by
          filter_upwards [hLp_cs.isCompact.isClosed.isOpen_compl.mem_nhds hnot] with y hy
          exact image_eq_zero_of_notMem_tsupport hy
        rw [hdw_eq, hEq.fderiv_eq, fderiv_const_apply]; simp
    have hdw_fi : ∀ (i : Fin 3) (u : Space 3),
        ‖𝓕⁻ (dw i) u‖ ^ 2 = (4 * Real.pi ^ 2) * (u i) ^ 2 * ((1 + ‖u‖ ^ 2) ^ (2 * p) * ‖𝓕⁻ v u‖ ^ 2) := by
      intro i u
      rw [fourierInv_deriv_coord_eq i w hLp_cd hLp_cs u, fourierInv_LapOp_iter p v hv_cd hv_cs u]
      rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_ofNat,
        Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one,
        Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg (by positivity) _)]
      rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.norm_eq_abs, sq_abs, ← pow_mul, mul_comm p 2]
      ring
    have hdw_pl : ∀ i : Fin 3,
        (∫ u : Space 3, (u i) ^ 2 * ((1 + ‖u‖ ^ 2) ^ (2 * p) * ‖𝓕⁻ v u‖ ^ 2)) =
          (4 * Real.pi ^ 2)⁻¹ * ∫ ξ : Space 3, ‖dw i ξ‖ ^ 2 := by
      intro i
      have hpl := integral_norm_sq_fourierInv_3d (dw i)
        ((hdw_cd i).continuous.integrable_of_hasCompactSupport (hdw_cs i))
        ((hdw_cd i).continuous.memLp_of_hasCompactSupport (hdw_cs i))
      simp_rw [hdw_fi i] at hpl
      rw [show (fun u : Space 3 => 4 * Real.pi ^ 2 * (u i) ^ 2 * ((1 + ‖u‖ ^ 2) ^ (2 * p) * ‖𝓕⁻ v u‖ ^ 2)) =
          fun u => (4 * Real.pi ^ 2) * ((u i) ^ 2 * ((1 + ‖u‖ ^ 2) ^ (2 * p) * ‖𝓕⁻ v u‖ ^ 2)) from
            funext fun u => by ring, integral_const_mul] at hpl
      rw [← hpl, inv_mul_cancel_left₀ (by positivity)]
    have hsplit_Sob : Sob_sq (2 * p + 1) v =
        (∫ ξ : Space 3, ‖w ξ‖ ^ 2) + (4 * Real.pi ^ 2)⁻¹ * ∑ i : Fin 3, ∫ ξ : Space 3, ‖dw i ξ‖ ^ 2 := by
      have hint_w : Integrable (fun u : Space 3 => (1 + ‖u‖ ^ 2) ^ (2 * p) * ‖𝓕⁻ v u‖ ^ 2) volume := by
        have hmem : MemLp (𝓕⁻ w) 2 volume := by
          have hae := fourierInv_ae_eq_L2_3d w
            (hLp_cd.continuous.integrable_of_hasCompactSupport hLp_cs)
            (hLp_cd.continuous.memLp_of_hasCompactSupport hLp_cs)
          exact (Lp.memLp (𝓕⁻ ((hLp_cd.continuous.memLp_of_hasCompactSupport hLp_cs).toLp w) : Lp ℂ 2 volume)).ae_eq hae.symm
        have heq : (fun u : Space 3 => ‖𝓕⁻ w u‖ ^ 2) = fun u => (1 + ‖u‖ ^ 2) ^ (2 * p) * ‖𝓕⁻ v u‖ ^ 2 := by
          ext u
          rw [fourierInv_LapOp_iter p v hv_cd hv_cs u, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (pow_nonneg (by positivity) _), mul_pow, ← pow_mul, mul_comm p 2]
        rw [← heq]; exact hmem.norm.integrable_sq
      have hint_ui : ∀ i : Fin 3,
          Integrable (fun u : Space 3 => (u i) ^ 2 * ((1 + ‖u‖ ^ 2) ^ (2 * p) * ‖𝓕⁻ v u‖ ^ 2)) volume := by
        intro i
        have hmem : MemLp (𝓕⁻ (dw i)) 2 volume := by
          have hae := fourierInv_ae_eq_L2_3d (dw i)
            ((hdw_cd i).continuous.integrable_of_hasCompactSupport (hdw_cs i))
            ((hdw_cd i).continuous.memLp_of_hasCompactSupport (hdw_cs i))
          exact (Lp.memLp (𝓕⁻ (((hdw_cd i).continuous.memLp_of_hasCompactSupport (hdw_cs i)).toLp (dw i)) : Lp ℂ 2 volume)).ae_eq hae.symm
        have heq : (fun u : Space 3 => (u i) ^ 2 * ((1 + ‖u‖ ^ 2) ^ (2 * p) * ‖𝓕⁻ v u‖ ^ 2)) =
            fun u => (4 * Real.pi ^ 2)⁻¹ * ‖𝓕⁻ (dw i) u‖ ^ 2 := by
          ext u; rw [hdw_fi i u]; field_simp [Real.pi_ne_zero]
        rw [heq]; exact hmem.norm.integrable_sq.const_mul _
      unfold Sob_sq
      have hrew : (fun u : Space 3 => (1 + ‖u‖ ^ 2) ^ (2 * p + 1) * ‖𝓕⁻ v u‖ ^ 2) =
          fun u => (1 + ‖u‖ ^ 2) ^ (2 * p) * ‖𝓕⁻ v u‖ ^ 2 +
            ∑ i : Fin 3, (u i) ^ 2 * ((1 + ‖u‖ ^ 2) ^ (2 * p) * ‖𝓕⁻ v u‖ ^ 2) := by
        ext u
        have hnsq : ‖u‖ ^ 2 = ∑ i : Fin 3, (u i) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]; refine Finset.sum_congr rfl fun i _ => by simp [Real.norm_eq_abs, sq_abs]
        rw [pow_succ, ← Finset.sum_mul, ← hnsq]; ring
      rw [hrew, integral_add hint_w (integrable_finset_sum' Finset.univ fun i _ => hint_ui i),
        integral_finset_sum' Finset.univ fun i _ => hint_ui i]
      have h0 : (∫ u : Space 3, (1 + ‖u‖ ^ 2) ^ (2 * p) * ‖𝓕⁻ v u‖ ^ 2) = ∫ ξ : Space 3, ‖w ξ‖ ^ 2 :=
        H_norm_sq_eq_integral_LapOp_iter p v hv_cd hv_cs
      rw [h0]
      simp_rw [hdw_pl, ← Finset.mul_sum]
    rw [hsplit_Sob]
    have hdw_le : ∀ i : Fin 3, (∫ ξ : Space 3, ‖dw i ξ‖ ^ 2) ≤
        ∫ ξ : Space 3, ‖iteratedFDeriv ℝ 1 w ξ‖ ^ 2 := by
      intro i
      refine integral_mono
        (((continuous_pow 2).comp (hdw_cd i).continuous.norm).integrable_of_hasCompactSupport
          ((hdw_cs i).norm.comp_left (g := fun x : ℝ => x ^ 2) (by norm_num)))
        (((continuous_pow 2).comp (hLp_cd.continuous_iteratedFDeriv (by simp)).norm).integrable_of_hasCompactSupport
          ((hLp_cs.iteratedFDeriv (𝕜 := ℝ) 1).norm.comp_left (g := fun x : ℝ => x ^ 2) (by norm_num)))
        fun ξ => ?_
      rw [hdw_eq i ξ, norm_iteratedFDeriv_one]
      have hle := ContinuousLinearMap.le_opNorm (fderiv ℝ w ξ) (EuclideanSpace.single i (1 : ℝ))
      have he1 : ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by simp
      rw [he1, mul_one] at hle
      exact sq_le_sq' (by linarith [norm_nonneg (fderiv ℝ w ξ (EuclideanSpace.single i 1))]) hle
    have h0 := hbound_k 0 (by norm_num)
    have h1 := hbound_k 1 (by norm_num)
    simp only [norm_iteratedFDeriv_zero, zero_add] at h0
    have h0_sub : (∑ l ∈ Finset.range (2 * p + 1), ∫ ξ : Space 3, ‖iteratedFDeriv ℝ l v ξ‖ ^ 2) ≤
        ∑ l ∈ Finset.range (2 * p + 1 + 1), ∫ ξ : Space 3, ‖iteratedFDeriv ℝ l v ξ‖ ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
        (fun _ _ _ => integral_nonneg fun _ => sq_nonneg _)
    have h1_eq : (1 + 2 * p + 1) = (2 * p + 1 + 1) := by omega
    rw [h1_eq] at h1
    have hpi3 : (4 * Real.pi ^ 2)⁻¹ * 3 ≤ 1 := by
      have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
      rw [inv_mul_le_iff₀ (by positivity), mul_one]; nlinarith
    calc (∫ ξ : Space 3, ‖w ξ‖ ^ 2) + (4 * Real.pi ^ 2)⁻¹ * ∑ i : Fin 3, ∫ ξ : Space 3, ‖dw i ξ‖ ^ 2
        ≤ (∫ ξ : Space 3, ‖w ξ‖ ^ 2) + (4 * Real.pi ^ 2)⁻¹ * ∑ _i : Fin 3, ∫ ξ : Space 3, ‖iteratedFDeriv ℝ 1 w ξ‖ ^ 2 :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hdw_le i) (inv_nonneg.2 (by positivity)))
      _ = (∫ ξ : Space 3, ‖w ξ‖ ^ 2) + ((4 * Real.pi ^ 2)⁻¹ * 3) * ∫ ξ : Space 3, ‖iteratedFDeriv ℝ 1 w ξ‖ ^ 2 := by
          simp; ring
      _ ≤ (∫ ξ : Space 3, ‖w ξ‖ ^ 2) + 1 * ∫ ξ : Space 3, ‖iteratedFDeriv ℝ 1 w ξ‖ ^ 2 :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_right hpi3 (integral_nonneg fun _ => sq_nonneg _))
      _ ≤ ((p + 1 : ℝ) * (4 : ℝ) ^ p) * (∑ l ∈ Finset.range (2 * p + 1 + 1), ∫ ξ : Space 3, ‖iteratedFDeriv ℝ l v ξ‖ ^ 2) +
          ((p + 1 : ℝ) * (4 : ℝ) ^ p) * (∑ l ∈ Finset.range (2 * p + 1 + 1), ∫ ξ : Space 3, ‖iteratedFDeriv ℝ l v ξ‖ ^ 2) := by
          rw [one_mul]
          exact add_le_add (h0.trans (mul_le_mul_of_nonneg_left h0_sub (by positivity))) h1
      _ = C_sob * ∑ l ∈ Finset.range (2 * p + 1 + 1), ∫ ξ : Space 3, ‖iteratedFDeriv ℝ l v ξ‖ ^ 2 := by
          dsimp [C_sob]; ring

/-- Support enlargement of `M_op (bOmega ζ K Ω) β v` by `K⁻¹` (elementary Fubini proof). -/
lemma M_op_bOmega_support
    {ζ : Space 3 → ℝ} (hζ_int : Integrable ζ volume)
    (hζ_fsupp : ∀ ξ : Space 3, 1 ≤ ‖ξ‖ → fourierTransform (fun u => (ζ u : ℂ)) ξ = 0)
    {K : ℝ} (hK : 0 < K)
    {Ω : Set (Space 3)} (hΩ_meas : MeasurableSet Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (β : Space 3) (v : Space 3 → ℂ)
    (hv_cd : ContDiff ℝ (∞ : WithTop ℕ∞) v) (hv_cs : HasCompactSupport v)
    (ξ : Space 3) (hξ : ∀ η : Space 3, ‖η - ξ‖ < K⁻¹ → v η = 0) :
    M_op (bOmega ζ K Ω) β v ξ = 0 := by
  let v_S : SchwartzMap (Space 3) ℂ := hv_cs.toSchwartzMap hv_cd
  let w_S : SchwartzMap (Space 3) ℂ := 𝓕⁻ v_S
  have hw_eq : ∀ u : Space 3, 𝓕⁻ v u = w_S u := fun u => by
    change 𝓕⁻ (fun x => v_S x) u = (𝓕⁻ v_S) u
    rw [SchwartzMap.fourierInv_coe]
  have hFw_eq : 𝓕 (𝓕⁻ v) ξ = v ξ := by
    have h := congr_arg (fun g : SchwartzMap (Space 3) ℂ => g ξ)
      (FourierTransform.fourier_fourierInv_eq (E := SchwartzMap (Space 3) ℂ) (F := SchwartzMap (Space 3) ℂ) v_S)
    have h1 : 𝓕 (𝓕⁻ v) ξ = 𝓕 (fun u => w_S u) ξ := congr_fun (congr_arg 𝓕 (funext hw_eq)) ξ
    rw [h1, ← SchwartzMap.fourier_coe]
    exact h
  have hΩ_fin : volume Ω < ⊤ := hΩ_bdd.measure_lt_top
  have hΩ_ind_int : Integrable (Ω.indicator (1 : Space 3 → ℝ)) volume :=
    (integrableOn_const hΩ_fin.ne).integrable_indicator hΩ_meas
  have hz_int := zetaScaled_integrable hζ_int hK
  -- Express `bOmega` as `1 - conv`
  let conv : Space 3 → ℝ := fun x => ∫ y : Space 3, zetaScaled ζ K (x - y) * Ω.indicator (1 : Space 3 → ℝ) y
  have hconv_bdd : ∃ M : ℝ, ∀ x : Space 3, |conv x| ≤ M := by
    refine ⟨∫ z : Space 3, |zetaScaled ζ K z|, fun x => ?_⟩
    dsimp [conv]
    rw [← Real.norm_eq_abs]
    calc ‖∫ y : Space 3, zetaScaled ζ K (x - y) * Ω.indicator 1 y‖
        ≤ ∫ y : Space 3, ‖zetaScaled ζ K (x - y) * Ω.indicator 1 y‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ y : Space 3, |zetaScaled ζ K (x - y)| := by
          refine integral_mono ?_ (hz_int.norm.comp_sub_left x) fun y => ?_
          · have h1 := (hz_int.comp_sub_left x).norm
            have hmeas : AEStronglyMeasurable (Ω.indicator (1 : Space 3 → ℝ)) volume :=
              (measurable_const.indicator hΩ_meas).aestronglyMeasurable
            exact (h1.mono' ((hz_int.comp_sub_left x).aestronglyMeasurable.mul hmeas)
              (Filter.Eventually.of_forall fun y => by
                change ‖zetaScaled ζ K (x - y) * Ω.indicator 1 y‖ ≤ _
                rw [norm_mul]; by_cases h : y ∈ Ω <;> simp [Set.indicator, h])).norm
          · rw [norm_mul, Real.norm_eq_abs]
            by_cases h : y ∈ Ω <;> simp [Set.indicator, h]
      _ = ∫ z : Space 3, |zetaScaled ζ K z| := integral_sub_left_eq_self (fun z => |zetaScaled ζ K z|) volume x
  have hM_split : M_op (bOmega ζ K Ω) β v ξ =
      v ξ - ∫ u : Space 3, ((conv (β + u) : ℝ) : ℂ) * 𝓕⁻ v u * ePhase (-inner ℝ u ξ) := by
    unfold M_op bOmega
    rw [← fourierTransform_eq_fourier_3d, fourierTransform, ← hFw_eq,
      ← fourierTransform_eq_fourier_3d, fourierTransform]
    have hint1 : Integrable (fun u : Space 3 => 𝓕⁻ v u * ePhase (-inner ℝ u ξ)) volume := by
      simp_rw [hw_eq]
      exact (w_S.integrable (μ := volume)).norm.mono'
        (w_S.continuous.aestronglyMeasurable.mul
          (continuous_ePhase.comp (continuous_inner.comp (continuous_id.prodMk continuous_const)).neg).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun u => by simp [ePhase_norm])
    obtain ⟨M, hM⟩ := hconv_bdd
    have hconv_meas : AEStronglyMeasurable (fun u : Space 3 => conv (β + u)) volume := by
      have hprod : Integrable (fun p : Space 3 × Space 3 =>
          zetaScaled ζ K (β + p.1 - p.2) * Ω.indicator (1 : Space 3 → ℝ) p.2) (volume.prod volume) := by
        -- Actually `conv` is measurable via Fubini / `AEStronglyMeasurable.integral_prod_right'`
        have h1 := hz_int.mul_prod hΩ_ind_int
        -- Change of variables `(u, y) ↦ (β + u - y, y)` is measure-preserving!
        let e_sh : Space 3 × Space 3 ≃ᵐ Space 3 × Space 3 :=
          { toFun := fun p => (β + p.1 - p.2, p.2)
            invFun := fun q => (q.1 + q.2 - β, q.2)
            left_inv := fun ⟨u, y⟩ => Prod.ext (by ext i; simp) rfl
            right_inv := fun ⟨z, y⟩ => Prod.ext (by ext i; simp) rfl
            measurable_toFun := ((measurable_const.add measurable_fst).sub measurable_snd).prodMk measurable_snd
            measurable_invFun := ((measurable_fst.add measurable_snd).sub measurable_const).prodMk measurable_snd }
        have hmp_sh : MeasurePreserving e_sh (volume.prod volume) (volume.prod volume) := by
          refine ⟨e_sh.measurable, ?_⟩
          symm
          refine Measure.prod_eq fun s t hs ht => ?_
          rw [Measure.map_apply e_sh.measurable (hs.prod ht)]
          have hpre : e_sh ⁻¹' (s ×ˢ t) = {p : Space 3 × Space 3 | β + p.1 - p.2 ∈ s ∧ p.2 ∈ t} := rfl
          rw [Measure.prod_apply_symm (e_sh.measurable (hs.prod ht)), hpre]
          have hslice : ∀ y : Space 3, volume ((fun u : Space 3 => (u, y)) ⁻¹' {p : Space 3 × Space 3 | β + p.1 - p.2 ∈ s ∧ p.2 ∈ t}) =
              t.indicator (fun _ => volume s) y := by
            intro y
            by_cases hy : y ∈ t
            · rw [Set.indicator_of_mem hy]
              have hset : (fun u : Space 3 => (u, y)) ⁻¹' {p | β + p.1 - p.2 ∈ s ∧ p.2 ∈ t} =
                  (fun u => u + (β - y)) ⁻¹' s := by
                ext u; have h : β + u - y = u + (β - y) := by ext i; simp; ring
                simp [hy, h]
              rw [hset]
              exact MeasureTheory.measure_preimage_add_right volume (β - y) s
            · rw [Set.indicator_of_notMem hy]
              have hset : (fun u : Space 3 => (u, y)) ⁻¹' {p | β + p.1 - p.2 ∈ s ∧ p.2 ∈ t} = ∅ := by
                ext u; simp [hy]
              rw [hset, measure_empty]
          simp_rw [hslice]
          rw [lintegral_indicator ht, setLIntegral_const, mul_comm]
        exact (hmp_sh.integrable_comp_emb e_sh.measurableEmbedding).2 h1
      exact hprod.aestronglyMeasurable.integral_prod_right'
    have hint2 : Integrable (fun u : Space 3 => ((conv (β + u) : ℝ) : ℂ) * 𝓕⁻ v u * ePhase (-inner ℝ u ξ)) volume := by
      simp_rw [hw_eq]
      refine ((w_S.integrable (μ := volume)).norm.const_mul (max M 0)).mono'
        (((Complex.continuous_ofReal.comp_aestronglyMeasurable hconv_meas).mul
          w_S.continuous.aestronglyMeasurable).mul
          (continuous_ePhase.comp (continuous_inner.comp (continuous_id.prodMk continuous_const)).neg).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun u => ?_)
      rw [norm_mul, norm_mul, ePhase_norm, mul_one, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right ((hM (β + u)).trans (le_max_left _ _)) (norm_nonneg _)
    rw [← integral_sub hint1 hint2]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    dsimp [conv]; push_cast; ring
  rw [hM_split, hξ ξ (by simp [inv_pos.2 hK]), zero_sub, neg_eq_zero]
  -- Swap `∫ u` and `∫ y` by Fubini!
  have hprod_uy : Integrable (fun p : Space 3 × Space 3 =>
      ((zetaScaled ζ K (β + p.1 - p.2) * Ω.indicator (1 : Space 3 → ℝ) p.2 : ℝ) : ℂ) *
        (𝓕⁻ v p.1 * ePhase (-inner ℝ p.1 ξ))) (volume.prod volume) := by
    obtain ⟨C_w, hC_w⟩ := w_S.decay' 0 0
    have hw_bd : ∀ u : Space 3, ‖𝓕⁻ v u‖ ≤ max C_w 0 := fun u => by
      rw [hw_eq]
      have h := hC_w u
      rw [pow_zero, one_mul, norm_iteratedFDeriv_zero] at h
      exact h.trans (le_max_left _ _)
    let e_sh : Space 3 × Space 3 ≃ᵐ Space 3 × Space 3 :=
      { toFun := fun p => (β + p.1 - p.2, p.2)
        invFun := fun q => (q.1 + q.2 - β, q.2)
        left_inv := fun ⟨u, y⟩ => Prod.ext (by ext i; simp) rfl
        right_inv := fun ⟨z, y⟩ => Prod.ext (by ext i; simp) rfl
        measurable_toFun := ((measurable_const.add measurable_fst).sub measurable_snd).prodMk measurable_snd
        measurable_invFun := ((measurable_fst.add measurable_snd).sub measurable_const).prodMk measurable_snd }
    have hmp_sh : MeasurePreserving e_sh (volume.prod volume) (volume.prod volume) := by
      refine ⟨e_sh.measurable, ?_⟩
      symm
      refine Measure.prod_eq fun s t hs ht => ?_
      rw [Measure.map_apply e_sh.measurable (hs.prod ht)]
      have hpre : e_sh ⁻¹' (s ×ˢ t) = {p : Space 3 × Space 3 | β + p.1 - p.2 ∈ s ∧ p.2 ∈ t} := rfl
      rw [Measure.prod_apply_symm (e_sh.measurable (hs.prod ht)), hpre]
      have hslice : ∀ y : Space 3, volume ((fun u : Space 3 => (u, y)) ⁻¹' {p : Space 3 × Space 3 | β + p.1 - p.2 ∈ s ∧ p.2 ∈ t}) =
          t.indicator (fun _ => volume s) y := by
        intro y
        by_cases hy : y ∈ t
        · rw [Set.indicator_of_mem hy]
          have hset : (fun u : Space 3 => (u, y)) ⁻¹' {p | β + p.1 - p.2 ∈ s ∧ p.2 ∈ t} =
              (fun u => u + (β - y)) ⁻¹' s := by
            ext u; have h : β + u - y = u + (β - y) := by ext i; simp; ring
            simp [hy, h]
          rw [hset]
          exact MeasureTheory.measure_preimage_add_right volume (β - y) s
        · rw [Set.indicator_of_notMem hy]
          have hset : (fun u : Space 3 => (u, y)) ⁻¹' {p | β + p.1 - p.2 ∈ s ∧ p.2 ∈ t} = ∅ := by
            ext u; simp [hy]
          rw [hset, measure_empty]
      simp_rw [hslice]
      rw [lintegral_indicator ht, setLIntegral_const, mul_comm]
    have hdom : Integrable (fun p : Space 3 × Space 3 =>
        max C_w 0 * (‖zetaScaled ζ K (β + p.1 - p.2)‖ * ‖Ω.indicator (1 : Space 3 → ℝ) p.2‖))
        (volume.prod volume) := by
      exact ((hmp_sh.integrable_comp_emb e_sh.measurableEmbedding).2 (hz_int.norm.mul_prod hΩ_ind_int.norm)).const_mul _
    have hmeas_z : AEStronglyMeasurable (fun p : Space 3 × Space 3 =>
        zetaScaled ζ K (β + p.1 - p.2) * Ω.indicator (1 : Space 3 → ℝ) p.2) (volume.prod volume) :=
      ((hmp_sh.integrable_comp_emb e_sh.measurableEmbedding).2 (hz_int.mul_prod hΩ_ind_int)).aestronglyMeasurable
    have hmeas_w : AEStronglyMeasurable (fun p : Space 3 × Space 3 =>
        𝓕⁻ v p.1 * ePhase (-inner ℝ p.1 ξ)) (volume.prod volume) := by
      simp_rw [hw_eq]
      exact (w_S.continuous.aestronglyMeasurable.comp_fst).mul
        (continuous_ePhase.comp (continuous_inner.comp (continuous_fst.prodMk continuous_const)).neg).aestronglyMeasurable
    refine hdom.mono' ((Complex.continuous_ofReal.comp_aestronglyMeasurable hmeas_z).mul hmeas_w)
      (Filter.Eventually.of_forall fun p => ?_)
    rw [norm_mul, Complex.norm_real, norm_mul, norm_mul, ePhase_norm, mul_one, mul_comm (max C_w 0)]
    exact mul_le_mul_of_nonneg_left (hw_bd p.1) (by positivity)
  have hrew_l : (∫ u : Space 3, ((conv (β + u) : ℝ) : ℂ) * 𝓕⁻ v u * ePhase (-inner ℝ u ξ)) =
      ∫ u : Space 3, ∫ y : Space 3,
        ((zetaScaled ζ K (β + u - y) * Ω.indicator (1 : Space 3 → ℝ) y : ℝ) : ℂ) *
          (𝓕⁻ v u * ePhase (-inner ℝ u ξ)) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    dsimp [conv]
    have hcast : ((∫ y : Space 3, zetaScaled ζ K (β + u - y) * Ω.indicator (1 : Space 3 → ℝ) y : ℝ) : ℂ) =
        ∫ y : Space 3, ((zetaScaled ζ K (β + u - y) * Ω.indicator (1 : Space 3 → ℝ) y : ℝ) : ℂ) :=
      integral_ofReal.symm
    rw [mul_assoc, hcast, ← integral_mul_const]
  rw [hrew_l, integral_integral_swap hprod_uy]
  -- Show the inner `u`-integral vanishes for EVERY `y : Space 3`!
  refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun y => ?_)
  dsimp only
  have hfactor : (∫ u : Space 3,
      ((zetaScaled ζ K (β + u - y) * Ω.indicator (1 : Space 3 → ℝ) y : ℝ) : ℂ) *
        (𝓕⁻ v u * ePhase (-inner ℝ u ξ))) =
      ((Ω.indicator (1 : Space 3 → ℝ) y : ℝ) : ℂ) *
        ∫ u : Space 3, ((zetaScaled ζ K (β + u - y) : ℝ) : ℂ) * 𝓕⁻ v u * ePhase (-inner ℝ u ξ) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => by push_cast; ring)
  rw [hfactor]
  suffices hzero : (∫ u : Space 3, ((zetaScaled ζ K (β + u - y) : ℝ) : ℂ) * 𝓕⁻ v u * ePhase (-inner ℝ u ξ)) = 0 by
    simp [hzero]
  -- Expand `𝓕⁻ v u = ∫ η, v η * ePhase (inner ℝ u η)` and swap `∫ u` and `∫ η`!
  have hv_int : Integrable v volume := hv_cd.continuous.integrable_of_hasCompactSupport hv_cs
  have hprod_uη : Integrable (fun p : Space 3 × Space 3 =>
      ((zetaScaled ζ K (β + p.1 - y) : ℝ) : ℂ) * (v p.2 * ePhase (inner ℝ p.1 (p.2 - ξ))))
      (volume.prod volume) := by
    have hz_sh : Integrable (fun u : Space 3 => zetaScaled ζ K (β + u - y)) volume := by
      have hrew : (fun u : Space 3 => zetaScaled ζ K (β + u - y)) = fun u => zetaScaled ζ K (u + (β - y)) := by
        ext u; congr 1; abel
      rw [hrew]; exact hz_int.comp_add_right (β - y)
    have hmeas : AEStronglyMeasurable (fun p : Space 3 × Space 3 =>
        ((zetaScaled ζ K (β + p.1 - y) : ℝ) : ℂ) * (v p.2 * ePhase (inner ℝ p.1 (p.2 - ξ))))
        (volume.prod volume) :=
      (Complex.continuous_ofReal.comp_aestronglyMeasurable hz_sh.aestronglyMeasurable.comp_fst).mul
        ((hv_cd.continuous.aestronglyMeasurable.comp_snd).mul
          (continuous_ePhase.comp (continuous_inner.comp (continuous_fst.prodMk (continuous_snd.sub continuous_const)))).aestronglyMeasurable)
    refine (hz_sh.norm.mul_prod hv_int.norm).mono' hmeas (Filter.Eventually.of_forall fun p => ?_)
    rw [norm_mul, Complex.norm_real, norm_mul, ePhase_norm, mul_one]
  have hrew_u : (∫ u : Space 3, ((zetaScaled ζ K (β + u - y) : ℝ) : ℂ) * 𝓕⁻ v u * ePhase (-inner ℝ u ξ)) =
      ∫ u : Space 3, ∫ η : Space 3,
        ((zetaScaled ζ K (β + u - y) : ℝ) : ℂ) * (v η * ePhase (inner ℝ u (η - ξ))) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    dsimp only
    rw [← invFourierTransform_eq_fourierInv_3d, invFourierTransform, mul_assoc, ← integral_mul_const,
      ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun η => ?_)
    dsimp only
    rw [inner_sub_right, show inner ℝ u η - inner ℝ u ξ = inner ℝ u η + (-inner ℝ u ξ) by ring, ePhase_add]; ring
  rw [hrew_u, integral_integral_swap hprod_uη]
  refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun η => ?_)
  dsimp only
  by_cases hη : ‖η - ξ‖ < K⁻¹
  · simp [hξ η hη]
  · push Not at hη
    have hfactor2 : (∫ u : Space 3, ((zetaScaled ζ K (β + u - y) : ℝ) : ℂ) * (v η * ePhase (inner ℝ u (η - ξ)))) =
        v η * ∫ u : Space 3, ((zetaScaled ζ K (β + u - y) : ℝ) : ℂ) * ePhase (-inner ℝ u (ξ - η)) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
      dsimp only
      have hsub : -inner ℝ u (ξ - η) = inner ℝ u (η - ξ) := by
        rw [inner_sub_right, inner_sub_right]; ring
      rw [hsub]; ring
    rw [hfactor2]
    suffices hft0 : (∫ u : Space 3, ((zetaScaled ζ K (β + u - y) : ℝ) : ℂ) * ePhase (-inner ℝ u (ξ - η))) = 0 by
      simp [hft0]
    -- Change variable `z = u + (β - y)`, then `w = K⁻¹ • z`
    have hrew1 : (fun u : Space 3 => ((zetaScaled ζ K (β + u - y) : ℝ) : ℂ) * ePhase (-inner ℝ u (ξ - η))) =
        fun u => ePhase (inner ℝ (β - y) (ξ - η)) *
          (((zetaScaled ζ K (u + (β - y)) : ℝ) : ℂ) * ePhase (-inner ℝ (u + (β - y)) (ξ - η))) := by
      ext u
      have h1 : β + u - y = u + (β - y) := by abel
      rw [h1, ← mul_assoc, mul_comm (ePhase _), mul_assoc, ← ePhase_add, inner_add_left]
      congr 2; ring
    rw [hrew1, integral_const_mul,
      integral_add_right_eq_self (fun z : Space 3 => ((zetaScaled ζ K z : ℝ) : ℂ) * ePhase (-inner ℝ z (ξ - η))) (β - y)]
    have hrew2 : (fun z : Space 3 => ((zetaScaled ζ K z : ℝ) : ℂ) * ePhase (-inner ℝ z (ξ - η))) =
        fun z => ((K ^ (-3 : ℤ) : ℝ) : ℂ) *
          (((ζ (K⁻¹ • z) : ℝ) : ℂ) * ePhase (-inner ℝ (K⁻¹ • z) (K • (ξ - η)))) := by
      ext z
      unfold zetaScaled
      rw [real_inner_smul_left, real_inner_smul_right, inv_mul_cancel_left₀ hK.ne']
      push_cast; ring
    rw [hrew2, integral_const_mul,
      integral_comp_inv_smul_3d K hK (fun w : Space 3 => ((ζ w : ℝ) : ℂ) * ePhase (-inner ℝ w (K • (ξ - η))))]
    have hge1 : 1 ≤ ‖K • (ξ - η)‖ := by
      rw [norm_smul, Real.norm_of_nonneg hK.le, norm_sub_rev]
      calc (1 : ℝ) = K * K⁻¹ := (mul_inv_cancel₀ hK.ne').symm
        _ ≤ K * ‖η - ξ‖ := mul_le_mul_of_nonneg_left hη hK.le
    have hft := hζ_fsupp (K • (ξ - η)) hge1
    unfold fourierTransform at hft
    rw [hft, smul_zero, mul_zero, mul_zero]

set_option maxHeartbeats 1200000 in
/-- **Block 3 (`lem_6_2_multiplier`)**: Complete properties of `M_op (bOmega ζ K Ω) β v`
for polymorphic smoothness order `j₀ : ℕ` and Sobolev order `J' : ℕ` (`j₀ + 4 < 2 * J'`). -/
lemma lem_6_2_multiplier
    {ζ : Space 3 → ℝ} (hζ_nn : ∀ u, 0 ≤ ζ u) (hζ_cd : ContDiff ℝ (∞ : WithTop ℕ∞) ζ)
    (hζ_int : Integrable ζ volume) (hζ_mass : (∫ u : Space 3, ζ u) = 1)
    (hζ_grad_int : Integrable (fun u : Space 3 => ‖fderiv ℝ ζ u‖) volume)
    (hζ_tail : ∀ M : ℕ, ∃ C_M : ℝ, 0 < C_M ∧
      ∀ R : ℝ, 1 ≤ R → ∫ u in {u : Space 3 | R ≤ ‖u‖}, ζ u ≤ C_M * R ^ (-(M : ℤ)))
    (hζ_fsupp : ∀ ξ : Space 3, 1 ≤ ‖ξ‖ → fourierTransform (fun u => (ζ u : ℂ)) ξ = 0)
    (j₀ J' : ℕ) (hjJ : j₀ + 4 < 2 * J') :
    ∃ (C_err C_kill_tail : ℝ), 0 < C_err ∧ 0 < C_kill_tail ∧
      (∀ M : ℕ, ∃ C_kill_M : ℝ, 0 < C_kill_M ∧
        ∀ (K : ℝ) (Ω : Set (Space 3)) (β : Space 3) (v : Space 3 → ℂ),
          1 ≤ K → MeasurableSet Ω → Bornology.IsBounded Ω →
          ContDiff ℝ (∞ : WithTop ℕ∞) v → HasCompactSupport v →
          let b := bOmega ζ K Ω
          let w := M_op b β v
          -- (1) `C^∞` and `K⁻¹`-enlarged support
          ContDiff ℝ (∞ : WithTop ℕ∞) w ∧
          (∀ ξ : Space 3, (∀ η : Space 3, ‖η - ξ‖ < K⁻¹ → v η = 0) → w ξ = 0) ∧
          -- (2) Exact inverse Fourier transform
          (∀ u : Space 3, 𝓕⁻ w u = ((b (β + u) : ℝ) : ℂ) * 𝓕⁻ v u) ∧
          -- (3) Contraction on EVERY Sobolev order `Sob_sq m` (in particular `H_norm_sq J'`)
          (∀ m : ℕ, Sob_sq m w ≤ Sob_sq m v) ∧
          -- (4) Derivative error bound for `w - b β • v` of all orders `j ≤ j₀`
          (∀ j ≤ j₀, ∀ ξ : Space 3,
            ‖iteratedFDeriv ℝ j (fun x : Space 3 => w x - ((b β : ℝ) : ℂ) * v x) ξ‖ ≤
              C_err * K⁻¹ *
                (Real.sqrt (∫ x : Space 3, ‖v x‖ ^ 2)) ^ (1 - ((j₀ + 4 : ℝ) / (2 * J' : ℝ))) *
                (Real.sqrt (H_norm_sq J' v)) ^ ((j₀ + 4 : ℝ) / (2 * J' : ℝ))) ∧
          -- (5) Tail bound `∫_{‖u‖ ≥ K²} ‖𝓕⁻ v u‖² ≤ K^{-8 J'} H_norm_sq J' v`
          (∫ u in {u : Space 3 | K ^ 2 ≤ ‖u‖}, ‖𝓕⁻ v u‖ ^ 2 ≤
            K ^ (-(8 * J' : ℤ)) * H_norm_sq J' v) ∧
          -- (6) Killed-direction uniform bound
          (Metric.closedBall β (2 * K ^ 2) ⊆ Ω → ∀ ξ : Space 3,
            ‖w ξ‖ ≤ C_kill_M * K ^ ((3 : ℤ) - (M : ℤ)) * Real.sqrt (∫ x : Space 3, ‖v x‖ ^ 2) +
              C_kill_tail * K ^ ((3 : ℤ) - 4 * (J' : ℤ)) * Real.sqrt (H_norm_sq J' v))) := by
  -- Constants independent of `K, Ω, β, v`
  let I_wt : ℝ := ∫ u : Space 3, (1 + ‖u‖ ^ 2) ^ (-2 : ℤ)
  have hI_wt_nn : 0 ≤ I_wt := integral_nonneg fun _ => zpow_nonneg (by positivity) _
  let I_grad : ℝ := ∫ u : Space 3, ‖fderiv ℝ ζ u‖
  have hI_grad_nn : 0 ≤ I_grad := integral_nonneg fun _ => norm_nonneg _
  let C_err : ℝ := (2 * Real.pi) ^ j₀ * (I_grad + 1) * (Real.sqrt (I_wt + 1)) * (2 : ℝ) ^ (j₀ + 4)
  obtain ⟨C_t, hC_t_pos, hTail3d⟩ := integral_tail_pow_le_3d
  let C_kill_tail : ℝ := Real.sqrt C_t
  refine ⟨C_err, C_kill_tail, by positivity, Real.sqrt_pos.2 hC_t_pos, fun M => ?_⟩
  obtain ⟨C_M, hC_M_pos, hζ_tail_M⟩ := hζ_tail M
  let V_ball : ℝ := (volume (Metric.closedBall (0 : Space 3) 1)).toReal
  let C_kill_M : ℝ := C_M * Real.sqrt (V_ball + 1)
  refine ⟨C_kill_M, by positivity, fun K Ω β v hK hΩ_meas hΩ_bdd hv_cd hv_cs => ?_⟩
  have hK_pos : 0 < K := by linarith
  let b : Space 3 → ℝ := bOmega ζ K Ω
  let w : Space 3 → ℂ := M_op b β v
  let v_S : SchwartzMap (Space 3) ℂ := hv_cs.toSchwartzMap hv_cd
  let w_S : SchwartzMap (Space 3) ℂ := 𝓕⁻ v_S
  have hw_S_eq : ∀ u : Space 3, 𝓕⁻ v u = w_S u := fun u => by
    change 𝓕⁻ (fun x => v_S x) u = (𝓕⁻ v_S) u
    rw [SchwartzMap.fourierInv_coe]
  have hb_Icc : ∀ u : Space 3, 0 ≤ b u ∧ b u ≤ 1 := fun u =>
    bOmega_mem_Icc hζ_nn hζ_int hζ_mass hK_pos hΩ_meas u
  have hb_lip : ∀ u₁ u₂ : Space 3, |b u₁ - b u₂| ≤ I_grad * K⁻¹ * ‖u₁ - u₂‖ := fun u₁ u₂ =>
    bOmega_lipschitz hζ_cd hζ_int hζ_grad_int hK_pos hΩ_meas u₁ u₂
  have hb_cont : Continuous b := by
    rw [Metric.continuous_iff]
    intro u ε hε
    refine ⟨ε / (I_grad * K⁻¹ + 1), by positivity, fun x hx => ?_⟩
    rw [Real.dist_eq]
    have h1 := hb_lip x u
    have h2 : I_grad * K⁻¹ ≤ I_grad * K⁻¹ + 1 := by linarith
    have h3 : |b x - b u| ≤ (I_grad * K⁻¹ + 1) * dist x u := by
      rw [dist_eq_norm]
      exact h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))
    have h4 : (I_grad * K⁻¹ + 1) * dist x u < ε := by
      rwa [lt_div_iff₀' (by positivity)] at hx
    linarith
  let g : Space 3 → ℂ := fun u => ((b (β + u) : ℝ) : ℂ) * 𝓕⁻ v u
  have hg_cont : Continuous g := by
    have hrew : g = fun u => ((b (β + u) : ℝ) : ℂ) * w_S u := funext fun u => by simp [g, hw_S_eq]
    rw [hrew]
    exact (Complex.continuous_ofReal.comp (hb_cont.comp (continuous_const.add continuous_id))).mul w_S.continuous
  have hg_norm_le : ∀ u : Space 3, ‖g u‖ ≤ ‖w_S u‖ := fun u => by
    dsimp [g]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hb_Icc _).1, hw_S_eq]
    exact mul_le_of_le_one_left (norm_nonneg _) (hb_Icc _).2
  have hw_S_mom : ∀ k : ℕ, Integrable (fun u : Space 3 => ‖u‖ ^ k * ‖w_S u‖) volume := fun k =>
    w_S.integrable_pow_mul volume k
  have hg_mom : ∀ k : ℕ, Integrable (fun u : Space 3 => ‖u‖ ^ k * ‖g u‖) volume := fun k =>
    (hw_S_mom k).mono' ((continuous_norm.pow k).mul hg_cont.norm).aestronglyMeasurable
      (Filter.Eventually.of_forall fun u => by
        rw [Real.norm_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left (hg_norm_le u) (by positivity))
  -- (1) Smoothness and support
  have hw_cd : ContDiff ℝ (∞ : WithTop ℕ∞) w :=
    (fourier_contDiff_and_iteratedFDeriv g hg_cont.aestronglyMeasurable hg_mom).1
  have hw_supp : ∀ ξ : Space 3, (∀ η : Space 3, ‖η - ξ‖ < K⁻¹ → v η = 0) → w ξ = 0 :=
    fun ξ hξ => M_op_bOmega_support hζ_int hζ_fsupp hK_pos hΩ_meas hΩ_bdd β v hv_cd hv_cs ξ hξ
  -- (2) Exact inverse Fourier transform
  have hw_cs : HasCompactSupport w := by
    obtain ⟨R, hR⟩ := hv_cs.isCompact.isBounded.subset_closedBall (0 : Space 3)
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : Space 3) (max R 0 + K⁻¹)) fun ξ hξ => ?_
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra hgt; push Not at hgt
    apply hξ
    refine hw_supp ξ fun η hη => ?_
    by_contra hne
    have hmem : η ∈ Metric.closedBall (0 : Space 3) R := hR (subset_tsupport v hne)
    rw [Metric.mem_closedBall, dist_zero_right] at hmem
    have htri : ‖ξ‖ ≤ ‖η‖ + ‖η - ξ‖ := by
      have := norm_add_le η (ξ - η)
      simpa [add_sub_cancel, norm_sub_rev] using this
    linarith [le_max_left R 0]
  have hw_fi : ∀ u : Space 3, 𝓕⁻ w u = ((b (β + u) : ℝ) : ℂ) * 𝓕⁻ v u := by
    have hg1 : Integrable g volume := by
      have h0 := hg_mom 0
      simp only [pow_zero, one_mul] at h0
      exact h0.mono' hg_cont.aestronglyMeasurable (Filter.Eventually.of_forall fun _ => le_rfl)
    have hg2 : MemLp g 2 volume :=
      (SchwartzMap.memLp w_S 2 (by norm_num) volume).norm.mono' hg_cont.aestronglyMeasurable
        (Filter.Eventually.of_forall hg_norm_le)
    have hw1 : Integrable (𝓕 g) volume := hw_cd.continuous.integrable_of_hasCompactSupport hw_cs
    exact fourierInv_fourier_eq_of_L1_L2 g hg_cont hg1 hg2 hw1
  -- (3) Contraction on every `Sob_sq m`
  have hw_sob_contr : ∀ m : ℕ, Sob_sq m w ≤ Sob_sq m v := by
    intro m
    have hint_v_m : Integrable (fun u : Space 3 => (1 + ‖u‖ ^ 2) ^ m * ‖𝓕⁻ v u‖ ^ 2) volume := by
      simp_rw [hw_S_eq]
      obtain ⟨C0, hC0⟩ := w_S.decay' 0 0
      have hbd : ∀ u : Space 3, (1 + ‖u‖ ^ 2) ^ m * ‖w_S u‖ ^ 2 ≤
          max C0 0 * (2 : ℝ) ^ m * (1 + ‖u‖ ^ (2 * m)) * ‖w_S u‖ := by
        intro u
        have h1 : ‖w_S u‖ ≤ max C0 0 := by
          have := hC0 u; rw [pow_zero, one_mul, norm_iteratedFDeriv_zero] at this; exact this.trans (le_max_left _ _)
        have h2 : (1 + ‖u‖ ^ 2) ^ m ≤ (2 : ℝ) ^ m * (1 + ‖u‖ ^ (2 * m)) := by
          by_cases hu : ‖u‖ ≤ 1
          · have hsq : 1 + ‖u‖ ^ 2 ≤ 2 := by nlinarith [norm_nonneg u]
            calc (1 + ‖u‖ ^ 2) ^ m ≤ (2 : ℝ) ^ m := pow_le_pow_left₀ (by positivity) hsq m
              _ ≤ (2 : ℝ) ^ m * (1 + ‖u‖ ^ (2 * m)) := by
                  nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) m, pow_nonneg (norm_nonneg u) (2 * m)]
          · push Not at hu
            have hsq : 1 + ‖u‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 := by nlinarith
            calc (1 + ‖u‖ ^ 2) ^ m ≤ (2 * ‖u‖ ^ 2) ^ m := pow_le_pow_left₀ (by positivity) hsq m
              _ = (2 : ℝ) ^ m * ‖u‖ ^ (2 * m) := by rw [mul_pow, ← pow_mul]
              _ ≤ (2 : ℝ) ^ m * (1 + ‖u‖ ^ (2 * m)) := by
                  refine mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        calc (1 + ‖u‖ ^ 2) ^ m * ‖w_S u‖ ^ 2
            = (1 + ‖u‖ ^ 2) ^ m * ‖w_S u‖ * ‖w_S u‖ := by ring
          _ ≤ ((2 : ℝ) ^ m * (1 + ‖u‖ ^ (2 * m))) * max C0 0 * ‖w_S u‖ := by
              refine mul_le_mul_of_nonneg_right (mul_le_mul h2 h1 (norm_nonneg _) (by positivity)) (norm_nonneg _)
          _ = max C0 0 * (2 : ℝ) ^ m * (1 + ‖u‖ ^ (2 * m)) * ‖w_S u‖ := by ring
      have hdom : Integrable (fun u : Space 3 => max C0 0 * (2 : ℝ) ^ m * (1 + ‖u‖ ^ (2 * m)) * ‖w_S u‖) volume := by
        have hrew : (fun u : Space 3 => max C0 0 * (2 : ℝ) ^ m * (1 + ‖u‖ ^ (2 * m)) * ‖w_S u‖) =
            fun u => (max C0 0 * (2 : ℝ) ^ m) * (‖u‖ ^ 0 * ‖w_S u‖ + ‖u‖ ^ (2 * m) * ‖w_S u‖) := by
          ext u; simp; ring
        rw [hrew]
        exact ((hw_S_mom 0).add (hw_S_mom (2 * m))).const_mul _
      refine hdom.mono' (((continuous_const.add (continuous_norm.pow 2)).pow m).mul (w_S.continuous.norm.pow 2)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun u => by
          rw [Real.norm_of_nonneg (by positivity)]; exact hbd u)
    have hint_w_m : Integrable (fun u : Space 3 => (1 + ‖u‖ ^ 2) ^ m * ‖𝓕⁻ w u‖ ^ 2) volume := by
      simp_rw [hw_fi]
      refine hint_v_m.mono'
        (((continuous_const.add (continuous_norm.pow 2)).pow m).mul (hg_cont.norm.pow 2)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun u => ?_)
      rw [Real.norm_of_nonneg (by positivity)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [hw_S_eq]
      have hgn := hg_norm_le u
      dsimp [g] at hgn; rw [hw_S_eq] at hgn
      exact sq_le_sq' (by linarith [norm_nonneg (((b (β + u) : ℝ) : ℂ) * w_S u), norm_nonneg (w_S u)]) hgn
    unfold Sob_sq
    refine integral_mono hint_w_m hint_v_m fun u => ?_
    rw [hw_fi u]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hb_Icc _).1, mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith [hb_Icc (β + u)])
  -- Plancherel identity `∫ ‖𝓕⁻ v u‖² = ∫ ‖v x‖²`
  have hv_L2_eq : (∫ u : Space 3, ‖𝓕⁻ v u‖ ^ 2) = ∫ x : Space 3, ‖v x‖ ^ 2 :=
    integral_norm_sq_fourierInv_3d v (hv_cd.continuous.integrable_of_hasCompactSupport hv_cs)
      (hv_cd.continuous.memLp_of_hasCompactSupport hv_cs)
  -- (4) Derivative error bound for `w - b β • v`
  have hw_err : ∀ j ≤ j₀, ∀ ξ : Space 3,
      ‖iteratedFDeriv ℝ j (fun x : Space 3 => w x - ((b β : ℝ) : ℂ) * v x) ξ‖ ≤
        C_err * K⁻¹ *
          (Real.sqrt (∫ x : Space 3, ‖v x‖ ^ 2)) ^ (1 - ((j₀ + 4 : ℝ) / (2 * J' : ℝ))) *
          (Real.sqrt (H_norm_sq J' v)) ^ ((j₀ + 4 : ℝ) / (2 * J' : ℝ)) := by
    let g_diff : Space 3 → ℂ := fun u => ((b (β + u) - b β : ℝ) : ℂ) * 𝓕⁻ v u
    have hg_diff_eq : (fun x : Space 3 => w x - ((b β : ℝ) : ℂ) * v x) = 𝓕 g_diff := by
      ext x
      have hv_inv : 𝓕 (𝓕⁻ v) x = v x := by
        have h := congr_arg (fun f : SchwartzMap (Space 3) ℂ => f x)
          (FourierTransform.fourier_fourierInv_eq (E := SchwartzMap (Space 3) ℂ) (F := SchwartzMap (Space 3) ℂ) v_S)
        have h1 : 𝓕 (𝓕⁻ v) x = 𝓕 (fun u => w_S u) x := congr_fun (congr_arg 𝓕 (funext hw_S_eq)) x
        rw [h1, ← SchwartzMap.fourier_coe]; exact h
      rw [← hv_inv]
      dsimp [w, M_op, g_diff]
      rw [← fourierTransform_eq_fourier_3d, ← fourierTransform_eq_fourier_3d, ← fourierTransform_eq_fourier_3d]
      unfold fourierTransform
      rw [← integral_const_mul]
      have h1 : Integrable (fun u : Space 3 => ((b (β + u) : ℝ) : ℂ) * 𝓕⁻ v u * ePhase (-inner ℝ u x)) volume := by
        have h0 := hg_mom 0; simp only [pow_zero, one_mul] at h0
        exact h0.mono' (hg_cont.aestronglyMeasurable.mul
          (continuous_ePhase.comp (continuous_inner.comp (continuous_id.prodMk continuous_const)).neg).aestronglyMeasurable)
          (Filter.Eventually.of_forall fun u => by simp [g, ePhase_norm])
      have h2 : Integrable (fun u : Space 3 => ((b β : ℝ) : ℂ) * (𝓕⁻ v u * ePhase (-inner ℝ u x))) volume := by
        simp_rw [hw_S_eq]
        exact ((w_S.integrable (μ := volume)).norm.const_mul ‖((b β : ℝ) : ℂ)‖).mono'
          (continuous_const.aestronglyMeasurable.mul (w_S.continuous.aestronglyMeasurable.mul
            (continuous_ePhase.comp (continuous_inner.comp (continuous_id.prodMk continuous_const)).neg).aestronglyMeasurable))
          (Filter.Eventually.of_forall fun u => by simp [ePhase_norm])
      rw [← integral_sub h1 h2]
      refine integral_congr_ae (Filter.Eventually.of_forall fun u => by push_cast; ring)
    have hg_diff_cont : Continuous g_diff := by
      have hrew : g_diff = fun u => ((b (β + u) - b β : ℝ) : ℂ) * w_S u := funext fun u => by simp [g_diff, hw_S_eq]
      rw [hrew]
      exact (Complex.continuous_ofReal.comp ((hb_cont.comp (continuous_const.add continuous_id)).sub continuous_const)).mul
        w_S.continuous
    have hg_diff_mom : ∀ k : ℕ, Integrable (fun u : Space 3 => ‖u‖ ^ k * ‖g_diff u‖) volume := by
      intro k
      refine ((hw_S_mom (k + 1)).const_mul (I_grad * K⁻¹)).mono'
        ((continuous_norm.pow k).mul hg_diff_cont.norm).aestronglyMeasurable
        (Filter.Eventually.of_forall fun u => ?_)
      rw [Real.norm_of_nonneg (by positivity)]
      dsimp [g_diff]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hw_S_eq]
      have hlip := hb_lip (β + u) β
      rw [add_sub_cancel_left] at hlip
      calc ‖u‖ ^ k * (|b (β + u) - b β| * ‖w_S u‖)
          ≤ ‖u‖ ^ k * (I_grad * K⁻¹ * ‖u‖ * ‖w_S u‖) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hlip (norm_nonneg _)) (by positivity)
        _ = I_grad * K⁻¹ * (‖u‖ ^ (k + 1) * ‖w_S u‖) := by rw [pow_succ]; ring
    -- Interpolation bound for `∫ (1 + ‖u‖²)^{j₀ + 4} * ‖𝓕⁻ v u‖²` via pointwise Young's inequality!
    let lam : ℝ := (j₀ + 4 : ℝ) / (2 * J' : ℝ)
    have h2J_pos : (0 : ℝ) < (2 * J' : ℝ) := by exact_mod_cast (show 0 < 2 * J' by omega)
    have hlam_pos : 0 < lam := div_pos (by positivity) h2J_pos
    have hlam_lt1 : lam < 1 := (div_lt_one h2J_pos).2 (by exact_mod_cast hjJ)
    have hinterp : Sob_sq (j₀ + 4) v ≤
        (∫ x : Space 3, ‖v x‖ ^ 2) ^ (1 - lam) * (H_norm_sq J' v) ^ lam := by
      set L := ∫ x : Space 3, ‖v x‖ ^ 2
      set H := H_norm_sq J' v
      have hL_nn : 0 ≤ L := integral_nonneg fun _ => sq_nonneg _
      have hH_nn : 0 ≤ H := H_norm_sq_nonneg J' v
      have hint_L : Integrable (fun u : Space 3 => ‖𝓕⁻ v u‖ ^ 2) volume := by
        simp_rw [hw_S_eq]; exact (SchwartzMap.memLp w_S 2 (by norm_num) volume).norm.integrable_sq
      have hint_H : Integrable (fun u : Space 3 => (1 + ‖u‖ ^ 2) ^ (2 * J') * ‖𝓕⁻ v u‖ ^ 2) volume := by
        simp_rw [hw_S_eq]
        obtain ⟨C0, hC0⟩ := w_S.decay' 0 0
        have hdom : Integrable (fun u : Space 3 => (max C0 0 * (2 : ℝ) ^ (2 * J')) *
            (‖u‖ ^ 0 * ‖w_S u‖ + ‖u‖ ^ (2 * (2 * J')) * ‖w_S u‖)) volume :=
          ((hw_S_mom 0).add (hw_S_mom (2 * (2 * J')))).const_mul _
        refine hdom.mono' (((continuous_const.add (continuous_norm.pow 2)).pow (2 * J')).mul
          (w_S.continuous.norm.pow 2)).aestronglyMeasurable (Filter.Eventually.of_forall fun u => ?_)
        rw [Real.norm_of_nonneg (by positivity)]
        have h1 : ‖w_S u‖ ≤ max C0 0 := by
          have := hC0 u; rw [pow_zero, one_mul, norm_iteratedFDeriv_zero] at this; exact this.trans (le_max_left _ _)
        have h2 : (1 + ‖u‖ ^ 2) ^ (2 * J') ≤ (2 : ℝ) ^ (2 * J') * (1 + ‖u‖ ^ (2 * (2 * J'))) := by
          by_cases hu : ‖u‖ ≤ 1
          · have hsq : 1 + ‖u‖ ^ 2 ≤ 2 := by nlinarith [norm_nonneg u]
            calc (1 + ‖u‖ ^ 2) ^ (2 * J') ≤ (2 : ℝ) ^ (2 * J') := pow_le_pow_left₀ (by positivity) hsq _
              _ ≤ (2 : ℝ) ^ (2 * J') * (1 + ‖u‖ ^ (2 * (2 * J'))) := by
                  nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (2 * J'), pow_nonneg (norm_nonneg u) (2 * (2 * J'))]
          · push Not at hu
            have hsq : 1 + ‖u‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 := by nlinarith
            calc (1 + ‖u‖ ^ 2) ^ (2 * J') ≤ (2 * ‖u‖ ^ 2) ^ (2 * J') := pow_le_pow_left₀ (by positivity) hsq _
              _ = (2 : ℝ) ^ (2 * J') * ‖u‖ ^ (2 * (2 * J')) := by rw [mul_pow, ← pow_mul]
              _ ≤ (2 : ℝ) ^ (2 * J') * (1 + ‖u‖ ^ (2 * (2 * J'))) :=
                  mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        calc (1 + ‖u‖ ^ 2) ^ (2 * J') * ‖w_S u‖ ^ 2
            = (1 + ‖u‖ ^ 2) ^ (2 * J') * ‖w_S u‖ * ‖w_S u‖ := by ring
          _ ≤ ((2 : ℝ) ^ (2 * J') * (1 + ‖u‖ ^ (2 * (2 * J')))) * max C0 0 * ‖w_S u‖ :=
              mul_le_mul_of_nonneg_right (mul_le_mul h2 h1 (norm_nonneg _) (by positivity)) (norm_nonneg _)
          _ = max C0 0 * (2 : ℝ) ^ (2 * J') * (‖u‖ ^ 0 * ‖w_S u‖ + ‖u‖ ^ (2 * (2 * J')) * ‖w_S u‖) := by
              simp; ring
      have hint_mid : Integrable (fun u : Space 3 => (1 + ‖u‖ ^ 2) ^ (j₀ + 4) * ‖𝓕⁻ v u‖ ^ 2) volume := by
        refine hint_H.mono' (((continuous_const.add (continuous_norm.pow 2)).pow (j₀ + 4)).mul
          (by simp_rw [hw_S_eq]; exact w_S.continuous.norm.pow 2)).aestronglyMeasurable
          (Filter.Eventually.of_forall fun u => ?_)
        rw [Real.norm_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith [sq_nonneg ‖u‖]) hjJ.le) (sq_nonneg _)
      by_cases hL0 : L = 0
      · -- If `L = 0`, then `𝓕⁻ v = 0` a.e., so `Sob_sq (j₀ + 4) v = 0`!
        have hae0 : (fun u : Space 3 => ‖𝓕⁻ v u‖ ^ 2) =ᵐ[volume] 0 := by
          rw [← hv_L2_eq] at hL0
          exact (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hint_L).1 hL0
        have hS0 : Sob_sq (j₀ + 4) v = 0 := by
          unfold Sob_sq
          refine integral_eq_zero_of_ae ?_
          filter_upwards [hae0] with u hu
          simp [hu]
        rw [hS0]
        exact mul_nonneg (Real.rpow_nonneg hL_nn _) (Real.rpow_nonneg hH_nn _)
      · have hL_pos : 0 < L := lt_of_le_of_ne hL_nn (Ne.symm hL0)
        have hH_ge_L : L ≤ H := by
          rw [← hv_L2_eq]
          refine integral_mono hint_L hint_H fun u => ?_
          have hge1 : (1 : ℝ) ≤ (1 + ‖u‖ ^ 2) ^ (2 * J') := one_le_pow₀ (by linarith [sq_nonneg ‖u‖])
          simpa using mul_le_mul_of_nonneg_right hge1 (sq_nonneg ‖𝓕⁻ v u‖)
        have hH_pos : 0 < H := lt_of_lt_of_le hL_pos hH_ge_L
        -- Choose optimal `t = (L / H) ^ (1 - lam) > 0`
        let p_exp : ℝ := lam⁻¹
        let q_exp : ℝ := (1 - lam)⁻¹
        have hpq : p_exp.HolderConjugate q_exp := by
          rw [Real.holderConjugate_iff]
          refine ⟨(one_lt_inv₀ hlam_pos).2 hlam_lt1, ?_⟩
          simp [p_exp, q_exp]
        let t : ℝ := (L / H) ^ (1 - lam)
        have ht_pos : 0 < t := Real.rpow_pos_of_pos (div_pos hL_pos hH_pos) _
        have hpt : ∀ u : Space 3,
            (1 + ‖u‖ ^ 2) ^ (j₀ + 4) ≤
              lam * t * (1 + ‖u‖ ^ 2) ^ (2 * J') + (1 - lam) * t ^ (-lam / (1 - lam)) := by
          intro u
          set x : ℝ := 1 + ‖u‖ ^ 2
          have hx_pos : 0 < x := by positivity
          let a_y : ℝ := (t * x ^ (2 * J')) ^ lam
          let b_y : ℝ := t ^ (-lam)
          have hy := Real.young_inequality_of_nonneg (a := a_y) (b := b_y)
            (Real.rpow_nonneg (mul_nonneg ht_pos.le (pow_nonneg hx_pos.le _)) _)
            (Real.rpow_nonneg ht_pos.le _) hpq
          have ha_pow : a_y ^ p_exp = t * x ^ (2 * J') := by
            dsimp [a_y, p_exp]
            rw [← Real.rpow_mul (mul_nonneg ht_pos.le (pow_nonneg hx_pos.le _)), mul_inv_cancel₀ hlam_pos.ne', Real.rpow_one]
          have hb_pow : b_y ^ q_exp = t ^ (-lam / (1 - lam)) := by
            dsimp [b_y, q_exp]
            rw [← Real.rpow_mul ht_pos.le, div_eq_mul_inv]
          have hab : a_y * b_y = x ^ (j₀ + 4) := by
            dsimp [a_y, b_y]
            rw [Real.mul_rpow ht_pos.le (pow_nonneg hx_pos.le _), mul_comm (t ^ lam), mul_assoc,
              ← Real.rpow_add ht_pos, add_neg_cancel, Real.rpow_zero, mul_one,
              ← Real.rpow_natCast x (2 * J'), ← Real.rpow_mul hx_pos.le]
            have hexp : ((2 * J' : ℕ) : ℝ) * lam = ((j₀ + 4 : ℕ) : ℝ) := by
              have hJ'_ne : (J' : ℝ) ≠ 0 := by
                have : 0 < J' := by omega
                positivity
              dsimp [lam]; push_cast; field_simp [hJ'_ne]
            rw [hexp, Real.rpow_natCast]
          rw [hab, ha_pow, hb_pow] at hy
          dsimp [p_exp, q_exp] at hy
          rw [div_inv_eq_mul, div_inv_eq_mul] at hy
          linarith
        unfold Sob_sq
        calc ∫ u : Space 3, (1 + ‖u‖ ^ 2) ^ (j₀ + 4) * ‖𝓕⁻ v u‖ ^ 2
            ≤ ∫ u : Space 3, (lam * t * (1 + ‖u‖ ^ 2) ^ (2 * J') + (1 - lam) * t ^ (-lam / (1 - lam))) * ‖𝓕⁻ v u‖ ^ 2 :=
              integral_mono hint_mid
                (((hint_H.const_mul (lam * t)).add (hint_L.const_mul ((1 - lam) * t ^ (-lam / (1 - lam))))).congr
                  (Filter.Eventually.of_forall fun u => by simp only [Pi.add_apply]; ring))
                fun u => mul_le_mul_of_nonneg_right (hpt u) (sq_nonneg _)
          _ = lam * t * H + (1 - lam) * t ^ (-lam / (1 - lam)) * L := by
              have hrew : (fun u : Space 3 =>
                  (lam * t * (1 + ‖u‖ ^ 2) ^ (2 * J') + (1 - lam) * t ^ (-lam / (1 - lam))) * ‖𝓕⁻ v u‖ ^ 2) =
                  fun u => (lam * t) * ((1 + ‖u‖ ^ 2) ^ (2 * J') * ‖𝓕⁻ v u‖ ^ 2) +
                    ((1 - lam) * t ^ (-lam / (1 - lam))) * ‖𝓕⁻ v u‖ ^ 2 := funext fun u => by ring
              rw [hrew, integral_add (hint_H.const_mul _) (hint_L.const_mul _),
                integral_const_mul, integral_const_mul, hv_L2_eq]; rfl
          _ = L ^ (1 - lam) * H ^ lam := by
              have ht1 : t * H = L ^ (1 - lam) * H ^ lam := by
                dsimp [t]
                rw [Real.div_rpow hL_pos.le hH_pos.le, div_mul_eq_mul_div, mul_div_assoc]
                have h2 : H / H ^ (1 - lam) = H ^ lam := by
                  rw [Real.rpow_sub hH_pos, Real.rpow_one, div_div_cancel₀ hH_pos.ne']
                rw [h2]
              have ht2 : t ^ (-lam / (1 - lam)) * L = L ^ (1 - lam) * H ^ lam := by
                dsimp [t]
                rw [← Real.rpow_mul (div_nonneg hL_pos.le hH_pos.le)]
                have hexp : (1 - lam) * (-lam / (1 - lam)) = -lam := by
                  field_simp [(sub_pos.2 hlam_lt1).ne']
                rw [hexp, Real.div_rpow hL_pos.le hH_pos.le, Real.rpow_neg hL_pos.le,
                  Real.rpow_neg hH_pos.le, inv_div_inv]
                have h1 : L / L ^ lam = L ^ (1 - lam) := by
                  rw [Real.rpow_sub hL_pos, Real.rpow_one]
                calc H ^ lam / L ^ lam * L = (L / L ^ lam) * H ^ lam := by ring
                  _ = L ^ (1 - lam) * H ^ lam := by rw [h1]
              rw [mul_assoc, ht1, mul_assoc, ht2]; ring
    -- Now bound `∫ (1 + ‖u‖)^{j₀ + 1} ‖𝓕⁻ v u‖` by Cauchy-Schwarz against `(1 + ‖u‖²)^{-1}`!
    have hL1_mom : (∫ u : Space 3, (1 + ‖u‖) ^ (j₀ + 1) * ‖𝓕⁻ v u‖) ≤
        Real.sqrt (I_wt + 1) * (2 : ℝ) ^ (j₀ + 4) *
          (Real.sqrt (∫ x : Space 3, ‖v x‖ ^ 2)) ^ (1 - lam) *
          (Real.sqrt (H_norm_sq J' v)) ^ lam := by
      have hint_lhs : Integrable (fun u : Space 3 => (1 + ‖u‖) ^ (j₀ + 1) * ‖𝓕⁻ v u‖) volume := by
        simp_rw [hw_S_eq]
        have hbd : ∀ u : Space 3, (1 + ‖u‖) ^ (j₀ + 1) * ‖w_S u‖ ≤
            (2 : ℝ) ^ (j₀ + 1) * (‖u‖ ^ 0 * ‖w_S u‖ + ‖u‖ ^ (j₀ + 1) * ‖w_S u‖) := by
          intro u
          have h1 : (1 + ‖u‖) ^ (j₀ + 1) ≤ (2 : ℝ) ^ (j₀ + 1) * (1 + ‖u‖ ^ (j₀ + 1)) := by
            by_cases hu : ‖u‖ ≤ 1
            · calc (1 + ‖u‖) ^ (j₀ + 1) ≤ (2 : ℝ) ^ (j₀ + 1) := pow_le_pow_left₀ (by positivity) (by linarith) _
                _ ≤ (2 : ℝ) ^ (j₀ + 1) * (1 + ‖u‖ ^ (j₀ + 1)) := by
                    nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (j₀ + 1), pow_nonneg (norm_nonneg u) (j₀ + 1)]
            · push Not at hu
              calc (1 + ‖u‖) ^ (j₀ + 1) ≤ (2 * ‖u‖) ^ (j₀ + 1) := pow_le_pow_left₀ (by positivity) (by linarith) _
                _ = (2 : ℝ) ^ (j₀ + 1) * ‖u‖ ^ (j₀ + 1) := mul_pow _ _ _
                _ ≤ (2 : ℝ) ^ (j₀ + 1) * (1 + ‖u‖ ^ (j₀ + 1)) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          calc (1 + ‖u‖) ^ (j₀ + 1) * ‖w_S u‖
              ≤ ((2 : ℝ) ^ (j₀ + 1) * (1 + ‖u‖ ^ (j₀ + 1))) * ‖w_S u‖ :=
                mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
            _ = (2 : ℝ) ^ (j₀ + 1) * (‖u‖ ^ 0 * ‖w_S u‖ + ‖u‖ ^ (j₀ + 1) * ‖w_S u‖) := by simp; ring
        exact (((hw_S_mom 0).add (hw_S_mom (j₀ + 1))).const_mul _).mono'
          (((continuous_const.add continuous_norm).pow (j₀ + 1)).mul w_S.continuous.norm).aestronglyMeasurable
          (Filter.Eventually.of_forall fun u => by rw [Real.norm_of_nonneg (by positivity)]; exact hbd u)
      -- Pointwise Cauchy-Schwarz / AM-GM with parameter `s > 0`:
      -- `(1 + ‖u‖)^{j₀+1} ‖𝓕⁻ v u‖ = ((1 + ‖u‖²)^{-1}) * ((1 + ‖u‖²) (1 + ‖u‖)^{j₀+1} ‖𝓕⁻ v u‖)`
      -- `((1 + ‖u‖²) (1 + ‖u‖)^{j₀+1})² ≤ 2^{j₀+1} (1 + ‖u‖²)^{j₀+3} ≤ 2^{2(j₀+4)} (1 + ‖u‖²)^{j₀+4}`!
      have hint_sob_j : Integrable (fun u : Space 3 => (1 + ‖u‖ ^ 2) ^ (j₀ + 4) * ‖𝓕⁻ v u‖ ^ 2) volume := by
        simp_rw [hw_S_eq]
        obtain ⟨C0, hC0⟩ := w_S.decay' 0 0
        have hdom : Integrable (fun u : Space 3 => (max C0 0 * (2 : ℝ) ^ (j₀ + 4)) *
            (‖u‖ ^ 0 * ‖w_S u‖ + ‖u‖ ^ (2 * (j₀ + 4)) * ‖w_S u‖)) volume :=
          ((hw_S_mom 0).add (hw_S_mom (2 * (j₀ + 4)))).const_mul _
        refine hdom.mono' (((continuous_const.add (continuous_norm.pow 2)).pow (j₀ + 4)).mul
          (w_S.continuous.norm.pow 2)).aestronglyMeasurable (Filter.Eventually.of_forall fun u => ?_)
        rw [Real.norm_of_nonneg (by positivity)]
        have h1 : ‖w_S u‖ ≤ max C0 0 := by
          have := hC0 u; rw [pow_zero, one_mul, norm_iteratedFDeriv_zero] at this; exact this.trans (le_max_left _ _)
        have h2 : (1 + ‖u‖ ^ 2) ^ (j₀ + 4) ≤ (2 : ℝ) ^ (j₀ + 4) * (1 + ‖u‖ ^ (2 * (j₀ + 4))) := by
          by_cases hu : ‖u‖ ≤ 1
          · have hsq : 1 + ‖u‖ ^ 2 ≤ 2 := by nlinarith [norm_nonneg u]
            calc (1 + ‖u‖ ^ 2) ^ (j₀ + 4) ≤ (2 : ℝ) ^ (j₀ + 4) := pow_le_pow_left₀ (by positivity) hsq _
              _ ≤ (2 : ℝ) ^ (j₀ + 4) * (1 + ‖u‖ ^ (2 * (j₀ + 4))) := by
                  nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (j₀ + 4), pow_nonneg (norm_nonneg u) (2 * (j₀ + 4))]
          · push Not at hu
            have hsq : 1 + ‖u‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 := by nlinarith
            calc (1 + ‖u‖ ^ 2) ^ (j₀ + 4) ≤ (2 * ‖u‖ ^ 2) ^ (j₀ + 4) := pow_le_pow_left₀ (by positivity) hsq _
              _ = (2 : ℝ) ^ (j₀ + 4) * ‖u‖ ^ (2 * (j₀ + 4)) := by rw [mul_pow, ← pow_mul]
              _ ≤ (2 : ℝ) ^ (j₀ + 4) * (1 + ‖u‖ ^ (2 * (j₀ + 4))) :=
                  mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        calc (1 + ‖u‖ ^ 2) ^ (j₀ + 4) * ‖w_S u‖ ^ 2
            = (1 + ‖u‖ ^ 2) ^ (j₀ + 4) * ‖w_S u‖ * ‖w_S u‖ := by ring
          _ ≤ ((2 : ℝ) ^ (j₀ + 4) * (1 + ‖u‖ ^ (2 * (j₀ + 4)))) * max C0 0 * ‖w_S u‖ :=
              mul_le_mul_of_nonneg_right (mul_le_mul h2 h1 (norm_nonneg _) (by positivity)) (norm_nonneg _)
          _ = max C0 0 * (2 : ℝ) ^ (j₀ + 4) * (‖u‖ ^ 0 * ‖w_S u‖ + ‖u‖ ^ (2 * (j₀ + 4)) * ‖w_S u‖) := by
              simp; ring
      have hcs_int : (∫ u : Space 3, (1 + ‖u‖) ^ (j₀ + 1) * ‖𝓕⁻ v u‖) ≤
          Real.sqrt (I_wt + 1) * ((2 : ℝ) ^ (j₀ + 4) * Real.sqrt (Sob_sq (j₀ + 4) v)) := by
        set S := Sob_sq (j₀ + 4) v
        have hS_nn : 0 ≤ S := Sob_sq_nonneg (j₀ + 4) v
        by_cases hS0 : S = 0
        · have hae0 : (fun u : Space 3 => (1 + ‖u‖ ^ 2) ^ (j₀ + 4) * ‖𝓕⁻ v u‖ ^ 2) =ᵐ[volume] 0 :=
            (integral_eq_zero_iff_of_nonneg (fun _ => by positivity) hint_sob_j).1 hS0
          have hI0 : (∫ u : Space 3, (1 + ‖u‖) ^ (j₀ + 1) * ‖𝓕⁻ v u‖) = 0 := by
            refine integral_eq_zero_of_ae ?_
            filter_upwards [hae0] with u hu
            have hpos : (1 + ‖u‖ ^ 2) ^ (j₀ + 4) ≠ 0 := by positivity
            have hv0 : ‖𝓕⁻ v u‖ = 0 := by
              have h1 := mul_eq_zero.1 hu
              rcases h1 with h1 | h2
              · exact absurd h1 hpos
              · exact sq_eq_zero_iff.1 h2
            simp [hv0]
          rw [hI0]; positivity
        · have hS_pos : 0 < S := lt_of_le_of_ne hS_nn (Ne.symm hS0)
          have hIW_pos : 0 < I_wt + 1 := by linarith
          let s : ℝ := Real.sqrt (S / (I_wt + 1))
          have hs_pos : 0 < s := Real.sqrt_pos.2 (div_pos hS_pos hIW_pos)
          have hpt_amgm : ∀ u : Space 3,
              (1 + ‖u‖) ^ (j₀ + 1) * ‖𝓕⁻ v u‖ ≤
                (2 : ℝ) ^ (j₀ + 4) *
                  ((s / 2) * (1 + ‖u‖ ^ 2) ^ (-2 : ℤ) + (2 * s)⁻¹ * ((1 + ‖u‖ ^ 2) ^ (j₀ + 4) * ‖𝓕⁻ v u‖ ^ 2)) := by
            intro u
            set x : ℝ := 1 + ‖u‖ ^ 2
            have hx_pos : 0 < x := by positivity
            have h1u : (1 + ‖u‖) ^ 2 ≤ 2 * x := by nlinarith [sq_nonneg (1 - ‖u‖)]
            set a : ℝ := x ^ (-1 : ℤ)
            set b_term : ℝ := x * (1 + ‖u‖) ^ (j₀ + 1) * ‖𝓕⁻ v u‖ / (2 : ℝ) ^ (j₀ + 4)
            have hab_amgm : a * b_term ≤ (s / 2) * a ^ 2 + (2 * s)⁻¹ * b_term ^ 2 := by
              have hsq : 0 ≤ (Real.sqrt s * a - (Real.sqrt s)⁻¹ * b_term) ^ 2 := sq_nonneg _
              have h1 : (Real.sqrt s * a - (Real.sqrt s)⁻¹ * b_term) ^ 2 =
                  s * a ^ 2 - 2 * (a * b_term) + s⁻¹ * b_term ^ 2 := by
                have hs1 : Real.sqrt s ^ 2 = s := Real.sq_sqrt hs_pos.le
                have hs2 : Real.sqrt s * (Real.sqrt s)⁻¹ = 1 := mul_inv_cancel₀ (Real.sqrt_pos.2 hs_pos).ne'
                calc _ = Real.sqrt s ^ 2 * a ^ 2 - 2 * (Real.sqrt s * (Real.sqrt s)⁻¹) * (a * b_term) +
                          (Real.sqrt s ^ 2)⁻¹ * b_term ^ 2 := by rw [← inv_pow]; ring
                  _ = s * a ^ 2 - 2 * (a * b_term) + s⁻¹ * b_term ^ 2 := by rw [hs1, hs2]; ring
              rw [h1] at hsq
              have h2s : (2 * s)⁻¹ = s⁻¹ / 2 := by field_simp [hs_pos.ne']
              rw [h2s]; linarith
            have ha_sq : a ^ 2 = x ^ (-2 : ℤ) := by
              dsimp [a]; rw [zpow_neg_one, inv_pow, zpow_neg, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast]
            have hb_sq : b_term ^ 2 ≤ x ^ (j₀ + 4) * ‖𝓕⁻ v u‖ ^ 2 := by
              dsimp [b_term]
              rw [div_pow, mul_pow, mul_pow]
              have h1 : ((1 + ‖u‖) ^ (j₀ + 1)) ^ 2 ≤ (2 : ℝ) ^ (j₀ + 1) * x ^ (j₀ + 1) := by
                rw [← pow_mul, mul_comm (j₀ + 1) 2, pow_mul, ← mul_pow]
                exact pow_le_pow_left₀ (by positivity) h1u (j₀ + 1)
              have h2 : (2 : ℝ) ^ (j₀ + 1) ≤ ((2 : ℝ) ^ (j₀ + 4)) ^ 2 := by
                rw [← pow_mul]
                exact pow_le_pow_right₀ (by norm_num) (by omega)
              have h3 : x ^ 2 * x ^ (j₀ + 1) ≤ x ^ (j₀ + 4) := by
                rw [← pow_add]
                exact pow_le_pow_right₀ (by dsimp [x]; linarith [sq_nonneg ‖u‖]) (by omega)
              rw [div_le_iff₀ (by positivity)]
              calc x ^ 2 * ((1 + ‖u‖) ^ (j₀ + 1)) ^ 2 * ‖𝓕⁻ v u‖ ^ 2
                  ≤ x ^ 2 * ((2 : ℝ) ^ (j₀ + 1) * x ^ (j₀ + 1)) * ‖𝓕⁻ v u‖ ^ 2 :=
                    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (sq_nonneg x)) (sq_nonneg _)
                _ = (2 : ℝ) ^ (j₀ + 1) * (x ^ 2 * x ^ (j₀ + 1)) * ‖𝓕⁻ v u‖ ^ 2 := by ring
                _ ≤ ((2 : ℝ) ^ (j₀ + 4)) ^ 2 * x ^ (j₀ + 4) * ‖𝓕⁻ v u‖ ^ 2 :=
                    mul_le_mul_of_nonneg_right (mul_le_mul h2 h3 (by positivity) (by positivity)) (sq_nonneg _)
                _ = x ^ (j₀ + 4) * ‖𝓕⁻ v u‖ ^ 2 * ((2 : ℝ) ^ (j₀ + 4)) ^ 2 := by ring
            have hab_eq : (2 : ℝ) ^ (j₀ + 4) * (a * b_term) = (1 + ‖u‖) ^ (j₀ + 1) * ‖𝓕⁻ v u‖ := by
              dsimp [a, b_term]
              rw [zpow_neg_one]
              field_simp [hx_pos.ne']
            rw [← hab_eq]
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [← ha_sq]
            exact hab_amgm.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hb_sq (inv_nonneg.2 (mul_nonneg (by norm_num) hs_pos.le))))
          calc ∫ u : Space 3, (1 + ‖u‖) ^ (j₀ + 1) * ‖𝓕⁻ v u‖
              ≤ ∫ u : Space 3, (2 : ℝ) ^ (j₀ + 4) *
                  ((s / 2) * (1 + ‖u‖ ^ 2) ^ (-2 : ℤ) + (2 * s)⁻¹ * ((1 + ‖u‖ ^ 2) ^ (j₀ + 4) * ‖𝓕⁻ v u‖ ^ 2)) :=
                integral_mono hint_lhs
                  (((integrable_inv_one_add_norm_sq_sq_3d.const_mul (s / 2)).add
                    (hint_sob_j.const_mul (2 * s)⁻¹)).const_mul _)
                  hpt_amgm
            _ = (2 : ℝ) ^ (j₀ + 4) * ((s / 2) * I_wt + (2 * s)⁻¹ * S) := by
                rw [integral_const_mul, integral_add (integrable_inv_one_add_norm_sq_sq_3d.const_mul _)
                  (hint_sob_j.const_mul _), integral_const_mul, integral_const_mul]; rfl
            _ ≤ (2 : ℝ) ^ (j₀ + 4) * ((s / 2) * (I_wt + 1) + (2 * s)⁻¹ * S) := by
                refine mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) (by positivity)
                exact mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hs_pos.le (by norm_num))
            _ = Real.sqrt (I_wt + 1) * ((2 : ℝ) ^ (j₀ + 4) * Real.sqrt S) := by
                have hs_eq : (s / 2) * (I_wt + 1) + (2 * s)⁻¹ * S = Real.sqrt (I_wt + 1) * Real.sqrt S := by
                  dsimp [s]
                  rw [Real.sqrt_div hS_nn]
                  have h1 := Real.mul_self_sqrt hIW_pos.le
                  have h2 := Real.mul_self_sqrt hS_nn
                  field_simp [(Real.sqrt_pos.2 hIW_pos).ne', (Real.sqrt_pos.2 hS_pos).ne']
                  nlinarith
                rw [hs_eq]; ring
      -- Combine with `hinterp`
      calc ∫ u : Space 3, (1 + ‖u‖) ^ (j₀ + 1) * ‖𝓕⁻ v u‖
          ≤ Real.sqrt (I_wt + 1) * ((2 : ℝ) ^ (j₀ + 4) * Real.sqrt (Sob_sq (j₀ + 4) v)) := hcs_int
        _ ≤ Real.sqrt (I_wt + 1) * ((2 : ℝ) ^ (j₀ + 4) *
              Real.sqrt ((∫ x : Space 3, ‖v x‖ ^ 2) ^ (1 - lam) * (H_norm_sq J' v) ^ lam)) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hinterp) (by positivity))
              (Real.sqrt_nonneg _)
        _ = Real.sqrt (I_wt + 1) * (2 : ℝ) ^ (j₀ + 4) *
              (Real.sqrt (∫ x : Space 3, ‖v x‖ ^ 2)) ^ (1 - lam) *
              (Real.sqrt (H_norm_sq J' v)) ^ lam := by
            have hL_nn : 0 ≤ ∫ x : Space 3, ‖v x‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
            have hH_nn : 0 ≤ H_norm_sq J' v := H_norm_sq_nonneg J' v
            have hL_sq : Real.sqrt ((∫ x : Space 3, ‖v x‖ ^ 2) ^ (1 - lam)) =
                (Real.sqrt (∫ x : Space 3, ‖v x‖ ^ 2)) ^ (1 - lam) := by
              rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hL_nn, ← Real.rpow_mul hL_nn, mul_comm]
            have hH_sq : Real.sqrt ((H_norm_sq J' v) ^ lam) = (Real.sqrt (H_norm_sq J' v)) ^ lam := by
              rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hH_nn, ← Real.rpow_mul hH_nn, mul_comm]
            rw [Real.sqrt_mul (Real.rpow_nonneg hL_nn _), hL_sq, hH_sq]
            ring
    intro j hj ξ
    rw [hg_diff_eq]
    have hbd := (fourier_contDiff_and_iteratedFDeriv g_diff hg_diff_cont.aestronglyMeasurable hg_diff_mom).2.2 j ξ
    refine hbd.trans ?_
    have h2pi_le : (2 * Real.pi) ^ j ≤ (2 * Real.pi) ^ j₀ :=
      pow_le_pow_right₀ (by linarith [Real.pi_gt_three]) hj
    have hint_le : (∫ u : Space 3, ‖u‖ ^ j * ‖g_diff u‖) ≤
        (I_grad + 1) * K⁻¹ * ∫ u : Space 3, (1 + ‖u‖) ^ (j₀ + 1) * ‖𝓕⁻ v u‖ := by
      rw [← integral_const_mul]
      refine integral_mono (hg_diff_mom j) ?_ fun u => ?_
      · simp_rw [hw_S_eq]
        have h1 : Integrable (fun u : Space 3 => (1 + ‖u‖) ^ (j₀ + 1) * ‖w_S u‖) volume := by
          have hdom : Integrable (fun u : Space 3 => (2 : ℝ) ^ (j₀ + 1) *
              (‖u‖ ^ 0 * ‖w_S u‖ + ‖u‖ ^ (j₀ + 1) * ‖w_S u‖)) volume :=
            ((hw_S_mom 0).add (hw_S_mom (j₀ + 1))).const_mul _
          refine hdom.mono' (((continuous_const.add continuous_norm).pow (j₀ + 1)).mul
            w_S.continuous.norm).aestronglyMeasurable (Filter.Eventually.of_forall fun u => ?_)
          rw [Real.norm_of_nonneg (by positivity)]
          have h2 : (1 + ‖u‖) ^ (j₀ + 1) ≤ (2 : ℝ) ^ (j₀ + 1) * (1 + ‖u‖ ^ (j₀ + 1)) := by
            by_cases hu : ‖u‖ ≤ 1
            · calc (1 + ‖u‖) ^ (j₀ + 1) ≤ (2 : ℝ) ^ (j₀ + 1) := pow_le_pow_left₀ (by positivity) (by linarith) _
                _ ≤ (2 : ℝ) ^ (j₀ + 1) * (1 + ‖u‖ ^ (j₀ + 1)) := by
                    nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (j₀ + 1), pow_nonneg (norm_nonneg u) (j₀ + 1)]
            · push Not at hu
              calc (1 + ‖u‖) ^ (j₀ + 1) ≤ (2 * ‖u‖) ^ (j₀ + 1) := pow_le_pow_left₀ (by positivity) (by linarith) _
                _ = (2 : ℝ) ^ (j₀ + 1) * ‖u‖ ^ (j₀ + 1) := mul_pow _ _ _
                _ ≤ (2 : ℝ) ^ (j₀ + 1) * (1 + ‖u‖ ^ (j₀ + 1)) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          calc (1 + ‖u‖) ^ (j₀ + 1) * ‖w_S u‖
              ≤ ((2 : ℝ) ^ (j₀ + 1) * (1 + ‖u‖ ^ (j₀ + 1))) * ‖w_S u‖ :=
                mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
            _ = (2 : ℝ) ^ (j₀ + 1) * (‖u‖ ^ 0 * ‖w_S u‖ + ‖u‖ ^ (j₀ + 1) * ‖w_S u‖) := by simp; ring
        exact h1.const_mul _
      · dsimp [g_diff]
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have hlip := hb_lip (β + u) β
        rw [add_sub_cancel_left] at hlip
        have hpow : ‖u‖ ^ (j + 1) ≤ (1 + ‖u‖) ^ (j₀ + 1) := by
          calc ‖u‖ ^ (j + 1) ≤ (1 + ‖u‖) ^ (j + 1) := pow_le_pow_left₀ (norm_nonneg _) (by linarith) _
            _ ≤ (1 + ‖u‖) ^ (j₀ + 1) := pow_le_pow_right₀ (by linarith [norm_nonneg u]) (by omega)
        calc ‖u‖ ^ j * (|b (β + u) - b β| * ‖𝓕⁻ v u‖)
            ≤ ‖u‖ ^ j * (I_grad * K⁻¹ * ‖u‖ * ‖𝓕⁻ v u‖) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hlip (norm_nonneg _)) (by positivity)
          _ = I_grad * K⁻¹ * (‖u‖ ^ (j + 1) * ‖𝓕⁻ v u‖) := by rw [pow_succ]; ring
          _ ≤ (I_grad + 1) * K⁻¹ * ((1 + ‖u‖) ^ (j₀ + 1) * ‖𝓕⁻ v u‖) :=
              mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
                (mul_le_mul_of_nonneg_right hpow (norm_nonneg _)) (by positivity) (by positivity)
    calc (2 * Real.pi) ^ j * ∫ u : Space 3, ‖u‖ ^ j * ‖g_diff u‖
        ≤ (2 * Real.pi) ^ j₀ * ((I_grad + 1) * K⁻¹ * ∫ u : Space 3, (1 + ‖u‖) ^ (j₀ + 1) * ‖𝓕⁻ v u‖) :=
          mul_le_mul h2pi_le hint_le (integral_nonneg fun _ => by positivity) (by positivity)
      _ ≤ (2 * Real.pi) ^ j₀ * ((I_grad + 1) * K⁻¹ *
            (Real.sqrt (I_wt + 1) * (2 : ℝ) ^ (j₀ + 4) *
              (Real.sqrt (∫ x : Space 3, ‖v x‖ ^ 2)) ^ (1 - lam) *
              (Real.sqrt (H_norm_sq J' v)) ^ lam)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hL1_mom (by positivity)) (by positivity)
      _ = C_err * K⁻¹ *
            (Real.sqrt (∫ x : Space 3, ‖v x‖ ^ 2)) ^ (1 - lam) *
            (Real.sqrt (H_norm_sq J' v)) ^ lam := by dsimp [C_err]; ring
  -- (5) Tail bound `∫_{‖u‖ ≥ K²} ‖𝓕⁻ v u‖² ≤ K^{-8 J'} H_norm_sq J' v`
  have hw_tail : (∫ u in {u : Space 3 | K ^ 2 ≤ ‖u‖}, ‖𝓕⁻ v u‖ ^ 2) ≤
      K ^ (-(8 * J' : ℤ)) * H_norm_sq J' v := by
    let S_tail : Set (Space 3) := {u : Space 3 | K ^ 2 ≤ ‖u‖}
    have hS_meas : MeasurableSet S_tail := (isClosed_le continuous_const continuous_norm).measurableSet
    have hint_L2 : Integrable (fun u : Space 3 => ‖𝓕⁻ v u‖ ^ 2) volume := by
      simp_rw [hw_S_eq]; exact (SchwartzMap.memLp w_S 2 (by norm_num) volume).norm.integrable_sq
    have hint_H : Integrable (fun u : Space 3 => (1 + ‖u‖ ^ 2) ^ (2 * J') * ‖𝓕⁻ v u‖ ^ 2) volume := by
      have h1 := H_norm_sq_eq_integral_LapOp_iter J' v hv_cd hv_cs
      obtain ⟨hcd, hcs⟩ := LapOp_iter_contDiff_and_compactSupport J' v hv_cd hv_cs
      have hae := fourierInv_ae_eq_L2_3d (LapOp^[J'] v)
        (hcd.continuous.integrable_of_hasCompactSupport hcs)
        (hcd.continuous.memLp_of_hasCompactSupport hcs)
      have hmem : MemLp (𝓕⁻ (LapOp^[J'] v)) 2 volume :=
        (Lp.memLp (𝓕⁻ ((hcd.continuous.memLp_of_hasCompactSupport hcs).toLp (LapOp^[J'] v)) : Lp ℂ 2 volume)).ae_eq hae.symm
      have heq : (fun u : Space 3 => ‖𝓕⁻ (LapOp^[J'] v) u‖ ^ 2) =
          fun u => (1 + ‖u‖ ^ 2) ^ (2 * J') * ‖𝓕⁻ v u‖ ^ 2 := by
        ext u
        rw [fourierInv_LapOp_iter J' v hv_cd hv_cs u, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (pow_nonneg (by positivity) _), mul_pow, ← pow_mul, mul_comm J' 2]
      rw [← heq]; exact hmem.norm.integrable_sq
    have hpt : ∀ u ∈ S_tail, ‖𝓕⁻ v u‖ ^ 2 ≤ K ^ (-(8 * J' : ℤ)) * ((1 + ‖u‖ ^ 2) ^ (2 * J') * ‖𝓕⁻ v u‖ ^ 2) := by
      intro u hu
      have hK4 : K ^ (4 : ℕ) ≤ 1 + ‖u‖ ^ 2 := by
        have hsq : (K ^ 2) ^ 2 ≤ ‖u‖ ^ 2 := sq_le_sq' (by linarith [sq_nonneg K, norm_nonneg u]) hu
        calc K ^ (4 : ℕ) = (K ^ 2) ^ 2 := by ring
          _ ≤ ‖u‖ ^ 2 := hsq
          _ ≤ 1 + ‖u‖ ^ 2 := by linarith
      have hK8J : K ^ (8 * J') ≤ (1 + ‖u‖ ^ 2) ^ (2 * J') := by
        calc K ^ (8 * J') = (K ^ 4) ^ (2 * J') := by rw [← pow_mul]; congr 1; omega
          _ ≤ (1 + ‖u‖ ^ 2) ^ (2 * J') := pow_le_pow_left₀ (by positivity) hK4 _
      have hinv : (1 : ℝ) ≤ K ^ (-(8 * J' : ℤ)) * (1 + ‖u‖ ^ 2) ^ (2 * J') := by
        rw [zpow_neg, show (8 * (J' : ℤ)) = ((8 * J' : ℕ) : ℤ) by push_cast; rfl, zpow_natCast,
          ← div_eq_inv_mul, one_le_div (pow_pos hK_pos _)]
        exact hK8J
      calc ‖𝓕⁻ v u‖ ^ 2 = 1 * ‖𝓕⁻ v u‖ ^ 2 := (one_mul _).symm
        _ ≤ (K ^ (-(8 * J' : ℤ)) * (1 + ‖u‖ ^ 2) ^ (2 * J')) * ‖𝓕⁻ v u‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hinv (sq_nonneg _)
        _ = K ^ (-(8 * J' : ℤ)) * ((1 + ‖u‖ ^ 2) ^ (2 * J') * ‖𝓕⁻ v u‖ ^ 2) := by ring
    calc ∫ u in S_tail, ‖𝓕⁻ v u‖ ^ 2
        ≤ ∫ u in S_tail, K ^ (-(8 * J' : ℤ)) * ((1 + ‖u‖ ^ 2) ^ (2 * J') * ‖𝓕⁻ v u‖ ^ 2) :=
          setIntegral_mono_on hint_L2.integrableOn (hint_H.const_mul _).integrableOn hS_meas hpt
      _ = K ^ (-(8 * J' : ℤ)) * ∫ u in S_tail, (1 + ‖u‖ ^ 2) ^ (2 * J') * ‖𝓕⁻ v u‖ ^ 2 :=
          integral_const_mul _ _
      _ ≤ K ^ (-(8 * J' : ℤ)) * H_norm_sq J' v := by
          refine mul_le_mul_of_nonneg_left ?_ (zpow_nonneg hK_pos.le _)
          exact setIntegral_le_integral hint_H (Filter.Eventually.of_forall fun _ => by positivity)
  -- (6) Killed-direction uniform bound
  have hw_kill : Metric.closedBall β (2 * K ^ 2) ⊆ Ω → ∀ ξ : Space 3,
      ‖w ξ‖ ≤ C_kill_M * K ^ ((3 : ℤ) - (M : ℤ)) * Real.sqrt (∫ x : Space 3, ‖v x‖ ^ 2) +
        C_kill_tail * K ^ ((3 : ℤ) - 4 * (J' : ℤ)) * Real.sqrt (H_norm_sq J' v) := by
    intro hball ξ
    let S_in : Set (Space 3) := {u : Space 3 | ‖u‖ ≤ K ^ 2}
    let S_out : Set (Space 3) := {u : Space 3 | K ^ 2 < ‖u‖}
    have hSin_meas : MeasurableSet S_in := (isClosed_le continuous_norm continuous_const).measurableSet
    have hSout_meas : MeasurableSet S_out := (isOpen_lt continuous_const continuous_norm).measurableSet
    have hcompl : S_out = S_inᶜ := by ext u; simp [S_in, S_out]
    have hg1 : Integrable (fun u : Space 3 => ‖g u‖) volume := by
      have h0 := hg_mom 0; simpa using h0
    have hnorm_w : ‖w ξ‖ ≤ ∫ u : Space 3, ‖g u‖ := by
      dsimp [w, M_op]
      rw [← fourierTransform_eq_fourier_3d, fourierTransform]
      calc ‖∫ u : Space 3, g u * ePhase (-inner ℝ u ξ)‖
          ≤ ∫ u : Space 3, ‖g u * ePhase (-inner ℝ u ξ)‖ := norm_integral_le_integral_norm _
        _ = ∫ u : Space 3, ‖g u‖ := by
            refine integral_congr_ae (Filter.Eventually.of_forall fun u => by dsimp only; rw [norm_mul, ePhase_norm, mul_one])
    have hsplit : (∫ u : Space 3, ‖g u‖) = (∫ u in S_in, ‖g u‖) + ∫ u in S_out, ‖g u‖ := by
      rw [hcompl, integral_add_compl hSin_meas hg1]
    -- Part A: inner ball `‖u‖ ≤ K²`
    have hin_le : (∫ u in S_in, ‖g u‖) ≤
        C_kill_M * K ^ ((3 : ℤ) - (M : ℤ)) * Real.sqrt (∫ x : Space 3, ‖v x‖ ^ 2) := by
      have hball_in : ∀ u ∈ S_in, b (β + u) ≤ C_M * K ^ (-(M : ℤ)) := by
        intro u hu
        have hsub : Metric.closedBall (β + u) (K ^ 2) ⊆ Ω := by
          intro x hx
          apply hball
          rw [Metric.mem_closedBall, dist_eq_norm] at hx ⊢
          have htri : ‖x - β‖ ≤ ‖x - (β + u)‖ + ‖u‖ := by
            have := norm_add_le (x - (β + u)) u
            rw [show x - (β + u) + u = x - β by abel] at this
            exact this
          have hu' : ‖u‖ ≤ K ^ 2 := hu
          linarith
        have hRK : K ≤ K ^ 2 := by nlinarith
        have h1 := bOmega_le_tail_of_ball_subset hζ_nn hζ_int hζ_mass hζ_tail_M hK_pos hRK hΩ_meas hsub
        have hdiv : K ^ 2 / K = K := by field_simp [hK_pos.ne']
        rwa [hdiv] at h1
      have hvol_Sin : (volume S_in).toReal = K ^ (6 : ℕ) * V_ball := by
        have hball_eq : S_in = Metric.closedBall (0 : Space 3) (K ^ 2) := by
          ext u; simp [S_in, Metric.mem_closedBall, dist_zero_right]
        have hpre : ((fun u : Space 3 => (K ^ 2)⁻¹ • u) ⁻¹' Metric.closedBall (0 : Space 3) 1) =
            Metric.closedBall (0 : Space 3) (K ^ 2) := by
          ext u
          simp only [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right, norm_smul,
            Real.norm_eq_abs, abs_of_pos (inv_pos.2 (sq_pos_of_pos hK_pos))]
          rw [inv_mul_le_iff₀ (sq_pos_of_pos hK_pos), mul_one]
        have hvol_sc := Measure.addHaar_preimage_smul (μ := (volume : Measure (Space 3)))
          (inv_ne_zero (sq_pos_of_pos hK_pos).ne') (Metric.closedBall (0 : Space 3) 1)
        simp only [hpre, finrank_euclideanSpace_fin, inv_pow, abs_inv, inv_inv,
          abs_of_pos (pow_pos (sq_pos_of_pos hK_pos) 3), ← hball_eq] at hvol_sc
        rw [hvol_sc, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
        dsimp [V_ball]; ring
      have hint_L2 : Integrable (fun u : Space 3 => ‖𝓕⁻ v u‖ ^ 2) volume := by
        simp_rw [hw_S_eq]; exact (SchwartzMap.memLp w_S 2 (by norm_num) volume).norm.integrable_sq
      -- Cauchy-Schwarz on `S_in`: `∫_{S_in} ‖𝓕⁻ v u‖ ≤ √(vol S_in) * √(∫ ‖𝓕⁻ v u‖²)`
      have hcs_in : (∫ u in S_in, ‖𝓕⁻ v u‖) ≤ Real.sqrt ((volume S_in).toReal + 1) * Real.sqrt (∫ x : Space 3, ‖v x‖ ^ 2) := by
        set L := ∫ x : Space 3, ‖v x‖ ^ 2
        have hL_nn : 0 ≤ L := integral_nonneg fun _ => sq_nonneg _
        by_cases hL0 : L = 0
        · have hae0 : (fun u : Space 3 => ‖𝓕⁻ v u‖ ^ 2) =ᵐ[volume] 0 := by
            rw [← hv_L2_eq] at hL0
            exact (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hint_L2).1 hL0
          have hI0 : (∫ u in S_in, ‖𝓕⁻ v u‖) = 0 := by
            refine setIntegral_eq_zero_of_ae_eq_zero ?_
            filter_upwards [hae0] with u hu _
            exact sq_eq_zero_iff.1 hu
          rw [hI0]; positivity
        · have hL_pos : 0 < L := lt_of_le_of_ne hL_nn (Ne.symm hL0)
          set V := (volume S_in).toReal
          have hV_nn : 0 ≤ V := ENNReal.toReal_nonneg
          have hV1_pos : 0 < V + 1 := by linarith
          let s : ℝ := Real.sqrt (L / (V + 1))
          have hs_pos : 0 < s := Real.sqrt_pos.2 (div_pos hL_pos hV1_pos)
          have hSin_fin : volume S_in < ⊤ := by
            have hball_eq : S_in = Metric.closedBall (0 : Space 3) (K ^ 2) := by
              ext u; simp [S_in, Metric.mem_closedBall, dist_zero_right]
            rw [hball_eq]; exact measure_closedBall_lt_top
          have hpt : ∀ u ∈ S_in, ‖𝓕⁻ v u‖ ≤ (s / 2) * (1 : ℝ) + (2 * s)⁻¹ * ‖𝓕⁻ v u‖ ^ 2 := by
            intro u _
            have hsq : 0 ≤ (Real.sqrt s - (Real.sqrt s)⁻¹ * ‖𝓕⁻ v u‖) ^ 2 := sq_nonneg _
            have h1 : (Real.sqrt s - (Real.sqrt s)⁻¹ * ‖𝓕⁻ v u‖) ^ 2 =
                s - 2 * ‖𝓕⁻ v u‖ + s⁻¹ * ‖𝓕⁻ v u‖ ^ 2 := by
              have hs1 : Real.sqrt s ^ 2 = s := Real.sq_sqrt hs_pos.le
              have hs2 : Real.sqrt s * (Real.sqrt s)⁻¹ = 1 := mul_inv_cancel₀ (Real.sqrt_pos.2 hs_pos).ne'
              calc _ = Real.sqrt s ^ 2 - 2 * (Real.sqrt s * (Real.sqrt s)⁻¹) * ‖𝓕⁻ v u‖ +
                        (Real.sqrt s ^ 2)⁻¹ * ‖𝓕⁻ v u‖ ^ 2 := by rw [← inv_pow]; ring
                _ = s - 2 * ‖𝓕⁻ v u‖ + s⁻¹ * ‖𝓕⁻ v u‖ ^ 2 := by rw [hs1, hs2]; ring
            rw [h1] at hsq
            have h2s : (2 * s)⁻¹ = s⁻¹ / 2 := by field_simp [hs_pos.ne']
            rw [h2s]; linarith
          calc ∫ u in S_in, ‖𝓕⁻ v u‖
              ≤ ∫ u in S_in, ((s / 2) * (1 : ℝ) + (2 * s)⁻¹ * ‖𝓕⁻ v u‖ ^ 2) :=
                setIntegral_mono_on (by simp_rw [hw_S_eq]; exact (w_S.integrable (μ := volume)).norm.integrableOn)
                  ((integrableOn_const hSin_fin.ne).add (hint_L2.integrableOn.const_mul _)) hSin_meas hpt
            _ = (s / 2) * V + (2 * s)⁻¹ * ∫ u in S_in, ‖𝓕⁻ v u‖ ^ 2 := by
                rw [integral_add (integrableOn_const hSin_fin.ne) (hint_L2.integrableOn.const_mul _),
                  setIntegral_const, smul_eq_mul, mul_one, Measure.real, mul_comm V, integral_const_mul]
            _ ≤ (s / 2) * (V + 1) + (2 * s)⁻¹ * L := by
                refine add_le_add (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) ?_
                refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                rw [← hv_L2_eq]
                exact setIntegral_le_integral hint_L2 (Filter.Eventually.of_forall fun _ => sq_nonneg _)
            _ = Real.sqrt (V + 1) * Real.sqrt L := by
                dsimp [s]
                rw [Real.sqrt_div hL_nn]
                have h1 := Real.mul_self_sqrt hV1_pos.le
                have h2 := Real.mul_self_sqrt hL_nn
                field_simp [(Real.sqrt_pos.2 hV1_pos).ne', (Real.sqrt_pos.2 hL_pos).ne']
                nlinarith
      have hsqrt_V : Real.sqrt ((volume S_in).toReal + 1) ≤ K ^ (3 : ℕ) * Real.sqrt (V_ball + 1) := by
        rw [hvol_Sin]
        have h1 : K ^ (6 : ℕ) * V_ball + 1 ≤ K ^ (6 : ℕ) * (V_ball + 1) := by
          have hK6 : (1 : ℝ) ≤ K ^ (6 : ℕ) := one_le_pow₀ hK
          linarith
        calc Real.sqrt (K ^ (6 : ℕ) * V_ball + 1)
            ≤ Real.sqrt (K ^ (6 : ℕ) * (V_ball + 1)) := Real.sqrt_le_sqrt h1
          _ = Real.sqrt ((K ^ (3 : ℕ)) ^ 2 * (V_ball + 1)) := by congr 1; ring
          _ = K ^ (3 : ℕ) * Real.sqrt (V_ball + 1) := by
              rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (pow_nonneg hK_pos.le 3)]
      calc ∫ u in S_in, ‖g u‖
          ≤ ∫ u in S_in, (C_M * K ^ (-(M : ℤ))) * ‖𝓕⁻ v u‖ := by
            refine setIntegral_mono_on hg1.integrableOn
              (by simp_rw [hw_S_eq]; exact ((w_S.integrable (μ := volume)).norm.const_mul _).integrableOn)
              hSin_meas fun u hu => ?_
            dsimp [g]
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hb_Icc _).1]
            exact mul_le_mul_of_nonneg_right (hball_in u hu) (norm_nonneg _)
        _ = (C_M * K ^ (-(M : ℤ))) * ∫ u in S_in, ‖𝓕⁻ v u‖ := integral_const_mul _ _
        _ ≤ (C_M * K ^ (-(M : ℤ))) * (Real.sqrt ((volume S_in).toReal + 1) * Real.sqrt (∫ x : Space 3, ‖v x‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left hcs_in (by positivity)
        _ ≤ (C_M * K ^ (-(M : ℤ))) * ((K ^ (3 : ℕ) * Real.sqrt (V_ball + 1)) * Real.sqrt (∫ x : Space 3, ‖v x‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsqrt_V (Real.sqrt_nonneg _)) (by positivity)
        _ = C_kill_M * K ^ ((3 : ℤ) - (M : ℤ)) * Real.sqrt (∫ x : Space 3, ‖v x‖ ^ 2) := by
            dsimp [C_kill_M]
            have hKpow : K ^ (-(M : ℤ)) * K ^ (3 : ℕ) = K ^ ((3 : ℤ) - (M : ℤ)) := by
              rw [← zpow_natCast K 3, ← zpow_add₀ hK_pos.ne']; congr 1; ring
            calc C_M * K ^ (-(M : ℤ)) * (K ^ 3 * Real.sqrt (V_ball + 1) * Real.sqrt (∫ x : Space 3, ‖v x‖ ^ 2))
                = C_M * Real.sqrt (V_ball + 1) * (K ^ (-(M : ℤ)) * K ^ 3) * Real.sqrt (∫ x : Space 3, ‖v x‖ ^ 2) := by ring
              _ = C_M * Real.sqrt (V_ball + 1) * K ^ ((3 : ℤ) - (M : ℤ)) * Real.sqrt (∫ x : Space 3, ‖v x‖ ^ 2) := by
                  rw [hKpow]
    -- Part B: outer region `‖u‖ > K²`
    have hout_le : (∫ u in S_out, ‖g u‖) ≤
        C_kill_tail * K ^ ((3 : ℤ) - 4 * (J' : ℤ)) * Real.sqrt (H_norm_sq J' v) := by
      have hJ1 : 1 ≤ J' := by omega
      have hK2_ge1 : 1 ≤ K ^ 2 := by nlinarith
      let S_ge : Set (Space 3) := {u : Space 3 | K ^ 2 ≤ ‖u‖}
      have hSge_meas : MeasurableSet S_ge := (isClosed_le continuous_const continuous_norm).measurableSet
      have hTail_bd := hTail3d J' (K ^ 2) hJ1 hK2_ge1
      have hint_H : Integrable (fun u : Space 3 => (1 + ‖u‖ ^ 2) ^ (2 * J') * ‖𝓕⁻ v u‖ ^ 2) volume := by
        obtain ⟨hcd, hcs⟩ := LapOp_iter_contDiff_and_compactSupport J' v hv_cd hv_cs
        have hae := fourierInv_ae_eq_L2_3d (LapOp^[J'] v)
          (hcd.continuous.integrable_of_hasCompactSupport hcs)
          (hcd.continuous.memLp_of_hasCompactSupport hcs)
        have hmem : MemLp (𝓕⁻ (LapOp^[J'] v)) 2 volume :=
          (Lp.memLp (𝓕⁻ ((hcd.continuous.memLp_of_hasCompactSupport hcs).toLp (LapOp^[J'] v)) : Lp ℂ 2 volume)).ae_eq hae.symm
        have heq : (fun u : Space 3 => ‖𝓕⁻ (LapOp^[J'] v) u‖ ^ 2) =
            fun u => (1 + ‖u‖ ^ 2) ^ (2 * J') * ‖𝓕⁻ v u‖ ^ 2 := by
          ext u
          rw [fourierInv_LapOp_iter J' v hv_cd hv_cs u, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (pow_nonneg (by positivity) _), mul_pow, ← pow_mul, mul_comm J' 2]
        rw [← heq]; exact hmem.norm.integrable_sq
      have hint_wt_out : IntegrableOn (fun u : Space 3 => (1 + ‖u‖ ^ 2) ^ (-(2 * J' : ℤ))) S_ge volume := by
        refine integrable_inv_one_add_norm_sq_sq_3d.integrableOn.mono'
          ((continuous_const.add (continuous_norm.pow 2)).zpow₀ _ (fun u => Or.inl (by positivity : (1 + ‖u‖ ^ 2 : ℝ) ≠ 0))).aestronglyMeasurable.restrict
          (Filter.Eventually.of_forall fun u => ?_)
        rw [Real.norm_of_nonneg (zpow_nonneg (by positivity) _)]
        rw [zpow_neg, zpow_neg, show (2 * (J' : ℤ)) = ((2 * J' : ℕ) : ℤ) by push_cast; rfl,
          show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast, zpow_natCast]
        exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by linarith [sq_nonneg ‖u‖]) (by omega))
      set H := H_norm_sq J' v
      have hH_nn : 0 ≤ H := H_norm_sq_nonneg J' v
      have hsub : S_out ⊆ S_ge := fun u hu => show K ^ 2 ≤ ‖u‖ from le_of_lt hu
      have hstep0 : (∫ u in S_out, ‖g u‖) ≤ ∫ u in S_ge, ‖𝓕⁻ v u‖ := by
        calc ∫ u in S_out, ‖g u‖
            ≤ ∫ u in S_out, ‖𝓕⁻ v u‖ :=
              setIntegral_mono_on hg1.integrableOn
                (by simp_rw [hw_S_eq]; exact (w_S.integrable (μ := volume)).norm.integrableOn)
                hSout_meas fun u _ => by rw [hw_S_eq]; exact hg_norm_le u
          _ ≤ ∫ u in S_ge, ‖𝓕⁻ v u‖ :=
              setIntegral_mono_set (by simp_rw [hw_S_eq]; exact (w_S.integrable (μ := volume)).norm.integrableOn)
                (Filter.Eventually.of_forall fun _ => norm_nonneg _) (Filter.Eventually.of_forall hsub)
      refine hstep0.trans ?_
      by_cases hH0 : H = 0
      · have hae0 : (fun u : Space 3 => (1 + ‖u‖ ^ 2) ^ (2 * J') * ‖𝓕⁻ v u‖ ^ 2) =ᵐ[volume] 0 :=
          (integral_eq_zero_iff_of_nonneg (fun _ => by positivity) hint_H).1 hH0
        have hI0 : (∫ u in S_ge, ‖𝓕⁻ v u‖) = 0 := by
          refine setIntegral_eq_zero_of_ae_eq_zero ?_
          filter_upwards [hae0] with u hu _
          have hpos : (1 + ‖u‖ ^ 2) ^ (2 * J') ≠ 0 := by positivity
          rcases mul_eq_zero.1 hu with h1 | h2
          · exact absurd h1 hpos
          · exact sq_eq_zero_iff.1 h2
        rw [hI0]; positivity
      · have hH_pos : 0 < H := lt_of_le_of_ne hH_nn (Ne.symm hH0)
        let W : ℝ := C_t * (K ^ 2) ^ ((3 : ℤ) - 4 * (J' : ℤ))
        have hW_pos : 0 < W := mul_pos hC_t_pos (zpow_pos (sq_pos_of_pos hK_pos) _)
        let s : ℝ := Real.sqrt (H / W)
        have hs_pos : 0 < s := Real.sqrt_pos.2 (div_pos hH_pos hW_pos)
        have hpt : ∀ u ∈ S_ge,
            ‖𝓕⁻ v u‖ ≤ (s / 2) * (1 + ‖u‖ ^ 2) ^ (-(2 * J' : ℤ)) +
              (2 * s)⁻¹ * ((1 + ‖u‖ ^ 2) ^ (2 * J') * ‖𝓕⁻ v u‖ ^ 2) := by
          intro u _
          set x : ℝ := 1 + ‖u‖ ^ 2
          have hx_pos : 0 < x := by positivity
          set a : ℝ := x ^ (-(J' : ℤ))
          set b_t : ℝ := x ^ J' * ‖𝓕⁻ v u‖
          have hab : a * b_t = ‖𝓕⁻ v u‖ := by
            dsimp [a, b_t]; rw [zpow_neg, zpow_natCast, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hx_pos.ne'), one_mul]
          have ha2 : a ^ 2 = x ^ (-(2 * J' : ℤ)) := by
            dsimp [a]; rw [zpow_neg, zpow_neg, show (2 * (J' : ℤ)) = ((2 * J' : ℕ) : ℤ) by push_cast; rfl,
              zpow_natCast, zpow_natCast, inv_pow, ← pow_mul, mul_comm J' 2]
          have hb2 : b_t ^ 2 = x ^ (2 * J') * ‖𝓕⁻ v u‖ ^ 2 := by
            dsimp [b_t]; rw [mul_pow, ← pow_mul, mul_comm J' 2]
          rw [← hb2, ← ha2, ← hab]
          have hsq : 0 ≤ (Real.sqrt s * a - (Real.sqrt s)⁻¹ * b_t) ^ 2 := sq_nonneg _
          have h1 : (Real.sqrt s * a - (Real.sqrt s)⁻¹ * b_t) ^ 2 =
              s * a ^ 2 - 2 * (a * b_t) + s⁻¹ * b_t ^ 2 := by
            have hs1 : Real.sqrt s ^ 2 = s := Real.sq_sqrt hs_pos.le
            have hs2 : Real.sqrt s * (Real.sqrt s)⁻¹ = 1 := mul_inv_cancel₀ (Real.sqrt_pos.2 hs_pos).ne'
            calc _ = Real.sqrt s ^ 2 * a ^ 2 - 2 * (Real.sqrt s * (Real.sqrt s)⁻¹) * (a * b_t) +
                      (Real.sqrt s ^ 2)⁻¹ * b_t ^ 2 := by rw [← inv_pow]; ring
              _ = s * a ^ 2 - 2 * (a * b_t) + s⁻¹ * b_t ^ 2 := by rw [hs1, hs2]; ring
          rw [h1] at hsq
          have h2s : (2 * s)⁻¹ = s⁻¹ / 2 := by field_simp [hs_pos.ne']
          rw [h2s]; linarith
        have hint_rhs : IntegrableOn
            (fun u : Space 3 => (s / 2) * (1 + ‖u‖ ^ 2) ^ (-(2 * J' : ℤ)) +
              (2 * s)⁻¹ * ((1 + ‖u‖ ^ 2) ^ (2 * J') * ‖𝓕⁻ v u‖ ^ 2)) S_ge volume :=
          (hint_wt_out.const_mul (s / 2)).add (hint_H.integrableOn.const_mul (2 * s)⁻¹)
        calc ∫ u in S_ge, ‖𝓕⁻ v u‖
            ≤ ∫ u in S_ge, ((s / 2) * (1 + ‖u‖ ^ 2) ^ (-(2 * J' : ℤ)) +
                (2 * s)⁻¹ * ((1 + ‖u‖ ^ 2) ^ (2 * J') * ‖𝓕⁻ v u‖ ^ 2)) :=
              setIntegral_mono_on (by simp_rw [hw_S_eq]; exact (w_S.integrable (μ := volume)).norm.integrableOn)
                hint_rhs hSge_meas hpt
          _ = (s / 2) * (∫ u in S_ge, (1 + ‖u‖ ^ 2) ^ (-(2 * J' : ℤ))) +
              (2 * s)⁻¹ * (∫ u in S_ge, (1 + ‖u‖ ^ 2) ^ (2 * J') * ‖𝓕⁻ v u‖ ^ 2) := by
              rw [integral_add (hint_wt_out.const_mul _) (hint_H.integrableOn.const_mul _),
                integral_const_mul, integral_const_mul]
          _ ≤ (s / 2) * W + (2 * s)⁻¹ * H := by
              refine add_le_add (mul_le_mul_of_nonneg_left hTail_bd (by positivity)) ?_
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              exact setIntegral_le_integral hint_H (Filter.Eventually.of_forall fun _ => by positivity)
          _ = Real.sqrt W * Real.sqrt H := by
              dsimp [s]
              rw [Real.sqrt_div hH_nn]
              have h1 := Real.mul_self_sqrt hW_pos.le
              have h2 := Real.mul_self_sqrt hH_nn
              field_simp [(Real.sqrt_pos.2 hW_pos).ne', (Real.sqrt_pos.2 hH_pos).ne']
              nlinarith
          _ = C_kill_tail * K ^ ((3 : ℤ) - 4 * (J' : ℤ)) * Real.sqrt H := by
              dsimp [W, C_kill_tail]
              rw [Real.sqrt_mul hC_t_pos.le]
              have hsqrt_K : Real.sqrt ((K ^ 2) ^ ((3 : ℤ) - 4 * (J' : ℤ))) = K ^ ((3 : ℤ) - 4 * (J' : ℤ)) := by
                have h1 : (K ^ 2) ^ ((3 : ℤ) - 4 * (J' : ℤ)) = (K ^ ((3 : ℤ) - 4 * (J' : ℤ))) ^ 2 := by
                  rw [← zpow_natCast K 2, ← zpow_mul, ← zpow_natCast (K ^ _) 2, ← zpow_mul, mul_comm]
                rw [h1, Real.sqrt_sq (zpow_nonneg hK_pos.le _)]
              rw [hsqrt_K]
    calc ‖w ξ‖ ≤ ∫ u : Space 3, ‖g u‖ := hnorm_w
      _ = (∫ u in S_in, ‖g u‖) + ∫ u in S_out, ‖g u‖ := hsplit
      _ ≤ C_kill_M * K ^ ((3 : ℤ) - (M : ℤ)) * Real.sqrt (∫ x : Space 3, ‖v x‖ ^ 2) +
          C_kill_tail * K ^ ((3 : ℤ) - 4 * (J' : ℤ)) * Real.sqrt (H_norm_sq J' v) :=
          add_le_add hin_le hout_le
  exact ⟨hw_cd, hw_supp, hw_fi, hw_sob_contr, hw_err, hw_tail, hw_kill⟩

end

end ZeroLossLocalSmoothing.Proofs.Assembly3DProp63Op
