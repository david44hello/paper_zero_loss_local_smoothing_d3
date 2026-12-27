-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ZeroLossLocalSmoothing.Proofs.Wave2Interfaces
public import ZeroLossLocalSmoothing.Proofs.Exponents
public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Lemma 2.3 (`lem:single-scale`): Single-Scale `ℓ^{p_c} → L^{p_c}` Estimate

Proves `lem_2_3_single_scale`: for `d ≥ 3`, external input `(LS)`
(`CriticalAnnularLocalSmoothing d`) directly implies `SingleScaleProp d`.
-/

@[expose] public section

open Finset MeasureTheory Set Filter Topology SchwartzMap FourierTransform
open scoped ENNReal ContDiff RealInnerProductSpace

namespace ZeroLossLocalSmoothing.Proofs

noncomputable section

/-! ### 1. Basic Helpers: `ePhase`, `eNorm`, Fourier Conversions, and Exponent Bounds -/

private lemma ofReal_norm_eq_eNorm_ss {E : Type*} [SeminormedAddCommGroup E] (x : E) :
    ENNReal.ofReal ‖x‖ = ‖x‖ₑ := by
  rw [ENNReal.ofReal_eq_coe_nnreal (norm_nonneg x)]
  rfl

private lemma norm_ePhase_ss (t : ℝ) : ‖ePhase t‖ = 1 := by
  unfold ePhase
  have h : (2 * Real.pi * Complex.I * (t : ℂ)) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

private lemma ePhase_add_ss (a b : ℝ) : ePhase (a + b) = ePhase a * ePhase b := by
  simp only [ePhase, Complex.ofReal_add, mul_add, Complex.exp_add]

private lemma ePhase_neg_ss (t : ℝ) : star (ePhase t) = ePhase (-t) := by
  unfold ePhase
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]
  ring

private lemma fourier_space_eq_ss {d : ℕ} (f : Space d → ℂ) (ξ : Space d) :
    𝓕 f ξ = fourierTransform f ξ := by
  simp only [Real.fourier_eq, Circle.smul_def, smul_eq_mul, Real.fourierChar_apply, fourierTransform, ePhase]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [mul_comm]
  congr 2
  push_cast
  ring

private lemma fourierInv_space_eq_ss {d : ℕ} (g : Space d → ℂ) (x : Space d) :
    𝓕⁻ g x = invFourierTransform g x := by
  simp only [Real.fourierInv_eq, Circle.smul_def, smul_eq_mul, Real.fourierChar_apply, invFourierTransform, ePhase]
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  dsimp only
  rw [mul_comm]
  congr 2
  rw [real_inner_comm]
  push_cast
  ring

private lemma fourier_1d_eq_ss (f : ℝ → ℂ) (ρ : ℝ) :
    𝓕 f ρ = ∫ t : ℝ, f t * ePhase (-(t * ρ)) := by
  simp only [Real.fourier_eq, Circle.smul_def, smul_eq_mul, Real.fourierChar_apply, ePhase]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  dsimp only
  rw [mul_comm]
  congr 2
  simp only [RCLike.inner_apply, conj_trivial]
  push_cast
  ring

private lemma fourierInv_1d_eq_ss (g : ℝ → ℂ) (t : ℝ) :
    𝓕⁻ g t = ∫ ρ : ℝ, g ρ * ePhase (t * ρ) := by
  simp only [Real.fourierInv_eq, Circle.smul_def, smul_eq_mul, Real.fourierChar_apply, ePhase]
  refine integral_congr_ae (Eventually.of_forall fun ρ => ?_)
  dsimp only
  rw [mul_comm]
  congr 2
  simp only [RCLike.inner_apply, conj_trivial]
  push_cast
  ring

private lemma pCrit_gt_one {d : ℕ} (hd : 3 ≤ d) : 1 < pCrit d := by
  unfold pCrit
  have hdR : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  rw [one_lt_div (by linarith)]
  linarith

private lemma pCrit_lt_two {d : ℕ} (hd : 3 ≤ d) : pCrit d < 2 := by
  unfold pCrit
  have hdR : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  rw [div_lt_iff₀ (by linarith)]
  linarith

private lemma qCrit_gt_two {d : ℕ} (hd : 3 ≤ d) : 2 < qCrit d := by
  unfold qCrit
  have hdR : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  rw [lt_div_iff₀ (by linarith)]
  linarith

private lemma lLog_pos {v : ℝ} (hv : 0 ≤ v) : 1 < lLog v := by
  unfold lLog
  have : 0 < Real.log (2 + v) := Real.log_pos (by linarith)
  linarith

private lemma lLog_mono {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) : lLog u ≤ lLog v := by
  unfold lLog
  gcongr

private lemma lLog_mul_pow_le {L : ℝ} (hL : 1 ≤ L) (m : ℕ) :
    lLog ((2 : ℝ) ^ m * L) ≤ ((m : ℝ) + 1) * lLog L := by
  unfold lLog
  have hLpos : 0 < 2 + L := by linarith
  have h1 : 2 + (2 : ℝ) ^ m * L ≤ (2 : ℝ) ^ m * (2 + L) := by
    have h2m : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
    nlinarith
  have hlog : Real.log (2 + (2 : ℝ) ^ m * L) ≤ Real.log ((2 : ℝ) ^ m * (2 + L)) :=
    Real.log_le_log (by positivity) h1
  rw [Real.log_mul (by positivity) hLpos.ne', Real.log_pow] at hlog
  have hlog2 : Real.log 2 ≤ Real.log (2 + L) := Real.log_le_log (by norm_num) (by linarith)
  have hlogL_pos : 0 < Real.log (2 + L) := Real.log_pos (by linarith)
  nlinarith

private lemma nat_sq_le_four_pow (m : ℕ) : ((m : ℝ) + 1) ^ 2 ≤ (4 : ℝ) ^ m := by
  induction m with
  | zero => norm_num
  | succ k ih =>
    have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    calc (((k + 1 : ℕ) : ℝ) + 1) ^ 2 = ((k : ℝ) + 2) ^ 2 := by push_cast; ring
      _ ≤ 4 * ((k : ℝ) + 1) ^ 2 := by nlinarith
      _ ≤ 4 * (4 : ℝ) ^ k := by linarith
      _ = (4 : ℝ) ^ (k + 1) := by rw [pow_succ]; ring

/-! ### 2. Smooth Cutoff `χ₁`, `halfWaveAtom` as Schwartz Function, and Duality -/

private lemma smooth_chi1 {d : ℕ} (hd : 3 ≤ d)
    (χ : ℝ → ℂ)
    (hχ_smooth : ContDiff ℝ (∞ : WithTop ℕ∞) χ)
    (hχ_cs : HasCompactSupport χ)
    (hχ_supp : tsupport χ ⊆ Ioi (0 : ℝ)) :
    let χ₁ : Space d → ℂ := fun ξ =>
      if ‖ξ‖ = 0 then 0 else ((‖ξ‖ ^ (-sDecay d) : ℝ) : ℂ) * star (χ ‖ξ‖)
    ContDiff ℝ (∞ : WithTop ℕ∞) χ₁ ∧
    HasCompactSupport χ₁ ∧
    (0 : Space d) ∉ tsupport χ₁ := by
  intro χ₁
  have h0_notin : (0 : ℝ) ∉ tsupport χ := fun h => lt_irrefl 0 (hχ_supp h)
  have hopen0 : (tsupport χ)ᶜ ∈ nhds (0 : ℝ) :=
    (isClosed_tsupport χ).isOpen_compl.mem_nhds h0_notin
  have hpre0 : (fun ξ : Space d => ‖ξ‖) ⁻¹' (tsupport χ)ᶜ ∈ nhds (0 : Space d) := by
    have : ‖(0 : Space d)‖ = 0 := norm_zero
    rw [← this] at hopen0
    exact continuous_norm.continuousAt.preimage_mem_nhds hopen0
  have hEq0 : χ₁ =ᶠ[nhds (0 : Space d)] fun _ => (0 : ℂ) := by
    filter_upwards [hpre0] with ξ hξ
    simp only [χ₁]
    split_ifs with h0
    · rfl
    · have hχ0 : χ ‖ξ‖ = 0 := image_eq_zero_of_notMem_tsupport hξ
      simp [hχ0]
  refine ⟨?_, ?_, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro ξ₀
    by_cases hξ₀ : ξ₀ = 0
    · subst hξ₀
      exact contDiffAt_const.congr_of_eventuallyEq hEq0
    · have hnorm_ne : ‖ξ₀‖ ≠ 0 := norm_ne_zero_iff.mpr hξ₀
      have hopen : {ξ : Space d | ‖ξ‖ ≠ 0} ∈ nhds ξ₀ :=
        (isOpen_ne.preimage continuous_norm).mem_nhds hnorm_ne
      have hEq : χ₁ =ᶠ[nhds ξ₀] fun ξ => ((‖ξ‖ ^ (-sDecay d) : ℝ) : ℂ) * star (χ ‖ξ‖) := by
        filter_upwards [hopen] with ξ hξ
        simp only [χ₁]
        split_ifs with h0
        · exact absurd h0 hξ
        · rfl
      refine ContDiffAt.congr_of_eventuallyEq ?_ hEq
      have hnorm_cd : ContDiffAt ℝ (∞ : WithTop ℕ∞) (fun ξ : Space d => ‖ξ‖) ξ₀ :=
        contDiffAt_id.norm ℝ hξ₀
      have hrpow : ContDiffAt ℝ (∞ : WithTop ℕ∞) (fun ξ : Space d => ‖ξ‖ ^ (-sDecay d)) ξ₀ :=
        (Real.contDiffAt_rpow_const_of_ne (x := ‖ξ₀‖) (p := -sDecay d) hnorm_ne).comp ξ₀ hnorm_cd
      have hchi : ContDiffAt ℝ (∞ : WithTop ℕ∞) (fun ξ : Space d => χ ‖ξ‖) ξ₀ :=
        hχ_smooth.contDiffAt.comp ξ₀ hnorm_cd
      have hstar : ContDiffAt ℝ (∞ : WithTop ℕ∞) (fun ξ : Space d => star (χ ‖ξ‖)) ξ₀ :=
        Complex.conjCLE.contDiff.contDiffAt.comp ξ₀ hchi
      exact (Complex.ofRealCLM.contDiff.contDiffAt.comp ξ₀ hrpow).mul hstar
  · obtain ⟨B, _, hB⟩ := (hχ_cs.isBounded.subset subset_rfl).exists_pos_norm_le
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Space d) B) ?_
    intro ξ hξ
    have hχne : χ ‖ξ‖ ≠ 0 := by
      intro h0
      apply hξ
      simp only [χ₁]
      split_ifs <;> simp [h0]
    have hle : ‖‖ξ‖‖ ≤ B := hB ‖ξ‖ (subset_tsupport χ hχne)
    simpa [Metric.mem_closedBall, dist_eq_norm, Real.norm_of_nonneg (norm_nonneg ξ)] using hle
  · exact notMem_tsupport_iff_eventuallyEq.mpr hEq0

private lemma smooth_fP_hat {d : ℕ} (hd : 3 ≤ d)
    (χ : ℝ → ℂ)
    (hχ_smooth : ContDiff ℝ (∞ : WithTop ℕ∞) χ)
    (hχ_cs : HasCompactSupport χ)
    (hχ_supp : tsupport χ ⊆ Ioi (0 : ℝ))
    (P : Param d) (hP : 0 < P.2) :
    let fhat : Space d → ℂ := fun ξ =>
      if ‖ξ‖ = 0 then 0
      else ((P.2 / ‖ξ‖) ^ sDecay d : ℝ) •
        (χ ‖ξ‖ * ePhase (-(‖ξ‖ * P.2 + inner ℝ P.1 ξ)))
    ContDiff ℝ (∞ : WithTop ℕ∞) fhat ∧ HasCompactSupport fhat := by
  intro fhat
  have h0_notin : (0 : ℝ) ∉ tsupport χ := fun h => lt_irrefl 0 (hχ_supp h)
  have hopen0 : (tsupport χ)ᶜ ∈ nhds (0 : ℝ) :=
    (isClosed_tsupport χ).isOpen_compl.mem_nhds h0_notin
  have hpre0 : (fun ξ : Space d => ‖ξ‖) ⁻¹' (tsupport χ)ᶜ ∈ nhds (0 : Space d) := by
    have : ‖(0 : Space d)‖ = 0 := norm_zero
    rw [← this] at hopen0
    exact continuous_norm.continuousAt.preimage_mem_nhds hopen0
  constructor
  · rw [contDiff_iff_contDiffAt]
    intro ξ₀
    by_cases hξ₀ : ξ₀ = 0
    · subst hξ₀
      refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [hpre0] with ξ hξ
      simp only [fhat]
      split_ifs with h0
      · rfl
      · have hχ0 : χ ‖ξ‖ = 0 := image_eq_zero_of_notMem_tsupport hξ
        simp [hχ0]
    · have hnorm_ne : ‖ξ₀‖ ≠ 0 := norm_ne_zero_iff.mpr hξ₀
      have hopen : {ξ : Space d | ‖ξ‖ ≠ 0} ∈ nhds ξ₀ :=
        (isOpen_ne.preimage continuous_norm).mem_nhds hnorm_ne
      have hEq : fhat =ᶠ[nhds ξ₀] fun ξ =>
          (((P.2 / ‖ξ‖) ^ sDecay d : ℝ) : ℂ) *
            (χ ‖ξ‖ * ePhase (-(‖ξ‖ * P.2 + inner ℝ P.1 ξ))) := by
        filter_upwards [hopen] with ξ hξ
        simp only [fhat, Complex.real_smul]
        split_ifs with h0
        · exact absurd h0 hξ
        · rfl
      refine ContDiffAt.congr_of_eventuallyEq ?_ hEq
      have hnorm_cd : ContDiffAt ℝ (∞ : WithTop ℕ∞) (fun ξ : Space d => ‖ξ‖) ξ₀ :=
        contDiffAt_id.norm ℝ hξ₀
      have hdiv_ne : P.2 / ‖ξ₀‖ ≠ 0 := div_ne_zero hP.ne' hnorm_ne
      have hdiv_cd : ContDiffAt ℝ (∞ : WithTop ℕ∞) (fun ξ : Space d => P.2 / ‖ξ‖) ξ₀ :=
        contDiffAt_const.div hnorm_cd hnorm_ne
      have hrpow : ContDiffAt ℝ (∞ : WithTop ℕ∞) (fun ξ : Space d => (P.2 / ‖ξ‖) ^ sDecay d) ξ₀ := by
        change ContDiffAt ℝ (∞ : WithTop ℕ∞) ((fun t : ℝ => t ^ sDecay d) ∘ fun ξ : Space d => P.2 / ‖ξ‖) ξ₀
        exact (Real.contDiffAt_rpow_const_of_ne (x := P.2 / ‖ξ₀‖) (p := sDecay d) hdiv_ne).comp ξ₀ hdiv_cd
      have hchi : ContDiffAt ℝ (∞ : WithTop ℕ∞) (fun ξ : Space d => χ ‖ξ‖) ξ₀ :=
        hχ_smooth.contDiffAt.comp ξ₀ hnorm_cd
      have hinner : ContDiffAt ℝ (∞ : WithTop ℕ∞) (fun ξ : Space d => inner ℝ P.1 ξ) ξ₀ :=
        (innerSL ℝ P.1).contDiff.contDiffAt
      have hphase_arg : ContDiffAt ℝ (∞ : WithTop ℕ∞)
          (fun ξ : Space d => -(‖ξ‖ * P.2 + inner ℝ P.1 ξ)) ξ₀ :=
        ((hnorm_cd.mul contDiffAt_const).add hinner).neg
      have hphase : ContDiffAt ℝ (∞ : WithTop ℕ∞)
          (fun ξ : Space d => ePhase (-(‖ξ‖ * P.2 + inner ℝ P.1 ξ))) ξ₀ := by
        unfold ePhase
        exact (Complex.contDiff_exp.contDiffAt.comp _
          (contDiffAt_const.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp ξ₀ hphase_arg)))
      exact (Complex.ofRealCLM.contDiff.contDiffAt.comp ξ₀ hrpow).mul (hchi.mul hphase)
  · obtain ⟨B, _, hB⟩ := (hχ_cs.isBounded.subset subset_rfl).exists_pos_norm_le
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Space d) B) ?_
    intro ξ hξ
    have hχne : χ ‖ξ‖ ≠ 0 := by
      intro h0
      apply hξ
      simp only [fhat]
      split_ifs <;> simp [h0]
    have hle : ‖‖ξ‖‖ ≤ B := hB ‖ξ‖ (subset_tsupport χ hχne)
    simpa [Metric.mem_closedBall, dist_eq_norm, Real.norm_of_nonneg (norm_nonneg ξ)] using hle

private def dualityBump (d : ℕ) : ContDiffBump (0 : Space d) :=
  ⟨1, 2, by norm_num, by norm_num⟩

private def dualityRegSchwartz {d : ℕ} (F : 𝓢(Space d, ℂ)) (n : ℕ) : 𝓢(Space d, ℂ) :=
  let bump : ContDiffBump (0 : Space d) := dualityBump d
  let ε : ℝ := ((n : ℝ) + 1)⁻¹
  let R : ℝ := (n : ℝ) + 1
  let fn : Space d → ℂ := fun x =>
    ((((F x).re ^ 2 + (F x).im ^ 2 + ε ^ 2) ^ ((pCrit d - 2) / 2) * bump (R⁻¹ • x) : ℝ) : ℂ) * F x
  have hfn_cd : ContDiff ℝ (∞ : WithTop ℕ∞) fn := by
    have hre : ContDiff ℝ (∞ : WithTop ℕ∞) (fun x : Space d => (F x).re) :=
      Complex.reCLM.contDiff.comp (F.smooth ⊤)
    have him : ContDiff ℝ (∞ : WithTop ℕ∞) (fun x : Space d => (F x).im) :=
      Complex.imCLM.contDiff.comp (F.smooth ⊤)
    have hbase : ContDiff ℝ (∞ : WithTop ℕ∞) (fun x : Space d => (F x).re ^ 2 + (F x).im ^ 2 + ε ^ 2) :=
      ((hre.pow 2).add (him.pow 2)).add contDiff_const
    have hne : ∀ x : Space d, (F x).re ^ 2 + (F x).im ^ 2 + ε ^ 2 ≠ 0 := fun x => by
      have hε : 0 < ε := by positivity
      positivity
    have hrpow : ContDiff ℝ (∞ : WithTop ℕ∞)
        (fun x : Space d => ((F x).re ^ 2 + (F x).im ^ 2 + ε ^ 2) ^ ((pCrit d - 2) / 2)) :=
      hbase.rpow_const_of_ne hne
    have hbmp : ContDiff ℝ (∞ : WithTop ℕ∞) (fun x : Space d => bump (R⁻¹ • x)) :=
      bump.contDiff.comp (contDiff_id.const_smul R⁻¹)
    exact (Complex.ofRealCLM.contDiff.comp (hrpow.mul hbmp)).mul (F.smooth ⊤)
  have hfn_cs : HasCompactSupport fn := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Space d) (2 * R)) ?_
    intro x hx
    have hne : bump (R⁻¹ • x) ≠ 0 := by
      intro h0
      apply hx
      simp [fn, h0]
    have hmem : R⁻¹ • x ∈ Metric.ball (0 : Space d) 2 := by
      have hsub : Function.support bump ⊆ Metric.ball (0 : Space d) 2 := by
        rw [bump.support_eq]; exact subset_of_eq (by rfl)
      exact hsub hne
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity)] at hmem
    rw [Metric.mem_closedBall, dist_zero_right]
    have hRpos : 0 < R := by positivity
    have := (inv_mul_lt_iff₀ hRpos).mp hmem
    linarith
  hfn_cs.toSchwartzMap hfn_cd

private lemma dualityRegSchwartz_apply {d : ℕ} (F : 𝓢(Space d, ℂ)) (n : ℕ) (x : Space d) :
    dualityRegSchwartz F n x =
      ((((F x).re ^ 2 + (F x).im ^ 2 + (((n : ℝ) + 1)⁻¹) ^ 2) ^ ((pCrit d - 2) / 2) *
        dualityBump d ((((n : ℝ) + 1) : ℝ)⁻¹ • x) : ℝ) : ℂ) * F x := rfl

private def dualityHSeq {d : ℕ} (F : 𝓢(Space d, ℂ)) (n : ℕ) (x : Space d) : ℝ :=
  (‖F x‖ ^ 2 + (((n : ℝ) + 1)⁻¹) ^ 2) ^ ((pCrit d - 2) / 2) *
    dualityBump d ((((n : ℝ) + 1) : ℝ)⁻¹ • x) * ‖F x‖ ^ 2

private lemma measurable_ofReal_dualityHSeq {d : ℕ} (F : 𝓢(Space d, ℂ)) (n : ℕ) :
    Measurable (fun x : Space d => ENNReal.ofReal (dualityHSeq F n x)) := by
  have hc : Continuous (fun x : Space d => dualityHSeq F n x) := by
    unfold dualityHSeq
    have h1 : Continuous (fun x : Space d => ‖F x‖ ^ 2) := F.continuous.norm.pow 2
    have h2 : Continuous (fun x : Space d => (‖F x‖ ^ 2 + (((n : ℝ) + 1)⁻¹) ^ 2) ^ ((pCrit d - 2) / 2)) :=
      (h1.add continuous_const).rpow_const fun x =>
        Or.inl (add_pos_of_nonneg_of_pos (sq_nonneg ‖F x‖) (by positivity)).ne'
    have h3 : Continuous (fun x : Space d => dualityBump d ((((n : ℝ) + 1) : ℝ)⁻¹ • x)) :=
      (dualityBump d).continuous.comp (continuous_const_smul ((((n : ℝ) + 1) : ℝ)⁻¹))
    exact (h2.mul h3).mul h1
  exact (ENNReal.continuous_ofReal.comp hc).measurable

private lemma schwartz_Lpc_duality_step {d : ℕ} (hd : 3 ≤ d)
    (F : 𝓢(Space d, ℂ)) {K : ℝ} (_hK : 0 ≤ K)
    (hdual : ∀ g : 𝓢(Space d, ℂ),
      ENNReal.ofReal ‖∫ x : Space d, g x * star (F x)‖ ≤
        ENNReal.ofReal K * eLpNorm (fun x => g x) (ENNReal.ofReal (qCrit d)) volume)
    (n : ℕ) :
    ∫⁻ x : Space d, ENNReal.ofReal (dualityHSeq F n x) ≤
      ENNReal.ofReal K * (∫⁻ x : Space d, ‖F x‖ₑ ^ pCrit d) ^ (1 / qCrit d) := by
  have hp1 : 1 < pCrit d := pCrit_gt_one hd
  have hp2 : pCrit d < 2 := pCrit_lt_two hd
  have hp0 : 0 < pCrit d := by linarith
  have hq2 : 2 < qCrit d := qCrit_gt_two hd
  have hq0 : 0 < qCrit d := by linarith
  have hconj : 1 / pCrit d + 1 / qCrit d = 1 := pc_qc_conjugate hd
  have hpq_rel : (pCrit d - 1) * qCrit d = pCrit d := by
    have h1 : 1 / qCrit d = 1 - 1 / pCrit d := by linarith
    have hpne : pCrit d ≠ 0 := hp0.ne'
    have hqne : qCrit d ≠ 0 := hq0.ne'
    field_simp at h1 ⊢
    nlinarith
  have hq_ne0 : ENNReal.ofReal (qCrit d) ≠ 0 := (ENNReal.ofReal_pos.mpr hq0).ne'
  have hq_netop : ENNReal.ofReal (qCrit d) ≠ ⊤ := ENNReal.ofReal_ne_top
  obtain ⟨CF, hCF⟩ := F.decay' 0 0
  have hF_bdd : ∀ x : Space d, ‖F x‖ ≤ max CF 0 := fun x => by
    have := hCF x
    simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at this
    change ‖F x‖ ≤ CF at this
    exact this.trans (le_max_left _ _)
  let bump : ContDiffBump (0 : Space d) := dualityBump d
  let gn : 𝓢(Space d, ℂ) := dualityRegSchwartz F n
  let hn : Space d → ℝ := fun x =>
    (‖F x‖ ^ 2 + (((n : ℝ) + 1)⁻¹) ^ 2) ^ ((pCrit d - 2) / 2) *
      bump ((((n : ℝ) + 1) : ℝ)⁻¹ • x) * ‖F x‖ ^ 2
  have hnormSq : ∀ z : ℂ, z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := fun z => by
    rw [sq, sq, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq]
  have hg_bound : eLpNorm (fun x => gn x) (ENNReal.ofReal (qCrit d)) volume ≤
      (∫⁻ x : Space d, ‖F x‖ₑ ^ pCrit d) ^ (1 / qCrit d) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq_ne0 hq_netop gn.continuous.aestronglyMeasurable,
        ENNReal.toReal_ofReal hq0.le]
    refine ENNReal.rpow_le_rpow (lintegral_mono fun x => ?_) (by positivity)
    rw [← ofReal_norm_eq_eNorm_ss, ← ofReal_norm_eq_eNorm_ss,
        ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq0.le,
        ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]
    refine ENNReal.ofReal_le_ofReal ?_
    have hgn_norm : ‖gn x‖ ≤ ‖F x‖ ^ (pCrit d - 1) := by
      dsimp only [gn]
      rw [dualityRegSchwartz_apply]
      change ‖((((F x).re ^ 2 + (F x).im ^ 2 + (((n : ℝ) + 1)⁻¹) ^ 2) ^ ((pCrit d - 2) / 2) *
          bump ((((n : ℝ) + 1) : ℝ)⁻¹ • x) : ℝ) : ℂ) * F x‖ ≤ ‖F x‖ ^ (pCrit d - 1)
      rw [hnormSq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (by positivity) bump.nonneg)]
      by_cases hFx : ‖F x‖ = 0
      · rw [hFx, mul_zero, Real.zero_rpow (by linarith)]
      · have hFpos : 0 < ‖F x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hFx)
        have h1 : (‖F x‖ ^ 2 + (((n : ℝ) + 1)⁻¹) ^ 2) ^ ((pCrit d - 2) / 2) ≤
            (‖F x‖ ^ 2) ^ ((pCrit d - 2) / 2) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith [sq_nonneg (((n : ℝ) + 1)⁻¹)]) (by linarith)
        have h2 : (‖F x‖ ^ 2) ^ ((pCrit d - 2) / 2) = ‖F x‖ ^ (pCrit d - 2) := by
          rw [← Real.rpow_natCast ‖F x‖ 2, ← Real.rpow_mul hFpos.le]
          congr 1; push_cast; ring
        have h3 : bump ((((n : ℝ) + 1) : ℝ)⁻¹ • x) ≤ 1 := bump.le_one
        rw [h2] at h1
        have h13 : (‖F x‖ ^ 2 + (((n : ℝ) + 1)⁻¹) ^ 2) ^ ((pCrit d - 2) / 2) *
            bump ((((n : ℝ) + 1) : ℝ)⁻¹ • x) ≤ ‖F x‖ ^ (pCrit d - 2) * 1 :=
          mul_le_mul h1 h3 bump.nonneg (Real.rpow_nonneg hFpos.le _)
        calc (‖F x‖ ^ 2 + (((n : ℝ) + 1)⁻¹) ^ 2) ^ ((pCrit d - 2) / 2) *
                bump ((((n : ℝ) + 1) : ℝ)⁻¹ • x) * ‖F x‖
            ≤ (‖F x‖ ^ (pCrit d - 2) * 1) * ‖F x‖ := mul_le_mul_of_nonneg_right h13 hFpos.le
          _ = ‖F x‖ ^ (pCrit d - 1) := by
              rw [mul_one, ← Real.rpow_add_one hFpos.ne']
              congr 1; ring
    calc ‖gn x‖ ^ qCrit d
        ≤ (‖F x‖ ^ (pCrit d - 1)) ^ qCrit d := Real.rpow_le_rpow (norm_nonneg _) hgn_norm hq0.le
      _ = ‖F x‖ ^ pCrit d := by
          rw [← Real.rpow_mul (norm_nonneg _), hpq_rel]
  have hpair_eq : ∀ x : Space d, gn x * star (F x) = ((hn x : ℝ) : ℂ) := by
    intro x
    dsimp only [gn]
    rw [dualityRegSchwartz_apply]
    change ((((F x).re ^ 2 + (F x).im ^ 2 + (((n : ℝ) + 1)⁻¹) ^ 2) ^ ((pCrit d - 2) / 2) *
        bump ((((n : ℝ) + 1) : ℝ)⁻¹ • x) : ℝ) : ℂ) * F x * star (F x) = ((hn x : ℝ) : ℂ)
    rw [hnormSq, mul_assoc, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp only [hn, Complex.ofReal_mul]
  have hpair_int : ∫ x : Space d, gn x * star (F x) = ((∫ x : Space d, hn x : ℝ) : ℂ) := by
    simp_rw [hpair_eq]
    exact integral_ofReal
  have hh_nn : ∀ x, 0 ≤ hn x := fun x =>
    mul_nonneg (mul_nonneg (by positivity) bump.nonneg) (sq_nonneg _)
  have hh_int : Integrable hn volume := by
    have hprod : Integrable (fun x : Space d => gn x * star (F x)) volume :=
      (gn.integrable (μ := volume)).norm.mul_const (max CF 0) |>.mono'
        (gn.continuous.mul (continuous_star.comp F.continuous)).aestronglyMeasurable
        (Eventually.of_forall fun x => by
          rw [norm_mul, norm_star]
          exact mul_le_mul_of_nonneg_left (hF_bdd x) (norm_nonneg _))
    have hre : (fun x => (gn x * star (F x)).re) = hn := by
      ext x; rw [hpair_eq]; simp
    rw [← hre]
    exact hprod.re
  have hlint : ∫⁻ x : Space d, ENNReal.ofReal (hn x) =
      ENNReal.ofReal ‖∫ x : Space d, gn x * star (F x)‖ := by
    rw [hpair_int, Complex.norm_real, Real.norm_of_nonneg (integral_nonneg hh_nn)]
    exact (ofReal_integral_eq_lintegral_ofReal hh_int (Eventually.of_forall hh_nn)).symm
  change ∫⁻ x : Space d, ENNReal.ofReal (hn x) ≤ _
  rw [hlint]
  exact (hdual gn).trans (mul_le_mul' le_rfl hg_bound)

private lemma schwartz_Lpc_duality_liminf {d : ℕ} (hd : 3 ≤ d)
    (F : 𝓢(Space d, ℂ)) (x : Space d) :
    ‖F x‖ₑ ^ pCrit d ≤ liminf (fun n => ENNReal.ofReal (dualityHSeq F n x)) atTop := by
  have hp1 : 1 < pCrit d := pCrit_gt_one hd
  have hp0 : 0 < pCrit d := by linarith
  have htend : Tendsto (fun n : ℕ => ENNReal.ofReal (dualityHSeq F n x)) atTop (nhds (‖F x‖ₑ ^ pCrit d)) := by
    rw [← ofReal_norm_eq_eNorm_ss, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]
    refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
    by_cases hFx : ‖F x‖ = 0
    · have h0 : ∀ n, dualityHSeq F n x = 0 := fun n => by simp [dualityHSeq, hFx]
      simp_rw [h0]
      rw [hFx, Real.zero_rpow hp0.ne']
      exact tendsto_const_nhds
    · have hFpos : 0 < ‖F x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hFx)
      have hε_tend : Tendsto (fun n : ℕ => (((n : ℝ) + 1)⁻¹) ^ 2) atTop (nhds 0) := by
        have h1 : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (nhds 0) :=
          tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa using h1.pow 2
      have hbase_tend : Tendsto (fun n : ℕ => (‖F x‖ ^ 2 + (((n : ℝ) + 1)⁻¹) ^ 2) ^ ((pCrit d - 2) / 2))
          atTop (nhds ((‖F x‖ ^ 2) ^ ((pCrit d - 2) / 2))) := by
        have hadd : Tendsto (fun n : ℕ => ‖F x‖ ^ 2 + (((n : ℝ) + 1)⁻¹) ^ 2) atTop (nhds (‖F x‖ ^ 2)) := by
          simpa using tendsto_const_nhds.add hε_tend
        exact (Real.continuousAt_rpow_const _ _ (Or.inl (by positivity))).tendsto.comp hadd
      have hbmp_ev : ∀ᶠ n : ℕ in atTop, dualityBump d ((((n : ℝ) + 1) : ℝ)⁻¹ • x) = 1 := by
        filter_upwards [Filter.eventually_ge_atTop (Nat.ceil ‖x‖)] with n hn
        refine (dualityBump d).one_of_mem_closedBall ?_
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity)]
        change (((n : ℝ) + 1) : ℝ)⁻¹ * ‖x‖ ≤ 1
        have h1 : ‖x‖ ≤ (n : ℝ) + 1 := by
          have : ‖x‖ ≤ (Nat.ceil ‖x‖ : ℝ) := Nat.le_ceil _
          have : (Nat.ceil ‖x‖ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          linarith
        exact (inv_mul_le_iff₀ (by positivity)).mpr (by linarith)
      have hbmp_tend : Tendsto (fun n : ℕ => dualityBump d ((((n : ℝ) + 1) : ℝ)⁻¹ • x)) atTop (nhds 1) :=
        tendsto_const_nhds.congr' (hbmp_ev.mono fun _ h => h.symm)
      have hprod := (hbase_tend.mul hbmp_tend).mul tendsto_const_nhds (b := ‖F x‖ ^ 2)
      have hlim_eq : (‖F x‖ ^ 2) ^ ((pCrit d - 2) / 2) * 1 * ‖F x‖ ^ 2 = ‖F x‖ ^ pCrit d := by
        rw [mul_one, ← Real.rpow_natCast ‖F x‖ 2, ← Real.rpow_mul hFpos.le,
            ← Real.rpow_add hFpos]
        congr 1; push_cast; ring
      rw [hlim_eq] at hprod
      exact hprod
  exact htend.liminf_eq.symm.le

set_option maxHeartbeats 800000 in
/-- Elementary `L^{p_c} - L^{q_c}` duality for Schwartz functions `F : 𝓢(Space d, ℂ)`
(`1 < p_c < 2 < q_c`), using smooth regularizations `(‖F x‖^2 + ε^2)^{(p_c - 2)/2} b(x/R) F x`. -/
private lemma schwartz_Lpc_duality {d : ℕ} (hd : 3 ≤ d)
    (F : 𝓢(Space d, ℂ)) {K : ℝ} (hK : 0 ≤ K)
    (hdual : ∀ g : 𝓢(Space d, ℂ),
      ENNReal.ofReal ‖∫ x : Space d, g x * star (F x)‖ ≤
        ENNReal.ofReal K * eLpNorm (fun x => g x) (ENNReal.ofReal (qCrit d)) volume) :
    eLpNorm (fun x => F x) (ENNReal.ofReal (pCrit d)) volume ≤ ENNReal.ofReal K := by
  have hp1 : 1 < pCrit d := pCrit_gt_one hd
  have hp0 : 0 < pCrit d := by linarith
  have hq2 : 2 < qCrit d := qCrit_gt_two hd
  have hq0 : 0 < qCrit d := by linarith
  have hconj : 1 / pCrit d + 1 / qCrit d = 1 := pc_qc_conjugate hd
  have hp_ne0 : ENNReal.ofReal (pCrit d) ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  have hp_netop : ENNReal.ofReal (pCrit d) ≠ ⊤ := ENNReal.ofReal_ne_top
  obtain ⟨CF, hCF⟩ := F.decay' 0 0
  have hF_bdd : ∀ x : Space d, ‖F x‖ ≤ max CF 0 := fun x => by
    have := hCF x
    simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at this
    change ‖F x‖ ≤ CF at this
    exact this.trans (le_max_left _ _)
  let I : ℝ≥0∞ := ∫⁻ x : Space d, ‖F x‖ₑ ^ pCrit d
  have hI_lt_top : I < ⊤ := by
    have hL1 : ∫⁻ x : Space d, ‖F x‖ₑ < ⊤ := (F.integrable (μ := volume)).2
    have hle : I ≤ ENNReal.ofReal ((max CF 0) ^ (pCrit d - 1)) * ∫⁻ x : Space d, ‖F x‖ₑ := by
      rw [← lintegral_const_mul _ F.continuous.eNorm.measurable]
      refine lintegral_mono fun x => ?_
      rw [← ofReal_norm_eq_eNorm_ss, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le,
          ← ENNReal.ofReal_mul (Real.rpow_nonneg (le_max_right _ _) _)]
      refine ENNReal.ofReal_le_ofReal ?_
      by_cases hFx : ‖F x‖ = 0
      · rw [hFx, Real.zero_rpow hp0.ne', mul_zero]
      · have hFpos : 0 < ‖F x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hFx)
        have h1 : ‖F x‖ ^ pCrit d = ‖F x‖ ^ (pCrit d - 1) * ‖F x‖ := by
          rw [← Real.rpow_add_one hFpos.ne']; congr 1; ring
        rw [h1]
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow (norm_nonneg _) (hF_bdd x) (by linarith)) hFpos.le
    exact hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hL1)
  have hstep_n : ∀ n : ℕ, ∫⁻ x : Space d, ENNReal.ofReal (dualityHSeq F n x) ≤
      ENNReal.ofReal K * I ^ (1 / qCrit d) :=
    fun n => schwartz_Lpc_duality_step hd F hK hdual n
  have hfatou : ∫⁻ x : Space d, liminf (fun n => ENNReal.ofReal (dualityHSeq F n x)) atTop ≤
      liminf (fun n => ∫⁻ x : Space d, ENNReal.ofReal (dualityHSeq F n x)) atTop :=
    lintegral_liminf_le (measurable_ofReal_dualityHSeq F)
  have hI_le : I ≤ ENNReal.ofReal K * I ^ (1 / qCrit d) := by
    calc I = ∫⁻ x : Space d, ‖F x‖ₑ ^ pCrit d := rfl
      _ ≤ ∫⁻ x : Space d, liminf (fun n => ENNReal.ofReal (dualityHSeq F n x)) atTop :=
          lintegral_mono (schwartz_Lpc_duality_liminf hd F)
      _ ≤ liminf (fun n => ∫⁻ x : Space d, ENNReal.ofReal (dualityHSeq F n x)) atTop := hfatou
      _ ≤ ENNReal.ofReal K * I ^ (1 / qCrit d) :=
          liminf_le_of_frequently_le' (Eventually.of_forall hstep_n).frequently
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 hp_netop F.continuous.aestronglyMeasurable,
      ENNReal.toReal_ofReal hp0.le]
  change I ^ (1 / pCrit d) ≤ ENNReal.ofReal K
  rcases eq_or_ne I 0 with hI0 | hIne0
  · rw [hI0, ENNReal.zero_rpow_of_pos (by positivity)]
    exact zero_le
  · have hIq_ne0 : I ^ (1 / qCrit d) ≠ 0 := by
      intro h0
      exact hIne0 ((ENNReal.rpow_eq_zero_iff.mp h0).resolve_right
        (fun h => not_lt.mpr (div_nonneg zero_le_one hq0.le) h.2)).1
    have hIq_netop : I ^ (1 / qCrit d) ≠ ⊤ :=
      (ENNReal.rpow_lt_top_of_nonneg (by positivity) hI_lt_top.ne).ne
    have hsplit : I = I ^ (1 / pCrit d) * I ^ (1 / qCrit d) := by
      rw [← ENNReal.rpow_add _ _ hIne0 hI_lt_top.ne, hconj, ENNReal.rpow_one]
    have hI_le' : I ^ (1 / pCrit d) * I ^ (1 / qCrit d) ≤ ENNReal.ofReal K * I ^ (1 / qCrit d) := by
      calc I ^ (1 / pCrit d) * I ^ (1 / qCrit d) = I := hsplit.symm
        _ ≤ ENNReal.ofReal K * I ^ (1 / qCrit d) := hI_le
    calc I ^ (1 / pCrit d)
        = (I ^ (1 / pCrit d) * I ^ (1 / qCrit d)) / I ^ (1 / qCrit d) :=
          (ENNReal.mul_div_cancel_right hIq_ne0 hIq_netop).symm
      _ ≤ (ENNReal.ofReal K * I ^ (1 / qCrit d)) / I ^ (1 / qCrit d) :=
          ENNReal.div_le_div_right hI_le' _
      _ = ENNReal.ofReal K := ENNReal.mul_div_cancel_right hIq_ne0 hIq_netop

/-! ### 3. Plancherel Pairing Identity via Fubini -/

private lemma pairing_halfWaveAtom_eq {d : ℕ} (hd : 3 ≤ d)
    (χ : ℝ → ℂ)
    (hχ_smooth : ContDiff ℝ (∞ : WithTop ℕ∞) χ)
    (hχ_cs : HasCompactSupport χ)
    (hχ_supp : tsupport χ ⊆ Ioi (0 : ℝ))
    (g : 𝓢(Space d, ℂ)) (P : Param d) (hP : 0 < P.2) :
    let χ₁ : Space d → ℂ := fun ξ =>
      if ‖ξ‖ = 0 then 0 else ((‖ξ‖ ^ (-sDecay d) : ℝ) : ℂ) * star (χ ‖ξ‖)
    ∫ x : Space d, g x * star (halfWaveAtom χ P x) =
      ((P.2 ^ sDecay d : ℝ) : ℂ) * halfWave P.2 (freqProj χ₁ (fun x => g x)) P.1 := by
  intro χ₁
  obtain ⟨hχ₁_cd, hχ₁_cs, _⟩ := smooth_chi1 hd χ hχ_smooth hχ_cs hχ_supp
  obtain ⟨hf_cd, hf_cs⟩ := smooth_fP_hat hd χ hχ_smooth hχ_cs hχ_supp P hP
  let fhat : Space d → ℂ := fun ξ =>
    if ‖ξ‖ = 0 then 0
    else ((P.2 / ‖ξ‖) ^ sDecay d : ℝ) •
      (χ ‖ξ‖ * ePhase (-(‖ξ‖ * P.2 + inner ℝ P.1 ξ)))
  have hf_int : Integrable fhat volume := hf_cd.continuous.integrable_of_hasCompactSupport hf_cs
  have hg_int : Integrable (fun x : Space d => g x) volume := g.integrable (μ := volume)
  -- Step 1: Fubini on `∫ x, g x * star (∫ ξ, fhat ξ * ePhase (inner x ξ))`
  have hstar_int : ∀ x : Space d,
      star (halfWaveAtom χ P x) = ∫ ξ : Space d, star (fhat ξ) * ePhase (-(inner ℝ x ξ)) := by
    intro x
    unfold halfWaveAtom invFourierTransform
    change star (∫ ξ : Space d, fhat ξ * ePhase (inner ℝ x ξ)) = _
    rw [Complex.star_def, ← integral_conj]
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    dsimp only
    rw [map_mul, ← Complex.star_def, ePhase_neg_ss]
  have hprod_int : Integrable (fun p : Space d × Space d =>
      g p.1 * (star (fhat p.2) * ePhase (-(inner ℝ p.1 p.2)))) (volume.prod volume) := by
    have hcont : Continuous (fun p : Space d × Space d =>
        g p.1 * (star (fhat p.2) * ePhase (-(inner ℝ p.1 p.2)))) := by
      have hph : Continuous (fun p : Space d × Space d => ePhase (-(inner ℝ p.1 p.2))) := by
        unfold ePhase; fun_prop
      exact (g.continuous.comp continuous_fst).mul
        ((continuous_star.comp (hf_cd.continuous.comp continuous_snd)).mul hph)
    refine (hg_int.norm.mul_prod hf_int.norm).mono' hcont.aestronglyMeasurable ?_
    refine Eventually.of_forall fun p => ?_
    rw [norm_mul, norm_mul, norm_star, norm_ePhase_ss, mul_one]
  have hfub : ∫ x : Space d, g x * star (halfWaveAtom χ P x) =
      ∫ ξ : Space d, star (fhat ξ) * fourierTransform (fun x => g x) ξ := by
    simp_rw [hstar_int]
    calc ∫ x : Space d, g x * ∫ ξ : Space d, star (fhat ξ) * ePhase (-(inner ℝ x ξ))
        = ∫ x : Space d, ∫ ξ : Space d, g x * (star (fhat ξ) * ePhase (-(inner ℝ x ξ))) := by
          refine integral_congr_ae (Eventually.of_forall fun x => ?_)
          exact (integral_const_mul _ _).symm
      _ = ∫ ξ : Space d, ∫ x : Space d, g x * (star (fhat ξ) * ePhase (-(inner ℝ x ξ))) :=
          integral_integral_swap hprod_int
      _ = ∫ ξ : Space d, star (fhat ξ) * fourierTransform (fun x => g x) ξ := by
          refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
          dsimp only
          unfold fourierTransform
          rw [← integral_const_mul]
          refine integral_congr_ae (Eventually.of_forall fun x => ?_)
          ring
  -- Step 2: Identify `fourierTransform (freqProj χ₁ g) ξ = χ₁ ξ * fourierTransform g ξ`
  let ψ_fun : Space d → ℂ := fun ξ => χ₁ ξ * fourierTransform (fun x => g x) ξ
  have hψ_cd : ContDiff ℝ (∞ : WithTop ℕ∞) ψ_fun := by
    have hψ_eq : ψ_fun = fun ξ => χ₁ ξ * (𝓕 g : 𝓢(Space d, ℂ)) ξ := by
      ext ξ; simp only [ψ_fun, SchwartzMap.fourier_coe, fourier_space_eq_ss]
    rw [hψ_eq]
    exact hχ₁_cd.mul ((𝓕 g : 𝓢(Space d, ℂ)).smooth ⊤)
  have hψ_cs : HasCompactSupport ψ_fun := hχ₁_cs.mul_right
  let ψ_sch : 𝓢(Space d, ℂ) := hψ_cs.toSchwartzMap hψ_cd
  have hfreq_eq : freqProj χ₁ (fun x => g x) = fun x => (𝓕⁻ ψ_sch : 𝓢(Space d, ℂ)) x := by
    ext x
    unfold freqProj
    rw [SchwartzMap.fourierInv_coe, fourierInv_space_eq_ss]
    rfl
  have hfreq_hat : ∀ ξ : Space d,
      fourierTransform (freqProj χ₁ (fun x => g x)) ξ = χ₁ ξ * fourierTransform (fun x => g x) ξ := by
    intro ξ
    rw [hfreq_eq, ← fourier_space_eq_ss]
    change (𝓕 (𝓕⁻ ψ_sch)) ξ = ψ_sch ξ
    rw [fourier_fourierInv_eq]
  -- Step 3: Compare integrands pointwise
  rw [hfub]
  unfold halfWave invFourierTransform
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  dsimp only
  rw [hfreq_hat ξ]
  by_cases hξ : ‖ξ‖ = 0
  · simp only [fhat, χ₁, if_pos hξ, star_zero, zero_mul, mul_zero]
  · have hξpos : 0 < ‖ξ‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hξ)
    have hst_ph : (starRingEnd ℂ) (ePhase (-(‖ξ‖ * P.2 + inner ℝ P.1 ξ))) =
        ePhase (‖ξ‖ * P.2 + inner ℝ P.1 ξ) := by
      rw [← Complex.star_def, ePhase_neg_ss, neg_neg]
    simp only [fhat, χ₁, if_neg hξ, Complex.real_smul, map_mul, Complex.star_def,
      Complex.conj_ofReal, hst_ph]
    rw [ePhase_add_ss, Real.div_rpow hP.le hξpos.le, div_eq_mul_inv, ← Real.rpow_neg hξpos.le]
    push_cast
    ring

/-! ### 4. Tensor-Product Band-Limited Reproducing Kernel and `1`-Separated Sampling -/

/-- Existence of a 1D Schwartz function `w₀` with `tsupport (𝓕 w₀) ⊆ [-1, 1]` and
`1 ≤ ‖w₀ t‖` for all `t ∈ [1, 2]`. -/
private lemma exists_bandlimited_w0 :
    ∃ w₀ : 𝓢(ℝ, ℂ),
      (∀ t ∈ Icc (1 : ℝ) 2, 1 ≤ ‖w₀ t‖) ∧
      (∀ τ : ℝ, 1 < |τ| → (𝓕 w₀ : 𝓢(ℝ, ℂ)) τ = 0) := by
  let b₀ : ContDiffBump (0 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  let η : 𝓢(ℝ, ℂ) :=
    (b₀.hasCompactSupport.comp_left (g := Complex.ofRealCLM) rfl).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp b₀.contDiff)
  have hη_int_pos : 0 < ∫ ρ : ℝ, b₀ ρ := by
    have hge : ∫ ρ in Icc (-(1 / 4) : ℝ) (1 / 4), (1 : ℝ) ≤ ∫ ρ : ℝ, b₀ ρ := by
      have h1 : ∫ ρ in Icc (-(1 / 4) : ℝ) (1 / 4), (1 : ℝ) ≤
          ∫ ρ in Icc (-(1 / 4) : ℝ) (1 / 4), b₀ ρ := by
        refine setIntegral_mono_on (integrableOn_const (by simp))
          (b₀.continuous.integrable_of_hasCompactSupport b₀.hasCompactSupport).integrableOn
          measurableSet_Icc fun ρ hρ => ?_
        have hmem : ρ ∈ Metric.closedBall (0 : ℝ) (1 / 4) := by
          rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_le]
          exact hρ
        rw [b₀.one_of_mem_closedBall hmem]
      exact h1.trans (setIntegral_le_integral
        (b₀.continuous.integrable_of_hasCompactSupport b₀.hasCompactSupport)
        (Eventually.of_forall fun _ => b₀.nonneg))
    have hval : ∫ ρ in Icc (-(1 / 4) : ℝ) (1 / 4), (1 : ℝ) = 1 / 2 := by
      rw [setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Icc_of_le (by norm_num)]
      norm_num
    linarith
  let ψ₀ : 𝓢(ℝ, ℂ) := 𝓕⁻ η
  have hψ0_val : ψ₀ 0 = ((∫ ρ : ℝ, b₀ ρ : ℝ) : ℂ) := by
    change (𝓕⁻ η) 0 = _
    rw [SchwartzMap.fourierInv_coe, fourierInv_1d_eq_ss]
    simp only [zero_mul, ePhase, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
    exact integral_ofReal
  have hc0_pos : 0 < ‖ψ₀ 0‖ := by
    rw [hψ0_val, Complex.norm_real, Real.norm_of_nonneg hη_int_pos.le]
    exact hη_int_pos
  have hcont : ContinuousAt (fun u : ℝ => ‖ψ₀ u‖) 0 := ψ₀.continuous.norm.continuousAt
  have hnhds : {u : ℝ | ‖ψ₀ 0‖ / 2 < ‖ψ₀ u‖} ∈ nhds (0 : ℝ) :=
    hcont.preimage_mem_nhds (Ioi_mem_nhds (half_lt_self hc0_pos))
  obtain ⟨δ₀, hδ₀_pos, hδ₀_ball⟩ := Metric.mem_nhds_iff.mp hnhds
  set δ : ℝ := min (δ₀ / 2) 1
  have hδ_pos : 0 < δ := lt_min (half_pos hδ₀_pos) zero_lt_one
  have hδ_le1 : δ ≤ 1 := min_le_right _ _
  have hδ_ball : ∀ u : ℝ, |u| ≤ δ → ‖ψ₀ 0‖ / 2 ≤ ‖ψ₀ u‖ := by
    intro u hu
    have hmem : u ∈ Metric.ball (0 : ℝ) δ₀ := by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]
      have : δ ≤ δ₀ / 2 := min_le_left _ _
      linarith
    exact (hδ₀_ball hmem).le
  -- Scaled bump `η_sc(ρ) = (2 / ‖ψ₀ 0‖) * (2 / δ) * η((2 / δ) * ρ)`
  let c_sc : ℝ := (2 / ‖ψ₀ 0‖) * (2 / δ)
  let η_sc_fun : ℝ → ℂ := fun ρ => (c_sc : ℂ) * η ((2 / δ) * ρ)
  have hηsc_cd : ContDiff ℝ (∞ : WithTop ℕ∞) η_sc_fun :=
    contDiff_const.mul ((η.smooth ⊤).comp (contDiff_const.mul contDiff_id))
  have hηsc_cs : HasCompactSupport η_sc_fun := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -1) (b := 1)) ?_
    intro ρ hρ
    have hne : b₀ ((2 / δ) * ρ) ≠ 0 := by
      intro h0
      apply hρ
      simp [η_sc_fun, η, h0]
    have hmem : (2 / δ) * ρ ∈ Metric.ball (0 : ℝ) (1 / 2) := by
      have : Function.support b₀ ⊆ Metric.ball (0 : ℝ) (1 / 2) := by rw [b₀.support_eq]
      exact this hne
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_mul,
        abs_of_pos (show 0 < 2 / δ by positivity)] at hmem
    have hlt : |ρ| < δ / 4 := by
      have : (2 / δ) * |ρ| < 1 / 2 := hmem
      have h1 : (δ / 2) * ((2 / δ) * |ρ|) < (δ / 2) * (1 / 2) :=
        mul_lt_mul_of_pos_left this (by positivity)
      have hcancel : (δ / 2) * (2 / δ) = 1 := by field_simp
      nlinarith
    exact abs_le.mp (by linarith)
  let η_sc : 𝓢(ℝ, ℂ) := hηsc_cs.toSchwartzMap hηsc_cd
  let w₀ : 𝓢(ℝ, ℂ) := 𝓕⁻ η_sc
  refine ⟨w₀, ?_, ?_⟩
  · intro t ht
    have hw_eq : w₀ t = ((2 / ‖ψ₀ 0‖ : ℝ) : ℂ) * ψ₀ ((δ / 2) * t) := by
      change (𝓕⁻ η_sc) t = _
      rw [SchwartzMap.fourierInv_coe, fourierInv_1d_eq_ss]
      change ∫ ρ : ℝ, (c_sc : ℂ) * η ((2 / δ) * ρ) * ePhase (t * ρ) = _
      have hsub := Measure.integral_comp_mul_left
        (fun u : ℝ => η u * ePhase (((δ / 2) * t) * u)) (2 / δ)
      have habs : |(2 / δ)⁻¹| = δ / 2 := by
        rw [abs_of_pos (by positivity)]; field_simp
      rw [habs] at hsub
      have hintegrand : ∀ ρ : ℝ, (c_sc : ℂ) * η ((2 / δ) * ρ) * ePhase (t * ρ) =
          (c_sc : ℂ) * (η ((2 / δ) * ρ) * ePhase (((δ / 2) * t) * ((2 / δ) * ρ))) := by
        intro ρ
        have harg : ((δ / 2) * t) * ((2 / δ) * ρ) = t * ρ := by field_simp
        rw [harg]; ring
      simp_rw [hintegrand]
      rw [integral_const_mul, hsub, Complex.real_smul]
      have hψ_eval : ∫ u : ℝ, η u * ePhase (((δ / 2) * t) * u) = ψ₀ ((δ / 2) * t) := by
        change _ = (𝓕⁻ η) ((δ / 2) * t)
        rw [SchwartzMap.fourierInv_coe, fourierInv_1d_eq_ss]
      rw [hψ_eval]
      have hcoeff : (c_sc : ℂ) * ((δ / 2 : ℝ) : ℂ) = ((2 / ‖ψ₀ 0‖ : ℝ) : ℂ) := by
        dsimp only [c_sc]; push_cast; field_simp
      rw [← mul_assoc, hcoeff]
    rw [hw_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have habs_u : |(δ / 2) * t| ≤ δ := by
      rw [abs_of_nonneg (by nlinarith [ht.1])]
      nlinarith [ht.2]
    have hge := hδ_ball ((δ / 2) * t) habs_u
    have h1 : (2 / ‖ψ₀ 0‖) * (‖ψ₀ 0‖ / 2) = 1 := by field_simp
    nlinarith [mul_le_mul_of_nonneg_left hge (show 0 ≤ 2 / ‖ψ₀ 0‖ by positivity)]
  · intro τ hτ
    have hhat : (𝓕 w₀ : 𝓢(ℝ, ℂ)) τ = η_sc τ := by
      change (𝓕 (𝓕⁻ η_sc)) τ = η_sc τ
      rw [fourier_fourierInv_eq]
    rw [hhat]
    change (c_sc : ℂ) * η ((2 / δ) * τ) = 0
    have h0 : b₀ ((2 / δ) * τ) = 0 := by
      by_contra hne
      have hmem : (2 / δ) * τ ∈ Metric.ball (0 : ℝ) (1 / 2) := by
        have : Function.support b₀ ⊆ Metric.ball (0 : ℝ) (1 / 2) := by rw [b₀.support_eq]
        exact this hne
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_mul,
          abs_of_pos (show 0 < 2 / δ by positivity)] at hmem
      have : 2 / δ ≥ 2 := by rw [ge_iff_le, le_div_iff₀ hδ_pos]; linarith
      nlinarith
    simp [η, h0]

/-- Tensor-product reproducing identity for `v(y, r) = w₀(r / L) * halfWave r (freqProj χ₁ g) y`. -/
private lemma tensor_reproducing_v {d : ℕ}
    (χ₁ : Space d → ℂ) (hχ₁_cd : ContDiff ℝ (∞ : WithTop ℕ∞) χ₁)
    (hχ₁_cs : HasCompactSupport χ₁)
    (Rχ : ℝ) (hRχ_pos : 0 < Rχ) (hRχ : ∀ ξ : Space d, χ₁ ξ ≠ 0 → ‖ξ‖ ≤ Rχ)
    (w₀ : 𝓢(ℝ, ℂ)) (hw₀_supp : ∀ τ : ℝ, 1 < |τ| → (𝓕 w₀ : 𝓢(ℝ, ℂ)) τ = 0)
    (g : 𝓢(Space d, ℂ)) (L : ℝ) (hL : 1 ≤ L) :
    let ψ_x_bump : ContDiffBump (0 : Space d) := ⟨Rχ + 1, Rχ + 2, by positivity, by linarith⟩
    let ψ_x : 𝓢(Space d, ℂ) :=
      (ψ_x_bump.hasCompactSupport.comp_left (g := Complex.ofRealCLM) rfl).toSchwartzMap
        (Complex.ofRealCLM.contDiff.comp ψ_x_bump.contDiff)
    let ψ_r_bump : ContDiffBump (0 : ℝ) := ⟨Rχ + 2, Rχ + 3, by positivity, by linarith⟩
    let ψ_r : 𝓢(ℝ, ℂ) :=
      (ψ_r_bump.hasCompactSupport.comp_left (g := Complex.ofRealCLM) rfl).toSchwartzMap
        (Complex.ofRealCLM.contDiff.comp ψ_r_bump.contDiff)
    let Φ_x : 𝓢(Space d, ℂ) := 𝓕⁻ ψ_x
    let Φ_r : 𝓢(ℝ, ℂ) := 𝓕⁻ ψ_r
    let v : Space d → ℝ → ℂ := fun y r => w₀ (r / L) * halfWave r (freqProj χ₁ (fun x => g x)) y
    ∀ (y : Space d) (r : ℝ),
      v y r = ∫ y' : Space d, ∫ r' : ℝ, Φ_x (y - y') * Φ_r (r - r') * v y' r' := by
  intro ψ_x_bump ψ_x ψ_r_bump ψ_r Φ_x Φ_r v y r
  -- Rewrite `halfWave r (freqProj χ₁ g) y' = ∫ ξ, h_g ξ * ePhase (r' * ‖ξ‖) * ePhase (inner y' ξ)`
  let h_g : Space d → ℂ := fun ξ => χ₁ ξ * fourierTransform (fun x => g x) ξ
  have hhg_cd : ContDiff ℝ (∞ : WithTop ℕ∞) h_g := by
    have hg_hat : (fun ξ => fourierTransform (fun x => g x) ξ) = fun ξ => (𝓕 g : 𝓢(Space d, ℂ)) ξ := by
      ext ξ; rw [SchwartzMap.fourier_coe, fourier_space_eq_ss]
    simpa [h_g, hg_hat] using hχ₁_cd.mul ((𝓕 g : 𝓢(Space d, ℂ)).smooth ⊤)
  have hhg_cs : HasCompactSupport h_g := hχ₁_cs.mul_right
  let h_g_sch : 𝓢(Space d, ℂ) := hhg_cs.toSchwartzMap hhg_cd
  have hfreq_hat : ∀ ξ : Space d, fourierTransform (freqProj χ₁ (fun x => g x)) ξ = h_g ξ := by
    intro ξ
    have hfreq : freqProj χ₁ (fun x => g x) = fun x => (𝓕⁻ h_g_sch : 𝓢(Space d, ℂ)) x := by
      ext x; unfold freqProj; rw [SchwartzMap.fourierInv_coe, fourierInv_space_eq_ss]; rfl
    rw [hfreq, ← fourier_space_eq_ss]
    change (𝓕 (𝓕⁻ h_g_sch)) ξ = h_g_sch ξ
    rw [fourier_fourierInv_eq]
  have hv_repr : ∀ (y' : Space d) (r' : ℝ),
      v y' r' = ∫ ξ : Space d, h_g ξ * (w₀ (r' / L) * ePhase (r' * ‖ξ‖)) * ePhase (inner ℝ y' ξ) := by
    intro y' r'
    simp only [v, halfWave, invFourierTransform, hfreq_hat]
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    ring
  -- Step 1: Convolution of `Φ_x` with `ePhase (inner · ξ)` equals `ψ_x ξ * ePhase (inner y ξ)`
  have hconv_x : ∀ ξ : Space d,
      ∫ y' : Space d, Φ_x (y - y') * ePhase (inner ℝ y' ξ) = ψ_x ξ * ePhase (inner ℝ y ξ) := by
    intro ξ
    have hsub := MeasureTheory.integral_sub_left_eq_self
      (fun u : Space d => Φ_x u * ePhase (inner ℝ (y - u) ξ)) volume y
    have heq : (fun y' : Space d => Φ_x (y - y') * ePhase (inner ℝ y' ξ)) =
        (fun y' : Space d => Φ_x (y - y') * ePhase (inner ℝ (y - (y - y')) ξ)) := by
      ext y'; simp
    rw [heq, hsub]
    have hph : ∀ u : Space d,
        Φ_x u * ePhase (inner ℝ (y - u) ξ) =
          ePhase (inner ℝ y ξ) * (Φ_x u * ePhase (-(inner ℝ u ξ))) := by
      intro u
      rw [inner_sub_left, sub_eq_add_neg, ePhase_add_ss]
      ring
    simp_rw [hph]
    rw [integral_const_mul, mul_comm]
    congr 1
    change fourierTransform (fun u => Φ_x u) ξ = ψ_x ξ
    rw [← fourier_space_eq_ss]
    change (𝓕 (𝓕⁻ ψ_x)) ξ = ψ_x ξ
    rw [fourier_fourierInv_eq]
  -- Step 2: Convolution of `Φ_r` with `w₀(· / L) * ePhase (· * ‖ξ‖)` for `‖ξ‖ ≤ Rχ`
  have hconv_r : ∀ ξ : Space d, ‖ξ‖ ≤ Rχ →
      ∫ r' : ℝ, Φ_r (r - r') * (w₀ (r' / L) * ePhase (r' * ‖ξ‖)) =
        w₀ (r / L) * ePhase (r * ‖ξ‖) := by
    intro ξ hξ
    let wHat : 𝓢(ℝ, ℂ) := 𝓕 w₀
    have hw_inv : ∀ s : ℝ, w₀ s = ∫ τ : ℝ, wHat τ * ePhase (s * τ) := by
      intro s
      have := congrFun (congrArg DFunLike.coe (fourierInv_fourier_eq (E := 𝓢(ℝ, ℂ)) (F := 𝓢(ℝ, ℂ)) w₀)) s
      rw [← this, SchwartzMap.fourierInv_coe, fourierInv_1d_eq_ss]
    have h1d_conv : ∀ τ : ℝ, |τ| ≤ 1 →
        ∫ r' : ℝ, Φ_r (r - r') * ePhase (r' * (τ / L + ‖ξ‖)) =
          ePhase (r * (τ / L + ‖ξ‖)) := by
      intro τ hτ
      have hsub := MeasureTheory.integral_sub_left_eq_self
        (fun u : ℝ => Φ_r u * ePhase ((r - u) * (τ / L + ‖ξ‖))) volume r
      have heq : (fun r' : ℝ => Φ_r (r - r') * ePhase (r' * (τ / L + ‖ξ‖))) =
          (fun r' : ℝ => Φ_r (r - r') * ePhase ((r - (r - r')) * (τ / L + ‖ξ‖))) := by
        ext r'; simp
      rw [heq, hsub]
      have hph : ∀ u : ℝ, Φ_r u * ePhase ((r - u) * (τ / L + ‖ξ‖)) =
          ePhase (r * (τ / L + ‖ξ‖)) * (Φ_r u * ePhase (-(u * (τ / L + ‖ξ‖)))) := by
        intro u
        rw [sub_mul, sub_eq_add_neg, ePhase_add_ss]; ring
      simp_rw [hph]
      rw [integral_const_mul]
      have hhat : ∫ u : ℝ, Φ_r u * ePhase (-(u * (τ / L + ‖ξ‖))) = ψ_r (τ / L + ‖ξ‖) := by
        rw [← fourier_1d_eq_ss]
        change (𝓕 (𝓕⁻ ψ_r)) (τ / L + ‖ξ‖) = ψ_r (τ / L + ‖ξ‖)
        rw [fourier_fourierInv_eq]
      rw [hhat]
      have hmem : τ / L + ‖ξ‖ ∈ Metric.closedBall (0 : ℝ) (Rχ + 2) := by
        rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
        have hτL : |τ / L| ≤ 1 := by
          rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < L), div_le_one (by linarith)]
          linarith
        calc |τ / L + ‖ξ‖| ≤ |τ / L| + |‖ξ‖| := abs_add_le _ _
          _ = |τ / L| + ‖ξ‖ := by rw [abs_of_nonneg (norm_nonneg _)]
          _ ≤ Rχ + 2 := by linarith
      have h1 : ψ_r (τ / L + ‖ξ‖) = 1 := by
        change (ψ_r_bump (τ / L + ‖ξ‖) : ℂ) = 1
        rw [ψ_r_bump.one_of_mem_closedBall hmem]; simp
      rw [h1, mul_one]
    have hprod_int_r : Integrable (fun p : ℝ × ℝ =>
        Φ_r (r - p.1) * (wHat p.2 * ePhase (p.1 * (p.2 / L + ‖ξ‖)))) (volume.prod volume) := by
      have hΦr_int : Integrable (fun r' : ℝ => ‖Φ_r (r - r')‖) volume := by
        have h1 := (Φ_r.integrable (μ := volume)).norm
        exact h1.comp_sub_left r
      have hcont : Continuous (fun p : ℝ × ℝ =>
          Φ_r (r - p.1) * (wHat p.2 * ePhase (p.1 * (p.2 / L + ‖ξ‖)))) := by
        have hph : Continuous (fun p : ℝ × ℝ => ePhase (p.1 * (p.2 / L + ‖ξ‖))) := by
          unfold ePhase; fun_prop
        exact (Φ_r.continuous.comp (continuous_const.sub continuous_fst)).mul
          ((wHat.continuous.comp continuous_snd).mul hph)
      refine (hΦr_int.mul_prod (wHat.integrable (μ := volume)).norm).mono' hcont.aestronglyMeasurable ?_
      refine Eventually.of_forall fun p => ?_
      simp only [norm_mul, norm_ePhase_ss, mul_one, le_refl]
    calc ∫ r' : ℝ, Φ_r (r - r') * (w₀ (r' / L) * ePhase (r' * ‖ξ‖))
        = ∫ r' : ℝ, ∫ τ : ℝ, Φ_r (r - r') * (wHat τ * ePhase (r' * (τ / L + ‖ξ‖))) := by
          refine integral_congr_ae (Eventually.of_forall fun r' => ?_)
          dsimp only
          rw [hw_inv (r' / L), ← integral_mul_const, ← integral_const_mul]
          refine integral_congr_ae (Eventually.of_forall fun τ => ?_)
          dsimp only
          have harg : r' / L * τ + r' * ‖ξ‖ = r' * (τ / L + ‖ξ‖) := by ring
          rw [mul_assoc (wHat τ), ← ePhase_add_ss, harg]
      _ = ∫ τ : ℝ, ∫ r' : ℝ, Φ_r (r - r') * (wHat τ * ePhase (r' * (τ / L + ‖ξ‖))) :=
          integral_integral_swap hprod_int_r
      _ = ∫ τ : ℝ, wHat τ * ePhase (r * (τ / L + ‖ξ‖)) := by
          refine integral_congr_ae (Eventually.of_forall fun τ => ?_)
          dsimp only
          by_cases hτ : |τ| ≤ 1
          · have hpull : (fun r' : ℝ => Φ_r (r - r') * (wHat τ * ePhase (r' * (τ / L + ‖ξ‖)))) =
                (fun r' : ℝ => wHat τ * (Φ_r (r - r') * ePhase (r' * (τ / L + ‖ξ‖)))) := by
              ext r'; ring
            rw [hpull, integral_const_mul, h1d_conv τ hτ]
          · have hw0 : wHat τ = 0 := hw₀_supp τ (not_le.mp hτ)
            simp [hw0]
      _ = w₀ (r / L) * ePhase (r * ‖ξ‖) := by
          rw [hw_inv (r / L), ← integral_mul_const]
          refine integral_congr_ae (Eventually.of_forall fun τ => ?_)
          dsimp only
          have harg : r / L * τ + r * ‖ξ‖ = r * (τ / L + ‖ξ‖) := by ring
          rw [mul_assoc (wHat τ), ← ePhase_add_ss, harg]
  -- Step 3: Put `hconv_x` and `hconv_r` together by Fubini!
  have hΦx_int : Integrable (fun y' : Space d => ‖Φ_x (y - y')‖) volume :=
    (Φ_x.integrable (μ := volume)).norm.comp_sub_left y
  have hΦr_int : Integrable (fun r' : ℝ => ‖Φ_r (r - r')‖) volume :=
    (Φ_r.integrable (μ := volume)).norm.comp_sub_left r
  obtain ⟨Cw, hCw⟩ := w₀.decay' 0 0
  have hw_bdd : ∀ s : ℝ, ‖w₀ s‖ ≤ max Cw 0 := fun s => by
    have := hCw s
    simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at this
    exact this.trans (le_max_left _ _)
  have hhg_int : Integrable h_g volume := h_g_sch.integrable (μ := volume)
  -- First integrate in `r'`, then in `y'`
  have hinner_y : ∀ y' : Space d,
      ∫ r' : ℝ, Φ_x (y - y') * Φ_r (r - r') * v y' r' =
        Φ_x (y - y') * ∫ ξ : Space d, h_g ξ * (w₀ (r / L) * ePhase (r * ‖ξ‖)) * ePhase (inner ℝ y' ξ) := by
    intro y'
    have hswap_r : ∫ r' : ℝ, Φ_r (r - r') * v y' r' =
        ∫ ξ : Space d, h_g ξ * (w₀ (r / L) * ePhase (r * ‖ξ‖)) * ePhase (inner ℝ y' ξ) := by
      have hint_rξ : Integrable (fun p : ℝ × Space d =>
          Φ_r (r - p.1) * (h_g p.2 * (w₀ (p.1 / L) * ePhase (p.1 * ‖p.2‖)) * ePhase (inner ℝ y' p.2)))
          (volume.prod volume) := by
        have hcont : Continuous (fun p : ℝ × Space d =>
            Φ_r (r - p.1) * (h_g p.2 * (w₀ (p.1 / L) * ePhase (p.1 * ‖p.2‖)) * ePhase (inner ℝ y' p.2))) := by
          have hph1 : Continuous (fun p : ℝ × Space d => ePhase (p.1 * ‖p.2‖)) := by
            unfold ePhase; fun_prop
          have hph2 : Continuous (fun p : ℝ × Space d => ePhase (inner ℝ y' p.2)) := by
            unfold ePhase; fun_prop
          exact (Φ_r.continuous.comp (continuous_const.sub continuous_fst)).mul
            (((hhg_cd.continuous.comp continuous_snd).mul
              ((w₀.continuous.comp (continuous_fst.div_const L)).mul hph1)).mul hph2)
        refine ((hΦr_int.const_mul (max Cw 0)).mul_prod hhg_int.norm).mono' hcont.aestronglyMeasurable ?_
        refine Eventually.of_forall fun p => ?_
        simp only [norm_mul, norm_ePhase_ss, mul_one]
        have hle := hw_bdd (p.1 / L)
        calc ‖Φ_r (r - p.1)‖ * (‖h_g p.2‖ * ‖w₀ (p.1 / L)‖)
            = ‖w₀ (p.1 / L)‖ * (‖Φ_r (r - p.1)‖ * ‖h_g p.2‖) := by ring
          _ ≤ max Cw 0 * (‖Φ_r (r - p.1)‖ * ‖h_g p.2‖) :=
              mul_le_mul_of_nonneg_right hle (by positivity)
          _ = max Cw 0 * ‖Φ_r (r - p.1)‖ * ‖h_g p.2‖ := by ring
      calc ∫ r' : ℝ, Φ_r (r - r') * v y' r'
          = ∫ r' : ℝ, ∫ ξ : Space d,
              Φ_r (r - r') * (h_g ξ * (w₀ (r' / L) * ePhase (r' * ‖ξ‖)) * ePhase (inner ℝ y' ξ)) := by
            refine integral_congr_ae (Eventually.of_forall fun r' => ?_)
            dsimp only
            rw [hv_repr y' r', ← integral_const_mul]
        _ = ∫ ξ : Space d, ∫ r' : ℝ,
              Φ_r (r - r') * (h_g ξ * (w₀ (r' / L) * ePhase (r' * ‖ξ‖)) * ePhase (inner ℝ y' ξ)) :=
            integral_integral_swap hint_rξ
        _ = ∫ ξ : Space d, h_g ξ * (w₀ (r / L) * ePhase (r * ‖ξ‖)) * ePhase (inner ℝ y' ξ) := by
            refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
            dsimp only
            by_cases hχ0 : χ₁ ξ = 0
            · simp [h_g, hχ0]
            · have hξle : ‖ξ‖ ≤ Rχ := hRχ ξ hχ0
              have hpull : (fun r' : ℝ => Φ_r (r - r') *
                    (h_g ξ * (w₀ (r' / L) * ePhase (r' * ‖ξ‖)) * ePhase (inner ℝ y' ξ))) =
                  (fun r' : ℝ => (h_g ξ * ePhase (inner ℝ y' ξ)) *
                    (Φ_r (r - r') * (w₀ (r' / L) * ePhase (r' * ‖ξ‖)))) := by ext r'; ring
              rw [hpull, integral_const_mul, hconv_r ξ hξle]
              ring
    have hmul : (fun r' : ℝ => Φ_x (y - y') * Φ_r (r - r') * v y' r') =
        (fun r' : ℝ => Φ_x (y - y') * (Φ_r (r - r') * v y' r')) := by ext r'; ring
    rw [hmul, integral_const_mul, hswap_r]
  simp_rw [hinner_y]
  -- Now swap `∫ y'` and `∫ ξ`
  have hint_yξ : Integrable (fun p : Space d × Space d =>
      Φ_x (y - p.1) * (h_g p.2 * (w₀ (r / L) * ePhase (r * ‖p.2‖)) * ePhase (inner ℝ p.1 p.2)))
      (volume.prod volume) := by
    have hcont : Continuous (fun p : Space d × Space d =>
        Φ_x (y - p.1) * (h_g p.2 * (w₀ (r / L) * ePhase (r * ‖p.2‖)) * ePhase (inner ℝ p.1 p.2))) := by
      have hph1 : Continuous (fun p : Space d × Space d => ePhase (r * ‖p.2‖)) := by
        unfold ePhase; fun_prop
      have hph2 : Continuous (fun p : Space d × Space d => ePhase (inner ℝ p.1 p.2)) := by
        unfold ePhase; fun_prop
      exact (Φ_x.continuous.comp (continuous_const.sub continuous_fst)).mul
        (((hhg_cd.continuous.comp continuous_snd).mul (continuous_const.mul hph1)).mul hph2)
    refine ((hΦx_int.const_mul (max Cw 0)).mul_prod hhg_int.norm).mono' hcont.aestronglyMeasurable ?_
    refine Eventually.of_forall fun p => ?_
    simp only [norm_mul, norm_ePhase_ss, mul_one]
    have hle := hw_bdd (r / L)
    calc ‖Φ_x (y - p.1)‖ * (‖h_g p.2‖ * ‖w₀ (r / L)‖)
        = ‖w₀ (r / L)‖ * (‖Φ_x (y - p.1)‖ * ‖h_g p.2‖) := by ring
      _ ≤ max Cw 0 * (‖Φ_x (y - p.1)‖ * ‖h_g p.2‖) :=
          mul_le_mul_of_nonneg_right hle (by positivity)
      _ = max Cw 0 * ‖Φ_x (y - p.1)‖ * ‖h_g p.2‖ := by ring
  symm
  calc ∫ y' : Space d, Φ_x (y - y') *
          ∫ ξ : Space d, h_g ξ * (w₀ (r / L) * ePhase (r * ‖ξ‖)) * ePhase (inner ℝ y' ξ)
      = ∫ y' : Space d, ∫ ξ : Space d,
          Φ_x (y - y') * (h_g ξ * (w₀ (r / L) * ePhase (r * ‖ξ‖)) * ePhase (inner ℝ y' ξ)) := by
        refine integral_congr_ae (Eventually.of_forall fun y' => ?_)
        exact (integral_const_mul _ _).symm
    _ = ∫ ξ : Space d, ∫ y' : Space d,
          Φ_x (y - y') * (h_g ξ * (w₀ (r / L) * ePhase (r * ‖ξ‖)) * ePhase (inner ℝ y' ξ)) :=
        integral_integral_swap hint_yξ
    _ = ∫ ξ : Space d, h_g ξ * (w₀ (r / L) * ePhase (r * ‖ξ‖)) * ePhase (inner ℝ y ξ) := by
        refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
        dsimp only
        by_cases hχ0 : χ₁ ξ = 0
        · simp [h_g, hχ0]
        · have hξle : ‖ξ‖ ≤ Rχ := hRχ ξ hχ0
          have hpull : (fun y' : Space d => Φ_x (y - y') *
                (h_g ξ * (w₀ (r / L) * ePhase (r * ‖ξ‖)) * ePhase (inner ℝ y' ξ))) =
              (fun y' : Space d => (h_g ξ * (w₀ (r / L) * ePhase (r * ‖ξ‖))) *
                (Φ_x (y - y') * ePhase (inner ℝ y' ξ))) := by ext y'; ring
          rw [hpull, integral_const_mul, hconv_x ξ]
          have hmem : ξ ∈ Metric.closedBall (0 : Space d) (Rχ + 1) := by
            rw [Metric.mem_closedBall, dist_zero_right]; linarith
          have hψ1 : ψ_x ξ = 1 := by
            change (ψ_x_bump ξ : ℂ) = 1
            rw [ψ_x_bump.one_of_mem_closedBall hmem]; simp
          rw [hψ1, one_mul]
    _ = v y r := (hv_repr y r).symm

private lemma lintegral_one_add_norm_rpow_lt_top {d : ℕ} (hd : 1 ≤ d) :
    ∫⁻ u : Space d, ENNReal.ofReal ((1 + ‖u‖) ^ (-((d + 1 : ℕ) : ℝ))) < ⊤ := by
  have hcov : (Set.univ : Set (Space d)) ⊆
      ⋃ k : ℕ, Metric.closedBall (0 : Space d) ((k : ℝ) + 1) \
        Metric.ball (0 : Space d) (k : ℝ) := by
    intro u _
    refine mem_iUnion.mpr ⟨Nat.floor ‖u‖, ?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right]
      exact (Nat.lt_floor_add_one ‖u‖).le
    · rw [Metric.mem_ball, dist_zero_right, not_lt]
      exact Nat.floor_le (norm_nonneg u)
  let A : ℕ → Set (Space d) := fun k =>
    Metric.closedBall (0 : Space d) ((k : ℝ) + 1) \ Metric.ball (0 : Space d) (k : ℝ)
  have hsum_le : ∫⁻ u : Space d, ENNReal.ofReal ((1 + ‖u‖) ^ (-((d + 1 : ℕ) : ℝ))) ≤
      (ENNReal.ofReal ((2 : ℝ) ^ (d + 1) * (d : ℝ)) * volume (Metric.closedBall (0 : Space d) 1)) *
        ∑' k : ℕ, ENNReal.ofReal (((k + 1 : ℝ) * (k + 2 : ℝ))⁻¹) := by
    calc ∫⁻ u : Space d, ENNReal.ofReal ((1 + ‖u‖) ^ (-((d + 1 : ℕ) : ℝ)))
        = ∫⁻ u in Set.univ, ENNReal.ofReal ((1 + ‖u‖) ^ (-((d + 1 : ℕ) : ℝ))) :=
          (setLIntegral_univ _).symm
      _ ≤ ∫⁻ u in ⋃ k : ℕ, A k, ENNReal.ofReal ((1 + ‖u‖) ^ (-((d + 1 : ℕ) : ℝ))) :=
          lintegral_mono_set hcov
      _ ≤ ∑' k : ℕ, ∫⁻ u in A k, ENNReal.ofReal ((1 + ‖u‖) ^ (-((d + 1 : ℕ) : ℝ))) :=
          lintegral_iUnion_le _ _
      _ ≤ ∑' k : ℕ,
            (ENNReal.ofReal ((2 : ℝ) ^ (d + 1) * (d : ℝ)) * volume (Metric.closedBall (0 : Space d) 1)) *
              ENNReal.ofReal (((k + 1 : ℝ) * (k + 2 : ℝ))⁻¹) := by
          have hterm : ∀ k : ℕ,
              ∫⁻ u in A k, ENNReal.ofReal ((1 + ‖u‖) ^ (-((d + 1 : ℕ) : ℝ))) ≤
                (ENNReal.ofReal ((2 : ℝ) ^ (d + 1) * (d : ℝ)) * volume (Metric.closedBall (0 : Space d) 1)) *
                  ENNReal.ofReal (((k + 1 : ℝ) * (k + 2 : ℝ))⁻¹) := by
            intro k
            have hvol : volume (A k) ≤
                ENNReal.ofReal ((d : ℝ) * ((k : ℝ) + 1) ^ (d - 1)) *
                  volume (Metric.closedBall (0 : Space d) 1) := by
              have hsub : A k ⊆ Metric.closedBall (0 : Space d) ((k : ℝ) + 1) := diff_subset
              rcases eq_or_ne k 0 with rfl | hk
              · calc volume (A 0) ≤ volume (Metric.closedBall (0 : Space d) (((0 : ℕ) : ℝ) + 1)) := measure_mono hsub
                  _ = volume (Metric.closedBall (0 : Space d) 1) := by norm_num
                  _ ≤ ENNReal.ofReal ((d : ℝ) * (((0 : ℕ) : ℝ) + 1) ^ (d - 1)) *
                        volume (Metric.closedBall (0 : Space d) 1) := by
                      have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
                      conv_lhs => rw [← one_mul (volume (Metric.closedBall (0 : Space d) 1))]
                      refine mul_le_mul' ?_ le_rfl
                      rw [← ENNReal.ofReal_one]
                      refine ENNReal.ofReal_le_ofReal ?_
                      simp [hd1]
              · have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
                haveI : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
                have hsph : volume (Metric.sphere (0 : Space d) (k : ℝ)) = 0 :=
                  Measure.addHaar_sphere volume 0 (k : ℝ)
                have hcb_eq : volume (Metric.ball (0 : Space d) (k : ℝ)) =
                    volume (Metric.closedBall (0 : Space d) (k : ℝ)) := by
                  have hu : Metric.closedBall (0 : Space d) (k : ℝ) =
                      Metric.sphere (0 : Space d) (k : ℝ) ∪ Metric.ball (0 : Space d) (k : ℝ) := by
                    ext x; simp only [Metric.mem_closedBall, Metric.mem_ball, Metric.mem_sphere,
                      Set.mem_union, le_iff_lt_or_eq, or_comm]
                  rw [hu]
                  exact (le_antisymm ((measure_union_le _ _).trans (by rw [hsph, zero_add]))
                    (measure_mono Set.subset_union_right)).symm
                rw [measure_sdiff (Metric.ball_subset_closedBall.trans
                      (Metric.closedBall_subset_closedBall (by linarith)))
                    measurableSet_ball.nullMeasurableSet measure_ball_lt_top.ne]
                rw [hcb_eq, Measure.addHaar_closedBall volume 0 (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1),
                    Measure.addHaar_closedBall volume 0 hk_pos.le, finrank_euclideanSpace_fin,
                    ← ENNReal.sub_mul (fun _ _ => measure_ball_lt_top.ne),
                    ← ENNReal.ofReal_sub _ (by positivity)]
                have hcb1 : volume (Metric.ball (0 : Space d) 1) = volume (Metric.closedBall (0 : Space d) 1) := by
                  have hsph1 : volume (Metric.sphere (0 : Space d) 1) = 0 := Measure.addHaar_sphere volume 0 1
                  have hu1 : Metric.closedBall (0 : Space d) 1 =
                      Metric.sphere (0 : Space d) 1 ∪ Metric.ball (0 : Space d) 1 := by
                    ext x; simp only [Metric.mem_closedBall, Metric.mem_ball, Metric.mem_sphere,
                      Set.mem_union, le_iff_lt_or_eq, or_comm]
                  rw [hu1]
                  exact (le_antisymm ((measure_union_le _ _).trans (by rw [hsph1, zero_add]))
                    (measure_mono Set.subset_union_right)).symm
                rw [hcb1]
                refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
                -- `((k+1)^d - k^d) ≤ d * (k+1)^(d-1)` by induction on `d`
                have hpow_diff : ∀ n : ℕ, 1 ≤ n →
                    ((k : ℝ) + 1) ^ n - (k : ℝ) ^ n ≤ (n : ℝ) * ((k : ℝ) + 1) ^ (n - 1) := by
                  intro n hn
                  induction n with
                  | zero => omega
                  | succ m ihm =>
                    rcases eq_or_ne m 0 with rfl | hm
                    · simp
                    · have ih' := ihm (Nat.one_le_iff_ne_zero.mpr hm)
                      have hstep : ((k : ℝ) + 1) ^ (m + 1) - (k : ℝ) ^ (m + 1) =
                          ((k : ℝ) + 1) ^ m + (k : ℝ) * (((k : ℝ) + 1) ^ m - (k : ℝ) ^ m) := by
                        rw [pow_succ, pow_succ]; ring
                      have hmb : ((k : ℝ) + 1) * ((k : ℝ) + 1) ^ (m - 1) = ((k : ℝ) + 1) ^ m := by
                        conv_rhs => rw [show m = (m - 1) + 1 by omega, pow_succ]
                        ring
                      have hdiff_nn : 0 ≤ ((k : ℝ) + 1) ^ m - (k : ℝ) ^ m :=
                        sub_nonneg.mpr (pow_le_pow_left₀ hk_pos.le (by linarith) m)
                      have h1 : (k : ℝ) * (((k : ℝ) + 1) ^ m - (k : ℝ) ^ m) ≤
                          ((k : ℝ) + 1) * ((m : ℝ) * ((k : ℝ) + 1) ^ (m - 1)) := by
                        calc (k : ℝ) * (((k : ℝ) + 1) ^ m - (k : ℝ) ^ m)
                            ≤ ((k : ℝ) + 1) * (((k : ℝ) + 1) ^ m - (k : ℝ) ^ m) :=
                              mul_le_mul_of_nonneg_right (by linarith) hdiff_nn
                          _ ≤ ((k : ℝ) + 1) * ((m : ℝ) * ((k : ℝ) + 1) ^ (m - 1)) :=
                              mul_le_mul_of_nonneg_left ih' (by positivity)
                      rw [hstep, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
                      have h2 : ((k : ℝ) + 1) * ((m : ℝ) * ((k : ℝ) + 1) ^ (m - 1)) =
                          (m : ℝ) * ((k : ℝ) + 1) ^ m := by
                        calc ((k : ℝ) + 1) * ((m : ℝ) * ((k : ℝ) + 1) ^ (m - 1))
                            = (m : ℝ) * (((k : ℝ) + 1) * ((k : ℝ) + 1) ^ (m - 1)) := by ring
                          _ = (m : ℝ) * ((k : ℝ) + 1) ^ m := by rw [hmb]
                      linarith
                exact hpow_diff d hd
            have hA_meas : MeasurableSet (A k) :=
              measurableSet_closedBall.diff measurableSet_ball
            have hint : ∀ u ∈ A k,
                ENNReal.ofReal ((1 + ‖u‖) ^ (-((d + 1 : ℕ) : ℝ))) ≤
                  ENNReal.ofReal (((k : ℝ) + 1) ^ (-((d + 1 : ℕ) : ℝ))) := by
              intro u hu
              refine ENNReal.ofReal_le_ofReal ?_
              have hge : (k : ℝ) ≤ ‖u‖ := by
                have := hu.2
                rw [Metric.mem_ball, dist_zero_right, not_lt] at this
                exact this
              exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith)
                (neg_nonpos.mpr (Nat.cast_nonneg _))
            calc ∫⁻ u in A k, ENNReal.ofReal ((1 + ‖u‖) ^ (-((d + 1 : ℕ) : ℝ)))
                ≤ ∫⁻ _u in A k, ENNReal.ofReal (((k : ℝ) + 1) ^ (-((d + 1 : ℕ) : ℝ))) :=
                  setLIntegral_mono' hA_meas hint
              _ = ENNReal.ofReal (((k : ℝ) + 1) ^ (-((d + 1 : ℕ) : ℝ))) * volume (A k) := by simp
              _ ≤ ENNReal.ofReal (((k : ℝ) + 1) ^ (-((d + 1 : ℕ) : ℝ))) *
                    (ENNReal.ofReal ((d : ℝ) * ((k : ℝ) + 1) ^ (d - 1)) *
                      volume (Metric.closedBall (0 : Space d) 1)) :=
                  mul_le_mul' le_rfl hvol
              _ ≤ (ENNReal.ofReal ((2 : ℝ) ^ (d + 1) * (d : ℝ)) * volume (Metric.closedBall (0 : Space d) 1)) *
                    ENNReal.ofReal (((k + 1 : ℝ) * (k + 2 : ℝ))⁻¹) := by
                  rw [← mul_assoc, mul_right_comm (ENNReal.ofReal ((2 : ℝ) ^ (d + 1) * (d : ℝ))),
                      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
                  refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
                  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
                  have hcomb : ((k : ℝ) + 1) ^ (-((d + 1 : ℕ) : ℝ)) * ((k : ℝ) + 1) ^ (d - 1) =
                      ((k : ℝ) + 1) ^ (-(2 : ℝ)) := by
                    rw [← Real.rpow_natCast ((k : ℝ) + 1) (d - 1), ← Real.rpow_add hk1]
                    congr 1
                    have hcast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
                      rw [Nat.cast_sub hd]; simp
                    rw [hcast]; push_cast; ring
                  have hle2 : ((k : ℝ) + 1) ^ (-(2 : ℝ)) ≤ 2 * (((k + 1 : ℝ) * (k + 2 : ℝ))⁻¹) := by
                    rw [Real.rpow_neg hk1.le, Real.rpow_two]
                    have h1 : ((k : ℝ) + 2) ≤ 2 * ((k : ℝ) + 1) := by linarith
                    have h2 : ((k : ℝ) + 1) * ((k : ℝ) + 2) ≤ 2 * (((k : ℝ) + 1) ^ 2) := by nlinarith
                    rw [← one_div, show 2 * (((k : ℝ) + 1) * ((k : ℝ) + 2))⁻¹ = 2 / (((k : ℝ) + 1) * ((k : ℝ) + 2)) by ring,
                        div_le_div_iff₀ (by positivity) (by positivity)]
                    linarith
                  have h2pow : (2 : ℝ) ≤ (2 : ℝ) ^ (d + 1) := by
                    have hge2 : 1 ≤ d + 1 := by omega
                    calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
                      _ ≤ (2 : ℝ) ^ (d + 1) := pow_le_pow_right₀ (by norm_num) hge2
                  calc ((k : ℝ) + 1) ^ (-((d + 1 : ℕ) : ℝ)) * ((d : ℝ) * ((k : ℝ) + 1) ^ (d - 1))
                      = (d : ℝ) * (((k : ℝ) + 1) ^ (-((d + 1 : ℕ) : ℝ)) * ((k : ℝ) + 1) ^ (d - 1)) := by ring
                    _ = (d : ℝ) * ((k : ℝ) + 1) ^ (-(2 : ℝ)) := by rw [hcomb]
                    _ ≤ (d : ℝ) * (2 * ((k + 1 : ℝ) * (k + 2 : ℝ))⁻¹) := by gcongr
                    _ = 2 * (d : ℝ) * ((k + 1 : ℝ) * (k + 2 : ℝ))⁻¹ := by ring
                    _ ≤ (2 : ℝ) ^ (d + 1) * (d : ℝ) * ((k + 1 : ℝ) * (k + 2 : ℝ))⁻¹ := by gcongr
          rw [tsum_eq_iSup_sum, tsum_eq_iSup_sum]
          exact iSup_le fun s => le_iSup_of_le s (Finset.sum_le_sum fun k _ => hterm k)
      _ = (ENNReal.ofReal ((2 : ℝ) ^ (d + 1) * (d : ℝ)) * volume (Metric.closedBall (0 : Space d) 1)) *
            ∑' k : ℕ, ENNReal.ofReal (((k + 1 : ℝ) * (k + 2 : ℝ))⁻¹) := ENNReal.tsum_mul_left
  have htsum_le1 : (∑' k : ℕ, ENNReal.ofReal (((k + 1 : ℝ) * (k + 2 : ℝ))⁻¹)) ≤ 1 := by
    refine ENNReal.tsum_le_of_sum_range_le fun n => ?_
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
    refine ENNReal.ofReal_le_one.mpr ?_
    have hsplit : ∀ k : ℕ, ((k + 1 : ℝ) * (k + 2 : ℝ))⁻¹ =
        ((k + 1 : ℝ))⁻¹ - (((k + 1 : ℕ) + 1 : ℝ))⁻¹ := by
      intro k; push_cast
      have h1 : (k : ℝ) + 1 ≠ 0 := by positivity
      have h2 : (k : ℝ) + 1 + 1 ≠ 0 := by positivity
      rw [show (k : ℝ) + 2 = (k : ℝ) + 1 + 1 by ring]; field_simp; ring
    simp_rw [hsplit]
    have htel := Finset.sum_range_sub' (fun k : ℕ => ((k + 1 : ℝ))⁻¹) n
    have htel' : ∑ k ∈ Finset.range n, (((k : ℝ) + 1)⁻¹ - (((k + 1 : ℕ) : ℝ) + 1)⁻¹) =
        1 - ((n : ℝ) + 1)⁻¹ := by simpa using htel
    rw [htel']
    have : 0 ≤ ((n : ℝ) + 1)⁻¹ := by positivity
    linarith
  calc ∫⁻ u : Space d, ENNReal.ofReal ((1 + ‖u‖) ^ (-((d + 1 : ℕ) : ℝ)))
      ≤ (ENNReal.ofReal ((2 : ℝ) ^ (d + 1) * (d : ℝ)) * volume (Metric.closedBall (0 : Space d) 1)) * 1 :=
        hsum_le.trans (mul_le_mul' le_rfl htsum_le1)
    _ < ⊤ := by
        rw [mul_one]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_closedBall_lt_top

private lemma lintegral_one_add_abs_sq_lt_top :
    ∫⁻ t : ℝ, ENNReal.ofReal ((1 + |t|) ^ (-(2 : ℝ))) < ⊤ := by
  have hcov : (Set.univ : Set ℝ) ⊆ ⋃ k : ℕ, {t : ℝ | (k : ℝ) ≤ |t| ∧ |t| ≤ (k : ℝ) + 1} := by
    intro t _
    refine mem_iUnion.mpr ⟨Nat.floor |t|, Nat.floor_le (abs_nonneg t), (Nat.lt_floor_add_one |t|).le⟩
  let A : ℕ → Set ℝ := fun k => {t : ℝ | (k : ℝ) ≤ |t| ∧ |t| ≤ (k : ℝ) + 1}
  have hle : ∫⁻ t : ℝ, ENNReal.ofReal ((1 + |t|) ^ (-(2 : ℝ))) ≤
      ENNReal.ofReal 4 * ∑' k : ℕ, ENNReal.ofReal (((k + 1 : ℝ) * (k + 2 : ℝ))⁻¹) := by
    calc ∫⁻ t : ℝ, ENNReal.ofReal ((1 + |t|) ^ (-(2 : ℝ)))
        = ∫⁻ t in Set.univ, ENNReal.ofReal ((1 + |t|) ^ (-(2 : ℝ))) := (setLIntegral_univ _).symm
      _ ≤ ∫⁻ t in ⋃ k : ℕ, A k, ENNReal.ofReal ((1 + |t|) ^ (-(2 : ℝ))) := lintegral_mono_set hcov
      _ ≤ ∑' k : ℕ, ∫⁻ t in A k, ENNReal.ofReal ((1 + |t|) ^ (-(2 : ℝ))) := lintegral_iUnion_le _ _
      _ ≤ ∑' k : ℕ, ENNReal.ofReal 4 * ENNReal.ofReal (((k + 1 : ℝ) * (k + 2 : ℝ))⁻¹) := by
          have hterm : ∀ k : ℕ, ∫⁻ t in A k, ENNReal.ofReal ((1 + |t|) ^ (-(2 : ℝ))) ≤
              ENNReal.ofReal 4 * ENNReal.ofReal (((k + 1 : ℝ) * (k + 2 : ℝ))⁻¹) := by
            intro k
            have hA_meas : MeasurableSet (A k) :=
              (isClosed_le continuous_const continuous_abs).measurableSet.inter
                (isClosed_le continuous_abs continuous_const).measurableSet
            have hA_sub : A k ⊆ Icc (k : ℝ) ((k : ℝ) + 1) ∪ Icc (-((k : ℝ) + 1)) (-(k : ℝ)) := by
              intro t ht
              simp only [A, Set.mem_setOf_eq] at ht
              rcases le_total 0 t with h | h
              · left; rw [abs_of_nonneg h] at ht; exact ht
              · right; rw [abs_of_nonpos h] at ht; exact ⟨by linarith, by linarith⟩
            have hvol : volume (A k) ≤ ENNReal.ofReal 2 := by
              calc volume (A k)
                  ≤ volume (Icc (k : ℝ) ((k : ℝ) + 1)) + volume (Icc (-((k : ℝ) + 1)) (-(k : ℝ))) :=
                    (measure_mono hA_sub).trans (measure_union_le _ _)
                _ = ENNReal.ofReal 1 + ENNReal.ofReal 1 := by
                    simp [Real.volume_Icc]
                _ = ENNReal.ofReal 2 := by rw [← ENNReal.ofReal_add zero_le_one zero_le_one]; norm_num
            have hint : ∀ t ∈ A k, ENNReal.ofReal ((1 + |t|) ^ (-(2 : ℝ))) ≤
                ENNReal.ofReal (((k : ℝ) + 1) ^ (-(2 : ℝ))) := fun t ht =>
              ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith [ht.1]) (by norm_num))
            calc ∫⁻ t in A k, ENNReal.ofReal ((1 + |t|) ^ (-(2 : ℝ)))
                ≤ ENNReal.ofReal (((k : ℝ) + 1) ^ (-(2 : ℝ))) * volume (A k) := by
                  simpa using setLIntegral_mono' hA_meas hint
              _ ≤ ENNReal.ofReal (((k : ℝ) + 1) ^ (-(2 : ℝ))) * ENNReal.ofReal 2 :=
                  mul_le_mul' le_rfl hvol
              _ ≤ ENNReal.ofReal 4 * ENNReal.ofReal (((k + 1 : ℝ) * (k + 2 : ℝ))⁻¹) := by
                  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
                  refine ENNReal.ofReal_le_ofReal ?_
                  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
                  rw [Real.rpow_neg hk1.le, Real.rpow_two]
                  have h1 : ((k : ℝ) + 1) * ((k : ℝ) + 2) ≤ 2 * (((k : ℝ) + 1) ^ 2) := by nlinarith
                  rw [show (((k : ℝ) + 1) ^ 2)⁻¹ * 2 = 2 / ((k : ℝ) + 1) ^ 2 by ring,
                      show 4 * (((k : ℝ) + 1) * ((k : ℝ) + 2))⁻¹ = 4 / (((k : ℝ) + 1) * ((k : ℝ) + 2)) by ring,
                      div_le_div_iff₀ (by positivity) (by positivity)]
                  linarith
          rw [tsum_eq_iSup_sum, tsum_eq_iSup_sum]
          exact iSup_le fun s => le_iSup_of_le s (Finset.sum_le_sum fun k _ => hterm k)
      _ = ENNReal.ofReal 4 * ∑' k : ℕ, ENNReal.ofReal (((k + 1 : ℝ) * (k + 2 : ℝ))⁻¹) := ENNReal.tsum_mul_left
  have htsum_le1 : (∑' k : ℕ, ENNReal.ofReal (((k + 1 : ℝ) * (k + 2 : ℝ))⁻¹)) ≤ 1 := by
    refine ENNReal.tsum_le_of_sum_range_le fun n => ?_
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
    refine ENNReal.ofReal_le_one.mpr ?_
    have hsplit : ∀ k : ℕ, ((k + 1 : ℝ) * (k + 2 : ℝ))⁻¹ =
        ((k + 1 : ℝ))⁻¹ - (((k + 1 : ℕ) + 1 : ℝ))⁻¹ := by
      intro k; push_cast
      have h1 : (k : ℝ) + 1 ≠ 0 := by positivity
      have h2 : (k : ℝ) + 1 + 1 ≠ 0 := by positivity
      rw [show (k : ℝ) + 2 = (k : ℝ) + 1 + 1 by ring]; field_simp; ring
    simp_rw [hsplit]
    have htel := Finset.sum_range_sub' (fun k : ℕ => ((k + 1 : ℝ))⁻¹) n
    have htel' : ∑ k ∈ Finset.range n, (((k : ℝ) + 1)⁻¹ - (((k + 1 : ℕ) : ℝ) + 1)⁻¹) =
        1 - ((n : ℝ) + 1)⁻¹ := by simpa using htel
    rw [htel']
    have : 0 ≤ ((n : ℝ) + 1)⁻¹ := by positivity
    linarith
  exact (hle.trans (mul_le_mul' le_rfl htsum_le1)).trans_lt (by simpa using ENNReal.ofReal_lt_top (r := 4))

private lemma schwartz_decay_rpow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Φ : 𝓢(E, ℂ)) (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : E, ‖Φ u‖ ≤ C * (1 + ‖u‖) ^ (-(N : ℝ)) := by
  obtain ⟨C0, hC0⟩ := Φ.decay' 0 0
  obtain ⟨CN, hCN⟩ := Φ.decay' N 0
  set M : ℝ := max (max C0 CN) 1
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨2 ^ (N + 1) * M, by positivity, fun u => ?_⟩
  have h0 := hC0 u
  have hN := hCN u
  simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at h0 hN
  change ‖Φ u‖ ≤ C0 at h0
  change ‖u‖ ^ N * ‖Φ u‖ ≤ CN at hN
  have hC0_le : C0 ≤ M := (le_max_left _ _).trans (le_max_left _ _)
  have hCN_le : CN ≤ M := (le_max_right _ _).trans (le_max_left _ _)
  have hbin : (1 + ‖u‖) ^ N ≤ 2 ^ N * (1 + ‖u‖ ^ N) := by
    rcases le_total ‖u‖ 1 with hle | hge
    · calc (1 + ‖u‖) ^ N ≤ (2 : ℝ) ^ N := pow_le_pow_left₀ (by positivity) (by linarith) N
        _ ≤ 2 ^ N * (1 + ‖u‖ ^ N) := by
          have : 0 ≤ ‖u‖ ^ N := by positivity
          nlinarith [pow_nonneg (show (0 : ℝ) ≤ 2 by norm_num) N]
    · calc (1 + ‖u‖) ^ N ≤ (2 * ‖u‖) ^ N := pow_le_pow_left₀ (by positivity) (by linarith) N
        _ = 2 ^ N * ‖u‖ ^ N := mul_pow _ _ _
        _ ≤ 2 ^ N * (1 + ‖u‖ ^ N) := by
          nlinarith [pow_nonneg (show (0 : ℝ) ≤ 2 by norm_num) N]
  have hprod : (1 + ‖u‖) ^ N * ‖Φ u‖ ≤ 2 ^ (N + 1) * M := by
    calc (1 + ‖u‖) ^ N * ‖Φ u‖
        ≤ 2 ^ N * (1 + ‖u‖ ^ N) * ‖Φ u‖ :=
          mul_le_mul_of_nonneg_right hbin (norm_nonneg _)
      _ = 2 ^ N * (‖Φ u‖ + ‖u‖ ^ N * ‖Φ u‖) := by ring
      _ ≤ 2 ^ N * (M + M) := by
          have : 0 ≤ (2 : ℝ) ^ N := by positivity
          nlinarith
      _ = 2 ^ (N + 1) * M := by rw [pow_succ]; ring
  rw [Real.rpow_neg (by positivity), Real.rpow_natCast, ← div_eq_mul_inv,
      le_div_iff₀ (by positivity), mul_comm]
  exact hprod

/-- `1`-separated packing sum of a product Schwartz kernel `‖Φ_x(P.1 - y')‖ * ‖Φ_r(P.2 - r')‖`
is uniformly bounded independently of `Pset` and `(y', r')`. -/
private lemma schwartz_product_separated_sum_le {d : ℕ} (hd : 3 ≤ d)
    (Φ_x : 𝓢(Space d, ℂ)) (Φ_r : 𝓢(ℝ, ℂ)) :
    ∃ C_pack : ℝ, 0 < C_pack ∧
      ∀ (Pset : Finset (Param d)), IsParamSeparated 1 Pset →
        ∀ (y' : Space d) (r' : ℝ),
          ∑ P ∈ Pset, ‖Φ_x (P.1 - y')‖ * ‖Φ_r (P.2 - r')‖ ≤ C_pack := by
  obtain ⟨Cx, hCx_pos, hCx⟩ := schwartz_decay_rpow Φ_x (d + 1)
  obtain ⟨Cr, hCr_pos, hCr⟩ := schwartz_decay_rpow Φ_r 2
  set Ix : ℝ≥0∞ := ∫⁻ u : Space d, ENNReal.ofReal ((1 + ‖u‖) ^ (-((d + 1 : ℕ) : ℝ)))
  set Ir : ℝ≥0∞ := ∫⁻ t : ℝ, ENNReal.ofReal ((1 + |t|) ^ (-(2 : ℝ)))
  have hIx_lt : Ix < ⊤ := lintegral_one_add_norm_rpow_lt_top (by omega)
  have hIr_lt : Ir < ⊤ := lintegral_one_add_abs_sq_lt_top
  set v0 : ℝ≥0∞ := volume (Metric.ball (0 : Space d) (1 / 4)) * volume (Metric.ball (0 : ℝ) (1 / 4))
  have hv0_pos : 0 < v0 :=
    ENNReal.mul_pos (Metric.measure_ball_pos volume 0 (by norm_num)).ne'
      (Metric.measure_ball_pos volume 0 (by norm_num)).ne'
  have hv0_lt : v0 < ⊤ := ENNReal.mul_lt_top measure_ball_lt_top measure_ball_lt_top
  set C_pack : ℝ :=
    Cx * Cr * 2 ^ (d + 3) * (Ix.toReal * Ir.toReal) / v0.toReal + 1
  have hCpack_pos : 0 < C_pack := by
    have hv0_r : 0 < v0.toReal := ENNReal.toReal_pos hv0_pos.ne' hv0_lt.ne
    have : 0 ≤ Cx * Cr * 2 ^ (d + 3) * (Ix.toReal * Ir.toReal) / v0.toReal := by positivity
    linarith
  refine ⟨C_pack, hCpack_pos, fun Pset hsep y' r' => ?_⟩
  let U : Param d → Set (Space d × ℝ) := fun P =>
    Metric.ball P.1 (1 / 4) ×ˢ Metric.ball P.2 (1 / 4)
  have hU_disj : Set.PairwiseDisjoint (Pset : Set (Param d)) U := by
    intro P hP Q hQ hne
    rw [Function.onFun, Set.disjoint_left]
    rintro ⟨z, s⟩ ⟨hzP, hsP⟩ ⟨hzQ, hsQ⟩
    rw [Metric.mem_ball, dist_eq_norm] at hzP hzQ hsP hsQ
    have h1 : ‖P.1 - Q.1‖ < 1 / 2 := by
      calc ‖P.1 - Q.1‖ = ‖(P.1 - z) + (z - Q.1)‖ := by congr 1; abel
        _ ≤ ‖P.1 - z‖ + ‖z - Q.1‖ := norm_add_le _ _
        _ = ‖z - P.1‖ + ‖z - Q.1‖ := by rw [norm_sub_rev]
        _ < 1 / 4 + 1 / 4 := add_lt_add hzP hzQ
        _ = 1 / 2 := by norm_num
    have h2 : |P.2 - Q.2| < 1 / 2 := by
      have hsP' : |s - P.2| < 1 / 4 := by simpa [Real.norm_eq_abs] using hsP
      have hsQ' : |s - Q.2| < 1 / 4 := by simpa [Real.norm_eq_abs] using hsQ
      have htri : |P.2 - Q.2| ≤ |P.2 - s| + |s - Q.2| := by
        simpa [sub_add_sub_cancel] using abs_add_le (P.2 - s) (s - Q.2)
      rw [abs_sub_comm P.2 s] at htri
      linarith
    have hsep_PQ : 1 ≤ euclidParamNorm (P - Q) := hsep P hP Q hQ hne
    unfold euclidParamNorm at hsep_PQ
    have hsq : 1 ≤ ‖(P - Q).1‖ ^ 2 + (P - Q).2 ^ 2 := by
      have := Real.le_sqrt (by norm_num) (by positivity : 0 ≤ ‖(P - Q).1‖ ^ 2 + (P - Q).2 ^ 2) |>.mp hsep_PQ
      linarith
    have hlt1 : ‖P.1 - Q.1‖ ^ 2 + (P.2 - Q.2) ^ 2 < 1 := by
      have h1sq : ‖P.1 - Q.1‖ ^ 2 < (1 / 2) ^ 2 := sq_lt_sq' (by linarith [norm_nonneg (P.1 - Q.1)]) h1
      have h2sq : (P.2 - Q.2) ^ 2 < (1 / 2) ^ 2 := by
        rw [← sq_abs]; exact sq_lt_sq' (by linarith [abs_nonneg (P.2 - Q.2)]) h2
      linarith
    exact not_lt_of_ge hsq hlt1
  let W : Space d × ℝ → ℝ≥0∞ := fun p =>
    ENNReal.ofReal ((1 + ‖p.1 - y'‖) ^ (-((d + 1 : ℕ) : ℝ)) * (1 + |p.2 - r'|) ^ (-(2 : ℝ)))
  have hterm : ∀ P ∈ Pset,
      v0 * ENNReal.ofReal ((1 + ‖P.1 - y'‖) ^ (-((d + 1 : ℕ) : ℝ)) * (1 + |P.2 - r'|) ^ (-(2 : ℝ))) ≤
        ENNReal.ofReal (2 ^ (d + 3)) * ∫⁻ p in U P, W p ∂(volume.prod volume) := by
    intro P _
    have hvolP : (volume.prod volume) (U P) = v0 := by
      rw [Measure.prod_prod]
      have h1 : volume (Metric.ball P.1 (1 / 4)) = volume (Metric.ball (0 : Space d) (1 / 4)) := by
        have hv : (fun x : Space d => P.1 + x) ⁻¹' Metric.ball P.1 (1 / 4) = Metric.ball 0 (1 / 4) := by
          ext x; simp [Metric.mem_ball, dist_eq_norm]
        rw [← hv, measure_preimage_add]
      have h2 : volume (Metric.ball P.2 (1 / 4)) = volume (Metric.ball (0 : ℝ) (1 / 4)) := by
        simp [Real.volume_ball]
      rw [h1, h2]
    have hpt : ∀ p ∈ U P,
        ENNReal.ofReal ((1 + ‖P.1 - y'‖) ^ (-((d + 1 : ℕ) : ℝ)) * (1 + |P.2 - r'|) ^ (-(2 : ℝ))) ≤
          ENNReal.ofReal (2 ^ (d + 3)) * W p := by
      rintro ⟨z, s⟩ ⟨hz, hs⟩
      rw [Metric.mem_ball, dist_eq_norm] at hz hs
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hx_le : 1 + ‖z - y'‖ ≤ 2 * (1 + ‖P.1 - y'‖) := by
        have htri : ‖z - y'‖ ≤ ‖z - P.1‖ + ‖P.1 - y'‖ := by
          simpa [sub_add_sub_cancel] using norm_add_le (z - P.1) (P.1 - y')
        linarith [norm_nonneg (P.1 - y')]
      have hr_le : 1 + |s - r'| ≤ 2 * (1 + |P.2 - r'|) := by
        have hs' : |s - P.2| < 1 / 4 := by simpa [Real.norm_eq_abs] using hs
        have htri : |s - r'| ≤ |s - P.2| + |P.2 - r'| := by
          simpa [sub_add_sub_cancel] using abs_add_le (s - P.2) (P.2 - r')
        linarith [abs_nonneg (P.2 - r')]
      have h1 : (1 + ‖P.1 - y'‖) ^ (-((d + 1 : ℕ) : ℝ)) ≤
          2 ^ (d + 1) * (1 + ‖z - y'‖) ^ (-((d + 1 : ℕ) : ℝ)) := by
        have hpos : 0 < 1 + ‖z - y'‖ := by positivity
        have hpow := Real.rpow_le_rpow_of_nonpos hpos hx_le (neg_nonpos.mpr (Nat.cast_nonneg (d + 1)))
        rw [Real.mul_rpow (by norm_num) (by positivity),
            Real.rpow_neg (by norm_num), Real.rpow_natCast] at hpow
        have h2p : (0 : ℝ) < 2 ^ (d + 1) := by positivity
        have hmul := mul_le_mul_of_nonneg_left hpow h2p.le
        have hcancel : (2 : ℝ) ^ (d + 1) * (((2 : ℝ) ^ (d + 1))⁻¹ * (1 + ‖P.1 - y'‖) ^ (-((d + 1 : ℕ) : ℝ))) =
            (1 + ‖P.1 - y'‖) ^ (-((d + 1 : ℕ) : ℝ)) := by
          rw [← mul_assoc, mul_inv_cancel₀ h2p.ne', one_mul]
        linarith
      have h2 : (1 + |P.2 - r'|) ^ (-(2 : ℝ)) ≤ 2 ^ 2 * (1 + |s - r'|) ^ (-(2 : ℝ)) := by
        have hpos : 0 < 1 + |s - r'| := by positivity
        have hpow := Real.rpow_le_rpow_of_nonpos hpos hr_le (by norm_num : -(2 : ℝ) ≤ 0)
        rw [Real.mul_rpow (by norm_num) (by positivity),
            Real.rpow_neg (by norm_num), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hpow
        nlinarith
      calc (1 + ‖P.1 - y'‖) ^ (-((d + 1 : ℕ) : ℝ)) * (1 + |P.2 - r'|) ^ (-(2 : ℝ))
          ≤ (2 ^ (d + 1) * (1 + ‖z - y'‖) ^ (-((d + 1 : ℕ) : ℝ))) *
              (2 ^ 2 * (1 + |s - r'|) ^ (-(2 : ℝ))) :=
            mul_le_mul h1 h2 (by positivity) (by positivity)
        _ = 2 ^ (d + 3) * ((1 + ‖z - y'‖) ^ (-((d + 1 : ℕ) : ℝ)) * (1 + |s - r'|) ^ (-(2 : ℝ))) := by
            rw [show d + 3 = (d + 1) + 2 by omega, pow_add]; ring
    have hU_meas : MeasurableSet (U P) := measurableSet_ball.prod measurableSet_ball
    have hW_meas : Measurable W := by
      have hc1 : Continuous (fun p : Space d × ℝ => 1 + ‖p.1 - y'‖) := by fun_prop
      have hc2 : Continuous (fun p : Space d × ℝ => 1 + |p.2 - r'|) := by fun_prop
      exact ENNReal.measurable_ofReal.comp
        ((hc1.measurable.pow_const _).mul (hc2.measurable.pow_const _))
    calc v0 * ENNReal.ofReal ((1 + ‖P.1 - y'‖) ^ (-((d + 1 : ℕ) : ℝ)) * (1 + |P.2 - r'|) ^ (-(2 : ℝ)))
        = ∫⁻ _p in U P, ENNReal.ofReal ((1 + ‖P.1 - y'‖) ^ (-((d + 1 : ℕ) : ℝ)) *
            (1 + |P.2 - r'|) ^ (-(2 : ℝ))) ∂(volume.prod volume) := by
          rw [setLIntegral_const, hvolP, mul_comm]
      _ ≤ ∫⁻ p in U P, ENNReal.ofReal (2 ^ (d + 3)) * W p ∂(volume.prod volume) :=
          setLIntegral_mono' hU_meas hpt
      _ = ENNReal.ofReal (2 ^ (d + 3)) * ∫⁻ p in U P, W p ∂(volume.prod volume) :=
          lintegral_const_mul _ hW_meas
  have hsum_enn :
      v0 * ENNReal.ofReal (∑ P ∈ Pset, (1 + ‖P.1 - y'‖) ^ (-((d + 1 : ℕ) : ℝ)) *
          (1 + |P.2 - r'|) ^ (-(2 : ℝ))) ≤
        ENNReal.ofReal (2 ^ (d + 3)) * (Ix * Ir) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity), Finset.mul_sum]
    calc ∑ P ∈ Pset, v0 * ENNReal.ofReal ((1 + ‖P.1 - y'‖) ^ (-((d + 1 : ℕ) : ℝ)) *
            (1 + |P.2 - r'|) ^ (-(2 : ℝ)))
        ≤ ∑ P ∈ Pset, ENNReal.ofReal (2 ^ (d + 3)) * ∫⁻ p in U P, W p ∂(volume.prod volume) :=
          Finset.sum_le_sum hterm
      _ = ENNReal.ofReal (2 ^ (d + 3)) * ∑ P ∈ Pset, ∫⁻ p in U P, W p ∂(volume.prod volume) := by
          rw [← Finset.mul_sum]
      _ = ENNReal.ofReal (2 ^ (d + 3)) *
            ∫⁻ p in ⋃ P ∈ Pset, U P, W p ∂(volume.prod volume) := by
          congr 1
          exact (lintegral_biUnion_finset hU_disj (fun P _ => measurableSet_ball.prod measurableSet_ball) W).symm
      _ ≤ ENNReal.ofReal (2 ^ (d + 3)) * ∫⁻ p, W p ∂(volume.prod volume) :=
          mul_le_mul' le_rfl (setLIntegral_le_lintegral _ _)
      _ = ENNReal.ofReal (2 ^ (d + 3)) * (Ix * Ir) := by
          congr 1
          have hW_meas : Measurable W := by
            have hc1 : Continuous (fun p : Space d × ℝ => 1 + ‖p.1 - y'‖) := by fun_prop
            have hc2 : Continuous (fun p : Space d × ℝ => 1 + |p.2 - r'|) := by fun_prop
            exact ENNReal.measurable_ofReal.comp
              ((hc1.measurable.pow_const _).mul (hc2.measurable.pow_const _))
          rw [lintegral_prod _ hW_meas.aemeasurable]
          have hsplit : ∀ z : Space d,
              ∫⁻ s : ℝ, W (z, s) =
                ENNReal.ofReal ((1 + ‖z - y'‖) ^ (-((d + 1 : ℕ) : ℝ))) * Ir := by
            intro z
            have h1 : ∀ s : ℝ, W (z, s) =
                ENNReal.ofReal ((1 + ‖z - y'‖) ^ (-((d + 1 : ℕ) : ℝ))) *
                  ENNReal.ofReal ((1 + |s - r'|) ^ (-(2 : ℝ))) := fun s => by
              dsimp only [W]; rw [ENNReal.ofReal_mul (by positivity)]
            simp_rw [h1]
            rw [lintegral_const_mul _ (by fun_prop)]
            congr 1
            exact lintegral_sub_right_eq_self (fun t : ℝ => ENNReal.ofReal ((1 + |t|) ^ (-(2 : ℝ)))) r'
          simp_rw [hsplit]
          rw [lintegral_mul_const _ (by fun_prop)]
          congr 1
          exact lintegral_sub_right_eq_self (fun u : Space d => ENNReal.ofReal ((1 + ‖u‖) ^ (-((d + 1 : ℕ) : ℝ)))) y'
  have hsum_real :
      ∑ P ∈ Pset, (1 + ‖P.1 - y'‖) ^ (-((d + 1 : ℕ) : ℝ)) * (1 + |P.2 - r'|) ^ (-(2 : ℝ)) ≤
        2 ^ (d + 3) * (Ix.toReal * Ir.toReal) / v0.toReal := by
    have hv0_r : 0 < v0.toReal := ENNReal.toReal_pos hv0_pos.ne' hv0_lt.ne
    have hto := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top hIx_lt.ne hIr_lt.ne)) hsum_enn
    have hL_to : (v0 * ENNReal.ofReal (∑ P ∈ Pset, (1 + ‖P.1 - y'‖) ^ (-((d + 1 : ℕ) : ℝ)) *
        (1 + |P.2 - r'|) ^ (-(2 : ℝ)))).toReal =
        v0.toReal * ∑ P ∈ Pset, (1 + ‖P.1 - y'‖) ^ (-((d + 1 : ℕ) : ℝ)) * (1 + |P.2 - r'|) ^ (-(2 : ℝ)) := by
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ => by positivity)]
    have hR_to : (ENNReal.ofReal (2 ^ (d + 3)) * (Ix * Ir)).toReal = 2 ^ (d + 3) * (Ix.toReal * Ir.toReal) := by
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_mul]
    rw [hL_to, hR_to] at hto
    exact (le_div_iff₀ hv0_r).mpr (by linarith)
  calc ∑ P ∈ Pset, ‖Φ_x (P.1 - y')‖ * ‖Φ_r (P.2 - r')‖
      ≤ ∑ P ∈ Pset, (Cx * (1 + ‖P.1 - y'‖) ^ (-((d + 1 : ℕ) : ℝ))) *
          (Cr * (1 + |P.2 - r'|) ^ (-(2 : ℝ))) :=
        Finset.sum_le_sum fun P _ => mul_le_mul (hCx _) (hCr _) (norm_nonneg _) (by positivity)
    _ = Cx * Cr * ∑ P ∈ Pset, (1 + ‖P.1 - y'‖) ^ (-((d + 1 : ℕ) : ℝ)) *
          (1 + |P.2 - r'|) ^ (-(2 : ℝ)) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ Cx * Cr * (2 ^ (d + 3) * (Ix.toReal * Ir.toReal) / v0.toReal) :=
        mul_le_mul_of_nonneg_left hsum_real (by positivity)
    _ ≤ C_pack := by
        dsimp only [C_pack]
        have heq : Cx * Cr * (2 ^ (d + 3) * (Ix.toReal * Ir.toReal) / v0.toReal) =
            Cx * Cr * 2 ^ (d + 3) * (Ix.toReal * Ir.toReal) / v0.toReal := by ring
        linarith

/-! ### 5. Uniform `L^1` Kernel Bound on `[-2, 2]` via Multivariate IBP -/

/-- One-step multivariate integration by parts along coordinate `i : Fin d`:
`(2π i z_i) * ∫ ξ, f ξ * ePhase (inner z ξ) = - ∫ ξ, fderiv ℝ f ξ (e_i) * ePhase (inner z ξ)`. -/
private lemma ibp_coord_one {d : ℕ} (i : Fin d)
    (f : Space d → ℂ) (hf_cd : ContDiff ℝ (∞ : WithTop ℕ∞) f) (hf_cs : HasCompactSupport f)
    (z : Space d) :
    (2 * Real.pi * Complex.I * (z i : ℂ)) * (∫ ξ : Space d, f ξ * ePhase (inner ℝ z ξ)) =
      -(∫ ξ : Space d, fderiv ℝ f ξ (EuclideanSpace.single i 1) * ePhase (inner ℝ z ξ)) := by
  let ei : Space d := EuclideanSpace.single i (1 : ℝ)
  let F : ℝ → Space d → ℂ := fun t ξ => f (ξ + t • ei) * ePhase (inner ℝ z ξ)
  let F' : ℝ → Space d → ℂ := fun t ξ => fderiv ℝ f (ξ + t • ei) ei * ePhase (inner ℝ z ξ)
  have hF_cd : ContDiff ℝ (∞ : WithTop ℕ∞) (fun p : ℝ × Space d => f (p.2 + p.1 • ei)) :=
    hf_cd.comp (contDiff_snd.add (contDiff_fst.smul contDiff_const))
  obtain ⟨B, hBpos, hB⟩ := (hf_cs.isBounded.subset subset_rfl).exists_pos_norm_le
  -- Bound `‖F' t ξ‖` uniformly for `t ∈ (-1, 1)` on the compact ball `closedBall 0 (B + 2)`
  have hderiv_cont : Continuous (fun p : ℝ × Space d => fderiv ℝ f (p.2 + p.1 • ei) ei) := by
    have hfd : ContDiff ℝ (∞ : WithTop ℕ∞) (fun ξ => fderiv ℝ f ξ ei) :=
      (hf_cd.fderiv_right (by simp : ((∞ : WithTop ℕ∞) : WithTop ℕ∞) + 1 ≤ (∞ : WithTop ℕ∞))).clm_apply contDiff_const
    exact hfd.continuous.comp (continuous_snd.add (continuous_fst.smul continuous_const))
  have hcomp : IsCompact (Icc (-1 : ℝ) 1 ×ˢ Metric.closedBall (0 : Space d) (B + 2)) :=
    isCompact_Icc.prod (isCompact_closedBall _ _)
  obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn hderiv_cont.continuousOn
  let bound : Space d → ℝ :=
    Set.indicator (Metric.closedBall (0 : Space d) (B + 2)) (fun _ => max M 0)
  have hbound_int : Integrable bound volume :=
    (integrableOn_const (hs := measure_closedBall_lt_top.ne)).integrable_indicator measurableSet_closedBall
  have hph_z_cont : Continuous (fun ξ : Space d => ePhase (inner ℝ z ξ)) := by
    unfold ePhase; fun_prop
  have hderiv_at : HasDerivAt (fun t : ℝ => ∫ ξ : Space d, F t ξ) (∫ ξ : Space d, F' 0 ξ) 0 := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F')
      (bound := bound) (s := Metric.ball (0 : ℝ) 1) (Metric.ball_mem_nhds 0 zero_lt_one)
      ?_ ?_ ?_ ?_ hbound_int ?_).2
    · refine Eventually.of_forall fun t => ?_
      have hcont : Continuous (F t) :=
        (hf_cd.continuous.comp (continuous_id.add continuous_const)).mul hph_z_cont
      exact hcont.aestronglyMeasurable
    · have hcont : Continuous (F 0) := by
        simp only [F, zero_smul, add_zero]
        exact hf_cd.continuous.mul hph_z_cont
      have hcs : HasCompactSupport (F 0) := by
        simp only [F, zero_smul, add_zero]
        exact hf_cs.mul_right
      exact hcont.integrable_of_hasCompactSupport hcs
    · have hcont : Continuous (F' 0) := by
        have h0 : Continuous (fun ξ : Space d => fderiv ℝ f ξ ei) :=
          (hderiv_cont.comp ((continuous_const (y := (0 : ℝ))).prodMk continuous_id)).congr
            (fun ξ => by simp)
        change Continuous (fun ξ : Space d => fderiv ℝ f (ξ + (0 : ℝ) • ei) ei * ePhase (inner ℝ z ξ))
        simp only [zero_smul, add_zero]
        exact h0.mul hph_z_cont
      exact hcont.aestronglyMeasurable
    · refine Eventually.of_forall fun ξ t ht => ?_
      have ht_abs : |t| < 1 := by simpa [Metric.mem_ball, dist_zero_right] using ht
      have ht_Icc : t ∈ Icc (-1 : ℝ) 1 := abs_le.mp ht_abs.le
      rw [norm_mul, norm_ePhase_ss, mul_one]
      dsimp only [bound]
      by_cases hξ : ξ ∈ Metric.closedBall (0 : Space d) (B + 2)
      · rw [Set.indicator_of_mem hξ]
        exact (hM (t, ξ) ⟨ht_Icc, hξ⟩).trans (le_max_left _ _)
      · rw [Set.indicator_of_notMem hξ]
        have hnot : ξ + t • ei ∉ tsupport f := by
          intro hmem
          have hle : ‖ξ + t • ei‖ ≤ B := hB _ hmem
          have hei : ‖ei‖ = 1 := by simp [ei]
          have htri : ‖ξ‖ ≤ ‖ξ + t • ei‖ + ‖t • ei‖ := by
            have := norm_sub_le (ξ + t • ei) (t • ei)
            simpa using this
          rw [norm_smul, hei, mul_one, Real.norm_eq_abs] at htri
          apply hξ
          rw [Metric.mem_closedBall, dist_zero_right]
          linarith
        have h0 : fderiv ℝ f (ξ + t • ei) = 0 := by
          have hEv : f =ᶠ[nhds (ξ + t • ei)] (fun _ => (0 : ℂ)) := notMem_tsupport_iff_eventuallyEq.mp hnot
          rw [hEv.fderiv_eq, fderiv_const_apply]
        simp [h0]
    · refine Eventually.of_forall fun ξ t _ => ?_
      have h1 : HasDerivAt (fun s : ℝ => ξ + s • ei) ei t := by
        simpa using (hasDerivAt_id t).smul_const ei |>.const_add ξ
      have h2 : HasDerivAt (fun s : ℝ => f (ξ + s • ei)) (fderiv ℝ f (ξ + t • ei) ei) t :=
        ((hf_cd.differentiable (by simp)).differentiableAt.hasFDerivAt).comp_hasDerivAt t h1
      exact h2.mul_const _
  -- Translation invariance: `ePhase (t * z i) * ∫ ξ, F t ξ = ∫ ξ, F 0 ξ`
  have hconst : ∀ t : ℝ, ePhase (t * z i) * (∫ ξ : Space d, F t ξ) = ∫ ξ : Space d, F 0 ξ := by
    intro t
    rw [← integral_const_mul]
    simp only [F, zero_smul, add_zero]
    have hsub := MeasureTheory.integral_add_right_eq_self (μ := volume)
      (fun ξ : Space d => f ξ * ePhase (inner ℝ z ξ)) (t • ei)
    rw [← hsub]
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    have hinner : inner ℝ z (ξ + t • ei) = inner ℝ z ξ + t * z i := by
      rw [inner_add_right, inner_smul_right]
      have : inner ℝ z ei = z i := by
        simp [ei, EuclideanSpace.inner_single_right]
      rw [this]
    dsimp only
    rw [hinner, ePhase_add_ss]
    ring
  have hph_deriv : HasDerivAt (fun t : ℝ => ePhase (t * z i)) (2 * Real.pi * Complex.I * (z i : ℂ)) 0 := by
    unfold ePhase
    have h1 : HasDerivAt (fun t : ℝ => (2 * Real.pi * Complex.I * ((t * z i : ℝ) : ℂ)))
        (2 * Real.pi * Complex.I * (z i : ℂ)) 0 := by
      have hlin : HasDerivAt (fun t : ℝ => t * z i) (z i) 0 := by simpa using (hasDerivAt_id (0 : ℝ)).mul_const (z i)
      simpa using hlin.ofReal_comp.const_mul (2 * Real.pi * Complex.I)
    have hexp := h1.cexp
    simpa using hexp
  have hprod_deriv := hph_deriv.mul hderiv_at
  have hzero_deriv : HasDerivAt (fun t : ℝ => ePhase (t * z i) * ∫ ξ : Space d, F t ξ) 0 0 := by
    have heq : (fun t : ℝ => ePhase (t * z i) * ∫ ξ : Space d, F t ξ) = fun _ => ∫ ξ : Space d, F 0 ξ :=
      funext hconst
    rw [heq]
    exact hasDerivAt_const 0 _
  have huniq := hprod_deriv.unique hzero_deriv
  have he0 : ePhase (0 * z i) = 1 := by simp [ePhase]
  rw [he0, one_mul] at huniq
  simp only [F, F', zero_smul, add_zero] at huniq
  linear_combination huniq

private def dirDeriv {d : ℕ} (i : Fin d) (f : Space d → ℂ) (ξ : Space d) : ℂ :=
  fderiv ℝ f ξ (EuclideanSpace.single i (1 : ℝ))

private lemma contDiff_dirDeriv {d : ℕ} (i : Fin d) {f : Space d → ℂ}
    (hf : ContDiff ℝ (∞ : WithTop ℕ∞) f) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (dirDeriv i f) :=
  (hf.fderiv_right (by simp : ((∞ : WithTop ℕ∞) : WithTop ℕ∞) + 1 ≤ (∞ : WithTop ℕ∞))).clm_apply
    contDiff_const

private lemma hasCompactSupport_dirDeriv {d : ℕ} (i : Fin d) {f : Space d → ℂ}
    (hf : HasCompactSupport f) : HasCompactSupport (dirDeriv i f) := by
  refine HasCompactSupport.of_support_subset_isCompact hf ?_
  intro ξ hξ
  by_contra hnot
  apply hξ
  have hEv : f =ᶠ[nhds ξ] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
  simp [dirDeriv, hEv.fderiv_eq]

private lemma ibp_coord_iter {d : ℕ} (i : Fin d) :
    ∀ (k : ℕ) (f : Space d → ℂ),
      ContDiff ℝ (∞ : WithTop ℕ∞) f → HasCompactSupport f → ∀ z : Space d,
      (2 * Real.pi * |z i|) ^ k * ‖∫ ξ : Space d, f ξ * ePhase (inner ℝ z ξ)‖ =
        ‖∫ ξ : Space d, ((dirDeriv i)^[k] f) ξ * ePhase (inner ℝ z ξ)‖ := by
  intro k
  induction k with
  | zero => intro f _ _ z; simp
  | succ m ih =>
    intro f hf_cd hf_cs z
    have h1 := ibp_coord_one i f hf_cd hf_cs z
    have hnorm1 : 2 * Real.pi * |z i| * ‖∫ ξ : Space d, f ξ * ePhase (inner ℝ z ξ)‖ =
        ‖∫ ξ : Space d, dirDeriv i f ξ * ePhase (inner ℝ z ξ)‖ := by
      have := congrArg norm h1
      simp only [norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, Real.norm_eq_abs] at this
      exact this
    have hstep := ih (dirDeriv i f) (contDiff_dirDeriv i hf_cd) (hasCompactSupport_dirDeriv i hf_cs) z
    rw [Function.iterate_succ_apply]
    calc (2 * Real.pi * |z i|) ^ (m + 1) * ‖∫ ξ : Space d, f ξ * ePhase (inner ℝ z ξ)‖
        = (2 * Real.pi * |z i|) ^ m *
            (2 * Real.pi * |z i| * ‖∫ ξ : Space d, f ξ * ePhase (inner ℝ z ξ)‖) := by
          rw [pow_succ]; ring
      _ = (2 * Real.pi * |z i|) ^ m * ‖∫ ξ : Space d, dirDeriv i f ξ * ePhase (inner ℝ z ξ)‖ := by
          rw [hnorm1]
      _ = ‖∫ ξ : Space d, ((dirDeriv i)^[m] (dirDeriv i f)) ξ * ePhase (inner ℝ z ξ)‖ := hstep

private def jointDirDeriv {d : ℕ} (i : Fin d) (F : ℝ × Space d → ℂ) (p : ℝ × Space d) : ℂ :=
  fderiv ℝ F p (0, EuclideanSpace.single i (1 : ℝ))

private lemma contDiff_jointDirDeriv {d : ℕ} (i : Fin d) {F : ℝ × Space d → ℂ}
    (hF : ContDiff ℝ (∞ : WithTop ℕ∞) F) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (jointDirDeriv i F) :=
  (hF.fderiv_right (by simp : ((∞ : WithTop ℕ∞) : WithTop ℕ∞) + 1 ≤ (∞ : WithTop ℕ∞))).clm_apply
    contDiff_const

private lemma dirDeriv_eq_jointDirDeriv {d : ℕ} (i : Fin d) (F : ℝ × Space d → ℂ)
    (hF : ContDiff ℝ (∞ : WithTop ℕ∞) F) (r : ℝ) :
    ∀ k : ℕ, ∀ ξ : Space d,
      ((dirDeriv i)^[k] (fun η => F (r, η))) ξ = ((jointDirDeriv i)^[k] F) (r, ξ) := by
  intro k
  induction k generalizing F with
  | zero => intro ξ; rfl
  | succ m ih =>
    intro ξ
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    have h1 : dirDeriv i (fun η' => F (r, η')) =
        (fun η : Space d => jointDirDeriv i F (r, η)) := by
      ext η
      unfold dirDeriv jointDirDeriv
      have hcomp : HasFDerivAt (fun η' : Space d => F (r, η'))
          ((fderiv ℝ F (r, η)).comp (ContinuousLinearMap.inr ℝ ℝ (Space d))) η := by
        have hFdiff : HasFDerivAt F (fderiv ℝ F (r, η)) (r, η) :=
          (hF.differentiable (by simp)).differentiableAt.hasFDerivAt
        have hinj : HasFDerivAt (fun η' : Space d => (r, η'))
            (ContinuousLinearMap.inr ℝ ℝ (Space d)) η :=
          (hasFDerivAt_const r η).prodMk (hasFDerivAt_id η)
        exact hFdiff.comp η hinj
      rw [hcomp.fderiv]
      rfl
    rw [h1]
    exact ih (jointDirDeriv i F) (contDiff_jointDirDeriv i hF) ξ

/-- Uniform `L^1(ℝ^d)` bound on the wave convolution kernel
`K_r(z) = ∫ ξ, ePhase (r * ‖ξ‖) * χ₁ ξ * ePhase (inner z ξ)` for `|r| ≤ 2`. -/
private lemma uniform_L1_wave_kernel {d : ℕ} (hd : 3 ≤ d)
    (χ₁ : Space d → ℂ) (hχ₁_cd : ContDiff ℝ (∞ : WithTop ℕ∞) χ₁)
    (hχ₁_cs : HasCompactSupport χ₁) (hχ₁_0 : (0 : Space d) ∉ tsupport χ₁) :
    ∃ C_K : ℝ, 0 < C_K ∧ ∀ r : ℝ, |r| ≤ 2 →
      ∫⁻ z : Space d, ‖invFourierTransform (fun ξ => ePhase (r * ‖ξ‖) * χ₁ ξ) z‖ₑ ≤
        ENNReal.ofReal C_K := by
  let F : ℝ × Space d → ℂ := fun p => ePhase (p.1 * ‖p.2‖) * χ₁ p.2
  have hF_cd : ContDiff ℝ (∞ : WithTop ℕ∞) F := by
    rw [contDiff_iff_contDiffAt]
    rintro ⟨r₀, ξ₀⟩
    by_cases hξ₀ : ξ₀ = 0
    · subst hξ₀
      have hopen : (tsupport χ₁)ᶜ ∈ nhds (0 : Space d) :=
        (isClosed_tsupport χ₁).isOpen_compl.mem_nhds hχ₁_0
      have hpre : Prod.snd ⁻¹' (tsupport χ₁)ᶜ ∈ nhds (r₀, (0 : Space d)) :=
        continuous_snd.continuousAt.preimage_mem_nhds hopen
      refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [hpre] with p hp
      have h0 : χ₁ p.2 = 0 := image_eq_zero_of_notMem_tsupport hp
      simp [F, h0]
    · have hnorm_cd : ContDiffAt ℝ (∞ : WithTop ℕ∞) (fun p : ℝ × Space d => ‖p.2‖) (r₀, ξ₀) :=
        (contDiffAt_id.norm ℝ hξ₀).comp (r₀, ξ₀) contDiffAt_snd
      have harg : ContDiffAt ℝ (∞ : WithTop ℕ∞) (fun p : ℝ × Space d => p.1 * ‖p.2‖) (r₀, ξ₀) :=
        contDiffAt_fst.mul hnorm_cd
      have hph : ContDiffAt ℝ (∞ : WithTop ℕ∞) (fun p : ℝ × Space d => ePhase (p.1 * ‖p.2‖)) (r₀, ξ₀) := by
        unfold ePhase
        exact Complex.contDiff_exp.contDiffAt.comp _
          (contDiffAt_const.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp (r₀, ξ₀) harg))
      exact hph.mul (hχ₁_cd.contDiffAt.comp (r₀, ξ₀) contDiffAt_snd)
  -- Uniform sup bound `M_K` over `|r| ≤ 2`, `ξ ∈ tsupport χ₁`, and `i : Fin d`, `k ∈ {0, d+1}`
  have hsupp_comp : IsCompact (Icc (-2 : ℝ) 2 ×ˢ tsupport χ₁) := isCompact_Icc.prod hχ₁_cs
  have hbdd_i : ∀ i : Fin d, ∃ M : ℝ, 0 ≤ M ∧ ∀ r ∈ Icc (-2 : ℝ) 2, ∀ ξ : Space d,
      ‖((jointDirDeriv i)^[d + 1] F) (r, ξ)‖ ≤ M := by
    intro i
    have hcd_k : ContDiff ℝ (∞ : WithTop ℕ∞) ((jointDirDeriv i)^[d + 1] F) := by
      have hiter : ∀ k : ℕ, ContDiff ℝ (∞ : WithTop ℕ∞) ((jointDirDeriv i)^[k] F) := by
        intro k; induction k with
        | zero => exact hF_cd
        | succ m ih => rw [Function.iterate_succ_apply']; exact contDiff_jointDirDeriv i ih
      exact hiter (d + 1)
    obtain ⟨M, hM⟩ := hsupp_comp.exists_bound_of_continuousOn hcd_k.continuous.continuousOn
    refine ⟨max M 0, le_max_right _ _, fun r hr ξ => ?_⟩
    by_cases hξ : ξ ∈ tsupport χ₁
    · exact (hM (r, ξ) ⟨hr, hξ⟩).trans (le_max_left _ _)
    · rw [← dirDeriv_eq_jointDirDeriv i F hF_cd r (d + 1) ξ]
      have hnot : ξ ∉ tsupport ((dirDeriv i)^[d + 1] (fun η => F (r, η))) := by
        have hsub : ∀ k : ℕ, tsupport ((dirDeriv i)^[k] (fun η => F (r, η))) ⊆ tsupport χ₁ := by
          intro k; induction k with
          | zero =>
            intro η hη
            by_contra hnot'
            have hEv : χ₁ =ᶠ[nhds η] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot'
            have hEv' : (fun η' => F (r, η')) =ᶠ[nhds η] 0 :=
              hEv.mono fun η' h0 => by simp [F, h0]
            exact notMem_tsupport_iff_eventuallyEq.mpr hEv' hη
          | succ m ih =>
            intro η hη
            apply ih
            rw [Function.iterate_succ_apply'] at hη
            by_contra hnot'
            have hEv : ((dirDeriv i)^[m] (fun η' => F (r, η'))) =ᶠ[nhds η] 0 :=
              notMem_tsupport_iff_eventuallyEq.mp hnot'
            have hEv' : dirDeriv i ((dirDeriv i)^[m] (fun η' => F (r, η'))) =ᶠ[nhds η] 0 := by
              have hopen := eventually_eventually_nhds.mpr hEv
              refine hopen.mono fun η' h' => ?_
              have hEq : ((dirDeriv i)^[m] (fun η'' => F (r, η''))) =ᶠ[nhds η'] (fun _ => (0 : ℂ)) := h'
              change dirDeriv i ((dirDeriv i)^[m] (fun η'' => F (r, η''))) η' = 0
              rw [dirDeriv, hEq.fderiv_eq, fderiv_const_apply]
              rfl
            exact notMem_tsupport_iff_eventuallyEq.mpr hEv' hη
        exact fun h => hξ (hsub (d + 1) h)
      have h0 : ((dirDeriv i)^[d + 1] (fun η => F (r, η))) ξ = 0 :=
        image_eq_zero_of_notMem_tsupport hnot
      rw [h0, norm_zero]
      exact le_max_right _ _
  choose Mi hMi_nn hMi using hbdd_i
  obtain ⟨M0, hM0⟩ := hsupp_comp.exists_bound_of_continuousOn hF_cd.continuous.continuousOn
  set M_all : ℝ := max (max M0 1) (Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ Mi)
  have hMall_pos : 0 < M_all := lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) (le_max_left _ _)
  set V_supp : ℝ := (volume (tsupport χ₁)).toReal
  have hV_ne_top : volume (tsupport χ₁) ≠ ⊤ := hχ₁_cs.measure_lt_top.ne
  have hV_nn : 0 ≤ V_supp := ENNReal.toReal_nonneg
  set I_d : ℝ≥0∞ := ∫⁻ z : Space d, ENNReal.ofReal ((1 + ‖z‖) ^ (-((d + 1 : ℕ) : ℝ)))
  have hId_lt : I_d < ⊤ := lintegral_one_add_norm_rpow_lt_top (by omega)
  set C_pt : ℝ := 2 ^ (d + 1) * ((d : ℝ) ^ (d + 1) * (1 + (d : ℝ)) * M_all * V_supp + 1)
  have hCpt_pos : 0 < C_pt := by positivity
  refine ⟨C_pt * I_d.toReal + 1, by positivity, fun r hr => ?_⟩
  have hr_Icc : r ∈ Icc (-2 : ℝ) 2 := abs_le.mp hr
  have hf_cd : ContDiff ℝ (∞ : WithTop ℕ∞) (fun ξ : Space d => F (r, ξ)) :=
    hF_cd.comp (contDiff_const.prodMk contDiff_id)
  have hf_cs : HasCompactSupport (fun ξ : Space d => F (r, ξ)) := hχ₁_cs.mul_left
  -- Pointwise decay: `‖K_r z‖ ≤ C_pt * (1 + ‖z‖)^{-(d+1)}`
  have hpt_z : ∀ z : Space d,
      ‖invFourierTransform (fun ξ => ePhase (r * ‖ξ‖) * χ₁ ξ) z‖ ≤
        C_pt * (1 + ‖z‖) ^ (-((d + 1 : ℕ) : ℝ)) := by
    intro z
    have hK0 : ‖invFourierTransform (fun ξ => ePhase (r * ‖ξ‖) * χ₁ ξ) z‖ ≤ M_all * V_supp := by
      unfold invFourierTransform
      calc ‖∫ ξ : Space d, ePhase (r * ‖ξ‖) * χ₁ ξ * ePhase (inner ℝ z ξ)‖
          ≤ ∫ ξ : Space d, ‖ePhase (r * ‖ξ‖) * χ₁ ξ * ePhase (inner ℝ z ξ)‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ ξ : Space d, (tsupport χ₁).indicator (fun _ => M_all) ξ := by
            refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
              ((integrableOn_const (by simp [hV_ne_top])).integrable_indicator (isClosed_tsupport χ₁).measurableSet)
              (Eventually.of_forall fun ξ => ?_)
            by_cases hξ : ξ ∈ tsupport χ₁
            · dsimp only
              rw [Set.indicator_of_mem hξ, norm_mul, norm_ePhase_ss, mul_one]
              exact (hM0 (r, ξ) ⟨hr_Icc, hξ⟩).trans ((le_max_left _ _).trans (le_max_left _ _))
            · rw [Set.indicator_of_notMem hξ]
              have h0 : χ₁ ξ = 0 := image_eq_zero_of_notMem_tsupport hξ
              simp [h0]
        _ = M_all * V_supp := by
            rw [integral_indicator (isClosed_tsupport χ₁).measurableSet, setIntegral_const,
                smul_eq_mul, Measure.real_def, mul_comm]
    have hKi : ∀ i : Fin d,
        (2 * Real.pi * |z i|) ^ (d + 1) *
          ‖invFourierTransform (fun ξ => ePhase (r * ‖ξ‖) * χ₁ ξ) z‖ ≤ M_all * V_supp := by
      intro i
      unfold invFourierTransform
      have hibp := ibp_coord_iter i (d + 1) (fun ξ => F (r, ξ)) hf_cd hf_cs z
      change (2 * Real.pi * |z i|) ^ (d + 1) * ‖∫ ξ : Space d, F (r, ξ) * ePhase (inner ℝ z ξ)‖ ≤ _
      rw [hibp]
      calc ‖∫ ξ : Space d, ((dirDeriv i)^[d + 1] (fun η => F (r, η))) ξ * ePhase (inner ℝ z ξ)‖
          ≤ ∫ ξ : Space d, ‖((dirDeriv i)^[d + 1] (fun η => F (r, η))) ξ * ePhase (inner ℝ z ξ)‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ ξ : Space d, (tsupport χ₁).indicator (fun _ => M_all) ξ := by
            refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
              ((integrableOn_const (by simp [hV_ne_top])).integrable_indicator (isClosed_tsupport χ₁).measurableSet)
              (Eventually.of_forall fun ξ => ?_)
            by_cases hξ : ξ ∈ tsupport χ₁
            · dsimp only
              rw [Set.indicator_of_mem hξ, norm_mul, norm_ePhase_ss, mul_one,
                  dirDeriv_eq_jointDirDeriv i F hF_cd r (d + 1) ξ]
              exact (hMi i r hr_Icc ξ).trans
                ((Finset.le_sup' Mi (Finset.mem_univ i)).trans (le_max_right _ _))
            · rw [Set.indicator_of_notMem hξ]
              have hsub : ∀ k : ℕ, tsupport ((dirDeriv i)^[k] (fun η => F (r, η))) ⊆ tsupport χ₁ := by
                intro k; induction k with
                | zero =>
                  intro η hη; by_contra hnot'
                  have hEv := notMem_tsupport_iff_eventuallyEq.mp hnot'
                  exact notMem_tsupport_iff_eventuallyEq.mpr (hEv.mono fun η' h0 => by simp [F, h0]) hη
                | succ m ih =>
                  intro η hη; apply ih; rw [Function.iterate_succ_apply'] at hη
                  by_contra hnot'
                  have hEv := notMem_tsupport_iff_eventuallyEq.mp hnot'
                  have hEv' := (eventually_eventually_nhds.mpr hEv).mono fun η' h' => by
                    have hEq : ((dirDeriv i)^[m] (fun η'' => F (r, η''))) =ᶠ[nhds η'] (fun _ => (0 : ℂ)) := h'
                    change dirDeriv i ((dirDeriv i)^[m] (fun η'' => F (r, η''))) η' = 0
                    rw [dirDeriv, hEq.fderiv_eq, fderiv_const_apply]
                    rfl
                  exact notMem_tsupport_iff_eventuallyEq.mpr hEv' hη
              have h0 : ((dirDeriv i)^[d + 1] (fun η => F (r, η))) ξ = 0 :=
                image_eq_zero_of_notMem_tsupport fun h => hξ (hsub (d + 1) h)
              simp [h0]
        _ = M_all * V_supp := by
            rw [integral_indicator (isClosed_tsupport χ₁).measurableSet, setIntegral_const,
                smul_eq_mul, Measure.real_def, mul_comm]
    -- Bound `(1 + ‖z‖)^(d + 1) ≤ 2^(d + 1) * (1 + d^(d+1) * ∑ i, |z i|^(d+1))`
    have hnorm_le_sum : ‖z‖ ≤ (d : ℝ) * ∑ i : Fin d, |z i| := by
      have hsq : ‖z‖ ^ 2 = ∑ i : Fin d, |z i| ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun i _ => by simp [Real.norm_eq_abs]
      have h1 : ‖z‖ ≤ ∑ i : Fin d, |z i| := by
        have hsum_nn : 0 ≤ ∑ i : Fin d, |z i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
        have hsq_le : ∑ i : Fin d, |z i| ^ 2 ≤ (∑ i : Fin d, |z i|) ^ 2 := by
          have : ∀ i ∈ (Finset.univ : Finset (Fin d)), |z i| ^ 2 ≤ |z i| * ∑ j : Fin d, |z j| := by
            intro i _
            have hle : |z i| ≤ ∑ j : Fin d, |z j| :=
              Finset.single_le_sum (f := fun j => |z j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
            nlinarith [abs_nonneg (z i)]
          calc ∑ i : Fin d, |z i| ^ 2
              ≤ ∑ i : Fin d, |z i| * ∑ j : Fin d, |z j| := Finset.sum_le_sum this
            _ = (∑ i : Fin d, |z i|) ^ 2 := by rw [← Finset.sum_mul, sq]
        have hle_sq : ‖z‖ ^ 2 ≤ (∑ i : Fin d, |z i|) ^ 2 := hsq.le.trans hsq_le
        nlinarith [norm_nonneg z]
      have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
      nlinarith [Finset.sum_nonneg (s := Finset.univ) (f := fun i : Fin d => |z i|) (fun _ _ => abs_nonneg _)]
    have hpow_z : ‖z‖ ^ (d + 1) ≤ (d : ℝ) ^ (d + 1) * ∑ i : Fin d, (2 * Real.pi * |z i|) ^ (d + 1) := by
      -- Since `‖z‖ ≤ ∑ i, |z i| ≤ d * max_i |z i|`, `‖z‖^(d+1) ≤ d^(d+1) * (max_i |z i|)^(d+1) ≤ d^(d+1) * ∑ i, (2π |z i|)^(d+1)`!
      obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ (fun i : Fin d => |z i|)
        ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      have hle_max : ‖z‖ ≤ (d : ℝ) * |z i₀| := by
        have hsq : ‖z‖ ^ 2 = ∑ i : Fin d, |z i| ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          refine Finset.sum_congr rfl fun i _ => by simp [Real.norm_eq_abs]
        have h1 : ∑ i : Fin d, |z i| ^ 2 ≤ (d : ℝ) * |z i₀| ^ 2 := by
          calc ∑ i : Fin d, |z i| ^ 2
              ≤ ∑ _i : Fin d, |z i₀| ^ 2 := Finset.sum_le_sum fun i _ =>
                pow_le_pow_left₀ (abs_nonneg _) (hi₀ i (Finset.mem_univ i)) 2
            _ = (d : ℝ) * |z i₀| ^ 2 := by simp
        have h2 : (d : ℝ) * |z i₀| ^ 2 ≤ ((d : ℝ) * |z i₀|) ^ 2 := by
          have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
          nlinarith [sq_nonneg |z i₀|]
        nlinarith [norm_nonneg z, mul_nonneg (Nat.cast_nonneg d) (abs_nonneg (z i₀))]
      have h2pi : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
      calc ‖z‖ ^ (d + 1)
          ≤ ((d : ℝ) * |z i₀|) ^ (d + 1) := pow_le_pow_left₀ (norm_nonneg _) hle_max _
        _ = (d : ℝ) ^ (d + 1) * |z i₀| ^ (d + 1) := mul_pow _ _ _
        _ ≤ (d : ℝ) ^ (d + 1) * (2 * Real.pi * |z i₀|) ^ (d + 1) := by
            gcongr; nlinarith [abs_nonneg (z i₀)]
        _ ≤ (d : ℝ) ^ (d + 1) * ∑ i : Fin d, (2 * Real.pi * |z i|) ^ (d + 1) := by
            gcongr
            exact Finset.single_le_sum (f := fun i : Fin d => (2 * Real.pi * |z i|) ^ (d + 1))
              (fun _ _ => by positivity) (Finset.mem_univ i₀)
    have hbin : (1 + ‖z‖) ^ (d + 1) ≤ 2 ^ (d + 1) * (1 + ‖z‖ ^ (d + 1)) := by
      rcases le_total ‖z‖ 1 with hle | hge
      · calc (1 + ‖z‖) ^ (d + 1) ≤ (2 : ℝ) ^ (d + 1) := pow_le_pow_left₀ (by positivity) (by linarith) _
          _ ≤ 2 ^ (d + 1) * (1 + ‖z‖ ^ (d + 1)) := by
            have : 0 ≤ ‖z‖ ^ (d + 1) := by positivity
            nlinarith [pow_nonneg (show (0 : ℝ) ≤ 2 by norm_num) (d + 1)]
      · calc (1 + ‖z‖) ^ (d + 1) ≤ (2 * ‖z‖) ^ (d + 1) := pow_le_pow_left₀ (by positivity) (by linarith) _
          _ = 2 ^ (d + 1) * ‖z‖ ^ (d + 1) := mul_pow _ _ _
          _ ≤ 2 ^ (d + 1) * (1 + ‖z‖ ^ (d + 1)) := by
            nlinarith [pow_nonneg (show (0 : ℝ) ≤ 2 by norm_num) (d + 1)]
    set Kz := ‖invFourierTransform (fun ξ => ePhase (r * ‖ξ‖) * χ₁ ξ) z‖
    have hKz_nn : 0 ≤ Kz := norm_nonneg _
    have hprod_le : (1 + ‖z‖) ^ (d + 1) * Kz ≤ C_pt := by
      have hsum_i : ∑ i : Fin d, (2 * Real.pi * |z i|) ^ (d + 1) * Kz ≤ (d : ℝ) * (M_all * V_supp) := by
        calc ∑ i : Fin d, (2 * Real.pi * |z i|) ^ (d + 1) * Kz
            ≤ ∑ _i : Fin d, M_all * V_supp := Finset.sum_le_sum fun i _ => hKi i
          _ = (d : ℝ) * (M_all * V_supp) := by simp
      have hd1 : (1 : ℝ) ≤ (d : ℝ) ^ (d + 1) := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ d))
      calc (1 + ‖z‖) ^ (d + 1) * Kz
          ≤ 2 ^ (d + 1) * (1 + ‖z‖ ^ (d + 1)) * Kz := mul_le_mul_of_nonneg_right hbin hKz_nn
        _ = 2 ^ (d + 1) * (Kz + ‖z‖ ^ (d + 1) * Kz) := by ring
        _ ≤ 2 ^ (d + 1) * (M_all * V_supp +
              (d : ℝ) ^ (d + 1) * (∑ i : Fin d, (2 * Real.pi * |z i|) ^ (d + 1)) * Kz) := by
            gcongr
        _ = 2 ^ (d + 1) * (M_all * V_supp +
              (d : ℝ) ^ (d + 1) * ∑ i : Fin d, (2 * Real.pi * |z i|) ^ (d + 1) * Kz) := by
            rw [mul_assoc ((d : ℝ) ^ (d + 1)), Finset.sum_mul]
        _ ≤ 2 ^ (d + 1) * (M_all * V_supp + (d : ℝ) ^ (d + 1) * ((d : ℝ) * (M_all * V_supp))) := by
            gcongr
        _ ≤ 2 ^ (d + 1) * ((d : ℝ) ^ (d + 1) * (M_all * V_supp) +
              (d : ℝ) ^ (d + 1) * ((d : ℝ) * (M_all * V_supp))) := by
            exact mul_le_mul_of_nonneg_left
              (add_le_add (le_mul_of_one_le_left (mul_nonneg hMall_pos.le hV_nn) hd1) le_rfl)
              (by positivity)
        _ = 2 ^ (d + 1) * ((d : ℝ) ^ (d + 1) * (1 + (d : ℝ)) * M_all * V_supp) := by ring
        _ ≤ C_pt := by
            dsimp only [C_pt]
            exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    rw [Real.rpow_neg (by positivity), Real.rpow_natCast, ← div_eq_mul_inv,
        le_div_iff₀ (by positivity), mul_comm]
    exact hprod_le
  calc ∫⁻ z : Space d, ‖invFourierTransform (fun ξ => ePhase (r * ‖ξ‖) * χ₁ ξ) z‖ₑ
      ≤ ∫⁻ z : Space d, ENNReal.ofReal C_pt * ENNReal.ofReal ((1 + ‖z‖) ^ (-((d + 1 : ℕ) : ℝ))) := by
        refine lintegral_mono fun z => ?_
        rw [← ofReal_norm_eq_eNorm_ss, ← ENNReal.ofReal_mul hCpt_pos.le]
        exact ENNReal.ofReal_le_ofReal (hpt_z z)
    _ = ENNReal.ofReal C_pt * I_d := by
        rw [lintegral_const_mul _ (by fun_prop)]
    _ = ENNReal.ofReal (C_pt * I_d.toReal) := by
        rw [ENNReal.ofReal_mul hCpt_pos.le, ENNReal.ofReal_toReal hId_lt.ne]
    _ ≤ ENNReal.ofReal (C_pt * I_d.toReal + 1) := ENNReal.ofReal_le_ofReal (by linarith)

/-- Young's convolution inequality `L^1 * L^{q_c} → L^{q_c}` on `Space d` via `ENNReal` Hölder + Tonelli. -/
private lemma young_L1_Lqc {d : ℕ} (hd : 3 ≤ d)
    (g K : Space d → ℂ) (hg_cont : Continuous g) (hK_cont : Continuous K)
    {C_K : ℝ} (hCK_nn : 0 ≤ C_K) (hK_L1 : ∫⁻ u : Space d, ‖K u‖ₑ ≤ ENNReal.ofReal C_K) :
    ∫⁻ y : Space d, ‖∫ x : Space d, g x * K (y - x)‖ₑ ^ qCrit d ≤
      ENNReal.ofReal (C_K ^ qCrit d) * ∫⁻ x : Space d, ‖g x‖ₑ ^ qCrit d := by
  have hp1 : 1 < pCrit d := pCrit_gt_one hd
  have hq2 : 2 < qCrit d := qCrit_gt_two hd
  have hp0 : 0 < pCrit d := by linarith
  have hq0 : 0 < qCrit d := by linarith
  have hconj : 1 / pCrit d + 1 / qCrit d = 1 := pc_qc_conjugate hd
  have hpq : (qCrit d).HolderConjugate (pCrit d) := by
    rw [Real.holderConjugate_iff]
    exact ⟨by linarith, by simpa [one_div, add_comm] using hconj⟩
  have hpt : ∀ y : Space d,
      ‖∫ x : Space d, g x * K (y - x)‖ₑ ^ qCrit d ≤
        (∫⁻ x : Space d, ‖g x‖ₑ ^ qCrit d * ‖K (y - x)‖ₑ) *
          (ENNReal.ofReal C_K) ^ (qCrit d / pCrit d) := by
    intro y
    have hnorm : ‖∫ x : Space d, g x * K (y - x)‖ₑ ≤
        ∫⁻ x : Space d, ‖g x‖ₑ * ‖K (y - x)‖ₑ := by
      refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun x => ?_)
      rw [eNorm_mul]
    have hhold : ∫⁻ x : Space d, ‖g x‖ₑ * ‖K (y - x)‖ₑ ≤
        (∫⁻ x : Space d, ‖g x‖ₑ ^ qCrit d * ‖K (y - x)‖ₑ) ^ (1 / qCrit d) *
          (∫⁻ x : Space d, ‖K (y - x)‖ₑ) ^ (1 / pCrit d) := by
      have hf_eq : ∀ x : Space d,
          ‖g x‖ₑ * ‖K (y - x)‖ₑ =
            (‖g x‖ₑ * ‖K (y - x)‖ₑ ^ (1 / qCrit d)) * (‖K (y - x)‖ₑ ^ (1 / pCrit d)) := by
        intro x
        rw [mul_assoc, ← ENNReal.rpow_add_of_nonneg (1 / qCrit d) (1 / pCrit d) (div_nonneg zero_le_one hq0.le) (div_nonneg zero_le_one hp0.le)]
        have : 1 / qCrit d + 1 / pCrit d = 1 := by linarith
        rw [this, ENNReal.rpow_one]
      simp_rw [hf_eq]
      have h1 : AEMeasurable (fun x : Space d => ‖g x‖ₑ * ‖K (y - x)‖ₑ ^ (1 / qCrit d)) volume :=
        (hg_cont.eNorm.measurable.mul
          ((hK_cont.comp (continuous_const.sub continuous_id)).eNorm.measurable.pow_const _)).aemeasurable
      have h2 : AEMeasurable (fun x : Space d => ‖K (y - x)‖ₑ ^ (1 / pCrit d)) volume :=
        ((hK_cont.comp (continuous_const.sub continuous_id)).eNorm.measurable.pow_const _).aemeasurable
      have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hpq h1 h2
      refine hH.trans (mul_le_mul' (ENNReal.rpow_le_rpow (lintegral_mono fun x => ?_) (by positivity))
        (ENNReal.rpow_le_rpow (lintegral_mono fun x => ?_) (by positivity)))
      · rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ← ENNReal.rpow_mul,
            one_div_mul_cancel hq0.ne', ENNReal.rpow_one]
      · rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
    have hK_shift : ∫⁻ x : Space d, ‖K (y - x)‖ₑ ≤ ENNReal.ofReal C_K := by
      rw [lintegral_sub_left_eq_self (fun u : Space d => ‖K u‖ₑ) y]
      exact hK_L1
    have hstep := (hnorm.trans hhold).trans (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow hK_shift (by positivity)))
    calc ‖∫ x : Space d, g x * K (y - x)‖ₑ ^ qCrit d
        ≤ ((∫⁻ x : Space d, ‖g x‖ₑ ^ qCrit d * ‖K (y - x)‖ₑ) ^ (1 / qCrit d) *
            (ENNReal.ofReal C_K) ^ (1 / pCrit d)) ^ qCrit d :=
          ENNReal.rpow_le_rpow hstep hq0.le
      _ = (∫⁻ x : Space d, ‖g x‖ₑ ^ qCrit d * ‖K (y - x)‖ₑ) *
            (ENNReal.ofReal C_K) ^ (qCrit d / pCrit d) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ← ENNReal.rpow_mul,
              one_div_mul_cancel hq0.ne', ENNReal.rpow_one, ← ENNReal.rpow_mul,
              show 1 / pCrit d * qCrit d = qCrit d / pCrit d by ring]
  have hmeas_prod : Measurable (fun p : Space d × Space d => ‖g p.2‖ₑ ^ qCrit d * ‖K (p.1 - p.2)‖ₑ) :=
    ((hg_cont.comp continuous_snd).eNorm.measurable.pow_const _).mul
      ((hK_cont.comp (continuous_fst.sub continuous_snd)).eNorm).measurable
  calc ∫⁻ y : Space d, ‖∫ x : Space d, g x * K (y - x)‖ₑ ^ qCrit d
      ≤ ∫⁻ y : Space d, (∫⁻ x : Space d, ‖g x‖ₑ ^ qCrit d * ‖K (y - x)‖ₑ) *
          (ENNReal.ofReal C_K) ^ (qCrit d / pCrit d) := lintegral_mono hpt
    _ = (∫⁻ y : Space d, ∫⁻ x : Space d, ‖g x‖ₑ ^ qCrit d * ‖K (y - x)‖ₑ) *
          (ENNReal.ofReal C_K) ^ (qCrit d / pCrit d) := by
        rw [lintegral_mul_const _ (Measurable.lintegral_prod_right' hmeas_prod)]
    _ = (∫⁻ x : Space d, ∫⁻ y : Space d, ‖g x‖ₑ ^ qCrit d * ‖K (y - x)‖ₑ) *
          (ENNReal.ofReal C_K) ^ (qCrit d / pCrit d) := by
        rw [lintegral_lintegral_swap hmeas_prod.aemeasurable]
    _ = (∫⁻ x : Space d, ‖g x‖ₑ ^ qCrit d * ∫⁻ u : Space d, ‖K u‖ₑ) *
          (ENNReal.ofReal C_K) ^ (qCrit d / pCrit d) := by
        congr 1
        refine lintegral_congr fun x => ?_
        have hmK : Measurable (fun y : Space d => ‖K (y - x)‖ₑ) :=
          (hK_cont.comp (continuous_id.sub continuous_const)).eNorm.measurable
        rw [lintegral_const_mul _ hmK]
        congr 1
        exact lintegral_sub_right_eq_self (fun u : Space d => ‖K u‖ₑ) x
    _ ≤ (∫⁻ x : Space d, ‖g x‖ₑ ^ qCrit d * ENNReal.ofReal C_K) *
          (ENNReal.ofReal C_K) ^ (qCrit d / pCrit d) :=
        mul_le_mul' (lintegral_mono fun x => mul_le_mul' le_rfl hK_L1) le_rfl
    _ = ENNReal.ofReal (C_K ^ qCrit d) * ∫⁻ x : Space d, ‖g x‖ₑ ^ qCrit d := by
        rw [lintegral_mul_const _ (hg_cont.eNorm.measurable.pow_const _), mul_assoc, mul_comm]
        congr 1
        have h1 : ENNReal.ofReal C_K * ENNReal.ofReal C_K ^ (qCrit d / pCrit d) =
            ENNReal.ofReal C_K ^ (1 : ℝ) * ENNReal.ofReal C_K ^ (qCrit d / pCrit d) := by
          rw [ENNReal.rpow_one]
        have hq_eq : 1 + qCrit d / pCrit d = qCrit d := by
          have hpne : pCrit d ≠ 0 := hp0.ne'
          have hqne : qCrit d ≠ 0 := hq0.ne'
          field_simp at hconj ⊢
          nlinarith
        rw [h1, ← ENNReal.rpow_add_of_nonneg (1 : ℝ) (qCrit d / pCrit d) zero_le_one (div_nonneg hq0.le hp0.le),
            hq_eq, ENNReal.ofReal_rpow_of_nonneg hCK_nn hq0.le]

/-! ### 6. Main Theorem: Lemma 2.3 (`lem:single-scale`) -/

set_option maxHeartbeats 800000 in
/-- **Lemma 2.3 (`lem:single-scale`)**: Single-scale critical estimate from `(LS)`. -/
theorem lem_2_3_single_scale
    (d : ℕ) (hd : 3 ≤ d)
    (hLS : CriticalAnnularLocalSmoothing d) :
    SingleScaleProp d := by
  intro χ hχ_smooth hχ_cs hχ_supp
  have hp1 : 1 < pCrit d := pCrit_gt_one hd
  have hp0 : 0 < pCrit d := by linarith
  have hq2 : 2 < qCrit d := qCrit_gt_two hd
  have hq0 : 0 < qCrit d := by linarith
  have hconj : 1 / pCrit d + 1 / qCrit d = 1 := pc_qc_conjugate hd
  have hs_id : sDecay d + 1 / qCrit d = ((d : ℝ) - 1) / pCrit d := single_scale_exponent_identity hd
  have hpq_conj : (qCrit d).HolderConjugate (pCrit d) := by
    rw [Real.holderConjugate_iff]
    exact ⟨by linarith, by simpa [one_div, add_comm] using hconj⟩
  have hqp_conj : (pCrit d).HolderConjugate (qCrit d) := hpq_conj.symm
  -- Smooth radial cutoff `χ₁(ξ) = ‖ξ‖^{-s} conj(χ(‖ξ‖))`
  let χ₁ : Space d → ℂ := fun ξ =>
    if ‖ξ‖ = 0 then 0 else ((‖ξ‖ ^ (-sDecay d) : ℝ) : ℂ) * star (χ ‖ξ‖)
  obtain ⟨hχ₁_cd, hχ₁_cs, hχ₁_0⟩ := smooth_chi1 hd χ hχ_smooth hχ_cs hχ_supp
  obtain ⟨Rχ, hRχ_pos, hRχ_bdd⟩ := (hχ₁_cs.isBounded.subset subset_rfl).exists_pos_norm_le
  have hRχ : ∀ ξ : Space d, χ₁ ξ ≠ 0 → ‖ξ‖ ≤ Rχ := fun ξ hne =>
    hRχ_bdd ξ (subset_tsupport χ₁ hne)
  -- Apply external input `(LS)` once to `χ₁`
  obtain ⟨C_LS, hCLS_pos, hLS_bound⟩ := hLS (by omega) χ₁ hχ₁_cd hχ₁_cs hχ₁_0
  -- Bandlimited 1D bump `w₀`, reproducing kernels `Φ_x`, `Φ_r`, packing bound, and `[-2, 2]` kernel bound
  obtain ⟨w₀, hw₀_ge1, hw₀_supp⟩ := exists_bandlimited_w0
  obtain ⟨Cw2, hCw2_pos, hCw2⟩ := schwartz_decay_rpow w₀ 2
  obtain ⟨Cw0, hCw0_pos, hCw0⟩ := schwartz_decay_rpow w₀ 0
  have hw₀_sup : ∀ s : ℝ, ‖w₀ s‖ ≤ Cw0 := fun s => by
    simpa using hCw0 s
  let ψ_x_bump : ContDiffBump (0 : Space d) := ⟨Rχ + 1, Rχ + 2, by positivity, by linarith⟩
  let ψ_x : 𝓢(Space d, ℂ) :=
    (ψ_x_bump.hasCompactSupport.comp_left (g := Complex.ofRealCLM) rfl).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp ψ_x_bump.contDiff)
  let ψ_r_bump : ContDiffBump (0 : ℝ) := ⟨Rχ + 2, Rχ + 3, by positivity, by linarith⟩
  let ψ_r : 𝓢(ℝ, ℂ) :=
    (ψ_r_bump.hasCompactSupport.comp_left (g := Complex.ofRealCLM) rfl).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp ψ_r_bump.contDiff)
  let Φ_x : 𝓢(Space d, ℂ) := 𝓕⁻ ψ_x
  let Φ_r : 𝓢(ℝ, ℂ) := 𝓕⁻ ψ_r
  obtain ⟨C_pack, hCpack_pos, hpack⟩ := schwartz_product_separated_sum_le hd Φ_x Φ_r
  obtain ⟨C_K, hCK_pos, hK_L1⟩ := uniform_L1_wave_kernel hd χ₁ hχ₁_cd hχ₁_cs hχ₁_0
  set I_Φ : ℝ := (∫⁻ u : Space d, ‖Φ_x u‖ₑ).toReal * (∫⁻ t : ℝ, ‖Φ_r t‖ₑ).toReal + 1
  have hΦx_lt : ∫⁻ u : Space d, ‖Φ_x u‖ₑ < ⊤ := (Φ_x.integrable (μ := volume)).2
  have hΦr_lt : ∫⁻ t : ℝ, ‖Φ_r t‖ₑ < ⊤ := (Φ_r.integrable (μ := volume)).2
  have hIΦ_pos : 0 < I_Φ := by positivity
  -- Final global constant `C_final` independent of `L, Pset, a`
  set C_v_q : ℝ :=
    4 * Cw0 ^ qCrit d * C_K ^ qCrit d + 2 * (Cw2 * C_LS) ^ qCrit d * 20
  have hCvq_pos : 0 < C_v_q := by positivity
  set C_final : ℝ :=
    2 ^ sDecay d * (I_Φ ^ (qCrit d / pCrit d) * C_pack * C_v_q) ^ (1 / qCrit d)
  have hCfinal_pos : 0 < C_final := by positivity
  refine ⟨C_final, hCfinal_pos, fun L Pset a hL hsep hP_rad => ?_⟩
  -- Build `F ∈ 𝓢(Space d, ℂ)` representing `∑ P ∈ Pset, a P * halfWaveAtom χ P`
  have hF_sch_ex : ∃ F : 𝓢(Space d, ℂ),
      ∀ x : Space d, F x = ∑ P ∈ Pset, a P * halfWaveAtom χ P x := by
    let term : Param d → 𝓢(Space d, ℂ) := fun P =>
      if hP : 0 < P.2 then
        let h := smooth_fP_hat hd χ hχ_smooth hχ_cs hχ_supp P hP
        a P • (𝓕⁻ (h.2.toSchwartzMap h.1) : 𝓢(Space d, ℂ))
      else 0
    refine ⟨∑ P ∈ Pset, term P, fun x => ?_⟩
    rw [SchwartzMap.sum_apply]
    refine Finset.sum_congr rfl fun P hP => ?_
    have hPpos : 0 < P.2 := by linarith [(hP_rad P hP).1]
    simp only [term, dif_pos hPpos, SchwartzMap.smul_apply, smul_eq_mul]
    congr 1
    rw [SchwartzMap.fourierInv_coe, fourierInv_space_eq_ss]
    rfl
  obtain ⟨F, hF_eq⟩ := hF_sch_ex
  have hfn_eq : (fun x => ∑ P ∈ Pset, a P * halfWaveAtom χ P x) = fun x => F x :=
    funext fun x => (hF_eq x).symm
  rw [hfn_eq]
  set K_rhs : ℝ := C_final * lLog L ^ (2 / qCrit d) * L ^ (((d : ℝ) - 1) / pCrit d) *
      (∑ P ∈ Pset, ‖a P‖ ^ pCrit d) ^ (1 / pCrit d)
  have hKrhs_nn : 0 ≤ K_rhs := by
    have : 0 < lLog L := by linarith [lLog_pos (by linarith : (0 : ℝ) ≤ L)]
    have : 0 ≤ ∑ P ∈ Pset, ‖a P‖ ^ pCrit d := Finset.sum_nonneg fun _ _ => by positivity
    positivity
  -- Apply elementary `L^{p_c} - L^{q_c}` duality on `F`
  refine schwartz_Lpc_duality hd F hKrhs_nn fun g => ?_
  -- Step 1: Bound `‖∫ x, g x * star (F x)‖` by finite Hölder + Plancherel pairing
  have hpair : ∫ x : Space d, g x * star (F x) =
      ∑ P ∈ Pset, star (a P) * (((P.2 ^ sDecay d : ℝ) : ℂ) *
        halfWave P.2 (freqProj χ₁ (fun x => g x)) P.1) := by
    have hpt : ∀ x : Space d, g x * star (F x) =
        ∑ P ∈ Pset, star (a P) * (g x * star (halfWaveAtom χ P x)) := by
      intro x
      rw [hF_eq x, star_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun P _ => ?_
      rw [star_mul]; ring
    simp_rw [hpt]
    have hsum_int : ∀ (s : Finset (Param d)),
        (∀ P ∈ s, Integrable (fun x : Space d => star (a P) * (g x * star (halfWaveAtom χ P x))) volume) →
        Integrable (fun x : Space d => ∑ P ∈ s, star (a P) * (g x * star (halfWaveAtom χ P x))) volume ∧
        ∫ x : Space d, ∑ P ∈ s, star (a P) * (g x * star (halfWaveAtom χ P x)) =
          ∑ P ∈ s, ∫ x : Space d, star (a P) * (g x * star (halfWaveAtom χ P x)) := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro _; exact ⟨by simp, by simp⟩
      | insert Q s' hQ ih =>
        intro hint
        have hQ_int := hint Q (Finset.mem_insert_self Q s')
        obtain ⟨hs'_int, hs'_eq⟩ := ih fun P hP => hint P (Finset.mem_insert_of_mem hP)
        simp_rw [Finset.sum_insert hQ]
        exact ⟨hQ_int.add hs'_int, by rw [integral_add hQ_int hs'_int, hs'_eq]⟩
    rw [(hsum_int Pset (fun P hP => by
      have hPpos : 0 < P.2 := by linarith [(hP_rad P hP).1]
      obtain ⟨hcd, hcs⟩ := smooth_fP_hat hd χ hχ_smooth hχ_cs hχ_supp P hPpos
      let fP : 𝓢(Space d, ℂ) := 𝓕⁻ (hcs.toSchwartzMap hcd)
      obtain ⟨CP, hCP⟩ := fP.decay' 0 0
      have hFP_eq : ∀ x, halfWaveAtom χ P x = fP x := fun x => by
        change halfWaveAtom χ P x = (𝓕⁻ (hcs.toSchwartzMap hcd)) x
        rw [SchwartzMap.fourierInv_coe, fourierInv_space_eq_ss]; rfl
      refine ((g.integrable (μ := volume)).norm.mul_const (‖a P‖ * max CP 0)).mono'
        (by
          have hc : Continuous (fun x => star (a P) * (g x * star (halfWaveAtom χ P x))) := by
            simp_rw [hFP_eq]
            exact continuous_const.mul (g.continuous.mul (continuous_star.comp fP.continuous))
          exact hc.aestronglyMeasurable)
        (Eventually.of_forall fun x => ?_)
      rw [hFP_eq x, norm_mul, norm_mul, norm_star, norm_star]
      have hle : ‖fP x‖ ≤ max CP 0 := by
        have := hCP x
        simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at this
        change ‖fP x‖ ≤ CP at this
        exact this.trans (le_max_left _ _)
      calc ‖a P‖ * (‖g x‖ * ‖fP x‖) = ‖g x‖ * (‖a P‖ * ‖fP x‖) := by ring
        _ ≤ ‖g x‖ * (‖a P‖ * max CP 0) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle (norm_nonneg _)) (norm_nonneg _))).2]
    refine Finset.sum_congr rfl fun P hP => ?_
    rw [integral_const_mul, pairing_halfWaveAtom_eq hd χ hχ_smooth hχ_cs hχ_supp g P (by linarith [(hP_rad P hP).1])]
  let v : Space d → ℝ → ℂ := fun y r => w₀ (r / L) * halfWave r (freqProj χ₁ (fun x => g x)) y
  have hholder_fin : ‖∫ x : Space d, g x * star (F x)‖ ≤
      (2 * L) ^ sDecay d * (∑ P ∈ Pset, ‖a P‖ ^ pCrit d) ^ (1 / pCrit d) *
        (∑ P ∈ Pset, ‖v P.1 P.2‖ ^ qCrit d) ^ (1 / qCrit d) := by
    rw [hpair]
    have hs_nn : 0 ≤ sDecay d := by
      unfold sDecay
      have : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      linarith
    have htri : ‖∑ P ∈ Pset, star (a P) * (((P.2 ^ sDecay d : ℝ) : ℂ) *
          halfWave P.2 (freqProj χ₁ (fun x => g x)) P.1)‖ ≤
        (2 * L) ^ sDecay d * ∑ P ∈ Pset, ‖a P‖ * ‖v P.1 P.2‖ := by
      calc ‖∑ P ∈ Pset, star (a P) * (((P.2 ^ sDecay d : ℝ) : ℂ) *
              halfWave P.2 (freqProj χ₁ (fun x => g x)) P.1)‖
          ≤ ∑ P ∈ Pset, ‖star (a P) * (((P.2 ^ sDecay d : ℝ) : ℂ) *
              halfWave P.2 (freqProj χ₁ (fun x => g x)) P.1)‖ := norm_sum_le _ _
        _ ≤ ∑ P ∈ Pset, (2 * L) ^ sDecay d * (‖a P‖ * ‖v P.1 P.2‖) := by
            refine Finset.sum_le_sum fun P hP => ?_
            have hPr := hP_rad P hP
            have hP_pos : 0 < P.2 := by linarith [hPr.1]
            rw [norm_mul, norm_mul, norm_star, Complex.norm_real,
                Real.norm_of_nonneg (Real.rpow_nonneg hP_pos.le _)]
            have hr_le : P.2 ^ sDecay d ≤ (2 * L) ^ sDecay d :=
              Real.rpow_le_rpow hP_pos.le hPr.2.le hs_nn
            have hw_ge1 : 1 ≤ ‖w₀ (P.2 / L)‖ := by
              refine hw₀_ge1 (P.2 / L) ⟨?_, ?_⟩
              · exact (one_le_div (by linarith)).mpr hPr.1
              · exact (div_le_iff₀ (by linarith)).mpr (by linarith [hPr.2])
            have hv_ge : ‖halfWave P.2 (freqProj χ₁ (fun x => g x)) P.1‖ ≤ ‖v P.1 P.2‖ := by
              dsimp only [v]
              rw [norm_mul]
              nlinarith [norm_nonneg (halfWave P.2 (freqProj χ₁ (fun x => g x)) P.1)]
            calc ‖a P‖ * (P.2 ^ sDecay d * ‖halfWave P.2 (freqProj χ₁ (fun x => g x)) P.1‖)
                ≤ ‖a P‖ * ((2 * L) ^ sDecay d * ‖v P.1 P.2‖) := by gcongr
              _ = (2 * L) ^ sDecay d * (‖a P‖ * ‖v P.1 P.2‖) := by ring
        _ = (2 * L) ^ sDecay d * ∑ P ∈ Pset, ‖a P‖ * ‖v P.1 P.2‖ := by rw [← Finset.mul_sum]
    have hH := Real.inner_le_Lp_mul_Lq Pset (fun P => ‖a P‖) (fun P => ‖v P.1 P.2‖) hqp_conj
    simp only [abs_norm] at hH
    calc ‖∑ P ∈ Pset, star (a P) * (((P.2 ^ sDecay d : ℝ) : ℂ) *
            halfWave P.2 (freqProj χ₁ (fun x => g x)) P.1)‖
        ≤ (2 * L) ^ sDecay d * ∑ P ∈ Pset, ‖a P‖ * ‖v P.1 P.2‖ := htri
      _ ≤ (2 * L) ^ sDecay d * ((∑ P ∈ Pset, ‖a P‖ ^ pCrit d) ^ (1 / pCrit d) *
            (∑ P ∈ Pset, ‖v P.1 P.2‖ ^ qCrit d) ^ (1 / qCrit d)) :=
          mul_le_mul_of_nonneg_left hH (by positivity)
      _ = (2 * L) ^ sDecay d * (∑ P ∈ Pset, ‖a P‖ ^ pCrit d) ^ (1 / pCrit d) *
            (∑ P ∈ Pset, ‖v P.1 P.2‖ ^ qCrit d) ^ (1 / qCrit d) := by ring
  -- Step 2: Band-limited sampling `∑ P ∈ Pset, ‖v P.1 P.2‖ₑ ^ q_c ≤ C_samp * ∫⁻ z, ‖v z.1 z.2‖ₑ ^ q_c`
  have hv_cont : Continuous (fun p : Space d × ℝ => v p.1 p.2) := by
    let h_g : Space d → ℂ := fun ξ => χ₁ ξ * fourierTransform (fun x => g x) ξ
    have hhg_cd : ContDiff ℝ (∞ : WithTop ℕ∞) h_g := by
      have h_eq : h_g = fun ξ => χ₁ ξ * (𝓕 g : 𝓢(Space d, ℂ)) ξ := by
        ext ξ; simp only [h_g, SchwartzMap.fourier_coe, fourier_space_eq_ss]
      rw [h_eq]
      exact hχ₁_cd.mul ((𝓕 g : 𝓢(Space d, ℂ)).smooth ⊤)
    let h_g_sch : 𝓢(Space d, ℂ) := (hχ₁_cs.mul_right).toSchwartzMap hhg_cd
    have hfreq_hat : ∀ ξ : Space d, fourierTransform (freqProj χ₁ (fun x => g x)) ξ = h_g ξ := by
      intro ξ
      have hfreq : freqProj χ₁ (fun x => g x) = fun x => (𝓕⁻ h_g_sch : 𝓢(Space d, ℂ)) x := by
        ext x; unfold freqProj; rw [SchwartzMap.fourierInv_coe, fourierInv_space_eq_ss]; rfl
      rw [hfreq, ← fourier_space_eq_ss]
      change (𝓕 (𝓕⁻ h_g_sch)) ξ = h_g_sch ξ
      rw [fourier_fourierInv_eq]
    have hhw_cont : Continuous (fun p : Space d × ℝ => halfWave p.2 (freqProj χ₁ (fun x => g x)) p.1) := by
      have heq : (fun p : Space d × ℝ => halfWave p.2 (freqProj χ₁ (fun x => g x)) p.1) =
          (fun p : Space d × ℝ => ∫ ξ : Space d, h_g ξ * ePhase (p.2 * ‖ξ‖ + inner ℝ p.1 ξ)) := by
        ext p; unfold halfWave invFourierTransform
        refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
        dsimp only
        rw [hfreq_hat ξ, ePhase_add_ss]; ring
      rw [heq]
      refine MeasureTheory.continuous_of_dominated (bound := fun ξ => ‖h_g ξ‖) ?_ ?_
        (h_g_sch.integrable (μ := volume)).norm ?_
      · intro p
        have hph : Continuous (fun ξ : Space d => ePhase (p.2 * ‖ξ‖ + inner ℝ p.1 ξ)) := by
          unfold ePhase; fun_prop
        exact (hhg_cd.continuous.mul hph).aestronglyMeasurable
      · intro p; refine Eventually.of_forall fun ξ => ?_
        rw [norm_mul, norm_ePhase_ss, mul_one]
      · refine Eventually.of_forall fun ξ => ?_
        have hph : Continuous (fun p : Space d × ℝ => ePhase (p.2 * ‖ξ‖ + inner ℝ p.1 ξ)) := by
          unfold ePhase; fun_prop
        exact continuous_const.mul hph
    exact (w₀.continuous.comp (continuous_snd.div_const L)).mul hhw_cont
  have hsamp : ENNReal.ofReal (∑ P ∈ Pset, ‖v P.1 P.2‖ ^ qCrit d) ≤
      ENNReal.ofReal (I_Φ ^ (qCrit d / pCrit d) * C_pack) *
        ∫⁻ z : Space d × ℝ, ‖v z.1 z.2‖ₑ ^ qCrit d ∂(volume.prod volume) := by
    have hrepro := tensor_reproducing_v χ₁ hχ₁_cd hχ₁_cs Rχ hRχ_pos hRχ w₀ hw₀_supp g L hL
    have hP_le : ∀ P : Param d,
        ‖v P.1 P.2‖ₑ ^ qCrit d ≤
          ENNReal.ofReal (I_Φ ^ (qCrit d / pCrit d)) *
            ∫⁻ z : Space d × ℝ, (‖Φ_x (P.1 - z.1)‖ₑ * ‖Φ_r (P.2 - z.2)‖ₑ) * ‖v z.1 z.2‖ₑ ^ qCrit d
              ∂(volume.prod volume) := by
      intro P
      have hnorm : ‖v P.1 P.2‖ₑ ≤
          ∫⁻ z : Space d × ℝ, (‖Φ_x (P.1 - z.1)‖ₑ * ‖Φ_r (P.2 - z.2)‖ₑ) * ‖v z.1 z.2‖ₑ
            ∂(volume.prod volume) := by
        have hv_eq := hrepro P.1 P.2
        change v P.1 P.2 = ∫ y' : Space d, ∫ r' : ℝ, Φ_x (P.1 - y') * Φ_r (P.2 - r') * v y' r' at hv_eq
        rw [hv_eq]
        have hprod_eq : ∫ y' : Space d, ∫ r' : ℝ, Φ_x (P.1 - y') * Φ_r (P.2 - r') * v y' r' =
            ∫ z : Space d × ℝ, Φ_x (P.1 - z.1) * Φ_r (P.2 - z.2) * v z.1 z.2 ∂(volume.prod volume) := by
          refine (integral_prod (fun z : Space d × ℝ => Φ_x (P.1 - z.1) * Φ_r (P.2 - z.2) * v z.1 z.2) ?_).symm
          have hv_bdd : ∃ Mv : ℝ, ∀ y' r', ‖v y' r'‖ ≤ Mv := by
            let h_g : Space d → ℂ := fun ξ => χ₁ ξ * fourierTransform (fun x => g x) ξ
            have hhg_cd : ContDiff ℝ (∞ : WithTop ℕ∞) h_g := by
              have h_eq : h_g = fun ξ => χ₁ ξ * (𝓕 g : 𝓢(Space d, ℂ)) ξ := by
                ext ξ; simp only [h_g, SchwartzMap.fourier_coe, fourier_space_eq_ss]
              rw [h_eq]
              exact hχ₁_cd.mul ((𝓕 g : 𝓢(Space d, ℂ)).smooth ⊤)
            let h_g_sch : 𝓢(Space d, ℂ) := (hχ₁_cs.mul_right).toSchwartzMap hhg_cd
            have hfreq_hat : ∀ ξ : Space d, fourierTransform (freqProj χ₁ (fun x => g x)) ξ = h_g ξ := by
              intro ξ
              have hfreq : freqProj χ₁ (fun x => g x) = fun x => (𝓕⁻ h_g_sch : 𝓢(Space d, ℂ)) x := by
                ext x; unfold freqProj; rw [SchwartzMap.fourierInv_coe, fourierInv_space_eq_ss]; rfl
              rw [hfreq, ← fourier_space_eq_ss]
              change (𝓕 (𝓕⁻ h_g_sch)) ξ = h_g_sch ξ
              rw [fourier_fourierInv_eq]
            refine ⟨Cw0 * ∫ ξ : Space d, ‖h_g ξ‖, fun y' r' => ?_⟩
            dsimp only [v]
            rw [norm_mul]
            refine mul_le_mul (hw₀_sup _) ?_ (norm_nonneg _) hCw0_pos.le
            unfold halfWave invFourierTransform
            calc ‖∫ ξ : Space d, ePhase (r' * ‖ξ‖) * fourierTransform (freqProj χ₁ (fun x => g x)) ξ *
                    ePhase (inner ℝ y' ξ)‖
                ≤ ∫ ξ : Space d, ‖ePhase (r' * ‖ξ‖) * fourierTransform (freqProj χ₁ (fun x => g x)) ξ *
                    ePhase (inner ℝ y' ξ)‖ := norm_integral_le_integral_norm _
              _ = ∫ ξ : Space d, ‖h_g ξ‖ := by
                  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
                  dsimp only
                  rw [hfreq_hat ξ, norm_mul, norm_mul, norm_ePhase_ss, norm_ePhase_ss, one_mul, mul_one]
          obtain ⟨Mv, hMv⟩ := hv_bdd
          have hΦ_int : Integrable (fun z : Space d × ℝ => ‖Φ_x (P.1 - z.1)‖ * ‖Φ_r (P.2 - z.2)‖)
              (volume.prod volume) :=
            ((Φ_x.integrable (μ := volume)).norm.comp_sub_left P.1).mul_prod
              ((Φ_r.integrable (μ := volume)).norm.comp_sub_left P.2)
          have hcont_all : Continuous (fun z : Space d × ℝ => Φ_x (P.1 - z.1) * Φ_r (P.2 - z.2) * v z.1 z.2) :=
            ((Φ_x.continuous.comp (continuous_const.sub continuous_fst)).mul
              (Φ_r.continuous.comp (continuous_const.sub continuous_snd))).mul hv_cont
          refine (hΦ_int.mul_const (max Mv 0)).mono' hcont_all.aestronglyMeasurable ?_
          refine Eventually.of_forall fun z => ?_
          rw [norm_mul, norm_mul]
          exact mul_le_mul_of_nonneg_left ((hMv z.1 z.2).trans (le_max_left _ _)) (by positivity)
        rw [hprod_eq]
        refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun z => ?_)
        rw [eNorm_mul, eNorm_mul]
      let μK : Space d × ℝ → ℝ≥0∞ := fun z => ‖Φ_x (P.1 - z.1)‖ₑ * ‖Φ_r (P.2 - z.2)‖ₑ
      have hμK_int : ∫⁻ z : Space d × ℝ, μK z ∂(volume.prod volume) ≤ ENNReal.ofReal I_Φ := by
        have hmeas : Measurable μK :=
          (Φ_x.continuous.comp (continuous_const.sub continuous_fst)).eNorm.measurable.mul
            (Φ_r.continuous.comp (continuous_const.sub continuous_snd)).eNorm.measurable
        rw [lintegral_prod _ hmeas.aemeasurable]
        have hinner : ∀ y' : Space d, ∫⁻ r' : ℝ, μK (y', r') =
            ‖Φ_x (P.1 - y')‖ₑ * ∫⁻ t : ℝ, ‖Φ_r t‖ₑ := fun y' => by
          dsimp only [μK]
          have hm_r : Measurable (fun r' : ℝ => ‖Φ_r (P.2 - r')‖ₑ) :=
            (Φ_r.continuous.comp (continuous_const.sub continuous_id)).eNorm.measurable
          rw [lintegral_const_mul _ hm_r]
          congr 1
          exact lintegral_sub_left_eq_self (fun t : ℝ => ‖Φ_r t‖ₑ) P.2
        simp_rw [hinner]
        have hm_x : Measurable (fun x : Space d => ‖Φ_x (P.1 - x)‖ₑ) :=
          (Φ_x.continuous.comp (continuous_const.sub continuous_id)).eNorm.measurable
        rw [lintegral_mul_const _ hm_x,
            lintegral_sub_left_eq_self (fun u : Space d => ‖Φ_x u‖ₑ) P.1]
        rw [← ENNReal.ofReal_toReal hΦx_lt.ne, ← ENNReal.ofReal_toReal hΦr_lt.ne,
            ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
        exact ENNReal.ofReal_le_ofReal (by dsimp only [I_Φ]; linarith)
      have hhold : ∫⁻ z : Space d × ℝ, μK z * ‖v z.1 z.2‖ₑ ∂(volume.prod volume) ≤
          (∫⁻ z : Space d × ℝ, μK z * ‖v z.1 z.2‖ₑ ^ qCrit d ∂(volume.prod volume)) ^ (1 / qCrit d) *
            (∫⁻ z : Space d × ℝ, μK z ∂(volume.prod volume)) ^ (1 / pCrit d) := by
        have hsplit : ∀ z : Space d × ℝ,
            μK z * ‖v z.1 z.2‖ₑ =
              (‖v z.1 z.2‖ₑ * (μK z) ^ (1 / qCrit d)) * ((μK z) ^ (1 / pCrit d)) := by
          intro z
          rw [mul_assoc (‖v z.1 z.2‖ₑ), ← ENNReal.rpow_add_of_nonneg (1 / qCrit d) (1 / pCrit d) (div_nonneg zero_le_one hq0.le) (div_nonneg zero_le_one hp0.le)]
          have : 1 / qCrit d + 1 / pCrit d = 1 := by linarith
          rw [this, ENNReal.rpow_one, mul_comm]
        simp_rw [hsplit]
        have hμ_meas : Measurable μK :=
          (Φ_x.continuous.comp (continuous_const.sub continuous_fst)).eNorm.measurable.mul
            (Φ_r.continuous.comp (continuous_const.sub continuous_snd)).eNorm.measurable
        have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.prod volume) hpq_conj
          (hv_cont.eNorm.measurable.mul (hμ_meas.pow_const (1 / qCrit d))).aemeasurable
          (hμ_meas.pow_const (1 / pCrit d)).aemeasurable
        refine hH.trans (mul_le_mul' (ENNReal.rpow_le_rpow (lintegral_mono fun z => ?_) (by positivity))
          (ENNReal.rpow_le_rpow (lintegral_mono fun z => ?_) (by positivity)))
        · dsimp only [Pi.mul_apply]
          rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ← ENNReal.rpow_mul,
              one_div_mul_cancel hq0.ne', ENNReal.rpow_one, mul_comm]
        · rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
      have hstep := (hnorm.trans hhold).trans (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow hμK_int (by positivity)))
      calc ‖v P.1 P.2‖ₑ ^ qCrit d
          ≤ ((∫⁻ z : Space d × ℝ, μK z * ‖v z.1 z.2‖ₑ ^ qCrit d ∂(volume.prod volume)) ^ (1 / qCrit d) *
              (ENNReal.ofReal I_Φ) ^ (1 / pCrit d)) ^ qCrit d :=
            ENNReal.rpow_le_rpow hstep hq0.le
        _ = ENNReal.ofReal (I_Φ ^ (qCrit d / pCrit d)) *
              ∫⁻ z : Space d × ℝ, μK z * ‖v z.1 z.2‖ₑ ^ qCrit d ∂(volume.prod volume) := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ← ENNReal.rpow_mul,
                one_div_mul_cancel hq0.ne', ENNReal.rpow_one, ← ENNReal.rpow_mul,
                show 1 / pCrit d * qCrit d = qCrit d / pCrit d by ring,
                ENNReal.ofReal_rpow_of_nonneg hIΦ_pos.le (by positivity), mul_comm]
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
    calc ∑ P ∈ Pset, ENNReal.ofReal (‖v P.1 P.2‖ ^ qCrit d)
        = ∑ P ∈ Pset, ‖v P.1 P.2‖ₑ ^ qCrit d := by
          refine Finset.sum_congr rfl fun P _ => ?_
          rw [← ofReal_norm_eq_eNorm_ss, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq0.le]
      _ ≤ ∑ P ∈ Pset, ENNReal.ofReal (I_Φ ^ (qCrit d / pCrit d)) *
            ∫⁻ z : Space d × ℝ, (‖Φ_x (P.1 - z.1)‖ₑ * ‖Φ_r (P.2 - z.2)‖ₑ) * ‖v z.1 z.2‖ₑ ^ qCrit d
              ∂(volume.prod volume) := Finset.sum_le_sum fun P _ => hP_le P
      _ = ENNReal.ofReal (I_Φ ^ (qCrit d / pCrit d)) *
            ∫⁻ z : Space d × ℝ, (∑ P ∈ Pset, ‖Φ_x (P.1 - z.1)‖ₑ * ‖Φ_r (P.2 - z.2)‖ₑ) *
              ‖v z.1 z.2‖ₑ ^ qCrit d ∂(volume.prod volume) := by
          rw [← Finset.mul_sum]
          congr 1
          have hsum_lint : ∀ (s : Finset (Param d)),
              ∑ P ∈ s, ∫⁻ z : Space d × ℝ, (‖Φ_x (P.1 - z.1)‖ₑ * ‖Φ_r (P.2 - z.2)‖ₑ) *
                ‖v z.1 z.2‖ₑ ^ qCrit d ∂(volume.prod volume) =
              ∫⁻ z : Space d × ℝ, (∑ P ∈ s, ‖Φ_x (P.1 - z.1)‖ₑ * ‖Φ_r (P.2 - z.2)‖ₑ) *
                ‖v z.1 z.2‖ₑ ^ qCrit d ∂(volume.prod volume) := by
            intro s
            induction s using Finset.induction_on with
            | empty => simp
            | insert Q s' hQ ih =>
              rw [Finset.sum_insert hQ, ih]
              have hmQ : Measurable (fun z : Space d × ℝ =>
                  (‖Φ_x (Q.1 - z.1)‖ₑ * ‖Φ_r (Q.2 - z.2)‖ₑ) * ‖v z.1 z.2‖ₑ ^ qCrit d) :=
                ((Φ_x.continuous.comp (continuous_const.sub continuous_fst)).eNorm.measurable.mul
                  (Φ_r.continuous.comp (continuous_const.sub continuous_snd)).eNorm.measurable).mul
                  (hv_cont.eNorm.measurable.pow_const _)
              rw [← lintegral_add_left hmQ]
              refine lintegral_congr fun z => ?_
              rw [Finset.sum_insert hQ, add_mul]
          exact hsum_lint Pset
      _ ≤ ENNReal.ofReal (I_Φ ^ (qCrit d / pCrit d)) *
            ∫⁻ z : Space d × ℝ, ENNReal.ofReal C_pack * ‖v z.1 z.2‖ₑ ^ qCrit d ∂(volume.prod volume) := by
          refine mul_le_mul' le_rfl (lintegral_mono fun z => mul_le_mul' ?_ le_rfl)
          have heq : ∑ P ∈ Pset, ‖Φ_x (P.1 - z.1)‖ₑ * ‖Φ_r (P.2 - z.2)‖ₑ =
              ENNReal.ofReal (∑ P ∈ Pset, ‖Φ_x (P.1 - z.1)‖ * ‖Φ_r (P.2 - z.2)‖) := by
            rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
            refine Finset.sum_congr rfl fun P _ => ?_
            rw [← ofReal_norm_eq_eNorm_ss, ← ofReal_norm_eq_eNorm_ss,
                ENNReal.ofReal_mul (norm_nonneg _)]
          rw [heq]
          exact ENNReal.ofReal_le_ofReal (hpack Pset hsep z.1 z.2)
      _ = ENNReal.ofReal (I_Φ ^ (qCrit d / pCrit d) * C_pack) *
            ∫⁻ z : Space d × ℝ, ‖v z.1 z.2‖ₑ ^ qCrit d ∂(volume.prod volume) := by
          rw [lintegral_const_mul _ (hv_cont.eNorm.measurable.pow_const _),
              ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  -- Step 3: Bound `∫⁻ z, ‖v z.1 z.2‖ₑ ^ q_c` using `[-2, 2]` + dyadic `hLS`
  have hv_int_bound : ∫⁻ z : Space d × ℝ, ‖v z.1 z.2‖ₑ ^ qCrit d ∂(volume.prod volume) ≤
      ENNReal.ofReal (C_v_q * L * lLog L ^ 2) * ∫⁻ x : Space d, ‖g x‖ₑ ^ qCrit d := by
    -- Partition `ℝ = Icc (-2) 2 ∪ ⋃ k, Icc (2^(k+1)) (2^(k+2)) ∪ ⋃ k, Icc (-(2^(k+2))) (-(2^(k+1)))`
    let I0 : Set (Space d × ℝ) := Set.univ ×ˢ Icc (-2 : ℝ) 2
    let Ipos : ℕ → Set (Space d × ℝ) := fun k => Set.univ ×ˢ Icc ((2 : ℝ) ^ (k + 1)) (2 * (2 : ℝ) ^ (k + 1))
    let Ineg : ℕ → Set (Space d × ℝ) := fun k => Set.univ ×ˢ Icc (-(2 * (2 : ℝ) ^ (k + 1))) (-((2 : ℝ) ^ (k + 1)))
    have hcov : (Set.univ : Set (Space d × ℝ)) ⊆ I0 ∪ (⋃ k : ℕ, Ipos k) ∪ (⋃ k : ℕ, Ineg k) := by
      rintro ⟨y, r⟩ _
      by_cases h2 : |r| ≤ 2
      · left; left; exact ⟨trivial, abs_le.mp h2⟩
      · push_neg at h2
        let k : ℕ := Nat.log 2 (Nat.floor |r|) - 1
        have hfl : 2 ≤ Nat.floor |r| := Nat.le_floor h2.le
        have hlog_ge : 1 ≤ Nat.log 2 (Nat.floor |r|) := by
          exact Nat.le_log_of_pow_le (by norm_num) (by omega)
        have hk_eq : k + 1 = Nat.log 2 (Nat.floor |r|) := by dsimp only [k]; omega
        have hlo : (2 : ℝ) ^ (k + 1) ≤ |r| := by
          rw [hk_eq]
          have h1 : 2 ^ Nat.log 2 (Nat.floor |r|) ≤ Nat.floor |r| :=
            Nat.pow_log_le_self 2 (by omega)
          have h1R : ((2 : ℝ) ^ Nat.log 2 (Nat.floor |r|)) ≤ (Nat.floor |r| : ℝ) := by exact_mod_cast h1
          exact h1R.trans (Nat.floor_le (abs_nonneg r))
        have hhi : |r| ≤ 2 * (2 : ℝ) ^ (k + 1) := by
          rw [hk_eq]
          have h1 : Nat.floor |r| < 2 ^ (Nat.log 2 (Nat.floor |r|) + 1) :=
            Nat.lt_pow_succ_log_self (by norm_num) (Nat.floor |r|)
          have h1R : (Nat.floor |r| : ℝ) + 1 ≤ (2 : ℝ) ^ (Nat.log 2 (Nat.floor |r|) + 1) := by
            have : Nat.floor |r| + 1 ≤ 2 ^ (Nat.log 2 (Nat.floor |r|) + 1) := h1
            exact_mod_cast this
          have hlt := Nat.lt_floor_add_one |r|
          rw [pow_succ] at h1R
          linarith
        rcases le_total 0 r with hr_nn | hr_np
        · left; right; refine mem_iUnion.mpr ⟨k, trivial, ?_⟩
          rw [abs_of_nonneg hr_nn] at hlo hhi; exact ⟨hlo, hhi⟩
        · right; refine mem_iUnion.mpr ⟨k, trivial, ?_⟩
          rw [abs_of_nonpos hr_np] at hlo hhi; exact ⟨by linarith, by linarith⟩
    -- Term 1: `I0 = univ × [-2, 2]` via `uniform_L1_wave_kernel` + `young_L1_Lqc`
    have hI0_bound : ∫⁻ z in I0, ‖v z.1 z.2‖ₑ ^ qCrit d ∂(volume.prod volume) ≤
        ENNReal.ofReal (4 * Cw0 ^ qCrit d * C_K ^ qCrit d) * ∫⁻ x : Space d, ‖g x‖ₑ ^ qCrit d := by
      have hmeas_v : Measurable (fun z : Space d × ℝ => ‖v z.1 z.2‖ₑ ^ qCrit d) :=
        hv_cont.eNorm.measurable.pow_const _
      have hrest : (volume.prod volume).restrict I0 = volume.prod (volume.restrict (Icc (-2 : ℝ) 2)) := by
        rw [← Measure.prod_restrict, Measure.restrict_univ]
      rw [hrest, lintegral_prod_symm _ hmeas_v.aemeasurable]
      have hslice_r : ∀ r ∈ Icc (-2 : ℝ) 2,
          ∫⁻ y : Space d, ‖v y r‖ₑ ^ qCrit d ≤
            ENNReal.ofReal (Cw0 ^ qCrit d * C_K ^ qCrit d) * ∫⁻ x : Space d, ‖g x‖ₑ ^ qCrit d := by
        intro r hr
        let K_r : Space d → ℂ := invFourierTransform (fun ξ => ePhase (r * ‖ξ‖) * χ₁ ξ)
        have hKr_cont : Continuous K_r := by
          have hcd : ContDiff ℝ (∞ : WithTop ℕ∞) (fun ξ : Space d => ePhase (r * ‖ξ‖) * χ₁ ξ) := by
            rw [contDiff_iff_contDiffAt]
            intro ξ₀
            by_cases hξ₀ : ξ₀ = 0
            · subst hξ₀
              have hopen := (isClosed_tsupport χ₁).isOpen_compl.mem_nhds hχ₁_0
              refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
              filter_upwards [hopen] with ξ hξ
              simp [image_eq_zero_of_notMem_tsupport hξ]
            · have hnorm_cd : ContDiffAt ℝ (∞ : WithTop ℕ∞) (fun ξ : Space d => ‖ξ‖) ξ₀ :=
                contDiffAt_id.norm ℝ hξ₀
              have hph : ContDiffAt ℝ (∞ : WithTop ℕ∞) (fun ξ : Space d => ePhase (r * ‖ξ‖)) ξ₀ := by
                unfold ePhase
                exact Complex.contDiff_exp.contDiffAt.comp _
                  (contDiffAt_const.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp ξ₀
                    (contDiffAt_const.mul hnorm_cd)))
              exact hph.mul hχ₁_cd.contDiffAt
          exact (𝓕⁻ (hχ₁_cs.mul_left.toSchwartzMap hcd) : 𝓢(Space d, ℂ)).continuous.congr fun z => by
            rw [SchwartzMap.fourierInv_coe, fourierInv_space_eq_ss]; rfl
        have hhw_conv : ∀ y : Space d, halfWave r (freqProj χ₁ (fun x => g x)) y =
            ∫ x : Space d, g x * K_r (y - x) := by
          intro y
          let h_g : Space d → ℂ := fun ξ => χ₁ ξ * fourierTransform (fun x => g x) ξ
          have hhg_cd : ContDiff ℝ (∞ : WithTop ℕ∞) h_g := by
            have h_eq : h_g = fun ξ => χ₁ ξ * (𝓕 g : 𝓢(Space d, ℂ)) ξ := by
              ext ξ; simp only [h_g, SchwartzMap.fourier_coe, fourier_space_eq_ss]
            rw [h_eq]
            exact hχ₁_cd.mul ((𝓕 g : 𝓢(Space d, ℂ)).smooth ⊤)
          let h_g_sch : 𝓢(Space d, ℂ) := (hχ₁_cs.mul_right).toSchwartzMap hhg_cd
          have hfreq_hat : ∀ ξ : Space d, fourierTransform (freqProj χ₁ (fun x => g x)) ξ = h_g ξ := by
            intro ξ
            have hfreq : freqProj χ₁ (fun x => g x) = fun x => (𝓕⁻ h_g_sch : 𝓢(Space d, ℂ)) x := by
              ext x; unfold freqProj; rw [SchwartzMap.fourierInv_coe, fourierInv_space_eq_ss]; rfl
            rw [hfreq, ← fourier_space_eq_ss]
            change (𝓕 (𝓕⁻ h_g_sch)) ξ = h_g_sch ξ
            rw [fourier_fourierInv_eq]
          have hprod_int : Integrable (fun p : Space d × Space d =>
              g p.1 * (ePhase (r * ‖p.2‖) * χ₁ p.2 * ePhase (inner ℝ (y - p.1) p.2)))
              (volume.prod volume) := by
            have hcont : Continuous (fun p : Space d × Space d =>
                g p.1 * (ePhase (r * ‖p.2‖) * χ₁ p.2 * ePhase (inner ℝ (y - p.1) p.2))) := by
              have hph1 : Continuous (fun p : Space d × Space d => ePhase (r * ‖p.2‖)) := by
                unfold ePhase; fun_prop
              have hph2 : Continuous (fun p : Space d × Space d => ePhase (inner ℝ (y - p.1) p.2)) := by
                unfold ePhase; fun_prop
              exact (g.continuous.comp continuous_fst).mul
                ((hph1.mul (hχ₁_cd.continuous.comp continuous_snd)).mul hph2)
            refine ((g.integrable (μ := volume)).norm.mul_prod
              (hχ₁_cd.continuous.integrable_of_hasCompactSupport hχ₁_cs).norm).mono'
              hcont.aestronglyMeasurable (Eventually.of_forall fun p => ?_)
            rw [norm_mul, norm_mul, norm_mul, norm_ePhase_ss, norm_ePhase_ss, one_mul, mul_one]
          symm
          calc ∫ x : Space d, g x * K_r (y - x)
              = ∫ x : Space d, ∫ ξ : Space d,
                  g x * (ePhase (r * ‖ξ‖) * χ₁ ξ * ePhase (inner ℝ (y - x) ξ)) := by
                refine integral_congr_ae (Eventually.of_forall fun x => ?_)
                exact (integral_const_mul _ _).symm
            _ = ∫ ξ : Space d, ∫ x : Space d,
                  g x * (ePhase (r * ‖ξ‖) * χ₁ ξ * ePhase (inner ℝ (y - x) ξ)) :=
                integral_integral_swap hprod_int
            _ = ∫ ξ : Space d, ePhase (r * ‖ξ‖) * h_g ξ * ePhase (inner ℝ y ξ) := by
                refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
                have hpull : ∀ x : Space d,
                    g x * (ePhase (r * ‖ξ‖) * χ₁ ξ * ePhase (inner ℝ (y - x) ξ)) =
                      (ePhase (r * ‖ξ‖) * χ₁ ξ * ePhase (inner ℝ y ξ)) *
                        (g x * ePhase (-(inner ℝ x ξ))) := by
                  intro x; rw [inner_sub_left, sub_eq_add_neg, ePhase_add_ss]; ring
                simp_rw [hpull]
                rw [integral_const_mul]
                change (ePhase (r * ‖ξ‖) * χ₁ ξ * ePhase (inner ℝ y ξ)) * fourierTransform (fun x => g x) ξ = _
                dsimp only [h_g]; ring
            _ = halfWave r (freqProj χ₁ (fun x => g x)) y := by
                unfold halfWave invFourierTransform
                refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
                dsimp only
                rw [hfreq_hat ξ]
        have hyoung := young_L1_Lqc hd (fun x => g x) K_r g.continuous hKr_cont hCK_pos.le (hK_L1 r (abs_le.mpr hr))
        calc ∫⁻ y : Space d, ‖v y r‖ₑ ^ qCrit d
            ≤ ∫⁻ y : Space d, ENNReal.ofReal (Cw0 ^ qCrit d) * ‖halfWave r (freqProj χ₁ (fun x => g x)) y‖ₑ ^ qCrit d := by
              refine lintegral_mono fun y => ?_
              dsimp only [v]
              rw [eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ hq0.le]
              refine mul_le_mul' ?_ le_rfl
              rw [← ofReal_norm_eq_eNorm_ss, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq0.le]
              exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (norm_nonneg _) (hw₀_sup _) hq0.le)
          _ = ENNReal.ofReal (Cw0 ^ qCrit d) * ∫⁻ y : Space d, ‖∫ x : Space d, g x * K_r (y - x)‖ₑ ^ qCrit d := by
              have hhw_r_cont : Continuous (fun y : Space d => halfWave r (freqProj χ₁ (fun x => g x)) y) := by
                let h_g : Space d → ℂ := fun ξ => χ₁ ξ * fourierTransform (fun x => g x) ξ
                have hhg_cd : ContDiff ℝ (∞ : WithTop ℕ∞) h_g := by
                  have h_eq : h_g = fun ξ => χ₁ ξ * (𝓕 g : 𝓢(Space d, ℂ)) ξ := by
                    ext ξ; simp only [h_g, SchwartzMap.fourier_coe, fourier_space_eq_ss]
                  rw [h_eq]
                  exact hχ₁_cd.mul ((𝓕 g : 𝓢(Space d, ℂ)).smooth ⊤)
                let h_g_sch : 𝓢(Space d, ℂ) := (hχ₁_cs.mul_right).toSchwartzMap hhg_cd
                have hfreq_hat : ∀ ξ : Space d, fourierTransform (freqProj χ₁ (fun x => g x)) ξ = h_g ξ := by
                  intro ξ
                  have hfreq : freqProj χ₁ (fun x => g x) = fun x => (𝓕⁻ h_g_sch : 𝓢(Space d, ℂ)) x := by
                    ext x; unfold freqProj; rw [SchwartzMap.fourierInv_coe, fourierInv_space_eq_ss]; rfl
                  rw [hfreq, ← fourier_space_eq_ss]
                  change (𝓕 (𝓕⁻ h_g_sch)) ξ = h_g_sch ξ
                  rw [fourier_fourierInv_eq]
                have heq : (fun y : Space d => halfWave r (freqProj χ₁ (fun x => g x)) y) =
                    (fun y : Space d => ∫ ξ : Space d, h_g ξ * ePhase (r * ‖ξ‖ + inner ℝ y ξ)) := by
                  ext y; unfold halfWave invFourierTransform
                  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
                  dsimp only
                  rw [hfreq_hat ξ, ePhase_add_ss]; ring
                rw [heq]
                refine MeasureTheory.continuous_of_dominated (bound := fun ξ => ‖h_g ξ‖) ?_ ?_
                  (h_g_sch.integrable (μ := volume)).norm ?_
                · intro y
                  have hph : Continuous (fun ξ : Space d => ePhase (r * ‖ξ‖ + inner ℝ y ξ)) := by
                    unfold ePhase; fun_prop
                  exact (hhg_cd.continuous.mul hph).aestronglyMeasurable
                · intro y; refine Eventually.of_forall fun ξ => by rw [norm_mul, norm_ePhase_ss, mul_one]
                · refine Eventually.of_forall fun ξ => ?_
                  have hph : Continuous (fun y : Space d => ePhase (r * ‖ξ‖ + inner ℝ y ξ)) := by
                    unfold ePhase; fun_prop
                  exact continuous_const.mul hph
              rw [lintegral_const_mul _ (hhw_r_cont.eNorm.measurable.pow_const _)]
              congr 1; exact lintegral_congr fun y => by rw [hhw_conv y]
          _ ≤ ENNReal.ofReal (Cw0 ^ qCrit d) *
                (ENNReal.ofReal (C_K ^ qCrit d) * ∫⁻ x : Space d, ‖g x‖ₑ ^ qCrit d) :=
              mul_le_mul' le_rfl hyoung
          _ = ENNReal.ofReal (Cw0 ^ qCrit d * C_K ^ qCrit d) * ∫⁻ x : Space d, ‖g x‖ₑ ^ qCrit d := by
              rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      calc ∫⁻ r in Icc (-2 : ℝ) 2, ∫⁻ y : Space d, ‖v y r‖ₑ ^ qCrit d
          ≤ ∫⁻ _r in Icc (-2 : ℝ) 2,
              ENNReal.ofReal (Cw0 ^ qCrit d * C_K ^ qCrit d) * ∫⁻ x : Space d, ‖g x‖ₑ ^ qCrit d :=
            setLIntegral_mono' measurableSet_Icc hslice_r
        _ = (ENNReal.ofReal (Cw0 ^ qCrit d * C_K ^ qCrit d) * ∫⁻ x : Space d, ‖g x‖ₑ ^ qCrit d) *
              volume (Icc (-2 : ℝ) 2) := by simp
        _ = ENNReal.ofReal (4 * Cw0 ^ qCrit d * C_K ^ qCrit d) * ∫⁻ x : Space d, ‖g x‖ₑ ^ qCrit d := by
            rw [Real.volume_Icc, show (2 : ℝ) - (-2 : ℝ) = 4 by norm_num, mul_right_comm,
                ← ENNReal.ofReal_mul (by positivity)]
            congr 2; ring
    -- Term 2: Dyadic shells `Ipos k` and `Ineg k` via `hLS_bound` (`σ = 1` and `σ = -1`)
    have hdyad_bound : ∀ (σ : ℤ), (σ = 1 ∨ σ = -1) → ∀ k : ℕ,
        let V : ℝ := (2 : ℝ) ^ (k + 1)
        ∫⁻ z : Space d × ℝ,
          ‖w₀ (((σ : ℝ) * z.2) / L) * halfWave ((σ : ℝ) * z.2) (freqProj χ₁ (fun x => g x)) z.1‖ₑ ^ qCrit d
          ∂(volume.prod (volume.restrict (Icc V (2 * V)))) ≤
        ENNReal.ofReal ((Cw2 * C_LS) ^ qCrit d *
          ((1 + V / L) ^ (-(2 * qCrit d)) * V * lLog V ^ 2)) *
          ∫⁻ x : Space d, ‖g x‖ₑ ^ qCrit d := by
      intro σ hσ k V
      have hV2 : (2 : ℝ) ≤ V := by
        dsimp only [V]
        have : 1 ≤ k + 1 := by omega
        calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
          _ ≤ (2 : ℝ) ^ (k + 1) := pow_le_pow_right₀ (by norm_num) this
      have hLS_k := hLS_bound V hV2 σ hσ g
      have hq_ne0 : ENNReal.ofReal (qCrit d) ≠ 0 := (ENNReal.ofReal_pos.mpr hq0).ne'
      have hq_netop : ENNReal.ofReal (qCrit d) ≠ ⊤ := ENNReal.ofReal_ne_top
      have hhw_meas : AEStronglyMeasurable
          (fun z : Space d × ℝ => halfWave ((σ : ℝ) * z.2) (freqProj χ₁ (fun x => g x)) z.1)
          (volume.prod (volume.restrict (Icc V (2 * V)))) := by
        let h_g : Space d → ℂ := fun ξ => χ₁ ξ * fourierTransform (fun x => g x) ξ
        have hhg_cd : ContDiff ℝ (∞ : WithTop ℕ∞) h_g := by
          have h_eq : h_g = fun ξ => χ₁ ξ * (𝓕 g : 𝓢(Space d, ℂ)) ξ := by
            ext ξ; simp only [h_g, SchwartzMap.fourier_coe, fourier_space_eq_ss]
          rw [h_eq]
          exact hχ₁_cd.mul ((𝓕 g : 𝓢(Space d, ℂ)).smooth ⊤)
        let h_g_sch : 𝓢(Space d, ℂ) := (hχ₁_cs.mul_right).toSchwartzMap hhg_cd
        have hfreq_hat : ∀ ξ : Space d, fourierTransform (freqProj χ₁ (fun x => g x)) ξ = h_g ξ := by
          intro ξ
          have hfreq : freqProj χ₁ (fun x => g x) = fun x => (𝓕⁻ h_g_sch : 𝓢(Space d, ℂ)) x := by
            ext x; unfold freqProj; rw [SchwartzMap.fourierInv_coe, fourierInv_space_eq_ss]; rfl
          rw [hfreq, ← fourier_space_eq_ss]
          change (𝓕 (𝓕⁻ h_g_sch)) ξ = h_g_sch ξ
          rw [fourier_fourierInv_eq]
        have hcont : Continuous (fun z : Space d × ℝ => halfWave ((σ : ℝ) * z.2) (freqProj χ₁ (fun x => g x)) z.1) := by
          have heq : (fun z : Space d × ℝ => halfWave ((σ : ℝ) * z.2) (freqProj χ₁ (fun x => g x)) z.1) =
              (fun z : Space d × ℝ => ∫ ξ : Space d, h_g ξ * ePhase (((σ : ℝ) * z.2) * ‖ξ‖ + inner ℝ z.1 ξ)) := by
            ext z; unfold halfWave invFourierTransform
            refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
            dsimp only
            rw [hfreq_hat ξ, ePhase_add_ss]; ring
          rw [heq]
          refine MeasureTheory.continuous_of_dominated (bound := fun ξ => ‖h_g ξ‖) ?_ ?_
            (h_g_sch.integrable (μ := volume)).norm ?_
          · intro z
            have hph : Continuous (fun ξ : Space d => ePhase (((σ : ℝ) * z.2) * ‖ξ‖ + inner ℝ z.1 ξ)) := by
              unfold ePhase; fun_prop
            exact (hhg_cd.continuous.mul hph).aestronglyMeasurable
          · intro z; refine Eventually.of_forall fun ξ => by rw [norm_mul, norm_ePhase_ss, mul_one]
          · refine Eventually.of_forall fun ξ => ?_
            have hph : Continuous (fun z : Space d × ℝ => ePhase (((σ : ℝ) * z.2) * ‖ξ‖ + inner ℝ z.1 ξ)) := by
              unfold ePhase; fun_prop
            exact continuous_const.mul hph
        exact hcont.aestronglyMeasurable
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq_ne0 hq_netop hhw_meas,
          eLpNorm_eq_lintegral_rpow_eNorm_toReal hq_ne0 hq_netop g.continuous.aestronglyMeasurable,
          ENNReal.toReal_ofReal hq0.le] at hLS_k
      have hLS_pow := ENNReal.rpow_le_rpow hLS_k hq0.le
      rw [← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne', ENNReal.rpow_one,
          ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ← ENNReal.rpow_mul,
          one_div_mul_cancel hq0.ne', ENNReal.rpow_one,
          ENNReal.ofReal_rpow_of_nonneg (by
            have : 0 < lLog V := by linarith [lLog_pos (by linarith : (0 : ℝ) ≤ V)]
            positivity) hq0.le] at hLS_pow
      have hLS_simp : (C_LS * V ^ (1 / qCrit d) * lLog V ^ (2 / qCrit d)) ^ qCrit d =
          C_LS ^ qCrit d * V * lLog V ^ 2 := by
        have hVpos : 0 < V := by linarith
        have hlpos : 0 < lLog V := by linarith [lLog_pos hVpos.le]
        rw [Real.mul_rpow (by positivity) (by positivity),
            Real.mul_rpow hCLS_pos.le (by positivity),
            ← Real.rpow_mul hVpos.le, one_div_mul_cancel hq0.ne', Real.rpow_one,
            ← Real.rpow_mul hlpos.le, div_mul_cancel₀ 2 hq0.ne',
            show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      rw [hLS_simp] at hLS_pow
      have hw_on : ∀ z : Space d × ℝ, z.2 ∈ Icc V (2 * V) →
          ‖w₀ (((σ : ℝ) * z.2) / L)‖ₑ ^ qCrit d ≤
            ENNReal.ofReal (Cw2 ^ qCrit d * (1 + V / L) ^ (-(2 * qCrit d))) := by
        intro z hz
        rw [← ofReal_norm_eq_eNorm_ss, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq0.le]
        refine ENNReal.ofReal_le_ofReal ?_
        have habs : |((σ : ℝ) * z.2) / L| ≥ V / L := by
          have hσ1 : |(σ : ℝ)| = 1 := by rcases hσ with rfl | rfl <;> norm_num
          rw [abs_div, abs_mul, hσ1, one_mul, abs_of_pos (by linarith [hz.1]),
              abs_of_pos (by linarith : (0 : ℝ) < L)]
          exact div_le_div_of_nonneg_right hz.1 (by linarith)
        have hw1 : ‖w₀ (((σ : ℝ) * z.2) / L)‖ ≤ Cw2 * (1 + V / L) ^ (-(2 : ℝ)) := by
          refine (hCw2 _).trans (mul_le_mul_of_nonneg_left ?_ hCw2_pos.le)
          have hle : 1 + V / L ≤ 1 + ‖((σ : ℝ) * z.2) / L‖ := by
            rw [Real.norm_eq_abs]; linarith
          exact Real.rpow_le_rpow_of_nonpos (by positivity) hle (by norm_num)
        calc ‖w₀ (((σ : ℝ) * z.2) / L)‖ ^ qCrit d
            ≤ (Cw2 * (1 + V / L) ^ (-(2 : ℝ))) ^ qCrit d :=
              Real.rpow_le_rpow (norm_nonneg _) hw1 hq0.le
          _ = Cw2 ^ qCrit d * (1 + V / L) ^ (-(2 * qCrit d)) := by
              rw [Real.mul_rpow hCw2_pos.le (by positivity), ← Real.rpow_mul (by positivity)]
              congr 2; ring
      have hae_Icc : ∀ᵐ z ∂((volume : Measure (Space d)).prod (volume.restrict (Icc V (2 * V)))),
          z.2 ∈ Icc V (2 * V) := by
        have h1 : ∀ᵐ r ∂(volume.restrict (Icc V (2 * V))), r ∈ Icc V (2 * V) :=
          ae_restrict_mem measurableSet_Icc
        exact Measure.quasiMeasurePreserving_snd.ae h1
      calc ∫⁻ z : Space d × ℝ,
              ‖w₀ (((σ : ℝ) * z.2) / L) * halfWave ((σ : ℝ) * z.2) (freqProj χ₁ (fun x => g x)) z.1‖ₑ ^ qCrit d
              ∂(volume.prod (volume.restrict (Icc V (2 * V))))
          ≤ ∫⁻ z : Space d × ℝ,
              ENNReal.ofReal (Cw2 ^ qCrit d * (1 + V / L) ^ (-(2 * qCrit d))) *
                ‖halfWave ((σ : ℝ) * z.2) (freqProj χ₁ (fun x => g x)) z.1‖ₑ ^ qCrit d
              ∂(volume.prod (volume.restrict (Icc V (2 * V)))) := by
            refine lintegral_mono_ae (hae_Icc.mono fun z hz => ?_)
            rw [eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ hq0.le]
            exact mul_le_mul' (hw_on z hz) le_rfl
        _ = ENNReal.ofReal (Cw2 ^ qCrit d * (1 + V / L) ^ (-(2 * qCrit d))) *
              ∫⁻ z : Space d × ℝ,
                ‖halfWave ((σ : ℝ) * z.2) (freqProj χ₁ (fun x => g x)) z.1‖ₑ ^ qCrit d
                ∂(volume.prod (volume.restrict (Icc V (2 * V)))) :=
            lintegral_const_mul'' _ (hhw_meas.enorm.pow_const _)
        _ ≤ ENNReal.ofReal (Cw2 ^ qCrit d * (1 + V / L) ^ (-(2 * qCrit d))) *
              (ENNReal.ofReal (C_LS ^ qCrit d * V * lLog V ^ 2) * ∫⁻ x : Space d, ‖g x‖ₑ ^ qCrit d) :=
            mul_le_mul' le_rfl hLS_pow
        _ = ENNReal.ofReal ((Cw2 * C_LS) ^ qCrit d *
              ((1 + V / L) ^ (-(2 * qCrit d)) * V * lLog V ^ 2)) *
              ∫⁻ x : Space d, ‖g x‖ₑ ^ qCrit d := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
            congr 2
            rw [Real.mul_rpow hCw2_pos.le hCLS_pos.le]; ring
    -- Sum `(1 + 2^(k+1)/L)^(-2 q_c) * 2^(k+1) * lLog(2^(k+1))^2 ≤ 20 * L * lLog L ^ 2`
    have hsum_dyad : (∑' k : ℕ, ENNReal.ofReal (((1 + (2 : ℝ) ^ (k + 1) / L) ^ (-(2 * qCrit d)) *
        (2 : ℝ) ^ (k + 1) * lLog ((2 : ℝ) ^ (k + 1)) ^ 2))) ≤ ENNReal.ofReal (20 * L * lLog L ^ 2) := by
      refine ENNReal.tsum_le_of_sum_range_le fun N => ?_
      rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ => by
        have : 0 < lLog ((2 : ℝ) ^ (k + 1)) := by linarith [lLog_pos (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (k + 1))]
        positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      let s_lo := (Finset.range N).filter (fun k => (2 : ℝ) ^ (k + 1) ≤ L)
      let s_hi := (Finset.range N).filter (fun k => ¬ (2 : ℝ) ^ (k + 1) ≤ L)
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.range N) (fun k => (2 : ℝ) ^ (k + 1) ≤ L)]
      have hlo_sum : ∑ k ∈ s_lo, (1 + (2 : ℝ) ^ (k + 1) / L) ^ (-(2 * qCrit d)) *
          (2 : ℝ) ^ (k + 1) * lLog ((2 : ℝ) ^ (k + 1)) ^ 2 ≤ 2 * L * lLog L ^ 2 := by
        have h1 : ∑ k ∈ s_lo, (1 + (2 : ℝ) ^ (k + 1) / L) ^ (-(2 * qCrit d)) *
            (2 : ℝ) ^ (k + 1) * lLog ((2 : ℝ) ^ (k + 1)) ^ 2 ≤
            (∑ k ∈ s_lo, (2 : ℝ) ^ (k + 1)) * lLog L ^ 2 := by
          rw [Finset.sum_mul]
          refine Finset.sum_le_sum fun k hk => ?_
          have hkle : (2 : ℝ) ^ (k + 1) ≤ L := (Finset.mem_filter.mp hk).2
          have hdec1 : (1 + (2 : ℝ) ^ (k + 1) / L) ^ (-(2 * qCrit d)) ≤ 1 :=
            Real.rpow_le_one_of_one_le_of_nonpos (by linarith [show 0 ≤ (2 : ℝ) ^ (k + 1) / L by positivity]) (by linarith)
          have hl_le : lLog ((2 : ℝ) ^ (k + 1)) ≤ lLog L := lLog_mono (by positivity) hkle
          have hl_nn : 0 ≤ lLog ((2 : ℝ) ^ (k + 1)) := by linarith [lLog_pos (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (k + 1))]
          have hl_sq : lLog ((2 : ℝ) ^ (k + 1)) ^ 2 ≤ lLog L ^ 2 := pow_le_pow_left₀ hl_nn hl_le 2
          calc (1 + (2 : ℝ) ^ (k + 1) / L) ^ (-(2 * qCrit d)) * (2 : ℝ) ^ (k + 1) *
                  lLog ((2 : ℝ) ^ (k + 1)) ^ 2
              ≤ 1 * (2 : ℝ) ^ (k + 1) * lLog L ^ 2 := by gcongr
            _ = (2 : ℝ) ^ (k + 1) * lLog L ^ 2 := by ring
        have h2 : ∑ k ∈ s_lo, (2 : ℝ) ^ (k + 1) ≤ 2 * L := by
          rcases s_lo.eq_empty_or_nonempty with hse | hsne
          · rw [hse, Finset.sum_empty]; linarith
          · let kmax := s_lo.max' hsne
            have hsub : s_lo ⊆ Finset.range (kmax + 1) := fun k hk =>
              Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_max' s_lo k hk))
            have hkmax_le : (2 : ℝ) ^ (kmax + 1) ≤ L :=
              (Finset.mem_filter.mp (Finset.max'_mem s_lo hsne)).2
            calc ∑ k ∈ s_lo, (2 : ℝ) ^ (k + 1)
                ≤ ∑ k ∈ Finset.range (kmax + 1), (2 : ℝ) ^ (k + 1) :=
                  Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
              _ = 2 * ∑ k ∈ Finset.range (kmax + 1), (2 : ℝ) ^ k := by
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by rw [pow_succ]; ring
              _ = 2 * ((2 : ℝ) ^ (kmax + 1) - 1) := by
                  rw [geom_sum_eq (by norm_num)]; ring
              _ ≤ 2 * L := by linarith
        refine h1.trans ?_
        have : 0 ≤ lLog L ^ 2 := sq_nonneg _
        nlinarith
      have hhi_sum : ∑ k ∈ s_hi, (1 + (2 : ℝ) ^ (k + 1) / L) ^ (-(2 * qCrit d)) *
          (2 : ℝ) ^ (k + 1) * lLog ((2 : ℝ) ^ (k + 1)) ^ 2 ≤ 16 * L * lLog L ^ 2 := by
        let mfn : ℕ → ℕ := fun k => Nat.log 2 (Nat.floor ((2 : ℝ) ^ (k + 1) / L))
        have hinj : Set.InjOn mfn (s_hi : Set ℕ) := by
          intro k₁ hk₁ k₂ hk₂ heq
          have h1gt : 1 < (2 : ℝ) ^ (k₁ + 1) / L := (one_lt_div (by linarith)).mpr (not_le.mp (Finset.mem_filter.mp hk₁).2)
          have h2gt : 1 < (2 : ℝ) ^ (k₂ + 1) / L := (one_lt_div (by linarith)).mpr (not_le.mp (Finset.mem_filter.mp hk₂).2)
          have hb1 : (2 : ℝ) ^ mfn k₁ ≤ (2 : ℝ) ^ (k₁ + 1) / L ∧ (2 : ℝ) ^ (k₁ + 1) / L < 2 * (2 : ℝ) ^ mfn k₁ := by
            have hfl := Nat.floor_pos.mpr h1gt.le
            have hlo : (2 : ℝ) ^ mfn k₁ ≤ (Nat.floor ((2 : ℝ) ^ (k₁ + 1) / L) : ℝ) := by
              dsimp only [mfn]
              exact_mod_cast Nat.pow_log_le_self 2 hfl.ne'
            have hhi : (Nat.floor ((2 : ℝ) ^ (k₁ + 1) / L) : ℝ) + 1 ≤ 2 * (2 : ℝ) ^ mfn k₁ := by
              have : Nat.floor ((2 : ℝ) ^ (k₁ + 1) / L) + 1 ≤ 2 ^ (mfn k₁ + 1) :=
                Nat.lt_pow_succ_log_self (by norm_num) _
              have hR : (Nat.floor ((2 : ℝ) ^ (k₁ + 1) / L) : ℝ) + 1 ≤ (2 : ℝ) ^ (mfn k₁ + 1) := by exact_mod_cast this
              rw [pow_succ (2 : ℝ) (mfn k₁), mul_comm ((2 : ℝ) ^ mfn k₁) 2] at hR; exact hR
            exact ⟨hlo.trans (Nat.floor_le (by positivity)), (Nat.lt_floor_add_one _).trans_le hhi⟩
          have hb2 : (2 : ℝ) ^ mfn k₂ ≤ (2 : ℝ) ^ (k₂ + 1) / L ∧ (2 : ℝ) ^ (k₂ + 1) / L < 2 * (2 : ℝ) ^ mfn k₂ := by
            have hfl := Nat.floor_pos.mpr h2gt.le
            have hlo : (2 : ℝ) ^ mfn k₂ ≤ (Nat.floor ((2 : ℝ) ^ (k₂ + 1) / L) : ℝ) := by
              dsimp only [mfn]
              exact_mod_cast Nat.pow_log_le_self 2 hfl.ne'
            have hhi : (Nat.floor ((2 : ℝ) ^ (k₂ + 1) / L) : ℝ) + 1 ≤ 2 * (2 : ℝ) ^ mfn k₂ := by
              have : Nat.floor ((2 : ℝ) ^ (k₂ + 1) / L) + 1 ≤ 2 ^ (mfn k₂ + 1) :=
                Nat.lt_pow_succ_log_self (by norm_num) _
              have hR : (Nat.floor ((2 : ℝ) ^ (k₂ + 1) / L) : ℝ) + 1 ≤ (2 : ℝ) ^ (mfn k₂ + 1) := by exact_mod_cast this
              rw [pow_succ (2 : ℝ) (mfn k₂), mul_comm ((2 : ℝ) ^ mfn k₂) 2] at hR; exact hR
            exact ⟨hlo.trans (Nat.floor_le (by positivity)), (Nat.lt_floor_add_one _).trans_le hhi⟩
          rw [heq] at hb1
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have h2x : 2 * ((2 : ℝ) ^ (k₁ + 1) / L) ≤ (2 : ℝ) ^ (k₂ + 1) / L := by
              have : k₁ + 2 ≤ k₂ + 1 := by omega
              have hpow : (2 : ℝ) ^ (k₁ + 2) ≤ (2 : ℝ) ^ (k₂ + 1) := pow_le_pow_right₀ (by norm_num) this
              rw [show k₁ + 2 = (k₁ + 1) + 1 by omega, pow_succ, mul_comm] at hpow
              have hdiv := div_le_div_of_nonneg_right hpow (by linarith : (0 : ℝ) ≤ L)
              simpa [mul_div_assoc] using hdiv
            linarith [hb1.1, hb2.2, h2x]
          · have h2x : 2 * ((2 : ℝ) ^ (k₂ + 1) / L) ≤ (2 : ℝ) ^ (k₁ + 1) / L := by
              have : k₂ + 2 ≤ k₁ + 1 := by omega
              have hpow : (2 : ℝ) ^ (k₂ + 2) ≤ (2 : ℝ) ^ (k₁ + 1) := pow_le_pow_right₀ (by norm_num) this
              rw [show k₂ + 2 = (k₂ + 1) + 1 by omega, pow_succ, mul_comm] at hpow
              have hdiv := div_le_div_of_nonneg_right hpow (by linarith : (0 : ℝ) ≤ L)
              simpa [mul_div_assoc] using hdiv
            linarith [hb2.1, hb1.2, h2x]
        have hterm_hi : ∀ k ∈ s_hi,
            (1 + (2 : ℝ) ^ (k + 1) / L) ^ (-(2 * qCrit d)) * (2 : ℝ) ^ (k + 1) *
              lLog ((2 : ℝ) ^ (k + 1)) ^ 2 ≤
            8 * L * lLog L ^ 2 * ((1 / 2 : ℝ) ^ mfn k) := by
          intro k hk
          have hgt : L < (2 : ℝ) ^ (k + 1) := not_le.mp (Finset.mem_filter.mp hk).2
          have h1gt : 1 < (2 : ℝ) ^ (k + 1) / L := (one_lt_div (by linarith)).mpr hgt
          have hfl := Nat.floor_pos.mpr h1gt.le
          have hlo : (2 : ℝ) ^ mfn k ≤ (2 : ℝ) ^ (k + 1) / L := by
            have : (2 : ℝ) ^ mfn k ≤ (Nat.floor ((2 : ℝ) ^ (k + 1) / L) : ℝ) := by
              dsimp only [mfn]
              exact_mod_cast Nat.pow_log_le_self 2 hfl.ne'
            exact this.trans (Nat.floor_le (by positivity))
          have hhi : (2 : ℝ) ^ (k + 1) / L ≤ 2 * (2 : ℝ) ^ mfn k := by
            have : Nat.floor ((2 : ℝ) ^ (k + 1) / L) + 1 ≤ 2 ^ (mfn k + 1) :=
              Nat.lt_pow_succ_log_self (by norm_num) _
            have hR : (Nat.floor ((2 : ℝ) ^ (k + 1) / L) : ℝ) + 1 ≤ (2 : ℝ) ^ (mfn k + 1) := by exact_mod_cast this
            rw [pow_succ (2 : ℝ) (mfn k), mul_comm ((2 : ℝ) ^ mfn k) 2] at hR
            linarith [Nat.lt_floor_add_one ((2 : ℝ) ^ (k + 1) / L), hR]
          have hV_le : (2 : ℝ) ^ (k + 1) ≤ (2 : ℝ) ^ (mfn k + 1) * L := by
            rw [pow_succ (2 : ℝ) (mfn k), mul_comm ((2 : ℝ) ^ mfn k) 2]
            exact (div_le_iff₀ (by linarith : (0 : ℝ) < L)).mp hhi
          have hdec : (1 + (2 : ℝ) ^ (k + 1) / L) ^ (-(2 * qCrit d)) ≤ ((2 : ℝ) ^ mfn k) ^ (-(4 : ℝ)) := by
            have h1 : (2 : ℝ) ^ mfn k ≤ 1 + (2 : ℝ) ^ (k + 1) / L := by linarith
            calc (1 + (2 : ℝ) ^ (k + 1) / L) ^ (-(2 * qCrit d))
                ≤ ((2 : ℝ) ^ mfn k) ^ (-(2 * qCrit d)) :=
                  Real.rpow_le_rpow_of_nonpos (by positivity) h1 (by linarith)
              _ ≤ ((2 : ℝ) ^ mfn k) ^ (-(4 : ℝ)) :=
                  Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num)) (by linarith)
          have hl_bound : lLog ((2 : ℝ) ^ (k + 1)) ≤ ((mfn k + 1 : ℕ) + 1 : ℝ) * lLog L :=
            (lLog_mono (by positivity) hV_le).trans (lLog_mul_pow_le hL (mfn k + 1))
          have hl_sq : lLog ((2 : ℝ) ^ (k + 1)) ^ 2 ≤ ((mfn k + 2 : ℝ) ^ 2) * lLog L ^ 2 := by
            have hnn : 0 ≤ lLog ((2 : ℝ) ^ (k + 1)) := by linarith [lLog_pos (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (k + 1))]
            have hcast : ((mfn k + 1 : ℕ) + 1 : ℝ) = (mfn k : ℝ) + 2 := by push_cast; ring
            rw [hcast] at hl_bound
            calc lLog ((2 : ℝ) ^ (k + 1)) ^ 2
                ≤ (((mfn k : ℝ) + 2) * lLog L) ^ 2 := pow_le_pow_left₀ hnn hl_bound 2
              _ = ((mfn k : ℝ) + 2) ^ 2 * lLog L ^ 2 := mul_pow _ _ _
          have hsq4 : ((mfn k : ℝ) + 2) ^ 2 ≤ 4 * (4 : ℝ) ^ mfn k := by
            have h4 := nat_sq_le_four_pow (mfn k + 1)
            push_cast at h4
            rw [pow_succ (4 : ℝ) (mfn k), mul_comm ((4 : ℝ) ^ mfn k) 4] at h4
            have heq2 : ((mfn k : ℝ) + 2) ^ 2 = ((mfn k : ℝ) + 1 + 1) ^ 2 := by ring
            rw [heq2]; exact h4
          have hpow_alg : ((2 : ℝ) ^ mfn k) ^ (-(4 : ℝ)) * ((2 : ℝ) ^ (mfn k + 1) * L) * (4 * (4 : ℝ) ^ mfn k) =
              8 * L * ((1 / 2 : ℝ) ^ mfn k) := by
            have hrpow4 : ((2 : ℝ) ^ mfn k) ^ (-(4 : ℝ)) = (((2 : ℝ) ^ mfn k) ^ 4)⁻¹ := by
              rw [Real.rpow_neg (by positivity)]
              norm_cast
            have h4eq : (4 : ℝ) ^ mfn k = ((2 : ℝ) ^ mfn k) ^ 2 := by
              rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm, pow_mul]
            have hne : (2 : ℝ) ^ mfn k ≠ 0 := by positivity
            rw [hrpow4, pow_succ, h4eq, one_div, inv_pow]
            field_simp
            ring
          calc (1 + (2 : ℝ) ^ (k + 1) / L) ^ (-(2 * qCrit d)) * (2 : ℝ) ^ (k + 1) *
                  lLog ((2 : ℝ) ^ (k + 1)) ^ 2
              ≤ ((2 : ℝ) ^ mfn k) ^ (-(4 : ℝ)) * ((2 : ℝ) ^ (mfn k + 1) * L) *
                  ((4 * (4 : ℝ) ^ mfn k) * lLog L ^ 2) := by
                have h1 : lLog ((2 : ℝ) ^ (k + 1)) ^ 2 ≤ (4 * (4 : ℝ) ^ mfn k) * lLog L ^ 2 :=
                  hl_sq.trans (mul_le_mul_of_nonneg_right hsq4 (sq_nonneg _))
                gcongr
            _ = (((2 : ℝ) ^ mfn k) ^ (-(4 : ℝ)) * ((2 : ℝ) ^ (mfn k + 1) * L) * (4 * (4 : ℝ) ^ mfn k)) *
                  lLog L ^ 2 := by ring
            _ = 8 * L * lLog L ^ 2 * ((1 / 2 : ℝ) ^ mfn k) := by rw [hpow_alg]; ring
        have hgeom_hi : ∑ k ∈ s_hi, ((1 / 2 : ℝ) ^ mfn k) ≤ 2 := by
          have himg : ∑ k ∈ s_hi, ((1 / 2 : ℝ) ^ mfn k) = ∑ m ∈ s_hi.image mfn, ((1 / 2 : ℝ) ^ m) :=
            (Finset.sum_image (fun a ha b hb h => hinj ha hb h)).symm
          rw [himg]
          rcases (s_hi.image mfn).eq_empty_or_nonempty with hse | hsne
          · rw [hse, Finset.sum_empty]; norm_num
          · let Mmax := (s_hi.image mfn).max' hsne + 1
            have hsub : s_hi.image mfn ⊆ Finset.range Mmax := fun m hm =>
              Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_max' _ m hm))
            calc ∑ m ∈ s_hi.image mfn, ((1 / 2 : ℝ) ^ m)
                ≤ ∑ m ∈ Finset.range Mmax, ((1 / 2 : ℝ) ^ m) :=
                  Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
              _ = 2 * (1 - ((1 / 2 : ℝ) ^ Mmax)) := by rw [geom_sum_eq (by norm_num)]; ring
              _ ≤ 2 := by linarith [pow_nonneg (show (0 : ℝ) ≤ 1 / 2 by norm_num) Mmax]
        calc ∑ k ∈ s_hi, (1 + (2 : ℝ) ^ (k + 1) / L) ^ (-(2 * qCrit d)) * (2 : ℝ) ^ (k + 1) *
                lLog ((2 : ℝ) ^ (k + 1)) ^ 2
            ≤ ∑ k ∈ s_hi, 8 * L * lLog L ^ 2 * ((1 / 2 : ℝ) ^ mfn k) :=
              Finset.sum_le_sum hterm_hi
          _ = 8 * L * lLog L ^ 2 * ∑ k ∈ s_hi, ((1 / 2 : ℝ) ^ mfn k) := by rw [← Finset.mul_sum]
          _ ≤ 8 * L * lLog L ^ 2 * 2 := mul_le_mul_of_nonneg_left hgeom_hi (by positivity)
          _ = 16 * L * lLog L ^ 2 := by ring
      have : 0 ≤ L * lLog L ^ 2 := by positivity
      linarith
    -- Combine `I0`, `⋃ k, Ipos k`, `⋃ k, Ineg k`
    have hIpos_eq : ∀ k : ℕ,
        ∫⁻ z in Ipos k, ‖v z.1 z.2‖ₑ ^ qCrit d ∂(volume.prod volume) =
          ∫⁻ z : Space d × ℝ,
            ‖w₀ (((1 : ℤ) : ℝ) * z.2 / L) * halfWave (((1 : ℤ) : ℝ) * z.2) (freqProj χ₁ (fun x => g x)) z.1‖ₑ ^ qCrit d
            ∂(volume.prod (volume.restrict (Icc ((2 : ℝ) ^ (k + 1)) (2 * (2 : ℝ) ^ (k + 1))))) := by
      intro k
      have hrest : (volume.prod volume).restrict (Ipos k) =
          volume.prod (volume.restrict (Icc ((2 : ℝ) ^ (k + 1)) (2 * (2 : ℝ) ^ (k + 1)))) := by
        rw [← Measure.prod_restrict, Measure.restrict_univ]
      rw [hrest]
      refine lintegral_congr fun z => ?_
      simp [v]
    have hIneg_eq : ∀ k : ℕ,
        ∫⁻ z in Ineg k, ‖v z.1 z.2‖ₑ ^ qCrit d ∂(volume.prod volume) =
          ∫⁻ z : Space d × ℝ,
            ‖w₀ (((-1 : ℤ) : ℝ) * z.2 / L) * halfWave (((-1 : ℤ) : ℝ) * z.2) (freqProj χ₁ (fun x => g x)) z.1‖ₑ ^ qCrit d
            ∂(volume.prod (volume.restrict (Icc ((2 : ℝ) ^ (k + 1)) (2 * (2 : ℝ) ^ (k + 1))))) := by
      intro k
      have hmeas_v : Measurable (fun z : Space d × ℝ => ‖v z.1 z.2‖ₑ ^ qCrit d) :=
        hv_cont.eNorm.measurable.pow_const _
      have hrest1 : (volume.prod volume).restrict (Ineg k) =
          volume.prod (volume.restrict (Icc (-(2 * (2 : ℝ) ^ (k + 1))) (-((2 : ℝ) ^ (k + 1))))) := by
        rw [← Measure.prod_restrict, Measure.restrict_univ]
      have hmeas_vneg : Measurable (fun z : Space d × ℝ => ‖v z.1 (-z.2)‖ₑ ^ qCrit d) :=
        (hv_cont.comp (continuous_fst.prodMk continuous_snd.neg)).eNorm.measurable.pow_const _
      have hrhs_eq : (fun z : Space d × ℝ =>
            ‖w₀ (((-1 : ℤ) : ℝ) * z.2 / L) * halfWave (((-1 : ℤ) : ℝ) * z.2) (freqProj χ₁ (fun x => g x)) z.1‖ₑ ^ qCrit d) =
          (fun z : Space d × ℝ => ‖v z.1 (-z.2)‖ₑ ^ qCrit d) := by
        ext z; simp [v]
      rw [hrest1, hrhs_eq, lintegral_prod_symm _ hmeas_v.aemeasurable,
          lintegral_prod_symm _ hmeas_vneg.aemeasurable]
      have hneg_map : Measure.map (fun r : ℝ => -r)
          (volume.restrict (Icc ((2 : ℝ) ^ (k + 1)) (2 * (2 : ℝ) ^ (k + 1)))) =
          volume.restrict (Icc (-(2 * (2 : ℝ) ^ (k + 1))) (-((2 : ℝ) ^ (k + 1)))) := by
        have hmp : MeasurePreserving (fun r : ℝ => -r) volume volume := Measure.measurePreserving_neg volume
        have himg : (fun r : ℝ => -r) ⁻¹' Icc (-(2 * (2 : ℝ) ^ (k + 1))) (-((2 : ℝ) ^ (k + 1))) =
            Icc ((2 : ℝ) ^ (k + 1)) (2 * (2 : ℝ) ^ (k + 1)) := by
          ext r; simp only [Set.mem_preimage, Set.mem_Icc]
          constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
        rw [← himg]
        exact (hmp.restrict_preimage_emb (MeasurableEquiv.neg ℝ).measurableEmbedding _).map_eq
      rw [← hneg_map, lintegral_map (Measurable.lintegral_prod_left' hmeas_v) measurable_neg]
    have hIpos_sum : ∫⁻ z in ⋃ k : ℕ, Ipos k, ‖v z.1 z.2‖ₑ ^ qCrit d ∂(volume.prod volume) ≤
        ENNReal.ofReal ((Cw2 * C_LS) ^ qCrit d * (20 * L * lLog L ^ 2)) *
          ∫⁻ x : Space d, ‖g x‖ₑ ^ qCrit d := by
      calc ∫⁻ z in ⋃ k : ℕ, Ipos k, ‖v z.1 z.2‖ₑ ^ qCrit d ∂(volume.prod volume)
          ≤ ∑' k : ℕ, ∫⁻ z in Ipos k, ‖v z.1 z.2‖ₑ ^ qCrit d ∂(volume.prod volume) :=
            lintegral_iUnion_le _ _
        _ ≤ ∑' k : ℕ, (ENNReal.ofReal ((Cw2 * C_LS) ^ qCrit d) * ∫⁻ x : Space d, ‖g x‖ₑ ^ qCrit d) *
              ENNReal.ofReal ((1 + (2 : ℝ) ^ (k + 1) / L) ^ (-(2 * qCrit d)) *
                (2 : ℝ) ^ (k + 1) * lLog ((2 : ℝ) ^ (k + 1)) ^ 2) := by
            have hterm : ∀ k : ℕ, ∫⁻ z in Ipos k, ‖v z.1 z.2‖ₑ ^ qCrit d ∂(volume.prod volume) ≤
                (ENNReal.ofReal ((Cw2 * C_LS) ^ qCrit d) * ∫⁻ x : Space d, ‖g x‖ₑ ^ qCrit d) *
                  ENNReal.ofReal ((1 + (2 : ℝ) ^ (k + 1) / L) ^ (-(2 * qCrit d)) *
                    (2 : ℝ) ^ (k + 1) * lLog ((2 : ℝ) ^ (k + 1)) ^ 2) := fun k => by
              rw [hIpos_eq k]
              refine (hdyad_bound 1 (Or.inl rfl) k).trans ?_
              rw [ENNReal.ofReal_mul (by positivity), mul_right_comm]
            rw [tsum_eq_iSup_sum, tsum_eq_iSup_sum]
            exact iSup_le fun s => le_iSup_of_le s (Finset.sum_le_sum fun k _ => hterm k)
        _ = (ENNReal.ofReal ((Cw2 * C_LS) ^ qCrit d) * ∫⁻ x : Space d, ‖g x‖ₑ ^ qCrit d) *
              ∑' k : ℕ, ENNReal.ofReal ((1 + (2 : ℝ) ^ (k + 1) / L) ^ (-(2 * qCrit d)) *
                (2 : ℝ) ^ (k + 1) * lLog ((2 : ℝ) ^ (k + 1)) ^ 2) := ENNReal.tsum_mul_left
        _ ≤ (ENNReal.ofReal ((Cw2 * C_LS) ^ qCrit d) * ∫⁻ x : Space d, ‖g x‖ₑ ^ qCrit d) *
              ENNReal.ofReal (20 * L * lLog L ^ 2) := mul_le_mul' le_rfl hsum_dyad
        _ = ENNReal.ofReal ((Cw2 * C_LS) ^ qCrit d * (20 * L * lLog L ^ 2)) *
              ∫⁻ x : Space d, ‖g x‖ₑ ^ qCrit d := by
            rw [mul_right_comm, ← ENNReal.ofReal_mul (by positivity)]
    have hIneg_sum : ∫⁻ z in ⋃ k : ℕ, Ineg k, ‖v z.1 z.2‖ₑ ^ qCrit d ∂(volume.prod volume) ≤
        ENNReal.ofReal ((Cw2 * C_LS) ^ qCrit d * (20 * L * lLog L ^ 2)) *
          ∫⁻ x : Space d, ‖g x‖ₑ ^ qCrit d := by
      calc ∫⁻ z in ⋃ k : ℕ, Ineg k, ‖v z.1 z.2‖ₑ ^ qCrit d ∂(volume.prod volume)
          ≤ ∑' k : ℕ, ∫⁻ z in Ineg k, ‖v z.1 z.2‖ₑ ^ qCrit d ∂(volume.prod volume) :=
            lintegral_iUnion_le _ _
        _ ≤ ∑' k : ℕ, (ENNReal.ofReal ((Cw2 * C_LS) ^ qCrit d) * ∫⁻ x : Space d, ‖g x‖ₑ ^ qCrit d) *
              ENNReal.ofReal ((1 + (2 : ℝ) ^ (k + 1) / L) ^ (-(2 * qCrit d)) *
                (2 : ℝ) ^ (k + 1) * lLog ((2 : ℝ) ^ (k + 1)) ^ 2) := by
            have hterm : ∀ k : ℕ, ∫⁻ z in Ineg k, ‖v z.1 z.2‖ₑ ^ qCrit d ∂(volume.prod volume) ≤
                (ENNReal.ofReal ((Cw2 * C_LS) ^ qCrit d) * ∫⁻ x : Space d, ‖g x‖ₑ ^ qCrit d) *
                  ENNReal.ofReal ((1 + (2 : ℝ) ^ (k + 1) / L) ^ (-(2 * qCrit d)) *
                    (2 : ℝ) ^ (k + 1) * lLog ((2 : ℝ) ^ (k + 1)) ^ 2) := fun k => by
              rw [hIneg_eq k]
              refine (hdyad_bound (-1) (Or.inr rfl) k).trans ?_
              rw [ENNReal.ofReal_mul (by positivity), mul_right_comm]
            rw [tsum_eq_iSup_sum, tsum_eq_iSup_sum]
            exact iSup_le fun s => le_iSup_of_le s (Finset.sum_le_sum fun k _ => hterm k)
        _ = (ENNReal.ofReal ((Cw2 * C_LS) ^ qCrit d) * ∫⁻ x : Space d, ‖g x‖ₑ ^ qCrit d) *
              ∑' k : ℕ, ENNReal.ofReal ((1 + (2 : ℝ) ^ (k + 1) / L) ^ (-(2 * qCrit d)) *
                (2 : ℝ) ^ (k + 1) * lLog ((2 : ℝ) ^ (k + 1)) ^ 2) := ENNReal.tsum_mul_left
        _ ≤ (ENNReal.ofReal ((Cw2 * C_LS) ^ qCrit d) * ∫⁻ x : Space d, ‖g x‖ₑ ^ qCrit d) *
              ENNReal.ofReal (20 * L * lLog L ^ 2) := mul_le_mul' le_rfl hsum_dyad
        _ = ENNReal.ofReal ((Cw2 * C_LS) ^ qCrit d * (20 * L * lLog L ^ 2)) *
              ∫⁻ x : Space d, ‖g x‖ₑ ^ qCrit d := by
            rw [mul_right_comm, ← ENNReal.ofReal_mul (by positivity)]
    have hL_ge1 : (1 : ℝ) ≤ L * lLog L ^ 2 := by
      have hl1 : 1 ≤ lLog L := (lLog_pos (by linarith)).le
      have hl_sq : 1 ≤ lLog L ^ 2 := by nlinarith
      nlinarith
    calc ∫⁻ z : Space d × ℝ, ‖v z.1 z.2‖ₑ ^ qCrit d ∂(volume.prod volume)
        = ∫⁻ z in Set.univ, ‖v z.1 z.2‖ₑ ^ qCrit d ∂(volume.prod volume) := (setLIntegral_univ _).symm
      _ ≤ ∫⁻ z in I0 ∪ (⋃ k : ℕ, Ipos k) ∪ (⋃ k : ℕ, Ineg k),
            ‖v z.1 z.2‖ₑ ^ qCrit d ∂(volume.prod volume) := lintegral_mono_set hcov
      _ ≤ (∫⁻ z in I0, ‖v z.1 z.2‖ₑ ^ qCrit d ∂(volume.prod volume) +
            ∫⁻ z in ⋃ k : ℕ, Ipos k, ‖v z.1 z.2‖ₑ ^ qCrit d ∂(volume.prod volume)) +
            ∫⁻ z in ⋃ k : ℕ, Ineg k, ‖v z.1 z.2‖ₑ ^ qCrit d ∂(volume.prod volume) :=
          (lintegral_union_le _ _ _).trans (add_le_add (lintegral_union_le _ _ _) le_rfl)
      _ ≤ (ENNReal.ofReal (4 * Cw0 ^ qCrit d * C_K ^ qCrit d) * (∫⁻ x : Space d, ‖g x‖ₑ ^ qCrit d) +
            ENNReal.ofReal ((Cw2 * C_LS) ^ qCrit d * (20 * L * lLog L ^ 2)) * (∫⁻ x : Space d, ‖g x‖ₑ ^ qCrit d)) +
            ENNReal.ofReal ((Cw2 * C_LS) ^ qCrit d * (20 * L * lLog L ^ 2)) * (∫⁻ x : Space d, ‖g x‖ₑ ^ qCrit d) :=
          add_le_add (add_le_add hI0_bound hIpos_sum) hIneg_sum
      _ = ENNReal.ofReal (4 * Cw0 ^ qCrit d * C_K ^ qCrit d +
            2 * (Cw2 * C_LS) ^ qCrit d * (20 * L * lLog L ^ 2)) * ∫⁻ x : Space d, ‖g x‖ₑ ^ qCrit d := by
          rw [← add_mul, ← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity),
              ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 2; ring
      _ ≤ ENNReal.ofReal (C_v_q * L * lLog L ^ 2) * ∫⁻ x : Space d, ‖g x‖ₑ ^ qCrit d := by
          refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
          dsimp only [C_v_q]
          have h4nn : 0 ≤ 4 * Cw0 ^ qCrit d * C_K ^ qCrit d := by positivity
          nlinarith
  -- Step 4: Assemble `hholder_fin` + `hsamp` + `hv_int_bound` + `single_scale_exponent_identity`
  have hq_ne0 : ENNReal.ofReal (qCrit d) ≠ 0 := (ENNReal.ofReal_pos.mpr hq0).ne'
  have hq_netop : ENNReal.ofReal (qCrit d) ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq_ne0 hq_netop g.continuous.aestronglyMeasurable,
      ENNReal.toReal_ofReal hq0.le]
  have hv_sum_rpow : ENNReal.ofReal ((∑ P ∈ Pset, ‖v P.1 P.2‖ ^ qCrit d) ^ (1 / qCrit d)) ≤
      ENNReal.ofReal ((I_Φ ^ (qCrit d / pCrit d) * C_pack * C_v_q) ^ (1 / qCrit d) *
        L ^ (1 / qCrit d) * lLog L ^ (2 / qCrit d)) *
        (∫⁻ x : Space d, ‖g x‖ₑ ^ qCrit d) ^ (1 / qCrit d) := by
    have hcomb : ENNReal.ofReal (∑ P ∈ Pset, ‖v P.1 P.2‖ ^ qCrit d) ≤
        ENNReal.ofReal ((I_Φ ^ (qCrit d / pCrit d) * C_pack * C_v_q) * (L * lLog L ^ 2)) *
          ∫⁻ x : Space d, ‖g x‖ₑ ^ qCrit d := by
      refine hsamp.trans ((mul_le_mul' le_rfl hv_int_bound).trans (le_of_eq ?_))
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      congr 2; ring
    have hpow := ENNReal.rpow_le_rpow hcomb (by positivity : (0 : ℝ) ≤ 1 / qCrit d)
    rw [ENNReal.ofReal_rpow_of_nonneg (Finset.sum_nonneg fun _ _ => by positivity) (by positivity),
        ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
        ENNReal.ofReal_rpow_of_nonneg (by
          have : 0 < lLog L := by linarith [lLog_pos (by linarith : (0 : ℝ) ≤ L)]
          positivity) (by positivity)] at hpow
    refine hpow.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl)
    have hlpos : 0 < lLog L := by linarith [lLog_pos (by linarith : (0 : ℝ) ≤ L)]
    rw [Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by linarith : (0 : ℝ) ≤ L) (sq_nonneg _),
        ← Real.rpow_two (lLog L), ← Real.rpow_mul hlpos.le,
        show (2 : ℝ) * (1 / qCrit d) = 2 / qCrit d by ring]
    exact le_of_eq (by ring)
  calc ENNReal.ofReal ‖∫ x : Space d, g x * star (F x)‖
      ≤ ENNReal.ofReal ((2 * L) ^ sDecay d * (∑ P ∈ Pset, ‖a P‖ ^ pCrit d) ^ (1 / pCrit d) *
          (∑ P ∈ Pset, ‖v P.1 P.2‖ ^ qCrit d) ^ (1 / qCrit d)) :=
        ENNReal.ofReal_le_ofReal hholder_fin
    _ = ENNReal.ofReal ((2 * L) ^ sDecay d * (∑ P ∈ Pset, ‖a P‖ ^ pCrit d) ^ (1 / pCrit d)) *
          ENNReal.ofReal ((∑ P ∈ Pset, ‖v P.1 P.2‖ ^ qCrit d) ^ (1 / qCrit d)) :=
        ENNReal.ofReal_mul (mul_nonneg (by positivity) (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => by positivity) _))
    _ ≤ ENNReal.ofReal ((2 * L) ^ sDecay d * (∑ P ∈ Pset, ‖a P‖ ^ pCrit d) ^ (1 / pCrit d)) *
          (ENNReal.ofReal ((I_Φ ^ (qCrit d / pCrit d) * C_pack * C_v_q) ^ (1 / qCrit d) *
            L ^ (1 / qCrit d) * lLog L ^ (2 / qCrit d)) *
            (∫⁻ x : Space d, ‖g x‖ₑ ^ qCrit d) ^ (1 / qCrit d)) :=
        mul_le_mul' le_rfl hv_sum_rpow
    _ = ENNReal.ofReal K_rhs * (∫⁻ x : Space d, ‖g x‖ₑ ^ qCrit d) ^ (1 / qCrit d) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (mul_nonneg (by positivity)
          (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => by positivity) _))]
        congr 2
        dsimp only [K_rhs, C_final]
        rw [Real.mul_rpow (by norm_num) (by linarith)]
        have hL_comb : L ^ sDecay d * L ^ (1 / qCrit d) = L ^ (((d : ℝ) - 1) / pCrit d) := by
          rw [← Real.rpow_add (by linarith), hs_id]
        calc 2 ^ sDecay d * L ^ sDecay d * (∑ P ∈ Pset, ‖a P‖ ^ pCrit d) ^ (1 / pCrit d) *
              ((I_Φ ^ (qCrit d / pCrit d) * C_pack * C_v_q) ^ (1 / qCrit d) *
                L ^ (1 / qCrit d) * lLog L ^ (2 / qCrit d))
            = 2 ^ sDecay d * (I_Φ ^ (qCrit d / pCrit d) * C_pack * C_v_q) ^ (1 / qCrit d) *
                lLog L ^ (2 / qCrit d) * (L ^ sDecay d * L ^ (1 / qCrit d)) *
                (∑ P ∈ Pset, ‖a P‖ ^ pCrit d) ^ (1 / pCrit d) := by ring
          _ = 2 ^ sDecay d * (I_Φ ^ (qCrit d / pCrit d) * C_pack * C_v_q) ^ (1 / qCrit d) *
                lLog L ^ (2 / qCrit d) * L ^ (((d : ℝ) - 1) / pCrit d) *
                (∑ P ∈ Pset, ‖a P‖ ^ pCrit d) ^ (1 / pCrit d) := by rw [hL_comb]

end

end ZeroLossLocalSmoothing.Proofs

