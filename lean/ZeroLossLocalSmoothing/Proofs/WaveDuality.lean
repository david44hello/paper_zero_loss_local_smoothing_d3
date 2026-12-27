-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ZeroLossLocalSmoothing.Proofs.LocalSmoothing
import all ZeroLossLocalSmoothing.Proofs.LocalSmoothingKernel
import all ZeroLossLocalSmoothing.Proofs.LocalSmoothing

/-!
# Duality for Theorem 1.2(i)

Each annular wave is paired with a separate polar multiple of the same test function.
Absolute summability for Schwartz data lets us pair the whole series at once.
The input estimate uses index `k` for frequency `k + 1`. Frequencies 0 and 1 are
bounded separately so the reproducing multipliers involve only annular pieces.
-/

open Finset MeasureTheory Set
open scoped ENNReal ContDiff Pointwise

namespace ZeroLossLocalSmoothing.Proofs

noncomputable section

/-- The phase is zero at the zeros of the wave. -/
private def wavePolar (v : ℂ) : ℂ := v / (‖v‖ : ℂ)

private lemma norm_wavePolar_le (v : ℂ) : ‖wavePolar v‖ ≤ 1 := by
  rw [wavePolar, norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
  by_cases hv : ‖v‖ = 0
  · simp [hv]
  · exact (div_self hv).le

private lemma pair_wavePolar (v w : ℂ) :
    v * starRingEnd ℂ (wavePolar v * w) = (‖v‖ : ℂ) * starRingEnd ℂ w := by
  by_cases hv : v = 0
  · simp [hv]
  rw [map_mul, ← mul_assoc, wavePolar, map_div₀, Complex.conj_ofReal,
    ← mul_div_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow,
    sq, mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hv))]

private lemma sm_wavePolar {α : Type*} [MeasurableSpace α] {u : α → ℂ}
    (hu : StronglyMeasurable u) : StronglyMeasurable (fun z => wavePolar (u z)) :=
  (hu.measurable.div (Complex.continuous_ofReal.measurable.comp hu.norm.measurable)).stronglyMeasurable

private lemma sm_dyadicWavePiece_succ {d : ℕ} (part : RadialDyadicPartition d)
    (f : SchwartzMap (Space d) ℂ) (j : ℕ) :
    StronglyMeasurable (dyadicWavePiece part (j + 1) f) := by
  unfold dyadicWavePiece invFourierTransform
  simp only [Nat.succ_ne_zero, ↓reduceIte]
  have h1 : Continuous fun w : (Space d × ℝ) × Space d => ePhase (w.1.2 * ‖w.2‖) :=
    continuous_ePhase.comp ((continuous_snd.comp continuous_fst).mul continuous_snd.norm)
  have h2 : Continuous fun w : (Space d × ℝ) × Space d => ePhase (inner ℝ w.1.1 w.2) :=
    continuous_ePhase.comp (continuous_inner.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd))
  have h3 : StronglyMeasurable fun w : (Space d × ℝ) × Space d =>
      part.η ((2 : ℝ) ^ (-((j + 1 : ℕ) : ℤ)) • w.2) * fourierTransform (fun x => f x) w.2 :=
    ((part.smooth.continuous.comp (continuous_const_smul _)).stronglyMeasurable.mul
      (stronglyMeasurable_fourierTransform_schwartz f)).comp_measurable measurable_snd
  exact ((h1.stronglyMeasurable.mul h3).mul h2.stronglyMeasurable).integral_prod_right'

/-- A summable majorant independent of space and time, by twofold annular overlap. -/
private lemma dyadicWave_majorant {d : ℕ} (part : RadialDyadicPartition d)
    (f : SchwartzMap (Space d) ℂ) :
    ∃ M : ℕ → ℝ, Summable M ∧
      ∀ j z, ‖dyadicWavePiece part (j + 2) f z‖ ≤ M j := by
  obtain ⟨Mη, hMη⟩ := eta_bounded part
  have hMη0 : 0 ≤ Mη := (norm_nonneg _).trans (hMη 0)
  obtain ⟨gf, hgf⟩ := exists_schwartz_fourierTransform f
  let waveK : ℕ → Space d × ℝ → ℂ := fun j z =>
    invFourierTransform (fun ξ => ePhase (z.2 * ‖ξ‖) *
      (part.η ((2 : ℝ) ^ (-((j + 2 : ℕ) : ℤ)) • ξ) * fourierTransform (fun x => f x) ξ)) z.1
  have heta_sum_le : ∀ ξ : Space d, ∑' j : ℕ, ‖part.η ((2 : ℝ) ^ (-((j + 2 : ℕ) : ℤ)) • ξ)‖ ≤ 2 * Mη := by
    intro ξ
    by_cases hex : ∃ j : ℕ, part.η ((2 : ℝ) ^ (-((j + 2 : ℕ) : ℤ)) • ξ) ≠ 0
    · classical
      let j₀ := Nat.find hex
      have hj₀ := Nat.find_spec hex
      have hs0 : (1 / 2 : ℝ) < ‖(2 : ℝ) ^ (-((j₀ + 2 : ℕ) : ℤ)) • ξ‖ ∧ ‖(2 : ℝ) ^ (-((j₀ + 2 : ℕ) : ℤ)) • ξ‖ < 2 :=
        part.supp_annulus (subset_tsupport _ (Function.mem_support.mpr hj₀))
      rw [norm_two_zpow_smul] at hs0
      have hzero : ∀ j : ℕ, j ∉ ({j₀, j₀ + 1} : Finset ℕ) →
          ‖part.η ((2 : ℝ) ^ (-((j + 2 : ℕ) : ℤ)) • ξ)‖ = 0 := by
        intro j hj
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
        by_cases hlt : j < j₀
        · have h0 : part.η ((2 : ℝ) ^ (-((j + 2 : ℕ) : ℤ)) • ξ) = 0 := not_not.mp (Nat.find_min hex hlt)
          rw [h0, norm_zero]
        · have hge : j₀ + 2 ≤ j := by omega
          have hnorm_le : ‖(2 : ℝ) ^ (-((j + 2 : ℕ) : ℤ)) • ξ‖ ≤ 1 / 2 := by
            rw [norm_two_zpow_smul]
            have hpow : (2 : ℝ) ^ (-((j + 2 : ℕ) : ℤ)) ≤ (2 : ℝ) ^ (-((j₀ + 2 : ℕ) : ℤ)) / 4 := by
              have h1 : (2 : ℝ) ^ (-((j + 2 : ℕ) : ℤ)) ≤ (2 : ℝ) ^ (-((j₀ + 4 : ℕ) : ℤ)) :=
                zpow_le_zpow_right₀ (by norm_num) (by omega)
              have h2 : (2 : ℝ) ^ (-((j₀ + 4 : ℕ) : ℤ)) = (2 : ℝ) ^ (-((j₀ + 2 : ℕ) : ℤ)) / 4 := by
                rw [show -((j₀ + 4 : ℕ) : ℤ) = -((j₀ + 2 : ℕ) : ℤ) - 2 by omega, zpow_sub₀ (by norm_num)]
                norm_num
              linarith
            nlinarith [norm_nonneg ξ, hs0.2]
          rw [eta_eq_zero_of_norm_le part hnorm_le, norm_zero]
      rw [tsum_eq_sum hzero, Finset.sum_pair (by omega)]
      linarith [hMη ((2 : ℝ) ^ (-((j₀ + 2 : ℕ) : ℤ)) • ξ), hMη ((2 : ℝ) ^ (-((j₀ + 1 + 2 : ℕ) : ℤ)) • ξ)]
    · push Not at hex
      simp only [hex, norm_zero, tsum_zero]; positivity
  have hwaveK_bd : ∀ (j : ℕ) (z : Space d × ℝ),
      ‖waveK j z‖ ≤ ∫ ξ : Space d, ‖part.η ((2 : ℝ) ^ (-((j + 2 : ℕ) : ℤ)) • ξ)‖ * ‖gf ξ‖ := by
    intro j z
    unfold waveK invFourierTransform
    refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
      (Filter.Eventually.of_forall fun _ => norm_nonneg _)
      ((gf.integrable.norm.const_mul Mη).mono'
        (((part.smooth.continuous.comp (continuous_const_smul _)).norm.mul gf.continuous.norm).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun ξ => by
          rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
          exact mul_le_mul_of_nonneg_right (hMη _) (norm_nonneg _)))
      (Filter.Eventually.of_forall fun ξ => by
        dsimp only; rw [norm_mul, norm_mul, norm_mul, norm_ePhase, norm_ePhase, one_mul, mul_one, hgf ξ]))
  let M_j : ℕ → ℝ := fun j => ∫ ξ : Space d, ‖part.η ((2 : ℝ) ^ (-((j + 2 : ℕ) : ℤ)) • ξ)‖ * ‖gf ξ‖
  have hMj_sbl : Summable M_j := by
    have hle : ∑' j : ℕ, ENNReal.ofReal (M_j j) < ⊤ := by
      have heq : ∀ j : ℕ, ENNReal.ofReal (M_j j) =
          ∫⁻ ξ : Space d, ‖part.η ((2 : ℝ) ^ (-((j + 2 : ℕ) : ℤ)) • ξ)‖ₑ * ‖gf ξ‖ₑ := by
        intro j; dsimp only [M_j]
        have hint_Mj : Integrable (fun ξ : Space d => ‖part.η ((2 : ℝ) ^ (-((j + 2 : ℕ) : ℤ)) • ξ)‖ * ‖gf ξ‖) volume :=
          (gf.integrable.norm.const_mul Mη).mono'
            ((Continuous.mul ((part.smooth.continuous.comp (continuous_const_smul _)).norm) gf.continuous.norm).aestronglyMeasurable)
            (Filter.Eventually.of_forall fun ξ => by
              rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
              exact mul_le_mul_of_nonneg_right (hMη _) (norm_nonneg _))
        rw [ofReal_integral_eq_lintegral_ofReal hint_Mj
          (Filter.Eventually.of_forall fun ξ => mul_nonneg (norm_nonneg _) (norm_nonneg _))]
        refine lintegral_congr fun ξ => ?_
        rw [ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, ofReal_norm]
      simp_rw [heq]
      have hts_swap : (∑' j : ℕ, ∫⁻ ξ : Space d, ‖part.η ((2 : ℝ) ^ (-((j + 2 : ℕ) : ℤ)) • ξ)‖ₑ * ‖gf ξ‖ₑ) =
          ∫⁻ ξ : Space d, ∑' j : ℕ, ‖part.η ((2 : ℝ) ^ (-((j + 2 : ℕ) : ℤ)) • ξ)‖ₑ * ‖gf ξ‖ₑ :=
        (lintegral_tsum (f := fun j ξ => ‖part.η ((2 : ℝ) ^ (-((j + 2 : ℕ) : ℤ)) • ξ)‖ₑ * ‖gf ξ‖ₑ)
          fun j => (((part.smooth.continuous.comp (continuous_const_smul _)).measurable.eNorm).mul
            gf.continuous.measurable.eNorm).aemeasurable).symm
      rw [hts_swap]
      have hpt : ∀ ξ : Space d,
          (∑' j : ℕ, ‖part.η ((2 : ℝ) ^ (-((j + 2 : ℕ) : ℤ)) • ξ)‖ₑ * ‖gf ξ‖ₑ) ≤
          ENNReal.ofReal (2 * Mη) * ‖gf ξ‖ₑ := by
        intro ξ; rw [ENNReal.tsum_mul_right]
        refine mul_le_mul' ?_ le_rfl
        have hsbl_ξ : Summable fun j : ℕ => ‖part.η ((2 : ℝ) ^ (-((j + 2 : ℕ) : ℤ)) • ξ)‖ := by
          exact ((summable_eta_nat part ξ).comp_injective
            (show Function.Injective (fun j : ℕ => j + 1) from Nat.succ_injective)).norm
        rw [show (∑' j : ℕ, ‖part.η ((2 : ℝ) ^ (-((j + 2 : ℕ) : ℤ)) • ξ)‖ₑ) =
            ENNReal.ofReal (∑' j : ℕ, ‖part.η ((2 : ℝ) ^ (-((j + 2 : ℕ) : ℤ)) • ξ)‖) by
          rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => norm_nonneg _) hsbl_ξ]
          exact tsum_congr fun _ => (ofReal_norm _).symm]
        exact ENNReal.ofReal_le_ofReal (heta_sum_le ξ)
      exact (lintegral_mono hpt).trans_lt (by
        rw [lintegral_const_mul _ gf.continuous.measurable.eNorm]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lintegral_enorm_schwartz_lt_top gf))
    have h1 := ENNReal.summable_toReal hle.ne
    refine h1.congr fun j => ENNReal.toReal_ofReal (integral_nonneg fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
  exact ⟨M_j, hMj_sbl, hwaveK_bd⟩

/-- Absolute convergence prevents the real series from taking the nonsummable default. -/
public theorem summable_norm_dyadicWavePiece {d : ℕ} (part : RadialDyadicPartition d)
    (f : SchwartzMap (Space d) ℂ) (z : Space d × ℝ) :
    Summable (fun k => ‖dyadicWavePiece part k f z‖) := by
  obtain ⟨M, hM, hdom⟩ := dyadicWave_majorant part f
  exact (summable_nat_add_iff 2).mp
    (hM.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => hdom j z))

/-- A Schwartz cutoff equal to one on the active annulus, built from its three neighbors. -/
private lemma dyadicWave_reproduce {d : ℕ} (part : RadialDyadicPartition d)
    (f : SchwartzMap (Space d) ℂ) :
    ∀ j : ℕ, ∃ Qj : SchwartzMap (Space d) ℂ,
      (∀ ξ : Space d, fourierTransform (fun x => Qj x) ξ =
        bumpAnnulus part ((2 : ℝ) ^ (-((j + 2 : ℕ) : ℤ)) • ξ) * fourierTransform (fun x => f x) ξ) ∧
      (∀ x : Space d, Qj x =
        inhomLPPiece part (j + 1) f x + inhomLPPiece part (j + 2) f x + inhomLPPiece part (j + 3) f x) := by
  intro j
  obtain ⟨Mη, hMη⟩ := eta_bounded part
  let s : ℝ := (2 : ℝ) ^ ((j + 2 : ℕ) : ℤ)
  have hs : 0 < s := by positivity
  let ψfn : Space d → ℂ := fun ξ =>
    bumpAnnulus part ((2 : ℝ) ^ (-((j + 2 : ℕ) : ℤ)) • ξ) * (FourierTransform.fourier f : SchwartzMap (Space d) ℂ) ξ
  have hψ_cpt : HasCompactSupport ψfn := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Space d) (4 * s)) fun ξ hξ => ?_
    rw [mem_closedBall_zero_iff]; by_contra h
    refine Function.mem_support.mp hξ ?_
    have h4 : 4 ≤ ‖(2 : ℝ) ^ (-((j + 2 : ℕ) : ℤ)) • ξ‖ := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), zpow_neg]
      exact le_of_lt (by rw [inv_mul_eq_div, lt_div_iff₀ hs]; exact not_le.mp h)
    dsimp only [ψfn]; rw [bumpAnnulus_eq_zero_of_le_norm part h4, zero_mul]
  have hψ_sm : ContDiff ℝ (∞ : WithTop ℕ∞) ψfn := by
    have hb_sm : ContDiff ℝ (∞ : WithTop ℕ∞) (bumpAnnulus part) := by
      unfold bumpAnnulus
      exact ((part.smooth.comp (contDiff_const_smul _)).add
        (part.smooth.comp (contDiff_const_smul _))).add
        (part.smooth.comp (contDiff_const_smul _))
    exact (hb_sm.comp (contDiff_const_smul _)).mul (FourierTransform.fourier f : SchwartzMap (Space d) ℂ).smooth'
  let ψj : SchwartzMap (Space d) ℂ := hψ_cpt.toSchwartzMap hψ_sm
  let Qj : SchwartzMap (Space d) ℂ := FourierTransformInv.fourierInv ψj
  refine ⟨Qj, fun ξ => ?_, fun x => ?_⟩
  · rw [fourierTransform_fourierInv ψj ξ]
    change bumpAnnulus part ((2 : ℝ) ^ (-((j + 2 : ℕ) : ℤ)) • ξ) *
      (FourierTransform.fourier f : SchwartzMap (Space d) ℂ) ξ = _
    rw [SchwartzMap.fourier_coe, ← fourierTransform_eq]
  · have hinv : Qj x = invFourierTransform (fun ξ => ψj ξ) x := by
      rw [invFourierTransform_eq]
      exact congrFun (SchwartzMap.fourierInv_coe ψj) x
    rw [hinv]
    have h1 : (fun ξ => ψj ξ) = fun ξ =>
        part.η ((2 : ℝ) ^ (-((j + 1 : ℕ) : ℤ)) • ξ) * fourierTransform (fun y => f y) ξ +
        part.η ((2 : ℝ) ^ (-((j + 2 : ℕ) : ℤ)) • ξ) * fourierTransform (fun y => f y) ξ +
        part.η ((2 : ℝ) ^ (-((j + 3 : ℕ) : ℤ)) • ξ) * fourierTransform (fun y => f y) ξ := by
      funext ξ
      change bumpAnnulus part ((2 : ℝ) ^ (-((j + 2 : ℕ) : ℤ)) • ξ) *
        (FourierTransform.fourier f : SchwartzMap (Space d) ℂ) ξ = _
      rw [SchwartzMap.fourier_coe, ← fourierTransform_eq]; unfold bumpAnnulus
      rw [smul_smul, smul_smul, smul_smul, ← zpow_add₀ (by norm_num), ← zpow_add₀ (by norm_num),
        ← zpow_add₀ (by norm_num)]
      have ha : (1 : ℤ) + -((j + 2 : ℕ) : ℤ) = -((j + 1 : ℕ) : ℤ) := by omega
      have hb : (0 : ℤ) + -((j + 2 : ℕ) : ℤ) = -((j + 2 : ℕ) : ℤ) := by omega
      have hc : (-1 : ℤ) + -((j + 2 : ℕ) : ℤ) = -((j + 3 : ℕ) : ℤ) := by omega
      rw [ha, hb, hc]; ring
    rw [h1]
    unfold inhomLPPiece; simp only [Nat.succ_ne_zero, ↓reduceIte]
    unfold freqProj invFourierTransform
    have hi : ∀ m : ℕ, Integrable (fun ξ : Space d =>
        (part.η ((2 : ℝ) ^ (-(m : ℤ)) • ξ) * fourierTransform (fun y => f y) ξ) * ePhase (inner ℝ x ξ)) volume := fun m => by
      have h0 := integrable_symbol_mul f (part.smooth.continuous.comp (continuous_const_smul ((2 : ℝ) ^ (-(m : ℤ))))).stronglyMeasurable
        (B := Mη) (fun ξ => hMη _) 0 x
      have he0 : ePhase 0 = 1 := by unfold ePhase; simp
      simpa [zero_mul, he0, one_mul] using h0
    have hadd_eq : (fun ξ : Space d =>
        (part.η ((2 : ℝ) ^ (-((j + 1 : ℕ) : ℤ)) • ξ) * fourierTransform (fun y => f y) ξ +
         part.η ((2 : ℝ) ^ (-((j + 2 : ℕ) : ℤ)) • ξ) * fourierTransform (fun y => f y) ξ +
         part.η ((2 : ℝ) ^ (-((j + 3 : ℕ) : ℤ)) • ξ) * fourierTransform (fun y => f y) ξ) * ePhase (inner ℝ x ξ)) =
        fun ξ =>
          ((part.η ((2 : ℝ) ^ (-((j + 1 : ℕ) : ℤ)) • ξ) * fourierTransform (fun y => f y) ξ) * ePhase (inner ℝ x ξ) +
           (part.η ((2 : ℝ) ^ (-((j + 2 : ℕ) : ℤ)) • ξ) * fourierTransform (fun y => f y) ξ) * ePhase (inner ℝ x ξ)) +
           (part.η ((2 : ℝ) ^ (-((j + 3 : ℕ) : ℤ)) • ξ) * fourierTransform (fun y => f y) ξ) * ePhase (inner ℝ x ξ) := by
      funext ξ; ring
    rw [hadd_eq, integral_add (f := fun ξ =>
        (part.η ((2 : ℝ) ^ (-((j + 1 : ℕ) : ℤ)) • ξ) * fourierTransform (fun y => f y) ξ) * ePhase (inner ℝ x ξ) +
        (part.η ((2 : ℝ) ^ (-((j + 2 : ℕ) : ℤ)) • ξ) * fourierTransform (fun y => f y) ξ) * ePhase (inner ℝ x ξ))
      (g := fun ξ => (part.η ((2 : ℝ) ^ (-((j + 3 : ℕ) : ℤ)) • ξ) * fourierTransform (fun y => f y) ξ) * ePhase (inner ℝ x ξ))
      ((hi (j + 1)).add (hi (j + 2))) (hi (j + 3)),
      integral_add (hi (j + 1)) (hi (j + 2))]

set_option maxHeartbeats 600000 in
/-- The Fourier pairing with the adjoint and the three-piece reproducing cutoff. -/
private lemma dyadicWave_pair {d : ℕ} (part : RadialDyadicPartition d)
    (f : SchwartzMap (Space d) ℂ) (Qj : ℕ → SchwartzMap (Space d) ℂ)
    (hQj_ft : ∀ j (ξ : Space d), fourierTransform (fun x => Qj j x) ξ =
      bumpAnnulus part ((2 : ℝ) ^ (-((j + 2 : ℕ) : ℤ)) • ξ) * fourierTransform (fun x => f x) ξ)
    (j : ℕ) (g : Space d × ℝ → ℂ) (M R : ℝ) (hg_sm : StronglyMeasurable g)
    (hM : ∀ z, ‖g z‖ ≤ M) (hsupp : ∀ y s, g (y, s) ≠ 0 → ‖y‖ ≤ R ∧ s ∈ Icc (1 : ℝ) 2) :
    ∫ t in Icc (1 : ℝ) 2, ∫ x : Space d, dyadicWavePiece part (j + 2) f (x, t) * starRingEnd ℂ (g (x, t)) =
      ∫ x : Space d, (Qj j) x * starRingEnd ℂ (dualWaveOp part (j + 2) g x) := by
  obtain ⟨Mη, hMη⟩ := eta_bounded part
  have hMη0 : 0 ≤ Mη := (norm_nonneg _).trans (hMη 0)
  obtain ⟨gf, hgf⟩ := exists_schwartz_fourierTransform f
  let waveK : ℕ → Space d × ℝ → ℂ := fun j z =>
    invFourierTransform (fun ξ => ePhase (z.2 * ‖ξ‖) *
      (part.η ((2 : ℝ) ^ (-((j + 2 : ℕ) : ℤ)) • ξ) * fourierTransform (fun x => f x) ξ)) z.1
  let s : ℝ := (2 : ℝ) ^ ((j + 2 : ℕ) : ℤ)
  have hs : 0 < s := by positivity
  -- Both sides equal `∫ t in Icc 1 2, ∫ ξ, ePhase (t * ‖ξ‖) * part.η (2^{-(j+2)} • ξ) * f̂ ξ * conj(ĝ (ξ, t))`.
  have hconj_ePhase : ∀ r : ℝ, starRingEnd ℂ (ePhase r) = ePhase (-r) := fun r => by
    rw [ePhase_eq, ePhase_eq, ← Complex.exp_conj]
    congr 1; simp [Complex.conj_ofReal, Complex.conj_I, map_ofNat]
  have hdom_g : ∀ t : ℝ, Integrable (fun x : Space d =>
      (Metric.closedBall (0 : Space d) R).indicator (fun _ => max M 0) x) volume := fun _ =>
    (integrableOn_const (hs := (isCompact_closedBall (0 : Space d) R).measure_lt_top.ne)).integrable_indicator
      measurableSet_closedBall
  have hLHS : ∫ t in Icc (1 : ℝ) 2, ∫ x : Space d, waveK j (x, t) * starRingEnd ℂ (g (x, t)) =
      ∫ t in Icc (1 : ℝ) 2, ∫ ξ : Space d,
        ePhase (t * ‖ξ‖) * (part.η ((2 : ℝ) ^ (-((j + 2 : ℕ) : ℤ)) • ξ) * fourierTransform (fun y => f y) ξ) *
          starRingEnd ℂ (fourierTransform (fun x => g (x, t)) ξ) := by
    refine setIntegral_congr_fun measurableSet_Icc fun t _ => ?_
    have hint_prod : Integrable (fun p : Space d × Space d =>
        (ePhase (t * ‖p.2‖) * (part.η ((2 : ℝ) ^ (-((j + 2 : ℕ) : ℤ)) • p.2) * fourierTransform (fun y => f y) p.2) *
          ePhase (inner ℝ p.1 p.2)) * starRingEnd ℂ (g (p.1, t))) (volume.prod volume) := by
      have hdom2 : Integrable (fun ξ : Space d => Mη * ‖gf ξ‖) volume := gf.integrable.norm.const_mul Mη
      have h1 : Continuous fun p : Space d × Space d => ePhase (t * ‖p.2‖) * ePhase (inner ℝ p.1 p.2) :=
        (continuous_ePhase.comp (continuous_const.mul continuous_snd.norm)).mul
          (continuous_ePhase.comp (continuous_inner.comp (continuous_fst.prodMk continuous_snd)))
      have h2 : StronglyMeasurable fun p : Space d × Space d =>
          part.η ((2 : ℝ) ^ (-((j + 2 : ℕ) : ℤ)) • p.2) * fourierTransform (fun y => f y) p.2 :=
        ((part.smooth.continuous.comp (continuous_const_smul _)).stronglyMeasurable.mul
          (stronglyMeasurable_fourierTransform_schwartz f)).comp_measurable measurable_snd
      have h3 : StronglyMeasurable fun p : Space d × Space d => starRingEnd ℂ (g (p.1, t)) :=
        Complex.continuous_conj.comp_stronglyMeasurable (hg_sm.comp_measurable (measurable_fst.prodMk measurable_const))
      have hsm_prod : StronglyMeasurable fun p : Space d × Space d =>
          (ePhase (t * ‖p.2‖) * (part.η ((2 : ℝ) ^ (-((j + 2 : ℕ) : ℤ)) • p.2) * fourierTransform (fun y => f y) p.2) *
            ePhase (inner ℝ p.1 p.2)) * starRingEnd ℂ (g (p.1, t)) := by
        have heq : (fun p : Space d × Space d =>
            (ePhase (t * ‖p.2‖) * (part.η ((2 : ℝ) ^ (-((j + 2 : ℕ) : ℤ)) • p.2) * fourierTransform (fun y => f y) p.2) *
              ePhase (inner ℝ p.1 p.2)) * starRingEnd ℂ (g (p.1, t))) = fun p =>
            ((ePhase (t * ‖p.2‖) * ePhase (inner ℝ p.1 p.2)) *
              (part.η ((2 : ℝ) ^ (-((j + 2 : ℕ) : ℤ)) • p.2) * fourierTransform (fun y => f y) p.2)) *
              starRingEnd ℂ (g (p.1, t)) := by funext p; ring
        rw [heq]; exact (h1.stronglyMeasurable.mul h2).mul h3
      refine ((hdom_g t).mul_prod hdom2).mono' hsm_prod.aestronglyMeasurable
        (Filter.Eventually.of_forall fun ⟨x, ξ⟩ => ?_)
      dsimp only
      rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_ePhase, norm_ePhase, Complex.norm_conj,
        one_mul, mul_one, hgf ξ]
      by_cases hx : ‖x‖ ≤ R
      · rw [Set.indicator_of_mem (mem_closedBall_zero_iff.mpr hx)]
        have h1' : ‖part.η ((2 : ℝ) ^ (-((j + 2 : ℕ) : ℤ)) • ξ)‖ * ‖gf ξ‖ ≤ Mη * ‖gf ξ‖ :=
          mul_le_mul_of_nonneg_right (hMη _) (norm_nonneg _)
        have h2' : ‖g (x, t)‖ ≤ max M 0 := (hM (x, t)).trans (le_max_left _ _)
        have h3' := mul_le_mul h2' h1' (by positivity) (le_max_right M 0)
        linarith
      · rw [Set.indicator_of_notMem (by rwa [mem_closedBall_zero_iff]), zero_mul]
        have h0 : g (x, t) = 0 := by by_contra hne; exact hx (hsupp x t hne).1
        rw [h0, norm_zero, mul_zero]
    calc ∫ x : Space d, waveK j (x, t) * starRingEnd ℂ (g (x, t))
        = ∫ x : Space d, ∫ ξ : Space d,
            (ePhase (t * ‖ξ‖) * (part.η ((2 : ℝ) ^ (-((j + 2 : ℕ) : ℤ)) • ξ) * fourierTransform (fun y => f y) ξ) *
              ePhase (inner ℝ x ξ)) * starRingEnd ℂ (g (x, t)) := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
          dsimp only [waveK]; unfold invFourierTransform; dsimp only; rw [← integral_mul_const]
      _ = ∫ ξ : Space d, ∫ x : Space d,
            (ePhase (t * ‖ξ‖) * (part.η ((2 : ℝ) ^ (-((j + 2 : ℕ) : ℤ)) • ξ) * fourierTransform (fun y => f y) ξ) *
              ePhase (inner ℝ x ξ)) * starRingEnd ℂ (g (x, t)) := integral_integral_swap hint_prod
      _ = ∫ ξ : Space d,
            ePhase (t * ‖ξ‖) * (part.η ((2 : ℝ) ^ (-((j + 2 : ℕ) : ℤ)) • ξ) * fourierTransform (fun y => f y) ξ) *
              starRingEnd ℂ (fourierTransform (fun x => g (x, t)) ξ) := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
          dsimp only
          rw [show fourierTransform (fun x => g (x, t)) ξ = ∫ x : Space d, g (x, t) * ePhase (-inner ℝ x ξ) from rfl,
            ← integral_conj, ← integral_const_mul]
          refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
          dsimp only; rw [map_mul, hconj_ePhase, neg_neg]; ring
  have hRHS : ∫ x : Space d, (Qj j) x * starRingEnd ℂ (dualWaveOp part (j + 2) g x) =
      ∫ t in Icc (1 : ℝ) 2, ∫ ξ : Space d,
        ePhase (t * ‖ξ‖) * (part.η ((2 : ℝ) ^ (-((j + 2 : ℕ) : ℤ)) • ξ) * fourierTransform (fun y => f y) ξ) *
          starRingEnd ℂ (fourierTransform (fun x => g (x, t)) ξ) := by
    set B_g : ℝ := max M 0 * (volume (Metric.closedBall (0 : Space d) R)).toReal
    have hBg0 : 0 ≤ B_g := by positivity
    have hFT_le : ∀ (t : ℝ) (ξ : Space d), ‖fourierTransform (fun y => g (y, t)) ξ‖ ≤ B_g := by
      intro t ξ; unfold fourierTransform
      refine ((norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
        (Filter.Eventually.of_forall fun _ => norm_nonneg _) (hdom_g t) (Filter.Eventually.of_forall fun y => by
          dsimp only; rw [norm_mul, norm_ePhase, mul_one]
          by_cases hy : ‖y‖ ≤ R
          · rw [Set.indicator_of_mem (mem_closedBall_zero_iff.mpr hy)]; exact (hM (y, t)).trans (le_max_left _ _)
          · rw [Set.indicator_of_notMem (by rwa [mem_closedBall_zero_iff])]
            have h0 : g (y, t) = 0 := by by_contra hne; exact hy (hsupp y t hne).1
            rw [h0, norm_zero]))).trans (le_of_eq ?_)
      rw [integral_indicator measurableSet_closedBall, setIntegral_const, smul_eq_mul, mul_comm, Measure.real_def]
    let μt : Measure ℝ := volume.restrict (Icc (1 : ℝ) 2)
    let G : Space d → ℝ × Space d → ℂ := fun x p =>
      ((Qj j) x * ePhase (-inner ℝ x p.2)) *
        (ePhase (p.1 * ‖p.2‖) * (part.η ((2 : ℝ) ^ (-((j + 2 : ℕ) : ℤ)) • p.2) *
          starRingEnd ℂ (fourierTransform (fun y => g (y, p.1)) p.2)))
    have hG_int : Integrable (fun w : Space d × (ℝ × Space d) => G w.1 w.2) (volume.prod (μt.prod volume)) := by
      have hFT_sm : StronglyMeasurable fun p : ℝ × Space d => fourierTransform (fun y => g (y, p.1)) p.2 := by
        unfold fourierTransform
        have h1 : StronglyMeasurable fun w : (ℝ × Space d) × Space d => g (w.2, w.1.1) :=
          hg_sm.comp_measurable (measurable_snd.prodMk (measurable_fst.comp measurable_fst))
        have h2 : Continuous fun w : (ℝ × Space d) × Space d => ePhase (-inner ℝ w.2 w.1.2) :=
          continuous_ePhase.comp (continuous_inner.comp (continuous_snd.prodMk (continuous_snd.comp continuous_fst))).neg
        exact (h1.mul h2.stronglyMeasurable).integral_prod_right'
      have hG_sm : StronglyMeasurable fun w : Space d × (ℝ × Space d) => G w.1 w.2 := by
        have hc1 : Continuous fun w : Space d × (ℝ × Space d) => (Qj j) w.1 * ePhase (-inner ℝ w.1 w.2.2) :=
          ((Qj j).continuous.comp continuous_fst).mul
            (continuous_ePhase.comp (continuous_inner.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))).neg)
        have hc2 : Continuous fun w : Space d × (ℝ × Space d) =>
            ePhase (w.2.1 * ‖w.2.2‖) * part.η ((2 : ℝ) ^ (-((j + 2 : ℕ) : ℤ)) • w.2.2) :=
          (continuous_ePhase.comp ((continuous_fst.comp continuous_snd).mul (continuous_snd.comp continuous_snd).norm)).mul
            (part.smooth.continuous.comp ((continuous_const_smul _).comp (continuous_snd.comp continuous_snd)))
        have h3 : StronglyMeasurable fun w : Space d × (ℝ × Space d) =>
            starRingEnd ℂ (fourierTransform (fun y => g (y, w.2.1)) w.2.2) :=
          (Complex.continuous_conj.comp_stronglyMeasurable hFT_sm).comp_measurable measurable_snd
        have heq : (fun w : Space d × (ℝ × Space d) => G w.1 w.2) = fun w =>
            ((Qj j) w.1 * ePhase (-inner ℝ w.1 w.2.2)) *
              ((ePhase (w.2.1 * ‖w.2.2‖) * part.η ((2 : ℝ) ^ (-((j + 2 : ℕ) : ℤ)) • w.2.2)) *
                starRingEnd ℂ (fourierTransform (fun y => g (y, w.2.1)) w.2.2)) := by
          funext w; dsimp only [G]; ring
        rw [heq]; exact hc1.stronglyMeasurable.mul (hc2.stronglyMeasurable.mul h3)
      have hdom_ξ : Integrable (fun ξ : Space d =>
          (Metric.closedBall (0 : Space d) (2 * s)).indicator (fun _ => Mη * B_g) ξ) volume :=
        (integrableOn_const (hs := (isCompact_closedBall (0 : Space d) (2 * s)).measure_lt_top.ne)).integrable_indicator
          measurableSet_closedBall
      have hdom_t : Integrable (fun _ : ℝ => (1 : ℝ)) μt :=
        integrableOn_const (hs := by rw [Real.volume_Icc]; norm_num)
      refine ((Qj j).integrable.norm.mul_prod (hdom_t.mul_prod hdom_ξ)).mono' hG_sm.aestronglyMeasurable
        (Filter.Eventually.of_forall fun ⟨x, t, ξ⟩ => ?_)
      dsimp only [G]
      rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_ePhase, norm_ePhase, Complex.norm_conj,
        mul_one, one_mul, one_mul]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      by_cases hξ : ‖ξ‖ ≤ 2 * s
      · rw [Set.indicator_of_mem (mem_closedBall_zero_iff.mpr hξ)]
        exact mul_le_mul (hMη _) (hFT_le t ξ) (norm_nonneg _) hMη0
      · rw [Set.indicator_of_notMem (by rwa [mem_closedBall_zero_iff])]
        have h2 : 2 ≤ ‖(2 : ℝ) ^ (-((j + 2 : ℕ) : ℤ)) • ξ‖ := by
          rw [norm_smul, Real.norm_of_nonneg (by positivity), zpow_neg]
          exact le_of_lt (by rw [inv_mul_eq_div, lt_div_iff₀ hs]; exact not_le.mp hξ)
        rw [eta_eq_zero_of_le_norm part h2, norm_zero, zero_mul]
    have hG_slice : ∀ x : Space d,
        (Qj j) x * starRingEnd ℂ (dualWaveOp part (j + 2) g x) = ∫ p : ℝ × Space d, G x p ∂(μt.prod volume) := by
      intro x
      have hGx_int : Integrable (fun p : ℝ × Space d => G x p) (μt.prod volume) := by
        have hdom_ξ : Integrable (fun ξ : Space d =>
            (Metric.closedBall (0 : Space d) (2 * s)).indicator (fun _ => ‖(Qj j) x‖ * (Mη * B_g)) ξ) volume :=
          (integrableOn_const (hs := (isCompact_closedBall (0 : Space d) (2 * s)).measure_lt_top.ne)).integrable_indicator
            measurableSet_closedBall
        have hdom_t : Integrable (fun _ : ℝ => (1 : ℝ)) μt :=
          integrableOn_const (hs := by rw [Real.volume_Icc]; norm_num)
        have hFT_sm : StronglyMeasurable fun p : ℝ × Space d => fourierTransform (fun y => g (y, p.1)) p.2 := by
          unfold fourierTransform
          have h1 : StronglyMeasurable fun w : (ℝ × Space d) × Space d => g (w.2, w.1.1) :=
            hg_sm.comp_measurable (measurable_snd.prodMk (measurable_fst.comp measurable_fst))
          have h2 : Continuous fun w : (ℝ × Space d) × Space d => ePhase (-inner ℝ w.2 w.1.2) :=
            continuous_ePhase.comp (continuous_inner.comp (continuous_snd.prodMk (continuous_snd.comp continuous_fst))).neg
          exact (h1.mul h2.stronglyMeasurable).integral_prod_right'
        have hsm : StronglyMeasurable fun p : ℝ × Space d => G x p := by
          have hc1 : Continuous fun p : ℝ × Space d => ((Qj j) x * ePhase (-inner ℝ x p.2)) *
              (ePhase (p.1 * ‖p.2‖) * part.η ((2 : ℝ) ^ (-((j + 2 : ℕ) : ℤ)) • p.2)) :=
            (continuous_const.mul (continuous_ePhase.comp (continuous_inner.comp (continuous_const.prodMk continuous_snd)).neg)).mul
              ((continuous_ePhase.comp (continuous_fst.mul continuous_snd.norm)).mul
                (part.smooth.continuous.comp ((continuous_const_smul _).comp continuous_snd)))
          have heq : (fun p : ℝ × Space d => G x p) = fun p =>
              (((Qj j) x * ePhase (-inner ℝ x p.2)) *
                (ePhase (p.1 * ‖p.2‖) * part.η ((2 : ℝ) ^ (-((j + 2 : ℕ) : ℤ)) • p.2))) *
                starRingEnd ℂ (fourierTransform (fun y => g (y, p.1)) p.2) := by
            funext p; dsimp only [G]; ring
          rw [heq]; exact hc1.stronglyMeasurable.mul (Complex.continuous_conj.comp_stronglyMeasurable hFT_sm)
        refine (hdom_t.mul_prod hdom_ξ).mono' hsm.aestronglyMeasurable (Filter.Eventually.of_forall fun ⟨t, ξ⟩ => ?_)
        dsimp only [G]
        rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_ePhase, norm_ePhase, Complex.norm_conj,
          mul_one, one_mul, one_mul]
        by_cases hξ : ‖ξ‖ ≤ 2 * s
        · rw [Set.indicator_of_mem (mem_closedBall_zero_iff.mpr hξ)]
          exact mul_le_mul_of_nonneg_left (mul_le_mul (hMη _) (hFT_le t ξ) (norm_nonneg _) hMη0) (norm_nonneg _)
        · rw [Set.indicator_of_notMem (by rwa [mem_closedBall_zero_iff])]
          have h2 : 2 ≤ ‖(2 : ℝ) ^ (-((j + 2 : ℕ) : ℤ)) • ξ‖ := by
            rw [norm_smul, Real.norm_of_nonneg (by positivity), zpow_neg]
            exact le_of_lt (by rw [inv_mul_eq_div, lt_div_iff₀ hs]; exact not_le.mp hξ)
          rw [eta_eq_zero_of_le_norm part h2, norm_zero, zero_mul, mul_zero]
      rw [integral_prod _ hGx_int]
      unfold dualWaveOp invFourierTransform
      rw [← integral_conj, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Icc fun t _ => ?_
      rw [← integral_conj, ← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
      dsimp only [G]; rw [map_mul, map_mul, map_mul, hconj_ePhase, hconj_ePhase, neg_neg, RingHomCompTriple.comp_apply,
        RingHom.id_apply]; ring
    have hG_swap := integral_integral_swap (f := G) hG_int
    have hfinal_int : Integrable (fun p : ℝ × Space d =>
        ePhase (p.1 * ‖p.2‖) * (part.η ((2 : ℝ) ^ (-((j + 2 : ℕ) : ℤ)) • p.2) * fourierTransform (fun y => f y) p.2) *
          starRingEnd ℂ (fourierTransform (fun x => g (x, p.1)) p.2)) (μt.prod volume) := by
      have hdom_ξ : Integrable (fun ξ : Space d => Mη * B_g * ‖gf ξ‖) volume := gf.integrable.norm.const_mul (Mη * B_g)
      have hdom_t : Integrable (fun _ : ℝ => (1 : ℝ)) μt :=
        integrableOn_const (hs := by rw [Real.volume_Icc]; norm_num)
      have hFT_sm : StronglyMeasurable fun p : ℝ × Space d => fourierTransform (fun y => g (y, p.1)) p.2 := by
        unfold fourierTransform
        have h1 : StronglyMeasurable fun w : (ℝ × Space d) × Space d => g (w.2, w.1.1) :=
          hg_sm.comp_measurable (measurable_snd.prodMk (measurable_fst.comp measurable_fst))
        have h2 : Continuous fun w : (ℝ × Space d) × Space d => ePhase (-inner ℝ w.2 w.1.2) :=
          continuous_ePhase.comp (continuous_inner.comp (continuous_snd.prodMk (continuous_snd.comp continuous_fst))).neg
        exact (h1.mul h2.stronglyMeasurable).integral_prod_right'
      have hsm : StronglyMeasurable fun p : ℝ × Space d =>
          ePhase (p.1 * ‖p.2‖) * (part.η ((2 : ℝ) ^ (-((j + 2 : ℕ) : ℤ)) • p.2) * fourierTransform (fun y => f y) p.2) *
            starRingEnd ℂ (fourierTransform (fun x => g (x, p.1)) p.2) :=
        ((continuous_ePhase.comp (continuous_fst.mul continuous_snd.norm)).stronglyMeasurable.mul
          ((part.smooth.continuous.comp ((continuous_const_smul _).comp continuous_snd)).stronglyMeasurable.mul
            ((stronglyMeasurable_fourierTransform_schwartz f).comp_measurable measurable_snd))).mul
          (Complex.continuous_conj.comp_stronglyMeasurable hFT_sm)
      refine (hdom_t.mul_prod hdom_ξ).mono' hsm.aestronglyMeasurable (Filter.Eventually.of_forall fun ⟨t, ξ⟩ => ?_)
      dsimp only; rw [norm_mul, norm_mul, norm_mul, norm_ePhase, Complex.norm_conj, one_mul, one_mul, hgf ξ]
      have h1 := mul_le_mul (hMη ((2 : ℝ) ^ (-((j + 2 : ℕ) : ℤ)) • ξ)) (hFT_le t ξ) (norm_nonneg _) hMη0
      have h2 := mul_le_mul_of_nonneg_right h1 (norm_nonneg (gf ξ))
      linarith
    calc ∫ x : Space d, (Qj j) x * starRingEnd ℂ (dualWaveOp part (j + 2) g x)
        = ∫ x : Space d, ∫ p : ℝ × Space d, G x p ∂(μt.prod volume) :=
          integral_congr_ae (Filter.Eventually.of_forall hG_slice)
      _ = ∫ p : ℝ × Space d, (∫ x : Space d, G x p) ∂(μt.prod volume) := hG_swap
      _ = ∫ p : ℝ × Space d,
            ePhase (p.1 * ‖p.2‖) * (part.η ((2 : ℝ) ^ (-((j + 2 : ℕ) : ℤ)) • p.2) * fourierTransform (fun y => f y) p.2) *
              starRingEnd ℂ (fourierTransform (fun x => g (x, p.1)) p.2) ∂(μt.prod volume) := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun ⟨t, ξ⟩ => ?_)
          dsimp only [G]; rw [integral_mul_const]
          change fourierTransform (fun x => (Qj j) x) ξ * _ = _
          rw [hQj_ft j ξ]
          by_cases hη : part.η ((2 : ℝ) ^ (-((j + 2 : ℕ) : ℤ)) • ξ) = 0
          · rw [hη]; simp
          · have hs0 := part.supp_annulus (subset_tsupport _ (Function.mem_support.mpr hη))
            rw [bumpAnnulus_eq_one part hs0.1 hs0.2, one_mul]; ring
      _ = ∫ t in Icc (1 : ℝ) 2, ∫ ξ : Space d,
            ePhase (t * ‖ξ‖) * (part.η ((2 : ℝ) ^ (-((j + 2 : ℕ) : ℤ)) • ξ) * fourierTransform (fun y => f y) ξ) *
              starRingEnd ℂ (fourierTransform (fun x => g (x, t)) ξ) := integral_prod _ hfinal_int
  exact hLHS.trans hRHS.symm

/-- The three terms reproducing the annulus cost only a fixed shift of the Besov weights. -/
private lemma dyadicWave_cutoff_bound {d : ℕ} (part : RadialDyadicPartition d)
    (f : SchwartzMap (Space d) ℂ) {q : ℝ} (hq1 : 1 < q)
    (Qj : ℕ → SchwartzMap (Space d) ℂ)
    (hQj_eq : ∀ j x, Qj j x =
      inhomLPPiece part (j + 1) f x + inhomLPPiece part (j + 2) f x + inhomLPPiece part (j + 3) f x) :
      (∑' j : ℕ, (ENNReal.ofReal ((2 : ℝ) ^ (((j + 2 : ℕ) : ℝ) * sPlus d q)) *
        eLpNorm (fun x => (Qj j) x) (ENNReal.ofReal q) volume) ^ q) ^ (1 / q) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (sPlus d q) + 1 + (2 : ℝ) ^ (-sPlus d q)) *
        (∑' k : ℕ, (ENNReal.ofReal ((2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * sPlus d q)) *
          eLpNorm (inhomLPPiece part (k + 1) f) (ENNReal.ofReal q) volume) ^ q) ^ (1 / q) := by
  have hq0 : 0 < q := by linarith
  set C_bes : ℝ := (2 : ℝ) ^ (sPlus d q) + 1 + (2 : ℝ) ^ (-sPlus d q) with hCbes
  let BesovRHS : ℝ≥0∞ :=
    (∑' k : ℕ, (ENNReal.ofReal ((2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * sPlus d q)) *
      eLpNorm (inhomLPPiece part (k + 1) f) (ENNReal.ofReal q) volume) ^ q) ^ (1 / q)
  let wQ : ℕ → ℝ := fun j => (2 : ℝ) ^ (((j + 2 : ℕ) : ℝ) * sPlus d q)
  have hwQ0 : ∀ j, 0 ≤ wQ j := fun j => by dsimp only [wQ]; positivity
  have hsplit : (fun j x => (Qj j) x) =
      (fun j x => (inhomLPPiece part (j + 1) f x + inhomLPPiece part (j + 2) f x) + inhomLPPiece part (j + 3) f x) := by
    funext j x; exact hQj_eq j x
  change ellpLpNorm wQ q (fun j x => (Qj j) x) ≤ _
  rw [hsplit]
  have htri1 := ellpLpNorm_add_le hq1.le hwQ0
    (fun j => (stronglyMeasurable_inhomLPPiece part (j + 1) f).add (stronglyMeasurable_inhomLPPiece part (j + 2) f))
    (fun j => stronglyMeasurable_inhomLPPiece part (j + 3) f)
  have htri2 := ellpLpNorm_add_le hq1.le hwQ0
    (fun j => stronglyMeasurable_inhomLPPiece part (j + 1) f)
    (fun j => stronglyMeasurable_inhomLPPiece part (j + 2) f)
  have hshift_le : ∀ (m : ℕ) (c : ℝ), 0 < c →
      (∀ j : ℕ, wQ j = c * (2 : ℝ) ^ (((j + m + 1 : ℕ) : ℝ) * sPlus d q)) →
      ellpLpNorm wQ q (fun j => inhomLPPiece part (j + m + 1) f) ≤ ENNReal.ofReal c * BesovRHS := by
    intro m c hc hcw
    unfold ellpLpNorm
    have hinj : Function.Injective (fun j : ℕ => j + m) := fun a b h => by dsimp only at h; omega
    have h1 : ∑' j : ℕ, (ENNReal.ofReal (wQ j) * eLpNorm (inhomLPPiece part (j + m + 1) f) (ENNReal.ofReal q) volume) ^ q ≤
        (ENNReal.ofReal c) ^ q * ∑' k : ℕ, (ENNReal.ofReal ((2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * sPlus d q)) *
          eLpNorm (inhomLPPiece part (k + 1) f) (ENNReal.ofReal q) volume) ^ q := by
      have hrew : ∀ j : ℕ, (ENNReal.ofReal (wQ j) * eLpNorm (inhomLPPiece part (j + m + 1) f) (ENNReal.ofReal q) volume) ^ q =
          (ENNReal.ofReal c) ^ q * (ENNReal.ofReal ((2 : ℝ) ^ ((((j + m) + 1 : ℕ) : ℝ) * sPlus d q)) *
            eLpNorm (inhomLPPiece part ((j + m) + 1) f) (ENNReal.ofReal q) volume) ^ q := by
        intro j
        rw [hcw j, ENNReal.ofReal_mul hc.le, mul_assoc, ENNReal.mul_rpow_of_nonneg _ _ hq0.le]
      simp_rw [hrew]; rw [ENNReal.tsum_mul_left]
      exact mul_le_mul' le_rfl (tsum_comp_le_tsum_of_injective hinj
        (fun k => (ENNReal.ofReal ((2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * sPlus d q)) *
          eLpNorm (inhomLPPiece part (k + 1) f) (ENNReal.ofReal q) volume) ^ q))
    refine (ENNReal.rpow_le_rpow h1 (one_div_pos.mpr hq0).le).trans (le_of_eq ?_)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.mpr hq0).le,
      ← ENNReal.rpow_mul, mul_one_div_cancel hq0.ne', ENNReal.rpow_one]
  have h1 := hshift_le 0 ((2 : ℝ) ^ sPlus d q) (by positivity) fun j => by
    dsimp only [wQ]; rw [← Real.rpow_add (by norm_num)]; congr 1; push_cast; ring
  have h2 := hshift_le 1 1 one_pos fun j => by
    dsimp only [wQ]; rw [one_mul]
  have h3 := hshift_le 2 ((2 : ℝ) ^ (-sPlus d q)) (by positivity) fun j => by
    dsimp only [wQ]; rw [← Real.rpow_add (by norm_num)]; congr 1; push_cast; ring
  refine htri1.trans ((add_le_add (htri2.trans (add_le_add h1 h2)) h3).trans (le_of_eq ?_))
  rw [← add_mul, ← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity), hCbes]

set_option maxHeartbeats 500000 in
/-- Recover the space-time norm by testing on expanding compact cylinders. -/
private lemma waveDuality_test {d : ℕ} {q : ℝ} (hq2 : 2 < q)
    (F : Space d × ℝ → ℂ) (hF_sm : StronglyMeasurable F)
    (M_F : ℝ) (hF_bd : ∀ z, ‖F z‖ ≤ M_F) (B : ℝ≥0∞)
    (hpair_bd : ∀ (g : Space d × ℝ → ℂ) (M R : ℝ), 0 < R → StronglyMeasurable g →
      (∀ z, ‖g z‖ ≤ M) → (∀ y s, g (y, s) ≠ 0 → ‖y‖ ≤ R ∧ s ∈ Icc (1 : ℝ) 2) →
      ‖∫ t in Icc (1 : ℝ) 2, ∫ x : Space d, F (x, t) * starRingEnd ℂ (g (x, t))‖ₑ ≤
        B * eLpNorm g (ENNReal.ofReal (Real.conjExponent q)) (volume.prod volume)) :
    eLpNorm F (ENNReal.ofReal q) (volume.prod (volume.restrict (Icc 1 2))) ≤ B := by
  have hq0 : 0 < q := by linarith
  have hq1 : 1 < q := by linarith
  let p : ℝ := Real.conjExponent q
  have hconj : Real.HolderConjugate q p :=
    Real.holderConjugate_iff.mpr ⟨hq1, by
      dsimp only [p]; unfold Real.conjExponent
      have hsub : q - 1 ≠ 0 := (sub_pos.mpr hq1).ne'
      field_simp [hq0.ne', hsub]; ring⟩
  have hp1 : 1 < p := hconj.symm.lt
  have hp0 : 0 < p := by linarith
  have hMF0 : 0 ≤ M_F := (norm_nonneg _).trans (hF_bd (0, 0))
  let K_R : ℕ → Set (Space d × ℝ) := fun R => Metric.closedBall (0 : Space d) ((R : ℝ) + 1) ×ˢ Icc (1 : ℝ) 2
  have hKR_bd : ∀ R : ℕ,
      ∫⁻ z in K_R R, ‖F z‖ₑ ^ q ∂(volume.prod volume) ≤ B ^ q := by
    intro R
    let g_R : Space d × ℝ → ℂ := (K_R R).indicator (fun z => (((‖F z‖ ^ (q - 2) : ℝ) : ℂ) * F z))
    have hKR_m : MeasurableSet (K_R R) := measurableSet_closedBall.prod measurableSet_Icc
    have hgR_sm : StronglyMeasurable g_R :=
      ((Complex.continuous_ofReal.comp (continuous_id.rpow_const fun _ => Or.inr (by linarith))).comp_stronglyMeasurable
        hF_sm.norm |>.mul hF_sm).indicator hKR_m
    have hgR_bd : ∀ z, ‖g_R z‖ ≤ M_F ^ (q - 1) := by
      intro z; dsimp only [g_R]
      by_cases hz : z ∈ K_R R
      · rw [Set.indicator_of_mem hz, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
        have hq1_eq : ‖F z‖ ^ (q - 2) * ‖F z‖ = ‖F z‖ ^ (q - 1) := by
          by_cases h0 : ‖F z‖ = 0
          · rw [h0, Real.zero_rpow (by linarith), zero_mul, Real.zero_rpow (by linarith)]
          · calc ‖F z‖ ^ (q - 2) * ‖F z‖ = ‖F z‖ ^ (q - 2) * ‖F z‖ ^ (1 : ℝ) := by rw [Real.rpow_one]
              _ = ‖F z‖ ^ ((q - 2) + 1) := (Real.rpow_add (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)) _ _).symm
              _ = ‖F z‖ ^ (q - 1) := by congr 1; ring
        rw [hq1_eq]
        exact Real.rpow_le_rpow (norm_nonneg _) (hF_bd z) (by linarith)
      · rw [Set.indicator_of_notMem hz, norm_zero]; exact Real.rpow_nonneg hMF0 _
    have hgR_supp : ∀ y s, g_R (y, s) ≠ 0 → ‖y‖ ≤ (R : ℝ) + 1 ∧ s ∈ Icc (1 : ℝ) 2 := by
      intro y s hne
      have hmem : (y, s) ∈ K_R R := by by_contra hnot; exact hne (Set.indicator_of_notMem hnot _)
      exact ⟨mem_closedBall_zero_iff.mp hmem.1, hmem.2⟩
    let I_R : ℝ≥0∞ := ∫⁻ z in K_R R, ‖F z‖ₑ ^ q ∂(volume.prod volume)
    have hIR_lt : I_R < ⊤ := by
      have hvol : (volume.prod volume) (K_R R) < ⊤ := by
        rw [Measure.prod_prod]
        exact ENNReal.mul_lt_top (isCompact_closedBall (0 : Space d) ((R : ℝ) + 1)).measure_lt_top
          (by rw [Real.volume_Icc]; norm_num)
      have hle : I_R ≤ ENNReal.ofReal (M_F ^ q) * (volume.prod volume) (K_R R) := by
        rw [← setLIntegral_const]
        exact setLIntegral_mono' hKR_m fun z _ => by
          rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq0.le]
          exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (norm_nonneg _) (hF_bd z) hq0.le)
      exact hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hvol)
    -- `‖∫ t in Icc 1 2, ∫ x, F (x, t) * conj (g_R (x, t))‖ₑ = I_R`
    have hpair_val : ‖∫ t in Icc (1 : ℝ) 2, ∫ x : Space d, F (x, t) * starRingEnd ℂ (g_R (x, t))‖ₑ = I_R := by
      have hpt : ∀ z : Space d × ℝ, F z * starRingEnd ℂ (g_R z) =
          (((K_R R).indicator (fun w => ‖F w‖ ^ q) z : ℝ) : ℂ) := by
        intro z; dsimp only [g_R]
        by_cases hz : z ∈ K_R R
        · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz, map_mul, Complex.conj_ofReal]
          have hsq : F z * starRingEnd ℂ (F z) = ((‖F z‖ ^ 2 : ℝ) : ℂ) := by
            rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
          calc F z * (((‖F z‖ ^ (q - 2) : ℝ) : ℂ) * starRingEnd ℂ (F z))
              = ((‖F z‖ ^ (q - 2) : ℝ) : ℂ) * (F z * starRingEnd ℂ (F z)) := by ring
            _ = (((‖F z‖ ^ (q - 2) * ‖F z‖ ^ 2 : ℝ) : ℂ)) := by rw [hsq, Complex.ofReal_mul]
            _ = (((‖F z‖ ^ q : ℝ) : ℂ)) := by
                congr 1
                by_cases h0 : ‖F z‖ = 0
                · rw [h0, Real.zero_rpow (by linarith), zero_mul, Real.zero_rpow hq0.ne']
                · rw [← Real.rpow_natCast ‖F z‖ 2, ← Real.rpow_add (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0))]
                  congr 1; norm_num
        · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz, map_zero, mul_zero, Complex.ofReal_zero]
      have hint_real : Integrable (fun z : Space d × ℝ => (K_R R).indicator (fun w => ‖F w‖ ^ q) z) (volume.prod volume) := by
        have hvol : (volume.prod volume) (K_R R) < ⊤ := by
          rw [Measure.prod_prod]
          exact ENNReal.mul_lt_top (isCompact_closedBall (0 : Space d) ((R : ℝ) + 1)).measure_lt_top
            (by rw [Real.volume_Icc]; norm_num)
        exact ((integrableOn_const (C := M_F ^ q) (hs := hvol.ne)).integrable_indicator hKR_m).mono'
          ((hF_sm.norm.measurable.pow_const q).stronglyMeasurable.indicator hKR_m).aestronglyMeasurable
          (Filter.Eventually.of_forall fun z => by
            by_cases hz : z ∈ K_R R
            · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
              exact Real.rpow_le_rpow (norm_nonneg _) (hF_bd z) hq0.le
            · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz, norm_zero])
      have hreal_int : ∫ t in Icc (1 : ℝ) 2, ∫ x : Space d, F (x, t) * starRingEnd ℂ (g_R (x, t)) =
          ((∫ z : Space d × ℝ, (K_R R).indicator (fun w => ‖F w‖ ^ q) z ∂(volume.prod volume) : ℝ) : ℂ) := by
        have hstep : ∫ t in Icc (1 : ℝ) 2, ∫ x : Space d, F (x, t) * starRingEnd ℂ (g_R (x, t)) =
            ((∫ t in Icc (1 : ℝ) 2, ∫ x : Space d, (K_R R).indicator (fun w => ‖F w‖ ^ q) (x, t) : ℝ) : ℂ) := by
          simp_rw [hpt]
          rw [show (∫ t in Icc (1 : ℝ) 2, ∫ x : Space d, (((K_R R).indicator (fun w => ‖F w‖ ^ q) (x, t) : ℝ) : ℂ)) =
              ∫ t in Icc (1 : ℝ) 2, ((∫ x : Space d, (K_R R).indicator (fun w => ‖F w‖ ^ q) (x, t) : ℝ) : ℂ) by
            refine setIntegral_congr_fun measurableSet_Icc fun t _ => integral_ofReal]
          exact integral_ofReal
        rw [hstep]
        congr 1
        rw [integral_prod_symm _ hint_real, ← integral_indicator measurableSet_Icc]
        refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
        dsimp only
        by_cases ht : t ∈ Icc (1 : ℝ) 2
        · rw [Set.indicator_of_mem ht]
        · rw [Set.indicator_of_notMem ht]; symm
          refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun x => ?_)
          dsimp only; rw [Set.indicator_of_notMem (fun (h : (x, t) ∈ K_R R) => ht h.2)]; rfl
      have hnonneg_ind : ∀ z : Space d × ℝ, 0 ≤ (K_R R).indicator (fun w => ‖F w‖ ^ q) z := fun z => by
        by_cases hz : z ∈ K_R R
        · rw [Set.indicator_of_mem hz]; exact Real.rpow_nonneg (norm_nonneg _) _
        · rw [Set.indicator_of_notMem hz]
      rw [hreal_int, ← ofReal_norm, Complex.norm_real,
        Real.norm_of_nonneg (integral_nonneg hnonneg_ind),
        ofReal_integral_eq_lintegral_ofReal hint_real (Filter.Eventually.of_forall hnonneg_ind)]
      dsimp only [I_R]
      rw [← lintegral_indicator hKR_m]
      refine lintegral_congr fun z => ?_
      by_cases hz : z ∈ K_R R
      · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz, ← ofReal_norm,
          ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq0.le]
      · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz, ENNReal.ofReal_zero]
    -- `eLpNorm g_R (ofReal p) (volume.prod volume) = I_R ^ (1 / p)`
    have hgR_Lp : eLpNorm g_R (ENNReal.ofReal p) (volume.prod volume) = I_R ^ (1 / p) := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top hgR_sm.aestronglyMeasurable,
        ENNReal.toReal_ofReal hp0.le]
      congr 1; dsimp only [I_R]
      rw [← lintegral_indicator hKR_m]
      refine lintegral_congr fun z => ?_
      dsimp only [g_R]
      by_cases hz : z ∈ K_R R
      · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz, ← ofReal_norm, ← ofReal_norm,
          ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le,
          ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq0.le]
        congr 1
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
        by_cases h0 : ‖F z‖ = 0
        · rw [h0, Real.zero_rpow (by linarith), zero_mul, Real.zero_rpow hp0.ne', Real.zero_rpow hq0.ne']
        · have hpos : 0 < ‖F z‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
          calc (‖F z‖ ^ (q - 2) * ‖F z‖) ^ p = (‖F z‖ ^ (q - 2) * ‖F z‖ ^ (1 : ℝ)) ^ p := by rw [Real.rpow_one]
            _ = (‖F z‖ ^ ((q - 2) + 1)) ^ p := by rw [← Real.rpow_add hpos]
            _ = ‖F z‖ ^ (((q - 2) + 1) * p) := (Real.rpow_mul hpos.le _ _).symm
            _ = ‖F z‖ ^ q := by
                congr 1; dsimp only [p]; unfold Real.conjExponent
                have hq_sub : q - 1 ≠ 0 := (sub_pos.mpr hq1).ne'
                field_simp [hq_sub]; ring
      · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz, eNorm_zero, ENNReal.zero_rpow_of_pos hp0]
    have hkey := hpair_bd g_R (M_F ^ (q - 1)) ((R : ℝ) + 1) (by positivity) hgR_sm hgR_bd hgR_supp
    rw [hpair_val, hgR_Lp] at hkey
    change I_R ≤ B ^ q
    by_cases hI0 : I_R = 0
    · rw [hI0]; exact bot_le
    · have hIp_ne0 : I_R ^ (1 / p) ≠ 0 := (ENNReal.rpow_pos_of_nonneg (pos_iff_ne_zero.mpr hI0) (one_div_pos.mpr hp0).le).ne'
      have hIp_netop : I_R ^ (1 / p) ≠ ⊤ := (ENNReal.rpow_lt_top_of_nonneg (one_div_pos.mpr hp0).le hIR_lt.ne).ne
      have hsplit_I : I_R = I_R ^ (1 / q) * I_R ^ (1 / p) := by
        rw [← ENNReal.rpow_add_of_nonneg _ _ (one_div_pos.mpr hq0).le (one_div_pos.mpr hp0).le,
          show 1 / q + 1 / p = 1 by rw [one_div, one_div]; exact hconj.inv_add_inv_eq_one,
          ENNReal.rpow_one]
      conv_lhs at hkey => rw [hsplit_I]
      have hIq : I_R ^ (1 / q) ≤ B := by
        calc I_R ^ (1 / q) = I_R ^ (1 / q) * I_R ^ (1 / p) * (I_R ^ (1 / p))⁻¹ := by
              rw [mul_assoc, ENNReal.mul_inv_cancel hIp_ne0 hIp_netop, mul_one]
          _ ≤ B * I_R ^ (1 / p) * (I_R ^ (1 / p))⁻¹ :=
              mul_le_mul' hkey le_rfl
          _ = B := by
              rw [mul_assoc, ENNReal.mul_inv_cancel hIp_ne0 hIp_netop, mul_one]
      have hq_pow := ENNReal.rpow_le_rpow hIq hq0.le
      rwa [← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne', ENNReal.rpow_one] at hq_pow
  -- Monotone convergence as `R → ∞`.
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hq0).ne' ENNReal.ofReal_ne_top hF_sm.aestronglyMeasurable,
    ENNReal.toReal_ofReal hq0.le]
  have hfull : ∫⁻ z : Space d × ℝ, ‖F z‖ₑ ^ q ∂(volume.prod (volume.restrict (Icc 1 2))) ≤
      B ^ q := by
    have hprod_eq : ∫⁻ z : Space d × ℝ, ‖F z‖ₑ ^ q ∂(volume.prod (volume.restrict (Icc 1 2))) =
        ∫⁻ z : Space d × ℝ, ⨆ R : ℕ, (K_R R).indicator (fun w => ‖F w‖ₑ ^ q) z ∂(volume.prod volume) := by
      have hsup_eq : ∀ z : Space d × ℝ,
          (⨆ R : ℕ, (K_R R).indicator (fun w => ‖F w‖ₑ ^ q) z) =
            (Set.univ ×ˢ Icc (1 : ℝ) 2).indicator (fun w => ‖F w‖ₑ ^ q) z := by
        intro ⟨x, t⟩
        by_cases ht : t ∈ Icc (1 : ℝ) 2
        · rw [Set.indicator_of_mem (Set.mk_mem_prod (Set.mem_univ x) ht)]
          refine le_antisymm (iSup_le fun R => Set.indicator_le_self _ _ _) ?_
          obtain ⟨R, hR⟩ := exists_nat_gt ‖x‖
          have hmem : (x, t) ∈ K_R R := ⟨mem_closedBall_zero_iff.mpr (by linarith), ht⟩
          exact (le_of_eq (Set.indicator_of_mem hmem (fun w => ‖F w‖ₑ ^ q)).symm).trans
            (le_iSup (fun R' => (K_R R').indicator (fun w => ‖F w‖ₑ ^ q) (x, t)) R)
        · rw [Set.indicator_of_notMem (fun h => ht (Set.mem_prod.mp h).2)]
          exact le_antisymm (iSup_le fun R => by rw [Set.indicator_of_notMem (fun h => ht (Set.mem_prod.mp h).2)]) bot_le
      simp_rw [hsup_eq]
      rw [lintegral_prod _ (hF_sm.measurable.eNorm.pow_const q).aemeasurable,
        lintegral_prod _ ((hF_sm.measurable.eNorm.pow_const q).indicator (MeasurableSet.univ.prod measurableSet_Icc)).aemeasurable]
      refine lintegral_congr fun x => ?_
      rw [← lintegral_indicator measurableSet_Icc]
      refine lintegral_congr fun t => ?_
      by_cases ht : t ∈ Icc (1 : ℝ) 2
      · rw [Set.indicator_of_mem ht, Set.indicator_of_mem (Set.mk_mem_prod (Set.mem_univ x) ht)]
      · rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem (fun h => ht (Set.mem_prod.mp h).2)]
    rw [hprod_eq, lintegral_iSup
      (fun R => (hF_sm.measurable.eNorm.pow_const q).indicator (measurableSet_closedBall.prod measurableSet_Icc))
      (fun R₁ R₂ hle z => by
        by_cases h1 : z ∈ K_R R₁
        · have h2 : z ∈ K_R R₂ := ⟨mem_closedBall_zero_iff.mpr ((mem_closedBall_zero_iff.mp h1.1).trans
            (by exact_mod_cast Nat.add_le_add_right hle 1)), h1.2⟩
          rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2]
        · rw [Set.indicator_of_notMem h1]; exact bot_le)]
    refine iSup_le fun R => ?_
    rw [lintegral_indicator (measurableSet_closedBall.prod measurableSet_Icc)]
    exact hKR_bd R
  refine (ENNReal.rpow_le_rpow hfull (one_div_pos.mpr hq0).le).trans (le_of_eq ?_)
  rw [← ENNReal.rpow_mul, mul_one_div_cancel hq0.ne', ENNReal.rpow_one]

/-- Hölder in space and then in the frequency index. The opposite weights cancel. -/
private lemma waveDuality_holder {d : ℕ} {p q : ℝ} (hconj : Real.HolderConjugate q p)
    (w : ℕ → ℝ) (Qj : ℕ → SchwartzMap (Space d) ℂ)
    (D : ℕ → Space d → ℂ) (hD : ∀ j, StronglyMeasurable (D j)) :
    ‖∑' j, ∫ x : Space d, Qj j x * starRingEnd ℂ (D j x)‖ₑ ≤
      ellpLpNorm (fun j => (2 : ℝ) ^ (w j)) q (fun j x => Qj j x) *
      ellpLpNorm (fun j => (2 : ℝ) ^ (-w j)) p D := by
  have hq0 : 0 < q := zero_lt_one.trans hconj.lt
  have hp0 : 0 < p := zero_lt_one.trans hconj.symm.lt
  let a := fun j => ENNReal.ofReal ((2 : ℝ) ^ (w j)) *
    eLpNorm (fun x => Qj j x) (ENNReal.ofReal q) volume
  let b := fun j => ENNReal.ofReal ((2 : ℝ) ^ (-w j)) * eLpNorm (D j) (ENNReal.ofReal p) volume
  have hseq : ∑' j, a j * b j ≤
      (∑' j, (a j) ^ q) ^ (1 / q) * (∑' j, (b j) ^ p) ^ (1 / p) := by
    have hh := ennreal_tsum_rpow_mul_le hconj (fun j => (a j) ^ q) (fun j => (b j) ^ p)
    simpa only [← ENNReal.rpow_mul, mul_one_div_cancel hq0.ne', mul_one_div_cancel hp0.ne',
      ENNReal.rpow_one] using hh
  refine eNorm_tsum_le_tsum_eNorm.trans (le_trans ?_ hseq)
  refine tsum_le_tsum fun j => ?_
  have hsm_d := hD j
  have hhold_x := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume : Measure (Space d)) hconj
    ((Qj j).continuous.measurable.eNorm).aemeasurable hsm_d.measurable.eNorm.aemeasurable
  have hLq : (∫⁻ x : Space d, ‖(Qj j) x‖ₑ ^ q) ^ (1 / q) = eLpNorm (fun x => (Qj j) x) (ENNReal.ofReal q) volume := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hq0).ne' ENNReal.ofReal_ne_top
      (Qj j).continuous.aestronglyMeasurable, ENNReal.toReal_ofReal hq0.le]
  have hLp : (∫⁻ x : Space d, ‖D j x‖ₑ ^ p) ^ (1 / p) =
      eLpNorm (D j) (ENNReal.ofReal p) volume := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
      hsm_d.aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le]
  rw [hLq, hLp] at hhold_x
  have hw_cancel : ENNReal.ofReal ((2 : ℝ) ^ (w j)) *
      ENNReal.ofReal ((2 : ℝ) ^ (-(w j))) = 1 := by
    rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add (by norm_num), add_neg_cancel,
      Real.rpow_zero, ENNReal.ofReal_one]
  calc ‖∫ x : Space d, (Qj j) x * starRingEnd ℂ (D j x)‖ₑ
      ≤ ∫⁻ x : Space d, ‖(Qj j) x‖ₑ * ‖D j x‖ₑ :=
        (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun x => by
          rw [eNorm_mul, ← ofReal_norm (starRingEnd ℂ _), Complex.norm_conj, ofReal_norm])
    _ ≤ eLpNorm (fun x => (Qj j) x) (ENNReal.ofReal q) volume *
          eLpNorm (D j) (ENNReal.ofReal p) volume := hhold_x
    _ = a j * b j := by
      dsimp only [a, b]
      rw [mul_mul_mul_comm (ENNReal.ofReal _) _ (ENNReal.ofReal _), hw_cancel, one_mul]

/-- The scalar function used in the pairing is a bounded measurable sum of norms. -/
private lemma dyadicWave_tail_control {d : ℕ} (part : RadialDyadicPartition d)
    (f : SchwartzMap (Space d) ℂ) (M : ℕ → ℝ) (hM : Summable M)
    (hdom : ∀ j z, ‖dyadicWavePiece part (j + 2) f z‖ ≤ M j) :
    let F := fun z => ((∑' j, ‖dyadicWavePiece part (j + 2) f z‖ : ℝ) : ℂ)
    StronglyMeasurable F ∧ (∀ z, ‖F z‖ ≤ ∑' j, M j) ∧
      (fun z => ∑' j, ‖dyadicWavePiece part (j + 2) f z‖) = fun z => ‖F z‖ := by
  intro F
  have hnorm : (fun z => ∑' j, ‖dyadicWavePiece part (j + 2) f z‖) = fun z => ‖F z‖ := by
    funext z
    dsimp only [F]
    rw [Complex.norm_real, Real.norm_of_nonneg (tsum_nonneg fun _ => norm_nonneg _)]
  refine ⟨Complex.continuous_ofReal.comp_stronglyMeasurable
    (StronglyMeasurable.tsum fun j => (sm_dyadicWavePiece_succ part f (j + 1)).norm), ?_, hnorm⟩
  intro z
  rw [← congrFun hnorm z]
  exact (hM.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => hdom j z)).tsum_le_tsum
    (fun j => hdom j z) hM

/-- Pair the sum of the norms with the common test function. The individual phases
move to the test side of the Hermitian pairing before applying the Fourier identity. -/
private lemma dyadicWave_pair_tsum {d : ℕ} (part : RadialDyadicPartition d)
    (f : SchwartzMap (Space d) ℂ) (Qj : ℕ → SchwartzMap (Space d) ℂ)
    (hQj_ft : ∀ j (ξ : Space d), fourierTransform (fun x => Qj j x) ξ =
      bumpAnnulus part ((2 : ℝ) ^ (-((j + 2 : ℕ) : ℤ)) • ξ) * fourierTransform (fun x => f x) ξ)
    (g : Space d × ℝ → ℂ) (M R : ℝ) (hg_sm : StronglyMeasurable g)
    (hM : ∀ z, ‖g z‖ ≤ M) (hsupp : ∀ y s, g (y, s) ≠ 0 → ‖y‖ ≤ R ∧ s ∈ Icc (1 : ℝ) 2) :
    ∫ t in Icc (1 : ℝ) 2, ∫ x : Space d,
      ((∑' j : ℕ, ‖dyadicWavePiece part (j + 2) f (x, t)‖ : ℝ) : ℂ) * starRingEnd ℂ (g (x, t)) =
    ∑' j : ℕ, ∫ x : Space d, Qj j x * starRingEnd ℂ
      (dualWaveOp part (j + 2) (fun z => wavePolar (dyadicWavePiece part (j + 2) f z) * g z) x) := by
  let waveK := fun j : ℕ => dyadicWavePiece part (j + 2) f
  let F := fun z => ((∑' j, ‖waveK j z‖ : ℝ) : ℂ)
  obtain ⟨M_j, hMj_sbl, hwaveK_bd⟩ := dyadicWave_majorant part f
  have hsm_k : ∀ j, StronglyMeasurable (waveK j) := fun j => sm_dyadicWavePiece_succ part f (j + 1)
  obtain ⟨hF_sm, hF_bd, _⟩ := dyadicWave_tail_control part f M_j hMj_sbl hwaveK_bd
  let μt : Measure ℝ := volume.restrict (Icc (1 : ℝ) 2)
  have hK_lt : (μt.prod volume) (Icc (1 : ℝ) 2 ×ˢ Metric.closedBall (0 : Space d) R) < ⊤ := by
    rw [Measure.prod_prod]
    exact ENNReal.mul_lt_top (by dsimp only [μt]; rw [Measure.restrict_apply measurableSet_Icc, Set.inter_self, Real.volume_Icc]; norm_num)
      (isCompact_closedBall (0 : Space d) R).measure_lt_top
  have hint_g : Integrable (fun w : ℝ × Space d => ‖g (w.2, w.1)‖) (μt.prod volume) := by
    have hdom : Integrable (fun w : ℝ × Space d =>
        (Icc (1 : ℝ) 2 ×ˢ Metric.closedBall (0 : Space d) R).indicator (fun _ => max M 0) w) (μt.prod volume) :=
      (integrableOn_const (hs := hK_lt.ne)).integrable_indicator (measurableSet_Icc.prod measurableSet_closedBall)
    exact hdom.mono' (hg_sm.norm.comp_measurable (measurable_snd.prodMk measurable_fst)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ⟨t, x⟩ => by
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        by_cases hmem : t ∈ Icc (1 : ℝ) 2 ∧ ‖x‖ ≤ R
        · rw [Set.indicator_of_mem (Set.mk_mem_prod hmem.1 (mem_closedBall_zero_iff.mpr hmem.2))]; exact (hM _).trans (le_max_left _ _)
        · rw [Set.indicator_of_notMem (by intro h; exact hmem ⟨(Set.mem_prod.mp h).1, mem_closedBall_zero_iff.mp (Set.mem_prod.mp h).2⟩)]
          have h0 : g (x, t) = 0 := by by_contra hne; exact hmem ⟨(hsupp x t hne).2, (hsupp x t hne).1⟩
          rw [h0, norm_zero])
  let H := fun (j : ℕ) (w : ℝ × Space d) =>
    (‖waveK j (w.2, w.1)‖ : ℂ) * starRingEnd ℂ (g (w.2, w.1))
  have hH_bound : ∀ j (w : ℝ × Space d), ‖H j w‖ ≤ M_j j * ‖g (w.2, w.1)‖ := by
    intro j w
    dsimp only [H]
    rw [norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
    exact mul_le_mul_of_nonneg_right (hwaveK_bd j _) (norm_nonneg _)
  have hint_j : ∀ j, Integrable (H j) (μt.prod volume) := by
    intro j
    have hsm_j : StronglyMeasurable fun w : ℝ × Space d => (‖waveK j (w.2, w.1)‖ : ℂ) :=
      (Complex.continuous_ofReal.comp_stronglyMeasurable (hsm_k j).norm).comp_measurable
        (measurable_snd.prodMk measurable_fst)
    refine (hint_g.const_mul (M_j j)).mono'
      (hsm_j.mul (Complex.continuous_conj.comp_stronglyMeasurable
        (hg_sm.comp_measurable (measurable_snd.prodMk measurable_fst)))).aestronglyMeasurable
      (Filter.Eventually.of_forall (hH_bound j))
  have hF_int : Integrable (fun w : ℝ × Space d => F (w.2, w.1) * starRingEnd ℂ (g (w.2, w.1))) (μt.prod volume) :=
    (hint_g.const_mul (∑' j : ℕ, M_j j)).mono'
      ((hF_sm.comp_measurable (measurable_snd.prodMk measurable_fst)).mul
        (Complex.continuous_conj.comp_stronglyMeasurable
          (hg_sm.comp_measurable (measurable_snd.prodMk measurable_fst)))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ⟨t, x⟩ => by
        rw [norm_mul, Complex.norm_conj]; exact mul_le_mul_of_nonneg_right (hF_bd (x, t)) (norm_nonneg _))
  have hsbl_int : Summable fun j => ∫ w, ‖H j w‖ ∂(μt.prod volume) := by
    refine (hMj_sbl.mul_right (∫ w : ℝ × Space d, ‖g (w.2, w.1)‖ ∂(μt.prod volume))).of_nonneg_of_le
      (fun j => integral_nonneg fun _ => norm_nonneg _) (fun j => ?_)
    rw [← integral_const_mul]
    exact integral_mono (hint_j j).norm (hint_g.const_mul (M_j j)) (hH_bound j)
  have hpt_tsum : (fun w : ℝ × Space d => F (w.2, w.1) * starRingEnd ℂ (g (w.2, w.1))) =
      fun w => ∑' j : ℕ, H j w := by
    funext w
    dsimp only [F, H]
    rw [Complex.ofReal_tsum, tsum_mul_right]
  rw [← integral_prod _ hF_int, hpt_tsum, ← integral_tsum_of_summable_integral_norm hint_j hsbl_int]
  refine tsum_congr fun j => ?_
  rw [integral_prod _ (hint_j j)]
  have hpair := dyadicWave_pair part f Qj hQj_ft j
    (fun z => wavePolar (waveK j z) * g z) M R ((sm_wavePolar (hsm_k j)).mul hg_sm)
    (fun z => by
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (norm_wavePolar_le _)).trans (hM z))
    (fun y s hne => hsupp y s (right_ne_zero_of_mul hne))
  simp only [waveK, pair_wavePolar] at hpair
  exact hpair

section
-- Use the common interface throughout. Only the preceding estimate needs `hCont`.
variable
    (d : ℕ) (hd : 3 ≤ d)
    (hCont : ∀ p : ℝ, 1 < p → p < pCrit d → ContAnnularProp d p)
    (part : RadialDyadicPartition d)
    (hstrong : ∀ (p : ℝ), 1 < p → p < pCrit d → ∃ C : ℝ, 0 < C ∧
      ∀ (g : ℕ → Space d × ℝ → ℂ) (G : Space d × ℝ → ℂ),
      (∀ k, StronglyMeasurable (g k)) → StronglyMeasurable G →
      (∀ k z, ‖g k z‖ ≤ ‖G z‖) →
      (∃ M R : ℝ, 0 < R ∧ (∀ z, ‖G z‖ ≤ M) ∧
        (∀ y s, G (y, s) ≠ 0 → ‖y‖ ≤ R ∧ s ∈ Icc (1 : ℝ) 2)) →
      ellpLpNorm (fun k => (2 : ℝ) ^ (-(((k + 1 : ℕ) : ℝ) * sPlus d (Real.conjExponent p)))) p
        (fun k => dualWaveOp part (k + 1) (g k)) ≤
      ENNReal.ofReal C * eLpNorm G (ENNReal.ofReal p) (volume.prod volume))

include hd hCont hstrong

set_option linter.unusedSectionVars false in
set_option maxHeartbeats 500000 in
/-- The annular duality argument. Here `hstrong` already incorporates the use of `hCont`. -/
private lemma dyadicWave_ge2_of_strong
    (q : ℝ) (hqc : qCrit d < q) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : SchwartzMap (Space d) ℂ,
      eLpNorm (fun z => ∑' j, ‖dyadicWavePiece part (j + 2) f z‖)
        (ENNReal.ofReal q) (volume.prod (volume.restrict (Icc 1 2))) ≤
      ENNReal.ofReal C *
        (∑' k : ℕ, (ENNReal.ofReal ((2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * sPlus d q)) *
          eLpNorm (inhomLPPiece part (k + 1) f) (ENNReal.ofReal q) volume) ^ q) ^ (1 / q) := by
  have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hq2 := two_lt_of_qCrit_lt hd hqc
  have hq0 : 0 < q := by linarith
  have hq1 : 1 < q := by linarith
  let p : ℝ := Real.conjExponent q
  have hconj : Real.HolderConjugate q p :=
    Real.holderConjugate_iff.mpr ⟨hq1, by
      dsimp only [p]; unfold Real.conjExponent
      have hsub : q - 1 ≠ 0 := (sub_pos.mpr hq1).ne'
      field_simp [hq0.ne', hsub]; ring⟩
  have hp1 : 1 < p := hconj.symm.lt
  have hp0 : 0 < p := by linarith
  have hpc : p < pCrit d := by
    have hpc0 : 0 < pCrit d := by unfold pCrit; exact div_pos (by linarith) (by linarith)
    have hqc0 : 0 < qCrit d := by unfold qCrit; exact div_pos (by linarith) (by linarith)
    have hcrit_inv : 1 / pCrit d + 1 / qCrit d = 1 := by
      unfold pCrit qCrit; field_simp; ring
    have hinv_lt : 1 / pCrit d < 1 / p := by
      have h1 : 1 / q < 1 / qCrit d := one_div_lt_one_div_of_lt hqc0 hqc
      have h2 : 1 / q + 1 / p = 1 := by rw [one_div, one_div]; exact hconj.inv_add_inv_eq_one
      linarith
    exact (one_div_lt_one_div hpc0 hp0).mp hinv_lt
  have hqp_eq : Real.conjExponent p = q := by
    dsimp only [p]; unfold Real.conjExponent
    have hq_sub : q - 1 ≠ 0 := (sub_pos.mpr hq1).ne'
    have hp_sub : q / (q - 1) - 1 ≠ 0 := by
      rw [div_sub_one hq_sub]; exact div_ne_zero (by linarith) hq_sub
    field_simp [hq_sub, hp_sub]; ring
  obtain ⟨C_d, hCd_pos, hdual_Lp⟩ := hstrong p hp1 hpc
  set C_bes : ℝ := (2 : ℝ) ^ (sPlus d q) + 1 + (2 : ℝ) ^ (-sPlus d q) with hCbes
  have hCbes_pos : 0 < C_bes := by positivity
  set C_ge2 : ℝ := C_bes * C_d with hCge2
  refine ⟨C_ge2, mul_pos hCbes_pos hCd_pos, fun f => ?_⟩
  choose Qj hQj_ft hQj_eq using dyadicWave_reproduce part f
  have hQ_besov := dyadicWave_cutoff_bound part f hq1 Qj hQj_eq
  let waveK := fun j : ℕ => dyadicWavePiece part (j + 2) f
  let F := fun z => ((∑' j, ‖waveK j z‖ : ℝ) : ℂ)
  obtain ⟨M_j, hMj_sbl, hwaveK_bd⟩ := dyadicWave_majorant part f
  obtain ⟨hF_sm, hF_bd, hF_norm⟩ := dyadicWave_tail_control part f M_j hMj_sbl hwaveK_bd
  rw [hF_norm, eLpNorm_norm F hF_sm.aestronglyMeasurable]
  refine waveDuality_test hq2 F hF_sm _ hF_bd _ ?_
  intro g M R hR hg_sm hM hsupp
  let gk := fun (k : ℕ) (z : Space d × ℝ) =>
    wavePolar (dyadicWavePiece part (k + 1) f z) * g z
  have hgk_sm : ∀ k, StronglyMeasurable (gk k) :=
    fun k => (sm_wavePolar (sm_dyadicWavePiece_succ part f k)).mul hg_sm
  have hgk_le : ∀ k z, ‖gk k z‖ ≤ ‖g z‖ := by
    intro k z
    dsimp only [gk]
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (norm_wavePolar_le _)
  let D := fun j : ℕ => dualWaveOp part (j + 2) (gk (j + 1))
  have hD : ∀ j, StronglyMeasurable (D j) := by
    intro j
    exact (dualWaveOp_linear_and_sm part (j + 2) (by omega)).1 _ (hgk_sm (j + 1))
      ⟨M, R, hR, fun z => (hgk_le _ z).trans (hM z),
        fun y s hne => hsupp y s (right_ne_zero_of_mul hne)⟩
  have hdual_shift :
      ellpLpNorm (fun j => (2 : ℝ) ^ (-(((j + 2 : ℕ) : ℝ) * sPlus d q))) p D ≤
        ENNReal.ofReal C_d * eLpNorm g (ENNReal.ofReal p) (volume.prod volume) := by
    apply le_trans _ (hdual_Lp gk g hgk_sm hg_sm hgk_le ⟨M, R, hR, hM, hsupp⟩)
    unfold ellpLpNorm
    rw [hqp_eq]
    exact ENNReal.rpow_le_rpow (tsum_comp_le_tsum_of_injective
      (show Function.Injective (fun j : ℕ => j + 1) from Nat.succ_injective)
      (fun k => (ENNReal.ofReal ((2 : ℝ) ^ (-(((k + 1 : ℕ) : ℝ) * sPlus d q))) *
        eLpNorm (dualWaveOp part (k + 1) (gk k)) (ENNReal.ofReal p) volume) ^ p)) (one_div_pos.mpr hp0).le
  dsimp only [F, waveK]
  rw [dyadicWave_pair_tsum part f Qj hQj_ft g M R hg_sm hM hsupp]
  refine (waveDuality_holder hconj (fun j => ((j + 2 : ℕ) : ℝ) * sPlus d q) Qj D hD).trans
    ((mul_le_mul' hQ_besov hdual_shift).trans (le_of_eq ?_))
  rw [hCge2, ENNReal.ofReal_mul hCbes_pos.le]
  ring

/-- Add frequency 1, the only annular piece whose reproducing neighborhood meets 0. -/
private lemma dyadicWave_high_of_strong
    (q : ℝ) (hqc : qCrit d < q) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : SchwartzMap (Space d) ℂ,
      eLpNorm (fun z => ∑' j, ‖dyadicWavePiece part (j + 1) f z‖)
        (ENNReal.ofReal q) (volume.prod (volume.restrict (Icc 1 2))) ≤
      ENNReal.ofReal C *
        (∑' k : ℕ, (ENNReal.ofReal ((2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * sPlus d q)) *
          eLpNorm (inhomLPPiece part (k + 1) f) (ENNReal.ofReal q) volume) ^ q) ^ (1 / q) := by
  have hq2 := two_lt_of_qCrit_lt hd hqc
  have hq0 : 0 < q := by linarith
  have hq1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := by rw [ENNReal.one_le_ofReal]; linarith
  obtain ⟨C₁, hC₁, hw1⟩ := wave1_bound d part q hq2
  obtain ⟨C₂, hC₂, hw2⟩ := dyadicWave_ge2_of_strong d hd hCont part hstrong q hqc
  refine ⟨C₁ * (2 : ℝ) ^ (-sPlus d q) + C₂, by positivity, fun f => ?_⟩
  have hsplit : (fun z => ∑' j, ‖dyadicWavePiece part (j + 1) f z‖) =
      (fun z => ‖dyadicWavePiece part 1 f z‖) +
      (fun z => ∑' j, ‖dyadicWavePiece part (j + 2) f z‖) := by
    funext z
    exact ((summable_nat_add_iff 1).mpr (summable_norm_dyadicWavePiece part f z)).tsum_eq_zero_add
  have hk0 : eLpNorm (inhomLPPiece part 1 f) (ENNReal.ofReal q) volume ≤
      ENNReal.ofReal ((2 : ℝ) ^ (-sPlus d q)) *
        (∑' k : ℕ, (ENNReal.ofReal ((2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * sPlus d q)) *
          eLpNorm (inhomLPPiece part (k + 1) f) (ENNReal.ofReal q) volume) ^ q) ^ (1 / q) := by
    have h0 := le_tsum (f := fun k : ℕ => (ENNReal.ofReal ((2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * sPlus d q)) *
      eLpNorm (inhomLPPiece part (k + 1) f) (ENNReal.ofReal q) volume) ^ q) 0
    have h0' := ENNReal.rpow_le_rpow h0 (one_div_pos.mpr hq0).le
    rw [← ENNReal.rpow_mul, mul_one_div_cancel hq0.ne', ENNReal.rpow_one] at h0'
    simp only [Nat.zero_add, Nat.cast_one, one_mul] at h0'
    calc eLpNorm (inhomLPPiece part 1 f) (ENNReal.ofReal q) volume
        = ENNReal.ofReal ((2 : ℝ) ^ (-sPlus d q)) *
            (ENNReal.ofReal ((2 : ℝ) ^ (sPlus d q)) * eLpNorm (inhomLPPiece part 1 f) (ENNReal.ofReal q) volume) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add (by norm_num),
            neg_add_cancel, Real.rpow_zero, ENNReal.ofReal_one, one_mul]
      _ ≤ _ := mul_le_mul' le_rfl h0'
  rw [hsplit, ENNReal.ofReal_add (by positivity) hC₂.le, add_mul]
  refine (eLpNorm_add_le hq1).trans (add_le_add ?_ (hw2 f))
  rw [eLpNorm_norm (dyadicWavePiece part 1 f) (sm_dyadicWavePiece_succ part f 0).aestronglyMeasurable]
  refine (hw1 f).trans ((mul_le_mul' le_rfl hk0).trans (le_of_eq ?_))
  rw [← mul_assoc, ← ENNReal.ofReal_mul hC₁.le]

/-- The full sum in the first inequality of Theorem 1.2(i), including the low cutoff. -/
private lemma dyadicWave_le_besovNorm_of_strong
    (q : ℝ) (hqc : qCrit d < q) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : SchwartzMap (Space d) ℂ,
      eLpNorm (fun z => ∑' k, ‖dyadicWavePiece part k f z‖)
        (ENNReal.ofReal q) (volume.prod (volume.restrict (Icc 1 2))) ≤
      ENNReal.ofReal C * besovNorm part (sPlus d q) q q f := by
  have hq2 := two_lt_of_qCrit_lt hd hqc
  have hq0 : 0 < q := by linarith
  obtain ⟨A, hA, hlow⟩ := low_freq_halfWave_bound d hd part q hq2
  obtain ⟨B, hB, hhigh⟩ := dyadicWave_high_of_strong d hd hCont part hstrong q hqc
  refine ⟨A + B, by linarith, fun f => ?_⟩
  have hsplit : (fun z => ∑' k, ‖dyadicWavePiece part k f z‖) =
      (fun z => ‖dyadicWavePiece part 0 f z‖) +
      (fun z => ∑' j, ‖dyadicWavePiece part (j + 1) f z‖) := by
    funext z
    exact (summable_norm_dyadicWavePiece part f z).tsum_eq_zero_add
  have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := by
    rw [ENNReal.one_le_ofReal]
    linarith
  rw [hsplit, ENNReal.ofReal_add hA.le hB.le, add_mul]
  refine (eLpNorm_add_le h1).trans (add_le_add ?_ ?_)
  · have hsm : StronglyMeasurable (dyadicWavePiece part 0 f) := stronglyMeasurable_lowWave part f
    rw [eLpNorm_norm _ hsm.aestronglyMeasurable]
    exact (hlow f).trans
      (mul_le_mul' le_rfl (eLpNorm_piece_zero_le_besovNorm part (sPlus d q) q hq0 f))
  · exact (hhigh f).trans
      (mul_le_mul' le_rfl (high_sum_le_besovNorm part (sPlus d q) q hq0 f))

/-- Theorem 1.2(i) of v2, conditional on the strong estimate for the sequence of adjoints. -/
private theorem thm_1_2_i_wave_duality
    (q : ℝ) (hqc : qCrit d < q) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      ∀ (f : SchwartzMap (Space d) ℂ),
        eLpNorm (fun z => ∑' k, ‖dyadicWavePiece part k f z‖)
          (ENNReal.ofReal q) (volume.prod (volume.restrict (Icc 1 2))) ≤
          ENNReal.ofReal C₁ * besovNorm part (sPlus d q) q q f ∧
        besovNorm part (sPlus d q) q q f ≤
          ENNReal.ofReal C₂ * sobolevNorm (sPlus d q) q f := by
  have hq2 := two_lt_of_qCrit_lt hd hqc
  obtain ⟨C₁, hC₁, h1⟩ := dyadicWave_le_besovNorm_of_strong d hd hCont part hstrong q hqc
  obtain ⟨C₂, hC₂, h2⟩ := besov_le_sobolev d hd part (sPlus d q) q hq2
  exact ⟨C₁, C₂, hC₁, hC₂, fun f =>
    ⟨h1 f, h2 f⟩⟩

end

end

end ZeroLossLocalSmoothing.Proofs
