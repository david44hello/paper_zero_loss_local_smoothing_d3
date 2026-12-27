-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ZeroLossLocalSmoothing.Proofs.HighDimCaps
import all ZeroLossLocalSmoothing.Proofs.HighDimCaps
public import ZeroLossLocalSmoothing.Proofs.HighDimKernel
import all ZeroLossLocalSmoothing.Proofs.HighDimKernel
public import ZeroLossLocalSmoothing.Proofs.Wave2Interfaces
public import ZeroLossLocalSmoothing.Proofs.Exponents
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.MeasureTheory.Group.LIntegral
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Tactic.LinearCombination

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import ZeroLossLocalSmoothing.Defs

section
open Finset MeasureTheory Set Classical Filter FourierTransform ZeroLossLocalSmoothing ZeroLossLocalSmoothing.Proofs
open scoped ENNReal ContDiff RealInnerProductSpace FourierTransform SchwartzMap

namespace Step3HD

noncomputable section

private def cubeIdx3 {d : ℕ} (X : ℝ) (P : Param d) : (Fin d → ℤ) × ℤ :=
  (fun i => ⌊P.1 i / X⌋, ⌊P.2 / X⌋)

private def cubeAnchor3 {d : ℕ} (Z : ℝ) (ν : (Fin d → ℤ) × ℤ) : Param d :=
  (WithLp.toLp 2 (fun i : Fin d => (ν.1 i : ℝ) * Z), (ν.2 : ℝ) * Z)

private def chartL3 {d : ℕ} (D : ℝ) (θ : Space d) (P : Param d) : Param d :=
  ((1 / D) • orthProj θ P.1 + ((1 / D ^ (2 : ℕ)) * inner ℝ P.1 θ) • θ, piProj θ P)

private def euclidNorm3 {d : ℕ} (P : Param d) : ℝ :=
  Real.sqrt (‖P.1‖ ^ 2 + P.2 ^ 2)

private def consSpace3 (m : ℕ) (p : ℝ × Space m) : Space (m + 1) :=
  WithLp.toLp 2 (Fin.cons p.1 (fun i : Fin m => p.2 i))

private def capOmegaU3 {m : ℕ} (D : ℝ) (U : Space (m + 1) ≃ₗᵢ[ℝ] Space (m + 1)) (v : Space m) :
    Space (m + 1) :=
  U (consSpace3 m (Real.sqrt (1 - ‖v‖ ^ 2 / D ^ 2), (1 / D) • v))

private def kappaD3 {m : ℕ} (D : ℝ) (v : Space m) : ℝ :=
  D ^ 2 * (1 - Real.sqrt (1 - ‖v‖ ^ 2 / D ^ 2))

private def tangentProjU3 {m : ℕ} (U : Space (m + 1) ≃ₗᵢ[ℝ] Space (m + 1)) (y : Space (m + 1)) : Space m :=
  WithLp.toLp 2 (fun i : Fin m => (U.symm y) i.succ)

private def fourier1_3 (f : ℝ → ℂ) (ρ : ℝ) : ℂ :=
  ∫ t : ℝ, f t * ePhase (-(t * ρ))

private lemma norm_ePhase3 (a : ℝ) : ‖ePhase a‖ = 1 := by
  unfold ePhase
  have harg : 2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) = ((2 * Real.pi * a : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]

private lemma continuous_ePhase3 : Continuous ePhase := by
  unfold ePhase
  exact Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)

/-! ### 1. Elementary Helpers: Young `L^2 ≤ L^2 * L^1`, Packing Bound, and Phase-Norm Identity -/

/-- Young's `L^2` convolution bound on `ℝ` (via AM-GM + Tonelli):
`∫⁻ t, ‖∫ s, φ (t - s) * g s‖^2 ≤ (∫ |φ|^2) * (∫ |g|)^2`! -/
private lemma young_l2_l1_1d (φ : SchwartzMap ℝ ℂ) {g : ℝ → ℂ} (hg : Integrable g volume) :
    ∫⁻ t : ℝ, ENNReal.ofReal (‖∫ s : ℝ, φ (t - s) * g s‖ ^ 2) ≤
      ENNReal.ofReal ((∫ r : ℝ, ‖φ r‖ ^ 2) * (∫ s : ℝ, ‖g s‖) ^ 2) := by
  obtain ⟨C0, hC0⟩ := φ.decay' 0 0
  let Mφ : ℝ := max 0 C0
  have hMφ0 : 0 ≤ Mφ := le_max_left _ _
  have hMφ : ∀ r : ℝ, ‖φ r‖ ≤ Mφ := fun r => by
    have := hC0 r; rw [pow_zero, one_mul, norm_iteratedFDeriv_zero] at this
    exact this.trans (le_max_right _ _)
  have hφ2_int : Integrable (fun r : ℝ => ‖φ r‖ ^ 2) volume := by
    refine (φ.integrable.norm.const_mul Mφ).mono' (φ.continuous.norm.pow 2).aestronglyMeasurable
      (Eventually.of_forall fun r => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), sq]
    exact mul_le_mul_of_nonneg_right (hMφ r) (norm_nonneg (φ r))
  have hB_nn : 0 ≤ ∫ s : ℝ, ‖g s‖ := integral_nonneg fun _ => norm_nonneg _
  have hφ2_nn : 0 ≤ ∫ r : ℝ, ‖φ r‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
  -- Pointwise Cauchy-Schwarz via AM-GM: `‖∫ s, φ(t-s) g s‖^2 ≤ (∫ s, ‖φ(t-s)‖^2 ‖g s‖) * (∫ s, ‖g s‖)`!
  have hcs : ∀ t : ℝ, ‖∫ s : ℝ, φ (t - s) * g s‖ ^ 2 ≤
      (∫ s : ℝ, ‖φ (t - s)‖ ^ 2 * ‖g s‖) * (∫ s : ℝ, ‖g s‖) := by
    intro t
    have hint1 : Integrable (fun s : ℝ => ‖φ (t - s)‖ * ‖g s‖) volume :=
      (hg.norm.const_mul Mφ).mono'
        (((φ.continuous.comp (continuous_const.sub continuous_id)).norm.aestronglyMeasurable).mul
          hg.norm.aestronglyMeasurable)
        (Eventually.of_forall fun s => by
          rw [Real.norm_of_nonneg (by positivity)]
          exact mul_le_mul_of_nonneg_right (hMφ _) (norm_nonneg _))
    have hint2 : Integrable (fun s : ℝ => ‖φ (t - s)‖ ^ 2 * ‖g s‖) volume :=
      (hg.norm.const_mul (Mφ ^ 2)).mono'
        ((((φ.continuous.comp (continuous_const.sub continuous_id)).norm.pow 2).aestronglyMeasurable).mul
          hg.norm.aestronglyMeasurable)
        (Eventually.of_forall fun s => by
          rw [Real.norm_of_nonneg (by positivity)]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hMφ _) 2) (norm_nonneg _))
    have hnorm_le : ‖∫ s : ℝ, φ (t - s) * g s‖ ≤ ∫ s : ℝ, ‖φ (t - s)‖ * ‖g s‖ := by
      refine MeasureTheory.norm_integral_le_of_norm_le hint1 (Eventually.of_forall fun s => ?_)
      rw [norm_mul]
    set A : ℝ := ∫ s : ℝ, ‖φ (t - s)‖ ^ 2 * ‖g s‖
    set B : ℝ := ∫ s : ℝ, ‖g s‖
    set I : ℝ := ∫ s : ℝ, ‖φ (t - s)‖ * ‖g s‖
    have hA_nn : 0 ≤ A := integral_nonneg fun _ => by positivity
    have hI_nn : 0 ≤ I := integral_nonneg fun _ => by positivity
    have hAMGM : ∀ c : ℝ, 0 < c → 2 * I ≤ c * A + c⁻¹ * B := by
      intro c hc
      have hpt : ∀ s : ℝ, 2 * (‖φ (t - s)‖ * ‖g s‖) ≤ c * (‖φ (t - s)‖ ^ 2 * ‖g s‖) + c⁻¹ * ‖g s‖ := by
        intro s
        have hsq : 0 ≤ (Real.sqrt c * ‖φ (t - s)‖ - Real.sqrt c⁻¹) ^ 2 * ‖g s‖ := by positivity
        have hsc : Real.sqrt c ^ 2 = c := Real.sq_sqrt hc.le
        have hsci : Real.sqrt c⁻¹ ^ 2 = c⁻¹ := Real.sq_sqrt (inv_nonneg.mpr hc.le)
        have hprod : Real.sqrt c * Real.sqrt c⁻¹ = 1 := by
          rw [← Real.sqrt_mul hc.le, mul_inv_cancel₀ hc.ne', Real.sqrt_one]
        have hexp : (Real.sqrt c * ‖φ (t - s)‖ - Real.sqrt c⁻¹) ^ 2 =
            c * ‖φ (t - s)‖ ^ 2 - 2 * ‖φ (t - s)‖ + c⁻¹ := by
          linear_combination ‖φ (t - s)‖ ^ 2 * hsc + hsci - 2 * ‖φ (t - s)‖ * hprod
        rw [hexp] at hsq
        nlinarith [norm_nonneg (g s)]
      have hint_rhs : Integrable (fun s : ℝ => c * (‖φ (t - s)‖ ^ 2 * ‖g s‖) + c⁻¹ * ‖g s‖) volume :=
        (hint2.const_mul c).add (hg.norm.const_mul c⁻¹)
      have hle := integral_mono (hint1.const_mul 2) hint_rhs hpt
      rw [integral_const_mul, integral_add (hint2.const_mul c) (hg.norm.const_mul c⁻¹),
        integral_const_mul, integral_const_mul] at hle
      exact hle
    have hI2 : I ^ 2 ≤ A * B := by
      by_cases hA0 : A = 0
      · have hI0 : I ≤ 0 := by
          by_contra hpos; push Not at hpos
          have h1 := hAMGM ((B + 1) / I) (by positivity)
          rw [hA0, mul_zero, zero_add, inv_div] at h1
          have h2 : I / (B + 1) * B < I := by
            rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]; nlinarith
          linarith
        have : I = 0 := le_antisymm hI0 hI_nn
        rw [this, zero_pow (by norm_num), hA0, zero_mul]
      · by_cases hB0 : B = 0
        · have hI0 : I ≤ 0 := by
            by_contra hpos; push Not at hpos
            have h1 := hAMGM (I / (A + 1)) (by positivity)
            rw [hB0, mul_zero, add_zero] at h1
            have h2 : I / (A + 1) * A < I := by
              rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]; nlinarith
            linarith
          have : I = 0 := le_antisymm hI0 hI_nn
          rw [this, zero_pow (by norm_num), hB0, mul_zero]
        · have hApos : 0 < A := lt_of_le_of_ne hA_nn (Ne.symm hA0)
          have hBpos : 0 < B := lt_of_le_of_ne hB_nn (Ne.symm hB0)
          have h1 := hAMGM (Real.sqrt (B / A)) (Real.sqrt_pos.mpr (div_pos hBpos hApos))
          have hrew : Real.sqrt (B / A) * A + (Real.sqrt (B / A))⁻¹ * B = 2 * Real.sqrt (A * B) := by
            rw [Real.sqrt_div hBpos.le, inv_div]
            have hsqA : Real.sqrt A * Real.sqrt A = A := Real.mul_self_sqrt hApos.le
            have hsqB : Real.sqrt B * Real.sqrt B = B := Real.mul_self_sqrt hBpos.le
            have hAB : Real.sqrt (A * B) = Real.sqrt A * Real.sqrt B := Real.sqrt_mul hApos.le B
            have hAne : Real.sqrt A ≠ 0 := (Real.sqrt_pos.mpr hApos).ne'
            have hBne : Real.sqrt B ≠ 0 := (Real.sqrt_pos.mpr hBpos).ne'
            rw [hAB]; field_simp [hAne, hBne]; nlinarith
          rw [hrew] at h1
          have hI_le : I ≤ Real.sqrt (A * B) := by linarith
          calc I ^ 2 ≤ Real.sqrt (A * B) ^ 2 := sq_le_sq' (by linarith [Real.sqrt_nonneg (A * B)]) hI_le
            _ = A * B := Real.sq_sqrt (mul_nonneg hA_nn hB_nn)
    exact (sq_le_sq' (by linarith [norm_nonneg (∫ s : ℝ, φ (t - s) * g s)]) hnorm_le).trans hI2
  -- Integrate `hcs` over `t ∈ ℝ` via `ENNReal` Tonelli!
  have h1 : ∫⁻ t : ℝ, ENNReal.ofReal (‖∫ s : ℝ, φ (t - s) * g s‖ ^ 2) ≤
      ENNReal.ofReal (∫ s : ℝ, ‖g s‖) *
        ∫⁻ t : ℝ, ∫⁻ s : ℝ, ENNReal.ofReal (‖φ (t - s)‖ ^ 2 * ‖g s‖) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun t => ?_
    refine (ENNReal.ofReal_le_ofReal (hcs t)).trans ?_
    rw [ENNReal.ofReal_mul (integral_nonneg fun _ => by positivity), mul_comm]
    gcongr
    by_cases hi : Integrable (fun s : ℝ => ‖φ (t - s)‖ ^ 2 * ‖g s‖) volume
    · rw [ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ => by positivity)]
    · rw [integral_undef hi, ENNReal.ofReal_zero]; exact bot_le
  refine h1.trans (le_of_eq ?_)
  have hmeas : AEMeasurable (fun p : ℝ × ℝ => ENNReal.ofReal (‖φ (p.1 - p.2)‖ ^ 2 * ‖g p.2‖))
      (volume.prod volume) := by
    have h1' : AEMeasurable (fun p : ℝ × ℝ => ‖φ (p.1 - p.2)‖ ^ 2) (volume.prod volume) :=
      ((φ.continuous.comp (continuous_fst.sub continuous_snd)).norm.pow 2).aemeasurable
    have h2' : AEMeasurable (fun p : ℝ × ℝ => ‖g p.2‖) (volume.prod volume) :=
      hg.norm.aemeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
    exact (h1'.mul h2').ennreal_ofReal
  rw [lintegral_lintegral_swap hmeas]
  have hinner : ∀ s : ℝ, ∫⁻ t : ℝ, ENNReal.ofReal (‖φ (t - s)‖ ^ 2 * ‖g s‖) =
      ENNReal.ofReal (∫ r : ℝ, ‖φ r‖ ^ 2) * ENNReal.ofReal ‖g s‖ := fun s => by
    simp_rw [ENNReal.ofReal_mul (sq_nonneg _)]
    rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
      lintegral_sub_right_eq_self (fun r : ℝ => ENNReal.ofReal (‖φ r‖ ^ 2)) s,
      ← ofReal_integral_eq_lintegral_ofReal hφ2_int (Eventually.of_forall fun _ => sq_nonneg _)]
  simp_rw [hinner]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← ofReal_integral_eq_lintegral_ofReal hg.norm (Eventually.of_forall fun _ => norm_nonneg _)]
  rw [← ENNReal.ofReal_mul hφ2_nn, ← ENNReal.ofReal_mul hB_nn]
  congr 1; ring

/-- Pure pigeonhole packing bound for a `1`-separated set inside an `X`-cube (`1 ≤ X`):
`#Q_T ≤ (3 * (d + 1) * X) ^ (d + 1)`! -/
private lemma param_cube_card_le {d : ℕ} {X : ℝ} (hX : 1 ≤ X)
    {Q_T : Finset (Param d)} {ν : (Fin d → ℤ) × ℤ}
    (hsep : IsParamSeparated 1 Q_T) (hQ : ∀ P ∈ Q_T, cubeIdx3 X P = ν) :
    (Q_T.card : ℝ) ≤ (4 * ((d + 1 : ℕ) : ℝ) * X) ^ (d + 1) := by
  have hXpos : 0 < X := by linarith
  let K : ℝ := 2 * ((d + 1 : ℕ) : ℝ)
  have hKpos : 0 < K := by dsimp only [K]; positivity
  let M_nat : ℕ := Nat.ceil (K * X)
  let cell : Param d → (Fin d → ℤ) × ℤ := fun P =>
    (fun i => ⌊K * (P.1 i - (ν.1 i : ℝ) * X)⌋, ⌊K * (P.2 - (ν.2 : ℝ) * X)⌋)
  let box : Finset ((Fin d → ℤ) × ℤ) :=
    (Fintype.piFinset fun _ : Fin d => Finset.Icc (0 : ℤ) (M_nat : ℤ)) ×ˢ Finset.Icc (0 : ℤ) (M_nat : ℤ)
  have hmaps : ∀ P ∈ Q_T, cell P ∈ box := by
    intro P hP
    have hν := hQ P hP
    have hfst : ∀ i : Fin d, ⌊P.1 i / X⌋ = ν.1 i := fun i => congrFun (congrArg Prod.fst hν) i
    have hsnd : ⌊P.2 / X⌋ = ν.2 := congrArg Prod.snd hν
    refine Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun i => ?_, ?_⟩
    · rw [Finset.mem_Icc]
      have hlo : (ν.1 i : ℝ) * X ≤ P.1 i := by rw [← hfst i]; exact (le_div_iff₀ hXpos).mp (Int.floor_le _)
      have hhi : P.1 i < ((ν.1 i : ℝ) + 1) * X := by rw [← hfst i]; exact (div_lt_iff₀ hXpos).mp (Int.lt_floor_add_one _)
      constructor
      · exact Int.floor_nonneg.mpr (mul_nonneg hKpos.le (by linarith))
      · exact Int.floor_le_iff.mpr (by
          have h1 : K * (P.1 i - (ν.1 i : ℝ) * X) < K * X := mul_lt_mul_of_pos_left (by linarith) hKpos
          have h2 : K * X ≤ (M_nat : ℝ) := Nat.le_ceil _
          push_cast; linarith)
    · rw [Finset.mem_Icc]
      have hlo : (ν.2 : ℝ) * X ≤ P.2 := by rw [← hsnd]; exact (le_div_iff₀ hXpos).mp (Int.floor_le _)
      have hhi : P.2 < ((ν.2 : ℝ) + 1) * X := by rw [← hsnd]; exact (div_lt_iff₀ hXpos).mp (Int.lt_floor_add_one _)
      constructor
      · exact Int.floor_nonneg.mpr (mul_nonneg hKpos.le (by linarith))
      · exact Int.floor_le_iff.mpr (by
          have h1 : K * (P.2 - (ν.2 : ℝ) * X) < K * X := mul_lt_mul_of_pos_left (by linarith) hKpos
          have h2 : K * X ≤ (M_nat : ℝ) := Nat.le_ceil _
          push_cast; linarith)
  have hinj : Set.InjOn cell (Q_T : Set (Param d)) := by
    intro P hP Q hQ' hcell
    by_contra hne
    have h1 := hsep P hP Q hQ' hne
    have hfl_diff : ∀ a b : ℝ, ⌊K * a⌋ = ⌊K * b⌋ → |a - b| < 1 / K := by
      intro a b hab
      have h1a := Int.floor_le (K * a); have h2a := Int.lt_floor_add_one (K * a)
      have h1b := Int.floor_le (K * b); have h2b := Int.lt_floor_add_one (K * b)
      rw [hab] at h1a h2a
      have hab' : |K * (a - b)| < 1 := by rw [mul_sub, abs_lt]; constructor <;> linarith
      rw [abs_mul, abs_of_pos hKpos, ← lt_div_iff₀' hKpos] at hab'; exact hab'
    have hcoord : ∀ i : Fin d, |P.1 i - Q.1 i| < 1 / K := fun i => by
      have hi : ⌊K * (P.1 i - (ν.1 i : ℝ) * X)⌋ = ⌊K * (Q.1 i - (ν.1 i : ℝ) * X)⌋ :=
        congrFun (congrArg Prod.fst hcell) i
      simpa using hfl_diff _ _ hi
    have h2 : |P.2 - Q.2| < 1 / K := by
      have hi : ⌊K * (P.2 - (ν.2 : ℝ) * X)⌋ = ⌊K * (Q.2 - (ν.2 : ℝ) * X)⌋ :=
        congrArg Prod.snd hcell
      simpa using hfl_diff _ _ hi
    have hnsq : ‖(P - Q).1‖ ^ 2 + (P - Q).2 ^ 2 < 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hsum : ∑ i : Fin d, ‖(P - Q).1 i‖ ^ 2 ≤ (d : ℝ) * (1 / K) ^ 2 := by
        calc ∑ i : Fin d, ‖(P - Q).1 i‖ ^ 2
            ≤ ∑ _i : Fin d, (1 / K) ^ 2 := Finset.sum_le_sum fun i _ => by
              rw [Real.norm_eq_abs]; change |P.1 i - Q.1 i| ^ 2 ≤ _
              exact sq_le_sq' (by linarith [abs_nonneg (P.1 i - Q.1 i), hcoord i]) (hcoord i).le
          _ = (d : ℝ) * (1 / K) ^ 2 := by simp
      have hp2 : (P - Q).2 ^ 2 ≤ (1 / K) ^ 2 := by
        change (P.2 - Q.2) ^ 2 ≤ _; rw [← sq_abs]
        exact sq_le_sq' (by linarith [abs_nonneg (P.2 - Q.2), h2]) h2.le
      have htot : ((d : ℝ) + 1) * (1 / K) ^ 2 < 1 := by
        dsimp only [K]; push_cast
        have hd1 : (1 : ℝ) ≤ (d : ℝ) + 1 := by linarith [show (0 : ℝ) ≤ (d : ℝ) from Nat.cast_nonneg d]
        rw [one_div, inv_pow, ← div_eq_mul_inv, div_lt_one (by positivity)]
        nlinarith
      linarith
    have hlt : euclidParamNorm (P - Q) < 1 := by
      unfold euclidParamNorm; exact (Real.sqrt_lt' one_pos).mpr (by simpa using hnsq)
    linarith
  have hcard_le : Q_T.card ≤ box.card := Finset.card_le_card_of_injOn cell hmaps hinj
  have hbox_card : box.card = (M_nat + 1) ^ (d + 1) := by
    dsimp only [box]
    rw [Finset.card_product, Fintype.card_piFinset]
    have hc : (Finset.Icc (0 : ℤ) (M_nat : ℤ)).card = M_nat + 1 := by rw [Int.card_Icc]; omega
    simp_rw [hc]; rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_succ]
  rw [hbox_card] at hcard_le
  have hM_le : ((M_nat + 1 : ℕ) : ℝ) ≤ 4 * ((d + 1 : ℕ) : ℝ) * X := by
    have hlt : (M_nat : ℝ) < K * X + 1 := Nat.ceil_lt_add_one (by positivity)
    have h1 : (1 : ℝ) ≤ ((d + 1 : ℕ) : ℝ) * X := by
      have : (1 : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos d
      nlinarith
    dsimp only [K] at hlt; push_cast at hlt h1 ⊢; linarith
  calc (Q_T.card : ℝ) ≤ (((M_nat + 1) ^ (d + 1) : ℕ) : ℝ) := by exact_mod_cast hcard_le
    _ = ((M_nat + 1 : ℕ) : ℝ) ^ (d + 1) := by push_cast; rfl
    _ ≤ (4 * ((d + 1 : ℕ) : ℝ) * X) ^ (d + 1) := pow_le_pow_left₀ (by positivity) hM_le _

/-- Exact algebraic identity connecting `osc_integral_bound_hd`'s phase norm
`√(b'^2 + ‖z'‖^2 + a'^2)` to `euclidNorm3 (chartL3 D θ ΔP)`! -/
private lemma osc_norm_eq_euclidNorm3 {m : ℕ} {D : ℝ} (hD : 0 < D)
    (U : Space (m + 1) ≃ₗᵢ[ℝ] Space (m + 1)) (θ : Space (m + 1))
    (hθ : θ ∈ unitSphere (m + 1))
    (hU : U (EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ)) = θ)
    (ΔP : Param (m + 1)) :
    let b' : ℝ := piProj θ ΔP
    let z' : Space m := (1 / D) • tangentProjU3 U ΔP.1
    let a' : ℝ := (1 / D ^ 2) * inner ℝ ΔP.1 θ
    Real.sqrt (b' ^ 2 + ‖z'‖ ^ 2 + a' ^ 2) = euclidNorm3 (chartL3 D θ ΔP) := by
  intro b' z' a'
  have hθn : ‖θ‖ = 1 := by rwa [unitSphere, Metric.mem_sphere, dist_zero_right] at hθ
  have hθsq : inner ℝ θ θ = 1 := by rw [real_inner_self_eq_norm_sq, hθn, one_pow]
  -- Show `‖tangentProjU3 U ΔP.1‖ ^ 2 = ‖orthProj θ ΔP.1‖ ^ 2`!
  have horth_eq : ‖tangentProjU3 U ΔP.1‖ ^ 2 = ‖orthProj θ ΔP.1‖ ^ 2 := by
    have he0 : U.symm θ = EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ) := by
      rw [← hU, U.symm_apply_apply]
    have hin0 : (U.symm ΔP.1) 0 = inner ℝ ΔP.1 θ := by
      have h1 : inner ℝ (U.symm ΔP.1) (U.symm θ) = inner ℝ ΔP.1 θ := U.symm.inner_map_map _ _
      rw [← h1, he0, EuclideanSpace.inner_single_right]; simp
    have hnorm_tot : ‖ΔP.1‖ ^ 2 = (inner ℝ ΔP.1 θ) ^ 2 + ‖tangentProjU3 U ΔP.1‖ ^ 2 := by
      rw [← U.symm.norm_map ΔP.1, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ, hin0, Real.norm_eq_abs, sq_abs]
      congr 1; rw [EuclideanSpace.norm_sq_eq]; rfl
    have horth_sq : ‖orthProj θ ΔP.1‖ ^ 2 = ‖ΔP.1‖ ^ 2 - (inner ℝ ΔP.1 θ) ^ 2 := by
      unfold orthProj
      rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, hθn, mul_one, sq_abs]
      ring
    linarith
  have hchart1_sq : ‖(chartL3 D θ ΔP).1‖ ^ 2 = ‖z'‖ ^ 2 + a' ^ 2 := by
    dsimp only [chartL3, z', a']
    have horth_θ : inner ℝ (orthProj θ ΔP.1) θ = 0 := by
      unfold orthProj; rw [inner_sub_left, real_inner_smul_left, hθsq, mul_one, sub_self]
    rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, horth_θ, mul_zero, mul_zero,
      norm_smul, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      hθn, mul_one, mul_pow, mul_pow, sq_abs, sq_abs, horth_eq]
    ring
  unfold euclidNorm3
  congr 1
  change b' ^ 2 + ‖z'‖ ^ 2 + a' ^ 2 = ‖(chartL3 D θ ΔP).1‖ ^ 2 + b' ^ 2
  rw [hchart1_sq]; ring

end

end Step3HD
end

section
open Finset MeasureTheory Set Classical Filter FourierTransform ZeroLossLocalSmoothing ZeroLossLocalSmoothing.Proofs
open scoped ENNReal ContDiff RealInnerProductSpace FourierTransform SchwartzMap

namespace Step3Part2HD

noncomputable section

private def chartL32 {d : ℕ} (D : ℝ) (θ : Space d) (P : Param d) : Param d :=
  ((1 / D) • orthProj θ P.1 + ((1 / D ^ (2 : ℕ)) * inner ℝ P.1 θ) • θ, piProj θ P)

private def euclidNorm32 {d : ℕ} (P : Param d) : ℝ :=
  Real.sqrt (‖P.1‖ ^ 2 + P.2 ^ 2)

private def consSpace32 (m : ℕ) (p : ℝ × Space m) : Space (m + 1) :=
  WithLp.toLp 2 (Fin.cons p.1 (fun i : Fin m => p.2 i))

private def capOmegaU32 {m : ℕ} (D : ℝ) (U : Space (m + 1) ≃ₗᵢ[ℝ] Space (m + 1)) (v : Space m) :
    Space (m + 1) :=
  U (consSpace32 m (Real.sqrt (1 - ‖v‖ ^ 2 / D ^ 2), (1 / D) • v))

private def kappaD32 {m : ℕ} (D : ℝ) (v : Space m) : ℝ :=
  D ^ 2 * (1 - Real.sqrt (1 - ‖v‖ ^ 2 / D ^ 2))

private def tangentProjU32 {m : ℕ} (U : Space (m + 1) ≃ₗᵢ[ℝ] Space (m + 1)) (y : Space (m + 1)) : Space m :=
  WithLp.toLp 2 (fun i : Fin m => (U.symm y) i.succ)

private def fourier1_32 (f : ℝ → ℂ) (ρ : ℝ) : ℂ :=
  ∫ t : ℝ, f t * ePhase (-(t * ρ))

private lemma norm_ePhase32 (a : ℝ) : ‖ePhase a‖ = 1 := by
  unfold ePhase
  have harg : 2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) = ((2 * Real.pi * a : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]

private lemma continuous_ePhase32 : Continuous ePhase := by
  unfold ePhase
  exact Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)

/-! ### 1. Differentiating `v ↦ ∫ s', g v s' * ePhase (-(s' * ρ))` and `ρ ↦ ∫ s', ...` under the integral sign -/

private lemma integral_finsetSum32 {α' E' ι' : Type*} [MeasurableSpace α'] {μ' : Measure α'}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
    (s : Finset ι') (f : ι' → α' → E') (hf : ∀ i ∈ s, Integrable (f i) μ') :
    ∫ x, ∑ i ∈ s, f i x ∂μ' = ∑ i ∈ s, ∫ x, f i x ∂μ' := by
  have hall : ∀ t : Finset ι', (∀ i ∈ t, Integrable (f i) μ') → Integrable (fun x => ∑ i ∈ t, f i x) μ' := by
    intro t; induction t using Finset.induction_on with
    | empty => intro _; simp
    | @insert a t ha ih =>
      intro ht
      have heq : (fun x => ∑ i ∈ insert a t, f i x) = fun x => f a x + ∑ i ∈ t, f i x :=
        funext fun x => Finset.sum_insert ha
      rw [heq]; exact (ht a (Finset.mem_insert_self _ _)).add (ih fun i hi => ht i (Finset.mem_insert_of_mem hi))
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have heq : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x :=
      funext fun x => Finset.sum_insert ha
    rw [heq, integral_add (hf a (Finset.mem_insert_self _ _))
      (hall s fun i hi => hf i (Finset.mem_insert_of_mem hi)), Finset.sum_insert ha,
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

private lemma param_fderiv_compact_1d {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (F : Space m → ℝ → E)
    (hF_cd : ContDiff ℝ (∞ : WithTop ℕ∞) (fun p : Space m × ℝ => F p.1 p.2))
    (hF_supp : ∀ v s', 2 < |s'| → F v s' = 0) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (fun p : Space m × ℝ => fderiv ℝ (fun w => F w p.2) p.1) ∧
    (∀ v s', 2 < |s'| → fderiv ℝ (fun w => F w s') v = 0) ∧
    (∀ v, HasFDerivAt (fun w => ∫ s' : ℝ, F w s') (∫ s' : ℝ, fderiv ℝ (fun w => F w s') v) v) := by
  let inlL : Space m →L[ℝ] Space m × ℝ := ContinuousLinearMap.inl ℝ (Space m) ℝ
  have hfd_eq : (fun p : Space m × ℝ => fderiv ℝ (fun w => F w p.2) p.1) =
      fun p => (fderiv ℝ (fun q : Space m × ℝ => F q.1 q.2) p).comp inlL := by
    funext p
    have h1 := (hF_cd.differentiable (by simp) p).hasFDerivAt.comp p.1
      ((hasFDerivAt_id p.1).prodMk (hasFDerivAt_const p.2 p.1))
    have heq : (ContinuousLinearMap.id ℝ (Space m)).prod (0 : Space m →L[ℝ] ℝ) = inlL := by
      ext x <;> simp [inlL]
    rw [heq] at h1; exact h1.fderiv
  have hF'_cd : ContDiff ℝ (∞ : WithTop ℕ∞) (fun p : Space m × ℝ => fderiv ℝ (fun w => F w p.2) p.1) := by
    rw [hfd_eq]
    exact (ContinuousLinearMap.compL ℝ (Space m) (Space m × ℝ) E |>.flip inlL).contDiff.comp
      (hF_cd.fderiv_right (m := ∞) (by simp))
  have hF'_supp : ∀ v s', 2 < |s'| → fderiv ℝ (fun w => F w s') v = 0 := by
    intro v s' hs'
    have h0 : (fun w => F w s') = fun _ => (0 : E) := funext fun w => hF_supp w s' hs'
    rw [h0, fderiv_const_apply]
  refine ⟨hF'_cd, hF'_supp, fun v => ?_⟩
  have hcomp : IsCompact (Metric.closedBall v 1 ×ˢ Set.Icc (-2 : ℝ) 2) :=
    (isCompact_closedBall v 1).prod isCompact_Icc
  obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn hF'_cd.continuous.norm.continuousOn
  let B : ℝ → ℝ := (Set.Icc (-2 : ℝ) 2).indicator (fun _ => max 0 M)
  have hB_int : Integrable B volume :=
    (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const (by simp))
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun w s' => F w s') (F' := fun w s' => fderiv ℝ (fun u => F u s') w)
    (bound := B) (s := Metric.ball v 1) (x₀ := v) (Metric.ball_mem_nhds v one_pos)
    ?_ ?_ ?_ ?_ hB_int ?_
  · exact Eventually.of_forall fun w =>
      (hF_cd.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · have hcs : HasCompactSupport (fun s' => F v s') :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (-2 : ℝ)) (b := 2)) fun s' hs' => by
        by_contra hnot; rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnot
        have : 2 < |s'| := by rcases hnot with h | h <;> [rw [abs_of_neg (by linarith)]; rw [abs_of_pos (by linarith)]] <;> linarith
        exact hs' (hF_supp v s' this)
    exact (hF_cd.continuous.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport hcs
  · exact (hF'_cd.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · refine Eventually.of_forall fun s' w hw => ?_
    dsimp only [B]; rw [Set.indicator_apply]
    by_cases hs : s' ∈ Set.Icc (-2 : ℝ) 2
    · rw [ite_eq_left_iff.mpr fun h => absurd hs h]
      have hmem : (w, s') ∈ Metric.closedBall v 1 ×ˢ Set.Icc (-2 : ℝ) 2 := ⟨Metric.ball_subset_closedBall hw, hs⟩
      have hb := hM (w, s') hmem
      rw [Real.norm_of_nonneg (norm_nonneg _)] at hb
      exact hb.trans (le_max_right _ _)
    · have hgt : 2 < |s'| := by
        rw [Set.mem_Icc, not_and_or, not_le, not_le] at hs
        rcases hs with h | h <;> [rw [abs_of_neg (by linarith)]; rw [abs_of_pos (by linarith)]] <;> linarith
      rw [hF'_supp w s' hgt, norm_zero, if_neg hs]
  · exact Eventually.of_forall fun s' w _ =>
      ((hF_cd.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) w).hasFDerivAt

private lemma lie_contDiff_and_integral {m : ℕ} {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (e : E ≃ₗᵢ[ℝ] F) (f : Space m × ℝ → E) (hf : ContDiff ℝ (∞ : WithTop ℕ∞) f) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (fun p => e (f p)) ∧
    ∀ (g : ℝ → E), ∫ s' : ℝ, e (g s') = e (∫ s' : ℝ, g s') :=
  ⟨e.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp hf,
   fun g => e.toLinearIsometry.integral_comp_comm g⟩

/-- Smoothness & derivative bounds in `v` for `v ↦ ∫ s', G v s'` when `G : Space m → ℝ → ℂ`
is smooth in `(v, s')` and vanishes for `|s'| > 2`! -/
private lemma iteratedFDeriv_integral_compact_1d {m : ℕ} (G : Space m → ℝ → ℂ)
    (hG_cd : ContDiff ℝ (∞ : WithTop ℕ∞) (fun p : Space m × ℝ => G p.1 p.2))
    (hG_supp : ∀ v s', 2 < |s'| → G v s' = 0) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (fun v => ∫ s' : ℝ, G v s') ∧
    ∀ (k : ℕ) (v : Space m),
      iteratedFDeriv ℝ k (fun w => ∫ s' : ℝ, G w s') v =
        ∫ s' : ℝ, iteratedFDeriv ℝ k (fun w => G w s') v := by
  let H : ∀ k : ℕ, Space m → ℝ → ContinuousMultilinearMap ℝ (fun _ : Fin k => Space m) ℂ :=
    fun k v s' => iteratedFDeriv ℝ k (fun w => G w s') v
  have hind : ∀ k : ℕ,
      ContDiff ℝ (∞ : WithTop ℕ∞) (fun p : Space m × ℝ => H k p.1 p.2) ∧
      (∀ v s', 2 < |s'| → H k v s' = 0) ∧
      (∀ v, iteratedFDeriv ℝ k (fun w => ∫ s' : ℝ, G w s') v = ∫ s' : ℝ, H k v s') ∧
      (∀ v, DifferentiableAt ℝ (iteratedFDeriv ℝ k (fun w => ∫ s' : ℝ, G w s')) v) := by
    intro k
    induction k with
    | zero =>
      let e0 := (continuousMultilinearCurryFin0 ℝ (Space m) ℂ).symm
      have hH0_eq : (fun p : Space m × ℝ => H 0 p.1 p.2) = fun p => e0 (G p.1 p.2) := by
        funext p; ext _; simp [H, e0]
      have hH0_cd : ContDiff ℝ (∞ : WithTop ℕ∞) (fun p : Space m × ℝ => H 0 p.1 p.2) := by
        rw [hH0_eq]; exact e0.toContinuousLinearMap.contDiff.comp hG_cd
      have hH0_supp : ∀ v s', 2 < |s'| → H 0 v s' = 0 := fun v s' hs => by
        ext _; simp [H, hG_supp v s' hs]
      have hH0_int : ∀ v, iteratedFDeriv ℝ 0 (fun w => ∫ s' : ℝ, G w s') v = ∫ s' : ℝ, H 0 v s' := by
        intro v
        have hintG : Integrable (fun s' => G v s') volume := by
          have hcs : HasCompactSupport (fun s' => G v s') :=
            HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (-2 : ℝ)) (b := 2)) fun s' hs' => by
              by_contra hnot; rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnot
              have : 2 < |s'| := by rcases hnot with h | h <;> [rw [abs_of_neg (by linarith)]; rw [abs_of_pos (by linarith)]] <;> linarith
              exact hs' (hG_supp v s' this)
          exact (hG_cd.continuous.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport hcs
        have hcomm := e0.toContinuousLinearMap.integral_comp_comm hintG
        rw [show (fun s' => H 0 v s') = fun s' => e0.toContinuousLinearMap (G v s') from
          funext fun s' => congrFun hH0_eq (v, s'), hcomm]
        ext _; simp [e0]
      obtain ⟨_, _, hfd0⟩ := param_fderiv_compact_1d (H 0) hH0_cd hH0_supp
      refine ⟨hH0_cd, hH0_supp, hH0_int, fun v => ?_⟩
      rw [show iteratedFDeriv ℝ 0 (fun w => ∫ s' : ℝ, G w s') = fun w => ∫ s' : ℝ, H 0 w s' from funext hH0_int]
      exact (hfd0 v).differentiableAt
    | succ k ih =>
      obtain ⟨hHk_cd, hHk_supp, hHk_int, _⟩ := ih
      obtain ⟨hHk'_cd, hHk'_supp, hHk'_fd⟩ := param_fderiv_compact_1d (H k) hHk_cd hHk_supp
      let eL := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => Space m) ℂ).symm
      obtain ⟨heL_cd, heL_int⟩ := lie_contDiff_and_integral eL (fun p : Space m × ℝ => fderiv ℝ (fun w => H k w p.2) p.1) hHk'_cd
      have hHsucc_eq : (fun p : Space m × ℝ => H (k + 1) p.1 p.2) =
          fun p => eL (fderiv ℝ (fun w => H k w p.2) p.1) := by
        funext p; dsimp only [H, eL]; rw [iteratedFDeriv_succ_eq_comp_left]; rfl
      have hHsucc_cd : ContDiff ℝ (∞ : WithTop ℕ∞) (fun p : Space m × ℝ => H (k + 1) p.1 p.2) := by
        rw [hHsucc_eq]; exact heL_cd
      have hHsucc_supp : ∀ v s', 2 < |s'| → H (k + 1) v s' = 0 := fun v s' hs => by
        rw [congrFun hHsucc_eq (v, s'), hHk'_supp v s' hs, eL.map_zero]
      have hHsucc_int : ∀ v, iteratedFDeriv ℝ (k + 1) (fun w => ∫ s' : ℝ, G w s') v = ∫ s' : ℝ, H (k + 1) v s' := by
        intro v
        rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply,
          show iteratedFDeriv ℝ k (fun w => ∫ s' : ℝ, G w s') = fun w => ∫ s' : ℝ, H k w s' from funext hHk_int,
          (hHk'_fd v).fderiv]
        rw [show (fun s' => H (k + 1) v s') = fun s' => eL (fderiv ℝ (fun w => H k w s') v) from
          funext fun s' => congrFun hHsucc_eq (v, s'), heL_int]
      obtain ⟨_, _, hfd_s⟩ := param_fderiv_compact_1d (H (k + 1)) hHsucc_cd hHsucc_supp
      refine ⟨hHsucc_cd, hHsucc_supp, hHsucc_int, fun v => ?_⟩
      rw [show iteratedFDeriv ℝ (k + 1) (fun w => ∫ s' : ℝ, G w s') = fun w => ∫ s' : ℝ, H (k + 1) w s' from
        funext hHsucc_int]
      exact (hfd_s v).differentiableAt
  refine ⟨?_, fun k v => (hind k).2.2.1 v⟩
  rw [contDiff_infty]
  intro n
  exact contDiff_of_differentiable_iteratedFDeriv fun k _ => (hind k).2.2.2

/-- Smoothness & `ρ`-derivative bounds for `ρ ↦ ∫ s', f s' * ePhase (-(s' * ρ))`
when `f : ℝ → ℂ` is continuous and vanishes for `|s'| > 2`! -/
private lemma fourier1_compact_deriv_bound (f : ℝ → ℂ) (hf_cont : Continuous f)
    (hf_supp : ∀ s', 2 < |s'| → f s' = 0) (M : ℝ) (hM0 : 0 ≤ M) (hf_bd : ∀ s', ‖f s'‖ ≤ M) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (fun ρ => fourier1_32 f ρ) ∧
    ∀ (k : ℕ) (ρ : ℝ), ‖iteratedDeriv k (fun r => fourier1_32 f r) ρ‖ ≤ 4 * (4 * Real.pi) ^ k * M := by
  let Dn : ℕ → ℝ → ℂ := fun n ρ =>
    ∫ s' : ℝ, (-(2 * (Real.pi : ℂ) * Complex.I * (s' : ℂ))) ^ n * f s' * ePhase (-(s' * ρ))
  have hcs : HasCompactSupport f :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (-2 : ℝ)) (b := 2)) fun s' hs' => by
      by_contra hnot; rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnot
      have : 2 < |s'| := by rcases hnot with h | h <;> [rw [abs_of_neg (by linarith)]; rw [abs_of_pos (by linarith)]] <;> linarith
      exact hs' (hf_supp s' this)
  have hDn_d : ∀ n ρ, HasDerivAt (Dn n) (Dn (n + 1) ρ) ρ := by
    intro n ρ
    have hbd_int : ∀ k : ℕ, Integrable (fun s' : ℝ =>
        ‖(-(2 * (Real.pi : ℂ) * Complex.I * (s' : ℂ))) ^ k * f s'‖) volume := fun k =>
      ((((continuous_const.mul Complex.continuous_ofReal).neg.pow k).mul hf_cont).norm).integrable_of_hasCompactSupport
        hcs.mul_left.norm
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun (r : ℝ) (s' : ℝ) => (-(2 * (Real.pi : ℂ) * Complex.I * (s' : ℂ))) ^ n * f s' * ePhase (-(s' * r)))
      (F' := fun (r : ℝ) (s' : ℝ) => (-(2 * (Real.pi : ℂ) * Complex.I * (s' : ℂ))) ^ (n + 1) * f s' * ePhase (-(s' * r)))
      (bound := fun (s' : ℝ) => ‖(-(2 * (Real.pi : ℂ) * Complex.I * (s' : ℂ))) ^ (n + 1) * f s'‖)
      (s := Set.univ) (x₀ := ρ) Filter.univ_mem ?_ ?_ ?_ ?_ (hbd_int (n + 1)) ?_).2
    · exact Eventually.of_forall fun r =>
        ((((continuous_const.mul Complex.continuous_ofReal).neg.pow n).mul hf_cont).mul
          (continuous_ePhase32.comp (continuous_id.mul continuous_const).neg)).aestronglyMeasurable
    · exact (hbd_int n).mono'
        ((((continuous_const.mul Complex.continuous_ofReal).neg.pow n).mul hf_cont).mul
          (continuous_ePhase32.comp (continuous_id.mul continuous_const).neg)).aestronglyMeasurable
        (Eventually.of_forall fun s' => by rw [norm_mul, norm_ePhase32, mul_one])
    · exact ((((continuous_const.mul Complex.continuous_ofReal).neg.pow (n + 1)).mul hf_cont).mul
        (continuous_ePhase32.comp (continuous_id.mul continuous_const).neg)).aestronglyMeasurable
    · exact Eventually.of_forall fun s' r _ => by rw [norm_mul, norm_ePhase32, mul_one]
    · refine Eventually.of_forall fun s' r _ => ?_
      have he : HasDerivAt (fun x : ℝ => ePhase (-(s' * x)))
          (ePhase (-(s' * r)) * (-(2 * (Real.pi : ℂ) * Complex.I * (s' : ℂ)))) r := by
        unfold ePhase
        have h1 : HasDerivAt (fun x : ℝ => -(s' * x)) (-s') r := by
          convert (hasDerivAt_id' r).const_mul (-s') using 1
          · funext x; ring
          · ring
        have hlin : HasDerivAt (fun x : ℝ => (2 * (Real.pi : ℂ) * Complex.I) * ((-(s' * x) : ℝ) : ℂ))
            (-(2 * (Real.pi : ℂ) * Complex.I * (s' : ℂ))) r := by
          convert (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt r h1).const_mul (2 * (Real.pi : ℂ) * Complex.I) using 1
          · funext x; rfl
          · rw [Complex.ofRealCLM_apply, Complex.ofReal_neg]; ring
        exact hlin.cexp
      convert he.const_mul ((-(2 * (Real.pi : ℂ) * Complex.I * (s' : ℂ))) ^ n * f s') using 1
      rw [pow_succ]; ring
  have hiter_eq : ∀ k : ℕ, iteratedDeriv k (fun r => fourier1_32 f r) = Dn k := by
    intro k
    induction k with
    | zero => funext ρ; simp [iteratedDeriv_zero, Dn, fourier1_32]
    | succ k ih => rw [iteratedDeriv_succ, ih]; funext ρ; exact (hDn_d k ρ).deriv
  have hcd : ContDiff ℝ (∞ : WithTop ℕ∞) (fun ρ => fourier1_32 f ρ) := by
    rw [contDiff_infty]
    intro n
    exact contDiff_of_differentiable_iteratedDeriv fun k _ => by
      rw [hiter_eq k]; exact fun ρ => (hDn_d k ρ).differentiableAt
  refine ⟨hcd, fun k ρ => ?_⟩
  rw [hiter_eq k]
  dsimp only [Dn]
  let B : ℝ → ℝ := (Set.Icc (-2 : ℝ) 2).indicator (fun _ => (4 * Real.pi) ^ k * M)
  have hB_int : Integrable B volume :=
    (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const (by simp))
  refine (MeasureTheory.norm_integral_le_of_norm_le hB_int (Eventually.of_forall fun s' => ?_)).trans (le_of_eq ?_)
  · dsimp only [B]; rw [Set.indicator_apply]
    by_cases hs : s' ∈ Set.Icc (-2 : ℝ) 2
    · rw [ite_eq_left_iff.mpr fun h => absurd hs h]
      have habs : |s'| ≤ 2 := abs_le.mpr hs
      rw [norm_mul, norm_ePhase32, mul_one, norm_mul, norm_pow, norm_neg, norm_mul, norm_mul, norm_mul,
        Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one,
        Complex.norm_real, Real.norm_eq_abs]
      refine mul_le_mul (pow_le_pow_left₀ (by positivity) (by nlinarith [Real.pi_pos]) k) (hf_bd s')
        (norm_nonneg _) (by positivity)
    · have hgt : 2 < |s'| := by
        rw [Set.mem_Icc, not_and_or, not_le, not_le] at hs
        rcases hs with h | h <;> [rw [abs_of_neg (by linarith)]; rw [abs_of_pos (by linarith)]] <;> linarith
      rw [hf_supp s' hgt, mul_zero, zero_mul, norm_zero]
      split_ifs <;> positivity
  · dsimp only [B]
    rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, Measure.real,
      Real.volume_Icc, ENNReal.toReal_ofReal (by norm_num)]
    ring

/-! ### 2. Smooth Jacobian Factor `(1 - ‖v‖^2 / D^2)^(-1/2)` Bounds -/

private def jacBump (m : ℕ) : ContDiffBump (0 : Space m) :=
  ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩

private def jacPhiSmooth (m : ℕ) (x : Space m) : ℝ :=
  (Real.sqrt (1 - (jacBump m x) * ‖x‖ ^ 2))⁻¹

private def jacSmooth {m : ℕ} (D : ℝ) (v : Space m) : ℝ :=
  jacPhiSmooth m (D⁻¹ • v)

private lemma jacSmooth_bounds (m : ℕ) :
    ∃ C_jac : ℕ → ℝ, (∀ k, 1 ≤ C_jac k) ∧
      ∀ (D : ℝ), 100 ≤ D →
        ContDiff ℝ (∞ : WithTop ℕ∞) (jacSmooth (m := m) D) ∧
        (∀ v : Space m, ‖v‖ ≤ 3 → jacSmooth D v = (Real.sqrt (1 - ‖v‖ ^ 2 / D ^ 2))⁻¹) ∧
        (∀ k : ℕ, ∀ v : Space m, ‖v‖ ≤ 3 → ‖iteratedFDeriv ℝ k (jacSmooth (m := m) D) v‖ ≤ C_jac k) := by
  have hphi_cd : ContDiff ℝ (∞ : WithTop ℕ∞) (jacPhiSmooth m) := by
    have hsq_cd : ContDiff ℝ (∞ : WithTop ℕ∞) (fun x : Space m => 1 - (jacBump m x) * ‖x‖ ^ 2) := by
      have h : (fun x : Space m => 1 - (jacBump m x) * ‖x‖ ^ 2) = fun x => 1 - (jacBump m x) * inner ℝ x x := by
        funext x; rw [real_inner_self_eq_norm_sq]
      rw [h]; exact contDiff_const.sub ((jacBump m).contDiff.mul (contDiff_id.inner ℝ contDiff_id))
    have hpos : ∀ x : Space m, 1 / 2 ≤ 1 - (jacBump m x) * ‖x‖ ^ 2 := fun x => by
      by_cases hx : ‖x‖ < 1 / 2
      · have hb1 := (jacBump m).le_one (x := x); have hb0 := (jacBump m).nonneg (x := x)
        have hsq : ‖x‖ ^ 2 < 1 / 4 := by nlinarith [norm_nonneg x]
        nlinarith
      · have hb0 : jacBump m x = 0 := by
          by_contra hne
          have hm : x ∈ Function.support ((jacBump m) : Space m → ℝ) := hne
          rw [(jacBump m).support_eq, Metric.mem_ball, dist_zero_right] at hm; exact hx hm
        rw [hb0, zero_mul, sub_zero]; norm_num
    have hsqrt_cd : ContDiff ℝ (∞ : WithTop ℕ∞) (fun x : Space m => Real.sqrt (1 - (jacBump m x) * ‖x‖ ^ 2)) := by
      rw [contDiff_iff_contDiffAt]
      intro x; exact (Real.contDiffAt_sqrt (by linarith [hpos x])).comp x hsq_cd.contDiffAt
    exact hsqrt_cd.inv fun x => (Real.sqrt_pos.mpr (by linarith [hpos x])).ne'
  have hbd : ∀ k : ℕ, ∃ M : ℝ, 1 ≤ M ∧ ∀ x : Space m, ‖x‖ ≤ 1 / 4 → ‖iteratedFDeriv ℝ k (jacPhiSmooth m) x‖ ≤ M := by
    intro k
    obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : Space m) (1 / 4)).exists_bound_of_continuousOn
      (hphi_cd.continuous_iteratedFDeriv (m := k) (WithTop.coe_le_coe.mpr le_top)).norm.continuousOn
    refine ⟨max 1 M, le_max_left _ _, fun x hx => ?_⟩
    have h1 := hM x (by rw [Metric.mem_closedBall, dist_zero_right]; exact hx)
    rw [Real.norm_of_nonneg (norm_nonneg _)] at h1; exact h1.trans (le_max_right _ _)
  choose C_jac hCjac1 hCjac using hbd
  refine ⟨C_jac, hCjac1, fun D hD => ?_⟩
  have hDpos : 0 < D := by linarith
  refine ⟨hphi_cd.comp ((contDiff_const (c := D⁻¹)).smul contDiff_id), ?_, ?_⟩
  · intro v hv
    have hsc : D⁻¹ • v ∈ Metric.closedBall (0 : Space m) (1 / 4) := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hDpos),
        inv_mul_eq_div, div_le_iff₀ hDpos]; linarith
    dsimp only [jacSmooth, jacPhiSmooth]
    rw [(jacBump m).one_of_mem_closedBall hsc, one_mul, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hDpos), mul_pow, inv_pow, inv_mul_eq_div]
  · intro k v hv
    obtain ⟨L, hL_def⟩ : ∃ L : Space m →L[ℝ] Space m, L = D⁻¹ • ContinuousLinearMap.id ℝ (Space m) := ⟨_, rfl⟩
    have heq : jacSmooth (m := m) D = jacPhiSmooth m ∘ L := by funext w; rw [hL_def]; rfl
    rw [heq, L.iteratedFDeriv_comp_right hphi_cd v (WithTop.coe_le_coe.mpr le_top)]
    have hL1 : ‖L‖ ≤ 1 := by
      rw [hL_def]
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
      change ‖D⁻¹ • x‖ ≤ 1 * ‖x‖
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hDpos), one_mul]
      exact mul_le_of_le_one_left (norm_nonneg x) (inv_le_one_of_one_le₀ (by linarith))
    have hLv : ‖L v‖ ≤ 1 / 4 := by
      rw [hL_def]; change ‖D⁻¹ • v‖ ≤ 1 / 4
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hDpos), inv_mul_eq_div, div_le_iff₀ hDpos]; linarith
    have hprod : ∏ _i : Fin k, ‖L‖ ≤ 1 := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact pow_le_one₀ (norm_nonneg _) hL1
    calc ‖(iteratedFDeriv ℝ k (jacPhiSmooth m) (L v)).compContinuousLinearMap (fun _ => L)‖
        ≤ ‖iteratedFDeriv ℝ k (jacPhiSmooth m) (L v)‖ * ∏ _i : Fin k, ‖L‖ :=
          ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
      _ ≤ C_jac k * 1 := mul_le_mul (hCjac k (L v) hLv) hprod (by positivity) (le_trans zero_le_one (hCjac1 k))
      _ = C_jac k := mul_one _

/-! ### 3. Term 4 Main Lemma: Non-Dense `L^2` Orthogonality via Plancherel + `osc_integral_bound_hd` + `non_dense_dyadic_sum` -/

set_option maxHeartbeats 600000 in
/-- **Step 3 Term 4 (Non-Dense Wavepacket `L^2` Bound)**:
For a fixed `X`-cube `Q`, cap `θ ∈ Θ_D`, and family of pre-convolution wavepackets `f̃_I(v, s')`
(`I ∈ S_nd`) supported in `‖v‖ ≤ 2`, `|s'| ≤ 2` with `v`-derivatives `≤ C_f * α_I` up to order `m + 1`:
`∫⁻ v in {‖v‖ < 3}, (1 / √(1 - ‖v‖^2/D^2)) * ∫⁻ t, ‖∑_{I ∈ S_nd} U_I(v, t)‖^2`
`≤ C_nd * C_f^2 * A * H₀ * ∑_{I ∈ S_nd} α_I`! -/
private lemma step3_non_dense_l2_hd {m : ℕ} (hm : 3 ≤ m) {ι : Type*} [DecidableEq ι]
    (φ_base : SchwartzMap ℝ ℂ) (c_in C_out : ℝ) (hcin : 0 < c_in) (hcc : c_in < C_out)
    (hφ_supp : ∀ ρ : ℝ, fourier1_32 (fun t => φ_base t) ρ ≠ 0 → c_in ≤ |ρ| ∧ |ρ| ≤ C_out)
    -- External verified building blocks:
    (hplanch : ∀ (f g : ℝ → ℂ) (τ₁ τ₂ : ℝ),
      Continuous f → HasCompactSupport f → Continuous g → HasCompactSupport g →
      ∫ t : ℝ, (∫ s : ℝ, φ_base (t - τ₁ - s) * f s) * star (∫ s : ℝ, φ_base (t - τ₂ - s) * g s) =
        ∫ ρ : ℝ, (((‖fourier1_32 (fun t => φ_base t) ρ‖ ^ 2 : ℝ) : ℂ)) *
          fourier1_32 f ρ * star (fourier1_32 g ρ) * ePhase (ρ * (τ₂ - τ₁)))
    (hosc : ∃ C_osc : ℝ, 1 ≤ C_osc ∧
      ∀ (D : ℝ), 100 ≤ D →
        ∀ (b' a' : ℝ) (z' : Space m) (F : Space m → ℝ → ℂ) (A_F : ℝ),
          0 ≤ A_F →
          Continuous (fun p : Space m × ℝ => F p.1 p.2) →
          (∀ ρ, ContDiff ℝ (∞ : WithTop ℕ∞) (fun v => F v ρ)) →
          (∀ v, ContDiff ℝ (∞ : WithTop ℕ∞) (fun ρ => F v ρ)) →
          (∀ v ρ, F v ρ ≠ 0 → ‖v‖ ≤ 5 / 2 ∧ c_in ≤ |ρ| ∧ |ρ| ≤ C_out) →
          (∀ k ≤ m + 1, ∀ v ρ, ‖iteratedFDeriv ℝ k (fun w => F w ρ) v‖ ≤ A_F) →
          (∀ k ≤ m + 1, ∀ v ρ, ‖iteratedDeriv k (fun r => F v r) ρ‖ ≤ A_F) →
          ‖∫ ρ : ℝ, ∫ v : Space m,
              F v ρ * ePhase (ρ * (b' + inner ℝ z' v - a' * kappaD32 D v))‖ ≤
            C_osc * A_F * (1 + Real.sqrt (b' ^ 2 + ‖z'‖ ^ 2 + a' ^ 2)) ^ (-((m : ℝ) / 2)))
    (hpi_cap : ∀ (D : ℝ), 100 ≤ D → ∀ (U : Space (m + 1) ≃ₗᵢ[ℝ] Space (m + 1)) (θ : Space (m + 1)),
      U (EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ)) = θ →
      ∀ (P : Param (m + 1)) (v : Space m),
        piProj (capOmegaU32 D U v) P =
          piProj θ P + inner ℝ ((1 / D) • tangentProjU32 U P.1) v -
            ((1 / D ^ 2) * inner ℝ P.1 θ) * kappaD32 D v)
    (hosc_norm : ∀ (D : ℝ), 100 ≤ D → ∀ (U : Space (m + 1) ≃ₗᵢ[ℝ] Space (m + 1)) (θ : Space (m + 1)),
      θ ∈ unitSphere (m + 1) → U (EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ)) = θ →
      ∀ ΔP : Param (m + 1),
        Real.sqrt (piProj θ ΔP ^ 2 + ‖(1 / D) • tangentProjU32 U ΔP.1‖ ^ 2 +
            ((1 / D ^ 2) * inner ℝ ΔP.1 θ) ^ 2) = euclidNorm32 (chartL32 D θ ΔP))
    (hnd_sum : ∀ (all : Finset ι) (x : ι → Param (m + 1)) (α : ι → ℝ) (x₀ : Param (m + 1)) (A H₀ T_rad : ℝ),
      0 < A → 1 ≤ H₀ → H₀ ≤ T_rad → (∀ k ∈ all, 0 ≤ α k) →
      (∀ H : ℝ, H₀ ≤ H → H ≤ T_rad → ∑ k ∈ all.filter (fun k => euclidNorm32 (x k - x₀) < H), α k ≤ A * H) →
      ∑ k ∈ all.filter (fun k => euclidNorm32 (x k - x₀) < T_rad),
        α k * (1 + euclidNorm32 (x k - x₀)) ^ (-((m : ℝ) / 2)) ≤
      (1 + 4 / (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))) * A * H₀) :
    ∃ C_nd : ℝ, 1 ≤ C_nd ∧
      ∀ (D A H₀ T_rad C_f : ℝ), 100 ≤ D → 0 < A → 1 ≤ H₀ → H₀ ≤ T_rad → 0 ≤ C_f →
        ∀ (U : Space (m + 1) ≃ₗᵢ[ℝ] Space (m + 1)) (θ : Space (m + 1)),
          θ ∈ unitSphere (m + 1) → U (EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ)) = θ →
          ∀ (all S_nd : Finset ι) (P_idx : ι → Param (m + 1)) (α : ι → ℝ)
            (ftilde : ι → Space m → ℝ → ℂ),
            S_nd ⊆ all →
            (∀ k ∈ all, 0 ≤ α k) →
            (∀ I ∈ S_nd, ∀ I' ∈ S_nd, euclidNorm32 (chartL32 D θ (P_idx I') - chartL32 D θ (P_idx I)) < T_rad) →
            (∀ I ∈ S_nd, ∀ H : ℝ, H₀ ≤ H → H ≤ T_rad →
              ∑ k ∈ all.filter (fun k => euclidNorm32 (chartL32 D θ (P_idx k) - chartL32 D θ (P_idx I)) < H), α k ≤ A * H) →
            (∀ I ∈ S_nd, ContDiff ℝ (∞ : WithTop ℕ∞) (fun p : Space m × ℝ => ftilde I p.1 p.2)) →
            (∀ I ∈ S_nd, ∀ v s', 2 < ‖v‖ ∨ 2 < |s'| → ftilde I v s' = 0) →
            (∀ I ∈ S_nd, ∀ k ≤ m + 1, ∀ v s', ‖iteratedFDeriv ℝ k (fun w => ftilde I w s') v‖ ≤ C_f * α I) →
            ∫⁻ v in {w : Space m | ‖w‖ < 3},
              ENNReal.ofReal (1 / Real.sqrt (1 - ‖v‖ ^ 2 / D ^ 2)) *
                ∫⁻ t : ℝ, ENNReal.ofReal (‖∑ I ∈ S_nd,
                  ∫ s' : ℝ, φ_base (t - piProj (capOmegaU32 D U v) (P_idx I) - s') * ftilde I v s'‖ ^ 2) ≤
              ENNReal.ofReal (C_nd * C_f ^ 2 * A * H₀ * ∑ I ∈ S_nd, α I) := by
  obtain ⟨C_osc, hCosc1, hosc_bd⟩ := hosc
  obtain ⟨C_jac, hCjac1, hjac_bd⟩ := jacSmooth_bounds m
  let M : ℕ := m + 1
  -- Smoothness & derivative bounds for `ρ ↦ ‖𝓕 φ_base ρ‖^2 = (𝓕 φ_base ρ) * star (𝓕 φ_base ρ)`!
  let Fφ : SchwartzMap ℝ ℂ := 𝓕 φ_base
  have hFφ_eq : ∀ ρ, fourier1_32 (fun t => φ_base t) ρ = Fφ ρ := fun ρ => by
    dsimp only [Fφ, fourier1_32]
    rw [SchwartzMap.fourier_coe, Real.fourier_eq]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    dsimp only
    rw [Circle.smul_def, smul_eq_mul, Real.fourierChar_apply, mul_comm, RCLike.inner_apply, conj_trivial]
    unfold ePhase; congr 2; push_cast; ring
  let Fφ2 : ℝ → ℂ := fun ρ => (((‖fourier1_32 (fun t => φ_base t) ρ‖ ^ 2 : ℝ) : ℂ))
  have hFφ2_eq : Fφ2 = fun ρ => Fφ ρ * star (Fφ ρ) := funext fun ρ => by
    dsimp only [Fφ2]; rw [hFφ_eq ρ, Complex.star_def, Complex.mul_conj']; norm_cast
  have hFφ2_cd : ContDiff ℝ (∞ : WithTop ℕ∞) Fφ2 := by
    rw [hFφ2_eq]; exact Fφ.smooth'.mul (Complex.conjCLE.contDiff.comp Fφ.smooth')
  have hFφ2_bd : ∃ C_φ2 : ℝ, 1 ≤ C_φ2 ∧ ∀ k ≤ M, ∀ ρ : ℝ, ‖iteratedDeriv k Fφ2 ρ‖ ≤ C_φ2 := by
    have h1 : ∀ k : ℕ, ∃ B : ℝ, 1 ≤ B ∧ ∀ ρ : ℝ, ‖iteratedDeriv k Fφ2 ρ‖ ≤ B := by
      intro k
      obtain ⟨B, hB⟩ := (isCompact_Icc (a := -C_out) (b := C_out)).exists_bound_of_continuousOn
        (hFφ2_cd.continuous_iteratedDeriv k (WithTop.coe_le_coe.mpr le_top)).norm.continuousOn
      refine ⟨max 1 B, le_max_left _ _, fun ρ => ?_⟩
      by_cases hρ : |ρ| ≤ C_out
      · have h := hB ρ (abs_le.mp hρ)
        rw [Real.norm_of_nonneg (norm_nonneg _)] at h; exact h.trans (le_max_right _ _)
      · push Not at hρ
        have h0 : Fφ2 =ᶠ[nhds ρ] 0 := by
          filter_upwards [IsOpen.mem_nhds (isOpen_lt continuous_const continuous_abs) hρ] with r hr
          dsimp only [Fφ2]
          have hf0 : fourier1_32 (fun t => φ_base t) r = 0 := by
            by_contra hne; have := (hφ_supp r hne).2; linarith [show C_out < |r| from hr]
          simp [hf0]
        rw [(h0.iteratedDeriv k).eq_of_nhds, iteratedDeriv_const_zero, norm_zero]
        exact le_trans zero_le_one (le_max_left _ _)
    choose B_k hBk1 hBk using h1
    refine ⟨∑ k ∈ Finset.range (M + 1), B_k k,
      (hBk1 0).trans (Finset.single_le_sum (fun j _ => le_trans zero_le_one (hBk1 j)) (Finset.mem_range.mpr (by omega))),
      fun k hk ρ => (hBk k ρ).trans (Finset.single_le_sum (fun j _ => le_trans zero_le_one (hBk1 j))
        (Finset.mem_range.mpr (by omega)))⟩
  obtain ⟨C_φ2, hCφ2_1, hCφ2⟩ := hFφ2_bd
  let B_jac : ℝ := ∑ k ∈ Finset.range (M + 1), C_jac k
  have hBjac1 : 1 ≤ B_jac :=
    (hCjac1 0).trans (Finset.single_le_sum (fun j _ => le_trans zero_le_one (hCjac1 j)) (Finset.mem_range.mpr (by omega)))
  let C_F : ℝ := (2 : ℝ) ^ M * (2 : ℝ) ^ M * B_jac * C_φ2 * (4 * (4 * Real.pi) ^ M) ^ 2
  have hCF1 : 1 ≤ C_F := by
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ M := one_le_pow₀ (by norm_num)
    have h4pi : (1 : ℝ) ≤ 4 * Real.pi := by linarith [Real.two_le_pi]
    have h4 : (1 : ℝ) ≤ (4 * (4 * Real.pi) ^ M) ^ 2 := one_le_pow₀ (by have := one_le_pow₀ h4pi (n := M); linarith)
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h2 h2) hBjac1) hCφ2_1) h4
  let C_dyad : ℝ := 1 + 4 / (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))
  have hCdyad1 : 1 ≤ C_dyad := by
    have hlt : (2 : ℝ) ^ (-(1 / 2 : ℝ)) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
    dsimp only [C_dyad]; linarith [div_pos (show (0 : ℝ) < 4 by norm_num) (show (0 : ℝ) < 1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)) by linarith)]
  let C_nd : ℝ := C_osc * C_F * C_dyad
  refine ⟨C_nd, one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hCosc1 hCF1) hCdyad1, ?_⟩
  intro D A H₀ T_rad C_f hD hA hH0 hH0T hCf U θ hθ hU all S_nd P_idx α ftilde hS_sub hα_nn hdist_T hnd_hyp hft_cd hft_supp hft_der
  have hDpos : 0 < D := by linarith
  obtain ⟨hjac_cd, hjac_eq, hjac_der⟩ := hjac_bd D hD
  -- Helper: `U_I v t := ∫ s', φ_base (t - piProj (capOmegaU32 D U v) (P_idx I) - s') * ftilde I v s'`
  let UI : ι → Space m → ℝ → ℂ := fun I v t =>
    ∫ s' : ℝ, φ_base (t - piProj (capOmegaU32 D U v) (P_idx I) - s') * ftilde I v s'
  -- Step 1: Pairwise inner product bound for EVERY `I, I' ∈ S_nd` via Plancherel + `osc_integral_bound_hd`!
  have hpair_bd : ∀ I ∈ S_nd, ∀ I' ∈ S_nd,
      ‖∫ v : Space m, ((jacSmooth D v : ℝ) : ℂ) * ∫ t : ℝ, UI I v t * star (UI I' v t)‖ ≤
        C_osc * C_F * C_f ^ 2 * α I * α I' *
          (1 + euclidNorm32 (chartL32 D θ (P_idx I') - chartL32 D θ (P_idx I))) ^ (-((m : ℝ) / 2)) := by
    intro I hI I' hI'
    -- Define `F(v, ρ) := (jacSmooth D v : ℂ) * Fφ2 ρ * fourier1 (ftilde I v) ρ * star (fourier1 (ftilde I' v) ρ)`!
    let hatF : ι → Space m → ℝ → ℂ := fun K v ρ => fourier1_32 (fun s' => ftilde K v s') ρ
    let F : Space m → ℝ → ℂ := fun v ρ =>
      ((jacSmooth D v : ℝ) : ℂ) * Fφ2 ρ * hatF I v ρ * star (hatF I' v ρ)
    -- Step 1a: Rewrite inner `t`-integral via `hplanch`!
    have hinner_eq : ∀ v : Space m,
        ((jacSmooth D v : ℝ) : ℂ) * ∫ t : ℝ, UI I v t * star (UI I' v t) =
        ∫ ρ : ℝ, F v ρ * ePhase (ρ * (piProj (capOmegaU32 D U v) (P_idx I') -
            piProj (capOmegaU32 D U v) (P_idx I))) := by
      intro v
      have hcs_K : ∀ K ∈ S_nd, HasCompactSupport (fun s' => ftilde K v s') := fun K hK =>
        HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (-2 : ℝ)) (b := 2)) fun s' hs' => by
          by_contra hnot; rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnot
          have : 2 < |s'| := by rcases hnot with h | h <;> [rw [abs_of_neg (by linarith)]; rw [abs_of_pos (by linarith)]] <;> linarith
          exact hs' (hft_supp K hK v s' (Or.inr this))
      have hcont_K : ∀ K ∈ S_nd, Continuous (fun s' => ftilde K v s') := fun K hK =>
        (hft_cd K hK).continuous.comp (continuous_const.prodMk continuous_id)
      rw [hplanch (fun s' => ftilde I v s') (fun s' => ftilde I' v s')
        (piProj (capOmegaU32 D U v) (P_idx I)) (piProj (capOmegaU32 D U v) (P_idx I'))
        (hcont_K I hI) (hcs_K I hI) (hcont_K I' hI') (hcs_K I' hI'), ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun ρ => ?_)
      dsimp only [F, Fφ2, hatF]; ring
    -- Step 1b: Rewrite phase via `hpi_cap` and swap `∫ v` and `∫ ρ`!
    have hphase_eq : ∀ v : Space m,
        piProj (capOmegaU32 D U v) (P_idx I') - piProj (capOmegaU32 D U v) (P_idx I) =
          piProj θ (P_idx I' - P_idx I) + inner ℝ ((1 / D) • tangentProjU32 U (P_idx I' - P_idx I).1) v -
            ((1 / D ^ 2) * inner ℝ (P_idx I' - P_idx I).1 θ) * kappaD32 D v := by
      intro v
      have hsub : piProj (capOmegaU32 D U v) (P_idx I') - piProj (capOmegaU32 D U v) (P_idx I) =
          piProj (capOmegaU32 D U v) (P_idx I' - P_idx I) := by
        unfold piProj; rw [show (P_idx I' - P_idx I).1 = (P_idx I').1 - (P_idx I).1 from rfl,
          show (P_idx I' - P_idx I).2 = (P_idx I').2 - (P_idx I).2 from rfl, inner_sub_left]; ring
      rw [hsub, hpi_cap D hD U θ hU (P_idx I' - P_idx I) v]
    -- Check all hypotheses of `hosc_bd` for `F` with `A_F := C_F * C_f ^ 2 * α I * α I'`!
    have hαI_nn : 0 ≤ α I := hα_nn I (hS_sub hI)
    have hαI'_nn : 0 ≤ α I' := hα_nn I' (hS_sub hI')
    have hhat_supp : ∀ K ∈ S_nd, ∀ v ρ, 2 < ‖v‖ → hatF K v ρ = 0 := fun K hK v ρ hv => by
      dsimp only [hatF, fourier1_32]
      have h0 : (fun s' => ftilde K v s' * ePhase (-(s' * ρ))) = fun _ => (0 : ℂ) := funext fun s' => by
        rw [hft_supp K hK v s' (Or.inl hv), zero_mul]
      rw [h0, integral_zero]
    have hF_supp : ∀ v ρ, F v ρ ≠ 0 → ‖v‖ ≤ 5 / 2 ∧ c_in ≤ |ρ| ∧ |ρ| ≤ C_out := by
      intro v ρ hne
      have h1 : hatF I v ρ ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hne)
      have h2 : Fφ2 ρ ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hne))
      have hv2 : ‖v‖ ≤ 2 := by by_contra hgt; push Not at hgt; exact h1 (hhat_supp I hI v ρ hgt)
      have hφ_ne : fourier1_32 (fun t => φ_base t) ρ ≠ 0 := fun h0 => h2 (by simp [Fφ2, h0])
      exact ⟨by linarith, (hφ_supp ρ hφ_ne).1, (hφ_supp ρ hφ_ne).2⟩
    have hhat_v_cd : ∀ K ∈ S_nd, ∀ ρ : ℝ, ContDiff ℝ (∞ : WithTop ℕ∞) (fun v => hatF K v ρ) ∧
        ∀ k ≤ M, ∀ v : Space m, ‖iteratedFDeriv ℝ k (fun w => hatF K w ρ) v‖ ≤ 4 * C_f * α K := by
      intro K hK ρ
      have hαK_nn : 0 ≤ α K := hα_nn K (hS_sub hK)
      let GK : Space m → ℝ → ℂ := fun v s' => ftilde K v s' * ePhase (-(s' * ρ))
      have hGK_cd : ContDiff ℝ (∞ : WithTop ℕ∞) (fun p : Space m × ℝ => GK p.1 p.2) := by
        have he_cd : ContDiff ℝ (∞ : WithTop ℕ∞) (fun p : Space m × ℝ => ePhase (-(p.2 * ρ))) := by
          unfold ePhase
          exact Complex.contDiff_exp.comp (contDiff_const.mul (Complex.ofRealLI.contDiff.comp
            (contDiff_snd.mul contDiff_const).neg))
        exact (hft_cd K hK).mul he_cd
      have hGK_supp : ∀ v s', 2 < |s'| → GK v s' = 0 := fun v s' hs => by
        dsimp only [GK]; rw [hft_supp K hK v s' (Or.inr hs), zero_mul]
      obtain ⟨hcd_v, hiter_v⟩ := iteratedFDeriv_integral_compact_1d GK hGK_cd hGK_supp
      refine ⟨hcd_v, fun k hk v => ?_⟩
      change ‖iteratedFDeriv ℝ k (fun w => ∫ s' : ℝ, GK w s') v‖ ≤ 4 * C_f * α K
      rw [hiter_v k v]
      let B : ℝ → ℝ := (Set.Icc (-2 : ℝ) 2).indicator (fun _ => C_f * α K)
      have hB_int : Integrable B volume :=
        (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const (by simp))
      refine (MeasureTheory.norm_integral_le_of_norm_le hB_int (Eventually.of_forall fun s' => ?_)).trans (le_of_eq ?_)
      · dsimp only [B]; rw [Set.indicator_apply]
        by_cases hs : s' ∈ Set.Icc (-2 : ℝ) 2
        · rw [ite_eq_left_iff.mpr fun h => absurd hs h]
          have hsmul : (fun w => GK w s') = fun w => ePhase (-(s' * ρ)) • ftilde K w s' := by
            funext w; dsimp only [GK]; rw [smul_eq_mul, mul_comm]
          have hf_cd : ContDiff ℝ (∞ : WithTop ℕ∞) (fun w => ftilde K w s') :=
            (hft_cd K hK).comp (contDiff_id.prodMk contDiff_const)
          rw [hsmul, iteratedFDeriv_const_smul_apply' (hf_cd.contDiffAt.of_le
            (WithTop.coe_le_coe.mpr le_top)), norm_smul, norm_ePhase32, one_mul]
          exact hft_der K hK k hk v s'
        · have hgt : 2 < |s'| := by
            rw [Set.mem_Icc, not_and_or, not_le, not_le] at hs
            rcases hs with h | h <;> [rw [abs_of_neg (by linarith)]; rw [abs_of_pos (by linarith)]] <;> linarith
          have h0 : (fun w => GK w s') = fun _ => (0 : ℂ) := funext fun w => hGK_supp w s' hgt
          rw [h0]
          have hz : iteratedFDeriv ℝ k (fun _ : Space m => (0 : ℂ)) v = 0 := by
            cases k with
            | zero => ext _; simp
            | succ k' => rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k'), Pi.zero_apply]
          rw [hz, norm_zero]; split_ifs <;> positivity
      · dsimp only [B]
        rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, Measure.real,
          Real.volume_Icc, ENNReal.toReal_ofReal (by norm_num)]; ring
    have hhat_ρ_cd : ∀ K ∈ S_nd, ∀ v : Space m, ContDiff ℝ (∞ : WithTop ℕ∞) (fun ρ => hatF K v ρ) ∧
        ∀ k ≤ M, ∀ ρ : ℝ, ‖iteratedDeriv k (fun r => hatF K v r) ρ‖ ≤ 4 * (4 * Real.pi) ^ M * C_f * α K := by
      intro K hK v
      have hαK_nn : 0 ≤ α K := hα_nn K (hS_sub hK)
      obtain ⟨hcd_ρ, hbd_ρ⟩ := fourier1_compact_deriv_bound (fun s' => ftilde K v s')
        ((hft_cd K hK).continuous.comp (continuous_const.prodMk continuous_id))
        (fun s' hs => hft_supp K hK v s' (Or.inr hs)) (C_f * α K) (mul_nonneg hCf hαK_nn)
        (fun s' => by simpa [norm_iteratedFDeriv_zero] using hft_der K hK 0 (Nat.zero_le M) v s')
      refine ⟨hcd_ρ, fun k hk ρ => (hbd_ρ k ρ).trans ?_⟩
      have h4pi1 : 1 ≤ 4 * Real.pi := by linarith [Real.two_le_pi]
      have hpow : (4 * Real.pi) ^ k ≤ (4 * Real.pi) ^ M := pow_le_pow_right₀ h4pi1 hk
      calc 4 * (4 * Real.pi) ^ k * (C_f * α K)
          ≤ 4 * (4 * Real.pi) ^ M * (C_f * α K) := by gcongr
        _ = 4 * (4 * Real.pi) ^ M * C_f * α K := by ring
    -- Joint continuity of `F` on `Space m × ℝ` (via `continuous_integral_of_dominated` on `Icc (-2) 2`)
    have hhat_joint_cont : ∀ K ∈ S_nd, Continuous (fun p : Space m × ℝ => hatF K p.1 p.2) := by
      intro K hK
      have hαK_nn : 0 ≤ α K := hα_nn K (hS_sub hK)
      let B : ℝ → ℝ := (Set.Icc (-2 : ℝ) 2).indicator (fun _ => C_f * α K)
      have hB_int : Integrable B volume :=
        (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const (by simp))
      refine continuous_of_dominated (F := fun (p : Space m × ℝ) (s' : ℝ) => ftilde K p.1 s' * ePhase (-(s' * p.2)))
        (bound := B) ?_ ?_ hB_int ?_
      · intro p
        exact (((hft_cd K hK).continuous.comp (continuous_const.prodMk continuous_id)).mul
          (continuous_ePhase32.comp (continuous_id.mul continuous_const).neg)).aestronglyMeasurable
      · intro p; refine Eventually.of_forall fun s' => ?_
        dsimp only [B]; rw [Set.indicator_apply]
        by_cases hs : s' ∈ Set.Icc (-2 : ℝ) 2
        · rw [ite_eq_left_iff.mpr fun h => absurd hs h, norm_mul, norm_ePhase32, mul_one]
          simpa [norm_iteratedFDeriv_zero] using hft_der K hK 0 (Nat.zero_le M) p.1 s'
        · have hgt : 2 < |s'| := by
            rw [Set.mem_Icc, not_and_or, not_le, not_le] at hs
            rcases hs with h | h <;> [rw [abs_of_neg (by linarith)]; rw [abs_of_pos (by linarith)]] <;> linarith
          rw [hft_supp K hK p.1 s' (Or.inr hgt), zero_mul, norm_zero]; split_ifs <;> positivity
      · refine Eventually.of_forall fun s' => ?_
        exact ((hft_cd K hK).continuous.comp (continuous_fst.prodMk continuous_const)).mul
          (continuous_ePhase32.comp (continuous_const.mul continuous_snd).neg)
    have hF_joint_cont : Continuous (fun p : Space m × ℝ => F p.1 p.2) :=
      (((Complex.continuous_ofReal.comp (hjac_cd.continuous.comp continuous_fst)).mul
        (hFφ2_cd.continuous.comp continuous_snd)).mul (hhat_joint_cont I hI)).mul
        (Complex.conjCLE.continuous.comp (hhat_joint_cont I' hI'))
    have hF_v_cd : ∀ ρ : ℝ, ContDiff ℝ (∞ : WithTop ℕ∞) (fun v => F v ρ) := fun ρ =>
      (((Complex.ofRealLI.contDiff.comp hjac_cd).mul contDiff_const).mul (hhat_v_cd I hI ρ).1).mul
        (Complex.conjCLE.contDiff.comp (hhat_v_cd I' hI' ρ).1)
    have hF_ρ_cd : ∀ v : Space m, ContDiff ℝ (∞ : WithTop ℕ∞) (fun ρ => F v ρ) := fun v =>
      ((contDiff_const.mul hFφ2_cd).mul (hhat_ρ_cd I hI v).1).mul
        (Complex.conjCLE.contDiff.comp (hhat_ρ_cd I' hI' v).1)
    -- Derivative bounds for `F` in `v` and in `ρ`, both `≤ C_F * C_f^2 * α I * α I'`!
    have hF_v_der : ∀ k ≤ M, ∀ v ρ, ‖iteratedFDeriv ℝ k (fun w => F w ρ) v‖ ≤ C_F * C_f ^ 2 * α I * α I' := by
      intro k hk v ρ
      by_cases hv3 : ‖v‖ ≤ 3
      · have h1 : ContDiff ℝ (∞ : WithTop ℕ∞) (fun w => ((jacSmooth D w : ℝ) : ℂ) * Fφ2 ρ) :=
          (Complex.ofRealLI.contDiff.comp hjac_cd).mul contDiff_const
        have h2 : ContDiff ℝ (∞ : WithTop ℕ∞) (fun w => hatF I w ρ) := (hhat_v_cd I hI ρ).1
        have h3 : ContDiff ℝ (∞ : WithTop ℕ∞) (fun w => star (hatF I' w ρ)) :=
          Complex.conjCLE.contDiff.comp (hhat_v_cd I' hI' ρ).1
        have hb1 : ∀ l ≤ M, ‖iteratedFDeriv ℝ l (fun w => ((jacSmooth D w : ℝ) : ℂ) * Fφ2 ρ) v‖ ≤ B_jac * C_φ2 := by
          intro l hl
          have hrew : (fun w : Space m => ((jacSmooth D w : ℝ) : ℂ) * Fφ2 ρ) =
              fun w : Space m => Fφ2 ρ • (Complex.ofRealLI (jacSmooth D w)) := by
            funext w; rw [smul_eq_mul, mul_comm]; rfl
          have hof_cd : ContDiff ℝ (∞ : WithTop ℕ∞) (fun w : Space m => Complex.ofRealLI (jacSmooth D w)) :=
            Complex.ofRealLI.contDiff.comp hjac_cd
          rw [hrew, iteratedFDeriv_const_smul_apply' (hof_cd.contDiffAt.of_le
            (WithTop.coe_le_coe.mpr le_top)), norm_smul,
            show (fun w : Space m => Complex.ofRealLI (jacSmooth D w)) = Complex.ofRealLI ∘ jacSmooth D from rfl,
            Complex.ofRealLI.norm_iteratedFDeriv_comp_left (hjac_cd.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)) le_rfl]
          have hφ0 : ‖Fφ2 ρ‖ ≤ C_φ2 := by simpa [iteratedDeriv_zero] using hCφ2 0 (Nat.zero_le M) ρ
          have hj : ‖iteratedFDeriv ℝ l (jacSmooth (m := m) D) v‖ ≤ B_jac :=
            (hjac_der l v hv3).trans (Finset.single_le_sum (fun j _ => le_trans zero_le_one (hCjac1 j))
              (Finset.mem_range.mpr (by omega)))
          rw [mul_comm B_jac]; exact mul_le_mul hφ0 hj (norm_nonneg _) (by linarith)
        have hb2 : ∀ l ≤ M, ‖iteratedFDeriv ℝ l (fun w => hatF I w ρ) v‖ ≤ 4 * C_f * α I :=
          fun l hl => (hhat_v_cd I hI ρ).2 l hl v
        have hb3 : ∀ l ≤ M, ‖iteratedFDeriv ℝ l (fun w => star (hatF I' w ρ)) v‖ ≤ 4 * C_f * α I' := by
          intro l hl
          change ‖iteratedFDeriv ℝ l (Complex.conjLIE.toLinearIsometry ∘ fun w => hatF I' w ρ) v‖ ≤ _
          rw [Complex.conjLIE.toLinearIsometry.norm_iteratedFDeriv_comp_left
            ((hhat_v_cd I' hI' ρ).1.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)) le_rfl]
          exact (hhat_v_cd I' hI' ρ).2 l hl v
        have hb12 : ∀ l ≤ M, ‖iteratedFDeriv ℝ l (fun w => ((jacSmooth D w : ℝ) : ℂ) * Fφ2 ρ * hatF I w ρ) v‖ ≤
            (2 : ℝ) ^ M * B_jac * C_φ2 * (4 * C_f * α I) := by
          intro l hl
          refine (norm_iteratedFDeriv_mul_le h1 h2 v (WithTop.coe_le_coe.mpr (le_top : ((l : ℕ) : ℕ∞) ≤ ⊤))).trans ?_
          have hch : ∑ q ∈ Finset.range (l + 1), (l.choose q : ℝ) ≤ (2 : ℝ) ^ M := by
            have : ∑ q ∈ Finset.range (l + 1), (l.choose q : ℝ) = (2 : ℝ) ^ l := by exact_mod_cast Nat.sum_range_choose l
            rw [this]; exact pow_le_pow_right₀ (by norm_num) hl
          calc ∑ i ∈ Finset.range (l + 1), (l.choose i : ℝ) *
                ‖iteratedFDeriv ℝ i (fun w => ((jacSmooth D w : ℝ) : ℂ) * Fφ2 ρ) v‖ *
                ‖iteratedFDeriv ℝ (l - i) (fun w => hatF I w ρ) v‖
              ≤ ∑ i ∈ Finset.range (l + 1), (l.choose i : ℝ) * (B_jac * C_φ2 * (4 * C_f * α I)) := by
                refine Finset.sum_le_sum fun q hq => ?_
                have hql : q ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
                rw [mul_assoc]
                exact mul_le_mul_of_nonneg_left (mul_le_mul (hb1 q (by omega)) (hb2 (l - q) (by omega))
                  (norm_nonneg _) (mul_nonneg (by linarith) (by linarith))) (Nat.cast_nonneg _)
            _ = (∑ q ∈ Finset.range (l + 1), (l.choose q : ℝ)) * (B_jac * C_φ2 * (4 * C_f * α I)) := by
                rw [← Finset.sum_mul]
            _ ≤ (2 : ℝ) ^ M * (B_jac * C_φ2 * (4 * C_f * α I)) :=
                mul_le_mul_of_nonneg_right hch (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity))
            _ = _ := by ring
        refine (norm_iteratedFDeriv_mul_le (h1.mul h2) h3 v (WithTop.coe_le_coe.mpr (le_top : ((k : ℕ) : ℕ∞) ≤ ⊤))).trans ?_
        have hch : ∑ q ∈ Finset.range (k + 1), (k.choose q : ℝ) ≤ (2 : ℝ) ^ M := by
          have : ∑ q ∈ Finset.range (k + 1), (k.choose q : ℝ) = (2 : ℝ) ^ k := by exact_mod_cast Nat.sum_range_choose k
          rw [this]; exact pow_le_pow_right₀ (by norm_num) hk
        have h4pi : (1 : ℝ) ≤ (4 * Real.pi) ^ M := one_le_pow₀ (by linarith [Real.two_le_pi])
        have h4pi2 : (1 : ℝ) ≤ ((4 * Real.pi) ^ M) ^ 2 := one_le_pow₀ h4pi
        have hnn12 : 0 ≤ (2 : ℝ) ^ M * B_jac * C_φ2 * (4 * C_f * α I) :=
          mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (by linarith)) (by linarith)) (by positivity)
        calc ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) *
              ‖iteratedFDeriv ℝ i (fun w => ((jacSmooth D w : ℝ) : ℂ) * Fφ2 ρ * hatF I w ρ) v‖ *
              ‖iteratedFDeriv ℝ (k - i) (fun w => star (hatF I' w ρ)) v‖
            ≤ ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) *
                ((2 : ℝ) ^ M * B_jac * C_φ2 * (4 * C_f * α I) * (4 * C_f * α I')) := by
              refine Finset.sum_le_sum fun q hq => ?_
              have hqk : q ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
              rw [mul_assoc]
              exact mul_le_mul_of_nonneg_left (mul_le_mul (hb12 q (by omega)) (hb3 (k - q) (by omega))
                (norm_nonneg _) hnn12) (Nat.cast_nonneg _)
          _ = (∑ q ∈ Finset.range (k + 1), (k.choose q : ℝ)) *
                ((2 : ℝ) ^ M * B_jac * C_φ2 * (4 * C_f * α I) * (4 * C_f * α I')) := by
              rw [← Finset.sum_mul]
          _ ≤ (2 : ℝ) ^ M * ((2 : ℝ) ^ M * B_jac * C_φ2 * (4 * C_f * α I) * (4 * C_f * α I')) :=
              mul_le_mul_of_nonneg_right hch (mul_nonneg hnn12 (by positivity))
          _ = ((2 : ℝ) ^ M * (2 : ℝ) ^ M * B_jac * C_φ2 * 16 * C_f ^ 2 * α I * α I') * 1 := by ring
          _ ≤ ((2 : ℝ) ^ M * (2 : ℝ) ^ M * B_jac * C_φ2 * 16 * C_f ^ 2 * α I * α I') * ((4 * Real.pi) ^ M) ^ 2 :=
              mul_le_mul_of_nonneg_left h4pi2 (by
                have hB0 : 0 ≤ B_jac := by linarith
                have hC0 : 0 ≤ C_φ2 := by linarith
                positivity)
          _ = C_F * C_f ^ 2 * α I * α I' := by dsimp only [C_F]; ring
      · push Not at hv3
        have h0 : (fun w => F w ρ) =ᶠ[nhds v] (fun _ => (0 : ℂ)) := by
          filter_upwards [IsOpen.mem_nhds (isOpen_lt (continuous_const (y := (5 / 2 : ℝ))) continuous_norm)
            (show (5 / 2 : ℝ) < ‖v‖ by linarith)] with w hw
          by_contra hne; have := (hF_supp w ρ hne).1; linarith [show (5 / 2 : ℝ) < ‖w‖ from hw]
        rw [(h0.iteratedFDeriv ℝ k).eq_of_nhds]
        have hz : iteratedFDeriv ℝ k (fun _ : Space m => (0 : ℂ)) v = 0 := by
          cases k with
          | zero => ext _; simp
          | succ k' => rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k'), Pi.zero_apply]
        rw [hz, norm_zero]
        exact mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) hαI_nn) hαI'_nn
    have hF_ρ_der : ∀ k ≤ M, ∀ v ρ, ‖iteratedDeriv k (fun r => F v r) ρ‖ ≤ C_F * C_f ^ 2 * α I * α I' := by
      intro k hk v ρ
      by_cases hv3 : ‖v‖ ≤ 3
      · rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
        have h1 : ContDiff ℝ (∞ : WithTop ℕ∞) (fun r => ((jacSmooth D v : ℝ) : ℂ) * Fφ2 r) :=
          contDiff_const.mul hFφ2_cd
        have h2 : ContDiff ℝ (∞ : WithTop ℕ∞) (fun r => hatF I v r) := (hhat_ρ_cd I hI v).1
        have h3 : ContDiff ℝ (∞ : WithTop ℕ∞) (fun r => star (hatF I' v r)) :=
          Complex.conjCLE.contDiff.comp (hhat_ρ_cd I' hI' v).1
        have hjac_v : |jacSmooth D v| ≤ B_jac := by
          have h0 := hjac_der 0 v hv3; rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h0
          exact h0.trans (Finset.single_le_sum (fun j _ => le_trans zero_le_one (hCjac1 j)) (Finset.mem_range.mpr (by omega)))
        have hb1 : ∀ l ≤ M, ‖iteratedFDeriv ℝ l (fun r => ((jacSmooth D v : ℝ) : ℂ) * Fφ2 r) ρ‖ ≤ B_jac * C_φ2 := by
          intro l hl
          rw [show (fun r => ((jacSmooth D v : ℝ) : ℂ) * Fφ2 r) = fun r => ((jacSmooth D v : ℝ) : ℂ) • Fφ2 r from rfl,
            iteratedFDeriv_const_smul_apply' (hFφ2_cd.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)),
            norm_smul, Complex.norm_real, Real.norm_eq_abs, norm_iteratedFDeriv_eq_norm_iteratedDeriv]
          exact mul_le_mul hjac_v (hCφ2 l hl ρ) (norm_nonneg _) (by linarith)
        have hb2 : ∀ l ≤ M, ‖iteratedFDeriv ℝ l (fun r => hatF I v r) ρ‖ ≤ 4 * (4 * Real.pi) ^ M * C_f * α I := by
          intro l hl; rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]; exact (hhat_ρ_cd I hI v).2 l hl ρ
        have hb3 : ∀ l ≤ M, ‖iteratedFDeriv ℝ l (fun r => star (hatF I' v r)) ρ‖ ≤ 4 * (4 * Real.pi) ^ M * C_f * α I' := by
          intro l hl
          change ‖iteratedFDeriv ℝ l (Complex.conjLIE.toLinearIsometry ∘ fun r => hatF I' v r) ρ‖ ≤ _
          rw [Complex.conjLIE.toLinearIsometry.norm_iteratedFDeriv_comp_left
            ((hhat_ρ_cd I' hI' v).1.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)) le_rfl,
            norm_iteratedFDeriv_eq_norm_iteratedDeriv]
          exact (hhat_ρ_cd I' hI' v).2 l hl ρ
        have hb12 : ∀ l ≤ M, ‖iteratedFDeriv ℝ l (fun r => ((jacSmooth D v : ℝ) : ℂ) * Fφ2 r * hatF I v r) ρ‖ ≤
            (2 : ℝ) ^ M * B_jac * C_φ2 * (4 * (4 * Real.pi) ^ M * C_f * α I) := by
          intro l hl
          refine (norm_iteratedFDeriv_mul_le h1 h2 ρ (WithTop.coe_le_coe.mpr (le_top : ((l : ℕ) : ℕ∞) ≤ ⊤))).trans ?_
          have hch : ∑ q ∈ Finset.range (l + 1), (l.choose q : ℝ) ≤ (2 : ℝ) ^ M := by
            have : ∑ q ∈ Finset.range (l + 1), (l.choose q : ℝ) = (2 : ℝ) ^ l := by exact_mod_cast Nat.sum_range_choose l
            rw [this]; exact pow_le_pow_right₀ (by norm_num) hl
          calc ∑ i ∈ Finset.range (l + 1), (l.choose i : ℝ) *
                ‖iteratedFDeriv ℝ i (fun r => ((jacSmooth D v : ℝ) : ℂ) * Fφ2 r) ρ‖ *
                ‖iteratedFDeriv ℝ (l - i) (fun r => hatF I v r) ρ‖
              ≤ ∑ i ∈ Finset.range (l + 1), (l.choose i : ℝ) * (B_jac * C_φ2 * (4 * (4 * Real.pi) ^ M * C_f * α I)) := by
                refine Finset.sum_le_sum fun q hq => ?_
                have hql : q ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
                rw [mul_assoc]
                exact mul_le_mul_of_nonneg_left (mul_le_mul (hb1 q (by omega)) (hb2 (l - q) (by omega))
                  (norm_nonneg _) (mul_nonneg (by linarith) (by linarith))) (Nat.cast_nonneg _)
            _ = (∑ q ∈ Finset.range (l + 1), (l.choose q : ℝ)) * (B_jac * C_φ2 * (4 * (4 * Real.pi) ^ M * C_f * α I)) := by
                rw [← Finset.sum_mul]
            _ ≤ (2 : ℝ) ^ M * (B_jac * C_φ2 * (4 * (4 * Real.pi) ^ M * C_f * α I)) :=
                mul_le_mul_of_nonneg_right hch (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity))
            _ = _ := by ring
        refine (norm_iteratedFDeriv_mul_le (h1.mul h2) h3 ρ (WithTop.coe_le_coe.mpr (le_top : ((k : ℕ) : ℕ∞) ≤ ⊤))).trans ?_
        have hch : ∑ q ∈ Finset.range (k + 1), (k.choose q : ℝ) ≤ (2 : ℝ) ^ M := by
          have : ∑ q ∈ Finset.range (k + 1), (k.choose q : ℝ) = (2 : ℝ) ^ k := by exact_mod_cast Nat.sum_range_choose k
          rw [this]; exact pow_le_pow_right₀ (by norm_num) hk
        have hnn12 : 0 ≤ (2 : ℝ) ^ M * B_jac * C_φ2 * (4 * (4 * Real.pi) ^ M * C_f * α I) :=
          mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (by linarith)) (by linarith)) (by positivity)
        calc ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) *
              ‖iteratedFDeriv ℝ i (fun r => ((jacSmooth D v : ℝ) : ℂ) * Fφ2 r * hatF I v r) ρ‖ *
              ‖iteratedFDeriv ℝ (k - i) (fun r => star (hatF I' v r)) ρ‖
            ≤ ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) *
                ((2 : ℝ) ^ M * B_jac * C_φ2 * (4 * (4 * Real.pi) ^ M * C_f * α I) *
                  (4 * (4 * Real.pi) ^ M * C_f * α I')) := by
              refine Finset.sum_le_sum fun q hq => ?_
              have hqk : q ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
              rw [mul_assoc]
              exact mul_le_mul_of_nonneg_left (mul_le_mul (hb12 q (by omega)) (hb3 (k - q) (by omega))
                (norm_nonneg _) hnn12) (Nat.cast_nonneg _)
          _ = (∑ q ∈ Finset.range (k + 1), (k.choose q : ℝ)) *
                ((2 : ℝ) ^ M * B_jac * C_φ2 * (4 * (4 * Real.pi) ^ M * C_f * α I) *
                  (4 * (4 * Real.pi) ^ M * C_f * α I')) := by
              rw [← Finset.sum_mul]
          _ ≤ (2 : ℝ) ^ M * ((2 : ℝ) ^ M * B_jac * C_φ2 * (4 * (4 * Real.pi) ^ M * C_f * α I) *
                (4 * (4 * Real.pi) ^ M * C_f * α I')) :=
              mul_le_mul_of_nonneg_right hch (mul_nonneg hnn12 (by positivity))
          _ = C_F * C_f ^ 2 * α I * α I' := by dsimp only [C_F]; ring
      · push Not at hv3
        have h0 : (fun r => F v r) = 0 := funext fun r => by
          by_contra hne; have := (hF_supp v r hne).1; linarith
        rw [h0, iteratedDeriv_const_zero, norm_zero]
        exact mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) hαI_nn) hαI'_nn
    -- Swap `∫ v` and `∫ ρ` (compactly supported continuous integrand!) and apply `hosc_bd` + `hosc_norm`!
    have hswap : ∫ v : Space m, ((jacSmooth D v : ℝ) : ℂ) * ∫ t : ℝ, UI I v t * star (UI I' v t) =
        ∫ ρ : ℝ, ∫ v : Space m, F v ρ * ePhase (ρ * (piProj θ (P_idx I' - P_idx I) +
          inner ℝ ((1 / D) • tangentProjU32 U (P_idx I' - P_idx I).1) v -
          ((1 / D ^ 2) * inner ℝ (P_idx I' - P_idx I).1 θ) * kappaD32 D v)) := by
      rw [integral_congr_ae (Eventually.of_forall hinner_eq)]
      have hrew_ph : (fun p : Space m × ℝ => F p.1 p.2 * ePhase (p.2 * (piProj (capOmegaU32 D U p.1) (P_idx I') -
          piProj (capOmegaU32 D U p.1) (P_idx I)))) =
          fun p => F p.1 p.2 * ePhase (p.2 * (piProj θ (P_idx I' - P_idx I) +
            inner ℝ ((1 / D) • tangentProjU32 U (P_idx I' - P_idx I).1) p.1 -
            ((1 / D ^ 2) * inner ℝ (P_idx I' - P_idx I).1 θ) * kappaD32 D p.1)) :=
        funext fun p => by rw [hphase_eq p.1]
      have hprod_int : Integrable (fun p : Space m × ℝ => F p.1 p.2 * ePhase (p.2 * (piProj θ (P_idx I' - P_idx I) +
          inner ℝ ((1 / D) • tangentProjU32 U (P_idx I' - P_idx I).1) p.1 -
          ((1 / D ^ 2) * inner ℝ (P_idx I' - P_idx I).1 θ) * kappaD32 D p.1))) (volume.prod volume) := by
        have hcont : Continuous (fun p : Space m × ℝ => F p.1 p.2 * ePhase (p.2 * (piProj θ (P_idx I' - P_idx I) +
            inner ℝ ((1 / D) • tangentProjU32 U (P_idx I' - P_idx I).1) p.1 -
            ((1 / D ^ 2) * inner ℝ (P_idx I' - P_idx I).1 θ) * kappaD32 D p.1))) := by
          have hκ_cont : Continuous (kappaD32 (m := m) D) := by
            unfold kappaD32
            exact continuous_const.mul (continuous_const.sub (Real.continuous_sqrt.comp
              (continuous_const.sub ((continuous_norm.pow 2).div_const _))))
          exact hF_joint_cont.mul (continuous_ePhase32.comp (continuous_snd.mul ((continuous_const.add
            (continuous_const.inner continuous_fst)).sub (continuous_const.mul (hκ_cont.comp continuous_fst)))))
        have hcs : HasCompactSupport (fun p : Space m × ℝ => F p.1 p.2 * ePhase (p.2 * (piProj θ (P_idx I' - P_idx I) +
            inner ℝ ((1 / D) • tangentProjU32 U (P_idx I' - P_idx I).1) p.1 -
            ((1 / D ^ 2) * inner ℝ (P_idx I' - P_idx I).1 θ) * kappaD32 D p.1))) := by
          refine HasCompactSupport.of_support_subset_isCompact
            ((isCompact_closedBall (0 : Space m) (5 / 2)).prod (isCompact_Icc (a := -C_out) (b := C_out))) fun p hp => ?_
          have hFne : F p.1 p.2 ≠ 0 := left_ne_zero_of_mul hp
          have hs := hF_supp p.1 p.2 hFne
          exact ⟨by rw [Metric.mem_closedBall, dist_zero_right]; exact hs.1, abs_le.mp hs.2.2⟩
        rw [← Measure.volume_eq_prod]
        exact hcont.integrable_of_hasCompactSupport hcs
      have h1 : ∫ v : Space m, ∫ ρ : ℝ, F v ρ * ePhase (ρ * (piProj (capOmegaU32 D U v) (P_idx I') -
          piProj (capOmegaU32 D U v) (P_idx I))) =
          ∫ v : Space m, ∫ ρ : ℝ, F v ρ * ePhase (ρ * (piProj θ (P_idx I' - P_idx I) +
            inner ℝ ((1 / D) • tangentProjU32 U (P_idx I' - P_idx I).1) v -
            ((1 / D ^ 2) * inner ℝ (P_idx I' - P_idx I).1 θ) * kappaD32 D v)) :=
        integral_congr_ae (Eventually.of_forall fun v => integral_congr_ae (Eventually.of_forall fun ρ =>
          congrFun hrew_ph (v, ρ)))
      rw [h1, integral_integral_swap hprod_int]
    rw [hswap]
    have hbd := hosc_bd D hD (piProj θ (P_idx I' - P_idx I))
      ((1 / D ^ 2) * inner ℝ (P_idx I' - P_idx I).1 θ)
      ((1 / D) • tangentProjU32 U (P_idx I' - P_idx I).1)
      F (C_F * C_f ^ 2 * α I * α I') (by positivity) hF_joint_cont hF_v_cd hF_ρ_cd hF_supp hF_v_der hF_ρ_der
    rw [hosc_norm D hD U θ hθ hU (P_idx I' - P_idx I)] at hbd
    have hch_sub : chartL32 D θ (P_idx I' - P_idx I) = chartL32 D θ (P_idx I') - chartL32 D θ (P_idx I) := by
      refine Prod.ext ?_ ?_
      · simp only [chartL32, Prod.fst_sub]
        have horth : orthProj θ ((P_idx I').1 - (P_idx I).1) = orthProj θ (P_idx I').1 - orthProj θ (P_idx I).1 := by
          unfold orthProj; rw [inner_sub_left, sub_smul]; abel
        rw [horth, smul_sub, inner_sub_left, mul_sub, sub_smul]; abel
      · simp only [chartL32, Prod.snd_sub]; unfold piProj; rw [Prod.fst_sub, Prod.snd_sub, inner_sub_left]; ring
    rw [hch_sub] at hbd
    simpa [mul_assoc] using hbd
  -- Step 2: Expand `‖∑ I ∈ S_nd, UI I v t‖^2 = (∑ I, ∑ I', UI I v t * star (UI I' v t)).re`,
  -- integrate in `t` and `v`, apply `hpair_bd`, and sum over `I'` via `hnd_sum`!
  have hUI_zero : ∀ I ∈ S_nd, ∀ v : Space m, 2 < ‖v‖ → ∀ t : ℝ, UI I v t = 0 := fun I hI v hv t => by
    dsimp only [UI]
    have h0 : (fun s' => φ_base (t - piProj (capOmegaU32 D U v) (P_idx I) - s') * ftilde I v s') = fun _ => (0 : ℂ) :=
      funext fun s' => by rw [hft_supp I hI v s' (Or.inl hv), mul_zero]
    rw [h0, integral_zero]
  have hUI_int_t : ∀ I ∈ S_nd, ∀ I' ∈ S_nd, ∀ v : Space m,
      Integrable (fun t : ℝ => UI I v t * star (UI I' v t)) volume := by
    intro I hI I' hI' v
    have hbd_K : ∀ K ∈ S_nd, Integrable (fun t : ℝ => ‖UI K v t‖) volume ∧ ∃ M : ℝ, ∀ t : ℝ, ‖UI K v t‖ ≤ M := by
      intro K hK
      have hαK_nn : 0 ≤ α K := hα_nn K (hS_sub hK)
      have hpt : ∀ t : ℝ, ‖UI K v t‖ ≤ C_f * α K * ∫ s' in Set.Icc (-2 : ℝ) 2,
          ‖φ_base (t - piProj (capOmegaU32 D U v) (P_idx K) - s')‖ := by
        intro t; dsimp only [UI]
        let B : ℝ → ℝ := (Set.Icc (-2 : ℝ) 2).indicator (fun s' => C_f * α K *
          ‖φ_base (t - piProj (capOmegaU32 D U v) (P_idx K) - s')‖)
        have hB_int : Integrable B volume :=
          (integrable_indicator_iff measurableSet_Icc).mpr
            ((continuous_const.mul (φ_base.continuous.comp (continuous_const.sub continuous_id)).norm).integrableOn_Icc)
        refine (MeasureTheory.norm_integral_le_of_norm_le hB_int (Eventually.of_forall fun s' => ?_)).trans (le_of_eq ?_)
        · dsimp only [B]; rw [Set.indicator_apply]
          by_cases hs : s' ∈ Set.Icc (-2 : ℝ) 2
          · rw [ite_eq_left_iff.mpr fun h => absurd hs h, norm_mul, mul_comm (C_f * α K)]
            exact mul_le_mul_of_nonneg_left (by simpa [norm_iteratedFDeriv_zero] using hft_der K hK 0 (Nat.zero_le M) v s')
              (norm_nonneg _)
          · have hgt : 2 < |s'| := by
              rw [Set.mem_Icc, not_and_or, not_le, not_le] at hs
              rcases hs with h | h <;> [rw [abs_of_neg (by linarith)]; rw [abs_of_pos (by linarith)]] <;> linarith
            rw [hft_supp K hK v s' (Or.inr hgt), mul_zero, norm_zero]; split_ifs <;> positivity
        · dsimp only [B]; rw [integral_indicator measurableSet_Icc, integral_const_mul]
      obtain ⟨C0, hC0⟩ := φ_base.decay' 0 0
      have hMφ : ∀ x, ‖φ_base x‖ ≤ max 0 C0 := fun x => by
        have := hC0 x; rw [pow_zero, one_mul, norm_iteratedFDeriv_zero] at this; exact this.trans (le_max_right _ _)
      have hUI_cont : Continuous (fun t : ℝ => UI K v t) := by
        let B : ℝ → ℝ := (Set.Icc (-2 : ℝ) 2).indicator (fun _ => max 0 C0 * (C_f * α K))
        have hB_int : Integrable B volume := (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const (by simp))
        refine continuous_of_dominated (bound := B) ?_ ?_ hB_int ?_
        · intro t
          exact ((φ_base.continuous.comp (continuous_const.sub continuous_id)).mul
            ((hft_cd K hK).continuous.comp (continuous_const.prodMk continuous_id))).aestronglyMeasurable
        · intro t; refine Eventually.of_forall fun s' => ?_
          dsimp only [B]; rw [Set.indicator_apply]
          by_cases hs : s' ∈ Set.Icc (-2 : ℝ) 2
          · rw [ite_eq_left_iff.mpr fun h => absurd hs h, norm_mul]
            exact mul_le_mul (hMφ _) (by simpa [norm_iteratedFDeriv_zero] using hft_der K hK 0 (Nat.zero_le M) v s')
              (norm_nonneg _) (le_max_left _ _)
          · have hgt : 2 < |s'| := by
              rw [Set.mem_Icc, not_and_or, not_le, not_le] at hs
              rcases hs with h | h <;> [rw [abs_of_neg (by linarith)]; rw [abs_of_pos (by linarith)]] <;> linarith
            rw [hft_supp K hK v s' (Or.inr hgt), mul_zero, norm_zero]; split_ifs <;> positivity
        · exact Eventually.of_forall fun s' =>
            (φ_base.continuous.comp ((continuous_id.sub continuous_const).sub continuous_const)).mul continuous_const
      refine ⟨?_, 4 * max 0 C0 * (C_f * α K), fun t => (hpt t).trans ?_⟩
      · -- Easy `L^1` decay of `t ↦ ‖UI K v t‖` via Schwartz `(1 + |x|)^{-2}` decay of `φ_base`!
        obtain ⟨C2, hC2⟩ := φ_base.decay' 2 0
        let M2 : ℝ := max 1 (4 * (max 0 C0 + max 0 C2))
        have hφ2 : ∀ x : ℝ, (1 + |x|) ^ 2 * ‖φ_base x‖ ≤ M2 := fun x => by
          have h0 := hC0 x; rw [pow_zero, one_mul, norm_iteratedFDeriv_zero] at h0
          have h2 := hC2 x; rw [Real.norm_eq_abs, norm_iteratedFDeriv_zero] at h2
          have hpow : (1 + |x|) ^ 2 ≤ 4 * (1 + |x| ^ 2) := by nlinarith [abs_nonneg x]
          calc (1 + |x|) ^ 2 * ‖φ_base x‖ ≤ 4 * (1 + |x| ^ 2) * ‖φ_base x‖ :=
                mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
            _ = 4 * (‖φ_base x‖ + |x| ^ 2 * ‖φ_base x‖) := by ring
            _ ≤ 4 * (max 0 C0 + max 0 C2) :=
                mul_le_mul_of_nonneg_left (add_le_add (h0.trans (le_max_right _ _)) (h2.trans (le_max_right _ _))) (by norm_num)
            _ ≤ M2 := le_max_right _ _
        let τK : ℝ := piProj (capOmegaU32 D U v) (P_idx K)
        have hdom_int : Integrable (fun t : ℝ => 4 * C_f * α K * (9 * M2) * (1 + (t - τK) ^ 2)⁻¹) volume := by
          have h1 : Integrable (fun x : ℝ => (1 + x ^ 2)⁻¹) volume := integrable_inv_one_add_sq
          exact (h1.comp_sub_right τK).const_mul _
        refine hdom_int.mono' hUI_cont.norm.aestronglyMeasurable (Eventually.of_forall fun t => ?_)
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        refine (hpt t).trans ?_
        have hsub_bd : ∀ s' ∈ Set.Icc (-2 : ℝ) 2, ‖φ_base (t - τK - s')‖ ≤ 9 * M2 * (1 + (t - τK) ^ 2)⁻¹ := by
          intro s' hs'
          have habs : |s'| ≤ 2 := abs_le.mpr hs'
          have htri : 1 + |t - τK| ≤ 3 * (1 + |t - τK - s'|) := by
            have h1 : |t - τK| ≤ |t - τK - s'| + |s'| := by
              calc |t - τK| = |(t - τK - s') + s'| := by ring_nf
                _ ≤ |t - τK - s'| + |s'| := abs_add_le _ _
            linarith [abs_nonneg (t - τK - s')]
          have hsq : 1 + (t - τK) ^ 2 ≤ 9 * (1 + |t - τK - s'|) ^ 2 := by
            have h1 : 1 + (t - τK) ^ 2 ≤ (1 + |t - τK|) ^ 2 := by rw [← sq_abs (t - τK)]; nlinarith [abs_nonneg (t - τK)]
            have h2 : (1 + |t - τK|) ^ 2 ≤ (3 * (1 + |t - τK - s'|)) ^ 2 := by
              nlinarith [abs_nonneg (t - τK), abs_nonneg (t - τK - s')]
            nlinarith
          have hpos1 : (0 : ℝ) < 1 + (t - τK) ^ 2 := by positivity
          rw [← div_eq_mul_inv, le_div_iff₀ hpos1]
          have hφ := hφ2 (t - τK - s')
          calc ‖φ_base (t - τK - s')‖ * (1 + (t - τK) ^ 2)
              ≤ ‖φ_base (t - τK - s')‖ * (9 * (1 + |t - τK - s'|) ^ 2) :=
                mul_le_mul_of_nonneg_left hsq (norm_nonneg _)
            _ = 9 * ((1 + |t - τK - s'|) ^ 2 * ‖φ_base (t - τK - s')‖) := by ring
            _ ≤ 9 * M2 := mul_le_mul_of_nonneg_left hφ (by norm_num)
        have hint_le : ∫ s' in Set.Icc (-2 : ℝ) 2, ‖φ_base (t - τK - s')‖ ≤
            4 * (9 * M2 * (1 + (t - τK) ^ 2)⁻¹) := by
          have h1 := setIntegral_mono_on (φ_base.continuous.comp (continuous_const.sub continuous_id)).norm.integrableOn_Icc
            (integrableOn_const (μ := (volume : Measure ℝ)) (hs := measure_Icc_lt_top.ne)) measurableSet_Icc hsub_bd
          rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by norm_num)] at h1
          have h4 : (2 : ℝ) - -2 = 4 := by norm_num
          rw [h4] at h1; exact h1
        calc C_f * α K * ∫ s' in Set.Icc (-2 : ℝ) 2, ‖φ_base (t - τK - s')‖
            ≤ C_f * α K * (4 * (9 * M2 * (1 + (t - τK) ^ 2)⁻¹)) :=
              mul_le_mul_of_nonneg_left hint_le (by positivity)
          _ = 4 * C_f * α K * (9 * M2) * (1 + (t - τK) ^ 2)⁻¹ := by ring
      · have h1 : ∫ s' in Set.Icc (-2 : ℝ) 2, ‖φ_base (t - piProj (capOmegaU32 D U v) (P_idx K) - s')‖ ≤
            ∫ _s' in Set.Icc (-2 : ℝ) 2, max 0 C0 :=
          setIntegral_mono_on (φ_base.continuous.comp (continuous_const.sub continuous_id)).norm.integrableOn_Icc
            (integrableOn_const (μ := (volume : Measure ℝ)) (hs := measure_Icc_lt_top.ne)) measurableSet_Icc fun s' _ => hMφ _
        rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by norm_num)] at h1
        calc C_f * α K * ∫ s' in Set.Icc (-2 : ℝ) 2, ‖φ_base (t - piProj (capOmegaU32 D U v) (P_idx K) - s')‖
            ≤ C_f * α K * ((2 - -2) * max 0 C0) := mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = 4 * max 0 C0 * (C_f * α K) := by ring
    obtain ⟨hI_int, _, _⟩ := hbd_K I hI
    obtain ⟨_, MI', hMI'⟩ := hbd_K I' hI'
    have hUI_cont_fn : ∀ K ∈ S_nd, Continuous (fun t : ℝ => UI K v t) := by
      intro K hK
      have hαK_nn : 0 ≤ α K := hα_nn K (hS_sub hK)
      obtain ⟨C0, hC0⟩ := φ_base.decay' 0 0
      have hMφ : ∀ x, ‖φ_base x‖ ≤ max 0 C0 := fun x => by
        have := hC0 x; rw [pow_zero, one_mul, norm_iteratedFDeriv_zero] at this; exact this.trans (le_max_right _ _)
      let B : ℝ → ℝ := (Set.Icc (-2 : ℝ) 2).indicator (fun _ => max 0 C0 * (C_f * α K))
      have hB_int : Integrable B volume := (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const (by simp))
      refine continuous_of_dominated (bound := B) ?_ ?_ hB_int ?_
      · intro t
        exact ((φ_base.continuous.comp (continuous_const.sub continuous_id)).mul
          ((hft_cd K hK).continuous.comp (continuous_const.prodMk continuous_id))).aestronglyMeasurable
      · intro t; refine Eventually.of_forall fun s' => ?_
        dsimp only [B]; rw [Set.indicator_apply]
        by_cases hs : s' ∈ Set.Icc (-2 : ℝ) 2
        · rw [ite_eq_left_iff.mpr fun h => absurd hs h, norm_mul]
          exact mul_le_mul (hMφ _) (by simpa [norm_iteratedFDeriv_zero] using hft_der K hK 0 (Nat.zero_le M) v s')
            (norm_nonneg _) (le_max_left _ _)
        · have hgt : 2 < |s'| := by
            rw [Set.mem_Icc, not_and_or, not_le, not_le] at hs
            rcases hs with h | h <;> [rw [abs_of_neg (by linarith)]; rw [abs_of_pos (by linarith)]] <;> linarith
          rw [hft_supp K hK v s' (Or.inr hgt), mul_zero, norm_zero]; split_ifs <;> positivity
      · exact Eventually.of_forall fun s' =>
          (φ_base.continuous.comp ((continuous_id.sub continuous_const).sub continuous_const)).mul continuous_const
    refine (hI_int.const_mul (max 0 MI')).mono'
      ((hUI_cont_fn I hI).mul (Complex.conjCLE.continuous.comp (hUI_cont_fn I' hI'))).aestronglyMeasurable
      (Eventually.of_forall fun t => ?_)
    rw [norm_mul, norm_star, mul_comm (max 0 MI')]
    exact mul_le_mul_of_nonneg_left ((hMI' t).trans (le_max_right _ _)) (norm_nonneg _)
  -- For each `v`, `∫ t, ‖∑_I UI I v t‖^2 = (∑_I ∑_{I'} ∫ t, UI I v t * star (UI I' v t)).re`!
  have hnorm_sq_eq : ∀ v : Space m,
      ∫⁻ t : ℝ, ENNReal.ofReal (‖∑ I ∈ S_nd, UI I v t‖ ^ 2) =
        ENNReal.ofReal (∑ I ∈ S_nd, ∑ I' ∈ S_nd, (∫ t : ℝ, UI I v t * star (UI I' v t)).re) := by
    intro v
    have hpt : ∀ t : ℝ, ‖∑ I ∈ S_nd, UI I v t‖ ^ 2 =
        ∑ I ∈ S_nd, ∑ I' ∈ S_nd, (UI I v t * star (UI I' v t)).re := by
      intro t
      have h1 : (((‖∑ I ∈ S_nd, UI I v t‖ ^ 2 : ℝ) : ℂ)) =
          (∑ I ∈ S_nd, UI I v t) * star (∑ I ∈ S_nd, UI I v t) := by
        rw [Complex.star_def, Complex.mul_conj']; norm_cast
      have h2 := congrArg Complex.re h1
      rw [Complex.ofReal_re, star_sum, Finset.sum_mul] at h2
      rw [h2, Complex.re_sum]
      refine Finset.sum_congr rfl fun I _ => ?_
      rw [Finset.mul_sum, Complex.re_sum]
    have hint_re : ∀ I ∈ S_nd, ∀ I' ∈ S_nd, Integrable (fun t : ℝ => (UI I v t * star (UI I' v t)).re) volume :=
      fun I hI I' hI' => Complex.reCLM.integrable_comp (hUI_int_t I hI I' hI' v)
    have hint_tot : Integrable (fun t : ℝ => ‖∑ I ∈ S_nd, UI I v t‖ ^ 2) volume := by
      rw [show (fun t : ℝ => ‖∑ I ∈ S_nd, UI I v t‖ ^ 2) = fun t => ∑ I ∈ S_nd, ∑ I' ∈ S_nd, (UI I v t * star (UI I' v t)).re from
        funext hpt]
      have hall : ∀ s : Finset ι, (∀ I ∈ s, Integrable (fun t => ∑ I' ∈ S_nd, (UI I v t * star (UI I' v t)).re) volume) →
          Integrable (fun t => ∑ I ∈ s, ∑ I' ∈ S_nd, (UI I v t * star (UI I' v t)).re) volume := by
        intro s; induction s using Finset.induction_on with
        | empty => intro _; simp
        | @insert a s ha ih =>
          intro hs; rw [show (fun t => ∑ I ∈ insert a s, _) = fun t => _ + ∑ I ∈ s, _ from funext fun t => Finset.sum_insert ha]
          exact (hs a (Finset.mem_insert_self _ _)).add (ih fun I hI => hs I (Finset.mem_insert_of_mem hI))
      refine hall S_nd fun I hI => ?_
      have hall2 : ∀ s : Finset ι, (∀ I' ∈ s, Integrable (fun t => (UI I v t * star (UI I' v t)).re) volume) →
          Integrable (fun t => ∑ I' ∈ s, (UI I v t * star (UI I' v t)).re) volume := by
        intro s; induction s using Finset.induction_on with
        | empty => intro _; simp
        | @insert a s ha ih =>
          intro hs; rw [show (fun t => ∑ I' ∈ insert a s, _) = fun t => _ + ∑ I' ∈ s, _ from funext fun t => Finset.sum_insert ha]
          exact (hs a (Finset.mem_insert_self _ _)).add (ih fun I' hI' => hs I' (Finset.mem_insert_of_mem hI'))
      exact hall2 S_nd fun I' hI' => hint_re I hI I' hI'
    rw [← ofReal_integral_eq_lintegral_ofReal hint_tot (Eventually.of_forall fun _ => sq_nonneg _)]
    congr 1
    rw [show (fun t : ℝ => ‖∑ I ∈ S_nd, UI I v t‖ ^ 2) = fun t => ∑ I ∈ S_nd, ∑ I' ∈ S_nd, (UI I v t * star (UI I' v t)).re from
      funext hpt]
    rw [integral_finsetSum32 S_nd _ fun I hI => by
      have hall2 : ∀ s : Finset ι, (∀ I' ∈ s, Integrable (fun t => (UI I v t * star (UI I' v t)).re) volume) →
          Integrable (fun t => ∑ I' ∈ s, (UI I v t * star (UI I' v t)).re) volume := by
        intro s; induction s using Finset.induction_on with
        | empty => intro _; simp
        | @insert a s ha ih =>
          intro hs; rw [show (fun t => ∑ I' ∈ insert a s, _) = fun t => _ + ∑ I' ∈ s, _ from funext fun t => Finset.sum_insert ha]
          exact (hs a (Finset.mem_insert_self _ _)).add (ih fun I' hI' => hs I' (Finset.mem_insert_of_mem hI'))
      exact hall2 S_nd fun I' hI' => hint_re I hI I' hI']
    refine Finset.sum_congr rfl fun I hI => ?_
    rw [integral_finsetSum32 S_nd _ fun I' hI' => hint_re I hI I' hI']
    refine Finset.sum_congr rfl fun I' hI' => ?_
    exact Complex.reCLM.integral_comp_comm (hUI_int_t I hI I' hI' v)
  -- For each `I, I' ∈ S_nd`, `v ↦ (jacSmooth D v : ℂ) * ∫ t, UI I v t * star (UI I' v t)` is integrable on `Space m`
  have hpair_int_v : ∀ I ∈ S_nd, ∀ I' ∈ S_nd,
      Integrable (fun v : Space m => ((jacSmooth D v : ℝ) : ℂ) * ∫ t : ℝ, UI I v t * star (UI I' v t)) volume := by
    intro I hI I' hI'
    have hcs_K : ∀ K ∈ S_nd, ∀ v, HasCompactSupport (fun s' => ftilde K v s') := fun K hK v =>
      HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (-2 : ℝ)) (b := 2)) fun s' hs' => by
        by_contra hnot; rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnot
        have : 2 < |s'| := by rcases hnot with h | h <;> [rw [abs_of_neg (by linarith)]; rw [abs_of_pos (by linarith)]] <;> linarith
        exact hs' (hft_supp K hK v s' (Or.inr this))
    have hcont_K : ∀ K ∈ S_nd, ∀ v, Continuous (fun s' => ftilde K v s') := fun K hK v =>
      (hft_cd K hK).continuous.comp (continuous_const.prodMk continuous_id)
    have hrew : (fun v : Space m => ((jacSmooth D v : ℝ) : ℂ) * ∫ t : ℝ, UI I v t * star (UI I' v t)) =
        fun v => ∫ ρ : ℝ, (((jacSmooth D v : ℝ) : ℂ) * Fφ2 ρ * fourier1_32 (fun s' => ftilde I v s') ρ *
          star (fourier1_32 (fun s' => ftilde I' v s') ρ)) *
          ePhase (ρ * (piProj (capOmegaU32 D U v) (P_idx I') - piProj (capOmegaU32 D U v) (P_idx I))) := by
      funext v
      rw [hplanch (fun s' => ftilde I v s') (fun s' => ftilde I' v s')
        (piProj (capOmegaU32 D U v) (P_idx I)) (piProj (capOmegaU32 D U v) (P_idx I'))
        (hcont_K I hI v) (hcs_K I hI v) (hcont_K I' hI' v) (hcs_K I' hI' v), ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun ρ => ?_); dsimp only [Fφ2]; ring
    rw [hrew]
    -- Bounded by `C` on `closedBall 0 2` and `0` outside `closedBall 0 2`!
    have hcap_cont : Continuous (capOmegaU32 D U) := by
      have hcons_cont : Continuous (consSpace32 m) := by
        refine (EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm.continuous.comp ?_
        exact continuous_pi fun i => Fin.cases continuous_fst (fun j => (continuous_apply j).comp
          ((EuclideanSpace.equiv (Fin m) ℝ).continuous.comp continuous_snd)) i
      exact U.continuous.comp (hcons_cont.comp ((Real.continuous_sqrt.comp
        (continuous_const.sub ((continuous_norm.pow 2).div_const _))).prodMk (continuous_const_smul (1 / D))))
    have hhat_cont : ∀ K ∈ S_nd, Continuous (fun p : Space m × ℝ => fourier1_32 (fun s' => ftilde K p.1 s') p.2) := by
      intro K hK
      have hαK_nn : 0 ≤ α K := hα_nn K (hS_sub hK)
      let B : ℝ → ℝ := (Set.Icc (-2 : ℝ) 2).indicator (fun _ => C_f * α K)
      have hB_int : Integrable B volume := (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const (by simp))
      refine continuous_of_dominated (F := fun (p : Space m × ℝ) (s' : ℝ) => ftilde K p.1 s' * ePhase (-(s' * p.2)))
        (bound := B) ?_ ?_ hB_int ?_
      · intro p
        exact (((hft_cd K hK).continuous.comp (continuous_const.prodMk continuous_id)).mul
          (continuous_ePhase32.comp (continuous_id.mul continuous_const).neg)).aestronglyMeasurable
      · intro p; refine Eventually.of_forall fun s' => ?_
        dsimp only [B]; rw [Set.indicator_apply]
        by_cases hs : s' ∈ Set.Icc (-2 : ℝ) 2
        · rw [ite_eq_left_iff.mpr fun h => absurd hs h, norm_mul, norm_ePhase32, mul_one]
          simpa [norm_iteratedFDeriv_zero] using hft_der K hK 0 (Nat.zero_le M) p.1 s'
        · have hgt : 2 < |s'| := by
            rw [Set.mem_Icc, not_and_or, not_le, not_le] at hs
            rcases hs with h | h <;> [rw [abs_of_neg (by linarith)]; rw [abs_of_pos (by linarith)]] <;> linarith
          rw [hft_supp K hK p.1 s' (Or.inr hgt), zero_mul, norm_zero]; split_ifs <;> positivity
      · exact Eventually.of_forall fun s' =>
          ((hft_cd K hK).continuous.comp (continuous_fst.prodMk continuous_const)).mul
            (continuous_ePhase32.comp (continuous_const.mul continuous_snd).neg)
    have hcont_v : Continuous (fun v : Space m => ∫ ρ : ℝ,
        (((jacSmooth D v : ℝ) : ℂ) * Fφ2 ρ * fourier1_32 (fun s' => ftilde I v s') ρ *
          star (fourier1_32 (fun s' => ftilde I' v s') ρ)) *
          ePhase (ρ * (piProj (capOmegaU32 D U v) (P_idx I') - piProj (capOmegaU32 D U v) (P_idx I)))) := by
      have hαI_nn : 0 ≤ α I := hα_nn I (hS_sub hI)
      have hαI'_nn : 0 ≤ α I' := hα_nn I' (hS_sub hI')
      let B : ℝ → ℝ := (Set.Icc (-C_out) C_out).indicator (fun _ => B_jac * C_φ2 * (4 * C_f * α I) * (4 * C_f * α I'))
      have hB_int : Integrable B volume := (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const (by simp))
      refine continuous_of_dominated (bound := B) ?_ ?_ hB_int ?_
      · intro v
        exact (((((continuous_const.mul hFφ2_cd.continuous).mul ((hhat_cont I hI).comp (continuous_const.prodMk continuous_id))).mul
          (Complex.conjCLE.continuous.comp ((hhat_cont I' hI').comp (continuous_const.prodMk continuous_id)))).mul
          (continuous_ePhase32.comp (continuous_id.mul continuous_const)))).aestronglyMeasurable
      · intro v; refine Eventually.of_forall fun ρ => ?_
        dsimp only [B]; rw [Set.indicator_apply]
        by_cases hρ : ρ ∈ Set.Icc (-C_out) C_out
        · rw [ite_eq_left_iff.mpr fun h => absurd hρ h]
          by_cases hv2 : ‖v‖ ≤ 2
          · rw [norm_mul, norm_ePhase32, mul_one, norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_star]
            have hj : |jacSmooth D v| ≤ B_jac := by
              have h0 := hjac_der 0 v (by linarith); rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h0
              exact h0.trans (Finset.single_le_sum (fun j _ => le_trans zero_le_one (hCjac1 j)) (Finset.mem_range.mpr (by omega)))
            have hφ0 : ‖Fφ2 ρ‖ ≤ C_φ2 := by simpa [iteratedDeriv_zero] using hCφ2 0 (Nat.zero_le M) ρ
            have hhat_bd : ∀ K ∈ S_nd, ‖fourier1_32 (fun s' => ftilde K v s') ρ‖ ≤ 4 * C_f * α K := fun K hK => by
              have hαK_nn : 0 ≤ α K := hα_nn K (hS_sub hK)
              have h1 := (fourier1_compact_deriv_bound (fun s' => ftilde K v s') (hcont_K K hK v)
                (fun s' hs => hft_supp K hK v s' (Or.inr hs)) (C_f * α K) (mul_nonneg hCf hαK_nn)
                (fun s' => by simpa [norm_iteratedFDeriv_zero] using hft_der K hK 0 (Nat.zero_le M) v s')).2 0 ρ
              simpa [iteratedDeriv_zero, pow_zero, mul_assoc] using h1
            exact mul_le_mul (mul_le_mul (mul_le_mul hj hφ0 (norm_nonneg _) (by linarith))
              (hhat_bd I hI) (norm_nonneg _) (by positivity)) (hhat_bd I' hI') (norm_nonneg _) (by positivity)
          · push Not at hv2
            have h0 : fourier1_32 (fun s' => ftilde I v s') ρ = 0 := by
              dsimp only [fourier1_32]
              have : (fun s' => ftilde I v s' * ePhase (-(s' * ρ))) = fun _ => (0 : ℂ) := funext fun s' => by
                rw [hft_supp I hI v s' (Or.inl hv2), zero_mul]
              rw [this, integral_zero]
            rw [h0, mul_zero, zero_mul, zero_mul, norm_zero]; positivity
        · have h0 : Fφ2 ρ = 0 := by
            dsimp only [Fφ2]
            have hf0 : fourier1_32 (fun t => φ_base t) ρ = 0 := by
              by_contra hne; exact hρ (abs_le.mp (hφ_supp ρ hne).2)
            simp [hf0]
          rw [h0, mul_zero, zero_mul, zero_mul, zero_mul, norm_zero]; split_ifs <;> positivity
      · refine Eventually.of_forall fun ρ => ?_
        have hph_cont : Continuous (fun v : Space m => piProj (capOmegaU32 D U v) (P_idx I') - piProj (capOmegaU32 D U v) (P_idx I)) :=
          (continuous_const.add (continuous_const.inner hcap_cont)).sub (continuous_const.add (continuous_const.inner hcap_cont))
        exact ((((Complex.continuous_ofReal.comp hjac_cd.continuous).mul continuous_const).mul
          ((hhat_cont I hI).comp (continuous_id.prodMk continuous_const))).mul
          (Complex.conjCLE.continuous.comp ((hhat_cont I' hI').comp (continuous_id.prodMk continuous_const)))).mul
          (continuous_ePhase32.comp (continuous_const.mul hph_cont))
    have hcs_v : HasCompactSupport (fun v : Space m => ∫ ρ : ℝ,
        (((jacSmooth D v : ℝ) : ℂ) * Fφ2 ρ * fourier1_32 (fun s' => ftilde I v s') ρ *
          star (fourier1_32 (fun s' => ftilde I' v s') ρ)) *
          ePhase (ρ * (piProj (capOmegaU32 D U v) (P_idx I') - piProj (capOmegaU32 D U v) (P_idx I)))) := by
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Space m) 2) fun v hv => ?_
      rw [Metric.mem_closedBall, dist_zero_right]
      by_contra hgt; push Not at hgt
      have h0 : ∀ ρ : ℝ, fourier1_32 (fun s' => ftilde I v s') ρ = 0 := fun ρ => by
        dsimp only [fourier1_32]
        have : (fun s' => ftilde I v s' * ePhase (-(s' * ρ))) = fun _ => (0 : ℂ) := funext fun s' => by
          rw [hft_supp I hI v s' (Or.inl hgt), zero_mul]
        rw [this, integral_zero]
      exact hv (by simp [h0])
    exact hcont_v.integrable_of_hasCompactSupport hcs_v
  -- Finally, convert the LHS `lintegral` over `{‖v‖ < 3}` to the real integral over ALL `Space m` (since `UI = 0` for `‖v‖ > 2`),
  -- expand double sum over `I, I' ∈ S_nd`, bound each pair by `hpair_bd`, and sum `I'` via `hnd_sum`!
  let Ftot : Space m → ℝ := fun v =>
    jacSmooth D v * ∑ I ∈ S_nd, ∑ I' ∈ S_nd, (∫ t : ℝ, UI I v t * star (UI I' v t)).re
  have hFtot_eq : ∀ v : Space m, Ftot v =
      ∑ I ∈ S_nd, ∑ I' ∈ S_nd, (((jacSmooth D v : ℝ) : ℂ) * ∫ t : ℝ, UI I v t * star (UI I' v t)).re := fun v => by
    dsimp only [Ftot]; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun I' _ => ?_
    simp [Complex.mul_re]
  have hFtot_int : Integrable Ftot volume := by
    rw [show Ftot = _ from funext hFtot_eq]
    have hall : ∀ s : Finset ι, (∀ I ∈ s, Integrable (fun v => ∑ I' ∈ S_nd,
        (((jacSmooth D v : ℝ) : ℂ) * ∫ t : ℝ, UI I v t * star (UI I' v t)).re) volume) →
        Integrable (fun v => ∑ I ∈ s, ∑ I' ∈ S_nd,
          (((jacSmooth D v : ℝ) : ℂ) * ∫ t : ℝ, UI I v t * star (UI I' v t)).re) volume := by
      intro s; induction s using Finset.induction_on with
      | empty => intro _; simp
      | @insert a s ha ih =>
        intro hs; rw [show (fun v => ∑ I ∈ insert a s, _) = fun v => _ + ∑ I ∈ s, _ from funext fun v => Finset.sum_insert ha]
        exact (hs a (Finset.mem_insert_self _ _)).add (ih fun I hI => hs I (Finset.mem_insert_of_mem hI))
    refine hall S_nd fun I hI => ?_
    have hall2 : ∀ s : Finset ι, (∀ I' ∈ s, Integrable (fun v =>
        (((jacSmooth D v : ℝ) : ℂ) * ∫ t : ℝ, UI I v t * star (UI I' v t)).re) volume) →
        Integrable (fun v => ∑ I' ∈ s,
          (((jacSmooth D v : ℝ) : ℂ) * ∫ t : ℝ, UI I v t * star (UI I' v t)).re) volume := by
      intro s; induction s using Finset.induction_on with
      | empty => intro _; simp
      | @insert a s ha ih =>
        intro hs; rw [show (fun v => ∑ I' ∈ insert a s, _) = fun v => _ + ∑ I' ∈ s, _ from funext fun v => Finset.sum_insert ha]
        exact (hs a (Finset.mem_insert_self _ _)).add (ih fun I' hI' => hs I' (Finset.mem_insert_of_mem hI'))
    exact hall2 S_nd fun I' hI' => Complex.reCLM.integrable_comp (hpair_int_v I hI I' hI')
  have hFtot_nn : ∀ v : Space m, 0 ≤ Ftot v := fun v => by
    have hjac_nn : 0 ≤ jacSmooth D v := by
      dsimp only [jacSmooth, jacPhiSmooth]; exact inv_nonneg.mpr (Real.sqrt_nonneg _)
    have hsum_nn : 0 ≤ ∑ I ∈ S_nd, ∑ I' ∈ S_nd, (∫ t : ℝ, UI I v t * star (UI I' v t)).re := by
      have hsq : ∑ I ∈ S_nd, ∑ I' ∈ S_nd, (∫ t : ℝ, UI I v t * star (UI I' v t)).re =
          ∫ t : ℝ, ‖∑ I ∈ S_nd, UI I v t‖ ^ 2 := by
        have hpt : ∀ t : ℝ, ‖∑ I ∈ S_nd, UI I v t‖ ^ 2 =
            ∑ I ∈ S_nd, ∑ I' ∈ S_nd, (UI I v t * star (UI I' v t)).re := by
          intro t
          have h1' : (((‖∑ I ∈ S_nd, UI I v t‖ ^ 2 : ℝ) : ℂ)) =
              (∑ I ∈ S_nd, UI I v t) * star (∑ I ∈ S_nd, UI I v t) := by
            rw [Complex.star_def, Complex.mul_conj']; norm_cast
          have h2' := congrArg Complex.re h1'
          rw [Complex.ofReal_re, star_sum, Finset.sum_mul] at h2'
          rw [h2', Complex.re_sum]
          refine Finset.sum_congr rfl fun I _ => ?_; rw [Finset.mul_sum, Complex.re_sum]
        rw [show (fun t : ℝ => ‖∑ I ∈ S_nd, UI I v t‖ ^ 2) = _ from funext hpt]
        rw [integral_finsetSum32 S_nd _ fun I hI => by
          have hall2 : ∀ s : Finset ι, (∀ I' ∈ s, Integrable (fun t => (UI I v t * star (UI I' v t)).re) volume) →
              Integrable (fun t => ∑ I' ∈ s, (UI I v t * star (UI I' v t)).re) volume := by
            intro s; induction s using Finset.induction_on with
            | empty => intro _; simp
            | @insert a s ha ih =>
              intro hs; rw [show (fun t => ∑ I' ∈ insert a s, _) = fun t => _ + ∑ I' ∈ s, _ from funext fun t => Finset.sum_insert ha]
              exact (hs a (Finset.mem_insert_self _ _)).add (ih fun I' hI' => hs I' (Finset.mem_insert_of_mem hI'))
          exact hall2 S_nd fun I' hI' => Complex.reCLM.integrable_comp (hUI_int_t I hI I' hI' v)]
        symm; refine Finset.sum_congr rfl fun I hI => ?_
        rw [integral_finsetSum32 S_nd (fun I' x => (UI I v x * star (UI I' v x)).re)
          fun I' hI' => Complex.reCLM.integrable_comp (hUI_int_t I hI I' hI' v)]
        refine Finset.sum_congr rfl fun I' hI' => by
          change (∫ t : ℝ, Complex.reCLM (UI I v t * star (UI I' v t))) =
            Complex.reCLM (∫ t : ℝ, UI I v t * star (UI I' v t))
          exact Complex.reCLM.integral_comp_comm (hUI_int_t I hI I' hI' v)
      rw [hsq]; exact integral_nonneg fun _ => sq_nonneg _
    exact mul_nonneg hjac_nn hsum_nn
  have hlhs_le : ∫⁻ v in {w : Space m | ‖w‖ < 3},
        ENNReal.ofReal (1 / Real.sqrt (1 - ‖v‖ ^ 2 / D ^ 2)) *
          ∫⁻ t : ℝ, ENNReal.ofReal (‖∑ I ∈ S_nd, UI I v t‖ ^ 2) ≤
      ENNReal.ofReal (∫ v : Space m, Ftot v) := by
    rw [ofReal_integral_eq_lintegral_ofReal hFtot_int (Eventually.of_forall hFtot_nn)]
    refine (setLIntegral_mono' (isOpen_lt continuous_norm continuous_const).measurableSet
      (fun v hv => ?_)).trans (setLIntegral_le_lintegral _ _)
    rw [hnorm_sq_eq v, one_div, ← hjac_eq v hv.le, ← ENNReal.ofReal_mul (by dsimp only [jacSmooth, jacPhiSmooth]; positivity)]
  refine hlhs_le.trans (ENNReal.ofReal_le_ofReal ?_)
  have hint_expand : ∫ v : Space m, Ftot v =
      ∑ I ∈ S_nd, ∑ I' ∈ S_nd, (∫ v : Space m, ((jacSmooth D v : ℝ) : ℂ) * ∫ t : ℝ, UI I v t * star (UI I' v t)).re := by
    rw [show Ftot = _ from funext hFtot_eq]
    rw [integral_finsetSum32 S_nd _ fun I hI => by
      have hall2 : ∀ s : Finset ι, (∀ I' ∈ s, Integrable (fun v =>
          (((jacSmooth D v : ℝ) : ℂ) * ∫ t : ℝ, UI I v t * star (UI I' v t)).re) volume) →
          Integrable (fun v => ∑ I' ∈ s,
            (((jacSmooth D v : ℝ) : ℂ) * ∫ t : ℝ, UI I v t * star (UI I' v t)).re) volume := by
        intro s; induction s using Finset.induction_on with
        | empty => intro _; simp
        | @insert a s ha ih =>
          intro hs; rw [show (fun v => ∑ I' ∈ insert a s, _) = fun v => _ + ∑ I' ∈ s, _ from funext fun v => Finset.sum_insert ha]
          exact (hs a (Finset.mem_insert_self _ _)).add (ih fun I' hI' => hs I' (Finset.mem_insert_of_mem hI'))
      exact hall2 S_nd fun I' hI' => Complex.reCLM.integrable_comp (hpair_int_v I hI I' hI')]
    refine Finset.sum_congr rfl fun I hI => ?_
    rw [integral_finsetSum32 S_nd (fun I' v => (((jacSmooth D v : ℝ) : ℂ) * ∫ t : ℝ, UI I v t * star (UI I' v t)).re)
      fun I' hI' => Complex.reCLM.integrable_comp (hpair_int_v I hI I' hI')]
    refine Finset.sum_congr rfl fun I' hI' => by
      change (∫ v : Space m, Complex.reCLM (((jacSmooth D v : ℝ) : ℂ) * ∫ t : ℝ, UI I v t * star (UI I' v t))) =
        Complex.reCLM (∫ v : Space m, ((jacSmooth D v : ℝ) : ℂ) * ∫ t : ℝ, UI I v t * star (UI I' v t))
      exact Complex.reCLM.integral_comp_comm (hpair_int_v I hI I' hI')
  rw [hint_expand]
  calc ∑ I ∈ S_nd, ∑ I' ∈ S_nd, (∫ v : Space m, ((jacSmooth D v : ℝ) : ℂ) * ∫ t : ℝ, UI I v t * star (UI I' v t)).re
      ≤ ∑ I ∈ S_nd, ∑ I' ∈ S_nd, ‖∫ v : Space m, ((jacSmooth D v : ℝ) : ℂ) * ∫ t : ℝ, UI I v t * star (UI I' v t)‖ :=
        Finset.sum_le_sum fun I _ => Finset.sum_le_sum fun I' _ => Complex.re_le_norm _
    _ ≤ ∑ I ∈ S_nd, ∑ I' ∈ S_nd, (C_osc * C_F * C_f ^ 2 * α I) *
          (α I' * (1 + euclidNorm32 (chartL32 D θ (P_idx I') - chartL32 D θ (P_idx I))) ^ (-((m : ℝ) / 2))) :=
        Finset.sum_le_sum fun I hI => Finset.sum_le_sum fun I' hI' => by
          simpa [mul_assoc] using hpair_bd I hI I' hI'
    _ ≤ ∑ I ∈ S_nd, (C_osc * C_F * C_f ^ 2 * α I) * (C_dyad * A * H₀) := by
        refine Finset.sum_le_sum fun I hI => ?_
        rw [← Finset.mul_sum]
        have hαI_nn : 0 ≤ α I := hα_nn I (hS_sub hI)
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (sq_nonneg _)) hαI_nn)
        have hsub_flt : S_nd ⊆ all.filter (fun k => euclidNorm32 (chartL32 D θ (P_idx k) - chartL32 D θ (P_idx I)) < T_rad) :=
          fun I' hI' => Finset.mem_filter.mpr ⟨hS_sub hI', hdist_T I hI I' hI'⟩
        refine (Finset.sum_le_sum_of_subset_of_nonneg hsub_flt (fun k hk _ =>
          mul_nonneg (hα_nn k (Finset.mem_filter.mp hk).1)
            (Real.rpow_nonneg (by dsimp only [euclidNorm32]; linarith [Real.sqrt_nonneg (‖(chartL32 D θ (P_idx k) - chartL32 D θ (P_idx I)).1‖ ^ 2 + (chartL32 D θ (P_idx k) - chartL32 D θ (P_idx I)).2 ^ 2)]) _))).trans ?_
        exact hnd_sum all (fun k => chartL32 D θ (P_idx k)) α (chartL32 D θ (P_idx I)) A H₀ T_rad hA hH0 hH0T hα_nn (hnd_hyp I hI)
    _ = C_nd * C_f ^ 2 * A * H₀ * ∑ I ∈ S_nd, α I := by
        rw [← Finset.sum_mul, ← Finset.mul_sum]; dsimp only [C_nd]; ring

end

end Step3Part2HD
end

section
open Finset MeasureTheory Set Classical Filter FourierTransform ZeroLossLocalSmoothing ZeroLossLocalSmoothing.Proofs
open scoped ENNReal ContDiff RealInnerProductSpace FourierTransform SchwartzMap

namespace Step3FullHD

noncomputable section

private def cubeIdxF {d : ℕ} (X : ℝ) (P : Param d) : (Fin d → ℤ) × ℤ :=
  (fun i => ⌊P.1 i / X⌋, ⌊P.2 / X⌋)

private def cubeAnchorF {d : ℕ} (Z : ℝ) (ν : (Fin d → ℤ) × ℤ) : Param d :=
  (WithLp.toLp 2 (fun i : Fin d => (ν.1 i : ℝ) * Z), (ν.2 : ℝ) * Z)

private def chartLF {d : ℕ} (D : ℝ) (θ : Space d) (P : Param d) : Param d :=
  ((1 / D) • orthProj θ P.1 + ((1 / D ^ (2 : ℕ)) * inner ℝ P.1 θ) • θ, piProj θ P)

private def euclidNormF {d : ℕ} (P : Param d) : ℝ :=
  Real.sqrt (‖P.1‖ ^ 2 + P.2 ^ 2)

private def consSpaceF (m : ℕ) (p : ℝ × Space m) : Space (m + 1) :=
  WithLp.toLp 2 (Fin.cons p.1 (fun i : Fin m => p.2 i))

private def capOmegaUF {m : ℕ} (D : ℝ) (U : Space (m + 1) ≃ₗᵢ[ℝ] Space (m + 1)) (v : Space m) :
    Space (m + 1) :=
  U (consSpaceF m (Real.sqrt (1 - ‖v‖ ^ 2 / D ^ 2), (1 / D) • v))

private def capBumpF (m : ℕ) : ContDiffBump (0 : Space m) :=
  ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩

private def capPhiSmoothF (m : ℕ) (x : Space m) : Space (m + 1) :=
  consSpaceF m (Real.sqrt (1 - (capBumpF m x) * ‖x‖ ^ 2), x)

private def capOmegaSmoothF {m : ℕ} (D : ℝ) (U : Space (m + 1) ≃ₗᵢ[ℝ] Space (m + 1)) (v : Space m) :
    Space (m + 1) :=
  U (capPhiSmoothF m (D⁻¹ • v))

private def paramBasisF (d : ℕ) (a : Fin (d + 1)) : Param d :=
  Fin.lastCases ((0 : Space d), (1 : ℝ)) (fun i => (EuclideanSpace.single i (1 : ℝ), (0 : ℝ))) a

private def paramCoordF (d : ℕ) (a : Fin (d + 1)) (P : Param d) : ℝ :=
  Fin.lastCases P.2 (fun i => P.1 i) a

private def flatSumF {d : ℕ} (S : Finset (Param d)) (a : Param d → ℂ)
    (φ : ℝ → ℂ) (b : Param d → Space d → ℂ)
    (z : Metric.sphere (0 : Space d) 1 × ℝ) : ℂ :=
  ∑ P ∈ S, a P * b P (z.1 : Space d) * φ (z.2 - piProj (z.1 : Space d) P)

/-! ### 1. Elementary Helpers: Cauchy-Schwarz on Finsets, `capOmegaSmoothF` Lower Bound, `ψ ∘ capOmegaSmoothF` Derivatives -/

private lemma norm_sum_sq_le_card_mul_sum_norm_sq {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    ‖∑ i ∈ s, f i‖ ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, ‖f i‖ ^ 2 := by
  have h1 : ‖∑ i ∈ s, f i‖ ≤ ∑ i ∈ s, ‖f i‖ := norm_sum_le s f
  have h2 : (∑ i ∈ s, ‖f i‖) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, ‖f i‖ ^ 2 := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) (fun i => ‖f i‖)
    simpa [Finset.sum_const, nsmul_eq_mul] using hcs
  have hsq : ‖∑ i ∈ s, f i‖ ^ 2 ≤ (∑ i ∈ s, ‖f i‖) ^ 2 := by
    nlinarith [norm_nonneg (∑ i ∈ s, f i), Finset.sum_nonneg (s := s) fun i _ => norm_nonneg (f i)]
  exact hsq.trans h2

/-- Global lower bound `‖v‖ / D ≤ ‖capOmegaSmoothF D U v - θ‖` for ALL `v : Space m`!
Consequently, `ψ θ (capOmegaSmoothF D U v) = 0` for ALL `v` with `2 < ‖v‖`! -/
private lemma capOmegaSmoothF_dist_ge {m : ℕ} {D : ℝ} (hD : 0 < D)
    (U : Space (m + 1) ≃ₗᵢ[ℝ] Space (m + 1)) (θ : Space (m + 1))
    (hU : U (EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ)) = θ) (v : Space m) :
    ‖v‖ / D ≤ ‖capOmegaSmoothF D U v - θ‖ := by
  have he0 : consSpaceF m (1, (0 : Space m)) = EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ) := by
    ext i; refine Fin.cases ?_ ?_ i <;> simp [consSpaceF]
  have hθ_eq : θ = U (consSpaceF m (1, (0 : Space m))) := by rw [he0, hU]
  have hsub : capOmegaSmoothF D U v - θ =
      U (consSpaceF m (Real.sqrt (1 - (capBumpF m (D⁻¹ • v)) * ‖D⁻¹ • v‖ ^ 2) - 1, D⁻¹ • v)) := by
    dsimp only [capOmegaSmoothF, capPhiSmoothF]
    conv_lhs => arg 2; rw [hθ_eq]
    rw [← map_sub]; congr 1; ext i; refine Fin.cases ?_ ?_ i <;> simp [consSpaceF]
  rw [hsub, U.norm_map]
  have hsq : (‖v‖ / D) ^ 2 ≤ ‖consSpaceF m (Real.sqrt (1 - (capBumpF m (D⁻¹ • v)) * ‖D⁻¹ • v‖ ^ 2) - 1, D⁻¹ • v)‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
    simp only [consSpaceF, Fin.cons_zero, Fin.cons_succ, Real.norm_eq_abs, sq_abs]
    have htail : ∑ x : Fin m, (D⁻¹ • v).ofLp x ^ 2 = ‖D⁻¹ • v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp_rw [Real.norm_eq_abs, sq_abs]
    rw [htail, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hD), inv_mul_eq_div]
    nlinarith [sq_nonneg (Real.sqrt (1 - (capBumpF m (D⁻¹ • v)) * ‖D⁻¹ • v‖ ^ 2) - 1)]
  exact (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp hsq

/-- Uniform `D`-independent derivative bound for `v ↦ ψ θ (capOmegaSmoothF D U v)` on `‖v‖ ≤ 3`! -/
private lemma psi_comp_capOmegaSmoothF_deriv_le {m : ℕ} (C_Φ C_cap : ℕ → ℝ)
    (hCΦ1 : ∀ k, 1 ≤ C_Φ k) (hCcap1 : ∀ k, 1 ≤ C_cap k)
    (hcap_cd : ∀ (D : ℝ) (U : Space (m + 1) ≃ₗᵢ[ℝ] Space (m + 1)), ContDiff ℝ (∞ : WithTop ℕ∞) (capOmegaSmoothF D U))
    (hcap_der : ∀ (D : ℝ), 100 ≤ D → ∀ (U : Space (m + 1) ≃ₗᵢ[ℝ] Space (m + 1)) (k : ℕ) (v : Space m),
      ‖v‖ ≤ 3 → ‖iteratedFDeriv ℝ k (capOmegaSmoothF D U) v‖ ≤ C_Φ k * D⁻¹ ^ k)
    (M : ℕ) :
    let B_cap := ∑ j ∈ Finset.range (M + 1), C_cap j
    let B_Φ := ∑ j ∈ Finset.range (M + 1), C_Φ j
    ∀ (D : ℝ), 100 ≤ D → ∀ (U : Space (m + 1) ≃ₗᵢ[ℝ] Space (m + 1))
      (ψ_θ : Space (m + 1) → ℝ),
      ContDiff ℝ (∞ : WithTop ℕ∞) ψ_θ →
      (∀ j ≤ M, ∀ u, ‖iteratedFDeriv ℝ j ψ_θ u‖ ≤ C_cap j * D ^ j) →
      ∀ k ≤ M, ∀ v : Space m, ‖v‖ ≤ 3 →
        ‖iteratedFDeriv ℝ k (fun w => ψ_θ (capOmegaSmoothF D U w)) v‖ ≤ (k.factorial : ℝ) * B_cap * B_Φ ^ k := by
  intro B_cap B_Φ D hD U ψ_θ hψ_cd hψ_der k hk v hv
  have hDpos : 0 < D := by linarith
  have hBΦ1 : 1 ≤ B_Φ :=
    (hCΦ1 0).trans (Finset.single_le_sum (fun j _ => le_trans zero_le_one (hCΦ1 j)) (Finset.mem_range.mpr (by omega)))
  let ψD : Space (m + 1) → ℝ := fun y => ψ_θ (D⁻¹ • y)
  let gD : Space m → Space (m + 1) := fun w => D • capOmegaSmoothF D U w
  have heq : (fun w => ψ_θ (capOmegaSmoothF D U w)) = ψD ∘ gD := by
    funext w; dsimp only [ψD, gD, Function.comp_apply]
    rw [smul_smul, inv_mul_cancel₀ hDpos.ne', one_smul]
  rw [heq]
  have hψD_cd : ContDiff ℝ (∞ : WithTop ℕ∞) ψD :=
    hψ_cd.comp ((contDiff_const (c := D⁻¹)).smul contDiff_id)
  have hgD_cd : ContDiff ℝ (∞ : WithTop ℕ∞) gD :=
    (contDiff_const (c := D)).smul (hcap_cd D U)
  have hψD_der : ∀ i ≤ k, ‖iteratedFDeriv ℝ i ψD (gD v)‖ ≤ B_cap := by
    intro i hi
    obtain ⟨Ld, hLd_def⟩ : ∃ Ld : Space (m + 1) →L[ℝ] Space (m + 1),
        Ld = D⁻¹ • ContinuousLinearMap.id ℝ (Space (m + 1)) := ⟨_, rfl⟩
    have hψD_eq : ψD = ψ_θ ∘ Ld := by funext y; rw [hLd_def]; rfl
    rw [hψD_eq, Ld.iteratedFDeriv_comp_right hψ_cd (gD v) (WithTop.coe_le_coe.mpr le_top)]
    have hLd_norm : ‖Ld‖ ≤ D⁻¹ := by
      rw [hLd_def]
      refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hDpos.le) fun x => ?_
      change ‖D⁻¹ • x‖ ≤ D⁻¹ * ‖x‖
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hDpos)]
    have hprod : ∏ _j : Fin i, ‖Ld‖ ≤ D⁻¹ ^ i := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact pow_le_pow_left₀ (norm_nonneg _) hLd_norm _
    calc ‖(iteratedFDeriv ℝ i ψ_θ (Ld (gD v))).compContinuousLinearMap (fun _ => Ld)‖
        ≤ ‖iteratedFDeriv ℝ i ψ_θ (Ld (gD v))‖ * ∏ _j : Fin i, ‖Ld‖ :=
          ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
      _ ≤ (C_cap i * D ^ i) * D⁻¹ ^ i :=
          mul_le_mul (hψ_der i (by omega) _) hprod (by positivity) (by have := hCcap1 i; positivity)
      _ = C_cap i := by rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ hDpos.ne', one_pow, mul_one]
      _ ≤ B_cap := Finset.single_le_sum (fun j _ => le_trans zero_le_one (hCcap1 j))
          (Finset.mem_range.mpr (by omega))
  have hgD_der : ∀ i, 1 ≤ i → i ≤ k → ‖iteratedFDeriv ℝ i gD v‖ ≤ B_Φ ^ i := by
    intro i hi1 hik
    rw [show gD = fun w => D • capOmegaSmoothF D U w from rfl,
      iteratedFDeriv_const_smul_apply' ((hcap_cd D U).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)),
      norm_smul, Real.norm_eq_abs, abs_of_pos hDpos]
    have h1 := hcap_der D hD U i v hv
    have hCΦ_le : C_Φ i ≤ B_Φ ^ i :=
      (Finset.single_le_sum (fun j _ => le_trans zero_le_one (hCΦ1 j)) (Finset.mem_range.mpr (by omega))).trans
        (le_self_pow₀ hBΦ1 (by omega))
    have hD_le : D * D⁻¹ ^ i ≤ 1 := by
      have hi_eq : D⁻¹ ^ i = D⁻¹ * D⁻¹ ^ (i - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hi1, pow_succ']
      rw [hi_eq, ← mul_assoc, mul_inv_cancel₀ hDpos.ne', one_mul]
      exact pow_le_one₀ (inv_nonneg.mpr hDpos.le) (inv_le_one_of_one_le₀ (by linarith))
    calc D * ‖iteratedFDeriv ℝ i (capOmegaSmoothF D U) v‖
        ≤ D * (C_Φ i * D⁻¹ ^ i) := mul_le_mul_of_nonneg_left h1 hDpos.le
      _ = C_Φ i * (D * D⁻¹ ^ i) := by ring
      _ ≤ B_Φ ^ i * 1 := mul_le_mul hCΦ_le hD_le (by positivity) (by positivity)
      _ = B_Φ ^ i := mul_one _
  exact norm_iteratedFDeriv_comp_le hψD_cd hgD_cd (WithTop.coe_le_coe.mpr (le_top : ((k : ℕ) : ℕ∞) ≤ ⊤)) v
    (C := B_cap) (D := B_Φ) hψD_der hgD_der

/-- For `I = (ν, n)` and `I' = (ν', n')` inside the same `X`-cube `ν_Q` (with `X = q_XZ * Z`, `|n|, |n'| ≤ N₀`,
`N₀ = Nat.ceil (100 * (m + 2) * X)`, `T_rad = (100 * (m + 2) * X) ^ 2`),
`euclidNormF (chartLF D θ (P_I' - P_I)) < T_rad`! -/
private lemma same_Xcube_chart_dist_lt_Trad {m : ℕ} {D Z X T_rad : ℝ}
    (hD : 10 ≤ D) (hZ : 1 ≤ Z) (hX : 10 ≤ X)
    {q_XZ : ℕ} (hq : 1 ≤ q_XZ) (hXZ : X = (q_XZ : ℝ) * Z)
    (hTrad : T_rad = (100 * ((m + 2 : ℕ) : ℝ) * X) ^ 2)
    (N₀ : ℕ) (hN0 : N₀ = Nat.ceil (100 * ((m + 2 : ℕ) : ℝ) * X))
    {θ : Space (m + 1)} (hθ : θ ∈ unitSphere (m + 1))
    {ν_Q ν ν' : (Fin (m + 1) → ℤ) × ℤ} {P P' : Param (m + 1)}
    (hPQ : cubeIdxF X P = ν_Q) (hPν : cubeIdxF Z P = ν)
    (hP'Q : cubeIdxF X P' = ν_Q) (hP'ν : cubeIdxF Z P' = ν')
    {n n' : ℤ} (hn : -(N₀ : ℤ) ≤ n ∧ n ≤ (N₀ : ℤ)) (hn' : -(N₀ : ℤ) ≤ n' ∧ n' ≤ (N₀ : ℤ)) :
    let P_I := cubeAnchorF Z ν + ((0 : Space (m + 1)), (n : ℝ))
    let P_I' := cubeAnchorF Z ν' + ((0 : Space (m + 1)), (n' : ℝ))
    euclidNormF (chartLF D θ P_I' - chartLF D θ P_I) < T_rad := by
  intro P_I P_I'
  have hθn : ‖θ‖ = 1 := by rwa [unitSphere, Metric.mem_sphere, dist_zero_right] at hθ
  have hZpos : 0 < Z := by linarith
  have hXpos : 0 < X := by linarith
  have hDpos : 0 < D := by linarith
  -- Every coordinate of `cubeAnchorF Z ν` and `cubeAnchorF Z ν'` is within `Z ≤ X` of `P` and `P'`,
  -- which lie in the same `X`-cube `ν_Q`, so each coordinate of `cubeAnchorF Z ν' - cubeAnchorF Z ν` has `|·| ≤ 2 * X`!
  have hZ_le_X : Z ≤ X := by
    have hq1 : (1 : ℝ) ≤ (q_XZ : ℝ) := by exact_mod_cast hq
    rw [hXZ]; nlinarith
  have hcoord_diff : ∀ i : Fin (m + 1), |(cubeAnchorF Z ν').1 i - (cubeAnchorF Z ν).1 i| ≤ 2 * X := by
    intro i
    change |(ν'.1 i : ℝ) * Z - (ν.1 i : ℝ) * Z| ≤ 2 * X
    have h1 : (ν.1 i : ℝ) * Z ≤ P.1 i ∧ P.1 i < ((ν.1 i : ℝ) + 1) * Z := by
      have hi : ⌊P.1 i / Z⌋ = ν.1 i := congrFun (congrArg Prod.fst hPν) i
      rw [← hi]; exact ⟨(le_div_iff₀ hZpos).mp (Int.floor_le _), (div_lt_iff₀ hZpos).mp (Int.lt_floor_add_one _)⟩
    have h2 : (ν'.1 i : ℝ) * Z ≤ P'.1 i ∧ P'.1 i < ((ν'.1 i : ℝ) + 1) * Z := by
      have hi : ⌊P'.1 i / Z⌋ = ν'.1 i := congrFun (congrArg Prod.fst hP'ν) i
      rw [← hi]; exact ⟨(le_div_iff₀ hZpos).mp (Int.floor_le _), (div_lt_iff₀ hZpos).mp (Int.lt_floor_add_one _)⟩
    have h3 : (ν_Q.1 i : ℝ) * X ≤ P.1 i ∧ P.1 i < ((ν_Q.1 i : ℝ) + 1) * X := by
      have hi : ⌊P.1 i / X⌋ = ν_Q.1 i := congrFun (congrArg Prod.fst hPQ) i
      rw [← hi]; exact ⟨(le_div_iff₀ hXpos).mp (Int.floor_le _), (div_lt_iff₀ hXpos).mp (Int.lt_floor_add_one _)⟩
    have h4 : (ν_Q.1 i : ℝ) * X ≤ P'.1 i ∧ P'.1 i < ((ν_Q.1 i : ℝ) + 1) * X := by
      have hi : ⌊P'.1 i / X⌋ = ν_Q.1 i := congrFun (congrArg Prod.fst hP'Q) i
      rw [← hi]; exact ⟨(le_div_iff₀ hXpos).mp (Int.floor_le _), (div_lt_iff₀ hXpos).mp (Int.lt_floor_add_one _)⟩
    rw [abs_le]; constructor <;> linarith
  have h2_diff : |(cubeAnchorF Z ν').2 - (cubeAnchorF Z ν).2| ≤ 2 * X := by
    change |(ν'.2 : ℝ) * Z - (ν.2 : ℝ) * Z| ≤ 2 * X
    have h1 : (ν.2 : ℝ) * Z ≤ P.2 ∧ P.2 < ((ν.2 : ℝ) + 1) * Z := by
      have hi : ⌊P.2 / Z⌋ = ν.2 := congrArg Prod.snd hPν
      rw [← hi]; exact ⟨(le_div_iff₀ hZpos).mp (Int.floor_le _), (div_lt_iff₀ hZpos).mp (Int.lt_floor_add_one _)⟩
    have h2 : (ν'.2 : ℝ) * Z ≤ P'.2 ∧ P'.2 < ((ν'.2 : ℝ) + 1) * Z := by
      have hi : ⌊P'.2 / Z⌋ = ν'.2 := congrArg Prod.snd hP'ν
      rw [← hi]; exact ⟨(le_div_iff₀ hZpos).mp (Int.floor_le _), (div_lt_iff₀ hZpos).mp (Int.lt_floor_add_one _)⟩
    have h3 : (ν_Q.2 : ℝ) * X ≤ P.2 ∧ P.2 < ((ν_Q.2 : ℝ) + 1) * X := by
      have hi : ⌊P.2 / X⌋ = ν_Q.2 := congrArg Prod.snd hPQ
      rw [← hi]; exact ⟨(le_div_iff₀ hXpos).mp (Int.floor_le _), (div_lt_iff₀ hXpos).mp (Int.lt_floor_add_one _)⟩
    have h4 : (ν_Q.2 : ℝ) * X ≤ P'.2 ∧ P'.2 < ((ν_Q.2 : ℝ) + 1) * X := by
      have hi : ⌊P'.2 / X⌋ = ν_Q.2 := congrArg Prod.snd hP'Q
      rw [← hi]; exact ⟨(le_div_iff₀ hXpos).mp (Int.floor_le _), (div_lt_iff₀ hXpos).mp (Int.lt_floor_add_one _)⟩
    rw [abs_le]; constructor <;> linarith
  have hnorm1 : ‖(P_I' - P_I).1‖ ≤ 2 * ((m + 1 : ℕ) : ℝ) * X := by
    have heq : (P_I' - P_I).1 = (cubeAnchorF Z ν').1 - (cubeAnchorF Z ν).1 := by
      dsimp only [P_I, P_I']; simp
    rw [heq]
    have hsq : ‖(cubeAnchorF Z ν').1 - (cubeAnchorF Z ν).1‖ ^ 2 ≤ (2 * ((m + 1 : ℕ) : ℝ) * X) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      calc ∑ i : Fin (m + 1), ‖((cubeAnchorF Z ν').1 - (cubeAnchorF Z ν).1) i‖ ^ 2
          ≤ ∑ _i : Fin (m + 1), (2 * X) ^ 2 := Finset.sum_le_sum fun i _ => by
            rw [Real.norm_eq_abs]; change |(cubeAnchorF Z ν').1 i - (cubeAnchorF Z ν).1 i| ^ 2 ≤ _
            exact sq_le_sq' (by linarith [abs_nonneg ((cubeAnchorF Z ν').1 i - (cubeAnchorF Z ν).1 i), hcoord_diff i]) (hcoord_diff i)
        _ = ((m + 1 : ℕ) : ℝ) * (2 * X) ^ 2 := by simp
        _ ≤ (2 * ((m + 1 : ℕ) : ℝ) * X) ^ 2 := by
            have hm1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
            nlinarith [sq_nonneg X]
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  have hN0_le : (N₀ : ℝ) ≤ 101 * ((m + 2 : ℕ) : ℝ) * X := by
    rw [hN0]
    have hlt := Nat.ceil_lt_add_one (show 0 ≤ 100 * ((m + 2 : ℕ) : ℝ) * X by positivity)
    have h1 : (1 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) * X := by
      have : (1 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos (m + 1)
      nlinarith
    linarith
  have hnorm2 : |(P_I' - P_I).2| ≤ 204 * ((m + 2 : ℕ) : ℝ) * X := by
    have heq : (P_I' - P_I).2 = ((cubeAnchorF Z ν').2 - (cubeAnchorF Z ν).2) + ((n' : ℝ) - (n : ℝ)) := by
      dsimp only [P_I, P_I']; simp; ring
    rw [heq]
    have hnn' : |(n' : ℝ) - (n : ℝ)| ≤ 2 * (N₀ : ℝ) := by
      have h1 : -(N₀ : ℝ) ≤ (n : ℝ) ∧ (n : ℝ) ≤ (N₀ : ℝ) := ⟨by exact_mod_cast hn.1, by exact_mod_cast hn.2⟩
      have h2 : -(N₀ : ℝ) ≤ (n' : ℝ) ∧ (n' : ℝ) ≤ (N₀ : ℝ) := ⟨by exact_mod_cast hn'.1, by exact_mod_cast hn'.2⟩
      rw [abs_le]; constructor <;> linarith
    have hm1 : (1 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos (m + 1)
    calc _ ≤ |(cubeAnchorF Z ν').2 - (cubeAnchorF Z ν).2| + |(n' : ℝ) - (n : ℝ)| := abs_add_le _ _
      _ ≤ 2 * X + 2 * (101 * ((m + 2 : ℕ) : ℝ) * X) := by linarith
      _ ≤ 204 * ((m + 2 : ℕ) : ℝ) * X := by nlinarith
  have hch_sub : chartLF D θ P_I' - chartLF D θ P_I = chartLF D θ (P_I' - P_I) := by
    refine Prod.ext ?_ ?_
    · simp only [chartLF, Prod.fst_sub]
      have horth : orthProj θ (P_I'.1 - P_I.1) = orthProj θ P_I'.1 - orthProj θ P_I.1 := by
        unfold orthProj; rw [inner_sub_left, sub_smul]; abel
      rw [horth, smul_sub, inner_sub_left, mul_sub, sub_smul]; abel
    · simp only [chartLF, Prod.snd_sub]; unfold piProj; rw [Prod.fst_sub, Prod.snd_sub, inner_sub_left]; ring
  rw [hch_sub]
  have hQ1 : ‖(chartLF D θ (P_I' - P_I)).1‖ ≤ 3 * ‖(P_I' - P_I).1‖ := by
    dsimp only [chartLF]
    have horth : ‖orthProj θ (P_I' - P_I).1‖ ≤ 2 * ‖(P_I' - P_I).1‖ := by
      unfold orthProj
      calc _ ≤ ‖(P_I' - P_I).1‖ + ‖inner ℝ (P_I' - P_I).1 θ • θ‖ := norm_sub_le _ _
        _ ≤ ‖(P_I' - P_I).1‖ + ‖(P_I' - P_I).1‖ * ‖θ‖ * ‖θ‖ := by
            rw [norm_smul, Real.norm_eq_abs]; gcongr; exact abs_real_inner_le_norm _ _
        _ = 2 * ‖(P_I' - P_I).1‖ := by rw [hθn]; ring
    have hD1 : 1 / D ≤ 1 := (div_le_one hDpos).mpr (by linarith)
    have hD2 : 1 / D ^ (2 : ℕ) ≤ 1 := (div_le_one (pow_pos hDpos 2)).mpr (by nlinarith)
    calc ‖(1 / D) • orthProj θ (P_I' - P_I).1 + ((1 / D ^ (2 : ℕ)) * inner ℝ (P_I' - P_I).1 θ) • θ‖
        ≤ (1 / D) * ‖orthProj θ (P_I' - P_I).1‖ + (1 / D ^ (2 : ℕ)) * |inner ℝ (P_I' - P_I).1 θ| * ‖θ‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hDpos),
            Real.norm_eq_abs, abs_mul, abs_of_pos (one_div_pos.mpr (pow_pos hDpos 2))]
      _ ≤ 1 * (2 * ‖(P_I' - P_I).1‖) + 1 * (‖(P_I' - P_I).1‖ * 1) * 1 := by
          rw [hθn, mul_one, mul_one]
          exact add_le_add (mul_le_mul hD1 horth (norm_nonneg _) zero_le_one)
            (mul_le_mul hD2 (by simpa [hθn] using abs_real_inner_le_norm (P_I' - P_I).1 θ) (abs_nonneg _) zero_le_one)
      _ = 3 * ‖(P_I' - P_I).1‖ := by ring
  have hQ2 : |(chartLF D θ (P_I' - P_I)).2| ≤ 206 * ((m + 2 : ℕ) : ℝ) * X := by
    dsimp only [chartLF]; unfold piProj
    have hm12 : ((m + 1 : ℕ) : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ (m + 1)
    calc |(P_I' - P_I).2 + inner ℝ (P_I' - P_I).1 θ|
        ≤ |(P_I' - P_I).2| + ‖(P_I' - P_I).1‖ * ‖θ‖ := (abs_add_le _ _).trans (by gcongr; exact abs_real_inner_le_norm _ _)
      _ ≤ 204 * ((m + 2 : ℕ) : ℝ) * X + 2 * ((m + 1 : ℕ) : ℝ) * X * 1 := by rw [hθn]; gcongr
      _ ≤ 206 * ((m + 2 : ℕ) : ℝ) * X := by nlinarith
  unfold euclidNormF
  rw [hTrad]
  have hle_sum : Real.sqrt (‖(chartLF D θ (P_I' - P_I)).1‖ ^ 2 + (chartLF D θ (P_I' - P_I)).2 ^ 2) ≤
      ‖(chartLF D θ (P_I' - P_I)).1‖ + |(chartLF D θ (P_I' - P_I)).2| := by
    refine (Real.sqrt_le_left (by positivity)).mpr ?_
    rw [← sq_abs (chartLF D θ (P_I' - P_I)).2]
    nlinarith [norm_nonneg (chartLF D θ (P_I' - P_I)).1, abs_nonneg (chartLF D θ (P_I' - P_I)).2]
  have hm12 : ((m + 1 : ℕ) : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ (m + 1)
  have hS_le : ‖(chartLF D θ (P_I' - P_I)).1‖ + |(chartLF D θ (P_I' - P_I)).2| ≤ 220 * ((m + 2 : ℕ) : ℝ) * X := by
    nlinarith
  have hbig : 220 * ((m + 2 : ℕ) : ℝ) * X < (100 * ((m + 2 : ℕ) : ℝ) * X) ^ 2 := by
    have hm2 : (2 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ m + 2 by omega)
    have hZbig : (20 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) * X := by nlinarith
    nlinarith
  linarith

/-! ### 2. Step 3 Core Pointwise Decomposition & Four-Piece `L^2` Bound (`step3_l2_removed_hd`) -/

private lemma lintegral_finsetSumF {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (f : ι → α → ℝ≥0∞) (hf : ∀ i ∈ s, Measurable (f i)) :
    ∫⁻ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫⁻ x, f i x ∂μ := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have heq : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x :=
      funext fun x => Finset.sum_insert ha
    rw [heq, lintegral_add_left (hf a (Finset.mem_insert_self _ _)), Finset.sum_insert ha,
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

private lemma integral_finsetSumF {α E ι : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (s : Finset ι) (f : ι → α → E) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  have hall : ∀ t : Finset ι, (∀ i ∈ t, Integrable (f i) μ) → Integrable (fun x => ∑ i ∈ t, f i x) μ := by
    intro t; induction t using Finset.induction_on with
    | empty => intro _; simp
    | @insert a t ha ih =>
      intro ht; rw [show (fun x => ∑ i ∈ insert a t, f i x) = fun x => f a x + ∑ i ∈ t, f i x from funext fun x => Finset.sum_insert ha]
      exact (ht a (Finset.mem_insert_self _ _)).add (ih fun i hi => ht i (Finset.mem_insert_of_mem hi))
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have heq : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x :=
      funext fun x => Finset.sum_insert ha
    rw [heq, integral_add (hf a (Finset.mem_insert_self _ _))
      (hall s fun i hi => hf i (Finset.mem_insert_of_mem hi)), Finset.sum_insert ha,
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

/-- **Step 3 Term 1+2+3+4 Unified `L^2` Bound for a Single Fixed `X`-Cube `Q_T` and Cap `θ`**,
assuming the 4-piece decomposition `F_θ (capOmegaUF D U v, t) = P1 + P2 + P3 + P4` with
Young-integrable Pieces 2 & 3 and non-dense wavepacket family `ftilde` for Term 4! -/
private lemma step3_four_piece_combine {m : ℕ} {D : ℝ} (hD : 100 ≤ D)
    {F_θ P1 P2 P3 P4 : Space m → ℝ → ℂ}
    (hdecomp : ∀ v : Space m, ‖v‖ < 3 → ∀ t : ℝ, F_θ v t = P1 v t + P2 v t + P3 v t + P4 v t)
    {B1 B2 B3 B4 : ℝ} (hB1 : 0 ≤ B1) (hB2 : 0 ≤ B2) (hB3 : 0 ≤ B3) (hB4 : 0 ≤ B4)
    (h1 : ∫⁻ v in {w : Space m | ‖w‖ < 3}, ENNReal.ofReal (1 / Real.sqrt (1 - ‖v‖ ^ 2 / D ^ 2)) *
      ∫⁻ t : ℝ, ENNReal.ofReal (‖P1 v t‖ ^ 2) ≤ ENNReal.ofReal B1)
    (h2 : ∫⁻ v in {w : Space m | ‖w‖ < 3}, ENNReal.ofReal (1 / Real.sqrt (1 - ‖v‖ ^ 2 / D ^ 2)) *
      ∫⁻ t : ℝ, ENNReal.ofReal (‖P2 v t‖ ^ 2) ≤ ENNReal.ofReal B2)
    (h3 : ∫⁻ v in {w : Space m | ‖w‖ < 3}, ENNReal.ofReal (1 / Real.sqrt (1 - ‖v‖ ^ 2 / D ^ 2)) *
      ∫⁻ t : ℝ, ENNReal.ofReal (‖P3 v t‖ ^ 2) ≤ ENNReal.ofReal B3)
    (h4 : ∫⁻ v in {w : Space m | ‖w‖ < 3}, ENNReal.ofReal (1 / Real.sqrt (1 - ‖v‖ ^ 2 / D ^ 2)) *
      ∫⁻ t : ℝ, ENNReal.ofReal (‖P4 v t‖ ^ 2) ≤ ENNReal.ofReal B4)
    (hm1 : Measurable (fun v => ENNReal.ofReal (1 / Real.sqrt (1 - ‖v‖ ^ 2 / D ^ 2)) * ∫⁻ t : ℝ, ENNReal.ofReal (‖P1 v t‖ ^ 2)))
    (hm2 : Measurable (fun v => ENNReal.ofReal (1 / Real.sqrt (1 - ‖v‖ ^ 2 / D ^ 2)) * ∫⁻ t : ℝ, ENNReal.ofReal (‖P2 v t‖ ^ 2)))
    (hm3 : Measurable (fun v => ENNReal.ofReal (1 / Real.sqrt (1 - ‖v‖ ^ 2 / D ^ 2)) * ∫⁻ t : ℝ, ENNReal.ofReal (‖P3 v t‖ ^ 2)))
    (hm4 : Measurable (fun v => ENNReal.ofReal (1 / Real.sqrt (1 - ‖v‖ ^ 2 / D ^ 2)) * ∫⁻ t : ℝ, ENNReal.ofReal (‖P4 v t‖ ^ 2)))
    (hmt1 : ∀ v, Measurable (fun t => ENNReal.ofReal (‖P1 v t‖ ^ 2)))
    (hmt2 : ∀ v, Measurable (fun t => ENNReal.ofReal (‖P2 v t‖ ^ 2)))
    (hmt3 : ∀ v, Measurable (fun t => ENNReal.ofReal (‖P3 v t‖ ^ 2)))
    (hmt4 : ∀ v, Measurable (fun t => ENNReal.ofReal (‖P4 v t‖ ^ 2))) :
    ∫⁻ v in {w : Space m | ‖w‖ < 3}, ENNReal.ofReal (1 / Real.sqrt (1 - ‖v‖ ^ 2 / D ^ 2)) *
      ∫⁻ t : ℝ, ENNReal.ofReal (‖F_θ v t‖ ^ 2) ≤
      ENNReal.ofReal (4 * (B1 + B2 + B3 + B4)) := by
  have h4pt : ∀ a b c d : ℂ, ‖a + b + c + d‖ ^ 2 ≤ 4 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2 + ‖d‖ ^ 2) := fun a b c d => by
    have htr : ‖a + b + c + d‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ := by
      calc _ ≤ ‖a + b + c‖ + ‖d‖ := norm_add_le _ _
        _ ≤ ‖a + b‖ + ‖c‖ + ‖d‖ := add_le_add_left (norm_add_le _ _) _
        _ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ := add_le_add_left (add_le_add_left (norm_add_le _ _) _) _
    have hsq : (‖a‖ + ‖b‖ + ‖c‖ + ‖d‖) ^ 2 ≤ 4 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2 + ‖d‖ ^ 2) := by
      nlinarith [sq_nonneg (‖a‖ - ‖b‖), sq_nonneg (‖a‖ - ‖c‖), sq_nonneg (‖a‖ - ‖d‖),
        sq_nonneg (‖b‖ - ‖c‖), sq_nonneg (‖b‖ - ‖d‖), sq_nonneg (‖c‖ - ‖d‖)]
    exact (sq_le_sq' (by linarith [norm_nonneg (a + b + c + d), norm_nonneg a, norm_nonneg b, norm_nonneg c, norm_nonneg d]) htr).trans hsq
  have hinner : ∀ v : Space m, ‖v‖ < 3 →
      ENNReal.ofReal (1 / Real.sqrt (1 - ‖v‖ ^ 2 / D ^ 2)) * ∫⁻ t : ℝ, ENNReal.ofReal (‖F_θ v t‖ ^ 2) ≤
      ENNReal.ofReal 4 *
        ((ENNReal.ofReal (1 / Real.sqrt (1 - ‖v‖ ^ 2 / D ^ 2)) * (∫⁻ t : ℝ, ENNReal.ofReal (‖P1 v t‖ ^ 2))) +
         (ENNReal.ofReal (1 / Real.sqrt (1 - ‖v‖ ^ 2 / D ^ 2)) * (∫⁻ t : ℝ, ENNReal.ofReal (‖P2 v t‖ ^ 2))) +
         (ENNReal.ofReal (1 / Real.sqrt (1 - ‖v‖ ^ 2 / D ^ 2)) * (∫⁻ t : ℝ, ENNReal.ofReal (‖P3 v t‖ ^ 2))) +
         (ENNReal.ofReal (1 / Real.sqrt (1 - ‖v‖ ^ 2 / D ^ 2)) * (∫⁻ t : ℝ, ENNReal.ofReal (‖P4 v t‖ ^ 2)))) := by
    intro v hv
    have hpt : ∫⁻ t : ℝ, ENNReal.ofReal (‖F_θ v t‖ ^ 2) ≤
        ENNReal.ofReal 4 * ((∫⁻ t : ℝ, ENNReal.ofReal (‖P1 v t‖ ^ 2)) +
          (∫⁻ t : ℝ, ENNReal.ofReal (‖P2 v t‖ ^ 2)) +
          (∫⁻ t : ℝ, ENNReal.ofReal (‖P3 v t‖ ^ 2)) +
          (∫⁻ t : ℝ, ENNReal.ofReal (‖P4 v t‖ ^ 2))) := by
      have hm1234 : Measurable (fun t => ENNReal.ofReal (‖P1 v t‖ ^ 2) + ENNReal.ofReal (‖P2 v t‖ ^ 2) +
          ENNReal.ofReal (‖P3 v t‖ ^ 2) + ENNReal.ofReal (‖P4 v t‖ ^ 2)) :=
        (((hmt1 v).add (hmt2 v)).add (hmt3 v)).add (hmt4 v)
      calc ∫⁻ t : ℝ, ENNReal.ofReal (‖F_θ v t‖ ^ 2)
          ≤ ∫⁻ t : ℝ, ENNReal.ofReal 4 * (ENNReal.ofReal (‖P1 v t‖ ^ 2) + ENNReal.ofReal (‖P2 v t‖ ^ 2) +
              ENNReal.ofReal (‖P3 v t‖ ^ 2) + ENNReal.ofReal (‖P4 v t‖ ^ 2)) := by
            refine lintegral_mono fun t => ?_
            rw [hdecomp v hv t]
            refine (ENNReal.ofReal_le_ofReal (h4pt _ _ _ _)).trans (le_of_eq ?_)
            rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_add (by positivity) (sq_nonneg _),
              ENNReal.ofReal_add (by positivity) (sq_nonneg _), ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
        _ = ENNReal.ofReal 4 * ∫⁻ t : ℝ, (ENNReal.ofReal (‖P1 v t‖ ^ 2) + ENNReal.ofReal (‖P2 v t‖ ^ 2) +
              ENNReal.ofReal (‖P3 v t‖ ^ 2) + ENNReal.ofReal (‖P4 v t‖ ^ 2)) :=
            lintegral_const_mul _ hm1234
        _ = _ := by
            congr 1
            rw [lintegral_add_right _ (hmt4 v), lintegral_add_right _ (hmt3 v), lintegral_add_right _ (hmt2 v)]
    calc _ ≤ ENNReal.ofReal (1 / Real.sqrt (1 - ‖v‖ ^ 2 / D ^ 2)) *
            (ENNReal.ofReal 4 * ((∫⁻ t : ℝ, ENNReal.ofReal (‖P1 v t‖ ^ 2)) +
              (∫⁻ t : ℝ, ENNReal.ofReal (‖P2 v t‖ ^ 2)) +
              (∫⁻ t : ℝ, ENNReal.ofReal (‖P3 v t‖ ^ 2)) +
              (∫⁻ t : ℝ, ENNReal.ofReal (‖P4 v t‖ ^ 2)))) := mul_le_mul_right hpt _
      _ = _ := by ring
  calc ∫⁻ v in {w : Space m | ‖w‖ < 3}, ENNReal.ofReal (1 / Real.sqrt (1 - ‖v‖ ^ 2 / D ^ 2)) *
        ∫⁻ t : ℝ, ENNReal.ofReal (‖F_θ v t‖ ^ 2)
      ≤ ∫⁻ v in {w : Space m | ‖w‖ < 3}, ENNReal.ofReal 4 *
          ((ENNReal.ofReal (1 / Real.sqrt (1 - ‖v‖ ^ 2 / D ^ 2)) * (∫⁻ t : ℝ, ENNReal.ofReal (‖P1 v t‖ ^ 2))) +
           (ENNReal.ofReal (1 / Real.sqrt (1 - ‖v‖ ^ 2 / D ^ 2)) * (∫⁻ t : ℝ, ENNReal.ofReal (‖P2 v t‖ ^ 2))) +
           (ENNReal.ofReal (1 / Real.sqrt (1 - ‖v‖ ^ 2 / D ^ 2)) * (∫⁻ t : ℝ, ENNReal.ofReal (‖P3 v t‖ ^ 2))) +
           (ENNReal.ofReal (1 / Real.sqrt (1 - ‖v‖ ^ 2 / D ^ 2)) * (∫⁻ t : ℝ, ENNReal.ofReal (‖P4 v t‖ ^ 2)))) :=
        setLIntegral_mono' (isOpen_lt continuous_norm continuous_const).measurableSet hinner
    _ = ENNReal.ofReal 4 *
          ((∫⁻ v in {w : Space m | ‖w‖ < 3}, ENNReal.ofReal (1 / Real.sqrt (1 - ‖v‖ ^ 2 / D ^ 2)) * ∫⁻ t : ℝ, ENNReal.ofReal (‖P1 v t‖ ^ 2)) +
           (∫⁻ v in {w : Space m | ‖w‖ < 3}, ENNReal.ofReal (1 / Real.sqrt (1 - ‖v‖ ^ 2 / D ^ 2)) * ∫⁻ t : ℝ, ENNReal.ofReal (‖P2 v t‖ ^ 2)) +
           (∫⁻ v in {w : Space m | ‖w‖ < 3}, ENNReal.ofReal (1 / Real.sqrt (1 - ‖v‖ ^ 2 / D ^ 2)) * ∫⁻ t : ℝ, ENNReal.ofReal (‖P3 v t‖ ^ 2)) +
           (∫⁻ v in {w : Space m | ‖w‖ < 3}, ENNReal.ofReal (1 / Real.sqrt (1 - ‖v‖ ^ 2 / D ^ 2)) * ∫⁻ t : ℝ, ENNReal.ofReal (‖P4 v t‖ ^ 2))) := by
        rw [lintegral_const_mul' (ENNReal.ofReal 4) _ ENNReal.ofReal_ne_top,
          lintegral_add_right _ hm4, lintegral_add_right _ hm3, lintegral_add_right _ hm2]
    _ ≤ ENNReal.ofReal 4 * (ENNReal.ofReal B1 + ENNReal.ofReal B2 + ENNReal.ofReal B3 + ENNReal.ofReal B4) :=
        mul_le_mul_right (add_le_add (add_le_add (add_le_add h1 h2) h3) h4) _
    _ = ENNReal.ofReal (4 * (B1 + B2 + B3 + B4)) := by
        rw [← ENNReal.ofReal_add hB1 hB2, ← ENNReal.ofReal_add (by linarith) hB3,
          ← ENNReal.ofReal_add (by linarith) hB4, ← ENNReal.ofReal_mul (by norm_num)]

/-- Pointwise cap Cauchy-Schwarz + spherical cap integral reduction for Step 3:
for ANY `X`-cube `Q_T` and mask `1 - m_next`,
`∫⁻ z, ‖flatSum Q_T a φ_base (b_prev * (1 - m_next)) z‖^2 ≤ 5^{m+1} * D^{-m} * ∑_{θ ∈ Θ} ∫_{‖v‖<3} jac(v) ∫_t ‖F_θ(v, t)‖^2`! -/
private lemma step3_cap_reduction {m : ℕ} {D : ℝ} (hD : 10 ≤ D)
    (Θ : Finset (Space (m + 1))) (ψ : Space (m + 1) → Space (m + 1) → ℝ)
    (hΘ_card : ∀ u : Space (m + 1), (Θ.filter (fun θ => ‖u - θ‖ ≤ 2 / D)).card ≤ 5 ^ (m + 1))
    (hψ_cont : ∀ θ ∈ Θ, Continuous (ψ θ))
    (hψ_supp : ∀ θ ∈ Θ, ∀ u, ψ θ u ≠ 0 → ‖u - θ‖ ≤ 2 / D)
    (hψ_sum1 : ∀ u ∈ unitSphere (m + 1), ∑ θ ∈ Θ, ψ θ u = 1)
    (U_of : Space (m + 1) → (Space (m + 1) ≃ₗᵢ[ℝ] Space (m + 1)))
    (hcap_int : ∀ θ ∈ Θ, ∀ (f : Space (m + 1) → ℝ≥0∞), Measurable f →
      (∀ u : Space (m + 1), ‖u‖ = 1 → f u ≠ 0 → ‖u - θ‖ ≤ 2 / D) →
      (∫⁻ u : Metric.sphere (0 : Space (m + 1)) 1, f (u : Space (m + 1))
          ∂(volume : Measure (Space (m + 1))).toSphere) =
        ENNReal.ofReal (1 / D ^ m) *
          ∫⁻ v in {v : Space m | ‖v‖ < 3},
            f (capOmegaUF D (U_of θ) v) *
              ENNReal.ofReal (1 / Real.sqrt (1 - ‖v‖ ^ 2 / D ^ 2)))
    (Q_T : Finset (Param (m + 1))) (a : Param (m + 1) → ℂ)
    (φ_base : SchwartzMap ℝ ℂ) (b_prev : Param (m + 1) → Space (m + 1) → ℂ)
    (hb_cont : ∀ P ∈ Q_T, Continuous (b_prev P))
    (Γ : Space (m + 1) → Param (m + 1) → ℂ) :
    let m_next : Param (m + 1) → Space (m + 1) → ℂ := fun P u =>
      ∑ θ ∈ Θ, ((ψ θ u : ℝ) : ℂ) * Γ θ (chartLF D θ P)
    let F_θ : Space (m + 1) → Space (m + 1) → ℝ → ℂ := fun θ u t =>
      ((ψ θ u : ℝ) : ℂ) * ∑ P ∈ Q_T, a P * b_prev P u * ((1 : ℂ) - Γ θ (chartLF D θ P)) * φ_base (t - piProj u P)
    ∫⁻ z, ENNReal.ofReal (‖flatSumF Q_T a (fun t => φ_base t) (fun P u => b_prev P u * (1 - m_next P u)) z‖ ^ 2)
        ∂((volume : Measure (Space (m + 1))).toSphere.prod volume) ≤
      ENNReal.ofReal ((5 : ℝ) ^ (m + 1) * D⁻¹ ^ m) * ∑ θ ∈ Θ,
        ∫⁻ v in {w : Space m | ‖w‖ < 3},
          ENNReal.ofReal (1 / Real.sqrt (1 - ‖v‖ ^ 2 / D ^ 2)) *
            ∫⁻ t : ℝ, ENNReal.ofReal (‖F_θ θ (capOmegaUF D (U_of θ) v) t‖ ^ 2) := by
  intro m_next F_θ
  have hDpos : 0 < D := by linarith
  -- Pointwise identity on `z = (u, t)` with `u ∈ 𝕊^m`: `flatSum = ∑ θ ∈ near(u), F_θ θ u t`!
  have hpt : ∀ z : Metric.sphere (0 : Space (m + 1)) 1 × ℝ,
      ‖flatSumF Q_T a (fun t => φ_base t) (fun P u => b_prev P u * (1 - m_next P u)) z‖ ^ 2 ≤
      (5 : ℝ) ^ (m + 1) * ∑ θ ∈ Θ, ‖F_θ θ (z.1 : Space (m + 1)) z.2‖ ^ 2 := by
    intro z
    have hu_sph : (z.1 : Space (m + 1)) ∈ unitSphere (m + 1) := z.1.2
    have hsum1_c : (∑ θ ∈ Θ, ((ψ θ (z.1 : Space (m + 1)) : ℝ) : ℂ)) = 1 := by
      rw [← Complex.ofReal_sum, hψ_sum1 _ hu_sph, Complex.ofReal_one]
    have hrew : flatSumF Q_T a (fun t => φ_base t) (fun P u => b_prev P u * (1 - m_next P u)) z =
        ∑ θ ∈ Θ.filter (fun θ => ‖(z.1 : Space (m + 1)) - θ‖ ≤ 2 / D), F_θ θ (z.1 : Space (m + 1)) z.2 := by
      have h1 : flatSumF Q_T a (fun t => φ_base t) (fun P u => b_prev P u * (1 - m_next P u)) z =
          ∑ θ ∈ Θ, F_θ θ (z.1 : Space (m + 1)) z.2 := by
        dsimp only [flatSumF, F_θ, m_next]
        have hP : ∀ P ∈ Q_T, a P * (b_prev P (z.1 : Space (m + 1)) *
            (1 - ∑ θ ∈ Θ, ((ψ θ (z.1 : Space (m + 1)) : ℝ) : ℂ) * Γ θ (chartLF D θ P))) *
            φ_base (z.2 - piProj (z.1 : Space (m + 1)) P) =
            ∑ θ ∈ Θ, ((ψ θ (z.1 : Space (m + 1)) : ℝ) : ℂ) *
              (a P * b_prev P (z.1 : Space (m + 1)) * (1 - Γ θ (chartLF D θ P)) *
                φ_base (z.2 - piProj (z.1 : Space (m + 1)) P)) := by
          intro P _
          have h1sub : (1 : ℂ) - ∑ θ ∈ Θ, ((ψ θ (z.1 : Space (m + 1)) : ℝ) : ℂ) * Γ θ (chartLF D θ P) =
              ∑ θ ∈ Θ, ((ψ θ (z.1 : Space (m + 1)) : ℝ) : ℂ) * (1 - Γ θ (chartLF D θ P)) := by
            calc (1 : ℂ) - ∑ θ ∈ Θ, ((ψ θ (z.1 : Space (m + 1)) : ℝ) : ℂ) * Γ θ (chartLF D θ P)
                = (∑ θ ∈ Θ, ((ψ θ (z.1 : Space (m + 1)) : ℝ) : ℂ)) -
                    ∑ θ ∈ Θ, ((ψ θ (z.1 : Space (m + 1)) : ℝ) : ℂ) * Γ θ (chartLF D θ P) := by rw [hsum1_c]
              _ = ∑ θ ∈ Θ, (((ψ θ (z.1 : Space (m + 1)) : ℝ) : ℂ) -
                    ((ψ θ (z.1 : Space (m + 1)) : ℝ) : ℂ) * Γ θ (chartLF D θ P)) := (Finset.sum_sub_distrib _ _).symm
              _ = ∑ θ ∈ Θ, ((ψ θ (z.1 : Space (m + 1)) : ℝ) : ℂ) * (1 - Γ θ (chartLF D θ P)) :=
                    Finset.sum_congr rfl fun θ _ => by ring
          rw [h1sub, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun θ _ => by ring
        rw [Finset.sum_congr rfl hP, Finset.sum_comm]
        refine Finset.sum_congr rfl fun θ _ => (Finset.mul_sum _ _ _).symm
      rw [h1]
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun θ hθ hnot => ?_
      have hψ0 : ψ θ (z.1 : Space (m + 1)) = 0 := by
        by_contra hne; exact hnot (Finset.mem_filter.mpr ⟨hθ, hψ_supp θ hθ _ hne⟩)
      simp [F_θ, hψ0]
    rw [hrew]
    refine (norm_sum_sq_le_card_mul_sum_norm_sq _ _).trans ?_
    have hcard : ((Θ.filter (fun θ => ‖(z.1 : Space (m + 1)) - θ‖ ≤ 2 / D)).card : ℝ) ≤ (5 : ℝ) ^ (m + 1) := by
      exact_mod_cast hΘ_card (z.1 : Space (m + 1))
    refine mul_le_mul hcard (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun _ _ _ => sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
  have hcont_F : ∀ θ ∈ Θ, Continuous (fun p : Space (m + 1) × ℝ => ‖F_θ θ p.1 p.2‖ ^ 2) := fun θ hθ => by
    have hsum_aux : ∀ S : Finset (Param (m + 1)), (∀ P ∈ S, Continuous (b_prev P)) →
        Continuous (fun p : Space (m + 1) × ℝ => ∑ P ∈ S,
          a P * b_prev P p.1 * ((1 : ℂ) - Γ θ (chartLF D θ P)) * φ_base (p.2 - piProj p.1 P)) := by
      intro S; induction S using Finset.induction_on with
      | empty => intro _; simp [continuous_const]
      | @insert P₀ S hP₀ ih =>
        intro hS
        have hadd : (fun p : Space (m + 1) × ℝ => ∑ P ∈ insert P₀ S,
            a P * b_prev P p.1 * ((1 : ℂ) - Γ θ (chartLF D θ P)) * φ_base (p.2 - piProj p.1 P)) =
            fun p => a P₀ * b_prev P₀ p.1 * ((1 : ℂ) - Γ θ (chartLF D θ P₀)) * φ_base (p.2 - piProj p.1 P₀) +
              ∑ P ∈ S, a P * b_prev P p.1 * ((1 : ℂ) - Γ θ (chartLF D θ P)) * φ_base (p.2 - piProj p.1 P) :=
          funext fun p => Finset.sum_insert hP₀
        rw [hadd]
        refine (((continuous_const.mul ((hS P₀ (Finset.mem_insert_self _ _)).comp continuous_fst)).mul continuous_const).mul
          (φ_base.continuous.comp (continuous_snd.sub (continuous_const.add (continuous_const.inner continuous_fst))))).add
          (ih fun P hP => hS P (Finset.mem_insert_of_mem hP))
    have hsum_c := hsum_aux Q_T hb_cont
    exact (((Complex.continuous_ofReal.comp ((hψ_cont θ hθ).comp continuous_fst)).mul hsum_c).norm).pow 2
  have h1 : ∫⁻ z, ENNReal.ofReal (‖flatSumF Q_T a (fun t => φ_base t) (fun P u => b_prev P u * (1 - m_next P u)) z‖ ^ 2)
        ∂((volume : Measure (Space (m + 1))).toSphere.prod volume) ≤
      ENNReal.ofReal ((5 : ℝ) ^ (m + 1)) * ∑ θ ∈ Θ,
        ∫⁻ u : Metric.sphere (0 : Space (m + 1)) 1,
          (∫⁻ t : ℝ, ENNReal.ofReal (‖F_θ θ (u : Space (m + 1)) t‖ ^ 2))
          ∂(volume : Measure (Space (m + 1))).toSphere := by
    have hmeas_z : ∀ θ ∈ Θ, Measurable (fun z : Metric.sphere (0 : Space (m + 1)) 1 × ℝ =>
        ENNReal.ofReal (‖F_θ θ (z.1 : Space (m + 1)) z.2‖ ^ 2)) := fun θ hθ =>
      ((hcont_F θ hθ).comp ((continuous_subtypeVal.comp continuous_fst).prodMk continuous_snd)).measurable.ennreal_ofReal
    calc _ ≤ ∫⁻ z, ENNReal.ofReal ((5 : ℝ) ^ (m + 1)) *
            ∑ θ ∈ Θ, ENNReal.ofReal (‖F_θ θ (z.1 : Space (m + 1)) z.2‖ ^ 2)
          ∂((volume : Measure (Space (m + 1))).toSphere.prod volume) := by
          refine lintegral_mono fun z => (ENNReal.ofReal_le_ofReal (hpt z)).trans (le_of_eq ?_)
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _]
      _ = ENNReal.ofReal ((5 : ℝ) ^ (m + 1)) * ∑ θ ∈ Θ,
            ∫⁻ z, ENNReal.ofReal (‖F_θ θ (z.1 : Space (m + 1)) z.2‖ ^ 2)
            ∂((volume : Measure (Space (m + 1))).toSphere.prod volume) := by
          rw [lintegral_const_mul _ (Finset.measurable_sum Θ hmeas_z), lintegral_finsetSumF Θ _ hmeas_z]
      _ = _ := by
          congr 1; refine Finset.sum_congr rfl fun θ hθ => lintegral_prod _ (hmeas_z θ hθ).aemeasurable
  refine h1.trans (le_of_eq ?_)
  have hθ_eq : ∀ θ ∈ Θ,
      ∫⁻ u : Metric.sphere (0 : Space (m + 1)) 1,
        (∫⁻ t : ℝ, ENNReal.ofReal (‖F_θ θ (u : Space (m + 1)) t‖ ^ 2))
        ∂(volume : Measure (Space (m + 1))).toSphere =
      ENNReal.ofReal (D⁻¹ ^ m) * ∫⁻ v in {w : Space m | ‖w‖ < 3},
        ENNReal.ofReal (1 / Real.sqrt (1 - ‖v‖ ^ 2 / D ^ 2)) *
          ∫⁻ t : ℝ, ENNReal.ofReal (‖F_θ θ (capOmegaUF D (U_of θ) v) t‖ ^ 2) := by
    intro θ hθ
    let g_u : Space (m + 1) → ℝ≥0∞ := fun u => ∫⁻ t : ℝ, ENNReal.ofReal (‖F_θ θ u t‖ ^ 2)
    have hg_meas : Measurable g_u := (hcont_F θ hθ).measurable.ennreal_ofReal.lintegral_prod_right'
    have hg_supp : ∀ u : Space (m + 1), ‖u‖ = 1 → g_u u ≠ 0 → ‖u - θ‖ ≤ 2 / D := by
      intro u _ hne
      by_contra hfar
      have hψ0 : ψ θ u = 0 := by by_contra hne'; exact hfar (hψ_supp θ hθ u hne')
      exact hne (by simp [g_u, F_θ, hψ0])
    have hcap := hcap_int θ hθ g_u hg_meas hg_supp
    rw [one_div, ← inv_pow] at hcap
    rw [hcap]; congr 1
    refine setLIntegral_congr_fun (isOpen_lt continuous_norm continuous_const).measurableSet fun v _ => mul_comm _ _
  rw [Finset.sum_congr rfl hθ_eq, ← Finset.mul_sum, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]

end

end Step3FullHD
end

section
open Finset MeasureTheory Set Classical Filter FourierTransform ZeroLossLocalSmoothing ZeroLossLocalSmoothing.Proofs
open scoped ENNReal ContDiff RealInnerProductSpace FourierTransform SchwartzMap

namespace Step3AssembleHD

noncomputable section

private def cubeIdxA {d : ℕ} (X : ℝ) (P : Param d) : (Fin d → ℤ) × ℤ :=
  (fun i => ⌊P.1 i / X⌋, ⌊P.2 / X⌋)

private def cubeAnchorA {d : ℕ} (Z : ℝ) (ν : (Fin d → ℤ) × ℤ) : Param d :=
  (WithLp.toLp 2 (fun i : Fin d => (ν.1 i : ℝ) * Z), (ν.2 : ℝ) * Z)

private def chartLA {d : ℕ} (D : ℝ) (θ : Space d) (P : Param d) : Param d :=
  ((1 / D) • orthProj θ P.1 + ((1 / D ^ 2) * inner ℝ P.1 θ) • θ, piProj θ P)

private def euclidNormA {d : ℕ} (P : Param d) : ℝ :=
  Real.sqrt (‖P.1‖ ^ 2 + P.2 ^ 2)

private def consSpaceA (m : ℕ) (p : ℝ × Space m) : Space (m + 1) :=
  WithLp.toLp 2 (Fin.cases p.1 (fun j => p.2.ofLp j))

private def capOmegaUA {m : ℕ} (D : ℝ) (U : Space (m + 1) ≃ₗᵢ[ℝ] Space (m + 1)) (v : Space m) :
    Space (m + 1) :=
  U (consSpaceA m (Real.sqrt (1 - ‖v‖ ^ 2 / D ^ 2), (1 / D) • v))

private def capBumpA (m : ℕ) : ContDiffBump (0 : Space m) :=
  ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩

private def capPhiSmoothA (m : ℕ) (x : Space m) : Space (m + 1) :=
  consSpaceA m (Real.sqrt (1 - (capBumpA m x) * ‖x‖ ^ 2), x)

private def capOmegaSmoothA {m : ℕ} (D : ℝ) (U : Space (m + 1) ≃ₗᵢ[ℝ] Space (m + 1)) (v : Space m) :
    Space (m + 1) :=
  U (capPhiSmoothA m ((1 / D) • v))

private def paramBasisA (d : ℕ) (a : Fin (d + 1)) : Param d :=
  Fin.lastCases ((0 : Space d), (1 : ℝ)) (fun i => (EuclideanSpace.single i (1 : ℝ), (0 : ℝ))) a

private def paramCoordA (d : ℕ) (a : Fin (d + 1)) (P : Param d) : ℝ :=
  Fin.lastCases P.2 (fun i => P.1.ofLp i) a

private def flatSumA {d : ℕ} (S : Finset (Param d)) (a : Param d → ℂ)
    (φ : ℝ → ℂ) (b : Param d → Space d → ℂ)
    (z : Metric.sphere (0 : Space d) 1 × ℝ) : ℂ :=
  ∑ P ∈ S, a P * (b P (z.1 : Space d) * φ (z.2 - piProj (z.1 : Space d) P))

private def fourier1_a (f : ℝ → ℂ) (ρ : ℝ) : ℂ :=
  ∫ t : ℝ, f t * ePhase (-(t * ρ))

/-! ### 1. Elementary Helpers for `Step3AssembleHD` -/

private lemma capOmegaSmoothA_eq_capOmegaUA {m : ℕ} {D : ℝ} (hD : 100 ≤ D)
    (U : Space (m + 1) ≃ₗᵢ[ℝ] Space (m + 1)) {v : Space m} (hv : ‖v‖ ≤ 10) :
    capOmegaSmoothA D U v = capOmegaUA D U v := by
  have hDpos : 0 < D := by linarith
  have hball : (1 / D) • v ∈ Metric.closedBall (0 : Space m) (capBumpA m).rIn := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity)]
    change (1 / D) * ‖v‖ ≤ 1 / 4
    rw [one_div, inv_mul_le_iff₀ hDpos]; linarith
  have hb1 : capBumpA m ((1 / D) • v) = 1 := (capBumpA m).one_of_mem_closedBall hball
  dsimp only [capOmegaSmoothA, capOmegaUA, capPhiSmoothA]
  rw [hb1, one_mul, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, one_div, inv_pow, inv_mul_eq_div]

private lemma capOmegaUA_dist_le_6 {m : ℕ} {D : ℝ} (hD : 100 ≤ D)
    (U : Space (m + 1) ≃ₗᵢ[ℝ] Space (m + 1)) (θ : Space (m + 1))
    (hU : U (EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ)) = θ)
    {v : Space m} (hv : ‖v‖ ≤ 3) :
    ‖capOmegaUA D U v - θ‖ ≤ 6 / D := by
  have hDpos : 0 < D := by linarith
  have he0 : consSpaceA m (1, (0 : Space m)) = EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ) := by
    ext i; refine Fin.cases ?_ ?_ i <;> simp [consSpaceA]
  have hθ_eq : θ = U (consSpaceA m (1, (0 : Space m))) := by rw [he0, hU]
  have hsub : capOmegaUA D U v - θ =
      U (consSpaceA m (Real.sqrt (1 - ‖v‖ ^ 2 / D ^ 2) - 1, (1 / D) • v)) := by
    dsimp only [capOmegaUA]; rw [hθ_eq, ← map_sub]; congr 1
    ext i; refine Fin.cases ?_ ?_ i <;> simp [consSpaceA]
  rw [hsub, U.norm_map]
  have hcons_norm : ∀ (a : ℝ) (w : Space m), ‖consSpaceA m (a, w)‖ ≤ |a| + ‖w‖ := by
    intro a w
    have hsq : ‖consSpaceA m (a, w)‖ ^ 2 = a ^ 2 + ‖w‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
      simp [consSpaceA, Real.norm_eq_abs, sq_abs]
    have hle : ‖consSpaceA m (a, w)‖ ^ 2 ≤ (|a| + ‖w‖) ^ 2 := by
      rw [hsq, add_sq, sq_abs]; nlinarith [abs_nonneg a, norm_nonneg w]
    nlinarith [norm_nonneg (consSpaceA m (a, w)), abs_nonneg a, norm_nonneg w]
  have h1 : |Real.sqrt (1 - ‖v‖ ^ 2 / D ^ 2) - 1| ≤ 3 / D := by
    have harg : 0 ≤ 1 - ‖v‖ ^ 2 / D ^ 2 := by
      have : ‖v‖ ^ 2 ≤ 9 := by nlinarith [norm_nonneg v]
      have : ‖v‖ ^ 2 / D ^ 2 ≤ 9 / 10000 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
      linarith
    have hle1 : Real.sqrt (1 - ‖v‖ ^ 2 / D ^ 2) ≤ 1 :=
      Real.sqrt_le_one.mpr (by linarith [div_nonneg (sq_nonneg ‖v‖) (sq_nonneg D)])
    have hge : 1 - ‖v‖ ^ 2 / D ^ 2 ≤ Real.sqrt (1 - ‖v‖ ^ 2 / D ^ 2) := by
      have hsq : (1 - ‖v‖ ^ 2 / D ^ 2) ^ 2 ≤ 1 - ‖v‖ ^ 2 / D ^ 2 := by
        nlinarith [div_nonneg (sq_nonneg ‖v‖) (sq_nonneg D)]
      calc 1 - ‖v‖ ^ 2 / D ^ 2 = Real.sqrt ((1 - ‖v‖ ^ 2 / D ^ 2) ^ 2) := (Real.sqrt_sq harg).symm
        _ ≤ Real.sqrt (1 - ‖v‖ ^ 2 / D ^ 2) := Real.sqrt_le_sqrt hsq
    rw [abs_of_nonpos (by linarith)]
    have hbound : ‖v‖ ^ 2 / D ^ 2 ≤ 3 / D := by
      have hv2 : ‖v‖ ^ 2 ≤ 9 := by nlinarith [norm_nonneg v]
      rw [div_le_div_iff₀ (by positivity) hDpos]; nlinarith
    linarith
  have h2 : ‖(1 / D) • v‖ ≤ 3 / D := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), one_div, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right hv hDpos.le
  exact (hcons_norm _ _).trans (by rw [show (6 : ℝ) / D = 3 / D + 3 / D by ring]; exact add_le_add h1 h2)

private lemma norm_sub_anchorA_le {d : ℕ} {Z : ℝ} (hZ : 0 < Z) {ν : (Fin d → ℤ) × ℤ} {P : Param d}
    (hP : cubeIdxA Z P = ν) :
    ‖(P - cubeAnchorA Z ν).1‖ ≤ (d : ℝ) * Z ∧ |(P - cubeAnchorA Z ν).2| ≤ Z := by
  have h1 : ∀ i : Fin d, 0 ≤ P.1.ofLp i - (ν.1 i : ℝ) * Z ∧ P.1.ofLp i - (ν.1 i : ℝ) * Z < Z := by
    intro i
    have hi : ⌊P.1.ofLp i / Z⌋ = ν.1 i := congrFun (congrArg Prod.fst hP) i
    have hlo := Int.floor_le (P.1.ofLp i / Z)
    have hhi := Int.lt_floor_add_one (P.1.ofLp i / Z)
    rw [hi] at hlo hhi
    exact ⟨by nlinarith [(le_div_iff₀ hZ).mp hlo], by nlinarith [(div_lt_iff₀ hZ).mp hhi]⟩
  have h2 : 0 ≤ P.2 - (ν.2 : ℝ) * Z ∧ P.2 - (ν.2 : ℝ) * Z < Z := by
    have hi : ⌊P.2 / Z⌋ = ν.2 := congrArg Prod.snd hP
    have hlo := Int.floor_le (P.2 / Z)
    have hhi := Int.lt_floor_add_one (P.2 / Z)
    rw [hi] at hlo hhi
    exact ⟨by nlinarith [(le_div_iff₀ hZ).mp hlo], by nlinarith [(div_lt_iff₀ hZ).mp hhi]⟩
  constructor
  · have hsq : ‖(P - cubeAnchorA Z ν).1‖ ^ 2 ≤ ((d : ℝ) * Z) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hsum : ∑ i : Fin d, ‖(P - cubeAnchorA Z ν).1.ofLp i‖ ^ 2 ≤ ∑ _i : Fin d, Z ^ 2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [Real.norm_eq_abs, sq_abs]
        have hi := h1 i
        change (P.1.ofLp i - (ν.1 i : ℝ) * Z) ^ 2 ≤ Z ^ 2
        nlinarith
      refine hsum.trans ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hd_le : (d : ℝ) ≤ (d : ℝ) ^ 2 := by
        rcases eq_or_ne d 0 with rfl | hne
        · norm_num
        · have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hne
          nlinarith
      nlinarith [sq_nonneg Z]
    nlinarith [norm_nonneg (P - cubeAnchorA Z ν).1, mul_nonneg (Nat.cast_nonneg d) hZ.le]
  · change |P.2 - (ν.2 : ℝ) * Z| ≤ Z
    rw [abs_of_nonneg h2.1]; exact h2.2.le

private lemma norm_deltaPA_le {m : ℕ} {D Z : ℝ} (hD : 100 ≤ D) (hZ : 1 ≤ Z)
    (U : Space (m + 1) ≃ₗᵢ[ℝ] Space (m + 1)) (θ : Space (m + 1))
    (hθ : θ ∈ unitSphere (m + 1))
    (hU : U (EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ)) = θ)
    {ν : (Fin (m + 1) → ℤ) × ℤ} {P : Param (m + 1)} (hP : cubeIdxA Z P = ν)
    {v : Space m} (hv : ‖v‖ ≤ 3) :
    ‖chartLA D θ (P - cubeAnchorA Z ν) - ((0 : Space (m + 1)), piProj (capOmegaUA D U v) (P - cubeAnchorA Z ν))‖ ≤
      6 * ((m + 1 : ℕ) : ℝ) * (Z / D) := by
  have hDpos : 0 < D := by linarith
  have hZpos : 0 < Z := by linarith
  have hθn : ‖θ‖ = 1 := by rwa [unitSphere, mem_sphere_zero_iff_norm] at hθ
  have hsub := (norm_sub_anchorA_le hZpos hP).1
  rw [Prod.norm_def]
  refine max_le ?_ ?_
  · change ‖(chartLA D θ (P - cubeAnchorA Z ν)).1 - 0‖ ≤ _
    rw [sub_zero]; dsimp only [chartLA]
    have horth : ‖orthProj θ (P - cubeAnchorA Z ν).1‖ ≤ 2 * ‖(P - cubeAnchorA Z ν).1‖ := by
      unfold orthProj
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul, Real.norm_eq_abs, hθn, mul_one]
      have hc := abs_real_inner_le_norm (P - cubeAnchorA Z ν).1 θ
      rw [hθn, mul_one] at hc; linarith
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity), Real.norm_eq_abs, hθn, mul_one,
      abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / D ^ 2)]
    have hc := abs_real_inner_le_norm (P - cubeAnchorA Z ν).1 θ
    rw [hθn, mul_one] at hc
    have hD2 : (1 / D ^ 2) * ‖(P - cubeAnchorA Z ν).1‖ ≤ (1 / D) * ‖(P - cubeAnchorA Z ν).1‖ := by
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      rw [one_div, one_div]; exact inv_anti₀ hDpos (by nlinarith)
    have htot : (1 / D) * (2 * ‖(P - cubeAnchorA Z ν).1‖) + (1 / D) * ‖(P - cubeAnchorA Z ν).1‖ ≤
        6 * ((m + 1 : ℕ) : ℝ) * (Z / D) := by
      have : 3 * ‖(P - cubeAnchorA Z ν).1‖ ≤ 6 * ((m + 1 : ℕ) : ℝ) * Z := by nlinarith
      calc (1 / D) * (2 * ‖(P - cubeAnchorA Z ν).1‖) + (1 / D) * ‖(P - cubeAnchorA Z ν).1‖
          = (3 * ‖(P - cubeAnchorA Z ν).1‖) / D := by ring
        _ ≤ (6 * ((m + 1 : ℕ) : ℝ) * Z) / D := div_le_div_of_nonneg_right this hDpos.le
        _ = 6 * ((m + 1 : ℕ) : ℝ) * (Z / D) := by ring
    linarith [mul_le_mul_of_nonneg_left horth (by positivity : (0 : ℝ) ≤ 1 / D),
      mul_le_mul_of_nonneg_left hc (by positivity : (0 : ℝ) ≤ 1 / D ^ 2)]
  · change |piProj θ (P - cubeAnchorA Z ν) - piProj (capOmegaUA D U v) (P - cubeAnchorA Z ν)| ≤ _
    have heq : piProj θ (P - cubeAnchorA Z ν) - piProj (capOmegaUA D U v) (P - cubeAnchorA Z ν) =
        inner ℝ (P - cubeAnchorA Z ν).1 (θ - capOmegaUA D U v) := by
      unfold piProj; rw [inner_sub_right]; ring
    rw [heq]
    have hcs := abs_real_inner_le_norm (P - cubeAnchorA Z ν).1 (θ - capOmegaUA D U v)
    have hdist : ‖θ - capOmegaUA D U v‖ ≤ 6 / D := by
      rw [norm_sub_rev]; exact capOmegaUA_dist_le_6 hD U θ hU hv
    calc |inner ℝ (P - cubeAnchorA Z ν).1 (θ - capOmegaUA D U v)|
        ≤ ‖(P - cubeAnchorA Z ν).1‖ * ‖θ - capOmegaUA D U v‖ := hcs
      _ ≤ (((m + 1 : ℕ) : ℝ) * Z) * (6 / D) := mul_le_mul hsub hdist (norm_nonneg _) (by positivity)
      _ = 6 * ((m + 1 : ℕ) : ℝ) * (Z / D) := by ring

private lemma piProj_capOmegaUA_sub_anchorA_le {m : ℕ} {D Z : ℝ} (hD : 100 ≤ D) (hZ : 1 ≤ Z)
    (U : Space (m + 1) ≃ₗᵢ[ℝ] Space (m + 1)) {ν : (Fin (m + 1) → ℤ) × ℤ} {P : Param (m + 1)}
    (hP : cubeIdxA Z P = ν) {v : Space m} (hv : ‖v‖ ≤ 3) :
    |piProj (capOmegaUA D U v) (P - cubeAnchorA Z ν)| ≤ ((m + 2 : ℕ) : ℝ) * Z := by
  have hZpos : 0 < Z := by linarith
  have hsub := norm_sub_anchorA_le hZpos hP
  have hu_norm : ‖capOmegaUA D U v‖ = 1 := by
    dsimp only [capOmegaUA]; rw [U.norm_map]
    have hsq : ‖consSpaceA m (Real.sqrt (1 - ‖v‖ ^ 2 / D ^ 2), (1 / D) • v)‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
      simp only [consSpaceA, Fin.cases_zero, Fin.cases_succ, Real.norm_eq_abs, sq_abs]
      have harg : 0 ≤ 1 - ‖v‖ ^ 2 / D ^ 2 := by
        have : ‖v‖ ^ 2 ≤ 9 := by nlinarith [norm_nonneg v]
        have : ‖v‖ ^ 2 / D ^ 2 ≤ 9 / 10000 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
        linarith
      rw [Real.sq_sqrt harg]
      have htail : ∑ i : Fin m, ((1 / D) • v).ofLp i ^ 2 = ‖v‖ ^ 2 / D ^ 2 := by
        have h1 : ‖(1 / D) • v‖ ^ 2 = ∑ i : Fin m, ‖((1 / D) • v).ofLp i‖ ^ 2 := EuclideanSpace.norm_sq_eq _
        simp only [Real.norm_eq_abs, sq_abs] at h1
        rw [← h1, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, one_div, inv_pow, inv_mul_eq_div]
      rw [htail]; ring
    nlinarith [norm_nonneg (consSpaceA m (Real.sqrt (1 - ‖v‖ ^ 2 / D ^ 2), (1 / D) • v))]
  unfold piProj
  refine (abs_add_le _ _).trans ?_
  have hc := abs_real_inner_le_norm (P - cubeAnchorA Z ν).1 (capOmegaUA D U v)
  rw [hu_norm, mul_one] at hc
  have hm : (((m + 1 : ℕ) : ℝ) + 1) = ((m + 2 : ℕ) : ℝ) := by push_cast; ring
  nlinarith [hsub.1, hsub.2]

private lemma chartLA_add {d : ℕ} (D : ℝ) (θ : Space d) (P Q : Param d) :
    chartLA D θ (P + Q) = chartLA D θ P + chartLA D θ Q := by
  refine Prod.ext ?_ ?_
  · ext i
    change ((1 / D) • orthProj θ (P.1 + Q.1) + ((1 / D ^ 2) * inner ℝ (P.1 + Q.1) θ) • θ).ofLp i =
      (((1 / D) • orthProj θ P.1 + ((1 / D ^ 2) * inner ℝ P.1 θ) • θ) +
       ((1 / D) • orthProj θ Q.1 + ((1 / D ^ 2) * inner ℝ Q.1 θ) • θ)).ofLp i
    have horth : orthProj θ (P.1 + Q.1) = orthProj θ P.1 + orthProj θ Q.1 := by
      unfold orthProj; rw [inner_add_left, add_smul]; abel
    rw [horth, smul_add, inner_add_left, mul_add, add_smul]
    simp only [PiLp.add_apply]; ring
  · change piProj θ (P + Q) = piProj θ P + piProj θ Q
    unfold piProj; simp only [Prod.fst_add, Prod.snd_add, inner_add_left]; ring

private lemma chartLA_zero_snd {d : ℕ} (D : ℝ) (θ : Space d) (s : ℝ) :
    chartLA D θ ((0 : Space d), s) = ((0 : Space d), s) := by
  ext i
  · change ((1 / D) • orthProj θ 0 + ((1 / D ^ 2) * inner ℝ (0 : Space d) θ) • θ).ofLp i = 0
    simp [orthProj]
  · change piProj θ ((0 : Space d), s) = s
    simp [piProj]

private lemma integrable_finsetSumA {α' E' ι' : Type*} [MeasurableSpace α'] {μ' : Measure α'}
    [NormedAddCommGroup E'] [NormedSpace ℝ E']
    (s : Finset ι') {f : ι' → α' → E'} (hf : ∀ i ∈ s, Integrable (f i) μ') :
    Integrable (fun x => ∑ i ∈ s, f i x) μ' := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [show (fun x => ∑ i ∈ insert a t, f i x) = fun x => f a x + ∑ i ∈ t, f i x from
      funext fun x => Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self _ _)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finsetSumA {α' E' ι' : Type*} [MeasurableSpace α'] {μ' : Measure α'}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
    (s : Finset ι') (f : ι' → α' → E') (hf : ∀ i ∈ s, Integrable (f i) μ') :
    ∫ x, ∑ i ∈ s, f i x ∂μ' = ∑ i ∈ s, ∫ x, f i x ∂μ' := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [show (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x from
      funext fun x => Finset.sum_insert ha,
      integral_add (hf a (Finset.mem_insert_self _ _))
        (integrable_finsetSumA s fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      Finset.sum_insert ha, ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

private lemma lintegral_finsetSumA {α' ι' : Type*} [MeasurableSpace α'] {μ' : Measure α'}
    (s : Finset ι') (f : ι' → α' → ℝ≥0∞) (hf : ∀ i ∈ s, Measurable (f i)) :
    ∫⁻ x, ∑ i ∈ s, f i x ∂μ' = ∑ i ∈ s, ∫⁻ x, f i x ∂μ' := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [show (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x from
      funext fun x => Finset.sum_insert ha,
      lintegral_add_left (hf a (Finset.mem_insert_self _ _)), Finset.sum_insert ha,
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

/-! ### 2. Single-Step Step 3 Complete `L^2` Assembly (`step3_single_step_l2_hd`) -/

private lemma prod_le_prod_nonnegA {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa := hf a (Finset.mem_insert_self _ _)
    have hfga := hfg a (Finset.mem_insert_self _ _)
    have hfs : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
    exact mul_le_mul hfga (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      (fun i hi => hfg i (Finset.mem_insert_of_mem hi))) hfs (hfa.trans hfga)

private lemma continuous_finsetSumA {α E ι : Type*} [TopologicalSpace α] [AddCommMonoid E]
    [TopologicalSpace E] [ContinuousAdd E] (s : Finset ι) (f : ι → α → E)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x => ∑ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert a s ha ih =>
    rw [show (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x from
      funext fun x => Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self _ _)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_finsetProdA {α E ι : Type*} [TopologicalSpace α] [CommMonoid E]
    [TopologicalSpace E] [ContinuousMul E] (s : Finset ι) (f : ι → α → E)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x => ∏ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert a s ha ih =>
    rw [show (fun x => ∏ i ∈ insert a s, f i x) = fun x => f a x * ∏ i ∈ s, f i x from
      funext fun x => Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self _ _)).mul (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma contDiff_finsetProdA {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) (f : ι → E → ℝ) (hf : ∀ i ∈ s, ContDiff ℝ (∞ : WithTop ℕ∞) (f i)) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (fun x => ∏ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty => simp [contDiff_const]
  | @insert a s ha ih =>
    rw [show (fun x => ∏ i ∈ insert a s, f i x) = fun x => f a x * ∏ i ∈ s, f i x from
      funext fun x => Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self _ _)).mul (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma measurable_finsetSumA {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (f : ι → α → ℂ) (hf : ∀ i ∈ s, Measurable (f i)) :
    Measurable (fun x => ∑ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty => simp [measurable_const]
  | @insert a s ha ih =>
    rw [show (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x from
      funext fun x => Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self _ _)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma paramCoordA_abs_le_norm {d : ℕ} (a : Fin (d + 1)) (P : Param d) :
    |paramCoordA d a P| ≤ ‖P‖ := by
  induction a using Fin.lastCases with
  | last =>
    dsimp only [paramCoordA]; simp only [Fin.lastCases_last]
    exact le_max_right ‖P.1‖ ‖P.2‖
  | cast i =>
    dsimp only [paramCoordA]; simp only [Fin.lastCases_castSucc]
    have h1 : |P.1.ofLp i| ≤ ‖P.1‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le P.1 i
    exact h1.trans (le_max_left ‖P.1‖ ‖P.2‖)

private lemma paramCoordA_continuous {α : Type*} [TopologicalSpace α] {d : ℕ}
    (a : Fin (d + 1)) {f : α → Param d} (hf : Continuous f) :
    Continuous (fun x => paramCoordA d a (f x)) := by
  induction a using Fin.lastCases with
  | last =>
    dsimp only [paramCoordA]; simp only [Fin.lastCases_last]; exact continuous_snd.comp hf
  | cast i =>
    dsimp only [paramCoordA]; simp only [Fin.lastCases_castSucc]
    exact (EuclideanSpace.proj i).continuous.comp (continuous_fst.comp hf)

private lemma paramCoordA_contDiff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {d : ℕ}
    (a : Fin (d + 1)) {f : E → Param d} (hf : ContDiff ℝ (∞ : WithTop ℕ∞) f) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (fun x => paramCoordA d a (f x)) := by
  induction a using Fin.lastCases with
  | last =>
    dsimp only [paramCoordA]; simp only [Fin.lastCases_last]; exact contDiff_snd.comp hf
  | cast i =>
    dsimp only [paramCoordA]; simp only [Fin.lastCases_castSucc]
    exact (EuclideanSpace.proj i).contDiff.comp (contDiff_fst.comp hf)

private lemma iteratedFDeriv_finsetSumA {m : ℕ} {ι' : Type*} (l : ℕ) (v : Space m)
    (S : Finset ι') (F : ι' → Space m → ℂ)
    (hF : ∀ i ∈ S, ContDiff ℝ (∞ : WithTop ℕ∞) (F i)) :
    iteratedFDeriv ℝ l (fun w => ∑ i ∈ S, F i w) v = ∑ i ∈ S, iteratedFDeriv ℝ l (F i) v := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    cases l with
    | zero => ext _; simp
    | succ l' => rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero l'), Pi.zero_apply]
  | @insert a S ha ih =>
    rw [show (fun w => ∑ i ∈ insert a S, F i w) = F a + fun w => ∑ i ∈ S, F i w from funext fun w => Finset.sum_insert ha,
      iteratedFDeriv_add_apply ((hF a (Finset.mem_insert_self _ _)).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))
        ((ContDiff.sum fun i hi => hF i (Finset.mem_insert_of_mem hi)).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)),
      Finset.sum_insert ha, ih fun i hi => hF i (Finset.mem_insert_of_mem hi)]

private lemma measurable_conv_prodA {m : ℕ} (φ : SchwartzMap ℝ ℂ) (G : Space m × ℝ → ℂ)
    (hG : Continuous G) :
    Measurable (fun p : Space m × ℝ => ∫ u' : ℝ, φ (p.2 - u') * G (p.1, u')) := by
  have hc : Continuous (fun q : (Space m × ℝ) × ℝ => φ (q.1.2 - q.2) * G (q.1.1, q.2)) :=
    (φ.continuous.comp ((continuous_snd.comp continuous_fst).sub continuous_snd)).mul
      (hG.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd))
  exact hc.stronglyMeasurable.integral_prod_right'.measurable

private lemma measurable_conv_shift_prodA {m : ℕ} (φ : SchwartzMap ℝ ℂ)
    (τ : Space m → ℝ) (hτ : Continuous τ) (F : Space m × ℝ → ℂ) (hF : Continuous F) :
    Measurable (fun p : Space m × ℝ => ∫ s' : ℝ, φ (p.2 - τ p.1 - s') * F (p.1, s')) := by
  have hc : Continuous (fun q : (Space m × ℝ) × ℝ => φ (q.1.2 - τ q.1.1 - q.2) * F (q.1.1, q.2)) :=
    (φ.continuous.comp (((continuous_snd.comp continuous_fst).sub (hτ.comp (continuous_fst.comp continuous_fst))).sub continuous_snd)).mul
      (hF.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd))
  exact hc.stronglyMeasurable.integral_prod_right'.measurable

private lemma meas_piece_pairA {m : ℕ} {D : ℝ} (P : Space m → ℝ → ℂ)
    (hPm : Measurable (fun p : Space m × ℝ => P p.1 p.2)) :
    Measurable (fun v => ENNReal.ofReal (1 / Real.sqrt (1 - ‖v‖ ^ 2 / D ^ 2)) * ∫⁻ t : ℝ, ENNReal.ofReal (‖P v t‖ ^ 2)) ∧
    ∀ v, Measurable (fun t => ENNReal.ofReal (‖P v t‖ ^ 2)) := by
  have h1 : Measurable (fun v : Space m => Real.sqrt (1 - ‖v‖ ^ 2 / D ^ 2)) :=
    (Real.continuous_sqrt.comp (continuous_const.sub ((continuous_norm.pow 2).div_const (D ^ 2)))).measurable
  have hjac_m' : Measurable (fun v : Space m => ENNReal.ofReal (1 / Real.sqrt (1 - ‖v‖ ^ 2 / D ^ 2))) :=
    (measurable_const.div h1).ennreal_ofReal
  have hsq : Measurable (fun p : Space m × ℝ => ENNReal.ofReal (‖P p.1 p.2‖ ^ 2)) :=
    ((continuous_pow 2).measurable.comp hPm.norm).ennreal_ofReal
  have hlint : Measurable (fun v : Space m => ∫⁻ t : ℝ, ENNReal.ofReal (‖P v t‖ ^ 2)) :=
    hsq.lintegral_prod_right'
  exact ⟨hjac_m'.mul hlint, fun v => Measurable.of_uncurry_left (f := fun v t => ENNReal.ofReal (‖P v t‖ ^ 2)) hsq⟩

private lemma floor_div_mul_natA {X Z : ℝ} {q_XZ : ℕ} (hqXZ : 1 ≤ q_XZ)
    (hXZ : X = (q_XZ : ℝ) * Z) (x : ℝ) :
    ⌊x / X⌋ = ⌊x / Z⌋ / (q_XZ : ℤ) := by
  rw [hXZ, mul_comm (q_XZ : ℝ) Z, ← div_div]
  have hqpos : (0 : ℤ) < (q_XZ : ℤ) := by exact_mod_cast (show 0 < q_XZ by omega)
  have hqR : (0 : ℝ) < (q_XZ : ℝ) := by exact_mod_cast (show 0 < q_XZ by omega)
  refine le_antisymm ?_ ?_
  · rw [Int.floor_le_iff, div_lt_iff₀ hqR]
    have h2 : x / Z < (⌊x / Z⌋ : ℝ) + 1 := Int.lt_floor_add_one _
    have h3 : (⌊x / Z⌋ : ℝ) + 1 ≤ ((⌊x / Z⌋ / (q_XZ : ℤ) : ℤ) : ℝ) * (q_XZ : ℝ) + (q_XZ : ℝ) := by
      have hle : ⌊x / Z⌋ + 1 ≤ (⌊x / Z⌋ / (q_XZ : ℤ) + 1) * (q_XZ : ℤ) := by
        have hmod := Int.emod_lt_of_pos ⌊x / Z⌋ hqpos
        have hdm := Int.mul_ediv_add_emod ⌊x / Z⌋ (q_XZ : ℤ)
        nlinarith [mul_comm (q_XZ : ℤ) (⌊x / Z⌋ / (q_XZ : ℤ))]
      have hleR : ((⌊x / Z⌋ + 1 : ℤ) : ℝ) ≤ (((⌊x / Z⌋ / (q_XZ : ℤ) + 1) * (q_XZ : ℤ) : ℤ) : ℝ) := by exact_mod_cast hle
      push_cast at hleR; linarith
    linarith
  · rw [Int.le_floor, le_div_iff₀ hqR]
    have hle : (⌊x / Z⌋ / (q_XZ : ℤ)) * (q_XZ : ℤ) ≤ ⌊x / Z⌋ := by
      have hmod := Int.emod_nonneg ⌊x / Z⌋ hqpos.ne'
      have hdm := Int.mul_ediv_add_emod ⌊x / Z⌋ (q_XZ : ℤ)
      linarith [mul_comm (q_XZ : ℤ) (⌊x / Z⌋ / (q_XZ : ℤ))]
    have hleR : (((⌊x / Z⌋ / (q_XZ : ℤ)) * (q_XZ : ℤ) : ℤ) : ℝ) ≤ (⌊x / Z⌋ : ℝ) := by exact_mod_cast hle
    push_cast at hleR
    exact hleR.trans (Int.floor_le (x / Z))

private lemma jac_le2A {m : ℕ} {D : ℝ} (hD : 100 ≤ D) {v : Space m} (hv : ‖v‖ < 3) :
    1 / Real.sqrt (1 - ‖v‖ ^ 2 / D ^ 2) ≤ 2 := by
  have harg : (1 / 2 : ℝ) ≤ Real.sqrt (1 - ‖v‖ ^ 2 / D ^ 2) := by
    have h1 : (1 / 4 : ℝ) ≤ 1 - ‖v‖ ^ 2 / D ^ 2 := by
      have : ‖v‖ ^ 2 ≤ 9 := by nlinarith [norm_nonneg v]
      have : ‖v‖ ^ 2 / D ^ 2 ≤ 9 / 10000 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
      linarith
    calc (1 / 2 : ℝ) = Real.sqrt (1 / 4) := by rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      _ ≤ Real.sqrt (1 - ‖v‖ ^ 2 / D ^ 2) := Real.sqrt_le_sqrt h1
  rw [div_le_iff₀ (by linarith)]; linarith

private lemma vol_ball3_leA (m : ℕ) :
    volume {w : Space m | ‖w‖ < 3} ≤ ENNReal.ofReal (1 + volume.real (Metric.ball (0 : Space m) 3)) := by
  have heq : {w : Space m | ‖w‖ < 3} = Metric.ball (0 : Space m) 3 := by
    ext w; simp [Metric.mem_ball, dist_zero_right]
  rw [heq]
  have hfin : volume (Metric.ball (0 : Space m) 3) ≠ ⊤ := measure_ball_lt_top.ne
  rw [← ENNReal.ofReal_toReal hfin]
  exact ENNReal.ofReal_le_ofReal (by dsimp only [Measure.real]; linarith)

private def bThetaA {m : ℕ} (Γ_θ : Param (m + 1) → ℂ) (W : Param (m + 1)) : ℂ :=
  (1 : ℂ) - Γ_θ W

private def vCoeffA {m : ℕ} (D Z : ℝ) (θ : Space (m + 1)) (Γ_θ : Param (m + 1) → ℂ)
    (ν : (Fin (m + 1) → ℤ) × ℤ) (r : ℕ) (β_i : Fin r → Fin (m + 2)) (s : ℝ) : ℂ :=
  iteratedFDeriv ℝ r (bThetaA Γ_θ)
    ((chartLA D θ (cubeAnchorA Z ν)).1, (chartLA D θ (cubeAnchorA Z ν)).2 + s)
    (fun q => paramBasisA (m + 1) (β_i q))

private def deltaPUA {m : ℕ} (D Z : ℝ) (U : Space (m + 1) ≃ₗᵢ[ℝ] Space (m + 1))
    (θ : Space (m + 1)) (ν : (Fin (m + 1) → ℤ) × ℤ) (P : Param (m + 1)) (v : Space m) :
    Param (m + 1) :=
  chartLA D θ (P - cubeAnchorA Z ν) - ((0 : Space (m + 1)), piProj (capOmegaUA D U v) (P - cubeAnchorA Z ν))

private def deltaPSA {m : ℕ} (D Z : ℝ) (U : Space (m + 1) ≃ₗᵢ[ℝ] Space (m + 1))
    (θ : Space (m + 1)) (ν : (Fin (m + 1) → ℤ) × ℤ) (P : Param (m + 1)) (v : Space m) :
    Param (m + 1) :=
  chartLA D θ (P - cubeAnchorA Z ν) - ((0 : Space (m + 1)), piProj (capOmegaSmoothA D U v) (P - cubeAnchorA Z ν))

private def remJA {m : ℕ} (D Z : ℝ) (U : Space (m + 1) ≃ₗᵢ[ℝ] Space (m + 1))
    (θ : Space (m + 1)) (Γ_θ : Param (m + 1) → ℂ) (J : ℕ)
    (ν : (Fin (m + 1) → ℤ) × ℤ) (P : Param (m + 1)) (v : Space m) : ℂ :=
  bThetaA Γ_θ (chartLA D θ P) - ∑ r ∈ Finset.range J, (((r.factorial : ℝ)⁻¹ : ℝ) : ℂ) *
    (iteratedFDeriv ℝ r (bThetaA Γ_θ) ((chartLA D θ (cubeAnchorA Z ν)).1,
      (chartLA D θ (cubeAnchorA Z ν)).2 + piProj (capOmegaUA D U v) (P - cubeAnchorA Z ν))
      (fun _ => deltaPUA D Z U θ ν P v))

private def hTermUA {m : ℕ} (φ_prev : SchwartzMap ℝ ℂ) (D Z : ℝ)
    (U : Space (m + 1) ≃ₗᵢ[ℝ] Space (m + 1)) (θ : Space (m + 1))
    (T : Finset (Param (m + 1))) (a : Param (m + 1) → ℂ)
    (b_prev : Param (m + 1) → Space (m + 1) → ℂ)
    (ν : (Fin (m + 1) → ℤ) × ℤ) (r : ℕ) (β_i : Fin r → Fin (m + 2))
    (v : Space m) (s : ℝ) : ℂ :=
  ∑ P ∈ T.filter (fun P => cubeIdxA Z P = ν),
    a P * b_prev P (capOmegaUA D U v) * (((∏ q : Fin r, paramCoordA (m + 1) (β_i q) (deltaPUA D Z U θ ν P v) : ℝ) : ℂ)) *
      φ_prev (s - piProj (capOmegaUA D U v) (P - cubeAnchorA Z ν))

private def hTermSA {m : ℕ} (φ_prev : SchwartzMap ℝ ℂ) (D Z : ℝ)
    (U : Space (m + 1) ≃ₗᵢ[ℝ] Space (m + 1)) (θ : Space (m + 1))
    (T : Finset (Param (m + 1))) (a : Param (m + 1) → ℂ)
    (b_prev : Param (m + 1) → Space (m + 1) → ℂ)
    (ν : (Fin (m + 1) → ℤ) × ℤ) (r : ℕ) (β_i : Fin r → Fin (m + 2))
    (v : Space m) (s : ℝ) : ℂ :=
  ∑ P ∈ T.filter (fun P => cubeIdxA Z P = ν),
    a P * b_prev P (capOmegaSmoothA D U v) * (((∏ q : Fin r, paramCoordA (m + 1) (β_i q) (deltaPSA D Z U θ ν P v) : ℝ) : ℂ)) *
      φ_prev (s - piProj (capOmegaSmoothA D U v) (P - cubeAnchorA Z ν))

private def chiFarA (ζ : ℝ → ℝ) (N₀ : ℕ) (s : ℝ) : ℝ :=
  1 - ∑ n ∈ Finset.Icc (-(N₀ : ℤ)) (N₀ : ℤ), ζ (s - (n : ℝ))

private def pieceG2A {m : ℕ} (φ_prev : SchwartzMap ℝ ℂ) (ζ : ℝ → ℝ) (J N₀ : ℕ)
    (D Z : ℝ) (U : Space (m + 1) ≃ₗᵢ[ℝ] Space (m + 1)) (θ : Space (m + 1))
    (ψ_θ : Space (m + 1) → ℝ) (Γ_θ : Param (m + 1) → ℂ)
    (T : Finset (Param (m + 1))) (S_Q : Finset ((Fin (m + 1) → ℤ) × ℤ))
    (a : Param (m + 1) → ℂ) (b_prev : Param (m + 1) → Space (m + 1) → ℂ)
    (v : Space m) (u' : ℝ) : ℂ :=
  ((ψ_θ (capOmegaUA D U v) : ℝ) : ℂ) * ∑ ν ∈ S_Q, ∑ r ∈ Finset.range J,
    (((r.factorial : ℝ)⁻¹ : ℝ) : ℂ) * ∑ β_i : Fin r → Fin (m + 2),
      ((chiFarA ζ N₀ (u' - piProj (capOmegaUA D U v) (cubeAnchorA Z ν)) : ℝ) : ℂ) *
        vCoeffA D Z θ Γ_θ ν r β_i (u' - piProj (capOmegaUA D U v) (cubeAnchorA Z ν)) *
        hTermUA φ_prev D Z U θ T a b_prev ν r β_i v (u' - piProj (capOmegaUA D U v) (cubeAnchorA Z ν))

private def pieceG3A {m : ℕ} (φ_prev : SchwartzMap ℝ ℂ) (ζ : ℝ → ℝ) (J : ℕ)
    (D Z : ℝ) (U : Space (m + 1) ≃ₗᵢ[ℝ] Space (m + 1)) (θ : Space (m + 1))
    (ψ_θ : Space (m + 1) → ℝ) (Γ_θ : Param (m + 1) → ℂ)
    (T : Finset (Param (m + 1))) (S_dense_Q : Finset (((Fin (m + 1) → ℤ) × ℤ) × ℤ))
    (a : Param (m + 1) → ℂ) (b_prev : Param (m + 1) → Space (m + 1) → ℂ)
    (v : Space m) (u' : ℝ) : ℂ :=
  ((ψ_θ (capOmegaUA D U v) : ℝ) : ℂ) * ∑ I ∈ S_dense_Q, ∑ r ∈ Finset.range J,
    (((r.factorial : ℝ)⁻¹ : ℝ) : ℂ) * ∑ β_i : Fin r → Fin (m + 2),
      ((ζ (u' - piProj (capOmegaUA D U v) (cubeAnchorA Z I.1) - (I.2 : ℝ)) : ℝ) : ℂ) *
        vCoeffA D Z θ Γ_θ I.1 r β_i (u' - piProj (capOmegaUA D U v) (cubeAnchorA Z I.1)) *
        hTermUA φ_prev D Z U θ T a b_prev I.1 r β_i v (u' - piProj (capOmegaUA D U v) (cubeAnchorA Z I.1))

private def ftildeA {m : ℕ} (φ_prev : SchwartzMap ℝ ℂ) (ζ : ℝ → ℝ) (J : ℕ)
    (D Z : ℝ) (U : Space (m + 1) ≃ₗᵢ[ℝ] Space (m + 1)) (θ : Space (m + 1))
    (ψ_θ : Space (m + 1) → ℝ) (Γ_θ : Param (m + 1) → ℂ)
    (T : Finset (Param (m + 1))) (a : Param (m + 1) → ℂ)
    (b_prev : Param (m + 1) → Space (m + 1) → ℂ)
    (I : ((Fin (m + 1) → ℤ) × ℤ) × ℤ) (v : Space m) (s' : ℝ) : ℂ :=
  ((ψ_θ (capOmegaSmoothA D U v) : ℝ) : ℂ) * ((ζ s' : ℝ) : ℂ) * ∑ r ∈ Finset.range J,
    (((r.factorial : ℝ)⁻¹ : ℝ) : ℂ) * ∑ β_i : Fin r → Fin (m + 2),
      vCoeffA D Z θ Γ_θ I.1 r β_i ((I.2 : ℝ) + s') * hTermSA φ_prev D Z U θ T a b_prev I.1 r β_i v ((I.2 : ℝ) + s')

private def pieceP1A {m : ℕ} (φ_base : SchwartzMap ℝ ℂ) (J : ℕ)
    (D Z : ℝ) (U : Space (m + 1) ≃ₗᵢ[ℝ] Space (m + 1)) (θ : Space (m + 1))
    (ψ_θ : Space (m + 1) → ℝ) (Γ_θ : Param (m + 1) → ℂ)
    (T : Finset (Param (m + 1))) (S_Q : Finset ((Fin (m + 1) → ℤ) × ℤ))
    (a : Param (m + 1) → ℂ) (b_prev : Param (m + 1) → Space (m + 1) → ℂ)
    (v : Space m) (t : ℝ) : ℂ :=
  ((ψ_θ (capOmegaUA D U v) : ℝ) : ℂ) * ∑ ν ∈ S_Q, ∑ P ∈ T.filter (fun P => cubeIdxA Z P = ν),
    a P * b_prev P (capOmegaUA D U v) * remJA D Z U θ Γ_θ J ν P v * φ_base (t - piProj (capOmegaUA D U v) P)

private def pieceP2A {m : ℕ} (φ_base φ_prev : SchwartzMap ℝ ℂ) (ζ : ℝ → ℝ) (J N₀ : ℕ)
    (D Z : ℝ) (U : Space (m + 1) ≃ₗᵢ[ℝ] Space (m + 1)) (θ : Space (m + 1))
    (ψ_θ : Space (m + 1) → ℝ) (Γ_θ : Param (m + 1) → ℂ)
    (T : Finset (Param (m + 1))) (S_Q : Finset ((Fin (m + 1) → ℤ) × ℤ))
    (a : Param (m + 1) → ℂ) (b_prev : Param (m + 1) → Space (m + 1) → ℂ)
    (v : Space m) (t : ℝ) : ℂ :=
  ∫ u' : ℝ, φ_base (t - u') * pieceG2A φ_prev ζ J N₀ D Z U θ ψ_θ Γ_θ T S_Q a b_prev v u'

private def pieceP3A {m : ℕ} (φ_base φ_prev : SchwartzMap ℝ ℂ) (ζ : ℝ → ℝ) (J : ℕ)
    (D Z : ℝ) (U : Space (m + 1) ≃ₗᵢ[ℝ] Space (m + 1)) (θ : Space (m + 1))
    (ψ_θ : Space (m + 1) → ℝ) (Γ_θ : Param (m + 1) → ℂ)
    (T : Finset (Param (m + 1))) (S_dense_Q : Finset (((Fin (m + 1) → ℤ) × ℤ) × ℤ))
    (a : Param (m + 1) → ℂ) (b_prev : Param (m + 1) → Space (m + 1) → ℂ)
    (v : Space m) (t : ℝ) : ℂ :=
  ∫ u' : ℝ, φ_base (t - u') * pieceG3A φ_prev ζ J D Z U θ ψ_θ Γ_θ T S_dense_Q a b_prev v u'

private def pieceP4A {m : ℕ} (φ_base φ_prev : SchwartzMap ℝ ℂ) (ζ : ℝ → ℝ) (J : ℕ)
    (D Z : ℝ) (U : Space (m + 1) ≃ₗᵢ[ℝ] Space (m + 1)) (θ : Space (m + 1))
    (ψ_θ : Space (m + 1) → ℝ) (Γ_θ : Param (m + 1) → ℂ)
    (T : Finset (Param (m + 1))) (S_nd_Q : Finset (((Fin (m + 1) → ℤ) × ℤ) × ℤ))
    (a : Param (m + 1) → ℂ) (b_prev : Param (m + 1) → Space (m + 1) → ℂ)
    (v : Space m) (t : ℝ) : ℂ :=
  ∑ I ∈ S_nd_Q, ∫ s' : ℝ,
    φ_base (t - piProj (capOmegaUA D U v) (cubeAnchorA Z I.1 + ((0 : Space (m + 1)), (I.2 : ℝ))) - s') *
      ftildeA φ_prev ζ J D Z U θ ψ_θ Γ_θ T a b_prev I v s'

set_option maxHeartbeats 600000 in
private lemma step3_decomp_hd {m : ℕ}
    (φ_base φ_prev : SchwartzMap ℝ ℂ) (ζ : ℝ → ℝ)
    (hζ_cd : ContDiff ℝ (∞ : WithTop ℕ∞) ζ)
    (hζ_01 : ∀ x, 0 ≤ ζ x ∧ ζ x ≤ 1)
    (hmultilin : ∀ (r : ℕ) (L : ContinuousMultilinearMap ℝ (fun _ : Fin r => Param (m + 1)) ℂ) (Δ : Param (m + 1)),
      L (fun _ => Δ) = ∑ β : Fin r → Fin (m + 2), (((∏ q : Fin r, paramCoordA (m + 1) (β q) Δ : ℝ) : ℂ)) *
        L (fun q => paramBasisA (m + 1) (β q)))
    (J N₀ : ℕ) (D Z : ℝ) (hD : 100 ≤ D)
    (U : Space (m + 1) ≃ₗᵢ[ℝ] Space (m + 1)) (θ : Space (m + 1))
    (ψ_θ : Space (m + 1) → ℝ) (Γ_θ : Param (m + 1) → ℂ)
    (T Q_T : Finset (Param (m + 1))) (a : Param (m + 1) → ℂ) (b_prev : Param (m + 1) → Space (m + 1) → ℂ)
    (dense_θ : Finset (((Fin (m + 1) → ℤ) × ℤ) × ℤ))
    (hS_Q_sub : ∀ ν ∈ Q_T.image (cubeIdxA Z), Q_T.filter (fun P => cubeIdxA Z P = ν) = T.filter (fun P => cubeIdxA Z P = ν))
    (M_β : ℕ → ℝ) (hMβ1 : ∀ r, 1 ≤ M_β r)
    (hv_bd : ∀ ν r β_i s, ‖vCoeffA D Z θ Γ_θ ν r β_i s‖ ≤ 2 + M_β r)
    (hv_repro : ∀ ν r β_i (x w : ℝ),
      ∫ s : ℝ, φ_base (x - s) * (vCoeffA D Z θ Γ_θ ν r β_i s * φ_prev (s - w)) = vCoeffA D Z θ Γ_θ ν r β_i w * φ_base (x - w))
    (hv_cont : ∀ ν r β_i, Continuous (vCoeffA D Z θ Γ_θ ν r β_i))
    (hχ_far_cont : Continuous (chiFarA ζ N₀))
    (hχ_far_01 : ∀ s : ℝ, 0 ≤ chiFarA ζ N₀ s ∧ chiFarA ζ N₀ s ≤ 1)
    (hhterm_int : ∀ ν r β_i v, Integrable (fun s : ℝ => vCoeffA D Z θ Γ_θ ν r β_i s * hTermUA φ_prev D Z U θ T a b_prev ν r β_i v s) volume)
    (v : Space m) (hv : ‖v‖ < 3) (t : ℝ) :
    let S_Q := Q_T.image (cubeIdxA Z)
    let S_all_Q := S_Q ×ˢ Finset.Icc (-(N₀ : ℤ)) (N₀ : ℤ)
    let S_dense_Q := S_all_Q.filter (fun I => I ∈ dense_θ)
    let S_nd_Q := S_all_Q.filter (fun I => I ∉ dense_θ)
    ((ψ_θ (capOmegaUA D U v) : ℝ) : ℂ) * ∑ P ∈ Q_T,
      a P * b_prev P (capOmegaUA D U v) * ((1 : ℂ) - Γ_θ (chartLA D θ P)) *
        φ_base (t - piProj (capOmegaUA D U v) P) =
    pieceP1A φ_base J D Z U θ ψ_θ Γ_θ T S_Q a b_prev v t +
    pieceP2A φ_base φ_prev ζ J N₀ D Z U θ ψ_θ Γ_θ T S_Q a b_prev v t +
    pieceP3A φ_base φ_prev ζ J D Z U θ ψ_θ Γ_θ T S_dense_Q a b_prev v t +
    pieceP4A φ_base φ_prev ζ J D Z U θ ψ_θ Γ_θ T S_nd_Q a b_prev v t := by
  intro S_Q S_all_Q S_dense_Q S_nd_Q
  let P_idx : ((Fin (m + 1) → ℤ) × ℤ) × ℤ → Param (m + 1) := fun I => cubeAnchorA Z I.1 + ((0 : Space (m + 1)), (I.2 : ℝ))
  let b_θ := bThetaA Γ_θ
  let v_coeff := vCoeffA D Z θ Γ_θ
  let ΔP_u := deltaPUA D Z U θ
  let ΔP_s := deltaPSA D Z U θ
  let R_J := remJA D Z U θ Γ_θ J
  let h_term_u := hTermUA φ_prev D Z U θ T a b_prev
  let h_term_s := hTermSA φ_prev D Z U θ T a b_prev
  let χ_far := chiFarA ζ N₀
  let G2 := pieceG2A φ_prev ζ J N₀ D Z U θ ψ_θ Γ_θ T S_Q a b_prev
  let G3 := pieceG3A φ_prev ζ J D Z U θ ψ_θ Γ_θ T S_dense_Q a b_prev
  let ftilde := ftildeA φ_prev ζ J D Z U θ ψ_θ Γ_θ T a b_prev
  let P1 := pieceP1A φ_base J D Z U θ ψ_θ Γ_θ T S_Q a b_prev
  let P2 := pieceP2A φ_base φ_prev ζ J N₀ D Z U θ ψ_θ Γ_θ T S_Q a b_prev
  let P3 := pieceP3A φ_base φ_prev ζ J D Z U θ ψ_θ Γ_θ T S_dense_Q a b_prev
  let P4 := pieceP4A φ_base φ_prev ζ J D Z U θ ψ_θ Γ_θ T S_nd_Q a b_prev
  have hfib : ∑ P ∈ Q_T, a P * b_prev P (capOmegaUA D U v) * b_θ (chartLA D θ P) * φ_base (t - piProj (capOmegaUA D U v) P) =
      ∑ ν ∈ S_Q, ∑ P ∈ T.filter (fun P => cubeIdxA Z P = ν),
        a P * b_prev P (capOmegaUA D U v) * b_θ (chartLA D θ P) * φ_base (t - piProj (capOmegaUA D U v) P) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := cubeIdxA Z) (t := S_Q) (fun P hP => Finset.mem_image_of_mem _ hP)]
    exact Finset.sum_congr rfl fun ν hν => by rw [hS_Q_sub ν hν]
  -- Split `b_θ = R_J + Taylor main`:
  have hsplit_P : ∀ ν ∈ S_Q, ∑ P ∈ T.filter (fun P => cubeIdxA Z P = ν),
        a P * b_prev P (capOmegaUA D U v) * b_θ (chartLA D θ P) * φ_base (t - piProj (capOmegaUA D U v) P) =
      (∑ P ∈ T.filter (fun P => cubeIdxA Z P = ν),
        a P * b_prev P (capOmegaUA D U v) * R_J ν P v * φ_base (t - piProj (capOmegaUA D U v) P)) +
      ∑ r ∈ Finset.range J, (((r.factorial : ℝ)⁻¹ : ℝ) : ℂ) * ∑ β_i : Fin r → Fin (m + 2),
        ∫ s : ℝ, φ_base (t - piProj (capOmegaUA D U v) (cubeAnchorA Z ν) - s) * (v_coeff ν r β_i s * h_term_u ν r β_i v s) := by
    intro ν _
    have hterm_eq : ∀ P ∈ T.filter (fun P => cubeIdxA Z P = ν),
        a P * b_prev P (capOmegaUA D U v) * b_θ (chartLA D θ P) * φ_base (t - piProj (capOmegaUA D U v) P) =
        a P * b_prev P (capOmegaUA D U v) * R_J ν P v * φ_base (t - piProj (capOmegaUA D U v) P) +
        ∑ r ∈ Finset.range J, (((r.factorial : ℝ)⁻¹ : ℝ) : ℂ) * ∑ β_i : Fin r → Fin (m + 2),
          ∫ s : ℝ, φ_base (t - piProj (capOmegaUA D U v) (cubeAnchorA Z ν) - s) *
            (v_coeff ν r β_i s * (a P * b_prev P (capOmegaUA D U v) *
              (((∏ q : Fin r, paramCoordA (m + 1) (β_i q) (ΔP_u ν P v) : ℝ) : ℂ)) *
              φ_prev (s - piProj (capOmegaUA D U v) (P - cubeAnchorA Z ν)))) := by
      intro P _
      have hb_eq : b_θ (chartLA D θ P) = R_J ν P v + ∑ r ∈ Finset.range J, (((r.factorial : ℝ)⁻¹ : ℝ) : ℂ) *
          ∑ β_i : Fin r → Fin (m + 2),
            (((∏ q : Fin r, paramCoordA (m + 1) (β_i q) (ΔP_u ν P v) : ℝ) : ℂ)) *
            v_coeff ν r β_i (piProj (capOmegaUA D U v) (P - cubeAnchorA Z ν)) := by
        dsimp only [R_J, v_coeff, remJA, vCoeffA]
        have hml : ∑ r ∈ Finset.range J, (((r.factorial : ℝ)⁻¹ : ℝ) : ℂ) *
            (iteratedFDeriv ℝ r b_θ ((chartLA D θ (cubeAnchorA Z ν)).1,
              (chartLA D θ (cubeAnchorA Z ν)).2 + piProj (capOmegaUA D U v) (P - cubeAnchorA Z ν)) (fun _ => ΔP_u ν P v)) =
            ∑ r ∈ Finset.range J, (((r.factorial : ℝ)⁻¹ : ℝ) : ℂ) *
              ∑ β_i : Fin r → Fin (m + 2),
                (((∏ q : Fin r, paramCoordA (m + 1) (β_i q) (ΔP_u ν P v) : ℝ) : ℂ)) *
                (iteratedFDeriv ℝ r b_θ ((chartLA D θ (cubeAnchorA Z ν)).1,
                  (chartLA D θ (cubeAnchorA Z ν)).2 + piProj (capOmegaUA D U v) (P - cubeAnchorA Z ν))
                  (fun q => paramBasisA (m + 1) (β_i q))) :=
          Finset.sum_congr rfl fun r _ => by congr 1; exact hmultilin r _ _
        rw [hml, sub_add_cancel]
      rw [hb_eq, mul_add, add_mul]; congr 1
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ => ?_
      have h_lhs : a P * b_prev P (capOmegaUA D U v) * ((((r.factorial : ℝ)⁻¹ : ℝ) : ℂ) *
          ∑ β_i : Fin r → Fin (m + 2), (((∏ q : Fin r, paramCoordA (m + 1) (β_i q) (ΔP_u ν P v) : ℝ) : ℂ)) *
            v_coeff ν r β_i (piProj (capOmegaUA D U v) (P - cubeAnchorA Z ν))) *
          φ_base (t - piProj (capOmegaUA D U v) P) =
          (((r.factorial : ℝ)⁻¹ : ℝ) : ℂ) * ∑ β_i : Fin r → Fin (m + 2),
            (a P * b_prev P (capOmegaUA D U v) * (((∏ q : Fin r, paramCoordA (m + 1) (β_i q) (ΔP_u ν P v) : ℝ) : ℂ))) *
              (v_coeff ν r β_i (piProj (capOmegaUA D U v) (P - cubeAnchorA Z ν)) * φ_base (t - piProj (capOmegaUA D U v) P)) := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
      rw [h_lhs]; congr 1
      refine Finset.sum_congr rfl fun β_i _ => ?_
      have hsub_pi : (t - piProj (capOmegaUA D U v) (cubeAnchorA Z ν)) - piProj (capOmegaUA D U v) (P - cubeAnchorA Z ν) =
          t - piProj (capOmegaUA D U v) P := by
        unfold piProj; simp only [Prod.fst_sub, Prod.snd_sub, inner_sub_left]; ring
      have hrep := hv_repro ν r β_i (t - piProj (capOmegaUA D U v) (cubeAnchorA Z ν))
        (piProj (capOmegaUA D U v) (P - cubeAnchorA Z ν))
      rw [hsub_pi] at hrep
      have hpull : ∫ s : ℝ, φ_base (t - piProj (capOmegaUA D U v) (cubeAnchorA Z ν) - s) *
          (v_coeff ν r β_i s * (a P * b_prev P (capOmegaUA D U v) *
            (((∏ q : Fin r, paramCoordA (m + 1) (β_i q) (ΔP_u ν P v) : ℝ) : ℂ)) *
            φ_prev (s - piProj (capOmegaUA D U v) (P - cubeAnchorA Z ν)))) =
          (a P * b_prev P (capOmegaUA D U v) * (((∏ q : Fin r, paramCoordA (m + 1) (β_i q) (ΔP_u ν P v) : ℝ) : ℂ))) *
          ∫ s : ℝ, φ_base (t - piProj (capOmegaUA D U v) (cubeAnchorA Z ν) - s) *
            (v_coeff ν r β_i s * φ_prev (s - piProj (capOmegaUA D U v) (P - cubeAnchorA Z ν))) := by
        rw [← integral_const_mul]; refine integral_congr_ae (Eventually.of_forall fun s => by ring)
      rw [hpull, hrep]
    rw [Finset.sum_congr rfl hterm_eq, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← Finset.mul_sum]; congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun β_i _ => ?_
    rw [← integral_finsetSumA]
    · refine integral_congr_ae (Eventually.of_forall fun s => ?_)
      dsimp only [h_term_u, hTermUA]; rw [Finset.mul_sum, Finset.mul_sum]
    · intro P _
      obtain ⟨C0, hC0⟩ : ∃ C : ℝ, ∀ y, ‖φ_base y‖ ≤ C :=
        ⟨_, fun y => by simpa [norm_iteratedFDeriv_zero] using
          SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (0, 0)) le_rfl le_rfl φ_base y⟩
      let cP := a P * b_prev P (capOmegaUA D U v) * (((∏ q : Fin r, paramCoordA (m + 1) (β_i q) (ΔP_u ν P v) : ℝ) : ℂ))
      refine ((φ_prev.integrable.norm.comp_sub_right (piProj (capOmegaUA D U v) (P - cubeAnchorA Z ν))).const_mul
        (max 0 C0 * (2 + M_β r) * ‖cP‖)).mono'
        ((φ_base.continuous.comp (continuous_const.sub continuous_id)).mul
          ((hv_cont ν r β_i).mul (continuous_const.mul (φ_prev.continuous.comp (continuous_id.sub continuous_const))))).aestronglyMeasurable
        (Eventually.of_forall fun s => by
          change ‖φ_base _ * (v_coeff ν r β_i s * (cP * φ_prev _))‖ ≤ _
          rw [norm_mul, norm_mul, norm_mul, ← mul_assoc, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul ((hC0 _).trans (le_max_right _ _)) (hv_bd ν r β_i s) (norm_nonneg _) (le_max_left _ _))
            (norm_nonneg _)) (norm_nonneg _))
  -- Helper for boundedness of `φ_base`:
  obtain ⟨Cφb0, hCφb0⟩ : ∃ C : ℝ, ∀ y, ‖φ_base y‖ ≤ C :=
    ⟨_, fun y => by simpa [norm_iteratedFDeriv_zero] using
      SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (0, 0)) le_rfl le_rfl φ_base y⟩
  have hφ_vh_int : ∀ ν r β_i (w : ℝ → ℝ), Continuous w → (∀ s, |w s| ≤ 1) →
      Integrable (fun s : ℝ => φ_base (t - piProj (capOmegaUA D U v) (cubeAnchorA Z ν) - s) *
        (((w s : ℝ) : ℂ) * (v_coeff ν r β_i s * h_term_u ν r β_i v s))) volume := fun ν r β_i w hw hw1 => by
    refine ((hhterm_int ν r β_i v).norm.const_mul (max 0 Cφb0)).mono'
      ((φ_base.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.mul
        ((Complex.continuous_ofReal.comp hw).aestronglyMeasurable.mul (hhterm_int ν r β_i v).aestronglyMeasurable))
      (Eventually.of_forall fun s => by
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have h1 : ‖φ_base (t - piProj (capOmegaUA D U v) (cubeAnchorA Z ν) - s)‖ ≤ max 0 Cφb0 :=
          (hCφb0 _).trans (le_max_right _ _)
        have h2 : |w s| * ‖v_coeff ν r β_i s * h_term_u ν r β_i v s‖ ≤ ‖v_coeff ν r β_i s * h_term_u ν r β_i v s‖ := by
          nlinarith [hw1 s, norm_nonneg (v_coeff ν r β_i s * h_term_u ν r β_i v s)]
        exact mul_le_mul h1 h2 (by positivity) (le_max_left _ _))
  -- Helper for `∫ u', φ_base (t - u') * (w (u' - c) * vh (u' - c))` = `∫ s, φ_base (t - c - s) * (w s * vh s)`:
  have hshift_int : ∀ ν r β_i (w : ℝ → ℝ),
      ∫ s : ℝ, φ_base (t - piProj (capOmegaUA D U v) (cubeAnchorA Z ν) - s) *
        (((w s : ℝ) : ℂ) * (v_coeff ν r β_i s * h_term_u ν r β_i v s)) =
      ∫ u' : ℝ, φ_base (t - u') *
        (((w (u' - piProj (capOmegaUA D U v) (cubeAnchorA Z ν)) : ℝ) : ℂ) *
          (v_coeff ν r β_i (u' - piProj (capOmegaUA D U v) (cubeAnchorA Z ν)) *
            h_term_u ν r β_i v (u' - piProj (capOmegaUA D U v) (cubeAnchorA Z ν)))) := fun ν r β_i w => by
    have hsh := integral_sub_right_eq_self (μ := (volume : Measure ℝ))
      (fun s : ℝ => φ_base (t - piProj (capOmegaUA D U v) (cubeAnchorA Z ν) - s) *
        (((w s : ℝ) : ℂ) * (v_coeff ν r β_i s * h_term_u ν r β_i v s)))
      (piProj (capOmegaUA D U v) (cubeAnchorA Z ν))
    rw [← hsh]
    refine integral_congr_ae (Eventually.of_forall fun u' => ?_)
    congr 2; ring
  -- Split each `(ν, r, β_i)` integral via `1 = χ_far s + ∑_{|n| ≤ N₀} ζ (s - n)`:
  have hsplit_1 : ∀ ν r β_i,
      ∫ s : ℝ, φ_base (t - piProj (capOmegaUA D U v) (cubeAnchorA Z ν) - s) * (v_coeff ν r β_i s * h_term_u ν r β_i v s) =
      (∫ u' : ℝ, φ_base (t - u') *
        (((χ_far (u' - piProj (capOmegaUA D U v) (cubeAnchorA Z ν)) : ℝ) : ℂ) *
          v_coeff ν r β_i (u' - piProj (capOmegaUA D U v) (cubeAnchorA Z ν)) *
          h_term_u ν r β_i v (u' - piProj (capOmegaUA D U v) (cubeAnchorA Z ν)))) +
      ∑ n ∈ Finset.Icc (-(N₀ : ℤ)) (N₀ : ℤ),
        ∫ s : ℝ, φ_base (t - piProj (capOmegaUA D U v) (cubeAnchorA Z ν) - s) *
          (((ζ (s - (n : ℝ)) : ℝ) : ℂ) * (v_coeff ν r β_i s * h_term_u ν r β_i v s)) := by
    intro ν r β_i
    have hpt1 : ∀ s : ℝ, φ_base (t - piProj (capOmegaUA D U v) (cubeAnchorA Z ν) - s) *
        (v_coeff ν r β_i s * h_term_u ν r β_i v s) =
        φ_base (t - piProj (capOmegaUA D U v) (cubeAnchorA Z ν) - s) *
          (((χ_far s : ℝ) : ℂ) * (v_coeff ν r β_i s * h_term_u ν r β_i v s)) +
        ∑ n ∈ Finset.Icc (-(N₀ : ℤ)) (N₀ : ℤ),
          φ_base (t - piProj (capOmegaUA D U v) (cubeAnchorA Z ν) - s) *
            (((ζ (s - (n : ℝ)) : ℝ) : ℂ) * (v_coeff ν r β_i s * h_term_u ν r β_i v s)) := fun s => by
      have h1 : ((χ_far s : ℝ) : ℂ) + ∑ n ∈ Finset.Icc (-(N₀ : ℤ)) (N₀ : ℤ), ((ζ (s - (n : ℝ)) : ℝ) : ℂ) = 1 := by
        dsimp only [χ_far, chiFarA]; push_cast; ring
      rw [← Finset.mul_sum, ← Finset.sum_mul, ← mul_add, ← add_mul, h1, one_mul]
    have hint_sum : Integrable (fun s : ℝ => ∑ n ∈ Finset.Icc (-(N₀ : ℤ)) (N₀ : ℤ),
        φ_base (t - piProj (capOmegaUA D U v) (cubeAnchorA Z ν) - s) *
          (((ζ (s - (n : ℝ)) : ℝ) : ℂ) * (v_coeff ν r β_i s * h_term_u ν r β_i v s))) volume := by
      have hall : ∀ S : Finset ℤ, (∀ n ∈ S, Integrable (fun s : ℝ =>
          φ_base (t - piProj (capOmegaUA D U v) (cubeAnchorA Z ν) - s) *
            (((ζ (s - (n : ℝ)) : ℝ) : ℂ) * (v_coeff ν r β_i s * h_term_u ν r β_i v s))) volume) →
          Integrable (fun s : ℝ => ∑ n ∈ S,
            φ_base (t - piProj (capOmegaUA D U v) (cubeAnchorA Z ν) - s) *
              (((ζ (s - (n : ℝ)) : ℝ) : ℂ) * (v_coeff ν r β_i s * h_term_u ν r β_i v s))) volume := by
        intro S; induction S using Finset.induction_on with
        | empty => intro _; simp
        | @insert a S ha ih =>
          intro hS
          rw [show (fun s : ℝ => ∑ n ∈ insert a S, _) = fun s => _ + ∑ n ∈ S, _ from funext fun s => Finset.sum_insert ha]
          exact (hS a (Finset.mem_insert_self _ _)).add (ih fun n hn => hS n (Finset.mem_insert_of_mem hn))
      exact hall _ fun n _ => hφ_vh_int ν r β_i (fun s => ζ (s - (n : ℝ)))
        (hζ_cd.continuous.comp (continuous_id.sub continuous_const))
        (fun s => by rw [abs_of_nonneg (hζ_01 _).1]; exact (hζ_01 _).2)
    rw [show (fun s : ℝ => φ_base (t - piProj (capOmegaUA D U v) (cubeAnchorA Z ν) - s) *
        (v_coeff ν r β_i s * h_term_u ν r β_i v s)) = _ from funext hpt1,
      integral_add (hφ_vh_int ν r β_i χ_far hχ_far_cont
        (fun s => by rw [abs_of_nonneg (hχ_far_01 s).1]; exact (hχ_far_01 s).2)) hint_sum,
      integral_finsetSumA (Finset.Icc (-(N₀ : ℤ)) (N₀ : ℤ))
        (fun n s => φ_base (t - piProj (capOmegaUA D U v) (cubeAnchorA Z ν) - s) *
          (((ζ (s - (n : ℝ)) : ℝ) : ℂ) * (v_coeff ν r β_i s * h_term_u ν r β_i v s)))
        (fun n _ => hφ_vh_int ν r β_i (fun s => ζ (s - (n : ℝ)))
          (hζ_cd.continuous.comp (continuous_id.sub continuous_const))
          (fun s => by rw [abs_of_nonneg (hζ_01 _).1]; exact (hζ_01 _).2))]
    congr 1
    rw [hshift_int ν r β_i χ_far]
    exact integral_congr_ae (Eventually.of_forall fun u' => by ring)
  -- Assemble `P2`, `P3`, `P4`!
  have hP2_eq : ((ψ_θ (capOmegaUA D U v) : ℝ) : ℂ) * ∑ ν ∈ S_Q, ∑ r ∈ Finset.range J,
        (((r.factorial : ℝ)⁻¹ : ℝ) : ℂ) * ∑ β_i : Fin r → Fin (m + 2),
          ∫ u' : ℝ, φ_base (t - u') *
            (((χ_far (u' - piProj (capOmegaUA D U v) (cubeAnchorA Z ν)) : ℝ) : ℂ) *
              v_coeff ν r β_i (u' - piProj (capOmegaUA D U v) (cubeAnchorA Z ν)) *
              h_term_u ν r β_i v (u' - piProj (capOmegaUA D U v) (cubeAnchorA Z ν))) = P2 v t := by
    have hint_u : ∀ ν r β_i, Integrable (fun u' : ℝ => φ_base (t - u') *
        (((χ_far (u' - piProj (capOmegaUA D U v) (cubeAnchorA Z ν)) : ℝ) : ℂ) *
          v_coeff ν r β_i (u' - piProj (capOmegaUA D U v) (cubeAnchorA Z ν)) *
          h_term_u ν r β_i v (u' - piProj (capOmegaUA D U v) (cubeAnchorA Z ν)))) volume := fun ν r β_i => by
      have h1 := (hφ_vh_int ν r β_i χ_far hχ_far_cont
        (fun s => by rw [abs_of_nonneg (hχ_far_01 s).1]; exact (hχ_far_01 s).2)).comp_sub_right
        (piProj (capOmegaUA D U v) (cubeAnchorA Z ν))
      refine h1.congr (Eventually.of_forall fun u' => ?_)
      dsimp only; rw [show t - piProj (capOmegaUA D U v) (cubeAnchorA Z ν) -
        (u' - piProj (capOmegaUA D U v) (cubeAnchorA Z ν)) = t - u' by ring]; ring
    have h1 : ∀ ν r, (((r.factorial : ℝ)⁻¹ : ℝ) : ℂ) * ∑ β_i : Fin r → Fin (m + 2),
        ∫ u' : ℝ, φ_base (t - u') *
          (((χ_far (u' - piProj (capOmegaUA D U v) (cubeAnchorA Z ν)) : ℝ) : ℂ) *
            v_coeff ν r β_i (u' - piProj (capOmegaUA D U v) (cubeAnchorA Z ν)) *
            h_term_u ν r β_i v (u' - piProj (capOmegaUA D U v) (cubeAnchorA Z ν))) =
        ∫ u' : ℝ, φ_base (t - u') * ((((r.factorial : ℝ)⁻¹ : ℝ) : ℂ) * ∑ β_i : Fin r → Fin (m + 2),
          ((χ_far (u' - piProj (capOmegaUA D U v) (cubeAnchorA Z ν)) : ℝ) : ℂ) *
            v_coeff ν r β_i (u' - piProj (capOmegaUA D U v) (cubeAnchorA Z ν)) *
            h_term_u ν r β_i v (u' - piProj (capOmegaUA D U v) (cubeAnchorA Z ν))) := fun ν r => by
      rw [← integral_finsetSumA Finset.univ _ (fun β_i _ => hint_u ν r β_i), ← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun u' => by dsimp only; rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring)
    have h2 : ∀ ν, ∑ r ∈ Finset.range J, (((r.factorial : ℝ)⁻¹ : ℝ) : ℂ) * ∑ β_i : Fin r → Fin (m + 2),
        ∫ u' : ℝ, φ_base (t - u') *
          (((χ_far (u' - piProj (capOmegaUA D U v) (cubeAnchorA Z ν)) : ℝ) : ℂ) *
            v_coeff ν r β_i (u' - piProj (capOmegaUA D U v) (cubeAnchorA Z ν)) *
            h_term_u ν r β_i v (u' - piProj (capOmegaUA D U v) (cubeAnchorA Z ν))) =
        ∫ u' : ℝ, φ_base (t - u') * (∑ r ∈ Finset.range J, (((r.factorial : ℝ)⁻¹ : ℝ) : ℂ) *
          ∑ β_i : Fin r → Fin (m + 2),
            ((χ_far (u' - piProj (capOmegaUA D U v) (cubeAnchorA Z ν)) : ℝ) : ℂ) *
              v_coeff ν r β_i (u' - piProj (capOmegaUA D U v) (cubeAnchorA Z ν)) *
              h_term_u ν r β_i v (u' - piProj (capOmegaUA D U v) (cubeAnchorA Z ν))) := fun ν => by
      rw [Finset.sum_congr rfl fun r _ => h1 ν r, ← integral_finsetSumA]
      · exact integral_congr_ae (Eventually.of_forall fun u' => by dsimp only; rw [Finset.mul_sum])
      · intro r _
        have hsum_int := integrable_finsetSumA (Finset.univ : Finset (Fin r → Fin (m + 2))) fun β_i _ => hint_u ν r β_i
        refine (hsum_int.const_mul (((r.factorial : ℝ)⁻¹ : ℝ) : ℂ)).congr (Eventually.of_forall fun u' => ?_)
        dsimp only; rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
    rw [Finset.sum_congr rfl fun ν _ => h2 ν, ← integral_finsetSumA]
    · rw [← integral_const_mul]; dsimp only [P2, G2, pieceP2A, pieceG2A]
      exact integral_congr_ae (Eventually.of_forall fun u' => by
        dsimp only; rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun _ _ => by ring)
    · intro ν _
      refine (integrable_finsetSumA (Finset.range J) fun r _ => ?_).congr (Eventually.of_forall fun u' => by dsimp only; rw [Finset.mul_sum])
      have hsum_int := integrable_finsetSumA (Finset.univ : Finset (Fin r → Fin (m + 2))) fun β_i _ => hint_u ν r β_i
      refine (hsum_int.const_mul (((r.factorial : ℝ)⁻¹ : ℝ) : ℂ)).congr (Eventually.of_forall fun u' => ?_)
      dsimp only; rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
  have hP3_eq : ((ψ_θ (capOmegaUA D U v) : ℝ) : ℂ) * ∑ I ∈ S_dense_Q, ∑ r ∈ Finset.range J,
        (((r.factorial : ℝ)⁻¹ : ℝ) : ℂ) * ∑ β_i : Fin r → Fin (m + 2),
          ∫ s : ℝ, φ_base (t - piProj (capOmegaUA D U v) (cubeAnchorA Z I.1) - s) *
            (((ζ (s - (I.2 : ℝ)) : ℝ) : ℂ) * (v_coeff I.1 r β_i s * h_term_u I.1 r β_i v s)) = P3 v t := by
    have hint_u : ∀ I : (((Fin (m + 1) → ℤ) × ℤ) × ℤ), ∀ r β_i, Integrable (fun u' : ℝ => φ_base (t - u') *
        (((ζ (u' - piProj (capOmegaUA D U v) (cubeAnchorA Z I.1) - (I.2 : ℝ)) : ℝ) : ℂ) *
          v_coeff I.1 r β_i (u' - piProj (capOmegaUA D U v) (cubeAnchorA Z I.1)) *
          h_term_u I.1 r β_i v (u' - piProj (capOmegaUA D U v) (cubeAnchorA Z I.1)))) volume := fun I r β_i => by
      have h1 := (hφ_vh_int I.1 r β_i (fun s => ζ (s - (I.2 : ℝ)))
        (hζ_cd.continuous.comp (continuous_id.sub continuous_const))
        (fun s => by rw [abs_of_nonneg (hζ_01 _).1]; exact (hζ_01 _).2)).comp_sub_right
        (piProj (capOmegaUA D U v) (cubeAnchorA Z I.1))
      refine h1.congr (Eventually.of_forall fun u' => ?_)
      dsimp only; rw [show t - piProj (capOmegaUA D U v) (cubeAnchorA Z I.1) -
        (u' - piProj (capOmegaUA D U v) (cubeAnchorA Z I.1)) = t - u' by ring]; ring
    have hrewI : ∀ I ∈ S_dense_Q, ∑ r ∈ Finset.range J, (((r.factorial : ℝ)⁻¹ : ℝ) : ℂ) *
        ∑ β_i : Fin r → Fin (m + 2),
          ∫ s : ℝ, φ_base (t - piProj (capOmegaUA D U v) (cubeAnchorA Z I.1) - s) *
            (((ζ (s - (I.2 : ℝ)) : ℝ) : ℂ) * (v_coeff I.1 r β_i s * h_term_u I.1 r β_i v s)) =
        ∫ u' : ℝ, φ_base (t - u') * (∑ r ∈ Finset.range J, (((r.factorial : ℝ)⁻¹ : ℝ) : ℂ) *
          ∑ β_i : Fin r → Fin (m + 2),
            ((ζ (u' - piProj (capOmegaUA D U v) (cubeAnchorA Z I.1) - (I.2 : ℝ)) : ℝ) : ℂ) *
              v_coeff I.1 r β_i (u' - piProj (capOmegaUA D U v) (cubeAnchorA Z I.1)) *
              h_term_u I.1 r β_i v (u' - piProj (capOmegaUA D U v) (cubeAnchorA Z I.1))) := fun I _ => by
      have h1 : ∀ r, (((r.factorial : ℝ)⁻¹ : ℝ) : ℂ) * ∑ β_i : Fin r → Fin (m + 2),
          ∫ s : ℝ, φ_base (t - piProj (capOmegaUA D U v) (cubeAnchorA Z I.1) - s) *
            (((ζ (s - (I.2 : ℝ)) : ℝ) : ℂ) * (v_coeff I.1 r β_i s * h_term_u I.1 r β_i v s)) =
          ∫ u' : ℝ, φ_base (t - u') * ((((r.factorial : ℝ)⁻¹ : ℝ) : ℂ) * ∑ β_i : Fin r → Fin (m + 2),
            ((ζ (u' - piProj (capOmegaUA D U v) (cubeAnchorA Z I.1) - (I.2 : ℝ)) : ℝ) : ℂ) *
              v_coeff I.1 r β_i (u' - piProj (capOmegaUA D U v) (cubeAnchorA Z I.1)) *
              h_term_u I.1 r β_i v (u' - piProj (capOmegaUA D U v) (cubeAnchorA Z I.1))) := fun r => by
        have hsh_b : ∀ β_i : Fin r → Fin (m + 2),
            ∫ s : ℝ, φ_base (t - piProj (capOmegaUA D U v) (cubeAnchorA Z I.1) - s) *
              (((ζ (s - (I.2 : ℝ)) : ℝ) : ℂ) * (v_coeff I.1 r β_i s * h_term_u I.1 r β_i v s)) =
            ∫ u' : ℝ, φ_base (t - u') *
              (((ζ (u' - piProj (capOmegaUA D U v) (cubeAnchorA Z I.1) - (I.2 : ℝ)) : ℝ) : ℂ) *
                v_coeff I.1 r β_i (u' - piProj (capOmegaUA D U v) (cubeAnchorA Z I.1)) *
                h_term_u I.1 r β_i v (u' - piProj (capOmegaUA D U v) (cubeAnchorA Z I.1))) := fun β_i => by
          rw [hshift_int I.1 r β_i (fun s => ζ (s - (I.2 : ℝ)))]
          exact integral_congr_ae (Eventually.of_forall fun u' => by ring)
        rw [Finset.sum_congr rfl fun β_i _ => hsh_b β_i,
          ← integral_finsetSumA Finset.univ _ (fun β_i _ => hint_u I r β_i), ← integral_const_mul]
        exact integral_congr_ae (Eventually.of_forall fun u' => by dsimp only; rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring)
      rw [Finset.sum_congr rfl fun r _ => h1 r, ← integral_finsetSumA]
      · exact integral_congr_ae (Eventually.of_forall fun u' => by dsimp only; rw [Finset.mul_sum])
      · intro r _
        have hsum_int := integrable_finsetSumA (Finset.univ : Finset (Fin r → Fin (m + 2))) fun β_i _ => hint_u I r β_i
        refine (hsum_int.const_mul (((r.factorial : ℝ)⁻¹ : ℝ) : ℂ)).congr (Eventually.of_forall fun u' => ?_)
        dsimp only; rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
    rw [Finset.sum_congr rfl hrewI, ← integral_finsetSumA]
    · rw [← integral_const_mul]; dsimp only [P3, G3, pieceP3A, pieceG3A]
      exact integral_congr_ae (Eventually.of_forall fun u' => by
        dsimp only; rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun _ _ => by ring)
    · intro I _
      refine (integrable_finsetSumA (Finset.range J) fun r _ => ?_).congr (Eventually.of_forall fun u' => by dsimp only; rw [Finset.mul_sum])
      have hsum_int := integrable_finsetSumA (Finset.univ : Finset (Fin r → Fin (m + 2))) fun β_i _ => hint_u I r β_i
      refine (hsum_int.const_mul (((r.factorial : ℝ)⁻¹ : ℝ) : ℂ)).congr (Eventually.of_forall fun u' => ?_)
      dsimp only; rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
  have hP4_eq : ((ψ_θ (capOmegaUA D U v) : ℝ) : ℂ) * ∑ I ∈ S_nd_Q, ∑ r ∈ Finset.range J,
        (((r.factorial : ℝ)⁻¹ : ℝ) : ℂ) * ∑ β_i : Fin r → Fin (m + 2),
          ∫ s : ℝ, φ_base (t - piProj (capOmegaUA D U v) (cubeAnchorA Z I.1) - s) *
            (((ζ (s - (I.2 : ℝ)) : ℝ) : ℂ) * (v_coeff I.1 r β_i s * h_term_u I.1 r β_i v s)) = P4 v t := by
    have hcap_eq : capOmegaSmoothA D U v = capOmegaUA D U v :=
      capOmegaSmoothA_eq_capOmegaUA hD U (by linarith)
    have hht_eq : ∀ ν r β_i s, h_term_s ν r β_i v s = h_term_u ν r β_i v s := fun ν r β_i s => by
      dsimp only [h_term_s, h_term_u, ΔP_s, ΔP_u, hTermSA, hTermUA, deltaPSA, deltaPUA]; rw [hcap_eq]
    dsimp only [P4, pieceP4A]; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun I _ => ?_
    have hpi_I : piProj (capOmegaUA D U v) (P_idx I) = piProj (capOmegaUA D U v) (cubeAnchorA Z I.1) + (I.2 : ℝ) := by
      dsimp only [P_idx]; unfold piProj; simp only [Prod.fst_add, Prod.snd_add, inner_add_left, inner_zero_left]; ring
    have hint_s' : ∀ r β_i, Integrable (fun s' : ℝ => φ_base (t - piProj (capOmegaUA D U v) (P_idx I) - s') *
        (((ζ s' : ℝ) : ℂ) * (v_coeff I.1 r β_i ((I.2 : ℝ) + s') * h_term_u I.1 r β_i v ((I.2 : ℝ) + s')))) volume := fun r β_i => by
      have h1 := (hφ_vh_int I.1 r β_i (fun s => ζ (s - (I.2 : ℝ)))
        (hζ_cd.continuous.comp (continuous_id.sub continuous_const))
        (fun s => by rw [abs_of_nonneg (hζ_01 _).1]; exact (hζ_01 _).2)).comp_add_left (I.2 : ℝ)
      refine h1.congr (Eventually.of_forall fun s' => ?_)
      dsimp only; rw [hpi_I, show t - (piProj (capOmegaUA D U v) (cubeAnchorA Z I.1) + (I.2 : ℝ)) - s' =
        t - piProj (capOmegaUA D U v) (cubeAnchorA Z I.1) - ((I.2 : ℝ) + s') by ring, add_sub_cancel_left]
    have h1 : ∀ r, (((r.factorial : ℝ)⁻¹ : ℝ) : ℂ) * ∑ β_i : Fin r → Fin (m + 2),
        ∫ s : ℝ, φ_base (t - piProj (capOmegaUA D U v) (cubeAnchorA Z I.1) - s) *
          (((ζ (s - (I.2 : ℝ)) : ℝ) : ℂ) * (v_coeff I.1 r β_i s * h_term_u I.1 r β_i v s)) =
        ∫ s' : ℝ, φ_base (t - piProj (capOmegaUA D U v) (P_idx I) - s') *
          ((((r.factorial : ℝ)⁻¹ : ℝ) : ℂ) * ∑ β_i : Fin r → Fin (m + 2),
            ((ζ s' : ℝ) : ℂ) * (v_coeff I.1 r β_i ((I.2 : ℝ) + s') * h_term_u I.1 r β_i v ((I.2 : ℝ) + s'))) := fun r => by
      have hsh : ∀ β_i : Fin r → Fin (m + 2),
          ∫ s : ℝ, φ_base (t - piProj (capOmegaUA D U v) (cubeAnchorA Z I.1) - s) *
            (((ζ (s - (I.2 : ℝ)) : ℝ) : ℂ) * (v_coeff I.1 r β_i s * h_term_u I.1 r β_i v s)) =
          ∫ s' : ℝ, φ_base (t - piProj (capOmegaUA D U v) (P_idx I) - s') *
            (((ζ s' : ℝ) : ℂ) * (v_coeff I.1 r β_i ((I.2 : ℝ) + s') * h_term_u I.1 r β_i v ((I.2 : ℝ) + s'))) := fun β_i => by
        rw [← integral_add_left_eq_self (μ := (volume : Measure ℝ)) _ (I.2 : ℝ)]
        refine integral_congr_ae (Eventually.of_forall fun s' => ?_)
        dsimp only; rw [hpi_I, show t - (piProj (capOmegaUA D U v) (cubeAnchorA Z I.1) + (I.2 : ℝ)) - s' =
          t - piProj (capOmegaUA D U v) (cubeAnchorA Z I.1) - ((I.2 : ℝ) + s') by ring, add_sub_cancel_left]
      rw [Finset.sum_congr rfl fun β_i _ => hsh β_i,
        ← integral_finsetSumA Finset.univ _ (fun β_i _ => hint_s' r β_i), ← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun s' => by dsimp only; rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring)
    rw [Finset.sum_congr rfl fun r _ => h1 r, ← integral_finsetSumA]
    · rw [← integral_const_mul]; dsimp only [ftilde, ftildeA]
      refine integral_congr_ae (Eventually.of_forall fun s' => ?_)
      dsimp only [v_coeff, h_term_u, hTermUA, hTermSA, deltaPUA, deltaPSA, P_idx]
      rw [hcap_eq, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun β_i _ => by ring
    · intro r _
      have hsum_int := integrable_finsetSumA (Finset.univ : Finset (Fin r → Fin (m + 2))) fun β_i _ => hint_s' r β_i
      refine (hsum_int.const_mul (((r.factorial : ℝ)⁻¹ : ℝ) : ℂ)).congr (Eventually.of_forall fun s' => ?_)
      dsimp only; rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
  -- Combine `hfib`, `hsplit_P`, `hsplit_1`, `S_all_Q = S_dense_Q ∪ S_nd_Q`, `hP2_eq`, `hP3_eq`, `hP4_eq`:
  change ((ψ_θ (capOmegaUA D U v) : ℝ) : ℂ) * ∑ P ∈ Q_T,
      a P * b_prev P (capOmegaUA D U v) * b_θ (chartLA D θ P) * φ_base (t - piProj (capOmegaUA D U v) P) = P1 v t + P2 v t + P3 v t + P4 v t
  rw [hfib, Finset.sum_congr rfl hsplit_P, Finset.sum_add_distrib, mul_add]
  have htail : ((ψ_θ (capOmegaUA D U v) : ℝ) : ℂ) * ∑ ν ∈ S_Q, ∑ r ∈ Finset.range J,
        (((r.factorial : ℝ)⁻¹ : ℝ) : ℂ) * ∑ β_i : Fin r → Fin (m + 2),
          ∫ s : ℝ, φ_base (t - piProj (capOmegaUA D U v) (cubeAnchorA Z ν) - s) * (v_coeff ν r β_i s * h_term_u ν r β_i v s) =
      P2 v t + P3 v t + P4 v t := by
    have hstep1 : ∑ ν ∈ S_Q, ∑ r ∈ Finset.range J, (((r.factorial : ℝ)⁻¹ : ℝ) : ℂ) * ∑ β_i : Fin r → Fin (m + 2),
          ∫ s : ℝ, φ_base (t - piProj (capOmegaUA D U v) (cubeAnchorA Z ν) - s) * (v_coeff ν r β_i s * h_term_u ν r β_i v s) =
        (∑ ν ∈ S_Q, ∑ r ∈ Finset.range J, (((r.factorial : ℝ)⁻¹ : ℝ) : ℂ) * ∑ β_i : Fin r → Fin (m + 2),
          ∫ u' : ℝ, φ_base (t - u') *
            (((χ_far (u' - piProj (capOmegaUA D U v) (cubeAnchorA Z ν)) : ℝ) : ℂ) *
              v_coeff ν r β_i (u' - piProj (capOmegaUA D U v) (cubeAnchorA Z ν)) *
              h_term_u ν r β_i v (u' - piProj (capOmegaUA D U v) (cubeAnchorA Z ν)))) +
        ∑ I ∈ S_all_Q, ∑ r ∈ Finset.range J, (((r.factorial : ℝ)⁻¹ : ℝ) : ℂ) * ∑ β_i : Fin r → Fin (m + 2),
          ∫ s : ℝ, φ_base (t - piProj (capOmegaUA D U v) (cubeAnchorA Z I.1) - s) *
            (((ζ (s - (I.2 : ℝ)) : ℝ) : ℂ) * (v_coeff I.1 r β_i s * h_term_u I.1 r β_i v s)) := by
      have h1 : ∀ ν ∈ S_Q, ∑ r ∈ Finset.range J, (((r.factorial : ℝ)⁻¹ : ℝ) : ℂ) * ∑ β_i : Fin r → Fin (m + 2),
          ∫ s : ℝ, φ_base (t - piProj (capOmegaUA D U v) (cubeAnchorA Z ν) - s) * (v_coeff ν r β_i s * h_term_u ν r β_i v s) =
          (∑ r ∈ Finset.range J, (((r.factorial : ℝ)⁻¹ : ℝ) : ℂ) * ∑ β_i : Fin r → Fin (m + 2),
            ∫ u' : ℝ, φ_base (t - u') *
              (((χ_far (u' - piProj (capOmegaUA D U v) (cubeAnchorA Z ν)) : ℝ) : ℂ) *
                v_coeff ν r β_i (u' - piProj (capOmegaUA D U v) (cubeAnchorA Z ν)) *
                h_term_u ν r β_i v (u' - piProj (capOmegaUA D U v) (cubeAnchorA Z ν)))) +
          ∑ n ∈ Finset.Icc (-(N₀ : ℤ)) (N₀ : ℤ), ∑ r ∈ Finset.range J, (((r.factorial : ℝ)⁻¹ : ℝ) : ℂ) *
            ∑ β_i : Fin r → Fin (m + 2),
              ∫ s : ℝ, φ_base (t - piProj (capOmegaUA D U v) (cubeAnchorA Z ν) - s) *
                (((ζ (s - (n : ℝ)) : ℝ) : ℂ) * (v_coeff ν r β_i s * h_term_u ν r β_i v s)) := fun ν _ => by
        simp_rw [hsplit_1 ν, Finset.sum_add_distrib, mul_add]
        rw [Finset.sum_add_distrib]; congr 1
        have hsw : ∀ r ∈ Finset.range J, (((r.factorial : ℝ)⁻¹ : ℝ) : ℂ) * ∑ β_i : Fin r → Fin (m + 2),
            ∑ n ∈ Finset.Icc (-(N₀ : ℤ)) (N₀ : ℤ),
              ∫ s : ℝ, φ_base (t - piProj (capOmegaUA D U v) (cubeAnchorA Z ν) - s) *
                (((ζ (s - (n : ℝ)) : ℝ) : ℂ) * (v_coeff ν r β_i s * h_term_u ν r β_i v s)) =
            ∑ n ∈ Finset.Icc (-(N₀ : ℤ)) (N₀ : ℤ), (((r.factorial : ℝ)⁻¹ : ℝ) : ℂ) * ∑ β_i : Fin r → Fin (m + 2),
              ∫ s : ℝ, φ_base (t - piProj (capOmegaUA D U v) (cubeAnchorA Z ν) - s) *
                (((ζ (s - (n : ℝ)) : ℝ) : ℂ) * (v_coeff ν r β_i s * h_term_u ν r β_i v s)) := fun r _ => by
          rw [Finset.sum_comm, Finset.mul_sum]
        rw [Finset.sum_congr rfl hsw, Finset.sum_comm]
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib]; congr 1
      dsimp only [S_all_Q]; rw [Finset.sum_product]
    rw [hstep1, mul_add, hP2_eq]
    have hpart : ∑ I ∈ S_all_Q, ∑ r ∈ Finset.range J, (((r.factorial : ℝ)⁻¹ : ℝ) : ℂ) * ∑ β_i : Fin r → Fin (m + 2),
          ∫ s : ℝ, φ_base (t - piProj (capOmegaUA D U v) (cubeAnchorA Z I.1) - s) *
            (((ζ (s - (I.2 : ℝ)) : ℝ) : ℂ) * (v_coeff I.1 r β_i s * h_term_u I.1 r β_i v s)) =
        (∑ I ∈ S_dense_Q, ∑ r ∈ Finset.range J, (((r.factorial : ℝ)⁻¹ : ℝ) : ℂ) * ∑ β_i : Fin r → Fin (m + 2),
          ∫ s : ℝ, φ_base (t - piProj (capOmegaUA D U v) (cubeAnchorA Z I.1) - s) *
            (((ζ (s - (I.2 : ℝ)) : ℝ) : ℂ) * (v_coeff I.1 r β_i s * h_term_u I.1 r β_i v s))) +
        ∑ I ∈ S_nd_Q, ∑ r ∈ Finset.range J, (((r.factorial : ℝ)⁻¹ : ℝ) : ℂ) * ∑ β_i : Fin r → Fin (m + 2),
          ∫ s : ℝ, φ_base (t - piProj (capOmegaUA D U v) (cubeAnchorA Z I.1) - s) *
            (((ζ (s - (I.2 : ℝ)) : ℝ) : ℂ) * (v_coeff I.1 r β_i s * h_term_u I.1 r β_i v s)) :=
      (Finset.sum_filter_add_sum_filter_not S_all_Q (fun I => I ∈ dense_θ) _).symm
    rw [hpart, mul_add, hP3_eq, hP4_eq, add_assoc]
  rw [htail]; dsimp only [P1, pieceP1A]; ring


set_option maxHeartbeats 600000 in
private lemma step3_piece1_hd {m : ℕ}
    (φ_base : SchwartzMap ℝ ℂ) (J : ℕ) (hJ : 1 ≤ J)
    (htaylor : ∀ (J : ℕ), 1 ≤ J → ∀ (b : Param (m + 1) → ℂ), ContDiff ℝ (∞ : WithTop ℕ∞) b →
      ∀ (W₀ Δ : Param (m + 1)) (M : ℝ), 0 ≤ M →
        (∀ W : Param (m + 1), ‖iteratedFDeriv ℝ J b W‖ ≤ M) →
        ‖b (W₀ + Δ) - ∑ r ∈ Finset.range J, (((r.factorial : ℝ)⁻¹ : ℝ) : ℂ) *
            (iteratedFDeriv ℝ r b W₀ (fun _ => Δ))‖ ≤ ((J.factorial : ℝ)⁻¹) * M * ‖Δ‖ ^ J)
    (D Z X : ℝ) (hD : 100 ≤ D) (hZ : 1 ≤ Z)
    (hZD_X : (Z / D) ^ (2 * J) * (4 * ((m + 2 : ℕ) : ℝ) * X) ^ (m + 2) ≤ 1)
    (U : Space (m + 1) ≃ₗᵢ[ℝ] Space (m + 1)) (θ : Space (m + 1))
    (hθ_sph : θ ∈ unitSphere (m + 1)) (hUθ : U (EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ)) = θ)
    (ψ_θ : Space (m + 1) → ℝ) (hψ_01 : ∀ u, 0 ≤ ψ_θ u ∧ ψ_θ u ≤ 1)
    (Γ_θ : Param (m + 1) → ℂ)
    (T Q_T : Finset (Param (m + 1))) (a : Param (m + 1) → ℂ) (b_prev : Param (m + 1) → Space (m + 1) → ℂ)
    (hQT_sub : ∀ P ∈ Q_T, P ∈ T)
    (ha : ∀ P ∈ T, ‖a P‖ ≤ 1) (hb_norm : ∀ P ∈ T, ∀ u, ‖b_prev P u‖ ≤ 1)
    (hQ_card_le : (Q_T.card : ℝ) ≤ (4 * ((m + 2 : ℕ) : ℝ) * X) ^ (m + 2))
    (hS_Q_sub : ∀ ν ∈ Q_T.image (cubeIdxA Z), Q_T.filter (fun P => cubeIdxA Z P = ν) = T.filter (fun P => cubeIdxA Z P = ν))
    (M_β : ℕ → ℝ) (hMβ1 : ∀ r, 1 ≤ M_β r)
    (hbθ_cd : ContDiff ℝ (∞ : WithTop ℕ∞) (bThetaA Γ_θ))
    (hbθ_der : ∀ r : ℕ, 1 ≤ r → ∀ W : Param (m + 1), iteratedFDeriv ℝ r (bThetaA Γ_θ) W = -(iteratedFDeriv ℝ r Γ_θ W))
    (hΓ_der : ∀ (r : ℕ) (W : Param (m + 1)), ‖iteratedFDeriv ℝ r Γ_θ W‖ ≤ M_β r) :
    let S_Q := Q_T.image (cubeIdxA Z)
    let V_ball : ℝ := 1 + volume.real (Metric.ball (0 : Space m) 3)
    let I_φ2 : ℝ := 1 + ∫ r : ℝ, ‖φ_base r‖ ^ 2
    let C_RJ : ℝ := M_β J * (6 * ((m + 1 : ℕ) : ℝ)) ^ J
    let C_P1 : ℝ := 2 * V_ball * I_φ2 * C_RJ ^ 2
    ∫⁻ v in {w : Space m | ‖w‖ < 3}, ENNReal.ofReal (1 / Real.sqrt (1 - ‖v‖ ^ 2 / D ^ 2)) *
      ∫⁻ t : ℝ, ENNReal.ofReal (‖pieceP1A φ_base J D Z U θ ψ_θ Γ_θ T S_Q a b_prev v t‖ ^ 2) ≤
      ENNReal.ofReal (C_P1 * (Q_T.card : ℝ)) := by
  intro S_Q V_ball I_φ2 C_RJ C_P1
  have hMβ_ge : M_β J ≤ M_β J := le_rfl
  have hIφ2 : 1 ≤ I_φ2 := by dsimp only [I_φ2]; linarith [integral_nonneg (μ := (volume : Measure ℝ)) (fun r : ℝ => sq_nonneg ‖φ_base r‖)]
  have hVball1 : 1 ≤ V_ball := by dsimp only [V_ball, Measure.real]; linarith [ENNReal.toReal_nonneg (a := volume (Metric.ball (0 : Space m) 3))]
  let b_θ := bThetaA Γ_θ
  let ΔP_u := deltaPUA D Z U θ
  let R_J := remJA D Z U θ Γ_θ J
  let P1 := pieceP1A φ_base J D Z U θ ψ_θ Γ_θ T S_Q a b_prev
  have hRJ_bd : ∀ ν ∈ S_Q, ∀ P ∈ T.filter (fun P => cubeIdxA Z P = ν), ∀ v : Space m, ‖v‖ < 3 →
      ‖R_J ν P v‖ ≤ C_RJ * (Z / D) ^ J := by
    intro ν _ P hP v hv
    have hPν : cubeIdxA Z P = ν := (Finset.mem_filter.mp hP).2
    have hW_add : ((chartLA D θ (cubeAnchorA Z ν)).1,
        (chartLA D θ (cubeAnchorA Z ν)).2 + piProj (capOmegaUA D U v) (P - cubeAnchorA Z ν)) + ΔP_u ν P v =
        chartLA D θ P := by
      have h1 : P = cubeAnchorA Z ν + (P - cubeAnchorA Z ν) := by abel
      conv_rhs => rw [h1, chartLA_add]
      dsimp only [ΔP_u, deltaPUA]; refine Prod.ext (by ext i; simp [sub_eq_add_neg]) (by simp [sub_eq_add_neg]; ring)
    have hM_bd : ∀ W, ‖iteratedFDeriv ℝ J b_θ W‖ ≤ M_β J := fun W => by
      rw [hbθ_der J hJ W, norm_neg]
      exact (hΓ_der J W).trans (by exact hMβ_ge)
    have htay := htaylor J hJ b_θ hbθ_cd
      ((chartLA D θ (cubeAnchorA Z ν)).1, (chartLA D θ (cubeAnchorA Z ν)).2 + piProj (capOmegaUA D U v) (P - cubeAnchorA Z ν))
      (ΔP_u ν P v) (M_β J) (by linarith [hMβ1 J]) hM_bd
    rw [hW_add] at htay
    refine htay.trans ?_
    have hinv1 : ((J.factorial : ℝ)⁻¹) ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast Nat.factorial_pos J)
    have hΔ := norm_deltaPA_le hD hZ U θ hθ_sph hUθ hPν hv.le
    have hpow : ‖ΔP_u ν P v‖ ^ J ≤ (6 * ((m + 1 : ℕ) : ℝ)) ^ J * (Z / D) ^ J := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hΔ J
    calc ((J.factorial : ℝ)⁻¹) * M_β J * ‖ΔP_u ν P v‖ ^ J
        ≤ 1 * M_β J * ((6 * ((m + 1 : ℕ) : ℝ)) ^ J * (Z / D) ^ J) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hinv1 (by linarith [hMβ1 J])) hpow (by positivity) (by linarith [hMβ1 J])
      _ = C_RJ * (Z / D) ^ J := by dsimp only [C_RJ]; ring
  have hinner_1 : ∀ v : Space m, ‖v‖ < 3 →
      ∫⁻ t : ℝ, ENNReal.ofReal (‖P1 v t‖ ^ 2) ≤ ENNReal.ofReal (I_φ2 * C_RJ ^ 2 * (Q_T.card : ℝ)) := by
    intro v hv
    have hrew : ∀ t : ℝ, P1 v t = ((ψ_θ (capOmegaUA D U v) : ℝ) : ℂ) * ∑ P ∈ Q_T,
        a P * b_prev P (capOmegaUA D U v) * R_J (cubeIdxA Z P) P v * φ_base (t - piProj (capOmegaUA D U v) P) := fun t => by
      dsimp only [P1, pieceP1A]; congr 1
      rw [← Finset.sum_fiberwise_of_maps_to (g := cubeIdxA Z) (t := S_Q) (fun P hP => Finset.mem_image_of_mem _ hP)]
      refine Finset.sum_congr rfl fun ν hν => ?_
      rw [hS_Q_sub ν hν]
      exact Finset.sum_congr rfl fun P hP => by rw [(Finset.mem_filter.mp hP).2]
    have hpt : ∀ t : ℝ, ENNReal.ofReal (‖P1 v t‖ ^ 2) ≤
        ENNReal.ofReal ((Q_T.card : ℝ) * (C_RJ * (Z / D) ^ J) ^ 2) *
          ∑ P ∈ Q_T, ENNReal.ofReal (‖φ_base (t - piProj (capOmegaUA D U v) P)‖ ^ 2) := fun t => by
      rw [hrew t, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hψ_01 _).1]
      have hψ2 : (ψ_θ (capOmegaUA D U v)) ^ 2 ≤ 1 := by nlinarith [(hψ_01 (capOmegaUA D U v)).1, (hψ_01 (capOmegaUA D U v)).2]
      have hcs : ‖∑ P ∈ Q_T, a P * b_prev P (capOmegaUA D U v) * R_J (cubeIdxA Z P) P v *
          φ_base (t - piProj (capOmegaUA D U v) P)‖ ^ 2 ≤
          (Q_T.card : ℝ) * ∑ P ∈ Q_T, (C_RJ * (Z / D) ^ J) ^ 2 * ‖φ_base (t - piProj (capOmegaUA D U v) P)‖ ^ 2 := by
        have h1 : ‖∑ P ∈ Q_T, a P * b_prev P (capOmegaUA D U v) * R_J (cubeIdxA Z P) P v *
            φ_base (t - piProj (capOmegaUA D U v) P)‖ ≤
            ∑ P ∈ Q_T, ‖a P * b_prev P (capOmegaUA D U v) * R_J (cubeIdxA Z P) P v *
              φ_base (t - piProj (capOmegaUA D U v) P)‖ := norm_sum_le _ _
        have h2 := Finset.sum_mul_sq_le_sq_mul_sq Q_T (fun _ => (1 : ℝ))
          (fun P => ‖a P * b_prev P (capOmegaUA D U v) * R_J (cubeIdxA Z P) P v * φ_base (t - piProj (capOmegaUA D U v) P)‖)
        simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at h2
        have hsq : ‖∑ P ∈ Q_T, a P * b_prev P (capOmegaUA D U v) * R_J (cubeIdxA Z P) P v *
            φ_base (t - piProj (capOmegaUA D U v) P)‖ ^ 2 ≤
            (Q_T.card : ℝ) * ∑ P ∈ Q_T, ‖a P * b_prev P (capOmegaUA D U v) * R_J (cubeIdxA Z P) P v *
              φ_base (t - piProj (capOmegaUA D U v) P)‖ ^ 2 :=
          (by nlinarith [norm_nonneg (∑ P ∈ Q_T, a P * b_prev P (capOmegaUA D U v) * R_J (cubeIdxA Z P) P v *
            φ_base (t - piProj (capOmegaUA D U v) P)), Finset.sum_nonneg (s := Q_T) fun P _ => norm_nonneg (a P * b_prev P (capOmegaUA D U v) * R_J (cubeIdxA Z P) P v * φ_base (t - piProj (capOmegaUA D U v) P))] : _ ≤ _).trans h2
        refine hsq.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun P hP => ?_) (Nat.cast_nonneg _))
        rw [norm_mul, norm_mul, norm_mul, mul_pow, mul_pow, mul_pow]
        have hPT : P ∈ T := hQT_sub P hP
        have ha2 : ‖a P‖ ^ 2 ≤ 1 := by nlinarith [ha P hPT, norm_nonneg (a P)]
        have hb2 : ‖b_prev P (capOmegaUA D U v)‖ ^ 2 ≤ 1 := by nlinarith [hb_norm P hPT (capOmegaUA D U v), norm_nonneg (b_prev P (capOmegaUA D U v))]
        have hrj := hRJ_bd (cubeIdxA Z P) (Finset.mem_image_of_mem _ hP) P (Finset.mem_filter.mpr ⟨hPT, rfl⟩) v hv
        have hrj2 : ‖R_J (cubeIdxA Z P) P v‖ ^ 2 ≤ (C_RJ * (Z / D) ^ J) ^ 2 := by
          nlinarith [norm_nonneg (R_J (cubeIdxA Z P) P v), show 0 ≤ C_RJ * (Z / D) ^ J by have := hMβ1 J; positivity]
        have h12 : ‖a P‖ ^ 2 * ‖b_prev P (capOmegaUA D U v)‖ ^ 2 ≤ 1 := by nlinarith [sq_nonneg ‖a P‖, sq_nonneg ‖b_prev P (capOmegaUA D U v)‖]
        have h123 : ‖a P‖ ^ 2 * ‖b_prev P (capOmegaUA D U v)‖ ^ 2 * ‖R_J (cubeIdxA Z P) P v‖ ^ 2 ≤ (C_RJ * (Z / D) ^ J) ^ 2 := by
          nlinarith [sq_nonneg ‖R_J (cubeIdxA Z P) P v‖]
        exact mul_le_mul_of_nonneg_right h123 (sq_nonneg _)
      rw [← Finset.mul_sum, ← mul_assoc] at hcs
      have htot : (ψ_θ (capOmegaUA D U v)) ^ 2 * ‖∑ P ∈ Q_T, a P * b_prev P (capOmegaUA D U v) * R_J (cubeIdxA Z P) P v *
          φ_base (t - piProj (capOmegaUA D U v) P)‖ ^ 2 ≤
          (Q_T.card : ℝ) * (C_RJ * (Z / D) ^ J) ^ 2 * ∑ P ∈ Q_T, ‖φ_base (t - piProj (capOmegaUA D U v) P)‖ ^ 2 := by
        nlinarith [sq_nonneg ‖∑ P ∈ Q_T, a P * b_prev P (capOmegaUA D U v) * R_J (cubeIdxA Z P) P v * φ_base (t - piProj (capOmegaUA D U v) P)‖]
      refine (ENNReal.ofReal_le_ofReal htot).trans (le_of_eq ?_)
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _]
    calc ∫⁻ t : ℝ, ENNReal.ofReal (‖P1 v t‖ ^ 2)
        ≤ ∫⁻ t : ℝ, ENNReal.ofReal ((Q_T.card : ℝ) * (C_RJ * (Z / D) ^ J) ^ 2) *
            ∑ P ∈ Q_T, ENNReal.ofReal (‖φ_base (t - piProj (capOmegaUA D U v) P)‖ ^ 2) := lintegral_mono hpt
      _ = ENNReal.ofReal ((Q_T.card : ℝ) * (C_RJ * (Z / D) ^ J) ^ 2) *
            ∑ P ∈ Q_T, ∫⁻ t : ℝ, ENNReal.ofReal (‖φ_base (t - piProj (capOmegaUA D U v) P)‖ ^ 2) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_finsetSumA Q_T (fun P t => ENNReal.ofReal (‖φ_base (t - piProj (capOmegaUA D U v) P)‖ ^ 2))
              fun P _ => ((φ_base.continuous.comp (continuous_id.sub continuous_const)).norm.pow 2).measurable.ennreal_ofReal]
      _ ≤ ENNReal.ofReal ((Q_T.card : ℝ) * (C_RJ * (Z / D) ^ J) ^ 2) *
            ∑ _P ∈ Q_T, ENNReal.ofReal I_φ2 := by
          refine mul_le_mul_right (Finset.sum_le_sum fun P _ => ?_) _
          rw [lintegral_sub_right_eq_self (μ := (volume : Measure ℝ))
            (fun r : ℝ => ENNReal.ofReal (‖φ_base r‖ ^ 2)) (piProj (capOmegaUA D U v) P)]
          have hint2 : Integrable (fun r : ℝ => ‖φ_base r‖ ^ 2) volume :=
            (φ_base.integrable_pow_mul (μ := volume) 0 |> fun _ => by
              obtain ⟨C0, hC0⟩ : ∃ C : ℝ, ∀ y, ‖φ_base y‖ ≤ C :=
                ⟨_, fun y => by simpa [norm_iteratedFDeriv_zero] using
                  SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (0, 0)) le_rfl le_rfl φ_base y⟩
              refine (φ_base.integrable.norm.const_mul (max 0 C0)).mono' (φ_base.continuous.norm.pow 2).aestronglyMeasurable
                (Eventually.of_forall fun r => by
                  rw [Real.norm_of_nonneg (sq_nonneg _), sq]
                  exact mul_le_mul_of_nonneg_right ((hC0 r).trans (le_max_right _ _)) (norm_nonneg _)))
          rw [← ofReal_integral_eq_lintegral_ofReal hint2 (Eventually.of_forall fun _ => sq_nonneg _)]
          exact ENNReal.ofReal_le_ofReal (by dsimp only [I_φ2]; linarith)
      _ = ENNReal.ofReal ((Q_T.card : ℝ) * (C_RJ * (Z / D) ^ J) ^ 2 * ((Q_T.card : ℝ) * I_φ2)) := by
          rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
      _ ≤ ENNReal.ofReal (I_φ2 * C_RJ ^ 2 * (Q_T.card : ℝ)) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hZD_Q : (Z / D) ^ (2 * J) * (Q_T.card : ℝ) ≤ 1 :=
            (mul_le_mul_of_nonneg_left hQ_card_le (by positivity)).trans hZD_X
          have hpow2 : ((Z / D) ^ J) ^ 2 = (Z / D) ^ (2 * J) := by rw [← pow_mul, mul_comm J 2]
          calc (Q_T.card : ℝ) * (C_RJ * (Z / D) ^ J) ^ 2 * ((Q_T.card : ℝ) * I_φ2)
              = I_φ2 * C_RJ ^ 2 * (Q_T.card : ℝ) * ((Z / D) ^ (2 * J) * (Q_T.card : ℝ)) := by
                rw [mul_pow, hpow2]; ring
            _ ≤ I_φ2 * C_RJ ^ 2 * (Q_T.card : ℝ) * 1 :=
                mul_le_mul_of_nonneg_left hZD_Q (by positivity)
            _ = I_φ2 * C_RJ ^ 2 * (Q_T.card : ℝ) := mul_one _
  calc ∫⁻ v in {w : Space m | ‖w‖ < 3}, ENNReal.ofReal (1 / Real.sqrt (1 - ‖v‖ ^ 2 / D ^ 2)) *
        ∫⁻ t : ℝ, ENNReal.ofReal (‖P1 v t‖ ^ 2)
      ≤ ∫⁻ _v in {w : Space m | ‖w‖ < 3}, ENNReal.ofReal 2 * ENNReal.ofReal (I_φ2 * C_RJ ^ 2 * (Q_T.card : ℝ)) :=
        setLIntegral_mono' (isOpen_lt continuous_norm continuous_const).measurableSet fun v hv =>
          mul_le_mul (ENNReal.ofReal_le_ofReal (jac_le2A hD hv)) (hinner_1 v hv) zero_le zero_le
    _ = ENNReal.ofReal 2 * ENNReal.ofReal (I_φ2 * C_RJ ^ 2 * (Q_T.card : ℝ)) * volume {w : Space m | ‖w‖ < 3} :=
        setLIntegral_const _ _
    _ ≤ ENNReal.ofReal 2 * ENNReal.ofReal (I_φ2 * C_RJ ^ 2 * (Q_T.card : ℝ)) * ENNReal.ofReal V_ball :=
        mul_le_mul_right (vol_ball3_leA m) _
    _ = ENNReal.ofReal (C_P1 * (Q_T.card : ℝ)) := by
        rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
        congr 1; dsimp only [C_P1]; ring


set_option maxHeartbeats 600000 in
private lemma step3_piece2_hd {m : ℕ} (hm : 3 ≤ m)
    (φ_base φ_prev : SchwartzMap ℝ ℂ) (ζ : ℝ → ℝ)
    (hyoung : ∀ g : ℝ → ℂ, Integrable g volume →
      ∫⁻ t : ℝ, ENNReal.ofReal (‖∫ s : ℝ, φ_base (t - s) * g s‖ ^ 2) ≤
        ENNReal.ofReal ((∫ r : ℝ, ‖φ_base r‖ ^ 2) * (∫ s : ℝ, ‖g s‖) ^ 2))
    (J N₀ : ℕ) (D Z X : ℝ) (q_XZ : ℕ)
    (hD : 100 ≤ D) (hZ : 1 ≤ Z) (hZD_le1 : Z / D ≤ 1) (hX : 10 ≤ X)
    (hqXZ : 1 ≤ q_XZ) (hXZ : X = (q_XZ : ℝ) * Z)
    (hN0 : N₀ = Nat.ceil (100 * ((m + 2 : ℕ) : ℝ) * X))
    (U : Space (m + 1) ≃ₗᵢ[ℝ] Space (m + 1)) (θ : Space (m + 1))
    (hθ_sph : θ ∈ unitSphere (m + 1)) (hUθ : U (EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ)) = θ)
    (ψ_θ : Space (m + 1) → ℝ) (hψ_01 : ∀ u, 0 ≤ ψ_θ u ∧ ψ_θ u ≤ 1)
    (Γ_θ : Param (m + 1) → ℂ)
    (T Q_T : Finset (Param (m + 1))) (a : Param (m + 1) → ℂ) (b_prev : Param (m + 1) → Space (m + 1) → ℂ)
    (ha : ∀ P ∈ T, ‖a P‖ ≤ 1) (hb_norm : ∀ P ∈ T, ∀ u, ‖b_prev P u‖ ≤ 1)
    (hQ_card_le : (Q_T.card : ℝ) ≤ (4 * ((m + 2 : ℕ) : ℝ) * X) ^ (m + 2))
    (hS_Q_sub : ∀ ν ∈ Q_T.image (cubeIdxA Z), Q_T.filter (fun P => cubeIdxA Z P = ν) = T.filter (fun P => cubeIdxA Z P = ν))
    (M_β : ℕ → ℝ) (hMβ1 : ∀ r, 1 ≤ M_β r)
    (C_dec : ℝ) (hCdec1 : 1 ≤ C_dec) (hCdec : ∀ y : ℝ, (1 + |y|) ^ (m + 4) * ‖φ_prev y‖ ≤ C_dec)
    (hv_bd : ∀ ν r β_i s, ‖vCoeffA D Z θ Γ_θ ν r β_i s‖ ≤ 2 + M_β r)
    (hχ_far_cont : Continuous (chiFarA ζ N₀))
    (hχ_far_01 : ∀ s : ℝ, 0 ≤ chiFarA ζ N₀ s ∧ chiFarA ζ N₀ s ≤ 1)
    (hχ_far_zero : ∀ s : ℝ, |s| ≤ (N₀ : ℝ) - 2 → chiFarA ζ N₀ s = 0)
    (hhterm_int : ∀ ν r β_i v, Integrable (fun s : ℝ => vCoeffA D Z θ Γ_θ ν r β_i s * hTermUA φ_prev D Z U θ T a b_prev ν r β_i v s) volume) :
    let S_Q := Q_T.image (cubeIdxA Z)
    let V_ball : ℝ := 1 + volume.real (Metric.ball (0 : Space m) 3)
    let I_φ2 : ℝ := 1 + ∫ r : ℝ, ‖φ_base r‖ ^ 2
    let I_sq : ℝ := 1 + ∫ s : ℝ, (1 + (s / 2) ^ 2)⁻¹
    let S_tay : ℝ := 2 + ∑ r ∈ Finset.range J, ((m + 2 : ℝ) ^ r) * (2 + M_β r) * (6 * ((m + 1 : ℕ) : ℝ)) ^ r
    let C_P2 : ℝ := 2 * V_ball * I_φ2 * (S_tay * C_dec * I_sq) ^ 2
    ∫⁻ v in {w : Space m | ‖w‖ < 3}, ENNReal.ofReal (1 / Real.sqrt (1 - ‖v‖ ^ 2 / D ^ 2)) *
      ∫⁻ t : ℝ, ENNReal.ofReal (‖pieceP2A φ_base φ_prev ζ J N₀ D Z U θ ψ_θ Γ_θ T S_Q a b_prev v t‖ ^ 2) ≤
      ENNReal.ofReal (C_P2 * (Q_T.card : ℝ)) := by
  intro S_Q V_ball I_φ2 I_sq S_tay C_P2
  have hIφ2 : 1 ≤ I_φ2 := by dsimp only [I_φ2]; linarith [integral_nonneg (μ := (volume : Measure ℝ)) (fun r : ℝ => sq_nonneg ‖φ_base r‖)]
  have hIsq1 : 1 ≤ I_sq := by dsimp only [I_sq]; linarith [integral_nonneg (μ := (volume : Measure ℝ)) (fun s : ℝ => inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ 1 + (s / 2) ^ 2))]
  have hVball1 : 1 ≤ V_ball := by dsimp only [V_ball, Measure.real]; linarith [ENNReal.toReal_nonneg (a := volume (Metric.ball (0 : Space m) 3))]
  have hStay1 : 1 ≤ S_tay := by
    dsimp only [S_tay]
    have hnn : 0 ≤ ∑ r ∈ Finset.range J, ((m + 2 : ℝ) ^ r) * (2 + M_β r) * (6 * ((m + 1 : ℕ) : ℝ)) ^ r :=
      Finset.sum_nonneg fun r _ => by have := hMβ1 r; positivity
    linarith
  let v_coeff := vCoeffA D Z θ Γ_θ
  let ΔP_u := deltaPUA D Z U θ
  let h_term_u := hTermUA φ_prev D Z U θ T a b_prev
  let χ_far := chiFarA ζ N₀
  let G2 := pieceG2A φ_prev ζ J N₀ D Z U θ ψ_θ Γ_θ T S_Q a b_prev
  let P2 := pieceP2A φ_base φ_prev ζ J N₀ D Z U θ ψ_θ Γ_θ T S_Q a b_prev
  have hG2_int_bd : ∀ v : Space m, ‖v‖ < 3 →
      Integrable (G2 v) volume ∧
      ∫ u' : ℝ, ‖G2 v u'‖ ≤ S_tay * C_dec * I_sq * (4 * ((m + 2 : ℕ) : ℝ) * X) ^ (-(m + 2 : ℤ)) * (Q_T.card : ℝ) := by
    intro v hv
    have hterm_int : ∀ ν ∈ S_Q, ∀ r ∈ Finset.range J, ∀ β_i : Fin r → Fin (m + 2),
        Integrable (fun u' : ℝ => ((χ_far (u' - piProj (capOmegaUA D U v) (cubeAnchorA Z ν)) : ℝ) : ℂ) *
          v_coeff ν r β_i (u' - piProj (capOmegaUA D U v) (cubeAnchorA Z ν)) *
          h_term_u ν r β_i v (u' - piProj (capOmegaUA D U v) (cubeAnchorA Z ν))) volume := fun ν _ r _ β_i => by
      have h1 : Integrable (fun s : ℝ => ((χ_far s : ℝ) : ℂ) * v_coeff ν r β_i s * h_term_u ν r β_i v s) volume := by
        refine (hhterm_int ν r β_i v).norm.mono'
          (((Complex.continuous_ofReal.comp hχ_far_cont).aestronglyMeasurable.mul
            (hhterm_int ν r β_i v).aestronglyMeasurable).congr (Eventually.of_forall fun s => by dsimp only [Function.comp_apply, Pi.mul_apply]; ring))
          (Eventually.of_forall fun s => by
            rw [mul_assoc, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hχ_far_01 s).1]
            nlinarith [(hχ_far_01 s).2, norm_nonneg (v_coeff ν r β_i s * h_term_u ν r β_i v s)])
      exact h1.comp_sub_right (piProj (capOmegaUA D U v) (cubeAnchorA Z ν))
    have hG2_int : Integrable (G2 v) volume := by
      dsimp only [G2, pieceG2A]
      refine Integrable.const_mul (integrable_finsetSumA S_Q fun ν hν =>
        integrable_finsetSumA (Finset.range J) fun r hr =>
          Integrable.const_mul (integrable_finsetSumA Finset.univ fun β_i _ => hterm_int ν hν r hr β_i) _) _
    refine ⟨hG2_int, ?_⟩
    -- Pointwise bound on `∫ s, |χ_far s| * ‖φ_prev (s - w_P)‖`:
    have hfar_int : ∀ ν ∈ S_Q, ∀ P ∈ T.filter (fun P => cubeIdxA Z P = ν),
        ∫ s : ℝ, |χ_far s| * ‖φ_prev (s - piProj (capOmegaUA D U v) (P - cubeAnchorA Z ν))‖ ≤
          C_dec * I_sq * (4 * ((m + 2 : ℕ) : ℝ) * X) ^ (-(m + 2 : ℤ)) := by
      intro ν _ P hP
      have hPν : cubeIdxA Z P = ν := (Finset.mem_filter.mp hP).2
      have hwP : |piProj (capOmegaUA D U v) (P - cubeAnchorA Z ν)| ≤ ((m + 2 : ℕ) : ℝ) * X := by
        have h1 := piProj_capOmegaUA_sub_anchorA_le hD hZ U hPν hv.le
        have hZX : Z ≤ X := by
          rw [hXZ]
          have hq1 : (1 : ℝ) ≤ (q_XZ : ℝ) := by exact_mod_cast hqXZ
          nlinarith
        exact h1.trans (mul_le_mul_of_nonneg_left hZX (Nat.cast_nonneg _))
      have hN0_ge : 100 * ((m + 2 : ℕ) : ℝ) * X ≤ (N₀ : ℝ) := by
        rw [hN0]; exact Nat.le_ceil _
      have hm2 : (5 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by exact_mod_cast (show 5 ≤ m + 2 by omega)
      have hdom_int : Integrable (fun s : ℝ => C_dec * (4 * ((m + 2 : ℕ) : ℝ) * X) ^ (-(m + 2 : ℤ)) *
          (1 + (s / 2) ^ 2)⁻¹) volume := by
        have h1 : Integrable (fun s : ℝ => (1 + (s / 2) ^ 2)⁻¹) volume := by
          have h0 := integrable_inv_one_add_sq.comp_mul_left' (show (1 / 2 : ℝ) ≠ 0 by norm_num)
          refine h0.congr (Eventually.of_forall fun s => by congr 2; ring)
        exact h1.const_mul _
      have hpt : ∀ s : ℝ, |χ_far s| * ‖φ_prev (s - piProj (capOmegaUA D U v) (P - cubeAnchorA Z ν))‖ ≤
          C_dec * (4 * ((m + 2 : ℕ) : ℝ) * X) ^ (-(m + 2 : ℤ)) * (1 + (s / 2) ^ 2)⁻¹ := fun s => by
        by_cases hs : |s| ≤ (N₀ : ℝ) - 2
        · dsimp only [χ_far]; rw [hχ_far_zero s hs, abs_zero, zero_mul]; positivity
        · push Not at hs
          have hab_s : 4 * ((m + 2 : ℕ) : ℝ) * X ≤ |s| / 2 := by nlinarith
          have hdiff : |s| / 2 ≤ |s - piProj (capOmegaUA D U v) (P - cubeAnchorA Z ν)| := by
            have htri : |s| - |piProj (capOmegaUA D U v) (P - cubeAnchorA Z ν)| ≤
                |s - piProj (capOmegaUA D U v) (P - cubeAnchorA Z ν)| := abs_sub_abs_le_abs_sub _ _
            nlinarith
          have h1_ge : 4 * ((m + 2 : ℕ) : ℝ) * X ≤ 1 + |s - piProj (capOmegaUA D U v) (P - cubeAnchorA Z ν)| := by linarith
          have h2_ge : 1 + (s / 2) ^ 2 ≤ (1 + |s - piProj (capOmegaUA D U v) (P - cubeAnchorA Z ν)|) ^ 2 := by
            have hsq1 : (s / 2) ^ 2 = (|s| / 2) ^ 2 := by rw [div_pow, div_pow, sq_abs]
            rw [hsq1]
            have : (|s| / 2) ^ 2 ≤ |s - piProj (capOmegaUA D U v) (P - cubeAnchorA Z ν)| ^ 2 := by
              nlinarith [abs_nonneg s, abs_nonneg (s - piProj (capOmegaUA D U v) (P - cubeAnchorA Z ν))]
            nlinarith [abs_nonneg (s - piProj (capOmegaUA D U v) (P - cubeAnchorA Z ν))]
          have hpow_ge : (4 * ((m + 2 : ℕ) : ℝ) * X) ^ (m + 2) * (1 + (s / 2) ^ 2) ≤
              (1 + |s - piProj (capOmegaUA D U v) (P - cubeAnchorA Z ν)|) ^ (m + 4) := by
            calc (4 * ((m + 2 : ℕ) : ℝ) * X) ^ (m + 2) * (1 + (s / 2) ^ 2)
                ≤ (1 + |s - piProj (capOmegaUA D U v) (P - cubeAnchorA Z ν)|) ^ (m + 2) *
                    (1 + |s - piProj (capOmegaUA D U v) (P - cubeAnchorA Z ν)|) ^ 2 :=
                  mul_le_mul (pow_le_pow_left₀ (by positivity) h1_ge (m + 2)) h2_ge (by positivity) (by positivity)
              _ = (1 + |s - piProj (capOmegaUA D U v) (P - cubeAnchorA Z ν)|) ^ ((m + 2) + 2) := (pow_add _ _ _).symm
          have hχ1 : |χ_far s| ≤ 1 := by rw [abs_of_nonneg (hχ_far_01 s).1]; exact (hχ_far_01 s).2
          have hφ_le : ‖φ_prev (s - piProj (capOmegaUA D U v) (P - cubeAnchorA Z ν))‖ ≤
              C_dec * (4 * ((m + 2 : ℕ) : ℝ) * X) ^ (-(m + 2 : ℤ)) * (1 + (s / 2) ^ 2)⁻¹ := by
            rw [show (-(m + 2 : ℤ)) = -((m + 2 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast, mul_assoc, ← mul_inv, ← div_eq_mul_inv,
              le_div_iff₀ (by positivity : (0 : ℝ) < (4 * ((m + 2 : ℕ) : ℝ) * X) ^ (m + 2) * (1 + (s / 2) ^ 2))]
            calc ‖φ_prev (s - piProj (capOmegaUA D U v) (P - cubeAnchorA Z ν))‖ *
                  ((4 * ((m + 2 : ℕ) : ℝ) * X) ^ (m + 2) * (1 + (s / 2) ^ 2))
                ≤ ‖φ_prev (s - piProj (capOmegaUA D U v) (P - cubeAnchorA Z ν))‖ *
                  (1 + |s - piProj (capOmegaUA D U v) (P - cubeAnchorA Z ν)|) ^ (m + 4) :=
                  mul_le_mul_of_nonneg_left hpow_ge (norm_nonneg _)
              _ = (1 + |s - piProj (capOmegaUA D U v) (P - cubeAnchorA Z ν)|) ^ (m + 4) *
                  ‖φ_prev (s - piProj (capOmegaUA D U v) (P - cubeAnchorA Z ν))‖ := mul_comm _ _
              _ ≤ C_dec := hCdec _
          calc |χ_far s| * ‖φ_prev (s - piProj (capOmegaUA D U v) (P - cubeAnchorA Z ν))‖
              ≤ 1 * (C_dec * (4 * ((m + 2 : ℕ) : ℝ) * X) ^ (-(m + 2 : ℤ)) * (1 + (s / 2) ^ 2)⁻¹) :=
                mul_le_mul hχ1 hφ_le (norm_nonneg _) zero_le_one
            _ = _ := one_mul _
      have hint_lhs : Integrable (fun s : ℝ => |χ_far s| * ‖φ_prev (s - piProj (capOmegaUA D U v) (P - cubeAnchorA Z ν))‖) volume := by
        refine (φ_prev.integrable.norm.comp_sub_right _).mono'
          (hχ_far_cont.abs.mul (φ_prev.continuous.comp (continuous_id.sub continuous_const)).norm).aestronglyMeasurable
          (Eventually.of_forall fun s => by
            rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (norm_nonneg _))]
            have hχ1 : |χ_far s| ≤ 1 := by rw [abs_of_nonneg (hχ_far_01 s).1]; exact (hχ_far_01 s).2
            nlinarith [norm_nonneg (φ_prev (s - piProj (capOmegaUA D U v) (P - cubeAnchorA Z ν)))])
      refine (integral_mono hint_lhs hdom_int hpt).trans ?_
      rw [integral_const_mul]
      have hI_le : ∫ s : ℝ, (1 + (s / 2) ^ 2)⁻¹ ≤ I_sq := by dsimp only [I_sq]; linarith
      calc C_dec * (4 * ((m + 2 : ℕ) : ℝ) * X) ^ (-(m + 2 : ℤ)) * ∫ s : ℝ, (1 + (s / 2) ^ 2)⁻¹
          ≤ C_dec * (4 * ((m + 2 : ℕ) : ℝ) * X) ^ (-(m + 2 : ℤ)) * I_sq :=
            mul_le_mul_of_nonneg_left hI_le (by positivity)
        _ = C_dec * I_sq * (4 * ((m + 2 : ℕ) : ℝ) * X) ^ (-(m + 2 : ℤ)) := by ring
    -- Now sum `∫ u', ‖G2 v u'‖` over `ν, r, β_i, P`:
    have hnorm_G2 : ∀ u' : ℝ, ‖G2 v u'‖ ≤ ∑ ν ∈ S_Q, ∑ r ∈ Finset.range J, ∑ β_i : Fin r → Fin (m + 2),
        ‖((χ_far (u' - piProj (capOmegaUA D U v) (cubeAnchorA Z ν)) : ℝ) : ℂ) *
          v_coeff ν r β_i (u' - piProj (capOmegaUA D U v) (cubeAnchorA Z ν)) *
          h_term_u ν r β_i v (u' - piProj (capOmegaUA D U v) (cubeAnchorA Z ν))‖ := fun u' => by
      dsimp only [G2, pieceG2A]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hψ_01 _).1]
      have hψ1 := (hψ_01 (capOmegaUA D U v)).2
      refine (mul_le_mul_of_nonneg_right hψ1 (norm_nonneg _)).trans ?_
      rw [one_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ν _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ => ?_))
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have hinv1 : ((r.factorial : ℝ)⁻¹) ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast Nat.factorial_pos r)
      exact (mul_le_mul_of_nonneg_right hinv1 (norm_nonneg _)).trans (by rw [one_mul]; exact norm_sum_le _ _)
    have hrhs_int : Integrable (fun u' : ℝ => ∑ ν ∈ S_Q, ∑ r ∈ Finset.range J, ∑ β_i : Fin r → Fin (m + 2),
        ‖((χ_far (u' - piProj (capOmegaUA D U v) (cubeAnchorA Z ν)) : ℝ) : ℂ) *
          v_coeff ν r β_i (u' - piProj (capOmegaUA D U v) (cubeAnchorA Z ν)) *
          h_term_u ν r β_i v (u' - piProj (capOmegaUA D U v) (cubeAnchorA Z ν))‖) volume :=
      integrable_finsetSumA S_Q fun ν hν => integrable_finsetSumA (Finset.range J) fun r hr =>
        integrable_finsetSumA Finset.univ fun β_i _ => (hterm_int ν hν r hr β_i).norm
    refine (integral_mono hG2_int.norm hrhs_int hnorm_G2).trans ?_
    rw [integral_finsetSumA S_Q _ fun ν hν => integrable_finsetSumA (Finset.range J) fun r hr =>
      integrable_finsetSumA Finset.univ fun β_i _ => (hterm_int ν hν r hr β_i).norm]
    have hper_ν : ∀ ν ∈ S_Q, ∫ u' : ℝ, ∑ r ∈ Finset.range J, ∑ β_i : Fin r → Fin (m + 2),
        ‖((χ_far (u' - piProj (capOmegaUA D U v) (cubeAnchorA Z ν)) : ℝ) : ℂ) *
          v_coeff ν r β_i (u' - piProj (capOmegaUA D U v) (cubeAnchorA Z ν)) *
          h_term_u ν r β_i v (u' - piProj (capOmegaUA D U v) (cubeAnchorA Z ν))‖ ≤
        S_tay * C_dec * I_sq * (4 * ((m + 2 : ℕ) : ℝ) * X) ^ (-(m + 2 : ℤ)) *
          ((T.filter (fun P => cubeIdxA Z P = ν)).card : ℝ) := by
      intro ν hν
      rw [integral_finsetSumA (Finset.range J) _ fun r hr =>
        integrable_finsetSumA Finset.univ fun β_i _ => (hterm_int ν hν r hr β_i).norm]
      have hper_r : ∀ r ∈ Finset.range J, ∫ u' : ℝ, ∑ β_i : Fin r → Fin (m + 2),
          ‖((χ_far (u' - piProj (capOmegaUA D U v) (cubeAnchorA Z ν)) : ℝ) : ℂ) *
            v_coeff ν r β_i (u' - piProj (capOmegaUA D U v) (cubeAnchorA Z ν)) *
            h_term_u ν r β_i v (u' - piProj (capOmegaUA D U v) (cubeAnchorA Z ν))‖ ≤
          ((m + 2 : ℝ) ^ r * (2 + M_β r) * (6 * ((m + 1 : ℕ) : ℝ)) ^ r) *
            (C_dec * I_sq * (4 * ((m + 2 : ℕ) : ℝ) * X) ^ (-(m + 2 : ℤ)) *
              ((T.filter (fun P => cubeIdxA Z P = ν)).card : ℝ)) := by
        intro r hr
        rw [integral_finsetSumA Finset.univ _ fun β_i _ => (hterm_int ν hν r hr β_i).norm]
        have hper_β : ∀ β_i : Fin r → Fin (m + 2), ∫ u' : ℝ,
            ‖((χ_far (u' - piProj (capOmegaUA D U v) (cubeAnchorA Z ν)) : ℝ) : ℂ) *
              v_coeff ν r β_i (u' - piProj (capOmegaUA D U v) (cubeAnchorA Z ν)) *
              h_term_u ν r β_i v (u' - piProj (capOmegaUA D U v) (cubeAnchorA Z ν))‖ ≤
            (2 + M_β r) * (6 * ((m + 1 : ℕ) : ℝ)) ^ r *
              (C_dec * I_sq * (4 * ((m + 2 : ℕ) : ℝ) * X) ^ (-(m + 2 : ℤ)) *
                ((T.filter (fun P => cubeIdxA Z P = ν)).card : ℝ)) := fun β_i => by
          rw [integral_sub_right_eq_self (μ := (volume : Measure ℝ))
            (fun s : ℝ => ‖((χ_far s : ℝ) : ℂ) * v_coeff ν r β_i s * h_term_u ν r β_i v s‖)
            (piProj (capOmegaUA D U v) (cubeAnchorA Z ν))]
          have hpt_s : ∀ s : ℝ, ‖((χ_far s : ℝ) : ℂ) * v_coeff ν r β_i s * h_term_u ν r β_i v s‖ ≤
              (2 + M_β r) * (6 * ((m + 1 : ℕ) : ℝ)) ^ r *
                ∑ P ∈ T.filter (fun P => cubeIdxA Z P = ν),
                  |χ_far s| * ‖φ_prev (s - piProj (capOmegaUA D U v) (P - cubeAnchorA Z ν))‖ := fun s => by
            rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Finset.mul_sum]
            have hht : ‖h_term_u ν r β_i v s‖ ≤ (6 * ((m + 1 : ℕ) : ℝ)) ^ r *
                ∑ P ∈ T.filter (fun P => cubeIdxA Z P = ν), ‖φ_prev (s - piProj (capOmegaUA D U v) (P - cubeAnchorA Z ν))‖ := by
              dsimp only [h_term_u, hTermUA]; rw [Finset.mul_sum]
              refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun P hP => ?_)
              rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Finset.abs_prod]
              have hPT := (Finset.mem_filter.mp hP).1
              have hPν := (Finset.mem_filter.mp hP).2
              have hΔ := norm_deltaPA_le hD hZ U θ hθ_sph hUθ hPν hv.le
              have hprod : ∏ q : Fin r, |paramCoordA (m + 1) (β_i q) (ΔP_u ν P v)| ≤ (6 * ((m + 1 : ℕ) : ℝ)) ^ r := by
                calc ∏ q : Fin r, |paramCoordA (m + 1) (β_i q) (ΔP_u ν P v)|
                    ≤ ∏ _q : Fin r, (6 * ((m + 1 : ℕ) : ℝ)) := prod_le_prod_nonnegA Finset.univ _ _ (fun _ _ => abs_nonneg _) fun q _ => by
                      have hc : |paramCoordA (m + 1) (β_i q) (ΔP_u ν P v)| ≤ ‖ΔP_u ν P v‖ :=
                        paramCoordA_abs_le_norm (β_i q) (ΔP_u ν P v)
                      exact hc.trans (hΔ.trans (by nlinarith [hZD_le1]))
                  _ = (6 * ((m + 1 : ℕ) : ℝ)) ^ r := by simp
              have hab1 : ‖a P‖ * ‖b_prev P (capOmegaUA D U v)‖ ≤ 1 := by
                nlinarith [ha P hPT, hb_norm P hPT (capOmegaUA D U v), norm_nonneg (a P), norm_nonneg (b_prev P (capOmegaUA D U v))]
              have h12 : ‖a P‖ * ‖b_prev P (capOmegaUA D U v)‖ * ∏ q : Fin r, |paramCoordA (m + 1) (β_i q) (ΔP_u ν P v)| ≤
                  (6 * ((m + 1 : ℕ) : ℝ)) ^ r := by nlinarith [Finset.prod_nonneg (s := Finset.univ) fun q _ => abs_nonneg (paramCoordA (m + 1) (β_i q) (ΔP_u ν P v))]
              exact mul_le_mul_of_nonneg_right h12 (norm_nonneg _)
            have h1 := mul_le_mul (hv_bd ν r β_i s) hht (norm_nonneg _) (by linarith [hMβ1 r])
            have h2 := mul_le_mul_of_nonneg_left h1 (abs_nonneg (χ_far s))
            rw [mul_assoc]
            refine h2.trans (le_of_eq ?_)
            rw [← mul_assoc, mul_comm |χ_far s|, mul_assoc, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun P _ => by ring
          have hP_int : ∀ P ∈ T.filter (fun P => cubeIdxA Z P = ν),
              Integrable (fun s : ℝ => |χ_far s| * ‖φ_prev (s - piProj (capOmegaUA D U v) (P - cubeAnchorA Z ν))‖) volume := fun P _ =>
            (φ_prev.integrable.norm.comp_sub_right _).mono'
              ((hχ_far_cont.abs.mul (φ_prev.continuous.comp (continuous_id.sub continuous_const)).norm).aestronglyMeasurable)
              (Eventually.of_forall fun s => by
                dsimp only [χ_far, Function.comp_apply, Pi.mul_apply, id_eq]
                rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (norm_nonneg _))]
                have hχ1 : |chiFarA ζ N₀ s| ≤ 1 := by rw [abs_of_nonneg (hχ_far_01 s).1]; exact (hχ_far_01 s).2
                nlinarith [norm_nonneg (φ_prev (s - piProj (capOmegaUA D U v) (P - cubeAnchorA Z ν)))])
          have hint_rhs : Integrable (fun s : ℝ => (2 + M_β r) * (6 * ((m + 1 : ℕ) : ℝ)) ^ r *
              ∑ P ∈ T.filter (fun P => cubeIdxA Z P = ν),
                |χ_far s| * ‖φ_prev (s - piProj (capOmegaUA D U v) (P - cubeAnchorA Z ν))‖) volume :=
            Integrable.const_mul (integrable_finsetSumA _ hP_int) _
          have hint_lhs : Integrable (fun s : ℝ => ‖((χ_far s : ℝ) : ℂ) * v_coeff ν r β_i s * h_term_u ν r β_i v s‖) volume := by
            have := (hterm_int ν hν r hr β_i).norm.comp_add_right (piProj (capOmegaUA D U v) (cubeAnchorA Z ν))
            simpa [add_sub_cancel_right] using this
          refine (integral_mono hint_lhs hint_rhs hpt_s).trans ?_
          rw [integral_const_mul, integral_finsetSumA (T.filter (fun P => cubeIdxA Z P = ν))
            (fun P s => |χ_far s| * ‖φ_prev (s - piProj (capOmegaUA D U v) (P - cubeAnchorA Z ν))‖) hP_int]
          refine mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun P hP => hfar_int ν hν P hP).trans ?_) (by have := hMβ1 r; positivity)
          rw [Finset.sum_const, nsmul_eq_mul]; linarith
        refine (Finset.sum_le_sum fun β_i _ => hper_β β_i).trans (le_of_eq ?_)
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]
        push_cast; ring
      refine (Finset.sum_le_sum hper_r).trans ?_
      rw [← Finset.sum_mul]
      have hle_S : ∑ r ∈ Finset.range J, ((m + 2 : ℝ) ^ r * (2 + M_β r) * (6 * ((m + 1 : ℕ) : ℝ)) ^ r) ≤ S_tay := by
        dsimp only [S_tay]; linarith
      calc _ ≤ S_tay * (C_dec * I_sq * (4 * ((m + 2 : ℕ) : ℝ) * X) ^ (-(m + 2 : ℤ)) *
            ((T.filter (fun P => cubeIdxA Z P = ν)).card : ℝ)) :=
          mul_le_mul_of_nonneg_right hle_S (by positivity)
        _ = _ := by ring
    refine (Finset.sum_le_sum hper_ν).trans ?_
    rw [← Finset.mul_sum]
    have hsum_card : ∑ ν ∈ S_Q, ((T.filter (fun P => cubeIdxA Z P = ν)).card : ℝ) = (Q_T.card : ℝ) := by
      have h1 : ∑ ν ∈ S_Q, (Q_T.filter (fun P => cubeIdxA Z P = ν)).card = Q_T.card := by
        rw [← Finset.card_biUnion (fun ν₁ _ ν₂ _ hne => Finset.disjoint_filter.mpr fun P _ h1 h2 => hne (h1.symm.trans h2))]
        congr 1; ext P; simp only [Finset.mem_biUnion, Finset.mem_filter, S_Q, Finset.mem_image]
        constructor
        · rintro ⟨_, _, hPQ, _⟩; exact hPQ
        · intro hPQ; exact ⟨cubeIdxA Z P, ⟨P, hPQ, rfl⟩, hPQ, rfl⟩
      have h2 : ∑ ν ∈ S_Q, (T.filter (fun P => cubeIdxA Z P = ν)).card = Q_T.card := by
        rw [← h1]; exact Finset.sum_congr rfl fun ν hν => by rw [hS_Q_sub ν hν]
      exact_mod_cast h2
    rw [hsum_card]
  have hinner_2 : ∀ v : Space m, ‖v‖ < 3 →
      ∫⁻ t : ℝ, ENNReal.ofReal (‖P2 v t‖ ^ 2) ≤ ENNReal.ofReal (I_φ2 * (S_tay * C_dec * I_sq) ^ 2 * (Q_T.card : ℝ)) := by
    intro v hv
    obtain ⟨hG2_int, hG2_bd⟩ := hG2_int_bd v hv
    refine (hyoung (G2 v) hG2_int).trans (ENNReal.ofReal_le_ofReal ?_)
    have hI2 : ∫ r : ℝ, ‖φ_base r‖ ^ 2 ≤ I_φ2 := by dsimp only [I_φ2]; linarith
    have hsq_bd : (∫ u' : ℝ, ‖G2 v u'‖) ^ 2 ≤ (S_tay * C_dec * I_sq) ^ 2 * (Q_T.card : ℝ) := by
      have h1 : (∫ u' : ℝ, ‖G2 v u'‖) ^ 2 ≤
          (S_tay * C_dec * I_sq * (4 * ((m + 2 : ℕ) : ℝ) * X) ^ (-(m + 2 : ℤ)) * (Q_T.card : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (integral_nonneg fun _ => norm_nonneg _) hG2_bd 2
      refine h1.trans ?_
      have hinv_le : ((4 * ((m + 2 : ℕ) : ℝ) * X) ^ (-(m + 2 : ℤ))) ^ 2 * (Q_T.card : ℝ) ≤ 1 := by
        rw [show (-(m + 2 : ℤ)) = -((m + 2 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast, inv_pow, ← pow_mul]
        have hbase1 : (1 : ℝ) ≤ 4 * ((m + 2 : ℕ) : ℝ) * X := by
          have hm1 : (1 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos (m + 1)
          nlinarith
        have h1' : (Q_T.card : ℝ) ≤ (4 * ((m + 2 : ℕ) : ℝ) * X) ^ ((m + 2) * 2) :=
          hQ_card_le.trans (pow_le_pow_right₀ hbase1 (by omega))
        rw [inv_mul_le_iff₀ (by positivity), mul_one]; exact h1'
      calc (S_tay * C_dec * I_sq * (4 * ((m + 2 : ℕ) : ℝ) * X) ^ (-(m + 2 : ℤ)) * (Q_T.card : ℝ)) ^ 2
          = (S_tay * C_dec * I_sq) ^ 2 * (Q_T.card : ℝ) *
              (((4 * ((m + 2 : ℕ) : ℝ) * X) ^ (-(m + 2 : ℤ))) ^ 2 * (Q_T.card : ℝ)) := by ring
        _ ≤ (S_tay * C_dec * I_sq) ^ 2 * (Q_T.card : ℝ) * 1 := mul_le_mul_of_nonneg_left hinv_le (by positivity)
        _ = (S_tay * C_dec * I_sq) ^ 2 * (Q_T.card : ℝ) := mul_one _
    rw [mul_assoc I_φ2]; exact mul_le_mul hI2 hsq_bd (sq_nonneg _) (by linarith)
  calc ∫⁻ v in {w : Space m | ‖w‖ < 3}, ENNReal.ofReal (1 / Real.sqrt (1 - ‖v‖ ^ 2 / D ^ 2)) *
        ∫⁻ t : ℝ, ENNReal.ofReal (‖P2 v t‖ ^ 2)
      ≤ ∫⁻ _v in {w : Space m | ‖w‖ < 3}, ENNReal.ofReal 2 * ENNReal.ofReal (I_φ2 * (S_tay * C_dec * I_sq) ^ 2 * (Q_T.card : ℝ)) :=
        setLIntegral_mono' (isOpen_lt continuous_norm continuous_const).measurableSet fun v hv =>
          mul_le_mul (ENNReal.ofReal_le_ofReal (jac_le2A hD hv)) (hinner_2 v hv) zero_le zero_le
    _ = ENNReal.ofReal 2 * ENNReal.ofReal (I_φ2 * (S_tay * C_dec * I_sq) ^ 2 * (Q_T.card : ℝ)) * volume {w : Space m | ‖w‖ < 3} :=
        setLIntegral_const _ _
    _ ≤ ENNReal.ofReal 2 * ENNReal.ofReal (I_φ2 * (S_tay * C_dec * I_sq) ^ 2 * (Q_T.card : ℝ)) * ENNReal.ofReal V_ball :=
        mul_le_mul_right (vol_ball3_leA m) _
    _ = ENNReal.ofReal (C_P2 * (Q_T.card : ℝ)) := by
        rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
        congr 1; dsimp only [C_P2]; ring


set_option maxHeartbeats 600000 in
private lemma step3_piece3_hd {m : ℕ}
    (φ_base φ_prev : SchwartzMap ℝ ℂ) (ζ : ℝ → ℝ)
    (hζ_cd : ContDiff ℝ (∞ : WithTop ℕ∞) ζ)
    (hζ_01 : ∀ x, 0 ≤ ζ x ∧ ζ x ≤ 1)
    (hζ_supp : ∀ x, ζ x ≠ 0 → |x| ≤ 2)
    (β : SchwartzMap (Param (m + 1)) ℂ) (hβ_re : ∀ W, 0 ≤ (β W).re)
    (hyoung : ∀ g : ℝ → ℂ, Integrable g volume →
      ∫⁻ t : ℝ, ENNReal.ofReal (‖∫ s : ℝ, φ_base (t - s) * g s‖ ^ 2) ≤
        ENNReal.ofReal ((∫ r : ℝ, ‖φ_base r‖ ^ 2) * (∫ s : ℝ, ‖g s‖) ^ 2))
    (J N₀ : ℕ) (D Z X H₀ : ℝ)
    (hD : 100 ≤ D) (hZ : 1 ≤ Z) (hZD_le1 : Z / D ≤ 1)
    (hβ_tail_X : ((∫ W in {W : Param (m + 1) | H₀ ≤ ‖W‖}, (β W).re) +
        ∑ r ∈ Finset.Ico 1 J, ∫ W in {W : Param (m + 1) | H₀ ≤ ‖W‖}, ‖iteratedFDeriv ℝ r (fun Q => β Q) W‖) ^ 2 *
        (4 * ((m + 2 : ℕ) : ℝ) * X) ^ (m + 2) ≤ 1)
    (U : Space (m + 1) ≃ₗᵢ[ℝ] Space (m + 1)) (θ : Space (m + 1))
    (hθ_sph : θ ∈ unitSphere (m + 1)) (hUθ : U (EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ)) = θ)
    (ψ_θ : Space (m + 1) → ℝ) (hψ_01 : ∀ u, 0 ≤ ψ_θ u ∧ ψ_θ u ≤ 1)
    (Γ_θ : Param (m + 1) → ℂ)
    (T Q_T : Finset (Param (m + 1))) (a : Param (m + 1) → ℂ) (b_prev : Param (m + 1) → Space (m + 1) → ℂ)
    (ha : ∀ P ∈ T, ‖a P‖ ≤ 1) (hb_norm : ∀ P ∈ T, ∀ u, ‖b_prev P u‖ ≤ 1)
    (hQ_card_le : (Q_T.card : ℝ) ≤ (4 * ((m + 2 : ℕ) : ℝ) * X) ^ (m + 2))
    (hS_Q_sub : ∀ ν ∈ Q_T.image (cubeIdxA Z), Q_T.filter (fun P => cubeIdxA Z P = ν) = T.filter (fun P => cubeIdxA Z P = ν))
    (dense_θ : Finset (((Fin (m + 1) → ℤ) × ℤ) × ℤ))
    (hbθ_der : ∀ r : ℕ, 1 ≤ r → ∀ W : Param (m + 1), iteratedFDeriv ℝ r (bThetaA Γ_θ) W = -(iteratedFDeriv ℝ r Γ_θ W))
    (hdense_tail : ∀ I ∈ dense_θ, ∀ W : Param (m + 1),
      euclidNormA (W - chartLA D θ (cubeAnchorA Z I.1 + ((0 : Space (m + 1)), (I.2 : ℝ)))) ≤ 20 →
      ‖(1 : ℂ) - Γ_θ W‖ ≤ ∫ W' in {W' : Param (m + 1) | H₀ ≤ ‖W'‖}, (β W').re ∧
      ∀ r : ℕ, ‖iteratedFDeriv ℝ (r + 1) Γ_θ W‖ ≤
        ∫ W' in {W' : Param (m + 1) | H₀ ≤ ‖W'‖}, ‖iteratedFDeriv ℝ (r + 1) (fun Q => β Q) W'‖)
    (hχ_far_01 : ∀ s : ℝ, 0 ≤ chiFarA ζ N₀ s ∧ chiFarA ζ N₀ s ≤ 1)
    (hhterm_int : ∀ ν r β_i v, Integrable (fun s : ℝ => vCoeffA D Z θ Γ_θ ν r β_i s * hTermUA φ_prev D Z U θ T a b_prev ν r β_i v s) volume) :
    let S_Q := Q_T.image (cubeIdxA Z)
    let S_all_Q := S_Q ×ˢ Finset.Icc (-(N₀ : ℤ)) (N₀ : ℤ)
    let S_dense_Q := S_all_Q.filter (fun I => I ∈ dense_θ)
    let V_ball : ℝ := 1 + volume.real (Metric.ball (0 : Space m) 3)
    let I_φ2 : ℝ := 1 + ∫ r : ℝ, ‖φ_base r‖ ^ 2
    let I_φ1 : ℝ := 1 + ∫ s : ℝ, ‖φ_prev s‖
    let S_tay3 : ℝ := 2 + ∑ r ∈ Finset.range J, ((m + 2 : ℝ) ^ r) * (6 * ((m + 1 : ℕ) : ℝ)) ^ r
    let C_P3 : ℝ := 2 * V_ball * I_φ2 * (S_tay3 * I_φ1) ^ 2
    ∫⁻ v in {w : Space m | ‖w‖ < 3}, ENNReal.ofReal (1 / Real.sqrt (1 - ‖v‖ ^ 2 / D ^ 2)) *
      ∫⁻ t : ℝ, ENNReal.ofReal (‖pieceP3A φ_base φ_prev ζ J D Z U θ ψ_θ Γ_θ T S_dense_Q a b_prev v t‖ ^ 2) ≤
      ENNReal.ofReal (C_P3 * (Q_T.card : ℝ)) := by
  intro S_Q S_all_Q S_dense_Q V_ball I_φ2 I_φ1 S_tay3 C_P3
  have hIφ2 : 1 ≤ I_φ2 := by dsimp only [I_φ2]; linarith [integral_nonneg (μ := (volume : Measure ℝ)) (fun r : ℝ => sq_nonneg ‖φ_base r‖)]
  have hIφ1 : 1 ≤ I_φ1 := by dsimp only [I_φ1]; have hnn : 0 ≤ ∫ s : ℝ, ‖φ_prev s‖ := integral_nonneg fun s => norm_nonneg _; linarith
  have hVball1 : 1 ≤ V_ball := by dsimp only [V_ball, Measure.real]; linarith [ENNReal.toReal_nonneg (a := volume (Metric.ball (0 : Space m) 3))]
  have hStay3 : 1 ≤ S_tay3 := by
    dsimp only [S_tay3]
    have hnn : 0 ≤ ∑ r ∈ Finset.range J, ((m + 2 : ℝ) ^ r) * (6 * ((m + 1 : ℕ) : ℝ)) ^ r := Finset.sum_nonneg fun r _ => by positivity
    linarith
  have hβ_tail_nn : 0 ≤ (∫ W in {W : Param (m + 1) | H₀ ≤ ‖W‖}, (β W).re) +
      ∑ r ∈ Finset.Ico 1 J, ∫ W in {W : Param (m + 1) | H₀ ≤ ‖W‖}, ‖iteratedFDeriv ℝ r (fun Q => β Q) W‖ :=
    add_nonneg (setIntegral_nonneg (isClosed_le continuous_const continuous_norm).measurableSet fun W _ => hβ_re W)
      (Finset.sum_nonneg fun r _ => setIntegral_nonneg (isClosed_le continuous_const continuous_norm).measurableSet fun _ _ => norm_nonneg _)
  let β_tail_sum : ℝ := (∫ W in {W : Param (m + 1) | H₀ ≤ ‖W‖}, (β W).re) +
      ∑ r ∈ Finset.Ico 1 J, ∫ W in {W : Param (m + 1) | H₀ ≤ ‖W‖}, ‖iteratedFDeriv ℝ r (fun Q => β Q) W‖
  let P_idx : ((Fin (m + 1) → ℤ) × ℤ) × ℤ → Param (m + 1) := fun I => cubeAnchorA Z I.1 + ((0 : Space (m + 1)), (I.2 : ℝ))
  let v_coeff := vCoeffA D Z θ Γ_θ
  let ΔP_u := deltaPUA D Z U θ
  let h_term_u := hTermUA φ_prev D Z U θ T a b_prev
  let χ_far := chiFarA ζ N₀
  let G3 := pieceG3A φ_prev ζ J D Z U θ ψ_θ Γ_θ T S_dense_Q a b_prev
  let P3 := pieceP3A φ_base φ_prev ζ J D Z U θ ψ_θ Γ_θ T S_dense_Q a b_prev
  have hG3_int_bd : ∀ v : Space m, ‖v‖ < 3 →
      Integrable (G3 v) volume ∧ ∫ u' : ℝ, ‖G3 v u'‖ ≤ S_tay3 * I_φ1 * β_tail_sum * (Q_T.card : ℝ) := by
    intro v hv
    have hterm_int : ∀ I ∈ S_dense_Q, ∀ r ∈ Finset.range J, ∀ β_i : Fin r → Fin (m + 2),
        Integrable (fun u' : ℝ => ((ζ (u' - piProj (capOmegaUA D U v) (cubeAnchorA Z I.1) - (I.2 : ℝ)) : ℝ) : ℂ) *
          v_coeff I.1 r β_i (u' - piProj (capOmegaUA D U v) (cubeAnchorA Z I.1)) *
          h_term_u I.1 r β_i v (u' - piProj (capOmegaUA D U v) (cubeAnchorA Z I.1))) volume := fun I _ r _ β_i => by
      have h1 : Integrable (fun s : ℝ => ((ζ (s - (I.2 : ℝ)) : ℝ) : ℂ) * v_coeff I.1 r β_i s * h_term_u I.1 r β_i v s) volume := by
        refine (hhterm_int I.1 r β_i v).norm.mono'
          (((Complex.continuous_ofReal.comp (hζ_cd.continuous.comp (continuous_id.sub continuous_const))).aestronglyMeasurable.mul
            (hhterm_int I.1 r β_i v).aestronglyMeasurable).congr (Eventually.of_forall fun s => by dsimp only [Function.comp_apply, Pi.mul_apply, Pi.sub_apply, id_eq]; ring))
          (Eventually.of_forall fun s => by
            rw [mul_assoc, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hζ_01 _).1]
            nlinarith [(hζ_01 (s - (I.2 : ℝ))).2, norm_nonneg (v_coeff I.1 r β_i s * h_term_u I.1 r β_i v s)])
      exact h1.comp_sub_right (piProj (capOmegaUA D U v) (cubeAnchorA Z I.1))
    have hG3_int : Integrable (G3 v) volume := by
      dsimp only [G3, pieceG3A]
      refine Integrable.const_mul (integrable_finsetSumA S_dense_Q fun I hI =>
        integrable_finsetSumA (Finset.range J) fun r hr =>
          Integrable.const_mul (integrable_finsetSumA Finset.univ fun β_i _ => hterm_int I hI r hr β_i) _) _
    refine ⟨hG3_int, ?_⟩
    -- Dense bound on `‖v_coeff I.1 r β_i s‖` whenever `ζ (s - I.2) ≠ 0` and `I ∈ S_dense_Q`!
    have hdense_v : ∀ I ∈ S_dense_Q, ∀ r ∈ Finset.range J, ∀ β_i : Fin r → Fin (m + 2), ∀ s : ℝ,
        ζ (s - (I.2 : ℝ)) ≠ 0 → ‖v_coeff I.1 r β_i s‖ ≤ β_tail_sum := by
      intro I hI r hr β_i s hζne
      have hI_d : I ∈ dense_θ := (Finset.mem_filter.mp hI).2
      have hsn : |s - (I.2 : ℝ)| ≤ 2 := hζ_supp _ hζne
      have hdist : euclidNormA (((chartLA D θ (cubeAnchorA Z I.1)).1, (chartLA D θ (cubeAnchorA Z I.1)).2 + s) -
          chartLA D θ (P_idx I)) ≤ 20 := by
        have hP_ch : chartLA D θ (P_idx I) =
            ((chartLA D θ (cubeAnchorA Z I.1)).1, (chartLA D θ (cubeAnchorA Z I.1)).2 + (I.2 : ℝ)) := by
          dsimp only [P_idx]; rw [chartLA_add, chartLA_zero_snd]; ext i <;> simp
        rw [hP_ch]; dsimp only [euclidNormA]
        have hsub1 : ((chartLA D θ (cubeAnchorA Z I.1)).1, (chartLA D θ (cubeAnchorA Z I.1)).2 + s) -
            ((chartLA D θ (cubeAnchorA Z I.1)).1, (chartLA D θ (cubeAnchorA Z I.1)).2 + (I.2 : ℝ)) =
            ((0 : Space (m + 1)), s - (I.2 : ℝ)) := by ext i <;> simp [sub_eq_add_neg] <;> ring
        rw [hsub1, norm_zero, zero_pow (by norm_num), zero_add, Real.sqrt_sq_eq_abs]; linarith
      obtain ⟨hd0, hd_r⟩ := hdense_tail I hI_d _ hdist
      have hbas : ∀ q : Fin r, ‖paramBasisA (m + 1) (β_i q)‖ = 1 := fun q => by
        dsimp only [paramBasisA]
        refine Fin.lastCases ?_ (fun i => ?_) (β_i q)
        · simp [Prod.norm_def]
        · simp [Prod.norm_def, PiLp.norm_single]
      dsimp only [v_coeff, vCoeffA]
      refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
      simp only [hbas, Finset.prod_const_one, mul_one]
      rcases Nat.eq_zero_or_pos r with rfl | hrpos
      · rw [norm_iteratedFDeriv_zero]
        exact hd0.trans (le_add_of_nonneg_right (Finset.sum_nonneg fun q _ =>
          setIntegral_nonneg (isClosed_le continuous_const continuous_norm).measurableSet fun _ _ => norm_nonneg _))
      · obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hrpos.ne'
        rw [hbθ_der (r' + 1) (Nat.succ_pos r'), norm_neg]
        refine (hd_r r').trans ?_
        dsimp only [β_tail_sum]
        have hmem : r' + 1 ∈ Finset.Ico 1 J := Finset.mem_Ico.mpr ⟨Nat.succ_pos r', Finset.mem_range.mp hr⟩
        have hle_sum := Finset.single_le_sum (f := fun q => ∫ W' in {W' : Param (m + 1) | H₀ ≤ ‖W'‖},
          ‖iteratedFDeriv ℝ q (fun Q => β Q) W'‖)
          (fun q _ => setIntegral_nonneg (isClosed_le continuous_const continuous_norm).measurableSet fun _ _ => norm_nonneg _) hmem
        linarith [setIntegral_nonneg (μ := (volume : Measure (Param (m + 1)))) (s := {W' : Param (m + 1) | H₀ ≤ ‖W'‖}) (isClosed_le continuous_const continuous_norm).measurableSet (f := fun W' => (β W').re) fun W' _ => hβ_re W']
    -- Rewrite `G3` grouped by `ν ∈ S_Q` and sum `n` inside `∫`!
    have hG3_pt : ∀ u' : ℝ, ‖G3 v u'‖ ≤ ∑ ν ∈ S_Q, ∑ r ∈ Finset.range J, ∑ β_i : Fin r → Fin (m + 2),
        β_tail_sum * (6 * ((m + 1 : ℕ) : ℝ)) ^ r *
          ∑ P ∈ T.filter (fun P => cubeIdxA Z P = ν),
            ‖φ_prev (u' - piProj (capOmegaUA D U v) (cubeAnchorA Z ν) - piProj (capOmegaUA D U v) (P - cubeAnchorA Z ν))‖ := by
      intro u'
      dsimp only [G3, pieceG3A]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hψ_01 _).1]
      refine (mul_le_mul_of_nonneg_right (hψ_01 _).2 (norm_nonneg _)).trans ?_
      rw [one_mul]
      have hle_all : ‖∑ I ∈ S_dense_Q, ∑ r ∈ Finset.range J, (((r.factorial : ℝ)⁻¹ : ℝ) : ℂ) * ∑ β_i : Fin r → Fin (m + 2),
          ((ζ (u' - piProj (capOmegaUA D U v) (cubeAnchorA Z I.1) - (I.2 : ℝ)) : ℝ) : ℂ) *
            v_coeff I.1 r β_i (u' - piProj (capOmegaUA D U v) (cubeAnchorA Z I.1)) *
            h_term_u I.1 r β_i v (u' - piProj (capOmegaUA D U v) (cubeAnchorA Z I.1))‖ ≤
          ∑ I ∈ S_dense_Q, ∑ r ∈ Finset.range J, ∑ β_i : Fin r → Fin (m + 2),
            ζ (u' - piProj (capOmegaUA D U v) (cubeAnchorA Z I.1) - (I.2 : ℝ)) *
              β_tail_sum * (6 * ((m + 1 : ℕ) : ℝ)) ^ r *
              ∑ P ∈ T.filter (fun P => cubeIdxA Z P = I.1),
                ‖φ_prev (u' - piProj (capOmegaUA D U v) (cubeAnchorA Z I.1) - piProj (capOmegaUA D U v) (P - cubeAnchorA Z I.1))‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun I hI => (norm_sum_le _ _).trans (Finset.sum_le_sum fun r hr => ?_))
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        have hinv1 : ((r.factorial : ℝ)⁻¹) ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast Nat.factorial_pos r)
        refine (mul_le_mul_of_nonneg_right hinv1 (norm_nonneg _)).trans ?_
        rw [one_mul]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun β_i _ => ?_)
        set s := u' - piProj (capOmegaUA D U v) (cubeAnchorA Z I.1)
        by_cases hζ0 : ζ (s - (I.2 : ℝ)) = 0
        · simp [hζ0]
        · rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hζ_01 _).1]
          have hv_d := hdense_v I hI r hr β_i s hζ0
          have hht : ‖h_term_u I.1 r β_i v s‖ ≤ (6 * ((m + 1 : ℕ) : ℝ)) ^ r *
              ∑ P ∈ T.filter (fun P => cubeIdxA Z P = I.1), ‖φ_prev (s - piProj (capOmegaUA D U v) (P - cubeAnchorA Z I.1))‖ := by
            dsimp only [h_term_u, hTermUA]; rw [Finset.mul_sum]
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun P hP => ?_)
            rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Finset.abs_prod]
            have hPT := (Finset.mem_filter.mp hP).1
            have hPν := (Finset.mem_filter.mp hP).2
            have hΔ := norm_deltaPA_le hD hZ U θ hθ_sph hUθ hPν hv.le
            have hprod : ∏ q : Fin r, |paramCoordA (m + 1) (β_i q) (ΔP_u I.1 P v)| ≤ (6 * ((m + 1 : ℕ) : ℝ)) ^ r := by
              calc ∏ q : Fin r, |paramCoordA (m + 1) (β_i q) (ΔP_u I.1 P v)|
                  ≤ ∏ _q : Fin r, (6 * ((m + 1 : ℕ) : ℝ)) := prod_le_prod_nonnegA Finset.univ _ _ (fun _ _ => abs_nonneg _) fun q _ => by
                    have hc : |paramCoordA (m + 1) (β_i q) (ΔP_u I.1 P v)| ≤ ‖ΔP_u I.1 P v‖ :=
                      paramCoordA_abs_le_norm (β_i q) (ΔP_u I.1 P v)
                    exact hc.trans (hΔ.trans (by nlinarith [hZD_le1]))
                _ = (6 * ((m + 1 : ℕ) : ℝ)) ^ r := by simp
            have hab1 : ‖a P‖ * ‖b_prev P (capOmegaUA D U v)‖ ≤ 1 := by
              nlinarith [ha P hPT, hb_norm P hPT (capOmegaUA D U v), norm_nonneg (a P), norm_nonneg (b_prev P (capOmegaUA D U v))]
            have h12 : ‖a P‖ * ‖b_prev P (capOmegaUA D U v)‖ * ∏ q : Fin r, |paramCoordA (m + 1) (β_i q) (ΔP_u I.1 P v)| ≤
                (6 * ((m + 1 : ℕ) : ℝ)) ^ r := by nlinarith [Finset.prod_nonneg (s := Finset.univ) fun q _ => abs_nonneg (paramCoordA (m + 1) (β_i q) (ΔP_u I.1 P v))]
            exact mul_le_mul_of_nonneg_right h12 (norm_nonneg _)
          have h1 := mul_le_mul hv_d hht (norm_nonneg _) hβ_tail_nn
          have h2 := mul_le_mul_of_nonneg_left h1 (hζ_01 (s - (I.2 : ℝ))).1
          linarith
      refine hle_all.trans ?_
      have hsub : S_dense_Q ⊆ S_all_Q := Finset.filter_subset _ _
      refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun I _ _ =>
        Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun β_i _ =>
          mul_nonneg (mul_nonneg (mul_nonneg (hζ_01 _).1 hβ_tail_nn) (by positivity))
            (Finset.sum_nonneg fun _ _ => norm_nonneg _)).trans ?_
      dsimp only [S_all_Q]; rw [Finset.sum_product]
      refine Finset.sum_le_sum fun ν _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_le_sum fun r _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_le_sum fun β_i _ => ?_
      have hfact : ∑ n ∈ Finset.Icc (-(N₀ : ℤ)) (N₀ : ℤ),
          ζ (u' - piProj (capOmegaUA D U v) (cubeAnchorA Z ν) - (n : ℝ)) * β_tail_sum * (6 * ((m + 1 : ℕ) : ℝ)) ^ r *
            ∑ P ∈ T.filter (fun P => cubeIdxA Z P = ν),
              ‖φ_prev (u' - piProj (capOmegaUA D U v) (cubeAnchorA Z ν) - piProj (capOmegaUA D U v) (P - cubeAnchorA Z ν))‖ =
          (∑ n ∈ Finset.Icc (-(N₀ : ℤ)) (N₀ : ℤ), ζ (u' - piProj (capOmegaUA D U v) (cubeAnchorA Z ν) - (n : ℝ))) *
            (β_tail_sum * (6 * ((m + 1 : ℕ) : ℝ)) ^ r *
              ∑ P ∈ T.filter (fun P => cubeIdxA Z P = ν),
                ‖φ_prev (u' - piProj (capOmegaUA D U v) (cubeAnchorA Z ν) - piProj (capOmegaUA D U v) (P - cubeAnchorA Z ν))‖) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun n _ => by ring
      rw [hfact]
      have hsum_le1 : ∑ n ∈ Finset.Icc (-(N₀ : ℤ)) (N₀ : ℤ),
          ζ (u' - piProj (capOmegaUA D U v) (cubeAnchorA Z ν) - (n : ℝ)) ≤ 1 := by
        have := (hχ_far_01 (u' - piProj (capOmegaUA D U v) (cubeAnchorA Z ν))).1
        dsimp only [χ_far, chiFarA] at this; linarith
      calc _ ≤ 1 * (β_tail_sum * (6 * ((m + 1 : ℕ) : ℝ)) ^ r *
            ∑ P ∈ T.filter (fun P => cubeIdxA Z P = ν),
              ‖φ_prev (u' - piProj (capOmegaUA D U v) (cubeAnchorA Z ν) - piProj (capOmegaUA D U v) (P - cubeAnchorA Z ν))‖) :=
          mul_le_mul_of_nonneg_right hsum_le1 (mul_nonneg (mul_nonneg hβ_tail_nn (by positivity))
            (Finset.sum_nonneg fun _ _ => norm_nonneg _))
        _ = _ := one_mul _
    have hrhs_int : Integrable (fun u' : ℝ => ∑ ν ∈ S_Q, ∑ r ∈ Finset.range J, ∑ β_i : Fin r → Fin (m + 2),
        β_tail_sum * (6 * ((m + 1 : ℕ) : ℝ)) ^ r *
          ∑ P ∈ T.filter (fun P => cubeIdxA Z P = ν),
            ‖φ_prev (u' - piProj (capOmegaUA D U v) (cubeAnchorA Z ν) - piProj (capOmegaUA D U v) (P - cubeAnchorA Z ν))‖) volume :=
      integrable_finsetSumA S_Q fun ν _ => integrable_finsetSumA (Finset.range J) fun r _ =>
        integrable_finsetSumA Finset.univ fun _ _ => Integrable.const_mul
          (integrable_finsetSumA _ fun P _ => (φ_prev.integrable.norm.comp_sub_right _).comp_sub_right _) _
    refine (integral_mono hG3_int.norm hrhs_int hG3_pt).trans ?_
    rw [integral_finsetSumA S_Q _ fun ν _ => integrable_finsetSumA (Finset.range J) fun r _ =>
      integrable_finsetSumA Finset.univ fun _ _ => Integrable.const_mul
        (integrable_finsetSumA _ fun P _ => (φ_prev.integrable.norm.comp_sub_right _).comp_sub_right _) _]
    have hper_ν : ∀ ν ∈ S_Q, ∫ u' : ℝ, ∑ r ∈ Finset.range J, ∑ β_i : Fin r → Fin (m + 2),
        β_tail_sum * (6 * ((m + 1 : ℕ) : ℝ)) ^ r *
          ∑ P ∈ T.filter (fun P => cubeIdxA Z P = ν),
            ‖φ_prev (u' - piProj (capOmegaUA D U v) (cubeAnchorA Z ν) - piProj (capOmegaUA D U v) (P - cubeAnchorA Z ν))‖ ≤
        S_tay3 * I_φ1 * β_tail_sum * ((T.filter (fun P => cubeIdxA Z P = ν)).card : ℝ) := fun ν _ => by
      rw [integral_finsetSumA (Finset.range J) _ fun r _ => integrable_finsetSumA Finset.univ fun _ _ =>
        Integrable.const_mul (integrable_finsetSumA _ fun P _ => (φ_prev.integrable.norm.comp_sub_right _).comp_sub_right _) _]
      have hper_r : ∀ r ∈ Finset.range J, ∫ u' : ℝ, ∑ β_i : Fin r → Fin (m + 2),
          β_tail_sum * (6 * ((m + 1 : ℕ) : ℝ)) ^ r *
            ∑ P ∈ T.filter (fun P => cubeIdxA Z P = ν),
              ‖φ_prev (u' - piProj (capOmegaUA D U v) (cubeAnchorA Z ν) - piProj (capOmegaUA D U v) (P - cubeAnchorA Z ν))‖ ≤
          ((m + 2 : ℝ) ^ r * (6 * ((m + 1 : ℕ) : ℝ)) ^ r) * (I_φ1 * β_tail_sum * ((T.filter (fun P => cubeIdxA Z P = ν)).card : ℝ)) := by
        intro r _
        rw [integral_finsetSumA Finset.univ _ fun _ _ => Integrable.const_mul
          (integrable_finsetSumA _ fun P _ => (φ_prev.integrable.norm.comp_sub_right _).comp_sub_right _) _]
        have hper_β : ∀ _β_i : Fin r → Fin (m + 2), ∫ u' : ℝ,
            β_tail_sum * (6 * ((m + 1 : ℕ) : ℝ)) ^ r *
              ∑ P ∈ T.filter (fun P => cubeIdxA Z P = ν),
                ‖φ_prev (u' - piProj (capOmegaUA D U v) (cubeAnchorA Z ν) - piProj (capOmegaUA D U v) (P - cubeAnchorA Z ν))‖ ≤
            (6 * ((m + 1 : ℕ) : ℝ)) ^ r * (I_φ1 * β_tail_sum * ((T.filter (fun P => cubeIdxA Z P = ν)).card : ℝ)) := fun _ => by
          rw [integral_const_mul, integral_finsetSumA _ _ fun P _ => (φ_prev.integrable.norm.comp_sub_right _).comp_sub_right _]
          have hP_le : ∑ P ∈ T.filter (fun P => cubeIdxA Z P = ν),
              ∫ u' : ℝ, ‖φ_prev (u' - piProj (capOmegaUA D U v) (cubeAnchorA Z ν) - piProj (capOmegaUA D U v) (P - cubeAnchorA Z ν))‖ ≤
              ((T.filter (fun P => cubeIdxA Z P = ν)).card : ℝ) * I_φ1 := by
            have h1 : ∀ P ∈ T.filter (fun P => cubeIdxA Z P = ν),
                ∫ u' : ℝ, ‖φ_prev (u' - piProj (capOmegaUA D U v) (cubeAnchorA Z ν) - piProj (capOmegaUA D U v) (P - cubeAnchorA Z ν))‖ ≤ I_φ1 := fun P _ => by
              rw [integral_sub_right_eq_self (μ := (volume : Measure ℝ))
                (fun s : ℝ => ‖φ_prev (s - piProj (capOmegaUA D U v) (P - cubeAnchorA Z ν))‖),
                integral_sub_right_eq_self (μ := (volume : Measure ℝ)) (fun s : ℝ => ‖φ_prev s‖)]
              dsimp only [I_φ1]; linarith
            refine (Finset.sum_le_sum h1).trans (le_of_eq ?_)
            rw [Finset.sum_const, nsmul_eq_mul]
          calc β_tail_sum * (6 * ((m + 1 : ℕ) : ℝ)) ^ r * _
              ≤ β_tail_sum * (6 * ((m + 1 : ℕ) : ℝ)) ^ r * (((T.filter (fun P => cubeIdxA Z P = ν)).card : ℝ) * I_φ1) :=
                mul_le_mul_of_nonneg_left hP_le (mul_nonneg hβ_tail_nn (by positivity))
            _ = _ := by ring
        refine (Finset.sum_le_sum fun β_i _ => hper_β β_i).trans (le_of_eq ?_)
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]
        push_cast; ring
      refine (Finset.sum_le_sum hper_r).trans ?_
      rw [← Finset.sum_mul]
      have hle_S3 : ∑ r ∈ Finset.range J, ((m + 2 : ℝ) ^ r * (6 * ((m + 1 : ℕ) : ℝ)) ^ r) ≤ S_tay3 := by
        dsimp only [S_tay3]; linarith
      calc _ ≤ S_tay3 * (I_φ1 * β_tail_sum * ((T.filter (fun P => cubeIdxA Z P = ν)).card : ℝ)) :=
          mul_le_mul_of_nonneg_right hle_S3 (mul_nonneg (mul_nonneg (by linarith) hβ_tail_nn) (Nat.cast_nonneg _))
        _ = _ := by ring
    refine (Finset.sum_le_sum hper_ν).trans ?_
    rw [← Finset.mul_sum]
    have hsum_card : ∑ ν ∈ S_Q, ((T.filter (fun P => cubeIdxA Z P = ν)).card : ℝ) = (Q_T.card : ℝ) := by
      have h1 : ∑ ν ∈ S_Q, (Q_T.filter (fun P => cubeIdxA Z P = ν)).card = Q_T.card := by
        rw [← Finset.card_biUnion (fun ν₁ _ ν₂ _ hne => Finset.disjoint_filter.mpr fun P _ h1 h2 => hne (h1.symm.trans h2))]
        congr 1; ext P; simp only [Finset.mem_biUnion, Finset.mem_filter, S_Q, Finset.mem_image]
        constructor
        · rintro ⟨_, _, hPQ, _⟩; exact hPQ
        · intro hPQ; exact ⟨cubeIdxA Z P, ⟨P, hPQ, rfl⟩, hPQ, rfl⟩
      have h2 : ∑ ν ∈ S_Q, (T.filter (fun P => cubeIdxA Z P = ν)).card = Q_T.card := by
        rw [← h1]; exact Finset.sum_congr rfl fun ν hν => by rw [hS_Q_sub ν hν]
      exact_mod_cast h2
    rw [hsum_card]
  have hinner_3 : ∀ v : Space m, ‖v‖ < 3 →
      ∫⁻ t : ℝ, ENNReal.ofReal (‖P3 v t‖ ^ 2) ≤ ENNReal.ofReal (I_φ2 * (S_tay3 * I_φ1) ^ 2 * (Q_T.card : ℝ)) := by
    intro v hv
    obtain ⟨hG3_int, hG3_bd⟩ := hG3_int_bd v hv
    refine (hyoung (G3 v) hG3_int).trans (ENNReal.ofReal_le_ofReal ?_)
    have hI2 : ∫ r : ℝ, ‖φ_base r‖ ^ 2 ≤ I_φ2 := by dsimp only [I_φ2]; linarith
    have hsq_bd : (∫ u' : ℝ, ‖G3 v u'‖) ^ 2 ≤ (S_tay3 * I_φ1) ^ 2 * (Q_T.card : ℝ) := by
      have h1 : (∫ u' : ℝ, ‖G3 v u'‖) ^ 2 ≤ (S_tay3 * I_φ1 * β_tail_sum * (Q_T.card : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (integral_nonneg fun _ => norm_nonneg _) hG3_bd 2
      refine h1.trans ?_
      have hβQ : β_tail_sum ^ 2 * (Q_T.card : ℝ) ≤ 1 :=
        (mul_le_mul_of_nonneg_left hQ_card_le (sq_nonneg _)).trans hβ_tail_X
      calc (S_tay3 * I_φ1 * β_tail_sum * (Q_T.card : ℝ)) ^ 2
          = (S_tay3 * I_φ1) ^ 2 * (Q_T.card : ℝ) * (β_tail_sum ^ 2 * (Q_T.card : ℝ)) := by ring
        _ ≤ (S_tay3 * I_φ1) ^ 2 * (Q_T.card : ℝ) * 1 := mul_le_mul_of_nonneg_left hβQ (by positivity)
        _ = (S_tay3 * I_φ1) ^ 2 * (Q_T.card : ℝ) := mul_one _
    rw [mul_assoc I_φ2]; exact mul_le_mul hI2 hsq_bd (sq_nonneg _) (by linarith)
  calc ∫⁻ v in {w : Space m | ‖w‖ < 3}, ENNReal.ofReal (1 / Real.sqrt (1 - ‖v‖ ^ 2 / D ^ 2)) *
        ∫⁻ t : ℝ, ENNReal.ofReal (‖P3 v t‖ ^ 2)
      ≤ ∫⁻ _v in {w : Space m | ‖w‖ < 3}, ENNReal.ofReal 2 * ENNReal.ofReal (I_φ2 * (S_tay3 * I_φ1) ^ 2 * (Q_T.card : ℝ)) :=
        setLIntegral_mono' (isOpen_lt continuous_norm continuous_const).measurableSet fun v hv =>
          mul_le_mul (ENNReal.ofReal_le_ofReal (jac_le2A hD hv)) (hinner_3 v hv) zero_le zero_le
    _ = ENNReal.ofReal 2 * ENNReal.ofReal (I_φ2 * (S_tay3 * I_φ1) ^ 2 * (Q_T.card : ℝ)) * volume {w : Space m | ‖w‖ < 3} :=
        setLIntegral_const _ _
    _ ≤ ENNReal.ofReal 2 * ENNReal.ofReal (I_φ2 * (S_tay3 * I_φ1) ^ 2 * (Q_T.card : ℝ)) * ENNReal.ofReal V_ball :=
        mul_le_mul_right (vol_ball3_leA m) _
    _ = ENNReal.ofReal (C_P3 * (Q_T.card : ℝ)) := by
        rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
        congr 1; dsimp only [C_P3]; ring


set_option maxHeartbeats 600000 in
private lemma step3_piece4_hd {m : ℕ}
    (φ_base φ_prev : SchwartzMap ℝ ℂ) (ζ : ℝ → ℝ)
    (hζ_cd : ContDiff ℝ (∞ : WithTop ℕ∞) ζ)
    (hζ_01 : ∀ x, 0 ≤ ζ x ∧ ζ x ≤ 1)
    (hζ_supp : ∀ x, ζ x ≠ 0 → |x| ≤ 2)
    (J N₀ : ℕ) (C_Φ C_cap C_b : ℕ → ℝ)
    (hCΦ1 : ∀ k, 1 ≤ C_Φ k) (hCcap1 : ∀ k, 1 ≤ C_cap k)
    (C_h1 C_hr C_nd : ℝ) (hCh1 : 1 ≤ C_h1) (hChr : 1 ≤ C_hr) (hCnd : 1 ≤ C_nd)
    (hcap_smooth_cd : ∀ (D : ℝ) (U : Space (m + 1) ≃ₗᵢ[ℝ] Space (m + 1)), ContDiff ℝ (∞ : WithTop ℕ∞) (capOmegaSmoothA D U))
    (hcap_smooth_dist : ∀ (D : ℝ), 0 < D → ∀ (U : Space (m + 1) ≃ₗᵢ[ℝ] Space (m + 1)) (θ : Space (m + 1)),
      U (EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ)) = θ → ∀ v : Space m, ‖v‖ / D ≤ ‖capOmegaSmoothA D U v - θ‖)
    (hpsi_der : ∀ (D : ℝ), 100 ≤ D → ∀ (U : Space (m + 1) ≃ₗᵢ[ℝ] Space (m + 1)) (ψ_θ : Space (m + 1) → ℝ),
      ContDiff ℝ (∞ : WithTop ℕ∞) ψ_θ →
      (∀ j ≤ m + 1, ∀ u, ‖iteratedFDeriv ℝ j ψ_θ u‖ ≤ C_cap j * D ^ j) →
      ∀ k ≤ m + 1, ∀ v : Space m, ‖v‖ ≤ 3 →
        ‖iteratedFDeriv ℝ k (fun w => ψ_θ (capOmegaSmoothA D U w)) v‖ ≤
          (k.factorial : ℝ) * (∑ j ∈ Finset.range (m + 2), C_cap j) * (∑ j ∈ Finset.range (m + 2), C_Φ j) ^ k)
    (hstep1_hC : ∀ (Z D : ℝ), 1 ≤ Z → Z ≤ D → 100 ≤ D →
      ∀ (U : Space (m + 1) ≃ₗᵢ[ℝ] Space (m + 1)) (θ : Space (m + 1)),
        U (EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ)) = θ →
        ∀ (ν : (Fin (m + 1) → ℤ) × ℤ) (T_ν : Finset (Param (m + 1))) (a : Param (m + 1) → ℂ)
          (b_prev : Param (m + 1) → Space (m + 1) → ℂ),
          (∀ P ∈ T_ν, cubeIdxA Z P = ν) → (∀ P ∈ T_ν, ‖a P‖ ≤ 1) →
          (∀ P ∈ T_ν, ContDiff ℝ (∞ : WithTop ℕ∞) (b_prev P)) →
          (∀ P ∈ T_ν, ∀ u, ‖b_prev P u‖ ≤ 1) →
          (∀ P ∈ T_ν, ∀ j ≤ m + 1, ∀ u, ‖iteratedFDeriv ℝ j (b_prev P) u‖ ≤ C_b j * Z ^ j) →
          let P_ν := cubeAnchorA Z ν
          let hC : Space m → ℝ → ℂ := fun v t =>
            ∑ P ∈ T_ν, a P * b_prev P (capOmegaUA D U v) * φ_prev (t - piProj (capOmegaUA D U v) (P - P_ν))
          ∀ (n : ℤ),
            let α : ℝ :=
              (∫ v in {w : Space m | ‖w‖ < 3}, ∫ t : ℝ, (1 + |(n : ℝ) - t|) ^ (-12 : ℝ) * ‖hC v t‖) +
              (Z / D) * ∑ P ∈ T_ν, (1 + |(n : ℝ) - piProj θ (P - P_ν)|) ^ (-12 : ℝ)
            ∀ k ≤ m + 1, ∀ (v : Space m) (t : ℝ), ‖v‖ ≤ 5 / 2 → |t - (n : ℝ)| ≤ 2 →
              ‖iteratedFDeriv ℝ k (fun w => hC w t) v‖ ≤ C_h1 * α)
    (hstep1_hCr : ∀ (Z D : ℝ), 1 ≤ Z → Z ≤ D → 100 ≤ D →
      ∀ (U : Space (m + 1) ≃ₗᵢ[ℝ] Space (m + 1)) (θ : Space (m + 1)),
        θ ∈ unitSphere (m + 1) → U (EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ)) = θ →
        ∀ (ν : (Fin (m + 1) → ℤ) × ℤ) (T_ν : Finset (Param (m + 1))) (a : Param (m + 1) → ℂ)
          (b_prev : Param (m + 1) → Space (m + 1) → ℂ),
          (∀ P ∈ T_ν, cubeIdxA Z P = ν) → (∀ P ∈ T_ν, ‖a P‖ ≤ 1) →
          (∀ P ∈ T_ν, ContDiff ℝ (∞ : WithTop ℕ∞) (b_prev P)) →
          (∀ P ∈ T_ν, ∀ u, ‖b_prev P u‖ ≤ 1) →
          (∀ P ∈ T_ν, ∀ j ≤ m + 1, ∀ u, ‖iteratedFDeriv ℝ j (b_prev P) u‖ ≤ C_b j * Z ^ j) →
          let P_ν := cubeAnchorA Z ν
          let ΔP : Param (m + 1) → Space m → Param (m + 1) := fun P w =>
            chartLA D θ (P - P_ν) - ((0 : Space (m + 1)), piProj (capOmegaUA D U w) (P - P_ν))
          ∀ (r : ℕ), 1 ≤ r → r < J → ∀ (β_idx : Fin r → Fin (m + 2)),
            let hCr : Space m → ℝ → ℂ := fun v t =>
              ∑ P ∈ T_ν, a P * b_prev P (capOmegaUA D U v) *
                (((∏ i : Fin r, paramCoordA (m + 1) (β_idx i) (ΔP P v) : ℝ) : ℂ)) *
                φ_prev (t - piProj (capOmegaUA D U v) (P - P_ν))
            ∀ (n : ℤ), ∀ k ≤ m + 1, ∀ (v : Space m) (t : ℝ), ‖v‖ ≤ 5 / 2 → |t - (n : ℝ)| ≤ 2 →
              ‖iteratedFDeriv ℝ k (fun w => hCr w t) v‖ ≤
                C_hr * ((Z / D) * ∑ P ∈ T_ν, (1 + |(n : ℝ) - piProj θ (P - P_ν)|) ^ (-12 : ℝ)))
    (hstep3_nd : ∀ (D A H₀ T_rad C_f : ℝ), 100 ≤ D → 0 < A → 1 ≤ H₀ → H₀ ≤ T_rad → 0 ≤ C_f →
      ∀ (U : Space (m + 1) ≃ₗᵢ[ℝ] Space (m + 1)) (θ : Space (m + 1)),
        θ ∈ unitSphere (m + 1) → U (EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ)) = θ →
        ∀ (all S_nd : Finset (((Fin (m + 1) → ℤ) × ℤ) × ℤ))
          (P_idx : (((Fin (m + 1) → ℤ) × ℤ) × ℤ) → Param (m + 1))
          (α : (((Fin (m + 1) → ℤ) × ℤ) × ℤ) → ℝ)
          (ftilde : (((Fin (m + 1) → ℤ) × ℤ) × ℤ) → Space m → ℝ → ℂ),
          S_nd ⊆ all → (∀ k ∈ all, 0 ≤ α k) →
          (∀ I ∈ S_nd, ∀ I' ∈ S_nd, euclidNormA (chartLA D θ (P_idx I') - chartLA D θ (P_idx I)) < T_rad) →
          (∀ I ∈ S_nd, ∀ H : ℝ, H₀ ≤ H → H ≤ T_rad →
            ∑ k ∈ all.filter (fun k => euclidNormA (chartLA D θ (P_idx k) - chartLA D θ (P_idx I)) < H), α k ≤ A * H) →
          (∀ I ∈ S_nd, ContDiff ℝ (∞ : WithTop ℕ∞) (fun p : Space m × ℝ => ftilde I p.1 p.2)) →
          (∀ I ∈ S_nd, ∀ v : Space m, ∀ s' : ℝ, 2 < ‖v‖ ∨ 2 < |s'| → ftilde I v s' = 0) →
          (∀ I ∈ S_nd, ∀ k ≤ m + 1, ∀ v : Space m, ∀ s' : ℝ,
            ‖iteratedFDeriv ℝ k (fun w => ftilde I w s') v‖ ≤ C_f * α I) →
          ∫⁻ v in {w : Space m | ‖w‖ < 3}, ENNReal.ofReal (1 / Real.sqrt (1 - ‖v‖ ^ 2 / D ^ 2)) *
            ∫⁻ t : ℝ, ENNReal.ofReal (‖∑ I ∈ S_nd, ∫ s' : ℝ,
              φ_base (t - piProj (capOmegaUA D U v) (P_idx I) - s') * ftilde I v s'‖ ^ 2) ≤
            ENNReal.ofReal (C_nd * C_f ^ 2 * A * H₀ * ∑ I ∈ S_nd, α I))
    (hsame_X : ∀ (D Z X T_rad : ℝ), 10 ≤ D → 1 ≤ Z → 10 ≤ X →
      ∀ (q_XZ : ℕ), 1 ≤ q_XZ → X = (q_XZ : ℝ) * Z → T_rad = (100 * ((m + 2 : ℕ) : ℝ) * X) ^ 2 →
      ∀ (N₀ : ℕ), N₀ = Nat.ceil (100 * ((m + 2 : ℕ) : ℝ) * X) →
      ∀ θ ∈ unitSphere (m + 1), ∀ (ν_Q ν ν' : (Fin (m + 1) → ℤ) × ℤ) (P P' : Param (m + 1)),
        cubeIdxA X P = ν_Q → cubeIdxA Z P = ν → cubeIdxA X P' = ν_Q → cubeIdxA Z P' = ν' →
        ∀ (n n' : ℤ), (-(N₀ : ℤ) ≤ n ∧ n ≤ (N₀ : ℤ)) → (-(N₀ : ℤ) ≤ n' ∧ n' ≤ (N₀ : ℤ)) →
          euclidNormA (chartLA D θ (cubeAnchorA Z ν' + ((0 : Space (m + 1)), (n' : ℝ))) -
            chartLA D θ (cubeAnchorA Z ν + ((0 : Space (m + 1)), (n : ℝ)))) < T_rad)
    (D Z X T_rad H₀ A : ℝ) (q_XZ : ℕ)
    (hD : 100 ≤ D) (hZ : 1 ≤ Z) (hZD : Z ≤ D) (hX : 10 ≤ X) (hqXZ : 1 ≤ q_XZ)
    (hXZ : X = (q_XZ : ℝ) * Z) (hTrad : T_rad = (100 * ((m + 2 : ℕ) : ℝ) * X) ^ 2)
    (hN0 : N₀ = Nat.ceil (100 * ((m + 2 : ℕ) : ℝ) * X))
    (hH0 : 100 ≤ H₀) (hH0T : H₀ ≤ T_rad) (hA : 0 < A)
    (U : Space (m + 1) ≃ₗᵢ[ℝ] Space (m + 1)) (θ : Space (m + 1))
    (hθ_sph : θ ∈ unitSphere (m + 1)) (hUθ : U (EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ)) = θ)
    (ψ_θ : Space (m + 1) → ℝ)
    (hψ_cd : ContDiff ℝ (∞ : WithTop ℕ∞) ψ_θ)
    (hψ_supp : ∀ u, ψ_θ u ≠ 0 → ‖u - θ‖ ≤ 2 / D)
    (hψ_der : ∀ j ≤ m + 1, ∀ u, ‖iteratedFDeriv ℝ j ψ_θ u‖ ≤ C_cap j * D ^ j)
    (Γ_θ : Param (m + 1) → ℂ)
    (T : Finset (Param (m + 1))) (ν_Q : (Fin (m + 1) → ℤ) × ℤ)
    (a : Param (m + 1) → ℂ) (b_prev : Param (m + 1) → Space (m + 1) → ℂ)
    (ha : ∀ P ∈ T, ‖a P‖ ≤ 1)
    (hb_cd : ∀ P ∈ T, ContDiff ℝ (∞ : WithTop ℕ∞) (b_prev P))
    (hb_norm : ∀ P ∈ T, ∀ u, ‖b_prev P u‖ ≤ 1)
    (hb_der : ∀ P ∈ T, ∀ j ≤ m + 1, ∀ u, ‖iteratedFDeriv ℝ j (b_prev P) u‖ ≤ C_b j * Z ^ j)
    (M_β : ℕ → ℝ) (hMβ1 : ∀ r, 1 ≤ M_β r)
    (hbθ_cd : ContDiff ℝ (∞ : WithTop ℕ∞) (bThetaA Γ_θ))
    (hv_bd : ∀ ν r β_i s, ‖vCoeffA D Z θ Γ_θ ν r β_i s‖ ≤ 2 + M_β r) :
    let all : Finset (((Fin (m + 1) → ℤ) × ℤ) × ℤ) := T.image (cubeIdxA Z) ×ˢ Finset.Icc (-(N₀ : ℤ)) (N₀ : ℤ)
    let P_idx : ((Fin (m + 1) → ℤ) × ℤ) × ℤ → Param (m + 1) := fun I => cubeAnchorA Z I.1 + ((0 : Space (m + 1)), (I.2 : ℝ))
    let hC_θ : ((Fin (m + 1) → ℤ) × ℤ) → Space m → ℝ → ℂ := fun ν v t =>
      ∑ P ∈ T.filter (fun P => cubeIdxA Z P = ν), a P * b_prev P (capOmegaUA D U v) *
        φ_prev (t - piProj (capOmegaUA D U v) (P - cubeAnchorA Z ν))
    let α_θ : (((Fin (m + 1) → ℤ) × ℤ) × ℤ) → ℝ := fun I =>
      (∫ v in {w : Space m | ‖w‖ < 3}, ∫ t : ℝ, (1 + |(I.2 : ℝ) - t|) ^ (-12 : ℝ) * ‖hC_θ I.1 v t‖) +
      (Z / D) * ∑ P ∈ T.filter (fun P => cubeIdxA Z P = I.1),
        (1 + |(I.2 : ℝ) - piProj θ (P - cubeAnchorA Z I.1)|) ^ (-12 : ℝ)
    let dense_θ : Finset (((Fin (m + 1) → ℤ) × ℤ) × ℤ) :=
      all.filter (fun I => ∃ H : ℝ, H₀ ≤ H ∧ H ≤ T_rad ∧
        A * H < ∑ I' ∈ all.filter (fun I' => euclidNormA (chartLA D θ (P_idx I') - chartLA D θ (P_idx I)) < H), α_θ I')
    let Q_T := T.filter (fun P => cubeIdxA X P = ν_Q)
    let S_Q := Q_T.image (cubeIdxA Z)
    let S_nd_Q := (S_Q ×ˢ Finset.Icc (-(N₀ : ℤ)) (N₀ : ℤ)).filter (fun I => I ∉ dense_θ)
    let B_cap : ℝ := ∑ j ∈ Finset.range (m + 2), C_cap j
    let B_Φ : ℝ := ∑ j ∈ Finset.range (m + 2), C_Φ j
    let K_ψ : ℝ := ((m + 1).factorial : ℝ) * B_cap * B_Φ ^ (m + 1)
    let S_tay : ℝ := 2 + ∑ r ∈ Finset.range J, ((m + 2 : ℝ) ^ r) * (2 + M_β r) * (6 * ((m + 1 : ℕ) : ℝ)) ^ r
    let C_f : ℝ := (2 : ℝ) ^ (m + 1) * K_ψ * (S_tay * (C_h1 + C_hr))
    let C_P4 : ℝ := C_nd * C_f ^ 2
    ∫⁻ v in {w : Space m | ‖w‖ < 3}, ENNReal.ofReal (1 / Real.sqrt (1 - ‖v‖ ^ 2 / D ^ 2)) *
      ∫⁻ t : ℝ, ENNReal.ofReal (‖pieceP4A φ_base φ_prev ζ J D Z U θ ψ_θ Γ_θ T S_nd_Q a b_prev v t‖ ^ 2) ≤
      ENNReal.ofReal (C_P4 * A * H₀ * ∑ I ∈ S_nd_Q, α_θ I) := by
  intro all P_idx hC_θ α_θ dense_θ Q_T S_Q S_nd_Q B_cap B_Φ K_ψ S_tay C_f C_P4
  have hDpos : 0 < D := by linarith
  have hBcap1 : 1 ≤ B_cap := by
    have h0 : (0 : ℕ) ∈ Finset.range (m + 2) := Finset.mem_range.mpr (by omega)
    exact (hCcap1 0).trans (Finset.single_le_sum (fun j _ => le_trans zero_le_one (hCcap1 j)) h0)
  have hBΦ1 : 1 ≤ B_Φ := by
    have h0 : (0 : ℕ) ∈ Finset.range (m + 2) := Finset.mem_range.mpr (by omega)
    exact (hCΦ1 0).trans (Finset.single_le_sum (fun j _ => le_trans zero_le_one (hCΦ1 j)) h0)
  have hKψ1 : 1 ≤ K_ψ := by
    have hf : (1 : ℝ) ≤ ((m + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (m + 1)
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hf hBcap1) (one_le_pow₀ hBΦ1)
  have hStay1 : 1 ≤ S_tay := by
    dsimp only [S_tay]
    have hnn : 0 ≤ ∑ r ∈ Finset.range J, ((m + 2 : ℝ) ^ r) * (2 + M_β r) * (6 * ((m + 1 : ℕ) : ℝ)) ^ r :=
      Finset.sum_nonneg fun r _ => by have := hMβ1 r; positivity
    linarith
  have hCf1 : 1 ≤ C_f := by
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ (m + 1) := one_le_pow₀ (by norm_num)
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h2 hKψ1)
      (one_le_mul_of_one_le_of_one_le hStay1 (by linarith))
  have hα_nn : ∀ I ∈ all, 0 ≤ α_θ I := fun I _ => by
    dsimp only [α_θ]
    refine add_nonneg (setIntegral_nonneg (isOpen_lt continuous_norm continuous_const).measurableSet fun v _ =>
      integral_nonneg fun t => mul_nonneg (by positivity) (norm_nonneg _))
      (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity))
  have hS_nd_sub : S_nd_Q ⊆ all := fun I hI => by
    have h1 := (Finset.mem_filter.mp hI).1
    obtain ⟨hνQ', hn⟩ := Finset.mem_product.mp h1
    obtain ⟨P, hPQ, hPZ⟩ := Finset.mem_image.mp hνQ'
    exact Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨P, (Finset.mem_filter.mp hPQ).1, hPZ⟩, hn⟩
  let b_θ := bThetaA Γ_θ
  let v_coeff := vCoeffA D Z θ Γ_θ
  let ΔP_u := deltaPUA D Z U θ
  let ΔP_s := deltaPSA D Z U θ
  let h_term_u := hTermUA φ_prev D Z U θ T a b_prev
  let h_term_s := hTermSA φ_prev D Z U θ T a b_prev
  let ftilde := ftildeA φ_prev ζ J D Z U θ ψ_θ Γ_θ T a b_prev
  -- Verify all 5 hypotheses of `hstep3_nd`:
  have hdist_T : ∀ I ∈ S_nd_Q, ∀ I' ∈ S_nd_Q,
      euclidNormA (chartLA D θ (P_idx I') - chartLA D θ (P_idx I)) < T_rad := by
    intro I hI I' hI'
    obtain ⟨hIν, hIn⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hI).1
    obtain ⟨hI'ν, hI'n⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hI').1
    obtain ⟨P, hPQ, hPZ⟩ := Finset.mem_image.mp hIν
    obtain ⟨P', hP'Q, hP'Z⟩ := Finset.mem_image.mp hI'ν
    exact hsame_X D Z X T_rad (by linarith) hZ hX q_XZ hqXZ hXZ hTrad N₀ hN0 θ hθ_sph ν_Q I.1 I'.1 P P'
      (Finset.mem_filter.mp hPQ).2 hPZ (Finset.mem_filter.mp hP'Q).2 hP'Z
      I.2 I'.2 (Finset.mem_Icc.mp hIn) (Finset.mem_Icc.mp hI'n)
  have hnd_hyp : ∀ I ∈ S_nd_Q, ∀ H : ℝ, H₀ ≤ H → H ≤ T_rad →
      ∑ k ∈ all.filter (fun k => euclidNormA (chartLA D θ (P_idx k) - chartLA D θ (P_idx I)) < H), α_θ k ≤ A * H := by
    intro I hI H hH0_H hH_T
    have hnot : I ∉ dense_θ := (Finset.mem_filter.mp hI).2
    by_contra hgt; push Not at hgt
    exact hnot (Finset.mem_filter.mpr ⟨hS_nd_sub hI, H, hH0_H, hH_T, hgt⟩)
  have hft_cd : ∀ I ∈ S_nd_Q, ContDiff ℝ (∞ : WithTop ℕ∞) (fun p : Space m × ℝ => ftilde I p.1 p.2) := by
    intro I _
    have hψs : ContDiff ℝ (∞ : WithTop ℕ∞) (fun p : Space m × ℝ => ((ψ_θ (capOmegaSmoothA D U p.1) : ℝ) : ℂ)) :=
      Complex.ofRealLI.contDiff.comp ((hψ_cd).comp ((hcap_smooth_cd D U).comp contDiff_fst))
    have hζs : ContDiff ℝ (∞ : WithTop ℕ∞) (fun p : Space m × ℝ => ((ζ p.2 : ℝ) : ℂ)) :=
      Complex.ofRealLI.contDiff.comp (hζ_cd.comp contDiff_snd)
    have hsum_cd : ContDiff ℝ (∞ : WithTop ℕ∞) (fun p : Space m × ℝ => ∑ r ∈ Finset.range J,
        (((r.factorial : ℝ)⁻¹ : ℝ) : ℂ) * ∑ β_i : Fin r → Fin (m + 2),
          v_coeff I.1 r β_i ((I.2 : ℝ) + p.2) * h_term_s I.1 r β_i p.1 ((I.2 : ℝ) + p.2)) := by
      refine ContDiff.sum fun r _ => contDiff_const.mul (ContDiff.sum fun β_i _ => ?_)
      have hv_cd : ContDiff ℝ (∞ : WithTop ℕ∞) (fun p : Space m × ℝ => v_coeff I.1 r β_i ((I.2 : ℝ) + p.2)) := by
        dsimp only [v_coeff, vCoeffA]
        exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin r => Param (m + 1)) ℂ
          (fun q => paramBasisA (m + 1) (β_i q))).contDiff.comp
          ((hbθ_cd.iteratedFDeriv_right (i := r) (by simp)).comp (contDiff_const.prodMk (contDiff_const.add (contDiff_const.add contDiff_snd))))
      have hh_cd : ContDiff ℝ (∞ : WithTop ℕ∞) (fun p : Space m × ℝ => h_term_s I.1 r β_i p.1 ((I.2 : ℝ) + p.2)) := by
        dsimp only [h_term_s, hTermSA]
        refine ContDiff.sum fun P hP => ?_
        have hPT := (Finset.mem_filter.mp hP).1
        have hpi_cd : ContDiff ℝ (∞ : WithTop ℕ∞) (fun p : Space m × ℝ => piProj (capOmegaSmoothA D U p.1) (P - cubeAnchorA Z I.1)) :=
          contDiff_const.add (contDiff_const.inner ℝ ((hcap_smooth_cd D U).comp contDiff_fst))
        have hΔ_cd : ContDiff ℝ (∞ : WithTop ℕ∞) (fun p : Space m × ℝ => ΔP_s I.1 P p.1) :=
          contDiff_const.sub (contDiff_const.prodMk hpi_cd)
        have hpc_cd : ∀ q : Fin r, ContDiff ℝ (∞ : WithTop ℕ∞) (fun p : Space m × ℝ => paramCoordA (m + 1) (β_i q) (ΔP_s I.1 P p.1)) := fun q =>
              paramCoordA_contDiff (β_i q) hΔ_cd
        exact ((contDiff_const.mul ((hb_cd P hPT).comp ((hcap_smooth_cd D U).comp contDiff_fst))).mul
          (Complex.ofRealLI.contDiff.comp (contDiff_finsetProdA Finset.univ _ fun q _ => hpc_cd q))).mul
          (φ_prev.smooth'.comp ((contDiff_const.add contDiff_snd).sub hpi_cd))
      exact hv_cd.mul hh_cd
    exact (hψs.mul hζs).mul hsum_cd
  have hft_supp : ∀ I ∈ S_nd_Q, ∀ v s', 2 < ‖v‖ ∨ 2 < |s'| → ftilde I v s' = 0 := by
    intro I _ v s' hor
    dsimp only [ftilde, ftildeA]
    rcases hor with hv2 | hs2
    · have hψ0 : ψ_θ (capOmegaSmoothA D U v) = 0 := by
        by_contra hne
        have hle := hψ_supp _ hne
        have hge := hcap_smooth_dist D hDpos U θ hUθ v
        have : 2 / D < ‖v‖ / D := div_lt_div_of_pos_right hv2 hDpos
        linarith
      simp [hψ0]
    · have hζ0 : ζ s' = 0 := by by_contra hne; linarith [hζ_supp s' hne]
      simp [hζ0]
  have hft_der : ∀ I ∈ S_nd_Q, ∀ k ≤ m + 1, ∀ v s',
      ‖iteratedFDeriv ℝ k (fun w => ftilde I w s') v‖ ≤ C_f * α_θ I := by
    intro I hI k hk v s'
    have hαI_nn : 0 ≤ α_θ I := hα_nn I (hS_nd_sub hI)
    by_cases hs2 : 2 < |s'|
    · have h0 : (fun w => ftilde I w s') = fun _ => (0 : ℂ) := funext fun w => hft_supp I hI w s' (Or.inr hs2)
      rw [h0]
      have hz : iteratedFDeriv ℝ k (fun _ : Space m => (0 : ℂ)) v = 0 := by
        cases k with
        | zero => ext _; simp
        | succ k' => rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k'), Pi.zero_apply]
      rw [hz, norm_zero]; exact mul_nonneg (by linarith) hαI_nn
    · by_cases hv2 : 2 < ‖v‖
      · have hopen : {w : Space m | 2 < ‖w‖} ∈ nhds v :=
          (isOpen_lt continuous_const continuous_norm).mem_nhds hv2
        have hev : (fun w => ftilde I w s') =ᶠ[nhds v] fun _ => (0 : ℂ) :=
          Filter.eventuallyEq_iff_exists_mem.mpr ⟨_, hopen, fun w hw => hft_supp I hI w s' (Or.inl hw)⟩
        rw [(hev.iteratedFDeriv ℝ k).eq_of_nhds]
        have hz : iteratedFDeriv ℝ k (fun _ : Space m => (0 : ℂ)) v = 0 := by
          cases k with
          | zero => ext _; simp
          | succ k' => rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k'), Pi.zero_apply]
        rw [hz, norm_zero]; exact mul_nonneg (by linarith) hαI_nn
      · push Not at hs2 hv2
        -- Here `‖v‖ ≤ 2 ≤ 5/2` and `|((I.2 : ℝ) + s') - I.2| = |s'| ≤ 2`!
        -- Rewrite `ftilde I w s' = ((ψ_θ (capOmegaSmoothA D U w) : ℝ) : ℂ) * g_sum w` and apply Leibniz!
        let f_ψ : Space m → ℂ := fun w => ((ψ_θ (capOmegaSmoothA D U w) : ℝ) : ℂ)
        let f_g : Space m → ℂ := fun w => ((ζ s' : ℝ) : ℂ) * ∑ r ∈ Finset.range J,
          (((r.factorial : ℝ)⁻¹ : ℝ) : ℂ) * ∑ β_i : Fin r → Fin (m + 2),
            v_coeff I.1 r β_i ((I.2 : ℝ) + s') * h_term_s I.1 r β_i w ((I.2 : ℝ) + s')
        have hft_eq : (fun w => ftilde I w s') = fun w => f_ψ w * f_g w := funext fun w => by
          dsimp only [ftilde, ftildeA, f_ψ, f_g]; ring
        have hfψ_cd : ContDiff ℝ (∞ : WithTop ℕ∞) f_ψ :=
          Complex.ofRealLI.contDiff.comp ((hψ_cd).comp (hcap_smooth_cd D U))
        have hfg_cd : ContDiff ℝ (∞ : WithTop ℕ∞) f_g := by
          dsimp only [f_g]
          refine contDiff_const.mul (ContDiff.sum fun r _ => contDiff_const.mul (ContDiff.sum fun β_i _ =>
            contDiff_const.mul ?_))
          dsimp only [h_term_s, hTermSA]
          refine ContDiff.sum fun P hP => ?_
          have hPT := (Finset.mem_filter.mp hP).1
          have hpi_cd : ContDiff ℝ (∞ : WithTop ℕ∞) (fun w : Space m => piProj (capOmegaSmoothA D U w) (P - cubeAnchorA Z I.1)) :=
            contDiff_const.add (contDiff_const.inner ℝ (hcap_smooth_cd D U))
          have hΔ_cd : ContDiff ℝ (∞ : WithTop ℕ∞) (fun w : Space m => ΔP_s I.1 P w) :=
            contDiff_const.sub (contDiff_const.prodMk hpi_cd)
          have hpc_cd : ∀ q : Fin r, ContDiff ℝ (∞ : WithTop ℕ∞) (fun w : Space m => paramCoordA (m + 1) (β_i q) (ΔP_s I.1 P w)) := fun q =>
                paramCoordA_contDiff (β_i q) hΔ_cd
          exact ((contDiff_const.mul ((hb_cd P hPT).comp (hcap_smooth_cd D U))).mul
            (Complex.ofRealLI.contDiff.comp (contDiff_finsetProdA Finset.univ _ fun q _ => hpc_cd q))).mul
            (φ_prev.smooth'.comp (contDiff_const.sub hpi_cd))
        have hfψ_bd : ∀ l ≤ m + 1, ‖iteratedFDeriv ℝ l f_ψ v‖ ≤ K_ψ := fun l hl => by
          dsimp only [f_ψ]
          rw [show (fun w => ((ψ_θ (capOmegaSmoothA D U w) : ℝ) : ℂ)) = Complex.ofRealLI ∘ (ψ_θ ∘ capOmegaSmoothA D U) from rfl,
            Complex.ofRealLI.norm_iteratedFDeriv_comp_left
              ((hψ_cd.comp (hcap_smooth_cd D U)).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)) le_rfl]
          refine (hpsi_der D hD U ψ_θ hψ_cd hψ_der l hl v (by linarith)).trans ?_
          have hfac : (l.factorial : ℝ) ≤ ((m + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_le hl
          have hpow : B_Φ ^ l ≤ B_Φ ^ (m + 1) := pow_le_pow_right₀ hBΦ1 hl
          dsimp only [K_ψ, B_cap, B_Φ] at *
          exact mul_le_mul (mul_le_mul_of_nonneg_right hfac (by linarith)) hpow (by positivity) (by positivity)
        have hfg_bd : ∀ l ≤ m + 1, ‖iteratedFDeriv ℝ l f_g v‖ ≤ S_tay * (C_h1 + C_hr) * α_θ I := by
          intro l hl
          -- On `ball v 1`, `‖w‖ < 3 ≤ 10`, so `h_term_s = h_term_u`!
          have hopen : {w : Space m | ‖w‖ < 10} ∈ nhds v :=
            (isOpen_lt continuous_norm continuous_const).mem_nhds (show ‖v‖ < 10 by linarith)
          have hht_ev : ∀ r β_i, (fun w => h_term_s I.1 r β_i w ((I.2 : ℝ) + s')) =ᶠ[nhds v]
              fun w => h_term_u I.1 r β_i w ((I.2 : ℝ) + s') := fun r β_i =>
            Filter.eventuallyEq_iff_exists_mem.mpr ⟨_, hopen, fun w hw => by
              dsimp only [h_term_s, h_term_u, ΔP_s, ΔP_u, hTermSA, hTermUA, deltaPSA, deltaPUA]
              rw [capOmegaSmoothA_eq_capOmegaUA hD U (show ‖w‖ ≤ 10 from le_of_lt hw)]⟩
          have hht_bd : ∀ r ∈ Finset.range J, ∀ β_i : Fin r → Fin (m + 2),
              ‖iteratedFDeriv ℝ l (fun w => h_term_s I.1 r β_i w ((I.2 : ℝ) + s')) v‖ ≤ (C_h1 + C_hr) * α_θ I := by
            intro r hr β_i
            rw [((hht_ev r β_i).iteratedFDeriv ℝ l).eq_of_nhds]
            rcases Nat.eq_zero_or_pos r with rfl | hrpos
            · have heq : (fun w => h_term_u I.1 0 β_i w ((I.2 : ℝ) + s')) =
                  fun w => hC_θ I.1 w ((I.2 : ℝ) + s') := funext fun w => by
                dsimp only [h_term_u, hTermUA, hC_θ]; refine Finset.sum_congr rfl fun P _ => by simp
              rw [heq]
              have h1 := hstep1_hC Z D hZ hZD hD U θ hUθ I.1 (T.filter (fun P => cubeIdxA Z P = I.1)) a b_prev
                (fun P hP => (Finset.mem_filter.mp hP).2) (fun P hP => ha P (Finset.mem_filter.mp hP).1)
                (fun P hP => hb_cd P (Finset.mem_filter.mp hP).1) (fun P hP => hb_norm P (Finset.mem_filter.mp hP).1)
                (fun P hP => hb_der P (Finset.mem_filter.mp hP).1) I.2 l hl v ((I.2 : ℝ) + s')
                (by linarith) (by simpa using hs2)
              exact h1.trans (mul_le_mul_of_nonneg_right (by linarith) hαI_nn)
            · have h1 := hstep1_hCr Z D hZ hZD hD U θ hθ_sph hUθ I.1 (T.filter (fun P => cubeIdxA Z P = I.1)) a b_prev
                (fun P hP => (Finset.mem_filter.mp hP).2) (fun P hP => ha P (Finset.mem_filter.mp hP).1)
                (fun P hP => hb_cd P (Finset.mem_filter.mp hP).1) (fun P hP => hb_norm P (Finset.mem_filter.mp hP).1)
                (fun P hP => hb_der P (Finset.mem_filter.mp hP).1) r hrpos (Finset.mem_range.mp hr) β_i
                I.2 l hl v ((I.2 : ℝ) + s') (by linarith) (by simpa using hs2)
              have hle_α : (Z / D) * ∑ P ∈ T.filter (fun P => cubeIdxA Z P = I.1),
                  (1 + |(I.2 : ℝ) - piProj θ (P - cubeAnchorA Z I.1)|) ^ (-12 : ℝ) ≤ α_θ I := by
                dsimp only [α_θ]
                have hnn : 0 ≤ ∫ v in {w : Space m | ‖w‖ < 3}, ∫ t : ℝ, (1 + |(I.2 : ℝ) - t|) ^ (-12 : ℝ) * ‖hC_θ I.1 v t‖ :=
                  setIntegral_nonneg (isOpen_lt continuous_norm continuous_const).measurableSet fun _ _ =>
                    integral_nonneg fun _ => mul_nonneg (by positivity) (norm_nonneg _)
                linarith
              exact h1.trans ((mul_le_mul_of_nonneg_left hle_α (by linarith)).trans
                (mul_le_mul_of_nonneg_right (by linarith) hαI_nn))
          -- Linearity of `iteratedFDeriv` uses top-level `iteratedFDeriv_finsetSumA`.
          have hht_cd : ∀ r β_i, ContDiff ℝ (∞ : WithTop ℕ∞) (fun w => h_term_s I.1 r β_i w ((I.2 : ℝ) + s')) := fun r β_i => by
            dsimp only [h_term_s, hTermSA]
            refine ContDiff.sum fun P hP => ?_
            have hPT := (Finset.mem_filter.mp hP).1
            have hpi_cd : ContDiff ℝ (∞ : WithTop ℕ∞) (fun w : Space m => piProj (capOmegaSmoothA D U w) (P - cubeAnchorA Z I.1)) :=
              contDiff_const.add (contDiff_const.inner ℝ (hcap_smooth_cd D U))
            have hΔ_cd : ContDiff ℝ (∞ : WithTop ℕ∞) (fun w : Space m => ΔP_s I.1 P w) :=
              contDiff_const.sub (contDiff_const.prodMk hpi_cd)
            have hpc_cd : ∀ q : Fin r, ContDiff ℝ (∞ : WithTop ℕ∞) (fun w : Space m => paramCoordA (m + 1) (β_i q) (ΔP_s I.1 P w)) := fun q =>
                paramCoordA_contDiff (β_i q) hΔ_cd
            exact ((contDiff_const.mul ((hb_cd P hPT).comp (hcap_smooth_cd D U))).mul
              (Complex.ofRealLI.contDiff.comp (contDiff_finsetProdA Finset.univ _ fun q _ => hpc_cd q))).mul
              (φ_prev.smooth'.comp (contDiff_const.sub hpi_cd))
          have hinner_cd : ContDiff ℝ (∞ : WithTop ℕ∞) (fun w => ∑ r ∈ Finset.range J, (((r.factorial : ℝ)⁻¹ : ℝ) : ℂ) *
              ∑ β_i : Fin r → Fin (m + 2), v_coeff I.1 r β_i ((I.2 : ℝ) + s') * h_term_s I.1 r β_i w ((I.2 : ℝ) + s')) :=
            ContDiff.sum fun r _ => contDiff_const.mul (ContDiff.sum fun β_i _ => contDiff_const.mul (hht_cd r β_i))
          dsimp only [f_g]
          rw [show (fun w => ((ζ s' : ℝ) : ℂ) * _) = fun w => ((ζ s' : ℝ) : ℂ) • _ from rfl,
            iteratedFDeriv_const_smul_apply' (hinner_cd.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)),
            norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hζ_01 s').1]
          refine (mul_le_mul_of_nonneg_right (hζ_01 s').2 (norm_nonneg _)).trans ?_
          have hterm_cd : ∀ r ∈ Finset.range J, ContDiff ℝ (∞ : WithTop ℕ∞) (fun w : Space m => (((r.factorial : ℝ)⁻¹ : ℝ) : ℂ) * ∑ β_i : Fin r → Fin (m + 2), v_coeff I.1 r β_i ((I.2 : ℝ) + s') * h_term_s I.1 r β_i w ((I.2 : ℝ) + s')) :=
            fun r _ => contDiff_const.mul (ContDiff.sum fun β_i _ => contDiff_const.mul (hht_cd r β_i))
          have hfd1 := iteratedFDeriv_finsetSumA l v (Finset.range J) (fun (r : ℕ) (w : Space m) => (((r.factorial : ℝ)⁻¹ : ℝ) : ℂ) * ∑ β_i : Fin r → Fin (m + 2), v_coeff I.1 r β_i ((I.2 : ℝ) + s') * h_term_s I.1 r β_i w ((I.2 : ℝ) + s')) hterm_cd
          rw [one_mul, hfd1]
          refine (norm_sum_le _ _).trans ?_
          have hper_r : ∀ r ∈ Finset.range J,
              ‖iteratedFDeriv ℝ l (fun w => (((r.factorial : ℝ)⁻¹ : ℝ) : ℂ) * ∑ β_i : Fin r → Fin (m + 2),
                v_coeff I.1 r β_i ((I.2 : ℝ) + s') * h_term_s I.1 r β_i w ((I.2 : ℝ) + s')) v‖ ≤
              ((m + 2 : ℝ) ^ r * (2 + M_β r) * (6 * ((m + 1 : ℕ) : ℝ)) ^ r) * ((C_h1 + C_hr) * α_θ I) := by
            intro r hr
            rw [show (fun w => (((r.factorial : ℝ)⁻¹ : ℝ) : ℂ) * _) = fun w => (((r.factorial : ℝ)⁻¹ : ℝ) : ℂ) • _ from rfl,
              iteratedFDeriv_const_smul_apply' ((ContDiff.sum fun β_i _ => contDiff_const.mul (hht_cd r β_i)).contDiffAt.of_le
                (WithTop.coe_le_coe.mpr le_top)),
              norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
            have hinv1 : ((r.factorial : ℝ)⁻¹) ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast Nat.factorial_pos r)
            refine (mul_le_mul_of_nonneg_right hinv1 (norm_nonneg _)).trans ?_
            have hterm_cd2 : ∀ β_i ∈ (Finset.univ : Finset (Fin r → Fin (m + 2))), ContDiff ℝ (∞ : WithTop ℕ∞) (fun w : Space m => v_coeff I.1 r β_i ((I.2 : ℝ) + s') * h_term_s I.1 r β_i w ((I.2 : ℝ) + s')) :=
              fun β_i _ => contDiff_const.mul (hht_cd r β_i)
            have hfd2 := iteratedFDeriv_finsetSumA l v Finset.univ (fun (β_i : Fin r → Fin (m + 2)) (w : Space m) => v_coeff I.1 r β_i ((I.2 : ℝ) + s') * h_term_s I.1 r β_i w ((I.2 : ℝ) + s')) hterm_cd2
            rw [one_mul, hfd2]
            refine (norm_sum_le _ _).trans ?_
            have hper_β : ∀ β_i : Fin r → Fin (m + 2),
                ‖iteratedFDeriv ℝ l (fun w => v_coeff I.1 r β_i ((I.2 : ℝ) + s') * h_term_s I.1 r β_i w ((I.2 : ℝ) + s')) v‖ ≤
                (2 + M_β r) * ((C_h1 + C_hr) * α_θ I) := fun β_i => by
              rw [show (fun w => v_coeff I.1 r β_i ((I.2 : ℝ) + s') * h_term_s I.1 r β_i w ((I.2 : ℝ) + s')) =
                  fun w => v_coeff I.1 r β_i ((I.2 : ℝ) + s') • h_term_s I.1 r β_i w ((I.2 : ℝ) + s') from rfl,
                iteratedFDeriv_const_smul_apply' ((hht_cd r β_i).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)), norm_smul]
              exact mul_le_mul (hv_bd I.1 r β_i _) (hht_bd r hr β_i) (norm_nonneg _) (by linarith [hMβ1 r])
            refine (Finset.sum_le_sum fun β_i _ => hper_β β_i).trans ?_
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]
            push_cast
            have h6 : (1 : ℝ) ≤ (6 * ((m + 1 : ℕ) : ℝ)) ^ r := one_le_pow₀ (by
              have : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
              linarith)
            have hnn : 0 ≤ (m + 2 : ℝ) ^ r * (2 + M_β r) * ((C_h1 + C_hr) * α_θ I) :=
              mul_nonneg (mul_nonneg (by positivity) (by linarith [hMβ1 r])) (mul_nonneg (by linarith) hαI_nn)
            calc (m + 2 : ℝ) ^ r * ((2 + M_β r) * ((C_h1 + C_hr) * α_θ I))
                = (m + 2 : ℝ) ^ r * (2 + M_β r) * ((C_h1 + C_hr) * α_θ I) * 1 := by ring
              _ ≤ (m + 2 : ℝ) ^ r * (2 + M_β r) * ((C_h1 + C_hr) * α_θ I) * (6 * ((m + 1 : ℕ) : ℝ)) ^ r :=
                  mul_le_mul_of_nonneg_left h6 hnn
              _ = _ := by push_cast; ring
          refine (Finset.sum_le_sum hper_r).trans ?_
          rw [← Finset.sum_mul]
          have hle_S : ∑ r ∈ Finset.range J, ((m + 2 : ℝ) ^ r * (2 + M_β r) * (6 * ((m + 1 : ℕ) : ℝ)) ^ r) ≤ S_tay := by
            dsimp only [S_tay]; linarith
          calc _ ≤ S_tay * ((C_h1 + C_hr) * α_θ I) :=
              mul_le_mul_of_nonneg_right hle_S (mul_nonneg (by linarith) hαI_nn)
            _ = S_tay * (C_h1 + C_hr) * α_θ I := by ring
        rw [hft_eq]
        refine (norm_iteratedFDeriv_mul_le hfψ_cd hfg_cd v (WithTop.coe_le_coe.mpr (le_top : ((k : ℕ) : ℕ∞) ≤ ⊤))).trans ?_
        have hsum_ch : ∑ q ∈ Finset.range (k + 1), (k.choose q : ℝ) ≤ (2 : ℝ) ^ (m + 1) := by
          have h1 : (∑ q ∈ Finset.range (k + 1), k.choose q : ℕ) = 2 ^ k := Nat.sum_range_choose k
          have h2 : ∑ q ∈ Finset.range (k + 1), (k.choose q : ℝ) = (2 : ℝ) ^ k := by exact_mod_cast h1
          rw [h2]; exact pow_le_pow_right₀ (by norm_num) hk
        calc ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i f_ψ v‖ * ‖iteratedFDeriv ℝ (k - i) f_g v‖
            ≤ ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * (K_ψ * (S_tay * (C_h1 + C_hr) * α_θ I)) := by
              refine Finset.sum_le_sum fun q hq => ?_
              have hqk : q ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
              rw [mul_assoc]
              exact mul_le_mul_of_nonneg_left
                (mul_le_mul (hfψ_bd q (by omega)) (hfg_bd (k - q) (by omega)) (norm_nonneg _) (by linarith))
                (Nat.cast_nonneg _)
          _ = (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ)) * (K_ψ * (S_tay * (C_h1 + C_hr) * α_θ I)) := by
              rw [← Finset.sum_mul]
          _ ≤ (2 : ℝ) ^ (m + 1) * (K_ψ * (S_tay * (C_h1 + C_hr) * α_θ I)) :=
              mul_le_mul_of_nonneg_right hsum_ch (mul_nonneg (by linarith) (mul_nonneg (mul_nonneg (by linarith) (by linarith)) hαI_nn))
          _ = C_f * α_θ I := by dsimp only [C_f]; ring
  exact hstep3_nd D A H₀ T_rad C_f hD hA (by linarith) hH0T (by linarith) U θ hθ_sph hUθ all S_nd_Q P_idx (α_θ)
    ftilde hS_nd_sub hα_nn hdist_T hnd_hyp hft_cd hft_supp hft_der


set_option maxHeartbeats 600000 in
private lemma step3_meas_hd {m : ℕ}
    (φ_base φ_prev : SchwartzMap ℝ ℂ) (ζ : ℝ → ℝ)
    (hζ_cd : ContDiff ℝ (∞ : WithTop ℕ∞) ζ)
    (hmultilin : ∀ (r : ℕ) (L : ContinuousMultilinearMap ℝ (fun _ : Fin r => Param (m + 1)) ℂ) (Δ : Param (m + 1)),
      L (fun _ => Δ) = ∑ β : Fin r → Fin (m + 2), (((∏ q : Fin r, paramCoordA (m + 1) (β q) Δ : ℝ) : ℂ)) *
        L (fun q => paramBasisA (m + 1) (β q)))
    (J N₀ : ℕ) (D Z : ℝ)
    (U : Space (m + 1) ≃ₗᵢ[ℝ] Space (m + 1)) (θ : Space (m + 1))
    (ψ_θ : Space (m + 1) → ℝ) (hψ_cd : ContDiff ℝ (∞ : WithTop ℕ∞) ψ_θ)
    (Γ_θ : Param (m + 1) → ℂ)
    (T : Finset (Param (m + 1))) (S_Q : Finset ((Fin (m + 1) → ℤ) × ℤ))
    (S_dense_Q S_nd_Q : Finset (((Fin (m + 1) → ℤ) × ℤ) × ℤ))
    (a : Param (m + 1) → ℂ) (b_prev : Param (m + 1) → Space (m + 1) → ℂ)
    (hb_cd : ∀ P ∈ T, ContDiff ℝ (∞ : WithTop ℕ∞) (b_prev P))
    (hcap_smooth_cd : ∀ (D : ℝ) (U : Space (m + 1) ≃ₗᵢ[ℝ] Space (m + 1)), ContDiff ℝ (∞ : WithTop ℕ∞) (capOmegaSmoothA D U))
    (hv_cont : ∀ ν r β_i, Continuous (vCoeffA D Z θ Γ_θ ν r β_i))
    (hχ_far_cont : Continuous (chiFarA ζ N₀)) :
    Measurable (fun p : Space m × ℝ => pieceP1A φ_base J D Z U θ ψ_θ Γ_θ T S_Q a b_prev p.1 p.2) ∧
    Measurable (fun p : Space m × ℝ => pieceP2A φ_base φ_prev ζ J N₀ D Z U θ ψ_θ Γ_θ T S_Q a b_prev p.1 p.2) ∧
    Measurable (fun p : Space m × ℝ => pieceP3A φ_base φ_prev ζ J D Z U θ ψ_θ Γ_θ T S_dense_Q a b_prev p.1 p.2) ∧
    Measurable (fun p : Space m × ℝ => pieceP4A φ_base φ_prev ζ J D Z U θ ψ_θ Γ_θ T S_nd_Q a b_prev p.1 p.2) := by
  have hcap_cont : Continuous (capOmegaUA D U) := by
    have hcons_cont : Continuous (consSpaceA m) :=
      (EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm.continuous.comp
        (continuous_pi fun i => Fin.cases continuous_fst
          (fun j => (continuous_apply j).comp ((EuclideanSpace.equiv (Fin m) ℝ).continuous.comp continuous_snd)) i)
    exact U.continuous.comp (hcons_cont.comp ((Real.continuous_sqrt.comp
      (continuous_const.sub ((continuous_norm.pow 2).div_const _))).prodMk (continuous_const_smul (1 / D))))
  have hht_c : ∀ ν r β_i (s : Space m × ℝ → ℝ), Continuous s →
      Continuous (fun q : Space m × ℝ => hTermUA φ_prev D Z U θ T a b_prev ν r β_i q.1 (s q)) := by
    intro ν r β_i s hs
    dsimp only [hTermUA]
    refine continuous_finsetSumA _ _ fun P hP => ?_
    have hPT := (Finset.mem_filter.mp hP).1
    have hΔc : Continuous (fun v : Space m => deltaPUA D Z U θ ν P v) :=
      continuous_const.sub (continuous_const.prodMk (continuous_const.add (continuous_const.inner hcap_cont)))
    have hpc : Continuous (fun v : Space m => ∏ j : Fin r, paramCoordA (m + 1) (β_i j) (deltaPUA D Z U θ ν P v)) :=
      continuous_finsetProdA Finset.univ _ fun j _ => paramCoordA_continuous (β_i j) hΔc
    exact ((continuous_const.mul ((hb_cd P hPT).continuous.comp (hcap_cont.comp continuous_fst))).mul
      (Complex.continuous_ofReal.comp (hpc.comp continuous_fst))).mul
      (φ_prev.continuous.comp (hs.sub (continuous_const.add (continuous_const.inner (hcap_cont.comp continuous_fst)))))
  have hP1_cont : Continuous (fun p : Space m × ℝ => pieceP1A φ_base J D Z U θ ψ_θ Γ_θ T S_Q a b_prev p.1 p.2) := by
    dsimp only [pieceP1A]
    have hR_cont : ∀ ν P, Continuous (fun v : Space m => remJA D Z U θ Γ_θ J ν P v) := fun ν P => by
      dsimp only [remJA]
      refine continuous_const.sub (continuous_finsetSumA _ _ fun r _ => continuous_const.mul ?_)
      have heq : (fun v : Space m => (iteratedFDeriv ℝ r (bThetaA Γ_θ)
          ((chartLA D θ (cubeAnchorA Z ν)).1,
            (chartLA D θ (cubeAnchorA Z ν)).2 + piProj (capOmegaUA D U v) (P - cubeAnchorA Z ν)))
          (fun _ => deltaPUA D Z U θ ν P v)) =
        fun v => ∑ β_i : Fin r → Fin (m + 2),
          (((∏ q : Fin r, paramCoordA (m + 1) (β_i q) (deltaPUA D Z U θ ν P v) : ℝ) : ℂ)) *
            vCoeffA D Z θ Γ_θ ν r β_i (piProj (capOmegaUA D U v) (P - cubeAnchorA Z ν)) :=
        funext fun v => hmultilin r _ _
      rw [heq]
      have hΔc : Continuous (fun v : Space m => deltaPUA D Z U θ ν P v) :=
        continuous_const.sub (continuous_const.prodMk (continuous_const.add (continuous_const.inner hcap_cont)))
      have hpic : Continuous (fun v : Space m => piProj (capOmegaUA D U v) (P - cubeAnchorA Z ν)) :=
        continuous_const.add (continuous_const.inner hcap_cont)
      exact continuous_finsetSumA Finset.univ _ fun β_i _ =>
        (Complex.continuous_ofReal.comp (continuous_finsetProdA Finset.univ _ fun q _ =>
          paramCoordA_continuous (β_i q) hΔc)).mul ((hv_cont ν r β_i).comp hpic)
    refine (Complex.continuous_ofReal.comp (hψ_cd.continuous.comp (hcap_cont.comp continuous_fst))).mul ?_
    refine continuous_finsetSumA S_Q _ fun ν _ => ?_
    refine continuous_finsetSumA _ _ fun P hP => ?_
    have hPT := (Finset.mem_filter.mp hP).1
    exact ((continuous_const.mul ((hb_cd P hPT).continuous.comp (hcap_cont.comp continuous_fst))).mul
      ((hR_cont ν P).comp continuous_fst)).mul
      (φ_base.continuous.comp (continuous_snd.sub (continuous_const.add (continuous_const.inner (hcap_cont.comp continuous_fst)))))
  have hP2_meas : Measurable (fun p : Space m × ℝ => pieceP2A φ_base φ_prev ζ J N₀ D Z U θ ψ_θ Γ_θ T S_Q a b_prev p.1 p.2) := by
    dsimp only [pieceP2A]
    refine measurable_conv_prodA φ_base (fun q => pieceG2A φ_prev ζ J N₀ D Z U θ ψ_θ Γ_θ T S_Q a b_prev q.1 q.2) ?_
    dsimp only [pieceG2A]
    refine (Complex.continuous_ofReal.comp (hψ_cd.continuous.comp (hcap_cont.comp continuous_fst))).mul ?_
    refine continuous_finsetSumA S_Q _ fun ν _ => ?_
    have hsh_c : Continuous (fun q : Space m × ℝ => q.2 - piProj (capOmegaUA D U q.1) (cubeAnchorA Z ν)) :=
      continuous_snd.sub (continuous_const.add (continuous_const.inner (hcap_cont.comp continuous_fst)))
    refine continuous_finsetSumA (Finset.range J) _ fun r _ => ?_
    refine continuous_const.mul ?_
    refine continuous_finsetSumA Finset.univ _ fun β_i _ => ?_
    have h1 : Continuous (fun q : Space m × ℝ => ((chiFarA ζ N₀ (q.2 - piProj (capOmegaUA D U q.1) (cubeAnchorA Z ν)) : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp (hχ_far_cont.comp hsh_c)
    have h2 : Continuous (fun q : Space m × ℝ => vCoeffA D Z θ Γ_θ ν r β_i (q.2 - piProj (capOmegaUA D U q.1) (cubeAnchorA Z ν))) :=
      (hv_cont ν r β_i).comp hsh_c
    have h3 : Continuous (fun q : Space m × ℝ => hTermUA φ_prev D Z U θ T a b_prev ν r β_i q.1 (q.2 - piProj (capOmegaUA D U q.1) (cubeAnchorA Z ν))) :=
      hht_c ν r β_i _ hsh_c
    exact (h1.mul h2).mul h3
  have hP3_meas : Measurable (fun p : Space m × ℝ => pieceP3A φ_base φ_prev ζ J D Z U θ ψ_θ Γ_θ T S_dense_Q a b_prev p.1 p.2) := by
    dsimp only [pieceP3A]
    refine measurable_conv_prodA φ_base (fun q => pieceG3A φ_prev ζ J D Z U θ ψ_θ Γ_θ T S_dense_Q a b_prev q.1 q.2) ?_
    dsimp only [pieceG3A]
    refine (Complex.continuous_ofReal.comp (hψ_cd.continuous.comp (hcap_cont.comp continuous_fst))).mul ?_
    refine continuous_finsetSumA S_dense_Q _ fun I _ => ?_
    have hsh_c : Continuous (fun q : Space m × ℝ => q.2 - piProj (capOmegaUA D U q.1) (cubeAnchorA Z I.1)) :=
      continuous_snd.sub (continuous_const.add (continuous_const.inner (hcap_cont.comp continuous_fst)))
    refine continuous_finsetSumA (Finset.range J) _ fun r _ => ?_
    refine continuous_const.mul ?_
    refine continuous_finsetSumA Finset.univ _ fun β_i _ => ?_
    have h1 : Continuous (fun q : Space m × ℝ => ((ζ (q.2 - piProj (capOmegaUA D U q.1) (cubeAnchorA Z I.1) - (I.2 : ℝ)) : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp (hζ_cd.continuous.comp (hsh_c.sub continuous_const))
    have h2 : Continuous (fun q : Space m × ℝ => vCoeffA D Z θ Γ_θ I.1 r β_i (q.2 - piProj (capOmegaUA D U q.1) (cubeAnchorA Z I.1))) :=
      (hv_cont I.1 r β_i).comp hsh_c
    have h3 : Continuous (fun q : Space m × ℝ => hTermUA φ_prev D Z U θ T a b_prev I.1 r β_i q.1 (q.2 - piProj (capOmegaUA D U q.1) (cubeAnchorA Z I.1))) :=
      hht_c I.1 r β_i _ hsh_c
    exact (h1.mul h2).mul h3
  have hP4_meas : Measurable (fun p : Space m × ℝ => pieceP4A φ_base φ_prev ζ J D Z U θ ψ_θ Γ_θ T S_nd_Q a b_prev p.1 p.2) := by
    dsimp only [pieceP4A]
    have hterm_m : ∀ I ∈ S_nd_Q, Measurable (fun p : Space m × ℝ =>
        ∫ s' : ℝ, φ_base (p.2 - piProj (capOmegaUA D U p.1) (cubeAnchorA Z I.1 + ((0 : Space (m + 1)), (I.2 : ℝ))) - s') *
          ftildeA φ_prev ζ J D Z U θ ψ_θ Γ_θ T a b_prev I p.1 s') := fun I _ => by
      refine measurable_conv_shift_prodA φ_base
        (fun v => piProj (capOmegaUA D U v) (cubeAnchorA Z I.1 + ((0 : Space (m + 1)), (I.2 : ℝ))))
        (continuous_const.add (continuous_const.inner hcap_cont))
        (fun p => ftildeA φ_prev ζ J D Z U θ ψ_θ Γ_θ T a b_prev I p.1 p.2) ?_
      dsimp only [ftildeA]
      refine ((Complex.continuous_ofReal.comp (hψ_cd.continuous.comp ((hcap_smooth_cd D U).continuous.comp continuous_fst))).mul
        (Complex.continuous_ofReal.comp (hζ_cd.continuous.comp continuous_snd))).mul ?_
      refine continuous_finsetSumA (Finset.range J) _ fun r _ => ?_
      refine continuous_const.mul ?_
      refine continuous_finsetSumA Finset.univ _ fun β_i _ => ?_
      have hh_c : Continuous (fun p : Space m × ℝ => hTermSA φ_prev D Z U θ T a b_prev I.1 r β_i p.1 ((I.2 : ℝ) + p.2)) := by
        dsimp only [hTermSA]
        refine continuous_finsetSumA _ _ fun P hP => ?_
        have hPT := (Finset.mem_filter.mp hP).1
        have hpi_c : Continuous (fun p : Space m × ℝ => piProj (capOmegaSmoothA D U p.1) (P - cubeAnchorA Z I.1)) :=
          continuous_const.add (continuous_const.inner ((hcap_smooth_cd D U).continuous.comp continuous_fst))
        have hΔ_c : Continuous (fun p : Space m × ℝ => deltaPSA D Z U θ I.1 P p.1) :=
          continuous_const.sub (continuous_const.prodMk hpi_c)
        have hpc_c : Continuous (fun p : Space m × ℝ => ∏ q : Fin r, paramCoordA (m + 1) (β_i q) (deltaPSA D Z U θ I.1 P p.1)) :=
          continuous_finsetProdA Finset.univ _ fun q _ => paramCoordA_continuous (β_i q) hΔ_c
        exact ((continuous_const.mul ((hb_cd P hPT).continuous.comp ((hcap_smooth_cd D U).continuous.comp continuous_fst))).mul
          (Complex.continuous_ofReal.comp hpc_c)).mul
          (φ_prev.continuous.comp ((continuous_const.add continuous_snd).sub hpi_c))
      exact ((hv_cont I.1 r β_i).comp (continuous_const.add continuous_snd)).mul hh_c
    exact measurable_finsetSumA S_nd_Q _ hterm_m
  exact ⟨hP1_cont.measurable, hP2_meas, hP3_meas, hP4_meas⟩

set_option maxHeartbeats 1600000 in
/-- **Complete Single-Step Step 3 `L^2` Bound (Proposition 3.3, Step 3)**:
Combines all 4 pieces (Term 1 Taylor remainder, Term 2 `|n| > N₀` far time tail,
Term 3 dense `(ν, n)` tail, Term 4 non-dense oscillatory `TT*` bound) and sums
over all caps `θ ∈ Θ` and all `X`-cubes `ν_Q ∈ T.image (cubeIdxA X)`! -/
private lemma step3_single_step_l2_hd {m : ℕ} (hm : 3 ≤ m)
    -- Fixed profiles, partition of unity, Schwartz kernel, order `J`, derivative constant tables:
    (φ_base φ_prev : SchwartzMap ℝ ℂ) (ζ : ℝ → ℝ)
    (hζ_cd : ContDiff ℝ (∞ : WithTop ℕ∞) ζ)
    (hζ_01 : ∀ x, 0 ≤ ζ x ∧ ζ x ≤ 1)
    (hζ_supp : ∀ x, ζ x ≠ 0 → |x| ≤ 2)
    (hζ_sum1 : ∀ (x : ℝ) (S : Finset ℤ), (∀ n ∈ Finset.Icc (⌊x⌋ - 2) (⌊x⌋ + 2), n ∈ S) →
      ∑ n ∈ S, ζ (x - (n : ℝ)) = 1)
    (β : SchwartzMap (Param (m + 1)) ℂ) (hβ_re : ∀ W, 0 ≤ (β W).re)
    (δ : ℝ) (hδ : 0 < δ)
    (hrepro_1 : ∀ (x w : ℝ), ∫ s : ℝ, φ_base (x - s) * φ_prev (s - w) = φ_base (x - w))
    (hrepro_band : ∀ (v_b : SchwartzMap ℝ ℂ),
      (∀ η : ℝ, fourier1_a (fun s => v_b s) η ≠ 0 → |η| ≤ δ) →
      ∀ (x w : ℝ), ∫ s : ℝ, φ_base (x - s) * (v_b s * φ_prev (s - w)) = v_b w * φ_base (x - w))
    (hslice_supp : ∀ (Γ : SchwartzMap (Param (m + 1)) ℂ),
      (∀ ξ : Space (m + 1), ∀ τ : ℝ, (∫ P : Param (m + 1), Γ P * ePhase (-(inner ℝ P.1 ξ + P.2 * τ))) ≠ 0 →
        ‖ξ‖ ≤ δ ∧ |τ| ≤ δ) →
      ∀ (W₀ : Param (m + 1)) (r : ℕ) (u : Fin r → Param (m + 1)),
        ∃ v_Γ : SchwartzMap ℝ ℂ,
          (∀ x : ℝ, v_Γ x = (iteratedFDeriv ℝ r (fun P => Γ P) (W₀.1, W₀.2 + x)) u) ∧
          (∀ η : ℝ, fourier1_a (fun x => v_Γ x) η ≠ 0 → |η| ≤ δ))
    (htaylor : ∀ (J : ℕ), 1 ≤ J → ∀ (b : Param (m + 1) → ℂ), ContDiff ℝ (∞ : WithTop ℕ∞) b →
      ∀ (W₀ Δ : Param (m + 1)) (M : ℝ), 0 ≤ M → (∀ W, ‖iteratedFDeriv ℝ J b W‖ ≤ M) →
        ‖b (W₀ + Δ) - ∑ r ∈ Finset.range J, (((r.factorial : ℝ)⁻¹ : ℝ) : ℂ) *
          (iteratedFDeriv ℝ r b W₀ (fun _ => Δ))‖ ≤ ((J.factorial : ℝ)⁻¹) * M * ‖Δ‖ ^ J)
    (hmultilin : ∀ (r : ℕ) (L : ContinuousMultilinearMap ℝ (fun _ : Fin r => Param (m + 1)) ℂ) (Δ : Param (m + 1)),
      L (fun _ => Δ) = ∑ β : Fin r → Fin (m + 2),
        (((∏ q : Fin r, paramCoordA (m + 1) (β q) Δ : ℝ) : ℂ)) * L (fun q => paramBasisA (m + 1) (β q)))
    (hyoung : ∀ (g : ℝ → ℂ), Integrable g volume →
      ∫⁻ t : ℝ, ENNReal.ofReal (‖∫ s : ℝ, φ_base (t - s) * g s‖ ^ 2) ≤
        ENNReal.ofReal ((∫ r : ℝ, ‖φ_base r‖ ^ 2) * (∫ s : ℝ, ‖g s‖) ^ 2))
    (hcard_cube : ∀ (X : ℝ), 1 ≤ X → ∀ (Q_T : Finset (Param (m + 1))) (ν : (Fin (m + 1) → ℤ) × ℤ),
      IsParamSeparated 1 Q_T → (∀ P ∈ Q_T, cubeIdxA X P = ν) →
      (Q_T.card : ℝ) ≤ (4 * ((m + 2 : ℕ) : ℝ) * X) ^ (m + 2))
    (J : ℕ) (hJ : 1 ≤ J)
    (C_Φ C_cap C_b : ℕ → ℝ) (hCΦ1 : ∀ k, 1 ≤ C_Φ k) (hCcap1 : ∀ k, 1 ≤ C_cap k) (hCb1 : ∀ k, 1 ≤ C_b k)
    (C_h1 C_hr C_nd : ℝ) (hCh1 : 1 ≤ C_h1) (hChr : 1 ≤ C_hr) (hCnd : 1 ≤ C_nd)
    (hcap_smooth_cd : ∀ (D : ℝ) (U : Space (m + 1) ≃ₗᵢ[ℝ] Space (m + 1)), ContDiff ℝ (∞ : WithTop ℕ∞) (capOmegaSmoothA D U))
    (hcap_smooth_dist : ∀ (D : ℝ), 0 < D → ∀ (U : Space (m + 1) ≃ₗᵢ[ℝ] Space (m + 1)) (θ : Space (m + 1)),
      U (EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ)) = θ → ∀ v : Space m,
        ‖v‖ / D ≤ ‖capOmegaSmoothA D U v - θ‖)
    (hpsi_der : ∀ (D : ℝ), 100 ≤ D → ∀ (U : Space (m + 1) ≃ₗᵢ[ℝ] Space (m + 1)) (ψ_θ : Space (m + 1) → ℝ),
      ContDiff ℝ (∞ : WithTop ℕ∞) ψ_θ →
      (∀ j ≤ m + 1, ∀ u, ‖iteratedFDeriv ℝ j ψ_θ u‖ ≤ C_cap j * D ^ j) →
      ∀ k ≤ m + 1, ∀ v : Space m, ‖v‖ ≤ 3 →
        ‖iteratedFDeriv ℝ k (fun w => ψ_θ (capOmegaSmoothA D U w)) v‖ ≤
          (k.factorial : ℝ) * (∑ j ∈ Finset.range (m + 2), C_cap j) * (∑ j ∈ Finset.range (m + 2), C_Φ j) ^ k)
    (hstep1_hC : ∀ (Z D : ℝ), 1 ≤ Z → Z ≤ D → 100 ≤ D →
      ∀ (U : Space (m + 1) ≃ₗᵢ[ℝ] Space (m + 1)) (θ : Space (m + 1)),
        U (EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ)) = θ →
        ∀ (ν : (Fin (m + 1) → ℤ) × ℤ) (T_ν : Finset (Param (m + 1))) (a : Param (m + 1) → ℂ)
          (b_prev : Param (m + 1) → Space (m + 1) → ℂ),
          (∀ P ∈ T_ν, cubeIdxA Z P = ν) → (∀ P ∈ T_ν, ‖a P‖ ≤ 1) →
          (∀ P ∈ T_ν, ContDiff ℝ (∞ : WithTop ℕ∞) (b_prev P)) →
          (∀ P ∈ T_ν, ∀ u, ‖b_prev P u‖ ≤ 1) →
          (∀ P ∈ T_ν, ∀ j ≤ m + 1, ∀ u, ‖iteratedFDeriv ℝ j (b_prev P) u‖ ≤ C_b j * Z ^ j) →
          let P_ν := cubeAnchorA Z ν
          let hC : Space m → ℝ → ℂ := fun v t =>
            ∑ P ∈ T_ν, a P * b_prev P (capOmegaUA D U v) * φ_prev (t - piProj (capOmegaUA D U v) (P - P_ν))
          ∀ (n : ℤ),
            let α := (∫ v in {w : Space m | ‖w‖ < 3}, ∫ t : ℝ, (1 + |(n : ℝ) - t|) ^ (-12 : ℝ) * ‖hC v t‖) +
              (Z / D) * ∑ P ∈ T_ν, (1 + |(n : ℝ) - piProj θ (P - P_ν)|) ^ (-12 : ℝ)
            ∀ k ≤ m + 1, ∀ (v : Space m) (t : ℝ), ‖v‖ ≤ 5 / 2 → |t - (n : ℝ)| ≤ 2 →
              ‖iteratedFDeriv ℝ k (fun w => hC w t) v‖ ≤ C_h1 * α)
    (hstep1_hCr : ∀ (Z D : ℝ), 1 ≤ Z → Z ≤ D → 100 ≤ D →
      ∀ (U : Space (m + 1) ≃ₗᵢ[ℝ] Space (m + 1)) (θ : Space (m + 1)),
        θ ∈ unitSphere (m + 1) → U (EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ)) = θ →
        ∀ (ν : (Fin (m + 1) → ℤ) × ℤ) (T_ν : Finset (Param (m + 1))) (a : Param (m + 1) → ℂ)
          (b_prev : Param (m + 1) → Space (m + 1) → ℂ),
          (∀ P ∈ T_ν, cubeIdxA Z P = ν) → (∀ P ∈ T_ν, ‖a P‖ ≤ 1) →
          (∀ P ∈ T_ν, ContDiff ℝ (∞ : WithTop ℕ∞) (b_prev P)) →
          (∀ P ∈ T_ν, ∀ u, ‖b_prev P u‖ ≤ 1) →
          (∀ P ∈ T_ν, ∀ j ≤ m + 1, ∀ u, ‖iteratedFDeriv ℝ j (b_prev P) u‖ ≤ C_b j * Z ^ j) →
          let P_ν := cubeAnchorA Z ν
          let ΔP : Param (m + 1) → Space m → Param (m + 1) := fun P w =>
            chartLA D θ (P - P_ν) - ((0 : Space (m + 1)), piProj (capOmegaUA D U w) (P - P_ν))
          ∀ (r : ℕ), 1 ≤ r → r < J → ∀ (β_idx : Fin r → Fin (m + 2)),
            let hCr : Space m → ℝ → ℂ := fun v t =>
              ∑ P ∈ T_ν, a P * b_prev P (capOmegaUA D U v) *
                (((∏ i : Fin r, paramCoordA (m + 1) (β_idx i) (ΔP P v) : ℝ) : ℂ)) *
                φ_prev (t - piProj (capOmegaUA D U v) (P - P_ν))
            ∀ (n : ℤ) (k : ℕ), k ≤ m + 1 → ∀ (v : Space m) (t : ℝ), ‖v‖ ≤ 5 / 2 → |t - (n : ℝ)| ≤ 2 →
              ‖iteratedFDeriv ℝ k (fun w => hCr w t) v‖ ≤
                C_hr * ((Z / D) * ∑ P ∈ T_ν, (1 + |(n : ℝ) - piProj θ (P - P_ν)|) ^ (-12 : ℝ)))
    (hstep3_nd : ∀ (D A H₀ T_rad C_f : ℝ), 100 ≤ D → 0 < A → 1 ≤ H₀ → H₀ ≤ T_rad → 0 ≤ C_f →
      ∀ (U : Space (m + 1) ≃ₗᵢ[ℝ] Space (m + 1)) (θ : Space (m + 1)),
        θ ∈ unitSphere (m + 1) → U (EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ)) = θ →
        ∀ (all S_nd : Finset (((Fin (m + 1) → ℤ) × ℤ) × ℤ))
          (P_idx : (((Fin (m + 1) → ℤ) × ℤ) × ℤ) → Param (m + 1))
          (α : (((Fin (m + 1) → ℤ) × ℤ) × ℤ) → ℝ)
          (ftilde : (((Fin (m + 1) → ℤ) × ℤ) × ℤ) → Space m → ℝ → ℂ),
          S_nd ⊆ all → (∀ k ∈ all, 0 ≤ α k) →
          (∀ I ∈ S_nd, ∀ I' ∈ S_nd, euclidNormA (chartLA D θ (P_idx I') - chartLA D θ (P_idx I)) < T_rad) →
          (∀ I ∈ S_nd, ∀ H : ℝ, H₀ ≤ H → H ≤ T_rad →
            ∑ k ∈ all.filter (fun k => euclidNormA (chartLA D θ (P_idx k) - chartLA D θ (P_idx I)) < H), α k ≤ A * H) →
          (∀ I ∈ S_nd, ContDiff ℝ (∞ : WithTop ℕ∞) (fun p : Space m × ℝ => ftilde I p.1 p.2)) →
          (∀ I ∈ S_nd, ∀ v s', 2 < ‖v‖ ∨ 2 < |s'| → ftilde I v s' = 0) →
          (∀ I ∈ S_nd, ∀ k ≤ m + 1, ∀ v s', ‖iteratedFDeriv ℝ k (fun w => ftilde I w s') v‖ ≤ C_f * α I) →
          ∫⁻ v in {w : Space m | ‖w‖ < 3},
            ENNReal.ofReal (1 / Real.sqrt (1 - ‖v‖ ^ 2 / D ^ 2)) *
              ∫⁻ t : ℝ, ENNReal.ofReal (‖∑ I ∈ S_nd,
                ∫ s' : ℝ, φ_base (t - piProj (capOmegaUA D U v) (P_idx I) - s') * ftilde I v s'‖ ^ 2) ≤
            ENNReal.ofReal (C_nd * C_f ^ 2 * A * H₀ * ∑ I ∈ S_nd, α I))
    (hsame_X : ∀ (D Z X T_rad : ℝ), 10 ≤ D → 1 ≤ Z → 10 ≤ X →
      ∀ (q_XZ : ℕ), 1 ≤ q_XZ → X = (q_XZ : ℝ) * Z → T_rad = (100 * ((m + 2 : ℕ) : ℝ) * X) ^ 2 →
      ∀ (N₀ : ℕ), N₀ = Nat.ceil (100 * ((m + 2 : ℕ) : ℝ) * X) →
      ∀ (θ : Space (m + 1)), θ ∈ unitSphere (m + 1) →
      ∀ (ν_Q ν ν' : (Fin (m + 1) → ℤ) × ℤ) (P P' : Param (m + 1)),
        cubeIdxA X P = ν_Q → cubeIdxA Z P = ν → cubeIdxA X P' = ν_Q → cubeIdxA Z P' = ν' →
        ∀ (n n' : ℤ), (-(N₀ : ℤ) ≤ n ∧ n ≤ (N₀ : ℤ)) → (-(N₀ : ℤ) ≤ n' ∧ n' ≤ (N₀ : ℤ)) →
          euclidNormA (chartLA D θ (cubeAnchorA Z ν' + ((0 : Space (m + 1)), (n' : ℝ))) -
            chartLA D θ (cubeAnchorA Z ν + ((0 : Space (m + 1)), (n : ℝ)))) < T_rad)
    (h4piece : ∀ (D : ℝ), 100 ≤ D → ∀ (F_θ P1 P2 P3 P4 : Space m → ℝ → ℂ),
      (∀ v : Space m, ‖v‖ < 3 → ∀ t : ℝ, F_θ v t = P1 v t + P2 v t + P3 v t + P4 v t) →
      ∀ (B1 B2 B3 B4 : ℝ), 0 ≤ B1 → 0 ≤ B2 → 0 ≤ B3 → 0 ≤ B4 →
        (∫⁻ v in {w : Space m | ‖w‖ < 3}, ENNReal.ofReal (1 / Real.sqrt (1 - ‖v‖ ^ 2 / D ^ 2)) *
          ∫⁻ t : ℝ, ENNReal.ofReal (‖P1 v t‖ ^ 2) ≤ ENNReal.ofReal B1) →
        (∫⁻ v in {w : Space m | ‖w‖ < 3}, ENNReal.ofReal (1 / Real.sqrt (1 - ‖v‖ ^ 2 / D ^ 2)) *
          ∫⁻ t : ℝ, ENNReal.ofReal (‖P2 v t‖ ^ 2) ≤ ENNReal.ofReal B2) →
        (∫⁻ v in {w : Space m | ‖w‖ < 3}, ENNReal.ofReal (1 / Real.sqrt (1 - ‖v‖ ^ 2 / D ^ 2)) *
          ∫⁻ t : ℝ, ENNReal.ofReal (‖P3 v t‖ ^ 2) ≤ ENNReal.ofReal B3) →
        (∫⁻ v in {w : Space m | ‖w‖ < 3}, ENNReal.ofReal (1 / Real.sqrt (1 - ‖v‖ ^ 2 / D ^ 2)) *
          ∫⁻ t : ℝ, ENNReal.ofReal (‖P4 v t‖ ^ 2) ≤ ENNReal.ofReal B4) →
        Measurable (fun v => ENNReal.ofReal (1 / Real.sqrt (1 - ‖v‖ ^ 2 / D ^ 2)) * ∫⁻ t : ℝ, ENNReal.ofReal (‖P1 v t‖ ^ 2)) →
        Measurable (fun v => ENNReal.ofReal (1 / Real.sqrt (1 - ‖v‖ ^ 2 / D ^ 2)) * ∫⁻ t : ℝ, ENNReal.ofReal (‖P2 v t‖ ^ 2)) →
        Measurable (fun v => ENNReal.ofReal (1 / Real.sqrt (1 - ‖v‖ ^ 2 / D ^ 2)) * ∫⁻ t : ℝ, ENNReal.ofReal (‖P3 v t‖ ^ 2)) →
        Measurable (fun v => ENNReal.ofReal (1 / Real.sqrt (1 - ‖v‖ ^ 2 / D ^ 2)) * ∫⁻ t : ℝ, ENNReal.ofReal (‖P4 v t‖ ^ 2)) →
        (∀ v, Measurable (fun t => ENNReal.ofReal (‖P1 v t‖ ^ 2))) →
        (∀ v, Measurable (fun t => ENNReal.ofReal (‖P2 v t‖ ^ 2))) →
        (∀ v, Measurable (fun t => ENNReal.ofReal (‖P3 v t‖ ^ 2))) →
        (∀ v, Measurable (fun t => ENNReal.ofReal (‖P4 v t‖ ^ 2))) →
        ∫⁻ v in {w : Space m | ‖w‖ < 3}, ENNReal.ofReal (1 / Real.sqrt (1 - ‖v‖ ^ 2 / D ^ 2)) *
          ∫⁻ t : ℝ, ENNReal.ofReal (‖F_θ v t‖ ^ 2) ≤ ENNReal.ofReal (4 * (B1 + B2 + B3 + B4)))
    (hcap_red : ∀ (D : ℝ), 10 ≤ D → ∀ (Θ : Finset (Space (m + 1))) (ψ : Space (m + 1) → Space (m + 1) → ℝ),
      (∀ u : Space (m + 1), (Θ.filter (fun θ => ‖u - θ‖ ≤ 2 / D)).card ≤ 5 ^ (m + 1)) →
      (∀ θ ∈ Θ, Continuous (ψ θ)) →
      (∀ θ ∈ Θ, ∀ u, ψ θ u ≠ 0 → ‖u - θ‖ ≤ 2 / D) →
      (∀ u ∈ unitSphere (m + 1), ∑ θ ∈ Θ, ψ θ u = 1) →
      ∀ (U_of : Space (m + 1) → (Space (m + 1) ≃ₗᵢ[ℝ] Space (m + 1))),
      (∀ θ ∈ Θ, ∀ (f : Space (m + 1) → ℝ≥0∞), Measurable f →
        (∀ u : Space (m + 1), ‖u‖ = 1 → f u ≠ 0 → ‖u - θ‖ ≤ 2 / D) →
        (∫⁻ u : Metric.sphere (0 : Space (m + 1)) 1, f (u : Space (m + 1))
            ∂(volume : Measure (Space (m + 1))).toSphere) =
          ENNReal.ofReal (1 / D ^ m) *
            ∫⁻ v in {v : Space m | ‖v‖ < 3},
              f (capOmegaUA D (U_of θ) v) * ENNReal.ofReal (1 / Real.sqrt (1 - ‖v‖ ^ 2 / D ^ 2))) →
      ∀ (Q_T : Finset (Param (m + 1))) (a : Param (m + 1) → ℂ)
        (b_prev : Param (m + 1) → Space (m + 1) → ℂ) (Γ : Space (m + 1) → Param (m + 1) → ℂ),
        (∀ P ∈ Q_T, Continuous (b_prev P)) →
        let m_next : Param (m + 1) → Space (m + 1) → ℂ := fun P u =>
          ∑ θ ∈ Θ, ((ψ θ u : ℝ) : ℂ) * Γ θ (chartLA D θ P)
        let F_θ : Space (m + 1) → Space (m + 1) → ℝ → ℂ := fun θ u t =>
          ((ψ θ u : ℝ) : ℂ) * ∑ P ∈ Q_T, a P * b_prev P u * ((1 : ℂ) - Γ θ (chartLA D θ P)) * φ_base (t - piProj u P)
        ∫⁻ z, ENNReal.ofReal (‖flatSumA Q_T a (fun t => φ_base t) (fun P u => b_prev P u * (1 - m_next P u)) z‖ ^ 2)
            ∂((volume : Measure (Space (m + 1))).toSphere.prod volume) ≤
          ENNReal.ofReal ((5 : ℝ) ^ (m + 1) * D⁻¹ ^ m) * ∑ θ ∈ Θ,
            ∫⁻ v in {w : Space m | ‖w‖ < 3},
              ENNReal.ofReal (1 / Real.sqrt (1 - ‖v‖ ^ 2 / D ^ 2)) *
                ∫⁻ t : ℝ, ENNReal.ofReal (‖F_θ θ (capOmegaUA D (U_of θ) v) t‖ ^ 2)) :
    ∃ C_step3 : ℝ, 1 ≤ C_step3 ∧
      ∀ (D Z X T_rad H₀ A M_tot : ℝ) (q_XZ N₀ : ℕ),
        100 ≤ D → 1 ≤ Z → Z ≤ D → 10 ≤ X → 1 ≤ q_XZ → X = (q_XZ : ℝ) * Z →
        T_rad = (100 * ((m + 2 : ℕ) : ℝ) * X) ^ 2 → N₀ = Nat.ceil (100 * ((m + 2 : ℕ) : ℝ) * X) →
        100 ≤ H₀ → H₀ ≤ T_rad → 0 < A → 0 ≤ M_tot →
        (Z / D) ^ (2 * J) * (4 * ((m + 2 : ℕ) : ℝ) * X) ^ (m + 2) ≤ 1 →
        ((∫ W in {W : Param (m + 1) | H₀ ≤ ‖W‖}, (β W).re) +
          ∑ r ∈ Finset.Ico 1 J, ∫ W in {W : Param (m + 1) | H₀ ≤ ‖W‖},
            ‖iteratedFDeriv ℝ r (fun Q => β Q) W‖) ^ 2 * (4 * ((m + 2 : ℕ) : ℝ) * X) ^ (m + 2) ≤ 1 →
        ∀ (Θ : Finset (Space (m + 1))) (ψ : Space (m + 1) → Space (m + 1) → ℝ)
          (U_of : Space (m + 1) → (Space (m + 1) ≃ₗᵢ[ℝ] Space (m + 1))),
          (∀ θ ∈ Θ, θ ∈ unitSphere (m + 1)) →
          (∀ u : Space (m + 1), (Θ.filter (fun θ => ‖u - θ‖ ≤ 2 / D)).card ≤ 5 ^ (m + 1)) →
          (Θ.card : ℝ) ≤ 10 ^ (m + 1) * D ^ m →
          (∀ θ ∈ Θ, ContDiff ℝ (∞ : WithTop ℕ∞) (ψ θ)) →
          (∀ θ ∈ Θ, ∀ u, 0 ≤ ψ θ u ∧ ψ θ u ≤ 1) →
          (∀ θ ∈ Θ, ∀ u, ψ θ u ≠ 0 → ‖u - θ‖ ≤ 2 / D) →
          (∀ u ∈ unitSphere (m + 1), ∑ θ ∈ Θ, ψ θ u = 1) →
          (∀ θ ∈ Θ, ∀ j ≤ m + 1, ∀ u, ‖iteratedFDeriv ℝ j (ψ θ) u‖ ≤ C_cap j * D ^ j) →
          (∀ θ ∈ Θ, U_of θ (EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ)) = θ) →
          (∀ θ ∈ Θ, ∀ (f : Space (m + 1) → ℝ≥0∞), Measurable f →
            (∀ u : Space (m + 1), ‖u‖ = 1 → f u ≠ 0 → ‖u - θ‖ ≤ 2 / D) →
            (∫⁻ u : Metric.sphere (0 : Space (m + 1)) 1, f (u : Space (m + 1))
                ∂(volume : Measure (Space (m + 1))).toSphere) =
              ENNReal.ofReal (1 / D ^ m) *
                ∫⁻ v in {v : Space m | ‖v‖ < 3},
                  f (capOmegaUA D (U_of θ) v) * ENNReal.ofReal (1 / Real.sqrt (1 - ‖v‖ ^ 2 / D ^ 2))) →
          ∀ (T : Finset (Param (m + 1))) (a : Param (m + 1) → ℂ)
            (b_prev : Param (m + 1) → Space (m + 1) → ℂ)
            (Γ : Space (m + 1) → SchwartzMap (Param (m + 1)) ℂ),
            IsParamSeparated 1 T → (∀ P ∈ T, ‖a P‖ ≤ 1) →
            (∀ P ∈ T, ContDiff ℝ (∞ : WithTop ℕ∞) (b_prev P)) →
            (∀ P ∈ T, ∀ u, ‖b_prev P u‖ ≤ 1) →
            (∀ P ∈ T, ∀ j ≤ m + 1, ∀ u, ‖iteratedFDeriv ℝ j (b_prev P) u‖ ≤ C_b j * Z ^ j) →
            (∀ θ ∈ Θ, ∀ W, ‖Γ θ W‖ ≤ 1) →
            (∀ θ ∈ Θ, ∀ ξ : Space (m + 1), ∀ τ : ℝ,
              (∫ W : Param (m + 1), Γ θ W * ePhase (-(inner ℝ W.1 ξ + W.2 * τ))) ≠ 0 → ‖ξ‖ ≤ δ ∧ |τ| ≤ δ) →
            (∀ θ ∈ Θ, ∀ r : ℕ, ∀ W : Param (m + 1),
              ‖iteratedFDeriv ℝ r (fun P => Γ θ P) W‖ ≤ ∫ W' : Param (m + 1), ‖iteratedFDeriv ℝ r (fun Q => β Q) W'‖) →
            let all : Finset (((Fin (m + 1) → ℤ) × ℤ) × ℤ) :=
              (T.image (cubeIdxA Z)) ×ˢ Finset.Icc (-(N₀ : ℤ)) (N₀ : ℤ)
            let P_idx : (((Fin (m + 1) → ℤ) × ℤ) × ℤ) → Param (m + 1) := fun I =>
              cubeAnchorA Z I.1 + ((0 : Space (m + 1)), (I.2 : ℝ))
            let hC := fun (θ : Space (m + 1)) (ν : (Fin (m + 1) → ℤ) × ℤ) (v : Space m) (t : ℝ) =>
              ∑ P ∈ T.filter (fun P => cubeIdxA Z P = ν),
                a P * b_prev P (capOmegaUA D (U_of θ) v) *
                  φ_prev (t - piProj (capOmegaUA D (U_of θ) v) (P - cubeAnchorA Z ν))
            let α : Space (m + 1) → (((Fin (m + 1) → ℤ) × ℤ) × ℤ) → ℝ := fun θ I =>
              (∫ v in {w : Space m | ‖w‖ < 3}, ∫ t : ℝ, (1 + |(I.2 : ℝ) - t|) ^ (-12 : ℝ) * ‖hC θ I.1 v t‖) +
              (Z / D) * ∑ P ∈ T.filter (fun P => cubeIdxA Z P = I.1),
                (1 + |(I.2 : ℝ) - piProj θ (P - cubeAnchorA Z I.1)|) ^ (-12 : ℝ)
            let dense : Space (m + 1) → Finset (((Fin (m + 1) → ℤ) × ℤ) × ℤ) := fun θ =>
              all.filter (fun I => ∃ H : ℝ, H₀ ≤ H ∧ H ≤ T_rad ∧
                A * H < ∑ I' ∈ all.filter (fun I' => euclidNormA (chartLA D θ (P_idx I') - chartLA D θ (P_idx I)) < H), α θ I')
            (D⁻¹ ^ m * ∑ θ ∈ Θ, ∑ I ∈ all, α θ I ≤ M_tot) →
            (∀ θ ∈ Θ, ∀ I ∈ dense θ, ∀ W : Param (m + 1), euclidNormA (W - chartLA D θ (P_idx I)) ≤ 20 →
              ‖(1 : ℂ) - Γ θ W‖ ≤ ∫ W' in {W' : Param (m + 1) | H₀ ≤ ‖W'‖}, (β W').re ∧
              ∀ r : ℕ, ‖iteratedFDeriv ℝ (r + 1) (fun P => Γ θ P) W‖ ≤
                ∫ W' in {W' : Param (m + 1) | H₀ ≤ ‖W'‖}, ‖iteratedFDeriv ℝ (r + 1) (fun Q => β Q) W'‖) →
            let m_next : Param (m + 1) → Space (m + 1) → ℂ := fun P u =>
              ∑ θ ∈ Θ, ((ψ θ u : ℝ) : ℂ) * Γ θ (chartLA D θ P)
            ∑ ν_Q ∈ T.image (cubeIdxA X),
              ∫⁻ z, ENNReal.ofReal (‖flatSumA (T.filter (fun P => cubeIdxA X P = ν_Q)) a (fun t => φ_base t)
                  (fun P u => b_prev P u * (1 - m_next P u)) z‖ ^ 2)
                ∂((volume : Measure (Space (m + 1))).toSphere.prod volume) ≤
              ENNReal.ofReal (C_step3 * ((T.card : ℝ) + A * H₀ * M_tot)) := by
  -- Precompute all `D, Z, X, T`-independent constants!
  let M_β : ℕ → ℝ := fun r => 1 + ∫ W' : Param (m + 1), ‖iteratedFDeriv ℝ r (fun Q => β Q) W'‖
  have hMβ1 : ∀ r, 1 ≤ M_β r := fun r => by
    dsimp only [M_β]; have hnn : 0 ≤ ∫ W' : Param (m + 1), ‖iteratedFDeriv ℝ r (fun Q => β Q) W'‖ := integral_nonneg fun W' => norm_nonneg _; linarith
  let I_φ2 : ℝ := 1 + ∫ r : ℝ, ‖φ_base r‖ ^ 2
  have hIφ2 : 1 ≤ I_φ2 := by dsimp only [I_φ2]; linarith [integral_nonneg (μ := (volume : Measure ℝ)) (fun r : ℝ => sq_nonneg ‖φ_base r‖)]
  let I_φ1 : ℝ := 1 + ∫ s : ℝ, ‖φ_prev s‖
  have hIφ1 : 1 ≤ I_φ1 := by dsimp only [I_φ1]; have hnn : 0 ≤ ∫ s : ℝ, ‖φ_prev s‖ := integral_nonneg fun s => norm_nonneg _; linarith
  -- Schwartz decay of `φ_prev` of order `m + 4`: `(1 + |y|)^{m + 4} * ‖φ_prev y‖ ≤ C_dec`
  obtain ⟨C0_dec, hC0_dec⟩ := φ_prev.decay' 0 0
  obtain ⟨Ck_dec, hCk_dec⟩ := φ_prev.decay' (m + 4) 0
  let C_dec : ℝ := max 1 ((2 : ℝ) ^ (m + 4) * (max 0 C0_dec + max 0 Ck_dec))
  have hCdec1 : 1 ≤ C_dec := le_max_left _ _
  have hCdec : ∀ y : ℝ, (1 + |y|) ^ (m + 4) * ‖φ_prev y‖ ≤ C_dec := fun y => by
    have h0 : ‖φ_prev y‖ ≤ max 0 C0_dec := by
      have := hC0_dec y; rw [pow_zero, one_mul, norm_iteratedFDeriv_zero] at this; exact this.trans (le_max_right _ _)
    have hk : |y| ^ (m + 4) * ‖φ_prev y‖ ≤ max 0 Ck_dec := by
      have := hCk_dec y; rw [Real.norm_eq_abs, norm_iteratedFDeriv_zero] at this; exact this.trans (le_max_right _ _)
    have h1 : (1 + |y|) ^ (m + 4) * ‖φ_prev y‖ ≤ (2 : ℝ) ^ (m + 4) * (max 0 C0_dec + max 0 Ck_dec) := by
      by_cases hy : |y| ≤ 1
      · calc (1 + |y|) ^ (m + 4) * ‖φ_prev y‖ ≤ (2 : ℝ) ^ (m + 4) * max 0 C0_dec :=
              mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith) _) h0 (norm_nonneg _) (by positivity)
          _ ≤ (2 : ℝ) ^ (m + 4) * (max 0 C0_dec + max 0 Ck_dec) :=
              mul_le_mul_of_nonneg_left (by linarith [le_max_left (0 : ℝ) Ck_dec]) (by positivity)
      · push Not at hy
        calc (1 + |y|) ^ (m + 4) * ‖φ_prev y‖ ≤ (2 * |y|) ^ (m + 4) * ‖φ_prev y‖ :=
              mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith) _) (norm_nonneg _)
          _ = (2 : ℝ) ^ (m + 4) * (|y| ^ (m + 4) * ‖φ_prev y‖) := by rw [mul_pow]; ring
          _ ≤ (2 : ℝ) ^ (m + 4) * max 0 Ck_dec := mul_le_mul_of_nonneg_left hk (by positivity)
          _ ≤ (2 : ℝ) ^ (m + 4) * (max 0 C0_dec + max 0 Ck_dec) :=
              mul_le_mul_of_nonneg_left (by linarith [le_max_left (0 : ℝ) C0_dec]) (by positivity)
    exact h1.trans (le_max_right _ _)
  let V_ball : ℝ := 1 + volume.real (Metric.ball (0 : Space m) 3)
  have hVball1 : 1 ≤ V_ball := by dsimp only [V_ball, Measure.real]; linarith [ENNReal.toReal_nonneg (a := volume (Metric.ball (0 : Space m) 3))]
  let B_cap : ℝ := ∑ j ∈ Finset.range (m + 2), C_cap j
  let B_Φ : ℝ := ∑ j ∈ Finset.range (m + 2), C_Φ j
  have hBcap1 : 1 ≤ B_cap := by
    have h0 : (0 : ℕ) ∈ Finset.range (m + 2) := Finset.mem_range.mpr (by omega)
    exact (hCcap1 0).trans (Finset.single_le_sum (fun j _ => le_trans zero_le_one (hCcap1 j)) h0)
  have hBΦ1 : 1 ≤ B_Φ := by
    have h0 : (0 : ℕ) ∈ Finset.range (m + 2) := Finset.mem_range.mpr (by omega)
    exact (hCΦ1 0).trans (Finset.single_le_sum (fun j _ => le_trans zero_le_one (hCΦ1 j)) h0)
  let K_ψ : ℝ := ((m + 1).factorial : ℝ) * B_cap * B_Φ ^ (m + 1)
  have hKψ1 : 1 ≤ K_ψ := by
    have hf : (1 : ℝ) ≤ ((m + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (m + 1)
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hf hBcap1) (one_le_pow₀ hBΦ1)
  -- Term 1 constant:
  let C_RJ : ℝ := M_β J * (6 * ((m + 1 : ℕ) : ℝ)) ^ J
  let C_P1 : ℝ := 2 * V_ball * I_φ2 * C_RJ ^ 2
  -- Taylor sum factor: `S_tay := ∑ r < J, ((m + 2)^r) * M_β r * (6 * (m + 1))^r`
  let S_tay : ℝ := 2 + ∑ r ∈ Finset.range J, ((m + 2 : ℝ) ^ r) * (2 + M_β r) * (6 * ((m + 1 : ℕ) : ℝ)) ^ r
  have hStay1 : 1 ≤ S_tay := by
    dsimp only [S_tay]
    have hnn : 0 ≤ ∑ r ∈ Finset.range J, ((m + 2 : ℝ) ^ r) * (2 + M_β r) * (6 * ((m + 1 : ℕ) : ℝ)) ^ r :=
      Finset.sum_nonneg fun r _ => by have := hMβ1 r; positivity
    linarith
  -- Term 2 constant:
  let I_sq : ℝ := 1 + ∫ s : ℝ, (1 + (s / 2) ^ 2)⁻¹
  let C_P2 : ℝ := 2 * V_ball * I_φ2 * (S_tay * C_dec * I_sq) ^ 2
  -- Term 3 constant:
  let S_tay3 : ℝ := 2 + ∑ r ∈ Finset.range J, ((m + 2 : ℝ) ^ r) * (6 * ((m + 1 : ℕ) : ℝ)) ^ r
  have hStay3 : 1 ≤ S_tay3 := by
    dsimp only [S_tay3]
    have hnn : 0 ≤ ∑ r ∈ Finset.range J, ((m + 2 : ℝ) ^ r) * (6 * ((m + 1 : ℕ) : ℝ)) ^ r :=
      Finset.sum_nonneg fun r _ => by positivity
    linarith
  let C_P3 : ℝ := 2 * V_ball * I_φ2 * (S_tay3 * I_φ1) ^ 2
  -- Term 4 `C_f` constant:
  let C_f : ℝ := (2 : ℝ) ^ (m + 1) * K_ψ * (S_tay * (C_h1 + C_hr))
  have hCf1 : 1 ≤ C_f := by
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ (m + 1) := one_le_pow₀ (by norm_num)
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h2 hKψ1)
      (one_le_mul_of_one_le_of_one_le hStay1 (by linarith))
  let C_P4 : ℝ := C_nd * C_f ^ 2
  let C_step3 : ℝ := max 1 (4 * (5 : ℝ) ^ (m + 1) * (10 ^ (m + 1) * (C_P1 + C_P2 + C_P3) + C_P4))
  refine ⟨C_step3, le_max_left _ _, ?_⟩
  intro D Z X T_rad H₀ A M_tot q_XZ N₀ hD hZ hZD hX hqXZ hXZ hTrad hN0 hH0 hH0T hA hMtot
    hZD_X hβ_tail_X Θ ψ U_of hΘ_sph hΘ_card hΘ_tot hψ_cd hψ_01 hψ_supp hψ_sum1 hψ_der hU hcap_int
    T a b_prev Γ hT_sep ha hb_cd hb_norm hb_der hΓ_norm hΓ_supp hΓ_der
    all P_idx hC α dense hMtot_bd hdense_tail m_next
  have hDpos : 0 < D := by linarith
  have hZpos : 0 < Z := by linarith
  have hXpos : 0 < X := by linarith
  have hZD_le1 : Z / D ≤ 1 := (div_le_one hDpos).mpr hZD
  have hβ_tail_nn : 0 ≤ (∫ W in {W : Param (m + 1) | H₀ ≤ ‖W‖}, (β W).re) +
      ∑ r ∈ Finset.Ico 1 J, ∫ W in {W : Param (m + 1) | H₀ ≤ ‖W‖}, ‖iteratedFDeriv ℝ r (fun Q => β Q) W‖ :=
    add_nonneg (setIntegral_nonneg (isClosed_le continuous_const continuous_norm).measurableSet fun W _ => hβ_re W)
      (Finset.sum_nonneg fun r _ => setIntegral_nonneg (isClosed_le continuous_const continuous_norm).measurableSet fun _ _ => norm_nonneg _)
  let β_tail_sum : ℝ := (∫ W in {W : Param (m + 1) | H₀ ≤ ‖W‖}, (β W).re) +
      ∑ r ∈ Finset.Ico 1 J, ∫ W in {W : Param (m + 1) | H₀ ≤ ‖W‖}, ‖iteratedFDeriv ℝ r (fun Q => β Q) W‖
  -- Every `Z`-cube `ν` sits inside a unique `X`-cube `ν_Q` (since `X = q_XZ * Z` with `q_XZ ≥ 1`):
  have hcube_sub : ∀ (ν_Q : (Fin (m + 1) → ℤ) × ℤ) (ν : (Fin (m + 1) → ℤ) × ℤ),
      ν ∈ (T.filter (fun P => cubeIdxA X P = ν_Q)).image (cubeIdxA Z) →
      T.filter (fun P => cubeIdxA X P = ν_Q ∧ cubeIdxA Z P = ν) = T.filter (fun P => cubeIdxA Z P = ν) := by
    intro ν_Q ν hν
    obtain ⟨P₀, hP₀, hP₀ν⟩ := Finset.mem_image.mp hν
    have hP₀X : cubeIdxA X P₀ = ν_Q := (Finset.mem_filter.mp hP₀).2
    ext P; simp only [Finset.mem_filter]
    constructor
    · intro ⟨hPT, _, hPZ⟩; exact ⟨hPT, hPZ⟩
    · intro ⟨hPT, hPZ⟩
      refine ⟨hPT, ?_, hPZ⟩
      have hdiv : ∀ (x : ℝ), ⌊x / X⌋ = ⌊x / Z⌋ / (q_XZ : ℤ) := floor_div_mul_natA hqXZ hXZ
      have heqX : cubeIdxA X P = cubeIdxA X P₀ := by
        refine Prod.ext (funext fun i => ?_) ?_
        · change ⌊P.1.ofLp i / X⌋ = ⌊P₀.1.ofLp i / X⌋
          have hi : ⌊P.1.ofLp i / Z⌋ = ⌊P₀.1.ofLp i / Z⌋ := by
            have h1 : ⌊P.1.ofLp i / Z⌋ = ν.1 i := congrFun (congrArg Prod.fst hPZ) i
            have h2 : ⌊P₀.1.ofLp i / Z⌋ = ν.1 i := congrFun (congrArg Prod.fst hP₀ν) i
            exact h1.trans h2.symm
          rw [hdiv, hdiv, hi]
        · change ⌊P.2 / X⌋ = ⌊P₀.2 / X⌋
          have h2 : ⌊P.2 / Z⌋ = ⌊P₀.2 / Z⌋ := (congrArg Prod.snd hPZ).trans (congrArg Prod.snd hP₀ν).symm
          rw [hdiv, hdiv, h2]
      rw [heqX, hP₀X]
  -- Core per-`(ν_Q, θ)` 4-piece bound!
  have hper_Qθ : ∀ ν_Q ∈ T.image (cubeIdxA X), ∀ θ ∈ Θ,
      let Q_T := T.filter (fun P => cubeIdxA X P = ν_Q)
      let S_Q := Q_T.image (cubeIdxA Z)
      let S_nd_Q : Finset (((Fin (m + 1) → ℤ) × ℤ) × ℤ) :=
        (S_Q ×ˢ Finset.Icc (-(N₀ : ℤ)) (N₀ : ℤ)).filter (fun I => I ∉ dense θ)
      let F_θ : Space m → ℝ → ℂ := fun v t =>
        ((ψ θ (capOmegaUA D (U_of θ) v) : ℝ) : ℂ) * ∑ P ∈ Q_T,
          a P * b_prev P (capOmegaUA D (U_of θ) v) * ((1 : ℂ) - Γ θ (chartLA D θ P)) *
            φ_base (t - piProj (capOmegaUA D (U_of θ) v) P)
      ∫⁻ v in {w : Space m | ‖w‖ < 3},
        ENNReal.ofReal (1 / Real.sqrt (1 - ‖v‖ ^ 2 / D ^ 2)) *
          ∫⁻ t : ℝ, ENNReal.ofReal (‖F_θ v t‖ ^ 2) ≤
        ENNReal.ofReal (4 * ((C_P1 + C_P2 + C_P3) * (Q_T.card : ℝ) + C_P4 * A * H₀ * ∑ I ∈ S_nd_Q, α θ I)) := by
    intro ν_Q hνQ θ hθ
    dsimp only
    let Q_T := T.filter (fun P => cubeIdxA X P = ν_Q)
    let S_Q := Q_T.image (cubeIdxA Z)
    let S_all_Q : Finset (((Fin (m + 1) → ℤ) × ℤ) × ℤ) := S_Q ×ˢ Finset.Icc (-(N₀ : ℤ)) (N₀ : ℤ)
    let S_dense_Q := S_all_Q.filter (fun I => I ∈ dense θ)
    let S_nd_Q := S_all_Q.filter (fun I => I ∉ dense θ)
    let U := U_of θ
    have hUθ : U (EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ)) = θ := hU θ hθ
    have hθ_sph : θ ∈ unitSphere (m + 1) := hΘ_sph θ hθ
    have hQ_card_le : (Q_T.card : ℝ) ≤ (4 * ((m + 2 : ℕ) : ℝ) * X) ^ (m + 2) :=
      hcard_cube X (by linarith) Q_T ν_Q
        (fun P hP P' hP' hne => hT_sep P (Finset.mem_filter.mp hP).1 P' (Finset.mem_filter.mp hP').1 hne)
        (fun P hP => (Finset.mem_filter.mp hP).2)
    have hS_Q_sub : ∀ ν ∈ S_Q, Q_T.filter (fun P => cubeIdxA Z P = ν) = T.filter (fun P => cubeIdxA Z P = ν) := fun ν hν => by
      have h1 : Q_T.filter (fun P => cubeIdxA Z P = ν) = T.filter (fun P => cubeIdxA X P = ν_Q ∧ cubeIdxA Z P = ν) := by
        ext P; simp only [Q_T, Finset.mem_filter]; tauto
      rw [h1]; exact hcube_sub ν_Q ν hν
    -- Define `b_θ`, `v_coeff`, `ΔP`, `h_term`, `h_term_s`, and Pieces 1, 2, 3, 4!
    let b_θ := bThetaA (fun W => Γ θ W)
    have hbθ_cd : ContDiff ℝ (∞ : WithTop ℕ∞) b_θ := contDiff_const.sub (Γ θ).smooth'
    have hbθ_der : ∀ r : ℕ, 1 ≤ r → ∀ W : Param (m + 1),
        iteratedFDeriv ℝ r b_θ W = -(iteratedFDeriv ℝ r (fun P => Γ θ P) W) := fun r hr W => by
      have hΓcd : ContDiff ℝ (∞ : WithTop ℕ∞) (fun P => Γ θ P) := (Γ θ).smooth'
      have h1 : b_θ = (fun _ : Param (m + 1) => (1 : ℂ)) - (fun P => Γ θ P) := rfl
      rw [h1, iteratedFDeriv_sub_apply (contDiff_const.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))
        (hΓcd.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)),
        iteratedFDeriv_const_of_ne (by omega : r ≠ 0), Pi.zero_apply, zero_sub]
    let v_coeff := vCoeffA D Z θ (fun W => Γ θ W)
    let ΔP_u := deltaPUA D Z U θ
    let h_term_u := hTermUA φ_prev D Z U θ T a b_prev
    let χ_far := chiFarA ζ N₀
    let P1 := pieceP1A φ_base J D Z U θ (ψ θ) (fun W => Γ θ W) T S_Q a b_prev
    let P2 := pieceP2A φ_base φ_prev ζ J N₀ D Z U θ (ψ θ) (fun W => Γ θ W) T S_Q a b_prev
    let P3 := pieceP3A φ_base φ_prev ζ J D Z U θ (ψ θ) (fun W => Γ θ W) T S_dense_Q a b_prev
    let P4 := pieceP4A φ_base φ_prev ζ J D Z U θ (ψ θ) (fun W => Γ θ W) T S_nd_Q a b_prev
    -- Bound on `v_coeff ν r β_i s` for all `r < J`:
    have hv_bd : ∀ ν r β_i s, ‖v_coeff ν r β_i s‖ ≤ 2 + M_β r := by
      intro ν r β_i s
      dsimp only [v_coeff, vCoeffA]
      have hbas : ∀ q : Fin r, ‖paramBasisA (m + 1) (β_i q)‖ = 1 := fun q => by
        dsimp only [paramBasisA]
        refine Fin.lastCases ?_ (fun i => ?_) (β_i q)
        · simp [Prod.norm_def]
        · simp [Prod.norm_def, PiLp.norm_single]
      refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
      simp only [hbas, Finset.prod_const_one, mul_one]
      rcases Nat.eq_zero_or_pos r with rfl | hr
      · rw [norm_iteratedFDeriv_zero]
        dsimp only [b_θ, bThetaA]
        calc ‖(1 : ℂ) - Γ θ _‖ ≤ ‖(1 : ℂ)‖ + ‖Γ θ _‖ := norm_sub_le _ _
          _ ≤ 1 + 1 := by rw [norm_one]; linarith [hΓ_norm θ hθ ((chartLA D θ (cubeAnchorA Z ν)).1, (chartLA D θ (cubeAnchorA Z ν)).2 + s)]
          _ ≤ 2 + M_β 0 := by linarith [hMβ1 0]
      · rw [hbθ_der r hr, norm_neg]
        exact (hΓ_der θ hθ r _).trans (by dsimp only [M_β]; linarith)
    -- 1D convolution reproduction for `v_coeff`:
    have hv_repro : ∀ ν r β_i (x w : ℝ),
        ∫ s : ℝ, φ_base (x - s) * (v_coeff ν r β_i s * φ_prev (s - w)) = v_coeff ν r β_i w * φ_base (x - w) := by
      intro ν r β_i x w
      obtain ⟨v_Γ, hvΓ_eq, hvΓ_supp⟩ := hslice_supp (Γ θ) (hΓ_supp θ hθ) (chartLA D θ (cubeAnchorA Z ν)) r
        (fun q => paramBasisA (m + 1) (β_i q))
      rcases Nat.eq_zero_or_pos r with rfl | hr
      · have heq : ∀ s : ℝ, v_coeff ν 0 β_i s = (1 : ℂ) - v_Γ s := fun s => by
          dsimp only [v_coeff, b_θ, vCoeffA]; rw [hvΓ_eq s]; simp [iteratedFDeriv_zero_apply, bThetaA]
        have hsub : (fun s : ℝ => φ_base (x - s) * (v_coeff ν 0 β_i s * φ_prev (s - w))) =
            fun s => φ_base (x - s) * φ_prev (s - w) - φ_base (x - s) * (v_Γ s * φ_prev (s - w)) :=
          funext fun s => by rw [heq s]; ring
        have hint1 : Integrable (fun s : ℝ => φ_base (x - s) * φ_prev (s - w)) volume := by
          obtain ⟨C0, hC0⟩ : ∃ C : ℝ, ∀ y, ‖φ_base y‖ ≤ C :=
            ⟨_, fun y => by simpa [norm_iteratedFDeriv_zero] using
              SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (0, 0)) le_rfl le_rfl φ_base y⟩
          refine ((φ_prev.integrable.norm.comp_sub_right w).const_mul (max 0 C0)).mono'
            ((φ_base.continuous.comp (continuous_const.sub continuous_id)).mul
              (φ_prev.continuous.comp (continuous_id.sub continuous_const))).aestronglyMeasurable
            (Eventually.of_forall fun s => by
              rw [norm_mul]; exact mul_le_mul_of_nonneg_right ((hC0 _).trans (le_max_right _ _)) (norm_nonneg _))
        have hint2 : Integrable (fun s : ℝ => φ_base (x - s) * (v_Γ s * φ_prev (s - w))) volume := by
          obtain ⟨C0, hC0⟩ : ∃ C : ℝ, ∀ y, ‖φ_base y‖ ≤ C :=
            ⟨_, fun y => by simpa [norm_iteratedFDeriv_zero] using
              SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (0, 0)) le_rfl le_rfl φ_base y⟩
          obtain ⟨Cv, hCv⟩ : ∃ C : ℝ, ∀ y, ‖v_Γ y‖ ≤ C :=
            ⟨_, fun y => by simpa [norm_iteratedFDeriv_zero] using
              SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (0, 0)) le_rfl le_rfl v_Γ y⟩
          refine ((φ_prev.integrable.norm.comp_sub_right w).const_mul (max 0 C0 * max 0 Cv)).mono'
            ((φ_base.continuous.comp (continuous_const.sub continuous_id)).mul
              (v_Γ.continuous.mul (φ_prev.continuous.comp (continuous_id.sub continuous_const)))).aestronglyMeasurable
            (Eventually.of_forall fun s => by
              rw [norm_mul, norm_mul, ← mul_assoc]
              exact mul_le_mul_of_nonneg_right (mul_le_mul ((hC0 _).trans (le_max_right _ _))
                ((hCv _).trans (le_max_right _ _)) (norm_nonneg _) (le_max_left _ _)) (norm_nonneg _))
        rw [hsub, integral_sub hint1 hint2, hrepro_1 x w, hrepro_band v_Γ hvΓ_supp x w, heq w]; ring
      · have heq : ∀ s : ℝ, v_coeff ν r β_i s = -(v_Γ s) := fun s => by
          dsimp only [v_coeff, vCoeffA]; rw [hbθ_der r hr, neg_apply, hvΓ_eq s]
        have hneg : (fun s : ℝ => φ_base (x - s) * (v_coeff ν r β_i s * φ_prev (s - w))) =
            fun s => -(φ_base (x - s) * (v_Γ s * φ_prev (s - w))) := funext fun s => by rw [heq s]; ring
        rw [hneg, integral_neg, hrepro_band v_Γ hvΓ_supp x w, heq w]; ring
    -- Basic continuity & integrability of `v_coeff ν r β_i` and `h_term_u`:
    have hv_cont : ∀ ν r β_i, Continuous (v_coeff ν r β_i) := fun ν r β_i => by
      dsimp only [v_coeff, vCoeffA]
      have hcd1 : ContDiff ℝ (∞ : WithTop ℕ∞) (iteratedFDeriv ℝ r b_θ) :=
        hbθ_cd.iteratedFDeriv_right (i := r) (by simp)
      have hcd2 : ContDiff ℝ (∞ : WithTop ℕ∞) (fun s : ℝ => ((chartLA D θ (cubeAnchorA Z ν)).1, (chartLA D θ (cubeAnchorA Z ν)).2 + s)) :=
        contDiff_const.prodMk (contDiff_const.add contDiff_id)
      exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin r => Param (m + 1)) ℂ
        (fun q => paramBasisA (m + 1) (β_i q))).continuous.comp (hcd1.continuous.comp hcd2.continuous)
    have hχ_far_cont : Continuous χ_far := by
      have hsum_c : ∀ S : Finset ℤ, Continuous (fun s : ℝ => ∑ n ∈ S, ζ (s - (n : ℝ))) := by
        intro S; induction S using Finset.induction_on with
        | empty => simp [continuous_const]
        | @insert a s ha ih =>
          rw [show (fun x : ℝ => ∑ n ∈ insert a s, ζ (x - (n : ℝ))) = fun x => ζ (x - (a : ℝ)) + ∑ n ∈ s, ζ (x - (n : ℝ)) from
            funext fun x => Finset.sum_insert ha]
          exact (hζ_cd.continuous.comp (continuous_id.sub continuous_const)).add ih
      exact continuous_const.sub (hsum_c (Finset.Icc (-(N₀ : ℤ)) (N₀ : ℤ)))
    have hχ_far_01 : ∀ s : ℝ, 0 ≤ χ_far s ∧ χ_far s ≤ 1 := fun s => by
      dsimp only [χ_far, chiFarA]
      have hnn : 0 ≤ ∑ n ∈ Finset.Icc (-(N₀ : ℤ)) (N₀ : ℤ), ζ (s - (n : ℝ)) :=
        Finset.sum_nonneg fun n _ => (hζ_01 _).1
      have hle1 : ∑ n ∈ Finset.Icc (-(N₀ : ℤ)) (N₀ : ℤ), ζ (s - (n : ℝ)) ≤ 1 := by
        let Sbig := Finset.Icc (-(N₀ : ℤ)) (N₀ : ℤ) ∪ Finset.Icc (⌊s⌋ - 2) (⌊s⌋ + 2)
        calc ∑ n ∈ Finset.Icc (-(N₀ : ℤ)) (N₀ : ℤ), ζ (s - (n : ℝ))
            ≤ ∑ n ∈ Sbig, ζ (s - (n : ℝ)) :=
              Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun n _ _ => (hζ_01 _).1
          _ = 1 := hζ_sum1 s Sbig (fun n hn => Finset.mem_union_right _ hn)
      exact ⟨by linarith, by linarith⟩
    have hχ_far_zero : ∀ s : ℝ, |s| ≤ (N₀ : ℝ) - 2 → χ_far s = 0 := fun s hs => by
      dsimp only [χ_far, chiFarA]
      have hsub : ∀ n ∈ Finset.Icc (⌊s⌋ - 2) (⌊s⌋ + 2), n ∈ Finset.Icc (-(N₀ : ℤ)) (N₀ : ℤ) := by
        intro n hn
        rw [Finset.mem_Icc] at hn ⊢
        have hab := abs_le.mp hs
        have hfl_le : (⌊s⌋ : ℝ) ≤ s := Int.floor_le s
        have hfl_gt : s - 1 < (⌊s⌋ : ℝ) := by linarith [Int.lt_floor_add_one s]
        have hlo : -(N₀ : ℤ) ≤ ⌊s⌋ - 2 := by
          have : (-(N₀ : ℤ) : ℝ) < ((⌊s⌋ - 2 : ℤ) : ℝ) + 1 := by push_cast; linarith
          have : -(N₀ : ℤ) < (⌊s⌋ - 2) + 1 := by exact_mod_cast this
          omega
        have hhi : ⌊s⌋ + 2 ≤ (N₀ : ℤ) := by
          have : ((⌊s⌋ + 2 : ℤ) : ℝ) ≤ (N₀ : ℤ) := by push_cast; linarith
          exact_mod_cast this
        omega
      rw [hζ_sum1 s _ hsub, sub_self]
    -- Integrability of `G2 v`, `G3 v`, and each term in `v_coeff * h_term_u`:
    have hhterm_int : ∀ ν r β_i v, Integrable (fun s : ℝ => v_coeff ν r β_i s * h_term_u ν r β_i v s) volume := by
      intro ν r β_i v
      have hsum_int : ∀ S : Finset (Param (m + 1)),
          Integrable (fun s : ℝ => v_coeff ν r β_i s * ∑ P ∈ S,
            a P * b_prev P (capOmegaUA D U v) * (((∏ q : Fin r, paramCoordA (m + 1) (β_i q) (ΔP_u ν P v) : ℝ) : ℂ)) *
              φ_prev (s - piProj (capOmegaUA D U v) (P - cubeAnchorA Z ν))) volume := by
        intro S; induction S using Finset.induction_on with
        | empty => simp
        | @insert P₀ S hP₀ ih =>
          rw [show (fun s : ℝ => v_coeff ν r β_i s * ∑ P ∈ insert P₀ S, _) =
              fun s => v_coeff ν r β_i s * (a P₀ * b_prev P₀ (capOmegaUA D U v) *
                (((∏ q : Fin r, paramCoordA (m + 1) (β_i q) (ΔP_u ν P₀ v) : ℝ) : ℂ)) *
                φ_prev (s - piProj (capOmegaUA D U v) (P₀ - cubeAnchorA Z ν))) +
                v_coeff ν r β_i s * ∑ P ∈ S, _ from funext fun s => by rw [Finset.sum_insert hP₀, mul_add]]
          refine Integrable.add ?_ ih
          let cP : ℂ := a P₀ * b_prev P₀ (capOmegaUA D U v) * (((∏ q : Fin r, paramCoordA (m + 1) (β_i q) (ΔP_u ν P₀ v) : ℝ) : ℂ))
          refine ((φ_prev.integrable.norm.comp_sub_right (piProj (capOmegaUA D U v) (P₀ - cubeAnchorA Z ν))).const_mul
            ((2 + M_β r) * ‖cP‖)).mono'
            (((hv_cont ν r β_i).mul (continuous_const.mul (φ_prev.continuous.comp (continuous_id.sub continuous_const))))).aestronglyMeasurable
            (Eventually.of_forall fun s => by
              change ‖v_coeff ν r β_i s * (cP * φ_prev (s - _))‖ ≤ _
              rw [norm_mul, norm_mul, ← mul_assoc]
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hv_bd ν r β_i s) (norm_nonneg _)) (norm_nonneg _))
      exact hsum_int _
    -- Pointwise 4-piece decomposition on `‖v‖ < 3`:
    have hdecomp : ∀ v : Space m, ‖v‖ < 3 → ∀ t : ℝ,
        ((ψ θ (capOmegaUA D U v) : ℝ) : ℂ) * ∑ P ∈ Q_T,
          a P * b_prev P (capOmegaUA D U v) * ((1 : ℂ) - Γ θ (chartLA D θ P)) *
            φ_base (t - piProj (capOmegaUA D U v) P) =
        P1 v t + P2 v t + P3 v t + P4 v t := fun v hv t =>
      step3_decomp_hd φ_base φ_prev ζ hζ_cd hζ_01 hmultilin J N₀ D Z hD U θ (ψ θ) (fun W => Γ θ W)
        T Q_T a b_prev (dense θ) hS_Q_sub M_β hMβ1 hv_bd hv_repro hv_cont hχ_far_cont hχ_far_01 hhterm_int v hv t
    have hB1 :=
      step3_piece1_hd φ_base J hJ htaylor D Z X hD hZ hZD_X U θ hθ_sph hUθ (ψ θ) (hψ_01 θ hθ)
        (fun W => Γ θ W) T Q_T a b_prev (fun P hP => (Finset.mem_filter.mp hP).1) ha hb_norm hQ_card_le
        hS_Q_sub M_β hMβ1 hbθ_cd hbθ_der (fun r W => (hΓ_der θ hθ r W).trans (by dsimp only [M_β]; linarith))
    have hB2 :=
      step3_piece2_hd hm φ_base φ_prev ζ hyoung J N₀ D Z X q_XZ hD hZ hZD_le1 hX hqXZ hXZ hN0
        U θ hθ_sph hUθ (ψ θ) (hψ_01 θ hθ) (fun W => Γ θ W) T Q_T a b_prev ha hb_norm hQ_card_le
        hS_Q_sub M_β hMβ1 C_dec hCdec1 hCdec hv_bd hχ_far_cont hχ_far_01 hχ_far_zero hhterm_int
    have hB3 :=
      step3_piece3_hd φ_base φ_prev ζ hζ_cd hζ_01 hζ_supp β hβ_re hyoung J N₀ D Z X H₀ hD hZ hZD_le1
        hβ_tail_X U θ hθ_sph hUθ (ψ θ) (hψ_01 θ hθ) (fun W => Γ θ W) T Q_T a b_prev ha hb_norm hQ_card_le
        hS_Q_sub (dense θ) hbθ_der (hdense_tail θ hθ) hχ_far_01 hhterm_int
    have hB4 :=
      step3_piece4_hd φ_base φ_prev ζ hζ_cd hζ_01 hζ_supp J N₀ C_Φ C_cap C_b hCΦ1 hCcap1 C_h1 C_hr C_nd
        hCh1 hChr hCnd hcap_smooth_cd hcap_smooth_dist hpsi_der hstep1_hC hstep1_hCr hstep3_nd hsame_X
        D Z X T_rad H₀ A q_XZ hD hZ hZD hX hqXZ hXZ hTrad hN0 hH0 hH0T hA (U_of θ) θ hθ_sph hUθ
        (ψ θ) (hψ_cd θ hθ) (hψ_supp θ hθ) (hψ_der θ hθ) (fun W => Γ θ W) T ν_Q a b_prev ha hb_cd hb_norm hb_der
        M_β hMβ1 hbθ_cd hv_bd
    obtain ⟨hP1_m, hP2_m, hP3_m, hP4_m⟩ :=
      step3_meas_hd φ_base φ_prev ζ hζ_cd hmultilin J N₀ D Z U θ (ψ θ) (hψ_cd θ hθ) (fun W => Γ θ W)
        T S_Q S_dense_Q S_nd_Q a b_prev hb_cd hcap_smooth_cd hv_cont hχ_far_cont
    have hm1 := meas_piece_pairA (D := D) P1 hP1_m
    have hm2 := meas_piece_pairA (D := D) P2 hP2_m
    have hm3 := meas_piece_pairA (D := D) P3 hP3_m
    have hm4 := meas_piece_pairA (D := D) P4 hP4_m
    have hα_nn : ∀ I ∈ all, 0 ≤ α θ I := fun I _ => by
      dsimp only [α]
      refine add_nonneg (setIntegral_nonneg (isOpen_lt continuous_norm continuous_const).measurableSet fun v _ =>
        integral_nonneg fun t => mul_nonneg (by positivity) (norm_nonneg _))
        (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity))
    have hS_nd_sub : S_nd_Q ⊆ all := fun I hI => by
      have h1 := (Finset.mem_filter.mp hI).1
      obtain ⟨hνQ', hn⟩ := Finset.mem_product.mp h1
      obtain ⟨P, hPQ, hPZ⟩ := Finset.mem_image.mp hνQ'
      exact Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨P, (Finset.mem_filter.mp hPQ).1, hPZ⟩, hn⟩
    have h4 := h4piece D hD _ P1 P2 P3 P4 hdecomp (C_P1 * (Q_T.card : ℝ)) (C_P2 * (Q_T.card : ℝ)) (C_P3 * (Q_T.card : ℝ))
      (C_P4 * A * H₀ * ∑ I ∈ S_nd_Q, α θ I)
      (by have := hMβ1 J; positivity) (by positivity) (by positivity)
      (mul_nonneg (by positivity) (Finset.sum_nonneg fun I hI => hα_nn I (hS_nd_sub hI)))
      hB1 hB2 hB3 hB4 hm1.1 hm2.1 hm3.1 hm4.1 hm1.2 hm2.2 hm3.2 hm4.2
    refine h4.trans (le_of_eq ?_)
    congr 1; ring
  -- NOW sum over ALL `ν_Q ∈ T.image (cubeIdxA X)` and `θ ∈ Θ` via `hcap_red`!
  have hper_Q : ∀ ν_Q ∈ T.image (cubeIdxA X),
      let Q_T := T.filter (fun P => cubeIdxA X P = ν_Q)
      let S_Q := Q_T.image (cubeIdxA Z)
      ∫⁻ z, ENNReal.ofReal (‖flatSumA Q_T a (fun t => φ_base t) (fun P u => b_prev P u * (1 - m_next P u)) z‖ ^ 2)
          ∂((volume : Measure (Space (m + 1))).toSphere.prod volume) ≤
        ENNReal.ofReal ((5 : ℝ) ^ (m + 1) * 4 * (10 ^ (m + 1) * (C_P1 + C_P2 + C_P3) * (Q_T.card : ℝ) +
          C_P4 * A * H₀ * (D⁻¹ ^ m * ∑ θ ∈ Θ, ∑ I ∈ (S_Q ×ˢ Finset.Icc (-(N₀ : ℤ)) (N₀ : ℤ)).filter (fun I => I ∉ dense θ), α θ I))) := by
    intro ν_Q hνQ
    let Q_T := T.filter (fun P => cubeIdxA X P = ν_Q)
    let S_Q := Q_T.image (cubeIdxA Z)
    have hred := hcap_red D (by linarith) Θ ψ hΘ_card (fun θ hθ => (hψ_cd θ hθ).continuous) hψ_supp hψ_sum1 U_of hcap_int
      Q_T a b_prev (fun θ W => Γ θ W) (fun P hP => (hb_cd P (Finset.mem_filter.mp hP).1).continuous)
    refine hred.trans ?_
    calc ENNReal.ofReal ((5 : ℝ) ^ (m + 1) * D⁻¹ ^ m) * ∑ θ ∈ Θ, _
        ≤ ENNReal.ofReal ((5 : ℝ) ^ (m + 1) * D⁻¹ ^ m) * ∑ θ ∈ Θ,
            ENNReal.ofReal (4 * ((C_P1 + C_P2 + C_P3) * (Q_T.card : ℝ) +
              C_P4 * A * H₀ * ∑ I ∈ (S_Q ×ˢ Finset.Icc (-(N₀ : ℤ)) (N₀ : ℤ)).filter (fun I => I ∉ dense θ), α θ I)) :=
          mul_le_mul_right (Finset.sum_le_sum fun θ hθ => hper_Qθ ν_Q hνQ θ hθ) _
      _ = ENNReal.ofReal ((5 : ℝ) ^ (m + 1) * D⁻¹ ^ m * ∑ θ ∈ Θ,
            4 * ((C_P1 + C_P2 + C_P3) * (Q_T.card : ℝ) +
              C_P4 * A * H₀ * ∑ I ∈ (S_Q ×ˢ Finset.Icc (-(N₀ : ℤ)) (N₀ : ℤ)).filter (fun I => I ∉ dense θ), α θ I)) := by
          rw [← ENNReal.ofReal_sum_of_nonneg (fun θ hθ => by
            have hα_pos : ∀ I ∈ (S_Q ×ˢ Finset.Icc (-(N₀ : ℤ)) (N₀ : ℤ)).filter (fun I => I ∉ dense θ), 0 ≤ α θ I := fun I hI => by
              dsimp only [α]
              exact add_nonneg (setIntegral_nonneg (isOpen_lt continuous_norm continuous_const).measurableSet fun _ _ =>
                integral_nonneg fun _ => mul_nonneg (by positivity) (norm_nonneg _))
                (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity))
            have hMβJ := hMβ1 J
            exact mul_nonneg (by norm_num) (add_nonneg (by positivity) (mul_nonneg (by positivity) (Finset.sum_nonneg hα_pos)))),
            ← ENNReal.ofReal_mul (by positivity)]
      _ ≤ ENNReal.ofReal ((5 : ℝ) ^ (m + 1) * 4 * (10 ^ (m + 1) * (C_P1 + C_P2 + C_P3) * (Q_T.card : ℝ) +
            C_P4 * A * H₀ * (D⁻¹ ^ m * ∑ θ ∈ Θ, ∑ I ∈ (S_Q ×ˢ Finset.Icc (-(N₀ : ℤ)) (N₀ : ℤ)).filter (fun I => I ∉ dense θ), α θ I))) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
          have hΘD : D⁻¹ ^ m * (Θ.card : ℝ) ≤ 10 ^ (m + 1) := by
            rw [inv_pow, inv_mul_le_iff₀ (by positivity), mul_comm]; exact hΘ_tot
          have hMβJ := hMβ1 J
          have h1 : D⁻¹ ^ m * ((Θ.card : ℝ) * ((C_P1 + C_P2 + C_P3) * (Q_T.card : ℝ))) ≤
              10 ^ (m + 1) * (C_P1 + C_P2 + C_P3) * (Q_T.card : ℝ) := by
            calc D⁻¹ ^ m * ((Θ.card : ℝ) * ((C_P1 + C_P2 + C_P3) * (Q_T.card : ℝ)))
                = (D⁻¹ ^ m * (Θ.card : ℝ)) * ((C_P1 + C_P2 + C_P3) * (Q_T.card : ℝ)) := by ring
              _ ≤ 10 ^ (m + 1) * ((C_P1 + C_P2 + C_P3) * (Q_T.card : ℝ)) :=
                  mul_le_mul_of_nonneg_right hΘD (by positivity)
              _ = _ := by ring
          have h2 : (5 : ℝ) ^ (m + 1) * D⁻¹ ^ m * (4 * ((Θ.card : ℝ) * ((C_P1 + C_P2 + C_P3) * (Q_T.card : ℝ)) +
                C_P4 * A * H₀ * ∑ θ ∈ Θ, ∑ I ∈ (S_Q ×ˢ Finset.Icc (-(N₀ : ℤ)) (N₀ : ℤ)).filter (fun I => I ∉ dense θ), α θ I)) =
              (5 : ℝ) ^ (m + 1) * 4 * (D⁻¹ ^ m * ((Θ.card : ℝ) * ((C_P1 + C_P2 + C_P3) * (Q_T.card : ℝ))) +
                C_P4 * A * H₀ * (D⁻¹ ^ m * ∑ θ ∈ Θ, ∑ I ∈ (S_Q ×ˢ Finset.Icc (-(N₀ : ℤ)) (N₀ : ℤ)).filter (fun I => I ∉ dense θ), α θ I)) := by ring
          rw [h2]
          exact mul_le_mul_of_nonneg_left (add_le_add h1 le_rfl) (by positivity)
  -- Sum over `ν_Q ∈ T.image (cubeIdxA X)` using pairwise disjointness of `S_Q(ν_Q)`!
  calc ∑ ν_Q ∈ T.image (cubeIdxA X), _
      ≤ ∑ ν_Q ∈ T.image (cubeIdxA X),
          ENNReal.ofReal ((5 : ℝ) ^ (m + 1) * 4 * (10 ^ (m + 1) * (C_P1 + C_P2 + C_P3) * ((T.filter (fun P => cubeIdxA X P = ν_Q)).card : ℝ) +
            C_P4 * A * H₀ * (D⁻¹ ^ m * ∑ θ ∈ Θ, ∑ I ∈ (((T.filter (fun P => cubeIdxA X P = ν_Q)).image (cubeIdxA Z)) ×ˢ
              Finset.Icc (-(N₀ : ℤ)) (N₀ : ℤ)).filter (fun I => I ∉ dense θ), α θ I))) :=
        Finset.sum_le_sum hper_Q
    _ = ENNReal.ofReal (∑ ν_Q ∈ T.image (cubeIdxA X),
          (5 : ℝ) ^ (m + 1) * 4 * (10 ^ (m + 1) * (C_P1 + C_P2 + C_P3) * ((T.filter (fun P => cubeIdxA X P = ν_Q)).card : ℝ) +
            C_P4 * A * H₀ * (D⁻¹ ^ m * ∑ θ ∈ Θ, ∑ I ∈ (((T.filter (fun P => cubeIdxA X P = ν_Q)).image (cubeIdxA Z)) ×ˢ
              Finset.Icc (-(N₀ : ℤ)) (N₀ : ℤ)).filter (fun I => I ∉ dense θ), α θ I))) := by
        rw [← ENNReal.ofReal_sum_of_nonneg fun ν_Q _ => by
          have hMβJ := hMβ1 J
          refine mul_nonneg (by positivity) (add_nonneg (by positivity) (mul_nonneg (by positivity) (mul_nonneg (by positivity)
            (Finset.sum_nonneg fun θ _ => Finset.sum_nonneg fun I _ => by
              dsimp only [α]
              exact add_nonneg (setIntegral_nonneg (isOpen_lt continuous_norm continuous_const).measurableSet fun _ _ =>
                integral_nonneg fun _ => mul_nonneg (by positivity) (norm_nonneg _))
                (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity))))))]
    _ ≤ ENNReal.ofReal (C_step3 * ((T.card : ℝ) + A * H₀ * M_tot)) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
        have hsum_T : ∑ ν_Q ∈ T.image (cubeIdxA X), ((T.filter (fun P => cubeIdxA X P = ν_Q)).card : ℝ) = (T.card : ℝ) := by
          have h1 : ∑ ν_Q ∈ T.image (cubeIdxA X), (T.filter (fun P => cubeIdxA X P = ν_Q)).card = T.card := by
            rw [← Finset.card_biUnion (fun ν₁ _ ν₂ _ hne => Finset.disjoint_filter.mpr fun P _ h1 h2 => hne (h1.symm.trans h2))]
            congr 1; ext P; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_image]
            constructor
            · rintro ⟨_, _, hPT, _⟩; exact hPT
            · intro hPT; exact ⟨cubeIdxA X P, ⟨P, hPT, rfl⟩, hPT, rfl⟩
          exact_mod_cast h1
        rw [hsum_T, Finset.sum_comm]
        -- Disjointness of `S_Q(ν_Q)` across `ν_Q`:
        have hdisj_I : ∀ θ ∈ Θ, ∑ ν_Q ∈ T.image (cubeIdxA X),
            ∑ I ∈ (((T.filter (fun P => cubeIdxA X P = ν_Q)).image (cubeIdxA Z)) ×ˢ
              Finset.Icc (-(N₀ : ℤ)) (N₀ : ℤ)).filter (fun I => I ∉ dense θ), α θ I ≤
            ∑ I ∈ all, α θ I := by
          intro θ _
          have hpair : PairwiseDisjoint (T.image (cubeIdxA X) : Set ((Fin (m + 1) → ℤ) × ℤ))
              (fun ν_Q => (((T.filter (fun P => cubeIdxA X P = ν_Q)).image (cubeIdxA Z)) ×ˢ
                Finset.Icc (-(N₀ : ℤ)) (N₀ : ℤ)).filter (fun I => I ∉ dense θ)) := by
            intro ν₁ hν₁ ν₂ hν₂ hne
            rw [Function.onFun, Finset.disjoint_left]
            intro I hI₁ hI₂
            have h1 := (Finset.mem_product.mp (Finset.mem_filter.mp hI₁).1).1
            have h2 := (Finset.mem_product.mp (Finset.mem_filter.mp hI₂).1).1
            obtain ⟨P₁, hP₁, hP₁Z⟩ := Finset.mem_image.mp h1
            obtain ⟨P₂, hP₂, hP₂Z⟩ := Finset.mem_image.mp h2
            have hdiv : ∀ (x : ℝ), ⌊x / X⌋ = ⌊x / Z⌋ / (q_XZ : ℤ) := floor_div_mul_natA hqXZ hXZ
            have heqX : cubeIdxA X P₁ = cubeIdxA X P₂ := by
              refine Prod.ext (funext fun i => ?_) ?_
              · change ⌊P₁.1.ofLp i / X⌋ = ⌊P₂.1.ofLp i / X⌋
                have hi : ⌊P₁.1.ofLp i / Z⌋ = ⌊P₂.1.ofLp i / Z⌋ :=
                  (congrFun (congrArg Prod.fst hP₁Z) i).trans (congrFun (congrArg Prod.fst hP₂Z) i).symm
                rw [hdiv, hdiv, hi]
              · change ⌊P₁.2 / X⌋ = ⌊P₂.2 / X⌋
                have h2 : ⌊P₁.2 / Z⌋ = ⌊P₂.2 / Z⌋ := (congrArg Prod.snd hP₁Z).trans (congrArg Prod.snd hP₂Z).symm
                rw [hdiv, hdiv, h2]
            exact hne ((Finset.mem_filter.mp hP₁).2.symm.trans (heqX.trans (Finset.mem_filter.mp hP₂).2))
          rw [← Finset.sum_biUnion hpair]
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun I _ _ => by
            dsimp only [α]
            exact add_nonneg (setIntegral_nonneg (isOpen_lt continuous_norm continuous_const).measurableSet fun _ _ =>
              integral_nonneg fun _ => mul_nonneg (by positivity) (norm_nonneg _))
              (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity)))
          intro I hI
          obtain ⟨ν_Q, _, hIν⟩ := Finset.mem_biUnion.mp hI
          obtain ⟨hνZ, hn⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hIν).1
          obtain ⟨P, hPQ, hPZ⟩ := Finset.mem_image.mp hνZ
          exact Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨P, (Finset.mem_filter.mp hPQ).1, hPZ⟩, hn⟩
        have hM_le : D⁻¹ ^ m * ∑ θ ∈ Θ, ∑ ν_Q ∈ T.image (cubeIdxA X),
            ∑ I ∈ (((T.filter (fun P => cubeIdxA X P = ν_Q)).image (cubeIdxA Z)) ×ˢ
              Finset.Icc (-(N₀ : ℤ)) (N₀ : ℤ)).filter (fun I => I ∉ dense θ), α θ I ≤ M_tot :=
          (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hdisj_I) (by positivity)).trans hMtot_bd
        have hMβJ := hMβ1 J
        have hCstep_ge : 4 * (5 : ℝ) ^ (m + 1) * (10 ^ (m + 1) * (C_P1 + C_P2 + C_P3) + C_P4) ≤ C_step3 := le_max_right _ _
        calc (5 : ℝ) ^ (m + 1) * 4 * (10 ^ (m + 1) * (C_P1 + C_P2 + C_P3) * (T.card : ℝ) +
              C_P4 * A * H₀ * (D⁻¹ ^ m * ∑ θ ∈ Θ, ∑ ν_Q ∈ T.image (cubeIdxA X),
                ∑ I ∈ (((T.filter (fun P => cubeIdxA X P = ν_Q)).image (cubeIdxA Z)) ×ˢ
                  Finset.Icc (-(N₀ : ℤ)) (N₀ : ℤ)).filter (fun I => I ∉ dense θ), α θ I))
            ≤ (5 : ℝ) ^ (m + 1) * 4 * (10 ^ (m + 1) * (C_P1 + C_P2 + C_P3) * (T.card : ℝ) + C_P4 * A * H₀ * M_tot) :=
              mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left hM_le (by positivity))) (by positivity)
          _ ≤ 4 * (5 : ℝ) ^ (m + 1) * (10 ^ (m + 1) * (C_P1 + C_P2 + C_P3) + C_P4) * ((T.card : ℝ) + A * H₀ * M_tot) := by
              have h1 : 0 ≤ (10 ^ (m + 1) * (C_P1 + C_P2 + C_P3)) := by positivity
              have h2 : 0 ≤ C_P4 := by positivity
              have h3 : 0 ≤ (T.card : ℝ) := Nat.cast_nonneg _
              have h4 : 0 ≤ A * H₀ * M_tot := by positivity
              have h_ab : 10 ^ (m + 1) * (C_P1 + C_P2 + C_P3) * (T.card : ℝ) + C_P4 * A * H₀ * M_tot ≤
                  (10 ^ (m + 1) * (C_P1 + C_P2 + C_P3) + C_P4) * ((T.card : ℝ) + A * H₀ * M_tot) := by nlinarith
              calc (5 : ℝ) ^ (m + 1) * 4 * (10 ^ (m + 1) * (C_P1 + C_P2 + C_P3) * (T.card : ℝ) + C_P4 * A * H₀ * M_tot)
                  ≤ (5 : ℝ) ^ (m + 1) * 4 * ((10 ^ (m + 1) * (C_P1 + C_P2 + C_P3) + C_P4) * ((T.card : ℝ) + A * H₀ * M_tot)) :=
                    mul_le_mul_of_nonneg_left h_ab (by positivity)
                _ = 4 * (5 : ℝ) ^ (m + 1) * (10 ^ (m + 1) * (C_P1 + C_P2 + C_P3) + C_P4) * ((T.card : ℝ) + A * H₀ * M_tot) := by ring
          _ ≤ C_step3 * ((T.card : ℝ) + A * H₀ * M_tot) :=
              mul_le_mul_of_nonneg_right hCstep_ge (by positivity)

end

end Step3AssembleHD
end

section
open Finset MeasureTheory Set Classical Filter FourierTransform ZeroLossLocalSmoothing ZeroLossLocalSmoothing.Proofs
open scoped ENNReal ContDiff RealInnerProductSpace FourierTransform SchwartzMap

namespace OuterHD

noncomputable section

private def cubeIdxO {d : ℕ} (X : ℝ) (P : Param d) : (Fin d → ℤ) × ℤ :=
  (fun i => ⌊P.1 i / X⌋, ⌊P.2 / X⌋)

private def maskRegO {d : ℕ} (Cb : ℕ → ℝ) (D : ℝ) (β : Param d → Space d → ℂ) : Prop :=
  ∀ P : Param d, ContDiff ℝ (∞ : WithTop ℕ∞) (β P) ∧
    ∀ (j : ℕ) (u : Space d), ‖iteratedFDeriv ℝ j (β P) u‖ ≤ Cb j * D ^ j

/-! ### 1. Exact Integer-Multiple Scale Hierarchy for Regime II (`d ≥ 4`) -/

private def scaleZNat (d B_nat V_nat : ℕ) : ℕ → ℕ
  | 0 => 1
  | i + 1 =>
    let Zp := scaleZNat d B_nat V_nat i
    let D := (V_nat * Zp) ^ (1000 * (d + 1))
    let X := (V_nat * D) ^ B_nat
    let T := (100 * (d + 1) * X) ^ 2
    1000 * D ^ 2 * T * V_nat

private def scaleDNat (d B_nat V_nat : ℕ) : ℕ → ℕ
  | 0 => 1
  | i + 1 => (V_nat * scaleZNat d B_nat V_nat i) ^ (1000 * (d + 1))

private def scaleXNat (d B_nat V_nat : ℕ) : ℕ → ℕ
  | 0 => 1
  | i + 1 => (V_nat * scaleDNat d B_nat V_nat (i + 1)) ^ B_nat

private def scaleTNat (d B_nat V_nat : ℕ) : ℕ → ℕ
  | 0 => 1
  | i + 1 => (100 * (d + 1) * scaleXNat d B_nat V_nat (i + 1)) ^ 2

private lemma scaleZNat_pos (d B_nat V_nat : ℕ) (hV : 2 ≤ V_nat) : ∀ i, 1 ≤ scaleZNat d B_nat V_nat i
  | 0 => le_rfl
  | i + 1 => by
    have hZp := scaleZNat_pos d B_nat V_nat hV i
    have hD : 1 ≤ (V_nat * scaleZNat d B_nat V_nat i) ^ (1000 * (d + 1)) :=
      Nat.one_le_pow _ _ (by nlinarith)
    have hX : 1 ≤ (V_nat * (V_nat * scaleZNat d B_nat V_nat i) ^ (1000 * (d + 1))) ^ B_nat :=
      Nat.one_le_pow _ _ (by nlinarith)
    have hT : 1 ≤ (100 * (d + 1) * (V_nat * (V_nat * scaleZNat d B_nat V_nat i) ^ (1000 * (d + 1))) ^ B_nat) ^ 2 :=
      Nat.one_le_pow _ _ (by nlinarith)
    dsimp only [scaleZNat]
    have hD2 : 1 ≤ ((V_nat * scaleZNat d B_nat V_nat i) ^ (1000 * (d + 1))) ^ 2 := Nat.one_le_pow _ _ hD
    have h1 : 1 ≤ 1000 * ((V_nat * scaleZNat d B_nat V_nat i) ^ (1000 * (d + 1))) ^ 2 := Nat.mul_pos (by norm_num) hD2
    have h2 : 1 ≤ 1000 * ((V_nat * scaleZNat d B_nat V_nat i) ^ (1000 * (d + 1))) ^ 2 *
      (100 * (d + 1) * (V_nat * (V_nat * scaleZNat d B_nat V_nat i) ^ (1000 * (d + 1))) ^ B_nat) ^ 2 :=
      Nat.mul_pos h1 hT
    exact Nat.mul_pos h2 (by omega)

private lemma scaleZNat_dvd_XNat (d B_nat V_nat : ℕ) (hB : 1 ≤ B_nat) (i : ℕ) :
    scaleZNat d B_nat V_nat i ∣ scaleXNat d B_nat V_nat (i + 1) := by
  have h1 : scaleZNat d B_nat V_nat i ∣ V_nat * scaleZNat d B_nat V_nat i := dvd_mul_left _ _
  have h2 : V_nat * scaleZNat d B_nat V_nat i ∣ scaleDNat d B_nat V_nat (i + 1) :=
    dvd_pow_self _ (by omega : 1000 * (d + 1) ≠ 0)
  have h3 : scaleDNat d B_nat V_nat (i + 1) ∣ V_nat * scaleDNat d B_nat V_nat (i + 1) := dvd_mul_left _ _
  have h4 : V_nat * scaleDNat d B_nat V_nat (i + 1) ∣ scaleXNat d B_nat V_nat (i + 1) :=
    dvd_pow_self _ (by omega : B_nat ≠ 0)
  exact h1.trans (h2.trans (h3.trans h4))

private lemma scaleDNat_ge_100 (d B_nat V_nat : ℕ) (hV : 2 ≤ V_nat) (i : ℕ) :
    100 ≤ scaleDNat d B_nat V_nat (i + 1) := by
  have hZp := scaleZNat_pos d B_nat V_nat hV i
  have hbase : 2 ≤ V_nat * scaleZNat d B_nat V_nat i := by nlinarith
  have h1 : 2 ^ 10 ≤ (V_nat * scaleZNat d B_nat V_nat i) ^ (1000 * (d + 1)) :=
    (Nat.pow_le_pow_right (by norm_num) (by omega : 10 ≤ 1000 * (d + 1))).trans
      (Nat.pow_le_pow_left hbase _)
  dsimp only [scaleDNat]; omega

private lemma scale_poly_bound (d B_nat : ℕ) :
    ∀ i : ℕ, ∃ (C0 : ℝ) (M : ℕ), 1 ≤ C0 ∧
      ∀ (V : ℝ), 2 ≤ V →
        let V_nat := Nat.ceil V
        (scaleZNat d B_nat V_nat i : ℝ) ≤ C0 * V ^ M ∧
        (scaleDNat d B_nat V_nat i : ℝ) ≤ C0 * V ^ M ∧
        (scaleXNat d B_nat V_nat i : ℝ) ≤ C0 * V ^ M := by
  intro i
  induction i with
  | zero =>
    refine ⟨1, 0, le_rfl, fun V _ => ?_⟩
    simp [scaleZNat, scaleDNat, scaleXNat]
  | succ i ih =>
    obtain ⟨C0, M, hC0, hih⟩ := ih
    obtain ⟨eD, heD⟩ : ∃ n : ℕ, n = 1000 * (d + 1) := ⟨_, rfl⟩
    obtain ⟨C_D, hCD_def⟩ : ∃ x : ℝ, x = (2 * C0) ^ eD := ⟨_, rfl⟩
    let M_D : ℕ := (M + 1) * eD
    obtain ⟨C_X, hCX_def⟩ : ∃ x : ℝ, x = (2 * C_D) ^ B_nat := ⟨_, rfl⟩
    let M_X : ℕ := (M_D + 1) * B_nat
    obtain ⟨C_T, hCT_def⟩ : ∃ x : ℝ, x = (100 * ((d + 1 : ℕ) : ℝ) * C_X) ^ 2 := ⟨_, rfl⟩
    let M_T : ℕ := 2 * M_X
    let C_Z : ℝ := max (max C_D C_X) (2000 * C_D ^ 2 * C_T)
    let M_Z : ℕ := max (max M_D M_X) (2 * M_D + M_T + 1)
    have hCD1 : 1 ≤ C_D := by rw [hCD_def]; exact one_le_pow₀ (by linarith)
    have hCX1 : 1 ≤ C_X := by rw [hCX_def]; exact one_le_pow₀ (by linarith)
    have hCT1 : 1 ≤ C_T := by
      rw [hCT_def]
      refine one_le_pow₀ ?_
      have hm : (1 : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos d
      have h100 : (1 : ℝ) ≤ 100 * ((d + 1 : ℕ) : ℝ) := by linarith
      exact one_le_mul_of_one_le_of_one_le h100 hCX1
    refine ⟨C_Z, M_Z, (hCD1.trans (le_max_left _ _)).trans (le_max_left _ _), fun V hV => ?_⟩
    have hV1 : 1 ≤ V := by linarith
    have hVnat_le : ((Nat.ceil V : ℕ) : ℝ) ≤ 2 * V := by
      have h1 := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ V by linarith)
      linarith
    have hZp := (hih V hV).1
    have hD_bd : (scaleDNat d B_nat (Nat.ceil V) (i + 1) : ℝ) ≤ C_D * V ^ M_D := by
      dsimp only [scaleDNat]; push_cast
      have hbase : ((Nat.ceil V : ℕ) : ℝ) * (scaleZNat d B_nat (Nat.ceil V) i : ℝ) ≤ (2 * C0) * V ^ (M + 1) := by
        calc _ ≤ (2 * V) * (C0 * V ^ M) := mul_le_mul hVnat_le hZp (Nat.cast_nonneg _) (by linarith)
          _ = (2 * C0) * (V ^ M * V) := by ring
          _ = (2 * C0) * V ^ (M + 1) := by rw [pow_succ]
      calc _ ≤ ((2 * C0) * V ^ (M + 1)) ^ eD := by rw [heD]; exact pow_le_pow_left₀ (by positivity) hbase _
        _ = C_D * V ^ M_D := by rw [hCD_def]; dsimp only [M_D]; rw [mul_pow, ← pow_mul]
    have hX_bd : (scaleXNat d B_nat (Nat.ceil V) (i + 1) : ℝ) ≤ C_X * V ^ M_X := by
      dsimp only [scaleXNat]; push_cast
      have hbase : ((Nat.ceil V : ℕ) : ℝ) * (scaleDNat d B_nat (Nat.ceil V) (i + 1) : ℝ) ≤ (2 * C_D) * V ^ (M_D + 1) := by
        calc _ ≤ (2 * V) * (C_D * V ^ M_D) := mul_le_mul hVnat_le hD_bd (Nat.cast_nonneg _) (by linarith)
          _ = (2 * C_D) * (V ^ M_D * V) := by ring
          _ = (2 * C_D) * V ^ (M_D + 1) := by rw [pow_succ]
      calc _ ≤ ((2 * C_D) * V ^ (M_D + 1)) ^ B_nat := pow_le_pow_left₀ (by positivity) hbase B_nat
        _ = C_X * V ^ M_X := by rw [hCX_def]; dsimp only [M_X]; rw [mul_pow, ← pow_mul]
    have hZ_bd : (scaleZNat d B_nat (Nat.ceil V) (i + 1) : ℝ) ≤ (2000 * C_D ^ 2 * C_T) * V ^ (2 * M_D + M_T + 1) := by
      have hZ_eq : scaleZNat d B_nat (Nat.ceil V) (i + 1) =
          1000 * (scaleDNat d B_nat (Nat.ceil V) (i + 1)) ^ 2 *
            (100 * (d + 1) * scaleXNat d B_nat (Nat.ceil V) (i + 1)) ^ 2 * Nat.ceil V := rfl
      rw [hZ_eq]; push_cast
      have hD2 : (scaleDNat d B_nat (Nat.ceil V) (i + 1) : ℝ) ^ 2 ≤ C_D ^ 2 * V ^ (2 * M_D) := by
        calc _ ≤ (C_D * V ^ M_D) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hD_bd 2
          _ = C_D ^ 2 * V ^ (2 * M_D) := by rw [mul_pow, ← pow_mul V M_D 2, mul_comm M_D 2]
      have hT_bd : (100 * ((d + 1 : ℕ) : ℝ) * (scaleXNat d B_nat (Nat.ceil V) (i + 1) : ℝ)) ^ 2 ≤ C_T * V ^ M_T := by
        calc _ ≤ (100 * ((d + 1 : ℕ) : ℝ) * (C_X * V ^ M_X)) ^ 2 :=
              pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hX_bd (by positivity)) 2
          _ = C_T * V ^ M_T := by
              rw [hCT_def, ← mul_assoc (100 * ((d + 1 : ℕ) : ℝ)) C_X (V ^ M_X), mul_pow, ← pow_mul V M_X 2, mul_comm M_X 2]
      have hCD0 : 0 ≤ C_D := by linarith
      have hCT0 : 0 ≤ C_T := by linarith
      have hV0 : 0 ≤ V := by linarith
      calc 1000 * (scaleDNat d B_nat (Nat.ceil V) (i + 1) : ℝ) ^ 2 *
              (100 * ((d : ℝ) + 1) * (scaleXNat d B_nat (Nat.ceil V) (i + 1) : ℝ)) ^ 2 * ((Nat.ceil V : ℕ) : ℝ)
          ≤ 1000 * (C_D ^ 2 * V ^ (2 * M_D)) * (C_T * V ^ M_T) * (2 * V) := by
            have hT_bd' : (100 * ((d : ℝ) + 1) * (scaleXNat d B_nat (Nat.ceil V) (i + 1) : ℝ)) ^ 2 ≤ C_T * V ^ M_T := by
              simpa [Nat.cast_add, Nat.cast_one] using hT_bd
            refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hD2 (by norm_num)) hT_bd'
              (sq_nonneg _) (by positivity)) hVnat_le (Nat.cast_nonneg _) (by positivity)
        _ = (2000 * C_D ^ 2 * C_T) * (V ^ (2 * M_D) * V ^ M_T * V) := by ring
        _ = (2000 * C_D ^ 2 * C_T) * V ^ (2 * M_D + M_T + 1) := by rw [← pow_add, ← pow_succ]
    refine ⟨?_, ?_, ?_⟩
    · exact hZ_bd.trans (mul_le_mul (le_max_right _ _) (pow_le_pow_right₀ hV1 (le_max_right _ _)) (by positivity)
        (le_trans zero_le_one ((hCD1.trans (le_max_left _ _)).trans (le_max_left _ _))))
    · exact hD_bd.trans (mul_le_mul ((le_max_left _ _).trans (le_max_left _ _))
        (pow_le_pow_right₀ hV1 ((le_max_left _ _).trans (le_max_left _ _))) (by positivity)
        (le_trans zero_le_one ((hCD1.trans (le_max_left _ _)).trans (le_max_left _ _))))
    · exact hX_bd.trans (mul_le_mul ((le_max_right _ _).trans (le_max_left _ _))
        (pow_le_pow_right₀ hV1 ((le_max_right _ _).trans (le_max_left _ _))) (by positivity)
        (le_trans zero_le_one ((hCD1.trans (le_max_left _ _)).trans (le_max_left _ _))))

/-! ### 2. `lLog` Absorption into `V ^ δ` and `MaskReg` Product Lemma -/

private lemma lLog_pow_le_rpow (C_pow δ : ℝ) (hC : 0 ≤ C_pow) (hδ : 0 < δ) :
    ∃ K_log : ℝ, 1 ≤ K_log ∧ ∀ V : ℝ, 2 ≤ V → lLog V ^ C_pow ≤ K_log * V ^ δ := by
  -- For `V ≥ 2`, `lLog V = 1 + log (2 + V) ≤ 3 + log V`; and `log V ≤ (δ / (C_pow + 1))⁻¹ * V ^ (δ / (C_pow + 1))`!
  let α : ℝ := δ / (C_pow + 1)
  have hα : 0 < α := by positivity
  let K0 : ℝ := 3 + α⁻¹
  have hK0_1 : 1 ≤ K0 := by dsimp only [K0]; linarith [inv_pos.mpr hα]
  refine ⟨K0 ^ C_pow, Real.one_le_rpow hK0_1 hC, fun V hV => ?_⟩
  have hVpos : 0 < V := by linarith
  have hlog : Real.log (2 + V) ≤ 1 + α⁻¹ * V ^ α := by
    have h1 : 2 + V ≤ 2 * V := by linarith
    have h2 : Real.log (2 + V) ≤ Real.log 2 + Real.log V := by
      calc Real.log (2 + V) ≤ Real.log (2 * V) := Real.log_le_log (by linarith) h1
        _ = Real.log 2 + Real.log V := Real.log_mul (by norm_num) hVpos.ne'
    have hlog2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
    have hlogV : Real.log V ≤ α⁻¹ * V ^ α := by
      have h3 := Real.log_le_sub_one_of_pos (show 0 < V ^ α by positivity)
      rw [Real.log_rpow hVpos] at h3
      have h4 : α * Real.log V ≤ V ^ α := by linarith
      rw [inv_mul_eq_div, le_div_iff₀' hα]; exact h4
    linarith
  have hlLog_le : lLog V ≤ K0 * V ^ α := by
    unfold lLog
    have hVa1 : 1 ≤ V ^ α := Real.one_le_rpow (by linarith) hα.le
    dsimp only [K0]; nlinarith
  have hlLog_nn : 0 ≤ lLog V := by
    unfold lLog; linarith [Real.log_nonneg (show (1 : ℝ) ≤ 2 + V by linarith)]
  calc lLog V ^ C_pow ≤ (K0 * V ^ α) ^ C_pow := Real.rpow_le_rpow hlLog_nn hlLog_le hC
    _ = K0 ^ C_pow * (V ^ α) ^ C_pow := Real.mul_rpow (by linarith) (by positivity)
    _ = K0 ^ C_pow * V ^ (α * C_pow) := by rw [← Real.rpow_mul hVpos.le]
    _ ≤ K0 ^ C_pow * V ^ δ := by
        refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by linarith) ?_) (by positivity)
        dsimp only [α]
        rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
        nlinarith

private lemma maskRegO_layer {d : ℕ} {C_cap : ℕ → ℝ} {D : ℝ} (hD : 1 ≤ D)
    {Θ : Finset (Space d)} {ψ : Space d → Space d → ℝ} {Γ : Space d → Param d → ℂ}
    (hψ_cd : ∀ θ ∈ Θ, ContDiff ℝ (∞ : WithTop ℕ∞) (ψ θ))
    (hψ_der : ∀ j u, ∑ θ ∈ Θ, ‖iteratedFDeriv ℝ j (ψ θ) u‖ ≤ C_cap j * D ^ j)
    (hΓ_norm : ∀ θ ∈ Θ, ∀ W, ‖Γ θ W‖ ≤ 1) :
    maskRegO C_cap D (fun P u => ∑ θ ∈ Θ, ((ψ θ u : ℝ) : ℂ) * Γ θ P) := by
  intro P
  refine ⟨ContDiff.sum fun θ hθ => (Complex.ofRealLI.contDiff.comp (hψ_cd θ hθ)).mul contDiff_const, fun j u => ?_⟩
  have hsum_fd : ∀ S : Finset (Space d), (∀ θ ∈ S, ContDiff ℝ (∞ : WithTop ℕ∞) (ψ θ)) →
      iteratedFDeriv ℝ j (fun u => ∑ θ ∈ S, ((ψ θ u : ℝ) : ℂ) * Γ θ P) u =
      ∑ θ ∈ S, iteratedFDeriv ℝ j (fun u => ((ψ θ u : ℝ) : ℂ) * Γ θ P) u := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _; simp only [Finset.sum_empty]
      cases j with
      | zero => ext _; simp
      | succ j' => rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero j'), Pi.zero_apply]
    | @insert θ₀ S hθ₀ ih =>
      intro hS
      have hadd : (fun u => ∑ θ ∈ insert θ₀ S, ((ψ θ u : ℝ) : ℂ) * Γ θ P) =
          (fun u => ((ψ θ₀ u : ℝ) : ℂ) * Γ θ₀ P) + fun u => ∑ θ ∈ S, ((ψ θ u : ℝ) : ℂ) * Γ θ P :=
        funext fun u => Finset.sum_insert hθ₀
      have hcd1 : ContDiff ℝ (∞ : WithTop ℕ∞) (fun u => ((ψ θ₀ u : ℝ) : ℂ) * Γ θ₀ P) :=
        (Complex.ofRealLI.contDiff.comp (hS θ₀ (Finset.mem_insert_self _ _))).mul contDiff_const
      have hcd2 : ContDiff ℝ (∞ : WithTop ℕ∞) (fun u => ∑ θ ∈ S, ((ψ θ u : ℝ) : ℂ) * Γ θ P) :=
        ContDiff.sum fun θ hθ => (Complex.ofRealLI.contDiff.comp (hS θ (Finset.mem_insert_of_mem hθ))).mul contDiff_const
      rw [hadd, iteratedFDeriv_add_apply (hcd1.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))
        (hcd2.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)), Finset.sum_insert hθ₀,
        ih fun θ hθ => hS θ (Finset.mem_insert_of_mem hθ)]
  rw [hsum_fd Θ hψ_cd]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun θ hθ => ?_).trans (hψ_der j u))
  have hsmul : (fun u => ((ψ θ u : ℝ) : ℂ) * Γ θ P) = fun u => Γ θ P • ((Complex.ofRealLI ∘ ψ θ) u) := by
    funext u; rw [smul_eq_mul, mul_comm]; rfl
  rw [hsmul, iteratedFDeriv_const_smul_apply' ((Complex.ofRealLI.contDiff.comp (hψ_cd θ hθ)).contDiffAt.of_le
    (WithTop.coe_le_coe.mpr le_top)), norm_smul,
    Complex.ofRealLI.norm_iteratedFDeriv_comp_left ((hψ_cd θ hθ).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)) le_rfl]
  simpa using mul_le_mul_of_nonneg_right (hΓ_norm θ hθ P) (norm_nonneg (iteratedFDeriv ℝ j (ψ θ) u))

private lemma maskRegO_mul {d : ℕ} {C1 C2 : ℕ → ℝ} {D1 D2 : ℝ}
    (hC1 : ∀ j, 0 ≤ C1 j) (hC2 : ∀ j, 0 ≤ C2 j) (hD1 : 1 ≤ D1) (hD12 : D1 ≤ D2)
    {b1 b2 : Param d → Space d → ℂ} (hb1 : maskRegO C1 D1 b1) (hb2 : maskRegO C2 D2 b2) :
    maskRegO (fun j => ∑ r ∈ Finset.range (j + 1), (j.choose r : ℝ) * C1 r * C2 (j - r)) D2
      (fun P u => b1 P u * b2 P u) := by
  intro P
  refine ⟨(hb1 P).1.mul (hb2 P).1, fun j u => ?_⟩
  refine (norm_iteratedFDeriv_mul_le (hb1 P).1 (hb2 P).1 u (WithTop.coe_le_coe.mpr le_top)).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun r hr => ?_
  have hrj : r ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  have h1 := (hb1 P).2 r u
  have h2 := (hb2 P).2 (j - r) u
  have hD1_le : D1 ^ r ≤ D2 ^ r := pow_le_pow_left₀ (by linarith) hD12 r
  have hD2_nn : 0 ≤ D2 := by linarith
  calc (j.choose r : ℝ) * ‖iteratedFDeriv ℝ r (b1 P) u‖ * ‖iteratedFDeriv ℝ (j - r) (b2 P) u‖
      ≤ (j.choose r : ℝ) * (C1 r * D1 ^ r) * (C2 (j - r) * D2 ^ (j - r)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)) h2 (norm_nonneg _)
          (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hC1 r) (by positivity)))
    _ ≤ (j.choose r : ℝ) * (C1 r * D2 ^ r) * (C2 (j - r) * D2 ^ (j - r)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hD1_le (hC1 r)) (Nat.cast_nonneg _))
          (mul_nonneg (hC2 (j - r)) (pow_nonneg hD2_nn _))
    _ = ((j.choose r : ℝ) * C1 r * C2 (j - r)) * (D2 ^ r * D2 ^ (j - r)) := by ring
    _ = ((j.choose r : ℝ) * C1 r * C2 (j - r)) * D2 ^ j := by rw [← pow_add, Nat.add_sub_of_le hrj]

/-! ### 3. Continuous & Discrete Hölder `(qCrit d, pCrit d)` for the `L^1` Induction Step -/

/-- On a measurable set `U` in `𝕊^{d-1} × ℝ`, Hölder with conjugate exponents `(qCrit d, pCrit d)` gives:
`∫⁻ z in U, ‖f z‖ ≤ (μ U) ^ (1 / qCrit d) * eLpNorm f (pCrit d) μ`! -/
private lemma lintegral_set_le_holder_pCrit {d : ℕ} (hd : 4 ≤ d) {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {U : Set α} (hU : MeasurableSet U) {f : α → ℂ} (hf : AEStronglyMeasurable f μ) :
    ∫⁻ z in U, ENNReal.ofReal ‖f z‖ ∂μ ≤
      (μ U) ^ (1 / qCrit d) * eLpNorm f (ENNReal.ofReal (pCrit d)) μ := by
  have hdR : (4 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hp1 : 1 < pCrit d := by unfold pCrit; rw [lt_div_iff₀ (by linarith)]; linarith
  have hq1 : 1 < qCrit d := by unfold qCrit; rw [lt_div_iff₀ (by linarith)]; linarith
  have hconj : (pCrit d).HolderConjugate (qCrit d) :=
    Real.holderConjugate_iff.mpr ⟨hp1, by simpa [one_div] using pc_qc_conjugate (by omega : 3 ≤ d)⟩
  have h1 : ∫⁻ z in U, ENNReal.ofReal ‖f z‖ ∂μ =
      ∫⁻ z, (U.indicator (fun _ => (1 : ℝ≥0∞)) z) * ‖f z‖ₑ ∂μ := by
    rw [← lintegral_indicator hU]
    refine lintegral_congr fun z => ?_
    by_cases hz : z ∈ U
    · simp only [Set.indicator_of_mem hz, one_mul]
      rw [ENNReal.ofReal_eq_coe_nnreal (norm_nonneg _)]; rfl
    · simp [Set.indicator_of_notMem hz]
  rw [h1]
  have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hconj.symm
    ((measurable_const (a := (1 : ℝ≥0∞))).indicator hU).aemeasurable hf.eNorm
  refine hhold.trans (le_of_eq ?_)
  have hL : (∫⁻ z, (U.indicator (fun _ => (1 : ℝ≥0∞)) z) ^ qCrit d ∂μ) ^ (1 / qCrit d) =
      (μ U) ^ (1 / qCrit d) := by
    have heq : (fun z => (U.indicator (fun _ => (1 : ℝ≥0∞)) z) ^ qCrit d) =
        U.indicator (fun _ => (1 : ℝ≥0∞)) := by
      funext z; by_cases hz : z ∈ U
      · simp [Set.indicator, hz]
      · simp [Set.indicator, hz, ENNReal.zero_rpow_of_pos (by linarith : 0 < qCrit d)]
    rw [heq]
    simp only [lintegral_indicator hU, setLIntegral_const, one_mul]
  have hR : (∫⁻ z, ‖f z‖ₑ ^ pCrit d ∂μ) ^ (1 / pCrit d) =
      eLpNorm f (ENNReal.ofReal (pCrit d)) μ := by
    have hp0 : ENNReal.ofReal (pCrit d) ≠ 0 := by simp [show 0 < pCrit d by linarith]
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 ENNReal.ofReal_ne_top hf, ENNReal.toReal_ofReal (by linarith)]
  rw [hL, hR]

/-- Discrete Hölder on a finite index set `S`:
`∑ i ∈ S, (a i) ^ (1 / qCrit d) * (b i) ^ (1 / pCrit d) ≤ (∑ i ∈ S, a i) ^ (1 / qCrit d) * (∑ i ∈ S, b i) ^ (1 / pCrit d)`! -/
private lemma finset_sum_holder_pCrit {d : ℕ} (hd : 4 ≤ d) {ι : Type*} (S : Finset ι)
    (a b : ι → ℝ≥0∞) :
    ∑ i ∈ S, (a i) ^ (1 / qCrit d) * (b i) ^ (1 / pCrit d) ≤
      (∑ i ∈ S, a i) ^ (1 / qCrit d) * (∑ i ∈ S, b i) ^ (1 / pCrit d) := by
  have hdR : (4 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hp1 : 1 < pCrit d := by unfold pCrit; rw [lt_div_iff₀ (by linarith)]; linarith
  have hq1 : 1 < qCrit d := by unfold qCrit; rw [lt_div_iff₀ (by linarith)]; linarith
  have hconj : (qCrit d).HolderConjugate (pCrit d) :=
    Real.holderConjugate_iff.mpr ⟨hq1, by rw [add_comm]; simpa [one_div] using pc_qc_conjugate (by omega : 3 ≤ d)⟩
  have h := ENNReal.inner_le_Lp_mul_Lq S (fun i => (a i) ^ (1 / qCrit d)) (fun i => (b i) ^ (1 / pCrit d)) hconj
  have h1 : ∀ i, ((a i) ^ (1 / qCrit d)) ^ qCrit d = a i := fun i => by
    rw [← ENNReal.rpow_mul, one_div_mul_cancel (by linarith : qCrit d ≠ 0), ENNReal.rpow_one]
  have h2 : ∀ i, ((b i) ^ (1 / pCrit d)) ^ pCrit d = b i := fun i => by
    rw [← ENNReal.rpow_mul, one_div_mul_cancel (by linarith : pCrit d ≠ 0), ENNReal.rpow_one]
  simpa only [h1, h2] using h

end

end OuterHD
end

section
open Finset MeasureTheory Set Classical Filter FourierTransform ZeroLossLocalSmoothing ZeroLossLocalSmoothing.Proofs
open scoped ENNReal ContDiff RealInnerProductSpace FourierTransform SchwartzMap

namespace LocalIterAssembleHD

noncomputable section

private def cubeIdxL {d : ℕ} (X : ℝ) (P : Param d) : (Fin d → ℤ) × ℤ :=
  (fun i => ⌊P.1 i / X⌋, ⌊P.2 / X⌋)

private def cubeAnchorL {d : ℕ} (Z : ℝ) (ν : (Fin d → ℤ) × ℤ) : Param d :=
  (WithLp.toLp 2 (fun i : Fin d => (ν.1 i : ℝ) * Z), (ν.2 : ℝ) * Z)

private def chartLL {d : ℕ} (D : ℝ) (θ : Space d) (P : Param d) : Param d :=
  ((1 / D) • orthProj θ P.1 + ((1 / D ^ 2) * inner ℝ P.1 θ) • θ, piProj θ P)

private def euclidNormL {d : ℕ} (P : Param d) : ℝ :=
  Real.sqrt (‖P.1‖ ^ 2 + P.2 ^ 2)

private def consSpaceL (m : ℕ) (p : ℝ × Space m) : Space (m + 1) :=
  WithLp.toLp 2 (Fin.cases p.1 (fun j => p.2.ofLp j))

private def capOmegaUL {m : ℕ} (D : ℝ) (U : Space (m + 1) ≃ₗᵢ[ℝ] Space (m + 1)) (v : Space m) :
    Space (m + 1) :=
  U (consSpaceL m (Real.sqrt (1 - ‖v‖ ^ 2 / D ^ 2), (1 / D) • v))

private def flatSumL {d : ℕ} (S : Finset (Param d)) (a : Param d → ℂ)
    (φ : ℝ → ℂ) (b : Param d → Space d → ℂ)
    (z : Metric.sphere (0 : Space d) 1 × ℝ) : ℂ :=
  ∑ P ∈ S, a P * (b P (z.1 : Space d) * φ (z.2 - piProj (z.1 : Space d) P))

private def maskRegL {d : ℕ} (Cb : ℕ → ℝ) (D : ℝ) (β : Param d → Space d → ℂ) : Prop :=
  ∀ P : Param d, ContDiff ℝ (∞ : WithTop ℕ∞) (β P) ∧
    ∀ (j : ℕ) (u : Space d), ‖iteratedFDeriv ℝ j (β P) u‖ ≤ Cb j * D ^ j

private def scaleZNatL (d B_nat V_nat : ℕ) : ℕ → ℕ
  | 0 => 1
  | i + 1 =>
    let D := (V_nat * scaleZNatL d B_nat V_nat i) ^ (1000 * (d + 1))
    let X := (V_nat * D) ^ B_nat
    let T := (100 * (d + 1) * X) ^ 2
    1000 * D ^ 2 * T * V_nat

private def scaleDNatL (d B_nat V_nat : ℕ) : ℕ → ℕ
  | 0 => 1
  | i + 1 => (V_nat * scaleZNatL d B_nat V_nat i) ^ (1000 * (d + 1))

private def scaleXNatL (d B_nat V_nat : ℕ) : ℕ → ℕ
  | 0 => 1
  | i + 1 => (V_nat * scaleDNatL d B_nat V_nat (i + 1)) ^ B_nat

private def maskProdL {d : ℕ} (M : ℕ → Param d → Space d → ℂ) : ℕ → Param d → Space d → ℂ
  | 0, _, _ => 1
  | j + 1, P, u => maskProdL M j P u * M j P u

/-! ### 1. Arithmetic & Scale Hierarchy Lemmas -/

private lemma mStar_lower_bound_hd {d : ℕ} (hd : 4 ≤ d) {V E : ℝ} (hV : 2 ≤ V)
    (hE1 : 1 ≤ E) (hEV : E ≤ V ^ (4 : ℕ)) (i : ℕ) :
    V ^ (-4 * sDecay d) ≤ mStar d E i := by
  have hdR : (4 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hEpos : 0 < E := by linarith
  have hVpos : 0 < V := by linarith
  rw [mStar_closed_form (by omega) hEpos i]
  have hs_pos : 0 < sDecay d := by unfold sDecay; linarith
  have hq_gt2 : 2 < qCrit d := by
    unfold qCrit; rw [lt_div_iff₀ (by linarith)]; linarith
  have hpow01 : 0 ≤ (2 / qCrit d) ^ i ∧ (2 / qCrit d) ^ i ≤ 1 :=
    ⟨by positivity, pow_le_one₀ (by positivity) ((div_le_one (by linarith)).mpr hq_gt2.le)⟩
  have hexp : -sDecay d ≤ -sDecay d * (1 - (2 / qCrit d) ^ i) := by nlinarith
  calc V ^ (-4 * sDecay d)
      = (V ^ (4 : ℕ)) ^ (-sDecay d) := by
        rw [← Real.rpow_natCast V 4, ← Real.rpow_mul hVpos.le]; congr 1; push_cast; ring
    _ ≤ E ^ (-sDecay d) := Real.rpow_le_rpow_of_nonpos hEpos hEV (by linarith)
    _ ≤ E ^ (-sDecay d * (1 - (2 / qCrit d) ^ i)) := Real.rpow_le_rpow_of_exponent_le hE1 hexp

private lemma scaleZNatL_pos {d B_nat V_nat : ℕ} (hV : 2 ≤ V_nat) : ∀ i, 1 ≤ scaleZNatL d B_nat V_nat i
  | 0 => le_rfl
  | i + 1 => by
    have hZ := scaleZNatL_pos (d := d) (B_nat := B_nat) hV i
    have hD : 1 ≤ (V_nat * scaleZNatL d B_nat V_nat i) ^ (1000 * (d + 1)) :=
      Nat.one_le_pow _ _ (Nat.mul_pos (by omega) hZ)
    have hX : 1 ≤ (V_nat * (V_nat * scaleZNatL d B_nat V_nat i) ^ (1000 * (d + 1))) ^ B_nat :=
      Nat.one_le_pow _ _ (Nat.mul_pos (by omega) hD)
    have hT : 1 ≤ (100 * (d + 1) * (V_nat * (V_nat * scaleZNatL d B_nat V_nat i) ^ (1000 * (d + 1))) ^ B_nat) ^ 2 :=
      Nat.one_le_pow _ _ (Nat.mul_pos (Nat.mul_pos (by omega) (Nat.succ_pos d)) hX)
    show 1 ≤ 1000 * ((V_nat * scaleZNatL d B_nat V_nat i) ^ (1000 * (d + 1))) ^ 2 *
      (100 * (d + 1) * (V_nat * (V_nat * scaleZNatL d B_nat V_nat i) ^ (1000 * (d + 1))) ^ B_nat) ^ 2 * V_nat
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (Nat.pow_pos hD)) hT) (by omega)

private lemma scaleDNatL_ge_100 {d B_nat V_nat : ℕ} (hV : 2 ≤ V_nat) (i : ℕ) :
    100 ≤ scaleDNatL d B_nat V_nat (i + 1) := by
  have hZ := scaleZNatL_pos (d := d) (B_nat := B_nat) hV i
  have hbase : 2 ≤ V_nat * scaleZNatL d B_nat V_nat i := by nlinarith
  have hexp : 7 ≤ 1000 * (d + 1) := by omega
  have h1 : 2 ^ 7 ≤ 2 ^ (1000 * (d + 1)) := Nat.pow_le_pow_right (by omega) hexp
  have h2 : 2 ^ (1000 * (d + 1)) ≤ (V_nat * scaleZNatL d B_nat V_nat i) ^ (1000 * (d + 1)) :=
    Nat.pow_le_pow_left hbase _
  show 100 ≤ (V_nat * scaleZNatL d B_nat V_nat i) ^ (1000 * (d + 1))
  omega

private lemma scaleZNatL_le_DNatL_succ {d B_nat V_nat : ℕ} (hV : 2 ≤ V_nat) (i : ℕ) :
    scaleZNatL d B_nat V_nat i ≤ scaleDNatL d B_nat V_nat (i + 1) := by
  have hZ := scaleZNatL_pos (d := d) (B_nat := B_nat) hV i
  show scaleZNatL d B_nat V_nat i ≤ (V_nat * scaleZNatL d B_nat V_nat i) ^ (1000 * (d + 1))
  have h1 : scaleZNatL d B_nat V_nat i ≤ V_nat * scaleZNatL d B_nat V_nat i := Nat.le_mul_of_pos_left _ (by omega)
  exact h1.trans (Nat.le_self_pow (by omega) _)

private lemma scaleDNatL_sq_le_ZNatL {d B_nat V_nat : ℕ} (hV : 2 ≤ V_nat) (i : ℕ) :
    scaleDNatL d B_nat V_nat (i + 1) ^ 2 ≤ scaleZNatL d B_nat V_nat (i + 1) := by
  have hD : 1 ≤ scaleDNatL d B_nat V_nat (i + 1) := by have := scaleDNatL_ge_100 (d := d) (B_nat := B_nat) hV i; omega
  have hX : 1 ≤ scaleXNatL d B_nat V_nat (i + 1) := Nat.one_le_pow _ _ (Nat.mul_pos (by omega) hD)
  have hT : 1 ≤ (100 * (d + 1) * scaleXNatL d B_nat V_nat (i + 1)) ^ 2 :=
    Nat.one_le_pow _ _ (Nat.mul_pos (Nat.mul_pos (by omega) (Nat.succ_pos d)) hX)
  change scaleDNatL d B_nat V_nat (i + 1) ^ 2 ≤
    1000 * scaleDNatL d B_nat V_nat (i + 1) ^ 2 * (100 * (d + 1) * scaleXNatL d B_nat V_nat (i + 1)) ^ 2 * V_nat
  have h1 : scaleDNatL d B_nat V_nat (i + 1) ^ 2 ≤ 1000 * scaleDNatL d B_nat V_nat (i + 1) ^ 2 := by omega
  have h2 : 1 ≤ (100 * (d + 1) * scaleXNatL d B_nat V_nat (i + 1)) ^ 2 * V_nat := Nat.mul_pos hT (by omega)
  nlinarith

private lemma scaleZNatL_mono {d B_nat V_nat : ℕ} (hV : 2 ≤ V_nat) : Monotone (scaleZNatL d B_nat V_nat) := by
  refine monotone_nat_of_le_succ fun i => ?_
  have h1 := scaleZNatL_le_DNatL_succ (d := d) (B_nat := B_nat) hV i
  have h2 : scaleDNatL d B_nat V_nat (i + 1) ≤ scaleDNatL d B_nat V_nat (i + 1) ^ 2 := by
    have := scaleDNatL_ge_100 (d := d) (B_nat := B_nat) hV i; nlinarith
  exact (h1.trans h2).trans (scaleDNatL_sq_le_ZNatL hV i)

private lemma scaleZNatL_div_DNatL_le_Vpow {m B_nat : ℕ} {V : ℝ} (hV : 2 ≤ V) (i : ℕ) :
    let V_nat := Nat.ceil V
    (scaleZNatL (m + 1) B_nat V_nat i : ℝ) / (scaleDNatL (m + 1) B_nat V_nat (i + 1) : ℝ) ≤
      V ^ (-4 * sDecay (m + 1)) := by
  intro V_nat
  have hVnat : 2 ≤ V_nat := by
    have : (2 : ℝ) ≤ (V_nat : ℝ) := hV.trans (Nat.le_ceil V)
    exact_mod_cast this
  have hZpos : 1 ≤ scaleZNatL (m + 1) B_nat V_nat i := scaleZNatL_pos hVnat i
  have hDpos : (0 : ℝ) < (scaleDNatL (m + 1) B_nat V_nat (i + 1) : ℝ) := by
    have := scaleDNatL_ge_100 (d := m + 1) (B_nat := B_nat) hVnat i; positivity
  have hVpos : 0 < V := by linarith
  have hexp : 2 * m + 1 ≤ 1000 * (m + 2) := by omega
  have hD_ge : (scaleZNatL (m + 1) B_nat V_nat i : ℝ) * V ^ (2 * m) ≤
      (scaleDNatL (m + 1) B_nat V_nat (i + 1) : ℝ) := by
    obtain ⟨eD, heD⟩ : ∃ n : ℕ, n = 1000 * (m + 2) := ⟨_, rfl⟩
    have hD_nat : scaleDNatL (m + 1) B_nat V_nat (i + 1) = (V_nat * scaleZNatL (m + 1) B_nat V_nat i) ^ eD := by
      rw [heD]; rfl
    have hD_def : (scaleDNatL (m + 1) B_nat V_nat (i + 1) : ℝ) =
        ((V_nat : ℝ) * (scaleZNatL (m + 1) B_nat V_nat i : ℝ)) ^ eD := by
      rw [hD_nat]; push_cast; rfl
    rw [hD_def]
    have hexp' : 2 * m + 1 ≤ eD := by rw [heD]; exact hexp
    have hV_le : V ≤ (V_nat : ℝ) := Nat.le_ceil V
    have hZ1 : (1 : ℝ) ≤ (scaleZNatL (m + 1) B_nat V_nat i : ℝ) := by exact_mod_cast hZpos
    have hVZ1 : 1 ≤ (V_nat : ℝ) * (scaleZNatL (m + 1) B_nat V_nat i : ℝ) := by nlinarith
    have hpow_le : V ^ (2 * m) ≤ ((V_nat : ℝ) * (scaleZNatL (m + 1) B_nat V_nat i : ℝ)) ^ (2 * m) :=
      pow_le_pow_left₀ hVpos.le (by nlinarith) (2 * m)
    have h1_le : (scaleZNatL (m + 1) B_nat V_nat i : ℝ) ≤ ((V_nat : ℝ) * (scaleZNatL (m + 1) B_nat V_nat i : ℝ)) ^ 1 := by
      rw [pow_one]; nlinarith
    calc (scaleZNatL (m + 1) B_nat V_nat i : ℝ) * V ^ (2 * m)
        ≤ ((V_nat : ℝ) * (scaleZNatL (m + 1) B_nat V_nat i : ℝ)) ^ 1 *
            ((V_nat : ℝ) * (scaleZNatL (m + 1) B_nat V_nat i : ℝ)) ^ (2 * m) :=
          mul_le_mul h1_le hpow_le (pow_nonneg hVpos.le _) (by positivity)
      _ = ((V_nat : ℝ) * (scaleZNatL (m + 1) B_nat V_nat i : ℝ)) ^ (1 + 2 * m) := (pow_add _ _ _).symm
      _ = ((V_nat : ℝ) * (scaleZNatL (m + 1) B_nat V_nat i : ℝ)) ^ (2 * m + 1) := by congr 1; omega
      _ ≤ ((V_nat : ℝ) * (scaleZNatL (m + 1) B_nat V_nat i : ℝ)) ^ eD := pow_le_pow_right₀ hVZ1 hexp'
  have hs_eq : -4 * sDecay (m + 1) = -((2 * m : ℕ) : ℝ) := by
    unfold sDecay; push_cast; ring
  rw [hs_eq, Real.rpow_neg hVpos.le, Real.rpow_natCast, div_le_iff₀ hDpos, mul_comm (V ^ (2 * m))⁻¹,
    ← div_eq_mul_inv, le_div_iff₀ (pow_pos hVpos _)]
  exact hD_ge

private lemma scale_ZD_pow_X_le_one {m B_nat : ℕ} {V : ℝ} (hV : 2 ≤ V) (i : ℕ) :
    let V_nat := Nat.ceil V
    let Z := (scaleZNatL (m + 1) B_nat V_nat i : ℝ)
    let D := (scaleDNatL (m + 1) B_nat V_nat (i + 1) : ℝ)
    let X := (scaleXNatL (m + 1) B_nat V_nat (i + 1) : ℝ)
    let J := (2 * B_nat + 1) * (m + 2) + 10
    (Z / D) ^ (2 * J) * (4 * ((m + 2 : ℕ) : ℝ) * X) ^ (m + 2) ≤ 1 := by
  intro V_nat Z D X J
  have hVnat : 2 ≤ V_nat := by
    have : (2 : ℝ) ≤ (V_nat : ℝ) := hV.trans (Nat.le_ceil V)
    exact_mod_cast this
  have hZ1 : 1 ≤ scaleZNatL (m + 1) B_nat V_nat i := scaleZNatL_pos hVnat i
  have hD100 : 100 ≤ scaleDNatL (m + 1) B_nat V_nat (i + 1) := scaleDNatL_ge_100 hVnat i
  have hDpos : 0 < D := by dsimp only [D]; positivity
  -- Step 1: `(Z / D)^2 ≤ 1 / D` because `Z^2 ≤ D`!
  have hZ2_le_D : Z ^ 2 ≤ D := by
    dsimp only [Z, D, scaleDNatL]
    have h1 : scaleZNatL (m + 1) B_nat V_nat i ^ 2 ≤
        (V_nat * scaleZNatL (m + 1) B_nat V_nat i) ^ (1000 * (m + 2)) := by
      have hbase : scaleZNatL (m + 1) B_nat V_nat i ≤ V_nat * scaleZNatL (m + 1) B_nat V_nat i :=
        Nat.le_mul_of_pos_left _ (by omega)
      exact (Nat.pow_le_pow_left hbase 2).trans (Nat.pow_le_pow_right (Nat.mul_pos (by omega) hZ1) (by omega))
    exact_mod_cast h1
  have hZD2 : (Z / D) ^ 2 ≤ D⁻¹ := by
    rw [div_pow, div_le_iff₀ (by positivity), inv_mul_eq_div, div_eq_mul_inv]
    calc Z ^ 2 ≤ D := hZ2_le_D
      _ = D ^ 2 * D⁻¹ := by field_simp [hDpos.ne']
  have hZD_2J : (Z / D) ^ (2 * J) ≤ D⁻¹ ^ J := by
    rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) hZD2 J
  -- Step 2: `4 * (m + 2) * X ≤ D^(2 * B_nat + 1)`!
  have h4m_le_D : 4 * ((m + 2 : ℕ) : ℝ) ≤ D := by
    obtain ⟨eD, heD⟩ : ∃ n : ℕ, n = 1000 * (m + 2) := ⟨_, rfl⟩
    have h1 : 4 * (m + 2) ≤ 2 ^ eD := by
      have hlt := Nat.lt_two_pow_self (n := eD)
      omega
    have h2 : 2 ^ eD ≤ (V_nat * scaleZNatL (m + 1) B_nat V_nat i) ^ eD :=
      Nat.pow_le_pow_left (by nlinarith) eD
    have h3 : 4 * (m + 2) ≤ scaleDNatL (m + 1) B_nat V_nat (i + 1) := by
      change 4 * (m + 2) ≤ (V_nat * scaleZNatL (m + 1) B_nat V_nat i) ^ (1000 * (m + 2))
      rw [← heD]; exact h1.trans h2
    have h3' : ((4 * (m + 2) : ℕ) : ℝ) ≤ D := by dsimp only [D]; exact_mod_cast h3
    simpa [Nat.cast_mul, Nat.cast_ofNat] using h3'
  have hVnat_le_D : (V_nat : ℝ) ≤ D := by
    have h1 : V_nat ≤ V_nat * scaleZNatL (m + 1) B_nat V_nat i := Nat.le_mul_of_pos_right _ hZ1
    have h2 : V_nat ≤ scaleDNatL (m + 1) B_nat V_nat (i + 1) := h1.trans (Nat.le_self_pow (by omega) _)
    dsimp only [D]; exact_mod_cast h2
  have hX_le : X ≤ D ^ (2 * B_nat) := by
    dsimp only [X, scaleXNatL]; push_cast
    calc ((V_nat : ℝ) * D) ^ B_nat ≤ (D * D) ^ B_nat :=
          pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hVnat_le_D hDpos.le) B_nat
      _ = (D ^ 2) ^ B_nat := by rw [sq]
      _ = D ^ (2 * B_nat) := by rw [← pow_mul]
  have h4mX_le : (4 * ((m + 2 : ℕ) : ℝ) * X) ^ (m + 2) ≤ D ^ J := by
    have hbase : 4 * ((m + 2 : ℕ) : ℝ) * X ≤ D ^ (2 * B_nat + 1) := by
      calc 4 * ((m + 2 : ℕ) : ℝ) * X ≤ D * D ^ (2 * B_nat) :=
            mul_le_mul h4m_le_D hX_le (by positivity) hDpos.le
        _ = D ^ (2 * B_nat + 1) := by rw [pow_succ, mul_comm]
    have hD1 : (1 : ℝ) ≤ D := by
      have : 1 ≤ scaleDNatL (m + 1) B_nat V_nat (i + 1) := by omega
      dsimp only [D]; exact_mod_cast this
    calc (4 * ((m + 2 : ℕ) : ℝ) * X) ^ (m + 2) ≤ (D ^ (2 * B_nat + 1)) ^ (m + 2) :=
          pow_le_pow_left₀ (by positivity) hbase (m + 2)
      _ = D ^ ((2 * B_nat + 1) * (m + 2)) := by rw [← pow_mul]
      _ ≤ D ^ J := pow_le_pow_right₀ hD1 (by omega)
  calc (Z / D) ^ (2 * J) * (4 * ((m + 2 : ℕ) : ℝ) * X) ^ (m + 2)
      ≤ D⁻¹ ^ J * D ^ J := mul_le_mul hZD_2J h4mX_le (by positivity) (by positivity)
    _ = (D⁻¹ * D) ^ J := (mul_pow _ _ _).symm
    _ = 1 := by rw [inv_mul_cancel₀ hDpos.ne', one_pow]

private lemma cube_subset_paramBallL {d : ℕ} {Z : ℝ} (hZ : 1 ≤ Z)
    {ν : (Fin d → ℤ) × ℤ} {P : Param d} (hP : cubeIdxL Z P = ν) :
    P ∈ paramBall (cubeAnchorL Z ν) (2 * ((d + 1 : ℕ) : ℝ) * Z) := by
  have hZpos : 0 < Z := by linarith
  have h1 : ∀ i : Fin d, 0 ≤ P.1.ofLp i - (ν.1 i : ℝ) * Z ∧ P.1.ofLp i - (ν.1 i : ℝ) * Z < Z := fun i => by
    have hi : ⌊P.1.ofLp i / Z⌋ = ν.1 i := congrFun (congrArg Prod.fst hP) i
    have hlo := Int.floor_le (P.1.ofLp i / Z); have hhi := Int.lt_floor_add_one (P.1.ofLp i / Z)
    rw [hi] at hlo hhi
    exact ⟨by nlinarith [(le_div_iff₀ hZpos).mp hlo], by nlinarith [(div_lt_iff₀ hZpos).mp hhi]⟩
  have h2 : 0 ≤ P.2 - (ν.2 : ℝ) * Z ∧ P.2 - (ν.2 : ℝ) * Z < Z := by
    have hi : ⌊P.2 / Z⌋ = ν.2 := congrArg Prod.snd hP
    have hlo := Int.floor_le (P.2 / Z); have hhi := Int.lt_floor_add_one (P.2 / Z)
    rw [hi] at hlo hhi
    exact ⟨by nlinarith [(le_div_iff₀ hZpos).mp hlo], by nlinarith [(div_lt_iff₀ hZpos).mp hhi]⟩
  unfold paramBall euclidParamNorm
  change Real.sqrt (‖(P - cubeAnchorL Z ν).1‖ ^ 2 + (P - cubeAnchorL Z ν).2 ^ 2) < 2 * ((d + 1 : ℕ) : ℝ) * Z
  have hsq1 : ‖(P - cubeAnchorL Z ν).1‖ ^ 2 ≤ ((d : ℝ) * Z) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hsum : ∑ i : Fin d, ‖(P - cubeAnchorL Z ν).1.ofLp i‖ ^ 2 ≤ ∑ _i : Fin d, Z ^ 2 :=
      Finset.sum_le_sum fun i _ => by
        rw [Real.norm_eq_abs, sq_abs]
        change (P.1.ofLp i - (ν.1 i : ℝ) * Z) ^ 2 ≤ Z ^ 2
        nlinarith [h1 i]
    refine hsum.trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hd_le : (d : ℝ) ≤ (d : ℝ) ^ 2 := by
      rcases eq_or_ne d 0 with rfl | hne
      · norm_num
      · have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hne
        nlinarith
    nlinarith [sq_nonneg Z]
  have hsq2 : (P - cubeAnchorL Z ν).2 ^ 2 ≤ Z ^ 2 := by
    change (P.2 - (ν.2 : ℝ) * Z) ^ 2 ≤ Z ^ 2; nlinarith [h2]
  have hsum_lt : ‖(P - cubeAnchorL Z ν).1‖ ^ 2 + (P - cubeAnchorL Z ν).2 ^ 2 < (2 * ((d + 1 : ℕ) : ℝ) * Z) ^ 2 := by
    have hdR : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
    have : ((d + 1 : ℕ) : ℝ) = (d : ℝ) + 1 := by push_cast; rfl
    rw [this]; nlinarith [sq_nonneg Z]
  calc Real.sqrt (‖(P - cubeAnchorL Z ν).1‖ ^ 2 + (P - cubeAnchorL Z ν).2 ^ 2)
      < Real.sqrt ((2 * ((d + 1 : ℕ) : ℝ) * Z) ^ 2) := Real.sqrt_lt_sqrt (by positivity) hsum_lt
    _ = 2 * ((d + 1 : ℕ) : ℝ) * Z := Real.sqrt_sq (by positivity)

private lemma l1_base_bound_hd {d : ℕ} (φ : SchwartzMap ℝ ℂ)
    (T : Finset (Param d)) (a : Param d → ℂ) (ha : ∀ P ∈ T, ‖a P‖ ≤ 1) :
    ∑ ν ∈ T.image (cubeIdxL 1),
      ∫⁻ z, ENNReal.ofReal ‖flatSumL (T.filter (fun P => cubeIdxL 1 P = ν)) a (fun t => φ t) (fun _ _ => 1) z‖
        ∂((volume : Measure (Space d)).toSphere.prod volume) ≤
      ENNReal.ofReal (((volume : Measure (Space d)).toSphere Set.univ).toReal * (1 + ∫ t : ℝ, ‖φ t‖) * (T.card : ℝ)) := by
  have hsph_fin : (volume : Measure (Space d)).toSphere Set.univ ≠ ⊤ := measure_ne_top _ _
  have hI_nn : 0 ≤ 1 + ∫ t : ℝ, ‖φ t‖ := by have hnn : 0 ≤ ∫ t : ℝ, ‖φ t‖ := integral_nonneg fun t => norm_nonneg _; linarith
  have hper_ν : ∀ ν ∈ T.image (cubeIdxL 1),
      ∫⁻ z, ENNReal.ofReal ‖flatSumL (T.filter (fun P => cubeIdxL 1 P = ν)) a (fun t => φ t) (fun _ _ => 1) z‖
        ∂((volume : Measure (Space d)).toSphere.prod volume) ≤
      ENNReal.ofReal (((volume : Measure (Space d)).toSphere Set.univ).toReal * (1 + ∫ t : ℝ, ‖φ t‖) *
        ((T.filter (fun P => cubeIdxL 1 P = ν)).card : ℝ)) := by
    intro ν _
    let T_ν := T.filter (fun P => cubeIdxL 1 P = ν)
    have hpt : ∀ z : Metric.sphere (0 : Space d) 1 × ℝ,
        ENNReal.ofReal ‖flatSumL T_ν a (fun t => φ t) (fun _ _ => 1) z‖ ≤
        ∑ P ∈ T_ν, ENNReal.ofReal ‖φ (z.2 - piProj (z.1 : Space d) P)‖ := fun z => by
      dsimp only [flatSumL]
      rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => norm_nonneg _]
      refine ENNReal.ofReal_le_ofReal ((norm_sum_le _ _).trans (Finset.sum_le_sum fun P hP => ?_))
      rw [one_mul, norm_mul]
      exact (mul_le_mul_of_nonneg_right (ha P (Finset.mem_filter.mp hP).1) (norm_nonneg _)).trans (by rw [one_mul])
    have hmeas_P : ∀ P : Param d, Measurable (fun z : Metric.sphere (0 : Space d) 1 × ℝ =>
        ENNReal.ofReal ‖φ (z.2 - piProj (z.1 : Space d) P)‖) := fun P =>
      (φ.continuous.comp (continuous_snd.sub (continuous_const.add
        (continuous_const.inner (continuous_subtypeVal.comp continuous_fst))))).norm.measurable.ennreal_ofReal
    have hsum_l : ∀ S : Finset (Param d),
        ∫⁻ z, ∑ P ∈ S, ENNReal.ofReal ‖φ (z.2 - piProj (z.1 : Space d) P)‖
          ∂((volume : Measure (Space d)).toSphere.prod volume) =
        ∑ P ∈ S, ∫⁻ z, ENNReal.ofReal ‖φ (z.2 - piProj (z.1 : Space d) P)‖
          ∂((volume : Measure (Space d)).toSphere.prod volume) := by
      intro S; induction S using Finset.induction_on with
      | empty => simp
      | @insert P S hP ih =>
        rw [show (fun z => ∑ P' ∈ insert P S, _) = fun z => _ + ∑ P' ∈ S, _ from funext fun z => Finset.sum_insert hP,
          lintegral_add_left (hmeas_P P), Finset.sum_insert hP, ih]
    refine (lintegral_mono hpt).trans ?_
    rw [hsum_l T_ν]
    have hP_eval : ∀ P : Param d,
        ∫⁻ z, ENNReal.ofReal ‖φ (z.2 - piProj (z.1 : Space d) P)‖
          ∂((volume : Measure (Space d)).toSphere.prod volume) ≤
        ENNReal.ofReal (((volume : Measure (Space d)).toSphere Set.univ).toReal * (1 + ∫ t : ℝ, ‖φ t‖)) := fun P => by
      rw [lintegral_prod _ (hmeas_P P).aemeasurable]
      have hinner : ∀ u : Metric.sphere (0 : Space d) 1,
          ∫⁻ t : ℝ, ENNReal.ofReal ‖φ (t - piProj (u : Space d) P)‖ = ENNReal.ofReal (∫ t : ℝ, ‖φ t‖) := fun u => by
        rw [lintegral_sub_right_eq_self (μ := (volume : Measure ℝ)) (fun s => ENNReal.ofReal ‖φ s‖),
          ← ofReal_integral_eq_lintegral_ofReal φ.integrable.norm (Eventually.of_forall fun _ => norm_nonneg _)]
      simp_rw [hinner, lintegral_const]
      rw [← ENNReal.ofReal_toReal hsph_fin, ← ENNReal.ofReal_mul (integral_nonneg (μ := (volume : Measure ℝ)) fun _ => norm_nonneg _), mul_comm (∫ t : ℝ, ‖φ t‖)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
      exact mul_le_mul_of_nonneg_left (by linarith) ENNReal.toReal_nonneg
    refine (Finset.sum_le_sum fun P _ => hP_eval P).trans (le_of_eq ?_)
    rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _), mul_comm (T_ν.card : ℝ)]
  refine (Finset.sum_le_sum hper_ν).trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => mul_nonneg (mul_nonneg ENNReal.toReal_nonneg hI_nn) (Nat.cast_nonneg _),
    ← Finset.mul_sum]
  have hsum_card : ∑ ν ∈ T.image (cubeIdxL 1), ((T.filter (fun P => cubeIdxL 1 P = ν)).card : ℝ) = (T.card : ℝ) := by
    have h1 : ∑ ν ∈ T.image (cubeIdxL 1), (T.filter (fun P => cubeIdxL 1 P = ν)).card = T.card := by
      rw [← Finset.card_biUnion (fun ν₁ _ ν₂ _ hne => Finset.disjoint_filter.mpr fun P _ h1 h2 => hne (h1.symm.trans h2))]
      congr 1; ext P; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨_, _, hPT, _⟩; exact hPT
      · intro hPT; exact ⟨cubeIdxL 1 P, ⟨P, hPT, rfl⟩, hPT, rfl⟩
    exact_mod_cast h1
  rw [hsum_card]

/-! ### 2. `L^1` Step Update via `lem_3_2_iterated_RS_d` + Hölder + Off-Footprint Tail -/

private lemma l1_step_update_hd {m : ℕ} (hm : 3 ≤ m)
    {Z_next A M_tot C_U C_RS_tot C_tail E m_prev : ℝ}
    (hZ : 1 ≤ Z_next) (hA : 0 < A) (hMtot : 0 ≤ M_tot) (hCU : 0 ≤ C_U)
    (hCRS : 0 ≤ C_RS_tot) (hCtail : 0 ≤ C_tail) (hE : 0 < E) (hm_prev : 0 ≤ m_prev)
    (T : Finset (Param (m + 1))) (a : Param (m + 1) → ℂ)
    (φ_next : SchwartzMap ℝ ℂ) (b_next : Param (m + 1) → Space (m + 1) → ℂ)
    (hb_cont : ∀ P ∈ T, Continuous (b_next P))
    (U_set : ((Fin (m + 1) → ℤ) × ℤ) → Set (Metric.sphere (0 : Space (m + 1)) 1 × ℝ))
    (hU_meas : ∀ ν, MeasurableSet (U_set ν))
    (hU_sum : ∑ ν ∈ T.image (cubeIdxL Z_next),
      ((volume : Measure (Space (m + 1))).toSphere.prod volume) (U_set ν) ≤
      ENNReal.ofReal (C_U * A⁻¹ * M_tot))
    (hOff : ∑ ν ∈ T.image (cubeIdxL Z_next),
      ∫⁻ z in (U_set ν)ᶜ,
        ENNReal.ofReal ‖flatSumL (T.filter (fun P => cubeIdxL Z_next P = ν)) a (fun t => φ_next t) b_next z‖
        ∂((volume : Measure (Space (m + 1))).toSphere.prod volume) ≤
      ENNReal.ofReal (C_tail * (T.card : ℝ)))
    (hRS_cube : ∀ ν ∈ T.image (cubeIdxL Z_next),
      eLpNorm (flatSumL (T.filter (fun P => cubeIdxL Z_next P = ν)) a (fun t => φ_next t) b_next)
        (ENNReal.ofReal (pCrit (m + 1))) ((volume : Measure (Space (m + 1))).toSphere.prod volume) ≤
      ENNReal.ofReal (C_RS_tot * ((T.filter (fun P => cubeIdxL Z_next P = ν)).card : ℝ) ^ (1 / pCrit (m + 1))))
    (hhold_set : ∀ {α : Type} [MeasurableSpace α] {μ : Measure α} {U : Set α}, MeasurableSet U →
      ∀ {f : α → ℂ}, AEStronglyMeasurable f μ →
      ∫⁻ z in U, ENNReal.ofReal ‖f z‖ ∂μ ≤ (μ U) ^ (1 / qCrit (m + 1)) * eLpNorm f (ENNReal.ofReal (pCrit (m + 1))) μ)
    (hhold_fin : ∀ {ι : Type} (S : Finset ι) (u v : ι → ℝ≥0∞),
      ∑ i ∈ S, (u i) ^ (1 / qCrit (m + 1)) * (v i) ^ (1 / pCrit (m + 1)) ≤
        (∑ i ∈ S, u i) ^ (1 / qCrit (m + 1)) * (∑ i ∈ S, v i) ^ (1 / pCrit (m + 1))) :
    ∑ ν ∈ T.image (cubeIdxL Z_next),
      ∫⁻ z, ENNReal.ofReal ‖flatSumL (T.filter (fun P => cubeIdxL Z_next P = ν)) a (fun t => φ_next t) b_next z‖
        ∂((volume : Measure (Space (m + 1))).toSphere.prod volume) ≤
      ENNReal.ofReal ((C_U * A⁻¹ * M_tot) ^ (1 / qCrit (m + 1)) * C_RS_tot *
        (T.card : ℝ) ^ (1 / pCrit (m + 1)) + C_tail * (T.card : ℝ)) := by
  have hd4 : 4 ≤ m + 1 := by omega
  have hdR : (4 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast hd4
  have hp_pos : 0 < pCrit (m + 1) := by unfold pCrit; positivity
  have hq_pos : 0 < qCrit (m + 1) := by unfold qCrit; exact div_pos (by linarith) (by linarith)
  -- Split each cube integral into `U_set ν` + `(U_set ν)ᶜ`:
  have hsplit : ∀ ν ∈ T.image (cubeIdxL Z_next),
      ∫⁻ z, ENNReal.ofReal ‖flatSumL (T.filter (fun P => cubeIdxL Z_next P = ν)) a (fun t => φ_next t) b_next z‖
        ∂((volume : Measure (Space (m + 1))).toSphere.prod volume) =
      (∫⁻ z in U_set ν, ENNReal.ofReal ‖flatSumL (T.filter (fun P => cubeIdxL Z_next P = ν)) a (fun t => φ_next t) b_next z‖
        ∂((volume : Measure (Space (m + 1))).toSphere.prod volume)) +
      (∫⁻ z in (U_set ν)ᶜ, ENNReal.ofReal ‖flatSumL (T.filter (fun P => cubeIdxL Z_next P = ν)) a (fun t => φ_next t) b_next z‖
        ∂((volume : Measure (Space (m + 1))).toSphere.prod volume)) := fun ν _ =>
    (lintegral_add_compl _ (hU_meas ν)).symm
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
  -- Bound the on-footprint sum via `hhold_set` + `hRS_cube` + `hhold_fin`:
  have hOn : ∑ ν ∈ T.image (cubeIdxL Z_next),
      ∫⁻ z in U_set ν, ENNReal.ofReal ‖flatSumL (T.filter (fun P => cubeIdxL Z_next P = ν)) a (fun t => φ_next t) b_next z‖
        ∂((volume : Measure (Space (m + 1))).toSphere.prod volume) ≤
      ENNReal.ofReal ((C_U * A⁻¹ * M_tot) ^ (1 / qCrit (m + 1)) * C_RS_tot * (T.card : ℝ) ^ (1 / pCrit (m + 1))) := by
    have hcont_flat : ∀ ν, Continuous (flatSumL (T.filter (fun P => cubeIdxL Z_next P = ν)) a (fun t => φ_next t) b_next) := by
      intro ν
      have haux : ∀ S : Finset (Param (m + 1)), (∀ P ∈ S, Continuous (b_next P)) →
          Continuous (flatSumL S a (fun t => φ_next t) b_next) := by
        intro S; induction S using Finset.induction_on with
        | empty => intro _; exact continuous_const
        | @insert P S hP ih =>
          intro hS
          rw [show flatSumL (insert P S) a (fun t => φ_next t) b_next =
              fun z => a P * (b_next P (z.1 : Space (m + 1)) * φ_next (z.2 - piProj (z.1 : Space (m + 1)) P)) +
                flatSumL S a (fun t => φ_next t) b_next z from funext fun z => Finset.sum_insert hP]
          exact (continuous_const.mul (((hS P (Finset.mem_insert_self _ _)).comp
            (continuous_subtypeVal.comp continuous_fst)).mul (φ_next.continuous.comp
              (continuous_snd.sub (continuous_const.add (continuous_const.inner (continuous_subtypeVal.comp continuous_fst))))))).add
            (ih fun P' hP' => hS P' (Finset.mem_insert_of_mem hP'))
      exact haux _ fun P hP => hb_cont P (Finset.mem_filter.mp hP).1
    have hper : ∀ ν ∈ T.image (cubeIdxL Z_next),
        ∫⁻ z in U_set ν, ENNReal.ofReal ‖flatSumL (T.filter (fun P => cubeIdxL Z_next P = ν)) a (fun t => φ_next t) b_next z‖
          ∂((volume : Measure (Space (m + 1))).toSphere.prod volume) ≤
        ENNReal.ofReal C_RS_tot *
          ((((volume : Measure (Space (m + 1))).toSphere.prod volume) (U_set ν)) ^ (1 / qCrit (m + 1)) *
            (ENNReal.ofReal ((T.filter (fun P => cubeIdxL Z_next P = ν)).card : ℝ)) ^ (1 / pCrit (m + 1))) := by
      intro ν hν
      refine (hhold_set (hU_meas ν) (hcont_flat ν).aestronglyMeasurable).trans ?_
      refine (mul_le_mul_right (hRS_cube ν hν) _).trans (le_of_eq ?_)
      rw [ENNReal.ofReal_mul hCRS, ENNReal.ofReal_rpow_of_nonneg (Nat.cast_nonneg _) (by positivity)]
      ring
    refine (Finset.sum_le_sum hper).trans ?_
    rw [← Finset.mul_sum]
    have hfin := hhold_fin (T.image (cubeIdxL Z_next))
      (fun ν => ((volume : Measure (Space (m + 1))).toSphere.prod volume) (U_set ν))
      (fun ν => ENNReal.ofReal ((T.filter (fun P => cubeIdxL Z_next P = ν)).card : ℝ))
    have hsum_card : ∑ ν ∈ T.image (cubeIdxL Z_next),
        ENNReal.ofReal ((T.filter (fun P => cubeIdxL Z_next P = ν)).card : ℝ) = ENNReal.ofReal (T.card : ℝ) := by
      rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => Nat.cast_nonneg _]
      congr 1
      have h1 : ∑ ν ∈ T.image (cubeIdxL Z_next), (T.filter (fun P => cubeIdxL Z_next P = ν)).card = T.card := by
        rw [← Finset.card_biUnion (fun ν₁ _ ν₂ _ hne => Finset.disjoint_filter.mpr fun P _ h1 h2 => hne (h1.symm.trans h2))]
        congr 1; ext P; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_image]
        constructor
        · rintro ⟨_, _, hPT, _⟩; exact hPT
        · intro hPT; exact ⟨cubeIdxL Z_next P, ⟨P, hPT, rfl⟩, hPT, rfl⟩
      exact_mod_cast h1
    refine (mul_le_mul_right hfin _).trans ?_
    rw [hsum_card]
    refine (mul_le_mul_right (mul_le_mul_left (ENNReal.rpow_le_rpow hU_sum (by positivity)) _) _).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
      ENNReal.ofReal_rpow_of_nonneg (Nat.cast_nonneg _) (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hCRS]
    congr 1; ring
  refine (add_le_add hOn hOff).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]

end

end LocalIterAssembleHD
end

section
open Finset MeasureTheory Set Classical Filter FourierTransform ZeroLossLocalSmoothing ZeroLossLocalSmoothing.Proofs
open scoped ENNReal ContDiff RealInnerProductSpace FourierTransform SchwartzMap

namespace LocalIterWireHD

noncomputable section

/-! ### Local definitions matching all 17 verified HD building blocks -/

private def profileW (d : ℕ) (χ : ℝ → ℂ) (t : ℝ) : ℂ :=
  ePhase (-((d : ℝ) - 1) / 8) * ∫ ρ in Set.Ioi (0 : ℝ), χ ρ * ePhase (ρ * t)

private def cubeIdxW {d : ℕ} (X : ℝ) (P : Param d) : (Fin d → ℤ) × ℤ :=
  (fun i => ⌊P.1 i / X⌋, ⌊P.2 / X⌋)

private def cubeAnchorW {d : ℕ} (Z : ℝ) (ν : (Fin d → ℤ) × ℤ) : Param d :=
  (WithLp.toLp 2 (fun i : Fin d => (ν.1 i : ℝ) * Z), (ν.2 : ℝ) * Z)

private def chartLW {d : ℕ} (D : ℝ) (θ : Space d) (P : Param d) : Param d :=
  ((1 / D) • orthProj θ P.1 + ((1 / D ^ 2) * inner ℝ P.1 θ) • θ, piProj θ P)

private def euclidNormW {d : ℕ} (P : Param d) : ℝ :=
  Real.sqrt (‖P.1‖ ^ 2 + P.2 ^ 2)

private def consSpaceW (m : ℕ) (p : ℝ × Space m) : Space (m + 1) :=
  WithLp.toLp 2 (Fin.cases p.1 (fun j => p.2.ofLp j))

private def capOmegaUW {m : ℕ} (D : ℝ) (U : Space (m + 1) ≃ₗᵢ[ℝ] Space (m + 1)) (v : Space m) :
    Space (m + 1) :=
  U (consSpaceW m (Real.sqrt (1 - ‖v‖ ^ 2 / D ^ 2), (1 / D) • v))

private def flatSumW {d : ℕ} (S : Finset (Param d)) (a : Param d → ℂ)
    (φ : ℝ → ℂ) (b : Param d → Space d → ℂ)
    (z : Metric.sphere (0 : Space d) 1 × ℝ) : ℂ :=
  ∑ P ∈ S, a P * (b P (z.1 : Space d) * φ (z.2 - piProj (z.1 : Space d) P))

private def fourier1W (f : ℝ → ℂ) (ρ : ℝ) : ℂ :=
  ∫ t : ℝ, f t * ePhase (-(t * ρ))

private def maskRegW {d : ℕ} (Cb : ℕ → ℝ) (D : ℝ) (β : Param d → Space d → ℂ) : Prop :=
  ∀ P : Param d, ContDiff ℝ (∞ : WithTop ℕ∞) (β P) ∧
    ∀ (j : ℕ) (u : Space d), ‖iteratedFDeriv ℝ j (β P) u‖ ≤ Cb j * D ^ j

private def maskProdW {d : ℕ} (M : ℕ → Param d → Space d → ℂ) : ℕ → Param d → Space d → ℂ
  | 0, _, _ => 1
  | j + 1, P, u => maskProdW M j P u * M j P u

private def isWaveLayerW {d : ℕ} (C_cap : ℕ → ℝ) (D δ : ℝ)
    (M : Param d → Space d → ℂ) : Prop :=
  ∃ (Θ : Finset (Space d)) (ψ : Space d → Space d → ℝ)
    (Γ : Space d → SchwartzMap (Space d × ℝ) ℂ),
    IsMaximalSeparated (1 / D) Θ ∧
    (∀ θ ∈ Θ, ContDiff ℝ (∞ : WithTop ℕ∞) (ψ θ)) ∧
    (∀ θ ∈ Θ, ∀ u, 0 ≤ ψ θ u) ∧
    (∀ θ ∈ Θ, ∀ u, ψ θ u ≠ 0 → ‖u - θ‖ ≤ 2 / D) ∧
    (∀ u, ∑ θ ∈ Θ, ψ θ u ≤ 1) ∧
    (∀ u ∈ unitSphere d, ∑ θ ∈ Θ, ψ θ u = 1) ∧
    (∀ m : ℕ, ∀ u : Space d,
      ∑ θ ∈ Θ, ‖iteratedFDeriv ℝ m (ψ θ) u‖ ≤ C_cap m * D ^ m) ∧
    (∀ θ ∈ Θ, ∀ w, ‖Γ θ w‖ ≤ 1) ∧
    (∀ θ ∈ Θ, ∀ ξ : Space d, ∀ τ : ℝ,
      (∫ w : Space d × ℝ, Γ θ w * ePhase (-(inner ℝ w.1 ξ + w.2 * τ))) ≠ 0 →
        ‖ξ‖ ≤ δ ∧ |τ| ≤ δ) ∧
    (∀ P u, M P u = ∑ θ ∈ Θ, (ψ θ u : ℂ) * Γ θ (chartLW D θ P))

private def scaleZNatW (d B_nat V_nat : ℕ) : ℕ → ℕ
  | 0 => 1
  | i + 1 =>
    let D := (V_nat * scaleZNatW d B_nat V_nat i) ^ (1000 * (d + 1))
    let X := (V_nat * D) ^ B_nat
    let T := (100 * (d + 1) * X) ^ 2
    1000 * D ^ 2 * T * V_nat

private def scaleDNatW (d B_nat V_nat : ℕ) : ℕ → ℕ
  | 0 => 1
  | i + 1 => (V_nat * scaleZNatW d B_nat V_nat i) ^ (1000 * (d + 1))

private def scaleXNatW (d B_nat V_nat : ℕ) : ℕ → ℕ
  | 0 => 1
  | i + 1 => (V_nat * scaleDNatW d B_nat V_nat (i + 1)) ^ B_nat

private lemma scaleZNatW_succ_eq (d B_nat V_nat i : ℕ) :
    scaleZNatW d B_nat V_nat (i + 1) =
      1000 * scaleDNatW d B_nat V_nat (i + 1) ^ 2 *
        (100 * (d + 1) * scaleXNatW d B_nat V_nat (i + 1)) ^ 2 * V_nat := rfl

private lemma scaleZNatW_succ_cast (d B_nat V_nat i : ℕ) :
    (scaleZNatW d B_nat V_nat (i + 1) : ℝ) =
      1000 * (scaleDNatW d B_nat V_nat (i + 1) : ℝ) ^ 2 *
        (100 * ((d + 1 : ℕ) : ℝ) * (scaleXNatW d B_nat V_nat (i + 1) : ℝ)) ^ 2 * (V_nat : ℝ) := by
  rw [scaleZNatW_succ_eq]; push_cast; ring

private def cL1SeqW (m : ℕ) (vol_S I_φp C_U C_H C_RS K_log : ℝ) : ℕ → ℝ
  | 0 => 1 + vol_S * I_φp
  | j + 1 =>
    (C_U * C_H * (10 * 13 ^ (m + 1) * cL1SeqW m vol_S I_φp C_U C_H C_RS K_log j + 10 * 10 ^ (m + 1)) ^ 2) ^
      (1 / qCrit (m + 1)) * (C_RS * K_log) + 1

/-! ### 1. Profile Pair Construction `(φ_0, φ_prev)` from `χ` -/

private lemma fourierInv_1dW (g : ℝ → ℂ) (t : ℝ) :
    𝓕⁻ g t = ∫ ρ : ℝ, g ρ * ePhase (t * ρ) := by
  simp only [Real.fourierInv_eq, Circle.smul_def, smul_eq_mul, Real.fourierChar_apply, ePhase]
  refine integral_congr_ae (Eventually.of_forall fun ρ => ?_)
  dsimp only; rw [mul_comm]; congr 2
  simp only [RCLike.inner_apply, conj_trivial]; push_cast; ring

private lemma fourier_1dW (f : ℝ → ℂ) (ρ : ℝ) :
    𝓕 f ρ = fourier1W f ρ := by
  simp only [Real.fourier_eq, Circle.smul_def, smul_eq_mul, Real.fourierChar_apply, ePhase, fourier1W]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  dsimp only; rw [mul_comm]; congr 2
  simp only [RCLike.inner_apply, conj_trivial]; push_cast; ring

private lemma exists_profile_pair_hd (m : ℕ) (χ : ℝ → ℂ)
    (hχ1 : ContDiff ℝ (∞ : WithTop ℕ∞) χ) (hχ2 : HasCompactSupport χ)
    (hχ3 : tsupport χ ⊆ Set.Ioi (0 : ℝ)) :
    ∃ (c_in C_out : ℝ) (φ_0 φ_prev : SchwartzMap ℝ ℂ),
      0 < c_in ∧ c_in < C_out ∧
      (∀ t : ℝ, φ_0 t = profileW (m + 1) χ t) ∧
      HasCompactSupport (fun ρ => fourier1W (fun t => φ_0 t) ρ) ∧
      (∀ ρ : ℝ, fourier1W (fun t => φ_0 t) ρ ≠ 0 → c_in ≤ |ρ| ∧ |ρ| ≤ C_out) ∧
      HasCompactSupport (fun ρ => fourier1W (fun t => φ_prev t) ρ) ∧
      (0 : ℝ) ∉ tsupport (fun ρ => fourier1W (fun t => φ_prev t) ρ) ∧
      (∀ δ : ℝ, 0 < δ → δ ≤ c_in / 4 →
        ∀ ρ η : ℝ, fourier1W (fun t => φ_0 t) ρ ≠ 0 → |η| ≤ δ →
          fourier1W (fun t => φ_prev t) (ρ - η) = 1) := by
  -- Step 1: find `0 < c_in < C_out` with `tsupport χ ⊆ [c_in, C_out]`.
  obtain ⟨c_in, C_out, hcin_pos, hcc, hsupp_Icc⟩ :
      ∃ c_in C_out : ℝ, 0 < c_in ∧ c_in < C_out ∧ tsupport χ ⊆ Set.Icc c_in C_out := by
    by_cases hne : (tsupport χ).Nonempty
    · obtain ⟨ρ_min, hmin_mem, hmin⟩ := hχ2.exists_isMinOn hne continuousOn_id
      obtain ⟨ρ_max, hmax_mem, hmax⟩ := hχ2.exists_isMaxOn hne continuousOn_id
      have hpos : 0 < ρ_min := hχ3 hmin_mem
      refine ⟨ρ_min, max (ρ_min + 1) ρ_max, hpos, lt_of_lt_of_le (by linarith) (le_max_left _ _), ?_⟩
      intro ρ hρ
      exact ⟨hmin hρ, (hmax hρ).trans (le_max_right _ _)⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      exact ⟨1, 2, zero_lt_one, by norm_num, by rw [hne]; exact Set.empty_subset _⟩
  -- Step 2: define `φ_0 := ePhase (-(m : ℝ) / 8) • 𝓕⁻ g_χ`.
  let g_χ : SchwartzMap ℝ ℂ := hχ2.toSchwartzMap hχ1
  let c_ph : ℂ := ePhase (-(((m + 1 : ℕ) : ℝ) - 1) / 8)
  let φ_0 : SchwartzMap ℝ ℂ := c_ph • (𝓕⁻ g_χ)
  have hφ0_eq : ∀ t : ℝ, φ_0 t = profileW (m + 1) χ t := fun t => by
    change c_ph * (𝓕⁻ g_χ : SchwartzMap ℝ ℂ) t = profileW (m + 1) χ t
    rw [congrFun (SchwartzMap.fourierInv_coe g_χ) t, fourierInv_1dW]
    have e2 : (∫ ρ in Set.Ioi (0 : ℝ), χ ρ * ePhase (ρ * t)) = ∫ ρ : ℝ, χ ρ * ePhase (ρ * t) := by
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun ρ hρ => ?_
      have h0 : χ ρ = 0 := by by_contra hne; exact hρ (hχ3 (subset_tsupport χ hne))
      rw [h0, zero_mul]
    unfold profileW; rw [e2]
    apply congrArg (c_ph * ·)
    refine integral_congr_ae (Eventually.of_forall fun ρ => ?_)
    have hg_eq : g_χ ρ = χ ρ := rfl
    dsimp only; rw [hg_eq, mul_comm t ρ]
  have hFφ0 : ∀ ρ : ℝ, fourier1W (fun t => φ_0 t) ρ = c_ph * χ ρ := fun ρ => by
    rw [← fourier_1dW]
    have h1 : 𝓕 (fun t => φ_0 t) ρ = (𝓕 φ_0 : SchwartzMap ℝ ℂ) ρ :=
      (congrFun (SchwartzMap.fourier_coe φ_0) ρ).symm
    rw [h1]
    have h2 : 𝓕 φ_0 = c_ph • 𝓕 (𝓕⁻ g_χ) := by
      dsimp only [φ_0]; exact map_smul _ c_ph (𝓕⁻ g_χ)
    rw [h2, fourier_fourierInv_eq]; rfl
  -- Step 3: construct `φ_prev` via a `ContDiffBump` centered at `(c_in + C_out) / 2`.
  let c_mid : ℝ := (c_in + C_out) / 2
  let r_in : ℝ := (C_out - c_in) / 2 + c_in / 4
  let r_out : ℝ := (C_out - c_in) / 2 + c_in / 2
  let b_bump : ContDiffBump c_mid := ⟨r_in, r_out, by dsimp only [r_in]; linarith, by dsimp only [r_in, r_out]; linarith⟩
  let χ_prev : ℝ → ℂ := fun ρ => ((b_bump ρ : ℝ) : ℂ)
  have hχp_cd : ContDiff ℝ (∞ : WithTop ℕ∞) χ_prev := Complex.ofRealLI.contDiff.comp b_bump.contDiff
  have hχp_cs : HasCompactSupport χ_prev := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall c_mid r_out) fun ρ hρ => ?_
    have hbne : b_bump ρ ≠ 0 := by
      intro h0; exact hρ (by simp [χ_prev, h0])
    have hmem : ρ ∈ Function.support b_bump := hbne
    rw [b_bump.support_eq] at hmem
    exact Metric.ball_subset_closedBall hmem
  let g_prev : SchwartzMap ℝ ℂ := hχp_cs.toSchwartzMap hχp_cd
  let φ_prev : SchwartzMap ℝ ℂ := 𝓕⁻ g_prev
  have hFφp : ∀ ρ : ℝ, fourier1W (fun t => φ_prev t) ρ = χ_prev ρ := fun ρ => by
    rw [← fourier_1dW]
    have h1 : 𝓕 (fun t => φ_prev t) ρ = (𝓕 φ_prev : SchwartzMap ℝ ℂ) ρ :=
      (congrFun (SchwartzMap.fourier_coe φ_prev) ρ).symm
    rw [h1]; dsimp only [φ_prev]; rw [fourier_fourierInv_eq]; rfl
  refine ⟨c_in, C_out, φ_0, φ_prev, hcin_pos, hcc, hφ0_eq, ?_, ?_, ?_, ?_, ?_⟩
  · have heq : (fun ρ => fourier1W (fun t => φ_0 t) ρ) = fun ρ => c_ph * χ ρ := funext hFφ0
    rw [heq]; exact hχ2.mul_left
  · intro ρ hne
    rw [hFφ0] at hne
    have hχne : χ ρ ≠ 0 := right_ne_zero_of_mul hne
    have hmem := hsupp_Icc (subset_tsupport χ hχne)
    rw [abs_of_pos (lt_of_lt_of_le hcin_pos hmem.1)]
    exact hmem
  · have heq : (fun ρ => fourier1W (fun t => φ_prev t) ρ) = χ_prev := funext hFφp
    rw [heq]; exact hχp_cs
  · have heq : (fun ρ => fourier1W (fun t => φ_prev t) ρ) = χ_prev := funext hFφp
    rw [heq]
    intro h0
    have hsub : tsupport χ_prev ⊆ Metric.closedBall c_mid r_out :=
      closure_minimal (fun ρ hρ => Metric.ball_subset_closedBall (by
        rw [← b_bump.support_eq]; intro hb0; exact hρ (by simp [χ_prev, hb0]))) Metric.isClosed_closedBall
    have hmem := hsub h0
    rw [Metric.mem_closedBall, Real.dist_eq, zero_sub, abs_neg, abs_of_pos (by dsimp only [c_mid]; linarith)] at hmem
    dsimp only [c_mid, r_out] at hmem; linarith
  · intro δ _ hδ ρ η hne hη
    rw [hFφ0] at hne
    have hχne : χ ρ ≠ 0 := right_ne_zero_of_mul hne
    have hmem := hsupp_Icc (subset_tsupport χ hχne)
    rw [hFφp]; dsimp only [χ_prev]
    have hball : ρ - η ∈ Metric.closedBall c_mid r_in := by
      rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
      have hηb := abs_le.mp hη
      dsimp only [c_mid, r_in]
      constructor <;> linarith [hmem.1, hmem.2]
    rw [b_bump.one_of_mem_closedBall hball]; simp

/-! ### 2. Sphere Packing Card Bound, Cap Measure Bound, 1D Schwartz Tail, and Young `L^1` -/

private lemma sep_sphere_card_le_hd {m : ℕ} {D : ℝ} (hD : 10 ≤ D)
    {Θ : Finset (Space (m + 1))} (hΘ : IsMaximalSeparated (1 / D) Θ) :
    (Θ.card : ℝ) ≤ 10 ^ (m + 1) * D ^ m := by
  have hDpos : 0 < D := by linarith
  let r : ℝ := 1 / (2 * D)
  have hr_pos : 0 < r := by positivity
  have hr_le : r ≤ 1 / 20 := by
    dsimp only [r]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hdisj : (Θ : Set (Space (m + 1))).PairwiseDisjoint (fun θ => Metric.ball θ r) := by
    intro θ₁ hθ₁ θ₂ hθ₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro x hx₁ hx₂
    rw [Metric.mem_ball, dist_eq_norm] at hx₁ hx₂
    have hsep := hΘ.2.1 θ₁ hθ₁ θ₂ hθ₂ hne
    have htri : ‖θ₁ - θ₂‖ ≤ ‖x - θ₁‖ + ‖x - θ₂‖ := by
      have : θ₁ - θ₂ = -(x - θ₁) + (x - θ₂) := by abel
      rw [this]; exact (norm_add_le _ _).trans (by rw [norm_neg])
    have h2r : r + r = 1 / D := by dsimp only [r]; field_simp [hDpos.ne']; ring
    linarith
  have hsub : (⋃ θ ∈ Θ, Metric.ball θ r) ⊆ Metric.ball (0 : Space (m + 1)) (1 + r) \ Metric.ball (0 : Space (m + 1)) (1 - r) := by
    intro x hx
    simp only [Set.mem_iUnion] at hx
    rcases hx with ⟨θ, hθ, hxθ⟩
    rw [Metric.mem_ball, dist_eq_norm] at hxθ
    have hθ1 : ‖θ‖ = 1 := by simpa [unitSphere] using hΘ.1 θ hθ
    rw [Set.mem_sdiff, Metric.mem_ball, Metric.mem_ball, dist_zero_right]
    refine ⟨?_, ?_⟩
    · have : ‖x‖ ≤ ‖x - θ‖ + ‖θ‖ := by simpa using norm_sub_le (x - θ) (-θ)
      linarith
    · push Not
      have : ‖θ‖ ≤ ‖x‖ + ‖x - θ‖ := by
        have h1 : θ = x - (x - θ) := by abel
        calc ‖θ‖ = ‖x - (x - θ)‖ := congrArg norm h1
          _ ≤ ‖x‖ + ‖x - θ‖ := norm_sub_le _ _
      linarith
  have hmeas_u : ∑ θ ∈ Θ, (volume : Measure (Space (m + 1))) (Metric.ball θ r) ≤
      (volume : Measure (Space (m + 1))) (Metric.ball (0 : Space (m + 1)) (1 + r) \ Metric.ball (0 : Space (m + 1)) (1 - r)) := by
    rw [← measure_biUnion_finset hdisj (fun _ _ => measurableSet_ball)]
    exact measure_mono hsub
  have hfin : Module.finrank ℝ (Space (m + 1)) = m + 1 := by simp
  have hball_eq : ∀ (x : Space (m + 1)) {ρ : ℝ}, 0 < ρ →
      (volume : Measure (Space (m + 1))) (Metric.ball x ρ) =
        ENNReal.ofReal (ρ ^ (m + 1)) * (volume : Measure (Space (m + 1))) (Metric.ball 0 1) := by
    intro x ρ hρ; rw [Measure.addHaar_ball_of_pos volume x hρ, hfin]
  have hvol_pos : (0 : ℝ≥0∞) < (volume : Measure (Space (m + 1))) (Metric.ball 0 1) :=
    Metric.measure_ball_pos volume 0 zero_lt_one
  have hvol_lt_top : (volume : Measure (Space (m + 1))) (Metric.ball 0 1) < ⊤ := measure_ball_lt_top
  have hdiff_eq : (volume : Measure (Space (m + 1))) (Metric.ball (0 : Space (m + 1)) (1 + r) \ Metric.ball (0 : Space (m + 1)) (1 - r)) =
      ENNReal.ofReal ((1 + r) ^ (m + 1) - (1 - r) ^ (m + 1)) * (volume : Measure (Space (m + 1))) (Metric.ball 0 1) := by
    have hb1 := hball_eq 0 (show (0 : ℝ) < 1 + r by linarith)
    have hb2 := hball_eq 0 (show (0 : ℝ) < 1 - r by linarith)
    rw [measure_sdiff (Metric.ball_subset_ball (by linarith)) measurableSet_ball.nullMeasurableSet measure_ball_lt_top.ne,
      hb1, hb2, ← ENNReal.sub_mul (fun _ _ => hvol_lt_top.ne),
      ← ENNReal.ofReal_sub _ (pow_nonneg (by linarith) _)]
  simp_rw [hball_eq _ hr_pos] at hmeas_u
  rw [hdiff_eq, Finset.sum_const, nsmul_eq_mul, ← mul_assoc] at hmeas_u
  have hle_enn : (Θ.card : ℝ≥0∞) * ENNReal.ofReal (r ^ (m + 1)) ≤ ENNReal.ofReal ((1 + r) ^ (m + 1) - (1 - r) ^ (m + 1)) :=
    (ENNReal.mul_le_mul_iff_left hvol_pos.ne' hvol_lt_top.ne).mp hmeas_u
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at hle_enn
  have hsub_nn : 0 ≤ (1 + r) ^ (m + 1) - (1 - r) ^ (m + 1) := by
    have : (1 - r) ^ (m + 1) ≤ (1 + r) ^ (m + 1) := pow_le_pow_left₀ (by linarith) (by linarith) _
    linarith
  have hle_real : (Θ.card : ℝ) * r ^ (m + 1) ≤ (1 + r) ^ (m + 1) - (1 - r) ^ (m + 1) :=
    (ENNReal.ofReal_le_ofReal_iff hsub_nn).mp hle_enn
  have hdiff_bd : (1 + r) ^ (m + 1) - (1 - r) ^ (m + 1) ≤ 2 * r * ((m + 1 : ℕ) : ℝ) * 2 ^ m := by
    have hgeom : (1 + r) ^ (m + 1) - (1 - r) ^ (m + 1) =
        ((1 + r) - (1 - r)) * ∑ j ∈ Finset.range (m + 1), (1 + r) ^ j * (1 - r) ^ (m - j) := by
      have := geom_sum₂_mul (1 + r) (1 - r) (m + 1)
      rw [mul_comm] at this
      rw [← this]; congr 1
    rw [hgeom, show (1 + r) - (1 - r) = 2 * r by ring]
    have hsum_le : ∑ j ∈ Finset.range (m + 1), (1 + r) ^ j * (1 - r) ^ (m - j) ≤ ((m + 1 : ℕ) : ℝ) * 2 ^ m := by
      calc ∑ j ∈ Finset.range (m + 1), (1 + r) ^ j * (1 - r) ^ (m - j)
          ≤ ∑ _j ∈ Finset.range (m + 1), (2 : ℝ) ^ m := Finset.sum_le_sum fun j hj => by
            have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
            have h1 : (1 + r) ^ j ≤ (2 : ℝ) ^ j := pow_le_pow_left₀ (by linarith) (by linarith) j
            have h2 : (1 - r) ^ (m - j) ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
            have h3 : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hjm
            nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ 1 + r) j, pow_nonneg (by linarith : (0 : ℝ) ≤ 1 - r) (m - j)]
        _ = ((m + 1 : ℕ) : ℝ) * 2 ^ m := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    calc 2 * r * ∑ j ∈ Finset.range (m + 1), (1 + r) ^ j * (1 - r) ^ (m - j)
        ≤ 2 * r * (((m + 1 : ℕ) : ℝ) * 2 ^ m) := mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = 2 * r * ((m + 1 : ℕ) : ℝ) * 2 ^ m := by ring
  have hcard_le1 : (Θ.card : ℝ) ≤ 2 * ((m + 1 : ℕ) : ℝ) * 4 ^ m * D ^ m := by
    have hr_pow : r ^ (m + 1) = r * (2 * D)⁻¹ ^ m := by
      rw [pow_succ']; dsimp only [r]; rw [one_div]
    rw [hr_pow] at hle_real
    have hcancel : (Θ.card : ℝ) * (2 * D)⁻¹ ^ m ≤ 2 * ((m + 1 : ℕ) : ℝ) * 2 ^ m := by
      have h1 : (Θ.card : ℝ) * (r * (2 * D)⁻¹ ^ m) ≤ 2 * r * ((m + 1 : ℕ) : ℝ) * 2 ^ m := hle_real.trans hdiff_bd
      nlinarith
    have hmul := mul_le_mul_of_nonneg_right hcancel (by positivity : (0 : ℝ) ≤ (2 * D) ^ m)
    have hinv : (2 * D)⁻¹ ^ m * (2 * D) ^ m = 1 := by rw [← mul_pow, inv_mul_cancel₀ (by positivity), one_pow]
    calc (Θ.card : ℝ) = (Θ.card : ℝ) * (2 * D)⁻¹ ^ m * (2 * D) ^ m := by rw [mul_assoc, hinv, mul_one]
      _ ≤ 2 * ((m + 1 : ℕ) : ℝ) * 2 ^ m * (2 * D) ^ m := hmul
      _ = 2 * ((m + 1 : ℕ) : ℝ) * (2 * 2) ^ m * D ^ m := by rw [mul_pow, mul_pow]; ring
      _ = 2 * ((m + 1 : ℕ) : ℝ) * 4 ^ m * D ^ m := by norm_num
  have hcoeff : 2 * ((m + 1 : ℕ) : ℝ) * 4 ^ m ≤ 10 ^ (m + 1) := by
    have hm2 : ((m + 1 : ℕ) : ℝ) ≤ 2 ^ (m + 1) := by
      have hnat : m + 1 ≤ 2 ^ (m + 1) := Nat.le_of_lt (Nat.lt_two_pow_self)
      exact_mod_cast hnat
    calc 2 * ((m + 1 : ℕ) : ℝ) * 4 ^ m
        ≤ 2 * (2 ^ (m + 1)) * 4 ^ m := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm2 (by norm_num)) (by positivity)
      _ = 4 * (2 * 4) ^ m := by rw [pow_succ, mul_pow]; ring
      _ = 4 * 8 ^ m := by norm_num
      _ ≤ 10 * 10 ^ m := mul_le_mul (by norm_num) (pow_le_pow_left₀ (by norm_num) (by norm_num) m) (by positivity) (by norm_num)
      _ = 10 ^ (m + 1) := by rw [pow_succ']
  exact hcard_le1.trans (mul_le_mul_of_nonneg_right hcoeff (by positivity))

private lemma cap_meas_from_lintegral_hd {m : ℕ}
    (hrot : ∀ θ ∈ unitSphere (m + 1), ∃ U : Space (m + 1) ≃ₗᵢ[ℝ] Space (m + 1),
      U (EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ)) = θ)
    (hcap_int : ∀ {D : ℝ}, 10 ≤ D → ∀ (U : Space (m + 1) ≃ₗᵢ[ℝ] Space (m + 1)) (θ : Space (m + 1)),
      U (EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ)) = θ →
      ∀ (f : Space (m + 1) → ℝ≥0∞), Measurable f →
      (∀ u : Space (m + 1), ‖u‖ = 1 → f u ≠ 0 → ‖u - θ‖ ≤ 2 / D) →
      (∫⁻ u : Metric.sphere (0 : Space (m + 1)) 1, f (u : Space (m + 1))
          ∂(volume : Measure (Space (m + 1))).toSphere) =
        ENNReal.ofReal (1 / D ^ m) *
          ∫⁻ v in {v : Space m | ‖v‖ < 3},
            f (capOmegaUW D U v) * ENNReal.ofReal (1 / Real.sqrt (1 - ‖v‖ ^ 2 / D ^ 2)))
    {D : ℝ} (hD : 10 ≤ D) (θ : Space (m + 1)) (hθ : θ ∈ unitSphere (m + 1)) :
    (volume : Measure (Space (m + 1))).toSphere {u : Metric.sphere (0 : Space (m + 1)) 1 | ‖(u : Space (m + 1)) - θ‖ ≤ 2 / D} ≤
      ENNReal.ofReal (2 * volume.real (Metric.ball (0 : Space m) 3) / D ^ m) := by
  obtain ⟨U, hU⟩ := hrot θ hθ
  let S : Set (Space (m + 1)) := {u : Space (m + 1) | ‖u - θ‖ ≤ 2 / D}
  have hSm : MeasurableSet S := (isClosed_le (continuous_id.sub continuous_const).norm continuous_const).measurableSet
  let f : Space (m + 1) → ℝ≥0∞ := S.indicator (fun _ => 1)
  have hfm : Measurable f := measurable_const.indicator hSm
  have hfsupp : ∀ u : Space (m + 1), ‖u‖ = 1 → f u ≠ 0 → ‖u - θ‖ ≤ 2 / D := fun u _ hne => by
    by_contra hnot; exact hne (Set.indicator_of_notMem hnot _)
  have hlhs : (volume : Measure (Space (m + 1))).toSphere {u : Metric.sphere (0 : Space (m + 1)) 1 | ‖(u : Space (m + 1)) - θ‖ ≤ 2 / D} =
      ∫⁻ u : Metric.sphere (0 : Space (m + 1)) 1, f (u : Space (m + 1)) ∂(volume : Measure (Space (m + 1))).toSphere := by
    have hsm' : MeasurableSet {u : Metric.sphere (0 : Space (m + 1)) 1 | ‖(u : Space (m + 1)) - θ‖ ≤ 2 / D} :=
      (isClosed_le (continuous_subtypeVal.sub continuous_const).norm continuous_const).measurableSet
    rw [← lintegral_indicator_one hsm']
    refine lintegral_congr fun u => ?_
    by_cases hu : ‖(u : Space (m + 1)) - θ‖ ≤ 2 / D
    · simp [f, S, hu]
    · simp [f, S, hu]
  rw [hlhs, hcap_int hD U θ hU f hfm hfsupp]
  have hpt : ∀ v ∈ {v : Space m | ‖v‖ < 3},
      f (capOmegaUW D U v) * ENNReal.ofReal (1 / Real.sqrt (1 - ‖v‖ ^ 2 / D ^ 2)) ≤ ENNReal.ofReal 2 := by
    intro v hv
    have hf1 : f (capOmegaUW D U v) ≤ 1 := by
      by_cases h : capOmegaUW D U v ∈ S <;> simp [f, h]
    have hjac : 1 / Real.sqrt (1 - ‖v‖ ^ 2 / D ^ 2) ≤ 2 := by
      have hv2 : ‖v‖ ^ 2 ≤ 9 := by nlinarith [norm_nonneg v, show ‖v‖ < 3 from hv]
      have hdiv : ‖v‖ ^ 2 / D ^ 2 ≤ 9 / 100 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
      have hsq : (1 / 2 : ℝ) ≤ Real.sqrt (1 - ‖v‖ ^ 2 / D ^ 2) := by
        calc (1 / 2 : ℝ) = Real.sqrt (1 / 4) := by rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
          _ ≤ Real.sqrt (1 - ‖v‖ ^ 2 / D ^ 2) := Real.sqrt_le_sqrt (by linarith)
      rw [div_le_iff₀ (by linarith)]; linarith
    calc f (capOmegaUW D U v) * ENNReal.ofReal (1 / Real.sqrt (1 - ‖v‖ ^ 2 / D ^ 2))
        ≤ 1 * ENNReal.ofReal 2 := mul_le_mul hf1 (ENNReal.ofReal_le_ofReal hjac) zero_le zero_le_one
      _ = ENNReal.ofReal 2 := one_mul _
  have hball_eq : {v : Space m | ‖v‖ < 3} = Metric.ball (0 : Space m) 3 := by
    ext v; simp [Metric.mem_ball, dist_zero_right]
  calc ENNReal.ofReal (1 / D ^ m) * ∫⁻ v in {v : Space m | ‖v‖ < 3}, f (capOmegaUW D U v) * ENNReal.ofReal (1 / Real.sqrt (1 - ‖v‖ ^ 2 / D ^ 2))
      ≤ ENNReal.ofReal (1 / D ^ m) * ∫⁻ _v in {v : Space m | ‖v‖ < 3}, ENNReal.ofReal 2 :=
        mul_le_mul_right (setLIntegral_mono' (isOpen_lt continuous_norm continuous_const).measurableSet hpt) _
    _ = ENNReal.ofReal (1 / D ^ m) * (ENNReal.ofReal 2 * volume (Metric.ball (0 : Space m) 3)) := by
        rw [setLIntegral_const, hball_eq]
    _ = ENNReal.ofReal (2 * volume.real (Metric.ball (0 : Space m) 3) / D ^ m) := by
        rw [← ENNReal.ofReal_toReal measure_ball_lt_top.ne, ← ENNReal.ofReal_mul (by norm_num),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1; dsimp only [Measure.real]; ring

private lemma schwartz_1d_tail_bound_hd (φ : SchwartzMap ℝ ℂ) (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 1 ≤ R →
      ∫ t in {t : ℝ | 50 * R ≤ |t|}, ‖φ t‖ ≤ C / R ^ N := by
  let K : ℕ := N + 2
  obtain ⟨CK, hCK⟩ := φ.decay' K 0
  let M : ℝ := max 1 CK
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let I_sq : ℝ := 1 + ∫ t : ℝ, (1 + t ^ 2)⁻¹
  have hIsq : 0 < I_sq := by
    dsimp only [I_sq]; linarith [integral_nonneg (μ := (volume : Measure ℝ)) (fun t : ℝ => inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ 1 + t ^ 2))]
  refine ⟨2 * M * I_sq, by positivity, fun R hR => ?_⟩
  have hpt : ∀ t ∈ {t : ℝ | 50 * R ≤ |t|}, ‖φ t‖ ≤ (2 * M / R ^ N) * (1 + t ^ 2)⁻¹ := by
    intro t ht
    have ht_ge : 50 * R ≤ |t| := ht
    have hK_le : |t| ^ K * ‖φ t‖ ≤ M := by
      have := hCK t; rw [Real.norm_eq_abs, norm_iteratedFDeriv_zero] at this
      exact this.trans (le_max_right _ _)
    have h1t2 : 1 + t ^ 2 ≤ 2 * |t| ^ 2 := by rw [← sq_abs t]; nlinarith [abs_nonneg t]
    have hRN : R ^ N ≤ |t| ^ N := pow_le_pow_left₀ (by linarith) (by linarith) N
    have hprod : R ^ N * (1 + t ^ 2) ≤ 2 * |t| ^ K := by
      calc R ^ N * (1 + t ^ 2) ≤ |t| ^ N * (2 * |t| ^ 2) :=
            mul_le_mul hRN h1t2 (by positivity) (by positivity)
        _ = 2 * |t| ^ K := by dsimp only [K]; rw [pow_add]; ring
    calc ‖φ t‖ = (‖φ t‖ * (R ^ N * (1 + t ^ 2))) / (R ^ N * (1 + t ^ 2)) := by
          field_simp [show R ^ N ≠ 0 by positivity, show 1 + t ^ 2 ≠ 0 by positivity]
      _ ≤ (2 * M) / (R ^ N * (1 + t ^ 2)) := by
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          calc ‖φ t‖ * (R ^ N * (1 + t ^ 2)) ≤ ‖φ t‖ * (2 * |t| ^ K) := mul_le_mul_of_nonneg_left hprod (norm_nonneg _)
            _ = 2 * (|t| ^ K * ‖φ t‖) := by ring
            _ ≤ 2 * M := by linarith
      _ = (2 * M / R ^ N) * (1 + t ^ 2)⁻¹ := by rw [div_mul_eq_div_div, div_eq_mul_inv]
  have hdom : IntegrableOn (fun t : ℝ => (2 * M / R ^ N) * (1 + t ^ 2)⁻¹) {t : ℝ | 50 * R ≤ |t|} volume :=
    (integrable_inv_one_add_sq.const_mul _).integrableOn
  refine (setIntegral_mono_on φ.integrable.norm.integrableOn hdom
    (isClosed_le continuous_const continuous_abs).measurableSet hpt).trans ?_
  rw [integral_const_mul]
  have hsub : ∫ t in {t : ℝ | 50 * R ≤ |t|}, (1 + t ^ 2)⁻¹ ≤ I_sq := by
    have h1 := setIntegral_le_integral (s := {t : ℝ | 50 * R ≤ |t|}) integrable_inv_one_add_sq
      (Eventually.of_forall fun t : ℝ => inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ 1 + t ^ 2))
    dsimp only [I_sq]; linarith
  calc 2 * M / R ^ N * ∫ t in {t : ℝ | 50 * R ≤ |t|}, (1 + t ^ 2)⁻¹
      ≤ 2 * M / R ^ N * I_sq := mul_le_mul_of_nonneg_left hsub (by positivity)
    _ = 2 * M * I_sq / R ^ N := by ring

private lemma young_l1_flatSum_hd {d : ℕ} (φ_0 φ_prev : SchwartzMap ℝ ℂ)
    (hrepro_1 : ∀ x w : ℝ, ∫ s : ℝ, φ_0 (x - s) * φ_prev (s - w) = φ_0 (x - w))
    (S : Finset (Param d)) (a : Param d → ℂ) (b : Param d → Space d → ℂ)
    (hb_cont : ∀ P ∈ S, Continuous (b P)) :
    ∫⁻ z, ENNReal.ofReal ‖flatSumW S a (fun t => φ_0 t) b z‖ ∂((volume : Measure (Space d)).toSphere.prod volume) ≤
      ENNReal.ofReal (1 + ∫ r : ℝ, ‖φ_0 r‖) *
        ∫⁻ z, ENNReal.ofReal ‖flatSumW S a (fun t => φ_prev t) b z‖ ∂((volume : Measure (Space d)).toSphere.prod volume) := by
  have hcont : ∀ (φ : SchwartzMap ℝ ℂ), Continuous (flatSumW S a (fun t => φ t) b) := fun φ => by
    have haux : ∀ T' : Finset (Param d), (∀ P ∈ T', Continuous (b P)) → Continuous (flatSumW T' a (fun t => φ t) b) := by
      intro T'; induction T' using Finset.induction_on with
      | empty => intro _; exact continuous_const
      | @insert P T' hP ih =>
        intro hT'
        rw [show flatSumW (insert P T') a (fun t => φ t) b =
            fun z => a P * (b P (z.1 : Space d) * φ (z.2 - piProj (z.1 : Space d) P)) + flatSumW T' a (fun t => φ t) b z from
          funext fun z => Finset.sum_insert hP]
        exact (continuous_const.mul (((hT' P (Finset.mem_insert_self _ _)).comp
          (continuous_subtypeVal.comp continuous_fst)).mul (φ.continuous.comp
            (continuous_snd.sub (continuous_const.add (continuous_const.inner (continuous_subtypeVal.comp continuous_fst))))))).add
          (ih fun P' hP' => hT' P' (Finset.mem_insert_of_mem hP'))
    exact haux S hb_cont
  have hmeas0 : Measurable (fun z : Metric.sphere (0 : Space d) 1 × ℝ => ENNReal.ofReal ‖flatSumW S a (fun t => φ_0 t) b z‖) :=
    (hcont φ_0).norm.measurable.ennreal_ofReal
  have hmeasp : Measurable (fun z : Metric.sphere (0 : Space d) 1 × ℝ => ENNReal.ofReal ‖flatSumW S a (fun t => φ_prev t) b z‖) :=
    (hcont φ_prev).norm.measurable.ennreal_ofReal
  rw [lintegral_prod _ hmeas0.aemeasurable, lintegral_prod _ hmeasp.aemeasurable,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun u => ?_
  -- For fixed `u : sphere`, `flatSum φ_0 (u, t) = ∫ s, φ_0 (t - s) * flatSum φ_prev (u, s)`!
  obtain ⟨M0, hM0⟩ := φ_0.decay' 0 0
  have hM0_bd : ∀ y, ‖φ_0 y‖ ≤ max 0 M0 := fun y => by
    have := hM0 y; rw [pow_zero, one_mul, norm_iteratedFDeriv_zero] at this; exact this.trans (le_max_right _ _)
  have hconv : ∀ t : ℝ, flatSumW S a (fun r => φ_0 r) b (u, t) =
      ∫ s : ℝ, φ_0 (t - s) * flatSumW S a (fun r => φ_prev r) b (u, s) := fun t => by
    have hsum_int : ∀ P ∈ S, Integrable (fun s : ℝ => φ_0 (t - s) * (a P * (b P (u : Space d) * φ_prev (s - piProj (u : Space d) P)))) volume := fun P _ => by
      refine ((φ_prev.integrable.norm.comp_sub_right _).const_mul (max 0 M0 * ‖a P * b P (u : Space d)‖)).mono'
        ((φ_0.continuous.comp (continuous_const.sub continuous_id)).mul
          (continuous_const.mul (continuous_const.mul (φ_prev.continuous.comp (continuous_id.sub continuous_const))))).aestronglyMeasurable
        (Eventually.of_forall fun s => by
          rw [norm_mul, ← mul_assoc (a P), norm_mul, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hM0_bd _) (norm_nonneg _)) (norm_nonneg _))
    have hrew : (fun s : ℝ => φ_0 (t - s) * flatSumW S a (fun r => φ_prev r) b (u, s)) =
        fun s => ∑ P ∈ S, φ_0 (t - s) * (a P * (b P (u : Space d) * φ_prev (s - piProj (u : Space d) P))) :=
      funext fun s => by dsimp only [flatSumW]; rw [Finset.mul_sum]
    rw [hrew]
    have h_isum : ∀ T' : Finset (Param d), (∀ P ∈ T', Integrable (fun s : ℝ => φ_0 (t - s) * (a P * (b P (u : Space d) * φ_prev (s - piProj (u : Space d) P)))) volume) →
        ∫ s : ℝ, ∑ P ∈ T', φ_0 (t - s) * (a P * (b P (u : Space d) * φ_prev (s - piProj (u : Space d) P))) =
        ∑ P ∈ T', ∫ s : ℝ, φ_0 (t - s) * (a P * (b P (u : Space d) * φ_prev (s - piProj (u : Space d) P))) := by
      intro T'; induction T' using Finset.induction_on with
      | empty => intro _; simp
      | @insert P T' hP ih =>
        intro hT'
        have hall : ∀ U' : Finset (Param d), (∀ P ∈ U', Integrable (fun s : ℝ => φ_0 (t - s) * (a P * (b P (u : Space d) * φ_prev (s - piProj (u : Space d) P)))) volume) →
            Integrable (fun s : ℝ => ∑ P ∈ U', φ_0 (t - s) * (a P * (b P (u : Space d) * φ_prev (s - piProj (u : Space d) P)))) volume := by
          intro U'; induction U' using Finset.induction_on with
          | empty => intro _; simp
          | @insert Q U' hQ ihU =>
            intro hU'; rw [show (fun s => ∑ P ∈ insert Q U', _) = fun s => _ + ∑ P ∈ U', _ from funext fun s => Finset.sum_insert hQ]
            exact (hU' Q (Finset.mem_insert_self _ _)).add (ihU fun P hP => hU' P (Finset.mem_insert_of_mem hP))
        rw [show (fun s => ∑ P ∈ insert P T', _) = fun s => _ + ∑ P ∈ T', _ from funext fun s => Finset.sum_insert hP,
          integral_add (hT' P (Finset.mem_insert_self _ _)) (hall T' fun Q hQ => hT' Q (Finset.mem_insert_of_mem hQ)),
          Finset.sum_insert hP, ih fun Q hQ => hT' Q (Finset.mem_insert_of_mem hQ)]
    rw [h_isum S hsum_int]; dsimp only [flatSumW]
    refine Finset.sum_congr rfl fun P _ => ?_
    have hpull : ∫ s : ℝ, φ_0 (t - s) * (a P * (b P (u : Space d) * φ_prev (s - piProj (u : Space d) P))) =
        a P * (b P (u : Space d) * ∫ s : ℝ, φ_0 (t - s) * φ_prev (s - piProj (u : Space d) P)) := by
      rw [← integral_const_mul, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun s => by ring)
    rw [hpull, hrepro_1 t (piProj (u : Space d) P)]
  have hpt_t : ∀ t : ℝ, ENNReal.ofReal ‖flatSumW S a (fun r => φ_0 r) b (u, t)‖ ≤
      ∫⁻ s : ℝ, ENNReal.ofReal (‖φ_0 (t - s)‖ * ‖flatSumW S a (fun r => φ_prev r) b (u, s)‖) := fun t => by
    rw [hconv t]
    have hle : ‖∫ s : ℝ, φ_0 (t - s) * flatSumW S a (fun r => φ_prev r) b (u, s)‖ ≤
        ∫ s : ℝ, ‖φ_0 (t - s) * flatSumW S a (fun r => φ_prev r) b (u, s)‖ :=
      norm_integral_le_integral_norm _
    have h2 : ENNReal.ofReal (∫ s : ℝ, ‖φ_0 (t - s) * flatSumW S a (fun r => φ_prev r) b (u, s)‖) ≤
        ∫⁻ s : ℝ, ENNReal.ofReal ‖φ_0 (t - s) * flatSumW S a (fun r => φ_prev r) b (u, s)‖ := by
      by_cases hint : Integrable (fun s : ℝ => ‖φ_0 (t - s) * flatSumW S a (fun r => φ_prev r) b (u, s)‖) volume
      · rw [ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ => norm_nonneg _)]
      · rw [integral_undef hint, ENNReal.ofReal_zero]; exact zero_le
    refine (ENNReal.ofReal_le_ofReal hle).trans (h2.trans (le_of_eq ?_))
    exact lintegral_congr fun s => by rw [norm_mul]
  have hmeas_ts : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (‖φ_0 (p.1 - p.2)‖ * ‖flatSumW S a (fun r => φ_prev r) b (u, p.2)‖)) :=
    ((φ_0.continuous.comp (continuous_fst.sub continuous_snd)).norm.mul
      (((hcont φ_prev).comp (continuous_const.prodMk continuous_snd)).norm)).measurable.ennreal_ofReal
  calc ∫⁻ t : ℝ, ENNReal.ofReal ‖flatSumW S a (fun r => φ_0 r) b (u, t)‖
      ≤ ∫⁻ t : ℝ, ∫⁻ s : ℝ, ENNReal.ofReal (‖φ_0 (t - s)‖ * ‖flatSumW S a (fun r => φ_prev r) b (u, s)‖) := lintegral_mono hpt_t
    _ = ∫⁻ s : ℝ, ∫⁻ t : ℝ, ENNReal.ofReal (‖φ_0 (t - s)‖ * ‖flatSumW S a (fun r => φ_prev r) b (u, s)‖) :=
        lintegral_lintegral_swap hmeas_ts.aemeasurable
    _ = ∫⁻ s : ℝ, ENNReal.ofReal (∫ r : ℝ, ‖φ_0 r‖) * ENNReal.ofReal ‖flatSumW S a (fun r => φ_prev r) b (u, s)‖ := by
        refine lintegral_congr fun s => ?_
        have heq : (fun t : ℝ => ENNReal.ofReal (‖φ_0 (t - s)‖ * ‖flatSumW S a (fun r => φ_prev r) b (u, s)‖)) =
            fun t => ENNReal.ofReal ‖φ_0 (t - s)‖ * ENNReal.ofReal ‖flatSumW S a (fun r => φ_prev r) b (u, s)‖ :=
          funext fun t => ENNReal.ofReal_mul (norm_nonneg _)
        rw [heq, lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
          lintegral_sub_right_eq_self (μ := (volume : Measure ℝ)) (fun r => ENNReal.ofReal ‖φ_0 r‖) s,
          ← ofReal_integral_eq_lintegral_ofReal φ_0.integrable.norm (Eventually.of_forall fun _ => norm_nonneg _)]
    _ = ENNReal.ofReal (∫ r : ℝ, ‖φ_0 r‖) * ∫⁻ s : ℝ, ENNReal.ofReal ‖flatSumW S a (fun r => φ_prev r) b (u, s)‖ :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (1 + ∫ r : ℝ, ‖φ_0 r‖) * ∫⁻ s : ℝ, ENNReal.ofReal ‖flatSumW S a (fun r => φ_prev r) b (u, s)‖ :=
        mul_le_mul_left (ENNReal.ofReal_le_ofReal (by linarith)) _

/-! ### 3. `mStar` Exact Recurrence & Mask Regularity Constant Table -/

private lemma mStar_recurrence_hd {m : ℕ} (hm : 3 ≤ m) {E : ℝ} (hE : 0 < E) (i : ℕ) :
    ((mStar (m + 1) E i) ^ 2 * E⁻¹) ^ (1 / qCrit (m + 1)) = mStar (m + 1) E (i + 1) := by
  have hd3 : 3 ≤ m + 1 := by omega
  have hdR : (4 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (show 4 ≤ m + 1 by omega)
  rw [mStar_closed_form hd3 hE i, mStar_closed_form hd3 hE (i + 1)]
  rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hE.le, ← Real.rpow_neg_one E,
    ← Real.rpow_add hE, ← Real.rpow_mul hE.le]
  congr 1
  unfold sDecay qCrit
  have h1 : (((m + 1 : ℕ) : ℝ) - 1) ≠ 0 := by linarith
  have h2 : (((m + 1 : ℕ) : ℝ)) ≠ 0 := by linarith
  rw [pow_succ]
  field_simp [h1, h2]
  ring

private lemma maskRegW_const_one {d : ℕ} {D : ℝ} (hD : 1 ≤ D) :
    maskRegW (d := d) (fun _ => (1 : ℝ)) D (fun (_ : Param d) (_ : Space d) => (1 : ℂ)) := by
  intro P
  refine ⟨contDiff_const, fun j u => ?_⟩
  cases j with
  | zero => simp [norm_iteratedFDeriv_zero]
  | succ j' =>
    rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero j'), Pi.zero_apply, norm_zero]
    positivity

private lemma maskRegW_one_sub {d : ℕ} {C_m : ℕ → ℝ} (_hCm : ∀ j, 0 ≤ C_m j)
    {D : ℝ} (hD : 1 ≤ D) {M : Param d → Space d → ℂ} (hM : maskRegW C_m D M) :
    maskRegW (fun j => 1 + C_m j) D (fun P u => 1 - M P u) := by
  intro P
  refine ⟨contDiff_const.sub (hM P).1, fun j u => ?_⟩
  dsimp only
  cases j with
  | zero =>
    rw [norm_iteratedFDeriv_zero, pow_zero, mul_one]
    have h0 := (hM P).2 0 u; rw [norm_iteratedFDeriv_zero, pow_zero, mul_one] at h0
    calc ‖(1 : ℂ) - M P u‖ ≤ ‖(1 : ℂ)‖ + ‖M P u‖ := norm_sub_le _ _
      _ ≤ 1 + C_m 0 := by rw [norm_one]; linarith
  | succ j' =>
    have h1 : (fun u : Space d => (1 : ℂ) - M P u) = (fun _ : Space d => (1 : ℂ)) - M P := rfl
    rw [h1, iteratedFDeriv_sub_apply (contDiff_const.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))
      ((hM P).1.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)),
      iteratedFDeriv_const_of_ne (Nat.succ_ne_zero j'), Pi.zero_apply, zero_sub, norm_neg]
    have hj := (hM P).2 (j' + 1) u
    exact hj.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

private lemma maskRegW_mono_C {d : ℕ} {C1 C2 : ℕ → ℝ} (hC : ∀ j, C1 j ≤ C2 j)
    (hC2 : ∀ j, 0 ≤ C2 j) {D1 D2 : ℝ} (hD1 : 0 ≤ D1) (hD12 : D1 ≤ D2)
    {β : Param d → Space d → ℂ} (hβ : maskRegW C1 D1 β) : maskRegW C2 D2 β := fun P =>
  ⟨(hβ P).1, fun j u => ((hβ P).2 j u).trans
    (mul_le_mul (hC j) (pow_le_pow_left₀ hD1 hD12 j) (pow_nonneg hD1 j) (hC2 j))⟩

private def maskMulTable (C1 C2 : ℕ → ℝ) (j : ℕ) : ℝ :=
  ∑ r ∈ Finset.range (j + 1), (j.choose r : ℝ) * C1 r * C2 (j - r)

private def maskIterTable (C_cap : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0 => fun _ => 1
  | i + 1 => maskMulTable (maskIterTable C_cap i) C_cap

private lemma maskIterTable_nonneg {C_cap : ℕ → ℝ} (hC : ∀ j, 0 ≤ C_cap j) :
    ∀ i j, 0 ≤ maskIterTable C_cap i j
  | 0, _ => zero_le_one
  | i + 1, j => by
    dsimp only [maskIterTable, maskMulTable]
    exact Finset.sum_nonneg fun r _ =>
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (maskIterTable_nonneg hC i r)) (hC (j - r))

private lemma maskRegW_prod_iter {d : ℕ} {C_cap : ℕ → ℝ} (hC : ∀ j, 0 ≤ C_cap j)
    (hmask_mul : ∀ {C1 C2 : ℕ → ℝ} {D1 D2 : ℝ}, (∀ j, 0 ≤ C1 j) → (∀ j, 0 ≤ C2 j) →
      1 ≤ D1 → D1 ≤ D2 → ∀ {b1 b2 : Param d → Space d → ℂ},
      maskRegW C1 D1 b1 → maskRegW C2 D2 b2 → maskRegW (maskMulTable C1 C2) D2 (fun P u => b1 P u * b2 P u))
    (D_seq : ℕ → ℝ) (M : ℕ → Param d → Space d → ℂ) :
    ∀ i : ℕ, (∀ r < i, 1 ≤ D_seq r) →
      (∀ r₁ < i, ∀ r₂ < i, r₁ ≤ r₂ → D_seq r₁ ≤ D_seq r₂) →
      (∀ r < i, maskRegW C_cap (D_seq r) (M r)) →
      ∀ D_hi : ℝ, 1 ≤ D_hi → (∀ r < i, D_seq r ≤ D_hi) →
        maskRegW (maskIterTable C_cap i) D_hi (maskProdW M i)
  | 0, _, _, _, D_hi, hDhi, _ => maskRegW_const_one hDhi
  | i + 1, hD1, hDmono, hM, D_hi, hDhi, hle => by
    have hprev := maskRegW_prod_iter hC hmask_mul D_seq M i
      (fun r hr => hD1 r (by omega))
      (fun r₁ hr₁ r₂ hr₂ h => hDmono r₁ (by omega) r₂ (by omega) h)
      (fun r hr => hM r (by omega))
      (D_seq i) (hD1 i (by omega)) (fun r hr => hDmono r (by omega) i (by omega) (Nat.le_of_lt hr))
    have hprod := hmask_mul (maskIterTable_nonneg hC i) hC (hD1 i (by omega)) le_rfl hprev (hM i (by omega))
    exact maskRegW_mono_C (fun _ => le_rfl) (maskIterTable_nonneg hC (i + 1)) (by linarith [hD1 i (by omega)])
      (hle i (by omega)) hprod

private lemma maskProdW_eq_of_eq_lt {d : ℕ} {M1 M2 : ℕ → Param d → Space d → ℂ} :
    ∀ j : ℕ, (∀ r < j, M1 r = M2 r) → maskProdW M1 j = maskProdW M2 j
  | 0, _ => rfl
  | j + 1, h => by
    funext P u; dsimp only [maskProdW]
    rw [maskProdW_eq_of_eq_lt j (fun r hr => h r (by omega)), h j (by omega)]

private lemma maskProdW_norm_le_one {d : ℕ} {M : ℕ → Param d → Space d → ℂ} :
    ∀ j : ℕ, (∀ r < j, ∀ P u, ‖M r P u‖ ≤ 1) → ∀ P u, ‖maskProdW M j P u‖ ≤ 1
  | 0, _, _, _ => by simp [maskProdW]
  | j + 1, h, P, u => by
    dsimp only [maskProdW]; rw [norm_mul]
    have h1 := maskProdW_norm_le_one j (fun r hr => h r (by omega)) P u
    have h2 := h j (by omega) P u
    calc ‖maskProdW M j P u‖ * ‖M j P u‖ ≤ 1 * 1 := mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1

private lemma scale_rpow_B_le_X {d B_nat V_nat : ℕ} {V B : ℝ}
    (hV : 2 ≤ V) (hVle : V ≤ (V_nat : ℝ)) (hBle : B ≤ (B_nat : ℝ)) (i : ℕ)
    (hD1 : 1 ≤ scaleDNatW d B_nat V_nat (i + 1)) :
    (V * (scaleDNatW d B_nat V_nat (i + 1) : ℝ)) ^ B ≤ (scaleXNatW d B_nat V_nat (i + 1) : ℝ) := by
  have hDR : (1 : ℝ) ≤ (scaleDNatW d B_nat V_nat (i + 1) : ℝ) := by exact_mod_cast hD1
  have hVD1 : 1 ≤ V * (scaleDNatW d B_nat V_nat (i + 1) : ℝ) := by nlinarith
  have hbase : V * (scaleDNatW d B_nat V_nat (i + 1) : ℝ) ≤ (V_nat : ℝ) * (scaleDNatW d B_nat V_nat (i + 1) : ℝ) :=
    mul_le_mul_of_nonneg_right hVle (by linarith)
  calc (V * (scaleDNatW d B_nat V_nat (i + 1) : ℝ)) ^ B
      ≤ (V * (scaleDNatW d B_nat V_nat (i + 1) : ℝ)) ^ (B_nat : ℝ) := Real.rpow_le_rpow_of_exponent_le hVD1 hBle
    _ = (V * (scaleDNatW d B_nat V_nat (i + 1) : ℝ)) ^ B_nat := Real.rpow_natCast _ _
    _ ≤ ((V_nat : ℝ) * (scaleDNatW d B_nat V_nat (i + 1) : ℝ)) ^ B_nat := pow_le_pow_left₀ (by linarith) hbase B_nat
    _ = (scaleXNatW d B_nat V_nat (i + 1) : ℝ) := by dsimp only [scaleXNatW]; push_cast; rfl

/-! ### 4. Main Assembly: `local_iteration_wire_hd` -/

set_option maxHeartbeats 1200000 in
/-- **Proposition 3.3 (Regime II local density iteration) in all dimensions `d = m + 1 ≥ 4`**:
Wires all 17 independently verified HD analytic building blocks into the exact conclusion of
`local_iteration` in `HighDimSph.lean`. -/
private lemma local_iteration_wire_hd (m : ℕ) (hm : 3 ≤ m)
    (χ : ℝ → ℂ) (hχ1 : ContDiff ℝ (∞ : WithTop ℕ∞) χ) (hχ2 : HasCompactSupport χ)
    (hχ3 : tsupport χ ⊆ Set.Ioi (0 : ℝ))
    (k : ℕ) (B ε : ℝ) (hB : 10 ≤ B) (hε : 0 < ε)
    -- 1. Cap partition & packing (`CapHD`)
    (hcap_part : ∃ C_cap : ℕ → ℝ, (∀ j : ℕ, 1 ≤ C_cap j) ∧
      ∀ (D : ℝ), 10 ≤ D →
        ∃ (Θ : Finset (Space (m + 1))) (ψ : Space (m + 1) → Space (m + 1) → ℝ),
          IsMaximalSeparated (1 / D) Θ ∧
          (∀ θ ∈ Θ, ContDiff ℝ (∞ : WithTop ℕ∞) (ψ θ)) ∧
          (∀ θ ∈ Θ, ∀ u, 0 ≤ ψ θ u) ∧
          (∀ θ ∈ Θ, ∀ u, ψ θ u ≠ 0 → ‖u - θ‖ ≤ 2 / D) ∧
          (∀ u, ∑ θ ∈ Θ, ψ θ u ≤ 1) ∧
          (∀ u ∈ unitSphere (m + 1), ∑ θ ∈ Θ, ψ θ u = 1) ∧
          (∀ j : ℕ, ∀ u : Space (m + 1), ∑ θ ∈ Θ, ‖iteratedFDeriv ℝ j (ψ θ) u‖ ≤ C_cap j * D ^ j))
    (hsep_ball : ∀ {D : ℝ}, 10 ≤ D → ∀ {Θ : Finset (Space (m + 1))}, IsSeparated (1 / D) Θ →
      ∀ (u : Space (m + 1)) (R : ℕ), (Θ.filter (fun θ => ‖u - θ‖ ≤ (R : ℝ) / D)).card ≤ (2 * R + 1) ^ (m + 1))
    -- 2. Sphere rotation & cap coordinate integration (`HighDimSph` / `CapCoordHD`)
    (hrot : ∀ θ ∈ unitSphere (m + 1), ∃ U : Space (m + 1) ≃ₗᵢ[ℝ] Space (m + 1),
      U (EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ)) = θ)
    (hcap_int : ∀ {D : ℝ}, 10 ≤ D → ∀ (U : Space (m + 1) ≃ₗᵢ[ℝ] Space (m + 1)) (θ : Space (m + 1)),
      U (EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ)) = θ →
      ∀ (f : Space (m + 1) → ℝ≥0∞), Measurable f →
      (∀ u : Space (m + 1), ‖u‖ = 1 → f u ≠ 0 → ‖u - θ‖ ≤ 2 / D) →
      (∫⁻ u : Metric.sphere (0 : Space (m + 1)) 1, f (u : Space (m + 1))
          ∂(volume : Measure (Space (m + 1))).toSphere) =
        ENNReal.ofReal (1 / D ^ m) *
          ∫⁻ v in {v : Space m | ‖v‖ < 3},
            f (capOmegaUW D U v) * ENNReal.ofReal (1 / Real.sqrt (1 - ‖v‖ ^ 2 / D ^ 2)))
    -- 3. Iterated `(RS)` (`RSHD.lem_3_2_iterated_RS_d`)
    (hRS_iter : ∀ (φ : SchwartzMap ℝ ℂ),
      HasCompactSupport (fun ρ : ℝ => fourier1W (fun t => φ t) ρ) →
      (0 : ℝ) ∉ tsupport (fun ρ : ℝ => fourier1W (fun t => φ t) ρ) →
      ∀ (C_cap : ℕ → ℝ), (∀ j : ℕ, 1 ≤ C_cap j) →
      ∃ (δ C_RS p_RS : ℝ), 0 < δ ∧ 1 ≤ C_RS ∧ 0 < p_RS ∧
        ∀ (j : ℕ), j ≤ k →
          ∀ (D_seq : ℕ → ℝ) (M : ℕ → Param (m + 1) → Space (m + 1) → ℂ),
            (∀ r < j, 10 ≤ D_seq r) →
            (∀ r₁ < j, ∀ r₂ < j, r₁ < r₂ → (D_seq r₁) ^ (2 : ℕ) ≤ D_seq r₂) →
            (∀ r < j, isWaveLayerW C_cap (D_seq r) δ (M r)) →
            ∀ (Z : ℝ) (P₀ : Param (m + 1)) (S : Finset (Param (m + 1))) (a : Param (m + 1) → ℂ),
              2 ≤ Z → (∀ r < j, (D_seq r) ^ (2 : ℕ) ≤ Z) →
              IsParamSeparated 1 S → (∀ P ∈ S, P ∈ paramBall P₀ Z) → (∀ P ∈ S, ‖a P‖ ≤ 1) →
              eLpNorm (flatSumW S a (fun t => φ t) (maskProdW M j))
                (ENNReal.ofReal (pCrit (m + 1))) ((volume : Measure (Space (m + 1))).toSphere.prod volume) ≤
              ENNReal.ofReal (C_RS * lLog Z ^ p_RS * (S.card : ℝ) ^ (1 / pCrit (m + 1))))
    -- 4. Positive Schwartz kernel & tail decay (`SliceFourierHD` & `KernelHD`)
    (hpos_kern : ∀ {δ : ℝ}, 0 < δ →
      ∃ β : SchwartzMap (Param (m + 1)) ℂ,
        (∀ W, (β W).im = 0 ∧ 0 ≤ (β W).re) ∧
        (∫ W : Param (m + 1), (β W).re = 1) ∧
        (∀ ξ : Space (m + 1), ∀ τ : ℝ, (∫ W : Param (m + 1), β W * ePhase (-(inner ℝ W.1 ξ + W.2 * τ))) ≠ 0 →
          ‖ξ‖ ≤ δ ∧ |τ| ≤ δ))
    (hbeta_int : ∀ (β : SchwartzMap (Param (m + 1)) ℂ), Integrable (fun W : Param (m + 1) => β W) volume)
    (hbeta_tail : ∀ (β : SchwartzMap (Param (m + 1)) ℂ) (r N : ℕ),
      ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 1 ≤ R →
        ∫ W in {W : Param (m + 1) | R ≤ ‖W‖}, ‖iteratedFDeriv ℝ r (fun P => β P) W‖ ≤ C / R ^ N)
    -- 5. 1D partition of unity & reproduction (`StepHelpersHD`)
    (hpart_1d : ∃ ζ : ℝ → ℝ, ContDiff ℝ (∞ : WithTop ℕ∞) ζ ∧ (∀ x, 0 ≤ ζ x ∧ ζ x ≤ 1) ∧
      (∀ x, ζ x ≠ 0 → |x| ≤ 2) ∧
      (∀ (x : ℝ) (S : Finset ℤ), (∀ n ∈ Finset.Icc (⌊x⌋ - 2) (⌊x⌋ + 2), n ∈ S) → ∑ n ∈ S, ζ (x - (n : ℝ)) = 1))
    (hrepro_inner : ∀ (φ_base φ_prev : SchwartzMap ℝ ℂ) {δ η : ℝ}, |η| ≤ δ →
      (∀ ρ : ℝ, fourier1W (fun t => φ_base t) ρ ≠ 0 → fourier1W (fun t => φ_prev t) (ρ - η) = 1) →
      ∀ x w : ℝ, ∫ s : ℝ, φ_base (x - s) * (ePhase (s * η) * φ_prev (s - w)) = ePhase (w * η) * φ_base (x - w))
    -- 6. Step 1 mass sum bound (`Step1HD.step1_mass_sum_bound_hd`)
    (hstep1_mass : ∀ {D Z : ℝ}, 100 ≤ D → 1 ≤ Z →
      ∀ (Θ : Finset (Space (m + 1))), (∀ θ ∈ Θ, θ ∈ unitSphere (m + 1)) →
      (∀ u : Space (m + 1), (Θ.filter (fun θ => ‖u - θ‖ ≤ 6 / D)).card ≤ 13 ^ (m + 1)) →
      (Θ.card : ℝ) ≤ 10 ^ (m + 1) * D ^ m →
      ∀ (U_of : Space (m + 1) → (Space (m + 1) ≃ₗᵢ[ℝ] Space (m + 1))),
      (∀ θ ∈ Θ, U_of θ (EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ)) = θ) →
      ∀ (T : Finset (Param (m + 1))) (a : Param (m + 1) → ℂ)
        (φ_prev : SchwartzMap ℝ ℂ) (b_prev : Param (m + 1) → Space (m + 1) → ℂ),
        (∀ P ∈ T, Continuous (b_prev P)) →
        ∀ (N₀ : ℕ) (S_L1 : ℝ), 0 ≤ S_L1 →
        (∑ ν ∈ T.image (cubeIdxW Z),
          ∫⁻ z, ENNReal.ofReal ‖flatSumW (T.filter (fun P => cubeIdxW Z P = ν)) a (fun t => φ_prev t) b_prev z‖
            ∂((volume : Measure (Space (m + 1))).toSphere.prod volume) ≤ ENNReal.ofReal S_L1) →
        let hC := fun (θ : Space (m + 1)) (ν : (Fin (m + 1) → ℤ) × ℤ) (v : Space m) (t : ℝ) =>
          ∑ P ∈ T.filter (fun P => cubeIdxW Z P = ν), a P * b_prev P (capOmegaUW D (U_of θ) v) *
            φ_prev (t - piProj (capOmegaUW D (U_of θ) v) (P - cubeAnchorW Z ν))
        let α := fun (θ : Space (m + 1)) (ν : (Fin (m + 1) → ℤ) × ℤ) (n : ℤ) =>
          (∫ v in {w : Space m | ‖w‖ < 3}, ∫ t : ℝ, (1 + |(n : ℝ) - t|) ^ (-12 : ℝ) * ‖hC θ ν v t‖) +
          (Z / D) * ∑ P ∈ T.filter (fun P => cubeIdxW Z P = ν),
            (1 + |(n : ℝ) - piProj θ (P - cubeAnchorW Z ν)|) ^ (-12 : ℝ)
        D⁻¹ ^ m * ∑ θ ∈ Θ, ∑ ν ∈ T.image (cubeIdxW Z), ∑ n ∈ Finset.Icc (-(N₀ : ℤ)) (N₀ : ℤ), α θ ν n ≤
          10 * 13 ^ (m + 1) * S_L1 + 10 * 10 ^ (m + 1) * (Z / D) * (T.card : ℝ))
    -- 7. Step 2 heavy cutoff (`Step2HD.step2_heavy_cutoff_hd`)
    (hstep2 : ∀ (β : SchwartzMap (Param (m + 1)) ℂ),
      (∀ W, (β W).im = 0 ∧ 0 ≤ (β W).re) → (∫ W : Param (m + 1), (β W).re = 1) →
      ∀ {δ : ℝ}, 0 < δ →
      (∀ ξ : Space (m + 1), ∀ τ : ℝ, (∫ W : Param (m + 1), β W * ePhase (-(inner ℝ W.1 ξ + W.2 * τ))) ≠ 0 → ‖ξ‖ ≤ δ ∧ |τ| ≤ δ) →
      ∀ {D H₀ T_rad Z_next A M_tot : ℝ},
      100 ≤ D → 100 ≤ H₀ → H₀ ≤ T_rad → 1000 * D ^ 2 * T_rad ≤ Z_next → 0 < A → 0 ≤ M_tot →
      ∀ (Θ : Finset (Space (m + 1))) (ψ : Space (m + 1) → Space (m + 1) → ℝ),
      (∀ θ ∈ Θ, θ ∈ unitSphere (m + 1)) → (∀ θ ∈ Θ, ∀ u, 0 ≤ ψ θ u) → (∀ θ ∈ Θ, Continuous (ψ θ)) →
      (∀ θ ∈ Θ, ∀ u, ψ θ u ≠ 0 → ‖u - θ‖ ≤ 2 / D) → (∀ u, ∑ θ ∈ Θ, ψ θ u ≤ 1) →
      ∀ (all : Finset (((Fin (m + 1) → ℤ) × ℤ) × ℤ))
        (P_idx : (((Fin (m + 1) → ℤ) × ℤ) × ℤ) → Param (m + 1))
        (α : Space (m + 1) → (((Fin (m + 1) → ℤ) × ℤ) × ℤ) → ℝ),
      (∀ θ ∈ Θ, ∀ k ∈ all, 0 ≤ α θ k) →
      (D⁻¹ ^ m * ∑ θ ∈ Θ, ∑ k ∈ all, α θ k ≤ M_tot) →
      ∀ (T : Finset (Param (m + 1))) (a : Param (m + 1) → ℂ), (∀ P ∈ T, ‖a P‖ ≤ 1) →
      ∀ (b_prev : Param (m + 1) → Space (m + 1) → ℂ),
      (∀ P ∈ T, Continuous (b_prev P)) → (∀ P ∈ T, ∀ u, ‖b_prev P u‖ ≤ 1) →
      ∀ (φ_next : SchwartzMap ℝ ℂ),
      let dense : Space (m + 1) → Finset (((Fin (m + 1) → ℤ) × ℤ) × ℤ) := fun θ =>
        all.filter (fun k => ∃ H : ℝ, H₀ ≤ H ∧ H ≤ T_rad ∧
          A * H < ∑ l ∈ all.filter (fun l => euclidNormW (chartLW D θ (P_idx l) - chartLW D θ (P_idx k)) < H), α θ l)
      ∃ (Γ : Space (m + 1) → SchwartzMap (Param (m + 1)) ℂ)
        (U_set : ((Fin (m + 1) → ℤ) × ℤ) → Set (Metric.sphere (0 : Space (m + 1)) 1 × ℝ)),
        (∀ θ ∈ Θ, ∀ W, (Γ θ W).im = 0 ∧ 0 ≤ (Γ θ W).re ∧ (Γ θ W).re ≤ 1 ∧ ‖Γ θ W‖ ≤ 1) ∧
        (∀ θ ∈ Θ, ∀ ξ : Space (m + 1), ∀ τ : ℝ,
          (∫ W : Param (m + 1), Γ θ W * ePhase (-(inner ℝ W.1 ξ + W.2 * τ))) ≠ 0 → ‖ξ‖ ≤ δ ∧ |τ| ≤ δ) ∧
        (∀ θ ∈ Θ, ∀ n : ℕ, ∀ W : Param (m + 1),
          ‖iteratedFDeriv ℝ n (fun P => Γ θ P) W‖ ≤ ∫ Z : Param (m + 1), ‖iteratedFDeriv ℝ n (fun Q => β Q) Z‖) ∧
        (∀ θ ∈ Θ, ∀ k ∈ dense θ, ∀ W : Param (m + 1), euclidNormW (W - chartLW D θ (P_idx k)) ≤ 20 →
          ‖(1 : ℂ) - Γ θ W‖ ≤ ∫ Z in {Z : Param (m + 1) | H₀ ≤ ‖Z‖}, (β Z).re ∧
          ∀ n : ℕ, ‖iteratedFDeriv ℝ (n + 1) (fun P => Γ θ P) W‖ ≤
            ∫ Z in {Z : Param (m + 1) | H₀ ≤ ‖Z‖}, ‖iteratedFDeriv ℝ (n + 1) (fun Q => β Q) Z‖) ∧
        (∀ ν, MeasurableSet (U_set ν)) ∧
        (∑ ν ∈ T.image (cubeIdxW Z_next),
          ((volume : Measure (Space (m + 1))).toSphere.prod volume) (U_set ν) ≤
          ENNReal.ofReal (3 ^ (m + 2) * 400 * volume.real (Metric.ball (0 : Space m) 3) * A⁻¹ * M_tot)) ∧
        (let m_next : Param (m + 1) → Space (m + 1) → ℂ := fun P u => ∑ θ ∈ Θ, ((ψ θ u : ℝ) : ℂ) * Γ θ (chartLW D θ P)
         let b_next : Param (m + 1) → Space (m + 1) → ℂ := fun P u => b_prev P u * m_next P u
         let C_tail : ℝ := ((volume : Measure (Space (m + 1))).toSphere Set.univ).toReal *
           ((∫ Z in {Z : Param (m + 1) | H₀ ≤ ‖Z‖}, (β Z).re) * (∫ t : ℝ, ‖φ_next t‖) +
            ∫ t in {t : ℝ | 50 * H₀ ≤ |t|}, ‖φ_next t‖)
         ∑ ν ∈ T.image (cubeIdxW Z_next),
           ∫⁻ z in (U_set ν)ᶜ,
             ENNReal.ofReal ‖flatSumW (T.filter (fun P => cubeIdxW Z_next P = ν)) a (fun t => φ_next t) b_next z‖
             ∂((volume : Measure (Space (m + 1))).toSphere.prod volume) ≤
           ENNReal.ofReal (C_tail * (T.card : ℝ))))
    -- 8. Step 3 complete `L^2` bound (`Step3AssembleHD.step3_single_step_l2_hd`)
    (hstep3_l2 : ∀ (φ_base φ_prev : SchwartzMap ℝ ℂ) (c_in C_out : ℝ), 0 < c_in → c_in < C_out →
      HasCompactSupport (fun ρ => fourier1W (fun t => φ_base t) ρ) →
      (∀ ρ, fourier1W (fun t => φ_base t) ρ ≠ 0 → c_in ≤ |ρ| ∧ |ρ| ≤ C_out) →
      HasCompactSupport (fun ρ => fourier1W (fun t => φ_prev t) ρ) →
      ∀ (ζ : ℝ → ℝ), ContDiff ℝ (∞ : WithTop ℕ∞) ζ → (∀ x, 0 ≤ ζ x ∧ ζ x ≤ 1) → (∀ x, ζ x ≠ 0 → |x| ≤ 2) →
      (∀ (x : ℝ) (S : Finset ℤ), (∀ n ∈ Finset.Icc (⌊x⌋ - 2) (⌊x⌋ + 2), n ∈ S) → ∑ n ∈ S, ζ (x - (n : ℝ)) = 1) →
      ∀ (β : SchwartzMap (Param (m + 1)) ℂ), (∀ W, 0 ≤ (β W).re) →
      ∀ (δ : ℝ), 0 < δ →
      (∀ ρ η, fourier1W (fun t => φ_base t) ρ ≠ 0 → |η| ≤ δ → fourier1W (fun t => φ_prev t) (ρ - η) = 1) →
      ∀ (J : ℕ), 1 ≤ J → ∀ (C_cap C_b : ℕ → ℝ), (∀ j, 1 ≤ C_cap j) → (∀ j, 1 ≤ C_b j) →
      ∃ C_step3 : ℝ, 1 ≤ C_step3 ∧
        ∀ (D Z X T_rad H₀ A M_tot : ℝ) (q_XZ N₀ : ℕ),
          100 ≤ D → 1 ≤ Z → Z ≤ D → 10 ≤ X → 1 ≤ q_XZ → X = (q_XZ : ℝ) * Z →
          T_rad = (100 * ((m + 2 : ℕ) : ℝ) * X) ^ 2 → N₀ = Nat.ceil (100 * ((m + 2 : ℕ) : ℝ) * X) →
          100 ≤ H₀ → H₀ ≤ T_rad → 0 < A → 0 ≤ M_tot →
          (Z / D) ^ (2 * J) * (4 * ((m + 2 : ℕ) : ℝ) * X) ^ (m + 2) ≤ 1 →
          ((∫ W in {W : Param (m + 1) | H₀ ≤ ‖W‖}, (β W).re) +
            ∑ r ∈ Finset.Ico 1 J, ∫ W in {W : Param (m + 1) | H₀ ≤ ‖W‖}, ‖iteratedFDeriv ℝ r (fun Q => β Q) W‖) ^ 2 *
            (4 * ((m + 2 : ℕ) : ℝ) * X) ^ (m + 2) ≤ 1 →
          ∀ (Θ : Finset (Space (m + 1))) (ψ : Space (m + 1) → Space (m + 1) → ℝ)
            (U_of : Space (m + 1) → (Space (m + 1) ≃ₗᵢ[ℝ] Space (m + 1))),
            (∀ θ ∈ Θ, θ ∈ unitSphere (m + 1)) →
            (∀ u : Space (m + 1), (Θ.filter (fun θ => ‖u - θ‖ ≤ 2 / D)).card ≤ 5 ^ (m + 1)) →
            (Θ.card : ℝ) ≤ 10 ^ (m + 1) * D ^ m →
            (∀ θ ∈ Θ, ContDiff ℝ (∞ : WithTop ℕ∞) (ψ θ)) →
            (∀ θ ∈ Θ, ∀ u, 0 ≤ ψ θ u ∧ ψ θ u ≤ 1) →
            (∀ θ ∈ Θ, ∀ u, ψ θ u ≠ 0 → ‖u - θ‖ ≤ 2 / D) →
            (∀ u ∈ unitSphere (m + 1), ∑ θ ∈ Θ, ψ θ u = 1) →
            (∀ θ ∈ Θ, ∀ j ≤ m + 1, ∀ u, ‖iteratedFDeriv ℝ j (ψ θ) u‖ ≤ C_cap j * D ^ j) →
            (∀ θ ∈ Θ, U_of θ (EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ)) = θ) →
            ∀ (T : Finset (Param (m + 1))) (a : Param (m + 1) → ℂ)
              (b_prev : Param (m + 1) → Space (m + 1) → ℂ)
              (Γ : Space (m + 1) → SchwartzMap (Param (m + 1)) ℂ),
              IsParamSeparated 1 T → (∀ P ∈ T, ‖a P‖ ≤ 1) →
              (∀ P ∈ T, ContDiff ℝ (∞ : WithTop ℕ∞) (b_prev P)) →
              (∀ P ∈ T, ∀ u, ‖b_prev P u‖ ≤ 1) →
              (∀ P ∈ T, ∀ j ≤ m + 1, ∀ u, ‖iteratedFDeriv ℝ j (b_prev P) u‖ ≤ C_b j * Z ^ j) →
              (∀ θ ∈ Θ, ∀ W, ‖Γ θ W‖ ≤ 1) →
              (∀ θ ∈ Θ, ∀ ξ : Space (m + 1), ∀ τ : ℝ,
                (∫ W : Param (m + 1), Γ θ W * ePhase (-(inner ℝ W.1 ξ + W.2 * τ))) ≠ 0 → ‖ξ‖ ≤ δ ∧ |τ| ≤ δ) →
              (∀ θ ∈ Θ, ∀ r : ℕ, ∀ W : Param (m + 1),
                ‖iteratedFDeriv ℝ r (fun P => Γ θ P) W‖ ≤ ∫ W' : Param (m + 1), ‖iteratedFDeriv ℝ r (fun Q => β Q) W'‖) →
              let all : Finset (((Fin (m + 1) → ℤ) × ℤ) × ℤ) := T.image (cubeIdxW Z) ×ˢ Finset.Icc (-(N₀ : ℤ)) (N₀ : ℤ)
              let P_idx : ((Fin (m + 1) → ℤ) × ℤ) × ℤ → Param (m + 1) := fun I => cubeAnchorW Z I.1 + ((0 : Space (m + 1)), (I.2 : ℝ))
              let hC : Space (m + 1) → ((Fin (m + 1) → ℤ) × ℤ) → Space m → ℝ → ℂ := fun θ ν v t =>
                ∑ P ∈ T.filter (fun P => cubeIdxW Z P = ν), a P * b_prev P (capOmegaUW D (U_of θ) v) *
                  φ_prev (t - piProj (capOmegaUW D (U_of θ) v) (P - cubeAnchorW Z ν))
              let α : Space (m + 1) → (((Fin (m + 1) → ℤ) × ℤ) × ℤ) → ℝ := fun θ I =>
                (∫ v in {w : Space m | ‖w‖ < 3}, ∫ t : ℝ, (1 + |(I.2 : ℝ) - t|) ^ (-12 : ℝ) * ‖hC θ I.1 v t‖) +
                (Z / D) * ∑ P ∈ T.filter (fun P => cubeIdxW Z P = I.1),
                  (1 + |(I.2 : ℝ) - piProj θ (P - cubeAnchorW Z I.1)|) ^ (-12 : ℝ)
              let dense : Space (m + 1) → Finset (((Fin (m + 1) → ℤ) × ℤ) × ℤ) := fun θ =>
                all.filter (fun I => ∃ H : ℝ, H₀ ≤ H ∧ H ≤ T_rad ∧
                  A * H < ∑ I' ∈ all.filter (fun I' => euclidNormW (chartLW D θ (P_idx I') - chartLW D θ (P_idx I)) < H), α θ I')
              (D⁻¹ ^ m * ∑ θ ∈ Θ, ∑ I ∈ all, α θ I ≤ M_tot) →
              (∀ θ ∈ Θ, ∀ I ∈ dense θ, ∀ W : Param (m + 1), euclidNormW (W - chartLW D θ (P_idx I)) ≤ 20 →
                ‖(1 : ℂ) - Γ θ W‖ ≤ ∫ W' in {W' : Param (m + 1) | H₀ ≤ ‖W'‖}, (β W').re ∧
                ∀ r : ℕ, ‖iteratedFDeriv ℝ (r + 1) (fun P => Γ θ P) W‖ ≤
                  ∫ W' in {W' : Param (m + 1) | H₀ ≤ ‖W'‖}, ‖iteratedFDeriv ℝ (r + 1) (fun Q => β Q) W'‖) →
              let m_next : Param (m + 1) → Space (m + 1) → ℂ := fun P u =>
                ∑ θ ∈ Θ, ((ψ θ u : ℝ) : ℂ) * Γ θ (chartLW D θ P)
              ∑ ν_Q ∈ T.image (cubeIdxW X),
                ∫⁻ z, ENNReal.ofReal (‖flatSumW (T.filter (fun P => cubeIdxW X P = ν_Q)) a (fun t => φ_base t)
                    (fun P u => b_prev P u * (1 - m_next P u)) z‖ ^ 2)
                  ∂((volume : Measure (Space (m + 1))).toSphere.prod volume) ≤
                ENNReal.ofReal (C_step3 * ((T.card : ℝ) + A * H₀ * M_tot)))
    -- 9. Scale & outer helpers (`OuterHD` & `LocalIterAssembleHD`)
    (hscale_dvd : ∀ (B_nat V_nat : ℕ), 1 ≤ B_nat → ∀ i : ℕ, scaleZNatW (m + 1) B_nat V_nat i ∣ scaleXNatW (m + 1) B_nat V_nat (i + 1))
    (hscale_poly : ∀ (B_nat : ℕ) (i : ℕ), ∃ (C0 : ℝ) (M : ℕ), 1 ≤ C0 ∧
      ∀ (V : ℝ), 2 ≤ V →
        let V_nat := Nat.ceil V
        (scaleZNatW (m + 1) B_nat V_nat i : ℝ) ≤ C0 * V ^ M ∧
        (scaleDNatW (m + 1) B_nat V_nat i : ℝ) ≤ C0 * V ^ M ∧
        (scaleXNatW (m + 1) B_nat V_nat i : ℝ) ≤ C0 * V ^ M)
    (hlog_rpow : ∀ (C_pow δ : ℝ), 0 ≤ C_pow → 0 < δ → ∃ K_log : ℝ, 1 ≤ K_log ∧ ∀ V : ℝ, 2 ≤ V → lLog V ^ C_pow ≤ K_log * V ^ δ)
    (hmask_layer : ∀ {C_cap : ℕ → ℝ} {D : ℝ}, 1 ≤ D → ∀ {Θ : Finset (Space (m + 1))}
      {ψ : Space (m + 1) → Space (m + 1) → ℝ} {Γ : Space (m + 1) → Param (m + 1) → ℂ},
      (∀ θ ∈ Θ, ContDiff ℝ (∞ : WithTop ℕ∞) (ψ θ)) →
      (∀ j u, ∑ θ ∈ Θ, ‖iteratedFDeriv ℝ j (ψ θ) u‖ ≤ C_cap j * D ^ j) →
      (∀ θ ∈ Θ, ∀ W, ‖Γ θ W‖ ≤ 1) →
      maskRegW C_cap D (fun P u => ∑ θ ∈ Θ, ((ψ θ u : ℝ) : ℂ) * Γ θ P))
    (hmask_mul : ∀ {C1 C2 : ℕ → ℝ} {D1 D2 : ℝ}, (∀ j, 0 ≤ C1 j) → (∀ j, 0 ≤ C2 j) → 1 ≤ D1 → D1 ≤ D2 →
      ∀ {b1 b2 : Param (m + 1) → Space (m + 1) → ℂ},
      maskRegW C1 D1 b1 → maskRegW C2 D2 b2 → maskRegW (maskMulTable C1 C2) D2 (fun P u => b1 P u * b2 P u))
    (hmstar_lb : ∀ {V E : ℝ}, 2 ≤ V → 1 ≤ E → E ≤ V ^ (4 : ℕ) → ∀ i : ℕ, V ^ (-4 * sDecay (m + 1)) ≤ mStar (m + 1) E i)
    (hscale_Zpos : ∀ {B_nat V_nat : ℕ}, 2 ≤ V_nat → ∀ i, 1 ≤ scaleZNatW (m + 1) B_nat V_nat i)
    (hscale_D100 : ∀ {B_nat V_nat : ℕ}, 2 ≤ V_nat → ∀ i, 100 ≤ scaleDNatW (m + 1) B_nat V_nat (i + 1))
    (hscale_ZleD : ∀ {B_nat V_nat : ℕ}, 2 ≤ V_nat → ∀ i, scaleZNatW (m + 1) B_nat V_nat i ≤ scaleDNatW (m + 1) B_nat V_nat (i + 1))
    (hscale_D2leZ : ∀ {B_nat V_nat : ℕ}, 2 ≤ V_nat → ∀ i, scaleDNatW (m + 1) B_nat V_nat (i + 1) ^ 2 ≤ scaleZNatW (m + 1) B_nat V_nat (i + 1))
    (hscale_Zmono : ∀ {B_nat V_nat : ℕ}, 2 ≤ V_nat → Monotone (scaleZNatW (m + 1) B_nat V_nat))
    (hscale_ZD_V : ∀ {B_nat : ℕ} {V : ℝ}, 2 ≤ V → ∀ i : ℕ,
      let V_nat := Nat.ceil V
      (scaleZNatW (m + 1) B_nat V_nat i : ℝ) / (scaleDNatW (m + 1) B_nat V_nat (i + 1) : ℝ) ≤ V ^ (-4 * sDecay (m + 1)))
    (hscale_ZD_X : ∀ {B_nat : ℕ} {V : ℝ}, 2 ≤ V → ∀ i : ℕ,
      let V_nat := Nat.ceil V
      let Z := (scaleZNatW (m + 1) B_nat V_nat i : ℝ)
      let D := (scaleDNatW (m + 1) B_nat V_nat (i + 1) : ℝ)
      let X := (scaleXNatW (m + 1) B_nat V_nat (i + 1) : ℝ)
      let J := (2 * B_nat + 1) * (m + 2) + 10
      (Z / D) ^ (2 * J) * (4 * ((m + 2 : ℕ) : ℝ) * X) ^ (m + 2) ≤ 1)
    (hcube_ball : ∀ {Z : ℝ}, 1 ≤ Z → ∀ {ν : (Fin (m + 1) → ℤ) × ℤ} {P : Param (m + 1)},
      cubeIdxW Z P = ν → P ∈ paramBall (cubeAnchorW Z ν) (2 * ((m + 2 : ℕ) : ℝ) * Z))
    (hl1_base : ∀ (φ : SchwartzMap ℝ ℂ) (T : Finset (Param (m + 1))) (a : Param (m + 1) → ℂ),
      (∀ P ∈ T, ‖a P‖ ≤ 1) →
      ∑ ν ∈ T.image (cubeIdxW 1),
        ∫⁻ z, ENNReal.ofReal ‖flatSumW (T.filter (fun P => cubeIdxW 1 P = ν)) a (fun t => φ t) (fun _ _ => 1) z‖
          ∂((volume : Measure (Space (m + 1))).toSphere.prod volume) ≤
        ENNReal.ofReal (((volume : Measure (Space (m + 1))).toSphere Set.univ).toReal * (1 + ∫ t : ℝ, ‖φ t‖) * (T.card : ℝ)))
    (hl1_upd : ∀ {Z_next A M_tot C_U C_RS_tot C_tail E m_prev : ℝ},
      1 ≤ Z_next → 0 < A → 0 ≤ M_tot → 0 ≤ C_U → 0 ≤ C_RS_tot → 0 ≤ C_tail → 0 < E → 0 ≤ m_prev →
      ∀ (T : Finset (Param (m + 1))) (a : Param (m + 1) → ℂ)
        (φ_next : SchwartzMap ℝ ℂ) (b_next : Param (m + 1) → Space (m + 1) → ℂ),
        (∀ P ∈ T, Continuous (b_next P)) →
        ∀ (U_set : ((Fin (m + 1) → ℤ) × ℤ) → Set (Metric.sphere (0 : Space (m + 1)) 1 × ℝ)),
        (∀ ν, MeasurableSet (U_set ν)) →
        (∑ ν ∈ T.image (cubeIdxW Z_next),
          ((volume : Measure (Space (m + 1))).toSphere.prod volume) (U_set ν) ≤ ENNReal.ofReal (C_U * A⁻¹ * M_tot)) →
        (∑ ν ∈ T.image (cubeIdxW Z_next),
          ∫⁻ z in (U_set ν)ᶜ,
            ENNReal.ofReal ‖flatSumW (T.filter (fun P => cubeIdxW Z_next P = ν)) a (fun t => φ_next t) b_next z‖
            ∂((volume : Measure (Space (m + 1))).toSphere.prod volume) ≤ ENNReal.ofReal (C_tail * (T.card : ℝ))) →
        (∀ ν ∈ T.image (cubeIdxW Z_next),
          eLpNorm (flatSumW (T.filter (fun P => cubeIdxW Z_next P = ν)) a (fun t => φ_next t) b_next)
            (ENNReal.ofReal (pCrit (m + 1))) ((volume : Measure (Space (m + 1))).toSphere.prod volume) ≤
          ENNReal.ofReal (C_RS_tot * ((T.filter (fun P => cubeIdxW Z_next P = ν)).card : ℝ) ^ (1 / pCrit (m + 1)))) →
        ∑ ν ∈ T.image (cubeIdxW Z_next),
          ∫⁻ z, ENNReal.ofReal ‖flatSumW (T.filter (fun P => cubeIdxW Z_next P = ν)) a (fun t => φ_next t) b_next z‖
            ∂((volume : Measure (Space (m + 1))).toSphere.prod volume) ≤
          ENNReal.ofReal ((C_U * A⁻¹ * M_tot) ^ (1 / qCrit (m + 1)) * C_RS_tot *
            (T.card : ℝ) ^ (1 / pCrit (m + 1)) + C_tail * (T.card : ℝ))) :
    ∃ (Cb : ℕ → ℝ) (C0 M C : ℝ), 1 ≤ C0 ∧ 0 ≤ M ∧ 1 ≤ C ∧
      ∀ V E : ℝ, 2 ≤ V → 1 ≤ E → E ≤ V ^ (4 : ℕ) →
        ∃ (D X : ℕ → ℝ) (Dk Z : ℝ),
          (∀ i < k, 1 ≤ D i ∧ (V * D i) ^ B ≤ X i ∧ X i ≤ C0 * V ^ M) ∧
          1 ≤ Dk ∧ Dk ≤ C0 * V ^ M ∧ 1 ≤ Z ∧ Z ≤ C0 * V ^ M ∧
          ∀ (T : Finset (Param (m + 1))) (a : Param (m + 1) → ℂ),
            IsParamSeparated 1 T → (∀ P ∈ T, ‖a P‖ ≤ 1) →
            ∃ b : ℕ → Param (m + 1) → Space (m + 1) → ℂ,
              (∀ P u, b 0 P u = 1) ∧
              (∀ i < k, maskRegW Cb (D i) (fun P u => b i P u - b (i + 1) P u)) ∧
              maskRegW Cb Dk (b k) ∧
              (∀ i < k,
                ∑ ν ∈ T.image (cubeIdxW (X i)),
                  ∫⁻ z, ENNReal.ofReal (‖flatSumW (T.filter (fun P => cubeIdxW (X i) P = ν)) a (fun t => profileW (m + 1) χ t)
                      (fun P u => b i P u - b (i + 1) P u) z‖ ^ 2)
                      ∂((volume : Measure (Space (m + 1))).toSphere.prod volume) ≤
                    ENNReal.ofReal (C * V ^ ε * E * (T.card : ℝ))) ∧
              (∑ ν ∈ T.image (cubeIdxW Z),
                ∫⁻ z, ENNReal.ofReal ‖flatSumW (T.filter (fun P => cubeIdxW Z P = ν)) a (fun t => profileW (m + 1) χ t)
                    (b k) z‖
                    ∂((volume : Measure (Space (m + 1))).toSphere.prod volume) ≤
                  ENNReal.ofReal (C * V ^ ε * mStar (m + 1) E k * (T.card : ℝ))) := by
  -- Step 1: Fixed data depending ONLY on `(m, χ, k, B, ε)`.
  obtain ⟨c_in, C_out, φ_0, φ_prev, hcin_pos, hcc, hφ0_eq, hφ0_cs, hφ0_supp, hφp_cs, hφp_0, hφ_repro⟩ :=
    exists_profile_pair_hd m χ hχ1 hχ2 hχ3
  obtain ⟨C_cap, hCcap1, hcap_D⟩ := hcap_part
  obtain ⟨δ_RS, C_RS, p_RS, hδRS_pos, hCRS1, hpRS_pos, hRS_bound⟩ := hRS_iter φ_prev hφp_cs hφp_0 C_cap hCcap1
  let δ : ℝ := min δ_RS (c_in / 4)
  have hδ_pos : 0 < δ := lt_min hδRS_pos (by linarith)
  have hδ_le_RS : δ ≤ δ_RS := min_le_left _ _
  have hδ_le_cin : δ ≤ c_in / 4 := min_le_right _ _
  obtain ⟨β, hβ_re, hβ_int, hβ_supp⟩ := hpos_kern hδ_pos
  obtain ⟨ζ, hζ_cd, hζ_01, hζ_supp, hζ_sum1⟩ := hpart_1d
  obtain ⟨B_nat, hBnat10, hBle⟩ : ∃ B_nat : ℕ, 10 ≤ B_nat ∧ B ≤ (B_nat : ℝ) :=
    ⟨max 10 (Nat.ceil B), le_max_left _ _, (Nat.le_ceil B).trans (by exact_mod_cast le_max_right 10 (Nat.ceil B))⟩
  obtain ⟨J, hJ_eq⟩ : ∃ J : ℕ, J = (2 * B_nat + 1) * (m + 2) + 10 := ⟨_, rfl⟩
  have hJ1 : 1 ≤ J := by omega
  -- Uniform mask regularity table `Cb` covering `b_i` and `b_i - b_{i+1}` for all `i ≤ k`.
  let Cb : ℕ → ℝ := fun j => 1 + ∑ i ∈ Finset.range (k + 1),
    (maskIterTable C_cap i j + maskMulTable (maskIterTable C_cap i) (fun r => 1 + C_cap r) j)
  have hCcap0 : ∀ j, 0 ≤ C_cap j := fun j => le_trans zero_le_one (hCcap1 j)
  have hCb1 : ∀ j, 1 ≤ Cb j := fun j => by
    dsimp only [Cb]
    have hnn : 0 ≤ ∑ i ∈ Finset.range (k + 1),
        (maskIterTable C_cap i j + maskMulTable (maskIterTable C_cap i) (fun r => 1 + C_cap r) j) :=
      Finset.sum_nonneg fun i _ => add_nonneg (maskIterTable_nonneg hCcap0 i j)
        (Finset.sum_nonneg fun r _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (maskIterTable_nonneg hCcap0 i r)) (by linarith [hCcap1 (j - r)]))
    linarith
  have hCb_ge_iter : ∀ i ≤ k, ∀ j, maskIterTable C_cap i j ≤ Cb j := fun i hi j => by
    have hmem : i ∈ Finset.range (k + 1) := Finset.mem_range.mpr (by omega)
    have hnn : ∀ i' ∈ Finset.range (k + 1),
        0 ≤ maskIterTable C_cap i' j + maskMulTable (maskIterTable C_cap i') (fun r => 1 + C_cap r) j := fun i' _ =>
      add_nonneg (maskIterTable_nonneg hCcap0 i' j)
        (Finset.sum_nonneg fun r _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (maskIterTable_nonneg hCcap0 i' r)) (by linarith [hCcap1 (j - r)]))
    have h1 := Finset.single_le_sum hnn hmem
    have h2 : 0 ≤ maskMulTable (maskIterTable C_cap i) (fun r => 1 + C_cap r) j :=
      Finset.sum_nonneg fun r _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (maskIterTable_nonneg hCcap0 i r)) (by linarith [hCcap1 (j - r)])
    dsimp only [Cb]; linarith
  have hCb_ge_diff : ∀ i ≤ k, ∀ j, maskMulTable (maskIterTable C_cap i) (fun r => 1 + C_cap r) j ≤ Cb j := fun i hi j => by
    have hmem : i ∈ Finset.range (k + 1) := Finset.mem_range.mpr (by omega)
    have hnn : ∀ i' ∈ Finset.range (k + 1),
        0 ≤ maskIterTable C_cap i' j + maskMulTable (maskIterTable C_cap i') (fun r => 1 + C_cap r) j := fun i' _ =>
      add_nonneg (maskIterTable_nonneg hCcap0 i' j)
        (Finset.sum_nonneg fun r _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (maskIterTable_nonneg hCcap0 i' r)) (by linarith [hCcap1 (j - r)]))
    have h1 := Finset.single_le_sum hnn hmem
    have h2 : 0 ≤ maskIterTable C_cap i j := maskIterTable_nonneg hCcap0 i j
    dsimp only [Cb]; linarith
  -- Step 3 constant `C_step3`.
  obtain ⟨C_step3, hCstep3_1, hstep3_bd⟩ := hstep3_l2 φ_0 φ_prev c_in C_out hcin_pos hcc hφ0_cs hφ0_supp hφp_cs
    ζ hζ_cd hζ_01 hζ_supp hζ_sum1 β (fun W => (hβ_re W).2) δ hδ_pos (hφ_repro δ hδ_pos hδ_le_cin) J hJ1 C_cap Cb hCcap1 hCb1
  -- Uniform polynomial scale bound over `0 ≤ i ≤ k`:
  choose C_p M_p hCp1 hpoly_i using fun i => hscale_poly B_nat i
  obtain ⟨C_poly, M_poly, hCpoly1, hpoly_all⟩ :
      ∃ (C_poly : ℝ) (M_poly : ℕ), 1 ≤ C_poly ∧
        ∀ i ≤ k, ∀ V' : ℝ, 2 ≤ V' →
          let V_nat := Nat.ceil V'
          (scaleZNatW (m + 1) B_nat V_nat i : ℝ) ≤ C_poly * V' ^ M_poly ∧
          (scaleDNatW (m + 1) B_nat V_nat i : ℝ) ≤ C_poly * V' ^ M_poly ∧
          (scaleXNatW (m + 1) B_nat V_nat i : ℝ) ≤ C_poly * V' ^ M_poly := by
    let C_p_sum : ℝ := 1 + ∑ i ∈ Finset.range (k + 1), C_p i
    let M_p_sup : ℕ := (Finset.range (k + 1)).sup M_p
    have hCp1' : 1 ≤ C_p_sum := by
      dsimp only [C_p_sum]; linarith [Finset.sum_nonneg (s := Finset.range (k + 1)) fun i _ => le_trans zero_le_one (hCp1 i)]
    refine ⟨C_p_sum, M_p_sup, hCp1', fun i hi V' hV' => ?_⟩
    have hmem : i ∈ Finset.range (k + 1) := Finset.mem_range.mpr (by omega)
    have hCi : C_p i ≤ C_p_sum := by
      have := Finset.single_le_sum (f := C_p) (fun j _ => le_trans zero_le_one (hCp1 j)) hmem
      dsimp only [C_p_sum]; linarith
    have hMi : M_p i ≤ M_p_sup := Finset.le_sup (f := M_p) hmem
    have hpow : V' ^ M_p i ≤ V' ^ M_p_sup := pow_le_pow_right₀ (by linarith) hMi
    have hbd := hpoly_i i V' hV'
    exact ⟨hbd.1.trans (mul_le_mul hCi hpow (by positivity) (by linarith)),
      hbd.2.1.trans (mul_le_mul hCi hpow (by positivity) (by linarith)),
      hbd.2.2.trans (mul_le_mul hCi hpow (by positivity) (by linarith))⟩
  -- Step exponent `δ_step` and tail decay order `N_tail`:
  obtain ⟨δ_step, hδstep_pos, hδstep_le1, hδstep_eps⟩ :
      ∃ δ_step : ℝ, 0 < δ_step ∧ δ_step ≤ 1 / 2 ∧ 2 * ((k : ℕ) : ℝ) * δ_step ≤ ε := by
    refine ⟨min (1 / 2) (ε / (10 * ((k + 1 : ℕ) : ℝ))), lt_min (by norm_num) (div_pos hε (by positivity)), min_le_left _ _, ?_⟩
    have h1 : min (1 / 2) (ε / (10 * ((k + 1 : ℕ) : ℝ))) ≤ ε / (10 * ((k + 1 : ℕ) : ℝ)) := min_le_right _ _
    have hk_le : ((k : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
    have hpos : 0 < min (1 / 2) (ε / (10 * ((k + 1 : ℕ) : ℝ))) := lt_min (by norm_num) (div_pos hε (by positivity))
    calc 2 * ((k : ℕ) : ℝ) * min (1 / 2) (ε / (10 * ((k + 1 : ℕ) : ℝ)))
        ≤ 2 * ((k + 1 : ℕ) : ℝ) * (ε / (10 * ((k + 1 : ℕ) : ℝ))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hk_le (by norm_num)) h1 hpos.le (by positivity)
      _ = ε / 5 := by field_simp [show ((k + 1 : ℕ) : ℝ) ≠ 0 by positivity]; ring
      _ ≤ ε := by linarith
  obtain ⟨P_exp, hPexp_eq⟩ : ∃ P_exp : ℕ, P_exp = (m + 2) * M_poly + 4 * m + 10 := ⟨_, rfl⟩
  obtain ⟨N_tail, hN_ge_P, hN_δ⟩ : ∃ N_tail : ℕ, P_exp + 1 ≤ N_tail ∧ (P_exp : ℝ) ≤ (N_tail : ℝ) * δ_step := by
    refine ⟨P_exp + 1 + Nat.ceil ((P_exp : ℝ) / δ_step), by omega, ?_⟩
    have h1 : (P_exp : ℝ) / δ_step ≤ (Nat.ceil ((P_exp : ℝ) / δ_step) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil ((P_exp : ℝ) / δ_step) : ℝ) ≤ ((P_exp + 1 + Nat.ceil ((P_exp : ℝ) / δ_step) : ℕ) : ℝ) := by
      exact_mod_cast (by omega : Nat.ceil ((P_exp : ℝ) / δ_step) ≤ P_exp + 1 + Nat.ceil ((P_exp : ℝ) / δ_step))
    exact (div_le_iff₀ hδstep_pos).mp (h1.trans h2)
  -- Tail constants `K_β` (for `β` and its derivatives `r < J`) and `K_φ` (for `φ_prev`):
  choose C_βt hCβt_pos hCβt_bd using fun r : ℕ => hbeta_tail β r N_tail
  obtain ⟨K_β, hKβ1, hβ_sum_tail⟩ : ∃ K_β : ℝ, 1 ≤ K_β ∧ ∀ R : ℝ, 1 ≤ R →
      ((∫ W in {W : Param (m + 1) | R ≤ ‖W‖}, (β W).re) +
        ∑ r ∈ Finset.Ico 1 J, ∫ W in {W : Param (m + 1) | R ≤ ‖W‖}, ‖iteratedFDeriv ℝ r (fun Q => β Q) W‖) ≤ K_β / R ^ N_tail := by
    refine ⟨1 + ∑ r ∈ Finset.range J, C_βt r,
      by linarith [Finset.sum_nonneg (s := Finset.range J) fun r _ => (hCβt_pos r).le], fun R hR => ?_⟩
    have h0 : ∫ W in {W : Param (m + 1) | R ≤ ‖W‖}, (β W).re ≤ C_βt 0 / R ^ N_tail := by
      have hre_le : ∀ W : Param (m + 1), (β W).re ≤ ‖iteratedFDeriv ℝ 0 (fun P => β P) W‖ := fun W => by
        rw [norm_iteratedFDeriv_zero]; exact Complex.re_le_norm (β W)
      have hint_re : IntegrableOn (fun W : Param (m + 1) => (β W).re) {W : Param (m + 1) | R ≤ ‖W‖} volume :=
        (Complex.reCLM.integrable_comp (hbeta_int β)).integrableOn
      have hint_n0 : IntegrableOn (fun W : Param (m + 1) => ‖iteratedFDeriv ℝ 0 (fun P => β P) W‖) {W : Param (m + 1) | R ≤ ‖W‖} volume := by
        simpa [norm_iteratedFDeriv_zero] using (hbeta_int β).norm.integrableOn
      exact (setIntegral_mono_on hint_re hint_n0 (isClosed_le continuous_const continuous_norm).measurableSet fun W _ => hre_le W).trans (hCβt_bd 0 R hR)
    have hsum_le : (∫ W in {W : Param (m + 1) | R ≤ ‖W‖}, (β W).re) +
        ∑ r ∈ Finset.Ico 1 J, ∫ W in {W : Param (m + 1) | R ≤ ‖W‖}, ‖iteratedFDeriv ℝ r (fun Q => β Q) W‖ ≤
        ∑ r ∈ Finset.range J, C_βt r / R ^ N_tail := by
      have hr0 : Finset.range J = insert 0 (Finset.Ico 1 J) := by
        ext r; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [hr0, Finset.sum_insert (by simp)]
      exact add_le_add h0 (Finset.sum_le_sum fun r _ => hCβt_bd r R hR)
    refine hsum_le.trans ?_
    rw [← Finset.sum_div]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  obtain ⟨K_φ, hKφ_pos, hKφ_bd⟩ := schwartz_1d_tail_bound_hd φ_prev N_tail
  let vol_S : ℝ := ((volume : Measure (Space (m + 1))).toSphere Set.univ).toReal
  have hvolS_nn : 0 ≤ vol_S := ENNReal.toReal_nonneg
  let I_φp : ℝ := 1 + ∫ t : ℝ, ‖φ_prev t‖
  have hIφp1 : 1 ≤ I_φp := by dsimp only [I_φp]; have hnn : 0 ≤ ∫ t : ℝ, ‖φ_prev t‖ := integral_nonneg fun t => norm_nonneg _; linarith
  let K_1 : ℝ := (4 * ((m + 2 : ℕ) : ℝ) * C_poly) ^ (m + 2)
  let K_tail_tot : ℝ := vol_S * (K_β * I_φp + K_φ)
  obtain ⟨C_H, hCH100, hCH_ge⟩ : ∃ C_H : ℝ, 100 ≤ C_H ∧ K_β ^ 2 * K_1 + K_tail_tot + 2 ≤ C_H :=
    ⟨max 100 (K_β ^ 2 * K_1 + K_tail_tot + 2), le_max_left _ _, le_max_right _ _⟩
  let C_Zmax : ℝ := 2 * ((m + 2 : ℕ) : ℝ) * C_poly * C_H ^ M_poly
  obtain ⟨n_Z, hnZ_ge⟩ : ∃ n_Z : ℕ, C_Zmax ≤ (2 : ℝ) ^ n_Z :=
    ⟨Nat.ceil C_Zmax + 1, (Nat.le_ceil C_Zmax).trans (by
      have hnat : Nat.ceil C_Zmax ≤ 2 ^ (Nat.ceil C_Zmax + 1) := by
        have := Nat.lt_two_pow_self (n := Nat.ceil C_Zmax); omega
      exact_mod_cast hnat)⟩
  obtain ⟨M_log, hMlog_eq⟩ : ∃ M_log : ℕ, M_log = M_poly + n_Z + 1 := ⟨_, rfl⟩
  obtain ⟨K_log0, hKlog0_1, hKlog0_bd⟩ := hlog_rpow p_RS δ_step hpRS_pos.le hδstep_pos
  obtain ⟨K_log, hKlog_eq⟩ : ∃ K_log : ℝ, K_log = (M_log : ℝ) ^ p_RS * K_log0 := ⟨_, rfl⟩
  have hKlog1 : 1 ≤ K_log := by
    rw [hKlog_eq]
    have hM1 : (1 : ℝ) ≤ (M_log : ℝ) := by exact_mod_cast (show 1 ≤ M_log by omega)
    exact one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hM1 hpRS_pos.le) hKlog0_1
  -- Recursive `L^1` constant sequence `C_L1_seq j` (top-level `cL1SeqW`, never unfolded eagerly!):
  let C_U : ℝ := 3 ^ (m + 2) * 400 * volume.real (Metric.ball (0 : Space m) 3)
  have hCU_nn : 0 ≤ C_U := by dsimp only [C_U, Measure.real]; positivity
  let C_L1_seq : ℕ → ℝ := cL1SeqW m vol_S I_φp C_U C_H C_RS K_log
  have hCL1_1 : ∀ j, 1 ≤ C_L1_seq j := fun j => by
    induction j with
    | zero => dsimp only [C_L1_seq, cL1SeqW]; linarith [mul_nonneg hvolS_nn (show 0 ≤ I_φp by linarith)]
    | succ j _ =>
      dsimp only [C_L1_seq, cL1SeqW]
      have hCRS0 : 0 ≤ C_RS := by linarith
      have hKlog0 : 0 ≤ K_log := by linarith
      have hnn : 0 ≤ (C_U * C_H * (10 * 13 ^ (m + 1) * cL1SeqW m vol_S I_φp C_U C_H C_RS K_log j + 10 * 10 ^ (m + 1)) ^ 2) ^ (1 / qCrit (m + 1)) * (C_RS * K_log) := by
        refine mul_nonneg (Real.rpow_nonneg ?_ _) (mul_nonneg hCRS0 hKlog0)
        exact mul_nonneg (mul_nonneg hCU_nn (by linarith)) (sq_nonneg _)
      linarith
  -- Final output constants `(Cb, C0, M, C)`!
  obtain ⟨C0_out, hC0_eq⟩ : ∃ C0_out : ℝ, C0_out = C_poly * C_H ^ M_poly := ⟨_, rfl⟩
  let I_φ0 : ℝ := 1 + ∫ r : ℝ, ‖φ_0 r‖
  have hIφ0_1 : 1 ≤ I_φ0 := by dsimp only [I_φ0]; have hnn : 0 ≤ ∫ r : ℝ, ‖φ_0 r‖ := integral_nonneg fun r => norm_nonneg _; linarith
  obtain ⟨C_out_fin, hCfin_l, hCfin_r⟩ : ∃ C_out_fin : ℝ, 2 * C_step3 ≤ C_out_fin ∧ I_φ0 * C_L1_seq k ≤ C_out_fin :=
    ⟨max (2 * C_step3) (I_φ0 * C_L1_seq k), le_max_left _ _, le_max_right _ _⟩
  have hC0_1 : 1 ≤ C0_out := by rw [hC0_eq]; exact one_le_mul_of_one_le_of_one_le hCpoly1 (one_le_pow₀ (by linarith))
  have hCfin_1 : 1 ≤ C_out_fin := by linarith
  refine ⟨Cb, C0_out, (M_poly : ℝ), C_out_fin, hC0_1, Nat.cast_nonneg M_poly, hCfin_1, ?_⟩
  -- Now fix `V, E` with `2 ≤ V`, `1 ≤ E`, `E ≤ V ^ 4`.
  intro V E hV hE1 hEV
  have hVpos : 0 < V := by linarith
  have hEpos : 0 < E := by linarith
  obtain ⟨V', hV'_eq⟩ : ∃ V' : ℝ, V' = C_H * V := ⟨_, rfl⟩
  have hV'_ge2 : 2 ≤ V' := by rw [hV'_eq]; nlinarith
  obtain ⟨V_nat, hVnat_eq⟩ : ∃ V_nat : ℕ, V_nat = Nat.ceil V' := ⟨_, rfl⟩
  have hVnat_ge2 : 2 ≤ V_nat := by
    have : (2 : ℝ) ≤ (V_nat : ℝ) := hV'_ge2.trans (by rw [hVnat_eq]; exact Nat.le_ceil V')
    exact_mod_cast this
  have hVle_Vnat : V ≤ (V_nat : ℝ) := (by rw [hV'_eq]; nlinarith : V ≤ V').trans (by rw [hVnat_eq]; exact Nat.le_ceil V')
  -- Scale sequences `Z_fn, D_fn, X_fn`:
  let Z_fn : ℕ → ℝ := fun i => (scaleZNatW (m + 1) B_nat V_nat i : ℝ)
  let D_fn : ℕ → ℝ := fun i => (scaleDNatW (m + 1) B_nat V_nat (i + 1) : ℝ)
  let X_fn : ℕ → ℝ := fun i => (scaleXNatW (m + 1) B_nat V_nat (i + 1) : ℝ)
  let Dk : ℝ := if k = 0 then 1 else D_fn (k - 1)
  let Z_fin : ℝ := Z_fn k
  have hD_100 : ∀ i, 100 ≤ D_fn i := fun i => by dsimp only [D_fn]; exact_mod_cast hscale_D100 hVnat_ge2 i
  have hZ_1 : ∀ i, 1 ≤ Z_fn i := fun i => by dsimp only [Z_fn]; exact_mod_cast hscale_Zpos hVnat_ge2 i
  have hZ_le_D : ∀ i, Z_fn i ≤ D_fn i := fun i => by dsimp only [Z_fn, D_fn]; exact_mod_cast hscale_ZleD hVnat_ge2 i
  have hD2_le_Z : ∀ i, D_fn i ^ 2 ≤ Z_fn (i + 1) := fun i => by
    dsimp only [D_fn, Z_fn]; exact_mod_cast hscale_D2leZ hVnat_ge2 i
  have hZ_mono : Monotone Z_fn := fun i j hij => by dsimp only [Z_fn]; exact_mod_cast hscale_Zmono hVnat_ge2 hij
  have hD_mono : Monotone D_fn := fun i j hij => by
    by_cases heq : i = j
    · subst heq; exact le_rfl
    · have hlt : i + 1 ≤ j := by omega
      have h1 : D_fn i ≤ D_fn i ^ 2 := by nlinarith [hD_100 i]
      exact h1.trans ((hD2_le_Z i).trans ((hZ_mono hlt).trans (hZ_le_D j)))
  have hpoly_V : ∀ i ≤ k, Z_fn i ≤ C0_out * V ^ (M_poly : ℝ) ∧
      (scaleDNatW (m + 1) B_nat V_nat i : ℝ) ≤ C0_out * V ^ (M_poly : ℝ) ∧
      (scaleXNatW (m + 1) B_nat V_nat i : ℝ) ≤ C0_out * V ^ (M_poly : ℝ) := fun i hi => by
    have hbd := hpoly_all i hi V' hV'_ge2
    dsimp only at hbd
    rw [← hVnat_eq] at hbd
    have heq : C_poly * V' ^ M_poly = C0_out * V ^ (M_poly : ℝ) := by
      rw [hV'_eq, hC0_eq, mul_pow, Real.rpow_natCast]; ring
    rw [heq] at hbd
    exact hbd
  refine ⟨D_fn, X_fn, Dk, Z_fin, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    refine ⟨by linarith [hD_100 i], scale_rpow_B_le_X hV hVle_Vnat hBle i
      (by have := hscale_D100 (B_nat := B_nat) hVnat_ge2 i; omega), (hpoly_V (i + 1) (by omega)).2.2⟩
  · dsimp only [Dk]; split_ifs with hk0
    · exact le_rfl
    · linarith [hD_100 (k - 1)]
  · dsimp only [Dk]; split_ifs with hk0
    · have hV1 : (1 : ℝ) ≤ V ^ (M_poly : ℝ) := Real.one_le_rpow (by linarith) (Nat.cast_nonneg _)
      nlinarith
    · have h := (hpoly_V k le_rfl).2.1
      dsimp only [D_fn]
      rwa [show k - 1 + 1 = k by omega]
  · exact hZ_1 k
  · exact (hpoly_V k le_rfl).1
  -- Now fix `T, a` with `IsParamSeparated 1 T` and `∀ P ∈ T, ‖a P‖ ≤ 1`.
  intro T a hT_sep ha
  -- Handle `T = ∅` cleanly in 5 lines!
  by_cases hT_emp : T = ∅
  · subst hT_emp
    refine ⟨fun _ _ _ => 1, fun _ _ => rfl, ?_, ?_, ?_, ?_⟩
    · intro i hi
      have h0 : (fun (_ : Param (m + 1)) (_ : Space (m + 1)) => (1 : ℂ) - 1) = fun _ _ => (0 : ℂ) := by funext _ _; simp
      rw [h0]; intro P; refine ⟨contDiff_const, fun j u => ?_⟩
      cases j with
      | zero => simp; linarith [hCb1 0]
      | succ j' =>
        rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero j'), Pi.zero_apply, norm_zero]
        exact mul_nonneg (le_trans zero_le_one (hCb1 (j' + 1))) (pow_nonneg (by linarith [hD_100 i]) _)
    · exact maskRegW_mono_C (fun j => hCb1 j) (fun j => le_trans zero_le_one (hCb1 j)) zero_le_one
        (by dsimp only [Dk]; split_ifs; exact le_rfl; linarith [hD_100 (k - 1)]) (maskRegW_const_one le_rfl)
    · intro i _; simp
    · simp
  have hT_pos : (0 : ℝ) < (T.card : ℝ) := by
    have : 0 < T.card := Finset.card_pos.mpr (Finset.ne_empty_iff_nonempty.mp hT_emp)
    exact_mod_cast this
  -- Choose `H₀ := C_H * V ^ δ_step` and verify all tail & hierarchy inequalities!
  let H₀ : ℝ := C_H * V ^ δ_step
  have hH0_100 : 100 ≤ H₀ := by
    have h1 : (1 : ℝ) ≤ V ^ δ_step := Real.one_le_rpow (by linarith) hδstep_pos.le
    dsimp only [H₀]; nlinarith
  have hH0_le_Trad : ∀ i < k, H₀ ≤ (100 * ((m + 2 : ℕ) : ℝ) * X_fn i) ^ 2 := fun i _ => by
    have hV_rpow : V ^ δ_step ≤ V := by
      calc V ^ δ_step ≤ V ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
        _ = V := Real.rpow_one V
    have hH0_le_Vnat : H₀ ≤ (V_nat : ℝ) := by
      have h1 : H₀ ≤ V' := by rw [hV'_eq]; exact mul_le_mul_of_nonneg_left hV_rpow (by linarith)
      exact h1.trans (by rw [hVnat_eq]; exact Nat.le_ceil V')
    have hVnat_le_D : (V_nat : ℝ) ≤ D_fn i := by
      have h1 : V_nat ≤ V_nat * scaleZNatW (m + 1) B_nat V_nat i :=
        Nat.le_mul_of_pos_right _ (hscale_Zpos hVnat_ge2 i)
      have h2 : V_nat ≤ scaleDNatW (m + 1) B_nat V_nat (i + 1) :=
        h1.trans (Nat.le_self_pow (by omega) _)
      dsimp only [D_fn]; exact_mod_cast h2
    have hD_le_X : D_fn i ≤ X_fn i := by
      have h1 : scaleDNatW (m + 1) B_nat V_nat (i + 1) ≤ V_nat * scaleDNatW (m + 1) B_nat V_nat (i + 1) :=
        Nat.le_mul_of_pos_left _ (by omega)
      have h2 : scaleDNatW (m + 1) B_nat V_nat (i + 1) ≤ scaleXNatW (m + 1) B_nat V_nat (i + 1) :=
        h1.trans (Nat.le_self_pow (by omega) _)
      dsimp only [D_fn, X_fn]; exact_mod_cast h2
    have hX1 : 10 ≤ X_fn i := by linarith [hD_100 i]
    have h100 : (1 : ℝ) ≤ 100 * ((m + 2 : ℕ) : ℝ) := by
      have : (1 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos (m + 1)
      linarith
    have h1 : H₀ ≤ 100 * ((m + 2 : ℕ) : ℝ) * X_fn i := by nlinarith
    nlinarith
  have hH0_N_inv : (1 : ℝ) / H₀ ^ N_tail ≤ C_H⁻¹ * (C_H ^ (-(P_exp : ℤ)) * V ^ (-(P_exp : ℝ))) := by
    have hH0_eq : H₀ ^ N_tail = C_H ^ N_tail * V ^ ((N_tail : ℝ) * δ_step) := by
      dsimp only [H₀]; rw [mul_pow, ← Real.rpow_natCast (V ^ δ_step), ← Real.rpow_mul hVpos.le, mul_comm δ_step]
    have hCH_pow : C_H ^ (P_exp + 1) ≤ C_H ^ N_tail := pow_le_pow_right₀ (by linarith) hN_ge_P
    have hV_pow : V ^ (P_exp : ℝ) ≤ V ^ ((N_tail : ℝ) * δ_step) := Real.rpow_le_rpow_of_exponent_le (by linarith) hN_δ
    have hden : C_H ^ (P_exp + 1) * V ^ (P_exp : ℝ) ≤ H₀ ^ N_tail := by
      rw [hH0_eq]; exact mul_le_mul hCH_pow hV_pow (by positivity) (by positivity)
    rw [one_div]
    calc (H₀ ^ N_tail)⁻¹ ≤ (C_H ^ (P_exp + 1) * V ^ (P_exp : ℝ))⁻¹ := inv_anti₀ (by positivity) hden
      _ = C_H⁻¹ * (C_H ^ (-(P_exp : ℤ)) * V ^ (-(P_exp : ℝ))) := by
          rw [mul_inv, pow_succ', mul_inv, zpow_neg, zpow_natCast, Real.rpow_neg hVpos.le]; ring
  have hβ_tail_X_all : ∀ i < k,
      ((∫ W in {W : Param (m + 1) | H₀ ≤ ‖W‖}, (β W).re) +
        ∑ r ∈ Finset.Ico 1 J, ∫ W in {W : Param (m + 1) | H₀ ≤ ‖W‖}, ‖iteratedFDeriv ℝ r (fun Q => β Q) W‖) ^ 2 *
        (4 * ((m + 2 : ℕ) : ℝ) * X_fn i) ^ (m + 2) ≤ 1 := fun i hi => by
    have htb := hβ_sum_tail H₀ (by linarith)
    have hX_le : X_fn i ≤ C_poly * (C_H * V) ^ M_poly := by
      have h := (hpoly_all (i + 1) (by omega) V' hV'_ge2).2.2
      rw [← hVnat_eq, hV'_eq] at h; exact h
    have h4X_le : (4 * ((m + 2 : ℕ) : ℝ) * X_fn i) ^ (m + 2) ≤ K_1 * (C_H ^ ((m + 2) * M_poly) * V ^ (((m + 2) * M_poly : ℕ) : ℝ)) := by
      calc (4 * ((m + 2 : ℕ) : ℝ) * X_fn i) ^ (m + 2)
          ≤ (4 * ((m + 2 : ℕ) : ℝ) * (C_poly * (C_H * V) ^ M_poly)) ^ (m + 2) :=
            pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hX_le (by positivity)) _
        _ = K_1 * ((C_H * V) ^ M_poly) ^ (m + 2) := by
            dsimp only [K_1]; rw [← mul_assoc, mul_pow]
        _ = K_1 * (C_H ^ ((m + 2) * M_poly) * V ^ (((m + 2) * M_poly : ℕ) : ℝ)) := by
            rw [← pow_mul, mul_comm M_poly, mul_pow, Real.rpow_natCast]
    have hH0_1 : (1 : ℝ) / H₀ ^ N_tail ≤ C_H⁻¹ * (C_H ^ (-(((m + 2) * M_poly : ℕ) : ℤ)) * V ^ (-(((m + 2) * M_poly : ℕ) : ℝ))) := by
      refine hH0_N_inv.trans (mul_le_mul_of_nonneg_left (mul_le_mul ?_ ?_ (by positivity) (by positivity)) (by positivity))
      · rw [zpow_neg, zpow_natCast, zpow_neg, zpow_natCast]
        exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by linarith) (by omega))
      · exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by rw [hPexp_eq]; push_cast; linarith)
    have htb2 : (K_β / H₀ ^ N_tail) ^ 2 ≤ K_β ^ 2 * (1 / H₀ ^ N_tail) := by
      have hle1 : (1 : ℝ) / H₀ ^ N_tail ≤ 1 := div_le_one_of_le₀ (one_le_pow₀ (by linarith)) (by positivity)
      rw [div_eq_mul_inv, mul_pow, one_div]
      calc K_β ^ 2 * (H₀ ^ N_tail)⁻¹ ^ 2 = K_β ^ 2 * (H₀ ^ N_tail)⁻¹ * (H₀ ^ N_tail)⁻¹ := by ring
        _ ≤ K_β ^ 2 * (H₀ ^ N_tail)⁻¹ * 1 := mul_le_mul_of_nonneg_left (by rwa [one_div] at hle1) (by positivity)
        _ = K_β ^ 2 * (H₀ ^ N_tail)⁻¹ := mul_one _
    have hβ_nn : 0 ≤ (∫ W in {W : Param (m + 1) | H₀ ≤ ‖W‖}, (β W).re) +
        ∑ r ∈ Finset.Ico 1 J, ∫ W in {W : Param (m + 1) | H₀ ≤ ‖W‖}, ‖iteratedFDeriv ℝ r (fun Q => β Q) W‖ :=
      add_nonneg (setIntegral_nonneg (isClosed_le continuous_const continuous_norm).measurableSet fun W _ => (hβ_re W).2)
        (Finset.sum_nonneg fun r _ => setIntegral_nonneg (isClosed_le continuous_const continuous_norm).measurableSet fun _ _ => norm_nonneg _)
    have hstep1 : ((∫ W in {W : Param (m + 1) | H₀ ≤ ‖W‖}, (β W).re) +
        ∑ r ∈ Finset.Ico 1 J, ∫ W in {W : Param (m + 1) | H₀ ≤ ‖W‖}, ‖iteratedFDeriv ℝ r (fun Q => β Q) W‖) ^ 2 ≤
        K_β ^ 2 * (C_H⁻¹ * (C_H ^ (-(((m + 2) * M_poly : ℕ) : ℤ)) * V ^ (-(((m + 2) * M_poly : ℕ) : ℝ)))) :=
      (pow_le_pow_left₀ hβ_nn htb 2).trans (htb2.trans (mul_le_mul_of_nonneg_left hH0_1 (sq_nonneg _)))
    calc _ ≤ (K_β ^ 2 * (C_H⁻¹ * (C_H ^ (-(((m + 2) * M_poly : ℕ) : ℤ)) * V ^ (-(((m + 2) * M_poly : ℕ) : ℝ))))) *
              (K_1 * (C_H ^ ((m + 2) * M_poly) * V ^ (((m + 2) * M_poly : ℕ) : ℝ))) :=
            mul_le_mul hstep1 h4X_le (by positivity) (by positivity)
      _ = (K_β ^ 2 * K_1 * C_H⁻¹) *
            ((C_H ^ (-(((m + 2) * M_poly : ℕ) : ℤ)) * C_H ^ ((m + 2) * M_poly)) *
             (V ^ (-(((m + 2) * M_poly : ℕ) : ℝ)) * V ^ (((m + 2) * M_poly : ℕ) : ℝ))) := by ring
      _ = K_β ^ 2 * K_1 * C_H⁻¹ := by
          rw [zpow_neg, zpow_natCast, inv_mul_cancel₀ (by positivity),
            Real.rpow_neg hVpos.le, inv_mul_cancel₀ (by positivity), mul_one, mul_one]
      _ ≤ 1 := by
          rw [← div_eq_mul_inv, div_le_one (by linarith)]
          have hKt_nn : 0 ≤ K_tail_tot := mul_nonneg ENNReal.toReal_nonneg (by positivity)
          linarith
  have hCtail_le_mStar : ∀ i : ℕ,
      vol_S * ((∫ Z in {Z : Param (m + 1) | H₀ ≤ ‖Z‖}, (β Z).re) * (∫ t : ℝ, ‖φ_prev t‖) +
        ∫ t in {t : ℝ | 50 * H₀ ≤ |t|}, ‖φ_prev t‖) ≤ mStar (m + 1) E i := fun i => by
    have hβ0 : ∫ Z in {Z : Param (m + 1) | H₀ ≤ ‖Z‖}, (β Z).re ≤ K_β / H₀ ^ N_tail := by
      have hnn : 0 ≤ ∑ r ∈ Finset.Ico 1 J, ∫ W in {W : Param (m + 1) | H₀ ≤ ‖W‖}, ‖iteratedFDeriv ℝ r (fun Q => β Q) W‖ :=
        Finset.sum_nonneg fun r _ => setIntegral_nonneg (isClosed_le continuous_const continuous_norm).measurableSet fun _ _ => norm_nonneg _
      linarith [hβ_sum_tail H₀ (by linarith)]
    have hφt := hKφ_bd H₀ (by linarith)
    have hI_le : ∫ t : ℝ, ‖φ_prev t‖ ≤ I_φp := by dsimp only [I_φp]; linarith
    have hβ_nn : 0 ≤ ∫ Z in {Z : Param (m + 1) | H₀ ≤ ‖Z‖}, (β Z).re :=
      setIntegral_nonneg (isClosed_le continuous_const continuous_norm).measurableSet fun W _ => (hβ_re W).2
    have hsum : (∫ Z in {Z : Param (m + 1) | H₀ ≤ ‖Z‖}, (β Z).re) * (∫ t : ℝ, ‖φ_prev t‖) +
        ∫ t in {t : ℝ | 50 * H₀ ≤ |t|}, ‖φ_prev t‖ ≤ (K_β * I_φp + K_φ) / H₀ ^ N_tail := by
      calc _ ≤ (K_β / H₀ ^ N_tail) * I_φp + K_φ / H₀ ^ N_tail :=
            add_le_add (mul_le_mul hβ0 hI_le (integral_nonneg fun _ => norm_nonneg _) (by positivity)) hφt
        _ = (K_β * I_φp + K_φ) / H₀ ^ N_tail := by ring
    have h1 : vol_S * ((∫ Z in {Z : Param (m + 1) | H₀ ≤ ‖Z‖}, (β Z).re) * (∫ t : ℝ, ‖φ_prev t‖) +
        ∫ t in {t : ℝ | 50 * H₀ ≤ |t|}, ‖φ_prev t‖) ≤ K_tail_tot * (1 / H₀ ^ N_tail) := by
      calc _ ≤ vol_S * ((K_β * I_φp + K_φ) / H₀ ^ N_tail) := mul_le_mul_of_nonneg_left hsum ENNReal.toReal_nonneg
        _ = K_tail_tot * (1 / H₀ ^ N_tail) := by dsimp only [K_tail_tot]; ring
    have hs_le : 4 * sDecay (m + 1) ≤ (P_exp : ℝ) := by
      unfold sDecay; rw [hPexp_eq]; push_cast
      have : (0 : ℝ) ≤ ((m : ℝ) + 2) * (M_poly : ℝ) := by positivity
      linarith
    have hCH_p : C_H ^ (-(P_exp : ℤ)) ≤ 1 := by
      rw [zpow_neg, zpow_natCast]; exact inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
    have hKt_le : K_tail_tot * C_H⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one (by linarith)]
      have : 0 ≤ K_β ^ 2 * K_1 := by positivity
      linarith
    have h2 : K_tail_tot * (1 / H₀ ^ N_tail) ≤ V ^ (-4 * sDecay (m + 1)) := by
      calc K_tail_tot * (1 / H₀ ^ N_tail)
          ≤ K_tail_tot * (C_H⁻¹ * (C_H ^ (-(P_exp : ℤ)) * V ^ (-(P_exp : ℝ)))) :=
            mul_le_mul_of_nonneg_left hH0_N_inv (mul_nonneg ENNReal.toReal_nonneg (by positivity))
        _ = (K_tail_tot * C_H⁻¹) * C_H ^ (-(P_exp : ℤ)) * V ^ (-(P_exp : ℝ)) := by ring
        _ ≤ (1 * 1) * V ^ (-4 * sDecay (m + 1)) :=
            mul_le_mul (mul_le_mul hKt_le hCH_p (by positivity) zero_le_one)
              (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)) (by positivity) (by norm_num)
        _ = V ^ (-4 * sDecay (m + 1)) := by ring
    exact (h1.trans h2).trans (hmstar_lb hV hE1 hEV i)
  have hlLog_Z_le : ∀ j ≤ k, lLog (2 * ((m + 2 : ℕ) : ℝ) * Z_fn j) ^ p_RS ≤ K_log * V ^ δ_step := fun j hj => by
    have hZj := (hpoly_V j hj).1
    have hZ_le_pow : 2 + 2 * ((m + 2 : ℕ) : ℝ) * Z_fn j ≤ (2 + V) ^ M_log := by
      have h1 : 2 * ((m + 2 : ℕ) : ℝ) * Z_fn j ≤ C_Zmax * V ^ M_poly := by
        calc 2 * ((m + 2 : ℕ) : ℝ) * Z_fn j
            ≤ 2 * ((m + 2 : ℕ) : ℝ) * (C0_out * V ^ (M_poly : ℝ)) := mul_le_mul_of_nonneg_left hZj (by positivity)
          _ = C_Zmax * V ^ M_poly := by dsimp only [C_Zmax]; rw [hC0_eq, Real.rpow_natCast]; ring
      have hCZ_V : C_Zmax ≤ V ^ n_Z :=
        hnZ_ge.trans (pow_le_pow_left₀ (by norm_num) hV n_Z)
      have h2_le : 2 + 2 * ((m + 2 : ℕ) : ℝ) * Z_fn j ≤ V * (V ^ n_Z * V ^ M_poly) := by
        have hle_prod : 2 * ((m + 2 : ℕ) : ℝ) * Z_fn j ≤ V ^ n_Z * V ^ M_poly :=
          h1.trans (mul_le_mul_of_nonneg_right hCZ_V (by positivity))
        have hge2 : 2 ≤ 2 * ((m + 2 : ℕ) : ℝ) * Z_fn j := by
          have hm1 : (1 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos (m + 1)
          have hZ1 := hZ_1 j
          nlinarith
        nlinarith [hV]
      have hV_pow : V * (V ^ n_Z * V ^ M_poly) = V ^ M_log := by
        rw [← pow_add, ← pow_succ', hMlog_eq]; congr 1; omega
      exact h2_le.trans (by rw [hV_pow]; exact pow_le_pow_left₀ hVpos.le (by linarith) M_log)
    have hlV_ge1 : 1 ≤ lLog V := by
      unfold lLog; linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ 2 + V)]
    have hlZ_ge1 : 1 ≤ lLog (2 * ((m + 2 : ℕ) : ℝ) * Z_fn j) := by
      unfold lLog; have hZ1 := hZ_1 j
      have hpos_z : (0 : ℝ) ≤ 2 * ((m + 2 : ℕ) : ℝ) * Z_fn j := by positivity
      linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ 2 + 2 * ((m + 2 : ℕ) : ℝ) * Z_fn j)]
    have hl_le : lLog (2 * ((m + 2 : ℕ) : ℝ) * Z_fn j) ≤ (M_log : ℝ) * lLog V := by
      have hpos_arg : 0 < 2 + 2 * ((m + 2 : ℕ) : ℝ) * Z_fn j := by have := hZ_1 j; positivity
      have hlog_le : Real.log (2 + 2 * ((m + 2 : ℕ) : ℝ) * Z_fn j) ≤ (M_log : ℝ) * Real.log (2 + V) := by
        calc Real.log (2 + 2 * ((m + 2 : ℕ) : ℝ) * Z_fn j)
            ≤ Real.log ((2 + V) ^ M_log) := Real.log_le_log hpos_arg hZ_le_pow
          _ = (M_log : ℝ) * Real.log (2 + V) := Real.log_pow (2 + V) M_log
      unfold lLog
      have hM1 : (1 : ℝ) ≤ (M_log : ℝ) := by exact_mod_cast (show 1 ≤ M_log by omega)
      nlinarith
    calc lLog (2 * ((m + 2 : ℕ) : ℝ) * Z_fn j) ^ p_RS
        ≤ ((M_log : ℝ) * lLog V) ^ p_RS := Real.rpow_le_rpow (by linarith) hl_le hpRS_pos.le
      _ = (M_log : ℝ) ^ p_RS * lLog V ^ p_RS := Real.mul_rpow (Nat.cast_nonneg _) (by linarith)
      _ ≤ (M_log : ℝ) ^ p_RS * (K_log0 * V ^ δ_step) := mul_le_mul_of_nonneg_left (hKlog0_bd V hV) (by positivity)
      _ = K_log * V ^ δ_step := by rw [hKlog_eq]; ring
  -- Main induction on `j ≤ k` constructing the wavepacket layers `M 0, ..., M (j - 1)`!
  have hind : ∀ j : ℕ, j ≤ k →
      ∃ M : ℕ → Param (m + 1) → Space (m + 1) → ℂ,
        (∀ r < j, isWaveLayerW C_cap (D_fn r) δ_RS (M r)) ∧
        (∀ r < j, ∀ P u, ‖M r P u‖ ≤ 1) ∧
        (∀ r < j, maskRegW C_cap (D_fn r) (M r)) ∧
        (∀ r < j,
          ∑ ν_Q ∈ T.image (cubeIdxW (X_fn r)),
            ∫⁻ z, ENNReal.ofReal (‖flatSumW (T.filter (fun P => cubeIdxW (X_fn r) P = ν_Q)) a (fun t => φ_0 t)
                (fun P u => maskProdW M r P u - maskProdW M (r + 1) P u) z‖ ^ 2)
                ∂((volume : Measure (Space (m + 1))).toSphere.prod volume) ≤
              ENNReal.ofReal (2 * C_step3 * E * (T.card : ℝ))) ∧
        (∑ ν ∈ T.image (cubeIdxW (Z_fn j)),
          ∫⁻ z, ENNReal.ofReal ‖flatSumW (T.filter (fun P => cubeIdxW (Z_fn j) P = ν)) a (fun t => φ_prev t)
              (maskProdW M j) z‖
              ∂((volume : Measure (Space (m + 1))).toSphere.prod volume) ≤
            ENNReal.ofReal (C_L1_seq j * V ^ (2 * (j : ℝ) * δ_step) * mStar (m + 1) E j * (T.card : ℝ))) := by
    intro j
    induction j with
    | zero =>
      intro _
      refine ⟨fun _ _ _ => 1, fun r hr => by omega, fun r hr => by omega, fun r hr => by omega,
        fun r hr => by omega, ?_⟩
      have hZ0 : Z_fn 0 = 1 := by dsimp only [Z_fn, scaleZNatW]; norm_num
      have hm0 : mStar (m + 1) E 0 = 1 := by rw [mStar_closed_form (by omega) hEpos 0]; simp
      rw [hZ0, hm0, Nat.cast_zero, mul_zero, zero_mul, Real.rpow_zero, mul_one, mul_one]
      refine (hl1_base φ_prev T a ha).trans (ENNReal.ofReal_le_ofReal ?_)
      have h1 : vol_S * I_φp ≤ C_L1_seq 0 := by show vol_S * I_φp ≤ 1 + vol_S * I_φp; linarith
      exact mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)
    | succ j ih =>
      intro hj_le
      obtain ⟨M_prev, hM_wave, hM_norm, hM_reg, hM_l2, hM_l1⟩ := ih (by omega)
      let b_prev : Param (m + 1) → Space (m + 1) → ℂ := maskProdW M_prev j
      have hb_norm : ∀ P u, ‖b_prev P u‖ ≤ 1 := maskProdW_norm_le_one j hM_norm
      have hb_reg_Z : maskRegW Cb (Z_fn j) b_prev := by
        have hiter := maskRegW_prod_iter hCcap0 hmask_mul D_fn M_prev j
          (fun r hr => by linarith [hD_100 r])
          (fun r₁ _ r₂ _ h => hD_mono h) hM_reg (Z_fn j) (hZ_1 j)
          (fun r hr => by
            have h1 : D_fn r ≤ D_fn r ^ 2 := by nlinarith [hD_100 r]
            exact h1.trans ((hD2_le_Z r).trans (hZ_mono (by omega : r + 1 ≤ j))))
        exact maskRegW_mono_C (hCb_ge_iter j (by omega)) (fun r => le_trans zero_le_one (hCb1 r))
          (by linarith [hZ_1 j]) le_rfl hiter
      -- Step 1: cap partition at scale `D_j = D_fn j`, rotations `U_of`, and mass sum bound!
      let D_j := D_fn j
      let Z_j := Z_fn j
      let X_j := X_fn j
      let Z_next := Z_fn (j + 1)
      let T_rad : ℝ := (100 * ((m + 2 : ℕ) : ℝ) * X_j) ^ 2
      let N₀ : ℕ := Nat.ceil (100 * ((m + 2 : ℕ) : ℝ) * X_j)
      have hDj100 : 100 ≤ D_j := hD_100 j
      have hZj1 : 1 ≤ Z_j := hZ_1 j
      have hZleD : Z_j ≤ D_j := hZ_le_D j
      have hXj10 : 10 ≤ X_j := by
        have h1 : scaleDNatW (m + 1) B_nat V_nat (j + 1) ≤ scaleXNatW (m + 1) B_nat V_nat (j + 1) :=
          (Nat.le_mul_of_pos_left _ (by omega)).trans (Nat.le_self_pow (by omega) _)
        have h1' : D_j ≤ X_j := by dsimp only [D_j, X_j, D_fn, X_fn]; exact_mod_cast h1
        linarith
      obtain ⟨q_XZ, hq_eq⟩ := hscale_dvd B_nat V_nat (by omega) j
      have hq_pos : 1 ≤ q_XZ := by
        by_contra h0; push Not at h0
        have hq0 : q_XZ = 0 := by omega
        rw [hq0, mul_zero] at hq_eq
        have : (0 : ℝ) < X_j := by linarith
        dsimp only [X_j, X_fn] at this; rw [hq_eq] at this; simp at this
      have hXZ_eq : X_j = (q_XZ : ℝ) * Z_j := by
        dsimp only [X_j, Z_j, X_fn, Z_fn]; rw [hq_eq]; push_cast; ring
      have hZnext_ge : 1000 * D_j ^ 2 * T_rad ≤ Z_next := by
        have hR : Z_next = 1000 * D_j ^ 2 * T_rad * (V_nat : ℝ) :=
          scaleZNatW_succ_cast (m + 1) B_nat V_nat j
        rw [hR]
        have hVn1 : (1 : ℝ) ≤ (V_nat : ℝ) := by exact_mod_cast (by omega : 1 ≤ V_nat)
        have hpos_lhs : 0 ≤ 1000 * D_j ^ 2 * T_rad := mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg D_j)) (sq_nonneg _)
        exact le_mul_of_one_le_right hpos_lhs hVn1
      obtain ⟨Θ, ψ, hΘ_max, hψ_cd, hψ_nn, hψ_supp, hψ_le1, hψ_sum1, hψ_der_sum⟩ := hcap_D D_j (by linarith)
      have hψ_01 : ∀ θ ∈ Θ, ∀ u, 0 ≤ ψ θ u ∧ ψ θ u ≤ 1 := fun θ hθ u =>
        ⟨hψ_nn θ hθ u, (Finset.single_le_sum (fun θ' hθ' => hψ_nn θ' hθ' u) hθ).trans (hψ_le1 u)⟩
      have hψ_der : ∀ θ ∈ Θ, ∀ l ≤ m + 1, ∀ u, ‖iteratedFDeriv ℝ l (ψ θ) u‖ ≤ C_cap l * D_j ^ l := fun θ hθ l _ u =>
        (Finset.single_le_sum (f := fun θ' => ‖iteratedFDeriv ℝ l (ψ θ') u‖) (fun _ _ => norm_nonneg _) hθ).trans (hψ_der_sum l u)
      have hΘ_card2 : ∀ u : Space (m + 1), (Θ.filter (fun θ => ‖u - θ‖ ≤ 2 / D_j)).card ≤ 5 ^ (m + 1) := fun u => by
        simpa using hsep_ball (by linarith) hΘ_max.2.1 u 2
      have hΘ_card6 : ∀ u : Space (m + 1), (Θ.filter (fun θ => ‖u - θ‖ ≤ 6 / D_j)).card ≤ 13 ^ (m + 1) := fun u => by
        simpa using hsep_ball (by linarith) hΘ_max.2.1 u 6
      have hΘ_tot : (Θ.card : ℝ) ≤ 10 ^ (m + 1) * D_j ^ m := sep_sphere_card_le_hd (by linarith) hΘ_max
      let U_of : Space (m + 1) → (Space (m + 1) ≃ₗᵢ[ℝ] Space (m + 1)) := fun θ =>
        if h : θ ∈ unitSphere (m + 1) then Classical.choose (hrot θ h) else LinearIsometryEquiv.refl ℝ (Space (m + 1))
      have hU_of : ∀ θ ∈ Θ, U_of θ (EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ)) = θ := fun θ hθ => by
        dsimp only [U_of]; rw [dif_pos (hΘ_max.1 θ hθ)]; exact Classical.choose_spec (hrot θ (hΘ_max.1 θ hθ))
      -- Define `all`, `P_idx`, `hC`, `α`, `M_tot`, `A`!
      let all : Finset (((Fin (m + 1) → ℤ) × ℤ) × ℤ) := T.image (cubeIdxW Z_j) ×ˢ Finset.Icc (-(N₀ : ℤ)) (N₀ : ℤ)
      let P_idx : (((Fin (m + 1) → ℤ) × ℤ) × ℤ) → Param (m + 1) := fun I => cubeAnchorW Z_j I.1 + ((0 : Space (m + 1)), (I.2 : ℝ))
      let hC : Space (m + 1) → ((Fin (m + 1) → ℤ) × ℤ) → Space m → ℝ → ℂ := fun θ ν v t =>
        ∑ P ∈ T.filter (fun P => cubeIdxW Z_j P = ν), a P * b_prev P (capOmegaUW D_j (U_of θ) v) *
          φ_prev (t - piProj (capOmegaUW D_j (U_of θ) v) (P - cubeAnchorW Z_j ν))
      let α : Space (m + 1) → (((Fin (m + 1) → ℤ) × ℤ) × ℤ) → ℝ := fun θ I =>
        (∫ v in {w : Space m | ‖w‖ < 3}, ∫ t : ℝ, (1 + |(I.2 : ℝ) - t|) ^ (-12 : ℝ) * ‖hC θ I.1 v t‖) +
        (Z_j / D_j) * ∑ P ∈ T.filter (fun P => cubeIdxW Z_j P = I.1),
          (1 + |(I.2 : ℝ) - piProj θ (P - cubeAnchorW Z_j I.1)|) ^ (-12 : ℝ)
      have hα_nn : ∀ θ ∈ Θ, ∀ I ∈ all, 0 ≤ α θ I := fun θ _ I _ =>
        add_nonneg (setIntegral_nonneg (isOpen_lt continuous_norm continuous_const).measurableSet fun _ _ =>
          integral_nonneg fun _ => mul_nonneg (by positivity) (norm_nonneg _))
          (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity))
      let S_L1 : ℝ := C_L1_seq j * V ^ (2 * (j : ℝ) * δ_step) * mStar (m + 1) E j * (T.card : ℝ)
      have hmStar_pos : 0 < mStar (m + 1) E j := by
        rw [mStar_closed_form (by omega) hEpos j]; exact Real.rpow_pos_of_pos hEpos _
      have hSL1_nn : 0 ≤ S_L1 := by
        have := hCL1_1 j; dsimp only [S_L1]; positivity
      have hmass_raw := hstep1_mass hDj100 hZj1 Θ hΘ_max.1 hΘ_card6 hΘ_tot U_of hU_of T a φ_prev b_prev
        (fun P _ => (hb_reg_Z P).1.continuous) N₀ S_L1 hSL1_nn hM_l1
      let M_tot : ℝ := (10 * 13 ^ (m + 1) * C_L1_seq j + 10 * 10 ^ (m + 1)) *
        V ^ (2 * (j : ℝ) * δ_step) * mStar (m + 1) E j * (T.card : ℝ)
      have hMtot_pos : 0 < M_tot := by
        have := hCL1_1 j; dsimp only [M_tot]; positivity
      have hMtot_bd : D_j⁻¹ ^ m * ∑ θ ∈ Θ, ∑ I ∈ all, α θ I ≤ M_tot := by
        have hsum_prod : ∀ θ ∈ Θ, ∑ I ∈ all, α θ I =
            ∑ ν ∈ T.image (cubeIdxW Z_j), ∑ n ∈ Finset.Icc (-(N₀ : ℤ)) (N₀ : ℤ), α θ (ν, n) := fun θ _ =>
          Finset.sum_product _ _ _
        rw [Finset.sum_congr rfl hsum_prod]
        refine hmass_raw.trans ?_
        have hZD_V' : Z_j / D_j ≤ V ^ (-4 * sDecay (m + 1)) := by
          have h1 := hscale_ZD_V (B_nat := B_nat) hV'_ge2 j
          dsimp only at h1; rw [← hVnat_eq] at h1
          have h2 : V' ^ (-4 * sDecay (m + 1)) ≤ V ^ (-4 * sDecay (m + 1)) := by
            refine Real.rpow_le_rpow_of_nonpos hVpos (by rw [hV'_eq]; exact le_mul_of_one_le_left hVpos.le (by linarith [hCH100])) ?_
            unfold sDecay; push_cast
            have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
            linarith
          exact h1.trans h2
        have hZD_m : Z_j / D_j ≤ V ^ (2 * (j : ℝ) * δ_step) * mStar (m + 1) E j := by
          have hV1 : (1 : ℝ) ≤ V ^ (2 * (j : ℝ) * δ_step) :=
            Real.one_le_rpow (le_trans one_le_two hV) (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg j)) hδstep_pos.le)
          have h1 : Z_j / D_j ≤ mStar (m + 1) E j := hZD_V'.trans (hmstar_lb hV hE1 hEV j)
          exact h1.trans (le_mul_of_one_le_left hmStar_pos.le hV1)
        dsimp only [S_L1, M_tot]
        have h2 : 10 * 10 ^ (m + 1) * (Z_j / D_j) * (T.card : ℝ) ≤
            10 * 10 ^ (m + 1) * (V ^ (2 * (j : ℝ) * δ_step) * mStar (m + 1) E j) * (T.card : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hZD_m (by positivity)) (Nat.cast_nonneg _)
        calc 10 * 13 ^ (m + 1) * (C_L1_seq j * V ^ (2 * (j : ℝ) * δ_step) * mStar (m + 1) E j * (T.card : ℝ)) +
              10 * 10 ^ (m + 1) * (Z_j / D_j) * (T.card : ℝ)
            ≤ 10 * 13 ^ (m + 1) * (C_L1_seq j * V ^ (2 * (j : ℝ) * δ_step) * mStar (m + 1) E j * (T.card : ℝ)) +
              10 * 10 ^ (m + 1) * (V ^ (2 * (j : ℝ) * δ_step) * mStar (m + 1) E j) * (T.card : ℝ) := add_le_add le_rfl h2
          _ = (10 * 13 ^ (m + 1) * C_L1_seq j + 10 * 10 ^ (m + 1)) *
              V ^ (2 * (j : ℝ) * δ_step) * mStar (m + 1) E j * (T.card : ℝ) := by ring
      -- Choose threshold `A := E * #T / (H₀ * M_tot)` so `A * H₀ * M_tot = E * #T`!
      let A : ℝ := E * (T.card : ℝ) / (H₀ * M_tot)
      have hA_pos : 0 < A := div_pos (mul_pos hEpos hT_pos) (mul_pos (by linarith) hMtot_pos)
      have hAHM : A * H₀ * M_tot = E * (T.card : ℝ) := by
        dsimp only [A]; field_simp [show H₀ ≠ 0 by linarith, hMtot_pos.ne']
      -- Step 2: construct `Γ, U_set`!
      obtain ⟨Γ, U_set, hΓ_01, hΓ_supp, hΓ_der, hdense_tail, hU_meas, hU_sum, hOff⟩ :=
        hstep2 β hβ_re hβ_int hδ_pos hβ_supp hDj100 hH0_100 (hH0_le_Trad j (by omega)) hZnext_ge hA_pos hMtot_pos.le
          Θ ψ hΘ_max.1 hψ_nn (fun θ hθ => (hψ_cd θ hθ).continuous) hψ_supp hψ_le1
          all P_idx α hα_nn hMtot_bd T a ha b_prev (fun P _ => (hb_reg_Z P).1.continuous) (fun P _ => hb_norm P) φ_prev
      let m_j : Param (m + 1) → Space (m + 1) → ℂ := fun P u => ∑ θ ∈ Θ, ((ψ θ u : ℝ) : ℂ) * Γ θ (chartLW D_j θ P)
      let M_next : ℕ → Param (m + 1) → Space (m + 1) → ℂ := fun r => if r = j then m_j else M_prev r
      have hMnext_eq : ∀ r ≤ j, maskProdW M_next r = maskProdW M_prev r := fun r hr =>
        maskProdW_eq_of_eq_lt r fun r' hr' => by dsimp only [M_next]; rw [if_neg (by omega)]
      have hMnext_succ : maskProdW M_next (j + 1) = fun P u => b_prev P u * m_j P u := by
        funext P u; dsimp only [maskProdW]
        rw [hMnext_eq j le_rfl]; dsimp only [M_next, b_prev]; rw [if_pos rfl]
      have hmj_wave : isWaveLayerW C_cap D_j δ_RS m_j :=
        ⟨Θ, ψ, Γ, hΘ_max, hψ_cd, hψ_nn, hψ_supp, hψ_le1, hψ_sum1, hψ_der_sum,
          fun θ hθ W => (hΓ_01 θ hθ W).2.2.2,
          fun θ hθ ξ τ hne =>
            let h := hΓ_supp θ hθ ξ τ hne
            ⟨h.1.trans hδ_le_RS, h.2.trans hδ_le_RS⟩,
          fun _ _ => rfl⟩
      have hmj_norm : ∀ P u, ‖m_j P u‖ ≤ 1 := fun P u => by
        dsimp only [m_j]
        calc ‖∑ θ ∈ Θ, ((ψ θ u : ℝ) : ℂ) * Γ θ (chartLW D_j θ P)‖
            ≤ ∑ θ ∈ Θ, ‖((ψ θ u : ℝ) : ℂ) * Γ θ (chartLW D_j θ P)‖ := norm_sum_le _ _
          _ ≤ ∑ θ ∈ Θ, ψ θ u := Finset.sum_le_sum fun θ hθ => by
              rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hψ_nn θ hθ u)]
              exact (mul_le_mul_of_nonneg_left (hΓ_01 θ hθ _).2.2.2 (hψ_nn θ hθ u)).trans (by rw [mul_one])
          _ ≤ 1 := hψ_le1 u
      have hmj_reg : maskRegW C_cap D_j m_j :=
        hmask_layer (by linarith) hψ_cd hψ_der_sum (fun θ hθ P => (hΓ_01 θ hθ _).2.2.2)
      -- Step 3: `L^2` bound at step `j`!
      have hZD_X_j : (Z_j / D_j) ^ (2 * J) * (4 * ((m + 2 : ℕ) : ℝ) * X_j) ^ (m + 2) ≤ 1 := by
        have h := hscale_ZD_X (B_nat := B_nat) hV'_ge2 j
        dsimp only at h; rw [← hVnat_eq, ← hJ_eq] at h; exact h
      have hL2_j : ∑ ν_Q ∈ T.image (cubeIdxW X_j),
          ∫⁻ z, ENNReal.ofReal (‖flatSumW (T.filter (fun P => cubeIdxW X_j P = ν_Q)) a (fun t => φ_0 t)
              (fun P u => b_prev P u * (1 - m_j P u)) z‖ ^ 2)
            ∂((volume : Measure (Space (m + 1))).toSphere.prod volume) ≤
          ENNReal.ofReal (2 * C_step3 * E * (T.card : ℝ)) := by
        have h3 := hstep3_bd D_j Z_j X_j T_rad H₀ A M_tot q_XZ N₀
          hDj100 hZj1 hZleD hXj10 hq_pos hXZ_eq rfl rfl hH0_100 (hH0_le_Trad j (by omega)) hA_pos hMtot_pos.le
          hZD_X_j (hβ_tail_X_all j (by omega)) Θ ψ U_of hΘ_max.1 hΘ_card2 hΘ_tot hψ_cd hψ_01 hψ_supp hψ_sum1 hψ_der hU_of
          T a b_prev Γ hT_sep ha (fun P _ => (hb_reg_Z P).1) (fun P _ => hb_norm P)
          (fun P _ l _ u => (hb_reg_Z P).2 l u) (fun θ hθ W => (hΓ_01 θ hθ W).2.2.2) hΓ_supp hΓ_der hMtot_bd hdense_tail
        refine h3.trans (ENNReal.ofReal_le_ofReal ?_)
        rw [hAHM]
        have h1 : (T.card : ℝ) + E * (T.card : ℝ) ≤ 2 * E * (T.card : ℝ) := by
          have hTle : (T.card : ℝ) ≤ E * (T.card : ℝ) := le_mul_of_one_le_left hT_pos.le hE1
          linarith
        calc C_step3 * ((T.card : ℝ) + E * (T.card : ℝ)) ≤ C_step3 * (2 * E * (T.card : ℝ)) :=
              mul_le_mul_of_nonneg_left h1 (by linarith)
          _ = 2 * C_step3 * E * (T.card : ℝ) := by ring
      -- Step 4: `L^1` update to `j + 1` via `hRS_bound` + `hl1_upd`!
      have hRS_cube : ∀ ν ∈ T.image (cubeIdxW Z_next),
          eLpNorm (flatSumW (T.filter (fun P => cubeIdxW Z_next P = ν)) a (fun t => φ_prev t) (maskProdW M_next (j + 1)))
            (ENNReal.ofReal (pCrit (m + 1))) ((volume : Measure (Space (m + 1))).toSphere.prod volume) ≤
          ENNReal.ofReal ((C_RS * K_log * V ^ δ_step) * ((T.filter (fun P => cubeIdxW Z_next P = ν)).card : ℝ) ^ (1 / pCrit (m + 1))) := by
        intro ν _
        let Z_rad : ℝ := 2 * ((m + 2 : ℕ) : ℝ) * Z_next
        have hZrad2 : 2 ≤ Z_rad := by
          have hm1 : (1 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos (m + 1)
          have hZ1 := hZ_1 (j + 1)
          have h1 : (2 : ℝ) ≤ 2 * ((m + 2 : ℕ) : ℝ) := by linarith
          dsimp only [Z_rad, Z_next]
          exact h1.trans (le_mul_of_one_le_right (by linarith) hZ1)
        have hD2_Zrad : ∀ r < j + 1, D_fn r ^ (2 : ℕ) ≤ Z_rad := fun r hr => by
          have h1 : D_fn r ^ (2 : ℕ) ≤ Z_next := (hD2_le_Z r).trans (hZ_mono (by omega : r + 1 ≤ j + 1))
          have h2 : Z_next ≤ Z_rad := by
            have hm1 : (1 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos (m + 1)
            dsimp only [Z_rad]
            exact le_mul_of_one_le_left (by linarith [hZ_1 (j + 1)]) (by linarith)
          exact h1.trans h2
        have hRS_raw := hRS_bound (j + 1) hj_le D_fn M_next
          (fun r _ => by linarith [hD_100 r])
          (fun r₁ _ r₂ _ hlt => (hD2_le_Z r₁).trans ((hZ_mono (by omega : r₁ + 1 ≤ r₂)).trans (hZ_le_D r₂)))
          (fun r hr => by
            dsimp only [M_next]; split_ifs with heq
            · subst heq; exact hmj_wave
            · exact hM_wave r (by omega))
          Z_rad (cubeAnchorW Z_next ν) (T.filter (fun P => cubeIdxW Z_next P = ν)) a
          hZrad2 hD2_Zrad
          (fun P hP P' hP' hne => hT_sep P (Finset.mem_filter.mp hP).1 P' (Finset.mem_filter.mp hP').1 hne)
          (fun P hP => hcube_ball (hZ_1 (j + 1)) (Finset.mem_filter.mp hP).2)
          (fun P hP => ha P (Finset.mem_filter.mp hP).1)
        refine hRS_raw.trans (ENNReal.ofReal_le_ofReal ?_)
        have hlog := hlLog_Z_le (j + 1) hj_le
        have h1 : C_RS * lLog Z_rad ^ p_RS ≤ C_RS * K_log * V ^ δ_step := by
          calc C_RS * lLog Z_rad ^ p_RS ≤ C_RS * (K_log * V ^ δ_step) := mul_le_mul_of_nonneg_left hlog (by linarith)
            _ = C_RS * K_log * V ^ δ_step := by ring
        exact mul_le_mul_of_nonneg_right h1 (by positivity)
      have hL1_next : ∑ ν ∈ T.image (cubeIdxW Z_next),
          ∫⁻ z, ENNReal.ofReal ‖flatSumW (T.filter (fun P => cubeIdxW Z_next P = ν)) a (fun t => φ_prev t) (maskProdW M_next (j + 1)) z‖
            ∂((volume : Measure (Space (m + 1))).toSphere.prod volume) ≤
          ENNReal.ofReal (C_L1_seq (j + 1) * V ^ (2 * ((j + 1 : ℕ) : ℝ) * δ_step) * mStar (m + 1) E (j + 1) * (T.card : ℝ)) := by
        let C_tail : ℝ := vol_S * ((∫ Z in {Z : Param (m + 1) | H₀ ≤ ‖Z‖}, (β Z).re) * (∫ t : ℝ, ‖φ_prev t‖) +
          ∫ t in {t : ℝ | 50 * H₀ ≤ |t|}, ‖φ_prev t‖)
        have hCtail_nn : 0 ≤ C_tail := mul_nonneg ENNReal.toReal_nonneg (add_nonneg
          (mul_nonneg (setIntegral_nonneg (isClosed_le continuous_const continuous_norm).measurableSet fun W _ => (hβ_re W).2)
            (integral_nonneg fun _ => norm_nonneg _))
          (setIntegral_nonneg (isClosed_le continuous_const continuous_abs).measurableSet fun _ _ => norm_nonneg _))
        have hbnext_cont : ∀ P ∈ T, Continuous (maskProdW M_next (j + 1) P) := fun P _ => by
          rw [hMnext_succ]; exact (hb_reg_Z P).1.continuous.mul (hmj_reg P).1.continuous
        have hupd := hl1_upd (hZ_1 (j + 1)) hA_pos hMtot_pos.le hCU_nn (by positivity) hCtail_nn hEpos hmStar_pos.le
          T a φ_prev (maskProdW M_next (j + 1)) hbnext_cont U_set hU_meas hU_sum
          (by rw [hMnext_succ]; exact hOff) hRS_cube
        refine hupd.trans (ENNReal.ofReal_le_ofReal ?_)
        -- Compute the algebra for `(C_U * A⁻¹ * M_tot)^(1/q) * (C_RS * K_log * V^δ) * #T^(1/p) + C_tail * #T`!
        have hdR : (4 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (show 4 ≤ m + 1 by omega)
        have hq_gt2 : 2 < qCrit (m + 1) := by unfold qCrit; rw [lt_div_iff₀ (by linarith)]; linarith
        have hq_pos : 0 < qCrit (m + 1) := by linarith
        have hpq : 1 / qCrit (m + 1) + 1 / pCrit (m + 1) = 1 := by
          unfold pCrit qCrit; field_simp [show ((m + 1 : ℕ) : ℝ) ≠ 0 by linarith, show ((m + 1 : ℕ) : ℝ) - 1 ≠ 0 by linarith,
            show ((m + 1 : ℕ) : ℝ) + 1 ≠ 0 by linarith]; ring
        have hAM : C_U * A⁻¹ * M_tot =
            (C_U * C_H * (10 * 13 ^ (m + 1) * C_L1_seq j + 10 * 10 ^ (m + 1)) ^ 2) *
            V ^ (δ_step + 2 * (2 * (j : ℝ) * δ_step)) *
            ((mStar (m + 1) E j) ^ 2 * E⁻¹) * (T.card : ℝ) := by
          have hAinv : A⁻¹ = H₀ * M_tot / (E * (T.card : ℝ)) := by dsimp only [A]; rw [inv_div]
          rw [hAinv]; dsimp only [H₀, M_tot]
          have hVsq : (V ^ (2 * (j : ℝ) * δ_step)) ^ 2 = V ^ (2 * (2 * (j : ℝ) * δ_step)) := by
            rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hVpos.le]; congr 1; push_cast; ring
          have hVadd : V ^ δ_step * V ^ (2 * (2 * (j : ℝ) * δ_step)) = V ^ (δ_step + 2 * (2 * (j : ℝ) * δ_step)) :=
            (Real.rpow_add hVpos _ _).symm
          have hTne : (T.card : ℝ) ≠ 0 := hT_pos.ne'
          have hEne : E ≠ 0 := hEpos.ne'
          calc C_U * (C_H * V ^ δ_step * ((10 * 13 ^ (m + 1) * C_L1_seq j + 10 * 10 ^ (m + 1)) *
                V ^ (2 * (j : ℝ) * δ_step) * mStar (m + 1) E j * (T.card : ℝ)) / (E * (T.card : ℝ))) *
                ((10 * 13 ^ (m + 1) * C_L1_seq j + 10 * 10 ^ (m + 1)) *
                  V ^ (2 * (j : ℝ) * δ_step) * mStar (m + 1) E j * (T.card : ℝ))
              = (C_U * C_H * (10 * 13 ^ (m + 1) * C_L1_seq j + 10 * 10 ^ (m + 1)) ^ 2) *
                (V ^ δ_step * (V ^ (2 * (j : ℝ) * δ_step)) ^ 2) *
                ((mStar (m + 1) E j) ^ 2 * E⁻¹) * (T.card : ℝ) := by field_simp [hTne, hEne]
            _ = _ := by rw [hVsq, hVadd]
        let c_q : ℝ := (C_U * C_H * (10 * 13 ^ (m + 1) * C_L1_seq j + 10 * 10 ^ (m + 1)) ^ 2) ^ (1 / qCrit (m + 1))
        have hterm1 : (C_U * A⁻¹ * M_tot) ^ (1 / qCrit (m + 1)) * (C_RS * K_log * V ^ δ_step) * (T.card : ℝ) ^ (1 / pCrit (m + 1)) ≤
            c_q * (C_RS * K_log) * V ^ (2 * ((j + 1 : ℕ) : ℝ) * δ_step) * mStar (m + 1) E (j + 1) * (T.card : ℝ) := by
          rw [hAM]
          have hc_nn : 0 ≤ C_U * C_H * (10 * 13 ^ (m + 1) * C_L1_seq j + 10 * 10 ^ (m + 1)) ^ 2 :=
            mul_nonneg (mul_nonneg hCU_nn (by linarith)) (sq_nonneg _)
          rw [Real.mul_rpow (by positivity) (Nat.cast_nonneg _),
            Real.mul_rpow (by positivity) (by positivity),
            Real.mul_rpow hc_nn (by positivity),
            mStar_recurrence_hd hm hEpos j, ← Real.rpow_mul hVpos.le]
          have hTpow : (T.card : ℝ) ^ (1 / qCrit (m + 1)) * (T.card : ℝ) ^ (1 / pCrit (m + 1)) = (T.card : ℝ) := by
            rw [← Real.rpow_add hT_pos, hpq, Real.rpow_one]
          have hVpow_le : V ^ ((δ_step + 2 * (2 * (j : ℝ) * δ_step)) * (1 / qCrit (m + 1))) * V ^ δ_step ≤
              V ^ (2 * ((j + 1 : ℕ) : ℝ) * δ_step) := by
            rw [← Real.rpow_add hVpos]
            refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
            have h1q : 1 / qCrit (m + 1) ≤ 1 := by rw [div_le_one hq_pos]; linarith
            have h2q : 2 / qCrit (m + 1) ≤ 1 := by rw [div_le_one hq_pos]; linarith
            have h_eq : (δ_step + 2 * (2 * (j : ℝ) * δ_step)) * (1 / qCrit (m + 1)) =
                δ_step * (1 / qCrit (m + 1)) + (2 * (j : ℝ) * δ_step) * (2 / qCrit (m + 1)) := by ring
            rw [h_eq]; push_cast
            have ha1 : δ_step * (1 / qCrit (m + 1)) ≤ δ_step := mul_le_of_le_one_right hδstep_pos.le h1q
            have ha2 : 2 * (j : ℝ) * δ_step * (2 / qCrit (m + 1)) ≤ 2 * (j : ℝ) * δ_step :=
              mul_le_of_le_one_right (by positivity) h2q
            linarith
          have heq1 : c_q * V ^ ((δ_step + 2 * (2 * (j : ℝ) * δ_step)) * (1 / qCrit (m + 1))) *
              mStar (m + 1) E (j + 1) * (T.card : ℝ) ^ (1 / qCrit (m + 1)) * (C_RS * K_log * V ^ δ_step) *
              (T.card : ℝ) ^ (1 / pCrit (m + 1)) =
              c_q * (C_RS * K_log) * (V ^ ((δ_step + 2 * (2 * (j : ℝ) * δ_step)) * (1 / qCrit (m + 1))) * V ^ δ_step) *
              mStar (m + 1) E (j + 1) * ((T.card : ℝ) ^ (1 / qCrit (m + 1)) * (T.card : ℝ) ^ (1 / pCrit (m + 1))) := by ring
          rw [heq1, hTpow]
          have hmStar1_nn : 0 ≤ mStar (m + 1) E (j + 1) := by
            rw [mStar_closed_form (by omega) hEpos (j + 1)]; positivity
          have hcq_nn : 0 ≤ c_q := Real.rpow_nonneg hc_nn _
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hVpow_le (by positivity)) hmStar1_nn) (Nat.cast_nonneg _)
        have hterm2 : C_tail * (T.card : ℝ) ≤
            1 * V ^ (2 * ((j + 1 : ℕ) : ℝ) * δ_step) * mStar (m + 1) E (j + 1) * (T.card : ℝ) := by
          have hV1 : (1 : ℝ) ≤ V ^ (2 * ((j + 1 : ℕ) : ℝ) * δ_step) := Real.one_le_rpow (by linarith) (by positivity)
          have hct := hCtail_le_mStar (j + 1)
          have hmStar1_nn : 0 ≤ mStar (m + 1) E (j + 1) := by
            rw [mStar_closed_form (by omega) hEpos (j + 1)]; positivity
          have : C_tail ≤ 1 * V ^ (2 * ((j + 1 : ℕ) : ℝ) * δ_step) * mStar (m + 1) E (j + 1) := by
            rw [one_mul]; exact hct.trans (le_mul_of_one_le_left hmStar1_nn hV1)
          exact mul_le_mul_of_nonneg_right this (Nat.cast_nonneg _)
        calc _ ≤ c_q * (C_RS * K_log) * V ^ (2 * ((j + 1 : ℕ) : ℝ) * δ_step) * mStar (m + 1) E (j + 1) * (T.card : ℝ) +
              1 * V ^ (2 * ((j + 1 : ℕ) : ℝ) * δ_step) * mStar (m + 1) E (j + 1) * (T.card : ℝ) := add_le_add hterm1 hterm2
          _ = C_L1_seq (j + 1) * V ^ (2 * ((j + 1 : ℕ) : ℝ) * δ_step) * mStar (m + 1) E (j + 1) * (T.card : ℝ) := by
              dsimp only [C_L1_seq, cL1SeqW, c_q]; ring
      refine ⟨M_next, ?_, ?_, ?_, ?_, hL1_next⟩
      · intro r hr; dsimp only [M_next]; split_ifs with heq
        · subst heq; exact hmj_wave
        · exact hM_wave r (by omega)
      · intro r hr; dsimp only [M_next]; split_ifs with heq
        · subst heq; exact hmj_norm
        · exact hM_norm r (by omega)
      · intro r hr; dsimp only [M_next]; split_ifs with heq
        · subst heq; exact hmj_reg
        · exact hM_reg r (by omega)
      · intro r hr
        by_cases heq : r = j
        · rw [heq]
          have hsub : (fun P u => maskProdW M_next j P u - maskProdW M_next (j + 1) P u) =
              fun P u => b_prev P u * (1 - m_j P u) := by
            funext P u; rw [hMnext_eq j le_rfl, hMnext_succ]; dsimp only [b_prev]; ring
          rw [hsub]; exact hL2_j
        · have hlt : r < j := by omega
          have hsub : (fun P u => maskProdW M_next r P u - maskProdW M_next (r + 1) P u) =
              fun P u => maskProdW M_prev r P u - maskProdW M_prev (r + 1) P u := by
            funext P u; rw [hMnext_eq r (by omega), hMnext_eq (r + 1) (by omega)]
          rw [hsub]; exact hM_l2 r hlt
  -- Conclude from `hind k le_rfl`!
  obtain ⟨M_fin, _, _, hM_reg, hM_l2, hM_l1⟩ := hind k le_rfl
  refine ⟨maskProdW M_fin, fun _ _ => rfl, ?_, ?_, ?_, ?_⟩
  · -- `maskRegW Cb (D_fn i) (b i - b (i + 1))`
    intro i hi
    have hsub : (fun P u => maskProdW M_fin i P u - maskProdW M_fin (i + 1) P u) =
        fun P u => maskProdW M_fin i P u * (1 - M_fin i P u) := by
      funext P u; dsimp only [maskProdW]; ring
    rw [hsub]
    have hbi := maskRegW_prod_iter hCcap0 hmask_mul D_fn M_fin i
      (fun r hr => by linarith [hD_100 r]) (fun r₁ _ r₂ _ h => hD_mono h)
      (fun r hr => hM_reg r (by omega)) (D_fn i) (by linarith [hD_100 i]) (fun r hr => hD_mono (by omega))
    have h1m := maskRegW_one_sub hCcap0 (by linarith [hD_100 i]) (hM_reg i hi)
    have hprod := hmask_mul (maskIterTable_nonneg hCcap0 i) (fun r => by linarith [hCcap1 r])
      (by linarith [hD_100 i]) le_rfl hbi h1m
    exact maskRegW_mono_C (hCb_ge_diff i (by omega)) (fun r => le_trans zero_le_one (hCb1 r))
      (by linarith [hD_100 i]) le_rfl hprod
  · -- `maskRegW Cb Dk (b k)`
    have hbk := maskRegW_prod_iter hCcap0 hmask_mul D_fn M_fin k
      (fun r hr => by linarith [hD_100 r]) (fun r₁ _ r₂ _ h => hD_mono h) hM_reg Dk
      (by dsimp only [Dk]; split_ifs; exact le_rfl; linarith [hD_100 (k - 1)])
      (fun r hr => by
        dsimp only [Dk]; split_ifs with hk0
        · omega
        · exact hD_mono (by omega))
    exact maskRegW_mono_C (hCb_ge_iter k le_rfl) (fun r => le_trans zero_le_one (hCb1 r))
      (by dsimp only [Dk]; split_ifs; norm_num; linarith [hD_100 (k - 1)]) le_rfl hbk
  · -- `L^2` bound for each `i < k`:
    intro i hi
    have hrew : (fun t => profileW (m + 1) χ t) = fun t => φ_0 t := funext fun t => (hφ0_eq t).symm
    rw [hrew]
    refine (hM_l2 i hi).trans (ENNReal.ofReal_le_ofReal ?_)
    have hV1 : (1 : ℝ) ≤ V ^ ε := Real.one_le_rpow (by linarith) hε.le
    have hC1 : 2 * C_step3 ≤ C_out_fin := hCfin_l
    have h1 : 2 * C_step3 ≤ C_out_fin * V ^ ε := hC1.trans (le_mul_of_one_le_right (by linarith) hV1)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hEpos.le) (Nat.cast_nonneg _)
  · -- Final `L^1` bound at `Z = Z_fin` with `profileW (m + 1) χ = φ_0` via `young_l1_flatSum_hd`!
    have hrew : (fun t => profileW (m + 1) χ t) = fun t => φ_0 t := funext fun t => (hφ0_eq t).symm
    rw [hrew]
    have hrepro_1 : ∀ x w : ℝ, ∫ s : ℝ, φ_0 (x - s) * φ_prev (s - w) = φ_0 (x - w) := fun x w => by
      have h := hrepro_inner φ_0 φ_prev (δ := δ) (η := 0) (by simpa using hδ_pos.le)
        (fun ρ hρ => by simpa using hφ_repro δ hδ_pos hδ_le_cin ρ 0 hρ (by simpa using hδ_pos.le)) x w
      simpa [ePhase] using h
    have hbk_cont : ∀ P ∈ T, Continuous (maskProdW M_fin k P) := fun P _ =>
      (maskRegW_prod_iter hCcap0 hmask_mul D_fn M_fin k
        (fun r hr => by linarith [hD_100 r]) (fun r₁ _ r₂ _ h => hD_mono h) hM_reg Dk
        (by dsimp only [Dk]; split_ifs; exact le_rfl; linarith [hD_100 (k - 1)])
        (fun r hr => by dsimp only [Dk]; split_ifs with hk0; omega; exact hD_mono (by omega)) P).1.continuous
    have hy : ∑ ν ∈ T.image (cubeIdxW Z_fin),
        ∫⁻ z, ENNReal.ofReal ‖flatSumW (T.filter (fun P => cubeIdxW Z_fin P = ν)) a (fun t => φ_0 t) (maskProdW M_fin k) z‖
          ∂((volume : Measure (Space (m + 1))).toSphere.prod volume) ≤
        ENNReal.ofReal I_φ0 * ∑ ν ∈ T.image (cubeIdxW Z_fin),
          ∫⁻ z, ENNReal.ofReal ‖flatSumW (T.filter (fun P => cubeIdxW Z_fin P = ν)) a (fun t => φ_prev t) (maskProdW M_fin k) z‖
            ∂((volume : Measure (Space (m + 1))).toSphere.prod volume) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun ν _ => young_l1_flatSum_hd φ_0 φ_prev hrepro_1 _ a _
        (fun P hP => hbk_cont P (Finset.mem_filter.mp hP).1)
    refine hy.trans ((mul_le_mul_right hM_l1 _).trans ?_)
    rw [← ENNReal.ofReal_mul (by linarith)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hVpow : V ^ (2 * (k : ℝ) * δ_step) ≤ V ^ ε := Real.rpow_le_rpow_of_exponent_le (by linarith) hδstep_eps
    have hC2 : I_φ0 * C_L1_seq k ≤ C_out_fin := hCfin_r
    have hmStar_nn : 0 ≤ mStar (m + 1) E k := by
      rw [mStar_closed_form (by omega) hEpos k]; positivity
    calc I_φ0 * (C_L1_seq k * V ^ (2 * (k : ℝ) * δ_step) * mStar (m + 1) E k * (T.card : ℝ))
        = (I_φ0 * C_L1_seq k) * V ^ (2 * (k : ℝ) * δ_step) * mStar (m + 1) E k * (T.card : ℝ) := by ring
      _ ≤ C_out_fin * V ^ ε * mStar (m + 1) E k * (T.card : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul hC2 hVpow (by positivity) (by linarith)) hmStar_nn) (Nat.cast_nonneg _)

end

end LocalIterWireHD
end

/-! ### Bridge Wiring All 18 Verified HD Building Blocks into `local_iteration` -/
section
open Finset MeasureTheory Set Classical Filter FourierTransform ZeroLossLocalSmoothing ZeroLossLocalSmoothing.Proofs
open scoped ENNReal ContDiff RealInnerProductSpace FourierTransform SchwartzMap

namespace HighDimBridge

noncomputable section

private lemma bridge_householder_hd {m : ℕ} (θ : Space (m + 1)) (hθ : θ ∈ unitSphere (m + 1)) :
    ∃ U : Space (m + 1) ≃ₗᵢ[ℝ] Space (m + 1),
      U (EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ)) = θ := by
  have hw : ‖θ‖ = 1 := by rwa [unitSphere, mem_sphere_zero_iff_norm] at hθ
  let e₀ : Space (m + 1) := EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ)
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  by_cases hwe : θ = e₀
  · exact ⟨LinearIsometryEquiv.refl ℝ (Space (m + 1)), hwe.symm⟩
  · let v : Space (m + 1) := e₀ - θ
    have hv0 : v ≠ 0 := sub_ne_zero.mpr (Ne.symm hwe)
    have hvn2 : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hv0)
    let T : Space (m + 1) →ₗ[ℝ] Space (m + 1) :=
      LinearMap.id - ((2 / ‖v‖ ^ 2 : ℝ) • (innerSL ℝ v : Space (m + 1) →ₗ[ℝ] ℝ)).smulRight v
    have hT_apply : ∀ x : Space (m + 1), T x = x - (2 / ‖v‖ ^ 2 * inner ℝ v x) • v := by
      intro x; simp [T]
    have hT_inv : Function.Involutive T := by
      intro x
      rw [hT_apply, hT_apply, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
      have hsimp : 2 / ‖v‖ ^ 2 * (inner ℝ v x - 2 / ‖v‖ ^ 2 * inner ℝ v x * ‖v‖ ^ 2) =
          -(2 / ‖v‖ ^ 2 * inner ℝ v x) := by field_simp [hvn2]; ring
      rw [hsimp, neg_smul, sub_neg_eq_add, sub_add_cancel]
    have hT_norm : ∀ x : Space (m + 1), ‖T x‖ = ‖x‖ := by
      intro x
      have hsq : ‖T x‖ ^ 2 = ‖x‖ ^ 2 := by
        rw [hT_apply, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
          real_inner_smul_right, real_inner_comm x v]
        field_simp [hvn2]; ring
      nlinarith [norm_nonneg (T x), norm_nonneg x]
    let U : Space (m + 1) ≃ₗᵢ[ℝ] Space (m + 1) :=
      { LinearEquiv.ofInvolutive T hT_inv with norm_map' := hT_norm }
    refine ⟨U, ?_⟩
    change T e₀ = θ
    rw [hT_apply]
    have hvn : ‖v‖ ^ 2 = 2 * inner ℝ v e₀ := by
      dsimp only [v]; rw [norm_sub_sq_real, he₀, hw, inner_sub_left, real_inner_self_eq_norm_sq, he₀, real_inner_comm θ e₀]
      ring
    have hcoeff : 2 / ‖v‖ ^ 2 * inner ℝ v e₀ = 1 := by
      rw [hvn]; field_simp [show inner ℝ v e₀ ≠ 0 by intro h0; rw [h0, mul_zero] at hvn; exact hvn2 hvn]
    rw [hcoeff, one_smul]; dsimp only [v]; abel

private lemma capOmegaU_eq_W {m : ℕ} (D : ℝ) (U : Space (m + 1) ≃ₗᵢ[ℝ] Space (m + 1)) (v : Space m) :
    CapCoordHD.capOmegaU D U v = LocalIterWireHD.capOmegaUW D U v := by
  dsimp only [CapCoordHD.capOmegaU, LocalIterWireHD.capOmegaUW]; congr 1

private lemma capOmegaU_eq_S {m : ℕ} (D : ℝ) (U : Space (m + 1) ≃ₗᵢ[ℝ] Space (m + 1)) (v : Space m) :
    CapCoordHD.capOmegaU D U v = Step1HD.capOmegaUS D U v := by
  dsimp only [CapCoordHD.capOmegaU, Step1HD.capOmegaUS]; simp only [one_div]; congr 1

private lemma capOmegaU_eq_F {m : ℕ} (D : ℝ) (U : Space (m + 1) ≃ₗᵢ[ℝ] Space (m + 1)) (v : Space m) :
    CapCoordHD.capOmegaU D U v = Step3FullHD.capOmegaUF D U v := by
  dsimp only [CapCoordHD.capOmegaU, Step3FullHD.capOmegaUF]; congr 1

private lemma capOmegaU_eq_A {m : ℕ} (D : ℝ) (U : Space (m + 1) ≃ₗᵢ[ℝ] Space (m + 1)) (v : Space m) :
    CapCoordHD.capOmegaU D U v = Step3AssembleHD.capOmegaUA D U v := by
  dsimp only [CapCoordHD.capOmegaU, Step3AssembleHD.capOmegaUA]; congr 1

private lemma capOmegaU_eq_32 {m : ℕ} (D : ℝ) (U : Space (m + 1) ≃ₗᵢ[ℝ] Space (m + 1)) (v : Space m) :
    CapCoordHD.capOmegaU D U v = Step3Part2HD.capOmegaU32 D U v := by
  dsimp only [CapCoordHD.capOmegaU, Step3Part2HD.capOmegaU32]; congr 1

private lemma capOmegaUS_eq_UA {m : ℕ} (D : ℝ) (U : Space (m + 1) ≃ₗᵢ[ℝ] Space (m + 1)) (v : Space m) :
    Step1HD.capOmegaUS D U v = Step3AssembleHD.capOmegaUA D U v :=
  (capOmegaU_eq_S D U v).symm.trans (capOmegaU_eq_A D U v)

private lemma fourier1_h_eq_W (f : ℝ → ℂ) (ρ : ℝ) :
    StepHelpersHD.fourier1_h f ρ = LocalIterWireHD.fourier1W f ρ := rfl

private lemma flatSumS_eq_W {d : ℕ} (S : Finset (Param d)) (a : Param d → ℂ) (φ : ℝ → ℂ)
    (b : Param d → Space d → ℂ) (z : Metric.sphere (0 : Space d) 1 × ℝ) :
    Step1HD.flatSumS S a φ b z = LocalIterWireHD.flatSumW S a φ b z :=
  Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _

private lemma flatSum2_eq_W {d : ℕ} (S : Finset (Param d)) (a : Param d → ℂ) (φ : ℝ → ℂ)
    (b : Param d → Space d → ℂ) (z : Metric.sphere (0 : Space d) 1 × ℝ) :
    Step2HD.flatSum2 S a φ b z = LocalIterWireHD.flatSumW S a φ b z :=
  Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _

private lemma flatSumF_eq_A {d : ℕ} (S : Finset (Param d)) (a : Param d → ℂ) (φ : ℝ → ℂ)
    (b : Param d → Space d → ℂ) (z : Metric.sphere (0 : Space d) 1 × ℝ) :
    Step3FullHD.flatSumF S a φ b z = Step3AssembleHD.flatSumA S a φ b z :=
  Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _

private lemma filterS_eq_W {d : ℕ} (T : Finset (Param d)) (Z : ℝ) (ν : (Fin d → ℤ) × ℤ) :
    T.filter (fun P => Step1HD.cubeIdxS Z P = ν) = T.filter (fun P => LocalIterWireHD.cubeIdxW Z P = ν) :=
  Finset.filter_congr fun _ _ => Iff.rfl

private lemma filter2_eq_W {d : ℕ} (T : Finset (Param d)) (Z : ℝ) (ν : (Fin d → ℤ) × ℤ) :
    T.filter (fun P => Step2HD.cubeIdx2 Z P = ν) = T.filter (fun P => LocalIterWireHD.cubeIdxW Z P = ν) :=
  Finset.filter_congr fun _ _ => Iff.rfl

private lemma cubeAnchorS_eq_W {d : ℕ} (Z : ℝ) :
    Step1HD.cubeAnchorS (d := d) Z = LocalIterWireHD.cubeAnchorW Z := rfl

private lemma capOmegaSmooth_eq_A {m : ℕ} (D : ℝ) (U : Space (m + 1) ≃ₗᵢ[ℝ] Space (m + 1)) :
    Step1HD.capOmegaSmooth D U = Step3AssembleHD.capOmegaSmoothA D U := by
  funext v; dsimp only [Step1HD.capOmegaSmooth, Step3AssembleHD.capOmegaSmoothA, Step1HD.capPhiSmooth, Step3AssembleHD.capPhiSmoothA]
  simp only [one_div]; congr 1

private lemma capOmegaSmoothF_eq_A {m : ℕ} (D : ℝ) (U : Space (m + 1) ≃ₗᵢ[ℝ] Space (m + 1)) :
    Step3FullHD.capOmegaSmoothF D U = Step3AssembleHD.capOmegaSmoothA D U := by
  funext v; dsimp only [Step3FullHD.capOmegaSmoothF, Step3AssembleHD.capOmegaSmoothA, Step3FullHD.capPhiSmoothF, Step3AssembleHD.capPhiSmoothA]
  simp only [one_div]; congr 1

private lemma maskProdW_eq_D {d : ℕ} (M : ℕ → Param d → Space d → ℂ) :
    ∀ j, LocalIterWireHD.maskProdW M j = RSHD.maskProdD M j
  | 0 => rfl
  | r + 1 => by
    funext P u
    dsimp only [LocalIterWireHD.maskProdW, RSHD.maskProdD]
    rw [maskProdW_eq_D M r]

private lemma scaleZNat_eq_W (d B_nat V_nat : ℕ) :
    ∀ i, OuterHD.scaleZNat d B_nat V_nat i = LocalIterWireHD.scaleZNatW d B_nat V_nat i
  | 0 => rfl
  | i + 1 => by
    dsimp only [OuterHD.scaleZNat, LocalIterWireHD.scaleZNatW]
    rw [scaleZNat_eq_W d B_nat V_nat i]

private lemma scaleDNat_eq_W (d B_nat V_nat : ℕ) :
    ∀ i, OuterHD.scaleDNat d B_nat V_nat i = LocalIterWireHD.scaleDNatW d B_nat V_nat i
  | 0 => rfl
  | i + 1 => by
    dsimp only [OuterHD.scaleDNat, LocalIterWireHD.scaleDNatW]
    rw [scaleZNat_eq_W d B_nat V_nat i]

private lemma scaleXNat_eq_W (d B_nat V_nat : ℕ) :
    ∀ i, OuterHD.scaleXNat d B_nat V_nat i = LocalIterWireHD.scaleXNatW d B_nat V_nat i
  | 0 => rfl
  | i + 1 => by
    dsimp only [OuterHD.scaleXNat, LocalIterWireHD.scaleXNatW]
    rw [scaleDNat_eq_W d B_nat V_nat (i + 1)]

private lemma scaleZNatL_eq_W (d B_nat V_nat : ℕ) :
    ∀ i, LocalIterAssembleHD.scaleZNatL d B_nat V_nat i = LocalIterWireHD.scaleZNatW d B_nat V_nat i
  | 0 => rfl
  | i + 1 => by
    dsimp only [LocalIterAssembleHD.scaleZNatL, LocalIterWireHD.scaleZNatW]
    rw [scaleZNatL_eq_W d B_nat V_nat i]

private lemma scaleDNatL_eq_W (d B_nat V_nat : ℕ) :
    ∀ i, LocalIterAssembleHD.scaleDNatL d B_nat V_nat i = LocalIterWireHD.scaleDNatW d B_nat V_nat i
  | 0 => rfl
  | i + 1 => by
    dsimp only [LocalIterAssembleHD.scaleDNatL, LocalIterWireHD.scaleDNatW]
    rw [scaleZNatL_eq_W d B_nat V_nat i]

private lemma scaleXNatL_eq_W (d B_nat V_nat : ℕ) :
    ∀ i, LocalIterAssembleHD.scaleXNatL d B_nat V_nat i = LocalIterWireHD.scaleXNatW d B_nat V_nat i
  | 0 => rfl
  | i + 1 => by
    dsimp only [LocalIterAssembleHD.scaleXNatL, LocalIterWireHD.scaleXNatW]
    rw [scaleDNatL_eq_W d B_nat V_nat (i + 1)]

private lemma bridge_step3_l2 {m : ℕ} (hm : 3 ≤ m)
    (φ_base φ_prev : SchwartzMap ℝ ℂ) (c_in C_out : ℝ) (hcin : 0 < c_in) (hcc : c_in < C_out)
    (hφb_cs : HasCompactSupport (fun ρ => LocalIterWireHD.fourier1W (fun t => φ_base t) ρ))
    (hφb_supp : ∀ ρ, LocalIterWireHD.fourier1W (fun t => φ_base t) ρ ≠ 0 → c_in ≤ |ρ| ∧ |ρ| ≤ C_out)
    (hφp_cs : HasCompactSupport (fun ρ => LocalIterWireHD.fourier1W (fun t => φ_prev t) ρ))
    (ζ : ℝ → ℝ) (hζ_cd : ContDiff ℝ (∞ : WithTop ℕ∞) ζ)
    (hζ_01 : ∀ x, 0 ≤ ζ x ∧ ζ x ≤ 1) (hζ_supp : ∀ x, ζ x ≠ 0 → |x| ≤ 2)
    (hζ_sum1 : ∀ (x : ℝ) (S : Finset ℤ), (∀ n ∈ Finset.Icc (⌊x⌋ - 2) (⌊x⌋ + 2), n ∈ S) → ∑ n ∈ S, ζ (x - (n : ℝ)) = 1)
    (β : SchwartzMap (Param (m + 1)) ℂ) (hβ_re : ∀ W, 0 ≤ (β W).re)
    (δ : ℝ) (hδ : 0 < δ)
    (hrepro : ∀ ρ η, LocalIterWireHD.fourier1W (fun t => φ_base t) ρ ≠ 0 → |η| ≤ δ →
      LocalIterWireHD.fourier1W (fun t => φ_prev t) (ρ - η) = 1)
    (J : ℕ) (hJ : 1 ≤ J) (C_cap C_b : ℕ → ℝ) (hCcap1 : ∀ j, 1 ≤ C_cap j) (hCb1 : ∀ j, 1 ≤ C_b j) :
    ∃ C_step3 : ℝ, 1 ≤ C_step3 ∧
      ∀ (D Z X T_rad H₀ A M_tot : ℝ) (q_XZ N₀ : ℕ),
        100 ≤ D → 1 ≤ Z → Z ≤ D → 10 ≤ X → 1 ≤ q_XZ → X = (q_XZ : ℝ) * Z →
        T_rad = (100 * ((m + 2 : ℕ) : ℝ) * X) ^ 2 → N₀ = Nat.ceil (100 * ((m + 2 : ℕ) : ℝ) * X) →
        100 ≤ H₀ → H₀ ≤ T_rad → 0 < A → 0 ≤ M_tot →
        (Z / D) ^ (2 * J) * (4 * ((m + 2 : ℕ) : ℝ) * X) ^ (m + 2) ≤ 1 →
        ((∫ W in {W : Param (m + 1) | H₀ ≤ ‖W‖}, (β W).re) +
          ∑ r ∈ Finset.Ico 1 J, ∫ W in {W : Param (m + 1) | H₀ ≤ ‖W‖}, ‖iteratedFDeriv ℝ r (fun Q => β Q) W‖) ^ 2 *
          (4 * ((m + 2 : ℕ) : ℝ) * X) ^ (m + 2) ≤ 1 →
        ∀ (Θ : Finset (Space (m + 1))) (ψ : Space (m + 1) → Space (m + 1) → ℝ)
          (U_of : Space (m + 1) → (Space (m + 1) ≃ₗᵢ[ℝ] Space (m + 1))),
          (∀ θ ∈ Θ, θ ∈ unitSphere (m + 1)) →
          (∀ u : Space (m + 1), (Θ.filter (fun θ => ‖u - θ‖ ≤ 2 / D)).card ≤ 5 ^ (m + 1)) →
          (Θ.card : ℝ) ≤ 10 ^ (m + 1) * D ^ m →
          (∀ θ ∈ Θ, ContDiff ℝ (∞ : WithTop ℕ∞) (ψ θ)) →
          (∀ θ ∈ Θ, ∀ u, 0 ≤ ψ θ u ∧ ψ θ u ≤ 1) →
          (∀ θ ∈ Θ, ∀ u, ψ θ u ≠ 0 → ‖u - θ‖ ≤ 2 / D) →
          (∀ u ∈ unitSphere (m + 1), ∑ θ ∈ Θ, ψ θ u = 1) →
          (∀ θ ∈ Θ, ∀ j ≤ m + 1, ∀ u, ‖iteratedFDeriv ℝ j (ψ θ) u‖ ≤ C_cap j * D ^ j) →
          (∀ θ ∈ Θ, U_of θ (EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ)) = θ) →
          ∀ (T : Finset (Param (m + 1))) (a : Param (m + 1) → ℂ)
            (b_prev : Param (m + 1) → Space (m + 1) → ℂ)
            (Γ : Space (m + 1) → SchwartzMap (Param (m + 1)) ℂ),
            IsParamSeparated 1 T → (∀ P ∈ T, ‖a P‖ ≤ 1) →
            (∀ P ∈ T, ContDiff ℝ (∞ : WithTop ℕ∞) (b_prev P)) →
            (∀ P ∈ T, ∀ u, ‖b_prev P u‖ ≤ 1) →
            (∀ P ∈ T, ∀ j ≤ m + 1, ∀ u, ‖iteratedFDeriv ℝ j (b_prev P) u‖ ≤ C_b j * Z ^ j) →
            (∀ θ ∈ Θ, ∀ W, ‖Γ θ W‖ ≤ 1) →
            (∀ θ ∈ Θ, ∀ ξ : Space (m + 1), ∀ τ : ℝ,
              (∫ W : Param (m + 1), Γ θ W * ePhase (-(inner ℝ W.1 ξ + W.2 * τ))) ≠ 0 → ‖ξ‖ ≤ δ ∧ |τ| ≤ δ) →
            (∀ θ ∈ Θ, ∀ r : ℕ, ∀ W : Param (m + 1),
              ‖iteratedFDeriv ℝ r (fun P => Γ θ P) W‖ ≤ ∫ W' : Param (m + 1), ‖iteratedFDeriv ℝ r (fun Q => β Q) W'‖) →
            let all : Finset (((Fin (m + 1) → ℤ) × ℤ) × ℤ) := T.image (LocalIterWireHD.cubeIdxW Z) ×ˢ Finset.Icc (-(N₀ : ℤ)) (N₀ : ℤ)
            let P_idx : ((Fin (m + 1) → ℤ) × ℤ) × ℤ → Param (m + 1) := fun I => LocalIterWireHD.cubeAnchorW Z I.1 + ((0 : Space (m + 1)), (I.2 : ℝ))
            let hC : Space (m + 1) → ((Fin (m + 1) → ℤ) × ℤ) → Space m → ℝ → ℂ := fun θ ν v t =>
              ∑ P ∈ T.filter (fun P => LocalIterWireHD.cubeIdxW Z P = ν), a P * b_prev P (LocalIterWireHD.capOmegaUW D (U_of θ) v) *
                φ_prev (t - piProj (LocalIterWireHD.capOmegaUW D (U_of θ) v) (P - LocalIterWireHD.cubeAnchorW Z ν))
            let α : Space (m + 1) → (((Fin (m + 1) → ℤ) × ℤ) × ℤ) → ℝ := fun θ I =>
              (∫ v in {w : Space m | ‖w‖ < 3}, ∫ t : ℝ, (1 + |(I.2 : ℝ) - t|) ^ (-12 : ℝ) * ‖hC θ I.1 v t‖) +
              (Z / D) * ∑ P ∈ T.filter (fun P => LocalIterWireHD.cubeIdxW Z P = I.1),
                (1 + |(I.2 : ℝ) - piProj θ (P - LocalIterWireHD.cubeAnchorW Z I.1)|) ^ (-12 : ℝ)
            let dense : Space (m + 1) → Finset (((Fin (m + 1) → ℤ) × ℤ) × ℤ) := fun θ =>
              all.filter (fun I => ∃ H : ℝ, H₀ ≤ H ∧ H ≤ T_rad ∧
                A * H < ∑ I' ∈ all.filter (fun I' => LocalIterWireHD.euclidNormW (LocalIterWireHD.chartLW D θ (P_idx I') - LocalIterWireHD.chartLW D θ (P_idx I)) < H), α θ I')
            (D⁻¹ ^ m * ∑ θ ∈ Θ, ∑ I ∈ all, α θ I ≤ M_tot) →
            (∀ θ ∈ Θ, ∀ I ∈ dense θ, ∀ W : Param (m + 1), LocalIterWireHD.euclidNormW (W - LocalIterWireHD.chartLW D θ (P_idx I)) ≤ 20 →
              ‖(1 : ℂ) - Γ θ W‖ ≤ ∫ W' in {W' : Param (m + 1) | H₀ ≤ ‖W'‖}, (β W').re ∧
              ∀ r : ℕ, ‖iteratedFDeriv ℝ (r + 1) (fun P => Γ θ P) W‖ ≤
                ∫ W' in {W' : Param (m + 1) | H₀ ≤ ‖W'‖}, ‖iteratedFDeriv ℝ (r + 1) (fun Q => β Q) W'‖) →
            let m_next : Param (m + 1) → Space (m + 1) → ℂ := fun P u =>
              ∑ θ ∈ Θ, ((ψ θ u : ℝ) : ℂ) * Γ θ (LocalIterWireHD.chartLW D θ P)
            ∑ ν_Q ∈ T.image (LocalIterWireHD.cubeIdxW X),
              ∫⁻ z, ENNReal.ofReal (‖LocalIterWireHD.flatSumW (T.filter (fun P => LocalIterWireHD.cubeIdxW X P = ν_Q)) a (fun t => φ_base t)
                  (fun P u => b_prev P u * (1 - m_next P u)) z‖ ^ 2)
                ∂((volume : Measure (Space (m + 1))).toSphere.prod volume) ≤
              ENNReal.ofReal (C_step3 * ((T.card : ℝ) + A * H₀ * M_tot)) := by
  obtain ⟨C_Φ, hCΦ1, hCΦ⟩ := Step1HD.capPhi_deriv_bounds m
  obtain ⟨C_h1, hCh1, hstep1_hC_raw⟩ := Step1HD.step1_hC_deriv_bound_hd C_Φ C_b hCΦ1 hCΦ hCb1 φ_prev
    (fun j => StepHelpersHD.exists_deriv_repro_kernel_1d φ_prev hφp_cs j)
  obtain ⟨C_hr, hChr, hstep1_hCr_raw⟩ := Step1HD.step1_hCr_deriv_bound_hd C_Φ C_b hCΦ1 hCΦ hCb1 φ_prev J
  obtain ⟨C_nd, hCnd, hstep3_nd_raw⟩ :=
    Step3Part2HD.step3_non_dense_l2_hd (ι := ((Fin (m + 1) → ℤ) × ℤ) × ℤ) hm φ_base c_in C_out hcin hcc hφb_supp
      (fun f g τ₁ τ₂ hfc hfcs hgc hgcs => StepTaylorHD.plancherel_1d_conv_inner φ_base hφb_cs hfc hfcs hgc hgcs τ₁ τ₂)
      (OscHD.osc_integral_bound_hd m hm c_in C_out hcin hcc)
      (fun D hD U θ hU P v => by
        rw [← capOmegaU_eq_32 D U v]
        exact CapCoordHD.piProj_capOmegaU (by linarith) U θ hU P v)
      (fun D hD U θ hθ hU ΔP => Step3HD.osc_norm_eq_euclidNorm3 (by linarith) U θ hθ hU ΔP)
      (fun all x α x₀ A H₀ T_rad hA hH0 hT hα hnd => by
        have hs : -((m : ℝ) / 2) = -sDecay (m + 1) := by unfold sDecay; push_cast; ring
        rw [hs]
        exact Regime2BallsHD.non_dense_dyadic_sum (by omega) all x α x₀ A H₀ T_rad hA hH0 hT hα hnd)
  have hrepro_1 : ∀ x w : ℝ, ∫ s : ℝ, φ_base (x - s) * φ_prev (s - w) = φ_base (x - w) := fun x w => by
    have h0 : ∀ ρ : ℝ, StepHelpersHD.fourier1_h (fun t => φ_base t) ρ ≠ 0 →
        StepHelpersHD.fourier1_h (fun t => φ_prev t) (ρ - 0) = 1 := fun ρ hρ => by
      rw [fourier1_h_eq_W] at hρ ⊢
      exact hrepro ρ 0 hρ (by simpa using hδ.le)
    have h := StepHelpersHD.conv_repro_inner_1d φ_base φ_prev (δ := δ) (η := 0) (by simpa using hδ.le) h0 x w
    simpa [ePhase] using h
  have hca_SA : ∀ Z ν, Step1HD.cubeAnchorS (d := m + 1) Z ν = Step3AssembleHD.cubeAnchorA Z ν := fun _ _ => rfl
  have hcl_SA : ∀ D θ P, Step1HD.chartLS (d := m + 1) D θ P = Step3AssembleHD.chartLA D θ P := fun _ _ _ => rfl
  have hpc_SA : ∀ a P, Step1HD.paramCoordS (m + 1) a P = Step3AssembleHD.paramCoordA (m + 1) a P := fun _ _ => rfl
  have hcf_FA : ∀ D θ P, Step3FullHD.chartLF (d := m + 1) D θ P = Step3AssembleHD.chartLA D θ P := fun _ _ _ => rfl
  have hff_FA : ∀ S a φ b z, Step3FullHD.flatSumF (d := m + 1) S a φ b z = Step3AssembleHD.flatSumA S a φ b z :=
    fun S a φ b z => flatSumF_eq_A S a φ b z
  obtain ⟨C_step3, hCstep3_1, hstep3⟩ :=
    Step3AssembleHD.step3_single_step_l2_hd hm φ_base φ_prev ζ hζ_cd hζ_01 hζ_supp hζ_sum1 β hβ_re δ hδ
      hrepro_1
      (fun v_b hvb x w => StepHelpersHD.conv_repro_bandlimited_1d φ_base φ_prev v_b hδ hvb hrepro x w)
      (fun Γ hΓ W₀ r u => SliceFourierHD.schwartz_slice_deriv_fourier_supp Γ hδ hΓ W₀ r u)
      (fun J' hJ' b hb W₀ Δ M hM0 hM => StepTaylorHD.taylor_paramD_bound J' hJ' hb W₀ Δ hM0 hM)
      (fun r L Δ => StepTaylorHD.multilinear_eval_paramBasis L Δ)
      (fun g hg => Step3HD.young_l2_l1_1d φ_base hg)
      (fun X hX Q_T ν hsep hQ => Step3HD.param_cube_card_le hX hsep hQ)
      J hJ C_Φ C_cap C_b hCΦ1 hCcap1 hCb1 C_h1 C_hr C_nd hCh1 hChr hCnd
      (fun D U => by rw [← capOmegaSmooth_eq_A D U]; exact Step1HD.capOmegaSmooth_contDiff D U)
      (fun D hD U θ hU v => by rw [← capOmegaSmoothF_eq_A D U]; exact Step3FullHD.capOmegaSmoothF_dist_ge hD U θ hU v)
      (fun D hD U ψ_θ hψcd hψd k hk v hv => by
        rw [← capOmegaSmoothF_eq_A D U]
        exact Step3FullHD.psi_comp_capOmegaSmoothF_deriv_le C_Φ C_cap hCΦ1 hCcap1
          (fun D' U' => by rw [capOmegaSmoothF_eq_A, ← capOmegaSmooth_eq_A]; exact Step1HD.capOmegaSmooth_contDiff D' U')
          (fun D' hD' U' k' v' hv' => by
            rw [capOmegaSmoothF_eq_A, ← capOmegaSmooth_eq_A]
            exact Step1HD.capOmegaSmooth_deriv_le C_Φ hCΦ hD' U' k' hv')
          (m + 1) D hD U ψ_θ hψcd hψd k hk v hv)
      (fun Z D hZ hZD hD U θ hU ν T_ν a b_prev hTν ha hbcd hbn hbd n k hk v t hv ht => by
        have h := hstep1_hC_raw Z D hZ hZD hD U θ hU ν T_ν a b_prev hTν ha hbcd hbn hbd n 0 (Nat.zero_le _) k hk v t hv ht
        simp only [iteratedDeriv_zero] at h
        have heq : Step1HD.capOmegaUS D U = Step3AssembleHD.capOmegaUA D U := funext (capOmegaUS_eq_UA D U)
        simpa only [heq, hca_SA] using h)
      (fun Z D hZ hZD hD U θ hθ hU ν T_ν a b_prev hTν ha hbcd hbn hbd r hr1 hrJ β_idx n k hk v t hv ht => by
        have h := hstep1_hCr_raw Z D hZ hZD hD U θ hθ hU ν T_ν a b_prev hTν ha hbcd hbn hbd r hr1 hrJ β_idx n 0 (Nat.zero_le _) k hk v t hv ht
        simp only [iteratedDeriv_zero] at h
        have heq : Step1HD.capOmegaUS D U = Step3AssembleHD.capOmegaUA D U := funext (capOmegaUS_eq_UA D U)
        simpa only [heq, hca_SA, hcl_SA, hpc_SA] using h)
      (fun D A H₀ T_rad C_f hD hA hH0 hH0T hCf U θ hθ hU all S_nd P_idx α ftilde hsub hα hdist hnd hcd hsupp hder =>
        hstep3_nd_raw D A H₀ T_rad C_f hD hA hH0 hH0T hCf U θ hθ hU all S_nd P_idx α ftilde hsub hα hdist hnd hcd hsupp hder)
      (fun D Z X T_rad hD hZ hX q_XZ hq hXZ hTrad N₀ hN0 θ hθ ν_Q ν ν' P P' hPQ hPν hP'Q hP'ν n n' hn hn' =>
        Step3FullHD.same_Xcube_chart_dist_lt_Trad hD hZ hX hq hXZ hTrad N₀ hN0 hθ hPQ hPν hP'Q hP'ν hn hn')
      (fun D hD F_θ P1 P2 P3 P4 hd B1 B2 B3 B4 hB1 hB2 hB3 hB4 h1 h2 h3 h4 hm1 hm2 hm3 hm4 hmt1 hmt2 hmt3 hmt4 =>
        Step3FullHD.step3_four_piece_combine hD hd hB1 hB2 hB3 hB4 h1 h2 h3 h4 hm1 hm2 hm3 hm4 hmt1 hmt2 hmt3 hmt4)
      (fun D hD Θ ψ hΘc hψc hψs hψ1 U_of hci Q_T a b_prev Γ hbc => by
        have hof : ∀ θ v, Step3FullHD.capOmegaUF D (U_of θ) v = Step3AssembleHD.capOmegaUA D (U_of θ) v :=
          fun θ v => (capOmegaU_eq_F D (U_of θ) v).symm.trans (capOmegaU_eq_A D (U_of θ) v)
        have h := Step3FullHD.step3_cap_reduction hD Θ ψ hΘc hψc hψs hψ1 U_of
          (fun θ hθ f hf hfs => by simpa only [hof] using hci θ hθ f hf hfs) Q_T a φ_base b_prev hbc Γ
        simpa only [hcf_FA, hff_FA, hof] using h)
  refine ⟨C_step3, hCstep3_1, ?_⟩
  intro D Z X T_rad H₀ A M_tot q_XZ N₀ hD hZ hZD hX hqXZ hXZ hTrad hN0 hH0 hH0T hA hMtot hZD_X hβ_tail_X
    Θ ψ U_of hΘ_sph hΘ_card hΘ_tot hψ_cd hψ_01 hψ_supp hψ_sum1 hψ_der hU
    T a b_prev Γ hT_sep ha hb_cd hb_norm hb_der hΓ_norm hΓ_supp hΓ_der
  have hcap_int : ∀ θ ∈ Θ, ∀ (f : Space (m + 1) → ℝ≥0∞), Measurable f →
      (∀ u : Space (m + 1), ‖u‖ = 1 → f u ≠ 0 → ‖u - θ‖ ≤ 2 / D) →
      (∫⁻ u : Metric.sphere (0 : Space (m + 1)) 1, f (u : Space (m + 1))
          ∂(volume : Measure (Space (m + 1))).toSphere) =
        ENNReal.ofReal (1 / D ^ m) *
          ∫⁻ v in {v : Space m | ‖v‖ < 3},
            f (Step3AssembleHD.capOmegaUA D (U_of θ) v) * ENNReal.ofReal (1 / Real.sqrt (1 - ‖v‖ ^ 2 / D ^ 2)) :=
    fun θ hθ f hf hfs => by
      have h := CapCoordHD.lintegral_sphere_cap_hd (by linarith) (U_of θ) θ (hU θ hθ) f hf hfs
      simpa only [capOmegaU_eq_A] using h
  exact hstep3 D Z X T_rad H₀ A M_tot q_XZ N₀ hD hZ hZD hX hqXZ hXZ hTrad hN0 hH0 hH0T hA hMtot hZD_X hβ_tail_X
    Θ ψ U_of hΘ_sph hΘ_card hΘ_tot hψ_cd hψ_01 hψ_supp hψ_sum1 hψ_der hU hcap_int
    T a b_prev Γ hT_sep ha hb_cd hb_norm hb_der hΓ_norm hΓ_supp hΓ_der

private lemma bridge_local_iteration (m : ℕ) (hm : 3 ≤ m)
    (_hLS : CriticalAnnularLocalSmoothing (m + 1)) (hRS : ConeReverseSquareFunction (m + 1))
    (hEphi : LocalEphiProp (m + 1)) (χ : ℝ → ℂ)
    (hχ1 : ContDiff ℝ (∞ : WithTop ℕ∞) χ) (hχ2 : HasCompactSupport χ)
    (hχ3 : tsupport χ ⊆ Ioi (0 : ℝ))
    (k : ℕ) (B ε : ℝ) (hB : 10 ≤ B) (hε : 0 < ε) :
    ∃ (Cb : ℕ → ℝ) (C0 M C : ℝ), 1 ≤ C0 ∧ 0 ≤ M ∧ 1 ≤ C ∧
      ∀ V E : ℝ, 2 ≤ V → 1 ≤ E → E ≤ V ^ (4 : ℕ) →
        ∃ (D X : ℕ → ℝ) (Dk Z : ℝ),
          (∀ i < k, 1 ≤ D i ∧ (V * D i) ^ B ≤ X i ∧ X i ≤ C0 * V ^ M) ∧
          1 ≤ Dk ∧ Dk ≤ C0 * V ^ M ∧ 1 ≤ Z ∧ Z ≤ C0 * V ^ M ∧
          ∀ (T : Finset (Param (m + 1))) (a : Param (m + 1) → ℂ),
            IsParamSeparated 1 T → (∀ P ∈ T, ‖a P‖ ≤ 1) →
            ∃ b : ℕ → Param (m + 1) → Space (m + 1) → ℂ,
              (∀ P u, b 0 P u = 1) ∧
              (∀ i < k, LocalIterWireHD.maskRegW Cb (D i) (fun P u => b i P u - b (i + 1) P u)) ∧
              LocalIterWireHD.maskRegW Cb Dk (b k) ∧
              (∀ i < k,
                ∑ ν ∈ T.image (LocalIterWireHD.cubeIdxW (X i)),
                  ∫⁻ z, ENNReal.ofReal (‖LocalIterWireHD.flatSumW (T.filter (fun P => LocalIterWireHD.cubeIdxW (X i) P = ν))
                      a (fun t => LocalIterWireHD.profileW (m + 1) χ t)
                      (fun P u => b i P u - b (i + 1) P u) z‖ ^ 2)
                      ∂((volume : Measure (Space (m + 1))).toSphere.prod volume) ≤
                    ENNReal.ofReal (C * V ^ ε * E * (T.card : ℝ))) ∧
              (∑ ν ∈ T.image (LocalIterWireHD.cubeIdxW Z),
                ∫⁻ z, ENNReal.ofReal ‖LocalIterWireHD.flatSumW (T.filter (fun P => LocalIterWireHD.cubeIdxW Z P = ν))
                    a (fun t => LocalIterWireHD.profileW (m + 1) χ t) (b k) z‖
                    ∂((volume : Measure (Space (m + 1))).toSphere.prod volume) ≤
                  ENNReal.ofReal (C * V ^ ε * mStar (m + 1) E k * (T.card : ℝ))) := by
  have hcap_int_W : ∀ {D : ℝ}, 10 ≤ D → ∀ (U : Space (m + 1) ≃ₗᵢ[ℝ] Space (m + 1)) (θ : Space (m + 1)),
      U (EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ)) = θ →
      ∀ (f : Space (m + 1) → ℝ≥0∞), Measurable f →
      (∀ u : Space (m + 1), ‖u‖ = 1 → f u ≠ 0 → ‖u - θ‖ ≤ 2 / D) →
      (∫⁻ u : Metric.sphere (0 : Space (m + 1)) 1, f (u : Space (m + 1))
          ∂(volume : Measure (Space (m + 1))).toSphere) =
        ENNReal.ofReal (1 / D ^ m) *
          ∫⁻ v in {v : Space m | ‖v‖ < 3},
            f (LocalIterWireHD.capOmegaUW D U v) * ENNReal.ofReal (1 / Real.sqrt (1 - ‖v‖ ^ 2 / D ^ 2)) :=
    fun hD U θ hU f hf hfs => by
      have h := CapCoordHD.lintegral_sphere_cap_hd hD U θ hU f hf hfs
      simpa only [capOmegaU_eq_W] using h
  exact LocalIterWireHD.local_iteration_wire_hd m hm χ hχ1 hχ2 hχ3 k B ε hB hε
    (CapHD.exists_capPartition_d (m + 1))
    (fun {_D} hD {_Θ} hsep u R => CapHD.sep_ball_card_le hD hsep u R)
    (fun θ hθ => bridge_householder_hd θ hθ)
    hcap_int_W
    (fun φ hφcs hφ0 C_cap hCcap => by
      obtain ⟨δ, C_RS, p_RS, hδ, hCRS, hpRS, hbd⟩ := RSHD.lem_3_2_iterated_RS_d (m + 1) (by omega) hEphi hRS φ hφcs hφ0 C_cap hCcap k
      refine ⟨δ, C_RS, p_RS, hδ, hCRS, hpRS, fun j hj D_seq M hD10 hD2 hM Z P₀ S a hZ2 hDZ hsep hball ha => ?_⟩
      have hflat : LocalIterWireHD.flatSumW S a (fun t => φ t) (LocalIterWireHD.maskProdW M j) =
          RSHD.flattenedWaveSumD S a (fun t => φ t) (RSHD.maskProdD M j) := by
        funext z
        dsimp only [LocalIterWireHD.flatSumW, RSHD.flattenedWaveSumD]
        rw [maskProdW_eq_D]
        exact Finset.sum_congr rfl fun P _ => by ring
      rw [hflat]
      exact hbd j hj D_seq M hD10 hD2 hM Z P₀ S a hZ2 hDZ hsep hball ha)
    (fun hδ => SliceFourierHD.exists_pos_schwartz_kernel_d (m + 1) hδ)
    (fun β => KernelHD.paramD_integrable_of_schwartz β)
    (fun β r N => KernelHD.schwartz_paramD_deriv_tail_bound β r N)
    (by
      obtain ⟨ζ, h1, h2, h3, _, h5⟩ := StepHelpersHD.exists_1d_partition_unity
      exact ⟨ζ, h1, h2, h3, h5⟩)
    (fun φ_b φ_p {_δ _η} hη hr x w => StepHelpersHD.conv_repro_inner_1d φ_b φ_p hη hr x w)
    (fun {D Z} hD hZ Θ hΘs hΘ6 hΘt U_of hU T a φ_prev b_prev hbc N₀ S_L1 hS hL1 => by
      have hcap3 : ∀ θ ∈ Θ, ∀ (f : Space (m + 1) → ℝ≥0∞), Measurable f →
          (∀ u : Space (m + 1), ‖u‖ = 1 → f u ≠ 0 → ‖u - θ‖ ≤ 2 / (D / 3)) →
          (∫⁻ u : Metric.sphere (0 : Space (m + 1)) 1, f (u : Space (m + 1))
              ∂(volume : Measure (Space (m + 1))).toSphere) =
            ENNReal.ofReal (1 / (D / 3) ^ m) *
              ∫⁻ v in {v : Space m | ‖v‖ < 3},
                f (Step1HD.capOmegaUS (D / 3) (U_of θ) v) * ENNReal.ofReal (1 / Real.sqrt (1 - ‖v‖ ^ 2 / (D / 3) ^ 2)) :=
        fun θ hθ f hf hfs => by
          have h := CapCoordHD.lintegral_sphere_cap_hd (by linarith : 10 ≤ D / 3) (U_of θ) θ (hU θ hθ) f hf hfs
          simpa only [capOmegaU_eq_S] using h
      have hL1S : ∑ ν ∈ T.image (Step1HD.cubeIdxS Z),
          ∫⁻ z, ENNReal.ofReal ‖Step1HD.flatSumS (T.filter (fun P => Step1HD.cubeIdxS Z P = ν)) a (fun t => φ_prev t) b_prev z‖
            ∂((volume : Measure (Space (m + 1))).toSphere.prod volume) ≤ ENNReal.ofReal S_L1 := by
        refine le_trans (le_of_eq ?_) hL1
        exact Finset.sum_congr rfl fun ν _ => lintegral_congr fun z => by rw [flatSumS_eq_W, filterS_eq_W]
      have h := Step1HD.step1_mass_sum_bound_hd hD hZ Θ hΘs hΘ6 hΘt U_of hU hcap3 T a φ_prev b_prev hbc N₀ S_L1 hS hL1S
      have heq : ∀ θ, Step1HD.capOmegaUS D (U_of θ) = LocalIterWireHD.capOmegaUW D (U_of θ) :=
        fun θ => funext fun v => (capOmegaU_eq_S D (U_of θ) v).symm.trans (capOmegaU_eq_W D (U_of θ) v)
      dsimp only at h ⊢
      refine le_trans (le_of_eq ?_) h
      congr 1)
    (fun β hβre hβint {_δ} hδ hβsupp {D H₀ T_rad _Z_next A _M_tot} hD hH0 hH0T hZn hA hMt Θ ψ hΘs hψn hψc hψs hψ1 all P_idx α hα hM T a ha b_prev hbc hbn φ_next => by
      obtain ⟨Γ, U_set, h1, h2, h3, h4, h5, h6, h7⟩ := Step2HD.step2_heavy_cutoff_hd hm
        (fun S x rad hrad => Regime2BallsHD.greedy_disjoint_balls S x rad hrad)
        (fun all' sel x α' rad A' hA' hα' hdisj hd => Regime2BallsHD.disjoint_dense_balls_radius_sum all' sel x α' rad A' hA' hα' hdisj hd)
        β (fun W => (hβre W).2) hδ
        (fun E hEm hEb => by
          obtain ⟨Γ, _, h1, h2, h3, h4, h5, h6⟩ := KernelHD.exists_schwartzConvSet_d β hβre hβint hβsupp E hEm hEb
          exact ⟨Γ, h1, h2, h3, h4, h5, h6⟩)
        (fun hD' θ hθ => LocalIterWireHD.cap_meas_from_lintegral_hd (fun θ' hθ' => bridge_householder_hd θ' hθ') hcap_int_W hD' θ hθ)
        hD hH0 hH0T hZn hA hMt Θ ψ hΘs hψn hψc hψs hψ1 all P_idx α hα hM T a ha b_prev hbc hbn φ_next
      have hdense_eq : ∀ θ,
          all.filter (fun k => ∃ H : ℝ, H₀ ≤ H ∧ H ≤ T_rad ∧
            A * H < ∑ l ∈ all.filter (fun l => LocalIterWireHD.euclidNormW (LocalIterWireHD.chartLW D θ (P_idx l) - LocalIterWireHD.chartLW D θ (P_idx k)) < H), α θ l) =
          all.filter (fun k => ∃ H : ℝ, H₀ ≤ H ∧ H ≤ T_rad ∧
            A * H < ∑ l ∈ all.filter (fun l => Step2HD.euclidNorm2 (Step2HD.chartL2 D θ (P_idx l) - Step2HD.chartL2 D θ (P_idx k)) < H), α θ l) := fun θ =>
        Finset.filter_congr fun k _ => by
          refine exists_congr fun H => and_congr_right fun _ => and_congr_right fun _ => ?_
          have hfe : all.filter (fun l => LocalIterWireHD.euclidNormW (LocalIterWireHD.chartLW D θ (P_idx l) - LocalIterWireHD.chartLW D θ (P_idx k)) < H) =
              all.filter (fun l => Step2HD.euclidNorm2 (Step2HD.chartL2 D θ (P_idx l) - Step2HD.chartL2 D θ (P_idx k)) < H) :=
            Finset.filter_congr fun _ _ => Iff.rfl
          rw [hfe]
      refine ⟨Γ, U_set, h1, h2, h3, fun θ hθ k hk W hW => h4 θ hθ k (by dsimp only; rw [← hdense_eq θ]; exact hk) W hW, h5, h6, ?_⟩
      refine le_trans (le_of_eq ?_) h7
      exact Finset.sum_congr rfl fun ν _ => lintegral_congr fun z => by rw [← flatSum2_eq_W, filter2_eq_W]; rfl)
    (fun φ_b φ_p c_in C_out hcin hcc hφbcs hφbs hφpcs ζ hζcd hζ01 hζs hζ1 β hβre δ hδ hrep J hJ C_cap C_b hCc1 hCb1 =>
      bridge_step3_l2 hm φ_b φ_p c_in C_out hcin hcc hφbcs hφbs hφpcs ζ hζcd hζ01 hζs hζ1 β hβre δ hδ hrep J hJ C_cap C_b hCc1 hCb1)
    (fun B_nat V_nat hB i => by
      rw [← scaleZNat_eq_W, ← scaleXNat_eq_W]
      exact OuterHD.scaleZNat_dvd_XNat (m + 1) B_nat V_nat hB i)
    (fun B_nat i => by
      obtain ⟨C0, M, hC0, hbd⟩ := OuterHD.scale_poly_bound (m + 1) B_nat i
      exact ⟨C0, M, hC0, fun V hV => by
        simpa only [scaleZNat_eq_W, scaleDNat_eq_W, scaleXNat_eq_W] using hbd V hV⟩)
    (fun C_pow δ hC hδ => OuterHD.lLog_pow_le_rpow C_pow δ hC hδ)
    (fun {_C_cap _D} hD {_Θ _ψ _Γ} hψcd hψd hΓn => OuterHD.maskRegO_layer hD hψcd hψd hΓn)
    (fun {_C1 _C2 _D1 _D2} hC1 hC2 hD1 hD12 {_b1 _b2} hb1 hb2 => OuterHD.maskRegO_mul hC1 hC2 hD1 hD12 hb1 hb2)
    (fun hV hE1 hEV i => LocalIterAssembleHD.mStar_lower_bound_hd (by omega) hV hE1 hEV i)
    (fun hV i => by rw [← scaleZNatL_eq_W]; exact LocalIterAssembleHD.scaleZNatL_pos hV i)
    (fun hV i => by rw [← scaleDNatL_eq_W]; exact LocalIterAssembleHD.scaleDNatL_ge_100 hV i)
    (fun hV i => by rw [← scaleZNatL_eq_W, ← scaleDNatL_eq_W]; exact LocalIterAssembleHD.scaleZNatL_le_DNatL_succ hV i)
    (fun hV i => by rw [← scaleDNatL_eq_W, ← scaleZNatL_eq_W]; exact LocalIterAssembleHD.scaleDNatL_sq_le_ZNatL hV i)
    (fun hV i j hij => by rw [← scaleZNatL_eq_W, ← scaleZNatL_eq_W]; exact LocalIterAssembleHD.scaleZNatL_mono hV hij)
    (fun {_B_nat _V} hV i => by
      dsimp only
      rw [← scaleZNatL_eq_W, ← scaleDNatL_eq_W]
      exact LocalIterAssembleHD.scaleZNatL_div_DNatL_le_Vpow (m := m) hV i)
    (fun {_B_nat _V} hV i => by
      dsimp only
      rw [← scaleZNatL_eq_W, ← scaleDNatL_eq_W, ← scaleXNatL_eq_W]
      exact LocalIterAssembleHD.scale_ZD_pow_X_le_one (m := m) hV i)
    (fun {_Z} hZ {_ν _P} hP => LocalIterAssembleHD.cube_subset_paramBallL hZ hP)
    (fun φ T a ha => LocalIterAssembleHD.l1_base_bound_hd φ T a ha)
    (fun hZ hA hMt hCU hCRS hCt hE hmp T a φ_next b_next hbc U_set hUm hUs hOff hRSc =>
      LocalIterAssembleHD.l1_step_update_hd hm hZ hA hMt hCU hCRS hCt hE hmp T a φ_next b_next hbc U_set hUm hUs hOff hRSc
        (fun {_α _ _μ _U} hU {_f} hf => OuterHD.lintegral_set_le_holder_pCrit (d := m + 1) (by omega) hU hf)
        (fun {_ι} S u v => OuterHD.finset_sum_holder_pCrit (d := m + 1) (by omega) S u v))

end

end HighDimBridge
end
