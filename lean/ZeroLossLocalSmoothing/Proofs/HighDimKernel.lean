-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ZeroLossLocalSmoothing.Proofs.HighDimCaps
import all ZeroLossLocalSmoothing.Proofs.HighDimCaps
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

namespace KernelHD

noncomputable section

private abbrev EdK (d : ℕ) := WithLp 2 (Space d × ℝ)
private def ofEdK (d : ℕ) : EdK d ≃L[ℝ] Param d := WithLp.prodContinuousLinearEquiv 2 ℝ (Space d) ℝ

private def fourierD_k {d : ℕ} (f : Param d → ℂ) (ξ : Space d) (τ : ℝ) : ℂ :=
  ∫ P : Param d, f P * ePhase (-(inner ℝ P.1 ξ + P.2 * τ))

private lemma ePhase_add_k (a b : ℝ) : ePhase (a + b) = ePhase a * ePhase b := by
  unfold ePhase; push_cast; rw [← Complex.exp_add]; congr 1; ring

private lemma norm_ePhase_k (a : ℝ) : ‖ePhase a‖ = 1 := by
  unfold ePhase
  have harg : 2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) = ((2 * Real.pi * a : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]

private lemma continuous_ePhase_k : Continuous ePhase := by
  unfold ePhase
  exact Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)

private lemma norm_sub_sub_deriv_le_k {g : ℝ → ℂ} (hg : ContDiff ℝ (∞ : WithTop ℕ∞) g)
    {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ t : ℝ, ‖iteratedDeriv 2 g t‖ ≤ B) :
    ‖g 1 - g 0 - deriv g 0‖ ≤ B := by
  let ψ : ℝ → ℂ := fun t => g t - t • deriv g 0
  have hψ_deriv : ∀ t : ℝ, HasDerivAt ψ (deriv g t - deriv g 0) t := by
    intro t
    have h1 : HasDerivAt g (deriv g t) t := (hg.differentiable (by simp) t).hasDerivAt
    have h2 : HasDerivAt (fun x : ℝ => x • deriv g 0) ((1 : ℝ) • deriv g 0) t :=
      (hasDerivAt_id t).smul_const (deriv g 0)
    have h3 : HasDerivAt (fun x : ℝ => g x - x • deriv g 0)
        (deriv g t - (1 : ℝ) • deriv g 0) t := h1.sub h2
    simpa [ψ] using h3
  have hderiv_lip : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖deriv g t - deriv g 0‖ ≤ B := by
    intro t ht
    have h2 : ∀ s ∈ Set.uIcc (0 : ℝ) t, ‖deriv (deriv g) s‖ ≤ B := by
      intro s _
      have heq : deriv (deriv g) s = iteratedDeriv 2 g s := by rw [iteratedDeriv_succ, iteratedDeriv_one]
      rw [heq]; exact hB s
    have hdiff : ∀ s ∈ Set.uIcc (0 : ℝ) t, DifferentiableAt ℝ (deriv g) s := fun s _ =>
      ((hg.differentiable_iteratedDeriv 1 (by simp : ((1 : ℕ) : WithTop ℕ∞) < (∞ : WithTop ℕ∞))) s) |> fun hd => by
        rwa [iteratedDeriv_one] at hd
    have hmv := Convex.norm_image_sub_le_of_norm_deriv_le
      (f := deriv g) (s := Set.uIcc 0 t) (C := B)
      (fun s hs => hdiff s hs) (fun s hs => h2 s hs)
      (convex_uIcc 0 t) Set.left_mem_uIcc Set.right_mem_uIcc
    have ht1 : ‖t - 0‖ ≤ 1 := by rw [sub_zero, Real.norm_eq_abs, abs_of_nonneg ht.1]; exact ht.2
    exact hmv.trans ((mul_le_mul_of_nonneg_left ht1 hB0).trans (by rw [mul_one]))
  have hmv_ψ := Convex.norm_image_sub_le_of_norm_deriv_le
    (f := ψ) (s := Set.Icc 0 1) (C := B)
    (fun t _ => (hψ_deriv t).differentiableAt)
    (fun t ht => by rw [(hψ_deriv t).deriv]; exact hderiv_lip t ht)
    (convex_Icc 0 1) (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
  have hdiff_eq : ψ 1 - ψ 0 = g 1 - g 0 - deriv g 0 := by dsimp only [ψ]; simp; abel
  rw [hdiff_eq, sub_zero, norm_one, mul_one] at hmv_ψ
  exact hmv_ψ

private lemma paramD_measurePreserving_add_right {d : ℕ} (U : Param d) :
    MeasurePreserving (fun W : Param d => W + U) volume volume :=
  MeasurePreserving.prod (measurePreserving_add_right volume U.1) (measurePreserving_add_right volume U.2)

private lemma paramD_measurePreserving_sub_left {d : ℕ} (W : Param d) :
    MeasurePreserving (fun U : Param d => W - U) volume volume := by
  have h1 : MeasurePreserving (fun x : Space d => W.1 - x) volume volume := by
    have hcomp := (measurePreserving_add_left (volume : Measure (Space d)) W.1).comp
      (Measure.measurePreserving_neg (volume : Measure (Space d)))
    convert hcomp using 1; funext x; simp [sub_eq_add_neg]
  have h2 : MeasurePreserving (fun t : ℝ => W.2 - t) volume volume := by
    have hcomp := (measurePreserving_add_left (volume : Measure ℝ) W.2).comp
      (Measure.measurePreserving_neg (volume : Measure ℝ))
    convert hcomp using 1; funext t; simp [sub_eq_add_neg]
  exact MeasurePreserving.prod h1 h2

private lemma paramD_integrable_of_schwartz {d : ℕ} (f : SchwartzMap (Param d) ℂ) :
    Integrable (fun W : Param d => f W) volume := by
  let e := WithLp.volume_preserving_ofLp (Space d) ℝ
  let fE : SchwartzMap (EdK d) ℂ :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (ofEdK d) f
  exact (e.integrable_comp_emb (ofEdK d).toHomeomorph.measurableEmbedding).mp fE.integrable

private lemma integrable_one_add_norm_neg_paramD (d : ℕ) :
    Integrable (fun W : Param d => (1 + ‖W‖) ^ (-((d + 4 : ℕ) : ℝ))) volume := by
  have h1 : Integrable (fun x : Space d => (1 + ‖x‖) ^ (-((d + 2 : ℕ) : ℝ))) volume := by
    have hfin : (Module.finrank ℝ (Space d) : ℝ) < ((d + 2 : ℕ) : ℝ) := by
      simp [finrank_euclideanSpace]
    have := integrable_rpow_neg_one_add_norm_sq (E := Space d) (μ := volume) (r := ((d + 2 : ℕ) : ℝ)) hfin
    refine this.mono' ?_ (Eventually.of_forall fun x => ?_)
    · exact ((continuous_const.add continuous_norm).rpow_const
        (fun x => Or.inl (by show (1 : ℝ) + ‖x‖ ≠ 0; linarith [norm_nonneg x]))).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (Real.rpow_nonneg (by linarith [norm_nonneg x]) _)]
      have h1' : 1 + ‖x‖ ^ 2 ≤ (1 + ‖x‖) ^ 2 := by nlinarith [norm_nonneg x]
      have hpos : 0 < 1 + ‖x‖ ^ 2 := by positivity
      have h2' := Real.rpow_le_rpow_of_nonpos hpos h1' (show -(((d + 2 : ℕ) : ℝ)) / 2 ≤ 0 by
        linarith [show (0 : ℝ) ≤ (d : ℝ) from Nat.cast_nonneg d])
      have heq : (1 + ‖x‖) ^ (-((d + 2 : ℕ) : ℝ)) = ((1 + ‖x‖) ^ 2) ^ (-(((d + 2 : ℕ) : ℝ)) / 2) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by linarith [norm_nonneg x])]
        congr 1; ring
      rw [heq]; exact h2'
  have h2 : Integrable (fun t : ℝ => (1 + ‖t‖) ^ (-(2 : ℝ))) volume := by
    have := integrable_rpow_neg_one_add_norm_sq (E := ℝ) (μ := volume) (r := (2 : ℝ)) (by simp)
    refine this.mono' ?_ (Eventually.of_forall fun t => ?_)
    · exact ((continuous_const.add continuous_norm).rpow_const
        (fun t => Or.inl (by show (1 : ℝ) + ‖t‖ ≠ 0; linarith [norm_nonneg t]))).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (Real.rpow_nonneg (by linarith [norm_nonneg t]) _)]
      have h1' : 1 + ‖t‖ ^ 2 ≤ (1 + ‖t‖) ^ 2 := by nlinarith [norm_nonneg t]
      have hpos : 0 < 1 + ‖t‖ ^ 2 := by positivity
      have h2' := Real.rpow_le_rpow_of_nonpos hpos h1' (show -(2 : ℝ) / 2 ≤ 0 by norm_num)
      have heq : (1 + ‖t‖) ^ (-(2 : ℝ)) = ((1 + ‖t‖) ^ 2) ^ (-(2 : ℝ) / 2) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by linarith [norm_nonneg t])]; norm_num
      rw [heq]; exact h2'
  have hprod : Integrable (fun W : Param d =>
      (1 + ‖W.1‖) ^ (-((d + 2 : ℕ) : ℝ)) * (1 + ‖W.2‖) ^ (-(2 : ℝ))) volume :=
    h1.mul_prod h2
  refine hprod.mono' ?_ (Eventually.of_forall fun W => ?_)
  · exact ((continuous_const.add continuous_norm).rpow_const
      (fun W => Or.inl (by show (1 : ℝ) + ‖W‖ ≠ 0; linarith [norm_nonneg W]))).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (Real.rpow_nonneg (by linarith [norm_nonneg W]) _)]
    have hW1 : 1 + ‖W.1‖ ≤ 1 + ‖W‖ := by linarith [norm_fst_le W]
    have hW2 : 1 + ‖W.2‖ ≤ 1 + ‖W‖ := by linarith [norm_snd_le W]
    have h1' : (1 + ‖W‖) ^ (-((d + 2 : ℕ) : ℝ)) ≤ (1 + ‖W.1‖) ^ (-((d + 2 : ℕ) : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by linarith [norm_nonneg W.1]) hW1 (by
        linarith [show (0 : ℝ) ≤ (d : ℝ) from Nat.cast_nonneg d])
    have h2' : (1 + ‖W‖) ^ (-(2 : ℝ)) ≤ (1 + ‖W.2‖) ^ (-(2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by linarith [norm_nonneg W.2]) hW2 (by norm_num)
    have hmul : (1 + ‖W‖) ^ (-((d + 4 : ℕ) : ℝ)) =
        (1 + ‖W‖) ^ (-((d + 2 : ℕ) : ℝ)) * (1 + ‖W‖) ^ (-(2 : ℝ)) := by
      rw [← Real.rpow_add (by linarith [norm_nonneg W])]; congr 1; push_cast; ring
    rw [hmul]
    exact mul_le_mul h1' h2' (Real.rpow_nonneg (by linarith [norm_nonneg W]) _)
      (Real.rpow_nonneg (by linarith [norm_nonneg W.1]) _)

/-- Rapid tail integral bound for any Schwartz function on `Param d` and any derivative order `m`. -/
private lemma schwartz_paramD_deriv_tail_bound {d : ℕ} (β : SchwartzMap (Param d) ℂ) (m N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 1 ≤ R →
      ∫ W in {W : Param d | R ≤ ‖W‖}, ‖iteratedFDeriv ℝ m (fun P => β P) W‖ ≤ C / R ^ N := by
  let K : ℕ := N + (d + 4)
  obtain ⟨C0, hC0⟩ := β.decay' 0 m
  obtain ⟨CN, hCN⟩ := β.decay' K m
  let M : ℝ := max 1 (2 ^ K * (max 0 C0 + max 0 CN))
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hpt : ∀ W : Param d, ‖iteratedFDeriv ℝ m (fun P => β P) W‖ ≤ M * (1 + ‖W‖) ^ (-(K : ℝ)) := by
    intro W
    have hpos : 0 < (1 + ‖W‖) ^ K := by positivity
    rw [show (1 + ‖W‖) ^ (-(K : ℝ)) = ((1 + ‖W‖) ^ K)⁻¹ by
      rw [Real.rpow_neg (by linarith [norm_nonneg W]), Real.rpow_natCast]]
    rw [← div_eq_mul_inv, le_div_iff₀ hpos]
    have hpow : (1 + ‖W‖) ^ K ≤ 2 ^ K * (1 + ‖W‖ ^ K) := by
      rcases le_or_gt ‖W‖ 1 with hle | hgt
      · have h1 : (1 + ‖W‖) ^ K ≤ 2 ^ K :=
          pow_le_pow_left₀ (by linarith [norm_nonneg W]) (by linarith) _
        have h2 : 1 ≤ 1 + ‖W‖ ^ K := by linarith [pow_nonneg (norm_nonneg W) K]
        nlinarith [pow_nonneg (show (0 : ℝ) ≤ 2 by norm_num) K]
      · have h1 : 1 + ‖W‖ ≤ 2 * ‖W‖ := by linarith
        have h2 : (1 + ‖W‖) ^ K ≤ (2 * ‖W‖) ^ K :=
          pow_le_pow_left₀ (by linarith [norm_nonneg W]) h1 _
        rw [mul_pow] at h2
        have h3 : ‖W‖ ^ K ≤ 1 + ‖W‖ ^ K := by linarith
        nlinarith [pow_nonneg (show (0 : ℝ) ≤ 2 by norm_num) K]
    have hb0 : ‖iteratedFDeriv ℝ m (fun P => β P) W‖ ≤ max 0 C0 := by
      have := hC0 W; rw [pow_zero, one_mul] at this; exact this.trans (le_max_right _ _)
    have hbN : ‖W‖ ^ K * ‖iteratedFDeriv ℝ m (fun P => β P) W‖ ≤ max 0 CN :=
      (hCN W).trans (le_max_right _ _)
    calc ‖iteratedFDeriv ℝ m (fun P => β P) W‖ * (1 + ‖W‖) ^ K ≤
          ‖iteratedFDeriv ℝ m (fun P => β P) W‖ * (2 ^ K * (1 + ‖W‖ ^ K)) :=
        mul_le_mul_of_nonneg_left hpow (norm_nonneg _)
      _ = 2 ^ K * (‖iteratedFDeriv ℝ m (fun P => β P) W‖ +
            ‖W‖ ^ K * ‖iteratedFDeriv ℝ m (fun P => β P) W‖) := by ring
      _ ≤ 2 ^ K * (max 0 C0 + max 0 CN) :=
        mul_le_mul_of_nonneg_left (add_le_add hb0 hbN) (by positivity)
      _ ≤ M := le_max_right _ _
  let Id4 : ℝ := ∫ W : Param d, (1 + ‖W‖) ^ (-((d + 4 : ℕ) : ℝ))
  have hId4_nn : 0 ≤ Id4 := integral_nonneg fun W => Real.rpow_nonneg (by linarith [norm_nonneg W]) _
  refine ⟨M * (Id4 + 1), by positivity, fun R hR => ?_⟩
  have hRpos : 0 < R := by linarith
  have hdom : IntegrableOn (fun W : Param d => (M / R ^ N) * (1 + ‖W‖) ^ (-((d + 4 : ℕ) : ℝ)))
      {W : Param d | R ≤ ‖W‖} volume :=
    ((integrable_one_add_norm_neg_paramD d).const_mul (M / R ^ N)).integrableOn
  have hmeas_set : MeasurableSet {W : Param d | R ≤ ‖W‖} :=
    isClosed_le continuous_const continuous_norm |>.measurableSet
  have hpt_R : ∀ W ∈ {W : Param d | R ≤ ‖W‖},
      ‖iteratedFDeriv ℝ m (fun P => β P) W‖ ≤ (M / R ^ N) * (1 + ‖W‖) ^ (-((d + 4 : ℕ) : ℝ)) := by
    intro W hW
    refine (hpt W).trans ?_
    have hsplit : (1 + ‖W‖) ^ (-(K : ℝ)) =
        (1 + ‖W‖) ^ (-(N : ℝ)) * (1 + ‖W‖) ^ (-((d + 4 : ℕ) : ℝ)) := by
      rw [← Real.rpow_add (by linarith [norm_nonneg W])]; congr 1; dsimp only [K]; push_cast; ring
    have hRN : (1 + ‖W‖) ^ (-(N : ℝ)) ≤ (R ^ N)⁻¹ := by
      rw [Real.rpow_neg (by linarith [norm_nonneg W]), Real.rpow_natCast]
      exact inv_anti₀ (pow_pos hRpos N) (pow_le_pow_left₀ hRpos.le (by linarith [show R ≤ ‖W‖ from hW]) N)
    rw [hsplit, div_eq_mul_inv, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hRN (Real.rpow_nonneg (by linarith [norm_nonneg W]) _)) hM_pos.le
  have hint_lhs : IntegrableOn (fun W : Param d => ‖iteratedFDeriv ℝ m (fun P => β P) W‖)
      {W : Param d | R ≤ ‖W‖} volume :=
    hdom.mono' ((β.smooth'.continuous_iteratedFDeriv (m := m) (by simp)).norm.aestronglyMeasurable)
      ((ae_restrict_iff' hmeas_set).mpr (Eventually.of_forall fun W hW => by
        rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hpt_R W hW))
  calc
    ∫ W in {W : Param d | R ≤ ‖W‖}, ‖iteratedFDeriv ℝ m (fun P => β P) W‖ ≤
        ∫ W in {W : Param d | R ≤ ‖W‖}, (M / R ^ N) * (1 + ‖W‖) ^ (-((d + 4 : ℕ) : ℝ)) :=
      setIntegral_mono_on hint_lhs hdom hmeas_set hpt_R
    _ = (M / R ^ N) * ∫ W in {W : Param d | R ≤ ‖W‖}, (1 + ‖W‖) ^ (-((d + 4 : ℕ) : ℝ)) :=
      integral_const_mul _ _
    _ ≤ (M / R ^ N) * Id4 := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact setIntegral_le_integral (integrable_one_add_norm_neg_paramD d)
        (Eventually.of_forall fun W => Real.rpow_nonneg (by linarith [norm_nonneg W]) _)
    _ ≤ (M * (Id4 + 1)) / R ^ N := by
      have : (M / R ^ N) * Id4 = (M * Id4) / R ^ N := by ring
      rw [this]
      exact div_le_div_of_nonneg_right (by nlinarith [hM_pos]) (by positivity)

/-- Total integral of any directional derivative of a Schwartz function on `Param d` vanishes
(by translation invariance + differentiating under the integral sign). -/
private lemma integral_iteratedFDeriv_schwartz_eq_zero {d : ℕ} (β : SchwartzMap (Param d) ℂ)
    (n : ℕ) (v : Fin (n + 1) → Param d) :
    ∫ Z : Param d, (iteratedFDeriv ℝ (n + 1) (fun Q => β Q) Z) v = 0 := by
  let h : Param d → ℂ := fun Z => (iteratedFDeriv ℝ n (fun Q => β Q) Z) (Fin.tail v)
  let dir : Param d := v 0
  have hcd : ContDiff ℝ (∞ : WithTop ℕ∞) h :=
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => Param d) ℂ (Fin.tail v)).contDiff.comp
      (β.smooth'.iteratedFDeriv_right (i := n) (by simp))
  have hdecay : ∀ m : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ Z : Param d,
      ‖iteratedFDeriv ℝ m (fun Q => β Q) Z‖ ≤ M * (1 + ‖Z‖) ^ (-((d + 4 : ℕ) : ℝ)) := by
    intro m
    let K := d + 4
    obtain ⟨C0, hC0⟩ := β.decay' 0 m
    obtain ⟨CK, hCK⟩ := β.decay' K m
    let M : ℝ := max 1 (2 ^ K * (max 0 C0 + max 0 CK))
    refine ⟨M, le_trans zero_le_one (le_max_left _ _), fun Z => ?_⟩
    have hpos : 0 < (1 + ‖Z‖) ^ K := by positivity
    rw [show (1 + ‖Z‖) ^ (-(K : ℝ)) = ((1 + ‖Z‖) ^ K)⁻¹ by
      rw [Real.rpow_neg (by linarith [norm_nonneg Z]), Real.rpow_natCast]]
    rw [← div_eq_mul_inv, le_div_iff₀ hpos]
    have hpow : (1 + ‖Z‖) ^ K ≤ 2 ^ K * (1 + ‖Z‖ ^ K) := by
      rcases le_or_gt ‖Z‖ 1 with hle | hgt
      · have h1 : (1 + ‖Z‖) ^ K ≤ 2 ^ K := pow_le_pow_left₀ (by linarith [norm_nonneg Z]) (by linarith) _
        have h2 : 1 ≤ 1 + ‖Z‖ ^ K := by linarith [pow_nonneg (norm_nonneg Z) K]
        nlinarith [pow_nonneg (show (0 : ℝ) ≤ 2 by norm_num) K]
      · have h2 : (1 + ‖Z‖) ^ K ≤ (2 * ‖Z‖) ^ K := pow_le_pow_left₀ (by linarith [norm_nonneg Z]) (by linarith) _
        rw [mul_pow] at h2
        nlinarith [pow_nonneg (show (0 : ℝ) ≤ 2 by norm_num) K, pow_nonneg (norm_nonneg Z) K]
    have hb0 : ‖iteratedFDeriv ℝ m (fun Q => β Q) Z‖ ≤ max 0 C0 := by
      have := hC0 Z; rw [pow_zero, one_mul] at this; exact this.trans (le_max_right _ _)
    have hbK : ‖Z‖ ^ K * ‖iteratedFDeriv ℝ m (fun Q => β Q) Z‖ ≤ max 0 CK :=
      (hCK Z).trans (le_max_right _ _)
    calc ‖iteratedFDeriv ℝ m (fun Q => β Q) Z‖ * (1 + ‖Z‖) ^ K ≤
          ‖iteratedFDeriv ℝ m (fun Q => β Q) Z‖ * (2 ^ K * (1 + ‖Z‖ ^ K)) :=
        mul_le_mul_of_nonneg_left hpow (norm_nonneg _)
      _ = 2 ^ K * (‖iteratedFDeriv ℝ m (fun Q => β Q) Z‖ + ‖Z‖ ^ K * ‖iteratedFDeriv ℝ m (fun Q => β Q) Z‖) := by ring
      _ ≤ 2 ^ K * (max 0 C0 + max 0 CK) := mul_le_mul_of_nonneg_left (add_le_add hb0 hbK) (by positivity)
      _ ≤ M := le_max_right _ _
  obtain ⟨M0, hM0_nn, hM0⟩ := hdecay n
  obtain ⟨M1, hM1_nn, hM1⟩ := hdecay (n + 1)
  obtain ⟨M2, hM2_nn, hM2⟩ := hdecay (n + 2)
  have hPtail_nn : 0 ≤ ∏ i : Fin n, ‖Fin.tail v i‖ := Finset.prod_nonneg fun _ _ => norm_nonneg _
  have hh_int : Integrable h volume := by
    refine ((integrable_one_add_norm_neg_paramD d).const_mul (M0 * ∏ i, ‖Fin.tail v i‖)).mono'
      hcd.continuous.aestronglyMeasurable (Eventually.of_forall fun Z => ?_)
    refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
    have := mul_le_mul_of_nonneg_right (hM0 Z) hPtail_nn
    linarith
  have hd1_int : Integrable (fun Z : Param d => (iteratedFDeriv ℝ (n + 1) (fun Q => β Q) Z) v) volume := by
    refine ((integrable_one_add_norm_neg_paramD d).const_mul (M1 * ∏ i, ‖v i‖)).mono'
      (((ContinuousMultilinearMap.apply ℝ (fun _ : Fin (n + 1) => Param d) ℂ v).continuous.comp
        (β.smooth'.continuous_iteratedFDeriv (m := n + 1) (by simp)))).aestronglyMeasurable
      (Eventually.of_forall fun Z => ?_)
    refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
    have := mul_le_mul_of_nonneg_right (hM1 Z)
      (Finset.prod_nonneg (s := Finset.univ) fun (i : Fin (n + 1)) _ => norm_nonneg (v i))
    linarith
  let F : ℝ → ℂ := fun t => ∫ Z : Param d, h (Z + t • dir)
  have hF_const : ∀ t : ℝ, F t = F 0 := fun t => by
    dsimp only [F]
    simp only [zero_smul, add_zero]
    exact (paramD_measurePreserving_add_right (t • dir)).integral_comp
      (Homeomorph.addRight (t • dir)).measurableEmbedding h
  have hF_deriv0 : HasDerivAt F 0 0 := by
    have hconst : F = fun _ => F 0 := funext hF_const
    rw [hconst]; exact hasDerivAt_const 0 (F 0)
  have hF_derivI : HasDerivAt F (∫ Z : Param d, (iteratedFDeriv ℝ (n + 1) (fun Q => β Q) Z) v) 0 := by
    rw [hasDerivAt_iff_isLittleO_nhds_zero]
    let I_d := ∫ Z : Param d, (1 + ‖Z‖) ^ (-((d + 4 : ℕ) : ℝ))
    have hI_d_nn : 0 ≤ I_d := integral_nonneg fun Z => Real.rpow_nonneg (by linarith [norm_nonneg Z]) _
    let C_q : ℝ := M2 * (1 + ‖dir‖) ^ (d + 4) * ‖dir‖ ^ 2 * (∏ i, ‖Fin.tail v i‖) * I_d
    have hquad : ∀ t : ℝ, |t| ≤ 1 →
        ‖F t - F 0 - t • ∫ Z : Param d, (iteratedFDeriv ℝ (n + 1) (fun Q => β Q) Z) v‖ ≤ C_q * |t| ^ 2 := by
      intro t ht
      have ht_int : Integrable (fun Z : Param d => h (Z + t • dir)) volume :=
        ((paramD_measurePreserving_add_right (t • dir)).integrable_comp_emb
          (Homeomorph.addRight (t • dir)).measurableEmbedding).mpr hh_int
      have hdiff_eq : F t - F 0 - t • ∫ Z : Param d, (iteratedFDeriv ℝ (n + 1) (fun Q => β Q) Z) v =
          ∫ Z : Param d, (h (Z + t • dir) - h Z - t • (iteratedFDeriv ℝ (n + 1) (fun Q => β Q) Z) v) := by
        dsimp only [F]
        simp only [zero_smul, add_zero]
        rw [← integral_smul, ← integral_sub ht_int hh_int]
        exact (integral_sub (ht_int.sub hh_int) (hd1_int.smul t)).symm
      rw [hdiff_eq]
      have hpt : ∀ Z : Param d,
          ‖h (Z + t • dir) - h Z - t • (iteratedFDeriv ℝ (n + 1) (fun Q => β Q) Z) v‖ ≤
            (M2 * (1 + ‖dir‖) ^ (d + 4) * ‖dir‖ ^ 2 * (∏ i, ‖Fin.tail v i‖) * |t| ^ 2) *
              (1 + ‖Z‖) ^ (-((d + 4 : ℕ) : ℝ)) := by
        intro Z
        let g : ℝ → ℂ := fun s => h (Z + (s * t) • dir)
        have hline : ContDiff ℝ (∞ : WithTop ℕ∞) (fun s : ℝ => Z + (s * t) • dir) :=
          contDiff_const.add ((contDiff_id.mul contDiff_const).smul contDiff_const)
        have hg_cd : ContDiff ℝ (∞ : WithTop ℕ∞) g := hcd.comp hline
        have hgd1 : ∀ s : ℝ, deriv g s =
            (iteratedFDeriv ℝ (n + 1) (fun Q => β Q) (Z + (s * t) • dir)) (Fin.cons (t • dir) (Fin.tail v)) := by
          intro s
          have hcd_Dn : ContDiff ℝ (∞ : WithTop ℕ∞) (iteratedFDeriv ℝ n (fun Q => β Q)) :=
            β.smooth'.iteratedFDeriv_right (i := n) (by simp)
          have hfd_β := (hcd_Dn.differentiable (by simp) (Z + (s * t) • dir)).hasFDerivAt
          have hfd_line : HasDerivAt (fun r : ℝ => Z + (r * t) • dir) (t • dir) s := by
            have h1 : HasDerivAt (fun r : ℝ => r * t) t s := by
              have h0 := (hasDerivAt_id s).mul_const t; rwa [one_mul] at h0
            have h2 := (hasDerivAt_const s Z).add (h1.smul_const dir)
            rwa [zero_add] at h2
          have hfd_ev := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => Param d) ℂ (Fin.tail v)).hasFDerivAt
            (x := iteratedFDeriv ℝ n (fun Q => β Q) (Z + (s * t) • dir))
          have hcomp := (hfd_ev.comp _ hfd_β).comp_hasDerivAt s hfd_line
          have hderiv_eq : deriv g s = _ := hcomp.deriv
          rw [hderiv_eq]; simp [iteratedFDeriv_succ_eq_comp_left]
        have hgd2 : ∀ s : ℝ, deriv (deriv g) s =
            (iteratedFDeriv ℝ (n + 2) (fun Q => β Q) (Z + (s * t) • dir))
              (Fin.cons (t • dir) (Fin.cons (t • dir) (Fin.tail v))) := by
          intro s
          rw [show deriv g = fun r => (iteratedFDeriv ℝ (n + 1) (fun Q => β Q) (Z + (r * t) • dir))
              (Fin.cons (t • dir) (Fin.tail v)) from funext hgd1]
          have hcd_Dn1 : ContDiff ℝ (∞ : WithTop ℕ∞) (iteratedFDeriv ℝ (n + 1) (fun Q => β Q)) :=
            β.smooth'.iteratedFDeriv_right (i := n + 1) (by simp)
          have hfd_β := (hcd_Dn1.differentiable (by simp) (Z + (s * t) • dir)).hasFDerivAt
          have hfd_line : HasDerivAt (fun r : ℝ => Z + (r * t) • dir) (t • dir) s := by
            have h1 : HasDerivAt (fun r : ℝ => r * t) t s := by
              have h0 := (hasDerivAt_id s).mul_const t; rwa [one_mul] at h0
            have h2 := (hasDerivAt_const s Z).add (h1.smul_const dir)
            rwa [zero_add] at h2
          have hfd_ev := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin (n + 1) => Param d) ℂ
              (Fin.cons (t • dir) (Fin.tail v))).hasFDerivAt
            (x := iteratedFDeriv ℝ (n + 1) (fun Q => β Q) (Z + (s * t) • dir))
          have hcomp := (hfd_ev.comp _ hfd_β).comp_hasDerivAt s hfd_line
          have hderiv_eq : deriv (fun r => (iteratedFDeriv ℝ (n + 1) (fun Q => β Q) (Z + (r * t) • dir))
              (Fin.cons (t • dir) (Fin.tail v))) s = _ := hcomp.deriv
          rw [hderiv_eq]; simp [iteratedFDeriv_succ_eq_comp_left]
        have hg_bd : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖iteratedDeriv 2 g s‖ ≤
            (M2 * (1 + ‖dir‖) ^ (d + 4) * ‖dir‖ ^ 2 * (∏ i, ‖Fin.tail v i‖) * |t| ^ 2) *
              (1 + ‖Z‖) ^ (-((d + 4 : ℕ) : ℝ)) := by
          intro s hs
          rw [iteratedDeriv_succ, iteratedDeriv_one, hgd2 s]
          refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
          have hprod : ∏ i : Fin (n + 2),
              ‖(Fin.cons (t • dir) (Fin.cons (t • dir) (Fin.tail v)) : Fin (n + 2) → Param d) i‖ =
              |t| ^ 2 * ‖dir‖ ^ 2 * ∏ i, ‖Fin.tail v i‖ := by
            rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
            simp only [Fin.cons_zero, Fin.cons_succ, norm_smul, Real.norm_eq_abs]; ring
          rw [hprod]
          have hshift_le : (1 + ‖Z + (s * t) • dir‖) ^ (-((d + 4 : ℕ) : ℝ)) ≤
              (1 + ‖dir‖) ^ (d + 4) * (1 + ‖Z‖) ^ (-((d + 4 : ℕ) : ℝ)) := by
            have hst : |s * t| ≤ 1 := by
              rw [abs_mul, abs_of_nonneg hs.1]
              nlinarith [hs.2, abs_nonneg t]
            have htri : 1 + ‖Z‖ ≤ (1 + ‖dir‖) * (1 + ‖Z + (s * t) • dir‖) := by
              have h1 : ‖Z‖ ≤ ‖Z + (s * t) • dir‖ + ‖(s * t) • dir‖ := by
                have : Z = (Z + (s * t) • dir) - (s * t) • dir := by abel
                conv_lhs => rw [this]
                exact norm_sub_le _ _
              have h2 : ‖(s * t) • dir‖ ≤ ‖dir‖ := by
                rw [norm_smul, Real.norm_eq_abs]
                exact mul_le_of_le_one_left (norm_nonneg _) hst
              nlinarith [norm_nonneg (Z + (s * t) • dir), norm_nonneg dir]
            have hpow := pow_le_pow_left₀ (by linarith [norm_nonneg Z]) htri (d + 4)
            rw [mul_pow] at hpow
            have hpos1 : 0 < (1 + ‖Z‖) ^ (d + 4) := by positivity
            have hpos2 : 0 < (1 + ‖Z + (s * t) • dir‖) ^ (d + 4) := by positivity
            rw [Real.rpow_neg (by linarith [norm_nonneg (Z + (s * t) • dir)]),
              Real.rpow_neg (by linarith [norm_nonneg Z]), Real.rpow_natCast, Real.rpow_natCast,
              ← one_div, ← div_eq_mul_inv, div_le_div_iff₀ hpos2 hpos1]
            linarith
          have h1 := (hM2 (Z + (s * t) • dir)).trans (mul_le_mul_of_nonneg_left hshift_le hM2_nn)
          have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ |t| ^ 2 * ‖dir‖ ^ 2 * ∏ i, ‖Fin.tail v i‖)
          linarith
        -- Apply MVT on `[0, 1]` using `hg_bd` directly (without global bound)
        let B := (M2 * (1 + ‖dir‖) ^ (d + 4) * ‖dir‖ ^ 2 * (∏ i, ‖Fin.tail v i‖) * |t| ^ 2) *
          (1 + ‖Z‖) ^ (-((d + 4 : ℕ) : ℝ))
        have hB0 : 0 ≤ B := by
          dsimp only [B]
          have := Real.rpow_nonneg (by linarith [norm_nonneg Z] : 0 ≤ 1 + ‖Z‖) (-((d + 4 : ℕ) : ℝ))
          positivity
        let ψ : ℝ → ℂ := fun s => g s - s • deriv g 0
        have hψ_d : ∀ s, HasDerivAt ψ (deriv g s - deriv g 0) s := fun s => by
          have h1 := (hg_cd.differentiable (by simp) s).hasDerivAt
          have h2 : HasDerivAt (fun r : ℝ => r • deriv g 0) ((1 : ℝ) • deriv g 0) s :=
            (hasDerivAt_id s).smul_const (deriv g 0)
          have h3 := h1.sub h2
          rwa [one_smul] at h3
        have hdlip : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖deriv g s - deriv g 0‖ ≤ B := fun s hs => by
          have hmv := Convex.norm_image_sub_le_of_norm_deriv_le (f := deriv g) (s := Set.uIcc 0 s) (C := B)
            (fun r _ => by
              have hd := (hg_cd.differentiable_iteratedDeriv 1 (by simp : ((1 : ℕ) : WithTop ℕ∞) < (∞ : WithTop ℕ∞))) r
              rwa [iteratedDeriv_one] at hd)
            (fun r hr => by
              have hr' : r ∈ Set.Icc (0 : ℝ) 1 := by
                rcases Set.mem_uIcc.mp hr with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · exact ⟨h1, h2.trans hs.2⟩
                · exact ⟨hs.1.trans h1, h2.trans zero_le_one⟩
              have heq : deriv (deriv g) r = iteratedDeriv 2 g r := by rw [iteratedDeriv_succ, iteratedDeriv_one]
              rw [heq]; exact hg_bd r hr')
            (convex_uIcc 0 s) Set.left_mem_uIcc Set.right_mem_uIcc
          have hs1 : ‖s - 0‖ ≤ 1 := by rw [sub_zero, Real.norm_eq_abs, abs_of_nonneg hs.1]; exact hs.2
          exact hmv.trans ((mul_le_mul_of_nonneg_left hs1 hB0).trans (by rw [mul_one]))
        have hmv2 := Convex.norm_image_sub_le_of_norm_deriv_le (f := ψ) (s := Set.Icc 0 1) (C := B)
          (fun s _ => (hψ_d s).differentiableAt)
          (fun s hs => by rw [(hψ_d s).deriv]; exact hdlip s hs)
          (convex_Icc 0 1) (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
        have hψ10 : ψ 1 - ψ 0 = h (Z + t • dir) - h Z - t • (iteratedFDeriv ℝ (n + 1) (fun Q => β Q) Z) v := by
          dsimp only [ψ, g]
          simp only [one_mul, zero_mul, zero_smul, add_zero, sub_zero, one_smul]
          rw [hgd1 0]
          simp only [zero_mul, zero_smul, add_zero]
          have hv_eq : Fin.cons (t • dir) (Fin.tail v) = Function.update v 0 (t • v 0) := by
            funext i; refine Fin.cases ?_ ?_ i
            · simp [dir]
            · intro j; simp [Fin.tail]
          rw [hv_eq, (iteratedFDeriv ℝ (n + 1) (fun Q => β Q) Z).map_update_smul, Function.update_eq_self]
          abel
        rw [hψ10, sub_zero, norm_one, mul_one] at hmv2
        exact hmv2
      calc ‖∫ Z : Param d, (h (Z + t • dir) - h Z - t • (iteratedFDeriv ℝ (n + 1) (fun Q => β Q) Z) v)‖ ≤
            ∫ Z : Param d, ‖h (Z + t • dir) - h Z - t • (iteratedFDeriv ℝ (n + 1) (fun Q => β Q) Z) v‖ :=
          norm_integral_le_integral_norm _
        _ ≤ ∫ Z : Param d, (M2 * (1 + ‖dir‖) ^ (d + 4) * ‖dir‖ ^ 2 * (∏ i, ‖Fin.tail v i‖) * |t| ^ 2) *
              (1 + ‖Z‖) ^ (-((d + 4 : ℕ) : ℝ)) :=
          integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
            ((integrable_one_add_norm_neg_paramD d).const_mul _) (Eventually.of_forall hpt)
        _ = C_q * |t| ^ 2 := by rw [integral_const_mul]; dsimp only [C_q, I_d]; ring
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    have hCq_nn : 0 ≤ C_q := by dsimp only [C_q]; positivity
    let r := min 1 (c / (C_q + 1))
    have hr_pos : 0 < r := lt_min zero_lt_one (div_pos hc (by linarith))
    refine Filter.eventually_of_mem (Metric.ball_mem_nhds (0 : ℝ) hr_pos) fun t ht => ?_
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at ht
    have ht1 : |t| ≤ 1 := (ht.trans_le (min_le_left _ _)).le
    have htc : |t| < c / (C_q + 1) := ht.trans_le (min_le_right _ _)
    rw [zero_add]
    have hq := hquad t ht1
    refine hq.trans ?_
    rw [Real.norm_eq_abs, sq, ← mul_assoc]
    have h1 : C_q * |t| ≤ c := by
      have h2 : C_q * |t| ≤ (C_q + 1) * |t| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg t)
      have h3 : (C_q + 1) * |t| < c := (lt_div_iff₀' (by linarith : 0 < C_q + 1)).mp htc
      linarith
    exact mul_le_mul_of_nonneg_right h1 (abs_nonneg t)
  exact (hF_derivI.unique hF_deriv0)

set_option maxHeartbeats 800000 in
/-- Convolution of a Schwartz kernel `β` with `1_E` for a bounded measurable set `E ⊂ Param d`,
producing a genuine `SchwartzMap (Param d) ℂ` with exact derivatives, `fourierD` support, and
rapid tail decay for values and ALL derivatives both inside and outside `E`. -/
private lemma exists_schwartzConvSet_d {d : ℕ}
    (β : SchwartzMap (Param d) ℂ)
    (hβ_re : ∀ W, (β W).im = 0 ∧ 0 ≤ (β W).re)
    (hβ_int : ∫ W : Param d, (β W).re = 1)
    {δ : ℝ} (hβ_supp : ∀ ξ : Space d, ∀ τ : ℝ, fourierD_k (fun W => β W) ξ τ ≠ 0 → ‖ξ‖ ≤ δ ∧ |τ| ≤ δ)
    (E : Set (Param d)) (hE_meas : MeasurableSet E) (hE_bdd : Bornology.IsBounded E) :
    ∃ Γ : SchwartzMap (Param d) ℂ,
      (∀ W, Γ W = ∫ U in E, β (W - U)) ∧
      (∀ W, (Γ W).im = 0 ∧ 0 ≤ (Γ W).re ∧ (Γ W).re ≤ 1 ∧ ‖Γ W‖ ≤ 1) ∧
      (∀ ξ : Space d, ∀ τ : ℝ, fourierD_k (fun W => Γ W) ξ τ ≠ 0 → ‖ξ‖ ≤ δ ∧ |τ| ≤ δ) ∧
      (∀ (W : Param d) (R : ℝ), 1 ≤ R → Disjoint (Metric.ball W R) E →
        ‖Γ W‖ ≤ ∫ Z in {Z : Param d | R ≤ ‖Z‖}, (β Z).re) ∧
      (∀ (W : Param d) (R : ℝ), 1 ≤ R → Metric.ball W R ⊆ E →
        ‖(1 : ℂ) - Γ W‖ ≤ ∫ Z in {Z : Param d | R ≤ ‖Z‖}, (β Z).re) ∧
      (∀ (n : ℕ) (W : Param d), ‖iteratedFDeriv ℝ n (fun P => Γ P) W‖ ≤
        ∫ Z : Param d, ‖iteratedFDeriv ℝ n (fun Q => β Q) Z‖) ∧
      (∀ (n : ℕ) (W : Param d) (R : ℝ), 1 ≤ R → Metric.ball W R ⊆ E →
        ‖iteratedFDeriv ℝ (n + 1) (fun P => Γ P) W‖ ≤
          ∫ Z in {Z : Param d | R ≤ ‖Z‖}, ‖iteratedFDeriv ℝ (n + 1) (fun Q => β Q) Z‖) := by
  obtain ⟨R_E, hRE⟩ := hE_bdd.subset_closedBall (0 : Param d)
  let R₀ : ℝ := max 1 R_E
  have hE_fin : volume E < ⊤ := lt_of_le_of_lt (measure_mono hRE) measure_closedBall_lt_top
  have hβ_bd : ∀ n : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ P : Param d, ‖iteratedFDeriv ℝ n (fun Q => β Q) P‖ ≤ M := by
    intro n; obtain ⟨C, hC⟩ := β.decay' 0 n
    refine ⟨max 0 C, le_max_left _ _, fun P => ?_⟩
    have := hC P; rw [pow_zero, one_mul] at this; exact this.trans (le_max_right _ _)
  choose Mβ hMβ0 hMβ using hβ_bd
  have hβ_deriv_int : ∀ n : ℕ, Integrable (fun Z : Param d => ‖iteratedFDeriv ℝ n (fun Q => β Q) Z‖) volume := by
    intro n
    let K := d + 4
    obtain ⟨C0, hC0⟩ := β.decay' 0 n
    obtain ⟨CK, hCK⟩ := β.decay' K n
    let M : ℝ := max 1 (2 ^ K * (max 0 C0 + max 0 CK))
    refine ((integrable_one_add_norm_neg_paramD d).const_mul M).mono'
      ((β.smooth'.continuous_iteratedFDeriv (m := n) (by simp)).norm.aestronglyMeasurable)
      (Eventually.of_forall fun Z => ?_)
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    have hpos : 0 < (1 + ‖Z‖) ^ K := by positivity
    rw [show (1 + ‖Z‖) ^ (-(K : ℝ)) = ((1 + ‖Z‖) ^ K)⁻¹ by
      rw [Real.rpow_neg (by linarith [norm_nonneg Z]), Real.rpow_natCast]]
    rw [← div_eq_mul_inv, le_div_iff₀ hpos]
    have hpow : (1 + ‖Z‖) ^ K ≤ 2 ^ K * (1 + ‖Z‖ ^ K) := by
      rcases le_or_gt ‖Z‖ 1 with hle | hgt
      · have h1 : (1 + ‖Z‖) ^ K ≤ 2 ^ K := pow_le_pow_left₀ (by linarith [norm_nonneg Z]) (by linarith) _
        have h2 : 1 ≤ 1 + ‖Z‖ ^ K := by linarith [pow_nonneg (norm_nonneg Z) K]
        nlinarith [pow_nonneg (show (0 : ℝ) ≤ 2 by norm_num) K]
      · have h2 : (1 + ‖Z‖) ^ K ≤ (2 * ‖Z‖) ^ K := pow_le_pow_left₀ (by linarith [norm_nonneg Z]) (by linarith) _
        rw [mul_pow] at h2
        nlinarith [pow_nonneg (show (0 : ℝ) ≤ 2 by norm_num) K, pow_nonneg (norm_nonneg Z) K]
    have hb0 : ‖iteratedFDeriv ℝ n (fun Q => β Q) Z‖ ≤ max 0 C0 := by
      have := hC0 Z; rw [pow_zero, one_mul] at this; exact this.trans (le_max_right _ _)
    have hbK : ‖Z‖ ^ K * ‖iteratedFDeriv ℝ n (fun Q => β Q) Z‖ ≤ max 0 CK :=
      (hCK Z).trans (le_max_right _ _)
    calc ‖iteratedFDeriv ℝ n (fun Q => β Q) Z‖ * (1 + ‖Z‖) ^ K ≤
          ‖iteratedFDeriv ℝ n (fun Q => β Q) Z‖ * (2 ^ K * (1 + ‖Z‖ ^ K)) :=
        mul_le_mul_of_nonneg_left hpow (norm_nonneg _)
      _ = 2 ^ K * (‖iteratedFDeriv ℝ n (fun Q => β Q) Z‖ + ‖Z‖ ^ K * ‖iteratedFDeriv ℝ n (fun Q => β Q) Z‖) := by ring
      _ ≤ 2 ^ K * (max 0 C0 + max 0 CK) := mul_le_mul_of_nonneg_left (add_le_add hb0 hbK) (by positivity)
      _ ≤ M := le_max_right _ _
  have hDn_int : ∀ (n : ℕ) (W : Param d) (v : Fin n → Param d),
      IntegrableOn (fun U : Param d => (iteratedFDeriv ℝ n (fun Q => β Q) (W - U)) v) E volume := by
    intro n W v
    refine (integrableOn_const hE_fin.ne : IntegrableOn (fun _ => Mβ n * ∏ i, ‖v i‖) E volume).mono' ?_
      (Eventually.of_forall fun U => ?_)
    · exact (((ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => Param d) ℂ v).continuous.comp
        ((β.smooth'.continuous_iteratedFDeriv (m := n) (by simp)).comp
          (continuous_const.sub continuous_id)))).aestronglyMeasurable
    · exact (ContinuousMultilinearMap.le_opNorm _ v).trans
        (mul_le_mul_of_nonneg_right (hMβ n _) (Finset.prod_nonneg fun _ _ => norm_nonneg _))
  let Dn : ∀ n : ℕ, Param d → ContinuousMultilinearMap ℝ (fun _ : Fin n => Param d) ℂ :=
    fun n W =>
      MultilinearMap.mkContinuous
        { toFun := fun v => ∫ U in E, (iteratedFDeriv ℝ n (fun Q => β Q) (W - U)) v
          map_update_add' := fun m i x y => by
            have h1 : (fun U : Param d => (iteratedFDeriv ℝ n (fun Q => β Q) (W - U)) (Function.update m i (x + y))) =
                fun U => (iteratedFDeriv ℝ n (fun Q => β Q) (W - U)) (Function.update m i x) +
                  (iteratedFDeriv ℝ n (fun Q => β Q) (W - U)) (Function.update m i y) :=
              funext fun U => (iteratedFDeriv ℝ n (fun Q => β Q) (W - U)).map_update_add m i x y
            rw [h1, integral_add (hDn_int n W _) (hDn_int n W _)]
          map_update_smul' := fun m i c x => by
            have h1 : (fun U : Param d => (iteratedFDeriv ℝ n (fun Q => β Q) (W - U)) (Function.update m i (c • x))) =
                fun U => c • (iteratedFDeriv ℝ n (fun Q => β Q) (W - U)) (Function.update m i x) :=
              funext fun U => (iteratedFDeriv ℝ n (fun Q => β Q) (W - U)).map_update_smul m i c x
            rw [h1, integral_smul]; rfl }
        (Mβ n * volume.real E)
        (fun v => by
          calc ‖∫ U in E, (iteratedFDeriv ℝ n (fun Q => β Q) (W - U)) v‖ ≤
                ∫ U in E, ‖(iteratedFDeriv ℝ n (fun Q => β Q) (W - U)) v‖ := norm_integral_le_integral_norm _
            _ ≤ ∫ U in E, (Mβ n * ∏ i, ‖v i‖) :=
                setIntegral_mono_on (hDn_int n W v).norm (integrableOn_const hE_fin.ne) hE_meas fun U _ =>
                  (ContinuousMultilinearMap.le_opNorm _ v).trans
                    (mul_le_mul_of_nonneg_right (hMβ n _) (Finset.prod_nonneg fun _ _ => norm_nonneg _))
            _ = Mβ n * volume.real E * ∏ i, ‖v i‖ := by rw [setIntegral_const, smul_eq_mul]; ring)
  let curryL : ∀ n : ℕ,
      ContinuousMultilinearMap ℝ (fun _ : Fin (n + 1) => Param d) ℂ ≃ₗᵢ[ℝ]
      (Param d →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin n => Param d) ℂ) :=
    fun n => continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) => Param d) ℂ
  have hDn_fderiv : ∀ (n : ℕ) (W : Param d), HasFDerivAt (Dn n) (curryL n (Dn (n + 1) W)) W := by
    intro n W
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    have hquad : ∀ H : Param d,
        ‖Dn n (W + H) - Dn n W - (curryL n (Dn (n + 1) W)) H‖ ≤
          (Mβ (n + 2) * volume.real E) * ‖H‖ ^ 2 := by
      intro H
      refine ContinuousMultilinearMap.opNorm_le_bound
        (mul_nonneg (mul_nonneg (hMβ0 (n + 2)) ENNReal.toReal_nonneg) (sq_nonneg _)) fun v => ?_
      have hdiff_v : (Dn n (W + H) - Dn n W - (curryL n (Dn (n + 1) W)) H) v =
          ∫ U in E, ((iteratedFDeriv ℝ n (fun Q => β Q) (W + H - U)) v -
            (iteratedFDeriv ℝ n (fun Q => β Q) (W - U)) v -
            (iteratedFDeriv ℝ (n + 1) (fun Q => β Q) (W - U)) (Fin.cons H v)) := by
        simp only [ContinuousMultilinearMap.sub_apply, curryL, continuousMultilinearCurryLeftEquiv_apply]
        change (∫ U in E, (iteratedFDeriv ℝ n (fun Q => β Q) (W + H - U)) v) -
          (∫ U in E, (iteratedFDeriv ℝ n (fun Q => β Q) (W - U)) v) -
          (∫ U in E, (iteratedFDeriv ℝ (n + 1) (fun Q => β Q) (W - U)) (Fin.cons H v)) = _
        rw [← integral_sub (hDn_int n (W + H) v) (hDn_int n W v)]
        exact (integral_sub ((hDn_int n (W + H) v).sub (hDn_int n W v))
          (hDn_int (n + 1) W (Fin.cons H v))).symm
      rw [hdiff_v]
      have hpt_q : ∀ U : Param d,
          ‖(iteratedFDeriv ℝ n (fun Q => β Q) (W + H - U)) v -
            (iteratedFDeriv ℝ n (fun Q => β Q) (W - U)) v -
            (iteratedFDeriv ℝ (n + 1) (fun Q => β Q) (W - U)) (Fin.cons H v)‖ ≤
          Mβ (n + 2) * ‖H‖ ^ 2 * ∏ i, ‖v i‖ := by
        intro U
        let g : ℝ → ℂ := fun t => (iteratedFDeriv ℝ n (fun Q => β Q) (W - U + t • H)) v
        have hline : ContDiff ℝ (∞ : WithTop ℕ∞) (fun t : ℝ => W - U + t • H) :=
          contDiff_const.add (contDiff_id.smul contDiff_const)
        have hcd_Dn : ContDiff ℝ (∞ : WithTop ℕ∞) (iteratedFDeriv ℝ n (fun Q => β Q)) :=
          β.smooth'.iteratedFDeriv_right (i := n) (by simp)
        have hg_cd : ContDiff ℝ (∞ : WithTop ℕ∞) g :=
          (ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => Param d) ℂ v).contDiff.comp (hcd_Dn.comp hline)
        have hgd1 : ∀ t : ℝ, deriv g t =
            (iteratedFDeriv ℝ (n + 1) (fun Q => β Q) (W - U + t • H)) (Fin.cons H v) := by
          intro t
          have hfd_β := (hcd_Dn.differentiable (by simp) (W - U + t • H)).hasFDerivAt
          have hfd_line : HasDerivAt (fun s : ℝ => W - U + s • H) H t := by
            have h1 := (hasDerivAt_const t (W - U)).add ((hasDerivAt_id t).smul_const H)
            rwa [zero_add, one_smul] at h1
          have hfd_ev := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => Param d) ℂ v).hasFDerivAt
            (x := iteratedFDeriv ℝ n (fun Q => β Q) (W - U + t • H))
          have hcomp := (hfd_ev.comp _ hfd_β).comp_hasDerivAt t hfd_line
          have hderiv_eq : deriv g t = _ := hcomp.deriv
          rw [hderiv_eq]; simp [iteratedFDeriv_succ_eq_comp_left]
        have hgd2 : ∀ t : ℝ, deriv (deriv g) t =
            (iteratedFDeriv ℝ (n + 2) (fun Q => β Q) (W - U + t • H)) (Fin.cons H (Fin.cons H v)) := by
          intro t
          rw [show deriv g = fun s => (iteratedFDeriv ℝ (n + 1) (fun Q => β Q) (W - U + s • H)) (Fin.cons H v) from
            funext hgd1]
          have hcd_Dn1 : ContDiff ℝ (∞ : WithTop ℕ∞) (iteratedFDeriv ℝ (n + 1) (fun Q => β Q)) :=
            β.smooth'.iteratedFDeriv_right (i := n + 1) (by simp)
          have hfd_β := (hcd_Dn1.differentiable (by simp) (W - U + t • H)).hasFDerivAt
          have hfd_line : HasDerivAt (fun s : ℝ => W - U + s • H) H t := by
            have h1 := (hasDerivAt_const t (W - U)).add ((hasDerivAt_id t).smul_const H)
            rwa [zero_add, one_smul] at h1
          have hfd_ev := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin (n + 1) => Param d) ℂ (Fin.cons H v)).hasFDerivAt
            (x := iteratedFDeriv ℝ (n + 1) (fun Q => β Q) (W - U + t • H))
          have hcomp := (hfd_ev.comp _ hfd_β).comp_hasDerivAt t hfd_line
          have hderiv_eq : deriv (fun s => (iteratedFDeriv ℝ (n + 1) (fun Q => β Q) (W - U + s • H))
              (Fin.cons H v)) t = _ := hcomp.deriv
          rw [hderiv_eq]; simp [iteratedFDeriv_succ_eq_comp_left]
        have hbd := norm_sub_sub_deriv_le_k (g := g) hg_cd (B := Mβ (n + 2) * ‖H‖ ^ 2 * ∏ i, ‖v i‖)
          (mul_nonneg (mul_nonneg (hMβ0 (n + 2)) (sq_nonneg _)) (Finset.prod_nonneg fun _ _ => norm_nonneg _)) fun t => by
            rw [iteratedDeriv_succ, iteratedDeriv_one, hgd2 t]
            refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
            have hprod : ∏ i : Fin (n + 2), ‖(Fin.cons H (Fin.cons H v) : Fin (n + 2) → Param d) i‖ =
                ‖H‖ ^ 2 * ∏ i, ‖v i‖ := by
              rw [Fin.prod_univ_succ, Fin.prod_univ_succ]; simp [sq, mul_assoc]
            rw [hprod]
            calc ‖iteratedFDeriv ℝ (n + 2) (fun Q => β Q) (W - U + t • H)‖ * (‖H‖ ^ 2 * ∏ i, ‖v i‖) ≤
                  Mβ (n + 2) * (‖H‖ ^ 2 * ∏ i, ‖v i‖) :=
                mul_le_mul_of_nonneg_right (hMβ (n + 2) _) (by positivity)
              _ = Mβ (n + 2) * ‖H‖ ^ 2 * ∏ i, ‖v i‖ := by ring
        have hg1 : g 1 = (iteratedFDeriv ℝ n (fun Q => β Q) (W + H - U)) v := by
          dsimp only [g]; rw [one_smul]; congr 1; abel
        have hg0 : g 0 = (iteratedFDeriv ℝ n (fun Q => β Q) (W - U)) v := by dsimp only [g]; simp
        have hgd0 : deriv g 0 = (iteratedFDeriv ℝ (n + 1) (fun Q => β Q) (W - U)) (Fin.cons H v) := by
          rw [hgd1 0]; simp
        rwa [hg1, hg0, hgd0] at hbd
      calc ‖∫ U in E, ((iteratedFDeriv ℝ n (fun Q => β Q) (W + H - U)) v -
              (iteratedFDeriv ℝ n (fun Q => β Q) (W - U)) v -
              (iteratedFDeriv ℝ (n + 1) (fun Q => β Q) (W - U)) (Fin.cons H v))‖ ≤
            ∫ U in E, ‖(iteratedFDeriv ℝ n (fun Q => β Q) (W + H - U)) v -
              (iteratedFDeriv ℝ n (fun Q => β Q) (W - U)) v -
              (iteratedFDeriv ℝ (n + 1) (fun Q => β Q) (W - U)) (Fin.cons H v)‖ :=
          norm_integral_le_integral_norm _
        _ ≤ ∫ U in E, (Mβ (n + 2) * ‖H‖ ^ 2 * ∏ i, ‖v i‖) :=
          setIntegral_mono_on (((hDn_int n (W + H) v).sub (hDn_int n W v)).sub
            (hDn_int (n + 1) W (Fin.cons H v))).norm (integrableOn_const hE_fin.ne) hE_meas fun U _ => hpt_q U
        _ = Mβ (n + 2) * volume.real E * ‖H‖ ^ 2 * ∏ i, ‖v i‖ := by rw [setIntegral_const, smul_eq_mul]; ring
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    have hK_nn : 0 ≤ Mβ (n + 2) * volume.real E := mul_nonneg (hMβ0 (n + 2)) ENNReal.toReal_nonneg
    refine Filter.eventually_of_mem
      (Metric.ball_mem_nhds (0 : Param d) (div_pos hc (by linarith : 0 < Mβ (n + 2) * volume.real E + 1))) fun H hH => ?_
    rw [Metric.mem_ball, dist_zero_right] at hH
    refine (hquad H).trans ?_
    have hmul : (Mβ (n + 2) * volume.real E) * ‖H‖ ≤ c := by
      have h1 : (Mβ (n + 2) * volume.real E) * ‖H‖ ≤ (Mβ (n + 2) * volume.real E + 1) * ‖H‖ :=
        mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg H)
      have h2 : (Mβ (n + 2) * volume.real E + 1) * ‖H‖ < c :=
        (lt_div_iff₀' (by linarith : 0 < Mβ (n + 2) * volume.real E + 1)).mp hH
      linarith
    have : Mβ (n + 2) * volume.real E * ‖H‖ ^ 2 = ((Mβ (n + 2) * volume.real E) * ‖H‖) * ‖H‖ := by ring
    rw [this]; exact mul_le_mul_of_nonneg_right hmul (norm_nonneg H)
  let convE : Param d → ℂ := fun W => ∫ U in E, β (W - U)
  have hconvE_iter : ∀ n : ℕ, iteratedFDeriv ℝ n convE = Dn n := by
    intro n
    induction n with
    | zero =>
      funext W; ext v; simp only [iteratedFDeriv_zero_apply]
      change ∫ U in E, β (W - U) = ∫ U in E, (iteratedFDeriv ℝ 0 (fun Q => β Q) (W - U)) v
      refine setIntegral_congr_fun hE_meas fun U _ => by simp [iteratedFDeriv_zero_apply]
    | succ n ih =>
      funext W
      rw [iteratedFDeriv_succ_eq_comp_left, ih]
      simp only [Function.comp_apply, (hDn_fderiv n W).fderiv, curryL]
      exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) => Param d) ℂ).symm_apply_apply _
  have hconvE_cd : ContDiff ℝ (∞ : WithTop ℕ∞) convE := by
    rw [contDiff_infty]
    intro m
    refine contDiff_of_differentiable_iteratedFDeriv fun r _ => ?_
    rw [hconvE_iter r]
    exact fun W => (hDn_fderiv r W).differentiableAt
  have hDn_norm_le : ∀ n W, ‖Dn n W‖ ≤ ∫ U in E, ‖iteratedFDeriv ℝ n (fun Q => β Q) (W - U)‖ := by
    intro n W
    refine ContinuousMultilinearMap.opNorm_le_bound
      (setIntegral_nonneg hE_meas fun _ _ => norm_nonneg _) fun v => ?_
    change ‖∫ U in E, (iteratedFDeriv ℝ n (fun Q => β Q) (W - U)) v‖ ≤ _
    calc ‖∫ U in E, (iteratedFDeriv ℝ n (fun Q => β Q) (W - U)) v‖ ≤
          ∫ U in E, ‖(iteratedFDeriv ℝ n (fun Q => β Q) (W - U)) v‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ U in E, (‖iteratedFDeriv ℝ n (fun Q => β Q) (W - U)‖ * ∏ i, ‖v i‖) := by
          refine setIntegral_mono_on (hDn_int n W v).norm ?_ hE_meas fun U _ =>
            ContinuousMultilinearMap.le_opNorm _ v
          exact ((integrableOn_const hE_fin.ne : IntegrableOn (fun _ => Mβ n * ∏ i, ‖v i‖) E volume).mono'
            (((β.smooth'.continuous_iteratedFDeriv (m := n) (by simp)).comp
              (continuous_const.sub continuous_id)).norm.mul continuous_const).aestronglyMeasurable
            (Eventually.of_forall fun U => by
              rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (Finset.prod_nonneg fun _ _ => norm_nonneg _))]
              exact mul_le_mul_of_nonneg_right (hMβ n _) (Finset.prod_nonneg fun _ _ => norm_nonneg _)))
      _ = (∫ U in E, ‖iteratedFDeriv ℝ n (fun Q => β Q) (W - U)‖) * ∏ i, ‖v i‖ :=
          integral_mul_const _ _
  have hconvE_decay : ∀ k n : ℕ, ∃ C : ℝ, ∀ W : Param d, ‖W‖ ^ k * ‖iteratedFDeriv ℝ n convE W‖ ≤ C := by
    intro k n
    obtain ⟨Ck, hCk⟩ := β.decay' k n
    obtain ⟨C0, hC0⟩ := β.decay' 0 n
    refine ⟨2 ^ k * (max 0 Ck + R₀ ^ k * max 0 C0) * volume.real E, fun W => ?_⟩
    rw [hconvE_iter n]
    have hint_n : IntegrableOn (fun U : Param d => ‖iteratedFDeriv ℝ n (fun Q => β Q) (W - U)‖) E volume :=
      (integrableOn_const hE_fin.ne : IntegrableOn (fun _ => Mβ n) E volume).mono'
        (((β.smooth'.continuous_iteratedFDeriv (m := n) (by simp)).comp
          (continuous_const.sub continuous_id)).norm).aestronglyMeasurable
        (Eventually.of_forall fun U => by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hMβ n _)
    calc ‖W‖ ^ k * ‖Dn n W‖ ≤ ‖W‖ ^ k * ∫ U in E, ‖iteratedFDeriv ℝ n (fun Q => β Q) (W - U)‖ :=
          mul_le_mul_of_nonneg_left (hDn_norm_le n W) (pow_nonneg (norm_nonneg _) k)
      _ = ∫ U in E, ‖W‖ ^ k * ‖iteratedFDeriv ℝ n (fun Q => β Q) (W - U)‖ := (integral_const_mul _ _).symm
      _ ≤ ∫ U in E, (2 ^ k * (max 0 Ck + R₀ ^ k * max 0 C0)) := by
          refine setIntegral_mono_on (hint_n.const_mul _) (integrableOn_const hE_fin.ne) hE_meas fun U hU => ?_
          have hU_le : ‖U‖ ≤ R₀ := by
            have := hRE hU; rw [Metric.mem_closedBall, dist_zero_right] at this
            exact this.trans (le_max_right _ _)
          have hW_tri : ‖W‖ ≤ ‖W - U‖ + R₀ := by
            have : W = (W - U) + U := by abel
            calc ‖W‖ = ‖(W - U) + U‖ := by rw [← this]
              _ ≤ ‖W - U‖ + ‖U‖ := norm_add_le _ _
              _ ≤ ‖W - U‖ + R₀ := by linarith
          have hWk : ‖W‖ ^ k ≤ 2 ^ k * (‖W - U‖ ^ k + R₀ ^ k) := by
            have hR0 : 0 ≤ R₀ := le_trans zero_le_one (le_max_left _ _)
            have hm : ‖W - U‖ + R₀ ≤ 2 * max ‖W - U‖ R₀ := by
              linarith [le_max_left ‖W - U‖ R₀, le_max_right ‖W - U‖ R₀]
            have h1 : ‖W‖ ^ k ≤ (2 * max ‖W - U‖ R₀) ^ k :=
              pow_le_pow_left₀ (norm_nonneg W) (hW_tri.trans hm) k
            rw [mul_pow] at h1
            have h2 : (max ‖W - U‖ R₀) ^ k ≤ ‖W - U‖ ^ k + R₀ ^ k := by
              rcases le_total ‖W - U‖ R₀ with hle | hle
              · rw [max_eq_right hle]; linarith [pow_nonneg (norm_nonneg (W - U)) k]
              · rw [max_eq_left hle]; linarith [pow_nonneg hR0 k]
            exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
          have hCk' := (hCk (W - U)).trans (le_max_right 0 Ck)
          have hC0' : ‖iteratedFDeriv ℝ n (fun Q => β Q) (W - U)‖ ≤ max 0 C0 := by
            have := hC0 (W - U); rw [pow_zero, one_mul] at this; exact this.trans (le_max_right 0 C0)
          calc ‖W‖ ^ k * ‖iteratedFDeriv ℝ n (fun Q => β Q) (W - U)‖ ≤
                2 ^ k * (‖W - U‖ ^ k + R₀ ^ k) * ‖iteratedFDeriv ℝ n (fun Q => β Q) (W - U)‖ :=
              mul_le_mul_of_nonneg_right hWk (norm_nonneg _)
            _ = 2 ^ k * (‖W - U‖ ^ k * ‖iteratedFDeriv ℝ n (fun Q => β Q) (W - U)‖ +
                  R₀ ^ k * ‖iteratedFDeriv ℝ n (fun Q => β Q) (W - U)‖) := by ring
            _ ≤ 2 ^ k * (max 0 Ck + R₀ ^ k * max 0 C0) := by
              refine mul_le_mul_of_nonneg_left (add_le_add hCk' ?_) (by positivity)
              exact mul_le_mul_of_nonneg_left hC0' (pow_nonneg (le_trans zero_le_one (le_max_left _ _)) k)
      _ = 2 ^ k * (max 0 Ck + R₀ ^ k * max 0 C0) * volume.real E := by rw [setIntegral_const, smul_eq_mul]; ring
  let Γ : SchwartzMap (Param d) ℂ := ⟨convE, hconvE_cd, hconvE_decay⟩
  have hβ_re_eq : ∀ Z : Param d, β Z = ((β Z).re : ℂ) := fun Z => Complex.ext rfl (by simp [(hβ_re Z).1])
  have hβ_re_int : Integrable (fun Z : Param d => (β Z).re) volume :=
    Complex.reCLM.integrable_comp (paramD_integrable_of_schwartz β)
  have hΓ_real : ∀ W : Param d, Γ W = ((∫ U in E, (β (W - U)).re : ℝ) : ℂ) := by
    intro W
    change ∫ U in E, β (W - U) = _
    have hre_int : IntegrableOn (fun U : Param d => (β (W - U)).re) E volume :=
      (((paramD_measurePreserving_sub_left W).integrable_comp_emb
        (Homeomorph.subLeft W).measurableEmbedding).mpr hβ_re_int).integrableOn
    have hcomm := Complex.ofRealCLM.integral_comp_comm hre_int
    have heq : (fun U : Param d => β (W - U)) = fun U => Complex.ofRealCLM ((β (W - U)).re) :=
      funext fun U => hβ_re_eq (W - U)
    rw [heq, hcomm]; rfl
  refine ⟨Γ, fun _ => rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro W
    have hW := hΓ_real W
    have him_eq : (Γ W).im = 0 := by rw [hW]; simp
    have hre_eq : (Γ W).re = ∫ U in E, (β (W - U)).re := by rw [hW]; simp
    have h0 : 0 ≤ ∫ U in E, (β (W - U)).re := setIntegral_nonneg hE_meas fun _ _ => (hβ_re _).2
    have h1 : ∫ U in E, (β (W - U)).re ≤ 1 := by
      have hsub_int : Integrable (fun U : Param d => (β (W - U)).re) volume :=
        ((paramD_measurePreserving_sub_left W).integrable_comp_emb
          (Homeomorph.subLeft W).measurableEmbedding).mpr hβ_re_int
      calc ∫ U in E, (β (W - U)).re ≤ ∫ U : Param d, (β (W - U)).re :=
            setIntegral_le_integral hsub_int (Eventually.of_forall fun U => (hβ_re _).2)
        _ = ∫ Z : Param d, (β Z).re :=
            (paramD_measurePreserving_sub_left W).integral_comp (Homeomorph.subLeft W).measurableEmbedding
              (fun Z : Param d => (β Z).re)
        _ = 1 := hβ_int
    have hnorm : ‖Γ W‖ ≤ 1 := by
      rw [hW, Complex.norm_real, Real.norm_of_nonneg h0]; exact h1
    exact ⟨him_eq, hre_eq ▸ h0, hre_eq ▸ h1, hnorm⟩
  · intro ξ τ hne
    have hprod_int : Integrable (fun p : Param d × Param d =>
        (β (p.1 - p.2) * ePhase (-(inner ℝ p.1.1 ξ + p.1.2 * τ)))) (volume.prod (volume.restrict E)) := by
      have h1 : Integrable (fun p : Param d × Param d => ‖β (p.1 - p.2)‖) (volume.prod (volume.restrict E)) := by
        rw [integrable_prod_iff']
        · refine ⟨Eventually.of_forall fun U => ?_, ?_⟩
          · exact ((paramD_measurePreserving_add_right (-U)).integrable_comp_emb
              (Homeomorph.addRight (-U)).measurableEmbedding).mpr (paramD_integrable_of_schwartz β).norm |>.congr
              (Eventually.of_forall fun W => by simp [sub_eq_add_neg])
          · have hconst : (fun U : Param d => ∫ W : Param d, ‖β (W - U)‖) = fun _ => ∫ Z : Param d, ‖β Z‖ := by
              funext U
              have hmp := (paramD_measurePreserving_add_right (-U)).integral_comp
                (Homeomorph.addRight (-U)).measurableEmbedding (fun Z : Param d => ‖β Z‖)
              simpa [sub_eq_add_neg] using hmp
            simp_rw [Real.norm_of_nonneg (norm_nonneg _)]
            rw [hconst]
            exact integrableOn_const hE_fin.ne
        · exact (β.continuous.comp (continuous_fst.sub continuous_snd)).norm.aestronglyMeasurable
      refine h1.mono' ?_ (Eventually.of_forall fun p => ?_)
      · exact ((β.continuous.comp (continuous_fst.sub continuous_snd)).mul
          (continuous_ePhase_k.comp (((continuous_fst.comp continuous_fst).inner continuous_const).add
            ((continuous_snd.comp continuous_fst).mul continuous_const)).neg)).aestronglyMeasurable
      · rw [norm_mul, norm_ePhase_k, mul_one]
    have hft_eq : fourierD_k (fun W => Γ W) ξ τ =
        fourierD_k (fun Z => β Z) ξ τ * ∫ U in E, ePhase (-(inner ℝ U.1 ξ + U.2 * τ)) := by
      unfold fourierD_k
      have hpull : (fun W : Param d => Γ W * ePhase (-(inner ℝ W.1 ξ + W.2 * τ))) =
          fun W => ∫ U in E, β (W - U) * ePhase (-(inner ℝ W.1 ξ + W.2 * τ)) := by
        funext W; exact (integral_mul_const _ _).symm
      rw [hpull, integral_integral_swap hprod_int]
      have hinner : ∀ U : Param d,
          (∫ W : Param d, β (W - U) * ePhase (-(inner ℝ W.1 ξ + W.2 * τ))) =
          (∫ Z : Param d, β Z * ePhase (-(inner ℝ Z.1 ξ + Z.2 * τ))) * ePhase (-(inner ℝ U.1 ξ + U.2 * τ)) := by
        intro U
        have hcomp := (paramD_measurePreserving_add_right U).integral_comp
          (Homeomorph.addRight U).measurableEmbedding
          (fun W : Param d => β (W - U) * ePhase (-(inner ℝ W.1 ξ + W.2 * τ)))
        rw [← hcomp, ← integral_mul_const]
        refine integral_congr_ae (Eventually.of_forall fun Z => ?_)
        dsimp only
        have h1 : Z + U - U = Z := by abel
        rw [h1, Prod.fst_add, Prod.snd_add, inner_add_left, add_mul]
        have harg : -(inner ℝ Z.1 ξ + inner ℝ U.1 ξ + (Z.2 * τ + U.2 * τ)) =
            -(inner ℝ Z.1 ξ + Z.2 * τ) + -(inner ℝ U.1 ξ + U.2 * τ) := by ring
        rw [harg, ePhase_add_k]; ring
      simp_rw [hinner]
      rw [integral_const_mul]
    rw [hft_eq] at hne
    exact hβ_supp ξ τ (left_ne_zero_of_mul hne)
  · intro W R _ hdisj
    rw [hΓ_real W, Complex.norm_real, Real.norm_of_nonneg (setIntegral_nonneg hE_meas fun _ _ => (hβ_re _).2)]
    have hpre : E ⊆ (fun U => W - U) ⁻¹' {Z : Param d | R ≤ ‖Z‖} := by
      intro U hU
      show R ≤ ‖W - U‖
      by_contra hlt; push Not at hlt
      have hmem : U ∈ Metric.ball W R := by rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev]; exact hlt
      exact Set.disjoint_left.mp hdisj hmem hU
    have hcomp := (paramD_measurePreserving_sub_left W).setIntegral_preimage_emb
      (Homeomorph.subLeft W).measurableEmbedding (fun Z : Param d => (β Z).re) {Z : Param d | R ≤ ‖Z‖}
    have hsub_int : Integrable (fun U : Param d => (β (W - U)).re) volume :=
      ((paramD_measurePreserving_sub_left W).integrable_comp_emb
        (Homeomorph.subLeft W).measurableEmbedding).mpr hβ_re_int
    calc ∫ U in E, (β (W - U)).re ≤ ∫ U in (fun U => W - U) ⁻¹' {Z : Param d | R ≤ ‖Z‖}, (β (W - U)).re :=
          setIntegral_mono_set hsub_int.integrableOn (Eventually.of_forall fun _ => (hβ_re _).2)
            (Eventually.of_forall hpre)
      _ = ∫ Z in {Z : Param d | R ≤ ‖Z‖}, (β Z).re := hcomp
  · intro W R _ hball
    have hsub_int : Integrable (fun U : Param d => (β (W - U)).re) volume :=
      ((paramD_measurePreserving_sub_left W).integrable_comp_emb
        (Homeomorph.subLeft W).measurableEmbedding).mpr hβ_re_int
    have h1_eq : (1 : ℝ) = ∫ U : Param d, (β (W - U)).re := by
      have hmp := (paramD_measurePreserving_sub_left W).integral_comp
        (Homeomorph.subLeft W).measurableEmbedding (fun Z : Param d => (β Z).re)
      rw [hmp, hβ_int]
    have hcompl_eq : 1 - ∫ U in E, (β (W - U)).re = ∫ U in Eᶜ, (β (W - U)).re := by
      have hadd := integral_add_compl hE_meas hsub_int
      linarith
    rw [hΓ_real W]
    have hc : (1 : ℂ) - ((∫ U in E, (β (W - U)).re : ℝ) : ℂ) = ((1 - ∫ U in E, (β (W - U)).re : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hc, hcompl_eq, Complex.norm_real,
      Real.norm_of_nonneg (setIntegral_nonneg hE_meas.compl fun _ _ => (hβ_re _).2)]
    have hpre : Eᶜ ⊆ (fun U => W - U) ⁻¹' {Z : Param d | R ≤ ‖Z‖} := by
      intro U hU; show R ≤ ‖W - U‖
      by_contra hlt; push Not at hlt
      have hmem : U ∈ Metric.ball W R := by rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev]; exact hlt
      exact hU (hball hmem)
    have hcomp := (paramD_measurePreserving_sub_left W).setIntegral_preimage_emb
      (Homeomorph.subLeft W).measurableEmbedding (fun Z : Param d => (β Z).re) {Z : Param d | R ≤ ‖Z‖}
    calc ∫ U in Eᶜ, (β (W - U)).re ≤ ∫ U in (fun U => W - U) ⁻¹' {Z : Param d | R ≤ ‖Z‖}, (β (W - U)).re :=
          setIntegral_mono_set hsub_int.integrableOn (Eventually.of_forall fun _ => (hβ_re _).2)
            (Eventually.of_forall hpre)
      _ = ∫ Z in {Z : Param d | R ≤ ‖Z‖}, (β Z).re := hcomp
  · intro n W
    change ‖iteratedFDeriv ℝ n convE W‖ ≤ _
    rw [hconvE_iter n]
    have hsub_int : Integrable (fun U : Param d => ‖iteratedFDeriv ℝ n (fun Q => β Q) (W - U)‖) volume :=
      ((paramD_measurePreserving_sub_left W).integrable_comp_emb
        (Homeomorph.subLeft W).measurableEmbedding).mpr (hβ_deriv_int n)
    calc ‖Dn n W‖ ≤ ∫ U in E, ‖iteratedFDeriv ℝ n (fun Q => β Q) (W - U)‖ := hDn_norm_le n W
      _ ≤ ∫ U : Param d, ‖iteratedFDeriv ℝ n (fun Q => β Q) (W - U)‖ :=
          setIntegral_le_integral hsub_int (Eventually.of_forall fun _ => norm_nonneg _)
      _ = ∫ Z : Param d, ‖iteratedFDeriv ℝ n (fun Q => β Q) Z‖ :=
          (paramD_measurePreserving_sub_left W).integral_comp (Homeomorph.subLeft W).measurableEmbedding
            (fun Z : Param d => ‖iteratedFDeriv ℝ n (fun Q => β Q) Z‖)
  · intro n W R _ hball
    change ‖iteratedFDeriv ℝ (n + 1) convE W‖ ≤ _
    rw [hconvE_iter (n + 1)]
    have hsub_norm_int : Integrable (fun U : Param d => ‖iteratedFDeriv ℝ (n + 1) (fun Q => β Q) (W - U)‖) volume :=
      ((paramD_measurePreserving_sub_left W).integrable_comp_emb
        (Homeomorph.subLeft W).measurableEmbedding).mpr (hβ_deriv_int (n + 1))
    have hpre : Eᶜ ⊆ (fun U => W - U) ⁻¹' {Z : Param d | R ≤ ‖Z‖} := by
      intro U hU; show R ≤ ‖W - U‖
      by_contra hlt; push Not at hlt
      have hmem : U ∈ Metric.ball W R := by rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev]; exact hlt
      exact hU (hball hmem)
    refine ContinuousMultilinearMap.opNorm_le_bound
      (setIntegral_nonneg (isClosed_le continuous_const continuous_norm).measurableSet fun _ _ => norm_nonneg _)
      fun v => ?_
    change ‖∫ U in E, (iteratedFDeriv ℝ (n + 1) (fun Q => β Q) (W - U)) v‖ ≤ _
    have hfull_int : Integrable (fun U : Param d => (iteratedFDeriv ℝ (n + 1) (fun Q => β Q) (W - U)) v) volume := by
      refine (hsub_norm_int.mul_const (∏ i, ‖v i‖)).mono' ?_ (Eventually.of_forall fun U => ?_)
      · exact ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin (n + 1) => Param d) ℂ v).continuous.comp
          ((β.smooth'.continuous_iteratedFDeriv (m := n + 1) (by simp)).comp
            (continuous_const.sub continuous_id))).aestronglyMeasurable
      · exact ContinuousMultilinearMap.le_opNorm _ v
    have hzero : ∫ U : Param d, (iteratedFDeriv ℝ (n + 1) (fun Q => β Q) (W - U)) v = 0 := by
      rw [(paramD_measurePreserving_sub_left W).integral_comp (Homeomorph.subLeft W).measurableEmbedding
        (fun Z : Param d => (iteratedFDeriv ℝ (n + 1) (fun Q => β Q) Z) v)]
      exact integral_iteratedFDeriv_schwartz_eq_zero β n v
    have hneg : ∫ U in E, (iteratedFDeriv ℝ (n + 1) (fun Q => β Q) (W - U)) v =
        -(∫ U in Eᶜ, (iteratedFDeriv ℝ (n + 1) (fun Q => β Q) (W - U)) v) := by
      have hadd := integral_add_compl hE_meas hfull_int
      rw [hzero] at hadd
      exact eq_neg_of_add_eq_zero_left hadd
    rw [hneg, norm_neg]
    have hcomp := (paramD_measurePreserving_sub_left W).setIntegral_preimage_emb
      (Homeomorph.subLeft W).measurableEmbedding
      (fun Z : Param d => ‖iteratedFDeriv ℝ (n + 1) (fun Q => β Q) Z‖) {Z : Param d | R ≤ ‖Z‖}
    calc ‖∫ U in Eᶜ, (iteratedFDeriv ℝ (n + 1) (fun Q => β Q) (W - U)) v‖ ≤
          ∫ U in Eᶜ, ‖(iteratedFDeriv ℝ (n + 1) (fun Q => β Q) (W - U)) v‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ U in Eᶜ, (‖iteratedFDeriv ℝ (n + 1) (fun Q => β Q) (W - U)‖ * ∏ i, ‖v i‖) :=
          setIntegral_mono_on hfull_int.integrableOn.norm (hsub_norm_int.mul_const _).integrableOn hE_meas.compl
            fun U _ => ContinuousMultilinearMap.le_opNorm _ v
      _ = (∫ U in Eᶜ, ‖iteratedFDeriv ℝ (n + 1) (fun Q => β Q) (W - U)‖) * ∏ i, ‖v i‖ :=
          integral_mul_const _ _
      _ ≤ (∫ U in (fun U => W - U) ⁻¹' {Z : Param d | R ≤ ‖Z‖},
            ‖iteratedFDeriv ℝ (n + 1) (fun Q => β Q) (W - U)‖) * ∏ i, ‖v i‖ :=
          mul_le_mul_of_nonneg_right
            (setIntegral_mono_set hsub_norm_int.integrableOn (Eventually.of_forall fun _ => norm_nonneg _)
              (Eventually.of_forall hpre))
            (Finset.prod_nonneg fun _ _ => norm_nonneg _)
      _ = (∫ Z in {Z : Param d | R ≤ ‖Z‖}, ‖iteratedFDeriv ℝ (n + 1) (fun Q => β Q) Z‖) * ∏ i, ‖v i‖ := by
          rw [hcomp]

end

end KernelHD
end

section
open Finset MeasureTheory Set Classical Filter ZeroLossLocalSmoothing ZeroLossLocalSmoothing.Proofs
open scoped ENNReal ContDiff RealInnerProductSpace BigOperators

namespace CapCoordHD

noncomputable section

/-- Householder reflection sending `e₀ = single 0 1` to any unit vector `w ∈ Space d`. -/
private lemma householder_equiv {d : ℕ} (hd : 1 ≤ d) (w : Space d) (hw : ‖w‖ = 1) :
    ∃ U : Space d ≃ₗᵢ[ℝ] Space d, U (EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)) = w := by
  let e₀ : Space d := EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  by_cases hwe : w = e₀
  · exact ⟨LinearIsometryEquiv.refl ℝ (Space d), hwe.symm⟩
  · let v : Space d := e₀ - w
    have hv0 : v ≠ 0 := sub_ne_zero.mpr (Ne.symm hwe)
    have hvn2 : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hv0)
    let T : Space d →ₗ[ℝ] Space d :=
      LinearMap.id - ((2 / ‖v‖ ^ 2 : ℝ) • (innerSL ℝ v : Space d →ₗ[ℝ] ℝ)).smulRight v
    have hT_apply : ∀ x : Space d, T x = x - (2 / ‖v‖ ^ 2 * inner ℝ v x) • v := by
      intro x; simp [T, smul_assoc]
    have hT_inv : Function.Involutive T := by
      intro x
      rw [hT_apply, hT_apply, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
      have hsimp : 2 / ‖v‖ ^ 2 * (inner ℝ v x - 2 / ‖v‖ ^ 2 * inner ℝ v x * ‖v‖ ^ 2) =
          -(2 / ‖v‖ ^ 2 * inner ℝ v x) := by field_simp [hvn2]; ring
      rw [hsimp, neg_smul, sub_neg_eq_add, sub_add_cancel]
    have hT_norm : ∀ x : Space d, ‖T x‖ = ‖x‖ := by
      intro x
      have hsq : ‖T x‖ ^ 2 = ‖x‖ ^ 2 := by
        rw [hT_apply, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
          real_inner_smul_right, real_inner_comm x v]
        field_simp [hvn2]; ring
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
    let U : Space d ≃ₗᵢ[ℝ] Space d :=
      { toLinearEquiv := LinearEquiv.ofInvolutive T hT_inv
        norm_map' := hT_norm }
    refine ⟨U, ?_⟩
    change T e₀ = w
    rw [hT_apply]
    have hinner : 2 * inner ℝ v e₀ = ‖v‖ ^ 2 := by
      dsimp only [v]
      rw [norm_sub_sq_real, he₀, hw, inner_sub_left, real_inner_self_eq_norm_sq, he₀, real_inner_comm w e₀]
      ring
    have h1 : 2 / ‖v‖ ^ 2 * inner ℝ v e₀ = 1 := by
      rw [div_mul_eq_mul_div, hinner, div_self hvn2]
    rw [h1, one_smul]
    dsimp only [v]; abel

/-- Coordinate split `ℝ × Space m → Space (m + 1)`. -/
private def consSpace (m : ℕ) (p : ℝ × Space m) : Space (m + 1) :=
  (WithLp.equiv 2 (Fin (m + 1) → ℝ)).symm
    (Fin.cons p.1 (WithLp.equiv 2 (Fin m → ℝ) p.2))

private lemma consSpace_zero (m : ℕ) (x₀ : ℝ) (y : Space m) :
    consSpace m (x₀, y) 0 = x₀ := by simp [consSpace]

private lemma consSpace_succ (m : ℕ) (x₀ : ℝ) (y : Space m) (i : Fin m) :
    consSpace m (x₀, y) i.succ = y i := by simp [consSpace]

private lemma consSpace_norm_sq (m : ℕ) (x₀ : ℝ) (y : Space m) :
    ‖consSpace m (x₀, y)‖ ^ 2 = x₀ ^ 2 + ‖y‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ]
  simp [consSpace]

private lemma consSpace_inner (m : ℕ) (x₀ x₁ : ℝ) (y₀ y₁ : Space m) :
    inner ℝ (consSpace m (x₀, y₀)) (consSpace m (x₁, y₁)) = x₀ * x₁ + inner ℝ y₀ y₁ := by
  rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_succ]
  simp [consSpace, RCLike.inner_apply, mul_comm]

private lemma consSpace_add (m : ℕ) (a b : ℝ) (u v : Space m) :
    consSpace m (a + b, u + v) = consSpace m (a, u) + consSpace m (b, v) := by
  ext i; refine Fin.cases ?_ ?_ i <;> simp [consSpace]

private lemma consSpace_smul (m : ℕ) (c a : ℝ) (u : Space m) :
    consSpace m (c * a, c • u) = c • consSpace m (a, u) := by
  ext i; refine Fin.cases ?_ ?_ i <;> simp [consSpace]

private lemma consSpace_e0 (m : ℕ) :
    consSpace m (1, 0) = EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ) := by
  ext i; refine Fin.cases ?_ ?_ i <;> simp [consSpace]

private lemma space_split_mp (m : ℕ) :
    MeasurePreserving (consSpace m)
      ((volume : Measure ℝ).prod (volume : Measure (Space m)))
      (volume : Measure (Space (m + 1))) := by
  let e1 : ℝ × Space m ≃ᵐ ℝ × (Fin m → ℝ) :=
    (MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.toLp 2 (Fin m → ℝ)).symm
  let e2 : ℝ × (Fin m → ℝ) ≃ᵐ (Fin (m + 1) → ℝ) :=
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0).symm
  let e3 : (Fin (m + 1) → ℝ) ≃ᵐ Space (m + 1) :=
    MeasurableEquiv.toLp 2 (Fin (m + 1) → ℝ)
  have hmp1 : MeasurePreserving e1
      ((volume : Measure ℝ).prod (volume : Measure (Space m)))
      ((volume : Measure ℝ).prod (volume : Measure (Fin m → ℝ))) :=
    (MeasurePreserving.id _).prod (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin m))
  have hmp2 : MeasurePreserving e2
      ((volume : Measure ℝ).prod (volume : Measure (Fin m → ℝ)))
      (volume : Measure (Fin (m + 1) → ℝ)) :=
    (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0).symm
  have hmp3 : MeasurePreserving e3
      (volume : Measure (Fin (m + 1) → ℝ))
      (volume : Measure (Space (m + 1))) :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (m + 1))).symm
  have hmp := hmp3.comp (hmp2.comp hmp1)
  have he_comp : (e3 ∘ e2 ∘ e1) = consSpace m := by
    ext ⟨x₀, y⟩ i; refine Fin.cases rfl (fun _ => rfl) i
  rwa [he_comp] at hmp

/-- Quadratic spherical phase `κ_D(v) = D^2 (1 - √(1 - ‖v‖^2 / D^2))`. -/
private def kappaD' {m : ℕ} (D : ℝ) (v : Space m) : ℝ :=
  D ^ 2 * (1 - Real.sqrt (1 - ‖v‖ ^ 2 / D ^ 2))

/-- Given an isometric frame `U : Space (m + 1) ≃ₗᵢ[ℝ] Space (m + 1)` with `U e₀ = θ`,
the tangent-space cap parametrization `ω(v) = U (√(1 - ‖v‖^2/D^2), v / D)`. -/
private def capOmegaU {m : ℕ} (D : ℝ) (U : Space (m + 1) ≃ₗᵢ[ℝ] Space (m + 1)) (v : Space m) :
    Space (m + 1) :=
  U (consSpace m (Real.sqrt (1 - ‖v‖ ^ 2 / D ^ 2), (1 / D) • v))

/-- Tangent projection of `y : Space (m + 1)` onto `Space m` via `U.symm`. -/
private def tangentProjU {m : ℕ} (U : Space (m + 1) ≃ₗᵢ[ℝ] Space (m + 1)) (y : Space (m + 1)) :
    Space m :=
  (WithLp.equiv 2 (Fin m → ℝ)).symm (fun i => U.symm y i.succ)

private lemma tangentProjU_cons {m : ℕ} (U : Space (m + 1) ≃ₗᵢ[ℝ] Space (m + 1))
    (y : Space (m + 1)) (θ : Space (m + 1))
    (hU : U (EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ)) = θ) :
    U.symm y = consSpace m (inner ℝ y θ, tangentProjU U y) := by
  ext i
  refine Fin.cases ?_ ?_ i
  · rw [consSpace_zero]
    have h1 : inner ℝ y θ = inner ℝ (U.symm y) (EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ)) := by
      rw [← hU, LinearIsometryEquiv.inner_map_eq_flip]; simp
    rw [h1, EuclideanSpace.inner_single_right]; simp
  · intro j; rw [consSpace_succ]; rfl

private lemma capOmegaU_mem_sphere {m : ℕ} {D : ℝ} (hD : 10 ≤ D)
    (U : Space (m + 1) ≃ₗᵢ[ℝ] Space (m + 1)) {v : Space m} (hv : ‖v‖ ≤ 3) :
    capOmegaU D U v ∈ Metric.sphere (0 : Space (m + 1)) 1 := by
  rw [Metric.mem_sphere, dist_zero_right]
  dsimp only [capOmegaU]
  rw [U.norm_map]
  have hsq : ‖consSpace m (Real.sqrt (1 - ‖v‖ ^ 2 / D ^ 2), (1 / D) • v)‖ ^ 2 = 1 := by
    rw [consSpace_norm_sq]
    have hD0 : 0 < D := by linarith
    have hv2 : ‖v‖ ^ 2 / D ^ 2 ≤ 1 := by
      rw [div_le_one (pow_pos hD0 2)]
      nlinarith [norm_nonneg v]
    rw [Real.sq_sqrt (by linarith), norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hD0),
      mul_pow, one_div, inv_pow, inv_mul_eq_div]
    ring
  nlinarith [norm_nonneg (consSpace m (Real.sqrt (1 - ‖v‖ ^ 2 / D ^ 2), (1 / D) • v))]

private lemma piProj_capOmegaU {m : ℕ} {D : ℝ} (hD : 10 ≤ D)
    (U : Space (m + 1) ≃ₗᵢ[ℝ] Space (m + 1)) (θ : Space (m + 1))
    (hU : U (EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ)) = θ)
    (P : Param (m + 1)) (v : Space m) :
    piProj (capOmegaU D U v) P =
      piProj θ P + inner ℝ ((1 / D) • tangentProjU U P.1) v -
        ((1 / D ^ 2) * inner ℝ P.1 θ) * kappaD' D v := by
  unfold piProj capOmegaU kappaD'
  have hDne : D ≠ 0 := by linarith
  have hinner : inner ℝ P.1 (U (consSpace m (Real.sqrt (1 - ‖v‖ ^ 2 / D ^ 2), (1 / D) • v))) =
      inner ℝ (U.symm P.1) (consSpace m (Real.sqrt (1 - ‖v‖ ^ 2 / D ^ 2), (1 / D) • v)) := by
    rw [LinearIsometryEquiv.inner_map_eq_flip]; simp
  rw [hinner, tangentProjU_cons U P.1 θ hU, consSpace_inner, real_inner_smul_right, real_inner_smul_left]
  field_simp [hDne]
  ring

private lemma capOmegaU_dist_theta {m : ℕ} {D : ℝ} (hD : 10 ≤ D)
    (U : Space (m + 1) ≃ₗᵢ[ℝ] Space (m + 1)) (θ : Space (m + 1))
    (hU : U (EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ)) = θ)
    {v : Space m} (hv : ‖v‖ ≤ 3) :
    ‖capOmegaU D U v - θ‖ ≤ 2 * ‖v‖ / D := by
  have hDpos : 0 < D := by linarith
  have hsub : capOmegaU D U v - θ =
      U (consSpace m (Real.sqrt (1 - ‖v‖ ^ 2 / D ^ 2) - 1, (1 / D) • v)) := by
    dsimp only [capOmegaU]
    rw [← hU, ← consSpace_e0 m, ← map_sub]
    congr 1
    ext i; refine Fin.cases ?_ ?_ i <;> simp [consSpace]
  rw [hsub, U.norm_map]
  have hsq : ‖consSpace m (Real.sqrt (1 - ‖v‖ ^ 2 / D ^ 2) - 1, (1 / D) • v)‖ ^ 2 ≤ (2 * ‖v‖ / D) ^ 2 := by
    rw [consSpace_norm_sq, norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hDpos),
      mul_pow, one_div, inv_pow, inv_mul_eq_div]
    have hv2 : ‖v‖ ^ 2 / D ^ 2 ≤ 1 := by
      rw [div_le_one (pow_pos hDpos 2)]; nlinarith [norm_nonneg v]
    have hs_nn : 0 ≤ Real.sqrt (1 - ‖v‖ ^ 2 / D ^ 2) := Real.sqrt_nonneg _
    have hs_le1 : Real.sqrt (1 - ‖v‖ ^ 2 / D ^ 2) ≤ 1 := Real.sqrt_le_one.mpr (by linarith [div_nonneg (sq_nonneg ‖v‖) (sq_nonneg D)])
    have h1 : (Real.sqrt (1 - ‖v‖ ^ 2 / D ^ 2) - 1) ^ 2 ≤ (1 - (1 - ‖v‖ ^ 2 / D ^ 2)) := by
      have : (Real.sqrt (1 - ‖v‖ ^ 2 / D ^ 2) - 1) ^ 2 =
          (1 - Real.sqrt (1 - ‖v‖ ^ 2 / D ^ 2)) * (1 - Real.sqrt (1 - ‖v‖ ^ 2 / D ^ 2)) := by ring
      have hfac : 1 - (1 - ‖v‖ ^ 2 / D ^ 2) =
          (1 - Real.sqrt (1 - ‖v‖ ^ 2 / D ^ 2)) * (1 + Real.sqrt (1 - ‖v‖ ^ 2 / D ^ 2)) := by
        nlinarith [Real.sq_sqrt (show 0 ≤ 1 - ‖v‖ ^ 2 / D ^ 2 by linarith)]
      rw [this, hfac]
      exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have h2 : (2 * ‖v‖ / D) ^ 2 = 4 * (‖v‖ ^ 2 / D ^ 2) := by ring
    rw [h2]; linarith [div_nonneg (sq_nonneg ‖v‖) (sq_nonneg D)]
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

private lemma capOmegaU_surj {m : ℕ} {D : ℝ} (hD : 10 ≤ D)
    (U : Space (m + 1) ≃ₗᵢ[ℝ] Space (m + 1)) (θ : Space (m + 1))
    (hU : U (EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ)) = θ)
    {u : Space (m + 1)} (hu : ‖u‖ = 1) (hdist : ‖u - θ‖ ≤ 2 / D) :
    ∃ v : Space m, ‖v‖ < 3 ∧ capOmegaU D U v = u := by
  have hDpos : 0 < D := by linarith
  let v : Space m := D • tangentProjU U u
  have hy_eq : U.symm u = consSpace m (inner ℝ u θ, tangentProjU U u) := tangentProjU_cons U u θ hU
  have hnorm_sq : (inner ℝ u θ) ^ 2 + ‖tangentProjU U u‖ ^ 2 = 1 := by
    have h1 : ‖U.symm u‖ ^ 2 = 1 := by rw [U.symm.norm_map, hu, one_pow]
    rw [hy_eq, consSpace_norm_sq] at h1; exact h1
  have hθ_norm : ‖θ‖ = 1 := by rw [← hU, U.norm_map]; simp
  have hsub_sq : ‖u - θ‖ ^ 2 = 2 - 2 * inner ℝ u θ := by
    rw [norm_sub_sq_real, hu, hθ_norm]; ring
  have hinner_pos : 0 < inner ℝ u θ := by
    have hle : ‖u - θ‖ ^ 2 ≤ (2 / D) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hdist 2
    have h4 : (2 / D) ^ 2 ≤ 4 / 100 := by
      rw [div_pow, div_le_div_iff₀ (pow_pos hDpos 2) (by norm_num)]
      nlinarith
    linarith
  have ht_le : ‖tangentProjU U u‖ ≤ 2 / D := by
    have hsub2 : U.symm (u - θ) = consSpace m (inner ℝ u θ - 1, tangentProjU U u) := by
      rw [map_sub, hy_eq, ← hU, U.symm_apply_apply, ← consSpace_e0 m]
      ext i; refine Fin.cases ?_ ?_ i <;> simp [consSpace]
    have hn : ‖tangentProjU U u‖ ^ 2 ≤ ‖u - θ‖ ^ 2 := by
      have h1 : ‖U.symm (u - θ)‖ ^ 2 = (inner ℝ u θ - 1) ^ 2 + ‖tangentProjU U u‖ ^ 2 := by
        rw [hsub2, consSpace_norm_sq]
      rw [U.symm.norm_map] at h1
      nlinarith [sq_nonneg (inner ℝ u θ - 1)]
    exact ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hn).trans hdist
  have hv_lt : ‖v‖ < 3 := by
    dsimp only [v]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hDpos]
    have : D * ‖tangentProjU U u‖ ≤ D * (2 / D) := mul_le_mul_of_nonneg_left ht_le hDpos.le
    rw [mul_div_cancel₀ 2 hDpos.ne'] at this
    linarith
  refine ⟨v, hv_lt, ?_⟩
  dsimp only [capOmegaU]
  apply U.symm.injective
  rw [U.symm_apply_apply, hy_eq]
  have hv1 : (1 / D) • v = tangentProjU U u := by
    dsimp only [v]; rw [smul_smul, one_div_mul_cancel hDpos.ne', one_smul]
  have hsq_eq : Real.sqrt (1 - ‖v‖ ^ 2 / D ^ 2) = inner ℝ u θ := by
    have hnorm_v : ‖v‖ ^ 2 / D ^ 2 = ‖tangentProjU U u‖ ^ 2 := by
      dsimp only [v]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos hDpos, mul_pow]
      field_simp [pow_ne_zero 2 hDpos.ne']
    rw [hnorm_v, show 1 - ‖tangentProjU U u‖ ^ 2 = (inner ℝ u θ) ^ 2 by linarith,
      Real.sqrt_sq hinner_pos.le]
  rw [hv1, hsq_eq]

set_option maxHeartbeats 600000 in
/-- Spherical integral change-of-variables on `𝕊^m` for functions supported on `{‖u - θ‖ ≤ 2 / D}`! -/
private lemma lintegral_sphere_cap_hd {m : ℕ} {D : ℝ} (hD : 10 ≤ D)
    (U : Space (m + 1) ≃ₗᵢ[ℝ] Space (m + 1)) (θ : Space (m + 1))
    (hU : U (EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ)) = θ)
    (f : Space (m + 1) → ℝ≥0∞) (hf_meas : Measurable f)
    (hf_supp : ∀ u : Space (m + 1), ‖u‖ = 1 → f u ≠ 0 → ‖u - θ‖ ≤ 2 / D) :
    (∫⁻ u : Metric.sphere (0 : Space (m + 1)) 1, f (u : Space (m + 1))
        ∂(volume : Measure (Space (m + 1))).toSphere) =
      ENNReal.ofReal (1 / D ^ m) *
        ∫⁻ v in {v : Space m | ‖v‖ < 3},
          f (capOmegaU D U v) *
            ENNReal.ofReal (1 / Real.sqrt (1 - ‖v‖ ^ 2 / D ^ 2)) := by
  have hDpos : 0 < D := by linarith
  have hm1_pos : (0 : ℝ) < (m + 1 : ℝ) := by positivity
  -- Step 1: Convert `toSphere` integral to ball integral `∫_{B(0,1)} F`
  let F : Space (m + 1) → ℝ≥0∞ := fun x =>
    if x ∈ Metric.ball (0 : Space (m + 1)) 1 \ {0} then f (‖x‖⁻¹ • x) else 0
  have hF_meas : Measurable F := by
    have hB : MeasurableSet (Metric.ball (0 : Space (m + 1)) 1 \ {0}) :=
      measurableSet_ball.diff (measurableSet_singleton 0)
    have hrad : Measurable (fun x : Space (m + 1) => f (‖x‖⁻¹ • x)) :=
      hf_meas.comp ((continuous_norm.measurable.inv).smul measurable_id)
    exact Measurable.ite hB hrad measurable_const
  have hF_ball : ∫⁻ x : Space (m + 1), F x =
      ENNReal.ofReal (1 / ((m + 1 : ℕ) : ℝ)) *
        ∫⁻ u : Metric.sphere (0 : Space (m + 1)) 1, f (u : Space (m + 1))
          ∂(volume : Measure (Space (m + 1))).toSphere := by
    have hfr : Module.finrank ℝ (Space (m + 1)) = m + 1 := finrank_euclideanSpace_fin
    haveI : Nontrivial (Space (m + 1)) :=
      Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [hfr]; omega)
    have hmp := (volume : Measure (Space (m + 1))).measurePreserving_homeomorphUnitSphereProd
    rw [hfr, Nat.add_sub_cancel] at hmp
    have hc : Continuous (fun z : Metric.sphere (0 : Space (m + 1)) 1 × Set.Ioi (0 : ℝ) =>
        (z.2 : ℝ) • (z.1 : Space (m + 1))) :=
      (continuous_subtype_val.comp continuous_snd).smul
        (continuous_subtype_val.comp continuous_fst)
    have hF2 : Measurable (fun z : Metric.sphere (0 : Space (m + 1)) 1 × Set.Ioi (0 : ℝ) =>
        F ((z.2 : ℝ) • (z.1 : Space (m + 1)))) := hF_meas.comp hc.measurable
    have hpol : ∫⁻ x : Space (m + 1), F x =
        ∫⁻ u : Metric.sphere (0 : Space (m + 1)) 1,
          (∫⁻ ρ in Set.Ioi (0 : ℝ), ENNReal.ofReal (ρ ^ m) * F (ρ • (u : Space (m + 1))))
          ∂(volume : Measure (Space (m + 1))).toSphere := by
      calc (∫⁻ x, F x) = ∫⁻ x in ({0}ᶜ : Set (Space (m + 1))), F x := by
            rw [restrict_compl_singleton]
        _ = ∫⁻ x : ({0}ᶜ : Set (Space (m + 1))), F x
              ∂((volume : Measure (Space (m + 1))).comap Subtype.val) :=
            (lintegral_subtype_comap (measurableSet_singleton _).compl F).symm
        _ = ∫⁻ x : ({0}ᶜ : Set (Space (m + 1))),
              F (((homeomorphUnitSphereProd (Space (m + 1)) x).2 : ℝ) •
                ((homeomorphUnitSphereProd (Space (m + 1)) x).1 : Space (m + 1)))
              ∂((volume : Measure (Space (m + 1))).comap Subtype.val) := by
            refine lintegral_congr fun x => ?_
            have e := congrArg Subtype.val ((homeomorphUnitSphereProd (Space (m + 1))).symm_apply_apply x)
            rw [homeomorphUnitSphereProd_symm_apply_coe] at e
            exact congrArg F e.symm
        _ = ∫⁻ z, F ((z.2 : ℝ) • (z.1 : Space (m + 1)))
              ∂((volume : Measure (Space (m + 1))).toSphere.prod (Measure.volumeIoiPow m)) :=
            hmp.lintegral_comp hF2
        _ = ∫⁻ u : Metric.sphere (0 : Space (m + 1)) 1, (∫⁻ r : Set.Ioi (0 : ℝ),
              F ((r : ℝ) • (u : Space (m + 1))) ∂(Measure.volumeIoiPow m))
              ∂(volume : Measure (Space (m + 1))).toSphere := lintegral_prod _ hF2.aemeasurable
        _ = _ := by
            refine lintegral_congr fun u => ?_
            have hm1 : Measurable (fun r : Set.Ioi (0 : ℝ) => ENNReal.ofReal ((r : ℝ) ^ m)) :=
              (measurable_subtype_coe.pow_const _).ennreal_ofReal
            have hm2 : Measurable (fun r : Set.Ioi (0 : ℝ) => F ((r : ℝ) • (u : Space (m + 1)))) :=
              hF_meas.comp (continuous_subtype_val.smul continuous_const).measurable
            rw [Measure.volumeIoiPow, lintegral_withDensity_eq_lintegral_mul _ hm1 hm2]
            exact lintegral_subtype_comap measurableSet_Ioi
              (fun ρ : ℝ => ENNReal.ofReal (ρ ^ m) * F (ρ • (u : Space (m + 1))))
    rw [hpol]
    have hinner : ∀ u : Metric.sphere (0 : Space (m + 1)) 1,
        (∫⁻ ρ in Set.Ioi (0 : ℝ), ENNReal.ofReal (ρ ^ m) * F (ρ • (u : Space (m + 1)))) =
          ENNReal.ofReal (1 / ((m + 1 : ℕ) : ℝ)) * f (u : Space (m + 1)) := by
      intro u
      have hu1 : ‖(u : Space (m + 1))‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using u.2
      have hrew : (∫⁻ ρ in Set.Ioi (0 : ℝ), ENNReal.ofReal (ρ ^ m) * F (ρ • (u : Space (m + 1)))) =
          ∫⁻ ρ in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (ρ ^ m) * f (u : Space (m + 1)) := by
        rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioo]
        refine lintegral_congr fun ρ => ?_
        simp only [Set.indicator_apply, Set.mem_Ioi, Set.mem_Ioo]
        by_cases h1 : 0 < ρ
        · have hnorm : ‖ρ • (u : Space (m + 1))‖ = ρ := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos h1, hu1, mul_one]
          have hne0 : ρ • (u : Space (m + 1)) ≠ 0 := by
            intro h0; have := congrArg norm h0; rw [hnorm, norm_zero] at this; exact h1.ne' this
          by_cases h2 : ρ < 1
          · have hmB : ρ • (u : Space (m + 1)) ∈ Metric.ball (0 : Space (m + 1)) 1 \ {0} :=
              ⟨by rw [Metric.mem_ball, dist_zero_right, hnorm]; exact h2, hne0⟩
            rw [if_pos h1, if_pos ⟨h1, h2⟩]
            dsimp only [F]; rw [if_pos hmB, hnorm, smul_smul, inv_mul_cancel₀ h1.ne', one_smul]
          · have hmB : ρ • (u : Space (m + 1)) ∉ Metric.ball (0 : Space (m + 1)) 1 \ {0} := by
              intro h; have h1' := h.1; rw [Metric.mem_ball, dist_zero_right, hnorm] at h1'; exact h2 h1'
            rw [if_pos h1, if_neg (fun h => h2 h.2)]
            dsimp only [F]; rw [if_neg hmB, mul_zero]
        · rw [if_neg h1, if_neg (fun h => h1 h.1)]
      rw [hrew, lintegral_mul_const (f (u : Space (m + 1)))
        (f := fun ρ : ℝ => ENNReal.ofReal (ρ ^ m))
        (ENNReal.continuous_ofReal.measurable.comp (continuous_id.pow m).measurable)]
      congr 1
      rw [← ofReal_integral_eq_lintegral_ofReal
        ((continuousOn_pow m).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self)
        ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun r hr => pow_nonneg hr.1.le m))]
      congr 1
      rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one, integral_pow]
      simp [Nat.cast_add, Nat.cast_one]
    simp_rw [hinner]
    exact lintegral_const_mul _ (hf_meas.comp continuous_subtypeVal.measurable)
  -- Step 2: Rotate by `U` (`U.measurePreserving`) and change variables via `Φ₀`
  let coordCLM : ∀ {n : ℕ}, Fin n → Space n →L[ℝ] ℝ := fun {n} i =>
    (ContinuousLinearMap.proj (R := ℝ) i).comp (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap
  have hcoordCLM : ∀ {n : ℕ} (i : Fin n) (y : Space n), coordCLM i y = y i := fun _ _ => rfl
  let tail : Space (m + 1) →L[ℝ] Space m :=
    (EuclideanSpace.equiv (Fin m) ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun i : Fin m => coordCLM i.succ)
  have htail_apply : ∀ (x : Space (m + 1)) (i : Fin m), tail x i = x i.succ := fun _ _ => rfl
  let Φ₀ : Space (m + 1) → Space (m + 1) := fun x =>
    consSpace m (x 0 * Real.sqrt (1 - ‖tail x‖ ^ 2 / D ^ 2), (x 0 / D) • tail x)
  let W : Set (Space (m + 1)) := {x : Space (m + 1) | 0 < x 0 ∧ x 0 < 1 ∧ ‖tail x‖ < 3}
  have hW_meas : MeasurableSet W := by
    have h0 : Measurable (fun x : Space (m + 1) => x 0) := (PiLp.continuous_apply 2 _ 0).measurable
    have ht : Measurable (fun x : Space (m + 1) => ‖tail x‖) := tail.continuous.norm.measurable
    change MeasurableSet ({x : Space (m + 1) | 0 < x 0} ∩
      ({x : Space (m + 1) | x 0 < 1} ∩ {x : Space (m + 1) | ‖tail x‖ < 3}))
    exact (measurableSet_lt measurable_const h0).inter
      ((measurableSet_lt h0 measurable_const).inter (measurableSet_lt ht measurable_const))
  -- Derivative `f' x` of `Φ₀` on `W`
  let f' : Space (m + 1) → (Space (m + 1) →L[ℝ] Space (m + 1)) := fun x =>
    let r := x 0
    let v := tail x
    let s := Real.sqrt (1 - ‖v‖ ^ 2 / D ^ 2)
    let c0 : Space (m + 1) →L[ℝ] ℝ :=
      (s • (coordCLM (0 : Fin (m + 1)))) -
        ((r / (D ^ 2 * s)) • (innerSL ℝ v).comp tail)
    let ct : Space (m + 1) →L[ℝ] Space m :=
      ((1 / D) • ((coordCLM (0 : Fin (m + 1))).smulRight v)) +
        ((r / D) • tail)
    (EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun i : Fin (m + 1) =>
        Fin.cases c0 (fun j => (coordCLM j).comp ct) i)
  have hf'_zero : ∀ x h, (f' x h) 0 =
      h 0 * Real.sqrt (1 - ‖tail x‖ ^ 2 / D ^ 2) -
        (x 0 / (D ^ 2 * Real.sqrt (1 - ‖tail x‖ ^ 2 / D ^ 2))) * inner ℝ (tail x) (tail h) := by
    intro x h
    change (Real.sqrt (1 - ‖tail x‖ ^ 2 / D ^ 2) * h 0 -
        x 0 / (D ^ 2 * Real.sqrt (1 - ‖tail x‖ ^ 2 / D ^ 2)) * inner ℝ (tail x) (tail h)) = _
    ring
  have hf'_succ : ∀ x h (j : Fin m), (f' x h) j.succ =
      (h 0 / D) * (tail x) j + (x 0 / D) * h j.succ := by
    intro x h j
    change (1 / D * (h 0 * (tail x) j) + x 0 / D * h j.succ) = _
    ring
  have hΦ₀_deriv : ∀ x ∈ W, HasFDerivWithinAt Φ₀ (f' x) W x := by
    intro x hx
    have hs_pos : 0 < 1 - ‖tail x‖ ^ 2 / D ^ 2 := by
      have h1 : ‖tail x‖ ^ 2 < 9 := by nlinarith [hx.2.2, norm_nonneg (tail x)]
      have h2 : ‖tail x‖ ^ 2 / D ^ 2 < 1 := (div_lt_one (pow_pos hDpos 2)).mpr (by nlinarith)
      linarith
    have hsqrt_pos : 0 < Real.sqrt (1 - ‖tail x‖ ^ 2 / D ^ 2) := Real.sqrt_pos.mpr hs_pos
    have hcoord0 : HasFDerivAt (fun y : Space (m + 1) => y 0) (coordCLM (0 : Fin (m + 1))) x :=
      (coordCLM (0 : Fin (m + 1))).hasFDerivAt
    have htail_fd : HasFDerivAt (fun y : Space (m + 1) => tail y) tail x := tail.hasFDerivAt
    have hnormsq_fd : HasFDerivAt (fun y : Space (m + 1) => ‖tail y‖ ^ 2)
        ((2 : ℝ) • (innerSL ℝ (tail x)).comp tail) x := by
      have h1 : HasFDerivAt (fun z : Space m => ‖z‖ ^ 2) ((2 : ℝ) • innerSL ℝ (tail x)) (tail x) := by
        have hi := (hasFDerivAt_id (tail x)).inner ℝ (hasFDerivAt_id (tail x))
        have hfn : (fun z : Space m => inner ℝ (id z) (id z)) = fun z => ‖z‖ ^ 2 :=
          funext fun z => real_inner_self_eq_norm_sq z
        rw [hfn] at hi
        refine hi.congr_fderiv ?_
        ext h; simp [two_mul, real_inner_comm]
      exact (h1.comp x htail_fd).congr_fderiv (by ext h; simp)
    have hrad_fd : HasFDerivAt (fun y : Space (m + 1) => 1 - ‖tail y‖ ^ 2 / D ^ 2)
        ((-(2 / D ^ 2 : ℝ)) • (innerSL ℝ (tail x)).comp tail) x := by
      have hdiv : HasFDerivAt (fun y : Space (m + 1) => ‖tail y‖ ^ 2 / D ^ 2)
          ((D ^ 2)⁻¹ • ((2 : ℝ) • (innerSL ℝ (tail x)).comp tail)) x := by
        have h1 := hnormsq_fd.mul_const (D ^ 2)⁻¹
        have hfn : (fun y : Space (m + 1) => ‖tail y‖ ^ 2 * (D ^ 2)⁻¹) = fun y => ‖tail y‖ ^ 2 / D ^ 2 :=
          funext fun y => (div_eq_mul_inv _ _).symm
        rw [hfn] at h1
        exact h1.congr_fderiv (by ext h; simp [mul_comm])
      refine ((hasFDerivAt_const (1 : ℝ) x).sub hdiv).congr_fderiv ?_
      ext h; simp; ring
    have hsq_fd : HasFDerivAt (fun y : Space (m + 1) => Real.sqrt (1 - ‖tail y‖ ^ 2 / D ^ 2))
        ((-(1 / (D ^ 2 * Real.sqrt (1 - ‖tail x‖ ^ 2 / D ^ 2)))) • (innerSL ℝ (tail x)).comp tail) x := by
      refine ((Real.hasDerivAt_sqrt hs_pos.ne').comp_hasFDerivAt x hrad_fd).congr_fderiv ?_
      ext h; simp; field_simp [pow_ne_zero 2 hDpos.ne', hsqrt_pos.ne']
    have h0_fd : HasFDerivAt (fun y : Space (m + 1) => Φ₀ y 0)
        ((coordCLM (0 : Fin (m + 1))).comp (f' x)) x := by
      have hfn : (fun y : Space (m + 1) => Φ₀ y 0) =
          fun y => y 0 * Real.sqrt (1 - ‖tail y‖ ^ 2 / D ^ 2) := funext fun y => consSpace_zero m _ _
      rw [hfn]
      refine (hcoord0.mul hsq_fd).congr_fderiv ?_
      ext h
      simp only [ContinuousLinearMap.comp_apply, hcoordCLM, hf'_zero,
        add_apply, smul_apply, innerSL_apply_apply, smul_eq_mul]
      ring
    have hj_fd : ∀ j : Fin m, HasFDerivAt (fun y : Space (m + 1) => Φ₀ y j.succ)
        ((coordCLM j.succ).comp (f' x)) x := by
      intro j
      have hfn : (fun y : Space (m + 1) => Φ₀ y j.succ) =
          fun y => (y 0 / D) * (tail y) j := funext fun y => by
        dsimp only [Φ₀]; rw [consSpace_succ]; rfl
      rw [hfn]
      have ha : HasFDerivAt (fun y : Space (m + 1) => y 0 / D) (D⁻¹ • coordCLM (0 : Fin (m + 1))) x := by
        have h1 := hcoord0.mul_const D⁻¹
        have hfn : (fun y : Space (m + 1) => y 0 * D⁻¹) = fun y => y 0 / D :=
          funext fun y => (div_eq_mul_inv _ _).symm
        rw [hfn] at h1
        exact h1.congr_fderiv (by ext h; simp [mul_comm])
      have hb := (coordCLM j).hasFDerivAt.comp x htail_fd
      refine (ha.mul hb).congr_fderiv ?_
      ext h
      simp only [ContinuousLinearMap.comp_apply, Function.comp_apply, hcoordCLM, hf'_succ,
        add_apply, smul_apply, smul_eq_mul, htail_apply]
      ring
    have hpi : HasFDerivAt (fun y : Space (m + 1) => fun i : Fin (m + 1) => Φ₀ y i)
        (ContinuousLinearMap.pi fun i => (coordCLM i).comp (f' x)) x :=
      hasFDerivAt_pi.mpr fun i => Fin.cases h0_fd hj_fd i
    have hcomp := (EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp x hpi
    have hfun_eq : ((EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm.toContinuousLinearMap ∘
        fun y : Space (m + 1) => fun i : Fin (m + 1) => Φ₀ y i) = Φ₀ := by
      funext y; ext i; rfl
    rw [hfun_eq] at hcomp
    exact (hcomp.congr_fderiv (by ext h i; rfl)).hasFDerivWithinAt
  -- Determinant `|(f' x).det| = x 0 ^ m / (D ^ m * √(1 - ‖tail x‖^2 / D^2))`
  have hdet : ∀ x ∈ W, |(f' x).det| =
      x 0 ^ m / (D ^ m * Real.sqrt (1 - ‖tail x‖ ^ 2 / D ^ 2)) := by
    intro x hx
    set r := x 0
    set v := tail x
    set s := Real.sqrt (1 - ‖v‖ ^ 2 / D ^ 2)
    have hr_pos : 0 < r := hx.1
    have hs_sq_pos : 0 < 1 - ‖v‖ ^ 2 / D ^ 2 := by
      have h1 : ‖v‖ ^ 2 < 9 := by nlinarith [hx.2.2, norm_nonneg v]
      have h2 : ‖v‖ ^ 2 / D ^ 2 < 1 := (div_lt_one (pow_pos hDpos 2)).mpr (by nlinarith)
      linarith
    have hs_pos : 0 < s := Real.sqrt_pos.mpr hs_sq_pos
    let b := (EuclideanSpace.basisFun (Fin (m + 1)) ℝ).toBasis
    let M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := LinearMap.toMatrix b b (f' x).toLinearMap
    let E' : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
      Matrix.of fun i j =>
        Fin.cases (Fin.cases (1 : ℝ) (fun k => (1 / (D * s)) * v k) j)
          (fun i' => if i'.succ = j then (1 : ℝ) else 0) i
    have hE'_upper : E'.BlockTriangular id := by
      intro i j hij
      change j < i at hij
      refine Fin.cases (fun h => (Fin.not_lt_zero _ h).elim) (fun i' h => ?_) i hij
      simp only [E', Matrix.of_apply, Fin.cases_succ]
      rw [if_neg (ne_of_gt h)]
    have hdetE' : E'.det = 1 := by
      rw [Matrix.det_of_upperTriangular hE'_upper]
      refine Finset.prod_eq_one fun i _ => ?_
      refine Fin.cases ?_ ?_ i <;> simp [E']
    have hM_entry : ∀ i j : Fin (m + 1), M i j = (f' x (EuclideanSpace.basisFun (Fin (m + 1)) ℝ j)) i := fun i j => by
      simp [M, b, LinearMap.toMatrix_apply, EuclideanSpace.basisFun_repr]
    let L : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := E' * M
    have hL00 : L 0 0 = 1 / s := by
      dsimp only [L]
      rw [Matrix.mul_apply, Fin.sum_univ_succ]
      simp only [E', Matrix.of_apply, Fin.cases_zero, hM_entry, one_mul]
      have hb0 : (EuclideanSpace.basisFun (Fin (m + 1)) ℝ 0) 0 = 1 := by simp [EuclideanSpace.basisFun_apply]
      have hbt0 : tail (EuclideanSpace.basisFun (Fin (m + 1)) ℝ 0) = 0 := by
        ext k; rw [htail_apply]; simp [EuclideanSpace.basisFun_apply]
      rw [hf'_zero, hb0, hbt0, inner_zero_right, mul_zero, sub_zero, one_mul]
      have hsum : ∑ k : Fin m, (1 / (D * s) * v k) * (f' x (EuclideanSpace.basisFun (Fin (m + 1)) ℝ 0)) k.succ =
          ‖v‖ ^ 2 / (D ^ 2 * s) := by
        have hterm : ∀ k : Fin m, (1 / (D * s) * v k) * (f' x (EuclideanSpace.basisFun (Fin (m + 1)) ℝ 0)) k.succ =
            (1 / (D ^ 2 * s)) * (v k) ^ 2 := by
          intro k
          rw [hf'_succ, hb0]
          have hbk : (EuclideanSpace.basisFun (Fin (m + 1)) ℝ 0) k.succ = 0 := by simp [EuclideanSpace.basisFun_apply]
          rw [hbk, mul_zero, add_zero]; ring
        simp_rw [hterm, ← Finset.mul_sum]
        rw [← EuclideanSpace.real_norm_sq_eq]; ring
      change s + ∑ k : Fin m, (1 / (D * s) * v k) * (f' x (EuclideanSpace.basisFun (Fin (m + 1)) ℝ 0)) k.succ = 1 / s
      rw [hsum]
      have hs2 : s ^ 2 = 1 - ‖v‖ ^ 2 / D ^ 2 := Real.sq_sqrt hs_sq_pos.le
      have hne1 : D ^ 2 ≠ 0 := pow_ne_zero 2 hDpos.ne'
      have hne2 : s ≠ 0 := hs_pos.ne'
      calc s + ‖v‖ ^ 2 / (D ^ 2 * s) = (s ^ 2 + ‖v‖ ^ 2 / D ^ 2) / s := by field_simp [hne1, hne2]
        _ = 1 / s := by rw [hs2]; ring
    have hL0j : ∀ j : Fin m, L 0 j.succ = 0 := by
      intro j
      dsimp only [L]
      rw [Matrix.mul_apply, Fin.sum_univ_succ]
      simp only [E', Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, hM_entry, one_mul]
      have hb0 : (EuclideanSpace.basisFun (Fin (m + 1)) ℝ j.succ) 0 = 0 := by simp [EuclideanSpace.basisFun_apply]
      have hinner : inner ℝ v (tail (EuclideanSpace.basisFun (Fin (m + 1)) ℝ j.succ)) = v j := by
        rw [PiLp.inner_apply]
        have hterm : ∀ k : Fin m, inner ℝ (v k) ((tail (EuclideanSpace.basisFun (Fin (m + 1)) ℝ j.succ)) k) =
            if k = j then v j else 0 := by
          intro k
          change inner ℝ (v k) ((EuclideanSpace.basisFun (Fin (m + 1)) ℝ j.succ) k.succ) = _
          by_cases hkj : k = j
          · subst hkj
            have h1 : (EuclideanSpace.basisFun (Fin (m + 1)) ℝ k.succ) k.succ = 1 := by simp [EuclideanSpace.basisFun_apply]
            rw [h1, if_pos rfl]; simp
          · have hne : k.succ ≠ j.succ := fun h => hkj (Fin.succ_inj.mp h)
            have h0 : (EuclideanSpace.basisFun (Fin (m + 1)) ℝ j.succ) k.succ = 0 := by
              simp [EuclideanSpace.basisFun_apply, hne.symm]
            rw [h0, if_neg hkj]; simp
        simp_rw [hterm]; simp
      rw [hf'_zero, hb0, zero_mul, zero_sub, hinner]
      have hsum : ∑ k : Fin m, (1 / (D * s) * v k) * (f' x (EuclideanSpace.basisFun (Fin (m + 1)) ℝ j.succ)) k.succ =
          (r / (D ^ 2 * s)) * v j := by
        have hterm : ∀ k : Fin m, (1 / (D * s) * v k) * (f' x (EuclideanSpace.basisFun (Fin (m + 1)) ℝ j.succ)) k.succ =
            if k = j then (r / (D ^ 2 * s)) * v j else 0 := by
          intro k
          rw [hf'_succ, hb0, zero_div, zero_mul, zero_add]
          by_cases hkj : k = j
          · subst hkj
            have h1 : (EuclideanSpace.basisFun (Fin (m + 1)) ℝ k.succ) k.succ = 1 := by simp [EuclideanSpace.basisFun_apply]
            rw [h1, mul_one, if_pos rfl]; ring
          · have hne : k.succ ≠ j.succ := fun h => hkj (Fin.succ_inj.mp h)
            have h0 : (EuclideanSpace.basisFun (Fin (m + 1)) ℝ j.succ) k.succ = 0 := by
              simp [EuclideanSpace.basisFun_apply, hne.symm]
            rw [h0, mul_zero, mul_zero, if_neg hkj]
        simp_rw [hterm]; simp
      rw [hsum]; ring
    have hLij : ∀ (i : Fin m) (j : Fin (m + 1)), L i.succ j = M i.succ j := by
      intro i j
      dsimp only [L]
      rw [Matrix.mul_apply]
      have hterm : ∀ k : Fin (m + 1), E' i.succ k * M k j = if k = i.succ then M i.succ j else 0 := by
        intro k
        simp only [E', Matrix.of_apply, Fin.cases_succ]
        by_cases hki : k = i.succ
        · subst hki; simp
        · rw [if_neg (Ne.symm hki), zero_mul, if_neg hki]
      simp_rw [hterm]; simp
    have hL_lower : L.BlockTriangular OrderDual.toDual := by
      intro i j hij
      have hlt : i < j := hij
      refine Fin.cases ?_ ?_ i hlt
      · refine Fin.cases (fun h => (lt_irrefl _ h).elim) (fun j' _ => hL0j j') j
      · intro i'
        refine Fin.cases (fun h => (Fin.not_lt_zero _ h).elim) (fun j' hlt' => ?_) j
        rw [hLij i' j'.succ, hM_entry, hf'_succ]
        have hb0 : (EuclideanSpace.basisFun (Fin (m + 1)) ℝ j'.succ) 0 = 0 := by simp [EuclideanSpace.basisFun_apply]
        have hbi : (EuclideanSpace.basisFun (Fin (m + 1)) ℝ j'.succ) i'.succ = 0 := by
          simp [EuclideanSpace.basisFun_apply, (ne_of_lt hlt').symm]
        rw [hb0, hbi]; ring
    have hdetL : L.det = r ^ m / (D ^ m * s) := by
      rw [Matrix.det_of_lowerTriangular L hL_lower, Fin.prod_univ_succ, hL00]
      have hdiag : ∀ i : Fin m, L i.succ i.succ = r / D := by
        intro i
        rw [hLij i i.succ, hM_entry, hf'_succ]
        have hb0 : (EuclideanSpace.basisFun (Fin (m + 1)) ℝ i.succ) 0 = 0 := by simp [EuclideanSpace.basisFun_apply]
        have hbi : (EuclideanSpace.basisFun (Fin (m + 1)) ℝ i.succ) i.succ = 1 := by simp [EuclideanSpace.basisFun_apply]
        rw [hb0, hbi]; ring
      simp_rw [hdiag, Finset.prod_const, Finset.card_univ, Fintype.card_fin, div_pow]
      ring
    have hdetM : (f' x).det = r ^ m / (D ^ m * s) := by
      change LinearMap.det (f' x).toLinearMap = _
      rw [← LinearMap.det_toMatrix b]
      change M.det = _
      have h1 : L.det = E'.det * M.det := Matrix.det_mul E' M
      rw [hdetL, hdetE', one_mul] at h1
      exact h1.symm
    rw [hdetM, abs_of_pos (by positivity)]
  -- Injectivity of `Φ₀` on `W`
  have hΦ₀_inj : Set.InjOn Φ₀ W := by
    intro x hx y hy heq
    have hnx : ‖Φ₀ x‖ = x 0 := by
      have hsq : ‖Φ₀ x‖ ^ 2 = x 0 ^ 2 := by
        dsimp only [Φ₀]; rw [consSpace_norm_sq, mul_pow]
        have hv2 : ‖tail x‖ ^ 2 / D ^ 2 ≤ 1 := by
          rw [div_le_one (pow_pos hDpos 2)]; nlinarith [hx.2.2, norm_nonneg (tail x)]
        rw [Real.sq_sqrt (by linarith), norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hx.1 hDpos),
          mul_pow, div_pow]
        field_simp [pow_ne_zero 2 hDpos.ne']; ring
      exact (sq_eq_sq₀ (norm_nonneg _) hx.1.le).mp hsq
    have hny : ‖Φ₀ y‖ = y 0 := by
      have hsq : ‖Φ₀ y‖ ^ 2 = y 0 ^ 2 := by
        dsimp only [Φ₀]; rw [consSpace_norm_sq, mul_pow]
        have hv2 : ‖tail y‖ ^ 2 / D ^ 2 ≤ 1 := by
          rw [div_le_one (pow_pos hDpos 2)]; nlinarith [hy.2.2, norm_nonneg (tail y)]
        rw [Real.sq_sqrt (by linarith), norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hy.1 hDpos),
          mul_pow, div_pow]
        field_simp [pow_ne_zero 2 hDpos.ne']; ring
      exact (sq_eq_sq₀ (norm_nonneg _) hy.1.le).mp hsq
    have h0 : x 0 = y 0 := by rw [← hnx, ← hny, heq]
    ext i
    refine Fin.cases h0 (fun j => ?_) i
    have hj : (Φ₀ x) j.succ = (Φ₀ y) j.succ := congrArg (fun z : Space (m + 1) => z j.succ) heq
    dsimp only [Φ₀] at hj
    rw [consSpace_succ, consSpace_succ, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul,
      htail_apply, htail_apply, h0] at hj
    exact mul_left_cancel₀ (div_pos hy.1 hDpos).ne' hj
  -- Every `y` with `F (U y) ≠ 0` lies in `Φ₀ '' W`
  have hFU : ∫⁻ x : Space (m + 1), F x = ∫⁻ y : Space (m + 1), F (U y) :=
    (U.measurePreserving.lintegral_comp_emb U.toHomeomorph.measurableEmbedding F).symm
  have hsupp_img : ∫⁻ y : Space (m + 1), F (U y) = ∫⁻ y in Φ₀ '' W, F (U y) := by
    refine (setLIntegral_eq_of_support_subset ?_).symm
    intro y hy
    simp only [Function.mem_support, ne_eq] at hy
    have hUyB : U y ∈ Metric.ball (0 : Space (m + 1)) 1 \ {0} := by
      by_contra hnot
      apply hy; dsimp only [F]; rw [if_neg hnot]
    have hy0 : y ≠ 0 := fun h0 => hUyB.2 (by rw [h0, map_zero]; exact Set.mem_singleton 0)
    have hyn : 0 < ‖y‖ := norm_pos_iff.mpr hy0
    have hyn1 : ‖y‖ < 1 := by
      have := hUyB.1; rwa [Metric.mem_ball, dist_zero_right, U.norm_map] at this
    let u := ‖U y‖⁻¹ • U y
    have hu1 : ‖u‖ = 1 := by
      dsimp only [u]
      rw [norm_smul, Real.norm_eq_abs, U.norm_map, abs_of_pos (inv_pos.mpr hyn),
        inv_mul_cancel₀ hyn.ne']
    have hfne : f u ≠ 0 := by
      dsimp only [F] at hy; rw [if_pos hUyB] at hy; exact hy
    have hdist : ‖u - θ‖ ≤ 2 / D := hf_supp u hu1 hfne
    obtain ⟨v, hv3, hv_eq⟩ := capOmegaU_surj hD U θ hU hu1 hdist
    let x : Space (m + 1) := consSpace m (‖y‖, v)
    have hxW : x ∈ W := by
      refine ⟨?_, ?_, ?_⟩
      · simpa [x, consSpace_zero] using hyn
      · simpa [x, consSpace_zero] using hyn1
      · have htx : tail x = v := by ext k; rw [htail_apply]; simp [x, consSpace_succ]
        rwa [htx]
    refine ⟨x, hxW, ?_⟩
    have htx : tail x = v := by ext k; rw [htail_apply]; simp [x, consSpace_succ]
    have hx0 : x 0 = ‖y‖ := consSpace_zero m ‖y‖ v
    apply U.injective
    have hUΦ : U (Φ₀ x) = ‖y‖ • capOmegaU D U v := by
      dsimp only [Φ₀, capOmegaU]
      rw [hx0, htx, ← map_smul, ← consSpace_smul]
      congr 1; congr 1
      rw [smul_smul]; congr 1; ring
    rw [hUΦ, hv_eq]
    dsimp only [u]
    rw [U.norm_map, smul_smul, mul_inv_cancel₀ hyn.ne', one_smul]
  have hchg := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hW_meas hΦ₀_deriv hΦ₀_inj
    (fun y => F (U y))
  have hF_on_W : ∀ x ∈ W, F (U (Φ₀ x)) = f (capOmegaU D U (tail x)) := by
    intro x hx
    have hUΦ : U (Φ₀ x) = x 0 • capOmegaU D U (tail x) := by
      dsimp only [Φ₀, capOmegaU]
      rw [← U.map_smul, ← consSpace_smul]
      congr 1; congr 1
      rw [smul_smul]; congr 1; ring
    have hmemS := capOmegaU_mem_sphere hD U hx.2.2.le
    have hnorm1 : ‖capOmegaU D U (tail x)‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hmemS
    have hnorm : ‖U (Φ₀ x)‖ = x 0 := by
      rw [hUΦ, norm_smul, Real.norm_eq_abs, abs_of_pos hx.1, hnorm1, mul_one]
    have hne0 : U (Φ₀ x) ≠ 0 := fun h0 => hx.1.ne' (by rw [← hnorm, h0, norm_zero])
    have hmB : U (Φ₀ x) ∈ Metric.ball (0 : Space (m + 1)) 1 \ {0} :=
      ⟨by rw [Metric.mem_ball, dist_zero_right, hnorm]; exact hx.2.1, hne0⟩
    dsimp only [F]
    rw [if_pos hmB, hnorm, hUΦ, smul_smul, inv_mul_cancel₀ hx.1.ne', one_smul]
  -- Evaluate the integral over `W` via `space_split_mp m`!
  have hW_rhs : (∫⁻ x in W, ENNReal.ofReal |(f' x).det| * F (U (Φ₀ x))) =
      ENNReal.ofReal (1 / ((m + 1 : ℕ) : ℝ)) * (ENNReal.ofReal (1 / D ^ m) *
        ∫⁻ v in {v : Space m | ‖v‖ < 3},
          f (capOmegaU D U v) * ENNReal.ofReal (1 / Real.sqrt (1 - ‖v‖ ^ 2 / D ^ 2))) := by
    have hrew : (∫⁻ x in W, ENNReal.ofReal |(f' x).det| * F (U (Φ₀ x))) =
        ∫⁻ x in W, ENNReal.ofReal (x 0 ^ m) *
          (ENNReal.ofReal (1 / D ^ m) *
            (f (capOmegaU D U (tail x)) *
              ENNReal.ofReal (1 / Real.sqrt (1 - ‖tail x‖ ^ 2 / D ^ 2)))) := by
      refine setLIntegral_congr_fun hW_meas fun x hx => ?_
      rw [hdet x hx, hF_on_W x hx]
      have hfac : x 0 ^ m / (D ^ m * Real.sqrt (1 - ‖tail x‖ ^ 2 / D ^ 2)) =
          x 0 ^ m * ((1 / D ^ m) * (1 / Real.sqrt (1 - ‖tail x‖ ^ 2 / D ^ 2))) := by ring
      rw [hfac, ENNReal.ofReal_mul (pow_nonneg hx.1.le m), ENNReal.ofReal_mul (by positivity)]
      ring
    rw [hrew]
    let e_cons : ℝ × Space m ≃ᵐ Space (m + 1) :=
      ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.toLp 2 (Fin m → ℝ)).symm).trans
        (((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0).symm).trans
          (MeasurableEquiv.toLp 2 (Fin (m + 1) → ℝ)))
    have he_eq : (e_cons : ℝ × Space m → Space (m + 1)) = consSpace m := by
      ext ⟨r, v⟩ i; refine Fin.cases rfl (fun _ => rfl) i
    have hcomp := (space_split_mp m).lintegral_comp_emb (he_eq ▸ e_cons.measurableEmbedding)
      (W.indicator fun x => ENNReal.ofReal (x 0 ^ m) *
        (ENNReal.ofReal (1 / D ^ m) *
          (f (capOmegaU D U (tail x)) *
            ENNReal.ofReal (1 / Real.sqrt (1 - ‖tail x‖ ^ 2 / D ^ 2)))))
    rw [← lintegral_indicator hW_meas, ← hcomp]
    have hB_meas : MeasurableSet {v : Space m | ‖v‖ < 3} :=
      measurableSet_lt continuous_norm.measurable measurable_const
    have hsplit_ind : (fun p : ℝ × Space m =>
        W.indicator (fun x => ENNReal.ofReal (x 0 ^ m) *
          (ENNReal.ofReal (1 / D ^ m) *
            (f (capOmegaU D U (tail x)) *
              ENNReal.ofReal (1 / Real.sqrt (1 - ‖tail x‖ ^ 2 / D ^ 2))))) (consSpace m p)) =
      fun p => ((Set.Ioo (0 : ℝ) 1).indicator (fun r => ENNReal.ofReal (r ^ m)) p.1) *
        ({v : Space m | ‖v‖ < 3}).indicator (fun v => ENNReal.ofReal (1 / D ^ m) *
          (f (capOmegaU D U v) * ENNReal.ofReal (1 / Real.sqrt (1 - ‖v‖ ^ 2 / D ^ 2)))) p.2 := by
      funext ⟨r, v⟩
      have h0 : consSpace m (r, v) 0 = r := consSpace_zero m r v
      have ht : tail (consSpace m (r, v)) = v := by ext k; rw [htail_apply, consSpace_succ]
      simp only [Set.indicator_apply, W, Set.mem_setOf_eq, h0, ht, Set.mem_Ioo]
      by_cases h1 : 0 < r ∧ r < 1 <;> by_cases h2 : ‖v‖ < 3 <;> simp [h1, h2]
    rw [hsplit_ind]
    have hm1 : Measurable (fun r : ℝ => (Set.Ioo (0 : ℝ) 1).indicator (fun r => ENNReal.ofReal (r ^ m)) r) :=
      (ENNReal.continuous_ofReal.measurable.comp (continuous_id.pow m).measurable).indicator measurableSet_Ioo
    have hcap_cont : Continuous (capOmegaU D U) := by
      unfold capOmegaU
      have hcons_cont : Continuous (consSpace m) := by
        refine (EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm.continuous.comp ?_
        refine continuous_pi fun i => ?_
        refine Fin.cases continuous_fst (fun j => (PiLp.continuous_apply 2 _ j).comp continuous_snd) i
      have hpair : Continuous (fun v : Space m => (Real.sqrt (1 - ‖v‖ ^ 2 / D ^ 2), (1 / D) • v)) :=
        Continuous.prodMk
          (Real.continuous_sqrt.comp (continuous_const.sub ((continuous_norm.pow 2).div_const (D ^ 2))))
          (continuous_const_smul (1 / D))
      exact U.continuous.comp (hcons_cont.comp hpair)
    have hjac_meas : Measurable (fun v : Space m => ENNReal.ofReal (1 / Real.sqrt (1 - ‖v‖ ^ 2 / D ^ 2))) :=
      ENNReal.continuous_ofReal.measurable.comp
        (measurable_const.div (Real.continuous_sqrt.measurable.comp
          (continuous_const.sub ((continuous_norm.pow 2).div_const _)).measurable))
    have hm2 : Measurable (fun v : Space m => ({v : Space m | ‖v‖ < 3}).indicator
        (fun v => ENNReal.ofReal (1 / D ^ m) *
          (f (capOmegaU D U v) * ENNReal.ofReal (1 / Real.sqrt (1 - ‖v‖ ^ 2 / D ^ 2)))) v) :=
      (measurable_const.mul ((hf_meas.comp hcap_cont.measurable).mul hjac_meas)).indicator hB_meas
    rw [lintegral_prod_mul hm1.aemeasurable hm2.aemeasurable, lintegral_indicator measurableSet_Ioo,
      lintegral_indicator hB_meas,
      lintegral_const_mul (ENNReal.ofReal (1 / D ^ m))
        (f := fun v : Space m => f (capOmegaU D U v) * ENNReal.ofReal (1 / Real.sqrt (1 - ‖v‖ ^ 2 / D ^ 2)))
        ((hf_meas.comp hcap_cont.measurable).mul hjac_meas)]
    have hr_int : (∫⁻ r in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (r ^ m)) = ENNReal.ofReal (1 / ((m + 1 : ℕ) : ℝ)) := by
      rw [← ofReal_integral_eq_lintegral_ofReal
        ((continuousOn_pow m).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self)
        ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun r hr => pow_nonneg hr.1.le m))]
      congr 1
      rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one, integral_pow]
      simp [Nat.cast_add, Nat.cast_one]
    rw [hr_int]
  have hcomb : ENNReal.ofReal (1 / ((m + 1 : ℕ) : ℝ)) *
        (∫⁻ u : Metric.sphere (0 : Space (m + 1)) 1, f (u : Space (m + 1))
          ∂(volume : Measure (Space (m + 1))).toSphere) =
      ENNReal.ofReal (1 / ((m + 1 : ℕ) : ℝ)) * (ENNReal.ofReal (1 / D ^ m) *
        ∫⁻ v in {v : Space m | ‖v‖ < 3},
          f (capOmegaU D U v) * ENNReal.ofReal (1 / Real.sqrt (1 - ‖v‖ ^ 2 / D ^ 2))) := by
    rw [← hF_ball, hFU, hsupp_img, hchg, hW_rhs]
  have hne0 : ENNReal.ofReal (1 / ((m + 1 : ℕ) : ℝ)) ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity
  have hnetop : ENNReal.ofReal (1 / ((m + 1 : ℕ) : ℝ)) ≠ ⊤ := ENNReal.ofReal_ne_top
  exact (ENNReal.mul_right_inj hne0 hnetop).mp hcomb

end

end CapCoordHD
end

section
open Finset MeasureTheory Set Classical Filter ZeroLossLocalSmoothing
open scoped BigOperators ContDiff RealInnerProductSpace

namespace OscHD

noncomputable section

/-! ### Part 1: Kappa phase convexity (from `kappa_convex_hd.lean`) -/

private def kappaD {m : ℕ} (D : ℝ) (v : Space m) : ℝ :=
  D ^ 2 * (1 - Real.sqrt (1 - ‖v‖ ^ 2 / D ^ 2))

private def gradKappaD {m : ℕ} (D : ℝ) (v : Space m) : Space m :=
  (Real.sqrt (1 - ‖v‖ ^ 2 / D ^ 2))⁻¹ • v

private def critKappaD {m : ℕ} (D : ℝ) (w : Space m) : Space m :=
  (Real.sqrt (1 + ‖w‖ ^ 2 / D ^ 2))⁻¹ • w

private lemma gradKappaD_critKappaD {m : ℕ} {D : ℝ} (hD : 0 < D) (w : Space m) :
    gradKappaD D (critKappaD D w) = w := by
  dsimp only [gradKappaD, critKappaD]
  set A : ℝ := 1 + ‖w‖ ^ 2 / D ^ 2
  have hA_pos : 0 < A := by dsimp only [A]; positivity
  have hnorm_sq : ‖(Real.sqrt A)⁻¹ • w‖ ^ 2 = ‖w‖ ^ 2 / A := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr hA_pos)),
      mul_pow, inv_pow, Real.sq_sqrt hA_pos.le, inv_mul_eq_div]
  have hrad : 1 - ‖(Real.sqrt A)⁻¹ • w‖ ^ 2 / D ^ 2 = A⁻¹ := by
    rw [hnorm_sq, div_div]
    dsimp only [A]
    have hne1 : D ^ 2 ≠ 0 := pow_ne_zero 2 hD.ne'
    have hne2 : 1 + ‖w‖ ^ 2 / D ^ 2 ≠ 0 := hA_pos.ne'
    field_simp [hne1, hne2]; ring
  rw [hrad, Real.sqrt_inv, inv_inv, smul_smul, mul_inv_cancel₀ (Real.sqrt_pos.mpr hA_pos).ne', one_smul]

private lemma inner_gradKappaD_sub_ge {m : ℕ} {D : ℝ} (hD : 0 < D) {u w : Space m}
    (hu : ‖u‖ < D) (hw : ‖w‖ < D) :
    ‖u - w‖ ^ 2 ≤ inner ℝ (gradKappaD D u - gradKappaD D w) (u - w) := by
  set a : ℝ := Real.sqrt (1 - ‖u‖ ^ 2 / D ^ 2)
  set b : ℝ := Real.sqrt (1 - ‖w‖ ^ 2 / D ^ 2)
  have hu2 : ‖u‖ ^ 2 / D ^ 2 < 1 := (div_lt_one (pow_pos hD 2)).mpr (pow_lt_pow_left₀ hu (norm_nonneg _) (by norm_num))
  have hw2 : ‖w‖ ^ 2 / D ^ 2 < 1 := (div_lt_one (pow_pos hD 2)).mpr (pow_lt_pow_left₀ hw (norm_nonneg _) (by norm_num))
  have ha_pos : 0 < a := Real.sqrt_pos.mpr (by linarith)
  have hb_pos : 0 < b := Real.sqrt_pos.mpr (by linarith)
  have ha_le1 : a ≤ 1 := (Real.sqrt_le_one).mpr (by linarith [div_nonneg (sq_nonneg ‖u‖) (sq_nonneg D)])
  have hb_le1 : b ≤ 1 := (Real.sqrt_le_one).mpr (by linarith [div_nonneg (sq_nonneg ‖w‖) (sq_nonneg D)])
  have hident : inner ℝ (gradKappaD D u - gradKappaD D w) (u - w) =
      (1 / (2 * a) + 1 / (2 * b)) * ‖u - w‖ ^ 2 +
      (1 / (2 * a) - 1 / (2 * b)) * (‖u‖ ^ 2 - ‖w‖ ^ 2) := by
    dsimp only [gradKappaD]
    rw [inner_sub_left, inner_sub_right, inner_sub_right,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, norm_sub_sq_real, real_inner_comm w u]
    dsimp only [a, b]
    have ha' : Real.sqrt (1 - ‖u‖ ^ 2 / D ^ 2) ≠ 0 := ha_pos.ne'
    have hb' : Real.sqrt (1 - ‖w‖ ^ 2 / D ^ 2) ≠ 0 := hb_pos.ne'
    rw [one_div, one_div]; field_simp [ha', hb']; ring
  rw [hident]
  have h1 : 1 ≤ 1 / (2 * a) + 1 / (2 * b) := by
    have h1a : 1 / 2 ≤ 1 / (2 * a) := by rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
    have h1b : 1 / 2 ≤ 1 / (2 * b) := by rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
    linarith
  have h2 : 0 ≤ (1 / (2 * a) - 1 / (2 * b)) * (‖u‖ ^ 2 - ‖w‖ ^ 2) := by
    rcases le_total ‖w‖ ‖u‖ with hle | hle
    · have hsq : ‖w‖ ^ 2 ≤ ‖u‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
      have hab : a ≤ b := Real.sqrt_le_sqrt (by
        have : ‖w‖ ^ 2 / D ^ 2 ≤ ‖u‖ ^ 2 / D ^ 2 := div_le_div_of_nonneg_right hsq (sq_nonneg D)
        linarith)
      have hinv : 1 / (2 * b) ≤ 1 / (2 * a) := by rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
      exact mul_nonneg (by linarith) (by linarith)
    · have hsq : ‖u‖ ^ 2 ≤ ‖w‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
      have hba : b ≤ a := Real.sqrt_le_sqrt (by
        have : ‖u‖ ^ 2 / D ^ 2 ≤ ‖w‖ ^ 2 / D ^ 2 := div_le_div_of_nonneg_right hsq (sq_nonneg D)
        linarith)
      have hinv : 1 / (2 * a) ≤ 1 / (2 * b) := by rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
  nlinarith [sq_nonneg ‖u - w‖]

private lemma norm_sub_le_norm_gradKappaD_sub {m : ℕ} {D : ℝ} (hD : 0 < D) {u w : Space m}
    (hu : ‖u‖ < D) (hw : ‖w‖ < D) :
    ‖u - w‖ ≤ ‖gradKappaD D u - gradKappaD D w‖ := by
  by_cases heq : u = w
  · subst heq; simp
  · have hpos : 0 < ‖u - w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr heq)
    have h1 := inner_gradKappaD_sub_ge hD hu hw
    have h2 : inner ℝ (gradKappaD D u - gradKappaD D w) (u - w) ≤
        ‖gradKappaD D u - gradKappaD D w‖ * ‖u - w‖ := real_inner_le_norm _ _
    have h3 : ‖u - w‖ * ‖u - w‖ ≤ ‖gradKappaD D u - gradKappaD D w‖ * ‖u - w‖ := by
      rw [← sq]; exact h1.trans h2
    exact le_of_mul_le_mul_right h3 hpos

private lemma norm_phase_grad_ge {m : ℕ} {D a' : ℝ} (hD : 0 < D) (ha' : a' ≠ 0)
    (z' v : Space m) (hv : ‖v‖ < D) :
    |a'| * ‖v - critKappaD D (a'⁻¹ • z')‖ ≤ ‖z' - a' • gradKappaD D v‖ := by
  let v₀ : Space m := critKappaD D (a'⁻¹ • z')
  have hv₀ : ‖v₀‖ < D := by
    dsimp only [v₀, critKappaD]
    set w := a'⁻¹ • z'
    have hA : 0 < 1 + ‖w‖ ^ 2 / D ^ 2 := by positivity
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr hA)),
      inv_mul_eq_div, div_lt_iff₀ (Real.sqrt_pos.mpr hA)]
    have hsq : ‖w‖ ^ 2 < (D * Real.sqrt (1 + ‖w‖ ^ 2 / D ^ 2)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hA.le]
      have : D ^ 2 * (1 + ‖w‖ ^ 2 / D ^ 2) = D ^ 2 + ‖w‖ ^ 2 := by field_simp [pow_ne_zero 2 hD.ne']
      rw [this]; linarith [pow_pos hD 2]
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq
  have hcrit : a' • gradKappaD D v₀ = z' := by
    dsimp only [v₀]; rw [gradKappaD_critKappaD hD, smul_smul, mul_inv_cancel₀ ha', one_smul]
  have heq : z' - a' • gradKappaD D v = -(a' • (gradKappaD D v - gradKappaD D v₀)) := by
    rw [← hcrit, smul_sub, neg_sub]
  rw [heq, norm_neg, norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (norm_sub_le_norm_gradKappaD_sub hD hv hv₀) (abs_nonneg a')

/-! ### Part 2: Smooth globally-defined `kappaSmooth` agreeing with `kappaD` on `‖v‖ ≤ 4` -/

private def kappaSmooth {m : ℕ} (D : ℝ) (v : Space m) : ℝ :=
  let η : ContDiffBump (0 : Space m) := ⟨4, 5, by norm_num, by norm_num⟩
  D ^ 2 * (1 - Real.sqrt (1 - (η v * ‖v‖ ^ 2) / D ^ 2))

private lemma kappaSmooth_eq_kappaD {m : ℕ} (D : ℝ) {v : Space m} (hv : ‖v‖ ≤ 4) :
    kappaSmooth D v = kappaD D v := by
  dsimp only [kappaSmooth, kappaD]
  have h1 : (⟨4, 5, by norm_num, by norm_num⟩ : ContDiffBump (0 : Space m)) v = 1 :=
    ContDiffBump.one_of_mem_closedBall _ (by rw [Metric.mem_closedBall, dist_zero_right]; exact hv)
  rw [h1, one_mul]

private lemma kappaSmooth_contDiff {m : ℕ} {D : ℝ} (hD : 10 ≤ D) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (kappaSmooth (m := m) D) := by
  let η : ContDiffBump (0 : Space m) := ⟨4, 5, by norm_num, by norm_num⟩
  have hrad_cd : ContDiff ℝ (∞ : WithTop ℕ∞) (fun v : Space m => 1 - (η v * ‖v‖ ^ 2) / D ^ 2) := by
    have hnsq : ContDiff ℝ (∞ : WithTop ℕ∞) (fun v : Space m => ‖v‖ ^ 2) := by
      have : (fun v : Space m => ‖v‖ ^ 2) = fun v => inner ℝ v v := funext fun v => (real_inner_self_eq_norm_sq v).symm
      rw [this]; exact contDiff_id.inner ℝ contDiff_id
    exact contDiff_const.sub ((η.contDiff.mul hnsq).div_const (D ^ 2))
  have hrad_ne : ∀ v : Space m, 1 - (η v * ‖v‖ ^ 2) / D ^ 2 ≠ 0 := by
    intro v
    have hle25 : η v * ‖v‖ ^ 2 ≤ 25 := by
      by_cases hv : ‖v‖ < 5
      · have h1 : η v ≤ 1 := η.le_one
        have h2 : ‖v‖ ^ 2 ≤ 25 := by nlinarith [norm_nonneg v]
        nlinarith [η.nonneg (x := v), sq_nonneg ‖v‖]
      · push Not at hv
        have h0 : η v = 0 := by
          by_contra hne
          have hm : v ∈ Function.support (η : Space m → ℝ) := hne
          rw [η.support_eq, Metric.mem_ball, dist_zero_right] at hm; linarith
        rw [h0, zero_mul]; norm_num
    have hD2 : (100 : ℝ) ≤ D ^ 2 := by nlinarith
    have hdiv : (η v * ‖v‖ ^ 2) / D ^ 2 ≤ 25 / 100 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    linarith
  exact contDiff_const.mul (contDiff_const.sub (hrad_cd.sqrt hrad_ne))

private lemma hasFDerivAt_kappaSmooth {m : ℕ} {D : ℝ} (hD : 10 ≤ D) {v : Space m} (hv : ‖v‖ < 4) :
    HasFDerivAt (kappaSmooth D) (innerSL ℝ (gradKappaD D v)) v := by
  have heq : kappaSmooth D =ᶠ[nhds v] kappaD D := by
    filter_upwards [IsOpen.mem_nhds (isOpen_lt continuous_norm continuous_const) hv] with w hw
    exact kappaSmooth_eq_kappaD D hw.le
  refine HasFDerivAt.congr_of_eventuallyEq ?_ heq
  have hDpos : 0 < D := by linarith
  have hs_pos : 0 < 1 - ‖v‖ ^ 2 / D ^ 2 := by
    have : ‖v‖ ^ 2 < 16 := by nlinarith [norm_nonneg v]
    have : ‖v‖ ^ 2 / D ^ 2 < 1 := (div_lt_one (pow_pos hDpos 2)).mpr (by nlinarith)
    linarith
  have hsq_pos : 0 < Real.sqrt (1 - ‖v‖ ^ 2 / D ^ 2) := Real.sqrt_pos.mpr hs_pos
  have hnsq : HasFDerivAt (fun w : Space m => ‖w‖ ^ 2) ((2 : ℝ) • innerSL ℝ v) v := by
    have h1 := (hasFDerivAt_id v).inner ℝ (hasFDerivAt_id v)
    have hfn : (fun w : Space m => inner ℝ (id w) (id w)) = fun w => ‖w‖ ^ 2 :=
      funext fun w => real_inner_self_eq_norm_sq w
    rw [hfn] at h1
    exact h1.congr_fderiv (by ext h; simp [two_mul, real_inner_comm])
  have hrad : HasFDerivAt (fun w : Space m => 1 - ‖w‖ ^ 2 / D ^ 2) ((-(2 / D ^ 2 : ℝ)) • innerSL ℝ v) v := by
    have hdiv : HasFDerivAt (fun w : Space m => ‖w‖ ^ 2 / D ^ 2)
        (((D ^ 2)⁻¹ : ℝ) • ((2 : ℝ) • innerSL ℝ v)) v := by
      have h1 := hnsq.mul_const (D ^ 2)⁻¹
      have hfn : (fun w : Space m => ‖w‖ ^ 2 * (D ^ 2)⁻¹) = fun w => ‖w‖ ^ 2 / D ^ 2 :=
        funext fun w => (div_eq_mul_inv _ _).symm
      rw [hfn] at h1
      exact h1.congr_fderiv (by ext h; simp [mul_comm])
    exact ((hasFDerivAt_const (1 : ℝ) v).sub hdiv).congr_fderiv (by ext h; simp; ring)
  have hsq : HasFDerivAt (fun w : Space m => Real.sqrt (1 - ‖w‖ ^ 2 / D ^ 2))
      ((-(1 / (D ^ 2 * Real.sqrt (1 - ‖v‖ ^ 2 / D ^ 2)))) • innerSL ℝ v) v := by
    exact ((Real.hasDerivAt_sqrt hs_pos.ne').comp_hasFDerivAt v hrad).congr_fderiv (by
      ext h; simp; field_simp [pow_ne_zero 2 hDpos.ne', hsq_pos.ne'])
  have hkap := ((hasFDerivAt_const (1 : ℝ) v).sub hsq).const_mul (D ^ 2)
  exact hkap.congr_fderiv (by
    ext h
    simp only [gradKappaD, innerSL_apply_apply, smul_apply, sub_apply,
      zero_apply, smul_eq_mul, real_inner_smul_left]
    field_simp [pow_ne_zero 2 hDpos.ne', hsq_pos.ne']; ring)

private lemma kappaSmooth_deriv_bound (m : ℕ) (k : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (D : ℝ), 10 ≤ D → ∀ (v : Space m), ‖v‖ ≤ 3 →
      ‖iteratedFDeriv ℝ (k + 1) (kappaSmooth D) v‖ ≤ C := by
  let η0 : ContDiffBump (0 : Space m) := ⟨1 / 2, 3 / 4, by norm_num, by norm_num⟩
  let g : Space m → ℝ := fun u => 1 - Real.sqrt (1 - η0 u * ‖u‖ ^ 2)
  have hg_cd : ContDiff ℝ (∞ : WithTop ℕ∞) g := by
    have hnsq : ContDiff ℝ (∞ : WithTop ℕ∞) (fun u : Space m => ‖u‖ ^ 2) := by
      have : (fun u : Space m => ‖u‖ ^ 2) = fun u => inner ℝ u u := funext fun u => (real_inner_self_eq_norm_sq u).symm
      rw [this]; exact contDiff_id.inner ℝ contDiff_id
    have hne : ∀ u : Space m, 1 - η0 u * ‖u‖ ^ 2 ≠ 0 := by
      intro u
      by_cases hu : ‖u‖ < 3 / 4
      · have h1 : η0 u ≤ 1 := η0.le_one
        have h2 : ‖u‖ ^ 2 ≤ 9 / 16 := by nlinarith [norm_nonneg u]
        have h3 : η0 u * ‖u‖ ^ 2 ≤ 9 / 16 := by
          have hnn : 0 ≤ η0 u := η0.nonneg
          nlinarith [sq_nonneg ‖u‖]
        linarith
      · push Not at hu
        have h0 : η0 u = 0 := by
          by_contra hne
          have hm : u ∈ Function.support (η0 : Space m → ℝ) := hne
          rw [η0.support_eq, Metric.mem_ball, dist_zero_right] at hm
          dsimp only [η0] at hm; linarith
        rw [h0, zero_mul]; norm_num
    exact contDiff_const.sub ((contDiff_const.sub (η0.contDiff.mul hnsq)).sqrt hne)
  obtain ⟨M1, hM1⟩ := (isCompact_closedBall (0 : Space m) (1 / 2)).exists_bound_of_continuousOn
    (hg_cd.continuous_iteratedFDeriv (m := k + 1) (by simp)).norm.continuousOn
  let C : ℝ := max 10 (max 0 M1)
  refine ⟨C, by dsimp only [C]; linarith [le_max_left (10 : ℝ) (max 0 M1)], ?_⟩
  intro D hD v hv
  have hDpos : 0 < D := by linarith
  cases k with
  | zero =>
    rw [norm_iteratedFDeriv_one, (hasFDerivAt_kappaSmooth hD (show ‖v‖ < 4 by linarith)).fderiv]
    have hnorm : ‖innerSL ℝ (gradKappaD D v)‖ = ‖gradKappaD D v‖ := by
      simp [LinearIsometry.norm_map]
    rw [hnorm]
    dsimp only [gradKappaD]
    rw [norm_smul, Real.norm_eq_abs]
    have hrad : 1 / 2 ≤ Real.sqrt (1 - ‖v‖ ^ 2 / D ^ 2) := by
      have h1 : ‖v‖ ^ 2 / D ^ 2 ≤ 9 / 100 := by
        rw [div_le_div_iff₀ (pow_pos hDpos 2) (by norm_num)]
        have : ‖v‖ ^ 2 ≤ 9 := by nlinarith [norm_nonneg v]
        have : (100 : ℝ) ≤ D ^ 2 := by nlinarith
        nlinarith
      have h2 : (1 / 2 : ℝ) ^ 2 ≤ 1 - ‖v‖ ^ 2 / D ^ 2 := by linarith
      exact (Real.le_sqrt (by norm_num) (by linarith)).mpr h2
    have hinv : |(Real.sqrt (1 - ‖v‖ ^ 2 / D ^ 2))⁻¹| ≤ 2 := by
      rw [abs_of_pos (inv_pos.mpr (by linarith)), inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    have h6 : |(Real.sqrt (1 - ‖v‖ ^ 2 / D ^ 2))⁻¹| * ‖v‖ ≤ 6 := by
      have := mul_le_mul hinv hv (norm_nonneg v) (by norm_num); linarith
    exact h6.trans (by dsimp only [C]; linarith [le_max_left (10 : ℝ) (max 0 M1)])
  | succ k' =>
    have heq : kappaSmooth D =ᶠ[nhds v] (fun w : Space m => D ^ 2 * g (D⁻¹ • w)) := by
      filter_upwards [IsOpen.mem_nhds (isOpen_lt continuous_norm continuous_const) (show ‖v‖ < 4 by linarith)] with w hw
      rw [kappaSmooth_eq_kappaD D hw.le]
      dsimp only [kappaD, g]
      have hwd : ‖D⁻¹ • w‖ ≤ 1 / 2 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hDpos), inv_mul_eq_div, div_le_iff₀ hDpos]
        have hw4 : ‖w‖ < 4 := hw; linarith
      have hη1 : η0 (D⁻¹ • w) = 1 := η0.one_of_mem_closedBall (by rw [Metric.mem_closedBall, dist_zero_right]; exact hwd)
      rw [hη1, one_mul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hDpos), mul_pow, inv_pow, inv_mul_eq_div]
    rw [(heq.iteratedFDeriv ℝ (k' + 2)).eq_of_nhds]
    have hscale : ‖iteratedFDeriv ℝ (k' + 2) (fun w : Space m => D ^ 2 * g (D⁻¹ • w)) v‖ ≤
        D ^ 2 * (D⁻¹) ^ (k' + 2) * ‖iteratedFDeriv ℝ (k' + 2) g (D⁻¹ • v)‖ := by
      have hg_comp : ContDiff ℝ (∞ : WithTop ℕ∞) (fun w : Space m => g (D⁻¹ • w)) :=
        hg_cd.comp ((contDiff_const (c := D⁻¹)).smul contDiff_id)
      have hcomp_cd : ContDiffAt ℝ ((k' + 2 : ℕ) : WithTop ℕ∞) (fun w : Space m => g (D⁻¹ • w)) v :=
        hg_comp.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)
      have h1 : iteratedFDeriv ℝ (k' + 2) (fun w : Space m => D ^ 2 • g (D⁻¹ • w)) v =
          D ^ 2 • iteratedFDeriv ℝ (k' + 2) (fun w : Space m => g (D⁻¹ • w)) v :=
        iteratedFDeriv_const_smul_apply' hcomp_cd
      change ‖iteratedFDeriv ℝ (k' + 2) (fun w : Space m => D ^ 2 • g (D⁻¹ • w)) v‖ ≤ _
      rw [h1, norm_smul, Real.norm_eq_abs, abs_of_pos (pow_pos hDpos 2)]
      let L : Space m →L[ℝ] Space m := D⁻¹ • ContinuousLinearMap.id ℝ (Space m)
      have hcomp : iteratedFDeriv ℝ (k' + 2) (fun w : Space m => g (L w)) v =
          (iteratedFDeriv ℝ (k' + 2) g (L v)).compContinuousLinearMap (fun _ => L) :=
        L.iteratedFDeriv_comp_right hg_cd v (WithTop.coe_le_coe.mpr le_top)
      change D ^ 2 * ‖iteratedFDeriv ℝ (k' + 2) (fun w : Space m => g (L w)) v‖ ≤ _
      rw [hcomp]
      have hL_norm : ‖L‖ ≤ D⁻¹ := by
        refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hDpos.le) fun x => ?_
        change ‖D⁻¹ • x‖ ≤ D⁻¹ * ‖x‖
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hDpos)]
      have hbd := ContinuousMultilinearMap.norm_compContinuousLinearMap_le
        (iteratedFDeriv ℝ (k' + 2) g (L v)) (fun _ : Fin (k' + 2) => L)
      have hprod : ∏ _i : Fin (k' + 2), ‖L‖ ≤ (D⁻¹) ^ (k' + 2) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        exact pow_le_pow_left₀ (norm_nonneg _) hL_norm _
      calc D ^ 2 * ‖(iteratedFDeriv ℝ (k' + 2) g (L v)).compContinuousLinearMap (fun _ => L)‖ ≤
            D ^ 2 * (‖iteratedFDeriv ℝ (k' + 2) g (L v)‖ * ∏ _i : Fin (k' + 2), ‖L‖) :=
          mul_le_mul_of_nonneg_left hbd (by positivity)
        _ ≤ D ^ 2 * (‖iteratedFDeriv ℝ (k' + 2) g (L v)‖ * (D⁻¹) ^ (k' + 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hprod (norm_nonneg _)) (by positivity)
        _ = D ^ 2 * (D⁻¹) ^ (k' + 2) * ‖iteratedFDeriv ℝ (k' + 2) g (D⁻¹ • v)‖ := by
          dsimp only [L]; simp; ring
    have hDfac : D ^ 2 * (D⁻¹) ^ (k' + 2) ≤ 1 := by
      rw [pow_add, mul_comm ((D⁻¹) ^ k'), ← mul_assoc, inv_pow,
        mul_inv_cancel₀ (pow_ne_zero 2 hDpos.ne'), one_mul, inv_pow]
      exact inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
    have hv_in : D⁻¹ • v ∈ Metric.closedBall (0 : Space m) (1 / 2) := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hDpos), inv_mul_eq_div, div_le_iff₀ hDpos]
      linarith
    have hg_bd : ‖iteratedFDeriv ℝ (k' + 2) g (D⁻¹ • v)‖ ≤ C := by
      have := hM1 (D⁻¹ • v) hv_in
      rw [Real.norm_of_nonneg (norm_nonneg _)] at this
      exact (this.trans (le_max_right 0 M1)).trans (le_max_right 10 _)
    exact hscale.trans ((mul_le_of_le_one_left (norm_nonneg _) hDfac).trans hg_bd)

/-! ### Part 3: 1D and `Space m` Integration by Parts -/

private lemma norm_ePhase_o (x : ℝ) : ‖ePhase x‖ = 1 := by
  unfold ePhase
  have harg : 2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]

private lemma continuous_ePhase_o : Continuous ePhase := by
  unfold ePhase
  exact Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)

private lemma hasDerivAt_ePhase_comp {φ : ℝ → ℝ} {φ' t : ℝ} (hφ : HasDerivAt φ φ' t) :
    HasDerivAt (fun s => ePhase (φ s)) (ePhase (φ t) * (2 * (Real.pi : ℂ) * Complex.I * (φ' : ℂ))) t := by
  unfold ePhase
  have hc : HasDerivAt (fun s => (2 * (Real.pi : ℂ) * Complex.I) * (φ s : ℂ))
      ((2 * (Real.pi : ℂ) * Complex.I) * (φ' : ℂ)) t :=
    (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hφ).const_mul (2 * (Real.pi : ℂ) * Complex.I)
  exact hc.cexp

private lemma integral_mul_deriv_ePhase_1d {h : ℝ → ℂ} {φ : ℝ → ℝ}
    (hh_cd : ContDiff ℝ 1 h) (hh_cs : HasCompactSupport h)
    (hφ_cd : ContDiff ℝ 1 φ) :
    ∫ t : ℝ, h t * ((2 * (Real.pi : ℂ) * Complex.I) * ((deriv φ t : ℝ) : ℂ)) * ePhase (φ t) =
      -(∫ t : ℝ, deriv h t * ePhase (φ t)) := by
  obtain ⟨R, hR⟩ := hh_cs.isCompact.isBounded.subset_closedBall (0 : ℝ)
  let R1 : ℝ := max 1 (R + 1)
  have hR1_pos : 0 < R1 := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hh_out : ∀ t : ℝ, R1 ≤ |t| → h t = 0 := by
    intro t ht
    by_contra hne
    have hmem : t ∈ tsupport h := subset_tsupport h hne
    have hle := hR hmem
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hle
    have : R + 1 ≤ R1 := le_max_right _ _
    linarith
  have hdh_out : ∀ t : ℝ, R1 < |t| → deriv h t = 0 := by
    intro t ht
    have h0 : h =ᶠ[nhds t] 0 := by
      filter_upwards [IsOpen.mem_nhds (isOpen_lt continuous_const continuous_abs) ht] with s hs
      exact hh_out s hs.le
    rw [h0.deriv_eq]; simp
  let H : ℝ → ℂ := fun t => h t * ePhase (φ t)
  have hH_deriv : ∀ t : ℝ, HasDerivAt H
      (deriv h t * ePhase (φ t) + h t * ((2 * (Real.pi : ℂ) * Complex.I) * ((deriv φ t : ℝ) : ℂ)) * ePhase (φ t)) t := by
    intro t
    have h1 : HasDerivAt h (deriv h t) t := (hh_cd.differentiable (by simp) t).hasDerivAt
    have h2 := hasDerivAt_ePhase_comp (hφ_cd.differentiable (by simp) t).hasDerivAt
    convert h1.mul h2 using 1; ring
  have hcont1 : Continuous (fun t => deriv h t * ePhase (φ t)) :=
    (hh_cd.continuous_deriv (by simp)).mul (continuous_ePhase_o.comp hφ_cd.continuous)
  have hcont2 : Continuous (fun t => h t * ((2 * (Real.pi : ℂ) * Complex.I) * ((deriv φ t : ℝ) : ℂ)) * ePhase (φ t)) :=
    (hh_cd.continuous.mul (continuous_const.mul (Complex.continuous_ofReal.comp (hφ_cd.continuous_deriv (by simp))))).mul
      (continuous_ePhase_o.comp hφ_cd.continuous)
  have hint_ftc : ∫ t in (-R1)..R1,
      (deriv h t * ePhase (φ t) + h t * ((2 * (Real.pi : ℂ) * Complex.I) * ((deriv φ t : ℝ) : ℂ)) * ePhase (φ t)) =
      H R1 - H (-R1) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hH_deriv t)
      ((hcont1.add hcont2).intervalIntegrable _ _)
  have hHR : H R1 - H (-R1) = 0 := by
    have h1 : h R1 = 0 := hh_out R1 (by rw [abs_of_pos hR1_pos])
    have h2 : h (-R1) = 0 := hh_out (-R1) (by rw [abs_neg, abs_of_pos hR1_pos])
    simp [H, h1, h2]
  rw [hHR, intervalIntegral.integral_add (hcont1.intervalIntegrable _ _) (hcont2.intervalIntegrable _ _)] at hint_ftc
  have hsupp_eq : ∀ f : ℝ → ℂ, (∀ t : ℝ, R1 < |t| → f t = 0) →
      (∫ t : ℝ, f t) = ∫ t in (-R1)..R1, f t := by
    intro f hout
    rw [intervalIntegral.integral_of_le (by linarith), ← MeasureTheory.integral_Icc_eq_integral_Ioc]
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => ?_).symm
    apply hout t
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at ht
    rcases ht with hlt | hgt
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith
  have heq1 : (∫ t : ℝ, deriv h t * ePhase (φ t)) = ∫ t in (-R1)..R1, deriv h t * ePhase (φ t) :=
    hsupp_eq _ fun t ht => by rw [hdh_out t ht, zero_mul]
  have heq2 : (∫ t : ℝ, h t * ((2 * (Real.pi : ℂ) * Complex.I) * ((deriv φ t : ℝ) : ℂ)) * ePhase (φ t)) =
      ∫ t in (-R1)..R1, h t * ((2 * (Real.pi : ℂ) * Complex.I) * ((deriv φ t : ℝ) : ℂ)) * ePhase (φ t) :=
    hsupp_eq _ fun t ht => by rw [hh_out t ht.le, zero_mul, zero_mul]
  rw [heq1, heq2]
  exact eq_neg_of_add_eq_zero_right hint_ftc

/-- `N`-fold 1D integration by parts for linear phase `ρ ↦ ρ * c` (`c ≠ 0`). -/
private lemma integral_mul_ePhase_linear_1d (N : ℕ) {h : ℝ → ℂ} (hh_cd : ContDiff ℝ (∞ : WithTop ℕ∞) h)
    (hh_cs : HasCompactSupport h) {c : ℝ} (hc : c ≠ 0) :
    ∫ ρ : ℝ, h ρ * ePhase (ρ * c) =
      (-(2 * (Real.pi : ℂ) * Complex.I * (c : ℂ))⁻¹) ^ N *
        ∫ ρ : ℝ, iteratedDeriv N h ρ * ePhase (ρ * c) := by
  induction N generalizing h with
  | zero => simp [iteratedDeriv_zero]
  | succ N ih =>
    have hcd1 : ContDiff ℝ 1 h := hh_cd.of_le (by simp)
    have hφ1 : ContDiff ℝ 1 (fun ρ : ℝ => ρ * c) := (contDiff_id.mul contDiff_const)
    have hderiv_φ : ∀ ρ : ℝ, deriv (fun s : ℝ => s * c) ρ = c := fun ρ => by
      have h1 := (hasDerivAt_id ρ).mul_const c; simpa using h1.deriv
    have hstep := integral_mul_deriv_ePhase_1d hcd1 hh_cs hφ1
    simp_rw [hderiv_φ] at hstep
    have hne : (2 * (Real.pi : ℂ) * Complex.I * (c : ℂ)) ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) ?_) Complex.I_ne_zero) ?_
      · exact_mod_cast Real.pi_ne_zero
      · exact_mod_cast hc
    have hpull : (∫ ρ : ℝ, h ρ * (2 * (Real.pi : ℂ) * Complex.I * (c : ℂ)) * ePhase (ρ * c)) =
        (2 * (Real.pi : ℂ) * Complex.I * (c : ℂ)) * ∫ ρ : ℝ, h ρ * ePhase (ρ * c) := by
      rw [← integral_const_mul]; refine integral_congr_ae (Eventually.of_forall fun ρ => by ring)
    rw [hpull] at hstep
    have h1 : (∫ ρ : ℝ, h ρ * ePhase (ρ * c)) =
        (-(2 * (Real.pi : ℂ) * Complex.I * (c : ℂ))⁻¹) * ∫ ρ : ℝ, deriv h ρ * ePhase (ρ * c) := by
      have := congrArg (fun z => (2 * (Real.pi : ℂ) * Complex.I * (c : ℂ))⁻¹ * z) hstep
      rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul] at this
      rw [this]; ring
    have hdh_cd : ContDiff ℝ (∞ : WithTop ℕ∞) (deriv h) := (contDiff_infty_iff_deriv.mp hh_cd).2
    have hdh_cs : HasCompactSupport (deriv h) := hh_cs.deriv
    rw [h1, ih hdh_cd hdh_cs, ← mul_assoc, ← pow_succ']
    congr 1; refine integral_congr_ae (Eventually.of_forall fun ρ => ?_)
    rw [iteratedDeriv_succ']

/-- Partial derivative along coordinate `j : Fin m` on `Space m`. -/
private def pderiv {m : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (j : Fin m) (f : Space m → F) (v : Space m) : F :=
  fderiv ℝ f v (EuclideanSpace.single j (1 : ℝ))

private lemma pderiv_contDiff {m : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (j : Fin m) {f : Space m → F} (hf : ContDiff ℝ (∞ : WithTop ℕ∞) f) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (pderiv j f) := by
  have h1 : ContDiff ℝ (∞ : WithTop ℕ∞) (fderiv ℝ f) := hf.fderiv_right (m := ∞) (by simp)
  exact (ContinuousLinearMap.apply ℝ F (EuclideanSpace.single j (1 : ℝ))).contDiff.comp h1

private lemma norm_iteratedFDeriv_pderiv_le {m : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (j : Fin m) {f : Space m → F} (hf : ContDiff ℝ (∞ : WithTop ℕ∞) f) (k : ℕ) (v : Space m) :
    ‖iteratedFDeriv ℝ k (pderiv j f) v‖ ≤ ‖iteratedFDeriv ℝ (k + 1) f v‖ := by
  have heq : pderiv j f = fun x =>
      ((ContinuousLinearMap.apply ℝ F (EuclideanSpace.single j (1 : ℝ))) ∘ (fderiv ℝ f)) x := rfl
  let ev : (Space m →L[ℝ] F) →L[ℝ] F := ContinuousLinearMap.apply ℝ F (EuclideanSpace.single j (1 : ℝ))
  have hfd_cd : ContDiff ℝ (∞ : WithTop ℕ∞) (fderiv ℝ f) := hf.fderiv_right (m := ∞) (by simp)
  have hcomp : iteratedFDeriv ℝ k (fun x => ev (fderiv ℝ f x)) v =
      ev.compContinuousMultilinearMap (iteratedFDeriv ℝ k (fderiv ℝ f) v) := by
    simpa only [Function.comp_def] using
      ev.iteratedFDeriv_comp_left (i := k) hfd_cd.contDiffAt (WithTop.coe_le_coe.mpr le_top)
  change ‖iteratedFDeriv ℝ k (fun x => ev (fderiv ℝ f x)) v‖ ≤ _
  rw [hcomp]
  have hev_le : ‖ev‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun L => ?_
    change ‖L (EuclideanSpace.single j (1 : ℝ))‖ ≤ 1 * ‖L‖
    have hs1 : ‖EuclideanSpace.single j (1 : ℝ)‖ = 1 := by simp
    calc ‖L (EuclideanSpace.single j (1 : ℝ))‖ ≤ ‖L‖ * ‖EuclideanSpace.single j (1 : ℝ)‖ := L.le_opNorm _
      _ = 1 * ‖L‖ := by rw [hs1]; ring
  have hnorm_fd : ‖iteratedFDeriv ℝ k (fderiv ℝ f) v‖ = ‖iteratedFDeriv ℝ (k + 1) f v‖ := by
    rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply, LinearIsometryEquiv.norm_map]
  calc ‖ev.compContinuousMultilinearMap (iteratedFDeriv ℝ k (fderiv ℝ f) v)‖ ≤
        ‖ev‖ * ‖iteratedFDeriv ℝ k (fderiv ℝ f) v‖ := ev.norm_compContinuousMultilinearMap_le _
    _ ≤ 1 * ‖iteratedFDeriv ℝ (k + 1) f v‖ := by rw [hnorm_fd]; exact mul_le_mul_of_nonneg_right hev_le (norm_nonneg _)
    _ = ‖iteratedFDeriv ℝ (k + 1) f v‖ := one_mul _

/-- Coordinate-wise 1D IBP on `Space m`:
`∫ v, h v * (2πi * pderiv j φ v) * ePhase (φ v) = - ∫ v, pderiv j h v * ePhase (φ v)`. -/
private lemma integral_mul_pderiv_ePhase {m : ℕ} (j : Fin m)
    {h : Space m → ℂ} {φ : Space m → ℝ}
    (hh_cd : ContDiff ℝ (∞ : WithTop ℕ∞) h) (hh_cs : HasCompactSupport h)
    (hφ_cd : ContDiff ℝ (∞ : WithTop ℕ∞) φ) :
    ∫ v : Space m, h v * ((2 * (Real.pi : ℂ) * Complex.I) * ((pderiv j φ v : ℝ) : ℂ)) * ePhase (φ v) =
      -(∫ v : Space m, pderiv j h v * ePhase (φ v)) := by
  cases m with
  | zero => exact j.elim0
  | succ m' =>
    let e1 : Space (m' + 1) ≃ᵐ (Fin (m' + 1) → ℝ) := (MeasurableEquiv.toLp 2 (Fin (m' + 1) → ℝ)).symm
    let e2 : (Fin (m' + 1) → ℝ) ≃ᵐ ℝ × (Fin m' → ℝ) :=
      MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m' + 1) => ℝ) j
    let e : Space (m' + 1) ≃ᵐ ℝ × (Fin m' → ℝ) := e1.trans e2
    have he_mp : MeasurePreserving e volume (volume.prod volume) :=
      (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (m' + 1) => ℝ) j).comp
        (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (m' + 1)))
    let ins : (Fin m' → ℝ) → ℝ → Space (m' + 1) := fun y t =>
      (WithLp.equiv 2 (Fin (m' + 1) → ℝ)).symm (j.insertNth t y)
    have he_symm : ∀ p : ℝ × (Fin m' → ℝ), e.symm p = ins p.2 p.1 := fun ⟨t, y⟩ => by
      ext i; simp [e, e1, e2, ins]
    have hins_lin : ∀ y : Fin m' → ℝ, ins y = fun s => ins y 0 + s • EuclideanSpace.single j (1 : ℝ) := by
      intro y; funext s; ext i
      by_cases hij : i = j
      · subst hij; simp [ins, Fin.insertNth_apply_same]
      · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hij
        have hne : j.succAbove k ≠ j := Fin.succAbove_ne j k
        simp [ins, Fin.insertNth_apply_succAbove, PiLp.single_apply, hne]
    have hins_deriv : ∀ (y : Fin m' → ℝ) (t : ℝ), HasDerivAt (ins y) (EuclideanSpace.single j (1 : ℝ)) t := by
      intro y t
      rw [hins_lin y]
      have h1 := (hasDerivAt_const t (ins y 0)).add ((hasDerivAt_id t).smul_const (EuclideanSpace.single j (1 : ℝ)))
      rwa [zero_add, one_smul] at h1
    have hcomp_deriv_h : ∀ (y : Fin m' → ℝ) (t : ℝ),
        deriv (fun s => h (ins y s)) t = pderiv j h (ins y t) := fun y t => by
      have h1 := (hh_cd.differentiable (by simp) (ins y t)).hasFDerivAt.comp_hasDerivAt t (hins_deriv y t)
      exact h1.deriv
    have hcomp_deriv_φ : ∀ (y : Fin m' → ℝ) (t : ℝ),
        deriv (fun s => φ (ins y s)) t = pderiv j φ (ins y t) := fun y t => by
      have h1 := (hφ_cd.differentiable (by simp) (ins y t)).hasFDerivAt.comp_hasDerivAt t (hins_deriv y t)
      exact h1.deriv
    have hins_cd : ∀ y : Fin m' → ℝ, ContDiff ℝ (∞ : WithTop ℕ∞) (ins y) := fun y => by
      rw [hins_lin y]; exact contDiff_const.add (contDiff_id.smul contDiff_const)
    have hslice : ∀ y : Fin m' → ℝ,
        (∫ t : ℝ, h (ins y t) * ((2 * (Real.pi : ℂ) * Complex.I) * ((pderiv j φ (ins y t) : ℝ) : ℂ)) *
          ePhase (φ (ins y t))) =
        -(∫ t : ℝ, pderiv j h (ins y t) * ePhase (φ (ins y t))) := by
      intro y
      have hh_y_cd : ContDiff ℝ 1 (fun t => h (ins y t)) := (hh_cd.comp (hins_cd y)).of_le (by simp)
      have hφ_y_cd : ContDiff ℝ 1 (fun t => φ (ins y t)) := (hφ_cd.comp (hins_cd y)).of_le (by simp)
      have hh_y_cs : HasCompactSupport (fun t => h (ins y t)) := by
        obtain ⟨R, hR⟩ := hh_cs.isCompact.isBounded.subset_closedBall (0 : Space (m' + 1))
        refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -R) (b := R)) ?_
        intro t ht
        have hmem : ins y t ∈ tsupport h := subset_tsupport h ht
        have hle := hR hmem
        rw [Metric.mem_closedBall, dist_zero_right] at hle
        have ht_le : |t| ≤ ‖ins y t‖ := by
          have h1 : |ins y t j| ≤ ‖ins y t‖ := PiLp.norm_apply_le (ins y t) j
          simpa [ins, Fin.insertNth_apply_same] using h1
        exact abs_le.mp (ht_le.trans hle)
      have h1d := integral_mul_deriv_ePhase_1d hh_y_cd hh_y_cs hφ_y_cd
      simp_rw [hcomp_deriv_φ y, hcomp_deriv_h y] at h1d
      exact h1d
    have hint1 : Integrable (fun v : Space (m' + 1) =>
        h v * ((2 * (Real.pi : ℂ) * Complex.I) * ((pderiv j φ v : ℝ) : ℂ)) * ePhase (φ v)) volume := by
      have hcont : Continuous (fun v : Space (m' + 1) =>
          h v * ((2 * (Real.pi : ℂ) * Complex.I) * ((pderiv j φ v : ℝ) : ℂ)) * ePhase (φ v)) :=
        (hh_cd.continuous.mul (continuous_const.mul
          (Complex.continuous_ofReal.comp (pderiv_contDiff j hφ_cd).continuous))).mul
          (continuous_ePhase_o.comp hφ_cd.continuous)
      exact hcont.integrable_of_hasCompactSupport (hh_cs.mul_right.mul_right)
    have hint2 : Integrable (fun v : Space (m' + 1) => pderiv j h v * ePhase (φ v)) volume := by
      have hcont : Continuous (fun v : Space (m' + 1) => pderiv j h v * ePhase (φ v)) :=
        (pderiv_contDiff j hh_cd).continuous.mul (continuous_ePhase_o.comp hφ_cd.continuous)
      have hcs : HasCompactSupport (pderiv j h) := by
        refine HasCompactSupport.of_support_subset_isCompact hh_cs.isCompact ?_
        intro v hv
        by_contra hnot
        have h0 : h =ᶠ[nhds v] 0 := by
          filter_upwards [IsOpen.mem_nhds (isClosed_tsupport h).isOpen_compl hnot] with w hw
          exact image_eq_zero_of_notMem_tsupport hw
        have hfd0 : fderiv ℝ h v = 0 := by rw [h0.fderiv_eq]; simp
        exact hv (by simp [pderiv, hfd0])
      exact hcont.integrable_of_hasCompactSupport hcs.mul_right
    have hlhs : (∫ v : Space (m' + 1), h v * ((2 * (Real.pi : ℂ) * Complex.I) * ((pderiv j φ v : ℝ) : ℂ)) * ePhase (φ v)) =
        ∫ y : Fin m' → ℝ, ∫ t : ℝ, h (ins y t) * ((2 * (Real.pi : ℂ) * Complex.I) * ((pderiv j φ (ins y t) : ℝ) : ℂ)) *
          ePhase (φ (ins y t)) := by
      have h1 := (he_mp.symm.integral_comp e.symm.measurableEmbedding
        (fun v : Space (m' + 1) => h v * ((2 * (Real.pi : ℂ) * Complex.I) * ((pderiv j φ v : ℝ) : ℂ)) * ePhase (φ v))).symm
      have hint_p := (he_mp.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hint1
      have hint_p' : Integrable (fun p : ℝ × (Fin m' → ℝ) =>
          h (ins p.2 p.1) * ((2 * (Real.pi : ℂ) * Complex.I) * ((pderiv j φ (ins p.2 p.1) : ℝ) : ℂ)) *
            ePhase (φ (ins p.2 p.1))) (volume.prod volume) :=
        hint_p.congr (Eventually.of_forall fun p => by simp only [Function.comp_apply, he_symm])
      rw [h1]
      calc ∫ p : ℝ × (Fin m' → ℝ), h (e.symm p) * ((2 * (Real.pi : ℂ) * Complex.I) * ((pderiv j φ (e.symm p) : ℝ) : ℂ)) * ePhase (φ (e.symm p))
          = ∫ p : ℝ × (Fin m' → ℝ), h (ins p.2 p.1) * ((2 * (Real.pi : ℂ) * Complex.I) * ((pderiv j φ (ins p.2 p.1) : ℝ) : ℂ)) * ePhase (φ (ins p.2 p.1)) :=
            integral_congr_ae (Eventually.of_forall fun p => by dsimp only; rw [he_symm p])
        _ = _ := integral_prod_symm _ hint_p'
    have hrhs : (∫ v : Space (m' + 1), pderiv j h v * ePhase (φ v)) =
        ∫ y : Fin m' → ℝ, ∫ t : ℝ, pderiv j h (ins y t) * ePhase (φ (ins y t)) := by
      have h1 := (he_mp.symm.integral_comp e.symm.measurableEmbedding
        (fun v : Space (m' + 1) => pderiv j h v * ePhase (φ v))).symm
      have hint_p := (he_mp.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hint2
      have hint_p' : Integrable (fun p : ℝ × (Fin m' → ℝ) =>
          pderiv j h (ins p.2 p.1) * ePhase (φ (ins p.2 p.1))) (volume.prod volume) :=
        hint_p.congr (Eventually.of_forall fun p => by simp only [Function.comp_apply, he_symm])
      rw [h1]
      calc ∫ p : ℝ × (Fin m' → ℝ), pderiv j h (e.symm p) * ePhase (φ (e.symm p))
          = ∫ p : ℝ × (Fin m' → ℝ), pderiv j h (ins p.2 p.1) * ePhase (φ (ins p.2 p.1)) :=
            integral_congr_ae (Eventually.of_forall fun p => by dsimp only; rw [he_symm p])
        _ = _ := integral_prod_symm _ hint_p'
    rw [hlhs, hrhs, ← integral_neg]
    exact integral_congr_ae (Eventually.of_forall hslice)

/-- Single multi-dimensional IBP step on `Space m`:
if `g : Space m → ℂ` is smooth with compact support inside an open set `U` where `gradSq φ > 0`,
and `w j v = pderiv j φ v / gradSq φ v` on `U`, then
`∫ g(v) ePhase(φ(v)) dv = -(2πi)⁻¹ ∫ (∑ j, pderiv j (g * w j) v) ePhase(φ(v)) dv`. -/
private lemma ibp_step_space {m : ℕ} {g : Space m → ℂ} {φ : Space m → ℝ}
    (hg_cd : ContDiff ℝ (∞ : WithTop ℕ∞) g) (hg_cs : HasCompactSupport g)
    (hφ_cd : ContDiff ℝ (∞ : WithTop ℕ∞) φ)
    (hgrad_pos : ∀ v ∈ tsupport g, 0 < ∑ j : Fin m, (pderiv j φ v) ^ 2) :
    let gradSq : Space m → ℝ := fun v => ∑ j : Fin m, (pderiv j φ v) ^ 2
    let w : Fin m → Space m → ℂ := fun j v => ((pderiv j φ v / gradSq v : ℝ) : ℂ)
    let Tg : Space m → ℂ := fun v =>
      -(2 * (Real.pi : ℂ) * Complex.I)⁻¹ * ∑ j : Fin m, pderiv j (fun u => g u * w j u) v
    ContDiff ℝ (∞ : WithTop ℕ∞) Tg ∧
    tsupport Tg ⊆ tsupport g ∧
    (∫ v : Space m, g v * ePhase (φ v)) = ∫ v : Space m, Tg v * ePhase (φ v) := by
  intro gradSq w Tg
  have hgs_cd : ContDiff ℝ (∞ : WithTop ℕ∞) gradSq :=
    ContDiff.sum fun j _ => (pderiv_contDiff j hφ_cd).pow 2
  have hgw_cd : ∀ j : Fin m, ContDiff ℝ (∞ : WithTop ℕ∞) (fun u => g u * w j u) := by
    intro j
    rw [contDiff_iff_contDiffAt]
    intro v
    by_cases hv : v ∈ tsupport g
    · have hne : gradSq v ≠ 0 := (hgrad_pos v hv).ne'
      have hw_at : ContDiffAt ℝ (∞ : WithTop ℕ∞) (w j) v :=
        Complex.ofRealLI.contDiff.contDiffAt.comp v
          (((pderiv_contDiff j hφ_cd).contDiffAt).div hgs_cd.contDiffAt hne)
      exact hg_cd.contDiffAt.mul hw_at
    · have h0 : (fun u => g u * w j u) =ᶠ[nhds v] 0 := by
        filter_upwards [IsOpen.mem_nhds (isClosed_tsupport g).isOpen_compl hv] with u hu
        simp [image_eq_zero_of_notMem_tsupport hu]
      exact contDiffAt_const.congr_of_eventuallyEq h0
  have hgw_tsupp : ∀ j : Fin m, tsupport (fun u => g u * w j u) ⊆ tsupport g := fun j =>
    closure_minimal (fun u hu => subset_tsupport g (left_ne_zero_of_mul hu)) (isClosed_tsupport g)
  have hgw_cs : ∀ j : Fin m, HasCompactSupport (fun u => g u * w j u) := fun j =>
    hg_cs.of_isClosed_subset (isClosed_tsupport _) (hgw_tsupp j)
  have hpderiv_tsupp : ∀ j : Fin m, tsupport (pderiv j (fun u => g u * w j u)) ⊆ tsupport g := by
    intro j
    refine closure_minimal (fun v hv => ?_) (isClosed_tsupport g)
    by_contra hnot
    have h0 : (fun u => g u * w j u) =ᶠ[nhds v] 0 := by
      filter_upwards [IsOpen.mem_nhds (isClosed_tsupport g).isOpen_compl hnot] with u hu
      simp [image_eq_zero_of_notMem_tsupport hu]
    exact hv (by simp [pderiv, h0.fderiv_eq])
  have hTg_cd : ContDiff ℝ (∞ : WithTop ℕ∞) Tg :=
    contDiff_const.mul (ContDiff.sum fun j _ => pderiv_contDiff j (hgw_cd j))
  have hTg_tsupp : tsupport Tg ⊆ tsupport g := by
    refine closure_minimal (fun v hv => ?_) (isClosed_tsupport g)
    by_contra hnot
    apply hv
    dsimp only [Tg]
    have hsum0 : ∑ j : Fin m, pderiv j (fun u => g u * w j u) v = 0 :=
      Finset.sum_eq_zero fun j _ => image_eq_zero_of_notMem_tsupport (fun h => hnot (hpderiv_tsupp j h))
    rw [hsum0, mul_zero]
  refine ⟨hTg_cd, hTg_tsupp, ?_⟩
  have h2pi_ne : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
  -- Pointwise identity: `g v = (2πi)⁻¹ * ∑ j, (g v * w j v) * (2πi * pderiv j φ v)`
  have hpt : ∀ v : Space m, g v * ePhase (φ v) =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        ∑ j : Fin m, (g v * w j v) * ((2 * (Real.pi : ℂ) * Complex.I) * ((pderiv j φ v : ℝ) : ℂ)) * ePhase (φ v) := by
    intro v
    by_cases hv : g v = 0
    · simp [hv]
    · have hgs_ne : (gradSq v : ℂ) ≠ 0 := by exact_mod_cast (hgrad_pos v (subset_tsupport g hv)).ne'
      have hsum_eq : ∑ j : Fin m, (g v * w j v) * ((2 * (Real.pi : ℂ) * Complex.I) * ((pderiv j φ v : ℝ) : ℂ)) * ePhase (φ v) =
          (2 * (Real.pi : ℂ) * Complex.I) * g v * ePhase (φ v) *
            ((∑ j : Fin m, (((pderiv j φ v : ℝ) : ℂ) ^ 2)) / (gradSq v : ℂ)) := by
        rw [Finset.sum_div, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        dsimp only [w]; push_cast; ring
      rw [hsum_eq]
      have hcast : (∑ j : Fin m, (((pderiv j φ v : ℝ) : ℂ) ^ 2)) = (gradSq v : ℂ) := by
        dsimp only [gradSq]; push_cast; rfl
      rw [hcast, div_self hgs_ne, mul_one, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ h2pi_ne, one_mul]
  have hint_term : ∀ j : Fin m, Integrable (fun v : Space m =>
      (g v * w j v) * ((2 * (Real.pi : ℂ) * Complex.I) * ((pderiv j φ v : ℝ) : ℂ)) * ePhase (φ v)) volume := fun j =>
    (((hgw_cd j).continuous.mul (continuous_const.mul
      (Complex.continuous_ofReal.comp (pderiv_contDiff j hφ_cd).continuous))).mul
      (continuous_ePhase_o.comp hφ_cd.continuous)).integrable_of_hasCompactSupport
      ((hgw_cs j).mul_right.mul_right)
  have hint_pderiv : ∀ j : Fin m, Integrable (fun v : Space m =>
      pderiv j (fun u => g u * w j u) v * ePhase (φ v)) volume := fun j => by
    have hcs_j : HasCompactSupport (pderiv j (fun u => g u * w j u)) :=
      hg_cs.of_isClosed_subset (isClosed_tsupport _) (hpderiv_tsupp j)
    exact ((pderiv_contDiff j (hgw_cd j)).continuous.mul
      (continuous_ePhase_o.comp hφ_cd.continuous)).integrable_of_hasCompactSupport hcs_j.mul_right
  calc ∫ v : Space m, g v * ePhase (φ v)
      = ∫ v : Space m, (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
          ∑ j : Fin m, (g v * w j v) * ((2 * (Real.pi : ℂ) * Complex.I) * ((pderiv j φ v : ℝ) : ℂ)) * ePhase (φ v) :=
        integral_congr_ae (Eventually.of_forall hpt)
    _ = (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
          ∑ j : Fin m, ∫ v : Space m, (g v * w j v) *
            ((2 * (Real.pi : ℂ) * Complex.I) * ((pderiv j φ v : ℝ) : ℂ)) * ePhase (φ v) := by
        rw [integral_const_mul, integral_finsetSum _ fun j _ => hint_term j]
    _ = (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
          ∑ j : Fin m, -(∫ v : Space m, pderiv j (fun u => g u * w j u) v * ePhase (φ v)) := by
        congr 1; refine Finset.sum_congr rfl fun j _ => integral_mul_pderiv_ePhase j (hgw_cd j) (hgw_cs j) hφ_cd
    _ = -(2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
          ∫ v : Space m, (∑ j : Fin m, pderiv j (fun u => g u * w j u) v) * ePhase (φ v) := by
        rw [Finset.sum_neg_distrib, mul_neg, neg_mul, ← integral_finsetSum _ fun j _ => hint_pderiv j]
        congr 1; congr 1
        refine integral_congr_ae (Eventually.of_forall fun v => by dsimp only; rw [Finset.sum_mul])
    _ = ∫ v : Space m, Tg v * ePhase (φ v) := by
        rw [← integral_const_mul]; refine integral_congr_ae (Eventually.of_forall fun v => by dsimp only [Tg]; ring)

/-! ### Part 4: Pointwise Reciprocal Derivative Bound and Unified `N`-fold IBP -/

private def invC (C_den : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => invC C_den n + (4 : ℝ) ^ n * (invC C_den n) ^ 2 * (∑ r ∈ Finset.range (n + 2), C_den r)

private lemma invC_ge_one {C_den : ℕ → ℝ} (hC : ∀ n, 1 ≤ C_den n) : ∀ n, 1 ≤ invC C_den n := by
  intro n; induction n with
  | zero => simp [invC]
  | succ n ih =>
    simp only [invC]
    have h1 : 0 ≤ ∑ r ∈ Finset.range (n + 2), C_den r :=
      Finset.sum_nonneg fun r _ => le_trans zero_le_one (hC r)
    have h2 : 0 ≤ (4 : ℝ) ^ n * (invC C_den n) ^ 2 * (∑ r ∈ Finset.range (n + 2), C_den r) := by positivity
    linarith [ih]

private lemma invC_mono {C_den : ℕ → ℝ} (hC : ∀ n, 1 ≤ C_den n) : Monotone (invC C_den) := by
  refine monotone_nat_of_le_succ fun n => ?_
  simp only [invC]
  have h1 : 0 ≤ ∑ r ∈ Finset.range (n + 2), C_den r :=
    Finset.sum_nonneg fun r _ => le_trans zero_le_one (hC r)
  have h2 : 0 ≤ (4 : ℝ) ^ n * (invC C_den n) ^ 2 * (∑ r ∈ Finset.range (n + 2), C_den r) := by positivity
  nlinarith

/-- Pointwise reciprocal `iteratedFDeriv` bound at a single point `u`:
if `denom` is `ContDiffAt ℝ ∞` at `u`, `0 < α ≤ denom u`, `0 < L`, and
`‖iteratedFDeriv ℝ k denom u‖ ≤ C_den k * α * L ^ k` for all `k ≤ K`,
then `‖iteratedFDeriv ℝ k (denom⁻¹) u‖ ≤ invC C_den k * α⁻¹ * L ^ k` for all `k ≤ K`. -/
private lemma norm_iteratedFDeriv_inv_at {m : ℕ} (C_den : ℕ → ℝ) (hC_den : ∀ k, 1 ≤ C_den k)
    {denom : Space m → ℝ} {u : Space m} {α L : ℝ} (hα : 0 < α) (hL : 0 < L)
    (hcd : ContDiff ℝ (∞ : WithTop ℕ∞) denom) (hge : α ≤ denom u) (K : ℕ)
    (hder : ∀ k ≤ K, ‖iteratedFDeriv ℝ k denom u‖ ≤ C_den k * α * L ^ k) :
    ∀ k ≤ K, ‖iteratedFDeriv ℝ k (fun x => (denom x)⁻¹) u‖ ≤ invC C_den k * α⁻¹ * L ^ k := by
  -- Rescale `d1 x = α⁻¹ * denom x` so `1 ≤ d1 u` and `‖D^k d1 u‖ ≤ C_den k * L^k`!
  let d1 : Space m → ℝ := fun x => α⁻¹ * denom x
  have hd1_cd : ContDiff ℝ (∞ : WithTop ℕ∞) d1 := contDiff_const.mul hcd
  have hd1_ge1 : 1 ≤ d1 u := by
    dsimp only [d1]; rw [inv_mul_eq_div, one_le_div hα]; exact hge
  -- Localize `d1` to a globally positive smooth function `d1g` agreeing with `d1` near `u`!
  have hpos_nhds : ∀ᶠ x in nhds u, (1 / 2 : ℝ) < d1 x :=
    hd1_cd.continuous.continuousAt.eventually (IsOpen.mem_nhds isOpen_Ioi (show (1 / 2 : ℝ) < d1 u by linarith [hd1_ge1]))
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.eventually_nhds_iff.mp hpos_nhds
  have hr2 : r / 2 < r := half_lt_self hr_pos
  let ηu : ContDiffBump u := ⟨r / 2, r, by positivity, hr2⟩
  let d1g : Space m → ℝ := fun x => ηu x * d1 x + (1 - ηu x)
  have hd1g_cd : ContDiff ℝ (∞ : WithTop ℕ∞) d1g :=
    (ηu.contDiff.mul hd1_cd).add (contDiff_const.sub ηu.contDiff)
  have hd1g_pos : ∀ x : Space m, 0 < d1g x := by
    intro x
    dsimp only [d1g]
    by_cases hx : dist x u < r
    · have h1 := hr_sub hx
      have h0 : 0 ≤ ηu x := ηu.nonneg
      have hle1 : ηu x ≤ 1 := ηu.le_one
      nlinarith
    · have h0 : ηu x = 0 := by
        by_contra hne
        have hm : x ∈ Function.support (ηu : Space m → ℝ) := hne
        rw [ηu.support_eq, Metric.mem_ball] at hm
        dsimp only [ηu] at hm; exact hx hm
      rw [h0]; norm_num
  have hd1g_eq : d1g =ᶠ[nhds u] d1 := by
    filter_upwards [Metric.ball_mem_nhds u (by positivity : 0 < r / 2)] with x hx
    have h1 : ηu x = 1 := ηu.one_of_mem_closedBall (Metric.ball_subset_closedBall hx)
    simp [d1g, h1]
  have hd1g_inv_eq : (fun x => (d1g x)⁻¹) =ᶠ[nhds u] (fun x => (d1 x)⁻¹) :=
    hd1g_eq.mono fun x hx => by simp [hx]
  have hd1g_der : ∀ k ≤ K, ‖iteratedFDeriv ℝ k d1g u‖ ≤ C_den k * L ^ k := by
    intro k hk
    rw [(hd1g_eq.iteratedFDeriv ℝ k).eq_of_nhds]
    have hsm : iteratedFDeriv ℝ k (fun x => α⁻¹ • denom x) u = α⁻¹ • iteratedFDeriv ℝ k denom u :=
      iteratedFDeriv_const_smul_apply' (hcd.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))
    change ‖iteratedFDeriv ℝ k (fun x => α⁻¹ • denom x) u‖ ≤ _
    rw [hsm, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hα)]
    calc α⁻¹ * ‖iteratedFDeriv ℝ k denom u‖ ≤ α⁻¹ * (C_den k * α * L ^ k) :=
          mul_le_mul_of_nonneg_left (hder k hk) (inv_nonneg.mpr hα.le)
      _ = C_den k * L ^ k := by field_simp [hα.ne']
  have hinv_cd : ContDiff ℝ (∞ : WithTop ℕ∞) (fun x => (d1g x)⁻¹) :=
    hd1g_cd.inv fun x => (hd1g_pos x).ne'
  have hfderiv_eq : fderiv ℝ (fun x => (d1g x)⁻¹) =
      fun x => (-(d1g x)⁻¹ * (d1g x)⁻¹) • fderiv ℝ d1g x := by
    funext x
    have hinv := (hasDerivAt_inv (hd1g_pos x).ne').comp_hasFDerivAt x
      (hd1g_cd.differentiable (by simp) x).hasFDerivAt
    have hf_eq : fderiv ℝ (fun z => (d1g z)⁻¹) x = _ := hinv.fderiv
    rw [hf_eq]; ext v
    change -(d1g x ^ 2)⁻¹ * (fderiv ℝ d1g x v) = (-(d1g x)⁻¹ * (d1g x)⁻¹) * (fderiv ℝ d1g x v)
    field_simp [(hd1g_pos x).ne']
  have hinv_d1g : ∀ k ≤ K, ‖iteratedFDeriv ℝ k (fun x => (d1g x)⁻¹) u‖ ≤ invC C_den k * L ^ k := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hkK
      cases k with
      | zero =>
        rw [norm_iteratedFDeriv_zero, hd1g_eq.eq_of_nhds, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr (by linarith)), invC, pow_zero, mul_one]
        exact inv_le_one_of_one_le₀ hd1_ge1
      | succ k =>
        rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply, LinearIsometryEquiv.norm_map, hfderiv_eq]
        have hsq_cd : ContDiff ℝ (∞ : WithTop ℕ∞) (fun x => -(d1g x)⁻¹ * (d1g x)⁻¹) :=
          hinv_cd.neg.mul hinv_cd
        have hfd_cd : ContDiff ℝ (∞ : WithTop ℕ∞) (fderiv ℝ d1g) := hd1g_cd.fderiv_right (by simp)
        have hsmul_le := norm_iteratedFDeriv_smul_le hsq_cd hfd_cd u (mod_cast (le_top : (k : ℕ∞) ≤ ⊤))
        refine hsmul_le.trans ?_
        have hsq_bd : ∀ r ≤ k, ‖iteratedFDeriv ℝ r (fun x => -(d1g x)⁻¹ * (d1g x)⁻¹) u‖ ≤
            (2 : ℝ) ^ r * (invC C_den k) ^ 2 * L ^ r := by
          intro r hr
          have hneg_eq : (fun x => -(d1g x)⁻¹ * (d1g x)⁻¹) = -(fun x => (d1g x)⁻¹ * (d1g x)⁻¹) := by
            funext x; simp [Pi.neg_apply]
          rw [hneg_eq, iteratedFDeriv_neg_apply, norm_neg]
          refine (norm_iteratedFDeriv_mul_le hinv_cd hinv_cd u (mod_cast (le_top : (r : ℕ∞) ≤ ⊤))).trans ?_
          have hterm : ∀ i ∈ Finset.range (r + 1),
              (r.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fun x => (d1g x)⁻¹) u‖ *
                ‖iteratedFDeriv ℝ (r - i) (fun x => (d1g x)⁻¹) u‖ ≤
              (r.choose i : ℝ) * ((invC C_den k) ^ 2 * L ^ r) := by
            intro i hi
            have hir : i ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            have hi1 := ih i (by omega) (by omega)
            have hi2 := ih (r - i) (by omega) (by omega)
            have hm1 : invC C_den i ≤ invC C_den k := invC_mono hC_den (by omega)
            have hm2 : invC C_den (r - i) ≤ invC C_den k := invC_mono hC_den (by omega)
            have h1 : ‖iteratedFDeriv ℝ i (fun x => (d1g x)⁻¹) u‖ ≤ invC C_den k * L ^ i :=
              hi1.trans (mul_le_mul_of_nonneg_right hm1 (by positivity))
            have h2 : ‖iteratedFDeriv ℝ (r - i) (fun x => (d1g x)⁻¹) u‖ ≤ invC C_den k * L ^ (r - i) :=
              hi2.trans (mul_le_mul_of_nonneg_right hm2 (by positivity))
            have hinv_nn : 0 ≤ invC C_den k := le_trans zero_le_one (invC_ge_one hC_den k)
            have hprod := mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
            have hLpow : L ^ i * L ^ (r - i) = L ^ r := by rw [← pow_add, Nat.add_sub_of_le hir]
            have hmul : (invC C_den k * L ^ i) * (invC C_den k * L ^ (r - i)) = (invC C_den k) ^ 2 * L ^ r := by
              rw [← hLpow]; ring
            rw [hmul] at hprod
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left hprod (Nat.cast_nonneg _)
          calc ∑ i ∈ Finset.range (r + 1),
                (r.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fun x => (d1g x)⁻¹) u‖ *
                  ‖iteratedFDeriv ℝ (r - i) (fun x => (d1g x)⁻¹) u‖ ≤
              ∑ i ∈ Finset.range (r + 1), (r.choose i : ℝ) * ((invC C_den k) ^ 2 * L ^ r) :=
            Finset.sum_le_sum hterm
            _ = (∑ i ∈ Finset.range (r + 1), (r.choose i : ℝ)) * ((invC C_den k) ^ 2 * L ^ r) :=
              (Finset.sum_mul _ _ _).symm
            _ = (2 : ℝ) ^ r * (invC C_den k) ^ 2 * L ^ r := by
              have hch : (∑ i ∈ Finset.range (r + 1), (r.choose i : ℝ)) = (2 : ℝ) ^ r := by
                exact_mod_cast Nat.sum_range_choose r
              rw [hch]; ring
        have hterm2 : ∀ r ∈ Finset.range (k + 1),
            (k.choose r : ℝ) * ‖iteratedFDeriv ℝ r (fun x => -(d1g x)⁻¹ * (d1g x)⁻¹) u‖ *
              ‖iteratedFDeriv ℝ (k - r) (fderiv ℝ d1g) u‖ ≤
            (k.choose r : ℝ) * ((2 : ℝ) ^ k * (invC C_den k) ^ 2 * (∑ j ∈ Finset.range (k + 2), C_den j) * L ^ (k + 1)) := by
          intro r hr
          have hrk : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
          have h1 := hsq_bd r hrk
          have h2pow : (2 : ℝ) ^ r ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hrk
          have h1' : ‖iteratedFDeriv ℝ r (fun x => -(d1g x)⁻¹ * (d1g x)⁻¹) u‖ ≤
              (2 : ℝ) ^ k * (invC C_den k) ^ 2 * L ^ r :=
            h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2pow (sq_nonneg _)) (by positivity))
          have h2 : ‖iteratedFDeriv ℝ (k - r) (fderiv ℝ d1g) u‖ ≤
              (∑ j ∈ Finset.range (k + 2), C_den j) * L ^ (k - r + 1) := by
            have hnorm_fd : ‖iteratedFDeriv ℝ (k - r) (fderiv ℝ d1g) u‖ = ‖iteratedFDeriv ℝ (k - r + 1) d1g u‖ := by
              rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply, LinearIsometryEquiv.norm_map]
            rw [hnorm_fd]
            refine (hd1g_der (k - r + 1) (by omega)).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
            exact Finset.single_le_sum (fun j _ => le_trans zero_le_one (hC_den j))
              (Finset.mem_range.mpr (by omega))
          have hLpow : L ^ r * L ^ (k - r + 1) = L ^ (k + 1) := by
            rw [← pow_add]; congr 1; omega
          have hprod := mul_le_mul h1' h2 (norm_nonneg _) (by positivity)
          have hmul : ((2 : ℝ) ^ k * (invC C_den k) ^ 2 * L ^ r) *
              ((∑ j ∈ Finset.range (k + 2), C_den j) * L ^ (k - r + 1)) =
              (2 : ℝ) ^ k * (invC C_den k) ^ 2 * (∑ j ∈ Finset.range (k + 2), C_den j) * L ^ (k + 1) := by
            rw [← hLpow]; ring
          rw [hmul] at hprod
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left hprod (Nat.cast_nonneg _)
        calc ∑ r ∈ Finset.range (k + 1),
              (k.choose r : ℝ) * ‖iteratedFDeriv ℝ r (fun x => -(d1g x)⁻¹ * (d1g x)⁻¹) u‖ *
                ‖iteratedFDeriv ℝ (k - r) (fderiv ℝ d1g) u‖ ≤
            ∑ r ∈ Finset.range (k + 1),
              (k.choose r : ℝ) * ((2 : ℝ) ^ k * (invC C_den k) ^ 2 *
                (∑ j ∈ Finset.range (k + 2), C_den j) * L ^ (k + 1)) := Finset.sum_le_sum hterm2
          _ = (2 : ℝ) ^ k * ((2 : ℝ) ^ k * (invC C_den k) ^ 2 *
                (∑ j ∈ Finset.range (k + 2), C_den j) * L ^ (k + 1)) := by
              rw [← Finset.sum_mul]
              have hch : (∑ r ∈ Finset.range (k + 1), (k.choose r : ℝ)) = (2 : ℝ) ^ k := by
                exact_mod_cast Nat.sum_range_choose k
              rw [hch]
          _ ≤ invC C_den (k + 1) * L ^ (k + 1) := by
              simp only [invC]
              have h4 : (2 : ℝ) ^ k * (2 : ℝ) ^ k = (4 : ℝ) ^ k := by rw [← mul_pow]; norm_num
              have hnn : 0 ≤ invC C_den k := le_trans zero_le_one (invC_ge_one hC_den k)
              have hLp : 0 ≤ L ^ (k + 1) := by positivity
              calc (2 : ℝ) ^ k * ((2 : ℝ) ^ k * (invC C_den k) ^ 2 *
                    (∑ j ∈ Finset.range (k + 2), C_den j) * L ^ (k + 1)) =
                  ((4 : ℝ) ^ k * (invC C_den k) ^ 2 * (∑ j ∈ Finset.range (k + 2), C_den j)) * L ^ (k + 1) := by
                    rw [← h4]; ring
                _ ≤ (invC C_den k + (4 : ℝ) ^ k * (invC C_den k) ^ 2 *
                    (∑ j ∈ Finset.range (k + 2), C_den j)) * L ^ (k + 1) := by nlinarith
  intro k hk
  have heq : (fun x : Space m => (denom x)⁻¹) =ᶠ[nhds u] (fun x => α⁻¹ • (d1g x)⁻¹) :=
    hd1g_inv_eq.symm.mono fun x hx => by
      dsimp only [d1] at hx ⊢
      rw [smul_eq_mul, ← hx, mul_inv, inv_inv, ← mul_assoc, inv_mul_cancel₀ hα.ne', one_mul]
  rw [(heq.iteratedFDeriv ℝ k).eq_of_nhds,
    iteratedFDeriv_const_smul_apply' (hinv_cd.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)),
    norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hα)]
  calc α⁻¹ * ‖iteratedFDeriv ℝ k (fun x => (d1g x)⁻¹) u‖ ≤ α⁻¹ * (invC C_den k * L ^ k) :=
        mul_le_mul_of_nonneg_left (hinv_d1g k hk) (inv_nonneg.mpr hα.le)
    _ = invC C_den k * α⁻¹ * L ^ k := by ring

/-- Unified `N`-fold IBP bound on `Space m` with a pointwise weight `μ : Space m → ℝ`:
given `g₀` with compact support `tsupport g₀ ⊆ K`, phase `φ` with `gradSq φ > 0` on `K`,
and pointwise derivative bounds on `w j = pderiv j φ / gradSq φ` and `g₀` in terms of `(R, μ(v))`,
produces `g_N` with `tsupport g_N ⊆ tsupport g₀`, same oscillatory integral, and
`‖g_N v‖ ≤ C_N * A * R⁻¹ ^ N * (μ v)⁻¹ ^ (2 * N)`! -/
private lemma osc_ibp_iter_hd {m : ℕ} (N : ℕ)
    (C_g : ℕ → ℝ) (hCg : ∀ k, 1 ≤ C_g k)
    (C_w : ℕ → ℝ) (hCw : ∀ k, 1 ≤ C_w k) :
    ∃ C_N : ℕ → ℕ → ℝ, (∀ n k, 1 ≤ C_N n k) ∧
      ∀ (g₀ : Space m → ℂ) (φ : Space m → ℝ) (μ : Space m → ℝ) (A R : ℝ),
        0 ≤ A → 0 < R →
        ContDiff ℝ (∞ : WithTop ℕ∞) g₀ → HasCompactSupport g₀ →
        ContDiff ℝ (∞ : WithTop ℕ∞) φ →
        (∀ v ∈ tsupport g₀, 0 < ∑ j : Fin m, (pderiv j φ v) ^ 2) →
        (∀ v ∈ tsupport g₀, 0 < μ v) →
        (∀ k ≤ N, ∀ v ∈ tsupport g₀, ‖iteratedFDeriv ℝ k g₀ v‖ ≤ C_g k * A * (μ v)⁻¹ ^ k) →
        (∀ j : Fin m, ∀ k ≤ N, ∀ v ∈ tsupport g₀,
          ‖iteratedFDeriv ℝ k (fun u => ((pderiv j φ u / (∑ i : Fin m, (pderiv i φ u) ^ 2) : ℝ) : ℂ)) v‖ ≤
            C_w k * R⁻¹ * (μ v)⁻¹ ^ (1 + k)) →
        ∃ gN : Space m → ℂ,
          ContDiff ℝ (∞ : WithTop ℕ∞) gN ∧
          tsupport gN ⊆ tsupport g₀ ∧
          (∫ v : Space m, g₀ v * ePhase (φ v)) = ∫ v : Space m, gN v * ePhase (φ v) ∧
          (∀ v ∈ tsupport g₀, ‖gN v‖ ≤ C_N N 0 * A * R⁻¹ ^ N * (μ v)⁻¹ ^ (2 * N)) := by
  let C_rec : ℕ → ℕ → ℝ := Nat.rec C_g fun n prev k =>
    max 1 ((m : ℝ) * ∑ r ∈ Finset.range (k + 2), ((k + 1).choose r : ℝ) * prev r * C_w (k + 1 - r))
  have hCrec1 : ∀ n k, 1 ≤ C_rec n k := by
    intro n; induction n with
    | zero => exact hCg
    | succ n _ => intro k; exact le_max_left _ _
  refine ⟨C_rec, hCrec1, ?_⟩
  intro g₀ φ μ A R hA hR hg0_cd hg0_cs hφ_cd hgrad_pos hμ_pos hg0_der hw_der
  have hInd : ∀ n ≤ N, ∃ gn : Space m → ℂ,
      ContDiff ℝ (∞ : WithTop ℕ∞) gn ∧
      tsupport gn ⊆ tsupport g₀ ∧
      (∫ v : Space m, g₀ v * ePhase (φ v)) = ∫ v : Space m, gn v * ePhase (φ v) ∧
      (∀ k ≤ N - n, ∀ v ∈ tsupport g₀,
        ‖iteratedFDeriv ℝ k gn v‖ ≤ C_rec n k * A * R⁻¹ ^ n * (μ v)⁻¹ ^ (2 * n + k)) := by
    intro n
    induction n with
    | zero =>
      intro _
      refine ⟨g₀, hg0_cd, Subset.refl _, rfl, fun k hk v hv => ?_⟩
      change ‖iteratedFDeriv ℝ k g₀ v‖ ≤ C_g k * A * R⁻¹ ^ 0 * (μ v)⁻¹ ^ (2 * 0 + k)
      simpa only [pow_zero, mul_one, mul_zero, zero_add] using hg0_der k (by omega) v hv
    | succ n ih =>
      intro hnN
      obtain ⟨gn, hgn_cd, hgn_tsupp, hgn_int, hgn_der⟩ := ih (Nat.le_of_succ_le hnN)
      have hgn_cs : HasCompactSupport gn := hg0_cs.of_isClosed_subset (isClosed_tsupport _) hgn_tsupp
      have hgrad_gn : ∀ v ∈ tsupport gn, 0 < ∑ j : Fin m, (pderiv j φ v) ^ 2 := fun v hv => hgrad_pos v (hgn_tsupp hv)
      obtain ⟨hT_cd, hT_tsupp, hT_int⟩ := ibp_step_space hgn_cd hgn_cs hφ_cd hgrad_gn
      let w : Fin m → Space m → ℂ := fun j v =>
        ((pderiv j φ v / (∑ i : Fin m, (pderiv i φ v) ^ 2) : ℝ) : ℂ)
      let g_next : Space m → ℂ := fun v =>
        -(2 * (Real.pi : ℂ) * Complex.I)⁻¹ * ∑ j : Fin m, pderiv j (fun u => gn u * w j u) v
      refine ⟨g_next, hT_cd, hT_tsupp.trans hgn_tsupp, hgn_int.trans hT_int, ?_⟩
      intro k hk v hv
      have h2pi_inv : ‖-(2 * (Real.pi : ℂ) * Complex.I)⁻¹‖ ≤ 1 := by
        rw [norm_neg, norm_inv, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
          Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
        exact inv_le_one_of_one_le₀ (by linarith [Real.two_le_pi])
      have hgs_cd : ContDiff ℝ (∞ : WithTop ℕ∞) (fun u => ∑ i : Fin m, (pderiv i φ u) ^ 2) :=
        ContDiff.sum fun i _ => (pderiv_contDiff i hφ_cd).pow 2
      have hgw_cd : ∀ j : Fin m, ContDiff ℝ (∞ : WithTop ℕ∞) (fun u => gn u * w j u) := by
        intro j; rw [contDiff_iff_contDiffAt]; intro u
        by_cases hu : u ∈ tsupport gn
        · exact hgn_cd.contDiffAt.mul (Complex.ofRealLI.contDiff.contDiffAt.comp u
            (((pderiv_contDiff j hφ_cd).contDiffAt).div hgs_cd.contDiffAt (hgrad_gn u hu).ne'))
        · have h0 : (fun x => gn x * w j x) =ᶠ[nhds u] 0 := by
            filter_upwards [IsOpen.mem_nhds (isClosed_tsupport gn).isOpen_compl hu] with x hx
            simp [image_eq_zero_of_notMem_tsupport hx]
          exact contDiffAt_const.congr_of_eventuallyEq h0
      have hsum_cd : ContDiff ℝ (∞ : WithTop ℕ∞) (fun u => ∑ j : Fin m, pderiv j (fun x => gn x * w j x) u) :=
        ContDiff.sum fun j _ => pderiv_contDiff j (hgw_cd j)
      have hiter_smul : iteratedFDeriv ℝ k g_next v =
          (-(2 * (Real.pi : ℂ) * Complex.I)⁻¹) •
            iteratedFDeriv ℝ k (fun u => ∑ j : Fin m, pderiv j (fun x => gn x * w j x) u) v := by
        change iteratedFDeriv ℝ k (fun u => (-(2 * (Real.pi : ℂ) * Complex.I)⁻¹) •
            ∑ j : Fin m, pderiv j (fun x => gn x * w j x) u) v = _
        exact iteratedFDeriv_const_smul_apply' (hsum_cd.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))
      rw [hiter_smul, norm_smul]
      refine (mul_le_of_le_one_left (norm_nonneg _) h2pi_inv).trans ?_
      have hiter_sum : iteratedFDeriv ℝ k (fun u => ∑ j : Fin m, pderiv j (fun x => gn x * w j x) u) v =
          ∑ j : Fin m, iteratedFDeriv ℝ k (pderiv j (fun x => gn x * w j x)) v := by
        simpa [Finset.sum_apply] using
          congrFun (iteratedFDeriv_sum (u := (Finset.univ : Finset (Fin m)))
            (fun j _ => (pderiv_contDiff j (hgw_cd j)).of_le (WithTop.coe_le_coe.mpr le_top))) v
      rw [hiter_sum]
      refine (norm_sum_le _ _).trans ?_
      have hterm_j : ∀ j : Fin m, ‖iteratedFDeriv ℝ k (pderiv j (fun x => gn x * w j x)) v‖ ≤
          (∑ r ∈ Finset.range (k + 2), ((k + 1).choose r : ℝ) * C_rec n r * C_w (k + 1 - r)) *
            A * R⁻¹ ^ (n + 1) * (μ v)⁻¹ ^ (2 * (n + 1) + k) := by
        intro j
        refine (norm_iteratedFDeriv_pderiv_le j (hgw_cd j) k v).trans ?_
        -- Localize `w j` to a globally smooth function `w_loc` agreeing with `w j` near `v`
        have hgs_pos_nhds : ∀ᶠ x in nhds v, 0 < ∑ i : Fin m, (pderiv i φ x) ^ 2 :=
          hgs_cd.continuous.continuousAt.eventually (IsOpen.mem_nhds isOpen_Ioi (hgrad_pos v hv))
        obtain ⟨rw_, hrw_pos, hrw_sub⟩ := Metric.eventually_nhds_iff.mp hgs_pos_nhds
        let ηv : ContDiffBump v := ⟨rw_ / 4, rw_ / 2, by positivity, by linarith [hrw_pos]⟩
        let w_loc : Space m → ℂ := fun x => (ηv x : ℂ) * w j x
        have hwloc_cd : ContDiff ℝ (∞ : WithTop ℕ∞) w_loc := by
          rw [contDiff_iff_contDiffAt]; intro x
          by_cases hx : dist x v < rw_
          · exact (Complex.ofRealLI.contDiff.comp ηv.contDiff).contDiffAt.mul
              (Complex.ofRealLI.contDiff.contDiffAt.comp x
                (((pderiv_contDiff j hφ_cd).contDiffAt).div hgs_cd.contDiffAt (hrw_sub hx).ne'))
          · have hgt : rw_ / 2 < dist x v := lt_of_lt_of_le (half_lt_self hrw_pos) (not_lt.mp hx)
            have h0 : w_loc =ᶠ[nhds x] 0 := by
              filter_upwards [IsOpen.mem_nhds (isOpen_lt continuous_const (continuous_id.dist continuous_const)) hgt] with y hy
              have hη0 : ηv y = 0 := by
                by_contra hne
                have hm : y ∈ Function.support (ηv : Space m → ℝ) := hne
                rw [ηv.support_eq, Metric.mem_ball] at hm
                have hhy : rw_ / 2 < dist y v := hy
                have hhm : dist y v < rw_ / 2 := hm
                linarith
              simp [w_loc, hη0]
            exact contDiffAt_const.congr_of_eventuallyEq h0
        have hwloc_eq : w_loc =ᶠ[nhds v] w j := by
          filter_upwards [Metric.ball_mem_nhds v (by positivity : 0 < rw_ / 4)] with x hx
          have h1 : ηv x = 1 := ηv.one_of_mem_closedBall (Metric.ball_subset_closedBall hx)
          simp [w_loc, h1]
        have hgw_loc_eq : (fun x => gn x * w j x) =ᶠ[nhds v] (fun x => gn x * w_loc x) :=
          hwloc_eq.symm.mono fun x hx => by simp [hx]
        rw [(hgw_loc_eq.iteratedFDeriv ℝ (k + 1)).eq_of_nhds]
        refine (norm_iteratedFDeriv_mul_le hgn_cd hwloc_cd v (WithTop.coe_le_coe.mpr le_top)).trans ?_
        have hterm_r : ∀ r ∈ Finset.range (k + 2),
            ((k + 1).choose r : ℝ) * ‖iteratedFDeriv ℝ r gn v‖ * ‖iteratedFDeriv ℝ (k + 1 - r) w_loc v‖ ≤
            (((k + 1).choose r : ℝ) * C_rec n r * C_w (k + 1 - r)) *
              (A * R⁻¹ ^ (n + 1) * (μ v)⁻¹ ^ (2 * (n + 1) + k)) := by
          intro r hr
          have hrk : r ≤ k + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
          have h1 := hgn_der r (by omega) v hv
          have h2 : ‖iteratedFDeriv ℝ (k + 1 - r) w_loc v‖ ≤ C_w (k + 1 - r) * R⁻¹ * (μ v)⁻¹ ^ (1 + (k + 1 - r)) := by
            rw [(hwloc_eq.iteratedFDeriv ℝ (k + 1 - r)).eq_of_nhds]
            exact hw_der j (k + 1 - r) (by omega) v hv
          have hCrec_nn : 0 ≤ C_rec n r := le_trans zero_le_one (hCrec1 n r)
          have hμp : 0 < μ v := hμ_pos v hv
          have hprod := mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
          have hpowR : R⁻¹ ^ n * R⁻¹ = R⁻¹ ^ (n + 1) := (pow_succ R⁻¹ n).symm
          have hpowμ : (μ v)⁻¹ ^ (2 * n + r) * (μ v)⁻¹ ^ (1 + (k + 1 - r)) = (μ v)⁻¹ ^ (2 * (n + 1) + k) := by
            rw [← pow_add]; congr 1; omega
          have hmul : (C_rec n r * A * R⁻¹ ^ n * (μ v)⁻¹ ^ (2 * n + r)) *
              (C_w (k + 1 - r) * R⁻¹ * (μ v)⁻¹ ^ (1 + (k + 1 - r))) =
              (C_rec n r * C_w (k + 1 - r)) * (A * R⁻¹ ^ (n + 1) * (μ v)⁻¹ ^ (2 * (n + 1) + k)) := by
            rw [← hpowR, ← hpowμ]; ring
          rw [hmul] at hprod
          rw [mul_assoc]
          have := mul_le_mul_of_nonneg_left hprod (Nat.cast_nonneg ((k + 1).choose r))
          linarith
        calc ∑ r ∈ Finset.range (k + 2),
              ((k + 1).choose r : ℝ) * ‖iteratedFDeriv ℝ r gn v‖ * ‖iteratedFDeriv ℝ (k + 1 - r) w_loc v‖ ≤
            ∑ r ∈ Finset.range (k + 2),
              (((k + 1).choose r : ℝ) * C_rec n r * C_w (k + 1 - r)) *
                (A * R⁻¹ ^ (n + 1) * (μ v)⁻¹ ^ (2 * (n + 1) + k)) := Finset.sum_le_sum hterm_r
          _ = (∑ r ∈ Finset.range (k + 2), ((k + 1).choose r : ℝ) * C_rec n r * C_w (k + 1 - r)) *
                A * R⁻¹ ^ (n + 1) * (μ v)⁻¹ ^ (2 * (n + 1) + k) := by rw [← Finset.sum_mul]; ring
      calc ∑ j : Fin m, ‖iteratedFDeriv ℝ k (pderiv j (fun x => gn x * w j x)) v‖ ≤
            ∑ _j : Fin m, (∑ r ∈ Finset.range (k + 2), ((k + 1).choose r : ℝ) * C_rec n r * C_w (k + 1 - r)) *
              A * R⁻¹ ^ (n + 1) * (μ v)⁻¹ ^ (2 * (n + 1) + k) := Finset.sum_le_sum fun j _ => hterm_j j
        _ = ((m : ℝ) * ∑ r ∈ Finset.range (k + 2), ((k + 1).choose r : ℝ) * C_rec n r * C_w (k + 1 - r)) *
              A * R⁻¹ ^ (n + 1) * (μ v)⁻¹ ^ (2 * (n + 1) + k) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
        _ ≤ C_rec (n + 1) k * A * R⁻¹ ^ (n + 1) * (μ v)⁻¹ ^ (2 * (n + 1) + k) := by
            have hle : (m : ℝ) * ∑ r ∈ Finset.range (k + 2), ((k + 1).choose r : ℝ) * C_rec n r * C_w (k + 1 - r) ≤
                C_rec (n + 1) k := le_max_right _ _
            have hnn : 0 ≤ A * R⁻¹ ^ (n + 1) * (μ v)⁻¹ ^ (2 * (n + 1) + k) := by
              have hμp : 0 < μ v := hμ_pos v hv; positivity
            calc _ = ((m : ℝ) * ∑ r ∈ Finset.range (k + 2), ((k + 1).choose r : ℝ) * C_rec n r * C_w (k + 1 - r)) *
                  (A * R⁻¹ ^ (n + 1) * (μ v)⁻¹ ^ (2 * (n + 1) + k)) := by ring
              _ ≤ C_rec (n + 1) k * (A * R⁻¹ ^ (n + 1) * (μ v)⁻¹ ^ (2 * (n + 1) + k)) :=
                  mul_le_mul_of_nonneg_right hle hnn
              _ = _ := by ring
  obtain ⟨gN, h1, h2, h3, h4⟩ := hInd N le_rfl
  exact ⟨gN, h1, h2, h3, fun v hv => by simpa [norm_iteratedFDeriv_zero] using h4 0 (by omega) v hv⟩


/-! ### Part 5: Stationary & Non-Stationary Phase Oscillatory Integral Bound `osc_integral_bound_hd` -/

private lemma gradKappaD_lipschitz_hd {m : ℕ} {D : ℝ} (hD : 100 ≤ D) {u w : Space m}
    (hu : ‖u‖ ≤ 3) (hw : ‖w‖ ≤ 6) :
    ‖gradKappaD D u - gradKappaD D w‖ ≤ 8 * ‖u - w‖ := by
  have hDpos : 0 < D := by linarith
  set a : ℝ := Real.sqrt (1 - ‖u‖ ^ 2 / D ^ 2)
  set b : ℝ := Real.sqrt (1 - ‖w‖ ^ 2 / D ^ 2)
  have hu2 : ‖u‖ ^ 2 / D ^ 2 ≤ 9 / 10000 := by
    rw [div_le_div_iff₀ (pow_pos hDpos 2) (by norm_num)]
    have : ‖u‖ ^ 2 ≤ 9 := by nlinarith [norm_nonneg u]
    have : (10000 : ℝ) ≤ D ^ 2 := by nlinarith
    nlinarith
  have hw2 : ‖w‖ ^ 2 / D ^ 2 ≤ 36 / 10000 := by
    rw [div_le_div_iff₀ (pow_pos hDpos 2) (by norm_num)]
    have : ‖w‖ ^ 2 ≤ 36 := by nlinarith [norm_nonneg w]
    have : (10000 : ℝ) ≤ D ^ 2 := by nlinarith
    nlinarith
  have ha_ge : 1 / 2 ≤ a := (Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
  have hb_ge : 1 / 2 ≤ b := (Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
  have hdecomp : gradKappaD D u - gradKappaD D w = a⁻¹ • (u - w) + (a⁻¹ - b⁻¹) • w := by
    dsimp only [gradKappaD, a, b]; rw [smul_sub, sub_smul]; abel
  rw [hdecomp]
  have h1 : ‖a⁻¹ • (u - w)‖ ≤ 2 * ‖u - w‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (by linarith))]
    have : a⁻¹ ≤ 2 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    exact mul_le_mul_of_nonneg_right this (norm_nonneg _)
  have hab_diff : |a⁻¹ - b⁻¹| ≤ ‖u - w‖ := by
    have ha_sq : a ^ 2 = 1 - ‖u‖ ^ 2 / D ^ 2 := Real.sq_sqrt (by linarith)
    have hb_sq : b ^ 2 = 1 - ‖w‖ ^ 2 / D ^ 2 := Real.sq_sqrt (by linarith)
    have hD' : D ^ 2 ≠ 0 := pow_ne_zero 2 hDpos.ne'
    have ha2 : D ^ 2 * a ^ 2 = D ^ 2 - ‖u‖ ^ 2 := by rw [ha_sq]; field_simp [hD']
    have hb2 : D ^ 2 * b ^ 2 = D ^ 2 - ‖w‖ ^ 2 := by rw [hb_sq]; field_simp [hD']
    have hident : a⁻¹ - b⁻¹ = (‖u‖ ^ 2 - ‖w‖ ^ 2) / (D ^ 2 * a * b * (a + b)) := by
      have ha' : a ≠ 0 := by linarith
      have hb' : b ≠ 0 := by linarith
      have hab' : a + b ≠ 0 := by linarith
      field_simp [ha', hb', hab', hD']
      nlinarith [ha2, hb2]
    rw [hident, abs_div, abs_of_pos (by positivity : 0 < D ^ 2 * a * b * (a + b)),
      div_le_iff₀ (by positivity)]
    have hnum : |‖u‖ ^ 2 - ‖w‖ ^ 2| ≤ 9 * ‖u - w‖ := by
      have hfac : ‖u‖ ^ 2 - ‖w‖ ^ 2 = (‖u‖ + ‖w‖) * (‖u‖ - ‖w‖) := by ring
      rw [hfac, abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_mul (by linarith) (abs_norm_sub_norm_le u w) (abs_nonneg _) (by norm_num)
    have hden : 9 ≤ D ^ 2 * a * b * (a + b) := by
      have hD2 : (10000 : ℝ) ≤ D ^ 2 := by nlinarith
      have hab : (1 / 4 : ℝ) ≤ a * b := by nlinarith
      have hsum : (1 : ℝ) ≤ a + b := by linarith
      calc (9 : ℝ) ≤ 10000 * (1 / 4) * 1 := by norm_num
        _ ≤ D ^ 2 * (a * b) * (a + b) :=
            mul_le_mul (mul_le_mul hD2 hab (by norm_num) (by positivity)) hsum (by norm_num) (by positivity)
        _ = D ^ 2 * a * b * (a + b) := by ring
    calc |‖u‖ ^ 2 - ‖w‖ ^ 2| ≤ 9 * ‖u - w‖ := hnum
      _ ≤ (D ^ 2 * a * b * (a + b)) * ‖u - w‖ := mul_le_mul_of_nonneg_right hden (norm_nonneg (u - w))
      _ = ‖u - w‖ * (D ^ 2 * a * b * (a + b)) := by ring
  have h2 : ‖(a⁻¹ - b⁻¹) • w‖ ≤ 6 * ‖u - w‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul hab_diff hw (norm_nonneg w) (norm_nonneg (u - w))).trans (by linarith)
  exact (norm_add_le _ _).trans (by linarith)

private lemma integral_rpow_neg_two_m_shell_hd {m : ℕ} (hm : 1 ≤ m) (v₀ : Space m) {r₀ : ℝ}
    (hr0 : 0 < r₀) (hr9 : r₀ ≤ 9) :
    ∫ v in {v : Space m | r₀ ≤ ‖v - v₀‖ ∧ ‖v - v₀‖ ≤ 9}, ‖v - v₀‖⁻¹ ^ (2 * m) ≤
      (2 * (2 : ℝ) ^ m * volume.real (Metric.ball (0 : Space m) 1)) * r₀⁻¹ ^ m := by
  haveI : Nontrivial (Space m) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  have hshift : (∫ v in {v : Space m | r₀ ≤ ‖v - v₀‖ ∧ ‖v - v₀‖ ≤ 9}, ‖v - v₀‖⁻¹ ^ (2 * m)) =
      ∫ u in {u : Space m | r₀ ≤ ‖u‖ ∧ ‖u‖ ≤ 9}, ‖u‖⁻¹ ^ (2 * m) := by
    have hmp := (measurePreserving_add_right (volume : Measure (Space m)) v₀).setIntegral_preimage_emb
      (Homeomorph.addRight v₀).measurableEmbedding
      (fun v : Space m => ‖v - v₀‖⁻¹ ^ (2 * m)) {v : Space m | r₀ ≤ ‖v - v₀‖ ∧ ‖v - v₀‖ ≤ 9}
    have hpre : (fun u : Space m => u + v₀) ⁻¹' {v : Space m | r₀ ≤ ‖v - v₀‖ ∧ ‖v - v₀‖ ≤ 9} =
        {u : Space m | r₀ ≤ ‖u‖ ∧ ‖u‖ ≤ 9} := by ext u; simp
    rw [← hmp, hpre]
    refine setIntegral_congr_fun ((isClosed_le continuous_const continuous_norm).measurableSet.inter
      (isClosed_le continuous_norm continuous_const).measurableSet) fun u _ => by simp
  rw [hshift]
  let S_all : Set (Space m) := {u : Space m | r₀ ≤ ‖u‖ ∧ ‖u‖ ≤ 9}
  obtain ⟨M, hM⟩ := exists_nat_gt (9 / r₀)
  have h9_lt : 9 < (2 : ℝ) ^ M * r₀ := by
    have h2M : (M : ℝ) < (2 : ℝ) ^ M := by exact_mod_cast Nat.lt_two_pow_self
    rw [div_lt_iff₀ hr0] at hM; nlinarith
  let sh : ℕ → Set (Space m) := fun j =>
    {u : Space m | (2 : ℝ) ^ j * r₀ ≤ ‖u‖ ∧ ‖u‖ < (2 : ℝ) ^ (j + 1) * r₀}
  have hsh_meas : ∀ j, MeasurableSet (sh j) := fun j =>
    (isClosed_le continuous_const continuous_norm).measurableSet.inter
      (isOpen_lt continuous_norm continuous_const).measurableSet
  have hcov : S_all ⊆ ⋃ j ∈ Finset.range M, sh j := by
    intro u hu
    have hex : ∃ j : ℕ, ‖u‖ < (2 : ℝ) ^ (j + 1) * r₀ := by
      refine ⟨M, hu.2.trans_lt (h9_lt.trans ?_)⟩
      have : (2 : ℝ) ^ M < (2 : ℝ) ^ (M + 1) := by rw [pow_succ']; linarith [pow_pos (by norm_num : (0 : ℝ) < 2) M]
      nlinarith
    let j := Nat.find hex
    have hj_lt : ‖u‖ < (2 : ℝ) ^ (j + 1) * r₀ := Nat.find_spec hex
    have hj_ge : (2 : ℝ) ^ j * r₀ ≤ ‖u‖ := by
      cases hj : j with
      | zero => simpa using hu.1
      | succ j' =>
        have hnot := Nat.find_min hex (show j' < j by omega)
        push Not at hnot; simpa using hnot
    have hj_M : j < M := by
      by_contra hgeM; push Not at hgeM
      have h2le : (2 : ℝ) ^ M ≤ (2 : ℝ) ^ j := pow_le_pow_right₀ (by norm_num) hgeM
      have : 9 < (2 : ℝ) ^ j * r₀ := h9_lt.trans_le (mul_le_mul_of_nonneg_right h2le hr0.le)
      linarith [hu.2]
    exact Set.mem_biUnion (Finset.mem_range.mpr hj_M) ⟨hj_ge, hj_lt⟩
  have hsh_disj : (Finset.range M : Set ℕ).PairwiseDisjoint sh := by
    intro i _ j _ hij
    rw [Function.onFun, Set.disjoint_left]
    intro u hui huj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have : (2 : ℝ) ^ (i + 1) ≤ (2 : ℝ) ^ j := pow_le_pow_right₀ (by norm_num) hlt; nlinarith [hui.2, huj.1]
    · have : (2 : ℝ) ^ (j + 1) ≤ (2 : ℝ) ^ i := pow_le_pow_right₀ (by norm_num) hgt; nlinarith [huj.2, hui.1]
  have hsh_int : ∀ j ∈ Finset.range M, IntegrableOn (fun u : Space m => ‖u‖⁻¹ ^ (2 * m)) (sh j) volume := by
    intro j _
    have hfin : volume (sh j) < ⊤ :=
      lt_of_le_of_lt (measure_mono (fun u hu => by
        show u ∈ Metric.ball (0 : Space m) ((2 : ℝ) ^ (j + 1) * r₀)
        rw [Metric.mem_ball, dist_zero_right]; exact hu.2)) measure_ball_lt_top
    refine (integrableOn_const hfin.ne : IntegrableOn (fun _ => ((2 : ℝ) ^ j * r₀)⁻¹ ^ (2 * m)) (sh j) volume).mono' ?_ ?_
    · exact ((continuous_norm.measurable.inv).pow_const (2 * m)).aestronglyMeasurable
    · exact (ae_restrict_iff' (hsh_meas j)).mpr (Eventually.of_forall fun u hu => by
        rw [Real.norm_of_nonneg (by positivity)]
        exact pow_le_pow_left₀ (by positivity) (inv_anti₀ (by positivity) hu.1) _)
  have hsh_bd : ∀ j ∈ Finset.range M,
      ∫ u in sh j, ‖u‖⁻¹ ^ (2 * m) ≤
        ((2 : ℝ) ^ m * volume.real (Metric.ball (0 : Space m) 1) * r₀⁻¹ ^ m) * ((1 / 2 : ℝ) ^ j) := by
    intro j _
    have hsub_ball : sh j ⊆ Metric.ball (0 : Space m) ((2 : ℝ) ^ (j + 1) * r₀) := by
      intro u hu; rw [Metric.mem_ball, dist_zero_right]; exact hu.2
    have hvol_le : volume.real (sh j) ≤ ((2 : ℝ) ^ (j + 1) * r₀) ^ m * volume.real (Metric.ball (0 : Space m) 1) := by
      have h1 : volume.real (sh j) ≤ volume.real (Metric.ball (0 : Space m) ((2 : ℝ) ^ (j + 1) * r₀)) :=
        measureReal_mono hsub_ball measure_ball_lt_top.ne
      have h2 : volume (Metric.ball (0 : Space m) ((2 : ℝ) ^ (j + 1) * r₀)) =
          ENNReal.ofReal (((2 : ℝ) ^ (j + 1) * r₀) ^ m) * volume (Metric.ball (0 : Space m) 1) := by
        rw [Measure.addHaar_ball (volume : Measure (Space m)) (x := (0 : Space m))
          (r := (2 : ℝ) ^ (j + 1) * r₀) (by positivity)]
        simp [finrank_euclideanSpace_fin]
      have h3 : volume.real (Metric.ball (0 : Space m) ((2 : ℝ) ^ (j + 1) * r₀)) =
          ((2 : ℝ) ^ (j + 1) * r₀) ^ m * volume.real (Metric.ball (0 : Space m) 1) := by
        unfold Measure.real; rw [h2, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
      linarith
    have hfin : volume (sh j) < ⊤ := lt_of_le_of_lt (measure_mono hsub_ball) measure_ball_lt_top
    calc ∫ u in sh j, ‖u‖⁻¹ ^ (2 * m)
        ≤ ∫ _u in sh j, ((2 : ℝ) ^ j * r₀)⁻¹ ^ (2 * m) :=
          setIntegral_mono_on (hsh_int j (by assumption)) (integrableOn_const hfin.ne) (hsh_meas j)
            fun u hu => pow_le_pow_left₀ (by positivity) (inv_anti₀ (by positivity) hu.1) _
      _ = ((2 : ℝ) ^ j * r₀)⁻¹ ^ (2 * m) * volume.real (sh j) := by rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ((2 : ℝ) ^ j * r₀)⁻¹ ^ (2 * m) * (((2 : ℝ) ^ (j + 1) * r₀) ^ m * volume.real (Metric.ball (0 : Space m) 1)) :=
          mul_le_mul_of_nonneg_left hvol_le (by positivity)
      _ = ((2 : ℝ) ^ m * volume.real (Metric.ball (0 : Space m) 1) * r₀⁻¹ ^ m) * (((2 : ℝ)⁻¹ ^ m) ^ j) := by
          have h2ne : (2 : ℝ) ≠ 0 := by norm_num
          have hrne : r₀ ≠ 0 := hr0.ne'
          simp only [mul_inv, mul_pow, pow_succ, show 2 * m = m + m by omega, pow_add, inv_pow, ← pow_mul]
          field_simp [h2ne, hrne]; rw [mul_comm j m]; ring
      _ ≤ ((2 : ℝ) ^ m * volume.real (Metric.ball (0 : Space m) 1) * r₀⁻¹ ^ m) * ((1 / 2 : ℝ) ^ j) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          refine pow_le_pow_left₀ (by positivity) ?_ j
          have h1 : (2 : ℝ)⁻¹ ^ m ≤ (2 : ℝ)⁻¹ ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hm
          simpa [one_div] using h1
  have hgeom : ∑ j ∈ Finset.range M, (1 / 2 : ℝ) ^ j ≤ 2 := by
    rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
    have hnn : 0 ≤ (1 / 2 : ℝ) ^ M := by positivity
    have heq : ((1 / 2 : ℝ) ^ M - 1) / ((1 / 2 : ℝ) - 1) = 2 * (1 - (1 / 2 : ℝ) ^ M) := by ring
    linarith
  have hunion_int : IntegrableOn (fun u : Space m => ‖u‖⁻¹ ^ (2 * m)) (⋃ j ∈ Finset.range M, sh j) volume :=
    integrableOn_finset_iUnion.mpr hsh_int
  calc ∫ u in S_all, ‖u‖⁻¹ ^ (2 * m)
      ≤ ∫ u in ⋃ j ∈ Finset.range M, sh j, ‖u‖⁻¹ ^ (2 * m) :=
        setIntegral_mono_set hunion_int (Eventually.of_forall fun _ => by positivity) (Eventually.of_forall hcov)
    _ = ∑ j ∈ Finset.range M, ∫ u in sh j, ‖u‖⁻¹ ^ (2 * m) :=
        integral_biUnion_finset (Finset.range M) (fun j _ => hsh_meas j) hsh_disj hsh_int
    _ ≤ ∑ j ∈ Finset.range M, (((2 : ℝ) ^ m * volume.real (Metric.ball (0 : Space m) 1) * r₀⁻¹ ^ m) * (1 / 2 : ℝ) ^ j) :=
        Finset.sum_le_sum hsh_bd
    _ = ((2 : ℝ) ^ m * volume.real (Metric.ball (0 : Space m) 1) * r₀⁻¹ ^ m) * ∑ j ∈ Finset.range M, (1 / 2 : ℝ) ^ j :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ ((2 : ℝ) ^ m * volume.real (Metric.ball (0 : Space m) 1) * r₀⁻¹ ^ m) * 2 :=
        mul_le_mul_of_nonneg_left hgeom (by positivity)
    _ = (2 * (2 : ℝ) ^ m * volume.real (Metric.ball (0 : Space m) 1)) * r₀⁻¹ ^ m := by ring

private lemma iteratedFDeriv_const_sub_eq {m : ℕ} {f : Space m → ℝ} {c : ℝ} (k : ℕ) (v : Space m)
    (hf : ContDiff ℝ (∞ : WithTop ℕ∞) f) :
    iteratedFDeriv ℝ (k + 1) (fun u => c - f u) v = -(iteratedFDeriv ℝ (k + 1) f v) := by
  have h1 : (fun u : Space m => c - f u) = (fun _ : Space m => c) - f := rfl
  rw [h1, iteratedFDeriv_sub_apply (x := v)
      (contDiffAt_const (c := c) (n := ((k + 1 : ℕ) : WithTop ℕ∞)))
      (hf.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)),
    iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k), Pi.zero_apply, zero_sub]

/-- Extracted helper 1: derivative bounds for `w j u = pderiv j φ u / gradSq φ u` at a point `v`. -/
private lemma osc_w_bounds_hd {m : ℕ} (c_in C_out : ℝ) (hcin : 0 < c_in) (hcc : c_in < C_out)
    (C_κ : ℕ → ℝ) (hCκ1 : ∀ k, 1 ≤ C_κ k)
    (hCκ : ∀ k (D : ℝ), 10 ≤ D → ∀ (v : Space m), ‖v‖ ≤ 3 → ‖iteratedFDeriv ℝ (k + 1) (kappaSmooth D) v‖ ≤ C_κ k)
    {D b' a' ρ R : ℝ} (hD : 100 ≤ D) (hR : 0 < R) (ha' : |a'| ≤ R) (hρ_hi : |ρ| ≤ C_out)
    (z' : Space m) {μ : Space m → ℝ} {v : Space m}
    (hv : ‖v‖ ≤ 5 / 2) (hμ_pos : 0 < μ v) (hμ_le9 : μ v ≤ 9)
    (hgrad_lo : (c_in / 100) * R * μ v ≤ |ρ| * ‖z' - a' • gradKappaD D v‖)
    (hgrad_hi : |ρ| * ‖z' - a' • gradKappaD D v‖ ≤ 10 * C_out * R * μ v) :
    let c_min := c_in / 100
    let C_p : ℕ → ℝ := fun k => max 1 (C_out * (9 ^ k * (10 + C_κ k)))
    let C_den : ℕ → ℝ := fun k =>
      max 1 ((m : ℝ) * (c_min ^ 2)⁻¹ * ∑ r ∈ Finset.range (k + 1), (k.choose r : ℝ) * C_p r * C_p (k - r))
    let C_w : ℕ → ℝ := fun k =>
      max 1 ((c_min ^ 2)⁻¹ * ∑ r ∈ Finset.range (k + 1), (k.choose r : ℝ) * C_p r * invC C_den (k - r))
    let φ : Space m → ℝ := fun u => ρ * (b' + inner ℝ z' u - a' * kappaSmooth D u)
    (0 < ∑ i : Fin m, (pderiv i φ v) ^ 2) ∧
    (∀ j : Fin m, ∀ k ≤ m,
      ‖iteratedFDeriv ℝ k (fun u => ((pderiv j φ u / (∑ i : Fin m, (pderiv i φ u) ^ 2) : ℝ) : ℂ)) v‖ ≤
        C_w k * R⁻¹ * (μ v)⁻¹ ^ (1 + k)) := by
  intro c_min C_p C_den C_w φ
  have hCout_pos : 0 < C_out := by linarith
  have hcmin_pos : 0 < c_min := by positivity
  have hCp1 : ∀ k, 1 ≤ C_p k := fun k => le_max_left _ _
  have hCden1 : ∀ k, 1 ≤ C_den k := fun k => le_max_left _ _
  have hφ_cd : ContDiff ℝ (∞ : WithTop ℕ∞) φ :=
    contDiff_const.mul ((contDiff_const.add (contDiff_const.inner ℝ contDiff_id)).sub
      (contDiff_const.mul (kappaSmooth_contDiff (by linarith))))
  have hgrad_vec : ∀ w : Space m, ‖w‖ < 4 → ∀ j : Fin m,
      pderiv j φ w = ρ * (z' j - a' * (gradKappaD D w) j) := by
    intro w hw j
    have hfd1 : HasFDerivAt (fun u : Space m => b' + inner ℝ z' u) (innerSL ℝ z') w := by
      have h := (hasFDerivAt_const b' w).add ((innerSL ℝ z').hasFDerivAt (x := w))
      rwa [zero_add] at h
    have hfd2 : HasFDerivAt (fun u : Space m => a' * kappaSmooth D u) (a' • innerSL ℝ (gradKappaD D w)) w :=
      (hasFDerivAt_kappaSmooth (by linarith) hw).const_mul a'
    have hfd : HasFDerivAt φ (ρ • (innerSL ℝ z' - a' • innerSL ℝ (gradKappaD D w))) w :=
      (hfd1.sub hfd2).const_mul ρ
    dsimp only [pderiv]
    rw [hfd.fderiv]
    simp only [smul_apply, sub_apply, innerSL_apply_apply, smul_eq_mul,
      EuclideanSpace.inner_single_right, conj_trivial, one_mul]
  have hgs_eq : ∑ i : Fin m, (pderiv i φ v) ^ 2 = (|ρ| * ‖z' - a' • gradKappaD D v‖) ^ 2 := by
    have h1 : ∀ i : Fin m, (pderiv i φ v) ^ 2 = ρ ^ 2 * ((z' - a' • gradKappaD D v) i) ^ 2 := by
      intro i; rw [hgrad_vec v (by linarith) i]; simp [PiLp.sub_apply, PiLp.smul_apply]; ring
    simp_rw [h1, ← Finset.mul_sum, ← EuclideanSpace.real_norm_sq_eq, mul_pow, sq_abs]
  have hα_pos : 0 < (c_min * R * μ v) ^ 2 := by positivity
  have hgs_ge : (c_min * R * μ v) ^ 2 ≤ ∑ i : Fin m, (pderiv i φ v) ^ 2 := by
    rw [hgs_eq]; exact pow_le_pow_left₀ (by positivity) hgrad_lo 2
  refine ⟨lt_of_lt_of_le hα_pos hgs_ge, ?_⟩
  have hp_der : ∀ j : Fin m, ∀ k ≤ m,
      ‖iteratedFDeriv ℝ k (pderiv j φ) v‖ ≤ C_p k * R * μ v * (μ v)⁻¹ ^ k := by
    intro j k hk
    cases k with
    | zero =>
      rw [norm_iteratedFDeriv_zero, pow_zero, mul_one, Real.norm_eq_abs]
      have hcoord : |pderiv j φ v| ≤ |ρ| * ‖z' - a' • gradKappaD D v‖ := by
        rw [hgrad_vec v (by linarith) j, abs_mul]
        have h1 : |z' j - a' * (gradKappaD D v) j| ≤ ‖z' - a' • gradKappaD D v‖ := by
          have := PiLp.norm_apply_le (z' - a' • gradKappaD D v) j
          simpa [PiLp.sub_apply, PiLp.smul_apply] using this
        exact mul_le_mul_of_nonneg_left h1 (abs_nonneg ρ)
      refine hcoord.trans (hgrad_hi.trans ?_)
      have hCp0 : 10 * C_out ≤ C_p 0 := by
        dsimp only [C_p]; refine le_trans ?_ (le_max_right _ _)
        have := hCκ1 0; nlinarith [hCout_pos]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCp0 hR.le) hμ_pos.le
    | succ k' =>
      have heq_p : pderiv j φ =ᶠ[nhds v]
          fun u => ρ * z' j - (ρ * a') • pderiv j (kappaSmooth D) u := by
        filter_upwards [IsOpen.mem_nhds (isOpen_lt continuous_norm (continuous_const (y := (4 : ℝ))))
          (show ‖v‖ < 4 by linarith)] with u hu
        rw [hgrad_vec u hu j]
        have hpk : pderiv j (kappaSmooth D) u = (gradKappaD D u) j := by
          dsimp only [pderiv]; rw [(hasFDerivAt_kappaSmooth (by linarith) hu).fderiv]
          simp [innerSL_apply_apply, EuclideanSpace.inner_single_right]
        rw [hpk, smul_eq_mul]; ring
      rw [(heq_p.iteratedFDeriv ℝ (k' + 1)).eq_of_nhds]
      have hpk_cd : ContDiff ℝ (∞ : WithTop ℕ∞) (pderiv j (kappaSmooth D)) :=
        pderiv_contDiff j (kappaSmooth_contDiff (by linarith))
      have hsub_eq : iteratedFDeriv ℝ (k' + 1) (fun u => ρ * z' j - (ρ * a') • pderiv j (kappaSmooth D) u) v =
          -(iteratedFDeriv ℝ (k' + 1) (fun u => (ρ * a') • pderiv j (kappaSmooth D) u) v) :=
        iteratedFDeriv_const_sub_eq k' v ((contDiff_const (c := ρ * a')).smul hpk_cd)
      rw [hsub_eq, norm_neg,
        iteratedFDeriv_const_smul_apply' (hpk_cd.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)),
        norm_smul, Real.norm_eq_abs, abs_mul]
      have hpk_le : ‖iteratedFDeriv ℝ (k' + 1) (pderiv j (kappaSmooth D)) v‖ ≤ C_κ (k' + 1) :=
        (norm_iteratedFDeriv_pderiv_le j (kappaSmooth_contDiff (by linarith)) (k' + 1) v).trans
          (hCκ (k' + 1) D (by linarith) v (by linarith))
      have hprod : |ρ| * |a'| * ‖iteratedFDeriv ℝ (k' + 1) (pderiv j (kappaSmooth D)) v‖ ≤
          C_out * R * C_κ (k' + 1) :=
        mul_le_mul (mul_le_mul hρ_hi ha' (abs_nonneg a') hCout_pos.le) hpk_le (norm_nonneg _) (by positivity)
      have hμ_trick : 1 ≤ 9 ^ (k' + 1) * (μ v * (μ v)⁻¹ ^ (k' + 1)) := by
        have hpow_step : μ v * (μ v)⁻¹ ^ (k' + 1) = (μ v)⁻¹ ^ k' := by
          rw [pow_succ', ← mul_assoc, mul_inv_cancel₀ hμ_pos.ne', one_mul]
        rw [hpow_step, inv_pow, ← div_eq_mul_inv, one_le_div (pow_pos hμ_pos k')]
        calc (μ v) ^ k' ≤ 9 ^ k' := pow_le_pow_left₀ hμ_pos.le hμ_le9 k'
          _ ≤ 9 ^ (k' + 1) := pow_le_pow_right₀ (by norm_num) (Nat.le_succ k')
      have hCp_ge : C_out * C_κ (k' + 1) * 9 ^ (k' + 1) ≤ C_p (k' + 1) := by
        dsimp only [C_p]; refine le_trans ?_ (le_max_right _ _)
        have hnn : 0 ≤ C_out * 9 ^ (k' + 1) := by positivity
        nlinarith [hCκ1 (k' + 1)]
      calc |ρ| * |a'| * ‖iteratedFDeriv ℝ (k' + 1) (pderiv j (kappaSmooth D)) v‖
          ≤ (C_out * C_κ (k' + 1)) * R * 1 := by linarith
        _ ≤ (C_out * C_κ (k' + 1)) * R * (9 ^ (k' + 1) * (μ v * (μ v)⁻¹ ^ (k' + 1))) :=
            mul_le_mul_of_nonneg_left hμ_trick (by have := hCκ1 (k' + 1); positivity)
        _ = (C_out * C_κ (k' + 1) * 9 ^ (k' + 1)) * (R * μ v * (μ v)⁻¹ ^ (k' + 1)) := by ring
        _ ≤ C_p (k' + 1) * (R * μ v * (μ v)⁻¹ ^ (k' + 1)) :=
            mul_le_mul_of_nonneg_right hCp_ge (by positivity)
        _ = C_p (k' + 1) * R * μ v * (μ v)⁻¹ ^ (k' + 1) := by ring
  let gradSq : Space m → ℝ := fun u => ∑ i : Fin m, (pderiv i φ u) ^ 2
  have hgs_cd : ContDiff ℝ (∞ : WithTop ℕ∞) gradSq :=
    ContDiff.sum fun i _ => (pderiv_contDiff i hφ_cd).pow 2
  have hgs_der : ∀ k ≤ m, ‖iteratedFDeriv ℝ k gradSq v‖ ≤
      C_den k * (c_min * R * μ v) ^ 2 * (μ v)⁻¹ ^ k := by
    intro k hk
    have hsum_eq : iteratedFDeriv ℝ k gradSq v =
        ∑ i : Fin m, iteratedFDeriv ℝ k (fun u => pderiv i φ u * pderiv i φ u) v := by
      have hsq : gradSq = fun u => ∑ i : Fin m, pderiv i φ u * pderiv i φ u := by
        funext u; dsimp only [gradSq]; exact Finset.sum_congr rfl fun i _ => sq (pderiv i φ u)
      rw [hsq]
      simpa [Finset.sum_apply] using
        congrFun (iteratedFDeriv_sum (u := (Finset.univ : Finset (Fin m)))
          (fun i _ => ((pderiv_contDiff i hφ_cd).mul (pderiv_contDiff i hφ_cd)).of_le
            (WithTop.coe_le_coe.mpr le_top))) v
    rw [hsum_eq]
    refine (norm_sum_le _ _).trans ?_
    have hterm_i : ∀ i : Fin m,
        ‖iteratedFDeriv ℝ k (fun u => pderiv i φ u * pderiv i φ u) v‖ ≤
          (∑ r ∈ Finset.range (k + 1), (k.choose r : ℝ) * C_p r * C_p (k - r)) *
            (R * μ v) ^ 2 * (μ v)⁻¹ ^ k := by
      intro i
      refine (norm_iteratedFDeriv_mul_le (pderiv_contDiff i hφ_cd) (pderiv_contDiff i hφ_cd) v
        (WithTop.coe_le_coe.mpr le_top)).trans ?_
      have hterm_r : ∀ r ∈ Finset.range (k + 1),
          (k.choose r : ℝ) * ‖iteratedFDeriv ℝ r (pderiv i φ) v‖ * ‖iteratedFDeriv ℝ (k - r) (pderiv i φ) v‖ ≤
          ((k.choose r : ℝ) * C_p r * C_p (k - r)) * ((R * μ v) ^ 2 * (μ v)⁻¹ ^ k) := by
        intro r hr
        have hrk : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
        have h1 := hp_der i r (by omega)
        have h2 := hp_der i (k - r) (by omega)
        have hCp_nn : 0 ≤ C_p r := le_trans zero_le_one (hCp1 r)
        have hprod := mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
        have hpow : (μ v)⁻¹ ^ r * (μ v)⁻¹ ^ (k - r) = (μ v)⁻¹ ^ k := by rw [← pow_add, Nat.add_sub_of_le hrk]
        have hmul : (C_p r * R * μ v * (μ v)⁻¹ ^ r) * (C_p (k - r) * R * μ v * (μ v)⁻¹ ^ (k - r)) =
            (C_p r * C_p (k - r)) * ((R * μ v) ^ 2 * (μ v)⁻¹ ^ k) := by rw [← hpow]; ring
        rw [hmul] at hprod; rw [mul_assoc]
        have := mul_le_mul_of_nonneg_left hprod (Nat.cast_nonneg (k.choose r))
        linarith
      calc ∑ r ∈ Finset.range (k + 1),
            (k.choose r : ℝ) * ‖iteratedFDeriv ℝ r (pderiv i φ) v‖ * ‖iteratedFDeriv ℝ (k - r) (pderiv i φ) v‖ ≤
          ∑ r ∈ Finset.range (k + 1), ((k.choose r : ℝ) * C_p r * C_p (k - r)) * ((R * μ v) ^ 2 * (μ v)⁻¹ ^ k) :=
            Finset.sum_le_sum hterm_r
        _ = _ := by rw [← Finset.sum_mul]; ring
    calc ∑ i : Fin m, ‖iteratedFDeriv ℝ k (fun u => pderiv i φ u * pderiv i φ u) v‖
        ≤ ∑ _i : Fin m, (∑ r ∈ Finset.range (k + 1), (k.choose r : ℝ) * C_p r * C_p (k - r)) *
            (R * μ v) ^ 2 * (μ v)⁻¹ ^ k := Finset.sum_le_sum fun i _ => hterm_i i
      _ = ((m : ℝ) * (c_min ^ 2)⁻¹ * ∑ r ∈ Finset.range (k + 1), (k.choose r : ℝ) * C_p r * C_p (k - r)) *
            (c_min * R * μ v) ^ 2 * (μ v)⁻¹ ^ k := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [pow_ne_zero 2 hcmin_pos.ne']
      _ ≤ C_den k * (c_min * R * μ v) ^ 2 * (μ v)⁻¹ ^ k := by
          have hle : (m : ℝ) * (c_min ^ 2)⁻¹ * ∑ r ∈ Finset.range (k + 1), (k.choose r : ℝ) * C_p r * C_p (k - r) ≤
              C_den k := le_max_right _ _
          have hnn : 0 ≤ (c_min * R * μ v) ^ 2 * (μ v)⁻¹ ^ k := by positivity
          calc _ = ((m : ℝ) * (c_min ^ 2)⁻¹ * ∑ r ∈ Finset.range (k + 1), (k.choose r : ℝ) * C_p r * C_p (k - r)) *
                ((c_min * R * μ v) ^ 2 * (μ v)⁻¹ ^ k) := by ring
            _ ≤ C_den k * ((c_min * R * μ v) ^ 2 * (μ v)⁻¹ ^ k) := mul_le_mul_of_nonneg_right hle hnn
            _ = _ := by ring
  have hinv_der := norm_iteratedFDeriv_inv_at C_den hCden1 hα_pos (inv_pos.mpr hμ_pos) hgs_cd hgs_ge m hgs_der
  intro j k hk
  have hgs_pos_nhds : ∀ᶠ x in nhds v, 0 < gradSq x :=
    hgs_cd.continuous.continuousAt.eventually (IsOpen.mem_nhds isOpen_Ioi (lt_of_lt_of_le hα_pos hgs_ge))
  obtain ⟨rg, hrg_pos, hrg_sub⟩ := Metric.eventually_nhds_iff.mp hgs_pos_nhds
  let ηg : ContDiffBump v := ⟨rg / 4, rg / 2, by positivity, by linarith [hrg_pos]⟩
  let inv_loc : Space m → ℝ := fun x => ηg x * (gradSq x)⁻¹
  have hinvloc_cd : ContDiff ℝ (∞ : WithTop ℕ∞) inv_loc := by
    rw [contDiff_iff_contDiffAt]; intro x
    by_cases hx : dist x v < rg
    · exact ηg.contDiff.contDiffAt.mul (hgs_cd.contDiffAt.inv (hrg_sub hx).ne')
    · have hgt : rg / 2 < dist x v := lt_of_lt_of_le (half_lt_self hrg_pos) (not_lt.mp hx)
      have h0 : inv_loc =ᶠ[nhds x] 0 := by
        filter_upwards [IsOpen.mem_nhds (isOpen_lt (continuous_const (y := rg / 2))
          (continuous_id.dist continuous_const)) hgt] with y hy
        have hη0 : ηg y = 0 := by
          by_contra hne
          have hm' : y ∈ Function.support (ηg : Space m → ℝ) := hne
          rw [ηg.support_eq, Metric.mem_ball] at hm'
          have hhy : rg / 2 < dist y v := hy; have hhm : dist y v < rg / 2 := hm'; linarith
        simp [inv_loc, hη0]
      exact contDiffAt_const.congr_of_eventuallyEq h0
  have hinvloc_eq : inv_loc =ᶠ[nhds v] (fun x => (gradSq x)⁻¹) := by
    filter_upwards [Metric.ball_mem_nhds v (by positivity : 0 < rg / 4)] with x hx
    have h1 : ηg x = 1 := ηg.one_of_mem_closedBall (Metric.ball_subset_closedBall hx)
    simp [inv_loc, h1]
  have hw_eq : (fun u => ((pderiv j φ u / gradSq u : ℝ) : ℂ)) =ᶠ[nhds v]
      (fun u => Complex.ofRealLI (pderiv j φ u * inv_loc u)) :=
    hinvloc_eq.symm.mono fun u hu => by simp [div_eq_mul_inv, hu]
  rw [(hw_eq.iteratedFDeriv ℝ k).eq_of_nhds]
  change ‖iteratedFDeriv ℝ k (Complex.ofRealLI ∘ fun u => pderiv j φ u * inv_loc u) v‖ ≤ _
  rw [Complex.ofRealLI.norm_iteratedFDeriv_comp_left
      (((pderiv_contDiff j hφ_cd).mul hinvloc_cd).contDiffAt.of_le (WithTop.coe_le_coe.mpr (le_top : ((k : ℕ) : ℕ∞) ≤ ⊤)))
      le_rfl]
  refine (norm_iteratedFDeriv_mul_le (pderiv_contDiff j hφ_cd) hinvloc_cd v (WithTop.coe_le_coe.mpr le_top)).trans ?_
  have hterm_r : ∀ r ∈ Finset.range (k + 1),
      (k.choose r : ℝ) * ‖iteratedFDeriv ℝ r (pderiv j φ) v‖ * ‖iteratedFDeriv ℝ (k - r) inv_loc v‖ ≤
      ((k.choose r : ℝ) * C_p r * invC C_den (k - r)) * ((c_min ^ 2)⁻¹ * R⁻¹ * (μ v)⁻¹ ^ (1 + k)) := by
    intro r hr
    have hrk : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have h1 := hp_der j r (by omega)
    have h2 : ‖iteratedFDeriv ℝ (k - r) inv_loc v‖ ≤
        invC C_den (k - r) * ((c_min * R * μ v) ^ 2)⁻¹ * (μ v)⁻¹ ^ (k - r) := by
      rw [(hinvloc_eq.iteratedFDeriv ℝ (k - r)).eq_of_nhds]
      exact hinv_der (k - r) (by omega)
    have hCp_nn : 0 ≤ C_p r := le_trans zero_le_one (hCp1 r)
    have hprod := mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
    have hpow_alg : (R * μ v * (μ v)⁻¹ ^ r) * (((c_min * R * μ v) ^ 2)⁻¹ * (μ v)⁻¹ ^ (k - r)) =
        (c_min ^ 2)⁻¹ * R⁻¹ * (μ v)⁻¹ ^ (1 + k) := by
      have h1' : (μ v)⁻¹ ^ r * (μ v)⁻¹ ^ (k - r) = (μ v)⁻¹ ^ k := by rw [← pow_add, Nat.add_sub_of_le hrk]
      have hRne : R ≠ 0 := hR.ne'; have hμne : μ v ≠ 0 := hμ_pos.ne'; have hcne : c_min ≠ 0 := hcmin_pos.ne'
      calc (R * μ v * (μ v)⁻¹ ^ r) * (((c_min * R * μ v) ^ 2)⁻¹ * (μ v)⁻¹ ^ (k - r))
          = (R * μ v * ((c_min * R * μ v) ^ 2)⁻¹) * ((μ v)⁻¹ ^ r * (μ v)⁻¹ ^ (k - r)) := by ring
        _ = (R * μ v * ((c_min * R * μ v) ^ 2)⁻¹) * (μ v)⁻¹ ^ k := by rw [h1']
        _ = (c_min ^ 2)⁻¹ * R⁻¹ * (μ v)⁻¹ * (μ v)⁻¹ ^ k := by field_simp [hRne, hμne, hcne]
        _ = (c_min ^ 2)⁻¹ * R⁻¹ * (μ v)⁻¹ ^ (1 + k) := by rw [pow_add, pow_one]; ring
    have hmul : (C_p r * R * μ v * (μ v)⁻¹ ^ r) *
        (invC C_den (k - r) * ((c_min * R * μ v) ^ 2)⁻¹ * (μ v)⁻¹ ^ (k - r)) =
        (C_p r * invC C_den (k - r)) * ((c_min ^ 2)⁻¹ * R⁻¹ * (μ v)⁻¹ ^ (1 + k)) := by rw [← hpow_alg]; ring
    rw [hmul] at hprod; rw [mul_assoc]
    have := mul_le_mul_of_nonneg_left hprod (Nat.cast_nonneg (k.choose r)); linarith
  calc ∑ r ∈ Finset.range (k + 1),
        (k.choose r : ℝ) * ‖iteratedFDeriv ℝ r (pderiv j φ) v‖ * ‖iteratedFDeriv ℝ (k - r) inv_loc v‖ ≤
      ∑ r ∈ Finset.range (k + 1),
        ((k.choose r : ℝ) * C_p r * invC C_den (k - r)) * ((c_min ^ 2)⁻¹ * R⁻¹ * (μ v)⁻¹ ^ (1 + k)) :=
      Finset.sum_le_sum hterm_r
    _ = ((c_min ^ 2)⁻¹ * ∑ r ∈ Finset.range (k + 1), (k.choose r : ℝ) * C_p r * invC C_den (k - r)) *
          R⁻¹ * (μ v)⁻¹ ^ (1 + k) := by rw [← Finset.sum_mul]; ring
    _ ≤ C_w k * R⁻¹ * (μ v)⁻¹ ^ (1 + k) := by
        have hle : (c_min ^ 2)⁻¹ * ∑ r ∈ Finset.range (k + 1), (k.choose r : ℝ) * C_p r * invC C_den (k - r) ≤
            C_w k := le_max_right _ _
        have hnn : 0 ≤ R⁻¹ * (μ v)⁻¹ ^ (1 + k) := by positivity
        calc _ = ((c_min ^ 2)⁻¹ * ∑ r ∈ Finset.range (k + 1), (k.choose r : ℝ) * C_p r * invC C_den (k - r)) *
              (R⁻¹ * (μ v)⁻¹ ^ (1 + k)) := by ring
          _ ≤ C_w k * (R⁻¹ * (μ v)⁻¹ ^ (1 + k)) := mul_le_mul_of_nonneg_right hle hnn
          _ = _ := by ring

/-- Extracted helper 2: derivative bounds for `f v * (1 - η_std (r₀⁻¹ • (v - v₀)))` on `r₀ ≤ ‖v - v₀‖ ≤ 9`. -/
private lemma osc_cutoff_deriv_hd {m : ℕ}
    (η_std : ContDiffBump (0 : Space m)) (hη_rIn : η_std.rIn = 1) (hη_rOut : η_std.rOut = 2)
    (M_η : ℕ → ℝ) (hMη1 : ∀ k, 1 ≤ M_η k)
    (hMη : ∀ k (u : Space m), ‖iteratedFDeriv ℝ k (η_std : Space m → ℝ) u‖ ≤ M_η k)
    {f : Space m → ℂ} {A_F r₀ : ℝ} (hAF : 0 ≤ A_F) (hr0 : 0 < r₀) (v₀ v : Space m)
    (hf_cd : ContDiff ℝ (∞ : WithTop ℕ∞) f)
    (hf_der : ∀ k ≤ m + 1, ‖iteratedFDeriv ℝ k f v‖ ≤ A_F)
    (hge_r0 : r₀ ≤ ‖v - v₀‖) (hle9 : ‖v - v₀‖ ≤ 9) :
    let η : Space m → ℝ := fun u => η_std (r₀⁻¹ • (u - v₀))
    let C_g : ℕ → ℝ := fun k =>
      max 1 (∑ r ∈ Finset.range (k + 1), (k.choose r : ℝ) * 9 ^ r * (2 ^ (k - r) * (1 + M_η (k - r))))
    ∀ k ≤ m, ‖iteratedFDeriv ℝ k (fun u => f u * ((1 - η u : ℝ) : ℂ)) v‖ ≤ C_g k * A_F * ‖v - v₀‖⁻¹ ^ k := by
  intro η C_g k hk
  have hμ_pos : 0 < ‖v - v₀‖ := lt_of_lt_of_le hr0 hge_r0
  have hη_cd : ContDiff ℝ (∞ : WithTop ℕ∞) η :=
    η_std.contDiff.comp ((contDiff_const (c := r₀⁻¹)).smul (contDiff_id.sub contDiff_const))
  have h1η_der : ∀ j : ℕ, ‖iteratedFDeriv ℝ j (fun u => ((1 - η u : ℝ) : ℂ)) v‖ ≤
      2 ^ j * (1 + M_η j) * ‖v - v₀‖⁻¹ ^ j := by
    intro j
    change ‖iteratedFDeriv ℝ j (Complex.ofRealLI ∘ fun u => 1 - η u) v‖ ≤ _
    rw [Complex.ofRealLI.norm_iteratedFDeriv_comp_left
      ((contDiff_const.sub hη_cd).contDiffAt.of_le (WithTop.coe_le_coe.mpr (le_top : ((j : ℕ) : ℕ∞) ≤ ⊤)))
      le_rfl]
    cases j with
    | zero =>
      rw [norm_iteratedFDeriv_zero, pow_zero, pow_zero, one_mul, mul_one, Real.norm_eq_abs]
      have h0 : 0 ≤ η v := η_std.nonneg
      have h1 : η v ≤ 1 := η_std.le_one
      rw [abs_of_nonneg (by linarith)]; linarith [hMη1 0]
    | succ j' =>
      by_cases hfar : 2 * r₀ < ‖v - v₀‖
      · have hconst : (fun u => 1 - η u) =ᶠ[nhds v] (fun _ => (1 : ℝ)) := by
          filter_upwards [IsOpen.mem_nhds (isOpen_lt (continuous_const (y := 2 * r₀))
            (continuous_id.sub continuous_const).norm) hfar] with u hu
          have hη0 : η u = 0 := by
            by_contra hne
            have hm' : r₀⁻¹ • (u - v₀) ∈ Function.support (η_std : Space m → ℝ) := hne
            rw [η_std.support_eq, Metric.mem_ball, dist_zero_right, hη_rOut, norm_smul, Real.norm_eq_abs,
              abs_of_pos (inv_pos.mpr hr0), inv_mul_eq_div, div_lt_iff₀ hr0] at hm'
            have h3 : 2 * r₀ < ‖u - v₀‖ := hu
            linarith
          simp [hη0]
        rw [(hconst.iteratedFDeriv ℝ (j' + 1)).eq_of_nhds,
          iteratedFDeriv_const_of_ne (Nat.succ_ne_zero j'), Pi.zero_apply, norm_zero]
        have := hMη1 (j' + 1); positivity
      · push Not at hfar
        have hsub_eq : iteratedFDeriv ℝ (j' + 1) (fun u => 1 - η u) v = -(iteratedFDeriv ℝ (j' + 1) η v) :=
          iteratedFDeriv_const_sub_eq j' v hη_cd
        rw [hsub_eq, norm_neg]
        obtain ⟨L, hL_def⟩ : ∃ L : Space m →L[ℝ] Space m, L = r₀⁻¹ • ContinuousLinearMap.id ℝ (Space m) := ⟨_, rfl⟩
        have hη_shift : η = fun u => ((η_std : Space m → ℝ) ∘ L) (u - v₀) := by
          funext u; rw [hL_def]; rfl
        have hshift_eq : iteratedFDeriv ℝ (j' + 1) η v =
            iteratedFDeriv ℝ (j' + 1) ((η_std : Space m → ℝ) ∘ L) (v - v₀) := by
          rw [hη_shift]
          exact iteratedFDeriv_comp_sub (j' + 1) v₀ v
        have hηs : ContDiff ℝ (∞ : WithTop ℕ∞) (η_std : Space m → ℝ) := η_std.contDiff
        have hcomp_eq : iteratedFDeriv ℝ (j' + 1) ((η_std : Space m → ℝ) ∘ L) (v - v₀) =
            (iteratedFDeriv ℝ (j' + 1) (η_std : Space m → ℝ) (L (v - v₀))).compContinuousLinearMap (fun _ => L) :=
          L.iteratedFDeriv_comp_right hηs (v - v₀) (WithTop.coe_le_coe.mpr le_top)
        rw [hshift_eq, hcomp_eq]
        have hL_norm : ‖L‖ ≤ r₀⁻¹ := by
          rw [hL_def]
          refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hr0.le) fun x => ?_
          change ‖r₀⁻¹ • x‖ ≤ r₀⁻¹ * ‖x‖
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr0)]
        have hbd := ContinuousMultilinearMap.norm_compContinuousLinearMap_le
          (iteratedFDeriv ℝ (j' + 1) (η_std : Space m → ℝ) (L (v - v₀))) (fun _ : Fin (j' + 1) => L)
        have hprod : ∏ _i : Fin (j' + 1), ‖L‖ ≤ r₀⁻¹ ^ (j' + 1) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          exact pow_le_pow_left₀ (norm_nonneg _) hL_norm _
        have hr0_vs_μ : r₀⁻¹ ≤ 2 * ‖v - v₀‖⁻¹ := by
          rw [inv_eq_one_div, ← div_eq_mul_inv, div_le_div_iff₀ hr0 hμ_pos]; linarith
        have hr0_pow_le : r₀⁻¹ ^ (j' + 1) ≤ 2 ^ (j' + 1) * ‖v - v₀‖⁻¹ ^ (j' + 1) := by
          rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hr0_vs_μ _
        calc ‖(iteratedFDeriv ℝ (j' + 1) (η_std : Space m → ℝ) (L (v - v₀))).compContinuousLinearMap (fun _ => L)‖
            ≤ ‖iteratedFDeriv ℝ (j' + 1) (η_std : Space m → ℝ) (L (v - v₀))‖ * ∏ _i : Fin (j' + 1), ‖L‖ := hbd
          _ ≤ M_η (j' + 1) * (2 ^ (j' + 1) * ‖v - v₀‖⁻¹ ^ (j' + 1)) :=
              mul_le_mul (hMη (j' + 1) _) (hprod.trans hr0_pow_le) (by positivity) (le_trans zero_le_one (hMη1 _))
          _ ≤ 2 ^ (j' + 1) * (1 + M_η (j' + 1)) * ‖v - v₀‖⁻¹ ^ (j' + 1) := by
              have hnn : 0 ≤ 2 ^ (j' + 1) * ‖v - v₀‖⁻¹ ^ (j' + 1) := by positivity
              nlinarith
  refine (norm_iteratedFDeriv_mul_le hf_cd (Complex.ofRealLI.contDiff.comp (contDiff_const.sub hη_cd)) v
    (WithTop.coe_le_coe.mpr le_top)).trans ?_
  have hterm_r : ∀ r ∈ Finset.range (k + 1),
      (k.choose r : ℝ) * ‖iteratedFDeriv ℝ r f v‖ *
        ‖iteratedFDeriv ℝ (k - r) (fun u => ((1 - η u : ℝ) : ℂ)) v‖ ≤
      ((k.choose r : ℝ) * 9 ^ r * (2 ^ (k - r) * (1 + M_η (k - r)))) * (A_F * ‖v - v₀‖⁻¹ ^ k) := by
    intro r hr
    have hrk : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have hF_r : ‖iteratedFDeriv ℝ r f v‖ ≤ 9 ^ r * A_F * ‖v - v₀‖⁻¹ ^ r := by
      have h1 := hf_der r (by omega)
      have h9r : 1 ≤ 9 ^ r * ‖v - v₀‖⁻¹ ^ r := by
        rw [← mul_pow, ← div_eq_mul_inv]
        exact one_le_pow₀ ((one_le_div hμ_pos).mpr hle9)
      calc ‖iteratedFDeriv ℝ r f v‖ ≤ A_F * 1 := by linarith
        _ ≤ A_F * (9 ^ r * ‖v - v₀‖⁻¹ ^ r) := mul_le_mul_of_nonneg_left h9r hAF
        _ = _ := by ring
    have h2 := h1η_der (k - r)
    have hprod := mul_le_mul hF_r h2 (norm_nonneg _) (by positivity)
    have hpow : ‖v - v₀‖⁻¹ ^ r * ‖v - v₀‖⁻¹ ^ (k - r) = ‖v - v₀‖⁻¹ ^ k := by
      rw [← pow_add, Nat.add_sub_of_le hrk]
    have hmul : (9 ^ r * A_F * ‖v - v₀‖⁻¹ ^ r) * (2 ^ (k - r) * (1 + M_η (k - r)) * ‖v - v₀‖⁻¹ ^ (k - r)) =
        (9 ^ r * (2 ^ (k - r) * (1 + M_η (k - r)))) * (A_F * ‖v - v₀‖⁻¹ ^ k) := by rw [← hpow]; ring
    rw [hmul] at hprod; rw [mul_assoc]
    have := mul_le_mul_of_nonneg_left hprod (Nat.cast_nonneg (k.choose r)); linarith
  calc ∑ r ∈ Finset.range (k + 1),
        (k.choose r : ℝ) * ‖iteratedFDeriv ℝ r f v‖ *
          ‖iteratedFDeriv ℝ (k - r) (fun u => ((1 - η u : ℝ) : ℂ)) v‖ ≤
      ∑ r ∈ Finset.range (k + 1),
        ((k.choose r : ℝ) * 9 ^ r * (2 ^ (k - r) * (1 + M_η (k - r)))) * (A_F * ‖v - v₀‖⁻¹ ^ k) :=
      Finset.sum_le_sum hterm_r
    _ = (∑ r ∈ Finset.range (k + 1), (k.choose r : ℝ) * 9 ^ r * (2 ^ (k - r) * (1 + M_η (k - r)))) *
          (A_F * ‖v - v₀‖⁻¹ ^ k) := (Finset.sum_mul _ _ _).symm
    _ ≤ C_g k * (A_F * ‖v - v₀‖⁻¹ ^ k) := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    _ = C_g k * A_F * ‖v - v₀‖⁻¹ ^ k := by ring

set_option maxHeartbeats 600000 in
/-- **Main arbitrary-dimension oscillatory integral estimate (`eq:osc-II`, `d = m + 1 ≥ 4`)**:
for smooth `F(v, ρ)` supported in `‖v‖ ≤ 5 / 2`, `c_in ≤ |ρ| ≤ C_out` with derivative bounds `≤ A_F`
up to order `m + 1`, the oscillatory integral with spherical phase `ρ (b' + ⟨z', v⟩ - a' κ_D(v))`
decays as `C_osc * A_F * (1 + √(b'^2 + ‖z'‖^2 + a'^2))^{-m / 2}` uniformly for `D ≥ 100`! -/
private lemma osc_integral_bound_hd (m : ℕ) (hm : 3 ≤ m) (c_in C_out : ℝ)
    (hcin : 0 < c_in) (hcc : c_in < C_out) :
    ∃ C_osc : ℝ, 1 ≤ C_osc ∧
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
              F v ρ * ePhase (ρ * (b' + inner ℝ z' v - a' * kappaD D v))‖ ≤
            C_osc * A_F * (1 + Real.sqrt (b' ^ 2 + ‖z'‖ ^ 2 + a' ^ 2)) ^ (-((m : ℝ) / 2)) := by
  have hm1 : 1 ≤ m := by omega
  have hCout_pos : 0 < C_out := by linarith
  haveI : Nontrivial (Space m) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  choose C_κ hCκ1 hCκ using fun k => kappaSmooth_deriv_bound m k
  let η_std : ContDiffBump (0 : Space m) := ⟨1, 2, by norm_num, by norm_num⟩
  have hη_bd : ∀ k : ℕ, ∃ M : ℝ, 1 ≤ M ∧ ∀ u : Space m, ‖iteratedFDeriv ℝ k (η_std : Space m → ℝ) u‖ ≤ M := by
    intro k
    obtain ⟨M0, hM0⟩ := (isCompact_closedBall (0 : Space m) 2).exists_bound_of_continuousOn
      (η_std.contDiff.continuous_iteratedFDeriv (m := k) (WithTop.coe_le_coe.mpr le_top)).norm.continuousOn
    refine ⟨max 1 M0, le_max_left _ _, fun u => ?_⟩
    by_cases hu : ‖u‖ ≤ 2
    · have := hM0 u (by rw [Metric.mem_closedBall, dist_zero_right]; exact hu)
      rw [Real.norm_of_nonneg (norm_nonneg _)] at this
      exact this.trans (le_max_right _ _)
    · push Not at hu
      have hu' : (2 : ℝ) < ‖u‖ := hu
      have h0 : (η_std : Space m → ℝ) =ᶠ[nhds u] (fun _ => (0 : ℝ)) := by
        filter_upwards [IsOpen.mem_nhds (isOpen_lt (continuous_const (y := (2 : ℝ))) continuous_norm) hu'] with x hx
        by_contra hne
        have hm' : x ∈ Function.support (η_std : Space m → ℝ) := hne
        rw [η_std.support_eq, Metric.mem_ball, dist_zero_right] at hm'
        dsimp only [η_std] at hm'; linarith
      rw [(h0.iteratedFDeriv ℝ k).eq_of_nhds]
      have hzero : iteratedFDeriv ℝ k (fun _ : Space m => (0 : ℝ)) u = 0 := by
        cases k with
        | zero => ext v; simp
        | succ k' =>
          rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k'), Pi.zero_apply]
      rw [hzero, norm_zero]
      exact le_trans zero_le_one (le_max_left _ _)
  choose M_η hMη1 hMη using hη_bd
  let c_min : ℝ := c_in / 100
  let C_p : ℕ → ℝ := fun k => max 1 (C_out * (9 ^ k * (10 + C_κ k)))
  let C_den : ℕ → ℝ := fun k =>
    max 1 ((m : ℝ) * (c_min ^ 2)⁻¹ * ∑ r ∈ Finset.range (k + 1), (k.choose r : ℝ) * C_p r * C_p (k - r))
  let C_w : ℕ → ℝ := fun k =>
    max 1 ((c_min ^ 2)⁻¹ * ∑ r ∈ Finset.range (k + 1), (k.choose r : ℝ) * C_p r * invC C_den (k - r))
  let C_g : ℕ → ℝ := fun k =>
    max 1 (∑ r ∈ Finset.range (k + 1), (k.choose r : ℝ) * 9 ^ r * (2 ^ (k - r) * (1 + M_η (k - r))))
  have hCw1 : ∀ k, 1 ≤ C_w k := fun k => le_max_left _ _
  have hCg1 : ∀ k, 1 ≤ C_g k := fun k => le_max_left _ _
  obtain ⟨C_ibp, hCibp1, hIBP⟩ := osc_ibp_iter_hd (m := m) m C_g hCg1 C_w hCw1
  let vol1 : ℝ := volume.real (Metric.ball (0 : Space m) 1)
  let vol3 : ℝ := volume.real (Metric.ball (0 : Space m) 3)
  have hvol1_nn : 0 ≤ vol1 := ENNReal.toReal_nonneg
  have hvol3_nn : 0 ≤ vol3 := ENNReal.toReal_nonneg
  let C1 : ℝ := 2 * C_out * vol3 * (101 : ℝ) ^ ((m : ℝ) / 2)
  let C2b : ℝ := vol3 * (2 * C_out) * (10 / (2 * Real.pi)) ^ m * (2 : ℝ) ^ ((m : ℝ) / 2)
  let Cns : ℝ := 2 * C_out * vol3 * C_ibp m 0 * (2 : ℝ) ^ ((m : ℝ) / 2)
  let Cin : ℝ := 2 * C_out * ((2 : ℝ) ^ m * vol1) * (2 : ℝ) ^ ((m : ℝ) / 2)
  let Cout_st : ℝ := 2 * C_out * C_ibp m 0 * (2 * (2 : ℝ) ^ m * vol1) * (2 : ℝ) ^ ((m : ℝ) / 2)
  let C_osc : ℝ := max 1 (C1 + C2b + Cns + Cin + Cout_st)
  have hC1_nn : 0 ≤ C1 := by positivity
  have hC2b_nn : 0 ≤ C2b := by positivity
  have hCns_nn : 0 ≤ Cns := by have := hCibp1 m 0; positivity
  have hCin_nn : 0 ≤ Cin := by positivity
  have hCout_nn : 0 ≤ Cout_st := by have := hCibp1 m 0; positivity
  refine ⟨C_osc, le_max_left _ _, ?_⟩
  intro D hD b' a' z' F A_F hAF hF_cont hFv_cd hFρ_cd hF_supp hFv_der hFρ_der
  have hDpos : 0 < D := by linarith
  set R : ℝ := Real.sqrt (b' ^ 2 + ‖z'‖ ^ 2 + a' ^ 2)
  have hR_nn : 0 ≤ R := Real.sqrt_nonneg _
  have hR_sq : R ^ 2 = b' ^ 2 + ‖z'‖ ^ 2 + a' ^ 2 := Real.sq_sqrt (by positivity)
  have hz'_le : ‖z'‖ ≤ R := (sq_le_sq₀ (norm_nonneg _) hR_nn).mp (by rw [hR_sq]; linarith [sq_nonneg b', sq_nonneg a'])
  have ha'_le : |a'| ≤ R := (sq_le_sq₀ (abs_nonneg _) hR_nn).mp (by rw [sq_abs, hR_sq]; linarith [sq_nonneg b', sq_nonneg ‖z'‖])
  have hF_bd0 : ∀ v ρ, ‖F v ρ‖ ≤ A_F := fun v ρ => by
    have := hFv_der 0 (Nat.zero_le _) v ρ; rwa [norm_iteratedFDeriv_zero] at this
  have hF_cs_v : ∀ ρ, HasCompactSupport (fun v => F v ρ) := fun ρ =>
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Space m) (5 / 2)) fun v hv => by
      rw [Metric.mem_closedBall, dist_zero_right]; exact (hF_supp v ρ hv).1
  have hF_cs_ρ : ∀ v, HasCompactSupport (fun ρ => F v ρ) := fun v =>
    HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -C_out) (b := C_out)) fun ρ hρ =>
      abs_le.mp (hF_supp v ρ hρ).2.2
  have hF_tsupp_v : ∀ ρ, tsupport (fun v => F v ρ) ⊆ Metric.closedBall (0 : Space m) (5 / 2) := fun ρ =>
    closure_minimal (fun v hv => by rw [Metric.mem_closedBall, dist_zero_right]; exact (hF_supp v ρ hv).1)
      Metric.isClosed_closedBall
  have hswap_kap : (∫ ρ : ℝ, ∫ v : Space m, F v ρ * ePhase (ρ * (b' + inner ℝ z' v - a' * kappaD D v))) =
      ∫ ρ : ℝ, ∫ v : Space m, F v ρ * ePhase (ρ * (b' + inner ℝ z' v - a' * kappaSmooth D v)) := by
    refine integral_congr_ae (Eventually.of_forall fun ρ => integral_congr_ae (Eventually.of_forall fun v => ?_))
    by_cases h0 : F v ρ = 0
    · simp [h0]
    · have hv : ‖v‖ ≤ 5 / 2 := (hF_supp v ρ h0).1; dsimp only; rw [kappaSmooth_eq_kappaD D (by linarith)]
  rw [hswap_kap]
  have hprod_int_all : Integrable (fun p : Space m × ℝ =>
      F p.1 p.2 * ePhase (p.2 * (b' + inner ℝ z' p.1 - a' * kappaSmooth D p.1))) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    have hcont : Continuous (fun p : Space m × ℝ =>
        F p.1 p.2 * ePhase (p.2 * (b' + inner ℝ z' p.1 - a' * kappaSmooth D p.1))) :=
      hF_cont.mul (continuous_ePhase_o.comp (continuous_snd.mul
        ((continuous_const.add (continuous_const.inner continuous_fst)).sub
          (continuous_const.mul ((kappaSmooth_contDiff (by linarith)).continuous.comp continuous_fst)))))
    have hcs : HasCompactSupport (fun p : Space m × ℝ =>
        F p.1 p.2 * ePhase (p.2 * (b' + inner ℝ z' p.1 - a' * kappaSmooth D p.1))) :=
      HasCompactSupport.of_support_subset_isCompact
        ((isCompact_closedBall (0 : Space m) (5 / 2)).prod (isCompact_Icc (a := -C_out) (b := C_out)))
        fun p hp => by
          have hne : F p.1 p.2 ≠ 0 := left_ne_zero_of_mul hp
          exact ⟨by rw [Metric.mem_closedBall, dist_zero_right]; exact (hF_supp p.1 p.2 hne).1,
            abs_le.mp (hF_supp p.1 p.2 hne).2.2⟩
    exact hcont.integrable_of_hasCompactSupport hcs
  have hint_ρ_bound : ∀ B : ℝ, 0 ≤ B →
      (∀ ρ : ℝ, c_in ≤ |ρ| → |ρ| ≤ C_out →
        ‖∫ v : Space m, F v ρ * ePhase (ρ * (b' + inner ℝ z' v - a' * kappaSmooth D v))‖ ≤ B) →
      ‖∫ ρ : ℝ, ∫ v : Space m, F v ρ * ePhase (ρ * (b' + inner ℝ z' v - a' * kappaSmooth D v))‖ ≤
        2 * C_out * B := by
    intro B hB hinner
    have hout : ∀ ρ : ℝ, ρ ∉ Set.Icc (-C_out) C_out →
        (∫ v : Space m, F v ρ * ePhase (ρ * (b' + inner ℝ z' v - a' * kappaSmooth D v))) = 0 := by
      intro ρ hρ
      have h0 : ∀ v : Space m, F v ρ = 0 := fun v => by
        by_contra hne; exact hρ (abs_le.mp (hF_supp v ρ hne).2.2)
      simp [h0]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hout]
    refine (norm_integral_le_integral_norm _).trans ?_
    calc ∫ ρ in Set.Icc (-C_out) C_out,
          ‖∫ v : Space m, F v ρ * ePhase (ρ * (b' + inner ℝ z' v - a' * kappaSmooth D v))‖ ≤
        ∫ _ρ in Set.Icc (-C_out) C_out, B := by
          refine setIntegral_mono_on (hprod_int_all.integral_prod_right.norm).integrableOn
            (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
            measurableSet_Icc fun ρ hρ => ?_
          by_cases hlo : c_in ≤ |ρ|
          · exact hinner ρ hlo (abs_le.mpr hρ)
          · push Not at hlo
            have h0 : ∀ v : Space m, F v ρ = 0 := fun v => by by_contra hne; linarith [(hF_supp v ρ hne).2.1]
            simp [h0, hB]
      _ = 2 * C_out * B := by
          rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]; ring
  -- **CASE 1: `R ≤ 100`**
  by_cases hR100 : R ≤ 100
  · have hstep : ‖∫ ρ : ℝ, ∫ v : Space m, F v ρ * ePhase (ρ * (b' + inner ℝ z' v - a' * kappaSmooth D v))‖ ≤
        2 * C_out * (vol3 * A_F) := by
      refine hint_ρ_bound (vol3 * A_F) (by positivity) fun ρ _ _ => ?_
      have hout_v : ∀ v : Space m, v ∉ Metric.ball (0 : Space m) 3 →
          F v ρ * ePhase (ρ * (b' + inner ℝ z' v - a' * kappaSmooth D v)) = 0 := fun v hv => by
        have h0 : F v ρ = 0 := by by_contra hne; apply hv; rw [Metric.mem_ball, dist_zero_right]; linarith [(hF_supp v ρ hne).1]
        simp [h0]
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hout_v]
      refine (norm_integral_le_integral_norm _).trans ?_
      have hint_v : IntegrableOn (fun v : Space m =>
          ‖F v ρ * ePhase (ρ * (b' + inner ℝ z' v - a' * kappaSmooth D v))‖) (Metric.ball (0 : Space m) 3) volume :=
        (((hFv_cd ρ).continuous.mul (continuous_ePhase_o.comp (continuous_const.mul
          ((continuous_const.add (continuous_const.inner continuous_id)).sub
            (continuous_const.mul (kappaSmooth_contDiff (by linarith)).continuous))))).integrable_of_hasCompactSupport
          (hF_cs_v ρ).mul_right).norm.integrableOn
      calc ∫ v in Metric.ball (0 : Space m) 3, ‖F v ρ * ePhase (ρ * (b' + inner ℝ z' v - a' * kappaSmooth D v))‖
          ≤ ∫ _v in Metric.ball (0 : Space m) 3, A_F :=
            setIntegral_mono_on hint_v (integrableOn_const measure_ball_lt_top.ne) measurableSet_ball fun v _ => by
              rw [norm_mul, norm_ePhase_o, mul_one]; exact hF_bd0 v ρ
        _ = vol3 * A_F := by rw [setIntegral_const, smul_eq_mul]
    have h101 : (101 : ℝ) ^ (-((m : ℝ) / 2)) ≤ (1 + R) ^ (-((m : ℝ) / 2)) :=
      Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith)
        (show -((m : ℝ) / 2) ≤ 0 by linarith [show (0 : ℝ) ≤ (m : ℝ) from Nat.cast_nonneg m])
    have h101_inv : (1 : ℝ) = (101 : ℝ) ^ ((m : ℝ) / 2) * (101 : ℝ) ^ (-((m : ℝ) / 2)) := by
      rw [← Real.rpow_add (by norm_num), add_neg_cancel, Real.rpow_zero]
    calc _ ≤ 2 * C_out * (vol3 * A_F) := hstep
      _ = 2 * C_out * vol3 * A_F * ((101 : ℝ) ^ ((m : ℝ) / 2) * (101 : ℝ) ^ (-((m : ℝ) / 2))) := by
          rw [← h101_inv]; ring
      _ ≤ 2 * C_out * vol3 * A_F * ((101 : ℝ) ^ ((m : ℝ) / 2) * (1 + R) ^ (-((m : ℝ) / 2))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h101 (by positivity)) (by positivity)
      _ = C1 * A_F * (1 + R) ^ (-((m : ℝ) / 2)) := by dsimp only [C1]; ring
      _ ≤ C_osc * A_F * (1 + R) ^ (-((m : ℝ) / 2)) := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hAF) (Real.rpow_nonneg (by linarith) _)
          have : C1 ≤ C1 + C2b + Cns + Cin + Cout_st := by linarith
          exact this.trans (le_max_right _ _)
  push Not at hR100
  have hR_pos : 0 < R := by linarith
  have hR_to_1R : R ^ (-((m : ℝ) / 2)) ≤ (2 : ℝ) ^ ((m : ℝ) / 2) * (1 + R) ^ (-((m : ℝ) / 2)) := by
    have h1 : (2 * R) ^ (-((m : ℝ) / 2)) ≤ (1 + R) ^ (-((m : ℝ) / 2)) :=
      Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith)
        (show -((m : ℝ) / 2) ≤ 0 by linarith [show (0 : ℝ) ≤ (m : ℝ) from Nat.cast_nonneg m])
    rw [Real.mul_rpow (by norm_num) hR_pos.le] at h1
    have h2 : (2 : ℝ) ^ ((m : ℝ) / 2) * (2 : ℝ) ^ (-((m : ℝ) / 2)) = 1 := by
      rw [← Real.rpow_add (by norm_num), add_neg_cancel, Real.rpow_zero]
    calc R ^ (-((m : ℝ) / 2)) = (2 : ℝ) ^ ((m : ℝ) / 2) * ((2 : ℝ) ^ (-((m : ℝ) / 2)) * R ^ (-((m : ℝ) / 2))) := by
          rw [← mul_assoc, h2, one_mul]
      _ ≤ (2 : ℝ) ^ ((m : ℝ) / 2) * (1 + R) ^ (-((m : ℝ) / 2)) := mul_le_mul_of_nonneg_left h1 (by positivity)
  have hRm_le_half : R⁻¹ ^ m ≤ R ^ (-((m : ℝ) / 2)) := by
    rw [inv_pow, ← Real.rpow_natCast R m, ← Real.rpow_neg hR_pos.le]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith [show (0 : ℝ) ≤ (m : ℝ) from Nat.cast_nonneg m])
  -- **CASE 2b: `|a'| ≤ R / 100 ∧ ‖z'‖ ≤ R / 10`**
  by_cases hcase2b : |a'| ≤ R / 100 ∧ ‖z'‖ ≤ R / 10
  · rw [integral_integral_swap (f := fun ρ v => F v ρ * ePhase (ρ * (b' + inner ℝ z' v - a' * kappaSmooth D v)))
      hprod_int_all.swap]
    have hout_v : ∀ v : Space m, v ∉ Metric.ball (0 : Space m) 3 →
        (∫ ρ : ℝ, F v ρ * ePhase (ρ * (b' + inner ℝ z' v - a' * kappaSmooth D v))) = 0 := fun v hv => by
      have h0 : ∀ ρ : ℝ, F v ρ = 0 := fun ρ => by by_contra hne; apply hv; rw [Metric.mem_ball, dist_zero_right]; linarith [(hF_supp v ρ hne).1]
      simp [h0]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hout_v]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hv_bd : ∀ v ∈ Metric.ball (0 : Space m) 3,
        ‖∫ ρ : ℝ, F v ρ * ePhase (ρ * (b' + inner ℝ z' v - a' * kappaSmooth D v))‖ ≤
          (10 / (2 * Real.pi)) ^ m * R⁻¹ ^ m * (2 * C_out * A_F) := by
      intro v hv
      rw [Metric.mem_ball, dist_zero_right] at hv
      set c := b' + inner ℝ z' v - a' * kappaSmooth D v
      have hb_ge : R / 2 ≤ |b'| := by
        have h1 : ‖z'‖ ^ 2 ≤ R ^ 2 / 100 := by have := pow_le_pow_left₀ (norm_nonneg z') hcase2b.2 2; linarith
        have h2 : a' ^ 2 ≤ R ^ 2 / 10000 := by have := pow_le_pow_left₀ (abs_nonneg a') hcase2b.1 2; rw [sq_abs] at this; linarith
        exact (sq_le_sq₀ (by positivity) (abs_nonneg _)).mp (by rw [sq_abs]; nlinarith [hR_sq, h1, h2])
      have hkap_le : |kappaSmooth D v| ≤ 9 := by
        rw [kappaSmooth_eq_kappaD D (by linarith)]; dsimp only [kappaD]
        have h1 : ‖v‖ ^ 2 / D ^ 2 ≤ 9 / 10000 := by
          rw [div_le_div_iff₀ (pow_pos hDpos 2) (by norm_num)]
          have : ‖v‖ ^ 2 ≤ 9 := by nlinarith [hv, norm_nonneg v]
          have : (10000 : ℝ) ≤ D ^ 2 := by nlinarith
          nlinarith
        have hs0 : 0 ≤ Real.sqrt (1 - ‖v‖ ^ 2 / D ^ 2) := Real.sqrt_nonneg _
        have hs1 : Real.sqrt (1 - ‖v‖ ^ 2 / D ^ 2) ≤ 1 := Real.sqrt_le_one.mpr (by linarith [div_nonneg (sq_nonneg ‖v‖) (sq_nonneg D)])
        have hfac : 1 - Real.sqrt (1 - ‖v‖ ^ 2 / D ^ 2) ≤ ‖v‖ ^ 2 / D ^ 2 := by
          have hsq : 1 - (1 - ‖v‖ ^ 2 / D ^ 2) =
              (1 - Real.sqrt (1 - ‖v‖ ^ 2 / D ^ 2)) * (1 + Real.sqrt (1 - ‖v‖ ^ 2 / D ^ 2)) := by
            nlinarith [Real.sq_sqrt (show 0 ≤ 1 - ‖v‖ ^ 2 / D ^ 2 by linarith)]
          nlinarith
        rw [abs_of_nonneg (by nlinarith [pow_pos hDpos 2])]
        have hmul := mul_le_mul_of_nonneg_left hfac (show 0 ≤ D ^ 2 by positivity)
        rw [mul_div_cancel₀ _ (pow_ne_zero 2 hDpos.ne')] at hmul
        nlinarith [hv, norm_nonneg v]
      have hc_ge : R / 10 ≤ |c| := by
        have hzv : |inner ℝ z' v| ≤ 3 * (R / 10) :=
          (abs_real_inner_le_norm z' v).trans ((mul_le_mul hcase2b.2 hv.le (norm_nonneg v) (by positivity)).trans (by ring_nf; rfl))
        have hav : |a' * kappaSmooth D v| ≤ 9 * (R / 100) := by
          rw [abs_mul]; exact (mul_le_mul hcase2b.1 hkap_le (abs_nonneg _) (by positivity)).trans (by ring_nf; rfl)
        have htri : |b'| - |inner ℝ z' v - a' * kappaSmooth D v| ≤ |c| := by
          have := abs_sub_abs_le_abs_sub b' (-(inner ℝ z' v - a' * kappaSmooth D v))
          rw [sub_neg_eq_add, abs_neg] at this; simpa [c, add_sub_assoc] using this
        linarith [abs_sub (inner ℝ z' v) (a' * kappaSmooth D v)]
      have hc_ne : c ≠ 0 := fun h0 => by rw [h0, abs_zero] at hc_ge; linarith
      rw [integral_mul_ePhase_linear_1d m (hFρ_cd v) (hF_cs_ρ v) hc_ne, norm_mul, norm_pow, norm_neg, norm_inv]
      have hfac_le : ‖(2 * (Real.pi : ℂ) * Complex.I * (c : ℂ))‖⁻¹ ≤ (10 / (2 * Real.pi)) * R⁻¹ := by
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
          Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
        have hinv := inv_anti₀ (by positivity : 0 < 2 * Real.pi * (R / 10)) (mul_le_mul_of_nonneg_left hc_ge (by positivity))
        refine hinv.trans (le_of_eq ?_); field_simp [Real.pi_ne_zero, hR_pos.ne']
      have hint_iter : ‖∫ ρ : ℝ, iteratedDeriv m (fun r => F v r) ρ * ePhase (ρ * c)‖ ≤ 2 * C_out * A_F := by
        have hout_d : ∀ ρ : ℝ, ρ ∉ Set.Icc (-C_out) C_out →
            iteratedDeriv m (fun r => F v r) ρ * ePhase (ρ * c) = 0 := by
          intro ρ hρ
          have hopen : (fun r => F v r) =ᶠ[nhds ρ] (fun _ => (0 : ℂ)) := by
            have hgt : C_out < |ρ| := by
              rw [Set.mem_Icc, not_and_or, not_le, not_le] at hρ
              rcases hρ with h1 | h2
              · rw [abs_of_neg (by linarith)]; linarith
              · rw [abs_of_pos (by linarith)]; linarith
            filter_upwards [IsOpen.mem_nhds (isOpen_lt (continuous_const (y := C_out)) continuous_abs) hgt] with r hr
            by_contra hne; linarith [(hF_supp v r hne).2.2]
          have hd0 : iteratedDeriv m (fun r => F v r) ρ = 0 := by
            have h1 := (hopen.iteratedDeriv m).eq_of_nhds
            simpa [iteratedDeriv_const_zero] using h1
          rw [hd0, zero_mul]
        rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hout_d]
        refine (norm_integral_le_integral_norm _).trans ?_
        have hcont_d : Continuous (fun ρ : ℝ => ‖iteratedDeriv m (fun r => F v r) ρ * ePhase (ρ * c)‖) :=
          (((hFρ_cd v).continuous_iteratedDeriv m (WithTop.coe_le_coe.mpr le_top)).mul
            (continuous_ePhase_o.comp (continuous_id.mul continuous_const))).norm
        calc ∫ ρ in Set.Icc (-C_out) C_out, ‖iteratedDeriv m (fun r => F v r) ρ * ePhase (ρ * c)‖
            ≤ ∫ _ρ in Set.Icc (-C_out) C_out, A_F :=
              setIntegral_mono_on hcont_d.integrableOn_Icc
                (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)) measurableSet_Icc
                fun ρ _ => by rw [norm_mul, norm_ePhase_o, mul_one]; exact hFρ_der m (by omega) v ρ
          _ = 2 * C_out * A_F := by
              rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]; ring
      exact mul_le_mul (by rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hfac_le m) hint_iter (norm_nonneg _) (by positivity)
    calc ∫ v in Metric.ball (0 : Space m) 3, ‖∫ ρ : ℝ, F v ρ * ePhase (ρ * (b' + inner ℝ z' v - a' * kappaSmooth D v))‖
        ≤ ∫ _v in Metric.ball (0 : Space m) 3, ((10 / (2 * Real.pi)) ^ m * R⁻¹ ^ m * (2 * C_out * A_F)) :=
          setIntegral_mono_on (hprod_int_all.integral_prod_left.norm).integrableOn
            (integrableOn_const measure_ball_lt_top.ne) measurableSet_ball hv_bd
      _ = vol3 * (2 * C_out) * (10 / (2 * Real.pi)) ^ m * A_F * R⁻¹ ^ m := by rw [setIntegral_const, smul_eq_mul]; ring
      _ ≤ vol3 * (2 * C_out) * (10 / (2 * Real.pi)) ^ m * A_F * ((2 : ℝ) ^ ((m : ℝ) / 2) * (1 + R) ^ (-((m : ℝ) / 2))) :=
          mul_le_mul_of_nonneg_left (hRm_le_half.trans hR_to_1R) (by positivity)
      _ = C2b * A_F * (1 + R) ^ (-((m : ℝ) / 2)) := by dsimp only [C2b]; ring
      _ ≤ C_osc * A_F * (1 + R) ^ (-((m : ℝ) / 2)) := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hAF) (Real.rpow_nonneg (by linarith) _)
          have : C2b ≤ C1 + C2b + Cns + Cin + Cout_st := by linarith
          exact this.trans (le_max_right _ _)
  have hgk_le4 : ∀ v : Space m, ‖v‖ ≤ 3 → ‖gradKappaD D v‖ ≤ 4 := by
    intro v hv; dsimp only [gradKappaD]; rw [norm_smul, Real.norm_eq_abs]
    have hv2 : ‖v‖ ^ 2 / D ^ 2 ≤ 9 / 10000 := by
      rw [div_le_div_iff₀ (pow_pos hDpos 2) (by norm_num)]
      have : ‖v‖ ^ 2 ≤ 9 := by nlinarith [norm_nonneg v]
      have : (10000 : ℝ) ≤ D ^ 2 := by nlinarith
      nlinarith
    have hs : 3 / 4 ≤ Real.sqrt (1 - ‖v‖ ^ 2 / D ^ 2) := (Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
    have hinv : |(Real.sqrt (1 - ‖v‖ ^ 2 / D ^ 2))⁻¹| ≤ 4 / 3 := by
      rw [abs_of_pos (inv_pos.mpr (by linarith)), inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    exact (mul_le_mul hinv hv (norm_nonneg v) (by norm_num)).trans (by norm_num)
  -- **CASE 2a/3a (Non-stationary in `v`)**
  by_cases hns : |a'| ≤ R / 100 ∨ 6 * |a'| ≤ ‖z'‖
  · have hstep : ‖∫ ρ : ℝ, ∫ v : Space m, F v ρ * ePhase (ρ * (b' + inner ℝ z' v - a' * kappaSmooth D v))‖ ≤
        2 * C_out * (vol3 * C_ibp m 0 * A_F * R⁻¹ ^ m) := by
      refine hint_ρ_bound (vol3 * C_ibp m 0 * A_F * R⁻¹ ^ m) (by have := hCibp1 m 0; positivity) fun ρ hρ_lo hρ_hi => ?_
      let φ : Space m → ℝ := fun u => ρ * (b' + inner ℝ z' u - a' * kappaSmooth D u)
      have hφ_cd : ContDiff ℝ (∞ : WithTop ℕ∞) φ :=
        contDiff_const.mul ((contDiff_const.add (contDiff_const.inner ℝ contDiff_id)).sub
          (contDiff_const.mul (kappaSmooth_contDiff (by linarith))))
      have hwb : ∀ v ∈ tsupport (fun u => F u ρ),
          (0 < ∑ i : Fin m, (pderiv i φ v) ^ 2) ∧
          (∀ j : Fin m, ∀ k ≤ m,
            ‖iteratedFDeriv ℝ k (fun u => ((pderiv j φ u / (∑ i : Fin m, (pderiv i φ u) ^ 2) : ℝ) : ℂ)) v‖ ≤
              C_w k * R⁻¹ * (1 : ℝ)⁻¹ ^ (1 + k)) := by
        intro v hv
        have hv52 : ‖v‖ ≤ 5 / 2 := by have := hF_tsupp_v ρ hv; rwa [Metric.mem_closedBall, dist_zero_right] at this
        have hgk := hgk_le4 v (by linarith)
        have hlo_vec : R / 100 ≤ ‖z' - a' • gradKappaD D v‖ := by
          have hrev : ‖z'‖ - |a'| * ‖gradKappaD D v‖ ≤ ‖z' - a' • gradKappaD D v‖ := by
            have h1 := norm_sub_norm_le z' (a' • gradKappaD D v); rwa [norm_smul, Real.norm_eq_abs] at h1
          rcases hns with ha_sm | hz_big
          · have hz_gt : R / 10 < ‖z'‖ := by by_contra hle; push Not at hle; exact hcase2b ⟨ha_sm, hle⟩
            have h4 : |a'| * ‖gradKappaD D v‖ ≤ 4 * (R / 100) :=
              (mul_le_mul ha_sm hgk (norm_nonneg _) (by positivity)).trans (by ring_nf; rfl)
            linarith
          · by_cases ha_gt : R / 100 < |a'|
            · have h4 : |a'| * ‖gradKappaD D v‖ ≤ 4 * |a'| :=
                (mul_le_mul_of_nonneg_left hgk (abs_nonneg a')).trans (by ring_nf; rfl)
              linarith
            · push Not at ha_gt
              have hz_gt : R / 10 < ‖z'‖ := by by_contra hle; push Not at hle; exact hcase2b ⟨ha_gt, hle⟩
              have h4 : |a'| * ‖gradKappaD D v‖ ≤ 4 * (R / 100) :=
                (mul_le_mul ha_gt hgk (norm_nonneg _) (by positivity)).trans (by ring_nf; rfl)
              linarith
        have hhi_vec : ‖z' - a' • gradKappaD D v‖ ≤ 10 * R := by
          have h1 : ‖z' - a' • gradKappaD D v‖ ≤ ‖z'‖ + |a'| * ‖gradKappaD D v‖ := by
            calc ‖z' - a' • gradKappaD D v‖ ≤ ‖z'‖ + ‖a' • gradKappaD D v‖ := norm_sub_le _ _
              _ = ‖z'‖ + |a'| * ‖gradKappaD D v‖ := by rw [norm_smul, Real.norm_eq_abs]
          have h4 : |a'| * ‖gradKappaD D v‖ ≤ 4 * R :=
            (mul_le_mul ha'_le hgk (norm_nonneg _) hR_nn).trans (by ring_nf; rfl)
          linarith
        exact osc_w_bounds_hd c_in C_out hcin hcc C_κ hCκ1 hCκ hD hR_pos ha'_le hρ_hi z' (μ := fun _ => 1)
          hv52 zero_lt_one (by norm_num)
          (by rw [mul_one]; have := mul_le_mul hρ_lo hlo_vec (by positivity) (by positivity); linarith)
          (by rw [mul_one]; have := mul_le_mul hρ_hi hhi_vec (norm_nonneg _) hCout_pos.le; linarith)
      obtain ⟨gm, hgm_cd, hgm_tsupp, hgm_int, hgm_bd⟩ :=
        hIBP (fun v => F v ρ) φ (fun _ => 1) A_F R hAF hR_pos (hFv_cd ρ) (hF_cs_v ρ) hφ_cd
          (fun v hv => (hwb v hv).1) (fun _ _ => zero_lt_one)
          (fun k hk v _ => by rw [inv_one, one_pow, mul_one]; exact (hFv_der k (by omega) v ρ).trans (le_mul_of_one_le_left hAF (hCg1 k)))
          (fun j k hk v hv => (hwb v hv).2 j k hk)
      rw [hgm_int]
      have hout_gm : ∀ v : Space m, v ∉ Metric.ball (0 : Space m) 3 → gm v * ePhase (φ v) = 0 := fun v hv => by
        have h0 : gm v = 0 := image_eq_zero_of_notMem_tsupport fun hmem => by
          apply hv; have h52 := hF_tsupp_v ρ (hgm_tsupp hmem)
          rw [Metric.mem_closedBall, dist_zero_right] at h52; rw [Metric.mem_ball, dist_zero_right]; linarith
        simp [h0]
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hout_gm]
      refine (norm_integral_le_integral_norm _).trans ?_
      have hgm_cs : HasCompactSupport gm := (hF_cs_v ρ).of_isClosed_subset (isClosed_tsupport _) hgm_tsupp
      have hint_gm : IntegrableOn (fun v : Space m => ‖gm v * ePhase (φ v)‖) (Metric.ball (0 : Space m) 3) volume :=
        ((hgm_cd.continuous.mul (continuous_ePhase_o.comp hφ_cd.continuous)).integrable_of_hasCompactSupport
          hgm_cs.mul_right).norm.integrableOn
      calc ∫ v in Metric.ball (0 : Space m) 3, ‖gm v * ePhase (φ v)‖
          ≤ ∫ _v in Metric.ball (0 : Space m) 3, (C_ibp m 0 * A_F * R⁻¹ ^ m) := by
            refine setIntegral_mono_on hint_gm (integrableOn_const measure_ball_lt_top.ne) measurableSet_ball fun v _ => ?_
            rw [norm_mul, norm_ePhase_o, mul_one]
            by_cases hmem : v ∈ tsupport (fun u => F u ρ)
            · simpa using hgm_bd v hmem
            · have h0 : gm v = 0 := image_eq_zero_of_notMem_tsupport fun hm' => hmem (hgm_tsupp hm')
              rw [h0, norm_zero]; have := hCibp1 m 0; positivity
        _ = vol3 * C_ibp m 0 * A_F * R⁻¹ ^ m := by rw [setIntegral_const, smul_eq_mul]; ring
    calc _ ≤ 2 * C_out * (vol3 * C_ibp m 0 * A_F * R⁻¹ ^ m) := hstep
      _ ≤ 2 * C_out * (vol3 * C_ibp m 0 * A_F * ((2 : ℝ) ^ ((m : ℝ) / 2) * (1 + R) ^ (-((m : ℝ) / 2)))) := by
          have := hCibp1 m 0; have hfac := hRm_le_half.trans hR_to_1R
          nlinarith [mul_nonneg (show 0 ≤ 2 * C_out * vol3 * C_ibp m 0 * A_F by positivity) (sub_nonneg.mpr hfac)]
      _ = Cns * A_F * (1 + R) ^ (-((m : ℝ) / 2)) := by dsimp only [Cns]; ring
      _ ≤ C_osc * A_F * (1 + R) ^ (-((m : ℝ) / 2)) := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hAF) (Real.rpow_nonneg (by linarith) _)
          have : Cns ≤ C1 + C2b + Cns + Cin + Cout_st := by linarith
          exact this.trans (le_max_right _ _)
  -- **CASE 3b (Stationary in `v`)**
  push Not at hns
  rcases hns with ⟨ha_gt, hz_lt⟩
  have ha_ne : a' ≠ 0 := fun h0 => by rw [h0, abs_zero] at ha_gt; linarith
  let v₀ : Space m := critKappaD D (a'⁻¹ • z')
  have hv0_lt6 : ‖v₀‖ < 6 := by
    dsimp only [v₀, critKappaD]
    have hA1 : 1 ≤ Real.sqrt (1 + ‖a'⁻¹ • z'‖ ^ 2 / D ^ 2) :=
      Real.one_le_sqrt.mpr (by linarith [div_nonneg (sq_nonneg ‖a'⁻¹ • z'‖) (sq_nonneg D)])
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (by linarith))]
    have hinv1 : (Real.sqrt (1 + ‖a'⁻¹ • z'‖ ^ 2 / D ^ 2))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hA1
    have hw_lt : ‖a'⁻¹ • z'‖ < 6 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, inv_mul_eq_div, div_lt_iff₀ (by linarith)]; linarith
    calc _ ≤ 1 * ‖a'⁻¹ • z'‖ := mul_le_mul_of_nonneg_right hinv1 (norm_nonneg _)
      _ < 6 := by linarith
  let r₀ : ℝ := R ^ (-(1 / 2 : ℝ))
  have hr0_pos : 0 < r₀ := Real.rpow_pos_of_pos hR_pos _
  have hr0_lt1 : r₀ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by norm_num)
  have hr0_inv_pow : r₀⁻¹ ^ m = R ^ ((m : ℝ) / 2) := by
    dsimp only [r₀]; rw [← Real.rpow_neg hR_pos.le, neg_neg, ← Real.rpow_natCast, ← Real.rpow_mul hR_pos.le]; congr 1; ring
  have hr0_pow : r₀ ^ m = R ^ (-((m : ℝ) / 2)) := by
    dsimp only [r₀]; rw [← Real.rpow_natCast, ← Real.rpow_mul hR_pos.le]; congr 1; ring
  have hRm_r0m : R⁻¹ ^ m * r₀⁻¹ ^ m = R ^ (-((m : ℝ) / 2)) := by
    rw [hr0_inv_pow, inv_pow, ← Real.rpow_natCast R m, ← Real.rpow_neg hR_pos.le, ← Real.rpow_add hR_pos]; congr 1; ring
  let η : Space m → ℝ := fun v => η_std (r₀⁻¹ • (v - v₀))
  have hη_cd : ContDiff ℝ (∞ : WithTop ℕ∞) η :=
    η_std.contDiff.comp ((contDiff_const (c := r₀⁻¹)).smul (contDiff_id.sub contDiff_const))
  have hstep : ‖∫ ρ : ℝ, ∫ v : Space m, F v ρ * ePhase (ρ * (b' + inner ℝ z' v - a' * kappaSmooth D v))‖ ≤
      2 * C_out * (((2 : ℝ) ^ m * vol1 + C_ibp m 0 * (2 * (2 : ℝ) ^ m * vol1)) * A_F * R ^ (-((m : ℝ) / 2))) := by
    refine hint_ρ_bound _ (by have := hCibp1 m 0; positivity) fun ρ hρ_lo hρ_hi => ?_
    let φ : Space m → ℝ := fun u => ρ * (b' + inner ℝ z' u - a' * kappaSmooth D u)
    have hφ_cd : ContDiff ℝ (∞ : WithTop ℕ∞) φ :=
      contDiff_const.mul ((contDiff_const.add (contDiff_const.inner ℝ contDiff_id)).sub
        (contDiff_const.mul (kappaSmooth_contDiff (by linarith))))
    let g_in : Space m → ℂ := fun v => F v ρ * (η v : ℂ)
    let g_out : Space m → ℂ := fun v => F v ρ * ((1 - η v : ℝ) : ℂ)
    have hsplit : (fun v : Space m => F v ρ * ePhase (φ v)) =
        fun v => g_in v * ePhase (φ v) + g_out v * ePhase (φ v) := by
      funext v; dsimp only [g_in, g_out]; push_cast; ring
    have hgin_cd : ContDiff ℝ (∞ : WithTop ℕ∞) g_in := (hFv_cd ρ).mul (Complex.ofRealLI.contDiff.comp hη_cd)
    have hgout_cd : ContDiff ℝ (∞ : WithTop ℕ∞) g_out :=
      (hFv_cd ρ).mul (Complex.ofRealLI.contDiff.comp (contDiff_const.sub hη_cd))
    have hgin_cs : HasCompactSupport g_in := (hF_cs_v ρ).mul_right
    have hgout_cs : HasCompactSupport g_out := (hF_cs_v ρ).mul_right
    have hgin_int : Integrable (fun v => g_in v * ePhase (φ v)) volume :=
      (hgin_cd.continuous.mul (continuous_ePhase_o.comp hφ_cd.continuous)).integrable_of_hasCompactSupport hgin_cs.mul_right
    have hgout_int : Integrable (fun v => g_out v * ePhase (φ v)) volume :=
      (hgout_cd.continuous.mul (continuous_ePhase_o.comp hφ_cd.continuous)).integrable_of_hasCompactSupport hgout_cs.mul_right
    rw [hsplit, integral_add hgin_int hgout_int]
    have hin_bd : ‖∫ v : Space m, g_in v * ePhase (φ v)‖ ≤ ((2 : ℝ) ^ m * vol1) * A_F * R ^ (-((m : ℝ) / 2)) := by
      have hout_in : ∀ v : Space m, v ∉ Metric.ball v₀ (2 * r₀) → g_in v * ePhase (φ v) = 0 := by
        intro v hv
        have hη0 : η v = 0 := by
          by_contra hne
          have hm' : r₀⁻¹ • (v - v₀) ∈ Function.support (η_std : Space m → ℝ) := hne
          rw [η_std.support_eq, Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
            abs_of_pos (inv_pos.mpr hr0_pos), inv_mul_eq_div, div_lt_iff₀ hr0_pos] at hm'
          apply hv; rw [Metric.mem_ball, dist_eq_norm]; dsimp only [η_std] at hm'; linarith
        simp [g_in, hη0]
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hout_in]
      refine (norm_integral_le_integral_norm _).trans ?_
      have hvol_in : volume.real (Metric.ball v₀ (2 * r₀)) = (2 * r₀) ^ m * vol1 := by
        unfold Measure.real vol1
        rw [Measure.addHaar_ball (volume : Measure (Space m)) (x := v₀) (r := 2 * r₀) (by positivity)]
        simp only [finrank_euclideanSpace_fin, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity : 0 ≤ (2 * r₀) ^ m)]
        rfl
      calc ∫ v in Metric.ball v₀ (2 * r₀), ‖g_in v * ePhase (φ v)‖
          ≤ ∫ _v in Metric.ball v₀ (2 * r₀), A_F :=
            setIntegral_mono_on hgin_int.norm.integrableOn (integrableOn_const measure_ball_lt_top.ne)
              measurableSet_ball fun v _ => by
                rw [norm_mul, norm_ePhase_o, mul_one]
                dsimp only [g_in]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg η_std.nonneg]
                exact (mul_le_of_le_one_right (norm_nonneg _) η_std.le_one).trans (hF_bd0 v ρ)
        _ = ((2 * r₀) ^ m * vol1) * A_F := by rw [setIntegral_const, smul_eq_mul, hvol_in]
        _ = ((2 : ℝ) ^ m * vol1) * A_F * R ^ (-((m : ℝ) / 2)) := by rw [mul_pow, hr0_pow]; ring
    have hgout_tsupp_props : ∀ v ∈ tsupport g_out, ‖v‖ ≤ 5 / 2 ∧ r₀ ≤ ‖v - v₀‖ ∧ ‖v - v₀‖ ≤ 9 := by
      intro v hv
      have hv52 : ‖v‖ ≤ 5 / 2 := by
        have hsub : tsupport g_out ⊆ tsupport (fun u => F u ρ) :=
          closure_minimal (fun u hu => subset_tsupport _ (left_ne_zero_of_mul hu)) (isClosed_tsupport _)
        have := hF_tsupp_v ρ (hsub hv); rwa [Metric.mem_closedBall, dist_zero_right] at this
      have hge_r0 : r₀ ≤ ‖v - v₀‖ := by
        by_contra hlt; push Not at hlt
        have h0 : g_out =ᶠ[nhds v] 0 := by
          filter_upwards [IsOpen.mem_nhds (isOpen_lt (continuous_id.sub continuous_const).norm
            (continuous_const (y := r₀))) hlt] with u hu
          have hη1 : η u = 1 := η_std.one_of_mem_closedBall (by
            rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
              abs_of_pos (inv_pos.mpr hr0_pos), inv_mul_eq_div, div_le_iff₀ hr0_pos]
            have hu' : ‖u - v₀‖ < r₀ := hu
            dsimp only [η_std]; linarith)
          simp [g_out, hη1]
        have hmem_compl : v ∉ tsupport g_out := by rw [notMem_tsupport_iff_eventuallyEq]; exact h0
        exact hmem_compl hv
      exact ⟨hv52, hge_r0, (norm_sub_le v v₀).trans (by linarith)⟩
    have hwb : ∀ v ∈ tsupport g_out,
        (0 < ∑ i : Fin m, (pderiv i φ v) ^ 2) ∧
        (∀ j : Fin m, ∀ k ≤ m,
          ‖iteratedFDeriv ℝ k (fun u => ((pderiv j φ u / (∑ i : Fin m, (pderiv i φ u) ^ 2) : ℝ) : ℂ)) v‖ ≤
            C_w k * R⁻¹ * ‖v - v₀‖⁻¹ ^ (1 + k)) := by
      intro v hv
      obtain ⟨hv52, hge_r0, hle9⟩ := hgout_tsupp_props v hv
      have hlo := norm_phase_grad_ge hDpos ha_ne z' v (by linarith)
      have hhi : ‖z' - a' • gradKappaD D v‖ ≤ 8 * R * ‖v - v₀‖ := by
        have hcrit : a' • gradKappaD D v₀ = z' := by
          dsimp only [v₀]; rw [gradKappaD_critKappaD hDpos, smul_smul, mul_inv_cancel₀ ha_ne, one_smul]
        have heq : z' - a' • gradKappaD D v = -(a' • (gradKappaD D v - gradKappaD D v₀)) := by
          rw [← hcrit, smul_sub, neg_sub]
        rw [heq, norm_neg, norm_smul, Real.norm_eq_abs]
        have hlip := gradKappaD_lipschitz_hd hD (u := v) (w := v₀) (by linarith) hv0_lt6.le
        have hprod := mul_le_mul ha'_le hlip (norm_nonneg _) hR_nn; linarith
      exact osc_w_bounds_hd c_in C_out hcin hcc C_κ hCκ1 hCκ hD hR_pos ha'_le hρ_hi z' (μ := fun u => ‖u - v₀‖)
        hv52 (lt_of_lt_of_le hr0_pos hge_r0) hle9
        (by
          have h1 : (R / 100) * ‖v - v₀‖ ≤ ‖z' - a' • gradKappaD D v‖ :=
            (mul_le_mul_of_nonneg_right ha_gt.le (norm_nonneg _)).trans hlo
          have h2 := mul_le_mul hρ_lo h1 (by positivity) (by positivity); linarith)
        (by
          have h2 : |ρ| * ‖z' - a' • gradKappaD D v‖ ≤ 8 * (C_out * R * ‖v - v₀‖) := by
            have := mul_le_mul hρ_hi hhi (norm_nonneg _) hCout_pos.le; linarith
          have hnn : 0 ≤ C_out * R * ‖v - v₀‖ := by positivity
          linarith)
    obtain ⟨gm, hgm_cd, hgm_tsupp, hgm_int, hgm_bd⟩ :=
      hIBP g_out φ (fun u => ‖u - v₀‖) A_F R hAF hR_pos hgout_cd hgout_cs hφ_cd
        (fun v hv => (hwb v hv).1) (fun v hv => lt_of_lt_of_le hr0_pos (hgout_tsupp_props v hv).2.1)
        (fun k hk v hv => osc_cutoff_deriv_hd η_std rfl rfl M_η hMη1 hMη hAF hr0_pos v₀ v
          (hFv_cd ρ) (fun j hj => hFv_der j hj v ρ) (hgout_tsupp_props v hv).2.1 (hgout_tsupp_props v hv).2.2 k hk)
        (fun j k hk v hv => (hwb v hv).2 j k hk)
    have hout_bd : ‖∫ v : Space m, g_out v * ePhase (φ v)‖ ≤
        (C_ibp m 0 * (2 * (2 : ℝ) ^ m * vol1)) * A_F * R ^ (-((m : ℝ) / 2)) := by
      rw [hgm_int]
      let S_ann : Set (Space m) := {v : Space m | r₀ ≤ ‖v - v₀‖ ∧ ‖v - v₀‖ ≤ 9}
      have hSann_meas : MeasurableSet S_ann :=
        (isClosed_le continuous_const (continuous_id.sub continuous_const).norm).measurableSet.inter
          (isClosed_le (continuous_id.sub continuous_const).norm continuous_const).measurableSet
      have hgm_out : ∀ v : Space m, v ∉ S_ann → gm v * ePhase (φ v) = 0 := fun v hv => by
        have h0 : gm v = 0 := image_eq_zero_of_notMem_tsupport fun hm' => by
          have hp := hgout_tsupp_props v (hgm_tsupp hm'); exact hv ⟨hp.2.1, hp.2.2⟩
        simp [h0]
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hgm_out]
      refine (norm_integral_le_integral_norm _).trans ?_
      have hSann_fin : volume S_ann < ⊤ :=
        lt_of_le_of_lt (measure_mono (fun v hv => by
          show v ∈ Metric.closedBall v₀ 9; rw [Metric.mem_closedBall, dist_eq_norm]; exact hv.2))
          measure_closedBall_lt_top
      have hdom_int : IntegrableOn (fun v : Space m => (C_ibp m 0 * A_F * R⁻¹ ^ m) * ‖v - v₀‖⁻¹ ^ (2 * m)) S_ann volume := by
        have h1 : IntegrableOn (fun v : Space m => ‖v - v₀‖⁻¹ ^ (2 * m)) S_ann volume := by
          refine (integrableOn_const hSann_fin.ne : IntegrableOn (fun _ => r₀⁻¹ ^ (2 * m)) S_ann volume).mono'
            (((continuous_id.sub continuous_const).norm.measurable.inv).pow_const (2 * m)).aestronglyMeasurable
            ((ae_restrict_iff' hSann_meas).mpr (Eventually.of_forall fun v hv => by
              rw [Real.norm_of_nonneg (by positivity)]
              exact pow_le_pow_left₀ (by positivity) (inv_anti₀ hr0_pos hv.1) _))
        exact h1.const_mul _
      have hgm_cs : HasCompactSupport gm := hgout_cs.of_isClosed_subset (isClosed_tsupport _) hgm_tsupp
      have hint_gm : IntegrableOn (fun v : Space m => ‖gm v * ePhase (φ v)‖) S_ann volume :=
        ((hgm_cd.continuous.mul (continuous_ePhase_o.comp hφ_cd.continuous)).integrable_of_hasCompactSupport
          hgm_cs.mul_right).norm.integrableOn
      have hshell := integral_rpow_neg_two_m_shell_hd hm1 v₀ hr0_pos (by linarith)
      calc ∫ v in S_ann, ‖gm v * ePhase (φ v)‖
          ≤ ∫ v in S_ann, (C_ibp m 0 * A_F * R⁻¹ ^ m) * ‖v - v₀‖⁻¹ ^ (2 * m) := by
            refine setIntegral_mono_on hint_gm hdom_int hSann_meas fun v hv => ?_
            rw [norm_mul, norm_ePhase_o, mul_one]
            by_cases hmem : v ∈ tsupport g_out
            · exact hgm_bd v hmem
            · have h0 : gm v = 0 := image_eq_zero_of_notMem_tsupport fun hm' => hmem (hgm_tsupp hm')
              rw [h0, norm_zero]; have := hCibp1 m 0; positivity
        _ = (C_ibp m 0 * A_F * R⁻¹ ^ m) * ∫ v in S_ann, ‖v - v₀‖⁻¹ ^ (2 * m) := integral_const_mul _ _
        _ ≤ (C_ibp m 0 * A_F * R⁻¹ ^ m) * ((2 * (2 : ℝ) ^ m * vol1) * r₀⁻¹ ^ m) :=
            mul_le_mul_of_nonneg_left hshell (by have := hCibp1 m 0; positivity)
        _ = (C_ibp m 0 * (2 * (2 : ℝ) ^ m * vol1)) * A_F * (R⁻¹ ^ m * r₀⁻¹ ^ m) := by ring
        _ = (C_ibp m 0 * (2 * (2 : ℝ) ^ m * vol1)) * A_F * R ^ (-((m : ℝ) / 2)) := by rw [hRm_r0m]
    exact (norm_add_le _ _).trans (by linarith [hin_bd, hout_bd])
  calc _ ≤ 2 * C_out * (((2 : ℝ) ^ m * vol1 + C_ibp m 0 * (2 * (2 : ℝ) ^ m * vol1)) * A_F * R ^ (-((m : ℝ) / 2))) := hstep
    _ ≤ 2 * C_out * (((2 : ℝ) ^ m * vol1 + C_ibp m 0 * (2 * (2 : ℝ) ^ m * vol1)) * A_F *
          ((2 : ℝ) ^ ((m : ℝ) / 2) * (1 + R) ^ (-((m : ℝ) / 2)))) := by
        have := hCibp1 m 0
        have hnn : 0 ≤ 2 * C_out * (((2 : ℝ) ^ m * vol1 + C_ibp m 0 * (2 * (2 : ℝ) ^ m * vol1)) * A_F) := by positivity
        calc _ = (2 * C_out * (((2 : ℝ) ^ m * vol1 + C_ibp m 0 * (2 * (2 : ℝ) ^ m * vol1)) * A_F)) * R ^ (-((m : ℝ) / 2)) := by ring
          _ ≤ (2 * C_out * (((2 : ℝ) ^ m * vol1 + C_ibp m 0 * (2 * (2 : ℝ) ^ m * vol1)) * A_F)) *
                ((2 : ℝ) ^ ((m : ℝ) / 2) * (1 + R) ^ (-((m : ℝ) / 2))) := mul_le_mul_of_nonneg_left hR_to_1R hnn
          _ = _ := by ring
    _ = (Cin + Cout_st) * A_F * (1 + R) ^ (-((m : ℝ) / 2)) := by dsimp only [Cin, Cout_st]; ring
    _ ≤ C_osc * A_F * (1 + R) ^ (-((m : ℝ) / 2)) := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hAF) (Real.rpow_nonneg (by linarith) _)
        have : Cin + Cout_st ≤ C1 + C2b + Cns + Cin + Cout_st := by linarith
        exact this.trans (le_max_right _ _)

end

end OscHD
end

section
open Finset MeasureTheory Set Classical Filter FourierTransform ZeroLossLocalSmoothing ZeroLossLocalSmoothing.Proofs
open scoped ENNReal ContDiff RealInnerProductSpace FourierTransform SchwartzMap BigOperators

namespace StepHelpersHD

noncomputable section

private def fourier1_h (f : ℝ → ℂ) (ρ : ℝ) : ℂ :=
  ∫ t : ℝ, f t * ePhase (-(t * ρ))

private lemma ePhase_add_h (a b : ℝ) : ePhase (a + b) = ePhase a * ePhase b := by
  unfold ePhase; push_cast; rw [← Complex.exp_add]; congr 1; ring

private lemma norm_ePhase_h (a : ℝ) : ‖ePhase a‖ = 1 := by
  unfold ePhase
  have harg : 2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) = ((2 * Real.pi * a : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]

private lemma continuous_ePhase_h : Continuous ePhase := by
  unfold ePhase
  exact Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)

private lemma fourier1_eq_schwartz (f : SchwartzMap ℝ ℂ) (ρ : ℝ) :
    fourier1_h (fun t => f t) ρ = (𝓕 f : SchwartzMap ℝ ℂ) ρ := by
  rw [SchwartzMap.fourier_coe, Real.fourier_eq]
  unfold fourier1_h
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  dsimp only
  rw [Circle.smul_def, smul_eq_mul, Real.fourierChar_apply, mul_comm, RCLike.inner_apply, conj_trivial]
  unfold ePhase; congr 1; congr 1; push_cast; ring

private lemma fourier1_inv_h (f : SchwartzMap ℝ ℂ) (x : ℝ) :
    ∫ ρ : ℝ, fourier1_h (fun t => f t) ρ * ePhase (x * ρ) = f x := by
  have h1 : (fun ρ : ℝ => fourier1_h (fun t => f t) ρ * ePhase (x * ρ)) =
      fun ρ => Real.fourierChar (inner ℝ ρ x) • (𝓕 f : SchwartzMap ℝ ℂ) ρ := by
    funext ρ
    rw [fourier1_eq_schwartz, Circle.smul_def, smul_eq_mul, Real.fourierChar_apply, mul_comm,
      RCLike.inner_apply, conj_trivial]
    unfold ePhase; congr 1; congr 1; push_cast; ring
  rw [h1]
  have hinv : 𝓕⁻ (𝓕 f : SchwartzMap ℝ ℂ) = f := FourierTransform.fourierInv_fourier_eq f
  have hev := congrFun (congrArg DFunLike.coe hinv) x
  have hrew : (𝓕⁻ (𝓕 f : SchwartzMap ℝ ℂ) : SchwartzMap ℝ ℂ) x =
      ∫ ρ : ℝ, Real.fourierChar (inner ℝ ρ x) • (𝓕 f : SchwartzMap ℝ ℂ) ρ := by
    rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq]
  rw [← hrew, hev]

/-- Smooth 1D partition of unity `∑_{n ∈ ℤ} ζ(x - n) = 1` with `supp ζ ⊆ [-2, 2]`, `0 ≤ ζ ≤ 1`. -/
private lemma exists_1d_partition_unity :
    ∃ ζ : ℝ → ℝ,
      ContDiff ℝ (∞ : WithTop ℕ∞) ζ ∧
      (∀ x, 0 ≤ ζ x ∧ ζ x ≤ 1) ∧
      (∀ x, ζ x ≠ 0 → |x| ≤ 2) ∧
      (∀ x : ℝ, ∑ n ∈ Finset.Icc (⌊x⌋ - 2) (⌊x⌋ + 2), ζ (x - (n : ℝ)) = 1) ∧
      (∀ (x : ℝ) (S : Finset ℤ), (∀ n ∈ Finset.Icc (⌊x⌋ - 2) (⌊x⌋ + 2), n ∈ S) →
        ∑ n ∈ S, ζ (x - (n : ℝ)) = 1) := by
  let b : ContDiffBump (0 : ℝ) := ⟨1, 3 / 2, by norm_num, by norm_num⟩
  have hb_zero : ∀ y : ℝ, 3 / 2 ≤ |y| → b y = 0 := by
    intro y hy
    by_contra hne
    have hm : y ∈ Function.support (b : ℝ → ℝ) := hne
    rw [b.support_eq, Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hm
    dsimp only [b] at hm; linarith
  have hb_one : ∀ y : ℝ, |y| ≤ 1 → b y = 1 := fun y hy =>
    b.one_of_mem_closedBall (by rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]; exact hy)
  let S : ℝ → ℝ := fun x => ∑ n ∈ Finset.Icc (⌊x⌋ - 2) (⌊x⌋ + 2), b (x - (n : ℝ))
  have hS_eq_any : ∀ (x : ℝ) (F : Finset ℤ),
      (∀ n ∈ Finset.Icc (⌊x⌋ - 2) (⌊x⌋ + 2), n ∈ F) →
      ∑ n ∈ F, b (x - (n : ℝ)) = S x := by
    intro x F hsub
    dsimp only [S]
    refine (Finset.sum_subset hsub fun n _ hn => ?_).symm
    apply hb_zero
    rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hn
    have hfl1 : (⌊x⌋ : ℝ) ≤ x := Int.floor_le x
    have hfl2 : x < (⌊x⌋ : ℝ) + 1 := Int.lt_floor_add_one x
    rcases hn with hlt | hgt
    · have hle : n ≤ ⌊x⌋ - 3 := by omega
      have hler : (n : ℝ) ≤ (⌊x⌋ : ℝ) - 3 := by exact_mod_cast hle
      rw [abs_of_nonneg (by linarith)]; linarith
    · have hge : ⌊x⌋ + 3 ≤ n := by omega
      have hger : (⌊x⌋ : ℝ) + 3 ≤ (n : ℝ) := by exact_mod_cast hge
      rw [abs_of_neg (by linarith)]; linarith
  have hS_ge1 : ∀ x : ℝ, 1 ≤ S x := by
    intro x
    dsimp only [S]
    have hmem : ⌊x⌋ ∈ Finset.Icc (⌊x⌋ - 2) (⌊x⌋ + 2) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have h1 : b (x - (⌊x⌋ : ℝ)) = 1 := hb_one _ (by
      rw [abs_of_nonneg (by linarith [Int.floor_le x])]; linarith [Int.lt_floor_add_one x])
    calc (1 : ℝ) = b (x - (⌊x⌋ : ℝ)) := h1.symm
      _ ≤ ∑ n ∈ Finset.Icc (⌊x⌋ - 2) (⌊x⌋ + 2), b (x - (n : ℝ)) :=
          Finset.single_le_sum (f := fun n : ℤ => b (x - (n : ℝ))) (fun _ _ => b.nonneg) hmem
  have hS_per : ∀ (x : ℝ) (k : ℤ), S (x - (k : ℝ)) = S x := by
    intro x k
    have hfl : ⌊x - (k : ℝ)⌋ = ⌊x⌋ - k := by
      have : x - (k : ℝ) = x + ((-k : ℤ) : ℝ) := by push_cast; ring
      rw [this, Int.floor_add_intCast]; omega
    dsimp only [S]
    rw [hfl]
    refine Finset.sum_bij (fun n _ => n + k) ?_ ?_ ?_ ?_
    · intro n hn; rw [Finset.mem_Icc] at hn ⊢; omega
    · intro n₁ _ n₂ _ heq; omega
    · intro m hm; refine ⟨m - k, ?_, by omega⟩; rw [Finset.mem_Icc] at hm ⊢; omega
    · intro n _; congr 1; push_cast; ring
  have hS_cd : ContDiff ℝ (∞ : WithTop ℕ∞) S := by
    rw [contDiff_iff_contDiffAt]
    intro x₀
    let F : Finset ℤ := Finset.Icc (⌊x₀⌋ - 5) (⌊x₀⌋ + 5)
    have heq : S =ᶠ[nhds x₀] fun x => ∑ n ∈ F, b (x - (n : ℝ)) := by
      filter_upwards [Metric.ball_mem_nhds x₀ zero_lt_one] with x hx
      rw [Metric.mem_ball, Real.dist_eq] at hx
      have hdist := abs_lt.mp hx
      have hfl_lo : ⌊x₀⌋ - 2 ≤ ⌊x⌋ := by
        rw [Int.le_floor]; push_cast; linarith [Int.floor_le x₀, Int.lt_floor_add_one x₀]
      have hfl_hi : ⌊x⌋ ≤ ⌊x₀⌋ + 2 := by
        have hlt : x < ((⌊x₀⌋ + 3 : ℤ) : ℝ) := by push_cast; linarith [Int.lt_floor_add_one x₀]
        have := Int.floor_lt.mpr hlt; omega
      exact (hS_eq_any x F (fun n hn => Finset.mem_Icc.mpr (by rw [Finset.mem_Icc] at hn; omega))).symm
    exact (ContDiff.sum fun n _ => b.contDiff.comp (contDiff_id.sub contDiff_const)).contDiffAt.congr_of_eventuallyEq heq
  let ζ : ℝ → ℝ := fun x => b x / S x
  have hζ_cd : ContDiff ℝ (∞ : WithTop ℕ∞) ζ :=
    b.contDiff.div hS_cd fun x => (lt_of_lt_of_le zero_lt_one (hS_ge1 x)).ne'
  have hζ_bounds : ∀ x, 0 ≤ ζ x ∧ ζ x ≤ 1 := by
    intro x
    have hSpos : 0 < S x := lt_of_lt_of_le zero_lt_one (hS_ge1 x)
    refine ⟨div_nonneg b.nonneg hSpos.le, (div_le_one hSpos).mpr (b.le_one.trans (hS_ge1 x))⟩
  have hζ_supp : ∀ x, ζ x ≠ 0 → |x| ≤ 2 := by
    intro x hne
    have hb_ne : b x ≠ 0 := by
      dsimp only [ζ] at hne; rw [div_eq_mul_inv] at hne; exact left_ne_zero_of_mul hne
    by_contra hgt; push Not at hgt
    exact hb_ne (hb_zero x (by linarith))
  have hζ_sum : ∀ x : ℝ, ∑ n ∈ Finset.Icc (⌊x⌋ - 2) (⌊x⌋ + 2), ζ (x - (n : ℝ)) = 1 := by
    intro x
    dsimp only [ζ]
    simp_rw [hS_per x, ← Finset.sum_div]
    exact div_self (lt_of_lt_of_le zero_lt_one (hS_ge1 x)).ne'
  refine ⟨ζ, hζ_cd, hζ_bounds, hζ_supp, hζ_sum, ?_⟩
  intro x F hsub
  rw [← hζ_sum x]
  refine (Finset.sum_subset (show Finset.Icc (⌊x⌋ - 2) (⌊x⌋ + 2) ⊆ F from fun n hn => hsub n hn)
    fun n _ hn => ?_).symm
  by_contra hne
  have h2 := hζ_supp (x - (n : ℝ)) hne
  rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hn
  have hfl1 : (⌊x⌋ : ℝ) ≤ x := Int.floor_le x
  have hfl2 : x < (⌊x⌋ : ℝ) + 1 := Int.lt_floor_add_one x
  rcases hn with hlt | hgt
  · have hle : (n : ℝ) ≤ (⌊x⌋ : ℝ) - 3 := by exact_mod_cast (show n ≤ ⌊x⌋ - 3 by omega)
    rw [abs_of_nonneg (by linarith)] at h2; linarith
  · have hge : (⌊x⌋ : ℝ) + 3 ≤ (n : ℝ) := by exact_mod_cast (show ⌊x⌋ + 3 ≤ n by omega)
    rw [abs_of_neg (by linarith)] at h2; linarith

/-- Inner 2D Fubini step for `conv_repro_bandlimited_1d`: for fixed `η` with `|η| ≤ δ`,
`∫ s, φ_base (x - s) * (ePhase (s * η) * φ_prev (s - w)) = ePhase (w * η) * φ_base (x - w)`. -/
private lemma schwartz_fourier1_continuous (f : SchwartzMap ℝ ℂ) :
    Continuous (fun ρ : ℝ => fourier1_h (fun t => f t) ρ) := by
  have h : (fun ρ : ℝ => fourier1_h (fun t => f t) ρ) = fun ρ => (𝓕 f : SchwartzMap ℝ ℂ) ρ :=
    funext (fourier1_eq_schwartz f)
  rw [h]; exact (𝓕 f).continuous

private lemma schwartz_fourier1_integrable (f : SchwartzMap ℝ ℂ) :
    Integrable (fun ρ : ℝ => fourier1_h (fun t => f t) ρ) volume := by
  have h : (fun ρ : ℝ => fourier1_h (fun t => f t) ρ) = fun ρ => (𝓕 f : SchwartzMap ℝ ℂ) ρ :=
    funext (fourier1_eq_schwartz f)
  rw [h]; exact (𝓕 f).integrable

private lemma schwartz_shift_norm_integrable (f : SchwartzMap ℝ ℂ) (w : ℝ) :
    Integrable (fun s : ℝ => ‖f (s - w)‖) volume :=
  f.integrable.norm.comp_sub_right w

private lemma conv_repro_inner_1d
    (φ_base φ_prev : SchwartzMap ℝ ℂ) {δ η : ℝ} (hη : |η| ≤ δ)
    (hrepro : ∀ ρ : ℝ, fourier1_h (fun t => φ_base t) ρ ≠ 0 →
      fourier1_h (fun t => φ_prev t) (ρ - η) = 1)
    (x w : ℝ) :
    ∫ s : ℝ, φ_base (x - s) * (ePhase (s * η) * φ_prev (s - w)) = ePhase (w * η) * φ_base (x - w) := by
  have hFb_cont := schwartz_fourier1_continuous φ_base
  have hFb_int := schwartz_fourier1_integrable φ_base
  have hφp_shift := schwartz_shift_norm_integrable φ_prev w
  have h1 : ∀ s : ℝ, φ_base (x - s) * (ePhase (s * η) * φ_prev (s - w)) =
      ∫ ρ : ℝ, (fourier1_h (fun t => φ_base t) ρ * ePhase (x * ρ)) *
        (φ_prev (s - w) * ePhase (-(s * (ρ - η)))) := by
    intro s
    rw [← fourier1_inv_h φ_base (x - s), ← integral_mul_const]
    refine integral_congr_ae (Eventually.of_forall fun ρ => ?_)
    have hph : ePhase ((x - s) * ρ) * ePhase (s * η) = ePhase (x * ρ) * ePhase (-(s * (ρ - η))) := by
      rw [← ePhase_add_h, ← ePhase_add_h]; congr 1; ring
    calc fourier1_h (fun t => φ_base t) ρ * ePhase ((x - s) * ρ) * (ePhase (s * η) * φ_prev (s - w))
        = fourier1_h (fun t => φ_base t) ρ * (ePhase ((x - s) * ρ) * ePhase (s * η)) * φ_prev (s - w) := by ring
      _ = _ := by rw [hph]; ring
  rw [integral_congr_ae (Eventually.of_forall h1)]
  have hprod_int : Integrable (fun p : ℝ × ℝ =>
      (fourier1_h (fun t => φ_base t) p.2 * ePhase (x * p.2)) *
        (φ_prev (p.1 - w) * ePhase (-(p.1 * (p.2 - η))))) (volume.prod volume) := by
    refine (hφp_shift.mul_prod hFb_int.norm).mono' ?_ (Eventually.of_forall fun p => ?_)
    · exact (((hFb_cont.comp continuous_snd).mul
        (continuous_ePhase_h.comp (continuous_const.mul continuous_snd))).mul
        ((φ_prev.continuous.comp (continuous_fst.sub continuous_const)).mul
          (continuous_ePhase_h.comp (continuous_fst.mul (continuous_snd.sub continuous_const)).neg))).aestronglyMeasurable
    · exact le_of_eq (by rw [norm_mul, norm_mul, norm_mul, norm_ePhase_h, norm_ePhase_h]; ring)
  rw [integral_integral_swap hprod_int]
  have hinner : ∀ ρ : ℝ,
      (∫ s : ℝ, (fourier1_h (fun t => φ_base t) ρ * ePhase (x * ρ)) *
        (φ_prev (s - w) * ePhase (-(s * (ρ - η))))) =
      ePhase (w * η) * (fourier1_h (fun t => φ_base t) ρ * ePhase ((x - w) * ρ)) := by
    intro ρ
    rw [integral_const_mul]
    have hshift : (∫ s : ℝ, φ_prev (s - w) * ePhase (-(s * (ρ - η)))) =
        ePhase (-(w * (ρ - η))) * fourier1_h (fun t => φ_prev t) (ρ - η) := by
      have hcomp := (measurePreserving_add_right (volume : Measure ℝ) w).integral_comp
        (Homeomorph.addRight w).measurableEmbedding
        (fun s : ℝ => φ_prev (s - w) * ePhase (-(s * (ρ - η))))
      unfold fourier1_h
      rw [← hcomp, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      dsimp only; rw [add_sub_cancel_right]
      have hph : ePhase (-((t + w) * (ρ - η))) = ePhase (-(w * (ρ - η))) * ePhase (-(t * (ρ - η))) := by
        rw [← ePhase_add_h]; congr 1; ring
      rw [hph]; ring
    rw [hshift]
    by_cases h0 : fourier1_h (fun t => φ_base t) ρ = 0
    · simp [h0]
    · rw [hrepro ρ h0, mul_one]
      have hph : ePhase (x * ρ) * ePhase (-(w * (ρ - η))) = ePhase (w * η) * ePhase ((x - w) * ρ) := by
        rw [← ePhase_add_h, ← ePhase_add_h]; congr 1; ring
      calc fourier1_h (fun t => φ_base t) ρ * ePhase (x * ρ) * ePhase (-(w * (ρ - η)))
          = fourier1_h (fun t => φ_base t) ρ * (ePhase (x * ρ) * ePhase (-(w * (ρ - η)))) := by ring
        _ = _ := by rw [hph]; ring
  rw [integral_congr_ae (Eventually.of_forall hinner), integral_const_mul, fourier1_inv_h φ_base (x - w)]

/-- **1D bandlimited convolution reproduction (`Step 3` Taylor convolution identity)**:
if `v_b : 𝓢(ℝ, ℂ)` has `supp 𝓕 v_b ⊆ [-δ, δ]`, `φ_base, φ_prev : 𝓢(ℝ, ℂ)` satisfy
`𝓕 φ_prev (ρ - η) = 1` whenever `𝓕 φ_base ρ ≠ 0` and `|η| ≤ δ`, then
`∫ s, φ_base (x - s) * (v_b s * φ_prev (s - w)) = v_b w * φ_base (x - w)`! -/
private lemma conv_repro_bandlimited_1d
    (φ_base φ_prev v_b : SchwartzMap ℝ ℂ) {δ : ℝ} (hδ : 0 < δ)
    (hvb_supp : ∀ η : ℝ, fourier1_h (fun s => v_b s) η ≠ 0 → |η| ≤ δ)
    (hrepro : ∀ ρ η : ℝ, fourier1_h (fun t => φ_base t) ρ ≠ 0 → |η| ≤ δ →
      fourier1_h (fun t => φ_prev t) (ρ - η) = 1)
    (x w : ℝ) :
    ∫ s : ℝ, φ_base (x - s) * (v_b s * φ_prev (s - w)) = v_b w * φ_base (x - w) := by
  have hFvb_cont := schwartz_fourier1_continuous v_b
  have hFvb_int := schwartz_fourier1_integrable v_b
  have hφp_shift := schwartz_shift_norm_integrable φ_prev w
  have h1 : ∀ s : ℝ, φ_base (x - s) * (v_b s * φ_prev (s - w)) =
      ∫ η : ℝ, fourier1_h (fun t => v_b t) η * (φ_base (x - s) * (ePhase (s * η) * φ_prev (s - w))) := by
    intro s
    rw [← fourier1_inv_h v_b s, ← integral_mul_const, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun η => by ring)
  rw [integral_congr_ae (Eventually.of_forall h1)]
  obtain ⟨M0, hM0⟩ := φ_base.decay' 0 0
  have hM_bd : ∀ s : ℝ, ‖φ_base s‖ ≤ max 0 M0 := fun s => by
    have := hM0 s; rw [pow_zero, one_mul, norm_iteratedFDeriv_zero] at this
    exact this.trans (le_max_right _ _)
  have hprod_int : Integrable (fun p : ℝ × ℝ =>
      fourier1_h (fun t => v_b t) p.2 * (φ_base (x - p.1) * (ePhase (p.1 * p.2) * φ_prev (p.1 - w))))
      (volume.prod volume) := by
    refine ((hφp_shift.const_mul (max 0 M0)).mul_prod hFvb_int.norm).mono' ?_ (Eventually.of_forall fun p => ?_)
    · exact ((hFvb_cont.comp continuous_snd).mul
        ((φ_base.continuous.comp (continuous_const.sub continuous_fst)).mul
          ((continuous_ePhase_h.comp (continuous_fst.mul continuous_snd)).mul
            (φ_prev.continuous.comp (continuous_fst.sub continuous_const))))).aestronglyMeasurable
    · rw [norm_mul, norm_mul, norm_mul, norm_ePhase_h, one_mul]
      calc ‖fourier1_h (fun t => v_b t) p.2‖ * (‖φ_base (x - p.1)‖ * ‖φ_prev (p.1 - w)‖)
          ≤ ‖fourier1_h (fun t => v_b t) p.2‖ * (max 0 M0 * ‖φ_prev (p.1 - w)‖) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hM_bd _) (norm_nonneg _)) (norm_nonneg _)
        _ = max 0 M0 * ‖φ_prev (p.1 - w)‖ * ‖fourier1_h (fun t => v_b t) p.2‖ := by ring
  rw [integral_integral_swap hprod_int]
  have hinner : ∀ η : ℝ,
      (∫ s : ℝ, fourier1_h (fun t => v_b t) η * (φ_base (x - s) * (ePhase (s * η) * φ_prev (s - w)))) =
      (fourier1_h (fun t => v_b t) η * ePhase (w * η)) * φ_base (x - w) := by
    intro η
    rw [integral_const_mul]
    by_cases h0 : fourier1_h (fun t => v_b t) η = 0
    · simp [h0]
    · rw [conv_repro_inner_1d φ_base φ_prev (hvb_supp η h0) (fun ρ hρ => hrepro ρ η hρ (hvb_supp η h0)) x w]
      ring
  rw [integral_congr_ae (Eventually.of_forall hinner), integral_mul_const, fourier1_inv_h v_b w]

/-- Derivative reproduction kernel for a bandlimited 1D Schwartz function `φ_prev`:
for each `j : ℕ`, there exists `K_j : 𝓢(ℝ, ℂ)` such that
`iteratedDeriv j φ_prev t = ∫ s, K_j (t - s) * φ_prev s` for all `t : ℝ`. -/
private lemma exists_deriv_repro_kernel_1d (φ_prev : SchwartzMap ℝ ℂ)
    (hφ_supp : HasCompactSupport (fun ρ : ℝ => fourier1_h (fun t => φ_prev t) ρ)) (j : ℕ) :
    ∃ K : SchwartzMap ℝ ℂ, ∀ t : ℝ, iteratedDeriv j (fun s => φ_prev s) t = ∫ s : ℝ, K (t - s) * φ_prev s := by
  obtain ⟨R₀, hR₀⟩ := hφ_supp.isCompact.isBounded.subset_closedBall (0 : ℝ)
  let R : ℝ := max 1 R₀
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let bump : ContDiffBump (0 : ℝ) := ⟨R, R + 1, hR_pos, by linarith⟩
  let mult_raw : ℝ → ℂ := fun ρ => (bump ρ : ℂ) * (2 * (Real.pi : ℂ) * Complex.I * (ρ : ℂ)) ^ j
  have hmult_cd : ContDiff ℝ (∞ : WithTop ℕ∞) mult_raw :=
    (Complex.ofRealLI.contDiff.comp bump.contDiff).mul
      ((contDiff_const.mul Complex.ofRealLI.contDiff).pow j)
  have hmult_cs : HasCompactSupport mult_raw :=
    (bump.hasCompactSupport.comp_left Complex.ofReal_zero).mul_right
  let mult_sch : SchwartzMap ℝ ℂ := hmult_cs.toSchwartzMap hmult_cd
  let K : SchwartzMap ℝ ℂ := 𝓕⁻ mult_sch
  have hK_ft : ∀ ρ : ℝ, fourier1_h (fun t => K t) ρ = mult_raw ρ := fun ρ => by
    rw [fourier1_eq_schwartz]; dsimp only [K]; rw [fourier_fourierInv_eq]; rfl
  refine ⟨K, fun t => ?_⟩
  -- Express `iteratedDeriv j φ_prev t` via Fourier inversion (induction on `j`)!
  have hiter_ft : ∀ n : ℕ, ∀ x : ℝ,
      iteratedDeriv n (fun s => φ_prev s) x =
        ∫ ρ : ℝ, (2 * (Real.pi : ℂ) * Complex.I * (ρ : ℂ)) ^ n *
          fourier1_h (fun s => φ_prev s) ρ * ePhase (x * ρ) := by
    intro n
    induction n with
    | zero => intro x; simp [iteratedDeriv_zero, fourier1_inv_h]
    | succ n ih =>
      intro x
      rw [iteratedDeriv_succ, show iteratedDeriv n (fun s => φ_prev s) = fun y =>
        ∫ ρ : ℝ, (2 * (Real.pi : ℂ) * Complex.I * (ρ : ℂ)) ^ n *
          fourier1_h (fun s => φ_prev s) ρ * ePhase (y * ρ) from funext ih]
      -- Differentiate under the integral sign using compact support of `fourier1_h φ_prev`!
      have hbd_int : ∀ k : ℕ, Integrable (fun ρ : ℝ =>
          ‖(2 * (Real.pi : ℂ) * Complex.I * (ρ : ℂ)) ^ k * fourier1_h (fun s => φ_prev s) ρ‖) volume := by
        intro k
        have hcont : Continuous (fun ρ : ℝ =>
            ‖(2 * (Real.pi : ℂ) * Complex.I * (ρ : ℂ)) ^ k * fourier1_h (fun s => φ_prev s) ρ‖) := by
          have h1 : Continuous (fun ρ : ℝ => fourier1_h (fun s => φ_prev s) ρ) := by
            have : (fun ρ : ℝ => fourier1_h (fun s => φ_prev s) ρ) = fun ρ => (𝓕 φ_prev : SchwartzMap ℝ ℂ) ρ :=
              funext (fourier1_eq_schwartz φ_prev)
            rw [this]; exact (𝓕 φ_prev).continuous
          exact (((continuous_const.mul Complex.continuous_ofReal).pow k).mul h1).norm
        exact hcont.integrable_of_hasCompactSupport (hφ_supp.mul_left.norm)
      have hhasDeriv : HasDerivAt
          (fun y : ℝ => ∫ ρ : ℝ, (2 * (Real.pi : ℂ) * Complex.I * (ρ : ℂ)) ^ n *
            fourier1_h (fun s => φ_prev s) ρ * ePhase (y * ρ))
          (∫ ρ : ℝ, (2 * (Real.pi : ℂ) * Complex.I * (ρ : ℂ)) ^ (n + 1) *
            fourier1_h (fun s => φ_prev s) ρ * ePhase (x * ρ)) x := by
        refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun (y : ℝ) (ρ : ℝ) =>
            (2 * (Real.pi : ℂ) * Complex.I * (ρ : ℂ)) ^ n * fourier1_h (fun s => φ_prev s) ρ * ePhase (y * ρ))
          (F' := fun (y : ℝ) (ρ : ℝ) =>
            (2 * (Real.pi : ℂ) * Complex.I * (ρ : ℂ)) ^ (n + 1) * fourier1_h (fun s => φ_prev s) ρ * ePhase (y * ρ))
          (bound := fun (ρ : ℝ) => ‖(2 * (Real.pi : ℂ) * Complex.I * (ρ : ℂ)) ^ (n + 1) * fourier1_h (fun s => φ_prev s) ρ‖)
          (s := Set.univ) (x₀ := x) Filter.univ_mem ?_ ?_ ?_ ?_ (hbd_int (n + 1)) ?_).2
        · refine Eventually.of_forall fun y => ?_
          have h1 : Continuous (fun ρ : ℝ => fourier1_h (fun s => φ_prev s) ρ) := by
            have : (fun ρ : ℝ => fourier1_h (fun s => φ_prev s) ρ) = fun ρ => (𝓕 φ_prev : SchwartzMap ℝ ℂ) ρ :=
              funext (fourier1_eq_schwartz φ_prev)
            rw [this]; exact (𝓕 φ_prev).continuous
          exact ((((continuous_const.mul Complex.continuous_ofReal).pow n).mul h1).mul
            (continuous_ePhase_h.comp (continuous_const.mul continuous_id))).aestronglyMeasurable
        · refine (hbd_int n).mono' ?_ (Eventually.of_forall fun ρ => by rw [norm_mul, norm_ePhase_h, mul_one])
          have h1 : Continuous (fun ρ : ℝ => fourier1_h (fun s => φ_prev s) ρ) := by
            have : (fun ρ : ℝ => fourier1_h (fun s => φ_prev s) ρ) = fun ρ => (𝓕 φ_prev : SchwartzMap ℝ ℂ) ρ :=
              funext (fourier1_eq_schwartz φ_prev)
            rw [this]; exact (𝓕 φ_prev).continuous
          exact ((((continuous_const.mul Complex.continuous_ofReal).pow n).mul h1).mul
            (continuous_ePhase_h.comp (continuous_const.mul continuous_id))).aestronglyMeasurable
        · have h1 : Continuous (fun ρ : ℝ => fourier1_h (fun s => φ_prev s) ρ) := by
            have : (fun ρ : ℝ => fourier1_h (fun s => φ_prev s) ρ) = fun ρ => (𝓕 φ_prev : SchwartzMap ℝ ℂ) ρ :=
              funext (fourier1_eq_schwartz φ_prev)
            rw [this]; exact (𝓕 φ_prev).continuous
          exact ((((continuous_const.mul Complex.continuous_ofReal).pow (n + 1)).mul h1).mul
            (continuous_ePhase_h.comp (continuous_const.mul continuous_id))).aestronglyMeasurable
        · exact Eventually.of_forall fun ρ y _ => by rw [norm_mul, norm_ePhase_h, mul_one]
        · refine Eventually.of_forall fun ρ y _ => ?_
          have he : HasDerivAt (fun z : ℝ => ePhase (z * ρ))
              (ePhase (y * ρ) * (2 * (Real.pi : ℂ) * Complex.I * (ρ : ℂ))) y := by
            unfold ePhase
            have hlin : HasDerivAt (fun z : ℝ => (2 * (Real.pi : ℂ) * Complex.I) * ((z * ρ : ℝ) : ℂ))
                (2 * (Real.pi : ℂ) * Complex.I * (ρ : ℂ)) y := by
              have h1 : HasDerivAt (fun z : ℝ => z * ρ) ρ y := by simpa using (hasDerivAt_id y).mul_const ρ
              exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt y h1).const_mul _
            exact hlin.cexp
          convert he.const_mul ((2 * (Real.pi : ℂ) * Complex.I * (ρ : ℂ)) ^ n * fourier1_h (fun s => φ_prev s) ρ) using 1
          rw [pow_succ]; ring
      exact hhasDeriv.deriv
  rw [hiter_ft j t]
  -- Compute `∫ s, K (t - s) * φ_prev s` by substituting `K (t - s) = ∫ ρ, mult_raw ρ * ePhase((t - s) * ρ)`!
  have hconv : (∫ s : ℝ, K (t - s) * φ_prev s) =
      ∫ ρ : ℝ, mult_raw ρ * fourier1_h (fun s => φ_prev s) ρ * ePhase (t * ρ) := by
    have hK_inv : ∀ s : ℝ, K (t - s) * φ_prev s =
        ∫ ρ : ℝ, mult_raw ρ * (φ_prev s * ePhase (-(s * ρ))) * ePhase (t * ρ) := by
      intro s
      rw [← fourier1_inv_h K (t - s), ← integral_mul_const]
      refine integral_congr_ae (Eventually.of_forall fun ρ => ?_)
      dsimp only
      rw [hK_ft ρ]
      have hph : ePhase ((t - s) * ρ) = ePhase (t * ρ) * ePhase (-(s * ρ)) := by
        rw [← ePhase_add_h]; congr 1; ring
      rw [hph]; ring
    simp_rw [hK_inv]
    have hprod_int : Integrable (fun p : ℝ × ℝ =>
        mult_raw p.2 * (φ_prev p.1 * ePhase (-(p.1 * p.2))) * ePhase (t * p.2)) (volume.prod volume) := by
      have hm_int : Integrable (fun ρ : ℝ => ‖mult_raw ρ‖) volume :=
        (hmult_cd.continuous.norm).integrable_of_hasCompactSupport hmult_cs.norm
      refine (φ_prev.integrable.norm.mul_prod hm_int).mono' ?_ (Eventually.of_forall fun p => ?_)
      · exact (((hmult_cd.continuous.comp continuous_snd).mul
          ((φ_prev.continuous.comp continuous_fst).mul
            (continuous_ePhase_h.comp (continuous_fst.mul continuous_snd).neg))).mul
          (continuous_ePhase_h.comp (continuous_const.mul continuous_snd))).aestronglyMeasurable
      · exact le_of_eq (by
          have h1 : ‖φ_prev p.1 * ePhase (-(p.1 * p.2))‖ = ‖φ_prev p.1‖ := by rw [norm_mul, norm_ePhase_h, mul_one]
          have h2 : ‖mult_raw p.2 * (φ_prev p.1 * ePhase (-(p.1 * p.2))) * ePhase (t * p.2)‖ =
              ‖mult_raw p.2‖ * ‖φ_prev p.1 * ePhase (-(p.1 * p.2))‖ * ‖ePhase (t * p.2)‖ := by
            rw [norm_mul, norm_mul]
          rw [h2, h1, norm_ePhase_h]; ring)
    rw [integral_integral_swap hprod_int]
    refine integral_congr_ae (Eventually.of_forall fun ρ => ?_)
    dsimp only
    rw [integral_mul_const, integral_const_mul]; rfl
  rw [hconv]
  refine integral_congr_ae (Eventually.of_forall fun ρ => ?_)
  by_cases h0 : fourier1_h (fun s => φ_prev s) ρ = 0
  · simp [h0]
  · have hle : |ρ| ≤ R := by
      have hm : ρ ∈ tsupport (fun r => fourier1_h (fun s => φ_prev s) r) := subset_tsupport _ h0
      have h1 := hR₀ hm; rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at h1
      exact h1.trans (le_max_right _ _)
    have hb1 : bump ρ = 1 := bump.one_of_mem_closedBall (by rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]; exact hle)
    simp [mult_raw, hb1]

end

end StepHelpersHD
end

section
open Finset MeasureTheory Set Classical Filter FourierTransform ZeroLossLocalSmoothing ZeroLossLocalSmoothing.Proofs
open scoped ENNReal ContDiff RealInnerProductSpace FourierTransform SchwartzMap BigOperators

namespace StepTaylorHD

noncomputable section

private abbrev EdT (d : ℕ) := WithLp 2 (Space d × ℝ)
private def ofEdT (d : ℕ) : EdT d ≃L[ℝ] Param d := WithLp.prodContinuousLinearEquiv 2 ℝ (Space d) ℝ

private def fourierD_t {d : ℕ} (f : Param d → ℂ) (ξ : Space d) (τ : ℝ) : ℂ :=
  ∫ P : Param d, f P * ePhase (-(inner ℝ P.1 ξ + P.2 * τ))

private def fourier1_t (f : ℝ → ℂ) (ρ : ℝ) : ℂ :=
  ∫ t : ℝ, f t * ePhase (-(t * ρ))

private lemma ePhase_add_t (a b : ℝ) : ePhase (a + b) = ePhase a * ePhase b := by
  unfold ePhase; push_cast; rw [← Complex.exp_add]; congr 1; ring

private lemma ePhase_neg_t (a : ℝ) : ePhase (-a) = star (ePhase a) := by
  unfold ePhase
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1; simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]; push_cast; ring

private lemma norm_ePhase_t (a : ℝ) : ‖ePhase a‖ = 1 := by
  unfold ePhase
  have harg : 2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) = ((2 * Real.pi * a : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]

private lemma continuous_ePhase_t : Continuous ePhase := by
  unfold ePhase
  exact Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)

private lemma fourier1_eq_schwartz_t (f : SchwartzMap ℝ ℂ) (ρ : ℝ) :
    fourier1_t (fun t => f t) ρ = (𝓕 f : SchwartzMap ℝ ℂ) ρ := by
  rw [SchwartzMap.fourier_coe, Real.fourier_eq]
  unfold fourier1_t
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  dsimp only
  rw [Circle.smul_def, smul_eq_mul, Real.fourierChar_apply, mul_comm, RCLike.inner_apply, conj_trivial]
  unfold ePhase; congr 1; congr 1; push_cast; ring

private lemma fourier1_inv_t (f : SchwartzMap ℝ ℂ) (x : ℝ) :
    ∫ ρ : ℝ, fourier1_t (fun t => f t) ρ * ePhase (x * ρ) = f x := by
  have h1 : (fun ρ : ℝ => fourier1_t (fun t => f t) ρ * ePhase (x * ρ)) =
      fun ρ => Real.fourierChar (inner ℝ ρ x) • (𝓕 f : SchwartzMap ℝ ℂ) ρ := by
    funext ρ
    rw [fourier1_eq_schwartz_t, Circle.smul_def, smul_eq_mul, Real.fourierChar_apply, mul_comm,
      RCLike.inner_apply, conj_trivial]
    unfold ePhase; congr 1; congr 1; push_cast; ring
  rw [h1]
  have hinv : 𝓕⁻ (𝓕 f : SchwartzMap ℝ ℂ) = f := FourierTransform.fourierInv_fourier_eq f
  have hev := congrFun (congrArg DFunLike.coe hinv) x
  have hrew : (𝓕⁻ (𝓕 f : SchwartzMap ℝ ℂ) : SchwartzMap ℝ ℂ) x =
      ∫ ρ : ℝ, Real.fourierChar (inner ℝ ρ x) • (𝓕 f : SchwartzMap ℝ ℂ) ρ := by
    rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq]
  rw [← hrew, hev]

/-! ### Part 1: 1D Complex Taylor Remainder and `Param d` Multilinear Expansion -/

/-- Exact 1D Taylor formula with integral remainder for smooth `g : ℝ → ℂ`:
`g 1 - ∑ r < J, (r!)⁻¹ * g^{(r)}(0) = ((J-1)!)⁻¹ ∫_0^1 (1 - t)^{J-1} g^{(J)}(t) dt`,
hence norm bounded by `(J!)⁻¹ * M` when `‖g^{(J)}(t)‖ ≤ M` on `[0, 1]`. -/
private lemma taylor_1d_complex_bound (J : ℕ) (hJ : 1 ≤ J) {g : ℝ → ℂ}
    (hg : ContDiff ℝ (∞ : WithTop ℕ∞) g) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖iteratedDeriv J g t‖ ≤ M) :
    ‖g 1 - ∑ r ∈ Finset.range J, (((r.factorial : ℝ)⁻¹ : ℝ) : ℂ) * iteratedDeriv r g 0‖ ≤
      ((J.factorial : ℝ)⁻¹) * M := by
  -- Prove exact integral remainder for all `n ≥ 1` by induction on `n`!
  have hrem : ∀ n : ℕ, 1 ≤ n →
      g 1 - ∑ r ∈ Finset.range n, (((r.factorial : ℝ)⁻¹ : ℝ) : ℂ) * iteratedDeriv r g 0 =
        ((((n - 1).factorial : ℝ)⁻¹ : ℝ) : ℂ) *
          ∫ t in (0 : ℝ)..1, (((1 - t) ^ (n - 1) : ℝ) : ℂ) * iteratedDeriv n g t := by
    intro n hn
    induction n with
    | zero => omega
    | succ n ih =>
      cases n with
      | zero =>
        simp only [zero_add, Finset.range_one, Finset.sum_singleton, Nat.factorial_zero, Nat.cast_one, inv_one,
          Complex.ofReal_one, one_mul, iteratedDeriv_zero, Nat.sub_self, pow_zero]
        have h1 : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt g (iteratedDeriv 1 g t) t := fun t _ => by
          rw [iteratedDeriv_one]; exact (hg.differentiable (by simp) t).hasDerivAt
        have hcont : Continuous (iteratedDeriv 1 g) :=
          hg.continuous_iteratedDeriv 1 (WithTop.coe_le_coe.mpr le_top)
        exact (intervalIntegral.integral_eq_sub_of_hasDerivAt h1 (hcont.intervalIntegrable _ _)).symm
      | succ n' =>
        have ih' := ih (by omega)
        rw [Finset.sum_range_succ, ← sub_sub, ih']
        -- Integrate by parts: `u(t) = iteratedDeriv (n' + 1) g t`, `v'(t) = (1 - t)^n'`, `v(t) = -(1 - t)^{n'+1} / (n'+1)`!
        let u : ℝ → ℂ := iteratedDeriv (n' + 1) g
        let v : ℝ → ℂ := fun t => -((((1 - t) ^ (n' + 1) / ((n' + 1 : ℕ) : ℝ) : ℝ) : ℂ))
        have hu_d : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt u (iteratedDeriv (n' + 2) g t) t := fun t _ => by
          have hcd : ContDiff ℝ (∞ : WithTop ℕ∞) (iteratedDeriv (n' + 1) g) :=
            contDiff_infty_iff_deriv.mp (by
              have hall : ∀ k : ℕ, ContDiff ℝ (∞ : WithTop ℕ∞) (iteratedDeriv k g) := fun k => by
                induction k with
                | zero => rw [iteratedDeriv_zero]; exact hg
                | succ k ihk => rw [iteratedDeriv_succ]; exact (contDiff_infty_iff_deriv.mp ihk).2
              exact hall (n' + 1)) |>.1 |> fun _ => by
                have hall : ∀ k : ℕ, ContDiff ℝ (∞ : WithTop ℕ∞) (iteratedDeriv k g) := fun k => by
                  induction k with
                  | zero => rw [iteratedDeriv_zero]; exact hg
                  | succ k ihk => rw [iteratedDeriv_succ]; exact (contDiff_infty_iff_deriv.mp ihk).2
                exact hall (n' + 1)
          have hd := (hcd.differentiable (by simp) t).hasDerivAt
          rwa [← iteratedDeriv_succ] at hd
        have hv_d : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt v ((((1 - t) ^ n' : ℝ) : ℂ)) t := fun t _ => by
          have h1 : HasDerivAt (fun s : ℝ => 1 - s) (-1 : ℝ) t := by
            simpa [sub_eq_add_neg] using (hasDerivAt_id' t).neg.const_add (1 : ℝ)
          have h2 : HasDerivAt (fun s : ℝ => (1 - s) ^ (n' + 1))
              (((n' + 1 : ℕ) : ℝ) * (1 - t) ^ n' * (-1)) t := by
            convert h1.pow (n' + 1) using 1
            push_cast; ring
          have h3 : HasDerivAt (fun s : ℝ => -((1 - s) ^ (n' + 1) / ((n' + 1 : ℕ) : ℝ))) ((1 - t) ^ n') t := by
            have hdiv := (h2.div_const ((n' + 1 : ℕ) : ℝ)).neg
            convert hdiv using 1
            have hne : ((n' + 1 : ℕ) : ℝ) ≠ 0 := by positivity
            field_simp [hne]
          have h4 := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t h3
          simpa [v, Function.comp_def, Complex.ofRealCLM_apply] using h4
        have hu'_cont : Continuous (iteratedDeriv (n' + 2) g) :=
          hg.continuous_iteratedDeriv (n' + 2) (WithTop.coe_le_coe.mpr le_top)
        have hv'_cont : Continuous (fun t : ℝ => (((1 - t) ^ n' : ℝ) : ℂ)) :=
          Complex.continuous_ofReal.comp ((continuous_const.sub continuous_id).pow n')
        have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu_d hv_d
          (hu'_cont.intervalIntegrable _ _) (hv'_cont.intervalIntegrable _ _)
        -- Notice `hibp` says `∫ u * v' = u(1)*v(1) - u(0)*v(0) - ∫ u' * v`
        have hswap : (∫ t in (0 : ℝ)..1, (((1 - t) ^ n' : ℝ) : ℂ) * iteratedDeriv (n' + 1) g t) =
            ∫ t in (0 : ℝ)..1, u t * (((1 - t) ^ n' : ℝ) : ℂ) :=
          intervalIntegral.integral_congr fun t _ => mul_comm _ _
        rw [Nat.add_sub_cancel, hswap, hibp]
        have hv1 : v 1 = 0 := by simp [v]
        have hv0 : v 0 = -((((((n' + 1 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ))) := by simp [v, one_div]
        rw [hv1, mul_zero, zero_sub, hv0, mul_neg, neg_neg]
        have hint_neg : (∫ t in (0 : ℝ)..1, iteratedDeriv (n' + 2) g t * v t) =
            -((((((n' + 1 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ)) *
              ∫ t in (0 : ℝ)..1, (((1 - t) ^ (n' + 1) : ℝ) : ℂ) * iteratedDeriv (n' + 2) g t) := by
          rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
          refine intervalIntegral.integral_congr fun t _ => ?_
          dsimp only [v]; push_cast; rw [div_eq_mul_inv]; ring
        rw [hint_neg, sub_neg_eq_add]
        have hfac_eq : (((n'.factorial : ℝ)⁻¹ : ℝ) : ℂ) * (((((n' + 1 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ)) =
            ((((n' + 1).factorial : ℝ)⁻¹ : ℝ) : ℂ) := by
          push_cast; rw [Nat.factorial_succ, Nat.cast_mul, mul_inv]; push_cast; ring
        dsimp only [u]
        calc (((n'.factorial : ℝ)⁻¹ : ℝ) : ℂ) *
              (iteratedDeriv (n' + 1) g 0 * (((((n' + 1 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ)) +
                (((((n' + 1 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ)) *
                  ∫ t in (0 : ℝ)..1, (((1 - t) ^ (n' + 1) : ℝ) : ℂ) * iteratedDeriv (n' + 2) g t) -
              ((((n' + 1).factorial : ℝ)⁻¹ : ℝ) : ℂ) * iteratedDeriv (n' + 1) g 0
            = ((((n'.factorial : ℝ)⁻¹ : ℝ) : ℂ) * (((((n' + 1 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ))) *
                iteratedDeriv (n' + 1) g 0 +
              ((((n'.factorial : ℝ)⁻¹ : ℝ) : ℂ) * (((((n' + 1 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ))) *
                (∫ t in (0 : ℝ)..1, (((1 - t) ^ (n' + 1) : ℝ) : ℂ) * iteratedDeriv (n' + 2) g t) -
              ((((n' + 1).factorial : ℝ)⁻¹ : ℝ) : ℂ) * iteratedDeriv (n' + 1) g 0 := by ring
          _ = ((((n' + 1).factorial : ℝ)⁻¹ : ℝ) : ℂ) *
                ∫ t in (0 : ℝ)..1, (((1 - t) ^ (n' + 1) : ℝ) : ℂ) * iteratedDeriv (n' + 2) g t := by
              rw [hfac_eq]; ring
  rw [hrem J hJ, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
  have hint_bd : ‖∫ t in (0 : ℝ)..1, (((1 - t) ^ (J - 1) : ℝ) : ℂ) * iteratedDeriv J g t‖ ≤
      ((J : ℝ)⁻¹) * M := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    refine (MeasureTheory.norm_integral_le_of_norm_le
      (g := fun t : ℝ => (1 - t) ^ (J - 1) * M)
      ((((continuous_const.sub continuous_id).pow (J - 1) |>.mul continuous_const).integrableOn_Icc).mono_set
        Set.Ioc_subset_Icc_self)
      ((ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun t ht => by
        have ht' : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg (by linarith [ht'.2]) _)]
        exact mul_le_mul_of_nonneg_left (hM t ht') (pow_nonneg (by linarith [ht'.2]) _)))).trans (le_of_eq ?_)
    rw [← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_mul_const]
    have hpow_int : ∫ t in (0 : ℝ)..1, (1 - t) ^ (J - 1) = (J : ℝ)⁻¹ := by
      have hsub := intervalIntegral.integral_comp_sub_left (fun s : ℝ => s ^ (J - 1)) (1 : ℝ) (a := 0) (b := 1)
      simp only [sub_zero, sub_self] at hsub
      rw [hsub, integral_pow, zero_pow (by omega), sub_zero, one_pow]
      have hJeq : ((J - 1 : ℕ) : ℝ) + 1 = (J : ℝ) := by exact_mod_cast Nat.sub_add_cancel hJ
      rw [hJeq, one_div]
    rw [hpow_int]
  have hfac_split : ((J - 1).factorial : ℝ)⁻¹ * (J : ℝ)⁻¹ = (J.factorial : ℝ)⁻¹ := by
    have h1 : J * (J - 1).factorial = J.factorial := Nat.mul_factorial_pred (by omega)
    have h2 : (J : ℝ) * ((J - 1).factorial : ℝ) = (J.factorial : ℝ) := by exact_mod_cast h1
    rw [← h2, mul_inv, mul_comm]
  calc ((J - 1).factorial : ℝ)⁻¹ * ‖∫ t in (0 : ℝ)..1, (((1 - t) ^ (J - 1) : ℝ) : ℂ) * iteratedDeriv J g t‖
      ≤ ((J - 1).factorial : ℝ)⁻¹ * ((J : ℝ)⁻¹ * M) :=
        mul_le_mul_of_nonneg_left hint_bd (inv_nonneg.mpr (Nat.cast_nonneg _))
    _ = ((J - 1).factorial : ℝ)⁻¹ * (J : ℝ)⁻¹ * M := by ring
    _ = (J.factorial : ℝ)⁻¹ * M := by rw [hfac_split]

/-- Standard basis of `Param d = Space d × ℝ` indexed by `Fin (d + 1)`. -/
private def paramBasis (d : ℕ) (a : Fin (d + 1)) : Param d :=
  Fin.lastCases ((0 : Space d), (1 : ℝ)) (fun i => (EuclideanSpace.single i (1 : ℝ), (0 : ℝ))) a

/-- Coordinates of `P : Param d` in `paramBasis d`. -/
private def paramCoord (d : ℕ) (a : Fin (d + 1)) (P : Param d) : ℝ :=
  Fin.lastCases P.2 (fun i => P.1 i) a

private lemma paramBasis_decomp (d : ℕ) (P : Param d) :
    P = ∑ a : Fin (d + 1), paramCoord d a P • paramBasis d a := by
  rw [Fin.sum_univ_castSucc]
  simp only [paramCoord, paramBasis, Fin.lastCases_last, Fin.lastCases_castSucc]
  refine Prod.ext ?_ ?_
  · simp only [Prod.fst_add, Prod.smul_fst, smul_zero, add_zero, Prod.fst_sum]
    ext i
    have hsum : ∀ s : Finset (Fin d),
        (∑ j ∈ s, P.1 j • EuclideanSpace.single j (1 : ℝ)) i = if i ∈ s then P.1 i else 0 := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply, ih]
        by_cases hia : i = a
        · subst hia; simp [ha]
        · simp [hia]
    simpa using (hsum Finset.univ).symm
  · simp [Prod.snd_sum]

private lemma paramCoord_le_norm (d : ℕ) (a : Fin (d + 1)) (P : Param d) :
    |paramCoord d a P| ≤ ‖P‖ := by
  refine Fin.lastCases ?_ ?_ a
  · simp only [paramCoord, Fin.lastCases_last]
    simpa [Real.norm_eq_abs] using norm_snd_le P
  · intro i
    simp only [paramCoord, Fin.lastCases_castSucc]
    exact (PiLp.norm_apply_le P.1 i).trans (norm_fst_le P)

private lemma paramBasis_norm (d : ℕ) (a : Fin (d + 1)) : ‖paramBasis d a‖ = 1 := by
  refine Fin.lastCases ?_ ?_ a
  · simp [paramBasis, Prod.norm_def]
  · intro i; simp [paramBasis, Prod.norm_def]

/-- Multilinear expansion of `L (fun _ => Δ)` in `paramBasis d`. -/
private lemma multilinear_eval_paramBasis {d r : ℕ}
    (L : ContinuousMultilinearMap ℝ (fun _ : Fin r => Param d) ℂ) (Δ : Param d) :
    L (fun _ => Δ) = ∑ α : Fin r → Fin (d + 1),
      (((∏ i : Fin r, paramCoord d (α i) Δ : ℝ) : ℂ)) * L (fun i => paramBasis d (α i)) := by
  have h1 : L (fun _ => Δ) = L.toMultilinearMap (fun _ => ∑ a : Fin (d + 1), paramCoord d a Δ • paramBasis d a) := by
    change L (fun _ => Δ) = L (fun _ => ∑ a : Fin (d + 1), paramCoord d a Δ • paramBasis d a)
    congr 1; funext _; exact paramBasis_decomp d Δ
  rw [h1, MultilinearMap.map_sum_finset]
  refine Finset.sum_congr rfl fun α _ => ?_
  change L (fun i => paramCoord d (α i) Δ • paramBasis d (α i)) = _
  have hsm : L (fun i : Fin r => paramCoord d (α i) Δ • paramBasis d (α i)) =
      (∏ i : Fin r, paramCoord d (α i) Δ) • L (fun i : Fin r => paramBasis d (α i)) :=
    L.map_smul_univ (fun i => paramCoord d (α i) Δ) (fun i => paramBasis d (α i))
  rw [hsm, Complex.real_smul]

/-- Multidimensional Taylor expansion of `b (W₀ + Δ)` to order `J - 1` (`1 ≤ J`). -/
private lemma taylor_paramD_bound {d : ℕ} (J : ℕ) (hJ : 1 ≤ J) {b : Param d → ℂ}
    (hb : ContDiff ℝ (∞ : WithTop ℕ∞) b) (W₀ Δ : Param d) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ W : Param d, ‖iteratedFDeriv ℝ J b W‖ ≤ M) :
    ‖b (W₀ + Δ) - ∑ r ∈ Finset.range J, (((r.factorial : ℝ)⁻¹ : ℝ) : ℂ) *
        (iteratedFDeriv ℝ r b W₀ (fun _ => Δ))‖ ≤
      ((J.factorial : ℝ)⁻¹) * M * ‖Δ‖ ^ J := by
  let g : ℝ → ℂ := fun t => b (W₀ + t • Δ)
  have hline : ContDiff ℝ (∞ : WithTop ℕ∞) (fun t : ℝ => W₀ + t • Δ) :=
    contDiff_const.add (contDiff_id.smul contDiff_const)
  have hg_cd : ContDiff ℝ (∞ : WithTop ℕ∞) g := hb.comp hline
  have hg_iter : ∀ n : ℕ, ∀ t : ℝ, iteratedDeriv n g t = iteratedFDeriv ℝ n b (W₀ + t • Δ) (fun _ => Δ) := by
    intro n
    induction n with
    | zero => intro t; simp [iteratedDeriv_zero, iteratedFDeriv_zero_apply, g]
    | succ n ih =>
      intro t
      rw [iteratedDeriv_succ, show iteratedDeriv n g = fun s => iteratedFDeriv ℝ n b (W₀ + s • Δ) (fun _ => Δ) from
        funext ih]
      have hcd_n : ContDiff ℝ (∞ : WithTop ℕ∞) (iteratedFDeriv ℝ n b) := hb.iteratedFDeriv_right (i := n) (by simp)
      have hfd_b := (hcd_n.differentiable (by simp) (W₀ + t • Δ)).hasFDerivAt
      have hfd_l : HasDerivAt (fun s : ℝ => W₀ + s • Δ) Δ t := by
        have h1 := (hasDerivAt_const t W₀).add ((hasDerivAt_id t).smul_const Δ)
        rwa [zero_add, one_smul] at h1
      have hfd_ev := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => Param d) ℂ (fun _ => Δ)).hasFDerivAt
        (x := iteratedFDeriv ℝ n b (W₀ + t • Δ))
      have hcomp := (hfd_ev.comp _ hfd_b).comp_hasDerivAt t hfd_l
      have hderiv_eq : deriv (fun s => iteratedFDeriv ℝ n b (W₀ + s • Δ) (fun _ => Δ)) t = _ := hcomp.deriv
      rw [hderiv_eq]
      simp [iteratedFDeriv_succ_eq_comp_left]; rfl
  have hg1 : g 1 = b (W₀ + Δ) := by simp [g]
  have hbd := taylor_1d_complex_bound J hJ hg_cd (mul_nonneg hM0 (pow_nonneg (norm_nonneg Δ) J)) fun t _ => by
    rw [hg_iter J t]
    refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact mul_le_mul_of_nonneg_right (hM _) (pow_nonneg (norm_nonneg Δ) J)
  rw [hg1] at hbd
  have hsum_eq : (∑ r ∈ Finset.range J, (((r.factorial : ℝ)⁻¹ : ℝ) : ℂ) * iteratedDeriv r g 0) =
      ∑ r ∈ Finset.range J, (((r.factorial : ℝ)⁻¹ : ℝ) : ℂ) * (iteratedFDeriv ℝ r b W₀ (fun _ => Δ)) :=
    Finset.sum_congr rfl fun r _ => by rw [hg_iter r 0, zero_smul, add_zero]
  rw [hsum_eq] at hbd
  simpa [mul_assoc] using hbd

/-! ### Part 2: 1D Plancherel Identity for Shifted Convolutions with Bandlimited `φ_base` -/

private lemma plancherel_1d_schwartz (h₁ h₂ : SchwartzMap ℝ ℂ) :
    ∫ t : ℝ, (𝓕⁻ h₁ : SchwartzMap ℝ ℂ) t * star ((𝓕⁻ h₂ : SchwartzMap ℝ ℂ) t) =
      ∫ ρ : ℝ, h₁ ρ * star (h₂ ρ) := by
  have hinv_eq : ∀ h : SchwartzMap ℝ ℂ, ∀ t : ℝ,
      (𝓕⁻ h : SchwartzMap ℝ ℂ) t = ∫ ρ : ℝ, h ρ * ePhase (t * ρ) := fun h t => by
    rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq]
    refine integral_congr_ae (Eventually.of_forall fun ρ => ?_)
    dsimp only
    rw [Circle.smul_def, smul_eq_mul, Real.fourierChar_apply, mul_comm, RCLike.inner_apply, conj_trivial]
    unfold ePhase; congr 1; congr 1; push_cast; ring
  have hstar_eq : ∀ t : ℝ, star ((𝓕⁻ h₂ : SchwartzMap ℝ ℂ) t) =
      ∫ ρ : ℝ, star (h₂ ρ) * ePhase (-(t * ρ)) := fun t => by
    rw [hinv_eq h₂ t]
    have hint : Integrable (fun ρ : ℝ => h₂ ρ * ePhase (t * ρ)) volume :=
      h₂.integrable.norm.mono'
        (h₂.continuous.mul (continuous_ePhase_t.comp (continuous_const.mul continuous_id))).aestronglyMeasurable
        (Eventually.of_forall fun ρ => by rw [norm_mul, norm_ePhase_t, mul_one])
    have hcomm := Complex.conjCLE.toContinuousLinearMap.integral_comp_comm hint
    change Complex.conjCLE.toContinuousLinearMap (∫ ρ : ℝ, h₂ ρ * ePhase (t * ρ)) = _
    rw [← hcomm]
    refine integral_congr_ae (Eventually.of_forall fun ρ => ?_)
    change star (h₂ ρ * ePhase (t * ρ)) = _
    rw [star_mul', ← ePhase_neg_t]
  have h1 : ∀ t : ℝ, (𝓕⁻ h₁ : SchwartzMap ℝ ℂ) t * star ((𝓕⁻ h₂ : SchwartzMap ℝ ℂ) t) =
      ∫ ρ : ℝ, star (h₂ ρ) * ((𝓕⁻ h₁ : SchwartzMap ℝ ℂ) t * ePhase (-(t * ρ))) := fun t => by
    rw [hstar_eq t, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun ρ => by ring)
  rw [integral_congr_ae (Eventually.of_forall h1)]
  have hprod_int : Integrable (fun p : ℝ × ℝ =>
      star (h₂ p.2) * ((𝓕⁻ h₁ : SchwartzMap ℝ ℂ) p.1 * ePhase (-(p.1 * p.2)))) (volume.prod volume) := by
    refine ((𝓕⁻ h₁ : SchwartzMap ℝ ℂ).integrable.norm.mul_prod h₂.integrable.norm).mono' ?_ (Eventually.of_forall fun p => ?_)
    · exact ((Complex.conjCLE.continuous.comp (h₂.continuous.comp continuous_snd)).mul
        (((𝓕⁻ h₁ : SchwartzMap ℝ ℂ).continuous.comp continuous_fst).mul
          (continuous_ePhase_t.comp (continuous_fst.mul continuous_snd).neg))).aestronglyMeasurable
    · exact le_of_eq (by rw [norm_mul, norm_mul, norm_star, norm_ePhase_t]; ring)
  rw [integral_integral_swap hprod_int]
  refine integral_congr_ae (Eventually.of_forall fun ρ => ?_)
  dsimp only
  rw [integral_const_mul]
  have hft : (∫ t : ℝ, (𝓕⁻ h₁ : SchwartzMap ℝ ℂ) t * ePhase (-(t * ρ))) = h₁ ρ := by
    change fourier1_t (fun t => (𝓕⁻ h₁ : SchwartzMap ℝ ℂ) t) ρ = h₁ ρ
    rw [fourier1_eq_schwartz_t, FourierTransform.fourier_fourierInv_eq]
  rw [hft, mul_comm]

/-- Shifted-convolution 1D Plancherel identity for `φ_base : 𝓢(ℝ, ℂ)` with compact Fourier support
and compactly supported continuous `f, g : ℝ → ℂ`! -/
private lemma plancherel_1d_conv_inner (φ_base : SchwartzMap ℝ ℂ)
    (hφ_supp : HasCompactSupport (fun ρ : ℝ => fourier1_t (fun t => φ_base t) ρ))
    {f g : ℝ → ℂ} (hf_cont : Continuous f) (hf_cs : HasCompactSupport f)
    (hg_cont : Continuous g) (hg_cs : HasCompactSupport g) (τ₁ τ₂ : ℝ) :
    ∫ t : ℝ, (∫ s : ℝ, φ_base (t - τ₁ - s) * f s) * star (∫ s : ℝ, φ_base (t - τ₂ - s) * g s) =
      ∫ ρ : ℝ, (((‖fourier1_t (fun t => φ_base t) ρ‖ ^ 2 : ℝ) : ℂ)) *
        fourier1_t f ρ * star (fourier1_t g ρ) * ePhase (ρ * (τ₂ - τ₁)) := by
  -- Helper: for any compactly supported continuous `u`, `ρ ↦ fourier1_t u ρ` is `ContDiff ℝ ∞`!
  have hft_cd : ∀ u : ℝ → ℂ, Continuous u → HasCompactSupport u →
      ContDiff ℝ (∞ : WithTop ℕ∞) (fun ρ : ℝ => fourier1_t u ρ) := by
    intro u hu_cont hu_cs
    -- Prove `HasDerivAt (fun ρ => ∫ s, (-2πi s)^n * u s * ePhase (-(s * ρ))) ...` for all `n`!
    let Dn : ℕ → ℝ → ℂ := fun n ρ => ∫ s : ℝ, (-(2 * (Real.pi : ℂ) * Complex.I * (s : ℂ))) ^ n * u s * ePhase (-(s * ρ))
    have hDn_deriv : ∀ n ρ, HasDerivAt (Dn n) (Dn (n + 1) ρ) ρ := by
      intro n ρ
      have hbd_int : ∀ k : ℕ, Integrable (fun s : ℝ =>
          ‖(-(2 * (Real.pi : ℂ) * Complex.I * (s : ℂ))) ^ k * u s‖) volume := fun k =>
        ((((continuous_const.mul Complex.continuous_ofReal).neg.pow k).mul hu_cont).norm).integrable_of_hasCompactSupport
          hu_cs.mul_left.norm
      refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (F := fun (r : ℝ) (s : ℝ) => (-(2 * (Real.pi : ℂ) * Complex.I * (s : ℂ))) ^ n * u s * ePhase (-(s * r)))
        (F' := fun (r : ℝ) (s : ℝ) => (-(2 * (Real.pi : ℂ) * Complex.I * (s : ℂ))) ^ (n + 1) * u s * ePhase (-(s * r)))
        (bound := fun (s : ℝ) => ‖(-(2 * (Real.pi : ℂ) * Complex.I * (s : ℂ))) ^ (n + 1) * u s‖)
        (s := Set.univ) (x₀ := ρ) Filter.univ_mem ?_ ?_ ?_ ?_ (hbd_int (n + 1)) ?_).2
      · exact Eventually.of_forall fun r =>
          ((((continuous_const.mul Complex.continuous_ofReal).neg.pow n).mul hu_cont).mul
            (continuous_ePhase_t.comp (continuous_id.mul continuous_const).neg)).aestronglyMeasurable
      · exact (hbd_int n).mono'
          ((((continuous_const.mul Complex.continuous_ofReal).neg.pow n).mul hu_cont).mul
            (continuous_ePhase_t.comp (continuous_id.mul continuous_const).neg)).aestronglyMeasurable
          (Eventually.of_forall fun s => by rw [norm_mul, norm_ePhase_t, mul_one])
      · exact ((((continuous_const.mul Complex.continuous_ofReal).neg.pow (n + 1)).mul hu_cont).mul
          (continuous_ePhase_t.comp (continuous_id.mul continuous_const).neg)).aestronglyMeasurable
      · exact Eventually.of_forall fun s r _ => by rw [norm_mul, norm_ePhase_t, mul_one]
      · refine Eventually.of_forall fun s r _ => ?_
        have he : HasDerivAt (fun x : ℝ => ePhase (-(s * x)))
            (ePhase (-(s * r)) * (-(2 * (Real.pi : ℂ) * Complex.I * (s : ℂ)))) r := by
          unfold ePhase
          have hlin : HasDerivAt (fun x : ℝ => (2 * (Real.pi : ℂ) * Complex.I) * ((-(s * x) : ℝ) : ℂ))
              (-(2 * (Real.pi : ℂ) * Complex.I * (s : ℂ))) r := by
            have h1 : HasDerivAt (fun x : ℝ => -(s * x)) (-s) r := by
              convert (hasDerivAt_id' r).const_mul (-s) using 1
              · funext x; ring
              · ring
            convert (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt r h1).const_mul (2 * (Real.pi : ℂ) * Complex.I) using 1
            · funext x; rfl
            · rw [Complex.ofRealCLM_apply, Complex.ofReal_neg]; ring
          exact hlin.cexp
        convert he.const_mul ((-(2 * (Real.pi : ℂ) * Complex.I * (s : ℂ))) ^ n * u s) using 1
        rw [pow_succ]; ring
    have hDn_cd : ∀ m n : ℕ, ContDiff ℝ (m : WithTop ℕ∞) (Dn n) := by
      intro m
      induction m with
      | zero => intro n; exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun ρ => (hDn_deriv n ρ).continuousAt)
      | succ m ih =>
        intro n
        rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
        refine ⟨fun ρ => (hDn_deriv n ρ).differentiableAt, fun h => absurd h (by simp), ?_⟩
        have heq : deriv (Dn n) = Dn (n + 1) := funext fun ρ => (hDn_deriv n ρ).deriv
        rw [heq]; exact ih (n + 1)
    have h0 : (fun ρ : ℝ => fourier1_t u ρ) = Dn 0 := by funext ρ; simp [Dn, fourier1_t]
    rw [h0, contDiff_infty]; exact fun m => hDn_cd m 0
  -- Build Schwartz functions `h₁, h₂` with `𝓕⁻ h₁ t = ∫ s, φ_base (t - τ₁ - s) * f s`!
  have hFφ_cd : ContDiff ℝ (∞ : WithTop ℕ∞) (fun ρ : ℝ => fourier1_t (fun t => φ_base t) ρ) := by
    have h : (fun ρ : ℝ => fourier1_t (fun t => φ_base t) ρ) = fun ρ => (𝓕 φ_base : SchwartzMap ℝ ℂ) ρ :=
      funext (fourier1_eq_schwartz_t φ_base)
    rw [h]; exact (𝓕 φ_base).smooth'
  let mkH : (ℝ → ℂ) → ℝ → ℝ → ℂ := fun u τ ρ =>
    fourier1_t (fun t => φ_base t) ρ * fourier1_t u ρ * ePhase (-(τ * ρ))
  have hmkH_sch : ∀ (u : ℝ → ℂ) (τ : ℝ), Continuous u → HasCompactSupport u →
      ∃ h : SchwartzMap ℝ ℂ,
        (∀ ρ, h ρ = mkH u τ ρ) ∧
        (∀ t, (𝓕⁻ h : SchwartzMap ℝ ℂ) t = ∫ s : ℝ, φ_base (t - τ - s) * u s) := by
    intro u τ hu_cont hu_cs
    have hcd : ContDiff ℝ (∞ : WithTop ℕ∞) (mkH u τ) := by
      have he_cd : ContDiff ℝ (∞ : WithTop ℕ∞) (fun ρ : ℝ => ePhase (-(τ * ρ))) := by
        unfold ePhase
        exact Complex.contDiff_exp.comp (contDiff_const.mul (Complex.ofRealLI.contDiff.comp
          (contDiff_const.mul contDiff_id).neg))
      exact (hFφ_cd.mul (hft_cd u hu_cont hu_cs)).mul he_cd
    have hcs : HasCompactSupport (mkH u τ) := hφ_supp.mul_right.mul_right
    let h : SchwartzMap ℝ ℂ := hcs.toSchwartzMap hcd
    refine ⟨h, fun _ => rfl, fun t => ?_⟩
    have hinv : (𝓕⁻ h : SchwartzMap ℝ ℂ) t = ∫ ρ : ℝ, mkH u τ ρ * ePhase (t * ρ) := by
      rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq]
      refine integral_congr_ae (Eventually.of_forall fun ρ => ?_)
      dsimp only
      rw [Circle.smul_def, smul_eq_mul, Real.fourierChar_apply, mul_comm, RCLike.inner_apply, conj_trivial]
      change mkH u τ ρ * _ = _
      unfold ePhase; congr 1; congr 1; push_cast; ring
    rw [hinv]
    have h1 : ∀ s : ℝ, φ_base (t - τ - s) * u s =
        ∫ ρ : ℝ, fourier1_t (fun r => φ_base r) ρ * (u s * ePhase (-(s * ρ))) * ePhase (-(τ * ρ)) * ePhase (t * ρ) := by
      intro s
      rw [← fourier1_inv_t φ_base (t - τ - s), ← integral_mul_const]
      refine integral_congr_ae (Eventually.of_forall fun ρ => ?_)
      dsimp only
      have hph : ePhase ((t - τ - s) * ρ) = ePhase (-(s * ρ)) * ePhase (-(τ * ρ)) * ePhase (t * ρ) := by
        rw [← ePhase_add_t, ← ePhase_add_t]; congr 1; ring
      rw [hph]; ring
    rw [integral_congr_ae (Eventually.of_forall h1)]
    have hFφ_int : Integrable (fun ρ : ℝ => ‖fourier1_t (fun r => φ_base r) ρ‖) volume := by
      have heq : (fun ρ : ℝ => ‖fourier1_t (fun r => φ_base r) ρ‖) = fun ρ => ‖(𝓕 φ_base : SchwartzMap ℝ ℂ) ρ‖ :=
        funext fun ρ => congrArg norm (fourier1_eq_schwartz_t φ_base ρ)
      rw [heq]; exact (𝓕 φ_base).integrable.norm
    have hprod_int : Integrable (fun p : ℝ × ℝ =>
        fourier1_t (fun r => φ_base r) p.2 * (u p.1 * ePhase (-(p.1 * p.2))) * ePhase (-(τ * p.2)) * ePhase (t * p.2))
        (volume.prod volume) := by
      refine ((hu_cont.norm.integrable_of_hasCompactSupport hu_cs.norm).mul_prod hFφ_int).mono' ?_ (Eventually.of_forall fun p => ?_)
      · exact ((((hFφ_cd.continuous.comp continuous_snd).mul
          ((hu_cont.comp continuous_fst).mul (continuous_ePhase_t.comp (continuous_fst.mul continuous_snd).neg))).mul
          (continuous_ePhase_t.comp (continuous_const.mul continuous_snd).neg)).mul
          (continuous_ePhase_t.comp (continuous_const.mul continuous_snd))).aestronglyMeasurable
      · exact le_of_eq (by
          have h1' : ‖u p.1 * ePhase (-(p.1 * p.2))‖ = ‖u p.1‖ := by rw [norm_mul, norm_ePhase_t, mul_one]
          rw [norm_mul, norm_mul, norm_mul, h1', norm_ePhase_t, norm_ePhase_t]; ring)
    rw [integral_integral_swap hprod_int]
    refine integral_congr_ae (Eventually.of_forall fun ρ => ?_)
    dsimp only [mkH]
    rw [integral_mul_const, integral_mul_const, integral_const_mul]; rfl
  obtain ⟨h₁, hh₁_eq, hh₁_inv⟩ := hmkH_sch f τ₁ hf_cont hf_cs
  obtain ⟨h₂, hh₂_eq, hh₂_inv⟩ := hmkH_sch g τ₂ hg_cont hg_cs
  have hlhs : (∫ t : ℝ, (∫ s : ℝ, φ_base (t - τ₁ - s) * f s) * star (∫ s : ℝ, φ_base (t - τ₂ - s) * g s)) =
      ∫ t : ℝ, (𝓕⁻ h₁ : SchwartzMap ℝ ℂ) t * star ((𝓕⁻ h₂ : SchwartzMap ℝ ℂ) t) :=
    integral_congr_ae (Eventually.of_forall fun t => by dsimp only; rw [hh₁_inv t, hh₂_inv t])
  rw [hlhs, plancherel_1d_schwartz h₁ h₂]
  refine integral_congr_ae (Eventually.of_forall fun ρ => ?_)
  dsimp only
  rw [hh₁_eq ρ, hh₂_eq ρ]
  dsimp only [mkH]
  rw [star_mul', star_mul', ← ePhase_neg_t, neg_neg]
  have hmul_conj : fourier1_t (fun t => φ_base t) ρ * star (fourier1_t (fun t => φ_base t) ρ) =
      ((‖fourier1_t (fun t => φ_base t) ρ‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj']; norm_cast
  have hph : ePhase (-(τ₁ * ρ)) * ePhase (τ₂ * ρ) = ePhase (ρ * (τ₂ - τ₁)) := by
    rw [← ePhase_add_t]; congr 1; ring
  calc fourier1_t (fun t => φ_base t) ρ * fourier1_t f ρ * ePhase (-(τ₁ * ρ)) *
        (star (fourier1_t (fun t => φ_base t) ρ) * star (fourier1_t g ρ) * ePhase (τ₂ * ρ))
      = (fourier1_t (fun t => φ_base t) ρ * star (fourier1_t (fun t => φ_base t) ρ)) *
          fourier1_t f ρ * star (fourier1_t g ρ) * (ePhase (-(τ₁ * ρ)) * ePhase (τ₂ * ρ)) := by ring
    _ = _ := by rw [hmul_conj, hph]

end

end StepTaylorHD
end

section
open Finset MeasureTheory Set Classical Filter FourierTransform ZeroLossLocalSmoothing ZeroLossLocalSmoothing.Proofs
open scoped ENNReal ContDiff RealInnerProductSpace FourierTransform SchwartzMap BigOperators

namespace SliceFourierHD

noncomputable section

private abbrev EdS (d : ℕ) := WithLp 2 (Space d × ℝ)
private def ofEdS (d : ℕ) : EdS d ≃L[ℝ] Param d := WithLp.prodContinuousLinearEquiv 2 ℝ (Space d) ℝ
private def toEdS (d : ℕ) : Param d ≃L[ℝ] EdS d := (ofEdS d).symm

private def fourierD_s {d : ℕ} (f : Param d → ℂ) (ξ : Space d) (τ : ℝ) : ℂ :=
  ∫ P : Param d, f P * ePhase (-(inner ℝ P.1 ξ + P.2 * τ))

private def fourier1_s (f : ℝ → ℂ) (ρ : ℝ) : ℂ :=
  ∫ t : ℝ, f t * ePhase (-(t * ρ))

private lemma ePhase_add_s (a b : ℝ) : ePhase (a + b) = ePhase a * ePhase b := by
  unfold ePhase; push_cast; rw [← Complex.exp_add]; congr 1; ring

private lemma norm_ePhase_s (a : ℝ) : ‖ePhase a‖ = 1 := by
  unfold ePhase
  have harg : 2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) = ((2 * Real.pi * a : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]

private lemma continuous_ePhase_s : Continuous ePhase := by
  unfold ePhase
  exact Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)

private lemma fourierD_eq_fourier_EdS {d : ℕ} (f : Param d → ℂ) (ξ : Space d) (τ : ℝ) :
    fourierD_s f ξ τ = 𝓕 (fun w : EdS d => f ((ofEdS d) w)) ((toEdS d) (ξ, τ)) := by
  unfold fourierD_s
  rw [Real.fourier_eq]
  have hmp : MeasurePreserving (WithLp.ofLp : EdS d → Param d) volume volume :=
    WithLp.volume_preserving_ofLp (Space d) ℝ
  have hcomp := (hmp.integral_comp (ofEdS d).toHomeomorph.toMeasurableEquiv.measurableEmbedding
    (fun z : Param d => f z * ePhase (-(inner ℝ z.1 ξ + z.2 * τ)))).symm
  rw [hcomp]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  dsimp only
  rw [Circle.smul_def, smul_eq_mul, Real.fourierChar_apply, mul_comm, WithLp.prod_inner_apply]
  simp only [RCLike.inner_apply, conj_trivial]
  unfold ePhase ofEdS toEdS
  congr 2; push_cast
  change 2 * (Real.pi : ℂ) * Complex.I * -((inner ℝ w.ofLp.1 ξ : ℂ) + (w.ofLp.2 : ℂ) * (τ : ℂ)) =
    2 * (Real.pi : ℂ) * -((inner ℝ w.ofLp.1 ξ : ℂ) + (τ : ℂ) * (w.ofLp.2 : ℂ)) * Complex.I
  ring

private lemma fourierD_inv_s {d : ℕ} (f : SchwartzMap (Param d) ℂ) (P : Param d) :
    ∫ ζ : Param d, fourierD_s (fun z => f z) ζ.1 ζ.2 * ePhase (inner ℝ P.1 ζ.1 + P.2 * ζ.2) = f P := by
  let g : SchwartzMap (EdS d) ℂ := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (ofEdS d) f
  have hmp : MeasurePreserving (WithLp.ofLp : EdS d → Param d) volume volume :=
    WithLp.volume_preserving_ofLp (Space d) ℝ
  have hcomp := (hmp.integral_comp (ofEdS d).toHomeomorph.toMeasurableEquiv.measurableEmbedding
    (fun ζ : Param d => fourierD_s (fun z => f z) ζ.1 ζ.2 * ePhase (inner ℝ P.1 ζ.1 + P.2 * ζ.2))).symm
  rw [hcomp]
  have hpt : (fun w : EdS d => fourierD_s (fun z => f z) ((ofEdS d) w).1 ((ofEdS d) w).2 *
      ePhase (inner ℝ P.1 ((ofEdS d) w).1 + P.2 * ((ofEdS d) w).2)) =
      fun w => Real.fourierChar (inner ℝ w ((toEdS d) P)) • (𝓕 g : SchwartzMap (EdS d) ℂ) w := by
    funext w
    have hft : fourierD_s (fun z => f z) ((ofEdS d) w).1 ((ofEdS d) w).2 = (𝓕 g : SchwartzMap (EdS d) ℂ) w := by
      rw [fourierD_eq_fourier_EdS, SchwartzMap.fourier_coe]
      have h1 : (toEdS d) (((ofEdS d) w).1, ((ofEdS d) w).2) = w := (ofEdS d).symm_apply_apply w
      rw [h1]; rfl
    rw [hft, Circle.smul_def, smul_eq_mul, Real.fourierChar_apply, mul_comm, WithLp.prod_inner_apply]
    simp only [RCLike.inner_apply, conj_trivial]
    unfold ePhase ofEdS toEdS
    congr 2; push_cast
    have hcomm : inner ℝ w.ofLp.1 P.1 = inner ℝ P.1 w.ofLp.1 := real_inner_comm _ _
    change 2 * (Real.pi : ℂ) * Complex.I * ((inner ℝ P.1 w.ofLp.1 : ℂ) + (P.2 : ℂ) * (w.ofLp.2 : ℂ)) =
      2 * (Real.pi : ℂ) * ((inner ℝ w.ofLp.1 P.1 : ℂ) + (P.2 : ℂ) * (w.ofLp.2 : ℂ)) * Complex.I
    rw [hcomm]; ring
  have hrew_int : (∫ x : EdS d, fourierD_s (fun z => f z) x.ofLp.1 x.ofLp.2 * ePhase (inner ℝ P.1 x.ofLp.1 + P.2 * x.ofLp.2)) =
      ∫ w : EdS d, Real.fourierChar (inner ℝ w ((toEdS d) P)) • (𝓕 g : SchwartzMap (EdS d) ℂ) w := by
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    exact congrFun hpt w
  rw [hrew_int]
  have hinv : 𝓕⁻ (𝓕 g : SchwartzMap (EdS d) ℂ) = g := FourierTransform.fourierInv_fourier_eq g
  have hev := congrFun (congrArg DFunLike.coe hinv) ((toEdS d) P)
  have hrew : (𝓕⁻ (𝓕 g : SchwartzMap (EdS d) ℂ) : SchwartzMap (EdS d) ℂ) ((toEdS d) P) =
      ∫ w : EdS d, Real.fourierChar (inner ℝ w ((toEdS d) P)) • (𝓕 g : SchwartzMap (EdS d) ℂ) w := by
    rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq]
  rw [← hrew, hev]
  change f ((ofEdS d) ((toEdS d) P)) = f P
  unfold toEdS; rw [(ofEdS d).apply_symm_apply]

private lemma paramD_integrable_of_schwartz_s {d : ℕ} (f : SchwartzMap (Param d) ℂ) :
    Integrable (fun W : Param d => f W) volume := by
  let e := WithLp.volume_preserving_ofLp (Space d) ℝ
  let fE : SchwartzMap (EdS d) ℂ :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (ofEdS d) f
  exact (e.integrable_comp_emb (ofEdS d).toHomeomorph.measurableEmbedding).mp fE.integrable

private lemma fourier_EdS_mul_conj_eq {d : ℕ} (g_Ed : SchwartzMap (EdS d) ℂ) (w : EdS d) :
    𝓕 (fun z : EdS d => g_Ed z * star (g_Ed z)) w =
      ∫ ζ : EdS d, (𝓕 g_Ed : SchwartzMap (EdS d) ℂ) ζ * star ((𝓕 g_Ed : SchwartzMap (EdS d) ℂ) (ζ - w)) := by
  have hinv_g : ∀ z : EdS d, g_Ed z =
      ∫ ζ : EdS d, Real.fourierChar (inner ℝ ζ z) • (𝓕 g_Ed : SchwartzMap (EdS d) ℂ) ζ := by
    intro z
    have hinv : 𝓕⁻ (𝓕 g_Ed : SchwartzMap (EdS d) ℂ) = g_Ed := FourierTransform.fourierInv_fourier_eq g_Ed
    have h1 := congrFun (congrArg DFunLike.coe hinv) z
    rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq] at h1
    exact h1.symm
  rw [Real.fourier_eq]
  have hsub : ∀ z : EdS d, Real.fourierChar (-inner ℝ z w) • (g_Ed z * star (g_Ed z)) =
      ∫ ζ : EdS d, (𝓕 g_Ed : SchwartzMap (EdS d) ℂ) ζ *
        (star (g_Ed z) * Real.fourierChar (inner ℝ z (ζ - w))) := by
    intro z
    nth_rw 1 [hinv_g z]
    rw [Circle.smul_def, smul_eq_mul, ← integral_mul_const, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun ζ => ?_)
    dsimp only
    have hph : (Real.fourierChar (-inner ℝ z w) : ℂ) * (Real.fourierChar (inner ℝ ζ z) : ℂ) =
        (Real.fourierChar (inner ℝ z (ζ - w)) : ℂ) := by
      rw [Real.fourierChar_apply, Real.fourierChar_apply, Real.fourierChar_apply, ← Complex.exp_add]
      congr 1; rw [inner_sub_right, real_inner_comm ζ z]; push_cast; ring
    have h1 : (Real.fourierChar (-inner ℝ z w) : ℂ) *
        (((Real.fourierChar (inner ℝ ζ z) : ℂ) * (𝓕 g_Ed : SchwartzMap (EdS d) ℂ) ζ) * star (g_Ed z)) =
        (𝓕 g_Ed : SchwartzMap (EdS d) ℂ) ζ *
          (star (g_Ed z) * ((Real.fourierChar (-inner ℝ z w) : ℂ) * (Real.fourierChar (inner ℝ ζ z) : ℂ))) := by
      generalize (Real.fourierChar (-inner ℝ z w) : ℂ) = e1
      generalize (Real.fourierChar (inner ℝ ζ z) : ℂ) = e2
      generalize (𝓕 g_Ed : SchwartzMap (EdS d) ℂ) ζ = a1
      generalize star (g_Ed z) = a2
      ring
    rw [Circle.smul_def, smul_eq_mul, h1, hph]
  rw [integral_congr_ae (Eventually.of_forall hsub)]
  have hprod_int : Integrable (fun p : EdS d × EdS d =>
      (𝓕 g_Ed : SchwartzMap (EdS d) ℂ) p.2 *
        (star (g_Ed p.1) * Real.fourierChar (inner ℝ p.1 (p.2 - w)))) (volume.prod volume) := by
    refine (g_Ed.integrable.norm.mul_prod (𝓕 g_Ed : SchwartzMap (EdS d) ℂ).integrable.norm).mono' ?_
      (Eventually.of_forall fun p => ?_)
    · have hc1 : Continuous (fun p : EdS d × EdS d => (𝓕 g_Ed : SchwartzMap (EdS d) ℂ) p.2) :=
        (𝓕 g_Ed).continuous.comp continuous_snd
      have hc2 : Continuous (fun p : EdS d × EdS d => star (g_Ed p.1)) :=
        Complex.conjCLE.continuous.comp (g_Ed.continuous.comp continuous_fst)
      have hc3 : Continuous (fun p : EdS d × EdS d => (Real.fourierChar (inner ℝ p.1 (p.2 - w)) : ℂ)) :=
        (continuous_subtypeVal.comp Real.continuous_fourierChar).comp
          (continuous_fst.inner (continuous_snd.sub continuous_const))
      exact (hc1.mul (hc2.mul hc3)).aestronglyMeasurable
    · exact le_of_eq (by
        have hn : ‖(Real.fourierChar (inner ℝ p.1 (p.2 - w)) : ℂ)‖ = 1 := Circle.norm_coe _
        rw [norm_mul, norm_mul, norm_star, hn, mul_one, mul_comm])
  rw [integral_integral_swap hprod_int]
  refine integral_congr_ae (Eventually.of_forall fun ζ => ?_)
  dsimp only
  rw [integral_const_mul]
  congr 1
  have hft_eq : (𝓕 g_Ed : SchwartzMap (EdS d) ℂ) (ζ - w) =
      ∫ z : EdS d, Real.fourierChar (-inner ℝ z (ζ - w)) • g_Ed z := by
    rw [SchwartzMap.fourier_coe, Real.fourier_eq]
  rw [hft_eq]
  have hint_z : Integrable (fun z : EdS d => Real.fourierChar (-inner ℝ z (ζ - w)) • g_Ed z) volume := by
    refine g_Ed.integrable.norm.mono' ?_ (Eventually.of_forall fun z => ?_)
    · exact (((continuous_subtypeVal.comp Real.continuous_fourierChar).comp
        (continuous_id.inner continuous_const).neg).mul g_Ed.continuous).aestronglyMeasurable
    · rw [Circle.smul_def, smul_eq_mul, norm_mul, Circle.norm_coe, one_mul]
  have hcomm := Complex.conjCLE.toContinuousLinearMap.integral_comp_comm hint_z
  rw [show star (∫ z : EdS d, Real.fourierChar (-inner ℝ z (ζ - w)) • g_Ed z) =
      Complex.conjCLE.toContinuousLinearMap (∫ z : EdS d, Real.fourierChar (-inner ℝ z (ζ - w)) • g_Ed z) from rfl,
    ← hcomm]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  dsimp only
  change star (g_Ed z) * (Real.fourierChar (inner ℝ z (ζ - w)) : ℂ) =
    star (Real.fourierChar (-inner ℝ z (ζ - w)) • g_Ed z)
  rw [Circle.smul_def, smul_eq_mul, star_mul', mul_comm (star (g_Ed z)), Real.fourierChar_apply, Real.fourierChar_apply]
  congr 1; rw [Complex.star_def, ← Complex.exp_conj]
  congr 1; simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]; push_cast; ring

set_option maxHeartbeats 600000 in
/-- Construct a nonnegative real Schwartz kernel `β : 𝓢(Param d, ℂ)` with `∫ β = 1` and
`supp (fourierD β) ⊆ {‖ξ‖ ≤ δ ∧ |τ| ≤ δ}` for any `d : ℕ` and `δ > 0`. -/
private lemma exists_pos_schwartz_kernel_d (d : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ β : SchwartzMap (Param d) ℂ,
      (∀ W, (β W).im = 0 ∧ 0 ≤ (β W).re) ∧
      (∫ W : Param d, (β W).re = 1) ∧
      (∀ ξ : Space d, ∀ τ : ℝ, fourierD_s (fun W => β W) ξ τ ≠ 0 → ‖ξ‖ ≤ δ ∧ |τ| ≤ δ) := by
  let b1 : ContDiffBump (0 : Space d) := ⟨δ / 4, δ / 2, by positivity, by linarith⟩
  let b2 : ContDiffBump (0 : ℝ) := ⟨δ / 4, δ / 2, by positivity, by linarith⟩
  let h_raw : EdS d → ℂ := fun w => ((b1 ((ofEdS d) w).1 * b2 ((ofEdS d) w).2 : ℝ) : ℂ)
  have hh_cd : ContDiff ℝ (∞ : WithTop ℕ∞) h_raw :=
    Complex.ofRealLI.contDiff.comp
      ((b1.contDiff.comp (contDiff_fst.comp (ofEdS d).contDiff)).mul
        (b2.contDiff.comp (contDiff_snd.comp (ofEdS d).contDiff)))
  have hh_cs : HasCompactSupport h_raw := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : EdS d) (2 * δ)) ?_
    intro w hw
    simp only [Function.mem_support, ne_eq, h_raw, Complex.ofReal_eq_zero, mul_eq_zero, not_or] at hw
    have h1 : ‖((ofEdS d) w).1‖ < δ / 2 := by
      have hm : ((ofEdS d) w).1 ∈ Function.support (b1 : Space d → ℝ) := hw.1
      rw [b1.support_eq, Metric.mem_ball, dist_zero_right] at hm; exact hm
    have h2 : |((ofEdS d) w).2| < δ / 2 := by
      have hm : ((ofEdS d) w).2 ∈ Function.support (b2 : ℝ → ℝ) := hw.2
      rw [b2.support_eq, Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hm; exact hm
    rw [Metric.mem_closedBall, dist_zero_right]
    have hnsq : ‖w‖ ^ 2 = ‖((ofEdS d) w).1‖ ^ 2 + |((ofEdS d) w).2| ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, WithLp.prod_inner_apply, real_inner_self_eq_norm_sq]
      simp [ofEdS, sq_abs]
    have hsq : ‖w‖ ^ 2 ≤ (2 * δ) ^ 2 := by nlinarith [norm_nonneg ((ofEdS d) w).1, abs_nonneg ((ofEdS d) w).2]
    exact (sq_le_sq₀ (norm_nonneg w) (by positivity)).mp hsq
  let h_sch : SchwartzMap (EdS d) ℂ := hh_cs.toSchwartzMap hh_cd
  let g_Ed : SchwartzMap (EdS d) ℂ := 𝓕⁻ h_sch
  let g : SchwartzMap (Param d) ℂ := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (toEdS d) g_Ed
  have hg_ft : ∀ ξ : Space d, ∀ τ : ℝ, fourierD_s (fun W => g W) ξ τ = h_raw ((toEdS d) (ξ, τ)) := by
    intro ξ τ
    rw [fourierD_eq_fourier_EdS]
    have hfun : (fun w : EdS d => g ((ofEdS d) w)) = (𝓕⁻ h_sch : SchwartzMap (EdS d) ℂ) := by
      funext w; simp [g, g_Ed, toEdS, ofEdS]
    rw [hfun, ← SchwartzMap.fourier_coe, FourierTransform.fourier_fourierInv_eq]; rfl
  have hg_supp : ∀ ξ : Space d, ∀ τ : ℝ, fourierD_s (fun W => g W) ξ τ ≠ 0 → ‖ξ‖ ≤ δ / 2 ∧ |τ| ≤ δ / 2 := by
    intro ξ τ hne
    rw [hg_ft] at hne
    have hne' : ((b1 ξ * b2 τ : ℝ) : ℂ) ≠ 0 := by simpa [h_raw, ofEdS, toEdS] using hne
    simp only [ne_eq, Complex.ofReal_eq_zero, mul_eq_zero, not_or] at hne'
    have h1 : ‖ξ‖ < δ / 2 := by
      have hm : ξ ∈ Function.support (b1 : Space d → ℝ) := hne'.1
      rw [b1.support_eq, Metric.mem_ball, dist_zero_right] at hm; exact hm
    have h2 : |τ| < δ / 2 := by
      have hm : τ ∈ Function.support (b2 : ℝ → ℝ) := hne'.2
      rw [b2.support_eq, Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hm; exact hm
    exact ⟨h1.le, h2.le⟩
  let g_conj : SchwartzMap (Param d) ℂ := SchwartzMap.postcompCLM Complex.conjCLE.toContinuousLinearMap g
  let β0 : SchwartzMap (Param d) ℂ := SchwartzMap.smulLeftCLM ℂ (fun W => g W) g_conj
  have hβ0_apply : ∀ W : Param d, β0 W = ((‖g W‖ ^ 2 : ℝ) : ℂ) := fun W => by
    have h := congrFun (SchwartzMap.smulLeftCLM_apply (F := ℂ) g.hasTemperateGrowth g_conj) W
    change β0 W = _
    rw [h]; change g W * star (g W) = _; rw [Complex.star_def, Complex.mul_conj']; norm_cast
  have hg0_pos : 0 < ‖g 0‖ := by
    -- `g 0 = ∫ w, h_raw w > 0` since `h_raw` is nonnegative real and `1` on `ball 0 (δ/4) × (-δ/4, δ/4)`!
    have h0 : g 0 = ∫ ζ : Param d, ((b1 ζ.1 * b2 ζ.2 : ℝ) : ℂ) := by
      rw [← fourierD_inv_s g 0]
      refine integral_congr_ae (Eventually.of_forall fun ζ => ?_)
      dsimp only
      rw [hg_ft, Prod.fst_zero, Prod.snd_zero, inner_zero_left, zero_mul, add_zero]
      have he0 : ePhase 0 = 1 := by simp [ePhase]
      rw [he0, mul_one]; rfl
    have hint_r : Integrable (fun ζ : Param d => b1 ζ.1 * b2 ζ.2) volume :=
      (b1.continuous.integrable_of_hasCompactSupport b1.hasCompactSupport).mul_prod
        (b2.continuous.integrable_of_hasCompactSupport b2.hasCompactSupport)
    have hreal : g 0 = ((∫ ζ : Param d, b1 ζ.1 * b2 ζ.2 : ℝ) : ℂ) := by
      rw [h0]; exact Complex.ofRealCLM.integral_comp_comm hint_r
    rw [hreal, Complex.norm_real, Real.norm_of_nonneg (integral_nonneg fun ζ => mul_nonneg b1.nonneg b2.nonneg)]
    have hball_pos : 0 < ∫ ζ in (Metric.ball (0 : Space d) (δ / 4) ×ˢ Metric.ball (0 : ℝ) (δ / 4)),
        (1 : ℝ) := by
      rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real, Measure.volume_eq_prod, Measure.prod_prod]
      have h1 : 0 < volume (Metric.ball (0 : Space d) (δ / 4)) := Metric.measure_ball_pos volume 0 (by positivity)
      have h2 : 0 < volume (Metric.ball (0 : ℝ) (δ / 4)) := Metric.measure_ball_pos volume 0 (by positivity)
      have hfin : volume (Metric.ball (0 : Space d) (δ / 4)) * volume (Metric.ball (0 : ℝ) (δ / 4)) < ⊤ :=
        ENNReal.mul_lt_top measure_ball_lt_top measure_ball_lt_top
      exact ENNReal.toReal_pos (mul_ne_zero h1.ne' h2.ne') hfin.ne
    refine lt_of_lt_of_le hball_pos ?_
    calc ∫ _ζ in (Metric.ball (0 : Space d) (δ / 4) ×ˢ Metric.ball (0 : ℝ) (δ / 4)), (1 : ℝ)
        ≤ ∫ ζ in (Metric.ball (0 : Space d) (δ / 4) ×ˢ Metric.ball (0 : ℝ) (δ / 4)), b1 ζ.1 * b2 ζ.2 := by
          refine setIntegral_mono_on (integrableOn_const (by
              rw [Measure.volume_eq_prod, Measure.prod_prod]
              exact (ENNReal.mul_lt_top measure_ball_lt_top measure_ball_lt_top).ne))
            hint_r.integrableOn (measurableSet_ball.prod measurableSet_ball) fun ζ hζ => ?_
          have h1 : b1 ζ.1 = 1 := b1.one_of_mem_closedBall (Metric.ball_subset_closedBall hζ.1)
          have h2 : b2 ζ.2 = 1 := b2.one_of_mem_closedBall (Metric.ball_subset_closedBall hζ.2)
          rw [h1, h2, mul_one]
      _ ≤ ∫ ζ : Param d, b1 ζ.1 * b2 ζ.2 :=
          setIntegral_le_integral hint_r (Eventually.of_forall fun _ => mul_nonneg b1.nonneg b2.nonneg)
  -- `I := ∫ W, ‖g W‖^2 > 0`
  have hβ0_int : Integrable (fun W : Param d => ‖g W‖ ^ 2) volume := by
    have h1 : Integrable (fun W : Param d => β0 W) volume := by
      let fE : SchwartzMap (EdS d) ℂ := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (ofEdS d) β0
      exact ((WithLp.volume_preserving_ofLp (Space d) ℝ).integrable_comp_emb
        (ofEdS d).toHomeomorph.measurableEmbedding).mp fE.integrable
    have hre := Complex.reCLM.integrable_comp h1
    refine hre.congr (Eventually.of_forall fun W => ?_)
    change (β0 W).re = ‖g W‖ ^ 2; rw [hβ0_apply W, Complex.ofReal_re]
  let I : ℝ := ∫ W : Param d, ‖g W‖ ^ 2
  have hI_pos : 0 < I := by
    have hcont : Continuous (fun W : Param d => ‖g W‖ ^ 2) := g.continuous.norm.pow 2
    have hpos_nhds : ∀ᶠ W in nhds (0 : Param d), ‖g 0‖ ^ 2 / 2 < ‖g W‖ ^ 2 :=
      hcont.continuousAt.eventually (IsOpen.mem_nhds isOpen_Ioi
        (show ‖g 0‖ ^ 2 / 2 < ‖g 0‖ ^ 2 by have := pow_pos hg0_pos 2; linarith))
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.eventually_nhds_iff.mp hpos_nhds
    have hball_pos : 0 < ∫ _W in Metric.ball (0 : Param d) r, (‖g 0‖ ^ 2 / 2) := by
      rw [setIntegral_const, smul_eq_mul]
      have hm : 0 < volume.real (Metric.ball (0 : Param d) r) :=
        ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 hr_pos).ne' measure_ball_lt_top.ne
      exact mul_pos hm (div_pos (pow_pos hg0_pos 2) two_pos)
    refine lt_of_lt_of_le hball_pos ?_
    calc ∫ _W in Metric.ball (0 : Param d) r, (‖g 0‖ ^ 2 / 2)
        ≤ ∫ W in Metric.ball (0 : Param d) r, ‖g W‖ ^ 2 :=
          setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne) hβ0_int.integrableOn
            measurableSet_ball fun W hW => (hr_sub hW).le
      _ ≤ I := setIntegral_le_integral hβ0_int (Eventually.of_forall fun _ => sq_nonneg _)
  let β : SchwartzMap (Param d) ℂ := ((I⁻¹ : ℝ) : ℂ) • β0
  refine ⟨β, ?_, ?_, ?_⟩
  · intro W
    change (((I⁻¹ : ℝ) : ℂ) * β0 W).im = 0 ∧ 0 ≤ (((I⁻¹ : ℝ) : ℂ) * β0 W).re
    rw [hβ0_apply W, ← Complex.ofReal_mul, Complex.ofReal_im, Complex.ofReal_re]
    exact ⟨rfl, mul_nonneg (inv_nonneg.mpr hI_pos.le) (sq_nonneg _)⟩
  · have hre : (fun W : Param d => (β W).re) = fun W => I⁻¹ * ‖g W‖ ^ 2 := by
      funext W; change (((I⁻¹ : ℝ) : ℂ) * β0 W).re = _
      rw [hβ0_apply W, ← Complex.ofReal_mul, Complex.ofReal_re]
    rw [hre, integral_const_mul, inv_mul_cancel₀ hI_pos.ne']
  · -- Fourier support of `β = I⁻¹ • (g * star g)` is in `B(0, δ/2) + B(0, δ/2) ⊆ B(0, δ)`!
    intro ξ τ hne
    have hft_β : fourierD_s (fun W => β W) ξ τ =
        ((I⁻¹ : ℝ) : ℂ) * ∫ ζ : EdS d, (𝓕 g_Ed : SchwartzMap (EdS d) ℂ) ζ *
          star ((𝓕 g_Ed : SchwartzMap (EdS d) ℂ) (ζ - (toEdS d) (ξ, τ))) := by
      have h1 : fourierD_s (fun W => β W) ξ τ = ((I⁻¹ : ℝ) : ℂ) * fourierD_s (fun W => β0 W) ξ τ := by
        unfold fourierD_s; rw [← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun W => by change (((I⁻¹ : ℝ) : ℂ) * β0 W) * _ = _; ring)
      rw [h1]; congr 1
      rw [fourierD_eq_fourier_EdS]
      have hfun : (fun w : EdS d => β0 ((ofEdS d) w)) = fun w => g_Ed w * star (g_Ed w) := funext fun w => by
        rw [hβ0_apply ((ofEdS d) w), Complex.star_def, Complex.mul_conj']
        have hg_w : g ((ofEdS d) w) = g_Ed w := by simp [g, toEdS, ofEdS]
        rw [hg_w]; norm_cast
      rw [hfun]
      exact fourier_EdS_mul_conj_eq g_Ed ((toEdS d) (ξ, τ))
    rw [hft_β] at hne
    have hint_ne : (∫ ζ : EdS d, (𝓕 g_Ed : SchwartzMap (EdS d) ℂ) ζ *
        star ((𝓕 g_Ed : SchwartzMap (EdS d) ℂ) (ζ - (toEdS d) (ξ, τ)))) ≠ 0 := right_ne_zero_of_mul hne
    have hex : ∃ ζ : EdS d, (𝓕 g_Ed : SchwartzMap (EdS d) ℂ) ζ *
        star ((𝓕 g_Ed : SchwartzMap (EdS d) ℂ) (ζ - (toEdS d) (ξ, τ))) ≠ 0 := by
      by_contra hall; push Not at hall
      exact hint_ne (by simp_rw [hall]; simp)
    rcases hex with ⟨ζ, hζ⟩
    have hF_eq : ∀ u : EdS d, (𝓕 g_Ed : SchwartzMap (EdS d) ℂ) u = h_raw u := fun u => by
      dsimp only [g_Ed]; rw [FourierTransform.fourier_fourierInv_eq]; rfl
    have hF_supp : ∀ u : EdS d, (𝓕 g_Ed : SchwartzMap (EdS d) ℂ) u ≠ 0 →
        ‖((ofEdS d) u).1‖ ≤ δ / 2 ∧ |((ofEdS d) u).2| ≤ δ / 2 := by
      intro u hu
      rw [hF_eq] at hu
      have h1 : fourierD_s (fun W => g W) ((ofEdS d) u).1 ((ofEdS d) u).2 = h_raw u := by
        rw [hg_ft, show (toEdS d) (((ofEdS d) u).1, ((ofEdS d) u).2) = u from (ofEdS d).symm_apply_apply u]
      rw [← h1] at hu
      exact hg_supp _ _ hu
    have h1 := hF_supp ζ (left_ne_zero_of_mul hζ)
    have h2 := hF_supp (ζ - (toEdS d) (ξ, τ)) (fun h0 => right_ne_zero_of_mul hζ (by simp [h0]))
    have hsub1 : ((ofEdS d) (ζ - (toEdS d) (ξ, τ))).1 = ((ofEdS d) ζ).1 - ξ := by
      rw [map_sub, show (ofEdS d) ((toEdS d) (ξ, τ)) = (ξ, τ) from (ofEdS d).apply_symm_apply _]; rfl
    have hsub2 : ((ofEdS d) (ζ - (toEdS d) (ξ, τ))).2 = ((ofEdS d) ζ).2 - τ := by
      rw [map_sub, show (ofEdS d) ((toEdS d) (ξ, τ)) = (ξ, τ) from (ofEdS d).apply_symm_apply _]; rfl
    rw [hsub1, hsub2] at h2
    have hξ : ‖ξ‖ ≤ δ := by
      have : ξ = ((ofEdS d) ζ).1 - (((ofEdS d) ζ).1 - ξ) := by abel
      calc ‖ξ‖ = ‖((ofEdS d) ζ).1 - (((ofEdS d) ζ).1 - ξ)‖ := by rw [← this]
        _ ≤ ‖((ofEdS d) ζ).1‖ + ‖((ofEdS d) ζ).1 - ξ‖ := norm_sub_le _ _
        _ ≤ δ := by linarith [h1.1, h2.1]
    have hτ : |τ| ≤ δ := by
      have : τ = ((ofEdS d) ζ).2 - (((ofEdS d) ζ).2 - τ) := by ring
      calc |τ| = |((ofEdS d) ζ).2 - (((ofEdS d) ζ).2 - τ)| := by rw [← this]
        _ ≤ |((ofEdS d) ζ).2| + |((ofEdS d) ζ).2 - τ| := abs_sub _ _
        _ ≤ δ := by linarith [h1.2, h2.2]
    exact ⟨hξ, hτ⟩

set_option maxHeartbeats 600000 in
/-- Helper: differentiating a compactly supported smooth parametric integral `τ ↦ ∫ ξ, H ξ τ`. -/
private lemma slice_param_deriv {d : ℕ} (H : Space d → ℝ → ℂ)
    (hH_cd : ContDiff ℝ (∞ : WithTop ℕ∞) (fun p : Space d × ℝ => H p.1 p.2))
    (hH_cs : HasCompactSupport (fun p : Space d × ℝ => H p.1 p.2)) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (fun p : Space d × ℝ => deriv (fun s => H p.1 s) p.2) ∧
    HasCompactSupport (fun p : Space d × ℝ => deriv (fun s => H p.1 s) p.2) ∧
    (∀ τ, HasDerivAt (fun s => ∫ ξ : Space d, H ξ s) (∫ ξ : Space d, deriv (fun s => H ξ s) τ) τ) := by
  have hderiv_eq : (fun p : Space d × ℝ => deriv (fun s => H p.1 s) p.2) =
      fun p => fderiv ℝ (fun q : Space d × ℝ => H q.1 q.2) p (0, 1) := by
    funext p
    have hmk : HasDerivAt (fun s : ℝ => (p.1, s)) ((0 : Space d), (1 : ℝ)) p.2 := by
      simpa using ((hasDerivAt_const p.2 p.1).hasFDerivAt.prodMk (hasDerivAt_id p.2).hasFDerivAt).hasDerivAt
    have h1 := (hH_cd.differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt p.2 hmk
    exact h1.deriv
  have hH'_cd : ContDiff ℝ (∞ : WithTop ℕ∞) (fun p : Space d × ℝ => deriv (fun s => H p.1 s) p.2) := by
    rw [hderiv_eq]
    exact (ContinuousLinearMap.apply ℝ ℂ ((0 : Space d), (1 : ℝ))).contDiff.comp
      (hH_cd.fderiv_right (m := ∞) (by simp))
  have hH'_cs : HasCompactSupport (fun p : Space d × ℝ => deriv (fun s => H p.1 s) p.2) := by
    refine HasCompactSupport.of_support_subset_isCompact hH_cs.isCompact ?_
    intro p hp; by_contra hnot
    have h0 : (fun q : Space d × ℝ => H q.1 q.2) =ᶠ[nhds p] 0 := by
      filter_upwards [IsOpen.mem_nhds (isClosed_tsupport _).isOpen_compl hnot] with q hq
      exact image_eq_zero_of_notMem_tsupport (f := fun q : Space d × ℝ => H q.1 q.2) hq
    have hfd0 : fderiv ℝ (fun q : Space d × ℝ => H q.1 q.2) p = 0 := by rw [h0.fderiv_eq]; simp
    have hval : deriv (fun s => H p.1 s) p.2 = fderiv ℝ (fun q : Space d × ℝ => H q.1 q.2) p (0, 1) :=
      congrFun hderiv_eq p
    rw [Function.mem_support, hval, hfd0] at hp; simp at hp
  refine ⟨hH'_cd, hH'_cs, fun τ => ?_⟩
  obtain ⟨R, hR⟩ := hH'_cs.isCompact.isBounded.subset_closedBall (0 : Space d × ℝ)
  obtain ⟨M, hM⟩ := hH'_cs.isCompact.exists_bound_of_continuousOn hH'_cd.continuous.norm.continuousOn
  let B : Space d → ℝ := (Metric.closedBall (0 : Space d) R).indicator (fun _ => max 0 M)
  have hB_int : Integrable B volume :=
    (integrable_indicator_iff Metric.isClosed_closedBall.measurableSet).mpr
      (integrableOn_const measure_closedBall_lt_top.ne)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun s ξ => H ξ s) (F' := fun s ξ => deriv (fun r => H ξ r) s)
    (bound := B) (s := Set.univ) (x₀ := τ) Filter.univ_mem ?_ ?_ ?_ ?_ hB_int ?_).2
  · exact Eventually.of_forall fun s => (hH_cd.continuous.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
  · have hcs_τ : HasCompactSupport (fun ξ => H ξ τ) := by
      obtain ⟨R₀, hR₀⟩ := hH_cs.isCompact.isBounded.subset_closedBall (0 : Space d × ℝ)
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Space d) R₀) fun ξ hξ => ?_
      have hle := hR₀ (subset_tsupport (fun q : Space d × ℝ => H q.1 q.2)
        (show (ξ, τ) ∈ Function.support (fun q : Space d × ℝ => H q.1 q.2) from hξ))
      rw [Metric.mem_closedBall, dist_zero_right] at hle ⊢
      exact (norm_fst_le (ξ, τ)).trans hle
    exact (hH_cd.continuous.comp (continuous_id.prodMk continuous_const)).integrable_of_hasCompactSupport hcs_τ
  · exact (hH'_cd.continuous.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
  · refine Eventually.of_forall fun ξ s _ => ?_
    dsimp only [B]; rw [Set.indicator_apply]
    by_cases h0 : deriv (fun r => H ξ r) s = 0
    · rw [h0, norm_zero]; split_ifs <;> [exact le_max_left _ _; exact le_rfl]
    · have hmem : (ξ, s) ∈ tsupport (fun q : Space d × ℝ => deriv (fun r => H q.1 r) q.2) := subset_tsupport _ h0
      have hleR : ξ ∈ Metric.closedBall (0 : Space d) R := by
        have := hR hmem; rw [Metric.mem_closedBall, dist_zero_right] at this ⊢
        exact (norm_fst_le (ξ, s)).trans this
      rw [ite_eq_left_iff.mpr fun h => absurd hleR h]
      have hleM := hM (ξ, s) hmem; rw [Real.norm_of_nonneg (norm_nonneg _)] at hleM
      exact hleM.trans (le_max_right _ _)
  · exact Eventually.of_forall fun ξ s _ =>
      ((hH_cd.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) s).hasDerivAt

set_option maxHeartbeats 600000 in
/-- **1D affine-slice Fourier support of directional derivatives of a bandlimited `Γ : 𝓢(Param d, ℂ)`**:
if `supp (fourierD Γ) ⊆ {‖ξ‖ ≤ δ ∧ |τ| ≤ δ}`, then for any `W₀ : Param d`, `r : ℕ`, `u : Fin r → Param d`,
there is `v_Γ : 𝓢(ℝ, ℂ)` with `v_Γ x = (iteratedFDeriv ℝ r Γ (W₀.1, W₀.2 + x)) u` and
`supp (fourier1 v_Γ) ⊆ [-δ, δ]`! -/
private lemma schwartz_slice_deriv_fourier_supp {d : ℕ} (Γ : SchwartzMap (Param d) ℂ) {δ : ℝ} (hδ : 0 < δ)
    (hΓ_supp : ∀ ξ : Space d, ∀ τ : ℝ, fourierD_s (fun P => Γ P) ξ τ ≠ 0 → ‖ξ‖ ≤ δ ∧ |τ| ≤ δ)
    (W₀ : Param d) (r : ℕ) (u : Fin r → Param d) :
    ∃ v_Γ : SchwartzMap ℝ ℂ,
      (∀ x : ℝ, v_Γ x = (iteratedFDeriv ℝ r (fun P => Γ P) (W₀.1, W₀.2 + x)) u) ∧
      (∀ η : ℝ, fourier1_s (fun x => v_Γ x) η ≠ 0 → |η| ≤ δ) := by
  -- Express `(iteratedFDeriv ℝ r Γ P) u` directly from `fourierD_inv_s Γ` by induction on `r`!
  let FΓ : Param d → ℂ := fun ζ => fourierD_s (fun P => Γ P) ζ.1 ζ.2
  have hFΓ_eq : FΓ = fun ζ => (𝓕 (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (ofEdS d) Γ) : SchwartzMap (EdS d) ℂ) ((toEdS d) ζ) := by
    funext ζ; dsimp only [FΓ]; rw [fourierD_eq_fourier_EdS, SchwartzMap.fourier_coe]; rfl
  have hFΓ_cd : ContDiff ℝ (∞ : WithTop ℕ∞) FΓ := by
    rw [hFΓ_eq]; exact (𝓕 (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (ofEdS d) Γ)).smooth'.comp (toEdS d).contDiff
  have hFΓ_cs : HasCompactSupport FΓ := by
    refine HasCompactSupport.of_support_subset_isCompact
      ((isCompact_closedBall (0 : Space d) δ).prod (isCompact_Icc (a := -δ) (b := δ))) fun ζ hζ => ?_
    have h := hΓ_supp ζ.1 ζ.2 hζ
    exact ⟨by rw [Metric.mem_closedBall, dist_zero_right]; exact h.1, abs_le.mp h.2⟩
  let mulFac : ∀ n : ℕ, (Fin n → Param d) → Param d → ℂ := fun n w ζ =>
    ∏ i : Fin n, (2 * (Real.pi : ℂ) * Complex.I * ((inner ℝ (w i).1 ζ.1 + (w i).2 * ζ.2 : ℝ) : ℂ))
  have hiter_ft : ∀ (n : ℕ) (w : Fin n → Param d) (P : Param d),
      (iteratedFDeriv ℝ n (fun Q => Γ Q) P) w =
        ∫ ζ : Param d, FΓ ζ * mulFac n w ζ * ePhase (inner ℝ P.1 ζ.1 + P.2 * ζ.2) := by
    intro n
    induction n with
    | zero =>
      intro w P
      simp only [iteratedFDeriv_zero_apply, mulFac, Fin.prod_univ_zero, mul_one]
      exact (fourierD_inv_s Γ P).symm
    | succ n ih =>
      intro w P
      let dir : Param d := w 0
      let w' : Fin n → Param d := Fin.tail w
      -- Differentiate `t ↦ (iteratedFDeriv ℝ n Γ (P + t • dir)) w'` at `t = 0`!
      have hline_d : HasDerivAt (fun t : ℝ => (iteratedFDeriv ℝ n (fun Q => Γ Q) (P + t • dir)) w')
          ((iteratedFDeriv ℝ (n + 1) (fun Q => Γ Q) P) w) 0 := by
        have hcd_n : ContDiff ℝ (∞ : WithTop ℕ∞) (iteratedFDeriv ℝ n (fun Q => Γ Q)) :=
          Γ.smooth'.iteratedFDeriv_right (i := n) (by simp)
        have hP0 : P + (0 : ℝ) • dir = P := by simp
        have hfd_Γ := (hcd_n.differentiable (by simp) (P + (0 : ℝ) • dir)).hasFDerivAt
        have hfd_l : HasDerivAt (fun t : ℝ => P + t • dir) dir 0 := by
          have h1 := (hasDerivAt_const (0 : ℝ) P).add ((hasDerivAt_id (0 : ℝ)).smul_const dir)
          rwa [zero_add, one_smul] at h1
        have hfd_ev := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => Param d) ℂ w').hasFDerivAt
          (x := iteratedFDeriv ℝ n (fun Q => Γ Q) (P + (0 : ℝ) • dir))
        have hcomp := (hfd_ev.comp _ hfd_Γ).comp_hasDerivAt 0 hfd_l
        convert hcomp using 1
        · funext t; rfl
        · rw [hP0]; simp [iteratedFDeriv_succ_eq_comp_left]; rfl
      have hInt_eq : (fun t : ℝ => (iteratedFDeriv ℝ n (fun Q => Γ Q) (P + t • dir)) w') =
          fun t => ∫ ζ : Param d, FΓ ζ * mulFac n w' ζ * ePhase (inner ℝ (P + t • dir).1 ζ.1 + (P + t • dir).2 * ζ.2) :=
        funext fun t => ih w' (P + t • dir)
      have hmul_cont : ∀ (k : ℕ) (v : Fin k → Param d), Continuous (mulFac k v) := fun k v =>
        continuous_finsetProd _ fun i _ => continuous_const.mul (Complex.continuous_ofReal.comp
          ((continuous_const.inner continuous_fst).add (continuous_const.mul continuous_snd)))
      have hbd_int : ∀ (k : ℕ) (v : Fin k → Param d), Integrable (fun ζ : Param d => ‖FΓ ζ * mulFac k v ζ‖) volume := fun k v =>
        (hFΓ_cd.continuous.mul (hmul_cont k v)).norm.integrable_of_hasCompactSupport hFΓ_cs.mul_right.norm
      have hInt_d : HasDerivAt
          (fun t : ℝ => ∫ ζ : Param d, FΓ ζ * mulFac n w' ζ * ePhase (inner ℝ (P + t • dir).1 ζ.1 + (P + t • dir).2 * ζ.2))
          (∫ ζ : Param d, FΓ ζ * mulFac (n + 1) w ζ * ePhase (inner ℝ P.1 ζ.1 + P.2 * ζ.2)) 0 := by
        have hfac_succ : ∀ ζ : Param d, mulFac (n + 1) w ζ =
            (2 * (Real.pi : ℂ) * Complex.I * ((inner ℝ dir.1 ζ.1 + dir.2 * ζ.2 : ℝ) : ℂ)) * mulFac n w' ζ := fun ζ => by
          dsimp only [mulFac, dir, w']; rw [Fin.prod_univ_succ]; rfl
        refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
          (F := fun (t : ℝ) (ζ : Param d) => FΓ ζ * mulFac n w' ζ * ePhase (inner ℝ (P + t • dir).1 ζ.1 + (P + t • dir).2 * ζ.2))
          (F' := fun (t : ℝ) (ζ : Param d) => FΓ ζ * mulFac (n + 1) w ζ * ePhase (inner ℝ (P + t • dir).1 ζ.1 + (P + t • dir).2 * ζ.2))
          (bound := fun (ζ : Param d) => ‖FΓ ζ * mulFac (n + 1) w ζ‖)
          (s := Set.univ) (x₀ := (0 : ℝ)) Filter.univ_mem ?_ ?_ ?_ ?_ (hbd_int (n + 1) w) ?_).2.congr_deriv ?_
        · exact Eventually.of_forall fun t =>
            ((hFΓ_cd.continuous.mul (hmul_cont n w')).mul (continuous_ePhase_s.comp
              ((continuous_const.inner continuous_fst).add (continuous_const.mul continuous_snd)))).aestronglyMeasurable
        · exact (hbd_int n w').mono'
            ((hFΓ_cd.continuous.mul (hmul_cont n w')).mul (continuous_ePhase_s.comp
              ((continuous_const.inner continuous_fst).add (continuous_const.mul continuous_snd)))).aestronglyMeasurable
            (Eventually.of_forall fun ζ => by rw [norm_mul, norm_ePhase_s, mul_one])
        · exact ((hFΓ_cd.continuous.mul (hmul_cont (n + 1) w)).mul (continuous_ePhase_s.comp
            ((continuous_const.inner continuous_fst).add (continuous_const.mul continuous_snd)))).aestronglyMeasurable
        · exact Eventually.of_forall fun ζ t _ => by rw [norm_mul, norm_ePhase_s, mul_one]
        · refine Eventually.of_forall fun ζ t _ => ?_
          have hlin : HasDerivAt (fun s : ℝ => inner ℝ (P + s • dir).1 ζ.1 + (P + s • dir).2 * ζ.2)
              (inner ℝ dir.1 ζ.1 + dir.2 * ζ.2) t := by
            have heq : (fun s : ℝ => inner ℝ (P + s • dir).1 ζ.1 + (P + s • dir).2 * ζ.2) =
                fun s => (inner ℝ P.1 ζ.1 + P.2 * ζ.2) + s * (inner ℝ dir.1 ζ.1 + dir.2 * ζ.2) := by
              funext s; change inner ℝ (P.1 + s • dir.1) ζ.1 + (P.2 + s * dir.2) * ζ.2 = _
              rw [inner_add_left, real_inner_smul_left]; ring
            rw [heq]
            have h1 := ((hasDerivAt_id' t).mul_const (inner ℝ dir.1 ζ.1 + dir.2 * ζ.2)).const_add
              (inner ℝ P.1 ζ.1 + P.2 * ζ.2)
            simpa using h1
          have he : HasDerivAt (fun s : ℝ => ePhase (inner ℝ (P + s • dir).1 ζ.1 + (P + s • dir).2 * ζ.2))
              (ePhase (inner ℝ (P + t • dir).1 ζ.1 + (P + t • dir).2 * ζ.2) *
                (2 * (Real.pi : ℂ) * Complex.I * ((inner ℝ dir.1 ζ.1 + dir.2 * ζ.2 : ℝ) : ℂ))) t := by
            unfold ePhase
            exact ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hlin).const_mul (2 * (Real.pi : ℂ) * Complex.I)).cexp
          convert he.const_mul (FΓ ζ * mulFac n w' ζ) using 1
          rw [hfac_succ ζ]; ring
        · simp
      rw [hInt_eq] at hline_d
      exact hline_d.unique hInt_d
  -- Build the 1D frequency profile `g(τ) := ∫ ξ, FΓ (ξ, τ) * mulFac r u (ξ, τ) * ePhase (⟨W₀.1, ξ⟩ + W₀.2 * τ)`
  let G : Space d → ℝ → ℂ := fun ξ τ =>
    FΓ (ξ, τ) * mulFac r u (ξ, τ) * ePhase (inner ℝ W₀.1 ξ + W₀.2 * τ)
  have hG_cd : ContDiff ℝ (∞ : WithTop ℕ∞) (fun p : Space d × ℝ => G p.1 p.2) := by
    have hmf_cd : ContDiff ℝ (∞ : WithTop ℕ∞) (mulFac r u) := by
      have hall : ∀ s : Finset (Fin r), ContDiff ℝ (∞ : WithTop ℕ∞)
          (fun ζ : Param d => ∏ i ∈ s, (2 * (Real.pi : ℂ) * Complex.I * ((inner ℝ (u i).1 ζ.1 + (u i).2 * ζ.2 : ℝ) : ℂ))) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp only [Finset.prod_empty]; exact contDiff_const
        | @insert a s ha ih =>
          have heq : (fun ζ : Param d => ∏ i ∈ insert a s, (2 * (Real.pi : ℂ) * Complex.I * ((inner ℝ (u i).1 ζ.1 + (u i).2 * ζ.2 : ℝ) : ℂ))) =
              fun ζ => (2 * (Real.pi : ℂ) * Complex.I * ((inner ℝ (u a).1 ζ.1 + (u a).2 * ζ.2 : ℝ) : ℂ)) *
                ∏ i ∈ s, (2 * (Real.pi : ℂ) * Complex.I * ((inner ℝ (u i).1 ζ.1 + (u i).2 * ζ.2 : ℝ) : ℂ)) :=
            funext fun ζ => Finset.prod_insert ha
          rw [heq]
          exact (contDiff_const.mul (Complex.ofRealLI.contDiff.comp
            ((contDiff_const.inner ℝ contDiff_fst).add (contDiff_const.mul contDiff_snd)))).mul ih
      exact hall Finset.univ
    have he_cd : ContDiff ℝ (∞ : WithTop ℕ∞) (fun p : Space d × ℝ => ePhase (inner ℝ W₀.1 p.1 + W₀.2 * p.2)) := by
      unfold ePhase
      exact Complex.contDiff_exp.comp (contDiff_const.mul (Complex.ofRealLI.contDiff.comp
        ((contDiff_const.inner ℝ contDiff_fst).add (contDiff_const.mul contDiff_snd))))
    exact (hFΓ_cd.mul hmf_cd).mul he_cd
  have hG_cs : HasCompactSupport (fun p : Space d × ℝ => G p.1 p.2) := hFΓ_cs.mul_right.mul_right
  let g_raw : ℝ → ℂ := fun τ => ∫ ξ : Space d, G ξ τ
  have hg_cd : ContDiff ℝ (∞ : WithTop ℕ∞) g_raw := by
    have hiter_g : ∀ k : ℕ, ∃ Gk : Space d → ℝ → ℂ,
        ContDiff ℝ (∞ : WithTop ℕ∞) (fun p : Space d × ℝ => Gk p.1 p.2) ∧
        HasCompactSupport (fun p : Space d × ℝ => Gk p.1 p.2) ∧
        (∀ τ, iteratedDeriv k g_raw τ = ∫ ξ : Space d, Gk ξ τ) ∧
        (∀ τ, HasDerivAt (fun s => ∫ ξ : Space d, Gk ξ s) (∫ ξ : Space d, deriv (fun s => Gk ξ s) τ) τ) := by
      intro k
      induction k with
      | zero =>
        obtain ⟨_, _, hd⟩ := slice_param_deriv G hG_cd hG_cs
        exact ⟨G, hG_cd, hG_cs, fun τ => by simp [iteratedDeriv_zero, g_raw], hd⟩
      | succ k ih =>
        obtain ⟨Gk, hGk_cd, hGk_cs, hGk_eq, hGk_d⟩ := ih
        obtain ⟨hGk'_cd, hGk'_cs, _⟩ := slice_param_deriv Gk hGk_cd hGk_cs
        obtain ⟨_, _, hGk''_d⟩ := slice_param_deriv (fun ξ s => deriv (fun t => Gk ξ t) s) hGk'_cd hGk'_cs
        refine ⟨fun ξ s => deriv (fun t => Gk ξ t) s, hGk'_cd, hGk'_cs, fun τ => ?_, hGk''_d⟩
        rw [iteratedDeriv_succ, show iteratedDeriv k g_raw = fun s => ∫ ξ : Space d, Gk ξ s from funext hGk_eq]
        exact (hGk_d τ).deriv
    rw [contDiff_infty]
    intro m
    refine contDiff_of_differentiable_iteratedDeriv fun k _ => ?_
    obtain ⟨Gk, _, _, hGk_eq, hGk_d⟩ := hiter_g k
    rw [show iteratedDeriv k g_raw = fun s => ∫ ξ : Space d, Gk ξ s from funext hGk_eq]
    exact fun τ => (hGk_d τ).differentiableAt
  have hg_supp : ∀ τ : ℝ, g_raw τ ≠ 0 → |τ| ≤ δ := by
    intro τ hne
    have hex : ∃ ξ : Space d, G ξ τ ≠ 0 := by
      by_contra hall; push Not at hall; exact hne (by simp [g_raw, hall])
    rcases hex with ⟨ξ, hξ⟩
    exact (hΓ_supp ξ τ (left_ne_zero_of_mul (left_ne_zero_of_mul hξ))).2
  have hg_cs : HasCompactSupport g_raw :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -δ) (b := δ)) fun τ hτ => abs_le.mp (hg_supp τ hτ)
  let g_sch : SchwartzMap ℝ ℂ := hg_cs.toSchwartzMap hg_cd
  let v_Γ : SchwartzMap ℝ ℂ := 𝓕⁻ g_sch
  refine ⟨v_Γ, ?_, ?_⟩
  · intro x
    have hinv : v_Γ x = ∫ τ : ℝ, g_raw τ * ePhase (x * τ) := by
      dsimp only [v_Γ]
      rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq]
      refine integral_congr_ae (Eventually.of_forall fun τ => ?_)
      dsimp only
      rw [Circle.smul_def, smul_eq_mul, Real.fourierChar_apply, mul_comm, RCLike.inner_apply, conj_trivial]
      change g_raw τ * _ = _
      unfold ePhase; congr 1; congr 1; push_cast; ring
    rw [hinv, hiter_ft r u (W₀.1, W₀.2 + x)]
    have hprod_int : Integrable (fun p : Space d × ℝ => G p.1 p.2 * ePhase (x * p.2)) (volume.prod volume) := by
      rw [← Measure.volume_eq_prod]
      exact (hG_cd.continuous.mul (continuous_ePhase_s.comp (continuous_const.mul continuous_snd))).integrable_of_hasCompactSupport
        hG_cs.mul_right
    have hsplit : (∫ ζ : Param d, FΓ ζ * mulFac r u ζ * ePhase (inner ℝ W₀.1 ζ.1 + (W₀.2 + x) * ζ.2)) =
        ∫ p : Space d × ℝ, G p.1 p.2 * ePhase (x * p.2) := by
      refine integral_congr_ae (Eventually.of_forall fun ζ => ?_)
      dsimp only [G]
      have hph : ePhase (inner ℝ W₀.1 ζ.1 + (W₀.2 + x) * ζ.2) =
          ePhase (inner ℝ W₀.1 ζ.1 + W₀.2 * ζ.2) * ePhase (x * ζ.2) := by
        rw [← ePhase_add_s]; congr 1; ring
      rw [hph]; ring
    rw [hsplit, Measure.volume_eq_prod, integral_prod_symm _ hprod_int]
    refine integral_congr_ae (Eventually.of_forall fun τ => ?_)
    dsimp only [g_raw]
    rw [integral_mul_const]
  · intro η hne
    have hft : fourier1_s (fun x => v_Γ x) η = g_raw η := by
      have heq : fourier1_s (fun x => v_Γ x) η = (𝓕 v_Γ : SchwartzMap ℝ ℂ) η := by
        rw [SchwartzMap.fourier_coe, Real.fourier_eq]
        unfold fourier1_s
        refine integral_congr_ae (Eventually.of_forall fun t => ?_)
        dsimp only
        rw [Circle.smul_def, smul_eq_mul, Real.fourierChar_apply, mul_comm, RCLike.inner_apply, conj_trivial]
        unfold ePhase; congr 1; congr 1; push_cast; ring
      rw [heq]; dsimp only [v_Γ]; rw [FourierTransform.fourier_fourierInv_eq]; rfl
    rw [hft] at hne
    exact hg_supp η hne

end

end SliceFourierHD
end

section
open Finset MeasureTheory Set Classical Filter FourierTransform ZeroLossLocalSmoothing ZeroLossLocalSmoothing.Proofs
open scoped ENNReal ContDiff RealInnerProductSpace FourierTransform SchwartzMap

namespace Step1HD

noncomputable section

/-! ### Shared Definitions for Regime II Step 1–3 -/

private def cubeIdxS {d : ℕ} (X : ℝ) (P : Param d) : (Fin d → ℤ) × ℤ :=
  (fun i => ⌊P.1 i / X⌋, ⌊P.2 / X⌋)

private def cubeAnchorS {d : ℕ} (Z : ℝ) (ν : (Fin d → ℤ) × ℤ) : Param d :=
  (WithLp.toLp 2 (fun i : Fin d => (ν.1 i : ℝ) * Z), (ν.2 : ℝ) * Z)

private def chartLS {d : ℕ} (D : ℝ) (θ : Space d) (P : Param d) : Param d :=
  ((1 / D) • orthProj θ P.1 + ((1 / D ^ (2 : ℕ)) * inner ℝ P.1 θ) • θ, piProj θ P)

private def consSpaceS (m : ℕ) (p : ℝ × Space m) : Space (m + 1) :=
  WithLp.toLp 2 (Fin.cons p.1 (fun i : Fin m => p.2 i))

private def capOmegaUS {m : ℕ} (D : ℝ) (U : Space (m + 1) ≃ₗᵢ[ℝ] Space (m + 1)) (v : Space m) :
    Space (m + 1) :=
  U (consSpaceS m (Real.sqrt (1 - ‖v‖ ^ 2 / D ^ 2), (1 / D) • v))

private def paramCoordS (d : ℕ) (a : Fin (d + 1)) (P : Param d) : ℝ :=
  Fin.lastCases P.2 (fun i => P.1 i) a

private def flatSumS {d : ℕ} (S : Finset (Param d)) (a : Param d → ℂ)
    (φ : ℝ → ℂ) (b : Param d → Space d → ℂ)
    (z : Metric.sphere (0 : Space d) 1 × ℝ) : ℂ :=
  ∑ P ∈ S, a P * b P (z.1 : Space d) * φ (z.2 - piProj (z.1 : Space d) P)

private lemma continuous_finsetSum {α β ι : Type*} [TopologicalSpace α] [AddCommMonoid β] [TopologicalSpace β]
    [ContinuousAdd β] (s : Finset ι) {f : ι → α → β} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert a s ha ih =>
    have heq : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x :=
      funext fun x => Finset.sum_insert ha
    rw [heq]; exact (hf a (Finset.mem_insert_self _ _)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finsetSum {α E ι : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (s : Finset ι) (f : ι → α → E) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  have hint_all : ∀ t : Finset ι, (∀ i ∈ t, Integrable (f i) μ) → Integrable (fun x => ∑ i ∈ t, f i x) μ := by
    intro t
    induction t using Finset.induction_on with
    | empty => intro _; simp
    | @insert b t hb iht =>
      intro ht
      have h1 : (fun x => ∑ i ∈ insert b t, f i x) = fun x => f b x + ∑ i ∈ t, f i x :=
        funext fun x => Finset.sum_insert hb
      rw [h1]
      exact (ht b (Finset.mem_insert_self _ _)).add (iht fun i hi => ht i (Finset.mem_insert_of_mem hi))
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have heq : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x :=
      funext fun x => Finset.sum_insert ha
    rw [heq, integral_add (hf a (Finset.mem_insert_self _ _))
        (hint_all s fun i hi => hf i (Finset.mem_insert_of_mem hi)), Finset.sum_insert ha,
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

private lemma lintegral_finsetSum {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (f : ι → α → ℝ≥0∞) (hf : ∀ i ∈ s, Measurable (f i)) :
    ∫⁻ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫⁻ x, f i x ∂μ := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have heq : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x :=
      funext fun x => Finset.sum_insert ha
    rw [heq, lintegral_add_left (hf a (Finset.mem_insert_self _ _)), Finset.sum_insert ha,
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

private lemma ofReal_integral_le_lintegral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf_nn : ∀ x, 0 ≤ f x) :
    ENNReal.ofReal (∫ x, f x ∂μ) ≤ ∫⁻ x, ENNReal.ofReal (f x) ∂μ := by
  by_cases hi : Integrable f μ
  · rw [ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hf_nn)]
  · rw [integral_undef hi, ENNReal.ofReal_zero]; exact bot_le

private lemma sum_union_le_nonneg {ι : Type*} [DecidableEq ι] (s t : Finset ι) (f : ι → ℝ)
    (hf : ∀ i, 0 ≤ f i) : ∑ i ∈ s ∪ t, f i ≤ ∑ i ∈ s, f i + ∑ i ∈ t, f i := by
  have h1 := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := f)
  have h2 : 0 ≤ ∑ i ∈ s ∩ t, f i := Finset.sum_nonneg fun i _ => hf i
  linarith

private lemma contDiff_iteratedDeriv_schwartz (φ : SchwartzMap ℝ ℂ) (r : ℕ) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (iteratedDeriv r (fun t => φ t)) := by
  induction r with
  | zero => rw [iteratedDeriv_zero]; exact φ.smooth'
  | succ r ih => rw [iteratedDeriv_succ]; exact (contDiff_infty_iff_deriv.mp ih).2

private lemma iteratedDeriv_add_eq (f : ℝ → ℂ) (j r : ℕ) :
    iteratedDeriv r (iteratedDeriv j f) = iteratedDeriv (j + r) f := by
  induction r with
  | zero => simp [iteratedDeriv_zero]
  | succ r ih => rw [iteratedDeriv_succ, ih, ← Nat.add_assoc, iteratedDeriv_succ]

private lemma iteratedDeriv_comp_sub_c (f : ℝ → ℂ) (hf : ContDiff ℝ (∞ : WithTop ℕ∞) f)
    (c : ℝ) (r : ℕ) (s : ℝ) :
    iteratedDeriv r (fun x => f (x - c)) s = iteratedDeriv r f (s - c) := by
  have hall : ∀ q : ℕ, ContDiff ℝ (∞ : WithTop ℕ∞) (iteratedDeriv q f) := fun q => by
    induction q with
    | zero => simpa [iteratedDeriv_zero] using hf
    | succ q ihq => rw [iteratedDeriv_succ]; exact (contDiff_infty_iff_deriv.mp ihq).2
  induction r generalizing s with
  | zero => simp [iteratedDeriv_zero]
  | succ r ih =>
    rw [iteratedDeriv_succ, show iteratedDeriv r (fun x => f (x - c)) = fun x => iteratedDeriv r f (x - c) from funext ih]
    have h1 := ((hall r).differentiable (by simp) (s - c)).hasDerivAt.scomp s ((hasDerivAt_id' s).sub_const c)
    rw [iteratedDeriv_succ]
    change deriv (iteratedDeriv r f ∘ fun x => x - c) s = deriv (iteratedDeriv r f) (s - c)
    simpa using h1.deriv

/-! ### 1. Cube Geometry & Integer Peetre Sum -/

private lemma floor_div_nat_mul {x Z : ℝ} (hZ : 0 < Z) {q : ℕ} (hq : 1 ≤ q) :
    ⌊x / ((q : ℝ) * Z)⌋ = ⌊x / Z⌋ / (q : ℤ) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hqZ_pos : (0 : ℝ) < (q : ℝ) * Z := mul_pos hq_pos hZ
  have hq_int_pos : (0 : ℤ) < (q : ℤ) := by exact_mod_cast (by omega : 0 < q)
  rw [Int.floor_eq_iff, le_div_iff₀ hqZ_pos, div_lt_iff₀ hqZ_pos]
  have hfl := Int.floor_le (x / Z)
  have hlt := Int.lt_floor_add_one (x / Z)
  have hdiv1 : ((⌊x / Z⌋ / (q : ℤ) : ℤ) : ℝ) * (q : ℝ) ≤ (⌊x / Z⌋ : ℝ) := by
    have h1 : (⌊x / Z⌋ / (q : ℤ)) * (q : ℤ) ≤ ⌊x / Z⌋ := by
      have hmod := Int.emod_nonneg ⌊x / Z⌋ hq_int_pos.ne'
      have hmul := Int.mul_ediv_add_emod ⌊x / Z⌋ (q : ℤ)
      linarith [mul_comm (q : ℤ) (⌊x / Z⌋ / (q : ℤ))]
    exact_mod_cast h1
  have hdiv2 : (⌊x / Z⌋ : ℝ) + 1 ≤ (((⌊x / Z⌋ / (q : ℤ) : ℤ) + 1 : ℤ) : ℝ) * (q : ℝ) := by
    have h1 : ⌊x / Z⌋ + 1 ≤ (⌊x / Z⌋ / (q : ℤ) + 1) * (q : ℤ) := by
      have hmod := Int.emod_lt_of_pos ⌊x / Z⌋ hq_int_pos
      have hmul := Int.mul_ediv_add_emod ⌊x / Z⌋ (q : ℤ)
      nlinarith [mul_comm (q : ℤ) (⌊x / Z⌋ / (q : ℤ))]
    exact_mod_cast h1
  constructor
  · have h1 : (⌊x / Z⌋ : ℝ) * Z ≤ x := (le_div_iff₀ hZ).mp hfl
    calc ((⌊x / Z⌋ / (q : ℤ) : ℤ) : ℝ) * ((q : ℝ) * Z)
        = (((⌊x / Z⌋ / (q : ℤ) : ℤ) : ℝ) * (q : ℝ)) * Z := by ring
      _ ≤ (⌊x / Z⌋ : ℝ) * Z := mul_le_mul_of_nonneg_right hdiv1 hZ.le
      _ ≤ x := h1
  · have h2 : x < ((⌊x / Z⌋ : ℝ) + 1) * Z := (div_lt_iff₀ hZ).mp hlt
    calc x < ((⌊x / Z⌋ : ℝ) + 1) * Z := h2
      _ ≤ ((((⌊x / Z⌋ / (q : ℤ) : ℤ) + 1 : ℤ) : ℝ) * (q : ℝ)) * Z :=
          mul_le_mul_of_nonneg_right hdiv2 hZ.le
      _ = (((⌊x / Z⌋ / (q : ℤ) : ℤ) : ℝ) + 1) * ((q : ℝ) * Z) := by push_cast; ring

private lemma cubeIdxS_div_nat {d : ℕ} {Z : ℝ} (hZ : 0 < Z) {q : ℕ} (hq : 1 ≤ q) (P : Param d) :
    cubeIdxS ((q : ℝ) * Z) P =
      (fun i => (cubeIdxS Z P).1 i / (q : ℤ), (cubeIdxS Z P).2 / (q : ℤ)) := by
  refine Prod.ext ?_ ?_
  · funext i; exact floor_div_nat_mul hZ hq
  · exact floor_div_nat_mul hZ hq

private lemma cubeAnchorS_dist_le {d : ℕ} {Z : ℝ} (hZ : 0 < Z)
    {P : Param d} {ν : (Fin d → ℤ) × ℤ} (hν : cubeIdxS Z P = ν) :
    ‖(P - cubeAnchorS Z ν).1‖ ≤ (d : ℝ) * Z ∧
    |(P - cubeAnchorS Z ν).2| ≤ Z ∧
    (∀ u : Space d, ‖u‖ = 1 → |piProj u (P - cubeAnchorS Z ν)| ≤ ((d : ℝ) + 1) * Z) := by
  have hfst : ∀ i : Fin d, ⌊P.1 i / Z⌋ = ν.1 i := fun i => congrFun (congrArg Prod.fst hν) i
  have hsnd : ⌊P.2 / Z⌋ = ν.2 := congrArg Prod.snd hν
  have hcoord : ∀ i : Fin d, |(P - cubeAnchorS Z ν).1 i| ≤ Z := by
    intro i
    change |P.1 i - (ν.1 i : ℝ) * Z| ≤ Z
    rw [← hfst i]
    have h1 : (⌊P.1 i / Z⌋ : ℝ) * Z ≤ P.1 i := (le_div_iff₀ hZ).mp (Int.floor_le _)
    have h2 : P.1 i < ((⌊P.1 i / Z⌋ : ℝ) + 1) * Z := (div_lt_iff₀ hZ).mp (Int.lt_floor_add_one _)
    rw [abs_of_nonneg (by linarith)]; linarith
  have hnorm1 : ‖(P - cubeAnchorS Z ν).1‖ ≤ (d : ℝ) * Z := by
    have hsq : ‖(P - cubeAnchorS Z ν).1‖ ^ 2 ≤ ((d : ℝ) * Z) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      calc ∑ i : Fin d, ‖(P - cubeAnchorS Z ν).1 i‖ ^ 2
          ≤ ∑ _i : Fin d, Z ^ 2 := Finset.sum_le_sum fun i _ => by
            rw [Real.norm_eq_abs]; exact sq_le_sq' (by linarith [hcoord i, abs_nonneg ((P - cubeAnchorS Z ν).1 i)]) (hcoord i)
        _ = (d : ℝ) * Z ^ 2 := by simp
        _ ≤ ((d : ℝ) * Z) ^ 2 := by
            rcases Nat.eq_zero_or_pos d with rfl | hd
            · simp
            · have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
              nlinarith [sq_nonneg Z]
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  have hnorm2 : |(P - cubeAnchorS Z ν).2| ≤ Z := by
    change |P.2 - (ν.2 : ℝ) * Z| ≤ Z
    rw [← hsnd]
    have h1 : (⌊P.2 / Z⌋ : ℝ) * Z ≤ P.2 := (le_div_iff₀ hZ).mp (Int.floor_le _)
    have h2 : P.2 < ((⌊P.2 / Z⌋ : ℝ) + 1) * Z := (div_lt_iff₀ hZ).mp (Int.lt_floor_add_one _)
    rw [abs_of_nonneg (by linarith)]; linarith
  refine ⟨hnorm1, hnorm2, fun u hu => ?_⟩
  unfold piProj
  calc |(P - cubeAnchorS Z ν).2 + inner ℝ (P - cubeAnchorS Z ν).1 u|
      ≤ |(P - cubeAnchorS Z ν).2| + |inner ℝ (P - cubeAnchorS Z ν).1 u| := abs_add_le _ _
    _ ≤ Z + ‖(P - cubeAnchorS Z ν).1‖ * ‖u‖ := add_le_add hnorm2 (abs_real_inner_le_norm _ _)
    _ ≤ Z + (d : ℝ) * Z * 1 := by rw [hu]; linarith
    _ = ((d : ℝ) + 1) * Z := by ring

private lemma int_sum_peetre_le (N₀ : ℕ) (t : ℝ) :
    ∑ n ∈ Finset.Icc (-(N₀ : ℤ)) (N₀ : ℤ), (1 + |(n : ℝ) - t|) ^ (-12 : ℝ) ≤ 10 := by
  let k₀ : ℤ := ⌊t⌋
  have hk0_le : (k₀ : ℝ) ≤ t := Int.floor_le t
  have hk0_lt : t < (k₀ : ℝ) + 1 := Int.lt_floor_add_one t
  -- Bound any subset of `ℤ` by `1 + 1 + ∑_{j ≥ 1} 2 / (j * (j + 1))`!
  let M : ℕ := N₀ + k₀.natAbs + 4
  have hsub : Finset.Icc (-(N₀ : ℤ)) (N₀ : ℤ) ⊆
      ({k₀, k₀ + 1} : Finset ℤ) ∪
      ((Finset.range M).image (fun j : ℕ => k₀ - 1 - (j : ℤ))) ∪
      ((Finset.range M).image (fun j : ℕ => k₀ + 2 + (j : ℤ))) := by
    intro n hn
    rw [Finset.mem_Icc] at hn
    by_cases h1 : n = k₀ ∨ n = k₀ + 1
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (by rcases h1 with rfl | rfl <;> simp))
    · push Not at h1
      by_cases hlt : n ≤ k₀ - 1
      · apply Finset.mem_union_left
        apply Finset.mem_union_right
        rw [Finset.mem_image]
        refine ⟨(k₀ - 1 - n).toNat, Finset.mem_range.mpr ?_, ?_⟩
        · omega
        · omega
      · apply Finset.mem_union_right
        rw [Finset.mem_image]
        refine ⟨(n - (k₀ + 2)).toNat, Finset.mem_range.mpr ?_, ?_⟩
        · omega
        · omega
  have hterm_le : ∀ (j : ℕ) (x : ℝ), (j : ℝ) + 1 ≤ |x| →
      (1 + |x|) ^ (-12 : ℝ) ≤ ((j + 1 : ℕ) : ℝ)⁻¹ - ((j + 2 : ℕ) : ℝ)⁻¹ := by
    intro j x hx
    have hpos : (0 : ℝ) < 1 + |x| := by positivity
    have hge : ((j + 2 : ℕ) : ℝ) ≤ 1 + |x| := by push_cast; linarith
    have h1 : (1 + |x|) ^ (-12 : ℝ) ≤ ((j + 2 : ℕ) : ℝ) ^ (-2 : ℝ) := by
      have hpow1 : (1 + |x|) ^ (-12 : ℝ) ≤ (1 + |x|) ^ (-2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg x]) (by norm_num)
      have hpow2 : (1 + |x|) ^ (-2 : ℝ) ≤ ((j + 2 : ℕ) : ℝ) ^ (-2 : ℝ) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hge (by norm_num)
      exact hpow1.trans hpow2
    refine h1.trans ?_
    have hj1 : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
    have hj2 : (0 : ℝ) < ((j + 2 : ℕ) : ℝ) := by positivity
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hj2.le, Real.rpow_natCast]
    have hdiff : ((j + 1 : ℕ) : ℝ)⁻¹ - ((j + 2 : ℕ) : ℝ)⁻¹ =
        1 / (((j + 1 : ℕ) : ℝ) * ((j + 2 : ℕ) : ℝ)) := by
      field_simp [hj1.ne', hj2.ne']; push_cast; ring
    rw [hdiff, one_div]
    exact inv_anti₀ (mul_pos hj1 hj2) (by push_cast; nlinarith)
  have htele : ∑ j ∈ Finset.range M, (((j + 1 : ℕ) : ℝ)⁻¹ - ((j + 2 : ℕ) : ℝ)⁻¹) ≤ 1 := by
    have h := Finset.sum_range_sub' (fun j : ℕ => ((j + 1 : ℕ) : ℝ)⁻¹) M
    simp only [Nat.zero_add, Nat.cast_one, inv_one] at h
    have hrew : (∑ j ∈ Finset.range M, (((j + 1 : ℕ) : ℝ)⁻¹ - ((j + 2 : ℕ) : ℝ)⁻¹)) =
        1 - ((M + 1 : ℕ) : ℝ)⁻¹ := by
      convert h using 1
    rw [hrew]; linarith [inv_nonneg.mpr (show (0 : ℝ) ≤ ((M + 1 : ℕ) : ℝ) by positivity)]
  have hnn : ∀ n : ℤ, 0 ≤ (1 + |(n : ℝ) - t|) ^ (-12 : ℝ) := fun n => by positivity
  have hle1 : ∑ n ∈ Finset.Icc (-(N₀ : ℤ)) (N₀ : ℤ), (1 + |(n : ℝ) - t|) ^ (-12 : ℝ) ≤
      ∑ n ∈ ({k₀, k₀ + 1} : Finset ℤ), (1 + |(n : ℝ) - t|) ^ (-12 : ℝ) +
      ∑ n ∈ (Finset.range M).image (fun j : ℕ => k₀ - 1 - (j : ℤ)), (1 + |(n : ℝ) - t|) ^ (-12 : ℝ) +
      ∑ n ∈ (Finset.range M).image (fun j : ℕ => k₀ + 2 + (j : ℤ)), (1 + |(n : ℝ) - t|) ^ (-12 : ℝ) := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => hnn _)).trans ?_
    refine (sum_union_le_nonneg _ _ _ hnn).trans ?_
    exact add_le_add_left (sum_union_le_nonneg _ _ _ hnn) _
  have hpair : ∑ n ∈ ({k₀, k₀ + 1} : Finset ℤ), (1 + |(n : ℝ) - t|) ^ (-12 : ℝ) ≤ 2 := by
    have hle_one : ∀ n : ℤ, (1 + |(n : ℝ) - t|) ^ (-12 : ℝ) ≤ 1 := fun n => by
      calc (1 + |(n : ℝ) - t|) ^ (-12 : ℝ) ≤ (1 : ℝ) ^ (-12 : ℝ) :=
            Real.rpow_le_rpow_of_nonpos zero_lt_one (by linarith [abs_nonneg ((n : ℝ) - t)]) (by norm_num)
        _ = 1 := Real.one_rpow _
    calc _ ≤ ∑ _n ∈ ({k₀, k₀ + 1} : Finset ℤ), (1 : ℝ) := Finset.sum_le_sum fun n _ => hle_one n
      _ = (({k₀, k₀ + 1} : Finset ℤ).card : ℝ) := by simp
      _ ≤ 2 := by exact_mod_cast Finset.card_le_two
  have hleft : ∑ n ∈ (Finset.range M).image (fun j : ℕ => k₀ - 1 - (j : ℤ)), (1 + |(n : ℝ) - t|) ^ (-12 : ℝ) ≤ 1 := by
    refine (Finset.sum_image_le_of_nonneg (fun _ _ => hnn _)).trans ?_
    refine (Finset.sum_le_sum fun j _ => hterm_le j _ ?_).trans htele
    push_cast
    rw [abs_of_nonpos (by linarith)]; linarith
  have hright : ∑ n ∈ (Finset.range M).image (fun j : ℕ => k₀ + 2 + (j : ℤ)), (1 + |(n : ℝ) - t|) ^ (-12 : ℝ) ≤ 1 := by
    refine (Finset.sum_image_le_of_nonneg (fun _ _ => hnn _)).trans ?_
    refine (Finset.sum_le_sum fun j _ => hterm_le j _ ?_).trans htele
    push_cast
    rw [abs_of_nonneg (by linarith)]; linarith
  linarith

/-! ### 2. `capOmegaUS`, `b_prev ∘ capOmegaUS`, `w_P`, and `Δ_P` Derivative Bounds -/

/-- The `D`-independent map `x ↦ (√(1 - ‖x‖²), x)` in `Space (m + 1)`. -/
private def capPhi (m : ℕ) (x : Space m) : Space (m + 1) :=
  consSpaceS m (Real.sqrt (1 - ‖x‖ ^ 2), x)

private lemma consSpaceS_clm (m : ℕ) :
    ∃ L : (ℝ × Space m) →L[ℝ] Space (m + 1),
      (∀ p, L p = consSpaceS m p) ∧ ‖L‖ ≤ 2 := by
  let f : (ℝ × Space m) →ₗ[ℝ] Space (m + 1) :=
    { toFun := consSpaceS m
      map_add' := fun p q => by
        ext i; refine Fin.cases ?_ ?_ i <;> simp [consSpaceS]
      map_smul' := fun c p => by
        ext i; refine Fin.cases ?_ ?_ i <;> simp [consSpaceS] }
  let L : (ℝ × Space m) →L[ℝ] Space (m + 1) := f.toContinuousLinearMap
  refine ⟨L, fun _ => rfl, ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun p => ?_
  change ‖consSpaceS m p‖ ≤ 2 * ‖p‖
  have hsq : ‖consSpaceS m p‖ ^ 2 = p.1 ^ 2 + ‖p.2‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
    simp only [consSpaceS, Fin.cons_zero, Fin.cons_succ, Real.norm_eq_abs, sq_abs]
    rw [EuclideanSpace.norm_sq_eq]; simp_rw [Real.norm_eq_abs, sq_abs]
  have h1 : |p.1| ≤ ‖p‖ := by simpa [Real.norm_eq_abs] using norm_fst_le p
  have h2 : ‖p.2‖ ≤ ‖p‖ := norm_snd_le p
  have hle : ‖consSpaceS m p‖ ^ 2 ≤ (2 * ‖p‖) ^ 2 := by
    rw [hsq]
    have ha : p.1 ^ 2 ≤ ‖p‖ ^ 2 := by rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg p.1]) h1
    have hb : ‖p.2‖ ^ 2 ≤ ‖p‖ ^ 2 := sq_le_sq' (by linarith [norm_nonneg p.2]) h2
    nlinarith [norm_nonneg p]
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hle

/-- Globally smooth version of `capPhi m` using a bump `1` on `‖x‖ ≤ 1/4`, `0` off `‖x‖ < 1/2`. -/
private def capPhiBump (m : ℕ) : ContDiffBump (0 : Space m) :=
  ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩

private def capPhiSmooth (m : ℕ) (x : Space m) : Space (m + 1) :=
  consSpaceS m (Real.sqrt (1 - (capPhiBump m x) * ‖x‖ ^ 2), x)

private def capOmegaSmooth {m : ℕ} (D : ℝ) (U : Space (m + 1) ≃ₗᵢ[ℝ] Space (m + 1)) (v : Space m) :
    Space (m + 1) :=
  U (capPhiSmooth m (D⁻¹ • v))

private lemma capPhiSmooth_contDiff (m : ℕ) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (capPhiSmooth m) := by
  obtain ⟨L, hL, _⟩ := consSpaceS_clm m
  have heq : capPhiSmooth m = fun x => L (Real.sqrt (1 - (capPhiBump m x) * ‖x‖ ^ 2), x) :=
    funext fun x => (hL _).symm
  rw [heq]
  have hsq_cd : ContDiff ℝ (∞ : WithTop ℕ∞) (fun x : Space m => 1 - (capPhiBump m x) * ‖x‖ ^ 2) := by
    have h : (fun x : Space m => 1 - (capPhiBump m x) * ‖x‖ ^ 2) =
        fun x => 1 - (capPhiBump m x) * inner ℝ x x := by
      funext x; rw [real_inner_self_eq_norm_sq]
    rw [h]; exact contDiff_const.sub ((capPhiBump m).contDiff.mul (contDiff_id.inner ℝ contDiff_id))
  have hsqrt_cd : ContDiff ℝ (∞ : WithTop ℕ∞) (fun x : Space m => Real.sqrt (1 - (capPhiBump m x) * ‖x‖ ^ 2)) := by
    rw [contDiff_iff_contDiffAt]
    intro x
    have hpos : 1 - (capPhiBump m x) * ‖x‖ ^ 2 ≠ 0 := by
      by_cases hx : ‖x‖ < 1 / 2
      · have hb1 : (capPhiBump m x) ≤ 1 := (capPhiBump m).le_one
        have hb0 : 0 ≤ (capPhiBump m x) := (capPhiBump m).nonneg
        have hsq : ‖x‖ ^ 2 < 1 / 4 := by nlinarith [norm_nonneg x]
        nlinarith
      · have hb0 : capPhiBump m x = 0 := by
          by_contra hne
          have hm : x ∈ Function.support ((capPhiBump m) : Space m → ℝ) := hne
          rw [(capPhiBump m).support_eq, Metric.mem_ball, dist_zero_right] at hm
          exact hx hm
        rw [hb0, zero_mul, sub_zero]; norm_num
    exact (Real.contDiffAt_sqrt hpos).comp x hsq_cd.contDiffAt
  exact L.contDiff.comp (hsqrt_cd.prodMk contDiff_id)

private lemma capOmegaSmooth_contDiff {m : ℕ} (D : ℝ) (U : Space (m + 1) ≃ₗᵢ[ℝ] Space (m + 1)) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (capOmegaSmooth D U) := by
  have heq : capOmegaSmooth D U = fun w => U (capPhiSmooth m (D⁻¹ • w)) := rfl
  rw [heq]
  exact U.toContinuousLinearEquiv.contDiff.comp
    ((capPhiSmooth_contDiff m).comp ((contDiff_const (c := D⁻¹)).smul contDiff_id))

private lemma capOmegaSmooth_eq_ev {m : ℕ} {D : ℝ} (hD : 100 ≤ D)
    (U : Space (m + 1) ≃ₗᵢ[ℝ] Space (m + 1)) {v : Space m} (hv : ‖v‖ ≤ 3) :
    capOmegaUS D U =ᶠ[nhds v] capOmegaSmooth D U := by
  have hDpos : 0 < D := by linarith
  have hlt : ‖v‖ < 10 := by linarith
  filter_upwards [IsOpen.mem_nhds (isOpen_lt continuous_norm continuous_const) hlt] with w hw
  have hw_sc : D⁻¹ • w ∈ Metric.closedBall (0 : Space m) (1 / 4) := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hDpos), inv_mul_eq_div, div_le_iff₀ hDpos]
    have : ‖w‖ < 10 := hw; linarith
  have hb1 : capPhiBump m (D⁻¹ • w) = 1 := (capPhiBump m).one_of_mem_closedBall hw_sc
  dsimp only [capOmegaUS, capOmegaSmooth, capPhiSmooth]
  rw [hb1, one_mul, one_div]
  congr 2; congr 1
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hDpos), mul_pow, inv_pow, inv_mul_eq_div]

private lemma capPhi_deriv_bounds (m : ℕ) :
    ∃ C_Φ : ℕ → ℝ, (∀ k, 1 ≤ C_Φ k) ∧
      ∀ k : ℕ, ∀ x : Space m, ‖x‖ ≤ 1 / 4 → ‖iteratedFDeriv ℝ k (capPhiSmooth m) x‖ ≤ C_Φ k := by
  have hcont : ∀ k : ℕ, ContinuousOn (fun x => ‖iteratedFDeriv ℝ k (capPhiSmooth m) x‖)
      (Metric.closedBall (0 : Space m) (1 / 4)) := fun k =>
    ((capPhiSmooth_contDiff m).continuous_iteratedFDeriv (m := k) (WithTop.coe_le_coe.mpr le_top)).norm.continuousOn
  choose M hM using fun k => (isCompact_closedBall (0 : Space m) (1 / 4)).exists_bound_of_continuousOn (hcont k)
  refine ⟨fun k => max 1 (M k), fun k => le_max_left _ _, fun k x hx => ?_⟩
  have h1 := hM k x (by rw [Metric.mem_closedBall, dist_zero_right]; exact hx)
  rw [Real.norm_of_nonneg (norm_nonneg _)] at h1
  exact h1.trans (le_max_right _ _)

private lemma capOmegaSmooth_deriv_le {m : ℕ} (C_Φ : ℕ → ℝ)
    (hCΦ : ∀ k, ∀ x : Space m, ‖x‖ ≤ 1 / 4 → ‖iteratedFDeriv ℝ k (capPhiSmooth m) x‖ ≤ C_Φ k)
    {D : ℝ} (hD : 100 ≤ D) (U : Space (m + 1) ≃ₗᵢ[ℝ] Space (m + 1))
    (k : ℕ) {v : Space m} (hv : ‖v‖ ≤ 3) :
    ‖iteratedFDeriv ℝ k (capOmegaSmooth D U) v‖ ≤ C_Φ k * D⁻¹ ^ k := by
  have hDpos : 0 < D := by linarith
  obtain ⟨L, hL_def⟩ : ∃ L : Space m →L[ℝ] Space m, L = D⁻¹ • ContinuousLinearMap.id ℝ (Space m) := ⟨_, rfl⟩
  have heq : capOmegaSmooth D U = (U.toLinearIsometry : Space (m + 1) → Space (m + 1)) ∘ (capPhiSmooth m ∘ L) := by
    funext w; rw [hL_def]; rfl
  rw [heq]
  have hcomp_cd : ContDiff ℝ (∞ : WithTop ℕ∞) (capPhiSmooth m ∘ L) :=
    (capPhiSmooth_contDiff m).comp L.contDiff
  rw [U.toLinearIsometry.norm_iteratedFDeriv_comp_left
    (hcomp_cd.contDiffAt.of_le (WithTop.coe_le_coe.mpr (le_top : ((k : ℕ) : ℕ∞) ≤ ⊤))) le_rfl]
  rw [L.iteratedFDeriv_comp_right (capPhiSmooth_contDiff m) v (WithTop.coe_le_coe.mpr le_top)]
  have hL_norm : ‖L‖ ≤ D⁻¹ := by
    rw [hL_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hDpos.le) fun x => ?_
    change ‖D⁻¹ • x‖ ≤ D⁻¹ * ‖x‖
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hDpos)]
  have hLv : ‖L v‖ ≤ 1 / 4 := by
    rw [hL_def]; change ‖D⁻¹ • v‖ ≤ 1 / 4
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hDpos), inv_mul_eq_div, div_le_iff₀ hDpos]
    linarith
  have hprod : ∏ _i : Fin k, ‖L‖ ≤ D⁻¹ ^ k := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact pow_le_pow_left₀ (norm_nonneg _) hL_norm _
  exact (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
    (mul_le_mul (hCΦ k (L v) hLv) hprod (by positivity) (by
      have := norm_nonneg (iteratedFDeriv ℝ k (capPhiSmooth m) (L v))
      linarith [hCΦ k (L v) hLv]))

private lemma capOmegaUS_deriv_le {m : ℕ} (C_Φ : ℕ → ℝ)
    (hCΦ : ∀ k, ∀ x : Space m, ‖x‖ ≤ 1 / 4 → ‖iteratedFDeriv ℝ k (capPhiSmooth m) x‖ ≤ C_Φ k)
    {D : ℝ} (hD : 100 ≤ D) (U : Space (m + 1) ≃ₗᵢ[ℝ] Space (m + 1))
    (k : ℕ) {v : Space m} (hv : ‖v‖ ≤ 3) :
    ‖iteratedFDeriv ℝ k (capOmegaUS D U) v‖ ≤ C_Φ k * D⁻¹ ^ k := by
  rw [((capOmegaSmooth_eq_ev hD U hv).iteratedFDeriv ℝ k).eq_of_nhds]
  exact capOmegaSmooth_deriv_le C_Φ hCΦ hD U k hv

/-- Composition bound `‖D^k (b ∘ capOmegaSmooth D U) v‖ ≤ C_comp * (Z / D)` for `1 ≤ k ≤ M`. -/
private lemma comp_capOmegaSmooth_deriv_le {m : ℕ} (C_Φ C_b : ℕ → ℝ)
    (hCΦ1 : ∀ k, 1 ≤ C_Φ k)
    (hCΦ : ∀ k, ∀ x : Space m, ‖x‖ ≤ 1 / 4 → ‖iteratedFDeriv ℝ k (capPhiSmooth m) x‖ ≤ C_Φ k)
    (hCb1 : ∀ k, 1 ≤ C_b k)
    {Z D : ℝ} (hZ1 : 1 ≤ Z) (hZD : Z ≤ D) (hD : 100 ≤ D)
    (U : Space (m + 1) ≃ₗᵢ[ℝ] Space (m + 1))
    {b : Space (m + 1) → ℂ} (hb_cd : ContDiff ℝ (∞ : WithTop ℕ∞) b)
    (M : ℕ) (hb_der : ∀ j ≤ M, ∀ u, ‖iteratedFDeriv ℝ j b u‖ ≤ C_b j * Z ^ j)
    {k : ℕ} (hk1 : 1 ≤ k) (hkM : k ≤ M) {v : Space m} (hv : ‖v‖ ≤ 3) :
    let B_b := ∑ j ∈ Finset.range (M + 1), C_b j
    let B_Φ := ∑ j ∈ Finset.range (M + 1), C_Φ j
    ‖iteratedFDeriv ℝ k (fun w => b (capOmegaSmooth D U w)) v‖ ≤
      (k.factorial : ℝ) * B_b * B_Φ ^ k * (Z / D) := by
  intro B_b B_Φ
  have hZpos : 0 < Z := by linarith
  have hDpos : 0 < D := by linarith
  let bZ : Space (m + 1) → ℂ := fun y => b (Z⁻¹ • y)
  let gZ : Space m → Space (m + 1) := fun w => Z • capOmegaSmooth D U w
  have heq : (fun w => b (capOmegaSmooth D U w)) = bZ ∘ gZ := by
    funext w; dsimp only [bZ, gZ, Function.comp_apply]
    rw [smul_smul, inv_mul_cancel₀ hZpos.ne', one_smul]
  rw [heq]
  have hbZ_cd : ContDiff ℝ (∞ : WithTop ℕ∞) bZ :=
    hb_cd.comp ((contDiff_const (c := Z⁻¹)).smul contDiff_id)
  have hgZ_cd : ContDiff ℝ (∞ : WithTop ℕ∞) gZ :=
    (contDiff_const (c := Z)).smul (capOmegaSmooth_contDiff D U)
  have hBΦ_ge1 : 1 ≤ B_Φ :=
    (hCΦ1 0).trans (Finset.single_le_sum (fun j _ => le_trans zero_le_one (hCΦ1 j)) (Finset.mem_range.mpr (by omega)))
  have hBb_ge1 : 1 ≤ B_b :=
    (hCb1 0).trans (Finset.single_le_sum (fun j _ => le_trans zero_le_one (hCb1 j)) (Finset.mem_range.mpr (by omega)))
  have hbZ_der : ∀ i, i ≤ k → ‖iteratedFDeriv ℝ i bZ (gZ v)‖ ≤ B_b := by
    intro i hi
    obtain ⟨Lz, hLz_def⟩ : ∃ Lz : Space (m + 1) →L[ℝ] Space (m + 1),
        Lz = Z⁻¹ • ContinuousLinearMap.id ℝ (Space (m + 1)) := ⟨_, rfl⟩
    have hbZ_eq : bZ = b ∘ Lz := by funext y; rw [hLz_def]; rfl
    rw [hbZ_eq, Lz.iteratedFDeriv_comp_right hb_cd (gZ v) (WithTop.coe_le_coe.mpr le_top)]
    have hLz_norm : ‖Lz‖ ≤ Z⁻¹ := by
      rw [hLz_def]
      refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hZpos.le) fun x => ?_
      change ‖Z⁻¹ • x‖ ≤ Z⁻¹ * ‖x‖
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hZpos)]
    have hprod : ∏ _j : Fin i, ‖Lz‖ ≤ Z⁻¹ ^ i := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact pow_le_pow_left₀ (norm_nonneg _) hLz_norm _
    calc ‖(iteratedFDeriv ℝ i b (Lz (gZ v))).compContinuousLinearMap (fun _ => Lz)‖
        ≤ ‖iteratedFDeriv ℝ i b (Lz (gZ v))‖ * ∏ _j : Fin i, ‖Lz‖ :=
          ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
      _ ≤ (C_b i * Z ^ i) * Z⁻¹ ^ i :=
          mul_le_mul (hb_der i (by omega) _) hprod (by positivity) (by have := hCb1 i; positivity)
      _ = C_b i := by rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ hZpos.ne', one_pow, mul_one]
      _ ≤ B_b := Finset.single_le_sum (fun j _ => le_trans zero_le_one (hCb1 j))
          (Finset.mem_range.mpr (by omega))
  have hgZ_der : ∀ i, 1 ≤ i → i ≤ k → ‖iteratedFDeriv ℝ i gZ v‖ ≤ (B_Φ * (Z / D)) ^ i := by
    intro i hi1 hik
    rw [show gZ = fun w => Z • capOmegaSmooth D U w from rfl,
      iteratedFDeriv_const_smul_apply' ((capOmegaSmooth_contDiff D U).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)),
      norm_smul, Real.norm_eq_abs, abs_of_pos hZpos]
    have h1 := capOmegaSmooth_deriv_le C_Φ hCΦ hD U i hv
    have hCΦ_le : C_Φ i ≤ B_Φ ^ i := by
      have hle : C_Φ i ≤ B_Φ := Finset.single_le_sum (fun j _ => le_trans zero_le_one (hCΦ1 j))
        (Finset.mem_range.mpr (by omega))
      exact hle.trans (le_self_pow₀ hBΦ_ge1 (by omega))
    have hZ_le : Z ≤ Z ^ i := le_self_pow₀ hZ1 (by omega)
    have hCΦ_nn : 0 ≤ C_Φ i := le_trans zero_le_one (hCΦ1 i)
    calc Z * ‖iteratedFDeriv ℝ i (capOmegaSmooth D U) v‖
        ≤ Z * (C_Φ i * D⁻¹ ^ i) := mul_le_mul_of_nonneg_left h1 hZpos.le
      _ ≤ Z ^ i * (B_Φ ^ i * D⁻¹ ^ i) :=
          mul_le_mul hZ_le (mul_le_mul_of_nonneg_right hCΦ_le (by positivity))
            (mul_nonneg hCΦ_nn (by positivity)) (by positivity)
      _ = (B_Φ * (Z / D)) ^ i := by rw [div_eq_mul_inv, mul_pow, mul_pow]; ring
  have hcomp := norm_iteratedFDeriv_comp_le hbZ_cd hgZ_cd (WithTop.coe_le_coe.mpr (le_top : ((k : ℕ) : ℕ∞) ≤ ⊤)) v
    (C := B_b) (D := B_Φ * (Z / D)) hbZ_der hgZ_der
  refine hcomp.trans ?_
  rw [mul_pow]
  have hZD_le1 : Z / D ≤ 1 := (div_le_one hDpos).mpr hZD
  have hpow_le : (Z / D) ^ k ≤ Z / D := pow_le_of_le_one (by positivity) hZD_le1 (by omega)
  have hBb0 : 0 ≤ B_b := by linarith
  have hBΦ0 : 0 ≤ B_Φ := by linarith
  have hfac_nn : 0 ≤ (k.factorial : ℝ) * B_b * B_Φ ^ k :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hBb0) (pow_nonneg hBΦ0 k)
  calc (k.factorial : ℝ) * B_b * (B_Φ ^ k * (Z / D) ^ k)
      = ((k.factorial : ℝ) * B_b * B_Φ ^ k) * (Z / D) ^ k := by ring
    _ ≤ ((k.factorial : ℝ) * B_b * B_Φ ^ k) * (Z / D) :=
        mul_le_mul_of_nonneg_left hpow_le hfac_nn
    _ = _ := by ring

private lemma comp_capOmegaUS_deriv_le {m : ℕ} (C_Φ C_b : ℕ → ℝ)
    (hCΦ1 : ∀ k, 1 ≤ C_Φ k)
    (hCΦ : ∀ k, ∀ x : Space m, ‖x‖ ≤ 1 / 4 → ‖iteratedFDeriv ℝ k (capPhiSmooth m) x‖ ≤ C_Φ k)
    (hCb1 : ∀ k, 1 ≤ C_b k)
    {Z D : ℝ} (hZ1 : 1 ≤ Z) (hZD : Z ≤ D) (hD : 100 ≤ D)
    (U : Space (m + 1) ≃ₗᵢ[ℝ] Space (m + 1))
    {b : Space (m + 1) → ℂ} (hb_cd : ContDiff ℝ (∞ : WithTop ℕ∞) b)
    (M : ℕ) (hb_der : ∀ j ≤ M, ∀ u, ‖iteratedFDeriv ℝ j b u‖ ≤ C_b j * Z ^ j)
    {k : ℕ} (hk1 : 1 ≤ k) (hkM : k ≤ M) {v : Space m} (hv : ‖v‖ ≤ 3) :
    let B_b := ∑ j ∈ Finset.range (M + 1), C_b j
    let B_Φ := ∑ j ∈ Finset.range (M + 1), C_Φ j
    ‖iteratedFDeriv ℝ k (fun w => b (capOmegaUS D U w)) v‖ ≤
      (k.factorial : ℝ) * B_b * B_Φ ^ k * (Z / D) := by
  have hev : (fun w => b (capOmegaUS D U w)) =ᶠ[nhds v] (fun w => b (capOmegaSmooth D U w)) :=
    (capOmegaSmooth_eq_ev hD U hv).mono fun w hw => congrArg b hw
  rw [(hev.iteratedFDeriv ℝ k).eq_of_nhds]
  exact comp_capOmegaSmooth_deriv_le C_Φ C_b hCΦ1 hCΦ hCb1 hZ1 hZD hD U hb_cd M hb_der hk1 hkM hv

/-- Derivative bounds for `w_P(v) = piProj (capOmegaUS D U v) P_diff` and
`φ_prev^{(j)}(t - w_P(v))` for `‖v‖ ≤ 3`, `1 ≤ Z ≤ D`, `100 ≤ D`. -/
private lemma wP_and_phi_deriv_le {m : ℕ} (C_Φ : ℕ → ℝ)
    (hCΦ1 : ∀ k, 1 ≤ C_Φ k)
    (hCΦ : ∀ k, ∀ x : Space m, ‖x‖ ≤ 1 / 4 → ‖iteratedFDeriv ℝ k (capPhiSmooth m) x‖ ≤ C_Φ k)
    {Z D : ℝ} (hZ1 : 1 ≤ Z) (hZD : Z ≤ D) (hD : 100 ≤ D)
    (U : Space (m + 1) ≃ₗᵢ[ℝ] Space (m + 1)) (θ : Space (m + 1))
    (hU : U (EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ)) = θ)
    (P_diff : Param (m + 1)) (hPd1 : ‖P_diff.1‖ ≤ ((m + 1 : ℕ) : ℝ) * Z)
    (φ_prev : SchwartzMap ℝ ℂ) (M : ℕ)
    (C_φ : ℝ) (hCφ1 : 1 ≤ C_φ)
    (hCφ : ∀ s ≤ 2 * M, ∀ x : ℝ, (1 + |x|) ^ 12 * ‖iteratedDeriv s φ_prev x‖ ≤ C_φ) :
    let B_w : ℝ := ((m + 1 : ℕ) : ℝ) * (∑ j ∈ Finset.range (M + 1), C_Φ j)
    let wP : Space m → ℝ := fun w => piProj (capOmegaUS D U w) P_diff
    (∀ v, ‖v‖ ≤ 3 → |wP v - piProj θ P_diff| ≤ 6 * ((m + 1 : ℕ) : ℝ)) ∧
    (∀ k, 1 ≤ k → k ≤ M → ∀ v, ‖v‖ ≤ 3 → ‖iteratedFDeriv ℝ k wP v‖ ≤ (B_w * (Z / D)) ^ k) ∧
    (∀ j ≤ M, ∀ k ≤ M, ∀ (n : ℤ) (t : ℝ) (v : Space m), ‖v‖ ≤ 3 → |t - (n : ℝ)| ≤ 2 →
      ‖iteratedFDeriv ℝ k (fun w => iteratedDeriv j φ_prev (t - wP w)) v‖ ≤
        (k.factorial : ℝ) * C_φ * (3 + 6 * ((m + 1 : ℕ) : ℝ)) ^ 12 * B_w ^ k *
          (if k = 0 then 1 else Z / D) * (1 + |(n : ℝ) - piProj θ P_diff|) ^ (-12 : ℝ)) := by
  intro B_w wP
  have hDpos : 0 < D := by linarith
  have hZpos : 0 < Z := by linarith
  have hBΦ_ge1 : 1 ≤ ∑ j ∈ Finset.range (M + 1), C_Φ j :=
    (hCΦ1 0).trans (Finset.single_le_sum (fun j _ => le_trans zero_le_one (hCΦ1 j)) (Finset.mem_range.mpr (by omega)))
  have hBw_ge1 : 1 ≤ B_w := by
    have hm1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
    dsimp only [B_w]; nlinarith
  let wPs : Space m → ℝ := fun w => piProj (capOmegaSmooth D U w) P_diff
  have hwPs_cd : ContDiff ℝ (∞ : WithTop ℕ∞) wPs :=
    contDiff_const.add (contDiff_const.inner ℝ (capOmegaSmooth_contDiff D U))
  -- Part A: `|wP v - piProj θ P_diff| ≤ 6 * (m + 1)`
  have hdiff_bd : ∀ v : Space m, ‖v‖ ≤ 3 → |wP v - piProj θ P_diff| ≤ 6 * ((m + 1 : ℕ) : ℝ) := by
    intro v hv
    have hsub : wP v - piProj θ P_diff = inner ℝ P_diff.1 (capOmegaUS D U v - θ) := by
      dsimp only [wP]; unfold piProj; rw [inner_sub_right]; ring
    rw [hsub]
    have hcap_dist : ‖capOmegaUS D U v - θ‖ ≤ 2 * ‖v‖ / D := by
      have h1 : capOmegaUS D U v - θ =
          U (consSpaceS m (Real.sqrt (1 - ‖v‖ ^ 2 / D ^ 2) - 1, (1 / D) • v)) := by
        dsimp only [capOmegaUS]
        have he0 : consSpaceS m (1, (0 : Space m)) = EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ) := by
          ext i; refine Fin.cases ?_ ?_ i <;> simp [consSpaceS]
        rw [← hU, ← he0, ← map_sub]
        congr 1; ext i; refine Fin.cases ?_ ?_ i <;> simp [consSpaceS]
      rw [h1, U.norm_map]
      have hsq : ‖consSpaceS m (Real.sqrt (1 - ‖v‖ ^ 2 / D ^ 2) - 1, (1 / D) • v)‖ ^ 2 ≤ (2 * ‖v‖ / D) ^ 2 := by
        have hnsq : ‖consSpaceS m (Real.sqrt (1 - ‖v‖ ^ 2 / D ^ 2) - 1, (1 / D) • v)‖ ^ 2 =
            (Real.sqrt (1 - ‖v‖ ^ 2 / D ^ 2) - 1) ^ 2 + ‖(1 / D) • v‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
          simp only [consSpaceS, Fin.cons_zero, Fin.cons_succ, Real.norm_eq_abs, sq_abs]
          congr 1; rw [EuclideanSpace.norm_sq_eq]; simp_rw [Real.norm_eq_abs, sq_abs]
        rw [hnsq, norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hDpos),
          mul_pow, one_div, inv_pow, inv_mul_eq_div]
        have hs0 : 0 ≤ 1 - ‖v‖ ^ 2 / D ^ 2 := by
          have : ‖v‖ ^ 2 / D ^ 2 ≤ 1 := by rw [div_le_one (pow_pos hDpos 2)]; nlinarith [norm_nonneg v]
          linarith
        have hsr0 : 0 ≤ Real.sqrt (1 - ‖v‖ ^ 2 / D ^ 2) := Real.sqrt_nonneg _
        have hsr1 : Real.sqrt (1 - ‖v‖ ^ 2 / D ^ 2) ≤ 1 := Real.sqrt_le_one.mpr (by linarith [div_nonneg (sq_nonneg ‖v‖) (sq_nonneg D)])
        have hsq_r : Real.sqrt (1 - ‖v‖ ^ 2 / D ^ 2) ^ 2 = 1 - ‖v‖ ^ 2 / D ^ 2 := Real.sq_sqrt hs0
        have hfac : (1 - Real.sqrt (1 - ‖v‖ ^ 2 / D ^ 2)) * (1 + Real.sqrt (1 - ‖v‖ ^ 2 / D ^ 2)) = ‖v‖ ^ 2 / D ^ 2 := by nlinarith
        have hsub_le : (Real.sqrt (1 - ‖v‖ ^ 2 / D ^ 2) - 1) ^ 2 ≤ ‖v‖ ^ 2 / D ^ 2 := by nlinarith
        have h4 : (2 * ‖v‖ / D) ^ 2 = 4 * (‖v‖ ^ 2 / D ^ 2) := by ring
        rw [h4]; linarith [div_nonneg (sq_nonneg ‖v‖) (sq_nonneg D)]
      exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
    calc |inner ℝ P_diff.1 (capOmegaUS D U v - θ)|
        ≤ ‖P_diff.1‖ * ‖capOmegaUS D U v - θ‖ := abs_real_inner_le_norm _ _
      _ ≤ (((m + 1 : ℕ) : ℝ) * Z) * (2 * ‖v‖ / D) :=
          mul_le_mul hPd1 hcap_dist (norm_nonneg _) (by positivity)
      _ ≤ (((m + 1 : ℕ) : ℝ) * Z) * (6 / D) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by linarith) hDpos.le) (by positivity)
      _ = 6 * ((m + 1 : ℕ) : ℝ) * (Z / D) := by ring
      _ ≤ 6 * ((m + 1 : ℕ) : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left ((div_le_one hDpos).mpr hZD) (by positivity)
      _ = 6 * ((m + 1 : ℕ) : ℝ) := mul_one _
  -- Part B: `‖D^k wPs v‖ ≤ (B_w * (Z / D)) ^ k` and same for `wP` for `1 ≤ k ≤ M`
  have hwPs_der : ∀ k, 1 ≤ k → k ≤ M → ∀ v, ‖v‖ ≤ 3 → ‖iteratedFDeriv ℝ k wPs v‖ ≤ (B_w * (Z / D)) ^ k := by
    intro k hk1 hkM v hv
    let L_in : Space (m + 1) →L[ℝ] ℝ := innerSL ℝ P_diff.1
    have hwP_eq : wPs = fun w => P_diff.2 + L_in (capOmegaSmooth D U w) := by
      funext w; dsimp only [wPs, L_in]; unfold piProj; rfl
    have hcd_comp : ContDiff ℝ (∞ : WithTop ℕ∞) (fun w => L_in (capOmegaSmooth D U w)) :=
      L_in.contDiff.comp (capOmegaSmooth_contDiff D U)
    have hadd_eq : iteratedFDeriv ℝ k wPs v = iteratedFDeriv ℝ k (fun w => L_in (capOmegaSmooth D U w)) v := by
      rw [hwP_eq]
      change iteratedFDeriv ℝ k ((fun _ : Space m => P_diff.2) + fun w => L_in (capOmegaSmooth D U w)) v = _
      have h1 := iteratedFDeriv_add_apply (i := k) (x := v) (f := fun _ : Space m => P_diff.2)
        (g := fun w => L_in (capOmegaSmooth D U w))
        (contDiffAt_const.of_le (WithTop.coe_le_coe.mpr (le_top : ((k : ℕ) : ℕ∞) ≤ ⊤)))
        (hcd_comp.contDiffAt.of_le (WithTop.coe_le_coe.mpr (le_top : ((k : ℕ) : ℕ∞) ≤ ⊤)))
      rw [h1, iteratedFDeriv_const_of_ne (by omega : k ≠ 0), Pi.zero_apply, zero_add]
    rw [hadd_eq]
    have hcomp_eq : iteratedFDeriv ℝ k (fun w => L_in (capOmegaSmooth D U w)) v =
        L_in.compContinuousMultilinearMap (iteratedFDeriv ℝ k (capOmegaSmooth D U) v) :=
      L_in.iteratedFDeriv_comp_left ((capOmegaSmooth_contDiff D U).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)) le_rfl
    rw [hcomp_eq]
    have hLin_norm : ‖L_in‖ ≤ ((m + 1 : ℕ) : ℝ) * Z := by
      refine (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg P_diff.1) fun x => ?_).trans hPd1
      change |inner ℝ P_diff.1 x| ≤ ‖P_diff.1‖ * ‖x‖
      exact abs_real_inner_le_norm _ _
    have hCΦ_le : C_Φ k ≤ (∑ j ∈ Finset.range (M + 1), C_Φ j) ^ k := by
      have h1 : C_Φ k ≤ ∑ j ∈ Finset.range (M + 1), C_Φ j :=
        Finset.single_le_sum (fun j _ => le_trans zero_le_one (hCΦ1 j)) (Finset.mem_range.mpr (by omega))
      exact h1.trans (le_self_pow₀ hBΦ_ge1 (by omega))
    have hm1_le : ((m + 1 : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) ^ k :=
      le_self_pow₀ (by exact_mod_cast Nat.succ_pos m) (by omega)
    have hZ_le : Z ≤ Z ^ k := le_self_pow₀ hZ1 (by omega)
    have hCΦk0 : 0 ≤ C_Φ k := le_trans zero_le_one (hCΦ1 k)
    calc ‖L_in.compContinuousMultilinearMap (iteratedFDeriv ℝ k (capOmegaSmooth D U) v)‖
        ≤ ‖L_in‖ * ‖iteratedFDeriv ℝ k (capOmegaSmooth D U) v‖ :=
          L_in.norm_compContinuousMultilinearMap_le _
      _ ≤ (((m + 1 : ℕ) : ℝ) * Z) * (C_Φ k * D⁻¹ ^ k) :=
          mul_le_mul hLin_norm (capOmegaSmooth_deriv_le C_Φ hCΦ hD U k hv) (norm_nonneg _) (by positivity)
      _ ≤ (((m + 1 : ℕ) : ℝ) ^ k * Z ^ k) * ((∑ j ∈ Finset.range (M + 1), C_Φ j) ^ k * D⁻¹ ^ k) :=
          mul_le_mul (mul_le_mul hm1_le hZ_le hZpos.le (by positivity))
            (mul_le_mul_of_nonneg_right hCΦ_le (by positivity)) (by positivity) (by positivity)
      _ = (B_w * (Z / D)) ^ k := by
          dsimp only [B_w]; rw [div_eq_mul_inv, mul_pow, mul_pow, mul_pow]; ring
  have hwP_der : ∀ k, 1 ≤ k → k ≤ M → ∀ v, ‖v‖ ≤ 3 → ‖iteratedFDeriv ℝ k wP v‖ ≤ (B_w * (Z / D)) ^ k := by
    intro k hk1 hkM v hv
    have hev : wP =ᶠ[nhds v] wPs := (capOmegaSmooth_eq_ev hD U hv).mono fun w hw => by dsimp only [wP, wPs]; rw [hw]
    rw [(hev.iteratedFDeriv ℝ k).eq_of_nhds]
    exact hwPs_der k hk1 hkM v hv
  refine ⟨hdiff_bd, hwP_der, fun j hj k hk n t v hv htn => ?_⟩
  -- Peetre comparison between `1 + |t - wP v|` and `1 + |n - piProj θ P_diff|`
  have hpeetre : (1 + |t - wP v|) ^ (-12 : ℝ) ≤
      (3 + 6 * ((m + 1 : ℕ) : ℝ)) ^ 12 * (1 + |(n : ℝ) - piProj θ P_diff|) ^ (-12 : ℝ) := by
    have htri : 1 + |(n : ℝ) - piProj θ P_diff| ≤ (3 + 6 * ((m + 1 : ℕ) : ℝ)) * (1 + |t - wP v|) := by
      have h1 : |(n : ℝ) - piProj θ P_diff| ≤ |t - (n : ℝ)| + |wP v - piProj θ P_diff| + |t - wP v| := by
        have heq : (n : ℝ) - piProj θ P_diff = -(t - (n : ℝ)) + (wP v - piProj θ P_diff) + (t - wP v) := by ring
        rw [heq]
        calc _ ≤ |-(t - (n : ℝ)) + (wP v - piProj θ P_diff)| + |t - wP v| := abs_add_le _ _
          _ ≤ |-(t - (n : ℝ))| + |wP v - piProj θ P_diff| + |t - wP v| := by gcongr; exact abs_add_le _ _
          _ = _ := by rw [abs_neg]
      have h2 := hdiff_bd v hv
      nlinarith [abs_nonneg (t - wP v)]
    have hpow := Real.rpow_le_rpow_of_nonpos (by positivity) htri (show (-12 : ℝ) ≤ 0 by norm_num)
    rw [Real.mul_rpow (by positivity) (by positivity)] at hpow
    have h3pos : (0 : ℝ) < 3 + 6 * ((m + 1 : ℕ) : ℝ) := by positivity
    rw [Real.rpow_neg h3pos.le, show (12 : ℝ) = ((12 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hpow
    have hmul := mul_le_mul_of_nonneg_left hpow (show (0 : ℝ) ≤ (3 + 6 * ((m + 1 : ℕ) : ℝ)) ^ 12 by positivity)
    rw [← mul_assoc, mul_inv_cancel₀ (pow_pos h3pos 12).ne', one_mul] at hmul
    exact hmul
  have hφ_at : ∀ r ≤ M, ‖iteratedDeriv (j + r) φ_prev (t - wP v)‖ ≤
      C_φ * (3 + 6 * ((m + 1 : ℕ) : ℝ)) ^ 12 * (1 + |(n : ℝ) - piProj θ P_diff|) ^ (-12 : ℝ) := by
    intro r hr
    have h1 := hCφ (j + r) (by omega) (t - wP v)
    have hpos : (0 : ℝ) < (1 + |t - wP v|) ^ 12 := by positivity
    have h2 : ‖iteratedDeriv (j + r) φ_prev (t - wP v)‖ ≤ C_φ * (1 + |t - wP v|) ^ (-12 : ℝ) := by
      rw [show (-12 : ℝ) = -((12 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by positivity), Real.rpow_natCast,
        ← div_eq_mul_inv, le_div_iff₀ hpos, mul_comm]
      exact h1
    calc ‖iteratedDeriv (j + r) φ_prev (t - wP v)‖
        ≤ C_φ * (1 + |t - wP v|) ^ (-12 : ℝ) := h2
      _ ≤ C_φ * ((3 + 6 * ((m + 1 : ℕ) : ℝ)) ^ 12 * (1 + |(n : ℝ) - piProj θ P_diff|) ^ (-12 : ℝ)) :=
          mul_le_mul_of_nonneg_left hpeetre (by linarith)
      _ = _ := by ring
  cases k with
  | zero =>
    simp only [Nat.factorial_zero, Nat.cast_one, one_mul, pow_zero, mul_one, ↓reduceIte,
      norm_iteratedFDeriv_zero]
    simpa [add_zero] using hφ_at 0 (Nat.zero_le M)
  | succ k' =>
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    have hev : (fun w => iteratedDeriv j φ_prev (t - wP w)) =ᶠ[nhds v]
        (fun w => iteratedDeriv j φ_prev (t - wPs w)) :=
      (capOmegaSmooth_eq_ev hD U hv).mono fun w hw => by dsimp only [wP, wPs]; rw [hw]
    rw [(hev.iteratedFDeriv ℝ (k' + 1)).eq_of_nhds]
    have hwP_eq_v : wPs v = wP v := by
      have := (capOmegaSmooth_eq_ev hD U hv).self_of_nhds
      dsimp only [wP, wPs]; rw [this]
    have hφj_cd : ContDiff ℝ (∞ : WithTop ℕ∞) (iteratedDeriv j (fun s => φ_prev s)) :=
      contDiff_iteratedDeriv_schwartz φ_prev j
    have hcomp := norm_iteratedFDeriv_comp_le hφj_cd (contDiff_const.sub hwPs_cd)
      (WithTop.coe_le_coe.mpr (le_top : ((k' + 1 : ℕ) : ℕ∞) ≤ ⊤)) v
      (C := C_φ * (3 + 6 * ((m + 1 : ℕ) : ℝ)) ^ 12 * (1 + |(n : ℝ) - piProj θ P_diff|) ^ (-12 : ℝ))
      (D := B_w * (Z / D))
      (fun r hrk => by
        rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_add_eq, hwP_eq_v]
        exact hφ_at r (by omega))
      (fun r hr1 hrk => by
        have hsub_eq : iteratedFDeriv ℝ r (fun w => t - wPs w) v = -(iteratedFDeriv ℝ r wPs v) := by
          change iteratedFDeriv ℝ r ((fun _ : Space m => t) - wPs) v = _
          have h1 := iteratedFDeriv_sub_apply (i := r) (x := v) (f := fun _ : Space m => t) (g := wPs)
            (contDiffAt_const.of_le (WithTop.coe_le_coe.mpr (le_top : ((r : ℕ) : ℕ∞) ≤ ⊤)))
            (hwPs_cd.contDiffAt.of_le (WithTop.coe_le_coe.mpr (le_top : ((r : ℕ) : ℕ∞) ≤ ⊤)))
          rw [h1, iteratedFDeriv_const_of_ne (by omega : r ≠ 0), Pi.zero_apply, zero_sub]
        rw [hsub_eq, norm_neg]
        exact hwPs_der r hr1 (by omega) v hv)
    refine hcomp.trans ?_
    rw [mul_pow]
    have hZD_le1 : Z / D ≤ 1 := (div_le_one hDpos).mpr hZD
    have hpow_le : (Z / D) ^ (k' + 1) ≤ Z / D :=
      pow_le_of_le_one (by positivity) hZD_le1 (Nat.succ_ne_zero k')
    have hfac_nn : 0 ≤ (((k' + 1).factorial : ℝ) *
        (C_φ * (3 + 6 * ((m + 1 : ℕ) : ℝ)) ^ 12 * (1 + |(n : ℝ) - piProj θ P_diff|) ^ (-12 : ℝ)) *
        B_w ^ (k' + 1)) := by positivity
    calc (((k' + 1).factorial : ℝ) *
            (C_φ * (3 + 6 * ((m + 1 : ℕ) : ℝ)) ^ 12 * (1 + |(n : ℝ) - piProj θ P_diff|) ^ (-12 : ℝ)) *
            (B_w ^ (k' + 1) * (Z / D) ^ (k' + 1)))
        = (((k' + 1).factorial : ℝ) *
            (C_φ * (3 + 6 * ((m + 1 : ℕ) : ℝ)) ^ 12 * (1 + |(n : ℝ) - piProj θ P_diff|) ^ (-12 : ℝ)) *
            B_w ^ (k' + 1)) * (Z / D) ^ (k' + 1) := by ring
      _ ≤ (((k' + 1).factorial : ℝ) *
            (C_φ * (3 + 6 * ((m + 1 : ℕ) : ℝ)) ^ 12 * (1 + |(n : ℝ) - piProj θ P_diff|) ^ (-12 : ℝ)) *
            B_w ^ (k' + 1)) * (Z / D) := mul_le_mul_of_nonneg_left hpow_le hfac_nn
      _ = _ := by ring

/-! ### 3. Derivative Bounds on `Δ_P(v)` and Coordinate Products -/

/-- `Δ_P(v) := chartLS D θ P_diff - (0, w_P(v))` satisfies `‖D^k Δ_P(v)‖ ≤ C * (Z / D)`
for ALL `0 ≤ k ≤ M`! -/
private lemma deltaP_coord_deriv_le {m : ℕ} (C_Φ : ℕ → ℝ)
    (hCΦ1 : ∀ k, 1 ≤ C_Φ k)
    (hCΦ : ∀ k, ∀ x : Space m, ‖x‖ ≤ 1 / 4 → ‖iteratedFDeriv ℝ k (capPhiSmooth m) x‖ ≤ C_Φ k)
    {Z D : ℝ} (hZ1 : 1 ≤ Z) (hZD : Z ≤ D) (hD : 100 ≤ D)
    (U : Space (m + 1) ≃ₗᵢ[ℝ] Space (m + 1)) (θ : Space (m + 1))
    (hθ : θ ∈ unitSphere (m + 1))
    (hU : U (EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ)) = θ)
    (P_diff : Param (m + 1)) (hPd1 : ‖P_diff.1‖ ≤ ((m + 1 : ℕ) : ℝ) * Z)
    (M : ℕ) :
    let B_w : ℝ := ((m + 1 : ℕ) : ℝ) * (∑ j ∈ Finset.range (M + 1), C_Φ j)
    let C_Δ : ℝ := 10 * ((m + 1 : ℕ) : ℝ) * B_w ^ M
    let ΔP : Space m → Param (m + 1) := fun w =>
      chartLS D θ P_diff - ((0 : Space (m + 1)), piProj (capOmegaUS D U w) P_diff)
    ∀ (a : Fin (m + 2)) (k : ℕ), k ≤ M → ∀ v : Space m, ‖v‖ ≤ 3 →
      ‖iteratedFDeriv ℝ k (fun w => paramCoordS (m + 1) a (ΔP w)) v‖ ≤ C_Δ * (Z / D) := by
  intro B_w C_Δ ΔP a k hk v hv
  have hDpos : 0 < D := by linarith
  have hZpos : 0 < Z := by linarith
  have hθn : ‖θ‖ = 1 := by rwa [unitSphere, Metric.mem_sphere, dist_zero_right] at hθ
  have hBΦ_ge1 : 1 ≤ ∑ j ∈ Finset.range (M + 1), C_Φ j :=
    (hCΦ1 0).trans (Finset.single_le_sum (fun j _ => le_trans zero_le_one (hCΦ1 j)) (Finset.mem_range.mpr (by omega)))
  have hBw_ge1 : 1 ≤ B_w := by
    have hm1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
    dsimp only [B_w]; nlinarith
  have hBw_pow_ge1 : 1 ≤ B_w ^ M := one_le_pow₀ hBw_ge1
  refine Fin.lastCases ?_ ?_ a
  · -- Last coordinate: `(ΔP w).2 = piProj θ P_diff - piProj (capOmegaUS D U w) P_diff`!
    have heq : (fun w => paramCoordS (m + 1) (Fin.last (m + 1)) (ΔP w)) =
        fun w => piProj θ P_diff - piProj (capOmegaUS D U w) P_diff := by
      funext w; simp [paramCoordS, ΔP, chartLS]
    rw [heq]
    cases k with
    | zero =>
      rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, abs_sub_comm]
      have hsub : piProj (capOmegaUS D U v) P_diff - piProj θ P_diff =
          inner ℝ P_diff.1 (capOmegaUS D U v - θ) := by
        unfold piProj; rw [inner_sub_right]; ring
      rw [hsub]
      have hcap_dist : ‖capOmegaUS D U v - θ‖ ≤ 2 * ‖v‖ / D := by
        have h1 : capOmegaUS D U v - θ =
            U (consSpaceS m (Real.sqrt (1 - ‖v‖ ^ 2 / D ^ 2) - 1, (1 / D) • v)) := by
          dsimp only [capOmegaUS]
          have he0 : consSpaceS m (1, (0 : Space m)) = EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ) := by
            ext i; refine Fin.cases ?_ ?_ i <;> simp [consSpaceS]
          rw [← hU, ← he0, ← map_sub]
          congr 1; ext i; refine Fin.cases ?_ ?_ i <;> simp [consSpaceS]
        rw [h1, U.norm_map]
        have hsq : ‖consSpaceS m (Real.sqrt (1 - ‖v‖ ^ 2 / D ^ 2) - 1, (1 / D) • v)‖ ^ 2 ≤ (2 * ‖v‖ / D) ^ 2 := by
          have hnsq : ‖consSpaceS m (Real.sqrt (1 - ‖v‖ ^ 2 / D ^ 2) - 1, (1 / D) • v)‖ ^ 2 =
              (Real.sqrt (1 - ‖v‖ ^ 2 / D ^ 2) - 1) ^ 2 + ‖(1 / D) • v‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
            simp only [consSpaceS, Fin.cons_zero, Fin.cons_succ, Real.norm_eq_abs, sq_abs]
            congr 1; rw [EuclideanSpace.norm_sq_eq]; simp_rw [Real.norm_eq_abs, sq_abs]
          rw [hnsq, norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hDpos),
            mul_pow, one_div, inv_pow, inv_mul_eq_div]
          have hs0 : 0 ≤ 1 - ‖v‖ ^ 2 / D ^ 2 := by
            have : ‖v‖ ^ 2 / D ^ 2 ≤ 1 := by rw [div_le_one (pow_pos hDpos 2)]; nlinarith [norm_nonneg v]
            linarith
          have hsr0 : 0 ≤ Real.sqrt (1 - ‖v‖ ^ 2 / D ^ 2) := Real.sqrt_nonneg _
          have hsr1 : Real.sqrt (1 - ‖v‖ ^ 2 / D ^ 2) ≤ 1 := Real.sqrt_le_one.mpr (by linarith [div_nonneg (sq_nonneg ‖v‖) (sq_nonneg D)])
          have hsq_r : Real.sqrt (1 - ‖v‖ ^ 2 / D ^ 2) ^ 2 = 1 - ‖v‖ ^ 2 / D ^ 2 := Real.sq_sqrt hs0
          have hfac : (1 - Real.sqrt (1 - ‖v‖ ^ 2 / D ^ 2)) * (1 + Real.sqrt (1 - ‖v‖ ^ 2 / D ^ 2)) = ‖v‖ ^ 2 / D ^ 2 := by nlinarith
          have hsub_le : (Real.sqrt (1 - ‖v‖ ^ 2 / D ^ 2) - 1) ^ 2 ≤ ‖v‖ ^ 2 / D ^ 2 := by nlinarith
          have h4 : (2 * ‖v‖ / D) ^ 2 = 4 * (‖v‖ ^ 2 / D ^ 2) := by ring
          rw [h4]; linarith [div_nonneg (sq_nonneg ‖v‖) (sq_nonneg D)]
        exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
      calc |inner ℝ P_diff.1 (capOmegaUS D U v - θ)|
          ≤ ‖P_diff.1‖ * ‖capOmegaUS D U v - θ‖ := abs_real_inner_le_norm _ _
        _ ≤ (((m + 1 : ℕ) : ℝ) * Z) * (2 * ‖v‖ / D) :=
            mul_le_mul hPd1 hcap_dist (norm_nonneg _) (by positivity)
        _ ≤ (((m + 1 : ℕ) : ℝ) * Z) * (6 / D) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by linarith) hDpos.le) (by positivity)
        _ = 6 * ((m + 1 : ℕ) : ℝ) * (Z / D) := by ring
        _ ≤ C_Δ * (Z / D) := by
            dsimp only [C_Δ]
            have hm1 : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by positivity
            exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
    | succ k' =>
      have hwP_cd : ContDiff ℝ (∞ : WithTop ℕ∞) (fun w => piProj (capOmegaSmooth D U w) P_diff) :=
        contDiff_const.add (contDiff_const.inner ℝ (capOmegaSmooth_contDiff D U))
      have hev : (fun w => piProj θ P_diff - piProj (capOmegaUS D U w) P_diff) =ᶠ[nhds v]
          (fun w => piProj θ P_diff - piProj (capOmegaSmooth D U w) P_diff) :=
        (capOmegaSmooth_eq_ev hD U hv).mono fun w hw => by dsimp only; rw [hw]
      rw [(hev.iteratedFDeriv ℝ (k' + 1)).eq_of_nhds]
      have hsub_eq : iteratedFDeriv ℝ (k' + 1) (fun w => piProj θ P_diff - piProj (capOmegaSmooth D U w) P_diff) v =
          -(iteratedFDeriv ℝ (k' + 1) (fun w => piProj (capOmegaSmooth D U w) P_diff) v) := by
        change iteratedFDeriv ℝ (k' + 1) ((fun _ : Space m => piProj θ P_diff) -
          fun w => piProj (capOmegaSmooth D U w) P_diff) v = _
        have h1 := iteratedFDeriv_sub_apply (i := k' + 1) (x := v) (f := fun _ : Space m => piProj θ P_diff)
          (g := fun w => piProj (capOmegaSmooth D U w) P_diff)
          (contDiffAt_const.of_le (WithTop.coe_le_coe.mpr (le_top : ((k' + 1 : ℕ) : ℕ∞) ≤ ⊤)))
          (hwP_cd.contDiffAt.of_le (WithTop.coe_le_coe.mpr (le_top : ((k' + 1 : ℕ) : ℕ∞) ≤ ⊤)))
        rw [h1, iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k'), Pi.zero_apply, zero_sub]
      rw [hsub_eq, norm_neg]
      have hev2 : (fun w => piProj (capOmegaSmooth D U w) P_diff) =ᶠ[nhds v]
          (fun w => piProj (capOmegaUS D U w) P_diff) :=
        (capOmegaSmooth_eq_ev hD U hv).symm.mono fun w hw => by dsimp only; rw [hw]
      rw [(hev2.iteratedFDeriv ℝ (k' + 1)).eq_of_nhds]
      have hdummy := (wP_and_phi_deriv_le C_Φ hCΦ1 hCΦ hZ1 hZD hD U θ hU P_diff hPd1
        (0 : SchwartzMap ℝ ℂ) M 1 le_rfl (fun _ _ _ => by simp)).2.1 (k' + 1) (Nat.succ_pos k') hk v hv
      refine hdummy.trans ?_
      rw [mul_pow]
      have hZD_le1 : Z / D ≤ 1 := (div_le_one hDpos).mpr hZD
      have hpow_le : (Z / D) ^ (k' + 1) ≤ Z / D :=
        pow_le_of_le_one (by positivity) hZD_le1 (Nat.succ_ne_zero k')
      have hBw_le : B_w ^ (k' + 1) ≤ B_w ^ M := pow_le_pow_right₀ hBw_ge1 hk
      calc B_w ^ (k' + 1) * (Z / D) ^ (k' + 1)
          ≤ B_w ^ M * (Z / D) := mul_le_mul hBw_le hpow_le (by positivity) (by positivity)
        _ ≤ C_Δ * (Z / D) := by
            dsimp only [C_Δ]
            have hm1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
            exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
  · -- Spatial coordinate `i : Fin (m + 1)`: constant in `w`, equals `(chartLS D θ P_diff).1 i`!
    intro i
    have heq : (fun w => paramCoordS (m + 1) (Fin.castSucc i) (ΔP w)) =
        fun _ => (chartLS D θ P_diff).1 i := by
      funext w; simp [paramCoordS, ΔP]
    rw [heq]
    cases k with
    | zero =>
      rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
      have h1 : |(chartLS D θ P_diff).1 i| ≤ ‖(chartLS D θ P_diff).1‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (chartLS D θ P_diff).1 i
      refine h1.trans ?_
      dsimp only [chartLS]
      have horth : ‖orthProj θ P_diff.1‖ ≤ 2 * ‖P_diff.1‖ := by
        unfold orthProj
        calc ‖P_diff.1 - inner ℝ P_diff.1 θ • θ‖
            ≤ ‖P_diff.1‖ + ‖inner ℝ P_diff.1 θ • θ‖ := norm_sub_le _ _
          _ ≤ ‖P_diff.1‖ + (‖P_diff.1‖ * ‖θ‖) * ‖θ‖ := by
              rw [norm_smul, Real.norm_eq_abs]; gcongr; exact abs_real_inner_le_norm _ _
          _ = 2 * ‖P_diff.1‖ := by rw [hθn]; ring
      have h2 : ‖(1 / D) • orthProj θ P_diff.1 + ((1 / D ^ (2 : ℕ)) * inner ℝ P_diff.1 θ) • θ‖ ≤
          3 * ((m + 1 : ℕ) : ℝ) * (Z / D) := by
        calc _ ≤ ‖(1 / D) • orthProj θ P_diff.1‖ + ‖((1 / D ^ (2 : ℕ)) * inner ℝ P_diff.1 θ) • θ‖ := norm_add_le _ _
          _ = (1 / D) * ‖orthProj θ P_diff.1‖ + (1 / D ^ (2 : ℕ)) * |inner ℝ P_diff.1 θ| * ‖θ‖ := by
              rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hDpos),
                Real.norm_eq_abs, abs_mul, abs_of_pos (one_div_pos.mpr (pow_pos hDpos 2))]
          _ ≤ (1 / D) * (2 * ‖P_diff.1‖) + (1 / D) * (‖P_diff.1‖ * 1) * 1 := by
              rw [hθn]
              have hD2 : 1 / D ^ (2 : ℕ) ≤ 1 / D := by
                rw [one_div, one_div]; exact inv_anti₀ hDpos (by nlinarith)
              refine add_le_add (mul_le_mul_of_nonneg_left horth (by positivity)) ?_
              rw [mul_one, mul_one]
              exact mul_le_mul hD2 (by simpa [hθn] using abs_real_inner_le_norm P_diff.1 θ) (abs_nonneg _) (by positivity)
          _ = 3 * ‖P_diff.1‖ / D := by ring
          _ ≤ 3 * (((m + 1 : ℕ) : ℝ) * Z) / D := by gcongr
          _ = 3 * ((m + 1 : ℕ) : ℝ) * (Z / D) := by ring
      refine h2.trans ?_
      dsimp only [C_Δ]
      have hm1 : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by positivity
      exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
    | succ k' =>
      rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k'), Pi.zero_apply, norm_zero]
      dsimp only [C_Δ]; positivity

/-! ### 4. Step 1 Derivative Bounds for `hC` and `hC_r` and Total Mass Sum Bound -/

set_option maxHeartbeats 600000 in
/-- For any `hC(v, t) = ∑_{P ∈ T_ν} a_P b_prev(P, ω(v)) φ_prev(t - w_P(v))`,
ALL derivatives `D^k_v ∂^j_t hC(v, t)` on `‖v‖ ≤ 5 / 2, |t - n| ≤ 2` are bounded by
`C * α_mass` (both `k ≥ 1` directly and `k = 0` via the 1D reproducing kernel + MVT averaging). -/
private lemma step1_hC_deriv_bound_hd {m : ℕ} (C_Φ C_b : ℕ → ℝ)
    (hCΦ1 : ∀ k, 1 ≤ C_Φ k)
    (hCΦ : ∀ k, ∀ x : Space m, ‖x‖ ≤ 1 / 4 → ‖iteratedFDeriv ℝ k (capPhiSmooth m) x‖ ≤ C_Φ k)
    (hCb1 : ∀ k, 1 ≤ C_b k)
    (φ_prev : SchwartzMap ℝ ℂ)
    (hrepro : ∀ j : ℕ, ∃ K : SchwartzMap ℝ ℂ, ∀ t : ℝ, iteratedDeriv j φ_prev t = ∫ s : ℝ, K (t - s) * φ_prev s) :
    ∃ C_h1 : ℝ, 1 ≤ C_h1 ∧
      ∀ (Z D : ℝ), 1 ≤ Z → Z ≤ D → 100 ≤ D →
        ∀ (U : Space (m + 1) ≃ₗᵢ[ℝ] Space (m + 1)) (θ : Space (m + 1)),
          U (EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ)) = θ →
          ∀ (ν : (Fin (m + 1) → ℤ) × ℤ) (T_ν : Finset (Param (m + 1)))
            (a : Param (m + 1) → ℂ) (b_prev : Param (m + 1) → Space (m + 1) → ℂ),
            (∀ P ∈ T_ν, cubeIdxS Z P = ν) →
            (∀ P ∈ T_ν, ‖a P‖ ≤ 1) →
            (∀ P ∈ T_ν, ContDiff ℝ (∞ : WithTop ℕ∞) (b_prev P)) →
            (∀ P ∈ T_ν, ∀ u, ‖b_prev P u‖ ≤ 1) →
            (∀ P ∈ T_ν, ∀ j ≤ m + 1, ∀ u, ‖iteratedFDeriv ℝ j (b_prev P) u‖ ≤ C_b j * Z ^ j) →
            let P_ν := cubeAnchorS Z ν
            let hC : Space m → ℝ → ℂ := fun v t =>
              ∑ P ∈ T_ν, a P * b_prev P (capOmegaUS D U v) *
                φ_prev (t - piProj (capOmegaUS D U v) (P - P_ν))
            ∀ (n : ℤ),
              let α : ℝ :=
                (∫ v in {w : Space m | ‖w‖ < 3}, ∫ t : ℝ, (1 + |(n : ℝ) - t|) ^ (-12 : ℝ) * ‖hC v t‖) +
                (Z / D) * ∑ P ∈ T_ν, (1 + |(n : ℝ) - piProj θ (P - P_ν)|) ^ (-12 : ℝ)
              ∀ j ≤ m + 1, ∀ k ≤ m + 1, ∀ (v : Space m) (t : ℝ), ‖v‖ ≤ 5 / 2 → |t - (n : ℝ)| ≤ 2 →
                ‖iteratedFDeriv ℝ k (fun w => iteratedDeriv j (hC w) t) v‖ ≤ C_h1 * α := by
  let M : ℕ := m + 1
  -- Uniform Schwartz decay constant `C_φ` for `φ_prev` up to order `2 * M`
  have hφ_dec : ∀ s : ℕ, ∃ C : ℝ, 1 ≤ C ∧ ∀ x : ℝ, (1 + |x|) ^ 12 * ‖iteratedDeriv s φ_prev x‖ ≤ C := by
    intro s
    obtain ⟨C, hC⟩ := φ_prev.decay' 12 s
    obtain ⟨C0, hC0⟩ := φ_prev.decay' 0 s
    refine ⟨max 1 (2 ^ 12 * (max 0 C0 + max 0 C)), le_max_left _ _, fun x => ?_⟩
    have h1 := hC0 x; rw [pow_zero, one_mul, norm_iteratedFDeriv_eq_norm_iteratedDeriv] at h1
    have h2 := hC x; rw [Real.norm_eq_abs, norm_iteratedFDeriv_eq_norm_iteratedDeriv] at h2
    have hpow : (1 + |x|) ^ 12 ≤ 2 ^ 12 * (1 + |x| ^ 12) := by
      rcases le_or_gt |x| 1 with hle | hgt
      · have ha : (1 + |x|) ^ 12 ≤ 2 ^ 12 := pow_le_pow_left₀ (by positivity) (by linarith) 12
        nlinarith [pow_nonneg (abs_nonneg x) 12]
      · have ha : (1 + |x|) ^ 12 ≤ (2 * |x|) ^ 12 := pow_le_pow_left₀ (by positivity) (by linarith) 12
        rw [mul_pow] at ha; nlinarith [pow_nonneg (abs_nonneg x) 12]
    calc (1 + |x|) ^ 12 * ‖iteratedDeriv s φ_prev x‖
        ≤ (2 ^ 12 * (1 + |x| ^ 12)) * ‖iteratedDeriv s φ_prev x‖ :=
          mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
      _ = 2 ^ 12 * (‖iteratedDeriv s φ_prev x‖ + |x| ^ 12 * ‖iteratedDeriv s φ_prev x‖) := by ring
      _ ≤ 2 ^ 12 * (max 0 C0 + max 0 C) :=
          mul_le_mul_of_nonneg_left (add_le_add (h1.trans (le_max_right _ _)) (h2.trans (le_max_right _ _))) (by positivity)
      _ ≤ max 1 (2 ^ 12 * (max 0 C0 + max 0 C)) := le_max_right _ _
  choose Cφ_s hCφ_s1 hCφ_s using hφ_dec
  let C_φ : ℝ := ∑ s ∈ Finset.range (2 * M + 1), Cφ_s s
  have hCφ1 : 1 ≤ C_φ :=
    (hCφ_s1 0).trans (Finset.single_le_sum (fun j _ => le_trans zero_le_one (hCφ_s1 j)) (Finset.mem_range.mpr (by omega)))
  have hCφ : ∀ s ≤ 2 * M, ∀ x : ℝ, (1 + |x|) ^ 12 * ‖iteratedDeriv s φ_prev x‖ ≤ C_φ := fun s hs x =>
    (hCφ_s s x).trans (Finset.single_le_sum (fun j _ => le_trans zero_le_one (hCφ_s1 j)) (Finset.mem_range.mpr (by omega)))
  -- Uniform Schwartz decay constant `C_K` for the reproducing kernels `K_j` (`j ≤ M`)
  choose K_j hK_j using hrepro
  have hK_dec : ∀ j : ℕ, ∃ C : ℝ, 1 ≤ C ∧ ∀ x : ℝ, (1 + |x|) ^ 12 * ‖K_j j x‖ ≤ C := by
    intro j
    obtain ⟨C, hC⟩ := (K_j j).decay' 12 0
    obtain ⟨C0, hC0⟩ := (K_j j).decay' 0 0
    refine ⟨max 1 (2 ^ 12 * (max 0 C0 + max 0 C)), le_max_left _ _, fun x => ?_⟩
    have h1 := hC0 x; rw [pow_zero, one_mul, norm_iteratedFDeriv_zero] at h1
    have h2 := hC x; rw [Real.norm_eq_abs, norm_iteratedFDeriv_zero] at h2
    have hpow : (1 + |x|) ^ 12 ≤ 2 ^ 12 * (1 + |x| ^ 12) := by
      rcases le_or_gt |x| 1 with hle | hgt
      · have ha : (1 + |x|) ^ 12 ≤ 2 ^ 12 := pow_le_pow_left₀ (by positivity) (by linarith) 12
        nlinarith [pow_nonneg (abs_nonneg x) 12]
      · have ha : (1 + |x|) ^ 12 ≤ (2 * |x|) ^ 12 := pow_le_pow_left₀ (by positivity) (by linarith) 12
        rw [mul_pow] at ha; nlinarith [pow_nonneg (abs_nonneg x) 12]
    calc (1 + |x|) ^ 12 * ‖K_j j x‖
        ≤ (2 ^ 12 * (1 + |x| ^ 12)) * ‖K_j j x‖ := mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
      _ = 2 ^ 12 * (‖K_j j x‖ + |x| ^ 12 * ‖K_j j x‖) := by ring
      _ ≤ 2 ^ 12 * (max 0 C0 + max 0 C) :=
          mul_le_mul_of_nonneg_left (add_le_add (h1.trans (le_max_right _ _)) (h2.trans (le_max_right _ _))) (by positivity)
      _ ≤ max 1 (2 ^ 12 * (max 0 C0 + max 0 C)) := le_max_right _ _
  choose CK_j hCK_j1 hCK_j using hK_dec
  let C_K : ℝ := ∑ j ∈ Finset.range (M + 1), CK_j j
  have hCK1 : 1 ≤ C_K :=
    (hCK_j1 0).trans (Finset.single_le_sum (fun j _ => le_trans zero_le_one (hCK_j1 j)) (Finset.mem_range.mpr (by omega)))
  -- Constants for `k ≥ 1` Leibniz bound
  let B_b : ℝ := ∑ j ∈ Finset.range (M + 1), C_b j
  let B_Φ : ℝ := ∑ j ∈ Finset.range (M + 1), C_Φ j
  let B_w : ℝ := ((m + 1 : ℕ) : ℝ) * B_Φ
  have hBb1 : 1 ≤ B_b :=
    (hCb1 0).trans (Finset.single_le_sum (fun j _ => le_trans zero_le_one (hCb1 j)) (Finset.mem_range.mpr (by omega)))
  have hBΦ1 : 1 ≤ B_Φ :=
    (hCΦ1 0).trans (Finset.single_le_sum (fun j _ => le_trans zero_le_one (hCΦ1 j)) (Finset.mem_range.mpr (by omega)))
  have hBw1 : 1 ≤ B_w := by
    have hm1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
    dsimp only [B_w]; nlinarith
  let C_pos : ℝ := (2 : ℝ) ^ M * (M.factorial : ℝ) ^ 2 * B_b * B_Φ ^ M *
    C_φ * (3 + 6 * ((m + 1 : ℕ) : ℝ)) ^ 12 * B_w ^ M
  have hCpos1 : 1 ≤ C_pos := by
    have hf1 : (1 : ℝ) ≤ (M.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos M
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ M := one_le_pow₀ (by norm_num)
    have h3 : (1 : ℝ) ≤ (3 + 6 * ((m + 1 : ℕ) : ℝ)) ^ 12 :=
      one_le_pow₀ (by linarith [show (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) from Nat.cast_nonneg _])
    have h4 : (1 : ℝ) ≤ B_Φ ^ M := one_le_pow₀ hBΦ1
    have h5 : (1 : ℝ) ≤ B_w ^ M := one_le_pow₀ hBw1
    have h1a : 1 ≤ (2 : ℝ) ^ M * (M.factorial : ℝ) ^ 2 := one_le_mul_of_one_le_of_one_le h2 (one_le_pow₀ hf1)
    have h1b : 1 ≤ (2 : ℝ) ^ M * (M.factorial : ℝ) ^ 2 * B_b := one_le_mul_of_one_le_of_one_le h1a hBb1
    have h1c : 1 ≤ (2 : ℝ) ^ M * (M.factorial : ℝ) ^ 2 * B_b * B_Φ ^ M := one_le_mul_of_one_le_of_one_le h1b h4
    have h1d : 1 ≤ (2 : ℝ) ^ M * (M.factorial : ℝ) ^ 2 * B_b * B_Φ ^ M * C_φ := one_le_mul_of_one_le_of_one_le h1c hCφ1
    have h1e : 1 ≤ (2 : ℝ) ^ M * (M.factorial : ℝ) ^ 2 * B_b * B_Φ ^ M * C_φ * (3 + 6 * ((m + 1 : ℕ) : ℝ)) ^ 12 :=
      one_le_mul_of_one_le_of_one_le h1d h3
    exact one_le_mul_of_one_le_of_one_le h1e h5
  -- Volume of `Metric.ball (0 : Space m) (1 / 2)` is positive and finite!
  have hvol_pos : 0 < volume.real (Metric.ball (0 : Space m) (1 / 2)) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 (by norm_num)).ne' measure_ball_lt_top.ne
  let C_h1 : ℝ := max C_pos ((volume.real (Metric.ball (0 : Space m) (1 / 2)))⁻¹ * C_K * 3 ^ 12 + C_pos)
  refine ⟨C_h1, hCpos1.trans (le_max_left _ _), ?_⟩
  intro Z D hZ1 hZD hD U θ hU ν T_ν a b_prev hT_ν ha hb_cd hb_norm hb_der P_ν hC n α j hj k hk v t hv htn
  have hZpos : 0 < Z := by linarith
  have hDpos : 0 < D := by linarith
  -- Step A: express `iteratedDeriv j (hC w) t` cleanly as a sum over `P ∈ T_ν`!
  have hiter_t : ∀ (w : Space m) (s : ℝ),
      iteratedDeriv j (hC w) s =
        ∑ P ∈ T_ν, a P * b_prev P (capOmegaUS D U w) *
          iteratedDeriv j φ_prev (s - piProj (capOmegaUS D U w) (P - P_ν)) := by
    intro w
    have hterm : ∀ P ∈ T_ν, ∀ (r : ℕ) (s : ℝ),
        iteratedDeriv r (fun x => a P * b_prev P (capOmegaUS D U w) *
          φ_prev (x - piProj (capOmegaUS D U w) (P - P_ν))) s =
        a P * b_prev P (capOmegaUS D U w) *
          iteratedDeriv r φ_prev (s - piProj (capOmegaUS D U w) (P - P_ν)) := by
      intro P _ r
      induction r with
      | zero => intro s; simp [iteratedDeriv_zero]
      | succ r ihr =>
        intro s
        rw [iteratedDeriv_succ, show iteratedDeriv r _ = _ from funext ihr, deriv_const_mul]
        · congr 1
          rw [← iteratedDeriv_comp_sub_c (fun y => φ_prev y) φ_prev.smooth' (piProj (capOmegaUS D U w) (P - P_ν)) (r + 1) s,
            iteratedDeriv_succ]
          congr 1; funext x
          exact (iteratedDeriv_comp_sub_c (fun y => φ_prev y) φ_prev.smooth' (piProj (capOmegaUS D U w) (P - P_ν)) r x).symm
        · exact ((contDiff_iteratedDeriv_schwartz φ_prev r).comp (contDiff_id.sub contDiff_const)).differentiable (by simp) s
    have hsum : ∀ (S : Finset (Param (m + 1))) (r : ℕ) (s : ℝ),
        (∀ P ∈ S, ContDiff ℝ (∞ : WithTop ℕ∞) (fun x => a P * b_prev P (capOmegaUS D U w) *
          φ_prev (x - piProj (capOmegaUS D U w) (P - P_ν)))) →
        iteratedDeriv r (fun x => ∑ P ∈ S, a P * b_prev P (capOmegaUS D U w) *
          φ_prev (x - piProj (capOmegaUS D U w) (P - P_ν))) s =
        ∑ P ∈ S, iteratedDeriv r (fun x => a P * b_prev P (capOmegaUS D U w) *
          φ_prev (x - piProj (capOmegaUS D U w) (P - P_ν))) s := by
      intro S r
      induction r with
      | zero => intro s _; simp [iteratedDeriv_zero]
      | succ r ihr =>
        intro s hcdS
        rw [iteratedDeriv_succ, show iteratedDeriv r _ = _ from funext fun x => ihr x hcdS]
        have hd : HasDerivAt (fun x => ∑ P ∈ S, iteratedDeriv r (fun y => a P * b_prev P (capOmegaUS D U w) *
            φ_prev (y - piProj (capOmegaUS D U w) (P - P_ν))) x)
            (∑ P ∈ S, deriv (iteratedDeriv r (fun y => a P * b_prev P (capOmegaUS D U w) *
              φ_prev (y - piProj (capOmegaUS D U w) (P - P_ν)))) s) s := by
          refine HasDerivAt.fun_sum fun P hP => ?_
          have hcd_r : ContDiff ℝ (∞ : WithTop ℕ∞) (iteratedDeriv r (fun y => a P * b_prev P (capOmegaUS D U w) *
              φ_prev (y - piProj (capOmegaUS D U w) (P - P_ν)))) := by
            have hall : ∀ q : ℕ, ContDiff ℝ (∞ : WithTop ℕ∞) (iteratedDeriv q (fun y => a P * b_prev P (capOmegaUS D U w) *
                φ_prev (y - piProj (capOmegaUS D U w) (P - P_ν)))) := fun q => by
              induction q with
              | zero => simpa [iteratedDeriv_zero] using hcdS P hP
              | succ q ihq => rw [iteratedDeriv_succ]; exact (contDiff_infty_iff_deriv.mp ihq).2
            exact hall r
          exact (hcd_r.differentiable (by simp) s).hasDerivAt
        rw [hd.deriv]
        refine Finset.sum_congr rfl fun P _ => (congrFun iteratedDeriv_succ s).symm
    intro s
    rw [hsum T_ν j s (fun P _ => (contDiff_const.mul ((contDiff_iteratedDeriv_schwartz φ_prev 0).comp (contDiff_id.sub contDiff_const))))]
    exact Finset.sum_congr rfl fun P hP => hterm P hP j s
  -- Step B: Prove the `1 ≤ r ≤ M` `v`-derivative bound on ALL of `‖u‖ ≤ 3`!
  have hpos_v : ∀ r, 1 ≤ r → r ≤ M → ∀ u : Space m, ‖u‖ ≤ 3 →
      ‖iteratedFDeriv ℝ r (fun w => iteratedDeriv j (hC w) t) u‖ ≤
        C_pos * ((Z / D) * ∑ P ∈ T_ν, (1 + |(n : ℝ) - piProj θ (P - P_ν)|) ^ (-12 : ℝ)) := by
    intro r hr1 hrM u hu
    have hfun : (fun w => iteratedDeriv j (hC w) t) =ᶠ[nhds u]
        fun w => ∑ P ∈ T_ν, a P * (b_prev P (capOmegaSmooth D U w) *
          iteratedDeriv j (fun y => φ_prev y) (t - piProj (capOmegaSmooth D U w) (P - P_ν))) :=
      (capOmegaSmooth_eq_ev hD U hu).mono fun w hw => by
        dsimp only; rw [hiter_t w t, hw]; refine Finset.sum_congr rfl fun P _ => by ring
    rw [(hfun.iteratedFDeriv ℝ r).eq_of_nhds]
    have hφj_cd : ContDiff ℝ (∞ : WithTop ℕ∞) (iteratedDeriv j (fun y => φ_prev y)) :=
      contDiff_iteratedDeriv_schwartz φ_prev j
    have hterm_cd : ∀ P ∈ T_ν, ContDiff ℝ (∞ : WithTop ℕ∞)
        (fun w => a P * (b_prev P (capOmegaSmooth D U w) *
          iteratedDeriv j (fun y => φ_prev y) (t - piProj (capOmegaSmooth D U w) (P - P_ν)))) := by
      intro P hP
      have h1 : ContDiff ℝ (∞ : WithTop ℕ∞) (fun w => b_prev P (capOmegaSmooth D U w)) :=
        (hb_cd P hP).comp (capOmegaSmooth_contDiff D U)
      have h2 : ContDiff ℝ (∞ : WithTop ℕ∞) (fun w => iteratedDeriv j (fun y => φ_prev y) (t - piProj (capOmegaSmooth D U w) (P - P_ν))) :=
        hφj_cd.comp (contDiff_const.sub (contDiff_const.add
          (contDiff_const.inner ℝ (capOmegaSmooth_contDiff D U))))
      exact contDiff_const.mul (h1.mul h2)
    have hsum_fd : ∀ S : Finset (Param (m + 1)),
        (∀ P ∈ S, ContDiff ℝ (∞ : WithTop ℕ∞)
          (fun w => a P * (b_prev P (capOmegaSmooth D U w) *
            iteratedDeriv j (fun y => φ_prev y) (t - piProj (capOmegaSmooth D U w) (P - P_ν))))) →
        iteratedFDeriv ℝ r (fun w => ∑ P ∈ S, a P * (b_prev P (capOmegaSmooth D U w) *
          iteratedDeriv j (fun y => φ_prev y) (t - piProj (capOmegaSmooth D U w) (P - P_ν)))) u =
        ∑ P ∈ S, iteratedFDeriv ℝ r (fun w => a P * (b_prev P (capOmegaSmooth D U w) *
          iteratedDeriv j (fun y => φ_prev y) (t - piProj (capOmegaSmooth D U w) (P - P_ν)))) u := by
      intro S
      induction S using Finset.induction_on with
      | empty =>
        intro _; simp only [Finset.sum_empty]
        rw [iteratedFDeriv_const_of_ne (by omega : r ≠ 0), Pi.zero_apply]
      | @insert P₀ S hP₀ ih =>
        intro hS
        have hadd : (fun w => ∑ P ∈ insert P₀ S, a P * (b_prev P (capOmegaSmooth D U w) *
            iteratedDeriv j (fun y => φ_prev y) (t - piProj (capOmegaSmooth D U w) (P - P_ν)))) =
            (fun w => a P₀ * (b_prev P₀ (capOmegaSmooth D U w) *
              iteratedDeriv j (fun y => φ_prev y) (t - piProj (capOmegaSmooth D U w) (P₀ - P_ν)))) +
            (fun w => ∑ P ∈ S, a P * (b_prev P (capOmegaSmooth D U w) *
              iteratedDeriv j (fun y => φ_prev y) (t - piProj (capOmegaSmooth D U w) (P - P_ν)))) :=
          funext fun w => Finset.sum_insert hP₀
        have hcd_rest : ContDiff ℝ (∞ : WithTop ℕ∞) (fun w => ∑ P ∈ S, a P * (b_prev P (capOmegaSmooth D U w) *
            iteratedDeriv j (fun y => φ_prev y) (t - piProj (capOmegaSmooth D U w) (P - P_ν)))) :=
          ContDiff.sum fun P hP => hS P (Finset.mem_insert_of_mem hP)
        rw [hadd, iteratedFDeriv_add_apply ((hS P₀ (Finset.mem_insert_self _ _)).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))
          (hcd_rest.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)), Finset.sum_insert hP₀,
          ih (fun P hP => hS P (Finset.mem_insert_of_mem hP))]
    rw [hsum_fd T_ν hterm_cd]
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun P hP => ?_
    have hPd1 : ‖(P - P_ν).1‖ ≤ ((m + 1 : ℕ) : ℝ) * Z := (cubeAnchorS_dist_le hZpos (hT_ν P hP)).1
    have h1 : ContDiff ℝ (∞ : WithTop ℕ∞) (fun w => b_prev P (capOmegaSmooth D U w)) :=
      (hb_cd P hP).comp (capOmegaSmooth_contDiff D U)
    have h2 : ContDiff ℝ (∞ : WithTop ℕ∞)
        (fun w => iteratedDeriv j (fun y => φ_prev y) (t - piProj (capOmegaSmooth D U w) (P - P_ν))) :=
      hφj_cd.comp (contDiff_const.sub (contDiff_const.add
        (contDiff_const.inner ℝ (capOmegaSmooth_contDiff D U))))
    rw [show (fun w => a P * (b_prev P (capOmegaSmooth D U w) *
        iteratedDeriv j (fun y => φ_prev y) (t - piProj (capOmegaSmooth D U w) (P - P_ν)))) =
        fun w => a P • (b_prev P (capOmegaSmooth D U w) *
          iteratedDeriv j (fun y => φ_prev y) (t - piProj (capOmegaSmooth D U w) (P - P_ν))) from rfl,
      iteratedFDeriv_const_smul_apply' ((h1.mul h2).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)), norm_smul]
    have ha1 : ‖a P‖ ≤ 1 := ha P hP
    have hleib := norm_iteratedFDeriv_mul_le h1 h2 u (WithTop.coe_le_coe.mpr (le_top : ((r : ℕ) : ℕ∞) ≤ ⊤))
    have hwφ := (wP_and_phi_deriv_le C_Φ hCΦ1 hCΦ hZ1 hZD hD U θ hU (P - P_ν) hPd1
      φ_prev M C_φ hCφ1 hCφ).2.2
    have hterm_le : ∀ l ∈ Finset.range (r + 1),
        (r.choose l : ℝ) * ‖iteratedFDeriv ℝ l (fun w => b_prev P (capOmegaSmooth D U w)) u‖ *
          ‖iteratedFDeriv ℝ (r - l) (fun w => iteratedDeriv j (fun y => φ_prev y) (t - piProj (capOmegaSmooth D U w) (P - P_ν))) u‖ ≤
        (r.choose l : ℝ) * ((M.factorial : ℝ) ^ 2 * B_b * B_Φ ^ M *
          C_φ * (3 + 6 * ((m + 1 : ℕ) : ℝ)) ^ 12 * B_w ^ M * (Z / D) *
          (1 + |(n : ℝ) - piProj θ (P - P_ν)|) ^ (-12 : ℝ)) := by
      intro l hl
      have hlr : l ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
      have hev_φ : (fun w => iteratedDeriv j (fun y => φ_prev y) (t - piProj (capOmegaSmooth D U w) (P - P_ν))) =ᶠ[nhds u]
          (fun w => iteratedDeriv j (fun y => φ_prev y) (t - piProj (capOmegaUS D U w) (P - P_ν))) :=
        (capOmegaSmooth_eq_ev hD U hu).symm.mono fun w hw => by dsimp only; rw [hw]
      rw [(hev_φ.iteratedFDeriv ℝ (r - l)).eq_of_nhds]
      have hφ_bd := hwφ j hj (r - l) (by omega) n t u hu htn
      have hfac_l : (l.factorial : ℝ) ≤ (M.factorial : ℝ) := by exact_mod_cast Nat.factorial_le (by omega)
      have hfac_rl : ((r - l).factorial : ℝ) ≤ (M.factorial : ℝ) := by exact_mod_cast Nat.factorial_le (by omega)
      have hBΦ_le : B_Φ ^ l ≤ B_Φ ^ M := pow_le_pow_right₀ hBΦ1 (by omega)
      have hBw_le : B_w ^ (r - l) ≤ B_w ^ M := pow_le_pow_right₀ hBw1 (by omega)
      have hMfac1 : (1 : ℝ) ≤ (M.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos M
      have hZD_le1 : Z / D ≤ 1 := (div_le_one hDpos).mpr hZD
      have hpeet_nn : 0 ≤ (1 + |(n : ℝ) - piProj θ (P - P_ν)|) ^ (-12 : ℝ) := by positivity
      by_cases hl0 : l = 0
      · subst hl0
        have hr_ne : r ≠ 0 := by omega
        simp only [Nat.sub_zero, hr_ne, ↓reduceIte] at hφ_bd
        have hb0 : ‖iteratedFDeriv ℝ 0 (fun w => b_prev P (capOmegaSmooth D U w)) u‖ ≤ 1 := by
          rw [norm_iteratedFDeriv_zero]; exact hb_norm P hP _
        have h1' : ‖iteratedFDeriv ℝ 0 (fun w => b_prev P (capOmegaSmooth D U w)) u‖ *
            ‖iteratedFDeriv ℝ r (fun w => iteratedDeriv j (fun y => φ_prev y) (t - piProj (capOmegaUS D U w) (P - P_ν))) u‖ ≤
            1 * ((M.factorial : ℝ) * C_φ * (3 + 6 * ((m + 1 : ℕ) : ℝ)) ^ 12 * B_w ^ M * (Z / D) *
              (1 + |(n : ℝ) - piProj θ (P - P_ν)|) ^ (-12 : ℝ)) := by
          refine mul_le_mul hb0 (hφ_bd.trans ?_) (norm_nonneg _) zero_le_one
          have hfr : (r.factorial : ℝ) ≤ (M.factorial : ℝ) := by exact_mod_cast Nat.factorial_le hrM
          have hBr : B_w ^ r ≤ B_w ^ M := pow_le_pow_right₀ hBw1 hrM
          have hnn1 : 0 ≤ C_φ * (3 + 6 * ((m + 1 : ℕ) : ℝ)) ^ 12 := by positivity
          have hnn2 : 0 ≤ (Z / D) * (1 + |(n : ℝ) - piProj θ (P - P_ν)|) ^ (-12 : ℝ) := by positivity
          have hBw_nn : 0 ≤ ((m + 1 : ℕ) : ℝ) * ∑ j ∈ Finset.range (M + 1), C_Φ j := by
            have : 0 ≤ B_w := by linarith
            exact this
          have hBr' : (((m + 1 : ℕ) : ℝ) * ∑ j ∈ Finset.range (M + 1), C_Φ j) ^ r ≤
              (((m + 1 : ℕ) : ℝ) * ∑ j ∈ Finset.range (M + 1), C_Φ j) ^ M := hBr
          calc (r.factorial : ℝ) * C_φ * (3 + 6 * ((m + 1 : ℕ) : ℝ)) ^ 12 *
                (((m + 1 : ℕ) : ℝ) * ∑ j ∈ Finset.range (M + 1), C_Φ j) ^ r * (Z / D) *
                (1 + |(n : ℝ) - piProj θ (P - P_ν)|) ^ (-12 : ℝ)
              = ((r.factorial : ℝ) * (((m + 1 : ℕ) : ℝ) * ∑ j ∈ Finset.range (M + 1), C_Φ j) ^ r) *
                  (C_φ * (3 + 6 * ((m + 1 : ℕ) : ℝ)) ^ 12) *
                  ((Z / D) * (1 + |(n : ℝ) - piProj θ (P - P_ν)|) ^ (-12 : ℝ)) := by ring
            _ ≤ ((M.factorial : ℝ) * (((m + 1 : ℕ) : ℝ) * ∑ j ∈ Finset.range (M + 1), C_Φ j) ^ M) *
                  (C_φ * (3 + 6 * ((m + 1 : ℕ) : ℝ)) ^ 12) *
                  ((Z / D) * (1 + |(n : ℝ) - piProj θ (P - P_ν)|) ^ (-12 : ℝ)) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                  (mul_le_mul hfr hBr' (pow_nonneg hBw_nn _) (Nat.cast_nonneg _)) hnn1) hnn2
            _ = (M.factorial : ℝ) * C_φ * (3 + 6 * ((m + 1 : ℕ) : ℝ)) ^ 12 * B_w ^ M * (Z / D) *
                  (1 + |(n : ℝ) - piProj θ (P - P_ν)|) ^ (-12 : ℝ) := by dsimp only [B_w, B_Φ]; ring
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left (h1'.trans ?_) (Nat.cast_nonneg _)
        have hge : 1 ≤ (M.factorial : ℝ) * B_b * B_Φ ^ M := by
          have : 1 ≤ B_Φ ^ M := one_le_pow₀ hBΦ1
          exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hMfac1 hBb1) this
        have hnn : 0 ≤ (M.factorial : ℝ) * C_φ * (3 + 6 * ((m + 1 : ℕ) : ℝ)) ^ 12 * B_w ^ M * (Z / D) *
            (1 + |(n : ℝ) - piProj θ (P - P_ν)|) ^ (-12 : ℝ) := by positivity
        calc 1 * ((M.factorial : ℝ) * C_φ * (3 + 6 * ((m + 1 : ℕ) : ℝ)) ^ 12 * B_w ^ M * (Z / D) *
              (1 + |(n : ℝ) - piProj θ (P - P_ν)|) ^ (-12 : ℝ))
            ≤ ((M.factorial : ℝ) * B_b * B_Φ ^ M) *
              ((M.factorial : ℝ) * C_φ * (3 + 6 * ((m + 1 : ℕ) : ℝ)) ^ 12 * B_w ^ M * (Z / D) *
                (1 + |(n : ℝ) - piProj θ (P - P_ν)|) ^ (-12 : ℝ)) := mul_le_mul_of_nonneg_right hge hnn
          _ = _ := by ring
      · have hl1 : 1 ≤ l := Nat.pos_of_ne_zero hl0
        have hb_bd := comp_capOmegaSmooth_deriv_le C_Φ C_b hCΦ1 hCΦ hCb1 hZ1 hZD hD U (hb_cd P hP) M
          (hb_der P hP) hl1 (by omega) hu
        have hite_le : (if r - l = 0 then (1 : ℝ) else Z / D) ≤ 1 := by split_ifs <;> [exact le_rfl; exact hZD_le1]
        have hφ_bd' : ‖iteratedFDeriv ℝ (r - l) (fun w => iteratedDeriv j (fun y => φ_prev y) (t - piProj (capOmegaUS D U w) (P - P_ν))) u‖ ≤
            (M.factorial : ℝ) * C_φ * (3 + 6 * ((m + 1 : ℕ) : ℝ)) ^ 12 * B_w ^ M *
              (1 + |(n : ℝ) - piProj θ (P - P_ν)|) ^ (-12 : ℝ) := by
          refine hφ_bd.trans ?_
          have hnn1 : 0 ≤ C_φ * (3 + 6 * ((m + 1 : ℕ) : ℝ)) ^ 12 := by positivity
          calc ((r - l).factorial : ℝ) * C_φ * (3 + 6 * ((m + 1 : ℕ) : ℝ)) ^ 12 * B_w ^ (r - l) *
                (if r - l = 0 then 1 else Z / D) * (1 + |(n : ℝ) - piProj θ (P - P_ν)|) ^ (-12 : ℝ)
              = (((r - l).factorial : ℝ) * B_w ^ (r - l)) * (C_φ * (3 + 6 * ((m + 1 : ℕ) : ℝ)) ^ 12) *
                  ((if r - l = 0 then 1 else Z / D) * (1 + |(n : ℝ) - piProj θ (P - P_ν)|) ^ (-12 : ℝ)) := by ring
            _ ≤ ((M.factorial : ℝ) * B_w ^ M) * (C_φ * (3 + 6 * ((m + 1 : ℕ) : ℝ)) ^ 12) *
                  (1 * (1 + |(n : ℝ) - piProj θ (P - P_ν)|) ^ (-12 : ℝ)) :=
                mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul hfac_rl hBw_le (by positivity) (by positivity)) hnn1)
                  (mul_le_mul_of_nonneg_right hite_le hpeet_nn) (by split_ifs <;> positivity) (by positivity)
            _ = _ := by ring
        have hb_bd' : ‖iteratedFDeriv ℝ l (fun w => b_prev P (capOmegaSmooth D U w)) u‖ ≤
            (M.factorial : ℝ) * B_b * B_Φ ^ M * (Z / D) := by
          refine hb_bd.trans ?_
          calc (l.factorial : ℝ) * B_b * B_Φ ^ l * (Z / D)
              = ((l.factorial : ℝ) * B_Φ ^ l) * (B_b * (Z / D)) := by ring
            _ ≤ ((M.factorial : ℝ) * B_Φ ^ M) * (B_b * (Z / D)) :=
                mul_le_mul_of_nonneg_right (mul_le_mul hfac_l hBΦ_le (by positivity) (by positivity)) (by positivity)
            _ = _ := by ring
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        calc _ ≤ ((M.factorial : ℝ) * B_b * B_Φ ^ M * (Z / D)) *
              ((M.factorial : ℝ) * C_φ * (3 + 6 * ((m + 1 : ℕ) : ℝ)) ^ 12 * B_w ^ M *
                (1 + |(n : ℝ) - piProj θ (P - P_ν)|) ^ (-12 : ℝ)) :=
              mul_le_mul hb_bd' hφ_bd' (norm_nonneg _) (by positivity)
          _ = _ := by ring
    have hsum_choose : ∑ l ∈ Finset.range (r + 1), (r.choose l : ℝ) ≤ (2 : ℝ) ^ M := by
      have h1 : (∑ l ∈ Finset.range (r + 1), r.choose l : ℕ) = 2 ^ r := Nat.sum_range_choose r
      have h2 : ∑ l ∈ Finset.range (r + 1), (r.choose l : ℝ) = (2 : ℝ) ^ r := by exact_mod_cast h1
      rw [h2]; exact pow_le_pow_right₀ (by norm_num) hrM
    have hle_prod : ‖a P‖ * ‖iteratedFDeriv ℝ r (fun w => b_prev P (capOmegaSmooth D U w) *
        iteratedDeriv j (fun y => φ_prev y) (t - piProj (capOmegaSmooth D U w) (P - P_ν))) u‖ ≤
        C_pos * (Z / D) * (1 + |(n : ℝ) - piProj θ (P - P_ν)|) ^ (-12 : ℝ) := by
      refine (mul_le_mul_of_nonneg_right ha1 (norm_nonneg _)).trans ?_
      rw [one_mul]
      refine hleib.trans ((Finset.sum_le_sum hterm_le).trans ?_)
      rw [← Finset.sum_mul]
      have hnn : 0 ≤ (M.factorial : ℝ) ^ 2 * B_b * B_Φ ^ M * C_φ * (3 + 6 * ((m + 1 : ℕ) : ℝ)) ^ 12 *
          B_w ^ M * (Z / D) * (1 + |(n : ℝ) - piProj θ (P - P_ν)|) ^ (-12 : ℝ) := by positivity
      calc _ ≤ (2 : ℝ) ^ M * ((M.factorial : ℝ) ^ 2 * B_b * B_Φ ^ M * C_φ * (3 + 6 * ((m + 1 : ℕ) : ℝ)) ^ 12 *
              B_w ^ M * (Z / D) * (1 + |(n : ℝ) - piProj θ (P - P_ν)|) ^ (-12 : ℝ)) :=
            mul_le_mul_of_nonneg_right hsum_choose hnn
        _ = C_pos * (Z / D) * (1 + |(n : ℝ) - piProj θ (P - P_ν)|) ^ (-12 : ℝ) := by dsimp only [C_pos]; ring
    simpa [mul_assoc] using hle_prod
  -- Step C: Split `k ≥ 1` (already proved!) vs `k = 0` (reproducing kernel + MVT averaging on `ball v (1/2)`)!
  have hα_int_nn : 0 ≤ ∫ w in {w : Space m | ‖w‖ < 3}, ∫ s : ℝ, (1 + |(n : ℝ) - s|) ^ (-12 : ℝ) * ‖hC w s‖ :=
    setIntegral_nonneg (isOpen_lt continuous_norm continuous_const).measurableSet fun _ _ =>
      integral_nonneg fun _ => by positivity
  have hα_sum_nn : 0 ≤ (Z / D) * ∑ P ∈ T_ν, (1 + |(n : ℝ) - piProj θ (P - P_ν)|) ^ (-12 : ℝ) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity)
  have hα_nn : 0 ≤ α := add_nonneg hα_int_nn hα_sum_nn
  cases k with
  | succ k' =>
    have h1 := hpos_v (k' + 1) (Nat.succ_pos k') hk v (by linarith)
    calc _ ≤ C_pos * ((Z / D) * ∑ P ∈ T_ν, (1 + |(n : ℝ) - piProj θ (P - P_ν)|) ^ (-12 : ℝ)) := h1
      _ ≤ C_pos * α := mul_le_mul_of_nonneg_left (by dsimp only [α]; linarith) (by linarith)
      _ ≤ C_h1 * α := mul_le_mul_of_nonneg_right (le_max_left _ _) hα_nn
  | zero =>
    rw [norm_iteratedFDeriv_zero]
    let g : Space m → ℂ := fun w => iteratedDeriv j (hC w) t
    -- Reproducing bound for every `w` with `‖w‖ < 3`: `‖g w‖ ≤ C_K * 3^12 * ∫ s, (1 + |n - s|)^{-12} * ‖hC w s‖`
    have hg_repro : ∀ w : Space m, ‖g w‖ ≤ C_K * 3 ^ 12 * ∫ s : ℝ, (1 + |(n : ℝ) - s|) ^ (-12 : ℝ) * ‖hC w s‖ := by
      intro w
      have hreq : g w = ∫ s : ℝ, K_j j (t - s) * hC w s := by
        dsimp only [g, hC]
        rw [hiter_t w t]
        have hlin : ∀ P ∈ T_ν, a P * b_prev P (capOmegaUS D U w) *
            iteratedDeriv j φ_prev (t - piProj (capOmegaUS D U w) (P - P_ν)) =
            ∫ s : ℝ, K_j j (t - s) * (a P * b_prev P (capOmegaUS D U w) *
              φ_prev (s - piProj (capOmegaUS D U w) (P - P_ν))) := by
          intro P _
          rw [hK_j j]
          have hsh := integral_sub_right_eq_self (μ := (volume : Measure ℝ))
            (fun s => K_j j (t - piProj (capOmegaUS D U w) (P - P_ν) - s) * φ_prev s)
            (piProj (capOmegaUS D U w) (P - P_ν))
          rw [← hsh, ← integral_const_mul]
          refine integral_congr_ae (Eventually.of_forall fun s => ?_)
          dsimp only
          have hsub : t - piProj (capOmegaUS D U w) (P - P_ν) - (s - piProj (capOmegaUS D U w) (P - P_ν)) = t - s := by ring
          rw [hsub]; ring
        rw [Finset.sum_congr rfl hlin]
        rw [← integral_finsetSum]
        · refine integral_congr_ae (Eventually.of_forall fun s => ?_); dsimp only; rw [Finset.mul_sum]
        · intro P _
          refine (((K_j j).integrable.norm.comp_sub_left t).const_mul (‖a P * b_prev P (capOmegaUS D U w)‖ *
              C_φ)).mono' ?_ (Eventually.of_forall fun s => ?_)
          · exact (((K_j j).continuous.comp (continuous_const.sub continuous_id)).mul
              (continuous_const.mul (φ_prev.continuous.comp (continuous_id.sub continuous_const)))).aestronglyMeasurable
          · have hφ0 : ‖φ_prev (s - piProj (capOmegaUS D U w) (P - P_ν))‖ ≤ C_φ := by
              have := hCφ 0 (by omega) (s - piProj (capOmegaUS D U w) (P - P_ν))
              rw [iteratedDeriv_zero] at this
              have h1 : (1 : ℝ) ≤ (1 + |s - piProj (capOmegaUS D U w) (P - P_ν)|) ^ 12 :=
                one_le_pow₀ (by linarith [abs_nonneg (s - piProj (capOmegaUS D U w) (P - P_ν))])
              nlinarith [norm_nonneg (φ_prev (s - piProj (capOmegaUS D U w) (P - P_ν)))]
            rw [norm_mul, norm_mul, mul_comm (‖K_j j (t - s)‖)]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hφ0 (norm_nonneg _)) (norm_nonneg _)
      rw [hreq]
      have hint_rhs : Integrable (fun s : ℝ => (1 + |(n : ℝ) - s|) ^ (-12 : ℝ) * ‖hC w s‖) volume := by
        have hbd_h : ∀ s : ℝ, ‖hC w s‖ ≤ (T_ν.card : ℝ) * C_φ := by
          intro s; dsimp only [hC]
          refine (norm_sum_le _ _).trans ?_
          calc ∑ P ∈ T_ν, ‖a P * b_prev P (capOmegaUS D U w) * φ_prev (s - piProj (capOmegaUS D U w) (P - P_ν))‖
              ≤ ∑ _P ∈ T_ν, C_φ := Finset.sum_le_sum fun P hP => by
                rw [norm_mul, norm_mul]
                have hφ0 : ‖φ_prev (s - piProj (capOmegaUS D U w) (P - P_ν))‖ ≤ C_φ := by
                  have := hCφ 0 (by omega) (s - piProj (capOmegaUS D U w) (P - P_ν))
                  rw [iteratedDeriv_zero] at this
                  have h1 : (1 : ℝ) ≤ (1 + |s - piProj (capOmegaUS D U w) (P - P_ν)|) ^ 12 :=
                    one_le_pow₀ (by linarith [abs_nonneg (s - piProj (capOmegaUS D U w) (P - P_ν))])
                  nlinarith [norm_nonneg (φ_prev (s - piProj (capOmegaUS D U w) (P - P_ν)))]
                have ha1 := ha P hP; have hb1 := hb_norm P hP (capOmegaUS D U w)
                have hab1 : ‖a P‖ * ‖b_prev P (capOmegaUS D U w)‖ ≤ 1 :=
                  mul_le_one₀ ha1 (norm_nonneg _) hb1
                nlinarith [norm_nonneg (φ_prev (s - piProj (capOmegaUS D U w) (P - P_ν)))]
            _ = (T_ν.card : ℝ) * C_φ := by simp
        have hpeet_int : Integrable (fun s : ℝ => (1 + |(n : ℝ) - s|) ^ (-12 : ℝ)) volume := by
          have h1 : Integrable (fun x : ℝ => (1 + |x|) ^ (-12 : ℝ)) volume := by
            have h2 : Integrable (fun x : ℝ => (1 + x ^ 2)⁻¹) volume := integrable_inv_one_add_sq
            refine h2.mono'
              ((continuous_const.add continuous_abs).rpow_const (fun x => Or.inl (by change 1 + |x| ≠ 0; linarith [abs_nonneg x]))).aestronglyMeasurable
              (Eventually.of_forall fun x => ?_)
            have hpos1 : (0 : ℝ) < 1 + |x| := by linarith [abs_nonneg x]
            rw [Real.norm_of_nonneg (Real.rpow_nonneg hpos1.le _),
              show (-12 : ℝ) = -((12 : ℕ) : ℝ) by norm_num, Real.rpow_neg hpos1.le, Real.rpow_natCast]
            refine inv_anti₀ (by positivity) ?_
            have h12 : (1 + |x|) ^ 2 ≤ (1 + |x|) ^ 12 := pow_le_pow_right₀ (by linarith [abs_nonneg x]) (by norm_num)
            have hsq : 1 + x ^ 2 ≤ (1 + |x|) ^ 2 := by rw [← sq_abs x]; nlinarith [abs_nonneg x]
            exact hsq.trans h12
          exact h1.comp_sub_left (n : ℝ)
        refine (hpeet_int.const_mul ((T_ν.card : ℝ) * C_φ)).mono' ?_ (Eventually.of_forall fun s => ?_)
        · have hh_cont : Continuous (fun s => hC w s) :=
            continuous_finsetSum T_ν fun P _ =>
              continuous_const.mul (φ_prev.continuous.comp (continuous_id.sub continuous_const))
          exact (((continuous_const.add (continuous_const.sub continuous_id).abs).rpow_const
            (fun x => Or.inl (by change 1 + |(n : ℝ) - x| ≠ 0; linarith [abs_nonneg ((n : ℝ) - x)]))).mul hh_cont.norm).aestronglyMeasurable
        · rw [Real.norm_of_nonneg (by positivity), mul_comm ((T_ν.card : ℝ) * C_φ)]
          exact mul_le_mul_of_nonneg_left (hbd_h s) (by positivity)
      rw [← integral_const_mul]
      refine MeasureTheory.norm_integral_le_of_norm_le (hint_rhs.const_mul (C_K * 3 ^ 12)) (Eventually.of_forall fun s => ?_)
      rw [norm_mul]
      have hK_bd : ‖K_j j (t - s)‖ ≤ C_K * 3 ^ 12 * (1 + |(n : ℝ) - s|) ^ (-12 : ℝ) := by
        have hjM : j < M + 1 := by dsimp only [M]; omega
        have h1 := (hCK_j j (t - s)).trans (Finset.single_le_sum (fun q _ => le_trans zero_le_one (hCK_j1 q))
          (Finset.mem_range.mpr hjM))
        have hpos : (0 : ℝ) < (1 + |t - s|) ^ 12 := by positivity
        have h2 : ‖K_j j (t - s)‖ ≤ C_K * (1 + |t - s|) ^ (-12 : ℝ) := by
          rw [show (-12 : ℝ) = -((12 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by positivity), Real.rpow_natCast,
            ← div_eq_mul_inv, le_div_iff₀ hpos, mul_comm]; exact h1
        have htri : 1 + |(n : ℝ) - s| ≤ 3 * (1 + |t - s|) := by
          have : |(n : ℝ) - s| ≤ |t - (n : ℝ)| + |t - s| := by
            have heq : (n : ℝ) - s = -(t - (n : ℝ)) + (t - s) := by ring
            rw [heq]; exact (abs_add_le _ _).trans (by rw [abs_neg])
          linarith [abs_nonneg (t - s)]
        have hpow := Real.rpow_le_rpow_of_nonpos (by positivity) htri (show (-12 : ℝ) ≤ 0 by norm_num)
        rw [Real.mul_rpow (by positivity) (by positivity), Real.rpow_neg (by positivity),
          show (12 : ℝ) = ((12 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hpow
        have h3 : (1 + |t - s|) ^ (-12 : ℝ) ≤ 3 ^ 12 * (1 + |(n : ℝ) - s|) ^ (-12 : ℝ) := by
          have hmul := mul_le_mul_of_nonneg_left hpow (show (0 : ℝ) ≤ (3 : ℝ) ^ 12 by positivity)
          rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul] at hmul; exact hmul
        calc ‖K_j j (t - s)‖ ≤ C_K * (1 + |t - s|) ^ (-12 : ℝ) := h2
          _ ≤ C_K * (3 ^ 12 * (1 + |(n : ℝ) - s|) ^ (-12 : ℝ)) := mul_le_mul_of_nonneg_left h3 (by linarith)
          _ = _ := by ring
      calc ‖K_j j (t - s)‖ * ‖hC w s‖
          ≤ (C_K * 3 ^ 12 * (1 + |(n : ℝ) - s|) ^ (-12 : ℝ)) * ‖hC w s‖ :=
            mul_le_mul_of_nonneg_right hK_bd (norm_nonneg _)
        _ = C_K * 3 ^ 12 * ((1 + |(n : ℝ) - s|) ^ (-12 : ℝ) * ‖hC w s‖) := by ring
    -- MVT on `Metric.ball v (1 / 2) ⊆ {w | ‖w‖ < 3}`!
    have hball_sub : Metric.ball v (1 / 2) ⊆ {w : Space m | ‖w‖ < 3} := by
      intro w hw
      rw [Metric.mem_ball, dist_eq_norm] at hw
      have htri : ‖w‖ ≤ ‖v‖ + ‖w - v‖ := by simpa using norm_add_le v (w - v)
      show ‖w‖ < 3; linarith
    have hmvt : ∀ w ∈ Metric.ball v (1 / 2),
        ‖g v‖ ≤ ‖g w‖ + C_pos * ((Z / D) * ∑ P ∈ T_ν, (1 + |(n : ℝ) - piProj θ (P - P_ν)|) ^ (-12 : ℝ)) := by
      intro w hw
      have hdiff_on : ∀ x ∈ Metric.closedBall (0 : Space m) 3, DifferentiableAt ℝ g x := by
        intro x hx
        rw [Metric.mem_closedBall, dist_zero_right] at hx
        have hcd : ContDiffAt ℝ (∞ : WithTop ℕ∞) g x := by
          have hfun : g =ᶠ[nhds x] fun w => ∑ P ∈ T_ν, a P * (b_prev P (capOmegaSmooth D U w) *
              iteratedDeriv j (fun y => φ_prev y) (t - piProj (capOmegaSmooth D U w) (P - P_ν))) :=
            (capOmegaSmooth_eq_ev hD U hx).mono fun w hw => by
              dsimp only [g]; rw [hiter_t w t, hw]; refine Finset.sum_congr rfl fun P _ => by ring
          have hcd_s : ContDiff ℝ (∞ : WithTop ℕ∞) (fun w => ∑ P ∈ T_ν, a P * (b_prev P (capOmegaSmooth D U w) *
              iteratedDeriv j (fun y => φ_prev y) (t - piProj (capOmegaSmooth D U w) (P - P_ν)))) := by
            refine ContDiff.sum fun P hP => ?_
            have hφj_cd := contDiff_iteratedDeriv_schwartz φ_prev j
            exact contDiff_const.mul (((hb_cd P hP).comp (capOmegaSmooth_contDiff D U)).mul
              (hφj_cd.comp (contDiff_const.sub (contDiff_const.add
                (contDiff_const.inner ℝ (capOmegaSmooth_contDiff D U))))))
          exact hcd_s.contDiffAt.congr_of_eventuallyEq hfun
        exact hcd.differentiableAt (by simp)
      have hfd_le : ∀ x ∈ Metric.closedBall (0 : Space m) 3,
          ‖fderiv ℝ g x‖ ≤ C_pos * ((Z / D) * ∑ P ∈ T_ν, (1 + |(n : ℝ) - piProj θ (P - P_ν)|) ^ (-12 : ℝ)) := by
        intro x hx
        rw [Metric.mem_closedBall, dist_zero_right] at hx
        rw [← norm_iteratedFDeriv_one]
        exact hpos_v 1 le_rfl (by omega) x hx
      have hbd := Convex.norm_image_sub_le_of_norm_fderiv_le
        (fun x hx => hdiff_on x hx) hfd_le (convex_closedBall (0 : Space m) 3)
        (by rw [Metric.mem_closedBall, dist_zero_right]; exact (hball_sub hw).le)
        (by rw [Metric.mem_closedBall, dist_zero_right]; linarith)
      have hdist_le : ‖v - w‖ ≤ 1 := by
        rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev] at hw; linarith
      have htri : ‖g v‖ - ‖g w‖ ≤ ‖g v - g w‖ := norm_sub_norm_le _ _
      have hnn : 0 ≤ C_pos * ((Z / D) * ∑ P ∈ T_ν, (1 + |(n : ℝ) - piProj θ (P - P_ν)|) ^ (-12 : ℝ)) := by
        exact mul_nonneg (by linarith) hα_sum_nn
      nlinarith
    -- Integrate `hmvt` over `w ∈ Metric.ball v (1 / 2)`!
    let I_w : Space m → ℝ := fun w => ∫ s : ℝ, (1 + |(n : ℝ) - s|) ^ (-12 : ℝ) * ‖hC w s‖
    have hIw_int : IntegrableOn I_w {w : Space m | ‖w‖ < 3} volume := by
      have hcap_cont : Continuous (capOmegaUS D U) := by
        obtain ⟨L, hL, _⟩ := consSpaceS_clm m
        have heq : capOmegaUS D U = fun w => U (L (Real.sqrt (1 - ‖w‖ ^ 2 / D ^ 2), (1 / D) • w)) :=
          funext fun w => by simp [capOmegaUS, hL]
        rw [heq]
        exact U.continuous.comp (L.continuous.comp ((Real.continuous_sqrt.comp
          (continuous_const.sub ((continuous_norm.pow 2).div_const _))).prodMk
          (continuous_const_smul (1 / D))))
      have hh_cont : Continuous (fun p : Space m × ℝ => ‖hC p.1 p.2‖) := by
        refine Continuous.norm (continuous_finsetSum T_ν fun P hP => ?_)
        exact (continuous_const.mul ((hb_cd P hP).continuous.comp (hcap_cont.comp continuous_fst))).mul
          (φ_prev.continuous.comp (continuous_snd.sub (continuous_const.add
            (continuous_const.inner (hcap_cont.comp continuous_fst)))))
      have hprod_cont : Continuous (fun p : Space m × ℝ => (1 + |(n : ℝ) - p.2|) ^ (-12 : ℝ) * ‖hC p.1 p.2‖) :=
        ((continuous_const.add (continuous_const.sub continuous_snd).abs).rpow_const
          (fun p => Or.inl (by change 1 + |(n : ℝ) - p.2| ≠ 0; linarith [abs_nonneg ((n : ℝ) - p.2)]))).mul hh_cont
      have hIw_meas : Measurable I_w := hprod_cont.stronglyMeasurable.integral_prod_right'.measurable
      have hpeet_int : Integrable (fun s : ℝ => (1 + |(n : ℝ) - s|) ^ (-12 : ℝ)) volume := by
        have h1 : Integrable (fun x : ℝ => (1 + |x|) ^ (-12 : ℝ)) volume := by
          have h2 : Integrable (fun x : ℝ => (1 + x ^ 2)⁻¹) volume := integrable_inv_one_add_sq
          refine h2.mono'
            ((continuous_const.add continuous_abs).rpow_const (fun x => Or.inl (by change 1 + |x| ≠ 0; linarith [abs_nonneg x]))).aestronglyMeasurable
            (Eventually.of_forall fun x => ?_)
          have hpos1 : (0 : ℝ) < 1 + |x| := by linarith [abs_nonneg x]
          rw [Real.norm_of_nonneg (Real.rpow_nonneg hpos1.le _),
            show (-12 : ℝ) = -((12 : ℕ) : ℝ) by norm_num, Real.rpow_neg hpos1.le, Real.rpow_natCast]
          refine inv_anti₀ (by positivity) ?_
          have h12 : (1 + |x|) ^ 2 ≤ (1 + |x|) ^ 12 := pow_le_pow_right₀ (by linarith [abs_nonneg x]) (by norm_num)
          have hsq : 1 + x ^ 2 ≤ (1 + |x|) ^ 2 := by rw [← sq_abs x]; nlinarith [abs_nonneg x]
          exact hsq.trans h12
        exact h1.comp_sub_left (n : ℝ)
      let M_bd : ℝ := (T_ν.card : ℝ) * C_φ * ∫ s : ℝ, (1 + |(n : ℝ) - s|) ^ (-12 : ℝ)
      have hfin : volume {w : Space m | ‖w‖ < 3} < ⊤ := by
        have hsub : {w : Space m | ‖w‖ < 3} ⊆ Metric.ball (0 : Space m) 3 := fun w hw => by
          rw [Metric.mem_ball, dist_zero_right]; exact hw
        exact lt_of_le_of_lt (measure_mono hsub) measure_ball_lt_top
      refine (integrableOn_const (C := M_bd) hfin.ne).mono' hIw_meas.aestronglyMeasurable
        (Eventually.of_forall fun w => ?_)
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => by positivity)]
      dsimp only [I_w, M_bd]
      rw [← integral_const_mul]
      refine integral_mono_of_nonneg (Eventually.of_forall fun _ => by positivity)
        (hpeet_int.const_mul _) (Eventually.of_forall fun s => ?_)
      dsimp only
      rw [mul_comm ((T_ν.card : ℝ) * C_φ)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      dsimp only [hC]
      refine (norm_sum_le _ _).trans ?_
      calc ∑ P ∈ T_ν, ‖a P * b_prev P (capOmegaUS D U w) * φ_prev (s - piProj (capOmegaUS D U w) (P - P_ν))‖
          ≤ ∑ _P ∈ T_ν, C_φ := Finset.sum_le_sum fun P hP => by
            rw [norm_mul, norm_mul]
            have hφ0 : ‖φ_prev (s - piProj (capOmegaUS D U w) (P - P_ν))‖ ≤ C_φ := by
              have := hCφ 0 (by omega) (s - piProj (capOmegaUS D U w) (P - P_ν))
              rw [iteratedDeriv_zero] at this
              have h1 : (1 : ℝ) ≤ (1 + |s - piProj (capOmegaUS D U w) (P - P_ν)|) ^ 12 :=
                one_le_pow₀ (by linarith [abs_nonneg (s - piProj (capOmegaUS D U w) (P - P_ν))])
              nlinarith [norm_nonneg (φ_prev (s - piProj (capOmegaUS D U w) (P - P_ν)))]
            have ha1 := ha P hP; have hb1 := hb_norm P hP (capOmegaUS D U w)
            have hab1 : ‖a P‖ * ‖b_prev P (capOmegaUS D U w)‖ ≤ 1 := mul_le_one₀ ha1 (norm_nonneg _) hb1
            nlinarith [norm_nonneg (φ_prev (s - piProj (capOmegaUS D U w) (P - P_ν)))]
        _ = (T_ν.card : ℝ) * C_φ := by simp
    have hvol_eq : volume.real (Metric.ball v (1 / 2)) = volume.real (Metric.ball (0 : Space m) (1 / 2)) := by
      simp [Measure.real, Measure.addHaar_ball_center]
    have havg : volume.real (Metric.ball v (1 / 2)) * ‖g v‖ ≤
        C_K * 3 ^ 12 * (∫ w in Metric.ball v (1 / 2), I_w w) +
        volume.real (Metric.ball v (1 / 2)) *
          (C_pos * ((Z / D) * ∑ P ∈ T_ν, (1 + |(n : ℝ) - piProj θ (P - P_ν)|) ^ (-12 : ℝ))) := by
      have h1 : ∫ _w in Metric.ball v (1 / 2), ‖g v‖ ≤
          ∫ w in Metric.ball v (1 / 2),
            (C_K * 3 ^ 12 * I_w w + C_pos * ((Z / D) * ∑ P ∈ T_ν, (1 + |(n : ℝ) - piProj θ (P - P_ν)|) ^ (-12 : ℝ))) := by
        refine setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne)
          (((hIw_int.mono_set hball_sub).const_mul _).add (integrableOn_const measure_ball_lt_top.ne))
          measurableSet_ball fun w hw => ?_
        linarith [hmvt w hw, hg_repro w]
      rw [setIntegral_const, smul_eq_mul, integral_add ((hIw_int.mono_set hball_sub).const_mul _)
        (integrableOn_const measure_ball_lt_top.ne), integral_const_mul, setIntegral_const, smul_eq_mul] at h1
      exact h1
    have hIw_mono : ∫ w in Metric.ball v (1 / 2), I_w w ≤ ∫ w in {w : Space m | ‖w‖ < 3}, I_w w :=
      setIntegral_mono_set hIw_int (Eventually.of_forall fun w => integral_nonneg fun _ => by positivity)
        (Eventually.of_forall hball_sub)
    rw [hvol_eq] at havg
    have hgv_le : ‖g v‖ ≤
        (volume.real (Metric.ball (0 : Space m) (1 / 2)))⁻¹ * C_K * 3 ^ 12 * (∫ w in {w : Space m | ‖w‖ < 3}, I_w w) +
        C_pos * ((Z / D) * ∑ P ∈ T_ν, (1 + |(n : ℝ) - piProj θ (P - P_ν)|) ^ (-12 : ℝ)) := by
      have havg2 : volume.real (Metric.ball (0 : Space m) (1 / 2)) * ‖g v‖ ≤
          C_K * 3 ^ 12 * (∫ w in {w : Space m | ‖w‖ < 3}, I_w w) +
          volume.real (Metric.ball (0 : Space m) (1 / 2)) *
            (C_pos * ((Z / D) * ∑ P ∈ T_ν, (1 + |(n : ℝ) - piProj θ (P - P_ν)|) ^ (-12 : ℝ))) :=
        havg.trans (add_le_add_left (mul_le_mul_of_nonneg_left hIw_mono (by positivity)) _)
      have h2 := mul_le_mul_of_nonneg_left havg2 (inv_nonneg.mpr hvol_pos.le)
      have hinv_v : (volume.real (Metric.ball (0 : Space m) (1 / 2)))⁻¹ *
          volume.real (Metric.ball (0 : Space m) (1 / 2)) = 1 := inv_mul_cancel₀ hvol_pos.ne'
      calc ‖g v‖ = ((volume.real (Metric.ball (0 : Space m) (1 / 2)))⁻¹ *
              volume.real (Metric.ball (0 : Space m) (1 / 2))) * ‖g v‖ := by rw [hinv_v, one_mul]
        _ = (volume.real (Metric.ball (0 : Space m) (1 / 2)))⁻¹ *
              (volume.real (Metric.ball (0 : Space m) (1 / 2)) * ‖g v‖) := by ring
        _ ≤ (volume.real (Metric.ball (0 : Space m) (1 / 2)))⁻¹ *
              (C_K * 3 ^ 12 * (∫ w in {w : Space m | ‖w‖ < 3}, I_w w) +
                volume.real (Metric.ball (0 : Space m) (1 / 2)) *
                  (C_pos * ((Z / D) * ∑ P ∈ T_ν, (1 + |(n : ℝ) - piProj θ (P - P_ν)|) ^ (-12 : ℝ)))) := h2
        _ = (volume.real (Metric.ball (0 : Space m) (1 / 2)))⁻¹ * C_K * 3 ^ 12 *
              (∫ w in {w : Space m | ‖w‖ < 3}, I_w w) +
              ((volume.real (Metric.ball (0 : Space m) (1 / 2)))⁻¹ *
                volume.real (Metric.ball (0 : Space m) (1 / 2))) *
                (C_pos * ((Z / D) * ∑ P ∈ T_ν, (1 + |(n : ℝ) - piProj θ (P - P_ν)|) ^ (-12 : ℝ))) := by ring
        _ = _ := by rw [hinv_v, one_mul]
    calc ‖g v‖ ≤ ((volume.real (Metric.ball (0 : Space m) (1 / 2)))⁻¹ * C_K * 3 ^ 12 + C_pos) * α := by
          dsimp only [α]
          have h1 : (volume.real (Metric.ball (0 : Space m) (1 / 2)))⁻¹ * C_K * 3 ^ 12 ≥ 0 := by positivity
          have h2 : C_pos ≥ 0 := by linarith
          nlinarith [hgv_le, hα_int_nn, hα_sum_nn]
      _ ≤ C_h1 * α := mul_le_mul_of_nonneg_right (le_max_right _ _) hα_nn

/-- Higher-order Taylor wavepacket derivative bound (`1 ≤ r < J`): for any `β : Fin r → Fin (m + 2)`,
ALL derivatives `D^k_v ∂^j_t h_{ν, r, β}(v, t)` (INCLUDING `k = 0`) on `‖v‖ ≤ 5 / 2, |t - n| ≤ 2`
are bounded by `C_hr * α_mass` (because the product of `r ≥ 1` factors `Δ_P` already carries `Z / D`)! -/
private lemma step1_hCr_deriv_bound_hd {m : ℕ} (C_Φ C_b : ℕ → ℝ)
    (hCΦ1 : ∀ k, 1 ≤ C_Φ k)
    (hCΦ : ∀ k, ∀ x : Space m, ‖x‖ ≤ 1 / 4 → ‖iteratedFDeriv ℝ k (capPhiSmooth m) x‖ ≤ C_Φ k)
    (hCb1 : ∀ k, 1 ≤ C_b k)
    (φ_prev : SchwartzMap ℝ ℂ) (J : ℕ) :
    ∃ C_hr : ℝ, 1 ≤ C_hr ∧
      ∀ (Z D : ℝ), 1 ≤ Z → Z ≤ D → 100 ≤ D →
        ∀ (U : Space (m + 1) ≃ₗᵢ[ℝ] Space (m + 1)) (θ : Space (m + 1)),
          θ ∈ unitSphere (m + 1) →
          U (EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ)) = θ →
          ∀ (ν : (Fin (m + 1) → ℤ) × ℤ) (T_ν : Finset (Param (m + 1)))
            (a : Param (m + 1) → ℂ) (b_prev : Param (m + 1) → Space (m + 1) → ℂ),
            (∀ P ∈ T_ν, cubeIdxS Z P = ν) →
            (∀ P ∈ T_ν, ‖a P‖ ≤ 1) →
            (∀ P ∈ T_ν, ContDiff ℝ (∞ : WithTop ℕ∞) (b_prev P)) →
            (∀ P ∈ T_ν, ∀ u, ‖b_prev P u‖ ≤ 1) →
            (∀ P ∈ T_ν, ∀ j ≤ m + 1, ∀ u, ‖iteratedFDeriv ℝ j (b_prev P) u‖ ≤ C_b j * Z ^ j) →
            let P_ν := cubeAnchorS Z ν
            let ΔP : Param (m + 1) → Space m → Param (m + 1) := fun P w =>
              chartLS D θ (P - P_ν) - ((0 : Space (m + 1)), piProj (capOmegaUS D U w) (P - P_ν))
            ∀ (r : ℕ), 1 ≤ r → r < J → ∀ (β : Fin r → Fin (m + 2)),
              let hCr : Space m → ℝ → ℂ := fun v t =>
                ∑ P ∈ T_ν, a P * b_prev P (capOmegaUS D U v) *
                  (((∏ i : Fin r, paramCoordS (m + 1) (β i) (ΔP P v) : ℝ) : ℂ)) *
                  φ_prev (t - piProj (capOmegaUS D U v) (P - P_ν))
              ∀ (n : ℤ) (j : ℕ), j ≤ m + 1 → ∀ k ≤ m + 1, ∀ (v : Space m) (t : ℝ),
                ‖v‖ ≤ 5 / 2 → |t - (n : ℝ)| ≤ 2 →
                ‖iteratedFDeriv ℝ k (fun w => iteratedDeriv j (hCr w) t) v‖ ≤
                  C_hr * ((Z / D) * ∑ P ∈ T_ν, (1 + |(n : ℝ) - piProj θ (P - P_ν)|) ^ (-12 : ℝ)) := by
  let M : ℕ := m + 1
  have hφ_dec : ∀ s : ℕ, ∃ C : ℝ, 1 ≤ C ∧ ∀ x : ℝ, (1 + |x|) ^ 12 * ‖iteratedDeriv s φ_prev x‖ ≤ C := by
    intro s
    obtain ⟨C, hC⟩ := φ_prev.decay' 12 s
    obtain ⟨C0, hC0⟩ := φ_prev.decay' 0 s
    refine ⟨max 1 (2 ^ 12 * (max 0 C0 + max 0 C)), le_max_left _ _, fun x => ?_⟩
    have h1 := hC0 x; rw [pow_zero, one_mul, norm_iteratedFDeriv_eq_norm_iteratedDeriv] at h1
    have h2 := hC x; rw [Real.norm_eq_abs, norm_iteratedFDeriv_eq_norm_iteratedDeriv] at h2
    have hpow : (1 + |x|) ^ 12 ≤ 2 ^ 12 * (1 + |x| ^ 12) := by
      rcases le_or_gt |x| 1 with hle | hgt
      · have ha : (1 + |x|) ^ 12 ≤ 2 ^ 12 := pow_le_pow_left₀ (by positivity) (by linarith) 12
        nlinarith [pow_nonneg (abs_nonneg x) 12]
      · have ha : (1 + |x|) ^ 12 ≤ (2 * |x|) ^ 12 := pow_le_pow_left₀ (by positivity) (by linarith) 12
        rw [mul_pow] at ha; nlinarith [pow_nonneg (abs_nonneg x) 12]
    calc (1 + |x|) ^ 12 * ‖iteratedDeriv s φ_prev x‖
        ≤ (2 ^ 12 * (1 + |x| ^ 12)) * ‖iteratedDeriv s φ_prev x‖ := mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
      _ = 2 ^ 12 * (‖iteratedDeriv s φ_prev x‖ + |x| ^ 12 * ‖iteratedDeriv s φ_prev x‖) := by ring
      _ ≤ 2 ^ 12 * (max 0 C0 + max 0 C) :=
          mul_le_mul_of_nonneg_left (add_le_add (h1.trans (le_max_right _ _)) (h2.trans (le_max_right _ _))) (by positivity)
      _ ≤ max 1 (2 ^ 12 * (max 0 C0 + max 0 C)) := le_max_right _ _
  choose Cφ_s hCφ_s1 hCφ_s using hφ_dec
  let C_φ : ℝ := ∑ s ∈ Finset.range (2 * M + 1), Cφ_s s
  have hCφ1 : 1 ≤ C_φ :=
    (hCφ_s1 0).trans (Finset.single_le_sum (fun j _ => le_trans zero_le_one (hCφ_s1 j)) (Finset.mem_range.mpr (by omega)))
  have hCφ : ∀ s ≤ 2 * M, ∀ x : ℝ, (1 + |x|) ^ 12 * ‖iteratedDeriv s φ_prev x‖ ≤ C_φ := fun s hs x =>
    (hCφ_s s x).trans (Finset.single_le_sum (fun j _ => le_trans zero_le_one (hCφ_s1 j)) (Finset.mem_range.mpr (by omega)))
  let B_b : ℝ := ∑ j ∈ Finset.range (M + 1), C_b j
  let B_Φ : ℝ := ∑ j ∈ Finset.range (M + 1), C_Φ j
  let B_w : ℝ := ((m + 1 : ℕ) : ℝ) * B_Φ
  let C_Δ : ℝ := 10 * ((m + 1 : ℕ) : ℝ) * B_w ^ M
  have hBb1 : 1 ≤ B_b :=
    (hCb1 0).trans (Finset.single_le_sum (fun j _ => le_trans zero_le_one (hCb1 j)) (Finset.mem_range.mpr (by omega)))
  have hBΦ1 : 1 ≤ B_Φ :=
    (hCΦ1 0).trans (Finset.single_le_sum (fun j _ => le_trans zero_le_one (hCΦ1 j)) (Finset.mem_range.mpr (by omega)))
  have hBw1 : 1 ≤ B_w := by
    have hm1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
    dsimp only [B_w]; nlinarith
  have hCΔ1 : 1 ≤ C_Δ := by
    have hm1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
    have h1 : 1 ≤ B_w ^ M := one_le_pow₀ hBw1
    dsimp only [C_Δ]; nlinarith
  -- Product of `r` functions each bounded by `C_Δ * (Z / D)` in `C^M` has `C^M` norm `≤ (2^M * C_Δ)^r * (Z / D)`!
  let K_prod : ℝ := ((2 : ℝ) ^ M * C_Δ) ^ J
  let K_b : ℝ := (M.factorial : ℝ) * B_b * B_Φ ^ M
  let K_φ : ℝ := (M.factorial : ℝ) * C_φ * (3 + 6 * ((m + 1 : ℕ) : ℝ)) ^ 12 * B_w ^ M
  let C_hr : ℝ := (2 : ℝ) ^ M * (2 : ℝ) ^ M * K_b * K_prod * K_φ
  have hKprod1 : 1 ≤ K_prod := one_le_pow₀ (by have : (1 : ℝ) ≤ (2 : ℝ) ^ M := one_le_pow₀ (by norm_num); nlinarith)
  have hKb1 : 1 ≤ K_b := by
    have hf1 : (1 : ℝ) ≤ (M.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos M
    have h1 : 1 ≤ B_Φ ^ M := one_le_pow₀ hBΦ1
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hf1 hBb1) h1
  have hKφ1 : 1 ≤ K_φ := by
    have hf1 : (1 : ℝ) ≤ (M.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos M
    have h1 : (1 : ℝ) ≤ (3 + 6 * ((m + 1 : ℕ) : ℝ)) ^ 12 :=
      one_le_pow₀ (by linarith [show (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) from Nat.cast_nonneg _])
    have h2 : 1 ≤ B_w ^ M := one_le_pow₀ hBw1
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hf1 hCφ1) h1) h2
  have hChr1 : 1 ≤ C_hr := by
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ M := one_le_pow₀ (by norm_num)
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h2 h2) hKb1) hKprod1) hKφ1
  refine ⟨C_hr, hChr1, ?_⟩
  intro Z D hZ1 hZD hD U θ hθ hU ν T_ν a b_prev hT_ν ha hb_cd hb_norm hb_der P_ν ΔP r hr1 hrJ β hCr n j hj k hk v t hv htn
  have hZpos : 0 < Z := by linarith
  have hDpos : 0 < D := by linarith
  have hZD_le1 : Z / D ≤ 1 := (div_le_one hDpos).mpr hZD
  have hv3 : ‖v‖ ≤ 3 := by linarith
  -- Smooth version `ΔPs` using `capOmegaSmooth` so global `ContDiff ℝ ∞` holds everywhere!
  let ΔPs : Param (m + 1) → Space m → Param (m + 1) := fun P w =>
    chartLS D θ (P - P_ν) - ((0 : Space (m + 1)), piProj (capOmegaSmooth D U w) (P - P_ν))
  have hΔPs_ev : ∀ P : Param (m + 1), ΔP P =ᶠ[nhds v] ΔPs P := fun P =>
    (capOmegaSmooth_eq_ev hD U hv3).mono fun w hw => by dsimp only [ΔP, ΔPs]; rw [hw]
  have hprod_leib : ∀ (P : Param (m + 1)), P ∈ T_ν → ∀ (S : Finset (Fin r)),
      ContDiff ℝ (∞ : WithTop ℕ∞) (fun w => ∏ i ∈ S, paramCoordS (m + 1) (β i) (ΔPs P w)) ∧
      ∀ l ≤ M, ‖iteratedFDeriv ℝ l (fun w => ∏ i ∈ S, paramCoordS (m + 1) (β i) (ΔPs P w)) v‖ ≤
        ((2 : ℝ) ^ M * C_Δ) ^ S.card * (if S.Nonempty then Z / D else 1) := by
    intro P hP S
    have hPd1 : ‖(P - P_ν).1‖ ≤ ((m + 1 : ℕ) : ℝ) * Z := (cubeAnchorS_dist_le hZpos (hT_ν P hP)).1
    have hcoord_cd : ∀ i : Fin r, ContDiff ℝ (∞ : WithTop ℕ∞) (fun w => paramCoordS (m + 1) (β i) (ΔPs P w)) := by
      intro i
      refine Fin.lastCases ?_ ?_ (β i)
      · have heq : (fun w => paramCoordS (m + 1) (Fin.last (m + 1)) (ΔPs P w)) =
            fun w => piProj θ (P - P_ν) - piProj (capOmegaSmooth D U w) (P - P_ν) := by
          funext w; simp [paramCoordS, ΔPs, chartLS]
        rw [heq]
        exact contDiff_const.sub (contDiff_const.add (contDiff_const.inner ℝ (capOmegaSmooth_contDiff D U)))
      · intro idx
        have heq : (fun w => paramCoordS (m + 1) (Fin.castSucc idx) (ΔPs P w)) =
            fun _ => (chartLS D θ (P - P_ν)).1 idx := by
          funext w; simp [paramCoordS, ΔPs]
        rw [heq]; exact contDiff_const
    have hcoord_bd := deltaP_coord_deriv_le C_Φ hCΦ1 hCΦ hZ1 hZD hD U θ hθ hU (P - P_ν) hPd1 M
    induction S using Finset.induction_on with
    | empty =>
      refine ⟨by simp only [Finset.prod_empty]; exact contDiff_const, fun l _ => ?_⟩
      simp only [Finset.prod_empty, Finset.card_empty, pow_zero, Finset.not_nonempty_empty, ↓reduceIte, mul_one]
      cases l with
      | zero => rw [norm_iteratedFDeriv_zero, norm_one]
      | succ l' => rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero l'), Pi.zero_apply, norm_zero]; exact zero_le_one
    | @insert a₀ S ha₀ ih =>
      have hfun : (fun w => ∏ i ∈ insert a₀ S, paramCoordS (m + 1) (β i) (ΔPs P w)) =
          fun w => paramCoordS (m + 1) (β a₀) (ΔPs P w) * ∏ i ∈ S, paramCoordS (m + 1) (β i) (ΔPs P w) :=
        funext fun w => Finset.prod_insert ha₀
      rw [hfun]
      refine ⟨(hcoord_cd a₀).mul ih.1, fun l hl => ?_⟩
      rw [Finset.card_insert_of_notMem ha₀, ite_eq_left_iff.mpr (fun h => absurd (Finset.insert_nonempty a₀ S) h), pow_succ']
      have hleib := norm_iteratedFDeriv_mul_le (hcoord_cd a₀) ih.1 v (WithTop.coe_le_coe.mpr (le_top : ((l : ℕ) : ℕ∞) ≤ ⊤))
      have hsum_ch : ∑ q ∈ Finset.range (l + 1), (l.choose q : ℝ) ≤ (2 : ℝ) ^ M := by
        have h1 : (∑ q ∈ Finset.range (l + 1), l.choose q : ℕ) = 2 ^ l := Nat.sum_range_choose l
        have h2 : ∑ q ∈ Finset.range (l + 1), (l.choose q : ℝ) = (2 : ℝ) ^ l := by exact_mod_cast h1
        rw [h2]; exact pow_le_pow_right₀ (by norm_num) hl
      refine hleib.trans ?_
      have hite_le : (if S.Nonempty then Z / D else (1 : ℝ)) ≤ 1 := by split_ifs <;> [exact hZD_le1; exact le_rfl]
      have hterm : ∀ q ∈ Finset.range (l + 1),
          (l.choose q : ℝ) * ‖iteratedFDeriv ℝ q (fun w => paramCoordS (m + 1) (β a₀) (ΔPs P w)) v‖ *
            ‖iteratedFDeriv ℝ (l - q) (fun w => ∏ i ∈ S, paramCoordS (m + 1) (β i) (ΔPs P w)) v‖ ≤
          (l.choose q : ℝ) * (C_Δ * (Z / D) * ((2 : ℝ) ^ M * C_Δ) ^ S.card) := by
        intro q hq
        have hql : q ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
        have hev_a0 : (fun w => paramCoordS (m + 1) (β a₀) (ΔPs P w)) =ᶠ[nhds v]
            (fun w => paramCoordS (m + 1) (β a₀) (ΔP P w)) :=
          (hΔPs_ev P).symm.mono fun w hw => by dsimp only; rw [hw]
        rw [(hev_a0.iteratedFDeriv ℝ q).eq_of_nhds]
        have h1 := hcoord_bd (β a₀) q (by omega) v hv3
        have h2 := (ih.2 (l - q) (by omega)).trans
          (mul_le_mul_of_nonneg_left hite_le (by positivity) |>.trans (by rw [mul_one]))
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (norm_nonneg _) (by positivity)) (Nat.cast_nonneg _)
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [← Finset.sum_mul]
      calc (∑ q ∈ Finset.range (l + 1), (l.choose q : ℝ)) * (C_Δ * (Z / D) * ((2 : ℝ) ^ M * C_Δ) ^ S.card)
          ≤ (2 : ℝ) ^ M * (C_Δ * (Z / D) * ((2 : ℝ) ^ M * C_Δ) ^ S.card) :=
            mul_le_mul_of_nonneg_right hsum_ch (by positivity)
        _ = (2 : ℝ) ^ M * C_Δ * ((2 : ℝ) ^ M * C_Δ) ^ S.card * (Z / D) := by ring
  -- Differentiate `hCr` `j` times in `t`, then `k` times in `v` via two Leibniz steps!
  have hiter_t : ∀ w : Space m, iteratedDeriv j (hCr w) t =
      ∑ P ∈ T_ν, a P * (b_prev P (capOmegaUS D U w) *
        (((∏ i : Fin r, paramCoordS (m + 1) (β i) (ΔP P w) : ℝ) : ℂ)) *
        iteratedDeriv j (fun y => φ_prev y) (t - piProj (capOmegaUS D U w) (P - P_ν))) := by
    intro w
    have hterm : ∀ P ∈ T_ν, ∀ (q : ℕ) (s : ℝ),
        iteratedDeriv q (fun x => a P * b_prev P (capOmegaUS D U w) *
          (((∏ i : Fin r, paramCoordS (m + 1) (β i) (ΔP P w) : ℝ) : ℂ)) *
          φ_prev (x - piProj (capOmegaUS D U w) (P - P_ν))) s =
        a P * b_prev P (capOmegaUS D U w) *
          (((∏ i : Fin r, paramCoordS (m + 1) (β i) (ΔP P w) : ℝ) : ℂ)) *
          iteratedDeriv q (fun y => φ_prev y) (s - piProj (capOmegaUS D U w) (P - P_ν)) := by
      intro P _ q
      induction q with
      | zero => intro s; simp [iteratedDeriv_zero]
      | succ q ihq =>
        intro s
        rw [iteratedDeriv_succ, show iteratedDeriv q _ = _ from funext ihq, deriv_const_mul]
        · congr 1
          rw [← iteratedDeriv_comp_sub_c (fun y => φ_prev y) φ_prev.smooth' (piProj (capOmegaUS D U w) (P - P_ν)) (q + 1) s,
            iteratedDeriv_succ]
          congr 1; funext x
          exact (iteratedDeriv_comp_sub_c (fun y => φ_prev y) φ_prev.smooth' (piProj (capOmegaUS D U w) (P - P_ν)) q x).symm
        · exact ((contDiff_iteratedDeriv_schwartz φ_prev q).comp (contDiff_id.sub contDiff_const)).differentiable (by simp) s
    have hsum : ∀ (S : Finset (Param (m + 1))) (q : ℕ) (s : ℝ),
        iteratedDeriv q (fun x => ∑ P ∈ S, a P * b_prev P (capOmegaUS D U w) *
          (((∏ i : Fin r, paramCoordS (m + 1) (β i) (ΔP P w) : ℝ) : ℂ)) *
          φ_prev (x - piProj (capOmegaUS D U w) (P - P_ν))) s =
        ∑ P ∈ S, iteratedDeriv q (fun x => a P * b_prev P (capOmegaUS D U w) *
          (((∏ i : Fin r, paramCoordS (m + 1) (β i) (ΔP P w) : ℝ) : ℂ)) *
          φ_prev (x - piProj (capOmegaUS D U w) (P - P_ν))) s := by
      intro S q
      induction q with
      | zero => intro s; simp [iteratedDeriv_zero]
      | succ q ihq =>
        intro s
        rw [iteratedDeriv_succ, show iteratedDeriv q _ = _ from funext ihq]
        have hd : HasDerivAt (fun x => ∑ P ∈ S, iteratedDeriv q (fun y => a P * b_prev P (capOmegaUS D U w) *
            (((∏ i : Fin r, paramCoordS (m + 1) (β i) (ΔP P w) : ℝ) : ℂ)) *
            φ_prev (y - piProj (capOmegaUS D U w) (P - P_ν))) x)
            (∑ P ∈ S, deriv (iteratedDeriv q (fun y => a P * b_prev P (capOmegaUS D U w) *
              (((∏ i : Fin r, paramCoordS (m + 1) (β i) (ΔP P w) : ℝ) : ℂ)) *
              φ_prev (y - piProj (capOmegaUS D U w) (P - P_ν)))) s) s := by
          refine HasDerivAt.fun_sum fun P _ => ?_
          have hcd_q : ContDiff ℝ (∞ : WithTop ℕ∞) (iteratedDeriv q (fun y => a P * b_prev P (capOmegaUS D U w) *
              (((∏ i : Fin r, paramCoordS (m + 1) (β i) (ΔP P w) : ℝ) : ℂ)) *
              φ_prev (y - piProj (capOmegaUS D U w) (P - P_ν)))) := by
            have hall : ∀ p : ℕ, ContDiff ℝ (∞ : WithTop ℕ∞) (iteratedDeriv p (fun y => a P * b_prev P (capOmegaUS D U w) *
                (((∏ i : Fin r, paramCoordS (m + 1) (β i) (ΔP P w) : ℝ) : ℂ)) *
                φ_prev (y - piProj (capOmegaUS D U w) (P - P_ν)))) := fun p => by
              induction p with
              | zero => simpa [iteratedDeriv_zero] using (contDiff_const.mul ((contDiff_iteratedDeriv_schwartz φ_prev 0).comp (contDiff_id.sub contDiff_const)))
              | succ p ihp => rw [iteratedDeriv_succ]; exact (contDiff_infty_iff_deriv.mp ihp).2
            exact hall q
          exact (hcd_q.differentiable (by simp) s).hasDerivAt
        rw [hd.deriv]; exact Finset.sum_congr rfl fun P _ => (congrFun iteratedDeriv_succ s).symm
    rw [show hCr w = fun x => ∑ P ∈ T_ν, a P * b_prev P (capOmegaUS D U w) *
        (((∏ i : Fin r, paramCoordS (m + 1) (β i) (ΔP P w) : ℝ) : ℂ)) *
        φ_prev (x - piProj (capOmegaUS D U w) (P - P_ν)) from rfl, hsum T_ν j t]
    exact Finset.sum_congr rfl fun P hP => by rw [hterm P hP j t]; ring
  have hfun_ev : (fun w => iteratedDeriv j (hCr w) t) =ᶠ[nhds v]
      fun w => ∑ P ∈ T_ν, a P * (b_prev P (capOmegaSmooth D U w) *
        (((∏ i : Fin r, paramCoordS (m + 1) (β i) (ΔPs P w) : ℝ) : ℂ)) *
        iteratedDeriv j (fun y => φ_prev y) (t - piProj (capOmegaSmooth D U w) (P - P_ν))) :=
    (capOmegaSmooth_eq_ev hD U hv3).mono fun w hw => by
      dsimp only; rw [hiter_t w]; refine Finset.sum_congr rfl fun P _ => by dsimp only [ΔP, ΔPs]; rw [hw]
  rw [(hfun_ev.iteratedFDeriv ℝ k).eq_of_nhds]
  have hφj_cd := contDiff_iteratedDeriv_schwartz φ_prev j
  have hterm_cd : ∀ P ∈ T_ν, ContDiff ℝ (∞ : WithTop ℕ∞) (fun w => a P * (b_prev P (capOmegaSmooth D U w) *
      (((∏ i : Fin r, paramCoordS (m + 1) (β i) (ΔPs P w) : ℝ) : ℂ)) *
      iteratedDeriv j (fun y => φ_prev y) (t - piProj (capOmegaSmooth D U w) (P - P_ν)))) := fun P hP =>
    contDiff_const.mul ((((hb_cd P hP).comp (capOmegaSmooth_contDiff D U)).mul
      (Complex.ofRealLI.contDiff.comp (hprod_leib P hP Finset.univ).1)).mul
      (hφj_cd.comp (contDiff_const.sub (contDiff_const.add
        (contDiff_const.inner ℝ (capOmegaSmooth_contDiff D U))))))
  have hsum_fd : ∀ S : Finset (Param (m + 1)),
      (∀ P ∈ S, ContDiff ℝ (∞ : WithTop ℕ∞) (fun w => a P * (b_prev P (capOmegaSmooth D U w) *
        (((∏ i : Fin r, paramCoordS (m + 1) (β i) (ΔPs P w) : ℝ) : ℂ)) *
        iteratedDeriv j (fun y => φ_prev y) (t - piProj (capOmegaSmooth D U w) (P - P_ν))))) →
      iteratedFDeriv ℝ k (fun w => ∑ P ∈ S, a P * (b_prev P (capOmegaSmooth D U w) *
        (((∏ i : Fin r, paramCoordS (m + 1) (β i) (ΔPs P w) : ℝ) : ℂ)) *
        iteratedDeriv j (fun y => φ_prev y) (t - piProj (capOmegaSmooth D U w) (P - P_ν)))) v =
      ∑ P ∈ S, iteratedFDeriv ℝ k (fun w => a P * (b_prev P (capOmegaSmooth D U w) *
        (((∏ i : Fin r, paramCoordS (m + 1) (β i) (ΔPs P w) : ℝ) : ℂ)) *
        iteratedDeriv j (fun y => φ_prev y) (t - piProj (capOmegaSmooth D U w) (P - P_ν)))) v := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _; simp only [Finset.sum_empty]
      cases k with
      | zero => ext _; simp
      | succ k' => rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k'), Pi.zero_apply]
    | @insert P₀ S hP₀ ih =>
      intro hS
      have hadd : (fun w => ∑ P ∈ insert P₀ S, a P * (b_prev P (capOmegaSmooth D U w) *
          (((∏ i : Fin r, paramCoordS (m + 1) (β i) (ΔPs P w) : ℝ) : ℂ)) *
          iteratedDeriv j (fun y => φ_prev y) (t - piProj (capOmegaSmooth D U w) (P - P_ν)))) =
          (fun w => a P₀ * (b_prev P₀ (capOmegaSmooth D U w) *
            (((∏ i : Fin r, paramCoordS (m + 1) (β i) (ΔPs P₀ w) : ℝ) : ℂ)) *
            iteratedDeriv j (fun y => φ_prev y) (t - piProj (capOmegaSmooth D U w) (P₀ - P_ν)))) +
          (fun w => ∑ P ∈ S, a P * (b_prev P (capOmegaSmooth D U w) *
            (((∏ i : Fin r, paramCoordS (m + 1) (β i) (ΔPs P w) : ℝ) : ℂ)) *
            iteratedDeriv j (fun y => φ_prev y) (t - piProj (capOmegaSmooth D U w) (P - P_ν)))) :=
        funext fun w => Finset.sum_insert hP₀
      have hcd_rest : ContDiff ℝ (∞ : WithTop ℕ∞) (fun w => ∑ P ∈ S, a P * (b_prev P (capOmegaSmooth D U w) *
          (((∏ i : Fin r, paramCoordS (m + 1) (β i) (ΔPs P w) : ℝ) : ℂ)) *
          iteratedDeriv j (fun y => φ_prev y) (t - piProj (capOmegaSmooth D U w) (P - P_ν)))) :=
        ContDiff.sum fun P hP => hS P (Finset.mem_insert_of_mem hP)
      rw [hadd, iteratedFDeriv_add_apply ((hS P₀ (Finset.mem_insert_self _ _)).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))
        (hcd_rest.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)), Finset.sum_insert hP₀,
        ih (fun P hP => hS P (Finset.mem_insert_of_mem hP))]
  rw [hsum_fd T_ν hterm_cd]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun P hP => ?_
  have hPd1 : ‖(P - P_ν).1‖ ≤ ((m + 1 : ℕ) : ℝ) * Z := (cubeAnchorS_dist_le hZpos (hT_ν P hP)).1
  have hf1 : ContDiff ℝ (∞ : WithTop ℕ∞) (fun w => b_prev P (capOmegaSmooth D U w)) :=
    (hb_cd P hP).comp (capOmegaSmooth_contDiff D U)
  have hf2 : ContDiff ℝ (∞ : WithTop ℕ∞)
      (fun w => (((∏ i : Fin r, paramCoordS (m + 1) (β i) (ΔPs P w) : ℝ) : ℂ))) :=
    Complex.ofRealLI.contDiff.comp (hprod_leib P hP Finset.univ).1
  have hf3 : ContDiff ℝ (∞ : WithTop ℕ∞)
      (fun w => iteratedDeriv j (fun y => φ_prev y) (t - piProj (capOmegaSmooth D U w) (P - P_ν))) :=
    hφj_cd.comp (contDiff_const.sub (contDiff_const.add
      (contDiff_const.inner ℝ (capOmegaSmooth_contDiff D U))))
  have hb_all : ∀ l ≤ M, ‖iteratedFDeriv ℝ l (fun w => b_prev P (capOmegaSmooth D U w)) v‖ ≤ K_b := by
    intro l hl
    cases l with
    | zero => rw [norm_iteratedFDeriv_zero]; exact (hb_norm P hP _).trans hKb1
    | succ l' =>
      have h1 := comp_capOmegaSmooth_deriv_le C_Φ C_b hCΦ1 hCΦ hCb1 hZ1 hZD hD U (hb_cd P hP) M
        (hb_der P hP) (Nat.succ_pos l') hl hv3
      have hf_le : ((l' + 1).factorial : ℝ) ≤ (M.factorial : ℝ) := by exact_mod_cast Nat.factorial_le hl
      have hBΦ_le : B_Φ ^ (l' + 1) ≤ B_Φ ^ M := pow_le_pow_right₀ hBΦ1 hl
      refine h1.trans ?_
      calc ((l' + 1).factorial : ℝ) * B_b * B_Φ ^ (l' + 1) * (Z / D)
          ≤ (M.factorial : ℝ) * B_b * B_Φ ^ M * 1 := by
            refine mul_le_mul ?_ hZD_le1 (by positivity) (by positivity)
            exact mul_le_mul (mul_le_mul_of_nonneg_right hf_le (by positivity)) hBΦ_le (by positivity) (by positivity)
        _ = K_b := by dsimp only [K_b]; ring
  have hpr_all : ∀ l ≤ M, ‖iteratedFDeriv ℝ l
      (fun w => (((∏ i : Fin r, paramCoordS (m + 1) (β i) (ΔPs P w) : ℝ) : ℂ))) v‖ ≤ K_prod * (Z / D) := by
    intro l hl
    change ‖iteratedFDeriv ℝ l (Complex.ofRealLI ∘ fun w => ∏ i : Fin r, paramCoordS (m + 1) (β i) (ΔPs P w)) v‖ ≤ _
    rw [Complex.ofRealLI.norm_iteratedFDeriv_comp_left
      ((hprod_leib P hP Finset.univ).1.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)) le_rfl]
    have hne : (Finset.univ : Finset (Fin r)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    have h1 := (hprod_leib P hP Finset.univ).2 l hl
    rw [Finset.card_univ, Fintype.card_fin, ite_eq_left_iff.mpr (fun h => absurd hne h)] at h1
    refine h1.trans ?_
    have hbase : 1 ≤ (2 : ℝ) ^ M * C_Δ := by have : (1 : ℝ) ≤ (2 : ℝ) ^ M := one_le_pow₀ (by norm_num); nlinarith
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hbase hrJ.le) (by positivity)
  have hφ_all : ∀ l ≤ M, ‖iteratedFDeriv ℝ l
      (fun w => iteratedDeriv j (fun y => φ_prev y) (t - piProj (capOmegaSmooth D U w) (P - P_ν))) v‖ ≤
      K_φ * (1 + |(n : ℝ) - piProj θ (P - P_ν)|) ^ (-12 : ℝ) := by
    intro l hl
    have hev_φ : (fun w => iteratedDeriv j (fun y => φ_prev y) (t - piProj (capOmegaSmooth D U w) (P - P_ν))) =ᶠ[nhds v]
        (fun w => iteratedDeriv j (fun y => φ_prev y) (t - piProj (capOmegaUS D U w) (P - P_ν))) :=
      (capOmegaSmooth_eq_ev hD U hv3).symm.mono fun w hw => by dsimp only; rw [hw]
    rw [(hev_φ.iteratedFDeriv ℝ l).eq_of_nhds]
    have h1 := (wP_and_phi_deriv_le C_Φ hCΦ1 hCΦ hZ1 hZD hD U θ hU (P - P_ν) hPd1
      φ_prev M C_φ hCφ1 hCφ).2.2 j hj l hl n t v hv3 htn
    refine h1.trans ?_
    have hf_le : (l.factorial : ℝ) ≤ (M.factorial : ℝ) := by exact_mod_cast Nat.factorial_le hl
    have hBw_le : B_w ^ l ≤ B_w ^ M := pow_le_pow_right₀ hBw1 hl
    have hite : (if l = 0 then (1 : ℝ) else Z / D) ≤ 1 := by split_ifs <;> [exact le_rfl; exact hZD_le1]
    have hnn1 : 0 ≤ C_φ * (3 + 6 * ((m + 1 : ℕ) : ℝ)) ^ 12 := by positivity
    have hnn2 : 0 ≤ (1 + |(n : ℝ) - piProj θ (P - P_ν)|) ^ (-12 : ℝ) := by positivity
    calc (l.factorial : ℝ) * C_φ * (3 + 6 * ((m + 1 : ℕ) : ℝ)) ^ 12 * B_w ^ l *
          (if l = 0 then 1 else Z / D) * (1 + |(n : ℝ) - piProj θ (P - P_ν)|) ^ (-12 : ℝ)
        = ((l.factorial : ℝ) * B_w ^ l) * (C_φ * (3 + 6 * ((m + 1 : ℕ) : ℝ)) ^ 12) *
            ((if l = 0 then 1 else Z / D) * (1 + |(n : ℝ) - piProj θ (P - P_ν)|) ^ (-12 : ℝ)) := by ring
      _ ≤ ((M.factorial : ℝ) * B_w ^ M) * (C_φ * (3 + 6 * ((m + 1 : ℕ) : ℝ)) ^ 12) *
            (1 * (1 + |(n : ℝ) - piProj θ (P - P_ν)|) ^ (-12 : ℝ)) :=
          mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul hf_le hBw_le (by positivity) (by positivity)) hnn1)
            (mul_le_mul_of_nonneg_right hite hnn2) (by split_ifs <;> positivity) (by positivity)
      _ = K_φ * (1 + |(n : ℝ) - piProj θ (P - P_ν)|) ^ (-12 : ℝ) := by dsimp only [K_φ]; ring
  have hf12_all : ∀ l ≤ M, ‖iteratedFDeriv ℝ l (fun w => b_prev P (capOmegaSmooth D U w) *
      (((∏ i : Fin r, paramCoordS (m + 1) (β i) (ΔPs P w) : ℝ) : ℂ))) v‖ ≤
      (2 : ℝ) ^ M * K_b * K_prod * (Z / D) := by
    intro l hl
    refine (norm_iteratedFDeriv_mul_le hf1 hf2 v (WithTop.coe_le_coe.mpr (le_top : ((l : ℕ) : ℕ∞) ≤ ⊤))).trans ?_
    have hsum_ch : ∑ q ∈ Finset.range (l + 1), (l.choose q : ℝ) ≤ (2 : ℝ) ^ M := by
      have h1 : (∑ q ∈ Finset.range (l + 1), l.choose q : ℕ) = 2 ^ l := Nat.sum_range_choose l
      have h2 : ∑ q ∈ Finset.range (l + 1), (l.choose q : ℝ) = (2 : ℝ) ^ l := by exact_mod_cast h1
      rw [h2]; exact pow_le_pow_right₀ (by norm_num) hl
    calc ∑ i ∈ Finset.range (l + 1), (l.choose i : ℝ) *
            ‖iteratedFDeriv ℝ i (fun w => b_prev P (capOmegaSmooth D U w)) v‖ *
            ‖iteratedFDeriv ℝ (l - i) (fun w => (((∏ i : Fin r, paramCoordS (m + 1) (β i) (ΔPs P w) : ℝ) : ℂ))) v‖
        ≤ ∑ i ∈ Finset.range (l + 1), (l.choose i : ℝ) * (K_b * (K_prod * (Z / D))) := by
          refine Finset.sum_le_sum fun q hq => ?_
          have hql : q ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul (hb_all q (by omega)) (hpr_all (l - q) (by omega)) (norm_nonneg _) (by linarith))
            (Nat.cast_nonneg _)
      _ = (∑ q ∈ Finset.range (l + 1), (l.choose q : ℝ)) * (K_b * (K_prod * (Z / D))) := by
          rw [← Finset.sum_mul]
      _ ≤ (2 : ℝ) ^ M * (K_b * (K_prod * (Z / D))) :=
          mul_le_mul_of_nonneg_right hsum_ch (mul_nonneg (by linarith) (mul_nonneg (by linarith) (by positivity)))
      _ = (2 : ℝ) ^ M * K_b * K_prod * (Z / D) := by ring
  have hterm_smul : (fun w => a P * (b_prev P (capOmegaSmooth D U w) *
      (((∏ i : Fin r, paramCoordS (m + 1) (β i) (ΔPs P w) : ℝ) : ℂ)) *
      iteratedDeriv j (fun y => φ_prev y) (t - piProj (capOmegaSmooth D U w) (P - P_ν)))) =
      fun w => a P • ((b_prev P (capOmegaSmooth D U w) *
        (((∏ i : Fin r, paramCoordS (m + 1) (β i) (ΔPs P w) : ℝ) : ℂ))) *
        iteratedDeriv j (fun y => φ_prev y) (t - piProj (capOmegaSmooth D U w) (P - P_ν))) := rfl
  rw [hterm_smul, iteratedFDeriv_const_smul_apply' (((hf1.mul hf2).mul hf3).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)), norm_smul]
  refine (mul_le_mul_of_nonneg_right (ha P hP) (norm_nonneg _)).trans ?_
  rw [one_mul]
  have hf12 : ContDiff ℝ (∞ : WithTop ℕ∞) (fun w => b_prev P (capOmegaSmooth D U w) *
      (((∏ i : Fin r, paramCoordS (m + 1) (β i) (ΔPs P w) : ℝ) : ℂ))) := hf1.mul hf2
  refine (norm_iteratedFDeriv_mul_le hf12 hf3 v (WithTop.coe_le_coe.mpr (le_top : ((k : ℕ) : ℕ∞) ≤ ⊤))).trans ?_
  have hsum_ch : ∑ q ∈ Finset.range (k + 1), (k.choose q : ℝ) ≤ (2 : ℝ) ^ M := by
    have h1 : (∑ q ∈ Finset.range (k + 1), k.choose q : ℕ) = 2 ^ k := Nat.sum_range_choose k
    have h2 : ∑ q ∈ Finset.range (k + 1), (k.choose q : ℝ) = (2 : ℝ) ^ k := by exact_mod_cast h1
    rw [h2]; exact pow_le_pow_right₀ (by norm_num) hk
  calc ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) *
          ‖iteratedFDeriv ℝ i (fun w => b_prev P (capOmegaSmooth D U w) *
            (((∏ i : Fin r, paramCoordS (m + 1) (β i) (ΔPs P w) : ℝ) : ℂ))) v‖ *
          ‖iteratedFDeriv ℝ (k - i) (fun w => iteratedDeriv j (fun y => φ_prev y)
            (t - piProj (capOmegaSmooth D U w) (P - P_ν))) v‖
      ≤ ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) *
          ((2 : ℝ) ^ M * K_b * K_prod * (Z / D) * (K_φ * (1 + |(n : ℝ) - piProj θ (P - P_ν)|) ^ (-12 : ℝ))) := by
        refine Finset.sum_le_sum fun q hq => ?_
        have hqk : q ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul (hf12_all q (by omega)) (hφ_all (k - q) (by omega)) (norm_nonneg _) (by positivity))
          (Nat.cast_nonneg _)
    _ = (∑ q ∈ Finset.range (k + 1), (k.choose q : ℝ)) *
          ((2 : ℝ) ^ M * K_b * K_prod * (Z / D) * (K_φ * (1 + |(n : ℝ) - piProj θ (P - P_ν)|) ^ (-12 : ℝ))) := by
        rw [← Finset.sum_mul]
    _ ≤ (2 : ℝ) ^ M *
          ((2 : ℝ) ^ M * K_b * K_prod * (Z / D) * (K_φ * (1 + |(n : ℝ) - piProj θ (P - P_ν)|) ^ (-12 : ℝ))) :=
        mul_le_mul_of_nonneg_right hsum_ch (by positivity)
    _ = C_hr * (Z / D * (1 + |(n : ℝ) - piProj θ (P - P_ν)|) ^ (-12 : ℝ)) := by dsimp only [C_hr]; ring

/-- **Step 1 Total Mass Sum Bound (`eq:mass-sum`)**:
`D^{-m} ∑_{θ ∈ Θ} ∑_{ν ∈ T.image (cubeIdx Z)} ∑_{n ∈ [-N₀, N₀]} α_{ν, n, θ} ≤ C_mass * (S_L1 + (Z / D) * #T)`! -/
private lemma step1_mass_sum_bound_hd {m : ℕ} {D Z : ℝ} (hD : 100 ≤ D) (hZ : 1 ≤ Z)
    (Θ : Finset (Space (m + 1)))
    (hΘ_sph : ∀ θ ∈ Θ, θ ∈ unitSphere (m + 1))
    (hΘ_card : ∀ u : Space (m + 1), (Θ.filter (fun θ => ‖u - θ‖ ≤ 6 / D)).card ≤ 13 ^ (m + 1))
    (hΘ_tot : (Θ.card : ℝ) ≤ 10 ^ (m + 1) * D ^ m)
    (U_of : Space (m + 1) → (Space (m + 1) ≃ₗᵢ[ℝ] Space (m + 1)))
    (hU : ∀ θ ∈ Θ, U_of θ (EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ)) = θ)
    (hcap_int : ∀ (θ : Space (m + 1)), θ ∈ Θ → ∀ (f : Space (m + 1) → ℝ≥0∞), Measurable f →
      (∀ u : Space (m + 1), ‖u‖ = 1 → f u ≠ 0 → ‖u - θ‖ ≤ 2 / (D / 3)) →
      (∫⁻ u : Metric.sphere (0 : Space (m + 1)) 1, f (u : Space (m + 1))
          ∂(volume : Measure (Space (m + 1))).toSphere) =
        ENNReal.ofReal (1 / (D / 3) ^ m) *
          ∫⁻ v in {v : Space m | ‖v‖ < 3},
            f (capOmegaUS (D / 3) (U_of θ) v) *
              ENNReal.ofReal (1 / Real.sqrt (1 - ‖v‖ ^ 2 / (D / 3) ^ 2)))
    (T : Finset (Param (m + 1))) (a : Param (m + 1) → ℂ)
    (φ_prev : SchwartzMap ℝ ℂ) (b_prev : Param (m + 1) → Space (m + 1) → ℂ)
    (hb_cont : ∀ P ∈ T, Continuous (b_prev P))
    (N₀ : ℕ) (S_L1 : ℝ) (hS_L1_nn : 0 ≤ S_L1)
    (hL1 : ∑ ν ∈ T.image (cubeIdxS Z),
        ∫⁻ z, ENNReal.ofReal ‖flatSumS (T.filter (fun P => cubeIdxS Z P = ν)) a (fun t => φ_prev t) b_prev z‖
          ∂((volume : Measure (Space (m + 1))).toSphere.prod volume) ≤
        ENNReal.ofReal S_L1) :
    let hC := fun (θ : Space (m + 1)) (ν : (Fin (m + 1) → ℤ) × ℤ) (v : Space m) (t : ℝ) =>
      ∑ P ∈ T.filter (fun P => cubeIdxS Z P = ν), a P * b_prev P (capOmegaUS D (U_of θ) v) *
        φ_prev (t - piProj (capOmegaUS D (U_of θ) v) (P - cubeAnchorS Z ν))
    let α := fun (θ : Space (m + 1)) (ν : (Fin (m + 1) → ℤ) × ℤ) (n : ℤ) =>
      (∫ v in {w : Space m | ‖w‖ < 3}, ∫ t : ℝ, (1 + |(n : ℝ) - t|) ^ (-12 : ℝ) * ‖hC θ ν v t‖) +
      (Z / D) * ∑ P ∈ T.filter (fun P => cubeIdxS Z P = ν),
        (1 + |(n : ℝ) - piProj θ (P - cubeAnchorS Z ν)|) ^ (-12 : ℝ)
    D⁻¹ ^ m * ∑ θ ∈ Θ, ∑ ν ∈ T.image (cubeIdxS Z), ∑ n ∈ Finset.Icc (-(N₀ : ℤ)) (N₀ : ℤ), α θ ν n ≤
      10 * 13 ^ (m + 1) * S_L1 + 10 * 10 ^ (m + 1) * (Z / D) * (T.card : ℝ) := by
  intro hC α
  have hDpos : 0 < D := by linarith
  have hD3_pos : 0 < D / 3 := by linarith
  -- Split `α = α_1 + α_2`!
  -- Part 2 (`α_2` = `(Z / D)` term): sum over `n` first (`≤ 10`), then `ν` (`T.card`), then `θ` (`≤ 10^{m+1} D^m`)!
  have hpart2 : D⁻¹ ^ m * ∑ θ ∈ Θ, ∑ ν ∈ T.image (cubeIdxS Z), ∑ n ∈ Finset.Icc (-(N₀ : ℤ)) (N₀ : ℤ),
      ((Z / D) * ∑ P ∈ T.filter (fun P => cubeIdxS Z P = ν),
        (1 + |(n : ℝ) - piProj θ (P - cubeAnchorS Z ν)|) ^ (-12 : ℝ)) ≤
      10 * 10 ^ (m + 1) * (Z / D) * (T.card : ℝ) := by
    have hinner : ∀ θ ∈ Θ, ∑ ν ∈ T.image (cubeIdxS Z), ∑ n ∈ Finset.Icc (-(N₀ : ℤ)) (N₀ : ℤ),
        ((Z / D) * ∑ P ∈ T.filter (fun P => cubeIdxS Z P = ν),
          (1 + |(n : ℝ) - piProj θ (P - cubeAnchorS Z ν)|) ^ (-12 : ℝ)) ≤
        10 * (Z / D) * (T.card : ℝ) := by
      intro θ _
      have hν_le : ∀ ν ∈ T.image (cubeIdxS Z),
          ∑ n ∈ Finset.Icc (-(N₀ : ℤ)) (N₀ : ℤ),
            ((Z / D) * ∑ P ∈ T.filter (fun P => cubeIdxS Z P = ν),
              (1 + |(n : ℝ) - piProj θ (P - cubeAnchorS Z ν)|) ^ (-12 : ℝ)) ≤
          10 * (Z / D) * ((T.filter (fun P => cubeIdxS Z P = ν)).card : ℝ) := by
        intro ν _
        rw [← Finset.mul_sum, Finset.sum_comm]
        calc (Z / D) * ∑ P ∈ T.filter (fun P => cubeIdxS Z P = ν),
              ∑ n ∈ Finset.Icc (-(N₀ : ℤ)) (N₀ : ℤ),
                (1 + |(n : ℝ) - piProj θ (P - cubeAnchorS Z ν)|) ^ (-12 : ℝ)
            ≤ (Z / D) * ∑ _P ∈ T.filter (fun P => cubeIdxS Z P = ν), (10 : ℝ) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun P _ => int_sum_peetre_le N₀ _) (by positivity)
          _ = 10 * (Z / D) * ((T.filter (fun P => cubeIdxS Z P = ν)).card : ℝ) := by simp; ring
      refine (Finset.sum_le_sum hν_le).trans ?_
      rw [← Finset.mul_sum]
      have hcard : (∑ ν ∈ T.image (cubeIdxS Z), (T.filter (fun P => cubeIdxS Z P = ν)).card : ℕ) = T.card := by
        rw [← Finset.card_biUnion (fun ν₁ _ ν₂ _ hne =>
          Finset.disjoint_filter.mpr fun _ _ h1 h2 => hne (h1.symm.trans h2))]
        congr 1; ext P; simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter]
        exact ⟨fun ⟨_, _, hP, _⟩ => hP, fun hP => ⟨cubeIdxS Z P, ⟨P, hP, rfl⟩, hP, rfl⟩⟩
      have hcard_r : ∑ ν ∈ T.image (cubeIdxS Z), ((T.filter (fun P => cubeIdxS Z P = ν)).card : ℝ) = (T.card : ℝ) := by
        exact_mod_cast hcard
      rw [hcard_r]
    calc D⁻¹ ^ m * ∑ θ ∈ Θ, _ ≤ D⁻¹ ^ m * ∑ _θ ∈ Θ, (10 * (Z / D) * (T.card : ℝ)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hinner) (by positivity)
      _ = D⁻¹ ^ m * ((Θ.card : ℝ) * (10 * (Z / D) * (T.card : ℝ))) := by simp
      _ ≤ D⁻¹ ^ m * ((10 ^ (m + 1) * D ^ m) * (10 * (Z / D) * (T.card : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hΘ_tot (by positivity)) (by positivity)
      _ = (D⁻¹ ^ m * D ^ m) * (10 * 10 ^ (m + 1) * (Z / D) * (T.card : ℝ)) := by ring
      _ = 10 * 10 ^ (m + 1) * (Z / D) * (T.card : ℝ) := by
          rw [← mul_pow, inv_mul_cancel₀ hDpos.ne', one_pow, one_mul]
  -- Part 1 (`α_1` = integral term): bound via `ENNReal` Tonelli + `hcap_int` at scale `D / 3` + `hΘ_card`!
  have hpart1 : D⁻¹ ^ m * ∑ θ ∈ Θ, ∑ ν ∈ T.image (cubeIdxS Z), ∑ n ∈ Finset.Icc (-(N₀ : ℤ)) (N₀ : ℤ),
      (∫ v in {w : Space m | ‖w‖ < 3}, ∫ t : ℝ, (1 + |(n : ℝ) - t|) ^ (-12 : ℝ) * ‖hC θ ν v t‖) ≤
      10 * 13 ^ (m + 1) * S_L1 := by
    -- Work in `ℝ≥0∞` where Tonelli has zero integrability side-conditions!
    suffices henn : ENNReal.ofReal (D⁻¹ ^ m) * ∑ θ ∈ Θ, ∑ ν ∈ T.image (cubeIdxS Z),
        ∑ n ∈ Finset.Icc (-(N₀ : ℤ)) (N₀ : ℤ),
          ENNReal.ofReal (∫ v in {w : Space m | ‖w‖ < 3}, ∫ t : ℝ, (1 + |(n : ℝ) - t|) ^ (-12 : ℝ) * ‖hC θ ν v t‖) ≤
        ENNReal.ofReal (10 * 13 ^ (m + 1) * S_L1) by
      have hlhs_eq : ENNReal.ofReal (D⁻¹ ^ m * ∑ θ ∈ Θ, ∑ ν ∈ T.image (cubeIdxS Z),
          ∑ n ∈ Finset.Icc (-(N₀ : ℤ)) (N₀ : ℤ),
            (∫ v in {w : Space m | ‖w‖ < 3}, ∫ t : ℝ, (1 + |(n : ℝ) - t|) ^ (-12 : ℝ) * ‖hC θ ν v t‖)) =
          ENNReal.ofReal (D⁻¹ ^ m) * ∑ θ ∈ Θ, ∑ ν ∈ T.image (cubeIdxS Z),
            ∑ n ∈ Finset.Icc (-(N₀ : ℤ)) (N₀ : ℤ),
              ENNReal.ofReal (∫ v in {w : Space m | ‖w‖ < 3}, ∫ t : ℝ, (1 + |(n : ℝ) - t|) ^ (-12 : ℝ) * ‖hC θ ν v t‖) := by
        rw [ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
          setIntegral_nonneg (isOpen_lt continuous_norm continuous_const).measurableSet fun _ _ =>
            integral_nonneg fun _ => by positivity)]
        refine Finset.sum_congr rfl fun θ _ => ?_
        rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ =>
          setIntegral_nonneg (isOpen_lt continuous_norm continuous_const).measurableSet fun _ _ =>
            integral_nonneg fun _ => by positivity)]
        refine Finset.sum_congr rfl fun ν _ => ?_
        rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ =>
          setIntegral_nonneg (isOpen_lt continuous_norm continuous_const).measurableSet fun _ _ =>
            integral_nonneg fun _ => by positivity)]
      rw [← hlhs_eq] at henn
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp henn
    -- For each `θ, ν`, push `∑_n` inside `lintegral`, then change variables `v = 3 • w` (`capOmegaUS D = capOmegaUS (D/3) ∘ (3⁻¹ • ·)`)!
    have hstep_θν : ∀ θ ∈ Θ, ∀ ν ∈ T.image (cubeIdxS Z),
        ENNReal.ofReal (D⁻¹ ^ m) * ∑ n ∈ Finset.Icc (-(N₀ : ℤ)) (N₀ : ℤ),
          ENNReal.ofReal (∫ v in {w : Space m | ‖w‖ < 3}, ∫ t : ℝ, (1 + |(n : ℝ) - t|) ^ (-12 : ℝ) * ‖hC θ ν v t‖) ≤
        ENNReal.ofReal 10 *
          ∫⁻ u : Metric.sphere (0 : Space (m + 1)) 1,
            (if ‖(u : Space (m + 1)) - θ‖ ≤ 6 / D then
              ∫⁻ t : ℝ, ENNReal.ofReal ‖flatSumS (T.filter (fun P => cubeIdxS Z P = ν)) a (fun s => φ_prev s) b_prev (u, t)‖
             else 0) ∂(volume : Measure (Space (m + 1))).toSphere := by
      intro θ hθ ν _
      have hcap_cont : Continuous (capOmegaUS D (U_of θ)) := by
        obtain ⟨L, hL, _⟩ := consSpaceS_clm m
        have heq : capOmegaUS D (U_of θ) = fun w => U_of θ (L (Real.sqrt (1 - ‖w‖ ^ 2 / D ^ 2), (1 / D) • w)) :=
          funext fun w => by simp [capOmegaUS, hL]
        rw [heq]
        exact (U_of θ).continuous.comp (L.continuous.comp ((Real.continuous_sqrt.comp
          (continuous_const.sub ((continuous_norm.pow 2).div_const _))).prodMk
          (continuous_const_smul (1 / D))))
      have hh_cont : Continuous (fun p : Space m × ℝ => ‖hC θ ν p.1 p.2‖) :=
        Continuous.norm (continuous_finsetSum _ fun P hP =>
          (continuous_const.mul ((hb_cont P (Finset.mem_filter.mp hP).1).comp (hcap_cont.comp continuous_fst))).mul
            (φ_prev.continuous.comp (continuous_snd.sub (continuous_const.add
              (continuous_const.inner (hcap_cont.comp continuous_fst))))))
      have h1 : ∀ n ∈ Finset.Icc (-(N₀ : ℤ)) (N₀ : ℤ),
          ENNReal.ofReal (∫ v in {w : Space m | ‖w‖ < 3}, ∫ t : ℝ, (1 + |(n : ℝ) - t|) ^ (-12 : ℝ) * ‖hC θ ν v t‖) ≤
          ∫⁻ v in {w : Space m | ‖w‖ < 3}, ∫⁻ t : ℝ, ENNReal.ofReal ((1 + |(n : ℝ) - t|) ^ (-12 : ℝ) * ‖hC θ ν v t‖) := by
        intro n _
        refine (ofReal_integral_le_lintegral (fun _ => integral_nonneg fun _ => by positivity)).trans (lintegral_mono fun v => ?_)
        exact ofReal_integral_le_lintegral (fun _ => by positivity)
      -- Sum over `n` inside `lintegral`, use `int_sum_peetre_le` (`≤ 10`), and shift `t` by `piProj (capOmegaUS D U v) P_ν`!
      have h2 : ∑ n ∈ Finset.Icc (-(N₀ : ℤ)) (N₀ : ℤ),
          ENNReal.ofReal (∫ v in {w : Space m | ‖w‖ < 3}, ∫ t : ℝ, (1 + |(n : ℝ) - t|) ^ (-12 : ℝ) * ‖hC θ ν v t‖) ≤
          ENNReal.ofReal 10 * ∫⁻ v in {w : Space m | ‖w‖ < 3}, ∫⁻ t : ℝ,
            ENNReal.ofReal ‖∑ P ∈ T.filter (fun P => cubeIdxS Z P = ν),
              a P * b_prev P (capOmegaUS D (U_of θ) v) * φ_prev (t - piProj (capOmegaUS D (U_of θ) v) P)‖ := by
        refine (Finset.sum_le_sum h1).trans ?_
        have hsum_v : ∑ n ∈ Finset.Icc (-(N₀ : ℤ)) (N₀ : ℤ),
            ∫⁻ v in {w : Space m | ‖w‖ < 3}, ∫⁻ t : ℝ, ENNReal.ofReal ((1 + |(n : ℝ) - t|) ^ (-12 : ℝ) * ‖hC θ ν v t‖) =
            ∫⁻ v in {w : Space m | ‖w‖ < 3}, ∑ n ∈ Finset.Icc (-(N₀ : ℤ)) (N₀ : ℤ),
              ∫⁻ t : ℝ, ENNReal.ofReal ((1 + |(n : ℝ) - t|) ^ (-12 : ℝ) * ‖hC θ ν v t‖) :=
          (lintegral_finsetSum (Finset.Icc (-(N₀ : ℤ)) (N₀ : ℤ))
            (fun (n : ℤ) v => ∫⁻ t : ℝ, ENNReal.ofReal ((1 + |(n : ℝ) - t|) ^ (-12 : ℝ) * ‖hC θ ν v t‖))
            (fun n _ => ((((continuous_const.add (continuous_const.sub continuous_snd).abs).rpow_const
              (fun p => Or.inl (by change 1 + |(n : ℝ) - p.2| ≠ 0; linarith [abs_nonneg ((n : ℝ) - p.2)]))).mul hh_cont).measurable.ennreal_ofReal).lintegral_prod_right')).symm
        rw [hsum_v]
        rw [← lintegral_const_mul _ (by
          have hcont2 : Continuous (fun p : Space m × ℝ => ‖∑ P ∈ T.filter (fun P => cubeIdxS Z P = ν),
              a P * b_prev P (capOmegaUS D (U_of θ) p.1) * φ_prev (p.2 - piProj (capOmegaUS D (U_of θ) p.1) P)‖) :=
            Continuous.norm (continuous_finsetSum _ fun P hP =>
              (continuous_const.mul ((hb_cont P (Finset.mem_filter.mp hP).1).comp (hcap_cont.comp continuous_fst))).mul
                (φ_prev.continuous.comp (continuous_snd.sub (continuous_const.add
                  (continuous_const.inner (hcap_cont.comp continuous_fst))))))
          exact hcont2.measurable.ennreal_ofReal.lintegral_prod_right')]
        refine lintegral_mono fun v => ?_
        have hsum_t : ∑ n ∈ Finset.Icc (-(N₀ : ℤ)) (N₀ : ℤ),
            ∫⁻ t : ℝ, ENNReal.ofReal ((1 + |(n : ℝ) - t|) ^ (-12 : ℝ) * ‖hC θ ν v t‖) =
            ∫⁻ t : ℝ, ∑ n ∈ Finset.Icc (-(N₀ : ℤ)) (N₀ : ℤ),
              ENNReal.ofReal ((1 + |(n : ℝ) - t|) ^ (-12 : ℝ) * ‖hC θ ν v t‖) :=
          (lintegral_finsetSum (Finset.Icc (-(N₀ : ℤ)) (N₀ : ℤ))
            (fun (n : ℤ) t => ENNReal.ofReal ((1 + |(n : ℝ) - t|) ^ (-12 : ℝ) * ‖hC θ ν v t‖))
            (fun n _ => (((continuous_const.add (continuous_const.sub continuous_id).abs).rpow_const
              (fun t => Or.inl (by change 1 + |(n : ℝ) - t| ≠ 0; linarith [abs_nonneg ((n : ℝ) - t)]))).mul
              (hh_cont.comp (continuous_const.prodMk continuous_id))).measurable.ennreal_ofReal)).symm
        rw [hsum_t]
        have hshift : ∫⁻ t : ℝ, ENNReal.ofReal ‖hC θ ν v t‖ =
            ∫⁻ t : ℝ, ENNReal.ofReal ‖∑ P ∈ T.filter (fun P => cubeIdxS Z P = ν),
              a P * b_prev P (capOmegaUS D (U_of θ) v) * φ_prev (t - piProj (capOmegaUS D (U_of θ) v) P)‖ := by
          have hsh := lintegral_sub_right_eq_self (μ := (volume : Measure ℝ))
            (fun t : ℝ => ENNReal.ofReal ‖∑ P ∈ T.filter (fun P => cubeIdxS Z P = ν),
              a P * b_prev P (capOmegaUS D (U_of θ) v) * φ_prev (t - piProj (capOmegaUS D (U_of θ) v) P)‖)
            (-piProj (capOmegaUS D (U_of θ) v) (cubeAnchorS Z ν))
          rw [← hsh]
          refine lintegral_congr fun t => ?_
          congr 2; refine Finset.sum_congr rfl fun P _ => ?_
          congr 2
          unfold piProj; simp only [Prod.fst_sub, Prod.snd_sub, inner_sub_left]; ring
        rw [← hshift, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_mono fun t => ?_
        rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity), ← Finset.sum_mul,
          ← ENNReal.ofReal_mul (by norm_num)]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (int_sum_peetre_le N₀ t) (norm_nonneg _))
      -- Scaling `v = 3 • w`: `D⁻¹ ^ m * ∫_{‖v‖ < 3} g (capOmegaUS D U v) = (D / 3)⁻¹ ^ m * ∫_{‖w‖ < 1} g (capOmegaUS (D/3) U w)`!
      let g_u : Space (m + 1) → ℝ≥0∞ := fun u =>
        if ‖u - θ‖ ≤ 6 / D then
          ∫⁻ t : ℝ, ENNReal.ofReal ‖∑ P ∈ T.filter (fun P => cubeIdxS Z P = ν),
            a P * b_prev P u * φ_prev (t - piProj u P)‖
        else 0
      have hg_meas : Measurable g_u := by
        refine Measurable.ite (measurableSet_le (continuous_id.sub continuous_const).norm.measurable measurable_const) ?_ measurable_const
        have hcont_g : Continuous (fun p : Space (m + 1) × ℝ => ‖∑ P ∈ T.filter (fun P => cubeIdxS Z P = ν),
            a P * b_prev P p.1 * φ_prev (p.2 - piProj p.1 P)‖) :=
          Continuous.norm (continuous_finsetSum _ fun P hP =>
            (continuous_const.mul ((hb_cont P (Finset.mem_filter.mp hP).1).comp continuous_fst)).mul
              (φ_prev.continuous.comp (continuous_snd.sub (continuous_const.add
                (continuous_const.inner continuous_fst)))))
        exact hcont_g.measurable.ennreal_ofReal.lintegral_prod_right'
      have hg_supp : ∀ u : Space (m + 1), ‖u‖ = 1 → g_u u ≠ 0 → ‖u - θ‖ ≤ 2 / (D / 3) := by
        intro u _ hne
        dsimp only [g_u] at hne
        by_contra hnot
        have hnot' : ¬ ‖u - θ‖ ≤ 6 / D := by
          have heq : 2 / (D / 3) = 6 / D := by field_simp [hDpos.ne']; ring
          rwa [← heq]
        exact hne (ite_eq_right_iff.mpr fun h => absurd h hnot')
      have hcap_eq := hcap_int θ hθ g_u hg_meas hg_supp
      have hscale : ENNReal.ofReal (D⁻¹ ^ m) * ∫⁻ v in {w : Space m | ‖w‖ < 3},
            (∫⁻ t : ℝ, ENNReal.ofReal ‖∑ P ∈ T.filter (fun P => cubeIdxS Z P = ν),
              a P * b_prev P (capOmegaUS D (U_of θ) v) * φ_prev (t - piProj (capOmegaUS D (U_of θ) v) P)‖) ≤
          ENNReal.ofReal (1 / (D / 3) ^ m) * ∫⁻ w in {w : Space m | ‖w‖ < 3},
            g_u (capOmegaUS (D / 3) (U_of θ) w) * ENNReal.ofReal (1 / Real.sqrt (1 - ‖w‖ ^ 2 / (D / 3) ^ 2)) := by
        let f_v : Space m → ℝ≥0∞ := fun v =>
          if ‖v‖ < 3 then
            ∫⁻ t : ℝ, ENNReal.ofReal ‖∑ P ∈ T.filter (fun P => cubeIdxS Z P = ν),
              a P * b_prev P (capOmegaUS D (U_of θ) v) * φ_prev (t - piProj (capOmegaUS D (U_of θ) v) P)‖
          else 0
        have hfv_eq : ∫⁻ v in {w : Space m | ‖w‖ < 3},
            (∫⁻ t : ℝ, ENNReal.ofReal ‖∑ P ∈ T.filter (fun P => cubeIdxS Z P = ν),
              a P * b_prev P (capOmegaUS D (U_of θ) v) * φ_prev (t - piProj (capOmegaUS D (U_of θ) v) P)‖) =
            ∫⁻ v : Space m, f_v v := by
          rw [← lintegral_indicator (isOpen_lt continuous_norm continuous_const).measurableSet]
          refine lintegral_congr fun v => ?_
          by_cases hv : ‖v‖ < 3 <;> simp [Set.indicator, f_v, hv]
        rw [hfv_eq]
        have hsmul : ∫⁻ v : Space m, f_v v = ENNReal.ofReal ((3 : ℝ) ^ m) * ∫⁻ w : Space m, f_v ((3 : ℝ) • w) := by
          let L3 : Space m →L[ℝ] Space m := (3 : ℝ) • ContinuousLinearMap.id ℝ (Space m)
          have hL3_inj : Set.InjOn (fun w : Space m => (3 : ℝ) • w) Set.univ := fun x _ y _ hxy => by
            have := congrArg ((3 : ℝ)⁻¹ • ·) hxy
            simpa [smul_smul] using this
          have hL3_img : (fun w : Space m => (3 : ℝ) • w) '' Set.univ = Set.univ := by
            ext v; simp only [Set.mem_image, Set.mem_univ, true_and, iff_true]
            exact ⟨(3 : ℝ)⁻¹ • v, by rw [smul_smul]; norm_num⟩
          have hdet : |(L3 : Space m →ₗ[ℝ] Space m).det| = (3 : ℝ) ^ m := by
            have h1 : (L3 : Space m →ₗ[ℝ] Space m) = (3 : ℝ) • LinearMap.id := rfl
            rw [h1, LinearMap.det_smul, LinearMap.det_id, mul_one, finrank_euclideanSpace_fin,
              abs_of_pos (by positivity)]
          have hcov := MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul
            (μ := (volume : Measure (Space m))) MeasurableSet.univ
            (f := fun w : Space m => (3 : ℝ) • w) (f' := fun _ => L3)
            (fun w _ => (L3.hasFDerivAt).hasFDerivWithinAt) hL3_inj f_v
          rw [hL3_img, Measure.restrict_univ] at hcov
          rw [hcov]
          simp_rw [hdet]
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        rw [hsmul, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
        have hpow_eq : D⁻¹ ^ m * (3 : ℝ) ^ m = 1 / (D / 3) ^ m := by
          rw [← mul_pow, one_div, ← inv_pow]; congr 1; field_simp [hDpos.ne']
        rw [hpow_eq]
        refine mul_le_mul_right ?_ _
        conv_rhs => rw [← lintegral_indicator (isOpen_lt continuous_norm continuous_const).measurableSet]
        refine lintegral_mono fun w => ?_
        by_cases hw : ‖w‖ < 1
        · have hw3 : ‖(3 : ℝ) • w‖ < 3 := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]; linarith
          have hw_in : w ∈ {w : Space m | ‖w‖ < 3} := by show ‖w‖ < 3; linarith
          rw [Set.indicator_of_mem hw_in]
          dsimp only [f_v]; rw [ite_eq_left_iff.mpr (fun h => absurd hw3 h)]
          have hcap_same : capOmegaUS D (U_of θ) ((3 : ℝ) • w) = capOmegaUS (D / 3) (U_of θ) w := by
            unfold capOmegaUS; congr 2; congr 1
            · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
              congr 1; field_simp [hDpos.ne']
            · rw [smul_smul]; congr 1; field_simp [hDpos.ne']
          rw [hcap_same]
          have hdist_le : ‖capOmegaUS (D / 3) (U_of θ) w - θ‖ ≤ 6 / D := by
            have h1 : capOmegaUS (D / 3) (U_of θ) w - θ =
                U_of θ (consSpaceS m (Real.sqrt (1 - ‖w‖ ^ 2 / (D / 3) ^ 2) - 1, (1 / (D / 3)) • w)) := by
              dsimp only [capOmegaUS]
              have he0 : consSpaceS m (1, (0 : Space m)) = EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ) := by
                ext i; refine Fin.cases ?_ ?_ i <;> simp [consSpaceS]
              have hθ_eq : θ = U_of θ (consSpaceS m (1, (0 : Space m))) := by rw [he0, hU θ hθ]
              conv_lhs => arg 2; rw [hθ_eq]
              rw [← map_sub]
              congr 1; ext i; refine Fin.cases ?_ ?_ i <;> simp [consSpaceS]
            rw [h1, (U_of θ).norm_map]
            have hsq : ‖consSpaceS m (Real.sqrt (1 - ‖w‖ ^ 2 / (D / 3) ^ 2) - 1, (1 / (D / 3)) • w)‖ ^ 2 ≤ (6 / D) ^ 2 := by
              have hnsq : ‖consSpaceS m (Real.sqrt (1 - ‖w‖ ^ 2 / (D / 3) ^ 2) - 1, (1 / (D / 3)) • w)‖ ^ 2 =
                  (Real.sqrt (1 - ‖w‖ ^ 2 / (D / 3) ^ 2) - 1) ^ 2 + ‖(1 / (D / 3)) • w‖ ^ 2 := by
                rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
                simp only [consSpaceS, Fin.cons_zero, Fin.cons_succ, Real.norm_eq_abs, sq_abs]
                congr 1; rw [EuclideanSpace.norm_sq_eq]; simp_rw [Real.norm_eq_abs, sq_abs]
              rw [hnsq, norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hD3_pos),
                mul_pow, one_div, inv_pow, inv_mul_eq_div]
              have hs0 : 0 ≤ 1 - ‖w‖ ^ 2 / (D / 3) ^ 2 := by
                have : ‖w‖ ^ 2 / (D / 3) ^ 2 ≤ 1 := by rw [div_le_one (pow_pos hD3_pos 2)]; nlinarith [norm_nonneg w]
                linarith
              have hsr0 : 0 ≤ Real.sqrt (1 - ‖w‖ ^ 2 / (D / 3) ^ 2) := Real.sqrt_nonneg _
              have hsr1 : Real.sqrt (1 - ‖w‖ ^ 2 / (D / 3) ^ 2) ≤ 1 :=
                Real.sqrt_le_one.mpr (by linarith [div_nonneg (sq_nonneg ‖w‖) (sq_nonneg (D / 3))])
              have hsq_r : Real.sqrt (1 - ‖w‖ ^ 2 / (D / 3) ^ 2) ^ 2 = 1 - ‖w‖ ^ 2 / (D / 3) ^ 2 := Real.sq_sqrt hs0
              have hfac : (1 - Real.sqrt (1 - ‖w‖ ^ 2 / (D / 3) ^ 2)) * (1 + Real.sqrt (1 - ‖w‖ ^ 2 / (D / 3) ^ 2)) =
                  ‖w‖ ^ 2 / (D / 3) ^ 2 := by nlinarith
              have hsub_le : (Real.sqrt (1 - ‖w‖ ^ 2 / (D / 3) ^ 2) - 1) ^ 2 ≤ ‖w‖ ^ 2 / (D / 3) ^ 2 := by nlinarith
              have h6 : (6 / D) ^ 2 = 4 / (D / 3) ^ 2 := by field_simp [hDpos.ne']; ring
              rw [h6]
              have hw1 : ‖w‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg w]
              have hdiv : ‖w‖ ^ 2 / (D / 3) ^ 2 ≤ 1 / (D / 3) ^ 2 := div_le_div_of_nonneg_right hw1 (sq_nonneg _)
              have h4 : 2 * (1 / (D / 3) ^ 2) ≤ 4 / (D / 3) ^ 2 := by
                have hnn : 0 ≤ 1 / (D / 3) ^ 2 := by positivity
                linarith [show 4 / (D / 3) ^ 2 = 4 * (1 / (D / 3) ^ 2) by ring]
              linarith
            exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
          have hjac : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (1 / Real.sqrt (1 - ‖w‖ ^ 2 / (D / 3) ^ 2)) := by
            rw [← ENNReal.ofReal_one]
            refine ENNReal.ofReal_le_ofReal ?_
            have hpos : 0 < Real.sqrt (1 - ‖w‖ ^ 2 / (D / 3) ^ 2) :=
              Real.sqrt_pos.mpr (by
                have : ‖w‖ ^ 2 / (D / 3) ^ 2 < 1 := by rw [div_lt_one (pow_pos hD3_pos 2)]; nlinarith [norm_nonneg w]
                linarith)
            have hle1 : Real.sqrt (1 - ‖w‖ ^ 2 / (D / 3) ^ 2) ≤ 1 :=
              Real.sqrt_le_one.mpr (by linarith [div_nonneg (sq_nonneg ‖w‖) (sq_nonneg (D / 3))])
            exact (one_le_div hpos).mpr hle1
          dsimp only [g_u]; rw [ite_eq_left_iff.mpr (fun h => absurd hdist_le h)]
          calc _ = (∫⁻ t : ℝ, _) * 1 := (mul_one _).symm
            _ ≤ _ := by gcongr
        · have hw3 : ¬ ‖(3 : ℝ) • w‖ < 3 := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]; linarith
          dsimp only [f_v]; rw [ite_eq_right_iff.mpr (fun h => absurd h hw3)]; exact bot_le
      calc ENNReal.ofReal (D⁻¹ ^ m) * ∑ n ∈ Finset.Icc (-(N₀ : ℤ)) (N₀ : ℤ), _
          ≤ ENNReal.ofReal (D⁻¹ ^ m) * (ENNReal.ofReal 10 * _) := mul_le_mul_right h2 _
        _ = ENNReal.ofReal 10 * (ENNReal.ofReal (D⁻¹ ^ m) * _) := by ring
        _ ≤ ENNReal.ofReal 10 * (ENNReal.ofReal (1 / (D / 3) ^ m) * _) := mul_le_mul_right hscale _
        _ = ENNReal.ofReal 10 * ∫⁻ u : Metric.sphere (0 : Space (m + 1)) 1, g_u (u : Space (m + 1))
              ∂(volume : Measure (Space (m + 1))).toSphere := by rw [hcap_eq]
        _ = _ := rfl
    -- Sum `hstep_θν` over `θ ∈ Θ` and `ν ∈ T.image (cubeIdxS Z)`, then use `hΘ_card` (`≤ 13^{m+1}`) and `hL1`!
    calc ENNReal.ofReal (D⁻¹ ^ m) * ∑ θ ∈ Θ, ∑ ν ∈ T.image (cubeIdxS Z), ∑ n ∈ Finset.Icc (-(N₀ : ℤ)) (N₀ : ℤ), _
        = ∑ θ ∈ Θ, ∑ ν ∈ T.image (cubeIdxS Z), ENNReal.ofReal (D⁻¹ ^ m) * ∑ n ∈ Finset.Icc (-(N₀ : ℤ)) (N₀ : ℤ), _ := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun θ _ => Finset.mul_sum _ _ _
      _ ≤ ∑ θ ∈ Θ, ∑ ν ∈ T.image (cubeIdxS Z), ENNReal.ofReal 10 *
            ∫⁻ u : Metric.sphere (0 : Space (m + 1)) 1,
              (if ‖(u : Space (m + 1)) - θ‖ ≤ 6 / D then
                ∫⁻ t : ℝ, ENNReal.ofReal ‖flatSumS (T.filter (fun P => cubeIdxS Z P = ν)) a (fun s => φ_prev s) b_prev (u, t)‖
               else 0) ∂(volume : Measure (Space (m + 1))).toSphere :=
          Finset.sum_le_sum fun θ hθ => Finset.sum_le_sum fun ν hν => hstep_θν θ hθ ν hν
      _ = ENNReal.ofReal 10 * ∑ ν ∈ T.image (cubeIdxS Z), ∑ θ ∈ Θ,
            ∫⁻ u : Metric.sphere (0 : Space (m + 1)) 1,
              (if ‖(u : Space (m + 1)) - θ‖ ≤ 6 / D then
                ∫⁻ t : ℝ, ENNReal.ofReal ‖flatSumS (T.filter (fun P => cubeIdxS Z P = ν)) a (fun s => φ_prev s) b_prev (u, t)‖
               else 0) ∂(volume : Measure (Space (m + 1))).toSphere := by
          rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun ν _ => (Finset.mul_sum _ _ _).symm
      _ ≤ ENNReal.ofReal 10 * ∑ ν ∈ T.image (cubeIdxS Z), ENNReal.ofReal (13 ^ (m + 1) : ℝ) *
            ∫⁻ z, ENNReal.ofReal ‖flatSumS (T.filter (fun P => cubeIdxS Z P = ν)) a (fun s => φ_prev s) b_prev z‖
              ∂((volume : Measure (Space (m + 1))).toSphere.prod volume) := by
          gcongr with ν _
          have hmeas_int : ∀ θ ∈ Θ, Measurable (fun u : Metric.sphere (0 : Space (m + 1)) 1 =>
              if ‖(u : Space (m + 1)) - θ‖ ≤ 6 / D then
                ∫⁻ t : ℝ, ENNReal.ofReal ‖flatSumS (T.filter (fun P => cubeIdxS Z P = ν)) a (fun s => φ_prev s) b_prev (u, t)‖
              else 0) := by
            intro θ _
            refine Measurable.ite (measurableSet_le (continuous_subtype_val.sub continuous_const).norm.measurable measurable_const) ?_ measurable_const
            have hcont_f : Continuous (fun z : Metric.sphere (0 : Space (m + 1)) 1 × ℝ =>
                ‖flatSumS (T.filter (fun P => cubeIdxS Z P = ν)) a (fun s => φ_prev s) b_prev z‖) :=
              Continuous.norm (continuous_finsetSum _ fun P hP =>
                (continuous_const.mul ((hb_cont P (Finset.mem_filter.mp hP).1).comp (continuous_subtype_val.comp continuous_fst))).mul
                  (φ_prev.continuous.comp (continuous_snd.sub (continuous_const.add
                    (continuous_const.inner (continuous_subtype_val.comp continuous_fst))))))
            exact hcont_f.measurable.ennreal_ofReal.lintegral_prod_right'
          rw [← lintegral_finsetSum _ _ hmeas_int]
          have hprod_eq : ∫⁻ z, ENNReal.ofReal ‖flatSumS (T.filter (fun P => cubeIdxS Z P = ν)) a (fun s => φ_prev s) b_prev z‖
                ∂((volume : Measure (Space (m + 1))).toSphere.prod volume) =
              ∫⁻ u : Metric.sphere (0 : Space (m + 1)) 1,
                (∫⁻ t : ℝ, ENNReal.ofReal ‖flatSumS (T.filter (fun P => cubeIdxS Z P = ν)) a (fun s => φ_prev s) b_prev (u, t)‖)
                ∂(volume : Measure (Space (m + 1))).toSphere := by
            have hcont_f : Continuous (fun z : Metric.sphere (0 : Space (m + 1)) 1 × ℝ =>
                ‖flatSumS (T.filter (fun P => cubeIdxS Z P = ν)) a (fun s => φ_prev s) b_prev z‖) :=
              Continuous.norm (continuous_finsetSum _ fun P hP =>
                (continuous_const.mul ((hb_cont P (Finset.mem_filter.mp hP).1).comp (continuous_subtype_val.comp continuous_fst))).mul
                  (φ_prev.continuous.comp (continuous_snd.sub (continuous_const.add
                    (continuous_const.inner (continuous_subtype_val.comp continuous_fst))))))
            exact lintegral_prod _ hcont_f.measurable.ennreal_ofReal.aemeasurable
          rw [hprod_eq, ← lintegral_const_mul _ (by
            have hcont_f : Continuous (fun z : Metric.sphere (0 : Space (m + 1)) 1 × ℝ =>
                ‖flatSumS (T.filter (fun P => cubeIdxS Z P = ν)) a (fun s => φ_prev s) b_prev z‖) :=
              Continuous.norm (continuous_finsetSum _ fun P hP =>
                (continuous_const.mul ((hb_cont P (Finset.mem_filter.mp hP).1).comp (continuous_subtype_val.comp continuous_fst))).mul
                  (φ_prev.continuous.comp (continuous_snd.sub (continuous_const.add
                    (continuous_const.inner (continuous_subtype_val.comp continuous_fst))))))
            exact hcont_f.measurable.ennreal_ofReal.lintegral_prod_right')]
          refine lintegral_mono fun u => ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          gcongr
          have hcard : ((Θ.filter (fun θ => ‖(u : Space (m + 1)) - θ‖ ≤ 6 / D)).card : ℝ≥0∞) ≤
              ENNReal.ofReal (13 ^ (m + 1) : ℝ) := by
            have h1 : ((Θ.filter (fun θ => ‖(u : Space (m + 1)) - θ‖ ≤ 6 / D)).card : ℝ) ≤ (13 ^ (m + 1) : ℝ) := by
              exact_mod_cast hΘ_card (u : Space (m + 1))
            rw [← ENNReal.ofReal_natCast]
            exact ENNReal.ofReal_le_ofReal h1
          exact hcard
      _ = ENNReal.ofReal (10 * 13 ^ (m + 1)) * ∑ ν ∈ T.image (cubeIdxS Z),
            ∫⁻ z, ENNReal.ofReal ‖flatSumS (T.filter (fun P => cubeIdxS Z P = ν)) a (fun s => φ_prev s) b_prev z‖
              ∂((volume : Measure (Space (m + 1))).toSphere.prod volume) := by
          rw [← Finset.mul_sum, ← mul_assoc, ← ENNReal.ofReal_mul (by norm_num)]
      _ ≤ ENNReal.ofReal (10 * 13 ^ (m + 1)) * ENNReal.ofReal S_L1 := mul_le_mul_right hL1 _
      _ = ENNReal.ofReal (10 * 13 ^ (m + 1) * S_L1) := (ENNReal.ofReal_mul (by positivity)).symm
  -- Combine Part 1 + Part 2!
  have hsplit : ∑ θ ∈ Θ, ∑ ν ∈ T.image (cubeIdxS Z), ∑ n ∈ Finset.Icc (-(N₀ : ℤ)) (N₀ : ℤ), α θ ν n =
      (∑ θ ∈ Θ, ∑ ν ∈ T.image (cubeIdxS Z), ∑ n ∈ Finset.Icc (-(N₀ : ℤ)) (N₀ : ℤ),
        (∫ v in {w : Space m | ‖w‖ < 3}, ∫ t : ℝ, (1 + |(n : ℝ) - t|) ^ (-12 : ℝ) * ‖hC θ ν v t‖)) +
      (∑ θ ∈ Θ, ∑ ν ∈ T.image (cubeIdxS Z), ∑ n ∈ Finset.Icc (-(N₀ : ℤ)) (N₀ : ℤ),
        ((Z / D) * ∑ P ∈ T.filter (fun P => cubeIdxS Z P = ν),
          (1 + |(n : ℝ) - piProj θ (P - cubeAnchorS Z ν)|) ^ (-12 : ℝ))) := by
    simp_rw [α, Finset.sum_add_distrib]
  rw [hsplit, mul_add]
  exact add_le_add hpart1 hpart2

end

end Step1HD
end

section
open Finset MeasureTheory Set Classical Filter FourierTransform ZeroLossLocalSmoothing ZeroLossLocalSmoothing.Proofs
open scoped ENNReal ContDiff RealInnerProductSpace FourierTransform SchwartzMap

namespace Step2HD

noncomputable section

private def cubeIdx2 {d : ℕ} (X : ℝ) (P : Param d) : (Fin d → ℤ) × ℤ :=
  (fun i => ⌊P.1 i / X⌋, ⌊P.2 / X⌋)

private def chartL2 {d : ℕ} (D : ℝ) (θ : Space d) (P : Param d) : Param d :=
  ((1 / D) • orthProj θ P.1 + ((1 / D ^ (2 : ℕ)) * inner ℝ P.1 θ) • θ, piProj θ P)

private def chartLInv2 {d : ℕ} (D : ℝ) (θ : Space d) (Q : Param d) : Param d :=
  (D • orthProj θ Q.1 + (D ^ (2 : ℕ) * inner ℝ Q.1 θ) • θ,
   Q.2 - D ^ (2 : ℕ) * inner ℝ Q.1 θ)

private def euclidNorm2 {d : ℕ} (P : Param d) : ℝ :=
  Real.sqrt (‖P.1‖ ^ 2 + P.2 ^ 2)

private def flatSum2 {d : ℕ} (S : Finset (Param d)) (a : Param d → ℂ)
    (φ : ℝ → ℂ) (b : Param d → Space d → ℂ)
    (z : Metric.sphere (0 : Space d) 1 × ℝ) : ℂ :=
  ∑ P ∈ S, a P * b P (z.1 : Space d) * φ (z.2 - piProj (z.1 : Space d) P)

/-! ### 1. Basic `chartL2` & `euclidNorm2` Geometry Lemmas -/

private lemma norm_le_euclidNorm2 {d : ℕ} (P : Param d) : ‖P‖ ≤ euclidNorm2 P := by
  unfold euclidNorm2
  rw [Prod.norm_def]
  refine max_le ?_ ?_
  · exact (Real.le_sqrt (norm_nonneg P.1) (by positivity)).mpr (by nlinarith [sq_nonneg P.2])
  · rw [Real.norm_eq_abs]
    exact (Real.le_sqrt (abs_nonneg P.2) (by positivity)).mpr (by rw [sq_abs]; nlinarith [sq_nonneg ‖P.1‖])

private lemma euclidNorm2_le_two_norm {d : ℕ} (P : Param d) : euclidNorm2 P ≤ 2 * ‖P‖ := by
  unfold euclidNorm2
  refine (Real.sqrt_le_left (by positivity)).mpr ?_
  have h1 : ‖P.1‖ ≤ ‖P‖ := norm_fst_le P
  have h2 : |P.2| ≤ ‖P‖ := by simpa [Real.norm_eq_abs] using norm_snd_le P
  have hsq1 : ‖P.1‖ ^ 2 ≤ ‖P‖ ^ 2 := sq_le_sq' (by linarith [norm_nonneg P.1]) h1
  have hsq2 : P.2 ^ 2 ≤ ‖P‖ ^ 2 := by rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg P.2]) h2
  nlinarith [norm_nonneg P]

private lemma euclidNorm2_neg {d : ℕ} (P : Param d) : euclidNorm2 (-P) = euclidNorm2 P := by
  unfold euclidNorm2
  rw [show (-P).1 = -P.1 from rfl, show (-P).2 = -P.2 from rfl, norm_neg, neg_sq]

private lemma euclidNorm2_add_le {d : ℕ} (P Q : Param d) :
    euclidNorm2 (P + Q) ≤ euclidNorm2 P + euclidNorm2 Q := by
  unfold euclidNorm2
  have h1 : ‖P.1 + Q.1‖ ≤ ‖P.1‖ + ‖Q.1‖ := norm_add_le _ _
  have h2 : |P.2 + Q.2| ≤ |P.2| + |Q.2| := abs_add_le _ _
  have hcs : ‖P.1‖ * ‖Q.1‖ + |P.2| * |Q.2| ≤
      Real.sqrt (‖P.1‖ ^ 2 + P.2 ^ 2) * Real.sqrt (‖Q.1‖ ^ 2 + Q.2 ^ 2) := by
    have hsq : (‖P.1‖ * ‖Q.1‖ + |P.2| * |Q.2|) ^ 2 ≤ (‖P.1‖ ^ 2 + P.2 ^ 2) * (‖Q.1‖ ^ 2 + Q.2 ^ 2) := by
      have hp : |P.2| ^ 2 = P.2 ^ 2 := sq_abs P.2
      have hq : |Q.2| ^ 2 = Q.2 ^ 2 := sq_abs Q.2
      nlinarith [sq_nonneg (‖P.1‖ * |Q.2| - |P.2| * ‖Q.1‖), hp, hq]
    have hmul : Real.sqrt (‖P.1‖ ^ 2 + P.2 ^ 2) * Real.sqrt (‖Q.1‖ ^ 2 + Q.2 ^ 2) =
        Real.sqrt ((‖P.1‖ ^ 2 + P.2 ^ 2) * (‖Q.1‖ ^ 2 + Q.2 ^ 2)) :=
      (Real.sqrt_mul (by positivity) _).symm
    rw [hmul]
    exact (Real.le_sqrt (by positivity) (by positivity)).mpr hsq
  have hsq : ‖(P + Q).1‖ ^ 2 + (P + Q).2 ^ 2 ≤
      (Real.sqrt (‖P.1‖ ^ 2 + P.2 ^ 2) + Real.sqrt (‖Q.1‖ ^ 2 + Q.2 ^ 2)) ^ 2 := by
    have ha : ‖P.1 + Q.1‖ ^ 2 ≤ (‖P.1‖ + ‖Q.1‖) ^ 2 := sq_le_sq' (by linarith [norm_nonneg (P.1 + Q.1)]) h1
    have hb : (P.2 + Q.2) ^ 2 ≤ (|P.2| + |Q.2|) ^ 2 := by
      rw [← sq_abs (P.2 + Q.2)]; exact sq_le_sq' (by linarith [abs_nonneg (P.2 + Q.2)]) h2
    have hs1 : Real.sqrt (‖P.1‖ ^ 2 + P.2 ^ 2) ^ 2 = ‖P.1‖ ^ 2 + P.2 ^ 2 := Real.sq_sqrt (by positivity)
    have hs2 : Real.sqrt (‖Q.1‖ ^ 2 + Q.2 ^ 2) ^ 2 = ‖Q.1‖ ^ 2 + Q.2 ^ 2 := Real.sq_sqrt (by positivity)
    have hp : |P.2| ^ 2 = P.2 ^ 2 := sq_abs P.2
    have hq : |Q.2| ^ 2 = Q.2 ^ 2 := sq_abs Q.2
    change ‖P.1 + Q.1‖ ^ 2 + (P.2 + Q.2) ^ 2 ≤ _
    nlinarith
  exact (Real.sqrt_le_left (by positivity)).mpr hsq

private lemma chartL2_sub {d : ℕ} (D : ℝ) (θ : Space d) (P Q : Param d) :
    chartL2 D θ (P - Q) = chartL2 D θ P - chartL2 D θ Q := by
  refine Prod.ext ?_ ?_
  · simp only [chartL2, Prod.fst_sub]
    have horth : orthProj θ (P.1 - Q.1) = orthProj θ P.1 - orthProj θ Q.1 := by
      unfold orthProj; rw [inner_sub_left, sub_smul]; abel
    rw [horth, smul_sub, inner_sub_left, mul_sub, sub_smul]; abel
  · simp only [chartL2, Prod.snd_sub]; unfold piProj
    rw [Prod.fst_sub, Prod.snd_sub, inner_sub_left]; ring

private lemma chartLInv2_chartL2 {d : ℕ} {D : ℝ} (hD : D ≠ 0) {θ : Space d}
    (hθ : θ ∈ unitSphere d) (P : Param d) :
    chartLInv2 D θ (chartL2 D θ P) = P := by
  have hθn : ‖θ‖ = 1 := by rwa [unitSphere, Metric.mem_sphere, dist_zero_right] at hθ
  have hsq : inner ℝ θ θ = 1 := by rw [real_inner_self_eq_norm_sq, hθn, one_pow]
  have horth_in : ∀ y : Space d, inner ℝ (orthProj θ y) θ = 0 := fun y => by
    unfold orthProj; rw [inner_sub_left, real_inner_smul_left, hsq, mul_one, sub_self]
  set w : Space d := (chartL2 D θ P).1
  have hw_in : inner ℝ w θ = (1 / D ^ (2 : ℕ)) * inner ℝ P.1 θ := by
    dsimp only [w, chartL2]
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, horth_in, hsq, mul_zero, zero_add, mul_one]
  have hw_mul : D ^ (2 : ℕ) * inner ℝ w θ = inner ℝ P.1 θ := by rw [hw_in]; field_simp [hD]
  have hw_orth : D • orthProj θ w = orthProj θ P.1 := by
    have h1 : orthProj θ w = (1 / D) • orthProj θ P.1 := by
      conv_lhs => unfold orthProj
      rw [hw_in]; dsimp only [w, chartL2]; rw [add_sub_cancel_right]
    rw [h1, smul_smul, show D * (1 / D) = 1 by field_simp [hD], one_smul]
  refine Prod.ext ?_ ?_
  · dsimp only [chartLInv2]
    rw [show (chartL2 D θ P).1 = w from rfl, hw_orth, hw_mul, orthProj, sub_add_cancel]
  · dsimp only [chartLInv2]
    rw [show (chartL2 D θ P).1 = w from rfl, show (chartL2 D θ P).2 = piProj θ P from rfl,
      hw_mul, piProj, add_sub_cancel_right]

/-- Inverse-chart norm and phase bounds for `Q = chartL2 D θ Δ`:
1. `‖Δ‖ ≤ 3 * D^2 * euclidNorm2 Q` (for `10 ≤ D`),
2. `|piProj u Δ| ≤ 7 * euclidNorm2 Q` whenever `‖u‖ = 1` and `‖u - θ‖ ≤ 2 / D`! -/
private lemma chartL2_inv_and_phase_bounds {d : ℕ} {D : ℝ} (hD : 10 ≤ D)
    {θ : Space d} (hθ : θ ∈ unitSphere d) (Δ : Param d) :
    let Q := chartL2 D θ Δ
    ‖Δ‖ ≤ 3 * D ^ 2 * euclidNorm2 Q ∧
    ∀ u : Space d, ‖u‖ = 1 → ‖u - θ‖ ≤ 2 / D → |piProj u Δ| ≤ 7 * euclidNorm2 Q := by
  intro Q
  have hDpos : 0 < D := by linarith
  have hθn : ‖θ‖ = 1 := by rwa [unitSphere, Metric.mem_sphere, dist_zero_right] at hθ
  have hΔ : Δ = chartLInv2 D θ Q := (chartLInv2_chartL2 hDpos.ne' hθ Δ).symm
  have hQ1 : ‖Q.1‖ ≤ euclidNorm2 Q := (norm_fst_le Q).trans (norm_le_euclidNorm2 Q)
  have hQ2 : |Q.2| ≤ euclidNorm2 Q := by simpa [Real.norm_eq_abs] using (norm_snd_le Q).trans (norm_le_euclidNorm2 Q)
  have horth_le : ‖orthProj θ Q.1‖ ≤ 2 * ‖Q.1‖ := by
    unfold orthProj
    calc ‖Q.1 - inner ℝ Q.1 θ • θ‖ ≤ ‖Q.1‖ + ‖inner ℝ Q.1 θ • θ‖ := norm_sub_le _ _
      _ ≤ ‖Q.1‖ + ‖Q.1‖ * ‖θ‖ * ‖θ‖ := by
          rw [norm_smul, Real.norm_eq_abs]; gcongr; exact abs_real_inner_le_norm _ _
      _ = 2 * ‖Q.1‖ := by rw [hθn]; ring
  have hin_le : |inner ℝ Q.1 θ| ≤ ‖Q.1‖ := by simpa [hθn] using abs_real_inner_le_norm Q.1 θ
  constructor
  · rw [hΔ, Prod.norm_def]
    refine max_le ?_ ?_
    · dsimp only [chartLInv2]
      have hD_le_sq : D ≤ D ^ 2 := by nlinarith
      calc ‖D • orthProj θ Q.1 + (D ^ (2 : ℕ) * inner ℝ Q.1 θ) • θ‖
          ≤ ‖D • orthProj θ Q.1‖ + ‖(D ^ (2 : ℕ) * inner ℝ Q.1 θ) • θ‖ := norm_add_le _ _
        _ = D * ‖orthProj θ Q.1‖ + D ^ 2 * |inner ℝ Q.1 θ| := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hDpos, Real.norm_eq_abs, abs_mul,
              abs_of_pos (pow_pos hDpos 2), hθn, mul_one]
        _ ≤ D * (2 * ‖Q.1‖) + D ^ 2 * ‖Q.1‖ := add_le_add (mul_le_mul_of_nonneg_left horth_le hDpos.le)
            (mul_le_mul_of_nonneg_left hin_le (sq_nonneg D))
        _ ≤ 3 * D ^ 2 * euclidNorm2 Q := by nlinarith [norm_nonneg Q.1]
    · dsimp only [chartLInv2]; rw [Real.norm_eq_abs]
      have h1_le_sq : 1 ≤ D ^ 2 := by nlinarith
      calc |Q.2 - D ^ (2 : ℕ) * inner ℝ Q.1 θ|
          ≤ |Q.2| + D ^ 2 * |inner ℝ Q.1 θ| := by
            refine (abs_sub _ _).trans ?_
            rw [abs_mul, abs_of_pos (pow_pos hDpos 2)]
        _ ≤ euclidNorm2 Q + D ^ 2 * ‖Q.1‖ := add_le_add hQ2 (mul_le_mul_of_nonneg_left hin_le (sq_nonneg D))
        _ ≤ 3 * D ^ 2 * euclidNorm2 Q := by nlinarith [norm_nonneg Q.1, Real.sqrt_nonneg (‖Q.1‖ ^ 2 + Q.2 ^ 2)]
  · intro u hu huth
    have horth_θ : inner ℝ (orthProj θ Q.1) θ = 0 := by
      unfold orthProj; rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hθn, one_pow, mul_one, sub_self]
    have h1sub : 1 - inner ℝ θ u = ‖u - θ‖ ^ 2 / 2 := by
      have hsq : ‖u - θ‖ ^ 2 = ‖u‖ ^ 2 - 2 * inner ℝ u θ + ‖θ‖ ^ 2 := norm_sub_sq_real u θ
      rw [hu, hθn, one_pow] at hsq
      have hcomm : inner ℝ u θ = inner ℝ θ u := real_inner_comm θ u
      linarith
    have h1sub_le : |1 - inner ℝ θ u| ≤ 2 / D ^ 2 := by
      rw [h1sub, abs_of_nonneg (by positivity)]
      have hsq : ‖u - θ‖ ^ 2 ≤ (2 / D) ^ 2 := sq_le_sq' (by linarith [norm_nonneg (u - θ)]) huth
      have : (2 / D) ^ 2 / 2 = 2 / D ^ 2 := by ring
      linarith
    have hpi_eq : piProj u Δ = Q.2 + D * inner ℝ (orthProj θ Q.1) (u - θ) -
        D ^ 2 * inner ℝ Q.1 θ * (1 - inner ℝ θ u) := by
      rw [hΔ]; unfold piProj chartLInv2
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, inner_sub_right, horth_θ, sub_zero]
      ring
    rw [hpi_eq]
    calc |Q.2 + D * inner ℝ (orthProj θ Q.1) (u - θ) - D ^ 2 * inner ℝ Q.1 θ * (1 - inner ℝ θ u)|
        ≤ |Q.2 + D * inner ℝ (orthProj θ Q.1) (u - θ)| + |D ^ 2 * inner ℝ Q.1 θ * (1 - inner ℝ θ u)| := abs_sub _ _
      _ ≤ |Q.2| + D * |inner ℝ (orthProj θ Q.1) (u - θ)| + D ^ 2 * |inner ℝ Q.1 θ| * |1 - inner ℝ θ u| := by
          have h1' : |Q.2 + D * inner ℝ (orthProj θ Q.1) (u - θ)| ≤ |Q.2| + D * |inner ℝ (orthProj θ Q.1) (u - θ)| := by
            refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_of_pos hDpos]
          have h2' : |D ^ 2 * inner ℝ Q.1 θ * (1 - inner ℝ θ u)| = D ^ 2 * |inner ℝ Q.1 θ| * |1 - inner ℝ θ u| := by
            rw [abs_mul, abs_mul, abs_of_pos (pow_pos hDpos 2)]
          linarith
      _ ≤ euclidNorm2 Q + D * (2 * ‖Q.1‖ * (2 / D)) + D ^ 2 * ‖Q.1‖ * (2 / D ^ 2) := by
          refine add_le_add (add_le_add hQ2 ?_) ?_
          · refine mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans ?_) hDpos.le
            exact mul_le_mul horth_le huth (norm_nonneg _) (by positivity)
          · exact mul_le_mul (mul_le_mul_of_nonneg_left hin_le (sq_nonneg D)) h1sub_le (abs_nonneg _) (by positivity)
      _ = euclidNorm2 Q + 6 * ‖Q.1‖ := by field_simp [hDpos.ne']; ring
      _ ≤ 7 * euclidNorm2 Q := by linarith

/-! ### 2. Neighboring Lattice Cube Counting (`3 ^ (d + 1)`) -/

private def closeCube {d : ℕ} (ν μ : (Fin d → ℤ) × ℤ) : Prop :=
  (∀ i : Fin d, |ν.1 i - μ.1 i| ≤ 1) ∧ |ν.2 - μ.2| ≤ 1

private lemma closeCube_of_norm_le {d : ℕ} {Z : ℝ} (hZ : 0 < Z) {P Q : Param d}
    (hPQ : ‖P - Q‖ ≤ Z) : closeCube (cubeIdx2 Z P) (cubeIdx2 Z Q) := by
  have h1d : ∀ a b : ℝ, |a - b| ≤ Z → |⌊a / Z⌋ - ⌊b / Z⌋| ≤ 1 := by
    intro a b hab
    have hfa : (⌊a / Z⌋ : ℝ) ≤ a / Z := Int.floor_le _
    have hfa' : a / Z < (⌊a / Z⌋ : ℝ) + 1 := Int.lt_floor_add_one _
    have hfb : (⌊b / Z⌋ : ℝ) ≤ b / Z := Int.floor_le _
    have hfb' : b / Z < (⌊b / Z⌋ : ℝ) + 1 := Int.lt_floor_add_one _
    have hdiv : |a / Z - b / Z| ≤ 1 := by
      rw [← sub_div, abs_div, abs_of_pos hZ, div_le_one hZ]; exact hab
    have hlo : (⌊a / Z⌋ : ℝ) - (⌊b / Z⌋ : ℝ) < 2 := by
      have := (abs_le.mp hdiv).2; linarith
    have hhi : -2 < (⌊a / Z⌋ : ℝ) - (⌊b / Z⌋ : ℝ) := by
      have := (abs_le.mp hdiv).1; linarith
    have hlo_z : ⌊a / Z⌋ - ⌊b / Z⌋ < 2 := by exact_mod_cast hlo
    have hhi_z : -2 < ⌊a / Z⌋ - ⌊b / Z⌋ := by exact_mod_cast hhi
    rw [abs_le]; omega
  refine ⟨fun i => h1d (P.1 i) (Q.1 i) ?_, h1d P.2 Q.2 ?_⟩
  · have h1 : |P.1 i - Q.1 i| ≤ ‖(P - Q).1‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (P - Q).1 i
    exact h1.trans ((norm_fst_le (P - Q)).trans hPQ)
  · have h2 : |P.2 - Q.2| ≤ ‖P - Q‖ := by simpa [Real.norm_eq_abs] using norm_snd_le (P - Q)
    exact h2.trans hPQ

private lemma card_closeCube_filter_le {d : ℕ} (S : Finset ((Fin d → ℤ) × ℤ)) (μ : (Fin d → ℤ) × ℤ) :
    (S.filter (fun ν => closeCube ν μ)).card ≤ 3 ^ (d + 1) := by
  let box : Finset ((Fin d → ℤ) × ℤ) :=
    (Fintype.piFinset fun i : Fin d => Finset.Icc (μ.1 i - 1) (μ.1 i + 1)) ×ˢ
    Finset.Icc (μ.2 - 1) (μ.2 + 1)
  have hsub : S.filter (fun ν => closeCube ν μ) ⊆ box := by
    intro ν hν
    have hcl := (Finset.mem_filter.mp hν).2
    refine Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun i => ?_, ?_⟩
    · have := abs_le.mp (hcl.1 i); rw [Finset.mem_Icc]; omega
    · have := abs_le.mp hcl.2; rw [Finset.mem_Icc]; omega
  refine (Finset.card_le_card hsub).trans (le_of_eq ?_)
  dsimp only [box]
  rw [Finset.card_product, Fintype.card_piFinset]
  have h3 : ∀ z : ℤ, (Finset.Icc (z - 1) (z + 1)).card = 3 := fun z => by
    rw [Int.card_Icc]; omega
  simp_rw [h3]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_succ]

private lemma lintegral_finsetSum2 {α' ι' : Type*} [MeasurableSpace α'] {μ' : Measure α'}
    (s : Finset ι') (f : ι' → α' → ℝ≥0∞) (hf : ∀ i ∈ s, Measurable (f i)) :
    ∫⁻ a, ∑ i ∈ s, f i a ∂μ' = ∑ i ∈ s, ∫⁻ a, f i a ∂μ' := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h1 : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x :=
      funext fun x => Finset.sum_insert ha
    rw [h1, lintegral_add_left (hf a (Finset.mem_insert_self _ _)), Finset.sum_insert ha,
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

/-! ### 3. Step 2 Main Theorem: Heavy Cutoff, Footprint Measure, Off-Footprint Tail, and `L^1` Induction -/

set_option maxHeartbeats 600000 in
/-- **Step 2 of Proposition 3.3 (Regime II, `d = m + 1 ≥ 4`)**:
Given chart masses `α θ k` on `all` with total sum `D^{-m} ∑_θ ∑_k α θ k ≤ M_tot`,
builds the greedy disjoint heavy balls `sel θ`, smooth cutoffs `Γ θ = β * 1_{E_θ}`,
wavepacket layer `m_next(P, u) = ∑_θ ψ θ u * Γ θ (chartL2 D θ P)`, and footprint sets `U_ν`
such that:
1. `Γ θ` is `[0, 1]`-valued with Fourier support in `B(0, δ)` and `O(H₀^{-K})` off `7B` and for `1 - Γ θ` on `3B` (values + all derivatives!),
2. `∑_ν μ(U_ν) ≤ C_U * A⁻¹ * M_tot`,
3. Off-footprint `L^1` tail `∑_ν ∫_{U_νᶜ} |H_{T_ν}(φ_next, b_next)| ≤ C_tail * H₀^{-K} * #T`,
4. Full `L^1` induction bound via Hölder `(qCrit, pCrit)` + `lem_3_2_iterated_RS_d`! -/
private lemma step2_heavy_cutoff_hd {m : ℕ} (hm : 3 ≤ m)
    {ι : Type*} [DecidableEq ι]
    -- External verified building blocks passed cleanly as hypotheses:
    (hgreedy : ∀ (S : Finset ι) (x : ι → Param (m + 1)) (rad : ι → ℝ),
      (∀ i ∈ S, 0 < rad i) →
      ∃ sel : Finset ι, sel ⊆ S ∧
        (∀ i ∈ sel, ∀ j ∈ sel, i ≠ j → rad i + rad j ≤ euclidNorm2 (x i - x j)) ∧
        (∀ i ∈ S, ∃ j ∈ sel, rad i ≤ rad j ∧ euclidNorm2 (x i - x j) < 2 * rad j))
    (hdisj_sum : ∀ (all sel : Finset ι) (x : ι → Param (m + 1)) (α rad : ι → ℝ) (A : ℝ),
      0 < A → (∀ k ∈ all, 0 ≤ α k) →
      (∀ i ∈ sel, ∀ j ∈ sel, i ≠ j → rad i + rad j ≤ euclidNorm2 (x i - x j)) →
      (∀ i ∈ sel, A * rad i ≤ ∑ k ∈ all.filter (fun k => euclidNorm2 (x k - x i) < rad i), α k) →
      ∑ i ∈ sel, rad i ≤ A⁻¹ * ∑ k ∈ all, α k)
    (β : SchwartzMap (Param (m + 1)) ℂ) (hβ_re : ∀ W, 0 ≤ (β W).re) {δ : ℝ} (hδ : 0 < δ)
    (hconv : ∀ (E : Set (Param (m + 1))), MeasurableSet E → Bornology.IsBounded E →
      ∃ Γ : SchwartzMap (Param (m + 1)) ℂ,
        (∀ W, (Γ W).im = 0 ∧ 0 ≤ (Γ W).re ∧ (Γ W).re ≤ 1 ∧ ‖Γ W‖ ≤ 1) ∧
        (∀ ξ : Space (m + 1), ∀ τ : ℝ, (∫ W : Param (m + 1), Γ W * ePhase (-(inner ℝ W.1 ξ + W.2 * τ))) ≠ 0 →
          ‖ξ‖ ≤ δ ∧ |τ| ≤ δ) ∧
        (∀ (W : Param (m + 1)) (R : ℝ), 1 ≤ R → Disjoint (Metric.ball W R) E →
          ‖Γ W‖ ≤ ∫ Z in {Z : Param (m + 1) | R ≤ ‖Z‖}, (β Z).re) ∧
        (∀ (W : Param (m + 1)) (R : ℝ), 1 ≤ R → Metric.ball W R ⊆ E →
          ‖(1 : ℂ) - Γ W‖ ≤ ∫ Z in {Z : Param (m + 1) | R ≤ ‖Z‖}, (β Z).re) ∧
        (∀ (n : ℕ) (W : Param (m + 1)), ‖iteratedFDeriv ℝ n (fun P => Γ P) W‖ ≤
          ∫ Z : Param (m + 1), ‖iteratedFDeriv ℝ n (fun Q => β Q) Z‖) ∧
        (∀ (n : ℕ) (W : Param (m + 1)) (R : ℝ), 1 ≤ R → Metric.ball W R ⊆ E →
          ‖iteratedFDeriv ℝ (n + 1) (fun P => Γ P) W‖ ≤
            ∫ Z in {Z : Param (m + 1) | R ≤ ‖Z‖}, ‖iteratedFDeriv ℝ (n + 1) (fun Q => β Q) Z‖))
    (hcap_meas : ∀ {D : ℝ}, 10 ≤ D → ∀ θ ∈ unitSphere (m + 1),
      (volume : Measure (Space (m + 1))).toSphere {u : Metric.sphere (0 : Space (m + 1)) 1 | ‖(u : Space (m + 1)) - θ‖ ≤ 2 / D} ≤
        ENNReal.ofReal (2 * volume.real (Metric.ball (0 : Space m) 3) / D ^ m))
    -- Step 2 parameters:
    {D H₀ T_rad Z_next A M_tot : ℝ}
    (hD : 100 ≤ D) (hH0 : 100 ≤ H₀) (hH0T : H₀ ≤ T_rad)
    (hZnext : 1000 * D ^ 2 * T_rad ≤ Z_next) (hA : 0 < A) (hMtot : 0 ≤ M_tot)
    (Θ : Finset (Space (m + 1))) (ψ : Space (m + 1) → Space (m + 1) → ℝ)
    (hΘ_sph : ∀ θ ∈ Θ, θ ∈ unitSphere (m + 1))
    (hψ_nn : ∀ θ ∈ Θ, ∀ u, 0 ≤ ψ θ u)
    (hψ_cont : ∀ θ ∈ Θ, Continuous (ψ θ))
    (hψ_supp : ∀ θ ∈ Θ, ∀ u, ψ θ u ≠ 0 → ‖u - θ‖ ≤ 2 / D)
    (hψ_le1 : ∀ u, ∑ θ ∈ Θ, ψ θ u ≤ 1)
    (all : Finset ι) (P_idx : ι → Param (m + 1)) (α : Space (m + 1) → ι → ℝ)
    (hα_nn : ∀ θ ∈ Θ, ∀ k ∈ all, 0 ≤ α θ k)
    (hMtot_bd : D⁻¹ ^ m * ∑ θ ∈ Θ, ∑ k ∈ all, α θ k ≤ M_tot)
    (T : Finset (Param (m + 1))) (a : Param (m + 1) → ℂ)
    (ha : ∀ P ∈ T, ‖a P‖ ≤ 1)
    (b_prev : Param (m + 1) → Space (m + 1) → ℂ)
    (hb_cont : ∀ P ∈ T, Continuous (b_prev P))
    (hb_norm : ∀ P ∈ T, ∀ u, ‖b_prev P u‖ ≤ 1)
    (φ_next : SchwartzMap ℝ ℂ) :
    let x : Space (m + 1) → ι → Param (m + 1) := fun θ k => chartL2 D θ (P_idx k)
    let dense : Space (m + 1) → Finset ι := fun θ =>
      all.filter (fun k => ∃ H : ℝ, H₀ ≤ H ∧ H ≤ T_rad ∧
        A * H < ∑ l ∈ all.filter (fun l => euclidNorm2 (x θ l - x θ k) < H), α θ l)
    ∃ (Γ : Space (m + 1) → SchwartzMap (Param (m + 1)) ℂ)
      (U_set : ((Fin (m + 1) → ℤ) × ℤ) → Set (Metric.sphere (0 : Space (m + 1)) 1 × ℝ)),
      -- 1. `Γ θ` properties (for `IsWavepacketLayerD` and Step 3 dense tail)
      (∀ θ ∈ Θ, ∀ W, (Γ θ W).im = 0 ∧ 0 ≤ (Γ θ W).re ∧ (Γ θ W).re ≤ 1 ∧ ‖Γ θ W‖ ≤ 1) ∧
      (∀ θ ∈ Θ, ∀ ξ : Space (m + 1), ∀ τ : ℝ,
        (∫ W : Param (m + 1), Γ θ W * ePhase (-(inner ℝ W.1 ξ + W.2 * τ))) ≠ 0 → ‖ξ‖ ≤ δ ∧ |τ| ≤ δ) ∧
      (∀ θ ∈ Θ, ∀ n : ℕ, ∀ W : Param (m + 1),
        ‖iteratedFDeriv ℝ n (fun P => Γ θ P) W‖ ≤ ∫ Z : Param (m + 1), ‖iteratedFDeriv ℝ n (fun Q => β Q) Z‖) ∧
      -- Dense points: `1 - Γ θ` AND all its derivatives are `≤ β`-tail at radius `H₀` on `{W | euclidNorm2 (W - x θ k) ≤ 20}`!
      (∀ θ ∈ Θ, ∀ k ∈ dense θ, ∀ W : Param (m + 1), euclidNorm2 (W - x θ k) ≤ 20 →
        ‖(1 : ℂ) - Γ θ W‖ ≤ ∫ Z in {Z : Param (m + 1) | H₀ ≤ ‖Z‖}, (β Z).re ∧
        ∀ n : ℕ, ‖iteratedFDeriv ℝ (n + 1) (fun P => Γ θ P) W‖ ≤
          ∫ Z in {Z : Param (m + 1) | H₀ ≤ ‖Z‖}, ‖iteratedFDeriv ℝ (n + 1) (fun Q => β Q) Z‖) ∧
      -- 2. Footprint sets `U_set ν` are measurable and have total measure `≤ C_U * A⁻¹ * M_tot`!
      (∀ ν, MeasurableSet (U_set ν)) ∧
      (∑ ν ∈ T.image (cubeIdx2 Z_next),
        ((volume : Measure (Space (m + 1))).toSphere.prod volume) (U_set ν) ≤
        ENNReal.ofReal (3 ^ (m + 2) * 400 * volume.real (Metric.ball (0 : Space m) 3) * A⁻¹ * M_tot)) ∧
      -- 3. Off-footprint `L^1` tail bound!
      (let m_next : Param (m + 1) → Space (m + 1) → ℂ := fun P u =>
         ∑ θ ∈ Θ, ((ψ θ u : ℝ) : ℂ) * Γ θ (chartL2 D θ P)
       let b_next : Param (m + 1) → Space (m + 1) → ℂ := fun P u => b_prev P u * m_next P u
       let C_tail : ℝ :=
         ((volume : Measure (Space (m + 1))).toSphere Set.univ).toReal *
           ((∫ Z in {Z : Param (m + 1) | H₀ ≤ ‖Z‖}, (β Z).re) * (∫ t : ℝ, ‖φ_next t‖) +
            ∫ t in {t : ℝ | 50 * H₀ ≤ |t|}, ‖φ_next t‖)
       ∑ ν ∈ T.image (cubeIdx2 Z_next),
         ∫⁻ z in (U_set ν)ᶜ,
           ENNReal.ofReal ‖flatSum2 (T.filter (fun P => cubeIdx2 Z_next P = ν)) a (fun t => φ_next t) b_next z‖
           ∂((volume : Measure (Space (m + 1))).toSphere.prod volume) ≤
         ENNReal.ofReal (C_tail * (T.card : ℝ))) := by
  intro x dense
  have hDpos : 0 < D := by linarith
  have hH0pos : 0 < H₀ := by linarith
  have hZnext_pos : 0 < Z_next := by nlinarith
  -- Step A: For each `θ ∈ Θ`, pick dense radii `rad θ k ∈ [H₀, T_rad]` and greedy disjoint `sel θ ⊆ dense θ`!
  obtain ⟨rad, hrad_def⟩ : ∃ rad : Space (m + 1) → ι → ℝ, rad = fun θ k =>
    if h : ∃ H : ℝ, H₀ ≤ H ∧ H ≤ T_rad ∧
        A * H < ∑ l ∈ all.filter (fun l => euclidNorm2 (x θ l - x θ k) < H), α θ l
    then Classical.choose h else H₀ := ⟨_, rfl⟩
  have hrad_ge : ∀ θ k, H₀ ≤ rad θ k := fun θ k => by
    rw [hrad_def]; dsimp only; split_ifs with h
    · exact (Classical.choose_spec h).1
    · exact le_rfl
  have hrad_le : ∀ θ k, rad θ k ≤ T_rad := fun θ k => by
    rw [hrad_def]; dsimp only; split_ifs with h
    · exact (Classical.choose_spec h).2.1
    · exact hH0T
  have hrad_dense : ∀ θ, ∀ k ∈ dense θ,
      A * rad θ k ≤ ∑ l ∈ all.filter (fun l => euclidNorm2 (x θ l - x θ k) < rad θ k), α θ l := by
    intro θ k hk
    have hex := (Finset.mem_filter.mp hk).2
    have hval : rad θ k = Classical.choose hex := by rw [hrad_def]; simp only [hex, ↓reduceDIte]
    have hspec := (Classical.choose_spec hex).2.2.le
    rw [hval]
    convert hspec using 2
  have hsel_ex : ∀ θ : Space (m + 1), ∃ sel : Finset ι, sel ⊆ dense θ ∧
      (∀ i ∈ sel, ∀ j ∈ sel, i ≠ j → rad θ i + rad θ j ≤ euclidNorm2 (x θ i - x θ j)) ∧
      (∀ i ∈ dense θ, ∃ j ∈ sel, rad θ i ≤ rad θ j ∧ euclidNorm2 (x θ i - x θ j) < 2 * rad θ j) :=
    fun θ => hgreedy (dense θ) (x θ) (rad θ) (fun i _ => lt_of_lt_of_le hH0pos (hrad_ge θ i))
  choose sel hsel_sub hsel_disj hsel_cov using hsel_ex
  have hrad_sum : ∀ θ ∈ Θ, ∑ i ∈ sel θ, rad θ i ≤ A⁻¹ * ∑ k ∈ all, α θ k := fun θ hθ =>
    hdisj_sum all (sel θ) (x θ) (α θ) (rad θ) A hA (hα_nn θ hθ) (hsel_disj θ)
      (fun i hi => hrad_dense θ i (hsel_sub θ hi))
  -- Step B: Define heavy sets `E θ` (opaque!) and apply `hconv` to get `Γ θ`!
  obtain ⟨E, hE_def⟩ : ∃ E : Space (m + 1) → Set (Param (m + 1)), E = fun θ =>
    ⋃ i ∈ sel θ, {W : Param (m + 1) | euclidNorm2 (W - x θ i) < 5 * rad θ i} := ⟨_, rfl⟩
  have hE_meas : ∀ θ, MeasurableSet (E θ) := fun θ => by
    rw [hE_def]
    refine Finset.measurableSet_biUnion (sel θ) fun i _ => ?_
    have hcont : Continuous (fun W : Param (m + 1) => euclidNorm2 (W - x θ i)) := by
      unfold euclidNorm2
      exact Real.continuous_sqrt.comp (((continuous_fst.sub continuous_const).norm.pow 2).add
        ((continuous_snd.sub continuous_const).pow 2))
    exact (isOpen_lt hcont continuous_const).measurableSet
  have hE_bdd : ∀ θ, Bornology.IsBounded (E θ) := fun θ => by
    rw [hE_def]
    have hfin_bdd : ∀ S : Finset ι, Bornology.IsBounded (⋃ i ∈ S, {W : Param (m + 1) | euclidNorm2 (W - x θ i) < 5 * rad θ i}) := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp
      | @insert a S _ ih =>
        rw [Finset.set_biUnion_insert]
        refine Bornology.IsBounded.union ?_ ih
        exact (Metric.isBounded_ball (x := x θ a) (r := 5 * rad θ a)).subset fun W hW => by
          rw [Metric.mem_ball, dist_eq_norm]; exact (norm_le_euclidNorm2 _).trans_lt hW
    exact hfin_bdd (sel θ)
  choose Γ hΓ_val hΓ_supp hΓ_off hΓ_in hΓ_der hΓ_ind using fun θ => hconv (E θ) (hE_meas θ) (hE_bdd θ)
  -- Step C: Define strips `strip θ i` and footprint sets `U_set ν` (opaque!)
  obtain ⟨strip, hstrip_def⟩ : ∃ strip : Space (m + 1) → ι → Set (Metric.sphere (0 : Space (m + 1)) 1 × ℝ), strip = fun θ i =>
    {z | ‖(z.1 : Space (m + 1)) - θ‖ ≤ 2 / D ∧ |z.2 - piProj (z.1 : Space (m + 1)) (P_idx i)| ≤ 100 * rad θ i} := ⟨_, rfl⟩
  have hstrip_meas : ∀ θ i, MeasurableSet (strip θ i) := fun θ i => by
    rw [hstrip_def]
    have h1 : MeasurableSet {z : Metric.sphere (0 : Space (m + 1)) 1 × ℝ | ‖(z.1 : Space (m + 1)) - θ‖ ≤ 2 / D} :=
      (isClosed_le ((continuous_subtypeVal.comp continuous_fst).sub continuous_const).norm continuous_const).measurableSet
    have h2 : MeasurableSet {z : Metric.sphere (0 : Space (m + 1)) 1 × ℝ |
        |z.2 - piProj (z.1 : Space (m + 1)) (P_idx i)| ≤ 100 * rad θ i} :=
      (isClosed_le (continuous_snd.sub (continuous_const.add
        (continuous_const.inner (continuous_subtypeVal.comp continuous_fst)))).abs continuous_const).measurableSet
    exact h1.inter h2
  obtain ⟨U_set, hU_def⟩ : ∃ U_set : ((Fin (m + 1) → ℤ) × ℤ) → Set (Metric.sphere (0 : Space (m + 1)) 1 × ℝ), U_set = fun ν =>
    ⋃ θ ∈ Θ, ⋃ i ∈ (sel θ).filter (fun i => closeCube ν (cubeIdx2 Z_next (P_idx i))), strip θ i := ⟨_, rfl⟩
  have hU_meas : ∀ ν, MeasurableSet (U_set ν) := fun ν => by
    rw [hU_def]
    exact Finset.measurableSet_biUnion Θ fun θ _ =>
      Finset.measurableSet_biUnion _ fun i _ => hstrip_meas θ i
  refine ⟨Γ, U_set, fun θ _ => hΓ_val θ, fun θ _ => hΓ_supp θ, fun θ _ => hΓ_der θ, ?_, hU_meas, ?_, ?_⟩
  · -- Dense tail bound: for `k ∈ dense θ` and `euclidNorm2 (W - x θ k) ≤ 20`, `Metric.ball W H₀ ⊆ E θ`!
    intro θ _ k hk W hWk
    obtain ⟨i, hi_sel, hri, hki⟩ := hsel_cov θ k hk
    have hsub : Metric.ball W H₀ ⊆ E θ := by
      rw [hE_def]
      intro U hU
      rw [Metric.mem_ball, dist_eq_norm] at hU
      have hUW : euclidNorm2 (U - W) < 2 * H₀ := (euclidNorm2_le_two_norm (U - W)).trans_lt (by linarith)
      have htri1 : euclidNorm2 (U - x θ i) ≤ euclidNorm2 (U - W) + euclidNorm2 (W - x θ k) + euclidNorm2 (x θ k - x θ i) := by
        have heq : U - x θ i = (U - W) + ((W - x θ k) + (x θ k - x θ i)) := by abel
        rw [heq]
        calc _ ≤ euclidNorm2 (U - W) + euclidNorm2 ((W - x θ k) + (x θ k - x θ i)) := euclidNorm2_add_le _ _
          _ ≤ euclidNorm2 (U - W) + (euclidNorm2 (W - x θ k) + euclidNorm2 (x θ k - x θ i)) :=
              add_le_add_right (euclidNorm2_add_le _ _) _
          _ = _ := by ring
      have hri_ge : H₀ ≤ rad θ i := hrad_ge θ i
      exact Set.mem_biUnion hi_sel (show euclidNorm2 (U - x θ i) < 5 * rad θ i by linarith)
    exact ⟨hΓ_in θ W H₀ (by linarith) hsub, fun n => hΓ_ind θ n W H₀ (by linarith) hsub⟩
  · -- Footprint measure bound: `∑_ν μ(U_ν) ≤ 3^{m+2} * 400 * vol(B_m(0,3)) * A⁻¹ * M_tot`!
    have hstrip_vol : ∀ θ ∈ Θ, ∀ i ∈ sel θ,
        ((volume : Measure (Space (m + 1))).toSphere.prod volume) (strip θ i) ≤
          ENNReal.ofReal (400 * volume.real (Metric.ball (0 : Space m) 3) * D⁻¹ ^ m * rad θ i) := by
      intro θ hθ i _
      have hrad_nn : 0 ≤ rad θ i := (hrad_ge θ i).trans' hH0pos.le
      have hmeas_eq : ((volume : Measure (Space (m + 1))).toSphere.prod volume) (strip θ i) =
          ∫⁻ u : Metric.sphere (0 : Space (m + 1)) 1,
            volume {t : ℝ | ‖(u : Space (m + 1)) - θ‖ ≤ 2 / D ∧
              |t - piProj (u : Space (m + 1)) (P_idx i)| ≤ 100 * rad θ i}
            ∂(volume : Measure (Space (m + 1))).toSphere := by
        have h1 := Measure.prod_apply (μ := (volume : Measure (Space (m + 1))).toSphere) (ν := volume) (hstrip_meas θ i)
        rw [hstrip_def] at h1 ⊢; exact h1
      rw [hmeas_eq]
      have hslice : ∀ u : Metric.sphere (0 : Space (m + 1)) 1,
          volume {t : ℝ | ‖(u : Space (m + 1)) - θ‖ ≤ 2 / D ∧
            |t - piProj (u : Space (m + 1)) (P_idx i)| ≤ 100 * rad θ i} ≤
          Set.indicator {u : Metric.sphere (0 : Space (m + 1)) 1 | ‖(u : Space (m + 1)) - θ‖ ≤ 2 / D}
            (fun _ => ENNReal.ofReal (200 * rad θ i)) u := by
        intro u
        by_cases hu : ‖(u : Space (m + 1)) - θ‖ ≤ 2 / D
        · rw [Set.indicator_of_mem hu]
          have hset : {t : ℝ | ‖(u : Space (m + 1)) - θ‖ ≤ 2 / D ∧
              |t - piProj (u : Space (m + 1)) (P_idx i)| ≤ 100 * rad θ i} =
              Set.Icc (piProj (u : Space (m + 1)) (P_idx i) - 100 * rad θ i)
                      (piProj (u : Space (m + 1)) (P_idx i) + 100 * rad θ i) := by
            ext t; simp only [Set.mem_setOf_eq, hu, true_and, Set.mem_Icc, abs_le]; constructor <;> intro h <;> constructor <;> linarith
          rw [hset, Real.volume_Icc]
          exact ENNReal.ofReal_le_ofReal (by linarith)
        · rw [Set.indicator_of_notMem hu]
          have hemp : {t : ℝ | ‖(u : Space (m + 1)) - θ‖ ≤ 2 / D ∧
              |t - piProj (u : Space (m + 1)) (P_idx i)| ≤ 100 * rad θ i} = ∅ := by
            ext t; simp [hu]
          rw [hemp, measure_empty]
      refine (lintegral_mono hslice).trans ?_
      have hcap_ms : MeasurableSet {u : Metric.sphere (0 : Space (m + 1)) 1 | ‖(u : Space (m + 1)) - θ‖ ≤ 2 / D} :=
        (isClosed_le (continuous_subtype_val.sub continuous_const).norm continuous_const).measurableSet
      rw [lintegral_indicator_const hcap_ms]
      have hcap := hcap_meas (by linarith : 10 ≤ D) θ (hΘ_sph θ hθ)
      refine (mul_le_mul_right hcap _).trans ?_
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
      rw [div_eq_mul_inv, inv_pow]; ring
    have hU_sub : ∀ ν ∈ T.image (cubeIdx2 Z_next),
        ((volume : Measure (Space (m + 1))).toSphere.prod volume) (U_set ν) ≤
        ∑ θ ∈ Θ, ∑ i ∈ (sel θ).filter (fun i => closeCube ν (cubeIdx2 Z_next (P_idx i))),
          ((volume : Measure (Space (m + 1))).toSphere.prod volume) (strip θ i) := by
      intro ν _
      rw [hU_def]
      refine (measure_biUnion_finset_le _ _).trans ?_
      exact Finset.sum_le_sum fun θ _ => measure_biUnion_finset_le _ _
    have hsum_swap : ∑ ν ∈ T.image (cubeIdx2 Z_next), ∑ θ ∈ Θ,
        ∑ i ∈ (sel θ).filter (fun i => closeCube ν (cubeIdx2 Z_next (P_idx i))),
          ((volume : Measure (Space (m + 1))).toSphere.prod volume) (strip θ i) ≤
        ENNReal.ofReal (3 ^ (m + 2) : ℝ) * ∑ θ ∈ Θ, ∑ i ∈ sel θ,
          ((volume : Measure (Space (m + 1))).toSphere.prod volume) (strip θ i) := by
      rw [Finset.sum_comm]
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun θ _ => ?_
      have hrew : ∀ ν ∈ T.image (cubeIdx2 Z_next),
          ∑ i ∈ (sel θ).filter (fun i => closeCube ν (cubeIdx2 Z_next (P_idx i))),
            ((volume : Measure (Space (m + 1))).toSphere.prod volume) (strip θ i) =
          ∑ i ∈ sel θ, if closeCube ν (cubeIdx2 Z_next (P_idx i)) then
            ((volume : Measure (Space (m + 1))).toSphere.prod volume) (strip θ i) else 0 :=
        fun ν _ => Finset.sum_filter _ _
      rw [Finset.sum_congr rfl hrew, Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      gcongr
      have hcard : (((T.image (cubeIdx2 Z_next)).filter (fun ν => closeCube ν (cubeIdx2 Z_next (P_idx i)))).card : ℝ) ≤
          (3 ^ (m + 2) : ℝ) := by
        exact_mod_cast card_closeCube_filter_le (T.image (cubeIdx2 Z_next)) (cubeIdx2 Z_next (P_idx i))
      rw [← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal hcard
    refine (Finset.sum_le_sum hU_sub).trans (hsum_swap.trans ?_)
    have hrad_tot : ∑ θ ∈ Θ, ∑ i ∈ sel θ,
        ((volume : Measure (Space (m + 1))).toSphere.prod volume) (strip θ i) ≤
        ENNReal.ofReal (400 * volume.real (Metric.ball (0 : Space m) 3) * A⁻¹ * M_tot) := by
      refine (Finset.sum_le_sum fun θ hθ => Finset.sum_le_sum fun i hi => hstrip_vol θ hθ i hi).trans ?_
      have hnn : ∀ θ ∈ Θ, ∀ i ∈ sel θ, 0 ≤ 400 * volume.real (Metric.ball (0 : Space m) 3) * D⁻¹ ^ m * rad θ i :=
        fun θ _ i _ => by have h0 : 0 ≤ rad θ i := le_trans hH0pos.le (hrad_ge θ i); positivity
      have heq : ∑ θ ∈ Θ, ∑ i ∈ sel θ,
          ENNReal.ofReal (400 * volume.real (Metric.ball (0 : Space m) 3) * D⁻¹ ^ m * rad θ i) =
          ENNReal.ofReal (400 * volume.real (Metric.ball (0 : Space m) 3) *
            (D⁻¹ ^ m * ∑ θ ∈ Θ, ∑ i ∈ sel θ, rad θ i)) := by
        have hinner_eq : ∀ θ ∈ Θ, ∑ i ∈ sel θ,
            ENNReal.ofReal (400 * volume.real (Metric.ball (0 : Space m) 3) * D⁻¹ ^ m * rad θ i) =
            ENNReal.ofReal (∑ i ∈ sel θ, 400 * volume.real (Metric.ball (0 : Space m) 3) * D⁻¹ ^ m * rad θ i) :=
          fun θ hθ => (ENNReal.ofReal_sum_of_nonneg fun i hi => hnn θ hθ i hi).symm
        rw [Finset.sum_congr rfl hinner_eq,
          ← ENNReal.ofReal_sum_of_nonneg (fun θ hθ => Finset.sum_nonneg fun i hi => hnn θ hθ i hi)]
        congr 1
        simp_rw [← Finset.mul_sum]
        ring
      rw [heq]
      refine ENNReal.ofReal_le_ofReal ?_
      have hle : D⁻¹ ^ m * ∑ θ ∈ Θ, ∑ i ∈ sel θ, rad θ i ≤ A⁻¹ * M_tot := by
        calc D⁻¹ ^ m * ∑ θ ∈ Θ, ∑ i ∈ sel θ, rad θ i
            ≤ D⁻¹ ^ m * ∑ θ ∈ Θ, (A⁻¹ * ∑ k ∈ all, α θ k) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum hrad_sum) (by positivity)
          _ = A⁻¹ * (D⁻¹ ^ m * ∑ θ ∈ Θ, ∑ k ∈ all, α θ k) := by rw [← Finset.mul_sum]; ring
          _ ≤ A⁻¹ * M_tot := mul_le_mul_of_nonneg_left hMtot_bd (inv_nonneg.mpr hA.le)
      have hvol_nn : 0 ≤ 400 * volume.real (Metric.ball (0 : Space m) 3) := by positivity
      calc 400 * volume.real (Metric.ball (0 : Space m) 3) * (D⁻¹ ^ m * ∑ θ ∈ Θ, ∑ i ∈ sel θ, rad θ i)
          ≤ 400 * volume.real (Metric.ball (0 : Space m) 3) * (A⁻¹ * M_tot) := mul_le_mul_of_nonneg_left hle hvol_nn
        _ = _ := by ring
    refine (mul_le_mul_right hrad_tot _).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq (by ring))
  · -- Off-footprint `L^1` tail bound!
    intro m_next b_next C_tail
    have hβ_tail_nn : 0 ≤ ∫ Z in {Z : Param (m + 1) | H₀ ≤ ‖Z‖}, (β Z).re :=
      setIntegral_nonneg (isClosed_le continuous_const continuous_norm).measurableSet fun Z _ => hβ_re Z
    have hφ_int_nn : 0 ≤ ∫ t : ℝ, ‖φ_next t‖ := integral_nonneg fun _ => norm_nonneg _
    have hφ_tail_nn : 0 ≤ ∫ t in {t : ℝ | 50 * H₀ ≤ |t|}, ‖φ_next t‖ :=
      setIntegral_nonneg (isClosed_le continuous_const continuous_abs).measurableSet fun _ _ => norm_nonneg _
    have hφ_int_eq : ENNReal.ofReal (∫ t : ℝ, ‖φ_next t‖) = ∫⁻ t : ℝ, ENNReal.ofReal ‖φ_next t‖ :=
      ofReal_integral_eq_lintegral_ofReal φ_next.integrable.norm (Eventually.of_forall fun _ => norm_nonneg _)
    have hφ_tail_eq : ENNReal.ofReal (∫ t in {t : ℝ | 50 * H₀ ≤ |t|}, ‖φ_next t‖) =
        ∫⁻ t in {t : ℝ | 50 * H₀ ≤ |t|}, ENNReal.ofReal ‖φ_next t‖ :=
      ofReal_integral_eq_lintegral_ofReal φ_next.integrable.norm.integrableOn (Eventually.of_forall fun _ => norm_nonneg _)
    -- Pointwise bound on `z = (u, t) ∉ U_set ν` for each `P ∈ T_ν` and `θ ∈ Θ`!
    let β_tail : ℝ := ∫ Z in {Z : Param (m + 1) | H₀ ≤ ‖Z‖}, (β Z).re
    have hpt_bound : ∀ ν ∈ T.image (cubeIdx2 Z_next), ∀ P ∈ T.filter (fun P => cubeIdx2 Z_next P = ν),
        ∀ z : Metric.sphere (0 : Space (m + 1)) 1 × ℝ, z ∈ (U_set ν)ᶜ →
          ‖a P * b_next P (z.1 : Space (m + 1)) * φ_next (z.2 - piProj (z.1 : Space (m + 1)) P)‖ ≤
          ∑ θ ∈ Θ, ψ θ (z.1 : Space (m + 1)) *
            (β_tail * ‖φ_next (z.2 - piProj (z.1 : Space (m + 1)) P)‖ +
              if 50 * H₀ ≤ |z.2 - piProj (z.1 : Space (m + 1)) P| then
                ‖φ_next (z.2 - piProj (z.1 : Space (m + 1)) P)‖ else 0) := by
      intro ν _ P hP z hz_not
      have hP_T : P ∈ T := (Finset.mem_filter.mp hP).1
      have hP_ν : cubeIdx2 Z_next P = ν := (Finset.mem_filter.mp hP).2
      dsimp only [b_next, m_next]
      have hrew : a P * (b_prev P (z.1 : Space (m + 1)) * ∑ θ ∈ Θ, ((ψ θ (z.1 : Space (m + 1)) : ℝ) : ℂ) * Γ θ (chartL2 D θ P)) *
          φ_next (z.2 - piProj (z.1 : Space (m + 1)) P) =
          ∑ θ ∈ Θ, (a P * b_prev P (z.1 : Space (m + 1))) *
            (((ψ θ (z.1 : Space (m + 1)) : ℝ) : ℂ) * (Γ θ (chartL2 D θ P) * φ_next (z.2 - piProj (z.1 : Space (m + 1)) P))) := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => by ring
      rw [hrew]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun θ hθ => ?_)
      have hnorm_term : ‖(a P * b_prev P (z.1 : Space (m + 1))) *
          (((ψ θ (z.1 : Space (m + 1)) : ℝ) : ℂ) * (Γ θ (chartL2 D θ P) * φ_next (z.2 - piProj (z.1 : Space (m + 1)) P)))‖ =
          ‖a P * b_prev P (z.1 : Space (m + 1))‖ *
            (ψ θ (z.1 : Space (m + 1)) * (‖Γ θ (chartL2 D θ P)‖ * ‖φ_next (z.2 - piProj (z.1 : Space (m + 1)) P)‖)) := by
        rw [norm_mul]; congr 1
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hψ_nn θ hθ _)]
      rw [hnorm_term]
      have hab1 : ‖a P * b_prev P (z.1 : Space (m + 1))‖ ≤ 1 := by
        rw [norm_mul]
        have := ha P hP_T; have := hb_norm P hP_T (z.1 : Space (m + 1))
        nlinarith [norm_nonneg (a P), norm_nonneg (b_prev P (z.1 : Space (m + 1)))]
      refine (mul_le_mul_of_nonneg_right hab1 (by have := hψ_nn θ hθ (z.1 : Space (m + 1)); positivity)).trans ?_
      rw [one_mul]
      by_cases hψ0 : ψ θ (z.1 : Space (m + 1)) = 0
      · rw [hψ0, zero_mul, zero_mul]
      · refine mul_le_mul_of_nonneg_left ?_ (hψ_nn θ hθ _)
        have huth : ‖(z.1 : Space (m + 1)) - θ‖ ≤ 2 / D := hψ_supp θ hθ _ hψ0
        by_cases hfar : ∀ i ∈ sel θ, 7 * rad θ i ≤ euclidNorm2 (chartL2 D θ P - x θ i)
        · -- Case 1: `Disjoint (Metric.ball (chartL2 D θ P) H₀) (E θ)` → `‖Γ θ (chartL2 D θ P)‖ ≤ β_tail`!
          have hdisj : Disjoint (Metric.ball (chartL2 D θ P) H₀) (E θ) := by
            rw [hE_def, Set.disjoint_left]
            intro W hW1 hW2
            rw [Metric.mem_ball, dist_eq_norm] at hW1
            obtain ⟨i, hi_sel, hi_in⟩ := Set.mem_iUnion₂.mp hW2
            have h1 : euclidNorm2 (W - chartL2 D θ P) < 2 * H₀ :=
              (euclidNorm2_le_two_norm _).trans_lt (by linarith)
            have h2 : euclidNorm2 (chartL2 D θ P - x θ i) ≤
                euclidNorm2 (chartL2 D θ P - W) + euclidNorm2 (W - x θ i) := by
              have heq : chartL2 D θ P - x θ i = (chartL2 D θ P - W) + (W - x θ i) := by abel
              rw [heq]; exact euclidNorm2_add_le _ _
            have hsym : euclidNorm2 (chartL2 D θ P - W) = euclidNorm2 (W - chartL2 D θ P) := by
              rw [← euclidNorm2_neg]; congr 1; abel
            have hri : H₀ ≤ rad θ i := hrad_ge θ i
            have h7 := hfar i hi_sel
            have hi_lt : euclidNorm2 (W - x θ i) < 5 * rad θ i := hi_in
            linarith
          have hΓ_le : ‖Γ θ (chartL2 D θ P)‖ ≤ β_tail := hΓ_off θ (chartL2 D θ P) H₀ (by linarith) hdisj
          have hif_nn : 0 ≤ (if 50 * H₀ ≤ |z.2 - piProj (z.1 : Space (m + 1)) P| then
              ‖φ_next (z.2 - piProj (z.1 : Space (m + 1)) P)‖ else 0) := by
            split_ifs <;> [exact norm_nonneg _; exact le_rfl]
          linarith [mul_le_mul_of_nonneg_right hΓ_le (norm_nonneg (φ_next (z.2 - piProj (z.1 : Space (m + 1)) P)))]
        · -- Case 2: `∃ i ∈ sel θ, euclidNorm2 (chartL2 D θ P - x θ i) < 7 * rad θ i` → `50 * H₀ ≤ |z.2 - piProj z.1 P|`!
          push Not at hfar
          obtain ⟨i, hi_sel, hi_lt⟩ := hfar
          have hinv := chartL2_inv_and_phase_bounds (by linarith : 10 ≤ D) (hΘ_sph θ hθ) (P - P_idx i)
          rw [chartL2_sub] at hinv
          have hP_dist : ‖P - P_idx i‖ ≤ Z_next := by
            have hri_le : rad θ i ≤ T_rad := hrad_le θ i
            calc ‖P - P_idx i‖ ≤ 3 * D ^ 2 * euclidNorm2 (chartL2 D θ P - x θ i) := hinv.1
              _ ≤ 3 * D ^ 2 * (7 * rad θ i) := mul_le_mul_of_nonneg_left hi_lt.le (by positivity)
              _ ≤ 3 * D ^ 2 * (7 * T_rad) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
              _ ≤ Z_next := by nlinarith
          have hclose : closeCube ν (cubeIdx2 Z_next (P_idx i)) := by
            rw [← hP_ν]; exact closeCube_of_norm_le hZnext_pos hP_dist
          have hz_not_strip : z ∉ strip θ i := fun hmem =>
            hz_not (by rw [hU_def]; exact Set.mem_biUnion hθ (Set.mem_biUnion (Finset.mem_filter.mpr ⟨hi_sel, hclose⟩) hmem))
          have hbig : 100 * rad θ i < |z.2 - piProj (z.1 : Space (m + 1)) (P_idx i)| := by
            by_contra hle; push Not at hle
            exact hz_not_strip (by rw [hstrip_def]; exact ⟨huth, hle⟩)
          have hu1 : ‖(z.1 : Space (m + 1))‖ = 1 := by
            have := z.1.2; rwa [Metric.mem_sphere, dist_zero_right] at this
          have hpi_diff : |piProj (z.1 : Space (m + 1)) (P - P_idx i)| ≤ 7 * euclidNorm2 (chartL2 D θ P - x θ i) :=
            hinv.2 (z.1 : Space (m + 1)) hu1 huth
          have hpi_sub : z.2 - piProj (z.1 : Space (m + 1)) (P_idx i) =
              (z.2 - piProj (z.1 : Space (m + 1)) P) + piProj (z.1 : Space (m + 1)) (P - P_idx i) := by
            unfold piProj; rw [show (P - P_idx i).1 = P.1 - (P_idx i).1 from rfl,
              show (P - P_idx i).2 = P.2 - (P_idx i).2 from rfl, inner_sub_left]; ring
          have htri : |z.2 - piProj (z.1 : Space (m + 1)) (P_idx i)| ≤
              |z.2 - piProj (z.1 : Space (m + 1)) P| + |piProj (z.1 : Space (m + 1)) (P - P_idx i)| := by
            rw [hpi_sub]; exact abs_add_le _ _
          have h50 : 50 * H₀ ≤ |z.2 - piProj (z.1 : Space (m + 1)) P| := by
            have hri : H₀ ≤ rad θ i := hrad_ge θ i
            linarith
          rw [ite_eq_left_iff.mpr fun h => absurd h50 h]
          have hΓ1 : ‖Γ θ (chartL2 D θ P)‖ ≤ 1 := (hΓ_val θ _).2.2.2
          have h1 : ‖Γ θ (chartL2 D θ P)‖ * ‖φ_next (z.2 - piProj (z.1 : Space (m + 1)) P)‖ ≤
              ‖φ_next (z.2 - piProj (z.1 : Space (m + 1)) P)‖ := by
            simpa using mul_le_mul_of_nonneg_right hΓ1 (norm_nonneg (φ_next (z.2 - piProj (z.1 : Space (m + 1)) P)))
          have hnn : 0 ≤ β_tail * ‖φ_next (z.2 - piProj (z.1 : Space (m + 1)) P)‖ :=
            mul_nonneg hβ_tail_nn (norm_nonneg _)
          linarith
    -- Integrate `hpt_bound` using `∑_θ ψ θ u ≤ 1` and translation invariance in `t`!
    have hν_bound : ∀ ν ∈ T.image (cubeIdx2 Z_next),
        ∫⁻ z in (U_set ν)ᶜ,
          ENNReal.ofReal ‖flatSum2 (T.filter (fun P => cubeIdx2 Z_next P = ν)) a (fun t => φ_next t) b_next z‖
          ∂((volume : Measure (Space (m + 1))).toSphere.prod volume) ≤
        ENNReal.ofReal (C_tail * ((T.filter (fun P => cubeIdx2 Z_next P = ν)).card : ℝ)) := by
      intro ν hν
      let T_ν := T.filter (fun P => cubeIdx2 Z_next P = ν)
      have hterm_le : ∀ z ∈ (U_set ν)ᶜ,
          ENNReal.ofReal ‖flatSum2 T_ν a (fun t => φ_next t) b_next z‖ ≤
          ∑ P ∈ T_ν, ENNReal.ofReal (β_tail * ‖φ_next (z.2 - piProj (z.1 : Space (m + 1)) P)‖ +
            if 50 * H₀ ≤ |z.2 - piProj (z.1 : Space (m + 1)) P| then
              ‖φ_next (z.2 - piProj (z.1 : Space (m + 1)) P)‖ else 0) := by
        intro z hz
        rw [← ENNReal.ofReal_sum_of_nonneg (fun P _ => by
          have h1 : 0 ≤ β_tail * ‖φ_next (z.2 - piProj (z.1 : Space (m + 1)) P)‖ := mul_nonneg hβ_tail_nn (norm_nonneg _)
          have h2 : 0 ≤ (if 50 * H₀ ≤ |z.2 - piProj (z.1 : Space (m + 1)) P| then ‖φ_next (z.2 - piProj (z.1 : Space (m + 1)) P)‖ else 0) := by
            split_ifs <;> [exact norm_nonneg _; exact le_rfl]
          linarith)]
        refine ENNReal.ofReal_le_ofReal ?_
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun P hP => ?_)
        refine (hpt_bound ν hν P hP z hz).trans ?_
        rw [← Finset.sum_mul]
        have hnn_rhs : 0 ≤ β_tail * ‖φ_next (z.2 - piProj (z.1 : Space (m + 1)) P)‖ +
            (if 50 * H₀ ≤ |z.2 - piProj (z.1 : Space (m + 1)) P| then
              ‖φ_next (z.2 - piProj (z.1 : Space (m + 1)) P)‖ else 0) := by
          have h1 : 0 ≤ β_tail * ‖φ_next (z.2 - piProj (z.1 : Space (m + 1)) P)‖ := mul_nonneg hβ_tail_nn (norm_nonneg _)
          have h2 : 0 ≤ (if 50 * H₀ ≤ |z.2 - piProj (z.1 : Space (m + 1)) P| then ‖φ_next (z.2 - piProj (z.1 : Space (m + 1)) P)‖ else 0) := by
            split_ifs <;> [exact norm_nonneg _; exact le_rfl]
          linarith
        simpa using mul_le_mul_of_nonneg_right (hψ_le1 (z.1 : Space (m + 1))) hnn_rhs
      have hmeas_P : ∀ P : Param (m + 1), Measurable (fun z : Metric.sphere (0 : Space (m + 1)) 1 × ℝ =>
          ENNReal.ofReal (β_tail * ‖φ_next (z.2 - piProj (z.1 : Space (m + 1)) P)‖ +
            if 50 * H₀ ≤ |z.2 - piProj (z.1 : Space (m + 1)) P| then
              ‖φ_next (z.2 - piProj (z.1 : Space (m + 1)) P)‖ else 0)) := fun P => by
        have hdiff_cont : Continuous (fun z : Metric.sphere (0 : Space (m + 1)) 1 × ℝ =>
            z.2 - piProj (z.1 : Space (m + 1)) P) :=
          continuous_snd.sub (continuous_const.add (continuous_const.inner (continuous_subtype_val.comp continuous_fst)))
        have h1 : Measurable (fun z : Metric.sphere (0 : Space (m + 1)) 1 × ℝ =>
            β_tail * ‖φ_next (z.2 - piProj (z.1 : Space (m + 1)) P)‖) :=
          (continuous_const.mul (φ_next.continuous.comp hdiff_cont).norm).measurable
        have h2 : Measurable (fun z : Metric.sphere (0 : Space (m + 1)) 1 × ℝ =>
            if 50 * H₀ ≤ |z.2 - piProj (z.1 : Space (m + 1)) P| then
              ‖φ_next (z.2 - piProj (z.1 : Space (m + 1)) P)‖ else 0) :=
          Measurable.ite (isClosed_le continuous_const hdiff_cont.abs).measurableSet
            (φ_next.continuous.comp hdiff_cont).norm.measurable measurable_const
        exact (h1.add h2).ennreal_ofReal
      have h1 : ∫⁻ z in (U_set ν)ᶜ, ENNReal.ofReal ‖flatSum2 T_ν a (fun t => φ_next t) b_next z‖
            ∂((volume : Measure (Space (m + 1))).toSphere.prod volume) ≤
          ∑ P ∈ T_ν, ∫⁻ z, ENNReal.ofReal (β_tail * ‖φ_next (z.2 - piProj (z.1 : Space (m + 1)) P)‖ +
            if 50 * H₀ ≤ |z.2 - piProj (z.1 : Space (m + 1)) P| then
              ‖φ_next (z.2 - piProj (z.1 : Space (m + 1)) P)‖ else 0)
            ∂((volume : Measure (Space (m + 1))).toSphere.prod volume) := by
        calc _ ≤ ∫⁻ z in (U_set ν)ᶜ, ∑ P ∈ T_ν, ENNReal.ofReal (β_tail * ‖φ_next (z.2 - piProj (z.1 : Space (m + 1)) P)‖ +
                if 50 * H₀ ≤ |z.2 - piProj (z.1 : Space (m + 1)) P| then
                  ‖φ_next (z.2 - piProj (z.1 : Space (m + 1)) P)‖ else 0)
              ∂((volume : Measure (Space (m + 1))).toSphere.prod volume) :=
              setLIntegral_mono' (hU_meas ν).compl hterm_le
          _ ≤ ∫⁻ z, ∑ P ∈ T_ν, ENNReal.ofReal (β_tail * ‖φ_next (z.2 - piProj (z.1 : Space (m + 1)) P)‖ +
                if 50 * H₀ ≤ |z.2 - piProj (z.1 : Space (m + 1)) P| then
                  ‖φ_next (z.2 - piProj (z.1 : Space (m + 1)) P)‖ else 0)
              ∂((volume : Measure (Space (m + 1))).toSphere.prod volume) :=
              setLIntegral_le_lintegral _ _
          _ = _ := lintegral_finsetSum2 T_ν _ (fun P _ => hmeas_P P)
      refine h1.trans ?_
      have hP_eval : ∀ P : Param (m + 1),
          ∫⁻ z, ENNReal.ofReal (β_tail * ‖φ_next (z.2 - piProj (z.1 : Space (m + 1)) P)‖ +
            if 50 * H₀ ≤ |z.2 - piProj (z.1 : Space (m + 1)) P| then
              ‖φ_next (z.2 - piProj (z.1 : Space (m + 1)) P)‖ else 0)
            ∂((volume : Measure (Space (m + 1))).toSphere.prod volume) =
          ENNReal.ofReal C_tail := by
        intro P
        rw [lintegral_prod _ (hmeas_P P).aemeasurable]
        have hinner : ∀ u : Metric.sphere (0 : Space (m + 1)) 1,
            ∫⁻ t : ℝ, ENNReal.ofReal (β_tail * ‖φ_next (t - piProj (u : Space (m + 1)) P)‖ +
              if 50 * H₀ ≤ |t - piProj (u : Space (m + 1)) P| then
                ‖φ_next (t - piProj (u : Space (m + 1)) P)‖ else 0) =
            ENNReal.ofReal (β_tail * (∫ t : ℝ, ‖φ_next t‖) + ∫ t in {t : ℝ | 50 * H₀ ≤ |t|}, ‖φ_next t‖) := by
          intro u
          have hsh := lintegral_sub_right_eq_self (μ := (volume : Measure ℝ))
            (fun s : ℝ => ENNReal.ofReal (β_tail * ‖φ_next s‖ +
              if 50 * H₀ ≤ |s| then ‖φ_next s‖ else 0)) (piProj (u : Space (m + 1)) P)
          rw [hsh]
          have hsplit : (fun s : ℝ => ENNReal.ofReal (β_tail * ‖φ_next s‖ +
              if 50 * H₀ ≤ |s| then ‖φ_next s‖ else 0)) =
              fun s => ENNReal.ofReal β_tail * ENNReal.ofReal ‖φ_next s‖ +
                Set.indicator {s : ℝ | 50 * H₀ ≤ |s|} (fun s => ENNReal.ofReal ‖φ_next s‖) s := by
            funext s
            rw [ENNReal.ofReal_add (mul_nonneg hβ_tail_nn (norm_nonneg _))
              (by split_ifs <;> [exact norm_nonneg _; exact le_rfl]),
              ENNReal.ofReal_mul hβ_tail_nn]
            congr 1; by_cases hs : 50 * H₀ ≤ |s| <;> simp [Set.indicator, hs]
          rw [show (∫⁻ s : ℝ, ENNReal.ofReal (β_tail * ‖φ_next s‖ + if 50 * H₀ ≤ |s| then ‖φ_next s‖ else 0)) =
              ∫⁻ s : ℝ, (ENNReal.ofReal β_tail * ENNReal.ofReal ‖φ_next s‖ +
                Set.indicator {s : ℝ | 50 * H₀ ≤ |s|} (fun s => ENNReal.ofReal ‖φ_next s‖) s) from
            lintegral_congr fun s => congrFun hsplit s]
          rw [lintegral_add_left (f := fun s => ENNReal.ofReal β_tail * ENNReal.ofReal ‖φ_next s‖)
              (measurable_const.mul φ_next.continuous.norm.measurable.ennreal_ofReal),
            lintegral_const_mul _ φ_next.continuous.norm.measurable.ennreal_ofReal,
            lintegral_indicator (isClosed_le continuous_const continuous_abs).measurableSet,
            ← hφ_int_eq, ← hφ_tail_eq, ← ENNReal.ofReal_mul hβ_tail_nn,
            ← ENNReal.ofReal_add (mul_nonneg hβ_tail_nn hφ_int_nn) hφ_tail_nn]
        simp_rw [hinner]
        rw [lintegral_const]
        have hsph_fin : (volume : Measure (Space (m + 1))).toSphere Set.univ < ⊤ :=
          measure_lt_top _ _
        dsimp only [C_tail, β_tail]
        rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hsph_fin.ne, mul_comm]
      simp_rw [hP_eval]
      have hCt0 : 0 ≤ C_tail := mul_nonneg ENNReal.toReal_nonneg (add_nonneg (mul_nonneg hβ_tail_nn hφ_int_nn) hφ_tail_nn)
      rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul hCt0, ENNReal.ofReal_natCast, mul_comm]
    refine (Finset.sum_le_sum hν_bound).trans ?_
    have hCt0 : 0 ≤ C_tail := mul_nonneg ENNReal.toReal_nonneg (add_nonneg (mul_nonneg hβ_tail_nn hφ_int_nn) hφ_tail_nn)
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => mul_nonneg hCt0 (Nat.cast_nonneg _)), ← Finset.mul_sum]
    have hcard : (∑ ν ∈ T.image (cubeIdx2 Z_next), (T.filter (fun P => cubeIdx2 Z_next P = ν)).card : ℕ) = T.card := by
      rw [← Finset.card_biUnion (fun ν₁ _ ν₂ _ hne =>
        Finset.disjoint_filter.mpr fun _ _ h1 h2 => hne (h1.symm.trans h2))]
      congr 1; ext P; simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter]
      exact ⟨fun ⟨_, _, hP, _⟩ => hP, fun hP => ⟨cubeIdx2 Z_next P, ⟨P, hP, rfl⟩, hP, rfl⟩⟩
    have hcard_r : ∑ ν ∈ T.image (cubeIdx2 Z_next), ((T.filter (fun P => cubeIdx2 Z_next P = ν)).card : ℝ) = (T.card : ℝ) := by
      exact_mod_cast hcard
    rw [hcard_r]

end

end Step2HD
end
