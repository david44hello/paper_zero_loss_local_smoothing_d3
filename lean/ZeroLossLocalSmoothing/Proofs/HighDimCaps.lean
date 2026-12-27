-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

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

/-!
# Section 4: Master Distribution Estimate `prop:dist-est` in Dimensions `d ≥ 4`

Proves `prop_2_4_master_dist_est_high_dim` (`MasterDistEst d` for all `d ≥ 4`) from:
- `LocalEphiProp d` (Lemma 3.1, already proved in `Proofs/LocalEphi.lean`),
- `ConeReverseSquareFunction d` (`(RS)`),
- `SingleScaleProp d` (Lemma 2.3),
- `SigmaExpansionProp d` (Lemma 2.1),
- `FPAsympProp d` (Lemma 2.2).
-/


section
open Finset MeasureTheory Set Classical ZeroLossLocalSmoothing
open scoped ENNReal ContDiff RealInnerProductSpace

namespace CapHD

noncomputable section

private lemma sep_ball_card_le {d : ℕ} {D : ℝ} (hD : 10 ≤ D)
    {Θ : Finset (Space d)} (hsep : IsSeparated (1 / D) Θ)
    (u : Space d) (R : ℕ) :
    (Θ.filter (fun θ => ‖u - θ‖ ≤ (R : ℝ) / D)).card ≤ (2 * R + 1) ^ d := by
  have hD_pos : 0 < D := by linarith
  let S := Θ.filter (fun θ => ‖u - θ‖ ≤ (R : ℝ) / D)
  have hr_pos : 0 < 1 / (2 * D) := by positivity
  have hR_pos : 0 < ((2 * R + 1 : ℕ) : ℝ) / (2 * D) := by positivity
  have hdisj : (S : Set (Space d)).PairwiseDisjoint (fun θ => Metric.ball θ (1 / (2 * D))) := by
    intro θ₁ hθ₁ θ₂ hθ₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro x hx₁ hx₂
    rw [Metric.mem_ball, dist_eq_norm] at hx₁ hx₂
    have hθ₁' : θ₁ ∈ Θ := (Finset.mem_filter.mp hθ₁).1
    have hθ₂' : θ₂ ∈ Θ := (Finset.mem_filter.mp hθ₂).1
    have h1 : 1 / D ≤ ‖θ₁ - θ₂‖ := hsep θ₁ hθ₁' θ₂ hθ₂' hne
    have h2 : ‖θ₁ - θ₂‖ ≤ ‖x - θ₁‖ + ‖x - θ₂‖ := by
      have heq : θ₁ - θ₂ = -(x - θ₁) + (x - θ₂) := by abel
      rw [heq]
      calc ‖-(x - θ₁) + (x - θ₂)‖ ≤ ‖-(x - θ₁)‖ + ‖x - θ₂‖ := norm_add_le _ _
        _ = ‖x - θ₁‖ + ‖x - θ₂‖ := by rw [norm_neg]
    have hhalf : 1 / (2 * D) + 1 / (2 * D) = 1 / D := by field_simp [hD_pos.ne']; ring
    linarith
  have hsub : (⋃ θ ∈ S, Metric.ball θ (1 / (2 * D))) ⊆
      Metric.ball u (((2 * R + 1 : ℕ) : ℝ) / (2 * D)) := by
    intro x hx
    simp only [Set.mem_iUnion] at hx
    rcases hx with ⟨θ, hθ, hxθ⟩
    rw [Metric.mem_ball, dist_eq_norm] at hxθ ⊢
    have hθu : ‖u - θ‖ ≤ (R : ℝ) / D := (Finset.mem_filter.mp hθ).2
    have htri : ‖x - u‖ ≤ ‖x - θ‖ + ‖u - θ‖ := by
      have heq : x - u = (x - θ) - (u - θ) := by abel
      rw [heq]
      exact norm_sub_le _ _
    have hcalc : 1 / (2 * D) + (R : ℝ) / D = ((2 * R + 1 : ℕ) : ℝ) / (2 * D) := by
      push_cast; field_simp [hD_pos.ne']; ring
    linarith
  have hmeas_union : (∑ θ ∈ S, (volume : Measure (Space d)) (Metric.ball θ (1 / (2 * D)))) ≤
      (volume : Measure (Space d)) (Metric.ball u (((2 * R + 1 : ℕ) : ℝ) / (2 * D))) := by
    rw [← MeasureTheory.measure_biUnion_finset hdisj (fun _ _ => measurableSet_ball)]
    exact measure_mono hsub
  have hfin : Module.finrank ℝ (Space d) = d := by simp
  have hball_eq : ∀ (x : Space d) {r : ℝ}, 0 < r →
      (volume : Measure (Space d)) (Metric.ball x r) =
        ENNReal.ofReal (r ^ d) * (volume : Measure (Space d)) (Metric.ball 0 1) := by
    intro x r hr
    rw [Measure.addHaar_ball_of_pos volume x hr, hfin]
  have hvol_pos : (0 : ℝ≥0∞) < (volume : Measure (Space d)) (Metric.ball 0 1) :=
    Metric.measure_ball_pos volume 0 zero_lt_one
  have hvol_lt_top : (volume : Measure (Space d)) (Metric.ball 0 1) < ⊤ :=
    measure_ball_lt_top
  simp_rw [hball_eq _ hr_pos] at hmeas_union
  rw [hball_eq u hR_pos, Finset.sum_const, nsmul_eq_mul, ← mul_assoc] at hmeas_union
  have hle_enn : (S.card : ℝ≥0∞) * ENNReal.ofReal ((1 / (2 * D)) ^ d) ≤
      ENNReal.ofReal ((((2 * R + 1 : ℕ) : ℝ) / (2 * D)) ^ d) :=
    (ENNReal.mul_le_mul_iff_left hvol_pos.ne' hvol_lt_top.ne).mp hmeas_union
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at hle_enn
  have hle_real : (S.card : ℝ) * (1 / (2 * D)) ^ d ≤ (((2 * R + 1 : ℕ) : ℝ) / (2 * D)) ^ d :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hle_enn
  have hpow_pos : 0 < (1 / (2 * D)) ^ d := by positivity
  have hpow_eq : (((2 * R + 1 : ℕ) : ℝ) / (2 * D)) ^ d =
      ((2 * R + 1 : ℕ) : ℝ) ^ d * (1 / (2 * D)) ^ d := by
    rw [div_eq_mul_inv, mul_pow, one_div]
  rw [hpow_eq] at hle_real
  have hcard_real : (S.card : ℝ) ≤ ((2 * R + 1 : ℕ) : ℝ) ^ d :=
    le_of_mul_le_mul_right hle_real hpow_pos
  exact_mod_cast hcard_real

private lemma exists_maximalSeparated_d (d : ℕ) {D : ℝ} (hD : 10 ≤ D) :
    ∃ Θ : Finset (Space d), IsMaximalSeparated (1 / D) Θ := by
  have hD_pos : 0 < D := by linarith
  let R0 : ℕ := Nat.ceil D
  let M : ℕ := (2 * R0 + 1) ^ d
  let P : ℕ → Prop := fun k =>
    ∃ S : Finset (Space d), (∀ θ ∈ S, θ ∈ unitSphere d) ∧ IsSeparated (1 / D) S ∧ S.card = k
  have hP0 : P 0 := ⟨∅, fun _ h => (Finset.notMem_empty _ h).elim,
    fun _ h => (Finset.notMem_empty _ h).elim, rfl⟩
  have hP_le : ∀ k, P k → k ≤ M := by
    rintro k ⟨S, hSsph, hSsep, rfl⟩
    have hfilt : S.filter (fun θ => ‖(0 : Space d) - θ‖ ≤ (R0 : ℝ) / D) = S := by
      rw [Finset.filter_eq_self]
      intro θ hθ
      have hnorm : ‖θ‖ = 1 := by simpa [unitSphere] using hSsph θ hθ
      rw [zero_sub, norm_neg, hnorm]
      rw [le_div_iff₀ hD_pos, one_mul]
      exact Nat.le_ceil D
    have hle := sep_ball_card_le hD hSsep 0 R0
    rwa [hfilt] at hle
  let k_max := Nat.findGreatest P M
  have hk_max : P k_max := Nat.findGreatest_spec (Nat.zero_le M) hP0
  rcases hk_max with ⟨Θ, hΘsph, hΘsep, hΘcard⟩
  refine ⟨Θ, hΘsph, hΘsep, ?_⟩
  intro u hu
  by_contra hno
  push Not at hno
  have hu_not : u ∉ Θ := by
    intro hmem
    have := hno u hmem
    rw [sub_self, norm_zero] at this
    have : (0 : ℝ) < 1 / D := by positivity
    linarith
  have hsep' : IsSeparated (1 / D) (insert u Θ) := by
    intro x hx y hy hne
    rcases Finset.mem_insert.mp hx with rfl | hx' <;>
      rcases Finset.mem_insert.mp hy with rfl | hy'
    · exact (hne rfl).elim
    · exact hno y hy'
    · rw [norm_sub_rev]; exact hno x hx'
    · exact hΘsep x hx' y hy' hne
  have hsph' : ∀ θ ∈ insert u Θ, θ ∈ unitSphere d := by
    intro θ hθ
    rcases Finset.mem_insert.mp hθ with rfl | hθ'
    · exact hu
    · exact hΘsph θ hθ'
  have hPsucc : P (k_max + 1) :=
    ⟨insert u Θ, hsph', hsep', by rw [Finset.card_insert_of_notMem hu_not, hΘcard]⟩
  have hleM : k_max + 1 ≤ M := hP_le _ hPsucc
  have hlt : k_max < k_max + 1 := Nat.lt_succ_self _
  exact absurd hPsucc (Nat.findGreatest_is_greatest hlt hleM)

private def capBumpD (d : ℕ) : ContDiffBump (0 : Space d) :=
  ⟨3 / 2, 7 / 4, by norm_num, by norm_num⟩

private def radBump1d : ContDiffBump (0 : ℝ) :=
  ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩

private lemma iteratedFDeriv_zero_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (m : ℕ) (x : E) : iteratedFDeriv ℝ m (0 : E → ℝ) x = 0 := by
  cases m with
  | zero =>
    ext v
    simp [iteratedFDeriv_zero_apply]
  | succ k =>
    change iteratedFDeriv ℝ (k + 1) (fun _ : E => (0 : ℝ)) x = 0
    rw [iteratedFDeriv_succ_const]
    rfl

private lemma exists_bound_iteratedFDeriv_compact {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [ProperSpace E]
    {f : E → ℝ} (hf : ContDiff ℝ (∞ : WithTop ℕ∞) f)
    (hsupp : HasCompactSupport f) (m : ℕ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ x : E, ‖iteratedFDeriv ℝ m f x‖ ≤ B := by
  have hcont : Continuous (fun x => ‖iteratedFDeriv ℝ m f x‖) :=
    (hf.continuous_iteratedFDeriv (mod_cast (le_top : (m : ℕ∞) ≤ ⊤))).norm
  have hcs : HasCompactSupport (fun x => ‖iteratedFDeriv ℝ m f x‖) := by
    refine HasCompactSupport.of_support_subset_isCompact hsupp.isCompact ?_
    intro x hx
    simp only [Function.mem_support, ne_eq, norm_eq_zero] at hx
    by_contra hx_not
    have hopen : IsOpen (tsupport f)ᶜ := isClosed_tsupport f |>.isOpen_compl
    have hev : f =ᶠ[nhds x] (0 : E → ℝ) := by
      filter_upwards [hopen.mem_nhds hx_not] with y hy
      exact image_eq_zero_of_notMem_tsupport hy
    have h0 : iteratedFDeriv ℝ m f x = 0 := by
      rw [(hev.iteratedFDeriv ℝ m).self_of_nhds, iteratedFDeriv_zero_eq]
    exact hx h0
  obtain ⟨B₀, hB₀⟩ := hcont.bounded_above_of_compact_support hcs
  refine ⟨max 1 B₀, le_max_left _ _, fun x => ?_⟩
  have hx := hB₀ x
  rw [Real.norm_of_nonneg (norm_nonneg _)] at hx
  exact hx.trans (le_max_right _ _)

private lemma exists_bound_iteratedFDeriv_on_closedBall {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [ProperSpace E]
    {f : E → ℝ} (hf : ContDiff ℝ (∞ : WithTop ℕ∞) f) (R : ℝ) (m : ℕ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ x : E, ‖x‖ ≤ R → ‖iteratedFDeriv ℝ m f x‖ ≤ B := by
  have hcont : Continuous (fun x => ‖iteratedFDeriv ℝ m f x‖) :=
    (hf.continuous_iteratedFDeriv (mod_cast (le_top : (m : ℕ∞) ≤ ⊤))).norm
  have hcomp : IsCompact (Metric.closedBall (0 : E) R) := isCompact_closedBall 0 R
  obtain ⟨B₀, hB₀⟩ := hcomp.exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨max 1 B₀, le_max_left _ _, fun x hx => ?_⟩
  have hmem : x ∈ Metric.closedBall (0 : E) R := by
    rwa [Metric.mem_closedBall, dist_zero_right]
  have hle := hB₀ x hmem
  rw [Real.norm_of_nonneg (norm_nonneg _)] at hle
  exact hle.trans (le_max_right _ _)

private def invDerivConst (C_den : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | m + 1 =>
      invDerivConst C_den m +
        (4 : ℝ) ^ m * (invDerivConst C_den m) ^ 2 * (∑ r ∈ Finset.range (m + 2), C_den r)

private lemma invDerivConst_ge_one {C_den : ℕ → ℝ} (hC : ∀ m, 1 ≤ C_den m) :
    ∀ m, 1 ≤ invDerivConst C_den m := by
  intro m
  induction m with
  | zero => simp [invDerivConst]
  | succ m ih =>
    simp only [invDerivConst]
    have hsum : 0 ≤ ∑ r ∈ Finset.range (m + 2), C_den r :=
      Finset.sum_nonneg fun r _ => le_trans zero_le_one (hC r)
    have hterm : 0 ≤ (4 : ℝ) ^ m * (invDerivConst C_den m) ^ 2 *
        (∑ r ∈ Finset.range (m + 2), C_den r) := by positivity
    linarith

private lemma invDerivConst_mono {C_den : ℕ → ℝ} (hC : ∀ m, 1 ≤ C_den m) :
    Monotone (invDerivConst C_den) := by
  refine monotone_nat_of_le_succ fun m => ?_
  simp only [invDerivConst]
  have hsum : 0 ≤ ∑ r ∈ Finset.range (m + 2), C_den r :=
    Finset.sum_nonneg fun r _ => le_trans zero_le_one (hC r)
  have hterm : 0 ≤ (4 : ℝ) ^ m * (invDerivConst C_den m) ^ 2 *
      (∑ r ∈ Finset.range (m + 2), C_den r) := by positivity
  linarith

private lemma norm_iteratedFDeriv_inv_bound {d : ℕ}
    (C_den : ℕ → ℝ) (hC_den : ∀ m, 1 ≤ C_den m)
    {D : ℝ} (hD : 1 ≤ D)
    {denom : Space d → ℝ}
    (hden_cd : ContDiff ℝ (∞ : WithTop ℕ∞) denom)
    (hden_ge1 : ∀ u, 1 ≤ denom u)
    (hden_deriv : ∀ m u, ‖iteratedFDeriv ℝ m denom u‖ ≤ C_den m * D ^ m) :
    ∀ m u, ‖iteratedFDeriv ℝ m (fun x => (denom x)⁻¹) u‖ ≤ invDerivConst C_den m * D ^ m := by
  have hD_pos : 0 < D := by linarith
  have hinv_cd : ContDiff ℝ (∞ : WithTop ℕ∞) (fun x => (denom x)⁻¹) :=
    hden_cd.inv fun x => (lt_of_lt_of_le zero_lt_one (hden_ge1 x)).ne'
  have hfderiv_eq : fderiv ℝ (fun x => (denom x)⁻¹) =
      fun x => (-(denom x)⁻¹ * (denom x)⁻¹) • fderiv ℝ denom x := by
    funext x
    have hdiff : HasFDerivAt denom (fderiv ℝ denom x) x :=
      (hden_cd.differentiable (by simp) x).hasFDerivAt
    have hne : denom x ≠ 0 := (lt_of_lt_of_le zero_lt_one (hden_ge1 x)).ne'
    have hinv : HasFDerivAt (fun z => (denom z)⁻¹)
        ((-(denom x ^ 2)⁻¹) • fderiv ℝ denom x) x :=
      (hasDerivAt_inv hne).comp_hasFDerivAt x hdiff
    rw [hinv.fderiv]
    ext v
    change -(denom x ^ 2)⁻¹ * (fderiv ℝ denom x v) =
      (-(denom x)⁻¹ * (denom x)⁻¹) * (fderiv ℝ denom x v)
    field_simp [hne]
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro u
    cases m with
    | zero =>
      simp only [invDerivConst, pow_zero, mul_one, norm_iteratedFDeriv_zero, Real.norm_eq_abs]
      have hpos : 0 < denom u := lt_of_lt_of_le zero_lt_one (hden_ge1 u)
      rw [abs_of_pos (inv_pos.mpr hpos)]
      exact inv_le_one_of_one_le₀ (hden_ge1 u)
    | succ m =>
      rw [← norm_iteratedFDeriv_fderiv, hfderiv_eq]
      have hcd1 : ContDiff ℝ (∞ : WithTop ℕ∞) (fun x => -(denom x)⁻¹ * (denom x)⁻¹) :=
        hinv_cd.neg.mul hinv_cd
      have hcd2 : ContDiff ℝ (∞ : WithTop ℕ∞) (fderiv ℝ denom) :=
        hden_cd.fderiv_right (by simp)
      have hleib := norm_iteratedFDeriv_smul_le hcd1 hcd2 u
        (mod_cast (le_top : (m : ℕ∞) ≤ ⊤))
      refine hleib.trans ?_
      have hKm_ge1 : 1 ≤ invDerivConst C_den m := invDerivConst_ge_one hC_den m
      have hsum_den_nonneg : 0 ≤ ∑ r ∈ Finset.range (m + 2), C_den r :=
        Finset.sum_nonneg fun r _ => le_trans zero_le_one (hC_den r)
      have hterm_le : ∀ i ∈ Finset.range (m + 1),
          (m.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fun x => -(denom x)⁻¹ * (denom x)⁻¹) u‖ *
            ‖iteratedFDeriv ℝ (m - i) (fderiv ℝ denom) u‖ ≤
          (m.choose i : ℝ) *
            ((2 : ℝ) ^ m * (invDerivConst C_den m) ^ 2 *
              (∑ r ∈ Finset.range (m + 2), C_den r) * D ^ (m + 1)) := by
        intro i hi
        have hi_le : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have hsq : ‖iteratedFDeriv ℝ i (fun x => -(denom x)⁻¹ * (denom x)⁻¹) u‖ ≤
            (2 : ℝ) ^ m * (invDerivConst C_den m) ^ 2 * D ^ i := by
          have hneg : (fun x => -(denom x)⁻¹ * (denom x)⁻¹) =
              -(fun x => (denom x)⁻¹ * (denom x)⁻¹) := by funext x; simp [Pi.neg_apply]
          rw [hneg, iteratedFDeriv_neg_apply, norm_neg]
          have hmul := norm_iteratedFDeriv_mul_le hinv_cd hinv_cd u
            (mod_cast (le_top : (i : ℕ∞) ≤ ⊤))
          refine hmul.trans ?_
          have hsum_j : ∑ j ∈ Finset.range (i + 1),
              (i.choose j : ℝ) * ‖iteratedFDeriv ℝ j (fun x => (denom x)⁻¹) u‖ *
                ‖iteratedFDeriv ℝ (i - j) (fun x => (denom x)⁻¹) u‖ ≤
              ∑ j ∈ Finset.range (i + 1),
                (i.choose j : ℝ) * ((invDerivConst C_den m) ^ 2 * D ^ i) := by
            refine Finset.sum_le_sum fun j hj => ?_
            have hj_le : j ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
            have hb1 : ‖iteratedFDeriv ℝ j (fun x => (denom x)⁻¹) u‖ ≤
                invDerivConst C_den m * D ^ j :=
              (ih j (by omega) u).trans (mul_le_mul_of_nonneg_right
                (invDerivConst_mono hC_den (by omega)) (by positivity))
            have hb2 : ‖iteratedFDeriv ℝ (i - j) (fun x => (denom x)⁻¹) u‖ ≤
                invDerivConst C_den m * D ^ (i - j) :=
              (ih (i - j) (by omega) u).trans (mul_le_mul_of_nonneg_right
                (invDerivConst_mono hC_den (by omega)) (by positivity))
            calc
              (i.choose j : ℝ) * ‖iteratedFDeriv ℝ j (fun x => (denom x)⁻¹) u‖ *
                  ‖iteratedFDeriv ℝ (i - j) (fun x => (denom x)⁻¹) u‖ ≤
                  (i.choose j : ℝ) * (invDerivConst C_den m * D ^ j) *
                    (invDerivConst C_den m * D ^ (i - j)) := by
                refine mul_le_mul ?_ hb2 (norm_nonneg _) (by positivity)
                exact mul_le_mul_of_nonneg_left hb1 (Nat.cast_nonneg _)
              _ = (i.choose j : ℝ) * ((invDerivConst C_den m) ^ 2 * (D ^ j * D ^ (i - j))) := by
                ring
              _ = (i.choose j : ℝ) * ((invDerivConst C_den m) ^ 2 * D ^ i) := by
                rw [← pow_add, Nat.add_sub_of_le hj_le]
          refine hsum_j.trans ?_
          rw [← Finset.sum_mul]
          have hbin : (∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ)) = (2 : ℝ) ^ i := by
            exact_mod_cast Nat.sum_range_choose i
          rw [hbin]
          have h2pow : (2 : ℝ) ^ i ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hi_le
          have hrest : 0 ≤ (invDerivConst C_den m) ^ 2 * D ^ i := by positivity
          calc
            (2 : ℝ) ^ i * ((invDerivConst C_den m) ^ 2 * D ^ i) ≤
                (2 : ℝ) ^ m * ((invDerivConst C_den m) ^ 2 * D ^ i) :=
              mul_le_mul_of_nonneg_right h2pow hrest
            _ = (2 : ℝ) ^ m * (invDerivConst C_den m) ^ 2 * D ^ i := by ring
        have hfd : ‖iteratedFDeriv ℝ (m - i) (fderiv ℝ denom) u‖ ≤
            (∑ r ∈ Finset.range (m + 2), C_den r) * D ^ (m - i + 1) := by
          rw [norm_iteratedFDeriv_fderiv]
          refine (hden_deriv (m - i + 1) u).trans ?_
          have hle_sum : C_den (m - i + 1) ≤ ∑ r ∈ Finset.range (m + 2), C_den r :=
            Finset.single_le_sum (fun r _ => le_trans zero_le_one (hC_den r))
              (Finset.mem_range.mpr (by omega))
          exact mul_le_mul_of_nonneg_right hle_sum (by positivity)
        calc
          (m.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fun x => -(denom x)⁻¹ * (denom x)⁻¹) u‖ *
              ‖iteratedFDeriv ℝ (m - i) (fderiv ℝ denom) u‖ ≤
              (m.choose i : ℝ) * ((2 : ℝ) ^ m * (invDerivConst C_den m) ^ 2 * D ^ i) *
                ((∑ r ∈ Finset.range (m + 2), C_den r) * D ^ (m - i + 1)) := by
            refine mul_le_mul ?_ hfd (norm_nonneg _) (by positivity)
            exact mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg _)
          _ = (m.choose i : ℝ) * ((2 : ℝ) ^ m * (invDerivConst C_den m) ^ 2 *
                (∑ r ∈ Finset.range (m + 2), C_den r) * (D ^ i * D ^ (m - i + 1))) := by ring
          _ = (m.choose i : ℝ) * ((2 : ℝ) ^ m * (invDerivConst C_den m) ^ 2 *
                (∑ r ∈ Finset.range (m + 2), C_den r) * D ^ (m + 1)) := by
            rw [← pow_add]
            have hexp : i + (m - i + 1) = m + 1 := by omega
            rw [hexp]
      refine (Finset.sum_le_sum hterm_le).trans ?_
      rw [← Finset.sum_mul]
      have hbin : (∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ)) = (2 : ℝ) ^ m := by
        exact_mod_cast Nat.sum_range_choose m
      rw [hbin]
      have h4 : (2 : ℝ) ^ m * (2 : ℝ) ^ m = (4 : ℝ) ^ m := by
        rw [← mul_pow]; norm_num
      simp only [invDerivConst]
      have hDp : 0 ≤ D ^ (m + 1) := by positivity
      calc
        (2 : ℝ) ^ m * ((2 : ℝ) ^ m * (invDerivConst C_den m) ^ 2 *
            (∑ r ∈ Finset.range (m + 2), C_den r) * D ^ (m + 1)) =
            ((4 : ℝ) ^ m * (invDerivConst C_den m) ^ 2 *
              (∑ r ∈ Finset.range (m + 2), C_den r)) * D ^ (m + 1) := by
          rw [← h4]; ring
        _ ≤ (invDerivConst C_den m +
              (4 : ℝ) ^ m * (invDerivConst C_den m) ^ 2 *
                (∑ r ∈ Finset.range (m + 2), C_den r)) * D ^ (m + 1) := by
          have : 0 ≤ invDerivConst C_den m := le_trans zero_le_one hKm_ge1
          nlinarith

private lemma exists_capPartition_d (d : ℕ) :
    ∃ C_cap : ℕ → ℝ, (∀ m : ℕ, 1 ≤ C_cap m) ∧
      ∀ (D : ℝ), 10 ≤ D →
        ∃ (Θ : Finset (Space d)) (ψ : Space d → Space d → ℝ),
          IsMaximalSeparated (1 / D) Θ ∧
          (∀ θ ∈ Θ, ContDiff ℝ (∞ : WithTop ℕ∞) (ψ θ)) ∧
          (∀ θ ∈ Θ, ∀ u, 0 ≤ ψ θ u) ∧
          (∀ θ ∈ Θ, ∀ u, ψ θ u ≠ 0 → ‖u - θ‖ ≤ 2 / D) ∧
          (∀ u, ∑ θ ∈ Θ, ψ θ u ≤ 1) ∧
          (∀ u ∈ unitSphere d, ∑ θ ∈ Θ, ψ θ u = 1) ∧
          (∀ m : ℕ, ∀ u : Space d,
            ∑ θ ∈ Θ, ‖iteratedFDeriv ℝ m (ψ θ) u‖ ≤ C_cap m * D ^ m) := by
  have hb0_cd : ContDiff ℝ (∞ : WithTop ℕ∞) ((capBumpD d) : Space d → ℝ) := (capBumpD d).contDiff
  have hb0_cs : HasCompactSupport ((capBumpD d) : Space d → ℝ) := (capBumpD d).hasCompactSupport
  have hη_cd : ContDiff ℝ (∞ : WithTop ℕ∞) (radBump1d : ℝ → ℝ) := radBump1d.contDiff
  have hη_cs : HasCompactSupport (radBump1d : ℝ → ℝ) := radBump1d.hasCompactSupport
  have hq0_cd : ContDiff ℝ (∞ : WithTop ℕ∞) (fun u : Space d => ‖u‖ ^ 2 - 1) := by
    have hsq : (fun u : Space d => ‖u‖ ^ 2 - 1) = fun u => inner ℝ u u - 1 := by
      funext u; rw [real_inner_self_eq_norm_sq]
    rw [hsq]
    exact (contDiff_id.inner ℝ contDiff_id).sub contDiff_const
  choose B0 hB0_ge1 hB0_le using fun m =>
    exists_bound_iteratedFDeriv_compact hb0_cd hb0_cs m
  choose Bη hBη_ge1 hBη_le using fun m =>
    exists_bound_iteratedFDeriv_compact hη_cd hη_cs m
  choose Kq hKq_ge1 hKq_le using fun m =>
    exists_bound_iteratedFDeriv_on_closedBall hq0_cd 2 m
  let B0_max : ℕ → ℝ := fun m => ∑ i ∈ Finset.range (m + 1), B0 i
  let Bη_max : ℕ → ℝ := fun m => ∑ i ∈ Finset.range (m + 1), Bη i
  let Kq_max : ℕ → ℝ := fun m => ∑ i ∈ Finset.range (m + 1), Kq i
  have hB0_max_ge : ∀ m i, i ≤ m → B0 i ≤ B0_max m := fun m i hi =>
    Finset.single_le_sum (fun j _ => le_trans zero_le_one (hB0_ge1 j))
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
  have hBη_max_ge : ∀ m i, i ≤ m → Bη i ≤ Bη_max m := fun m i hi =>
    Finset.single_le_sum (fun j _ => le_trans zero_le_one (hBη_ge1 j))
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
  have hKq_max_ge : ∀ m i, i ≤ m → Kq i ≤ Kq_max m := fun m i hi =>
    Finset.single_le_sum (fun j _ => le_trans zero_le_one (hKq_ge1 j))
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
  have hKq_max_ge1 : ∀ m, 1 ≤ Kq_max m := fun m =>
    (hKq_ge1 0).trans (hKq_max_ge m 0 (Nat.zero_le m))
  let C_g : ℕ → ℝ := fun m => (m.factorial : ℝ) * B0_max m
  have hC_g_ge1 : ∀ m, 1 ≤ C_g m := by
    intro m
    have hf : (1 : ℝ) ≤ (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
    have hb : 1 ≤ B0_max m := (hB0_ge1 0).trans (hB0_max_ge m 0 (Nat.zero_le m))
    nlinarith
  let C_ext : ℕ → ℝ := fun m => 1 + (m.factorial : ℝ) * Bη_max m * (Kq_max m) ^ m
  have hC_ext_ge1 : ∀ m, 1 ≤ C_ext m := by
    intro m
    have hb : 0 ≤ Bη_max m := le_trans zero_le_one ((hBη_ge1 0).trans (hBη_max_ge m 0 (Nat.zero_le m)))
    have hk : 0 ≤ Kq_max m := le_trans zero_le_one (hKq_max_ge1 m)
    have hprod : 0 ≤ (m.factorial : ℝ) * Bη_max m * (Kq_max m) ^ m := by positivity
    dsimp only [C_ext]; linarith
  let C_den : ℕ → ℝ := fun m => ((5 : ℝ) ^ d) * C_g m + C_ext m
  have hC_den_ge1 : ∀ m, 1 ≤ C_den m := by
    intro m; dsimp only [C_den]
    have h1 := hC_g_ge1 m; have h2 := hC_ext_ge1 m; have h5 : 0 ≤ ((5 : ℝ) ^ d) * C_g m := by positivity
    linarith
  let C_inv : ℕ → ℝ := invDerivConst C_den
  have hC_inv_ge1 : ∀ m, 1 ≤ C_inv m := invDerivConst_ge_one hC_den_ge1
  let C_single : ℕ → ℝ := fun m =>
    ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * C_g i * C_inv (m - i)
  let C_cap : ℕ → ℝ := fun m => 1 + ((5 : ℝ) ^ d) * C_single m
  have hC_cap_ge1 : ∀ m, 1 ≤ C_cap m := by
    intro m; dsimp only [C_cap, C_single]
    have hsum : 0 ≤ ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * C_g i * C_inv (m - i) := by
      refine Finset.sum_nonneg fun i _ => ?_
      have h1 : 0 ≤ C_g i := le_trans zero_le_one (hC_g_ge1 i)
      have h2 : 0 ≤ C_inv (m - i) := le_trans zero_le_one (hC_inv_ge1 (m - i))
      positivity
    have h5 : 0 ≤ ((5 : ℝ) ^ d) * ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * C_g i * C_inv (m - i) := mul_nonneg (by positivity) hsum
    linarith
  refine ⟨C_cap, hC_cap_ge1, ?_⟩
  intro D hD
  have hD_pos : 0 < D := by linarith
  have hD_ge1 : 1 ≤ D := by linarith
  obtain ⟨Θ, hΘ_max⟩ := exists_maximalSeparated_d d hD
  rcases hΘ_max with ⟨hΘ_sph, hΘ_sep, hΘ_cov⟩
  let g : Space d → Space d → ℝ := fun θ u => (capBumpD d) (D • (u - θ))
  let S : Space d → ℝ := fun u => ∑ θ ∈ Θ, g θ u
  let h_rad : Space d → ℝ := fun u => radBump1d (D * (‖u‖ ^ 2 - 1))
  let g_ext : Space d → ℝ := fun u => 1 - h_rad u
  let denom : Space d → ℝ := fun u => S u + g_ext u
  let ψ : Space d → Space d → ℝ := fun θ u => g θ u * (denom u)⁻¹
  have hg_cd : ∀ θ, ContDiff ℝ (∞ : WithTop ℕ∞) (g θ) := fun θ =>
    hb0_cd.comp ((contDiff_id.sub contDiff_const).const_smul D)
  have hg_nonneg : ∀ θ u, 0 ≤ g θ u := fun θ u => (capBumpD d).nonneg
  have hS_cd : ContDiff ℝ (∞ : WithTop ℕ∞) S := ContDiff.sum fun θ _ => hg_cd θ
  have hS_nonneg : ∀ u, 0 ≤ S u := fun u => Finset.sum_nonneg fun θ _ => hg_nonneg θ u
  have hrad_cd : ContDiff ℝ (∞ : WithTop ℕ∞) h_rad :=
    hη_cd.comp (contDiff_const.mul hq0_cd)
  have hgext_cd : ContDiff ℝ (∞ : WithTop ℕ∞) g_ext := contDiff_const.sub hrad_cd
  have hden_cd : ContDiff ℝ (∞ : WithTop ℕ∞) denom := hS_cd.add hgext_cd
  have hgext_nonneg : ∀ u, 0 ≤ g_ext u := fun u => by
    dsimp only [g_ext, h_rad]; linarith [radBump1d.le_one (x := D * (‖u‖ ^ 2 - 1))]
  have hgext_sph : ∀ u ∈ unitSphere d, g_ext u = 0 := by
    intro u hu
    have hnorm : ‖u‖ = 1 := by simpa [unitSphere] using hu
    dsimp only [g_ext, h_rad]
    rw [hnorm, one_pow, sub_self, mul_zero]
    have h1 : radBump1d (0 : ℝ) = 1 :=
      radBump1d.one_of_mem_closedBall (by simp [radBump1d])
    linarith
  have hden_ge1 : ∀ u, 1 ≤ denom u := by
    intro u
    by_cases hcase : |‖u‖ ^ 2 - 1| < 1 / (2 * D)
    · have hu_norm_ge : 1 / 2 ≤ ‖u‖ := by
        have hlt : 1 - 1 / (2 * D) < ‖u‖ ^ 2 := by
          have := (abs_lt.mp hcase).1; linarith
        have hge : (1 / 2 : ℝ) ^ 2 ≤ ‖u‖ ^ 2 := by
          have : 1 / (2 * D) ≤ 1 / 20 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
          nlinarith
        nlinarith [norm_nonneg u]
      have hu_pos : 0 < ‖u‖ := by linarith
      let u0 : Space d := (‖u‖⁻¹) • u
      have hu0_sph : u0 ∈ unitSphere d := by
        rw [unitSphere, mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hu_pos), inv_mul_cancel₀ hu_pos.ne']
      obtain ⟨θ, hθ_mem, hθ_dist⟩ := hΘ_cov u0 hu0_sph
      have hu_u0 : ‖u - u0‖ = |‖u‖ - 1| := by
        have heq : u - u0 = (1 - ‖u‖⁻¹) • u := by
          dsimp only [u0]; rw [sub_smul, one_smul]
        rw [heq, norm_smul, Real.norm_eq_abs]
        calc
          |1 - ‖u‖⁻¹| * ‖u‖ = |1 - ‖u‖⁻¹| * |‖u‖| := by rw [abs_of_pos hu_pos]
          _ = |(1 - ‖u‖⁻¹) * ‖u‖| := (abs_mul _ _).symm
          _ = |‖u‖ - 1| := by congr 1; rw [sub_mul, one_mul, inv_mul_cancel₀ hu_pos.ne']
      have hdiff_le : |‖u‖ - 1| ≤ 1 / (2 * D) := by
        have hfac : |‖u‖ ^ 2 - 1| = |‖u‖ - 1| * (‖u‖ + 1) := by
          have : ‖u‖ ^ 2 - 1 = (‖u‖ - 1) * (‖u‖ + 1) := by ring
          rw [this, abs_mul, abs_of_pos (show 0 < ‖u‖ + 1 by linarith)]
        have h1 : |‖u‖ - 1| * (‖u‖ + 1) ≤ 1 / (2 * D) := by linarith
        have h2 : 1 ≤ ‖u‖ + 1 := by linarith
        nlinarith [abs_nonneg (‖u‖ - 1)]
      have hθu : ‖D • (u - θ)‖ ≤ 3 / 2 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hD_pos]
        have htri : ‖u - θ‖ ≤ ‖u - u0‖ + ‖u0 - θ‖ := by
          have : u - θ = (u - u0) + (u0 - θ) := by abel
          rw [this]; exact norm_add_le _ _
        have hle : ‖u - θ‖ ≤ 1 / (2 * D) + 1 / D := by linarith
        have hmul : D * (1 / (2 * D) + 1 / D) = 3 / 2 := by
          field_simp [hD_pos.ne']; ring
        nlinarith
      have hg1 : g θ u = 1 :=
        (capBumpD d).one_of_mem_closedBall (by
          rw [Metric.mem_closedBall, dist_zero_right]; exact hθu)
      have hS1 : 1 ≤ S u := by
        rw [← hg1]
        exact Finset.single_le_sum (fun θ' _ => hg_nonneg θ' u) hθ_mem
      have := hgext_nonneg u
      dsimp only [denom]; linarith
    · push Not at hcase
      have hge : 1 / 2 ≤ |D * (‖u‖ ^ 2 - 1)| := by
        rw [abs_mul, abs_of_pos hD_pos]
        have : D * (1 / (2 * D)) = 1 / 2 := by field_simp [hD_pos.ne']
        nlinarith
      have hzero : h_rad u = 0 := by
        dsimp only [h_rad]
        by_contra hne
        have hmem : D * (‖u‖ ^ 2 - 1) ∈ Function.support (radBump1d : ℝ → ℝ) := hne
        rw [radBump1d.support_eq, Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hmem
        dsimp only [radBump1d] at hmem
        linarith
      have hgext1 : g_ext u = 1 := by dsimp only [g_ext]; linarith
      have := hS_nonneg u
      dsimp only [denom]; linarith
  have hg_zero_of_far : ∀ θ u, 2 / D < ‖u - θ‖ → ∀ m, iteratedFDeriv ℝ m (g θ) u = 0 := by
    intro θ u hfar m
    have hev : g θ =ᶠ[nhds u] (0 : Space d → ℝ) := by
      have hrad_pos : 0 < 1 / (4 * D) := by positivity
      filter_upwards [Metric.ball_mem_nhds u hrad_pos] with v hv
      rw [Metric.mem_ball, dist_eq_norm] at hv
      have hv_far : 7 / (4 * D) ≤ ‖v - θ‖ := by
        have htri : ‖u - θ‖ ≤ ‖v - u‖ + ‖v - θ‖ := by
          have : u - θ = -(v - u) + (v - θ) := by abel
          rw [this]
          calc ‖-(v - u) + (v - θ)‖ ≤ ‖-(v - u)‖ + ‖v - θ‖ := norm_add_le _ _
            _ = ‖v - u‖ + ‖v - θ‖ := by rw [norm_neg]
        have : 2 / D - 1 / (4 * D) = 7 / (4 * D) := by field_simp [hD_pos.ne']; ring
        linarith
      dsimp only [g]
      by_contra hne
      have hmem : D • (v - θ) ∈ Function.support ((capBumpD d) : Space d → ℝ) := hne
      rw [(capBumpD d).support_eq, Metric.mem_ball, dist_zero_right, norm_smul,
        Real.norm_eq_abs, abs_of_pos hD_pos] at hmem
      dsimp only [capBumpD] at hmem
      have : D * (7 / (4 * D)) = 7 / 4 := by field_simp [hD_pos.ne']
      nlinarith
    rw [(hev.iteratedFDeriv ℝ m).self_of_nhds, iteratedFDeriv_zero_eq]
  have hψ_zero_of_far : ∀ θ u, 2 / D < ‖u - θ‖ → ∀ m, iteratedFDeriv ℝ m (ψ θ) u = 0 := by
    intro θ u hfar m
    have hev : ψ θ =ᶠ[nhds u] (0 : Space d → ℝ) := by
      have hrad_pos : 0 < 1 / (4 * D) := by positivity
      filter_upwards [Metric.ball_mem_nhds u hrad_pos] with v hv
      rw [Metric.mem_ball, dist_eq_norm] at hv
      have hv_far : 7 / (4 * D) ≤ ‖v - θ‖ := by
        have htri : ‖u - θ‖ ≤ ‖v - u‖ + ‖v - θ‖ := by
          have : u - θ = -(v - u) + (v - θ) := by abel
          rw [this]
          calc ‖-(v - u) + (v - θ)‖ ≤ ‖-(v - u)‖ + ‖v - θ‖ := norm_add_le _ _
            _ = ‖v - u‖ + ‖v - θ‖ := by rw [norm_neg]
        have : 2 / D - 1 / (4 * D) = 7 / (4 * D) := by field_simp [hD_pos.ne']; ring
        linarith
      have hgv : g θ v = 0 := by
        dsimp only [g]
        by_contra hne
        have hmem : D • (v - θ) ∈ Function.support ((capBumpD d) : Space d → ℝ) := hne
        rw [(capBumpD d).support_eq, Metric.mem_ball, dist_zero_right, norm_smul,
          Real.norm_eq_abs, abs_of_pos hD_pos] at hmem
        dsimp only [capBumpD] at hmem
        have : D * (7 / (4 * D)) = 7 / 4 := by field_simp [hD_pos.ne']
        nlinarith
      simp [ψ, hgv]
    rw [(hev.iteratedFDeriv ℝ m).self_of_nhds, iteratedFDeriv_zero_eq]
  have hg_deriv : ∀ θ m u, ‖iteratedFDeriv ℝ m (g θ) u‖ ≤ C_g m * D ^ m := by
    intro θ m u
    let aff : Space d → Space d := fun x => D • (x - θ)
    have haff_cd : ContDiff ℝ (∞ : WithTop ℕ∞) aff :=
      (contDiff_id.sub contDiff_const).const_smul D
    have haff_deriv : ∀ i, 1 ≤ i → i ≤ m → ‖iteratedFDeriv ℝ i aff u‖ ≤ D ^ i := by
      intro i hi1 _
      cases i with
      | zero => omega
      | succ i' =>
        cases i' with
        | zero =>
          have hf1 : HasFDerivAt aff (D • ContinuousLinearMap.id ℝ (Space d)) u := by
            have hsub : HasFDerivAt (fun x : Space d => x - θ)
                (ContinuousLinearMap.id ℝ (Space d)) u :=
              (hasFDerivAt_id u).sub_const θ
            exact hsub.const_smul D
          rw [norm_iteratedFDeriv_one, hf1.fderiv, norm_smul, Real.norm_eq_abs,
            abs_of_pos hD_pos, pow_one]
          have hid : ‖ContinuousLinearMap.id ℝ (Space d)‖ ≤ 1 :=
            ContinuousLinearMap.norm_id_le
          nlinarith
        | succ i'' =>
          have hf1 : fderiv ℝ aff = fun _ => D • ContinuousLinearMap.id ℝ (Space d) := by
            funext x
            have hsub : HasFDerivAt (fun z : Space d => z - θ)
                (ContinuousLinearMap.id ℝ (Space d)) x :=
              (hasFDerivAt_id x).sub_const θ
            exact (hsub.const_smul D).fderiv
          rw [← norm_iteratedFDeriv_fderiv, hf1, iteratedFDeriv_succ_const, Pi.zero_apply, norm_zero]
          positivity
    exact norm_iteratedFDeriv_comp_le hb0_cd haff_cd
      (mod_cast (le_top : (m : ℕ∞) ≤ ⊤)) u
      (C := B0_max m) (D := D)
      (fun i hi => (hB0_le i (aff u)).trans (hB0_max_ge m i hi))
      haff_deriv
  have hgext_deriv : ∀ m u, ‖iteratedFDeriv ℝ m g_ext u‖ ≤ C_ext m * D ^ m := by
    intro m u
    have hrad_deriv : ‖iteratedFDeriv ℝ m h_rad u‖ ≤
        (m.factorial : ℝ) * Bη_max m * (Kq_max m) ^ m * D ^ m := by
      by_cases hu2 : ‖u‖ ≤ 2
      · let qD : Space d → ℝ := fun x => D * (‖x‖ ^ 2 - 1)
        have hqD_cd : ContDiff ℝ (∞ : WithTop ℕ∞) qD := contDiff_const.mul hq0_cd
        have hqD_deriv : ∀ i, 1 ≤ i → i ≤ m →
            ‖iteratedFDeriv ℝ i qD u‖ ≤ (Kq_max m * D) ^ i := by
          intro i hi1 him
          have hsmul : qD = fun x => D • (‖x‖ ^ 2 - 1) := by funext x; simp [qD]
          rw [hsmul, iteratedFDeriv_const_smul_apply'
            (hq0_cd.of_le (mod_cast (le_top : (i : ℕ∞) ≤ ⊤))).contDiffAt,
            norm_smul, Real.norm_eq_abs, abs_of_pos hD_pos]
          have h1 : ‖iteratedFDeriv ℝ i (fun x : Space d => ‖x‖ ^ 2 - 1) u‖ ≤ Kq_max m :=
            (hKq_le i u hu2).trans (hKq_max_ge m i him)
          have hbase_ge1 : 1 ≤ Kq_max m * D := by
            have := hKq_max_ge1 m; nlinarith
          have hpow : Kq_max m * D ≤ (Kq_max m * D) ^ i := by
            calc Kq_max m * D = (Kq_max m * D) ^ 1 := (pow_one _).symm
              _ ≤ (Kq_max m * D) ^ i := pow_le_pow_right₀ hbase_ge1 hi1
          nlinarith
        have hcomp := norm_iteratedFDeriv_comp_le hη_cd hqD_cd
          (mod_cast (le_top : (m : ℕ∞) ≤ ⊤)) u
          (C := Bη_max m) (D := Kq_max m * D)
          (fun i hi => (hBη_le i (qD u)).trans (hBη_max_ge m i hi))
          hqD_deriv
        rw [mul_pow] at hcomp
        change ‖iteratedFDeriv ℝ m (radBump1d ∘ qD) u‖ ≤ _
        simpa [mul_assoc] using hcomp
      · push Not at hu2
        have hev : h_rad =ᶠ[nhds u] (0 : Space d → ℝ) := by
          filter_upwards [Metric.ball_mem_nhds u (show (0 : ℝ) < 1 / 2 by norm_num)] with v hv
          rw [Metric.mem_ball, dist_eq_norm] at hv
          have hv_ge : 3 / 2 < ‖v‖ := by
            have htri : ‖u‖ - ‖v‖ ≤ ‖v - u‖ := by
              rw [norm_sub_rev]
              exact norm_sub_norm_le u v
            linarith
          have hq_big : 1 / 2 < D * (‖v‖ ^ 2 - 1) := by
            have h1 : 5 / 4 < ‖v‖ ^ 2 - 1 := by nlinarith
            nlinarith
          dsimp only [h_rad]
          by_contra hne
          have hmem : D * (‖v‖ ^ 2 - 1) ∈ Function.support (radBump1d : ℝ → ℝ) := hne
          rw [radBump1d.support_eq, Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hmem
          dsimp only [radBump1d] at hmem
          linarith [le_abs_self (D * (‖v‖ ^ 2 - 1))]
        rw [(hev.iteratedFDeriv ℝ m).self_of_nhds, iteratedFDeriv_zero_eq, norm_zero]
        have hb : 0 ≤ Bη_max m := le_trans zero_le_one
          ((hBη_ge1 0).trans (hBη_max_ge m 0 (Nat.zero_le m)))
        have hk : 0 ≤ Kq_max m := le_trans zero_le_one (hKq_max_ge1 m)
        positivity
    cases m with
    | zero =>
      simp only [norm_iteratedFDeriv_zero, pow_zero, mul_one, Real.norm_eq_abs]
      have h0 := hgext_nonneg u
      have h1 : g_ext u ≤ 1 := by
        dsimp only [g_ext, h_rad]; linarith [radBump1d.nonneg (x := D * (‖u‖ ^ 2 - 1))]
      rw [abs_of_nonneg h0]
      exact h1.trans (hC_ext_ge1 0)
    | succ m =>
      have heq : iteratedFDeriv ℝ (m + 1) g_ext u = -iteratedFDeriv ℝ (m + 1) h_rad u := by
        have hsub : g_ext = (fun _ : Space d => (1 : ℝ)) - h_rad := rfl
        rw [hsub, iteratedFDeriv_sub_apply contDiff_const.contDiffAt
          (hrad_cd.of_le (mod_cast (le_top : ((m + 1 : ℕ) : ℕ∞) ≤ ⊤))).contDiffAt]
        rw [iteratedFDeriv_succ_const, Pi.zero_apply, zero_sub]
      rw [heq, norm_neg]
      refine hrad_deriv.trans ?_
      dsimp only [C_ext]
      have hDp : 0 ≤ D ^ (m + 1) := by positivity
      nlinarith
  have hden_deriv : ∀ m u, ‖iteratedFDeriv ℝ m denom u‖ ≤ C_den m * D ^ m := by
    intro m u
    have hS_deriv : ‖iteratedFDeriv ℝ m S u‖ ≤ ((5 : ℝ) ^ d) * C_g m * D ^ m := by
      have hcd_at : ∀ θ ∈ Θ, ContDiffAt ℝ m (g θ) u := fun θ _ =>
        ((hg_cd θ).of_le (mod_cast (le_top : (m : ℕ∞) ≤ ⊤))).contDiffAt
      change ‖iteratedFDeriv ℝ m (fun x => ∑ θ ∈ Θ, g θ x) u‖ ≤ _
      rw [iteratedFDeriv_fun_sum_apply hcd_at]
      refine (norm_sum_le Θ _).trans ?_
      let near := Θ.filter (fun θ => ‖u - θ‖ ≤ ((2 : ℕ) : ℝ) / D)
      have hsum_eq : ∑ θ ∈ Θ, ‖iteratedFDeriv ℝ m (g θ) u‖ =
          ∑ θ ∈ near, ‖iteratedFDeriv ℝ m (g θ) u‖ := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun θ hθ hnot => ?_
        have hfar : 2 / D < ‖u - θ‖ := by
          have : ¬‖u - θ‖ ≤ ((2 : ℕ) : ℝ) / D := fun h =>
            hnot (Finset.mem_filter.mpr ⟨hθ, h⟩)
          push Not at this; simpa using this
        rw [hg_zero_of_far θ u hfar m, norm_zero]
      rw [hsum_eq]
      calc
        ∑ θ ∈ near, ‖iteratedFDeriv ℝ m (g θ) u‖ ≤ ∑ _θ ∈ near, C_g m * D ^ m :=
          Finset.sum_le_sum fun θ _ => hg_deriv θ m u
        _ = (near.card : ℝ) * (C_g m * D ^ m) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((5 : ℝ) ^ d) * (C_g m * D ^ m) := by
          have hcard : (near.card : ℝ) ≤ ((5 : ℝ) ^ d) := by
            have := sep_ball_card_le hD hΘ_sep u 2
            have h5 : (2 * 2 + 1 : ℕ) = 5 := rfl
            rw [h5] at this
            exact_mod_cast this
          have hCg0 : 0 ≤ C_g m * D ^ m :=
            mul_nonneg (le_trans zero_le_one (hC_g_ge1 m)) (by positivity)
          exact mul_le_mul_of_nonneg_right hcard hCg0
        _ = ((5 : ℝ) ^ d) * C_g m * D ^ m := by ring
    change ‖iteratedFDeriv ℝ m (S + g_ext) u‖ ≤ _
    rw [iteratedFDeriv_add_apply
      (hS_cd.of_le (mod_cast (le_top : (m : ℕ∞) ≤ ⊤))).contDiffAt
      (hgext_cd.of_le (mod_cast (le_top : (m : ℕ∞) ≤ ⊤))).contDiffAt]
    refine (norm_add_le _ _).trans ?_
    have hge := hgext_deriv m u
    dsimp only [C_den]
    linarith
  have hinv_cd : ContDiff ℝ (∞ : WithTop ℕ∞) (fun x => (denom x)⁻¹) :=
    hden_cd.inv fun x => (lt_of_lt_of_le zero_lt_one (hden_ge1 x)).ne'
  have hinv_deriv := norm_iteratedFDeriv_inv_bound C_den hC_den_ge1 hD_ge1 hden_cd hden_ge1 hden_deriv
  refine ⟨Θ, ψ, ⟨hΘ_sph, hΘ_sep, hΘ_cov⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro θ _
    exact (hg_cd θ).mul hinv_cd
  · intro θ _ u
    exact mul_nonneg (hg_nonneg θ u) (inv_nonneg.mpr (le_trans zero_le_one (hden_ge1 u)))
  · intro θ _ u hne
    by_contra hfar
    push Not at hfar
    have h0 := hψ_zero_of_far θ u hfar 0
    have hψ0 : ψ θ u = 0 := by
      have hn : ‖iteratedFDeriv ℝ 0 (ψ θ) u‖ = 0 := by rw [h0, norm_zero]
      rw [norm_iteratedFDeriv_zero, norm_eq_zero] at hn
      exact hn
    exact hne hψ0
  · intro u
    dsimp only [ψ]
    rw [← Finset.sum_mul]
    have hpos : 0 < denom u := lt_of_lt_of_le zero_lt_one (hden_ge1 u)
    rw [mul_inv_le_iff₀ hpos, one_mul]
    dsimp only [denom, S]
    linarith [hgext_nonneg u]
  · intro u hu
    dsimp only [ψ]
    rw [← Finset.sum_mul]
    have hpos : 0 < denom u := lt_of_lt_of_le zero_lt_one (hden_ge1 u)
    have hden_eq : denom u = S u := by
      dsimp only [denom]; rw [hgext_sph u hu, add_zero]
    rw [hden_eq]
    exact mul_inv_cancel₀ (by linarith [hden_eq ▸ hpos])
  · intro m u
    let near := Θ.filter (fun θ => ‖u - θ‖ ≤ ((2 : ℕ) : ℝ) / D)
    have hsum_eq : ∑ θ ∈ Θ, ‖iteratedFDeriv ℝ m (ψ θ) u‖ =
        ∑ θ ∈ near, ‖iteratedFDeriv ℝ m (ψ θ) u‖ := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun θ hθ hnot => ?_
      have hfar : 2 / D < ‖u - θ‖ := by
        have : ¬‖u - θ‖ ≤ ((2 : ℕ) : ℝ) / D := fun h =>
          hnot (Finset.mem_filter.mpr ⟨hθ, h⟩)
        push Not at this; simpa using this
      rw [hψ_zero_of_far θ u hfar m, norm_zero]
    rw [hsum_eq]
    have hsingle : ∀ θ ∈ near, ‖iteratedFDeriv ℝ m (ψ θ) u‖ ≤ C_single m * D ^ m := by
      intro θ _
      have hleib := norm_iteratedFDeriv_mul_le (hg_cd θ) hinv_cd u
        (mod_cast (le_top : (m : ℕ∞) ≤ ⊤))
      refine hleib.trans ?_
      dsimp only [C_single]
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i hi => ?_
      have hi_le : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hb1 := hg_deriv θ i u
      have hb2 := hinv_deriv (m - i) u
      have h1 : 0 ≤ C_g i := le_trans zero_le_one (hC_g_ge1 i)
      have h2 : 0 ≤ C_inv (m - i) := le_trans zero_le_one (hC_inv_ge1 (m - i))
      calc
        (m.choose i : ℝ) * ‖iteratedFDeriv ℝ i (g θ) u‖ *
            ‖iteratedFDeriv ℝ (m - i) (fun x => (denom x)⁻¹) u‖ ≤
            (m.choose i : ℝ) * (C_g i * D ^ i) * (C_inv (m - i) * D ^ (m - i)) := by
          refine mul_le_mul ?_ hb2 (norm_nonneg _) (by positivity)
          exact mul_le_mul_of_nonneg_left hb1 (Nat.cast_nonneg _)
        _ = (m.choose i : ℝ) * C_g i * C_inv (m - i) * (D ^ i * D ^ (m - i)) := by ring
        _ = (m.choose i : ℝ) * C_g i * C_inv (m - i) * D ^ m := by
          rw [← pow_add, Nat.add_sub_of_le hi_le]
    calc
      ∑ θ ∈ near, ‖iteratedFDeriv ℝ m (ψ θ) u‖ ≤ ∑ _θ ∈ near, C_single m * D ^ m :=
        Finset.sum_le_sum hsingle
      _ = (near.card : ℝ) * (C_single m * D ^ m) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((5 : ℝ) ^ d) * (C_single m * D ^ m) := by
        have hcard : (near.card : ℝ) ≤ ((5 : ℝ) ^ d) := by
          have := sep_ball_card_le hD hΘ_sep u 2
          have h5 : (2 * 2 + 1 : ℕ) = 5 := rfl
          rw [h5] at this
          exact_mod_cast this
        have hCs0 : 0 ≤ C_single m * D ^ m := by
          have : 0 ≤ C_single m := by
            dsimp only [C_single]
            refine Finset.sum_nonneg fun i _ => ?_
            have h1 : 0 ≤ C_g i := le_trans zero_le_one (hC_g_ge1 i)
            have h2 : 0 ≤ C_inv (m - i) := le_trans zero_le_one (hC_inv_ge1 (m - i))
            positivity
          exact mul_nonneg this (by positivity)
        exact mul_le_mul_of_nonneg_right hcard hCs0
      _ ≤ C_cap m * D ^ m := by
        dsimp only [C_cap]
        have : 0 ≤ D ^ m := by positivity
        nlinarith

end

end CapHD
end

section
open Finset Set Classical ZeroLossLocalSmoothing
open scoped BigOperators

namespace Regime2BallsHD

noncomputable section

/-- Greedy Vitali covering for a finite family of points `x : ι → Param d` with nonnegative weights
`α : ι → ℝ` and assigned radii `rad : ι → ℝ` (`0 < rad i`). Produces a sub-finset `sel ⊆ s` of
pairwise disjoint balls `‖x i - x j‖ ≥ rad i + rad j` such that every `k ∈ s` lies within
`3 * rad i` of some `i ∈ sel` with `rad k ≤ rad i`. -/
private lemma greedy_disjoint_balls {d : ℕ} {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (x : ι → Param d) (rad : ι → ℝ)
    (hrad : ∀ i ∈ s, 0 < rad i) :
    ∃ sel : Finset ι, sel ⊆ s ∧
      (∀ i ∈ sel, ∀ j ∈ sel, i ≠ j →
        rad i + rad j ≤ euclidParamNorm (x i - x j)) ∧
      (∀ k ∈ s, ∃ i ∈ sel, rad k ≤ rad i ∧
        euclidParamNorm (x k - x i) < 2 * rad i) := by
  classical
  -- Strong induction on `s.card`
  have haux : ∀ n : ℕ, ∀ s : Finset ι, s.card ≤ n → (∀ i ∈ s, 0 < rad i) →
      ∃ sel : Finset ι, sel ⊆ s ∧
        (∀ i ∈ sel, ∀ j ∈ sel, i ≠ j → rad i + rad j ≤ euclidParamNorm (x i - x j)) ∧
        (∀ k ∈ s, ∃ i ∈ sel, rad k ≤ rad i ∧ euclidParamNorm (x k - x i) < 2 * rad i) := by
    intro n
    induction n with
    | zero =>
      intro s hcard _
      have hs : s = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
      subst hs
      exact ⟨∅, Finset.Subset.refl _, fun _ h => (Finset.notMem_empty _ h).elim,
        fun _ h => (Finset.notMem_empty _ h).elim⟩
    | succ n ih =>
      intro s hcard hrad
      by_cases hempty : s = ∅
      · subst hempty
        exact ⟨∅, Finset.Subset.refl _, fun _ h => (Finset.notMem_empty _ h).elim,
          fun _ h => (Finset.notMem_empty _ h).elim⟩
      · have hne : s.Nonempty := Finset.nonempty_iff_ne_empty.mpr hempty
        obtain ⟨i₀, hi₀_mem, hi₀_max⟩ := Finset.exists_max_image s rad hne
        let s' : Finset ι := s.filter (fun k => rad i₀ + rad k ≤ euclidParamNorm (x i₀ - x k))
        have hi₀_not : i₀ ∉ s' := by
          simp only [s', Finset.mem_filter, sub_self]
          intro h
          have h0 : euclidParamNorm (0 : Param d) = 0 := by simp [euclidParamNorm]
          rw [h0] at h
          linarith [hrad i₀ hi₀_mem]
        have hs'_sub : s' ⊆ s := Finset.filter_subset _ _
        have hs'_card : s'.card ≤ n := by
          have hlt : s'.card < s.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
            ⟨hs'_sub, fun heq => hi₀_not (heq ▸ hi₀_mem)⟩)
          omega
        obtain ⟨sel', hsel'_sub, hsel'_disj, hsel'_cov⟩ :=
          ih s' hs'_card (fun i hi => hrad i (hs'_sub hi))
        refine ⟨insert i₀ sel', ?_, ?_, ?_⟩
        · exact Finset.insert_subset hi₀_mem (hsel'_sub.trans hs'_sub)
        · intro i hi j hj hij
          rcases Finset.mem_insert.mp hi with rfl | hi'
          · rcases Finset.mem_insert.mp hj with rfl | hj'
            · exact (hij rfl).elim
            · exact (Finset.mem_filter.mp (hsel'_sub hj')).2
          · rcases Finset.mem_insert.mp hj with rfl | hj'
            · have hsymm : euclidParamNorm (x i - x j) = euclidParamNorm (x j - x i) := by
                unfold euclidParamNorm
                rw [show (x i - x j).1 = -((x j - x i).1) by simp [Prod.fst_sub],
                  show (x i - x j).2 = -((x j - x i).2) by simp [Prod.snd_sub],
                  norm_neg, neg_sq]
              rw [hsymm, add_comm]
              exact (Finset.mem_filter.mp (hsel'_sub hi')).2
            · exact hsel'_disj i hi' j hj' hij
        · intro k hk
          by_cases hks' : k ∈ s'
          · obtain ⟨i, hi, hri, hdist⟩ := hsel'_cov k hks'
            exact ⟨i, Finset.mem_insert_of_mem hi, hri, hdist⟩
          · refine ⟨i₀, Finset.mem_insert_self i₀ sel', hi₀_max k hk, ?_⟩
            have hlt : euclidParamNorm (x i₀ - x k) < rad i₀ + rad k := by
              by_contra hge
              push Not at hge
              exact hks' (Finset.mem_filter.mpr ⟨hk, hge⟩)
            have hsymm : euclidParamNorm (x k - x i₀) = euclidParamNorm (x i₀ - x k) := by
              unfold euclidParamNorm
              rw [show (x k - x i₀).1 = -((x i₀ - x k).1) by simp [Prod.fst_sub],
                show (x k - x i₀).2 = -((x i₀ - x k).2) by simp [Prod.snd_sub],
                norm_neg, neg_sq]
            rw [hsymm]
            linarith [hi₀_max k hk, hrad i₀ hi₀_mem]
  exact haux s.card s le_rfl hrad

/-- Triangle inequality for `euclidParamNorm`. -/
private lemma euclidParamNorm_add_le {d : ℕ} (P Q : Param d) :
    euclidParamNorm (P + Q) ≤ euclidParamNorm P + euclidParamNorm Q := by
  unfold euclidParamNorm
  have h1 : ‖(P + Q).1‖ ≤ ‖P.1‖ + ‖Q.1‖ := norm_add_le P.1 Q.1
  have h2 : |(P + Q).2| ≤ |P.2| + |Q.2| := abs_add_le P.2 Q.2
  have hsq : ‖(P + Q).1‖ ^ 2 + (P + Q).2 ^ 2 ≤
      (Real.sqrt (‖P.1‖ ^ 2 + P.2 ^ 2) + Real.sqrt (‖Q.1‖ ^ 2 + Q.2 ^ 2)) ^ 2 := by
    have hcs : ‖P.1‖ * ‖Q.1‖ + |P.2| * |Q.2| ≤
        Real.sqrt (‖P.1‖ ^ 2 + P.2 ^ 2) * Real.sqrt (‖Q.1‖ ^ 2 + Q.2 ^ 2) := by
      have hsq_cs : (‖P.1‖ * ‖Q.1‖ + |P.2| * |Q.2|) ^ 2 ≤
          (‖P.1‖ ^ 2 + P.2 ^ 2) * (‖Q.1‖ ^ 2 + Q.2 ^ 2) := by
        have hdiff : (‖P.1‖ ^ 2 + P.2 ^ 2) * (‖Q.1‖ ^ 2 + Q.2 ^ 2) -
            (‖P.1‖ * ‖Q.1‖ + |P.2| * |Q.2|) ^ 2 = (‖P.1‖ * |Q.2| - |P.2| * ‖Q.1‖) ^ 2 := by
          have hp : |P.2| ^ 2 = P.2 ^ 2 := sq_abs _
          have hq : |Q.2| ^ 2 = Q.2 ^ 2 := sq_abs _
          nlinarith [hp, hq]
        nlinarith [sq_nonneg (‖P.1‖ * |Q.2| - |P.2| * ‖Q.1‖)]
      rw [← Real.sqrt_mul (by positivity)]
      exact (Real.le_sqrt (by positivity) (by positivity)).mpr hsq_cs
    have h1sq : ‖(P + Q).1‖ ^ 2 ≤ (‖P.1‖ + ‖Q.1‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    have h2sq : (P + Q).2 ^ 2 ≤ (|P.2| + |Q.2|) ^ 2 := by
      rw [← sq_abs (P + Q).2]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
    have hp : |P.2| ^ 2 = P.2 ^ 2 := sq_abs _
    have hq : |Q.2| ^ 2 = Q.2 ^ 2 := sq_abs _
    have hs1 : Real.sqrt (‖P.1‖ ^ 2 + P.2 ^ 2) ^ 2 = ‖P.1‖ ^ 2 + P.2 ^ 2 := Real.sq_sqrt (by positivity)
    have hs2 : Real.sqrt (‖Q.1‖ ^ 2 + Q.2 ^ 2) ^ 2 = ‖Q.1‖ ^ 2 + Q.2 ^ 2 := Real.sq_sqrt (by positivity)
    nlinarith
  exact (Real.sqrt_le_left (by positivity)).mpr hsq

/-- Disjoint dense balls obey `∑_{i ∈ sel} rad i ≤ A⁻¹ * ∑_{k ∈ all} α k`. -/
private lemma disjoint_dense_balls_radius_sum {d : ℕ} {ι : Type*} [DecidableEq ι]
    (all sel : Finset ι) (x : ι → Param d) (α : ι → ℝ) (rad : ι → ℝ) (A : ℝ)
    (hA : 0 < A) (hα : ∀ k ∈ all, 0 ≤ α k)
    (hdisj : ∀ i ∈ sel, ∀ j ∈ sel, i ≠ j → rad i + rad j ≤ euclidParamNorm (x i - x j))
    (hdense : ∀ i ∈ sel, A * rad i ≤ ∑ k ∈ all.filter (fun k => euclidParamNorm (x k - x i) < rad i), α k) :
    ∑ i ∈ sel, rad i ≤ A⁻¹ * ∑ k ∈ all, α k := by
  have hball_disj : ∀ i ∈ sel, ∀ j ∈ sel, i ≠ j →
      Disjoint (all.filter (fun k => euclidParamNorm (x k - x i) < rad i))
               (all.filter (fun k => euclidParamNorm (x k - x j) < rad j)) := by
    intro i hi j hj hij
    rw [Finset.disjoint_left]
    intro k hki hkj
    have h1 : euclidParamNorm (x k - x i) < rad i := (Finset.mem_filter.mp hki).2
    have h2 : euclidParamNorm (x k - x j) < rad j := (Finset.mem_filter.mp hkj).2
    have htri : euclidParamNorm (x i - x j) ≤ euclidParamNorm (x k - x i) + euclidParamNorm (x k - x j) := by
      have heq : x i - x j = (x k - x j) + (-(x k - x i)) := by abel
      rw [heq, add_comm]
      have hneg : euclidParamNorm (-(x k - x i)) = euclidParamNorm (x k - x i) := by
        unfold euclidParamNorm
        rw [show (-(x k - x i)).1 = -((x k - x i).1) from rfl,
          show (-(x k - x i)).2 = -((x k - x i).2) from rfl, norm_neg, neg_sq]
      rw [← hneg]
      exact euclidParamNorm_add_le _ _
    linarith [hdisj i hi j hj hij]
  have hpd : (sel : Set ι).PairwiseDisjoint (fun i => all.filter (fun k => euclidParamNorm (x k - x i) < rad i)) :=
    fun i hi j hj hij => hball_disj i hi j hj hij
  have hsum_le : ∑ i ∈ sel, A * rad i ≤ ∑ k ∈ all, α k := by
    calc ∑ i ∈ sel, A * rad i
        ≤ ∑ i ∈ sel, ∑ k ∈ all.filter (fun k => euclidParamNorm (x k - x i) < rad i), α k :=
          Finset.sum_le_sum hdense
      _ = ∑ k ∈ sel.biUnion (fun i => all.filter (fun k => euclidParamNorm (x k - x i) < rad i)), α k :=
          (Finset.sum_biUnion hpd).symm
      _ ≤ ∑ k ∈ all, α k :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.biUnion_subset.mpr (fun _ _ => Finset.filter_subset _ _))
            (fun k hk _ => hα k hk)
  rw [← Finset.mul_sum] at hsum_le
  rw [inv_mul_eq_div, le_div_iff₀ hA, mul_comm]
  exact hsum_le

/-- For `d ≥ 4` (`s = (d - 1) / 2 ≥ 3 / 2 > 1`), if a center `x₀` is non-dense on `[H₀, T]`
(every ball `B(x₀, H)` with `H₀ ≤ H ≤ T` has mass `≤ A * H`), then the decay kernel
`∑_{k ∈ all, |x k - x₀| < T} α k * (1 + |x k - x₀|)^{-s}` is bounded by `C * A * H₀`! -/
private lemma non_dense_dyadic_sum {d : ℕ} (hd : 4 ≤ d) {ι : Type*} [DecidableEq ι]
    (all : Finset ι) (x : ι → Param d) (α : ι → ℝ) (x₀ : Param d) (A H₀ T : ℝ)
    (hA : 0 < A) (hH₀ : 1 ≤ H₀) (hT : H₀ ≤ T)
    (hα : ∀ k ∈ all, 0 ≤ α k)
    (hnondense : ∀ H : ℝ, H₀ ≤ H → H ≤ T →
      ∑ k ∈ all.filter (fun k => euclidParamNorm (x k - x₀) < H), α k ≤ A * H) :
    ∑ k ∈ all.filter (fun k => euclidParamNorm (x k - x₀) < T),
      α k * (1 + euclidParamNorm (x k - x₀)) ^ (-sDecay d) ≤
    (1 + 4 / (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))) * A * H₀ := by
  have hs_ge : (3 / 2 : ℝ) ≤ sDecay d := by
    unfold sDecay
    have : (4 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hs_pos : 0 < sDecay d := by linarith
  -- Split into core `|x k - x₀| < H₀` and dyadic shells `2^j H₀ ≤ |x k - x₀| < 2^{j+1} H₀`
  let S_all := all.filter (fun k => euclidParamNorm (x k - x₀) < T)
  let S_core := S_all.filter (fun k => euclidParamNorm (x k - x₀) < H₀)
  obtain ⟨M, hM⟩ := exists_nat_gt (T / H₀)
  have hT_lt : T < (2 : ℝ) ^ M * H₀ := by
    have h2M : (M : ℝ) < (2 : ℝ) ^ M := by exact_mod_cast Nat.lt_two_pow_self
    rw [div_lt_iff₀ (by linarith)] at hM; nlinarith
  let shell (j : ℕ) := S_all.filter (fun k =>
    (2 : ℝ) ^ j * H₀ ≤ euclidParamNorm (x k - x₀) ∧ euclidParamNorm (x k - x₀) < (2 : ℝ) ^ (j + 1) * H₀)
  have hcov : S_all ⊆ S_core ∪ (Finset.range M).biUnion shell := by
    intro k hk
    by_cases hlt : euclidParamNorm (x k - x₀) < H₀
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hk, hlt⟩)
    · apply Finset.mem_union_right
      have hge : H₀ ≤ euclidParamNorm (x k - x₀) := le_of_not_gt hlt
      have hkT : euclidParamNorm (x k - x₀) < T := (Finset.mem_filter.mp hk).2
      have hex : ∃ j : ℕ, euclidParamNorm (x k - x₀) < (2 : ℝ) ^ (j + 1) * H₀ := by
        refine ⟨M, hkT.trans (hT_lt.trans ?_)⟩
        have : (2 : ℝ) ^ M < (2 : ℝ) ^ (M + 1) := by rw [pow_succ']; linarith [pow_pos (by norm_num : (0 : ℝ) < 2) M]
        nlinarith
      let j := Nat.find hex
      have hj_lt : euclidParamNorm (x k - x₀) < (2 : ℝ) ^ (j + 1) * H₀ := Nat.find_spec hex
      have hj_ge : (2 : ℝ) ^ j * H₀ ≤ euclidParamNorm (x k - x₀) := by
        cases hj : j with
        | zero => simpa using hge
        | succ j' =>
          have hnot := Nat.find_min hex (show j' < j by omega)
          push Not at hnot; simpa using hnot
      have hj_M : j < M := by
        by_contra hgeM; push Not at hgeM
        have h2le : (2 : ℝ) ^ M ≤ (2 : ℝ) ^ j := pow_le_pow_right₀ (by norm_num) hgeM
        have : T < (2 : ℝ) ^ j * H₀ := hT_lt.trans_le (mul_le_mul_of_nonneg_right h2le (by linarith))
        linarith
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hj_M, Finset.mem_filter.mpr ⟨hk, hj_ge, hj_lt⟩⟩
  have hcore_le : ∑ k ∈ S_core, α k * (1 + euclidParamNorm (x k - x₀)) ^ (-sDecay d) ≤ A * H₀ := by
    calc ∑ k ∈ S_core, α k * (1 + euclidParamNorm (x k - x₀)) ^ (-sDecay d)
        ≤ ∑ k ∈ S_core, α k := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hnn_e : 0 ≤ euclidParamNorm (x k - x₀) := Real.sqrt_nonneg _
          have h1 : (1 + euclidParamNorm (x k - x₀)) ^ (-sDecay d) ≤ 1 :=
            Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
          exact mul_le_of_le_one_right (hα k (Finset.mem_filter.mp (Finset.mem_filter.mp hk).1).1) h1
      _ ≤ ∑ k ∈ all.filter (fun k => euclidParamNorm (x k - x₀) < H₀), α k := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => ?_) (fun k hk _ => hα k (Finset.mem_filter.mp hk).1)
          exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hk).1).1, (Finset.mem_filter.mp hk).2⟩
      _ ≤ A * H₀ := hnondense H₀ le_rfl hT
  have hshell_le : ∀ j ∈ Finset.range M,
      ∑ k ∈ shell j, α k * (1 + euclidParamNorm (x k - x₀)) ^ (-sDecay d) ≤
        2 * A * H₀ * ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ j := by
    intro j _
    let R : ℝ := min ((2 : ℝ) ^ (j + 1) * H₀) T
    have hR1 : H₀ ≤ R := le_min (by
      have : (1 : ℝ) ≤ (2 : ℝ) ^ (j + 1) := one_le_pow₀ (by norm_num); nlinarith) hT
    have hR2 : R ≤ T := min_le_right _ _
    have hsub : shell j ⊆ all.filter (fun k => euclidParamNorm (x k - x₀) < R) := by
      intro k hk
      have h1 := Finset.mem_filter.mp hk
      have h2 := Finset.mem_filter.mp h1.1
      exact Finset.mem_filter.mpr ⟨h2.1, lt_min h1.2.2 h2.2⟩
    calc ∑ k ∈ shell j, α k * (1 + euclidParamNorm (x k - x₀)) ^ (-sDecay d)
        ≤ ∑ k ∈ shell j, α k * ((2 : ℝ) ^ j * H₀) ^ (-sDecay d) := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hge : (2 : ℝ) ^ j * H₀ ≤ 1 + euclidParamNorm (x k - x₀) := by linarith [(Finset.mem_filter.mp hk).2.1]
          have hnn_e : 0 ≤ euclidParamNorm (x k - x₀) := Real.sqrt_nonneg _
          have hrp : (1 + euclidParamNorm (x k - x₀)) ^ (-sDecay d) ≤ ((2 : ℝ) ^ j * H₀) ^ (-sDecay d) := by
            rw [Real.rpow_neg (by linarith), Real.rpow_neg (by positivity)]
            exact inv_anti₀ (by positivity) (Real.rpow_le_rpow (by positivity) hge hs_pos.le)
          exact mul_le_mul_of_nonneg_left hrp (hα k (Finset.mem_filter.mp (Finset.mem_filter.mp hk).1).1)
      _ = (∑ k ∈ shell j, α k) * ((2 : ℝ) ^ j * H₀) ^ (-sDecay d) := (Finset.sum_mul _ _ _).symm
      _ ≤ (∑ k ∈ all.filter (fun k => euclidParamNorm (x k - x₀) < R), α k) * ((2 : ℝ) ^ j * H₀) ^ (-sDecay d) :=
          mul_le_mul_of_nonneg_right
            (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k hk _ => hα k (Finset.mem_filter.mp hk).1))
            (by positivity)
      _ ≤ (A * R) * ((2 : ℝ) ^ j * H₀) ^ (-sDecay d) :=
          mul_le_mul_of_nonneg_right (hnondense R hR1 hR2) (by positivity)
      _ ≤ (A * ((2 : ℝ) ^ (j + 1) * H₀)) * ((2 : ℝ) ^ j * H₀) ^ (-sDecay d) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (min_le_left _ _) hA.le) (by positivity)
      _ ≤ (A * ((2 : ℝ) ^ (j + 1) * H₀)) * ((2 : ℝ) ^ j) ^ (-(3 / 2 : ℝ)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have h1 : ((2 : ℝ) ^ j * H₀) ^ (-sDecay d) ≤ ((2 : ℝ) ^ j) ^ (-sDecay d) := by
            rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
            exact inv_anti₀ (by positivity) (Real.rpow_le_rpow (by positivity) (by nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) j]) hs_pos.le)
          have h2 : ((2 : ℝ) ^ j) ^ (-sDecay d) ≤ ((2 : ℝ) ^ j) ^ (-(3 / 2 : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num)) (by linarith)
          exact h1.trans h2
      _ = 2 * A * H₀ * ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ j := by
          rw [pow_succ', ← Real.rpow_natCast 2 j, ← Real.rpow_mul (by norm_num),
            ← Real.rpow_natCast ((2 : ℝ) ^ (-(1 / 2 : ℝ))) j, ← Real.rpow_mul (by norm_num)]
          have hpow : (2 : ℝ) ^ (j : ℝ) * (2 : ℝ) ^ ((j : ℝ) * -(3 / 2 : ℝ)) =
              (2 : ℝ) ^ (-(1 / 2 : ℝ) * (j : ℝ)) := by
            rw [← Real.rpow_add (by norm_num)]; congr 1; ring
          calc A * (2 * (2 : ℝ) ^ (j : ℝ) * H₀) * (2 : ℝ) ^ ((j : ℝ) * -(3 / 2 : ℝ))
              = 2 * A * H₀ * ((2 : ℝ) ^ (j : ℝ) * (2 : ℝ) ^ ((j : ℝ) * -(3 / 2 : ℝ))) := by ring
            _ = _ := by rw [hpow]
  have hgeom : ∑ j ∈ Finset.range M, ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ j ≤
      1 / (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ))) := by
    set r := (2 : ℝ) ^ (-(1 / 2 : ℝ))
    have hr0 : 0 < r := Real.rpow_pos_of_pos (by norm_num) _
    have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
    rw [geom_sum_eq hr1.ne, div_eq_mul_inv]
    have hsub_eq : (r ^ M - 1) * (r - 1)⁻¹ = (1 - r ^ M) / (1 - r) := by
      rw [div_eq_mul_inv]; field_simp [show r - 1 ≠ 0 by linarith, show 1 - r ≠ 0 by linarith]; ring
    rw [hsub_eq]
    exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hr0.le M]) (by linarith)
  have hnn_term : ∀ k ∈ S_core ∪ (Finset.range M).biUnion shell,
      0 ≤ α k * (1 + euclidParamNorm (x k - x₀)) ^ (-sDecay d) := by
    intro k hk
    have hk_all : k ∈ all := by
      rcases Finset.mem_union.mp hk with h1 | h2
      · exact (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).1
      · rcases Finset.mem_biUnion.mp h2 with ⟨_, _, hj⟩
        exact (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).1
    have hnn_e : 0 ≤ euclidParamNorm (x k - x₀) := Real.sqrt_nonneg _
    exact mul_nonneg (hα k hk_all) (Real.rpow_nonneg (by linarith) _)
  have hdisj_cs : Disjoint S_core ((Finset.range M).biUnion shell) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    have hlt := (Finset.mem_filter.mp hk1).2
    rcases Finset.mem_biUnion.mp hk2 with ⟨j, _, hkj⟩
    have hge := (Finset.mem_filter.mp hkj).2.1
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
    nlinarith
  have hdisj_sh : (Finset.range M : Set ℕ).PairwiseDisjoint shell := by
    intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro k hki hkj
    have hi := (Finset.mem_filter.mp hki).2
    have hj := (Finset.mem_filter.mp hkj).2
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have : (2 : ℝ) ^ (i + 1) ≤ (2 : ℝ) ^ j := pow_le_pow_right₀ (by norm_num) hlt
      nlinarith
    · have : (2 : ℝ) ^ (j + 1) ≤ (2 : ℝ) ^ i := pow_le_pow_right₀ (by norm_num) hgt
      nlinarith
  calc ∑ k ∈ S_all, α k * (1 + euclidParamNorm (x k - x₀)) ^ (-sDecay d)
      ≤ ∑ k ∈ S_core ∪ (Finset.range M).biUnion shell, α k * (1 + euclidParamNorm (x k - x₀)) ^ (-sDecay d) :=
        Finset.sum_le_sum_of_subset_of_nonneg hcov (fun k hk _ => hnn_term k hk)
    _ = (∑ k ∈ S_core, α k * (1 + euclidParamNorm (x k - x₀)) ^ (-sDecay d)) +
        (∑ k ∈ (Finset.range M).biUnion shell, α k * (1 + euclidParamNorm (x k - x₀)) ^ (-sDecay d)) :=
        Finset.sum_union hdisj_cs
    _ = (∑ k ∈ S_core, α k * (1 + euclidParamNorm (x k - x₀)) ^ (-sDecay d)) +
        ∑ j ∈ Finset.range M, ∑ k ∈ shell j, α k * (1 + euclidParamNorm (x k - x₀)) ^ (-sDecay d) := by
        rw [Finset.sum_biUnion hdisj_sh]
    _ ≤ A * H₀ + ∑ j ∈ Finset.range M, (2 * A * H₀ * ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ j) :=
        add_le_add hcore_le (Finset.sum_le_sum hshell_le)
    _ = A * H₀ + (2 * A * H₀) * ∑ j ∈ Finset.range M, ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ j := by
        rw [← Finset.mul_sum]
    _ ≤ A * H₀ + (2 * A * H₀) * (1 / (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hgeom (by positivity))
    _ ≤ (1 + 4 / (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))) * A * H₀ := by
        have hpos : 0 < 1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by
          linarith [Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2) (by norm_num : -(1 / 2 : ℝ) < 0)]
        have hAH : 0 ≤ A * H₀ := mul_nonneg hA.le (by linarith)
        have hdiv : 0 ≤ (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ := inv_nonneg.mpr hpos.le
        have hprod : 0 ≤ (A * H₀) * (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ := mul_nonneg hAH hdiv
        rw [one_div, div_eq_mul_inv]
        calc A * H₀ + 2 * A * H₀ * (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹
            = A * H₀ + 2 * ((A * H₀) * (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹) := by ring
          _ ≤ A * H₀ + 4 * ((A * H₀) * (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹) := by linarith
          _ = (1 + 4 * (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹) * A * H₀ := by ring

end

end Regime2BallsHD
end

section
open Finset MeasureTheory Set Classical Filter FourierTransform ZeroLossLocalSmoothing ZeroLossLocalSmoothing.Proofs
open scoped ENNReal ContDiff RealInnerProductSpace FourierTransform SchwartzMap

namespace RSHD

noncomputable section

variable {d : ℕ}

private abbrev sphereProdMeasD (d : ℕ) : Measure (Metric.sphere (0 : Space d) 1 × ℝ) :=
  (volume : Measure (Space d)).toSphere.prod volume

private lemma ofReal_norm_eq_eNorm' {E : Type*} [SeminormedAddCommGroup E] (x : E) :
    ENNReal.ofReal ‖x‖ = ‖x‖ₑ := by
  rw [← Real.eNorm_eq_ofReal (norm_nonneg x), eNorm_norm]

private abbrev Ed (d : ℕ) := WithLp 2 (Space d × ℝ)

private def ofEd (d : ℕ) : Ed d ≃L[ℝ] Param d :=
  WithLp.prodContinuousLinearEquiv 2 ℝ (Space d) ℝ

private def toEd (d : ℕ) : Param d ≃L[ℝ] Ed d := (ofEd d).symm

private lemma norm_ePhase' (x : ℝ) : ‖ePhase x‖ = 1 := by
  unfold ePhase
  rw [show (2 : ℂ) * ↑Real.pi * Complex.I * ↑x = ↑(2 * Real.pi * x) * Complex.I by
    push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

private lemma ePhase_add' (x y : ℝ) : ePhase (x + y) = ePhase x * ePhase y := by
  unfold ePhase
  rw [← Complex.exp_add]
  congr 1; push_cast; ring

private lemma ePhase_neg' (x : ℝ) : ePhase (-x) = star (ePhase x) := by
  unfold ePhase
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp [Complex.conj_ofReal, map_ofNat]

private lemma continuous_ePhase' : Continuous ePhase := by
  unfold ePhase
  exact Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)

private lemma schwartz_paramD_integrable (f : SchwartzMap (Param d) ℂ) :
    Integrable (fun z : Param d => f z) volume := by
  let g : SchwartzMap (Ed d) ℂ := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (ofEd d) f
  have hg : Integrable (fun w : (Ed d) => g w) volume := g.integrable
  have hmp : MeasurePreserving (WithLp.ofLp : (Ed d) → Param d) volume volume :=
    WithLp.volume_preserving_ofLp (Space d) ℝ
  exact (hmp.integrable_comp_emb (ofEd d).toHomeomorph.toMeasurableEquiv.measurableEmbedding).mp hg

private def fourierD (f : Param d → ℂ) (ξ : Space d) (τ : ℝ) : ℂ :=
  ∫ z : Param d, f z * ePhase (-(inner ℝ z.1 ξ + z.2 * τ))

private lemma fourierD_eq_fourier_Ed (f : Param d → ℂ) (ξ : Space d) (τ : ℝ) :
    fourierD f ξ τ = 𝓕 (fun w : (Ed d) => f ((ofEd d) w)) ((toEd d) (ξ, τ)) := by
  rw [Real.fourier_eq]
  have hmp : MeasurePreserving (WithLp.ofLp : (Ed d) → Param d) volume volume :=
    WithLp.volume_preserving_ofLp (Space d) ℝ
  have hswap : (∫ z : Param d, f z * ePhase (-(inner ℝ z.1 ξ + z.2 * τ))) =
      ∫ w : (Ed d), f ((ofEd d) w) * ePhase (-(inner ℝ ((ofEd d) w).1 ξ + ((ofEd d) w).2 * τ)) := by
    simpa [ofEd] using (hmp.integral_comp (ofEd d).toHomeomorph.toMeasurableEquiv.measurableEmbedding
      (fun z : Param d => f z * ePhase (-(inner ℝ z.1 ξ + z.2 * τ)))).symm
  rw [fourierD, hswap]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  dsimp only
  have hinner : inner ℝ w ((toEd d) (ξ, τ)) = inner ℝ ((ofEd d) w).1 ξ + ((ofEd d) w).2 * τ := by
    rw [WithLp.prod_inner_apply]
    simp [ofEd, toEd]
    ring
  rw [hinner, Circle.smul_def, smul_eq_mul, Real.fourierChar_apply, mul_comm]
  unfold ePhase
  congr 1; congr 1; push_cast; ring

private lemma fourierD_inv_eq (f : SchwartzMap (Param d) ℂ) (z : Param d) :
    f z = ∫ ζ : Param d, fourierD (fun w => f w) ζ.1 ζ.2 * ePhase (inner ℝ z.1 ζ.1 + z.2 * ζ.2) := by
  let g : SchwartzMap (Ed d) ℂ := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (ofEd d) f
  have hg_inv : g ((toEd d) z) = (𝓕⁻ (𝓕 g) : SchwartzMap (Ed d) ℂ) ((toEd d) z) := by
    rw [fourierInv_fourier_eq]
  have hf_eq : f z = g ((toEd d) z) := by simp [g, toEd, ofEd]
  rw [hf_eq, hg_inv, SchwartzMap.fourierInv_coe, Real.fourierInv_eq]
  have hmp : MeasurePreserving (WithLp.ofLp : (Ed d) → Param d) volume volume :=
    WithLp.volume_preserving_ofLp (Space d) ℝ
  have hswap : (∫ ζ : Param d, fourierD (fun w => f w) ζ.1 ζ.2 *
        ePhase (inner ℝ z.1 ζ.1 + z.2 * ζ.2)) =
      ∫ w : (Ed d), fourierD (fun u => f u) ((ofEd d) w).1 ((ofEd d) w).2 *
        ePhase (inner ℝ z.1 ((ofEd d) w).1 + z.2 * ((ofEd d) w).2) := by
    simpa [ofEd] using (hmp.integral_comp (ofEd d).toHomeomorph.toMeasurableEquiv.measurableEmbedding
      (fun ζ : Param d => fourierD (fun w => f w) ζ.1 ζ.2 *
        ePhase (inner ℝ z.1 ζ.1 + z.2 * ζ.2))).symm
  rw [hswap]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  dsimp only
  have hfw : (𝓕 g : SchwartzMap (Ed d) ℂ) w = fourierD (fun u => f u) ((ofEd d) w).1 ((ofEd d) w).2 := by
    rw [SchwartzMap.fourier_coe, fourierD_eq_fourier_Ed]
    have hto : (toEd d) (((ofEd d) w).1, ((ofEd d) w).2) = w := rfl
    rw [hto]; rfl
  rw [hfw]
  have hinner : inner ℝ w ((toEd d) z) = inner ℝ z.1 ((ofEd d) w).1 + z.2 * ((ofEd d) w).2 := by
    rw [WithLp.prod_inner_apply]
    simp [ofEd, toEd, real_inner_comm]
  rw [hinner, Circle.smul_def, smul_eq_mul, Real.fourierChar_apply, mul_comm]
  unfold ePhase
  congr 1; congr 1; push_cast; ring

private lemma fourierD_integrable (f : SchwartzMap (Param d) ℂ) :
    Integrable (fun ζ : Param d => fourierD (fun w => f w) ζ.1 ζ.2) volume := by
  let g : SchwartzMap (Ed d) ℂ := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (ofEd d) f
  have hg : Integrable (fun w : (Ed d) => (𝓕 g : SchwartzMap (Ed d) ℂ) w) volume := (𝓕 g).integrable
  have hmp : MeasurePreserving (WithLp.ofLp : (Ed d) → Param d) volume volume :=
    WithLp.volume_preserving_ofLp (Space d) ℝ
  have heq : (fun w : (Ed d) => (𝓕 g : SchwartzMap (Ed d) ℂ) w) =
      fun w => fourierD (fun u => f u) ((ofEd d) w).1 ((ofEd d) w).2 := by
    funext w
    rw [SchwartzMap.fourier_coe, fourierD_eq_fourier_Ed]
    have hto : (toEd d) (((ofEd d) w).1, ((ofEd d) w).2) = w := rfl
    rw [hto]; rfl
  rw [heq] at hg
  exact (hmp.integrable_comp_emb (ofEd d).toHomeomorph.toMeasurableEquiv.measurableEmbedding).mp hg

private lemma fourierD_mul_supp (f g : SchwartzMap (Param d) ℂ) (ξ : Space d) (τ : ℝ)
    (hne : fourierD (fun z => f z * g z) ξ τ ≠ 0) :
    ∃ ξ₁ τ₁ ξ₂ τ₂, fourierD (fun w => f w) ξ₁ τ₁ ≠ 0 ∧
      fourierD (fun w => g w) ξ₂ τ₂ ≠ 0 ∧ ξ = ξ₁ + ξ₂ ∧ τ = τ₁ + τ₂ := by
  have hconv : fourierD (fun z => f z * g z) ξ τ =
      ∫ ζ : Param d, fourierD (fun w => f w) ζ.1 ζ.2 *
        fourierD (fun w => g w) (ξ - ζ.1) (τ - ζ.2) := by
    unfold fourierD
    have hsub : (fun z : Param d => f z * g z * ePhase (-(inner ℝ z.1 ξ + z.2 * τ))) =
        fun z => ∫ ζ : Param d,
          (fourierD (fun w => f w) ζ.1 ζ.2 * ePhase (inner ℝ z.1 ζ.1 + z.2 * ζ.2)) *
            (g z * ePhase (-(inner ℝ z.1 ξ + z.2 * τ))) := by
      funext z
      rw [integral_mul_const, ← fourierD_inv_eq f z, mul_assoc]
    rw [hsub]
    have hint : Integrable (Function.uncurry fun z ζ : Param d =>
        (fourierD (fun w => f w) ζ.1 ζ.2 * ePhase (inner ℝ z.1 ζ.1 + z.2 * ζ.2)) *
          (g z * ePhase (-(inner ℝ z.1 ξ + z.2 * τ)))) (volume.prod volume) := by
      have hprod : Integrable (fun p : Param d × Param d =>
          ‖g p.1‖ * ‖fourierD (fun w => f w) p.2.1 p.2.2‖) (volume.prod volume) :=
        (schwartz_paramD_integrable g).norm.mul_prod (fourierD_integrable f).norm
      refine hprod.mono' ?_ (Eventually.of_forall fun p => ?_)
      · have h1 : Continuous (fun p : Param d × Param d =>
            fourierD (fun w => f w) p.2.1 p.2.2) := by
          let gf : SchwartzMap (Ed d) ℂ := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (ofEd d) f
          have hfeq : (fun p : Param d × Param d => fourierD (fun w => f w) p.2.1 p.2.2) =
              fun p => (𝓕 gf : SchwartzMap (Ed d) ℂ) ((toEd d) p.2) := by
            funext p; rw [SchwartzMap.fourier_coe, fourierD_eq_fourier_Ed]; rfl
          rw [hfeq]
          exact ((𝓕 gf).continuous.comp (toEd d).continuous).comp continuous_snd
        have h2 : Continuous (fun p : Param d × Param d =>
            ePhase (inner ℝ p.1.1 p.2.1 + p.1.2 * p.2.2)) :=
          continuous_ePhase'.comp (((continuous_fst.comp continuous_fst).inner
            (continuous_fst.comp continuous_snd)).add
            ((continuous_snd.comp continuous_fst).mul (continuous_snd.comp continuous_snd)))
        have h3 : Continuous (fun p : Param d × Param d => g p.1) :=
          g.continuous.comp continuous_fst
        have h4 : Continuous (fun p : Param d × Param d =>
            ePhase (-(inner ℝ p.1.1 ξ + p.1.2 * τ))) :=
          continuous_ePhase'.comp ((((continuous_fst.comp continuous_fst).inner continuous_const).add
            ((continuous_snd.comp continuous_fst).mul continuous_const)).neg)
        exact ((h1.mul h2).mul (h3.mul h4)).aestronglyMeasurable
      · dsimp only [Function.uncurry]
        rw [norm_mul, norm_mul, norm_mul, norm_ePhase', norm_ePhase', mul_one, mul_one, mul_comm]
    rw [integral_integral_swap hint]
    refine integral_congr_ae (Eventually.of_forall fun ζ => ?_)
    dsimp only
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    have hph : ePhase (inner ℝ z.1 ζ.1 + z.2 * ζ.2) * ePhase (-(inner ℝ z.1 ξ + z.2 * τ)) =
        ePhase (-(inner ℝ z.1 (ξ - ζ.1) + z.2 * (τ - ζ.2))) := by
      rw [← ePhase_add']
      congr 1
      rw [inner_sub_right]
      ring
    calc
      fourierD (fun w => f w) ζ.1 ζ.2 * ePhase (inner ℝ z.1 ζ.1 + z.2 * ζ.2) *
          (g z * ePhase (-(inner ℝ z.1 ξ + z.2 * τ))) =
          fourierD (fun w => f w) ζ.1 ζ.2 *
            (g z * (ePhase (inner ℝ z.1 ζ.1 + z.2 * ζ.2) *
              ePhase (-(inner ℝ z.1 ξ + z.2 * τ)))) := by ring
      _ = fourierD (fun w => f w) ζ.1 ζ.2 *
            (g z * ePhase (-(inner ℝ z.1 (ξ - ζ.1) + z.2 * (τ - ζ.2)))) := by rw [hph]
  rw [hconv] at hne
  by_contra hall
  push Not at hall
  apply hne
  refine integral_eq_zero_of_ae (Eventually.of_forall fun ζ => ?_)
  by_cases h1 : fourierD (fun w => f w) ζ.1 ζ.2 = 0
  · simp [h1]
  · have h2 := hall ζ.1 ζ.2 (ξ - ζ.1) (τ - ζ.2) h1
    by_cases hg0 : fourierD (fun w => g w) (ξ - ζ.1) (τ - ζ.2) = 0
    · simp [hg0]
    · exfalso
      have := h2 hg0 (by abel)
      exact this (by ring)

private def schwartzConj {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : SchwartzMap E ℂ) : SchwartzMap E ℂ :=
  { toFun := fun x => star (f x)
    smooth' := Complex.conjCLE.contDiff.comp f.smooth'
    decay' := fun k n => by
      obtain ⟨C, hC⟩ := f.decay' k n
      refine ⟨C, fun x => ?_⟩
      have hcomp : (fun y => star (f y)) = Complex.conjCLE.toContinuousLinearMap ∘ f := rfl
      rw [hcomp]
      have hle := Complex.conjCLE.toContinuousLinearMap.norm_iteratedFDeriv_comp_left
        (f.smooth'.contDiffAt (x := x)) (mod_cast (le_top : (n : ℕ∞) ≤ ⊤))
      have hconj_norm : ‖Complex.conjCLE.toContinuousLinearMap‖ ≤ 1 := by
        refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => ?_
        simp
      have h1 : ‖iteratedFDeriv ℝ n (Complex.conjCLE.toContinuousLinearMap ∘ f) x‖ ≤
          ‖iteratedFDeriv ℝ n f x‖ := by
        refine hle.trans ?_
        have hmul := mul_le_mul_of_nonneg_right hconj_norm (norm_nonneg (iteratedFDeriv ℝ n (f : E → ℂ) x))
        change ‖Complex.conjCLE.toContinuousLinearMap‖ * ‖iteratedFDeriv ℝ n (f : E → ℂ) x‖ ≤ _
        simpa using hmul
      exact (mul_le_mul_of_nonneg_left h1 (pow_nonneg (norm_nonneg x) k)).trans (hC x) }

private lemma exists_window_schwartz (d : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    ∃ w : SchwartzMap (Param d) ℂ,
      (∀ P ∈ paramBall (0 : Param d) 1, 1 ≤ ‖w P‖) ∧
      (∀ ξ : Space d, ∀ τ : ℝ, fourierD (fun P => w P) ξ τ ≠ 0 → ‖ξ‖ ≤ δ ∧ |τ| ≤ δ) := by
  let r : ℝ := min δ (1 / (32 * Real.pi))
  have hr_pos : 0 < r := lt_min hδ (by positivity)
  have hr_le_δ : r ≤ δ := min_le_left _ _
  have hr_le_pi : r ≤ 1 / (32 * Real.pi) := min_le_right _ _
  let bx : ContDiffBump (0 : Space d) := ⟨r / 2, r, by positivity, by linarith⟩
  let bt : ContDiffBump (0 : ℝ) := ⟨r / 2, r, by positivity, by linarith⟩
  have hbx_int : Integrable (bx : Space d → ℝ) volume :=
    bx.continuous.integrable_of_hasCompactSupport bx.hasCompactSupport
  have hbt_int : Integrable (bt : ℝ → ℝ) volume :=
    bt.continuous.integrable_of_hasCompactSupport bt.hasCompactSupport
  have hbx_int_pos : 0 < ∫ ξ : Space d, bx ξ := by
    refine integral_pos_of_integrable_nonneg_ne_zero bx.continuous hbx_int
      (fun _ => bx.nonneg) (x := 0) (by
        have h1 : bx (0 : Space d) = 1 := bx.one_of_mem_closedBall (by simp [bx]; positivity)
        linarith)
  have hbt_int_pos : 0 < ∫ τ : ℝ, bt τ := by
    refine integral_pos_of_integrable_nonneg_ne_zero bt.continuous hbt_int
      (fun _ => bt.nonneg) (x := 0) (by
        have h1 : bt (0 : ℝ) = 1 := bt.one_of_mem_closedBall (by simp [bt]; positivity)
        linarith)
  let c_norm : ℝ := 2 / ((∫ ξ : Space d, bx ξ) * (∫ τ : ℝ, bt τ))
  have hc_pos : 0 < c_norm := by positivity
  let h_raw : (Ed d) → ℂ := fun ζ => ((c_norm * bx ((ofEd d) ζ).1 * bt ((ofEd d) ζ).2 : ℝ) : ℂ)
  have hh_cd : ContDiff ℝ (∞ : WithTop ℕ∞) h_raw := by
    have hreal : ContDiff ℝ (∞ : WithTop ℕ∞) (fun ζ : (Ed d) => c_norm * bx ((ofEd d) ζ).1 * bt ((ofEd d) ζ).2) :=
      (contDiff_const.mul (bx.contDiff.comp (contDiff_fst.comp (ofEd d).contDiff))).mul
        (bt.contDiff.comp (contDiff_snd.comp (ofEd d).contDiff))
    exact Complex.ofRealLI.contDiff.comp hreal
  have hh_cs : HasCompactSupport h_raw := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : (Ed d)) (2 * r)) ?_
    intro ζ hζ
    simp only [Function.mem_support, ne_eq, h_raw, Complex.ofReal_eq_zero,
      mul_eq_zero, not_or] at hζ
    rcases hζ with ⟨⟨_, hbx_ne⟩, hbt_ne⟩
    have h1 : ‖((ofEd d) ζ).1‖ < r := by
      have hm : ((ofEd d) ζ).1 ∈ Function.support (bx : Space d → ℝ) := hbx_ne
      rw [bx.support_eq, Metric.mem_ball, dist_zero_right] at hm; exact hm
    have h2 : |((ofEd d) ζ).2| < r := by
      have hm : ((ofEd d) ζ).2 ∈ Function.support (bt : ℝ → ℝ) := hbt_ne
      rw [bt.support_eq, Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hm; exact hm
    rw [Metric.mem_closedBall, dist_zero_right]
    have hnsq : ‖ζ‖ ^ 2 = ‖((ofEd d) ζ).1‖ ^ 2 + |((ofEd d) ζ).2| ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, WithLp.prod_inner_apply, real_inner_self_eq_norm_sq]
      simp [ofEd, sq_abs]
    have hle : ‖ζ‖ ^ 2 ≤ (2 * r) ^ 2 := by
      have h1sq : ‖((ofEd d) ζ).1‖ ^ 2 ≤ r ^ 2 := by nlinarith [norm_nonneg ((ofEd d) ζ).1]
      have h2sq : |((ofEd d) ζ).2| ^ 2 ≤ r ^ 2 := by nlinarith [abs_nonneg ((ofEd d) ζ).2]
      nlinarith
    nlinarith [norm_nonneg ζ]
  let h_sch : SchwartzMap (Ed d) ℂ := hh_cs.toSchwartzMap hh_cd
  let w_Ed : SchwartzMap (Ed d) ℂ := 𝓕⁻ h_sch
  let w : SchwartzMap (Param d) ℂ := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (toEd d) w_Ed
  refine ⟨w, ?_, ?_⟩
  · intro P hP
    have hPnorm : euclidParamNorm P < 1 := by simpa [paramBall] using hP
    have hP1 : ‖P.1‖ ≤ 1 := by
      have : ‖P.1‖ ^ 2 ≤ ‖P.1‖ ^ 2 + P.2 ^ 2 := by nlinarith
      have hsq : Real.sqrt (‖P.1‖ ^ 2) ≤ Real.sqrt (‖P.1‖ ^ 2 + P.2 ^ 2) :=
        Real.sqrt_le_sqrt this
      rw [Real.sqrt_sq (norm_nonneg _)] at hsq
      exact hsq.trans hPnorm.le
    have hP2 : |P.2| ≤ 1 := by
      have : P.2 ^ 2 ≤ ‖P.1‖ ^ 2 + P.2 ^ 2 := by nlinarith
      have hsq : Real.sqrt (P.2 ^ 2) ≤ Real.sqrt (‖P.1‖ ^ 2 + P.2 ^ 2) :=
        Real.sqrt_le_sqrt this
      rw [Real.sqrt_sq_eq_abs] at hsq
      exact hsq.trans hPnorm.le
    have hw_eq : w P = ∫ ζ : Param d, ((c_norm * bx ζ.1 * bt ζ.2 : ℝ) : ℂ) *
        ePhase (inner ℝ P.1 ζ.1 + P.2 * ζ.2) := by
      change (𝓕⁻ h_sch : SchwartzMap (Ed d) ℂ) ((toEd d) P) = _
      rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq]
      have hmp : MeasurePreserving (WithLp.ofLp : (Ed d) → Param d) volume volume :=
        WithLp.volume_preserving_ofLp (Space d) ℝ
      have hswap : (∫ ζ : Param d, ((c_norm * bx ζ.1 * bt ζ.2 : ℝ) : ℂ) *
            ePhase (inner ℝ P.1 ζ.1 + P.2 * ζ.2)) =
          ∫ v : (Ed d), ((c_norm * bx ((ofEd d) v).1 * bt ((ofEd d) v).2 : ℝ) : ℂ) *
            ePhase (inner ℝ P.1 ((ofEd d) v).1 + P.2 * ((ofEd d) v).2) := by
        simpa [ofEd] using (hmp.integral_comp (ofEd d).toHomeomorph.toMeasurableEquiv.measurableEmbedding
          (fun ζ : Param d => ((c_norm * bx ζ.1 * bt ζ.2 : ℝ) : ℂ) *
            ePhase (inner ℝ P.1 ζ.1 + P.2 * ζ.2))).symm
      rw [hswap]
      refine integral_congr_ae (Eventually.of_forall fun v => ?_)
      dsimp only
      have hinner : inner ℝ v ((toEd d) P) = inner ℝ P.1 ((ofEd d) v).1 + P.2 * ((ofEd d) v).2 := by
        rw [WithLp.prod_inner_apply]
        simp [ofEd, toEd, real_inner_comm]
      rw [hinner, Circle.smul_def, smul_eq_mul, Real.fourierChar_apply, mul_comm]
      change h_raw v * _ = _
      dsimp only [h_raw, ePhase]
      congr 1; congr 1; push_cast; ring
    have hint_real : ∫ ζ : Param d, c_norm * bx ζ.1 * bt ζ.2 = 2 := by
      have hprod : (fun ζ : Param d => c_norm * bx ζ.1 * bt ζ.2) =
          fun ζ => (c_norm * bx ζ.1) * bt ζ.2 := rfl
      rw [hprod, Measure.volume_eq_prod,
        integral_prod_mul (f := fun ξ : Space d => c_norm * bx ξ) (g := fun τ : ℝ => bt τ),
        integral_const_mul]
      dsimp only [c_norm]
      field_simp [hbx_int_pos.ne', hbt_int_pos.ne']
    have hint_int : Integrable (fun ζ : Param d => c_norm * bx ζ.1 * bt ζ.2) volume := by
      rw [Measure.volume_eq_prod]
      exact (hbx_int.const_mul c_norm).mul_prod hbt_int
    have hint_c : ∫ ζ : Param d, ((c_norm * bx ζ.1 * bt ζ.2 : ℝ) : ℂ) = (2 : ℂ) := by
      have h := Complex.ofRealCLM.integral_comp_comm hint_int
      have h1 : (fun ζ : Param d => ((c_norm * bx ζ.1 * bt ζ.2 : ℝ) : ℂ)) =
          fun ζ => Complex.ofRealCLM (c_norm * bx ζ.1 * bt ζ.2) := rfl
      rw [h1, h, hint_real]; norm_cast
    have hdiff : ‖w P - (2 : ℂ)‖ ≤ 1 / 2 := by
      rw [hw_eq, ← hint_c, ← integral_sub]
      · refine (norm_integral_le_integral_norm _).trans ?_
        have hpt : ∀ ζ : Param d,
            ‖((c_norm * bx ζ.1 * bt ζ.2 : ℝ) : ℂ) * ePhase (inner ℝ P.1 ζ.1 + P.2 * ζ.2) -
              ((c_norm * bx ζ.1 * bt ζ.2 : ℝ) : ℂ)‖ ≤
            (1 / 4 : ℝ) * (c_norm * bx ζ.1 * bt ζ.2) := by
          intro ζ
          have hnn : 0 ≤ c_norm * bx ζ.1 * bt ζ.2 :=
            mul_nonneg (mul_nonneg hc_pos.le bx.nonneg) bt.nonneg
          by_cases hzero : bx ζ.1 = 0 ∨ bt ζ.2 = 0
          · rcases hzero with h | h <;> simp [h]
          · push Not at hzero
            have h1 : ‖ζ.1‖ < r := by
              have hm : ζ.1 ∈ Function.support (bx : Space d → ℝ) := hzero.1
              rw [bx.support_eq, Metric.mem_ball, dist_zero_right] at hm; exact hm
            have h2 : |ζ.2| < r := by
              have hm : ζ.2 ∈ Function.support (bt : ℝ → ℝ) := hzero.2
              rw [bt.support_eq, Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hm; exact hm
            have hph_abs : |inner ℝ P.1 ζ.1 + P.2 * ζ.2| ≤ 2 * r := by
              calc |inner ℝ P.1 ζ.1 + P.2 * ζ.2| ≤ |inner ℝ P.1 ζ.1| + |P.2 * ζ.2| := abs_add_le _ _
                _ ≤ ‖P.1‖ * ‖ζ.1‖ + |P.2| * |ζ.2| := by
                  rw [abs_mul]; exact add_le_add (abs_real_inner_le_norm _ _) le_rfl
                _ ≤ 1 * r + 1 * r := by
                  refine add_le_add (mul_le_mul hP1 h1.le (norm_nonneg _) zero_le_one)
                    (mul_le_mul hP2 h2.le (abs_nonneg _) zero_le_one)
                _ = 2 * r := by ring
            have he_diff : ‖ePhase (inner ℝ P.1 ζ.1 + P.2 * ζ.2) - 1‖ ≤ 1 / 4 := by
              unfold ePhase
              set θ : ℝ := 2 * Real.pi * (inner ℝ P.1 ζ.1 + P.2 * ζ.2)
              have hθ : |θ| ≤ 1 / 8 := by
                dsimp only [θ]
                rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
                have hpi_pos : 0 < Real.pi := Real.pi_pos
                have : 2 * Real.pi * (2 * r) ≤ 2 * Real.pi * (2 * (1 / (32 * Real.pi))) :=
                  mul_le_mul_of_nonneg_left (by linarith) (by positivity)
                have hsimp : 2 * Real.pi * (2 * (1 / (32 * Real.pi))) = 1 / 8 := by
                  field_simp [hpi_pos.ne']; ring
                nlinarith
              have hrewrite : (2 : ℂ) * ↑Real.pi * Complex.I * ↑(inner ℝ P.1 ζ.1 + P.2 * ζ.2) =
                  ↑θ * Complex.I := by dsimp only [θ]; push_cast; ring
              rw [hrewrite]
              have hexp_lip : ‖Complex.exp (↑θ * Complex.I) - 1‖ ≤ |θ| := by
                have hsq : ‖Complex.exp (↑θ * Complex.I) - 1‖ ^ 2 ≤ θ ^ 2 := by
                  rw [Complex.exp_mul_I]
                  have hre : (Complex.cos ↑θ + Complex.sin ↑θ * Complex.I - 1).re = Real.cos θ - 1 := by
                    simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re]
                  have him : (Complex.cos ↑θ + Complex.sin ↑θ * Complex.I - 1).im = Real.sin θ := by
                    simp [Complex.cos_ofReal_im, Complex.sin_ofReal_im, Complex.sin_ofReal_re]
                  rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
                  have htrig : (Real.cos θ - 1) * (Real.cos θ - 1) + Real.sin θ * Real.sin θ =
                      4 * Real.sin (θ / 2) ^ 2 := by
                    have h1 : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
                      have := Real.cos_two_mul' (θ / 2)
                      have hsc := Real.sin_sq_add_cos_sq (θ / 2)
                      rw [show 2 * (θ / 2) = θ by ring] at this
                      linarith
                    have h2 : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
                      have := Real.sin_two_mul (θ / 2)
                      rw [show 2 * (θ / 2) = θ by ring] at this
                      exact this
                    have hsc := Real.sin_sq_add_cos_sq (θ / 2)
                    rw [h1, h2]
                    nlinarith
                  rw [htrig]
                  have hsin : |Real.sin (θ / 2)| ≤ |θ / 2| := Real.abs_sin_le_abs
                  have hsinsq : Real.sin (θ / 2) ^ 2 ≤ (θ / 2) ^ 2 := by
                    rw [← sq_abs (Real.sin (θ / 2)), ← sq_abs (θ / 2)]
                    exact pow_le_pow_left₀ (abs_nonneg _) hsin 2
                  linarith
                nlinarith [norm_nonneg (Complex.exp (↑θ * Complex.I) - 1), sq_abs θ, abs_nonneg θ]
              linarith
            have hfac : ((c_norm * bx ζ.1 * bt ζ.2 : ℝ) : ℂ) * ePhase (inner ℝ P.1 ζ.1 + P.2 * ζ.2) -
                ((c_norm * bx ζ.1 * bt ζ.2 : ℝ) : ℂ) =
                ((c_norm * bx ζ.1 * bt ζ.2 : ℝ) : ℂ) * (ePhase (inner ℝ P.1 ζ.1 + P.2 * ζ.2) - 1) := by
              ring
            rw [hfac, norm_mul, Complex.norm_real, Real.norm_of_nonneg hnn]
            calc (c_norm * bx ζ.1 * bt ζ.2) * ‖ePhase (inner ℝ P.1 ζ.1 + P.2 * ζ.2) - 1‖ ≤
                (c_norm * bx ζ.1 * bt ζ.2) * (1 / 4) :=
              mul_le_mul_of_nonneg_left he_diff hnn
              _ = (1 / 4) * (c_norm * bx ζ.1 * bt ζ.2) := by ring
        calc
          ∫ ζ : Param d, ‖((c_norm * bx ζ.1 * bt ζ.2 : ℝ) : ℂ) *
                ePhase (inner ℝ P.1 ζ.1 + P.2 * ζ.2) -
                ((c_norm * bx ζ.1 * bt ζ.2 : ℝ) : ℂ)‖ ≤
              ∫ ζ : Param d, (1 / 4 : ℝ) * (c_norm * bx ζ.1 * bt ζ.2) := by
            refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
              (hint_int.const_mul _) (Eventually.of_forall hpt)
          _ = (1 / 4 : ℝ) * ∫ ζ : Param d, c_norm * bx ζ.1 * bt ζ.2 := integral_const_mul _ _
          _ = 1 / 2 := by rw [hint_real]; norm_num
      · refine hint_int.mono' ?_ (Eventually.of_forall fun ζ => ?_)
        · exact ((Complex.continuous_ofReal.comp ((continuous_const.mul
            (bx.continuous.comp continuous_fst)).mul (bt.continuous.comp continuous_snd))).mul
            (continuous_ePhase'.comp ((continuous_const.inner continuous_fst).add
              (continuous_const.mul continuous_snd)))).aestronglyMeasurable
        · rw [norm_mul, norm_ePhase', mul_one, Complex.norm_real,
            Real.norm_of_nonneg (mul_nonneg (mul_nonneg hc_pos.le bx.nonneg) bt.nonneg)]
      · exact hint_int.ofReal
    have htri : ‖(2 : ℂ)‖ - ‖w P‖ ≤ ‖w P - (2 : ℂ)‖ := by
      rw [norm_sub_rev]
      exact norm_sub_norm_le (2 : ℂ) (w P)
    have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
    linarith
  · intro ξ τ hne
    rw [fourierD_eq_fourier_Ed] at hne
    have hfun : (fun z : (Ed d) => w ((ofEd d) z)) = (𝓕⁻ h_sch : SchwartzMap (Ed d) ℂ) := by
      funext z; simp [w, w_Ed, toEd, ofEd]
    rw [hfun, ← SchwartzMap.fourier_coe, fourier_fourierInv_eq] at hne
    change h_raw ((toEd d) (ξ, τ)) ≠ 0 at hne
    simp only [h_raw, ne_eq, Complex.ofReal_eq_zero, mul_eq_zero, not_or] at hne
    have h1 : ‖ξ‖ < r := by
      have hm : ξ ∈ Function.support (bx : Space d → ℝ) := by
        simpa [toEd, ofEd] using hne.1.2
      rw [bx.support_eq, Metric.mem_ball, dist_zero_right] at hm; exact hm
    have h2 : |τ| < r := by
      have hm : τ ∈ Function.support (bt : ℝ → ℝ) := by
        simpa [toEd, ofEd] using hne.2
      rw [bt.support_eq, Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hm; exact hm
    exact ⟨h1.le.trans hr_le_δ, h2.le.trans hr_le_δ⟩


private def chartL' (D : ℝ) (θ : Space d) (P : Param d) : Param d :=
  ((1 / D) • orthProj θ P.1 + ((1 / D ^ 2) * inner ℝ P.1 θ) • θ, piProj θ P)

private def chartLInv' (D : ℝ) (θ : Space d) (Q : Param d) : Param d :=
  (D • orthProj θ Q.1 + (D ^ (2 : ℕ) * inner ℝ Q.1 θ) • θ,
   Q.2 - D ^ (2 : ℕ) * inner ℝ Q.1 θ)

private def chartL_adj (D : ℝ) (θ : Space d) (ξ : Space d) (τ : ℝ) : Param d :=
  (τ • θ + (1 / D) • orthProj θ ξ + ((1 / D ^ 2) * inner ℝ ξ θ) • θ, τ)

private def chartL_adj_inv (D : ℝ) (θ : Space d) (ξ : Space d) (τ : ℝ) : Param d :=
  (D • orthProj θ ξ + (D ^ (2 : ℕ) * (inner ℝ ξ θ - τ)) • θ, τ)

private lemma inner_orthProj_self' {θ : Space d} (hθ : θ ∈ unitSphere d) (y : Space d) :
    inner ℝ (orthProj θ y) θ = 0 := by
  rw [unitSphere, mem_sphere_zero_iff_norm] at hθ
  have hsq : inner ℝ θ θ = 1 := by rw [real_inner_self_eq_norm_sq, hθ, one_pow]
  rw [orthProj, inner_sub_left, real_inner_smul_left, hsq, mul_one, sub_self]

private lemma chartL_adj_eq (D : ℝ) {θ : Space d} (hθ : θ ∈ unitSphere d)
    (P : Param d) (ξ : Space d) (τ : ℝ) :
    inner ℝ (chartL' D θ P).1 ξ + (chartL' D θ P).2 * τ =
      inner ℝ P.1 (chartL_adj D θ ξ τ).1 + P.2 * (chartL_adj D θ ξ τ).2 := by
  rw [unitSphere, mem_sphere_zero_iff_norm] at hθ
  have hsq : inner ℝ θ θ = 1 := by rw [real_inner_self_eq_norm_sq, hθ, one_pow]
  simp only [chartL', chartL_adj, orthProj, piProj, inner_add_left, inner_add_right,
    inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm θ ξ]
  ring

private lemma chartL_adj_inv_right {D : ℝ} (hD : D ≠ 0) {θ : Space d} (hθ : θ ∈ unitSphere d)
    (ξ : Space d) (τ : ℝ) :
    chartL_adj D θ (chartL_adj_inv D θ ξ τ).1 (chartL_adj_inv D θ ξ τ).2 = (ξ, τ) := by
  have hnorm : ‖θ‖ = 1 := by rwa [unitSphere, mem_sphere_zero_iff_norm] at hθ
  have hsq : inner ℝ θ θ = 1 := by rw [real_inner_self_eq_norm_sq, hnorm, one_pow]
  refine Prod.ext ?_ rfl
  dsimp only [chartL_adj, chartL_adj_inv]
  have hinner : inner ℝ (D • orthProj θ ξ + (D ^ (2 : ℕ) * (inner ℝ ξ θ - τ)) • θ) θ =
      D ^ (2 : ℕ) * (inner ℝ ξ θ - τ) := by
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
      inner_orthProj_self' hθ, hsq, mul_zero, zero_add, mul_one]
  have horth : orthProj θ (D • orthProj θ ξ + (D ^ (2 : ℕ) * (inner ℝ ξ θ - τ)) • θ) =
      D • orthProj θ ξ := by
    rw [orthProj, hinner, add_sub_cancel_right]
  rw [horth, hinner, smul_smul, show (1 / D) * D = 1 by field_simp [hD], one_smul,
    show 1 / D ^ 2 * (D ^ (2 : ℕ) * (inner ℝ ξ θ - τ)) = inner ℝ ξ θ - τ by field_simp [hD]]
  rw [orthProj, sub_smul]
  abel

private def chartL_clm (D : ℝ) (θ : Space d) : Param d →L[ℝ] Param d :=
  let orthCLM : Space d →L[ℝ] Space d :=
    ContinuousLinearMap.id ℝ (Space d) - (innerSL ℝ θ).smulRight θ
  let fstCLM : Param d →L[ℝ] Space d :=
    ((1 / D) • orthCLM + (1 / D ^ 2) • (innerSL ℝ θ).smulRight θ).comp
      (ContinuousLinearMap.fst ℝ (Space d) ℝ)
  let sndCLM : Param d →L[ℝ] ℝ :=
    ContinuousLinearMap.snd ℝ (Space d) ℝ +
      (innerSL ℝ θ).comp (ContinuousLinearMap.fst ℝ (Space d) ℝ)
  fstCLM.prod sndCLM

private lemma chartL_clm_apply (D : ℝ) (θ : Space d) (P : Param d) :
    chartL_clm D θ P = chartL' D θ P := by
  refine Prod.ext ?_ ?_
  · simp [chartL_clm, chartL', orthProj, innerSL_apply_apply, real_inner_comm, mul_smul]
  · simp [chartL_clm, chartL', piProj, innerSL_apply_apply, real_inner_comm]

private def chartLInv_clm (D : ℝ) (θ : Space d) : Param d →L[ℝ] Param d :=
  let orthCLM : Space d →L[ℝ] Space d :=
    ContinuousLinearMap.id ℝ (Space d) - (innerSL ℝ θ).smulRight θ
  let fstCLM : Param d →L[ℝ] Space d :=
    (D • orthCLM + (D ^ (2 : ℕ)) • (innerSL ℝ θ).smulRight θ).comp
      (ContinuousLinearMap.fst ℝ (Space d) ℝ)
  let sndCLM : Param d →L[ℝ] ℝ :=
    ContinuousLinearMap.snd ℝ (Space d) ℝ -
      (D ^ (2 : ℕ)) • ((innerSL ℝ θ).comp (ContinuousLinearMap.fst ℝ (Space d) ℝ))
  fstCLM.prod sndCLM

private lemma chartLInv_clm_apply (D : ℝ) (θ : Space d) (Q : Param d) :
    chartLInv_clm D θ Q = chartLInv' D θ Q := by
  refine Prod.ext ?_ ?_
  · simp [chartLInv_clm, chartLInv', orthProj, innerSL_apply_apply, real_inner_comm, mul_smul]
  · simp [chartLInv_clm, chartLInv', innerSL_apply_apply, real_inner_comm]

private def chartL_equiv {D : ℝ} (hD : D ≠ 0) {θ : Space d} (hθ : θ ∈ unitSphere d) :
    Param d ≃L[ℝ] Param d :=
  ContinuousLinearEquiv.equivOfInverse (chartL_clm D θ) (chartLInv_clm D θ)
    (fun P => by
      rw [chartL_clm_apply, chartLInv_clm_apply]
      have hnorm : ‖θ‖ = 1 := by rwa [unitSphere, mem_sphere_zero_iff_norm] at hθ
      have hsq : inner ℝ θ θ = 1 := by rw [real_inner_self_eq_norm_sq, hnorm, one_pow]
      set w : Space d := (chartL' D θ P).1
      have hw_inner : inner ℝ w θ = (1 / D ^ (2 : ℕ)) * inner ℝ P.1 θ := by
        dsimp only [w, chartL']
        rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
          inner_orthProj_self' hθ, hsq, mul_zero, zero_add, mul_one]
      have hw_mul : D ^ (2 : ℕ) * inner ℝ w θ = inner ℝ P.1 θ := by
        rw [hw_inner]; field_simp [hD]
      have hw_orth : D • orthProj θ w = orthProj θ P.1 := by
        have h1 : orthProj θ w = (1 / D) • orthProj θ P.1 := by
          rw [orthProj, hw_inner]; dsimp only [w, chartL']; rw [add_sub_cancel_right]
        rw [h1, smul_smul, show D * (1 / D) = 1 by field_simp [hD], one_smul]
      refine Prod.ext ?_ ?_
      · dsimp only [chartLInv']
        rw [show (chartL' D θ P).1 = w from rfl, hw_orth, hw_mul, orthProj, sub_add_cancel]
      · dsimp only [chartLInv']
        rw [show (chartL' D θ P).1 = w from rfl, show (chartL' D θ P).2 = piProj θ P from rfl,
          hw_mul, piProj, add_sub_cancel_right])
    (fun Q => by
      rw [chartL_clm_apply, chartLInv_clm_apply]
      have hnorm : ‖θ‖ = 1 := by rwa [unitSphere, mem_sphere_zero_iff_norm] at hθ
      have hsq : inner ℝ θ θ = 1 := by rw [real_inner_self_eq_norm_sq, hnorm, one_pow]
      set y : Space d := (chartLInv' D θ Q).1
      have hy_inner : inner ℝ y θ = D ^ (2 : ℕ) * inner ℝ Q.1 θ := by
        dsimp only [y, chartLInv']
        rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
          inner_orthProj_self' hθ, hsq, mul_zero, zero_add, mul_one]
      have hy_mul : (1 / D ^ (2 : ℕ)) * inner ℝ y θ = inner ℝ Q.1 θ := by
        rw [hy_inner]; field_simp [hD]
      have hy_orth : (1 / D) • orthProj θ y = orthProj θ Q.1 := by
        have h1 : orthProj θ y = D • orthProj θ Q.1 := by
          rw [orthProj, hy_inner]; dsimp only [y, chartLInv']; rw [add_sub_cancel_right]
        rw [h1, smul_smul, show (1 / D) * D = 1 by field_simp [hD], one_smul]
      refine Prod.ext ?_ ?_
      · dsimp only [chartL']
        rw [show (chartLInv' D θ Q).1 = y from rfl, hy_orth, hy_mul, orthProj, sub_add_cancel]
      · dsimp only [chartL']
        rw [piProj, show (chartLInv' D θ Q).1 = y from rfl,
          show (chartLInv' D θ Q).2 = Q.2 - D ^ (2 : ℕ) * inner ℝ Q.1 θ from rfl,
          hy_inner, sub_add_cancel])

/-! ### Cone-Sector Geometry Algebra for Lemma 3.2 -/

private lemma cone_sector_of_layer_shifts
    {c C_b δ : ℝ} {k : ℕ}
    (hc : 0 < c) (hcb : c < C_b)
    (hδ_pos : 0 < δ) (hδ_le : δ ≤ c / (100 * ((k : ℝ) + 2)))
    {D_i : ℝ} (hD_i : 10 ≤ D_i)
    {θ_i u : Space d} (hθ_i : θ_i ∈ unitSphere d) (hu : u ∈ unitSphere d)
    (hu_θ : ‖u - θ_i‖ ≤ 2 / D_i)
    {ρ : ℝ} (hρ_lo : c ≤ ρ) (hρ_hi : ρ ≤ C_b)
    {ξ_w : Space d} {τ_w : ℝ}
    (hξw : ‖ξ_w‖ ≤ δ / D_i ^ 2) (hτw : |τ_w| ≤ δ / D_i ^ 2)
    {m : ℕ} (hm : m ≤ k)
    (D_l : Fin m → ℝ) (θ_l : Fin m → Space d)
    (s_l a_l : Fin m → ℝ) (v_l : Fin m → Space d)
    (hDl_ge : ∀ r : Fin m, D_i ≤ D_l r)
    (hθl_sph : ∀ r : Fin m, θ_l r ∈ unitSphere d)
    (hθl_dist : ∀ r : Fin m, ‖θ_l r - θ_i‖ ≤ 4 / D_i)
    (hvl_orth : ∀ r : Fin m, inner ℝ (v_l r) (θ_l r) = 0)
    (hsl : ∀ r : Fin m, |s_l r| ≤ δ)
    (hvl : ∀ r : Fin m, ‖v_l r‖ ≤ δ)
    (hal : ∀ r : Fin m, |a_l r| ≤ δ) :
    let ξ : Space d := ρ • u + ξ_w +
      ∑ r : Fin m, (s_l r • θ_l r + (1 / D_l r) • v_l r + (a_l r / (D_l r) ^ 2) • θ_l r)
    let τ : ℝ := ρ + τ_w + ∑ r : Fin m, s_l r
    let C_rad : ℝ := max (100 * (C_b + 1) ^ 2) (100 * (C_b + 1) ^ 2 / c)
    c / 2 ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ C_rad ∧
      ‖(‖ξ‖⁻¹ • ξ) - θ_i‖ ≤ C_rad / D_i ∧
      |τ - ‖ξ‖| ≤ C_rad / D_i ^ 2 := by
  intro ξ τ C_rad
  have hDi_pos : 0 < D_i := by linarith
  have hCb_pos : 0 < C_b := by linarith
  have hθi_norm : ‖θ_i‖ = 1 := by rwa [unitSphere, mem_sphere_zero_iff_norm] at hθ_i
  have hu_norm : ‖u‖ = 1 := by rwa [unitSphere, mem_sphere_zero_iff_norm] at hu
  have hθl_norm : ∀ r : Fin m, ‖θ_l r‖ = 1 := fun r => by
    have := hθl_sph r; rwa [unitSphere, mem_sphere_zero_iff_norm] at this
  have hmk : (m : ℝ) ≤ (k : ℝ) := by exact_mod_cast hm
  have hmδ : ((m : ℝ) + 1) * δ ≤ c / 100 := by
    have h1 : (m : ℝ) + 1 ≤ (k : ℝ) + 2 := by linarith
    have h2 : ((k : ℝ) + 2) * δ ≤ c / 100 := by
      have hpos : 0 < (k : ℝ) + 2 := by positivity
      have := mul_le_mul_of_nonneg_left hδ_le hpos.le
      calc ((k : ℝ) + 2) * δ ≤ ((k : ℝ) + 2) * (c / (100 * ((k : ℝ) + 2))) := this
        _ = c / 100 := by field_simp [hpos.ne']
    nlinarith
  -- Step 1: Bound `‖ξ - ρ • u‖`
  have hpert : ‖ξ - ρ • u‖ ≤ 3 * ((m : ℝ) + 1) * δ := by
    have hdiff : ξ - ρ • u = ξ_w +
        ∑ r : Fin m, (s_l r • θ_l r + (1 / D_l r) • v_l r + (a_l r / (D_l r) ^ 2) • θ_l r) := by
      dsimp only [ξ]; abel
    rw [hdiff]
    have h1 : ‖ξ_w‖ ≤ δ := hξw.trans (div_le_self hδ_pos.le (by nlinarith))
    have h2 : ‖∑ r : Fin m, (s_l r • θ_l r + (1 / D_l r) • v_l r + (a_l r / (D_l r) ^ 2) • θ_l r)‖ ≤
        (m : ℝ) * (3 * δ) := by
      refine (norm_sum_le _ _).trans ?_
      have hterm : ∀ r : Fin m,
          ‖s_l r • θ_l r + (1 / D_l r) • v_l r + (a_l r / (D_l r) ^ 2) • θ_l r‖ ≤ 3 * δ := by
        intro r
        have hDl1 : 1 ≤ D_l r := by linarith [hDl_ge r]
        have ht1 : ‖s_l r • θ_l r‖ ≤ δ := by
          rw [norm_smul, Real.norm_eq_abs, hθl_norm r, mul_one]; exact hsl r
        have ht2 : ‖(1 / D_l r) • v_l r‖ ≤ δ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
          calc (1 / D_l r) * ‖v_l r‖ ≤ 1 * δ :=
            mul_le_mul (div_le_one_of_le₀ hDl1 (by positivity)) (hvl r) (norm_nonneg _) zero_le_one
            _ = δ := one_mul _
        have ht3 : ‖(a_l r / (D_l r) ^ 2) • θ_l r‖ ≤ δ := by
          rw [norm_smul, Real.norm_eq_abs, hθl_norm r, mul_one, abs_div,
            abs_of_pos (show 0 < (D_l r) ^ 2 by positivity)]
          exact (div_le_self (abs_nonneg _) (by nlinarith)).trans (hal r)
        calc
          ‖s_l r • θ_l r + (1 / D_l r) • v_l r + (a_l r / (D_l r) ^ 2) • θ_l r‖ ≤
              ‖s_l r • θ_l r + (1 / D_l r) • v_l r‖ + ‖(a_l r / (D_l r) ^ 2) • θ_l r‖ :=
            norm_add_le _ _
          _ ≤ ‖s_l r • θ_l r‖ + ‖(1 / D_l r) • v_l r‖ + ‖(a_l r / (D_l r) ^ 2) • θ_l r‖ :=
            add_le_add (norm_add_le _ _) le_rfl
          _ ≤ δ + δ + δ := by linarith
          _ = 3 * δ := by ring
      calc
        ∑ r : Fin m, ‖s_l r • θ_l r + (1 / D_l r) • v_l r + (a_l r / (D_l r) ^ 2) • θ_l r‖ ≤
            ∑ _r : Fin m, (3 * δ) := Finset.sum_le_sum fun r _ => hterm r
        _ = (m : ℝ) * (3 * δ) := by simp
    have htri := norm_add_le ξ_w
      (∑ r : Fin m, (s_l r • θ_l r + (1 / D_l r) • v_l r + (a_l r / (D_l r) ^ 2) • θ_l r))
    linarith
  have hρu_norm : ‖ρ • u‖ = ρ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith), hu_norm, mul_one]
  have hξ_lo : c / 2 ≤ ‖ξ‖ := by
    have h1 : ‖ρ • u‖ - ‖ξ‖ ≤ ‖ξ - ρ • u‖ := by
      rw [norm_sub_rev]; exact norm_sub_norm_le _ _
    linarith
  have hξ_hi : ‖ξ‖ ≤ C_b + c / 10 := by
    have h1 : ‖ξ‖ - ‖ρ • u‖ ≤ ‖ξ - ρ • u‖ := norm_sub_norm_le _ _
    linarith
  have hξ_pos : 0 < ‖ξ‖ := by linarith
  -- Step 2: Decompose `ξ = A • θ_i + err`
  let A : ℝ := ρ + ∑ r : Fin m, s_l r
  let err : Space d := ρ • (u - θ_i) + ξ_w +
    ∑ r : Fin m, (s_l r • (θ_l r - θ_i) + (1 / D_l r) • v_l r + (a_l r / (D_l r) ^ 2) • θ_l r)
  have hξ_decomp : ξ = A • θ_i + err := by
    dsimp only [ξ, A, err]
    rw [add_smul, Finset.sum_smul]
    simp only [smul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    abel
  have hA_lo : c / 2 ≤ A := by
    have hs : |∑ r : Fin m, s_l r| ≤ (m : ℝ) * δ := by
      calc |∑ r : Fin m, s_l r| ≤ ∑ r : Fin m, |s_l r| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _r : Fin m, δ := Finset.sum_le_sum fun r _ => hsl r
        _ = (m : ℝ) * δ := by simp
    have := (abs_le.mp hs).1
    dsimp only [A]; linarith
  have hA_hi : A ≤ C_b + c / 10 := by
    have hs : |∑ r : Fin m, s_l r| ≤ (m : ℝ) * δ := by
      calc |∑ r : Fin m, s_l r| ≤ ∑ r : Fin m, |s_l r| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _r : Fin m, δ := Finset.sum_le_sum fun r _ => hsl r
        _ = (m : ℝ) * δ := by simp
    have := (abs_le.mp hs).2
    dsimp only [A]; linarith
  have herr_norm : ‖err‖ ≤ (2 * C_b + c) / D_i := by
    have h1 : ‖ρ • (u - θ_i)‖ ≤ 2 * C_b / D_i := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith)]
      calc ρ * ‖u - θ_i‖ ≤ C_b * (2 / D_i) :=
        mul_le_mul hρ_hi hu_θ (norm_nonneg _) (by linarith)
        _ = 2 * C_b / D_i := by ring
    have h2 : ‖ξ_w‖ ≤ δ / D_i := by
      refine hξw.trans ?_
      rw [div_le_div_iff₀ (by positivity) hDi_pos]
      have hsq : D_i ≤ D_i ^ 2 := by nlinarith
      exact mul_le_mul_of_nonneg_left hsq hδ_pos.le
    have h3 : ‖∑ r : Fin m, (s_l r • (θ_l r - θ_i) + (1 / D_l r) • v_l r +
        (a_l r / (D_l r) ^ 2) • θ_l r)‖ ≤ 6 * (m : ℝ) * δ / D_i := by
      refine (norm_sum_le _ _).trans ?_
      have hterm : ∀ r : Fin m,
          ‖s_l r • (θ_l r - θ_i) + (1 / D_l r) • v_l r + (a_l r / (D_l r) ^ 2) • θ_l r‖ ≤
            6 * δ / D_i := by
        intro r
        have hDl_pos : 0 < D_l r := by linarith [hDl_ge r]
        have ht1 : ‖s_l r • (θ_l r - θ_i)‖ ≤ 4 * δ / D_i := by
          rw [norm_smul, Real.norm_eq_abs]
          calc |s_l r| * ‖θ_l r - θ_i‖ ≤ δ * (4 / D_i) :=
            mul_le_mul (hsl r) (hθl_dist r) (norm_nonneg _) hδ_pos.le
            _ = 4 * δ / D_i := by ring
        have ht2 : ‖(1 / D_l r) • v_l r‖ ≤ δ / D_i := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
          calc
            (1 / D_l r) * ‖v_l r‖ ≤ (1 / D_i) * δ :=
              mul_le_mul (one_div_le_one_div_of_le hDi_pos (hDl_ge r)) (hvl r) (norm_nonneg _)
                (by positivity)
            _ = δ / D_i := by ring
        have ht3 : ‖(a_l r / (D_l r) ^ 2) • θ_l r‖ ≤ δ / D_i := by
          rw [norm_smul, Real.norm_eq_abs, hθl_norm r, mul_one, abs_div,
            abs_of_pos (show 0 < (D_l r) ^ 2 by positivity)]
          have hsq : D_i ≤ (D_l r) ^ 2 := by nlinarith [hDl_ge r]
          calc
            |a_l r| / (D_l r) ^ 2 ≤ δ / (D_l r) ^ 2 :=
              div_le_div_of_nonneg_right (hal r) (by positivity)
            _ ≤ δ / D_i := div_le_div_of_nonneg_left hδ_pos.le hDi_pos hsq
        calc
          ‖s_l r • (θ_l r - θ_i) + (1 / D_l r) • v_l r + (a_l r / (D_l r) ^ 2) • θ_l r‖ ≤
              ‖s_l r • (θ_l r - θ_i)‖ + ‖(1 / D_l r) • v_l r‖ + ‖(a_l r / (D_l r) ^ 2) • θ_l r‖ :=
            (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
          _ ≤ 4 * δ / D_i + δ / D_i + δ / D_i := by linarith
          _ = 6 * δ / D_i := by ring
      calc
        ∑ r : Fin m, ‖s_l r • (θ_l r - θ_i) + (1 / D_l r) • v_l r + (a_l r / (D_l r) ^ 2) • θ_l r‖ ≤
            ∑ _r : Fin m, (6 * δ / D_i) := Finset.sum_le_sum fun r _ => hterm r
        _ = 6 * (m : ℝ) * δ / D_i := by simp; ring
    have htri : ‖err‖ ≤ ‖ρ • (u - θ_i)‖ + ‖ξ_w‖ +
        ‖∑ r : Fin m, (s_l r • (θ_l r - θ_i) + (1 / D_l r) • v_l r +
          (a_l r / (D_l r) ^ 2) • θ_l r)‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    have hnum : 2 * C_b + δ + 6 * (m : ℝ) * δ ≤ 2 * C_b + c := by linarith
    calc ‖err‖ ≤ (2 * C_b + δ + 6 * (m : ℝ) * δ) / D_i := by
          have : 2 * C_b / D_i + δ / D_i + 6 * (m : ℝ) * δ / D_i =
              (2 * C_b + δ + 6 * (m : ℝ) * δ) / D_i := by ring
          linarith
      _ ≤ (2 * C_b + c) / D_i := div_le_div_of_nonneg_right hnum hDi_pos.le
  -- Step 3: Bound `|⟪err, θ_i⟫|` by `O(1 / D_i^2)`
  have herr_inner : |inner ℝ err θ_i| ≤ (2 * C_b + c) / D_i ^ 2 := by
    have hunit_inner : ∀ w : Space d, ‖w‖ = 1 → inner ℝ (w - θ_i) θ_i = -(1 / 2) * ‖w - θ_i‖ ^ 2 := by
      intro w hw
      have hsq : ‖w - θ_i‖ ^ 2 = ‖w‖ ^ 2 - 2 * inner ℝ w θ_i + ‖θ_i‖ ^ 2 :=
        norm_sub_sq_real w θ_i
      rw [hw, hθi_norm, one_pow] at hsq
      rw [inner_sub_left, real_inner_self_eq_norm_sq, hθi_norm, one_pow]
      linarith
    have hexp : inner ℝ err θ_i = ρ * inner ℝ (u - θ_i) θ_i + inner ℝ ξ_w θ_i +
        ∑ r : Fin m, (s_l r * inner ℝ (θ_l r - θ_i) θ_i +
          (1 / D_l r) * inner ℝ (v_l r) (θ_i - θ_l r) +
          (a_l r / (D_l r) ^ 2) * inner ℝ (θ_l r) θ_i) := by
      dsimp only [err]
      rw [inner_add_left, inner_add_left, real_inner_smul_left, sum_inner]
      congr 1
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_smul_left]
      congr 1; congr 1; congr 1
      rw [inner_sub_right, hvl_orth r, sub_zero]
    rw [hexp]
    have h1 : |ρ * inner ℝ (u - θ_i) θ_i| ≤ 2 * C_b / D_i ^ 2 := by
      rw [hunit_inner u hu_norm, abs_mul, abs_of_pos (by linarith), abs_mul,
        abs_of_neg (by norm_num : -(1 / 2 : ℝ) < 0), neg_neg, abs_of_nonneg (sq_nonneg _)]
      have hsq : ‖u - θ_i‖ ^ 2 ≤ (2 / D_i) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hu_θ 2
      calc ρ * ((1 / 2) * ‖u - θ_i‖ ^ 2) ≤ C_b * ((1 / 2) * (2 / D_i) ^ 2) :=
        mul_le_mul hρ_hi (mul_le_mul_of_nonneg_left hsq (by norm_num)) (by positivity) (by linarith)
        _ = 2 * C_b / D_i ^ 2 := by ring
    have h2 : |inner ℝ ξ_w θ_i| ≤ δ / D_i ^ 2 := by
      calc |inner ℝ ξ_w θ_i| ≤ ‖ξ_w‖ * ‖θ_i‖ := abs_real_inner_le_norm _ _
        _ = ‖ξ_w‖ := by rw [hθi_norm, mul_one]
        _ ≤ δ / D_i ^ 2 := hξw
    have h3 : |∑ r : Fin m, (s_l r * inner ℝ (θ_l r - θ_i) θ_i +
          (1 / D_l r) * inner ℝ (v_l r) (θ_i - θ_l r) +
          (a_l r / (D_l r) ^ 2) * inner ℝ (θ_l r) θ_i)| ≤ 13 * (m : ℝ) * δ / D_i ^ 2 := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hterm : ∀ r : Fin m,
          |s_l r * inner ℝ (θ_l r - θ_i) θ_i +
            (1 / D_l r) * inner ℝ (v_l r) (θ_i - θ_l r) +
            (a_l r / (D_l r) ^ 2) * inner ℝ (θ_l r) θ_i| ≤ 13 * δ / D_i ^ 2 := by
        intro r
        have hDl_pos : 0 < D_l r := by linarith [hDl_ge r]
        have ht1 : |s_l r * inner ℝ (θ_l r - θ_i) θ_i| ≤ 8 * δ / D_i ^ 2 := by
          rw [hunit_inner (θ_l r) (hθl_norm r), abs_mul, abs_mul,
            abs_of_neg (by norm_num : -(1 / 2 : ℝ) < 0), neg_neg,
            abs_of_nonneg (sq_nonneg ‖θ_l r - θ_i‖)]
          have hsq : ‖θ_l r - θ_i‖ ^ 2 ≤ (4 / D_i) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (hθl_dist r) 2
          calc |s_l r| * ((1 / 2) * ‖θ_l r - θ_i‖ ^ 2) ≤ δ * ((1 / 2) * (4 / D_i) ^ 2) :=
            mul_le_mul (hsl r) (mul_le_mul_of_nonneg_left hsq (by norm_num)) (by positivity) hδ_pos.le
            _ = 8 * δ / D_i ^ 2 := by ring
        have ht2 : |(1 / D_l r) * inner ℝ (v_l r) (θ_i - θ_l r)| ≤ 4 * δ / D_i ^ 2 := by
          rw [abs_mul, abs_of_pos (by positivity)]
          have hin : |inner ℝ (v_l r) (θ_i - θ_l r)| ≤ δ * (4 / D_i) := by
            calc |inner ℝ (v_l r) (θ_i - θ_l r)| ≤ ‖v_l r‖ * ‖θ_i - θ_l r‖ :=
              abs_real_inner_le_norm _ _
              _ = ‖v_l r‖ * ‖θ_l r - θ_i‖ := by rw [norm_sub_rev]
              _ ≤ δ * (4 / D_i) := mul_le_mul (hvl r) (hθl_dist r) (norm_nonneg _) hδ_pos.le
          calc (1 / D_l r) * |inner ℝ (v_l r) (θ_i - θ_l r)| ≤ (1 / D_i) * (δ * (4 / D_i)) :=
            mul_le_mul (one_div_le_one_div_of_le hDi_pos (hDl_ge r)) hin (abs_nonneg _) (by positivity)
            _ = 4 * δ / D_i ^ 2 := by ring
        have ht3 : |(a_l r / (D_l r) ^ 2) * inner ℝ (θ_l r) θ_i| ≤ δ / D_i ^ 2 := by
          rw [abs_mul, abs_div, abs_of_pos (show 0 < (D_l r) ^ 2 by positivity)]
          have hin : |inner ℝ (θ_l r) θ_i| ≤ 1 := by
            calc |inner ℝ (θ_l r) θ_i| ≤ ‖θ_l r‖ * ‖θ_i‖ := abs_real_inner_le_norm _ _
              _ = 1 := by rw [hθl_norm r, hθi_norm, mul_one]
          have hsq : D_i ^ 2 ≤ (D_l r) ^ 2 := pow_le_pow_left₀ hDi_pos.le (hDl_ge r) 2
          calc |a_l r| / (D_l r) ^ 2 * |inner ℝ (θ_l r) θ_i| ≤ (δ / D_i ^ 2) * 1 :=
            mul_le_mul ((div_le_div_of_nonneg_right (hal r) (by positivity)).trans
              (div_le_div_of_nonneg_left hδ_pos.le (by positivity) hsq)) hin (abs_nonneg _) (by positivity)
            _ = δ / D_i ^ 2 := mul_one _
        calc
          |s_l r * inner ℝ (θ_l r - θ_i) θ_i + (1 / D_l r) * inner ℝ (v_l r) (θ_i - θ_l r) +
              (a_l r / (D_l r) ^ 2) * inner ℝ (θ_l r) θ_i| ≤
              |s_l r * inner ℝ (θ_l r - θ_i) θ_i| +
                |(1 / D_l r) * inner ℝ (v_l r) (θ_i - θ_l r)| +
                |(a_l r / (D_l r) ^ 2) * inner ℝ (θ_l r) θ_i| :=
            (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
          _ ≤ 8 * δ / D_i ^ 2 + 4 * δ / D_i ^ 2 + δ / D_i ^ 2 := by linarith
          _ = 13 * δ / D_i ^ 2 := by ring
      calc
        ∑ r : Fin m, |s_l r * inner ℝ (θ_l r - θ_i) θ_i +
            (1 / D_l r) * inner ℝ (v_l r) (θ_i - θ_l r) +
            (a_l r / (D_l r) ^ 2) * inner ℝ (θ_l r) θ_i| ≤
            ∑ _r : Fin m, (13 * δ / D_i ^ 2) := Finset.sum_le_sum fun r _ => hterm r
        _ = 13 * (m : ℝ) * δ / D_i ^ 2 := by simp; ring
    have htri := (abs_add_le (ρ * inner ℝ (u - θ_i) θ_i + inner ℝ ξ_w θ_i)
      (∑ r : Fin m, (s_l r * inner ℝ (θ_l r - θ_i) θ_i +
        (1 / D_l r) * inner ℝ (v_l r) (θ_i - θ_l r) +
        (a_l r / (D_l r) ^ 2) * inner ℝ (θ_l r) θ_i))).trans
      (add_le_add (abs_add_le _ _) le_rfl)
    have hnum : 2 * C_b + δ + 13 * (m : ℝ) * δ ≤ 2 * C_b + c := by linarith
    have hstep : |ρ * inner ℝ (u - θ_i) θ_i + inner ℝ ξ_w θ_i +
        ∑ r : Fin m, (s_l r * inner ℝ (θ_l r - θ_i) θ_i +
          (1 / D_l r) * inner ℝ (v_l r) (θ_i - θ_l r) +
          (a_l r / (D_l r) ^ 2) * inner ℝ (θ_l r) θ_i)| ≤
        (2 * C_b + δ + 13 * (m : ℝ) * δ) / D_i ^ 2 := by
      have : 2 * C_b / D_i ^ 2 + δ / D_i ^ 2 + 13 * (m : ℝ) * δ / D_i ^ 2 =
          (2 * C_b + δ + 13 * (m : ℝ) * δ) / D_i ^ 2 := by ring
      linarith
    exact hstep.trans (div_le_div_of_nonneg_right hnum (by positivity))
  -- Step 4: Deduce all 4 cone-sector bounds
  have hCrad1 : 100 * (C_b + 1) ^ 2 ≤ C_rad := le_max_left _ _
  have hCrad2 : 100 * (C_b + 1) ^ 2 / c ≤ C_rad := le_max_right _ _
  refine ⟨hξ_lo, ?_, ?_, ?_⟩
  · nlinarith
  · -- Angular bound: `‖(‖ξ‖⁻¹ • ξ) - θ_i‖ ≤ 2 * ‖err‖ / ‖ξ‖`
    have hrew : (‖ξ‖⁻¹ • ξ) - θ_i = ‖ξ‖⁻¹ • ((A - ‖ξ‖) • θ_i + err) := by
      have h1 : (A - ‖ξ‖) • θ_i + err = ξ - ‖ξ‖ • θ_i := by
        rw [sub_smul, hξ_decomp]; abel
      rw [h1, smul_sub, smul_smul, inv_mul_cancel₀ hξ_pos.ne', one_smul]
    have hA_diff : |A - ‖ξ‖| ≤ ‖err‖ := by
      have hAnorm : ‖A • θ_i‖ = A := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith), hθi_norm, mul_one]
      have h1 : ‖A • θ_i‖ - ‖ξ‖ ≤ ‖A • θ_i - ξ‖ := norm_sub_norm_le _ _
      have h2 : ‖ξ‖ - ‖A • θ_i‖ ≤ ‖ξ - A • θ_i‖ := norm_sub_norm_le _ _
      have he1 : ξ - A • θ_i = err := by rw [hξ_decomp]; abel
      have he2 : A • θ_i - ξ = -err := by rw [hξ_decomp]; abel
      rw [hAnorm, he1] at h2
      rw [hAnorm, he2, norm_neg] at h1
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hnorm_le : ‖(‖ξ‖⁻¹ • ξ) - θ_i‖ ≤ 2 * ‖err‖ / ‖ξ‖ := by
      rw [hrew, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hξ_pos)]
      have htri : ‖(A - ‖ξ‖) • θ_i + err‖ ≤ 2 * ‖err‖ := by
        calc ‖(A - ‖ξ‖) • θ_i + err‖ ≤ ‖(A - ‖ξ‖) • θ_i‖ + ‖err‖ := norm_add_le _ _
          _ = |A - ‖ξ‖| + ‖err‖ := by rw [norm_smul, Real.norm_eq_abs, hθi_norm, mul_one]
          _ ≤ 2 * ‖err‖ := by linarith
      calc ‖ξ‖⁻¹ * ‖(A - ‖ξ‖) • θ_i + err‖ ≤ ‖ξ‖⁻¹ * (2 * ‖err‖) :=
        mul_le_mul_of_nonneg_left htri (inv_nonneg.mpr hξ_pos.le)
        _ = 2 * ‖err‖ / ‖ξ‖ := by ring
    refine hnorm_le.trans ?_
    have hstep1 : 2 * ‖err‖ / ‖ξ‖ ≤ 2 * ((2 * C_b + c) / D_i) / (c / 2) := by
      refine div_le_div₀ (by positivity) (by linarith) (by positivity) hξ_lo
    refine hstep1.trans ?_
    have hstep2 : 2 * ((2 * C_b + c) / D_i) / (c / 2) = (4 * (2 * C_b + c) / c) / D_i := by
      field_simp [hc.ne', hDi_pos.ne']; ring
    rw [hstep2]
    refine div_le_div_of_nonneg_right ?_ hDi_pos.le
    have hnum : 4 * (2 * C_b + c) ≤ 100 * (C_b + 1) ^ 2 := by nlinarith
    exact (div_le_div_of_nonneg_right hnum hc.le).trans hCrad2
  · -- Cone thickness: `|τ - ‖ξ‖| ≤ |τ_w| + |‖ξ‖^2 - A^2| / (‖ξ‖ + A)`
    have hsq_diff : ‖ξ‖ ^ 2 - A ^ 2 = 2 * A * inner ℝ err θ_i + ‖err‖ ^ 2 := by
      rw [hξ_decomp, norm_add_sq_real, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith),
        hθi_norm, mul_one, real_inner_smul_left, real_inner_comm]
      ring
    have hsq_abs : |‖ξ‖ ^ 2 - A ^ 2| ≤ (2 * (C_b + c / 10) * (2 * C_b + c) + (2 * C_b + c) ^ 2) / D_i ^ 2 := by
      rw [hsq_diff]
      have ht1 : |2 * A * inner ℝ err θ_i| ≤ 2 * (C_b + c / 10) * (2 * C_b + c) / D_i ^ 2 := by
        rw [abs_mul, abs_of_pos (by linarith : 0 < 2 * A)]
        calc 2 * A * |inner ℝ err θ_i| ≤ 2 * (C_b + c / 10) * ((2 * C_b + c) / D_i ^ 2) :=
          mul_le_mul (by linarith) herr_inner (abs_nonneg _) (by positivity)
          _ = 2 * (C_b + c / 10) * (2 * C_b + c) / D_i ^ 2 := by ring
      have ht2 : |‖err‖ ^ 2| ≤ (2 * C_b + c) ^ 2 / D_i ^ 2 := by
        rw [abs_of_nonneg (sq_nonneg _)]
        have := pow_le_pow_left₀ (norm_nonneg _) herr_norm 2
        simpa [div_pow] using this
      calc |2 * A * inner ℝ err θ_i + ‖err‖ ^ 2| ≤ |2 * A * inner ℝ err θ_i| + |‖err‖ ^ 2| :=
        abs_add_le _ _
        _ ≤ _ := by
          have : 2 * (C_b + c / 10) * (2 * C_b + c) / D_i ^ 2 + (2 * C_b + c) ^ 2 / D_i ^ 2 =
              (2 * (C_b + c / 10) * (2 * C_b + c) + (2 * C_b + c) ^ 2) / D_i ^ 2 := by ring
          linarith
    have hξA_pos : 0 < ‖ξ‖ + A := by linarith
    have hA_ξ_abs : |A - ‖ξ‖| ≤
        ((2 * (C_b + c / 10) * (2 * C_b + c) + (2 * C_b + c) ^ 2) / c) / D_i ^ 2 := by
      have hfac : |‖ξ‖ ^ 2 - A ^ 2| = |A - ‖ξ‖| * (‖ξ‖ + A) := by
        have : ‖ξ‖ ^ 2 - A ^ 2 = -(A - ‖ξ‖) * (‖ξ‖ + A) := by ring
        rw [this, abs_mul, abs_neg, abs_of_pos hξA_pos]
      rw [div_div, mul_comm c (D_i ^ 2), ← div_div]
      have h1 : |A - ‖ξ‖| = |‖ξ‖ ^ 2 - A ^ 2| / (‖ξ‖ + A) := by
        rw [hfac, mul_div_cancel_right₀ _ hξA_pos.ne']
      rw [h1]
      have h2 : |‖ξ‖ ^ 2 - A ^ 2| / (‖ξ‖ + A) ≤ |‖ξ‖ ^ 2 - A ^ 2| / c :=
        div_le_div_of_nonneg_left (abs_nonneg _) hc (by linarith)
      exact h2.trans (div_le_div_of_nonneg_right hsq_abs hc.le)
    have hτ_diff : τ - ‖ξ‖ = τ_w + (A - ‖ξ‖) := by dsimp only [τ, A]; ring
    rw [hτ_diff]
    calc |τ_w + (A - ‖ξ‖)| ≤ |τ_w| + |A - ‖ξ‖| := abs_add_le _ _
      _ ≤ δ / D_i ^ 2 + ((2 * (C_b + c / 10) * (2 * C_b + c) + (2 * C_b + c) ^ 2) / c) / D_i ^ 2 :=
        add_le_add hτw hA_ξ_abs
      _ = (δ + (2 * (C_b + c / 10) * (2 * C_b + c) + (2 * C_b + c) ^ 2) / c) / D_i ^ 2 := by ring
      _ ≤ C_rad / D_i ^ 2 := by
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        have hδ_c : δ ≤ (C_b + 1) ^ 2 / c := by
          have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
          have hδ_le_c : δ ≤ c := by nlinarith only [hmδ, hδ_pos, hm0, hc]
          have h1 : c ^ 2 ≤ (C_b + 1) ^ 2 := by nlinarith only [hc, hcb]
          rw [le_div_iff₀ hc]; nlinarith only [hδ_le_c, h1, hc]
        have hbig : 2 * (C_b + c / 10) * (2 * C_b + c) + (2 * C_b + c) ^ 2 ≤ 99 * (C_b + 1) ^ 2 := by
          nlinarith only [hc, hcb]
        have hdiv : (2 * (C_b + c / 10) * (2 * C_b + c) + (2 * C_b + c) ^ 2) / c ≤
            99 * (C_b + 1) ^ 2 / c := div_le_div_of_nonneg_right hbig hc.le
        have : (C_b + 1) ^ 2 / c + 99 * (C_b + 1) ^ 2 / c = 100 * (C_b + 1) ^ 2 / c := by ring
        linarith


private def fourier1 (f : ℝ → ℂ) (ρ : ℝ) : ℂ :=
  ∫ t : ℝ, f t * ePhase (-(t * ρ))


private lemma fourier1_inv_eq (φ : SchwartzMap ℝ ℂ) (s : ℝ) :
    φ s = ∫ ρ : ℝ, fourier1 (fun t => φ t) ρ * ePhase (s * ρ) := by
  have h1 : φ s = (𝓕⁻ (𝓕 φ) : SchwartzMap ℝ ℂ) s := by rw [fourierInv_fourier_eq]
  rw [h1, SchwartzMap.fourierInv_coe, Real.fourierInv_eq]
  refine integral_congr_ae (Eventually.of_forall fun ρ => ?_)
  dsimp only
  have hft : (𝓕 φ : SchwartzMap ℝ ℂ) ρ = fourier1 (fun t => φ t) ρ := by
    rw [SchwartzMap.fourier_coe, Real.fourier_eq]
    unfold fourier1
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    dsimp only
    rw [Circle.smul_def, smul_eq_mul, Real.fourierChar_apply, mul_comm, RCLike.inner_apply,
      conj_trivial]
    unfold ePhase; congr 1; congr 1; push_cast; ring
  rw [hft, Circle.smul_def, smul_eq_mul, Real.fourierChar_apply, mul_comm, RCLike.inner_apply,
    conj_trivial]
  unfold ePhase; congr 1; congr 1; push_cast; ring

private lemma fourier1_integrable (φ : SchwartzMap ℝ ℂ) :
    Integrable (fun ρ : ℝ => fourier1 (fun t => φ t) ρ) volume := by
  have hft : (fun ρ : ℝ => fourier1 (fun t => φ t) ρ) = fun ρ => (𝓕 φ : SchwartzMap ℝ ℂ) ρ := by
    funext ρ
    rw [SchwartzMap.fourier_coe, Real.fourier_eq]
    unfold fourier1
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    dsimp only
    rw [Circle.smul_def, smul_eq_mul, Real.fourierChar_apply, mul_comm, RCLike.inner_apply,
      conj_trivial]
    unfold ePhase; congr 1; congr 1; push_cast; ring
  rw [hft]
  exact (𝓕 φ).integrable

private lemma fourierD_schwartz_mul_dualExtOp_supp
    (Ψ : SchwartzMap (Param d) ℂ) (φ₁ : SchwartzMap ℝ ℂ)
    (h : Metric.sphere (0 : Space d) 1 × ℝ → ℂ)
    (hh_meas : AEStronglyMeasurable h (sphereProdMeasD d))
    (hh_int : Integrable h (sphereProdMeasD d))
    (ξ : Space d) (τ : ℝ)
    (hne : fourierD (fun P => Ψ P * dualExtOp (fun t => φ₁ t) h P) ξ τ ≠ 0) :
    ∃ (z : Metric.sphere (0 : Space d) 1 × ℝ) (ρ : ℝ),
      h z ≠ 0 ∧ fourier1 (fun t => φ₁ t) ρ ≠ 0 ∧
        fourierD (fun P => Ψ P) (ξ - ρ • (z.1 : Space d)) (τ - ρ) ≠ 0 := by
  -- Express `dualExtOp` as product integral
  obtain ⟨B₀, hB₀⟩ := φ₁.decay' 0 0
  have hφ_bd : ∀ s : ℝ, ‖φ₁ s‖ ≤ max 0 B₀ := fun s => by
    have h1 := hB₀ s; rw [pow_zero, one_mul, norm_iteratedFDeriv_zero] at h1
    exact h1.trans (le_max_right _ _)
  have hdual_eq : ∀ P : Param d, dualExtOp (fun t => φ₁ t) h P =
      ∫ z, φ₁ (piProj (z.1 : Space d) P - z.2) * h z ∂(sphereProdMeasD d) := by
    intro P
    unfold dualExtOp sphereProdMeasD
    have hint : Integrable (fun z : Metric.sphere (0 : Space d) 1 × ℝ =>
        φ₁ (piProj (z.1 : Space d) P - z.2) * h z) (sphereProdMeasD d) := by
      refine (hh_int.norm.const_mul (max 0 B₀)).mono' ?_ (Eventually.of_forall fun z => ?_)
      · have hc : Continuous (fun z : Metric.sphere (0 : Space d) 1 × ℝ =>
            φ₁ (piProj (z.1 : Space d) P - z.2)) := by
          refine φ₁.continuous.comp ?_
          unfold piProj
          exact (continuous_const.add (continuous_const.inner
            (continuous_subtypeVal.comp continuous_fst))).sub continuous_snd
        exact hc.aestronglyMeasurable.mul hh_meas
      · rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hφ_bd _) (norm_nonneg _)
    exact (integral_prod _ hint).symm
  -- Swap `∫ P` and `∫ z`
  have hint_Pz : Integrable (Function.uncurry fun (P : Param d) (z : Metric.sphere (0 : Space d) 1 × ℝ) =>
      Ψ P * (φ₁ (piProj (z.1 : Space d) P - z.2) * h z) * ePhase (-(inner ℝ P.1 ξ + P.2 * τ)))
      ((volume : Measure (Param d)).prod (sphereProdMeasD d)) := by
    have hprod : Integrable (fun p : Param d × (Metric.sphere (0 : Space d) 1 × ℝ) =>
        (max 0 B₀ * ‖Ψ p.1‖) * ‖h p.2‖)
        ((volume : Measure (Param d)).prod (sphereProdMeasD d)) :=
      ((schwartz_paramD_integrable Ψ).norm.const_mul (max 0 B₀)).mul_prod hh_int.norm
    refine hprod.mono' ?_ (Eventually.of_forall fun p => ?_)
    · have h1 : Continuous (fun p : Param d × (Metric.sphere (0 : Space d) 1 × ℝ) => Ψ p.1) :=
        Ψ.continuous.comp continuous_fst
      have h2 : Continuous (fun p : Param d × (Metric.sphere (0 : Space d) 1 × ℝ) =>
          φ₁ (piProj (p.2.1 : Space d) p.1 - p.2.2)) := by
        refine φ₁.continuous.comp ?_
        unfold piProj
        exact ((continuous_snd.comp continuous_fst).add
          ((continuous_fst.comp continuous_fst).inner
            (continuous_subtypeVal.comp (continuous_fst.comp continuous_snd)))).sub
          (continuous_snd.comp continuous_snd)
      have h3 : AEStronglyMeasurable (fun p : Param d × (Metric.sphere (0 : Space d) 1 × ℝ) => h p.2)
          ((volume : Measure (Param d)).prod (sphereProdMeasD d)) :=
        hh_meas.comp_snd
      have h4 : Continuous (fun p : Param d × (Metric.sphere (0 : Space d) 1 × ℝ) =>
          ePhase (-(inner ℝ p.1.1 ξ + p.1.2 * τ))) :=
        continuous_ePhase'.comp ((((continuous_fst.comp continuous_fst).inner continuous_const).add
          ((continuous_snd.comp continuous_fst).mul continuous_const)).neg)
      exact ((h1.aestronglyMeasurable.mul (h2.aestronglyMeasurable.mul h3)).mul
        h4.aestronglyMeasurable)
    · dsimp only [Function.uncurry]
      rw [norm_mul, norm_mul, norm_mul, norm_ePhase', mul_one]
      have hle : ‖Ψ p.1‖ * (‖φ₁ (piProj (p.2.1 : Space d) p.1 - p.2.2)‖ * ‖h p.2‖) ≤
          ‖Ψ p.1‖ * (max 0 B₀ * ‖h p.2‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hφ_bd _) (norm_nonneg _)) (norm_nonneg _)
      linarith
  have hswap1 : fourierD (fun P => Ψ P * dualExtOp (fun t => φ₁ t) h P) ξ τ =
      ∫ z, h z * (∫ P : Param d, Ψ P * φ₁ (piProj (z.1 : Space d) P - z.2) *
        ePhase (-(inner ℝ P.1 ξ + P.2 * τ))) ∂(sphereProdMeasD d) := by
    unfold fourierD
    have hrew : (fun P : Param d => Ψ P * dualExtOp (fun t => φ₁ t) h P *
          ePhase (-(inner ℝ P.1 ξ + P.2 * τ))) =
        fun P => ∫ z, Ψ P * (φ₁ (piProj (z.1 : Space d) P - z.2) * h z) *
          ePhase (-(inner ℝ P.1 ξ + P.2 * τ)) ∂(sphereProdMeasD d) := by
      funext P
      rw [hdual_eq P, ← integral_const_mul, ← integral_mul_const]
    rw [hrew, integral_integral_swap hint_Pz]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    dsimp only
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun P => by ring)
  -- For fixed `z`, swap `∫ P` and `∫ ρ`
  have hinner_eq : ∀ z : Metric.sphere (0 : Space d) 1 × ℝ,
      (∫ P : Param d, Ψ P * φ₁ (piProj (z.1 : Space d) P - z.2) *
          ePhase (-(inner ℝ P.1 ξ + P.2 * τ))) =
      ∫ ρ : ℝ, fourier1 (fun t => φ₁ t) ρ * ePhase (-(z.2 * ρ)) *
        fourierD (fun P => Ψ P) (ξ - ρ • (z.1 : Space d)) (τ - ρ) := by
    intro z
    have hsub : (fun P : Param d => Ψ P * φ₁ (piProj (z.1 : Space d) P - z.2) *
          ePhase (-(inner ℝ P.1 ξ + P.2 * τ))) =
        fun P => ∫ ρ : ℝ, Ψ P * (fourier1 (fun t => φ₁ t) ρ *
          ePhase ((piProj (z.1 : Space d) P - z.2) * ρ)) *
          ePhase (-(inner ℝ P.1 ξ + P.2 * τ)) := by
      funext P
      rw [fourier1_inv_eq φ₁, ← integral_const_mul, ← integral_mul_const]
    rw [hsub]
    have hint_Pρ : Integrable (Function.uncurry fun (P : Param d) (ρ : ℝ) =>
        Ψ P * (fourier1 (fun t => φ₁ t) ρ * ePhase ((piProj (z.1 : Space d) P - z.2) * ρ)) *
          ePhase (-(inner ℝ P.1 ξ + P.2 * τ))) (volume.prod volume) := by
      have hprod : Integrable (fun p : Param d × ℝ =>
          ‖Ψ p.1‖ * ‖fourier1 (fun t => φ₁ t) p.2‖) (volume.prod volume) :=
        (schwartz_paramD_integrable Ψ).norm.mul_prod (fourier1_integrable φ₁).norm
      refine hprod.mono' ?_ (Eventually.of_forall fun p => ?_)
      · have h1 : Continuous (fun p : Param d × ℝ => Ψ p.1) := Ψ.continuous.comp continuous_fst
        have h2 : Continuous (fun p : Param d × ℝ => fourier1 (fun t => φ₁ t) p.2) := by
          have hft : (fun ρ : ℝ => fourier1 (fun t => φ₁ t) ρ) = fun ρ => (𝓕 φ₁ : SchwartzMap ℝ ℂ) ρ := by
            funext ρ
            rw [SchwartzMap.fourier_coe, Real.fourier_eq]
            unfold fourier1
            refine integral_congr_ae (Eventually.of_forall fun t => ?_)
            dsimp only
            rw [Circle.smul_def, smul_eq_mul, Real.fourierChar_apply, mul_comm, RCLike.inner_apply,
              conj_trivial]
            unfold ePhase; congr 1; congr 1; push_cast; ring
          exact ((𝓕 φ₁).continuous.comp continuous_snd) |> fun hc => by
            convert hc using 1; funext p; exact congrFun hft p.2
        have h3 : Continuous (fun p : Param d × ℝ =>
            ePhase ((piProj (z.1 : Space d) p.1 - z.2) * p.2)) := by
          refine continuous_ePhase'.comp ?_
          unfold piProj
          exact (((continuous_snd.comp continuous_fst).add
            ((continuous_fst.comp continuous_fst).inner continuous_const)).sub
            continuous_const).mul continuous_snd
        have h4 : Continuous (fun p : Param d × ℝ =>
            ePhase (-(inner ℝ p.1.1 ξ + p.1.2 * τ))) :=
          continuous_ePhase'.comp ((((continuous_fst.comp continuous_fst).inner continuous_const).add
            ((continuous_snd.comp continuous_fst).mul continuous_const)).neg)
        exact ((h1.mul (h2.mul h3)).mul h4).aestronglyMeasurable
      · dsimp only [Function.uncurry]
        rw [norm_mul, norm_mul, norm_mul, norm_ePhase', norm_ePhase', mul_one, mul_one]
    rw [integral_integral_swap hint_Pρ]
    refine integral_congr_ae (Eventually.of_forall fun ρ => ?_)
    dsimp only
    unfold fourierD
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun P => ?_)
    have hph : ePhase ((piProj (z.1 : Space d) P - z.2) * ρ) *
        ePhase (-(inner ℝ P.1 ξ + P.2 * τ)) =
        ePhase (-(z.2 * ρ)) *
          ePhase (-(inner ℝ P.1 (ξ - ρ • (z.1 : Space d)) + P.2 * (τ - ρ))) := by
      rw [← ePhase_add', ← ePhase_add']
      congr 1
      unfold piProj
      rw [inner_sub_right, real_inner_smul_right]
      ring
    calc
      Ψ P * (fourier1 (fun t => φ₁ t) ρ * ePhase ((piProj (z.1 : Space d) P - z.2) * ρ)) *
          ePhase (-(inner ℝ P.1 ξ + P.2 * τ)) =
          Ψ P * fourier1 (fun t => φ₁ t) ρ *
            (ePhase ((piProj (z.1 : Space d) P - z.2) * ρ) *
              ePhase (-(inner ℝ P.1 ξ + P.2 * τ))) := by ring
      _ = Ψ P * fourier1 (fun t => φ₁ t) ρ *
            (ePhase (-(z.2 * ρ)) *
              ePhase (-(inner ℝ P.1 (ξ - ρ • (z.1 : Space d)) + P.2 * (τ - ρ)))) := by rw [hph]
      _ = fourier1 (fun t => φ₁ t) ρ * ePhase (-(z.2 * ρ)) *
            (Ψ P * ePhase (-(inner ℝ P.1 (ξ - ρ • (z.1 : Space d)) + P.2 * (τ - ρ)))) := by ring
  rw [hswap1] at hne
  by_contra hall
  push Not at hall
  apply hne
  refine integral_eq_zero_of_ae (Eventually.of_forall fun z => ?_)
  dsimp only
  by_cases hz : h z = 0
  · simp [hz]
  · rw [hinner_eq z]
    suffices h0 : ∫ ρ : ℝ, fourier1 (fun t => φ₁ t) ρ * ePhase (-(z.2 * ρ)) *
        fourierD (fun P => Ψ P) (ξ - ρ • (z.1 : Space d)) (τ - ρ) = 0 by simp [h0]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun ρ => ?_)
    by_cases hρ : fourier1 (fun t => φ₁ t) ρ = 0
    · simp [hρ]
    · simp [hall z ρ hz hρ]

/-! ### Part 8: Weighted Global `LocalEphiProp 3` and Sampling Inequality -/

private lemma lLog_two_pow_mul_le {Z : ℝ} (hZ : 2 ≤ Z) (m : ℕ) :
    lLog ((2 : ℝ) ^ (m + 1) * Z) ≤ ((m + 2 : ℕ) : ℝ) * lLog Z := by
  unfold lLog
  have hZpos : 0 < Z := by linarith
  have hlogZ : 0 ≤ Real.log (2 + Z) := Real.log_nonneg (by linarith)
  have hineq : 2 + (2 : ℝ) ^ (m + 1) * Z ≤ (2 + Z) ^ (m + 2) := by
    have h2 : (2 : ℝ) ^ (m + 1) ≤ (2 + Z) ^ (m + 1) :=
      pow_le_pow_left₀ (by norm_num) (by linarith) (m + 1)
    have h1 : (2 : ℝ) ≤ 2 * (2 + Z) ^ (m + 1) := by
      have : (1 : ℝ) ≤ (2 + Z) ^ (m + 1) := one_le_pow₀ (by linarith)
      linarith
    calc
      2 + (2 : ℝ) ^ (m + 1) * Z ≤ 2 * (2 + Z) ^ (m + 1) + (2 + Z) ^ (m + 1) * Z :=
        add_le_add h1 (mul_le_mul_of_nonneg_right h2 hZpos.le)
      _ = (2 + Z) ^ (m + 1) * (2 + Z) := by ring
      _ = (2 + Z) ^ (m + 2) := by rw [← pow_succ]
  have hlog : Real.log (2 + (2 : ℝ) ^ (m + 1) * Z) ≤ ((m + 2 : ℕ) : ℝ) * Real.log (2 + Z) := by
    calc
      Real.log (2 + (2 : ℝ) ^ (m + 1) * Z) ≤ Real.log ((2 + Z) ^ (m + 2)) :=
        Real.log_le_log (by positivity) hineq
      _ = ((m + 2 : ℕ) : ℝ) * Real.log (2 + Z) := Real.log_pow (2 + Z) (m + 2)
  have hm2 : (1 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ m + 2 by omega)
  rw [mul_add, mul_one]
  linarith

private lemma qCrit_bounds {d : ℕ} (hd : 3 ≤ d) : 2 < qCrit d ∧ qCrit d ≤ 3 := by
  have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  unfold qCrit
  constructor
  · rw [lt_div_iff₀ (by linarith)]; linarith
  · rw [div_le_iff₀ (by linarith)]; linarith

private lemma weighted_localEphi_d (d : ℕ) (hd : 3 ≤ d)
    (hEphi : LocalEphiProp d)
    (φ₁ : SchwartzMap ℝ ℂ)
    (hφ_supp : HasCompactSupport (fun ρ : ℝ => ∫ t : ℝ, φ₁ t * ePhase (-(t * ρ))))
    (hφ_zero : (0 : ℝ) ∉ tsupport (fun ρ : ℝ => ∫ t : ℝ, φ₁ t * ePhase (-(t * ρ))))
    (w : SchwartzMap (Param d) ℂ) :
    ∃ C_wE : ℝ, 1 ≤ C_wE ∧
      ∀ (Z : ℝ) (P₀ : Param d) (g : Metric.sphere (0 : Space d) 1 × ℝ → ℂ),
        2 ≤ Z →
        AEStronglyMeasurable g (sphereProdMeasD d) →
        AEStronglyMeasurable (dualExtOp (fun t => φ₁ t) g) volume →
        eLpNorm (fun P : Param d => w ((1 / Z) • (P - P₀)) * dualExtOp (fun t => φ₁ t) g P)
            (ENNReal.ofReal (qCrit d)) volume ≤
          ENNReal.ofReal (C_wE * lLog Z ^ (2 / qCrit d)) *
            eLpNorm g (ENNReal.ofReal (qCrit d)) (sphereProdMeasD d) := by
  have hqb := qCrit_bounds hd
  set q : ℝ := qCrit d
  have hq2 : 2 < q := hqb.1
  have hq3 : q ≤ 3 := hqb.2
  have hq0 : 0 < q := by linarith
  obtain ⟨C_E, hCE_pos, hCE⟩ := hEphi φ₁ hφ_supp hφ_zero
  obtain ⟨Cw0, hCw0⟩ := w.decay' 0 0
  obtain ⟨Cw3, hCw3⟩ := w.decay' 3 0
  let C_w : ℝ := max 1 (8 * max (max 0 Cw0) (max 0 Cw3))
  have hCw_ge1 : 1 ≤ C_w := le_max_left _ _
  have hw_bd0 : ∀ Q : Param d, ‖w Q‖ ≤ C_w := fun Q => by
    have h1 := hCw0 Q; rw [pow_zero, one_mul, norm_iteratedFDeriv_zero] at h1
    change ‖w Q‖ ≤ Cw0 at h1
    have h2 : Cw0 ≤ max (max 0 Cw0) (max 0 Cw3) := (le_max_right 0 Cw0).trans (le_max_left _ _)
    have h3 : 0 ≤ max (max 0 Cw0) (max 0 Cw3) := (le_max_left 0 Cw0).trans (le_max_left _ _)
    have h4 : 8 * max (max 0 Cw0) (max 0 Cw3) ≤ C_w := le_max_right _ _
    linarith
  have hw_bd3 : ∀ Q : Param d, euclidParamNorm Q ^ 3 * ‖w Q‖ ≤ C_w := fun Q => by
    have h1 := hCw3 Q; rw [norm_iteratedFDeriv_zero] at h1
    have heuc : euclidParamNorm Q ≤ 2 * ‖Q‖ := by
      unfold euclidParamNorm
      have hfst : ‖Q.1‖ ≤ ‖Q‖ := norm_fst_le Q
      have hsnd : |Q.2| ≤ ‖Q‖ := by simpa [Real.norm_eq_abs] using norm_snd_le Q
      have hsq : ‖Q.1‖ ^ 2 + Q.2 ^ 2 ≤ (2 * ‖Q‖) ^ 2 := by
        have h1sq : ‖Q.1‖ ^ 2 ≤ ‖Q‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hfst 2
        have h2sq : Q.2 ^ 2 ≤ ‖Q‖ ^ 2 := by
          rw [← sq_abs Q.2]; exact pow_le_pow_left₀ (abs_nonneg _) hsnd 2
        nlinarith
      calc Real.sqrt (‖Q.1‖ ^ 2 + Q.2 ^ 2) ≤ Real.sqrt ((2 * ‖Q‖) ^ 2) := Real.sqrt_le_sqrt hsq
        _ = 2 * ‖Q‖ := Real.sqrt_sq (by positivity)
    have heuc3 : euclidParamNorm Q ^ 3 ≤ 8 * ‖Q‖ ^ 3 := by
      calc euclidParamNorm Q ^ 3 ≤ (2 * ‖Q‖) ^ 3 :=
            pow_le_pow_left₀ (Real.sqrt_nonneg _) heuc 3
        _ = 8 * ‖Q‖ ^ 3 := by ring
    have h2 : Cw3 ≤ max (max 0 Cw0) (max 0 Cw3) := (le_max_right 0 Cw3).trans (le_max_right _ _)
    have h3 : 0 ≤ max (max 0 Cw0) (max 0 Cw3) := (le_max_left 0 Cw0).trans (le_max_left _ _)
    calc euclidParamNorm Q ^ 3 * ‖w Q‖ ≤ (8 * ‖Q‖ ^ 3) * ‖w Q‖ :=
          mul_le_mul_of_nonneg_right heuc3 (norm_nonneg _)
      _ = 8 * (‖Q‖ ^ 3 * ‖w Q‖) := by ring
      _ ≤ 8 * Cw3 := mul_le_mul_of_nonneg_left h1 (by norm_num)
      _ ≤ 8 * max (max 0 Cw0) (max 0 Cw3) := by linarith
      _ ≤ C_w := le_max_right _ _
  let C_wE : ℝ := max 1 (5 * C_w * C_E)
  refine ⟨C_wE, le_max_left _ _, ?_⟩
  intro Z P₀ g hZ hg_meas hE_meas
  have hZ_pos : 0 < Z := by linarith
  have hq_ne0 : ENNReal.ofReal q ≠ 0 := by rw [ne_eq, ENNReal.ofReal_eq_zero]; linarith
  have hq_netop : ENNReal.ofReal q ≠ ⊤ := ENNReal.ofReal_ne_top
  have hlZ_ge1 : 1 ≤ lLog Z := by
    unfold lLog; linarith [Real.log_nonneg (show (1 : ℝ) ≤ 2 + Z by linarith)]
  let F : Param d → ℂ := fun P => w ((1 / Z) • (P - P₀)) * dualExtOp (fun t => φ₁ t) g P
  let B0 : Set (Param d) := paramBall P₀ Z
  let A : ℕ → Set (Param d) := fun m =>
    paramBall P₀ ((2 : ℝ) ^ (m + 1) * Z) \ paramBall P₀ ((2 : ℝ) ^ m * Z)
  have hcov : (Set.univ : Set (Param d)) ⊆ B0 ∪ ⋃ m : ℕ, A m := by
    intro P _
    by_cases h0 : P ∈ B0
    · exact Or.inl h0
    · right
      have hge : Z ≤ euclidParamNorm (P - P₀) := by simpa [B0, paramBall] using h0
      obtain ⟨N, hN⟩ := exists_nat_gt (euclidParamNorm (P - P₀) / Z)
      have hex : ∃ m : ℕ, euclidParamNorm (P - P₀) < (2 : ℝ) ^ (m + 1) * Z := by
        refine ⟨N, ?_⟩
        have h2N : (N : ℝ) < (2 : ℝ) ^ (N + 1) := by
          have : N < 2 ^ (N + 1) := lt_trans (Nat.lt_succ_self N) Nat.lt_two_pow_self
          exact_mod_cast this
        rw [div_lt_iff₀ hZ_pos] at hN; nlinarith
      let m := Nat.find hex
      have hm_lt : euclidParamNorm (P - P₀) < (2 : ℝ) ^ (m + 1) * Z := Nat.find_spec hex
      have hm_ge : (2 : ℝ) ^ m * Z ≤ euclidParamNorm (P - P₀) := by
        cases hm_eq : m with
        | zero => simpa using hge
        | succ m' =>
          have hnot := Nat.find_min hex (show m' < m by omega)
          push Not at hnot; simpa using hnot
      exact Set.mem_iUnion.mpr ⟨m, hm_lt, by simpa [paramBall] using hm_ge⟩
  have hE_ball : ∀ R : ℝ, 2 ≤ R →
      ∫⁻ P in paramBall P₀ R, ‖dualExtOp (fun t => φ₁ t) g P‖ₑ ^ q ≤
        ENNReal.ofReal ((C_E * lLog R ^ (2 / q)) ^ q) *
          (eLpNorm g (ENNReal.ofReal q) (sphereProdMeasD d)) ^ q := by
    intro R hR
    have hE := hCE R P₀ g hR hg_meas
    have hpow := ENNReal.rpow_le_rpow hE hq0.le
    rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le,
      ENNReal.ofReal_rpow_of_nonneg (by
        have : 1 ≤ lLog R := by unfold lLog; linarith [Real.log_nonneg (show (1 : ℝ) ≤ 2 + R by linarith)]
        positivity) hq0.le] at hpow
    have hlhs : (eLpNorm (dualExtOp (fun t => φ₁ t) g) (ENNReal.ofReal q)
          ((volume.prod volume).restrict (paramBall P₀ R))) ^ q =
        ∫⁻ P in paramBall P₀ R, ‖dualExtOp (fun t => φ₁ t) g P‖ₑ ^ q := by
      rw [eLpNorm_eq_eLpNorm' hq_ne0 hq_netop, eLpNorm',
        ENNReal.toReal_ofReal hq0.le,
        ← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne', ENNReal.rpow_one]
      · rfl
      · rw [← Measure.volume_eq_prod]; exact hE_meas.restrict
    rwa [hlhs] at hpow
  have hB0_bound : ∫⁻ P in B0, ‖F P‖ₑ ^ q ≤
      ENNReal.ofReal ((C_w * C_E * lLog Z ^ (2 / q)) ^ q) *
        (eLpNorm g (ENNReal.ofReal q) (sphereProdMeasD d)) ^ q := by
    have hpt : ∀ P : Param d, ‖F P‖ₑ ^ q ≤
        ENNReal.ofReal (C_w ^ q) * ‖dualExtOp (fun t => φ₁ t) g P‖ₑ ^ q := by
      intro P
      dsimp only [F]
      rw [← ofReal_norm_eq_eNorm', norm_mul, ENNReal.ofReal_mul (norm_nonneg _),
        ENNReal.mul_rpow_of_nonneg _ _ hq0.le,
        ofReal_norm_eq_eNorm' (dualExtOp (fun t => φ₁ t) g P),
        ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq0.le]
      exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (norm_nonneg _) (hw_bd0 _) hq0.le)) zero_le
    calc ∫⁻ P in B0, ‖F P‖ₑ ^ q
        ≤ ∫⁻ P in B0, ENNReal.ofReal (C_w ^ q) * ‖dualExtOp (fun t => φ₁ t) g P‖ₑ ^ q := lintegral_mono hpt
      _ = ENNReal.ofReal (C_w ^ q) * ∫⁻ P in B0, ‖dualExtOp (fun t => φ₁ t) g P‖ₑ ^ q :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (C_w ^ q) *
            (ENNReal.ofReal ((C_E * lLog Z ^ (2 / q)) ^ q) *
              (eLpNorm g (ENNReal.ofReal q) (sphereProdMeasD d)) ^ q) :=
          mul_le_mul_of_nonneg_left (hE_ball Z hZ) zero_le
      _ = ENNReal.ofReal ((C_w * C_E * lLog Z ^ (2 / q)) ^ q) *
            (eLpNorm g (ENNReal.ofReal q) (sphereProdMeasD d)) ^ q := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
          congr 2
          rw [← Real.mul_rpow (by positivity) (by positivity), mul_assoc]
  have hAm_bound : ∀ m : ℕ, ∫⁻ P in A m, ‖F P‖ₑ ^ q ≤
      ENNReal.ofReal ((2 * C_w * C_E * lLog Z ^ (2 / q)) ^ q) *
        ((1 / 16 : ℝ≥0∞) ^ m) *
        (eLpNorm g (ENNReal.ofReal q) (sphereProdMeasD d)) ^ q := by
    intro m
    have hpt : ∀ P ∈ A m, ‖F P‖ₑ ^ q ≤
        ENNReal.ofReal ((C_w / ((2 : ℝ) ^ m) ^ 3) ^ q) * ‖dualExtOp (fun t => φ₁ t) g P‖ₑ ^ q := by
      intro P hP
      have hge : (2 : ℝ) ^ m * Z ≤ euclidParamNorm (P - P₀) := by
        have := hP.2; simpa [paramBall] using this
      have heuc_scaled : (2 : ℝ) ^ m ≤ euclidParamNorm ((1 / Z) • (P - P₀)) := by
        have heq : euclidParamNorm ((1 / Z) • (P - P₀)) = (1 / Z) * euclidParamNorm (P - P₀) := by
          unfold euclidParamNorm
          simp only [Prod.smul_fst, Prod.smul_snd, norm_smul, Real.norm_eq_abs,
            abs_of_pos (one_div_pos.mpr hZ_pos), smul_eq_mul]
          rw [mul_pow, mul_pow, ← mul_add, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
        rw [heq, one_div, inv_mul_eq_div, le_div_iff₀ hZ_pos]; exact hge
      have hw_le : ‖w ((1 / Z) • (P - P₀))‖ ≤ C_w / ((2 : ℝ) ^ m) ^ 3 := by
        rw [le_div_iff₀ (by positivity)]
        have h3 := hw_bd3 ((1 / Z) • (P - P₀))
        have hpow : ((2 : ℝ) ^ m) ^ 3 ≤ euclidParamNorm ((1 / Z) • (P - P₀)) ^ 3 :=
          pow_le_pow_left₀ (by positivity) heuc_scaled 3
        calc ‖w ((1 / Z) • (P - P₀))‖ * ((2 : ℝ) ^ m) ^ 3
            ≤ ‖w ((1 / Z) • (P - P₀))‖ * euclidParamNorm ((1 / Z) • (P - P₀)) ^ 3 :=
              mul_le_mul_of_nonneg_left hpow (norm_nonneg _)
          _ = euclidParamNorm ((1 / Z) • (P - P₀)) ^ 3 * ‖w ((1 / Z) • (P - P₀))‖ := by ring
          _ ≤ C_w := h3
      dsimp only [F]
      rw [← ofReal_norm_eq_eNorm', norm_mul, ENNReal.ofReal_mul (norm_nonneg _),
        ENNReal.mul_rpow_of_nonneg _ _ hq0.le,
        ofReal_norm_eq_eNorm' (dualExtOp (fun t => φ₁ t) g P),
        ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq0.le]
      exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (norm_nonneg _) hw_le hq0.le)) zero_le
    have hR : 2 ≤ (2 : ℝ) ^ (m + 1) * Z := by
      have : (1 : ℝ) ≤ (2 : ℝ) ^ (m + 1) := one_le_pow₀ (by norm_num)
      nlinarith
    have hsub : A m ⊆ paramBall P₀ ((2 : ℝ) ^ (m + 1) * Z) := Set.diff_subset
    calc ∫⁻ P in A m, ‖F P‖ₑ ^ q
        ≤ ∫⁻ P in A m, ENNReal.ofReal ((C_w / ((2 : ℝ) ^ m) ^ 3) ^ q) *
            ‖dualExtOp (fun t => φ₁ t) g P‖ₑ ^ q :=
          setLIntegral_mono' (by
            have hopen : ∀ r : ℝ, IsOpen (paramBall P₀ r) := fun r => by
              unfold paramBall euclidParamNorm
              exact isOpen_lt (Real.continuous_sqrt.comp (((continuous_fst.sub continuous_const).norm.pow 2).add
                ((continuous_snd.sub continuous_const).pow 2))) continuous_const
            exact (hopen _).measurableSet.diff (hopen _).measurableSet) hpt
      _ = ENNReal.ofReal ((C_w / ((2 : ℝ) ^ m) ^ 3) ^ q) *
            ∫⁻ P in A m, ‖dualExtOp (fun t => φ₁ t) g P‖ₑ ^ q :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal ((C_w / ((2 : ℝ) ^ m) ^ 3) ^ q) *
            ∫⁻ P in paramBall P₀ ((2 : ℝ) ^ (m + 1) * Z), ‖dualExtOp (fun t => φ₁ t) g P‖ₑ ^ q :=
          mul_le_mul_of_nonneg_left (lintegral_mono_set hsub) zero_le
      _ ≤ ENNReal.ofReal ((C_w / ((2 : ℝ) ^ m) ^ 3) ^ q) *
            (ENNReal.ofReal ((C_E * lLog ((2 : ℝ) ^ (m + 1) * Z) ^ (2 / q)) ^ q) *
              (eLpNorm g (ENNReal.ofReal q) (sphereProdMeasD d)) ^ q) :=
          mul_le_mul_of_nonneg_left (hE_ball _ hR) zero_le
      _ ≤ ENNReal.ofReal ((2 * C_w * C_E * lLog Z ^ (2 / q)) ^ q) *
            ((1 / 16 : ℝ≥0∞) ^ m) *
            (eLpNorm g (ENNReal.ofReal q) (sphereProdMeasD d)) ^ q := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
          refine mul_le_mul_of_nonneg_right ?_ zero_le
          have h16 : ((1 / 16 : ℝ≥0∞) ^ m) = ENNReal.ofReal ((1 / 16 : ℝ) ^ m) := by
            rw [ENNReal.ofReal_pow (by norm_num)]
            congr 1
            rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 16), ENNReal.ofReal_one]
            norm_num
          rw [h16, ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have hlogm := lLog_two_pow_mul_le hZ m
          have hm2_le : ((m + 2 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (m + 1) := by
            have hall : ∀ n : ℕ, n + 2 ≤ 2 ^ (n + 1) := by
              intro n; induction n with
              | zero => norm_num
              | succ k ih => calc k + 1 + 2 ≤ 2 * (k + 2) := by omega
                                _ ≤ 2 * 2 ^ (k + 1) := Nat.mul_le_mul_left 2 ih
                                _ = 2 ^ (k + 2) := by ring
            exact_mod_cast hall m
          have h2q_le1 : 2 / q ≤ 1 := (div_le_one hq0).mpr hq2.le
          have hlog_rp : lLog ((2 : ℝ) ^ (m + 1) * Z) ^ (2 / q) ≤
              2 * (2 : ℝ) ^ m * lLog Z ^ (2 / q) := by
            have h0 : 0 ≤ lLog ((2 : ℝ) ^ (m + 1) * Z) := by
              unfold lLog; linarith [Real.log_nonneg (show (1 : ℝ) ≤ 2 + (2 : ℝ) ^ (m + 1) * Z by linarith)]
            have h1 : lLog ((2 : ℝ) ^ (m + 1) * Z) ^ (2 / q) ≤
                (((m + 2 : ℕ) : ℝ) * lLog Z) ^ (2 / q) :=
              Real.rpow_le_rpow h0 hlogm (by positivity)
            rw [Real.mul_rpow (Nat.cast_nonneg _) (le_trans zero_le_one hlZ_ge1)] at h1
            have h2 : ((m + 2 : ℕ) : ℝ) ^ (2 / q) ≤ ((m + 2 : ℕ) : ℝ) := by
              have hge1 : (1 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ m + 2 by omega)
              calc ((m + 2 : ℕ) : ℝ) ^ (2 / q) ≤ ((m + 2 : ℕ) : ℝ) ^ (1 : ℝ) :=
                    Real.rpow_le_rpow_of_exponent_le hge1 h2q_le1
                _ = ((m + 2 : ℕ) : ℝ) := Real.rpow_one _
            have h3 : ((m + 2 : ℕ) : ℝ) ^ (2 / q) ≤ 2 * (2 : ℝ) ^ m := by
              calc ((m + 2 : ℕ) : ℝ) ^ (2 / q) ≤ (2 : ℝ) ^ (m + 1) := h2.trans hm2_le
                _ = 2 * (2 : ℝ) ^ m := by rw [pow_succ']
            exact h1.trans (mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg (le_trans zero_le_one hlZ_ge1) _))
          have hbase : (C_w / ((2 : ℝ) ^ m) ^ 3) * (C_E * lLog ((2 : ℝ) ^ (m + 1) * Z) ^ (2 / q)) ≤
              (2 * C_w * C_E * lLog Z ^ (2 / q)) / ((2 : ℝ) ^ m) ^ 2 := by
            have h1 := mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hlog_rp hCE_pos.le)
              (show 0 ≤ C_w / ((2 : ℝ) ^ m) ^ 3 by positivity)
            refine h1.trans (le_of_eq ?_)
            have h2ne : (2 : ℝ) ^ m ≠ 0 := by positivity
            field_simp [h2ne]
          have hl_nn : 0 ≤ lLog ((2 : ℝ) ^ (m + 1) * Z) := by
            unfold lLog; linarith [Real.log_nonneg (show (1 : ℝ) ≤ 2 + (2 : ℝ) ^ (m + 1) * Z by linarith)]
          have hqpow := Real.rpow_le_rpow (by positivity) hbase hq0.le
          rw [← Real.mul_rpow (by positivity) (by positivity)]
          refine hqpow.trans ?_
          rw [Real.div_rpow (by positivity) (by positivity), div_eq_mul_inv]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have h2m_ge1 : (1 : ℝ) ≤ ((2 : ℝ) ^ m) ^ 2 := one_le_pow₀ (one_le_pow₀ (by norm_num))
          have h4_le : (((2 : ℝ) ^ m) ^ 2) ^ (2 : ℝ) ≤ (((2 : ℝ) ^ m) ^ 2) ^ q :=
            Real.rpow_le_rpow_of_exponent_le h2m_ge1 hq2.le
          have hinv_le : ((((2 : ℝ) ^ m) ^ 2) ^ q)⁻¹ ≤ ((((2 : ℝ) ^ m) ^ 2) ^ (2 : ℝ))⁻¹ :=
            inv_anti₀ (by positivity) h4_le
          refine hinv_le.trans (le_of_eq ?_)
          rw [Real.rpow_two, ← pow_mul, show 2 * 2 = 4 by norm_num, pow_right_comm,
            show (2 : ℝ) ^ 4 = 16 by norm_num, one_div, inv_pow]
  have htot : ∫⁻ P : Param d, ‖F P‖ₑ ^ q ≤
      ENNReal.ofReal ((C_wE * lLog Z ^ (2 / q)) ^ q) *
        (eLpNorm g (ENNReal.ofReal q) (sphereProdMeasD d)) ^ q := by
    have hsplit : ∫⁻ P : Param d, ‖F P‖ₑ ^ q ≤
        (∫⁻ P in B0, ‖F P‖ₑ ^ q) + ∑' m : ℕ, ∫⁻ P in A m, ‖F P‖ₑ ^ q := by
      calc ∫⁻ P : Param d, ‖F P‖ₑ ^ q = ∫⁻ P in Set.univ, ‖F P‖ₑ ^ q := by rw [Measure.restrict_univ]
        _ ≤ ∫⁻ P in B0 ∪ ⋃ m : ℕ, A m, ‖F P‖ₑ ^ q := lintegral_mono_set hcov
        _ ≤ (∫⁻ P in B0, ‖F P‖ₑ ^ q) + ∫⁻ P in ⋃ m : ℕ, A m, ‖F P‖ₑ ^ q := lintegral_union_le _ _ _
        _ ≤ (∫⁻ P in B0, ‖F P‖ₑ ^ q) + ∑' m : ℕ, ∫⁻ P in A m, ‖F P‖ₑ ^ q :=
            add_le_add le_rfl (lintegral_iUnion_le _ _)
    refine hsplit.trans ?_
    have htsum : (∑' m : ℕ, ∫⁻ P in A m, ‖F P‖ₑ ^ q) ≤
        ENNReal.ofReal (2 * (2 * C_w * C_E * lLog Z ^ (2 / q)) ^ q) *
          (eLpNorm g (ENNReal.ofReal q) (sphereProdMeasD d)) ^ q := by
      calc (∑' m : ℕ, ∫⁻ P in A m, ‖F P‖ₑ ^ q)
          ≤ ∑' m : ℕ, (ENNReal.ofReal ((2 * C_w * C_E * lLog Z ^ (2 / q)) ^ q) *
              (eLpNorm g (ENNReal.ofReal q) (sphereProdMeasD d)) ^ q) *
              ((1 / 16 : ℝ≥0∞) ^ m) := by
            refine ENNReal.tsum_le_tsum fun m => ?_
            rw [mul_right_comm]; exact hAm_bound m
        _ = (ENNReal.ofReal ((2 * C_w * C_E * lLog Z ^ (2 / q)) ^ q) *
              (eLpNorm g (ENNReal.ofReal q) (sphereProdMeasD d)) ^ q) *
              (∑' m : ℕ, (1 / 16 : ℝ≥0∞) ^ m) := ENNReal.tsum_mul_left
        _ ≤ (ENNReal.ofReal ((2 * C_w * C_E * lLog Z ^ (2 / q)) ^ q) *
              (eLpNorm g (ENNReal.ofReal q) (sphereProdMeasD d)) ^ q) * 2 := by
            refine mul_le_mul_of_nonneg_left ?_ zero_le
            rw [ENNReal.tsum_geometric]
            have hsub : (1 : ℝ≥0∞) - 1 / 16 = ENNReal.ofReal (15 / 16) := by
              have h16 : (1 / 16 : ℝ≥0∞) = ENNReal.ofReal (1 / 16) := by
                rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one]; norm_num
              rw [h16, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by norm_num)]; norm_num
            rw [hsub, ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 15 / 16),
              ← ENNReal.ofReal_ofNat 2]
            exact ENNReal.ofReal_le_ofReal (by norm_num)
        _ = ENNReal.ofReal (2 * (2 * C_w * C_E * lLog Z ^ (2 / q)) ^ q) *
              (eLpNorm g (ENNReal.ofReal q) (sphereProdMeasD d)) ^ q := by
            rw [mul_right_comm]; congr 1
            rw [show (2 : ℝ≥0∞) = ENNReal.ofReal (2 : ℝ) by norm_num,
              ← ENNReal.ofReal_mul (by positivity)]
            congr 1; ring
    calc (∫⁻ P in B0, ‖F P‖ₑ ^ q) + (∑' m : ℕ, ∫⁻ P in A m, ‖F P‖ₑ ^ q)
        ≤ ENNReal.ofReal ((C_w * C_E * lLog Z ^ (2 / q)) ^ q) *
            (eLpNorm g (ENNReal.ofReal q) (sphereProdMeasD d)) ^ q +
          ENNReal.ofReal (2 * (2 * C_w * C_E * lLog Z ^ (2 / q)) ^ q) *
            (eLpNorm g (ENNReal.ofReal q) (sphereProdMeasD d)) ^ q :=
          add_le_add hB0_bound htsum
      _ = (ENNReal.ofReal ((C_w * C_E * lLog Z ^ (2 / q)) ^ q) +
            ENNReal.ofReal (2 * (2 * C_w * C_E * lLog Z ^ (2 / q)) ^ q)) *
            (eLpNorm g (ENNReal.ofReal q) (sphereProdMeasD d)) ^ q := by rw [add_mul]
      _ ≤ ENNReal.ofReal ((C_wE * lLog Z ^ (2 / q)) ^ q) *
            (eLpNorm g (ENNReal.ofReal q) (sphereProdMeasD d)) ^ q := by
          refine mul_le_mul_of_nonneg_right ?_ zero_le
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          set X : ℝ := C_w * C_E * lLog Z ^ (2 / q)
          have hX_nn : 0 ≤ X := by positivity
          have h2q : (2 : ℝ) ^ q ≤ 8 := by
            calc (2 : ℝ) ^ q ≤ (2 : ℝ) ^ (3 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hq3
              _ = 8 := by norm_num
          have h5q : (25 : ℝ) ≤ (5 : ℝ) ^ q := by
            calc (25 : ℝ) = (5 : ℝ) ^ (2 : ℝ) := by norm_num
              _ ≤ (5 : ℝ) ^ q := Real.rpow_le_rpow_of_exponent_le (by norm_num) hq2.le
          have h1 : 5 * C_w * C_E ≤ C_wE := le_max_right _ _
          have h2 : (5 * X) ^ q ≤ (C_wE * lLog Z ^ (2 / q)) ^ q := by
            refine Real.rpow_le_rpow (by positivity) ?_ hq0.le
            have : 5 * X = (5 * C_w * C_E) * lLog Z ^ (2 / q) := by dsimp only [X]; ring
            rw [this]
            exact mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg (le_trans zero_le_one hlZ_ge1) _)
          have h3 : X ^ q + 2 * (2 * X) ^ q ≤ (5 * X) ^ q := by
            rw [Real.mul_rpow (by norm_num) hX_nn, Real.mul_rpow (by norm_num) hX_nn]
            have hXq_nn : 0 ≤ X ^ q := Real.rpow_nonneg hX_nn q
            nlinarith
          have heq2 : 2 * C_w * C_E * lLog Z ^ (2 / q) = 2 * X := by dsimp only [X]; ring
          rw [heq2]; exact h3.trans h2
  have hF_meas : AEStronglyMeasurable F volume :=
    ((w.continuous.comp ((continuous_id.sub continuous_const).const_smul (1 / Z))).aestronglyMeasurable).mul hE_meas
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq_ne0 hq_netop hF_meas, ENNReal.toReal_ofReal hq0.le]
  have hroot := ENNReal.rpow_le_rpow htot (one_div_nonneg.mpr hq0.le)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hq0.le),
    ← ENNReal.rpow_mul, mul_one_div_cancel hq0.ne', ENNReal.rpow_one,
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (one_div_nonneg.mpr hq0.le),
    ← Real.rpow_mul (by positivity), mul_one_div_cancel hq0.ne', Real.rpow_one] at hroot
  exact hroot


private def radSign (b : Bool) : ℝ := if b then 1 else -1

private lemma radSign_sq (b : Bool) : radSign b ^ 2 = 1 := by
  cases b <;> norm_num [radSign]

private lemma radSign_not (b : Bool) : radSign (!b) = -radSign b := by
  cases b <;> norm_num [radSign]

private def radAvg {ι : Type*} [Fintype ι] [DecidableEq ι] (f : (ι → Bool) → ℝ) : ℝ :=
  ((Fintype.card (ι → Bool) : ℝ)⁻¹) * ∑ ε : ι → Bool, f ε

private lemma radAvg_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] {f : (ι → Bool) → ℝ}
    (hf : ∀ ε, 0 ≤ f ε) : 0 ≤ radAvg f := by
  unfold radAvg
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun ε _ => hf ε)

private lemma radAvg_mono {ι : Type*} [Fintype ι] [DecidableEq ι] {f g : (ι → Bool) → ℝ}
    (h : ∀ ε, f ε ≤ g ε) : radAvg f ≤ radAvg g := by
  unfold radAvg
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ε _ => h ε)
    (inv_nonneg.mpr (Nat.cast_nonneg _))

private lemma radAvg_const {ι : Type*} [Fintype ι] [DecidableEq ι] (c : ℝ) :
    radAvg (fun _ : ι → Bool => c) = c := by
  unfold radAvg
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc]
  have hpos : (0 : ℝ) < (Fintype.card (ι → Bool) : ℝ) := by
    have : 0 < Fintype.card (ι → Bool) := Fintype.card_pos
    exact_mod_cast this
  rw [inv_mul_cancel₀ hpos.ne', one_mul]

private lemma radAvg_sum {ι κ : Type*} [Fintype ι] [DecidableEq ι] (s : Finset κ) (f : κ → (ι → Bool) → ℝ) :
    radAvg (fun ε => ∑ a ∈ s, f a ε) = ∑ a ∈ s, radAvg (f a) := by
  unfold radAvg
  rw [Finset.sum_comm, Finset.mul_sum]

private lemma radAvg_mul_const {ι : Type*} [Fintype ι] [DecidableEq ι] (c : ℝ) (f : (ι → Bool) → ℝ) :
    radAvg (fun ε => c * f ε) = c * radAvg f := by
  unfold radAvg
  rw [← Finset.mul_sum]
  ring

private lemma radAvg_neg_flip {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι)
    (f : (ι → Bool) → ℝ) (hflip : ∀ ε, f (Function.update ε a (!ε a)) = -f ε) :
    radAvg f = 0 := by
  unfold radAvg
  suffices hsum : ∑ ε : ι → Bool, f ε = 0 by rw [hsum, mul_zero]
  let flip : (ι → Bool) ≃ (ι → Bool) :=
    { toFun := fun ε => Function.update ε a (!ε a)
      invFun := fun ε => Function.update ε a (!ε a)
      left_inv := fun ε => by
        funext x
        by_cases hx : x = a
        · subst hx; simp
        · simp [hx]
      right_inv := fun ε => by
        funext x
        by_cases hx : x = a
        · subst hx; simp
        · simp [hx] }
  have h1 : ∑ ε : ι → Bool, f (flip ε) = ∑ ε : ι → Bool, f ε :=
    Equiv.sum_comp flip f
  have h2 : ∑ ε : ι → Bool, f (flip ε) = -(∑ ε : ι → Bool, f ε) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun ε _ => hflip ε
  linarith

private lemma radAvg_pair {ι : Type*} [Fintype ι] [DecidableEq ι] (a b : ι) :
    radAvg (fun ε : ι → Bool => radSign (ε a) * radSign (ε b)) = if a = b then 1 else 0 := by
  split_ifs with hab
  · subst hab
    have : (fun ε : ι → Bool => radSign (ε a) * radSign (ε a)) = fun _ => 1 := by
      funext ε; rw [← sq, radSign_sq]
    rw [this, radAvg_const]
  · refine radAvg_neg_flip a _ fun ε => ?_
    simp [Function.update_self, Function.update_of_ne (Ne.symm hab), radSign_not]

private lemma radAvg_quad {ι : Type*} [Fintype ι] [DecidableEq ι] (a b c d : ι) :
    radAvg (fun ε : ι → Bool =>
        radSign (ε a) * radSign (ε b) * radSign (ε c) * radSign (ε d)) =
      if (a = b ∧ c = d) ∨ (a = c ∧ b = d) ∨ (a = d ∧ b = c) then 1 else 0 := by
  split_ifs with h
  · have h1 : (fun ε : ι → Bool =>
        radSign (ε a) * radSign (ε b) * radSign (ε c) * radSign (ε d)) = fun _ => 1 := by
      funext ε
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · calc radSign (ε a) * radSign (ε a) * radSign (ε c) * radSign (ε c) =
              (radSign (ε a) ^ 2) * (radSign (ε c) ^ 2) := by ring
          _ = 1 := by rw [radSign_sq, radSign_sq, mul_one]
      · calc radSign (ε a) * radSign (ε b) * radSign (ε a) * radSign (ε b) =
              (radSign (ε a) ^ 2) * (radSign (ε b) ^ 2) := by ring
          _ = 1 := by rw [radSign_sq, radSign_sq, mul_one]
      · calc radSign (ε a) * radSign (ε b) * radSign (ε b) * radSign (ε a) =
              (radSign (ε a) ^ 2) * (radSign (ε b) ^ 2) := by ring
          _ = 1 := by rw [radSign_sq, radSign_sq, mul_one]
    rw [h1, radAvg_const]
  · push Not at h
    rcases h with ⟨h1, h2, h3⟩
    by_cases hab : a = b
    · subst hab
      have hcd : c ≠ d := h1 rfl
      by_cases hca : c = a
      · subst hca
        refine radAvg_neg_flip d _ fun ε => ?_
        simp [Function.update_self, Function.update_of_ne hcd, radSign_not]
      · refine radAvg_neg_flip c _ fun ε => ?_
        simp [Function.update_self, Function.update_of_ne (Ne.symm hca),
          Function.update_of_ne (Ne.symm hcd), radSign_not]
    · by_cases hac : a = c
      · subst hac
        have hbd : b ≠ d := h2 rfl
        refine radAvg_neg_flip b _ fun ε => ?_
        simp [Function.update_self, Function.update_of_ne hab,
          Function.update_of_ne (Ne.symm hbd), radSign_not]
      · by_cases had : a = d
        · subst had
          have hbc : b ≠ c := h3 rfl
          refine radAvg_neg_flip b _ fun ε => ?_
          simp [Function.update_self, Function.update_of_ne hab,
            Function.update_of_ne (Ne.symm hbc), radSign_not]
        · refine radAvg_neg_flip a _ fun ε => ?_
          simp [Function.update_self, Function.update_of_ne (Ne.symm hab),
            Function.update_of_ne (Ne.symm hac), Function.update_of_ne (Ne.symm had), radSign_not]

private lemma radAvg_sq_norm {ι : Type*} [Fintype ι] [DecidableEq ι] (v : ι → ℂ) :
    radAvg (fun ε : ι → Bool => ‖∑ a : ι, (radSign (ε a) : ℂ) * v a‖ ^ 2) =
      ∑ a : ι, ‖v a‖ ^ 2 := by
  have hexp : ∀ ε : ι → Bool,
      ‖∑ a : ι, (radSign (ε a) : ℂ) * v a‖ ^ 2 =
        ∑ a : ι, ∑ b : ι, (radSign (ε a) * radSign (ε b)) * ((v a * star (v b)).re) := by
    intro ε
    have hnorm : (‖∑ a : ι, (radSign (ε a) : ℂ) * v a‖ ^ 2 : ℝ) =
        ((∑ a : ι, (radSign (ε a) : ℂ) * v a) *
          (starRingEnd ℂ) (∑ b : ι, (radSign (ε b) : ℂ) * v b)).re := by
      rw [Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
    rw [hnorm, map_sum, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [map_mul, Complex.star_def, Complex.conj_ofReal]
    have hre : ((radSign (ε a) : ℂ) * v a * ((radSign (ε b) : ℂ) * (starRingEnd ℂ) (v b))).re =
        (radSign (ε a) * radSign (ε b)) * (v a * star (v b)).re := by
      have heq : (radSign (ε a) : ℂ) * v a * ((radSign (ε b) : ℂ) * (starRingEnd ℂ) (v b)) =
          ((radSign (ε a) * radSign (ε b) : ℝ) : ℂ) * (v a * star (v b)) := by
        push_cast; simp only [Complex.star_def]; ring
      rw [heq, Complex.re_ofReal_mul]
    exact hre
  simp_rw [hexp]
  rw [radAvg_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [radAvg_sum]
  have hinner : ∑ b : ι, radAvg (fun ε => (radSign (ε a) * radSign (ε b)) * (v a * star (v b)).re) =
      (v a * star (v a)).re := by
    have hcongr : ∀ b : ι,
        radAvg (fun ε => (radSign (ε a) * radSign (ε b)) * (v a * star (v b)).re) =
          if a = b then (v a * star (v b)).re else 0 := by
      intro b
      have hcomm : (fun ε : ι → Bool => (radSign (ε a) * radSign (ε b)) * (v a * star (v b)).re) =
          fun ε => (v a * star (v b)).re * (radSign (ε a) * radSign (ε b)) := by
        funext ε; ring
      rw [hcomm, radAvg_mul_const, radAvg_pair]
      split_ifs <;> simp
    simp_rw [hcongr]
    simp
  rw [hinner, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]

private lemma radAvg_four_norm_le {ι : Type*} [Fintype ι] [DecidableEq ι] (v : ι → ℂ) :
    radAvg (fun ε : ι → Bool => ‖∑ a : ι, (radSign (ε a) : ℂ) * v a‖ ^ 4) ≤
      3 * (∑ a : ι, ‖v a‖ ^ 2) ^ 2 := by
  have hexp2 : ∀ ε : ι → Bool,
      ‖∑ a : ι, (radSign (ε a) : ℂ) * v a‖ ^ 2 =
        ∑ a : ι, ∑ b : ι, (radSign (ε a) * radSign (ε b)) * ((v a * star (v b)).re) := by
    intro ε
    have hnorm : (‖∑ a : ι, (radSign (ε a) : ℂ) * v a‖ ^ 2 : ℝ) =
        ((∑ a : ι, (radSign (ε a) : ℂ) * v a) *
          (starRingEnd ℂ) (∑ b : ι, (radSign (ε b) : ℂ) * v b)).re := by
      rw [Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
    rw [hnorm, map_sum, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [map_mul, Complex.conj_ofReal]
    have heq : (radSign (ε a) : ℂ) * v a * ((radSign (ε b) : ℂ) * (starRingEnd ℂ) (v b)) =
        ((radSign (ε a) * radSign (ε b) : ℝ) : ℂ) * (v a * star (v b)) := by
      push_cast; simp only [Complex.star_def]; ring
    rw [heq, Complex.re_ofReal_mul]
  let w : ι → ι → ℝ := fun a b => (v a * star (v b)).re
  have hw_le : ∀ a b, |w a b| ≤ ‖v a‖ * ‖v b‖ := by
    intro a b
    calc |w a b| ≤ ‖v a * star (v b)‖ := Complex.abs_re_le_norm _
      _ = ‖v a‖ * ‖v b‖ := by rw [norm_mul, norm_star]
  have hexp4 : ∀ ε : ι → Bool,
      ‖∑ a : ι, (radSign (ε a) : ℂ) * v a‖ ^ 4 =
        ∑ a : ι, ∑ b : ι, ∑ c : ι, ∑ d : ι,
          (w a b * w c d) * (radSign (ε a) * radSign (ε b) * radSign (ε c) * radSign (ε d)) := by
    intro ε
    have h4 : ‖∑ a : ι, (radSign (ε a) : ℂ) * v a‖ ^ 4 =
        (‖∑ a : ι, (radSign (ε a) : ℂ) * v a‖ ^ 2) *
          (‖∑ a : ι, (radSign (ε a) : ℂ) * v a‖ ^ 2) := by ring
    rw [h4, hexp2 ε, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    dsimp only [w]; ring
  simp_rw [hexp4]
  rw [radAvg_sum]
  simp_rw [radAvg_sum, radAvg_mul_const, radAvg_quad]
  have hterm : ∀ a b c d : ι,
      w a b * w c d * (if (a = b ∧ c = d) ∨ (a = c ∧ b = d) ∨ (a = d ∧ b = c) then (1 : ℝ) else 0) ≤
        (if a = b ∧ c = d then ‖v a‖ ^ 2 * ‖v c‖ ^ 2 else 0) +
        (if a = c ∧ b = d then ‖v a‖ ^ 2 * ‖v b‖ ^ 2 else 0) +
        (if a = d ∧ b = c then ‖v a‖ ^ 2 * ‖v b‖ ^ 2 else 0) := by
    intro a b c d
    have hbound : w a b * w c d ≤ ‖v a‖ * ‖v b‖ * (‖v c‖ * ‖v d‖) := by
      calc w a b * w c d ≤ |w a b * w c d| := le_abs_self _
        _ = |w a b| * |w c d| := abs_mul _ _
        _ ≤ (‖v a‖ * ‖v b‖) * (‖v c‖ * ‖v d‖) :=
          mul_le_mul (hw_le a b) (hw_le c d) (abs_nonneg _) (by positivity)
    by_cases h1 : a = b ∧ c = d
    · have hif : (if (a = b ∧ c = d) ∨ (a = c ∧ b = d) ∨ (a = d ∧ b = c) then (1 : ℝ) else 0) = 1 :=
        if_pos (Or.inl h1)
      rw [hif, mul_one, if_pos h1]
      rcases h1 with ⟨rfl, rfl⟩
      have h2nn : 0 ≤ if a = c ∧ a = c then ‖v a‖ ^ 2 * ‖v a‖ ^ 2 else 0 := by
        split_ifs <;> positivity
      have h3nn : 0 ≤ if a = c ∧ a = c then ‖v a‖ ^ 2 * ‖v a‖ ^ 2 else 0 := by
        split_ifs <;> positivity
      have hsq : ‖v a‖ * ‖v a‖ * (‖v c‖ * ‖v c‖) = ‖v a‖ ^ 2 * ‖v c‖ ^ 2 := by ring
      linarith
    · by_cases h2 : a = c ∧ b = d
      · have hif : (if (a = b ∧ c = d) ∨ (a = c ∧ b = d) ∨ (a = d ∧ b = c) then (1 : ℝ) else 0) = 1 :=
          if_pos (Or.inr (Or.inl h2))
        rw [hif, mul_one, if_neg h1, if_pos h2, zero_add]
        rcases h2 with ⟨rfl, rfl⟩
        have h3nn : 0 ≤ if a = b ∧ b = a then ‖v a‖ ^ 2 * ‖v b‖ ^ 2 else 0 := by
          split_ifs <;> positivity
        have hsq : ‖v a‖ * ‖v b‖ * (‖v a‖ * ‖v b‖) = ‖v a‖ ^ 2 * ‖v b‖ ^ 2 := by ring
        linarith
      · by_cases h3 : a = d ∧ b = c
        · have hif : (if (a = b ∧ c = d) ∨ (a = c ∧ b = d) ∨ (a = d ∧ b = c) then (1 : ℝ) else 0) = 1 :=
            if_pos (Or.inr (Or.inr h3))
          rw [hif, mul_one, if_neg h1, if_neg h2, if_pos h3, zero_add, zero_add]
          rcases h3 with ⟨rfl, rfl⟩
          have hsq : ‖v a‖ * ‖v b‖ * (‖v b‖ * ‖v a‖) = ‖v a‖ ^ 2 * ‖v b‖ ^ 2 := by ring
          linarith
        · have hif : (if (a = b ∧ c = d) ∨ (a = c ∧ b = d) ∨ (a = d ∧ b = c) then (1 : ℝ) else 0) = 0 :=
            if_neg (by tauto)
          rw [hif, mul_zero, if_neg h1, if_neg h2, if_neg h3]
          norm_num
  have hsum_le :
      (∑ a : ι, ∑ b : ι, ∑ c : ι, ∑ d : ι,
        w a b * w c d * (if (a = b ∧ c = d) ∨ (a = c ∧ b = d) ∨ (a = d ∧ b = c) then (1 : ℝ) else 0)) ≤
      (∑ a : ι, ∑ b : ι, ∑ c : ι, ∑ d : ι,
        ((if a = b ∧ c = d then ‖v a‖ ^ 2 * ‖v c‖ ^ 2 else 0) +
         (if a = c ∧ b = d then ‖v a‖ ^ 2 * ‖v b‖ ^ 2 else 0) +
         (if a = d ∧ b = c then ‖v a‖ ^ 2 * ‖v b‖ ^ 2 else 0))) := by
    refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
      Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun d _ => hterm a b c d
  refine hsum_le.trans (le_of_eq ?_)
  simp_rw [Finset.sum_add_distrib]
  have hs1 : (∑ a : ι, ∑ b : ι, ∑ c : ι, ∑ d : ι,
      if a = b ∧ c = d then ‖v a‖ ^ 2 * ‖v c‖ ^ 2 else 0) = (∑ a : ι, ‖v a‖ ^ 2) ^ 2 := by
    have : ∀ a b c : ι, (∑ d : ι, if a = b ∧ c = d then ‖v a‖ ^ 2 * ‖v c‖ ^ 2 else 0) =
        if a = b then ‖v a‖ ^ 2 * ‖v c‖ ^ 2 else 0 := by
      intro a b c
      by_cases hab : a = b
      · simp [hab]
      · simp [hab]
    simp_rw [this]
    have h2 : ∀ a b : ι, (∑ c : ι, if a = b then ‖v a‖ ^ 2 * ‖v c‖ ^ 2 else 0) =
        if a = b then ‖v a‖ ^ 2 * (∑ c : ι, ‖v c‖ ^ 2) else 0 := by
      intro a b
      by_cases hab : a = b
      · simp [hab, ← Finset.mul_sum]
      · simp [hab]
    simp_rw [h2]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ← Finset.sum_mul, sq]
  have hs2 : (∑ a : ι, ∑ b : ι, ∑ c : ι, ∑ d : ι,
      if a = c ∧ b = d then ‖v a‖ ^ 2 * ‖v b‖ ^ 2 else 0) = (∑ a : ι, ‖v a‖ ^ 2) ^ 2 := by
    have : ∀ a b c : ι, (∑ d : ι, if a = c ∧ b = d then ‖v a‖ ^ 2 * ‖v b‖ ^ 2 else 0) =
        if a = c then ‖v a‖ ^ 2 * ‖v b‖ ^ 2 else 0 := by
      intro a b c; by_cases hac : a = c <;> simp [hac]
    simp_rw [this]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum, ← Finset.sum_mul, sq]
  have hs3 : (∑ a : ι, ∑ b : ι, ∑ c : ι, ∑ d : ι,
      if a = d ∧ b = c then ‖v a‖ ^ 2 * ‖v b‖ ^ 2 else 0) = (∑ a : ι, ‖v a‖ ^ 2) ^ 2 := by
    have : ∀ a b c : ι, (∑ d : ι, if a = d ∧ b = c then ‖v a‖ ^ 2 * ‖v b‖ ^ 2 else 0) =
        if b = c then ‖v a‖ ^ 2 * ‖v b‖ ^ 2 else 0 := by
      intro a b c; by_cases hbc : b = c <;> simp [hbc]
    simp_rw [this]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum, ← Finset.sum_mul, sq]
  rw [hs1, hs2, hs3]; ring

private lemma khintchine_Lq_lower {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : ι → ℂ) {q : ℝ} (hq2 : 2 < q) :
    (∑ a : ι, ‖v a‖ ^ 2) ^ (q / 2 : ℝ) ≤
      radAvg (fun ε : ι → Bool => ‖∑ a : ι, (radSign (ε a) : ℂ) * v a‖ ^ q) := by
  let X : (ι → Bool) → ℝ := fun ε => ‖∑ a : ι, (radSign (ε a) : ℂ) * v a‖
  have hX0 : ∀ ε, 0 ≤ X ε := fun ε => norm_nonneg _
  have hq0 : 0 < q := by linarith
  have hN_pos : (0 : ℝ) < (Fintype.card (ι → Bool) : ℝ) := by
    have : 0 < Fintype.card (ι → Bool) := Fintype.card_pos; exact_mod_cast this
  have hpq : Real.HolderConjugate (q / 2) (q / (q - 2)) := by
    rw [Real.holderConjugate_iff]
    refine ⟨by rw [one_lt_div (by norm_num)]; linarith, ?_⟩
    field_simp [hq0.ne', show q - 2 ≠ 0 by linarith]; ring
  have hhold := Real.inner_le_Lp_mul_Lq_of_nonneg (s := (Finset.univ : Finset (ι → Bool))) hpq
    (f := fun ε => X ε ^ 2) (g := fun _ => (1 : ℝ))
    (fun ε _ => sq_nonneg _) (fun _ _ => zero_le_one)
  have h1 : ∑ ε : ι → Bool, (X ε ^ 2) ^ (q / 2 : ℝ) = ∑ ε : ι → Bool, X ε ^ q := by
    refine Finset.sum_congr rfl fun ε _ => ?_
    rw [← Real.rpow_natCast (X ε) 2, ← Real.rpow_mul (hX0 ε)]
    congr 1; push_cast; ring
  have h2 : (∑ _ε : ι → Bool, (1 : ℝ) ^ (q / (q - 2))) ^ (1 / (q / (q - 2))) =
      (Fintype.card (ι → Bool) : ℝ) ^ ((q - 2) / q) := by
    simp only [Real.one_rpow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, one_div_div]
  simp only [mul_one] at hhold
  rw [h1, h2, one_div_div] at hhold
  have havg : radAvg (fun ε => X ε ^ 2) ≤ (radAvg (fun ε => X ε ^ q)) ^ (2 / q) := by
    unfold radAvg; dsimp only
    have hsplit : (Fintype.card (ι → Bool) : ℝ)⁻¹ =
        ((Fintype.card (ι → Bool) : ℝ)⁻¹) ^ (2 / q) *
          ((Fintype.card (ι → Bool) : ℝ)⁻¹) ^ ((q - 2) / q) := by
      rw [← Real.rpow_add (inv_pos.mpr hN_pos),
        show 2 / q + (q - 2) / q = 1 by field_simp [hq0.ne']; ring, Real.rpow_one]
    have hinv_cancel : ((Fintype.card (ι → Bool) : ℝ)⁻¹) ^ ((q - 2) / q) *
        (Fintype.card (ι → Bool) : ℝ) ^ ((q - 2) / q) = 1 := by
      rw [← Real.mul_rpow (inv_nonneg.mpr hN_pos.le) hN_pos.le, inv_mul_cancel₀ hN_pos.ne', Real.one_rpow]
    calc (Fintype.card (ι → Bool) : ℝ)⁻¹ * ∑ ε, X ε ^ 2
        ≤ (Fintype.card (ι → Bool) : ℝ)⁻¹ *
            ((∑ ε, X ε ^ q) ^ (2 / q) * (Fintype.card (ι → Bool) : ℝ) ^ ((q - 2) / q)) :=
          mul_le_mul_of_nonneg_left hhold (inv_nonneg.mpr hN_pos.le)
      _ = ((Fintype.card (ι → Bool) : ℝ)⁻¹) ^ (2 / q) * (∑ ε, X ε ^ q) ^ (2 / q) *
            (((Fintype.card (ι → Bool) : ℝ)⁻¹) ^ ((q - 2) / q) *
              (Fintype.card (ι → Bool) : ℝ) ^ ((q - 2) / q)) := by
          conv_lhs => rw [hsplit]
          ring
      _ = ((Fintype.card (ι → Bool) : ℝ)⁻¹ * ∑ ε, X ε ^ q) ^ (2 / q) := by
          rw [hinv_cancel, mul_one, ← Real.mul_rpow (inv_nonneg.mpr hN_pos.le)
            (Finset.sum_nonneg fun ε _ => Real.rpow_nonneg (hX0 ε) q)]
  rw [radAvg_sq_norm v] at havg
  have hpow := Real.rpow_le_rpow (Finset.sum_nonneg fun a _ => sq_nonneg ‖v a‖) havg (by positivity : (0 : ℝ) ≤ q / 2)
  refine hpow.trans (le_of_eq ?_)
  rw [← Real.rpow_mul (radAvg_nonneg fun ε => Real.rpow_nonneg (hX0 ε) q),
    show (2 / q) * (q / 2) = 1 by field_simp [hq0.ne'], Real.rpow_one]

private lemma khintchine_Lq_upper {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : ι → ℂ) {q : ℝ} (hq0 : 0 < q) (hq4 : q < 4) :
    radAvg (fun ε : ι → Bool => ‖∑ a : ι, (radSign (ε a) : ℂ) * v a‖ ^ q) ≤
      (3 : ℝ) ^ (q / 4) * (∑ a : ι, ‖v a‖ ^ 2) ^ (q / 2) := by
  let X : (ι → Bool) → ℝ := fun ε => ‖∑ a : ι, (radSign (ε a) : ℂ) * v a‖
  have hX0 : ∀ ε, 0 ≤ X ε := fun ε => norm_nonneg _
  have hN_pos : (0 : ℝ) < (Fintype.card (ι → Bool) : ℝ) := by
    have : 0 < Fintype.card (ι → Bool) := Fintype.card_pos; exact_mod_cast this
  have hpq : Real.HolderConjugate (4 / q) (4 / (4 - q)) := by
    rw [Real.holderConjugate_iff]
    refine ⟨by rw [one_lt_div hq0]; linarith, ?_⟩
    field_simp [show (4 : ℝ) ≠ 0 by norm_num, show 4 - q ≠ 0 by linarith]; ring
  have hhold := Real.inner_le_Lp_mul_Lq_of_nonneg (s := (Finset.univ : Finset (ι → Bool))) hpq
    (f := fun ε => X ε ^ q) (g := fun _ => (1 : ℝ))
    (fun ε _ => Real.rpow_nonneg (hX0 ε) q) (fun _ _ => zero_le_one)
  have h1 : ∑ ε : ι → Bool, (X ε ^ q) ^ (4 / q) = ∑ ε : ι → Bool, X ε ^ 4 := by
    refine Finset.sum_congr rfl fun ε _ => ?_
    rw [← Real.rpow_mul (hX0 ε), show q * (4 / q) = ((4 : ℕ) : ℝ) by field_simp [hq0.ne']; norm_num, Real.rpow_natCast]
  have h2 : (∑ _ε : ι → Bool, (1 : ℝ) ^ (4 / (4 - q))) ^ (1 / (4 / (4 - q))) =
      (Fintype.card (ι → Bool) : ℝ) ^ ((4 - q) / 4) := by
    simp only [Real.one_rpow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, one_div_div]
  simp only [mul_one] at hhold
  rw [h1, h2, one_div_div] at hhold
  have havg : radAvg (fun ε => X ε ^ q) ≤ (radAvg (fun ε => X ε ^ 4)) ^ (q / 4) := by
    unfold radAvg; dsimp only
    have hsplit : (Fintype.card (ι → Bool) : ℝ)⁻¹ =
        ((Fintype.card (ι → Bool) : ℝ)⁻¹) ^ (q / 4) *
          ((Fintype.card (ι → Bool) : ℝ)⁻¹) ^ ((4 - q) / 4) := by
      rw [← Real.rpow_add (inv_pos.mpr hN_pos), show q / 4 + (4 - q) / 4 = 1 by ring, Real.rpow_one]
    have hinv_cancel : ((Fintype.card (ι → Bool) : ℝ)⁻¹) ^ ((4 - q) / 4) *
        (Fintype.card (ι → Bool) : ℝ) ^ ((4 - q) / 4) = 1 := by
      rw [← Real.mul_rpow (inv_nonneg.mpr hN_pos.le) hN_pos.le, inv_mul_cancel₀ hN_pos.ne', Real.one_rpow]
    calc (Fintype.card (ι → Bool) : ℝ)⁻¹ * ∑ ε, X ε ^ q
        ≤ (Fintype.card (ι → Bool) : ℝ)⁻¹ *
            ((∑ ε, X ε ^ 4) ^ (q / 4) * (Fintype.card (ι → Bool) : ℝ) ^ ((4 - q) / 4)) :=
          mul_le_mul_of_nonneg_left hhold (inv_nonneg.mpr hN_pos.le)
      _ = ((Fintype.card (ι → Bool) : ℝ)⁻¹) ^ (q / 4) * (∑ ε, X ε ^ 4) ^ (q / 4) *
            (((Fintype.card (ι → Bool) : ℝ)⁻¹) ^ ((4 - q) / 4) *
              (Fintype.card (ι → Bool) : ℝ) ^ ((4 - q) / 4)) := by
          conv_lhs => rw [hsplit]
          ring
      _ = ((Fintype.card (ι → Bool) : ℝ)⁻¹ * ∑ ε, X ε ^ 4) ^ (q / 4) := by
          rw [hinv_cancel, mul_one, ← Real.mul_rpow (inv_nonneg.mpr hN_pos.le)
            (Finset.sum_nonneg fun ε _ => pow_nonneg (hX0 ε) 4)]
  set S : ℝ := ∑ a : ι, ‖v a‖ ^ 2
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h4 := radAvg_four_norm_le v
  calc radAvg (fun ε => X ε ^ q)
      ≤ (radAvg (fun ε => X ε ^ 4)) ^ (q / 4) := havg
    _ ≤ (3 * S ^ 2) ^ (q / 4) := Real.rpow_le_rpow (radAvg_nonneg fun ε => pow_nonneg (hX0 ε) 4) h4 (by positivity)
    _ = (3 : ℝ) ^ (q / 4) * (S ^ 2) ^ (q / 4) := Real.mul_rpow (by norm_num) (sq_nonneg S)
    _ = (3 : ℝ) ^ (q / 4) * S ^ (q / 2) := by
        rw [← Real.rpow_natCast S 2, ← Real.rpow_mul hS0]; congr 2; push_cast; ring

private lemma finset_minkowski_rpow {ι κ : Type*} (s : Finset ι) (t : Finset κ)
    (f : ι → κ → ℝ) (hf : ∀ i ∈ s, ∀ j ∈ t, 0 ≤ f i j) {p : ℝ} (hp : 1 ≤ p) :
    (∑ j ∈ t, (∑ i ∈ s, f i j) ^ p) ^ (1 / p) ≤
      ∑ i ∈ s, (∑ j ∈ t, f i j ^ p) ^ (1 / p) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have h0 : (0 : ℝ) ^ p = 0 := Real.zero_rpow (by linarith)
    simp only [h0, Finset.sum_const_zero]
    rw [Real.zero_rpow (by positivity)]
  | @insert a s ha ih =>
    have hfa : ∀ j ∈ t, 0 ≤ f a j := fun j hj => hf a (Finset.mem_insert_self a s) j hj
    have hfs : ∀ i ∈ s, ∀ j ∈ t, 0 ≤ f i j :=
      fun i hi j hj => hf i (Finset.mem_insert_of_mem hi) j hj
    have hsum_eq : ∀ j ∈ t, (∑ i ∈ insert a s, f i j) ^ p =
        |f a j + ∑ i ∈ s, f i j| ^ p := by
      intro j hj
      rw [Finset.sum_insert ha, abs_of_nonneg (add_nonneg (hfa j hj)
        (Finset.sum_nonneg fun i hi => hfs i hi j hj))]
    rw [Finset.sum_congr rfl hsum_eq, Finset.sum_insert ha]
    have hadd := Real.Lp_add_le t (fun j => f a j) (fun j => ∑ i ∈ s, f i j) hp
    refine hadd.trans ?_
    have h1 : (∑ j ∈ t, |f a j| ^ p) ^ (1 / p) = (∑ j ∈ t, f a j ^ p) ^ (1 / p) := by
      congr 1; exact Finset.sum_congr rfl fun j hj => by rw [abs_of_nonneg (hfa j hj)]
    have h2 : (∑ j ∈ t, |∑ i ∈ s, f i j| ^ p) ^ (1 / p) =
        (∑ j ∈ t, (∑ i ∈ s, f i j) ^ p) ^ (1 / p) := by
      congr 1
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [abs_of_nonneg (Finset.sum_nonneg fun i hi => hfs i hi j hj)]
    rw [h1, h2]
    exact add_le_add le_rfl (ih hfs)


private lemma khintchine_Lq_double_upper {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (s : Finset κ) (f : ι → κ → ℂ) {q : ℝ} (hq2 : 2 < q) (hq4 : q < 4) :
    radAvg (fun ε : ι → Bool =>
        (∑ b ∈ s, ‖∑ a : ι, (radSign (ε a) : ℂ) * f a b‖ ^ 2) ^ (q / 2)) ≤
      (3 : ℝ) ^ (q / 4) * (∑ b ∈ s, ∑ a : ι, ‖f a b‖ ^ 2) ^ (q / 2) := by
  let Y : κ → (ι → Bool) → ℝ := fun b ε => ‖∑ a : ι, (radSign (ε a) : ℂ) * f a b‖ ^ 2
  have hY0 : ∀ b ε, 0 ≤ Y b ε := fun _ _ => sq_nonneg _
  have hq0 : 0 < q := by linarith
  have hN_pos : (0 : ℝ) < (Fintype.card (ι → Bool) : ℝ) := by
    have : 0 < Fintype.card (ι → Bool) := Fintype.card_pos; exact_mod_cast this
  have hmink := finset_minkowski_rpow s (Finset.univ : Finset (ι → Bool)) Y
    (fun b _ ε _ => hY0 b ε) (p := q / 2) (by linarith)
  rw [one_div_div] at hmink
  have havg_le :
      (radAvg (fun ε => (∑ b ∈ s, Y b ε) ^ (q / 2))) ^ (2 / q) ≤
        ∑ b ∈ s, (radAvg (fun ε => Y b ε ^ (q / 2))) ^ (2 / q) := by
    unfold radAvg; dsimp only
    rw [Real.mul_rpow (inv_nonneg.mpr hN_pos.le)
      (Finset.sum_nonneg fun ε _ => Real.rpow_nonneg (Finset.sum_nonneg fun b _ => hY0 b ε) _)]
    calc ((Fintype.card (ι → Bool) : ℝ)⁻¹) ^ (2 / q) *
            (∑ ε, (∑ b ∈ s, Y b ε) ^ (q / 2)) ^ (2 / q)
        ≤ ((Fintype.card (ι → Bool) : ℝ)⁻¹) ^ (2 / q) *
            ∑ b ∈ s, (∑ ε, Y b ε ^ (q / 2)) ^ (2 / q) :=
          mul_le_mul_of_nonneg_left hmink (Real.rpow_nonneg (inv_nonneg.mpr hN_pos.le) _)
      _ = ∑ b ∈ s, ((Fintype.card (ι → Bool) : ℝ)⁻¹ * ∑ ε, Y b ε ^ (q / 2)) ^ (2 / q) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Real.mul_rpow (inv_nonneg.mpr hN_pos.le)
            (Finset.sum_nonneg fun ε _ => Real.rpow_nonneg (hY0 b ε) _)]
  have hterm : ∀ b ∈ s,
      (radAvg (fun ε => Y b ε ^ (q / 2))) ^ (2 / q) ≤
        ((3 : ℝ) ^ (1 / 2 : ℝ)) * (∑ a : ι, ‖f a b‖ ^ 2) := by
    intro b _
    have hYq : ∀ ε, Y b ε ^ (q / 2) = ‖∑ a : ι, (radSign (ε a) : ℂ) * f a b‖ ^ q := by
      intro ε; dsimp only [Y]
      rw [← Real.rpow_natCast (‖_‖) 2, ← Real.rpow_mul (norm_nonneg _)]
      congr 1; push_cast; ring
    simp_rw [hYq]
    have hub := khintchine_Lq_upper (fun a => f a b) hq0 hq4
    have hrp := Real.rpow_le_rpow (radAvg_nonneg fun ε => Real.rpow_nonneg (norm_nonneg _) q) hub (by positivity : (0 : ℝ) ≤ 2 / q)
    refine hrp.trans (le_of_eq ?_)
    have hS0 : 0 ≤ ∑ a : ι, ‖f a b‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hS0 _),
      ← Real.rpow_mul (by norm_num), ← Real.rpow_mul hS0,
      show (q / 4) * (2 / q) = (1 / 2 : ℝ) by field_simp [hq0.ne']; ring,
      show (q / 2) * (2 / q) = 1 by field_simp [hq0.ne'], Real.rpow_one]
  have hstep : (radAvg (fun ε => (∑ b ∈ s, Y b ε) ^ (q / 2))) ^ (2 / q) ≤
      (3 : ℝ) ^ (1 / 2 : ℝ) * ∑ b ∈ s, ∑ a : ι, ‖f a b‖ ^ 2 := by
    refine havg_le.trans ((Finset.sum_le_sum hterm).trans ?_)
    rw [← Finset.mul_sum]
  have hpow := Real.rpow_le_rpow
    (Real.rpow_nonneg (radAvg_nonneg fun ε => Real.rpow_nonneg (Finset.sum_nonneg fun b _ => hY0 b ε) _) _)
    hstep (by positivity : (0 : ℝ) ≤ q / 2)
  rw [← Real.rpow_mul (radAvg_nonneg fun ε => Real.rpow_nonneg (Finset.sum_nonneg fun b _ => hY0 b ε) _),
    show (2 / q) * (q / 2) = 1 by field_simp [hq0.ne'], Real.rpow_one] at hpow
  refine hpow.trans (le_of_eq ?_)
  have hS0 : 0 ≤ ∑ b ∈ s, ∑ a : ι, ‖f a b‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [Real.mul_rpow (by positivity) hS0, ← Real.rpow_mul (by norm_num),
    show (1 / 2 : ℝ) * (q / 2) = q / 4 by ring]


private lemma vec_coneRS_d (d : ℕ) (hd : 3 ≤ d)
    (hRS : ConeReverseSquareFunction d)
    (c C_rad : ℝ) (hc : 0 < c) (hcc : c < C_rad) :
    ∃ C_vRS : ℝ, 1 ≤ C_vRS ∧
      ∀ (D : ℝ), 2 ≤ D →
        ∀ (Θ : Finset (Space d)),
          IsMaximalSeparated (1 / D) Θ →
          ∀ {ι : Type*} [Fintype ι] [DecidableEq ι]
            (f : ι → Space d → SchwartzMap (Space d × ℝ) ℂ),
            (∀ α : ι, ∀ θ ∈ Θ, ∀ ξ : Space d, ∀ τ : ℝ,
              (∫ z : Space d × ℝ, f α θ z * ePhase (-(inner ℝ z.1 ξ + z.2 * τ))) ≠ 0 →
                c ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ C_rad ∧
                ‖(‖ξ‖⁻¹ • ξ) - θ‖ ≤ C_rad / D ∧
                |τ - ‖ξ‖| ≤ C_rad / D ^ 2) →
            eLpNorm (fun z : Space d × ℝ => Real.sqrt (∑ α : ι, ‖∑ θ ∈ Θ, f α θ z‖ ^ 2))
              (ENNReal.ofReal (qCrit d)) volume ≤
            ENNReal.ofReal (C_vRS * lLog D ^ (5 / qCrit d)) *
              eLpNorm
                (fun z : Space d × ℝ => Real.sqrt (∑ α : ι, ∑ θ ∈ Θ, ‖f α θ z‖ ^ 2))
                (ENNReal.ofReal (qCrit d)) volume := by
  have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  set q : ℝ := qCrit d
  have hq2 : 2 < q := by unfold q qCrit; rw [lt_div_iff₀ (by linarith)]; linarith
  have hq3 : q ≤ 3 := by unfold q qCrit; rw [div_le_iff₀ (by linarith)]; linarith
  have hq4 : q < 4 := by linarith
  have hq0 : 0 < q := by linarith
  obtain ⟨C₀, hC₀_pos, hRS₀⟩ := hRS (by omega) c C_rad hc hcc
  let C_vRS : ℝ := max 1 ((3 : ℝ) ^ (1 / 4 : ℝ) * C₀)
  refine ⟨C_vRS, le_max_left _ _, ?_⟩
  intro D hD Θ hΘ ι _ _ f hsupp
  have hq_ne0 : ENNReal.ofReal q ≠ 0 := by rw [ne_eq, ENNReal.ofReal_eq_zero]; linarith
  have hq_netop : ENNReal.ofReal q ≠ ⊤ := ENNReal.ofReal_ne_top
  have hN_pos : (0 : ℝ) < (Fintype.card (ι → Bool) : ℝ) := by
    have : 0 < Fintype.card (ι → Bool) := Fintype.card_pos; exact_mod_cast this
  let F_ε : (ι → Bool) → Space d → SchwartzMap (Space d × ℝ) ℂ :=
    fun ε θ => ∑ α : ι, ((radSign (ε α) : ℝ) : ℂ) • f α θ
  have hF_eval : ∀ ε θ z, F_ε ε θ z = ∑ α : ι, ((radSign (ε α) : ℝ) : ℂ) * f α θ z := by
    intro ε θ z; simp [F_ε]
  have hF_supp : ∀ ε, ∀ θ ∈ Θ, ∀ ξ : Space d, ∀ τ : ℝ,
      (∫ z : Space d × ℝ, F_ε ε θ z * ePhase (-(inner ℝ z.1 ξ + z.2 * τ))) ≠ 0 →
        c ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ C_rad ∧ ‖(‖ξ‖⁻¹ • ξ) - θ‖ ≤ C_rad / D ∧ |τ - ‖ξ‖| ≤ C_rad / D ^ 2 := by
    intro ε θ hθ ξ τ hne
    have hlin : ∫ z : Space d × ℝ, F_ε ε θ z * ePhase (-(inner ℝ z.1 ξ + z.2 * τ)) =
        ∑ α : ι, ((radSign (ε α) : ℝ) : ℂ) *
          ∫ z : Space d × ℝ, f α θ z * ePhase (-(inner ℝ z.1 ξ + z.2 * τ)) := by
      have hrew : (fun z : Space d × ℝ => F_ε ε θ z * ePhase (-(inner ℝ z.1 ξ + z.2 * τ))) =
          fun z => ∑ α : ι, (((radSign (ε α) : ℝ) : ℂ) *
            (f α θ z * ePhase (-(inner ℝ z.1 ξ + z.2 * τ)))) := by
        funext z; rw [hF_eval, Finset.sum_mul]
        exact Finset.sum_congr rfl fun α _ => by ring
      rw [hrew, integral_finsetSum]
      · refine Finset.sum_congr rfl fun α _ => integral_const_mul _ _
      · intro α _
        refine Integrable.const_mul ?_ _
        refine (schwartz_paramD_integrable (f α θ)).norm.mono' ?_ (Eventually.of_forall fun z => ?_)
        · exact ((f α θ).continuous.mul (by
            unfold ePhase
            exact Complex.continuous_exp.comp
              (continuous_const.mul (Complex.continuous_ofReal.comp
                (((continuous_fst.inner continuous_const).add
                  (continuous_snd.mul continuous_const)).neg))))).aestronglyMeasurable
        · rw [norm_mul]
          have he : ‖ePhase (-(inner ℝ z.1 ξ + z.2 * τ))‖ = 1 := by
            unfold ePhase
            rw [show (2 : ℂ) * ↑Real.pi * Complex.I * ↑(-(inner ℝ z.1 ξ + z.2 * τ)) =
              ↑(2 * Real.pi * -(inner ℝ z.1 ξ + z.2 * τ)) * Complex.I by push_cast; ring]
            exact Complex.norm_exp_ofReal_mul_I _
          rw [he, mul_one]
    rw [hlin] at hne
    have hex : ∃ α : ι, ((radSign (ε α) : ℝ) : ℂ) *
        ∫ z : Space d × ℝ, f α θ z * ePhase (-(inner ℝ z.1 ξ + z.2 * τ)) ≠ 0 := by
      by_contra hall; push Not at hall
      exact hne (Finset.sum_eq_zero fun α _ => hall α)
    rcases hex with ⟨α, hα⟩
    exact hsupp α θ hθ ξ τ (right_ne_zero_of_mul hα)
  let K : ℝ := C₀ * lLog D ^ (5 / q)
  have hK_nn : 0 ≤ K := by
    have : 1 ≤ lLog D := by unfold lLog; linarith [Real.log_nonneg (show (1 : ℝ) ≤ 2 + D by linarith)]
    positivity
  have hpow_ε : ∀ ε : ι → Bool,
      ∫⁻ z : Space d × ℝ, ENNReal.ofReal (‖∑ θ ∈ Θ, F_ε ε θ z‖ ^ q) ≤
        ENNReal.ofReal (K ^ q) *
          ∫⁻ z : Space d × ℝ, ENNReal.ofReal ((∑ θ ∈ Θ, ‖F_ε ε θ z‖ ^ 2) ^ (q / 2)) := by
    intro ε
    have hbound := hRS₀ D hD Θ hΘ (F_ε ε) (hF_supp ε)
    have hcontL : Continuous (fun z : Space d × ℝ => ∑ θ ∈ Θ, F_ε ε θ z) :=
      continuous_finsetSum Θ fun θ _ => (F_ε ε θ).continuous
    have hcontR : Continuous (fun z : Space d × ℝ => Real.sqrt (∑ θ ∈ Θ, ‖F_ε ε θ z‖ ^ 2)) :=
      Real.continuous_sqrt.comp (continuous_finsetSum Θ fun θ _ => ((F_ε ε θ).continuous.norm).pow 2)
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq_ne0 hq_netop hcontL.aestronglyMeasurable,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hq_ne0 hq_netop hcontR.aestronglyMeasurable,
      ENNReal.toReal_ofReal hq0.le] at hbound
    have hpow := ENNReal.rpow_le_rpow hbound hq0.le
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne', ENNReal.rpow_one,
      ENNReal.mul_rpow_of_nonneg _ _ hq0.le,
      ← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne', ENNReal.rpow_one,
      ENNReal.ofReal_rpow_of_nonneg hK_nn hq0.le] at hpow
    have hlhs_eq : (∫⁻ z : Space d × ℝ, ‖∑ θ ∈ Θ, F_ε ε θ z‖ₑ ^ q) =
        ∫⁻ z : Space d × ℝ, ENNReal.ofReal (‖∑ θ ∈ Θ, F_ε ε θ z‖ ^ q) := by
      refine lintegral_congr fun z => ?_
      rw [← ofReal_norm_eq_eNorm', ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq0.le]
    have hrhs_eq : (∫⁻ z : Space d × ℝ, ‖Real.sqrt (∑ θ ∈ Θ, ‖F_ε ε θ z‖ ^ 2)‖ₑ ^ q) =
        ∫⁻ z : Space d × ℝ, ENNReal.ofReal ((∑ θ ∈ Θ, ‖F_ε ε θ z‖ ^ 2) ^ (q / 2)) := by
      refine lintegral_congr fun z => ?_
      have hS0 : 0 ≤ ∑ θ ∈ Θ, ‖F_ε ε θ z‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      rw [← ofReal_norm_eq_eNorm', Real.norm_of_nonneg (Real.sqrt_nonneg _),
        ENNReal.ofReal_rpow_of_nonneg (Real.sqrt_nonneg _) hq0.le,
        Real.sqrt_eq_rpow, ← Real.rpow_mul hS0]
      congr 2; ring
    rwa [hlhs_eq, hrhs_eq] at hpow
  have hsum_ineq :
      ∫⁻ z : Space d × ℝ, ENNReal.ofReal (radAvg fun ε => ‖∑ θ ∈ Θ, F_ε ε θ z‖ ^ q) ≤
        ENNReal.ofReal (K ^ q) *
          ∫⁻ z : Space d × ℝ, ENNReal.ofReal
            (radAvg fun ε => (∑ θ ∈ Θ, ‖F_ε ε θ z‖ ^ 2) ^ (q / 2)) := by
    have hL_meas : ∀ ε, Measurable (fun z : Space d × ℝ => ENNReal.ofReal (‖∑ θ ∈ Θ, F_ε ε θ z‖ ^ q)) :=
      fun ε => ENNReal.continuous_ofReal.measurable.comp
        (((continuous_finsetSum Θ fun θ _ => (F_ε ε θ).continuous).norm.rpow_const (fun _ => Or.inr hq0.le)).measurable)
    have hR_meas : ∀ ε, Measurable (fun z : Space d × ℝ =>
        ENNReal.ofReal ((∑ θ ∈ Θ, ‖F_ε ε θ z‖ ^ 2) ^ (q / 2))) :=
      fun ε => ENNReal.continuous_ofReal.measurable.comp
        (((continuous_finsetSum Θ fun θ _ => ((F_ε ε θ).continuous.norm).pow 2).rpow_const
          (fun _ => Or.inr (by positivity))).measurable)
    have hL_eq : (∫⁻ z : Space d × ℝ, ENNReal.ofReal (radAvg fun ε => ‖∑ θ ∈ Θ, F_ε ε θ z‖ ^ q)) =
        ENNReal.ofReal ((Fintype.card (ι → Bool) : ℝ)⁻¹) *
          ∑ ε : ι → Bool, ∫⁻ z : Space d × ℝ, ENNReal.ofReal (‖∑ θ ∈ Θ, F_ε ε θ z‖ ^ q) := by
      rw [← lintegral_finsetSum _ (fun ε _ => hL_meas ε), ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr fun z => ?_
      unfold radAvg
      rw [ENNReal.ofReal_mul (inv_nonneg.mpr hN_pos.le),
        ENNReal.ofReal_sum_of_nonneg (fun ε _ => Real.rpow_nonneg (norm_nonneg _) q)]
    have hR_eq : (∫⁻ z : Space d × ℝ, ENNReal.ofReal
          (radAvg fun ε => (∑ θ ∈ Θ, ‖F_ε ε θ z‖ ^ 2) ^ (q / 2))) =
        ENNReal.ofReal ((Fintype.card (ι → Bool) : ℝ)⁻¹) *
          ∑ ε : ι → Bool, ∫⁻ z : Space d × ℝ,
            ENNReal.ofReal ((∑ θ ∈ Θ, ‖F_ε ε θ z‖ ^ 2) ^ (q / 2)) := by
      rw [← lintegral_finsetSum _ (fun ε _ => hR_meas ε), ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr fun z => ?_
      unfold radAvg
      rw [ENNReal.ofReal_mul (inv_nonneg.mpr hN_pos.le),
        ENNReal.ofReal_sum_of_nonneg (fun ε _ =>
          Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) _)]
    rw [hL_eq, hR_eq, mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ zero_le
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun ε _ => hpow_ε ε
  have hptL : ∀ z : Space d × ℝ,
      ENNReal.ofReal ((∑ α : ι, ‖∑ θ ∈ Θ, f α θ z‖ ^ 2) ^ (q / 2)) ≤
        ENNReal.ofReal (radAvg fun ε => ‖∑ θ ∈ Θ, F_ε ε θ z‖ ^ q) := by
    intro z; refine ENNReal.ofReal_le_ofReal ?_
    have hswap : ∀ ε, ∑ θ ∈ Θ, F_ε ε θ z = ∑ α : ι, ((radSign (ε α) : ℝ) : ℂ) * (∑ θ ∈ Θ, f α θ z) := by
      intro ε; simp_rw [hF_eval, Finset.mul_sum]; exact Finset.sum_comm
    simp_rw [hswap]
    exact khintchine_Lq_lower (fun α => ∑ θ ∈ Θ, f α θ z) hq2
  have hptR : ∀ z : Space d × ℝ,
      ENNReal.ofReal (radAvg fun ε => (∑ θ ∈ Θ, ‖F_ε ε θ z‖ ^ 2) ^ (q / 2)) ≤
        ENNReal.ofReal ((3 : ℝ) ^ (q / 4)) *
          ENNReal.ofReal ((∑ α : ι, ∑ θ ∈ Θ, ‖f α θ z‖ ^ 2) ^ (q / 2)) := by
    intro z
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    simp_rw [hF_eval]
    have hcomm : (∑ θ ∈ Θ, ∑ α : ι, ‖f α θ z‖ ^ 2) = ∑ α : ι, ∑ θ ∈ Θ, ‖f α θ z‖ ^ 2 := Finset.sum_comm
    rw [← hcomm]
    exact khintchine_Lq_double_upper Θ (fun α θ => f α θ z) hq2 hq4
  have hcomb :
      (∫⁻ z : Space d × ℝ, ENNReal.ofReal ((∑ α : ι, ‖∑ θ ∈ Θ, f α θ z‖ ^ 2) ^ (q / 2))) ≤
        ENNReal.ofReal (K ^ q * (3 : ℝ) ^ (q / 4)) *
          ∫⁻ z : Space d × ℝ, ENNReal.ofReal ((∑ α : ι, ∑ θ ∈ Θ, ‖f α θ z‖ ^ 2) ^ (q / 2)) := by
    calc (∫⁻ z, ENNReal.ofReal ((∑ α, ‖∑ θ ∈ Θ, f α θ z‖ ^ 2) ^ (q / 2)))
        ≤ ∫⁻ z, ENNReal.ofReal (radAvg fun ε => ‖∑ θ ∈ Θ, F_ε ε θ z‖ ^ q) := lintegral_mono hptL
      _ ≤ ENNReal.ofReal (K ^ q) *
            ∫⁻ z, ENNReal.ofReal (radAvg fun ε => (∑ θ ∈ Θ, ‖F_ε ε θ z‖ ^ 2) ^ (q / 2)) := hsum_ineq
      _ ≤ ENNReal.ofReal (K ^ q) *
            ∫⁻ z, ENNReal.ofReal ((3 : ℝ) ^ (q / 4)) *
              ENNReal.ofReal ((∑ α, ∑ θ ∈ Θ, ‖f α θ z‖ ^ 2) ^ (q / 2)) :=
          mul_le_mul_of_nonneg_left (lintegral_mono hptR) zero_le
      _ = ENNReal.ofReal (K ^ q * (3 : ℝ) ^ (q / 4)) *
            ∫⁻ z, ENNReal.ofReal ((∑ α, ∑ θ ∈ Θ, ‖f α θ z‖ ^ 2) ^ (q / 2)) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  have hcontL' : Continuous (fun z : Space d × ℝ => Real.sqrt (∑ α : ι, ‖∑ θ ∈ Θ, f α θ z‖ ^ 2)) :=
    Real.continuous_sqrt.comp (continuous_finsetSum _ fun α _ =>
      ((continuous_finsetSum Θ fun θ _ => (f α θ).continuous).norm).pow 2)
  have hcontR' : Continuous (fun z : Space d × ℝ => Real.sqrt (∑ α : ι, ∑ θ ∈ Θ, ‖f α θ z‖ ^ 2)) :=
    Real.continuous_sqrt.comp (continuous_finsetSum _ fun α _ =>
      continuous_finsetSum Θ fun θ _ => ((f α θ).continuous.norm).pow 2)
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq_ne0 hq_netop hcontL'.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hq_ne0 hq_netop hcontR'.aestronglyMeasurable,
    ENNReal.toReal_ofReal hq0.le]
  have hlhs_eq' : (∫⁻ z : Space d × ℝ, ‖Real.sqrt (∑ α : ι, ‖∑ θ ∈ Θ, f α θ z‖ ^ 2)‖ₑ ^ q) =
      ∫⁻ z : Space d × ℝ, ENNReal.ofReal ((∑ α : ι, ‖∑ θ ∈ Θ, f α θ z‖ ^ 2) ^ (q / 2)) := by
    refine lintegral_congr fun z => ?_
    have hS0 : 0 ≤ ∑ α : ι, ‖∑ θ ∈ Θ, f α θ z‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [← ofReal_norm_eq_eNorm', Real.norm_of_nonneg (Real.sqrt_nonneg _),
      ENNReal.ofReal_rpow_of_nonneg (Real.sqrt_nonneg _) hq0.le,
      Real.sqrt_eq_rpow, ← Real.rpow_mul hS0]
    congr 2; ring
  have hrhs_eq' : (∫⁻ z : Space d × ℝ, ‖Real.sqrt (∑ α : ι, ∑ θ ∈ Θ, ‖f α θ z‖ ^ 2)‖ₑ ^ q) =
      ∫⁻ z : Space d × ℝ, ENNReal.ofReal ((∑ α : ι, ∑ θ ∈ Θ, ‖f α θ z‖ ^ 2) ^ (q / 2)) := by
    refine lintegral_congr fun z => ?_
    have hS0 : 0 ≤ ∑ α : ι, ∑ θ ∈ Θ, ‖f α θ z‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [← ofReal_norm_eq_eNorm', Real.norm_of_nonneg (Real.sqrt_nonneg _),
      ENNReal.ofReal_rpow_of_nonneg (Real.sqrt_nonneg _) hq0.le,
      Real.sqrt_eq_rpow, ← Real.rpow_mul hS0]
    congr 2; ring
  rw [hlhs_eq', hrhs_eq']
  have hroot := ENNReal.rpow_le_rpow hcomb (one_div_nonneg.mpr hq0.le)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hq0.le),
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (one_div_nonneg.mpr hq0.le)] at hroot
  refine hroot.trans ?_
  refine mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) zero_le
  rw [Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul hK_nn, ← Real.rpow_mul (by norm_num),
    mul_one_div_cancel hq0.ne', Real.rpow_one,
    show (q / 4) * (1 / q) = (1 / 4 : ℝ) by field_simp [hq0.ne']]
  dsimp only [K, C_vRS]
  have h1 : (3 : ℝ) ^ (1 / 4 : ℝ) * C₀ ≤ max 1 ((3 : ℝ) ^ (1 / 4 : ℝ) * C₀) := le_max_right _ _
  have hl0 : 0 ≤ lLog D ^ (5 / q) := by
    have : 1 ≤ lLog D := by unfold lLog; linarith [Real.log_nonneg (show (1 : ℝ) ≤ 2 + D by linarith)]
    positivity
  calc C₀ * lLog D ^ (5 / q) * (3 : ℝ) ^ (1 / 4 : ℝ)
      = ((3 : ℝ) ^ (1 / 4 : ℝ) * C₀) * lLog D ^ (5 / q) := by ring
    _ ≤ max 1 ((3 : ℝ) ^ (1 / 4 : ℝ) * C₀) * lLog D ^ (5 / q) := mul_le_mul_of_nonneg_right h1 hl0


private lemma sampling_bandlimited_d (d : ℕ) (R q : ℝ) (hR : 0 < R) (hq1 : 1 < q) :
    ∃ C_samp : ℝ, 1 ≤ C_samp ∧
      ∀ (S : Finset (Param d)),
        IsParamSeparated 1 S →
        ∀ (F : SchwartzMap (Param d) ℂ),
          (∀ ξ : Space d, ∀ τ : ℝ, fourierD (fun z => F z) ξ τ ≠ 0 → ‖ξ‖ ≤ R ∧ |τ| ≤ R) →
          (∑ P ∈ S, ‖F P‖ ^ q) ≤ C_samp ^ q * ∫ W : Param d, ‖F W‖ ^ q := by
  have hq0 : 0 < q := by linarith
  have hq'_pos : 0 < q / (q - 1) := by positivity
  let bx : ContDiffBump (0 : Space d) := ⟨R, R + 1, hR, by linarith⟩
  let bt : ContDiffBump (0 : ℝ) := ⟨R, R + 1, hR, by linarith⟩
  let h_raw : Ed d → ℂ := fun ζ => ((bx ((ofEd d) ζ).1 * bt ((ofEd d) ζ).2 : ℝ) : ℂ)
  have hh_cd : ContDiff ℝ (∞ : WithTop ℕ∞) h_raw :=
    Complex.ofRealLI.contDiff.comp
      ((bx.contDiff.comp (contDiff_fst.comp (ofEd d).contDiff)).mul
        (bt.contDiff.comp (contDiff_snd.comp (ofEd d).contDiff)))
  have hh_cs : HasCompactSupport h_raw := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : Ed d) (2 * (R + 1))) ?_
    intro ζ hζ
    simp only [Function.mem_support, ne_eq, h_raw, Complex.ofReal_eq_zero, mul_eq_zero, not_or] at hζ
    have h1 : ‖((ofEd d) ζ).1‖ < R + 1 := by
      have hm : ((ofEd d) ζ).1 ∈ Function.support (bx : Space d → ℝ) := hζ.1
      rw [bx.support_eq, Metric.mem_ball, dist_zero_right] at hm; exact hm
    have h2 : |((ofEd d) ζ).2| < R + 1 := by
      have hm : ((ofEd d) ζ).2 ∈ Function.support (bt : ℝ → ℝ) := hζ.2
      rw [bt.support_eq, Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hm; exact hm
    rw [Metric.mem_closedBall, dist_zero_right]
    have hnsq : ‖ζ‖ ^ 2 = ‖((ofEd d) ζ).1‖ ^ 2 + |((ofEd d) ζ).2| ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, WithLp.prod_inner_apply, real_inner_self_eq_norm_sq]
      simp [ofEd, sq_abs]
    have h1sq : ‖((ofEd d) ζ).1‖ ^ 2 ≤ (R + 1) ^ 2 := by nlinarith [norm_nonneg ((ofEd d) ζ).1]
    have h2sq : |((ofEd d) ζ).2| ^ 2 ≤ (R + 1) ^ 2 := by nlinarith [abs_nonneg ((ofEd d) ζ).2]
    have hle : ‖ζ‖ ^ 2 ≤ (2 * (R + 1)) ^ 2 := by nlinarith
    nlinarith [norm_nonneg ζ]
  let h_sch : SchwartzMap (Ed d) ℂ := hh_cs.toSchwartzMap hh_cd
  let Φ_Ed : SchwartzMap (Ed d) ℂ := 𝓕⁻ h_sch
  obtain ⟨Φ, hΦ_def⟩ : ∃ Φ : SchwartzMap (Param d) ℂ, Φ = SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (toEd d) Φ_Ed := ⟨_, rfl⟩
  have hΦ_ft : ∀ ξ : Space d, ∀ τ : ℝ, fourierD (fun z => Φ z) ξ τ = h_raw ((toEd d) (ξ, τ)) := by
    intro ξ τ
    rw [fourierD_eq_fourier_Ed]
    have hfun : (fun z : Ed d => Φ ((ofEd d) z)) = (𝓕⁻ h_sch : SchwartzMap (Ed d) ℂ) := by
      funext z; rw [hΦ_def]; simp [Φ_Ed, toEd, ofEd]
    rw [hfun, ← SchwartzMap.fourier_coe, fourier_fourierInv_eq]; rfl
  have hΦ_one : ∀ ξ : Space d, ∀ τ : ℝ, ‖ξ‖ ≤ R → |τ| ≤ R → fourierD (fun z => Φ z) ξ τ = 1 := by
    intro ξ τ hξ hτ
    rw [hΦ_ft]; change ((bx ξ * bt τ : ℝ) : ℂ) = 1
    have h1 : bx ξ = 1 := bx.one_of_mem_closedBall (by rw [Metric.mem_closedBall, dist_zero_right]; exact hξ)
    have h2 : bt τ = 1 := bt.one_of_mem_closedBall (by rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]; exact hτ)
    rw [h1, h2]; norm_num
  -- Decay bound on `Φ` of order `M := d + 3`
  let M : ℕ := d + 3
  obtain ⟨C0, hC0⟩ := Φ.decay' 0 0
  obtain ⟨CM, hCM⟩ := Φ.decay' M 0
  let C_Φ : ℝ := max 1 (2 * (2 : ℝ) ^ M * max (max 0 C0) (max 0 CM))
  have hCΦ_ge1 : 1 ≤ C_Φ := le_max_left _ _
  have hΦ_decay : ∀ Q : Param d, ‖Φ Q‖ ≤ C_Φ * (1 + ‖Q‖) ^ (-(M : ℝ)) := by
    intro Q
    have h0 := hC0 Q; rw [pow_zero, one_mul, norm_iteratedFDeriv_zero] at h0
    change ‖Φ Q‖ ≤ C0 at h0
    have hM := hCM Q; rw [norm_iteratedFDeriv_zero] at hM
    change ‖Q‖ ^ M * ‖Φ Q‖ ≤ CM at hM
    have hM0 : 0 ≤ max (max 0 C0) (max 0 CM) := (le_max_left 0 C0).trans (le_max_left _ _)
    have hC0M : C0 ≤ max (max 0 C0) (max 0 CM) := (le_max_right 0 C0).trans (le_max_left _ _)
    have hCMM : CM ≤ max (max 0 C0) (max 0 CM) := (le_max_right 0 CM).trans (le_max_right _ _)
    have hpow : (1 + ‖Q‖) ^ M ≤ (2 : ℝ) ^ M * (1 + ‖Q‖ ^ M) := by
      have hnn : 0 ≤ ‖Q‖ := norm_nonneg Q
      by_cases hq1 : ‖Q‖ ≤ 1
      · have h1 : (1 + ‖Q‖) ^ M ≤ (2 : ℝ) ^ M := pow_le_pow_left₀ (by linarith) (by linarith) M
        have hnnM : 0 ≤ (2 : ℝ) ^ M * ‖Q‖ ^ M := by positivity
        linarith
      · push Not at hq1
        have h1 : (1 + ‖Q‖) ^ M ≤ (2 * ‖Q‖) ^ M := pow_le_pow_left₀ (by positivity) (by linarith) M
        rw [mul_pow] at h1
        have hnn2 : 0 ≤ (2 : ℝ) ^ M := by positivity
        linarith
    have h1 : (1 + ‖Q‖) ^ M * ‖Φ Q‖ ≤ C_Φ := by
      have hsum : (1 + ‖Q‖ ^ M) * ‖Φ Q‖ ≤ 2 * max (max 0 C0) (max 0 CM) := by
        have : (1 + ‖Q‖ ^ M) * ‖Φ Q‖ = ‖Φ Q‖ + ‖Q‖ ^ M * ‖Φ Q‖ := by ring
        linarith
      have hC_ge : 2 * (2 : ℝ) ^ M * max (max 0 C0) (max 0 CM) ≤ C_Φ := le_max_right _ _
      calc (1 + ‖Q‖) ^ M * ‖Φ Q‖
          ≤ ((2 : ℝ) ^ M * (1 + ‖Q‖ ^ M)) * ‖Φ Q‖ := mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
        _ = (2 : ℝ) ^ M * ((1 + ‖Q‖ ^ M) * ‖Φ Q‖) := by ring
        _ ≤ (2 : ℝ) ^ M * (2 * max (max 0 C0) (max 0 CM)) :=
            mul_le_mul_of_nonneg_left hsum (by positivity)
        _ = 2 * (2 : ℝ) ^ M * max (max 0 C0) (max 0 CM) := by ring
        _ ≤ C_Φ := hC_ge
    rw [Real.rpow_neg (by linarith [norm_nonneg Q]), Real.rpow_natCast, ← div_eq_mul_inv,
      le_div_iff₀ (by positivity)]
    linarith
  have hdec_int : Integrable (fun Q : Param d => (1 + ‖Q‖) ^ (-(M : ℝ))) volume := by
    have hprod_int : Integrable (fun Q : Param d =>
        (1 + ‖Q.1‖) ^ (-((d + 1 : ℕ) : ℝ)) * (1 + |Q.2|) ^ (-(2 : ℝ))) volume := by
      rw [Measure.volume_eq_prod]
      have hx : Integrable (fun y : Space d => (1 + ‖y‖) ^ (-((d + 1 : ℕ) : ℝ))) volume :=
        integrable_one_add_norm (by simp)
      have ht : Integrable (fun t : ℝ => (1 + |t|) ^ (-(2 : ℝ))) volume := by
        have h1 : Integrable (fun t : ℝ => (1 + ‖t‖) ^ (-(2 : ℝ))) volume :=
          integrable_one_add_norm (by simp : (Module.finrank ℝ ℝ : ℝ) < 2)
        simpa [Real.norm_eq_abs] using h1
      exact hx.mul_prod ht
    refine hprod_int.mono' ?_ (Eventually.of_forall fun Q => ?_)
    · exact ((continuous_const.add continuous_norm).rpow_const
        (fun x => Or.inl (ne_of_gt (by dsimp only [Pi.add_apply]; linarith [norm_nonneg x])))).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (Real.rpow_nonneg (by linarith [norm_nonneg Q]) _)]
      have h1 : 1 + ‖Q.1‖ ≤ 1 + ‖Q‖ := by linarith [norm_fst_le Q]
      have h2 : 1 + |Q.2| ≤ 1 + ‖Q‖ := by
        have := norm_snd_le Q; rw [Real.norm_eq_abs] at this; linarith
      have hr1 : (1 + ‖Q‖) ^ (-((d + 1 : ℕ) : ℝ)) ≤ (1 + ‖Q.1‖) ^ (-((d + 1 : ℕ) : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (by linarith [norm_nonneg Q.1]) h1 (by linarith [Nat.cast_nonneg (α := ℝ) (d + 1)])
      have hr2 : (1 + ‖Q‖) ^ (-(2 : ℝ)) ≤ (1 + |Q.2|) ^ (-(2 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (by linarith [abs_nonneg Q.2]) h2 (by norm_num)
      have hsplit : (1 + ‖Q‖) ^ (-(M : ℝ)) =
          (1 + ‖Q‖) ^ (-((d + 1 : ℕ) : ℝ)) * (1 + ‖Q‖) ^ (-(2 : ℝ)) := by
        rw [← Real.rpow_add (by linarith [norm_nonneg Q])]; congr 1; dsimp only [M]; push_cast; ring
      rw [hsplit]
      exact mul_le_mul hr1 hr2 (Real.rpow_nonneg (by linarith [norm_nonneg Q]) _)
        (Real.rpow_nonneg (by linarith [norm_nonneg Q.1]) _)
  have hv_pos : (0 : ℝ≥0∞) < (volume : Measure (Param d)) (Metric.ball (0 : Param d) (1 / 4)) :=
    Metric.measure_ball_pos volume 0 (by norm_num)
  have hv_lt_top : (volume : Measure (Param d)) (Metric.ball (0 : Param d) (1 / 4)) < ⊤ :=
    measure_ball_lt_top
  let v₀ : ℝ := ((volume : Measure (Param d)) (Metric.ball (0 : Param d) (1 / 4))).toReal
  have hv₀_pos : 0 < v₀ := ENNReal.toReal_pos hv_pos.ne' hv_lt_top.ne
  let I_dec : ℝ := ∫ Q : Param d, (1 + ‖Q‖) ^ (-(M : ℝ))
  have hI_dec_nn : 0 ≤ I_dec := integral_nonneg fun Q => Real.rpow_nonneg (by linarith [norm_nonneg Q]) _
  let C_pack : ℝ := (2 : ℝ) ^ M * C_Φ * I_dec / v₀
  have hCpack_nn : 0 ≤ C_pack := by positivity
  let I_Φ : ℝ := ∫ Q : Param d, ‖Φ Q‖
  have hI_Φ_nn : 0 ≤ I_Φ := integral_nonneg fun _ => norm_nonneg _
  let C_samp : ℝ := max 1 ((I_Φ ^ (q - 1) * C_pack) ^ (1 / q) + 1)
  refine ⟨C_samp, le_max_left _ _, ?_⟩
  intro S hsep F hFsupp
  -- Step 1: Reproducing identity `F P = ∫ W, F W * Φ (P - W)`
  have hrepro : ∀ P : Param d, F P = ∫ W : Param d, F W * Φ (P - W) := by
    intro P
    rw [fourierD_inv_eq F P]
    have hmul1 : ∀ ζ : Param d, fourierD (fun z => F z) ζ.1 ζ.2 =
        fourierD (fun z => F z) ζ.1 ζ.2 * fourierD (fun z => Φ z) ζ.1 ζ.2 := by
      intro ζ
      by_cases h0 : fourierD (fun z => F z) ζ.1 ζ.2 = 0
      · simp [h0]
      · obtain ⟨h1, h2⟩ := hFsupp ζ.1 ζ.2 h0
        rw [hΦ_one ζ.1 ζ.2 h1 h2, mul_one]
    have hrew : (∫ ζ : Param d, fourierD (fun z => F z) ζ.1 ζ.2 *
          ePhase (inner ℝ P.1 ζ.1 + P.2 * ζ.2)) =
        ∫ ζ : Param d, ∫ W : Param d,
          (F W * ePhase (-(inner ℝ W.1 ζ.1 + W.2 * ζ.2))) *
            (fourierD (fun z => Φ z) ζ.1 ζ.2 * ePhase (inner ℝ P.1 ζ.1 + P.2 * ζ.2)) := by
      refine integral_congr_ae (Eventually.of_forall fun ζ => ?_)
      dsimp only
      rw [hmul1 ζ, mul_assoc, fourierD, ← integral_mul_const]
    rw [hrew]
    have hint : Integrable (Function.uncurry fun (ζ W : Param d) =>
        (F W * ePhase (-(inner ℝ W.1 ζ.1 + W.2 * ζ.2))) *
          (fourierD (fun z => Φ z) ζ.1 ζ.2 * ePhase (inner ℝ P.1 ζ.1 + P.2 * ζ.2)))
        (volume.prod volume) := by
      have hprod : Integrable (fun p : Param d × Param d =>
          ‖fourierD (fun z => Φ z) p.1.1 p.1.2‖ * ‖F p.2‖) (volume.prod volume) :=
        (fourierD_integrable Φ).norm.mul_prod (schwartz_paramD_integrable F).norm
      refine hprod.mono' ?_ (Eventually.of_forall fun p => ?_)
      · have h1 : Continuous (fun p : Param d × Param d => F p.2) := F.continuous.comp continuous_snd
        have h2 : Continuous (fun p : Param d × Param d =>
            ePhase (-(inner ℝ p.2.1 p.1.1 + p.2.2 * p.1.2))) :=
          continuous_ePhase'.comp ((((continuous_fst.comp continuous_snd).inner
            (continuous_fst.comp continuous_fst)).add
            ((continuous_snd.comp continuous_snd).mul (continuous_snd.comp continuous_fst))).neg)
        have h3 : Continuous (fun p : Param d × Param d => fourierD (fun z => Φ z) p.1.1 p.1.2) := by
          have hfeq : (fun p : Param d × Param d => fourierD (fun z => Φ z) p.1.1 p.1.2) =
              fun p => h_raw ((toEd d) p.1) := by funext p; exact hΦ_ft p.1.1 p.1.2
          rw [hfeq]
          exact hh_cd.continuous.comp ((toEd d).continuous.comp continuous_fst)
        have h4 : Continuous (fun p : Param d × Param d =>
            ePhase (inner ℝ P.1 p.1.1 + P.2 * p.1.2)) :=
          continuous_ePhase'.comp ((continuous_const.inner (continuous_fst.comp continuous_fst)).add
            (continuous_const.mul (continuous_snd.comp continuous_fst)))
        exact ((h1.mul h2).mul (h3.mul h4)).aestronglyMeasurable
      · dsimp only [Function.uncurry]
        rw [norm_mul, norm_mul, norm_mul, norm_ePhase', norm_ePhase', mul_one, mul_one, mul_comm]
    rw [integral_integral_swap hint]
    refine integral_congr_ae (Eventually.of_forall fun W => ?_)
    dsimp only
    rw [fourierD_inv_eq Φ (P - W), ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun ζ => ?_)
    have hph : ePhase (-(inner ℝ W.1 ζ.1 + W.2 * ζ.2)) * ePhase (inner ℝ P.1 ζ.1 + P.2 * ζ.2) =
        ePhase (inner ℝ (P - W).1 ζ.1 + (P - W).2 * ζ.2) := by
      rw [← ePhase_add']; congr 1
      change -(inner ℝ W.1 ζ.1 + W.2 * ζ.2) + (inner ℝ P.1 ζ.1 + P.2 * ζ.2) =
        inner ℝ (P.1 - W.1) ζ.1 + (P.2 - W.2) * ζ.2
      rw [inner_sub_left]; ring
    calc F W * ePhase (-(inner ℝ W.1 ζ.1 + W.2 * ζ.2)) *
            (fourierD (fun z => Φ z) ζ.1 ζ.2 * ePhase (inner ℝ P.1 ζ.1 + P.2 * ζ.2))
        = F W * (fourierD (fun z => Φ z) ζ.1 ζ.2 *
            (ePhase (-(inner ℝ W.1 ζ.1 + W.2 * ζ.2)) * ePhase (inner ℝ P.1 ζ.1 + P.2 * ζ.2))) := by ring
      _ = _ := by rw [hph]
  -- Step 2: Pointwise Hölder bound `‖F P‖^q ≤ I_Φ^(q-1) * ∫ W, ‖F W‖^q * ‖Φ (P - W)‖`
  have hF_bd : ∃ M_F : ℝ, 0 ≤ M_F ∧ ∀ W : Param d, ‖F W‖ ≤ M_F := by
    obtain ⟨C, hC⟩ := F.decay' 0 0
    refine ⟨max 0 C, le_max_left _ _, fun W => ?_⟩
    have h1 := hC W; rw [pow_zero, one_mul, norm_iteratedFDeriv_zero] at h1
    exact h1.trans (le_max_right _ _)
  obtain ⟨M_F, hMF0, hMF⟩ := hF_bd
  have hFq_int : Integrable (fun W : Param d => ‖F W‖ ^ q) volume := by
    refine ((schwartz_paramD_integrable F).norm.const_mul (M_F ^ (q - 1))).mono'
      (F.continuous.norm.rpow_const (fun _ => Or.inr hq0.le)).aestronglyMeasurable
      (Eventually.of_forall fun W => ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) q)]
    have hpow : ‖F W‖ ^ (q - 1) ≤ M_F ^ (q - 1) := Real.rpow_le_rpow (norm_nonneg _) (hMF W) (by linarith)
    by_cases h0 : ‖F W‖ = 0
    · rw [h0, Real.zero_rpow hq0.ne', mul_zero]
    · have hpos : 0 < ‖F W‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      have heq : ‖F W‖ ^ q = ‖F W‖ ^ (q - 1) * ‖F W‖ := by
        conv_rhs => rhs; rw [← Real.rpow_one ‖F W‖]
        rw [← Real.rpow_add hpos]; congr 1; ring
      rw [heq]; exact mul_le_mul_of_nonneg_right hpow hpos.le
  have hmp_sub_left : ∀ P : Param d, MeasurePreserving (fun W : Param d => P - W) volume volume := fun P => by
    rw [Measure.volume_eq_prod]
    have h1 : MeasurePreserving (fun y : Space d => P.1 - y) volume volume := by
      have heq : (fun y : Space d => P.1 - y) = (fun y => P.1 + y) ∘ (fun y => -y) := by funext y; simp [sub_eq_add_neg]
      rw [heq]; exact (measurePreserving_add_left volume P.1).comp (Measure.measurePreserving_neg volume)
    have h2 : MeasurePreserving (fun t : ℝ => P.2 - t) volume volume := by
      have heq : (fun t : ℝ => P.2 - t) = (fun t => P.2 + t) ∘ (fun t => -t) := by funext t; simp [sub_eq_add_neg]
      rw [heq]; exact (measurePreserving_add_left volume P.2).comp (Measure.measurePreserving_neg volume)
    exact h1.prod h2
  have hmp_sub_right : ∀ W : Param d, MeasurePreserving (fun Q : Param d => Q - W) volume volume := fun W => by
    rw [Measure.volume_eq_prod]
    exact (measurePreserving_sub_right volume W.1).prod (measurePreserving_sub_right volume W.2)
  have hΦ_shift_int : ∀ P : Param d, Integrable (fun W : Param d => ‖Φ (P - W)‖) volume := fun P =>
    (hmp_sub_left P).integrable_comp_of_integrable (schwartz_paramD_integrable Φ).norm
  have hpt_pow : ∀ P : Param d, ‖F P‖ ^ q ≤ I_Φ ^ (q - 1) * ∫ W : Param d, ‖F W‖ ^ q * ‖Φ (P - W)‖ := by
    intro P
    have h1 : ‖F P‖ ≤ ∫ W : Param d, ‖F W‖ * ‖Φ (P - W)‖ := by
      rw [hrepro P]
      refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
      exact integral_congr_ae (Eventually.of_forall fun W => norm_mul _ _)
    have hpq : Real.HolderConjugate q (q / (q - 1)) := by
      rw [Real.holderConjugate_iff]
      refine ⟨hq1, ?_⟩
      field_simp [hq0.ne', show q - 1 ≠ 0 by linarith]; ring
    have hFqΦ_int : Integrable (fun W : Param d => ‖F W‖ ^ q * ‖Φ (P - W)‖) volume := by
      refine ((hΦ_shift_int P).const_mul (M_F ^ q)).mono'
        ((F.continuous.norm.rpow_const (fun _ => Or.inr hq0.le)).mul
          (Φ.continuous.comp (continuous_const.sub continuous_id)).norm).aestronglyMeasurable
        (Eventually.of_forall fun W => ?_)
      rw [Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (norm_nonneg _) (hMF W) hq0.le) (norm_nonneg _)
    have hFΦ_int : Integrable (fun W : Param d => ‖F W‖ * ‖Φ (P - W)‖) volume := by
      refine ((hΦ_shift_int P).const_mul M_F).mono'
        (F.continuous.norm.mul (Φ.continuous.comp (continuous_const.sub continuous_id)).norm).aestronglyMeasurable
        (Eventually.of_forall fun W => ?_)
      rw [Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_right (hMF W) (norm_nonneg _)
    have hmeas1 : AEMeasurable (fun W : Param d => ‖F W‖ₑ * ‖Φ (P - W)‖ₑ ^ (1 / q)) volume :=
      (F.continuous.eNorm.measurable.mul
        ((Φ.continuous.comp (continuous_const.sub continuous_id)).eNorm.measurable.pow_const _)).aemeasurable
    have hmeas2 : AEMeasurable (fun W : Param d => ‖Φ (P - W)‖ₑ ^ ((q - 1) / q)) volume :=
      ((Φ.continuous.comp (continuous_const.sub continuous_id)).eNorm.measurable.pow_const _).aemeasurable
    have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hpq hmeas1 hmeas2
    have hlhs : ∫⁻ W : Param d, ((fun W => ‖F W‖ₑ * ‖Φ (P - W)‖ₑ ^ (1 / q)) *
          fun W => ‖Φ (P - W)‖ₑ ^ ((q - 1) / q)) W =
        ENNReal.ofReal (∫ W : Param d, ‖F W‖ * ‖Φ (P - W)‖) := by
      rw [ofReal_integral_eq_lintegral_ofReal hFΦ_int
        (Eventually.of_forall fun W => mul_nonneg (norm_nonneg _) (norm_nonneg _))]
      refine lintegral_congr fun W => ?_
      dsimp only [Pi.mul_apply]
      rw [mul_assoc, ← ENNReal.rpow_add_of_nonneg (x := ‖Φ (P - W)‖ₑ) (y := 1 / q) (z := (q - 1) / q)
          (by positivity) (by positivity),
        show 1 / q + (q - 1) / q = 1 by field_simp [hq0.ne']; ring, ENNReal.rpow_one,
        ENNReal.ofReal_mul (norm_nonneg _), ← Real.eNorm_eq_ofReal (norm_nonneg _),
        ← Real.eNorm_eq_ofReal (norm_nonneg _), eNorm_norm, eNorm_norm]
    have hrhs1 : (∫⁻ W : Param d, (‖F W‖ₑ * ‖Φ (P - W)‖ₑ ^ (1 / q)) ^ q) =
        ENNReal.ofReal (∫ W : Param d, ‖F W‖ ^ q * ‖Φ (P - W)‖) := by
      rw [ofReal_integral_eq_lintegral_ofReal hFqΦ_int
        (Eventually.of_forall fun W => mul_nonneg (Real.rpow_nonneg (norm_nonneg _) q) (norm_nonneg _))]
      refine lintegral_congr fun W => ?_
      rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ← ENNReal.rpow_mul,
        one_div_mul_cancel hq0.ne', ENNReal.rpow_one,
        ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg _) q),
        ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq0.le,
        ← Real.eNorm_eq_ofReal (norm_nonneg (Φ (P - W))), eNorm_norm,
        ← Real.eNorm_eq_ofReal (norm_nonneg (F W)), eNorm_norm]
    have hrhs2 : (∫⁻ W : Param d, (‖Φ (P - W)‖ₑ ^ ((q - 1) / q)) ^ (q / (q - 1))) =
        ENNReal.ofReal I_Φ := by
      have hI_eq : I_Φ = ∫ W : Param d, ‖Φ (P - W)‖ :=
        ((hmp_sub_left P).integral_comp (Homeomorph.subLeft P).toMeasurableEquiv.measurableEmbedding
          (fun Q : Param d => ‖Φ Q‖)).symm
      rw [hI_eq, ofReal_integral_eq_lintegral_ofReal (hΦ_shift_int P)
        (Eventually.of_forall fun W => norm_nonneg _)]
      refine lintegral_congr fun W => ?_
      rw [← ENNReal.rpow_mul,
        show (q - 1) / q * (q / (q - 1)) = 1 by field_simp [hq0.ne', show q - 1 ≠ 0 by linarith],
        ENNReal.rpow_one, ← Real.eNorm_eq_ofReal (norm_nonneg _), eNorm_norm]
    rw [hlhs, hrhs1, hrhs2] at hhold
    have hpow := ENNReal.rpow_le_rpow hhold hq0.le
    rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le,
      ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      one_div_mul_cancel hq0.ne', ENNReal.rpow_one,
      show 1 / (q / (q - 1)) * q = q - 1 by field_simp [hq0.ne', show q - 1 ≠ 0 by linarith],
      ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ => by positivity) hq0.le,
      ENNReal.ofReal_rpow_of_nonneg hI_Φ_nn (by linarith), mul_comm,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hI_Φ_nn _)] at hpow
    have hreal := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Real.rpow_nonneg hI_Φ_nn _)
      (integral_nonneg fun _ => by positivity))).mp hpow
    exact (Real.rpow_le_rpow (norm_nonneg _) h1 hq0.le).trans hreal
  -- Step 3: Packing bound `∑ P ∈ S, ‖Φ (P - W)‖ ≤ C_pack` via disjoint `Metric.ball P (1 / 4)`
  have hpack : ∀ W : Param d, ∑ P ∈ S, ‖Φ (P - W)‖ ≤ C_pack := by
    intro W
    have hdisj : (S : Set (Param d)).PairwiseDisjoint (fun P => Metric.ball P (1 / 4)) := by
      intro P hP Q hQ hne
      rw [Function.onFun, Set.disjoint_left]
      intro x hxP hxQ
      rw [Metric.mem_ball, dist_eq_norm] at hxP hxQ
      have hsep_PQ : 1 ≤ euclidParamNorm (P - Q) := hsep P hP Q hQ hne
      have heuc_le : euclidParamNorm (P - Q) ≤ 2 * ‖P - Q‖ := by
        unfold euclidParamNorm
        have h1 : ‖(P - Q).1‖ ≤ ‖P - Q‖ := norm_fst_le _
        have h2 : |(P - Q).2| ≤ ‖P - Q‖ := by simpa [Real.norm_eq_abs] using norm_snd_le (P - Q)
        have hsq : ‖(P - Q).1‖ ^ 2 + (P - Q).2 ^ 2 ≤ (2 * ‖P - Q‖) ^ 2 := by
          have : ‖(P - Q).1‖ ^ 2 ≤ ‖P - Q‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
          have : (P - Q).2 ^ 2 ≤ ‖P - Q‖ ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
          nlinarith
        calc Real.sqrt (‖(P - Q).1‖ ^ 2 + (P - Q).2 ^ 2) ≤ Real.sqrt ((2 * ‖P - Q‖) ^ 2) := Real.sqrt_le_sqrt hsq
          _ = 2 * ‖P - Q‖ := Real.sqrt_sq (by positivity)
      have htri : ‖P - Q‖ ≤ ‖x - P‖ + ‖x - Q‖ := by
        have : P - Q = -(x - P) + (x - Q) := by abel
        rw [this]; calc ‖-(x - P) + (x - Q)‖ ≤ ‖-(x - P)‖ + ‖x - Q‖ := norm_add_le _ _
          _ = ‖x - P‖ + ‖x - Q‖ := by rw [norm_neg]
      linarith
    have hball_bound : ∀ P ∈ S, v₀ * ‖Φ (P - W)‖ ≤
        ∫ Q in Metric.ball P (1 / 4), (2 : ℝ) ^ M * C_Φ * (1 + ‖Q - W‖) ^ (-(M : ℝ)) := by
      intro P _
      have hv_eq : ((volume : Measure (Param d)) (Metric.ball P (1 / 4))).toReal = v₀ := by
        have htrans : (volume : Measure (Param d)) (Metric.ball P (1 / 4)) =
            (volume : Measure (Param d)) (Metric.ball (0 : Param d) (1 / 4)) := by
          have hpre : (fun Q : Param d => Q - P) ⁻¹' Metric.ball (0 : Param d) (1 / 4) =
              Metric.ball P (1 / 4) := by ext Q; simp [Metric.mem_ball, dist_eq_norm]
          rw [← hpre, (hmp_sub_right P).measure_preimage measurableSet_ball.nullMeasurableSet]
        rw [htrans]
      have hconst : ∫ _Q in Metric.ball P (1 / 4), ‖Φ (P - W)‖ = v₀ * ‖Φ (P - W)‖ := by
        rw [setIntegral_const, smul_eq_mul, Measure.real, hv_eq]
      rw [← hconst]
      have hdec_shift_int : Integrable (fun Q : Param d => (2 : ℝ) ^ M * C_Φ * (1 + ‖Q - W‖) ^ (-(M : ℝ))) volume :=
        ((hmp_sub_right W).integrable_comp_of_integrable hdec_int).const_mul ((2 : ℝ) ^ M * C_Φ)
      refine setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne) hdec_shift_int.integrableOn
        measurableSet_ball fun Q hQ => ?_
      rw [Metric.mem_ball, dist_eq_norm] at hQ
      have h1 : 1 + ‖Q - W‖ ≤ 2 * (1 + ‖P - W‖) := by
        have htri : ‖Q - W‖ ≤ ‖Q - P‖ + ‖P - W‖ := by
          have : Q - W = (Q - P) + (P - W) := by abel
          rw [this]; exact norm_add_le _ _
        linarith [norm_nonneg (P - W)]
      have hrp : (2 * (1 + ‖P - W‖)) ^ (-(M : ℝ)) ≤ (1 + ‖Q - W‖) ^ (-(M : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (by linarith [norm_nonneg (Q - W)]) h1 (by linarith [Nat.cast_nonneg (α := ℝ) M])
      rw [Real.mul_rpow (by norm_num) (by linarith [norm_nonneg (P - W)]),
        Real.rpow_neg (by norm_num), Real.rpow_natCast] at hrp
      refine (hΦ_decay (P - W)).trans ?_
      have hmul := mul_le_mul_of_nonneg_left hrp (show 0 ≤ (2 : ℝ) ^ M * C_Φ by positivity)
      refine le_trans (le_of_eq ?_) hmul
      have h2ne : (2 : ℝ) ^ M ≠ 0 := by positivity
      field_simp [h2ne]
    have hsum_le : v₀ * ∑ P ∈ S, ‖Φ (P - W)‖ ≤ (2 : ℝ) ^ M * C_Φ * I_dec := by
      have hdec_shift_int : Integrable (fun Q : Param d => (2 : ℝ) ^ M * C_Φ * (1 + ‖Q - W‖) ^ (-(M : ℝ))) volume :=
        ((hmp_sub_right W).integrable_comp_of_integrable hdec_int).const_mul ((2 : ℝ) ^ M * C_Φ)
      rw [Finset.mul_sum]
      calc ∑ P ∈ S, v₀ * ‖Φ (P - W)‖
          ≤ ∑ P ∈ S, ∫ Q in Metric.ball P (1 / 4), (2 : ℝ) ^ M * C_Φ * (1 + ‖Q - W‖) ^ (-(M : ℝ)) :=
            Finset.sum_le_sum hball_bound
        _ = ∫ Q in ⋃ P ∈ S, Metric.ball P (1 / 4), (2 : ℝ) ^ M * C_Φ * (1 + ‖Q - W‖) ^ (-(M : ℝ)) := by
            rw [integral_biUnion_finset S (fun _ _ => measurableSet_ball) hdisj
              (fun _ _ => hdec_shift_int.integrableOn)]
        _ ≤ ∫ Q : Param d, (2 : ℝ) ^ M * C_Φ * (1 + ‖Q - W‖) ^ (-(M : ℝ)) :=
            setIntegral_le_integral hdec_shift_int
              (Eventually.of_forall fun Q => by
                have := Real.rpow_nonneg (by linarith [norm_nonneg (Q - W)] : (0 : ℝ) ≤ 1 + ‖Q - W‖) (-(M : ℝ))
                positivity)
        _ = (2 : ℝ) ^ M * C_Φ * I_dec := by
            rw [integral_const_mul,
              (hmp_sub_right W).integral_comp (Homeomorph.subRight W).toMeasurableEquiv.measurableEmbedding
                (fun Q : Param d => (1 + ‖Q‖) ^ (-(M : ℝ)))]
    rw [le_div_iff₀ hv₀_pos]; linarith
  -- Step 4: Sum `hpt_pow` over `P ∈ S`
  have hFqΦ_int' : ∀ P ∈ S, Integrable (fun W : Param d => ‖F W‖ ^ q * ‖Φ (P - W)‖) volume := by
    intro P _
    refine ((hΦ_shift_int P).const_mul (M_F ^ q)).mono'
      ((F.continuous.norm.rpow_const (fun _ => Or.inr hq0.le)).mul
        (Φ.continuous.comp (continuous_const.sub continuous_id)).norm).aestronglyMeasurable
      (Eventually.of_forall fun W => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (norm_nonneg _) (hMF W) hq0.le) (norm_nonneg _)
  calc ∑ P ∈ S, ‖F P‖ ^ q
      ≤ ∑ P ∈ S, I_Φ ^ (q - 1) * ∫ W : Param d, ‖F W‖ ^ q * ‖Φ (P - W)‖ :=
        Finset.sum_le_sum fun P _ => hpt_pow P
    _ = I_Φ ^ (q - 1) * ∫ W : Param d, ∑ P ∈ S, ‖F W‖ ^ q * ‖Φ (P - W)‖ := by
        rw [← Finset.mul_sum, integral_finsetSum S hFqΦ_int']
    _ ≤ I_Φ ^ (q - 1) * ∫ W : Param d, C_pack * ‖F W‖ ^ q := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hI_Φ_nn _)
        refine integral_mono_of_nonneg (Eventually.of_forall fun W => Finset.sum_nonneg fun _ _ => by positivity)
          (hFq_int.const_mul C_pack) (Eventually.of_forall fun W => ?_)
        dsimp only; rw [← Finset.mul_sum, mul_comm C_pack]
        exact mul_le_mul_of_nonneg_left (hpack W) (Real.rpow_nonneg (norm_nonneg _) q)
    _ = (I_Φ ^ (q - 1) * C_pack) * ∫ W : Param d, ‖F W‖ ^ q := by rw [integral_const_mul]; ring
    _ ≤ C_samp ^ q * ∫ W : Param d, ‖F W‖ ^ q := by
        refine mul_le_mul_of_nonneg_right ?_ (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) q)
        have h1 : (I_Φ ^ (q - 1) * C_pack) ^ (1 / q) ≤ C_samp := by
          have := le_max_right (1 : ℝ) ((I_Φ ^ (q - 1) * C_pack) ^ (1 / q) + 1); linarith
        have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _) h1 hq0.le
        rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hq0.ne', Real.rpow_one] at hpow
        exact hpow


private lemma integral_comp_linearEquiv_paramD (e : Param d ≃L[ℝ] Param d) (f : Param d → ℂ) :
    ∃ c : ℝ, 0 < c ∧ (∫ x : Param d, f (e x)) = (c : ℂ) * ∫ y : Param d, f y := by
  let e4 : (Ed d) ≃L[ℝ] (Ed d) := (ofEd d).trans (e.trans (toEd d))
  have hmp_of : MeasurePreserving (WithLp.ofLp : (Ed d) → Param d) volume volume :=
    WithLp.volume_preserving_ofLp (Space d) ℝ
  have hdet_ne : LinearMap.det (e4.symm.toLinearEquiv : (Ed d) →ₗ[ℝ] (Ed d)) ≠ 0 := by
    intro h0
    have hcomp : (e4.symm.toLinearEquiv : (Ed d) →ₗ[ℝ] (Ed d)).comp (e4.toLinearEquiv : (Ed d) →ₗ[ℝ] (Ed d)) =
        LinearMap.id := by
      ext x; simp
    have h1 : LinearMap.det ((e4.symm.toLinearEquiv : (Ed d) →ₗ[ℝ] (Ed d)).comp
        (e4.toLinearEquiv : (Ed d) →ₗ[ℝ] (Ed d))) = 1 := by
      rw [hcomp, LinearMap.det_id]
    rw [LinearMap.det_comp, h0, zero_mul] at h1
    norm_num at h1
  have hc_pos : 0 < |LinearMap.det (e4.symm.toLinearEquiv : (Ed d) →ₗ[ℝ] (Ed d))| :=
    abs_pos.mpr hdet_ne
  refine ⟨|LinearMap.det (e4.symm.toLinearEquiv : (Ed d) →ₗ[ℝ] (Ed d))|, hc_pos, ?_⟩
  have hmap : Measure.map (e4 : (Ed d) → (Ed d)) (volume : Measure (Ed d)) =
      ENNReal.ofReal |LinearMap.det (e4.symm.toLinearEquiv : (Ed d) →ₗ[ℝ] (Ed d))| • volume := by
    ext s hs
    rw [Measure.map_apply e4.continuous.measurable hs]
    change volume (⇑e4.toLinearEquiv ⁻¹' s) = _
    rw [Measure.addHaar_preimage_linearEquiv volume e4.toLinearEquiv s,
      Measure.smul_apply, smul_eq_mul]
    rfl
  have h1 : (∫ x : Param d, f (e x)) = ∫ w : (Ed d), f ((ofEd d) (e4 w)) := by
    have hcomp := (hmp_of.integral_comp
      (ofEd d).toHomeomorph.toMeasurableEquiv.measurableEmbedding (fun x : Param d => f (e x))).symm
    refine hcomp.trans (integral_congr_ae (Eventually.of_forall fun w => ?_))
    simp [e4, ofEd, toEd]
  have h2 : (∫ y : Param d, f y) = ∫ u : (Ed d), f ((ofEd d) u) := by
    simpa [ofEd] using (hmp_of.integral_comp
      (ofEd d).toHomeomorph.toMeasurableEquiv.measurableEmbedding f).symm
  rw [h1, h2]
  have hme := integral_map_equiv (μ := (volume : Measure (Ed d)))
    e4.toHomeomorph.toMeasurableEquiv (fun u : (Ed d) => f ((ofEd d) u))
  have hme' : (∫ w : (Ed d), f ((ofEd d) (e4 w))) =
      ∫ u : (Ed d), f ((ofEd d) u) ∂Measure.map (e4 : (Ed d) → (Ed d)) volume := hme.symm
  rw [hme', hmap, integral_smul_measure, ENNReal.toReal_ofReal hc_pos.le]
  simp [Complex.real_smul]

/-! ### Part 7: `dualExtOp` Temperate Growth and Fubini Fourier Support -/

private def piProjCLM (u : Metric.sphere (0 : Space d) 1) : Param d →L[ℝ] ℝ :=
  ContinuousLinearMap.snd ℝ (Space d) ℝ +
    (innerSL ℝ (u : Space d)).comp (ContinuousLinearMap.fst ℝ (Space d) ℝ)

private lemma piProjCLM_apply (u : Metric.sphere (0 : Space d) 1) (P : Param d) :
    piProjCLM u P = piProj (u : Space d) P := by
  simp [piProjCLM, piProj, innerSL_apply_apply, real_inner_comm]

private lemma piProjCLM_norm_le (u : Metric.sphere (0 : Space d) 1) :
    ‖piProjCLM u‖ ≤ 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun P => ?_
  rw [piProjCLM_apply, piProj, Real.norm_eq_abs]
  have hu : ‖(u : Space d)‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using u.2
  have h1 : |P.2| ≤ ‖P‖ := by
    simpa [Real.norm_eq_abs] using norm_snd_le P
  have h2 : |inner ℝ P.1 (u : Space d)| ≤ ‖P‖ := by
    calc |inner ℝ P.1 (u : Space d)| ≤ ‖P.1‖ * ‖(u : Space d)‖ := abs_real_inner_le_norm _ _
      _ = ‖P.1‖ := by rw [hu, mul_one]
      _ ≤ ‖P‖ := norm_fst_le P
  calc |P.2 + inner ℝ P.1 (u : Space d)| ≤ |P.2| + |inner ℝ P.1 (u : Space d)| := abs_add_le _ _
    _ ≤ 2 * ‖P‖ := by linarith

private def piProjMultilin (n : ℕ) (u : Metric.sphere (0 : Space d) 1) :
    ContinuousMultilinearMap ℝ (fun _ : Fin n => Param d) ℂ :=
  (ContinuousMultilinearMap.mkPiAlgebraFin ℝ n ℂ).compContinuousLinearMap
    (fun _ => Complex.ofRealCLM.comp (piProjCLM u))

private lemma prod_le_prod_nonneg {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
        (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi))
      ((hf a (Finset.mem_insert_self a s)).trans (hfg a (Finset.mem_insert_self a s)))

private lemma piProjMultilin_apply (n : ℕ) (u : Metric.sphere (0 : Space d) 1)
    (v : Fin n → Param d) :
    piProjMultilin n u v = ∏ i : Fin n, ((piProjCLM u (v i) : ℝ) : ℂ) := by
  simp only [piProjMultilin, ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousMultilinearMap.mkPiAlgebraFin_apply, ContinuousLinearMap.comp_apply,
    Complex.ofRealCLM_apply]
  rw [← Fin.prod_ofFn]

private lemma piProjMultilin_norm_le (n : ℕ) (u : Metric.sphere (0 : Space d) 1) :
    ‖piProjMultilin n u‖ ≤ (2 : ℝ) ^ n := by
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v => ?_
  rw [piProjMultilin_apply, norm_prod]
  have hterm : ∀ i : Fin n, ‖((piProjCLM u (v i) : ℝ) : ℂ)‖ ≤ 2 * ‖v i‖ := by
    intro i
    rw [Complex.norm_real]
    exact (piProjCLM u).le_opNorm (v i) |>.trans
      (mul_le_mul_of_nonneg_right (piProjCLM_norm_le u) (norm_nonneg _))
  calc
    ∏ i : Fin n, ‖((piProjCLM u (v i) : ℝ) : ℂ)‖ ≤ ∏ i : Fin n, (2 * ‖v i‖) :=
      prod_le_prod_nonneg _ _ _ (fun _ _ => norm_nonneg _) (fun i _ => hterm i)
    _ = (∏ _i : Fin n, (2 : ℝ)) * ∏ i : Fin n, ‖v i‖ := Finset.prod_mul_distrib
    _ = (2 : ℝ) ^ n * ∏ i : Fin n, ‖v i‖ := by simp

private lemma piProjMultilin_continuous (d n : ℕ) :
    Continuous (@piProjMultilin d n) := by
  -- Norm continuity on compact `Metric.sphere 0 1` via direct `opNorm` estimate!
  refine continuous_iff_continuousAt.mpr fun u₀ => ?_
  rw [Metric.continuousAt_iff]
  intro ε hε
  -- For any `u, u₀`, `‖piProjCLM u - piProjCLM u₀‖ ≤ ‖u - u₀‖`
  have hclm_diff : ∀ u : Metric.sphere (0 : Space d) 1,
      ‖piProjCLM u - piProjCLM u₀‖ ≤ ‖(u : Space d) - (u₀ : Space d)‖ := by
    intro u
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun P => ?_
    change |piProjCLM u P - piProjCLM u₀ P| ≤ ‖(u : Space d) - (u₀ : Space d)‖ * ‖P‖
    rw [piProjCLM_apply, piProjCLM_apply, piProj, piProj]
    have hsub : P.2 + inner ℝ P.1 (u : Space d) - (P.2 + inner ℝ P.1 (u₀ : Space d)) =
        inner ℝ P.1 ((u : Space d) - (u₀ : Space d)) := by
      rw [inner_sub_right]; ring
    rw [hsub]
    calc |inner ℝ P.1 ((u : Space d) - (u₀ : Space d))| ≤
          ‖P.1‖ * ‖(u : Space d) - (u₀ : Space d)‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖P‖ * ‖(u : Space d) - (u₀ : Space d)‖ :=
        mul_le_mul_of_nonneg_right (norm_fst_le P) (norm_nonneg _)
      _ = ‖(u : Space d) - (u₀ : Space d)‖ * ‖P‖ := by ring
  -- Telescoping product bound: `‖∏ a_i - ∏ b_i‖ ≤ n * 2^n * δ * ∏ ‖v_i‖`
  let δ := ε / ((n + 1 : ℝ) * (2 : ℝ) ^ n + 1)
  have hδ_pos : 0 < δ := by positivity
  refine ⟨δ, hδ_pos, fun u hu => ?_⟩
  rw [dist_eq_norm]
  have hdist : ‖(u : Space d) - (u₀ : Space d)‖ < δ := by
    simpa [Subtype.dist_eq, dist_eq_norm] using hu
  have hle : ‖piProjMultilin n u - piProjMultilin n u₀‖ ≤
      (n : ℝ) * (2 : ℝ) ^ n * ‖(u : Space d) - (u₀ : Space d)‖ := by
    refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v => ?_
    rw [ContinuousMultilinearMap.sub_apply, piProjMultilin_apply, piProjMultilin_apply]
    -- Prove finite-product Lipschitz bound by induction on `s : Finset (Fin n)`
    have hprod_lip : ∀ (s : Finset (Fin n)),
        ‖(∏ i ∈ s, ((piProjCLM u (v i) : ℝ) : ℂ)) - ∏ i ∈ s, ((piProjCLM u₀ (v i) : ℝ) : ℂ)‖ ≤
          (s.card : ℝ) * (2 : ℝ) ^ s.card * ‖(u : Space d) - (u₀ : Space d)‖ *
            ∏ i ∈ s, ‖v i‖ := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.prod_insert ha,
          Finset.card_insert_of_notMem ha]
        set α₁ : ℂ := ((piProjCLM u (v a) : ℝ) : ℂ)
        set α₀ : ℂ := ((piProjCLM u₀ (v a) : ℝ) : ℂ)
        set P₁ : ℂ := ∏ i ∈ s, ((piProjCLM u (v i) : ℝ) : ℂ)
        set P₀ : ℂ := ∏ i ∈ s, ((piProjCLM u₀ (v i) : ℝ) : ℂ)
        have hsplit : α₁ * P₁ - α₀ * P₀ = (α₁ - α₀) * P₁ + α₀ * (P₁ - P₀) := by ring
        rw [hsplit]
        have hα_diff : ‖α₁ - α₀‖ ≤ ‖(u : Space d) - (u₀ : Space d)‖ * ‖v a‖ := by
          have : α₁ - α₀ = (((piProjCLM u - piProjCLM u₀) (v a) : ℝ) : ℂ) := by
            dsimp only [α₁, α₀]; push_cast; simp
          rw [this, Complex.norm_real]
          exact ((piProjCLM u - piProjCLM u₀).le_opNorm (v a)).trans
            (mul_le_mul_of_nonneg_right (hclm_diff u) (norm_nonneg _))
        have hα₀ : ‖α₀‖ ≤ 2 * ‖v a‖ := by
          dsimp only [α₀]; rw [Complex.norm_real]
          exact ((piProjCLM u₀).le_opNorm (v a)).trans
            (mul_le_mul_of_nonneg_right (piProjCLM_norm_le u₀) (norm_nonneg _))
        have hP₁ : ‖P₁‖ ≤ (2 : ℝ) ^ s.card * ∏ i ∈ s, ‖v i‖ := by
          dsimp only [P₁]; rw [norm_prod]
          calc ∏ i ∈ s, ‖((piProjCLM u (v i) : ℝ) : ℂ)‖ ≤ ∏ i ∈ s, (2 * ‖v i‖) :=
                prod_le_prod_nonneg _ _ _ (fun _ _ => norm_nonneg _) fun i _ => by
                  rw [Complex.norm_real]
                  exact ((piProjCLM u).le_opNorm (v i)).trans
                    (mul_le_mul_of_nonneg_right (piProjCLM_norm_le u) (norm_nonneg _))
            _ = (2 : ℝ) ^ s.card * ∏ i ∈ s, ‖v i‖ := by
                rw [Finset.prod_mul_distrib, Finset.prod_const]
        have hprod_nn : 0 ≤ ∏ i ∈ s, ‖v i‖ := Finset.prod_nonneg fun _ _ => norm_nonneg _
        calc
          ‖(α₁ - α₀) * P₁ + α₀ * (P₁ - P₀)‖ ≤ ‖α₁ - α₀‖ * ‖P₁‖ + ‖α₀‖ * ‖P₁ - P₀‖ := by
            rw [← norm_mul, ← norm_mul]; exact norm_add_le _ _
          _ ≤ (‖(u : Space d) - (u₀ : Space d)‖ * ‖v a‖) * ((2 : ℝ) ^ s.card * ∏ i ∈ s, ‖v i‖) +
                (2 * ‖v a‖) * ((s.card : ℝ) * (2 : ℝ) ^ s.card *
                  ‖(u : Space d) - (u₀ : Space d)‖ * ∏ i ∈ s, ‖v i‖) :=
            add_le_add (mul_le_mul hα_diff hP₁ (norm_nonneg _) (by positivity))
              (mul_le_mul hα₀ ih (norm_nonneg _) (by positivity))
          _ ≤ (((s.card + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (s.card + 1) *
                ‖(u : Space d) - (u₀ : Space d)‖ * (‖v a‖ * ∏ i ∈ s, ‖v i‖)) := by
            push_cast
            rw [pow_succ]
            have hnn : 0 ≤ (2 : ℝ) ^ s.card * ‖(u : Space d) - (u₀ : Space d)‖ *
                (‖v a‖ * ∏ i ∈ s, ‖v i‖) := by positivity
            nlinarith
    simpa [Finset.card_univ, Fintype.card_fin] using hprod_lip Finset.univ
  refine hle.trans_lt ?_
  have h1 : (n : ℝ) * (2 : ℝ) ^ n * ‖(u : Space d) - (u₀ : Space d)‖ ≤
      ((n + 1 : ℝ) * (2 : ℝ) ^ n + 1) * ‖(u : Space d) - (u₀ : Space d)‖ := by
    have hnn : 0 ≤ ‖(u : Space d) - (u₀ : Space d)‖ := norm_nonneg _
    have h2p : 0 ≤ (2 : ℝ) ^ n := by positivity
    nlinarith
  have h2 : ((n + 1 : ℝ) * (2 : ℝ) ^ n + 1) * ‖(u : Space d) - (u₀ : Space d)‖ <
      ((n + 1 : ℝ) * (2 : ℝ) ^ n + 1) * δ :=
    mul_lt_mul_of_pos_left hdist (by positivity)
  have h3 : ((n + 1 : ℝ) * (2 : ℝ) ^ n + 1) * δ = ε := by
    dsimp only [δ]; field_simp [show ((n + 1 : ℝ) * (2 : ℝ) ^ n + 1) ≠ 0 by positivity]
  linarith

private lemma piProj_sub_eq_clm (u : Metric.sphere (0 : Space d) 1) (Q P : Param d) :
    piProj (u : Space d) Q - piProj (u : Space d) P = piProjCLM u (Q - P) := by
  rw [piProjCLM_apply]
  unfold piProj
  change Q.2 + inner ℝ Q.1 (u : Space d) - (P.2 + inner ℝ P.1 (u : Space d)) =
    (Q.2 - P.2) + inner ℝ (Q.1 - P.1) (u : Space d)
  rw [inner_sub_left]; ring

private lemma norm_sub_sub_deriv_le {g : ℝ → ℂ} (hg : ContDiff ℝ (∞ : WithTop ℕ∞) g)
    {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ t : ℝ, ‖iteratedDeriv 2 g t‖ ≤ B) (a b : ℝ) :
    ‖g b - g a - (b - a) • deriv g a‖ ≤ B * |b - a| ^ 2 := by
  let ψ : ℝ → ℂ := fun t => g t - (t - a) • deriv g a
  have hψ_deriv : ∀ t : ℝ, HasDerivAt ψ (deriv g t - deriv g a) t := by
    intro t
    have h1 : HasDerivAt g (deriv g t) t := (hg.differentiable (by simp) t).hasDerivAt
    have h2 : HasDerivAt (fun x : ℝ => (x - a) • deriv g a) ((1 : ℝ) • deriv g a) t :=
      ((hasDerivAt_id t).sub_const a).smul_const (deriv g a)
    have h3 : HasDerivAt (fun x : ℝ => g x - (x - a) • deriv g a)
        (deriv g t - (1 : ℝ) • deriv g a) t := h1.sub h2
    simpa [ψ] using h3
  have hderiv_lip : ∀ t ∈ Set.uIcc a b, ‖deriv g t - deriv g a‖ ≤ B * |b - a| := by
    intro t ht
    have h2 : ∀ s ∈ Set.uIcc a t, ‖deriv (deriv g) s‖ ≤ B := by
      intro s _
      have heq : deriv (deriv g) s = iteratedDeriv 2 g s := by
        rw [iteratedDeriv_succ, iteratedDeriv_one]
      rw [heq]; exact hB s
    have hdiff : ∀ s ∈ Set.uIcc a t, DifferentiableAt ℝ (deriv g) s := fun s _ =>
      ((hg.differentiable_iteratedDeriv 1 (by simp : ((1 : ℕ) : WithTop ℕ∞) < (∞ : WithTop ℕ∞))) s) |> fun hd => by
        rwa [iteratedDeriv_one] at hd
    have hmv := Convex.norm_image_sub_le_of_norm_deriv_le
      (f := deriv g) (s := Set.uIcc a t) (C := B)
      (fun s hs => hdiff s hs) (fun s hs => h2 s hs)
      (convex_uIcc a t) Set.left_mem_uIcc Set.right_mem_uIcc
    have hdist : ‖t - a‖ ≤ |b - a| := by
      rw [Real.norm_eq_abs]
      rcases Set.mem_uIcc.mp ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
      · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
    refine hmv.trans (mul_le_mul_of_nonneg_left hdist hB0)
  have hmv2 := Convex.norm_image_sub_le_of_norm_deriv_le
    (f := ψ) (s := Set.uIcc a b) (C := B * |b - a|)
    (fun t _ => (hψ_deriv t).differentiableAt)
    (fun t ht => by rw [(hψ_deriv t).deriv]; exact hderiv_lip t ht)
    (convex_uIcc a b) Set.left_mem_uIcc Set.right_mem_uIcc
  have hψ_diff : ψ b - ψ a = g b - g a - (b - a) • deriv g a := by
    dsimp only [ψ]; simp; ring
  rw [hψ_diff, Real.norm_eq_abs] at hmv2
  simpa [sq, mul_assoc] using hmv2

private lemma dualExtOp_hasTemperateGrowth (φ₁ : SchwartzMap ℝ ℂ)
    (h : Metric.sphere (0 : Space d) 1 × ℝ → ℂ)
    (hh_meas : AEStronglyMeasurable h (sphereProdMeasD d))
    (hh_int : Integrable h (sphereProdMeasD d)) :
    Function.HasTemperateGrowth (dualExtOp (fun t => φ₁ t) h) := by
  -- Bounds on derivatives of `φ₁`
  have hφ_bd : ∀ n : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℝ, ‖iteratedDeriv n (fun s => φ₁ s) t‖ ≤ B := by
    intro n
    obtain ⟨C, hC⟩ := φ₁.decay' 0 n
    refine ⟨max 0 C, le_max_left _ _, fun t => ?_⟩
    have h1 := hC t
    rw [pow_zero, one_mul, norm_iteratedFDeriv_eq_norm_iteratedDeriv] at h1
    exact h1.trans (le_max_right _ _)
  let Dn : ∀ n : ℕ, Param d → ContinuousMultilinearMap ℝ (fun _ : Fin n => Param d) ℂ :=
    fun n P => ∫ z, (iteratedDeriv n (fun s => φ₁ s) (piProj (z.1 : Space d) P - z.2) * h z) •
      piProjMultilin n z.1 ∂(sphereProdMeasD d)
  have hDn_integrand_meas : ∀ n P,
      AEStronglyMeasurable (fun z : Metric.sphere (0 : Space d) 1 × ℝ =>
        (iteratedDeriv n (fun s => φ₁ s) (piProj (z.1 : Space d) P - z.2) * h z) •
          piProjMultilin n z.1) (sphereProdMeasD d) := by
    intro n P
    have h1 : Continuous (fun z : Metric.sphere (0 : Space d) 1 × ℝ =>
        iteratedDeriv n (fun s => φ₁ s) (piProj (z.1 : Space d) P - z.2)) := by
      have hcd : Continuous (iteratedDeriv n (fun s => φ₁ s)) :=
        (φ₁.smooth'.continuous_iteratedDeriv n (mod_cast (le_top : (n : ℕ∞) ≤ ⊤)))
      have hpi : Continuous (fun z : Metric.sphere (0 : Space d) 1 × ℝ =>
          piProj (z.1 : Space d) P - z.2) := by
        unfold piProj
        exact (continuous_const.add (continuous_const.inner
          (continuous_subtypeVal.comp continuous_fst))).sub continuous_snd
      exact hcd.comp hpi
    have h2 : Continuous (fun z : Metric.sphere (0 : Space d) 1 × ℝ => piProjMultilin n z.1) :=
      (piProjMultilin_continuous d n).comp continuous_fst
    exact ((h1.aestronglyMeasurable.mul hh_meas).smul h2.aestronglyMeasurable)
  have hDn_integrand_int : ∀ n P,
      Integrable (fun z : Metric.sphere (0 : Space d) 1 × ℝ =>
        (iteratedDeriv n (fun s => φ₁ s) (piProj (z.1 : Space d) P - z.2) * h z) •
          piProjMultilin n z.1) (sphereProdMeasD d) := by
    intro n P
    obtain ⟨B, hB0, hB⟩ := hφ_bd n
    refine (hh_int.norm.const_mul (B * (2 : ℝ) ^ n)).mono' (hDn_integrand_meas n P)
      (Eventually.of_forall fun z => ?_)
    rw [norm_smul, norm_mul]
    calc
      ‖iteratedDeriv n (fun s => φ₁ s) (piProj (z.1 : Space d) P - z.2)‖ * ‖h z‖ *
          ‖piProjMultilin n z.1‖ ≤ (B * ‖h z‖) * (2 : ℝ) ^ n :=
        mul_le_mul (mul_le_mul_of_nonneg_right (hB _) (norm_nonneg _))
          (piProjMultilin_norm_le n z.1) (norm_nonneg _) (by positivity)
      _ = B * (2 : ℝ) ^ n * ‖h z‖ := by ring
  -- Key step: `HasFDerivAt (Dn n) (curryLeft (Dn (n + 1) P)) P`
  let curryL : ∀ n : ℕ, ContinuousMultilinearMap ℝ (fun _ : Fin (n + 1) => Param d) ℂ ≃ₗᵢ[ℝ]
      (Param d →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin n => Param d) ℂ) :=
    fun n => continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) => Param d) ℂ
  have hDn_fderiv : ∀ n P, HasFDerivAt (Dn n) (curryL n (Dn (n + 1) P)) P := by
    intro n P
    obtain ⟨B, hB0, hB⟩ := hφ_bd (n + 2)
    have hdiff_eq : ∀ Q : Param d,
        Dn n Q - Dn n P - curryL n (Dn (n + 1) P) (Q - P) =
          ∫ z, ((iteratedDeriv n (fun s => φ₁ s) (piProj (z.1 : Space d) Q - z.2) -
            iteratedDeriv n (fun s => φ₁ s) (piProj (z.1 : Space d) P - z.2) -
            (piProj (z.1 : Space d) Q - piProj (z.1 : Space d) P) •
              iteratedDeriv (n + 1) (fun s => φ₁ s) (piProj (z.1 : Space d) P - z.2)) * h z) •
            piProjMultilin n z.1 ∂(sphereProdMeasD d) := by
      intro Q
      have hcurry_apply : curryL n (Dn (n + 1) P) (Q - P) =
          ∫ z, (((piProj (z.1 : Space d) Q - piProj (z.1 : Space d) P) •
              iteratedDeriv (n + 1) (fun s => φ₁ s) (piProj (z.1 : Space d) P - z.2)) * h z) •
            piProjMultilin n z.1 ∂(sphereProdMeasD d) := by
        refine ContinuousMultilinearMap.ext fun w => ?_
        let ev1 : (Param d [×n + 1]→L[ℝ] ℂ) →L[ℝ] ℂ :=
          ContinuousMultilinearMap.apply ℝ (fun _ : Fin (n + 1) => Param d) ℂ (Fin.cons (Q - P) w)
        let ev2 : (Param d [×n]→L[ℝ] ℂ) →L[ℝ] ℂ :=
          ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => Param d) ℂ w
        have hint_lin : Integrable (fun z : Metric.sphere (0 : Space d) 1 × ℝ =>
            (((piProj (z.1 : Space d) Q - piProj (z.1 : Space d) P) •
                iteratedDeriv (n + 1) (fun s => φ₁ s) (piProj (z.1 : Space d) P - z.2)) * h z) •
              piProjMultilin n z.1) (sphereProdMeasD d) := by
          obtain ⟨B1, hB10, hB1⟩ := hφ_bd (n + 1)
          have hmeas_sc : Continuous (fun z : Metric.sphere (0 : Space d) 1 × ℝ =>
              piProj (z.1 : Space d) Q - piProj (z.1 : Space d) P) := by
            unfold piProj
            exact (continuous_const.add (continuous_const.inner
              (continuous_subtypeVal.comp continuous_fst))).sub
              (continuous_const.add (continuous_const.inner
                (continuous_subtypeVal.comp continuous_fst)))
          have hmeas_g : AEStronglyMeasurable (fun z : Metric.sphere (0 : Space d) 1 × ℝ =>
              (((piProj (z.1 : Space d) Q - piProj (z.1 : Space d) P) •
                  iteratedDeriv (n + 1) (fun s => φ₁ s) (piProj (z.1 : Space d) P - z.2)) * h z) •
                piProjMultilin n z.1) (sphereProdMeasD d) := by
            have hc1 : Continuous (fun z : Metric.sphere (0 : Space d) 1 × ℝ =>
                iteratedDeriv (n + 1) (fun s => φ₁ s) (piProj (z.1 : Space d) P - z.2)) :=
              (φ₁.smooth'.continuous_iteratedDeriv (n + 1) (mod_cast (le_top : ((n + 1 : ℕ) : ℕ∞) ≤ ⊤))).comp
                ((continuous_const.add (continuous_const.inner
                  (continuous_subtypeVal.comp continuous_fst))).sub continuous_snd)
            exact ((hmeas_sc.aestronglyMeasurable.smul hc1.aestronglyMeasurable).mul hh_meas).smul
              ((piProjMultilin_continuous d n).comp continuous_fst).aestronglyMeasurable
          refine (hh_int.norm.const_mul ((2 * ‖Q - P‖) * B1 * (2 : ℝ) ^ n)).mono' hmeas_g
            (Eventually.of_forall fun z => ?_)
          rw [norm_smul, norm_mul, norm_smul, Real.norm_eq_abs]
          have hpi_diff : |piProj (z.1 : Space d) Q - piProj (z.1 : Space d) P| ≤ 2 * ‖Q - P‖ := by
            rw [piProj_sub_eq_clm z.1 Q P, ← Real.norm_eq_abs]
            exact ((piProjCLM z.1).le_opNorm (Q - P)).trans
              (mul_le_mul_of_nonneg_right (piProjCLM_norm_le z.1) (norm_nonneg _))
          calc
            |piProj (z.1 : Space d) Q - piProj (z.1 : Space d) P| *
                ‖iteratedDeriv (n + 1) (fun s => φ₁ s) (piProj (z.1 : Space d) P - z.2)‖ * ‖h z‖ *
                ‖piProjMultilin n z.1‖ ≤
                ((2 * ‖Q - P‖) * B1 * ‖h z‖) * (2 : ℝ) ^ n :=
              mul_le_mul (mul_le_mul_of_nonneg_right
                (mul_le_mul hpi_diff (hB1 _) (norm_nonneg _) (by positivity)) (norm_nonneg _))
                (piProjMultilin_norm_le n z.1) (norm_nonneg _) (by positivity)
            _ = 2 * ‖Q - P‖ * B1 * (2 : ℝ) ^ n * ‖h z‖ := by ring
        have h1 : (curryL n (Dn (n + 1) P) (Q - P)) w = ev1 (Dn (n + 1) P) := rfl
        have h2 : (∫ z, (((piProj (z.1 : Space d) Q - piProj (z.1 : Space d) P) •
              iteratedDeriv (n + 1) (fun s => φ₁ s) (piProj (z.1 : Space d) P - z.2)) * h z) •
            piProjMultilin n z.1 ∂(sphereProdMeasD d)) w =
            ev2 (∫ z, (((piProj (z.1 : Space d) Q - piProj (z.1 : Space d) P) •
              iteratedDeriv (n + 1) (fun s => φ₁ s) (piProj (z.1 : Space d) P - z.2)) * h z) •
            piProjMultilin n z.1 ∂(sphereProdMeasD d)) := rfl
        rw [h1, h2, ← ev1.integral_comp_comm (hDn_integrand_int (n + 1) P),
          ← ev2.integral_comp_comm hint_lin]
        refine integral_congr_ae (Eventually.of_forall fun z => ?_)
        dsimp only [ev1, ev2, ContinuousMultilinearMap.apply_apply]
        simp only [smul_apply]
        rw [piProjMultilin_apply, piProjMultilin_apply, Fin.prod_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ, smul_eq_mul, Complex.real_smul]
        have hpi_eq : piProjCLM z.1 (Q - P) = piProj (z.1 : Space d) Q - piProj (z.1 : Space d) P :=
          (piProj_sub_eq_clm z.1 Q P).symm
        rw [hpi_eq]; ring
      have hint_lin2 : Integrable (fun z : Metric.sphere (0 : Space d) 1 × ℝ =>
          (((piProj (z.1 : Space d) Q - piProj (z.1 : Space d) P) •
              iteratedDeriv (n + 1) (fun s => φ₁ s) (piProj (z.1 : Space d) P - z.2)) * h z) •
            piProjMultilin n z.1) (sphereProdMeasD d) := by
        obtain ⟨B1, hB10, hB1⟩ := hφ_bd (n + 1)
        have hmeas_sc : Continuous (fun z : Metric.sphere (0 : Space d) 1 × ℝ =>
            piProj (z.1 : Space d) Q - piProj (z.1 : Space d) P) := by
          unfold piProj
          exact (continuous_const.add (continuous_const.inner
            (continuous_subtypeVal.comp continuous_fst))).sub
            (continuous_const.add (continuous_const.inner
              (continuous_subtypeVal.comp continuous_fst)))
        have hc1 : Continuous (fun z : Metric.sphere (0 : Space d) 1 × ℝ =>
            iteratedDeriv (n + 1) (fun s => φ₁ s) (piProj (z.1 : Space d) P - z.2)) :=
          (φ₁.smooth'.continuous_iteratedDeriv (n + 1) (mod_cast (le_top : ((n + 1 : ℕ) : ℕ∞) ≤ ⊤))).comp
            ((continuous_const.add (continuous_const.inner
              (continuous_subtypeVal.comp continuous_fst))).sub continuous_snd)
        refine (hh_int.norm.const_mul ((2 * ‖Q - P‖) * B1 * (2 : ℝ) ^ n)).mono'
          (((hmeas_sc.aestronglyMeasurable.smul hc1.aestronglyMeasurable).mul hh_meas).smul
            ((piProjMultilin_continuous d n).comp continuous_fst).aestronglyMeasurable)
          (Eventually.of_forall fun z => ?_)
        rw [norm_smul, norm_mul, norm_smul, Real.norm_eq_abs]
        have hpi_diff : |piProj (z.1 : Space d) Q - piProj (z.1 : Space d) P| ≤ 2 * ‖Q - P‖ := by
          rw [piProj_sub_eq_clm z.1 Q P, ← Real.norm_eq_abs]
          exact ((piProjCLM z.1).le_opNorm (Q - P)).trans
            (mul_le_mul_of_nonneg_right (piProjCLM_norm_le z.1) (norm_nonneg _))
        calc
          |piProj (z.1 : Space d) Q - piProj (z.1 : Space d) P| *
              ‖iteratedDeriv (n + 1) (fun s => φ₁ s) (piProj (z.1 : Space d) P - z.2)‖ * ‖h z‖ *
              ‖piProjMultilin n z.1‖ ≤
              ((2 * ‖Q - P‖) * B1 * ‖h z‖) * (2 : ℝ) ^ n :=
            mul_le_mul (mul_le_mul_of_nonneg_right
              (mul_le_mul hpi_diff (hB1 _) (norm_nonneg _) (by positivity)) (norm_nonneg _))
              (piProjMultilin_norm_le n z.1) (norm_nonneg _) (by positivity)
          _ = 2 * ‖Q - P‖ * B1 * (2 : ℝ) ^ n * ‖h z‖ := by ring
      rw [hcurry_apply]
      dsimp only [Dn]
      have hsub_int : Integrable (fun a : Metric.sphere (0 : Space d) 1 × ℝ =>
          (iteratedDeriv n (fun s => φ₁ s) (piProj (a.1 : Space d) Q - a.2) * h a) •
            piProjMultilin n a.1 -
          (iteratedDeriv n (fun s => φ₁ s) (piProj (a.1 : Space d) P - a.2) * h a) •
            piProjMultilin n a.1) (sphereProdMeasD d) :=
        (hDn_integrand_int n Q).sub (hDn_integrand_int n P)
      rw [← integral_sub (hDn_integrand_int n Q) (hDn_integrand_int n P),
        ← integral_sub hsub_int hint_lin2]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      ext w
      simp [smul_eq_mul]
      ring
    -- Quadratic bound `‖Dn n Q - Dn n P - curryL n (Dn (n + 1) P) (Q - P)‖ ≤ C * ‖Q - P‖^2`
    set C_quad : ℝ := 4 * B * (2 : ℝ) ^ n * ∫ z, ‖h z‖ ∂(sphereProdMeasD d)
    have hquad : ∀ Q : Param d,
        ‖Dn n Q - Dn n P - curryL n (Dn (n + 1) P) (Q - P)‖ ≤ C_quad * ‖Q - P‖ ^ 2 := by
      intro Q
      rw [hdiff_eq Q]
      refine (norm_integral_le_integral_norm _).trans ?_
      have hcd_all : ∀ k : ℕ, ContDiff ℝ (∞ : WithTop ℕ∞) (iteratedDeriv k (fun s => φ₁ s)) := by
        intro k
        induction k with
        | zero =>
          rw [iteratedDeriv_zero]
          exact φ₁.smooth'
        | succ k ih =>
          rw [iteratedDeriv_succ]
          exact (contDiff_infty_iff_deriv.mp ih).2
      have hcd_n : ContDiff ℝ (∞ : WithTop ℕ∞) (iteratedDeriv n (fun s => φ₁ s)) := hcd_all n
      have h2_bd : ∀ t : ℝ, ‖iteratedDeriv 2 (iteratedDeriv n (fun s => φ₁ s)) t‖ ≤ B := by
        intro t
        have heq : iteratedDeriv 2 (iteratedDeriv n (fun s => φ₁ s)) t =
            iteratedDeriv (n + 2) (fun s => φ₁ s) t := by
          rw [iteratedDeriv_succ, iteratedDeriv_one, ← iteratedDeriv_succ, ← iteratedDeriv_succ]
        rw [heq]; exact hB t
      calc
        ∫ z, ‖((iteratedDeriv n (fun s => φ₁ s) (piProj (z.1 : Space d) Q - z.2) -
              iteratedDeriv n (fun s => φ₁ s) (piProj (z.1 : Space d) P - z.2) -
              (piProj (z.1 : Space d) Q - piProj (z.1 : Space d) P) •
                iteratedDeriv (n + 1) (fun s => φ₁ s) (piProj (z.1 : Space d) P - z.2)) * h z) •
              piProjMultilin n z.1‖ ∂(sphereProdMeasD d) ≤
            ∫ z, (4 * B * (2 : ℝ) ^ n * ‖Q - P‖ ^ 2) * ‖h z‖ ∂(sphereProdMeasD d) := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
            (hh_int.norm.const_mul _) (Eventually.of_forall fun z => ?_)
          dsimp only
          rw [norm_smul, norm_mul]
          have h1d := norm_sub_sub_deriv_le hcd_n hB0 h2_bd
            (piProj (z.1 : Space d) P - z.2) (piProj (z.1 : Space d) Q - z.2)
          have hderiv_eq : deriv (iteratedDeriv n (fun s => φ₁ s)) (piProj (z.1 : Space d) P - z.2) =
              iteratedDeriv (n + 1) (fun s => φ₁ s) (piProj (z.1 : Space d) P - z.2) :=
            (congrFun (iteratedDeriv_succ (n := n) (f := fun s => φ₁ s)) _).symm
          have hsub_eq : (piProj (z.1 : Space d) Q - z.2) - (piProj (z.1 : Space d) P - z.2) =
              piProj (z.1 : Space d) Q - piProj (z.1 : Space d) P := by ring
          rw [hderiv_eq, hsub_eq] at h1d
          have hpi_diff : |piProj (z.1 : Space d) Q - piProj (z.1 : Space d) P| ≤ 2 * ‖Q - P‖ := by
            rw [piProj_sub_eq_clm z.1 Q P, ← Real.norm_eq_abs]
            exact ((piProjCLM z.1).le_opNorm (Q - P)).trans
              (mul_le_mul_of_nonneg_right (piProjCLM_norm_le z.1) (norm_nonneg _))
          have hsq : |piProj (z.1 : Space d) Q - piProj (z.1 : Space d) P| ^ 2 ≤ 4 * ‖Q - P‖ ^ 2 := by
            have := pow_le_pow_left₀ (abs_nonneg _) hpi_diff 2
            linarith
          have hterm1 : ‖iteratedDeriv n (fun s => φ₁ s) (piProj (z.1 : Space d) Q - z.2) -
              iteratedDeriv n (fun s => φ₁ s) (piProj (z.1 : Space d) P - z.2) -
              (piProj (z.1 : Space d) Q - piProj (z.1 : Space d) P) •
                iteratedDeriv (n + 1) (fun s => φ₁ s) (piProj (z.1 : Space d) P - z.2)‖ ≤
              4 * B * ‖Q - P‖ ^ 2 :=
            h1d.trans (by nlinarith)
          calc
            ‖_‖ * ‖h z‖ * ‖piProjMultilin n z.1‖ ≤
                (4 * B * ‖Q - P‖ ^ 2 * ‖h z‖) * (2 : ℝ) ^ n :=
              mul_le_mul (mul_le_mul_of_nonneg_right hterm1 (norm_nonneg _))
                (piProjMultilin_norm_le n z.1) (norm_nonneg _) (by positivity)
            _ = (4 * B * (2 : ℝ) ^ n * ‖Q - P‖ ^ 2) * ‖h z‖ := by ring
        _ = C_quad * ‖Q - P‖ ^ 2 := by
          rw [integral_const_mul]
          dsimp only [C_quad]; ring
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    have hC0 : 0 ≤ C_quad := by
      dsimp only [C_quad]
      have : 0 ≤ ∫ z, ‖h z‖ ∂(sphereProdMeasD d) := integral_nonneg fun _ => norm_nonneg _
      positivity
    let r := c / (C_quad + 1)
    have hr_pos : 0 < r := by positivity
    filter_upwards [Metric.ball_mem_nhds (0 : Param d) hr_pos] with h' hh'
    rw [Metric.mem_ball, dist_zero_right] at hh'
    have hq := hquad (P + h')
    rw [add_sub_cancel_left] at hq
    refine hq.trans ?_
    have h1 : C_quad * ‖h'‖ ≤ c := by
      have : C_quad * ‖h'‖ ≤ (C_quad + 1) * r := by
        have := mul_le_mul (by linarith : C_quad ≤ C_quad + 1) hh'.le (norm_nonneg _) (by positivity)
        exact this
      have h2 : (C_quad + 1) * r = c := by
        dsimp only [r]; field_simp [show C_quad + 1 ≠ 0 by positivity]
      linarith
    calc C_quad * ‖h'‖ ^ 2 = (C_quad * ‖h'‖) * ‖h'‖ := by ring
      _ ≤ c * ‖h'‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
  -- Induction showing `iteratedFDeriv ℝ n (dualExtOp φ₁ h) = Dn n`
  have hDn0 : ∀ P, iteratedFDeriv ℝ 0 (dualExtOp (fun t => φ₁ t) h) P = Dn 0 P := by
    intro P
    ext v
    have hdual : dualExtOp (fun t => φ₁ t) h P =
        ∫ z, φ₁ (piProj (z.1 : Space d) P - z.2) * h z ∂(sphereProdMeasD d) := by
      unfold dualExtOp sphereProdMeasD
      have hint_sc : Integrable (fun z : Metric.sphere (0 : Space d) 1 × ℝ =>
          φ₁ (piProj (z.1 : Space d) P - z.2) * h z) (sphereProdMeasD d) := by
        obtain ⟨B, hB0, hB⟩ := hφ_bd 0
        refine (hh_int.norm.const_mul B).mono' ?_ (Eventually.of_forall fun z => ?_)
        · have hc : Continuous (fun z : Metric.sphere (0 : Space d) 1 × ℝ =>
              φ₁ (piProj (z.1 : Space d) P - z.2)) := by
            refine φ₁.continuous.comp ?_
            unfold piProj
            exact (continuous_const.add (continuous_const.inner
              (continuous_subtypeVal.comp continuous_fst))).sub continuous_snd
          exact hc.aestronglyMeasurable.mul hh_meas
        · rw [norm_mul]
          have h0 := hB (piProj (z.1 : Space d) P - z.2)
          rw [iteratedDeriv_zero] at h0
          exact mul_le_mul_of_nonneg_right h0 (norm_nonneg _)
      exact (integral_prod _ hint_sc).symm
    have hclm_eval : (Dn 0 P) v = ∫ z, ((iteratedDeriv 0 (fun s => φ₁ s)
        (piProj (z.1 : Space d) P - z.2) * h z) • piProjMultilin 0 z.1) v ∂(sphereProdMeasD d) := by
      dsimp only [Dn]
      let ev : ContinuousMultilinearMap ℝ (fun _ : Fin 0 => Param d) ℂ →L[ℝ] ℂ :=
        ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => Param d) ℂ v
      exact (ev.integral_comp_comm (hDn_integrand_int 0 P)).symm
    rw [iteratedFDeriv_zero_apply, hdual, hclm_eval]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp [iteratedDeriv_zero, piProjMultilin, smul_eq_mul]
  have hiter : ∀ n, iteratedFDeriv ℝ n (dualExtOp (fun t => φ₁ t) h) = Dn n := by
    intro n
    induction n with
    | zero => funext P; exact hDn0 P
    | succ n ih =>
      funext P
      rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, ih, (hDn_fderiv n P).fderiv]
      exact (curryL n).symm_apply_apply (Dn (n + 1) P)
  -- Construct `Function.HasTemperateGrowth`
  refine ⟨?_, ?_⟩
  · rw [contDiff_infty]
    intro n
    refine contDiff_of_differentiable_iteratedFDeriv fun m _ => ?_
    rw [hiter m]
    exact fun P => (hDn_fderiv m P).differentiableAt
  · intro n
    obtain ⟨B, hB0, hB⟩ := hφ_bd n
    refine ⟨0, B * (2 : ℝ) ^ n * ∫ z, ‖h z‖ ∂(sphereProdMeasD d), fun P => ?_⟩
    rw [pow_zero, mul_one, hiter n]
    dsimp only [Dn]
    refine (norm_integral_le_integral_norm _).trans ?_
    calc
      ∫ z, ‖(iteratedDeriv n (fun s => φ₁ s) (piProj (z.1 : Space d) P - z.2) * h z) •
            piProjMultilin n z.1‖ ∂(sphereProdMeasD d) ≤
          ∫ z, B * (2 : ℝ) ^ n * ‖h z‖ ∂(sphereProdMeasD d) := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
          (hh_int.norm.const_mul _) (Eventually.of_forall fun z => ?_)
        dsimp only
        rw [norm_smul, norm_mul]
        calc
          ‖iteratedDeriv n (fun s => φ₁ s) (piProj (z.1 : Space d) P - z.2)‖ * ‖h z‖ *
              ‖piProjMultilin n z.1‖ ≤ (B * ‖h z‖) * (2 : ℝ) ^ n :=
            mul_le_mul (mul_le_mul_of_nonneg_right (hB _) (norm_nonneg _))
              (piProjMultilin_norm_le n z.1) (norm_nonneg _) (by positivity)
          _ = B * (2 : ℝ) ^ n * ‖h z‖ := by ring
      _ = B * (2 : ℝ) ^ n * ∫ z, ‖h z‖ ∂(sphereProdMeasD d) := integral_const_mul _ _


/-! ### Part 9: Arbitrary-`d` Glue, Duality, and `lem_3_2_iterated_RS_d` (`d ≥ 3`) -/

private lemma pCrit_bounds_hd {d : ℕ} (hd : 3 ≤ d) : 1 < pCrit d ∧ pCrit d < 2 := by
  have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  unfold pCrit
  constructor
  · rw [lt_div_iff₀ (by linarith)]; linarith
  · rw [div_lt_iff₀ (by linarith)]; linarith

private lemma holderConj_pCrit_qCrit_hd {d : ℕ} (hd : 3 ≤ d) :
    Real.HolderConjugate (pCrit d) (qCrit d) := by
  have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  rw [Real.holderConjugate_iff]
  refine ⟨(pCrit_bounds_hd hd).1, ?_⟩
  unfold pCrit qCrit
  have hd0 : (d : ℝ) ≠ 0 := by linarith
  have h1 : (d : ℝ) + 1 ≠ 0 := by linarith
  have h2 : (d : ℝ) - 1 ≠ 0 := by linarith
  field_simp [hd0, h1, h2]
  ring

private lemma pCrit_sub_one_mul_qCrit_hd {d : ℕ} (hd : 3 ≤ d) :
    (pCrit d - 1) * qCrit d = pCrit d := by
  have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  unfold pCrit qCrit
  have h1 : (d : ℝ) + 1 ≠ 0 := by linarith
  have h2 : (d : ℝ) - 1 ≠ 0 := by linarith
  field_simp [h1, h2]
  ring

private def scaleParamEquivD (d : ℕ) (c : ℝ) (hc : c ≠ 0) : Param d ≃L[ℝ] Param d :=
  ContinuousLinearEquiv.equivOfInverse
    (c • ContinuousLinearMap.id ℝ (Param d))
    (c⁻¹ • ContinuousLinearMap.id ℝ (Param d))
    (fun P => by change c⁻¹ • (c • P) = P; rw [smul_smul, inv_mul_cancel₀ hc, one_smul])
    (fun P => by change c • (c⁻¹ • P) = P; rw [smul_smul, mul_inv_cancel₀ hc, one_smul])

private def schwartzShiftD {d : ℕ} (P₀ : Param d) (f : SchwartzMap (Param d) ℂ) :
    SchwartzMap (Param d) ℂ :=
  { toFun := fun P => f (P - P₀)
    smooth' := f.smooth'.comp (contDiff_id.sub contDiff_const)
    decay' := fun k n => by
      obtain ⟨Ck, hCk⟩ := f.decay' k n
      obtain ⟨C0, hC0⟩ := f.decay' 0 n
      let M : ℝ := (2 : ℝ) ^ k * (max 0 Ck + ‖P₀‖ ^ k * max 0 C0)
      refine ⟨M, fun P => ?_⟩
      have hderiv : iteratedFDeriv ℝ n (fun Q : Param d => f (Q - P₀)) P =
          iteratedFDeriv ℝ n (f : Param d → ℂ) (P - P₀) :=
        iteratedFDeriv_comp_sub n P₀ P
      rw [hderiv]
      have htri : ‖P‖ ≤ ‖P - P₀‖ + ‖P₀‖ := by
        have : P = (P - P₀) + P₀ := by abel
        calc ‖P‖ = ‖(P - P₀) + P₀‖ := by rw [← this]
          _ ≤ ‖P - P₀‖ + ‖P₀‖ := norm_add_le _ _
      have hpow : ‖P‖ ^ k ≤ (2 : ℝ) ^ k * (‖P - P₀‖ ^ k + ‖P₀‖ ^ k) := by
        have h1 : ‖P‖ ^ k ≤ (‖P - P₀‖ + ‖P₀‖) ^ k := pow_le_pow_left₀ (norm_nonneg _) htri k
        have h2 : (‖P - P₀‖ + ‖P₀‖) ^ k ≤ (2 * max ‖P - P₀‖ ‖P₀‖) ^ k :=
          pow_le_pow_left₀ (by positivity) (by
            have := le_max_left ‖P - P₀‖ ‖P₀‖
            have := le_max_right ‖P - P₀‖ ‖P₀‖
            linarith) k
        have h3 : (max ‖P - P₀‖ ‖P₀‖) ^ k ≤ ‖P - P₀‖ ^ k + ‖P₀‖ ^ k := by
          rcases le_total ‖P - P₀‖ ‖P₀‖ with hle | hle
          · rw [max_eq_right hle]; linarith [pow_nonneg (norm_nonneg (P - P₀)) k]
          · rw [max_eq_left hle]; linarith [pow_nonneg (norm_nonneg P₀) k]
        rw [mul_pow] at h2
        exact h1.trans (h2.trans (mul_le_mul_of_nonneg_left h3 (by positivity)))
      have hk_bd : ‖P - P₀‖ ^ k * ‖iteratedFDeriv ℝ n (f : Param d → ℂ) (P - P₀)‖ ≤ max 0 Ck :=
        (hCk (P - P₀)).trans (le_max_right _ _)
      have h0_bd : ‖iteratedFDeriv ℝ n (f : Param d → ℂ) (P - P₀)‖ ≤ max 0 C0 := by
        have h := hC0 (P - P₀); rw [pow_zero, one_mul] at h
        exact h.trans (le_max_right _ _)
      calc
        ‖P‖ ^ k * ‖iteratedFDeriv ℝ n (f : Param d → ℂ) (P - P₀)‖ ≤
            ((2 : ℝ) ^ k * (‖P - P₀‖ ^ k + ‖P₀‖ ^ k)) *
              ‖iteratedFDeriv ℝ n (f : Param d → ℂ) (P - P₀)‖ :=
          mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
        _ = (2 : ℝ) ^ k * (‖P - P₀‖ ^ k * ‖iteratedFDeriv ℝ n (f : Param d → ℂ) (P - P₀)‖ +
              ‖P₀‖ ^ k * ‖iteratedFDeriv ℝ n (f : Param d → ℂ) (P - P₀)‖) := by ring
        _ ≤ (2 : ℝ) ^ k * (max 0 Ck + ‖P₀‖ ^ k * max 0 C0) := by
          refine mul_le_mul_of_nonneg_left (add_le_add hk_bd ?_) (by positivity)
          exact mul_le_mul_of_nonneg_left h0_bd (pow_nonneg (norm_nonneg _) k) }

private def schwartzWindowScaledD {d : ℕ} (Z : ℝ) (hZ : 0 < Z) (P₀ : Param d)
    (w : SchwartzMap (Param d) ℂ) : SchwartzMap (Param d) ℂ :=
  schwartzShiftD P₀ (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (scaleParamEquivD d (1 / Z) (one_div_ne_zero hZ.ne')) w)

private lemma schwartzWindowScaledD_apply {d : ℕ} (Z : ℝ) (hZ : 0 < Z) (P₀ : Param d)
    (w : SchwartzMap (Param d) ℂ) (P : Param d) :
    schwartzWindowScaledD Z hZ P₀ w P = w ((1 / Z) • (P - P₀)) := rfl

private lemma fourierD_windowScaled_supp {d : ℕ} {Z δ : ℝ} (hZ : 0 < Z) (P₀ : Param d)
    (w : SchwartzMap (Param d) ℂ)
    (hw : ∀ ξ : Space d, ∀ τ : ℝ, fourierD (fun Q => w Q) ξ τ ≠ 0 → ‖ξ‖ ≤ δ ∧ |τ| ≤ δ)
    (ξ : Space d) (τ : ℝ)
    (hne : fourierD (fun P => schwartzWindowScaledD Z hZ P₀ w P) ξ τ ≠ 0) :
    ‖ξ‖ ≤ δ / Z ∧ |τ| ≤ δ / Z := by
  have hmp_shift : MeasurePreserving (fun Q : Param d => Q + P₀) volume volume := by
    rw [Measure.volume_eq_prod]
    exact (measurePreserving_add_right volume P₀.1).prod (measurePreserving_add_right volume P₀.2)
  have h1 : fourierD (fun P => schwartzWindowScaledD Z hZ P₀ w P) ξ τ =
      ePhase (-(inner ℝ P₀.1 ξ + P₀.2 * τ)) *
        ∫ Q : Param d, w ((1 / Z) • Q) * ePhase (-(inner ℝ Q.1 ξ + Q.2 * τ)) := by
    unfold fourierD
    have hcomp := (hmp_shift.integral_comp (Homeomorph.addRight P₀).toMeasurableEquiv.measurableEmbedding
      (fun P : Param d => schwartzWindowScaledD Z hZ P₀ w P * ePhase (-(inner ℝ P.1 ξ + P.2 * τ)))).symm
    rw [hcomp, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun Q => ?_)
    dsimp only
    rw [schwartzWindowScaledD_apply, add_sub_cancel_right]
    have hph : ePhase (-(inner ℝ (Q + P₀).1 ξ + (Q + P₀).2 * τ)) =
        ePhase (-(inner ℝ P₀.1 ξ + P₀.2 * τ)) * ePhase (-(inner ℝ Q.1 ξ + Q.2 * τ)) := by
      rw [← ePhase_add']
      congr 1
      change -(inner ℝ (Q.1 + P₀.1) ξ + (Q.2 + P₀.2) * τ) = _
      rw [inner_add_left]; ring
    rw [hph]; ring
  obtain ⟨c, hc_pos, hscale⟩ := integral_comp_linearEquiv_paramD
    (scaleParamEquivD d (1 / Z) (one_div_ne_zero hZ.ne'))
    (fun U : Param d => w U * ePhase (-(inner ℝ U.1 (Z • ξ) + U.2 * (Z * τ))))
  have h2 : (∫ Q : Param d, w ((1 / Z) • Q) * ePhase (-(inner ℝ Q.1 ξ + Q.2 * τ))) =
      (c : ℂ) * fourierD (fun U => w U) (Z • ξ) (Z * τ) := by
    refine Eq.trans ?_ hscale
    refine integral_congr_ae (Eventually.of_forall fun Q => ?_)
    change w ((1 / Z) • Q) * ePhase (-(inner ℝ Q.1 ξ + Q.2 * τ)) =
      w ((1 / Z) • Q) * ePhase (-(inner ℝ ((1 / Z) • Q.1) (Z • ξ) + ((1 / Z) * Q.2) * (Z * τ)))
    congr 2; congr 1
    rw [real_inner_smul_left, real_inner_smul_right]
    field_simp [hZ.ne']
  rw [h1, h2] at hne
  have hne_w : fourierD (fun U => w U) (Z • ξ) (Z * τ) ≠ 0 :=
    right_ne_zero_of_mul (right_ne_zero_of_mul hne)
  obtain ⟨hξZ, hτZ⟩ := hw (Z • ξ) (Z * τ) hne_w
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hZ] at hξZ
  rw [abs_mul, abs_of_pos hZ] at hτZ
  exact ⟨(le_div_iff₀' hZ).mpr hξZ, (le_div_iff₀' hZ).mpr hτZ⟩

private lemma fourierD_star_comp_chartL_supp {d : ℕ} {D δ : ℝ} (hD : 0 < D) (hδ : 0 < δ)
    {θ : Space d} (hθ : θ ∈ unitSphere d) (Γ : SchwartzMap (Param d) ℂ)
    (hΓ : ∀ ξ : Space d, ∀ τ : ℝ, fourierD (fun w => Γ w) ξ τ ≠ 0 → ‖ξ‖ ≤ δ ∧ |τ| ≤ δ) :
    let b : SchwartzMap (Param d) ℂ :=
      schwartzConj (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (chartL_equiv hD.ne' hθ) Γ)
    (∀ P, b P = star (Γ (chartL' D θ P))) ∧
    (∀ ξ : Space d, ∀ τ : ℝ, fourierD (fun P => b P) ξ τ ≠ 0 →
      ∃ (s_l a_l : ℝ) (v_l : Space d),
        inner ℝ v_l θ = 0 ∧ |s_l| ≤ δ ∧ ‖v_l‖ ≤ δ ∧ |a_l| ≤ δ ∧
        ξ = s_l • θ + (1 / D) • v_l + (a_l / D ^ 2) • θ ∧ τ = s_l) := by
  intro b
  have hb_eq : ∀ P, b P = star (Γ (chartL' D θ P)) := fun P => by
    change star (Γ (chartL_clm D θ P)) = _
    rw [chartL_clm_apply]
  refine ⟨hb_eq, ?_⟩
  intro ξ τ hne
  set ξ_L : Space d := (chartL_adj_inv D θ ξ τ).1
  set τ_L : ℝ := (chartL_adj_inv D θ ξ τ).2
  have hadj : chartL_adj D θ ξ_L τ_L = (ξ, τ) := chartL_adj_inv_right hD.ne' hθ ξ τ
  have hξ_eq : (chartL_adj D θ ξ_L τ_L).1 = ξ := congrArg Prod.fst hadj
  have hτ_eq : (chartL_adj D θ ξ_L τ_L).2 = τ := congrArg Prod.snd hadj
  obtain ⟨c, hc_pos, hcov⟩ := integral_comp_linearEquiv_paramD (chartL_equiv hD.ne' hθ)
    (fun w : Param d => star (Γ w) * ePhase (-(inner ℝ w.1 ξ_L + w.2 * τ_L)))
  have hft_eq : fourierD (fun P => b P) ξ τ = (c : ℂ) * star (fourierD (fun w => Γ w) (-ξ_L) (-τ_L)) := by
    have h1 : fourierD (fun P => b P) ξ τ =
        ∫ P : Param d, star (Γ (chartL' D θ P)) *
          ePhase (-(inner ℝ (chartL' D θ P).1 ξ_L + (chartL' D θ P).2 * τ_L)) := by
      unfold fourierD
      refine integral_congr_ae (Eventually.of_forall fun P => ?_)
      dsimp only
      rw [hb_eq P, ← hξ_eq, ← hτ_eq, ← chartL_adj_eq D hθ P ξ_L τ_L]
    have h2 : (∫ P : Param d, star (Γ (chartL' D θ P)) *
          ePhase (-(inner ℝ (chartL' D θ P).1 ξ_L + (chartL' D θ P).2 * τ_L))) =
        (c : ℂ) * ∫ w : Param d, star (Γ w) * ePhase (-(inner ℝ w.1 ξ_L + w.2 * τ_L)) := by
      refine Eq.trans ?_ hcov
      refine integral_congr_ae (Eventually.of_forall fun P => ?_)
      dsimp only
      change star (Γ (chartL' D θ P)) * ePhase (-(inner ℝ (chartL' D θ P).1 ξ_L + (chartL' D θ P).2 * τ_L)) =
        star (Γ (chartL_clm D θ P)) * ePhase (-(inner ℝ (chartL_clm D θ P).1 ξ_L + (chartL_clm D θ P).2 * τ_L))
      rw [chartL_clm_apply]
    have h3 : (∫ w : Param d, star (Γ w) * ePhase (-(inner ℝ w.1 ξ_L + w.2 * τ_L))) =
        star (fourierD (fun w => Γ w) (-ξ_L) (-τ_L)) := by
      unfold fourierD
      have hint : Integrable (fun w : Param d => Γ w * ePhase (-(inner ℝ w.1 (-ξ_L) + w.2 * (-τ_L)))) volume := by
        refine (schwartz_paramD_integrable Γ).norm.mono' ?_ (Eventually.of_forall fun w => ?_)
        · exact (Γ.continuous.mul (continuous_ePhase'.comp
            (((continuous_fst.inner continuous_const).add (continuous_snd.mul continuous_const)).neg))).aestronglyMeasurable
        · rw [norm_mul, norm_ePhase', mul_one]
      have hconj := Complex.conjCLE.toContinuousLinearMap.integral_comp_comm hint
      have heq : (fun w : Param d => star (Γ w) * ePhase (-(inner ℝ w.1 ξ_L + w.2 * τ_L))) =
          fun w => Complex.conjCLE.toContinuousLinearMap (Γ w * ePhase (-(inner ℝ w.1 (-ξ_L) + w.2 * (-τ_L)))) := by
        funext w
        change star (Γ w) * ePhase (-(inner ℝ w.1 ξ_L + w.2 * τ_L)) =
          star (Γ w * ePhase (-(inner ℝ w.1 (-ξ_L) + w.2 * (-τ_L))))
        rw [star_mul', ← ePhase_neg', inner_neg_right]
        congr 2; ring
      rw [heq, hconj]; rfl
    rw [h1, h2, h3]
  rw [hft_eq] at hne
  have hne_Γ : fourierD (fun w => Γ w) (-ξ_L) (-τ_L) ≠ 0 := by
    intro h0; apply hne; rw [h0, star_zero, mul_zero]
  obtain ⟨hξL, hτL⟩ := hΓ (-ξ_L) (-τ_L) hne_Γ
  rw [norm_neg] at hξL
  rw [abs_neg] at hτL
  have hθ_norm : ‖θ‖ = 1 := by rwa [unitSphere, mem_sphere_zero_iff_norm] at hθ
  have horth_le : ‖orthProj θ ξ_L‖ ≤ ‖ξ_L‖ := by
    have hpyth : ‖ξ_L‖ ^ 2 = ‖orthProj θ ξ_L‖ ^ 2 + (inner ℝ ξ_L θ) ^ 2 := by
      have hdecomp : ξ_L = orthProj θ ξ_L + (inner ℝ ξ_L θ) • θ := by
        unfold orthProj; abel
      conv_lhs => rw [hdecomp]
      rw [norm_add_sq_real, real_inner_smul_right, inner_orthProj_self' hθ, mul_zero,
        norm_smul, Real.norm_eq_abs, hθ_norm, mul_one, sq_abs]
      ring
    nlinarith [norm_nonneg (orthProj θ ξ_L), norm_nonneg ξ_L, sq_nonneg (inner ℝ ξ_L θ)]
  have ha_le : |inner ℝ ξ_L θ| ≤ ‖ξ_L‖ := by
    calc |inner ℝ ξ_L θ| ≤ ‖ξ_L‖ * ‖θ‖ := abs_real_inner_le_norm _ _
      _ = ‖ξ_L‖ := by rw [hθ_norm, mul_one]
  refine ⟨τ_L, inner ℝ ξ_L θ, orthProj θ ξ_L, inner_orthProj_self' hθ ξ_L,
    hτL, horth_le.trans hξL, ha_le.trans hξL, ?_, hτ_eq.symm⟩
  rw [← hξ_eq]
  dsimp only [chartL_adj]
  congr 1; congr 1; ring

private def schwartzMulD {d : ℕ} (f g : SchwartzMap (Param d) ℂ) : SchwartzMap (Param d) ℂ :=
  SchwartzMap.smulLeftCLM ℂ (fun z => f z) g

private lemma schwartzMulD_apply {d : ℕ} (f g : SchwartzMap (Param d) ℂ) (z : Param d) :
    schwartzMulD f g z = f z * g z := by
  have h := SchwartzMap.smulLeftCLM_apply (F := ℂ) f.hasTemperateGrowth g
  exact congrFun h z

private def schwartzProdListD {d : ℕ} : ∀ {m : ℕ},
    SchwartzMap (Param d) ℂ → (Fin m → SchwartzMap (Param d) ℂ) → SchwartzMap (Param d) ℂ
  | 0, Ψ₀, _ => Ψ₀
  | _ + 1, Ψ₀, f => schwartzMulD (f 0) (schwartzProdListD Ψ₀ (fun r => f r.succ))

private lemma schwartzProdListD_apply {d m : ℕ} (Ψ₀ : SchwartzMap (Param d) ℂ)
    (f : Fin m → SchwartzMap (Param d) ℂ) (P : Param d) :
    schwartzProdListD Ψ₀ f P = Ψ₀ P * ∏ r : Fin m, f r P := by
  induction m with
  | zero => simp [schwartzProdListD]
  | succ m ih =>
    simp only [schwartzProdListD, schwartzMulD_apply, ih, Fin.prod_univ_succ]
    ring

private lemma fourierD_schwartzProdList_supp {d m : ℕ} (Ψ₀ : SchwartzMap (Param d) ℂ)
    (f : Fin m → SchwartzMap (Param d) ℂ) (ξ : Space d) (τ : ℝ)
    (hne : fourierD (fun P => schwartzProdListD Ψ₀ f P) ξ τ ≠ 0) :
    ∃ (ξ₀ : Space d) (τ₀ : ℝ) (ξ_f : Fin m → Space d) (τ_f : Fin m → ℝ),
      fourierD (fun P => Ψ₀ P) ξ₀ τ₀ ≠ 0 ∧
      (∀ r : Fin m, fourierD (fun P => f r P) (ξ_f r) (τ_f r) ≠ 0) ∧
      ξ = ξ₀ + ∑ r : Fin m, ξ_f r ∧ τ = τ₀ + ∑ r : Fin m, τ_f r := by
  induction m generalizing ξ τ with
  | zero =>
    refine ⟨ξ, τ, Fin.elim0, Fin.elim0, hne, fun r => Fin.elim0 r, by simp, by simp⟩
  | succ m ih =>
    have hmul_ne : fourierD (fun P => f 0 P * schwartzProdListD Ψ₀ (fun r => f r.succ) P) ξ τ ≠ 0 := by
      simpa [schwartzProdListD, schwartzMulD_apply] using hne
    obtain ⟨ξ₁, τ₁, ξ₂, τ₂, h1, h2, hξ, hτ⟩ := fourierD_mul_supp (f 0)
      (schwartzProdListD Ψ₀ (fun r => f r.succ)) ξ τ hmul_ne
    obtain ⟨ξ₀, τ₀, ξ_t, τ_t, h0, ht, hξ2, hτ2⟩ := ih (fun r => f r.succ) ξ₂ τ₂ h2
    refine ⟨ξ₀, τ₀, Fin.cons ξ₁ ξ_t, Fin.cons τ₁ τ_t, h0, ?_, ?_, ?_⟩
    · intro r; refine Fin.cases ?_ ?_ r
      · simpa using h1
      · intro r'; simpa using ht r'
    · rw [Fin.sum_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]
      rw [hξ, hξ2]; abel
    · rw [Fin.sum_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]
      rw [hτ, hτ2]; ring

private lemma vec_weighted_localEphi_d (d : ℕ) (hd : 3 ≤ d)
    (hEphi : LocalEphiProp d)
    (φ₁ : SchwartzMap ℝ ℂ)
    (hφ_supp : HasCompactSupport (fun ρ : ℝ => ∫ t : ℝ, φ₁ t * ePhase (-(t * ρ))))
    (hφ_zero : (0 : ℝ) ∉ tsupport (fun ρ : ℝ => ∫ t : ℝ, φ₁ t * ePhase (-(t * ρ))))
    (w : SchwartzMap (Param d) ℂ) :
    ∃ C_vE : ℝ, 1 ≤ C_vE ∧
      ∀ (Z : ℝ) (P₀ : Param d), 2 ≤ Z →
        ∀ {ι : Type*} [Fintype ι] [DecidableEq ι]
          (lam : ι → Space d → ℝ),
          (∀ α : ι, Continuous (lam α)) →
          (∀ u ∈ unitSphere d, ∑ α : ι, (lam α u) ^ 2 ≤ 1) →
          ∀ (g : Metric.sphere (0 : Space d) 1 × ℝ → ℂ),
            AEStronglyMeasurable g (sphereProdMeasD d) →
            Integrable g (sphereProdMeasD d) →
            eLpNorm
                (fun P : Param d => Real.sqrt (∑ α : ι,
                  ‖w ((1 / Z) • (P - P₀)) *
                    dualExtOp (fun t => φ₁ t) (fun z => g z * (lam α (z.1 : Space d) : ℂ)) P‖ ^ 2))
                (ENNReal.ofReal (qCrit d)) volume ≤
              ENNReal.ofReal (C_vE * lLog Z ^ (2 / qCrit d)) *
                eLpNorm g (ENNReal.ofReal (qCrit d)) (sphereProdMeasD d) := by
  have hqb := qCrit_bounds hd
  set q : ℝ := qCrit d
  have hq2 : 2 < q := hqb.1
  have hq3 : q ≤ 3 := hqb.2
  have hq0 : 0 < q := by linarith
  have hq4 : q < 4 := by linarith
  obtain ⟨C_wE, hCwE_ge1, hwE⟩ := weighted_localEphi_d d hd hEphi φ₁ hφ_supp hφ_zero w
  let C_vE : ℝ := max 1 (3 ^ (1 / (4 : ℝ)) * C_wE)
  refine ⟨C_vE, le_max_left _ _, ?_⟩
  intro Z P₀ hZ ι _ _ lam hlam_cont hlam_sum g hg_meas hg_int
  have hq_ne0 : ENNReal.ofReal q ≠ 0 := by rw [ne_eq, ENNReal.ofReal_eq_zero]; linarith
  have hq_netop : ENNReal.ofReal q ≠ ⊤ := ENNReal.ofReal_ne_top
  have hN_pos : (0 : ℝ) < (Fintype.card (ι → Bool) : ℝ) := by
    have : 0 < Fintype.card (ι → Bool) := Fintype.card_pos; exact_mod_cast this
  have hlam_bd : ∀ α : ι, ∀ u : Metric.sphere (0 : Space d) 1, |lam α (u : Space d)| ≤ 1 := by
    intro α u
    have hsum := hlam_sum (u : Space d) u.2
    have hle : (lam α (u : Space d)) ^ 2 ≤ 1 :=
      (Finset.single_le_sum (fun β _ => sq_nonneg (lam β (u : Space d))) (Finset.mem_univ α)).trans hsum
    nlinarith [sq_abs (lam α (u : Space d)), abs_nonneg (lam α (u : Space d))]
  let g_α : ι → Metric.sphere (0 : Space d) 1 × ℝ → ℂ :=
    fun α z => g z * (lam α (z.1 : Space d) : ℂ)
  have hgα_meas : ∀ α, AEStronglyMeasurable (g_α α) (sphereProdMeasD d) := fun α =>
    hg_meas.mul (Complex.continuous_ofReal.comp ((hlam_cont α).comp
      (continuous_subtypeVal.comp continuous_fst))).aestronglyMeasurable
  have hgα_int : ∀ α, Integrable (g_α α) (sphereProdMeasD d) := fun α => by
    refine hg_int.norm.mono' (hgα_meas α) (Eventually.of_forall fun z => ?_)
    dsimp only [g_α]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (norm_nonneg _) (hlam_bd α z.1)
  have hEα_cont : ∀ α, Continuous (dualExtOp (fun t => φ₁ t) (g_α α)) := fun α =>
    (dualExtOp_hasTemperateGrowth φ₁ (g_α α) (hgα_meas α) (hgα_int α)).1.continuous
  let G_ε : (ι → Bool) → Metric.sphere (0 : Space d) 1 × ℝ → ℂ :=
    fun ε z => ∑ α : ι, ((radSign (ε α) : ℝ) : ℂ) * g_α α z
  have hGε_meas : ∀ ε, AEStronglyMeasurable (G_ε ε) (sphereProdMeasD d) := fun ε =>
    Finset.aestronglyMeasurable_fun_sum Finset.univ fun α _ => (hgα_meas α).const_mul _
  have hGε_int : ∀ ε, Integrable (G_ε ε) (sphereProdMeasD d) := fun ε =>
    integrable_finsetSum Finset.univ fun α _ => (hgα_int α).const_mul _
  have hEG_cont : ∀ ε, Continuous (dualExtOp (fun t => φ₁ t) (G_ε ε)) := fun ε =>
    (dualExtOp_hasTemperateGrowth φ₁ (G_ε ε) (hGε_meas ε) (hGε_int ε)).1.continuous
  have hE_lin : ∀ ε P, dualExtOp (fun t => φ₁ t) (G_ε ε) P =
      ∑ α : ι, ((radSign (ε α) : ℝ) : ℂ) * dualExtOp (fun t => φ₁ t) (g_α α) P := by
    intro ε P
    obtain ⟨B₀, hB₀⟩ := φ₁.decay' 0 0
    have hφ_bd : ∀ s : ℝ, ‖φ₁ s‖ ≤ max 0 B₀ := fun s => by
      have h1 := hB₀ s; rw [pow_zero, one_mul, norm_iteratedFDeriv_zero] at h1
      exact h1.trans (le_max_right _ _)
    have hdual_prod : ∀ h : Metric.sphere (0 : Space d) 1 × ℝ → ℂ,
        AEStronglyMeasurable h (sphereProdMeasD d) → Integrable h (sphereProdMeasD d) →
        dualExtOp (fun t => φ₁ t) h P =
          ∫ z, φ₁ (piProj (z.1 : Space d) P - z.2) * h z ∂(sphereProdMeasD d) := by
      intro h hm hi
      unfold dualExtOp sphereProdMeasD
      have hint : Integrable (fun z : Metric.sphere (0 : Space d) 1 × ℝ =>
          φ₁ (piProj (z.1 : Space d) P - z.2) * h z) (sphereProdMeasD d) := by
        refine (hi.norm.const_mul (max 0 B₀)).mono' ?_ (Eventually.of_forall fun z => ?_)
        · have hc : Continuous (fun z : Metric.sphere (0 : Space d) 1 × ℝ =>
              φ₁ (piProj (z.1 : Space d) P - z.2)) :=
            φ₁.continuous.comp ((continuous_const.add (continuous_const.inner
              (continuous_subtypeVal.comp continuous_fst))).sub continuous_snd)
          exact hc.aestronglyMeasurable.mul hm
        · rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hφ_bd _) (norm_nonneg _)
      exact (integral_prod _ hint).symm
    rw [hdual_prod (G_ε ε) (hGε_meas ε) (hGε_int ε)]
    have hsum_eq : (fun z : Metric.sphere (0 : Space d) 1 × ℝ =>
          φ₁ (piProj (z.1 : Space d) P - z.2) * G_ε ε z) =
        fun z => ∑ α : ι, ((radSign (ε α) : ℝ) : ℂ) * (φ₁ (piProj (z.1 : Space d) P - z.2) * g_α α z) := by
      funext z; dsimp only [G_ε]; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun α _ => by ring
    rw [hsum_eq, integral_finsetSum]
    · refine Finset.sum_congr rfl fun α _ => ?_
      rw [integral_const_mul, hdual_prod (g_α α) (hgα_meas α) (hgα_int α)]
    · intro α _
      refine ((hgα_int α).norm.const_mul (max 0 B₀)).mono' ?_ (Eventually.of_forall fun z => ?_)
      · have hc : Continuous (fun z : Metric.sphere (0 : Space d) 1 × ℝ =>
            φ₁ (piProj (z.1 : Space d) P - z.2)) :=
          φ₁.continuous.comp ((continuous_const.add (continuous_const.inner
            (continuous_subtypeVal.comp continuous_fst))).sub continuous_snd)
        exact (hc.aestronglyMeasurable.mul (hgα_meas α)).const_mul _
      · rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have hrad1 : |radSign (ε α)| = 1 := by cases ε α <;> norm_num [radSign]
        rw [hrad1, one_mul]
        exact mul_le_mul_of_nonneg_right (hφ_bd _) (norm_nonneg _)
  let K : ℝ := C_wE * lLog Z ^ (2 / q)
  have hlZ1 : 1 ≤ lLog Z := by
    unfold lLog; linarith [Real.log_nonneg (show (1 : ℝ) ≤ 2 + Z by linarith)]
  have hK_nn : 0 ≤ K := by positivity
  have hpow_ε : ∀ ε : ι → Bool,
      ∫⁻ P : Param d, ENNReal.ofReal (‖w ((1 / Z) • (P - P₀)) * dualExtOp (fun t => φ₁ t) (G_ε ε) P‖ ^ q) ≤
        ENNReal.ofReal (K ^ q) *
          ∫⁻ z, ENNReal.ofReal (‖G_ε ε z‖ ^ q) ∂(sphereProdMeasD d) := by
    intro ε
    have hb := hwE Z P₀ (G_ε ε) hZ (hGε_meas ε) (hEG_cont ε).aestronglyMeasurable
    have hcontL : Continuous (fun P : Param d => w ((1 / Z) • (P - P₀)) * dualExtOp (fun t => φ₁ t) (G_ε ε) P) :=
      (w.continuous.comp ((continuous_id.sub continuous_const).const_smul (1 / Z))).mul (hEG_cont ε)
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq_ne0 hq_netop hcontL.aestronglyMeasurable,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hq_ne0 hq_netop (hGε_meas ε),
      ENNReal.toReal_ofReal hq0.le] at hb
    have hpow := ENNReal.rpow_le_rpow hb hq0.le
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne', ENNReal.rpow_one,
      ENNReal.mul_rpow_of_nonneg _ _ hq0.le,
      ← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne', ENNReal.rpow_one,
      ENNReal.ofReal_rpow_of_nonneg hK_nn hq0.le] at hpow
    have hL : (∫⁻ P : Param d, ‖w ((1 / Z) • (P - P₀)) * dualExtOp (fun t => φ₁ t) (G_ε ε) P‖ₑ ^ q) =
        ∫⁻ P : Param d, ENNReal.ofReal (‖w ((1 / Z) • (P - P₀)) * dualExtOp (fun t => φ₁ t) (G_ε ε) P‖ ^ q) := by
      refine lintegral_congr fun P => ?_
      rw [← ofReal_norm_eq_eNorm', ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq0.le]
    have hR : (∫⁻ z, ‖G_ε ε z‖ₑ ^ q ∂(sphereProdMeasD d)) =
        ∫⁻ z, ENNReal.ofReal (‖G_ε ε z‖ ^ q) ∂(sphereProdMeasD d) := by
      refine lintegral_congr fun z => ?_
      rw [← ofReal_norm_eq_eNorm', ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq0.le]
    rwa [hL, hR] at hpow
  have hL_meas : ∀ ε, Measurable (fun P : Param d =>
      ENNReal.ofReal (‖w ((1 / Z) • (P - P₀)) * dualExtOp (fun t => φ₁ t) (G_ε ε) P‖ ^ q)) := fun ε =>
    ENNReal.continuous_ofReal.measurable.comp
      ((((w.continuous.comp ((continuous_id.sub continuous_const).const_smul (1 / Z))).mul
        (hEG_cont ε)).norm.rpow_const (fun _ => Or.inr hq0.le)).measurable)
  have hR_aem : ∀ ε, AEMeasurable (fun z => ENNReal.ofReal (‖G_ε ε z‖ ^ q)) (sphereProdMeasD d) := fun ε =>
    ENNReal.continuous_ofReal.measurable.comp_aemeasurable
      (((hGε_meas ε).norm.aemeasurable).pow_const q)
  have havg_ineq :
      ∫⁻ P : Param d, ENNReal.ofReal (radAvg fun ε =>
          ‖w ((1 / Z) • (P - P₀)) * dualExtOp (fun t => φ₁ t) (G_ε ε) P‖ ^ q) ≤
        ENNReal.ofReal (K ^ q) *
          ∫⁻ z, ENNReal.ofReal (radAvg fun ε => ‖G_ε ε z‖ ^ q) ∂(sphereProdMeasD d) := by
    have hL_eq : (∫⁻ P : Param d, ENNReal.ofReal (radAvg fun ε =>
          ‖w ((1 / Z) • (P - P₀)) * dualExtOp (fun t => φ₁ t) (G_ε ε) P‖ ^ q)) =
        ENNReal.ofReal ((Fintype.card (ι → Bool) : ℝ)⁻¹) *
          ∑ ε : ι → Bool, ∫⁻ P : Param d, ENNReal.ofReal
            (‖w ((1 / Z) • (P - P₀)) * dualExtOp (fun t => φ₁ t) (G_ε ε) P‖ ^ q) := by
      rw [← lintegral_finsetSum _ (fun ε _ => hL_meas ε),
        ← lintegral_const_mul _ (Finset.measurable_sum _ fun ε _ => hL_meas ε)]
      refine lintegral_congr fun P => ?_
      unfold radAvg
      rw [ENNReal.ofReal_mul (inv_nonneg.mpr hN_pos.le),
        ENNReal.ofReal_sum_of_nonneg (fun ε _ => Real.rpow_nonneg (norm_nonneg _) _)]
    have hR_eq : (∫⁻ z, ENNReal.ofReal (radAvg fun ε => ‖G_ε ε z‖ ^ q) ∂(sphereProdMeasD d)) =
        ENNReal.ofReal ((Fintype.card (ι → Bool) : ℝ)⁻¹) *
          ∑ ε : ι → Bool, ∫⁻ z, ENNReal.ofReal (‖G_ε ε z‖ ^ q) ∂(sphereProdMeasD d) := by
      rw [← lintegral_finsetSum' _ (fun ε _ => hR_aem ε),
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr fun z => ?_
      unfold radAvg
      rw [ENNReal.ofReal_mul (inv_nonneg.mpr hN_pos.le),
        ENNReal.ofReal_sum_of_nonneg (fun ε _ => Real.rpow_nonneg (norm_nonneg _) _)]
    rw [hL_eq, hR_eq, mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun ε _ => hpow_ε ε
  have hcomb :
      ∫⁻ P : Param d, ENNReal.ofReal ((∑ α : ι, ‖w ((1 / Z) • (P - P₀)) *
          dualExtOp (fun t => φ₁ t) (g_α α) P‖ ^ 2) ^ (q / 2 : ℝ)) ≤
        ENNReal.ofReal (K ^ q * (3 : ℝ) ^ (q / 4)) * ∫⁻ z, ‖g z‖ₑ ^ q ∂(sphereProdMeasD d) := by
    calc
      ∫⁻ P : Param d, ENNReal.ofReal ((∑ α : ι, ‖w ((1 / Z) • (P - P₀)) *
            dualExtOp (fun t => φ₁ t) (g_α α) P‖ ^ 2) ^ (q / 2 : ℝ)) ≤
          ∫⁻ P : Param d, ENNReal.ofReal (radAvg fun ε =>
            ‖w ((1 / Z) • (P - P₀)) * dualExtOp (fun t => φ₁ t) (G_ε ε) P‖ ^ q) := by
        refine lintegral_mono fun P => ENNReal.ofReal_le_ofReal ?_
        have hswap : ∀ ε, w ((1 / Z) • (P - P₀)) * dualExtOp (fun t => φ₁ t) (G_ε ε) P =
            ∑ α : ι, ((radSign (ε α) : ℝ) : ℂ) * (w ((1 / Z) • (P - P₀)) *
              dualExtOp (fun t => φ₁ t) (g_α α) P) := by
          intro ε; rw [hE_lin ε P, Finset.mul_sum]
          exact Finset.sum_congr rfl fun α _ => by ring
        simp_rw [hswap]
        exact khintchine_Lq_lower
          (fun α => w ((1 / Z) • (P - P₀)) * dualExtOp (fun t => φ₁ t) (g_α α) P) hq2
      _ ≤ ENNReal.ofReal (K ^ q) *
            ∫⁻ z, ENNReal.ofReal (radAvg fun ε => ‖G_ε ε z‖ ^ q) ∂(sphereProdMeasD d) := havg_ineq
      _ ≤ ENNReal.ofReal (K ^ q) *
            ∫⁻ z, ENNReal.ofReal ((3 : ℝ) ^ (q / 4)) * ‖g z‖ₑ ^ q ∂(sphereProdMeasD d) := by
        refine mul_le_mul_of_nonneg_left (lintegral_mono fun z => ?_) (by positivity)
        have h1 : radAvg (fun ε => ‖G_ε ε z‖ ^ q) ≤
            (3 : ℝ) ^ (q / 4) * (∑ α : ι, ‖g_α α z‖ ^ 2) ^ (q / 2) :=
          khintchine_Lq_upper (fun α => g_α α z) hq0 hq4
        have h2 : ∑ α : ι, ‖g_α α z‖ ^ 2 ≤ ‖g z‖ ^ 2 := by
          have heq : ∑ α : ι, ‖g_α α z‖ ^ 2 = ‖g z‖ ^ 2 * ∑ α : ι, (lam α (z.1 : Space d)) ^ 2 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun α _ => ?_
            dsimp only [g_α]
            rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
          rw [heq]
          exact mul_le_of_le_one_right (sq_nonneg _) (hlam_sum (z.1 : Space d) z.1.2)
        have h3 : (∑ α : ι, ‖g_α α z‖ ^ 2) ^ (q / 2) ≤ ‖g z‖ ^ q := by
          calc (∑ α : ι, ‖g_α α z‖ ^ 2) ^ (q / 2) ≤ (‖g z‖ ^ 2) ^ (q / 2) :=
                Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => sq_nonneg _) h2 (by positivity)
            _ = ‖g z‖ ^ q := by
                rw [← Real.rpow_natCast ‖g z‖ 2, ← Real.rpow_mul (norm_nonneg _),
                  show ((2 : ℕ) : ℝ) * (q / 2) = q by ring]
        have h4 : ENNReal.ofReal (radAvg fun ε => ‖G_ε ε z‖ ^ q) ≤
            ENNReal.ofReal ((3 : ℝ) ^ (q / 4) * ‖g z‖ ^ q) :=
          ENNReal.ofReal_le_ofReal (h1.trans (mul_le_mul_of_nonneg_left h3 (by positivity)))
        refine h4.trans (le_of_eq ?_)
        rw [ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq0.le, ofReal_norm_eq_eNorm']
      _ = ENNReal.ofReal (K ^ q * (3 : ℝ) ^ (q / 4)) * ∫⁻ z, ‖g z‖ₑ ^ q ∂(sphereProdMeasD d) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc,
          ← ENNReal.ofReal_mul (Real.rpow_nonneg hK_nn _)]
  have hcontL' : Continuous (fun P : Param d => Real.sqrt (∑ α : ι,
      ‖w ((1 / Z) • (P - P₀)) * dualExtOp (fun t => φ₁ t) (g_α α) P‖ ^ 2)) :=
    Real.continuous_sqrt.comp (continuous_finsetSum _ fun α _ =>
      (((w.continuous.comp ((continuous_id.sub continuous_const).const_smul (1 / Z))).mul
        (hEα_cont α)).norm).pow 2)
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq_ne0 hq_netop hcontL'.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hq_ne0 hq_netop hg_meas,
    ENNReal.toReal_ofReal hq0.le]
  have hL_eq' : (∫⁻ P : Param d, ‖Real.sqrt (∑ α : ι,
        ‖w ((1 / Z) • (P - P₀)) * dualExtOp (fun t => φ₁ t) (g_α α) P‖ ^ 2)‖ₑ ^ q) =
      ∫⁻ P : Param d, ENNReal.ofReal ((∑ α : ι,
        ‖w ((1 / Z) • (P - P₀)) * dualExtOp (fun t => φ₁ t) (g_α α) P‖ ^ 2) ^ (q / 2 : ℝ)) := by
    refine lintegral_congr fun P => ?_
    have hS0 : 0 ≤ ∑ α : ι, ‖w ((1 / Z) • (P - P₀)) * dualExtOp (fun t => φ₁ t) (g_α α) P‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [← ofReal_norm_eq_eNorm', Real.norm_of_nonneg (Real.sqrt_nonneg _),
      ENNReal.ofReal_rpow_of_nonneg (Real.sqrt_nonneg _) hq0.le,
      Real.sqrt_eq_rpow, ← Real.rpow_mul hS0]
    congr 2; ring
  rw [hL_eq']
  have hroot := ENNReal.rpow_le_rpow hcomb (show 0 ≤ 1 / q by positivity)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)] at hroot
  refine hroot.trans ?_
  refine mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) (by positivity)
  rw [Real.mul_rpow (Real.rpow_nonneg hK_nn _) (by positivity),
    ← Real.rpow_mul hK_nn, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3),
    mul_one_div_cancel hq0.ne', Real.rpow_one,
    show (q / 4) * (1 / q) = 1 / 4 by field_simp [hq0.ne']]
  dsimp only [K, C_vE]
  have hle : 3 ^ (1 / (4 : ℝ)) * C_wE ≤ max 1 (3 ^ (1 / (4 : ℝ)) * C_wE) := le_max_right _ _
  calc
    C_wE * lLog Z ^ (2 / q) * 3 ^ (1 / (4 : ℝ)) =
        (3 ^ (1 / (4 : ℝ)) * C_wE) * lLog Z ^ (2 / q) := by ring
    _ ≤ max 1 (3 ^ (1 / (4 : ℝ)) * C_wE) * lLog Z ^ (2 / q) :=
      mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg (le_trans zero_le_one hlZ1) _)

private lemma schwartz_split_pos_neg_d (φ : SchwartzMap ℝ ℂ)
    (hφ_supp : HasCompactSupport (fun ρ : ℝ => ∫ t : ℝ, φ t * ePhase (-(t * ρ))))
    (hφ_zero : (0 : ℝ) ∉ tsupport (fun ρ : ℝ => ∫ t : ℝ, φ t * ePhase (-(t * ρ)))) :
    ∃ (c C_b : ℝ) (φ_pos φ_neg : SchwartzMap ℝ ℂ),
      0 < c ∧ c < C_b ∧
      (∀ t : ℝ, φ t = φ_pos t + φ_neg t) ∧
      (∀ ρ : ℝ, fourier1 (fun t => φ_pos t) ρ ≠ 0 → c ≤ ρ ∧ ρ ≤ C_b) ∧
      (∀ ρ : ℝ, fourier1 (fun t => φ_neg t) ρ ≠ 0 → -C_b ≤ ρ ∧ ρ ≤ -c) := by
  have hopen : IsOpen (tsupport (fun ρ : ℝ => ∫ t : ℝ, φ t * ePhase (-(t * ρ))))ᶜ :=
    (isClosed_tsupport _).isOpen_compl
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.isOpen_iff.mp hopen 0 hφ_zero
  obtain ⟨R₀, hR₀⟩ := (hφ_supp.isCompact.isBounded).subset_closedBall (0 : ℝ)
  let c : ℝ := r₀ / 2
  let C_b : ℝ := max (R₀ + 1) (c + 1)
  have hc_pos : 0 < c := by positivity
  have hcb : c < C_b := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hvanish_small : ∀ ρ : ℝ, |ρ| < r₀ → fourier1 (fun t => φ t) ρ = 0 := by
    intro ρ hρ
    have hmem : ρ ∈ (tsupport (fun r : ℝ => ∫ t : ℝ, φ t * ePhase (-(t * r))))ᶜ :=
      hr₀_sub (by rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]; exact hρ)
    exact image_eq_zero_of_notMem_tsupport hmem
  have hvanish_big : ∀ ρ : ℝ, C_b < |ρ| → fourier1 (fun t => φ t) ρ = 0 := by
    intro ρ hρ
    by_contra hne
    have hmem : ρ ∈ tsupport (fun r : ℝ => ∫ t : ℝ, φ t * ePhase (-(t * r))) :=
      subset_tsupport _ hne
    have hle : |ρ| ≤ R₀ := by
      have := hR₀ hmem; rwa [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at this
    have : R₀ + 1 ≤ C_b := le_max_left _ _
    linarith
  let bpos : ContDiffBump ((c + C_b) / 2) :=
    ⟨(C_b - c) / 2, (C_b - c) / 2 + c / 2, by linarith, by linarith⟩
  have hft_eq : ∀ ρ : ℝ, fourier1 (fun t => φ t) ρ = (𝓕 φ : SchwartzMap ℝ ℂ) ρ := by
    intro ρ
    rw [SchwartzMap.fourier_coe, Real.fourier_eq]
    unfold fourier1
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    dsimp only
    rw [Circle.smul_def, smul_eq_mul, Real.fourierChar_apply, mul_comm, RCLike.inner_apply, conj_trivial]
    unfold ePhase; congr 1; congr 1; push_cast; ring
  let hpos_raw : ℝ → ℂ := fun ρ => (bpos ρ : ℂ) * (𝓕 φ : SchwartzMap ℝ ℂ) ρ
  let hneg_raw : ℝ → ℂ := fun ρ => (bpos (-ρ) : ℂ) * (𝓕 φ : SchwartzMap ℝ ℂ) ρ
  have hhpos_cd : ContDiff ℝ (∞ : WithTop ℕ∞) hpos_raw :=
    (Complex.ofRealLI.contDiff.comp bpos.contDiff).mul (𝓕 φ).smooth'
  have hhneg_cd : ContDiff ℝ (∞ : WithTop ℕ∞) hneg_raw :=
    (Complex.ofRealLI.contDiff.comp (bpos.contDiff.comp contDiff_neg)).mul (𝓕 φ).smooth'
  have hhpos_cs : HasCompactSupport hpos_raw :=
    (bpos.hasCompactSupport.comp_left Complex.ofReal_zero).mul_right
  have hhneg_cs : HasCompactSupport hneg_raw := by
    have h1 : HasCompactSupport (fun ρ : ℝ => bpos (-ρ)) :=
      bpos.hasCompactSupport.comp_homeomorph (Homeomorph.neg ℝ)
    exact (h1.comp_left Complex.ofReal_zero).mul_right
  let hpos : SchwartzMap ℝ ℂ := hhpos_cs.toSchwartzMap hhpos_cd
  let hneg : SchwartzMap ℝ ℂ := hhneg_cs.toSchwartzMap hhneg_cd
  let φ_pos : SchwartzMap ℝ ℂ := 𝓕⁻ hpos
  let φ_neg : SchwartzMap ℝ ℂ := 𝓕⁻ hneg
  have hsum_ft : hpos + hneg = 𝓕 φ := by
    ext ρ
    change (bpos ρ : ℂ) * (𝓕 φ : SchwartzMap ℝ ℂ) ρ +
      (bpos (-ρ) : ℂ) * (𝓕 φ : SchwartzMap ℝ ℂ) ρ = (𝓕 φ : SchwartzMap ℝ ℂ) ρ
    by_cases h0 : (𝓕 φ : SchwartzMap ℝ ℂ) ρ = 0
    · simp [h0]
    · have hne : fourier1 (fun t => φ t) ρ ≠ 0 := by rwa [hft_eq]
      have hge : r₀ ≤ |ρ| := by by_contra hlt; push Not at hlt; exact hne (hvanish_small ρ hlt)
      have hle : |ρ| ≤ C_b := by by_contra hgt; push Not at hgt; exact hne (hvanish_big ρ hgt)
      rcases le_or_gt 0 ρ with hρ0 | hρ0
      · rw [abs_of_nonneg hρ0] at hge hle
        have hb1 : bpos ρ = 1 := bpos.one_of_mem_closedBall (by
          rw [Metric.mem_closedBall, dist_eq_norm, Real.norm_eq_abs, abs_le]
          dsimp only [bpos, c]; constructor <;> linarith)
        have hb0 : bpos (-ρ) = 0 := by
          by_contra hbn
          have hm : -ρ ∈ Function.support (bpos : ℝ → ℝ) := hbn
          rw [bpos.support_eq, Metric.mem_ball, dist_eq_norm, Real.norm_eq_abs, abs_lt] at hm
          dsimp only [bpos, c] at hm; linarith
        rw [hb1, hb0]; simp
      · rw [abs_of_neg hρ0] at hge hle
        have hb1 : bpos (-ρ) = 1 := bpos.one_of_mem_closedBall (by
          rw [Metric.mem_closedBall, dist_eq_norm, Real.norm_eq_abs, abs_le]
          dsimp only [bpos, c]; constructor <;> linarith)
        have hb0 : bpos ρ = 0 := by
          by_contra hbn
          have hm : ρ ∈ Function.support (bpos : ℝ → ℝ) := hbn
          rw [bpos.support_eq, Metric.mem_ball, dist_eq_norm, Real.norm_eq_abs, abs_lt] at hm
          dsimp only [bpos, c] at hm; linarith
        rw [hb1, hb0]; simp
  have hft_pos : ∀ ρ, fourier1 (fun t => φ_pos t) ρ = hpos_raw ρ := fun ρ => by
    have h1 : fourier1 (fun t => φ_pos t) ρ = (𝓕 φ_pos : SchwartzMap ℝ ℂ) ρ := by
      rw [SchwartzMap.fourier_coe, Real.fourier_eq]
      unfold fourier1
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      dsimp only
      rw [Circle.smul_def, smul_eq_mul, Real.fourierChar_apply, mul_comm, RCLike.inner_apply, conj_trivial]
      unfold ePhase; congr 1; congr 1; push_cast; ring
    rw [h1]; dsimp only [φ_pos]; rw [fourier_fourierInv_eq]; rfl
  have hft_neg : ∀ ρ, fourier1 (fun t => φ_neg t) ρ = hneg_raw ρ := fun ρ => by
    have h1 : fourier1 (fun t => φ_neg t) ρ = (𝓕 φ_neg : SchwartzMap ℝ ℂ) ρ := by
      rw [SchwartzMap.fourier_coe, Real.fourier_eq]
      unfold fourier1
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      dsimp only
      rw [Circle.smul_def, smul_eq_mul, Real.fourierChar_apply, mul_comm, RCLike.inner_apply, conj_trivial]
      unfold ePhase; congr 1; congr 1; push_cast; ring
    rw [h1]; dsimp only [φ_neg]; rw [fourier_fourierInv_eq]; rfl
  refine ⟨c, C_b, φ_pos, φ_neg, hc_pos, hcb, ?_, ?_, ?_⟩
  · intro t
    have hinv : φ = φ_pos + φ_neg := by
      calc φ = 𝓕⁻ (𝓕 φ) := (fourierInv_fourier_eq φ).symm
        _ = 𝓕⁻ (hpos + hneg) := by rw [hsum_ft]
        _ = 𝓕⁻ hpos + 𝓕⁻ hneg := map_add _ _ _
    exact congrFun (congrArg DFunLike.coe hinv) t
  · intro ρ hne
    rw [hft_pos] at hne
    have hne1 : bpos ρ ≠ 0 := fun h => hne (by simp [hpos_raw, h])
    have hne2 : fourier1 (fun t => φ t) ρ ≠ 0 := fun h => hne (by rw [hft_eq ρ] at h; simp [hpos_raw, h])
    have hm : ρ ∈ Function.support (bpos : ℝ → ℝ) := hne1
    rw [bpos.support_eq, Metric.mem_ball, dist_eq_norm, Real.norm_eq_abs, abs_lt] at hm
    dsimp only [bpos] at hm
    have hρ_pos : 0 < ρ := by linarith
    have hge : r₀ ≤ |ρ| := by by_contra hlt; push Not at hlt; exact hne2 (hvanish_small ρ hlt)
    have hle : |ρ| ≤ C_b := by by_contra hgt; push Not at hgt; exact hne2 (hvanish_big ρ hgt)
    rw [abs_of_pos hρ_pos] at hge hle
    exact ⟨by dsimp only [c]; linarith, hle⟩
  · intro ρ hne
    rw [hft_neg] at hne
    have hne1 : bpos (-ρ) ≠ 0 := fun h => hne (by simp [hneg_raw, h])
    have hne2 : fourier1 (fun t => φ t) ρ ≠ 0 := fun h => hne (by rw [hft_eq ρ] at h; simp [hneg_raw, h])
    have hm : -ρ ∈ Function.support (bpos : ℝ → ℝ) := hne1
    rw [bpos.support_eq, Metric.mem_ball, dist_eq_norm, Real.norm_eq_abs, abs_lt] at hm
    dsimp only [bpos] at hm
    have hρ_neg : ρ < 0 := by linarith
    have hge : r₀ ≤ |ρ| := by by_contra hlt; push Not at hlt; exact hne2 (hvanish_small ρ hlt)
    have hle : |ρ| ≤ C_b := by by_contra hgt; push Not at hgt; exact hne2 (hvanish_big ρ hgt)
    rw [abs_of_neg hρ_neg] at hge hle
    exact ⟨by linarith, by dsimp only [c]; linarith⟩

/-! ### Part 10: Duality, `j`-Step Iterated `(RS)` Induction, and `lem_3_2_iterated_RS_d` -/

private def flattenedWaveSumD {d : ℕ} (S : Finset (Param d)) (a : Param d → ℂ)
    (φ : ℝ → ℂ) (b : Param d → Space d → ℂ)
    (z : Metric.sphere (0 : Space d) 1 × ℝ) : ℂ :=
  ∑ P ∈ S, a P * b P (z.1 : Space d) * φ (z.2 - piProj (z.1 : Space d) P)

private def IsWavepacketLayerD {d : ℕ} (C_cap : ℕ → ℝ) (D δ : ℝ)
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
    (∀ P u, M P u = ∑ θ ∈ Θ, (ψ θ u : ℂ) * Γ θ (chartL' D θ P))

private def maskProdD {d : ℕ} (M : ℕ → Param d → Space d → ℂ) : ℕ → Param d → Space d → ℂ
  | 0 => fun _ _ => 1
  | j + 1 => fun P u => maskProdD M j P u * M j P u

private lemma duality_discrete_d (d : ℕ) (hd : 3 ≤ d)
    (φ : SchwartzMap ℝ ℂ)
    (S : Finset (Param d)) (a : Param d → ℂ) (ha : ∀ P ∈ S, ‖a P‖ ≤ 1)
    (b : Param d → Space d → ℂ) (hb_cont : ∀ P, Continuous (b P))
    (K : ℝ) (hK : 0 ≤ K)
    (hdual : ∀ g : Metric.sphere (0 : Space d) 1 × ℝ → ℂ,
      AEStronglyMeasurable g (sphereProdMeasD d) →
      Integrable g (sphereProdMeasD d) →
      eLpNorm g (ENNReal.ofReal (qCrit d)) (sphereProdMeasD d) ≠ ⊤ →
      (∑ P ∈ S, ‖∫ u, star (b P (u : Space d)) *
        (∫ t : ℝ, star (φ (t - piProj (u : Space d) P)) * g (u, t))
        ∂(volume : Measure (Space d)).toSphere‖ ^ qCrit d) ≤
        K ^ qCrit d * ((eLpNorm g (ENNReal.ofReal (qCrit d)) (sphereProdMeasD d)) ^ qCrit d).toReal) :
    eLpNorm (flattenedWaveSumD S a (fun t => φ t) b) (ENNReal.ofReal (pCrit d)) (sphereProdMeasD d) ≤
      ENNReal.ofReal (K * (S.card : ℝ) ^ (1 / pCrit d)) := by
  set p : ℝ := pCrit d
  set q : ℝ := qCrit d
  have hp1 : 1 < p := (pCrit_bounds_hd hd).1
  have hp0 : 0 < p := by linarith
  have hq2 : 2 < q := (qCrit_bounds hd).1
  have hq0 : 0 < q := by linarith
  have hpq : Real.HolderConjugate p q := holderConj_pCrit_qCrit_hd hd
  have hp1q : (p - 1) * q = p := pCrit_sub_one_mul_qCrit_hd hd
  have hsum_inv : 1 / p + 1 / q = 1 := by simpa [one_div] using hpq.inv_add_inv_eq_one
  let F : Metric.sphere (0 : Space d) 1 × ℝ → ℂ := flattenedWaveSumD S a (fun t => φ t) b
  have hF_cont : Continuous F := by
    unfold F flattenedWaveSumD
    refine continuous_finsetSum S fun P _ => ?_
    have hu : Continuous (fun z : Metric.sphere (0 : Space d) 1 × ℝ => (z.1 : Space d)) :=
      continuous_subtypeVal.comp continuous_fst
    have hpi : Continuous (fun z : Metric.sphere (0 : Space d) 1 × ℝ => piProj (z.1 : Space d) P) := by
      unfold piProj; exact continuous_const.add (continuous_const.inner hu)
    exact (continuous_const.mul ((hb_cont P).comp hu)).mul
      (φ.continuous.comp (continuous_snd.sub hpi))
  have hp_ne0 : ENNReal.ofReal p ≠ 0 := by rw [ne_eq, ENNReal.ofReal_eq_zero]; linarith
  have hp_netop : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  have hq_ne0 : ENNReal.ofReal q ≠ 0 := by rw [ne_eq, ENNReal.ofReal_eq_zero]; linarith
  have hq_netop : ENNReal.ofReal q ≠ ⊤ := ENNReal.ofReal_ne_top
  let E_set : ℕ → Set (Metric.sphere (0 : Space d) 1 × ℝ) := fun n =>
    Set.univ ×ˢ Set.Icc (-(n : ℝ)) (n : ℝ)
  have hE_meas : ∀ n : ℕ, MeasurableSet (E_set n) := fun n =>
    MeasurableSet.univ.prod measurableSet_Icc
  have hE_fin : ∀ n : ℕ, sphereProdMeasD d (E_set n) < ⊤ := fun n => by
    dsimp only [E_set, sphereProdMeasD]
    rw [Measure.prod_prod]
    exact ENNReal.mul_lt_top (measure_lt_top _ _) (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)
  have hslab : ∀ n : ℕ,
      (∫⁻ z in E_set n, ‖F z‖ₑ ^ p ∂(sphereProdMeasD d)) ≤
        ENNReal.ofReal ((K * (S.card : ℝ) ^ (1 / p)) ^ p) := by
    intro n
    let g : Metric.sphere (0 : Space d) 1 × ℝ → ℂ := fun z =>
      if z ∈ E_set n ∧ F z ≠ 0 then
        ((‖F z‖ ^ (p - 1) : ℝ) : ℂ) * (F z / (‖F z‖ : ℂ))
      else 0
    have hF_bd_slab : ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ E_set n, ‖F z‖ ≤ M := by
      haveI : CompactSpace (Metric.sphere (0 : Space d) 1) :=
        isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space d) 1)
      have hcomp : IsCompact (E_set n) := isCompact_univ.prod isCompact_Icc
      obtain ⟨M₀, hM₀⟩ := hcomp.exists_bound_of_continuousOn hF_cont.norm.continuousOn
      refine ⟨max 0 M₀, le_max_left _ _, fun z hz => ?_⟩
      have := hM₀ z hz; rw [Real.norm_of_nonneg (norm_nonneg _)] at this
      exact this.trans (le_max_right _ _)
    obtain ⟨M, hM0, hM⟩ := hF_bd_slab
    have hg_meas : AEStronglyMeasurable g (sphereProdMeasD d) := by
      have hcond : MeasurableSet {z : Metric.sphere (0 : Space d) 1 × ℝ | z ∈ E_set n ∧ F z ≠ 0} :=
        (hE_meas n).inter ((isClosed_singleton.preimage hF_cont).isOpen_compl.measurableSet)
      have hbody : Measurable (fun z : Metric.sphere (0 : Space d) 1 × ℝ =>
          ((‖F z‖ ^ (p - 1) : ℝ) : ℂ) * (F z / (‖F z‖ : ℂ))) :=
        (Complex.continuous_ofReal.measurable.comp
          (hF_cont.norm.measurable.pow_const _)).mul
          (hF_cont.measurable.div (Complex.continuous_ofReal.measurable.comp hF_cont.norm.measurable))
      exact (Measurable.ite hcond hbody measurable_const).aestronglyMeasurable
    have hg_norm : ∀ z, ‖g z‖ = if z ∈ E_set n then ‖F z‖ ^ (p - 1) else 0 := by
      intro z
      dsimp only [g]
      by_cases hz : z ∈ E_set n
      · by_cases hF0 : F z = 0
        · simp [hz, hF0, Real.zero_rpow (show p - 1 ≠ 0 by linarith)]
        · rw [if_pos ⟨hz, hF0⟩, if_pos hz, norm_mul, norm_div, Complex.norm_real,
            Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
            Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
            div_self (norm_ne_zero_iff.mpr hF0), mul_one]
      · simp [hz]
    have hg_int : Integrable g (sphereProdMeasD d) := by
      refine (integrable_indicator_iff (hE_meas n)).mpr
        (integrableOn_const (hE_fin n).ne : IntegrableOn (fun _ => M ^ (p - 1)) (E_set n) (sphereProdMeasD d))
        |>.mono' hg_meas (Eventually.of_forall fun z => ?_)
      rw [hg_norm z, Set.indicator_apply]
      split_ifs with hz
      · exact Real.rpow_le_rpow (norm_nonneg _) (hM z hz) (by linarith)
      · exact le_rfl
    have hI_int : Integrable (fun z => (E_set n).indicator (fun z => ‖F z‖ ^ p) z) (sphereProdMeasD d) := by
      refine (integrable_indicator_iff (hE_meas n)).mpr
        (integrableOn_const (hE_fin n).ne : IntegrableOn (fun _ => M ^ p) (E_set n) (sphereProdMeasD d))
        |>.mono' ((hF_cont.norm.rpow_const (fun _ => Or.inr hp0.le)).aestronglyMeasurable.indicator (hE_meas n))
        (Eventually.of_forall fun z => ?_)
      simp only [Set.indicator_apply]
      split_ifs with hz
      · rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
        exact Real.rpow_le_rpow (norm_nonneg _) (hM z hz) hp0.le
      · simp
    let I_real : ℝ := ∫ z in E_set n, ‖F z‖ ^ p ∂(sphereProdMeasD d)
    have hI_nn : 0 ≤ I_real := setIntegral_nonneg (hE_meas n) fun _ _ => Real.rpow_nonneg (norm_nonneg _) _
    have hI_eq_lint : ENNReal.ofReal I_real =
        ∫⁻ z in E_set n, ‖F z‖ₑ ^ p ∂(sphereProdMeasD d) := by
      dsimp only [I_real]
      rw [ofReal_integral_eq_lintegral_ofReal
        ((integrable_indicator_iff (hE_meas n)).mp hI_int)
        (Eventually.of_forall fun z => Real.rpow_nonneg (norm_nonneg _) _)]
      refine lintegral_congr fun z => ?_
      rw [← ofReal_norm_eq_eNorm', ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]
    have hg_Lpq : ((eLpNorm g (ENNReal.ofReal q) (sphereProdMeasD d)) ^ q).toReal = I_real := by
      have h1 : (eLpNorm g (ENNReal.ofReal q) (sphereProdMeasD d)) ^ q =
          ∫⁻ z, ‖g z‖ₑ ^ q ∂(sphereProdMeasD d) := by
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq_ne0 hq_netop hg_meas,
          ENNReal.toReal_ofReal hq0.le,
          ← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne', ENNReal.rpow_one]
      have h2 : (∫⁻ z, ‖g z‖ₑ ^ q ∂(sphereProdMeasD d)) =
          ∫⁻ z in E_set n, ‖F z‖ₑ ^ p ∂(sphereProdMeasD d) := by
        rw [← lintegral_indicator (hE_meas n)]
        refine lintegral_congr fun z => ?_
        rw [← ofReal_norm_eq_eNorm', hg_norm z, Set.indicator_apply]
        split_ifs with hz
        · rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _) hq0.le,
            ← Real.rpow_mul (norm_nonneg _), hp1q,
            ← ofReal_norm_eq_eNorm', ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]
        · simp [ENNReal.zero_rpow_of_pos hq0]
      rw [h1, h2, ← hI_eq_lint, ENNReal.toReal_ofReal hI_nn]
    have hpair_lhs : ∫ z, g z * star (F z) ∂(sphereProdMeasD d) = (I_real : ℂ) := by
      have hpt : ∀ z, g z * star (F z) =
          ((Set.indicator (E_set n) (fun z => ‖F z‖ ^ p) z : ℝ) : ℂ) := by
        intro z
        dsimp only [g]
        rw [Set.indicator_apply]
        by_cases hz : z ∈ E_set n
        · by_cases hF0 : F z = 0
          · simp [hz, hF0, Real.zero_rpow hp0.ne']
          · rw [if_pos ⟨hz, hF0⟩, if_pos hz]
            have hmul_conj : F z * star (F z) = ((‖F z‖ ^ 2 : ℝ) : ℂ) := by
              rw [Complex.star_def, Complex.mul_conj']; norm_cast
            calc
              ((‖F z‖ ^ (p - 1) : ℝ) : ℂ) * (F z / (‖F z‖ : ℂ)) * star (F z) =
                  ((‖F z‖ ^ (p - 1) : ℝ) : ℂ) * ((F z * star (F z)) / (‖F z‖ : ℂ)) := by ring
              _ = ((‖F z‖ ^ (p - 1) : ℝ) : ℂ) * (((‖F z‖ ^ 2 : ℝ) : ℂ) / (‖F z‖ : ℂ)) := by
                rw [hmul_conj]
              _ = ((‖F z‖ ^ (p - 1) * (‖F z‖ ^ 2 / ‖F z‖) : ℝ) : ℂ) := by push_cast; ring
              _ = ((‖F z‖ ^ p : ℝ) : ℂ) := by
                congr 1
                have hpos : 0 < ‖F z‖ := norm_pos_iff.mpr hF0
                rw [show ‖F z‖ ^ 2 / ‖F z‖ = ‖F z‖ ^ (1 : ℝ) by
                  rw [Real.rpow_one]; field_simp [hpos.ne'], ← Real.rpow_add hpos]
                ring_nf
        · simp [hz]
      simp_rw [hpt]
      have hcomm := Complex.ofRealCLM.integral_comp_comm hI_int
      have h1 : (fun z => ((Set.indicator (E_set n) (fun z => ‖F z‖ ^ p) z : ℝ) : ℂ)) =
          fun z => Complex.ofRealCLM ((E_set n).indicator (fun z => ‖F z‖ ^ p) z) := rfl
      rw [h1, hcomm, integral_indicator (hE_meas n)]; rfl
    have hpair_rhs : ∫ z, g z * star (F z) ∂(sphereProdMeasD d) =
        ∑ P ∈ S, star (a P) *
          ∫ u, star (b P (u : Space d)) *
            (∫ t : ℝ, star (φ (t - piProj (u : Space d) P)) * g (u, t))
            ∂(volume : Measure (Space d)).toSphere := by
      have hexp : (fun z => g z * star (F z)) = fun z =>
          ∑ P ∈ S, star (a P) * (star (b P (z.1 : Space d)) *
            (star (φ (z.2 - piProj (z.1 : Space d) P)) * g z)) := by
        funext z
        dsimp only [F, flattenedWaveSumD]
        rw [star_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun P _ => ?_
        rw [star_mul', star_mul']; ring
      have hterm_int : ∀ P ∈ S, Integrable (fun z : Metric.sphere (0 : Space d) 1 × ℝ =>
          star (b P (z.1 : Space d)) * (star (φ (z.2 - piProj (z.1 : Space d) P)) * g z))
          (sphereProdMeasD d) := by
        intro P _
        obtain ⟨Mb, hMb0, hMb⟩ : ∃ Mb : ℝ, 0 ≤ Mb ∧ ∀ u : Metric.sphere (0 : Space d) 1,
            ‖b P (u : Space d)‖ ≤ Mb := by
          haveI : CompactSpace (Metric.sphere (0 : Space d) 1) :=
            isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space d) 1)
          have hcomp : IsCompact (Set.univ : Set (Metric.sphere (0 : Space d) 1)) := isCompact_univ
          obtain ⟨M₀, hM₀⟩ := hcomp.exists_bound_of_continuousOn
            ((hb_cont P).comp continuous_subtypeVal).norm.continuousOn
          refine ⟨max 0 M₀, le_max_left _ _, fun u => ?_⟩
          have := hM₀ u (Set.mem_univ _); rw [Real.norm_of_nonneg (norm_nonneg _)] at this
          exact this.trans (le_max_right _ _)
        obtain ⟨Mφ, hMφ⟩ := φ.decay' 0 0
        have hφb : ∀ s : ℝ, ‖φ s‖ ≤ max 0 Mφ := fun s => by
          have := hMφ s; rw [pow_zero, one_mul, norm_iteratedFDeriv_zero] at this
          exact this.trans (le_max_right _ _)
        refine (hg_int.norm.const_mul (Mb * max 0 Mφ)).mono' ?_ (Eventually.of_forall fun z => ?_)
        · have h1 : Continuous (fun z : Metric.sphere (0 : Space d) 1 × ℝ => star (b P (z.1 : Space d))) :=
            Complex.conjCLE.continuous.comp ((hb_cont P).comp (continuous_subtypeVal.comp continuous_fst))
          have h2 : Continuous (fun z : Metric.sphere (0 : Space d) 1 × ℝ =>
              star (φ (z.2 - piProj (z.1 : Space d) P))) := by
            refine Complex.conjCLE.continuous.comp (φ.continuous.comp (continuous_snd.sub ?_))
            exact continuous_const.add (continuous_const.inner
              (continuous_subtypeVal.comp continuous_fst))
          exact (h1.aestronglyMeasurable.mul (h2.aestronglyMeasurable.mul hg_meas))
        · rw [norm_mul, norm_mul, norm_star, norm_star]
          calc ‖b P (z.1 : Space d)‖ * (‖φ (z.2 - piProj (z.1 : Space d) P)‖ * ‖g z‖) ≤
                Mb * (max 0 Mφ * ‖g z‖) :=
              mul_le_mul (hMb z.1) (mul_le_mul_of_nonneg_right (hφb _) (norm_nonneg _)) (by positivity) hMb0
            _ = Mb * max 0 Mφ * ‖g z‖ := by ring
      rw [hexp, integral_finsetSum S (fun P hP => (hterm_int P hP).const_mul _)]
      refine Finset.sum_congr rfl fun P hP => ?_
      rw [integral_const_mul]
      congr 1
      unfold sphereProdMeasD
      rw [integral_prod _ (hterm_int P hP)]
      refine integral_congr_ae (Eventually.of_forall fun u => ?_)
      dsimp only
      rw [integral_const_mul]
    let V : Param d → ℂ := fun P =>
      ∫ u, star (b P (u : Space d)) *
        (∫ t : ℝ, star (φ (t - piProj (u : Space d) P)) * g (u, t))
        ∂(volume : Measure (Space d)).toSphere
    have hg_fin : eLpNorm g (ENNReal.ofReal q) (sphereProdMeasD d) ≠ ⊤ := by
      intro htop
      have h1 : (eLpNorm g (ENNReal.ofReal q) (sphereProdMeasD d)) ^ q =
          ∫⁻ z, ‖g z‖ₑ ^ q ∂(sphereProdMeasD d) := by
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq_ne0 hq_netop hg_meas,
          ENNReal.toReal_ofReal hq0.le,
          ← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne', ENNReal.rpow_one]
      have h2 : (∫⁻ z, ‖g z‖ₑ ^ q ∂(sphereProdMeasD d)) = ENNReal.ofReal I_real := by
        rw [hI_eq_lint, ← lintegral_indicator (hE_meas n)]
        refine lintegral_congr fun z => ?_
        rw [← ofReal_norm_eq_eNorm', hg_norm z, Set.indicator_apply]
        split_ifs with hz
        · rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _) hq0.le,
            ← Real.rpow_mul (norm_nonneg _), hp1q,
            ← ofReal_norm_eq_eNorm', ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]
        · simp [ENNReal.zero_rpow_of_pos hq0]
      rw [htop, ENNReal.top_rpow_of_pos hq0] at h1
      exact ENNReal.ofReal_ne_top (h2.symm.trans h1.symm)
    have hVq : ∑ P ∈ S, ‖V P‖ ^ q ≤ K ^ q * I_real := by
      have := hdual g hg_meas hg_int hg_fin
      rwa [hg_Lpq] at this
    have hI_le : I_real ≤ (S.card : ℝ) ^ (1 / p) * (K ^ q * I_real) ^ (1 / q) := by
      have hnorm_I : I_real = ‖(I_real : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_of_nonneg hI_nn]
      conv_lhs => rw [hnorm_I, ← hpair_lhs, hpair_rhs]
      refine (norm_sum_le S _).trans ?_
      have hstep1 : ∑ P ∈ S, ‖star (a P) * V P‖ ≤ ∑ P ∈ S, (1 : ℝ) * ‖V P‖ := by
        refine Finset.sum_le_sum fun P hP => ?_
        rw [norm_mul, norm_star]
        exact mul_le_mul_of_nonneg_right (ha P hP) (norm_nonneg _)
      refine hstep1.trans ?_
      have hhold := Real.inner_le_Lp_mul_Lq_of_nonneg (s := S) hpq
        (f := fun _ => (1 : ℝ)) (g := fun P => ‖V P‖) (fun _ _ => zero_le_one) (fun _ _ => norm_nonneg _)
      have h1 : (∑ _P ∈ S, (1 : ℝ) ^ p) ^ (1 / p) = (S.card : ℝ) ^ (1 / p) := by
        simp [Real.one_rpow]
      rw [h1] at hhold
      exact hhold.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _) hVq (by positivity))
        (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    rw [← hI_eq_lint]
    refine ENNReal.ofReal_le_ofReal ?_
    rcases eq_or_lt_of_le hI_nn with hI0 | hIpos
    · rw [← hI0]; exact Real.rpow_nonneg (by positivity) _
    · have hsplit : (K ^ q * I_real) ^ (1 / q) = K * I_real ^ (1 / q) := by
        rw [Real.mul_rpow (Real.rpow_nonneg hK _) hI_nn, ← Real.rpow_mul hK,
          mul_one_div_cancel hq0.ne', Real.rpow_one]
      rw [hsplit] at hI_le
      have hI_fac : I_real = I_real ^ (1 / p) * I_real ^ (1 / q) := by
        rw [← Real.rpow_add hIpos, hsum_inv, Real.rpow_one]
      have hI1p : I_real ^ (1 / p) ≤ K * (S.card : ℝ) ^ (1 / p) := by
        have hpos1q : 0 < I_real ^ (1 / q) := Real.rpow_pos_of_pos hIpos _
        have hmul : I_real ^ (1 / p) * I_real ^ (1 / q) ≤
            (K * (S.card : ℝ) ^ (1 / p)) * I_real ^ (1 / q) := by
          linarith [hI_fac ▸ hI_le]
        exact le_of_mul_le_mul_right hmul hpos1q
      have hrp := Real.rpow_le_rpow (Real.rpow_nonneg hI_nn _) hI1p hp0.le
      rw [← Real.rpow_mul hI_nn, one_div_mul_cancel hp0.ne', Real.rpow_one] at hrp
      exact hrp
  have htot : (∫⁻ z, ‖F z‖ₑ ^ p ∂(sphereProdMeasD d)) ≤
      ENNReal.ofReal ((K * (S.card : ℝ) ^ (1 / p)) ^ p) := by
    have hcov : (fun z : Metric.sphere (0 : Space d) 1 × ℝ => ‖F z‖ₑ ^ p) =
        fun z => ⨆ n : ℕ, (E_set n).indicator (fun z => ‖F z‖ₑ ^ p) z := by
      funext z
      refine le_antisymm ?_ (iSup_le fun n => Set.indicator_le_self _ _ z)
      obtain ⟨N, hN⟩ := exists_nat_ge |z.2|
      have hzN : z ∈ E_set N := ⟨Set.mem_univ _, abs_le.mp hN⟩
      calc ‖F z‖ₑ ^ p = (E_set N).indicator (fun z => ‖F z‖ₑ ^ p) z := by
            rw [Set.indicator_of_mem hzN]
        _ ≤ ⨆ n : ℕ, (E_set n).indicator (fun z => ‖F z‖ₑ ^ p) z :=
            le_iSup (fun n => (E_set n).indicator (fun z => ‖F z‖ₑ ^ p) z) N
    have hmono : Monotone (fun n : ℕ => (E_set n).indicator (fun z => ‖F z‖ₑ ^ p)) := by
      intro m n hmn z
      refine Set.indicator_le_indicator_of_subset ?_ (fun _ => by positivity) z
      intro w hw
      refine ⟨Set.mem_univ _, ?_⟩
      have hmn_r : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
      exact ⟨by linarith [hw.2.1], by linarith [hw.2.2]⟩
    have hmeas_ind : ∀ n : ℕ, Measurable ((E_set n).indicator (fun z => ‖F z‖ₑ ^ p)) := fun n =>
      (hF_cont.eNorm.measurable.pow_const _).indicator (hE_meas n)
    rw [hcov, lintegral_iSup hmeas_ind hmono]
    refine iSup_le fun n => ?_
    rw [lintegral_indicator (hE_meas n)]
    exact hslab n
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 hp_netop hF_cont.aestronglyMeasurable,
    ENNReal.toReal_ofReal hp0.le]
  have hroot := ENNReal.rpow_le_rpow htot (show 0 ≤ 1 / p by positivity)
  refine hroot.trans (le_of_eq ?_)
  rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (by positivity) _) (by positivity),
    ← Real.rpow_mul (by positivity), mul_one_div_cancel hp0.ne', Real.rpow_one]

private lemma lem_3_2_iterated_RS_d_pos (d : ℕ) (hd : 3 ≤ d)
    (hEphi : LocalEphiProp d)
    (hRS : ConeReverseSquareFunction d)
    (c C_b : ℝ) (hc : 0 < c) (hcb : c < C_b)
    (φ : SchwartzMap ℝ ℂ)
    (hφ_pos_supp : ∀ ρ : ℝ, fourier1 (fun t => φ t) ρ ≠ 0 → c ≤ ρ ∧ ρ ≤ C_b)
    (C_cap : ℕ → ℝ) (hC_cap : ∀ m : ℕ, 1 ≤ C_cap m)
    (k : ℕ) :
    let δ : ℝ := c / (100 * ((k : ℝ) + 2))
    ∃ C_RS : ℝ, 1 ≤ C_RS ∧
      ∀ (j : ℕ), j ≤ k →
        ∀ (D_seq : ℕ → ℝ) (M : ℕ → Param d → Space d → ℂ),
          (∀ r < j, 10 ≤ D_seq r) →
          (∀ r₁ < j, ∀ r₂ < j, r₁ < r₂ → (D_seq r₁) ^ (2 : ℕ) ≤ D_seq r₂) →
          (∀ r < j, IsWavepacketLayerD C_cap (D_seq r) δ (M r)) →
          ∀ (Z : ℝ) (P₀ : Param d) (S : Finset (Param d)) (a : Param d → ℂ),
            2 ≤ Z →
            (∀ r < j, (D_seq r) ^ (2 : ℕ) ≤ Z) →
            IsParamSeparated 1 S →
            (∀ P ∈ S, P ∈ paramBall P₀ Z) →
            (∀ P ∈ S, ‖a P‖ ≤ 1) →
            eLpNorm
              (flattenedWaveSumD S a (fun t => φ t) (maskProdD M j))
              (ENNReal.ofReal (pCrit d)) (sphereProdMeasD d) ≤
            ENNReal.ofReal (C_RS * lLog Z ^ ((2 + 5 * (k : ℝ)) / qCrit d) *
              (S.card : ℝ) ^ (1 / pCrit d)) := by
  intro δ
  set q : ℝ := qCrit d
  have hqb := qCrit_bounds hd
  have hq2 : 2 < q := hqb.1
  have hq0 : 0 < q := by linarith
  have hq1 : 1 < q := by linarith
  have hδ_pos : 0 < δ := by positivity
  let C_rad : ℝ := max (100 * (C_b + 1) ^ 2) (100 * (C_b + 1) ^ 2 / c)
  have hCrad_gt : c / 2 < C_rad := by
    have h1 : 100 * (C_b + 1) ^ 2 ≤ C_rad := le_max_left _ _
    nlinarith
  let φ₁ : SchwartzMap ℝ ℂ :=
    schwartzConj (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (ContinuousLinearEquiv.neg ℝ) φ)
  have hφ₁_apply : ∀ s : ℝ, φ₁ s = star (φ (-s)) := fun _ => rfl
  have hφ₁_ft : ∀ ρ : ℝ, fourier1 (fun t => φ₁ t) ρ = star (fourier1 (fun t => φ t) ρ) := by
    intro ρ
    unfold fourier1
    have hneg := (Measure.measurePreserving_neg (volume : Measure ℝ)).integral_comp
      (Homeomorph.neg ℝ).toMeasurableEquiv.measurableEmbedding
      (fun t : ℝ => φ₁ t * ePhase (-(t * ρ)))
    rw [← hneg]
    have hint : Integrable (fun t : ℝ => φ t * ePhase (-(t * ρ))) volume := by
      refine φ.integrable.norm.mono' ?_ (Eventually.of_forall fun t => ?_)
      · exact (φ.continuous.mul (continuous_ePhase'.comp (continuous_id.mul continuous_const).neg)).aestronglyMeasurable
      · rw [norm_mul, norm_ePhase', mul_one]
    have hconj := Complex.conjCLE.toContinuousLinearMap.integral_comp_comm hint
    have heq : (fun t : ℝ => φ₁ (-t) * ePhase (-(-t * ρ))) =
        fun t => Complex.conjCLE.toContinuousLinearMap (φ t * ePhase (-(t * ρ))) := by
      funext t
      change star (φ (- -t)) * ePhase (-(-t * ρ)) = star (φ t * ePhase (-(t * ρ)))
      rw [neg_neg, star_mul', ← ePhase_neg']
      congr 2; ring
    rw [heq, hconj]; rfl
  have hφ₁_supp_band : ∀ ρ : ℝ, fourier1 (fun t => φ₁ t) ρ ≠ 0 → c ≤ ρ ∧ ρ ≤ C_b := by
    intro ρ hne
    rw [hφ₁_ft] at hne
    exact hφ_pos_supp ρ (fun h => hne (by simp [h]))
  have hφ₁_cs : HasCompactSupport (fun ρ : ℝ => ∫ t : ℝ, φ₁ t * ePhase (-(t * ρ))) := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := c) (b := C_b)) ?_
    intro ρ hρ
    exact hφ₁_supp_band ρ hρ
  have hφ₁_zero : (0 : ℝ) ∉ tsupport (fun ρ : ℝ => ∫ t : ℝ, φ₁ t * ePhase (-(t * ρ))) := by
    have hsub : tsupport (fun ρ : ℝ => ∫ t : ℝ, φ₁ t * ePhase (-(t * ρ))) ⊆ Set.Icc c C_b :=
      closure_minimal (fun ρ hρ => hφ₁_supp_band ρ hρ) isClosed_Icc
    intro h0
    have := hsub h0
    linarith [this.1]
  obtain ⟨w, hw_ge1, hw_supp⟩ := exists_window_schwartz d δ hδ_pos
  obtain ⟨C_vRS, hCvRS_ge1, hvRS⟩ := vec_coneRS_d d hd hRS (c / 2) C_rad (by positivity) hCrad_gt
  obtain ⟨C_vE, hCvE_ge1, hvE⟩ := vec_weighted_localEphi_d d hd hEphi φ₁ hφ₁_cs hφ₁_zero w
  obtain ⟨C_samp, hCsamp_ge1, hsamp⟩ := sampling_bandlimited_d d (2 * C_rad) q (by linarith [hc, hCrad_gt]) hq1
  let C_RS : ℝ := C_samp * C_vRS ^ k * C_vE
  have hCRS_ge1 : 1 ≤ C_RS := by
    dsimp only [C_RS]
    have h1 : 1 ≤ C_vRS ^ k := one_le_pow₀ hCvRS_ge1
    have h12 : 1 ≤ C_samp * C_vRS ^ k := by nlinarith [hCsamp_ge1, h1]
    nlinarith [h12, hCvE_ge1]
  refine ⟨C_RS, hCRS_ge1, ?_⟩
  intro j hjk D_seq M hD_ge10 hD_sq hM_layers Z P₀ S a hZ hD_leZ hsep hS_ball ha
  have hZ_pos : 0 < Z := by linarith
  have hlZ_ge1 : 1 ≤ lLog Z := by
    unfold lLog; linarith [Real.log_nonneg (show (1 : ℝ) ≤ 2 + Z by linarith)]
  choose Θ ψ Γ hΘ_max hψ_cd hψ_nn hψ_supp hψ_sum_le hψ_sum_eq _hψ_deriv hΓ_norm hΓ_supp hM_eq using
    fun r : Fin j => hM_layers r.val r.isLt
  have hD_pos : ∀ r : Fin j, 0 < D_seq r.val := fun r => by linarith [hD_ge10 r.val r.isLt]
  have hD_mono : ∀ r₁ r₂ : Fin j, r₁.val ≤ r₂.val → D_seq r₁.val ≤ D_seq r₂.val := by
    intro r₁ r₂ hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · rw [heq]
    · have h1 := hD_sq r₁.val r₁.isLt r₂.val r₂.isLt hlt
      have h2 : 10 ≤ D_seq r₁.val := hD_ge10 r₁.val r₁.isLt
      nlinarith
  have hM_cont : ∀ P, Continuous (maskProdD M j P) := by
    have hall : ∀ m ≤ j, ∀ P, Continuous (maskProdD M m P) := by
      intro m
      induction m with
      | zero => intro _ _; exact continuous_const
      | succ m ih =>
        intro hmj P
        have hprev := ih (Nat.le_of_succ_le hmj) P
        have hcur : Continuous (M m P) := by
          have heq : M m P = fun u => ∑ θ ∈ Θ ⟨m, hmj⟩,
              (ψ ⟨m, hmj⟩ θ u : ℂ) * Γ ⟨m, hmj⟩ θ (chartL' (D_seq m) θ P) := by
            funext u; exact hM_eq ⟨m, hmj⟩ P u
          rw [heq]
          refine continuous_finsetSum _ fun θ hθ => ?_
          exact (Complex.continuous_ofReal.comp (hψ_cd ⟨m, hmj⟩ θ hθ).continuous).mul continuous_const
        exact hprev.mul hcur
    exact hall j le_rfl
  let K : ℝ := C_RS * lLog Z ^ ((2 + 5 * (k : ℝ)) / q)
  have hK_nn : 0 ≤ K := by positivity
  refine duality_discrete_d d hd φ S a ha (maskProdD M j) hM_cont K hK_nn ?_
  intro g hg_meas hg_int hg_fin
  let w_Z : SchwartzMap (Param d) ℂ := schwartzWindowScaledD Z hZ_pos P₀ w
  let Allγ : Finset (Fin j → Space d) := Fintype.piFinset Θ
  let b_lay : ∀ (r : Fin j), Space d → SchwartzMap (Param d) ℂ := fun r θ =>
    if hθ : θ ∈ Θ r then
      schwartzConj (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
        (chartL_equiv (hD_pos r).ne' ((hΘ_max r).1 θ hθ)) (Γ r θ))
    else 0
  have hb_lay_apply : ∀ (r : Fin j) {θ : Space d} (hθ : θ ∈ Θ r) (P : Param d),
      b_lay r θ P = star (Γ r θ (chartL' (D_seq r.val) θ P)) := by
    intro r θ hθ P
    dsimp only [b_lay]
    rw [dif_pos hθ]
    change star (Γ r θ (chartL_equiv (hD_pos r).ne' ((hΘ_max r).1 θ hθ) P)) = _
    congr 2
    exact chartL_clm_apply (D_seq r.val) θ P
  have hb_lay_norm : ∀ (r : Fin j) {θ : Space d} (hθ : θ ∈ Θ r) (P : Param d),
      ‖b_lay r θ P‖ ≤ 1 := by
    intro r θ hθ P
    rw [hb_lay_apply r hθ P, norm_star]
    exact hΓ_norm r θ hθ _
  let lam_full : (Fin j → Space d) → Space d → ℝ := fun γ u =>
    ∏ r : Fin j, ψ r (γ r) u
  have hlam_cont : ∀ γ ∈ Allγ, Continuous (lam_full γ) := fun γ hγ =>
    continuous_finsetProd _ fun r _ => (hψ_cd r (γ r) (Fintype.mem_piFinset.mp hγ r)).continuous
  have hlam_nn : ∀ γ ∈ Allγ, ∀ u, 0 ≤ lam_full γ u := fun γ hγ u =>
    Finset.prod_nonneg fun r _ => hψ_nn r (γ r) (Fintype.mem_piFinset.mp hγ r) u
  have hlam_sum1 : ∀ u ∈ unitSphere d, ∑ γ ∈ Allγ, lam_full γ u = 1 := by
    intro u hu
    have hall : ∀ m (hm : m ≤ j),
        ∑ α ∈ Fintype.piFinset (fun r : Fin m => Θ ⟨r.val, by omega⟩),
          ∏ r : Fin m, ψ ⟨r.val, by omega⟩ (α r) u = 1 := by
      intro m
      induction m with
      | zero =>
        intro _
        have h0 : Fintype.piFinset (fun r : Fin 0 => Θ ⟨r.val, by omega⟩) = {Fin.elim0} := by
          ext α; simp only [Fintype.mem_piFinset, Finset.mem_singleton]
          exact ⟨fun _ => funext fun r => Fin.elim0 r, fun _ r => Fin.elim0 r⟩
        rw [h0, Finset.sum_singleton, Fin.prod_univ_zero]
      | succ m ih =>
        intro hmj
        have hm : m ≤ j := Nat.le_of_succ_le hmj
        have hprod1 : (∑ α ∈ Fintype.piFinset (fun r : Fin m => Θ ⟨r.val, by omega⟩),
              ∏ r : Fin m, ψ ⟨r.val, by omega⟩ (α r) u) *
            (∑ θ ∈ Θ ⟨m, hmj⟩, ψ ⟨m, hmj⟩ θ u) = 1 := by
          rw [ih hm, hψ_sum_eq ⟨m, hmj⟩ u hu, mul_one]
        rw [← hprod1, Finset.sum_mul]
        simp_rw [Finset.mul_sum]
        rw [← Finset.sum_product']
        refine (Finset.sum_bij (fun (p : (Fin m → Space d) × Space d) _ => Fin.snoc p.1 p.2)
          ?_ ?_ ?_ ?_).symm
        · intro p hp
          rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
          rw [Fintype.mem_piFinset] at hp1 ⊢
          intro r; refine Fin.lastCases ?_ ?_ r
          · simpa [Fin.snoc_last] using hp2
          · intro r'; simpa [Fin.snoc_castSucc] using hp1 r'
        · intro p₁ _ p₂ _ heq
          refine Prod.ext (funext fun r => ?_) ?_
          · have := congrFun heq r.castSucc; simpa [Fin.snoc_castSucc] using this
          · have := congrFun heq (Fin.last m); simpa [Fin.snoc_last] using this
        · intro α' hα'
          refine ⟨(fun r : Fin m => α' r.castSucc, α' (Fin.last m)), ?_, ?_⟩
          · rw [Finset.mem_product]
            exact ⟨Fintype.mem_piFinset.mpr fun r => Fintype.mem_piFinset.mp hα' r.castSucc,
              Fintype.mem_piFinset.mp hα' (Fin.last m)⟩
          · funext r; refine Fin.lastCases ?_ ?_ r
            · simp [Fin.snoc_last]
            · intro r'; simp [Fin.snoc_castSucc]
        · intro p _
          rw [Fin.prod_univ_castSucc]
          simp only [Fin.snoc_last, Fin.snoc_castSucc, Fin.coe_castSucc, Fin.val_last]
    exact hall j le_rfl
  have hlam_sq_sum : ∀ u ∈ unitSphere d, ∑ γ ∈ Allγ, (lam_full γ u) ^ 2 ≤ 1 := by
    intro u hu
    have hsum1 : ∑ γ ∈ Allγ, lam_full γ u = 1 := hlam_sum1 u hu
    have hterm_le : ∀ γ ∈ Allγ, (lam_full γ u) ^ 2 ≤ lam_full γ u := fun γ hγ => by
      have h0 : 0 ≤ lam_full γ u := hlam_nn γ hγ u
      have h1 : lam_full γ u ≤ 1 :=
        (Finset.single_le_sum (fun γ' hγ' => hlam_nn γ' hγ' u) hγ).trans hsum1.le
      nlinarith
    exact (Finset.sum_le_sum hterm_le).trans hsum1.le
  let b_tail : ∀ (i : ℕ), i ≤ j → (Fin j → Space d) → SchwartzMap (Param d) ℂ :=
    fun i hi γ => schwartzProdListD w_Z (fun t : Fin (j - i) =>
      b_lay ⟨i + t.val, by omega⟩ (γ ⟨i + t.val, by omega⟩))
  let g_γ : (Fin j → Space d) → Metric.sphere (0 : Space d) 1 × ℝ → ℂ :=
    fun γ z => g z * (lam_full γ (z.1 : Space d) : ℂ)
  have hgγ_meas : ∀ γ ∈ Allγ, AEStronglyMeasurable (g_γ γ) (sphereProdMeasD d) := fun γ hγ =>
    hg_meas.mul (Complex.continuous_ofReal.comp ((hlam_cont γ hγ).comp
      (continuous_subtypeVal.comp continuous_fst))).aestronglyMeasurable
  have hgγ_int : ∀ γ ∈ Allγ, Integrable (g_γ γ) (sphereProdMeasD d) := fun γ hγ => by
    refine hg_int.norm.mono' (hgγ_meas γ hγ) (Eventually.of_forall fun z => ?_)
    dsimp only [g_γ]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hlam_nn γ hγ _)]
    have hle1 : lam_full γ (z.1 : Space d) ≤ 1 :=
      (Finset.single_le_sum (fun γ' hγ' => hlam_nn γ' hγ' _) hγ).trans (hlam_sum1 _ z.1.2).le
    exact mul_le_of_le_one_right (norm_nonneg _) hle1
  let term : ∀ (i : ℕ), i ≤ j → (Fin j → Space d) → SchwartzMap (Param d) ℂ :=
    fun i hi γ =>
      if hγ : γ ∈ Allγ then
        SchwartzMap.smulLeftCLM ℂ (dualExtOp (fun t => φ₁ t) (g_γ γ)) (b_tail i hi γ)
      else 0
  have hterm_apply : ∀ (i : ℕ) (hi : i ≤ j) {γ : Fin j → Space d} (hγ : γ ∈ Allγ) (P : Param d),
      term i hi γ P = b_tail i hi γ P * dualExtOp (fun t => φ₁ t) (g_γ γ) P := by
    intro i hi γ hγ P
    dsimp only [term]
    rw [dif_pos hγ]
    have htg := dualExtOp_hasTemperateGrowth φ₁ (g_γ γ) (hgγ_meas γ hγ) (hgγ_int γ hγ)
    have h := congrFun (SchwartzMap.smulLeftCLM_apply (F := ℂ) htg (b_tail i hi γ)) P
    simpa [smul_eq_mul, mul_comm] using h
  let Pref : ∀ (i : ℕ), i ≤ j → Finset (Fin i → Space d) := fun i hi =>
    Fintype.piFinset (fun r : Fin i => Θ ⟨r.val, by omega⟩)
  let Slice : ∀ (i : ℕ), i ≤ j → (Fin i → Space d) → Finset (Fin j → Space d) := fun i hi α =>
    Allγ.filter (fun γ => ∀ r : Fin i, γ ⟨r.val, by omega⟩ = α r)
  have hterm_supp_cone : ∀ (i : ℕ) (hi : i < j) {γ : Fin j → Space d} (hγ : γ ∈ Allγ)
      (ξ : Space d) (τ : ℝ),
      fourierD (fun P => term i hi.le γ P) ξ τ ≠ 0 →
        c / 2 ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ C_rad ∧
        ‖(‖ξ‖⁻¹ • ξ) - γ ⟨i, hi⟩‖ ≤ C_rad / D_seq i ∧
        |τ - ‖ξ‖| ≤ C_rad / (D_seq i) ^ 2 := by
    intro i hi γ hγ ξ τ hne
    have hne' : fourierD (fun P => b_tail i hi.le γ P * dualExtOp (fun t => φ₁ t) (g_γ γ) P) ξ τ ≠ 0 := by
      convert hne using 1
      unfold fourierD
      refine integral_congr_ae (Eventually.of_forall fun P => ?_)
      dsimp only
      rw [hterm_apply i hi.le hγ P]
    obtain ⟨z, ρ, hgz_ne, hφ₁_ne, hbt_ne⟩ :=
      fourierD_schwartz_mul_dualExtOp_supp (b_tail i hi.le γ) φ₁ (g_γ γ)
        (hgγ_meas γ hγ) (hgγ_int γ hγ) ξ τ hne'
    have hlam_ne : lam_full γ (z.1 : Space d) ≠ 0 := fun h0 => hgz_ne (by simp [g_γ, h0])
    have hψ_ne : ∀ r : Fin j, ψ r (γ r) (z.1 : Space d) ≠ 0 := fun r h0 =>
      hlam_ne (Finset.prod_eq_zero (Finset.mem_univ r) h0)
    have hu_close : ∀ r : Fin j, ‖(z.1 : Space d) - γ r‖ ≤ 2 / D_seq r.val := fun r =>
      hψ_supp r (γ r) (Fintype.mem_piFinset.mp hγ r) (z.1 : Space d) (hψ_ne r)
    obtain ⟨hρ_lo, hρ_hi⟩ := hφ₁_supp_band ρ hφ₁_ne
    obtain ⟨ξ_w, τ_w, ξ_f, τ_f, hw_ne, hf_ne, hξ_sum, hτ_sum⟩ :=
      fourierD_schwartzProdList_supp w_Z
        (fun t : Fin (j - i) => b_lay ⟨i + t.val, by omega⟩ (γ ⟨i + t.val, by omega⟩))
        (ξ - ρ • (z.1 : Space d)) (τ - ρ) hbt_ne
    obtain ⟨hξw_Z, hτw_Z⟩ := fourierD_windowScaled_supp hZ_pos P₀ w hw_supp ξ_w τ_w hw_ne
    have hDi_sq_le_Z : (D_seq i) ^ 2 ≤ Z := hD_leZ i hi
    have hDi_sq_pos : 0 < (D_seq i) ^ 2 := pow_pos (hD_pos ⟨i, hi⟩) 2
    have hξw_D : ‖ξ_w‖ ≤ δ / (D_seq i) ^ 2 :=
      hξw_Z.trans (div_le_div_of_nonneg_left hδ_pos.le hDi_sq_pos hDi_sq_le_Z)
    have hτw_D : |τ_w| ≤ δ / (D_seq i) ^ 2 :=
      hτw_Z.trans (div_le_div_of_nonneg_left hδ_pos.le hDi_sq_pos hDi_sq_le_Z)
    have hshift_ex : ∀ t : Fin (j - i),
        ∃ (s_l a_l : ℝ) (v_l : Space d),
          inner ℝ v_l (γ ⟨i + t.val, by omega⟩) = 0 ∧
          |s_l| ≤ δ ∧ ‖v_l‖ ≤ δ ∧ |a_l| ≤ δ ∧
          ξ_f t = s_l • γ ⟨i + t.val, by omega⟩ + (1 / D_seq (i + t.val)) • v_l +
            (a_l / (D_seq (i + t.val)) ^ 2) • γ ⟨i + t.val, by omega⟩ ∧
          τ_f t = s_l := by
      intro t
      let r : Fin j := ⟨i + t.val, by omega⟩
      have hθr : γ r ∈ Θ r := Fintype.mem_piFinset.mp hγ r
      have hsupp := (fourierD_star_comp_chartL_supp (hD_pos r) hδ_pos ((hΘ_max r).1 (γ r) hθr)
        (Γ r (γ r)) (hΓ_supp r (γ r) hθr)).2
      have hne_t : fourierD (fun P => schwartzConj (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
          (chartL_equiv (hD_pos r).ne' ((hΘ_max r).1 (γ r) hθr)) (Γ r (γ r))) P) (ξ_f t) (τ_f t) ≠ 0 := by
        have := hf_ne t
        dsimp only [b_lay] at this
        rwa [dif_pos hθr] at this
      exact hsupp (ξ_f t) (τ_f t) hne_t
    choose s_l a_l v_l hvl_orth hsl hvl hal hξf_eq hτf_eq using hshift_ex
    have hξ_eq : ξ = ρ • (z.1 : Space d) + ξ_w +
        ∑ t : Fin (j - i), (s_l t • γ ⟨i + t.val, by omega⟩ +
          (1 / D_seq (i + t.val)) • v_l t +
          (a_l t / (D_seq (i + t.val)) ^ 2) • γ ⟨i + t.val, by omega⟩) := by
      have : ξ = ρ • (z.1 : Space d) + (ξ - ρ • (z.1 : Space d)) := by abel
      rw [this, hξ_sum, ← add_assoc]
      congr 1
      exact Finset.sum_congr rfl fun t _ => hξf_eq t
    have hτ_eq : τ = ρ + τ_w + ∑ t : Fin (j - i), s_l t := by
      have : τ = ρ + (τ - ρ) := by ring
      rw [this, hτ_sum, ← add_assoc]
      congr 1
      exact Finset.sum_congr rfl fun t _ => hτf_eq t
    rw [hξ_eq, hτ_eq]
    refine cone_sector_of_layer_shifts hc hcb hδ_pos le_rfl (hD_ge10 i hi)
      ((hΘ_max ⟨i, hi⟩).1 _ (Fintype.mem_piFinset.mp hγ ⟨i, hi⟩)) z.1.2
      (hu_close ⟨i, hi⟩) hρ_lo hρ_hi hξw_D hτw_D (show j - i ≤ k by omega)
      (fun t => D_seq (i + t.val)) (fun t => γ ⟨i + t.val, by omega⟩) s_l a_l v_l
      (fun t => hD_mono ⟨i, hi⟩ ⟨i + t.val, by omega⟩ (by simp))
      (fun t => (hΘ_max ⟨i + t.val, by omega⟩).1 _ (Fintype.mem_piFinset.mp hγ ⟨i + t.val, by omega⟩))
      (fun t => by
        have h1 : ‖(z.1 : Space d) - γ ⟨i + t.val, by omega⟩‖ ≤ 2 / D_seq (i + t.val) :=
          hu_close ⟨i + t.val, by omega⟩
        have h2 : ‖(z.1 : Space d) - γ ⟨i, hi⟩‖ ≤ 2 / D_seq i := hu_close ⟨i, hi⟩
        have hDl : D_seq i ≤ D_seq (i + t.val) := hD_mono ⟨i, hi⟩ ⟨i + t.val, by omega⟩ (by simp)
        have hdiv : 2 / D_seq (i + t.val) ≤ 2 / D_seq i :=
          div_le_div_of_nonneg_left (by norm_num) (hD_pos ⟨i, hi⟩) hDl
        have htri : ‖γ ⟨i + t.val, by omega⟩ - γ ⟨i, hi⟩‖ ≤
            ‖(z.1 : Space d) - γ ⟨i + t.val, by omega⟩‖ + ‖(z.1 : Space d) - γ ⟨i, hi⟩‖ := by
          have : γ ⟨i + t.val, by omega⟩ - γ ⟨i, hi⟩ =
              -((z.1 : Space d) - γ ⟨i + t.val, by omega⟩) + ((z.1 : Space d) - γ ⟨i, hi⟩) := by abel
          rw [this]
          calc ‖-_ + _‖ ≤ ‖-((z.1 : Space d) - γ ⟨i + t.val, by omega⟩)‖ + ‖(z.1 : Space d) - γ ⟨i, hi⟩‖ :=
                norm_add_le _ _
            _ = _ := by rw [norm_neg]
        have hsum4 : 2 / D_seq i + 2 / D_seq i = 4 / D_seq i := by ring
        linarith)
      hvl_orth hsl hvl hal
  have hBackInd : ∀ step : ℕ, step ≤ j →
      let i := j - step
      have hi : i ≤ j := Nat.sub_le j step
      eLpNorm
          (fun P : Param d => Real.sqrt (∑ α ∈ Pref i hi,
            ‖∑ γ ∈ Slice i hi α, term i hi γ P‖ ^ 2))
          (ENNReal.ofReal q) volume ≤
        ENNReal.ofReal ((C_vRS * lLog Z ^ (5 / q)) ^ step) *
          eLpNorm
            (fun P : Param d => Real.sqrt (∑ γ ∈ Allγ,
              ‖w_Z P * dualExtOp (fun t => φ₁ t) (g_γ γ) P‖ ^ 2))
            (ENNReal.ofReal q) volume := by
    intro step
    induction step with
    | zero =>
      intro _
      simp only [Nat.sub_zero, pow_zero, ENNReal.ofReal_one, one_mul]
      refine le_of_eq (congrArg (fun f => eLpNorm f (ENNReal.ofReal q) volume) ?_)
      funext P
      congr 1
      have hPref_eq : Pref j le_rfl = Allγ := by rfl
      rw [hPref_eq]
      refine Finset.sum_congr rfl fun γ hγ => ?_
      have hSlice_eq : Slice j le_rfl γ = {γ} := by
        ext γ'
        simp only [Slice, Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨_, h⟩; funext r; exact h r
        · rintro rfl; exact ⟨hγ, fun _ => rfl⟩
      rw [hSlice_eq, Finset.sum_singleton, hterm_apply j le_rfl hγ P]
      have hbt_eq : b_tail j le_rfl γ P = w_Z P := by
        dsimp only [b_tail]
        rw [schwartzProdListD_apply]
        have h0 : j - j = 0 := Nat.sub_self j
        simp [Finset.prod_eq_one (f := fun t : Fin (j - j) => _) (fun t _ => (Fin.elim0 (h0 ▸ t)))]
      rw [hbt_eq]
    | succ step ih =>
      intro hstep1
      have hstep : step ≤ j := Nat.le_of_succ_le hstep1
      let i := j - (step + 1)
      have hi_lt : i < j := by omega
      have hi_le : i ≤ j := hi_lt.le
      have hi1_eq : i + 1 = j - step := by omega
      have hi1_le : i + 1 ≤ j := by omega
      let f_step : {α // α ∈ Pref i hi_le} → Space d → SchwartzMap (Param d) ℂ := fun α θ =>
        ∑ γ ∈ (Slice i hi_le α.1).filter (fun γ => γ ⟨i, hi_lt⟩ = θ), term i hi_le γ
      have hf_sum : ∀ (α : {α // α ∈ Pref i hi_le}) (P : Param d),
          ∑ θ ∈ Θ ⟨i, hi_lt⟩, f_step α θ P = ∑ γ ∈ Slice i hi_le α.1, term i hi_le γ P := by
        intro α P
        have hmaps : ∀ γ ∈ Slice i hi_le α.1, γ ⟨i, hi_lt⟩ ∈ Θ ⟨i, hi_lt⟩ := fun γ hγ =>
          Fintype.mem_piFinset.mp (Finset.mem_filter.mp hγ).1 ⟨i, hi_lt⟩
        have heval : ∀ θ ∈ Θ ⟨i, hi_lt⟩, f_step α θ P =
            ∑ γ ∈ (Slice i hi_le α.1).filter (fun γ => γ ⟨i, hi_lt⟩ = θ), term i hi_le γ P := by
          intro θ _; simp [f_step]
        rw [Finset.sum_congr rfl heval]
        exact Finset.sum_fiberwise_of_maps_to hmaps (fun γ => term i hi_le γ P)
      have hf_supp : ∀ (α : {α // α ∈ Pref i hi_le}), ∀ θ ∈ Θ ⟨i, hi_lt⟩, ∀ ξ : Space d, ∀ τ : ℝ,
          fourierD (fun P => f_step α θ P) ξ τ ≠ 0 →
            c / 2 ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ C_rad ∧
            ‖(‖ξ‖⁻¹ • ξ) - θ‖ ≤ C_rad / D_seq i ∧
            |τ - ‖ξ‖| ≤ C_rad / (D_seq i) ^ 2 := by
        intro α θ hθ ξ τ hne
        have hlin : fourierD (fun P => f_step α θ P) ξ τ =
            ∑ γ ∈ (Slice i hi_le α.1).filter (fun γ => γ ⟨i, hi_lt⟩ = θ),
              fourierD (fun P => term i hi_le γ P) ξ τ := by
          unfold fourierD
          have heq : (fun P : Param d => f_step α θ P * ePhase (-(inner ℝ P.1 ξ + P.2 * τ))) =
              fun P => ∑ γ ∈ (Slice i hi_le α.1).filter (fun γ => γ ⟨i, hi_lt⟩ = θ),
                term i hi_le γ P * ePhase (-(inner ℝ P.1 ξ + P.2 * τ)) := by
            funext P; simp [f_step, Finset.sum_mul]
          rw [heq, integral_finsetSum]
          intro γ _
          refine (schwartz_paramD_integrable (term i hi_le γ)).norm.mono' ?_ (Eventually.of_forall fun P => ?_)
          · exact ((term i hi_le γ).continuous.mul (continuous_ePhase'.comp
              (((continuous_fst.inner continuous_const).add (continuous_snd.mul continuous_const)).neg))).aestronglyMeasurable
          · rw [norm_mul, norm_ePhase', mul_one]
        rw [hlin] at hne
        have hex : ∃ γ ∈ (Slice i hi_le α.1).filter (fun γ => γ ⟨i, hi_lt⟩ = θ),
            fourierD (fun P => term i hi_le γ P) ξ τ ≠ 0 := by
          by_contra hall; push Not at hall
          exact hne (Finset.sum_eq_zero hall)
        rcases hex with ⟨γ, hγ_mem, hγ_ne⟩
        have hγ_All : γ ∈ Allγ := (Finset.mem_filter.mp (Finset.mem_filter.mp hγ_mem).1).1
        have hγ_θ : γ ⟨i, hi_lt⟩ = θ := (Finset.mem_filter.mp hγ_mem).2
        rw [← hγ_θ]
        exact hterm_supp_cone i hi_lt hγ_All ξ τ hγ_ne
      have hRS_step := hvRS (D_seq i) (by linarith [hD_ge10 i hi_lt]) (Θ ⟨i, hi_lt⟩) (hΘ_max ⟨i, hi_lt⟩)
        f_step hf_supp
      have hfactor : ∀ (α : {α // α ∈ Pref i hi_le}) (θ : Space d) (hθ : θ ∈ Θ ⟨i, hi_lt⟩) (P : Param d),
          ‖f_step α θ P‖ ≤ ‖∑ γ ∈ (Slice i hi_le α.1).filter (fun γ => γ ⟨i, hi_lt⟩ = θ),
            term (i + 1) hi1_le γ P‖ := by
        intro α θ hθ P
        have heq : f_step α θ P = b_lay ⟨i, hi_lt⟩ θ P *
            ∑ γ ∈ (Slice i hi_le α.1).filter (fun γ => γ ⟨i, hi_lt⟩ = θ), term (i + 1) hi1_le γ P := by
          simp only [f_step, SchwartzMap.sum_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun γ hγ_mem => ?_
          have hγ_All : γ ∈ Allγ := (Finset.mem_filter.mp (Finset.mem_filter.mp hγ_mem).1).1
          have hγ_θ : γ ⟨i, hi_lt⟩ = θ := (Finset.mem_filter.mp hγ_mem).2
          rw [hterm_apply i hi_le hγ_All P, hterm_apply (i + 1) hi1_le hγ_All P]
          have hbt_step : b_tail i hi_le γ P = b_lay ⟨i, hi_lt⟩ θ P * b_tail (i + 1) hi1_le γ P := by
            dsimp only [b_tail]
            rw [schwartzProdListD_apply, schwartzProdListD_apply]
            have hsub_eq : j - i = (j - (i + 1)) + 1 := by omega
            have hprod_split : (∏ t : Fin (j - i), b_lay ⟨i + t.val, by omega⟩ (γ ⟨i + t.val, by omega⟩) P) =
                b_lay ⟨i, hi_lt⟩ θ P *
                  ∏ t : Fin (j - (i + 1)), b_lay ⟨i + 1 + t.val, by omega⟩ (γ ⟨i + 1 + t.val, by omega⟩) P := by
              let e : Fin ((j - (i + 1)) + 1) ≃ Fin (j - i) := finCongr hsub_eq.symm
              rw [← Equiv.prod_comp e, Fin.prod_univ_succ]
              congr 1
              · simp [e, hγ_θ]
              · refine Finset.prod_congr rfl fun t _ => ?_
                have hidx : (⟨i + (e t.succ).val, by omega⟩ : Fin j) = ⟨i + 1 + t.val, by omega⟩ :=
                  Fin.ext (by simp [e]; omega)
                rw [hidx]
            rw [hprod_split]; ring
          rw [hbt_step]; ring
        rw [heq, norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) (hb_lay_norm ⟨i, hi_lt⟩ hθ P)
      have hpt_next : ∀ P : Param d,
          Real.sqrt (∑ α : {α // α ∈ Pref i hi_le}, ∑ θ ∈ Θ ⟨i, hi_lt⟩, ‖f_step α θ P‖ ^ 2) ≤
            Real.sqrt (∑ α' ∈ Pref (j - step) (Nat.sub_le j step),
              ‖∑ γ ∈ Slice (j - step) (Nat.sub_le j step) α', term (j - step) (Nat.sub_le j step) γ P‖ ^ 2) := by
        intro P
        refine Real.sqrt_le_sqrt ?_
        have hstep1' : ∑ α : {α // α ∈ Pref i hi_le}, ∑ θ ∈ Θ ⟨i, hi_lt⟩, ‖f_step α θ P‖ ^ 2 ≤
            ∑ α : {α // α ∈ Pref i hi_le}, ∑ θ ∈ Θ ⟨i, hi_lt⟩,
              ‖∑ γ ∈ (Slice i hi_le α.1).filter (fun γ => γ ⟨i, hi_lt⟩ = θ), term (i + 1) hi1_le γ P‖ ^ 2 :=
          Finset.sum_le_sum fun α _ => Finset.sum_le_sum fun θ hθ =>
            pow_le_pow_left₀ (norm_nonneg _) (hfactor α θ hθ P) 2
        refine hstep1'.trans (le_of_eq ?_)
        have hcast_aux : ∀ (m : ℕ) (hm : m ≤ j), m = i + 1 →
            (∑ α' ∈ Pref m hm, ‖∑ γ ∈ Slice m hm α', term m hm γ P‖ ^ 2) =
              ∑ α' ∈ Pref (i + 1) hi1_le, ‖∑ γ ∈ Slice (i + 1) hi1_le α', term (i + 1) hi1_le γ P‖ ^ 2 := by
          rintro m hm rfl; rfl
        have hcast := hcast_aux (j - step) (Nat.sub_le j step) hi1_eq.symm
        rw [hcast, Finset.sum_coe_sort (Pref i hi_le) (fun α => ∑ θ ∈ Θ ⟨i, hi_lt⟩,
          ‖∑ γ ∈ (Slice i hi_le α).filter (fun γ => γ ⟨i, hi_lt⟩ = θ), term (i + 1) hi1_le γ P‖ ^ 2)]
        rw [← Finset.sum_product']
        refine Finset.sum_bij (fun (p : (Fin i → Space d) × Space d) _ => Fin.snoc p.1 p.2)
          ?_ ?_ ?_ ?_
        · intro p hp
          rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
          rw [Fintype.mem_piFinset] at hp1 ⊢
          intro r
          refine Fin.lastCases ?_ ?_ r
          · simpa [Fin.snoc_last] using hp2
          · intro r'; simpa [Fin.snoc_castSucc] using hp1 r'
        · intro p₁ _ p₂ _ heq
          refine Prod.ext (funext fun r => ?_) ?_
          · have := congrFun heq r.castSucc; simpa [Fin.snoc_castSucc] using this
          · have := congrFun heq (Fin.last i); simpa [Fin.snoc_last] using this
        · intro α' hα'
          refine ⟨(fun r : Fin i => α' r.castSucc, α' (Fin.last i)), ?_, ?_⟩
          · rw [Finset.mem_product]
            exact ⟨Fintype.mem_piFinset.mpr fun r => Fintype.mem_piFinset.mp hα' r.castSucc,
              Fintype.mem_piFinset.mp hα' (Fin.last i)⟩
          · funext r
            refine Fin.lastCases ?_ ?_ r
            · simp [Fin.snoc_last]
            · intro r'; simp [Fin.snoc_castSucc]
        · intro p _
          refine congrArg (fun S => ‖∑ γ ∈ S, term (i + 1) hi1_le γ P‖ ^ 2) ?_
          ext γ
          simp only [Slice, Finset.mem_filter]
          constructor
          · rintro ⟨⟨hγA, hpref⟩, hlast⟩
            refine ⟨hγA, fun r => ?_⟩
            refine Fin.lastCases ?_ ?_ r
            · simpa [Fin.snoc_last] using hlast
            · intro r'; simpa [Fin.snoc_castSucc] using hpref r'
          · rintro ⟨hγA, hall⟩
            refine ⟨⟨hγA, fun r => ?_⟩, ?_⟩
            · simpa [Fin.snoc_castSucc] using hall r.castSucc
            · simpa [Fin.snoc_last] using hall (Fin.last i)
      have hLHS_eq : (fun P : Param d => Real.sqrt (∑ α ∈ Pref i hi_le,
            ‖∑ γ ∈ Slice i hi_le α, term i hi_le γ P‖ ^ 2)) =
          fun P => Real.sqrt (∑ α : {α // α ∈ Pref i hi_le}, ‖∑ θ ∈ Θ ⟨i, hi_lt⟩, f_step α θ P‖ ^ 2) := by
        funext P; congr 1
        rw [← Finset.sum_coe_sort (Pref i hi_le) (fun α => ‖∑ γ ∈ Slice i hi_le α, term i hi_le γ P‖ ^ 2)]
        exact Finset.sum_congr rfl fun α _ => by rw [hf_sum α P]
      dsimp only
      rw [hLHS_eq]
      have hlD_le_lZ : lLog (D_seq i) ^ (5 / q) ≤ lLog Z ^ (5 / q) := by
        have hD_le_Z' : D_seq i ≤ Z := by
          have h1 := hD_leZ i hi_lt; have h2 := hD_ge10 i hi_lt; nlinarith
        have hlD : lLog (D_seq i) ≤ lLog Z := by
          unfold lLog
          linarith [Real.log_le_log (by linarith [hD_pos ⟨i, hi_lt⟩]) (by linarith : 2 + D_seq i ≤ 2 + Z)]
        have hlD0 : 0 ≤ lLog (D_seq i) := by
          unfold lLog; linarith [Real.log_nonneg (show (1 : ℝ) ≤ 2 + D_seq i by linarith [hD_pos ⟨i, hi_lt⟩])]
        exact Real.rpow_le_rpow hlD0 hlD (by positivity)
      have heLp_mono : eLpNorm (fun P : Param d => Real.sqrt (∑ α : {α // α ∈ Pref i hi_le},
            ∑ θ ∈ Θ ⟨i, hi_lt⟩, ‖f_step α θ P‖ ^ 2)) (ENNReal.ofReal q) volume ≤
          eLpNorm (fun P : Param d => Real.sqrt (∑ α' ∈ Pref (j - step) (Nat.sub_le j step),
            ‖∑ γ ∈ Slice (j - step) (Nat.sub_le j step) α', term (j - step) (Nat.sub_le j step) γ P‖ ^ 2))
            (ENNReal.ofReal q) volume := by
        have hcont_lhs : Continuous (fun P : Param d => Real.sqrt (∑ α : {α // α ∈ Pref i hi_le},
            ∑ θ ∈ Θ ⟨i, hi_lt⟩, ‖f_step α θ P‖ ^ 2)) :=
          (continuous_finsetSum _ fun α _ => continuous_finsetSum _ fun θ _ =>
            (f_step α θ).continuous.norm.pow 2).sqrt
        refine eLpNorm_mono_real hcont_lhs.aestronglyMeasurable fun P => ?_
        rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
        exact hpt_next P
      calc
        eLpNorm (fun P : Param d => Real.sqrt (∑ α : {α // α ∈ Pref i hi_le},
              ‖∑ θ ∈ Θ ⟨i, hi_lt⟩, f_step α θ P‖ ^ 2)) (ENNReal.ofReal q) volume ≤
            ENNReal.ofReal (C_vRS * lLog (D_seq i) ^ (5 / q)) *
              eLpNorm (fun P : Param d => Real.sqrt (∑ α : {α // α ∈ Pref i hi_le},
                ∑ θ ∈ Θ ⟨i, hi_lt⟩, ‖f_step α θ P‖ ^ 2)) (ENNReal.ofReal q) volume := hRS_step
        _ ≤ ENNReal.ofReal (C_vRS * lLog Z ^ (5 / q)) *
              eLpNorm (fun P : Param d => Real.sqrt (∑ α' ∈ Pref (j - step) (Nat.sub_le j step),
                ‖∑ γ ∈ Slice (j - step) (Nat.sub_le j step) α', term (j - step) (Nat.sub_le j step) γ P‖ ^ 2))
                (ENNReal.ofReal q) volume :=
          mul_le_mul (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hlD_le_lZ (by positivity)))
            heLp_mono (by positivity) (by positivity)
        _ ≤ ENNReal.ofReal (C_vRS * lLog Z ^ (5 / q)) *
              (ENNReal.ofReal ((C_vRS * lLog Z ^ (5 / q)) ^ step) *
                eLpNorm (fun P : Param d => Real.sqrt (∑ γ ∈ Allγ,
                  ‖w_Z P * dualExtOp (fun t => φ₁ t) (g_γ γ) P‖ ^ 2)) (ENNReal.ofReal q) volume) :=
          mul_le_mul_of_nonneg_left (ih hstep) (by positivity)
        _ = ENNReal.ofReal ((C_vRS * lLog Z ^ (5 / q)) ^ (step + 1)) *
              eLpNorm (fun P : Param d => Real.sqrt (∑ γ ∈ Allγ,
                ‖w_Z P * dualExtOp (fun t => φ₁ t) (g_γ γ) P‖ ^ 2)) (ENNReal.ofReal q) volume := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), pow_succ']
  let F_V : SchwartzMap (Param d) ℂ := ∑ γ ∈ Allγ, term 0 (Nat.zero_le j) γ
  have hFV_eq : ∀ P : Param d, F_V P = w_Z P *
      ∫ u, star (maskProdD M j P (u : Space d)) *
        (∫ t : ℝ, star (φ (t - piProj (u : Space d) P)) * g (u, t))
        ∂(volume : Measure (Space d)).toSphere := by
    intro P
    have hmask_exp : ∀ u : Space d,
        star (maskProdD M j P u) =
          ∑ γ ∈ Allγ, (lam_full γ u : ℂ) * ∏ r : Fin j, b_lay r (γ r) P := by
      intro u
      have hall : ∀ m (hm : m ≤ j),
          star (maskProdD M m P u) =
            ∑ α ∈ Fintype.piFinset (fun r : Fin m => Θ ⟨r.val, by omega⟩),
              ((∏ r : Fin m, ψ ⟨r.val, by omega⟩ (α r) u : ℝ) : ℂ) *
                ∏ r : Fin m, b_lay ⟨r.val, by omega⟩ (α r) P := by
        intro m
        induction m with
        | zero =>
          intro _
          simp [maskProdD, Fintype.piFinset_univ]
        | succ m ih =>
          intro hmj
          have hm : m ≤ j := Nat.le_of_succ_le hmj
          simp only [maskProdD, star_mul', ih hm]
          have hMm : star (M m P u) =
              ∑ θ ∈ Θ ⟨m, hmj⟩, (ψ ⟨m, hmj⟩ θ u : ℂ) * b_lay ⟨m, hmj⟩ θ P := by
            rw [hM_eq ⟨m, hmj⟩ P u, star_sum]
            refine Finset.sum_congr rfl fun θ hθ => ?_
            rw [star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.star_def,
              hb_lay_apply ⟨m, hmj⟩ hθ P]
          rw [hMm, Finset.sum_mul]
          simp_rw [Finset.mul_sum]
          rw [← Finset.sum_product']
          refine Finset.sum_bij (fun (p : (Fin m → Space d) × Space d) _ => Fin.snoc p.1 p.2)
            ?_ ?_ ?_ ?_
          · intro p hp
            rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
            rw [Fintype.mem_piFinset] at hp1 ⊢
            intro r; refine Fin.lastCases ?_ ?_ r
            · simpa [Fin.snoc_last] using hp2
            · intro r'; simpa [Fin.snoc_castSucc] using hp1 r'
          · intro p₁ _ p₂ _ heq
            refine Prod.ext (funext fun r => ?_) ?_
            · have := congrFun heq r.castSucc; simpa [Fin.snoc_castSucc] using this
            · have := congrFun heq (Fin.last m); simpa [Fin.snoc_last] using this
          · intro α' hα'
            refine ⟨(fun r : Fin m => α' r.castSucc, α' (Fin.last m)), ?_, ?_⟩
            · rw [Finset.mem_product]
              exact ⟨Fintype.mem_piFinset.mpr fun r => Fintype.mem_piFinset.mp hα' r.castSucc,
                Fintype.mem_piFinset.mp hα' (Fin.last m)⟩
            · funext r; refine Fin.lastCases ?_ ?_ r
              · simp [Fin.snoc_last]
              · intro r'; simp [Fin.snoc_castSucc]
          · intro p _
            rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
            simp only [Fin.snoc_last, Fin.snoc_castSucc, Fin.coe_castSucc, Fin.val_last, Complex.ofReal_mul]
            ring
      exact hall j le_rfl
    have hFV_sum : F_V P = ∑ γ ∈ Allγ, w_Z P * (∏ r : Fin j, b_lay r (γ r) P) *
        dualExtOp (fun t => φ₁ t) (g_γ γ) P := by
      simp only [F_V, SchwartzMap.sum_apply]
      refine Finset.sum_congr rfl fun γ hγ => ?_
      rw [hterm_apply 0 (Nat.zero_le j) hγ P]
      dsimp only [b_tail]
      rw [schwartzProdListD_apply]
      congr 2
      have h0 : j - 0 = j := Nat.sub_zero j
      let e : Fin j ≃ Fin (j - 0) := finCongr h0.symm
      rw [← Equiv.prod_comp e]
      refine Finset.prod_congr rfl fun r _ => ?_
      have hidx : (⟨0 + (e r).val, by omega⟩ : Fin j) = r := Fin.ext (by simp [e])
      rw [hidx]
    rw [hFV_sum]
    have hdual_eq : ∀ γ ∈ Allγ, dualExtOp (fun t => φ₁ t) (g_γ γ) P =
        ∫ u, (lam_full γ (u : Space d) : ℂ) *
          (∫ t : ℝ, star (φ (t - piProj (u : Space d) P)) * g (u, t))
          ∂(volume : Measure (Space d)).toSphere := by
      intro γ _
      unfold dualExtOp
      refine integral_congr_ae (Eventually.of_forall fun u => ?_)
      dsimp only
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      dsimp only [g_γ]
      rw [hφ₁_apply, neg_sub]; ring
    have hinner_int : Integrable (fun u : Metric.sphere (0 : Space d) 1 =>
        ∫ t : ℝ, star (φ (t - piProj (u : Space d) P)) * g (u, t)) (volume : Measure (Space d)).toSphere := by
      obtain ⟨Mφ, hMφ⟩ := φ.decay' 0 0
      have hφb : ∀ s : ℝ, ‖φ s‖ ≤ max 0 Mφ := fun s => by
        have := hMφ s; rw [pow_zero, one_mul, norm_iteratedFDeriv_zero] at this
        exact this.trans (le_max_right _ _)
      have hprod_int : Integrable (fun z : Metric.sphere (0 : Space d) 1 × ℝ =>
          star (φ (z.2 - piProj (z.1 : Space d) P)) * g z) (sphereProdMeasD d) := by
        refine (hg_int.norm.const_mul (max 0 Mφ)).mono' ?_ (Eventually.of_forall fun z => ?_)
        · have hc : Continuous (fun z : Metric.sphere (0 : Space d) 1 × ℝ =>
              star (φ (z.2 - piProj (z.1 : Space d) P))) := by
            refine Complex.conjCLE.continuous.comp (φ.continuous.comp (continuous_snd.sub ?_))
            exact continuous_const.add (continuous_const.inner
              (continuous_subtypeVal.comp continuous_fst))
          exact hc.aestronglyMeasurable.mul hg_meas
        · rw [norm_mul, norm_star]; exact mul_le_mul_of_nonneg_right (hφb _) (norm_nonneg _)
      exact hprod_int.integral_prod_left
    have hterm_u_int : ∀ γ ∈ Allγ, Integrable (fun u : Metric.sphere (0 : Space d) 1 =>
        (∏ r : Fin j, b_lay r (γ r) P) * ((lam_full γ (u : Space d) : ℂ) *
          (∫ t : ℝ, star (φ (t - piProj (u : Space d) P)) * g (u, t))))
        (volume : Measure (Space d)).toSphere := by
      intro γ hγ
      refine (hinner_int.norm.const_mul ‖∏ r : Fin j, b_lay r (γ r) P‖).mono' ?_ (Eventually.of_forall fun u => ?_)
      · exact ((Complex.continuous_ofReal.comp ((hlam_cont γ hγ).comp continuous_subtypeVal)).aestronglyMeasurable.mul
          hinner_int.aestronglyMeasurable).const_mul _
      · rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hlam_nn γ hγ _)]
        have hle1 : lam_full γ (u : Space d) ≤ 1 :=
          (Finset.single_le_sum (fun γ' hγ' => hlam_nn γ' hγ' _) hγ).trans (hlam_sum1 _ u.2).le
        exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) hle1) (norm_nonneg _)
    calc
      ∑ γ ∈ Allγ, w_Z P * (∏ r : Fin j, b_lay r (γ r) P) * dualExtOp (fun t => φ₁ t) (g_γ γ) P =
          w_Z P * ∑ γ ∈ Allγ, (∏ r : Fin j, b_lay r (γ r) P) *
            ∫ u, (lam_full γ (u : Space d) : ℂ) *
              (∫ t : ℝ, star (φ (t - piProj (u : Space d) P)) * g (u, t))
              ∂(volume : Measure (Space d)).toSphere := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun γ hγ => by rw [hdual_eq γ hγ]; ring
      _ = w_Z P * ∫ u, ∑ γ ∈ Allγ, (∏ r : Fin j, b_lay r (γ r) P) *
            ((lam_full γ (u : Space d) : ℂ) *
              (∫ t : ℝ, star (φ (t - piProj (u : Space d) P)) * g (u, t)))
            ∂(volume : Measure (Space d)).toSphere := by
        congr 1
        rw [Finset.sum_congr rfl fun γ _ => (integral_const_mul _ _).symm,
          ← integral_finsetSum Allγ hterm_u_int]
      _ = w_Z P * ∫ u, star (maskProdD M j P (u : Space d)) *
            (∫ t : ℝ, star (φ (t - piProj (u : Space d) P)) * g (u, t))
            ∂(volume : Measure (Space d)).toSphere := by
        congr 1
        refine integral_congr_ae (Eventually.of_forall fun u => ?_)
        dsimp only
        rw [hmask_exp (u : Space d), Finset.sum_mul]
        exact Finset.sum_congr rfl fun γ _ => by ring
  have hFV_Lq : eLpNorm (fun P : Param d => F_V P) (ENNReal.ofReal q) volume ≤
      ENNReal.ofReal ((C_vRS ^ k * C_vE) * lLog Z ^ ((2 + 5 * (k : ℝ)) / q)) *
        eLpNorm g (ENNReal.ofReal q) (sphereProdMeasD d) := by
    have h0 := hBackInd j le_rfl
    have h0_lhs : (fun P : Param d => Real.sqrt (∑ α ∈ Pref (j - j) (Nat.sub_le j j),
          ‖∑ γ ∈ Slice (j - j) (Nat.sub_le j j) α, term (j - j) (Nat.sub_le j j) γ P‖ ^ 2)) =
        fun P => ‖F_V P‖ := by
      funext P
      have hj0 : j - j = 0 := Nat.sub_self j
      have hrew : (∑ α ∈ Pref (j - j) (Nat.sub_le j j),
            ‖∑ γ ∈ Slice (j - j) (Nat.sub_le j j) α, term (j - j) (Nat.sub_le j j) γ P‖ ^ 2) =
          ‖F_V P‖ ^ 2 := by
        have h1 : Pref 0 (Nat.zero_le j) = {Fin.elim0} := by
          ext α; simp only [Pref, Fintype.mem_piFinset, Finset.mem_singleton]
          exact ⟨fun _ => funext fun r => Fin.elim0 r, fun _ r => Fin.elim0 r⟩
        have h2 : Slice 0 (Nat.zero_le j) Fin.elim0 = Allγ := by
          ext γ; simp only [Slice, Finset.mem_filter, and_iff_left_iff_imp]
          intro _ r; exact Fin.elim0 r
        have hcast_aux : ∀ (m : ℕ) (hm : m ≤ j), m = 0 →
            (∑ α ∈ Pref m hm, ‖∑ γ ∈ Slice m hm α, term m hm γ P‖ ^ 2) =
              ∑ α ∈ Pref 0 (Nat.zero_le j), ‖∑ γ ∈ Slice 0 (Nat.zero_le j) α, term 0 (Nat.zero_le j) γ P‖ ^ 2 := by
          rintro m hm rfl; rfl
        have hcast := hcast_aux (j - j) (Nat.sub_le j j) hj0
        rw [hcast, h1, Finset.sum_singleton, h2]
        simp [F_V]
      rw [hrew, Real.sqrt_sq (norm_nonneg _)]
    have h0_eq : eLpNorm (fun P : Param d => F_V P) (ENNReal.ofReal q) volume =
        eLpNorm (fun P : Param d => ‖F_V P‖) (ENNReal.ofReal q) volume :=
      (eLpNorm_norm (fun P : Param d => F_V P) F_V.continuous.aestronglyMeasurable).symm
    rw [h0_eq, ← h0_lhs]
    refine h0.trans ?_
    have hvE_step := hvE Z P₀ hZ (ι := {γ // γ ∈ Allγ}) (fun γ => lam_full γ.1)
      (fun γ => hlam_cont γ.1 γ.2)
      (fun u hu => by
        rw [Finset.sum_coe_sort Allγ (fun γ => (lam_full γ u) ^ 2)]
        exact hlam_sq_sum u hu)
      g hg_meas hg_int
    have hsum_att : (fun P : Param d => Real.sqrt (∑ γ ∈ Allγ,
          ‖w_Z P * dualExtOp (fun t => φ₁ t) (g_γ γ) P‖ ^ 2)) =
        fun P => Real.sqrt (∑ γ : {γ // γ ∈ Allγ},
          ‖w ((1 / Z) • (P - P₀)) * dualExtOp (fun t => φ₁ t) (fun z => g z * (lam_full γ.1 (z.1 : Space d) : ℂ)) P‖ ^ 2) := by
      funext P; congr 1
      exact (Finset.sum_coe_sort Allγ (fun γ => ‖w_Z P * dualExtOp (fun t => φ₁ t) (g_γ γ) P‖ ^ 2)).symm
    rw [hsum_att]
    refine (mul_le_mul_of_nonneg_left hvE_step (by positivity)).trans ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    refine mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) (by positivity)
    rw [mul_pow, ← Real.rpow_natCast (lLog Z ^ (5 / q)) j,
      ← Real.rpow_mul (le_trans zero_le_one hlZ_ge1)]
    have hCpow : C_vRS ^ j ≤ C_vRS ^ k := pow_le_pow_right₀ hCvRS_ge1 hjk
    have hlpow : lLog Z ^ ((5 / q) * (j : ℝ)) * lLog Z ^ (2 / q) ≤
        lLog Z ^ ((2 + 5 * (k : ℝ)) / q) := by
      rw [← Real.rpow_add (lt_of_lt_of_le zero_lt_one hlZ_ge1)]
      refine Real.rpow_le_rpow_of_exponent_le hlZ_ge1 ?_
      have hjk_r : (j : ℝ) ≤ (k : ℝ) := by exact_mod_cast hjk
      have : (5 / q) * (j : ℝ) + 2 / q = (2 + 5 * (j : ℝ)) / q := by ring
      rw [this]
      exact div_le_div_of_nonneg_right (by linarith) hq0.le
    calc
      C_vRS ^ j * lLog Z ^ ((5 / q) * (j : ℝ)) * (C_vE * lLog Z ^ (2 / q)) =
          (C_vRS ^ j * C_vE) * (lLog Z ^ ((5 / q) * (j : ℝ)) * lLog Z ^ (2 / q)) := by ring
      _ ≤ (C_vRS ^ k * C_vE) * lLog Z ^ ((2 + 5 * (k : ℝ)) / q) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hCpow (by positivity)) hlpow (by positivity) (by positivity)
  have hFV_supp : ∀ ξ : Space d, ∀ τ : ℝ, fourierD (fun P => F_V P) ξ τ ≠ 0 →
      ‖ξ‖ ≤ 2 * C_rad ∧ |τ| ≤ 2 * C_rad := by
    intro ξ τ hne
    have hlin : fourierD (fun P => F_V P) ξ τ =
        ∑ γ ∈ Allγ, fourierD (fun P => term 0 (Nat.zero_le j) γ P) ξ τ := by
      unfold fourierD
      have heq : (fun P : Param d => F_V P * ePhase (-(inner ℝ P.1 ξ + P.2 * τ))) =
          fun P => ∑ γ ∈ Allγ, term 0 (Nat.zero_le j) γ P * ePhase (-(inner ℝ P.1 ξ + P.2 * τ)) := by
        funext P; simp [F_V, Finset.sum_mul]
      rw [heq, integral_finsetSum]
      intro γ _
      refine (schwartz_paramD_integrable (term 0 (Nat.zero_le j) γ)).norm.mono' ?_
        (Eventually.of_forall fun P => ?_)
      · exact ((term 0 (Nat.zero_le j) γ).continuous.mul (continuous_ePhase'.comp
          (((continuous_fst.inner continuous_const).add (continuous_snd.mul continuous_const)).neg))).aestronglyMeasurable
      · rw [norm_mul, norm_ePhase', mul_one]
    rw [hlin] at hne
    have hex : ∃ γ ∈ Allγ, fourierD (fun P => term 0 (Nat.zero_le j) γ P) ξ τ ≠ 0 := by
      by_contra hall; push Not at hall; exact hne (Finset.sum_eq_zero hall)
    rcases hex with ⟨γ, hγ, hγ_ne⟩
    cases hj : j with
    | zero =>
      have hne' : fourierD (fun P => w_Z P * dualExtOp (fun t => φ₁ t) (g_γ γ) P) ξ τ ≠ 0 := by
        convert hγ_ne using 1
        unfold fourierD
        refine integral_congr_ae (Eventually.of_forall fun P => ?_)
        dsimp only
        rw [hterm_apply 0 (Nat.zero_le j) hγ P]
        dsimp only [b_tail]
        rw [schwartzProdListD_apply]
        have h0 : j - 0 = 0 := by omega
        simp [Finset.prod_eq_one (f := fun t : Fin (j - 0) => _) (fun t _ => (Fin.elim0 (h0 ▸ t)))]
      obtain ⟨z, ρ, _, hφ₁_ne, hw_ne⟩ :=
        fourierD_schwartz_mul_dualExtOp_supp w_Z φ₁ (g_γ γ) (hgγ_meas γ hγ) (hgγ_int γ hγ) ξ τ hne'
      obtain ⟨hρ_lo, hρ_hi⟩ := hφ₁_supp_band ρ hφ₁_ne
      obtain ⟨hξw, hτw⟩ := fourierD_windowScaled_supp hZ_pos P₀ w hw_supp (ξ - ρ • (z.1 : Space d)) (τ - ρ) hw_ne
      have hδ_le_c : δ ≤ c := by
        dsimp only [δ]; exact div_le_self hc.le (by linarith [show (0 : ℝ) ≤ (k : ℝ) from Nat.cast_nonneg k])
      have hδZ : δ / Z ≤ c := (div_le_self hδ_pos.le (by linarith)).trans hδ_le_c
      have hz_norm : ‖(z.1 : Space d)‖ = 1 := by simp [Metric.mem_sphere, dist_zero_right]
      have hξ_bd : ‖ξ‖ ≤ C_b + c := by
        have htri : ‖ξ‖ ≤ ‖ξ - ρ • (z.1 : Space d)‖ + ‖ρ • (z.1 : Space d)‖ := by
          have : ξ = (ξ - ρ • (z.1 : Space d)) + ρ • (z.1 : Space d) := by abel
          calc ‖ξ‖ = ‖(ξ - ρ • (z.1 : Space d)) + ρ • (z.1 : Space d)‖ := by rw [← this]
            _ ≤ _ := norm_add_le _ _
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith), hz_norm, mul_one] at htri
        linarith
      have hτ_bd : |τ| ≤ C_b + c := by
        have htri : |τ| ≤ |τ - ρ| + |ρ| := by
          have : τ = (τ - ρ) + ρ := by ring
          calc |τ| = |(τ - ρ) + ρ| := by rw [← this]
            _ ≤ _ := abs_add_le _ _
        rw [abs_of_pos (show 0 < ρ by linarith)] at htri
        linarith
      have hC1 : 100 * (C_b + 1) ^ 2 ≤ C_rad := le_max_left _ _
      exact ⟨by nlinarith [hξ_bd, hC1, hc, hcb], by nlinarith [hτ_bd, hC1, hc, hcb]⟩
    | succ j' =>
      have hpos : 0 < j := by omega
      obtain ⟨_, hξ_le, _, hτ_diff⟩ := hterm_supp_cone 0 hpos hγ ξ τ hγ_ne
      have hτ_le : |τ| ≤ 2 * C_rad := by
        have h1 : |τ| - ‖ξ‖ ≤ |τ - ‖ξ‖| := by
          have := abs_sub_abs_le_abs_sub τ ‖ξ‖
          rw [abs_of_nonneg (norm_nonneg ξ)] at this; exact this
        have h2 : C_rad / (D_seq 0) ^ 2 ≤ C_rad / 100 := by
          have hD100 : (100 : ℝ) ≤ (D_seq 0) ^ 2 := by have := hD_ge10 0 hpos; nlinarith
          exact div_le_div_of_nonneg_left (by linarith [hc, hCrad_gt]) (by norm_num) hD100
        linarith [h1, h2, hξ_le, hτ_diff, hc, hCrad_gt]
      exact ⟨by linarith [hξ_le, hc, hCrad_gt], hτ_le⟩
  have hsamp_step := hsamp S hsep F_V hFV_supp
  have hV_le_FV : ∑ P ∈ S, ‖∫ u, star (maskProdD M j P (u : Space d)) *
        (∫ t : ℝ, star (φ (t - piProj (u : Space d) P)) * g (u, t))
        ∂(volume : Measure (Space d)).toSphere‖ ^ q ≤
      ∑ P ∈ S, ‖F_V P‖ ^ q := by
    refine Finset.sum_le_sum fun P hP => ?_
    rw [hFV_eq P, norm_mul]
    have hP_scaled : (1 / Z) • (P - P₀) ∈ paramBall (0 : Param d) 1 := by
      have hPb : euclidParamNorm (P - P₀) < Z := by simpa [paramBall] using hS_ball P hP
      simp only [paramBall, sub_zero, Set.mem_setOf_eq]
      have heq : euclidParamNorm ((1 / Z) • (P - P₀)) = (1 / Z) * euclidParamNorm (P - P₀) := by
        unfold euclidParamNorm
        simp only [Prod.smul_fst, Prod.smul_snd, norm_smul, Real.norm_eq_abs,
          abs_of_pos (one_div_pos.mpr hZ_pos), smul_eq_mul]
        rw [mul_pow, mul_pow, ← mul_add, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
      rw [heq, one_div, inv_mul_lt_iff₀ hZ_pos, mul_one]
      exact hPb
    have hw1 : 1 ≤ ‖w_Z P‖ := hw_ge1 _ hP_scaled
    exact Real.rpow_le_rpow (norm_nonneg _) (le_mul_of_one_le_left (norm_nonneg _) hw1) hq0.le
  have hFVq_int : Integrable (fun W : Param d => ‖F_V W‖ ^ q) volume := by
    obtain ⟨C, hC⟩ := F_V.decay' 0 0
    have hM : ∀ W : Param d, ‖F_V W‖ ≤ max 0 C := fun W => by
      have := hC W; rw [pow_zero, one_mul, norm_iteratedFDeriv_zero] at this
      exact this.trans (le_max_right _ _)
    refine ((schwartz_paramD_integrable F_V).norm.const_mul ((max 0 C) ^ (q - 1))).mono'
      (F_V.continuous.norm.rpow_const (fun _ => Or.inr hq0.le)).aestronglyMeasurable
      (Eventually.of_forall fun W => ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    by_cases h0 : ‖F_V W‖ = 0
    · rw [h0, Real.zero_rpow hq0.ne', mul_zero]
    · have hpos : 0 < ‖F_V W‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      have hqm1 : ‖F_V W‖ ^ (q - 1) ≤ (max 0 C) ^ (q - 1) :=
        Real.rpow_le_rpow (norm_nonneg _) (hM W) (by linarith)
      calc ‖F_V W‖ ^ q = ‖F_V W‖ ^ (q - 1) * ‖F_V W‖ := by
            conv_lhs => rw [show q = (q - 1) + 1 by ring, Real.rpow_add hpos, Real.rpow_one]
        _ ≤ (max 0 C) ^ (q - 1) * ‖F_V W‖ := mul_le_mul_of_nonneg_right hqm1 (norm_nonneg _)
  have hq_ne0 : ENNReal.ofReal q ≠ 0 := by rw [ne_eq, ENNReal.ofReal_eq_zero]; linarith
  have hq_netop : ENNReal.ofReal q ≠ ⊤ := ENNReal.ofReal_ne_top
  have hFV_int_eq : ENNReal.ofReal (∫ W : Param d, ‖F_V W‖ ^ q) =
      (eLpNorm (fun P : Param d => F_V P) (ENNReal.ofReal q) volume) ^ q := by
    rw [ofReal_integral_eq_lintegral_ofReal hFVq_int
        (Eventually.of_forall fun _ => Real.rpow_nonneg (norm_nonneg _) _),
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hq_ne0 hq_netop F_V.continuous.aestronglyMeasurable,
      ENNReal.toReal_ofReal hq0.le,
      ← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne', ENNReal.rpow_one]
    refine lintegral_congr fun W => ?_
    rw [← ofReal_norm_eq_eNorm', ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq0.le]
  have hFV_Lq_pow : (eLpNorm (fun P : Param d => F_V P) (ENNReal.ofReal q) volume) ^ q ≤
      ENNReal.ofReal (((C_vRS ^ k * C_vE) * lLog Z ^ ((2 + 5 * (k : ℝ)) / q)) ^ q) *
        (eLpNorm g (ENNReal.ofReal q) (sphereProdMeasD d)) ^ q := by
    have hp := ENNReal.rpow_le_rpow hFV_Lq hq0.le
    rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le,
      ENNReal.ofReal_rpow_of_nonneg (by positivity) hq0.le] at hp
    exact hp
  have hFV_real_le : ∫ W : Param d, ‖F_V W‖ ^ q ≤
      ((C_vRS ^ k * C_vE) * lLog Z ^ ((2 + 5 * (k : ℝ)) / q)) ^ q *
        ((eLpNorm g (ENNReal.ofReal q) (sphereProdMeasD d)) ^ q).toReal := by
    have hgq_ne_top : (eLpNorm g (ENNReal.ofReal q) (sphereProdMeasD d)) ^ q ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg hq0.le hg_fin
    rw [← ENNReal.ofReal_toReal hgq_ne_top, ← ENNReal.ofReal_mul (by positivity), ← hFV_int_eq] at hFV_Lq_pow
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hFV_Lq_pow
  calc
    ∑ P ∈ S, ‖∫ u, star (maskProdD M j P (u : Space d)) *
          (∫ t : ℝ, star (φ (t - piProj (u : Space d) P)) * g (u, t))
          ∂(volume : Measure (Space d)).toSphere‖ ^ q ≤
        ∑ P ∈ S, ‖F_V P‖ ^ q := hV_le_FV
    _ ≤ C_samp ^ q * ∫ W : Param d, ‖F_V W‖ ^ q := hsamp_step
    _ ≤ C_samp ^ q * (((C_vRS ^ k * C_vE) * lLog Z ^ ((2 + 5 * (k : ℝ)) / q)) ^ q *
          ((eLpNorm g (ENNReal.ofReal q) (sphereProdMeasD d)) ^ q).toReal) :=
      mul_le_mul_of_nonneg_left hFV_real_le (by positivity)
    _ = K ^ q * ((eLpNorm g (ENNReal.ofReal q) (sphereProdMeasD d)) ^ q).toReal := by
      dsimp only [K, C_RS]
      rw [← mul_assoc, ← Real.mul_rpow (by positivity) (by positivity)]
      congr 2; ring

private lemma isWavepacketLayerD_conj {d : ℕ} {C_cap : ℕ → ℝ} {D δ : ℝ}
    {M : Param d → Space d → ℂ} (hM : IsWavepacketLayerD C_cap D δ M) :
    IsWavepacketLayerD C_cap D δ (fun P u => star (M P u)) := by
  rcases hM with ⟨Θ, ψ, Γ, hΘ, hψ_cd, hψ_nn, hψ_supp, hψ_le, hψ_eq, hψ_der, hΓ_norm, hΓ_supp, hM_eq⟩
  refine ⟨Θ, ψ, fun θ => schwartzConj (Γ θ), hΘ, hψ_cd, hψ_nn, hψ_supp, hψ_le, hψ_eq, hψ_der, ?_, ?_, ?_⟩
  · intro θ hθ w
    change ‖star (Γ θ w)‖ ≤ 1
    rw [norm_star]; exact hΓ_norm θ hθ w
  · intro θ hθ ξ τ hne
    have hft : (∫ w : Space d × ℝ, schwartzConj (Γ θ) w * ePhase (-(inner ℝ w.1 ξ + w.2 * τ))) =
        star (∫ w : Space d × ℝ, Γ θ w * ePhase (-(inner ℝ w.1 (-ξ) + w.2 * (-τ)))) := by
      have hint : Integrable (fun w : Space d × ℝ => Γ θ w * ePhase (-(inner ℝ w.1 (-ξ) + w.2 * (-τ)))) volume := by
        refine (schwartz_paramD_integrable (Γ θ)).norm.mono' ?_ (Eventually.of_forall fun w => ?_)
        · exact ((Γ θ).continuous.mul (continuous_ePhase'.comp
            (((continuous_fst.inner continuous_const).add (continuous_snd.mul continuous_const)).neg))).aestronglyMeasurable
        · rw [norm_mul, norm_ePhase', mul_one]
      have hcomm := Complex.conjCLE.toContinuousLinearMap.integral_comp_comm hint
      have heq : (fun w : Space d × ℝ => schwartzConj (Γ θ) w * ePhase (-(inner ℝ w.1 ξ + w.2 * τ))) =
          fun w => Complex.conjCLE.toContinuousLinearMap (Γ θ w * ePhase (-(inner ℝ w.1 (-ξ) + w.2 * (-τ)))) := by
        funext w
        change star (Γ θ w) * ePhase (-(inner ℝ w.1 ξ + w.2 * τ)) =
          star (Γ θ w * ePhase (-(inner ℝ w.1 (-ξ) + w.2 * (-τ))))
        rw [star_mul', ← ePhase_neg', inner_neg_right]
        congr 2; ring
      rw [heq, hcomm]; rfl
    rw [hft] at hne
    have hne' : (∫ w : Space d × ℝ, Γ θ w * ePhase (-(inner ℝ w.1 (-ξ) + w.2 * (-τ)))) ≠ 0 :=
      fun h0 => hne (by rw [h0, star_zero])
    obtain ⟨h1, h2⟩ := hΓ_supp θ hθ (-ξ) (-τ) hne'
    rw [norm_neg] at h1; rw [abs_neg] at h2
    exact ⟨h1, h2⟩
  · intro P u
    dsimp only
    rw [hM_eq P u, star_sum]
    refine Finset.sum_congr rfl fun θ _ => ?_
    rw [star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.star_def]
    rfl

private lemma lem_3_2_iterated_RS_d (d : ℕ) (hd : 3 ≤ d)
    (hEphi : LocalEphiProp d)
    (hRS : ConeReverseSquareFunction d)
    (φ : SchwartzMap ℝ ℂ)
    (hφ_supp : HasCompactSupport (fun ρ : ℝ => ∫ t : ℝ, φ t * ePhase (-(t * ρ))))
    (hφ_zero : (0 : ℝ) ∉ tsupport (fun ρ : ℝ => ∫ t : ℝ, φ t * ePhase (-(t * ρ))))
    (C_cap : ℕ → ℝ) (hC_cap : ∀ m : ℕ, 1 ≤ C_cap m)
    (k : ℕ) :
    ∃ (δ C_RS p_RS : ℝ), 0 < δ ∧ 1 ≤ C_RS ∧ 0 < p_RS ∧
      ∀ (j : ℕ), j ≤ k →
        ∀ (D_seq : ℕ → ℝ) (M : ℕ → Param d → Space d → ℂ),
          (∀ r < j, 10 ≤ D_seq r) →
          (∀ r₁ < j, ∀ r₂ < j, r₁ < r₂ → (D_seq r₁) ^ (2 : ℕ) ≤ D_seq r₂) →
          (∀ r < j, IsWavepacketLayerD C_cap (D_seq r) δ (M r)) →
          ∀ (Z : ℝ) (P₀ : Param d) (S : Finset (Param d)) (a : Param d → ℂ),
            2 ≤ Z →
            (∀ r < j, (D_seq r) ^ (2 : ℕ) ≤ Z) →
            IsParamSeparated 1 S →
            (∀ P ∈ S, P ∈ paramBall P₀ Z) →
            (∀ P ∈ S, ‖a P‖ ≤ 1) →
            eLpNorm
              (flattenedWaveSumD S a (fun t => φ t) (maskProdD M j))
              (ENNReal.ofReal (pCrit d)) (sphereProdMeasD d) ≤
            ENNReal.ofReal (C_RS * lLog Z ^ p_RS * (S.card : ℝ) ^ (1 / pCrit d)) := by
  have hp1 : 1 < pCrit d := (pCrit_bounds_hd hd).1
  have hq0 : 0 < qCrit d := by linarith [(qCrit_bounds hd).1]
  obtain ⟨c, C_b, φ_pos, φ_neg, hc, hcb, hφ_split, hpos_supp, hneg_supp⟩ :=
    schwartz_split_pos_neg_d φ hφ_supp hφ_zero
  let φ_neg_c : SchwartzMap ℝ ℂ := schwartzConj φ_neg
  have hneg_c_supp : ∀ ρ : ℝ, fourier1 (fun t => φ_neg_c t) ρ ≠ 0 → c ≤ ρ ∧ ρ ≤ C_b := by
    intro ρ hne
    have hft : fourier1 (fun t => φ_neg_c t) ρ = star (fourier1 (fun t => φ_neg t) (-ρ)) := by
      unfold fourier1
      have hint : Integrable (fun t : ℝ => φ_neg t * ePhase (-(t * (-ρ)))) volume := by
        refine φ_neg.integrable.norm.mono' ?_ (Eventually.of_forall fun t => ?_)
        · exact (φ_neg.continuous.mul (continuous_ePhase'.comp (continuous_id.mul continuous_const).neg)).aestronglyMeasurable
        · rw [norm_mul, norm_ePhase', mul_one]
      have hcomm := Complex.conjCLE.toContinuousLinearMap.integral_comp_comm hint
      have heq : (fun t : ℝ => φ_neg_c t * ePhase (-(t * ρ))) =
          fun t => Complex.conjCLE.toContinuousLinearMap (φ_neg t * ePhase (-(t * (-ρ)))) := by
        funext t
        change star (φ_neg t) * ePhase (-(t * ρ)) = star (φ_neg t * ePhase (-(t * (-ρ))))
        rw [star_mul', ← ePhase_neg']; congr 2; ring
      rw [heq, hcomm]; rfl
    rw [hft] at hne
    have hne' : fourier1 (fun t => φ_neg t) (-ρ) ≠ 0 := fun h0 => hne (by simp [h0])
    obtain ⟨h1, h2⟩ := hneg_supp (-ρ) hne'
    exact ⟨by linarith, by linarith⟩
  obtain ⟨C_pos, hCpos_ge1, hbound_pos⟩ :=
    lem_3_2_iterated_RS_d_pos d hd hEphi hRS c C_b hc hcb φ_pos hpos_supp C_cap hC_cap k
  obtain ⟨C_neg, hCneg_ge1, hbound_neg⟩ :=
    lem_3_2_iterated_RS_d_pos d hd hEphi hRS c C_b hc hcb φ_neg_c hneg_c_supp C_cap hC_cap k
  let δ : ℝ := c / (100 * ((k : ℝ) + 2))
  let p_RS : ℝ := (2 + 5 * (k : ℝ)) / qCrit d
  refine ⟨δ, C_pos + C_neg, p_RS, by positivity, by linarith, by positivity, ?_⟩
  intro j hjk D_seq M hD_ge10 hD_sq hM_layers Z P₀ S a hZ hD_leZ hsep hS_ball ha
  have hpos := hbound_pos j hjk D_seq M hD_ge10 hD_sq hM_layers Z P₀ S a hZ hD_leZ hsep hS_ball ha
  have hneg_raw := hbound_neg j hjk D_seq (fun r P u => star (M r P u)) hD_ge10 hD_sq
    (fun r hr => isWavepacketLayerD_conj (hM_layers r hr))
    Z P₀ S (fun P => star (a P)) hZ hD_leZ hsep hS_ball (fun P hP => by rw [norm_star]; exact ha P hP)
  have hM_cont : ∀ P, Continuous (maskProdD M j P) := by
    have hall : ∀ m ≤ j, ∀ P, Continuous (maskProdD M m P) := by
      intro m; induction m with
      | zero => intro _ _; exact continuous_const
      | succ m ih =>
        intro hmj P
        obtain ⟨Θ, ψ, Γ, _, hψ_cd, _, _, _, _, _, _, _, hM_eq⟩ := hM_layers m hmj
        have hcur : Continuous (M m P) := by
          have : M m P = fun u => ∑ θ ∈ Θ, (ψ θ u : ℂ) * Γ θ (chartL' (D_seq m) θ P) :=
            funext fun u => hM_eq P u
          rw [this]
          exact continuous_finsetSum Θ fun θ hθ =>
            (Complex.continuous_ofReal.comp (hψ_cd θ hθ).continuous).mul continuous_const
        exact (ih (Nat.le_of_succ_le hmj) P).mul hcur
    exact hall j le_rfl
  have hcont_f : ∀ ψ₁ : SchwartzMap ℝ ℂ,
      Continuous (flattenedWaveSumD S a (fun t => ψ₁ t) (maskProdD M j)) := fun ψ₁ => by
    refine continuous_finsetSum S fun P _ => ?_
    have hu : Continuous (fun z : Metric.sphere (0 : Space d) 1 × ℝ => (z.1 : Space d)) :=
      continuous_subtypeVal.comp continuous_fst
    have hpi : Continuous (fun z : Metric.sphere (0 : Space d) 1 × ℝ => piProj (z.1 : Space d) P) := by
      unfold piProj; exact continuous_const.add (continuous_const.inner hu)
    exact (continuous_const.mul ((hM_cont P).comp hu)).mul
      (ψ₁.continuous.comp (continuous_snd.sub hpi))
  have hmask_star : ∀ m P u, maskProdD (fun r P u => star (M r P u)) m P u = star (maskProdD M m P u) := by
    intro m; induction m with
    | zero => intro _ _; simp [maskProdD]
    | succ m ih => intro P u; simp only [maskProdD, ih, star_mul']
  have hneg : eLpNorm (flattenedWaveSumD S a (fun t => φ_neg t) (maskProdD M j))
        (ENNReal.ofReal (pCrit d)) (sphereProdMeasD d) ≤
      ENNReal.ofReal (C_neg * lLog Z ^ p_RS * (S.card : ℝ) ^ (1 / pCrit d)) := by
    have hstar_eq : flattenedWaveSumD S (fun P => star (a P)) (fun t => φ_neg_c t)
          (maskProdD (fun r P u => star (M r P u)) j) =
        fun z => star (flattenedWaveSumD S a (fun t => φ_neg t) (maskProdD M j) z) := by
      funext z
      unfold flattenedWaveSumD
      rw [star_sum]
      refine Finset.sum_congr rfl fun P _ => ?_
      rw [star_mul', star_mul', hmask_star]
      rfl
    have hnorm_eq : ∀ z, ‖flattenedWaveSumD S a (fun t => φ_neg t) (maskProdD M j) z‖ =
        ‖flattenedWaveSumD S (fun P => star (a P)) (fun t => φ_neg_c t)
          (maskProdD (fun r P u => star (M r P u)) j) z‖ := fun z => by
      rw [hstar_eq, norm_star]
    have hle : eLpNorm (flattenedWaveSumD S a (fun t => φ_neg t) (maskProdD M j))
          (ENNReal.ofReal (pCrit d)) (sphereProdMeasD d) ≤
        eLpNorm (flattenedWaveSumD S (fun P => star (a P)) (fun t => φ_neg_c t)
          (maskProdD (fun r P u => star (M r P u)) j)) (ENNReal.ofReal (pCrit d)) (sphereProdMeasD d) := by
      refine eLpNorm_mono_eNorm (hcont_f φ_neg).aestronglyMeasurable fun z => ?_
      rw [← ofReal_norm_eq_eNorm', ← ofReal_norm_eq_eNorm', hnorm_eq z]
    exact hle.trans hneg_raw
  have hsplit_fn : flattenedWaveSumD S a (fun t => φ t) (maskProdD M j) =
      flattenedWaveSumD S a (fun t => φ_pos t) (maskProdD M j) +
      flattenedWaveSumD S a (fun t => φ_neg t) (maskProdD M j) := by
    funext z
    simp only [Pi.add_apply, flattenedWaveSumD, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun P _ => ?_
    rw [hφ_split]; ring
  have h1le : (1 : ENNReal) ≤ ENNReal.ofReal (pCrit d) := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp1.le
  have hlZ0 : 0 ≤ lLog Z := by
    unfold lLog; linarith [Real.log_nonneg (show (1 : ℝ) ≤ 2 + Z by linarith)]
  rw [hsplit_fn]
  refine (eLpNorm_add_le h1le).trans ?_
  refine (add_le_add hpos hneg).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  ring

end

end RSHD
end
