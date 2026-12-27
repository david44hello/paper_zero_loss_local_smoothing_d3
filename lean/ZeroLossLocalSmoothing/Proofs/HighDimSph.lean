-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ZeroLossLocalSmoothing.Proofs.HighDimCaps
import all ZeroLossLocalSmoothing.Proofs.HighDimCaps
public import ZeroLossLocalSmoothing.Proofs.HighDimKernel
import all ZeroLossLocalSmoothing.Proofs.HighDimKernel
public import ZeroLossLocalSmoothing.Proofs.HighDimAssembly
import all ZeroLossLocalSmoothing.Proofs.HighDimAssembly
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

@[expose] public section

open Finset MeasureTheory Set
open scoped ENNReal ContDiff Topology

namespace ZeroLossLocalSmoothing.Proofs

noncomputable section

/-! ### Profiles, angular masks, lattice cubes, weights -/

/-- The one-dimensional profile `φ` of Lemma 2.2. -/
private def profile (d : ℕ) (χ : ℝ → ℂ) (t : ℝ) : ℂ :=
  ePhase (-((d : ℝ) - 1) / 8) * ∫ ρ in Set.Ioi (0 : ℝ), χ ρ * ePhase (ρ * t)

/-- Angular masks that are smooth at angular scale `D⁻¹`, with constants `Cb`. -/
private def MaskReg {d : ℕ} (Cb : ℕ → ℝ) (D : ℝ) (β : Param d → Space d → ℂ) : Prop :=
  ∀ P : Param d, ContDiff ℝ (∞ : WithTop ℕ∞) (β P) ∧
    ∀ (j : ℕ) (u : Space d), ‖iteratedFDeriv ℝ j (β P) u‖ ≤ Cb j * D ^ j

/-- Physical-space wave sum with angular masks. -/
private def maskedSum (d : ℕ) (χ : ℝ → ℂ) (a : Param d → ℂ) (β : Param d → Space d → ℂ)
    (T : Finset (Param d)) (x : Space d) : ℂ :=
  ∑ P ∈ T, a P * (β P (‖x - P.1‖⁻¹ • (x - P.1)) * profile d χ (‖x - P.1‖ - P.2))

/-- Flattened wave sum `H(u, t) = ∑ a_P β(P, u) φ(t - π_u P)` on `𝕊^{d-1} × ℝ`. -/
private def flatSum (d : ℕ) (χ : ℝ → ℂ) (a : Param d → ℂ) (β : Param d → Space d → ℂ)
    (T : Finset (Param d)) (z : Metric.sphere (0 : Space d) 1 × ℝ) : ℂ :=
  ∑ P ∈ T, a P * (β P (z.1 : Space d) * profile d χ (z.2 - piProj (z.1 : Space d) P))

/-- Index of the lattice cube of side `X` in `ℝ^{d+1}` that contains `P`. -/
private def cubeIdx {d : ℕ} (X : ℝ) (P : Param d) : (Fin d → ℤ) × ℤ :=
  (fun i => ⌊P.1 i / X⌋, ⌊P.2 / X⌋)

/-- The weight `∑_m 2^{m(d-1)} #S_m`. -/
private def wt (d : ℕ) (scales : Finset ℕ) (S : ℕ → Finset (Param d)) : ℝ :=
  ∑ m ∈ scales, ((2 : ℝ) ^ m) ^ (d - 1) * ((S m).card : ℝ)

/-- The hypotheses of `MasterDistEst` on the parameter sets. -/
private def DataOK {d : ℕ} (U : ℝ) (scales : Finset ℕ) (S : ℕ → Finset (Param d)) : Prop :=
  ∀ m ∈ scales,
    IsParamSeparated 1 (S m) ∧
    (∀ P ∈ S m, (2 : ℝ) ^ m ≤ P.2 ∧ P.2 < 2 * (2 : ℝ) ^ m) ∧
    FrostmanBallBound (2 * U) ((2 : ℝ) ^ m) (S m)

/-! ### The three open analytic points -/

/-- **OPEN 1 (Proposition 3.3, Regime II local density iteration).** The scales depend only on
`V, E` (and `k, B, ε, χ`); the masks may depend on the set `T` and on the coefficients. -/
private lemma local_iteration (d : ℕ) (hd : 4 ≤ d)
    (hLS : CriticalAnnularLocalSmoothing d) (hRS : ConeReverseSquareFunction d)
    (hEphi : LocalEphiProp d) (χ : ℝ → ℂ)
    (hχ1 : ContDiff ℝ (∞ : WithTop ℕ∞) χ) (hχ2 : HasCompactSupport χ)
    (hχ3 : tsupport χ ⊆ Ioi (0 : ℝ))
    (k : ℕ) (B ε : ℝ) (hB : 10 ≤ B) (hε : 0 < ε) :
    ∃ (Cb : ℕ → ℝ) (C0 M C : ℝ), 1 ≤ C0 ∧ 0 ≤ M ∧ 1 ≤ C ∧
      ∀ V E : ℝ, 2 ≤ V → 1 ≤ E → E ≤ V ^ 4 →
        ∃ (D X : ℕ → ℝ) (Dk Z : ℝ),
          (∀ i < k, 1 ≤ D i ∧ (V * D i) ^ B ≤ X i ∧ X i ≤ C0 * V ^ M) ∧
          1 ≤ Dk ∧ Dk ≤ C0 * V ^ M ∧ 1 ≤ Z ∧ Z ≤ C0 * V ^ M ∧
          ∀ (T : Finset (Param d)) (a : Param d → ℂ),
            IsParamSeparated 1 T → (∀ P ∈ T, ‖a P‖ ≤ 1) →
            ∃ b : ℕ → Param d → Space d → ℂ,
              (∀ P u, b 0 P u = 1) ∧
              (∀ i < k, MaskReg Cb (D i) (fun P u => b i P u - b (i + 1) P u)) ∧
              MaskReg Cb Dk (b k) ∧
              (∀ i < k,
                ∑ ν ∈ T.image (cubeIdx (X i)),
                  ∫⁻ z, ENNReal.ofReal (‖flatSum d χ a (fun P u => b i P u - b (i + 1) P u)
                      (T.filter (fun P => cubeIdx (X i) P = ν)) z‖ ^ 2)
                      ∂((volume : Measure (Space d)).toSphere.prod volume) ≤
                    ENNReal.ofReal (C * V ^ ε * E * (T.card : ℝ))) ∧
              (∑ ν ∈ T.image (cubeIdx Z),
                ∫⁻ z, ENNReal.ofReal ‖flatSum d χ a (b k)
                    (T.filter (fun P => cubeIdx Z P = ν)) z‖
                    ∂((volume : Measure (Space d)).toSphere.prod volume) ≤
                  ENNReal.ofReal (C * V ^ ε * mStar d E k * (T.card : ℝ))) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, d = m + 1 := ⟨d - 1, by omega⟩
  exact HighDimBridge.bridge_local_iteration m (by omega) hLS hRS hEphi χ hχ1 hχ2 hχ3 k B ε hB hε

/-! ### Elementary facts -/

private lemma wt_nonneg (d : ℕ) (scales : Finset ℕ) (S : ℕ → Finset (Param d)) :
    0 ≤ wt d scales S := by
  unfold wt
  exact Finset.sum_nonneg (fun _ _ => by positivity)

private lemma wt_filter_le (d : ℕ) (scales : Finset ℕ) (S : ℕ → Finset (Param d))
    (q : ℕ → Prop) [DecidablePred q] :
    wt d (scales.filter q) S ≤ wt d scales S := by
  unfold wt
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun _ _ _ => by positivity)

private lemma pCrit_gt_one {d : ℕ} (hd : 4 ≤ d) : 1 < pCrit d := by
  have h : (4 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  unfold pCrit
  rw [lt_div_iff₀ (by linarith)]
  linarith

private lemma pCrit_lt_two {d : ℕ} (hd : 4 ≤ d) : pCrit d < 2 := by
  have h : (4 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  unfold pCrit
  rw [div_lt_iff₀ (by linarith)]
  linarith

private lemma two_div_qCrit {d : ℕ} (hd : 4 ≤ d) :
    0 < 2 / qCrit d ∧ 2 / qCrit d < 1 := by
  have h : (4 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have h0 : 0 < (d : ℝ) - 1 := by linarith
  have hd0 : 0 < (d : ℝ) := by linarith
  have e : 2 / qCrit d = ((d : ℝ) - 1) / (d : ℝ) := by
    unfold qCrit
    field_simp
  rw [e]
  refine ⟨div_pos h0 hd0, ?_⟩
  rw [div_lt_one hd0]
  linarith

private lemma nat_le_rpow (η : ℝ) (hη : 0 < η) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ m : ℕ, (m : ℝ) + 1 ≤ A * ((2 : ℝ) ^ m) ^ η := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc : 0 < η * Real.log 2 := mul_pos hη hl
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = η * Real.log 2 := ⟨_, rfl⟩
  rw [← hcdef] at hc
  have hci : 0 < 1 / c := by positivity
  refine ⟨1 + 1 / c, by linarith, fun m => ?_⟩
  have h2m : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have e1 : ((2 : ℝ) ^ m) ^ η = Real.exp ((m : ℝ) * c) := by
    rw [Real.rpow_def_of_pos h2m, Real.log_pow, hcdef]
    congr 1
    ring
  rw [e1]
  have e2 : (m : ℝ) * c + 1 ≤ Real.exp ((m : ℝ) * c) := Real.add_one_le_exp _
  have e3 : (1 + 1 / c) * ((m : ℝ) * c + 1) ≤ (1 + 1 / c) * Real.exp ((m : ℝ) * c) :=
    mul_le_mul_of_nonneg_left e2 (by linarith)
  have e4 : (1 + 1 / c) * ((m : ℝ) * c + 1) = (m : ℝ) * c + 1 + (m : ℝ) + 1 / c := by
    field_simp
    ring
  have e5 : 0 ≤ (m : ℝ) * c := by positivity
  linarith

private lemma lLog_two_pow (m : ℕ) :
    1 ≤ lLog ((2 : ℝ) ^ m) ∧ lLog ((2 : ℝ) ^ m) ≤ 3 * ((m : ℝ) + 1) := by
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
  have hl2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  unfold lLog
  constructor
  · have : 0 ≤ Real.log (2 + (2 : ℝ) ^ m) := Real.log_nonneg (by linarith)
    linarith
  · have h3 : 2 + (2 : ℝ) ^ m ≤ (2 : ℝ) ^ (m + 2) := by
      rw [pow_add]
      linarith
    have h4 : Real.log (2 + (2 : ℝ) ^ m) ≤ Real.log ((2 : ℝ) ^ (m + 2)) :=
      Real.log_le_log (by linarith) h3
    rw [Real.log_pow] at h4
    push_cast at h4
    have h5 : ((m : ℝ) + 2) * Real.log 2 ≤ ((m : ℝ) + 2) * 1 :=
      mul_le_mul_of_nonneg_left hl2 (by linarith)
    linarith

/-! ### Measure-theoretic tools -/

private lemma meas_union_two {α : Type*} [MeasurableSpace α] (μ : Measure α) (f g : α → ℂ)
    (t : ℝ) :
    μ {x | t ≤ ‖f x + g x‖} ≤ μ {x | t / 2 ≤ ‖f x‖} + μ {x | t / 2 ≤ ‖g x‖} := by
  refine (measure_mono ?_).trans (measure_union_le _ _)
  intro x hx
  have hx' : t ≤ ‖f x + g x‖ := hx
  by_cases h1 : t / 2 ≤ ‖f x‖
  · exact Set.mem_union_left _ h1
  · refine Set.mem_union_right _ ?_
    change t / 2 ≤ ‖g x‖
    have h2 := norm_add_le (f x) (g x)
    have h3 := not_le.mp h1
    linarith

private lemma meas_union_sum {α ι : Type*} [MeasurableSpace α] (μ : Measure α)
    (J : Finset ι) (f : ι → α → ℂ) (n t : ℝ) (hn : 0 < n) (hJ : (J.card : ℝ) ≤ n)
    (ht : 0 < t) :
    μ {x | t ≤ ‖∑ j ∈ J, f j x‖} ≤ ∑ j ∈ J, μ {x | t / n ≤ ‖f j x‖} := by
  refine (measure_mono ?_).trans
    (measure_biUnion_finset_le J (fun j => {x | t / n ≤ ‖f j x‖}))
  intro x hx
  have hx' : t ≤ ‖∑ j ∈ J, f j x‖ := hx
  by_contra h
  have h' : ∀ j ∈ J, ‖f j x‖ < t / n := by
    intro j hj
    by_contra hc
    refine h ?_
    simp only [Set.mem_iUnion]
    exact ⟨j, hj, not_lt.mp hc⟩
  have htn : 0 < t / n := div_pos ht hn
  have h1 : ‖∑ j ∈ J, f j x‖ ≤ ∑ j ∈ J, ‖f j x‖ := norm_sum_le _ _
  rcases J.eq_empty_or_nonempty with hJe | hne
  · rw [hJe, Finset.sum_empty, norm_zero] at hx'
    linarith
  · have h2 : ∑ j ∈ J, ‖f j x‖ < ∑ _j ∈ J, t / n := Finset.sum_lt_sum_of_nonempty hne h'
    rw [Finset.sum_const, nsmul_eq_mul] at h2
    have h3 : (J.card : ℝ) * (t / n) ≤ n * (t / n) :=
      mul_le_mul_of_nonneg_right hJ htn.le
    have h4 : n * (t / n) = t := by field_simp
    linarith

private lemma cheb {α : Type*} [MeasurableSpace α] (μ : Measure α) (f : α → ℂ) (n : ℕ)
    (t B : ℝ) (ht : 0 < t)
    (hf : AEMeasurable (fun x => ENNReal.ofReal (‖f x‖ ^ n)) μ)
    (h : ∫⁻ x, ENNReal.ofReal (‖f x‖ ^ n) ∂μ ≤ ENNReal.ofReal B) :
    μ {x | t ≤ ‖f x‖} ≤ ENNReal.ofReal (B / t ^ n) := by
  have htn : 0 < t ^ n := pow_pos ht n
  have h1 : ENNReal.ofReal (t ^ n) *
      μ {x | ENNReal.ofReal (t ^ n) ≤ ENNReal.ofReal (‖f x‖ ^ n)} ≤ ENNReal.ofReal B :=
    (mul_meas_ge_le_lintegral₀ hf _).trans h
  have h2 : μ {x | t ≤ ‖f x‖} ≤
      μ {x | ENNReal.ofReal (t ^ n) ≤ ENNReal.ofReal (‖f x‖ ^ n)} := by
    refine measure_mono (fun x hx => ?_)
    have hx' : t ≤ ‖f x‖ := hx
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ ht.le hx' n)
  rw [ENNReal.ofReal_div_of_pos htn,
    ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr htn).ne')
      (Or.inl ENNReal.ofReal_ne_top), mul_comm]
  exact (mul_le_mul' le_rfl h2).trans h1

private lemma aemeas_ofReal_norm_pow {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℂ} (hf : AEStronglyMeasurable f μ) (n : ℕ) :
    AEMeasurable (fun x => ENNReal.ofReal (‖f x‖ ^ n)) μ :=
  (hf.norm.aemeasurable.pow_const n).ennreal_ofReal

private lemma aemeas_ofReal_norm {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℂ} (hf : AEStronglyMeasurable f μ) :
    AEMeasurable (fun x => ENNReal.ofReal ‖f x‖) μ :=
  hf.norm.aemeasurable.ennreal_ofReal

private lemma lint_sum {α ι : Type*} [MeasurableSpace α] (μ : Measure α) (J : Finset ι)
    (f : ι → α → ℂ) (r : ι → ℝ) (hf : ∀ j ∈ J, AEStronglyMeasurable (f j) μ)
    (hr : ∀ j ∈ J, 0 ≤ r j)
    (h : ∀ j ∈ J, ∫⁻ x, ENNReal.ofReal ‖f j x‖ ∂μ ≤ ENNReal.ofReal (r j)) :
    ∫⁻ x, ENNReal.ofReal ‖∑ j ∈ J, f j x‖ ∂μ ≤ ENNReal.ofReal (∑ j ∈ J, r j) := by
  classical
  induction J using Finset.induction_on with
  | empty => simp
  | insert i J hi ih =>
    have ih' := ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))
      (fun j hj => hr j (Finset.mem_insert_of_mem hj))
      (fun j hj => h j (Finset.mem_insert_of_mem hj))
    have hi0 := hr i (Finset.mem_insert_self i J)
    have hJ0 : 0 ≤ ∑ j ∈ J, r j :=
      Finset.sum_nonneg (fun j hj => hr j (Finset.mem_insert_of_mem hj))
    calc ∫⁻ x, ENNReal.ofReal ‖∑ j ∈ insert i J, f j x‖ ∂μ
        ≤ ∫⁻ x, (ENNReal.ofReal ‖f i x‖ + ENNReal.ofReal ‖∑ j ∈ J, f j x‖) ∂μ := by
          refine lintegral_mono (fun x => ?_)
          change ENNReal.ofReal ‖∑ j ∈ insert i J, f j x‖ ≤
            ENNReal.ofReal ‖f i x‖ + ENNReal.ofReal ‖∑ j ∈ J, f j x‖
          rw [Finset.sum_insert hi, ← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
          exact ENNReal.ofReal_le_ofReal (norm_add_le _ _)
      _ = ∫⁻ x, ENNReal.ofReal ‖f i x‖ ∂μ + ∫⁻ x, ENNReal.ofReal ‖∑ j ∈ J, f j x‖ ∂μ :=
          lintegral_add_left' (aemeas_ofReal_norm (hf i (Finset.mem_insert_self i J))) _
      _ ≤ ENNReal.ofReal (r i) + ENNReal.ofReal (∑ j ∈ J, r j) :=
          add_le_add (h i (Finset.mem_insert_self i J)) ih'
      _ = ENNReal.ofReal (∑ j ∈ insert i J, r j) := by
          rw [Finset.sum_insert hi, ENNReal.ofReal_add hi0 hJ0]

/-! ### Measurability of the wave sums -/

private lemma profile_measurable (d : ℕ) {χ : ℝ → ℂ} (hχ : Continuous χ) :
    Measurable (profile d χ) := by
  have hc : Continuous (Function.uncurry (fun (t ρ : ℝ) => χ ρ * ePhase (ρ * t))) := by
    have e : Continuous (fun p : ℝ × ℝ => χ p.2 *
        Complex.exp (2 * Real.pi * Complex.I * ((p.2 * p.1 : ℝ) : ℂ))) :=
      (hχ.comp continuous_snd).mul (Complex.continuous_exp.comp
        (continuous_const.mul
          (Complex.continuous_ofReal.comp (continuous_snd.mul continuous_fst))))
    exact e
  have h1 : StronglyMeasurable
      (fun t : ℝ => ∫ ρ, χ ρ * ePhase (ρ * t) ∂(volume.restrict (Set.Ioi (0 : ℝ)))) :=
    MeasureTheory.StronglyMeasurable.integral_prod_right
      (f := fun (t ρ : ℝ) => χ ρ * ePhase (ρ * t))
      (ν := volume.restrict (Set.Ioi (0 : ℝ))) hc.stronglyMeasurable
  have h2 : Measurable (fun t : ℝ => ePhase (-((d : ℝ) - 1) / 8) *
      ∫ ρ, χ ρ * ePhase (ρ * t) ∂(volume.restrict (Set.Ioi (0 : ℝ)))) :=
    h1.measurable.const_mul _
  exact h2

private lemma radial_measurable (d : ℕ) {χ : ℝ → ℂ} (hχ : Continuous χ) (P : Param d) :
    Measurable (fun x : Space d => profile d χ (‖x - P.1‖ - P.2)) := by
  have h1 : Measurable (fun x : Space d => ‖x - P.1‖ - P.2) := by
    first
      | fun_prop
      | exact ((measurable_id.sub_const P.1).norm).sub_const P.2
  exact (profile_measurable d hχ).comp h1

private lemma maskedSum_measurable (d : ℕ) {χ : ℝ → ℂ} (hχ : Continuous χ)
    (a : Param d → ℂ) {β : Param d → Space d → ℂ} (hβ : ∀ P, Continuous (β P))
    (T : Finset (Param d)) : Measurable (maskedSum d χ a β T) := by
  have h : Measurable (fun x : Space d => ∑ P ∈ T, a P *
      (β P (‖x - P.1‖⁻¹ • (x - P.1)) * profile d χ (‖x - P.1‖ - P.2))) := by
    refine Finset.measurable_fun_sum T (fun P _ => ?_)
    have h1 : Measurable (fun x : Space d => ‖x - P.1‖⁻¹ • (x - P.1)) := by
      have h0 : Measurable (fun x : Space d => x - P.1) := measurable_id.sub_const P.1
      first
        | exact h0.norm.inv.smul h0
        | fun_prop
    have h2 : Measurable (fun x : Space d => β P (‖x - P.1‖⁻¹ • (x - P.1))) :=
      (hβ P).measurable.comp h1
    exact (h2.mul (radial_measurable d hχ P)).const_mul (a P)
  exact h

/-- Measurability of `F_P^χ`, read off from the finiteness in Lemma 2.3. -/
private lemma atom_aesm {d : ℕ} (hSS : SingleScaleProp d) {χ : ℝ → ℂ}
    (hχ1 : ContDiff ℝ (∞ : WithTop ℕ∞) χ) (hχ2 : HasCompactSupport χ)
    (hχ3 : tsupport χ ⊆ Ioi (0 : ℝ)) (P : Param d) (hP : 1 ≤ P.2) :
    AEStronglyMeasurable (halfWaveAtom χ P) (volume : Measure (Space d)) := by
  obtain ⟨C, _, h⟩ := hSS χ hχ1 hχ2 hχ3
  have h1 := h P.2 {P} (fun _ => 1) hP
    (by
      intro x hx y hy hxy
      rw [Finset.mem_singleton] at hx hy
      exact absurd (hx.trans hy.symm) hxy)
    (by
      intro Q hQ
      rw [Finset.mem_singleton] at hQ
      rw [hQ]
      constructor <;> linarith)
  by_contra hn
  have hn' : ¬ AEStronglyMeasurable
      (fun x : Space d => ∑ Q ∈ ({P} : Finset (Param d)), (fun _ => (1 : ℂ)) Q *
        halfWaveAtom χ Q x) volume := by
    intro hm
    apply hn
    have e : (fun x : Space d => ∑ Q ∈ ({P} : Finset (Param d)), (fun _ => (1 : ℂ)) Q *
        halfWaveAtom χ Q x) = halfWaveAtom χ P := by
      funext x
      rw [Finset.sum_singleton]
      exact one_mul _
    rw [e] at hm
    exact hm
  rw [eLpNorm_of_not_aestronglyMeasurable hn'] at h1
  exact absurd h1 (not_le.mpr ENNReal.ofReal_lt_top)
/-! ### Low scales: Lemma 2.3 and Chebyshev -/

private lemma single_scale_level {d : ℕ} (hd : 4 ≤ d) (hSS : SingleScaleProp d) {χ : ℝ → ℂ}
    (hχ1 : ContDiff ℝ (∞ : WithTop ℕ∞) χ) (hχ2 : HasCompactSupport χ)
    (hχ3 : tsupport χ ⊆ Ioi (0 : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℕ) (T : Finset (Param d)) (a : Param d → ℂ) (t : ℝ), 0 < t →
      IsParamSeparated 1 T → (∀ P ∈ T, (2 : ℝ) ^ m ≤ P.2 ∧ P.2 < 2 * (2 : ℝ) ^ m) →
      (∀ P ∈ T, ‖a P‖ ≤ 1) →
      volume {x : Space d | t ≤ ‖∑ P ∈ T, a P * halfWaveAtom χ P x‖} ≤
        ENNReal.ofReal ((C * lLog ((2 : ℝ) ^ m) / t) ^ pCrit d *
          (((2 : ℝ) ^ m) ^ (d - 1) * (T.card : ℝ))) := by
  obtain ⟨C, hC, h⟩ := hSS χ hχ1 hχ2 hχ3
  refine ⟨C, hC, fun m T a t ht hsep hrad ha => ?_⟩
  have hp1 := pCrit_gt_one hd
  have hp0 : 0 < pCrit d := by linarith
  have hL1 : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
  have hL0 : (0 : ℝ) < (2 : ℝ) ^ m := by linarith
  have h1 := h ((2 : ℝ) ^ m) T a hL1 hsep hrad
  have hl1 := (lLog_two_pow m).1
  have hl0 : 0 < lLog ((2 : ℝ) ^ m) := by linarith
  have hq := two_div_qCrit hd
  -- the simplified bound for the norm
  have hsum : ∑ P ∈ T, ‖a P‖ ^ pCrit d ≤ (T.card : ℝ) := by
    calc ∑ P ∈ T, ‖a P‖ ^ pCrit d ≤ ∑ _P ∈ T, (1 : ℝ) :=
          Finset.sum_le_sum (fun P hP =>
            Real.rpow_le_one (norm_nonneg _) (ha P hP) hp0.le)
      _ = (T.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  have hsum0 : 0 ≤ ∑ P ∈ T, ‖a P‖ ^ pCrit d :=
    Finset.sum_nonneg (fun P _ => Real.rpow_nonneg (norm_nonneg _) _)
  have hcard0 : (0 : ℝ) ≤ (T.card : ℝ) := Nat.cast_nonneg _
  have hlq : lLog ((2 : ℝ) ^ m) ^ (2 / qCrit d) ≤ lLog ((2 : ℝ) ^ m) := by
    calc lLog ((2 : ℝ) ^ m) ^ (2 / qCrit d) ≤ lLog ((2 : ℝ) ^ m) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hl1 hq.2.le
      _ = lLog ((2 : ℝ) ^ m) := Real.rpow_one _
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = C * lLog ((2 : ℝ) ^ m) *
      ((2 : ℝ) ^ m) ^ (((d : ℝ) - 1) / pCrit d) * (T.card : ℝ) ^ (1 / pCrit d) := ⟨_, rfl⟩
  have hR0 : 0 ≤ R := by
    rw [hR]
    have e1 : 0 ≤ ((2 : ℝ) ^ m) ^ (((d : ℝ) - 1) / pCrit d) := Real.rpow_nonneg hL0.le _
    have e2 : 0 ≤ (T.card : ℝ) ^ (1 / pCrit d) := Real.rpow_nonneg hcard0 _
    have e3 : 0 ≤ C * lLog ((2 : ℝ) ^ m) := (mul_pos hC hl0).le
    exact mul_nonneg (mul_nonneg e3 e1) e2
  have h2 : eLpNorm (fun x : Space d => ∑ P ∈ T, a P * halfWaveAtom χ P x)
      (ENNReal.ofReal (pCrit d)) volume ≤ ENNReal.ofReal R := by
    refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [hR]
    have e1 : 0 ≤ ((2 : ℝ) ^ m) ^ (((d : ℝ) - 1) / pCrit d) := Real.rpow_nonneg hL0.le _
    have e2 : 0 ≤ (∑ P ∈ T, ‖a P‖ ^ pCrit d) ^ (1 / pCrit d) := Real.rpow_nonneg hsum0 _
    have e3 : (∑ P ∈ T, ‖a P‖ ^ pCrit d) ^ (1 / pCrit d) ≤ (T.card : ℝ) ^ (1 / pCrit d) :=
      Real.rpow_le_rpow hsum0 hsum (by positivity)
    have e4 : C * lLog ((2 : ℝ) ^ m) ^ (2 / qCrit d) ≤ C * lLog ((2 : ℝ) ^ m) :=
      mul_le_mul_of_nonneg_left hlq hC.le
    have e5 : 0 ≤ C * lLog ((2 : ℝ) ^ m) := (mul_pos hC hl0).le
    exact mul_le_mul (mul_le_mul_of_nonneg_right e4 e1) e3 e2 (mul_nonneg e5 e1)
  -- Chebyshev
  have hpne : ENNReal.ofReal (pCrit d) ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  have h3 := mul_meas_ge_le_pow_eLpNorm' (volume : Measure (Space d)) hpne
    ENNReal.ofReal_ne_top (f := fun x : Space d => ∑ P ∈ T, a P * halfWaveAtom χ P x)
    (ENNReal.ofReal t)
  rw [ENNReal.toReal_ofReal hp0.le] at h3
  have h4 : ENNReal.ofReal t ^ pCrit d *
      volume {x : Space d | ENNReal.ofReal t ≤ ‖∑ P ∈ T, a P * halfWaveAtom χ P x‖ₑ} ≤
      ENNReal.ofReal R ^ pCrit d :=
    h3.trans (ENNReal.rpow_le_rpow h2 hp0.le)
  have h5 : volume {x : Space d | t ≤ ‖∑ P ∈ T, a P * halfWaveAtom χ P x‖} ≤
      volume {x : Space d | ENNReal.ofReal t ≤
        ‖∑ P ∈ T, a P * halfWaveAtom χ P x‖ₑ} := by
    refine measure_mono (fun x hx => ?_)
    have hx' : t ≤ ‖∑ P ∈ T, a P * halfWaveAtom χ P x‖ := hx
    change ENNReal.ofReal t ≤ ‖∑ P ∈ T, a P * halfWaveAtom χ P x‖ₑ
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal hx'
  have htp : 0 < t ^ pCrit d := Real.rpow_pos_of_pos ht _
  rw [ENNReal.ofReal_rpow_of_nonneg ht.le hp0.le,
    ENNReal.ofReal_rpow_of_nonneg hR0 hp0.le] at h4
  have h6 : volume {x : Space d | t ≤ ‖∑ P ∈ T, a P * halfWaveAtom χ P x‖} ≤
      ENNReal.ofReal (R ^ pCrit d / t ^ pCrit d) := by
    rw [ENNReal.ofReal_div_of_pos htp,
      ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr htp).ne')
        (Or.inl ENNReal.ofReal_ne_top), mul_comm]
    exact (mul_le_mul' le_rfl h5).trans h4
  -- the power of `R`
  have hdm : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]
    norm_num
  have g1 : (((2 : ℝ) ^ m) ^ (((d : ℝ) - 1) / pCrit d)) ^ pCrit d =
      ((2 : ℝ) ^ m) ^ (d - 1) := by
    rw [← Real.rpow_mul hL0.le, div_mul_cancel₀ _ hp0.ne', ← hdm, Real.rpow_natCast]
  have g2 : ((T.card : ℝ) ^ (1 / pCrit d)) ^ pCrit d = (T.card : ℝ) := by
    rw [← Real.rpow_mul hcard0, div_mul_cancel₀ _ hp0.ne', Real.rpow_one]
  have e1 : 0 ≤ ((2 : ℝ) ^ m) ^ (((d : ℝ) - 1) / pCrit d) := Real.rpow_nonneg hL0.le _
  have e2 : 0 ≤ (T.card : ℝ) ^ (1 / pCrit d) := Real.rpow_nonneg hcard0 _
  have e3 : 0 ≤ C * lLog ((2 : ℝ) ^ m) := (mul_pos hC hl0).le
  have g3 : R ^ pCrit d / t ^ pCrit d =
      (C * lLog ((2 : ℝ) ^ m) / t) ^ pCrit d *
        (((2 : ℝ) ^ m) ^ (d - 1) * (T.card : ℝ)) := by
    rw [hR, Real.mul_rpow (mul_nonneg e3 e1) e2, Real.mul_rpow e3 e1, g1, g2,
      Real.div_rpow e3 ht.le]
    ring
  rw [g3] at h6
  exact h6

/-- All scales `2^m ≤ lam^K` together: there are only `O(log lam)` of them. -/
private lemma low_scales {d : ℕ} (hd : 4 ≤ d) (hSS : SingleScaleProp d) {χ : ℝ → ℂ}
    (hχ1 : ContDiff ℝ (∞ : WithTop ℕ∞) χ) (hχ2 : HasCompactSupport χ)
    (hχ3 : tsupport χ ⊆ Ioi (0 : ℝ)) (K δ c : ℝ) (hK : 1 ≤ K) (hδ : 0 < δ) (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (U : ℝ) (scales : Finset ℕ) (S : ℕ → Finset (Param d)) (a : Param d → ℂ) (lam : ℝ),
        1 ≤ lam → DataOK U scales S → (∀ m ∈ scales, ∀ P ∈ S m, ‖a P‖ ≤ 1) →
        (∀ m ∈ scales, (2 : ℝ) ^ m ≤ lam ^ K) →
        volume {x : Space d | lam / c ≤
            ‖∑ m ∈ scales, ∑ P ∈ S m, a P * halfWaveAtom χ P x‖} ≤
          ENNReal.ofReal (C * lam ^ (-pCrit d * (1 - δ)) * wt d scales S) := by
  obtain ⟨C, hC, h⟩ := single_scale_level hd hSS hχ1 hχ2 hχ3
  have hK0 : 0 < K := by linarith
  have hp1 := pCrit_gt_one hd
  have hp0 : 0 < pCrit d := by linarith
  obtain ⟨A, hA, hAm⟩ := nat_le_rpow (δ / (2 * K)) (by positivity)
  have hA0 : 0 < A := by linarith
  have hQ0 : 0 < 3 * C * c * A ^ 2 := by positivity
  refine ⟨(3 * C * c * A ^ 2) ^ pCrit d, Real.rpow_pos_of_pos hQ0 _, ?_⟩
  intro U scales S a lam hlam hdata ha hlow
  have hlam0 : 0 < lam := by linarith
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : ℝ, Λ = lam ^ (δ / 2) := ⟨_, rfl⟩
  have hΛ0 : 0 < Λ := by rw [hΛ]; exact Real.rpow_pos_of_pos hlam0 _
  have hΛm : ∀ m ∈ scales, (m : ℝ) + 1 ≤ A * Λ := by
    intro m hm
    refine (hAm m).trans (mul_le_mul_of_nonneg_left ?_ hA0.le)
    have e : (lam ^ K) ^ (δ / (2 * K)) = Λ := by
      rw [hΛ, ← Real.rpow_mul hlam0.le]
      congr 1
      field_simp
    rw [← e]
    exact Real.rpow_le_rpow (by positivity) (hlow m hm) (by positivity)
  have hn0 : 0 < A * Λ := mul_pos hA0 hΛ0
  have hcard : (scales.card : ℝ) ≤ A * Λ := by
    rcases scales.eq_empty_or_nonempty with he | hne
    · rw [he, Finset.card_empty, Nat.cast_zero]
      exact hn0.le
    · have hsub : scales ⊆ Finset.range (scales.max' hne + 1) := by
        intro m hm
        rw [Finset.mem_range]
        exact Nat.lt_succ_of_le (Finset.le_max' scales m hm)
      have h1 := Finset.card_le_card hsub
      rw [Finset.card_range] at h1
      have h2 : (scales.card : ℝ) ≤ ((scales.max' hne : ℕ) : ℝ) + 1 := by exact_mod_cast h1
      exact h2.trans (hΛm _ (Finset.max'_mem scales hne))
  have ht : 0 < lam / c := div_pos hlam0 hc
  have htn : 0 < lam / c / (A * Λ) := div_pos ht hn0
  refine (meas_union_sum volume scales
    (fun m x => ∑ P ∈ S m, a P * halfWaveAtom χ P x) (A * Λ) (lam / c) hn0 hcard ht).trans ?_
  have hterm : ∀ m ∈ scales,
      volume {x : Space d | lam / c / (A * Λ) ≤ ‖∑ P ∈ S m, a P * halfWaveAtom χ P x‖} ≤
        ENNReal.ofReal ((3 * C * c * A ^ 2) ^ pCrit d * lam ^ (-pCrit d * (1 - δ)) *
          (((2 : ℝ) ^ m) ^ (d - 1) * ((S m).card : ℝ))) := by
    intro m hm
    refine (h m (S m) a _ htn (hdata m hm).1 (hdata m hm).2.1 (ha m hm)).trans
      (ENNReal.ofReal_le_ofReal ?_)
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have hl := lLog_two_pow m
    have hl0 : 0 ≤ lLog ((2 : ℝ) ^ m) := by linarith [hl.1]
    have b1 : C * lLog ((2 : ℝ) ^ m) ≤ C * (3 * (A * Λ)) :=
      mul_le_mul_of_nonneg_left (hl.2.trans (by linarith [hΛm m hm])) hC.le
    have b2 : C * lLog ((2 : ℝ) ^ m) / (lam / c / (A * Λ)) ≤
        (3 * C * c * A ^ 2) * lam ^ (δ - 1) := by
      refine (div_le_div_of_nonneg_right b1 htn.le).trans (le_of_eq ?_)
      have b3 : lam ^ (δ - 1) = Λ ^ 2 / lam := by
        rw [Real.rpow_sub hlam0, Real.rpow_one, hΛ, ← Real.rpow_natCast,
          ← Real.rpow_mul hlam0.le]
        congr 2
        push_cast
        ring
      rw [b3]
      field_simp
    have b4 : 0 ≤ C * lLog ((2 : ℝ) ^ m) / (lam / c / (A * Λ)) :=
      div_nonneg (mul_nonneg hC.le hl0) htn.le
    refine (Real.rpow_le_rpow b4 b2 hp0.le).trans (le_of_eq ?_)
    rw [Real.mul_rpow hQ0.le (Real.rpow_nonneg hlam0.le _), ← Real.rpow_mul hlam0.le]
    congr 2
    ring
  refine (Finset.sum_le_sum hterm).trans (le_of_eq ?_)
  have hQ1 : 0 ≤ (3 * C * c * A ^ 2) ^ pCrit d * lam ^ (-pCrit d * (1 - δ)) :=
    mul_nonneg (Real.rpow_nonneg hQ0.le _) (Real.rpow_nonneg hlam0.le _)
  rw [← ENNReal.ofReal_sum_of_nonneg (fun m _ => mul_nonneg hQ1 (by positivity)),
    ← Finset.mul_sum]
  rfl

/-! ### High scales: replacing `F_P` by the radial profile (Lemma 2.2) -/

private lemma fp_error {d : ℕ} (hd : 4 ≤ d) (hSS : SingleScaleProp d) (hFP : FPAsympProp d)
    {χ : ℝ → ℂ} (hχ1 : ContDiff ℝ (∞ : WithTop ℕ∞) χ) (hχ2 : HasCompactSupport χ)
    (hχ3 : tsupport χ ⊆ Ioi (0 : ℝ)) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (U : ℝ) (scales : Finset ℕ) (S : ℕ → Finset (Param d)) (a : Param d → ℂ) (lam t : ℝ),
        1 ≤ lam → 0 < t → DataOK U scales S → (∀ m ∈ scales, ∀ P ∈ S m, ‖a P‖ ≤ 1) →
        (∀ m ∈ scales, lam ≤ (2 : ℝ) ^ m) →
        volume {x : Space d | t ≤ ‖∑ m ∈ scales, ∑ P ∈ S m,
            a P * (halfWaveAtom χ P x - profile d χ (‖x - P.1‖ - P.2))‖} ≤
          ENNReal.ofReal (C / lam * wt d scales S / t) := by
  obtain ⟨_, ⟨C, hC, h⟩, _⟩ := hFP χ hχ1 hχ2 hχ3
  have h' : ∀ P : Param d, 1 ≤ P.2 →
      ∫⁻ x : Space d, ENNReal.ofReal
        ‖halfWaveAtom χ P x - profile d χ (‖x - P.1‖ - P.2)‖ ≤
        ENNReal.ofReal (C * P.2 ^ ((d : ℝ) - 2)) := h
  refine ⟨C * 2 ^ d, by positivity, ?_⟩
  intro U scales S a lam t hlam ht hdata ha hhigh
  have hlam0 : 0 < lam := by linarith
  have hP1 : ∀ m ∈ scales, ∀ P ∈ S m, 1 ≤ P.2 := fun m hm P hP =>
    hlam.trans ((hhigh m hm).trans ((hdata m hm).2.1 P hP).1)
  have hmeas : ∀ m ∈ scales, ∀ P ∈ S m, AEStronglyMeasurable (fun x : Space d =>
      a P * (halfWaveAtom χ P x - profile d χ (‖x - P.1‖ - P.2))) volume := by
    intro m hm P hP
    exact ((atom_aesm hSS hχ1 hχ2 hχ3 P (hP1 m hm P hP)).sub
      (radial_measurable d hχ1.continuous P).aestronglyMeasurable).const_mul (a P)
  have hdm : ((d - 2 : ℕ) : ℝ) = (d : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega)]
    norm_num
  have hone : ∀ m ∈ scales, ∀ P ∈ S m,
      ∫⁻ x : Space d, ENNReal.ofReal
        ‖a P * (halfWaveAtom χ P x - profile d χ (‖x - P.1‖ - P.2))‖ ≤
        ENNReal.ofReal (C * 2 ^ d / lam * ((2 : ℝ) ^ m) ^ (d - 1)) := by
    intro m hm P hP
    have hL := (hdata m hm).2.1 P hP
    have hl := hhigh m hm
    have hP0 : 0 ≤ P.2 := by linarith [hP1 m hm P hP]
    have hL0 : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    have s1 : ∫⁻ x : Space d, ENNReal.ofReal
        ‖a P * (halfWaveAtom χ P x - profile d χ (‖x - P.1‖ - P.2))‖ ≤
        ∫⁻ x : Space d, ENNReal.ofReal
          ‖halfWaveAtom χ P x - profile d χ (‖x - P.1‖ - P.2)‖ := by
      refine lintegral_mono (fun x => ENNReal.ofReal_le_ofReal ?_)
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (ha m hm P hP)
    refine (s1.trans (h' P (hP1 m hm P hP))).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [← hdm, Real.rpow_natCast]
    have s2 : P.2 ^ (d - 2) ≤ (2 * (2 : ℝ) ^ m) ^ (d - 2) := pow_le_pow_left₀ hP0 hL.2.le _
    have s3 : (2 : ℝ) ^ (d - 2) ≤ (2 : ℝ) ^ d :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have s4 : ((2 : ℝ) ^ m) ^ (d - 1) = ((2 : ℝ) ^ m) ^ (d - 2) * (2 : ℝ) ^ m := by
      rw [← pow_succ]
      congr 1
      omega
    have hY0 : 0 < ((2 : ℝ) ^ m) ^ (d - 2) := pow_pos hL0 _
    rw [mul_pow] at s2
    have s5 : (2 : ℝ) ^ (d - 2) * ((2 : ℝ) ^ m) ^ (d - 2) ≤
        (2 : ℝ) ^ d * ((2 : ℝ) ^ m) ^ (d - 2) := mul_le_mul_of_nonneg_right s3 hY0.le
    have s6 : C * P.2 ^ (d - 2) ≤ C * ((2 : ℝ) ^ d * ((2 : ℝ) ^ m) ^ (d - 2)) :=
      mul_le_mul_of_nonneg_left (s2.trans s5) hC.le
    refine s6.trans ?_
    rw [s4]
    have s7 : 0 ≤ C * 2 ^ d * ((2 : ℝ) ^ m) ^ (d - 2) := by positivity
    have s8 : C * 2 ^ d / lam * (((2 : ℝ) ^ m) ^ (d - 2) * (2 : ℝ) ^ m) =
        C * 2 ^ d * ((2 : ℝ) ^ m) ^ (d - 2) * ((2 : ℝ) ^ m / lam) := by ring
    rw [s8]
    have s9 : 1 ≤ (2 : ℝ) ^ m / lam := by
      rw [le_div_iff₀ hlam0]
      linarith
    calc C * ((2 : ℝ) ^ d * ((2 : ℝ) ^ m) ^ (d - 2))
        = C * 2 ^ d * ((2 : ℝ) ^ m) ^ (d - 2) * 1 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left s9 s7
  have hinner : ∀ m ∈ scales,
      ∫⁻ x : Space d, ENNReal.ofReal ‖∑ P ∈ S m,
        a P * (halfWaveAtom χ P x - profile d χ (‖x - P.1‖ - P.2))‖ ≤
        ENNReal.ofReal (C * 2 ^ d / lam *
          (((2 : ℝ) ^ m) ^ (d - 1) * ((S m).card : ℝ))) := by
    intro m hm
    refine (lint_sum volume (S m) (fun P x =>
        a P * (halfWaveAtom χ P x - profile d χ (‖x - P.1‖ - P.2)))
      (fun _ => C * 2 ^ d / lam * ((2 : ℝ) ^ m) ^ (d - 1)) (hmeas m hm)
      (fun _ _ => by positivity) (hone m hm)).trans (le_of_eq ?_)
    rw [Finset.sum_const, nsmul_eq_mul]
    congr 1
    ring
  have hsm : ∀ m ∈ scales, AEStronglyMeasurable (fun x : Space d => ∑ P ∈ S m,
      a P * (halfWaveAtom χ P x - profile d χ (‖x - P.1‖ - P.2))) volume := fun m hm =>
    Finset.aestronglyMeasurable_fun_sum (S m) (hmeas m hm)
  have hall : ∫⁻ x : Space d, ENNReal.ofReal ‖∑ m ∈ scales, ∑ P ∈ S m,
      a P * (halfWaveAtom χ P x - profile d χ (‖x - P.1‖ - P.2))‖ ≤
      ENNReal.ofReal (C * 2 ^ d / lam * wt d scales S) := by
    refine (lint_sum volume scales (fun m x => ∑ P ∈ S m,
        a P * (halfWaveAtom χ P x - profile d χ (‖x - P.1‖ - P.2)))
      (fun m => C * 2 ^ d / lam * (((2 : ℝ) ^ m) ^ (d - 1) * ((S m).card : ℝ))) hsm
      (fun _ _ => by positivity) hinner).trans (le_of_eq ?_)
    rw [← Finset.mul_sum]
    rfl
  have hsall : AEStronglyMeasurable (fun x : Space d => ∑ m ∈ scales, ∑ P ∈ S m,
      a P * (halfWaveAtom χ P x - profile d χ (‖x - P.1‖ - P.2))) volume :=
    Finset.aestronglyMeasurable_fun_sum scales hsm
  have hfin := cheb volume (fun x : Space d => ∑ m ∈ scales, ∑ P ∈ S m,
      a P * (halfWaveAtom χ P x - profile d χ (‖x - P.1‖ - P.2))) 1 t
    (C * 2 ^ d / lam * wt d scales S) ht (aemeas_ofReal_norm_pow hsall 1)
    (by simpa only [pow_one] using hall)
  rw [pow_one] at hfin
  exact hfin

/-! ### Telescoping -/

private lemma maskedSum_sub (d : ℕ) (χ : ℝ → ℂ) (a : Param d → ℂ)
    (β₁ β₂ : Param d → Space d → ℂ) (T : Finset (Param d)) (x : Space d) :
    maskedSum d χ a (fun P u => β₁ P u - β₂ P u) T x =
      maskedSum d χ a β₁ T x - maskedSum d χ a β₂ T x := by
  unfold maskedSum
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun P _ => ?_)
  ring

private lemma telescope (d : ℕ) (χ : ℝ → ℂ) (a : Param d → ℂ)
    (b : ℕ → Param d → Space d → ℂ) (hb : ∀ P u, b 0 P u = 1) (T : Finset (Param d))
    (x : Space d) (k : ℕ) :
    ∑ P ∈ T, a P * profile d χ (‖x - P.1‖ - P.2) =
      maskedSum d χ a (b k) T x +
        ∑ i ∈ Finset.range k, maskedSum d χ a (fun P u => b i P u - b (i + 1) P u) T x := by
  induction k with
  | zero =>
    rw [Finset.range_zero, Finset.sum_empty, add_zero]
    unfold maskedSum
    refine Finset.sum_congr rfl (fun P _ => ?_)
    rw [hb, one_mul]
  | succ k ih =>
    rw [ih, Finset.sum_range_succ, maskedSum_sub d χ a (b k) (b (k + 1)) T x]
    ring
/-! ### Tools for the transfer lemma -/

open FourierTransform in
private lemma fourierInv_1d_hd (g : ℝ → ℂ) (t : ℝ) :
    𝓕⁻ g t = ∫ ρ : ℝ, g ρ * ePhase (t * ρ) := by
  simp only [Real.fourierInv_eq, Circle.smul_def, smul_eq_mul, Real.fourierChar_apply, ePhase]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ρ => ?_)
  dsimp only
  rw [mul_comm]
  congr 2
  simp only [RCLike.inner_apply, conj_trivial]
  push_cast
  ring

open FourierTransform in
/-- The profile is a constant times a Schwartz function. -/
private lemma profile_schwartz (d : ℕ) {χ : ℝ → ℂ}
    (hχ1 : ContDiff ℝ (∞ : WithTop ℕ∞) χ) (hχ2 : HasCompactSupport χ)
    (hχ3 : tsupport χ ⊆ Set.Ioi (0 : ℝ)) :
    ∃ (c : ℂ) (f : SchwartzMap ℝ ℂ), ∀ t : ℝ, profile d χ t = c * f t := by
  obtain ⟨g, hg⟩ : ∃ g : SchwartzMap ℝ ℂ, ∀ t, g t = χ t :=
    ⟨hχ2.toSchwartzMap hχ1, fun _ => rfl⟩
  refine ⟨ePhase (-((d : ℝ) - 1) / 8), 𝓕⁻ g, fun t => ?_⟩
  have e1 : (𝓕⁻ g : SchwartzMap ℝ ℂ) t = 𝓕⁻ (g : ℝ → ℂ) t :=
    congrFun (SchwartzMap.fourierInv_coe g) t
  have e2 : (∫ ρ in Set.Ioi (0 : ℝ), χ ρ * ePhase (ρ * t)) =
      ∫ ρ : ℝ, χ ρ * ePhase (ρ * t) := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero (fun ρ hρ => ?_)
    have h0 : χ ρ = 0 := by
      by_contra hne
      exact hρ (hχ3 (subset_tsupport χ hne))
    rw [h0, zero_mul]
  have e3 : (fun ρ : ℝ => χ ρ * ePhase (ρ * t)) = fun ρ : ℝ => g ρ * ePhase (t * ρ) := by
    funext ρ
    rw [hg, mul_comm ρ t]
  unfold profile
  rw [e1, fourierInv_1d_hd, e2, e3]

private lemma profile_bounds (d : ℕ) {χ : ℝ → ℂ}
    (hχ1 : ContDiff ℝ (∞ : WithTop ℕ∞) χ) (hχ2 : HasCompactSupport χ)
    (hχ3 : tsupport χ ⊆ Set.Ioi (0 : ℝ)) (n : ℕ) (hn : 2 ≤ n) :
    ∃ C : ℝ, 1 ≤ C ∧ (∀ t : ℝ, (1 + |t|) ^ n * ‖profile d χ t‖ ≤ C) ∧
      ∀ s t : ℝ, ‖profile d χ s - profile d χ t‖ * (1 + |t|) ^ 2 ≤
        C * |s - t| * (1 + |s - t|) ^ 2 := by
  obtain ⟨c, f, hf⟩ := profile_schwartz d hχ1 hχ2 hχ3
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, ∀ k : ℕ, k ≤ n → ∀ j : ℕ, j ≤ 1 → ∀ x : ℝ,
      (1 + ‖x‖) ^ k * ‖iteratedFDeriv ℝ j f x‖ ≤ Q :=
    ⟨_, fun k hk j hj x =>
      SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (n, 1)) hk hj f x⟩
  have hQ0 : ∀ t : ℝ, (1 + |t|) ^ n * ‖f t‖ ≤ Q := by
    intro t
    have h := hQ n le_rfl 0 (by norm_num) t
    rwa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h
  have hQ1 : ∀ t : ℝ, (1 + |t|) ^ 2 * ‖deriv f t‖ ≤ Q := by
    intro t
    have h := hQ 2 hn 1 le_rfl t
    rwa [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_one, Real.norm_eq_abs] at h
  have hQn : 0 ≤ Q := le_trans (by positivity) (hQ0 0)
  have hc0 : 0 ≤ ‖c‖ := norm_nonneg c
  have hcQ : ‖c‖ * Q ≤ (‖c‖ + 1) * (Q + 1) := by nlinarith
  refine ⟨(‖c‖ + 1) * (Q + 1), by nlinarith [mul_nonneg hc0 hQn], fun t => ?_, fun s t => ?_⟩
  · rw [hf, norm_mul]
    calc (1 + |t|) ^ n * (‖c‖ * ‖f t‖) = ‖c‖ * ((1 + |t|) ^ n * ‖f t‖) := by ring
      _ ≤ ‖c‖ * Q := mul_le_mul_of_nonneg_left (hQ0 t) hc0
      _ ≤ _ := hcQ
  · have he0 : 0 ≤ |s - t| := abs_nonneg _
    have hy : 0 < (1 + |t|) ^ 2 := by positivity
    have hb : ∀ x ∈ Set.uIcc t s, ‖deriv f x‖ ≤ Q * (1 + |s - t|) ^ 2 / (1 + |t|) ^ 2 := by
      intro x hx
      have h1 : |x - t| ≤ |s - t| := Set.abs_sub_left_of_mem_uIcc hx
      have h2 : |t| ≤ |x| + |x - t| := by
        have h3 := abs_sub_abs_le_abs_sub t x
        rw [abs_sub_comm t x] at h3
        linarith
      have h4 : 1 + |t| ≤ (1 + |x|) * (1 + |s - t|) := by
        nlinarith [mul_nonneg (abs_nonneg x) he0]
      have h5 : (1 + |t|) ^ 2 ≤ ((1 + |x|) * (1 + |s - t|)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) h4 2
      rw [le_div_iff₀ hy]
      calc ‖deriv f x‖ * (1 + |t|) ^ 2
          ≤ ‖deriv f x‖ * ((1 + |x|) * (1 + |s - t|)) ^ 2 :=
            mul_le_mul_of_nonneg_left h5 (norm_nonneg _)
        _ = ((1 + |x|) ^ 2 * ‖deriv f x‖) * (1 + |s - t|) ^ 2 := by ring
        _ ≤ Q * (1 + |s - t|) ^ 2 := mul_le_mul_of_nonneg_right (hQ1 x) (by positivity)
    have hm : ‖f s - f t‖ ≤ Q * (1 + |s - t|) ^ 2 / (1 + |t|) ^ 2 * ‖s - t‖ :=
      Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (f := fun x : ℝ => f x)
        (s := Set.uIcc t s)
        (fun x _ => (f.smooth'.differentiable (by simp)).differentiableAt) hb
        (convex_uIcc t s) Set.left_mem_uIcc Set.right_mem_uIcc
    rw [Real.norm_eq_abs] at hm
    have e1 : profile d χ s - profile d χ t = c * (f s - f t) := by
      rw [hf, hf]
      ring
    have e2 : ‖f s - f t‖ * (1 + |t|) ^ 2 ≤ Q * (|s - t| * (1 + |s - t|) ^ 2) := by
      refine (mul_le_mul_of_nonneg_right hm hy.le).trans (le_of_eq ?_)
      field_simp
    have e3 : 0 ≤ |s - t| * (1 + |s - t|) ^ 2 := by positivity
    rw [e1, norm_mul]
    calc ‖c‖ * ‖f s - f t‖ * (1 + |t|) ^ 2 = ‖c‖ * (‖f s - f t‖ * (1 + |t|) ^ 2) := by ring
      _ ≤ ‖c‖ * (Q * (|s - t| * (1 + |s - t|) ^ 2)) := mul_le_mul_of_nonneg_left e2 hc0
      _ = (‖c‖ * Q) * (|s - t| * (1 + |s - t|) ^ 2) := by ring
      _ ≤ ((‖c‖ + 1) * (Q + 1)) * (|s - t| * (1 + |s - t|) ^ 2) :=
        mul_le_mul_of_nonneg_right hcQ e3
      _ = _ := by ring

/-- The integrable weight on the line. -/
private def jbr (t : ℝ) : ℝ≥0∞ := ENNReal.ofReal (((1 + |t|) ^ 2)⁻¹)

private lemma jbr_measurable : Measurable jbr := by
  have h : Measurable (fun t : ℝ => ENNReal.ofReal (((1 + |t|) ^ 2)⁻¹)) := by
    first
      | fun_prop
      | exact (((continuous_const.add continuous_abs).pow 2).measurable.inv).ennreal_ofReal
  exact h

private lemma jbr_lt_top : (∫⁻ t : ℝ, jbr t) < ⊤ := by
  have h := finite_integral_one_add_norm (E := ℝ) (μ := (volume : Measure ℝ)) (r := 2)
    (by rw [Module.finrank_self]; norm_num)
  refine lt_of_le_of_lt (lintegral_mono (fun t => le_of_eq ?_)) h
  have e : (1 + ‖t‖) ^ (-(2 : ℝ)) = ((1 + |t|) ^ 2)⁻¹ := by
    rw [Real.rpow_neg (by positivity), Real.rpow_two, Real.norm_eq_abs]
  change ENNReal.ofReal (((1 + |t|) ^ 2)⁻¹) = ENNReal.ofReal ((1 + ‖t‖) ^ (-(2 : ℝ)))
  rw [e]

private lemma jbr_shift (c : ℝ) : (∫⁻ t : ℝ, jbr (t - c)) = ∫⁻ t : ℝ, jbr t := by
  have h := lintegral_add_right_eq_self (μ := (volume : Measure ℝ)) jbr (-c)
  refine Eq.trans (lintegral_congr (fun t => ?_)) h
  exact congrArg jbr (by ring)

/-- Polar coordinates for the lower Lebesgue integral. -/
private lemma polar_lintegral {d : ℕ} (hd : 4 ≤ d) {F : Space d → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ x, F x) = ∫⁻ u : Metric.sphere (0 : Space d) 1, (∫⁻ ρ in Set.Ioi (0 : ℝ),
      ENNReal.ofReal (ρ ^ (d - 1)) * F (ρ • (u : Space d)))
        ∂(volume : Measure (Space d)).toSphere := by
  have hfr : Module.finrank ℝ (Space d) = d := finrank_euclideanSpace_fin
  haveI : Nontrivial (Space d) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [hfr]; omega)
  have hmp := (volume : Measure (Space d)).measurePreserving_homeomorphUnitSphereProd
  rw [hfr] at hmp
  have hc : Continuous (fun z : Metric.sphere (0 : Space d) 1 × Set.Ioi (0 : ℝ) =>
      (z.2 : ℝ) • (z.1 : Space d)) :=
    (continuous_subtype_val.comp continuous_snd).smul
      (continuous_subtype_val.comp continuous_fst)
  have hF2 : Measurable (fun z : Metric.sphere (0 : Space d) 1 × Set.Ioi (0 : ℝ) =>
      F ((z.2 : ℝ) • (z.1 : Space d))) := hF.comp hc.measurable
  calc (∫⁻ x, F x) = ∫⁻ x in ({0}ᶜ : Set (Space d)), F x := by
        first
          | rw [Measure.restrict_compl_singleton]
          | rw [restrict_compl_singleton]
    _ = ∫⁻ x : ({0}ᶜ : Set (Space d)), F x
          ∂((volume : Measure (Space d)).comap Subtype.val) :=
        (lintegral_subtype_comap (measurableSet_singleton _).compl F).symm
    _ = ∫⁻ x : ({0}ᶜ : Set (Space d)),
          F (((homeomorphUnitSphereProd (Space d) x).2 : ℝ) •
            ((homeomorphUnitSphereProd (Space d) x).1 : Space d))
          ∂((volume : Measure (Space d)).comap Subtype.val) := by
        refine lintegral_congr (fun x => ?_)
        have e := congrArg Subtype.val ((homeomorphUnitSphereProd (Space d)).symm_apply_apply x)
        rw [homeomorphUnitSphereProd_symm_apply_coe] at e
        exact congrArg F e.symm
    _ = ∫⁻ z, F ((z.2 : ℝ) • (z.1 : Space d))
          ∂((volume : Measure (Space d)).toSphere.prod (Measure.volumeIoiPow (d - 1))) :=
        hmp.lintegral_comp hF2
    _ = ∫⁻ u : Metric.sphere (0 : Space d) 1, (∫⁻ r : Set.Ioi (0 : ℝ),
          F ((r : ℝ) • (u : Space d)) ∂(Measure.volumeIoiPow (d - 1)))
          ∂(volume : Measure (Space d)).toSphere := lintegral_prod _ hF2.aemeasurable
    _ = _ := by
        refine lintegral_congr (fun u => ?_)
        have hm1 : Measurable (fun r : Set.Ioi (0 : ℝ) =>
            ENNReal.ofReal ((r : ℝ) ^ (d - 1))) :=
          (measurable_subtype_coe.pow_const _).ennreal_ofReal
        have hm2 : Measurable (fun r : Set.Ioi (0 : ℝ) => F ((r : ℝ) • (u : Space d))) :=
          hF.comp (continuous_subtype_val.smul continuous_const).measurable
        rw [Measure.volumeIoiPow, lintegral_withDensity_eq_lintegral_mul _ hm1 hm2]
        exact lintegral_subtype_comap measurableSet_Ioi
          (fun ρ : ℝ => ENNReal.ofReal (ρ ^ (d - 1)) * F (ρ • (u : Space d)))

private lemma flatSum_measurable (d : ℕ) {χ : ℝ → ℂ} (hχ : Continuous χ)
    (a : Param d → ℂ) {β : Param d → Space d → ℂ} (hβ : ∀ P, Continuous (β P))
    (T : Finset (Param d)) : Measurable (flatSum d χ a β T) := by
  have h : Measurable (fun z : Metric.sphere (0 : Space d) 1 × ℝ => ∑ P ∈ T, a P *
      (β P (z.1 : Space d) * profile d χ (z.2 - (P.2 + inner ℝ P.1 (z.1 : Space d))))) := by
    refine Finset.measurable_fun_sum T (fun P _ => ?_)
    have c1 : Continuous (fun z : Metric.sphere (0 : Space d) 1 × ℝ => (z.1 : Space d)) :=
      continuous_subtype_val.comp continuous_fst
    have c2 : Continuous (fun z : Metric.sphere (0 : Space d) 1 × ℝ =>
        z.2 - (P.2 + inner ℝ P.1 (z.1 : Space d))) := by
      fun_prop
    exact (((hβ P).comp c1).measurable.mul
      ((profile_measurable d hχ).comp c2.measurable)).const_mul (a P)
  exact h

private lemma mask_bounds {d : ℕ} {Cb : ℕ → ℝ} {D : ℝ} {β : Param d → Space d → ℂ}
    (hD : 0 ≤ D) (h : MaskReg Cb D β) (P : Param d) :
    (∀ u, ‖β P u‖ ≤ |Cb 0|) ∧ ∀ u v, ‖β P v - β P u‖ ≤ |Cb 1| * D * ‖v - u‖ := by
  constructor
  · intro u
    have h0 := (h P).2 0 u
    rw [norm_iteratedFDeriv_zero, pow_zero, mul_one] at h0
    exact h0.trans (le_abs_self _)
  · intro u v
    have hb : ∀ x ∈ (Set.univ : Set (Space d)), ‖fderiv ℝ (β P) x‖ ≤ |Cb 1| * D := by
      intro x _
      have h1 := (h P).2 1 x
      rw [norm_iteratedFDeriv_one, pow_one] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hD)
    exact Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (fun x _ => ((h P).1.differentiable (by simp)).differentiableAt) hb
      convex_univ (Set.mem_univ u) (Set.mem_univ v)

/-! ### Geometry of one wave seen from the centre of its cube -/

private lemma geo_real {ρ q N H L hh : ℝ} (hN : 0 ≤ N)
    (hN2 : N ^ 2 = ρ ^ 2 - 2 * ρ * q + hh) (hq : q ^ 2 ≤ hh) (hh2 : hh ≤ H ^ 2)
    (hqH : q ≤ H) (hH : 1 ≤ H) (hHL : 16 * H ≤ L) (hρ : L ≤ 4 * ρ) :
    |N - (ρ - q)| ≤ 8 * H ^ 2 / L := by
  have hL : 0 < L := by linarith
  have h3 : L / 8 ≤ ρ - q := by linarith
  have hfac : (N - (ρ - q)) * (N + (ρ - q)) = hh - q ^ 2 := by linear_combination hN2
  have hpos : 0 < N + (ρ - q) := by linarith
  have h0 : 0 ≤ N - (ρ - q) := by
    by_contra hneg
    have h4 := mul_neg_of_neg_of_pos (not_le.mp hneg) hpos
    linarith
  rw [abs_of_nonneg h0, le_div_iff₀ hL]
  have h5 : (N - (ρ - q)) * (L / 8) ≤ (N - (ρ - q)) * (N + (ρ - q)) :=
    mul_le_mul_of_nonneg_left (by linarith) h0
  have h6 : (N - (ρ - q)) * L = 8 * ((N - (ρ - q)) * (L / 8)) := by ring
  rw [h6]
  have h7 : 0 ≤ q ^ 2 := sq_nonneg q
  linarith

private lemma geo_vec {d : ℕ} (u h : Space d) (hu : ‖u‖ = 1) {ρ H L : ℝ} (hρ : 0 < ρ)
    (hh : ‖h‖ ≤ H) (hH : 1 ≤ H) (hHL : 16 * H ≤ L) :
    |inner ℝ h u| ≤ H ∧ ρ - H ≤ ‖ρ • u - h‖ ∧ ‖ρ • u - h‖ ≤ ρ + H ∧
      (L ≤ 4 * ρ → |‖ρ • u - h‖ - (ρ - inner ℝ h u)| ≤ 8 * H ^ 2 / L ∧
        ‖‖ρ • u - h‖⁻¹ • (ρ • u - h) - u‖ ≤ 8 * H / L) := by
  have hru : ‖ρ • u‖ = ρ := by
    rw [norm_smul, hu, mul_one, Real.norm_of_nonneg hρ.le]
  have n1 : ‖ρ • u‖ - ‖h‖ ≤ ‖ρ • u - h‖ := norm_sub_norm_le _ _
  have n2 : ‖ρ • u - h‖ ≤ ‖ρ • u‖ + ‖h‖ := norm_sub_le _ _
  rw [hru] at n1 n2
  have hq : |inner ℝ h u| ≤ ‖h‖ := by
    have h1 := abs_real_inner_le_norm h u
    rwa [hu, mul_one] at h1
  have hh0 : 0 ≤ ‖h‖ := norm_nonneg h
  refine ⟨hq.trans hh, by linarith, by linarith, fun hL4 => ⟨?_, ?_⟩⟩
  · have hsq : ‖ρ • u - h‖ ^ 2 = ρ ^ 2 - 2 * ρ * inner ℝ h u + ‖h‖ ^ 2 := by
      rw [norm_sub_sq_real, hru, real_inner_smul_left, real_inner_comm h u]
      ring
    have hq2 : (inner ℝ h u : ℝ) ^ 2 ≤ ‖h‖ ^ 2 := by
      have h1 := pow_le_pow_left₀ (abs_nonneg _) hq 2
      rwa [sq_abs] at h1
    exact geo_real (norm_nonneg _) hsq hq2 (pow_le_pow_left₀ hh0 hh 2)
      ((le_abs_self _).trans (hq.trans hh)) hH hHL hL4
  · have hL : 0 < L := by linarith
    have hN : 0 < ‖ρ • u - h‖ := by linarith
    obtain ⟨e, he⟩ : ∃ e : Space d, e = ‖ρ • u - h‖⁻¹ • (ρ • u - h) := ⟨_, rfl⟩
    have he1 : ‖e‖ = 1 := by
      rw [he, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hN.ne']
    have he2 : ‖ρ • u - h‖ • e = ρ • u - h := by
      rw [he, smul_inv_smul₀ hN.ne']
    have he3 : ρ • (e - u) = (ρ - ‖ρ • u - h‖) • e - h := by
      rw [smul_sub, sub_smul, he2]
      abel
    have he4 : ρ * ‖e - u‖ ≤ 2 * H := by
      have h1 : ‖ρ • (e - u)‖ = ρ * ‖e - u‖ := by
        rw [norm_smul, Real.norm_of_nonneg hρ.le]
      have h2 : ‖(ρ - ‖ρ • u - h‖) • e - h‖ ≤ |ρ - ‖ρ • u - h‖| + ‖h‖ := by
        refine (norm_sub_le _ _).trans ?_
        rw [norm_smul, he1, mul_one, Real.norm_eq_abs]
      have h3 : |ρ - ‖ρ • u - h‖| ≤ ‖h‖ := by
        rw [abs_le]
        constructor <;> linarith
      rw [← h1, he3]
      linarith
    rw [← he, le_div_iff₀ hL]
    have h5 : L * ‖e - u‖ ≤ 4 * ρ * ‖e - u‖ :=
      mul_le_mul_of_nonneg_right hL4 (norm_nonneg _)
    calc ‖e - u‖ * L = L * ‖e - u‖ := mul_comm _ _
      _ ≤ 4 * ρ * ‖e - u‖ := h5
      _ = 4 * (ρ * ‖e - u‖) := by ring
      _ ≤ 8 * H := by linarith

private lemma near_alg {v1 v2 p1 p2 : ℂ} {C b0 b1 H L e y : ℝ} (hC : 0 ≤ C) (hb0 : 0 ≤ b0)
    (hb1 : 0 ≤ b1) (hH : 1 ≤ H) (hHL : 16 * H ≤ L) (he0 : 0 ≤ e) (he : e ≤ 8 * H ^ 2 / L)
    (hv1 : ‖v1‖ ≤ b0) (hv : ‖v1 - v2‖ ≤ b1 * (8 * H / L))
    (hp : ‖p1 - p2‖ * y ^ 2 ≤ C * e * (1 + e) ^ 2) (hp2 : ‖p2‖ * y ^ 2 ≤ C) :
    ‖v1 * p1 - v2 * p2‖ * y ^ 2 ≤ 32 * C * (b0 + b1) * H ^ 4 / L := by
  have hL : 0 < L := by linarith
  have hH0 : 0 < H := by linarith
  have e1 : 8 * H ^ 2 / L ≤ H / 2 := by
    rw [div_le_iff₀ hL]
    have h1 := mul_le_mul_of_nonneg_left hHL hH0.le
    nlinarith
  have e2 : (1 + e) ^ 2 ≤ (2 * H) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  have e3 : C * e * (1 + e) ^ 2 ≤ C * (8 * H ^ 2 / L) * (2 * H) ^ 2 :=
    mul_le_mul (mul_le_mul_of_nonneg_left he hC) e2 (by positivity) (by positivity)
  have e4 : v1 * p1 - v2 * p2 = v1 * (p1 - p2) + (v1 - v2) * p2 := by ring
  have e5 : ‖v1 * p1 - v2 * p2‖ ≤ b0 * ‖p1 - p2‖ + b1 * (8 * H / L) * ‖p2‖ := by
    rw [e4]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    exact add_le_add (mul_le_mul_of_nonneg_right hv1 (norm_nonneg _))
      (mul_le_mul_of_nonneg_right hv (norm_nonneg _))
  have hH4 : H ≤ H ^ 4 := by
    calc H = H ^ 1 := (pow_one H).symm
      _ ≤ H ^ 4 := pow_le_pow_right₀ hH (by norm_num)
  have hy : 0 ≤ y ^ 2 := sq_nonneg y
  have a1 : b0 * (‖p1 - p2‖ * y ^ 2) ≤ b0 * (C * (8 * H ^ 2 / L) * (2 * H) ^ 2) :=
    mul_le_mul_of_nonneg_left (hp.trans e3) hb0
  have a2 : b1 * (8 * H / L) * (‖p2‖ * y ^ 2) ≤ b1 * (8 * H / L) * C :=
    mul_le_mul_of_nonneg_left hp2 (by positivity)
  have a3 : b1 * (8 * H / L) * C ≤ 32 * C * b1 * H ^ 4 / L := by
    have h1 : b1 * (8 * H / L) * C = 8 * C * b1 * H / L := by ring
    rw [h1]
    refine div_le_div_of_nonneg_right ?_ hL.le
    have h2 := mul_le_mul_of_nonneg_left hH4 (show 0 ≤ 8 * C * b1 by positivity)
    have h3 : 0 ≤ C * b1 * H ^ 4 := by positivity
    linarith
  calc ‖v1 * p1 - v2 * p2‖ * y ^ 2
      ≤ (b0 * ‖p1 - p2‖ + b1 * (8 * H / L) * ‖p2‖) * y ^ 2 :=
        mul_le_mul_of_nonneg_right e5 hy
    _ = b0 * (‖p1 - p2‖ * y ^ 2) + b1 * (8 * H / L) * (‖p2‖ * y ^ 2) := by ring
    _ ≤ b0 * (C * (8 * H ^ 2 / L) * (2 * H) ^ 2) + 32 * C * b1 * H ^ 4 / L :=
        add_le_add a1 (a2.trans a3)
    _ = 32 * C * (b0 + b1) * H ^ 4 / L := by ring

private lemma small_alg {p x L C : ℝ} (hx : L ≤ 2 * x) (hL : 0 < L) (hp : 0 ≤ p)
    (h : x ^ 3 * p ≤ C) : p * x ^ 2 ≤ 2 * C / L := by
  rw [le_div_iff₀ hL]
  calc p * x ^ 2 * L ≤ p * x ^ 2 * (2 * x) :=
        mul_le_mul_of_nonneg_left hx (by positivity)
    _ = 2 * (x ^ 3 * p) := by ring
    _ ≤ 2 * C := by linarith

private lemma far_alg {v1 v2 p1 p2 : ℂ} {C b0 b1 H L s1 s2 : ℝ} (hC : 0 ≤ C) (hb0 : 0 ≤ b0)
    (hb1 : 0 ≤ b1) (hH : 1 ≤ H) (hL : 0 < L) (h1 : (1 + |s1|) ^ 3 * ‖p1‖ ≤ C)
    (h2 : (1 + |s2|) ^ 3 * ‖p2‖ ≤ C) (hs1 : L / 2 ≤ |s1|) (hs2 : L / 2 ≤ |s2|)
    (hs : |s2| ≤ |s1| + 2 * H) (hv1 : ‖v1‖ ≤ b0) (hv2 : ‖v2‖ ≤ b0) :
    ‖v1 * p1 - v2 * p2‖ * (1 + |s2|) ^ 2 ≤ 32 * C * (b0 + b1) * H ^ 4 / L := by
  have k2 : ‖p2‖ * (1 + |s2|) ^ 2 ≤ 2 * C / L :=
    small_alg (by linarith) hL (norm_nonneg _) h2
  have k1 : ‖p1‖ * (1 + |s1|) ^ 2 ≤ 2 * C / L :=
    small_alg (by linarith) hL (norm_nonneg _) h1
  have ha : 0 ≤ |s1| := abs_nonneg s1
  have hw : 1 + |s2| ≤ (1 + |s1|) * (3 * H) := by
    nlinarith [mul_nonneg ha (sub_nonneg.mpr hH)]
  have hw2 : (1 + |s2|) ^ 2 ≤ ((1 + |s1|) * (3 * H)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hw 2
  have k3 : ‖p1‖ * (1 + |s2|) ^ 2 ≤ 9 * H ^ 2 * (2 * C / L) := by
    calc ‖p1‖ * (1 + |s2|) ^ 2 ≤ ‖p1‖ * ((1 + |s1|) * (3 * H)) ^ 2 :=
          mul_le_mul_of_nonneg_left hw2 (norm_nonneg _)
      _ = 9 * H ^ 2 * (‖p1‖ * (1 + |s1|) ^ 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left k1 (by positivity)
  have hn : ‖v1 * p1 - v2 * p2‖ ≤ b0 * ‖p1‖ + b0 * ‖p2‖ := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    exact add_le_add (mul_le_mul_of_nonneg_right hv1 (norm_nonneg _))
      (mul_le_mul_of_nonneg_right hv2 (norm_nonneg _))
  have hH2 : H ^ 2 ≤ H ^ 4 := pow_le_pow_right₀ hH (by norm_num)
  have hH1 : 1 ≤ H ^ 4 := one_le_pow₀ hH
  have hK : 0 ≤ b0 * C := mul_nonneg hb0 hC
  have hK1 : 0 ≤ b1 * C := mul_nonneg hb1 hC
  calc ‖v1 * p1 - v2 * p2‖ * (1 + |s2|) ^ 2
      ≤ (b0 * ‖p1‖ + b0 * ‖p2‖) * (1 + |s2|) ^ 2 :=
        mul_le_mul_of_nonneg_right hn (by positivity)
    _ = b0 * (‖p1‖ * (1 + |s2|) ^ 2) + b0 * (‖p2‖ * (1 + |s2|) ^ 2) := by ring
    _ ≤ b0 * (9 * H ^ 2 * (2 * C / L)) + b0 * (2 * C / L) :=
        add_le_add (mul_le_mul_of_nonneg_left k3 hb0) (mul_le_mul_of_nonneg_left k2 hb0)
    _ = (18 * (b0 * C * H ^ 2) + 2 * (b0 * C * 1)) / L := by ring
    _ ≤ (32 * C * (b0 + b1) * H ^ 4) / L := by
        refine div_le_div_of_nonneg_right ?_ hL.le
        have m1 : b0 * C * H ^ 2 ≤ b0 * C * H ^ 4 := mul_le_mul_of_nonneg_left hH2 hK
        have m2 : b0 * C * 1 ≤ b0 * C * H ^ 4 := mul_le_mul_of_nonneg_left hH1 hK
        have m3 : 0 ≤ b0 * C * H ^ 4 := by positivity
        have m4 : 0 ≤ b1 * C * H ^ 4 := by positivity
        have m5 : 32 * C * (b0 + b1) * H ^ 4 =
            32 * (b0 * C * H ^ 4) + 32 * (b1 * C * H ^ 4) := by ring
        rw [m5]
        linarith

/-- One wave: the masked radial wave against its flat model, seen from the cube centre. -/
private lemma wave_diff {d : ℕ} {φ : ℝ → ℂ} {g : Space d → ℂ} {C b0 b1 H L : ℝ}
    (hC : 0 ≤ C) (hb0 : 0 ≤ b0) (hb1 : 0 ≤ b1) (hH : 1 ≤ H) (hHL : 16 * H ≤ L)
    (hφ1 : ∀ t : ℝ, (1 + |t|) ^ 3 * ‖φ t‖ ≤ C)
    (hφ2 : ∀ s t : ℝ, ‖φ s - φ t‖ * (1 + |t|) ^ 2 ≤ C * |s - t| * (1 + |s - t|) ^ 2)
    (hg0 : ∀ u, ‖g u‖ ≤ b0) (hg1 : ∀ u v, ‖g v - g u‖ ≤ b1 * ‖v - u‖)
    (u h : Space d) (hu : ‖u‖ = 1) (hh : ‖h‖ ≤ H) {ρ r : ℝ} (hρ : 0 < ρ) (hr : L ≤ r) :
    ‖g (‖ρ • u - h‖⁻¹ • (ρ • u - h)) * φ (‖ρ • u - h‖ - r) -
        g u * φ (ρ - r - inner ℝ h u)‖ ≤
      32 * C * (b0 + b1) * H ^ 4 / L * ((1 + |ρ - r - inner ℝ h u|) ^ 2)⁻¹ := by
  have hL : 0 < L := by linarith
  obtain ⟨hq, hN1, hN2, hnear⟩ := geo_vec u h hu hρ hh hH hHL
  have hq' := abs_le.mp hq
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = ‖ρ • u - h‖ := ⟨_, rfl⟩
  obtain ⟨q, hqdef⟩ : ∃ q : ℝ, q = inner ℝ h u := ⟨_, rfl⟩
  rw [← hqdef] at hq' hnear ⊢
  rw [← hN] at hN1 hN2 hnear ⊢
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  have hdiff : N - r - (ρ - r - q) = N - (ρ - q) := by ring
  by_cases hc : L ≤ 4 * ρ
  · obtain ⟨g1, g2⟩ := hnear hc
    refine near_alg hC hb0 hb1 hH hHL (abs_nonneg (N - (ρ - q))) g1 (hg0 _) ?_ ?_ ?_
    · exact (hg1 u _).trans (mul_le_mul_of_nonneg_left g2 hb1)
    · have h1 := hφ2 (N - r) (ρ - r - q)
      rwa [hdiff] at h1
    · refine le_trans ?_ (hφ1 (ρ - r - q))
      have h2 : (1 + |ρ - r - q|) ^ 2 ≤ (1 + |ρ - r - q|) ^ 3 :=
        pow_le_pow_right₀ (by linarith [abs_nonneg (ρ - r - q)]) (by norm_num)
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
  · have hc' := not_le.mp hc
    have k1 : L / 2 ≤ |N - r| := le_trans (by linarith) (neg_le_abs (N - r))
    have k2 : L / 2 ≤ |ρ - r - q| := le_trans (by linarith [hq'.1]) (neg_le_abs (ρ - r - q))
    have k3 : |ρ - r - q| ≤ |N - r| + 2 * H := by
      have h1 := abs_sub_abs_le_abs_sub (ρ - r - q) (N - r)
      have h2 : |ρ - r - q - (N - r)| ≤ 2 * H := by
        rw [abs_le]
        constructor <;> linarith [hq'.1, hq'.2]
      linarith
    exact far_alg hC hb0 hb1 hH hL (hφ1 _) (hφ1 _) k1 k2 k3 (hg0 _) (hg0 _)

private lemma tail_alg {d : ℕ} (hd : 4 ≤ d) {v p : ℂ} {ρ s b0 C : ℝ} (hρ : 0 < ρ)
    (hb0 : 0 ≤ b0) (hs : ρ / 2 ≤ |s|) (hv : ‖v‖ ≤ b0)
    (hp : (1 + |s|) ^ (d + 3) * ‖p‖ ≤ C) :
    ρ ^ (d - 1) * ‖v * p‖ ≤ b0 * C * 2 ^ (d + 3) * ((1 + |ρ|) ^ 2)⁻¹ := by
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), abs_of_pos hρ, norm_mul]
  have h1 : ρ ^ (d - 1) ≤ (1 + ρ) ^ (d - 1) := pow_le_pow_left₀ hρ.le (by linarith) _
  have h2 : (1 + ρ) ^ (d - 1) * (1 + ρ) ^ 2 ≤ (1 + ρ) ^ (d + 3) := by
    rw [← pow_add]
    exact pow_le_pow_right₀ (by linarith) (by omega)
  have h3 : (1 + ρ) ^ (d + 3) ≤ 2 ^ (d + 3) * (1 + |s|) ^ (d + 3) := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by linarith) (by linarith) _
  have h4 : ρ ^ (d - 1) * (1 + ρ) ^ 2 ≤ 2 ^ (d + 3) * (1 + |s|) ^ (d + 3) :=
    (mul_le_mul_of_nonneg_right h1 (by positivity)).trans (h2.trans h3)
  have hC : 0 ≤ (1 + |s|) ^ (d + 3) * ‖p‖ := by positivity
  calc ρ ^ (d - 1) * (‖v‖ * ‖p‖) * (1 + ρ) ^ 2
      = (ρ ^ (d - 1) * (1 + ρ) ^ 2) * (‖v‖ * ‖p‖) := by ring
    _ ≤ (2 ^ (d + 3) * (1 + |s|) ^ (d + 3)) * (‖v‖ * ‖p‖) :=
        mul_le_mul_of_nonneg_right h4 (by positivity)
    _ = 2 ^ (d + 3) * (‖v‖ * ((1 + |s|) ^ (d + 3) * ‖p‖)) := by ring
    _ ≤ 2 ^ (d + 3) * (b0 * C) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hv hp hC hb0) (by positivity)
    _ = b0 * C * 2 ^ (d + 3) := by ring

/-- Pointwise comparison of the whole sum in polar coordinates around `y0`. -/
private lemma cube_pointwise {d : ℕ} (hd : 4 ≤ d) (χ : ℝ → ℂ) {C b0 b1 H L : ℝ}
    (hC : 0 ≤ C) (hb0 : 0 ≤ b0) (hb1 : 0 ≤ b1) (hH : 1 ≤ H) (hHL : 16 * H ≤ L)
    (hφ1 : ∀ t : ℝ, (1 + |t|) ^ (d + 3) * ‖profile d χ t‖ ≤ C)
    (hφ2 : ∀ s t : ℝ, ‖profile d χ s - profile d χ t‖ * (1 + |t|) ^ 2 ≤
      C * |s - t| * (1 + |s - t|) ^ 2)
    (T : Finset (Param d)) (a : Param d → ℂ) (β : Param d → Space d → ℂ) (y0 : Space d)
    (hrad : ∀ P ∈ T, L ≤ P.2 ∧ P.2 < 2 * L) (ha : ∀ P ∈ T, ‖a P‖ ≤ 1)
    (hy : ∀ P ∈ T, ‖P.1 - y0‖ ≤ H) (hβ0 : ∀ P u, ‖β P u‖ ≤ b0)
    (hβ1 : ∀ P u v, ‖β P v - β P u‖ ≤ b1 * ‖v - u‖)
    (u : Metric.sphere (0 : Space d) 1) {ρ : ℝ} (hρ : 0 < ρ) :
    ρ ^ (d - 1) * ‖maskedSum d χ a β T (ρ • (u : Space d) + y0)‖ ≤
      (8 * L) ^ (d - 1) * ‖flatSum d χ a β T (u, ρ + inner ℝ y0 (u : Space d))‖ +
        ∑ P ∈ T, ((8 * L) ^ (d - 1) * (32 * C * (b0 + b1) * H ^ 4 / L) *
            ((1 + |ρ - (P.2 + inner ℝ (P.1 - y0) (u : Space d))|) ^ 2)⁻¹ +
          b0 * C * 2 ^ (d + 3) * ((1 + |ρ|) ^ 2)⁻¹) := by
  have hL : 0 < L := by linarith
  have hu : ‖(u : Space d)‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
  have hφ3 : ∀ t : ℝ, (1 + |t|) ^ 3 * ‖profile d χ t‖ ≤ C := fun t =>
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith [abs_nonneg t]) (by omega))
      (norm_nonneg _)).trans (hφ1 t)
  have hS : maskedSum d χ a β T (ρ • (u : Space d) + y0) =
      ∑ P ∈ T, a P * (β P (‖ρ • (u : Space d) - (P.1 - y0)‖⁻¹ •
          (ρ • (u : Space d) - (P.1 - y0))) *
        profile d χ (‖ρ • (u : Space d) - (P.1 - y0)‖ - P.2)) := by
    unfold maskedSum
    refine Finset.sum_congr rfl (fun P _ => ?_)
    have e : ρ • (u : Space d) + y0 - P.1 = ρ • (u : Space d) - (P.1 - y0) := by abel
    rw [e]
  have hF : flatSum d χ a β T (u, ρ + inner ℝ y0 (u : Space d)) =
      ∑ P ∈ T, a P * (β P (u : Space d) *
        profile d χ (ρ - P.2 - inner ℝ (P.1 - y0) (u : Space d))) := by
    unfold flatSum
    refine Finset.sum_congr rfl (fun P _ => ?_)
    have e : ρ + inner ℝ y0 (u : Space d) - piProj (u : Space d) P =
        ρ - P.2 - inner ℝ (P.1 - y0) (u : Space d) := by
      unfold piProj
      rw [inner_sub_left]
      ring
    change a P * (β P (u : Space d) *
      profile d χ (ρ + inner ℝ y0 (u : Space d) - piProj (u : Space d) P)) = _
    rw [e]
  have hW0 : 0 ≤ 32 * C * (b0 + b1) * H ^ 4 / L := by positivity
  have hB20 : 0 ≤ b0 * C * 2 ^ (d + 3) := by positivity
  have h8 : 0 ≤ (8 * L) ^ (d - 1) := by positivity
  rw [hS, hF]
  by_cases hc : ρ ≤ 8 * L
  · have hw : ρ ^ (d - 1) ≤ (8 * L) ^ (d - 1) := pow_le_pow_left₀ hρ.le hc _
    have hterm : ∀ P ∈ T,
        ‖a P * (β P (‖ρ • (u : Space d) - (P.1 - y0)‖⁻¹ •
              (ρ • (u : Space d) - (P.1 - y0))) *
            profile d χ (‖ρ • (u : Space d) - (P.1 - y0)‖ - P.2)) -
          a P * (β P (u : Space d) *
            profile d χ (ρ - P.2 - inner ℝ (P.1 - y0) (u : Space d)))‖ ≤
        32 * C * (b0 + b1) * H ^ 4 / L *
          ((1 + |ρ - (P.2 + inner ℝ (P.1 - y0) (u : Space d))|) ^ 2)⁻¹ := by
      intro P hP
      rw [← mul_sub, norm_mul]
      refine (mul_le_of_le_one_left (norm_nonneg _) (ha P hP)).trans ?_
      rw [← sub_sub ρ P.2]
      exact wave_diff (g := β P) (φ := profile d χ) hC hb0 hb1 hH hHL hφ3 hφ2 (hβ0 P) (hβ1 P)
        (u : Space d) (P.1 - y0) hu (hy P hP) hρ (hrad P hP).1
    have hsum := (norm_sum_le T _).trans (Finset.sum_le_sum hterm)
    rw [Finset.sum_sub_distrib] at hsum
    obtain ⟨M, hM⟩ : ∃ M : ℂ, M = ∑ P ∈ T, a P * (β P (‖ρ • (u : Space d) - (P.1 - y0)‖⁻¹ •
          (ρ • (u : Space d) - (P.1 - y0))) *
        profile d χ (‖ρ • (u : Space d) - (P.1 - y0)‖ - P.2)) := ⟨_, rfl⟩
    obtain ⟨G, hG⟩ : ∃ G : ℂ, G = ∑ P ∈ T, a P * (β P (u : Space d) *
        profile d χ (ρ - P.2 - inner ℝ (P.1 - y0) (u : Space d))) := ⟨_, rfl⟩
    rw [← hM, ← hG] at hsum ⊢
    have h1 : ‖M‖ ≤ ‖G‖ + ‖M - G‖ := by
      calc ‖M‖ = ‖G + (M - G)‖ := by congr 1; ring
        _ ≤ _ := norm_add_le _ _
    calc ρ ^ (d - 1) * ‖M‖ ≤ (8 * L) ^ (d - 1) * ‖M‖ :=
          mul_le_mul_of_nonneg_right hw (norm_nonneg _)
      _ ≤ (8 * L) ^ (d - 1) * (‖G‖ + ∑ P ∈ T, 32 * C * (b0 + b1) * H ^ 4 / L *
            ((1 + |ρ - (P.2 + inner ℝ (P.1 - y0) (u : Space d))|) ^ 2)⁻¹) :=
          mul_le_mul_of_nonneg_left (by linarith) h8
      _ = (8 * L) ^ (d - 1) * ‖G‖ + ∑ P ∈ T,
            (8 * L) ^ (d - 1) * (32 * C * (b0 + b1) * H ^ 4 / L) *
              ((1 + |ρ - (P.2 + inner ℝ (P.1 - y0) (u : Space d))|) ^ 2)⁻¹ := by
          rw [mul_add, Finset.mul_sum]
          congr 1
          exact Finset.sum_congr rfl (fun P _ => by ring)
      _ ≤ _ := by
          refine add_le_add le_rfl (Finset.sum_le_sum (fun P _ => ?_))
          exact le_add_of_nonneg_right (mul_nonneg hB20 (by positivity))
  · have hc' := not_le.mp hc
    have hterm : ∀ P ∈ T,
        ρ ^ (d - 1) * ‖a P * (β P (‖ρ • (u : Space d) - (P.1 - y0)‖⁻¹ •
              (ρ • (u : Space d) - (P.1 - y0))) *
            profile d χ (‖ρ • (u : Space d) - (P.1 - y0)‖ - P.2))‖ ≤
        (8 * L) ^ (d - 1) * (32 * C * (b0 + b1) * H ^ 4 / L) *
            ((1 + |ρ - (P.2 + inner ℝ (P.1 - y0) (u : Space d))|) ^ 2)⁻¹ +
          b0 * C * 2 ^ (d + 3) * ((1 + |ρ|) ^ 2)⁻¹ := by
      intro P hP
      have hN := (geo_vec (u : Space d) (P.1 - y0) hu hρ (hy P hP) hH hHL).2.1
      have hr := (hrad P hP).2
      have hs : ρ / 2 ≤ |‖ρ • (u : Space d) - (P.1 - y0)‖ - P.2| :=
        le_trans (by linarith) (le_abs_self _)
      have h1 := tail_alg hd hρ hb0 hs (hβ0 P (‖ρ • (u : Space d) - (P.1 - y0)‖⁻¹ •
              (ρ • (u : Space d) - (P.1 - y0)))) (hφ1 _)
      have h2 : 0 ≤ (8 * L) ^ (d - 1) * (32 * C * (b0 + b1) * H ^ 4 / L) *
            ((1 + |ρ - (P.2 + inner ℝ (P.1 - y0) (u : Space d))|) ^ 2)⁻¹ :=
        mul_nonneg (mul_nonneg h8 hW0) (by positivity)
      refine le_trans ?_ (h1.trans (le_add_of_nonneg_left h2))
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [norm_mul (a P)]
      exact mul_le_of_le_one_left (norm_nonneg _) (ha P hP)
    refine le_trans ?_ (le_add_of_nonneg_left (mul_nonneg h8 (norm_nonneg _)))
    refine le_trans (mul_le_mul_of_nonneg_left (norm_sum_le T _) (by positivity)) ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum hterm

/-- The transfer for one cube of parameters with spatial centre `y0`. -/
private lemma cube_l1 {d : ℕ} (hd : 4 ≤ d) {χ : ℝ → ℂ}
    (hχ1 : ContDiff ℝ (∞ : WithTop ℕ∞) χ) (hχ2 : HasCompactSupport χ)
    (hχ3 : tsupport χ ⊆ Set.Ioi (0 : ℝ)) :
    ∃ C1 : ℝ, 1 ≤ C1 ∧ ∀ (b0 b1 A H L : ℝ) (T : Finset (Param d)) (a : Param d → ℂ)
      (β : Param d → Space d → ℂ) (y0 : Space d),
      0 ≤ b0 → 0 ≤ b1 → 0 < A → 1 ≤ H → 16 * H ≤ L →
      (∀ P ∈ T, L ≤ P.2 ∧ P.2 < 2 * L) → (∀ P ∈ T, ‖a P‖ ≤ 1) →
      (∀ P ∈ T, ‖P.1 - y0‖ ≤ H) → (∀ P, Continuous (β P)) → (∀ P u, ‖β P u‖ ≤ b0) →
      (∀ P u v, ‖β P v - β P u‖ ≤ b1 * ‖v - u‖) →
      C1 * (b0 + b1) * H ^ 4 ≤ A * L →
      (∫⁻ x, ENNReal.ofReal ‖maskedSum d χ a β T x‖) ≤
        ENNReal.ofReal ((8 * L) ^ (d - 1)) *
          (∫⁻ z, ENNReal.ofReal ‖flatSum d χ a β T z‖
            ∂((volume : Measure (Space d)).toSphere.prod volume)) +
        ENNReal.ofReal (C1 * A * (L ^ (d - 1) * (T.card : ℝ))) := by
  obtain ⟨C, hC1, hφ1, hφ2⟩ := profile_bounds d hχ1 hχ2 hχ3 (d + 3) (by omega)
  have hC : 0 ≤ C := by linarith
  obtain ⟨σ, hσ⟩ : ∃ σ : Measure (Metric.sphere (0 : Space d) 1),
      σ = (volume : Measure (Space d)).toSphere := ⟨_, rfl⟩
  have : IsFiniteMeasure σ := by rw [hσ]; infer_instance
  obtain ⟨J, hJ⟩ : ∃ J : ℝ≥0∞, J = ∫⁻ t : ℝ, jbr t := ⟨_, rfl⟩
  have hJtop : J * σ Set.univ ≠ ⊤ :=
    ENNReal.mul_ne_top (by rw [hJ]; exact jbr_lt_top.ne) (measure_ne_top σ _)
  obtain ⟨J1, hJ1⟩ : ∃ J1 : ℝ, J1 = (J * σ Set.univ).toReal := ⟨_, rfl⟩
  have hJ10 : 0 ≤ J1 := by rw [hJ1]; exact ENNReal.toReal_nonneg
  have hJ2 : J * σ Set.univ = ENNReal.ofReal J1 := by rw [hJ1, ENNReal.ofReal_toReal hJtop]
  have h8 : (0 : ℝ) < 8 ^ (d - 1) := by positivity
  have h2d : (0 : ℝ) < 2 ^ (d + 3) := by positivity
  refine ⟨32 * C + C * 2 ^ (d + 3) + (8 ^ (d - 1) * (1 + J1) + J1), ?_, ?_⟩
  · have h1 : 0 ≤ C * 2 ^ (d + 3) := by positivity
    have h2 : 0 ≤ 8 ^ (d - 1) * (1 + J1) := by positivity
    linarith
  intro b0 b1 A H L T a β y0 hb0 hb1 hA hH hHL hrad ha hy hβc hβ0 hβ1 hsize
  have hL : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  obtain ⟨W, hW⟩ : ∃ W : ℝ, W = (8 * L) ^ (d - 1) := ⟨_, rfl⟩
  have hW0 : 0 ≤ W := by rw [hW]; positivity
  obtain ⟨B1, hB1⟩ : ∃ B1 : ℝ, B1 = W * (32 * C * (b0 + b1) * H ^ 4 / L) := ⟨_, rfl⟩
  have hB10 : 0 ≤ B1 := by rw [hB1]; positivity
  obtain ⟨B2, hB2⟩ : ∃ B2 : ℝ, B2 = b0 * C * 2 ^ (d + 3) := ⟨_, rfl⟩
  have hB20 : 0 ≤ B2 := by rw [hB2]; positivity
  have hMm : Measurable (fun x : Space d => ENNReal.ofReal ‖maskedSum d χ a β T (x + y0)‖) :=
    (((maskedSum_measurable d hχ1.continuous a hβc T).comp
      (measurable_id.add_const y0)).norm).ennreal_ofReal
  have hFm : Measurable (fun z : Metric.sphere (0 : Space d) 1 × ℝ =>
      ENNReal.ofReal ‖flatSum d χ a β T z‖) :=
    ((flatSum_measurable d hχ1.continuous a hβc T).norm).ennreal_ofReal
  -- translation to `y0` and polar coordinates
  have s1 : (∫⁻ x : Space d, ENNReal.ofReal ‖maskedSum d χ a β T x‖) =
      ∫⁻ u : Metric.sphere (0 : Space d) 1, (∫⁻ ρ in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (ρ ^ (d - 1)) *
          ENNReal.ofReal ‖maskedSum d χ a β T (ρ • (u : Space d) + y0)‖) ∂σ := by
    refine Eq.trans (lintegral_add_right_eq_self (μ := (volume : Measure (Space d)))
      (fun x => ENNReal.ofReal ‖maskedSum d χ a β T x‖) y0).symm ?_
    rw [hσ]
    exact polar_lintegral hd hMm
  -- the inner integral
  have s2 : ∀ u : Metric.sphere (0 : Space d) 1, (∫⁻ ρ in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (ρ ^ (d - 1)) *
          ENNReal.ofReal ‖maskedSum d χ a β T (ρ • (u : Space d) + y0)‖) ≤
      ENNReal.ofReal W * (∫⁻ t : ℝ, ENNReal.ofReal ‖flatSum d χ a β T (u, t)‖) +
        (T.card : ℝ≥0∞) * (ENNReal.ofReal B1 * J + ENNReal.ofReal B2 * J) := by
    intro u
    have p1 : ∀ ρ ∈ Set.Ioi (0 : ℝ), ENNReal.ofReal (ρ ^ (d - 1)) *
          ENNReal.ofReal ‖maskedSum d χ a β T (ρ • (u : Space d) + y0)‖ ≤
        ENNReal.ofReal W *
            ENNReal.ofReal ‖flatSum d χ a β T (u, ρ + inner ℝ y0 (u : Space d))‖ +
          ∑ P ∈ T, (ENNReal.ofReal B1 *
              jbr (ρ - (P.2 + inner ℝ (P.1 - y0) (u : Space d))) +
            ENNReal.ofReal B2 * jbr ρ) := by
      intro ρ hρ
      have hρ0 : 0 < ρ := hρ
      have q1 := cube_pointwise hd χ hC hb0 hb1 hH hHL hφ1 hφ2 T a β y0 hrad ha hy hβ0 hβ1 u hρ0
      rw [← hW, ← hB1, ← hB2] at q1
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine (ENNReal.ofReal_le_ofReal q1).trans (le_of_eq ?_)
      have q2 : ∀ P ∈ T, 0 ≤ B1 *
            ((1 + |ρ - (P.2 + inner ℝ (P.1 - y0) (u : Space d))|) ^ 2)⁻¹ +
          B2 * ((1 + |ρ|) ^ 2)⁻¹ := fun P _ =>
        add_nonneg (mul_nonneg hB10 (by positivity)) (mul_nonneg hB20 (by positivity))
      rw [ENNReal.ofReal_add (mul_nonneg hW0 (norm_nonneg _)) (Finset.sum_nonneg q2),
        ENNReal.ofReal_mul hW0, ENNReal.ofReal_sum_of_nonneg q2]
      congr 1
      refine Finset.sum_congr rfl (fun P _ => ?_)
      rw [ENNReal.ofReal_add (mul_nonneg hB10 (by positivity))
        (mul_nonneg hB20 (by positivity)), ENNReal.ofReal_mul hB10, ENNReal.ofReal_mul hB20]
      rfl
    have mj : ∀ P : Param d, Measurable (fun ρ : ℝ => ENNReal.ofReal B1 *
          jbr (ρ - (P.2 + inner ℝ (P.1 - y0) (u : Space d))) + ENNReal.ofReal B2 * jbr ρ) :=
      fun P => ((jbr_measurable.comp (measurable_id.sub_const _)).const_mul _).add
        (jbr_measurable.const_mul _)
    have p2 : ∀ P ∈ T, (∫⁻ ρ : ℝ, (ENNReal.ofReal B1 *
          jbr (ρ - (P.2 + inner ℝ (P.1 - y0) (u : Space d))) + ENNReal.ofReal B2 * jbr ρ)) =
        ENNReal.ofReal B1 * J + ENNReal.ofReal B2 * J := by
      intro P _
      rw [lintegral_add_right _ (jbr_measurable.const_mul _),
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, jbr_shift, ← hJ]
    refine (setLIntegral_mono' measurableSet_Ioi p1).trans
      ((setLIntegral_le_lintegral _ _).trans (le_of_eq ?_))
    rw [lintegral_add_right _ (Finset.measurable_fun_sum T (fun P _ => mj P)),
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_finsetSum T (fun P _ => mj P), Finset.sum_congr rfl p2, Finset.sum_const,
      nsmul_eq_mul]
    congr 2
    exact lintegral_add_right_eq_self (μ := (volume : Measure ℝ))
      (fun t : ℝ => ENNReal.ofReal ‖flatSum d χ a β T (u, t)‖) (inner ℝ y0 (u : Space d))
  -- the outer integral
  have s3 : (∫⁻ x : Space d, ENNReal.ofReal ‖maskedSum d χ a β T x‖) ≤
      ENNReal.ofReal W * (∫⁻ z, ENNReal.ofReal ‖flatSum d χ a β T z‖ ∂(σ.prod volume)) +
        (T.card : ℝ≥0∞) * (ENNReal.ofReal B1 * J + ENNReal.ofReal B2 * J) * σ Set.univ := by
    rw [s1]
    refine (lintegral_mono s2).trans ?_
    rw [lintegral_add_right _ measurable_const, lintegral_const,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine add_le_add (mul_le_mul' le_rfl (le_of_eq ?_)) le_rfl
    exact (lintegral_prod (fun z : Metric.sphere (0 : Space d) 1 × ℝ =>
      ENNReal.ofReal ‖flatSum d χ a β T z‖) hFm.aemeasurable).symm
  -- the constants
  have hn0 : (0 : ℝ) ≤ (T.card : ℝ) := Nat.cast_nonneg _
  have s4 : (T.card : ℝ≥0∞) * (ENNReal.ofReal B1 * J + ENNReal.ofReal B2 * J) * σ Set.univ =
      ENNReal.ofReal ((T.card : ℝ) * (B1 + B2) * J1) := by
    have r1 : (T.card : ℝ≥0∞) * (ENNReal.ofReal B1 * J + ENNReal.ofReal B2 * J) * σ Set.univ =
        (T.card : ℝ≥0∞) * (ENNReal.ofReal B1 + ENNReal.ofReal B2) * (J * σ Set.univ) := by ring
    rw [r1, hJ2, ← ENNReal.ofReal_add hB10 hB20, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul hn0, ← ENNReal.ofReal_mul (mul_nonneg hn0 (add_nonneg hB10 hB20))]
  rw [s4, hW, hσ] at s3
  refine s3.trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal ?_))
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = L ^ (d - 1) := ⟨_, rfl⟩
  have hY0 : 0 < Y := by rw [hY]; positivity
  have hYL : L ≤ Y := by
    rw [hY]
    calc L = L ^ 1 := (pow_one L).symm
      _ ≤ L ^ (d - 1) := pow_le_pow_right₀ hL1 (by omega)
  have hWY : W = 8 ^ (d - 1) * Y := by rw [hW, hY, mul_pow]
  have hbH : 0 ≤ (b0 + b1) * H ^ 4 := by positivity
  have hH4 : 1 ≤ H ^ 4 := one_le_pow₀ hH
  have hK0 : 0 ≤ 8 ^ (d - 1) * (1 + J1) + J1 := by positivity
  have z1 : 32 * C * (b0 + b1) * H ^ 4 ≤ A * L := by
    refine le_trans ?_ hsize
    have h1 : 32 * C ≤ 32 * C + C * 2 ^ (d + 3) + (8 ^ (d - 1) * (1 + J1) + J1) := by
      have h2 : 0 ≤ C * 2 ^ (d + 3) := by positivity
      linarith
    calc 32 * C * (b0 + b1) * H ^ 4 = 32 * C * ((b0 + b1) * H ^ 4) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h1 hbH
      _ = _ := by ring
  have z2 : B2 ≤ A * L := by
    refine le_trans ?_ hsize
    have h1 : C * 2 ^ (d + 3) ≤
        32 * C + C * 2 ^ (d + 3) + (8 ^ (d - 1) * (1 + J1) + J1) := by linarith
    have h4 : b0 ≤ (b0 + b1) * H ^ 4 := by
      calc b0 ≤ (b0 + b1) * 1 := by linarith
        _ ≤ _ := mul_le_mul_of_nonneg_left hH4 (by linarith)
    have h5 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ C * 2 ^ (d + 3) by positivity)
    rw [hB2]
    calc b0 * C * 2 ^ (d + 3) = C * 2 ^ (d + 3) * b0 := by ring
      _ ≤ C * 2 ^ (d + 3) * ((b0 + b1) * H ^ 4) := h5
      _ ≤ (32 * C + C * 2 ^ (d + 3) + (8 ^ (d - 1) * (1 + J1) + J1)) *
            ((b0 + b1) * H ^ 4) := mul_le_mul_of_nonneg_right h1 hbH
      _ = _ := by ring
  have z3 : B1 ≤ 8 ^ (d - 1) * Y * A := by
    rw [hB1, hWY]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [div_le_iff₀ hL]
    exact z1
  have z4 : B2 ≤ Y * A := by
    refine z2.trans ?_
    rw [mul_comm A L]
    exact mul_le_mul_of_nonneg_right hYL hA.le
  have z5 : (B1 + B2) * J1 ≤ (8 ^ (d - 1) * Y * A + Y * A) * J1 :=
    mul_le_mul_of_nonneg_right (add_le_add z3 z4) hJ10
  have z6 : 0 ≤ (32 * C + C * 2 ^ (d + 3) + 8 ^ (d - 1)) * (A * Y) := by positivity
  have z7 : (B1 + B2) * J1 ≤
      (32 * C + C * 2 ^ (d + 3) + (8 ^ (d - 1) * (1 + J1) + J1)) * (A * Y) := by
    have e : (32 * C + C * 2 ^ (d + 3) + (8 ^ (d - 1) * (1 + J1) + J1)) * (A * Y) =
        (32 * C + C * 2 ^ (d + 3) + 8 ^ (d - 1)) * (A * Y) +
          (8 ^ (d - 1) * Y * A + Y * A) * J1 := by ring
    rw [e]
    linarith
  have z8 := mul_le_mul_of_nonneg_right z7 hn0
  rw [← hY]
  calc (T.card : ℝ) * (B1 + B2) * J1
      = ((B1 + B2) * J1) * (T.card : ℝ) := by ring
    _ ≤ _ := z8
    _ = _ := by ring

/-- Points of one lattice cube have close spatial parts. -/
private lemma cube_diam {d : ℕ} (hd : 4 ≤ d) {Z : ℝ} (hZ : 0 < Z) {P Q : Param d}
    (h : cubeIdx Z P = cubeIdx Z Q) : ‖P.1 - Q.1‖ ≤ (d : ℝ) * Z := by
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
  have h1 : ∀ i : Fin d, ((P.1 - Q.1) i) ^ 2 ≤ Z ^ 2 := by
    intro i
    have h2 : ⌊P.1 i / Z⌋ = ⌊Q.1 i / Z⌋ := congrFun (congrArg Prod.fst h) i
    have h3 := Int.abs_sub_lt_one_of_floor_eq_floor h2
    rw [← sub_div, abs_div, abs_of_pos hZ, div_lt_one hZ] at h3
    have h4 : (P.1 - Q.1) i = P.1 i - Q.1 i := by simp
    rw [h4, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h3.le 2
  have h5 : ‖P.1 - Q.1‖ ^ 2 ≤ ((d : ℝ) * Z) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    calc ∑ i, ((P.1 - Q.1) i) ^ 2 ≤ ∑ _i : Fin d, Z ^ 2 := Finset.sum_le_sum (fun i _ => h1 i)
      _ = (d : ℝ) * Z ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ (d : ℝ) * ((d : ℝ) * Z ^ 2) :=
          mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) hd1) (by linarith)
      _ = _ := by ring
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp h5

/-- **Lemma 4.1 (sphere-to-local transfer, `L^1` form, one scale `L`).** -/
private lemma l1_transfer (d : ℕ) (hd : 4 ≤ d) (χ : ℝ → ℂ)
    (hχ1 : ContDiff ℝ (∞ : WithTop ℕ∞) χ) (hχ2 : HasCompactSupport χ)
    (hχ3 : tsupport χ ⊆ Ioi (0 : ℝ))
    (Cb : ℕ → ℝ) (C0 M : ℝ) (hC0 : 1 ≤ C0) (hM : 0 ≤ M) :
    ∃ K C : ℝ, 1 ≤ K ∧ 0 < C ∧
      ∀ (V D Z A L : ℝ) (T : Finset (Param d)) (a : Param d → ℂ)
        (β : Param d → Space d → ℂ),
        2 ≤ V → 1 ≤ D → D ≤ C0 * V ^ M → 1 ≤ Z → Z ≤ C0 * V ^ M →
        V ^ (-2 : ℝ) ≤ A → V ^ K ≤ L →
        (∀ P ∈ T, L ≤ P.2 ∧ P.2 < 2 * L) → (∀ P ∈ T, ‖a P‖ ≤ 1) →
        MaskReg Cb D β →
        (∑ ν ∈ T.image (cubeIdx Z),
          ∫⁻ z, ENNReal.ofReal ‖flatSum d χ a β (T.filter (fun P => cubeIdx Z P = ν)) z‖
              ∂((volume : Measure (Space d)).toSphere.prod volume) ≤
            ENNReal.ofReal (A * (T.card : ℝ))) →
        ∫⁻ x, ENNReal.ofReal ‖maskedSum d χ a β T x‖ ≤
          ENNReal.ofReal (C * A * (L ^ (d - 1) * (T.card : ℝ))) := by
  obtain ⟨C1, hC1, hcube⟩ := cube_l1 hd hχ1 hχ2 hχ3
  have hC10 : 0 < C1 := by linarith
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
  have hd0 : (0 : ℝ) < (d : ℝ) := by linarith
  have hC00 : 0 < C0 := by linarith
  obtain ⟨G, hG⟩ : ∃ G : ℝ, G = C1 * (|Cb 0| + |Cb 1| * C0) * ((d : ℝ) * C0) ^ 4 := ⟨_, rfl⟩
  have hG0 : 0 ≤ G := by rw [hG]; positivity
  obtain ⟨κ, hκ⟩ := pow_unbounded_of_one_lt (G + 16 * ((d : ℝ) * C0)) (one_lt_two (α := ℝ))
  refine ⟨5 * M + 2 + (κ : ℝ), 8 ^ (d - 1) + C1, ?_, by positivity, ?_⟩
  · have h1 : (0 : ℝ) ≤ (κ : ℝ) := Nat.cast_nonneg κ
    linarith
  intro V D Z A L T a β hV hD1 hD2 hZ1 hZ2 hA hKL hrad ha hβ hflat
  have hV0 : 0 < V := by linarith
  have hV1 : 1 ≤ V := by linarith
  have hD0 : 0 ≤ D := by linarith
  have hZ0 : 0 < Z := by linarith
  obtain ⟨v, hv⟩ : ∃ v : ℝ, v = V ^ M := ⟨_, rfl⟩
  have hv1 : 1 ≤ v := by rw [hv]; exact Real.one_le_rpow hV1 hM
  have hv0 : 0 < v := by linarith
  rw [← hv] at hD2 hZ2
  have hA0 : 0 < A := lt_of_lt_of_le (Real.rpow_pos_of_pos hV0 _) hA
  have hκV : G + 16 * ((d : ℝ) * C0) ≤ V ^ κ :=
    hκ.le.trans (pow_le_pow_left₀ (by norm_num) hV κ)
  have hVκ : 0 < V ^ κ := pow_pos hV0 κ
  have hpow : V ^ (5 * M + 2 + (κ : ℝ)) = v ^ 5 * V ^ 2 * V ^ κ := by
    have e1 : V ^ (5 * M) = v ^ 5 := by
      rw [hv, ← Real.rpow_natCast (V ^ M) 5, ← Real.rpow_mul hV0.le]
      congr 1
      push_cast
      ring
    rw [Real.rpow_add hV0, Real.rpow_add hV0, e1, Real.rpow_two, Real.rpow_natCast]
  rw [hpow] at hKL
  have hV2 : 1 ≤ V ^ 2 := one_le_pow₀ hV1
  have hv5 : v ≤ v ^ 5 := by
    calc v = v ^ 1 := (pow_one v).symm
      _ ≤ v ^ 5 := pow_le_pow_right₀ hv1 (by norm_num)
  have hv50 : 0 < v ^ 5 := pow_pos hv0 5
  have hL0 : 0 < L := lt_of_lt_of_le (by positivity) hKL
  -- the cube size
  obtain ⟨H, hH⟩ : ∃ H : ℝ, H = (d : ℝ) * Z := ⟨_, rfl⟩
  have hH1 : 1 ≤ H := by
    rw [hH]
    calc (1 : ℝ) = 1 * 1 := by norm_num
      _ ≤ _ := mul_le_mul hd1 hZ1 (by norm_num) hd0.le
  have hH0 : 0 ≤ H := by linarith
  have hH2 : H ≤ (d : ℝ) * C0 * v := by
    rw [hH, mul_assoc]
    exact mul_le_mul_of_nonneg_left hZ2 hd0.le
  have hHL : 16 * H ≤ L := by
    refine le_trans ?_ hKL
    calc 16 * H ≤ 16 * ((d : ℝ) * C0) * v := by linarith
      _ ≤ V ^ κ * v := mul_le_mul_of_nonneg_right (by linarith) hv0.le
      _ ≤ V ^ κ * (v ^ 5 * V ^ 2) := by
          refine mul_le_mul_of_nonneg_left ?_ hVκ.le
          calc v ≤ v ^ 5 * 1 := by linarith
            _ ≤ _ := mul_le_mul_of_nonneg_left hV2 hv50.le
      _ = _ := by ring
  have hsize : C1 * (|Cb 0| + |Cb 1| * D) * H ^ 4 ≤ A * L := by
    have i1 : |Cb 0| + |Cb 1| * D ≤ (|Cb 0| + |Cb 1| * C0) * v := by
      have j1 : |Cb 0| * 1 ≤ |Cb 0| * v := mul_le_mul_of_nonneg_left hv1 (abs_nonneg _)
      have j2 : |Cb 1| * D ≤ |Cb 1| * (C0 * v) := mul_le_mul_of_nonneg_left hD2 (abs_nonneg _)
      calc |Cb 0| + |Cb 1| * D ≤ |Cb 0| * v + |Cb 1| * (C0 * v) := by linarith
        _ = _ := by ring
    have i2 : H ^ 4 ≤ ((d : ℝ) * C0 * v) ^ 4 := pow_le_pow_left₀ hH0 hH2 4
    have i3 : C1 * (|Cb 0| + |Cb 1| * D) * H ^ 4 ≤ G * v ^ 5 := by
      calc C1 * (|Cb 0| + |Cb 1| * D) * H ^ 4
          ≤ C1 * ((|Cb 0| + |Cb 1| * C0) * v) * ((d : ℝ) * C0 * v) ^ 4 :=
            mul_le_mul (mul_le_mul_of_nonneg_left i1 hC10.le) i2 (by positivity) (by positivity)
        _ = G * v ^ 5 := by rw [hG]; ring
    have i4 : G * v ^ 5 ≤ V ^ κ * v ^ 5 := by
      refine mul_le_mul_of_nonneg_right ?_ hv50.le
      have h1 : 0 ≤ 16 * ((d : ℝ) * C0) := by positivity
      linarith
    have i5 : V ^ (-2 : ℝ) * V ^ 2 = 1 := by
      rw [Real.rpow_neg hV0.le, Real.rpow_two, inv_mul_cancel₀ (by positivity)]
    calc C1 * (|Cb 0| + |Cb 1| * D) * H ^ 4 ≤ V ^ κ * v ^ 5 := i3.trans i4
      _ = V ^ (-2 : ℝ) * V ^ 2 * (V ^ κ * v ^ 5) := by rw [i5, one_mul]
      _ = V ^ (-2 : ℝ) * (v ^ 5 * V ^ 2 * V ^ κ) := by ring
      _ ≤ A * L := mul_le_mul hA hKL (by positivity) hA0.le
  have hβc : ∀ P, Continuous (β P) := fun P => (hβ P).1.continuous
  -- sum over the cubes
  have hsplit : ∀ x : Space d, maskedSum d χ a β T x =
      ∑ ν ∈ T.image (cubeIdx Z),
        maskedSum d χ a β (T.filter (fun P => cubeIdx Z P = ν)) x := by
    intro x
    unfold maskedSum
    exact (Finset.sum_fiberwise_of_maps_to
      (fun P hP => Finset.mem_image_of_mem (cubeIdx Z) hP) _).symm
  simp only [hsplit]
  have htri : ∫⁻ x : Space d, ENNReal.ofReal
      ‖∑ ν ∈ T.image (cubeIdx Z), maskedSum d χ a β (T.filter (fun P => cubeIdx Z P = ν)) x‖ ≤
      ∑ ν ∈ T.image (cubeIdx Z),
        ∫⁻ x : Space d, ENNReal.ofReal
          ‖maskedSum d χ a β (T.filter (fun P => cubeIdx Z P = ν)) x‖ := by
    calc ∫⁻ x : Space d, ENNReal.ofReal
          ‖∑ ν ∈ T.image (cubeIdx Z), maskedSum d χ a β (T.filter (fun P => cubeIdx Z P = ν)) x‖
        ≤ ∫⁻ x : Space d, ∑ ν ∈ T.image (cubeIdx Z),
            ENNReal.ofReal ‖maskedSum d χ a β (T.filter (fun P => cubeIdx Z P = ν)) x‖ := by
          refine lintegral_mono (fun x => ?_)
          rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => norm_nonneg _)]
          exact ENNReal.ofReal_le_ofReal (norm_sum_le _ _)
      _ = _ := lintegral_finsetSum _ (fun ν _ =>
          ((maskedSum_measurable d hχ1.continuous a hβc _).norm).ennreal_ofReal)
  refine htri.trans ?_
  have hper : ∀ ν ∈ T.image (cubeIdx Z),
      ∫⁻ x : Space d, ENNReal.ofReal
          ‖maskedSum d χ a β (T.filter (fun P => cubeIdx Z P = ν)) x‖ ≤
        ENNReal.ofReal ((8 * L) ^ (d - 1)) *
          (∫⁻ z, ENNReal.ofReal ‖flatSum d χ a β (T.filter (fun P => cubeIdx Z P = ν)) z‖
            ∂((volume : Measure (Space d)).toSphere.prod volume)) +
        ENNReal.ofReal (C1 * A * (L ^ (d - 1) * ((T.filter (fun P => cubeIdx Z P = ν)).card : ℝ))) := by
    intro ν hν
    obtain ⟨Q, hQ, hQν⟩ := Finset.mem_image.mp hν
    refine hcube |Cb 0| (|Cb 1| * D) A H L _ a β Q.1 (abs_nonneg _)
      (mul_nonneg (abs_nonneg _) hD0) hA0 hH1 hHL
      (fun P hP => hrad P (Finset.mem_filter.mp hP).1)
      (fun P hP => ha P (Finset.mem_filter.mp hP).1) (fun P hP => ?_) hβc
      (fun P => (mask_bounds hD0 hβ P).1) (fun P => (mask_bounds hD0 hβ P).2) hsize
    rw [hH]
    exact cube_diam hd hZ0 ((Finset.mem_filter.mp hP).2.trans hQν.symm)
  refine (Finset.sum_le_sum hper).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hcard : (T.card : ℝ) = ∑ ν ∈ T.image (cubeIdx Z),
      ((T.filter (fun P => cubeIdx Z P = ν)).card : ℝ) := by
    exact_mod_cast Finset.card_eq_sum_card_image (cubeIdx Z) T
  have h2 : ∑ ν ∈ T.image (cubeIdx Z),
      ENNReal.ofReal (C1 * A * (L ^ (d - 1) * ((T.filter (fun P => cubeIdx Z P = ν)).card : ℝ))) =
      ENNReal.ofReal (C1 * A * (L ^ (d - 1) * (T.card : ℝ))) := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity), hcard, Finset.mul_sum,
      Finset.mul_sum]
  rw [h2]
  refine (add_le_add (mul_le_mul' le_rfl hflat) le_rfl).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  rw [mul_pow]
  ring

/-! ### Global `L^2` assembly (Proposition 4.3) -/

/-- Pointwise `L^2` comparison of the whole sum in polar coordinates around `y0`. -/
private lemma cube_pointwise_sq {d : ℕ} (hd : 4 ≤ d) (χ : ℝ → ℂ) {C b0 b1 H L : ℝ}
    (hC : 0 ≤ C) (hb0 : 0 ≤ b0) (hb1 : 0 ≤ b1) (hH : 1 ≤ H) (hHL : 16 * H ≤ L)
    (hφ1 : ∀ t : ℝ, (1 + |t|) ^ (d + 3) * ‖profile d χ t‖ ≤ C)
    (hφ2 : ∀ s t : ℝ, ‖profile d χ s - profile d χ t‖ * (1 + |t|) ^ 2 ≤
      C * |s - t| * (1 + |s - t|) ^ 2)
    (T : Finset (Param d)) (a : Param d → ℂ) (β : Param d → Space d → ℂ) (y0 : Space d)
    (hrad : ∀ P ∈ T, L ≤ P.2 ∧ P.2 < 2 * L) (ha : ∀ P ∈ T, ‖a P‖ ≤ 1)
    (hy : ∀ P ∈ T, ‖P.1 - y0‖ ≤ H) (hβ0 : ∀ P u, ‖β P u‖ ≤ b0)
    (hβ1 : ∀ P u v, ‖β P v - β P u‖ ≤ b1 * ‖v - u‖)
    (u : Metric.sphere (0 : Space d) 1) {ρ : ℝ} (hρ : 0 < ρ) :
    ρ ^ (d - 1) * ‖maskedSum d χ a β T (ρ • (u : Space d) + y0)‖ ^ 2 ≤
      2 * (8 * L) ^ (d - 1) * ‖flatSum d χ a β T (u, ρ + inner ℝ y0 (u : Space d))‖ ^ 2 +
        ∑ P ∈ T, (2 * (8 * L) ^ (d - 1) * (T.card : ℝ) *
            (32 * C * (b0 + b1) * H ^ 4 / L) ^ 2 *
            ((1 + |ρ - (P.2 + inner ℝ (P.1 - y0) (u : Space d))|) ^ 2)⁻¹ +
          (T.card : ℝ) * (b0 * C) * (b0 * C * 2 ^ (d + 3)) * ((1 + |ρ|) ^ 2)⁻¹) := by
  have hL : 0 < L := by linarith
  have hu : ‖(u : Space d)‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
  have hφ3 : ∀ t : ℝ, (1 + |t|) ^ 3 * ‖profile d χ t‖ ≤ C := fun t =>
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith [abs_nonneg t]) (by omega))
      (norm_nonneg _)).trans (hφ1 t)
  have hφ0 : ∀ t : ℝ, ‖profile d χ t‖ ≤ C := fun t => by
    have h1 : (1 : ℝ) ≤ (1 + |t|) ^ (d + 3) := one_le_pow₀ (by linarith [abs_nonneg t])
    have h2 := hφ1 t
    nlinarith [norm_nonneg (profile d χ t)]
  have hS : maskedSum d χ a β T (ρ • (u : Space d) + y0) =
      ∑ P ∈ T, a P * (β P (‖ρ • (u : Space d) - (P.1 - y0)‖⁻¹ •
          (ρ • (u : Space d) - (P.1 - y0))) *
        profile d χ (‖ρ • (u : Space d) - (P.1 - y0)‖ - P.2)) := by
    unfold maskedSum
    refine Finset.sum_congr rfl (fun P _ => ?_)
    have e : ρ • (u : Space d) + y0 - P.1 = ρ • (u : Space d) - (P.1 - y0) := by abel
    rw [e]
  have hF : flatSum d χ a β T (u, ρ + inner ℝ y0 (u : Space d)) =
      ∑ P ∈ T, a P * (β P (u : Space d) *
        profile d χ (ρ - P.2 - inner ℝ (P.1 - y0) (u : Space d))) := by
    unfold flatSum
    refine Finset.sum_congr rfl (fun P _ => ?_)
    have e : ρ + inner ℝ y0 (u : Space d) - piProj (u : Space d) P =
        ρ - P.2 - inner ℝ (P.1 - y0) (u : Space d) := by
      unfold piProj
      rw [inner_sub_left]
      ring
    change a P * (β P (u : Space d) *
      profile d χ (ρ + inner ℝ y0 (u : Space d) - piProj (u : Space d) P)) = _
    rw [e]
  have hW0 : 0 ≤ 32 * C * (b0 + b1) * H ^ 4 / L := by positivity
  have h8 : 0 ≤ (8 * L) ^ (d - 1) := by positivity
  rw [hS, hF]
  by_cases hc : ρ ≤ 8 * L
  · have hw : ρ ^ (d - 1) ≤ (8 * L) ^ (d - 1) := pow_le_pow_left₀ hρ.le hc _
    have hterm : ∀ P ∈ T,
        ‖a P * (β P (‖ρ • (u : Space d) - (P.1 - y0)‖⁻¹ •
              (ρ • (u : Space d) - (P.1 - y0))) *
            profile d χ (‖ρ • (u : Space d) - (P.1 - y0)‖ - P.2)) -
          a P * (β P (u : Space d) *
            profile d χ (ρ - P.2 - inner ℝ (P.1 - y0) (u : Space d)))‖ ≤
        32 * C * (b0 + b1) * H ^ 4 / L *
          ((1 + |ρ - (P.2 + inner ℝ (P.1 - y0) (u : Space d))|) ^ 2)⁻¹ := by
      intro P hP
      rw [← mul_sub, norm_mul]
      refine (mul_le_of_le_one_left (norm_nonneg _) (ha P hP)).trans ?_
      rw [← sub_sub ρ P.2]
      exact wave_diff (g := β P) (φ := profile d χ) hC hb0 hb1 hH hHL hφ3 hφ2 (hβ0 P) (hβ1 P)
        (u : Space d) (P.1 - y0) hu (hy P hP) hρ (hrad P hP).1
    have hsum := (norm_sum_le T _).trans (Finset.sum_le_sum hterm)
    rw [Finset.sum_sub_distrib] at hsum
    obtain ⟨M, hM⟩ : ∃ M : ℂ, M = ∑ P ∈ T, a P * (β P (‖ρ • (u : Space d) - (P.1 - y0)‖⁻¹ •
          (ρ • (u : Space d) - (P.1 - y0))) *
        profile d χ (‖ρ • (u : Space d) - (P.1 - y0)‖ - P.2)) := ⟨_, rfl⟩
    obtain ⟨G, hG⟩ : ∃ G : ℂ, G = ∑ P ∈ T, a P * (β P (u : Space d) *
        profile d χ (ρ - P.2 - inner ℝ (P.1 - y0) (u : Space d))) := ⟨_, rfl⟩
    rw [← hM, ← hG] at hsum ⊢
    have hMle : ‖M‖ ≤ ‖G‖ + ‖M - G‖ := by
      calc ‖M‖ = ‖G + (M - G)‖ := by congr 1; ring
        _ ≤ _ := norm_add_le _ _
    have hsq : ‖M‖ ^ 2 ≤ 2 * ‖G‖ ^ 2 + 2 * ‖M - G‖ ^ 2 := by
      nlinarith [sq_nonneg (‖G‖ - ‖M - G‖), norm_nonneg M, norm_nonneg G, norm_nonneg (M - G)]
    have hcs : (∑ P ∈ T, 32 * C * (b0 + b1) * H ^ 4 / L *
          ((1 + |ρ - (P.2 + inner ℝ (P.1 - y0) (u : Space d))|) ^ 2)⁻¹) ^ 2 ≤
        (T.card : ℝ) * ∑ P ∈ T, (32 * C * (b0 + b1) * H ^ 4 / L) ^ 2 *
          ((1 + |ρ - (P.2 + inner ℝ (P.1 - y0) (u : Space d))|) ^ 2)⁻¹ := by
      refine (sq_sum_le_card_mul_sum_sq).trans ?_
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun P _ => ?_)) (Nat.cast_nonneg _)
      rw [mul_pow]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      have h1 : ((1 + |ρ - (P.2 + inner ℝ (P.1 - y0) (u : Space d))|) ^ 2)⁻¹ ≤ 1 := by
        refine inv_le_one_of_one_le₀ (one_le_pow₀ ?_)
        linarith [abs_nonneg (ρ - (P.2 + inner ℝ (P.1 - y0) (u : Space d)))]
      have h0 : 0 ≤ ((1 + |ρ - (P.2 + inner ℝ (P.1 - y0) (u : Space d))|) ^ 2)⁻¹ := by positivity
      nlinarith
    have hMG2 : ‖M - G‖ ^ 2 ≤ (T.card : ℝ) * ∑ P ∈ T, (32 * C * (b0 + b1) * H ^ 4 / L) ^ 2 *
        ((1 + |ρ - (P.2 + inner ℝ (P.1 - y0) (u : Space d))|) ^ 2)⁻¹ :=
      (pow_le_pow_left₀ (norm_nonneg _) hsum 2).trans hcs
    calc ρ ^ (d - 1) * ‖M‖ ^ 2 ≤ (8 * L) ^ (d - 1) * ‖M‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hw (sq_nonneg _)
      _ ≤ (8 * L) ^ (d - 1) * (2 * ‖G‖ ^ 2 + 2 * ((T.card : ℝ) * ∑ P ∈ T,
            (32 * C * (b0 + b1) * H ^ 4 / L) ^ 2 *
              ((1 + |ρ - (P.2 + inner ℝ (P.1 - y0) (u : Space d))|) ^ 2)⁻¹)) :=
          mul_le_mul_of_nonneg_left (by linarith) h8
      _ = 2 * (8 * L) ^ (d - 1) * ‖G‖ ^ 2 + ∑ P ∈ T,
            2 * (8 * L) ^ (d - 1) * (T.card : ℝ) * (32 * C * (b0 + b1) * H ^ 4 / L) ^ 2 *
              ((1 + |ρ - (P.2 + inner ℝ (P.1 - y0) (u : Space d))|) ^ 2)⁻¹ := by
          rw [mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          congr 1
          · ring
          · exact Finset.sum_congr rfl (fun P _ => by ring)
      _ ≤ _ := by
          refine add_le_add le_rfl (Finset.sum_le_sum (fun P _ => ?_))
          exact le_add_of_nonneg_right (by positivity)
  · have hc' := not_le.mp hc
    have hMbound : ‖∑ P ∈ T, a P * (β P (‖ρ • (u : Space d) - (P.1 - y0)‖⁻¹ •
          (ρ • (u : Space d) - (P.1 - y0))) *
        profile d χ (‖ρ • (u : Space d) - (P.1 - y0)‖ - P.2))‖ ≤ (T.card : ℝ) * (b0 * C) := by
      refine (norm_sum_le T _).trans ?_
      calc ∑ P ∈ T, ‖a P * (β P _ * profile d χ _)‖
          ≤ ∑ _P ∈ T, (b0 * C) := by
            refine Finset.sum_le_sum (fun P hP => ?_)
            rw [norm_mul, norm_mul]
            refine (mul_le_of_le_one_left (by positivity) (ha P hP)).trans ?_
            exact mul_le_mul (hβ0 P _) (hφ0 _) (norm_nonneg _) hb0
        _ = (T.card : ℝ) * (b0 * C) := by rw [Finset.sum_const, nsmul_eq_mul]
    have hterm : ∀ P ∈ T,
        ρ ^ (d - 1) * ‖a P * (β P (‖ρ • (u : Space d) - (P.1 - y0)‖⁻¹ •
              (ρ • (u : Space d) - (P.1 - y0))) *
            profile d χ (‖ρ • (u : Space d) - (P.1 - y0)‖ - P.2))‖ ≤
        b0 * C * 2 ^ (d + 3) * ((1 + |ρ|) ^ 2)⁻¹ := by
      intro P hP
      have hN := (geo_vec (u : Space d) (P.1 - y0) hu hρ (hy P hP) hH hHL).2.1
      have hr := (hrad P hP).2
      have hs : ρ / 2 ≤ |‖ρ • (u : Space d) - (P.1 - y0)‖ - P.2| :=
        le_trans (by linarith) (le_abs_self _)
      refine le_trans ?_ (tail_alg hd hρ hb0 hs
        (hβ0 P (‖ρ • (u : Space d) - (P.1 - y0)‖⁻¹ • (ρ • (u : Space d) - (P.1 - y0)))) (hφ1 _))
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [norm_mul (a P)]
      exact mul_le_of_le_one_left (norm_nonneg _) (ha P hP)
    have hM1 : ρ ^ (d - 1) * ‖∑ P ∈ T, a P * (β P (‖ρ • (u : Space d) - (P.1 - y0)‖⁻¹ •
          (ρ • (u : Space d) - (P.1 - y0))) *
        profile d χ (‖ρ • (u : Space d) - (P.1 - y0)‖ - P.2))‖ ≤
        ∑ P ∈ T, b0 * C * 2 ^ (d + 3) * ((1 + |ρ|) ^ 2)⁻¹ := by
      refine (mul_le_mul_of_nonneg_left (norm_sum_le T _) (by positivity)).trans ?_
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum hterm
    refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
    calc ρ ^ (d - 1) * ‖_‖ ^ 2
        = (ρ ^ (d - 1) * ‖_‖) * ‖_‖ := by ring
      _ ≤ (∑ P ∈ T, b0 * C * 2 ^ (d + 3) * ((1 + |ρ|) ^ 2)⁻¹) * ((T.card : ℝ) * (b0 * C)) :=
          mul_le_mul hM1 hMbound (norm_nonneg _) (Finset.sum_nonneg (fun _ _ => by positivity))
      _ = ∑ P ∈ T, (T.card : ℝ) * (b0 * C) * (b0 * C * 2 ^ (d + 3)) * ((1 + |ρ|) ^ 2)⁻¹ := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl (fun P _ => by ring)
      _ ≤ _ := Finset.sum_le_sum (fun P _ => le_add_of_nonneg_left (by positivity))

/-- `L^2` sphere-to-local transfer for one cube of parameters with spatial centre `y0`. -/
private lemma cube_l2 {d : ℕ} (hd : 4 ≤ d) {χ : ℝ → ℂ}
    (hχ1 : ContDiff ℝ (∞ : WithTop ℕ∞) χ) (hχ2 : HasCompactSupport χ)
    (hχ3 : tsupport χ ⊆ Set.Ioi (0 : ℝ)) :
    ∃ C2 : ℝ, 1 ≤ C2 ∧ ∀ (b0 b1 H L : ℝ) (T : Finset (Param d)) (a : Param d → ℂ)
      (β : Param d → Space d → ℂ) (y0 : Space d),
      0 ≤ b0 → 0 ≤ b1 → 1 ≤ H → 16 * H ≤ L →
      (∀ P ∈ T, L ≤ P.2 ∧ P.2 < 2 * L) → (∀ P ∈ T, ‖a P‖ ≤ 1) →
      (∀ P ∈ T, ‖P.1 - y0‖ ≤ H) → (∀ P, Continuous (β P)) → (∀ P u, ‖β P u‖ ≤ b0) →
      (∀ P u v, ‖β P v - β P u‖ ≤ b1 * ‖v - u‖) →
      (∫⁻ x, ENNReal.ofReal (‖maskedSum d χ a β T x‖ ^ 2)) ≤
        ENNReal.ofReal (2 * (8 * L) ^ (d - 1)) *
          (∫⁻ z, ENNReal.ofReal (‖flatSum d χ a β T z‖ ^ 2)
            ∂((volume : Measure (Space d)).toSphere.prod volume)) +
        ENNReal.ofReal (C2 * ((b0 + b1) ^ 2 * H ^ 8 / L ^ 2 * L ^ (d - 1) + b0 ^ 2) *
          (T.card : ℝ) ^ 2) := by
  obtain ⟨C, hC1, hφ1, hφ2⟩ := profile_bounds d hχ1 hχ2 hχ3 (d + 3) (by omega)
  have hC : 0 ≤ C := by linarith
  obtain ⟨σ, hσ⟩ : ∃ σ : Measure (Metric.sphere (0 : Space d) 1),
      σ = (volume : Measure (Space d)).toSphere := ⟨_, rfl⟩
  have : IsFiniteMeasure σ := by rw [hσ]; infer_instance
  obtain ⟨J, hJ⟩ : ∃ J : ℝ≥0∞, J = ∫⁻ t : ℝ, jbr t := ⟨_, rfl⟩
  have hJtop : J * σ Set.univ ≠ ⊤ :=
    ENNReal.mul_ne_top (by rw [hJ]; exact jbr_lt_top.ne) (measure_ne_top σ _)
  obtain ⟨J1, hJ1⟩ : ∃ J1 : ℝ, J1 = (J * σ Set.univ).toReal := ⟨_, rfl⟩
  have hJ10 : 0 ≤ J1 := by rw [hJ1]; exact ENNReal.toReal_nonneg
  have hJ2 : J * σ Set.univ = ENNReal.ofReal J1 := by rw [hJ1, ENNReal.ofReal_toReal hJtop]
  refine ⟨1 + J1 * (2 * 8 ^ (d - 1) * (32 * C) ^ 2 + C ^ 2 * 2 ^ (d + 3)), ?_, ?_⟩
  · have : 0 ≤ J1 * (2 * 8 ^ (d - 1) * (32 * C) ^ 2 + C ^ 2 * 2 ^ (d + 3)) := by positivity
    linarith
  intro b0 b1 H L T a β y0 hb0 hb1 hH hHL hrad ha hy hβc hβ0 hβ1
  have hL : 0 < L := by linarith
  obtain ⟨W, hW⟩ : ∃ W : ℝ, W = 2 * (8 * L) ^ (d - 1) := ⟨_, rfl⟩
  have hW0 : 0 ≤ W := by rw [hW]; positivity
  obtain ⟨B1, hB1⟩ : ∃ B1 : ℝ, B1 =
      W * (T.card : ℝ) * (32 * C * (b0 + b1) * H ^ 4 / L) ^ 2 := ⟨_, rfl⟩
  have hB10 : 0 ≤ B1 := by rw [hB1]; positivity
  obtain ⟨B2, hB2⟩ : ∃ B2 : ℝ, B2 =
      (T.card : ℝ) * (b0 * C) * (b0 * C * 2 ^ (d + 3)) := ⟨_, rfl⟩
  have hB20 : 0 ≤ B2 := by rw [hB2]; positivity
  have hMm : Measurable (fun x : Space d => ENNReal.ofReal (‖maskedSum d χ a β T (x + y0)‖ ^ 2)) :=
    ((((maskedSum_measurable d hχ1.continuous a hβc T).comp
      (measurable_id.add_const y0)).norm).pow_const 2).ennreal_ofReal
  have hFm : Measurable (fun z : Metric.sphere (0 : Space d) 1 × ℝ =>
      ENNReal.ofReal (‖flatSum d χ a β T z‖ ^ 2)) :=
    (((flatSum_measurable d hχ1.continuous a hβc T).norm).pow_const 2).ennreal_ofReal
  have s1 : (∫⁻ x : Space d, ENNReal.ofReal (‖maskedSum d χ a β T x‖ ^ 2)) =
      ∫⁻ u : Metric.sphere (0 : Space d) 1, (∫⁻ ρ in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (ρ ^ (d - 1)) *
          ENNReal.ofReal (‖maskedSum d χ a β T (ρ • (u : Space d) + y0)‖ ^ 2)) ∂σ := by
    refine Eq.trans (lintegral_add_right_eq_self (μ := (volume : Measure (Space d)))
      (fun x => ENNReal.ofReal (‖maskedSum d χ a β T x‖ ^ 2)) y0).symm ?_
    rw [hσ]
    exact polar_lintegral hd hMm
  have s2 : ∀ u : Metric.sphere (0 : Space d) 1, (∫⁻ ρ in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (ρ ^ (d - 1)) *
          ENNReal.ofReal (‖maskedSum d χ a β T (ρ • (u : Space d) + y0)‖ ^ 2)) ≤
      ENNReal.ofReal W * (∫⁻ t : ℝ, ENNReal.ofReal (‖flatSum d χ a β T (u, t)‖ ^ 2)) +
        (T.card : ℝ≥0∞) * (ENNReal.ofReal B1 * J + ENNReal.ofReal B2 * J) := by
    intro u
    have p1 : ∀ ρ ∈ Set.Ioi (0 : ℝ), ENNReal.ofReal (ρ ^ (d - 1)) *
          ENNReal.ofReal (‖maskedSum d χ a β T (ρ • (u : Space d) + y0)‖ ^ 2) ≤
        ENNReal.ofReal W *
            ENNReal.ofReal (‖flatSum d χ a β T (u, ρ + inner ℝ y0 (u : Space d))‖ ^ 2) +
          ∑ P ∈ T, (ENNReal.ofReal B1 *
              jbr (ρ - (P.2 + inner ℝ (P.1 - y0) (u : Space d))) +
            ENNReal.ofReal B2 * jbr ρ) := by
      intro ρ hρ
      have hρ0 : 0 < ρ := hρ
      have q1 := cube_pointwise_sq hd χ hC hb0 hb1 hH hHL hφ1 hφ2 T a β y0 hrad ha hy hβ0 hβ1 u hρ0
      rw [← hW, ← hB1, ← hB2] at q1
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine (ENNReal.ofReal_le_ofReal q1).trans (le_of_eq ?_)
      have q2 : ∀ P ∈ T, 0 ≤ B1 *
            ((1 + |ρ - (P.2 + inner ℝ (P.1 - y0) (u : Space d))|) ^ 2)⁻¹ +
          B2 * ((1 + |ρ|) ^ 2)⁻¹ := fun P _ =>
        add_nonneg (mul_nonneg hB10 (by positivity)) (mul_nonneg hB20 (by positivity))
      rw [ENNReal.ofReal_add (mul_nonneg hW0 (sq_nonneg _)) (Finset.sum_nonneg q2),
        ENNReal.ofReal_mul hW0, ENNReal.ofReal_sum_of_nonneg q2]
      congr 1
      refine Finset.sum_congr rfl (fun P _ => ?_)
      rw [ENNReal.ofReal_add (mul_nonneg hB10 (by positivity))
        (mul_nonneg hB20 (by positivity)), ENNReal.ofReal_mul hB10, ENNReal.ofReal_mul hB20]
      rfl
    have mj : ∀ P : Param d, Measurable (fun ρ : ℝ => ENNReal.ofReal B1 *
          jbr (ρ - (P.2 + inner ℝ (P.1 - y0) (u : Space d))) + ENNReal.ofReal B2 * jbr ρ) :=
      fun P => ((jbr_measurable.comp (measurable_id.sub_const _)).const_mul _).add
        (jbr_measurable.const_mul _)
    have p2 : ∀ P ∈ T, (∫⁻ ρ : ℝ, (ENNReal.ofReal B1 *
          jbr (ρ - (P.2 + inner ℝ (P.1 - y0) (u : Space d))) + ENNReal.ofReal B2 * jbr ρ)) =
        ENNReal.ofReal B1 * J + ENNReal.ofReal B2 * J := by
      intro P _
      rw [lintegral_add_right _ (jbr_measurable.const_mul _),
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, jbr_shift, ← hJ]
    refine (setLIntegral_mono' measurableSet_Ioi p1).trans
      ((setLIntegral_le_lintegral _ _).trans (le_of_eq ?_))
    rw [lintegral_add_right _ (Finset.measurable_fun_sum T (fun P _ => mj P)),
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_finsetSum T (fun P _ => mj P), Finset.sum_congr rfl p2, Finset.sum_const,
      nsmul_eq_mul]
    congr 2
    exact lintegral_add_right_eq_self (μ := (volume : Measure ℝ))
      (fun t : ℝ => ENNReal.ofReal (‖flatSum d χ a β T (u, t)‖ ^ 2)) (inner ℝ y0 (u : Space d))
  have s3 : (∫⁻ x : Space d, ENNReal.ofReal (‖maskedSum d χ a β T x‖ ^ 2)) ≤
      ENNReal.ofReal W * (∫⁻ z, ENNReal.ofReal (‖flatSum d χ a β T z‖ ^ 2) ∂(σ.prod volume)) +
        (T.card : ℝ≥0∞) * (ENNReal.ofReal B1 * J + ENNReal.ofReal B2 * J) * σ Set.univ := by
    rw [s1]
    refine (lintegral_mono s2).trans ?_
    rw [lintegral_add_right _ measurable_const, lintegral_const,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine add_le_add (mul_le_mul' le_rfl (le_of_eq ?_)) le_rfl
    exact (lintegral_prod (fun z : Metric.sphere (0 : Space d) 1 × ℝ =>
      ENNReal.ofReal (‖flatSum d χ a β T z‖ ^ 2)) hFm.aemeasurable).symm
  have hn0 : (0 : ℝ) ≤ (T.card : ℝ) := Nat.cast_nonneg _
  have s4 : (T.card : ℝ≥0∞) * (ENNReal.ofReal B1 * J + ENNReal.ofReal B2 * J) * σ Set.univ =
      ENNReal.ofReal ((T.card : ℝ) * (B1 + B2) * J1) := by
    have r1 : (T.card : ℝ≥0∞) * (ENNReal.ofReal B1 * J + ENNReal.ofReal B2 * J) * σ Set.univ =
        (T.card : ℝ≥0∞) * (ENNReal.ofReal B1 + ENNReal.ofReal B2) * (J * σ Set.univ) := by ring
    rw [r1, hJ2, ← ENNReal.ofReal_add hB10 hB20, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul hn0, ← ENNReal.ofReal_mul (mul_nonneg hn0 (add_nonneg hB10 hB20))]
  rw [s4, hW, hσ] at s3
  refine s3.trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal ?_))
  rw [hB1, hB2, hW, mul_pow (8 : ℝ) L]
  have e1 : (T.card : ℝ) * (2 * (8 ^ (d - 1) * L ^ (d - 1)) * (T.card : ℝ) *
      (32 * C * (b0 + b1) * H ^ 4 / L) ^ 2 +
      (T.card : ℝ) * (b0 * C) * (b0 * C * 2 ^ (d + 3))) * J1 =
      (J1 * (2 * 8 ^ (d - 1) * (32 * C) ^ 2) * ((b0 + b1) ^ 2 * H ^ 8 / L ^ 2 * L ^ (d - 1)) +
       J1 * (C ^ 2 * 2 ^ (d + 3)) * b0 ^ 2) * (T.card : ℝ) ^ 2 := by ring
  rw [e1]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  have ha1 : 0 ≤ (b0 + b1) ^ 2 * H ^ 8 / L ^ 2 * L ^ (d - 1) := by positivity
  have ha2 : 0 ≤ b0 ^ 2 := sq_nonneg b0
  have hb1' : J1 * (2 * 8 ^ (d - 1) * (32 * C) ^ 2) ≤
      1 + J1 * (2 * 8 ^ (d - 1) * (32 * C) ^ 2 + C ^ 2 * 2 ^ (d + 3)) := by
    have : 0 ≤ J1 * (C ^ 2 * 2 ^ (d + 3)) := by positivity
    linarith
  have hb2' : J1 * (C ^ 2 * 2 ^ (d + 3)) ≤
      1 + J1 * (2 * 8 ^ (d - 1) * (32 * C) ^ 2 + C ^ 2 * 2 ^ (d + 3)) := by
    have : 0 ≤ J1 * (2 * 8 ^ (d - 1) * (32 * C) ^ 2) := by positivity
    linarith
  nlinarith

/-- Each single masked wave is square-integrable on `ℝ^d`. -/
private lemma single_wave_memLp_two {d : ℕ} (hd : 4 ≤ d) {χ : ℝ → ℂ}
    (hχ1 : ContDiff ℝ (∞ : WithTop ℕ∞) χ) (hχ2 : HasCompactSupport χ)
    (hχ3 : tsupport χ ⊆ Set.Ioi (0 : ℝ))
    (P : Param d) (g : Space d → ℂ) (hg : Continuous g) {b0 : ℝ} (hb0 : ∀ u, ‖g u‖ ≤ b0) :
    MemLp (fun x : Space d => g (‖x - P.1‖⁻¹ • (x - P.1)) * profile d χ (‖x - P.1‖ - P.2))
      2 (volume : Measure (Space d)) := by
  obtain ⟨C, hC1, hφ1, _⟩ := profile_bounds d hχ1 hχ2 hχ3 (d + 3) (by omega)
  have hmeas : Measurable (fun x : Space d =>
      g (‖x - P.1‖⁻¹ • (x - P.1)) * profile d χ (‖x - P.1‖ - P.2)) := by
    have h0 : Measurable (fun x : Space d => x - P.1) := measurable_id.sub_const P.1
    exact (hg.measurable.comp (h0.norm.inv.smul h0)).mul (radial_measurable d hχ1.continuous P)
  rw [memLp_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num) hmeas.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat]
  have hb0' : 0 ≤ b0 := le_trans (norm_nonneg _) (hb0 0)
  have hbd : ∀ x : Space d,
      ‖g (‖x - P.1‖⁻¹ • (x - P.1)) * profile d χ (‖x - P.1‖ - P.2)‖ₑ ^ (2 : ℝ) ≤
      ENNReal.ofReal (b0 ^ 2 * C ^ 2 * ((1 + |‖x - P.1‖ - P.2|) ^ (2 * (d + 3)))⁻¹) := by
    intro x
    rw [← ofReal_norm, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast,
      ← ENNReal.ofReal_pow (norm_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [norm_mul, mul_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    have h1 := hφ1 (‖x - P.1‖ - P.2)
    have h2 : ((1 + |‖x - P.1‖ - P.2|) ^ (d + 3) * ‖profile d χ (‖x - P.1‖ - P.2)‖) ^ 2 ≤ C ^ 2 :=
      pow_le_pow_left₀ (by positivity) h1 2
    have h3 : (‖profile d χ (‖x - P.1‖ - P.2)‖ ^ 2) *
        (1 + |‖x - P.1‖ - P.2|) ^ (2 * (d + 3)) ≤ C ^ 2 := by
      have : (‖profile d χ (‖x - P.1‖ - P.2)‖ ^ 2) * (1 + |‖x - P.1‖ - P.2|) ^ (2 * (d + 3)) =
          ((1 + |‖x - P.1‖ - P.2|) ^ (d + 3) * ‖profile d χ (‖x - P.1‖ - P.2)‖) ^ 2 := by
        rw [mul_pow, ← pow_mul, mul_comm (d + 3) 2]; ring
      linarith
    have h4 : ‖g (‖x - P.1‖⁻¹ • (x - P.1))‖ ^ 2 ≤ b0 ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hb0 _) 2
    calc ‖g _‖ ^ 2 * ‖profile d χ _‖ ^ 2 * (1 + |‖x - P.1‖ - P.2|) ^ (2 * (d + 3))
        = ‖g _‖ ^ 2 * (‖profile d χ _‖ ^ 2 * (1 + |‖x - P.1‖ - P.2|) ^ (2 * (d + 3))) := by ring
      _ ≤ b0 ^ 2 * C ^ 2 := mul_le_mul h4 h3 (by positivity) (sq_nonneg _)
  refine lt_of_le_of_lt (lintegral_mono hbd) ?_
  have hshift : ∫⁻ x : Space d,
      ENNReal.ofReal (b0 ^ 2 * C ^ 2 * ((1 + |‖x - P.1‖ - P.2|) ^ (2 * (d + 3)))⁻¹) =
      ∫⁻ x : Space d,
        ENNReal.ofReal (b0 ^ 2 * C ^ 2 * ((1 + |‖x‖ - P.2|) ^ (2 * (d + 3)))⁻¹) := by
    have h := lintegral_add_right_eq_self (μ := (volume : Measure (Space d)))
      (fun x => ENNReal.ofReal (b0 ^ 2 * C ^ 2 * ((1 + |‖x - P.1‖ - P.2|) ^ (2 * (d + 3)))⁻¹)) P.1
    rw [← h]
    refine lintegral_congr (fun x => ?_)
    simp only [add_sub_cancel_right]
  rw [hshift]
  have hm : Measurable (fun x : Space d =>
      ENNReal.ofReal (b0 ^ 2 * C ^ 2 * ((1 + |‖x‖ - P.2|) ^ (2 * (d + 3)))⁻¹)) := by
    fun_prop
  rw [polar_lintegral hd hm]
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = b0 ^ 2 * C ^ 2 * (1 + |P.2|) ^ (d - 1) := ⟨_, rfl⟩
  have hinner : ∀ u : Metric.sphere (0 : Space d) 1,
      (∫⁻ ρ in Set.Ioi (0 : ℝ), ENNReal.ofReal (ρ ^ (d - 1)) *
        ENNReal.ofReal (b0 ^ 2 * C ^ 2 *
          ((1 + |‖ρ • (u : Space d)‖ - P.2|) ^ (2 * (d + 3)))⁻¹)) ≤
      ENNReal.ofReal K * ∫⁻ t : ℝ, jbr t := by
    intro u
    have hu : ‖(u : Space d)‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
    have hp : ∀ ρ ∈ Set.Ioi (0 : ℝ),
        ENNReal.ofReal (ρ ^ (d - 1)) *
          ENNReal.ofReal (b0 ^ 2 * C ^ 2 *
            ((1 + |‖ρ • (u : Space d)‖ - P.2|) ^ (2 * (d + 3)))⁻¹) ≤
        ENNReal.ofReal K * jbr (ρ - P.2) := by
      intro ρ hρ
      have hρ0 : 0 < ρ := hρ
      rw [norm_smul, hu, mul_one, Real.norm_of_nonneg hρ0.le,
        ← ENNReal.ofReal_mul (by positivity), jbr, ← ENNReal.ofReal_mul (by rw [hK]; positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [← div_eq_mul_inv, ← div_eq_mul_inv, ← mul_div_assoc,
        div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 : ρ ≤ (1 + |P.2|) * (1 + |ρ - P.2|) := by
        have : ρ ≤ |P.2| + |ρ - P.2| := by linarith [le_abs_self P.2, le_abs_self (ρ - P.2)]
        nlinarith [abs_nonneg P.2, abs_nonneg (ρ - P.2)]
      have h2 : ρ ^ (d - 1) ≤ (1 + |P.2|) ^ (d - 1) * (1 + |ρ - P.2|) ^ (d - 1) := by
        rw [← mul_pow]; exact pow_le_pow_left₀ hρ0.le h1 _
      have h3 : (1 + |ρ - P.2|) ^ (d - 1) * (1 + |ρ - P.2|) ^ 2 ≤
          (1 + |ρ - P.2|) ^ (2 * (d + 3)) := by
        rw [← pow_add]; exact pow_le_pow_right₀ (by linarith [abs_nonneg (ρ - P.2)]) (by omega)
      rw [hK]
      calc ρ ^ (d - 1) * (b0 ^ 2 * C ^ 2) * (1 + |ρ - P.2|) ^ 2
          = (b0 ^ 2 * C ^ 2) * (ρ ^ (d - 1) * (1 + |ρ - P.2|) ^ 2) := by ring
        _ ≤ (b0 ^ 2 * C ^ 2) * ((1 + |P.2|) ^ (d - 1) * (1 + |ρ - P.2|) ^ (2 * (d + 3))) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            calc ρ ^ (d - 1) * (1 + |ρ - P.2|) ^ 2
                ≤ ((1 + |P.2|) ^ (d - 1) * (1 + |ρ - P.2|) ^ (d - 1)) * (1 + |ρ - P.2|) ^ 2 :=
                  mul_le_mul_of_nonneg_right h2 (by positivity)
              _ = (1 + |P.2|) ^ (d - 1) * ((1 + |ρ - P.2|) ^ (d - 1) * (1 + |ρ - P.2|) ^ 2) := by
                  ring
              _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = b0 ^ 2 * C ^ 2 * (1 + |P.2|) ^ (d - 1) * (1 + |ρ - P.2|) ^ (2 * (d + 3)) := by ring
    refine (setLIntegral_mono' measurableSet_Ioi hp).trans ((setLIntegral_le_lintegral _ _).trans ?_)
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, jbr_shift]
  refine lt_of_le_of_lt (lintegral_mono hinner) ?_
  rw [lintegral_const]
  exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top jbr_lt_top)
    (measure_lt_top _ _)

private lemma memLp_finset_sum_aux {d : ℕ} {ι : Type*} (s : Finset ι) {f : ι → Space d → ℂ}
    (hf : ∀ i ∈ s, MemLp (f i) 2 (volume : Measure (Space d))) :
    MemLp (fun x => ∑ i ∈ s, f i x) 2 (volume : Measure (Space d)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (MemLp.zero : MemLp (fun _ : Space d => (0 : ℂ)) 2 volume)
  | insert i s hi ih =>
    have h1 : (fun x => ∑ j ∈ insert i s, f j x) = fun x => f i x + ∑ j ∈ s, f j x := by
      funext x; exact Finset.sum_insert hi
    rw [h1]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))

private lemma maskedSum_memLp_two {d : ℕ} (hd : 4 ≤ d) {χ : ℝ → ℂ}
    (hχ1 : ContDiff ℝ (∞ : WithTop ℕ∞) χ) (hχ2 : HasCompactSupport χ)
    (hχ3 : tsupport χ ⊆ Set.Ioi (0 : ℝ))
    (a : Param d → ℂ) {Cb : ℕ → ℝ} {D : ℝ} (hD : 0 ≤ D) {β : Param d → Space d → ℂ}
    (hβ : MaskReg Cb D β) (T : Finset (Param d)) :
    MemLp (maskedSum d χ a β T) 2 (volume : Measure (Space d)) := by
  exact memLp_finset_sum_aux T (fun P _ => by
    have h := (single_wave_memLp_two hd hχ1 hχ2 hχ3 P (β P) (hβ P).1.continuous
      (mask_bounds hD hβ P).1).const_smul (a P)
    have heq : (fun x : Space d => a P * (β P (‖x - P.1‖⁻¹ • (x - P.1)) * profile d χ (‖x - P.1‖ - P.2))) =
        a P • (fun x : Space d => β P (‖x - P.1‖⁻¹ • (x - P.1)) * profile d χ (‖x - P.1‖ - P.2)) := by
      funext x; simp [smul_eq_mul]
    rw [heq]; exact h)

/-- Volume of a spherical shell `{x : Space d | R₁ ≤ ‖x - y‖ ∧ ‖x - y‖ ≤ R₂}`. -/
private lemma shell_volume_le {d : ℕ} (hd : 4 ≤ d) (y : Space d) {R₁ R₂ : ℝ}
    (hR1 : 0 ≤ R₁) (hR12 : R₁ ≤ R₂) :
    (volume : Measure (Space d)) {x : Space d | R₁ ≤ ‖x - y‖ ∧ ‖x - y‖ ≤ R₂} ≤
      (volume : Measure (Space d)).toSphere Set.univ *
        ENNReal.ofReal (R₂ ^ (d - 1) * (R₂ - R₁)) := by
  have hmeas : MeasurableSet {x : Space d | R₁ ≤ ‖x‖ ∧ ‖x‖ ≤ R₂} :=
    (measurableSet_le measurable_const continuous_norm.measurable).inter
      (measurableSet_le continuous_norm.measurable measurable_const)
  have hmeas_y : MeasurableSet {x : Space d | R₁ ≤ ‖x - y‖ ∧ ‖x - y‖ ≤ R₂} :=
    (measurableSet_le measurable_const (continuous_norm.comp (continuous_id.sub continuous_const)).measurable).inter
      (measurableSet_le (continuous_norm.comp (continuous_id.sub continuous_const)).measurable measurable_const)
  have hshift : (volume : Measure (Space d)) {x : Space d | R₁ ≤ ‖x - y‖ ∧ ‖x - y‖ ≤ R₂} =
      (volume : Measure (Space d)) {x : Space d | R₁ ≤ ‖x‖ ∧ ‖x‖ ≤ R₂} := by
    have h1 := lintegral_add_right_eq_self (μ := (volume : Measure (Space d)))
      (Set.indicator {x : Space d | R₁ ≤ ‖x - y‖ ∧ ‖x - y‖ ≤ R₂} (fun _ => (1 : ℝ≥0∞))) y
    have h2 : (fun x : Space d =>
        Set.indicator {x : Space d | R₁ ≤ ‖x - y‖ ∧ ‖x - y‖ ≤ R₂} (fun _ => (1 : ℝ≥0∞)) (x + y)) =
        Set.indicator {x : Space d | R₁ ≤ ‖x‖ ∧ ‖x‖ ≤ R₂} (fun _ => (1 : ℝ≥0∞)) := by
      funext x; simp [Set.indicator]
    rw [h2, lintegral_indicator hmeas, lintegral_indicator hmeas_y] at h1
    simpa using h1.symm
  rw [hshift, ← lintegral_indicator_one hmeas]
  have hpol := polar_lintegral hd (F := Set.indicator {x : Space d | R₁ ≤ ‖x‖ ∧ ‖x‖ ≤ R₂} 1)
    (measurable_const.indicator hmeas)
  rw [hpol]
  have hinner : ∀ u : Metric.sphere (0 : Space d) 1,
      (∫⁻ ρ in Set.Ioi (0 : ℝ), ENNReal.ofReal (ρ ^ (d - 1)) *
        Set.indicator {x : Space d | R₁ ≤ ‖x‖ ∧ ‖x‖ ≤ R₂} 1 (ρ • (u : Space d))) ≤
      ENNReal.ofReal (R₂ ^ (d - 1) * (R₂ - R₁)) := by
    intro u
    have hu : ‖(u : Space d)‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
    have hp : ∀ ρ ∈ Set.Ioi (0 : ℝ),
        ENNReal.ofReal (ρ ^ (d - 1)) *
          Set.indicator {x : Space d | R₁ ≤ ‖x‖ ∧ ‖x‖ ≤ R₂} 1 (ρ • (u : Space d)) ≤
        Set.indicator (Set.Icc R₁ R₂) (fun _ => ENNReal.ofReal (R₂ ^ (d - 1))) ρ := by
      intro ρ hρ
      have hρ0 : 0 < ρ := hρ
      have hnorm : ‖ρ • (u : Space d)‖ = ρ := by
        rw [norm_smul, hu, mul_one, Real.norm_of_nonneg hρ0.le]
      by_cases hmem : R₁ ≤ ρ ∧ ρ ≤ R₂
      · simp only [Set.indicator, Set.mem_setOf_eq, hnorm, hmem, and_self, ↓reduceIte,
          Pi.one_apply, mul_one, Set.mem_Icc]
        exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hρ0.le hmem.2 _)
      · simp only [Set.indicator, Set.mem_setOf_eq, hnorm, hmem, ↓reduceIte, mul_zero, zero_le]
    refine (setLIntegral_mono' measurableSet_Ioi hp).trans ((setLIntegral_le_lintegral _ _).trans ?_)
    rw [lintegral_indicator measurableSet_Icc, setLIntegral_const, Real.volume_Icc,
      ← ENNReal.ofReal_mul (pow_nonneg (by linarith) _)]
  refine (lintegral_mono hinner).trans ?_
  rw [lintegral_const, mul_comm]

/-- Counting parameters in a spatial spherical shell using the 1D Frostman ball bound. -/
private lemma frostman_shell_count {d : ℕ} (hd : 4 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (U₀ h₀ : ℝ) (Y : Finset (Param d)) (y : Space d) (R₁ R₂ : ℝ),
      0 ≤ U₀ → 1 ≤ h₀ → 0 ≤ R₁ → R₁ ≤ R₂ →
      (∀ P ∈ Y, h₀ ≤ P.2 ∧ P.2 < 2 * h₀) →
      FrostmanBallBound U₀ h₀ Y →
      ((Y.filter (fun P => R₁ ≤ ‖P.1 - y‖ ∧ ‖P.1 - y‖ ≤ R₂)).card : ℝ) ≤
        C * U₀ * h₀ *
          ((R₂ + h₀) ^ (d - 1) * ((R₂ + h₀) - max 0 (R₁ - h₀)) / h₀ ^ d) := by
  obtain ⟨σ, hσ⟩ : ∃ σ : Measure (Metric.sphere (0 : Space d) 1),
      σ = (volume : Measure (Space d)).toSphere := ⟨_, rfl⟩
  have : IsFiniteMeasure σ := by rw [hσ]; infer_instance
  obtain ⟨ωd, hωd⟩ : ∃ ωd : ℝ, ωd = (σ Set.univ).toReal := ⟨_, rfl⟩
  have hωd0 : 0 ≤ ωd := by rw [hωd]; exact ENNReal.toReal_nonneg
  have hωdeq : σ Set.univ = ENNReal.ofReal ωd := by
    rw [hωd, ENNReal.ofReal_toReal (measure_ne_top σ _)]
  refine ⟨((d + 3 : ℕ) : ℝ) * (((d + 1 : ℕ) : ℝ) ^ d * (ωd + 1)), by positivity, ?_⟩
  intro U₀ h₀ Y y R₁ R₂ hU₀ hh₀ hR1 hR12 hrad hF
  have hh0pos : 0 < h₀ := by linarith
  have hd1pos : (0 : ℝ) < (d + 1 : ℕ) := by positivity
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = h₀ / ((d + 1 : ℕ) : ℝ) := ⟨_, rfl⟩
  have hspos : 0 < s := by rw [hs]; positivity
  set T := Y.filter (fun P => R₁ ≤ ‖P.1 - y‖ ∧ ‖P.1 - y‖ ≤ R₂)
  -- Each `(s)`-cube in `ℝ^{d+1}` lies in a parameter ball of radius `h₀`, hence has `≤ U₀ * h₀` points
  have hcell_card : ∀ ν ∈ T.image (cubeIdx s),
      ((T.filter (fun P => cubeIdx s P = ν)).card : ℝ) ≤ U₀ * h₀ := by
    intro ν hν
    obtain ⟨Q, _, hQν⟩ := Finset.mem_image.mp hν
    have hsub : T.filter (fun P => cubeIdx s P = ν) ⊆
        Y.filter (fun P => euclidParamNorm (P - Q) < h₀) := by
      intro P hP
      rw [Finset.mem_filter] at hP ⊢
      refine ⟨(Finset.mem_filter.mp hP.1).1, ?_⟩
      have heq : cubeIdx s P = cubeIdx s Q := hP.2.trans hQν.symm
      unfold euclidParamNorm
      rw [Real.sqrt_lt' hh0pos]
      have h1 : ∀ i : Fin d, ((P.1 - Q.1) i) ^ 2 < s ^ 2 := by
        intro i
        have h2 : ⌊P.1 i / s⌋ = ⌊Q.1 i / s⌋ := congrFun (congrArg Prod.fst heq) i
        have h3 := Int.abs_sub_lt_one_of_floor_eq_floor h2
        rw [← sub_div, abs_div, abs_of_pos hspos, div_lt_one hspos] at h3
        have h4 : (P.1 - Q.1) i = P.1 i - Q.1 i := by simp
        rw [h4, ← sq_abs]
        exact pow_lt_pow_left₀ h3 (abs_nonneg _) (by norm_num)
      have h2 : (P.2 - Q.2) ^ 2 < s ^ 2 := by
        have h3 := Int.abs_sub_lt_one_of_floor_eq_floor (congrArg Prod.snd heq)
        rw [← sub_div, abs_div, abs_of_pos hspos, div_lt_one hspos] at h3
        have he : (P.2 - Q.2) ^ 2 = |P.2 - Q.2| ^ 2 := (sq_abs _).symm
        rw [he]
        exact pow_lt_pow_left₀ h3 (abs_nonneg _) (by norm_num)
      have hsum : ‖P.1 - Q.1‖ ^ 2 ≤ (d : ℝ) * s ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq]
        calc ∑ i : Fin d, ((P.1 - Q.1) i) ^ 2
            ≤ ∑ _i : Fin d, s ^ 2 := Finset.sum_le_sum (fun i _ => (h1 i).le)
          _ = (d : ℝ) * s ^ 2 := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hsq : ((d + 1 : ℕ) : ℝ) * s ^ 2 ≤ (((d + 1 : ℕ) : ℝ) * s) ^ 2 := by
        rw [mul_pow]
        have hd1ge : (1 : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ d + 1)
        exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg s)
      have hds : ((d + 1 : ℕ) : ℝ) * s = h₀ := by rw [hs]; field_simp
      rw [hds] at hsq
      have hdist_eq : ((d + 1 : ℕ) : ℝ) * s ^ 2 = (d : ℝ) * s ^ 2 + s ^ 2 := by push_cast; ring
      rw [hdist_eq] at hsq
      have hPQ : ‖P.1 - Q.1‖ ^ 2 + (P.2 - Q.2) ^ 2 < h₀ ^ 2 := by linarith [hsum, h2, hsq]
      exact hPQ
    exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans (hF Q h₀ hh₀ le_rfl)
  -- Split `T.image (cubeIdx s)` into spatial cells × radial cells
  set Csp := T.image (fun P => (cubeIdx s P).1)
  set Crad := T.image (fun P => (cubeIdx s P).2)
  have himg_sub : T.image (cubeIdx s) ⊆ Csp ×ˢ Crad := by
    intro ν hν
    obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp hν
    exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hP, Finset.mem_image_of_mem _ hP⟩
  -- Radial cells: `P.2 ∈ [h₀, 2 h₀)`, so `⌊P.2 / s⌋ ∈ [d + 1, 2(d + 1)]`, at most `d + 3` values
  have hrad_card : Crad.card ≤ d + 3 := by
    have hsub : Crad ⊆ Finset.Icc ((d + 1 : ℤ)) (2 * (d + 1 : ℤ)) := by
      intro k hk
      obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp hk
      have hPr := hrad P (Finset.mem_filter.mp hP).1
      rw [Finset.mem_Icc]
      have h1 : P.2 / s = P.2 / h₀ * ((d + 1 : ℕ) : ℝ) := by rw [hs]; field_simp
      have hlo : ((d + 1 : ℤ) : ℝ) ≤ P.2 / s := by
        rw [h1]; push_cast
        have : 1 ≤ P.2 / h₀ := (one_le_div hh0pos).mpr hPr.1
        nlinarith
      have hhi : P.2 / s < (2 * (d + 1 : ℤ) : ℝ) := by
        rw [h1]; push_cast
        have : P.2 / h₀ < 2 := (div_lt_iff₀ hh0pos).mpr hPr.2
        nlinarith
      exact ⟨Int.le_floor.mpr hlo, (Int.floor_lt.mpr (by exact_mod_cast hhi)).le⟩
    refine (Finset.card_le_card hsub).trans ?_
    rw [Int.card_Icc]
    omega
  -- Spatial cells: disjoint cubes of volume `s ^ d` inside the thickened shell
  let spCell (c : Fin d → ℤ) : Set (Space d) :=
    {x : Space d | ∀ i : Fin d, (c i : ℝ) * s ≤ x i ∧ x i < ((c i : ℝ) + 1) * s}
  have hspCell_meas : ∀ c, MeasurableSet (spCell c) := by
    intro c
    have heq : spCell c = ⋂ i : Fin d, {x : Space d | (c i : ℝ) * s ≤ x i ∧ x i < ((c i : ℝ) + 1) * s} := by
      ext x; simp [spCell]
    rw [heq]
    refine MeasurableSet.iInter (fun i => ?_)
    have hci : Continuous (fun x : Space d => x i) := EuclideanSpace.proj i |>.continuous
    exact (measurableSet_le measurable_const hci.measurable).inter
      (measurableSet_lt hci.measurable measurable_const)
  have hspCell_disj : Set.PairwiseDisjoint (Csp : Set (Fin d → ℤ)) spCell := by
    intro c₁ _ c₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro x hx₁ hx₂
    apply hne
    funext i
    have h1 := hx₁ i
    have h2 := hx₂ i
    have hlt1 : (c₁ i : ℝ) < (c₂ i : ℝ) + 1 := by nlinarith
    have hlt2 : (c₂ i : ℝ) < (c₁ i : ℝ) + 1 := by nlinarith
    have hi1 : c₁ i < c₂ i + 1 := by exact_mod_cast hlt1
    have hi2 : c₂ i < c₁ i + 1 := by exact_mod_cast hlt2
    omega
  have hspCell_vol : ∀ c, (volume : Measure (Space d)) (spCell c) = ENNReal.ofReal (s ^ d) := by
    intro c
    let e := MeasurableEquiv.toLp 2 (Fin d → ℝ)
    have hmp : MeasurePreserving e (volume : Measure (Fin d → ℝ)) (volume : Measure (Space d)) :=
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).symm
    have hpre : e ⁻¹' (spCell c) = Set.univ.pi (fun i => Set.Ico ((c i : ℝ) * s) (((c i : ℝ) + 1) * s)) := by
      ext f
      simp [spCell, e, Set.mem_pi, Set.mem_Ico]
    rw [← hmp.measure_preimage (hspCell_meas c).nullMeasurableSet, hpre, MeasureTheory.volume_pi_pi]
    simp only [Real.volume_Ico]
    have hsub : ∀ i : Fin d, ((c i : ℝ) + 1) * s - (c i : ℝ) * s = s := fun i => by ring
    simp only [hsub, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ENNReal.ofReal_pow hspos.le]
  have hspCell_sub : (⋃ c ∈ Csp, spCell c) ⊆
      {x : Space d | max 0 (R₁ - h₀) ≤ ‖x - y‖ ∧ ‖x - y‖ ≤ R₂ + h₀} := by
    intro x hx
    simp only [Set.mem_iUnion] at hx
    rcases hx with ⟨c, hc, hxc⟩
    obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp hc
    have hPr := (Finset.mem_filter.mp hP).2
    have hdist : ‖x - P.1‖ ≤ h₀ := by
      have h1 : ∀ i : Fin d, ((x - P.1) i) ^ 2 ≤ s ^ 2 := by
        intro i
        have hi := hxc i
        have hp1 : ((⌊P.1 i / s⌋ : ℤ) : ℝ) * s ≤ P.1 i := by
          have := Int.floor_le (P.1 i / s)
          exact (le_div_iff₀ hspos).mp this
        have hp2 : P.1 i < (((⌊P.1 i / s⌋ : ℤ) : ℝ) + 1) * s := by
          have := Int.lt_floor_add_one (P.1 i / s)
          exact (div_lt_iff₀ hspos).mp this
        have hdiff : ((x - P.1) i) ^ 2 = |x i - P.1 i| ^ 2 := by simp [sq_abs]
        rw [hdiff]
        have hi1 : ((⌊P.1 i / s⌋ : ℤ) : ℝ) * s ≤ x i := hi.1
        have hi2 : x i < (((⌊P.1 i / s⌋ : ℤ) : ℝ) + 1) * s := hi.2
        have habs : |x i - P.1 i| < s := abs_lt.mpr ⟨by linarith, by linarith⟩
        exact pow_le_pow_left₀ (abs_nonneg _) habs.le 2
      have hsq : ‖x - P.1‖ ^ 2 ≤ h₀ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq]
        calc ∑ i : Fin d, ((x - P.1) i) ^ 2
            ≤ ∑ _i : Fin d, s ^ 2 := Finset.sum_le_sum (fun i _ => h1 i)
          _ = (d : ℝ) * s ^ 2 := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          _ ≤ (((d + 1 : ℕ) : ℝ) * s) ^ 2 := by
              rw [mul_pow]
              have hd1 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
              have : (d : ℝ) ≤ ((d + 1 : ℕ) : ℝ) ^ 2 := by
                push_cast; nlinarith
              nlinarith [sq_nonneg s]
          _ = h₀ ^ 2 := by rw [hs]; field_simp
      exact (sq_le_sq₀ (norm_nonneg _) hh0pos.le).mp hsq
    have htr1 : ‖P.1 - y‖ - ‖x - P.1‖ ≤ ‖x - y‖ := by
      have := norm_sub_le (x - y) (x - P.1)
      have e : (x - y) - (x - P.1) = P.1 - y := by abel
      rw [e] at this; linarith
    have htr2 : ‖x - y‖ ≤ ‖P.1 - y‖ + ‖x - P.1‖ := by
      have := norm_add_le (x - P.1) (P.1 - y)
      have e : (x - P.1) + (P.1 - y) = x - y := by abel
      rw [e] at this; linarith
    exact ⟨max_le (norm_nonneg _) (by linarith), by linarith⟩
  have hsp_vol_le : (Csp.card : ℝ≥0∞) * ENNReal.ofReal (s ^ d) ≤
      σ Set.univ * ENNReal.ofReal ((R₂ + h₀) ^ (d - 1) * ((R₂ + h₀) - max 0 (R₁ - h₀))) := by
    have h1 := measure_mono (μ := (volume : Measure (Space d))) hspCell_sub
    rw [measure_biUnion_finset hspCell_disj (fun c _ => hspCell_meas c)] at h1
    simp only [hspCell_vol, Finset.sum_const, nsmul_eq_mul] at h1
    rw [hσ]
    exact h1.trans (shell_volume_le hd y (le_max_left _ _) (max_le (by linarith) (by linarith)))
  have hsp_card : (Csp.card : ℝ) ≤
      ((d + 1 : ℕ) : ℝ) ^ d * (ωd + 1) *
        ((R₂ + h₀) ^ (d - 1) * ((R₂ + h₀) - max 0 (R₁ - h₀)) / h₀ ^ d) := by
    rw [hωdeq, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ← ENNReal.ofReal_mul hωd0] at hsp_vol_le
    have hr := (ENNReal.ofReal_le_ofReal_iff (by
      have hsub0 : 0 ≤ (R₂ + h₀) - max 0 (R₁ - h₀) := sub_nonneg.mpr (max_le (by linarith) (by linarith))
      exact mul_nonneg hωd0 (mul_nonneg (pow_nonneg (by linarith) _) hsub0))).mp hsp_vol_le
    have hsd : 0 < s ^ d := pow_pos hspos d
    have h1 : (Csp.card : ℝ) ≤ ωd * ((R₂ + h₀) ^ (d - 1) * ((R₂ + h₀) - max 0 (R₁ - h₀))) / s ^ d :=
      (le_div_iff₀ hsd).mpr hr
    refine h1.trans ?_
    rw [hs, div_pow]
    have h3 : 0 ≤ (R₂ + h₀) ^ (d - 1) * ((R₂ + h₀) - max 0 (R₁ - h₀)) / h₀ ^ d := by
      have hsub0 : 0 ≤ (R₂ + h₀) - max 0 (R₁ - h₀) := sub_nonneg.mpr (max_le (by linarith) (by linarith))
      exact div_nonneg (mul_nonneg (pow_nonneg (by linarith) _) hsub0) (pow_nonneg hh0pos.le _)
    have e : ωd * ((R₂ + h₀) ^ (d - 1) * ((R₂ + h₀) - max 0 (R₁ - h₀))) /
        (h₀ ^ d / ((d + 1 : ℕ) : ℝ) ^ d) =
        ((d + 1 : ℕ) : ℝ) ^ d * ωd *
          ((R₂ + h₀) ^ (d - 1) * ((R₂ + h₀) - max 0 (R₁ - h₀)) / h₀ ^ d) := by
      field_simp
    rw [e]
    nlinarith [pow_pos hd1pos d]
  -- Combine cell count with per-cell Frostman bound
  have hTcard : (T.card : ℝ) = ∑ ν ∈ T.image (cubeIdx s),
      ((T.filter (fun P => cubeIdx s P = ν)).card : ℝ) := by
    exact_mod_cast Finset.card_eq_sum_card_image (cubeIdx s) T
  calc (T.card : ℝ)
      ≤ ∑ _ν ∈ T.image (cubeIdx s), (U₀ * h₀) := by rw [hTcard]; exact Finset.sum_le_sum hcell_card
    _ = ((T.image (cubeIdx s)).card : ℝ) * (U₀ * h₀) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((Csp ×ˢ Crad).card : ℝ) * (U₀ * h₀) :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card himg_sub)) (by positivity)
    _ = (Csp.card : ℝ) * (Crad.card : ℝ) * (U₀ * h₀) := by
        rw [Finset.card_product, Nat.cast_mul]
    _ ≤ (((d + 1 : ℕ) : ℝ) ^ d * (ωd + 1) *
          ((R₂ + h₀) ^ (d - 1) * ((R₂ + h₀) - max 0 (R₁ - h₀)) / h₀ ^ d)) *
          ((d + 3 : ℕ) : ℝ) * (U₀ * h₀) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact mul_le_mul hsp_card (by exact_mod_cast hrad_card) (Nat.cast_nonneg _) (by
          have hsub0 : 0 ≤ (R₂ + h₀) - max 0 (R₁ - h₀) := sub_nonneg.mpr (max_le (by linarith) (by linarith))
          exact mul_nonneg (mul_nonneg (pow_nonneg hd1pos.le _) (by linarith))
            (div_nonneg (mul_nonneg (pow_nonneg (by linarith) _) hsub0) (pow_nonneg hh0pos.le _)))
    _ = _ := by ring

/-! ### Lemma 4.2 (angular-amplitude inner product bound) -/

/-- Smooth compactly supported `χ` with `tsupport χ ⊆ Ioi 0` vanishes on `(-∞, c₀]` for some `c₀ > 0`. -/
private lemma exists_pos_margin_of_tsupport_Ioi {χ : ℝ → ℂ} (hχ2 : HasCompactSupport χ)
    (hχ3 : tsupport χ ⊆ Set.Ioi (0 : ℝ)) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ ρ : ℝ, ρ ≤ c₀ → χ ρ = 0 := by
  by_cases hne : (tsupport χ).Nonempty
  · obtain ⟨m, hm_mem, hm_min⟩ := hχ2.exists_isMinOn hne continuousOn_id
    have hm0 : 0 < m := hχ3 hm_mem
    refine ⟨m / 2, by linarith, fun ρ hρ => ?_⟩
    by_contra hne0
    have h1 : m ≤ ρ := hm_min (subset_tsupport χ hne0)
    linarith
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    refine ⟨1, one_pos, fun ρ _ => ?_⟩
    by_contra hne0
    have := subset_tsupport χ hne0
    rw [hne] at this
    exact this

private lemma ofReal_norm_eq_eNorm_hd {E : Type*} [SeminormedAddCommGroup E] (x : E) :
    ENNReal.ofReal ‖x‖ = ‖x‖ₑ := by
  rw [ENNReal.ofReal_eq_coe_nnreal (norm_nonneg x)]
  rfl

private lemma contDiff_infty_iteratedDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : ContDiff ℝ (∞ : WithTop ℕ∞) f) (k : ℕ) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (iteratedDeriv k f) := by
  induction k with
  | zero => simpa only [iteratedDeriv_zero] using hf
  | succ n ih =>
    rw [iteratedDeriv_succ]
    exact contDiffOn_univ.mp (ih.contDiffOn.deriv_of_isOpen isOpen_univ (m := (∞ : WithTop ℕ∞)) (by simp))

/-- Explicit `J`-th Schwartz antiderivative of `profile d χ` and `J`-fold integration by parts. -/
private lemma profile_antideriv (d : ℕ) {χ : ℝ → ℂ}
    (hχ1 : ContDiff ℝ (∞ : WithTop ℕ∞) χ) (hχ2 : HasCompactSupport χ)
    (hχ3 : tsupport χ ⊆ Set.Ioi (0 : ℝ)) (J : ℕ) :
    ∃ (Φ : ℝ → ℂ) (C : ℝ), 0 < C ∧ ContDiff ℝ (∞ : WithTop ℕ∞) Φ ∧
      (∀ t : ℝ, (1 + |t|) ^ 2 * ‖Φ t‖ ≤ C) ∧
      ∀ (f : ℝ → ℂ), ContDiff ℝ (∞ : WithTop ℕ∞) f → HasCompactSupport f → ∀ r : ℝ,
        ∫ v : ℝ, f v * profile d χ (v - r) =
          (-1 : ℂ) ^ J * ∫ v : ℝ, iteratedDeriv J f v * Φ (v - r) := by
  obtain ⟨c₀, hc₀, hvan⟩ := exists_pos_margin_of_tsupport_Ioi hχ2 hχ3
  let chiDiv (k : ℕ) (ρ : ℝ) : ℂ :=
    if ρ ≤ c₀ / 2 then 0 else χ ρ / (2 * Real.pi * Complex.I * (ρ : ℂ)) ^ k
  have hchiDiv_zero : ∀ k ρ, ρ ≤ c₀ → chiDiv k ρ = 0 := by
    intro k ρ hρ
    dsimp only [chiDiv]
    split_ifs
    · rfl
    · rw [hvan ρ hρ, zero_div]
  have hchiDiv_supp : ∀ k, HasCompactSupport (chiDiv k) := by
    intro k
    refine HasCompactSupport.of_support_subset_isCompact hχ2 (fun ρ hρ => ?_)
    have hne : χ ρ ≠ 0 := by
      intro h0
      apply hρ
      dsimp only [chiDiv]
      split_ifs
      · rfl
      · rw [h0, zero_div]
    exact subset_tsupport χ hne
  have hchiDiv_Ioi : ∀ k, tsupport (chiDiv k) ⊆ Set.Ioi (0 : ℝ) := by
    intro k
    refine (closure_mono ?_).trans hχ3
    intro ρ hρ
    by_contra h0
    apply hρ
    dsimp only [chiDiv]
    split_ifs
    · rfl
    · rw [not_not.mp h0, zero_div]
  have hchiDiv_cd : ∀ k, ContDiff ℝ (∞ : WithTop ℕ∞) (chiDiv k) := by
    intro k
    rw [contDiff_iff_contDiffAt]
    intro ρ
    by_cases hlt : ρ < c₀
    · have hev : chiDiv k =ᶠ[𝓝 ρ] fun _ => (0 : ℂ) :=
        Filter.eventually_of_mem (Iio_mem_nhds hlt) (fun y hy => hchiDiv_zero k y hy.le)
      exact contDiffAt_const.congr_of_eventuallyEq hev
    · have hgt : c₀ / 2 < ρ := by linarith
      have hev : chiDiv k =ᶠ[𝓝 ρ] fun y => χ y * ((2 * Real.pi * Complex.I * (y : ℂ)) ^ k)⁻¹ :=
        Filter.eventually_of_mem (Ioi_mem_nhds hgt) (fun y hy => by
          dsimp only [chiDiv]; rw [if_neg (not_le.mpr hy), div_eq_mul_inv])
      have hne : (2 * Real.pi * Complex.I * (ρ : ℂ)) ^ k ≠ 0 := by
        refine pow_ne_zero k (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) ?_) Complex.I_ne_zero) ?_)
        · exact_mod_cast Real.pi_pos.ne'
        · exact_mod_cast (by linarith : ρ ≠ 0)
      have hden : ContDiffAt ℝ (∞ : WithTop ℕ∞) (fun y : ℝ => (2 * Real.pi * Complex.I * (y : ℂ)) ^ k) ρ :=
        ((contDiffAt_const.mul Complex.ofRealCLM.contDiff.contDiffAt).pow k)
      exact ((hχ1.contDiffAt (x := ρ)).mul (hden.inv hne)).congr_of_eventuallyEq hev
  have hchiDiv_0 : chiDiv 0 = χ := by
    funext ρ; dsimp only [chiDiv]; split_ifs with h
    · exact (hvan ρ (by linarith)).symm
    · simp
  -- Step derivative: `HasDerivAt (profile d (chiDiv (k + 1))) (profile d (chiDiv k)) t`
  have hderiv : ∀ k (t : ℝ),
      HasDerivAt (profile d (chiDiv (k + 1))) (profile d (chiDiv k) t) t := by
    intro k t
    have hprof_eq : ∀ m s, profile d (chiDiv m) s =
        ePhase (-((d : ℝ) - 1) / 8) * ∫ ρ : ℝ, chiDiv m ρ * ePhase (ρ * s) := by
      intro m s
      unfold profile
      congr 1
      refine setIntegral_eq_integral_of_forall_compl_eq_zero (fun ρ hρ => ?_)
      have : chiDiv m ρ = 0 := by
        by_contra hne
        exact hρ (hchiDiv_Ioi m (subset_tsupport _ hne))
      rw [this, zero_mul]
    have hfun : profile d (chiDiv (k + 1)) =
        fun s => ePhase (-((d : ℝ) - 1) / 8) * ∫ ρ : ℝ, chiDiv (k + 1) ρ * ePhase (ρ * s) := by
      funext s; exact hprof_eq (k + 1) s
    rw [hfun, hprof_eq k t]
    refine HasDerivAt.const_mul (ePhase (-((d : ℝ) - 1) / 8)) ?_
    let F (s ρ : ℝ) : ℂ := chiDiv (k + 1) ρ * ePhase (ρ * s)
    let F' (s ρ : ℝ) : ℂ := chiDiv k ρ * ePhase (ρ * s)
    let bound (ρ : ℝ) : ℝ := ‖chiDiv k ρ‖
    have hF_meas : ∀ s, AEStronglyMeasurable (F s) volume := fun s =>
      ((hchiDiv_cd (k + 1)).continuous.mul
        (Complex.continuous_exp.comp (continuous_const.mul
          (Complex.continuous_ofReal.comp (continuous_id.mul continuous_const))))).aestronglyMeasurable
    have hF'_meas : AEStronglyMeasurable (F' t) volume :=
      ((hchiDiv_cd k).continuous.mul
        (Complex.continuous_exp.comp (continuous_const.mul
          (Complex.continuous_ofReal.comp (continuous_id.mul continuous_const))))).aestronglyMeasurable
    have hF_int : Integrable (F t) volume :=
      (((hchiDiv_cd (k + 1)).continuous.mul
        (Complex.continuous_exp.comp (continuous_const.mul
          (Complex.continuous_ofReal.comp (continuous_id.mul continuous_const)))))).integrable_of_hasCompactSupport
        ((hchiDiv_supp (k + 1)).mul_right)
    have hbound_int : Integrable bound volume :=
      (hchiDiv_cd k).continuous.norm.integrable_of_hasCompactSupport (hchiDiv_supp k).norm
    have hbound : ∀ᵐ ρ ∂volume, ∀ s ∈ Set.univ, ‖F' s ρ‖ ≤ bound ρ := by
      refine Filter.Eventually.of_forall (fun ρ s _ => ?_)
      dsimp only [F', bound]
      rw [norm_mul]
      have he : ‖ePhase (ρ * s)‖ = 1 := by
        unfold ePhase
        rw [show 2 * Real.pi * Complex.I * ((ρ * s : ℝ) : ℂ) =
          ((2 * Real.pi * (ρ * s) : ℝ) : ℂ) * Complex.I by push_cast; ring]
        exact Complex.norm_exp_ofReal_mul_I _
      rw [he, mul_one]
    have hdiff : ∀ᵐ ρ ∂volume, ∀ s ∈ Set.univ, HasDerivAt (F · ρ) (F' s ρ) s := by
      refine Filter.Eventually.of_forall (fun ρ s _ => ?_)
      dsimp only [F, F']
      have h1 : HasDerivAt (fun u : ℝ => (2 * Real.pi * Complex.I * ((ρ * u : ℝ) : ℂ)))
          (2 * Real.pi * Complex.I * (ρ : ℂ)) s := by
        have hlin : HasDerivAt (fun u : ℝ => ((ρ * u : ℝ) : ℂ)) (ρ : ℂ) s := by
          have := ((hasDerivAt_id s).const_mul ρ).ofReal_comp
          simpa only [mul_one, id] using this
        simpa only [mul_assoc] using hlin.const_mul (2 * Real.pi * Complex.I)
      have h2 : HasDerivAt (fun u : ℝ => ePhase (ρ * u))
          (ePhase (ρ * s) * (2 * Real.pi * Complex.I * (ρ : ℂ))) s := h1.cexp
      have h3 := h2.const_mul (chiDiv (k + 1) ρ)
      have hcoeff : chiDiv (k + 1) ρ * (ePhase (ρ * s) * (2 * Real.pi * Complex.I * (ρ : ℂ))) =
          chiDiv k ρ * ePhase (ρ * s) := by
        dsimp only [chiDiv]
        split_ifs with hle
        · simp
        · have hne : (2 * Real.pi * Complex.I * (ρ : ℂ)) ≠ 0 := by
            refine mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) ?_) Complex.I_ne_zero) ?_
            · exact_mod_cast Real.pi_pos.ne'
            · exact_mod_cast (by linarith : ρ ≠ 0)
          rw [pow_succ, mul_comm (ePhase (ρ * s)), ← mul_assoc, div_mul_eq_mul_div,
            mul_div_mul_right _ _ hne]
      rwa [hcoeff] at h3
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le Filter.univ_mem
      (Filter.Eventually.of_forall hF_meas) hF_int hF'_meas hbound hbound_int hdiff).2
  -- Smoothness and bounds of `profile d (chiDiv J)`
  obtain ⟨CJ, hCJ1, hCJ_bd, _⟩ := profile_bounds d (hchiDiv_cd J) (hchiDiv_supp J) (hchiDiv_Ioi J) 2 le_rfl
  obtain ⟨cJ, fJ, hfJ⟩ := profile_schwartz d (hchiDiv_cd J) (hchiDiv_supp J) (hchiDiv_Ioi J)
  have hΦ_cd : ContDiff ℝ (∞ : WithTop ℕ∞) (profile d (chiDiv J)) := by
    have heq : profile d (chiDiv J) = fun t => cJ * fJ t := funext hfJ
    rw [heq]; exact contDiff_const.mul fJ.smooth'
  -- `k`-fold IBP by induction on `k`
  have hibp : ∀ k (f : ℝ → ℂ), ContDiff ℝ (∞ : WithTop ℕ∞) f → HasCompactSupport f → ∀ r : ℝ,
      ∫ v : ℝ, f v * profile d (chiDiv 0) (v - r) =
        (-1 : ℂ) ^ k * ∫ v : ℝ, iteratedDeriv k f v * profile d (chiDiv k) (v - r) := by
    intro k
    induction k with
    | zero => intro f _ _ r; simp
    | succ k ih =>
      intro f hf hfs r
      rw [ih f hf hfs r]
      have hfk_cd : ContDiff ℝ (∞ : WithTop ℕ∞) (iteratedDeriv k f) :=
        contDiff_infty_iteratedDeriv hf k
      have hfk_supp : HasCompactSupport (iteratedDeriv k f) := by
        clear ih hfk_cd
        induction k with
        | zero => simpa using hfs
        | succ n ihn => rw [iteratedDeriv_succ]; exact HasCompactSupport.deriv ihn
      have hprof_cd : ∀ m, ContDiff ℝ (∞ : WithTop ℕ∞) (profile d (chiDiv m)) := fun m => by
        obtain ⟨cm, fm, hfm⟩ := profile_schwartz d (hchiDiv_cd m) (hchiDiv_supp m) (hchiDiv_Ioi m)
        have : profile d (chiDiv m) = fun t => cm * fm t := funext hfm
        rw [this]; exact contDiff_const.mul fm.smooth'
      have hstep : ∫ v : ℝ, iteratedDeriv k f v * profile d (chiDiv k) (v - r) =
          - ∫ v : ℝ, deriv (iteratedDeriv k f) v * profile d (chiDiv (k + 1)) (v - r) := by
        refine integral_mul_deriv_eq_deriv_mul_of_integrable
          (u := iteratedDeriv k f) (u' := deriv (iteratedDeriv k f))
          (v := fun x => profile d (chiDiv (k + 1)) (x - r))
          (v' := fun x => profile d (chiDiv k) (x - r)) ?_ ?_ ?_ ?_ ?_
        · intro x _; exact (hfk_cd.differentiable (by simp)).differentiableAt.hasDerivAt
        · intro x _
          have hsub : HasDerivAt (fun y : ℝ => y - r) 1 x := (hasDerivAt_id x).sub_const r
          have hcomp := HasDerivAt.scomp x (hderiv k (x - r)) hsub
          rwa [one_smul] at hcomp
        · exact (hfk_cd.continuous.mul ((hprof_cd k).continuous.comp (continuous_id.sub continuous_const))).integrable_of_hasCompactSupport
            hfk_supp.mul_right
        · exact ((hfk_cd.continuous_deriv (by simp)).mul
            ((hprof_cd (k + 1)).continuous.comp (continuous_id.sub continuous_const))).integrable_of_hasCompactSupport
            hfk_supp.deriv.mul_right
        · exact (hfk_cd.continuous.mul
            ((hprof_cd (k + 1)).continuous.comp (continuous_id.sub continuous_const))).integrable_of_hasCompactSupport
            hfk_supp.mul_right
      rw [hstep, pow_succ]
      simp_rw [← iteratedDeriv_succ]
      ring
  refine ⟨profile d (chiDiv J), CJ, by linarith, hΦ_cd, hCJ_bd, fun f hf hfs r => ?_⟩
  rw [← hchiDiv_0]
  exact hibp J f hf hfs r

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
private def consSpaceHD (m : ℕ) (p : ℝ × Space m) : Space (m + 1) :=
  (WithLp.equiv 2 (Fin (m + 1) → ℝ)).symm
    (Fin.cons p.1 (WithLp.equiv 2 (Fin m → ℝ) p.2))

private lemma consSpaceHD_norm_sq (m : ℕ) (x₀ : ℝ) (y : Space m) :
    ‖consSpaceHD m (x₀, y)‖ ^ 2 = x₀ ^ 2 + ‖y‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ]
  simp [consSpaceHD]

private lemma consSpaceHD_sub_e0_norm_sq (m : ℕ) (D₀ x₀ : ℝ) (y : Space m) :
    ‖consSpaceHD m (x₀, y) - D₀ • EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ)‖ ^ 2 =
      (x₀ - D₀) ^ 2 + ‖y‖ ^ 2 := by
  have heq : consSpaceHD m (x₀, y) - D₀ • EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ) =
      consSpaceHD m (x₀ - D₀, y) := by
    ext i
    refine Fin.cases ?_ ?_ i
    · simp [consSpaceHD]
    · intro j; simp [consSpaceHD]
  rw [heq, consSpaceHD_norm_sq]

private lemma space_split_mp (m : ℕ) :
    MeasurePreserving (consSpaceHD m)
      ((volume : Measure ℝ).prod (volume : Measure (Space m)))
      (volume : Measure (Space (m + 1))) := by
  let e1 : ℝ × Space m ≃ᵐ ℝ × (Fin m → ℝ) :=
    (MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.toLp 2 (Fin m → ℝ)).symm
  let e2 : ℝ × (Fin m → ℝ) ≃ᵐ (Fin (m + 1) → ℝ) :=
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0).symm
  let e3 : (Fin (m + 1) → ℝ) ≃ᵐ Space (m + 1) :=
    MeasurableEquiv.toLp 2 (Fin (m + 1) → ℝ)
  let e : ℝ × Space m ≃ᵐ Space (m + 1) := (e1.trans e2).trans e3
  have he_eq : (e : ℝ × Space m → Space (m + 1)) = consSpaceHD m := by
    ext ⟨x₀, y⟩ i; refine Fin.cases rfl (fun _ => rfl) i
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
  have he_comp : (e3 ∘ e2 ∘ e1) = consSpaceHD m := by
    ext ⟨x₀, y⟩ i; refine Fin.cases rfl (fun _ => rfl) i
  rwa [he_comp] at hmp

/-- Bipolar coordinates integral identity in `ℝ^{m+1}` (`m ≥ 3`, `D₀ > 0`). -/
private lemma bipolar_integral {m : ℕ} (hm : 3 ≤ m) {D₀ : ℝ} (hD₀ : 0 < D₀)
    {F : Space (m + 1) → ℂ} (hF_int : Integrable F (volume : Measure (Space (m + 1))))
    (hF_slice : ∀ θ : Metric.sphere (0 : Space m) 1,
      IntegrableOn (fun p : ℝ × ℝ =>
        (p.2 * (p.2 ^ 2 - p.1 ^ 2) ^ (((m : ℝ) - 2) / 2)) •
          F (consSpaceHD m (p.1, Real.sqrt (p.2 ^ 2 - p.1 ^ 2) • (θ : Space m))))
        {p : ℝ × ℝ | |p.1| < p.2} (volume.prod volume)) :
    ∫ x : Space (m + 1), F x =
      ∫ θ : Metric.sphere (0 : Space m) 1,
        (∫ v in Set.Ioi (0 : ℝ),
          ∫ w in Set.Ioo |v - D₀| (v + D₀),
            let x₁ := (v ^ 2 - w ^ 2 + D₀ ^ 2) / (2 * D₀)
            let h := Real.sqrt (v ^ 2 - x₁ ^ 2)
            (((v * w / D₀) * h ^ (m - 2) : ℝ) : ℂ) *
              F (consSpaceHD m (x₁, h • (θ : Space m))))
        ∂(volume : Measure (Space m)).toSphere := by
  -- Step 1: Split `Space (m + 1)` into `ℝ × Space m`
  have hmp_split := space_split_mp m
  have hmeas_emb_split : MeasurableEmbedding (consSpaceHD m) := by
    let e1 : ℝ × Space m ≃ᵐ ℝ × (Fin m → ℝ) :=
      (MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.toLp 2 (Fin m → ℝ)).symm
    let e2 : ℝ × (Fin m → ℝ) ≃ᵐ (Fin (m + 1) → ℝ) :=
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0).symm
    let e3 : (Fin (m + 1) → ℝ) ≃ᵐ Space (m + 1) :=
      MeasurableEquiv.toLp 2 (Fin (m + 1) → ℝ)
    have he : ((e1.trans e2).trans e3 : ℝ × Space m → Space (m + 1)) = consSpaceHD m := by
      ext ⟨x₀, y⟩ i; refine Fin.cases rfl (fun _ => rfl) i
    rw [← he]; exact ((e1.trans e2).trans e3).measurableEmbedding
  have h1 : ∫ x : Space (m + 1), F x = ∫ p : ℝ × Space m, F (consSpaceHD m p) :=
    (hmp_split.integral_comp hmeas_emb_split F).symm
  have hF_prod : Integrable (fun p : ℝ × Space m => F (consSpaceHD m p)) (volume.prod volume) :=
    (hmp_split.integrable_comp_emb hmeas_emb_split).mpr hF_int
  -- Step 2: Polar coordinates on `Space m` via `homeomorphUnitSphereProd`
  have hfr : Module.finrank ℝ (Space m) = m := finrank_euclideanSpace_fin
  have : Nontrivial (Space m) := Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [hfr]; omega)
  let e_pol := homeomorphUnitSphereProd (Space m)
  have hmp_pol : MeasurePreserving e_pol
      ((volume : Measure (Space m)).comap Subtype.val)
      ((volume : Measure (Space m)).toSphere.prod (Measure.volumeIoiPow (m - 1))) := by
    simpa only [hfr] using (volume : Measure (Space m)).measurePreserving_homeomorphUnitSphereProd
  -- Combine `id × e_pol` to rewrite `∫ p : ℝ × Space m, ...` as `∫ θ, ∫ x₁, ∫ h > 0, h^(m-1) • ...`
  have hcompl : ({(0 : Space m)}ᶜ : Set (Space m)) =ᵐ[volume] Set.univ := by
    rw [ae_eq_univ]; simp [measure_singleton]
  have hpol_int : ∫ p : ℝ × Space m, F (consSpaceHD m p) =
      ∫ θ : Metric.sphere (0 : Space m) 1,
        (∫ x₁ : ℝ, ∫ h in Set.Ioi (0 : ℝ),
          (h ^ (m - 1) : ℝ) • F (consSpaceHD m (x₁, h • (θ : Space m))))
        ∂(volume : Measure (Space m)).toSphere := by
    let e_all : ℝ × ({(0 : Space m)}ᶜ : Set (Space m)) ≃ᵐ
        ℝ × (Metric.sphere (0 : Space m) 1 × Set.Ioi (0 : ℝ)) :=
      (MeasurableEquiv.refl ℝ).prodCongr e_pol.toMeasurableEquiv
    have hmp_all : MeasurePreserving e_all
        ((volume : Measure ℝ).prod ((volume : Measure (Space m)).comap Subtype.val))
        ((volume : Measure ℝ).prod ((volume : Measure (Space m)).toSphere.prod (Measure.volumeIoiPow (m - 1)))) :=
      (MeasurePreserving.id _).prod hmp_pol
    let G (q : ℝ × (Metric.sphere (0 : Space m) 1 × Set.Ioi (0 : ℝ))) : ℂ :=
      F (consSpaceHD m (q.1, (q.2.2 : ℝ) • (q.2.1 : Space m)))
    have hG_comp : ∀ p : ℝ × ({(0 : Space m)}ᶜ : Set (Space m)),
        G (e_all p) = F (consSpaceHD m (p.1, p.2.1)) := by
      intro ⟨x₁, y⟩
      dsimp only [G, e_all]
      have hy := congrArg Subtype.val (e_pol.symm_apply_apply y)
      rw [homeomorphUnitSphereProd_symm_apply_coe] at hy
      change F (consSpaceHD m (x₁, ((e_pol y).2 : ℝ) • ((e_pol y).1 : Space m))) = F (consSpaceHD m (x₁, y.1))
      rw [hy]
    have hF_comap_int : Integrable (fun p : ℝ × ({(0 : Space m)}ᶜ : Set (Space m)) =>
        F (consSpaceHD m (p.1, p.2.1)))
        ((volume : Measure ℝ).prod ((volume : Measure (Space m)).comap Subtype.val)) := by
      have hmeas_emb_sub : MeasurableEmbedding (fun p : ℝ × ({(0 : Space m)}ᶜ : Set (Space m)) => (p.1, p.2.1)) :=
        MeasurableEmbedding.id.prodMap (MeasurableEmbedding.subtype_coe (measurableSet_singleton (0 : Space m)).compl)
      have hmap_sub : Measure.map (fun p : ℝ × ({(0 : Space m)}ᶜ : Set (Space m)) => (p.1, p.2.1))
          ((volume : Measure ℝ).prod ((volume : Measure (Space m)).comap Subtype.val)) =
          ((volume : Measure ℝ).prod (volume : Measure (Space m))) := by
        let coeS : ({(0 : Space m)}ᶜ : Set (Space m)) → Space m := Subtype.val
        have hmap_coe : Measure.map coeS ((volume : Measure (Space m)).comap coeS) =
            (volume : Measure (Space m)) := by
          ext s hs
          rw [Measure.map_apply measurable_subtype_coe hs,
            Measure.comap_apply coeS Subtype.val_injective
              (fun t ht => (MeasurableEmbedding.subtype_coe (measurableSet_singleton (0 : Space m)).compl).measurableSet_image.mpr ht)
              (volume : Measure (Space m)) (measurable_subtype_coe hs)]
          have him : coeS '' (coeS ⁻¹' s) = s ∩ ({(0 : Space m)}ᶜ : Set (Space m)) := by
            ext x; simp only [coeS, Set.mem_image, Set.mem_preimage, Set.mem_inter_iff, Subtype.exists]
            exact ⟨fun ⟨a, ha, hmem, heq⟩ => ⟨heq ▸ hmem, heq ▸ ha⟩, fun ⟨hmem, ha⟩ => ⟨x, ha, hmem, rfl⟩⟩
          rw [him, ← Measure.restrict_apply hs, Measure.restrict_eq_self_of_ae_mem (ae_eq_univ.mp hcompl)]
        have hmp_sub : MeasurePreserving (fun p : ℝ × ({(0 : Space m)}ᶜ : Set (Space m)) => (p.1, p.2.1))
            ((volume : Measure ℝ).prod ((volume : Measure (Space m)).comap Subtype.val))
            ((volume : Measure ℝ).prod (volume : Measure (Space m))) :=
          (MeasurePreserving.id _).prod ⟨measurable_subtype_coe, hmap_coe⟩
        exact hmp_sub.map_eq
      exact (MeasurePreserving.integrable_comp_emb ⟨hmeas_emb_sub.measurable, hmap_sub⟩ hmeas_emb_sub).mpr hF_prod
    have hcomap : ∫ p : ℝ × Space m, F (consSpaceHD m p) =
        ∫ p : ℝ × ({(0 : Space m)}ᶜ : Set (Space m)), F (consSpaceHD m (p.1, p.2.1))
          ∂((volume : Measure ℝ).prod ((volume : Measure (Space m)).comap Subtype.val)) := by
      rw [Measure.volume_eq_prod, integral_prod _ hF_prod, integral_prod _ hF_comap_int]
      refine integral_congr_ae (Filter.Eventually.of_forall (fun x₁ => ?_))
      dsimp only
      rw [integral_subtype_comap (measurableSet_singleton (0 : Space m)).compl
        (fun y => F (consSpaceHD m (x₁, y))),
        setIntegral_congr_set hcompl, setIntegral_univ]
    have hG_int : Integrable G
        ((volume : Measure ℝ).prod ((volume : Measure (Space m)).toSphere.prod (Measure.volumeIoiPow (m - 1)))) :=
      (hmp_all.integrable_comp_emb e_all.measurableEmbedding (g := G)).mp
        (hF_comap_int.congr (Filter.Eventually.of_forall (fun p => (hG_comp p).symm)))
    have hEq1 : (∫ p, G (e_all p) ∂((volume : Measure ℝ).prod ((volume : Measure (Space m)).comap Subtype.val))) =
        ∫ p, F (consSpaceHD m (p.1, p.2.1))
          ∂((volume : Measure ℝ).prod ((volume : Measure (Space m)).comap Subtype.val)) :=
      integral_congr_ae (Filter.Eventually.of_forall hG_comp)
    -- Swap `(x₁, (θ, h))` to `(θ, (x₁, h))`
    let sw : ℝ × (Metric.sphere (0 : Space m) 1 × Set.Ioi (0 : ℝ)) ≃ᵐ
        Metric.sphere (0 : Space m) 1 × (ℝ × Set.Ioi (0 : ℝ)) :=
      MeasurableEquiv.prodAssoc.symm.trans
        (((MeasurableEquiv.prodComm).prodCongr (MeasurableEquiv.refl _)).trans
          MeasurableEquiv.prodAssoc)
    have hmp_sw : MeasurePreserving sw
        ((volume : Measure ℝ).prod ((volume : Measure (Space m)).toSphere.prod (Measure.volumeIoiPow (m - 1))))
        ((volume : Measure (Space m)).toSphere.prod ((volume : Measure ℝ).prod (Measure.volumeIoiPow (m - 1)))) :=
      (MeasureTheory.measurePreserving_prodAssoc _ _ _).symm.trans
        ((Measure.measurePreserving_swap.prod (MeasurePreserving.id _)).trans
          (MeasureTheory.measurePreserving_prodAssoc _ _ _))
    let G' (q : Metric.sphere (0 : Space m) 1 × (ℝ × Set.Ioi (0 : ℝ))) : ℂ :=
      F (consSpaceHD m (q.2.1, (q.2.2 : ℝ) • (q.1 : Space m)))
    have hG'_comp : G' ∘ sw = G := rfl
    have hG'_int : Integrable G'
        ((volume : Measure (Space m)).toSphere.prod ((volume : Measure ℝ).prod (Measure.volumeIoiPow (m - 1)))) :=
      (hmp_sw.integrable_comp_emb sw.measurableEmbedding).mp (by rwa [hG'_comp])
    rw [hcomap, ← hEq1, hmp_all.integral_comp e_all.measurableEmbedding G]
    have hsw_eq : ∫ q, G q ∂((volume : Measure ℝ).prod ((volume : Measure (Space m)).toSphere.prod (Measure.volumeIoiPow (m - 1)))) =
        ∫ q, G' q ∂((volume : Measure (Space m)).toSphere.prod ((volume : Measure ℝ).prod (Measure.volumeIoiPow (m - 1)))) :=
      hmp_sw.integral_comp sw.measurableEmbedding G'
    rw [hsw_eq, integral_prod _ hG'_int]
    refine integral_congr_ae (hG'_int.prod_right_ae.mono (fun θ hθ_int => ?_))
    dsimp only
    rw [integral_prod _ hθ_int]
    refine integral_congr_ae (Filter.Eventually.of_forall (fun x₁ => ?_))
    dsimp only [G']
    rw [Measure.volumeIoiPow, integral_withDensity_eq_integral_toReal_smul
      ((measurable_subtype_coe.pow_const (m - 1)).ennreal_ofReal)
      (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
    have htoReal : ∀ r : Set.Ioi (0 : ℝ), (ENNReal.ofReal ((r : ℝ) ^ (m - 1))).toReal = (r : ℝ) ^ (m - 1) :=
      fun r => ENNReal.toReal_ofReal (pow_nonneg r.2.le _)
    simp_rw [htoReal]
    exact integral_subtype_comap measurableSet_Ioi
      (fun h : ℝ => (h ^ (m - 1) : ℝ) • F (consSpaceHD m (x₁, h • (θ : Space m))))
  rw [h1, hpol_int]
  -- Step 3: For each fixed `θ`, perform the two 1D substitutions `(x₁, h) ↦ (x₁, v) ↦ (v, w)`
  refine integral_congr_ae (Filter.Eventually.of_forall (fun θ => ?_))
  -- Substitution 3a: for fixed `x₁`, `h ∈ Ioi 0 ↦ v = √(x₁^2 + h^2) ∈ Ioi |x₁|`
  have hsub1 : ∀ x₁ : ℝ,
      (∫ h in Set.Ioi (0 : ℝ), (h ^ (m - 1) : ℝ) • F (consSpaceHD m (x₁, h • (θ : Space m)))) =
      ∫ v in Set.Ioi |x₁|,
        (v * (v ^ 2 - x₁ ^ 2) ^ (((m : ℝ) - 2) / 2)) •
          F (consSpaceHD m (x₁, Real.sqrt (v ^ 2 - x₁ ^ 2) • (θ : Space m))) := by
    intro x₁
    let f1 (h : ℝ) : ℝ := Real.sqrt (x₁ ^ 2 + h ^ 2)
    have hf1_im : f1 '' Set.Ioi (0 : ℝ) = Set.Ioi |x₁| := by
      ext v
      simp only [Set.mem_image, Set.mem_Ioi, f1]
      constructor
      · rintro ⟨h, hh, rfl⟩
        have hsq : |x₁| ^ 2 < x₁ ^ 2 + h ^ 2 := by rw [sq_abs]; nlinarith
        exact (Real.lt_sqrt (abs_nonneg x₁)).mpr hsq
      · intro hv
        have hpos : 0 < v ^ 2 - x₁ ^ 2 := by
          have : |x₁| ^ 2 < v ^ 2 := pow_lt_pow_left₀ hv (abs_nonneg x₁) (by norm_num)
          rw [sq_abs] at this; linarith
        refine ⟨Real.sqrt (v ^ 2 - x₁ ^ 2), Real.sqrt_pos.mpr hpos, ?_⟩
        rw [Real.sq_sqrt hpos.le, add_sub_cancel, Real.sqrt_sq (lt_of_le_of_lt (abs_nonneg x₁) hv).le]
    have hf1_inj : Set.InjOn f1 (Set.Ioi (0 : ℝ)) := by
      intro a ha b hb hab
      have hsq : x₁ ^ 2 + a ^ 2 = x₁ ^ 2 + b ^ 2 := by
        have := congrArg (· ^ 2) hab
        dsimp only [f1] at this
        rwa [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at this
      have hab2 : a ^ 2 = b ^ 2 := by linarith
      exact (sq_eq_sq₀ ha.le hb.le).mp hab2
    have hf1_deriv : ∀ h ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt f1 (h / f1 h) (Set.Ioi 0) h := by
      intro h hh
      have hh0 : 0 < h := hh
      have hpos : 0 < x₁ ^ 2 + h ^ 2 := by nlinarith [sq_nonneg x₁]
      have hd1 : HasDerivAt (fun y : ℝ => x₁ ^ 2 + y ^ 2) (2 * h) h := by
        simpa using (hasDerivAt_pow 2 h).const_add (x₁ ^ 2)
      have hd2 : HasDerivAt (fun y : ℝ => (x₁ ^ 2 + y ^ 2) ^ (1 / 2 : ℝ))
          ((1 / 2 : ℝ) * (x₁ ^ 2 + h ^ 2) ^ ((1 / 2 : ℝ) - 1) * (2 * h)) h := by
        simpa [Function.comp_def] using (Real.hasDerivAt_rpow_const (Or.inl hpos.ne')).comp h hd1
      have hf1_eq : (fun y : ℝ => (x₁ ^ 2 + y ^ 2) ^ (1 / 2 : ℝ)) = f1 := by
        funext y; exact (Real.sqrt_eq_rpow _).symm
      rw [hf1_eq] at hd2
      have heq : (1 / 2 : ℝ) * (x₁ ^ 2 + h ^ 2) ^ ((1 / 2 : ℝ) - 1) * (2 * h) = h / f1 h := by
        dsimp only [f1]
        rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hpos.le, ← Real.sqrt_eq_rpow]
        field_simp [(Real.sqrt_pos.mpr hpos).ne']
      rw [heq] at hd2
      exact hd2.hasDerivWithinAt
    rw [← hf1_im, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hf1_deriv hf1_inj]
    refine setIntegral_congr_fun measurableSet_Ioi (fun h hh => ?_)
    have hh0 : 0 < h := hh
    have hf1_pos : 0 < f1 h := Real.sqrt_pos.mpr (by positivity)
    have hsq : f1 h ^ 2 - x₁ ^ 2 = h ^ 2 := by
      dsimp only [f1]; rw [Real.sq_sqrt (by positivity)]; ring
    rw [abs_of_pos (div_pos hh0 hf1_pos), smul_smul, hsq, Real.sqrt_sq hh0.le]
    congr 1
    have hpow : (h ^ 2) ^ (((m : ℝ) - 2) / 2) = h ^ (m - 2) := by
      rw [← Real.rpow_natCast h 2, ← Real.rpow_mul hh0.le,
        show ((2 : ℕ) : ℝ) * (((m : ℝ) - 2) / 2) = ((m - 2 : ℕ) : ℝ) by
          rw [Nat.cast_sub (by omega)]; push_cast; ring, Real.rpow_natCast]
    rw [hpow, show h / f1 h * (f1 h * h ^ (m - 2)) = h * h ^ (m - 2) by field_simp [hf1_pos.ne'],
      ← pow_succ', show m - 2 + 1 = m - 1 by omega]
  simp_rw [hsub1]
  -- Step 3b: Fubini swap `∫ x₁, ∫ v > |x₁|` to `∫ v > 0, ∫ x₁ ∈ (-v, v)`
  let K (p : ℝ × ℝ) : ℂ :=
    (p.2 * (p.2 ^ 2 - p.1 ^ 2) ^ (((m : ℝ) - 2) / 2)) •
      F (consSpaceHD m (p.1, Real.sqrt (p.2 ^ 2 - p.1 ^ 2) • (θ : Space m)))
  have hS_meas : MeasurableSet {p : ℝ × ℝ | |p.1| < p.2} :=
    measurableSet_lt (continuous_abs.comp continuous_fst).measurable continuous_snd.measurable
  have hK_int : Integrable (Set.indicator {p : ℝ × ℝ | |p.1| < p.2} K) (volume.prod volume) :=
    (integrable_indicator_iff hS_meas).mpr (hF_slice θ)
  have hfub : (∫ x₁ : ℝ, ∫ v in Set.Ioi |x₁|, K (x₁, v)) =
      ∫ v in Set.Ioi (0 : ℝ), ∫ x₁ in Set.Ioo (-v) v, K (x₁, v) := by
    have hL : (∫ x₁ : ℝ, ∫ v in Set.Ioi |x₁|, K (x₁, v)) =
        ∫ p : ℝ × ℝ, Set.indicator {p : ℝ × ℝ | |p.1| < p.2} K p := by
      rw [Measure.volume_eq_prod, integral_prod _ hK_int]
      refine integral_congr_ae (Filter.Eventually.of_forall (fun x₁ => ?_))
      dsimp only
      rw [← integral_indicator measurableSet_Ioi]
      refine integral_congr_ae (Filter.Eventually.of_forall (fun v => ?_))
      simp [Set.indicator]
    have hR : (∫ v in Set.Ioi (0 : ℝ), ∫ x₁ in Set.Ioo (-v) v, K (x₁, v)) =
        ∫ p : ℝ × ℝ, Set.indicator {p : ℝ × ℝ | |p.1| < p.2} K p := by
      rw [Measure.volume_eq_prod, integral_prod_symm _ hK_int, ← integral_indicator measurableSet_Ioi]
      refine integral_congr_ae (Filter.Eventually.of_forall (fun v => ?_))
      by_cases hv : 0 < v
      · simp only [Set.indicator, Set.mem_Ioi, hv, ↓reduceIte]
        rw [← integral_indicator measurableSet_Ioo]
        refine integral_congr_ae (Filter.Eventually.of_forall (fun x₁ => ?_))
        simp only [Set.indicator, Set.mem_Ioo, Set.mem_setOf_eq, abs_lt]
      · simp only [Set.indicator, Set.mem_Ioi, hv, ↓reduceIte]
        symm
        refine integral_eq_zero_of_ae (Filter.Eventually.of_forall (fun x₁ => ?_))
        have hnot : ¬ |x₁| < v := by linarith [abs_nonneg x₁]
        simp [Set.indicator, hnot]
    rw [hL, hR]
  rw [hfub]
  -- Step 3c: For fixed `v > 0`, substitute `w ∈ Ioo |v - D₀| (v + D₀) ↦ x₁ = (v^2 - w^2 + D₀^2)/(2*D₀) ∈ Ioo (-v) v`
  refine setIntegral_congr_fun measurableSet_Ioi (fun v hv => ?_)
  have hv0 : 0 < v := hv
  let f2 (w : ℝ) : ℝ := (v ^ 2 - w ^ 2 + D₀ ^ 2) / (2 * D₀)
  have hf2_im : f2 '' Set.Ioo |v - D₀| (v + D₀) = Set.Ioo (-v) v := by
    ext x₁
    simp only [Set.mem_image, Set.mem_Ioo, f2]
    constructor
    · rintro ⟨w, ⟨hw1, hw2⟩, rfl⟩
      have hsq1 : (v - D₀) ^ 2 < w ^ 2 := by
        rw [← sq_abs (v - D₀)]; exact pow_lt_pow_left₀ hw1 (abs_nonneg _) (by norm_num)
      have hsq2 : w ^ 2 < (v + D₀) ^ 2 :=
        pow_lt_pow_left₀ hw2 (lt_of_le_of_lt (abs_nonneg _) hw1).le (by norm_num)
      constructor
      · rw [lt_div_iff₀ (by linarith)]; nlinarith
      · rw [div_lt_iff₀ (by linarith)]; nlinarith
    · rintro ⟨hx1, hx2⟩
      have hpos : 0 < v ^ 2 + D₀ ^ 2 - 2 * D₀ * x₁ := by
        nlinarith [sq_nonneg (v - D₀), hD₀, hx2]
      refine ⟨Real.sqrt (v ^ 2 + D₀ ^ 2 - 2 * D₀ * x₁), ⟨?_, ?_⟩, ?_⟩
      · refine (Real.lt_sqrt (abs_nonneg _)).mpr ?_
        rw [sq_abs]; nlinarith
      · refine (Real.sqrt_lt' (by linarith [hv0, hD₀])).mpr ?_
        nlinarith [hv0, hD₀, hx1, hx2]
      · rw [Real.sq_sqrt hpos.le]; field_simp [hD₀.ne']; ring
  have hf2_inj : Set.InjOn f2 (Set.Ioo |v - D₀| (v + D₀)) := by
    intro a ha b hb hab
    have ha0 : 0 < a := lt_of_le_of_lt (abs_nonneg _) ha.1
    have hb0 : 0 < b := lt_of_le_of_lt (abs_nonneg _) hb.1
    have hsq : a ^ 2 = b ^ 2 := by
      dsimp only [f2] at hab
      have h1 := (div_left_inj' (show 2 * D₀ ≠ 0 by linarith)).mp hab
      linarith
    exact (sq_eq_sq₀ ha0.le hb0.le).mp hsq
  have hf2_deriv : ∀ w ∈ Set.Ioo |v - D₀| (v + D₀),
      HasDerivWithinAt f2 (-w / D₀) (Set.Ioo |v - D₀| (v + D₀)) w := by
    intro w _
    have h1 : HasDerivAt (fun y : ℝ => (v ^ 2 - y ^ 2 + D₀ ^ 2) / (2 * D₀))
        ((0 - 2 * w + 0) / (2 * D₀)) w := by
      have hd := (((hasDerivAt_const w (v ^ 2)).sub (hasDerivAt_pow 2 w)).add (hasDerivAt_const w (D₀ ^ 2))).div_const (2 * D₀)
      simpa using hd
    have heq : (0 - 2 * w + 0) / (2 * D₀) = -w / D₀ := by field_simp [hD₀.ne']; ring
    rw [heq] at h1
    exact h1.hasDerivWithinAt
  rw [← hf2_im, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hf2_deriv hf2_inj]
  refine setIntegral_congr_fun measurableSet_Ioo (fun w hw => ?_)
  have hw0 : 0 < w := lt_of_le_of_lt (abs_nonneg _) hw.1
  have habs : |-w / D₀| = w / D₀ := by
    rw [abs_div, abs_neg, abs_of_pos hw0, abs_of_pos hD₀]
  have hsq_pos : 0 < v ^ 2 - f2 w ^ 2 := by
    have hmem : f2 w ∈ Set.Ioo (-v) v := by
      rw [← hf2_im]; exact Set.mem_image_of_mem f2 hw
    nlinarith [hmem.1, hmem.2]
  dsimp only [K, f2]
  rw [habs, smul_smul, Complex.real_smul]
  congr 2
  have hpow : (v ^ 2 - ((v ^ 2 - w ^ 2 + D₀ ^ 2) / (2 * D₀)) ^ 2) ^ (((m : ℝ) - 2) / 2) =
      (Real.sqrt (v ^ 2 - ((v ^ 2 - w ^ 2 + D₀ ^ 2) / (2 * D₀)) ^ 2)) ^ (m - 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast _ (m - 2), ← Real.rpow_mul hsq_pos.le,
      Nat.cast_sub (by omega)]
    congr 1; push_cast; ring
  rw [hpow]; ring

/-- Elementary Heron-product bound: on the triangle region `|v - w| < D < v + w`,
`h^2 = (v+w+D)(v+w-D)(D+v-w)(D+w-v)/(4D^2) ≤ 4 * (v * w / D) * δ`. -/
private lemma bipolar_h_sq_eq_and_le {v w D : ℝ} (hD : 0 < D) (h1 : 0 < v + w - D)
    (h2 : 0 < D + v - w) (h3 : 0 < D + w - v) :
    let x₁ := (v ^ 2 - w ^ 2 + D ^ 2) / (2 * D)
    let δ := min (v + w - D) (min (D + v - w) (D + w - v))
    v ^ 2 - x₁ ^ 2 = (v + w + D) * (v + w - D) * (D + v - w) * (D + w - v) / (4 * D ^ 2) ∧
    0 < δ ∧ δ ≤ v ∧ δ ≤ w ∧ δ ≤ D ∧
    v ^ 2 - x₁ ^ 2 ≤ 4 * (v * w / D) * δ := by
  intro x₁ δ
  have heq : v ^ 2 - x₁ ^ 2 = (v + w + D) * (v + w - D) * (D + v - w) * (D + w - v) / (4 * D ^ 2) := by
    dsimp only [x₁]; field_simp [hD.ne']; ring
  have hδ0 : 0 < δ := lt_min h1 (lt_min h2 h3)
  have hδv : δ ≤ v := by
    have a := min_le_left (v + w - D) (min (D + v - w) (D + w - v))
    have b := le_trans (min_le_right (v + w - D) (min (D + v - w) (D + w - v))) (min_le_left (D + v - w) (D + w - v))
    linarith
  have hδw : δ ≤ w := by
    have a := min_le_left (v + w - D) (min (D + v - w) (D + w - v))
    have b := le_trans (min_le_right (v + w - D) (min (D + v - w) (D + w - v))) (min_le_right (D + v - w) (D + w - v))
    linarith
  have hδD : δ ≤ D := by
    have a := le_trans (min_le_right (v + w - D) _) (min_le_left (D + v - w) (D + w - v))
    have b := le_trans (min_le_right (v + w - D) _) (min_le_right (D + v - w) (D + w - v))
    linarith
  have hv0 : 0 < v := lt_of_lt_of_le hδ0 hδv
  have hw0 : 0 < w := lt_of_lt_of_le hδ0 hδw
  have hprod : (v + w + D) * (v + w - D) * (D + v - w) * (D + w - v) ≤ 16 * D * v * w * δ := by
    have hf1_v : v + w - D ≤ 2 * v := by linarith
    have hf1_w : v + w - D ≤ 2 * w := by linarith
    have hf2_v : D + v - w ≤ 2 * v := by linarith
    have hf2_D : D + v - w ≤ 2 * D := by linarith
    have hf3_w : D + w - v ≤ 2 * w := by linarith
    have hf3_D : D + w - v ≤ 2 * D := by linarith
    have h0_pos : 0 < v + w + D := by linarith
    -- Case split on which of `f₁, f₂, f₃` attains `δ`
    have hcases : δ = v + w - D ∨ δ = D + v - w ∨ δ = D + w - v := by
      dsimp only [δ]
      rcases le_total (v + w - D) (min (D + v - w) (D + w - v)) with h | h
      · exact Or.inl (min_eq_left h)
      · rw [min_eq_right h]
        rcases le_total (D + v - w) (D + w - v) with h' | h'
        · exact Or.inr (Or.inl (min_eq_left h'))
        · exact Or.inr (Or.inr (min_eq_right h'))
    rcases hcases with hδ | hδ | hδ
    · rw [← hδ]
      rcases le_total w v with hwv | hvw
      · have hf0 : v + w + D ≤ 4 * v := by linarith
        have hmul : (v + w + D) * (D + v - w) * (D + w - v) ≤ (4 * v) * (2 * D) * (2 * w) :=
          mul_le_mul (mul_le_mul hf0 hf2_D h2.le (by positivity)) hf3_w h3.le (by positivity)
        calc (v + w + D) * δ * (D + v - w) * (D + w - v)
            = ((v + w + D) * (D + v - w) * (D + w - v)) * δ := by ring
          _ ≤ ((4 * v) * (2 * D) * (2 * w)) * δ := mul_le_mul_of_nonneg_right hmul hδ0.le
          _ = 16 * D * v * w * δ := by ring
      · have hf0 : v + w + D ≤ 4 * w := by linarith
        have hmul : (v + w + D) * (D + v - w) * (D + w - v) ≤ (4 * w) * (2 * v) * (2 * D) :=
          mul_le_mul (mul_le_mul hf0 hf2_v h2.le (by positivity)) hf3_D h3.le (by positivity)
        calc (v + w + D) * δ * (D + v - w) * (D + w - v)
            = ((v + w + D) * (D + v - w) * (D + w - v)) * δ := by ring
          _ ≤ ((4 * w) * (2 * v) * (2 * D)) * δ := mul_le_mul_of_nonneg_right hmul hδ0.le
          _ = 16 * D * v * w * δ := by ring
    · rw [← hδ]
      rcases le_total D w with hDw | hwD
      · have hf0 : v + w + D ≤ 4 * w := by linarith
        have hmul : (v + w + D) * (v + w - D) * (D + w - v) ≤ (4 * w) * (2 * v) * (2 * D) :=
          mul_le_mul (mul_le_mul hf0 hf1_v h1.le (by positivity)) hf3_D h3.le (by positivity)
        calc (v + w + D) * (v + w - D) * δ * (D + w - v)
            = ((v + w + D) * (v + w - D) * (D + w - v)) * δ := by ring
          _ ≤ ((4 * w) * (2 * v) * (2 * D)) * δ := mul_le_mul_of_nonneg_right hmul hδ0.le
          _ = 16 * D * v * w * δ := by ring
      · rcases le_total v D with hvD | hDv
        · have hf0 : v + w + D ≤ 4 * D := by linarith
          have hmul : (v + w + D) * (v + w - D) * (D + w - v) ≤ (4 * D) * (2 * v) * (2 * w) :=
            mul_le_mul (mul_le_mul hf0 hf1_v h1.le (by positivity)) hf3_w h3.le (by positivity)
          calc (v + w + D) * (v + w - D) * δ * (D + w - v)
              = ((v + w + D) * (v + w - D) * (D + w - v)) * δ := by ring
            _ ≤ ((4 * D) * (2 * v) * (2 * w)) * δ := mul_le_mul_of_nonneg_right hmul hδ0.le
            _ = 16 * D * v * w * δ := by ring
        · have hf0 : v + w + D ≤ 4 * v := by linarith
          have hmul : (v + w + D) * (v + w - D) * (D + w - v) ≤ (4 * v) * (2 * w) * (2 * D) :=
            mul_le_mul (mul_le_mul hf0 hf1_w h1.le (by positivity)) hf3_D h3.le (by positivity)
          calc (v + w + D) * (v + w - D) * δ * (D + w - v)
              = ((v + w + D) * (v + w - D) * (D + w - v)) * δ := by ring
            _ ≤ ((4 * v) * (2 * w) * (2 * D)) * δ := mul_le_mul_of_nonneg_right hmul hδ0.le
            _ = 16 * D * v * w * δ := by ring
    · rw [← hδ]
      rcases le_total D v with hDv | hvD
      · have hf0 : v + w + D ≤ 4 * v := by linarith
        have hmul : (v + w + D) * (v + w - D) * (D + v - w) ≤ (4 * v) * (2 * w) * (2 * D) :=
          mul_le_mul (mul_le_mul hf0 hf1_w h1.le (by positivity)) hf2_D h2.le (by positivity)
        calc (v + w + D) * (v + w - D) * (D + v - w) * δ
            = ((v + w + D) * (v + w - D) * (D + v - w)) * δ := by ring
          _ ≤ ((4 * v) * (2 * w) * (2 * D)) * δ := mul_le_mul_of_nonneg_right hmul hδ0.le
          _ = 16 * D * v * w * δ := by ring
      · rcases le_total w D with hwD | hDw
        · have hf0 : v + w + D ≤ 4 * D := by linarith
          have hmul : (v + w + D) * (v + w - D) * (D + v - w) ≤ (4 * D) * (2 * w) * (2 * v) :=
            mul_le_mul (mul_le_mul hf0 hf1_w h1.le (by positivity)) hf2_v h2.le (by positivity)
          calc (v + w + D) * (v + w - D) * (D + v - w) * δ
              = ((v + w + D) * (v + w - D) * (D + v - w)) * δ := by ring
            _ ≤ ((4 * D) * (2 * w) * (2 * v)) * δ := mul_le_mul_of_nonneg_right hmul hδ0.le
            _ = 16 * D * v * w * δ := by ring
        · have hf0 : v + w + D ≤ 4 * w := by linarith
          have hmul : (v + w + D) * (v + w - D) * (D + v - w) ≤ (4 * w) * (2 * v) * (2 * D) :=
            mul_le_mul (mul_le_mul hf0 hf1_v h1.le (by positivity)) hf2_D h2.le (by positivity)
          calc (v + w + D) * (v + w - D) * (D + v - w) * δ
              = ((v + w + D) * (v + w - D) * (D + v - w)) * δ := by ring
            _ ≤ ((4 * w) * (2 * v) * (2 * D)) * δ := mul_le_mul_of_nonneg_right hmul hδ0.le
            _ = 16 * D * v * w * δ := by ring
  refine ⟨heq, hδ0, hδv, hδw, hδD, ?_⟩
  rw [heq]
  calc (v + w + D) * (v + w - D) * (D + v - w) * (D + w - v) / (4 * D ^ 2)
      ≤ 16 * D * v * w * δ / (4 * D ^ 2) := div_le_div_of_nonneg_right hprod (by positivity)
    _ = 4 * (v * w / D) * δ := by field_simp [hD.ne']; ring

/-- Falling factorial constant for `k`-th derivative of `(c + σ * v)^α` (`|σ| = 1`). -/
private def rpowDerivC (α : ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => (|α| + k) * rpowDerivC α k

private lemma rpowDerivC_nonneg (α : ℝ) (k : ℕ) : 0 ≤ rpowDerivC α k := by
  induction k with
  | zero => simp [rpowDerivC]
  | succ k ih => simp only [rpowDerivC]; positivity

/-- `k`-th derivative of `(c + σ * v) ^ α` where `|σ| = 1` and `c + σ * v > 0`. -/
private lemma linear_rpow_iteratedDeriv (α c σ : ℝ) (hσ : |σ| = 1) :
    ∀ k : ℕ, ∃ a : ℝ, |a| ≤ rpowDerivC α k ∧
      ∀ v : ℝ, 0 < c + σ * v →
        iteratedDeriv k (fun y : ℝ => (c + σ * y) ^ α) v = a * (c + σ * v) ^ (α - k) := by
  intro k
  induction k with
  | zero =>
    exact ⟨1, by simp [rpowDerivC], fun v _ => by simp⟩
  | succ k ih =>
    rcases ih with ⟨a, ha, hval⟩
    refine ⟨a * ((α - k) * σ), ?_, fun v hv => ?_⟩
    · simp only [rpowDerivC, abs_mul, hσ, mul_one]
      have h1 : |α - k| ≤ |α| + k := by
        calc |α - k| ≤ |α| + |(k : ℝ)| := abs_sub α (k : ℝ)
          _ = |α| + k := by rw [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k)]
      calc |a| * |α - k| ≤ rpowDerivC α k * (|α| + k) := mul_le_mul ha h1 (abs_nonneg _) (rpowDerivC_nonneg α k)
        _ = (|α| + k) * rpowDerivC α k := mul_comm _ _
    · rw [iteratedDeriv_succ]
      have hopen : IsOpen {y : ℝ | 0 < c + σ * y} :=
        isOpen_lt continuous_const (continuous_const.add (continuous_const.mul continuous_id))
      have hev : iteratedDeriv k (fun y : ℝ => (c + σ * y) ^ α) =ᶠ[𝓝 v]
          fun y : ℝ => a * (c + σ * y) ^ (α - k) :=
        Filter.eventually_of_mem (hopen.mem_nhds hv) (fun y hy => hval y hy)
      rw [hev.deriv_eq]
      have hd1 : HasDerivAt (fun y : ℝ => c + σ * y) σ v := by
        simpa using (hasDerivAt_id v |>.const_mul σ).const_add c
      have hd2 : HasDerivAt (fun y : ℝ => (c + σ * y) ^ (α - k))
          ((α - k) * (c + σ * v) ^ (α - k - 1) * σ) v := by
        simpa [Function.comp_def] using (Real.hasDerivAt_rpow_const (Or.inl hv.ne')).comp v hd1
      have hd3 := hd2.const_mul a
      rw [hd3.deriv]
      push_cast
      have he : α - ((k : ℝ) + 1) = α - k - 1 := by ring
      rw [he]; ring

/-- Leibniz bound for the `k`-th derivative of a product of real/complex functions on an open set. -/
private lemma norm_iteratedDeriv_mul_le_local {E : Type*} [NormedRing E] [NormedAlgebra ℝ E]
    {f g : ℝ → E} {s : Set ℝ} (hs : IsOpen s) {v : ℝ} (hv : v ∈ s) (k : ℕ)
    (hf : ContDiffOn ℝ (∞ : WithTop ℕ∞) f s) (hg : ContDiffOn ℝ (∞ : WithTop ℕ∞) g s) :
    ‖iteratedDeriv k (fun y => f y * g y) v‖ ≤
      ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * ‖iteratedDeriv i f v‖ * ‖iteratedDeriv (k - i) g v‖ := by
  have heq : ∀ (h : ℝ → E) (n : ℕ), ‖iteratedDeriv n h v‖ = ‖iteratedFDerivWithin ℝ n h s v‖ := fun h n => by
    rw [iteratedFDerivWithin_of_isOpen n hs hv, norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  rw [heq]
  have hleib := norm_iteratedFDerivWithin_mul_le (𝕜 := ℝ) (n := k) hf hg hs.uniqueDiffOn hv
    (WithTop.coe_le_coe.mpr le_top)
  simpa only [heq] using hleib

/-- Derivative bound for a product of two smooth functions obeying `(C_i * δ₀^{-k})` bounds. -/
private lemma mul_deriv_scale_bound {E : Type*} [NormedRing E] [NormedAlgebra ℝ E]
    {f g : ℝ → E} {s : Set ℝ} (hs : IsOpen s) {v δ₀ : ℝ} (hv : v ∈ s) (hδ₀ : 0 < δ₀)
    (hf : ContDiffOn ℝ (∞ : WithTop ℕ∞) f s) (hg : ContDiffOn ℝ (∞ : WithTop ℕ∞) g s)
    {Bf Bg : ℝ} (hBf : 0 ≤ Bf) (hBg : 0 ≤ Bg) {Cf Cg : ℕ → ℝ} (hCf : ∀ k, 0 ≤ Cf k) (hCg : ∀ k, 0 ≤ Cg k)
    (hf_bd : ∀ k, ‖iteratedDeriv k f v‖ ≤ Cf k * Bf * δ₀ ^ (-(k : ℝ)))
    (hg_bd : ∀ k, ‖iteratedDeriv k g v‖ ≤ Cg k * Bg * δ₀ ^ (-(k : ℝ))) (k : ℕ) :
    ‖iteratedDeriv k (fun y => f y * g y) v‖ ≤
      (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * Cf i * Cg (k - i)) * (Bf * Bg) * δ₀ ^ (-(k : ℝ)) := by
  refine (norm_iteratedDeriv_mul_le_local hs hv k hf hg).trans ?_
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum (fun i hi => ?_)
  have hi_le : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hpow : δ₀ ^ (-(i : ℝ)) * δ₀ ^ (-((k - i : ℕ) : ℝ)) = δ₀ ^ (-(k : ℝ)) := by
    rw [← Real.rpow_add hδ₀]
    congr 1
    rw [Nat.cast_sub hi_le]; ring
  calc (k.choose i : ℝ) * ‖iteratedDeriv i f v‖ * ‖iteratedDeriv (k - i) g v‖
      ≤ (k.choose i : ℝ) * (Cf i * Bf * δ₀ ^ (-(i : ℝ))) * (Cg (k - i) * Bg * δ₀ ^ (-((k - i : ℕ) : ℝ))) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (hf_bd i) (Nat.cast_nonneg _)) (hg_bd (k - i))
          (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (mul_nonneg (hCf i) hBf) (Real.rpow_nonneg hδ₀.le _)))
    _ = ((k.choose i : ℝ) * Cf i * Cg (k - i)) * (Bf * Bg) * (δ₀ ^ (-(i : ℝ)) * δ₀ ^ (-((k - i : ℕ) : ℝ))) := by
        ring
    _ = _ := by rw [hpow]

/-- Product of 4 linear real powers `(c₁+v)^α * (c₂+v)^α * (c₃+v)^α * (c₄-v)^α` has `k`-th derivative
bounded by `C(α, k) * g(v) * δ₀^{-k}` whenever all 4 linear factors are `≥ δ₀ > 0`. -/
private lemma prod4_rpow_deriv (α : ℝ) :
    ∃ C : ℕ → ℝ, (∀ k, 0 ≤ C k) ∧
      ∀ (c₁ c₂ c₃ c₄ δ₀ : ℝ) (s : Set ℝ), IsOpen s → 0 < δ₀ →
        (∀ y ∈ s, δ₀ ≤ c₁ + y ∧ δ₀ ≤ c₂ + y ∧ δ₀ ≤ c₃ + y ∧ δ₀ ≤ c₄ - y) →
        ∀ v ∈ s, ∀ k : ℕ,
          ‖iteratedDeriv k (fun y : ℝ =>
            (c₁ + y) ^ α * (c₂ + y) ^ α * (c₃ + y) ^ α * (c₄ - y) ^ α) v‖ ≤
          C k * ((c₁ + v) ^ α * (c₂ + v) ^ α * (c₃ + v) ^ α * (c₄ - v) ^ α) * δ₀ ^ (-(k : ℝ)) := by
  let C1 := rpowDerivC α
  let C2 : ℕ → ℝ := fun k => ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * C1 i * C1 (k - i)
  let C3 : ℕ → ℝ := fun k => ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * C2 i * C1 (k - i)
  let C4 : ℕ → ℝ := fun k => ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * C3 i * C1 (k - i)
  have hC1 : ∀ k, 0 ≤ C1 k := rpowDerivC_nonneg α
  have hC2 : ∀ k, 0 ≤ C2 k := fun k => Finset.sum_nonneg (fun i _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hC1 i)) (hC1 (k - i)))
  have hC3 : ∀ k, 0 ≤ C3 k := fun k => Finset.sum_nonneg (fun i _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hC2 i)) (hC1 (k - i)))
  have hC4 : ∀ k, 0 ≤ C4 k := fun k => Finset.sum_nonneg (fun i _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hC3 i)) (hC1 (k - i)))
  refine ⟨C4, hC4, fun c₁ c₂ c₃ c₄ δ₀ s hs hδ₀ hge v hv k => ?_⟩
  have hlin_bd : ∀ (c σ : ℝ), |σ| = 1 → (∀ y ∈ s, δ₀ ≤ c + σ * y) →
      ContDiffOn ℝ (∞ : WithTop ℕ∞) (fun y : ℝ => (c + σ * y) ^ α) s ∧
      ∀ n : ℕ, ‖iteratedDeriv n (fun y : ℝ => (c + σ * y) ^ α) v‖ ≤
        C1 n * (c + σ * v) ^ α * δ₀ ^ (-(n : ℝ)) := by
    intro c σ hσ hc
    refine ⟨?_, fun n => ?_⟩
    · intro y hy
      have hy0 : c + σ * y ≠ 0 := (lt_of_lt_of_le hδ₀ (hc y hy)).ne'
      have hlin : ContDiffWithinAt ℝ (∞ : WithTop ℕ∞) (fun u : ℝ => c + σ * u) s y :=
        contDiffWithinAt_const.add (contDiffWithinAt_const.mul contDiffWithinAt_id)
      exact hlin.rpow_const_of_ne hy0
    · obtain ⟨a, ha, hval⟩ := linear_rpow_iteratedDeriv α c σ hσ n
      have hv0 : 0 < c + σ * v := lt_of_lt_of_le hδ₀ (hc v hv)
      rw [hval v hv0, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hv0 _),
        Real.rpow_sub hv0, div_eq_mul_inv, ← Real.rpow_neg hv0.le]
      have hpow_le : (c + σ * v) ^ (-(n : ℝ)) ≤ δ₀ ^ (-(n : ℝ)) := by
        rw [Real.rpow_neg hv0.le, Real.rpow_neg hδ₀.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hδ₀ _) (Real.rpow_le_rpow hδ₀.le (hc v hv) (Nat.cast_nonneg _))
      calc |a| * ((c + σ * v) ^ α * (c + σ * v) ^ (-(n : ℝ)))
          = |a| * (c + σ * v) ^ α * (c + σ * v) ^ (-(n : ℝ)) := by ring
        _ ≤ C1 n * (c + σ * v) ^ α * δ₀ ^ (-(n : ℝ)) :=
            mul_le_mul (mul_le_mul_of_nonneg_right ha (Real.rpow_nonneg hv0.le _)) hpow_le
              (Real.rpow_nonneg hv0.le _) (mul_nonneg (hC1 n) (Real.rpow_nonneg hv0.le _))
  have h1 := hlin_bd c₁ 1 (by norm_num) (fun y hy => by simpa using (hge y hy).1)
  have h2 := hlin_bd c₂ 1 (by norm_num) (fun y hy => by simpa using (hge y hy).2.1)
  have h3 := hlin_bd c₃ 1 (by norm_num) (fun y hy => by simpa using (hge y hy).2.2.1)
  have h4 := hlin_bd c₄ (-1) (by norm_num) (fun y hy => by simpa [sub_eq_add_neg] using (hge y hy).2.2.2)
  simp only [one_mul, neg_one_mul, ← sub_eq_add_neg] at h1 h2 h3 h4
  have hp1 : 0 ≤ (c₁ + v) ^ α := Real.rpow_nonneg (lt_of_lt_of_le hδ₀ (hge v hv).1).le _
  have hp2 : 0 ≤ (c₂ + v) ^ α := Real.rpow_nonneg (lt_of_lt_of_le hδ₀ (hge v hv).2.1).le _
  have hp3 : 0 ≤ (c₃ + v) ^ α := Real.rpow_nonneg (lt_of_lt_of_le hδ₀ (hge v hv).2.2.1).le _
  have hp4 : 0 ≤ (c₄ - v) ^ α := Real.rpow_nonneg (lt_of_lt_of_le hδ₀ (hge v hv).2.2.2).le _
  have h12 : ∀ n, ‖iteratedDeriv n (fun y => (c₁ + y) ^ α * (c₂ + y) ^ α) v‖ ≤
      C2 n * ((c₁ + v) ^ α * (c₂ + v) ^ α) * δ₀ ^ (-(n : ℝ)) :=
    fun n => mul_deriv_scale_bound hs hv hδ₀ h1.1 h2.1 hp1 hp2 hC1 hC1 h1.2 h2.2 n
  have h123 : ∀ n, ‖iteratedDeriv n (fun y => (c₁ + y) ^ α * (c₂ + y) ^ α * (c₃ + y) ^ α) v‖ ≤
      C3 n * ((c₁ + v) ^ α * (c₂ + v) ^ α * (c₃ + v) ^ α) * δ₀ ^ (-(n : ℝ)) :=
    fun n => mul_deriv_scale_bound hs hv hδ₀ (h1.1.mul h2.1) h3.1 (mul_nonneg hp1 hp2) hp3 hC2 hC1 h12 h3.2 n
  exact mul_deriv_scale_bound hs hv hδ₀ ((h1.1.mul h2.1).mul h3.1) h4.1
    (mul_nonneg (mul_nonneg hp1 hp2) hp3) hp4 hC3 hC1 h123 h4.2 k

set_option maxHeartbeats 800000 in
/-- Core derivative bound for the cut-off bipolar amplitude `f(v)` in Lemma 4.2. -/
private lemma bipolar_core_deriv_bound (m : ℕ) (hm : 3 ≤ m) (J : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (D₀ r ρ H w D M : ℝ) (θ : Metric.sphere (0 : Space m) 1)
        (g₁ g₂ : Space (m + 1) → ℂ),
        1 < D₀ → 1 ≤ r → 1 ≤ ρ → 10 < H → 1 ≤ D → 1 ≤ M →
        |w - ρ| ≤ H / 4 → H ≤ r → H ≤ ρ → H ≤ D₀ →
        min (r + ρ - D₀) (min (D₀ + r - ρ) (D₀ + ρ - r)) ≤ H →
        (∀ y ∈ Set.Ioo (r - H / 3) (r + H / 3),
          H / 3 ≤ y + w - D₀ ∧ H / 3 ≤ D₀ + y - w ∧ H / 3 ≤ D₀ + w - y) →
        ContDiff ℝ (∞ : WithTop ℕ∞) g₁ → ContDiff ℝ (∞ : WithTop ℕ∞) g₂ →
        (∀ j ≤ J, ∀ u : Space (m + 1), ‖iteratedFDeriv ℝ j g₁ u‖ ≤ M * D ^ j) →
        (∀ j ≤ J, ∀ u : Space (m + 1), ‖iteratedFDeriv ℝ j g₂ u‖ ≤ M * D ^ j) →
        let η : ContDiffBump (0 : ℝ) := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩
        let x₁ (v : ℝ) : ℝ := (v ^ 2 - w ^ 2 + D₀ ^ 2) / (2 * D₀)
        let h (v : ℝ) : ℝ := Real.sqrt (v ^ 2 - x₁ v ^ 2)
        let u₁ (v : ℝ) : Space (m + 1) := consSpaceHD m (x₁ v / v, (h v / v) • (θ : Space m))
        let u₂ (v : ℝ) : Space (m + 1) := consSpaceHD m ((x₁ v - D₀) / w, (h v / w) • (θ : Space m))
        let f (v : ℝ) : ℂ :=
          if v ∈ Set.Ioo (r - H / 3) (r + H / 3) then
            ((η ((v - r) / H) : ℝ) : ℂ) *
              ((((v * w / D₀) * h v ^ (m - 2) : ℝ) : ℂ) *
                (g₁ (u₁ v) * starRingEnd ℂ (g₂ (u₂ v))))
          else 0
        ContDiff ℝ (∞ : WithTop ℕ∞) f ∧ HasCompactSupport f ∧
          (∀ v : ℝ, ‖iteratedDeriv J f v‖ ≤
            C * M ^ 2 * D ^ (2 * J) *
              (r * ρ / D₀) ^ (((m : ℝ)) / 2) * H ^ (((m : ℝ) - 2) / 2 - J)) := by
  let η : ContDiffBump (0 : ℝ) := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩
  -- Uniform `C^k` bounds for `η`
  have hη_bd : ∀ k : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℝ, ‖iteratedDeriv k (fun y : ℝ => (η y : ℝ)) t‖ ≤ B := by
    intro k
    have hcont : Continuous (fun t : ℝ => ‖iteratedDeriv k (fun y : ℝ => (η y : ℝ)) t‖) := by
      have hcd : ContDiff ℝ (∞ : WithTop ℕ∞) (iteratedDeriv k (fun y : ℝ => (η y : ℝ))) :=
        contDiff_infty_iteratedDeriv η.contDiff k
      exact hcd.continuous.norm
    have hsupp : HasCompactSupport (fun t : ℝ => ‖iteratedDeriv k (fun y : ℝ => (η y : ℝ)) t‖) := by
      have hs : HasCompactSupport (iteratedDeriv k (fun y : ℝ => (η y : ℝ))) := by
        clear hcont
        induction k with
        | zero => simpa using η.hasCompactSupport
        | succ n ihn => rw [iteratedDeriv_succ]; exact HasCompactSupport.deriv ihn
      exact hs.norm
    obtain ⟨B, hB⟩ := hcont.bounded_above_of_compact_support hsupp
    refine ⟨max 0 B, le_max_left _ _, fun t => ?_⟩
    have ht := hB t
    rw [Real.norm_of_nonneg (norm_nonneg _)] at ht
    exact ht.trans (le_max_right _ _)
  choose Bη hBη0 hBη using hη_bd
  obtain ⟨Cp_m, hCp_m0, hCp_m⟩ := prod4_rpow_deriv (((m : ℝ) - 2) / 2)
  obtain ⟨Cp_h, hCp_h0, hCp_h⟩ := prod4_rpow_deriv (1 / 2 : ℝ)
  -- Constants for `u₁`, `u₂`, `g₁ ∘ u₁`, `g₂ ∘ u₂`, `hpow`, and `f`
  let C_u1 : ℕ → ℝ := fun k =>
    (1 + 2 * rpowDerivC (-1) k) + ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * Cp_h i * rpowDerivC (-1) (k - i)
  let C_u2 : ℕ → ℝ := fun k => 2 + Cp_h k
  let C_u1_max : ℝ := 1 + ∑ k ∈ Finset.range (J + 1), C_u1 k
  let C_u2_max : ℝ := 1 + ∑ k ∈ Finset.range (J + 1), C_u2 k
  let C_g1 : ℕ → ℝ := fun k => (k.factorial : ℝ) * C_u1_max ^ k
  let C_g2 : ℕ → ℝ := fun k => (k.factorial : ℝ) * C_u2_max ^ k
  let C_gg : ℕ → ℝ := fun k => ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * C_g1 i * C_g2 (k - i)
  let C_v : ℕ → ℝ := fun k => 1
  let C_w : ℕ → ℝ := fun k => ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * C_v i * Cp_m (k - i)
  let C_A : ℕ → ℝ := fun k => ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * C_w i * C_gg (k - i)
  let C_f : ℝ := ∑ i ∈ Finset.range (J + 1), (J.choose i : ℝ) * (Bη i * (3 : ℝ) ^ i) * C_A (J - i)
  have hC_pos : 0 < (C_f + 1) * (8 : ℝ) ^ m * 3 ^ J := by
    have hC_u10 : ∀ k, 0 ≤ C_u1 k := fun k => add_nonneg
      (add_nonneg zero_le_one (mul_nonneg (by norm_num) (rpowDerivC_nonneg (-1) k)))
      (Finset.sum_nonneg (fun i _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hCp_h0 i)) (rpowDerivC_nonneg (-1) _)))
    have hC_u20 : ∀ k, 0 ≤ C_u2 k := fun k => add_nonneg (by norm_num) (hCp_h0 k)
    have hC_u1m : 1 ≤ C_u1_max := by dsimp only [C_u1_max]; linarith [Finset.sum_nonneg (fun k (_ : k ∈ Finset.range (J + 1)) => hC_u10 k)]
    have hC_u2m : 1 ≤ C_u2_max := by dsimp only [C_u2_max]; linarith [Finset.sum_nonneg (fun k (_ : k ∈ Finset.range (J + 1)) => hC_u20 k)]
    have hCf0 : 0 ≤ C_f := Finset.sum_nonneg (fun i _ => by
      have h1 : 0 ≤ C_A (J - i) := Finset.sum_nonneg (fun a _ => by
        have h2 : 0 ≤ C_w a := Finset.sum_nonneg (fun b _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (by positivity)) (hCp_m0 _))
        have h3 : 0 ≤ C_gg (J - i - a) := Finset.sum_nonneg (fun b _ => by
          have := hC_u1m; have := hC_u2m; positivity)
        positivity)
      have := hBη0 i; positivity)
    positivity
  refine ⟨(C_f + 1) * (8 : ℝ) ^ m * 3 ^ J, hC_pos, ?_⟩
  intro D₀ r ρ H w D M θ g₁ g₂ hD₀ hr hρ hH hD hM hwρ hHr hHρ hHD₀ hHmin htri hg₁ hg₂ hg₁_bd hg₂_bd
  dsimp only
  have hD₀_pos : 0 < D₀ := by linarith
  have hH_pos : 0 < H := by linarith
  set s := Set.Ioo (r - H / 3) (r + H / 3)
  have hs_open : IsOpen s := isOpen_Ioo
  set δ₀ := H / 3
  have hδ₀ : 0 < δ₀ := by dsimp only [δ₀]; linarith
  have hδ₀1 : 1 ≤ δ₀ := by dsimp only [δ₀]; linarith
  have hw_pos : 0 < w := by
    have := (abs_le.mp hwρ).1; linarith
  have hw_le_2ρ : w ≤ 2 * ρ := by
    have := (abs_le.mp hwρ).2; linarith
  have hθ1 : ‖(θ : Space m)‖ = 1 := mem_sphere_zero_iff_norm.mp θ.2
  -- Smoothness on `s` of the bipolar pieces
  have htri_all : ∀ y ∈ s, δ₀ ≤ w + D₀ + y ∧ δ₀ ≤ w - D₀ + y ∧ δ₀ ≤ D₀ - w + y ∧ δ₀ ≤ D₀ + w - y := by
    intro y hy
    have h1 := htri y hy
    have hδw : δ₀ ≤ w := by linarith [h1.1, h1.2.2]
    have hδD : δ₀ ≤ D₀ := by linarith [h1.2.1, h1.2.2]
    have hδy : δ₀ ≤ y := by linarith [h1.1, h1.2.1]
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hpos_v : ∀ y ∈ s, δ₀ ≤ y := fun y hy => by have := htri y hy; linarith
  have hpos_w : δ₀ ≤ w := by
    have hrmem : r ∈ s := ⟨by linarith, by linarith⟩
    have := htri r hrmem; linarith
  have hpos_D : δ₀ ≤ D₀ := by
    have hrmem : r ∈ s := ⟨by linarith, by linarith⟩
    have := htri r hrmem; linarith
  let x₁ (v : ℝ) : ℝ := (v ^ 2 - w ^ 2 + D₀ ^ 2) / (2 * D₀)
  let h (v : ℝ) : ℝ := Real.sqrt (v ^ 2 - x₁ v ^ 2)
  let u₁ (v : ℝ) : Space (m + 1) := consSpaceHD m (x₁ v / v, (h v / v) • (θ : Space m))
  let u₂ (v : ℝ) : Space (m + 1) := consSpaceHD m ((x₁ v - D₀) / w, (h v / w) • (θ : Space m))
  let f (v : ℝ) : ℂ :=
    if v ∈ s then
      ((η ((v - r) / H) : ℝ) : ℂ) *
        ((((v * w / D₀) * h v ^ (m - 2) : ℝ) : ℂ) *
          (g₁ (u₁ v) * starRingEnd ℂ (g₂ (u₂ v))))
    else 0
  -- Rewrite `h v` and `h v ^ (m - 2)` on `s` as products of 4 linear real powers
  have hh_eq : ∀ y ∈ s, h y = (2 * D₀)⁻¹ *
      ((w + D₀ + y) ^ (1 / 2 : ℝ) * (w - D₀ + y) ^ (1 / 2 : ℝ) *
        (D₀ - w + y) ^ (1 / 2 : ℝ) * (D₀ + w - y) ^ (1 / 2 : ℝ)) := by
    intro y hy
    have ht := htri y hy
    have hq := (bipolar_h_sq_eq_and_le (v := y) (w := w) (D := D₀) (by linarith)
      (by linarith [ht.1]) (by linarith [ht.2.1]) (by linarith [ht.2.2])).1
    dsimp only [h, x₁]
    rw [hq, Real.sqrt_eq_rpow]
    have h1 : 0 ≤ w + D₀ + y := by linarith [(htri_all y hy).1]
    have h2 : 0 ≤ w - D₀ + y := by linarith [(htri_all y hy).2.1]
    have h3 : 0 ≤ D₀ - w + y := by linarith [(htri_all y hy).2.2.1]
    have h4 : 0 ≤ D₀ + w - y := by linarith [(htri_all y hy).2.2.2]
    have heq : (y + w + D₀) * (y + w - D₀) * (D₀ + y - w) * (D₀ + w - y) / (4 * D₀ ^ 2) =
        ((w + D₀ + y) * (w - D₀ + y) * (D₀ - w + y) * (D₀ + w - y)) / (2 * D₀) ^ 2 := by ring
    rw [heq, Real.div_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) h4, Real.mul_rpow (by positivity) h3, Real.mul_rpow h1 h2,
      ← Real.rpow_natCast (2 * D₀) 2, ← Real.rpow_mul (by linarith),
      show ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one, div_eq_inv_mul]
  have hhm_eq : ∀ y ∈ s, h y ^ (m - 2) = (2 * D₀) ^ (-((m - 2 : ℕ) : ℝ)) *
      ((w + D₀ + y) ^ (((m : ℝ) - 2) / 2) * (w - D₀ + y) ^ (((m : ℝ) - 2) / 2) *
        (D₀ - w + y) ^ (((m : ℝ) - 2) / 2) * (D₀ + w - y) ^ (((m : ℝ) - 2) / 2)) := by
    intro y hy
    rw [hh_eq y hy, mul_pow, mul_pow, mul_pow, mul_pow, inv_pow,
      ← Real.rpow_natCast (2 * D₀) (m - 2), ← Real.rpow_neg (by linarith : (0 : ℝ) ≤ 2 * D₀)]
    congr 1
    have h1 : 0 ≤ w + D₀ + y := by linarith [(htri_all y hy).1]
    have h2 : 0 ≤ w - D₀ + y := by linarith [(htri_all y hy).2.1]
    have h3 : 0 ≤ D₀ - w + y := by linarith [(htri_all y hy).2.2.1]
    have h4 : 0 ≤ D₀ + w - y := by linarith [(htri_all y hy).2.2.2]
    have hrp : ∀ a : ℝ, 0 ≤ a → (a ^ (1 / 2 : ℝ)) ^ (m - 2) = a ^ (((m : ℝ) - 2) / 2) := by
      intro a ha
      rw [← Real.rpow_natCast _ (m - 2), ← Real.rpow_mul ha, Nat.cast_sub (by omega)]
      congr 1; push_cast; ring
    rw [hrp _ h1, hrp _ h2, hrp _ h3, hrp _ h4]
  -- Smoothness of `h`, `h^(m-2)`, `u₁`, `u₂`, and `f`
  have hlin_cd : ∀ (c σ α : ℝ), (∀ y ∈ s, δ₀ ≤ c + σ * y) →
      ContDiffOn ℝ (∞ : WithTop ℕ∞) (fun y : ℝ => (c + σ * y) ^ α) s := by
    intro c σ α hc y hy
    have hne : c + σ * y ≠ 0 := (lt_of_lt_of_le hδ₀ (hc y hy)).ne'
    exact (contDiffWithinAt_const.add (contDiffWithinAt_const.mul contDiffWithinAt_id)).rpow_const_of_ne hne
  have hh_cd : ContDiffOn ℝ (∞ : WithTop ℕ∞) h s := by
    have h1 := hlin_cd (w + D₀) 1 (1 / 2) (fun y hy => by simpa using (htri_all y hy).1)
    have h2 := hlin_cd (w - D₀) 1 (1 / 2) (fun y hy => by simpa using (htri_all y hy).2.1)
    have h3 := hlin_cd (D₀ - w) 1 (1 / 2) (fun y hy => by simpa using (htri_all y hy).2.2.1)
    have h4 := hlin_cd (D₀ + w) (-1) (1 / 2) (fun y hy => by simpa [sub_eq_add_neg] using (htri_all y hy).2.2.2)
    refine ((contDiffOn_const (c := (2 * D₀)⁻¹)).mul (((h1.mul h2).mul h3).mul h4)).congr (fun y hy => ?_)
    rw [hh_eq y hy]; congr 1; simp [sub_eq_add_neg]
  have hx1_cd : ContDiffOn ℝ (∞ : WithTop ℕ∞) x₁ s :=
    (((contDiffOn_id.pow 2).sub contDiffOn_const).add contDiffOn_const).div_const (2 * D₀)
  let hcons_lm : ℝ × Space m →ₗ[ℝ] Space (m + 1) :=
    { toFun := consSpaceHD m
      map_add' := fun p q => by ext i; refine Fin.cases (by simp [consSpaceHD]) (fun j => by simp [consSpaceHD]) i
      map_smul' := fun c p => by ext i; refine Fin.cases (by simp [consSpaceHD]) (fun j => by simp [consSpaceHD]) i }
  let hcons_clm : ℝ × Space m →L[ℝ] Space (m + 1) := LinearMap.toContinuousLinearMap hcons_lm
  have hu1_cd : ContDiffOn ℝ (∞ : WithTop ℕ∞) u₁ s := by
    have hv_ne : ∀ y ∈ s, y ≠ 0 := fun y hy => (lt_of_lt_of_le hδ₀ (hpos_v y hy)).ne'
    have hu1_eq : u₁ = fun v => hcons_clm (x₁ v / v, (h v / v) • (θ : Space m)) := by funext v; rfl
    rw [hu1_eq]
    exact hcons_clm.contDiff.comp_contDiffOn
      ((hx1_cd.div contDiffOn_id hv_ne).prodMk ((hh_cd.div contDiffOn_id hv_ne).smul contDiffOn_const))
  have hu2_cd : ContDiffOn ℝ (∞ : WithTop ℕ∞) u₂ s := by
    have hu2_eq : u₂ = fun v => hcons_clm ((x₁ v - D₀) / w, (h v / w) • (θ : Space m)) := by funext v; rfl
    rw [hu2_eq]
    exact hcons_clm.contDiff.comp_contDiffOn
      (((hx1_cd.sub contDiffOn_const).div_const w).prodMk ((hh_cd.div_const w).smul contDiffOn_const))
  have hη_scale_cd : ContDiff ℝ (∞ : WithTop ℕ∞) (fun y : ℝ => (η ((y - r) / H) : ℝ)) :=
    η.contDiff.comp ((contDiff_id.sub contDiff_const).div_const H)
  have hη_zero_out : ∀ y : ℝ, H / 4 ≤ |y - r| → η ((y - r) / H) = 0 := by
    intro y hy
    refine η.zero_of_le_dist ?_
    dsimp only [η]
    rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos (by linarith : 0 < H)]
    exact (le_div_iff₀ (by linarith : 0 < H)).mpr (by linarith)
  have hf_zero_out : ∀ y : ℝ, H / 4 ≤ |y - r| → f y = 0 := by
    intro y hy
    dsimp only [f]
    split_ifs
    · rw [hη_zero_out y hy]; simp
    · rfl
  -- Smoothness and compact support of `f`
  have hf_cd : ContDiff ℝ (∞ : WithTop ℕ∞) f := by
    rw [contDiff_iff_contDiffAt]
    intro v
    by_cases hv : v ∈ s
    · have hev : f =ᶠ[𝓝 v] fun y =>
          ((η ((y - r) / H) : ℝ) : ℂ) *
            ((((y * w / D₀) * h y ^ (m - 2) : ℝ) : ℂ) *
              (g₁ (u₁ y) * starRingEnd ℂ (g₂ (u₂ y)))) :=
        Filter.eventually_of_mem (hs_open.mem_nhds hv) (fun y hy => by dsimp only [f]; rw [if_pos hy])
      have hcd_on : ContDiffOn ℝ (∞ : WithTop ℕ∞) (fun y =>
          ((η ((y - r) / H) : ℝ) : ℂ) *
            ((((y * w / D₀) * h y ^ (m - 2) : ℝ) : ℂ) *
              (g₁ (u₁ y) * starRingEnd ℂ (g₂ (u₂ y))))) s := by
        have h1 : ContDiffOn ℝ (∞ : WithTop ℕ∞) (fun y : ℝ => ((η ((y - r) / H) : ℝ) : ℂ)) s :=
          Complex.ofRealCLM.contDiff.comp_contDiffOn (hη_scale_cd.contDiffOn (s := s))
        have h2 : ContDiffOn ℝ (∞ : WithTop ℕ∞) (fun y : ℝ => (((y * w / D₀) * h y ^ (m - 2) : ℝ) : ℂ)) s :=
          Complex.ofRealCLM.contDiff.comp_contDiffOn
            (((contDiffOn_id.mul (contDiffOn_const (c := w))).div_const D₀).mul (hh_cd.pow (m - 2)))
        have h3 := hg₁.comp_contDiffOn hu1_cd
        have h4 := Complex.conjCLE.contDiff.comp_contDiffOn (hg₂.comp_contDiffOn hu2_cd)
        exact h1.mul (h2.mul (h3.mul h4))
      exact (hcd_on.contDiffAt (hs_open.mem_nhds hv)).congr_of_eventuallyEq hev
    · have hgt : H / 4 < |v - r| := by
        simp only [s, Set.mem_Ioo] at hv
        rcases lt_or_ge (r - H / 3) v with h1 | h1
        · have h2 : r + H / 3 ≤ v := not_lt.mp (fun hc => hv ⟨h1, hc⟩)
          rw [abs_of_nonneg (by linarith)]; linarith
        · rw [abs_of_nonpos (by linarith)]; linarith
      have hopen : IsOpen {y : ℝ | H / 4 < |y - r|} :=
        isOpen_lt continuous_const (continuous_abs.comp (continuous_id.sub continuous_const))
      have hev : f =ᶠ[𝓝 v] fun _ => (0 : ℂ) :=
        Filter.eventually_of_mem (hopen.mem_nhds hgt) (fun y hy => hf_zero_out y hy.le)
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have hf_supp : HasCompactSupport f := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := r - H / 4) (b := r + H / 4)) (fun y hy => ?_)
    by_contra hnot
    apply hy
    refine hf_zero_out y ?_
    rw [Set.mem_Icc] at hnot
    by_cases h1 : r - H / 4 ≤ y
    · have h2 : r + H / 4 < y := not_le.mp (fun hc => hnot ⟨h1, hc⟩)
      rw [abs_of_nonneg (by linarith)]; linarith
    · rw [abs_of_neg (by linarith)]; linarith
  refine ⟨hf_cd, hf_supp, fun v => ?_⟩
  -- Outside `Icc (r - H / 4) (r + H / 4)`, `f` vanishes on a neighborhood so `iteratedDeriv J f v = 0`
  by_cases hv_core : |v - r| ≤ H / 4
  swap
  · have hgt : H / 4 < |v - r| := not_le.mp hv_core
    have hopen : IsOpen {y : ℝ | H / 4 < |y - r|} :=
      isOpen_lt continuous_const (continuous_abs.comp (continuous_id.sub continuous_const))
    have hev : f =ᶠ[𝓝 v] fun _ => (0 : ℂ) :=
      Filter.eventually_of_mem (hopen.mem_nhds hgt) (fun y hy => hf_zero_out y hy.le)
    have h0 : iteratedDeriv J f v = 0 := by
      have h1 : iteratedDeriv J f =ᶠ[𝓝 v] iteratedDeriv J (fun _ : ℝ => (0 : ℂ)) :=
        hev.iteratedDeriv J
      rw [h1.eq_of_nhds]; simp
    rw [h0, norm_zero]
    positivity
  -- Inside `|v - r| ≤ H / 4`: `v ∈ s`, bound all 4 factors' derivatives up to order `J`
  have hv_s : v ∈ s := ⟨by linarith [(abs_le.mp hv_core).1], by linarith [(abs_le.mp hv_core).2]⟩
  have hv_le_2r : v ≤ 2 * r := by linarith [(abs_le.mp hv_core).2]
  have hv_pos : 0 < v := lt_of_lt_of_le hδ₀ (hpos_v v hv_s)
  -- Helper: `iteratedDeriv` on `s` agrees for functions equal on `s`
  have hcongr_s : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (a b : ℝ → E), (∀ y ∈ s, a y = b y) → ∀ k, iteratedDeriv k a v = iteratedDeriv k b v := by
    intro E _ _ a b hab k
    have hev : a =ᶠ[𝓝 v] b := Filter.eventually_of_mem (hs_open.mem_nhds hv_s) hab
    exact (hev.iteratedDeriv k).eq_of_nhds
  -- (A) `h` and `h^(m-2)` derivative bounds at `v`
  have hh_deriv : ∀ k, ‖iteratedDeriv k h v‖ ≤ Cp_h k * h v * δ₀ ^ (-(k : ℝ)) := by
    intro k
    rw [hcongr_s h _ hh_eq k, iteratedDeriv_const_mul_field]
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr (by linarith : 0 < 2 * D₀))]
    have h1 := hCp_h (w + D₀) (w - D₀) (D₀ - w) (D₀ + w) δ₀ s hs_open hδ₀ htri_all v hv_s k
    rw [Real.norm_eq_abs] at h1
    rw [hh_eq v hv_s]
    calc (2 * D₀)⁻¹ * |iteratedDeriv k _ v|
        ≤ (2 * D₀)⁻¹ * (Cp_h k * ((w + D₀ + v) ^ (1 / 2 : ℝ) * (w - D₀ + v) ^ (1 / 2 : ℝ) *
            (D₀ - w + v) ^ (1 / 2 : ℝ) * (D₀ + w - v) ^ (1 / 2 : ℝ)) * δ₀ ^ (-(k : ℝ))) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = _ := by ring
  have hhm_deriv : ∀ k, ‖iteratedDeriv k (fun y => h y ^ (m - 2)) v‖ ≤
      Cp_m k * h v ^ (m - 2) * δ₀ ^ (-(k : ℝ)) := by
    intro k
    rw [hcongr_s (fun y => h y ^ (m - 2)) _ hhm_eq k, iteratedDeriv_const_mul_field]
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos (by linarith : 0 < 2 * D₀) _)]
    have h1 := hCp_m (w + D₀) (w - D₀) (D₀ - w) (D₀ + w) δ₀ s hs_open hδ₀ htri_all v hv_s k
    rw [Real.norm_eq_abs] at h1
    rw [hhm_eq v hv_s]
    calc (2 * D₀) ^ (-((m - 2 : ℕ) : ℝ)) * |iteratedDeriv k _ v|
        ≤ (2 * D₀) ^ (-((m - 2 : ℕ) : ℝ)) * (Cp_m k *
            ((w + D₀ + v) ^ (((m : ℝ) - 2) / 2) * (w - D₀ + v) ^ (((m : ℝ) - 2) / 2) *
              (D₀ - w + v) ^ (((m : ℝ) - 2) / 2) * (D₀ + w - v) ^ (((m : ℝ) - 2) / 2)) *
            δ₀ ^ (-(k : ℝ))) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = _ := by ring
  -- (B) `u₁` and `u₂` derivative bounds for `1 ≤ k ≤ J`
  have hv_inv_deriv : ∀ k, ‖iteratedDeriv k (fun y : ℝ => y⁻¹) v‖ ≤
      rpowDerivC (-1) k * v⁻¹ * δ₀ ^ (-(k : ℝ)) := by
    intro k
    have heq : ∀ y ∈ s, y⁻¹ = (0 + 1 * y) ^ (-1 : ℝ) := fun y hy => by
      rw [zero_add, one_mul, Real.rpow_neg_one]
    rw [hcongr_s (fun y => y⁻¹) _ heq k]
    obtain ⟨a, ha, hval⟩ := linear_rpow_iteratedDeriv (-1) 0 1 (by norm_num) k
    have hv0' : 0 < 0 + 1 * v := by linarith
    rw [hval v hv0', zero_add, one_mul, Real.norm_eq_abs, abs_mul,
      abs_of_pos (Real.rpow_pos_of_pos hv_pos _), Real.rpow_sub hv_pos,
      Real.rpow_neg_one, div_eq_mul_inv, ← Real.rpow_neg hv_pos.le]
    have hpow_le : v ^ (-(k : ℝ)) ≤ δ₀ ^ (-(k : ℝ)) := by
      rw [Real.rpow_neg hv_pos.le, Real.rpow_neg hδ₀.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hδ₀ _) (Real.rpow_le_rpow hδ₀.le (hpos_v v hv_s) (Nat.cast_nonneg _))
    calc |a| * (v⁻¹ * v ^ (-(k : ℝ))) = |a| * v⁻¹ * v ^ (-(k : ℝ)) := by ring
      _ ≤ rpowDerivC (-1) k * v⁻¹ * δ₀ ^ (-(k : ℝ)) :=
          mul_le_mul (mul_le_mul_of_nonneg_right ha (by positivity)) hpow_le
            (by positivity) (mul_nonneg (rpowDerivC_nonneg (-1) k) (by positivity))
  have hh_le_v : h v ≤ v := by
    dsimp only [h]; exact (Real.sqrt_le_left hv_pos.le).mpr (by nlinarith [sq_nonneg (x₁ v)])
  have hh_le_w : h v ≤ w := by
    dsimp only [h]
    refine (Real.sqrt_le_left hw_pos.le).mpr ?_
    have heq : v ^ 2 - x₁ v ^ 2 = w ^ 2 - (x₁ v - D₀) ^ 2 := by
      dsimp only [x₁]; field_simp [show D₀ ≠ 0 by linarith]; ring
    rw [heq]; nlinarith [sq_nonneg (x₁ v - D₀)]
  have hu1_deriv : ∀ k, 1 ≤ k → ‖iteratedDeriv k u₁ v‖ ≤ C_u1 k * δ₀ ^ (-(k : ℝ)) := by
    intro k hk
    -- Decompose `u₁ y = (x₁ y / y) • e₀ + (h y / y) • consSpaceHD m (0, θ)`
    let e₀ : Space (m + 1) := consSpaceHD m (1, 0)
    let eθ : Space (m + 1) := consSpaceHD m (0, (θ : Space m))
    have he₀ : ‖e₀‖ = 1 := by
      have hsq : ‖e₀‖ ^ 2 = 1 ^ 2 := by rw [consSpaceHD_norm_sq]; simp
      exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq
    have heθ : ‖eθ‖ = 1 := by
      have hsq : ‖eθ‖ ^ 2 = 1 ^ 2 := by rw [consSpaceHD_norm_sq, hθ1]; simp
      exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq
    have hu1_eq : ∀ y : ℝ, u₁ y = (x₁ y / y) • e₀ + (h y / y) • eθ := by
      intro y; ext i; refine Fin.cases (by simp [u₁, e₀, eθ, consSpaceHD]) (fun j => by simp [u₁, e₀, eθ, consSpaceHD]) i
    have h1_cd : ContDiffOn ℝ (∞ : WithTop ℕ∞) (fun y => x₁ y / y) s :=
      hx1_cd.div contDiffOn_id (fun y hy => (lt_of_lt_of_le hδ₀ (hpos_v y hy)).ne')
    have h2_cd : ContDiffOn ℝ (∞ : WithTop ℕ∞) (fun y => h y / y) s :=
      hh_cd.div contDiffOn_id (fun y hy => (lt_of_lt_of_le hδ₀ (hpos_v y hy)).ne')
    have hadd : iteratedDeriv k u₁ v =
        (iteratedDeriv k (fun y => x₁ y / y) v) • e₀ + (iteratedDeriv k (fun y => h y / y) v) • eθ := by
      have h1 : iteratedDeriv k u₁ v = iteratedDeriv k (fun y => (x₁ y / y) • e₀ + (h y / y) • eθ) v := by
        congr 1; exact funext hu1_eq
      rw [h1]
      have hd1 : ContDiffAt ℝ k (fun y => (x₁ y / y) • e₀) v :=
        ((h1_cd.smul contDiffOn_const).contDiffAt (hs_open.mem_nhds hv_s)).of_le (WithTop.coe_le_coe.mpr le_top)
      have hd2 : ContDiffAt ℝ k (fun y => (h y / y) • eθ) v :=
        ((h2_cd.smul contDiffOn_const).contDiffAt (hs_open.mem_nhds hv_s)).of_le (WithTop.coe_le_coe.mpr le_top)
      rw [iteratedDeriv_fun_add hd1 hd2,
        iteratedDeriv_smul_const ((h1_cd.contDiffAt (hs_open.mem_nhds hv_s)).of_le (WithTop.coe_le_coe.mpr le_top)),
        iteratedDeriv_smul_const ((h2_cd.contDiffAt (hs_open.mem_nhds hv_s)).of_le (WithTop.coe_le_coe.mpr le_top))]
    rw [hadd]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, he₀, heθ, mul_one, mul_one]
    -- Bound `‖iteratedDeriv k (x₁ / y) v‖ ≤ (1 + 2 * rpowDerivC (-1) k) * δ₀^{-k}`
    have hx1_div : ‖iteratedDeriv k (fun y => x₁ y / y) v‖ ≤ (1 + 2 * rpowDerivC (-1) k) * δ₀ ^ (-(k : ℝ)) := by
      have hdecomp : ∀ y ∈ s, x₁ y / y = (2 * D₀)⁻¹ * y + ((D₀ ^ 2 - w ^ 2) / (2 * D₀)) * y⁻¹ := by
        intro y hy
        have hy0 : y ≠ 0 := (lt_of_lt_of_le hδ₀ (hpos_v y hy)).ne'
        dsimp only [x₁]; field_simp [hy0, show D₀ ≠ 0 by linarith]; ring
      rw [hcongr_s _ _ hdecomp k]
      have hcdA : ContDiffAt ℝ k (fun y : ℝ => (2 * D₀)⁻¹ * y) v :=
        (contDiff_const.mul contDiff_id).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)
      have hcdB : ContDiffAt ℝ k (fun y : ℝ => ((D₀ ^ 2 - w ^ 2) / (2 * D₀)) * y⁻¹) v :=
        ((contDiffOn_const.mul (contDiffOn_id.inv (fun y hy => (lt_of_lt_of_le hδ₀ (hpos_v y hy)).ne'))).contDiffAt
          (hs_open.mem_nhds hv_s)).of_le (WithTop.coe_le_coe.mpr le_top)
      rw [iteratedDeriv_fun_add hcdA hcdB, iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field]
      refine (norm_add_le _ _).trans ?_
      have hlin : ‖(2 * D₀)⁻¹ * iteratedDeriv k id v‖ ≤ 1 * δ₀ ^ (-(k : ℝ)) := by
        cases k with
        | zero => omega
        | succ k' =>
          cases k' with
          | zero =>
            rw [iteratedDeriv_one, deriv_id, mul_one, Real.norm_eq_abs,
              abs_of_pos (inv_pos.mpr (by linarith : 0 < 2 * D₀)), Nat.cast_one, Real.rpow_neg_one, one_mul]
            exact inv_anti₀ hδ₀ (by linarith)
          | succ k'' =>
            have h0 : iteratedDeriv (k'' + 2) (id : ℝ → ℝ) v = 0 := by
              have hd2 : deriv (deriv (id : ℝ → ℝ)) = (0 : ℝ → ℝ) := by
                funext y; simp
              rw [iteratedDeriv_succ', iteratedDeriv_succ', hd2, iteratedDeriv_const_zero]
            rw [h0, mul_zero, norm_zero]; positivity
      have hB : ‖((D₀ ^ 2 - w ^ 2) / (2 * D₀)) * iteratedDeriv k (fun y : ℝ => y⁻¹) v‖ ≤
          2 * rpowDerivC (-1) k * δ₀ ^ (-(k : ℝ)) := by
        have hx1_le : |x₁ v| ≤ v := by
          have hsq : x₁ v ^ 2 ≤ v ^ 2 := by
            have ht := htri v hv_s
            have := (bipolar_h_sq_eq_and_le (v := v) (w := w) (D := D₀) hD₀_pos
              (by linarith [ht.1]) (by linarith [ht.2.1]) (by linarith [ht.2.2])).1
            have ht1 : 0 ≤ v + w - D₀ := by linarith [ht.1]
            have ht2 : 0 ≤ D₀ + v - w := by linarith [ht.2.1]
            have ht3 : 0 ≤ D₀ + w - v := by linarith [ht.2.2]
            have ht0 : 0 ≤ v + w + D₀ := by linarith
            have hnn : 0 ≤ (v + w + D₀) * (v + w - D₀) * (D₀ + v - w) * (D₀ + w - v) / (4 * D₀ ^ 2) := by
              positivity
            linarith
          exact (sq_le_sq₀ (abs_nonneg _) hv_pos.le).mp (by rwa [sq_abs])
        have hcoeff : |(D₀ ^ 2 - w ^ 2) / (2 * D₀)| ≤ v + v ^ 2 / (2 * D₀) := by
          have heq : (D₀ ^ 2 - w ^ 2) / (2 * D₀) = x₁ v - v ^ 2 / (2 * D₀) := by
            dsimp only [x₁]; field_simp [show D₀ ≠ 0 by linarith]; ring
          rw [heq]
          calc |x₁ v - v ^ 2 / (2 * D₀)| ≤ |x₁ v| + |v ^ 2 / (2 * D₀)| := abs_sub _ _
            _ = |x₁ v| + v ^ 2 / (2 * D₀) := by rw [abs_of_pos (div_pos (pow_pos hv_pos 2) (by linarith))]
            _ ≤ v + v ^ 2 / (2 * D₀) := by linarith
        have hinv_k : ‖iteratedDeriv k (fun y : ℝ => y⁻¹) v‖ ≤ rpowDerivC (-1) k * v ^ (-1 - (k : ℝ)) := by
          have heq : ∀ y ∈ s, y⁻¹ = (0 + 1 * y) ^ (-1 : ℝ) := fun y _ => by rw [zero_add, one_mul, Real.rpow_neg_one]
          rw [hcongr_s (fun y => y⁻¹) _ heq k]
          obtain ⟨a, ha, hval⟩ := linear_rpow_iteratedDeriv (-1) 0 1 (by norm_num) k
          rw [hval v (by linarith : 0 < 0 + 1 * v), zero_add, one_mul, Real.norm_eq_abs, abs_mul,
            abs_of_pos (Real.rpow_pos_of_pos hv_pos _)]
          exact mul_le_mul_of_nonneg_right ha (Real.rpow_nonneg hv_pos.le _)
        have hcomb : (v + v ^ 2 / (2 * D₀)) * v ^ (-1 - (k : ℝ)) ≤ 2 * δ₀ ^ (-(k : ℝ)) := by
          have hv1 : v * v ^ (-1 - (k : ℝ)) = v ^ (-(k : ℝ)) := by
            conv_lhs => lhs; rw [← Real.rpow_one v]
            rw [← Real.rpow_add hv_pos]; congr 1; ring
          have hv2 : v ^ 2 / (2 * D₀) * v ^ (-1 - (k : ℝ)) = (2 * D₀)⁻¹ * v ^ (1 - (k : ℝ)) := by
            rw [div_eq_mul_inv, mul_comm (v ^ 2), mul_assoc, ← Real.rpow_two, ← Real.rpow_add hv_pos]
            congr 2; ring
          rw [add_mul, hv1, hv2]
          have hp1 : v ^ (-(k : ℝ)) ≤ δ₀ ^ (-(k : ℝ)) := by
            rw [Real.rpow_neg hv_pos.le, Real.rpow_neg hδ₀.le]
            exact inv_anti₀ (Real.rpow_pos_of_pos hδ₀ _) (Real.rpow_le_rpow hδ₀.le (hpos_v v hv_s) (Nat.cast_nonneg _))
          have hp2 : (2 * D₀)⁻¹ * v ^ (1 - (k : ℝ)) ≤ δ₀ ^ (-(k : ℝ)) := by
            have hk1 : 0 ≤ (k : ℝ) - 1 := by
              have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
              linarith
            have hDinv : (2 * D₀)⁻¹ ≤ δ₀ ^ (-1 : ℝ) := by
              rw [Real.rpow_neg_one]; exact inv_anti₀ hδ₀ (by linarith)
            have hv1k : v ^ (1 - (k : ℝ)) ≤ δ₀ ^ (1 - (k : ℝ)) := by
              rw [show (1 : ℝ) - k = -((k : ℝ) - 1) by ring, Real.rpow_neg hv_pos.le, Real.rpow_neg hδ₀.le]
              exact inv_anti₀ (Real.rpow_pos_of_pos hδ₀ _) (Real.rpow_le_rpow hδ₀.le (hpos_v v hv_s) hk1)
            calc (2 * D₀)⁻¹ * v ^ (1 - (k : ℝ))
                ≤ δ₀ ^ (-1 : ℝ) * δ₀ ^ (1 - (k : ℝ)) :=
                  mul_le_mul hDinv hv1k (Real.rpow_nonneg hv_pos.le _) (Real.rpow_nonneg hδ₀.le _)
              _ = δ₀ ^ (-(k : ℝ)) := by rw [← Real.rpow_add hδ₀]; congr 1; ring
          linarith
        rw [norm_mul, Real.norm_eq_abs]
        calc |(D₀ ^ 2 - w ^ 2) / (2 * D₀)| * ‖iteratedDeriv k (fun y : ℝ => y⁻¹) v‖
            ≤ (v + v ^ 2 / (2 * D₀)) * (rpowDerivC (-1) k * v ^ (-1 - (k : ℝ))) :=
              mul_le_mul hcoeff hinv_k (norm_nonneg _) (by positivity)
          _ = rpowDerivC (-1) k * ((v + v ^ 2 / (2 * D₀)) * v ^ (-1 - (k : ℝ))) := by ring
          _ ≤ rpowDerivC (-1) k * (2 * δ₀ ^ (-(k : ℝ))) :=
              mul_le_mul_of_nonneg_left hcomb (rpowDerivC_nonneg (-1) k)
          _ = 2 * rpowDerivC (-1) k * δ₀ ^ (-(k : ℝ)) := by ring
      calc ‖(2 * D₀)⁻¹ * iteratedDeriv k id v‖ + ‖((D₀ ^ 2 - w ^ 2) / (2 * D₀)) * iteratedDeriv k (fun y : ℝ => y⁻¹) v‖
          ≤ 1 * δ₀ ^ (-(k : ℝ)) + 2 * rpowDerivC (-1) k * δ₀ ^ (-(k : ℝ)) := add_le_add hlin hB
        _ = (1 + 2 * rpowDerivC (-1) k) * δ₀ ^ (-(k : ℝ)) := by ring
    -- Bound `‖iteratedDeriv k (h / y) v‖` by `mul_deriv_scale_bound`
    have hh_div : ‖iteratedDeriv k (fun y => h y / y) v‖ ≤
        (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * Cp_h i * rpowDerivC (-1) (k - i)) * δ₀ ^ (-(k : ℝ)) := by
      have hcd_inv : ContDiffOn ℝ (∞ : WithTop ℕ∞) (fun y : ℝ => y⁻¹) s :=
        contDiffOn_id.inv (fun y hy => (lt_of_lt_of_le hδ₀ (hpos_v y hy)).ne')
      have hm := mul_deriv_scale_bound hs_open hv_s hδ₀ hh_cd hcd_inv (Real.sqrt_nonneg _)
        (inv_nonneg.mpr hv_pos.le) hCp_h0 (rpowDerivC_nonneg (-1)) hh_deriv hv_inv_deriv k
      have heq : (fun y => h y / y) = fun y => h y * y⁻¹ := funext (fun y => div_eq_mul_inv _ _)
      rw [heq]
      refine hm.trans ?_
      have hhv1 : h v * v⁻¹ ≤ 1 := by rw [← div_eq_mul_inv]; exact (div_le_one hv_pos).mpr hh_le_v
      have hsum0 : 0 ≤ ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * Cp_h i * rpowDerivC (-1) (k - i) :=
        Finset.sum_nonneg (fun i _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hCp_h0 i)) (rpowDerivC_nonneg (-1) _))
      calc _ ≤ (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * Cp_h i * rpowDerivC (-1) (k - i)) * 1 * δ₀ ^ (-(k : ℝ)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hhv1 hsum0) (by positivity)
        _ = _ := by ring
    calc ‖iteratedDeriv k (fun y => x₁ y / y) v‖ + ‖iteratedDeriv k (fun y => h y / y) v‖
        ≤ (1 + 2 * rpowDerivC (-1) k) * δ₀ ^ (-(k : ℝ)) +
            (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * Cp_h i * rpowDerivC (-1) (k - i)) * δ₀ ^ (-(k : ℝ)) :=
          add_le_add hx1_div hh_div
      _ = C_u1 k * δ₀ ^ (-(k : ℝ)) := by dsimp only [C_u1]; ring
  -- Derivative bound for `u₂`
  have hu2_deriv : ∀ k, 1 ≤ k → ‖iteratedDeriv k u₂ v‖ ≤ C_u2 k * δ₀ ^ (-(k : ℝ)) := by
    intro k hk
    let e₀ : Space (m + 1) := consSpaceHD m (1, 0)
    let eθ : Space (m + 1) := consSpaceHD m (0, (θ : Space m))
    have he₀ : ‖e₀‖ = 1 := by
      have hsq : ‖e₀‖ ^ 2 = 1 ^ 2 := by rw [consSpaceHD_norm_sq]; simp
      exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq
    have heθ : ‖eθ‖ = 1 := by
      have hsq : ‖eθ‖ ^ 2 = 1 ^ 2 := by rw [consSpaceHD_norm_sq, hθ1]; simp
      exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq
    have hu2_eq : ∀ y : ℝ, u₂ y = ((x₁ y - D₀) / w) • e₀ + (h y / w) • eθ := by
      intro y; ext i; refine Fin.cases (by simp [u₂, e₀, eθ, consSpaceHD]) (fun j => by simp [u₂, e₀, eθ, consSpaceHD]) i
    have h1_cd : ContDiffOn ℝ (∞ : WithTop ℕ∞) (fun y => (x₁ y - D₀) / w) s :=
      (hx1_cd.sub contDiffOn_const).div_const w
    have h2_cd : ContDiffOn ℝ (∞ : WithTop ℕ∞) (fun y => h y / w) s := hh_cd.div_const w
    have hadd : iteratedDeriv k u₂ v =
        (iteratedDeriv k (fun y => (x₁ y - D₀) / w) v) • e₀ + (iteratedDeriv k (fun y => h y / w) v) • eθ := by
      have h1 : iteratedDeriv k u₂ v = iteratedDeriv k (fun y => ((x₁ y - D₀) / w) • e₀ + (h y / w) • eθ) v := by
        congr 1; exact funext hu2_eq
      rw [h1]
      have hd1 : ContDiffAt ℝ k (fun y => ((x₁ y - D₀) / w) • e₀) v :=
        ((h1_cd.smul contDiffOn_const).contDiffAt (hs_open.mem_nhds hv_s)).of_le (WithTop.coe_le_coe.mpr le_top)
      have hd2 : ContDiffAt ℝ k (fun y => (h y / w) • eθ) v :=
        ((h2_cd.smul contDiffOn_const).contDiffAt (hs_open.mem_nhds hv_s)).of_le (WithTop.coe_le_coe.mpr le_top)
      rw [iteratedDeriv_fun_add hd1 hd2,
        iteratedDeriv_smul_const ((h1_cd.contDiffAt (hs_open.mem_nhds hv_s)).of_le (WithTop.coe_le_coe.mpr le_top)),
        iteratedDeriv_smul_const ((h2_cd.contDiffAt (hs_open.mem_nhds hv_s)).of_le (WithTop.coe_le_coe.mpr le_top))]
    rw [hadd]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, he₀, heθ, mul_one, mul_one]
    have hx2_bd : ‖iteratedDeriv k (fun y => (x₁ y - D₀) / w) v‖ ≤ 2 * δ₀ ^ (-(k : ℝ)) := by
      have hquad : (fun y : ℝ => (x₁ y - D₀) / w) = fun y => (2 * D₀ * w)⁻¹ * y ^ 2 - (w ^ 2 + D₀ ^ 2) / (2 * D₀ * w) := by
        funext y; dsimp only [x₁]; field_simp [show D₀ ≠ 0 by linarith, hw_pos.ne']; ring
      rw [hquad]
      cases k with
      | zero => omega
      | succ k' =>
        cases k' with
        | zero =>
          rw [iteratedDeriv_one]
          have hd : HasDerivAt (fun y : ℝ => (2 * D₀ * w)⁻¹ * y ^ 2 - (w ^ 2 + D₀ ^ 2) / (2 * D₀ * w))
              ((2 * D₀ * w)⁻¹ * (2 * v)) v := by
            simpa using ((hasDerivAt_pow 2 v).const_mul (2 * D₀ * w)⁻¹).sub_const ((w ^ 2 + D₀ ^ 2) / (2 * D₀ * w))
          rw [hd.deriv, Real.norm_eq_abs, abs_of_pos (by positivity), Nat.cast_one, Real.rpow_neg_one]
          have hv_le : v ≤ D₀ + w := by linarith [(htri v hv_s).2.2]
          calc (2 * D₀ * w)⁻¹ * (2 * v) = v / (D₀ * w) := by field_simp [show D₀ ≠ 0 by linarith, hw_pos.ne']
            _ ≤ (D₀ + w) / (D₀ * w) := div_le_div_of_nonneg_right hv_le (by positivity)
            _ = w⁻¹ + D₀⁻¹ := by field_simp [show D₀ ≠ 0 by linarith, hw_pos.ne']
            _ ≤ δ₀⁻¹ + δ₀⁻¹ := add_le_add (inv_anti₀ hδ₀ hpos_w) (inv_anti₀ hδ₀ hpos_D)
            _ = 2 * δ₀⁻¹ := by ring
        | succ k'' =>
          cases k'' with
          | zero =>
            have hd1 : deriv (fun y : ℝ => (2 * D₀ * w)⁻¹ * y ^ 2 - (w ^ 2 + D₀ ^ 2) / (2 * D₀ * w)) =
                fun y => (D₀ * w)⁻¹ * y := by
              funext y
              have hd : HasDerivAt (fun z : ℝ => (2 * D₀ * w)⁻¹ * z ^ 2 - (w ^ 2 + D₀ ^ 2) / (2 * D₀ * w))
                  ((2 * D₀ * w)⁻¹ * (2 * y)) y := by
                simpa using ((hasDerivAt_pow 2 y).const_mul (2 * D₀ * w)⁻¹).sub_const ((w ^ 2 + D₀ ^ 2) / (2 * D₀ * w))
              rw [hd.deriv]; field_simp [show D₀ ≠ 0 by linarith, hw_pos.ne']
            rw [iteratedDeriv_succ', iteratedDeriv_one, hd1]
            have hd2 : HasDerivAt (fun y : ℝ => (D₀ * w)⁻¹ * y) (D₀ * w)⁻¹ v := by
              simpa using (hasDerivAt_id v).const_mul (D₀ * w)⁻¹
            rw [hd2.deriv, Real.norm_eq_abs, abs_of_pos (by positivity),
              show ((2 : ℕ) : ℝ) = 2 by norm_num, Real.rpow_neg hδ₀.le, Real.rpow_two]
            have h1 : (D₀ * w)⁻¹ ≤ (δ₀ ^ 2)⁻¹ :=
              inv_anti₀ (pow_pos hδ₀ 2) (by nlinarith)
            linarith [inv_nonneg.mpr (sq_nonneg δ₀)]
          | succ k''' =>
            have hd1 : deriv (fun y : ℝ => (2 * D₀ * w)⁻¹ * y ^ 2 - (w ^ 2 + D₀ ^ 2) / (2 * D₀ * w)) =
                fun y => (D₀ * w)⁻¹ * y := by
              funext y
              have hd : HasDerivAt (fun z : ℝ => (2 * D₀ * w)⁻¹ * z ^ 2 - (w ^ 2 + D₀ ^ 2) / (2 * D₀ * w))
                  ((2 * D₀ * w)⁻¹ * (2 * y)) y := by
                simpa using ((hasDerivAt_pow 2 y).const_mul (2 * D₀ * w)⁻¹).sub_const ((w ^ 2 + D₀ ^ 2) / (2 * D₀ * w))
              rw [hd.deriv]; field_simp [show D₀ ≠ 0 by linarith, hw_pos.ne']
            have hd2 : deriv (fun y : ℝ => (D₀ * w)⁻¹ * y) = fun _ => (D₀ * w)⁻¹ := by
              funext y; exact (by simpa using (hasDerivAt_id y).const_mul (D₀ * w)⁻¹ : HasDerivAt _ _ y).deriv
            have hd3 : deriv (fun _ : ℝ => (D₀ * w)⁻¹) = (0 : ℝ → ℝ) := by funext y; simp
            rw [iteratedDeriv_succ', iteratedDeriv_succ', iteratedDeriv_succ', hd1, hd2, hd3,
              iteratedDeriv_const_zero, norm_zero]
            positivity
    have hh2_bd : ‖iteratedDeriv k (fun y => h y / w) v‖ ≤ Cp_h k * δ₀ ^ (-(k : ℝ)) := by
      have heq : (fun y => h y / w) = fun y => w⁻¹ * h y := funext (fun y => by rw [div_eq_inv_mul])
      rw [heq, iteratedDeriv_const_mul_field, norm_mul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hw_pos)]
      calc w⁻¹ * ‖iteratedDeriv k h v‖ ≤ w⁻¹ * (Cp_h k * h v * δ₀ ^ (-(k : ℝ))) :=
            mul_le_mul_of_nonneg_left (hh_deriv k) (by positivity)
        _ = Cp_h k * (h v / w) * δ₀ ^ (-(k : ℝ)) := by ring
        _ ≤ Cp_h k * 1 * δ₀ ^ (-(k : ℝ)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ((div_le_one hw_pos).mpr hh_le_w) (hCp_h0 k)) (by positivity)
        _ = _ := by ring
    calc _ ≤ 2 * δ₀ ^ (-(k : ℝ)) + Cp_h k * δ₀ ^ (-(k : ℝ)) := add_le_add hx2_bd hh2_bd
      _ = C_u2 k * δ₀ ^ (-(k : ℝ)) := by dsimp only [C_u2]; ring
  -- (C) Composition bounds for `g₁ ∘ u₁` and `(conj ∘ g₂) ∘ u₂` via `norm_iteratedFDerivWithin_comp_le`
  have hg1_comp : ∀ k ≤ J, ‖iteratedDeriv k (fun y => g₁ (u₁ y)) v‖ ≤ C_g1 k * (M * D ^ J) * δ₀ ^ (-(k : ℝ)) := by
    intro k hkJ
    have heq : ‖iteratedDeriv k (fun y => g₁ (u₁ y)) v‖ = ‖iteratedFDerivWithin ℝ k (g₁ ∘ u₁) s v‖ := by
      rw [iteratedFDerivWithin_of_isOpen k hs_open hv_s, norm_iteratedFDeriv_eq_norm_iteratedDeriv]; rfl
    rw [heq]
    have hC_bd : ∀ i, i ≤ k → ‖iteratedFDerivWithin ℝ i g₁ Set.univ (u₁ v)‖ ≤ M * D ^ J := by
      intro i hik
      rw [iteratedFDerivWithin_univ]
      exact (hg₁_bd i (hik.trans hkJ) (u₁ v)).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hD (hik.trans hkJ)) (by linarith))
    have hD_bd : ∀ i, 1 ≤ i → i ≤ k → ‖iteratedFDerivWithin ℝ i u₁ s v‖ ≤ (C_u1_max * δ₀⁻¹) ^ i := by
      intro i hi1 hik
      rw [iteratedFDerivWithin_of_isOpen i hs_open hv_s, norm_iteratedFDeriv_eq_norm_iteratedDeriv]
      refine (hu1_deriv i hi1).trans ?_
      rw [mul_pow, inv_pow, ← Real.rpow_natCast δ₀ i, ← Real.rpow_neg hδ₀.le]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have hCu1_nn : ∀ n, 0 ≤ C_u1 n := fun n => add_nonneg
        (add_nonneg zero_le_one (mul_nonneg (by norm_num) (rpowDerivC_nonneg (-1) n)))
        (Finset.sum_nonneg (fun a _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hCp_h0 a)) (rpowDerivC_nonneg (-1) _)))
      have hle : C_u1 i ≤ C_u1_max := by
        dsimp only [C_u1_max]
        have hmem : i ∈ Finset.range (J + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le (hik.trans hkJ))
        have h1 := Finset.single_le_sum (fun n _ => hCu1_nn n) hmem
        linarith
      have hge1 : 1 ≤ C_u1_max := by
        dsimp only [C_u1_max]; linarith [Finset.sum_nonneg (fun n (_ : n ∈ Finset.range (J + 1)) => hCu1_nn n)]
      exact hle.trans (le_trans (pow_one C_u1_max).symm.le (pow_le_pow_right₀ hge1 hi1))
    have hcomp := norm_iteratedFDerivWithin_comp_le hg₁.contDiffOn hu1_cd
      (WithTop.coe_le_coe.mpr le_top) uniqueDiffOn_univ hs_open.uniqueDiffOn
      (Set.mapsTo_univ _ _) hv_s hC_bd hD_bd
    refine hcomp.trans (le_of_eq ?_)
    rw [mul_pow, inv_pow, ← Real.rpow_natCast δ₀ k, ← Real.rpow_neg hδ₀.le]; dsimp only [C_g1]; ring
  have hg2_comp : ∀ k ≤ J, ‖iteratedDeriv k (fun y => starRingEnd ℂ (g₂ (u₂ y))) v‖ ≤
      C_g2 k * (M * D ^ J) * δ₀ ^ (-(k : ℝ)) := by
    intro k hkJ
    let g₂c : Space (m + 1) → ℂ := fun u => starRingEnd ℂ (g₂ u)
    have hg2c_cd : ContDiff ℝ (∞ : WithTop ℕ∞) g₂c := Complex.conjCLE.contDiff.comp hg₂
    have heq : ‖iteratedDeriv k (fun y => starRingEnd ℂ (g₂ (u₂ y))) v‖ =
        ‖iteratedFDerivWithin ℝ k (g₂c ∘ u₂) s v‖ := by
      rw [iteratedFDerivWithin_of_isOpen k hs_open hv_s, norm_iteratedFDeriv_eq_norm_iteratedDeriv]; rfl
    rw [heq]
    have hC_bd : ∀ i, i ≤ k → ‖iteratedFDerivWithin ℝ i g₂c Set.univ (u₂ v)‖ ≤ M * D ^ J := by
      intro i hik
      rw [iteratedFDerivWithin_univ]
      have hconj : ‖iteratedFDeriv ℝ i g₂c (u₂ v)‖ = ‖iteratedFDeriv ℝ i g₂ (u₂ v)‖ :=
        Complex.conjLIE.norm_iteratedFDeriv_comp_left g₂ (u₂ v) i
      rw [hconj]
      exact (hg₂_bd i (hik.trans hkJ) (u₂ v)).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hD (hik.trans hkJ)) (by linarith))
    have hD_bd : ∀ i, 1 ≤ i → i ≤ k → ‖iteratedFDerivWithin ℝ i u₂ s v‖ ≤ (C_u2_max * δ₀⁻¹) ^ i := by
      intro i hi1 hik
      rw [iteratedFDerivWithin_of_isOpen i hs_open hv_s, norm_iteratedFDeriv_eq_norm_iteratedDeriv]
      refine (hu2_deriv i hi1).trans ?_
      rw [mul_pow, inv_pow, ← Real.rpow_natCast δ₀ i, ← Real.rpow_neg hδ₀.le]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have hCu2_nn : ∀ n, 0 ≤ C_u2 n := fun n => add_nonneg (by norm_num) (hCp_h0 n)
      have hle : C_u2 i ≤ C_u2_max := by
        dsimp only [C_u2_max]
        have hmem : i ∈ Finset.range (J + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le (hik.trans hkJ))
        linarith [Finset.single_le_sum (fun n _ => hCu2_nn n) hmem]
      have hge1 : 1 ≤ C_u2_max := by
        dsimp only [C_u2_max]; linarith [Finset.sum_nonneg (fun n (_ : n ∈ Finset.range (J + 1)) => hCu2_nn n)]
      exact hle.trans (le_trans (pow_one C_u2_max).symm.le (pow_le_pow_right₀ hge1 hi1))
    have hcomp := norm_iteratedFDerivWithin_comp_le hg2c_cd.contDiffOn hu2_cd
      (WithTop.coe_le_coe.mpr le_top) uniqueDiffOn_univ hs_open.uniqueDiffOn
      (Set.mapsTo_univ _ _) hv_s hC_bd hD_bd
    refine hcomp.trans (le_of_eq ?_)
    rw [mul_pow, inv_pow, ← Real.rpow_natCast δ₀ k, ← Real.rpow_neg hδ₀.le]; dsimp only [C_g2]; ring
  -- (D) Multiply all 4 factors at `v ∈ s`
  have hgg_bd : ∀ k ≤ J, ‖iteratedDeriv k (fun y => g₁ (u₁ y) * starRingEnd ℂ (g₂ (u₂ y))) v‖ ≤
      C_gg k * (M * D ^ J) ^ 2 * δ₀ ^ (-(k : ℝ)) := by
    intro k hkJ
    have hcd1 : ContDiffOn ℝ (∞ : WithTop ℕ∞) (fun y => g₁ (u₁ y)) s := hg₁.comp_contDiffOn hu1_cd
    have hcd2 : ContDiffOn ℝ (∞ : WithTop ℕ∞) (fun y => starRingEnd ℂ (g₂ (u₂ y))) s :=
      Complex.conjCLE.contDiff.comp_contDiffOn (hg₂.comp_contDiffOn hu2_cd)
    refine (norm_iteratedDeriv_mul_le_local hs_open hv_s k hcd1 hcd2).trans ?_
    dsimp only [C_gg]
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_le_sum (fun i hi => ?_)
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hpow : δ₀ ^ (-(i : ℝ)) * δ₀ ^ (-((k - i : ℕ) : ℝ)) = δ₀ ^ (-(k : ℝ)) := by
      rw [← Real.rpow_add hδ₀]; congr 1; rw [Nat.cast_sub hik]; ring
    have h1 := hg1_comp i (hik.trans hkJ)
    have h2 := hg2_comp (k - i) ((Nat.sub_le k i).trans hkJ)
    calc (k.choose i : ℝ) * ‖iteratedDeriv i (fun y => g₁ (u₁ y)) v‖ *
            ‖iteratedDeriv (k - i) (fun y => starRingEnd ℂ (g₂ (u₂ y))) v‖
        ≤ (k.choose i : ℝ) * (C_g1 i * (M * D ^ J) * δ₀ ^ (-(i : ℝ))) *
            (C_g2 (k - i) * (M * D ^ J) * δ₀ ^ (-((k - i : ℕ) : ℝ))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)) h2 (norm_nonneg _)
            (mul_nonneg (Nat.cast_nonneg _) (by
              have hC1 : 0 ≤ C_g1 i := by
                dsimp only [C_g1]; have hCu1_nn : ∀ n, 0 ≤ C_u1 n := fun n => add_nonneg
                  (add_nonneg zero_le_one (mul_nonneg (by norm_num) (rpowDerivC_nonneg (-1) n)))
                  (Finset.sum_nonneg (fun a _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hCp_h0 a)) (rpowDerivC_nonneg (-1) _)))
                have : 0 ≤ C_u1_max := by dsimp only [C_u1_max]; linarith [Finset.sum_nonneg (fun n (_ : n ∈ Finset.range (J + 1)) => hCu1_nn n)]
                positivity
              positivity))
      _ = ((k.choose i : ℝ) * C_g1 i * C_g2 (k - i)) * (M * D ^ J) ^ 2 *
            (δ₀ ^ (-(i : ℝ)) * δ₀ ^ (-((k - i : ℕ) : ℝ))) := by ring
      _ = _ := by rw [hpow]
  -- Helper: real-to-complex coercion commutes with `iteratedDeriv` on smooth functions on an open set
  have hofReal_iter : ∀ (n : ℕ) (U : Set ℝ) (g : ℝ → ℝ), IsOpen U → ContDiffOn ℝ (∞ : WithTop ℕ∞) g U →
      ∀ y ∈ U, iteratedDeriv n (fun z : ℝ => (g z : ℂ)) y = ((iteratedDeriv n g y : ℝ) : ℂ) := by
    intro n U g hUo hg
    induction n with
    | zero => intro y _; simp
    | succ n ih =>
      intro y hy
      rw [iteratedDeriv_succ, iteratedDeriv_succ]
      have hev : iteratedDeriv n (fun z : ℝ => (g z : ℂ)) =ᶠ[𝓝 y] fun z => ((iteratedDeriv n g z : ℝ) : ℂ) :=
        Filter.eventually_of_mem (hUo.mem_nhds hy) (fun z hz => ih z hz)
      rw [hev.deriv_eq]
      have hdg : DifferentiableAt ℝ (iteratedDeriv n g) y := by
        have hcd_n : ∀ m : ℕ, ContDiffOn ℝ (∞ : WithTop ℕ∞) (iteratedDeriv m g) U := by
          intro m
          induction m with
          | zero => simpa only [iteratedDeriv_zero] using hg
          | succ m ihm =>
            rw [iteratedDeriv_succ]
            exact ihm.deriv_of_isOpen hUo (m := (∞ : WithTop ℕ∞)) (by simp)
        exact ((hcd_n n).contDiffAt (hUo.mem_nhds hy)).differentiableAt (by simp)
      exact (hdg.hasDerivAt.ofReal_comp).deriv
  -- Weight `(y * w / D₀) * h y ^ (m - 2)` derivative bound
  have hw_deriv : ∀ k, ‖iteratedDeriv k (fun y : ℝ => (((y * w / D₀) * h y ^ (m - 2) : ℝ) : ℂ)) v‖ ≤
      C_w k * ((v * w / D₀) * h v ^ (m - 2)) * δ₀ ^ (-(k : ℝ)) := by
    intro k
    have hnorm : ‖iteratedDeriv k (fun y : ℝ => (((y * w / D₀) * h y ^ (m - 2) : ℝ) : ℂ)) v‖ =
        ‖iteratedDeriv k (fun y : ℝ => (y * w / D₀) * h y ^ (m - 2)) v‖ := by
      have hcd : ContDiffOn ℝ (∞ : WithTop ℕ∞) (fun y : ℝ => (y * w / D₀) * h y ^ (m - 2)) s :=
        ((contDiffOn_id.mul contDiffOn_const).div_const D₀).mul (hh_cd.pow (m - 2))
      rw [hofReal_iter k s _ hs_open hcd v hv_s, Complex.norm_real]
    rw [hnorm]
    have hlin : ∀ n, ‖iteratedDeriv n (fun y : ℝ => y * w / D₀) v‖ ≤ C_v n * (v * w / D₀) * δ₀ ^ (-(n : ℝ)) := by
      intro n
      dsimp only [C_v]; rw [one_mul]
      cases n with
      | zero => rw [iteratedDeriv_zero, Nat.cast_zero, neg_zero, Real.rpow_zero, mul_one, Real.norm_eq_abs, abs_of_pos (by positivity)]
      | succ n' =>
        cases n' with
        | zero =>
          rw [iteratedDeriv_one]
          have hd : HasDerivAt (fun y : ℝ => y * w / D₀) (w / D₀) v := by
            simpa using ((hasDerivAt_id v).mul_const w).div_const D₀
          rw [hd.deriv, Real.norm_eq_abs, abs_of_pos (by positivity), Nat.cast_one, Real.rpow_neg_one]
          have : 1 ≤ v * δ₀⁻¹ := by rw [← div_eq_mul_inv]; exact (one_le_div hδ₀).mpr (hpos_v v hv_s)
          calc w / D₀ = 1 * (w / D₀) := (one_mul _).symm
            _ ≤ (v * δ₀⁻¹) * (w / D₀) := mul_le_mul_of_nonneg_right this (by positivity)
            _ = v * w / D₀ * δ₀⁻¹ := by ring
        | succ n'' =>
          have hd1 : deriv (fun y : ℝ => y * w / D₀) = fun _ => w / D₀ := by
            funext y; exact (by simpa using ((hasDerivAt_id y).mul_const w).div_const D₀ : HasDerivAt _ _ y).deriv
          have hd2 : deriv (fun _ : ℝ => w / D₀) = (0 : ℝ → ℝ) := by funext y; simp
          rw [iteratedDeriv_succ', iteratedDeriv_succ', hd1, hd2, iteratedDeriv_const_zero, norm_zero]
          positivity
    exact mul_deriv_scale_bound hs_open hv_s hδ₀
      ((contDiffOn_id.mul contDiffOn_const).div_const D₀) (hh_cd.pow (m - 2))
      (by positivity) (pow_nonneg (Real.sqrt_nonneg _) _) (fun _ => zero_le_one) hCp_m0 hlin hhm_deriv k
  -- Combine weight and `g₁ * conj g₂`
  have hA_bd : ∀ k ≤ J,
      ‖iteratedDeriv k (fun y => ((((y * w / D₀) * h y ^ (m - 2) : ℝ) : ℂ) *
        (g₁ (u₁ y) * starRingEnd ℂ (g₂ (u₂ y))))) v‖ ≤
      C_A k * (((v * w / D₀) * h v ^ (m - 2)) * (M * D ^ J) ^ 2) * δ₀ ^ (-(k : ℝ)) := by
    intro k hkJ
    have hcdW : ContDiffOn ℝ (∞ : WithTop ℕ∞) (fun y : ℝ => (((y * w / D₀) * h y ^ (m - 2) : ℝ) : ℂ)) s :=
      Complex.ofRealCLM.contDiff.comp_contDiffOn
        (((contDiffOn_id.mul contDiffOn_const).div_const D₀).mul (hh_cd.pow (m - 2)))
    have hcdG : ContDiffOn ℝ (∞ : WithTop ℕ∞) (fun y => g₁ (u₁ y) * starRingEnd ℂ (g₂ (u₂ y))) s :=
      (hg₁.comp_contDiffOn hu1_cd).mul (Complex.conjCLE.contDiff.comp_contDiffOn (hg₂.comp_contDiffOn hu2_cd))
    refine (norm_iteratedDeriv_mul_le_local hs_open hv_s k hcdW hcdG).trans ?_
    dsimp only [C_A]; rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_le_sum (fun i hi => ?_)
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hpow : δ₀ ^ (-(i : ℝ)) * δ₀ ^ (-((k - i : ℕ) : ℝ)) = δ₀ ^ (-(k : ℝ)) := by
      rw [← Real.rpow_add hδ₀]; congr 1; rw [Nat.cast_sub hik]; ring
    have h1 := hw_deriv i
    have h2 := hgg_bd (k - i) ((Nat.sub_le k i).trans hkJ)
    calc (k.choose i : ℝ) * ‖iteratedDeriv i _ v‖ * ‖iteratedDeriv (k - i) _ v‖
        ≤ (k.choose i : ℝ) * (C_w i * ((v * w / D₀) * h v ^ (m - 2)) * δ₀ ^ (-(i : ℝ))) *
            (C_gg (k - i) * (M * D ^ J) ^ 2 * δ₀ ^ (-((k - i : ℕ) : ℝ))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)) h2 (norm_nonneg _)
            (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (mul_nonneg
              (Finset.sum_nonneg (fun b _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) zero_le_one) (hCp_m0 _)))
              (by positivity)) (by positivity)))
      _ = ((k.choose i : ℝ) * C_w i * C_gg (k - i)) *
            (((v * w / D₀) * h v ^ (m - 2)) * (M * D ^ J) ^ 2) *
            (δ₀ ^ (-(i : ℝ)) * δ₀ ^ (-((k - i : ℕ) : ℝ))) := by ring
      _ = _ := by rw [hpow]
  -- Bound cutoff `η ((y - r) / H)` derivatives by `Bη i * 3^i * δ₀^{-i}`
  have hη_deriv : ∀ i : ℕ, ‖iteratedDeriv i (fun y : ℝ => ((η ((y - r) / H) : ℝ) : ℂ)) v‖ ≤
      (Bη i * (3 : ℝ) ^ i) * δ₀ ^ (-(i : ℝ)) := by
    intro i
    have hnorm : ‖iteratedDeriv i (fun y : ℝ => ((η ((y - r) / H) : ℝ) : ℂ)) v‖ =
        ‖iteratedDeriv i (fun y : ℝ => (η ((y - r) / H) : ℝ)) v‖ := by
      rw [hofReal_iter i Set.univ _ isOpen_univ hη_scale_cd.contDiffOn v (Set.mem_univ v), Complex.norm_real]
    rw [hnorm]
    have hcomp_eq : (fun y : ℝ => (η ((y - r) / H) : ℝ)) = fun y => (η (H⁻¹ * (y - r)) : ℝ) := by
      funext y; rw [div_eq_inv_mul]
    rw [hcomp_eq]
    have hsub : iteratedDeriv i (fun y => (η (H⁻¹ * (y - r)) : ℝ)) v =
        iteratedDeriv i (fun y => (η (H⁻¹ * y) : ℝ)) (v - r) :=
      congrFun (iteratedDeriv_comp_sub_const i (fun y => (η (H⁻¹ * y) : ℝ)) r) v
    have hmul : iteratedDeriv i (fun y => (η (H⁻¹ * y) : ℝ)) (v - r) =
        (H⁻¹) ^ i * iteratedDeriv i (fun y => (η y : ℝ)) (H⁻¹ * (v - r)) := by
      simpa using congrFun (iteratedDeriv_comp_const_mul (η.contDiff.of_le (WithTop.coe_le_coe.mpr le_top)) H⁻¹) (v - r)
    rw [hsub, hmul, norm_mul, Real.norm_eq_abs, abs_of_pos (pow_pos (inv_pos.mpr (by linarith)) i)]
    calc (H⁻¹) ^ i * ‖iteratedDeriv i (fun y => (η y : ℝ)) (H⁻¹ * (v - r))‖
        ≤ (H⁻¹) ^ i * Bη i := mul_le_mul_of_nonneg_left (hBη i _) (by positivity)
      _ ≤ (Bη i * (3 : ℝ) ^ i) * δ₀ ^ (-(i : ℝ)) := by
          have hδ_eq : δ₀ ^ (-(i : ℝ)) = (3 : ℝ) ^ i * (H⁻¹) ^ i := by
            dsimp only [δ₀]
            rw [Real.rpow_neg hδ₀.le, Real.rpow_natCast, div_pow, inv_div, inv_pow, div_eq_mul_inv]
          rw [hδ_eq]
          have h1 : (1 : ℝ) ≤ (3 : ℝ) ^ i * (3 : ℝ) ^ i :=
            one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by norm_num))
          have h2 : 0 ≤ Bη i * (H⁻¹) ^ i := mul_nonneg (hBη0 i) (by positivity)
          calc (H⁻¹) ^ i * Bη i = 1 * (Bη i * (H⁻¹) ^ i) := by ring
            _ ≤ ((3 : ℝ) ^ i * (3 : ℝ) ^ i) * (Bη i * (H⁻¹) ^ i) := mul_le_mul_of_nonneg_right h1 h2
            _ = (Bη i * (3 : ℝ) ^ i) * ((3 : ℝ) ^ i * (H⁻¹) ^ i) := by ring
  -- Combine cutoff and `A` on `s`
  have hf_eq_s : ∀ y ∈ s, f y =
      ((η ((y - r) / H) : ℝ) : ℂ) *
        ((((y * w / D₀) * h y ^ (m - 2) : ℝ) : ℂ) * (g₁ (u₁ y) * starRingEnd ℂ (g₂ (u₂ y)))) :=
    fun y hy => by dsimp only [f]; rw [if_pos hy]
  rw [hcongr_s f _ hf_eq_s J]
  have hcd_η : ContDiffOn ℝ (∞ : WithTop ℕ∞) (fun y : ℝ => ((η ((y - r) / H) : ℝ) : ℂ)) s :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn hη_scale_cd.contDiffOn
  have hcd_A : ContDiffOn ℝ (∞ : WithTop ℕ∞) (fun y =>
      ((((y * w / D₀) * h y ^ (m - 2) : ℝ) : ℂ) * (g₁ (u₁ y) * starRingEnd ℂ (g₂ (u₂ y))))) s :=
    (Complex.ofRealCLM.contDiff.comp_contDiffOn
      (((contDiffOn_id.mul contDiffOn_const).div_const D₀).mul (hh_cd.pow (m - 2)))).mul
      ((hg₁.comp_contDiffOn hu1_cd).mul (Complex.conjCLE.contDiff.comp_contDiffOn (hg₂.comp_contDiffOn hu2_cd)))
  refine (norm_iteratedDeriv_mul_le_local hs_open hv_s J hcd_η hcd_A).trans ?_
  have hsum_le : ∑ i ∈ Finset.range (J + 1), (J.choose i : ℝ) *
        ‖iteratedDeriv i (fun y : ℝ => ((η ((y - r) / H) : ℝ) : ℂ)) v‖ *
        ‖iteratedDeriv (J - i) (fun y => ((((y * w / D₀) * h y ^ (m - 2) : ℝ) : ℂ) *
          (g₁ (u₁ y) * starRingEnd ℂ (g₂ (u₂ y))))) v‖ ≤
      C_f * (((v * w / D₀) * h v ^ (m - 2)) * (M * D ^ J) ^ 2) * δ₀ ^ (-(J : ℝ)) := by
    dsimp only [C_f]; rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_le_sum (fun i hi => ?_)
    have hiJ : i ≤ J := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hpow : δ₀ ^ (-(i : ℝ)) * δ₀ ^ (-((J - i : ℕ) : ℝ)) = δ₀ ^ (-(J : ℝ)) := by
      rw [← Real.rpow_add hδ₀]; congr 1; rw [Nat.cast_sub hiJ]; ring
    have h1 := hη_deriv i
    have h2 := hA_bd (J - i) (Nat.sub_le J i)
    calc (J.choose i : ℝ) * ‖iteratedDeriv i _ v‖ * ‖iteratedDeriv (J - i) _ v‖
        ≤ (J.choose i : ℝ) * ((Bη i * (3 : ℝ) ^ i) * δ₀ ^ (-(i : ℝ))) *
            (C_A (J - i) * (((v * w / D₀) * h v ^ (m - 2)) * (M * D ^ J) ^ 2) * δ₀ ^ (-((J - i : ℕ) : ℝ))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)) h2 (norm_nonneg _)
            (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (mul_nonneg (hBη0 i) (by positivity)) (by positivity)))
      _ = ((J.choose i : ℝ) * (Bη i * (3 : ℝ) ^ i) * C_A (J - i)) *
            (((v * w / D₀) * h v ^ (m - 2)) * (M * D ^ J) ^ 2) *
            (δ₀ ^ (-(i : ℝ)) * δ₀ ^ (-((J - i : ℕ) : ℝ))) := by ring
      _ = _ := by rw [hpow]
  refine hsum_le.trans ?_
  -- Bound `(v * w / D₀) * h v ^ (m - 2)` by `8^m * (r * ρ / D₀)^(m/2) * H^((m-2)/2)`
  have hwt_bd : (v * w / D₀) * h v ^ (m - 2) ≤ (8 : ℝ) ^ m * (r * ρ / D₀) ^ ((m : ℝ) / 2) * H ^ (((m : ℝ) - 2) / 2) := by
    have ht := htri v hv_s
    have hhb := (bipolar_h_sq_eq_and_le (v := v) (w := w) (D := D₀) (by linarith) (by linarith [ht.1]) (by linarith [ht.2.1]) (by linarith [ht.2.2])).2.2.2.2.2
    have hδ_le : min (v + w - D₀) (min (D₀ + v - w) (D₀ + w - v)) ≤ 2 * H := by
      have hvr := abs_le.mp hv_core
      have hwr := abs_le.mp hwρ
      rcases le_total (r + ρ - D₀) (min (D₀ + r - ρ) (D₀ + ρ - r)) with h1 | h1
      · rw [min_eq_left h1] at hHmin
        exact le_trans (min_le_left _ _) (by linarith)
      · rw [min_eq_right h1] at hHmin
        rcases le_total (D₀ + r - ρ) (D₀ + ρ - r) with h2 | h2
        · rw [min_eq_left h2] at hHmin
          exact le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (by linarith))
        · rw [min_eq_right h2] at hHmin
          exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (by linarith))
    have hsq_le : v ^ 2 - x₁ v ^ 2 ≤ 8 * (v * w / D₀) * H := by
      refine hhb.trans ?_
      have : 0 ≤ 4 * (v * w / D₀) := by positivity
      nlinarith
    have hhm_le : h v ^ (m - 2) ≤ (8 * (v * w / D₀) * H) ^ (((m : ℝ) - 2) / 2) := by
      dsimp only [h]
      have hnn : 0 ≤ v ^ 2 - x₁ v ^ 2 := by
        have h1 := (bipolar_h_sq_eq_and_le (v := v) (w := w) (D := D₀) hD₀_pos (by linarith [ht.1]) (by linarith [ht.2.1]) (by linarith [ht.2.2])).1
        have ht1 : 0 ≤ v + w - D₀ := by linarith [ht.1]
        have ht2 : 0 ≤ D₀ + v - w := by linarith [ht.2.1]
        have ht3 : 0 ≤ D₀ + w - v := by linarith [ht.2.2]
        have ht0 : 0 ≤ v + w + D₀ := by linarith
        rw [h1]; positivity
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast _ (m - 2), ← Real.rpow_mul hnn,
        show (1 / 2 : ℝ) * ((m - 2 : ℕ) : ℝ) = ((m : ℝ) - 2) / 2 by
          rw [Nat.cast_sub (by omega)]; push_cast; ring]
      exact Real.rpow_le_rpow hnn hsq_le (by
        have : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        linarith)
    have hvw_le : v * w / D₀ ≤ 4 * (r * ρ / D₀) := by
      calc v * w / D₀ ≤ (2 * r) * (2 * ρ) / D₀ :=
            div_le_div_of_nonneg_right (mul_le_mul hv_le_2r hw_le_2ρ hw_pos.le (by linarith)) (by linarith)
        _ = 4 * (r * ρ / D₀) := by ring
    have hm2_nn : 0 ≤ ((m : ℝ) - 2) / 2 := by
      have : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      linarith
    calc (v * w / D₀) * h v ^ (m - 2)
        ≤ (v * w / D₀) * (8 * (v * w / D₀) * H) ^ (((m : ℝ) - 2) / 2) :=
          mul_le_mul_of_nonneg_left hhm_le (by positivity)
      _ = 8 ^ (((m : ℝ) - 2) / 2) * (v * w / D₀) ^ ((m : ℝ) / 2) * H ^ (((m : ℝ) - 2) / 2) := by
          rw [Real.mul_rpow (by positivity) (by linarith), Real.mul_rpow (by norm_num) (by positivity)]
          have h1 : (v * w / D₀) * (v * w / D₀) ^ (((m : ℝ) - 2) / 2) = (v * w / D₀) ^ ((m : ℝ) / 2) := by
            conv_lhs => lhs; rw [← Real.rpow_one (v * w / D₀)]
            rw [← Real.rpow_add (by positivity)]; congr 1; ring
          calc (v * w / D₀) * (8 ^ (((m : ℝ) - 2) / 2) * (v * w / D₀) ^ (((m : ℝ) - 2) / 2) * H ^ (((m : ℝ) - 2) / 2))
              = 8 ^ (((m : ℝ) - 2) / 2) * ((v * w / D₀) * (v * w / D₀) ^ (((m : ℝ) - 2) / 2)) * H ^ (((m : ℝ) - 2) / 2) := by ring
            _ = _ := by rw [h1]
      _ ≤ 8 ^ (((m : ℝ) - 2) / 2) * (4 * (r * ρ / D₀)) ^ ((m : ℝ) / 2) * H ^ (((m : ℝ) - 2) / 2) := by
          refine mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hvw_le (by positivity)) (by positivity))
            (by positivity)
      _ = (8 ^ (((m : ℝ) - 2) / 2) * 4 ^ ((m : ℝ) / 2)) * (r * ρ / D₀) ^ ((m : ℝ) / 2) * H ^ (((m : ℝ) - 2) / 2) := by
          rw [Real.mul_rpow (by norm_num) (by positivity)]; ring
      _ ≤ (8 : ℝ) ^ m * (r * ρ / D₀) ^ ((m : ℝ) / 2) * H ^ (((m : ℝ) - 2) / 2) := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity)) (by positivity)
          have h81 : (8 : ℝ) ^ (((m : ℝ) - 2) / 2) ≤ (8 : ℝ) ^ ((m : ℝ) / 2) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          have h48 : (4 : ℝ) ^ ((m : ℝ) / 2) ≤ (8 : ℝ) ^ ((m : ℝ) / 2) :=
            Real.rpow_le_rpow (by norm_num) (by norm_num) (by positivity)
          calc (8 : ℝ) ^ (((m : ℝ) - 2) / 2) * 4 ^ ((m : ℝ) / 2)
              ≤ (8 : ℝ) ^ ((m : ℝ) / 2) * 8 ^ ((m : ℝ) / 2) := mul_le_mul h81 h48 (by positivity) (by positivity)
            _ = (8 : ℝ) ^ (m : ℝ) := by rw [← Real.rpow_add (by norm_num)]; congr 1; ring
            _ = (8 : ℝ) ^ m := Real.rpow_natCast 8 m
  have hδJ : δ₀ ^ (-(J : ℝ)) = 3 ^ J * H ^ (-(J : ℝ)) := by
    dsimp only [δ₀]
    rw [Real.rpow_neg hδ₀.le, Real.rpow_neg hH_pos.le, Real.rpow_natCast, Real.rpow_natCast,
      div_pow, inv_div]
    ring
  have hHcomb : H ^ (((m : ℝ) - 2) / 2) * H ^ (-(J : ℝ)) = H ^ (((m : ℝ) - 2) / 2 - J) := by
    rw [← Real.rpow_add hH_pos, ← sub_eq_add_neg]
  have hCf_le : C_f ≤ C_f + 1 := by linarith
  have hMD : (M * D ^ J) ^ 2 = M ^ 2 * D ^ (2 * J) := by rw [mul_pow, ← pow_mul, mul_comm J 2]
  rw [hδJ, hMD]
  have hCf0 : 0 ≤ C_f := Finset.sum_nonneg (fun i _ => by
    have h1 : 0 ≤ C_A (J - i) := Finset.sum_nonneg (fun a _ => by
      have h2 : 0 ≤ C_w a := Finset.sum_nonneg (fun b _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) zero_le_one) (hCp_m0 _))
      have h3 : 0 ≤ C_gg (J - i - a) := Finset.sum_nonneg (fun b _ => by
        have hCu1_nn : ∀ n, 0 ≤ C_u1 n := fun n => add_nonneg
          (add_nonneg zero_le_one (mul_nonneg (by norm_num) (rpowDerivC_nonneg (-1) n)))
          (Finset.sum_nonneg (fun c _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hCp_h0 c)) (rpowDerivC_nonneg (-1) _)))
        have hCu2_nn : ∀ n, 0 ≤ C_u2 n := fun n => add_nonneg (by norm_num) (hCp_h0 n)
        have h1m : 0 ≤ C_u1_max := by dsimp only [C_u1_max]; linarith [Finset.sum_nonneg (fun n (_ : n ∈ Finset.range (J + 1)) => hCu1_nn n)]
        have h2m : 0 ≤ C_u2_max := by dsimp only [C_u2_max]; linarith [Finset.sum_nonneg (fun n (_ : n ∈ Finset.range (J + 1)) => hCu2_nn n)]
        positivity)
      positivity)
    have := hBη0 i; positivity)
  calc C_f * (((v * w / D₀) * h v ^ (m - 2)) * (M ^ 2 * D ^ (2 * J))) * (3 ^ J * H ^ (-(J : ℝ)))
      ≤ (C_f + 1) * ((8 : ℝ) ^ m * (r * ρ / D₀) ^ ((m : ℝ) / 2) * H ^ (((m : ℝ) - 2) / 2) *
          (M ^ 2 * D ^ (2 * J))) * (3 ^ J * H ^ (-(J : ℝ))) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul hCf_le (mul_le_mul_of_nonneg_right hwt_bd (by positivity)) (by positivity) (by linarith))
          (by positivity)
    _ = ((C_f + 1) * (8 : ℝ) ^ m * 3 ^ J) * M ^ 2 * D ^ (2 * J) *
          (r * ρ / D₀) ^ ((m : ℝ) / 2) * (H ^ (((m : ℝ) - 2) / 2) * H ^ (-(J : ℝ))) := by ring
    _ = _ := by rw [hHcomb]

set_option maxHeartbeats 1200000 in
/-- **Lemma 4.2 (angular-amplitude inner product bound, `d = m + 1 ≥ 4`).** -/
private lemma angular_inner_prod_succ (m : ℕ) (hm : 3 ≤ m) (χ : ℝ → ℂ)
    (hχ1 : ContDiff ℝ (∞ : WithTop ℕ∞) χ) (hχ2 : HasCompactSupport χ)
    (hχ3 : tsupport χ ⊆ Ioi (0 : ℝ)) (N : ℕ) :
    ∃ (J : ℕ) (C : ℝ), 0 < C ∧
      ∀ (Cb : ℕ → ℝ) (D : ℝ) (β₁ β₂ : Param (m + 1) → Space (m + 1) → ℂ) (P Q : Param (m + 1)),
        1 ≤ D → 1 ≤ P.2 → 1 ≤ Q.2 →
        MaskReg Cb D β₁ → MaskReg Cb D β₂ →
        let M := 1 + ∑ j ∈ Finset.range (J + 1), |Cb j|
        let D₀ := ‖P.1 - Q.1‖
        let H := min |P.2 + Q.2 - D₀| (min |D₀ + P.2 - Q.2| |D₀ + Q.2 - P.2|)
        ‖∫ x : Space (m + 1),
            (β₁ P (‖x - P.1‖⁻¹ • (x - P.1)) * profile (m + 1) χ (‖x - P.1‖ - P.2)) *
            starRingEnd ℂ (β₂ Q (‖x - Q.1‖⁻¹ • (x - Q.1)) * profile (m + 1) χ (‖x - Q.1‖ - Q.2))‖ ≤
          C * M ^ 2 * D ^ (2 * J) *
            (P.2 * Q.2) ^ sDecay (m + 1) / (1 + D₀ + |P.2 - Q.2|) ^ sDecay (m + 1) *
            (1 + H) ^ (-(N : ℝ)) := by
  let J : ℕ := N + 2 * m + 4
  let K : ℕ := N + 2 * m + 6
  obtain ⟨Cφ, hCφ1, hCφ_bd, _⟩ := profile_bounds (m + 1) hχ1 hχ2 hχ3 K (by omega)
  obtain ⟨Φ, CΦ, hCΦ, hΦ_cd, hΦ_bd, hΦ_ibp⟩ := profile_antideriv (m + 1) hχ1 hχ2 hχ3 J
  obtain ⟨Ccore, hCcore, hcore⟩ := bipolar_core_deriv_bound m hm J
  have hI2_int : Integrable (fun t : ℝ => ((1 + |t|) ^ 2)⁻¹) (volume : Measure ℝ) := by
    refine ⟨(((continuous_const.add continuous_abs).pow 2).inv₀ (fun t =>
      pow_ne_zero 2 (ne_of_gt (by dsimp only [Pi.add_apply]; linarith [abs_nonneg t])))).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have heq : (fun t : ℝ => ‖((1 + |t|) ^ 2)⁻¹‖ₑ) = jbr := by
      funext t
      rw [Real.eNorm_eq_ofReal (by positivity)]
      rfl
    rw [heq]
    exact jbr_lt_top
  let I₂ : ℝ := ∫ t : ℝ, ((1 + |t|) ^ 2)⁻¹
  have hI2_nn : 0 ≤ I₂ := integral_nonneg (fun _ => by positivity)
  have hI2_shift : ∀ c : ℝ, ∫ t : ℝ, ((1 + |t - c|) ^ 2)⁻¹ = I₂ :=
    fun c => integral_sub_right_eq_self (fun t : ℝ => ((1 + |t|) ^ 2)⁻¹) c
  have hI2_ofReal : (∫⁻ t : ℝ, jbr t) = ENNReal.ofReal I₂ := by
    unfold jbr
    rw [← ofReal_integral_eq_lintegral_ofReal hI2_int (Filter.Eventually.of_forall (fun _ => by positivity))]
  let S_m : ℝ := ((volume : Measure (Space m)).toSphere Set.univ).toReal
  let S_d : ℝ := ((volume : Measure (Space (m + 1))).toSphere Set.univ).toReal
  have hSm_nn : 0 ≤ S_m := ENNReal.toReal_nonneg
  have hSd_nn : 0 ≤ S_d := ENNReal.toReal_nonneg
  have hSm_lt : (volume : Measure (Space m)).toSphere Set.univ < ⊤ := measure_lt_top _ _
  have hSd_lt : (volume : Measure (Space (m + 1))).toSphere Set.univ < ⊤ := measure_lt_top _ _
  have hSdec : sDecay (m + 1) = (m : ℝ) / 2 := by unfold sDecay; push_cast; ring
  -- Constants for Case 1 (`D₀ ≤ 1`) and Case 2 (`1 < D₀`)
  let C1_base : ℝ := S_d * I₂ * Cφ ^ 2 * (4 : ℝ) ^ (N + m) * (2 : ℝ) ^ ((m : ℝ) / 2)
  let C2_out : ℝ := (2 : ℝ) ^ (m - 2) * (11 : ℝ) ^ (N + 2 * m) * (11 : ℝ) ^ (N + m) * Cφ ^ 2 * I₂ ^ 2
  let C2_in : ℝ := Ccore * CΦ * Cφ * I₂ ^ 2 * (2 : ℝ) ^ (N + m)
  let C2_base : ℝ := S_m * (2 : ℝ) ^ ((m : ℝ) / 2) * (C2_out + C2_in)
  let C₀ : ℝ := (C1_base + C2_base + 1) * (2 : ℝ) ^ ((m : ℝ) / 2)
  have hC₀_pos : 0 < C₀ := by
    have h1 : 0 ≤ C1_base := by positivity
    have h2 : 0 ≤ C2_out := by positivity
    have h3 : 0 ≤ C2_in := by positivity
    have h4 : 0 ≤ C2_base := by positivity
    positivity
  refine ⟨J, C₀, hC₀_pos, ?_⟩
  intro Cb D β₁ β₂ P Q hD hP hQ hM₁ hM₂
  dsimp only
  set M : ℝ := 1 + ∑ j ∈ Finset.range (J + 1), |Cb j|
  set D₀ : ℝ := ‖P.1 - Q.1‖
  set r : ℝ := P.2
  set ρ : ℝ := Q.2
  set H : ℝ := min |r + ρ - D₀| (min |D₀ + r - ρ| |D₀ + ρ - r|)
  have hM1 : 1 ≤ M := by
    dsimp only [M]
    linarith [Finset.sum_nonneg (fun j (_ : j ∈ Finset.range (J + 1)) => abs_nonneg (Cb j))]
  have hM_ge : ∀ j ≤ J, |Cb j| ≤ M := by
    intro j hj
    dsimp only [M]
    have hmem : j ∈ Finset.range (J + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hj)
    linarith [Finset.single_le_sum (fun i _ => abs_nonneg (Cb i)) hmem]
  have hβ₁_bd : ∀ u : Space (m + 1), ‖β₁ P u‖ ≤ M := fun u => by
    have h0 := (hM₁ P).2 0 u
    rw [norm_iteratedFDeriv_zero, pow_zero, mul_one] at h0
    exact h0.trans ((le_abs_self _).trans (hM_ge 0 (Nat.zero_le J)))
  have hβ₂_bd : ∀ u : Space (m + 1), ‖β₂ Q u‖ ≤ M := fun u => by
    have h0 := (hM₂ Q).2 0 u
    rw [norm_iteratedFDeriv_zero, pow_zero, mul_one] at h0
    exact h0.trans ((le_abs_self _).trans (hM_ge 0 (Nat.zero_le J)))
  have hD₀_nn : 0 ≤ D₀ := norm_nonneg _
  have hH_nn : 0 ≤ H := le_min (abs_nonneg _) (le_min (abs_nonneg _) (abs_nonneg _))
  have hD2J : 1 ≤ D ^ (2 * J) := one_le_pow₀ hD
  -- Denominator upgrade: reduce `1 + D₀ + |r - ρ|` to `(1 + D₀) * (1 + H)`
  have hdiff_le : |r - ρ| ≤ D₀ + H := by
    have h1 : |r - ρ| ≤ D₀ + |r + ρ - D₀| := by
      have hab : |r - ρ| ≤ r + ρ := by
        rw [abs_le]; constructor <;> linarith
      linarith [(abs_sub_abs_le_abs_sub (r + ρ) D₀), abs_of_nonneg (by linarith : 0 ≤ r + ρ),
        abs_of_nonneg hD₀_nn]
    have h2 : |r - ρ| ≤ D₀ + |D₀ + r - ρ| := by
      have : r - ρ = (D₀ + r - ρ) - D₀ := by ring
      calc |r - ρ| = |(D₀ + r - ρ) - D₀| := by rw [this]
        _ ≤ |D₀ + r - ρ| + |D₀| := abs_sub _ _
        _ = D₀ + |D₀ + r - ρ| := by rw [abs_of_nonneg hD₀_nn]; ring
    have h3 : |r - ρ| ≤ D₀ + |D₀ + ρ - r| := by
      have : r - ρ = D₀ - (D₀ + ρ - r) := by ring
      calc |r - ρ| = |D₀ - (D₀ + ρ - r)| := by rw [this]
        _ ≤ |D₀| + |D₀ + ρ - r| := abs_sub _ _
        _ = D₀ + |D₀ + ρ - r| := by rw [abs_of_nonneg hD₀_nn]
    rcases le_total |r + ρ - D₀| (min |D₀ + r - ρ| |D₀ + ρ - r|) with hmin1 | hmin1
    · rwa [show H = |r + ρ - D₀| from min_eq_left hmin1]
    · rcases le_total |D₀ + r - ρ| |D₀ + ρ - r| with hmin2 | hmin2
      · rwa [show H = |D₀ + r - ρ| by dsimp only [H]; rw [min_eq_right hmin1, min_eq_left hmin2]]
      · rwa [show H = |D₀ + ρ - r| by dsimp only [H]; rw [min_eq_right hmin1, min_eq_right hmin2]]
  have hdenom_up :
      (r * ρ / (1 + D₀)) ^ ((m : ℝ) / 2) * (1 + H) ^ (-((N + m : ℕ) : ℝ)) ≤
        (2 : ℝ) ^ ((m : ℝ) / 2) *
          ((r * ρ) ^ sDecay (m + 1) / (1 + D₀ + |r - ρ|) ^ sDecay (m + 1) * (1 + H) ^ (-(N : ℝ))) := by
    rw [hSdec]
    have hlin : 1 + D₀ + |r - ρ| ≤ 2 * (1 + D₀) * (1 + H) := by nlinarith
    have hpow_d : (1 + D₀ + |r - ρ|) ^ ((m : ℝ) / 2) ≤
        (2 : ℝ) ^ ((m : ℝ) / 2) * (1 + D₀) ^ ((m : ℝ) / 2) * (1 + H) ^ ((m : ℝ) / 2) := by
      calc (1 + D₀ + |r - ρ|) ^ ((m : ℝ) / 2)
          ≤ (2 * (1 + D₀) * (1 + H)) ^ ((m : ℝ) / 2) :=
            Real.rpow_le_rpow (by positivity) hlin (by positivity)
        _ = (2 * (1 + D₀)) ^ ((m : ℝ) / 2) * (1 + H) ^ ((m : ℝ) / 2) :=
            Real.mul_rpow (by positivity) (by linarith)
        _ = (2 : ℝ) ^ ((m : ℝ) / 2) * (1 + D₀) ^ ((m : ℝ) / 2) * (1 + H) ^ ((m : ℝ) / 2) := by
            rw [Real.mul_rpow (by norm_num) (by linarith)]
    have hH_split : (1 + H) ^ (-((N + m : ℕ) : ℝ)) ≤
        (1 + H) ^ (-((m : ℝ) / 2)) * (1 + H) ^ (-(N : ℝ)) := by
      rw [← Real.rpow_add (by linarith)]
      refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
      push_cast; linarith
    have hinv : (1 + D₀) ^ ((m : ℝ) / 2)⁻¹ = (1 + D₀) ^ ((m : ℝ) / 2)⁻¹ := rfl
    rw [Real.div_rpow (by positivity) (by linarith)]
    have hinv_le : ((1 + D₀) ^ ((m : ℝ) / 2))⁻¹ * (1 + H) ^ (-((m : ℝ) / 2)) ≤
        (2 : ℝ) ^ ((m : ℝ) / 2) * ((1 + D₀ + |r - ρ|) ^ ((m : ℝ) / 2))⁻¹ := by
      rw [Real.rpow_neg (by linarith), ← mul_inv]
      have hpos_rhs : 0 < (1 + D₀ + |r - ρ|) ^ ((m : ℝ) / 2) := Real.rpow_pos_of_pos (by positivity) _
      have hpos_lhs : 0 < (1 + D₀) ^ ((m : ℝ) / 2) * (1 + H) ^ ((m : ℝ) / 2) := by positivity
      rw [← div_eq_mul_inv, le_div_iff₀ hpos_rhs, inv_mul_eq_div, div_le_iff₀ hpos_lhs]
      linarith
    calc (r * ρ) ^ ((m : ℝ) / 2) / (1 + D₀) ^ ((m : ℝ) / 2) * (1 + H) ^ (-((N + m : ℕ) : ℝ))
        ≤ (r * ρ) ^ ((m : ℝ) / 2) / (1 + D₀) ^ ((m : ℝ) / 2) *
            ((1 + H) ^ (-((m : ℝ) / 2)) * (1 + H) ^ (-(N : ℝ))) :=
          mul_le_mul_of_nonneg_left hH_split (by positivity)
      _ = (r * ρ) ^ ((m : ℝ) / 2) *
            (((1 + D₀) ^ ((m : ℝ) / 2))⁻¹ * (1 + H) ^ (-((m : ℝ) / 2))) * (1 + H) ^ (-(N : ℝ)) := by
          rw [div_eq_mul_inv]; ring
      _ ≤ (r * ρ) ^ ((m : ℝ) / 2) *
            ((2 : ℝ) ^ ((m : ℝ) / 2) * ((1 + D₀ + |r - ρ|) ^ ((m : ℝ) / 2))⁻¹) * (1 + H) ^ (-(N : ℝ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinv_le (by positivity)) (by positivity)
      _ = (2 : ℝ) ^ ((m : ℝ) / 2) *
            ((r * ρ) ^ ((m : ℝ) / 2) / (1 + D₀ + |r - ρ|) ^ ((m : ℝ) / 2) * (1 + H) ^ (-(N : ℝ))) := by
          rw [div_eq_mul_inv]; ring
  -- Helper: polar shell `lintegral` bound for `(1 + |‖x - y₀‖ - r₀|)^(-(m + 2))`
  have hshell_lint : ∀ (y₀ : Space (m + 1)) (r₀ : ℝ), 1 ≤ r₀ →
      ∫⁻ x : Space (m + 1), ENNReal.ofReal (((1 + |‖x - y₀‖ - r₀|) ^ (m + 2))⁻¹) ≤
        ((volume : Measure (Space (m + 1))).toSphere Set.univ) * ENNReal.ofReal (r₀ ^ m) * (∫⁻ t : ℝ, jbr t) := by
    intro y₀ r₀ hr₀
    have hshift : (∫⁻ x : Space (m + 1), ENNReal.ofReal (((1 + |‖x - y₀‖ - r₀|) ^ (m + 2))⁻¹)) =
        ∫⁻ x : Space (m + 1), ENNReal.ofReal (((1 + |‖x‖ - r₀|) ^ (m + 2))⁻¹) := by
      have h := lintegral_add_right_eq_self (μ := (volume : Measure (Space (m + 1))))
        (fun x : Space (m + 1) => ENNReal.ofReal (((1 + |‖x‖ - r₀|) ^ (m + 2))⁻¹)) (-y₀)
      refine Eq.trans (lintegral_congr (fun x => ?_)) h
      simp [sub_eq_add_neg]
    rw [hshift]
    have hmeas : Measurable (fun x : Space (m + 1) => ENNReal.ofReal (((1 + |‖x‖ - r₀|) ^ (m + 2))⁻¹)) :=
      ((((continuous_const.add (continuous_norm.sub continuous_const).abs).pow (m + 2)).inv₀
        (fun x => pow_ne_zero (m + 2) (ne_of_gt (by
          dsimp only [Pi.add_apply, Pi.sub_apply]; linarith [abs_nonneg (‖x‖ - r₀)])))).measurable).ennreal_ofReal
    rw [polar_lintegral (d := m + 1) (by omega) hmeas]
    have hinner : ∀ u : Metric.sphere (0 : Space (m + 1)) 1,
        (∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal (s ^ m) *
          ENNReal.ofReal (((1 + |‖s • (u : Space (m + 1))‖ - r₀|) ^ (m + 2))⁻¹)) ≤
        ENNReal.ofReal (r₀ ^ m) * (∫⁻ t : ℝ, jbr t) := by
      intro u
      have hu1 : ‖(u : Space (m + 1))‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
      calc ∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal (s ^ m) *
              ENNReal.ofReal (((1 + |‖s • (u : Space (m + 1))‖ - r₀|) ^ (m + 2))⁻¹)
          ≤ ∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal (r₀ ^ m) * jbr (s - r₀) := by
            refine setLIntegral_mono_ae
              ((Measurable.const_mul (jbr_measurable.comp (measurable_id.sub_const r₀)) _).aemeasurable) ?_
            refine Filter.Eventually.of_forall (fun s hs => ?_)
            have hs0 : 0 < s := hs
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs0, hu1, mul_one,
              ← ENNReal.ofReal_mul (pow_nonneg hs0.le m)]
            unfold jbr
            rw [← ENNReal.ofReal_mul (pow_nonneg (by linarith) m)]
            refine ENNReal.ofReal_le_ofReal ?_
            have hs_le : s ≤ r₀ * (1 + |s - r₀|) := by
              nlinarith [le_abs_self (s - r₀), abs_nonneg (s - r₀), hr₀]
            have hsm : s ^ m ≤ r₀ ^ m * (1 + |s - r₀|) ^ m := by
              calc s ^ m ≤ (r₀ * (1 + |s - r₀|)) ^ m := pow_le_pow_left₀ hs0.le hs_le m
                _ = r₀ ^ m * (1 + |s - r₀|) ^ m := mul_pow _ _ _
            have hpos1 : 0 < (1 + |s - r₀|) ^ (m + 2) := by positivity
            have hpos2 : 0 < (1 + |s - r₀|) ^ 2 := by positivity
            rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_le_div_iff₀ hpos1 hpos2, pow_add]
            nlinarith [hsm, hpos2]
        _ = ENNReal.ofReal (r₀ ^ m) * ∫⁻ s in Set.Ioi (0 : ℝ), jbr (s - r₀) :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ ≤ ENNReal.ofReal (r₀ ^ m) * ∫⁻ s : ℝ, jbr (s - r₀) :=
            mul_le_mul_of_nonneg_left (setLIntegral_le_lintegral _ _) zero_le
        _ = ENNReal.ofReal (r₀ ^ m) * ∫⁻ t : ℝ, jbr t := by rw [jbr_shift r₀]
    calc ∫⁻ u : Metric.sphere (0 : Space (m + 1)) 1,
            (∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal (s ^ m) *
              ENNReal.ofReal (((1 + |‖s • (u : Space (m + 1))‖ - r₀|) ^ (m + 2))⁻¹))
            ∂(volume : Measure (Space (m + 1))).toSphere
        ≤ ∫⁻ _ : Metric.sphere (0 : Space (m + 1)) 1,
            ENNReal.ofReal (r₀ ^ m) * (∫⁻ t : ℝ, jbr t)
            ∂(volume : Measure (Space (m + 1))).toSphere :=
          lintegral_mono hinner
      _ = ENNReal.ofReal (r₀ ^ m) * (∫⁻ t : ℝ, jbr t) *
            (volume : Measure (Space (m + 1))).toSphere Set.univ := lintegral_const _
      _ = ((volume : Measure (Space (m + 1))).toSphere Set.univ) * ENNReal.ofReal (r₀ ^ m) * (∫⁻ t : ℝ, jbr t) := by
          ring
  -- Helper: profile bound at any exponent `k ≤ K`
  have hφ_pow : ∀ (k : ℕ) (t : ℝ), k ≤ K → ‖profile (m + 1) χ t‖ ≤ Cφ * ((1 + |t|) ^ k)⁻¹ := by
    intro k t hk
    have h1 := hCφ_bd t
    have hposK : 0 < (1 + |t|) ^ K := by positivity
    have hposk : 0 < (1 + |t|) ^ k := by positivity
    have hle : (1 + |t|) ^ k ≤ (1 + |t|) ^ K := pow_le_pow_right₀ (by linarith [abs_nonneg t]) hk
    have h2 : (1 + |t|) ^ k * ‖profile (m + 1) χ t‖ ≤ Cφ :=
      (mul_le_mul_of_nonneg_right hle (norm_nonneg _)).trans h1
    rw [← div_eq_mul_inv, le_div_iff₀ hposk, mul_comm]; exact h2
  -- It suffices to bound `‖∫ F‖` with denominator `(1 + D₀)^(m/2)` and `(1 + H)^(-(N + m))`
  let F : Space (m + 1) → ℂ := fun x =>
    (β₁ P (‖x - P.1‖⁻¹ • (x - P.1)) * profile (m + 1) χ (‖x - P.1‖ - r)) *
      starRingEnd ℂ (β₂ Q (‖x - Q.1‖⁻¹ • (x - Q.1)) * profile (m + 1) χ (‖x - Q.1‖ - ρ))
  suffices hmain :
      ‖∫ x : Space (m + 1), F x‖ ≤
        (C1_base + C2_base + 1) * M ^ 2 * D ^ (2 * J) *
          (r * ρ / (1 + D₀)) ^ ((m : ℝ) / 2) * (1 + H) ^ (-((N + m : ℕ) : ℝ)) by
    refine hmain.trans ?_
    calc (C1_base + C2_base + 1) * M ^ 2 * D ^ (2 * J) *
            (r * ρ / (1 + D₀)) ^ ((m : ℝ) / 2) * (1 + H) ^ (-((N + m : ℕ) : ℝ))
        = (C1_base + C2_base + 1) * M ^ 2 * D ^ (2 * J) *
            ((r * ρ / (1 + D₀)) ^ ((m : ℝ) / 2) * (1 + H) ^ (-((N + m : ℕ) : ℝ))) := by ring
      _ ≤ (C1_base + C2_base + 1) * M ^ 2 * D ^ (2 * J) *
            ((2 : ℝ) ^ ((m : ℝ) / 2) *
              ((r * ρ) ^ sDecay (m + 1) / (1 + D₀ + |r - ρ|) ^ sDecay (m + 1) * (1 + H) ^ (-(N : ℝ)))) :=
          mul_le_mul_of_nonneg_left hdenom_up (by
            have h1 : 0 ≤ C1_base := by positivity
            have h2 : 0 ≤ C2_out := by positivity
            have h3 : 0 ≤ C2_in := by positivity
            have h4 : 0 ≤ C2_base := by positivity
            positivity)
      _ = C₀ * M ^ 2 * D ^ (2 * J) *
            (r * ρ) ^ sDecay (m + 1) / (1 + D₀ + |r - ρ|) ^ sDecay (m + 1) * (1 + H) ^ (-(N : ℝ)) := by
          dsimp only [C₀]; ring
  -- Split on `D₀ ≤ 1` vs `1 < D₀`
  by_cases hD₀_le : D₀ ≤ 1
  · -- **Case 1: `D₀ ≤ 1`**
    let y₀ : Space (m + 1) := if r ≤ ρ then P.1 else Q.1
    let r₀ : ℝ := min r ρ
    have hr₀1 : 1 ≤ r₀ := le_min hP hQ
    have hr₀_pow : r₀ ^ m ≤ (r * ρ) ^ ((m : ℝ) / 2) := by
      have hsq : r₀ ^ 2 ≤ r * ρ := by
        dsimp only [r₀]
        rcases le_total r ρ with h | h
        · rw [min_eq_left h]; nlinarith
        · rw [min_eq_right h]; nlinarith
      calc r₀ ^ m = (r₀ ^ 2) ^ ((m : ℝ) / 2) := by
            rw [← Real.rpow_natCast r₀ 2, ← Real.rpow_mul (by linarith),
              show ((2 : ℕ) : ℝ) * ((m : ℝ) / 2) = (m : ℝ) by push_cast; ring, Real.rpow_natCast]
        _ ≤ (r * ρ) ^ ((m : ℝ) / 2) := Real.rpow_le_rpow (sq_nonneg _) hsq (by positivity)
    have hH_le : 1 + H ≤ 2 * (1 + |r - ρ|) := by
      have h1 : H ≤ |D₀ + r - ρ| := (min_le_right _ _).trans (min_le_left _ _)
      have h2 : |D₀ + r - ρ| ≤ D₀ + |r - ρ| := by
        have := abs_add_le D₀ (r - ρ)
        rw [abs_of_nonneg hD₀_nn] at this
        have hring : D₀ + (r - ρ) = D₀ + r - ρ := by ring
        rwa [hring] at this
      linarith [h1, h2, hD₀_le, abs_nonneg (r - ρ)]
    have hpt : ∀ x : Space (m + 1),
        ‖F x‖ ≤ M ^ 2 * Cφ ^ 2 * (4 : ℝ) ^ (N + m) * (1 + H) ^ (-((N + m : ℕ) : ℝ)) *
          ((1 + |‖x - y₀‖ - r₀|) ^ (m + 2))⁻¹ := by
      intro x
      dsimp only [F]
      rw [norm_mul, norm_mul, RCLike.norm_conj, norm_mul]
      have hdiff_x : |‖x - P.1‖ - ‖x - Q.1‖| ≤ 1 := by
        calc |‖x - P.1‖ - ‖x - Q.1‖| ≤ ‖(x - P.1) - (x - Q.1)‖ := abs_norm_sub_norm_le _ _
          _ = ‖Q.1 - P.1‖ := by congr 1; abel
          _ = D₀ := norm_sub_rev _ _
          _ ≤ 1 := hD₀_le
      have hH_prod : 1 + H ≤ 4 * (1 + |‖x - P.1‖ - r|) * (1 + |‖x - Q.1‖ - ρ|) := by
        have htri : |r - ρ| ≤ 1 + |‖x - P.1‖ - r| + |‖x - Q.1‖ - ρ| := by
          have heq : r - ρ = (‖x - Q.1‖ - ρ) - (‖x - P.1‖ - r) + (‖x - P.1‖ - ‖x - Q.1‖) := by ring
          calc |r - ρ| ≤ |(‖x - Q.1‖ - ρ) - (‖x - P.1‖ - r)| + |‖x - P.1‖ - ‖x - Q.1‖| := by
                rw [heq]; exact abs_add_le _ _
            _ ≤ |‖x - Q.1‖ - ρ| + |‖x - P.1‖ - r| + 1 := by linarith [abs_sub (‖x - Q.1‖ - ρ) (‖x - P.1‖ - r)]
            _ = 1 + |‖x - P.1‖ - r| + |‖x - Q.1‖ - ρ| := by ring
        nlinarith [abs_nonneg (‖x - P.1‖ - r), abs_nonneg (‖x - Q.1‖ - ρ)]
      have hpow_H : ((1 + |‖x - P.1‖ - r|) ^ (N + m))⁻¹ * ((1 + |‖x - Q.1‖ - ρ|) ^ (N + m))⁻¹ ≤
          (4 : ℝ) ^ (N + m) * (1 + H) ^ (-((N + m : ℕ) : ℝ)) := by
        rw [Real.rpow_neg (by linarith), Real.rpow_natCast, ← mul_inv, ← mul_pow]
        have hpos1 : 0 < (4 * ((1 + |‖x - P.1‖ - r|) * (1 + |‖x - Q.1‖ - ρ|))) ^ (N + m) := by positivity
        have hpos2 : 0 < (1 + H) ^ (N + m) := by positivity
        have hpos3 : 0 < ((1 + |‖x - P.1‖ - r|) * (1 + |‖x - Q.1‖ - ρ|)) ^ (N + m) := by positivity
        have hle : (1 + H) ^ (N + m) ≤ (4 * ((1 + |‖x - P.1‖ - r|) * (1 + |‖x - Q.1‖ - ρ|))) ^ (N + m) :=
          pow_le_pow_left₀ (by linarith) (by linarith) _
        rw [mul_pow] at hle
        rw [← div_eq_mul_inv, le_div_iff₀ hpos2, inv_mul_eq_div, div_le_iff₀ hpos3]
        linarith
      have hφ1 : ‖profile (m + 1) χ (‖x - P.1‖ - r)‖ * ‖profile (m + 1) χ (‖x - Q.1‖ - ρ)‖ ≤
          Cφ ^ 2 * (4 : ℝ) ^ (N + m) * (1 + H) ^ (-((N + m : ℕ) : ℝ)) *
            ((1 + |‖x - y₀‖ - r₀|) ^ (m + 2))⁻¹ := by
        by_cases hrr : r ≤ ρ
        · have hy₀ : y₀ = P.1 := if_pos hrr
          have hr₀' : r₀ = r := min_eq_left hrr
          rw [hy₀, hr₀']
          have ha := hφ_pow (N + 2 * m + 2) (‖x - P.1‖ - r) (by omega)
          have hb := hφ_pow (N + m) (‖x - Q.1‖ - ρ) (by omega)
          have hsplit : ((1 + |‖x - P.1‖ - r|) ^ (N + 2 * m + 2))⁻¹ =
              ((1 + |‖x - P.1‖ - r|) ^ (N + m))⁻¹ * ((1 + |‖x - P.1‖ - r|) ^ (m + 2))⁻¹ := by
            rw [← mul_inv, ← pow_add]; congr 2; omega
          rw [hsplit] at ha
          calc ‖profile (m + 1) χ (‖x - P.1‖ - r)‖ * ‖profile (m + 1) χ (‖x - Q.1‖ - ρ)‖
              ≤ (Cφ * (((1 + |‖x - P.1‖ - r|) ^ (N + m))⁻¹ * ((1 + |‖x - P.1‖ - r|) ^ (m + 2))⁻¹)) *
                  (Cφ * ((1 + |‖x - Q.1‖ - ρ|) ^ (N + m))⁻¹) :=
                mul_le_mul ha hb (norm_nonneg _) (by positivity)
            _ = Cφ ^ 2 * (((1 + |‖x - P.1‖ - r|) ^ (N + m))⁻¹ * ((1 + |‖x - Q.1‖ - ρ|) ^ (N + m))⁻¹) *
                  ((1 + |‖x - P.1‖ - r|) ^ (m + 2))⁻¹ := by ring
            _ ≤ Cφ ^ 2 * ((4 : ℝ) ^ (N + m) * (1 + H) ^ (-((N + m : ℕ) : ℝ))) *
                  ((1 + |‖x - P.1‖ - r|) ^ (m + 2))⁻¹ :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_H (by positivity)) (by positivity)
            _ = _ := by ring
        · have hy₀ : y₀ = Q.1 := if_neg hrr
          have hr₀' : r₀ = ρ := min_eq_right (le_of_not_ge hrr)
          rw [hy₀, hr₀']
          have ha := hφ_pow (N + m) (‖x - P.1‖ - r) (by omega)
          have hb := hφ_pow (N + 2 * m + 2) (‖x - Q.1‖ - ρ) (by omega)
          have hsplit : ((1 + |‖x - Q.1‖ - ρ|) ^ (N + 2 * m + 2))⁻¹ =
              ((1 + |‖x - Q.1‖ - ρ|) ^ (N + m))⁻¹ * ((1 + |‖x - Q.1‖ - ρ|) ^ (m + 2))⁻¹ := by
            rw [← mul_inv, ← pow_add]; congr 2; omega
          rw [hsplit] at hb
          calc ‖profile (m + 1) χ (‖x - P.1‖ - r)‖ * ‖profile (m + 1) χ (‖x - Q.1‖ - ρ)‖
              ≤ (Cφ * ((1 + |‖x - P.1‖ - r|) ^ (N + m))⁻¹) *
                  (Cφ * (((1 + |‖x - Q.1‖ - ρ|) ^ (N + m))⁻¹ * ((1 + |‖x - Q.1‖ - ρ|) ^ (m + 2))⁻¹)) :=
                mul_le_mul ha hb (norm_nonneg _) (by positivity)
            _ = Cφ ^ 2 * (((1 + |‖x - P.1‖ - r|) ^ (N + m))⁻¹ * ((1 + |‖x - Q.1‖ - ρ|) ^ (N + m))⁻¹) *
                  ((1 + |‖x - Q.1‖ - ρ|) ^ (m + 2))⁻¹ := by ring
            _ ≤ Cφ ^ 2 * ((4 : ℝ) ^ (N + m) * (1 + H) ^ (-((N + m : ℕ) : ℝ))) *
                  ((1 + |‖x - Q.1‖ - ρ|) ^ (m + 2))⁻¹ :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_H (by positivity)) (by positivity)
            _ = _ := by ring
      calc ‖β₁ P (‖x - P.1‖⁻¹ • (x - P.1))‖ * ‖profile (m + 1) χ (‖x - P.1‖ - r)‖ *
              (‖β₂ Q (‖x - Q.1‖⁻¹ • (x - Q.1))‖ * ‖profile (m + 1) χ (‖x - Q.1‖ - ρ)‖)
          = (‖β₁ P (‖x - P.1‖⁻¹ • (x - P.1))‖ * ‖β₂ Q (‖x - Q.1‖⁻¹ • (x - Q.1))‖) *
              (‖profile (m + 1) χ (‖x - P.1‖ - r)‖ * ‖profile (m + 1) χ (‖x - Q.1‖ - ρ)‖) := by ring
        _ ≤ (M * M) * (Cφ ^ 2 * (4 : ℝ) ^ (N + m) * (1 + H) ^ (-((N + m : ℕ) : ℝ)) *
              ((1 + |‖x - y₀‖ - r₀|) ^ (m + 2))⁻¹) :=
            mul_le_mul (mul_le_mul (hβ₁_bd _) (hβ₂_bd _) (norm_nonneg _) (by linarith)) hφ1 (by positivity) (by positivity)
        _ = _ := by ring
    let K_c : ℝ := M ^ 2 * Cφ ^ 2 * (4 : ℝ) ^ (N + m) * (1 + H) ^ (-((N + m : ℕ) : ℝ))
    have hKc_nn : 0 ≤ K_c := by positivity
    have hlint : ENNReal.ofReal ‖∫ x : Space (m + 1), F x‖ ≤
        ENNReal.ofReal (S_d * I₂ * K_c * r₀ ^ m) := by
      calc ENNReal.ofReal ‖∫ x : Space (m + 1), F x‖
          = ‖∫ x : Space (m + 1), F x‖ₑ := ofReal_norm_eq_eNorm_hd _
        _ ≤ ∫⁻ x : Space (m + 1), ‖F x‖ₑ := enorm_integral_le_lintegral_enorm _
        _ ≤ ∫⁻ x : Space (m + 1), ENNReal.ofReal K_c * ENNReal.ofReal (((1 + |‖x - y₀‖ - r₀|) ^ (m + 2))⁻¹) := by
            refine lintegral_mono (fun x => ?_)
            rw [← ofReal_norm_eq_eNorm_hd, ← ENNReal.ofReal_mul hKc_nn]
            exact ENNReal.ofReal_le_ofReal (hpt x)
        _ = ENNReal.ofReal K_c * ∫⁻ x : Space (m + 1), ENNReal.ofReal (((1 + |‖x - y₀‖ - r₀|) ^ (m + 2))⁻¹) :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ ≤ ENNReal.ofReal K_c * (((volume : Measure (Space (m + 1))).toSphere Set.univ) * ENNReal.ofReal (r₀ ^ m) * (∫⁻ t : ℝ, jbr t)) :=
            mul_le_mul_of_nonneg_left (hshell_lint y₀ r₀ hr₀1) zero_le
        _ = ENNReal.ofReal (S_d * I₂ * K_c * r₀ ^ m) := by
            rw [hI2_ofReal, ← ENNReal.ofReal_toReal hSd_lt.ne]
            change ENNReal.ofReal K_c * (ENNReal.ofReal S_d * ENNReal.ofReal (r₀ ^ m) * ENNReal.ofReal I₂) = _
            rw [← ENNReal.ofReal_mul hSd_nn, ← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_mul hKc_nn]
            congr 1; ring
    have hreal : ‖∫ x : Space (m + 1), F x‖ ≤ S_d * I₂ * K_c * r₀ ^ m :=
      (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hlint
    have hD1_le : (r * ρ) ^ ((m : ℝ) / 2) ≤ (2 : ℝ) ^ ((m : ℝ) / 2) * (r * ρ / (1 + D₀)) ^ ((m : ℝ) / 2) := by
      rw [Real.div_rpow (by positivity) (by linarith)]
      have h1 : (1 + D₀) ^ ((m : ℝ) / 2) ≤ (2 : ℝ) ^ ((m : ℝ) / 2) :=
        Real.rpow_le_rpow (by linarith) (by linarith) (by positivity)
      rw [← mul_div_assoc, le_div_iff₀ (Real.rpow_pos_of_pos (by linarith) _)]
      nlinarith [Real.rpow_nonneg (show 0 ≤ r * ρ by positivity) ((m : ℝ) / 2)]
    have hC2_nn : 0 ≤ C2_base := by
      have h2 : 0 ≤ C2_out := by positivity
      have h3 : 0 ≤ C2_in := by positivity
      positivity
    calc ‖∫ x : Space (m + 1), F x‖
        ≤ S_d * I₂ * K_c * r₀ ^ m := hreal
      _ ≤ S_d * I₂ * K_c * (r * ρ) ^ ((m : ℝ) / 2) :=
          mul_le_mul_of_nonneg_left hr₀_pow (by positivity)
      _ ≤ S_d * I₂ * K_c * ((2 : ℝ) ^ ((m : ℝ) / 2) * (r * ρ / (1 + D₀)) ^ ((m : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_left hD1_le (by positivity)
      _ = C1_base * M ^ 2 * 1 * (r * ρ / (1 + D₀)) ^ ((m : ℝ) / 2) * (1 + H) ^ (-((N + m : ℕ) : ℝ)) := by
          dsimp only [C1_base, K_c]; ring
      _ ≤ (C1_base + C2_base + 1) * M ^ 2 * D ^ (2 * J) *
            (r * ρ / (1 + D₀)) ^ ((m : ℝ) / 2) * (1 + H) ^ (-((N + m : ℕ) : ℝ)) := by
          have hC1_nn : 0 ≤ C1_base := by positivity
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity)) (by positivity)
          exact mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) hD2J zero_le_one (by positivity)
  · -- **Case 2: `1 < D₀`**
    have hD₀_gt1 : 1 < D₀ := lt_of_not_ge hD₀_le
    have hD₀_pos : 0 < D₀ := by linarith
    let e₀ : Space (m + 1) := EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)
    let w₀ : Space (m + 1) := D₀⁻¹ • (Q.1 - P.1)
    have hw₀ : ‖w₀‖ = 1 := by
      dsimp only [w₀]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hD₀_pos), norm_sub_rev]
      exact inv_mul_cancel₀ hD₀_pos.ne'
    obtain ⟨U, hUe₀⟩ := householder_equiv (d := m + 1) (by omega) w₀ hw₀
    have hUD₀ : U (D₀ • e₀) = Q.1 - P.1 := by
      rw [map_smul, hUe₀]
      dsimp only [w₀]
      rw [smul_smul, mul_inv_cancel₀ hD₀_pos.ne', one_smul]
    let g₁ : Space (m + 1) → ℂ := fun u => β₁ P (U u)
    let g₂ : Space (m + 1) → ℂ := fun u => β₂ Q (U u)
    have hg₁_cd : ContDiff ℝ (∞ : WithTop ℕ∞) g₁ := (hM₁ P).1.comp U.contDiff
    have hg₂_cd : ContDiff ℝ (∞ : WithTop ℕ∞) g₂ := (hM₂ Q).1.comp U.contDiff
    have hg₁_bd : ∀ j ≤ J, ∀ u : Space (m + 1), ‖iteratedFDeriv ℝ j g₁ u‖ ≤ M * D ^ j := by
      intro j hj u
      have h1 : ‖iteratedFDeriv ℝ j g₁ u‖ = ‖iteratedFDeriv ℝ j (β₁ P) (U u)‖ :=
        U.norm_iteratedFDeriv_comp_right (β₁ P) u j
      rw [h1]
      exact ((hM₁ P).2 j (U u)).trans
        (mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hM_ge j hj)) (pow_nonneg (by linarith) j))
    have hg₂_bd : ∀ j ≤ J, ∀ u : Space (m + 1), ‖iteratedFDeriv ℝ j g₂ u‖ ≤ M * D ^ j := by
      intro j hj u
      have h1 : ‖iteratedFDeriv ℝ j g₂ u‖ = ‖iteratedFDeriv ℝ j (β₂ Q) (U u)‖ :=
        U.norm_iteratedFDeriv_comp_right (β₂ Q) u j
      rw [h1]
      exact ((hM₂ Q).2 j (U u)).trans
        (mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hM_ge j hj)) (pow_nonneg (by linarith) j))
    let F_rot : Space (m + 1) → ℂ := fun z =>
      (g₁ (‖z‖⁻¹ • z) * profile (m + 1) χ (‖z‖ - r)) *
        starRingEnd ℂ (g₂ (‖z - D₀ • e₀‖⁻¹ • (z - D₀ • e₀)) * profile (m + 1) χ (‖z - D₀ • e₀‖ - ρ))
    have hF_rot_eq : ∀ z : Space (m + 1), F (U z + P.1) = F_rot z := by
      intro z
      dsimp only [F, F_rot, g₁, g₂]
      have h1 : U z + P.1 - P.1 = U z := add_sub_cancel_right _ _
      have h2 : U z + P.1 - Q.1 = U (z - D₀ • e₀) := by
        rw [map_sub, hUD₀]; abel
      rw [h1, h2, U.norm_map, U.norm_map, ← map_smul, ← map_smul]
    have hint_eq : ∫ x : Space (m + 1), F x = ∫ z : Space (m + 1), F_rot z := by
      calc ∫ x : Space (m + 1), F x
          = ∫ y : Space (m + 1), F (y + P.1) := (integral_add_right_eq_self F P.1).symm
        _ = ∫ z : Space (m + 1), F (U z + P.1) :=
            ((LinearIsometryEquiv.measurePreserving U).integral_comp U.toHomeomorph.measurableEmbedding
              (fun y => F (y + P.1))).symm
        _ = ∫ z : Space (m + 1), F_rot z := integral_congr_ae (Filter.Eventually.of_forall hF_rot_eq)
    rw [hint_eq]
    -- Integrability of `F_rot` and its bipolar slices
    have hF_rot_meas : Measurable F_rot := by
      have hprof_m : Measurable (profile (m + 1) χ) := profile_measurable (m + 1) hχ1.continuous
      have hu1_m : Measurable (fun z : Space (m + 1) => ‖z‖⁻¹ • z) :=
        (continuous_norm.measurable.inv).smul measurable_id
      have hu2_m : Measurable (fun z : Space (m + 1) => ‖z - D₀ • e₀‖⁻¹ • (z - D₀ • e₀)) :=
        ((continuous_id.sub continuous_const).norm.measurable.inv).smul (measurable_id.sub_const _)
      exact ((hg₁_cd.continuous.measurable.comp hu1_m).mul
          (hprof_m.comp (continuous_norm.measurable.sub_const r))).mul
        (Complex.continuous_conj.measurable.comp
          ((hg₂_cd.continuous.measurable.comp hu2_m).mul
            (hprof_m.comp ((continuous_id.sub continuous_const).norm.measurable.sub_const ρ))))
    have hF_rot_bd : ∀ z : Space (m + 1), ‖F_rot z‖ ≤
        M ^ 2 * Cφ ^ 2 * ((1 + |‖z‖ - r|) ^ (m + 2))⁻¹ := fun z => by
      dsimp only [F_rot]
      rw [norm_mul, norm_mul, RCLike.norm_conj, norm_mul]
      have ha := hφ_pow (m + 2) (‖z‖ - r) (by omega)
      have hb := hφ_pow 0 (‖z - D₀ • e₀‖ - ρ) (by omega)
      simp only [pow_zero, inv_one, mul_one] at hb
      calc ‖g₁ (‖z‖⁻¹ • z)‖ * ‖profile (m + 1) χ (‖z‖ - r)‖ *
              (‖g₂ (‖z - D₀ • e₀‖⁻¹ • (z - D₀ • e₀))‖ * ‖profile (m + 1) χ (‖z - D₀ • e₀‖ - ρ)‖)
          ≤ (M * (Cφ * ((1 + |‖z‖ - r|) ^ (m + 2))⁻¹)) * (M * Cφ) :=
            mul_le_mul (mul_le_mul (hβ₁_bd _) ha (norm_nonneg _) (by linarith))
              (mul_le_mul (hβ₂_bd _) hb (norm_nonneg _) (by linarith)) (by positivity) (by positivity)
        _ = _ := by ring
    have hF_rot_int : Integrable F_rot (volume : Measure (Space (m + 1))) := by
      refine ⟨hF_rot_meas.aestronglyMeasurable, ?_⟩
      rw [HasFiniteIntegral]
      have hle : ∫⁻ z : Space (m + 1), ‖F_rot z‖ₑ ≤
          ENNReal.ofReal (M ^ 2 * Cφ ^ 2) *
            (((volume : Measure (Space (m + 1))).toSphere Set.univ) * ENNReal.ofReal (r ^ m) * (∫⁻ t : ℝ, jbr t)) := by
        calc ∫⁻ z : Space (m + 1), ‖F_rot z‖ₑ
            ≤ ∫⁻ z : Space (m + 1), ENNReal.ofReal (M ^ 2 * Cφ ^ 2) *
                ENNReal.ofReal (((1 + |‖z - (0 : Space (m + 1))‖ - r|) ^ (m + 2))⁻¹) := by
              refine lintegral_mono (fun z => ?_)
              rw [← ofReal_norm_eq_eNorm_hd, ← ENNReal.ofReal_mul (by positivity), sub_zero]
              exact ENNReal.ofReal_le_ofReal (hF_rot_bd z)
          _ = ENNReal.ofReal (M ^ 2 * Cφ ^ 2) *
                ∫⁻ z : Space (m + 1), ENNReal.ofReal (((1 + |‖z - (0 : Space (m + 1))‖ - r|) ^ (m + 2))⁻¹) :=
              lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
          _ ≤ _ := mul_le_mul_of_nonneg_left (hshell_lint 0 r hP) zero_le
      exact lt_of_le_of_lt hle (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (ENNReal.mul_lt_top (ENNReal.mul_lt_top hSd_lt ENNReal.ofReal_lt_top) jbr_lt_top))
    have hF_slice : ∀ θ : Metric.sphere (0 : Space m) 1,
        IntegrableOn (fun p : ℝ × ℝ =>
          (p.2 * (p.2 ^ 2 - p.1 ^ 2) ^ (((m : ℝ) - 2) / 2)) •
            F_rot (consSpaceHD m (p.1, Real.sqrt (p.2 ^ 2 - p.1 ^ 2) • (θ : Space m))))
          {p : ℝ × ℝ | |p.1| < p.2} (volume.prod volume) := by
      intro θ
      have hθ1 : ‖(θ : Space m)‖ = 1 := mem_sphere_zero_iff_norm.mp θ.2
      have hmeas_sl : Measurable (fun p : ℝ × ℝ =>
          (p.2 * (p.2 ^ 2 - p.1 ^ 2) ^ (((m : ℝ) - 2) / 2)) •
            F_rot (consSpaceHD m (p.1, Real.sqrt (p.2 ^ 2 - p.1 ^ 2) • (θ : Space m)))) := by
        have hcons_m : Measurable (consSpaceHD m) := by
          let e1 : ℝ × Space m ≃ᵐ ℝ × (Fin m → ℝ) :=
            (MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.toLp 2 (Fin m → ℝ)).symm
          let e2 : ℝ × (Fin m → ℝ) ≃ᵐ (Fin (m + 1) → ℝ) :=
            (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0).symm
          let e3 : (Fin (m + 1) → ℝ) ≃ᵐ Space (m + 1) := MeasurableEquiv.toLp 2 (Fin (m + 1) → ℝ)
          have he : ((e1.trans e2).trans e3 : ℝ × Space m → Space (m + 1)) = consSpaceHD m := by
            ext ⟨x₀, y⟩ i; refine Fin.cases rfl (fun _ => rfl) i
          rw [← he]; exact ((e1.trans e2).trans e3).measurable
        have hdiff_m : Measurable (fun p : ℝ × ℝ => p.2 ^ 2 - p.1 ^ 2) :=
          (measurable_snd.pow_const 2).sub (measurable_fst.pow_const 2)
        exact (measurable_snd.mul (hdiff_m.pow_const _)).smul
          (hF_rot_meas.comp (hcons_m.comp (measurable_fst.prodMk
            ((Real.continuous_sqrt.measurable.comp hdiff_m).smul measurable_const))))
      refine ⟨hmeas_sl.aestronglyMeasurable, ?_⟩
      rw [HasFiniteIntegral]
      have hS_meas : MeasurableSet {p : ℝ × ℝ | |p.1| < p.2} :=
        measurableSet_lt (continuous_abs.comp continuous_fst).measurable continuous_snd.measurable
      have hfin_aux : ∫⁻ p : ℝ × ℝ, Set.indicator {p : ℝ × ℝ | |p.1| < p.2}
          (fun p => ENNReal.ofReal (M ^ 2 * Cφ ^ 2 * r ^ (m - 1)) *
            ENNReal.ofReal (((1 + |p.2 - r|) ^ 3)⁻¹)) p ∂(volume.prod volume) < ⊤ := by
        rw [lintegral_prod_symm]
        swap
        · exact ((Measurable.const_mul ((((continuous_const.add (continuous_snd.sub continuous_const).abs).pow 3).inv₀
            (fun p => pow_ne_zero 3 (ne_of_gt (by
              dsimp only [Pi.add_apply, Pi.sub_apply]; linarith [abs_nonneg (p.2 - r)])))).measurable).ennreal_ofReal _).indicator hS_meas).aemeasurable
        have hstep : ∀ v : ℝ,
            (∫⁻ x₁ : ℝ, Set.indicator {p : ℝ × ℝ | |p.1| < p.2}
              (fun p => ENNReal.ofReal (M ^ 2 * Cφ ^ 2 * r ^ (m - 1)) *
                ENNReal.ofReal (((1 + |p.2 - r|) ^ 3)⁻¹)) (x₁, v)) ≤
            ENNReal.ofReal (2 * r * (M ^ 2 * Cφ ^ 2 * r ^ (m - 1))) * jbr (v - r) := by
          intro v
          by_cases hv : 0 < v
          · have hind : (fun x₁ : ℝ => Set.indicator {p : ℝ × ℝ | |p.1| < p.2}
                (fun p => ENNReal.ofReal (M ^ 2 * Cφ ^ 2 * r ^ (m - 1)) *
                  ENNReal.ofReal (((1 + |p.2 - r|) ^ 3)⁻¹)) (x₁, v)) =
                Set.indicator (Set.Ioo (-v) v) (fun _ =>
                  ENNReal.ofReal (M ^ 2 * Cφ ^ 2 * r ^ (m - 1)) * ENNReal.ofReal (((1 + |v - r|) ^ 3)⁻¹)) := by
              funext x₁; by_cases hx : |x₁| < v
              · have hx1 : (x₁, v) ∈ {p : ℝ × ℝ | |p.1| < p.2} := hx
                have hx' : x₁ ∈ Set.Ioo (-v) v := abs_lt.mp hx
                simp [Set.indicator_of_mem hx1, Set.indicator_of_mem hx']
              · have hx1 : (x₁, v) ∉ {p : ℝ × ℝ | |p.1| < p.2} := hx
                have hx' : x₁ ∉ Set.Ioo (-v) v := fun h => hx (abs_lt.mpr h)
                simp [Set.indicator_of_notMem hx1, Set.indicator_of_notMem hx']
            rw [hind, lintegral_indicator measurableSet_Ioo, setLIntegral_const, Real.volume_Ioo,
              show v - -v = 2 * v by ring]
            unfold jbr
            rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_mul (by positivity)]
            refine ENNReal.ofReal_le_ofReal ?_
            have hv_le : v ≤ r * (1 + |v - r|) := by
              nlinarith [le_abs_self (v - r), abs_nonneg (v - r), hP]
            have hpos3 : 0 < (1 + |v - r|) ^ 3 := by positivity
            have hpos2 : 0 < (1 + |v - r|) ^ 2 := by positivity
            have h1 : 2 * v * ((1 + |v - r|) ^ 3)⁻¹ ≤ 2 * r * ((1 + |v - r|) ^ 2)⁻¹ := by
              rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_le_div_iff₀ hpos3 hpos2]
              nlinarith [hv_le, show (1 + |v - r|) ^ 3 = (1 + |v - r|) * (1 + |v - r|) ^ 2 by ring]
            calc M ^ 2 * Cφ ^ 2 * r ^ (m - 1) * ((1 + |v - r|) ^ 3)⁻¹ * (2 * v)
                = M ^ 2 * Cφ ^ 2 * r ^ (m - 1) * (2 * v * ((1 + |v - r|) ^ 3)⁻¹) := by ring
              _ ≤ M ^ 2 * Cφ ^ 2 * r ^ (m - 1) * (2 * r * ((1 + |v - r|) ^ 2)⁻¹) :=
                  mul_le_mul_of_nonneg_left h1 (by positivity)
              _ = _ := by ring
          · have hzero : (fun x₁ : ℝ => Set.indicator {p : ℝ × ℝ | |p.1| < p.2}
                (fun p => ENNReal.ofReal (M ^ 2 * Cφ ^ 2 * r ^ (m - 1)) *
                  ENNReal.ofReal (((1 + |p.2 - r|) ^ 3)⁻¹)) (x₁, v)) = fun _ => 0 := by
              funext x₁
              have hnot : (x₁, v) ∉ {p : ℝ × ℝ | |p.1| < p.2} := by
                change ¬ |x₁| < v; linarith [abs_nonneg x₁]
              simp [Set.indicator_of_notMem hnot]
            rw [hzero, lintegral_zero]; exact zero_le
        refine lt_of_le_of_lt (lintegral_mono hstep) ?_
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, jbr_shift r]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top jbr_lt_top
      have hbound3 : ∫⁻ p in {p : ℝ × ℝ | |p.1| < p.2},
          ‖(p.2 * (p.2 ^ 2 - p.1 ^ 2) ^ (((m : ℝ) - 2) / 2)) •
            F_rot (consSpaceHD m (p.1, Real.sqrt (p.2 ^ 2 - p.1 ^ 2) • (θ : Space m)))‖ₑ
          ∂(volume.prod volume) ≤
          ∫⁻ p : ℝ × ℝ, Set.indicator {p : ℝ × ℝ | |p.1| < p.2}
            (fun p => ENNReal.ofReal (M ^ 2 * Cφ ^ 2 * r ^ (m - 1)) *
              ENNReal.ofReal (((1 + |p.2 - r|) ^ 3)⁻¹)) p
          ∂(volume.prod volume) := by
        rw [← lintegral_indicator hS_meas]
        refine lintegral_mono (fun p => ?_)
        by_cases hp : |p.1| < p.2
        · have hp_mem : p ∈ {p : ℝ × ℝ | |p.1| < p.2} := hp
          simp only [Set.indicator_of_mem hp_mem]
          have hp2 : 0 < p.2 := lt_of_le_of_lt (abs_nonneg _) hp
          have hsq_pos : 0 < p.2 ^ 2 - p.1 ^ 2 := by
            have : |p.1| ^ 2 < p.2 ^ 2 := pow_lt_pow_left₀ hp (abs_nonneg _) (by norm_num)
            rw [sq_abs] at this; linarith
          have hnorm_z : ‖consSpaceHD m (p.1, Real.sqrt (p.2 ^ 2 - p.1 ^ 2) • (θ : Space m))‖ = p.2 := by
            have hsq : ‖consSpaceHD m (p.1, Real.sqrt (p.2 ^ 2 - p.1 ^ 2) • (θ : Space m))‖ ^ 2 = p.2 ^ 2 := by
              rw [consSpaceHD_norm_sq, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
                hθ1, mul_one, Real.sq_sqrt hsq_pos.le]; ring
            exact (sq_eq_sq₀ (norm_nonneg _) hp2.le).mp hsq
          rw [← ofReal_norm_eq_eNorm_hd, norm_smul, Real.norm_eq_abs,
            abs_of_nonneg (mul_nonneg hp2.le (Real.rpow_nonneg hsq_pos.le _)),
            ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have hpow1 : (p.2 ^ 2 - p.1 ^ 2) ^ (((m : ℝ) - 2) / 2) ≤ p.2 ^ (m - 2) := by
            calc (p.2 ^ 2 - p.1 ^ 2) ^ (((m : ℝ) - 2) / 2)
                ≤ (p.2 ^ 2) ^ (((m : ℝ) - 2) / 2) :=
                  Real.rpow_le_rpow hsq_pos.le (by nlinarith [sq_nonneg p.1]) (by
                    have : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
                    linarith)
              _ = p.2 ^ (m - 2) := by
                  rw [← Real.rpow_natCast p.2 2, ← Real.rpow_mul hp2.le,
                    show ((2 : ℕ) : ℝ) * (((m : ℝ) - 2) / 2) = ((m - 2 : ℕ) : ℝ) by
                      rw [Nat.cast_sub (by omega)]; push_cast; ring, Real.rpow_natCast]
          have hpm1 : p.2 * (p.2 ^ 2 - p.1 ^ 2) ^ (((m : ℝ) - 2) / 2) ≤ p.2 ^ (m - 1) := by
            calc p.2 * (p.2 ^ 2 - p.1 ^ 2) ^ (((m : ℝ) - 2) / 2)
                ≤ p.2 * p.2 ^ (m - 2) := mul_le_mul_of_nonneg_left hpow1 hp2.le
              _ = p.2 ^ (m - 1) := by rw [← pow_succ', show m - 2 + 1 = m - 1 by omega]
          have hle_r : p.2 ^ (m - 1) ≤ r ^ (m - 1) * (1 + |p.2 - r|) ^ (m - 1) := by
            have : p.2 ≤ r * (1 + |p.2 - r|) := by
              have hprod : 0 ≤ (r - 1) * |p.2 - r| := mul_nonneg (by linarith) (abs_nonneg _)
              linarith [le_abs_self (p.2 - r)]
            calc p.2 ^ (m - 1) ≤ (r * (1 + |p.2 - r|)) ^ (m - 1) := pow_le_pow_left₀ hp2.le this _
              _ = r ^ (m - 1) * (1 + |p.2 - r|) ^ (m - 1) := mul_pow _ _ _
          have hFr3 : ‖F_rot (consSpaceHD m (p.1, Real.sqrt (p.2 ^ 2 - p.1 ^ 2) • (θ : Space m)))‖ ≤
              M ^ 2 * Cφ ^ 2 * ((1 + |p.2 - r|) ^ (m + 3))⁻¹ := by
            dsimp only [F_rot]
            rw [norm_mul, norm_mul, RCLike.norm_conj, norm_mul, hnorm_z]
            have ha := hφ_pow (m + 3) (p.2 - r) (by omega)
            have hb := hφ_pow 0 (‖consSpaceHD m (p.1, Real.sqrt (p.2 ^ 2 - p.1 ^ 2) • (θ : Space m)) - D₀ • e₀‖ - ρ) (by omega)
            simp only [pow_zero, inv_one, mul_one] at hb
            calc ‖g₁ _‖ * ‖profile (m + 1) χ (p.2 - r)‖ * (‖g₂ _‖ * ‖profile (m + 1) χ _‖)
                ≤ (M * (Cφ * ((1 + |p.2 - r|) ^ (m + 3))⁻¹)) * (M * Cφ) :=
                  mul_le_mul (mul_le_mul (hβ₁_bd _) ha (norm_nonneg _) (by linarith))
                    (mul_le_mul (hβ₂_bd _) hb (norm_nonneg _) (by linarith)) (by positivity) (by positivity)
              _ = _ := by ring
          have hpos_m3 : 0 < (1 + |p.2 - r|) ^ (m + 3) := by positivity
          have hpos_3 : 0 < (1 + |p.2 - r|) ^ 3 := by positivity
          have hle_inv : p.2 ^ (m - 1) * ((1 + |p.2 - r|) ^ (m + 3))⁻¹ ≤ r ^ (m - 1) * ((1 + |p.2 - r|) ^ 3)⁻¹ := by
            rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_le_div_iff₀ hpos_m3 hpos_3]
            have hpow_ge : (1 + |p.2 - r|) ^ (m - 1) * (1 + |p.2 - r|) ^ 3 ≤ (1 + |p.2 - r|) ^ (m + 3) := by
              rw [← pow_add]; exact pow_le_pow_right₀ (by linarith [abs_nonneg (p.2 - r)]) (by omega)
            calc p.2 ^ (m - 1) * (1 + |p.2 - r|) ^ 3
                ≤ r ^ (m - 1) * (1 + |p.2 - r|) ^ (m - 1) * (1 + |p.2 - r|) ^ 3 :=
                  mul_le_mul_of_nonneg_right hle_r hpos_3.le
              _ = r ^ (m - 1) * ((1 + |p.2 - r|) ^ (m - 1) * (1 + |p.2 - r|) ^ 3) := by ring
              _ ≤ r ^ (m - 1) * (1 + |p.2 - r|) ^ (m + 3) :=
                  mul_le_mul_of_nonneg_left hpow_ge (by positivity)
          calc (p.2 * (p.2 ^ 2 - p.1 ^ 2) ^ (((m : ℝ) - 2) / 2)) *
                  ‖F_rot (consSpaceHD m (p.1, Real.sqrt (p.2 ^ 2 - p.1 ^ 2) • (θ : Space m)))‖
              ≤ p.2 ^ (m - 1) * (M ^ 2 * Cφ ^ 2 * ((1 + |p.2 - r|) ^ (m + 3))⁻¹) :=
                mul_le_mul hpm1 hFr3 (norm_nonneg _) (pow_nonneg hp2.le _)
            _ = M ^ 2 * Cφ ^ 2 * (p.2 ^ (m - 1) * ((1 + |p.2 - r|) ^ (m + 3))⁻¹) := by ring
            _ ≤ M ^ 2 * Cφ ^ 2 * (r ^ (m - 1) * ((1 + |p.2 - r|) ^ 3)⁻¹) :=
                mul_le_mul_of_nonneg_left hle_inv (by positivity)
            _ = _ := by ring
        · have hp_nmem : p ∉ {p : ℝ × ℝ | |p.1| < p.2} := hp
          simp [Set.indicator_of_notMem hp_nmem]
      exact lt_of_le_of_lt hbound3 hfin_aux
    -- Apply `bipolar_integral`!
    rw [bipolar_integral hm hD₀_pos hF_rot_int hF_slice]
    -- Bound each fixed-`θ` double integral uniformly!
    have hθ_bound : ∀ θ : Metric.sphere (0 : Space m) 1,
        ‖∫ v in Set.Ioi (0 : ℝ),
          ∫ w in Set.Ioo |v - D₀| (v + D₀),
            let x₁ := (v ^ 2 - w ^ 2 + D₀ ^ 2) / (2 * D₀)
            let h := Real.sqrt (v ^ 2 - x₁ ^ 2)
            (((v * w / D₀) * h ^ (m - 2) : ℝ) : ℂ) *
              F_rot (consSpaceHD m (x₁, h • (θ : Space m)))‖ ≤
        (C2_out + C2_in) * M ^ 2 * D ^ (2 * J) *
          (r * ρ / D₀) ^ ((m : ℝ) / 2) * (1 + H) ^ (-((N + m : ℕ) : ℝ)) := by
      intro θ
      have hθ1 : ‖(θ : Space m)‖ = 1 := mem_sphere_zero_iff_norm.mp θ.2
      let x₁ (v w : ℝ) : ℝ := (v ^ 2 - w ^ 2 + D₀ ^ 2) / (2 * D₀)
      let h (v w : ℝ) : ℝ := Real.sqrt (v ^ 2 - x₁ v w ^ 2)
      let u₁ (v w : ℝ) : Space (m + 1) := consSpaceHD m (x₁ v w / v, (h v w / v) • (θ : Space m))
      let u₂ (v w : ℝ) : Space (m + 1) := consSpaceHD m ((x₁ v w - D₀) / w, (h v w / w) • (θ : Space m))
      let G (v w : ℝ) : ℂ :=
        (((v * w / D₀) * h v w ^ (m - 2) : ℝ) : ℂ) *
          ((g₁ (u₁ v w) * profile (m + 1) χ (v - r)) *
            starRingEnd ℂ (g₂ (u₂ v w) * profile (m + 1) χ (w - ρ)))
      -- On `v > 0` and `w ∈ Ioo |v - D₀| (v + D₀)`, the integrand equals `G v w`
      have hG_eq : ∀ v ∈ Set.Ioi (0 : ℝ), ∀ w ∈ Set.Ioo |v - D₀| (v + D₀),
          (((v * w / D₀) * h v w ^ (m - 2) : ℝ) : ℂ) *
            F_rot (consSpaceHD m (x₁ v w, h v w • (θ : Space m))) = G v w := by
        intro v hv w hw
        have hv0 : 0 < v := hv
        have hw0 : 0 < w := lt_of_le_of_lt (abs_nonneg _) hw.1
        have htri1 : 0 < v + w - D₀ := by linarith [(abs_lt.mp hw.1).1]
        have htri2 : 0 < D₀ + v - w := by linarith [hw.2]
        have htri3 : 0 < D₀ + w - v := by linarith [(abs_lt.mp hw.1).2]
        have hsq_nn : 0 ≤ v ^ 2 - x₁ v w ^ 2 := by
          have h1 := (bipolar_h_sq_eq_and_le (v := v) (w := w) (D := D₀) hD₀_pos htri1 htri2 htri3).1
          have ht0 : 0 ≤ v + w + D₀ := by linarith
          rw [h1]; positivity
        have hz_norm : ‖consSpaceHD m (x₁ v w, h v w • (θ : Space m))‖ = v := by
          have hsq : ‖consSpaceHD m (x₁ v w, h v w • (θ : Space m))‖ ^ 2 = v ^ 2 := by
            rw [consSpaceHD_norm_sq, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
              hθ1, mul_one, Real.sq_sqrt hsq_nn]; ring
          exact (sq_eq_sq₀ (norm_nonneg _) hv0.le).mp hsq
        have hzw_norm : ‖consSpaceHD m (x₁ v w, h v w • (θ : Space m)) - D₀ • e₀‖ = w := by
          have hsq : ‖consSpaceHD m (x₁ v w, h v w • (θ : Space m)) - D₀ • e₀‖ ^ 2 = w ^ 2 := by
            change ‖consSpaceHD m (x₁ v w, h v w • (θ : Space m)) -
              D₀ • EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ)‖ ^ 2 = w ^ 2
            rw [consSpaceHD_sub_e0_norm_sq, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
              hθ1, mul_one, Real.sq_sqrt hsq_nn]
            dsimp only [x₁]; field_simp [hD₀_pos.ne']; ring
          exact (sq_eq_sq₀ (norm_nonneg _) hw0.le).mp hsq
        have hu1_eq : v⁻¹ • consSpaceHD m (x₁ v w, h v w • (θ : Space m)) = u₁ v w := by
          ext i; refine Fin.cases ?_ ?_ i
          · simp [u₁, consSpaceHD, div_eq_inv_mul]
          · intro j; simp [u₁, consSpaceHD, div_eq_inv_mul, mul_assoc]
        have hu2_eq : w⁻¹ • (consSpaceHD m (x₁ v w, h v w • (θ : Space m)) - D₀ • e₀) = u₂ v w := by
          ext i; refine Fin.cases ?_ ?_ i
          · simp [u₂, e₀, consSpaceHD, div_eq_inv_mul]
          · intro j; simp [u₂, e₀, consSpaceHD, div_eq_inv_mul, mul_assoc]
        dsimp only [F_rot, G]
        rw [hz_norm, hzw_norm, hu1_eq, hu2_eq]
      have hrew : (∫ v in Set.Ioi (0 : ℝ), ∫ w in Set.Ioo |v - D₀| (v + D₀),
            (((v * w / D₀) * h v w ^ (m - 2) : ℝ) : ℂ) *
              F_rot (consSpaceHD m (x₁ v w, h v w • (θ : Space m)))) =
          ∫ v in Set.Ioi (0 : ℝ), ∫ w in Set.Ioo |v - D₀| (v + D₀), G v w := by
        refine setIntegral_congr_fun measurableSet_Ioi (fun v hv => ?_)
        exact setIntegral_congr_fun measurableSet_Ioo (fun w hw => hG_eq v hv w hw)
      rw [hrew]
      -- Core pointwise bound on `‖G v w‖` on the triangle region `v > 0`, `|v - D₀| < w < v + D₀`
      have hG_pt_base : ∀ v w : ℝ, 0 < v → w ∈ Set.Ioo |v - D₀| (v + D₀) →
          let δ := min (v + w - D₀) (min (D₀ + v - w) (D₀ + w - v))
          ‖G v w‖ ≤ (2 : ℝ) ^ (m - 2) * M ^ 2 * (r * ρ / D₀) ^ ((m : ℝ) / 2) *
            ((1 + |v - r|) ^ ((m : ℝ) / 2) * (1 + |w - ρ|) ^ ((m : ℝ) / 2)) *
            δ ^ (((m : ℝ) - 2) / 2) *
            ‖profile (m + 1) χ (v - r)‖ * ‖profile (m + 1) χ (w - ρ)‖ := by
        intro v w hv0 hw δ
        have hw0 : 0 < w := lt_of_le_of_lt (abs_nonneg _) hw.1
        have htri1 : 0 < v + w - D₀ := by linarith [(abs_lt.mp hw.1).1]
        have htri2 : 0 < D₀ + v - w := by linarith [hw.2]
        have htri3 : 0 < D₀ + w - v := by linarith [(abs_lt.mp hw.1).2]
        have hbh := bipolar_h_sq_eq_and_le (v := v) (w := w) (D := D₀) hD₀_pos htri1 htri2 htri3
        have hδ_pos : 0 < δ := hbh.2.1
        have hsq_nn : 0 ≤ v ^ 2 - x₁ v w ^ 2 := by
          have ht0 : 0 ≤ v + w + D₀ := by linarith
          rw [hbh.1]; positivity
        have hhm : (v * w / D₀) * h v w ^ (m - 2) ≤
            (2 : ℝ) ^ (m - 2) * (v * w / D₀) ^ ((m : ℝ) / 2) * δ ^ (((m : ℝ) - 2) / 2) := by
          have h1 : h v w ^ (m - 2) ≤ (4 * (v * w / D₀) * δ) ^ (((m : ℝ) - 2) / 2) := by
            dsimp only [h]
            rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast _ (m - 2), ← Real.rpow_mul hsq_nn,
              show (1 / 2 : ℝ) * ((m - 2 : ℕ) : ℝ) = ((m : ℝ) - 2) / 2 by
                rw [Nat.cast_sub (by omega)]; push_cast; ring]
            exact Real.rpow_le_rpow hsq_nn hbh.2.2.2.2.2 (by
              have : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
              linarith)
          have h4 : (4 : ℝ) ^ (((m : ℝ) - 2) / 2) = (2 : ℝ) ^ (m - 2) := by
            rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast 2 2,
              ← Real.rpow_mul (by norm_num),
              show ((2 : ℕ) : ℝ) * (((m : ℝ) - 2) / 2) = ((m - 2 : ℕ) : ℝ) by
                rw [Nat.cast_sub (by omega)]; push_cast; ring, Real.rpow_natCast]
          calc (v * w / D₀) * h v w ^ (m - 2)
              ≤ (v * w / D₀) * (4 * (v * w / D₀) * δ) ^ (((m : ℝ) - 2) / 2) :=
                mul_le_mul_of_nonneg_left h1 (by positivity)
            _ = (4 : ℝ) ^ (((m : ℝ) - 2) / 2) *
                  ((v * w / D₀) * (v * w / D₀) ^ (((m : ℝ) - 2) / 2)) * δ ^ (((m : ℝ) - 2) / 2) := by
                rw [Real.mul_rpow (by positivity) hδ_pos.le, Real.mul_rpow (by norm_num) (by positivity)]; ring
            _ = (2 : ℝ) ^ (m - 2) * (v * w / D₀) ^ ((m : ℝ) / 2) * δ ^ (((m : ℝ) - 2) / 2) := by
                rw [h4]
                have hp : (v * w / D₀) * (v * w / D₀) ^ (((m : ℝ) - 2) / 2) = (v * w / D₀) ^ ((m : ℝ) / 2) := by
                  conv_lhs => lhs; rw [← Real.rpow_one (v * w / D₀)]
                  rw [← Real.rpow_add (by positivity)]; congr 1; ring
                rw [hp]
        have hvw : (v * w / D₀) ^ ((m : ℝ) / 2) ≤
            (r * ρ / D₀) ^ ((m : ℝ) / 2) * ((1 + |v - r|) ^ ((m : ℝ) / 2) * (1 + |w - ρ|) ^ ((m : ℝ) / 2)) := by
          have hv_le : v ≤ r * (1 + |v - r|) := by
            have hprod : 0 ≤ (r - 1) * |v - r| := mul_nonneg (by linarith) (abs_nonneg _)
            linarith [le_abs_self (v - r)]
          have hw_le : w ≤ ρ * (1 + |w - ρ|) := by
            have hprod : 0 ≤ (ρ - 1) * |w - ρ| := mul_nonneg (by linarith) (abs_nonneg _)
            linarith [le_abs_self (w - ρ)]
          have hmul : v * w / D₀ ≤ (r * ρ / D₀) * ((1 + |v - r|) * (1 + |w - ρ|)) := by
            calc v * w / D₀ ≤ (r * (1 + |v - r|)) * (ρ * (1 + |w - ρ|)) / D₀ :=
                  div_le_div_of_nonneg_right (mul_le_mul hv_le hw_le hw0.le (by positivity)) hD₀_pos.le
              _ = _ := by ring
          calc (v * w / D₀) ^ ((m : ℝ) / 2)
              ≤ ((r * ρ / D₀) * ((1 + |v - r|) * (1 + |w - ρ|))) ^ ((m : ℝ) / 2) :=
                Real.rpow_le_rpow (by positivity) hmul (by positivity)
            _ = (r * ρ / D₀) ^ ((m : ℝ) / 2) * ((1 + |v - r|) * (1 + |w - ρ|)) ^ ((m : ℝ) / 2) :=
                Real.mul_rpow (by positivity) (by positivity)
            _ = _ := by rw [Real.mul_rpow (by positivity) (by positivity)]
        dsimp only [G]
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity),
          norm_mul, norm_mul, RCLike.norm_conj, norm_mul]
        calc (v * w / D₀) * h v w ^ (m - 2) *
                (‖g₁ (u₁ v w)‖ * ‖profile (m + 1) χ (v - r)‖ * (‖g₂ (u₂ v w)‖ * ‖profile (m + 1) χ (w - ρ)‖))
            ≤ ((2 : ℝ) ^ (m - 2) * (v * w / D₀) ^ ((m : ℝ) / 2) * δ ^ (((m : ℝ) - 2) / 2)) *
                (M * ‖profile (m + 1) χ (v - r)‖ * (M * ‖profile (m + 1) χ (w - ρ)‖)) :=
              mul_le_mul hhm
                (mul_le_mul (mul_le_mul_of_nonneg_right (hβ₁_bd _) (norm_nonneg _))
                  (mul_le_mul_of_nonneg_right (hβ₂_bd _) (norm_nonneg _)) (by positivity) (by positivity))
                (by positivity) (by positivity)
          _ ≤ ((2 : ℝ) ^ (m - 2) * ((r * ρ / D₀) ^ ((m : ℝ) / 2) *
                  ((1 + |v - r|) ^ ((m : ℝ) / 2) * (1 + |w - ρ|) ^ ((m : ℝ) / 2))) * δ ^ (((m : ℝ) - 2) / 2)) *
                (M * ‖profile (m + 1) χ (v - r)‖ * (M * ‖profile (m + 1) χ (w - ρ)‖)) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hvw (by positivity)) (by positivity))
                (by positivity)
          _ = _ := by ring
      -- Helper: if `‖G_sub v w‖ ≤ B * ((1 + |v - r|)^2)⁻¹ * ((1 + |w - ρ|)^2)⁻¹` for `v > 0, w ∈ Ioo |v-D₀| (v+D₀)`
      have hdouble_le : ∀ (A : ℝ → ℝ → ℂ) (B : ℝ), 0 ≤ B →
          (∀ v > 0, ∀ w ∈ Set.Ioo |v - D₀| (v + D₀),
            ‖A v w‖ ≤ B * ((1 + |v - r|) ^ 2)⁻¹ * ((1 + |w - ρ|) ^ 2)⁻¹) →
          ‖∫ v in Set.Ioi (0 : ℝ), ∫ w in Set.Ioo |v - D₀| (v + D₀), A v w‖ ≤ B * I₂ ^ 2 := by
        intro A B hB hA
        have hinner : ∀ v ∈ Set.Ioi (0 : ℝ),
            ‖∫ w in Set.Ioo |v - D₀| (v + D₀), A v w‖ ≤ B * ((1 + |v - r|) ^ 2)⁻¹ * I₂ := by
          intro v hv
          calc ‖∫ w in Set.Ioo |v - D₀| (v + D₀), A v w‖
              ≤ ∫ w in Set.Ioo |v - D₀| (v + D₀), ‖A v w‖ := norm_integral_le_integral_norm _
            _ ≤ ∫ w in Set.Ioo |v - D₀| (v + D₀), B * ((1 + |v - r|) ^ 2)⁻¹ * ((1 + |w - ρ|) ^ 2)⁻¹ := by
                by_cases hAi : IntegrableOn (fun w => ‖A v w‖) (Set.Ioo |v - D₀| (v + D₀)) volume
                · exact setIntegral_mono_on hAi ((hI2_int.comp_sub_right ρ).const_mul _).integrableOn
                    measurableSet_Ioo (fun w hw => hA v hv w hw)
                · rw [integral_undef hAi]
                  exact setIntegral_nonneg measurableSet_Ioo (fun _ _ => by positivity)
            _ ≤ ∫ w : ℝ, B * ((1 + |v - r|) ^ 2)⁻¹ * ((1 + |w - ρ|) ^ 2)⁻¹ :=
                setIntegral_le_integral ((hI2_int.comp_sub_right ρ).const_mul _)
                  (Filter.Eventually.of_forall (fun _ => by positivity))
            _ = B * ((1 + |v - r|) ^ 2)⁻¹ * I₂ := by rw [integral_const_mul, hI2_shift ρ]
        calc ‖∫ v in Set.Ioi (0 : ℝ), ∫ w in Set.Ioo |v - D₀| (v + D₀), A v w‖
            ≤ ∫ v in Set.Ioi (0 : ℝ), ‖∫ w in Set.Ioo |v - D₀| (v + D₀), A v w‖ :=
              norm_integral_le_integral_norm _
          _ ≤ ∫ v in Set.Ioi (0 : ℝ), B * ((1 + |v - r|) ^ 2)⁻¹ * I₂ := by
              by_cases hVi : IntegrableOn (fun v => ‖∫ w in Set.Ioo |v - D₀| (v + D₀), A v w‖)
                  (Set.Ioi (0 : ℝ)) volume
              · exact setIntegral_mono_on hVi
                  (((hI2_int.comp_sub_right r).const_mul B).mul_const I₂).integrableOn
                  measurableSet_Ioi hinner
              · rw [integral_undef hVi]
                exact setIntegral_nonneg measurableSet_Ioi (fun _ _ => by positivity)
          _ ≤ ∫ v : ℝ, B * ((1 + |v - r|) ^ 2)⁻¹ * I₂ :=
              setIntegral_le_integral (((hI2_int.comp_sub_right r).const_mul B).mul_const I₂)
                (Filter.Eventually.of_forall (fun _ => by positivity))
          _ = B * I₂ ^ 2 := by rw [integral_mul_const, integral_const_mul, hI2_shift r]; ring
      -- Helper: pointwise bound whenever `δ ≤ 11 * (1 + |v - r|) * (1 + |w - ρ|)` and `1 + H ≤ cH * (1 + |v - r|) * (1 + |w - ρ|)`
      have hG_tail_pt : ∀ (v w cH : ℝ), 0 < v → w ∈ Set.Ioo |v - D₀| (v + D₀) → 1 ≤ cH →
          min (v + w - D₀) (min (D₀ + v - w) (D₀ + w - v)) ≤ 11 * (1 + |v - r|) * (1 + |w - ρ|) →
          1 + H ≤ cH * (1 + |v - r|) * (1 + |w - ρ|) →
          ‖G v w‖ ≤ (2 : ℝ) ^ (m - 2) * (11 : ℝ) ^ m * cH ^ (N + m) * Cφ ^ 2 * M ^ 2 *
            (r * ρ / D₀) ^ ((m : ℝ) / 2) * (1 + H) ^ (-((N + m : ℕ) : ℝ)) *
            ((1 + |v - r|) ^ 2)⁻¹ * ((1 + |w - ρ|) ^ 2)⁻¹ := by
        intro v w cH hv0 hw hcH hδ_le hH_le
        have hbase := hG_pt_base v w hv0 hw
        set δ := min (v + w - D₀) (min (D₀ + v - w) (D₀ + w - v))
        have hδ_nn : 0 ≤ δ := by
          have htri1 : 0 < v + w - D₀ := by linarith [(abs_lt.mp hw.1).1]
          have htri2 : 0 < D₀ + v - w := by linarith [hw.2]
          have htri3 : 0 < D₀ + w - v := by linarith [(abs_lt.mp hw.1).2]
          exact (le_min htri1.le (le_min htri2.le htri3.le))
        have hm2_nn : 0 ≤ ((m : ℝ) - 2) / 2 := by
          have : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
          linarith
        have hδ_pow : δ ^ (((m : ℝ) - 2) / 2) ≤
            (11 : ℝ) ^ m * (1 + |v - r|) ^ (((m : ℝ) - 2) / 2) * (1 + |w - ρ|) ^ (((m : ℝ) - 2) / 2) := by
          calc δ ^ (((m : ℝ) - 2) / 2)
              ≤ (11 * (1 + |v - r|) * (1 + |w - ρ|)) ^ (((m : ℝ) - 2) / 2) :=
                Real.rpow_le_rpow hδ_nn hδ_le hm2_nn
            _ = (11 : ℝ) ^ (((m : ℝ) - 2) / 2) * (1 + |v - r|) ^ (((m : ℝ) - 2) / 2) *
                  (1 + |w - ρ|) ^ (((m : ℝ) - 2) / 2) := by
                rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by norm_num) (by positivity)]
            _ ≤ (11 : ℝ) ^ (m : ℝ) * (1 + |v - r|) ^ (((m : ℝ) - 2) / 2) *
                  (1 + |w - ρ|) ^ (((m : ℝ) - 2) / 2) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                  (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)) (by positivity)) (by positivity)
            _ = _ := by rw [Real.rpow_natCast]
        have hv_comb : (1 + |v - r|) ^ ((m : ℝ) / 2) * (1 + |v - r|) ^ (((m : ℝ) - 2) / 2) ≤
            (1 + |v - r|) ^ m := by
          rw [← Real.rpow_add (by positivity), ← Real.rpow_natCast]
          exact Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg (v - r)]) (by linarith)
        have hw_comb : (1 + |w - ρ|) ^ ((m : ℝ) / 2) * (1 + |w - ρ|) ^ (((m : ℝ) - 2) / 2) ≤
            (1 + |w - ρ|) ^ m := by
          rw [← Real.rpow_add (by positivity), ← Real.rpow_natCast]
          exact Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg (w - ρ)]) (by linarith)
        have hφv := hφ_pow (N + 2 * m + 2) (v - r) (by omega)
        have hφw := hφ_pow (N + 2 * m + 2) (w - ρ) (by omega)
        have hH_pow : ((1 + |v - r|) ^ (N + m))⁻¹ * ((1 + |w - ρ|) ^ (N + m))⁻¹ ≤
            cH ^ (N + m) * (1 + H) ^ (-((N + m : ℕ) : ℝ)) := by
          rw [Real.rpow_neg (by linarith), Real.rpow_natCast, ← mul_inv, ← mul_pow]
          have hpos2 : 0 < (1 + H) ^ (N + m) := by positivity
          have hpos3 : 0 < ((1 + |v - r|) * (1 + |w - ρ|)) ^ (N + m) := by positivity
          have hle : (1 + H) ^ (N + m) ≤ cH ^ (N + m) * ((1 + |v - r|) * (1 + |w - ρ|)) ^ (N + m) := by
            rw [← mul_pow]; exact pow_le_pow_left₀ (by linarith) (by linarith) _
          rw [← div_eq_mul_inv, le_div_iff₀ hpos2, inv_mul_eq_div, div_le_iff₀ hpos3]
          linarith
        have hv_simp : (1 + |v - r|) ^ m * ((1 + |v - r|) ^ (N + 2 * m + 2))⁻¹ =
            ((1 + |v - r|) ^ (N + m))⁻¹ * ((1 + |v - r|) ^ 2)⁻¹ := by
          have hne : (1 + |v - r|) ≠ 0 := by positivity
          rw [show N + 2 * m + 2 = m + (N + m) + 2 by omega, pow_add, pow_add]
          field_simp [hne]
        have hw_simp : (1 + |w - ρ|) ^ m * ((1 + |w - ρ|) ^ (N + 2 * m + 2))⁻¹ =
            ((1 + |w - ρ|) ^ (N + m))⁻¹ * ((1 + |w - ρ|) ^ 2)⁻¹ := by
          have hne : (1 + |w - ρ|) ≠ 0 := by positivity
          rw [show N + 2 * m + 2 = m + (N + m) + 2 by omega, pow_add, pow_add]
          field_simp [hne]
        calc ‖G v w‖
            ≤ (2 : ℝ) ^ (m - 2) * M ^ 2 * (r * ρ / D₀) ^ ((m : ℝ) / 2) *
                ((1 + |v - r|) ^ ((m : ℝ) / 2) * (1 + |w - ρ|) ^ ((m : ℝ) / 2)) *
                ((11 : ℝ) ^ m * (1 + |v - r|) ^ (((m : ℝ) - 2) / 2) * (1 + |w - ρ|) ^ (((m : ℝ) - 2) / 2)) *
                (Cφ * ((1 + |v - r|) ^ (N + 2 * m + 2))⁻¹) * (Cφ * ((1 + |w - ρ|) ^ (N + 2 * m + 2))⁻¹) := by
              refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hδ_pow (by positivity)) hφv (norm_nonneg _) (by positivity))
                hφw (norm_nonneg _) (by positivity) |>.trans' hbase
          _ = (2 : ℝ) ^ (m - 2) * (11 : ℝ) ^ m * Cφ ^ 2 * M ^ 2 * (r * ρ / D₀) ^ ((m : ℝ) / 2) *
                (((1 + |v - r|) ^ ((m : ℝ) / 2) * (1 + |v - r|) ^ (((m : ℝ) - 2) / 2)) *
                  ((1 + |v - r|) ^ (N + 2 * m + 2))⁻¹) *
                (((1 + |w - ρ|) ^ ((m : ℝ) / 2) * (1 + |w - ρ|) ^ (((m : ℝ) - 2) / 2)) *
                  ((1 + |w - ρ|) ^ (N + 2 * m + 2))⁻¹) := by ring
          _ ≤ (2 : ℝ) ^ (m - 2) * (11 : ℝ) ^ m * Cφ ^ 2 * M ^ 2 * (r * ρ / D₀) ^ ((m : ℝ) / 2) *
                ((1 + |v - r|) ^ m * ((1 + |v - r|) ^ (N + 2 * m + 2))⁻¹) *
                ((1 + |w - ρ|) ^ m * ((1 + |w - ρ|) ^ (N + 2 * m + 2))⁻¹) :=
              mul_le_mul
                (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hv_comb (by positivity)) (by positivity))
                (mul_le_mul_of_nonneg_right hw_comb (by positivity)) (by positivity) (by positivity)
          _ = (2 : ℝ) ^ (m - 2) * (11 : ℝ) ^ m * Cφ ^ 2 * M ^ 2 * (r * ρ / D₀) ^ ((m : ℝ) / 2) *
                (((1 + |v - r|) ^ (N + m))⁻¹ * ((1 + |w - ρ|) ^ (N + m))⁻¹) *
                ((1 + |v - r|) ^ 2)⁻¹ * ((1 + |w - ρ|) ^ 2)⁻¹ := by
              rw [hv_simp, hw_simp]; ring
          _ ≤ (2 : ℝ) ^ (m - 2) * (11 : ℝ) ^ m * Cφ ^ 2 * M ^ 2 * (r * ρ / D₀) ^ ((m : ℝ) / 2) *
                (cH ^ (N + m) * (1 + H) ^ (-((N + m : ℕ) : ℝ))) *
                ((1 + |v - r|) ^ 2)⁻¹ * ((1 + |w - ρ|) ^ 2)⁻¹ :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hH_pow (by positivity)) (by positivity)) (by positivity)
          _ = _ := by ring
      -- Subcase 2a vs 2b: does `(r, ρ, D₀)` satisfy `10 < H` AND strict triangle inequality?
      by_cases hcore_case : 10 < H ∧ 0 < r + ρ - D₀ ∧ 0 < D₀ + r - ρ ∧ 0 < D₀ + ρ - r
      · -- **Subcase 2b: strict triangle inequality & `H > 10` — split into inner core + outer tail!**
        rcases hcore_case with ⟨hH10, htr1, htr2, htr3⟩
        have hH_le1 : H ≤ r + ρ - D₀ :=
          (min_le_left _ _).trans_eq (abs_of_pos htr1)
        have hH_le2 : H ≤ D₀ + r - ρ :=
          (min_le_right _ _).trans ((min_le_left _ _).trans_eq (abs_of_pos htr2))
        have hH_le3 : H ≤ D₀ + ρ - r :=
          (min_le_right _ _).trans ((min_le_right _ _).trans_eq (abs_of_pos htr3))
        have hHr : H ≤ r := by linarith
        have hHρ : H ≤ ρ := by linarith
        have hHD₀ : H ≤ D₀ := by linarith
        have hHmin : min (r + ρ - D₀) (min (D₀ + r - ρ) (D₀ + ρ - r)) ≤ H := by
          dsimp only [H]; rw [abs_of_pos htr1, abs_of_pos htr2, abs_of_pos htr3]
        let η : ContDiffBump (0 : ℝ) := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩
        let G_in (v w : ℝ) : ℂ :=
          if |w - ρ| ≤ H / 4 ∧ v ∈ Set.Ioo (r - H / 3) (r + H / 3) then
            ((η ((v - r) / H) : ℝ) : ℂ) * G v w
          else 0
        let G_out (v w : ℝ) : ℂ := G v w - G_in v w
        let S_tri : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.1 ∧ |p.1 - D₀| < p.2 ∧ p.2 < p.1 + D₀}
        have hStri_meas : MeasurableSet S_tri :=
          (measurableSet_lt measurable_const measurable_fst).inter
            ((measurableSet_lt (continuous_abs.measurable.comp (measurable_fst.sub_const D₀)) measurable_snd).inter
              (measurableSet_lt measurable_snd (measurable_fst.add_const D₀)))
        have hG_meas_prod : Measurable (fun p : ℝ × ℝ => G p.1 p.2) := by
          have hprof_m : Measurable (profile (m + 1) χ) := profile_measurable (m + 1) hχ1.continuous
          have hx1_m : Measurable (fun p : ℝ × ℝ => x₁ p.1 p.2) :=
            (((measurable_fst.pow_const 2).sub (measurable_snd.pow_const 2)).add_const (D₀ ^ 2)).div_const (2 * D₀)
          have hh_m : Measurable (fun p : ℝ × ℝ => h p.1 p.2) :=
            Real.continuous_sqrt.measurable.comp ((measurable_fst.pow_const 2).sub (hx1_m.pow_const 2))
          have hcons_m : Measurable (consSpaceHD m) := by
            let e1 : ℝ × Space m ≃ᵐ ℝ × (Fin m → ℝ) :=
              (MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.toLp 2 (Fin m → ℝ)).symm
            let e2 : ℝ × (Fin m → ℝ) ≃ᵐ (Fin (m + 1) → ℝ) :=
              (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0).symm
            let e3 : (Fin (m + 1) → ℝ) ≃ᵐ Space (m + 1) := MeasurableEquiv.toLp 2 (Fin (m + 1) → ℝ)
            have he : ((e1.trans e2).trans e3 : ℝ × Space m → Space (m + 1)) = consSpaceHD m := by
              ext ⟨x₀, y⟩ i; refine Fin.cases rfl (fun _ => rfl) i
            rw [← he]; exact ((e1.trans e2).trans e3).measurable
          have hu1_m : Measurable (fun p : ℝ × ℝ => u₁ p.1 p.2) :=
            hcons_m.comp ((hx1_m.div measurable_fst).prodMk ((hh_m.div measurable_fst).smul measurable_const))
          have hu2_m : Measurable (fun p : ℝ × ℝ => u₂ p.1 p.2) :=
            hcons_m.comp (((hx1_m.sub_const D₀).div measurable_snd).prodMk
              ((hh_m.div measurable_snd).smul measurable_const))
          exact (Complex.continuous_ofReal.measurable.comp
              (((measurable_fst.mul measurable_snd).div_const D₀).mul (hh_m.pow_const (m - 2)))).mul
            (((hg₁_cd.continuous.measurable.comp hu1_m).mul (hprof_m.comp (measurable_fst.sub_const r))).mul
              (Complex.continuous_conj.measurable.comp
                ((hg₂_cd.continuous.measurable.comp hu2_m).mul (hprof_m.comp (measurable_snd.sub_const ρ)))))
        have hGin_meas_prod : Measurable (fun p : ℝ × ℝ => G_in p.1 p.2) := by
          have hset : MeasurableSet {p : ℝ × ℝ | |p.2 - ρ| ≤ H / 4 ∧ p.1 ∈ Set.Ioo (r - H / 3) (r + H / 3)} :=
            (measurableSet_le (continuous_abs.measurable.comp (measurable_snd.sub_const ρ)) measurable_const).inter
              (measurableSet_Ioo.preimage measurable_fst)
          have hη_m : Measurable (fun p : ℝ × ℝ => ((η ((p.1 - r) / H) : ℝ) : ℂ)) :=
            Complex.continuous_ofReal.measurable.comp
              (η.continuous.measurable.comp ((measurable_fst.sub_const r).div_const H))
          exact Measurable.ite hset (hη_m.mul hG_meas_prod) measurable_const
        -- Rough integrability of `G` (and hence `G_in`, `G_out`) on `S_tri`
        let B_rough : ℝ := (2 : ℝ) ^ (m - 2) * (1 + H) ^ m * Cφ ^ 2 * M ^ 2 * (r * ρ / D₀) ^ ((m : ℝ) / 2)
        have hG_rough_pt : ∀ p ∈ S_tri,
            ‖G p.1 p.2‖ ≤ B_rough * ((1 + |p.1 - r|) ^ 2)⁻¹ * ((1 + |p.2 - ρ|) ^ 2)⁻¹ := by
          intro ⟨v, w⟩ ⟨hv, hw1, hw2⟩
          have hw : w ∈ Set.Ioo |v - D₀| (v + D₀) := ⟨hw1, hw2⟩
          have hbase := hG_pt_base v w hv hw
          set δ := min (v + w - D₀) (min (D₀ + v - w) (D₀ + w - v))
          have hδ_nn : 0 ≤ δ := by
            have htri1 : 0 < v + w - D₀ := by linarith [(abs_lt.mp hw1).1]
            have htri2 : 0 < D₀ + v - w := by linarith [hw2]
            have htri3 : 0 < D₀ + w - v := by linarith [(abs_lt.mp hw1).2]
            exact le_min htri1.le (le_min htri2.le htri3.le)
          have hδ_le_H : δ ≤ (1 + H) * (1 + |v - r|) * (1 + |w - ρ|) := by
            have h1 : δ ≤ H + |v - r| + |w - ρ| := by
              have ha : v + w - D₀ ≤ (r + ρ - D₀) + |v - r| + |w - ρ| := by
                linarith [le_abs_self (v - r), le_abs_self (w - ρ)]
              have hb : D₀ + v - w ≤ (D₀ + r - ρ) + |v - r| + |w - ρ| := by
                linarith [le_abs_self (v - r), neg_le_abs (w - ρ)]
              have hc : D₀ + w - v ≤ (D₀ + ρ - r) + |v - r| + |w - ρ| := by
                linarith [neg_le_abs (v - r), le_abs_self (w - ρ)]
              rcases le_total (r + ρ - D₀) (min (D₀ + r - ρ) (D₀ + ρ - r)) with hm1 | hm1
              · rw [min_eq_left hm1] at hHmin; exact (min_le_left _ _).trans (by linarith)
              · rw [min_eq_right hm1] at hHmin
                rcases le_total (D₀ + r - ρ) (D₀ + ρ - r) with hm2 | hm2
                · rw [min_eq_left hm2] at hHmin; exact (min_le_right _ _).trans ((min_le_left _ _).trans (by linarith))
                · rw [min_eq_right hm2] at hHmin; exact (min_le_right _ _).trans ((min_le_right _ _).trans (by linarith))
            have hprod1 : 0 ≤ H * |v - r| := mul_nonneg hH_nn (abs_nonneg _)
            have hprod2 : 0 ≤ H * |w - ρ| := mul_nonneg hH_nn (abs_nonneg _)
            have hprod3 : 0 ≤ (1 + H) * (|v - r| * |w - ρ|) := mul_nonneg (by linarith) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
            linarith [h1, abs_nonneg (v - r), abs_nonneg (w - ρ)]
          have hm2_nn : 0 ≤ ((m : ℝ) - 2) / 2 := by
            have : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
            linarith
          have hδ_pow : δ ^ (((m : ℝ) - 2) / 2) ≤
              (1 + H) ^ m * (1 + |v - r|) ^ (((m : ℝ) - 2) / 2) * (1 + |w - ρ|) ^ (((m : ℝ) - 2) / 2) := by
            calc δ ^ (((m : ℝ) - 2) / 2)
                ≤ ((1 + H) * (1 + |v - r|) * (1 + |w - ρ|)) ^ (((m : ℝ) - 2) / 2) :=
                  Real.rpow_le_rpow hδ_nn hδ_le_H hm2_nn
              _ = (1 + H) ^ (((m : ℝ) - 2) / 2) * (1 + |v - r|) ^ (((m : ℝ) - 2) / 2) *
                    (1 + |w - ρ|) ^ (((m : ℝ) - 2) / 2) := by
                  rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by linarith) (by positivity)]
              _ ≤ (1 + H) ^ (m : ℝ) * (1 + |v - r|) ^ (((m : ℝ) - 2) / 2) *
                    (1 + |w - ρ|) ^ (((m : ℝ) - 2) / 2) :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                    (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)) (by positivity)) (by positivity)
              _ = _ := by rw [Real.rpow_natCast]
          have hv_c : (1 + |v - r|) ^ ((m : ℝ) / 2) * (1 + |v - r|) ^ (((m : ℝ) - 2) / 2) ≤ (1 + |v - r|) ^ m := by
            rw [← Real.rpow_add (by positivity), ← Real.rpow_natCast]
            exact Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg (v - r)]) (by linarith)
          have hw_c : (1 + |w - ρ|) ^ ((m : ℝ) / 2) * (1 + |w - ρ|) ^ (((m : ℝ) - 2) / 2) ≤ (1 + |w - ρ|) ^ m := by
            rw [← Real.rpow_add (by positivity), ← Real.rpow_natCast]
            exact Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg (w - ρ)]) (by linarith)
          have hφv := hφ_pow (m + 2) (v - r) (by omega)
          have hφw := hφ_pow (m + 2) (w - ρ) (by omega)
          have hv_s : (1 + |v - r|) ^ m * ((1 + |v - r|) ^ (m + 2))⁻¹ = ((1 + |v - r|) ^ 2)⁻¹ := by
            have hne : (1 + |v - r|) ≠ 0 := by positivity
            rw [pow_add]; field_simp [hne]
          have hw_s : (1 + |w - ρ|) ^ m * ((1 + |w - ρ|) ^ (m + 2))⁻¹ = ((1 + |w - ρ|) ^ 2)⁻¹ := by
            have hne : (1 + |w - ρ|) ≠ 0 := by positivity
            rw [pow_add]; field_simp [hne]
          calc ‖G v w‖
              ≤ (2 : ℝ) ^ (m - 2) * M ^ 2 * (r * ρ / D₀) ^ ((m : ℝ) / 2) *
                  ((1 + |v - r|) ^ ((m : ℝ) / 2) * (1 + |w - ρ|) ^ ((m : ℝ) / 2)) *
                  ((1 + H) ^ m * (1 + |v - r|) ^ (((m : ℝ) - 2) / 2) * (1 + |w - ρ|) ^ (((m : ℝ) - 2) / 2)) *
                  (Cφ * ((1 + |v - r|) ^ (m + 2))⁻¹) * (Cφ * ((1 + |w - ρ|) ^ (m + 2))⁻¹) :=
                (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hδ_pow (by positivity)) hφv (norm_nonneg _) (by positivity))
                  hφw (norm_nonneg _) (by positivity)).trans' hbase
            _ = B_rough * (((1 + |v - r|) ^ ((m : ℝ) / 2) * (1 + |v - r|) ^ (((m : ℝ) - 2) / 2)) *
                    ((1 + |v - r|) ^ (m + 2))⁻¹) *
                  (((1 + |w - ρ|) ^ ((m : ℝ) / 2) * (1 + |w - ρ|) ^ (((m : ℝ) - 2) / 2)) *
                    ((1 + |w - ρ|) ^ (m + 2))⁻¹) := by dsimp only [B_rough]; ring
            _ ≤ B_rough * ((1 + |v - r|) ^ m * ((1 + |v - r|) ^ (m + 2))⁻¹) *
                  ((1 + |w - ρ|) ^ m * ((1 + |w - ρ|) ^ (m + 2))⁻¹) :=
                mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hv_c (by positivity)) (by positivity))
                  (mul_le_mul_of_nonneg_right hw_c (by positivity)) (by positivity) (by positivity)
            _ = _ := by rw [hv_s, hw_s]
        have hdom_prod : Integrable (fun p : ℝ × ℝ => B_rough * ((1 + |p.1 - r|) ^ 2)⁻¹ * ((1 + |p.2 - ρ|) ^ 2)⁻¹)
            (volume.prod volume) := by
          have h1 : Integrable (fun v : ℝ => B_rough * ((1 + |v - r|) ^ 2)⁻¹) volume :=
            (hI2_int.comp_sub_right r).const_mul B_rough
          have h2 : Integrable (fun w : ℝ => ((1 + |w - ρ|) ^ 2)⁻¹) volume := hI2_int.comp_sub_right ρ
          exact h1.mul_prod h2
        have hG_ind_int : Integrable (Set.indicator S_tri (fun p : ℝ × ℝ => G p.1 p.2)) (volume.prod volume) := by
          refine hdom_prod.mono' (hG_meas_prod.indicator hStri_meas).aestronglyMeasurable
            (Filter.Eventually.of_forall (fun p => ?_))
          by_cases hp : p ∈ S_tri
          · rw [Set.indicator_of_mem hp]; exact hG_rough_pt p hp
          · rw [Set.indicator_of_notMem hp, norm_zero]; positivity
        have hGin_le_G : ∀ v w, ‖G_in v w‖ ≤ ‖G v w‖ := fun v w => by
          dsimp only [G_in]; split_ifs
          · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg η.nonneg]
            exact mul_le_of_le_one_left (norm_nonneg _) η.le_one
          · simp
        have hGin_ind_int : Integrable (Set.indicator S_tri (fun p : ℝ × ℝ => G_in p.1 p.2)) (volume.prod volume) := by
          refine hdom_prod.mono' (hGin_meas_prod.indicator hStri_meas).aestronglyMeasurable
            (Filter.Eventually.of_forall (fun p => ?_))
          by_cases hp : p ∈ S_tri
          · rw [Set.indicator_of_mem hp]; exact (hGin_le_G p.1 p.2).trans (hG_rough_pt p hp)
          · rw [Set.indicator_of_notMem hp, norm_zero]; positivity
        have hGout_ind_int : Integrable (Set.indicator S_tri (fun p : ℝ × ℝ => G_out p.1 p.2)) (volume.prod volume) := by
          have heq : Set.indicator S_tri (fun p : ℝ × ℝ => G_out p.1 p.2) =
              Set.indicator S_tri (fun p : ℝ × ℝ => G p.1 p.2) -
              Set.indicator S_tri (fun p : ℝ × ℝ => G_in p.1 p.2) := by
            funext p; by_cases hp : p ∈ S_tri <;> simp [G_out, hp]
          rw [heq]; exact hG_ind_int.sub hGin_ind_int
        have hiter_eq : ∀ (A : ℝ → ℝ → ℂ),
            Integrable (Set.indicator S_tri (fun p : ℝ × ℝ => A p.1 p.2)) (volume.prod volume) →
            (∫ v in Set.Ioi (0 : ℝ), ∫ w in Set.Ioo |v - D₀| (v + D₀), A v w) =
              ∫ p : ℝ × ℝ, Set.indicator S_tri (fun p : ℝ × ℝ => A p.1 p.2) p := by
          intro A hAi
          rw [Measure.volume_eq_prod, integral_prod _ hAi, ← integral_indicator measurableSet_Ioi]
          refine integral_congr_ae (Filter.Eventually.of_forall (fun v => ?_))
          by_cases hv : 0 < v
          · rw [Set.indicator_of_mem hv, ← integral_indicator measurableSet_Ioo]
            refine integral_congr_ae (Filter.Eventually.of_forall (fun w => ?_))
            by_cases hw : w ∈ Set.Ioo |v - D₀| (v + D₀)
            · have hp : (v, w) ∈ S_tri := ⟨hv, hw.1, hw.2⟩
              simp [Set.indicator_of_mem hw, Set.indicator_of_mem hp]
            · have hp : (v, w) ∉ S_tri := fun h => hw ⟨h.2.1, h.2.2⟩
              simp [Set.indicator_of_notMem hw, Set.indicator_of_notMem hp]
          · rw [Set.indicator_of_notMem hv]
            symm
            refine integral_eq_zero_of_ae (Filter.Eventually.of_forall (fun w => ?_))
            have hp : (v, w) ∉ S_tri := fun h => hv h.1
            simp [Set.indicator_of_notMem hp]
        have hsplit_int : (∫ v in Set.Ioi (0 : ℝ), ∫ w in Set.Ioo |v - D₀| (v + D₀), G v w) =
            (∫ v in Set.Ioi (0 : ℝ), ∫ w in Set.Ioo |v - D₀| (v + D₀), G_out v w) +
            (∫ v in Set.Ioi (0 : ℝ), ∫ w in Set.Ioo |v - D₀| (v + D₀), G_in v w) := by
          rw [hiter_eq G hG_ind_int, hiter_eq G_out hGout_ind_int, hiter_eq G_in hGin_ind_int,
            Measure.volume_eq_prod, ← integral_add hGout_ind_int hGin_ind_int]
          refine integral_congr_ae (Filter.Eventually.of_forall (fun p => ?_))
          by_cases hp : p ∈ S_tri <;> simp [G_out, hp]
        rw [hsplit_int]
        refine (norm_add_le _ _).trans ?_
        -- (i) Bound `G_out`
        have hGout_norm_le : ∀ v > 0, ∀ w ∈ Set.Ioo |v - D₀| (v + D₀),
            ‖G_out v w‖ ≤ (2 : ℝ) ^ (m - 2) * (11 : ℝ) ^ (N + 2 * m) * Cφ ^ 2 * M ^ 2 *
              (r * ρ / D₀) ^ ((m : ℝ) / 2) * (1 + H) ^ (-((N + m : ℕ) : ℝ)) *
              ((1 + |v - r|) ^ 2)⁻¹ * ((1 + |w - ρ|) ^ 2)⁻¹ := by
          intro v hv w hw
          by_cases hzero : |w - ρ| ≤ H / 4 ∧ |v - r| ≤ H / 8
          · have hv_in : v ∈ Set.Ioo (r - H / 3) (r + H / 3) :=
              ⟨by linarith [(abs_le.mp hzero.2).1], by linarith [(abs_le.mp hzero.2).2]⟩
            have hη1 : η ((v - r) / H) = 1 := by
              refine η.one_of_mem_closedBall ?_
              rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_div, abs_of_pos (by linarith : 0 < H)]
              dsimp only [η]
              exact (div_le_iff₀ (by linarith : 0 < H)).mpr (by linarith [hzero.2])
            have h0 : G_out v w = 0 := by
              dsimp only [G_out, G_in]
              rw [if_pos ⟨hzero.1, hv_in⟩, hη1]; simp
            rw [h0, norm_zero]; positivity
          · have hfar : H / 8 < max |v - r| |w - ρ| := by
              by_contra hle; push_neg at hle
              exact hzero ⟨by linarith [le_max_right |v - r| |w - ρ|], (le_max_left |v - r| |w - ρ|).trans hle⟩
            have hGout_le : ‖G_out v w‖ ≤ ‖G v w‖ := by
              dsimp only [G_out, G_in]
              split_ifs
              · have h1 : G v w - ((η ((v - r) / H) : ℝ) : ℂ) * G v w =
                    (((1 - η ((v - r) / H) : ℝ) : ℂ)) * G v w := by push_cast; ring
                rw [h1, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr η.le_one)]
                exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [η.nonneg (x := (v - r) / H)])
              · simp
            have hH_le11 : 1 + H ≤ 11 * (1 + |v - r|) * (1 + |w - ρ|) := by
              have hH8 : H ≤ 8 * |v - r| + 8 * |w - ρ| := by
                rcases le_total |v - r| |w - ρ| with h | h
                · rw [max_eq_right h] at hfar; linarith [abs_nonneg (v - r)]
                · rw [max_eq_left h] at hfar; linarith [abs_nonneg (w - ρ)]
              have hab : 0 ≤ |v - r| * |w - ρ| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
              linarith [hH8, abs_nonneg (v - r), abs_nonneg (w - ρ)]
            have hδ_le11 : min (v + w - D₀) (min (D₀ + v - w) (D₀ + w - v)) ≤
                11 * (1 + |v - r|) * (1 + |w - ρ|) := by
              have h1 : min (v + w - D₀) (min (D₀ + v - w) (D₀ + w - v)) ≤ H + |v - r| + |w - ρ| := by
                have ha : v + w - D₀ ≤ (r + ρ - D₀) + |v - r| + |w - ρ| := by
                  linarith [le_abs_self (v - r), le_abs_self (w - ρ)]
                have hb : D₀ + v - w ≤ (D₀ + r - ρ) + |v - r| + |w - ρ| := by
                  linarith [le_abs_self (v - r), neg_le_abs (w - ρ)]
                have hc : D₀ + w - v ≤ (D₀ + ρ - r) + |v - r| + |w - ρ| := by
                  linarith [neg_le_abs (v - r), le_abs_self (w - ρ)]
                rcases le_total (r + ρ - D₀) (min (D₀ + r - ρ) (D₀ + ρ - r)) with hm1 | hm1
                · rw [min_eq_left hm1] at hHmin; exact (min_le_left _ _).trans (by linarith)
                · rw [min_eq_right hm1] at hHmin
                  rcases le_total (D₀ + r - ρ) (D₀ + ρ - r) with hm2 | hm2
                  · rw [min_eq_left hm2] at hHmin; exact (min_le_right _ _).trans ((min_le_left _ _).trans (by linarith))
                  · rw [min_eq_right hm2] at hHmin; exact (min_le_right _ _).trans ((min_le_right _ _).trans (by linarith))
              have hH8 : H ≤ 8 * |v - r| + 8 * |w - ρ| := by
                rcases le_total |v - r| |w - ρ| with h | h
                · rw [max_eq_right h] at hfar; linarith [abs_nonneg (v - r)]
                · rw [max_eq_left h] at hfar; linarith [abs_nonneg (w - ρ)]
              have hab : 0 ≤ |v - r| * |w - ρ| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
              linarith [h1, hH8, abs_nonneg (v - r), abs_nonneg (w - ρ)]
            have ht := hG_tail_pt v w 11 hv hw (by norm_num) hδ_le11 hH_le11
            refine hGout_le.trans (ht.trans (le_of_eq ?_))
            have h11 : (11 : ℝ) ^ m * (11 : ℝ) ^ (N + m) = (11 : ℝ) ^ (N + 2 * m) := by
              rw [← pow_add]; congr 1; omega
            calc (2 : ℝ) ^ (m - 2) * (11 : ℝ) ^ m * (11 : ℝ) ^ (N + m) * Cφ ^ 2 * M ^ 2 *
                    (r * ρ / D₀) ^ ((m : ℝ) / 2) * (1 + H) ^ (-((N + m : ℕ) : ℝ)) *
                    ((1 + |v - r|) ^ 2)⁻¹ * ((1 + |w - ρ|) ^ 2)⁻¹
                = (2 : ℝ) ^ (m - 2) * ((11 : ℝ) ^ m * (11 : ℝ) ^ (N + m)) * Cφ ^ 2 * M ^ 2 *
                    (r * ρ / D₀) ^ ((m : ℝ) / 2) * (1 + H) ^ (-((N + m : ℕ) : ℝ)) *
                    ((1 + |v - r|) ^ 2)⁻¹ * ((1 + |w - ρ|) ^ 2)⁻¹ := by ring
              _ = _ := by rw [h11]
        have hOut_bd : ‖∫ v in Set.Ioi (0 : ℝ), ∫ w in Set.Ioo |v - D₀| (v + D₀), G_out v w‖ ≤
            C2_out * M ^ 2 * D ^ (2 * J) * (r * ρ / D₀) ^ ((m : ℝ) / 2) * (1 + H) ^ (-((N + m : ℕ) : ℝ)) := by
          have h1 := hdouble_le G_out
            ((2 : ℝ) ^ (m - 2) * (11 : ℝ) ^ (N + 2 * m) * Cφ ^ 2 * M ^ 2 *
              (r * ρ / D₀) ^ ((m : ℝ) / 2) * (1 + H) ^ (-((N + m : ℕ) : ℝ)))
            (by positivity) hGout_norm_le
          refine h1.trans ?_
          have h11 : (1 : ℝ) ≤ (11 : ℝ) ^ (N + m) := one_le_pow₀ (by norm_num)
          calc (2 : ℝ) ^ (m - 2) * (11 : ℝ) ^ (N + 2 * m) * Cφ ^ 2 * M ^ 2 *
                  (r * ρ / D₀) ^ ((m : ℝ) / 2) * (1 + H) ^ (-((N + m : ℕ) : ℝ)) * I₂ ^ 2
              = ((2 : ℝ) ^ (m - 2) * (11 : ℝ) ^ (N + 2 * m) * 1 * Cφ ^ 2 * I₂ ^ 2) * M ^ 2 * 1 *
                  (r * ρ / D₀) ^ ((m : ℝ) / 2) * (1 + H) ^ (-((N + m : ℕ) : ℝ)) := by ring
            _ ≤ ((2 : ℝ) ^ (m - 2) * (11 : ℝ) ^ (N + 2 * m) * (11 : ℝ) ^ (N + m) * Cφ ^ 2 * I₂ ^ 2) * M ^ 2 * D ^ (2 * J) *
                  (r * ρ / D₀) ^ ((m : ℝ) / 2) * (1 + H) ^ (-((N + m : ℕ) : ℝ)) := by
                gcongr
            _ = _ := by dsimp only [C2_out]
        -- (ii) Bound `G_in` via Fubini + `bipolar_core_deriv_bound` + `profile_antideriv`!
        have hIn_bd : ‖∫ v in Set.Ioi (0 : ℝ), ∫ w in Set.Ioo |v - D₀| (v + D₀), G_in v w‖ ≤
            C2_in * M ^ 2 * D ^ (2 * J) * (r * ρ / D₀) ^ ((m : ℝ) / 2) * (1 + H) ^ (-((N + m : ℕ) : ℝ)) := by
          rw [hiter_eq G_in hGin_ind_int, Measure.volume_eq_prod, integral_prod_symm _ hGin_ind_int]
          have hcore_w : ∀ w : ℝ,
              ‖∫ v : ℝ, Set.indicator S_tri (fun p : ℝ × ℝ => G_in p.1 p.2) (v, w)‖ ≤
              (Ccore * CΦ * Cφ * I₂ * (2 : ℝ) ^ (N + m) * M ^ 2 * D ^ (2 * J) *
                (r * ρ / D₀) ^ ((m : ℝ) / 2) * (1 + H) ^ (-((N + m : ℕ) : ℝ))) *
                ((1 + |w - ρ|) ^ 2)⁻¹ := by
            intro w
            by_cases hwρ : |w - ρ| ≤ H / 4
            · have htri_w : ∀ y ∈ Set.Ioo (r - H / 3) (r + H / 3),
                  H / 3 ≤ y + w - D₀ ∧ H / 3 ≤ D₀ + y - w ∧ H / 3 ≤ D₀ + w - y := by
                intro y hy
                have hwr := abs_le.mp hwρ
                exact ⟨by linarith [hy.1, hH_le1, hwr.1],
                  by linarith [hy.1, hH_le2, hwr.2],
                  by linarith [hy.2, hH_le3, hwr.1]⟩
              obtain ⟨hf_cd, hf_supp, hf_bd⟩ :=
                hcore D₀ r ρ H w D M θ g₁ g₂ hD₀_gt1 hP hQ hH10 hD hM1 hwρ hHr hHρ hHD₀ hHmin htri_w
                  hg₁_cd hg₂_cd hg₁_bd hg₂_bd
              let f_w (v : ℝ) : ℂ :=
                if v ∈ Set.Ioo (r - H / 3) (r + H / 3) then
                  ((η ((v - r) / H) : ℝ) : ℂ) *
                    ((((v * w / D₀) * h v w ^ (m - 2) : ℝ) : ℂ) *
                      (g₁ (u₁ v w) * starRingEnd ℂ (g₂ (u₂ v w))))
                else 0
              have hind_eq : ∀ v : ℝ,
                  Set.indicator S_tri (fun p : ℝ × ℝ => G_in p.1 p.2) (v, w) =
                    starRingEnd ℂ (profile (m + 1) χ (w - ρ)) * (f_w v * profile (m + 1) χ (v - r)) := by
                intro v
                by_cases hvs : v ∈ Set.Ioo (r - H / 3) (r + H / 3)
                · have htw := htri_w v hvs
                  have hv0 : 0 < v := by linarith [htw.1, htw.2.1]
                  have hvw_mem : (v, w) ∈ S_tri := by
                    refine ⟨hv0, ?_, by linarith [htw.2.1]⟩
                    rw [abs_lt]; constructor <;> linarith [htw.1, htw.2.2]
                  rw [Set.indicator_of_mem hvw_mem]
                  dsimp only [G_in, f_w, G]
                  rw [if_pos ⟨hwρ, hvs⟩, if_pos hvs, map_mul]
                  ring
                · have h1 : G_in v w = 0 := by dsimp only [G_in]; rw [if_neg (fun h => hvs h.2)]
                  have h2 : f_w v = 0 := by dsimp only [f_w]; rw [if_neg hvs]
                  by_cases hm_tri : (v, w) ∈ S_tri
                  · rw [Set.indicator_of_mem hm_tri, h1, h2, zero_mul, mul_zero]
                  · rw [Set.indicator_of_notMem hm_tri, h2, zero_mul, mul_zero]
              simp_rw [hind_eq, integral_const_mul, norm_mul, RCLike.norm_conj]
              have hibp := hΦ_ibp f_w hf_cd hf_supp r
              rw [hibp, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
              have hint_ibp : ‖∫ v : ℝ, iteratedDeriv J f_w v * Φ (v - r)‖ ≤
                  (Ccore * M ^ 2 * D ^ (2 * J) * (r * ρ / D₀) ^ ((m : ℝ) / 2) * H ^ (((m : ℝ) - 2) / 2 - J)) *
                    (CΦ * I₂) := by
                let Bf : ℝ := Ccore * M ^ 2 * D ^ (2 * J) * (r * ρ / D₀) ^ ((m : ℝ) / 2) * H ^ (((m : ℝ) - 2) / 2 - J)
                have hBf_nn : 0 ≤ Bf := by positivity
                have hpt_ibp : ∀ v : ℝ, ‖iteratedDeriv J f_w v * Φ (v - r)‖ ≤
                    (Bf * CΦ) * ((1 + |v - r|) ^ 2)⁻¹ := by
                  intro v
                  rw [norm_mul]
                  have hΦv : ‖Φ (v - r)‖ ≤ CΦ * ((1 + |v - r|) ^ 2)⁻¹ := by
                    have h1 := hΦ_bd (v - r)
                    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]; exact h1
                  calc ‖iteratedDeriv J f_w v‖ * ‖Φ (v - r)‖
                      ≤ Bf * (CΦ * ((1 + |v - r|) ^ 2)⁻¹) :=
                        mul_le_mul (hf_bd v) hΦv (norm_nonneg _) hBf_nn
                    _ = _ := by ring
                have hint_dom : Integrable (fun v : ℝ => (Bf * CΦ) * ((1 + |v - r|) ^ 2)⁻¹) volume :=
                  (hI2_int.comp_sub_right r).const_mul (Bf * CΦ)
                have hiter_int : Integrable (fun v : ℝ => ‖iteratedDeriv J f_w v * Φ (v - r)‖) volume := by
                  have hcd_J : ContDiff ℝ (∞ : WithTop ℕ∞) (iteratedDeriv J f_w) :=
                    contDiff_infty_iteratedDeriv hf_cd J
                  have hcont : Continuous (fun v : ℝ => ‖iteratedDeriv J f_w v * Φ (v - r)‖) :=
                    (hcd_J.continuous.mul (hΦ_cd.continuous.comp (continuous_id.sub continuous_const))).norm
                  exact hint_dom.mono' hcont.aestronglyMeasurable
                    (Filter.Eventually.of_forall (fun v => by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hpt_ibp v))
                calc ‖∫ v : ℝ, iteratedDeriv J f_w v * Φ (v - r)‖
                    ≤ ∫ v : ℝ, ‖iteratedDeriv J f_w v * Φ (v - r)‖ := norm_integral_le_integral_norm _
                  _ ≤ ∫ v : ℝ, (Bf * CΦ) * ((1 + |v - r|) ^ 2)⁻¹ := integral_mono hiter_int hint_dom hpt_ibp
                  _ = Bf * (CΦ * I₂) := by rw [integral_const_mul, hI2_shift r]; ring
              have hH_pow_le : H ^ (((m : ℝ) - 2) / 2 - J) ≤
                  (2 : ℝ) ^ (N + m) * (1 + H) ^ (-((N + m : ℕ) : ℝ)) := by
                have hexp : ((m : ℝ) - 2) / 2 - (J : ℝ) ≤ -((N + m : ℕ) : ℝ) := by
                  dsimp only [J]; push_cast; linarith
                have h1 : H ^ (((m : ℝ) - 2) / 2 - J) ≤ H ^ (-((N + m : ℕ) : ℝ)) :=
                  Real.rpow_le_rpow_of_exponent_le (by linarith) hexp
                have h2 : H ^ (-((N + m : ℕ) : ℝ)) ≤ (2 : ℝ) ^ (N + m) * (1 + H) ^ (-((N + m : ℕ) : ℝ)) := by
                  rw [Real.rpow_neg (by linarith), Real.rpow_neg (by linarith), Real.rpow_natCast, Real.rpow_natCast]
                  have hle : (1 + H) ^ (N + m) ≤ (2 * H) ^ (N + m) := pow_le_pow_left₀ (by linarith) (by linarith) _
                  rw [mul_pow] at hle
                  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), inv_mul_eq_div,
                    div_le_iff₀ (by positivity)]
                  linarith
                exact h1.trans h2
              have hφw := hφ_pow 2 (w - ρ) (by omega)
              calc ‖profile (m + 1) χ (w - ρ)‖ * ‖∫ v : ℝ, iteratedDeriv J f_w v * Φ (v - r)‖
                  ≤ (Cφ * ((1 + |w - ρ|) ^ 2)⁻¹) *
                      ((Ccore * M ^ 2 * D ^ (2 * J) * (r * ρ / D₀) ^ ((m : ℝ) / 2) * H ^ (((m : ℝ) - 2) / 2 - J)) * (CΦ * I₂)) :=
                    mul_le_mul hφw hint_ibp (norm_nonneg _) (by positivity)
                _ ≤ (Cφ * ((1 + |w - ρ|) ^ 2)⁻¹) *
                      ((Ccore * M ^ 2 * D ^ (2 * J) * (r * ρ / D₀) ^ ((m : ℝ) / 2) *
                        ((2 : ℝ) ^ (N + m) * (1 + H) ^ (-((N + m : ℕ) : ℝ)))) * (CΦ * I₂)) :=
                    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
                      (mul_le_mul_of_nonneg_left hH_pow_le (by positivity)) (by positivity)) (by positivity)
                _ = _ := by ring
            · have h0 : (fun v : ℝ => Set.indicator S_tri (fun p : ℝ × ℝ => G_in p.1 p.2) (v, w)) = fun _ => 0 := by
                funext v
                by_cases hp : (v, w) ∈ S_tri
                · rw [Set.indicator_of_mem hp]; dsimp only [G_in]; rw [if_neg (fun h => hwρ h.1)]
                · rw [Set.indicator_of_notMem hp]
              rw [h0, integral_zero, norm_zero]; positivity
          let Bin : ℝ := Ccore * CΦ * Cφ * I₂ * (2 : ℝ) ^ (N + m) * M ^ 2 * D ^ (2 * J) *
            (r * ρ / D₀) ^ ((m : ℝ) / 2) * (1 + H) ^ (-((N + m : ℕ) : ℝ))
          calc ‖∫ w : ℝ, ∫ v : ℝ, Set.indicator S_tri (fun p : ℝ × ℝ => G_in p.1 p.2) (v, w)‖
              ≤ ∫ w : ℝ, ‖∫ v : ℝ, Set.indicator S_tri (fun p : ℝ × ℝ => G_in p.1 p.2) (v, w)‖ :=
                norm_integral_le_integral_norm _
            _ ≤ ∫ w : ℝ, Bin * ((1 + |w - ρ|) ^ 2)⁻¹ := by
                by_cases hWi : Integrable (fun w : ℝ => ‖∫ v : ℝ, Set.indicator S_tri (fun p : ℝ × ℝ => G_in p.1 p.2) (v, w)‖) volume
                · exact integral_mono hWi ((hI2_int.comp_sub_right ρ).const_mul Bin) hcore_w
                · rw [integral_undef hWi]; exact integral_nonneg (fun _ => by positivity)
            _ = C2_in * M ^ 2 * D ^ (2 * J) * (r * ρ / D₀) ^ ((m : ℝ) / 2) * (1 + H) ^ (-((N + m : ℕ) : ℝ)) := by
                rw [integral_const_mul, hI2_shift ρ]; dsimp only [Bin, C2_in]; ring
        calc ‖∫ v in Set.Ioi (0 : ℝ), ∫ w in Set.Ioo |v - D₀| (v + D₀), G_out v w‖ +
                ‖∫ v in Set.Ioi (0 : ℝ), ∫ w in Set.Ioo |v - D₀| (v + D₀), G_in v w‖
            ≤ C2_out * M ^ 2 * D ^ (2 * J) * (r * ρ / D₀) ^ ((m : ℝ) / 2) * (1 + H) ^ (-((N + m : ℕ) : ℝ)) +
              C2_in * M ^ 2 * D ^ (2 * J) * (r * ρ / D₀) ^ ((m : ℝ) / 2) * (1 + H) ^ (-((N + m : ℕ) : ℝ)) :=
              add_le_add hOut_bd hIn_bd
          _ = _ := by ring
      · -- **Subcase 2a: either `H ≤ 10`, or `(r, ρ, D₀)` fails strict triangle inequality!**
        have hG_2a : ∀ v > 0, ∀ w ∈ Set.Ioo |v - D₀| (v + D₀),
            ‖G v w‖ ≤ (2 : ℝ) ^ (m - 2) * (11 : ℝ) ^ m * (11 : ℝ) ^ (N + m) * Cφ ^ 2 * M ^ 2 *
              (r * ρ / D₀) ^ ((m : ℝ) / 2) * (1 + H) ^ (-((N + m : ℕ) : ℝ)) *
              ((1 + |v - r|) ^ 2)⁻¹ * ((1 + |w - ρ|) ^ 2)⁻¹ := by
          intro v hv w hw
          by_cases hH10 : H ≤ 10
          · have hH_le11 : 1 + H ≤ 11 * (1 + |v - r|) * (1 + |w - ρ|) := by
              have hab : 0 ≤ |v - r| * |w - ρ| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
              linarith [hH10, abs_nonneg (v - r), abs_nonneg (w - ρ)]
            have hδ_le11 : min (v + w - D₀) (min (D₀ + v - w) (D₀ + w - v)) ≤
                11 * (1 + |v - r|) * (1 + |w - ρ|) := by
              have h1 : min (v + w - D₀) (min (D₀ + v - w) (D₀ + w - v)) ≤ H + |v - r| + |w - ρ| := by
                have ha : v + w - D₀ ≤ |r + ρ - D₀| + |v - r| + |w - ρ| := by
                  linarith [le_abs_self (r + ρ - D₀), le_abs_self (v - r), le_abs_self (w - ρ)]
                have hb : D₀ + v - w ≤ |D₀ + r - ρ| + |v - r| + |w - ρ| := by
                  linarith [le_abs_self (D₀ + r - ρ), le_abs_self (v - r), neg_le_abs (w - ρ)]
                have hc : D₀ + w - v ≤ |D₀ + ρ - r| + |v - r| + |w - ρ| := by
                  linarith [le_abs_self (D₀ + ρ - r), neg_le_abs (v - r), le_abs_self (w - ρ)]
                rcases le_total |r + ρ - D₀| (min |D₀ + r - ρ| |D₀ + ρ - r|) with hm1 | hm1
                · exact (min_le_left _ _).trans (by rw [show H = |r + ρ - D₀| from min_eq_left hm1]; exact ha)
                · rcases le_total |D₀ + r - ρ| |D₀ + ρ - r| with hm2 | hm2
                  · exact (min_le_right _ _).trans ((min_le_left _ _).trans (by
                      rw [show H = |D₀ + r - ρ| by dsimp only [H]; rw [min_eq_right hm1, min_eq_left hm2]]; exact hb))
                  · exact (min_le_right _ _).trans ((min_le_right _ _).trans (by
                      rw [show H = |D₀ + ρ - r| by dsimp only [H]; rw [min_eq_right hm1, min_eq_right hm2]]; exact hc))
              have hab : 0 ≤ |v - r| * |w - ρ| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
              linarith [h1, hH10, abs_nonneg (v - r), abs_nonneg (w - ρ)]
            exact hG_tail_pt v w 11 hv hw (by norm_num) hδ_le11 hH_le11
          · have hHgt : 10 < H := lt_of_not_ge hH10
            have hfail : r + ρ - D₀ ≤ 0 ∨ D₀ + r - ρ ≤ 0 ∨ D₀ + ρ - r ≤ 0 := by
              by_contra hnot; push_neg at hnot; exact hcore_case ⟨hHgt, hnot.1, hnot.2.1, hnot.2.2⟩
            have htri1 : 0 < v + w - D₀ := by linarith [(abs_lt.mp hw.1).1]
            have htri2 : 0 < D₀ + v - w := by linarith [hw.2]
            have htri3 : 0 < D₀ + w - v := by linarith [(abs_lt.mp hw.1).2]
            have hbig : H ≤ |v - r| + |w - ρ| ∧
                min (v + w - D₀) (min (D₀ + v - w) (D₀ + w - v)) ≤ |v - r| + |w - ρ| := by
              rcases hfail with h1 | h2 | h3
              · have hH1 : H ≤ -(r + ρ - D₀) := (min_le_left _ _).trans_eq (abs_of_nonpos h1)
                have hd1 : v + w - D₀ ≤ (r + ρ - D₀) + |v - r| + |w - ρ| := by
                  linarith [le_abs_self (v - r), le_abs_self (w - ρ)]
                exact ⟨by linarith, (min_le_left _ _).trans (by linarith)⟩
              · have hH2 : H ≤ -(D₀ + r - ρ) := (min_le_right _ _).trans ((min_le_left _ _).trans_eq (abs_of_nonpos h2))
                have hd2 : D₀ + v - w ≤ (D₀ + r - ρ) + |v - r| + |w - ρ| := by
                  linarith [le_abs_self (v - r), neg_le_abs (w - ρ)]
                exact ⟨by linarith, (min_le_right _ _).trans ((min_le_left _ _).trans (by linarith))⟩
              · have hH3 : H ≤ -(D₀ + ρ - r) := (min_le_right _ _).trans ((min_le_right _ _).trans_eq (abs_of_nonpos h3))
                have hd3 : D₀ + w - v ≤ (D₀ + ρ - r) + |v - r| + |w - ρ| := by
                  linarith [neg_le_abs (v - r), le_abs_self (w - ρ)]
                exact ⟨by linarith, (min_le_right _ _).trans ((min_le_right _ _).trans (by linarith))⟩
            have hδ_le11 : min (v + w - D₀) (min (D₀ + v - w) (D₀ + w - v)) ≤
                11 * (1 + |v - r|) * (1 + |w - ρ|) := by
              have hab : 0 ≤ |v - r| * |w - ρ| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
              linarith [hbig.2, abs_nonneg (v - r), abs_nonneg (w - ρ)]
            have hH_le11 : 1 + H ≤ 11 * (1 + |v - r|) * (1 + |w - ρ|) := by
              have hab : 0 ≤ |v - r| * |w - ρ| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
              linarith [hbig.1, abs_nonneg (v - r), abs_nonneg (w - ρ)]
            exact hG_tail_pt v w 11 hv hw (by norm_num) hδ_le11 hH_le11
        have h2a := hdouble_le G
          ((2 : ℝ) ^ (m - 2) * (11 : ℝ) ^ m * (11 : ℝ) ^ (N + m) * Cφ ^ 2 * M ^ 2 *
            (r * ρ / D₀) ^ ((m : ℝ) / 2) * (1 + H) ^ (-((N + m : ℕ) : ℝ)))
          (by positivity) hG_2a
        refine h2a.trans ?_
        have h11le : (11 : ℝ) ^ m ≤ (11 : ℝ) ^ (N + 2 * m) := pow_le_pow_right₀ (by norm_num) (by omega)
        have hC2in_nn : 0 ≤ C2_in := by positivity
        calc (2 : ℝ) ^ (m - 2) * (11 : ℝ) ^ m * (11 : ℝ) ^ (N + m) * Cφ ^ 2 * M ^ 2 *
                (r * ρ / D₀) ^ ((m : ℝ) / 2) * (1 + H) ^ (-((N + m : ℕ) : ℝ)) * I₂ ^ 2
            ≤ ((2 : ℝ) ^ (m - 2) * (11 : ℝ) ^ (N + 2 * m) * (11 : ℝ) ^ (N + m) * Cφ ^ 2 * I₂ ^ 2) * M ^ 2 * 1 *
                (r * ρ / D₀) ^ ((m : ℝ) / 2) * (1 + H) ^ (-((N + m : ℕ) : ℝ)) := by
              have : (2 : ℝ) ^ (m - 2) * (11 : ℝ) ^ m * (11 : ℝ) ^ (N + m) * Cφ ^ 2 * M ^ 2 *
                  (r * ρ / D₀) ^ ((m : ℝ) / 2) * (1 + H) ^ (-((N + m : ℕ) : ℝ)) * I₂ ^ 2 =
                  ((2 : ℝ) ^ (m - 2) * (11 : ℝ) ^ m * (11 : ℝ) ^ (N + m) * Cφ ^ 2 * I₂ ^ 2) * M ^ 2 * 1 *
                    (r * ρ / D₀) ^ ((m : ℝ) / 2) * (1 + H) ^ (-((N + m : ℕ) : ℝ)) := by ring
              rw [this]
              gcongr
          _ ≤ (C2_out + C2_in) * M ^ 2 * D ^ (2 * J) *
                (r * ρ / D₀) ^ ((m : ℝ) / 2) * (1 + H) ^ (-((N + m : ℕ) : ℝ)) := by
              refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity)) (by positivity)
              dsimp only [C2_out]
              exact mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) hD2J zero_le_one (by positivity)
    -- Integrate `hθ_bound` over `θ : Metric.sphere (0 : Space m) 1` and convert `D₀` to `1 + D₀`!
    let Bθ : ℝ := (C2_out + C2_in) * M ^ 2 * D ^ (2 * J) *
      (r * ρ / D₀) ^ ((m : ℝ) / 2) * (1 + H) ^ (-((N + m : ℕ) : ℝ))
    have hBθ_nn : 0 ≤ Bθ := by
      have h2 : 0 ≤ C2_out := by positivity
      have h3 : 0 ≤ C2_in := by positivity
      positivity
    have hint_θ : ‖∫ θ : Metric.sphere (0 : Space m) 1,
        (∫ v in Set.Ioi (0 : ℝ), ∫ w in Set.Ioo |v - D₀| (v + D₀),
          let x₁ := (v ^ 2 - w ^ 2 + D₀ ^ 2) / (2 * D₀)
          let h := Real.sqrt (v ^ 2 - x₁ ^ 2)
          (((v * w / D₀) * h ^ (m - 2) : ℝ) : ℂ) *
            F_rot (consSpaceHD m (x₁, h • (θ : Space m))))
        ∂(volume : Measure (Space m)).toSphere‖ ≤ S_m * Bθ := by
      calc _ ≤ ∫ θ : Metric.sphere (0 : Space m) 1,
              ‖∫ v in Set.Ioi (0 : ℝ), ∫ w in Set.Ioo |v - D₀| (v + D₀),
                let x₁ := (v ^ 2 - w ^ 2 + D₀ ^ 2) / (2 * D₀)
                let h := Real.sqrt (v ^ 2 - x₁ ^ 2)
                (((v * w / D₀) * h ^ (m - 2) : ℝ) : ℂ) *
                  F_rot (consSpaceHD m (x₁, h • (θ : Space m)))‖
              ∂(volume : Measure (Space m)).toSphere := norm_integral_le_integral_norm _
        _ ≤ ∫ _ : Metric.sphere (0 : Space m) 1, Bθ ∂(volume : Measure (Space m)).toSphere := by
            by_cases hi : Integrable (fun θ : Metric.sphere (0 : Space m) 1 =>
                ‖∫ v in Set.Ioi (0 : ℝ), ∫ w in Set.Ioo |v - D₀| (v + D₀),
                  let x₁ := (v ^ 2 - w ^ 2 + D₀ ^ 2) / (2 * D₀)
                  let h := Real.sqrt (v ^ 2 - x₁ ^ 2)
                  (((v * w / D₀) * h ^ (m - 2) : ℝ) : ℂ) *
                    F_rot (consSpaceHD m (x₁, h • (θ : Space m)))‖) (volume : Measure (Space m)).toSphere
            · exact integral_mono hi (integrable_const Bθ) hθ_bound
            · rw [integral_undef hi]; exact integral_nonneg (fun _ => hBθ_nn)
        _ = S_m * Bθ := by
            rw [integral_const, smul_eq_mul, Measure.real_def]
    have hD₀_conv : (r * ρ / D₀) ^ ((m : ℝ) / 2) ≤
        (2 : ℝ) ^ ((m : ℝ) / 2) * (r * ρ / (1 + D₀)) ^ ((m : ℝ) / 2) := by
      have hle : r * ρ / D₀ ≤ 2 * (r * ρ / (1 + D₀)) := by
        rw [← mul_div_assoc 2, div_le_div_iff₀ hD₀_pos (by linarith)]
        have : 0 ≤ r * ρ * (D₀ - 1) := mul_nonneg (by positivity) (by linarith)
        linarith
      calc (r * ρ / D₀) ^ ((m : ℝ) / 2)
          ≤ (2 * (r * ρ / (1 + D₀))) ^ ((m : ℝ) / 2) := Real.rpow_le_rpow (by positivity) hle (by positivity)
        _ = _ := Real.mul_rpow (by norm_num) (by positivity)
    have hC1_nn : 0 ≤ C1_base := by positivity
    have hC2o_nn : 0 ≤ C2_out := by positivity
    have hC2i_nn : 0 ≤ C2_in := by positivity
    calc _ ≤ S_m * Bθ := hint_θ
      _ = S_m * (C2_out + C2_in) * M ^ 2 * D ^ (2 * J) *
            (r * ρ / D₀) ^ ((m : ℝ) / 2) * (1 + H) ^ (-((N + m : ℕ) : ℝ)) := by dsimp only [Bθ]; ring
      _ ≤ S_m * (C2_out + C2_in) * M ^ 2 * D ^ (2 * J) *
            ((2 : ℝ) ^ ((m : ℝ) / 2) * (r * ρ / (1 + D₀)) ^ ((m : ℝ) / 2)) * (1 + H) ^ (-((N + m : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hD₀_conv (by positivity)) (by positivity)
      _ = C2_base * M ^ 2 * D ^ (2 * J) * (r * ρ / (1 + D₀)) ^ ((m : ℝ) / 2) * (1 + H) ^ (-((N + m : ℕ) : ℝ)) := by
          dsimp only [C2_base]; ring
      _ ≤ (C1_base + C2_base + 1) * M ^ 2 * D ^ (2 * J) *
            (r * ρ / (1 + D₀)) ^ ((m : ℝ) / 2) * (1 + H) ^ (-((N + m : ℕ) : ℝ)) := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (by positivity)) (by positivity)) (by positivity)

/-- **Lemma 4.2 (angular-amplitude inner product bound).** -/
private lemma angular_inner_prod (d : ℕ) (hd : 4 ≤ d) (χ : ℝ → ℂ)
    (hχ1 : ContDiff ℝ (∞ : WithTop ℕ∞) χ) (hχ2 : HasCompactSupport χ)
    (hχ3 : tsupport χ ⊆ Ioi (0 : ℝ)) (N : ℕ) :
    ∃ (J : ℕ) (C : ℝ), 0 < C ∧
      ∀ (Cb : ℕ → ℝ) (D : ℝ) (β₁ β₂ : Param d → Space d → ℂ) (P Q : Param d),
        1 ≤ D → 1 ≤ P.2 → 1 ≤ Q.2 →
        MaskReg Cb D β₁ → MaskReg Cb D β₂ →
        let M := 1 + ∑ j ∈ Finset.range (J + 1), |Cb j|
        let D₀ := ‖P.1 - Q.1‖
        let H := min |P.2 + Q.2 - D₀| (min |D₀ + P.2 - Q.2| |D₀ + Q.2 - P.2|)
        ‖∫ x : Space d,
            (β₁ P (‖x - P.1‖⁻¹ • (x - P.1)) * profile d χ (‖x - P.1‖ - P.2)) *
            starRingEnd ℂ (β₂ Q (‖x - Q.1‖⁻¹ • (x - Q.1)) * profile d χ (‖x - Q.1‖ - Q.2))‖ ≤
          C * M ^ 2 * D ^ (2 * J) *
            (P.2 * Q.2) ^ sDecay d / (1 + D₀ + |P.2 - Q.2|) ^ sDecay d *
            (1 + H) ^ (-(N : ℝ)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  exact angular_inner_prod_succ m (by omega) χ hχ1 hχ2 hχ3 N

/-- Finite geometric series bound for `2 ^ (-α * j)` with `α > 0`. -/
private lemma geom_two_pow_neg_sum (α : ℝ) (hα : 0 < α) (n : ℕ) :
    ∑ j ∈ Finset.range n, ((2 : ℝ) ^ j) ^ (-α) ≤ 1 / (1 - (2 : ℝ) ^ (-α)) := by
  have hq0 : 0 < (2 : ℝ) ^ (-α) := Real.rpow_pos_of_pos (by norm_num) _
  have hq1 : (2 : ℝ) ^ (-α) < 1 := by
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) hα)
  have h1 : ∀ j : ℕ, ((2 : ℝ) ^ j) ^ (-α) = ((2 : ℝ) ^ (-α)) ^ j := by
    intro j
    rw [← Real.rpow_natCast ((2 : ℝ) ^ (-α)) j, ← Real.rpow_natCast (2 : ℝ) j,
      ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num), mul_comm]
  simp only [h1, geom_sum_eq hq1.ne]
  have h1q : 0 < 1 - (2 : ℝ) ^ (-α) := sub_pos.mpr hq1
  have heq : (((2 : ℝ) ^ (-α)) ^ n - 1) / ((2 : ℝ) ^ (-α) - 1) =
      (1 - ((2 : ℝ) ^ (-α)) ^ n) / (1 - (2 : ℝ) ^ (-α)) := by
    rw [← neg_div_neg_eq]; congr 1 <;> ring
  rw [heq]
  exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hq0.le n]) h1q.le

set_option maxHeartbeats 600000 in
/-- Single-scale far-pair sum for `d ≥ 4`: for each fixed `P ∈ S_L`, sums the Lemma 4.2 kernel
over all `Q ∈ S_L` with `euclidParamNorm (P - Q) ≥ X`. -/
private lemma single_scale_far_sum {d : ℕ} (hd : 4 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (U L X : ℝ) (S : Finset (Param d)) (P : Param d),
      1 ≤ U → 1 ≤ L → 1 ≤ X →
      (∀ Q ∈ S, L ≤ Q.2 ∧ Q.2 < 2 * L) →
      FrostmanBallBound (2 * U) L S → P ∈ S →
      ∑ Q ∈ S.filter (fun Q => X ≤ euclidParamNorm (P - Q)),
        (P.2 * Q.2) ^ sDecay d / (1 + ‖P.1 - Q.1‖ + |P.2 - Q.2|) ^ sDecay d *
          (1 + min |P.2 + Q.2 - ‖P.1 - Q.1‖|
            (min |‖P.1 - Q.1‖ + P.2 - Q.2| |‖P.1 - Q.1‖ + Q.2 - P.2|)) ^ (-((d + 4 : ℕ) : ℝ)) ≤
      C * U * (X ^ (-(1 / 2 : ℝ)) + L ^ (-(1 / 2 : ℝ))) * L ^ (d - 1) := by
  obtain ⟨Cf, hCf, hcount⟩ := frostman_shell_count hd
  have hs : (3 / 2 : ℝ) ≤ sDecay d := by
    unfold sDecay
    have : (4 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hs0 : 0 < sDecay d := by linarith
  have h2s : 2 * sDecay d = ((d - 1 : ℕ) : ℝ) := by
    unfold sDecay; rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hG1 : 0 < 1 / (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ))) := by
    refine div_pos one_pos (sub_pos.mpr ?_)
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) (by norm_num))
  have hG2 : 0 < 1 / (1 - (2 : ℝ) ^ (-(1 : ℝ))) := by
    refine div_pos one_pos (sub_pos.mpr ?_)
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) (by norm_num))
  -- Constant absorbs `4^s`, `Cf`, `41^d`, geometric series sums, etc.
  refine ⟨4 ^ sDecay d * (8 * (1 + Cf * 42 ^ d) * (1 / (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))) +
      Cf * 2 * 6 ^ d * (1 / (1 - (2 : ℝ) ^ (-(1 : ℝ))))),
    mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
      (add_pos (mul_pos (by positivity) hG1) (mul_pos (by positivity) hG2)), ?_⟩
  intro U L X S P hU hL hX hrad hF hP
  have hL0 : 0 < L := by linarith
  have hX0 : 0 < X := by linarith
  have hPr := hrad P hP
  -- Upper bound on each summand's numerator `(P.2 * Q.2)^s ≤ 4^s * L^(d-1)`
  have hnum : ∀ Q ∈ S, (P.2 * Q.2) ^ sDecay d ≤ 4 ^ sDecay d * L ^ (d - 1) := by
    intro Q hQ
    have hQr := hrad Q hQ
    have h1 : P.2 * Q.2 ≤ 4 * L ^ 2 := by nlinarith
    refine (Real.rpow_le_rpow (mul_nonneg (by linarith [hPr.1]) (by linarith [hQr.1])) h1 hs0.le).trans (le_of_eq ?_)
    rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast L 2,
      ← Real.rpow_mul hL0.le, show ((2 : ℕ) : ℝ) * sDecay d = ((d - 1 : ℕ) : ℝ) by
        push_cast; exact h2s, Real.rpow_natCast]
  -- Split `S_far` into `euclidParamNorm (P - Q) < 20 * L` (mid) and `≥ 20 * L` (tail)
  set Sfar := S.filter (fun Q => X ≤ euclidParamNorm (P - Q))
  set Smid := Sfar.filter (fun Q => euclidParamNorm (P - Q) < 20 * L)
  set Stail := Sfar.filter (fun Q => ¬ euclidParamNorm (P - Q) < 20 * L)
  -- Dyadic shell decomposition helper
  have hdyad_cover : ∀ (A : Finset (Param d)) (R₀ : ℝ), 0 < R₀ →
      (∀ Q ∈ A, R₀ ≤ euclidParamNorm (P - Q)) →
      ∃ M : ℕ, ∀ Q ∈ A, ∃ j ∈ Finset.range M,
        R₀ * (2 : ℝ) ^ j ≤ euclidParamNorm (P - Q) ∧ euclidParamNorm (P - Q) < 2 * (R₀ * (2 : ℝ) ^ j) := by
    intro A R₀ hR₀ hAmin
    rcases A.eq_empty_or_nonempty with rfl | hne
    · exact ⟨0, fun Q hQ => absurd hQ (Finset.notMem_empty Q)⟩
    · obtain ⟨Qmax, hQmax, hle⟩ := Finset.exists_max_image A (fun Q => euclidParamNorm (P - Q)) hne
      obtain ⟨M, hM⟩ := pow_unbounded_of_one_lt (euclidParamNorm (P - Qmax) / R₀ + 1)
        (one_lt_two (α := ℝ))
      refine ⟨M + 1, fun Q hQ => ?_⟩
      have hQ1 : 1 ≤ euclidParamNorm (P - Q) / R₀ := (one_le_div hR₀).mpr (hAmin Q hQ)
      have hQM : euclidParamNorm (P - Q) / R₀ < (2 : ℝ) ^ M := by
        have := hle Q hQ
        have : euclidParamNorm (P - Q) / R₀ ≤ euclidParamNorm (P - Qmax) / R₀ :=
          div_le_div_of_nonneg_right this hR₀.le
        linarith
      -- Pick largest `j` with `2^j ≤ euclidParamNorm (P - Q) / R₀`
      have hex : ∃ j : ℕ, (2 : ℝ) ^ j ≤ euclidParamNorm (P - Q) / R₀ ∧
          euclidParamNorm (P - Q) / R₀ < (2 : ℝ) ^ (j + 1) := by
        have hS : (Finset.range (M + 1)).filter (fun j => (2 : ℝ) ^ j ≤ euclidParamNorm (P - Q) / R₀) |>.Nonempty :=
          ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ M), by simpa using hQ1⟩⟩
        let j := ((Finset.range (M + 1)).filter (fun j => (2 : ℝ) ^ j ≤ euclidParamNorm (P - Q) / R₀)).max' hS
        have hjmem : j ∈ (Finset.range (M + 1)).filter (fun j => (2 : ℝ) ^ j ≤ euclidParamNorm (P - Q) / R₀) :=
          Finset.max'_mem _ hS
        have hj1 : (2 : ℝ) ^ j ≤ euclidParamNorm (P - Q) / R₀ := (Finset.mem_filter.mp hjmem).2
        have hjlt : j < M := by
          by_contra hge
          have hjeq : j = M := by
            have := Finset.mem_range.mp (Finset.mem_filter.mp hjmem).1
            omega
          rw [hjeq] at hj1
          linarith
        have hj2 : ¬ (2 : ℝ) ^ (j + 1) ≤ euclidParamNorm (P - Q) / R₀ := by
          intro hc
          have hmem : j + 1 ∈ (Finset.range (M + 1)).filter (fun j => (2 : ℝ) ^ j ≤ euclidParamNorm (P - Q) / R₀) :=
            Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hc⟩
          have := Finset.le_max' _ _ hmem
          change j + 1 ≤ j at this
          omega
        exact ⟨j, hj1, not_le.mp hj2⟩
      rcases hex with ⟨j, hj1, hj2⟩
      have hjM : j < M + 1 := by
        by_contra hge
        have : (2 : ℝ) ^ M ≤ (2 : ℝ) ^ j := pow_le_pow_right₀ (by norm_num) (by omega)
        linarith
      refine ⟨j, Finset.mem_range.mpr hjM, ?_, ?_⟩
      · linarith [(le_div_iff₀ hR₀).mp hj1]
      · rw [pow_succ] at hj2
        have := (div_lt_iff₀ hR₀).mp hj2
        linarith
  -- Name the kernel summand so elaboration stays fast
  let f (Q : Param d) : ℝ :=
    (P.2 * Q.2) ^ sDecay d / (1 + ‖P.1 - Q.1‖ + |P.2 - Q.2|) ^ sDecay d *
      (1 + min |P.2 + Q.2 - ‖P.1 - Q.1‖|
        (min |‖P.1 - Q.1‖ + P.2 - Q.2| |‖P.1 - Q.1‖ + Q.2 - P.2|)) ^ (-((d + 4 : ℕ) : ℝ))
  have hkern_nn : ∀ Q ∈ S, 0 ≤ f Q := by
    intro Q hQ
    have hQr := hrad Q hQ
    have hmin0 : 0 ≤ min |P.2 + Q.2 - ‖P.1 - Q.1‖|
        (min |‖P.1 - Q.1‖ + P.2 - Q.2| |‖P.1 - Q.1‖ + Q.2 - P.2|) :=
      le_min (abs_nonneg _) (le_min (abs_nonneg _) (abs_nonneg _))
    dsimp only [f]
    exact mul_nonneg (div_nonneg (Real.rpow_nonneg (mul_nonneg (by linarith) (by linarith)) _)
      (Real.rpow_nonneg (by linarith [norm_nonneg (P.1 - Q.1), abs_nonneg (P.2 - Q.2)]) _))
      (Real.rpow_nonneg (by linarith) _)
  -- Bound `Smid` sum
  have hmid : ∑ Q ∈ Smid, f Q ≤
      4 ^ sDecay d * (8 * (1 + Cf * 42 ^ d) * (1 / (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ))))) *
        U * X ^ (-(1 / 2 : ℝ)) * L ^ (d - 1) := by
    obtain ⟨M, hM⟩ := hdyad_cover Smid X hX0 (fun Q hQ => (Finset.mem_filter.mp (Finset.mem_filter.mp hQ).1).2)
    have hsplit : ∑ Q ∈ Smid, f Q ≤
        ∑ j ∈ Finset.range M, ∑ Q ∈ Smid.filter (fun Q =>
            X * (2 : ℝ) ^ j ≤ euclidParamNorm (P - Q) ∧ euclidParamNorm (P - Q) < 2 * (X * (2 : ℝ) ^ j)),
          f Q := by
      have h1 : ∀ Q ∈ Smid, f Q ≤
          ∑ j ∈ Finset.range M,
            if X * (2 : ℝ) ^ j ≤ euclidParamNorm (P - Q) ∧ euclidParamNorm (P - Q) < 2 * (X * (2 : ℝ) ^ j)
            then f Q else 0 := by
        intro Q hQ
        obtain ⟨j, hj, hQj⟩ := hM Q hQ
        have hQS : Q ∈ S := (Finset.mem_filter.mp (Finset.mem_filter.mp hQ).1).1
        calc f Q = (if X * (2 : ℝ) ^ j ≤ euclidParamNorm (P - Q) ∧ euclidParamNorm (P - Q) < 2 * (X * (2 : ℝ) ^ j)
                  then f Q else 0) := (if_pos hQj).symm
          _ ≤ _ := Finset.single_le_sum
              (f := fun i => if X * (2 : ℝ) ^ i ≤ euclidParamNorm (P - Q) ∧ euclidParamNorm (P - Q) < 2 * (X * (2 : ℝ) ^ i) then f Q else 0)
              (fun i _ => by
                by_cases hc : X * (2 : ℝ) ^ i ≤ euclidParamNorm (P - Q) ∧ euclidParamNorm (P - Q) < 2 * (X * (2 : ℝ) ^ i)
                · rw [if_pos hc]; exact hkern_nn Q hQS
                · rw [if_neg hc]) hj
      refine (Finset.sum_le_sum h1).trans ?_
      rw [Finset.sum_comm]
      exact Finset.sum_le_sum (fun j _ => le_of_eq (Finset.sum_filter _ _).symm)
    refine hsplit.trans ?_
    have hshell : ∀ j ∈ Finset.range M,
        ∑ Q ∈ Smid.filter (fun Q =>
            X * (2 : ℝ) ^ j ≤ euclidParamNorm (P - Q) ∧ euclidParamNorm (P - Q) < 2 * (X * (2 : ℝ) ^ j)),
          f Q ≤
        4 ^ sDecay d * (8 * (1 + Cf * 42 ^ d)) * U * X ^ (-(1 / 2 : ℝ)) * L ^ (d - 1) *
          ((2 : ℝ) ^ j) ^ (-(1 / 2 : ℝ)) := by
      intro j _
      set W := X * (2 : ℝ) ^ j
      have hW1 : 1 ≤ W := by
        have : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
        nlinarith
      have hW0 : 0 < W := by linarith
      set Aj := Smid.filter (fun Q => W ≤ euclidParamNorm (P - Q) ∧ euclidParamNorm (P - Q) < 2 * W)
      rcases Aj.eq_empty_or_nonempty with hAe | ⟨Q0, hQ0⟩
      · rw [hAe, Finset.sum_empty]; positivity
      have hW20L : W < 20 * L := by
        have h1 := (Finset.mem_filter.mp hQ0).1
        have h2 := (Finset.mem_filter.mp h1).2
        have h3 := (Finset.mem_filter.mp hQ0).2.1
        linarith
      -- Bound cardinality of `Aj` by `8 * (1 + Cf * 42 ^ d) * U * W`
      have hcard : (Aj.card : ℝ) ≤ 8 * (1 + Cf * 42 ^ d) * U * W := by
        by_cases hWL : 2 * W ≤ L
        · have hsub : Aj ⊆ S.filter (fun Q => euclidParamNorm (Q - P) < 2 * W) := by
            intro Q hQ
            rw [Finset.mem_filter] at hQ ⊢
            have hQS : Q ∈ S := (Finset.mem_filter.mp (Finset.mem_filter.mp hQ.1).1).1
            refine ⟨hQS, ?_⟩
            have heq : euclidParamNorm (Q - P) = euclidParamNorm (P - Q) := by
              unfold euclidParamNorm
              have e1 : ‖Q.1 - P.1‖ = ‖P.1 - Q.1‖ := norm_sub_rev Q.1 P.1
              have e2 : (Q.2 - P.2) ^ 2 = (P.2 - Q.2) ^ 2 := by ring
              change Real.sqrt (‖Q.1 - P.1‖ ^ 2 + (Q.2 - P.2) ^ 2) =
                Real.sqrt (‖P.1 - Q.1‖ ^ 2 + (P.2 - Q.2) ^ 2)
              rw [e1, e2]
            rw [heq]; exact hQ.2.2
          have h1 := (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans (hF P (2 * W) (by linarith) hWL)
          have : 0 ≤ Cf * 42 ^ d * U * W := by positivity
          linarith
        · have hWL' : L < 2 * W := not_le.mp hWL
          have hsub : Aj ⊆ S.filter (fun Q => 0 ≤ ‖Q.1 - P.1‖ ∧ ‖Q.1 - P.1‖ ≤ 40 * L) := by
            intro Q hQ
            rw [Finset.mem_filter] at hQ ⊢
            have hQS : Q ∈ S := (Finset.mem_filter.mp (Finset.mem_filter.mp hQ.1).1).1
            refine ⟨hQS, norm_nonneg _, ?_⟩
            have hnorm : ‖Q.1 - P.1‖ ≤ euclidParamNorm (P - Q) := by
              rw [norm_sub_rev]
              unfold euclidParamNorm
              refine (Real.le_sqrt (norm_nonneg _) (by positivity)).mpr ?_
              change ‖P.1 - Q.1‖ ^ 2 ≤ ‖P.1 - Q.1‖ ^ 2 + (P.2 - Q.2) ^ 2
              linarith [sq_nonneg (P.2 - Q.2)]
            linarith [hQ.2.2]
          have h1 := (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans
            (hcount (2 * U) L S P.1 0 (40 * L) (by positivity) hL le_rfl (by positivity) hrad hF)
          have hmax : max (0 : ℝ) (0 - L) = 0 := max_eq_left (by linarith)
          rw [hmax, sub_zero] at h1
          have he : (40 * L + L) ^ (d - 1) * (40 * L + L) / L ^ d = 41 ^ d := by
            rw [← pow_succ, show d - 1 + 1 = d by omega, show 40 * L + L = 41 * L by ring,
              mul_pow, mul_div_cancel_right₀ _ (pow_pos hL0 d).ne']
          rw [he] at h1
          have h41 : (41 : ℝ) ^ d ≤ 42 ^ d := pow_le_pow_left₀ (by norm_num) (by norm_num) d
          have h2 : Cf * (2 * U) * L * 41 ^ d ≤ 8 * (Cf * 42 ^ d) * U * W := by
            have hL2W : 2 * L ≤ 4 * W := by linarith
            calc Cf * (2 * U) * L * 41 ^ d
                = (Cf * U) * (2 * L) * 41 ^ d := by ring
              _ ≤ (Cf * U) * (4 * W) * 42 ^ d :=
                  mul_le_mul (mul_le_mul_of_nonneg_left hL2W (by positivity)) h41 (by positivity) (by positivity)
              _ = 4 * (Cf * 42 ^ d) * U * W := by ring
              _ ≤ 8 * (Cf * 42 ^ d) * U * W := by
                  have : 0 ≤ (Cf * 42 ^ d) * U * W := by positivity
                  linarith
          have : 0 ≤ 8 * U * W := by positivity
          linarith
      -- Bound each term in `Aj` by `4^s * L^(d-1) * W^(-s)`
      have hterm : ∀ Q ∈ Aj, f Q ≤ 4 ^ sDecay d * L ^ (d - 1) * W ^ (-sDecay d) := by
        intro Q hQ
        have hQS : Q ∈ S := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hQ).1).1).1
        have hQr := hrad Q hQS
        have hQW : W ≤ euclidParamNorm (P - Q) := (Finset.mem_filter.mp hQ).2.1
        have hden : W ≤ 1 + ‖P.1 - Q.1‖ + |P.2 - Q.2| := by
          have hsq : euclidParamNorm (P - Q) ^ 2 ≤ (‖P.1 - Q.1‖ + |P.2 - Q.2|) ^ 2 := by
            unfold euclidParamNorm
            rw [Real.sq_sqrt (by positivity)]
            change ‖P.1 - Q.1‖ ^ 2 + (P.2 - Q.2) ^ 2 ≤ (‖P.1 - Q.1‖ + |P.2 - Q.2|) ^ 2
            have : (P.2 - Q.2) ^ 2 = |P.2 - Q.2| ^ 2 := (sq_abs _).symm
            nlinarith [mul_nonneg (norm_nonneg (P.1 - Q.1)) (abs_nonneg (P.2 - Q.2))]
          have h0e : 0 ≤ euclidParamNorm (P - Q) := Real.sqrt_nonneg _
          have := (sq_le_sq₀ h0e (by positivity)).mp hsq
          linarith
        have hmin0 : 0 ≤ min |P.2 + Q.2 - ‖P.1 - Q.1‖|
            (min |‖P.1 - Q.1‖ + P.2 - Q.2| |‖P.1 - Q.1‖ + Q.2 - P.2|) :=
          le_min (abs_nonneg _) (le_min (abs_nonneg _) (abs_nonneg _))
        have hHle1 : (1 + min |P.2 + Q.2 - ‖P.1 - Q.1‖|
            (min |‖P.1 - Q.1‖ + P.2 - Q.2| |‖P.1 - Q.1‖ + Q.2 - P.2|)) ^ (-((d + 4 : ℕ) : ℝ)) ≤ 1 := by
          rw [Real.rpow_neg (by linarith)]
          exact inv_le_one_of_one_le₀ (Real.one_le_rpow (by linarith) (by positivity))
        dsimp only [f]
        calc _ ≤ (P.2 * Q.2) ^ sDecay d / (1 + ‖P.1 - Q.1‖ + |P.2 - Q.2|) ^ sDecay d * 1 :=
              mul_le_mul_of_nonneg_left hHle1 (div_nonneg
                (Real.rpow_nonneg (mul_nonneg (by linarith [hPr.1]) (by linarith [hQr.1])) _)
                (Real.rpow_nonneg (by linarith [norm_nonneg (P.1 - Q.1), abs_nonneg (P.2 - Q.2)]) _))
          _ ≤ (4 ^ sDecay d * L ^ (d - 1)) / W ^ sDecay d := by
              rw [mul_one]
              exact div_le_div₀ (by positivity) (hnum Q hQS) (Real.rpow_pos_of_pos hW0 _)
                (Real.rpow_le_rpow hW0.le hden hs0.le)
          _ = 4 ^ sDecay d * L ^ (d - 1) * W ^ (-sDecay d) := by
              rw [Real.rpow_neg hW0.le, div_eq_mul_inv]
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      calc (Aj.card : ℝ) * (4 ^ sDecay d * L ^ (d - 1) * W ^ (-sDecay d))
          ≤ (8 * (1 + Cf * 42 ^ d) * U * W) * (4 ^ sDecay d * L ^ (d - 1) * W ^ (-sDecay d)) :=
            mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = 4 ^ sDecay d * (8 * (1 + Cf * 42 ^ d)) * U * (W * W ^ (-sDecay d)) * L ^ (d - 1) := by
            ring
        _ ≤ 4 ^ sDecay d * (8 * (1 + Cf * 42 ^ d)) * U * W ^ (-(1 / 2 : ℝ)) * L ^ (d - 1) := by
            have hWpow : W * W ^ (-sDecay d) ≤ W ^ (-(1 / 2 : ℝ)) := by
              have e : W * W ^ (-sDecay d) = W ^ (1 - sDecay d) := by
                rw [Real.rpow_sub hW0, Real.rpow_one, Real.rpow_neg hW0.le, div_eq_mul_inv]
              rw [e]
              exact Real.rpow_le_rpow_of_exponent_le hW1 (by linarith)
            refine mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hWpow (by positivity)) (by positivity)
        _ = 4 ^ sDecay d * (8 * (1 + Cf * 42 ^ d)) * U * X ^ (-(1 / 2 : ℝ)) * L ^ (d - 1) *
              ((2 : ℝ) ^ j) ^ (-(1 / 2 : ℝ)) := by
            rw [Real.mul_rpow hX0.le (by positivity)]; ring
    refine (Finset.sum_le_sum hshell).trans ?_
    rw [← Finset.mul_sum]
    have hg := geom_two_pow_neg_sum (1 / 2) (by norm_num) M
    calc _ ≤ (4 ^ sDecay d * (8 * (1 + Cf * 42 ^ d)) * U * X ^ (-(1 / 2 : ℝ)) * L ^ (d - 1)) *
            (1 / (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))) :=
          mul_le_mul_of_nonneg_left hg (by positivity)
      _ = _ := by ring
  -- Bound `Stail` sum (`euclidParamNorm (P - Q) ≥ 20 * L`)
  have htail : ∑ Q ∈ Stail, f Q ≤
      4 ^ sDecay d * (Cf * 2 * 6 ^ d * (1 / (1 - (2 : ℝ) ^ (-(1 : ℝ))))) *
        U * L ^ (-(1 / 2 : ℝ)) * L ^ (d - 1) := by
    obtain ⟨M, hM⟩ := hdyad_cover Stail (20 * L) (by positivity)
      (fun Q hQ => not_lt.mp (Finset.mem_filter.mp hQ).2)
    have hsplit : ∑ Q ∈ Stail, f Q ≤
        ∑ j ∈ Finset.range M, ∑ Q ∈ Stail.filter (fun Q =>
            20 * L * (2 : ℝ) ^ j ≤ euclidParamNorm (P - Q) ∧
              euclidParamNorm (P - Q) < 2 * (20 * L * (2 : ℝ) ^ j)), f Q := by
      have h1 : ∀ Q ∈ Stail, f Q ≤ ∑ j ∈ Finset.range M,
            if 20 * L * (2 : ℝ) ^ j ≤ euclidParamNorm (P - Q) ∧
                euclidParamNorm (P - Q) < 2 * (20 * L * (2 : ℝ) ^ j)
            then f Q else 0 := by
        intro Q hQ
        obtain ⟨j, hj, hQj⟩ := hM Q hQ
        have hQS : Q ∈ S := (Finset.mem_filter.mp (Finset.mem_filter.mp hQ).1).1
        calc f Q = (if 20 * L * (2 : ℝ) ^ j ≤ euclidParamNorm (P - Q) ∧
                    euclidParamNorm (P - Q) < 2 * (20 * L * (2 : ℝ) ^ j) then f Q else 0) :=
                  (if_pos hQj).symm
          _ ≤ _ := Finset.single_le_sum
              (f := fun i => if 20 * L * (2 : ℝ) ^ i ≤ euclidParamNorm (P - Q) ∧ euclidParamNorm (P - Q) < 2 * (20 * L * (2 : ℝ) ^ i) then f Q else 0)
              (fun i _ => by
                by_cases hc : 20 * L * (2 : ℝ) ^ i ≤ euclidParamNorm (P - Q) ∧ euclidParamNorm (P - Q) < 2 * (20 * L * (2 : ℝ) ^ i)
                · rw [if_pos hc]; exact hkern_nn Q hQS
                · rw [if_neg hc]) hj
      refine (Finset.sum_le_sum h1).trans ?_
      rw [Finset.sum_comm]
      exact Finset.sum_le_sum (fun j _ => le_of_eq (Finset.sum_filter _ _).symm)
    refine hsplit.trans ?_
    have hshell : ∀ j ∈ Finset.range M,
        ∑ Q ∈ Stail.filter (fun Q =>
            20 * L * (2 : ℝ) ^ j ≤ euclidParamNorm (P - Q) ∧
              euclidParamNorm (P - Q) < 2 * (20 * L * (2 : ℝ) ^ j)), f Q ≤
        4 ^ sDecay d * (Cf * 2 * 6 ^ d) * U * L ^ (-(1 / 2 : ℝ)) * L ^ (d - 1) *
          ((2 : ℝ) ^ j) ^ (-(1 : ℝ)) := by
      intro j _
      set W := 20 * L * (2 : ℝ) ^ j
      have hW_ge : 20 * L ≤ W := by
        have : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
        nlinarith
      have hW0 : 0 < W := by linarith
      set Aj := Stail.filter (fun Q => W ≤ euclidParamNorm (P - Q) ∧ euclidParamNorm (P - Q) < 2 * W)
      have hcard : (Aj.card : ℝ) ≤ Cf * 2 * U * L * (3 * W / L) ^ d := by
        have hsub : Aj ⊆ S.filter (fun Q => 0 ≤ ‖Q.1 - P.1‖ ∧ ‖Q.1 - P.1‖ ≤ 2 * W) := by
          intro Q hQ
          rw [Finset.mem_filter] at hQ ⊢
          have hQS : Q ∈ S := (Finset.mem_filter.mp (Finset.mem_filter.mp hQ.1).1).1
          refine ⟨hQS, norm_nonneg _, ?_⟩
          have hnorm : ‖Q.1 - P.1‖ ≤ euclidParamNorm (P - Q) := by
            rw [norm_sub_rev]; unfold euclidParamNorm
            refine (Real.le_sqrt (norm_nonneg _) (by positivity)).mpr ?_
            change ‖P.1 - Q.1‖ ^ 2 ≤ ‖P.1 - Q.1‖ ^ 2 + (P.2 - Q.2) ^ 2
            linarith [sq_nonneg (P.2 - Q.2)]
          linarith [hQ.2.2]
        have h1 := (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans
          (hcount (2 * U) L S P.1 0 (2 * W) (by positivity) hL le_rfl (by positivity) hrad hF)
        have hmax : max (0 : ℝ) (0 - L) = 0 := max_eq_left (by linarith)
        rw [hmax, sub_zero] at h1
        refine h1.trans ?_
        have h2 : (2 * W + L) ^ (d - 1) * (2 * W + L) / L ^ d ≤ (3 * W / L) ^ d := by
          rw [← pow_succ, show d - 1 + 1 = d by omega, ← div_pow]
          exact pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right (by linarith) hL0.le) d
        have : 0 ≤ Cf * (2 * U) * L := by positivity
        nlinarith
      have hterm : ∀ Q ∈ Aj, f Q ≤ 4 ^ sDecay d * L ^ (d - 1) * (W / 2) ^ (-((d + 4 : ℕ) : ℝ)) := by
        intro Q hQ
        have hQS : Q ∈ S := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hQ).1).1).1
        have hQr := hrad Q hQS
        have hQW : W ≤ euclidParamNorm (P - Q) := (Finset.mem_filter.mp hQ).2.1
        have hPQ2 : |P.2 - Q.2| ≤ L := by rw [abs_le]; constructor <;> linarith [hPr.1, hPr.2, hQr.1, hQr.2]
        have hD0 : W - L ≤ ‖P.1 - Q.1‖ := by
          have hsq : euclidParamNorm (P - Q) ^ 2 ≤ (‖P.1 - Q.1‖ + |P.2 - Q.2|) ^ 2 := by
            unfold euclidParamNorm; rw [Real.sq_sqrt (by positivity)]
            change ‖P.1 - Q.1‖ ^ 2 + (P.2 - Q.2) ^ 2 ≤ (‖P.1 - Q.1‖ + |P.2 - Q.2|) ^ 2
            have : (P.2 - Q.2) ^ 2 = |P.2 - Q.2| ^ 2 := (sq_abs _).symm
            nlinarith [mul_nonneg (norm_nonneg (P.1 - Q.1)) (abs_nonneg (P.2 - Q.2))]
          have h0e : 0 ≤ euclidParamNorm (P - Q) := Real.sqrt_nonneg _
          have := (sq_le_sq₀ h0e (by positivity)).mp hsq
          linarith
        have hHge : W / 2 ≤ min |P.2 + Q.2 - ‖P.1 - Q.1‖|
            (min |‖P.1 - Q.1‖ + P.2 - Q.2| |‖P.1 - Q.1‖ + Q.2 - P.2|) := by
          refine le_min ?_ (le_min ?_ ?_)
          · exact le_trans (by linarith [hPr.2, hQr.2, hD0, hW_ge]) (neg_le_abs _)
          · exact le_trans (by linarith [hPr.1, hQr.2, hD0, hW_ge]) (le_abs_self _)
          · exact le_trans (by linarith [hPr.2, hQr.1, hD0, hW_ge]) (le_abs_self _)
        have hden1 : (1 : ℝ) ≤ (1 + ‖P.1 - Q.1‖ + |P.2 - Q.2|) ^ sDecay d :=
          Real.one_le_rpow (by linarith [norm_nonneg (P.1 - Q.1), abs_nonneg (P.2 - Q.2)]) hs0.le
        have h1 : (P.2 * Q.2) ^ sDecay d / (1 + ‖P.1 - Q.1‖ + |P.2 - Q.2|) ^ sDecay d ≤
            4 ^ sDecay d * L ^ (d - 1) :=
          (div_le_self (Real.rpow_nonneg (mul_nonneg (by linarith [hPr.1]) (by linarith [hQr.1])) _) hden1).trans
            (hnum Q hQS)
        have hmin0 : 0 ≤ min |P.2 + Q.2 - ‖P.1 - Q.1‖|
            (min |‖P.1 - Q.1‖ + P.2 - Q.2| |‖P.1 - Q.1‖ + Q.2 - P.2|) :=
          le_min (abs_nonneg _) (le_min (abs_nonneg _) (abs_nonneg _))
        have h2 : (1 + min |P.2 + Q.2 - ‖P.1 - Q.1‖|
            (min |‖P.1 - Q.1‖ + P.2 - Q.2| |‖P.1 - Q.1‖ + Q.2 - P.2|)) ^ (-((d + 4 : ℕ) : ℝ)) ≤
            (W / 2) ^ (-((d + 4 : ℕ) : ℝ)) := by
          rw [Real.rpow_neg (by linarith), Real.rpow_neg (by positivity)]
          exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _)
            (Real.rpow_le_rpow (by positivity) (by linarith) (by positivity))
        dsimp only [f]
        exact mul_le_mul h1 h2 (Real.rpow_nonneg (by linarith) _) (by positivity)
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      calc (Aj.card : ℝ) * (4 ^ sDecay d * L ^ (d - 1) * (W / 2) ^ (-((d + 4 : ℕ) : ℝ)))
          ≤ (Cf * 2 * U * L * (3 * W / L) ^ d) *
              (4 ^ sDecay d * L ^ (d - 1) * (W / 2) ^ (-((d + 4 : ℕ) : ℝ))) :=
            mul_le_mul_of_nonneg_right hcard (by positivity)
        _ ≤ 4 ^ sDecay d * (Cf * 2 * 6 ^ d) * U * L ^ (-(1 / 2 : ℝ)) * L ^ (d - 1) *
              ((2 : ℝ) ^ j) ^ (-(1 : ℝ)) := by
            have hWpow : L * (3 * W / L) ^ d * (W / 2) ^ (-((d + 4 : ℕ) : ℝ)) ≤
                6 ^ d * L ^ (-(1 / 2 : ℝ)) * ((2 : ℝ) ^ j) ^ (-(1 : ℝ)) := by
              rw [Real.rpow_neg (by positivity), Real.rpow_natCast, div_pow, div_pow, mul_pow]
              have hW2 : W ^ (d + 4) = W ^ d * W ^ 4 := pow_add W d 4
              rw [hW2]
              have hsimp : L * (3 ^ d * W ^ d / L ^ d) * (W ^ d * W ^ 4 / 2 ^ (d + 4))⁻¹ =
                  (3 ^ d * 2 ^ (d + 4)) * (L / L ^ d) / W ^ 4 := by
                have hWdn : W ^ d ≠ 0 := (pow_pos hW0 d).ne'
                have hLdn : L ^ d ≠ 0 := (pow_pos hL0 d).ne'
                field_simp
              rw [hsimp]
              have hL1d : L / L ^ d ≤ 1 :=
                (div_le_one (pow_pos hL0 d)).mpr
                  (le_trans (pow_one L).symm.le (pow_le_pow_right₀ hL (by omega)))
              have hW4 : 16 * (L * (2 : ℝ) ^ j) ≤ W ^ 4 := by
                have hW1 : 20 ≤ W := by linarith
                have hL2j : L * (2 : ℝ) ^ j ≤ W := by
                  have h2j : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
                  change L * (2 : ℝ) ^ j ≤ 20 * L * (2 : ℝ) ^ j
                  nlinarith
                have hW2 : 400 ≤ W ^ 2 := by nlinarith
                have h16 : 16 ≤ W ^ 3 := by nlinarith
                calc 16 * (L * (2 : ℝ) ^ j) ≤ W ^ 3 * W := mul_le_mul h16 hL2j (by positivity) (by positivity)
                  _ = W ^ 4 := by ring
              have h6d : (3 : ℝ) ^ d * 2 ^ (d + 4) = 6 ^ d * 16 := by
                rw [pow_add, show (2 : ℝ) ^ 4 = 16 by norm_num, show (6 : ℝ) = 3 * 2 by norm_num, mul_pow]
                ring
              rw [h6d]
              have hLhalf : L ^ (-(1 / 2 : ℝ)) ≥ L⁻¹ := by
                rw [← Real.rpow_neg_one]
                exact Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
              have h2j : ((2 : ℝ) ^ j) ^ (-(1 : ℝ)) = ((2 : ℝ) ^ j)⁻¹ := by
                rw [Real.rpow_neg_one]
              rw [h2j]
              calc 6 ^ d * 16 * (L / L ^ d) / W ^ 4
                  ≤ 6 ^ d * 16 * 1 / (16 * (L * (2 : ℝ) ^ j)) := by
                    exact div_le_div₀ (by positivity)
                      (mul_le_mul_of_nonneg_left hL1d (by positivity))
                      (by positivity) hW4
                _ = 6 ^ d * L⁻¹ * ((2 : ℝ) ^ j)⁻¹ := by field_simp
                _ ≤ 6 ^ d * L ^ (-(1 / 2 : ℝ)) * ((2 : ℝ) ^ j)⁻¹ := by
                    refine mul_le_mul_of_nonneg_right
                      (mul_le_mul_of_nonneg_left hLhalf (by positivity)) (by positivity)
            have : 0 ≤ 4 ^ sDecay d * (Cf * 2) * U * L ^ (d - 1) := by positivity
            calc (Cf * 2 * U * L * (3 * W / L) ^ d) *
                    (4 ^ sDecay d * L ^ (d - 1) * (W / 2) ^ (-((d + 4 : ℕ) : ℝ)))
                = (4 ^ sDecay d * (Cf * 2) * U * L ^ (d - 1)) *
                    (L * (3 * W / L) ^ d * (W / 2) ^ (-((d + 4 : ℕ) : ℝ))) := by ring
              _ ≤ (4 ^ sDecay d * (Cf * 2) * U * L ^ (d - 1)) *
                    (6 ^ d * L ^ (-(1 / 2 : ℝ)) * ((2 : ℝ) ^ j) ^ (-(1 : ℝ))) :=
                  mul_le_mul_of_nonneg_left hWpow this
              _ = _ := by ring
    refine (Finset.sum_le_sum hshell).trans ?_
    rw [← Finset.mul_sum]
    have hg := geom_two_pow_neg_sum 1 (by norm_num) M
    calc _ ≤ (4 ^ sDecay d * (Cf * 2 * 6 ^ d) * U * L ^ (-(1 / 2 : ℝ)) * L ^ (d - 1)) *
            (1 / (1 - (2 : ℝ) ^ (-(1 : ℝ)))) :=
          mul_le_mul_of_nonneg_left hg (by positivity)
      _ = _ := by ring
  -- Combine `Smid` and `Stail`
  change ∑ Q ∈ Sfar, f Q ≤ _
  have hdisj : ∑ Q ∈ Sfar, f Q = ∑ Q ∈ Smid, f Q + ∑ Q ∈ Stail, f Q :=
    (Finset.sum_filter_add_sum_filter_not Sfar _ _).symm
  rw [hdisj]
  refine (add_le_add hmid htail).trans ?_
  have h1 : 0 ≤ U * X ^ (-(1 / 2 : ℝ)) * L ^ (d - 1) := by positivity
  have h2 : 0 ≤ U * L ^ (-(1 / 2 : ℝ)) * L ^ (d - 1) := by positivity
  have hc1 : 0 ≤ 4 ^ sDecay d * (8 * (1 + Cf * 42 ^ d) * (1 / (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ))))) :=
    mul_nonneg (by positivity) (mul_nonneg (by positivity) hG1.le)
  have hc2 : 0 ≤ 4 ^ sDecay d * (Cf * 2 * 6 ^ d * (1 / (1 - (2 : ℝ) ^ (-(1 : ℝ))))) :=
    mul_nonneg (by positivity) (mul_nonneg (by positivity) hG2.le)
  nlinarith

set_option maxHeartbeats 600000 in
/-- Cross-scale far-pair sum for `d ≥ 4`: for `P ∈ S_L` and `256 * t ≤ L`, sums the Lemma 4.2
kernel over all `Q ∈ S_t`. -/
private lemma cross_scale_far_sum {d : ℕ} (hd : 4 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (U L t : ℝ) (St : Finset (Param d)) (P : Param d),
      1 ≤ U → 1 ≤ t → 256 * t ≤ L → L ≤ P.2 → P.2 < 2 * L →
      (∀ Q ∈ St, t ≤ Q.2 ∧ Q.2 < 2 * t) →
      FrostmanBallBound (2 * U) t St →
      ∑ Q ∈ St,
        (P.2 * Q.2) ^ sDecay d / (1 + ‖P.1 - Q.1‖ + |P.2 - Q.2|) ^ sDecay d *
          (1 + min |P.2 + Q.2 - ‖P.1 - Q.1‖|
            (min |‖P.1 - Q.1‖ + P.2 - Q.2| |‖P.1 - Q.1‖ + Q.2 - P.2|)) ^ (-((d + 4 : ℕ) : ℝ)) ≤
      C * U * t ^ (-(1 / 2 : ℝ)) * L ^ (d - 1) := by
  obtain ⟨Cf, hCf, hcount⟩ := frostman_shell_count hd
  have hs : (3 / 2 : ℝ) ≤ sDecay d := by
    unfold sDecay
    have : (4 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hs0 : 0 < sDecay d := by linarith
  have hG1 : 0 < 1 / (1 - (2 : ℝ) ^ (-(1 : ℝ))) := by
    refine div_pos one_pos (sub_pos.mpr ?_)
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) (by norm_num))
  refine ⟨8 ^ sDecay d * Cf * 2 * (4 ^ (d - 1) * 18 +
      27 ^ (d - 1) * 6 * 24 ^ 2 * (1 / (1 - (2 : ℝ) ^ (-(1 : ℝ)))) +
      6 ^ d * (1 / (1 - (2 : ℝ) ^ (-(1 : ℝ))))),
    mul_pos (by positivity) (add_pos (add_pos (by positivity) (mul_pos (by positivity) hG1)) (mul_pos (by positivity) hG1)), ?_⟩
  intro U L t St P hU ht htL hPL1 hPL2 hrad hF
  have ht0 : 0 < t := by linarith
  have hL0 : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  -- Universal ratio bound for all `Q ∈ St`: `(P.2 * Q.2)^s / (1 + D₀ + |P.2 - Q.2|)^s ≤ 8^s * t^s`
  have hratio : ∀ Q ∈ St,
      (P.2 * Q.2) ^ sDecay d / (1 + ‖P.1 - Q.1‖ + |P.2 - Q.2|) ^ sDecay d ≤
        8 ^ sDecay d * t ^ sDecay d := by
    intro Q hQ
    have hQr := hrad Q hQ
    have hnum : P.2 * Q.2 ≤ 4 * L * t := by nlinarith
    have hden : L / 2 ≤ 1 + ‖P.1 - Q.1‖ + |P.2 - Q.2| := by
      have : P.2 - Q.2 ≤ |P.2 - Q.2| := le_abs_self _
      linarith [norm_nonneg (P.1 - Q.1)]
    calc (P.2 * Q.2) ^ sDecay d / (1 + ‖P.1 - Q.1‖ + |P.2 - Q.2|) ^ sDecay d
        ≤ (4 * L * t) ^ sDecay d / (L / 2) ^ sDecay d :=
          div_le_div₀ (by positivity)
            (Real.rpow_le_rpow (mul_nonneg (by linarith) (by linarith [hQr.1])) hnum hs0.le)
            (Real.rpow_pos_of_pos (by positivity) _)
            (Real.rpow_le_rpow (by positivity) hden hs0.le)
      _ = ((4 * L * t) / (L / 2)) ^ sDecay d := (Real.div_rpow (by positivity) (by positivity) _).symm
      _ = (8 * t) ^ sDecay d := by congr 1; field_simp; ring
      _ = 8 ^ sDecay d * t ^ sDecay d := Real.mul_rpow (by norm_num) ht0.le
  -- Useful power identity: `t * t^s / t^d = t^{-s} ≤ t^{-1/2}` and `t * t^s / t^{d-1} = t^{1-s} ≤ t^{-1/2}`
  have ht1s : t * t ^ sDecay d / t ^ (d - 1) ≤ t ^ (-(1 / 2 : ℝ)) := by
    have e1 : t * t ^ sDecay d / t ^ (d - 1) = t ^ (1 - sDecay d) := by
      have hdm : ((d - 1 : ℕ) : ℝ) = 2 * sDecay d := by
        unfold sDecay; rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [← Real.rpow_natCast t (d - 1), hdm, ← Real.rpow_one_add' ht0.le (by linarith),
        ← Real.rpow_sub ht0]
      congr 1; ring
    rw [e1]
    exact Real.rpow_le_rpow_of_exponent_le ht (by linarith)
  have hts : t * t ^ sDecay d / t ^ d ≤ t ^ (-(1 / 2 : ℝ)) := by
    have e1 : t * t ^ sDecay d / t ^ d = (t * t ^ sDecay d / t ^ (d - 1)) / t := by
      rw [div_div, ← pow_succ, show d - 1 + 1 = d by omega]
    rw [e1]
    exact (div_le_self (by positivity) ht).trans ht1s
  -- Split `St` into near (`|D₀ - P.2| < 8 t`), mid (`8 t ≤ |D₀ - P.2| < 12 L`), far (`12 L ≤ |D₀ - P.2|`)
  set Snear := St.filter (fun Q => |‖P.1 - Q.1‖ - P.2| < 8 * t)
  set Srest := St.filter (fun Q => ¬ |‖P.1 - Q.1‖ - P.2| < 8 * t)
  set Smid := Srest.filter (fun Q => |‖P.1 - Q.1‖ - P.2| < 12 * L)
  set Sfar := Srest.filter (fun Q => ¬ |‖P.1 - Q.1‖ - P.2| < 12 * L)
  -- Dyadic cover helper for any nonnegative function `f : Param d → ℝ`
  have hdyad : ∀ (A : Finset (Param d)) (f : Param d → ℝ) (R₀ : ℝ), 0 < R₀ →
      (∀ Q ∈ A, R₀ ≤ f Q) →
      ∃ M : ℕ, ∀ Q ∈ A, ∃ j ∈ Finset.range M,
        R₀ * (2 : ℝ) ^ j ≤ f Q ∧ f Q < 2 * (R₀ * (2 : ℝ) ^ j) := by
    intro A f R₀ hR₀ hAmin
    rcases A.eq_empty_or_nonempty with rfl | hne
    · exact ⟨0, fun Q hQ => absurd hQ (Finset.notMem_empty Q)⟩
    · obtain ⟨Qmax, _, hle⟩ := Finset.exists_max_image A f hne
      obtain ⟨M, hM⟩ := pow_unbounded_of_one_lt (f Qmax / R₀ + 1) (one_lt_two (α := ℝ))
      refine ⟨M + 1, fun Q hQ => ?_⟩
      have hQ1 : 1 ≤ f Q / R₀ := (one_le_div hR₀).mpr (hAmin Q hQ)
      have hQM : f Q / R₀ < (2 : ℝ) ^ M := by
        have := div_le_div_of_nonneg_right (hle Q hQ) hR₀.le; linarith
      have hS : ((Finset.range (M + 1)).filter (fun j => (2 : ℝ) ^ j ≤ f Q / R₀)).Nonempty :=
        ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ M), by simpa using hQ1⟩⟩
      let j := ((Finset.range (M + 1)).filter (fun j => (2 : ℝ) ^ j ≤ f Q / R₀)).max' hS
      have hjmem : j ∈ (Finset.range (M + 1)).filter (fun j => (2 : ℝ) ^ j ≤ f Q / R₀) :=
        Finset.max'_mem _ hS
      have hj1 : (2 : ℝ) ^ j ≤ f Q / R₀ := (Finset.mem_filter.mp hjmem).2
      have hjlt : j < M := by
        by_contra hge
        have hjeq : j = M := by have := Finset.mem_range.mp (Finset.mem_filter.mp hjmem).1; omega
        rw [hjeq] at hj1; linarith
      have hj2 : f Q / R₀ < (2 : ℝ) ^ (j + 1) := by
        by_contra hc
        have hmem : j + 1 ∈ (Finset.range (M + 1)).filter (fun j => (2 : ℝ) ^ j ≤ f Q / R₀) :=
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), not_lt.mp hc⟩
        have hle' := Finset.le_max' ((Finset.range (M + 1)).filter (fun j => (2 : ℝ) ^ j ≤ f Q / R₀)) (j + 1) hmem
        change j + 1 ≤ j at hle'
        omega
      refine ⟨j, Finset.mem_range.mpr (by omega), by linarith [(le_div_iff₀ hR₀).mp hj1], ?_⟩
      rw [pow_succ] at hj2; linarith [(div_lt_iff₀ hR₀).mp hj2]
  -- 1. Near-tangency shell
  have hnear : ∑ Q ∈ Snear,
      (P.2 * Q.2) ^ sDecay d / (1 + ‖P.1 - Q.1‖ + |P.2 - Q.2|) ^ sDecay d *
        (1 + min |P.2 + Q.2 - ‖P.1 - Q.1‖|
          (min |‖P.1 - Q.1‖ + P.2 - Q.2| |‖P.1 - Q.1‖ + Q.2 - P.2|)) ^ (-((d + 4 : ℕ) : ℝ)) ≤
      8 ^ sDecay d * Cf * 2 * (4 ^ (d - 1) * 18) * U * t ^ (-(1 / 2 : ℝ)) * L ^ (d - 1) := by
    have hsub : Snear ⊆ St.filter (fun Q => P.2 - 8 * t ≤ ‖Q.1 - P.1‖ ∧ ‖Q.1 - P.1‖ ≤ P.2 + 8 * t) := by
      intro Q hQ
      rw [Finset.mem_filter] at hQ ⊢
      rw [norm_sub_rev]
      have h1 := abs_lt.mp hQ.2
      exact ⟨hQ.1, by linarith, by linarith⟩
    have hcard := (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans
      (hcount (2 * U) t St P.1 (P.2 - 8 * t) (P.2 + 8 * t) (by positivity) ht
        (by linarith) (by linarith) hrad hF)
    have hcard' : (Snear.card : ℝ) ≤ Cf * 2 * U * t * ((4 * L) ^ (d - 1) * (18 * t) / t ^ d) := by
      refine hcard.trans ?_
      have hR2 : P.2 + 8 * t + t ≤ 4 * L := by linarith
      have hmax : P.2 - 9 * t ≤ max (0 : ℝ) (P.2 - 8 * t - t) :=
        le_trans (by linarith) (le_max_right _ _)
      have hdiff : (P.2 + 8 * t + t) - max (0 : ℝ) (P.2 - 8 * t - t) ≤ 18 * t := by linarith
      have hdiff0 : 0 ≤ (P.2 + 8 * t + t) - max (0 : ℝ) (P.2 - 8 * t - t) := by
        have : max (0 : ℝ) (P.2 - 8 * t - t) ≤ P.2 + 8 * t + t := max_le (by linarith) (by linarith)
        linarith
      have hpow : (P.2 + 8 * t + t) ^ (d - 1) ≤ (4 * L) ^ (d - 1) :=
        pow_le_pow_left₀ (by linarith) hR2 _
      have hfrac : (P.2 + 8 * t + t) ^ (d - 1) *
          ((P.2 + 8 * t + t) - max 0 (P.2 - 8 * t - t)) / t ^ d ≤
          (4 * L) ^ (d - 1) * (18 * t) / t ^ d :=
        div_le_div_of_nonneg_right
          (mul_le_mul hpow hdiff hdiff0 (by positivity)) (by positivity)
      calc Cf * (2 * U) * t * _ = Cf * 2 * U * t * _ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hfrac (by positivity)
    have hterm : ∀ Q ∈ Snear,
        (P.2 * Q.2) ^ sDecay d / (1 + ‖P.1 - Q.1‖ + |P.2 - Q.2|) ^ sDecay d *
          (1 + min |P.2 + Q.2 - ‖P.1 - Q.1‖|
            (min |‖P.1 - Q.1‖ + P.2 - Q.2| |‖P.1 - Q.1‖ + Q.2 - P.2|)) ^ (-((d + 4 : ℕ) : ℝ)) ≤
        8 ^ sDecay d * t ^ sDecay d := by
      intro Q hQ
      have hQr := hrad Q (Finset.mem_filter.mp hQ).1
      have hmin0 : 0 ≤ min |P.2 + Q.2 - ‖P.1 - Q.1‖|
          (min |‖P.1 - Q.1‖ + P.2 - Q.2| |‖P.1 - Q.1‖ + Q.2 - P.2|) :=
        le_min (abs_nonneg _) (le_min (abs_nonneg _) (abs_nonneg _))
      have hHle1 : (1 + min |P.2 + Q.2 - ‖P.1 - Q.1‖|
          (min |‖P.1 - Q.1‖ + P.2 - Q.2| |‖P.1 - Q.1‖ + Q.2 - P.2|)) ^ (-((d + 4 : ℕ) : ℝ)) ≤ 1 := by
        rw [Real.rpow_neg (by linarith)]
        exact inv_le_one_of_one_le₀ (Real.one_le_rpow (by linarith) (by positivity))
      calc _ ≤ (P.2 * Q.2) ^ sDecay d / (1 + ‖P.1 - Q.1‖ + |P.2 - Q.2|) ^ sDecay d * 1 :=
            mul_le_mul_of_nonneg_left hHle1 (div_nonneg (Real.rpow_nonneg (mul_nonneg (by linarith) (by linarith)) _)
              (Real.rpow_nonneg (by linarith [norm_nonneg (P.1 - Q.1), abs_nonneg (P.2 - Q.2)]) _))
        _ ≤ _ := by rw [mul_one]; exact hratio Q (Finset.mem_filter.mp hQ).1
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    calc (Snear.card : ℝ) * (8 ^ sDecay d * t ^ sDecay d)
        ≤ (Cf * 2 * U * t * ((4 * L) ^ (d - 1) * (18 * t) / t ^ d)) *
            (8 ^ sDecay d * t ^ sDecay d) :=
          mul_le_mul_of_nonneg_right hcard' (by positivity)
      _ = 8 ^ sDecay d * Cf * 2 * (4 ^ (d - 1) * 18) * U *
            (t * t ^ sDecay d / t ^ (d - 1)) * L ^ (d - 1) := by
          rw [mul_pow (4 : ℝ) L, show t ^ d = t ^ (d - 1) * t by rw [← pow_succ]; congr 1; omega]
          field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left ht1s (by positivity)) (by positivity)
  let g (Q : Param d) : ℝ :=
    (P.2 * Q.2) ^ sDecay d / (1 + ‖P.1 - Q.1‖ + |P.2 - Q.2|) ^ sDecay d *
      (1 + min |P.2 + Q.2 - ‖P.1 - Q.1‖|
        (min |‖P.1 - Q.1‖ + P.2 - Q.2| |‖P.1 - Q.1‖ + Q.2 - P.2|)) ^ (-((d + 4 : ℕ) : ℝ))
  -- Kernel nonnegativity helper
  have hkern_nn : ∀ Q ∈ St, 0 ≤ g Q := by
    intro Q hQ
    have hQr := hrad Q hQ
    have hmin0 : 0 ≤ min |P.2 + Q.2 - ‖P.1 - Q.1‖|
        (min |‖P.1 - Q.1‖ + P.2 - Q.2| |‖P.1 - Q.1‖ + Q.2 - P.2|) :=
      le_min (abs_nonneg _) (le_min (abs_nonneg _) (abs_nonneg _))
    dsimp only [g]
    exact mul_nonneg (div_nonneg (Real.rpow_nonneg (mul_nonneg (by linarith) (by linarith)) _)
      (Real.rpow_nonneg (by linarith [norm_nonneg (P.1 - Q.1), abs_nonneg (P.2 - Q.2)]) _))
      (Real.rpow_nonneg (by linarith) _)
  -- 2. Intermediate shells (`8 t ≤ |D₀ - P.2| < 12 L`)
  have hmid : ∑ Q ∈ Smid, g Q ≤
      8 ^ sDecay d * Cf * 2 * (27 ^ (d - 1) * 6 * 24 ^ 2 * (1 / (1 - (2 : ℝ) ^ (-(1 : ℝ))))) *
        U * t ^ (-(1 / 2 : ℝ)) * L ^ (d - 1) := by
    obtain ⟨M, hM⟩ := hdyad Smid (fun Q => |‖P.1 - Q.1‖ - P.2|) (8 * t) (by positivity)
      (fun Q hQ => not_lt.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hQ).1).2)
    have hsplit : ∑ Q ∈ Smid, g Q ≤ ∑ j ∈ Finset.range M,
        ∑ Q ∈ Smid.filter (fun Q =>
          8 * t * (2 : ℝ) ^ j ≤ |‖P.1 - Q.1‖ - P.2| ∧ |‖P.1 - Q.1‖ - P.2| < 2 * (8 * t * (2 : ℝ) ^ j)),
          g Q := by
      have h1 : ∀ Q ∈ Smid, g Q ≤ ∑ j ∈ Finset.range M,
          if 8 * t * (2 : ℝ) ^ j ≤ |‖P.1 - Q.1‖ - P.2| ∧ |‖P.1 - Q.1‖ - P.2| < 2 * (8 * t * (2 : ℝ) ^ j)
          then g Q else 0 := by
        intro Q hQ
        obtain ⟨j, hj, hQj⟩ := hM Q hQ
        have hQSt : Q ∈ St := (Finset.mem_filter.mp (Finset.mem_filter.mp hQ).1).1
        calc g Q = (if 8 * t * (2 : ℝ) ^ j ≤ |‖P.1 - Q.1‖ - P.2| ∧
                    |‖P.1 - Q.1‖ - P.2| < 2 * (8 * t * (2 : ℝ) ^ j) then g Q else 0) :=
                  (if_pos hQj).symm
          _ ≤ _ := Finset.single_le_sum
              (f := fun i => if 8 * t * (2 : ℝ) ^ i ≤ |‖P.1 - Q.1‖ - P.2| ∧ |‖P.1 - Q.1‖ - P.2| < 2 * (8 * t * (2 : ℝ) ^ i) then g Q else 0)
              (fun i _ => by
                by_cases hc : 8 * t * (2 : ℝ) ^ i ≤ |‖P.1 - Q.1‖ - P.2| ∧ |‖P.1 - Q.1‖ - P.2| < 2 * (8 * t * (2 : ℝ) ^ i)
                · rw [if_pos hc]; exact hkern_nn Q hQSt
                · rw [if_neg hc]) hj
      refine (Finset.sum_le_sum h1).trans ?_
      rw [Finset.sum_comm]
      exact Finset.sum_le_sum (fun j _ => le_of_eq (Finset.sum_filter _ _).symm)
    refine hsplit.trans ?_
    have hshell : ∀ j ∈ Finset.range M,
        ∑ Q ∈ Smid.filter (fun Q =>
          8 * t * (2 : ℝ) ^ j ≤ |‖P.1 - Q.1‖ - P.2| ∧ |‖P.1 - Q.1‖ - P.2| < 2 * (8 * t * (2 : ℝ) ^ j)),
          (P.2 * Q.2) ^ sDecay d / (1 + ‖P.1 - Q.1‖ + |P.2 - Q.2|) ^ sDecay d *
            (1 + min |P.2 + Q.2 - ‖P.1 - Q.1‖|
              (min |‖P.1 - Q.1‖ + P.2 - Q.2| |‖P.1 - Q.1‖ + Q.2 - P.2|)) ^ (-((d + 4 : ℕ) : ℝ)) ≤
        8 ^ sDecay d * Cf * 2 * (27 ^ (d - 1) * 6 * 24 ^ 2) * U * t ^ (-(1 / 2 : ℝ)) *
          L ^ (d - 1) * ((2 : ℝ) ^ j) ^ (-(1 : ℝ)) := by
      intro j _
      set W := 8 * t * (2 : ℝ) ^ j
      have hW_ge : 8 * t ≤ W := by
        have : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
        nlinarith
      have hW0 : 0 < W := by linarith
      set Aj := Smid.filter (fun Q => W ≤ |‖P.1 - Q.1‖ - P.2| ∧ |‖P.1 - Q.1‖ - P.2| < 2 * W)
      rcases Aj.eq_empty_or_nonempty with hAe | ⟨Q0, hQ0⟩
      · rw [hAe, Finset.sum_empty]; positivity
      have hW12L : W < 12 * L := by
        have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hQ0).1).2
        have h2 := (Finset.mem_filter.mp hQ0).2.1
        linarith
      have hsub : Aj ⊆ St.filter (fun Q =>
          max 0 (P.2 - 2 * W) ≤ ‖Q.1 - P.1‖ ∧ ‖Q.1 - P.1‖ ≤ P.2 + 2 * W) := by
        intro Q hQ
        rw [Finset.mem_filter] at hQ ⊢
        have hQSt : Q ∈ St := (Finset.mem_filter.mp (Finset.mem_filter.mp hQ.1).1).1
        rw [norm_sub_rev]
        have h1 := abs_lt.mp hQ.2.2
        exact ⟨hQSt, max_le (norm_nonneg _) (by linarith), by linarith⟩
      have hcard := (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans
        (hcount (2 * U) t St P.1 (max 0 (P.2 - 2 * W)) (P.2 + 2 * W) (by positivity) ht
          (le_max_left _ _) (max_le (by linarith) (by linarith)) hrad hF)
      have hcard' : (Aj.card : ℝ) ≤ Cf * 2 * U * t * ((27 * L) ^ (d - 1) * (6 * W) / t ^ d) := by
        refine hcard.trans ?_
        have hR2 : P.2 + 2 * W + t ≤ 27 * L := by linarith
        have hmax1 : P.2 - 2 * W - t ≤ max (0 : ℝ) (max 0 (P.2 - 2 * W) - t) :=
          le_trans (sub_le_sub_right (le_max_right _ _) t) (le_max_right _ _)
        have hdiff : (P.2 + 2 * W + t) - max (0 : ℝ) (max 0 (P.2 - 2 * W) - t) ≤ 6 * W := by
          linarith
        have hdiff0 : 0 ≤ (P.2 + 2 * W + t) - max (0 : ℝ) (max 0 (P.2 - 2 * W) - t) := by
          have h1 : max (0 : ℝ) (P.2 - 2 * W) ≤ P.2 + 2 * W := max_le (by linarith) (by linarith)
          have h2 : max (0 : ℝ) (max 0 (P.2 - 2 * W) - t) ≤ P.2 + 2 * W + t :=
            max_le (by linarith) (by linarith)
          linarith
        have hpow : (P.2 + 2 * W + t) ^ (d - 1) ≤ (27 * L) ^ (d - 1) :=
          pow_le_pow_left₀ (by linarith) hR2 _
        have hfrac : (P.2 + 2 * W + t) ^ (d - 1) *
            ((P.2 + 2 * W + t) - max 0 (max 0 (P.2 - 2 * W) - t)) / t ^ d ≤
            (27 * L) ^ (d - 1) * (6 * W) / t ^ d :=
          div_le_div_of_nonneg_right (mul_le_mul hpow hdiff hdiff0 (by positivity)) (by positivity)
        calc Cf * (2 * U) * t * _ = Cf * 2 * U * t * _ := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hfrac (by positivity)
      have hterm : ∀ Q ∈ Aj,
          (P.2 * Q.2) ^ sDecay d / (1 + ‖P.1 - Q.1‖ + |P.2 - Q.2|) ^ sDecay d *
            (1 + min |P.2 + Q.2 - ‖P.1 - Q.1‖|
              (min |‖P.1 - Q.1‖ + P.2 - Q.2| |‖P.1 - Q.1‖ + Q.2 - P.2|)) ^ (-((d + 4 : ℕ) : ℝ)) ≤
          8 ^ sDecay d * t ^ sDecay d * (W / 24) ^ (-(2 : ℝ)) := by
        intro Q hQ
        have hQSt : Q ∈ St := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hQ).1).1).1
        have hQr := hrad Q hQSt
        have hQW : W ≤ |‖P.1 - Q.1‖ - P.2| := (Finset.mem_filter.mp hQ).2.1
        have hHge : W / 24 ≤ min |P.2 + Q.2 - ‖P.1 - Q.1‖|
            (min |‖P.1 - Q.1‖ + P.2 - Q.2| |‖P.1 - Q.1‖ + Q.2 - P.2|) := by
          refine le_min ?_ (le_min ?_ ?_)
          · have h1 := abs_sub_abs_le_abs_sub (P.2 - ‖P.1 - Q.1‖) (-Q.2)
            rw [abs_sub_comm P.2 ‖P.1 - Q.1‖, abs_neg, abs_of_pos (by linarith : 0 < Q.2),
              show P.2 - ‖P.1 - Q.1‖ - -Q.2 = P.2 + Q.2 - ‖P.1 - Q.1‖ by ring] at h1
            linarith
          · exact le_trans (by linarith [norm_nonneg (P.1 - Q.1)]) (le_abs_self _)
          · have h1 := abs_sub_abs_le_abs_sub (‖P.1 - Q.1‖ - P.2) (-Q.2)
            rw [abs_neg, abs_of_pos (by linarith : 0 < Q.2),
              show ‖P.1 - Q.1‖ - P.2 - -Q.2 = ‖P.1 - Q.1‖ + Q.2 - P.2 by ring] at h1
            linarith
        have hH2 : (1 + min |P.2 + Q.2 - ‖P.1 - Q.1‖|
            (min |‖P.1 - Q.1‖ + P.2 - Q.2| |‖P.1 - Q.1‖ + Q.2 - P.2|)) ^ (-((d + 4 : ℕ) : ℝ)) ≤
            (W / 24) ^ (-(2 : ℝ)) := by
          have hmin0 : 0 ≤ min |P.2 + Q.2 - ‖P.1 - Q.1‖|
              (min |‖P.1 - Q.1‖ + P.2 - Q.2| |‖P.1 - Q.1‖ + Q.2 - P.2|) :=
            le_min (abs_nonneg _) (le_min (abs_nonneg _) (abs_nonneg _))
          have h1 : (1 + min |P.2 + Q.2 - ‖P.1 - Q.1‖|
              (min |‖P.1 - Q.1‖ + P.2 - Q.2| |‖P.1 - Q.1‖ + Q.2 - P.2|)) ^ (-((d + 4 : ℕ) : ℝ)) ≤
              (1 + min |P.2 + Q.2 - ‖P.1 - Q.1‖|
              (min |‖P.1 - Q.1‖ + P.2 - Q.2| |‖P.1 - Q.1‖ + Q.2 - P.2|)) ^ (-(2 : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by push_cast; linarith)
          refine h1.trans ?_
          rw [Real.rpow_neg (by linarith), Real.rpow_neg (by positivity)]
          exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _)
            (Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num))
        have hmin0 : 0 ≤ min |P.2 + Q.2 - ‖P.1 - Q.1‖|
            (min |‖P.1 - Q.1‖ + P.2 - Q.2| |‖P.1 - Q.1‖ + Q.2 - P.2|) :=
          le_min (abs_nonneg _) (le_min (abs_nonneg _) (abs_nonneg _))
        exact mul_le_mul (hratio Q hQSt) hH2 (Real.rpow_nonneg (by linarith) _) (by positivity)
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      calc (Aj.card : ℝ) * (8 ^ sDecay d * t ^ sDecay d * (W / 24) ^ (-(2 : ℝ)))
          ≤ (Cf * 2 * U * t * ((27 * L) ^ (d - 1) * (6 * W) / t ^ d)) *
              (8 ^ sDecay d * t ^ sDecay d * (W / 24) ^ (-(2 : ℝ))) :=
            mul_le_mul_of_nonneg_right hcard' (by positivity)
        _ = 8 ^ sDecay d * Cf * 2 * (27 ^ (d - 1) * 6 * 24 ^ 2) * U *
              (t * t ^ sDecay d / t ^ d) * L ^ (d - 1) * W⁻¹ := by
            rw [Real.rpow_neg (by positivity), Real.rpow_two, mul_pow (27 : ℝ) L, div_pow]
            field_simp
        _ ≤ 8 ^ sDecay d * Cf * 2 * (27 ^ (d - 1) * 6 * 24 ^ 2) * U *
              t ^ (-(1 / 2 : ℝ)) * L ^ (d - 1) * ((2 : ℝ) ^ j) ^ (-(1 : ℝ)) := by
            have hWinv : W⁻¹ ≤ ((2 : ℝ) ^ j) ^ (-(1 : ℝ)) := by
              rw [Real.rpow_neg_one]
              exact inv_anti₀ (by positivity) (by show (2 : ℝ) ^ j ≤ 8 * t * (2 : ℝ) ^ j; nlinarith [pow_pos (show (0 : ℝ) < 2 by norm_num) j])
            exact mul_le_mul
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hts (by positivity)) (by positivity))
              hWinv (by positivity) (by positivity)
    refine (Finset.sum_le_sum hshell).trans ?_
    rw [← Finset.mul_sum]
    have hg := geom_two_pow_neg_sum 1 (by norm_num) M
    calc _ ≤ (8 ^ sDecay d * Cf * 2 * (27 ^ (d - 1) * 6 * 24 ^ 2) * U *
            t ^ (-(1 / 2 : ℝ)) * L ^ (d - 1)) * (1 / (1 - (2 : ℝ) ^ (-(1 : ℝ)))) :=
          mul_le_mul_of_nonneg_left hg (by positivity)
      _ = _ := by ring
  -- 3. Far tail (`12 L ≤ |D₀ - P.2|`, hence `10 L ≤ D₀`)
  have hfar : ∑ Q ∈ Sfar, g Q ≤
      8 ^ sDecay d * Cf * 2 * (6 ^ d * (1 / (1 - (2 : ℝ) ^ (-(1 : ℝ))))) *
        U * t ^ (-(1 / 2 : ℝ)) * L ^ (d - 1) := by
    have hD0ge : ∀ Q ∈ Sfar, 10 * L ≤ ‖P.1 - Q.1‖ := by
      intro Q hQ
      have h1 : 12 * L ≤ |‖P.1 - Q.1‖ - P.2| := not_lt.mp (Finset.mem_filter.mp hQ).2
      rcases le_or_gt 0 (‖P.1 - Q.1‖ - P.2) with hpos | hneg
      · rw [abs_of_nonneg hpos] at h1; linarith
      · rw [abs_of_neg hneg] at h1; linarith [norm_nonneg (P.1 - Q.1)]
    obtain ⟨M, hM⟩ := hdyad Sfar (fun Q => ‖P.1 - Q.1‖) (10 * L) (by positivity) hD0ge
    have hsplit : ∑ Q ∈ Sfar, g Q ≤ ∑ j ∈ Finset.range M,
        ∑ Q ∈ Sfar.filter (fun Q =>
          10 * L * (2 : ℝ) ^ j ≤ ‖P.1 - Q.1‖ ∧ ‖P.1 - Q.1‖ < 2 * (10 * L * (2 : ℝ) ^ j)),
          g Q := by
      have h1 : ∀ Q ∈ Sfar, g Q ≤ ∑ j ∈ Finset.range M,
          if 10 * L * (2 : ℝ) ^ j ≤ ‖P.1 - Q.1‖ ∧ ‖P.1 - Q.1‖ < 2 * (10 * L * (2 : ℝ) ^ j)
          then g Q else 0 := by
        intro Q hQ
        obtain ⟨j, hj, hQj⟩ := hM Q hQ
        have hQSt : Q ∈ St := (Finset.mem_filter.mp (Finset.mem_filter.mp hQ).1).1
        calc g Q = (if 10 * L * (2 : ℝ) ^ j ≤ ‖P.1 - Q.1‖ ∧
                    ‖P.1 - Q.1‖ < 2 * (10 * L * (2 : ℝ) ^ j) then g Q else 0) :=
                  (if_pos hQj).symm
          _ ≤ _ := Finset.single_le_sum
              (f := fun i => if 10 * L * (2 : ℝ) ^ i ≤ ‖P.1 - Q.1‖ ∧ ‖P.1 - Q.1‖ < 2 * (10 * L * (2 : ℝ) ^ i) then g Q else 0)
              (fun i _ => by
                by_cases hc : 10 * L * (2 : ℝ) ^ i ≤ ‖P.1 - Q.1‖ ∧ ‖P.1 - Q.1‖ < 2 * (10 * L * (2 : ℝ) ^ i)
                · rw [if_pos hc]; exact hkern_nn Q hQSt
                · rw [if_neg hc]) hj
      refine (Finset.sum_le_sum h1).trans ?_
      rw [Finset.sum_comm]
      exact Finset.sum_le_sum (fun j _ => le_of_eq (Finset.sum_filter _ _).symm)
    refine hsplit.trans ?_
    have hshell : ∀ j ∈ Finset.range M,
        ∑ Q ∈ Sfar.filter (fun Q =>
          10 * L * (2 : ℝ) ^ j ≤ ‖P.1 - Q.1‖ ∧ ‖P.1 - Q.1‖ < 2 * (10 * L * (2 : ℝ) ^ j)),
          (P.2 * Q.2) ^ sDecay d / (1 + ‖P.1 - Q.1‖ + |P.2 - Q.2|) ^ sDecay d *
            (1 + min |P.2 + Q.2 - ‖P.1 - Q.1‖|
              (min |‖P.1 - Q.1‖ + P.2 - Q.2| |‖P.1 - Q.1‖ + Q.2 - P.2|)) ^ (-((d + 4 : ℕ) : ℝ)) ≤
        8 ^ sDecay d * Cf * 2 * 6 ^ d * U * t ^ (-(1 / 2 : ℝ)) *
          L ^ (d - 1) * ((2 : ℝ) ^ j) ^ (-(1 : ℝ)) := by
      intro j _
      set W := 10 * L * (2 : ℝ) ^ j
      have hW_ge : 10 * L ≤ W := by
        have : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
        nlinarith
      have hW0 : 0 < W := by linarith
      set Aj := Sfar.filter (fun Q => W ≤ ‖P.1 - Q.1‖ ∧ ‖P.1 - Q.1‖ < 2 * W)
      have hsub : Aj ⊆ St.filter (fun Q => 0 ≤ ‖Q.1 - P.1‖ ∧ ‖Q.1 - P.1‖ ≤ 2 * W) := by
        intro Q hQ
        rw [Finset.mem_filter] at hQ ⊢
        have hQSt : Q ∈ St := (Finset.mem_filter.mp (Finset.mem_filter.mp hQ.1).1).1
        rw [norm_sub_rev]
        exact ⟨hQSt, norm_nonneg _, hQ.2.2.le⟩
      have hcard := (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans
        (hcount (2 * U) t St P.1 0 (2 * W) (by positivity) ht le_rfl (by positivity) hrad hF)
      have hcard' : (Aj.card : ℝ) ≤ Cf * 2 * U * t * ((3 * W) ^ d / t ^ d) := by
        have hmax : max (0 : ℝ) (0 - t) = 0 := max_eq_left (by linarith)
        rw [hmax, sub_zero] at hcard
        refine hcard.trans ?_
        have hpow : (2 * W + t) ^ (d - 1) * (2 * W + t) ≤ (3 * W) ^ d := by
          rw [← pow_succ, show d - 1 + 1 = d by omega]
          exact pow_le_pow_left₀ (by linarith) (by linarith) d
        have hfrac := div_le_div_of_nonneg_right hpow (pow_nonneg ht0.le d)
        calc Cf * (2 * U) * t * _ = Cf * 2 * U * t * _ := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hfrac (by positivity)
      have hterm : ∀ Q ∈ Aj,
          (P.2 * Q.2) ^ sDecay d / (1 + ‖P.1 - Q.1‖ + |P.2 - Q.2|) ^ sDecay d *
            (1 + min |P.2 + Q.2 - ‖P.1 - Q.1‖|
              (min |‖P.1 - Q.1‖ + P.2 - Q.2| |‖P.1 - Q.1‖ + Q.2 - P.2|)) ^ (-((d + 4 : ℕ) : ℝ)) ≤
          8 ^ sDecay d * t ^ sDecay d * (W / 2) ^ (-((d + 4 : ℕ) : ℝ)) := by
        intro Q hQ
        have hQSt : Q ∈ St := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hQ).1).1).1
        have hQr := hrad Q hQSt
        have hQW : W ≤ ‖P.1 - Q.1‖ := (Finset.mem_filter.mp hQ).2.1
        have hHge : W / 2 ≤ min |P.2 + Q.2 - ‖P.1 - Q.1‖|
            (min |‖P.1 - Q.1‖ + P.2 - Q.2| |‖P.1 - Q.1‖ + Q.2 - P.2|) := by
          refine le_min ?_ (le_min ?_ ?_)
          · exact le_trans (by linarith) (neg_le_abs _)
          · exact le_trans (by linarith) (le_abs_self _)
          · exact le_trans (by linarith) (le_abs_self _)
        have hmin0 : 0 ≤ min |P.2 + Q.2 - ‖P.1 - Q.1‖|
            (min |‖P.1 - Q.1‖ + P.2 - Q.2| |‖P.1 - Q.1‖ + Q.2 - P.2|) :=
          le_min (abs_nonneg _) (le_min (abs_nonneg _) (abs_nonneg _))
        have hH2 : (1 + min |P.2 + Q.2 - ‖P.1 - Q.1‖|
            (min |‖P.1 - Q.1‖ + P.2 - Q.2| |‖P.1 - Q.1‖ + Q.2 - P.2|)) ^ (-((d + 4 : ℕ) : ℝ)) ≤
            (W / 2) ^ (-((d + 4 : ℕ) : ℝ)) := by
          rw [Real.rpow_neg (by linarith), Real.rpow_neg (by positivity)]
          exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _)
            (Real.rpow_le_rpow (by positivity) (by linarith) (by positivity))
        exact mul_le_mul (hratio Q hQSt) hH2 (Real.rpow_nonneg (by linarith) _) (by positivity)
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      calc (Aj.card : ℝ) * (8 ^ sDecay d * t ^ sDecay d * (W / 2) ^ (-((d + 4 : ℕ) : ℝ)))
          ≤ (Cf * 2 * U * t * ((3 * W) ^ d / t ^ d)) *
              (8 ^ sDecay d * t ^ sDecay d * (W / 2) ^ (-((d + 4 : ℕ) : ℝ))) :=
            mul_le_mul_of_nonneg_right hcard' (by positivity)
        _ = 8 ^ sDecay d * Cf * 2 * U * (t * t ^ sDecay d / t ^ d) *
              (6 ^ d * (16 / W ^ 4)) := by
            rw [Real.rpow_neg (by positivity), Real.rpow_natCast, div_pow, mul_pow (3 : ℝ) W,
              pow_add W d 4, pow_add (2 : ℝ) d 4, show (2 : ℝ) ^ 4 = 16 by norm_num]
            have h6 : (3 : ℝ) ^ d * 2 ^ d = 6 ^ d := by rw [← mul_pow]; norm_num
            have hWdn : W ^ d ≠ 0 := (pow_pos hW0 d).ne'
            rw [← h6]; field_simp
        _ ≤ 8 ^ sDecay d * Cf * 2 * 6 ^ d * U * t ^ (-(1 / 2 : ℝ)) *
              L ^ (d - 1) * ((2 : ℝ) ^ j) ^ (-(1 : ℝ)) := by
            have hW4 : 16 / W ^ 4 ≤ L ^ (d - 1) * ((2 : ℝ) ^ j) ^ (-(1 : ℝ)) := by
              rw [Real.rpow_neg_one]
              have hW1 : 16 * (2 : ℝ) ^ j ≤ W ^ 4 := by
                have hW10 : 10 ≤ W := by linarith
                have h2jW : (2 : ℝ) ^ j ≤ W := by
                  show (2 : ℝ) ^ j ≤ 10 * L * (2 : ℝ) ^ j
                  nlinarith [pow_pos (show (0 : ℝ) < 2 by norm_num) j]
                have hW2 : 100 ≤ W ^ 2 := by nlinarith
                have h16 : 16 ≤ W ^ 3 := by nlinarith
                calc 16 * (2 : ℝ) ^ j ≤ W ^ 3 * W := mul_le_mul h16 h2jW (by positivity) (by positivity)
                  _ = W ^ 4 := by ring
              have hLge1 : (1 : ℝ) ≤ L ^ (d - 1) := one_le_pow₀ hL1
              have h1 : 16 / W ^ 4 ≤ ((2 : ℝ) ^ j)⁻¹ := by
                rw [div_le_iff₀ (pow_pos hW0 4), inv_mul_eq_div, le_div_iff₀ (by positivity)]
                linarith
              nlinarith [inv_nonneg.mpr (pow_nonneg (show (0 : ℝ) ≤ 2 by norm_num) j)]
            calc 8 ^ sDecay d * Cf * 2 * U * (t * t ^ sDecay d / t ^ d) * (6 ^ d * (16 / W ^ 4))
                = 8 ^ sDecay d * Cf * 2 * 6 ^ d * U * (t * t ^ sDecay d / t ^ d) * (16 / W ^ 4) := by ring
              _ ≤ 8 ^ sDecay d * Cf * 2 * 6 ^ d * U * t ^ (-(1 / 2 : ℝ)) *
                    (L ^ (d - 1) * ((2 : ℝ) ^ j) ^ (-(1 : ℝ))) :=
                  mul_le_mul (mul_le_mul_of_nonneg_left hts (by positivity)) hW4 (by positivity) (by positivity)
              _ = _ := by ring
    refine (Finset.sum_le_sum hshell).trans ?_
    rw [← Finset.mul_sum]
    have hg := geom_two_pow_neg_sum 1 (by norm_num) M
    calc _ ≤ (8 ^ sDecay d * Cf * 2 * 6 ^ d * U * t ^ (-(1 / 2 : ℝ)) * L ^ (d - 1)) *
            (1 / (1 - (2 : ℝ) ^ (-(1 : ℝ)))) :=
          mul_le_mul_of_nonneg_left hg (by positivity)
      _ = _ := by ring
  -- Combine all three parts
  change ∑ Q ∈ St, g Q ≤ _
  have hdisj1 : ∑ Q ∈ St, g Q = ∑ Q ∈ Snear, g Q + ∑ Q ∈ Srest, g Q :=
    (Finset.sum_filter_add_sum_filter_not St _ _).symm
  have hdisj2 : ∑ Q ∈ Srest, g Q = ∑ Q ∈ Smid, g Q + ∑ Q ∈ Sfar, g Q :=
    (Finset.sum_filter_add_sum_filter_not Srest _ _).symm
  rw [hdisj1, hdisj2]
  refine (add_le_add hnear (add_le_add hmid hfar)).trans (le_of_eq ?_)
  ring

set_option maxHeartbeats 800000 in
/-- **Proposition 4.3 (global `L^2` assembly for `d ≥ 4`).** `B` depends only on
`d, χ`; the scale threshold `K` depends on the power bound `C0 * V ^ M` for `X`. -/
private lemma global_l2 (d : ℕ) (hd : 4 ≤ d) (hSig : SigmaExpansionProp d) (χ : ℝ → ℂ)
    (hχ1 : ContDiff ℝ (∞ : WithTop ℕ∞) χ) (hχ2 : HasCompactSupport χ)
    (hχ3 : tsupport χ ⊆ Ioi (0 : ℝ)) :
    ∃ B : ℝ, 10 ≤ B ∧ ∀ (Cb : ℕ → ℝ) (C0 M : ℝ), 1 ≤ C0 → 0 ≤ M →
      ∃ K C : ℝ, 1 ≤ K ∧ 0 < C ∧
        ∀ (V D X A U : ℝ) (scales : Finset ℕ) (S : ℕ → Finset (Param d)) (a : Param d → ℂ)
          (β : ℕ → Param d → Space d → ℂ),
          2 ≤ V → 1 ≤ D → (V * D) ^ B ≤ X → X ≤ C0 * V ^ M → 1 ≤ A →
          2 ≤ U → 2 * U ≤ V ^ 2 →
          (∀ m ∈ scales, V ^ K ≤ (2 : ℝ) ^ m) →
          DataOK U scales S → (∀ m ∈ scales, ∀ P ∈ S m, ‖a P‖ ≤ 1) →
          (∀ m ∈ scales, MaskReg Cb D (β m)) →
          (∀ m ∈ scales,
            ∑ ν ∈ (S m).image (cubeIdx X),
              ∫⁻ z, ENNReal.ofReal (‖flatSum d χ a (β m)
                  ((S m).filter (fun P => cubeIdx X P = ν)) z‖ ^ 2)
                  ∂((volume : Measure (Space d)).toSphere.prod volume) ≤
                ENNReal.ofReal (A * ((S m).card : ℝ))) →
          ∫⁻ x, ENNReal.ofReal (‖∑ m ∈ scales, maskedSum d χ a (β m) (S m) x‖ ^ 2) ≤
            ENNReal.ofReal (C * A * wt d scales S) := by
  obtain ⟨J, C_ip, hC_ip, hip⟩ := angular_inner_prod d hd χ hχ1 hχ2 hχ3 (d + 4)
  obtain ⟨C_l2, hC_l2, hcube_l2⟩ := cube_l2 hd hχ1 hχ2 hχ3
  obtain ⟨C_ss, hC_ss, hss_far⟩ := single_scale_far_sum hd
  obtain ⟨C_cs, hC_cs, hcs_far⟩ := cross_scale_far_sum hd
  refine ⟨max 10 (4 * (J : ℝ) + 4), le_max_left _ _, ?_⟩
  intro Cb C0 M hC0 hM
  set Mb : ℝ := 1 + ∑ j ∈ Finset.range (J + 1), |Cb j|
  have hMb1 : 1 ≤ Mb := by
    dsimp only [Mb]; linarith [Finset.sum_nonneg (fun j (_ : j ∈ Finset.range (J + 1)) => abs_nonneg (Cb j))]
  have hMb0 : 0 < Mb := by linarith
  -- Choose `K` large enough to absorb `C0 * V^M` in near-cube errors and cross-scale tails
  obtain ⟨κ, hκ⟩ := pow_unbounded_of_one_lt (16 * (d : ℝ) * C0 + 1) (one_lt_two (α := ℝ))
  let K : ℝ := max (1 + M + (κ : ℝ)) (max (12 * M + 4) (4 * (J : ℝ) * M + 6))
  have hK1 : 1 ≤ K := le_trans (by have : (0 : ℝ) ≤ (κ : ℝ) := Nat.cast_nonneg κ; linarith) (le_max_left _ _)
  have hGhalf : 0 < 1 / (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ))) := by
    refine div_pos one_pos (sub_pos.mpr ?_)
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) (by norm_num))
  -- Total constant `C` (independent of `V, D, X, A, U, scales, S, a, β`)
  let C_near : ℝ := (5 : ℝ) ^ (d + 1) * (2 * 8 ^ (d - 1) +
      C_l2 * (((|Cb 0| + |Cb 1| * C0) ^ 2 * ((d : ℝ) * C0) ^ 8 + |Cb 0| ^ 2) * ((d + 1 : ℕ) : ℝ) * C0))
  let C_single : ℝ := C_near + C_ip * Mb ^ 2 * C_ss * 2 * C0 ^ (2 * J)
  let C_cross : ℝ := 2 * C_ip * Mb ^ 2 * C0 ^ (2 * J) * C_cs * (1 / (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ))))
  refine ⟨K, 15 * C_single + C_cross, hK1, by positivity, ?_⟩
  intro V D X A U scales S a β hV hD1 hX_lo hX_hi hA1 hU2 hUV hhigh hdata ha hβ hflat
  have hV0 : 0 < V := by linarith
  have hV1 : 1 ≤ V := by linarith
  have hD0 : 0 ≤ D := by linarith
  have hX1 : 1 ≤ X := le_trans (Real.one_le_rpow (by nlinarith) (by positivity)) hX_lo
  have hX0 : 0 < X := by linarith
  have hD_le_X : D ≤ X := by
    calc D = 1 * D := (one_mul D).symm
      _ ≤ V * D := mul_le_mul_of_nonneg_right hV1 hD0
      _ = (V * D) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (V * D) ^ max 10 (4 * (J : ℝ) + 4) :=
          Real.rpow_le_rpow_of_exponent_le (by nlinarith) (le_trans (by norm_num) (le_max_left _ _))
      _ ≤ X := hX_lo
  have hD_hi : D ≤ C0 * V ^ M := hD_le_X.trans hX_hi
  -- Key exponent absorptions
  have hD2J_UX : D ^ (2 * J) * U * X ^ (-(1 / 2 : ℝ)) ≤ 1 := by
    have hB : 4 * (J : ℝ) + 4 ≤ max 10 (4 * (J : ℝ) + 4) := le_max_right _ _
    have hX_pow : (V * D) ^ (4 * (J : ℝ) + 4) ≤ X :=
      (Real.rpow_le_rpow_of_exponent_le (by nlinarith) hB).trans hX_lo
    have hX_inv : X ^ (-(1 / 2 : ℝ)) ≤ (V * D) ^ (-(2 * (J : ℝ) + 2)) := by
      rw [Real.rpow_neg hX0.le, Real.rpow_neg (by positivity)]
      refine inv_anti₀ (by positivity) ?_
      have e : (V * D) ^ (2 * (J : ℝ) + 2) = ((V * D) ^ (4 * (J : ℝ) + 4)) ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_mul (by positivity)]; congr 1; ring
      rw [e]
      exact Real.rpow_le_rpow (by positivity) hX_pow (by norm_num)
    have hUV2 : U ≤ V ^ 2 := by linarith
    calc D ^ (2 * J) * U * X ^ (-(1 / 2 : ℝ))
        ≤ D ^ (2 * J) * V ^ 2 * (V * D) ^ (-(2 * (J : ℝ) + 2)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hUV2 (by positivity)) hX_inv (by positivity) (by positivity)
      _ = V ^ (2 : ℝ) * D ^ (2 * (J : ℝ)) * (V ^ (-(2 * (J : ℝ) + 2)) * D ^ (-(2 * (J : ℝ) + 2))) := by
          rw [Real.mul_rpow hV0.le hD0, Real.rpow_two, ← Real.rpow_natCast D (2 * J)]
          push_cast; ring
      _ = V ^ (-(2 * (J : ℝ))) * D ^ (-(2 : ℝ)) := by
          have e1 : V ^ (2 : ℝ) * V ^ (-(2 * (J : ℝ) + 2)) = V ^ (-(2 * (J : ℝ))) := by
            rw [← Real.rpow_add hV0]; congr 1; ring
          have e2 : D ^ (2 * (J : ℝ)) * D ^ (-(2 * (J : ℝ) + 2)) = D ^ (-(2 : ℝ)) := by
            rw [← Real.rpow_add (by linarith)]; congr 1; ring
          calc _ = (V ^ (2 : ℝ) * V ^ (-(2 * (J : ℝ) + 2))) *
                  (D ^ (2 * (J : ℝ)) * D ^ (-(2 * (J : ℝ) + 2))) := by ring
            _ = _ := by rw [e1, e2]
      _ ≤ 1 * 1 := mul_le_mul
          (by rw [Real.rpow_neg hV0.le]; exact inv_le_one_of_one_le₀ (Real.one_le_rpow hV1 (by positivity)))
          (by rw [Real.rpow_neg hD0]; exact inv_le_one_of_one_le₀ (Real.one_le_rpow hD1 (by norm_num)))
          (by positivity) zero_le_one
      _ = 1 := mul_one 1
  have hD2J_UL : ∀ L : ℝ, V ^ K ≤ L → D ^ (2 * J) * U * L ^ (-(1 / 2 : ℝ)) ≤ C0 ^ (2 * J) := by
    intro L hL
    have hL0 : 0 < L := lt_of_lt_of_le (Real.rpow_pos_of_pos hV0 _) hL
    have hK_ge : 4 * (J : ℝ) * M + 6 ≤ K := le_trans (le_max_right _ _) (le_max_right _ _)
    have hDpow : D ^ (2 * J) ≤ C0 ^ (2 * J) * V ^ (2 * (J : ℝ) * M) := by
      refine (pow_le_pow_left₀ hD0 hD_hi (2 * J)).trans (le_of_eq ?_)
      rw [mul_pow, ← Real.rpow_natCast (V ^ M) (2 * J), ← Real.rpow_mul hV0.le]
      congr 2; push_cast; ring
    have hL_inv : L ^ (-(1 / 2 : ℝ)) ≤ V ^ (-(2 * (J : ℝ) * M + 3)) := by
      rw [Real.rpow_neg hL0.le, Real.rpow_neg hV0.le]
      refine inv_anti₀ (by positivity) ?_
      have e : V ^ (2 * (J : ℝ) * M + 3) = (V ^ (4 * (J : ℝ) * M + 6)) ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_mul hV0.le]; congr 1; ring
      rw [e]
      exact Real.rpow_le_rpow (by positivity)
        ((Real.rpow_le_rpow_of_exponent_le hV1 hK_ge).trans hL) (by norm_num)
    have hUV2 : U ≤ V ^ 2 := by linarith
    calc D ^ (2 * J) * U * L ^ (-(1 / 2 : ℝ))
        ≤ (C0 ^ (2 * J) * V ^ (2 * (J : ℝ) * M)) * V ^ 2 * V ^ (-(2 * (J : ℝ) * M + 3)) :=
          mul_le_mul (mul_le_mul hDpow hUV2 (by positivity) (by positivity)) hL_inv
            (by positivity) (by positivity)
      _ = C0 ^ (2 * J) * (V ^ (2 * (J : ℝ) * M) * V ^ (2 : ℝ) * V ^ (-(2 * (J : ℝ) * M + 3))) := by
          rw [Real.rpow_two]; ring
      _ = C0 ^ (2 * J) * V ^ (-(1 : ℝ)) := by
          congr 1; rw [← Real.rpow_add hV0, ← Real.rpow_add hV0]; congr 1; ring
      _ ≤ C0 ^ (2 * J) * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [Real.rpow_neg_one]; exact inv_le_one_of_one_le₀ hV1
      _ = C0 ^ (2 * J) := mul_one _
  -- Square-integrability of every `maskedSum`
  have hmem : ∀ m ∈ scales, ∀ T : Finset (Param d),
      MemLp (maskedSum d χ a (β m) T) 2 (volume : Measure (Space d)) := fun m hm T =>
    maskedSum_memLp_two hd hχ1 hχ2 hχ3 a hD0 (hβ m hm) T
  have hprod_int : ∀ (f g : Space d → ℂ), MemLp f 2 volume → MemLp g 2 volume →
      Integrable (fun x : Space d => f x * starRingEnd ℂ (g x)) volume := by
    intro f g hf hg
    have hg' : MemLp (fun x => starRingEnd ℂ (g x)) 2 volume := by
      have hm := Complex.continuous_conj.comp_aestronglyMeasurable hg.aestronglyMeasurable
      rw [memLp_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num) hm]
      have h2 := (memLp_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num)
        hg.aestronglyMeasurable).mp hg
      have heq : (fun x => ‖starRingEnd ℂ (g x)‖ₑ ^ (2 : ℝ≥0∞).toReal) =
          fun x => ‖g x‖ₑ ^ (2 : ℝ≥0∞).toReal := by
        funext x; rw [← ofReal_norm, ← ofReal_norm, Complex.norm_conj]
      rwa [heq]
    exact hf.integrable_mul hg'
  -- Step 1: Single-scale `L^2` bound for each `m ∈ scales`
  have hsingle : ∀ m ∈ scales,
      ∫ x : Space d, ‖maskedSum d χ a (β m) (S m) x‖ ^ 2 ≤
        C_single * A * (((2 : ℝ) ^ m) ^ (d - 1) * ((S m).card : ℝ)) := by
    intro m hm
    set L := (2 : ℝ) ^ m
    have hL_ge : V ^ K ≤ L := hhigh m hm
    have hL1 : 1 ≤ L := one_le_pow₀ (by norm_num)
    have hL0 : 0 < L := by linarith
    set I := (S m).image (cubeIdx X)
    let Fν (ν : (Fin d → ℤ) × ℤ) : Space d → ℂ :=
      maskedSum d χ a (β m) ((S m).filter (fun P => cubeIdx X P = ν))
    have hsplit_m : ∀ x : Space d, maskedSum d χ a (β m) (S m) x = ∑ ν ∈ I, Fν ν x := by
      intro x; unfold maskedSum Fν
      exact (Finset.sum_fiberwise_of_maps_to
        (fun P hP => Finset.mem_image_of_mem (cubeIdx X) hP) _).symm
    -- Expand `‖∑ ν ∈ I, Fν ν x‖^2 = ∑ ν ∈ I, ∑ ν' ∈ I, (Fν ν x * conj (Fν ν' x)).re`
    have hexp : ∫ x : Space d, ‖maskedSum d χ a (β m) (S m) x‖ ^ 2 =
        ∑ ν ∈ I, ∑ ν' ∈ I, ∫ x : Space d, (Fν ν x * starRingEnd ℂ (Fν ν' x)).re := by
      have hpt : ∀ x : Space d, ‖maskedSum d χ a (β m) (S m) x‖ ^ 2 =
          ∑ ν ∈ I, ∑ ν' ∈ I, (Fν ν x * starRingEnd ℂ (Fν ν' x)).re := by
        intro x
        rw [hsplit_m x]
        have hsq : ‖∑ ν ∈ I, Fν ν x‖ ^ 2 =
            ((∑ ν ∈ I, Fν ν x) * starRingEnd ℂ (∑ ν ∈ I, Fν ν x)).re := by
          rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
        rw [hsq, map_sum, Finset.sum_mul, Complex.re_sum]
        refine Finset.sum_congr rfl (fun ν _ => ?_)
        rw [Finset.mul_sum, Complex.re_sum]
      simp_rw [hpt]
      rw [integral_finsetSum I (f := fun ν x => ∑ ν' ∈ I, (Fν ν x * starRingEnd ℂ (Fν ν' x)).re)
        (fun ν _ => integrable_finsetSum I (fun ν' _ =>
          (hprod_int _ _ (hmem m hm _) (hmem m hm _)).re))]
      exact Finset.sum_congr rfl (fun ν _ =>
        integral_finsetSum I (f := fun ν' x => (Fν ν x * starRingEnd ℂ (Fν ν' x)).re)
          (fun ν' _ => (hprod_int _ _ (hmem m hm _) (hmem m hm _)).re))
    rw [hexp]
    -- Split pairs `(ν, ν')` into near (`∀ i, |ν.1 i - ν'.1 i| ≤ 2 ∧ |ν.2 - ν'.2| ≤ 2`) and far
    let isNear (ν ν' : (Fin d → ℤ) × ℤ) : Prop :=
      (∀ i : Fin d, |ν.1 i - ν'.1 i| ≤ 2) ∧ |ν.2 - ν'.2| ≤ 2
    classical
    have hsplit_nf : ∑ ν ∈ I, ∑ ν' ∈ I, ∫ x : Space d, (Fν ν x * starRingEnd ℂ (Fν ν' x)).re =
        (∑ ν ∈ I, ∑ ν' ∈ I.filter (isNear ν), ∫ x : Space d, (Fν ν x * starRingEnd ℂ (Fν ν' x)).re) +
        (∑ ν ∈ I, ∑ ν' ∈ I.filter (fun ν' => ¬ isNear ν ν'),
          ∫ x : Space d, (Fν ν x * starRingEnd ℂ (Fν ν' x)).re) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun ν _ => (Finset.sum_filter_add_sum_filter_not I (isNear ν) _).symm)
    rw [hsplit_nf]
    -- Part 1a: Near cube pairs via AM-GM + `cube_l2`
    have hnear_sum : ∑ ν ∈ I, ∑ ν' ∈ I.filter (isNear ν),
        ∫ x : Space d, (Fν ν x * starRingEnd ℂ (Fν ν' x)).re ≤
        C_near * A * (L ^ (d - 1) * ((S m).card : ℝ)) := by
      have hamgm : ∀ ν ∈ I, ∀ ν' ∈ I,
          ∫ x : Space d, (Fν ν x * starRingEnd ℂ (Fν ν' x)).re ≤
            (∫ x : Space d, ‖Fν ν x‖ ^ 2) / 2 + (∫ x : Space d, ‖Fν ν' x‖ ^ 2) / 2 := by
        intro ν _ ν' _
        have h1 : ∀ x : Space d, (Fν ν x * starRingEnd ℂ (Fν ν' x)).re ≤
            ‖Fν ν x‖ ^ 2 / 2 + ‖Fν ν' x‖ ^ 2 / 2 := by
          intro x
          have hre := Complex.re_le_norm (Fν ν x * starRingEnd ℂ (Fν ν' x))
          rw [norm_mul, Complex.norm_conj] at hre
          nlinarith [sq_nonneg (‖Fν ν x‖ - ‖Fν ν' x‖)]
        have hi1 : Integrable (fun x : Space d => ‖Fν ν x‖ ^ 2 / 2) volume :=
          ((hmem m hm _).norm.integrable_sq).div_const 2
        have hi2 : Integrable (fun x : Space d => ‖Fν ν' x‖ ^ 2 / 2) volume :=
          ((hmem m hm _).norm.integrable_sq).div_const 2
        refine (integral_mono ((hprod_int _ _ (hmem m hm _) (hmem m hm _)).re) (hi1.add hi2) h1).trans
          (le_of_eq ?_)
        change ∫ x : Space d, (‖Fν ν x‖ ^ 2 / 2 + ‖Fν ν' x‖ ^ 2 / 2) = _
        rw [integral_add hi1 hi2, integral_div, integral_div]
      -- Each `ν` has at most `5^(d+1)` near neighbours `ν'`
      have hnear_card : ∀ ν : (Fin d → ℤ) × ℤ, (I.filter (isNear ν)).card ≤ 5 ^ (d + 1) := by
        intro ν
        let box : Finset ((Fin d → ℤ) × ℤ) :=
          (Fintype.piFinset (fun i : Fin d => Finset.Icc (ν.1 i - 2) (ν.1 i + 2))) ×ˢ
            Finset.Icc (ν.2 - 2) (ν.2 + 2)
        have hsub : I.filter (isNear ν) ⊆ box := by
          intro ν' hν'
          have hn := (Finset.mem_filter.mp hν').2
          simp only [box, Finset.mem_product, Fintype.mem_piFinset, Finset.mem_Icc]
          refine ⟨fun i => ?_, ?_⟩
          · have := abs_le.mp (hn.1 i); omega
          · have := abs_le.mp hn.2; omega
        refine (Finset.card_le_card hsub).trans (le_of_eq ?_)
        rw [Finset.card_product, Fintype.card_piFinset]
        have hc : ∀ k : ℤ, (Finset.Icc (k - 2) (k + 2)).card = 5 := fun k => by
          rw [Int.card_Icc]; omega
        simp only [hc, Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_succ]
      have hsym : ∀ ν ν', isNear ν ν' ↔ isNear ν' ν := fun ν ν' => by
        simp only [isNear, abs_sub_comm]
      have hnear_le_diag : ∑ ν ∈ I, ∑ ν' ∈ I.filter (isNear ν),
          ∫ x : Space d, (Fν ν x * starRingEnd ℂ (Fν ν' x)).re ≤
          (5 : ℝ) ^ (d + 1) * ∑ ν ∈ I, ∫ x : Space d, ‖Fν ν x‖ ^ 2 := by
        calc ∑ ν ∈ I, ∑ ν' ∈ I.filter (isNear ν),
              ∫ x : Space d, (Fν ν x * starRingEnd ℂ (Fν ν' x)).re
            ≤ ∑ ν ∈ I, ∑ ν' ∈ I.filter (isNear ν),
              ((∫ x : Space d, ‖Fν ν x‖ ^ 2) / 2 + (∫ x : Space d, ‖Fν ν' x‖ ^ 2) / 2) :=
              Finset.sum_le_sum (fun ν hν => Finset.sum_le_sum (fun ν' hν' =>
                hamgm ν hν ν' (Finset.mem_filter.mp hν').1))
          _ = (∑ ν ∈ I, ∑ _ν' ∈ I.filter (isNear ν), (∫ x : Space d, ‖Fν ν x‖ ^ 2) / 2) +
              (∑ ν ∈ I, ∑ ν' ∈ I.filter (isNear ν), (∫ x : Space d, ‖Fν ν' x‖ ^ 2) / 2) := by
              simp_rw [Finset.sum_add_distrib]
          _ = 2 * ∑ ν ∈ I, ((I.filter (isNear ν)).card : ℝ) * ((∫ x : Space d, ‖Fν ν x‖ ^ 2) / 2) := by
              have hswap : ∑ ν ∈ I, ∑ ν' ∈ I.filter (isNear ν), (∫ x : Space d, ‖Fν ν' x‖ ^ 2) / 2 =
                  ∑ ν' ∈ I, ∑ _ν ∈ I.filter (isNear ν'), (∫ x : Space d, ‖Fν ν' x‖ ^ 2) / 2 := by
                simp_rw [Finset.sum_filter]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl (fun ν' _ => Finset.sum_congr rfl (fun ν _ => ?_))
                exact if_congr (hsym ν ν') rfl rfl
              rw [hswap, ← two_mul]
              congr 1
              refine Finset.sum_congr rfl (fun ν _ => ?_)
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ 2 * ∑ ν ∈ I, (5 : ℝ) ^ (d + 1) * ((∫ x : Space d, ‖Fν ν x‖ ^ 2) / 2) := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun ν _ => ?_)) (by norm_num)
              refine mul_le_mul_of_nonneg_right ?_ (div_nonneg (integral_nonneg (fun _ => sq_nonneg _)) (by norm_num))
              exact_mod_cast hnear_card ν
          _ = (5 : ℝ) ^ (d + 1) * ∑ ν ∈ I, ∫ x : Space d, ‖Fν ν x‖ ^ 2 := by
              rw [← Finset.mul_sum, ← Finset.sum_div]; ring
      refine hnear_le_diag.trans ?_
      -- Bound `∑ ν ∈ I, ∫ ‖Fν ν‖^2` using `cube_l2`
      have hH_le : 16 * ((d : ℝ) * X) ≤ L := by
        have hK_ge : 1 + M + (κ : ℝ) ≤ K := le_max_left _ _
        have hκV : 16 * (d : ℝ) * C0 + 1 ≤ V ^ κ :=
          hκ.le.trans (pow_le_pow_left₀ (by norm_num) hV κ)
        calc 16 * ((d : ℝ) * X) ≤ 16 * (d : ℝ) * (C0 * V ^ M) := by nlinarith
          _ = (16 * (d : ℝ) * C0) * V ^ M := by ring
          _ ≤ V ^ (κ : ℝ) * V ^ M := by
              rw [Real.rpow_natCast]
              exact mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hV0.le _)
          _ = V ^ ((κ : ℝ) + M) := (Real.rpow_add hV0 _ _).symm
          _ ≤ V ^ K := Real.rpow_le_rpow_of_exponent_le hV1 (by linarith)
          _ ≤ L := hL_ge
      have hdiag_enn : ∑ ν ∈ I, ENNReal.ofReal (∫ x : Space d, ‖Fν ν x‖ ^ 2) ≤
          ENNReal.ofReal ((2 * 8 ^ (d - 1) +
            C_l2 * (((|Cb 0| + |Cb 1| * C0) ^ 2 * ((d : ℝ) * C0) ^ 8 + |Cb 0| ^ 2) *
              ((d + 1 : ℕ) : ℝ) * C0)) * A * (L ^ (d - 1) * ((S m).card : ℝ))) := by
        have hper : ∀ ν ∈ I,
            ENNReal.ofReal (∫ x : Space d, ‖Fν ν x‖ ^ 2) ≤
              ENNReal.ofReal (2 * (8 * L) ^ (d - 1)) *
                (∫⁻ z, ENNReal.ofReal (‖flatSum d χ a (β m) ((S m).filter (fun P => cubeIdx X P = ν)) z‖ ^ 2)
                  ∂((volume : Measure (Space d)).toSphere.prod volume)) +
              ENNReal.ofReal (C_l2 * (((|Cb 0| + |Cb 1| * C0) ^ 2 * ((d : ℝ) * C0) ^ 8 + |Cb 0| ^ 2) *
                ((d + 1 : ℕ) : ℝ) * C0) * A * (L ^ (d - 1) * (((S m).filter (fun P => cubeIdx X P = ν)).card : ℝ))) := by
          intro ν hν
          rw [ofReal_integral_eq_lintegral_ofReal ((hmem m hm _).norm.integrable_sq)
            (Filter.Eventually.of_forall (fun _ => sq_nonneg _))]
          obtain ⟨Q, hQ, hQν⟩ := Finset.mem_image.mp hν
          have hc2 := hcube_l2 |Cb 0| (|Cb 1| * D) ((d : ℝ) * X) L
            ((S m).filter (fun P => cubeIdx X P = ν)) a (β m) Q.1
            (abs_nonneg _) (mul_nonneg (abs_nonneg _) hD0)
            (by have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
                nlinarith)
            hH_le (fun P hP => (hdata m hm).2.1 P (Finset.mem_filter.mp hP).1)
            (fun P hP => ha m hm P (Finset.mem_filter.mp hP).1)
            (fun P hP => cube_diam hd hX0 ((Finset.mem_filter.mp hP).2.trans hQν.symm))
            (fun P => (hβ m hm P).1.continuous)
            (fun P => (mask_bounds hD0 (hβ m hm) P).1)
            (fun P => (mask_bounds hD0 (hβ m hm) P).2)
          refine hc2.trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal ?_))
          -- Bound cube cardinality by `2 * U * (d + 1) * X ≤ V^2 * (d + 1) * C0 * V^M`
          have hTcard_le : (((S m).filter (fun P => cubeIdx X P = ν)).card : ℝ) ≤
              ((d + 1 : ℕ) : ℝ) * C0 * V ^ (M + 2) := by
            have hsub : (S m).filter (fun P => cubeIdx X P = ν) ⊆
                (S m).filter (fun P => euclidParamNorm (P - Q) < ((d + 1 : ℕ) : ℝ) * X) := by
              intro P hP
              rw [Finset.mem_filter] at hP ⊢
              refine ⟨hP.1, ?_⟩
              have heq : cubeIdx X P = cubeIdx X Q := hP.2.trans hQν.symm
              unfold euclidParamNorm
              rw [Real.sqrt_lt' (by positivity)]
              have h1 : ‖P.1 - Q.1‖ ≤ (d : ℝ) * X := cube_diam hd hX0 heq
              have h2 : |P.2 - Q.2| < X := by
                have h3 := Int.abs_sub_lt_one_of_floor_eq_floor (congrArg Prod.snd heq)
                rw [← sub_div, abs_div, abs_of_pos hX0, div_lt_one hX0] at h3; exact h3
              have h2sq : (P.2 - Q.2) ^ 2 < X ^ 2 := by
                rw [← sq_abs]; exact pow_lt_pow_left₀ h2 (abs_nonneg _) (by norm_num)
              have h1sq : ‖P.1 - Q.1‖ ^ 2 ≤ ((d : ℝ) * X) ^ 2 :=
                pow_le_pow_left₀ (norm_nonneg _) h1 2
              change ‖P.1 - Q.1‖ ^ 2 + (P.2 - Q.2) ^ 2 < (((d + 1 : ℕ) : ℝ) * X) ^ 2
              push_cast; nlinarith [sq_nonneg X]
            have hrad_le : ((d + 1 : ℕ) : ℝ) * X ≤ L := by
              have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
              have : ((d + 1 : ℕ) : ℝ) ≤ 16 * (d : ℝ) := by push_cast; linarith
              nlinarith
            have hF := (hdata m hm).2.2 Q (((d + 1 : ℕ) : ℝ) * X) (by
              have : (1 : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ d + 1)
              nlinarith) hrad_le
            have h1 := (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans hF
            calc (((S m).filter (fun P => cubeIdx X P = ν)).card : ℝ)
                ≤ (2 * U) * (((d + 1 : ℕ) : ℝ) * X) := h1
              _ ≤ V ^ 2 * (((d + 1 : ℕ) : ℝ) * (C0 * V ^ M)) :=
                  mul_le_mul hUV (mul_le_mul_of_nonneg_left hX_hi (by positivity))
                    (by positivity) (by positivity)
              _ = ((d + 1 : ℕ) : ℝ) * C0 * (V ^ M * V ^ (2 : ℝ)) := by rw [Real.rpow_two]; ring
              _ = ((d + 1 : ℕ) : ℝ) * C0 * V ^ (M + 2) := by rw [← Real.rpow_add hV0]
          -- Absorb `V^(11*M + 2)` against `L^2 ≥ V^(24*M + 8)`
          have hv1 : 1 ≤ V ^ M := Real.one_le_rpow hV1 hM
          have hK12 : 12 * M + 4 ≤ K := le_trans (le_max_left _ _) (le_max_right _ _)
          have hL_big : V ^ (12 * M + 4) ≤ L :=
            (Real.rpow_le_rpow_of_exponent_le hV1 hK12).trans hL_ge
          have hterm1 : (|Cb 0| + |Cb 1| * D) ^ 2 * ((d : ℝ) * X) ^ 8 / L ^ 2 *
              (((d + 1 : ℕ) : ℝ) * C0 * V ^ (M + 2)) ≤
              (|Cb 0| + |Cb 1| * C0) ^ 2 * ((d : ℝ) * C0) ^ 8 * ((d + 1 : ℕ) : ℝ) * C0 := by
            have hb : |Cb 0| + |Cb 1| * D ≤ (|Cb 0| + |Cb 1| * C0) * V ^ M := by
              have h1 : |Cb 0| ≤ |Cb 0| * V ^ M := le_mul_of_one_le_right (abs_nonneg _) hv1
              have h2 : |Cb 1| * D ≤ |Cb 1| * (C0 * V ^ M) := mul_le_mul_of_nonneg_left hD_hi (abs_nonneg _)
              linarith
            have hX8 : ((d : ℝ) * X) ^ 8 ≤ ((d : ℝ) * C0) ^ 8 * (V ^ M) ^ 8 := by
              rw [← mul_pow]
              exact pow_le_pow_left₀ (by positivity) (by nlinarith) 8
            have hV11 : (V ^ M) ^ 2 * (V ^ M) ^ 8 * V ^ (M + 2) ≤ L ^ 2 := by
              have e : (V ^ M) ^ 2 * (V ^ M) ^ 8 * V ^ (M + 2) = V ^ (11 * M + 2) := by
                rw [← Real.rpow_natCast (V ^ M) 2, ← Real.rpow_natCast (V ^ M) 8,
                  ← Real.rpow_mul hV0.le, ← Real.rpow_mul hV0.le,
                  ← Real.rpow_add hV0, ← Real.rpow_add hV0]
                congr 1; push_cast; ring
              rw [e]
              have e2 : (V ^ (12 * M + 4)) ^ 2 = V ^ (24 * M + 8) := by
                rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hV0.le]; congr 1; push_cast; ring
              calc V ^ (11 * M + 2) ≤ V ^ (24 * M + 8) :=
                    Real.rpow_le_rpow_of_exponent_le hV1 (by linarith)
                _ = (V ^ (12 * M + 4)) ^ 2 := e2.symm
                _ ≤ L ^ 2 := pow_le_pow_left₀ (by positivity) hL_big 2
            have hnum : (|Cb 0| + |Cb 1| * D) ^ 2 * ((d : ℝ) * X) ^ 8 *
                (((d + 1 : ℕ) : ℝ) * C0 * V ^ (M + 2)) ≤
                (|Cb 0| + |Cb 1| * C0) ^ 2 * ((d : ℝ) * C0) ^ 8 * ((d + 1 : ℕ) : ℝ) * C0 * L ^ 2 := by
              have h1 := pow_le_pow_left₀ (by positivity) hb 2
              rw [mul_pow] at h1
              calc (|Cb 0| + |Cb 1| * D) ^ 2 * ((d : ℝ) * X) ^ 8 * (((d + 1 : ℕ) : ℝ) * C0 * V ^ (M + 2))
                  ≤ ((|Cb 0| + |Cb 1| * C0) ^ 2 * (V ^ M) ^ 2) * (((d : ℝ) * C0) ^ 8 * (V ^ M) ^ 8) *
                      (((d + 1 : ℕ) : ℝ) * C0 * V ^ (M + 2)) :=
                    mul_le_mul_of_nonneg_right (mul_le_mul h1 hX8 (by positivity) (by positivity)) (by positivity)
                _ = ((|Cb 0| + |Cb 1| * C0) ^ 2 * ((d : ℝ) * C0) ^ 8 * ((d + 1 : ℕ) : ℝ) * C0) *
                      ((V ^ M) ^ 2 * (V ^ M) ^ 8 * V ^ (M + 2)) := by ring
                _ ≤ _ := mul_le_mul_of_nonneg_left hV11 (by positivity)
            rw [div_mul_eq_mul_div, div_le_iff₀ (pow_pos hL0 2)]
            exact hnum
          have hterm2 : |Cb 0| ^ 2 * (((d + 1 : ℕ) : ℝ) * C0 * V ^ (M + 2)) ≤
              |Cb 0| ^ 2 * ((d + 1 : ℕ) : ℝ) * C0 * L ^ (d - 1) := by
            have hV_le_L : V ^ (M + 2) ≤ L ^ (d - 1) := by
              calc V ^ (M + 2) ≤ V ^ (12 * M + 4) := Real.rpow_le_rpow_of_exponent_le hV1 (by linarith)
                _ ≤ L := hL_big
                _ = L ^ 1 := (pow_one L).symm
                _ ≤ L ^ (d - 1) := pow_le_pow_right₀ hL1 (by omega)
            calc |Cb 0| ^ 2 * (((d + 1 : ℕ) : ℝ) * C0 * V ^ (M + 2))
                = (|Cb 0| ^ 2 * ((d + 1 : ℕ) : ℝ) * C0) * V ^ (M + 2) := by ring
              _ ≤ (|Cb 0| ^ 2 * ((d + 1 : ℕ) : ℝ) * C0) * L ^ (d - 1) :=
                  mul_le_mul_of_nonneg_left hV_le_L (by positivity)
              _ = _ := by ring
          have hsq_split : (((S m).filter (fun P => cubeIdx X P = ν)).card : ℝ) ^ 2 ≤
              (((d + 1 : ℕ) : ℝ) * C0 * V ^ (M + 2)) *
                (((S m).filter (fun P => cubeIdx X P = ν)).card : ℝ) := by
            rw [sq]; exact mul_le_mul_of_nonneg_right hTcard_le (Nat.cast_nonneg _)
          have hmid_ineq : ((|Cb 0| + |Cb 1| * D) ^ 2 * ((d : ℝ) * X) ^ 8 / L ^ 2 * L ^ (d - 1) +
              |Cb 0| ^ 2) * (((d + 1 : ℕ) : ℝ) * C0 * V ^ (M + 2)) ≤
              (((|Cb 0| + |Cb 1| * C0) ^ 2 * ((d : ℝ) * C0) ^ 8 + |Cb 0| ^ 2) *
                ((d + 1 : ℕ) : ℝ) * C0) * L ^ (d - 1) := by
            have h1 := mul_le_mul_of_nonneg_right hterm1 (pow_nonneg hL0.le (d - 1))
            calc _ = ((|Cb 0| + |Cb 1| * D) ^ 2 * ((d : ℝ) * X) ^ 8 / L ^ 2 *
                    (((d + 1 : ℕ) : ℝ) * C0 * V ^ (M + 2))) * L ^ (d - 1) +
                    |Cb 0| ^ 2 * (((d + 1 : ℕ) : ℝ) * C0 * V ^ (M + 2)) := by ring
              _ ≤ ((|Cb 0| + |Cb 1| * C0) ^ 2 * ((d : ℝ) * C0) ^ 8 * ((d + 1 : ℕ) : ℝ) * C0) * L ^ (d - 1) +
                    |Cb 0| ^ 2 * ((d + 1 : ℕ) : ℝ) * C0 * L ^ (d - 1) := add_le_add h1 hterm2
              _ = _ := by ring
          calc C_l2 * ((|Cb 0| + |Cb 1| * D) ^ 2 * ((d : ℝ) * X) ^ 8 / L ^ 2 * L ^ (d - 1) + |Cb 0| ^ 2) *
                  (((S m).filter (fun P => cubeIdx X P = ν)).card : ℝ) ^ 2
              ≤ C_l2 * (((|Cb 0| + |Cb 1| * D) ^ 2 * ((d : ℝ) * X) ^ 8 / L ^ 2 * L ^ (d - 1) + |Cb 0| ^ 2) *
                  (((d + 1 : ℕ) : ℝ) * C0 * V ^ (M + 2))) *
                  (((S m).filter (fun P => cubeIdx X P = ν)).card : ℝ) := by
                have := mul_le_mul_of_nonneg_left hsq_split
                  (show 0 ≤ C_l2 * ((|Cb 0| + |Cb 1| * D) ^ 2 * ((d : ℝ) * X) ^ 8 / L ^ 2 * L ^ (d - 1) + |Cb 0| ^ 2) by positivity)
                linarith
            _ ≤ C_l2 * ((((|Cb 0| + |Cb 1| * C0) ^ 2 * ((d : ℝ) * C0) ^ 8 + |Cb 0| ^ 2) *
                  ((d + 1 : ℕ) : ℝ) * C0) * L ^ (d - 1)) *
                  (((S m).filter (fun P => cubeIdx X P = ν)).card : ℝ) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmid_ineq (by positivity))
                  (Nat.cast_nonneg _)
            _ ≤ C_l2 * ((((|Cb 0| + |Cb 1| * C0) ^ 2 * ((d : ℝ) * C0) ^ 8 + |Cb 0| ^ 2) *
                  ((d + 1 : ℕ) : ℝ) * C0) * L ^ (d - 1)) *
                  (((S m).filter (fun P => cubeIdx X P = ν)).card : ℝ) * A :=
                le_mul_of_one_le_right (by positivity) hA1
            _ = _ := by ring
        refine (Finset.sum_le_sum hper).trans ?_
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        have hcard : ((S m).card : ℝ) = ∑ ν ∈ I,
            (((S m).filter (fun P => cubeIdx X P = ν)).card : ℝ) := by
          exact_mod_cast Finset.card_eq_sum_card_image (cubeIdx X) (S m)
        have h2 : ∑ ν ∈ I, ENNReal.ofReal (C_l2 * (((|Cb 0| + |Cb 1| * C0) ^ 2 * ((d : ℝ) * C0) ^ 8 + |Cb 0| ^ 2) *
              ((d + 1 : ℕ) : ℝ) * C0) * A * (L ^ (d - 1) * (((S m).filter (fun P => cubeIdx X P = ν)).card : ℝ))) =
            ENNReal.ofReal (C_l2 * (((|Cb 0| + |Cb 1| * C0) ^ 2 * ((d : ℝ) * C0) ^ 8 + |Cb 0| ^ 2) *
              ((d + 1 : ℕ) : ℝ) * C0) * A * (L ^ (d - 1) * ((S m).card : ℝ))) := by
          rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity), hcard, Finset.mul_sum, Finset.mul_sum]
        rw [h2]
        refine (add_le_add (mul_le_mul' le_rfl (hflat m hm)) le_rfl).trans (le_of_eq ?_)
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; rw [mul_pow (8 : ℝ) L]; ring
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => integral_nonneg (fun _ => sq_nonneg _))] at hdiag_enn
      have hdiag := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hdiag_enn
      calc (5 : ℝ) ^ (d + 1) * ∑ ν ∈ I, ∫ x : Space d, ‖Fν ν x‖ ^ 2
          ≤ (5 : ℝ) ^ (d + 1) * _ := mul_le_mul_of_nonneg_left hdiag (by positivity)
        _ = C_near * A * (L ^ (d - 1) * ((S m).card : ℝ)) := by dsimp only [C_near]; ring
    -- Part 1b: Far cube pairs (`¬ isNear ν ν'`, hence `euclidParamNorm (P - Q) ≥ X`)
    have hfar_sum : ∑ ν ∈ I, ∑ ν' ∈ I.filter (fun ν' => ¬ isNear ν ν'),
        ∫ x : Space d, (Fν ν x * starRingEnd ℂ (Fν ν' x)).re ≤
        (C_ip * Mb ^ 2 * C_ss * 2 * C0 ^ (2 * J)) * A * (L ^ (d - 1) * ((S m).card : ℝ)) := by
      have hpair : ∀ ν ∈ I, ∀ ν' ∈ I.filter (fun ν' => ¬ isNear ν ν'),
          ∫ x : Space d, (Fν ν x * starRingEnd ℂ (Fν ν' x)).re ≤
            ∑ P ∈ (S m).filter (fun P => cubeIdx X P = ν),
              ∑ Q ∈ (S m).filter (fun Q => cubeIdx X Q = ν'),
                C_ip * Mb ^ 2 * D ^ (2 * J) *
                  ((P.2 * Q.2) ^ sDecay d / (1 + ‖P.1 - Q.1‖ + |P.2 - Q.2|) ^ sDecay d *
                    (1 + min |P.2 + Q.2 - ‖P.1 - Q.1‖|
                      (min |‖P.1 - Q.1‖ + P.2 - Q.2| |‖P.1 - Q.1‖ + Q.2 - P.2|)) ^ (-((d + 4 : ℕ) : ℝ))) := by
        intro ν _ ν' _
        let wP (P : Param d) (x : Space d) : ℂ :=
          β m P (‖x - P.1‖⁻¹ • (x - P.1)) * profile d χ (‖x - P.1‖ - P.2)
        have hF_eq : ∀ T : Finset (Param d), ∀ x, maskedSum d χ a (β m) T x = ∑ P ∈ T, a P * wP P x :=
          fun _ _ => rfl
        have h1 : ∀ x, (Fν ν x * starRingEnd ℂ (Fν ν' x)).re =
            ∑ P ∈ (S m).filter (fun P => cubeIdx X P = ν),
              ∑ Q ∈ (S m).filter (fun Q => cubeIdx X Q = ν'),
                (a P * starRingEnd ℂ (a Q) * (wP P x * starRingEnd ℂ (wP Q x))).re := by
          intro x
          change ((∑ P ∈ _, a P * wP P x) * starRingEnd ℂ (∑ Q ∈ _, a Q * wP Q x)).re = _
          rw [map_sum, Finset.sum_mul, Complex.re_sum]
          refine Finset.sum_congr rfl (fun P _ => ?_)
          rw [Finset.mul_sum, Complex.re_sum]
          refine Finset.sum_congr rfl (fun Q _ => ?_)
          rw [map_mul]; congr 1; ring
        simp_rw [h1]
        have hint : ∀ P ∈ (S m).filter (fun P => cubeIdx X P = ν),
            ∀ Q ∈ (S m).filter (fun Q => cubeIdx X Q = ν'),
            Integrable (fun x => (a P * starRingEnd ℂ (a Q) * (wP P x * starRingEnd ℂ (wP Q x))).re) volume := by
          intro P _ Q _
          exact ((hprod_int (wP P) (wP Q)
            (single_wave_memLp_two hd hχ1 hχ2 hχ3 P (β m P) (hβ m hm P).1.continuous (mask_bounds hD0 (hβ m hm) P).1)
            (single_wave_memLp_two hd hχ1 hχ2 hχ3 Q (β m Q) (hβ m hm Q).1.continuous (mask_bounds hD0 (hβ m hm) Q).1)).const_mul _).re
        rw [integral_finsetSum _ (fun P hP => integrable_finsetSum _ (fun Q hQ => hint P hP Q hQ))]
        refine Finset.sum_le_sum (fun P hP => ?_)
        rw [integral_finsetSum _ (fun Q hQ => hint P hP Q hQ)]
        refine Finset.sum_le_sum (fun Q hQ => ?_)
        have hPS : P ∈ S m := (Finset.mem_filter.mp hP).1
        have hQS : Q ∈ S m := (Finset.mem_filter.mp hQ).1
        have hre : ∫ x : Space d, (a P * starRingEnd ℂ (a Q) * (wP P x * starRingEnd ℂ (wP Q x))).re =
            (a P * starRingEnd ℂ (a Q) * ∫ x : Space d, wP P x * starRingEnd ℂ (wP Q x)).re := by
          have hi := hprod_int (wP P) (wP Q)
            (single_wave_memLp_two hd hχ1 hχ2 hχ3 P (β m P) (hβ m hm P).1.continuous (mask_bounds hD0 (hβ m hm) P).1)
            (single_wave_memLp_two hd hχ1 hχ2 hχ3 Q (β m Q) (hβ m hm Q).1.continuous (mask_bounds hD0 (hβ m hm) Q).1)
          have h1 := ContinuousLinearMap.integral_comp_comm Complex.reCLM (hi.const_mul (a P * starRingEnd ℂ (a Q)))
          rw [integral_const_mul] at h1
          exact h1
        rw [hre]
        refine (Complex.re_le_norm _).trans ?_
        rw [norm_mul, norm_mul, Complex.norm_conj]
        have haPQ : ‖a P‖ * ‖a Q‖ ≤ 1 := mul_le_one₀ (ha m hm P hPS) (norm_nonneg _) (ha m hm Q hQS)
        refine (mul_le_of_le_one_left (norm_nonneg _) haPQ).trans ?_
        have hP2 : 1 ≤ P.2 := hL1.trans ((hdata m hm).2.1 P hPS).1
        have hQ2 : 1 ≤ Q.2 := hL1.trans ((hdata m hm).2.1 Q hQS).1
        have hbound := hip Cb D (β m) (β m) P Q hD1 hP2 hQ2 (hβ m hm) (hβ m hm)
        exact hbound.trans (le_of_eq (by ring))
      -- For far cubes `¬ isNear ν ν'`, any `P ∈ T_ν`, `Q ∈ T_{ν'}` satisfy `euclidParamNorm (P - Q) ≥ X`
      have hfar_dist : ∀ ν ν', ¬ isNear ν ν' → ∀ P Q : Param d,
          cubeIdx X P = ν → cubeIdx X Q = ν' → X ≤ euclidParamNorm (P - Q) := by
        intro ν ν' hnot P Q hP hQ
        have hcase : (∃ i : Fin d, 3 ≤ |ν.1 i - ν'.1 i|) ∨ 3 ≤ |ν.2 - ν'.2| := by
          by_contra hc
          push_neg at hc
          apply hnot
          exact ⟨fun i => by have := hc.1 i; omega, by have := hc.2; omega⟩
        unfold euclidParamNorm
        rw [Real.le_sqrt hX0.le (by positivity)]
        rcases hcase with ⟨i, hi⟩ | h2
        · have h1 : |P.1 i - Q.1 i| ≥ X := by
            have hPi : ⌊P.1 i / X⌋ = ν.1 i := congrFun (congrArg Prod.fst hP) i
            have hQi : ⌊Q.1 i / X⌋ = ν'.1 i := congrFun (congrArg Prod.fst hQ) i
            have hp1 := Int.floor_le (P.1 i / X)
            have hp2 := Int.lt_floor_add_one (P.1 i / X)
            have hq1 := Int.floor_le (Q.1 i / X)
            have hq2 := Int.lt_floor_add_one (Q.1 i / X)
            rw [hPi] at hp1 hp2; rw [hQi] at hq1 hq2
            have hdiff : 1 ≤ |P.1 i / X - Q.1 i / X| := by
              rcases le_or_gt 0 (ν.1 i - ν'.1 i) with hpos | hneg
              · rw [abs_of_nonneg hpos] at hi
                have : (3 : ℝ) ≤ (ν.1 i : ℝ) - (ν'.1 i : ℝ) := by exact_mod_cast hi
                exact le_trans (by linarith) (le_abs_self _)
              · rw [abs_of_neg hneg] at hi
                have hi' : (3 : ℤ) ≤ ν'.1 i - ν.1 i := by omega
                have : (3 : ℝ) ≤ (ν'.1 i : ℝ) - (ν.1 i : ℝ) := by exact_mod_cast hi'
                exact le_trans (by linarith) (neg_le_abs _)
            rw [← sub_div, abs_div, abs_of_pos hX0, one_le_div hX0] at hdiff
            exact hdiff
          have h2 : X ^ 2 ≤ ((P.1 - Q.1) i) ^ 2 := by
            have he : ((P.1 - Q.1) i) ^ 2 = |P.1 i - Q.1 i| ^ 2 := by simp [sq_abs]
            rw [he]; exact pow_le_pow_left₀ hX0.le h1 2
          have h3 : ((P.1 - Q.1) i) ^ 2 ≤ ‖P.1 - Q.1‖ ^ 2 := by
            rw [EuclideanSpace.real_norm_sq_eq]
            exact Finset.single_le_sum (fun j _ => sq_nonneg _) (Finset.mem_univ i)
          change X ^ 2 ≤ ‖P.1 - Q.1‖ ^ 2 + (P.2 - Q.2) ^ 2
          nlinarith [sq_nonneg (P.2 - Q.2)]
        · have h1 : |P.2 - Q.2| ≥ X := by
            have hP2 : ⌊P.2 / X⌋ = ν.2 := congrArg Prod.snd hP
            have hQ2 : ⌊Q.2 / X⌋ = ν'.2 := congrArg Prod.snd hQ
            have hp1 := Int.floor_le (P.2 / X)
            have hp2 := Int.lt_floor_add_one (P.2 / X)
            have hq1 := Int.floor_le (Q.2 / X)
            have hq2 := Int.lt_floor_add_one (Q.2 / X)
            rw [hP2] at hp1 hp2; rw [hQ2] at hq1 hq2
            have hdiff : 1 ≤ |P.2 / X - Q.2 / X| := by
              rcases le_or_gt 0 (ν.2 - ν'.2) with hpos | hneg
              · rw [abs_of_nonneg hpos] at h2
                have : (3 : ℝ) ≤ (ν.2 : ℝ) - (ν'.2 : ℝ) := by exact_mod_cast h2
                exact le_trans (by linarith) (le_abs_self _)
              · rw [abs_of_neg hneg] at h2
                have h2' : (3 : ℤ) ≤ ν'.2 - ν.2 := by omega
                have : (3 : ℝ) ≤ (ν'.2 : ℝ) - (ν.2 : ℝ) := by exact_mod_cast h2'
                exact le_trans (by linarith) (neg_le_abs _)
            rw [← sub_div, abs_div, abs_of_pos hX0, one_le_div hX0] at hdiff
            exact hdiff
          have h2sq : X ^ 2 ≤ (P.2 - Q.2) ^ 2 := by
            have he : (P.2 - Q.2) ^ 2 = |P.2 - Q.2| ^ 2 := (sq_abs _).symm
            rw [he]; exact pow_le_pow_left₀ hX0.le h1 2
          change X ^ 2 ≤ ‖P.1 - Q.1‖ ^ 2 + (P.2 - Q.2) ^ 2
          nlinarith [sq_nonneg ‖P.1 - Q.1‖]
      refine (Finset.sum_le_sum (fun ν hν => Finset.sum_le_sum (fun ν' hν' => hpair ν hν ν' hν'))).trans ?_
      -- Re-index over `(P, Q)` with `X ≤ euclidParamNorm (P - Q)`
      let K_ker (P Q : Param d) : ℝ :=
        (P.2 * Q.2) ^ sDecay d / (1 + ‖P.1 - Q.1‖ + |P.2 - Q.2|) ^ sDecay d *
          (1 + min |P.2 + Q.2 - ‖P.1 - Q.1‖|
            (min |‖P.1 - Q.1‖ + P.2 - Q.2| |‖P.1 - Q.1‖ + Q.2 - P.2|)) ^ (-((d + 4 : ℕ) : ℝ))
      have hK_nn : ∀ P ∈ S m, ∀ Q ∈ S m, 0 ≤ K_ker P Q := by
        intro P hP Q hQ
        have hPr := (hdata m hm).2.1 P hP
        have hQr := (hdata m hm).2.1 Q hQ
        have hmin0 : 0 ≤ min |P.2 + Q.2 - ‖P.1 - Q.1‖|
            (min |‖P.1 - Q.1‖ + P.2 - Q.2| |‖P.1 - Q.1‖ + Q.2 - P.2|) :=
          le_min (abs_nonneg _) (le_min (abs_nonneg _) (abs_nonneg _))
        dsimp only [K_ker]
        exact mul_nonneg (div_nonneg (Real.rpow_nonneg (mul_nonneg (by linarith) (by linarith)) _)
          (Real.rpow_nonneg (by linarith [norm_nonneg (P.1 - Q.1), abs_nonneg (P.2 - Q.2)]) _))
          (Real.rpow_nonneg (by linarith) _)
      have hreindex : ∑ ν ∈ I, ∑ ν' ∈ I.filter (fun ν' => ¬ isNear ν ν'),
          ∑ P ∈ (S m).filter (fun P => cubeIdx X P = ν),
            ∑ Q ∈ (S m).filter (fun Q => cubeIdx X Q = ν'),
              C_ip * Mb ^ 2 * D ^ (2 * J) * K_ker P Q ≤
          C_ip * Mb ^ 2 * D ^ (2 * J) *
            ∑ P ∈ S m, ∑ Q ∈ (S m).filter (fun Q => X ≤ euclidParamNorm (P - Q)), K_ker P Q := by
        have hstep1 : ∀ ν ∈ I,
            ∑ ν' ∈ I.filter (fun ν' => ¬ isNear ν ν'),
              ∑ P ∈ (S m).filter (fun P => cubeIdx X P = ν),
                ∑ Q ∈ (S m).filter (fun Q => cubeIdx X Q = ν'),
                  C_ip * Mb ^ 2 * D ^ (2 * J) * K_ker P Q ≤
            ∑ P ∈ (S m).filter (fun P => cubeIdx X P = ν),
              C_ip * Mb ^ 2 * D ^ (2 * J) *
                ∑ Q ∈ (S m).filter (fun Q => X ≤ euclidParamNorm (P - Q)), K_ker P Q := by
          intro ν _
          rw [Finset.sum_comm]
          refine Finset.sum_le_sum (fun P hP => ?_)
          rw [Finset.mul_sum]
          have hsub : ∀ ν' ∈ I.filter (fun ν' => ¬ isNear ν ν'),
              (S m).filter (fun Q => cubeIdx X Q = ν') ⊆
                ((S m).filter (fun Q => X ≤ euclidParamNorm (P - Q))).filter (fun Q => cubeIdx X Q = ν') := by
            intro ν' hν' Q hQ
            rw [Finset.mem_filter] at hQ ⊢
            refine ⟨Finset.mem_filter.mpr ⟨hQ.1, hfar_dist ν ν' (Finset.mem_filter.mp hν').2 P Q
              (Finset.mem_filter.mp hP).2 hQ.2⟩, hQ.2⟩
          calc ∑ ν' ∈ I.filter (fun ν' => ¬ isNear ν ν'),
                ∑ Q ∈ (S m).filter (fun Q => cubeIdx X Q = ν'), C_ip * Mb ^ 2 * D ^ (2 * J) * K_ker P Q
              ≤ ∑ ν' ∈ I.filter (fun ν' => ¬ isNear ν ν'),
                ∑ Q ∈ ((S m).filter (fun Q => X ≤ euclidParamNorm (P - Q))).filter (fun Q => cubeIdx X Q = ν'),
                  C_ip * Mb ^ 2 * D ^ (2 * J) * K_ker P Q :=
                Finset.sum_le_sum (fun ν' hν' => Finset.sum_le_sum_of_subset_of_nonneg (hsub ν' hν')
                  (fun Q hQ _ => mul_nonneg (by positivity)
                    (hK_nn P (Finset.mem_filter.mp hP).1 Q (Finset.mem_filter.mp (Finset.mem_filter.mp hQ).1).1)))
            _ ≤ ∑ ν' ∈ I,
                ∑ Q ∈ ((S m).filter (fun Q => X ≤ euclidParamNorm (P - Q))).filter (fun Q => cubeIdx X Q = ν'),
                  C_ip * Mb ^ 2 * D ^ (2 * J) * K_ker P Q :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                  (fun _ _ _ => Finset.sum_nonneg (fun Q hQ => mul_nonneg (by positivity)
                    (hK_nn P (Finset.mem_filter.mp hP).1 Q (Finset.mem_filter.mp (Finset.mem_filter.mp hQ).1).1)))
            _ = ∑ Q ∈ (S m).filter (fun Q => X ≤ euclidParamNorm (P - Q)),
                  C_ip * Mb ^ 2 * D ^ (2 * J) * K_ker P Q :=
                Finset.sum_fiberwise_of_maps_to
                  (fun Q hQ => Finset.mem_image_of_mem (cubeIdx X) (Finset.mem_filter.mp hQ).1) _
        refine (Finset.sum_le_sum hstep1).trans (le_of_eq ?_)
        rw [Finset.mul_sum]
        exact Finset.sum_fiberwise_of_maps_to (fun P hP => Finset.mem_image_of_mem (cubeIdx X) hP) _
      refine hreindex.trans ?_
      have hinner : ∑ P ∈ S m, ∑ Q ∈ (S m).filter (fun Q => X ≤ euclidParamNorm (P - Q)), K_ker P Q ≤
          ((S m).card : ℝ) * (C_ss * U * (X ^ (-(1 / 2 : ℝ)) + L ^ (-(1 / 2 : ℝ))) * L ^ (d - 1)) := by
        calc _ ≤ ∑ _P ∈ S m, (C_ss * U * (X ^ (-(1 / 2 : ℝ)) + L ^ (-(1 / 2 : ℝ))) * L ^ (d - 1)) :=
              Finset.sum_le_sum (fun P hP => hss_far U L X (S m) P (by linarith) hL1 hX1
                (hdata m hm).2.1 (hdata m hm).2.2 hP)
          _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
      refine (mul_le_mul_of_nonneg_left hinner (by positivity)).trans ?_
      have hsum_abs : D ^ (2 * J) * U * (X ^ (-(1 / 2 : ℝ)) + L ^ (-(1 / 2 : ℝ))) ≤ 2 * C0 ^ (2 * J) := by
        have h1 : D ^ (2 * J) * U * X ^ (-(1 / 2 : ℝ)) ≤ C0 ^ (2 * J) :=
          hD2J_UX.trans (one_le_pow₀ hC0)
        have h2 := hD2J_UL L hL_ge
        linarith
      calc C_ip * Mb ^ 2 * D ^ (2 * J) * (((S m).card : ℝ) *
              (C_ss * U * (X ^ (-(1 / 2 : ℝ)) + L ^ (-(1 / 2 : ℝ))) * L ^ (d - 1)))
          = C_ip * Mb ^ 2 * C_ss * (D ^ (2 * J) * U * (X ^ (-(1 / 2 : ℝ)) + L ^ (-(1 / 2 : ℝ)))) *
              (L ^ (d - 1) * ((S m).card : ℝ)) := by ring
        _ ≤ C_ip * Mb ^ 2 * C_ss * (2 * C0 ^ (2 * J)) * (L ^ (d - 1) * ((S m).card : ℝ)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum_abs (by positivity)) (by positivity)
        _ ≤ C_ip * Mb ^ 2 * C_ss * (2 * C0 ^ (2 * J)) * (L ^ (d - 1) * ((S m).card : ℝ)) * A :=
            le_mul_of_one_le_right (by positivity) hA1
        _ = _ := by ring
    refine (add_le_add hnear_sum hfar_sum).trans (le_of_eq ?_)
    dsimp only [C_single]; ring
  -- Step 2: Expand `‖∑ m ∈ scales, maskedSum m‖^2` across all scale pairs `(m, m')`
  have htot_mem : MemLp (fun x : Space d => ∑ m ∈ scales, maskedSum d χ a (β m) (S m) x) 2 volume :=
    memLp_finset_sum_aux scales (fun m hm => hmem m hm (S m))
  rw [← ofReal_integral_eq_lintegral_ofReal htot_mem.norm.integrable_sq
    (Filter.Eventually.of_forall (fun _ => sq_nonneg _))]
  refine ENNReal.ofReal_le_ofReal ?_
  have hexp_all : ∫ x : Space d, ‖∑ m ∈ scales, maskedSum d χ a (β m) (S m) x‖ ^ 2 =
      ∑ m ∈ scales, ∑ m' ∈ scales,
        ∫ x : Space d, (maskedSum d χ a (β m) (S m) x *
          starRingEnd ℂ (maskedSum d χ a (β m') (S m') x)).re := by
    have hpt : ∀ x : Space d, ‖∑ m ∈ scales, maskedSum d χ a (β m) (S m) x‖ ^ 2 =
        ∑ m ∈ scales, ∑ m' ∈ scales,
          (maskedSum d χ a (β m) (S m) x * starRingEnd ℂ (maskedSum d χ a (β m') (S m') x)).re := by
      intro x
      have hsq : ‖∑ m ∈ scales, maskedSum d χ a (β m) (S m) x‖ ^ 2 =
          ((∑ m ∈ scales, maskedSum d χ a (β m) (S m) x) *
            starRingEnd ℂ (∑ m ∈ scales, maskedSum d χ a (β m) (S m) x)).re := by
        rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
      rw [hsq, map_sum, Finset.sum_mul, Complex.re_sum]
      refine Finset.sum_congr rfl (fun m _ => ?_)
      rw [Finset.mul_sum, Complex.re_sum]
    simp_rw [hpt]
    rw [integral_finsetSum scales (f := fun m x => ∑ m' ∈ scales,
        (maskedSum d χ a (β m) (S m) x * starRingEnd ℂ (maskedSum d χ a (β m') (S m') x)).re)
      (fun m hm => integrable_finsetSum scales (fun m' hm' =>
        (hprod_int _ _ (hmem m hm _) (hmem m' hm' _)).re))]
    exact Finset.sum_congr rfl (fun m hm =>
      integral_finsetSum scales (f := fun m' x =>
        (maskedSum d χ a (β m) (S m) x * starRingEnd ℂ (maskedSum d χ a (β m') (S m') x)).re)
        (fun m' hm' => (hprod_int _ _ (hmem m hm _) (hmem m' hm' _)).re))
  rw [hexp_all]
  -- Split scale pairs into comparable (`m ≤ m' + 7 ∧ m' ≤ m + 7`), `m' + 8 ≤ m`, and `m + 8 ≤ m'`
  let isComp (m m' : ℕ) : Prop := m ≤ m' + 7 ∧ m' ≤ m + 7
  have hsplit_sc : ∑ m ∈ scales, ∑ m' ∈ scales,
        ∫ x : Space d, (maskedSum d χ a (β m) (S m) x *
          starRingEnd ℂ (maskedSum d χ a (β m') (S m') x)).re =
      (∑ m ∈ scales, ∑ m' ∈ scales.filter (isComp m),
        ∫ x : Space d, (maskedSum d χ a (β m) (S m) x *
          starRingEnd ℂ (maskedSum d χ a (β m') (S m') x)).re) +
      2 * (∑ m ∈ scales, ∑ m' ∈ scales.filter (fun m' => m' + 8 ≤ m),
        ∫ x : Space d, (maskedSum d χ a (β m) (S m) x *
          starRingEnd ℂ (maskedSum d χ a (β m') (S m') x)).re) := by
    have h1 : ∀ m ∈ scales, ∑ m' ∈ scales,
          ∫ x : Space d, (maskedSum d χ a (β m) (S m) x *
            starRingEnd ℂ (maskedSum d χ a (β m') (S m') x)).re =
        (∑ m' ∈ scales.filter (isComp m),
          ∫ x : Space d, (maskedSum d χ a (β m) (S m) x *
            starRingEnd ℂ (maskedSum d χ a (β m') (S m') x)).re) +
        (∑ m' ∈ scales.filter (fun m' => m' + 8 ≤ m),
          ∫ x : Space d, (maskedSum d χ a (β m) (S m) x *
            starRingEnd ℂ (maskedSum d χ a (β m') (S m') x)).re) +
        (∑ m' ∈ scales.filter (fun m' => m + 8 ≤ m'),
          ∫ x : Space d, (maskedSum d χ a (β m) (S m) x *
            starRingEnd ℂ (maskedSum d χ a (β m') (S m') x)).re) := by
      intro m _
      rw [← Finset.sum_filter_add_sum_filter_not scales (isComp m), add_assoc]
      congr 1
      have hdisj : Disjoint (scales.filter (fun m' => m' + 8 ≤ m)) (scales.filter (fun m' => m + 8 ≤ m')) := by
        rw [Finset.disjoint_left]
        intro m' h1 h2
        have a1 := (Finset.mem_filter.mp h1).2
        have a2 := (Finset.mem_filter.mp h2).2
        omega
      rw [← Finset.sum_union hdisj]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext m'
      simp only [Finset.mem_filter, Finset.mem_union, isComp]
      constructor
      · rintro ⟨hm', hnot⟩
        by_cases hlt : m' + 8 ≤ m
        · exact Or.inl ⟨hm', hlt⟩
        · exact Or.inr ⟨hm', by omega⟩
      · rintro (⟨hm', hlt⟩ | ⟨hm', hlt⟩) <;> exact ⟨hm', by omega⟩
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_add_distrib]
    have hsym_sc : ∑ m ∈ scales, ∑ m' ∈ scales.filter (fun m' => m + 8 ≤ m'),
          ∫ x : Space d, (maskedSum d χ a (β m) (S m) x *
            starRingEnd ℂ (maskedSum d χ a (β m') (S m') x)).re =
        ∑ m ∈ scales, ∑ m' ∈ scales.filter (fun m' => m' + 8 ≤ m),
          ∫ x : Space d, (maskedSum d χ a (β m) (S m) x *
            starRingEnd ℂ (maskedSum d χ a (β m') (S m') x)).re := by
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun m _ => Finset.sum_congr rfl (fun m' _ => ?_))
      split_ifs with h
      · refine integral_congr_ae (Filter.Eventually.of_forall (fun x => ?_))
        dsimp only
        have hconj : (maskedSum d χ a (β m') (S m') x * starRingEnd ℂ (maskedSum d χ a (β m) (S m) x)).re =
            (starRingEnd ℂ (maskedSum d χ a (β m') (S m') x * starRingEnd ℂ (maskedSum d χ a (β m) (S m) x))).re :=
          (Complex.conj_re _).symm
        rw [hconj, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, mul_comm]
      · rfl
    rw [hsym_sc]; ring
  rw [hsplit_sc]
  -- Bound comparable scales via AM-GM + `hsingle`
  have hcomp_sum : ∑ m ∈ scales, ∑ m' ∈ scales.filter (isComp m),
        ∫ x : Space d, (maskedSum d χ a (β m) (S m) x *
          starRingEnd ℂ (maskedSum d χ a (β m') (S m') x)).re ≤
      15 * C_single * A * wt d scales S := by
    have hcomp_card : ∀ m : ℕ, (scales.filter (isComp m)).card ≤ 15 := by
      intro m
      have hsub : scales.filter (isComp m) ⊆ Finset.Icc (m - 7) (m + 7) := by
        intro m' hm'
        have hc := (Finset.mem_filter.mp hm').2
        rw [Finset.mem_Icc]; omega
      refine (Finset.card_le_card hsub).trans ?_
      rw [Nat.card_Icc]; omega
    have hamgm : ∀ m ∈ scales, ∀ m' ∈ scales,
        ∫ x : Space d, (maskedSum d χ a (β m) (S m) x *
          starRingEnd ℂ (maskedSum d χ a (β m') (S m') x)).re ≤
          (∫ x : Space d, ‖maskedSum d χ a (β m) (S m) x‖ ^ 2) / 2 +
            (∫ x : Space d, ‖maskedSum d χ a (β m') (S m') x‖ ^ 2) / 2 := by
      intro m hm m' hm'
      have h1 : ∀ x : Space d,
          (maskedSum d χ a (β m) (S m) x * starRingEnd ℂ (maskedSum d χ a (β m') (S m') x)).re ≤
            ‖maskedSum d χ a (β m) (S m) x‖ ^ 2 / 2 + ‖maskedSum d χ a (β m') (S m') x‖ ^ 2 / 2 := by
        intro x
        have hre := Complex.re_le_norm (maskedSum d χ a (β m) (S m) x * starRingEnd ℂ (maskedSum d χ a (β m') (S m') x))
        rw [norm_mul, Complex.norm_conj] at hre
        nlinarith [sq_nonneg (‖maskedSum d χ a (β m) (S m) x‖ - ‖maskedSum d χ a (β m') (S m') x‖)]
      have hi1 := ((hmem m hm (S m)).norm.integrable_sq).div_const 2
      have hi2 := ((hmem m' hm' (S m')).norm.integrable_sq).div_const 2
      refine (integral_mono ((hprod_int _ _ (hmem m hm _) (hmem m' hm' _)).re) (hi1.add hi2) h1).trans
        (le_of_eq ?_)
      change ∫ x : Space d, (‖maskedSum d χ a (β m) (S m) x‖ ^ 2 / 2 +
        ‖maskedSum d χ a (β m') (S m') x‖ ^ 2 / 2) = _
      rw [integral_add hi1 hi2, integral_div, integral_div]
    have hdiag : ∑ m ∈ scales, ∑ m' ∈ scales.filter (isComp m),
          ∫ x : Space d, (maskedSum d χ a (β m) (S m) x *
            starRingEnd ℂ (maskedSum d χ a (β m') (S m') x)).re ≤
        15 * ∑ m ∈ scales, ∫ x : Space d, ‖maskedSum d χ a (β m) (S m) x‖ ^ 2 := by
      calc _ ≤ ∑ m ∈ scales, ∑ m' ∈ scales.filter (isComp m),
              ((∫ x : Space d, ‖maskedSum d χ a (β m) (S m) x‖ ^ 2) / 2 +
                (∫ x : Space d, ‖maskedSum d χ a (β m') (S m') x‖ ^ 2) / 2) :=
            Finset.sum_le_sum (fun m hm => Finset.sum_le_sum (fun m' hm' =>
              hamgm m hm m' (Finset.mem_filter.mp hm').1))
        _ = (∑ m ∈ scales, ∑ _m' ∈ scales.filter (isComp m),
              (∫ x : Space d, ‖maskedSum d χ a (β m) (S m) x‖ ^ 2) / 2) +
            (∑ m ∈ scales, ∑ m' ∈ scales.filter (isComp m),
              (∫ x : Space d, ‖maskedSum d χ a (β m') (S m') x‖ ^ 2) / 2) := by
            simp_rw [Finset.sum_add_distrib]
        _ = 2 * ∑ m ∈ scales, ((scales.filter (isComp m)).card : ℝ) *
              ((∫ x : Space d, ‖maskedSum d χ a (β m) (S m) x‖ ^ 2) / 2) := by
            have hswap : ∑ m ∈ scales, ∑ m' ∈ scales.filter (isComp m),
                  (∫ x : Space d, ‖maskedSum d χ a (β m') (S m') x‖ ^ 2) / 2 =
                ∑ m' ∈ scales, ∑ _m ∈ scales.filter (isComp m'),
                  (∫ x : Space d, ‖maskedSum d χ a (β m') (S m') x‖ ^ 2) / 2 := by
              simp_rw [Finset.sum_filter]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl (fun m' _ => Finset.sum_congr rfl (fun m _ => ?_))
              exact if_congr (by simp only [isComp, and_comm]) rfl rfl
            rw [hswap, ← two_mul]
            congr 1
            refine Finset.sum_congr rfl (fun m _ => by rw [Finset.sum_const, nsmul_eq_mul])
        _ ≤ 2 * ∑ m ∈ scales, (15 : ℝ) * ((∫ x : Space d, ‖maskedSum d χ a (β m) (S m) x‖ ^ 2) / 2) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun m _ => ?_)) (by norm_num)
            refine mul_le_mul_of_nonneg_right ?_ (div_nonneg (integral_nonneg (fun _ => sq_nonneg _)) (by norm_num))
            exact_mod_cast hcomp_card m
        _ = 15 * ∑ m ∈ scales, ∫ x : Space d, ‖maskedSum d χ a (β m) (S m) x‖ ^ 2 := by
            rw [← Finset.mul_sum, ← Finset.sum_div]; ring
    refine hdiag.trans ?_
    calc 15 * ∑ m ∈ scales, ∫ x : Space d, ‖maskedSum d χ a (β m) (S m) x‖ ^ 2
        ≤ 15 * ∑ m ∈ scales, C_single * A * (((2 : ℝ) ^ m) ^ (d - 1) * ((S m).card : ℝ)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hsingle) (by norm_num)
      _ = 15 * C_single * A * wt d scales S := by rw [← Finset.mul_sum]; unfold wt; ring
  -- Bound separated scales (`m' + 8 ≤ m`) using Lemma 4.2 + `cross_scale_far_sum`
  have hsep_sum : 2 * (∑ m ∈ scales, ∑ m' ∈ scales.filter (fun m' => m' + 8 ≤ m),
        ∫ x : Space d, (maskedSum d χ a (β m) (S m) x *
          starRingEnd ℂ (maskedSum d χ a (β m') (S m') x)).re) ≤
      C_cross * A * wt d scales S := by
    -- Find minimum scale `m₀` among `scales` (or handle empty `scales`)
    rcases scales.eq_empty_or_nonempty with hse | hne
    · rw [hse, Finset.sum_empty, mul_zero]; exact mul_nonneg (by positivity) (wt_nonneg _ _ _)
    set m₀ := scales.min' hne
    have hm₀_mem : m₀ ∈ scales := Finset.min'_mem scales hne
    have hm₀_le : ∀ m' ∈ scales, m₀ ≤ m' := fun m' hm' => Finset.min'_le scales m' hm'
    have hper_m : ∀ m ∈ scales,
        ∑ m' ∈ scales.filter (fun m' => m' + 8 ≤ m),
          ∫ x : Space d, (maskedSum d χ a (β m) (S m) x *
            starRingEnd ℂ (maskedSum d χ a (β m') (S m') x)).re ≤
        (C_ip * Mb ^ 2 * C0 ^ (2 * J) * C_cs * (1 / (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ))))) *
          A * (((2 : ℝ) ^ m) ^ (d - 1) * ((S m).card : ℝ)) := by
      intro m hm
      have hper_m' : ∀ m' ∈ scales.filter (fun m' => m' + 8 ≤ m),
          ∫ x : Space d, (maskedSum d χ a (β m) (S m) x *
            starRingEnd ℂ (maskedSum d χ a (β m') (S m') x)).re ≤
          C_ip * Mb ^ 2 * C0 ^ (2 * J) * C_cs *
            (((2 : ℝ) ^ (m' - m₀)) ^ (-(1 / 2 : ℝ))) *
            (((2 : ℝ) ^ m) ^ (d - 1) * ((S m).card : ℝ)) := by
        intro m' hm'
        have hm'_mem : m' ∈ scales := (Finset.mem_filter.mp hm').1
        have hm'_lt : m' + 8 ≤ m := (Finset.mem_filter.mp hm').2
        -- Expand `∫ Re(maskedSum m * conj (maskedSum m'))` over `(P, Q)`
        let wP (m1 : ℕ) (P : Param d) (x : Space d) : ℂ :=
          β m1 P (‖x - P.1‖⁻¹ • (x - P.1)) * profile d χ (‖x - P.1‖ - P.2)
        have h1 : ∀ x, (maskedSum d χ a (β m) (S m) x * starRingEnd ℂ (maskedSum d χ a (β m') (S m') x)).re =
            ∑ P ∈ S m, ∑ Q ∈ S m',
              (a P * starRingEnd ℂ (a Q) * (wP m P x * starRingEnd ℂ (wP m' Q x))).re := by
          intro x
          change ((∑ P ∈ S m, a P * wP m P x) * starRingEnd ℂ (∑ Q ∈ S m', a Q * wP m' Q x)).re = _
          rw [map_sum, Finset.sum_mul, Complex.re_sum]
          refine Finset.sum_congr rfl (fun P _ => ?_)
          rw [Finset.mul_sum, Complex.re_sum]
          refine Finset.sum_congr rfl (fun Q _ => ?_)
          rw [map_mul]; congr 1; ring
        simp_rw [h1]
        have hint : ∀ P ∈ S m, ∀ Q ∈ S m',
            Integrable (fun x => (a P * starRingEnd ℂ (a Q) * (wP m P x * starRingEnd ℂ (wP m' Q x))).re) volume := by
          intro P _ Q _
          exact ((hprod_int (wP m P) (wP m' Q)
            (single_wave_memLp_two hd hχ1 hχ2 hχ3 P (β m P) (hβ m hm P).1.continuous (mask_bounds hD0 (hβ m hm) P).1)
            (single_wave_memLp_two hd hχ1 hχ2 hχ3 Q (β m' Q) (hβ m' hm'_mem Q).1.continuous (mask_bounds hD0 (hβ m' hm'_mem) Q).1)).const_mul _).re
        rw [integral_finsetSum _ (fun P hP => integrable_finsetSum _ (fun Q hQ => hint P hP Q hQ))]
        have hsum_PQ : ∑ P ∈ S m, ∫ x : Space d,
              ∑ Q ∈ S m', (a P * starRingEnd ℂ (a Q) * (wP m P x * starRingEnd ℂ (wP m' Q x))).re ≤
            ∑ P ∈ S m, C_ip * Mb ^ 2 * D ^ (2 * J) *
              (C_cs * U * ((2 : ℝ) ^ m') ^ (-(1 / 2 : ℝ)) * ((2 : ℝ) ^ m) ^ (d - 1)) := by
          refine Finset.sum_le_sum (fun P hP => ?_)
          rw [integral_finsetSum _ (fun Q hQ => hint P hP Q hQ)]
          have hP_rad := (hdata m hm).2.1 P hP
          have hP2 : 1 ≤ P.2 := le_trans (one_le_pow₀ (by norm_num)) hP_rad.1
          have hQ_le : ∀ Q ∈ S m',
              ∫ x : Space d, (a P * starRingEnd ℂ (a Q) * (wP m P x * starRingEnd ℂ (wP m' Q x))).re ≤
              C_ip * Mb ^ 2 * D ^ (2 * J) *
                ((P.2 * Q.2) ^ sDecay d / (1 + ‖P.1 - Q.1‖ + |P.2 - Q.2|) ^ sDecay d *
                  (1 + min |P.2 + Q.2 - ‖P.1 - Q.1‖|
                    (min |‖P.1 - Q.1‖ + P.2 - Q.2| |‖P.1 - Q.1‖ + Q.2 - P.2|)) ^ (-((d + 4 : ℕ) : ℝ))) := by
            intro Q hQ
            have hQ2 : 1 ≤ Q.2 := le_trans (one_le_pow₀ (by norm_num)) ((hdata m' hm'_mem).2.1 Q hQ).1
            have hi := hprod_int (wP m P) (wP m' Q)
              (single_wave_memLp_two hd hχ1 hχ2 hχ3 P (β m P) (hβ m hm P).1.continuous (mask_bounds hD0 (hβ m hm) P).1)
              (single_wave_memLp_two hd hχ1 hχ2 hχ3 Q (β m' Q) (hβ m' hm'_mem Q).1.continuous (mask_bounds hD0 (hβ m' hm'_mem) Q).1)
            have hre : ∫ x : Space d, (a P * starRingEnd ℂ (a Q) * (wP m P x * starRingEnd ℂ (wP m' Q x))).re =
                (a P * starRingEnd ℂ (a Q) * ∫ x : Space d, wP m P x * starRingEnd ℂ (wP m' Q x)).re := by
              have h1 := ContinuousLinearMap.integral_comp_comm Complex.reCLM (hi.const_mul (a P * starRingEnd ℂ (a Q)))
              rw [integral_const_mul] at h1
              exact h1
            rw [hre]
            refine (Complex.re_le_norm _).trans ?_
            rw [norm_mul, norm_mul, Complex.norm_conj]
            refine (mul_le_of_le_one_left (norm_nonneg _)
              (mul_le_one₀ (ha m hm P hP) (norm_nonneg _) (ha m' hm'_mem Q hQ))).trans ?_
            exact (hip Cb D (β m) (β m') P Q hD1 hP2 hQ2 (hβ m hm) (hβ m' hm'_mem)).trans (le_of_eq (by ring))
          refine (Finset.sum_le_sum hQ_le).trans ?_
          rw [← Finset.mul_sum]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have h256 : 256 * (2 : ℝ) ^ m' ≤ (2 : ℝ) ^ m := by
            have e : 256 * (2 : ℝ) ^ m' = (2 : ℝ) ^ (m' + 8) := by
              rw [pow_add]; norm_num; ring
            rw [e]; exact pow_le_pow_right₀ (by norm_num) hm'_lt
          exact hcs_far U ((2 : ℝ) ^ m) ((2 : ℝ) ^ m') (S m') P (by linarith)
            (one_le_pow₀ (by norm_num)) h256 hP_rad.1 hP_rad.2 (hdata m' hm'_mem).2.1 (hdata m' hm'_mem).2.2
        refine hsum_PQ.trans ?_
        rw [Finset.sum_const, nsmul_eq_mul]
        have hm'split : ((2 : ℝ) ^ m') ^ (-(1 / 2 : ℝ)) =
            ((2 : ℝ) ^ m₀) ^ (-(1 / 2 : ℝ)) * ((2 : ℝ) ^ (m' - m₀)) ^ (-(1 / 2 : ℝ)) := by
          rw [← Real.mul_rpow (by positivity) (by positivity), ← pow_add,
            Nat.add_sub_of_le (hm₀_le m' hm'_mem)]
        rw [hm'split]
        have hD2J_m0 := hD2J_UL ((2 : ℝ) ^ m₀) (hhigh m₀ hm₀_mem)
        calc ((S m).card : ℝ) * (C_ip * Mb ^ 2 * D ^ (2 * J) *
                (C_cs * U * (((2 : ℝ) ^ m₀) ^ (-(1 / 2 : ℝ)) * ((2 : ℝ) ^ (m' - m₀)) ^ (-(1 / 2 : ℝ))) *
                  ((2 : ℝ) ^ m) ^ (d - 1)))
            = C_ip * Mb ^ 2 * (D ^ (2 * J) * U * ((2 : ℝ) ^ m₀) ^ (-(1 / 2 : ℝ))) * C_cs *
                ((2 : ℝ) ^ (m' - m₀)) ^ (-(1 / 2 : ℝ)) * (((2 : ℝ) ^ m) ^ (d - 1) * ((S m).card : ℝ)) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hD2J_m0 (by positivity)) (by positivity)) (by positivity))
              (by positivity)
      refine (Finset.sum_le_sum hper_m').trans ?_
      have hfactor : ∑ m' ∈ scales.filter (fun m' => m' + 8 ≤ m),
            C_ip * Mb ^ 2 * C0 ^ (2 * J) * C_cs * (((2 : ℝ) ^ (m' - m₀)) ^ (-(1 / 2 : ℝ))) *
              (((2 : ℝ) ^ m) ^ (d - 1) * ((S m).card : ℝ)) =
          (C_ip * Mb ^ 2 * C0 ^ (2 * J) * C_cs * (((2 : ℝ) ^ m) ^ (d - 1) * ((S m).card : ℝ))) *
            ∑ m' ∈ scales.filter (fun m' => m' + 8 ≤ m), ((2 : ℝ) ^ (m' - m₀)) ^ (-(1 / 2 : ℝ)) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ => by ring)
      rw [hfactor]
      have hgeom : ∑ m' ∈ scales.filter (fun m' => m' + 8 ≤ m), ((2 : ℝ) ^ (m' - m₀)) ^ (-(1 / 2 : ℝ)) ≤
          1 / (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ))) := by
        have hinj : Set.InjOn (fun m' => m' - m₀) (scales.filter (fun m' => m' + 8 ≤ m) : Set ℕ) := by
          intro a ha b hb hab
          have ha0 := hm₀_le a (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).1
          have hb0 := hm₀_le b (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).1
          dsimp only at hab
          omega
        have himg := Finset.sum_image (f := fun k => ((2 : ℝ) ^ k) ^ (-(1 / 2 : ℝ)))
          (g := fun m' => m' - m₀) (s := scales.filter (fun m' => m' + 8 ≤ m))
          (fun a ha b hb h => hinj (Finset.mem_coe.mpr ha) (Finset.mem_coe.mpr hb) h)
        rw [← himg]
        have hsub : (scales.filter (fun m' => m' + 8 ≤ m)).image (fun m' => m' - m₀) ⊆ Finset.range (m + 1) := by
          intro j hj
          obtain ⟨m', hm', rfl⟩ := Finset.mem_image.mp hj
          rw [Finset.mem_range]
          have := (Finset.mem_filter.mp hm').2
          omega
        exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans
          (geom_two_pow_neg_sum (1 / 2) (by norm_num) (m + 1))
      calc (C_ip * Mb ^ 2 * C0 ^ (2 * J) * C_cs * (((2 : ℝ) ^ m) ^ (d - 1) * ((S m).card : ℝ))) *
              ∑ m' ∈ scales.filter (fun m' => m' + 8 ≤ m), ((2 : ℝ) ^ (m' - m₀)) ^ (-(1 / 2 : ℝ))
          ≤ (C_ip * Mb ^ 2 * C0 ^ (2 * J) * C_cs * (((2 : ℝ) ^ m) ^ (d - 1) * ((S m).card : ℝ))) *
              (1 / (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))) :=
            mul_le_mul_of_nonneg_left hgeom (by positivity)
        _ ≤ (C_ip * Mb ^ 2 * C0 ^ (2 * J) * C_cs * (((2 : ℝ) ^ m) ^ (d - 1) * ((S m).card : ℝ))) *
              (1 / (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))) * A :=
            le_mul_of_one_le_right (by positivity) hA1
        _ = _ := by ring
    calc 2 * ∑ m ∈ scales, ∑ m' ∈ scales.filter (fun m' => m' + 8 ≤ m), _
        ≤ 2 * ∑ m ∈ scales,
            (C_ip * Mb ^ 2 * C0 ^ (2 * J) * C_cs * (1 / (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ))))) *
              A * (((2 : ℝ) ^ m) ^ (d - 1) * ((S m).card : ℝ)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hper_m) (by norm_num)
      _ = C_cross * A * wt d scales S := by rw [← Finset.mul_sum]; unfold wt; dsimp only [C_cross]; ring
  refine (add_le_add hcomp_sum hsep_sum).trans (le_of_eq ?_)
  ring

/-! ### High scales: assembly of the three open points -/

private lemma high_scales {d : ℕ} (hd : 4 ≤ d)
    (hLS : CriticalAnnularLocalSmoothing d) (hRS : ConeReverseSquareFunction d)
    (hEphi : LocalEphiProp d) (hSig : SigmaExpansionProp d) {χ : ℝ → ℂ}
    (hχ1 : ContDiff ℝ (∞ : WithTop ℕ∞) χ) (hχ2 : HasCompactSupport χ)
    (hχ3 : tsupport χ ⊆ Ioi (0 : ℝ)) (δ c : ℝ) (hδ : 0 < δ) (hc : 0 < c) :
    ∃ K C : ℝ, 1 ≤ K ∧ 0 < C ∧
      ∀ (U : ℝ) (scales : Finset ℕ) (S : ℕ → Finset (Param d)) (a : Param d → ℂ) (lam : ℝ),
        2 ≤ U → 2 ≤ lam → 2 * U ≤ lam ^ 2 → DataOK U scales S →
        (∀ m ∈ scales, ∀ P ∈ S m, ‖a P‖ ≤ 1) →
        (∀ m ∈ scales, lam ^ K ≤ (2 : ℝ) ^ m) →
        volume {x : Space d | lam / c ≤ ‖∑ m ∈ scales, ∑ P ∈ S m,
            a P * profile d χ (‖x - P.1‖ - P.2)‖} ≤
          ENNReal.ofReal (C * lam ^ (-pCrit d * (1 - δ)) * wt d scales S) := by
  have hp1 := pCrit_gt_one hd
  have hp2 := pCrit_lt_two hd
  have hq := two_div_qCrit hd
  obtain ⟨B, hB, hG⟩ := global_l2 d hd hSig χ hχ1 hχ2 hχ3
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (show 0 < δ / 2 by linarith) hq.2
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = (2 / qCrit d) ^ k := ⟨_, rfl⟩
  rw [← hθ] at hk
  have hθ0 : 0 < θ := by rw [hθ]; exact pow_pos hq.1 k
  have hθ1 : θ ≤ 1 := by rw [hθ]; exact pow_le_one₀ hq.1.le hq.2.le
  obtain ⟨Cb, C0, M, C1, hC0, hM, hC1, hI⟩ :=
    local_iteration d hd hLS hRS hEphi χ hχ1 hχ2 hχ3 k B (δ / 2) hB (by linarith)
  obtain ⟨K2, C2, hK2, hC2, hG2⟩ := hG Cb C0 M hC0 hM
  obtain ⟨K3, C3, hK3, hC3, hT3⟩ := l1_transfer d hd χ hχ1 hχ2 hχ3 Cb C0 M hC0 hM
  have hC1' : 0 < C1 := by linarith
  refine ⟨max K2 K3, C3 * C1 * (2 * c) + (k : ℝ) * (C2 * C1 * (2 * c * ((k : ℝ) + 1)) ^ 2),
    hK2.trans (le_max_left _ _), by positivity, ?_⟩
  intro U scales S a lam hU hlam hUlam hdata ha hhigh
  have hlam0 : 0 < lam := by linarith
  have hlam1 : 1 ≤ lam := by linarith
  have hhigh2 : ∀ m ∈ scales, lam ^ K2 ≤ (2 : ℝ) ^ m := fun m hm =>
    (Real.rpow_le_rpow_of_exponent_le hlam1 (le_max_left K2 K3)).trans (hhigh m hm)
  have hhigh3 : ∀ m ∈ scales, lam ^ K3 ≤ (2 : ℝ) ^ m := fun m hm =>
    (Real.rpow_le_rpow_of_exponent_le hlam1 (le_max_right K2 K3)).trans (hhigh m hm)
  have hW := wt_nonneg d scales S
  -- the density threshold `E = lam ^ (2 - p)`
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = lam ^ (2 - pCrit d) := ⟨_, rfl⟩
  have hE0 : 0 < E := by rw [hE]; exact Real.rpow_pos_of_pos hlam0 _
  have hE1 : 1 ≤ E := by rw [hE]; exact Real.one_le_rpow hlam1 (by linarith)
  have hE4 : E ≤ lam ^ 4 := by
    rw [hE, ← Real.rpow_natCast lam 4]
    refine Real.rpow_le_rpow_of_exponent_le hlam1 ?_
    norm_num
    linarith
  have hmS : mStar d E k = lam ^ (-(pCrit d - 1) * (1 - θ)) := by
    rw [mStar_closed_form (by omega) hE0, ← hθ, hE, ← Real.rpow_mul hlam0.le]
    congr 1
    have e := distribution_compatibility_alg (d := d) (by omega)
    calc (2 - pCrit d) * (-sDecay d * (1 - θ))
        = -(sDecay d * (2 - pCrit d)) * (1 - θ) := by ring
      _ = -(pCrit d - 1) * (1 - θ) := by rw [e]
  obtain ⟨D, X, Dk, Z, hDX, hDk1, hDk2, hZ1, hZ2, hT⟩ := hI lam E hlam hE1 hE4
  have hexb : ∀ m : ℕ, ∃ b : ℕ → Param d → Space d → ℂ, (∀ P u, b 0 P u = 1) ∧
      (m ∈ scales →
        (∀ i < k, MaskReg Cb (D i) (fun P u => b i P u - b (i + 1) P u)) ∧
        MaskReg Cb Dk (b k) ∧
        (∀ i < k,
          ∑ ν ∈ (S m).image (cubeIdx (X i)),
            ∫⁻ z, ENNReal.ofReal (‖flatSum d χ a (fun P u => b i P u - b (i + 1) P u)
                ((S m).filter (fun P => cubeIdx (X i) P = ν)) z‖ ^ 2)
                ∂((volume : Measure (Space d)).toSphere.prod volume) ≤
              ENNReal.ofReal (C1 * lam ^ (δ / 2) * E * ((S m).card : ℝ))) ∧
        (∑ ν ∈ (S m).image (cubeIdx Z),
          ∫⁻ z, ENNReal.ofReal ‖flatSum d χ a (b k)
              ((S m).filter (fun P => cubeIdx Z P = ν)) z‖
              ∂((volume : Measure (Space d)).toSphere.prod volume) ≤
            ENNReal.ofReal (C1 * lam ^ (δ / 2) * mStar d E k * ((S m).card : ℝ)))) := by
    intro m
    by_cases hm : m ∈ scales
    · obtain ⟨b, hb0, hb1⟩ := hT (S m) a (hdata m hm).1 (ha m hm)
      exact ⟨b, hb0, fun _ => hb1⟩
    · exact ⟨fun _ _ _ => 1, fun _ _ => rfl, fun h => absurd h hm⟩
  choose b hb0 hb1 using hexb
  -- the telescoped identity
  have hid : ∀ x : Space d,
      ∑ m ∈ scales, ∑ P ∈ S m, a P * profile d χ (‖x - P.1‖ - P.2) =
        ∑ m ∈ scales, maskedSum d χ a (b m k) (S m) x +
          ∑ i ∈ Finset.range k, ∑ m ∈ scales,
            maskedSum d χ a (fun P u => b m i P u - b m (i + 1) P u) (S m) x := by
    intro x
    calc ∑ m ∈ scales, ∑ P ∈ S m, a P * profile d χ (‖x - P.1‖ - P.2)
        = ∑ m ∈ scales, (maskedSum d χ a (b m k) (S m) x +
            ∑ i ∈ Finset.range k,
              maskedSum d χ a (fun P u => b m i P u - b m (i + 1) P u) (S m) x) :=
          Finset.sum_congr rfl (fun m _ => telescope d χ a (b m) (hb0 m) (S m) x k)
      _ = ∑ m ∈ scales, maskedSum d χ a (b m k) (S m) x +
            ∑ m ∈ scales, ∑ i ∈ Finset.range k,
              maskedSum d χ a (fun P u => b m i P u - b m (i + 1) P u) (S m) x :=
          Finset.sum_add_distrib
      _ = _ := congrArg _ Finset.sum_comm
  have hset : {x : Space d | lam / c ≤ ‖∑ m ∈ scales, ∑ P ∈ S m,
        a P * profile d χ (‖x - P.1‖ - P.2)‖} =
      {x : Space d | lam / c ≤ ‖∑ m ∈ scales, maskedSum d χ a (b m k) (S m) x +
          ∑ i ∈ Finset.range k, ∑ m ∈ scales,
            maskedSum d χ a (fun P u => b m i P u - b m (i + 1) P u) (S m) x‖} := by
    simp only [hid]
  rw [hset]
  have ht : 0 < lam / c := div_pos hlam0 hc
  have ht2 : 0 < lam / c / 2 := by positivity
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have ht3 : 0 < lam / c / 2 / ((k : ℝ) + 1) := div_pos ht2 hk1
  refine (meas_union_two volume
    (fun x : Space d => ∑ m ∈ scales, maskedSum d χ a (b m k) (S m) x)
    (fun x : Space d => ∑ i ∈ Finset.range k, ∑ m ∈ scales,
      maskedSum d χ a (fun P u => b m i P u - b m (i + 1) P u) (S m) x) (lam / c)).trans ?_
  -- the `L^1` piece
  have part1 : volume {x : Space d | lam / c / 2 ≤
        ‖∑ m ∈ scales, maskedSum d χ a (b m k) (S m) x‖} ≤
      ENNReal.ofReal (C3 * C1 * (2 * c) * lam ^ (-pCrit d * (1 - δ)) * wt d scales S) := by
    obtain ⟨A, hA⟩ : ∃ A : ℝ, A = C1 * lam ^ (δ / 2) * mStar d E k := ⟨_, rfl⟩
    have hA' : A = C1 * lam ^ (δ / 2 + -(pCrit d - 1) * (1 - θ)) := by
      rw [hA, hmS, mul_assoc, ← Real.rpow_add hlam0]
    have hA0 : 0 < A := by
      rw [hA']
      exact mul_pos hC1' (Real.rpow_pos_of_pos hlam0 _)
    have hA2 : lam ^ (-2 : ℝ) ≤ A := by
      have e1 : (pCrit d - 1) * (1 - θ) ≤ 1 * 1 :=
        mul_le_mul (by linarith) (by linarith) (by linarith) (by norm_num)
      have e2 : lam ^ (-2 : ℝ) ≤ lam ^ (δ / 2 + -(pCrit d - 1) * (1 - θ)) :=
        Real.rpow_le_rpow_of_exponent_le hlam1 (by linarith)
      have e3 : 0 < lam ^ (δ / 2 + -(pCrit d - 1) * (1 - θ)) := Real.rpow_pos_of_pos hlam0 _
      rw [hA']
      calc lam ^ (-2 : ℝ) ≤ 1 * lam ^ (δ / 2 + -(pCrit d - 1) * (1 - θ)) := by linarith
        _ ≤ _ := mul_le_mul_of_nonneg_right hC1 e3.le
    have hms : ∀ m ∈ scales, AEStronglyMeasurable
        (maskedSum d χ a (b m k) (S m)) (volume : Measure (Space d)) := fun m hm =>
      (maskedSum_measurable d hχ1.continuous a
        (fun P => ((hb1 m hm).2.1 P).1.continuous) (S m)).aestronglyMeasurable
    have hL1 : ∫⁻ x : Space d, ENNReal.ofReal
        ‖∑ m ∈ scales, maskedSum d χ a (b m k) (S m) x‖ ≤
        ENNReal.ofReal (C3 * A * wt d scales S) := by
      refine (lint_sum volume scales (fun m => maskedSum d χ a (b m k) (S m))
        (fun m => C3 * A * (((2 : ℝ) ^ m) ^ (d - 1) * ((S m).card : ℝ))) hms
        (fun _ _ => by positivity) (fun m hm => ?_)).trans (le_of_eq ?_)
      · refine hT3 lam Dk Z A ((2 : ℝ) ^ m) (S m) a (b m k) hlam hDk1 hDk2 hZ1 hZ2 hA2
          (hhigh3 m hm) (hdata m hm).2.1 (ha m hm) (hb1 m hm).2.1 ?_
        rw [hA]
        exact (hb1 m hm).2.2.2
      · rw [← Finset.mul_sum]
        rfl
    have hsall : AEStronglyMeasurable (fun x : Space d =>
        ∑ m ∈ scales, maskedSum d χ a (b m k) (S m) x) volume :=
      Finset.aestronglyMeasurable_fun_sum scales hms
    have hch := cheb volume (fun x : Space d =>
        ∑ m ∈ scales, maskedSum d χ a (b m k) (S m) x) 1 (lam / c / 2)
      (C3 * A * wt d scales S) ht2 (aemeas_ofReal_norm_pow hsall 1)
      (by simpa only [pow_one] using hL1)
    refine hch.trans (ENNReal.ofReal_le_ofReal ?_)
    have e1 : lam ^ (δ / 2 + -(pCrit d - 1) * (1 - θ)) / lam ≤
        lam ^ (-pCrit d * (1 - δ)) := by
      have e2 : lam ^ (δ / 2 + -(pCrit d - 1) * (1 - θ)) / lam =
          lam ^ (δ / 2 + -(pCrit d - 1) * (1 - θ) - 1) := by
        rw [Real.rpow_sub hlam0, Real.rpow_one]
      rw [e2]
      refine Real.rpow_le_rpow_of_exponent_le hlam1 ?_
      have e3 : (pCrit d - 1) * θ ≤ 1 * (δ / 2) :=
        mul_le_mul (by linarith) hk.le hθ0.le (by norm_num)
      have e4 : 1 * δ ≤ pCrit d * δ := mul_le_mul_of_nonneg_right hp1.le hδ.le
      linarith
    calc C3 * A * wt d scales S / (lam / c / 2) ^ 1
        = C3 * C1 * (2 * c) *
            (lam ^ (δ / 2 + -(pCrit d - 1) * (1 - θ)) / lam) * wt d scales S := by
          rw [hA', pow_one]
          field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left e1 (by positivity)) hW
  -- the `L^2` pieces
  have part2 : ∀ i ∈ Finset.range k,
      volume {x : Space d | lam / c / 2 / ((k : ℝ) + 1) ≤ ‖∑ m ∈ scales,
          maskedSum d χ a (fun P u => b m i P u - b m (i + 1) P u) (S m) x‖} ≤
        ENNReal.ofReal (C2 * C1 * (2 * c * ((k : ℝ) + 1)) ^ 2 *
          lam ^ (-pCrit d * (1 - δ)) * wt d scales S) := by
    intro i hi
    have hik : i < k := Finset.mem_range.mp hi
    obtain ⟨A, hA⟩ : ∃ A : ℝ, A = C1 * lam ^ (δ / 2) * E := ⟨_, rfl⟩
    have hA' : A = C1 * lam ^ (δ / 2 + (2 - pCrit d)) := by
      rw [hA, hE, mul_assoc, ← Real.rpow_add hlam0]
    have hA1 : 1 ≤ A := by
      rw [hA']
      have e1 : 1 ≤ lam ^ (δ / 2 + (2 - pCrit d)) := Real.one_le_rpow hlam1 (by linarith)
      calc (1 : ℝ) = 1 * 1 := by norm_num
        _ ≤ _ := mul_le_mul hC1 e1 (by norm_num) hC1'.le
    have hA0 : 0 < A := by linarith
    have hms : ∀ m ∈ scales, AEStronglyMeasurable
        (maskedSum d χ a (fun P u => b m i P u - b m (i + 1) P u) (S m))
        (volume : Measure (Space d)) := fun m hm =>
      (maskedSum_measurable d hχ1.continuous a
        (fun P => ((hb1 m hm).1 i hik P).1.continuous) (S m)).aestronglyMeasurable
    have hL2 := hG2 lam (D i) (X i) A U scales S a
      (fun m P u => b m i P u - b m (i + 1) P u) hlam (hDX i hik).1 (hDX i hik).2.1
      (hDX i hik).2.2 hA1 hU hUlam hhigh2 hdata ha (fun m hm => (hb1 m hm).1 i hik)
      (by
        intro m hm
        rw [hA]
        exact (hb1 m hm).2.2.1 i hik)
    have hsall : AEStronglyMeasurable (fun x : Space d => ∑ m ∈ scales,
        maskedSum d χ a (fun P u => b m i P u - b m (i + 1) P u) (S m) x) volume :=
      Finset.aestronglyMeasurable_fun_sum scales hms
    have hch := cheb volume (fun x : Space d => ∑ m ∈ scales,
        maskedSum d χ a (fun P u => b m i P u - b m (i + 1) P u) (S m) x) 2
      (lam / c / 2 / ((k : ℝ) + 1)) (C2 * A * wt d scales S) ht3
      (aemeas_ofReal_norm_pow hsall 2) hL2
    refine hch.trans (ENNReal.ofReal_le_ofReal ?_)
    have e1 : lam ^ (δ / 2 + (2 - pCrit d)) / lam ^ 2 ≤ lam ^ (-pCrit d * (1 - δ)) := by
      have e2 : lam ^ (δ / 2 + (2 - pCrit d)) / lam ^ 2 =
          lam ^ (δ / 2 + (2 - pCrit d) - (2 : ℕ)) := by
        rw [Real.rpow_sub hlam0, Real.rpow_natCast]
      rw [e2]
      refine Real.rpow_le_rpow_of_exponent_le hlam1 ?_
      have e4 : 1 * δ ≤ pCrit d * δ := mul_le_mul_of_nonneg_right hp1.le hδ.le
      push_cast
      linarith
    calc C2 * A * wt d scales S / (lam / c / 2 / ((k : ℝ) + 1)) ^ 2
        = C2 * C1 * (2 * c * ((k : ℝ) + 1)) ^ 2 *
            (lam ^ (δ / 2 + (2 - pCrit d)) / lam ^ 2) * wt d scales S := by
          rw [hA']
          field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left e1 (by positivity)) hW
  have part2' : volume {x : Space d | lam / c / 2 ≤ ‖∑ i ∈ Finset.range k, ∑ m ∈ scales,
        maskedSum d χ a (fun P u => b m i P u - b m (i + 1) P u) (S m) x‖} ≤
      ENNReal.ofReal ((k : ℝ) * (C2 * C1 * (2 * c * ((k : ℝ) + 1)) ^ 2 *
        lam ^ (-pCrit d * (1 - δ)) * wt d scales S)) := by
    refine (meas_union_sum volume (Finset.range k) (fun i x => ∑ m ∈ scales,
        maskedSum d χ a (fun P u => b m i P u - b m (i + 1) P u) (S m) x) ((k : ℝ) + 1)
      (lam / c / 2) hk1 (by rw [Finset.card_range]; linarith) ht2).trans ?_
    refine (Finset.sum_le_sum part2).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ENNReal.ofReal_mul (Nat.cast_nonneg k), ENNReal.ofReal_natCast]
  refine (add_le_add part1 part2').trans (le_of_eq ?_)
  have hl0 : 0 < lam ^ (-pCrit d * (1 - δ)) := Real.rpow_pos_of_pos hlam0 _
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

/-- **Section 4 (Master distribution estimate for `d ≥ 4`)**:
Proves `MasterDistEst d` for all `d ≥ 4` from `LocalEphiProp d`,
`CriticalAnnularLocalSmoothing d`, `ConeReverseSquareFunction d`,
`SingleScaleProp d`, `SigmaExpansionProp d`, and `FPAsympProp d`. -/
theorem prop_2_4_master_dist_est_high_dim
    (d : ℕ) (hd : 4 ≤ d)
    (hLS : CriticalAnnularLocalSmoothing d)
    (hRS : ConeReverseSquareFunction d)
    (hEphi : LocalEphiProp d)
    (hSS : SingleScaleProp d)
    (hSig : SigmaExpansionProp d)
    (hFP : FPAsympProp d) :
    MasterDistEst d := by
  intro χ hχ1 hχ2 hχ3 δ hδ hδ1
  have hp1 := pCrit_gt_one hd
  have hp2 := pCrit_lt_two hd
  have hp0 : 0 < pCrit d := by linarith
  obtain ⟨K, C1, hK, hC1, h1⟩ :=
    high_scales hd hLS hRS hEphi hSig hχ1 hχ2 hχ3 δ 4 hδ (by norm_num)
  obtain ⟨C2, hC2, h2⟩ := low_scales hd hSS hχ1 hχ2 hχ3 K δ 2 hK hδ (by norm_num)
  obtain ⟨C3, hC3, h3⟩ := fp_error hd hSS hFP hχ1 hχ2 hχ3
  refine ⟨C2 + (4 * C3 + C1), by positivity, ?_⟩
  intro U scales S a lam hU hdata0 ha hlamU
  have hdata : DataOK U scales S := hdata0
  -- size of `lam`
  have hU0 : 0 ≤ 2 * U := by linarith
  have hlam1 : 1 ≤ lam := by
    refine le_trans ?_ hlamU
    exact Real.one_le_rpow (by linarith) (by positivity)
  have hlam0 : 0 < lam := by linarith
  have hUp : 2 * U ≤ lam ^ pCrit d := by
    have e1 := Real.rpow_le_rpow (Real.rpow_nonneg hU0 _) hlamU hp0.le
    rwa [← Real.rpow_mul hU0, div_mul_cancel₀ _ hp0.ne', Real.rpow_one] at e1
  have hU2 : 2 * U ≤ lam ^ 2 := by
    refine hUp.trans ?_
    rw [← Real.rpow_natCast lam 2]
    refine Real.rpow_le_rpow_of_exponent_le hlam1 ?_
    push_cast
    exact hp2.le
  have hlam2 : 2 ≤ lam := by
    by_contra hcon
    have e1 : lam < 2 := not_le.mp hcon
    nlinarith
  have hl0 : 0 < lam ^ (-pCrit d * (1 - δ)) := Real.rpow_pos_of_pos hlam0 _
  have hW := wt_nonneg d scales S
  classical
  -- split the scales at `lam ^ K`
  have hlowsub : ∀ m ∈ scales.filter (fun m => (2 : ℝ) ^ m ≤ lam ^ K), m ∈ scales :=
    fun m hm => (Finset.mem_filter.mp hm).1
  have hhighsub : ∀ m ∈ scales.filter (fun m => ¬ (2 : ℝ) ^ m ≤ lam ^ K), m ∈ scales :=
    fun m hm => (Finset.mem_filter.mp hm).1
  have hhighK : ∀ m ∈ scales.filter (fun m => ¬ (2 : ℝ) ^ m ≤ lam ^ K),
      lam ^ K ≤ (2 : ℝ) ^ m := fun m hm => (not_le.mp (Finset.mem_filter.mp hm).2).le
  have hlamK : lam ≤ lam ^ K := by
    calc lam = lam ^ (1 : ℝ) := (Real.rpow_one lam).symm
      _ ≤ lam ^ K := Real.rpow_le_rpow_of_exponent_le hlam1 hK
  have b1 := h2 U (scales.filter (fun m => (2 : ℝ) ^ m ≤ lam ^ K)) S a lam hlam1
    (fun m hm => hdata m (hlowsub m hm)) (fun m hm => ha m (hlowsub m hm))
    (fun m hm => (Finset.mem_filter.mp hm).2)
  have b2 := h3 U (scales.filter (fun m => ¬ (2 : ℝ) ^ m ≤ lam ^ K)) S a lam (lam / 4)
    hlam1 (by positivity) (fun m hm => hdata m (hhighsub m hm))
    (fun m hm => ha m (hhighsub m hm)) (fun m hm => hlamK.trans (hhighK m hm))
  have b3 := h1 U (scales.filter (fun m => ¬ (2 : ℝ) ^ m ≤ lam ^ K)) S a lam hU hlam2 hU2
    (fun m hm => hdata m (hhighsub m hm)) (fun m hm => ha m (hhighsub m hm)) hhighK
  have w1 := wt_filter_le d scales S (fun m => (2 : ℝ) ^ m ≤ lam ^ K)
  have w2 := wt_filter_le d scales S (fun m => ¬ (2 : ℝ) ^ m ≤ lam ^ K)
  have w2' := wt_nonneg d (scales.filter (fun m => ¬ (2 : ℝ) ^ m ≤ lam ^ K)) S
  have c1 := b1.trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left w1 (mul_nonneg hC2.le hl0.le)))
  have c3 := b3.trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left w2 (mul_nonneg hC1.le hl0.le)))
  have hpow : lam⁻¹ * lam⁻¹ ≤ lam ^ (-pCrit d * (1 - δ)) := by
    have e1 : lam⁻¹ * lam⁻¹ = lam ^ (-2 : ℝ) := by
      rw [show (-2 : ℝ) = -1 + -1 by norm_num, Real.rpow_add hlam0, Real.rpow_neg_one]
    rw [e1]
    refine Real.rpow_le_rpow_of_exponent_le hlam1 ?_
    have e2 : 0 ≤ pCrit d * δ := by positivity
    linarith
  have c2 := b2.trans (ENNReal.ofReal_le_ofReal
    (show C3 / lam * wt d (scales.filter (fun m => ¬ (2 : ℝ) ^ m ≤ lam ^ K)) S / (lam / 4) ≤
        4 * C3 * lam ^ (-pCrit d * (1 - δ)) * wt d scales S by
      calc C3 / lam * wt d (scales.filter (fun m => ¬ (2 : ℝ) ^ m ≤ lam ^ K)) S / (lam / 4)
          = 4 * C3 * (lam⁻¹ * lam⁻¹) *
              wt d (scales.filter (fun m => ¬ (2 : ℝ) ^ m ≤ lam ^ K)) S := by
            field_simp
        _ ≤ 4 * C3 * lam ^ (-pCrit d * (1 - δ)) * wt d scales S :=
            mul_le_mul (mul_le_mul_of_nonneg_left hpow (by positivity)) w2 w2'
              (by positivity)))
  -- the pointwise decomposition
  have hid : ∀ x : Space d, ∑ m ∈ scales, ∑ P ∈ S m, a P * halfWaveAtom χ P x =
      ∑ m ∈ scales.filter (fun m => (2 : ℝ) ^ m ≤ lam ^ K),
          ∑ P ∈ S m, a P * halfWaveAtom χ P x +
        (∑ m ∈ scales.filter (fun m => ¬ (2 : ℝ) ^ m ≤ lam ^ K), ∑ P ∈ S m,
            a P * (halfWaveAtom χ P x - profile d χ (‖x - P.1‖ - P.2)) +
          ∑ m ∈ scales.filter (fun m => ¬ (2 : ℝ) ^ m ≤ lam ^ K), ∑ P ∈ S m,
            a P * profile d χ (‖x - P.1‖ - P.2)) := by
    intro x
    rw [← Finset.sum_filter_add_sum_filter_not scales (fun m => (2 : ℝ) ^ m ≤ lam ^ K)]
    congr 1
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun P _ => ?_)
    ring
  have hset : {x : Space d | lam ≤ ‖∑ m ∈ scales, ∑ P ∈ S m, a P * halfWaveAtom χ P x‖} =
      {x : Space d | lam ≤ ‖∑ m ∈ scales.filter (fun m => (2 : ℝ) ^ m ≤ lam ^ K),
          ∑ P ∈ S m, a P * halfWaveAtom χ P x +
        (∑ m ∈ scales.filter (fun m => ¬ (2 : ℝ) ^ m ≤ lam ^ K), ∑ P ∈ S m,
            a P * (halfWaveAtom χ P x - profile d χ (‖x - P.1‖ - P.2)) +
          ∑ m ∈ scales.filter (fun m => ¬ (2 : ℝ) ^ m ≤ lam ^ K), ∑ P ∈ S m,
            a P * profile d χ (‖x - P.1‖ - P.2))‖} := by
    simp only [hid]
  rw [hset]
  have u1 := meas_union_two (volume : Measure (Space d))
    (fun x => ∑ m ∈ scales.filter (fun m => (2 : ℝ) ^ m ≤ lam ^ K),
      ∑ P ∈ S m, a P * halfWaveAtom χ P x)
    (fun x => ∑ m ∈ scales.filter (fun m => ¬ (2 : ℝ) ^ m ≤ lam ^ K), ∑ P ∈ S m,
        a P * (halfWaveAtom χ P x - profile d χ (‖x - P.1‖ - P.2)) +
      ∑ m ∈ scales.filter (fun m => ¬ (2 : ℝ) ^ m ≤ lam ^ K), ∑ P ∈ S m,
        a P * profile d χ (‖x - P.1‖ - P.2)) lam
  have u2 := meas_union_two (volume : Measure (Space d))
    (fun x => ∑ m ∈ scales.filter (fun m => ¬ (2 : ℝ) ^ m ≤ lam ^ K), ∑ P ∈ S m,
        a P * (halfWaveAtom χ P x - profile d χ (‖x - P.1‖ - P.2)))
    (fun x => ∑ m ∈ scales.filter (fun m => ¬ (2 : ℝ) ^ m ≤ lam ^ K), ∑ P ∈ S m,
        a P * profile d χ (‖x - P.1‖ - P.2)) (lam / 2)
  rw [show lam / 2 / 2 = lam / 4 by ring] at u2
  refine u1.trans ((add_le_add c1 (u2.trans (add_le_add c2 c3))).trans (le_of_eq ?_))
  have n1 : 0 ≤ C2 * lam ^ (-pCrit d * (1 - δ)) * wt d scales S :=
    mul_nonneg (mul_nonneg hC2.le hl0.le) hW
  have n2 : 0 ≤ 4 * C3 * lam ^ (-pCrit d * (1 - δ)) * wt d scales S :=
    mul_nonneg (mul_nonneg (by positivity) hl0.le) hW
  have n3 : 0 ≤ C1 * lam ^ (-pCrit d * (1 - δ)) * wt d scales S :=
    mul_nonneg (mul_nonneg hC1.le hl0.le) hW
  rw [← ENNReal.ofReal_add n2 n3, ← ENNReal.ofReal_add n1 (add_nonneg n2 n3)]
  congr 1
  unfold wt
  ring

end

end ZeroLossLocalSmoothing.Proofs
