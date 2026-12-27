-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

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

/-!
# Section 7: Smoothed Spherical Measures, Continuous `Sph(p, d)`, Unit-Cell Measures,
Hypersurface Graphs, and Global Weighted Local Smoothing

Deduces all four Section-7 consequences from `DiscreteHalfWaveBound d p` (first half of
Theorem 1.1(i)) and `SigmaExpansionProp d`:
1. `thm_1_1_i_spheres_from_halfwave` (§7.1: `DiscreteSphereBound d p`),
2. `cor_7_1_cont_annular` (§7.2: `ContAnnularProp d p`),
3. `thm_1_1_ii_from_cont_annular` (§7.2: Problem 10 / `Sph(p, d)`),
4. `thm_1_1_iii_from_discrete` (§7.3: unit-cell measures & measurable hypersurface graphs),
5. `thm_1_2_ii_from_discrete` (§7.4: global-in-time weighted local smoothing).
-/

@[expose] public section

open Finset MeasureTheory Set
open scoped ENNReal ContDiff Pointwise FourierTransform

namespace ZeroLossLocalSmoothing.Proofs

noncomputable section

/-! ### 0. Elementary Phase, Exponent, Lattice, and Cube Helpers -/

private lemma ePhase_zero : ePhase 0 = 1 := by
  unfold ePhase
  simp

private lemma ePhase_add (s t : ℝ) : ePhase (s + t) = ePhase s * ePhase t := by
  unfold ePhase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma ePhase_conj (t : ℝ) : starRingEnd ℂ (ePhase t) = ePhase (-t) := by
  unfold ePhase
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

private lemma norm_ePhase (t : ℝ) : ‖ePhase t‖ = 1 := by
  unfold ePhase
  rw [Complex.norm_exp]
  have hre : (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ)).re = 0 := by simp
  rw [hre, Real.exp_zero]

private lemma continuous_ePhase : Continuous ePhase := by
  unfold ePhase
  exact Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)

private lemma stronglyMeasurable_finset_sum {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) {f : ι → α → ℂ}
    (hf : ∀ i ∈ s, StronglyMeasurable (f i)) :
    StronglyMeasurable (fun a => ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using stronglyMeasurable_const
  | @insert i s hi ih =>
    have hfi : StronglyMeasurable (f i) := hf i (Finset.mem_insert_self i s)
    have hfs : ∀ j ∈ s, StronglyMeasurable (f j) := fun j hj => hf j (Finset.mem_insert_of_mem hj)
    have heq : (fun a => ∑ j ∈ insert i s, f j a) = fun a => f i a + ∑ j ∈ s, f j a := by
      funext a; exact Finset.sum_insert hi
    rw [heq]
    exact hfi.add (ih hfs)

private lemma sDecay_nonneg {d : ℕ} (hd : 3 ≤ d) : 0 ≤ sDecay d := by
  unfold sDecay
  have hd' : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  linarith

private lemma two_lt_qCrit {d : ℕ} (hd : 3 ≤ d) : 2 < qCrit d := by
  unfold qCrit
  have hd' : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  rw [lt_div_iff₀ (by linarith)]
  linarith

private lemma one_lt_q_of_gt_qCrit {d : ℕ} (hd : 3 ≤ d) {q : ℝ} (hqc : qCrit d < q) :
    1 < q := by
  have h2 := two_lt_qCrit hd
  linarith

private lemma one_lt_conj_exp {q : ℝ} (hq : 1 < q) : 1 < q / (q - 1) := by
  rw [lt_div_iff₀ (by linarith)]
  linarith

private lemma pCrit_lt_two {d : ℕ} (hd : 3 ≤ d) : pCrit d < 2 := by
  unfold pCrit
  have hd' : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  rw [div_lt_iff₀ (by linarith)]
  linarith

private lemma conj_exp_lt_pCrit {d : ℕ} (hd : 3 ≤ d) {q : ℝ} (hqc : qCrit d < q) :
    q / (q - 1) < pCrit d := by
  unfold qCrit pCrit at *
  have hd' : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hq1 : 1 < q := by
    have : (2 : ℝ) < 2 * (d : ℝ) / ((d : ℝ) - 1) := by
      rw [lt_div_iff₀ (by linarith)]; linarith
    linarith
  rw [div_lt_iff₀ (by linarith)] at hqc
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith

private lemma weighted_ls_exponent (d : ℕ) {q : ℝ} (hq : 1 < q) :
    ((d : ℝ) - 1) + (((d : ℝ) - 1) * (1 - q / 2) - sDecay d) * (q / (q - 1)) =
      ((d : ℝ) - 1) * (1 - q / 2) := by
  unfold sDecay
  have hq0 : q - 1 ≠ 0 := by linarith
  field_simp
  ring

private lemma dyadic_low_exp_pos {d : ℕ} (hd : 3 ≤ d) {p : ℝ} (hp1 : 1 < p) :
    0 < (2 : ℝ) + (d : ℝ) / p := by
  have hd' : (0 : ℝ) ≤ (d : ℝ) := by positivity
  have hp0 : (0 : ℝ) < p := by linarith
  have hdiv : 0 ≤ (d : ℝ) / p := div_nonneg hd' hp0.le
  linarith

private lemma dyadic_high_exp_neg {d : ℕ} (hd : 3 ≤ d) {p : ℝ} (hp1 : 1 < p) :
    -2 * (d : ℝ) - 2 + (d : ℝ) / p < 0 := by
  have hd' : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hdiv : (d : ℝ) / p < (d : ℝ) := by
    rw [div_lt_iff₀ (by linarith)]
    nlinarith
  linarith

private def intVec (d : ℕ) (m : Fin d → ℤ) : Space d :=
  (WithLp.equiv 2 (Fin d → ℝ)).symm fun i => (m i : ℝ)

private lemma intVec_apply {d : ℕ} (m : Fin d → ℤ) (i : Fin d) :
    intVec d m i = (m i : ℝ) := rfl

private lemma lattice_param_injective {d : ℕ} (u : Space d) (v : ℝ) :
    Function.Injective (fun p : (Fin d → ℤ) × ℕ => (intVec d p.1 + u, (p.2 : ℝ) + v)) := by
  intro ⟨m₁, n₁⟩ ⟨m₂, n₂⟩ h
  simp only [Prod.mk.injEq] at h
  have hm : m₁ = m₂ := by
    funext i
    have h1 : (intVec d m₁ + u) i = (intVec d m₂ + u) i := congrArg (fun x => x i) h.1
    simp only [PiLp.add_apply, intVec_apply] at h1
    have h2 : (m₁ i : ℝ) = (m₂ i : ℝ) := by linarith
    exact_mod_cast h2
  have hn : n₁ = n₂ := by
    have h2 : (n₁ : ℝ) = (n₂ : ℝ) := by linarith [h.2]
    exact_mod_cast h2
  rw [hm, hn]

private lemma lattice_param_separated {d : ℕ} (u : Space d) (v : ℝ)
    (S : Finset ((Fin d → ℤ) × ℕ)) :
    IsParamSeparated 1 (S.image fun p => (intVec d p.1 + u, (p.2 : ℝ) + v)) := by
  intro P hP Q hQ hne
  rcases Finset.mem_image.mp hP with ⟨⟨m₁, n₁⟩, _, rfl⟩
  rcases Finset.mem_image.mp hQ with ⟨⟨m₂, n₂⟩, _, rfl⟩
  unfold euclidParamNorm
  have hsub1 : (intVec d m₁ + u) - (intVec d m₂ + u) = intVec d m₁ - intVec d m₂ := by abel
  have hsub2 : ((n₁ : ℝ) + v) - ((n₂ : ℝ) + v) = (n₁ : ℝ) - (n₂ : ℝ) := by ring
  change 1 ≤ Real.sqrt (‖(intVec d m₁ + u) - (intVec d m₂ + u)‖ ^ 2 +
    (((n₁ : ℝ) + v) - ((n₂ : ℝ) + v)) ^ 2)
  rw [hsub1, hsub2]
  have hne_pair : m₁ ≠ m₂ ∨ n₁ ≠ n₂ := by
    by_contra h
    push_neg at h
    exact hne (by rw [h.1, h.2])
  have hsq : (1 : ℝ) ≤ ‖intVec d m₁ - intVec d m₂‖ ^ 2 + ((n₁ : ℝ) - (n₂ : ℝ)) ^ 2 := by
    rcases hne_pair with hm | hn
    · have hex : ∃ i : Fin d, m₁ i ≠ m₂ i := by
        by_contra hall
        push_neg at hall
        exact hm (funext hall)
      rcases hex with ⟨i, hi⟩
      have hcoord : (1 : ℝ) ≤ ‖(intVec d m₁ - intVec d m₂) i‖ := by
        rw [PiLp.sub_apply, intVec_apply, intVec_apply, Real.norm_eq_abs]
        rcases lt_or_gt_of_ne hi with hlt | hgt
        · have h1 : (m₁ i : ℝ) + 1 ≤ (m₂ i : ℝ) := by exact_mod_cast (by omega : m₁ i + 1 ≤ m₂ i)
          rw [abs_of_nonpos (by linarith)]
          linarith
        · have h1 : (m₂ i : ℝ) + 1 ≤ (m₁ i : ℝ) := by exact_mod_cast (by omega : m₂ i + 1 ≤ m₁ i)
          rw [abs_of_nonneg (by linarith)]
          linarith
      have hle : (1 : ℝ) ≤ ‖intVec d m₁ - intVec d m₂‖ :=
        le_trans hcoord (PiLp.norm_apply_le (intVec d m₁ - intVec d m₂) i)
      nlinarith
    · have h1 : (1 : ℝ) ≤ |(n₁ : ℝ) - (n₂ : ℝ)| := by
        rcases lt_or_gt_of_ne hn with hlt | hgt
        · have hle : (n₁ : ℝ) + 1 ≤ (n₂ : ℝ) := by exact_mod_cast (by omega : n₁ + 1 ≤ n₂)
          rw [abs_of_nonpos (by linarith)]
          linarith
        · have hle : (n₂ : ℝ) + 1 ≤ (n₁ : ℝ) := by exact_mod_cast (by omega : n₂ + 1 ≤ n₁)
          rw [abs_of_nonneg (by linarith)]
          linarith
      have hsq2 : (1 : ℝ) ≤ ((n₁ : ℝ) - (n₂ : ℝ)) ^ 2 := by
        rw [← sq_abs]
        nlinarith
      nlinarith [sq_nonneg ‖intVec d m₁ - intVec d m₂‖]
  calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
    _ ≤ Real.sqrt (‖intVec d m₁ - intVec d m₂‖ ^ 2 + ((n₁ : ℝ) - (n₂ : ℝ)) ^ 2) :=
        Real.sqrt_le_sqrt hsq

private lemma parity_cubes_separated {d : ℕ} {ν₁ ν₂ : Fin d → ℤ}
    (hpar : ∀ i : Fin d, ν₁ i % 2 = ν₂ i % 2) (hne : ν₁ ≠ ν₂)
    {y₁ y₂ : Space d} (hy₁ : y₁ ∈ unitCube d ν₁) (hy₂ : y₂ ∈ unitCube d ν₂) :
    1 ≤ ‖y₁ - y₂‖ := by
  have hex : ∃ i : Fin d, ν₁ i ≠ ν₂ i := by
    by_contra hall
    push_neg at hall
    exact hne (funext hall)
  rcases hex with ⟨i, hi⟩
  have hpi := hpar i
  have h1 := hy₁ i
  have h2 := hy₂ i
  have hcoord : (1 : ℝ) ≤ ‖(y₁ - y₂) i‖ := by
    rw [PiLp.sub_apply, Real.norm_eq_abs]
    have hgap : ν₁ i + 2 ≤ ν₂ i ∨ ν₂ i + 2 ≤ ν₁ i := by omega
    rcases hgap with hlt | hgt
    · have hcast : (ν₁ i : ℝ) + 2 ≤ (ν₂ i : ℝ) := by exact_mod_cast hlt
      rw [abs_of_nonpos (by linarith)]
      linarith
    · have hcast : (ν₂ i : ℝ) + 2 ≤ (ν₁ i : ℝ) := by exact_mod_cast hgt
      rw [abs_of_nonneg (by linarith)]
      linarith
  exact le_trans hcoord (PiLp.norm_apply_le (y₁ - y₂) i)

private lemma unitCube_pairwiseDisjoint (d : ℕ) :
    Pairwise (fun ν₁ ν₂ : Fin d → ℤ => Disjoint (unitCube d ν₁) (unitCube d ν₂)) := by
  intro ν₁ ν₂ hne
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  apply hne
  funext i
  have h1 := hx₁ i
  have h2 := hx₂ i
  have hlt1 : (ν₁ i : ℝ) < (ν₂ i : ℝ) + 1 := lt_of_le_of_lt h1.1 h2.2
  have hlt2 : (ν₂ i : ℝ) < (ν₁ i : ℝ) + 1 := lt_of_le_of_lt h2.1 h1.2
  have hi1 : ν₁ i < ν₂ i + 1 := by exact_mod_cast hlt1
  have hi2 : ν₂ i < ν₁ i + 1 := by exact_mod_cast hlt2
  omega

private lemma iUnion_unitCube (d : ℕ) :
    (⋃ ν : Fin d → ℤ, unitCube d ν) = Set.univ := by
  ext x
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  exact ⟨fun i => ⌊x i⌋, fun i => ⟨Int.floor_le (x i), Int.lt_floor_add_one (x i)⟩⟩

private lemma continuous_coord {d : ℕ} (i : Fin d) :
    Continuous (fun x : Space d => x i) := by
  have hlip : LipschitzWith 1 (fun x : Space d => x i) := by
    intro x y
    simp only [ENNReal.coe_one, one_mul, edist_dist]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [dist_eq_norm, dist_eq_norm, ← PiLp.sub_apply]
    exact PiLp.norm_apply_le (x - y) i
  exact hlip.continuous

private lemma measurableSet_unitCube (d : ℕ) (ν : Fin d → ℤ) :
    MeasurableSet (unitCube d ν) := by
  have heq : unitCube d ν =
      ⋂ i : Fin d, {x : Space d | (ν i : ℝ) ≤ x i ∧ x i < (ν i : ℝ) + 1} := by
    ext x; simp [unitCube]
  rw [heq]
  exact MeasurableSet.iInter fun i => measurableSet_Ico.preimage (continuous_coord i).measurable

private lemma mem_unitCube_add_intVec {d : ℕ} (m : Fin d → ℤ) (u : Space d) :
    intVec d m + u ∈ unitCube d m ↔ u ∈ unitCube d 0 := by
  simp only [unitCube, Set.mem_setOf_eq, PiLp.add_apply, intVec_apply, Pi.zero_apply,
    Int.cast_zero, zero_add]
  constructor <;> intro h i <;> have hi := h i <;> constructor <;> linarith

private lemma measurable_finset_sum {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) {f : ι → α → ℝ≥0∞}
    (hf : ∀ i ∈ s, Measurable (f i)) :
    Measurable (fun a => ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using measurable_const
  | @insert i s hi ih =>
    have hfi : Measurable (f i) := hf i (Finset.mem_insert_self i s)
    have hfs : ∀ j ∈ s, Measurable (f j) := fun j hj => hf j (Finset.mem_insert_of_mem hj)
    have heq : (fun a => ∑ j ∈ insert i s, f j a) = fun a => f i a + ∑ j ∈ s, f j a := by
      funext a; exact Finset.sum_insert hi
    rw [heq]
    exact hfi.add (ih hfs)

private lemma lintegral_finset_sum_of_measurable {α ι : Type*} [MeasurableSpace α]
    {μ : Measure α} (s : Finset ι) {f : ι → α → ℝ≥0∞}
    (hf : ∀ i ∈ s, Measurable (f i)) :
    ∫⁻ a, ∑ i ∈ s, f i a ∂μ = ∑ i ∈ s, ∫⁻ a, f i a ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hfi : Measurable (f i) := hf i (Finset.mem_insert_self i s)
    have hfs : ∀ j ∈ s, Measurable (f j) := fun j hj => hf j (Finset.mem_insert_of_mem hj)
    simp_rw [Finset.sum_insert hi]
    rw [lintegral_add_left hfi, ih hfs]

private lemma setLIntegral_biUnion_finset_eq {α ι : Type*} [MeasurableSpace α] [Countable ι]
    {μ : Measure α} (s : Finset ι) {t : ι → Set α}
    (hd : Pairwise (fun i j => Disjoint (t i) (t j)))
    (ht : ∀ i ∈ s, MeasurableSet (t i))
    {f : α → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x in ⋃ i ∈ s, t i, f x ∂μ = ∑ i ∈ s, ∫⁻ x in t i, f x ∂μ := by
  classical
  have hmeas_u : MeasurableSet (⋃ i ∈ s, t i) :=
    MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun hi => ht i hi
  rw [← lintegral_indicator hmeas_u]
  have hind : (⋃ i ∈ s, t i).indicator f = fun x => ∑ i ∈ s, (t i).indicator f x := by
    funext x
    by_cases hx : ∃ i ∈ s, x ∈ t i
    · rcases hx with ⟨i, hi, hxi⟩
      have hxmem : x ∈ ⋃ j ∈ s, t j := Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨hi, hxi⟩⟩
      rw [Set.indicator_apply, if_pos hxmem]
      rw [Finset.sum_eq_single i]
      · rw [Set.indicator_apply, if_pos hxi]
      · intro j _ hji
        have hxj : x ∉ t j := fun hxj => Set.disjoint_left.mp (hd hji.symm) hxi hxj
        rw [Set.indicator_apply, if_neg hxj]
      · intro hni; exact absurd hi hni
    · push_neg at hx
      have hxnot : x ∉ ⋃ j ∈ s, t j := by
        simp only [Set.mem_iUnion, exists_prop, not_exists, not_and]
        exact hx
      rw [Set.indicator_apply, if_neg hxnot]
      symm
      exact Finset.sum_eq_zero fun j hj => by rw [Set.indicator_apply, if_neg (hx j hj)]
  rw [hind, lintegral_finset_sum_of_measurable s (fun i hi => hf.indicator (ht i hi))]
  refine Finset.sum_congr rfl fun i hi => ?_
  exact lintegral_indicator (ht i hi) f

private lemma setLIntegral_Ico_shift (n : ℕ) (g : ℝ → ℝ≥0∞) :
    ∫⁻ r in Ico (n : ℝ) ((n : ℝ) + 1), g r = ∫⁻ v in Ico (0 : ℝ) 1, g ((n : ℝ) + v) := by
  rw [← lintegral_indicator measurableSet_Ico, ← lintegral_indicator measurableSet_Ico]
  rw [← lintegral_add_left_eq_self (fun r => (Ico (n : ℝ) ((n : ℝ) + 1)).indicator g r) (n : ℝ)]
  congr 1
  funext v
  simp only [Set.indicator_apply, Set.mem_Ico]
  have hiff : ((n : ℝ) ≤ (n : ℝ) + v ∧ (n : ℝ) + v < (n : ℝ) + 1) ↔ (0 ≤ v ∧ v < 1) := by
    constructor <;> intro h <;> constructor <;> linarith
  by_cases hv : 0 ≤ v ∧ v < 1
  · rw [if_pos (hiff.mpr hv), if_pos hv]
  · rw [if_neg (mt hiff.mp hv), if_neg hv]

private lemma setLIntegral_unitCube_shift {d : ℕ} (m : Fin d → ℤ) (g : Space d → ℝ≥0∞) :
    ∫⁻ y in unitCube d m, g y = ∫⁻ u in unitCube d 0, g (intVec d m + u) := by
  classical
  rw [← lintegral_indicator (measurableSet_unitCube d m),
      ← lintegral_indicator (measurableSet_unitCube d 0)]
  rw [← lintegral_add_left_eq_self (fun y => (unitCube d m).indicator g y) (intVec d m)]
  congr 1
  funext u
  by_cases hu : u ∈ unitCube d 0
  · simp [Set.indicator_apply, (mem_unitCube_add_intVec m u).mpr hu, hu]
  · simp [Set.indicator_apply, mt (mem_unitCube_add_intVec m u).mp hu, hu]

private lemma volume_unitCube_zero (d : ℕ) : volume (unitCube d 0) = 1 := by
  have hmp := PiLp.volume_preserving_ofLp (Fin d)
  have hpre : unitCube d 0 =
      (@WithLp.ofLp 2 (Fin d → ℝ)) ⁻¹' Set.univ.pi (fun _ : Fin d => Ico (0 : ℝ) 1) := by
    ext x
    simp only [unitCube, Set.mem_setOf_eq, Set.mem_preimage, Set.mem_pi, Set.mem_univ,
      forall_true_left, Set.mem_Ico, Pi.zero_apply, Int.cast_zero, zero_add]
  rw [hpre, hmp.measure_preimage (MeasurableSet.univ_pi fun _ => measurableSet_Ico).nullMeasurableSet]
  rw [MeasureTheory.volume_pi_pi]
  simp [Real.volume_Ico]

private lemma volume_unitCube {d : ℕ} (m : Fin d → ℤ) : volume (unitCube d m) = 1 := by
  calc volume (unitCube d m)
      = ∫⁻ _ in unitCube d m, (1 : ℝ≥0∞) := by
        rw [lintegral_const, Measure.restrict_apply_univ, one_mul]
    _ = ∫⁻ _ in unitCube d 0, (1 : ℝ≥0∞) := setLIntegral_unitCube_shift m (fun _ => 1)
    _ = 1 := by rw [lintegral_const, Measure.restrict_apply_univ, one_mul, volume_unitCube_zero]

private lemma ae_prod_swap_eq {d : ℕ} {h h₀ : Space d × ℝ → ℂ}
    (hae : h =ᵐ[volume.prod volume] h₀) :
    ∀ᵐ r ∂volume, ∀ᵐ y ∂volume, h (y, r) = h₀ (y, r) := by
  classical
  let S : Set (Space d × ℝ) := {p : Space d × ℝ | h p ≠ h₀ p}
  let N : Set (Space d × ℝ) := toMeasurable (volume.prod volume) S
  have hN_meas : MeasurableSet N := measurableSet_toMeasurable _ S
  have hSN : S ⊆ N := subset_toMeasurable _ S
  have hN_vol : (volume.prod volume) N = 0 := by
    rw [measure_toMeasurable S]
    exact ae_iff.mp hae
  let F : Space d × ℝ → ℝ≥0∞ := N.indicator (fun _ => (1 : ℝ≥0∞))
  have hF_meas : Measurable F := measurable_const.indicator hN_meas
  have hzero : ∫⁻ r : ℝ, ∫⁻ y : Space d, F (y, r) = 0 := by
    rw [← lintegral_lintegral_swap (f := fun y r => F (y, r)) hF_meas.aemeasurable]
    rw [← lintegral_prod F hF_meas.aemeasurable]
    rw [lintegral_indicator hN_meas, lintegral_const, Measure.restrict_apply_univ, hN_vol,
      mul_zero]
  have hae_r : ∀ᵐ r ∂volume, ∫⁻ y : Space d, F (y, r) = 0 :=
    (lintegral_eq_zero_iff hF_meas.lintegral_prod_left').mp hzero
  filter_upwards [hae_r] with r hr
  have hFr_meas : Measurable (fun y : Space d => F (y, r)) :=
    hF_meas.comp ((continuous_id : Continuous (fun y : Space d => y)).prodMk continuous_const).measurable
  have hae_y : ∀ᵐ y ∂volume, F (y, r) = 0 := (lintegral_eq_zero_iff hFr_meas).mp hr
  filter_upwards [hae_y] with y hy
  by_contra hne
  have h1 : F (y, r) = 1 := by simp [F, Set.indicator_apply, hSN hne]
  rw [h1] at hy
  exact one_ne_zero hy

private lemma setIntegral_biUnion_finset_aux {α ι : Type*} [MeasurableSpace α] [Countable ι]
    {μ : Measure α} (s : Finset ι) {t : ι → Set α}
    (hdisj : Pairwise (fun i j => Disjoint (t i) (t j)))
    (ht : ∀ i ∈ s, MeasurableSet (t i))
    {f : α → ℂ} (hf : ∀ i ∈ s, IntegrableOn f (t i) μ) :
    IntegrableOn f (⋃ i ∈ s, t i) μ ∧
      ∫ x in ⋃ i ∈ s, t i, f x ∂μ = ∑ i ∈ s, ∫ x in t i, f x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [integrableOn_empty]
  | @insert i s his ih =>
    have hih := ih (fun j hj => ht j (Finset.mem_insert_of_mem hj))
      (fun j hj => hf j (Finset.mem_insert_of_mem hj))
    have hunion : (⋃ j ∈ insert i s, t j) = t i ∪ ⋃ j ∈ s, t j := by
      ext x; simp [Set.mem_iUnion]
    have hdisj_u : Disjoint (t i) (⋃ j ∈ s, t j) := by
      rw [Set.disjoint_iUnion_right]
      intro j
      rw [Set.disjoint_iUnion_right]
      intro hjs
      exact hdisj (fun h => his (h ▸ hjs))
    have hmeas_u : MeasurableSet (⋃ j ∈ s, t j) :=
      MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun hj =>
        ht j (Finset.mem_insert_of_mem hj)
    have hi_int : IntegrableOn f (t i) μ := hf i (Finset.mem_insert_self i s)
    refine ⟨?_, ?_⟩
    · rw [hunion]
      exact hi_int.union hih.1
    · rw [hunion, setIntegral_union hdisj_u hmeas_u hi_int hih.1, Finset.sum_insert his, hih.2]

private lemma setIntegral_Ico_shift (n : ℕ) (f : ℝ → ℂ) :
    ∫ r in Ico (n : ℝ) ((n : ℝ) + 1), f r = ∫ v in Ico (0 : ℝ) 1, f ((n : ℝ) + v) := by
  rw [← integral_indicator measurableSet_Ico, ← integral_indicator measurableSet_Ico]
  rw [← integral_add_left_eq_self (fun r => (Ico (n : ℝ) ((n : ℝ) + 1)).indicator f r) (n : ℝ)]
  congr 1; funext v
  simp only [Set.indicator_apply, Set.mem_Ico]
  have hiff : ((n : ℝ) ≤ (n : ℝ) + v ∧ (n : ℝ) + v < (n : ℝ) + 1) ↔ (0 ≤ v ∧ v < 1) := by
    constructor <;> intro h <;> constructor <;> linarith
  by_cases hv : 0 ≤ v ∧ v < 1
  · rw [if_pos (hiff.mpr hv), if_pos hv]
  · rw [if_neg (mt hiff.mp hv), if_neg hv]

private lemma setIntegral_unitCube_shift {d : ℕ} (m : Fin d → ℤ) (f : Space d → ℂ) :
    ∫ y in unitCube d m, f y = ∫ u in unitCube d 0, f (intVec d m + u) := by
  classical
  rw [← integral_indicator (measurableSet_unitCube d m),
      ← integral_indicator (measurableSet_unitCube d 0)]
  rw [← integral_add_left_eq_self (fun y => (unitCube d m).indicator f y) (intVec d m)]
  congr 1; funext u
  by_cases hu : u ∈ unitCube d 0
  · simp [Set.indicator_apply, (mem_unitCube_add_intVec m u).mpr hu, hu]
  · simp [Set.indicator_apply, mt (mem_unitCube_add_intVec m u).mp hu, hu]

private def projFirst (d : ℕ) (x : Space d) : Space (d - 1) :=
  (WithLp.equiv 2 (Fin (d - 1) → ℝ)).symm fun j : Fin (d - 1) =>
    x ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.sub_le d 1)⟩

private lemma projFirst_embedGraph (d : ℕ) (Γ : Space (d - 1) → ℝ) (u : Space (d - 1)) :
    projFirst d (embedGraph d Γ u) = u := by
  ext j
  change (if h : j.val < d - 1 then u ⟨j.val, h⟩ else Γ u) = u j
  simp [j.isLt]

private def toSpaceLinearMap (d : ℕ) : (Fin d → ℝ) →ₗ[ℝ] Space d where
  toFun := (WithLp.equiv 2 (Fin d → ℝ)).symm
  map_add' _ _ := by ext i; rfl
  map_smul' _ _ := by ext i; rfl

private def projFirstLinearMap (d : ℕ) : Space d →ₗ[ℝ] Space (d - 1) where
  toFun := projFirst d
  map_add' _ _ := by ext j; rfl
  map_smul' _ _ := by ext j; rfl

private lemma continuous_projFirst (d : ℕ) : Continuous (projFirst d) :=
  (projFirstLinearMap d).continuous_of_finiteDimensional

private lemma measurable_embedGraph (d : ℕ) (Γ : Space (d - 1) → ℝ) (hΓ : Measurable Γ) :
    Measurable (embedGraph d Γ) := by
  have hpi : Measurable (fun u : Space (d - 1) => fun i : Fin d =>
      if h : i.val < d - 1 then u ⟨i.val, h⟩ else Γ u) := by
    rw [measurable_pi_iff]
    intro i
    by_cases h : i.val < d - 1
    · simpa only [dif_pos h] using (continuous_coord ⟨i.val, h⟩).measurable
    · simpa only [dif_neg h] using hΓ
  exact (toSpaceLinearMap d).continuous_of_finiteDimensional.measurable.comp hpi

private lemma integrable_finset_sum_of_integrable {α ι : Type*} [MeasurableSpace α]
    {μ : Measure α} (s : Finset ι) {f : ι → α → ℂ}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun a => ∑ i ∈ s, f i a) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using integrable_zero α ℂ μ
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

private lemma integral_finset_sum_of_integrable {α ι : Type*} [MeasurableSpace α]
    {μ : Measure α} (s : Finset ι) {f : ι → α → ℂ}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ a, ∑ i ∈ s, f i a ∂μ = ∑ i ∈ s, ∫ a, f i a ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hfi : Integrable (f i) μ := hf i (Finset.mem_insert_self i s)
    have hfs : ∀ j ∈ s, Integrable (f j) μ := fun j hj => hf j (Finset.mem_insert_of_mem hj)
    simp_rw [Finset.sum_insert hi]
    rw [integral_add hfi (integrable_finset_sum_of_integrable s hfs), ih hfs]

private lemma integral_ofReal_smul_measure {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {r : ℝ} (hr : 0 ≤ r) (f : α → ℂ) :
    ∫ a, f a ∂(ENNReal.ofReal r • μ) = r • ∫ a, f a ∂μ := by
  let c : NNReal := ⟨r, hr⟩
  have hc : ENNReal.ofReal r = (c : ℝ≥0∞) := ENNReal.ofReal_eq_coe_nnreal hr
  rw [hc]
  change ∫ a, f a ∂(c • μ) = r • ∫ a, f a ∂μ
  rw [integral_smul_nnreal_measure, NNReal.smul_def]
  rfl

private lemma exists_Ioo_bounds_of_compact_subset_Ioi {χ : ℝ → ℂ}
    (hχ_cpt : HasCompactSupport χ) (hχ_supp : tsupport χ ⊆ Ioi (0 : ℝ)) :
    ∃ a b : ℝ, 0 < a ∧ a < b ∧ tsupport χ ⊆ Ioo a b := by
  by_cases hne : (tsupport χ).Nonempty
  · obtain ⟨m, hm_mem, hm_min⟩ := hχ_cpt.exists_isMinOn hne continuous_id.continuousOn
    obtain ⟨M, hM_mem, hM_max⟩ := hχ_cpt.exists_isMaxOn hne continuous_id.continuousOn
    have hm_pos : 0 < m := hχ_supp hm_mem
    have hm_le_M : m ≤ M := hm_min hM_mem
    refine ⟨m / 2, M + 1, by linarith, by linarith, ?_⟩
    intro x hx
    have h1 : m ≤ x := hm_min hx
    have h2 : x ≤ M := hM_max hx
    exact ⟨by linarith, by linarith⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    exact ⟨1, 2, by norm_num, by norm_num, by rw [hne]; exact Set.empty_subset _⟩

/-! ### 1. Shared Analytic Building Blocks (Lp Triangle, Young, Cutoffs, Series) -/

private lemma eLpNorm_add_le_of_one_lt {d : ℕ} {p : ℝ} (hp1 : 1 < p)
    {f g : Space d → ℂ}
    (hf : AEStronglyMeasurable f volume) (hg : AEStronglyMeasurable g volume) :
    eLpNorm (fun x => f x + g x) (ENNReal.ofReal p) volume ≤
      eLpNorm f (ENNReal.ofReal p) volume + eLpNorm g (ENNReal.ofReal p) volume := by
  have hp1' : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hp1.le
  change eLpNorm (f + g) (ENNReal.ofReal p) volume ≤ _
  exact eLpNorm_add_le hp1'

private lemma ofReal_norm_eq_enorm' (z : ℂ) : ENNReal.ofReal ‖z‖ = ‖z‖ₑ := by
  rw [← coe_nnnorm, ENNReal.ofReal_coe_nnreal]
  rfl

private lemma enorm_integral_le_lintegral_enorm' {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (g : α → ℂ) : ‖∫ a, g a ∂μ‖ₑ ≤ ∫⁻ a, ‖g a‖ₑ ∂μ := by
  by_cases hg : Integrable g μ
  · calc ‖∫ a, g a ∂μ‖ₑ
        = ENNReal.ofReal ‖∫ a, g a ∂μ‖ := (ofReal_norm_eq_enorm' _).symm
      _ ≤ ENNReal.ofReal (∫ a, ‖g a‖ ∂μ) :=
          ENNReal.ofReal_le_ofReal (norm_integral_le_integral_norm g)
      _ = ∫⁻ a, ENNReal.ofReal ‖g a‖ ∂μ :=
          ofReal_integral_eq_lintegral_ofReal hg.norm (ae_of_all _ fun a => norm_nonneg _)
      _ = ∫⁻ a, ‖g a‖ₑ ∂μ := by simp_rw [ofReal_norm_eq_enorm']
  · rw [integral_undef hg, ← ofReal_norm_eq_enorm', norm_zero, ENNReal.ofReal_zero]
    exact zero_le

private lemma holderConjugate_div {p : ℝ} (hp1 : 1 < p) :
    p.HolderConjugate (p / (p - 1)) := by
  rw [Real.holderConjugate_iff]
  refine ⟨hp1, ?_⟩
  have h1 : p - 1 ≠ 0 := by linarith
  have h2 : p ≠ 0 := by linarith
  field_simp
  ring

private lemma lintegral_rpow_le_of_measure_le_one {α : Type*} [MeasurableSpace α]
    {μ : Measure α} (hμ : μ Set.univ ≤ 1)
    {p : ℝ} (hp1 : 1 < p) {f : α → ℝ≥0∞} (hf : AEMeasurable f μ) :
    (∫⁻ a, f a ∂μ) ^ p ≤ ∫⁻ a, f a ^ p ∂μ := by
  have hp0 : 0 < p := by linarith
  by_cases hμ0 : μ Set.univ = 0
  · have hμ_zero : μ = 0 := Measure.measure_univ_eq_zero.mp hμ0
    simp [hμ_zero, ENNReal.zero_rpow_of_pos hp0]
  by_cases htop : (∫⁻ a, f a ^ p ∂μ) = ⊤
  · rw [htop]; exact le_top
  by_cases hzero : (∫⁻ a, f a ^ p ∂μ) = 0
  · have hae : f =ᵐ[μ] 0 := ENNReal.ae_eq_zero_of_lintegral_rpow_eq_zero hp0.le hf hzero
    rw [lintegral_congr_ae hae]
    simp [ENNReal.zero_rpow_of_pos hp0]
  let q : ℝ := p / (p - 1)
  have hpq : p.HolderConjugate q := holderConjugate_div hp1
  have hq0 : 0 < q := hpq.symm.pos
  let g : α → ℝ≥0∞ := fun _ => 1
  have hg_int : ∫⁻ a, g a ^ q ∂μ = μ Set.univ := by
    simp only [g, ENNReal.one_rpow, lintegral_const, one_mul]
  have hg_nontop : ∫⁻ a, g a ^ q ∂μ ≠ ⊤ := by
    rw [hg_int]
    exact ne_top_of_le_ne_top ENNReal.one_ne_top hμ
  have hg_nonzero : ∫⁻ a, g a ^ q ∂μ ≠ 0 := by
    rw [hg_int]
    exact hμ0
  have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq_of_ne_zero_of_ne_top
    hpq hf htop hg_nontop hzero hg_nonzero
  have hfg : (∫⁻ a, (f * g) a ∂μ) = ∫⁻ a, f a ∂μ := by
    refine lintegral_congr fun a => ?_
    simp [g]
  rw [hfg, hg_int] at hhold
  have hle1 : (μ Set.univ) ^ (1 / q) ≤ 1 := by
    calc (μ Set.univ) ^ (1 / q)
        ≤ (1 : ℝ≥0∞) ^ (1 / q) := ENNReal.rpow_le_rpow hμ (by positivity)
      _ = 1 := ENNReal.one_rpow _
  have hlin : ∫⁻ a, f a ∂μ ≤ (∫⁻ a, f a ^ p ∂μ) ^ (1 / p) :=
    calc ∫⁻ a, f a ∂μ
        ≤ (∫⁻ a, f a ^ p ∂μ) ^ (1 / p) * (μ Set.univ) ^ (1 / q) := hhold
      _ ≤ (∫⁻ a, f a ^ p ∂μ) ^ (1 / p) * 1 := mul_le_mul' le_rfl hle1
      _ = (∫⁻ a, f a ^ p ∂μ) ^ (1 / p) := mul_one _
  have hpow := ENNReal.rpow_le_rpow hlin hp0.le
  rw [one_div, ENNReal.rpow_inv_rpow hp0.ne'] at hpow
  exact hpow

private lemma iSup_rpow_eq_of_pos {ι : Type*} (a : ι → ℝ≥0∞) {p : ℝ} (hp0 : 0 < p) :
    (⨆ i, a i) ^ p = ⨆ i, (a i) ^ p := by
  refine le_antisymm ?_ (iSup_le fun i => ENNReal.rpow_le_rpow (le_iSup a i) hp0.le)
  have hle : (⨆ i, a i) ≤ (⨆ i, (a i) ^ p) ^ p⁻¹ := by
    refine iSup_le fun i => ?_
    calc a i = ((a i) ^ p) ^ p⁻¹ := (ENNReal.rpow_rpow_inv hp0.ne' (a i)).symm
      _ ≤ (⨆ j, (a j) ^ p) ^ p⁻¹ :=
          ENNReal.rpow_le_rpow (le_iSup (fun j => (a j) ^ p) i) (by positivity)
  calc (⨆ i, a i) ^ p
      ≤ ((⨆ i, (a i) ^ p) ^ p⁻¹) ^ p := ENNReal.rpow_le_rpow hle hp0.le
    _ = ⨆ i, (a i) ^ p := ENNReal.rpow_inv_rpow hp0.ne' _

private lemma eLpNorm_tsum_le_of_one_lt {d : ℕ} {p : ℝ} (hp1 : 1 < p)
    {F : ℤ → Space d → ℂ}
    (hF_meas : ∀ l : ℤ, AEStronglyMeasurable (F l) volume) :
    eLpNorm (fun x => ∑' l : ℤ, F l x) (ENNReal.ofReal p) volume ≤
      ∑' l : ℤ, eLpNorm (F l) (ENNReal.ofReal p) volume := by
  have hp0 : 0 < p := by linarith
  have hp0_e : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  have hp_top_e : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  let B : ℝ≥0∞ := ∑' l : ℤ, eLpNorm (F l) (ENNReal.ofReal p) volume
  by_cases hB_top : B = ⊤
  · change eLpNorm (fun x => ∑' l : ℤ, F l x) (ENNReal.ofReal p) volume ≤ B
    rw [hB_top]
    exact le_top
  let F_m : ℤ → Space d → ℂ := fun l => (hF_meas l).mk (F l)
  have hFm_sm : ∀ l : ℤ, StronglyMeasurable (F_m l) := fun l => (hF_meas l).stronglyMeasurable_mk
  have hFm_ae : ∀ l : ℤ, F l =ᵐ[volume] F_m l := fun l => (hF_meas l).ae_eq_mk
  have hae_all : ∀ᵐ x ∂volume, ∀ l : ℤ, F l x = F_m l x := ae_all_iff.mpr hFm_ae
  have htsum_ae : (fun x => ∑' l : ℤ, F l x) =ᵐ[volume] (fun x => ∑' l : ℤ, F_m l x) := by
    filter_upwards [hae_all] with x hx
    simp_rw [hx]
  rw [eLpNorm_congr_ae htsum_ae]
  have hFm_enorm_meas : ∀ l : ℤ, Measurable (fun x : Space d => ‖F_m l x‖ₑ) := fun l => by
    have heq : (fun x : Space d => ‖F_m l x‖ₑ) = fun x => ENNReal.ofReal ‖F_m l x‖ := by
      funext x; exact (ofReal_norm_eq_enorm' _).symm
    rw [heq]
    exact ENNReal.continuous_ofReal.measurable.comp (continuous_norm.measurable.comp (hFm_sm l).measurable)
  let s : ℕ → Finset ℤ := fun N => Finset.Icc (-(N : ℤ)) (N : ℤ)
  let g : ℕ → Space d → ℝ≥0∞ := fun N x => ∑ l ∈ s N, ‖F_m l x‖ₑ
  have hg_meas : ∀ N : ℕ, Measurable (g N) := fun N =>
    measurable_finset_sum (s N) fun l _ => hFm_enorm_meas l
  have hg_mono : Monotone g := by
    intro N₁ N₂ hN x
    refine Finset.sum_le_sum_of_subset ?_
    intro l hl
    simp only [s, Finset.mem_Icc] at hl ⊢
    omega
  have hg_iSup : ∀ x : Space d, ⨆ N : ℕ, g N x = ∑' l : ℤ, ‖F_m l x‖ₑ := by
    intro x
    refine le_antisymm (iSup_le fun N => ENNReal.sum_le_tsum (s N)) ?_
    rw [ENNReal.tsum_eq_iSup_sum]
    refine iSup_le fun t => ?_
    let N : ℕ := t.sup Int.natAbs
    have hsub : t ⊆ s N := by
      intro l hl
      have hle : l.natAbs ≤ N := Finset.le_sup (f := Int.natAbs) hl
      simp only [s, Finset.mem_Icc]
      omega
    exact le_trans (Finset.sum_le_sum_of_subset hsub) (le_iSup (fun N => g N x) N)
  have hfin_lp : ∀ t : Finset ℤ,
      (∫⁻ x : Space d, (∑ l ∈ t, ‖F_m l x‖ₑ) ^ p) ^ (1 / p) ≤
        ∑ l ∈ t, eLpNorm (F l) (ENNReal.ofReal p) volume := by
    classical
    intro t
    induction t using Finset.induction_on with
    | empty =>
      have h1p : 0 < 1 / p := one_div_pos.mpr hp0
      simp only [Finset.sum_empty, ENNReal.zero_rpow_of_pos hp0, lintegral_zero,
        ENNReal.zero_rpow_of_pos h1p, le_refl]
    | @insert l t hlt ih =>
      simp_rw [Finset.sum_insert hlt]
      have h1 : (∫⁻ x : Space d, (‖F_m l x‖ₑ + ∑ j ∈ t, ‖F_m j x‖ₑ) ^ p) ^ (1 / p) ≤
          (∫⁻ x : Space d, ‖F_m l x‖ₑ ^ p) ^ (1 / p) +
          (∫⁻ x : Space d, (∑ j ∈ t, ‖F_m j x‖ₑ) ^ p) ^ (1 / p) :=
        ENNReal.lintegral_Lp_add_le (hFm_enorm_meas l).aemeasurable
          (measurable_finset_sum t fun j _ => hFm_enorm_meas j).aemeasurable hp1.le
      have hFl : (∫⁻ x : Space d, ‖F_m l x‖ₑ ^ p) ^ (1 / p) = eLpNorm (F l) (ENNReal.ofReal p) volume := by
        rw [eLpNorm_congr_ae (hFm_ae l), eLpNorm_eq_eLpNorm' hp0_e hp_top_e (hFm_sm l).aestronglyMeasurable,
            ENNReal.toReal_ofReal hp0.le]
        rfl
      rw [hFl] at h1
      exact le_trans h1 (add_le_add le_rfl ih)
  have hN_le : ∀ N : ℕ, ∫⁻ x : Space d, (g N x) ^ p ≤ B ^ p := by
    intro N
    have h1 : (∫⁻ x : Space d, (g N x) ^ p) ^ (1 / p) ≤ B :=
      le_trans (hfin_lp (s N)) (ENNReal.sum_le_tsum (s N))
    have h2 := ENNReal.rpow_le_rpow h1 hp0.le
    rw [one_div, ENNReal.rpow_inv_rpow hp0.ne'] at h2
    exact h2
  have hmono_p : Monotone (fun N : ℕ => fun x : Space d => (g N x) ^ p) :=
    fun N₁ N₂ hN x => ENNReal.rpow_le_rpow (hg_mono hN x) hp0.le
  have hlint_le : ∫⁻ x : Space d, (∑' l : ℤ, ‖F_m l x‖ₑ) ^ p ≤ B ^ p := by
    calc ∫⁻ x : Space d, (∑' l : ℤ, ‖F_m l x‖ₑ) ^ p
        = ∫⁻ x : Space d, (⨆ N : ℕ, g N x) ^ p := by simp_rw [← hg_iSup]
      _ = ∫⁻ x : Space d, ⨆ N : ℕ, (g N x) ^ p := by
          congr 1; funext x; exact iSup_rpow_eq_of_pos (fun N => g N x) hp0
      _ = ⨆ N : ℕ, ∫⁻ x : Space d, (g N x) ^ p :=
          lintegral_iSup (fun N => (hg_meas N).pow_const p) hmono_p
      _ ≤ B ^ p := iSup_le hN_le
  have hBp_ne_top : B ^ p ≠ ⊤ := by
    intro h
    rw [ENNReal.rpow_eq_top_iff] at h
    rcases h with ⟨_, hlt⟩ | ⟨htop, _⟩
    · linarith
    · exact hB_top htop
  have hlint_ne_top : (∫⁻ x : Space d, (∑' l : ℤ, ‖F_m l x‖ₑ) ^ p) ≠ ⊤ :=
    ne_top_of_le_ne_top hBp_ne_top hlint_le
  have hmeas_tsum_p : Measurable (fun x : Space d => (∑' l : ℤ, ‖F_m l x‖ₑ) ^ p) := by
    have heq : (fun x : Space d => (∑' l : ℤ, ‖F_m l x‖ₑ) ^ p) =
        fun x => ⨆ N : ℕ, (g N x) ^ p := by
      funext x; rw [← hg_iSup, iSup_rpow_eq_of_pos (fun N => g N x) hp0]
    rw [heq]
    exact Measurable.iSup fun N => (hg_meas N).pow_const p
  have hae_fin_p : ∀ᵐ x ∂volume, (∑' l : ℤ, ‖F_m l x‖ₑ) ^ p < ⊤ :=
    ae_lt_top hmeas_tsum_p hlint_ne_top
  have hs_tendsto : Filter.Tendsto s Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro t
    refine ⟨t.sup Int.natAbs, fun N hN l hl => ?_⟩
    have hle : l.natAbs ≤ t.sup Int.natAbs := Finset.le_sup (f := Int.natAbs) hl
    simp only [s, Finset.mem_Icc]
    omega
  have hae_conv : ∀ᵐ x ∂volume,
      Filter.Tendsto (fun N : ℕ => ∑ l ∈ s N, F_m l x) Filter.atTop (nhds (∑' l : ℤ, F_m l x)) ∧
      ‖∑' l : ℤ, F_m l x‖ₑ ≤ ∑' l : ℤ, ‖F_m l x‖ₑ := by
    filter_upwards [hae_fin_p] with x hx
    have hx_lt : (∑' l : ℤ, ‖F_m l x‖ₑ) < ⊤ := by
      by_contra h
      rw [not_lt, top_le_iff] at h
      rw [h, ENNReal.top_rpow_of_pos hp0] at hx
      exact lt_irrefl _ hx
    have hsum_norm : Summable (fun l : ℤ => ‖F_m l x‖) := by
      refine summable_of_sum_le (c := (∑' l : ℤ, ‖F_m l x‖ₑ).toReal) (fun l => norm_nonneg _) fun t => ?_
      have h1 : ENNReal.ofReal (∑ l ∈ t, ‖F_m l x‖) ≤ ∑' l : ℤ, ‖F_m l x‖ₑ := by
        rw [ENNReal.ofReal_sum_of_nonneg fun l _ => norm_nonneg _]
        simp_rw [ofReal_norm_eq_enorm']
        exact ENNReal.sum_le_tsum t
      have h2 : ENNReal.ofReal (∑ l ∈ t, ‖F_m l x‖) ≤ ENNReal.ofReal (∑' l : ℤ, ‖F_m l x‖ₑ).toReal := by
        rwa [ENNReal.ofReal_toReal hx_lt.ne]
      exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp h2
    have hsum_F : Summable (fun l : ℤ => F_m l x) := Summable.of_norm hsum_norm
    have hhas : Filter.Tendsto (fun t : Finset ℤ => ∑ l ∈ t, F_m l x) Filter.atTop
        (nhds (∑' l : ℤ, F_m l x)) := hsum_F.hasSum
    have htend : Filter.Tendsto (fun N : ℕ => ∑ l ∈ s N, F_m l x) Filter.atTop
        (nhds (∑' l : ℤ, F_m l x)) :=
      hhas.comp hs_tendsto
    refine ⟨htend, ?_⟩
    have htend_e : Filter.Tendsto (fun N : ℕ => ENNReal.ofReal ‖∑ l ∈ s N, F_m l x‖)
        Filter.atTop (nhds (ENNReal.ofReal ‖∑' l : ℤ, F_m l x‖)) :=
      (ENNReal.continuous_ofReal.comp continuous_norm).continuousAt.tendsto.comp htend
    rw [← ofReal_norm_eq_enorm']
    refine le_of_tendsto' htend_e fun N => ?_
    calc ENNReal.ofReal ‖∑ l ∈ s N, F_m l x‖
        ≤ ENNReal.ofReal (∑ l ∈ s N, ‖F_m l x‖) := ENNReal.ofReal_le_ofReal (norm_sum_le _ _)
      _ = ∑ l ∈ s N, ENNReal.ofReal ‖F_m l x‖ :=
          ENNReal.ofReal_sum_of_nonneg fun l _ => norm_nonneg _
      _ = ∑ l ∈ s N, ‖F_m l x‖ₑ := by simp_rw [ofReal_norm_eq_enorm']
      _ ≤ ∑' l : ℤ, ‖F_m l x‖ₑ := ENNReal.sum_le_tsum (s N)
  have htsum_aesm : AEStronglyMeasurable (fun x : Space d => ∑' l : ℤ, F_m l x) volume :=
    aestronglyMeasurable_of_tendsto_ae Filter.atTop
      (fun N => (stronglyMeasurable_finset_sum (s N) fun l _ => hFm_sm l).aestronglyMeasurable)
      (hae_conv.mono fun _ h => h.1)
  rw [eLpNorm_eq_eLpNorm' hp0_e hp_top_e htsum_aesm, ENNReal.toReal_ofReal hp0.le]
  calc eLpNorm' (fun x : Space d => ∑' l : ℤ, F_m l x) p volume
      = (∫⁻ x : Space d, ‖∑' l : ℤ, F_m l x‖ₑ ^ p) ^ (1 / p) := rfl
    _ ≤ (∫⁻ x : Space d, (∑' l : ℤ, ‖F_m l x‖ₑ) ^ p) ^ (1 / p) := by
        refine ENNReal.rpow_le_rpow (lintegral_mono_ae ?_) (by positivity)
        filter_upwards [hae_conv] with x hx
        exact ENNReal.rpow_le_rpow hx.2 hp0.le
    _ ≤ (B ^ p) ^ (1 / p) := ENNReal.rpow_le_rpow hlint_le (by positivity)
    _ = B := by rw [one_div, ENNReal.rpow_rpow_inv hp0.ne']

private lemma eLpNorm_conj_eq {d : ℕ} (p : ℝ) (f : Space d → ℂ) :
    eLpNorm (fun x => starRingEnd ℂ (f x)) (ENNReal.ofReal p) volume =
      eLpNorm f (ENNReal.ofReal p) volume := by
  by_cases hf : AEStronglyMeasurable f volume
  · have hfc : AEStronglyMeasurable (fun x => starRingEnd ℂ (f x)) volume :=
      continuous_star.comp_aestronglyMeasurable hf
    exact eLpNorm_congr_norm_ae hfc hf (ae_of_all _ fun x => by rw [Complex.norm_conj])
  · have hfc : ¬ AEStronglyMeasurable (fun x => starRingEnd ℂ (f x)) volume := by
      intro h
      apply hf
      have h2 : AEStronglyMeasurable (fun x => starRingEnd ℂ (starRingEnd ℂ (f x))) volume :=
        continuous_star.comp_aestronglyMeasurable h
      have heq : (fun x => starRingEnd ℂ (starRingEnd ℂ (f x))) = f := by
        funext x
        simp only [RingHomCompTriple.comp_apply, RingHom.id_apply]
      rwa [heq] at h2
    simp [eLpNorm_of_not_aestronglyMeasurable, hf, hfc]

private lemma young_conv_eLpNorm_le {d : ℕ} {p : ℝ} (hp1 : 1 < p)
    {K f : Space d → ℂ}
    (hK : AEStronglyMeasurable K volume) (hf : AEStronglyMeasurable f volume) :
    eLpNorm (fun x => ∫ z : Space d, K (x - z) * f z) (ENNReal.ofReal p) volume ≤
      (∫⁻ x : Space d, ENNReal.ofReal ‖K x‖) * eLpNorm f (ENNReal.ofReal p) volume := by
  have hp0 : 0 < p := by linarith
  have hp0_e : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  have hp_top_e : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  let K_m : Space d → ℂ := hK.mk K
  let f_m : Space d → ℂ := hf.mk f
  have hKm_sm : StronglyMeasurable K_m := hK.stronglyMeasurable_mk
  have hfm_sm : StronglyMeasurable f_m := hf.stronglyMeasurable_mk
  have hKm_ae : K =ᵐ[volume] K_m := hK.ae_eq_mk
  have hfm_ae : f =ᵐ[volume] f_m := hf.ae_eq_mk
  have hKm_enorm : Measurable (fun x : Space d => ‖K_m x‖ₑ) := by
    have heq : (fun x : Space d => ‖K_m x‖ₑ) = fun x => ENNReal.ofReal ‖K_m x‖ := by
      funext x; exact (ofReal_norm_eq_enorm' _).symm
    rw [heq]
    exact ENNReal.continuous_ofReal.measurable.comp (continuous_norm.measurable.comp hKm_sm.measurable)
  have hfm_enorm : Measurable (fun x : Space d => ‖f_m x‖ₑ) := by
    have heq : (fun x : Space d => ‖f_m x‖ₑ) = fun x => ENNReal.ofReal ‖f_m x‖ := by
      funext x; exact (ofReal_norm_eq_enorm' _).symm
    rw [heq]
    exact ENNReal.continuous_ofReal.measurable.comp (continuous_norm.measurable.comp hfm_sm.measurable)
  have hconv_eq : (fun x : Space d => ∫ z : Space d, K (x - z) * f z) =
      fun x : Space d => ∫ z : Space d, K_m (x - z) * f_m z := by
    funext x
    let S : Set (Space d) := {u : Space d | K u ≠ K_m u}
    let N : Set (Space d) := toMeasurable volume S
    have hN_meas : MeasurableSet N := measurableSet_toMeasurable volume S
    have hSN : S ⊆ N := subset_toMeasurable volume S
    have hN_vol : volume N = 0 := by rw [measure_toMeasurable S]; exact ae_iff.mp hKm_ae
    have hsub_zero : ∫⁻ z : Space d, N.indicator (fun _ => (1 : ℝ≥0∞)) (x - z) = 0 := by
      rw [lintegral_sub_left_eq_self (fun u => N.indicator (fun _ => (1 : ℝ≥0∞)) u) x]
      rw [lintegral_indicator hN_meas, lintegral_const, Measure.restrict_apply_univ, hN_vol, mul_zero]
    have hae_sub : ∀ᵐ z ∂volume, N.indicator (fun _ => (1 : ℝ≥0∞)) (x - z) = 0 :=
      (lintegral_eq_zero_iff
        ((measurable_const.indicator hN_meas).comp (continuous_const.sub continuous_id).measurable)).mp hsub_zero
    refine integral_congr_ae ?_
    filter_upwards [hae_sub, hfm_ae] with z hz hfz
    have hKeq : K (x - z) = K_m (x - z) := by
      by_contra hne
      have h1 : N.indicator (fun _ => (1 : ℝ≥0∞)) (x - z) = 1 := by
        simp [Set.indicator_apply, hSN hne]
      rw [h1] at hz
      exact one_ne_zero hz
    rw [hKeq, hfz]
  rw [hconv_eq]
  have hKL1_eq : (∫⁻ x : Space d, ENNReal.ofReal ‖K x‖) = ∫⁻ x : Space d, ‖K_m x‖ₑ := by
    refine lintegral_congr_ae ?_
    filter_upwards [hKm_ae] with x hx
    rw [hx, ofReal_norm_eq_enorm']
  have hfLp_eq : eLpNorm f (ENNReal.ofReal p) volume = (∫⁻ z : Space d, ‖f_m z‖ₑ ^ p) ^ (1 / p) := by
    rw [eLpNorm_congr_ae hfm_ae, eLpNorm_eq_eLpNorm' hp0_e hp_top_e hfm_sm.aestronglyMeasurable,
        ENNReal.toReal_ofReal hp0.le]
    rfl
  rw [hKL1_eq, hfLp_eq]
  set A : ℝ≥0∞ := ∫⁻ x : Space d, ‖K_m x‖ₑ
  set B : ℝ≥0∞ := (∫⁻ z : Space d, ‖f_m z‖ₑ ^ p) ^ (1 / p)
  have hconv_sm : StronglyMeasurable (fun x : Space d => ∫ z : Space d, K_m (x - z) * f_m z) :=
    ((hKm_sm.comp_measurable (continuous_fst.sub continuous_snd).measurable).mul
      (hfm_sm.comp_measurable measurable_snd)).integral_prod_right'
  by_cases hA0 : A = 0
  · have hzero : (fun x : Space d => ∫ z : Space d, K_m (x - z) * f_m z) = fun _ => 0 := by
      funext x
      have hsub0 : ∫⁻ z : Space d, ‖K_m (x - z)‖ₑ = 0 := by
        rw [lintegral_sub_left_eq_self (fun u => ‖K_m u‖ₑ) x]
        exact hA0
      have hae0 : ∀ᵐ z ∂volume, ‖K_m (x - z)‖ₑ = 0 :=
        (lintegral_eq_zero_iff (hKm_enorm.comp (continuous_const.sub continuous_id).measurable)).mp hsub0
      have hae_mul : (fun z : Space d => K_m (x - z) * f_m z) =ᵐ[volume] fun _ => 0 := by
        filter_upwards [hae0] with z hz
        rw [← ofReal_norm_eq_enorm', ENNReal.ofReal_eq_zero] at hz
        have hnz : ‖K_m (x - z)‖ = 0 := le_antisymm hz (norm_nonneg _)
        rw [norm_eq_zero.mp hnz, zero_mul]
      rw [integral_congr_ae hae_mul, integral_zero]
    rw [hzero]
    change eLpNorm (0 : Space d → ℂ) (ENNReal.ofReal p) volume ≤ A * B
    rw [eLpNorm_zero]
    exact zero_le
  by_cases hB0 : B = 0
  · have hB0' : ∫⁻ z : Space d, ‖f_m z‖ₑ ^ p = 0 := by
      have h1 : ((∫⁻ z : Space d, ‖f_m z‖ₑ ^ p) ^ (1 / p)) ^ p = 0 := by
        change B ^ p = 0
        rw [hB0, ENNReal.zero_rpow_of_pos hp0]
      rwa [one_div, ENNReal.rpow_inv_rpow hp0.ne'] at h1
    have hfm0 : (fun z : Space d => ‖f_m z‖ₑ) =ᵐ[volume] 0 :=
      ENNReal.ae_eq_zero_of_lintegral_rpow_eq_zero hp0.le hfm_enorm.aemeasurable hB0'
    have hzero : (fun x : Space d => ∫ z : Space d, K_m (x - z) * f_m z) = fun _ => 0 := by
      funext x
      have hae_mul : (fun z : Space d => K_m (x - z) * f_m z) =ᵐ[volume] fun _ => 0 := by
        filter_upwards [hfm0] with z hz
        simp only [Pi.zero_apply] at hz
        rw [← ofReal_norm_eq_enorm', ENNReal.ofReal_eq_zero] at hz
        have hnz : ‖f_m z‖ = 0 := le_antisymm hz (norm_nonneg _)
        rw [norm_eq_zero.mp hnz, mul_zero]
      rw [integral_congr_ae hae_mul, integral_zero]
    rw [hzero]
    change eLpNorm (0 : Space d → ℂ) (ENNReal.ofReal p) volume ≤ A * B
    rw [eLpNorm_zero]
    exact zero_le
  by_cases hAtop : A = ⊤
  · rw [hAtop, ENNReal.top_mul hB0]
    exact le_top
  by_cases hBtop : B = ⊤
  · rw [hBtop, ENNReal.mul_top hA0]
    exact le_top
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
  have hpt : ∀ x : Space d,
      ‖∫ z : Space d, K_m (x - z) * f_m z‖ₑ ^ p ≤
        A ^ (p / q) * ∫⁻ z : Space d, ‖K_m (x - z)‖ₑ * ‖f_m z‖ₑ ^ p := by
    intro x
    have hshift : ∫⁻ z : Space d, ‖K_m (x - z)‖ₑ = A :=
      lintegral_sub_left_eq_self (fun u => ‖K_m u‖ₑ) x
    have h1 : ‖∫ z : Space d, K_m (x - z) * f_m z‖ₑ ≤
        ∫⁻ z : Space d, ‖K_m (x - z)‖ₑ * ‖f_m z‖ₑ := by
      refine le_trans (enorm_integral_le_lintegral_enorm' _) (le_of_eq ?_)
      congr 1; funext z
      rw [← ofReal_norm_eq_enorm', norm_mul, ENNReal.ofReal_mul (norm_nonneg _),
          ofReal_norm_eq_enorm', ofReal_norm_eq_enorm']
    refine le_trans (ENNReal.rpow_le_rpow h1 hp0.le) ?_
    set I_x : ℝ≥0∞ := ∫⁻ z : Space d, ‖K_m (x - z)‖ₑ * ‖f_m z‖ₑ ^ p
    by_cases hIx_top : I_x = ⊤
    · have hApq0 : A ^ (p / q) ≠ 0 := by
        intro h
        rw [ENNReal.rpow_eq_zero_iff] at h
        rcases h with ⟨h0, _⟩ | ⟨htop, _⟩
        · exact hA0 h0
        · exact hAtop htop
      rw [hIx_top, ENNReal.mul_top hApq0]
      exact le_top
    by_cases hIx_0 : I_x = 0
    · have hmeas_prod : Measurable (fun z : Space d => ‖K_m (x - z)‖ₑ * ‖f_m z‖ₑ ^ p) :=
        (hKm_enorm.comp (continuous_const.sub continuous_id).measurable).mul (hfm_enorm.pow_const p)
      have hae0 : ∀ᵐ z ∂volume, ‖K_m (x - z)‖ₑ * ‖f_m z‖ₑ ^ p = 0 :=
        (lintegral_eq_zero_iff hmeas_prod).mp hIx_0
      have hae_lin : (fun z : Space d => ‖K_m (x - z)‖ₑ * ‖f_m z‖ₑ) =ᵐ[volume] fun _ => 0 := by
        filter_upwards [hae0] with z hz
        rcases mul_eq_zero.mp hz with hK0 | hf0
        · rw [hK0, zero_mul]
        · have hf0' : ‖f_m z‖ₑ = 0 := by
            rw [ENNReal.rpow_eq_zero_iff] at hf0
            rcases hf0 with ⟨h0, _⟩ | ⟨_, hneg⟩
            · exact h0
            · linarith
          rw [hf0', mul_zero]
      rw [lintegral_congr_ae hae_lin, lintegral_zero, ENNReal.zero_rpow_of_pos hp0]
      exact zero_le
    let u_x : Space d → ℝ≥0∞ := fun z => ‖K_m (x - z)‖ₑ ^ (1 / p) * ‖f_m z‖ₑ
    let v_x : Space d → ℝ≥0∞ := fun z => ‖K_m (x - z)‖ₑ ^ (1 / q)
    have hu_meas : Measurable u_x :=
      ((hKm_enorm.comp (continuous_const.sub continuous_id).measurable).pow_const (1 / p)).mul hfm_enorm
    have hup : (fun z : Space d => u_x z ^ p) = fun z => ‖K_m (x - z)‖ₑ * ‖f_m z‖ₑ ^ p := by
      funext z
      dsimp only [u_x]
      rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, one_div, ENNReal.rpow_inv_rpow hp0.ne']
    have hvq : (fun z : Space d => v_x z ^ q) = fun z => ‖K_m (x - z)‖ₑ := by
      funext z
      dsimp only [v_x]
      rw [one_div, ENNReal.rpow_inv_rpow hq0.ne']
    have huv : (fun z : Space d => (u_x * v_x) z) = fun z => ‖K_m (x - z)‖ₑ * ‖f_m z‖ₑ := by
      funext z
      simp only [Pi.mul_apply, u_x, v_x]
      have hmul : ‖K_m (x - z)‖ₑ ^ (1 / p) * ‖K_m (x - z)‖ₑ ^ (1 / q) = ‖K_m (x - z)‖ₑ := by
        by_cases hk0 : ‖K_m (x - z)‖ₑ = 0
        · rw [hk0, ENNReal.zero_rpow_of_pos (by positivity), zero_mul]
        · have hktop : ‖K_m (x - z)‖ₑ ≠ ⊤ := by
            rw [← ofReal_norm_eq_enorm']; exact ENNReal.ofReal_ne_top
          rw [← ENNReal.rpow_add (1 / p) (1 / q) hk0 hktop, h1p1q, ENNReal.rpow_one]
      calc ‖K_m (x - z)‖ₑ ^ (1 / p) * ‖f_m z‖ₑ * ‖K_m (x - z)‖ₑ ^ (1 / q)
          = (‖K_m (x - z)‖ₑ ^ (1 / p) * ‖K_m (x - z)‖ₑ ^ (1 / q)) * ‖f_m z‖ₑ := by ring
        _ = ‖K_m (x - z)‖ₑ * ‖f_m z‖ₑ := by rw [hmul]
    have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq_of_ne_zero_of_ne_top hpq hu_meas.aemeasurable
      (by rwa [hup]) (by rw [hvq, hshift]; exact hAtop)
      (by rwa [hup]) (by rw [hvq, hshift]; exact hA0)
    rw [huv, hup, hvq, hshift] at hhold
    have hpow := ENNReal.rpow_le_rpow hhold hp0.le
    have hqp : q⁻¹ * p = p / q := by ring
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, one_div, one_div, ENNReal.rpow_inv_rpow hp0.ne',
        ← ENNReal.rpow_mul, hqp, mul_comm] at hpow
    exact hpow
  rw [eLpNorm_eq_eLpNorm' hp0_e hp_top_e hconv_sm.aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le]
  have hmeas_2d : Measurable (fun w : Space d × Space d => ‖K_m (w.1 - w.2)‖ₑ * ‖f_m w.2‖ₑ ^ p) :=
    (hKm_enorm.comp (continuous_fst.sub continuous_snd).measurable).mul
      ((hfm_enorm.comp measurable_snd).pow_const p)
  have hlint_total :
      ∫⁻ x : Space d, ‖∫ z : Space d, K_m (x - z) * f_m z‖ₑ ^ p ≤ A ^ p * ∫⁻ z : Space d, ‖f_m z‖ₑ ^ p := by
    calc ∫⁻ x : Space d, ‖∫ z : Space d, K_m (x - z) * f_m z‖ₑ ^ p
        ≤ ∫⁻ x : Space d, A ^ (p / q) * ∫⁻ z : Space d, ‖K_m (x - z)‖ₑ * ‖f_m z‖ₑ ^ p :=
          lintegral_mono hpt
      _ = A ^ (p / q) * ∫⁻ x : Space d, ∫⁻ z : Space d, ‖K_m (x - z)‖ₑ * ‖f_m z‖ₑ ^ p :=
          lintegral_const_mul _ hmeas_2d.lintegral_prod_right'
      _ = A ^ (p / q) * ∫⁻ z : Space d, ∫⁻ x : Space d, ‖K_m (x - z)‖ₑ * ‖f_m z‖ₑ ^ p := by
          rw [lintegral_lintegral_swap hmeas_2d.aemeasurable]
      _ = A ^ (p / q) * ∫⁻ z : Space d, A * ‖f_m z‖ₑ ^ p := by
          congr 1; refine lintegral_congr fun z => ?_
          have hmeas_xz : Measurable (fun x : Space d => ‖K_m (x - z)‖ₑ) :=
            hKm_enorm.comp (continuous_id.sub continuous_const).measurable
          rw [lintegral_mul_const _ hmeas_xz]
          congr 1
          have heq : (fun x : Space d => ‖K_m (x - z)‖ₑ) = fun x => ‖K_m (-z + x)‖ₑ := by
            funext x; rw [sub_eq_neg_add]
          rw [heq, lintegral_add_left_eq_self (fun u => ‖K_m u‖ₑ) (-z)]
      _ = A ^ (p / q) * (A * ∫⁻ z : Space d, ‖f_m z‖ₑ ^ p) := by
          rw [lintegral_const_mul _ (hfm_enorm.pow_const p)]
      _ = (A ^ (p / q) * A) * ∫⁻ z : Space d, ‖f_m z‖ₑ ^ p := by rw [mul_assoc]
      _ = A ^ p * ∫⁻ z : Space d, ‖f_m z‖ₑ ^ p := by
          congr 1
          calc A ^ (p / q) * A = A ^ (p / q) * A ^ (1 : ℝ) := by rw [ENNReal.rpow_one]
            _ = A ^ (p / q + 1) := (ENNReal.rpow_add (p / q) 1 hA0 hAtop).symm
            _ = A ^ p := by rw [hpq_add]
  calc eLpNorm' (fun x : Space d => ∫ z : Space d, K_m (x - z) * f_m z) p volume
      = (∫⁻ x : Space d, ‖∫ z : Space d, K_m (x - z) * f_m z‖ₑ ^ p) ^ (1 / p) := rfl
    _ ≤ (A ^ p * ∫⁻ z : Space d, ‖f_m z‖ₑ ^ p) ^ (1 / p) :=
        ENNReal.rpow_le_rpow hlint_total (by positivity)
    _ = A * B := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
        congr 1
        rw [one_div, ENNReal.rpow_rpow_inv hp0.ne']

private lemma rpow_neg_two_eq_inv_sq {x : ℝ} (hx : 0 < x) :
    x ^ (-2 : ℝ) = (x ^ 2)⁻¹ := by
  have h2 : (-2 : ℝ) = -((2 : ℕ) : ℝ) := by norm_num
  rw [h2, Real.rpow_neg hx.le, Real.rpow_natCast]

private lemma Icc_neg_succ_eq (N : ℕ) :
    Finset.Icc (-((N + 1 : ℕ) : ℤ)) ((N + 1 : ℕ) : ℤ) =
      insert ((N + 1 : ℕ) : ℤ)
        (insert (-((N + 1 : ℕ) : ℤ)) (Finset.Icc (-(N : ℤ)) (N : ℤ))) := by
  ext k
  simp only [Finset.mem_Icc, Finset.mem_insert]
  omega

private lemma sum_Icc_inv_one_add_abs_sq_le (N : ℕ) :
    ∑ l ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (1 + |(l : ℝ)|) ^ (-2 : ℝ) ≤
      5 - 4 / ((N : ℝ) + 2) := by
  induction N with
  | zero =>
    have h0 : Finset.Icc (-((0 : ℕ) : ℤ)) ((0 : ℕ) : ℤ) = {0} := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_singleton]; omega
    rw [h0, Finset.sum_singleton]
    simp only [Int.cast_zero, abs_zero, add_zero, Real.one_rpow, Nat.cast_zero, zero_add]
    norm_num
  | succ N ih =>
    rw [Icc_neg_succ_eq]
    have hmem1 : ((N + 1 : ℕ) : ℤ) ∉
        insert (-((N + 1 : ℕ) : ℤ)) (Finset.Icc (-(N : ℤ)) (N : ℤ)) := by
      simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    have hmem2 : -((N + 1 : ℕ) : ℤ) ∉ Finset.Icc (-(N : ℤ)) (N : ℤ) := by
      simp only [Finset.mem_Icc]; omega
    rw [Finset.sum_insert hmem1, Finset.sum_insert hmem2]
    have hpos : (0 : ℝ) < (N : ℝ) + 2 := by positivity
    have hpos3 : (0 : ℝ) < (N : ℝ) + 3 := by positivity
    have hne2 : (N : ℝ) + 2 ≠ 0 := hpos.ne'
    have hne3 : (N : ℝ) + 3 ≠ 0 := hpos3.ne'
    have hterm1 : (1 + |(((N + 1 : ℕ) : ℤ) : ℝ)|) ^ (-2 : ℝ) = (((N : ℝ) + 2) ^ 2)⁻¹ := by
      have habs : 1 + |(((N + 1 : ℕ) : ℤ) : ℝ)| = (N : ℝ) + 2 := by
        push_cast
        rw [abs_of_nonneg (by positivity)]
        ring
      rw [habs, rpow_neg_two_eq_inv_sq hpos]
    have hterm2 : (1 + |((-((N + 1 : ℕ) : ℤ)) : ℝ)|) ^ (-2 : ℝ) = (((N : ℝ) + 2) ^ 2)⁻¹ := by
      have habs : 1 + |((-((N + 1 : ℕ) : ℤ)) : ℝ)| = (N : ℝ) + 2 := by
        push_cast
        rw [abs_neg, abs_of_nonneg (by positivity)]
        ring
      rw [habs, rpow_neg_two_eq_inv_sq hpos]
    rw [hterm1, Int.cast_neg, hterm2]
    have hstep : (((N : ℝ) + 2) ^ 2)⁻¹ + (((N : ℝ) + 2) ^ 2)⁻¹ + (5 - 4 / ((N : ℝ) + 2)) ≤
        5 - 4 / (((N + 1 : ℕ) : ℝ) + 2) := by
      have hcast : ((N + 1 : ℕ) : ℝ) + 2 = (N : ℝ) + 3 := by push_cast; ring
      rw [hcast]
      have hdiff : (5 - 4 / ((N : ℝ) + 3)) -
          ((((N : ℝ) + 2) ^ 2)⁻¹ + (((N : ℝ) + 2) ^ 2)⁻¹ + (5 - 4 / ((N : ℝ) + 2))) =
          (2 * (N : ℝ) + 2) / (((N : ℝ) + 2) ^ 2 * ((N : ℝ) + 3)) := by
        field_simp [hne2, hne3]
        ring
      have hnn : 0 ≤ (2 * (N : ℝ) + 2) / (((N : ℝ) + 2) ^ 2 * ((N : ℝ) + 3)) := by positivity
      linarith
    linarith

private lemma tsum_ofReal_inv_one_add_abs_sq_le :
    ∃ S : ℝ, 0 < S ∧
      (∑' l : ℤ, ENNReal.ofReal ((1 + |(l : ℝ)|) ^ (-2 : ℝ))) ≤ ENNReal.ofReal S := by
  refine ⟨5, by norm_num, ?_⟩
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun s => ?_
  let N : ℕ := s.sup Int.natAbs
  have hsub : s ⊆ Finset.Icc (-(N : ℤ)) (N : ℤ) := by
    intro l hl
    have hle : l.natAbs ≤ N := Finset.le_sup (f := Int.natAbs) hl
    rw [Finset.mem_Icc]
    omega
  calc ∑ l ∈ s, ENNReal.ofReal ((1 + |(l : ℝ)|) ^ (-2 : ℝ))
      ≤ ∑ l ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ENNReal.ofReal ((1 + |(l : ℝ)|) ^ (-2 : ℝ)) :=
        Finset.sum_le_sum_of_subset hsub
    _ = ENNReal.ofReal (∑ l ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (1 + |(l : ℝ)|) ^ (-2 : ℝ)) :=
        (ENNReal.ofReal_sum_of_nonneg fun l _ => Real.rpow_nonneg (by positivity) _).symm
    _ ≤ ENNReal.ofReal 5 := by
        refine ENNReal.ofReal_le_ofReal ?_
        have h := sum_Icc_inv_one_add_abs_sq_le N
        have hnn : (0 : ℝ) ≤ 4 / ((N : ℝ) + 2) := by positivity
        linarith

private def coordCLM {d : ℕ} (i : Fin d) : Space d →L[ℝ] ℝ :=
  { toFun := fun x => x i
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
    cont := continuous_coord i }

private def conjCLM : ℂ →L[ℝ] ℂ :=
  { toFun := starRingEnd ℂ
    map_add' := map_add (starRingEnd ℂ)
    map_smul' := fun r z => by
      simp only [Complex.real_smul, map_mul, Complex.conj_ofReal, RingHom.id_apply]
    cont := continuous_star }

private lemma integral_conj_eq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℂ} (hf : Integrable f μ) :
    starRingEnd ℂ (∫ a, f a ∂μ) = ∫ a, starRingEnd ℂ (f a) ∂μ :=
  (conjCLM.integral_comp_comm hf).symm

private lemma contDiff_ePhase : ContDiff ℝ (∞ : WithTop ℕ∞) ePhase := by
  unfold ePhase
  exact ((contDiff_const : ContDiff ℝ (∞ : WithTop ℕ∞) (fun _ : ℝ => (2 * Real.pi * Complex.I : ℂ))).mul
    Complex.ofRealCLM.contDiff).cexp

private lemma contDiffAt_norm_of_ne_zero {d : ℕ} {ξ : Space d} (hξ : ξ ≠ 0) :
    ContDiffAt ℝ (∞ : WithTop ℕ∞) (fun x : Space d => ‖x‖) ξ := by
  have hsq_eq : ∀ x : Space d, ∑ i : Fin d, (x i) ^ 2 = ‖x‖ ^ 2 := by
    intro x
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.norm_eq_abs, sq_abs]
  have hnorm_eq : (fun x : Space d => ‖x‖) = fun x => (∑ i : Fin d, (x i) ^ 2) ^ (1 / 2 : ℝ) := by
    funext x
    symm
    rw [hsq_eq x, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg x)]
    have h1 : ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 := by norm_num
    rw [h1, Real.rpow_one]
  have hsq_smooth : ContDiff ℝ (∞ : WithTop ℕ∞) (fun x : Space d => ∑ i : Fin d, (x i) ^ 2) := by
    have haux : ∀ s : Finset (Fin d),
        ContDiff ℝ (∞ : WithTop ℕ∞) (fun x : Space d => ∑ i ∈ s, (x i) ^ 2) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using (contDiff_const : ContDiff ℝ (∞ : WithTop ℕ∞) (fun _ : Space d => (0 : ℝ)))
      | @insert i s hi ih =>
        have heq : (fun x : Space d => ∑ j ∈ insert i s, (x j) ^ 2) =
            fun x => (coordCLM i x) * (coordCLM i x) + ∑ j ∈ s, (x j) ^ 2 := by
          funext x; rw [Finset.sum_insert hi, sq]; rfl
        rw [heq]
        exact ((coordCLM i).contDiff.mul (coordCLM i).contDiff).add ih
    exact haux Finset.univ
  have hsq_ne : (∑ i : Fin d, (ξ i) ^ 2) ≠ 0 := by
    rw [hsq_eq ξ]
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hξ)
  rw [hnorm_eq]
  have hrpow : ContDiffAt ℝ (∞ : WithTop ℕ∞) (fun t : ℝ => t ^ (1 / 2 : ℝ)) (∑ i : Fin d, (ξ i) ^ 2) :=
    (contDiffWithinAt_id.rpow_const_of_ne hsq_ne).contDiffAt Filter.univ_mem
  exact hrpow.comp ξ hsq_smooth.contDiffAt

private lemma contDiff_radial_of_tsupport_Ioi {d : ℕ}
    {χ : ℝ → ℂ} (hχ_smooth : ContDiff ℝ (∞ : WithTop ℕ∞) χ)
    (hχ_cpt : HasCompactSupport χ) (hχ_supp : tsupport χ ⊆ Ioi (0 : ℝ)) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (fun ξ : Space d => χ ‖ξ‖) ∧
      HasCompactSupport (fun ξ : Space d => χ ‖ξ‖) := by
  obtain ⟨a, b, ha, _, hχ_Ioo⟩ := exists_Ioo_bounds_of_compact_subset_Ioi hχ_cpt hχ_supp
  refine ⟨?_, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro ξ
    by_cases hξ : ξ = 0
    · subst hξ
      have hev : (fun x : Space d => χ ‖x‖) =ᶠ[nhds (0 : Space d)] fun _ => (0 : ℂ) := by
        filter_upwards [Metric.ball_mem_nhds (0 : Space d) ha] with x hx
        rw [Metric.mem_ball, dist_zero_right] at hx
        by_contra hne
        have hlt := (hχ_Ioo (subset_tsupport χ hne)).1
        linarith
      exact contDiffAt_const.congr_of_eventuallyEq hev
    · exact hχ_smooth.contDiffAt.comp ξ (contDiffAt_norm_of_ne_zero hξ)
  · have hsub : tsupport (fun ξ : Space d => χ ‖ξ‖) ⊆ Metric.closedBall (0 : Space d) b := by
      refine closure_minimal ?_ Metric.isClosed_closedBall
      intro ξ hξ
      have hlt := (hχ_Ioo (subset_tsupport χ hξ)).2
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hlt.le
    exact (isCompact_closedBall (0 : Space d) b).of_isClosed_subset
      (isClosed_tsupport (fun ξ : Space d => χ ‖ξ‖)) hsub

private lemma invFourierTransform_continuous_and_bound {d : ℕ}
    {g : Space d → ℂ} (hg_cont : Continuous g) (hg_cpt : HasCompactSupport g) :
    Continuous (invFourierTransform g) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ w : Space d, ‖invFourierTransform g w‖ ≤ C := by
  have hg_int : Integrable g volume := hg_cont.integrable_of_hasCompactSupport hg_cpt
  have hcont : Continuous (invFourierTransform g) := by
    rw [continuous_iff_continuousAt]
    intro w₀
    refine continuousAt_of_dominated
      (F := fun w ξ => g ξ * ePhase (inner ℝ w ξ))
      (bound := fun ξ => ‖g ξ‖) ?_ ?_ hg_int.norm ?_
    · exact Filter.Eventually.of_forall fun w =>
        (hg_cont.mul
          (continuous_ePhase.comp
            (continuous_const.inner (continuous_id : Continuous (fun ξ : Space d => ξ))))).aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun w => ae_of_all _ fun ξ => by
        simp only [norm_mul, norm_ePhase, mul_one, le_rfl]
    · exact ae_of_all _ fun ξ =>
        (continuous_const.mul
          (continuous_ePhase.comp
            ((continuous_id : Continuous (fun w : Space d => w)).inner continuous_const))).continuousAt
  refine ⟨hcont, ∫ ξ : Space d, ‖g ξ‖, integral_nonneg fun _ => norm_nonneg _, fun w => ?_⟩
  calc ‖invFourierTransform g w‖
      = ‖∫ ξ : Space d, g ξ * ePhase (inner ℝ w ξ)‖ := rfl
    _ ≤ ∫ ξ : Space d, ‖g ξ * ePhase (inner ℝ w ξ)‖ := norm_integral_le_integral_norm _
    _ = ∫ ξ : Space d, ‖g ξ‖ := by
        congr 1; funext ξ
        simp only [norm_mul, norm_ePhase, mul_one]

private lemma fourierTransform_eq_mathlib_fourier {d : ℕ} (f : Space d → ℂ) :
    fourierTransform f = 𝓕 f := by
  funext ξ
  rw [Real.fourier_eq]
  unfold fourierTransform
  congr 1; funext x
  simp only [Circle.smul_def, smul_eq_mul, Real.fourierChar_apply]
  rw [mul_comm (f x)]
  congr 1
  unfold ePhase
  congr 1
  push_cast
  ring

private lemma invFourierTransform_eq_mathlib_fourierInv {d : ℕ} (g : Space d → ℂ) :
    invFourierTransform g = 𝓕⁻ g := by
  funext x
  rw [Real.fourierInv_eq]
  unfold invFourierTransform
  congr 1; funext ξ
  simp only [Circle.smul_def, smul_eq_mul, Real.fourierChar_apply]
  rw [mul_comm (g ξ), real_inner_comm]
  congr 1
  unfold ePhase
  congr 1
  push_cast
  ring

private lemma schwartz_fourier_contDiff {d : ℕ} (f : SchwartzMap (Space d) ℂ) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (fourierTransform (fun x => f x)) := by
  rw [fourierTransform_eq_mathlib_fourier]
  change ContDiff ℝ (∞ : WithTop ℕ∞) (𝓕 (f : Space d → ℂ))
  rw [← SchwartzMap.fourier_coe f]
  exact (𝓕 f).smooth ⊤

private lemma smooth_compact_invFourier_decay {d : ℕ}
    {g : Space d → ℂ} (hg_smooth : ContDiff ℝ (∞ : WithTop ℕ∞) g)
    (hg_cpt : HasCompactSupport g) (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ w : Space d,
      ‖invFourierTransform g w‖ ≤ C * (1 + ‖w‖) ^ (-(N : ℝ)) := by
  let gs : SchwartzMap (Space d) ℂ := hg_cpt.toSchwartzMap hg_smooth
  let h : SchwartzMap (Space d) ℂ := 𝓕⁻ gs
  have hh_eq : ∀ w : Space d, invFourierTransform g w = h w := by
    intro w
    rw [invFourierTransform_eq_mathlib_fourierInv]
    exact (congrFun (SchwartzMap.fourierInv_coe gs) w).symm
  obtain ⟨C0, hC0⟩ := h.decay' 0 0
  obtain ⟨CN, hCN⟩ := h.decay' N 0
  refine ⟨2 ^ N * (max C0 0 + max CN 0) + 1, by positivity, fun w => ?_⟩
  rw [hh_eq w]
  have h1 : 0 < 1 + ‖w‖ := by positivity
  rw [Real.rpow_neg h1.le, Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ (pow_pos h1 N)]
  have hpow : (1 + ‖w‖) ^ N ≤ 2 ^ N * (1 + ‖w‖ ^ N) := by
    have hmax : 1 + ‖w‖ ≤ 2 * max 1 ‖w‖ := by
      have h1' : (1 : ℝ) ≤ max 1 ‖w‖ := le_max_left _ _
      have h2' : ‖w‖ ≤ max 1 ‖w‖ := le_max_right _ _
      linarith
    calc (1 + ‖w‖) ^ N ≤ (2 * max 1 ‖w‖) ^ N := pow_le_pow_left₀ h1.le hmax N
      _ = 2 ^ N * (max 1 ‖w‖) ^ N := mul_pow _ _ N
      _ ≤ 2 ^ N * (1 + ‖w‖ ^ N) := by
          gcongr
          rcases le_total 1 ‖w‖ with hle | hle
          · rw [max_eq_right hle]; linarith
          · rw [max_eq_left hle, one_pow]; linarith [pow_nonneg (norm_nonneg w) N]
  have h0' : ‖h w‖ ≤ max C0 0 := by
    have := hC0 w; simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at this
    exact this.trans (le_max_left _ _)
  have hN' : ‖w‖ ^ N * ‖h w‖ ≤ max CN 0 := by
    have := hCN w; simp only [norm_iteratedFDeriv_zero] at this
    exact this.trans (le_max_left _ _)
  calc ‖h w‖ * (1 + ‖w‖) ^ N
      ≤ ‖h w‖ * (2 ^ N * (1 + ‖w‖ ^ N)) := mul_le_mul_of_nonneg_left hpow (norm_nonneg _)
    _ = 2 ^ N * (‖h w‖ + ‖w‖ ^ N * ‖h w‖) := by ring
    _ ≤ 2 ^ N * (max C0 0 + max CN 0) := by gcongr
    _ ≤ 2 ^ N * (max C0 0 + max CN 0) + 1 := by linarith

private lemma smooth_compact_invFourier_integrable_cw {d : ℕ}
    {g : Space d → ℂ} (hg_smooth : ContDiff ℝ (∞ : WithTop ℕ∞) g)
    (hg_cpt : HasCompactSupport g) :
    Integrable (invFourierTransform g) volume := by
  let gs : SchwartzMap (Space d) ℂ := hg_cpt.toSchwartzMap hg_smooth
  let h : SchwartzMap (Space d) ℂ := 𝓕⁻ gs
  have heq : invFourierTransform g = (h : Space d → ℂ) := by
    funext w
    rw [invFourierTransform_eq_mathlib_fourierInv]
    exact (congrFun (SchwartzMap.fourierInv_coe gs) w).symm
  rw [heq]
  exact h.integrable

private lemma contDiffAt_iteratedDeriv_infty {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {x : ℝ} (hf : ContDiffAt ℝ (∞ : WithTop ℕ∞) f x) (k : ℕ) :
    ContDiffAt ℝ (∞ : WithTop ℕ∞) (iteratedDeriv k f) x := by
  have heq : iteratedDeriv k f = fun t => iteratedFDeriv ℝ k f t (fun _ => (1 : ℝ)) := by
    funext t; rw [iteratedDeriv_eq_iteratedFDeriv]
  rw [heq]
  exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => ℝ) E (fun _ => (1 : ℝ))).contDiff.contDiffAt.comp x
    (hf.iteratedFDeriv_right (by simp))

private lemma contDiffOn_deriv_infty {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {U : Set ℝ} (hU : IsOpen U) (hf : ContDiffOn ℝ (∞ : WithTop ℕ∞) f U) :
    ContDiffOn ℝ (∞ : WithTop ℕ∞) (deriv f) U := fun x hx =>
  (show ContDiffAt ℝ (∞ : WithTop ℕ∞) (deriv f) x by
    simpa [iteratedDeriv_one] using contDiffAt_iteratedDeriv_infty (hf.contDiffAt (hU.mem_nhds hx)) 1).contDiffWithinAt

private lemma contDiff_iteratedDeriv_infty {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : ContDiff ℝ (∞ : WithTop ℕ∞) f) (k : ℕ) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (iteratedDeriv k f) :=
  contDiff_iff_contDiffAt.mpr fun x => contDiffAt_iteratedDeriv_infty hf.contDiffAt k

private lemma iteratedDeriv_ofReal_eq {f : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U)
    (hf : ContDiffOn ℝ (∞ : WithTop ℕ∞) f U) :
    ∀ (m : ℕ) (x : ℝ), x ∈ U →
      iteratedDeriv m (fun u => ((f u : ℝ) : ℂ)) x = ((iteratedDeriv m f x : ℝ) : ℂ) := by
  intro m
  induction m with
  | zero => intro x _; simp [iteratedDeriv_zero]
  | succ m ih =>
    intro x hx
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    have hev : iteratedDeriv m (fun u => ((f u : ℝ) : ℂ)) =ᶠ[nhds x]
        fun u => ((iteratedDeriv m f u : ℝ) : ℂ) := by
      filter_upwards [hU.mem_nhds hx] with u hu
      exact ih u hu
    rw [hev.deriv_eq]
    have hdiff : HasDerivAt (iteratedDeriv m f) (deriv (iteratedDeriv m f) x) x :=
      ((contDiffAt_iteratedDeriv_infty (hf.contDiffAt (hU.mem_nhds hx)) m).differentiableAt (by simp)).hasDerivAt
    exact hdiff.ofReal_comp.deriv

private lemma summable_int_one_add_abs_rpow {s : ℝ} (hs : 1 < s) :
    Summable (fun l : ℤ => (1 + |(l : ℝ)|) ^ (-s)) := by
  have hnat : Summable (fun n : ℕ => (1 + (n : ℝ)) ^ (-s)) := by
    have h1 : Summable (fun n : ℕ => (n : ℝ) ^ (-s)) := Real.summable_nat_rpow.mpr (by linarith)
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_)
      (h1.comp_injective Nat.succ_injective)
    simp only [Function.comp_apply, Nat.cast_succ]
    rw [add_comm]
  rw [summable_int_iff_summable_nat_and_neg]
  refine ⟨?_, ?_⟩
  · exact hnat.congr fun n => by simp [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
  · exact hnat.congr fun n => by simp [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]

private lemma fourier_invFourier_of_smooth_compact {d : ℕ}
    {g : Space d → ℂ} (hg_smooth : ContDiff ℝ (∞ : WithTop ℕ∞) g)
    (hg_cpt : HasCompactSupport g) (ξ : Space d) :
    fourierTransform (invFourierTransform g) ξ = g ξ := by
  let gs : SchwartzMap (Space d) ℂ := hg_cpt.toSchwartzMap hg_smooth
  rw [fourierTransform_eq_mathlib_fourier, invFourierTransform_eq_mathlib_fourierInv]
  change 𝓕 (𝓕⁻ (gs : Space d → ℂ)) ξ = gs ξ
  rw [← SchwartzMap.fourierInv_coe gs, ← SchwartzMap.fourier_coe (𝓕⁻ gs),
      FourierTransform.fourier_fourierInv_eq gs]

private lemma conv_invFourier_eq_invFourier_mul_of_cont {d : ℕ}
    {g f : Space d → ℂ} (hg_cont : Continuous g) (hg_int : Integrable g volume)
    (hf_cont : Continuous f) (hf_int : Integrable f volume) (x : Space d) :
    (∫ z : Space d, invFourierTransform g (x - z) * f z) =
      invFourierTransform (fun ξ : Space d => g ξ * fourierTransform f ξ) x := by
  let F : Space d → Space d → ℂ := fun z ξ => f z * (g ξ * ePhase (inner ℝ (x - z) ξ))
  have hF_cont : Continuous (Function.uncurry F) :=
    (hf_cont.comp continuous_fst).mul
      ((hg_cont.comp continuous_snd).mul
        (continuous_ePhase.comp ((continuous_const.sub continuous_fst).inner continuous_snd)))
  have hF_enorm_meas : Measurable (fun p : Space d × Space d => ‖Function.uncurry F p‖ₑ) := by
    have heq : (fun p : Space d × Space d => ‖Function.uncurry F p‖ₑ) =
        fun p => ENNReal.ofReal ‖Function.uncurry F p‖ := by
      funext p; exact (ofReal_norm_eq_enorm' _).symm
    rw [heq]
    exact ENNReal.continuous_ofReal.measurable.comp (continuous_norm.comp hF_cont).measurable
  have hF_fin : ∫⁻ p : Space d × Space d, ‖Function.uncurry F p‖ₑ ∂(volume.prod volume) < ⊤ := by
    rw [lintegral_prod _ hF_enorm_meas.aemeasurable]
    have hpt : ∀ z ξ : Space d, ‖Function.uncurry F (z, ξ)‖ₑ = ‖f z‖ₑ * ‖g ξ‖ₑ := by
      intro z ξ
      dsimp only [Function.uncurry, F]
      rw [← ofReal_norm_eq_enorm', norm_mul, norm_mul, norm_ePhase, mul_one,
          ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm_eq_enorm', ofReal_norm_eq_enorm']
    have hinner : ∀ z : Space d,
        (∫⁻ ξ : Space d, ‖Function.uncurry F (z, ξ)‖ₑ) = ‖f z‖ₑ * ∫⁻ ξ : Space d, ‖g ξ‖ₑ := by
      intro z
      simp_rw [hpt z]
      have hne : ‖f z‖ₑ ≠ ⊤ := by rw [← ofReal_norm_eq_enorm']; exact ENNReal.ofReal_ne_top
      exact lintegral_const_mul' _ _ hne
    simp_rw [hinner]
    have hf_enorm : Measurable (fun z : Space d => ‖f z‖ₑ) := by
      have heq : (fun z : Space d => ‖f z‖ₑ) = fun z => ENNReal.ofReal ‖f z‖ := by
        funext z; exact (ofReal_norm_eq_enorm' _).symm
      rw [heq]
      exact ENNReal.continuous_ofReal.measurable.comp (continuous_norm.comp hf_cont).measurable
    rw [lintegral_mul_const _ hf_enorm]
    exact ENNReal.mul_lt_top hf_int.2 hg_int.2
  have hF_int : Integrable (Function.uncurry F) (volume.prod volume) :=
    ⟨hF_cont.aestronglyMeasurable, hF_fin⟩
  calc (∫ z : Space d, invFourierTransform g (x - z) * f z)
      = ∫ z : Space d, ∫ ξ : Space d, F z ξ := by
        refine integral_congr_ae (ae_of_all _ fun z => ?_)
        dsimp only
        unfold invFourierTransform
        rw [mul_comm, ← integral_const_mul]
    _ = ∫ ξ : Space d, ∫ z : Space d, F z ξ :=
        integral_integral_swap hF_int
    _ = ∫ ξ : Space d, (g ξ * fourierTransform f ξ) * ePhase (inner ℝ x ξ) := by
        refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
        have hinner : ∀ z : Space d,
            F z ξ = (g ξ * ePhase (inner ℝ x ξ)) * (f z * ePhase (-inner ℝ z ξ)) := by
          intro z
          dsimp only [F]
          have hsub : inner ℝ (x - z) ξ = inner ℝ x ξ + (-inner ℝ z ξ) := by
            rw [inner_sub_left, sub_eq_add_neg]
          rw [hsub, ePhase_add]
          ring
        simp_rw [hinner]
        rw [integral_const_mul]
        unfold fourierTransform
        ring
    _ = invFourierTransform (fun ξ : Space d => g ξ * fourierTransform f ξ) x := rfl

private lemma sum_Icc_dyadic_two_sided_le {α β : ℝ} (hα : 0 < α) (hβ : β < 0) (N : ℕ) :
    ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
      (if k ≤ 0 then ((2 : ℝ) ^ k) ^ α else ((2 : ℝ) ^ k) ^ β) ≤
    (1 - ((2 : ℝ) ^ (-α)) ^ (N + 1)) / (1 - (2 : ℝ) ^ (-α)) +
      (1 - ((2 : ℝ) ^ β) ^ (N + 1)) / (1 - (2 : ℝ) ^ β) := by
  set r₁ : ℝ := (2 : ℝ) ^ (-α)
  set r₂ : ℝ := (2 : ℝ) ^ β
  have hr₁_pos : 0 < r₁ := Real.rpow_pos_of_pos two_pos _
  have hr₂_pos : 0 < r₂ := Real.rpow_pos_of_pos two_pos _
  have hr₁_lt : r₁ < 1 := by
    have hmul : r₁ * (2 : ℝ) ^ α = 1 := by
      change (2 : ℝ) ^ (-α) * (2 : ℝ) ^ α = 1
      rw [← Real.rpow_add two_pos, neg_add_cancel, Real.rpow_zero]
    have hgt : 1 < (2 : ℝ) ^ α := Real.one_lt_rpow one_lt_two hα
    nlinarith
  have hr₂_lt : r₂ < 1 := by
    have hmul : r₂ * (2 : ℝ) ^ (-β) = 1 := by
      change (2 : ℝ) ^ β * (2 : ℝ) ^ (-β) = 1
      rw [← Real.rpow_add two_pos, add_neg_cancel, Real.rpow_zero]
    have hgt : 1 < (2 : ℝ) ^ (-β) := Real.one_lt_rpow one_lt_two (by linarith)
    nlinarith
  have h1r₁ : 1 - r₁ ≠ 0 := by linarith
  have h1r₂ : 1 - r₂ ≠ 0 := by linarith
  induction N with
  | zero =>
    have h0 : Finset.Icc (-((0 : ℕ) : ℤ)) ((0 : ℕ) : ℤ) = {0} := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_singleton]; omega
    rw [h0, Finset.sum_singleton, if_pos (le_refl (0 : ℤ)), zpow_zero, Real.one_rpow,
        zero_add, pow_one, pow_one, div_self h1r₁, div_self h1r₂]
    norm_num
  | succ N ih =>
    rw [Icc_neg_succ_eq]
    have hmem1 : ((N + 1 : ℕ) : ℤ) ∉
        insert (-((N + 1 : ℕ) : ℤ)) (Finset.Icc (-(N : ℤ)) (N : ℤ)) := by
      simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    have hmem2 : -((N + 1 : ℕ) : ℤ) ∉ Finset.Icc (-(N : ℤ)) (N : ℤ) := by
      simp only [Finset.mem_Icc]; omega
    rw [Finset.sum_insert hmem1, Finset.sum_insert hmem2]
    have hpos_not_le : ¬ (((N + 1 : ℕ) : ℤ) ≤ 0) := by omega
    have hneg_le : -((N + 1 : ℕ) : ℤ) ≤ 0 := by omega
    rw [if_neg hpos_not_le, if_pos hneg_le]
    have hterm_pos : ((2 : ℝ) ^ ((N + 1 : ℕ) : ℤ)) ^ β = r₂ ^ (N + 1) := by
      rw [← Real.rpow_intCast, ← Real.rpow_mul two_pos.le, mul_comm,
          Real.rpow_mul two_pos.le, Int.cast_natCast, Real.rpow_natCast]
    have hterm_neg : ((2 : ℝ) ^ (-((N + 1 : ℕ) : ℤ))) ^ α = r₁ ^ (N + 1) := by
      rw [← Real.rpow_intCast, ← Real.rpow_mul two_pos.le]
      have hexp : ((-((N + 1 : ℕ) : ℤ) : ℝ) * α) = (-α) * ((N + 1 : ℕ) : ℝ) := by
        push_cast; ring
      rw [Int.cast_neg, hexp, Real.rpow_mul two_pos.le, Real.rpow_natCast]
    rw [hterm_pos, hterm_neg]
    have heq :
        r₂ ^ (N + 1) + (r₁ ^ (N + 1) +
          ((1 - r₁ ^ (N + 1)) / (1 - r₁) + (1 - r₂ ^ (N + 1)) / (1 - r₂))) =
        (1 - r₁ ^ (N + 1 + 1)) / (1 - r₁) + (1 - r₂ ^ (N + 1 + 1)) / (1 - r₂) := by
      rw [pow_succ r₁ (N + 1), pow_succ r₂ (N + 1)]
      field_simp [h1r₁, h1r₂]
      ring
    linarith

private lemma tsum_ofReal_dyadic_two_sided_le {α β : ℝ} (hα : 0 < α) (hβ : β < 0) :
    ∃ S : ℝ, 0 < S ∧
      (∑' k : ℤ,
        ENNReal.ofReal (if k ≤ 0 then ((2 : ℝ) ^ k) ^ α else ((2 : ℝ) ^ k) ^ β)) ≤
        ENNReal.ofReal S := by
  set r₁ : ℝ := (2 : ℝ) ^ (-α)
  set r₂ : ℝ := (2 : ℝ) ^ β
  have hr₁_pos : 0 < r₁ := Real.rpow_pos_of_pos two_pos _
  have hr₂_pos : 0 < r₂ := Real.rpow_pos_of_pos two_pos _
  have hr₁_lt : r₁ < 1 := by
    have hmul : r₁ * (2 : ℝ) ^ α = 1 := by
      change (2 : ℝ) ^ (-α) * (2 : ℝ) ^ α = 1
      rw [← Real.rpow_add two_pos, neg_add_cancel, Real.rpow_zero]
    have hgt : 1 < (2 : ℝ) ^ α := Real.one_lt_rpow one_lt_two hα
    nlinarith
  have hr₂_lt : r₂ < 1 := by
    have hmul : r₂ * (2 : ℝ) ^ (-β) = 1 := by
      change (2 : ℝ) ^ β * (2 : ℝ) ^ (-β) = 1
      rw [← Real.rpow_add two_pos, add_neg_cancel, Real.rpow_zero]
    have hgt : 1 < (2 : ℝ) ^ (-β) := Real.one_lt_rpow one_lt_two (by linarith)
    nlinarith
  have h1r₁_pos : 0 < 1 - r₁ := by linarith
  have h1r₂_pos : 0 < 1 - r₂ := by linarith
  refine ⟨1 / (1 - r₁) + 1 / (1 - r₂), by positivity, ?_⟩
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun s => ?_
  let N : ℕ := s.sup Int.natAbs
  have hsub : s ⊆ Finset.Icc (-(N : ℤ)) (N : ℤ) := by
    intro k hk
    have hle : k.natAbs ≤ N := Finset.le_sup (f := Int.natAbs) hk
    rw [Finset.mem_Icc]
    omega
  have hnn : ∀ k : ℤ, 0 ≤ (if k ≤ 0 then ((2 : ℝ) ^ k) ^ α else ((2 : ℝ) ^ k) ^ β) := fun k => by
    split_ifs <;> exact Real.rpow_nonneg (zpow_pos two_pos k).le _
  calc ∑ k ∈ s,
          ENNReal.ofReal (if k ≤ 0 then ((2 : ℝ) ^ k) ^ α else ((2 : ℝ) ^ k) ^ β)
      ≤ ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          ENNReal.ofReal (if k ≤ 0 then ((2 : ℝ) ^ k) ^ α else ((2 : ℝ) ^ k) ^ β) :=
        Finset.sum_le_sum_of_subset hsub
    _ = ENNReal.ofReal (∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          (if k ≤ 0 then ((2 : ℝ) ^ k) ^ α else ((2 : ℝ) ^ k) ^ β)) :=
        (ENNReal.ofReal_sum_of_nonneg fun k _ => hnn k).symm
    _ ≤ ENNReal.ofReal (1 / (1 - r₁) + 1 / (1 - r₂)) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have h := sum_Icc_dyadic_two_sided_le hα hβ N
        have hle1 : (1 - r₁ ^ (N + 1)) / (1 - r₁) ≤ 1 / (1 - r₁) :=
          div_le_div_of_nonneg_right (by linarith [pow_nonneg hr₁_pos.le (N + 1)]) h1r₁_pos.le
        have hle2 : (1 - r₂ ^ (N + 1)) / (1 - r₂) ≤ 1 / (1 - r₂) :=
          div_le_div_of_nonneg_right (by linarith [pow_nonneg hr₂_pos.le (N + 1)]) h1r₂_pos.le
        linarith

/-! ### 2. Section 7.1 Helpers and Proof (`thm_1_1_i_spheres_from_halfwave`) -/

private lemma exists_real_bump {c rIn rOut : ℝ} (hrIn : 0 < rIn) (hlt : rIn < rOut) :
    ∃ f : ℝ → ℝ,
      ContDiff ℝ (∞ : WithTop ℕ∞) f ∧
      HasCompactSupport f ∧
      tsupport f = Icc (c - rOut) (c + rOut) ∧
      (∀ x ∈ Icc (c - rIn) (c + rIn), f x = 1) := by
  let b : ContDiffBump c := ⟨rIn, rOut, hrIn, hlt⟩
  have hts : tsupport (fun x => b x) = Icc (c - rOut) (c + rOut) := by
    rw [b.tsupport_eq, Real.closedBall_eq_Icc]
  refine ⟨b, b.contDiff, ?_, hts, ?_⟩
  · show IsCompact (tsupport (fun x => b x))
    rw [hts]
    exact isCompact_Icc
  · intro x hx
    exact b.one_of_mem_closedBall (by rwa [Real.closedBall_eq_Icc])

private lemma exists_nested_real_cutoffs {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ χ₀ χ₁ : ℝ → ℂ,
      ContDiff ℝ (∞ : WithTop ℕ∞) χ₀ ∧ HasCompactSupport χ₀ ∧
      tsupport χ₀ ⊆ Ioo (a / 2) (2 * b) ∧ (∀ ρ, starRingEnd ℂ (χ₀ ρ) = χ₀ ρ) ∧
      (∀ ρ ∈ Icc a b, χ₀ ρ = 1) ∧
      ContDiff ℝ (∞ : WithTop ℕ∞) χ₁ ∧ HasCompactSupport χ₁ ∧
      tsupport χ₁ ⊆ Ioo (a / 4) (4 * b) ∧
      (∀ ρ ∈ tsupport χ₀, χ₁ ρ = 1) := by
  let c : ℝ := (a + b) / 2
  let rIn₀ : ℝ := (b - a) / 2
  let rOut₀ : ℝ := (b - a) / 2 + a / 4
  let rOut₁ : ℝ := (b - a) / 2 + a / 2
  obtain ⟨f₀, hf₀_sm, hf₀_cpt, hf₀_supp, hf₀_one⟩ :=
    exists_real_bump (c := c) (rIn := rIn₀) (rOut := rOut₀)
      (by dsimp only [rIn₀]; linarith) (by dsimp only [rIn₀, rOut₀]; linarith)
  obtain ⟨f₁, hf₁_sm, hf₁_cpt, hf₁_supp, hf₁_one⟩ :=
    exists_real_bump (c := c) (rIn := rOut₀) (rOut := rOut₁)
      (by dsimp only [rOut₀]; linarith) (by dsimp only [rOut₀, rOut₁]; linarith)
  let χ₀ : ℝ → ℂ := fun ρ => (f₀ ρ : ℂ)
  let χ₁ : ℝ → ℂ := fun ρ => (f₁ ρ : ℂ)
  have hts₀ : tsupport χ₀ ⊆ tsupport f₀ :=
    closure_mono fun ρ hρ h0 => hρ (by simp [χ₀, h0])
  have hts₁ : tsupport χ₁ ⊆ tsupport f₁ :=
    closure_mono fun ρ hρ h0 => hρ (by simp [χ₁, h0])
  refine ⟨χ₀, χ₁,
    Complex.ofRealCLM.contDiff.comp hf₀_sm,
    hf₀_cpt.of_isClosed_subset (isClosed_tsupport χ₀) hts₀,
    ?_,
    fun ρ => Complex.conj_ofReal (f₀ ρ),
    ?_,
    Complex.ofRealCLM.contDiff.comp hf₁_sm,
    hf₁_cpt.of_isClosed_subset (isClosed_tsupport χ₁) hts₁,
    ?_,
    ?_⟩
  · intro ρ hρ
    have hmem : ρ ∈ Icc (c - rOut₀) (c + rOut₀) := hf₀_supp ▸ hts₀ hρ
    dsimp only [c, rOut₀] at hmem
    exact ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
  · intro ρ hρ
    have hmem : ρ ∈ Icc (c - rIn₀) (c + rIn₀) :=
      ⟨by dsimp only [c, rIn₀]; linarith [hρ.1], by dsimp only [c, rIn₀]; linarith [hρ.2]⟩
    simp [χ₀, hf₀_one ρ hmem]
  · intro ρ hρ
    have hmem : ρ ∈ Icc (c - rOut₁) (c + rOut₁) := hf₁_supp ▸ hts₁ hρ
    dsimp only [c, rOut₁] at hmem
    exact ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
  · intro ρ hρ
    have hmem : ρ ∈ Icc (c - rOut₀) (c + rOut₀) := hf₀_supp ▸ hts₀ hρ
    simp [χ₁, hf₁_one ρ hmem]

private lemma iteratedDeriv_zero_of_not_mem_tsupport {f : ℝ → ℂ} {x : ℝ}
    (hx : x ∉ tsupport f) (m : ℕ) : iteratedDeriv m f x = 0 := by
  have hev : f =ᶠ[nhds x] (fun _ => (0 : ℂ)) := by
    filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds hx] with y hy
    by_contra hne
    exact hy (subset_tsupport f hne)
  rw [hev.iteratedDeriv_eq m]
  simp [iteratedDeriv_const]

private lemma iteratedDeriv_comp_const_mul_on {f : ℝ → ℂ} {U : Set ℝ} (hU : IsOpen U)
    (hf : ContDiffOn ℝ (∞ : WithTop ℕ∞) f U) (r : ℝ) :
    ∀ (j : ℕ) (ρ : ℝ), r * ρ ∈ U →
      iteratedDeriv j (fun t : ℝ => f (r * t)) ρ =
        ((r ^ j : ℝ) : ℂ) * iteratedDeriv j f (r * ρ) := by
  intro j
  induction j with
  | zero => intro ρ _; simp [iteratedDeriv_zero]
  | succ j ih =>
    intro ρ hρ
    rw [iteratedDeriv_succ]
    have hV : IsOpen ((fun t : ℝ => r * t) ⁻¹' U) :=
      hU.preimage (continuous_const.mul continuous_id)
    have hev : iteratedDeriv j (fun t : ℝ => f (r * t)) =ᶠ[nhds ρ]
        (fun t : ℝ => ((r ^ j : ℝ) : ℂ) * iteratedDeriv j f (r * t)) := by
      filter_upwards [hV.mem_nhds hρ] with t ht
      exact ih t ht
    rw [hev.deriv_eq]
    have hcd : ContDiffAt ℝ (∞ : WithTop ℕ∞) f (r * ρ) := hf.contDiffAt (hU.mem_nhds hρ)
    have hcd_j : ContDiffAt ℝ (∞ : WithTop ℕ∞) (iteratedDeriv j f) (r * ρ) :=
      contDiffAt_iteratedDeriv_infty hcd j
    have hdiff : HasDerivAt (iteratedDeriv j f) (deriv (iteratedDeriv j f) (r * ρ)) (r * ρ) :=
      (hcd_j.differentiableAt (by simp)).hasDerivAt
    have hmul : HasDerivAt (fun t : ℝ => r * t) r ρ := by
      simpa [mul_one] using (hasDerivAt_id ρ).const_mul r
    have hcomp : HasDerivAt (fun t : ℝ => iteratedDeriv j f (r * t))
        (r • deriv (iteratedDeriv j f) (r * ρ)) ρ := by
      have h1 : HasDerivAt (iteratedDeriv j f ∘ fun t : ℝ => r * t)
          (r • deriv (iteratedDeriv j f) (r * ρ)) ρ :=
        hdiff.scomp ρ hmul
      exact h1
    have htot : HasDerivAt (fun t : ℝ => ((r ^ j : ℝ) : ℂ) * iteratedDeriv j f (r * t))
        (((r ^ j : ℝ) : ℂ) * (r • deriv (iteratedDeriv j f) (r * ρ))) ρ :=
      hcomp.const_mul _
    rw [htot.deriv, ← iteratedDeriv_succ, Complex.real_smul, pow_succ, Complex.ofReal_mul]
    ring

private lemma iteratedDeriv_mul_on {f g : ℝ → ℂ} {U : Set ℝ} (hU : IsOpen U)
    (hf : ContDiffOn ℝ (∞ : WithTop ℕ∞) f U) (hg : ContDiffOn ℝ (∞ : WithTop ℕ∞) g U) :
    ∀ (n : ℕ) (x : ℝ), x ∈ U →
      iteratedDeriv n (fun t => f t * g t) x =
        ∑ j ∈ Finset.range (n + 1),
          (n.choose j : ℂ) * iteratedDeriv (n - j) f x * iteratedDeriv j g x := by
  intro n
  induction n with
  | zero => intro x _; simp [iteratedDeriv_zero]
  | succ n ih =>
    intro x hx
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv n (fun t => f t * g t) =ᶠ[nhds x]
        fun t => ∑ j ∈ Finset.range (n + 1),
          (n.choose j : ℂ) * iteratedDeriv (n - j) f t * iteratedDeriv j g t := by
      filter_upwards [hU.mem_nhds hx] with t ht
      exact ih t ht
    rw [hev.deriv_eq]
    have hcd_f : ∀ k, HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k + 1) f x) x := by
      intro k
      have h1 := contDiffAt_iteratedDeriv_infty (hf.contDiffAt (hU.mem_nhds hx)) k
      rw [iteratedDeriv_succ]
      exact (h1.differentiableAt (by simp)).hasDerivAt
    have hcd_g : ∀ k, HasDerivAt (iteratedDeriv k g) (iteratedDeriv (k + 1) g x) x := by
      intro k
      have h1 := contDiffAt_iteratedDeriv_infty (hg.contDiffAt (hU.mem_nhds hx)) k
      rw [iteratedDeriv_succ]
      exact (h1.differentiableAt (by simp)).hasDerivAt
    have hsum_deriv : HasDerivAt
        (fun t => ∑ j ∈ Finset.range (n + 1),
          (n.choose j : ℂ) * iteratedDeriv (n - j) f t * iteratedDeriv j g t)
        (∑ j ∈ Finset.range (n + 1),
          (n.choose j : ℂ) *
            (iteratedDeriv (n - j + 1) f x * iteratedDeriv j g x +
             iteratedDeriv (n - j) f x * iteratedDeriv (j + 1) g x)) x := by
      refine HasDerivAt.fun_sum fun j _ => ?_
      have hprod := (hcd_f (n - j)).mul (hcd_g j)
      simpa [mul_assoc] using hprod.const_mul (n.choose j : ℂ)
    rw [hsum_deriv.deriv]
    have hsplit :
        (∑ j ∈ Finset.range (n + 1),
          (n.choose j : ℂ) *
            (iteratedDeriv (n - j + 1) f x * iteratedDeriv j g x +
             iteratedDeriv (n - j) f x * iteratedDeriv (j + 1) g x)) =
        (∑ j ∈ Finset.range (n + 1),
          (n.choose j : ℂ) * iteratedDeriv (n - j + 1) f x * iteratedDeriv j g x) +
        (∑ j ∈ Finset.range (n + 1),
          (n.choose j : ℂ) * iteratedDeriv (n - j) f x * iteratedDeriv (j + 1) g x) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hsplit, Finset.sum_range_succ', Finset.sum_range_succ,
        Finset.sum_range_succ' (fun j => ((n + 1).choose j : ℂ) *
          iteratedDeriv (n + 1 - j) f x * iteratedDeriv j g x)]
    rw [Finset.sum_range_succ (fun j => ((n + 1).choose (j + 1) : ℂ) *
      iteratedDeriv (n + 1 - (j + 1)) f x * iteratedDeriv (j + 1) g x)]
    simp only [Nat.choose_zero_right, Nat.choose_self, Nat.sub_zero, Nat.sub_self,
      Nat.cast_one, one_mul, zero_add]
    have hcomb :
        (∑ k ∈ Finset.range n,
          (n.choose (k + 1) : ℂ) * iteratedDeriv (n - (k + 1) + 1) f x * iteratedDeriv (k + 1) g x) +
        (∑ k ∈ Finset.range n,
          (n.choose k : ℂ) * iteratedDeriv (n - k) f x * iteratedDeriv (k + 1) g x) =
        ∑ k ∈ Finset.range n,
          ((n + 1).choose (k + 1) : ℂ) * iteratedDeriv (n + 1 - (k + 1)) f x * iteratedDeriv (k + 1) g x := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkn : k < n := Finset.mem_range.mp hk
      have hsub1 : n - (k + 1) + 1 = n - k := by omega
      have hsub2 : n + 1 - (k + 1) = n - k := by omega
      rw [hsub1, hsub2, Nat.choose_succ_succ, Nat.cast_add]
      ring
    linear_combination hcomb

private lemma norm_fourierCoeffOn_le {T : ℝ} (hT : 0 < T) {f : ℝ → ℂ}
    (hf_cont : Continuous f) {M : ℝ} (hM : 0 ≤ M) (hfM : ∀ x ∈ Icc (0 : ℝ) T, ‖f x‖ ≤ M)
    (l : ℤ) :
    ‖AddCircle.fourierCoeffOn hT f l‖ ≤ M := by
  rw [AddCircle.fourierCoeffOn_eq_integral, norm_smul, Real.norm_eq_abs,
      show (1 / (T - 0) : ℝ) = 1 / T by rw [sub_zero],
      abs_of_pos (one_div_pos.mpr hT)]
  have hle : ‖∫ x in (0 : ℝ)..T, AddCircle.fourier (-l) (x : AddCircle (T - 0)) • f x‖ ≤ M * T := by
    calc ‖∫ x in (0 : ℝ)..T, AddCircle.fourier (-l) (x : AddCircle (T - 0)) • f x‖
        ≤ ∫ x in (0 : ℝ)..T, ‖AddCircle.fourier (-l) (x : AddCircle (T - 0)) • f x‖ :=
          intervalIntegral.norm_integral_le_integral_norm hT.le
      _ ≤ ∫ _ in (0 : ℝ)..T, M := by
          refine intervalIntegral.integral_mono_on hT.le ?_ intervalIntegrable_const fun x hx => ?_
          · have hcont_integrand : Continuous (fun x : ℝ =>
                AddCircle.fourier (-l) (x : AddCircle (T - 0)) • f x) :=
              ((AddCircle.fourier (-l)).continuous.comp continuous_quotient_mk').smul hf_cont
            exact hcont_integrand.norm.intervalIntegrable 0 T
          · rw [norm_smul, AddCircle.fourier_apply, Circle.norm_coe, one_mul]
            exact hfM x hx
      _ = M * T := by rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm]
  calc (1 / T) * ‖∫ x in (0 : ℝ)..T, AddCircle.fourier (-l) (x : AddCircle (T - 0)) • f x‖
      ≤ (1 / T) * (M * T) := mul_le_mul_of_nonneg_left hle (one_div_nonneg.mpr hT.le)
    _ = M := by field_simp [hT.ne']

private lemma norm_fourierCoeffOn_iteratedDeriv {T : ℝ} (hT : 0 < T) {f : ℝ → ℂ}
    (hf_sm : ContDiff ℝ (∞ : WithTop ℕ∞) f) (hf_supp : tsupport f ⊆ Ioo (0 : ℝ) T)
    {l : ℤ} (hl : l ≠ 0) :
    ∀ m : ℕ,
      ‖AddCircle.fourierCoeffOn hT f l‖ =
        (T / (2 * Real.pi * |(l : ℝ)|)) ^ m *
          ‖AddCircle.fourierCoeffOn hT (iteratedDeriv m f) l‖ := by
  intro m
  induction m with
  | zero => simp [iteratedDeriv_zero]
  | succ m ih =>
    rw [ih]
    have hcd_m : ContDiff ℝ (∞ : WithTop ℕ∞) (iteratedDeriv m f) :=
      contDiff_iteratedDeriv_infty hf_sm m
    have h0_not : (0 : ℝ) ∉ tsupport f := fun h => lt_irrefl _ (hf_supp h).1
    have hT_not : T ∉ tsupport f := fun h => lt_irrefl _ (hf_supp h).2
    have hm0 : iteratedDeriv m f 0 = 0 := iteratedDeriv_zero_of_not_mem_tsupport h0_not m
    have hmT : iteratedDeriv m f T = 0 := iteratedDeriv_zero_of_not_mem_tsupport hT_not m
    have hstep := AddCircle.fourierCoeffOn_of_hasDerivAt hT hl
      (f := iteratedDeriv m f) (f' := iteratedDeriv (m + 1) f)
      (fun x _ => by
        rw [iteratedDeriv_succ]
        exact (hcd_m.differentiable (by simp) x).hasDerivAt)
      ((contDiff_iteratedDeriv_infty hf_sm (m + 1)).continuous.intervalIntegrable 0 T)
    rw [hmT, hm0, sub_self, mul_zero, zero_sub, Complex.ofReal_zero, sub_zero] at hstep
    have hnorm_step :
        ‖AddCircle.fourierCoeffOn hT (iteratedDeriv m f) l‖ =
          (T / (2 * Real.pi * |(l : ℝ)|)) *
            ‖AddCircle.fourierCoeffOn hT (iteratedDeriv (m + 1) f) l‖ := by
      rw [hstep, norm_mul, norm_neg, norm_mul, one_div, norm_inv]
      have hden : ‖(-2 * (Real.pi : ℂ) * Complex.I * (l : ℂ))‖ = 2 * Real.pi * |(l : ℝ)| := by
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one,
            show (-2 : ℂ) = ((-2 : ℝ) : ℂ) by norm_num,
            Complex.norm_real, Complex.norm_real, Complex.norm_intCast,
            Real.norm_eq_abs, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2),
            Real.norm_of_nonneg Real.pi_pos.le]
      rw [hden, Complex.norm_real, Real.norm_of_nonneg hT.le]
      ring
    rw [hnorm_step, pow_succ]
    ring

private lemma fourier_series_expansion_b {a b : ℝ} (ha : 0 < a) (hab : a < b)
    {χ χ₀ χ₁ : ℝ → ℂ}
    (hχ_smooth : ContDiff ℝ (∞ : WithTop ℕ∞) χ)
    (hχ_supp : tsupport χ ⊆ Ioo a b)
    (hχ₀_supp : tsupport χ₀ ⊆ Ioo (a / 2) (2 * b))
    (hχ₀_one : ∀ ρ ∈ Icc a b, χ₀ ρ = 1)
    (hχ₁_one : ∀ ρ ∈ tsupport χ₀, χ₁ ρ = 1)
    {b_fn : ℝ → ℂ}
    (hb_smooth : ContDiffOn ℝ (∞ : WithTop ℕ∞) b_fn (Ioi (0 : ℝ)))
    (hb_deriv : ∀ j : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ v : ℝ, 0 < v →
      ‖iteratedDeriv j b_fn v‖ ≤ C * v ^ (-(j : ℝ)))
    (N : ℕ) :
    ∃ (coeff : ℤ → ℝ → ℂ) (C_N : ℝ), 0 < C_N ∧
      (∀ l : ℤ, ∀ r : ℝ, 1 ≤ r → ‖coeff l r‖ ≤ C_N * (1 + |(l : ℝ)|) ^ (-(N : ℝ))) ∧
      (∀ r : ℝ, 1 ≤ r → ∀ ρ : ℝ, 0 < ρ →
        HasSum (fun l : ℤ =>
          coeff l r * (χ₁ ρ * ePhase ((l : ℝ) * ρ / (4 * b))) * χ₀ ρ)
          (χ ρ * b_fn (r * ρ))) := by
  have hT : (0 : ℝ) < 4 * b := by linarith
  haveI : Fact (0 < 4 * b - 0) := ⟨by linarith⟩
  let g : ℝ → ℝ → ℂ := fun r ρ => χ ρ * b_fn (r * ρ)
  let coeff : ℤ → ℝ → ℂ := fun l r => AddCircle.fourierCoeffOn hT (g r) l
  have hg_supp : ∀ r : ℝ, tsupport (g r) ⊆ Ioo (0 : ℝ) (4 * b) := fun r =>
    (closure_mono (show Function.support (g r) ⊆ Function.support χ from
      fun ρ (hρ : g r ρ ≠ 0) h0 => hρ (by simp [g, h0]))).trans
      (hχ_supp.trans fun ρ hρ => ⟨lt_trans ha hρ.1, by linarith [hρ.2]⟩)
  have hg_smooth : ∀ r : ℝ, 1 ≤ r → ContDiff ℝ (∞ : WithTop ℕ∞) (g r) := by
    intro r hr
    rw [contDiff_iff_contDiffAt]
    intro ρ
    by_cases hρ : ρ ≤ a / 2
    · have hev : g r =ᶠ[nhds ρ] fun _ => (0 : ℂ) := by
        filter_upwards [isOpen_Iio.mem_nhds (by linarith : ρ < a)] with t ht
        have hχ0 : χ t = 0 := by
          by_contra hne
          exact not_lt.mpr (hχ_supp (subset_tsupport χ hne)).1.le ht
        simp [g, hχ0]
      exact contDiffAt_const.congr_of_eventuallyEq hev
    · push_neg at hρ
      have hrρ : 0 < r * ρ := mul_pos (by linarith) (by linarith)
      have hb_at : ContDiffAt ℝ (∞ : WithTop ℕ∞) b_fn (r * ρ) :=
        hb_smooth.contDiffAt (isOpen_Ioi.mem_nhds hrρ)
      have hlin : ContDiffAt ℝ (∞ : WithTop ℕ∞) (fun t : ℝ => r * t) ρ :=
        contDiffAt_const.mul contDiffAt_id
      exact hχ_smooth.contDiffAt.mul (hb_at.comp ρ hlin)
  have hderiv_bound : ∀ m : ℕ, ∃ M : ℝ, 0 ≤ M ∧
      ∀ r : ℝ, 1 ≤ r → ∀ ρ : ℝ, ‖iteratedDeriv m (g r) ρ‖ ≤ M := by
    intro m
    choose Cb hCb_pos hCb using hb_deriv
    have hχ_bdd : ∀ k : ℕ, ∃ Mχ : ℝ, 0 ≤ Mχ ∧ ∀ ρ ∈ Icc a b, ‖iteratedDeriv k χ ρ‖ ≤ Mχ := by
      intro k
      obtain ⟨Mχ, hMχ⟩ := isCompact_Icc.exists_bound_of_continuousOn
        ((contDiff_iteratedDeriv_infty hχ_smooth k).continuous.continuousOn)
      exact ⟨max Mχ 0, le_max_right _ _, fun ρ hρ => (hMχ ρ hρ).trans (le_max_left _ _)⟩
    choose Mχ hMχ_nn hMχ using hχ_bdd
    refine ⟨∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) * Mχ (m - j) * Cb j * a ^ (-(j : ℝ)),
      Finset.sum_nonneg fun j _ => by
        have := hMχ_nn (m - j); have := (hCb_pos j).le
        have : 0 ≤ a ^ (-(j : ℝ)) := Real.rpow_nonneg ha.le _
        positivity,
      fun r hr ρ => ?_⟩
    by_cases hρ_mem : ρ ∈ Ioo a b
    · have hU : IsOpen (Ioi (a / 2)) := isOpen_Ioi
      have hρU : ρ ∈ Ioi (a / 2) := by show a / 2 < ρ; linarith [hρ_mem.1]
      have hbr_sm : ContDiffOn ℝ (∞ : WithTop ℕ∞) (fun t => b_fn (r * t)) (Ioi (a / 2)) :=
        hb_smooth.comp (contDiffOn_const.mul contDiffOn_id) fun t ht =>
          mul_pos (by linarith) (lt_trans (by positivity) ht)
      rw [iteratedDeriv_mul_on hU hχ_smooth.contDiffOn hbr_sm m ρ hρU]
      refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun j _ => ?_)
      have hrρ : r * ρ ∈ Ioi (0 : ℝ) := mul_pos (by linarith) (lt_trans ha hρ_mem.1)
      rw [iteratedDeriv_comp_const_mul_on isOpen_Ioi hb_smooth r j ρ hrρ,
          norm_mul, norm_mul, norm_mul, Complex.norm_natCast,
          Complex.norm_real, Real.norm_of_nonneg (pow_nonneg (by linarith) j)]
      have h1 : ‖iteratedDeriv (m - j) χ ρ‖ ≤ Mχ (m - j) :=
        hMχ (m - j) ρ ⟨hρ_mem.1.le, hρ_mem.2.le⟩
      have h2 : ‖iteratedDeriv j b_fn (r * ρ)‖ ≤ Cb j * (r * ρ) ^ (-(j : ℝ)) :=
        hCb j (r * ρ) hrρ
      have hcancel : r ^ j * (Cb j * (r * ρ) ^ (-(j : ℝ))) = Cb j * ρ ^ (-(j : ℝ)) := by
        have hr_pos : 0 < r := by linarith
        have hρ_pos : 0 < ρ := lt_trans ha hρ_mem.1
        rw [Real.mul_rpow hr_pos.le hρ_pos.le, ← Real.rpow_natCast r j]
        have hinv : r ^ (j : ℝ) * r ^ (-(j : ℝ)) = 1 := by
          rw [← Real.rpow_add hr_pos, add_neg_cancel, Real.rpow_zero]
        calc r ^ (j : ℝ) * (Cb j * (r ^ (-(j : ℝ)) * ρ ^ (-(j : ℝ))))
            = Cb j * ((r ^ (j : ℝ) * r ^ (-(j : ℝ))) * ρ ^ (-(j : ℝ))) := by ring
          _ = Cb j * ρ ^ (-(j : ℝ)) := by rw [hinv, one_mul]
      have hρa : ρ ^ (-(j : ℝ)) ≤ a ^ (-(j : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos ha hρ_mem.1.le (neg_nonpos.mpr (Nat.cast_nonneg j))
      have hMχ_nn' : 0 ≤ Mχ (m - j) := hMχ_nn (m - j)
      have hCb_nn' : 0 ≤ Cb j := (hCb_pos j).le
      calc (m.choose j : ℝ) * ‖iteratedDeriv (m - j) χ ρ‖ *
            (r ^ j * ‖iteratedDeriv j b_fn (r * ρ)‖)
          ≤ (m.choose j : ℝ) * Mχ (m - j) * (r ^ j * (Cb j * (r * ρ) ^ (-(j : ℝ)))) := by
            gcongr
        _ = (m.choose j : ℝ) * Mχ (m - j) * (Cb j * ρ ^ (-(j : ℝ))) := by rw [hcancel]
        _ ≤ (m.choose j : ℝ) * Mχ (m - j) * (Cb j * a ^ (-(j : ℝ))) := by
            gcongr
        _ = (m.choose j : ℝ) * Mχ (m - j) * Cb j * a ^ (-(j : ℝ)) := by ring
    · have hnot : ρ ∉ tsupport (g r) := by
        intro hmem
        have hsub : tsupport (g r) ⊆ tsupport χ :=
          closure_mono fun t ht h0 => ht (by simp [g, h0])
        exact hρ_mem (hχ_supp (hsub hmem))
      rw [iteratedDeriv_zero_of_not_mem_tsupport hnot m, norm_zero]
      exact Finset.sum_nonneg fun j _ => by
        have := hMχ_nn (m - j); have := (hCb_pos j).le
        have : 0 ≤ a ^ (-(j : ℝ)) := Real.rpow_nonneg ha.le _
        positivity
  let M_exp : ℕ := max N 2
  obtain ⟨M0, hM0_nn, hM0⟩ := hderiv_bound 0
  obtain ⟨MM, hMM_nn, hMM⟩ := hderiv_bound M_exp
  let C_M : ℝ := max M0 ((4 * b / Real.pi) ^ M_exp * MM) + 1
  have hCM_pos : 0 < C_M := by positivity
  have hcoeff_M : ∀ l : ℤ, ∀ r : ℝ, 1 ≤ r →
      ‖coeff l r‖ ≤ C_M * (1 + |(l : ℝ)|) ^ (-(M_exp : ℝ)) := by
    intro l r hr
    by_cases hl : l = 0
    · subst hl
      simp only [Int.cast_zero, abs_zero, add_zero, Real.one_rpow, mul_one]
      have h0 := norm_fourierCoeffOn_le hT (hg_smooth r hr).continuous hM0_nn
        (fun x _ => by simpa [iteratedDeriv_zero] using hM0 r hr x) 0
      exact h0.trans (le_trans (le_max_left _ _) (by linarith))
    · have hl_ge1 : (1 : ℝ) ≤ |(l : ℝ)| := by
        have : (1 : ℤ) ≤ |l| := Int.one_le_abs hl
        exact_mod_cast this
      have h1l : 1 + |(l : ℝ)| ≤ 2 * |(l : ℝ)| := by linarith
      have hnorm_eq := norm_fourierCoeffOn_iteratedDeriv hT (hg_smooth r hr) (hg_supp r) hl M_exp
      have hMM_le := norm_fourierCoeffOn_le hT
        ((contDiff_iteratedDeriv_infty (hg_smooth r hr) M_exp).continuous) hMM_nn
        (fun x _ => hMM r hr x) l
      have hpos1 : 0 < 1 + |(l : ℝ)| := by positivity
      have hposl : 0 < |(l : ℝ)| := by linarith
      have hdiv_le : (4 * b / (2 * Real.pi * |(l : ℝ)|)) ≤ (4 * b / Real.pi) * (1 + |(l : ℝ)|)⁻¹ := by
        rw [div_le_iff₀ (by positivity)]
        have : (4 * b / Real.pi) * (1 + |(l : ℝ)|)⁻¹ * (2 * Real.pi * |(l : ℝ)|) =
            4 * b * (2 * |(l : ℝ)| / (1 + |(l : ℝ)|)) := by
          field_simp [Real.pi_pos.ne', hpos1.ne']
        rw [this]
        have hge1 : 1 ≤ 2 * |(l : ℝ)| / (1 + |(l : ℝ)|) := by
          rw [one_le_div hpos1]; linarith
        nlinarith
      calc ‖coeff l r‖
          = (4 * b / (2 * Real.pi * |(l : ℝ)|)) ^ M_exp *
              ‖AddCircle.fourierCoeffOn hT (iteratedDeriv M_exp (g r)) l‖ := hnorm_eq
        _ ≤ ((4 * b / Real.pi) * (1 + |(l : ℝ)|)⁻¹) ^ M_exp * MM := by
            gcongr
        _ = ((4 * b / Real.pi) ^ M_exp * MM) * (1 + |(l : ℝ)|) ^ (-(M_exp : ℝ)) := by
            rw [mul_pow, inv_pow, Real.rpow_neg hpos1.le, Real.rpow_natCast]; ring
        _ ≤ C_M * (1 + |(l : ℝ)|) ^ (-(M_exp : ℝ)) := by
            gcongr
            exact le_trans (le_max_right _ _) (by linarith)
  refine ⟨coeff, C_M, hCM_pos, ?_, ?_⟩
  · intro l r hr
    refine (hcoeff_M l r hr).trans ?_
    have hpos1 : (1 : ℝ) ≤ 1 + |(l : ℝ)| := by linarith [abs_nonneg (l : ℝ)]
    have hNM : (N : ℝ) ≤ (M_exp : ℝ) := by exact_mod_cast le_max_left N 2
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hpos1 (by linarith)) hCM_pos.le
  · intro r hr ρ hρ
    by_cases hρ_supp : ρ ∈ tsupport χ₀
    · have hχ₁_eq : χ₁ ρ = 1 := hχ₁_one ρ hρ_supp
      have hρ_Ioo : ρ ∈ Ioo (a / 2) (2 * b) := hχ₀_supp hρ_supp
      have hρ_Ioc : ρ ∈ Ioc (0 : ℝ) (0 + (4 * b - 0)) := by
        simp only [zero_add, sub_zero, Set.mem_Ioc]
        exact ⟨hρ, by linarith [hρ_Ioo.2]⟩
      have hg0 : g r 0 = g r (0 + (4 * b - 0)) := by
        have h0_not : (0 : ℝ) ∉ tsupport (g r) := fun h => lt_irrefl _ (hg_supp r h).1
        have hT_not : (4 * b) ∉ tsupport (g r) := fun h => lt_irrefl _ (hg_supp r h).2
        simp only [zero_add, sub_zero]
        rw [image_eq_zero_of_notMem_tsupport h0_not, image_eq_zero_of_notMem_tsupport hT_not]
      let G : C(AddCircle (4 * b - 0), ℂ) :=
        ⟨AddCircle.liftIoc (4 * b - 0) 0 (g r),
          AddCircle.liftIoc_continuous hg0 (hg_smooth r hr).continuous.continuousOn⟩
      have hfc_eq : ∀ l : ℤ, fourierCoeff G l = coeff l r := fun _ => rfl
      have hsum_coeff : Summable (fourierCoeff G) := by
        refine Summable.of_norm_bounded (g := fun l : ℤ => C_M * (1 + |(l : ℝ)|) ^ (-(2 : ℝ)))
          ((summable_int_one_add_abs_rpow (by norm_num : (1 : ℝ) < 2)).mul_left C_M) ?_
        intro l
        rw [hfc_eq l]
        refine (hcoeff_M l r hr).trans ?_
        have hpos1 : (1 : ℝ) ≤ 1 + |(l : ℝ)| := by linarith [abs_nonneg (l : ℝ)]
        have h2M : (2 : ℝ) ≤ (M_exp : ℝ) := by exact_mod_cast le_max_right N 2
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hpos1 (by linarith)) hCM_pos.le
      have hhas := AddCircle.hasSum_fourier_series_apply_of_summable hsum_coeff
        (ρ : AddCircle (4 * b - 0))
      have hGρ : G (ρ : AddCircle (4 * b - 0)) = g r ρ := by
        change AddCircle.liftIoc (4 * b - 0) 0 (g r) (ρ : AddCircle (4 * b - 0)) = g r ρ
        exact AddCircle.liftIoc_coe_apply hρ_Ioc
      rw [hGρ] at hhas
      have hmul := hhas.mul_right (χ₀ ρ)
      have htarget : g r ρ * χ₀ ρ = χ ρ * b_fn (r * ρ) := by
        by_cases hmem : ρ ∈ Icc a b
        · simp [g, hχ₀_one ρ hmem]
        · have hχ0 : χ ρ = 0 := by
            by_contra hne
            have h := hχ_supp (subset_tsupport χ hne)
            exact hmem ⟨h.1.le, h.2.le⟩
          simp [g, hχ0]
      rw [htarget] at hmul
      refine hmul.congr_fun fun l => ?_
      change coeff l r * (χ₁ ρ * ePhase ((l : ℝ) * ρ / (4 * b))) * χ₀ ρ =
        fourierCoeff G l • AddCircle.fourier l (ρ : AddCircle (4 * b - 0)) * χ₀ ρ
      rw [hfc_eq l, smul_eq_mul, AddCircle.fourier_coe_apply, sub_zero, hχ₁_eq, one_mul]
      congr 2
      unfold ePhase
      congr 1
      push_cast
      ring
    · have hχ₀0 : χ₀ ρ = 0 := image_eq_zero_of_notMem_tsupport hρ_supp
      have hχ0 : χ ρ = 0 := by
        by_contra hne
        have hIcc : ρ ∈ Icc a b := ⟨(hχ_supp (subset_tsupport χ hne)).1.le,
          (hχ_supp (subset_tsupport χ hne)).2.le⟩
        have h1 : χ₀ ρ = 1 := hχ₀_one ρ hIcc
        rw [hχ₀0] at h1
        exact zero_ne_one h1
      simp only [hχ₀0, mul_zero, hχ0, zero_mul]
      exact hasSum_zero

open LineDeriv in
private lemma schwartz_fourierInv_iter_lineDeriv_norm_le_cw (d : ℕ) (m z : Space d)
    (k : ℕ) (f : SchwartzMap (Space d) ℂ) :
    |inner ℝ z m| ^ k * ‖invFourierTransform (fun ξ => f ξ) z‖ ≤
      (2 * Real.pi)⁻¹ ^ k *
        ∫ ξ : Space d, ‖(((fun h : SchwartzMap (Space d) ℂ => ∂_{m} h)^[k] f) : Space d → ℂ) ξ‖ := by
  have hstep : ∀ (j : ℕ) (g : SchwartzMap (Space d) ℂ),
      (𝓕⁻ ((fun h : SchwartzMap (Space d) ℂ => ∂_{m} h)^[j] g) : SchwartzMap (Space d) ℂ) z =
        (-(2 * (Real.pi : ℂ) * Complex.I)) ^ j * (((inner ℝ z m : ℝ) : ℂ) ^ j) *
          (𝓕⁻ g : SchwartzMap (Space d) ℂ) z := by
    intro j
    induction j with
    | zero => intro g; simp
    | succ j ih =>
      intro g
      rw [Function.iterate_succ_apply']
      have h1 : (𝓕⁻ (∂_{m} ((fun h : SchwartzMap (Space d) ℂ => ∂_{m} h)^[j] g)) :
            SchwartzMap (Space d) ℂ) z =
          -(2 * (Real.pi : ℂ) * Complex.I) * ((inner ℝ z m : ℝ) : ℂ) *
            (𝓕⁻ ((fun h : SchwartzMap (Space d) ℂ => ∂_{m} h)^[j] g) :
              SchwartzMap (Space d) ℂ) z := by
        rw [SchwartzMap.fourierInv_lineDerivOp_eq]
        have htg : (inner ℝ · m).HasTemperateGrowth := by fun_prop
        simp [htg, Complex.real_smul]; ring
      rw [h1, ih, pow_succ, pow_succ]; ring
  have hinv_eq : ∀ g : SchwartzMap (Space d) ℂ,
      (𝓕⁻ g : SchwartzMap (Space d) ℂ) z = invFourierTransform (fun ξ => g ξ) z := by
    intro g
    rw [invFourierTransform_eq_mathlib_fourierInv, SchwartzMap.fourierInv_coe]
  have hnorm_eq :
      ‖(𝓕⁻ ((fun h : SchwartzMap (Space d) ℂ => ∂_{m} h)^[k] f) : SchwartzMap (Space d) ℂ) z‖ =
        (2 * Real.pi) ^ k * (|inner ℝ z m| ^ k * ‖invFourierTransform (fun ξ => f ξ) z‖) := by
    rw [hstep k f, hinv_eq f, norm_mul, norm_mul, norm_pow, norm_pow, norm_neg, norm_mul, norm_mul,
      Complex.norm_I, mul_one, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
      Complex.norm_real, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (by norm_num), Real.norm_of_nonneg Real.pi_pos.le,
      Real.norm_eq_abs, mul_assoc]
  have hle_int :
      ‖(𝓕⁻ ((fun h : SchwartzMap (Space d) ℂ => ∂_{m} h)^[k] f) : SchwartzMap (Space d) ℂ) z‖ ≤
        ∫ ξ : Space d, ‖(((fun h : SchwartzMap (Space d) ℂ => ∂_{m} h)^[k] f) : Space d → ℂ) ξ‖ := by
    rw [hinv_eq]
    unfold invFourierTransform
    calc ‖∫ ξ : Space d, (((fun h : SchwartzMap (Space d) ℂ => ∂_{m} h)^[k] f) : Space d → ℂ) ξ *
            ePhase (inner ℝ z ξ)‖
        ≤ ∫ ξ : Space d, ‖(((fun h : SchwartzMap (Space d) ℂ => ∂_{m} h)^[k] f) : Space d → ℂ) ξ *
            ePhase (inner ℝ z ξ)‖ := norm_integral_le_integral_norm _
      _ = ∫ ξ : Space d, ‖(((fun h : SchwartzMap (Space d) ℂ => ∂_{m} h)^[k] f) : Space d → ℂ) ξ‖ := by
            congr 1; funext ξ; rw [norm_mul, norm_ePhase, mul_one]
  rw [hnorm_eq] at hle_int
  have h2pi_pos : 0 < (2 * Real.pi) ^ k := by positivity
  calc |inner ℝ z m| ^ k * ‖invFourierTransform (fun ξ => f ξ) z‖
      = (2 * Real.pi)⁻¹ ^ k *
          ((2 * Real.pi) ^ k * (|inner ℝ z m| ^ k * ‖invFourierTransform (fun ξ => f ξ) z‖)) := by
        rw [inv_pow, ← mul_assoc, inv_mul_cancel₀ h2pi_pos.ne', one_mul]
    _ ≤ (2 * Real.pi)⁻¹ ^ k *
          ∫ ξ : Space d, ‖(((fun h : SchwartzMap (Space d) ℂ => ∂_{m} h)^[k] f) : Space d → ℂ) ξ‖ :=
        mul_le_mul_of_nonneg_left hle_int (by positivity)

open LineDeriv in
private lemma schwartz_iter_lineDeriv_eq_iteratedDeriv_cw (d : ℕ) (m : Space d) :
    ∀ (k : ℕ) (f : SchwartzMap (Space d) ℂ) (ξ : Space d) (s : ℝ),
      iteratedDeriv k (fun u : ℝ => (f : Space d → ℂ) (ξ + u • m)) s =
        (((fun h : SchwartzMap (Space d) ℂ => ∂_{m} h)^[k] f) : Space d → ℂ) (ξ + s • m) := by
  intro k
  induction k with
  | zero => intro f ξ s; simp [iteratedDeriv_zero]
  | succ k ih =>
    intro f ξ s
    rw [iteratedDeriv_succ]
    have hfun : iteratedDeriv k (fun u : ℝ => (f : Space d → ℂ) (ξ + u • m)) =
        fun u : ℝ => (((fun h : SchwartzMap (Space d) ℂ => ∂_{m} h)^[k] f) : Space d → ℂ) (ξ + u • m) :=
      funext fun u => ih f ξ u
    rw [hfun, Function.iterate_succ_apply']
    set h : SchwartzMap (Space d) ℂ := (fun g : SchwartzMap (Space d) ℂ => ∂_{m} g)^[k] f
    have hlin : HasDerivAt (fun u : ℝ => ξ + u • m) m s := by
      simpa [one_smul] using ((hasDerivAt_id s).smul_const m).const_add ξ
    have hfderiv : HasFDerivAt (h : Space d → ℂ) (fderiv ℝ (h : Space d → ℂ) (ξ + s • m)) (ξ + s • m) :=
      ((h.smooth (⊤ : ℕ∞)).differentiable (by simp) (ξ + s • m)).hasFDerivAt
    have hcomp : HasDerivAt (fun u : ℝ => (h : Space d → ℂ) (ξ + u • m))
        (fderiv ℝ (h : Space d → ℂ) (ξ + s • m) m) s := by
      simpa [Function.comp_def] using hfderiv.comp_hasDerivAt s hlin
    rw [hcomp.deriv, SchwartzMap.lineDerivOp_apply_eq_fderiv]

private lemma iteratedDeriv_mul_ePhase_comp {Φ : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U)
    (hΦ : ContDiffOn ℝ (∞ : WithTop ℕ∞) Φ U) (c : ℝ) :
    ∀ (k : ℕ) (P : ℝ → ℂ), ContDiffOn ℝ (∞ : WithTop ℕ∞) P U →
      ∀ s ∈ U,
        iteratedDeriv k (fun u => P u * ePhase (c * Φ u)) s =
          ((fun Q : ℝ → ℂ => fun u => deriv Q u + (2 * Real.pi * Complex.I * c) * ((deriv Φ u : ℝ) : ℂ) * Q u)^[k] P s) *
            ePhase (c * Φ s) := by
  let Dc : (ℝ → ℂ) → (ℝ → ℂ) :=
    fun Q u => deriv Q u + (2 * Real.pi * Complex.I * c) * ((deriv Φ u : ℝ) : ℂ) * Q u
  have hDc_sm : ∀ Q : ℝ → ℂ, ContDiffOn ℝ (∞ : WithTop ℕ∞) Q U → ContDiffOn ℝ (∞ : WithTop ℕ∞) (Dc Q) U := by
    intro Q hQ
    have h1 : ContDiffOn ℝ (∞ : WithTop ℕ∞) (deriv Q) U := contDiffOn_deriv_infty hU hQ
    have h2 : ContDiffOn ℝ (∞ : WithTop ℕ∞) (deriv Φ) U := contDiffOn_deriv_infty hU hΦ
    exact h1.add ((contDiffOn_const.mul (Complex.ofRealCLM.contDiff.comp_contDiffOn h2)).mul hQ)
  intro k
  induction k with
  | zero => intro P _ s _; simp [iteratedDeriv_zero]
  | succ k ih =>
    intro P hP s hs
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv k (fun u => P u * ePhase (c * Φ u)) =ᶠ[nhds s]
        fun u => (Dc^[k] P u) * ePhase (c * Φ u) := by
      filter_upwards [hU.mem_nhds hs] with u hu
      exact ih P hP u hu
    rw [hev.deriv_eq, Function.iterate_succ_apply']
    have hQk_sm : ContDiffOn ℝ (∞ : WithTop ℕ∞) (Dc^[k] P) U := by
      clear ih hev s hs
      induction k with
      | zero => exact hP
      | succ k ihk => rw [Function.iterate_succ_apply']; exact hDc_sm _ ihk
    have hQ_deriv : HasDerivAt (Dc^[k] P) (deriv (Dc^[k] P) s) s :=
      ((hQk_sm.contDiffAt (hU.mem_nhds hs)).differentiableAt (by simp)).hasDerivAt
    have hΦ_deriv : HasDerivAt Φ (deriv Φ s) s :=
      ((hΦ.contDiffAt (hU.mem_nhds hs)).differentiableAt (by simp)).hasDerivAt
    have hph_deriv : HasDerivAt (fun u => ePhase (c * Φ u))
        (((2 * Real.pi * Complex.I * c) * ((deriv Φ s : ℝ) : ℂ)) * ePhase (c * Φ s)) s := by
      unfold ePhase
      have harg : HasDerivAt (fun u : ℝ => (2 * Real.pi * Complex.I : ℂ) * ((c * Φ u : ℝ) : ℂ))
          ((2 * Real.pi * Complex.I * c) * ((deriv Φ s : ℝ) : ℂ)) s := by
        have h1 : HasDerivAt (fun u : ℝ => c * Φ u) (c * deriv Φ s) s := hΦ_deriv.const_mul c
        have h2 : HasDerivAt (fun u : ℝ => ((c * Φ u : ℝ) : ℂ)) ((c * deriv Φ s : ℝ) : ℂ) s :=
          h1.ofReal_comp
        simpa [Complex.ofReal_mul, mul_assoc] using h2.const_mul (2 * Real.pi * Complex.I : ℂ)
      simpa [mul_comm] using harg.cexp
    have hprod := hQ_deriv.mul hph_deriv
    rw [show (fun u => Dc^[k] P u * ePhase (c * Φ u)) = Dc^[k] P * fun u => ePhase (c * Φ u) from rfl,
        hprod.deriv]
    dsimp only [Dc]
    ring

private lemma radial_phase_multiplier_L1_bound (d : ℕ) {a b : ℝ} (ha : 0 < a) (hab : a < b)
    {χ₁ : ℝ → ℂ}
    (hχ₁_smooth : ContDiff ℝ (∞ : WithTop ℕ∞) χ₁)
    (hχ₁_cpt : HasCompactSupport χ₁)
    (hχ₁_supp : tsupport χ₁ ⊆ Ioo (a / 4) (4 * b)) :
    ∃ C_m : ℝ, 0 < C_m ∧
      ∀ l : ℤ,
        ∫⁻ x : Space d,
          ENNReal.ofReal
            ‖invFourierTransform (fun ξ : Space d => χ₁ ‖ξ‖ * ePhase ((l : ℝ) * ‖ξ‖ / (4 * b))) x‖ ≤
          ENNReal.ofReal (C_m * (1 + |(l : ℝ)|) ^ ((d : ℝ) + 1)) := by
  have hχ₁_Ioi : tsupport χ₁ ⊆ Ioi (0 : ℝ) :=
    hχ₁_supp.trans fun ρ hρ => lt_trans (by positivity) hρ.1
  obtain ⟨hχ₁_rad_sm, hχ₁_rad_cpt⟩ := contDiff_radial_of_tsupport_Ioi (d := d) hχ₁_smooth hχ₁_cpt hχ₁_Ioi
  let K_ann : Set (Space d) := {ξ : Space d | a / 4 ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ 4 * b}
  have hKann_cpt : IsCompact K_ann :=
    (isCompact_closedBall (0 : Space d) (4 * b)).of_isClosed_subset
      ((isClosed_Ici.preimage continuous_norm).inter (isClosed_Iic.preimage continuous_norm))
      fun ξ hξ => by simpa [Metric.mem_closedBall, dist_zero_right] using hξ.2
  have hfl_sm_cpt : ∀ l : ℤ,
      ContDiff ℝ (∞ : WithTop ℕ∞) (fun ξ : Space d => χ₁ ‖ξ‖ * ePhase ((l : ℝ) * ‖ξ‖ / (4 * b))) ∧
      HasCompactSupport (fun ξ : Space d => χ₁ ‖ξ‖ * ePhase ((l : ℝ) * ‖ξ‖ / (4 * b))) := by
    intro l
    refine ⟨?_, ?_⟩
    · rw [contDiff_iff_contDiffAt]
      intro ξ
      by_cases hξ : ξ = 0
      · subst hξ
        have hev : (fun x : Space d => χ₁ ‖x‖ * ePhase ((l : ℝ) * ‖x‖ / (4 * b))) =ᶠ[nhds (0 : Space d)]
            fun _ => (0 : ℂ) := by
          filter_upwards [Metric.ball_mem_nhds (0 : Space d) (by positivity : 0 < a / 4)] with x hx
          rw [Metric.mem_ball, dist_zero_right] at hx
          have h0 : χ₁ ‖x‖ = 0 := by
            by_contra hne
            linarith [(hχ₁_supp (subset_tsupport χ₁ hne)).1]
          simp [h0]
        exact contDiffAt_const.congr_of_eventuallyEq hev
      · have harg : ContDiffAt ℝ (∞ : WithTop ℕ∞) (fun x : Space d => (l : ℝ) * ‖x‖ / (4 * b)) ξ :=
          (contDiffAt_const.mul (contDiffAt_norm_of_ne_zero hξ)).div_const (4 * b)
        exact hχ₁_rad_sm.contDiffAt.mul (contDiff_ePhase.contDiffAt.comp ξ harg)
    · exact hχ₁_rad_cpt.of_isClosed_subset (isClosed_tsupport _)
        (closure_mono fun ξ hξ h0 => hξ (by simp [h0]))
  let basis : Fin d → Space d := fun i => EuclideanSpace.single i (1 : ℝ)
  have hbasis_norm : ∀ i : Fin d, ‖basis i‖ = 1 := fun i => by simp [basis]
  have hnorm_deriv_bdd : ∀ (i : Fin d) (j : ℕ), ∃ M : ℝ, 0 ≤ M ∧
      ∀ ξ ∈ K_ann, ‖iteratedDeriv j (fun u : ℝ => ‖ξ + u • basis i‖) 0‖ ≤ M := by
    intro i j
    have hcont : ContinuousOn (fun ξ : Space d => iteratedDeriv j (fun u : ℝ => ‖ξ + u • basis i‖) 0) K_ann := by
      have hcd_iter : ContDiffOn ℝ (∞ : WithTop ℕ∞) (iteratedFDeriv ℝ j (fun ξ : Space d => ‖ξ‖))
          {ξ : Space d | ξ ≠ 0} := fun ξ hξ =>
        ((contDiffAt_norm_of_ne_zero hξ).iteratedFDeriv_right (by simp)).contDiffWithinAt
      have heq_fderiv : ∀ ξ ∈ K_ann,
          iteratedDeriv j (fun u : ℝ => ‖ξ + u • basis i‖) 0 =
            iteratedFDeriv ℝ j (fun x : Space d => ‖x‖) ξ (fun _ => basis i) := by
        intro ξ hξ
        have hξ_ne : ξ ≠ 0 := by
          intro h0; have hge := hξ.1; rw [h0, norm_zero] at hge; linarith
        have hgen : ∀ (k : ℕ) (x : Space d), x ≠ 0 →
            iteratedDeriv k (fun u : ℝ => ‖x + u • basis i‖) 0 =
              iteratedFDeriv ℝ k (fun y : Space d => ‖y‖) x (fun _ => basis i) := by
          intro k
          induction k with
          | zero => intro x _; simp [iteratedDeriv_zero]
          | succ k ihk =>
            intro x hx
            rw [iteratedDeriv_succ]
            have hU : IsOpen {u : ℝ | x + u • basis i ≠ 0} :=
              isOpen_ne.preimage (continuous_const.add (continuous_id.smul continuous_const))
            have h0U : (0 : ℝ) ∈ {u : ℝ | x + u • basis i ≠ 0} := by simpa using hx
            have hev : iteratedDeriv k (fun u : ℝ => ‖x + u • basis i‖) =ᶠ[nhds (0 : ℝ)]
                fun u => iteratedFDeriv ℝ k (fun y : Space d => ‖y‖) (x + u • basis i) (fun _ => basis i) := by
              filter_upwards [hU.mem_nhds h0U] with u hu
              have hshift : (fun t : ℝ => ‖x + t • basis i‖) =
                  fun t => (fun v => ‖(x + u • basis i) + v • basis i‖) (t - u) := by
                funext t; congr 1; rw [sub_smul]; abel
              have h1 := iteratedDeriv_comp_sub_const (f := fun v => ‖(x + u • basis i) + v • basis i‖) k u
              have h2 := congrFun h1 u
              rw [sub_self] at h2
              rw [hshift, h2]
              exact ihk (x + u • basis i) hu
            rw [hev.deriv_eq]
            have hcd : ContDiffAt ℝ (1 : WithTop ℕ∞) (iteratedFDeriv ℝ k (fun y : Space d => ‖y‖)) x :=
              (contDiffAt_norm_of_ne_zero hx).iteratedFDeriv_right (m := (1 : WithTop ℕ∞)) (by simp)
            have hlin : HasDerivAt (fun u : ℝ => x + u • basis i) (basis i) (0 : ℝ) := by
              simpa [one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const (basis i)).const_add x
            let heval := ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => Space d) ℝ (fun _ => basis i)
            have hfx : HasFDerivAt (fun y : Space d => heval (iteratedFDeriv ℝ k (fun z : Space d => ‖z‖) y))
                (heval.comp (fderiv ℝ (iteratedFDeriv ℝ k (fun z : Space d => ‖z‖)) x)) x :=
              heval.hasFDerivAt.comp x (hcd.differentiableAt (by simp)).hasFDerivAt
            have hfx0 : HasFDerivAt (fun y : Space d => heval (iteratedFDeriv ℝ k (fun z : Space d => ‖z‖) y))
                (heval.comp (fderiv ℝ (iteratedFDeriv ℝ k (fun z : Space d => ‖z‖)) x)) (x + (0 : ℝ) • basis i) := by
              simpa using hfx
            have hcomp : HasDerivAt
                (fun u : ℝ => iteratedFDeriv ℝ k (fun y : Space d => ‖y‖) (x + u • basis i) (fun _ => basis i))
                (heval (fderiv ℝ (iteratedFDeriv ℝ k (fun y : Space d => ‖y‖)) x (basis i))) (0 : ℝ) := by
              simpa [Function.comp_def, heval] using hfx0.comp_hasDerivAt (0 : ℝ) hlin
            rw [hcomp.deriv, iteratedFDeriv_succ_apply_left]
            rfl
        exact hgen j ξ hξ_ne
      refine ContinuousOn.congr ?_ heq_fderiv
      let heval := ContinuousMultilinearMap.apply ℝ (fun _ : Fin j => Space d) ℝ (fun _ => basis i)
      exact (heval.continuous.comp_continuousOn hcd_iter.continuousOn).mono fun ξ (hξ : ξ ∈ K_ann) => by
        intro h0; have hge := hξ.1; rw [h0, norm_zero] at hge; linarith
    obtain ⟨M, hM⟩ := hKann_cpt.exists_bound_of_continuousOn hcont
    exact ⟨max M 0, le_max_right _ _, fun ξ hξ => (hM ξ hξ).trans (le_max_left _ _)⟩
  have hχ₁_deriv_bdd : ∀ (i : Fin d) (j : ℕ), ∃ M : ℝ, 0 ≤ M ∧
      ∀ ξ ∈ K_ann, ‖iteratedDeriv j (fun u : ℝ => χ₁ ‖ξ + u • basis i‖) 0‖ ≤ M := by
    intro i j
    have hcont : ContinuousOn (fun ξ : Space d => iteratedDeriv j (fun u : ℝ => χ₁ ‖ξ + u • basis i‖) 0) K_ann := by
      have heq_fderiv : ∀ ξ ∈ K_ann,
          iteratedDeriv j (fun u : ℝ => χ₁ ‖ξ + u • basis i‖) 0 =
            iteratedFDeriv ℝ j (fun x : Space d => χ₁ ‖x‖) ξ (fun _ => basis i) := by
        intro ξ _
        have hgen : ∀ (k : ℕ) (x : Space d),
            iteratedDeriv k (fun u : ℝ => χ₁ ‖x + u • basis i‖) 0 =
              iteratedFDeriv ℝ k (fun y : Space d => χ₁ ‖y‖) x (fun _ => basis i) := by
          intro k
          induction k with
          | zero => intro x; simp [iteratedDeriv_zero]
          | succ k ihk =>
            intro x
            rw [iteratedDeriv_succ]
            have hev : iteratedDeriv k (fun u : ℝ => χ₁ ‖x + u • basis i‖) =
                fun u => iteratedFDeriv ℝ k (fun y : Space d => χ₁ ‖y‖) (x + u • basis i) (fun _ => basis i) := by
              funext u
              have hshift : (fun t : ℝ => χ₁ ‖x + t • basis i‖) =
                  fun t => (fun v => χ₁ ‖(x + u • basis i) + v • basis i‖) (t - u) := by
                funext t; congr 2; rw [sub_smul]; abel
              have h1 := iteratedDeriv_comp_sub_const (f := fun v => χ₁ ‖(x + u • basis i) + v • basis i‖) k u
              have h2 := congrFun h1 u
              rw [sub_self] at h2
              rw [hshift, h2]
              exact ihk (x + u • basis i)
            rw [hev]
            have hcd : ContDiffAt ℝ (1 : WithTop ℕ∞) (iteratedFDeriv ℝ k (fun y : Space d => χ₁ ‖y‖)) x :=
              hχ₁_rad_sm.contDiffAt.iteratedFDeriv_right (m := (1 : WithTop ℕ∞)) (by simp)
            have hlin : HasDerivAt (fun u : ℝ => x + u • basis i) (basis i) (0 : ℝ) := by
              simpa [one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const (basis i)).const_add x
            let heval := ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => Space d) ℂ (fun _ => basis i)
            have hfx : HasFDerivAt (fun y : Space d => heval (iteratedFDeriv ℝ k (fun z : Space d => χ₁ ‖z‖) y))
                (heval.comp (fderiv ℝ (iteratedFDeriv ℝ k (fun z : Space d => χ₁ ‖z‖)) x)) x :=
              heval.hasFDerivAt.comp x (hcd.differentiableAt (by simp)).hasFDerivAt
            have hfx0 : HasFDerivAt (fun y : Space d => heval (iteratedFDeriv ℝ k (fun z : Space d => χ₁ ‖z‖) y))
                (heval.comp (fderiv ℝ (iteratedFDeriv ℝ k (fun z : Space d => χ₁ ‖z‖)) x)) (x + (0 : ℝ) • basis i) := by
              simpa using hfx
            have hcomp : HasDerivAt
                (fun u : ℝ => iteratedFDeriv ℝ k (fun y : Space d => χ₁ ‖y‖) (x + u • basis i) (fun _ => basis i))
                (heval (fderiv ℝ (iteratedFDeriv ℝ k (fun y : Space d => χ₁ ‖y‖)) x (basis i))) (0 : ℝ) := by
              simpa [Function.comp_def, heval] using hfx0.comp_hasDerivAt (0 : ℝ) hlin
            rw [hcomp.deriv, iteratedFDeriv_succ_apply_left]
            rfl
        exact hgen j ξ
      refine ContinuousOn.congr ?_ heq_fderiv
      let heval := ContinuousMultilinearMap.apply ℝ (fun _ : Fin j => Space d) ℂ (fun _ => basis i)
      exact (heval.continuous.comp (hχ₁_rad_sm.continuous_iteratedFDeriv (by simp))).continuousOn
    obtain ⟨M, hM⟩ := hKann_cpt.exists_bound_of_continuousOn hcont
    exact ⟨max M 0, le_max_right _ _, fun ξ hξ => (hM ξ hξ).trans (le_max_left _ _)⟩
  have hDc_bdd : ∀ (i : Fin d) (k n : ℕ), ∃ C : ℝ, 0 ≤ C ∧
      ∀ (c : ℝ) (ξ : Space d), ξ ∈ K_ann →
        ‖iteratedDeriv n
          ((fun Q : ℝ → ℂ => fun u =>
              deriv Q u + (2 * Real.pi * Complex.I * c) * ((deriv (fun t => ‖ξ + t • basis i‖) u : ℝ) : ℂ) * Q u)^[k]
            (fun u => χ₁ ‖ξ + u • basis i‖)) 0‖ ≤ C * (1 + |c|) ^ k := by
    intro i k
    induction k with
    | zero =>
      intro n
      obtain ⟨M, hM_nn, hM⟩ := hχ₁_deriv_bdd i n
      exact ⟨M, hM_nn, fun c ξ hξ => by simpa using hM ξ hξ⟩
    | succ k ih =>
      intro n
      obtain ⟨C1, hC1_nn, hC1⟩ := ih (n + 1)
      choose Cj hCj_nn hCj using fun j : ℕ => ih j
      choose Mj hMj_nn hMj using fun j : ℕ => hnorm_deriv_bdd i (j + 1)
      let Ctot : ℝ := C1 + 2 * Real.pi * ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * Mj (n - j) * Cj j
      refine ⟨Ctot, by
        have hsum_nn : 0 ≤ ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * Mj (n - j) * Cj j :=
          Finset.sum_nonneg fun j _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hMj_nn _)) (hCj_nn _)
        have := Real.pi_pos.le
        positivity, fun c ξ hξ => ?_⟩
      let Φ : ℝ → ℝ := fun u => ‖ξ + u • basis i‖
      let U : Set ℝ := {u : ℝ | ξ + u • basis i ≠ 0}
      have hU : IsOpen U := isOpen_ne.preimage (continuous_const.add (continuous_id.smul continuous_const))
      have h0U : (0 : ℝ) ∈ U := by
        show ξ + (0 : ℝ) • basis i ≠ 0
        rw [zero_smul, add_zero]
        intro h0; have hge := hξ.1; rw [h0, norm_zero] at hge; linarith
      have hΦ_sm : ContDiffOn ℝ (∞ : WithTop ℕ∞) Φ U := fun u hu =>
        ((contDiffAt_norm_of_ne_zero hu).comp u
          (contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const))).contDiffWithinAt
      let Dc : (ℝ → ℂ) → (ℝ → ℂ) :=
        fun Q u => deriv Q u + (2 * Real.pi * Complex.I * c) * ((deriv Φ u : ℝ) : ℂ) * Q u
      have hQ_sm : ContDiffOn ℝ (∞ : WithTop ℕ∞) (Dc^[k] (fun u => χ₁ ‖ξ + u • basis i‖)) U := by
        have hP0 : ContDiffOn ℝ (∞ : WithTop ℕ∞) (fun u => χ₁ ‖ξ + u • basis i‖) U :=
          (hχ₁_rad_sm.comp (contDiff_const.add (contDiff_id.smul contDiff_const))).contDiffOn
        clear ih C1 hC1_nn hC1 Cj hCj_nn hCj Mj hMj_nn hMj Ctot
        induction k with
        | zero => exact hP0
        | succ k ihk =>
          rw [Function.iterate_succ_apply']
          have h1 : ContDiffOn ℝ (∞ : WithTop ℕ∞) (deriv (Dc^[k] (fun u => χ₁ ‖ξ + u • basis i‖))) U :=
            contDiffOn_deriv_infty hU ihk
          have h2 : ContDiffOn ℝ (∞ : WithTop ℕ∞) (deriv Φ) U := contDiffOn_deriv_infty hU hΦ_sm
          exact h1.add ((contDiffOn_const.mul (Complex.ofRealCLM.contDiff.comp_contDiffOn h2)).mul ihk)
      set Q : ℝ → ℂ := Dc^[k] (fun u => χ₁ ‖ξ + u • basis i‖)
      rw [Function.iterate_succ_apply']
      have hderivQ_sm : ContDiffOn ℝ (∞ : WithTop ℕ∞) (deriv Q) U := contDiffOn_deriv_infty hU hQ_sm
      have hdΦ_sm : ContDiffOn ℝ (∞ : WithTop ℕ∞) (fun u => ((deriv Φ u : ℝ) : ℂ)) U :=
        Complex.ofRealCLM.contDiff.comp_contDiffOn (contDiffOn_deriv_infty hU hΦ_sm)
      have hadd_eq : iteratedDeriv n (Dc Q) 0 =
          iteratedDeriv n (deriv Q) 0 +
            (2 * Real.pi * Complex.I * c) *
              iteratedDeriv n (fun u => ((deriv Φ u : ℝ) : ℂ) * Q u) 0 := by
        have h1 : Dc Q = deriv Q + fun u => (2 * Real.pi * Complex.I * c) * (((deriv Φ u : ℝ) : ℂ) * Q u) := by
          funext u; dsimp only [Dc, Pi.add_apply]; ring
        have h1' : ContDiffAt ℝ n (deriv Q) 0 := (hderivQ_sm.contDiffAt (hU.mem_nhds h0U)).of_le (by simp)
        have h2' : ContDiffAt ℝ n (fun u => (2 * Real.pi * Complex.I * c) * (((deriv Φ u : ℝ) : ℂ) * Q u)) 0 :=
          ((contDiffOn_const.mul (hdΦ_sm.mul hQ_sm)).contDiffAt (hU.mem_nhds h0U)).of_le (by simp)
        rw [h1, iteratedDeriv_add (n := n) (x := (0 : ℝ)) h1' h2', iteratedDeriv_const_mul_field]
      rw [hadd_eq]
      refine le_trans (norm_add_le _ _) ?_
      have hterm1 : ‖iteratedDeriv n (deriv Q) 0‖ ≤ C1 * (1 + |c|) ^ (k + 1) := by
        rw [← iteratedDeriv_succ']
        have hge1 : (1 : ℝ) ≤ 1 + |c| := by linarith [abs_nonneg c]
        calc ‖iteratedDeriv (n + 1) Q 0‖
            ≤ C1 * (1 + |c|) ^ k := hC1 c ξ hξ
          _ = C1 * ((1 + |c|) ^ k * 1) := by ring
          _ ≤ C1 * ((1 + |c|) ^ k * (1 + |c|)) := by gcongr
          _ = C1 * (1 + |c|) ^ (k + 1) := by rw [pow_succ]
      have hterm2 :
          ‖(2 * Real.pi * Complex.I * c) *
              iteratedDeriv n (fun u => ((deriv Φ u : ℝ) : ℂ) * Q u) 0‖ ≤
            (2 * Real.pi * ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * Mj (n - j) * Cj j) *
              (1 + |c|) ^ (k + 1) := by
        rw [iteratedDeriv_mul_on hU hdΦ_sm hQ_sm n 0 h0U, norm_mul]
        have hpref : ‖(2 * Real.pi * Complex.I * c : ℂ)‖ = 2 * Real.pi * |c| := by
          rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one,
              show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
              Complex.norm_real, Complex.norm_real, Complex.norm_real,
              Real.norm_of_nonneg (by norm_num), Real.norm_of_nonneg Real.pi_pos.le,
              Real.norm_eq_abs]
        rw [hpref]
        have hsum_le :
            ‖∑ j ∈ Finset.range (n + 1),
              (n.choose j : ℂ) * iteratedDeriv (n - j) (fun u => ((deriv Φ u : ℝ) : ℂ)) 0 *
                iteratedDeriv j Q 0‖ ≤
              (∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * Mj (n - j) * Cj j) * (1 + |c|) ^ k := by
          rw [Finset.sum_mul]
          refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun j _ => ?_)
          rw [norm_mul, norm_mul, Complex.norm_natCast]
          have hdΦ_ofReal : iteratedDeriv (n - j) (fun u => ((deriv Φ u : ℝ) : ℂ)) 0 =
              ((iteratedDeriv (n - j + 1) Φ 0 : ℝ) : ℂ) := by
            rw [iteratedDeriv_ofReal_eq hU (contDiffOn_deriv_infty hU hΦ_sm) (n - j) 0 h0U,
                ← iteratedDeriv_succ']
          rw [hdΦ_ofReal, Complex.norm_real]
          have h1 : ‖iteratedDeriv (n - j + 1) Φ 0‖ ≤ Mj (n - j) := hMj (n - j) ξ hξ
          have h2 : ‖iteratedDeriv j Q 0‖ ≤ Cj j * (1 + |c|) ^ k := hCj j c ξ hξ
          have hMj_nn' : 0 ≤ Mj (n - j) := hMj_nn (n - j)
          calc (n.choose j : ℝ) * ‖iteratedDeriv (n - j + 1) Φ 0‖ * ‖iteratedDeriv j Q 0‖
              ≤ (n.choose j : ℝ) * Mj (n - j) * (Cj j * (1 + |c|) ^ k) := by gcongr
            _ = (n.choose j : ℝ) * Mj (n - j) * Cj j * (1 + |c|) ^ k := by ring
        calc (2 * Real.pi * |c|) *
              ‖∑ j ∈ Finset.range (n + 1),
                (n.choose j : ℂ) * iteratedDeriv (n - j) (fun u => ((deriv Φ u : ℝ) : ℂ)) 0 *
                  iteratedDeriv j Q 0‖
            ≤ (2 * Real.pi * (1 + |c|)) *
                ((∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * Mj (n - j) * Cj j) * (1 + |c|) ^ k) := by
              have hsum_nn : 0 ≤ ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * Mj (n - j) * Cj j :=
                Finset.sum_nonneg fun j _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hMj_nn _)) (hCj_nn _)
              gcongr
              linarith
          _ = (2 * Real.pi * ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * Mj (n - j) * Cj j) *
                (1 + |c|) ^ (k + 1) := by rw [pow_succ]; ring
      calc ‖iteratedDeriv n (deriv Q) 0‖ +
            ‖(2 * Real.pi * Complex.I * c) *
              iteratedDeriv n (fun u => ((deriv Φ u : ℝ) : ℂ) * Q u) 0‖
          ≤ C1 * (1 + |c|) ^ (k + 1) +
            (2 * Real.pi * ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * Mj (n - j) * Cj j) *
              (1 + |c|) ^ (k + 1) := add_le_add hterm1 hterm2
        _ = Ctot * (1 + |c|) ^ (k + 1) := by dsimp only [Ctot]; ring
  choose C_dc hCdc_nn hCdc using fun i : Fin d => hDc_bdd i (d + 1) 0
  obtain ⟨M0, hM0_nn, hM0⟩ : ∃ M0 : ℝ, 0 ≤ M0 ∧ ∀ ξ ∈ K_ann, ‖χ₁ ‖ξ‖‖ ≤ M0 := by
    obtain ⟨M, hM⟩ := hKann_cpt.exists_bound_of_continuousOn hχ₁_rad_sm.continuous.continuousOn
    exact ⟨max M 0, le_max_right _ _, fun ξ hξ => (hM ξ hξ).trans (le_max_left _ _)⟩
  have hvol_fin : volume K_ann < ⊤ := hKann_cpt.measure_lt_top
  let V_ann : ℝ := (volume K_ann).toReal
  have hV_nn : 0 ≤ V_ann := ENNReal.toReal_nonneg
  let C_scale : ℝ := max 1 (1 / (4 * b))
  have hCs_ge1 : 1 ≤ C_scale := le_max_left _ _
  have hC0_bound : ∀ (l : ℤ) (x : Space d),
      ‖invFourierTransform (fun ξ : Space d => χ₁ ‖ξ‖ * ePhase ((l : ℝ) * ‖ξ‖ / (4 * b))) x‖ ≤
        M0 * V_ann := by
    intro l x
    unfold invFourierTransform
    calc ‖∫ ξ : Space d, (χ₁ ‖ξ‖ * ePhase ((l : ℝ) * ‖ξ‖ / (4 * b))) * ePhase (inner ℝ x ξ)‖
        ≤ ∫ ξ : Space d, ‖(χ₁ ‖ξ‖ * ePhase ((l : ℝ) * ‖ξ‖ / (4 * b))) * ePhase (inner ℝ x ξ)‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ ξ : Space d, K_ann.indicator (fun _ => M0) ξ := by
          refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
            ((integrable_indicator_iff hKann_cpt.measurableSet).mpr
              (integrableOn_const (hs := hvol_fin.ne))) (ae_of_all _ fun ξ => ?_)
          dsimp only
          rw [norm_mul, norm_mul, norm_ePhase, norm_ePhase, mul_one, mul_one]
          by_cases hξ : ξ ∈ K_ann
          · simp [Set.indicator_apply, hξ, hM0 ξ hξ]
          · have h0 : χ₁ ‖ξ‖ = 0 := by
              by_contra hne
              have h := hχ₁_supp (subset_tsupport χ₁ hne)
              exact hξ ⟨h.1.le, h.2.le⟩
            simp [Set.indicator_apply, hξ, h0]
      _ = M0 * V_ann := by
          rw [integral_indicator hKann_cpt.measurableSet, setIntegral_const, smul_eq_mul, mul_comm]
          rfl
  have hCd_bound : ∀ (l : ℤ) (i : Fin d) (x : Space d),
      |x i| ^ (d + 1) *
        ‖invFourierTransform (fun ξ : Space d => χ₁ ‖ξ‖ * ePhase ((l : ℝ) * ‖ξ‖ / (4 * b))) x‖ ≤
        (2 * Real.pi)⁻¹ ^ (d + 1) * (C_dc i * C_scale ^ (d + 1) * V_ann) * (1 + |(l : ℝ)|) ^ (d + 1) := by
    intro l i x
    let fs : SchwartzMap (Space d) ℂ := (hfl_sm_cpt l).2.toSchwartzMap (hfl_sm_cpt l).1
    have hinner_eq : inner ℝ x (basis i) = x i := by
      rw [EuclideanSpace.inner_single_right]
      simp
    have h1 := schwartz_fourierInv_iter_lineDeriv_norm_le_cw d (basis i) x (d + 1) fs
    rw [hinner_eq] at h1
    refine le_trans h1 ?_
    have hint_le :
        ∫ ξ : Space d,
            ‖(((fun h : SchwartzMap (Space d) ℂ => LineDeriv.lineDerivOp (basis i) h)^[d + 1] fs) :
                Space d → ℂ) ξ‖ ≤
          (C_dc i * C_scale ^ (d + 1) * (1 + |(l : ℝ)|) ^ (d + 1)) * V_ann := by
      have hpw : ∀ ξ : Space d,
          ‖(((fun h : SchwartzMap (Space d) ℂ => LineDeriv.lineDerivOp (basis i) h)^[d + 1] fs) :
              Space d → ℂ) ξ‖ ≤
            K_ann.indicator (fun _ => C_dc i * C_scale ^ (d + 1) * (1 + |(l : ℝ)|) ^ (d + 1)) ξ := by
        intro ξ
        have heq := schwartz_iter_lineDeriv_eq_iteratedDeriv_cw d (basis i) (d + 1) fs ξ 0
        rw [zero_smul, add_zero] at heq
        rw [← heq]
        by_cases hξ : ξ ∈ K_ann
        · simp only [Set.indicator_apply, if_pos hξ]
          let U : Set ℝ := {u : ℝ | ξ + u • basis i ≠ 0}
          have hU : IsOpen U := isOpen_ne.preimage (continuous_const.add (continuous_id.smul continuous_const))
          have h0U : (0 : ℝ) ∈ U := by
            show ξ + (0 : ℝ) • basis i ≠ 0
            rw [zero_smul, add_zero]
            intro h0; have hge := hξ.1; rw [h0, norm_zero] at hge; linarith
          have hΦ_sm : ContDiffOn ℝ (∞ : WithTop ℕ∞) (fun u => ‖ξ + u • basis i‖) U := fun u hu =>
            ((contDiffAt_norm_of_ne_zero hu).comp u
              (contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const))).contDiffWithinAt
          have hP_sm : ContDiffOn ℝ (∞ : WithTop ℕ∞) (fun u => χ₁ ‖ξ + u • basis i‖) U :=
            (hχ₁_rad_sm.comp (contDiff_const.add (contDiff_id.smul contDiff_const))).contDiffOn
          have hfn_eq : (fun u : ℝ => (fs : Space d → ℂ) (ξ + u • basis i)) =
              fun u => χ₁ ‖ξ + u • basis i‖ * ePhase (((l : ℝ) / (4 * b)) * ‖ξ + u • basis i‖) := by
            funext u
            change χ₁ ‖ξ + u • basis i‖ * ePhase ((l : ℝ) * ‖ξ + u • basis i‖ / (4 * b)) = _
            congr 2; ring
          rw [hfn_eq, iteratedDeriv_mul_ePhase_comp hU hΦ_sm ((l : ℝ) / (4 * b)) (d + 1) _ hP_sm 0 h0U,
              norm_mul, norm_ePhase, mul_one]
          have hbound := hCdc i ((l : ℝ) / (4 * b)) ξ hξ
          rw [iteratedDeriv_zero] at hbound
          refine hbound.trans ?_
          have hscale : 1 + |(l : ℝ) / (4 * b)| ≤ C_scale * (1 + |(l : ℝ)|) := by
            rw [abs_div, abs_of_pos (by linarith : 0 < 4 * b), div_eq_mul_inv, mul_comm]
            have h1' : (1 : ℝ) ≤ C_scale := hCs_ge1
            have h2' : (4 * b)⁻¹ ≤ C_scale := by
              rw [← one_div]; exact le_max_right (1 : ℝ) (1 / (4 * b))
            nlinarith [abs_nonneg (l : ℝ)]
          have hCdc_i_nn : 0 ≤ C_dc i := hCdc_nn i
          calc C_dc i * (1 + |(l : ℝ) / (4 * b)|) ^ (d + 1)
              ≤ C_dc i * (C_scale * (1 + |(l : ℝ)|)) ^ (d + 1) := by
                gcongr
            _ = C_dc i * C_scale ^ (d + 1) * (1 + |(l : ℝ)|) ^ (d + 1) := by rw [mul_pow]; ring
        · simp only [Set.indicator_apply, if_neg hξ]
          have h0 : iteratedDeriv (d + 1) (fun u : ℝ => (fs : Space d → ℂ) (ξ + u • basis i)) 0 = 0 := by
            by_cases hlt : ‖ξ‖ < a / 4
            · have hev : (fun u : ℝ => (fs : Space d → ℂ) (ξ + u • basis i)) =ᶠ[nhds (0 : ℝ)]
                  fun _ => (0 : ℂ) := by
                have hopen : IsOpen {u : ℝ | ‖ξ + u • basis i‖ < a / 4} :=
                  isOpen_Iio.preimage (continuous_const.add (continuous_id.smul continuous_const)).norm
                filter_upwards [hopen.mem_nhds (by simpa using hlt)] with u hu
                have hχ0 : χ₁ ‖ξ + u • basis i‖ = 0 := by
                  by_contra hne; linarith [(hχ₁_supp (subset_tsupport χ₁ hne)).1]
                simp [fs, hχ0]
              rw [hev.iteratedDeriv_eq]; simp [iteratedDeriv_const]
            · have hgt : 4 * b < ‖ξ‖ := by
                by_contra hle; exact hξ ⟨not_lt.mp hlt, not_lt.mp hle⟩
              have hev : (fun u : ℝ => (fs : Space d → ℂ) (ξ + u • basis i)) =ᶠ[nhds (0 : ℝ)]
                  fun _ => (0 : ℂ) := by
                have hopen : IsOpen {u : ℝ | 4 * b < ‖ξ + u • basis i‖} :=
                  isOpen_Ioi.preimage (continuous_const.add (continuous_id.smul continuous_const)).norm
                filter_upwards [hopen.mem_nhds (by simpa using hgt)] with u hu
                have hχ0 : χ₁ ‖ξ + u • basis i‖ = 0 := by
                  by_contra hne; linarith [(hχ₁_supp (subset_tsupport χ₁ hne)).2]
                simp [fs, hχ0]
              rw [hev.iteratedDeriv_eq]; simp [iteratedDeriv_const]
          rw [h0, norm_zero]
      calc ∫ ξ : Space d,
              ‖(((fun h : SchwartzMap (Space d) ℂ => LineDeriv.lineDerivOp (basis i) h)^[d + 1] fs) :
                  Space d → ℂ) ξ‖
          ≤ ∫ ξ : Space d,
              K_ann.indicator (fun _ => C_dc i * C_scale ^ (d + 1) * (1 + |(l : ℝ)|) ^ (d + 1)) ξ :=
            integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
              ((integrable_indicator_iff hKann_cpt.measurableSet).mpr
                (integrableOn_const (hs := hvol_fin.ne))) (ae_of_all _ hpw)
        _ = (C_dc i * C_scale ^ (d + 1) * (1 + |(l : ℝ)|) ^ (d + 1)) * V_ann := by
            rw [integral_indicator hKann_cpt.measurableSet, setIntegral_const, smul_eq_mul, mul_comm]
            rfl
    calc (2 * Real.pi)⁻¹ ^ (d + 1) *
          ∫ ξ : Space d,
            ‖(((fun h : SchwartzMap (Space d) ℂ => LineDeriv.lineDerivOp (basis i) h)^[d + 1] fs) :
                Space d → ℂ) ξ‖
        ≤ (2 * Real.pi)⁻¹ ^ (d + 1) *
            ((C_dc i * C_scale ^ (d + 1) * (1 + |(l : ℝ)|) ^ (d + 1)) * V_ann) :=
          mul_le_mul_of_nonneg_left hint_le (by positivity)
      _ = (2 * Real.pi)⁻¹ ^ (d + 1) * (C_dc i * C_scale ^ (d + 1) * V_ann) *
            (1 + |(l : ℝ)|) ^ (d + 1) := by ring
  let C_hi : ℝ := ∑ i : Fin d, (2 * Real.pi)⁻¹ ^ (d + 1) * (C_dc i * C_scale ^ (d + 1) * V_ann)
  let C_pt : ℝ := 2 ^ (d + 1) * (M0 * V_ann + (d : ℝ) ^ (d + 1) * C_hi) + 1
  have hCpt_pos : 0 < C_pt := by
    have hChi_nn : 0 ≤ C_hi := Finset.sum_nonneg fun i _ =>
      mul_nonneg (by positivity) (mul_nonneg (mul_nonneg (hCdc_nn i) (by positivity)) hV_nn)
    have : 0 ≤ M0 * V_ann := mul_nonneg hM0_nn hV_nn
    positivity
  have hpt_decay : ∀ (l : ℤ) (x : Space d),
      ‖invFourierTransform (fun ξ : Space d => χ₁ ‖ξ‖ * ePhase ((l : ℝ) * ‖ξ‖ / (4 * b))) x‖ ≤
        C_pt * (1 + |(l : ℝ)|) ^ ((d : ℝ) + 1) * (1 + ‖x‖) ^ (-((d : ℝ) + 1)) := by
    intro l x
    have h1x : 0 < 1 + ‖x‖ := by positivity
    have h1l : 1 ≤ 1 + |(l : ℝ)| := by linarith [abs_nonneg (l : ℝ)]
    have hnorm_coord : ‖x‖ ^ (d + 1) ≤ (d : ℝ) ^ (d + 1) * ∑ i : Fin d, |x i| ^ (d + 1) := by
      by_cases hd0 : d = 0
      · subst hd0
        have hx0 : x = 0 := Subsingleton.elim x 0
        simp [hx0]
      · have hle_sum : ‖x‖ ≤ ∑ i : Fin d, |x i| := by
          rw [EuclideanSpace.norm_eq]
          have hsq : ∑ i : Fin d, ‖x i‖ ^ 2 ≤ (∑ i : Fin d, |x i|) ^ 2 := by
            rw [sq, Finset.sum_mul_sum]
            have hdiag : ∑ i : Fin d, ‖x i‖ ^ 2 = ∑ i : Fin d, |x i| * |x i| := by
              refine Finset.sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq]
            rw [hdiag]
            refine Finset.sum_le_sum fun i hi => ?_
            exact Finset.single_le_sum (f := fun j : Fin d => |x i| * |x j|)
              (fun j _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)) hi
          exact Real.sqrt_le_iff.mpr ⟨Finset.sum_nonneg fun _ _ => abs_nonneg _, hsq⟩
        obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ (fun i : Fin d => |x i|)
          (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hd0)))
        have h1 : ‖x‖ ≤ (d : ℝ) * |x i₀| := by
          calc ‖x‖ ≤ ∑ i : Fin d, |x i| := hle_sum
            _ ≤ ∑ _ : Fin d, |x i₀| := Finset.sum_le_sum fun i hi => hi₀ i hi
            _ = (d : ℝ) * |x i₀| := by simp
        calc ‖x‖ ^ (d + 1) ≤ ((d : ℝ) * |x i₀|) ^ (d + 1) := pow_le_pow_left₀ (norm_nonneg x) h1 _
          _ = (d : ℝ) ^ (d + 1) * |x i₀| ^ (d + 1) := mul_pow _ _ _
          _ ≤ (d : ℝ) ^ (d + 1) * ∑ i : Fin d, |x i| ^ (d + 1) :=
              mul_le_mul_of_nonneg_left
                (Finset.single_le_sum (f := fun i : Fin d => |x i| ^ (d + 1))
                  (fun i _ => pow_nonneg (abs_nonneg _) _) (Finset.mem_univ i₀))
                (by positivity)
    have hpow : (1 + ‖x‖) ^ (d + 1) ≤ 2 ^ (d + 1) * (1 + ‖x‖ ^ (d + 1)) := by
      have hmax : 1 + ‖x‖ ≤ 2 * max 1 ‖x‖ := by
        linarith [le_max_left (1 : ℝ) ‖x‖, le_max_right (1 : ℝ) ‖x‖]
      calc (1 + ‖x‖) ^ (d + 1) ≤ (2 * max 1 ‖x‖) ^ (d + 1) := pow_le_pow_left₀ h1x.le hmax _
        _ = 2 ^ (d + 1) * (max 1 ‖x‖) ^ (d + 1) := mul_pow _ _ _
        _ ≤ 2 ^ (d + 1) * (1 + ‖x‖ ^ (d + 1)) := by
            gcongr
            rcases le_total 1 ‖x‖ with hle | hle
            · rw [max_eq_right hle]; linarith
            · rw [max_eq_left hle, one_pow]; linarith [pow_nonneg (norm_nonneg x) (d + 1)]
    rw [show -((d : ℝ) + 1) = -(((d + 1 : ℕ) : ℝ)) by push_cast; ring,
        Real.rpow_neg h1x.le, Real.rpow_natCast,
        show (d : ℝ) + 1 = ((d + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast,
        ← div_eq_mul_inv, le_div_iff₀ (pow_pos h1x (d + 1))]
    set Kx := ‖invFourierTransform (fun ξ : Space d => χ₁ ‖ξ‖ * ePhase ((l : ℝ) * ‖ξ‖ / (4 * b))) x‖
    have hsum_hi : ‖x‖ ^ (d + 1) * Kx ≤ (d : ℝ) ^ (d + 1) * C_hi * (1 + |(l : ℝ)|) ^ (d + 1) := by
      calc ‖x‖ ^ (d + 1) * Kx
          ≤ ((d : ℝ) ^ (d + 1) * ∑ i : Fin d, |x i| ^ (d + 1)) * Kx :=
            mul_le_mul_of_nonneg_right hnorm_coord (norm_nonneg _)
        _ = (d : ℝ) ^ (d + 1) * ∑ i : Fin d, |x i| ^ (d + 1) * Kx := by
            rw [mul_assoc, Finset.sum_mul]
        _ ≤ (d : ℝ) ^ (d + 1) * ∑ i : Fin d,
              (2 * Real.pi)⁻¹ ^ (d + 1) * (C_dc i * C_scale ^ (d + 1) * V_ann) *
                (1 + |(l : ℝ)|) ^ (d + 1) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hCd_bound l i x) (by positivity)
        _ = (d : ℝ) ^ (d + 1) * C_hi * (1 + |(l : ℝ)|) ^ (d + 1) := by
            rw [← Finset.sum_mul]; ring
    have h1_le_pow : (1 : ℝ) ≤ (1 + |(l : ℝ)|) ^ (d + 1) := one_le_pow₀ h1l
    calc Kx * (1 + ‖x‖) ^ (d + 1)
        ≤ Kx * (2 ^ (d + 1) * (1 + ‖x‖ ^ (d + 1))) := mul_le_mul_of_nonneg_left hpow (norm_nonneg _)
      _ = 2 ^ (d + 1) * (Kx + ‖x‖ ^ (d + 1) * Kx) := by ring
      _ ≤ 2 ^ (d + 1) * (M0 * V_ann * (1 + |(l : ℝ)|) ^ (d + 1) +
            (d : ℝ) ^ (d + 1) * C_hi * (1 + |(l : ℝ)|) ^ (d + 1)) := by
          gcongr
          calc Kx ≤ M0 * V_ann := hC0_bound l x
            _ = M0 * V_ann * 1 := (mul_one _).symm
            _ ≤ M0 * V_ann * (1 + |(l : ℝ)|) ^ (d + 1) :=
                mul_le_mul_of_nonneg_left h1_le_pow (mul_nonneg hM0_nn hV_nn)
      _ = (2 ^ (d + 1) * (M0 * V_ann + (d : ℝ) ^ (d + 1) * C_hi)) * (1 + |(l : ℝ)|) ^ (d + 1) := by ring
      _ ≤ C_pt * (1 + |(l : ℝ)|) ^ (d + 1) := by
          gcongr; dsimp only [C_pt]; linarith
  have hint_dec : Integrable (fun x : Space d => (1 + ‖x‖) ^ (-((d : ℝ) + 1))) volume := by
    have h1 := integrable_one_add_norm (E := Space d) (μ := volume) (r := (d : ℝ) + 1) (by
      have hdim : Module.finrank ℝ (Space d) = d := by simp [Space]
      rw [hdim]; linarith)
    exact h1.congr (ae_of_all _ fun x => by simp [Real.rpow_neg (by positivity : (0 : ℝ) ≤ 1 + ‖x‖)])
  let I_d : ℝ := ∫ x : Space d, (1 + ‖x‖) ^ (-((d : ℝ) + 1))
  have hId_nn : 0 ≤ I_d := integral_nonneg fun x => Real.rpow_nonneg (by positivity) _
  refine ⟨C_pt * I_d + 1, by positivity, fun l => ?_⟩
  have hle : ∫⁻ x : Space d,
      ENNReal.ofReal
        ‖invFourierTransform (fun ξ : Space d => χ₁ ‖ξ‖ * ePhase ((l : ℝ) * ‖ξ‖ / (4 * b))) x‖ ≤
      ENNReal.ofReal (C_pt * (1 + |(l : ℝ)|) ^ ((d : ℝ) + 1)) *
        ∫⁻ x : Space d, ENNReal.ofReal ((1 + ‖x‖) ^ (-((d : ℝ) + 1))) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun x => ?_
    rw [← ENNReal.ofReal_mul (mul_nonneg hCpt_pos.le (Real.rpow_nonneg (by positivity) _))]
    exact ENNReal.ofReal_le_ofReal (hpt_decay l x)
  refine le_trans hle ?_
  rw [← ofReal_integral_eq_lintegral_ofReal hint_dec (ae_of_all _ fun x => Real.rpow_nonneg (by positivity) _)]
  rw [← ENNReal.ofReal_mul (mul_nonneg hCpt_pos.le (Real.rpow_nonneg (by positivity) _))]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1l : (1 : ℝ) ≤ (1 + |(l : ℝ)|) ^ ((d : ℝ) + 1) :=
    Real.one_le_rpow (by linarith [abs_nonneg (l : ℝ)]) (by positivity)
  nlinarith

private lemma smoothedSphereMeasure_sum_decomp {d : ℕ} (hd : 3 ≤ d)
    {a b : ℝ} (ha : 0 < a) (hab : a < b)
    {χ χ₀ χ₁ : ℝ → ℂ}
    (hχ_smooth : ContDiff ℝ (∞ : WithTop ℕ∞) χ)
    (hχ_cpt : HasCompactSupport χ)
    (hχ_supp : tsupport χ ⊆ Ioo a b)
    (hχ₀_smooth : ContDiff ℝ (∞ : WithTop ℕ∞) χ₀)
    (hχ₀_cpt : HasCompactSupport χ₀)
    (hχ₀_supp : tsupport χ₀ ⊆ Ioo (a / 2) (2 * b))
    (hχ₀_real : ∀ ρ, starRingEnd ℂ (χ₀ ρ) = χ₀ ρ)
    (hχ₁_smooth : ContDiff ℝ (∞ : WithTop ℕ∞) χ₁)
    (hχ₁_cpt : HasCompactSupport χ₁)
    (hχ₁_supp : tsupport χ₁ ⊆ Ioo (a / 4) (4 * b))
    {b_pos b_neg : ℝ → ℂ}
    (hSig_eq : ∀ (r : ℝ), 0 < r → ∀ (ξ : Space d), ξ ≠ 0 →
      (∫ x : Space d, ePhase (-(inner ℝ x ξ)) ∂(sphereMeasure d r)) =
        (((r / ‖ξ‖) ^ sDecay d : ℝ) : ℂ) *
          (ePhase (r * ‖ξ‖) * b_pos (r * ‖ξ‖) + ePhase (-(r * ‖ξ‖)) * b_neg (r * ‖ξ‖)))
    {coeff_pos coeff_neg : ℤ → ℝ → ℂ} {C_p C_n : ℝ}
    (hcp_bound : ∀ l : ℤ, ∀ r : ℝ, 1 ≤ r →
      ‖coeff_pos l r‖ ≤ C_p * (1 + |(l : ℝ)|) ^ (-((d : ℝ) + 3)))
    (hcn_bound : ∀ l : ℤ, ∀ r : ℝ, 1 ≤ r →
      ‖coeff_neg l r‖ ≤ C_n * (1 + |(l : ℝ)|) ^ (-((d : ℝ) + 3)))
    (hcp_sum : ∀ r : ℝ, 1 ≤ r → ∀ ρ : ℝ, 0 < ρ →
      HasSum (fun l : ℤ =>
        coeff_pos l r * (χ₁ ρ * ePhase ((l : ℝ) * ρ / (4 * b))) * χ₀ ρ)
        (χ ρ * b_pos (r * ρ)))
    (hcn_sum : ∀ r : ℝ, 1 ≤ r → ∀ ρ : ℝ, 0 < ρ →
      HasSum (fun l : ℤ =>
        coeff_neg l r * (χ₁ ρ * ePhase ((l : ℝ) * ρ / (4 * b))) * χ₀ ρ)
        (χ ρ * b_neg (r * ρ)))
    (Pset : Finset (Param d)) (hP_r : ∀ P ∈ Pset, 1 ≤ P.2) (c : Param d → ℂ) (x : Space d) :
    (∑ P ∈ Pset, c P * smoothedSphereMeasure χ P x) =
      ∑' l : ℤ,
        let K_l : Space d → ℂ :=
          invFourierTransform (fun ξ : Space d => χ₁ ‖ξ‖ * ePhase ((l : ℝ) * ‖ξ‖ / (4 * b)))
        let G_neg : Space d → ℂ :=
          fun z => ∑ P ∈ Pset, (c P * coeff_neg l P.2) * halfWaveAtom χ₀ P z
        let G_pos : Space d → ℂ :=
          fun z => ∑ P ∈ Pset, (c P * coeff_pos l P.2) * starRingEnd ℂ (halfWaveAtom χ₀ P z)
        (∫ z : Space d, K_l (x - z) * G_neg z) + (∫ z : Space d, K_l (x - z) * G_pos z) := by
  have hχ_Ioi : tsupport χ ⊆ Ioi (0 : ℝ) := hχ_supp.trans fun ρ hρ => lt_trans ha hρ.1
  have hχ₀_Ioi : tsupport χ₀ ⊆ Ioi (0 : ℝ) := hχ₀_supp.trans fun ρ hρ => lt_trans (by positivity) hρ.1
  have hχ₁_Ioi : tsupport χ₁ ⊆ Ioi (0 : ℝ) := hχ₁_supp.trans fun ρ hρ => lt_trans (by positivity) hρ.1
  obtain ⟨hχ_rad_sm, hχ_rad_cpt⟩ := contDiff_radial_of_tsupport_Ioi (d := d) hχ_smooth hχ_cpt hχ_Ioi
  obtain ⟨hχ₀_rad_sm, hχ₀_rad_cpt⟩ := contDiff_radial_of_tsupport_Ioi (d := d) hχ₀_smooth hχ₀_cpt hχ₀_Ioi
  obtain ⟨hχ₁_rad_sm, hχ₁_rad_cpt⟩ := contDiff_radial_of_tsupport_Ioi (d := d) hχ₁_smooth hχ₁_cpt hχ₁_Ioi
  have hχ_0 : χ 0 = 0 := image_eq_zero_of_notMem_tsupport (fun h => lt_irrefl _ (hχ_Ioi h))
  have hχ₀_0 : χ₀ 0 = 0 := image_eq_zero_of_notMem_tsupport (fun h => lt_irrefl _ (hχ₀_Ioi h))
  have hχ₁_0 : χ₁ 0 = 0 := image_eq_zero_of_notMem_tsupport (fun h => lt_irrefl _ (hχ₁_Ioi h))
  have hKl_sm_cpt : ∀ l : ℤ,
      ContDiff ℝ (∞ : WithTop ℕ∞) (fun ξ : Space d => χ₁ ‖ξ‖ * ePhase ((l : ℝ) * ‖ξ‖ / (4 * b))) ∧
      HasCompactSupport (fun ξ : Space d => χ₁ ‖ξ‖ * ePhase ((l : ℝ) * ‖ξ‖ / (4 * b))) := by
    intro l
    refine ⟨?_, hχ₁_rad_cpt.of_isClosed_subset (isClosed_tsupport _)
      (closure_mono fun ξ hξ h0 => hξ (by simp [h0]))⟩
    rw [contDiff_iff_contDiffAt]
    intro ξ
    by_cases hξ : ξ = 0
    · subst hξ
      have hev : (fun y : Space d => χ₁ ‖y‖ * ePhase ((l : ℝ) * ‖y‖ / (4 * b))) =ᶠ[nhds (0 : Space d)]
          fun _ => (0 : ℂ) := by
        filter_upwards [Metric.ball_mem_nhds (0 : Space d) (by positivity : 0 < a / 4)] with y hy
        rw [Metric.mem_ball, dist_zero_right] at hy
        have h0 : χ₁ ‖y‖ = 0 := by by_contra hne; linarith [(hχ₁_supp (subset_tsupport χ₁ hne)).1]
        simp [h0]
      exact contDiffAt_const.congr_of_eventuallyEq hev
    · exact hχ₁_rad_sm.contDiffAt.mul
        (contDiff_ePhase.contDiffAt.comp ξ ((contDiffAt_const.mul (contDiffAt_norm_of_ne_zero hξ)).div_const (4 * b)))
  have hHW_sym : ∀ P : Param d, 1 ≤ P.2 →
      ∃ (g_neg g_pos : Space d → ℂ),
        ContDiff ℝ (∞ : WithTop ℕ∞) g_neg ∧ HasCompactSupport g_neg ∧
        ContDiff ℝ (∞ : WithTop ℕ∞) g_pos ∧ HasCompactSupport g_pos ∧
        halfWaveAtom χ₀ P = invFourierTransform g_neg ∧
        (fun z => starRingEnd ℂ (halfWaveAtom χ₀ P z)) = invFourierTransform g_pos ∧
        (∀ ξ : Space d, ξ ≠ 0 →
          g_neg ξ = (((P.2 / ‖ξ‖) ^ sDecay d : ℝ) : ℂ) * χ₀ ‖ξ‖ * ePhase (-(‖ξ‖ * P.2 + inner ℝ P.1 ξ)) ∧
          g_pos ξ = (((P.2 / ‖ξ‖) ^ sDecay d : ℝ) : ℂ) * χ₀ ‖ξ‖ * ePhase (‖ξ‖ * P.2 - inner ℝ P.1 ξ)) := by
    intro P hPr
    let g_neg : Space d → ℂ := fun ξ =>
      if ‖ξ‖ = 0 then 0
      else (((P.2 / ‖ξ‖) ^ sDecay d : ℝ) : ℂ) * (χ₀ ‖ξ‖ * ePhase (-(‖ξ‖ * P.2 + inner ℝ P.1 ξ)))
    let g_pos : Space d → ℂ := fun ξ =>
      if ‖ξ‖ = 0 then 0
      else (((P.2 / ‖ξ‖) ^ sDecay d : ℝ) : ℂ) * (χ₀ ‖ξ‖ * ePhase (‖ξ‖ * P.2 - inner ℝ P.1 ξ))
    have hsm : ∀ sgn : ℝ, ContDiff ℝ (∞ : WithTop ℕ∞)
        (fun ξ : Space d =>
          if ‖ξ‖ = 0 then 0
          else (((P.2 / ‖ξ‖) ^ sDecay d : ℝ) : ℂ) * (χ₀ ‖ξ‖ * ePhase (sgn * (‖ξ‖ * P.2) - inner ℝ P.1 ξ))) := by
      intro sgn
      rw [contDiff_iff_contDiffAt]
      intro ξ
      by_cases hξ : ξ = 0
      · subst hξ
        have hev : (fun y : Space d =>
            if ‖y‖ = 0 then 0
            else (((P.2 / ‖y‖) ^ sDecay d : ℝ) : ℂ) * (χ₀ ‖y‖ * ePhase (sgn * (‖y‖ * P.2) - inner ℝ P.1 y))) =ᶠ[nhds (0 : Space d)]
            fun _ => (0 : ℂ) := by
          filter_upwards [Metric.ball_mem_nhds (0 : Space d) (by positivity : 0 < a / 2)] with y hy
          rw [Metric.mem_ball, dist_zero_right] at hy
          have h0 : χ₀ ‖y‖ = 0 := by by_contra hne; linarith [(hχ₀_supp (subset_tsupport χ₀ hne)).1]
          simp [h0]
        exact contDiffAt_const.congr_of_eventuallyEq hev
      · have hne : ‖ξ‖ ≠ 0 := norm_ne_zero_iff.mpr hξ
        have hpos_div : 0 < P.2 / ‖ξ‖ := div_pos (by linarith) (norm_pos_iff.mpr hξ)
        have hdiv : ContDiffAt ℝ (∞ : WithTop ℕ∞) (fun y : Space d => P.2 / ‖y‖) ξ :=
          contDiffAt_const.div (contDiffAt_norm_of_ne_zero hξ) hne
        have hrp : ContDiffAt ℝ (∞ : WithTop ℕ∞) (fun t : ℝ => t ^ sDecay d) (P.2 / ‖ξ‖) :=
          (contDiffWithinAt_id.rpow_const_of_ne hpos_div.ne').contDiffAt Filter.univ_mem
        have hpow_sm : ContDiffAt ℝ (∞ : WithTop ℕ∞) (fun y : Space d => (P.2 / ‖y‖) ^ sDecay d) ξ := by
          change ContDiffAt ℝ (∞ : WithTop ℕ∞) ((fun t : ℝ => t ^ sDecay d) ∘ (fun y : Space d => P.2 / ‖y‖)) ξ
          exact hrp.comp ξ hdiv
        let innerP : Space d →L[ℝ] ℝ :=
          { toFun := fun y => inner ℝ P.1 y
            map_add' := fun u v => inner_add_right P.1 u v
            map_smul' := fun r u => by simp [inner_smul_right]
            cont := continuous_const.inner continuous_id }
        have hph_sm : ContDiffAt ℝ (∞ : WithTop ℕ∞)
            (fun y : Space d => ePhase (sgn * (‖y‖ * P.2) - inner ℝ P.1 y)) ξ :=
          contDiff_ePhase.contDiffAt.comp ξ
            ((contDiffAt_const.mul ((contDiffAt_norm_of_ne_zero hξ).mul contDiffAt_const)).sub
              innerP.contDiff.contDiffAt)
        have hev : (fun y : Space d =>
            if ‖y‖ = 0 then 0
            else (((P.2 / ‖y‖) ^ sDecay d : ℝ) : ℂ) * (χ₀ ‖y‖ * ePhase (sgn * (‖y‖ * P.2) - inner ℝ P.1 y))) =ᶠ[nhds ξ]
            fun y => (((P.2 / ‖y‖) ^ sDecay d : ℝ) : ℂ) * (χ₀ ‖y‖ * ePhase (sgn * (‖y‖ * P.2) - inner ℝ P.1 y)) := by
          filter_upwards [isOpen_ne.mem_nhds hξ] with y hy
          simp [norm_ne_zero_iff.mpr hy]
        exact ((Complex.ofRealCLM.contDiff.contDiffAt.comp ξ hpow_sm).mul
          (hχ₀_rad_sm.contDiffAt.mul hph_sm)).congr_of_eventuallyEq hev
    have hgn_sm : ContDiff ℝ (∞ : WithTop ℕ∞) g_neg := by
      have heq : g_neg = fun ξ : Space d =>
          if ‖ξ‖ = 0 then 0
          else (((P.2 / ‖ξ‖) ^ sDecay d : ℝ) : ℂ) * (χ₀ ‖ξ‖ * ePhase ((-1 : ℝ) * (‖ξ‖ * P.2) - inner ℝ P.1 ξ)) := by
        funext ξ
        by_cases h : ‖ξ‖ = 0
        · simp only [g_neg, if_pos h]
        · simp only [g_neg, if_neg h]; congr 2; ring
      rw [heq]; exact hsm (-1)
    have hgp_sm : ContDiff ℝ (∞ : WithTop ℕ∞) g_pos := by
      have heq : g_pos = fun ξ : Space d =>
          if ‖ξ‖ = 0 then 0
          else (((P.2 / ‖ξ‖) ^ sDecay d : ℝ) : ℂ) * (χ₀ ‖ξ‖ * ePhase ((1 : ℝ) * (‖ξ‖ * P.2) - inner ℝ P.1 ξ)) := by
        funext ξ
        by_cases h : ‖ξ‖ = 0
        · simp only [g_pos, if_pos h]
        · simp only [g_pos, if_neg h, one_mul]
      rw [heq]; exact hsm 1
    have hgn_cpt : HasCompactSupport g_neg :=
      hχ₀_rad_cpt.of_isClosed_subset (isClosed_tsupport _) (closure_mono fun ξ hξ h0 => hξ (by simp [g_neg, h0]))
    have hgp_cpt : HasCompactSupport g_pos :=
      hχ₀_rad_cpt.of_isClosed_subset (isClosed_tsupport _) (closure_mono fun ξ hξ h0 => hξ (by simp [g_pos, h0]))
    have hneg_eq : halfWaveAtom χ₀ P = invFourierTransform g_neg := by
      funext z; unfold halfWaveAtom invFourierTransform
      refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
      by_cases h : ‖ξ‖ = 0
      · simp only [g_neg, if_pos h]
      · simp only [g_neg, if_neg h, Complex.real_smul]
    have hpos_eq : (fun z => starRingEnd ℂ (halfWaveAtom χ₀ P z)) = invFourierTransform g_pos := by
      funext z
      rw [hneg_eq]
      have hint : Integrable (fun ξ : Space d => g_neg ξ * ePhase (inner ℝ z ξ)) volume := by
        refine (hgn_sm.continuous.integrable_of_hasCompactSupport hgn_cpt).norm.mono'
          (hgn_sm.continuous.mul (continuous_ePhase.comp (continuous_const.inner continuous_id))).aestronglyMeasurable ?_
        filter_upwards with ξ; simp [norm_mul, norm_ePhase]
      unfold invFourierTransform
      rw [integral_conj_eq hint, ← integral_neg_eq_self (μ := volume)]
      congr 1; funext ξ
      rw [map_mul, ePhase_conj, inner_neg_right, neg_neg]
      congr 1
      by_cases h : ‖ξ‖ = 0
      · have hneg : ‖-ξ‖ = 0 := by rwa [norm_neg]
        simp only [g_neg, g_pos, if_pos hneg, if_pos h, map_zero]
      · have hneg : ‖-ξ‖ ≠ 0 := by rwa [norm_neg]
        simp only [g_neg, g_pos, if_neg hneg, if_neg h, norm_neg, map_mul, Complex.conj_ofReal,
          hχ₀_real, ePhase_conj, inner_neg_right]
        congr 2; ring
    refine ⟨g_neg, g_pos, hgn_sm, hgn_cpt, hgp_sm, hgp_cpt, hneg_eq, hpos_eq, fun ξ hξ => ?_⟩
    have h0 : ‖ξ‖ ≠ 0 := norm_ne_zero_iff.mpr hξ
    simp only [g_neg, g_pos, if_neg h0]
    exact ⟨by ring, by ring⟩
  have hP_decomp : ∀ P ∈ Pset,
      ∃ (t_P : ℤ → ℂ),
        Summable t_P ∧
        smoothedSphereMeasure χ P x = ∑' l : ℤ, t_P l ∧
        ∀ l : ℤ,
          let K_l : Space d → ℂ :=
            invFourierTransform (fun ξ : Space d => χ₁ ‖ξ‖ * ePhase ((l : ℝ) * ‖ξ‖ / (4 * b)))
          t_P l =
            coeff_neg l P.2 * (∫ z : Space d, K_l (x - z) * halfWaveAtom χ₀ P z) +
            coeff_pos l P.2 * (∫ z : Space d, K_l (x - z) * starRingEnd ℂ (halfWaveAtom χ₀ P z)) := by
    intro P hP
    have hPr : 1 ≤ P.2 := hP_r P hP
    have hP_pos : 0 < P.2 := by linarith
    obtain ⟨g_neg, g_pos, hgn_sm, hgn_cpt, hgp_sm, hgp_cpt, hneg_eq, hpos_eq, hg_vals⟩ := hHW_sym P hPr
    haveI : IsFiniteMeasure (sphereMeasure d P.2) := by
      haveI : IsFiniteMeasure (Measure.map (fun u : Metric.sphere (0 : Space d) 1 => P.2 • (u : Space d))
          (volume : Measure (Space d)).toSphere) :=
        Measure.isFiniteMeasure_map _ _
      exact ⟨by
        simp only [sphereMeasure, smul_apply, smul_eq_mul]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
    have hfub_sph : smoothedSphereMeasure χ P x =
        ∫ ξ : Space d, χ ‖ξ‖ * ePhase (inner ℝ (x - P.1) ξ) *
          (∫ z : Space d, ePhase (-inner ℝ z ξ) ∂(sphereMeasure d P.2)) := by
      unfold smoothedSphereMeasure invFourierTransform
      let F : Space d → Space d → ℂ := fun z ξ => χ ‖ξ‖ * ePhase (inner ℝ (x - P.1 - z) ξ)
      have hF_cont : Continuous (Function.uncurry F) :=
        (hχ_rad_sm.continuous.comp continuous_snd).mul
          (continuous_ePhase.comp (((continuous_const.sub continuous_fst).inner continuous_snd)))
      have hF_int : Integrable (Function.uncurry F) ((sphereMeasure d P.2).prod volume) := by
        refine ⟨hF_cont.aestronglyMeasurable, ?_⟩
        change ∫⁻ p : Space d × Space d, ‖Function.uncurry F p‖ₑ ∂((sphereMeasure d P.2).prod volume) < ⊤
        have hF_meas : Measurable (fun p : Space d × Space d => ‖Function.uncurry F p‖ₑ) := by
          have heq : (fun p : Space d × Space d => ‖Function.uncurry F p‖ₑ) =
              fun p => ENNReal.ofReal ‖Function.uncurry F p‖ := funext fun p => (ofReal_norm_eq_enorm' _).symm
          rw [heq]; exact ENNReal.continuous_ofReal.measurable.comp hF_cont.norm.measurable
        rw [lintegral_prod _ hF_meas.aemeasurable]
        have hpt : ∀ z ξ : Space d, ‖Function.uncurry F (z, ξ)‖ₑ = ‖χ ‖ξ‖‖ₑ := fun z ξ => by
          dsimp only [Function.uncurry, F]
          rw [← ofReal_norm_eq_enorm', norm_mul, norm_ePhase, mul_one, ofReal_norm_eq_enorm']
        simp_rw [hpt, lintegral_const]
        exact ENNReal.mul_lt_top (hχ_rad_sm.continuous.integrable_of_hasCompactSupport hχ_rad_cpt).2
          (measure_lt_top _ _)
      rw [integral_integral_swap hF_int]
      refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
      have heq_z : ∀ z : Space d,
          F z ξ = (χ ‖ξ‖ * ePhase (inner ℝ (x - P.1) ξ)) * ePhase (-inner ℝ z ξ) := by
        intro z
        dsimp only [F]
        rw [inner_sub_left, sub_eq_add_neg, ePhase_add]; ring
      simp_rw [heq_z]
      rw [integral_const_mul]
    let term_ξ : ℤ → Space d → ℂ := fun l ξ =>
      (χ₁ ‖ξ‖ * ePhase ((l : ℝ) * ‖ξ‖ / (4 * b))) *
        (coeff_neg l P.2 * g_neg ξ + coeff_pos l P.2 * g_pos ξ) * ePhase (inner ℝ x ξ)
    have hsum_int : Summable (fun l : ℤ => ∫ ξ : Space d, ‖term_ξ l ξ‖) := by
      have hint_g : Integrable (fun ξ : Space d => ‖g_neg ξ‖ + ‖g_pos ξ‖) volume :=
        (hgn_sm.continuous.integrable_of_hasCompactSupport hgn_cpt).norm.add
          (hgp_sm.continuous.integrable_of_hasCompactSupport hgp_cpt).norm
      obtain ⟨M₁, hM₁⟩ := hχ₁_rad_cpt.exists_bound_of_continuousOn hχ₁_rad_sm.continuous.continuousOn
      let M₁' : ℝ := max M₁ 0
      have hχ₁_le : ∀ ξ : Space d, ‖χ₁ ‖ξ‖‖ ≤ M₁' := fun ξ => by
        by_cases hmem : ξ ∈ tsupport (fun y : Space d => χ₁ ‖y‖)
        · exact (hM₁ ξ hmem).trans (le_max_left _ _)
        · rw [image_eq_zero_of_notMem_tsupport hmem, norm_zero]; exact le_max_right _ _
      let Ctot : ℝ := M₁' * (max C_n 0 + max C_p 0) * ∫ ξ : Space d, (‖g_neg ξ‖ + ‖g_pos ξ‖)
      have hsumm_l : Summable (fun l : ℤ => (1 + |(l : ℝ)|) ^ (-((d : ℝ) + 3))) :=
        summable_int_one_add_abs_rpow (by linarith)
      refine Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) (fun l => ?_)
        (hsumm_l.mul_left Ctot)
      calc ∫ ξ : Space d, ‖term_ξ l ξ‖
          ≤ ∫ ξ : Space d, (M₁' * (max C_n 0 + max C_p 0) * (1 + |(l : ℝ)|) ^ (-((d : ℝ) + 3))) *
              (‖g_neg ξ‖ + ‖g_pos ξ‖) := by
            refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
              (hint_g.const_mul _) (ae_of_all _ fun ξ => ?_)
            dsimp only [term_ξ]
            rw [norm_mul, norm_mul, norm_mul, norm_ePhase, norm_ePhase, mul_one, mul_one]
            have hcn := (hcn_bound l P.2 hPr).trans
              (mul_le_mul_of_nonneg_right (le_max_left C_n 0) (Real.rpow_nonneg (by positivity) _))
            have hcp := (hcp_bound l P.2 hPr).trans
              (mul_le_mul_of_nonneg_right (le_max_left C_p 0) (Real.rpow_nonneg (by positivity) _))
            have hadd : ‖coeff_neg l P.2 * g_neg ξ + coeff_pos l P.2 * g_pos ξ‖ ≤
                (max C_n 0 + max C_p 0) * (1 + |(l : ℝ)|) ^ (-((d : ℝ) + 3)) * (‖g_neg ξ‖ + ‖g_pos ξ‖) := by
              calc ‖coeff_neg l P.2 * g_neg ξ + coeff_pos l P.2 * g_pos ξ‖
                  ≤ ‖coeff_neg l P.2‖ * ‖g_neg ξ‖ + ‖coeff_pos l P.2‖ * ‖g_pos ξ‖ := by
                    simpa [norm_mul] using norm_add_le (coeff_neg l P.2 * g_neg ξ) (coeff_pos l P.2 * g_pos ξ)
                _ ≤ (max C_n 0 * (1 + |(l : ℝ)|) ^ (-((d : ℝ) + 3))) * ‖g_neg ξ‖ +
                    (max C_p 0 * (1 + |(l : ℝ)|) ^ (-((d : ℝ) + 3))) * ‖g_pos ξ‖ :=
                    add_le_add (mul_le_mul_of_nonneg_right hcn (norm_nonneg _))
                      (mul_le_mul_of_nonneg_right hcp (norm_nonneg _))
                _ ≤ (max C_n 0 + max C_p 0) * (1 + |(l : ℝ)|) ^ (-((d : ℝ) + 3)) * (‖g_neg ξ‖ + ‖g_pos ξ‖) := by
                    have h13 : 0 ≤ max C_n 0 * (1 + |(l : ℝ)|) ^ (-((d : ℝ) + 3)) :=
                      mul_nonneg (le_max_right _ _) (Real.rpow_nonneg (by positivity) _)
                    have h23 : 0 ≤ max C_p 0 * (1 + |(l : ℝ)|) ^ (-((d : ℝ) + 3)) :=
                      mul_nonneg (le_max_right _ _) (Real.rpow_nonneg (by positivity) _)
                    have hlin : (max C_n 0 + max C_p 0) * (1 + |(l : ℝ)|) ^ (-((d : ℝ) + 3)) * (‖g_neg ξ‖ + ‖g_pos ξ‖) =
                        (max C_n 0 * (1 + |(l : ℝ)|) ^ (-((d : ℝ) + 3))) * ‖g_neg ξ‖ +
                        (max C_p 0 * (1 + |(l : ℝ)|) ^ (-((d : ℝ) + 3))) * ‖g_pos ξ‖ +
                        (max C_n 0 * (1 + |(l : ℝ)|) ^ (-((d : ℝ) + 3))) * ‖g_pos ξ‖ +
                        (max C_p 0 * (1 + |(l : ℝ)|) ^ (-((d : ℝ) + 3))) * ‖g_neg ξ‖ := by ring
                    rw [hlin]
                    have := mul_nonneg h13 (norm_nonneg (g_pos ξ))
                    have := mul_nonneg h23 (norm_nonneg (g_neg ξ))
                    linarith
            calc ‖χ₁ ‖ξ‖‖ * ‖coeff_neg l P.2 * g_neg ξ + coeff_pos l P.2 * g_pos ξ‖
                ≤ M₁' * ((max C_n 0 + max C_p 0) * (1 + |(l : ℝ)|) ^ (-((d : ℝ) + 3)) *
                    (‖g_neg ξ‖ + ‖g_pos ξ‖)) :=
                  mul_le_mul (hχ₁_le ξ) hadd (norm_nonneg _) (le_max_right _ _)
              _ = M₁' * (max C_n 0 + max C_p 0) * (1 + |(l : ℝ)|) ^ (-((d : ℝ) + 3)) *
                    (‖g_neg ξ‖ + ‖g_pos ξ‖) := by ring
        _ = Ctot * (1 + |(l : ℝ)|) ^ (-((d : ℝ) + 3)) := by
            rw [integral_const_mul]; dsimp only [Ctot]; ring
    have hterm_int : ∀ l : ℤ, Integrable (term_ξ l) volume := by
      intro l
      have hcont : Continuous (term_ξ l) :=
        ((hKl_sm_cpt l).1.continuous.mul
          ((continuous_const.mul hgn_sm.continuous).add (continuous_const.mul hgp_sm.continuous))).mul
          (continuous_ePhase.comp (continuous_const.inner continuous_id))
      have hcpt : HasCompactSupport (term_ξ l) :=
        (hKl_sm_cpt l).2.of_isClosed_subset (isClosed_tsupport _)
          (closure_mono fun ξ hξ h0 => hξ (by simp [term_ξ, h0]))
      exact hcont.integrable_of_hasCompactSupport hcpt
    have hpw_tsum : ∀ ξ : Space d,
        χ ‖ξ‖ * ePhase (inner ℝ (x - P.1) ξ) *
            (∫ z : Space d, ePhase (-inner ℝ z ξ) ∂(sphereMeasure d P.2)) =
          ∑' l : ℤ, term_ξ l ξ := by
      intro ξ
      by_cases hξ : ξ = 0
      · subst hξ
        simp only [norm_zero, hχ_0, zero_mul, term_ξ, hχ₁_0, tsum_zero]
      · have hξ_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
        rw [hSig_eq P.2 hP_pos ξ hξ]
        have hpos_s := (hcp_sum P.2 hPr ‖ξ‖ hξ_pos).mul_right
          ((((P.2 / ‖ξ‖) ^ sDecay d : ℝ) : ℂ) * ePhase (P.2 * ‖ξ‖) * ePhase (inner ℝ (x - P.1) ξ))
        have hneg_s := (hcn_sum P.2 hPr ‖ξ‖ hξ_pos).mul_right
          ((((P.2 / ‖ξ‖) ^ sDecay d : ℝ) : ℂ) * ePhase (-(P.2 * ‖ξ‖)) * ePhase (inner ℝ (x - P.1) ξ))
        have hcomb := hneg_s.add hpos_s
        symm
        refine HasSum.tsum_eq ?_
        have hlhs :
            χ ‖ξ‖ * b_neg (P.2 * ‖ξ‖) *
                ((((P.2 / ‖ξ‖) ^ sDecay d : ℝ) : ℂ) * ePhase (-(P.2 * ‖ξ‖)) * ePhase (inner ℝ (x - P.1) ξ)) +
            χ ‖ξ‖ * b_pos (P.2 * ‖ξ‖) *
                ((((P.2 / ‖ξ‖) ^ sDecay d : ℝ) : ℂ) * ePhase (P.2 * ‖ξ‖) * ePhase (inner ℝ (x - P.1) ξ)) =
            χ ‖ξ‖ * ePhase (inner ℝ (x - P.1) ξ) *
              ((((P.2 / ‖ξ‖) ^ sDecay d : ℝ) : ℂ) *
                (ePhase (P.2 * ‖ξ‖) * b_pos (P.2 * ‖ξ‖) + ePhase (-(P.2 * ‖ξ‖)) * b_neg (P.2 * ‖ξ‖))) := by
          ring
        rw [hlhs] at hcomb
        refine hcomb.congr_fun fun l => ?_
        obtain ⟨hgn_v, hgp_v⟩ := hg_vals ξ hξ
        dsimp only [term_ξ]
        rw [hgn_v, hgp_v]
        have hph_neg : ePhase (-(P.2 * ‖ξ‖)) * ePhase (inner ℝ (x - P.1) ξ) =
            ePhase (-(‖ξ‖ * P.2 + inner ℝ P.1 ξ)) * ePhase (inner ℝ x ξ) := by
          rw [← ePhase_add, ← ePhase_add, inner_sub_left]; congr 1; ring
        have hph_pos : ePhase (P.2 * ‖ξ‖) * ePhase (inner ℝ (x - P.1) ξ) =
            ePhase (‖ξ‖ * P.2 - inner ℝ P.1 ξ) * ePhase (inner ℝ x ξ) := by
          rw [← ePhase_add, ← ePhase_add, inner_sub_left]; congr 1; ring
        have hneg_t :
            coeff_neg l P.2 * (χ₁ ‖ξ‖ * ePhase ((l : ℝ) * ‖ξ‖ / (4 * b))) * χ₀ ‖ξ‖ *
                ((((P.2 / ‖ξ‖) ^ sDecay d : ℝ) : ℂ) * ePhase (-(P.2 * ‖ξ‖)) * ePhase (inner ℝ (x - P.1) ξ)) =
            (χ₁ ‖ξ‖ * ePhase ((l : ℝ) * ‖ξ‖ / (4 * b))) *
              (coeff_neg l P.2 * ((((P.2 / ‖ξ‖) ^ sDecay d : ℝ) : ℂ) * χ₀ ‖ξ‖ * ePhase (-(‖ξ‖ * P.2 + inner ℝ P.1 ξ)))) *
              ePhase (inner ℝ x ξ) := by
          calc coeff_neg l P.2 * (χ₁ ‖ξ‖ * ePhase ((l : ℝ) * ‖ξ‖ / (4 * b))) * χ₀ ‖ξ‖ *
                  ((((P.2 / ‖ξ‖) ^ sDecay d : ℝ) : ℂ) * ePhase (-(P.2 * ‖ξ‖)) * ePhase (inner ℝ (x - P.1) ξ))
              = coeff_neg l P.2 * (χ₁ ‖ξ‖ * ePhase ((l : ℝ) * ‖ξ‖ / (4 * b))) * χ₀ ‖ξ‖ *
                  (((P.2 / ‖ξ‖) ^ sDecay d : ℝ) : ℂ) * (ePhase (-(P.2 * ‖ξ‖)) * ePhase (inner ℝ (x - P.1) ξ)) := by ring
            _ = coeff_neg l P.2 * (χ₁ ‖ξ‖ * ePhase ((l : ℝ) * ‖ξ‖ / (4 * b))) * χ₀ ‖ξ‖ *
                  (((P.2 / ‖ξ‖) ^ sDecay d : ℝ) : ℂ) * (ePhase (-(‖ξ‖ * P.2 + inner ℝ P.1 ξ)) * ePhase (inner ℝ x ξ)) := by
                  rw [hph_neg]
            _ = _ := by ring
        have hpos_t :
            coeff_pos l P.2 * (χ₁ ‖ξ‖ * ePhase ((l : ℝ) * ‖ξ‖ / (4 * b))) * χ₀ ‖ξ‖ *
                ((((P.2 / ‖ξ‖) ^ sDecay d : ℝ) : ℂ) * ePhase (P.2 * ‖ξ‖) * ePhase (inner ℝ (x - P.1) ξ)) =
            (χ₁ ‖ξ‖ * ePhase ((l : ℝ) * ‖ξ‖ / (4 * b))) *
              (coeff_pos l P.2 * ((((P.2 / ‖ξ‖) ^ sDecay d : ℝ) : ℂ) * χ₀ ‖ξ‖ * ePhase (‖ξ‖ * P.2 - inner ℝ P.1 ξ))) *
              ePhase (inner ℝ x ξ) := by
          calc coeff_pos l P.2 * (χ₁ ‖ξ‖ * ePhase ((l : ℝ) * ‖ξ‖ / (4 * b))) * χ₀ ‖ξ‖ *
                  ((((P.2 / ‖ξ‖) ^ sDecay d : ℝ) : ℂ) * ePhase (P.2 * ‖ξ‖) * ePhase (inner ℝ (x - P.1) ξ))
              = coeff_pos l P.2 * (χ₁ ‖ξ‖ * ePhase ((l : ℝ) * ‖ξ‖ / (4 * b))) * χ₀ ‖ξ‖ *
                  (((P.2 / ‖ξ‖) ^ sDecay d : ℝ) : ℂ) * (ePhase (P.2 * ‖ξ‖) * ePhase (inner ℝ (x - P.1) ξ)) := by ring
            _ = coeff_pos l P.2 * (χ₁ ‖ξ‖ * ePhase ((l : ℝ) * ‖ξ‖ / (4 * b))) * χ₀ ‖ξ‖ *
                  (((P.2 / ‖ξ‖) ^ sDecay d : ℝ) : ℂ) * (ePhase (‖ξ‖ * P.2 - inner ℝ P.1 ξ) * ePhase (inner ℝ x ξ)) := by
                  rw [hph_pos]
            _ = _ := by ring
        rw [hneg_t, hpos_t]; ring
    have hswap_tsum : smoothedSphereMeasure χ P x = ∑' l : ℤ, ∫ ξ : Space d, term_ξ l ξ := by
      rw [hfub_sph]
      simp_rw [hpw_tsum]
      exact (integral_tsum_of_summable_integral_norm hterm_int hsum_int).symm
    refine ⟨fun l => ∫ ξ : Space d, term_ξ l ξ, ?_, hswap_tsum, fun l => ?_⟩
    · exact Summable.of_norm_bounded hsum_int fun l => norm_integral_le_integral_norm _
    · dsimp only
      let m_l : Space d → ℂ := fun ξ => χ₁ ‖ξ‖ * ePhase ((l : ℝ) * ‖ξ‖ / (4 * b))
      have hm_cont : Continuous m_l := (hKl_sm_cpt l).1.continuous
      have hm_int : Integrable m_l volume := hm_cont.integrable_of_hasCompactSupport (hKl_sm_cpt l).2
      have hneg_conv :
          (∫ z : Space d, invFourierTransform m_l (x - z) * halfWaveAtom χ₀ P z) =
            invFourierTransform (fun ξ => m_l ξ * g_neg ξ) x := by
        rw [hneg_eq, conv_invFourier_eq_invFourier_mul_of_cont hm_cont hm_int
          (invFourierTransform_continuous_and_bound hgn_sm.continuous hgn_cpt).1
          (smooth_compact_invFourier_integrable_cw hgn_sm hgn_cpt)]
        unfold invFourierTransform
        congr 1; funext ξ
        change (m_l ξ * fourierTransform (invFourierTransform g_neg) ξ) * ePhase (inner ℝ x ξ) = _
        rw [fourier_invFourier_of_smooth_compact hgn_sm hgn_cpt ξ]
      have hpos_conv :
          (∫ z : Space d, invFourierTransform m_l (x - z) * starRingEnd ℂ (halfWaveAtom χ₀ P z)) =
            invFourierTransform (fun ξ => m_l ξ * g_pos ξ) x := by
        have hpos_pt : (fun z => invFourierTransform m_l (x - z) * starRingEnd ℂ (halfWaveAtom χ₀ P z)) =
            fun z => invFourierTransform m_l (x - z) * invFourierTransform g_pos z := by
          funext z; rw [← congrFun hpos_eq z]
        rw [hpos_pt, conv_invFourier_eq_invFourier_mul_of_cont hm_cont hm_int
          (invFourierTransform_continuous_and_bound hgp_sm.continuous hgp_cpt).1
          (smooth_compact_invFourier_integrable_cw hgp_sm hgp_cpt)]
        unfold invFourierTransform
        congr 1; funext ξ
        change (m_l ξ * fourierTransform (invFourierTransform g_pos) ξ) * ePhase (inner ℝ x ξ) = _
        rw [fourier_invFourier_of_smooth_compact hgp_sm hgp_cpt ξ]
      rw [hneg_conv, hpos_conv]
      unfold invFourierTransform
      have h1 : Integrable (fun ξ : Space d => (m_l ξ * g_neg ξ) * ePhase (inner ℝ x ξ)) volume :=
        ((hm_cont.mul hgn_sm.continuous).mul
          (continuous_ePhase.comp (continuous_const.inner continuous_id))).integrable_of_hasCompactSupport
          (hgn_cpt.of_isClosed_subset (isClosed_tsupport _) (closure_mono fun ξ hξ h0 => hξ (by simp [h0])))
      have h2 : Integrable (fun ξ : Space d => (m_l ξ * g_pos ξ) * ePhase (inner ℝ x ξ)) volume :=
        ((hm_cont.mul hgp_sm.continuous).mul
          (continuous_ePhase.comp (continuous_const.inner continuous_id))).integrable_of_hasCompactSupport
          (hgp_cpt.of_isClosed_subset (isClosed_tsupport _) (closure_mono fun ξ hξ h0 => hξ (by simp [h0])))
      rw [← integral_const_mul, ← integral_const_mul, ← integral_add (h1.const_mul _) (h2.const_mul _)]
      congr 1; funext ξ; dsimp only [term_ξ, m_l]; ring
  choose t_P ht_sum ht_eq ht_val using fun P : {P // P ∈ Pset} => hP_decomp P.1 P.2
  have hsum_Pset :
      (∑ P ∈ Pset, c P * smoothedSphereMeasure χ P x) =
        ∑' l : ℤ, ∑ P ∈ Pset.attach, c P.1 * t_P P l := by
    rw [← Finset.sum_attach Pset (fun P => c P * smoothedSphereMeasure χ P x)]
    have h1 : ∀ P ∈ Pset.attach,
        c P.1 * smoothedSphereMeasure χ P.1 x = ∑' l : ℤ, c P.1 * t_P P l := fun P _ => by
      rw [ht_eq P, tsum_mul_left]
    rw [Finset.sum_congr rfl h1]
    exact (Summable.tsum_finsetSum fun P _ => (ht_sum P).mul_left (c P.1)).symm
  rw [hsum_Pset]
  congr 1; funext l
  dsimp only
  let K_l : Space d → ℂ := invFourierTransform (fun ξ : Space d => χ₁ ‖ξ‖ * ePhase ((l : ℝ) * ‖ξ‖ / (4 * b)))
  have hKl_cont_bdd := invFourierTransform_continuous_and_bound (hKl_sm_cpt l).1.continuous (hKl_sm_cpt l).2
  obtain ⟨C_Kl, hCKl_nn, hKl_bdd⟩ := hKl_cont_bdd.2
  have hint_neg : ∀ P ∈ Pset,
      Integrable (fun z : Space d => K_l (x - z) * ((c P * coeff_neg l P.2) * halfWaveAtom χ₀ P z)) volume := by
    intro P hP
    obtain ⟨g_neg, _, hgn_sm, hgn_cpt, _, _, hneg_eq, _, _⟩ := hHW_sym P (hP_r P hP)
    have hgn_int := smooth_compact_invFourier_integrable_cw hgn_sm hgn_cpt
    have hgn_cont := (invFourierTransform_continuous_and_bound hgn_sm.continuous hgn_cpt).1
    rw [hneg_eq]
    refine (hgn_int.norm.const_mul (C_Kl * ‖c P * coeff_neg l P.2‖)).mono'
      ((hKl_cont_bdd.1.comp (continuous_const.sub continuous_id)).mul
        (continuous_const.mul hgn_cont)).aestronglyMeasurable ?_
    filter_upwards with z
    rw [norm_mul, norm_mul]
    calc ‖K_l (x - z)‖ * (‖c P * coeff_neg l P.2‖ * ‖invFourierTransform g_neg z‖)
        ≤ C_Kl * (‖c P * coeff_neg l P.2‖ * ‖invFourierTransform g_neg z‖) := by gcongr; exact hKl_bdd _
      _ = C_Kl * ‖c P * coeff_neg l P.2‖ * ‖invFourierTransform g_neg z‖ := by ring
  have hint_pos : ∀ P ∈ Pset,
      Integrable (fun z : Space d => K_l (x - z) * ((c P * coeff_pos l P.2) * starRingEnd ℂ (halfWaveAtom χ₀ P z))) volume := by
    intro P hP
    obtain ⟨_, g_pos, _, _, hgp_sm, hgp_cpt, _, hpos_eq, _⟩ := hHW_sym P (hP_r P hP)
    have hgp_int := smooth_compact_invFourier_integrable_cw hgp_sm hgp_cpt
    have hgp_cont := (invFourierTransform_continuous_and_bound hgp_sm.continuous hgp_cpt).1
    have hfun : (fun z : Space d => K_l (x - z) * ((c P * coeff_pos l P.2) * starRingEnd ℂ (halfWaveAtom χ₀ P z))) =
        fun z => K_l (x - z) * ((c P * coeff_pos l P.2) * invFourierTransform g_pos z) := by
      funext z; rw [← congrFun hpos_eq z]
    rw [hfun]
    refine (hgp_int.norm.const_mul (C_Kl * ‖c P * coeff_pos l P.2‖)).mono'
      ((hKl_cont_bdd.1.comp (continuous_const.sub continuous_id)).mul
        (continuous_const.mul hgp_cont)).aestronglyMeasurable ?_
    filter_upwards with z
    rw [norm_mul, norm_mul]
    calc ‖K_l (x - z)‖ * (‖c P * coeff_pos l P.2‖ * ‖invFourierTransform g_pos z‖)
        ≤ C_Kl * (‖c P * coeff_pos l P.2‖ * ‖invFourierTransform g_pos z‖) := by gcongr; exact hKl_bdd _
      _ = C_Kl * ‖c P * coeff_pos l P.2‖ * ‖invFourierTransform g_pos z‖ := by ring
  have hGneg_eq :
      (∫ z : Space d, K_l (x - z) * ∑ P ∈ Pset, (c P * coeff_neg l P.2) * halfWaveAtom χ₀ P z) =
        ∑ P ∈ Pset, (c P * coeff_neg l P.2) * ∫ z : Space d, K_l (x - z) * halfWaveAtom χ₀ P z := by
    simp_rw [Finset.mul_sum]
    rw [integral_finsetSum Pset hint_neg]
    refine Finset.sum_congr rfl fun P _ => ?_
    rw [← integral_const_mul]; congr 1; funext z; ring
  have hGpos_eq :
      (∫ z : Space d, K_l (x - z) * ∑ P ∈ Pset, (c P * coeff_pos l P.2) * starRingEnd ℂ (halfWaveAtom χ₀ P z)) =
        ∑ P ∈ Pset, (c P * coeff_pos l P.2) * ∫ z : Space d, K_l (x - z) * starRingEnd ℂ (halfWaveAtom χ₀ P z) := by
    simp_rw [Finset.mul_sum]
    rw [integral_finsetSum Pset hint_pos]
    refine Finset.sum_congr rfl fun P _ => ?_
    rw [← integral_const_mul]; congr 1; funext z; ring
  rw [hGneg_eq, hGpos_eq, ← Finset.sum_add_distrib, ← Finset.sum_attach Pset]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [ht_val P l]
  ring

private lemma aesm_phase_kernel_and_atoms {d : ℕ}
    {a b : ℝ} (ha : 0 < a) (hab : a < b)
    {χ₀ χ₁ : ℝ → ℂ}
    (hχ₀_smooth : ContDiff ℝ (∞ : WithTop ℕ∞) χ₀)
    (hχ₀_cpt : HasCompactSupport χ₀)
    (hχ₀_supp : tsupport χ₀ ⊆ Ioo (a / 2) (2 * b))
    (hχ₁_smooth : ContDiff ℝ (∞ : WithTop ℕ∞) χ₁)
    (hχ₁_cpt : HasCompactSupport χ₁)
    (hχ₁_supp : tsupport χ₁ ⊆ Ioo (a / 4) (4 * b))
    (Pset : Finset (Param d)) (hP_r : ∀ P ∈ Pset, 1 ≤ P.2)
    (l : ℤ) (a_neg a_pos : Param d → ℂ) :
    let K_l : Space d → ℂ :=
      invFourierTransform (fun ξ : Space d => χ₁ ‖ξ‖ * ePhase ((l : ℝ) * ‖ξ‖ / (4 * b)))
    let G_neg : Space d → ℂ := fun z => ∑ P ∈ Pset, a_neg P * halfWaveAtom χ₀ P z
    let G_pos : Space d → ℂ := fun z => ∑ P ∈ Pset, a_pos P * starRingEnd ℂ (halfWaveAtom χ₀ P z)
    AEStronglyMeasurable K_l volume ∧
    AEStronglyMeasurable G_neg volume ∧
    AEStronglyMeasurable G_pos volume ∧
    AEStronglyMeasurable (fun x => ∫ z : Space d, K_l (x - z) * G_neg z) volume ∧
    AEStronglyMeasurable (fun x => ∫ z : Space d, K_l (x - z) * G_pos z) volume := by
  dsimp only
  let K_l : Space d → ℂ :=
    invFourierTransform (fun ξ : Space d => χ₁ ‖ξ‖ * ePhase ((l : ℝ) * ‖ξ‖ / (4 * b)))
  let G_neg : Space d → ℂ := fun z => ∑ P ∈ Pset, a_neg P * halfWaveAtom χ₀ P z
  let G_pos : Space d → ℂ := fun z => ∑ P ∈ Pset, a_pos P * starRingEnd ℂ (halfWaveAtom χ₀ P z)
  have hK_sm : StronglyMeasurable K_l := by
    change StronglyMeasurable (fun x : Space d =>
      ∫ ξ : Space d, (χ₁ ‖ξ‖ * ePhase ((l : ℝ) * ‖ξ‖ / (4 * b))) * ePhase (inner ℝ x ξ))
    have hcont : Continuous (fun p : Space d × Space d =>
        (χ₁ ‖p.2‖ * ePhase ((l : ℝ) * ‖p.2‖ / (4 * b))) * ePhase (inner ℝ p.1 p.2)) :=
      (((hχ₁_smooth.continuous.comp continuous_norm).comp continuous_snd).mul
        (continuous_ePhase.comp
          ((continuous_const.mul (continuous_norm.comp continuous_snd)).div_const (4 * b)))).mul
        (continuous_ePhase.comp (continuous_fst.inner continuous_snd))
    exact hcont.stronglyMeasurable.integral_prod_right'
  have hχ₀_zero : χ₀ 0 = 0 := by
    by_contra hne
    have hlt := (hχ₀_supp (subset_tsupport χ₀ hne)).1
    linarith
  have hHW_sm : ∀ P : Param d, StronglyMeasurable (halfWaveAtom χ₀ P) := by
    intro P
    have heq : halfWaveAtom χ₀ P = fun x : Space d =>
        ∫ ξ : Space d,
          ((((P.2 / ‖ξ‖) ^ sDecay d : ℝ) : ℂ) *
            (χ₀ ‖ξ‖ * ePhase (-(‖ξ‖ * P.2 + inner ℝ P.1 ξ)))) *
            ePhase (inner ℝ x ξ) := by
      funext x
      unfold halfWaveAtom invFourierTransform
      congr 1; funext ξ
      by_cases h0 : ‖ξ‖ = 0
      · simp [h0, hχ₀_zero]
      · simp [h0, Complex.real_smul]
    rw [heq]
    have hmeas : Measurable (fun p : Space d × Space d =>
        ((((P.2 / ‖p.2‖) ^ sDecay d : ℝ) : ℂ) *
          (χ₀ ‖p.2‖ * ePhase (-(‖p.2‖ * P.2 + inner ℝ P.1 p.2)))) *
          ePhase (inner ℝ p.1 p.2)) :=
      ((Complex.continuous_ofReal.measurable.comp
          ((measurable_const.div (continuous_norm.comp continuous_snd).measurable).pow_const
            (sDecay d))).mul
        (((hχ₀_smooth.continuous.comp (continuous_norm.comp continuous_snd)).measurable).mul
          (continuous_ePhase.comp
            (((continuous_norm.comp continuous_snd).mul continuous_const).add
              (continuous_const.inner continuous_snd)).neg).measurable)).mul
        (continuous_ePhase.comp (continuous_fst.inner continuous_snd)).measurable
    exact hmeas.stronglyMeasurable.integral_prod_right'
  have hG_neg_sm : StronglyMeasurable G_neg :=
    stronglyMeasurable_finset_sum Pset fun P _ => stronglyMeasurable_const.mul (hHW_sm P)
  have hG_pos_sm : StronglyMeasurable G_pos :=
    stronglyMeasurable_finset_sum Pset fun P _ =>
      stronglyMeasurable_const.mul (continuous_star.comp_stronglyMeasurable (hHW_sm P))
  have hconv_neg_sm :
      StronglyMeasurable (fun x : Space d => ∫ z : Space d, K_l (x - z) * G_neg z) :=
    ((hK_sm.comp_measurable (continuous_fst.sub continuous_snd).measurable).mul
      (hG_neg_sm.comp_measurable measurable_snd)).integral_prod_right'
  have hconv_pos_sm :
      StronglyMeasurable (fun x : Space d => ∫ z : Space d, K_l (x - z) * G_pos z) :=
    ((hK_sm.comp_measurable (continuous_fst.sub continuous_snd).measurable).mul
      (hG_pos_sm.comp_measurable measurable_snd)).integral_prod_right'
  exact ⟨hK_sm.aestronglyMeasurable, hG_neg_sm.aestronglyMeasurable, hG_pos_sm.aestronglyMeasurable,
    hconv_neg_sm.aestronglyMeasurable, hconv_pos_sm.aestronglyMeasurable⟩

/-- **Section 7.1**: Fourier-series reduction from discrete half-wave atoms `F_P^χ`
to smoothed spherical measures `K_P^χ`. -/
theorem thm_1_1_i_spheres_from_halfwave
    (d : ℕ) (hd : 3 ≤ d) (p : ℝ) (hp1 : 1 < p) (hpc : p < pCrit d)
    (hSig : SigmaExpansionProp d)
    (hHW : DiscreteHalfWaveBound d p) :
    DiscreteSphereBound d p := by
  intro χ hχ_smooth hχ_cpt hχ_supp
  have hp0 : 0 < p := by linarith
  obtain ⟨a, b, ha, hab, hχ_Ioo⟩ := exists_Ioo_bounds_of_compact_subset_Ioi hχ_cpt hχ_supp
  obtain ⟨χ₀, χ₁, hχ₀_smooth, hχ₀_cpt, hχ₀_Ioo, hχ₀_real, hχ₀_one,
          hχ₁_smooth, hχ₁_cpt, hχ₁_Ioo, hχ₁_one⟩ :=
    exists_nested_real_cutoffs ha hab
  have hχ₀_Ioi : tsupport χ₀ ⊆ Ioi (0 : ℝ) :=
    hχ₀_Ioo.trans (fun ρ hρ => lt_trans (half_pos ha) hρ.1)
  obtain ⟨C_hw, hC_hw_pos, hHW_bound⟩ := hHW χ₀ hχ₀_smooth hχ₀_cpt hχ₀_Ioi
  rcases hSig with ⟨b_pos, b_neg, hb_pos_sm, hb_neg_sm, hSig_eq, hb_deriv, _⟩
  have hb_pos_d : ∀ j : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ v : ℝ, 0 < v →
      ‖iteratedDeriv j b_pos v‖ ≤ C * v ^ (-(j : ℝ)) := fun j => by
    obtain ⟨C, hC, h⟩ := hb_deriv j
    exact ⟨C, hC, fun v hv => (h v hv).1⟩
  have hb_neg_d : ∀ j : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ v : ℝ, 0 < v →
      ‖iteratedDeriv j b_neg v‖ ≤ C * v ^ (-(j : ℝ)) := fun j => by
    obtain ⟨C, hC, h⟩ := hb_deriv j
    exact ⟨C, hC, fun v hv => (h v hv).2⟩
  obtain ⟨coeff_pos, C_pos, hC_pos_pos, hcp_bound, hcp_sum⟩ :=
    fourier_series_expansion_b ha hab hχ_smooth hχ_Ioo hχ₀_Ioo hχ₀_one hχ₁_one hb_pos_sm hb_pos_d (d + 3)
  obtain ⟨coeff_neg, C_neg, hC_neg_pos, hcn_bound, hcn_sum⟩ :=
    fourier_series_expansion_b ha hab hχ_smooth hχ_Ioo hχ₀_Ioo hχ₀_one hχ₁_one hb_neg_sm hb_neg_d (d + 3)
  obtain ⟨C_m, hC_m_pos, hK_L1⟩ :=
    radial_phase_multiplier_L1_bound d ha hab hχ₁_smooth hχ₁_cpt hχ₁_Ioo
  obtain ⟨S_int, hS_int_pos, hS_int_bound⟩ := tsum_ofReal_inv_one_add_abs_sq_le
  let C_lin : ℝ := S_int * (C_m * (C_neg + C_pos) * C_hw ^ (1 / p))
  have hC_lin_pos : 0 < C_lin := by
    have : 0 < C_hw ^ (1 / p) := Real.rpow_pos_of_pos hC_hw_pos _
    positivity
  refine ⟨C_lin ^ p, Real.rpow_pos_of_pos hC_lin_pos p, ?_⟩
  intro Pset hSep hP_r c
  have hcp_bound' : ∀ l : ℤ, ∀ r : ℝ, 1 ≤ r →
      ‖coeff_pos l r‖ ≤ C_pos * (1 + |(l : ℝ)|) ^ (-((d : ℝ) + 3)) := by
    intro l r hr
    simpa [Nat.cast_add, Nat.cast_ofNat] using hcp_bound l r hr
  have hcn_bound' : ∀ l : ℤ, ∀ r : ℝ, 1 ≤ r →
      ‖coeff_neg l r‖ ≤ C_neg * (1 + |(l : ℝ)|) ^ (-((d : ℝ) + 3)) := by
    intro l r hr
    simpa [Nat.cast_add, Nat.cast_ofNat] using hcn_bound l r hr
  let E : ℝ := ∑ P ∈ Pset, P.2 ^ (d - 1) * ‖c P‖ ^ p
  have hE_nonneg : 0 ≤ E := Finset.sum_nonneg fun P hP =>
    mul_nonneg (pow_nonneg (by linarith [hP_r P hP]) _) (Real.rpow_nonneg (norm_nonneg _) _)
  have hdecomp :
      (fun x => ∑ P ∈ Pset, c P * smoothedSphereMeasure χ P x) =
      (fun x => ∑' l : ℤ,
        let K_l : Space d → ℂ :=
          invFourierTransform (fun ξ : Space d => χ₁ ‖ξ‖ * ePhase ((l : ℝ) * ‖ξ‖ / (4 * b)))
        let G_neg : Space d → ℂ :=
          fun z => ∑ P ∈ Pset, (c P * coeff_neg l P.2) * halfWaveAtom χ₀ P z
        let G_pos : Space d → ℂ :=
          fun z => ∑ P ∈ Pset, (c P * coeff_pos l P.2) * starRingEnd ℂ (halfWaveAtom χ₀ P z)
        (∫ z : Space d, K_l (x - z) * G_neg z) + (∫ z : Space d, K_l (x - z) * G_pos z)) := by
    funext x
    exact smoothedSphereMeasure_sum_decomp hd ha hab hχ_smooth hχ_cpt hχ_Ioo
      hχ₀_smooth hχ₀_cpt hχ₀_Ioo hχ₀_real hχ₁_smooth hχ₁_cpt hχ₁_Ioo hSig_eq
      hcp_bound' hcn_bound' hcp_sum hcn_sum Pset hP_r c x
  have hlin_bound :
      eLpNorm (fun x => ∑ P ∈ Pset, c P * smoothedSphereMeasure χ P x)
        (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal C_lin * (ENNReal.ofReal E) ^ (1 / p) := by
    rw [hdecomp]
    have htsum := eLpNorm_tsum_le_of_one_lt hp1 (F := fun l x =>
      let K_l : Space d → ℂ :=
        invFourierTransform (fun ξ : Space d => χ₁ ‖ξ‖ * ePhase ((l : ℝ) * ‖ξ‖ / (4 * b)))
      let G_neg : Space d → ℂ :=
        fun z => ∑ P ∈ Pset, (c P * coeff_neg l P.2) * halfWaveAtom χ₀ P z
      let G_pos : Space d → ℂ :=
        fun z => ∑ P ∈ Pset, (c P * coeff_pos l P.2) * starRingEnd ℂ (halfWaveAtom χ₀ P z)
      (∫ z : Space d, K_l (x - z) * G_neg z) + (∫ z : Space d, K_l (x - z) * G_pos z))
      (fun l => by
        have hm := aesm_phase_kernel_and_atoms ha hab hχ₀_smooth hχ₀_cpt hχ₀_Ioo
          hχ₁_smooth hχ₁_cpt hχ₁_Ioo Pset hP_r l
          (fun P => c P * coeff_neg l P.2) (fun P => c P * coeff_pos l P.2)
        exact hm.2.2.2.1.add hm.2.2.2.2)
    refine le_trans htsum ?_
    have hterm : ∀ l : ℤ,
        eLpNorm (fun x =>
          let K_l : Space d → ℂ :=
            invFourierTransform (fun ξ : Space d => χ₁ ‖ξ‖ * ePhase ((l : ℝ) * ‖ξ‖ / (4 * b)))
          let G_neg : Space d → ℂ :=
            fun z => ∑ P ∈ Pset, (c P * coeff_neg l P.2) * halfWaveAtom χ₀ P z
          let G_pos : Space d → ℂ :=
            fun z => ∑ P ∈ Pset, (c P * coeff_pos l P.2) * starRingEnd ℂ (halfWaveAtom χ₀ P z)
          (∫ z : Space d, K_l (x - z) * G_neg z) + (∫ z : Space d, K_l (x - z) * G_pos z))
          (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal ((1 + |(l : ℝ)|) ^ (-2 : ℝ)) *
          (ENNReal.ofReal (C_m * (C_neg + C_pos) * C_hw ^ (1 / p)) * (ENNReal.ofReal E) ^ (1 / p)) := by
      intro l
      have hm := aesm_phase_kernel_and_atoms ha hab hχ₀_smooth hχ₀_cpt hχ₀_Ioo
        hχ₁_smooth hχ₁_cpt hχ₁_Ioo Pset hP_r l
        (fun P => c P * coeff_neg l P.2) (fun P => c P * coeff_pos l P.2)
      let K_l : Space d → ℂ :=
        invFourierTransform (fun ξ : Space d => χ₁ ‖ξ‖ * ePhase ((l : ℝ) * ‖ξ‖ / (4 * b)))
      let G_neg : Space d → ℂ :=
        fun z => ∑ P ∈ Pset, (c P * coeff_neg l P.2) * halfWaveAtom χ₀ P z
      let G_pos : Space d → ℂ :=
        fun z => ∑ P ∈ Pset, (c P * coeff_pos l P.2) * starRingEnd ℂ (halfWaveAtom χ₀ P z)
      have hadd := eLpNorm_add_le_of_one_lt hp1 hm.2.2.2.1 hm.2.2.2.2
      have hY_neg := young_conv_eLpNorm_le hp1 hm.1 hm.2.1
      have hY_pos := young_conv_eLpNorm_le hp1 hm.1 hm.2.2.1
      have h1l_pos : (0 : ℝ) < 1 + |(l : ℝ)| := by positivity
      have hG_neg_bound :
          eLpNorm G_neg (ENNReal.ofReal p) volume ≤
            ENNReal.ofReal (C_neg * (1 + |(l : ℝ)|) ^ (-((d : ℝ) + 3)) * C_hw ^ (1 / p)) *
              (ENNReal.ofReal E) ^ (1 / p) := by
        have h1 := hHW_bound Pset hSep hP_r (fun P => c P * coeff_neg l P.2)
        have hsum_le :
            ∑ P ∈ Pset, P.2 ^ (d - 1) * ‖c P * coeff_neg l P.2‖ ^ p ≤
              (C_neg * (1 + |(l : ℝ)|) ^ (-((d : ℝ) + 3))) ^ p * E := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun P hP => ?_
          rw [norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
          have hcoef := Real.rpow_le_rpow (norm_nonneg _) (hcn_bound' l P.2 (hP_r P hP)) hp0.le
          have hr_nn : 0 ≤ P.2 ^ (d - 1) := pow_nonneg (by linarith [hP_r P hP]) _
          have hc_nn : 0 ≤ ‖c P‖ ^ p := Real.rpow_nonneg (norm_nonneg _) _
          calc P.2 ^ (d - 1) * (‖c P‖ ^ p * ‖coeff_neg l P.2‖ ^ p)
              ≤ P.2 ^ (d - 1) * (‖c P‖ ^ p * (C_neg * (1 + |(l : ℝ)|) ^ (-((d : ℝ) + 3))) ^ p) := by
                gcongr
            _ = (C_neg * (1 + |(l : ℝ)|) ^ (-((d : ℝ) + 3))) ^ p * (P.2 ^ (d - 1) * ‖c P‖ ^ p) := by
                ring
        have h2 : (eLpNorm G_neg (ENNReal.ofReal p) volume) ^ p ≤
            ENNReal.ofReal (C_hw * ((C_neg * (1 + |(l : ℝ)|) ^ (-((d : ℝ) + 3))) ^ p * E)) :=
          le_trans h1 (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hsum_le hC_hw_pos.le))
        have h3 := ENNReal.rpow_le_rpow h2 (by positivity : (0 : ℝ) ≤ 1 / p)
        rw [one_div, ENNReal.rpow_rpow_inv hp0.ne'] at h3
        have hfactor_pos : 0 < C_neg * (1 + |(l : ℝ)|) ^ (-((d : ℝ) + 3)) :=
          mul_pos hC_neg_pos (Real.rpow_pos_of_pos h1l_pos _)
        have hrhs :
            (ENNReal.ofReal (C_hw * ((C_neg * (1 + |(l : ℝ)|) ^ (-((d : ℝ) + 3))) ^ p * E))) ^ p⁻¹ =
              ENNReal.ofReal (C_neg * (1 + |(l : ℝ)|) ^ (-((d : ℝ) + 3)) * C_hw ^ (1 / p)) *
                (ENNReal.ofReal E) ^ (1 / p) := by
          rw [ENNReal.ofReal_mul hC_hw_pos.le,
              ENNReal.ofReal_mul (Real.rpow_nonneg hfactor_pos.le _),
              ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.mpr hp0.le),
              ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.mpr hp0.le),
              ← ENNReal.ofReal_rpow_of_pos hfactor_pos,
              ENNReal.rpow_rpow_inv hp0.ne',
              ENNReal.ofReal_rpow_of_pos hC_hw_pos,
              ← one_div,
              ENNReal.ofReal_mul hfactor_pos.le]
          ring
        rwa [hrhs] at h3
      have hG_pos_bound :
          eLpNorm G_pos (ENNReal.ofReal p) volume ≤
            ENNReal.ofReal (C_pos * (1 + |(l : ℝ)|) ^ (-((d : ℝ) + 3)) * C_hw ^ (1 / p)) *
              (ENNReal.ofReal E) ^ (1 / p) := by
        have hconj_eq :
            (fun z => starRingEnd ℂ (G_pos z)) =
              (fun z => ∑ P ∈ Pset, starRingEnd ℂ (c P * coeff_pos l P.2) * halfWaveAtom χ₀ P z) := by
          funext z
          simp only [G_pos, map_sum, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
        have heq_norm : eLpNorm G_pos (ENNReal.ofReal p) volume =
            eLpNorm (fun z => ∑ P ∈ Pset, starRingEnd ℂ (c P * coeff_pos l P.2) * halfWaveAtom χ₀ P z)
              (ENNReal.ofReal p) volume := by
          rw [← hconj_eq, eLpNorm_conj_eq]
        rw [heq_norm]
        have h1 := hHW_bound Pset hSep hP_r (fun P => starRingEnd ℂ (c P * coeff_pos l P.2))
        have hsum_le :
            ∑ P ∈ Pset, P.2 ^ (d - 1) * ‖starRingEnd ℂ (c P * coeff_pos l P.2)‖ ^ p ≤
              (C_pos * (1 + |(l : ℝ)|) ^ (-((d : ℝ) + 3))) ^ p * E := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun P hP => ?_
          rw [Complex.norm_conj, norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
          have hcoef := Real.rpow_le_rpow (norm_nonneg _) (hcp_bound' l P.2 (hP_r P hP)) hp0.le
          have hr_nn : 0 ≤ P.2 ^ (d - 1) := pow_nonneg (by linarith [hP_r P hP]) _
          have hc_nn : 0 ≤ ‖c P‖ ^ p := Real.rpow_nonneg (norm_nonneg _) _
          calc P.2 ^ (d - 1) * (‖c P‖ ^ p * ‖coeff_pos l P.2‖ ^ p)
              ≤ P.2 ^ (d - 1) * (‖c P‖ ^ p * (C_pos * (1 + |(l : ℝ)|) ^ (-((d : ℝ) + 3))) ^ p) := by
                gcongr
            _ = (C_pos * (1 + |(l : ℝ)|) ^ (-((d : ℝ) + 3))) ^ p * (P.2 ^ (d - 1) * ‖c P‖ ^ p) := by
                ring
        have h2 :
            (eLpNorm (fun z => ∑ P ∈ Pset, starRingEnd ℂ (c P * coeff_pos l P.2) * halfWaveAtom χ₀ P z)
              (ENNReal.ofReal p) volume) ^ p ≤
            ENNReal.ofReal (C_hw * ((C_pos * (1 + |(l : ℝ)|) ^ (-((d : ℝ) + 3))) ^ p * E)) :=
          le_trans h1 (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hsum_le hC_hw_pos.le))
        have h3 := ENNReal.rpow_le_rpow h2 (by positivity : (0 : ℝ) ≤ 1 / p)
        rw [one_div, ENNReal.rpow_rpow_inv hp0.ne'] at h3
        have hfactor_pos : 0 < C_pos * (1 + |(l : ℝ)|) ^ (-((d : ℝ) + 3)) :=
          mul_pos hC_pos_pos (Real.rpow_pos_of_pos h1l_pos _)
        have hrhs :
            (ENNReal.ofReal (C_hw * ((C_pos * (1 + |(l : ℝ)|) ^ (-((d : ℝ) + 3))) ^ p * E))) ^ p⁻¹ =
              ENNReal.ofReal (C_pos * (1 + |(l : ℝ)|) ^ (-((d : ℝ) + 3)) * C_hw ^ (1 / p)) *
                (ENNReal.ofReal E) ^ (1 / p) := by
          rw [ENNReal.ofReal_mul hC_hw_pos.le,
              ENNReal.ofReal_mul (Real.rpow_nonneg hfactor_pos.le _),
              ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.mpr hp0.le),
              ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.mpr hp0.le),
              ← ENNReal.ofReal_rpow_of_pos hfactor_pos,
              ENNReal.rpow_rpow_inv hp0.ne',
              ENNReal.ofReal_rpow_of_pos hC_hw_pos,
              ← one_div,
              ENNReal.ofReal_mul hfactor_pos.le]
          ring
        rwa [hrhs] at h3
      have hcomb :
          ENNReal.ofReal (C_m * (1 + |(l : ℝ)|) ^ ((d : ℝ) + 1)) *
            (ENNReal.ofReal (C_neg * (1 + |(l : ℝ)|) ^ (-((d : ℝ) + 3)) * C_hw ^ (1 / p)) *
              (ENNReal.ofReal E) ^ (1 / p)) +
          ENNReal.ofReal (C_m * (1 + |(l : ℝ)|) ^ ((d : ℝ) + 1)) *
            (ENNReal.ofReal (C_pos * (1 + |(l : ℝ)|) ^ (-((d : ℝ) + 3)) * C_hw ^ (1 / p)) *
              (ENNReal.ofReal E) ^ (1 / p)) =
          ENNReal.ofReal ((1 + |(l : ℝ)|) ^ (-2 : ℝ)) *
            (ENNReal.ofReal (C_m * (C_neg + C_pos) * C_hw ^ (1 / p)) *
              (ENNReal.ofReal E) ^ (1 / p)) := by
        have hrpow_mul :
            (1 + |(l : ℝ)|) ^ ((d : ℝ) + 1) * (1 + |(l : ℝ)|) ^ (-((d : ℝ) + 3)) =
              (1 + |(l : ℝ)|) ^ (-2 : ℝ) := by
          rw [← Real.rpow_add h1l_pos]
          congr 1
          ring
        have hnn1 : 0 ≤ C_m * (1 + |(l : ℝ)|) ^ ((d : ℝ) + 1) := by positivity
        have hnn2 : 0 ≤ C_neg * (1 + |(l : ℝ)|) ^ (-((d : ℝ) + 3)) * C_hw ^ (1 / p) := by
          have := Real.rpow_pos_of_pos hC_hw_pos (1 / p)
          have := Real.rpow_pos_of_pos h1l_pos (-((d : ℝ) + 3))
          positivity
        have hnn3 : 0 ≤ C_pos * (1 + |(l : ℝ)|) ^ (-((d : ℝ) + 3)) * C_hw ^ (1 / p) := by
          have := Real.rpow_pos_of_pos hC_hw_pos (1 / p)
          have := Real.rpow_pos_of_pos h1l_pos (-((d : ℝ) + 3))
          positivity
        have hnn4 : 0 ≤ (1 + |(l : ℝ)|) ^ (-2 : ℝ) := (Real.rpow_pos_of_pos h1l_pos _).le
        have hnn5 : 0 ≤ C_m * (C_neg + C_pos) * C_hw ^ (1 / p) := by
          have := Real.rpow_pos_of_pos hC_hw_pos (1 / p)
          positivity
        rw [← mul_assoc, ← mul_assoc, ← add_mul, ← mul_assoc]
        congr 1
        rw [← ENNReal.ofReal_mul hnn1, ← ENNReal.ofReal_mul hnn1,
            ← ENNReal.ofReal_add (mul_nonneg hnn1 hnn2) (mul_nonneg hnn1 hnn3),
            ← ENNReal.ofReal_mul hnn4]
        congr 1
        calc C_m * (1 + |(l : ℝ)|) ^ ((d : ℝ) + 1) *
                (C_neg * (1 + |(l : ℝ)|) ^ (-((d : ℝ) + 3)) * C_hw ^ (1 / p)) +
              C_m * (1 + |(l : ℝ)|) ^ ((d : ℝ) + 1) *
                (C_pos * (1 + |(l : ℝ)|) ^ (-((d : ℝ) + 3)) * C_hw ^ (1 / p))
            = ((1 + |(l : ℝ)|) ^ ((d : ℝ) + 1) * (1 + |(l : ℝ)|) ^ (-((d : ℝ) + 3))) *
                (C_m * (C_neg + C_pos) * C_hw ^ (1 / p)) := by ring
          _ = (1 + |(l : ℝ)|) ^ (-2 : ℝ) * (C_m * (C_neg + C_pos) * C_hw ^ (1 / p)) := by
                rw [hrpow_mul]
      calc eLpNorm (fun x => (∫ z : Space d, K_l (x - z) * G_neg z) +
              (∫ z : Space d, K_l (x - z) * G_pos z)) (ENNReal.ofReal p) volume
          ≤ eLpNorm (fun x => ∫ z : Space d, K_l (x - z) * G_neg z) (ENNReal.ofReal p) volume +
            eLpNorm (fun x => ∫ z : Space d, K_l (x - z) * G_pos z) (ENNReal.ofReal p) volume := hadd
        _ ≤ (∫⁻ x : Space d, ENNReal.ofReal ‖K_l x‖) * eLpNorm G_neg (ENNReal.ofReal p) volume +
            (∫⁻ x : Space d, ENNReal.ofReal ‖K_l x‖) * eLpNorm G_pos (ENNReal.ofReal p) volume :=
              add_le_add hY_neg hY_pos
        _ ≤ ENNReal.ofReal (C_m * (1 + |(l : ℝ)|) ^ ((d : ℝ) + 1)) *
              (ENNReal.ofReal (C_neg * (1 + |(l : ℝ)|) ^ (-((d : ℝ) + 3)) * C_hw ^ (1 / p)) *
                (ENNReal.ofReal E) ^ (1 / p)) +
            ENNReal.ofReal (C_m * (1 + |(l : ℝ)|) ^ ((d : ℝ) + 1)) *
              (ENNReal.ofReal (C_pos * (1 + |(l : ℝ)|) ^ (-((d : ℝ) + 3)) * C_hw ^ (1 / p)) *
                (ENNReal.ofReal E) ^ (1 / p)) :=
              add_le_add (mul_le_mul' (hK_L1 l) hG_neg_bound) (mul_le_mul' (hK_L1 l) hG_pos_bound)
        _ = ENNReal.ofReal ((1 + |(l : ℝ)|) ^ (-2 : ℝ)) *
              (ENNReal.ofReal (C_m * (C_neg + C_pos) * C_hw ^ (1 / p)) *
                (ENNReal.ofReal E) ^ (1 / p)) := hcomb
    calc ∑' l : ℤ, eLpNorm (fun x =>
            let K_l : Space d → ℂ :=
              invFourierTransform (fun ξ : Space d => χ₁ ‖ξ‖ * ePhase ((l : ℝ) * ‖ξ‖ / (4 * b)))
            let G_neg : Space d → ℂ :=
              fun z => ∑ P ∈ Pset, (c P * coeff_neg l P.2) * halfWaveAtom χ₀ P z
            let G_pos : Space d → ℂ :=
              fun z => ∑ P ∈ Pset, (c P * coeff_pos l P.2) * starRingEnd ℂ (halfWaveAtom χ₀ P z)
            (∫ z : Space d, K_l (x - z) * G_neg z) + (∫ z : Space d, K_l (x - z) * G_pos z))
            (ENNReal.ofReal p) volume
        ≤ ∑' l : ℤ, ENNReal.ofReal ((1 + |(l : ℝ)|) ^ (-2 : ℝ)) *
            (ENNReal.ofReal (C_m * (C_neg + C_pos) * C_hw ^ (1 / p)) * (ENNReal.ofReal E) ^ (1 / p)) :=
          ENNReal.tsum_le_tsum hterm
      _ = (∑' l : ℤ, ENNReal.ofReal ((1 + |(l : ℝ)|) ^ (-2 : ℝ))) *
            (ENNReal.ofReal (C_m * (C_neg + C_pos) * C_hw ^ (1 / p)) * (ENNReal.ofReal E) ^ (1 / p)) :=
          ENNReal.tsum_mul_right
      _ ≤ ENNReal.ofReal S_int *
            (ENNReal.ofReal (C_m * (C_neg + C_pos) * C_hw ^ (1 / p)) * (ENNReal.ofReal E) ^ (1 / p)) :=
          mul_le_mul' hS_int_bound le_rfl
      _ = ENNReal.ofReal C_lin * (ENNReal.ofReal E) ^ (1 / p) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul hS_int_pos.le]
  have hpow := ENNReal.rpow_le_rpow hlin_bound hp0.le
  refine le_trans hpow ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le,
      ENNReal.ofReal_rpow_of_pos hC_lin_pos,
      one_div, ENNReal.rpow_inv_rpow hp0.ne',
      ← ENNReal.ofReal_mul (Real.rpow_pos_of_pos hC_lin_pos p).le]

/-! ### 3. Section 7.2a Helpers and Proof (`cor_7_1_cont_annular`) -/

private lemma cont_Ici_one_lattice_repr {d : ℕ}
    (K₁ : Param d → Space d → ℂ)
    (hK₁_cont : Continuous (fun z : Param d × Space d => K₁ z.1 z.2))
    (h₀ : Space d × ℝ → ℂ) (hh₀_sm : StronglyMeasurable h₀)
    {M₀ R₁ R₂ : ℝ} (hM₀_nn : 0 ≤ M₀) (hR₁_pos : 0 < R₁) (hR₁₂ : R₁ < R₂)
    (hh₀_bound : ∀ z : Space d × ℝ, ‖h₀ z‖ ≤ M₀)
    (hh₀_supp : ∀ y r, h₀ (y, r) ≠ 0 → ‖y‖ ≤ R₂ ∧ r ∈ Icc R₁ R₂)
    (x : Space d) :
    (∫ r in Ici (1 : ℝ), ∫ y : Space d, h₀ (y, r) * K₁ (y, r) x) =
      ∫ v in Ico (0 : ℝ) 1, ∫ u in unitCube d 0,
        ∑ p ∈ (Fintype.piFinset fun _ : Fin d =>
            Finset.Icc (-((⌈R₂⌉₊ + 1 : ℕ) : ℤ)) ((⌈R₂⌉₊ + 1 : ℕ) : ℤ)) ×ˢ
            Finset.Icc 1 (⌈R₂⌉₊ + 1),
          h₀ (intVec d p.1 + u, (p.2 : ℝ) + v) * K₁ (intVec d p.1 + u, (p.2 : ℝ) + v) x := by
  classical
  let N : ℕ := ⌈R₂⌉₊ + 1
  let M_N : Finset (Fin d → ℤ) := Fintype.piFinset fun _ : Fin d => Finset.Icc (-(N : ℤ)) (N : ℤ)
  let A_N : Set (Space d) := ⋃ m ∈ M_N, unitCube d m
  let I_N : Set ℝ := ⋃ n ∈ Finset.Icc 1 N, Ico (n : ℝ) ((n : ℝ) + 1)
  have hA_meas : MeasurableSet A_N :=
    MeasurableSet.iUnion fun m => MeasurableSet.iUnion fun _ => measurableSet_unitCube d m
  have hI_meas : MeasurableSet I_N :=
    MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun _ => measurableSet_Ico
  have hI_sub : I_N ⊆ Ici (1 : ℝ) := by
    intro r hr
    simp only [I_N, Set.mem_iUnion, exists_prop, Finset.mem_Icc, Set.mem_Ico] at hr
    rcases hr with ⟨n, ⟨hn1, _⟩, hr1, _⟩
    have hn1' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    exact le_trans hn1' hr1
  have hy_mem_A : ∀ y : Space d, ‖y‖ ≤ R₂ → y ∈ A_N := by
    intro y hy
    simp only [A_N, Set.mem_iUnion, exists_prop]
    refine ⟨fun i : Fin d => ⌊y i⌋, ?_, fun i => ⟨Int.floor_le (y i), Int.lt_floor_add_one (y i)⟩⟩
    simp only [M_N, Fintype.mem_piFinset, Finset.mem_Icc]
    intro i
    have hcoord : |y i| ≤ R₂ := by
      rw [← Real.norm_eq_abs]
      exact le_trans (PiLp.norm_apply_le y i) hy
    have hRN : R₂ < (N : ℝ) := by
      have h1 : R₂ ≤ (⌈R₂⌉₊ : ℝ) := Nat.le_ceil R₂
      have h2 : (⌈R₂⌉₊ : ℝ) < (N : ℝ) := by simp only [N, Nat.cast_add, Nat.cast_one]; linarith
      linarith
    have hlo : -((N : ℤ) : ℝ) < (⌊y i⌋ : ℝ) + 1 := by
      have := abs_le.mp hcoord
      have hcast : ((N : ℤ) : ℝ) = (N : ℝ) := Int.cast_natCast N
      linarith [Int.lt_floor_add_one (y i)]
    have hhi : (⌊y i⌋ : ℝ) < (N : ℝ) := by
      have := abs_le.mp hcoord
      linarith [Int.floor_le (y i)]
    have hlo' : -(N : ℤ) < ⌊y i⌋ + 1 := by exact_mod_cast hlo
    have hhi' : ⌊y i⌋ < (N : ℤ) := by exact_mod_cast hhi
    omega
  have hr_mem_I : ∀ r : ℝ, 1 ≤ r → r ≤ R₂ → r ∈ I_N := by
    intro r hr1 hr2
    simp only [I_N, Set.mem_iUnion, exists_prop, Finset.mem_Icc, Set.mem_Ico]
    let n : ℕ := ⌊r⌋₊
    have hn1 : 1 ≤ n := Nat.le_floor (by simpa using hr1)
    have hn2 : n ≤ N := by
      have h1 : (n : ℝ) ≤ R₂ := le_trans (Nat.floor_le (by linarith)) hr2
      have h2 : R₂ ≤ (⌈R₂⌉₊ : ℝ) := Nat.le_ceil R₂
      have h3 : (n : ℝ) ≤ (N : ℝ) := by simp only [N, Nat.cast_add, Nat.cast_one]; linarith
      exact_mod_cast h3
    exact ⟨n, ⟨hn1, hn2⟩, Nat.floor_le (by linarith), Nat.lt_floor_add_one r⟩
  have hIco_disj : Pairwise (fun n₁ n₂ : ℕ =>
      Disjoint (Ico (n₁ : ℝ) ((n₁ : ℝ) + 1)) (Ico (n₂ : ℝ) ((n₂ : ℝ) + 1))) := by
    intro n₁ n₂ hne
    rw [Set.disjoint_left]
    intro r hx₁ hx₂
    have h1 : n₁ < n₂ + 1 := by exact_mod_cast lt_of_le_of_lt hx₁.1 hx₂.2
    have h2 : n₂ < n₁ + 1 := by exact_mod_cast lt_of_le_of_lt hx₂.1 hx₁.2
    omega
  let K_box : Set (Param d) := Metric.closedBall (0 : Space d) R₂ ×ˢ Icc (1 : ℝ) (max 1 R₂)
  have hKbox_cpt : IsCompact K_box := (isCompact_closedBall (0 : Space d) R₂).prod isCompact_Icc
  have hK₁_x_cont : Continuous (fun P : Param d => K₁ P x) :=
    hK₁_cont.comp (continuous_id.prodMk (continuous_const : Continuous fun _ : Param d => x))
  obtain ⟨C_raw, hC_raw⟩ := hKbox_cpt.exists_bound_of_continuousOn hK₁_x_cont.continuousOn
  let C_x : ℝ := max C_raw 0
  have hCx_nn : 0 ≤ C_x := le_max_right _ _
  have hprod_bound : ∀ (y : Space d) (r : ℝ), 1 ≤ r → ‖h₀ (y, r) * K₁ (y, r) x‖ ≤ M₀ * C_x := by
    intro y r hr1
    by_cases h0 : h₀ (y, r) = 0
    · simp only [h0, zero_mul, norm_zero]; exact mul_nonneg hM₀_nn hCx_nn
    · have hs := hh₀_supp y r h0
      have hmem : (y, r) ∈ K_box :=
        ⟨by rw [Metric.mem_closedBall, dist_zero_right]; exact hs.1,
         ⟨hr1, le_trans hs.2.2 (le_max_right 1 R₂)⟩⟩
      rw [norm_mul]
      exact mul_le_mul (hh₀_bound (y, r)) (le_trans (hC_raw (y, r) hmem) (le_max_left _ _))
        (norm_nonneg _) hM₀_nn
  have hinner_eq : ∀ r : ℝ, 1 ≤ r →
      (∫ y : Space d, h₀ (y, r) * K₁ (y, r) x) =
        ∫ u in unitCube d 0, ∑ m ∈ M_N, h₀ (intVec d m + u, r) * K₁ (intVec d m + u, r) x := by
    intro r hr1
    have hind_y : (fun y : Space d => h₀ (y, r) * K₁ (y, r) x) =
        A_N.indicator (fun y => h₀ (y, r) * K₁ (y, r) x) := by
      funext y
      by_cases hy : y ∈ A_N
      · simp [Set.indicator_apply, hy]
      · have h0 : h₀ (y, r) = 0 := by
          by_contra hne
          exact hy (hy_mem_A y (hh₀_supp y r hne).1)
        simp [Set.indicator_apply, hy, h0]
    rw [hind_y, integral_indicator hA_meas]
    have hy_sm : StronglyMeasurable (fun y : Space d => h₀ (y, r) * K₁ (y, r) x) :=
      (hh₀_sm.comp_measurable (continuous_id.prodMk continuous_const).measurable).mul
        (hK₁_x_cont.comp (continuous_id.prodMk continuous_const)).stronglyMeasurable
    have hy_int_m : ∀ m ∈ M_N, IntegrableOn (fun y : Space d => h₀ (y, r) * K₁ (y, r) x)
        (unitCube d m) volume := by
      intro m _
      haveI : IsFiniteMeasure (volume.restrict (unitCube d m)) :=
        ⟨by rw [Measure.restrict_apply_univ, volume_unitCube m]; exact ENNReal.one_lt_top⟩
      exact (integrable_const (M₀ * C_x)).mono' hy_sm.aestronglyMeasurable
        (ae_of_all _ fun y => hprod_bound y r hr1)
    rw [(setIntegral_biUnion_finset_aux M_N (unitCube_pairwiseDisjoint d)
          (fun m _ => measurableSet_unitCube d m) hy_int_m).2]
    rw [Finset.sum_congr rfl fun m _ =>
      setIntegral_unitCube_shift m (fun y => h₀ (y, r) * K₁ (y, r) x)]
    haveI : IsFiniteMeasure (volume.restrict (unitCube d 0)) :=
      ⟨by rw [Measure.restrict_apply_univ, volume_unitCube_zero d]; exact ENNReal.one_lt_top⟩
    symm
    refine integral_finset_sum_of_integrable M_N fun m _ => ?_
    have hm_sm : StronglyMeasurable
        (fun u : Space d => h₀ (intVec d m + u, r) * K₁ (intVec d m + u, r) x) :=
      hy_sm.comp_measurable (continuous_const.add continuous_id).measurable
    exact (integrable_const (M₀ * C_x)).mono' hm_sm.aestronglyMeasurable
      (ae_of_all _ fun u => hprod_bound (intVec d m + u) r hr1)
  have hind_r : (Ici (1 : ℝ)).indicator (fun r => ∫ y : Space d, h₀ (y, r) * K₁ (y, r) x) =
      I_N.indicator (fun r => ∫ y : Space d, h₀ (y, r) * K₁ (y, r) x) := by
    funext r
    by_cases hrI : r ∈ I_N
    · simp [Set.indicator_apply, hrI, hI_sub hrI]
    · simp only [Set.indicator_apply, if_neg hrI]
      split_ifs with hr1
      · have hzero_y : ∀ y : Space d, h₀ (y, r) * K₁ (y, r) x = 0 := fun y => by
          have h0 : h₀ (y, r) = 0 := by
            by_contra hne
            exact hrI (hr_mem_I r hr1 (hh₀_supp y r hne).2.2)
          simp [h0]
        simp [hzero_y]
      · rfl
  rw [← integral_indicator measurableSet_Ici, hind_r, integral_indicator hI_meas]
  have hinner_sm_r : StronglyMeasurable (fun r : ℝ => ∫ y : Space d, h₀ (y, r) * K₁ (y, r) x) := by
    have hjoint : StronglyMeasurable (fun p : ℝ × Space d => h₀ (p.2, p.1) * K₁ (p.2, p.1) x) :=
      (hh₀_sm.comp_measurable (continuous_snd.prodMk continuous_fst).measurable).mul
        (hK₁_x_cont.comp (continuous_snd.prodMk continuous_fst)).stronglyMeasurable
    exact hjoint.integral_prod_right'
  have hinner_bound_r : ∀ r : ℝ, 1 ≤ r →
      ‖∫ y : Space d, h₀ (y, r) * K₁ (y, r) x‖ ≤ (M_N.card : ℝ) * (M₀ * C_x) := by
    intro r hr1
    rw [hinner_eq r hr1]
    haveI : IsFiniteMeasure (volume.restrict (unitCube d 0)) :=
      ⟨by rw [Measure.restrict_apply_univ, volume_unitCube_zero d]; exact ENNReal.one_lt_top⟩
    have hsum_sm : StronglyMeasurable (fun u : Space d =>
        ∑ m ∈ M_N, h₀ (intVec d m + u, r) * K₁ (intVec d m + u, r) x) :=
      stronglyMeasurable_finset_sum M_N fun m _ =>
        (hh₀_sm.comp_measurable
          ((continuous_const.add continuous_id).prodMk continuous_const).measurable).mul
        (hK₁_x_cont.comp ((continuous_const.add continuous_id).prodMk continuous_const)).stronglyMeasurable
    have hsum_bd : ∀ u : Space d,
        ‖∑ m ∈ M_N, h₀ (intVec d m + u, r) * K₁ (intVec d m + u, r) x‖ ≤
          (M_N.card : ℝ) * (M₀ * C_x) := fun u => by
      calc ‖∑ m ∈ M_N, h₀ (intVec d m + u, r) * K₁ (intVec d m + u, r) x‖
          ≤ ∑ m ∈ M_N, ‖h₀ (intVec d m + u, r) * K₁ (intVec d m + u, r) x‖ := norm_sum_le _ _
        _ ≤ ∑ _m ∈ M_N, (M₀ * C_x) := Finset.sum_le_sum fun m _ => hprod_bound _ r hr1
        _ = (M_N.card : ℝ) * (M₀ * C_x) := by simp
    have hint_u : IntegrableOn (fun u : Space d =>
        ‖∑ m ∈ M_N, h₀ (intVec d m + u, r) * K₁ (intVec d m + u, r) x‖) (unitCube d 0) volume :=
      (integrable_const ((M_N.card : ℝ) * (M₀ * C_x))).mono' hsum_sm.norm.aestronglyMeasurable
        (ae_of_all _ fun u => by
          rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
          exact hsum_bd u)
    calc ‖∫ u in unitCube d 0, ∑ m ∈ M_N, h₀ (intVec d m + u, r) * K₁ (intVec d m + u, r) x‖
        ≤ ∫ u in unitCube d 0, ‖∑ m ∈ M_N, h₀ (intVec d m + u, r) * K₁ (intVec d m + u, r) x‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ _ in unitCube d 0, ((M_N.card : ℝ) * (M₀ * C_x)) :=
          integral_mono hint_u (integrable_const _) hsum_bd
      _ = (M_N.card : ℝ) * (M₀ * C_x) := by
          rw [setIntegral_const, smul_eq_mul, Measure.real_def, volume_unitCube_zero,
              ENNReal.toReal_one, one_mul]
  have hr_int_n : ∀ n ∈ Finset.Icc 1 N,
      IntegrableOn (fun r : ℝ => ∫ y : Space d, h₀ (y, r) * K₁ (y, r) x)
        (Ico (n : ℝ) ((n : ℝ) + 1)) volume := by
    intro n hn
    have hvol_Ico : volume (Ico (n : ℝ) ((n : ℝ) + 1)) = 1 := by rw [Real.volume_Ico]; simp
    haveI : IsFiniteMeasure (volume.restrict (Ico (n : ℝ) ((n : ℝ) + 1))) :=
      ⟨by rw [Measure.restrict_apply_univ, hvol_Ico]; exact ENNReal.one_lt_top⟩
    refine (integrable_const ((M_N.card : ℝ) * (M₀ * C_x))).mono'
      hinner_sm_r.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ico] with r hr
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
    exact hinner_bound_r r (le_trans hn1 hr.1)
  rw [(setIntegral_biUnion_finset_aux (Finset.Icc 1 N) hIco_disj
        (fun _ _ => measurableSet_Ico) hr_int_n).2]
  rw [Finset.sum_congr rfl fun n _ =>
    setIntegral_Ico_shift n (fun r => ∫ y : Space d, h₀ (y, r) * K₁ (y, r) x)]
  haveI : IsFiniteMeasure (volume.restrict (Ico (0 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ico]; simp⟩
  have hsum_v :
      (∑ n ∈ Finset.Icc 1 N, ∫ v in Ico (0 : ℝ) 1,
        ∫ y : Space d, h₀ (y, (n : ℝ) + v) * K₁ (y, (n : ℝ) + v) x) =
      ∫ v in Ico (0 : ℝ) 1,
        ∑ n ∈ Finset.Icc 1 N, ∫ y : Space d, h₀ (y, (n : ℝ) + v) * K₁ (y, (n : ℝ) + v) x := by
    symm
    refine integral_finset_sum_of_integrable (Finset.Icc 1 N) fun n hn => ?_
    refine (integrable_const ((M_N.card : ℝ) * (M₀ * C_x))).mono'
      (hinner_sm_r.comp_measurable (continuous_const.add continuous_id).measurable).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ico] with v hv
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
    exact hinner_bound_r ((n : ℝ) + v) (by linarith [hv.1])
  rw [hsum_v]
  refine setIntegral_congr_fun measurableSet_Ico fun v hv => ?_
  haveI : IsFiniteMeasure (volume.restrict (unitCube d 0)) :=
    ⟨by rw [Measure.restrict_apply_univ, volume_unitCube_zero d]; exact ENNReal.one_lt_top⟩
  have hstep1 :
      (∑ n ∈ Finset.Icc 1 N, ∫ y : Space d, h₀ (y, (n : ℝ) + v) * K₁ (y, (n : ℝ) + v) x) =
      ∑ n ∈ Finset.Icc 1 N, ∫ u in unitCube d 0,
        ∑ m ∈ M_N, h₀ (intVec d m + u, (n : ℝ) + v) * K₁ (intVec d m + u, (n : ℝ) + v) x := by
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
    exact hinner_eq ((n : ℝ) + v) (by linarith [hv.1])
  rw [hstep1]
  have hstep2 :
      (∑ n ∈ Finset.Icc 1 N, ∫ u in unitCube d 0,
        ∑ m ∈ M_N, h₀ (intVec d m + u, (n : ℝ) + v) * K₁ (intVec d m + u, (n : ℝ) + v) x) =
      ∫ u in unitCube d 0,
        ∑ n ∈ Finset.Icc 1 N, ∑ m ∈ M_N,
          h₀ (intVec d m + u, (n : ℝ) + v) * K₁ (intVec d m + u, (n : ℝ) + v) x := by
    symm
    refine integral_finset_sum_of_integrable (Finset.Icc 1 N) fun n hn => ?_
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
    have hsm_u : StronglyMeasurable (fun u : Space d =>
        ∑ m ∈ M_N, h₀ (intVec d m + u, (n : ℝ) + v) * K₁ (intVec d m + u, (n : ℝ) + v) x) :=
      stronglyMeasurable_finset_sum M_N fun m _ =>
        (hh₀_sm.comp_measurable
          ((continuous_const.add continuous_id).prodMk continuous_const).measurable).mul
        (hK₁_x_cont.comp ((continuous_const.add continuous_id).prodMk continuous_const)).stronglyMeasurable
    exact (integrable_const ((M_N.card : ℝ) * (M₀ * C_x))).mono' hsm_u.aestronglyMeasurable
      (ae_of_all _ fun u => by
        calc ‖∑ m ∈ M_N, h₀ (intVec d m + u, (n : ℝ) + v) * K₁ (intVec d m + u, (n : ℝ) + v) x‖
            ≤ ∑ m ∈ M_N, ‖h₀ (intVec d m + u, (n : ℝ) + v) * K₁ (intVec d m + u, (n : ℝ) + v) x‖ :=
              norm_sum_le _ _
          _ ≤ ∑ _m ∈ M_N, (M₀ * C_x) := Finset.sum_le_sum fun m _ => hprod_bound _ _ (by linarith [hv.1])
          _ = (M_N.card : ℝ) * (M₀ * C_x) := by simp)
  rw [hstep2]
  congr 1; funext u
  rw [Finset.sum_comm]
  exact (Finset.sum_product (s := M_N) (t := Finset.Icc 1 N)
    (f := fun p : (Fin d → ℤ) × ℕ =>
      h₀ (intVec d p.1 + u, (p.2 : ℝ) + v) * K₁ (intVec d p.1 + u, (p.2 : ℝ) + v) x)).symm

private lemma cont_Ici_one_fubini_holder {d : ℕ} {p : ℝ} (hp1 : 1 < p)
    (G : Space d → ℝ → Space d → ℂ)
    (hG_sm : StronglyMeasurable (fun q : (Space d × ℝ) × Space d => G q.2 q.1.2 q.1.1)) :
    ∫⁻ x : Space d, ‖∫ v in Ico (0 : ℝ) 1, ∫ u in unitCube d 0, G u v x‖ₑ ^ p ≤
      ∫⁻ v in Ico (0 : ℝ) 1, ∫⁻ u in unitCube d 0, ∫⁻ x : Space d, ‖G u v x‖ₑ ^ p := by
  have hp0 : 0 < p := by linarith
  have hG_enorm : Measurable (fun q : (Space d × ℝ) × Space d => ‖G q.2 q.1.2 q.1.1‖ₑ) := by
    have heq : (fun q : (Space d × ℝ) × Space d => ‖G q.2 q.1.2 q.1.1‖ₑ) =
        fun q => ENNReal.ofReal ‖G q.2 q.1.2 q.1.1‖ := by
      funext q; exact (ofReal_norm_eq_enorm' _).symm
    rw [heq]
    exact ENNReal.continuous_ofReal.measurable.comp (continuous_norm.measurable.comp hG_sm.measurable)
  have hvol_Ico0 : (volume.restrict (Ico (0 : ℝ) 1)) Set.univ ≤ 1 := by
    rw [Measure.restrict_apply_univ, Real.volume_Ico, sub_zero, ENNReal.ofReal_one]
  have hvol_cube0 : (volume.restrict (unitCube d 0)) Set.univ ≤ 1 := by
    rw [Measure.restrict_apply_univ, volume_unitCube_zero]
  have hpt_x : ∀ x : Space d,
      ‖∫ v in Ico (0 : ℝ) 1, ∫ u in unitCube d 0, G u v x‖ₑ ^ p ≤
        ∫⁻ v in Ico (0 : ℝ) 1, ∫⁻ u in unitCube d 0, ‖G u v x‖ₑ ^ p := by
    intro x
    have h1 : ‖∫ v in Ico (0 : ℝ) 1, ∫ u in unitCube d 0, G u v x‖ₑ ≤
        ∫⁻ v in Ico (0 : ℝ) 1, ∫⁻ u in unitCube d 0, ‖G u v x‖ₑ :=
      le_trans (enorm_integral_le_lintegral_enorm' _)
        (lintegral_mono fun v => enorm_integral_le_lintegral_enorm' _)
    have hmeas_v : Measurable (fun v : ℝ => ∫⁻ u in unitCube d 0, ‖G u v x‖ₑ) := by
      have hmap_v : Continuous (fun p : ℝ × Space d => ((x, p.1), p.2)) :=
        ((continuous_const : Continuous fun _ : ℝ × Space d => x).prodMk continuous_fst).prodMk
          continuous_snd
      exact (hG_enorm.comp hmap_v.measurable).lintegral_prod_right'
    calc ‖∫ v in Ico (0 : ℝ) 1, ∫ u in unitCube d 0, G u v x‖ₑ ^ p
        ≤ (∫⁻ v in Ico (0 : ℝ) 1, ∫⁻ u in unitCube d 0, ‖G u v x‖ₑ) ^ p :=
          ENNReal.rpow_le_rpow h1 hp0.le
      _ ≤ ∫⁻ v in Ico (0 : ℝ) 1, (∫⁻ u in unitCube d 0, ‖G u v x‖ₑ) ^ p :=
          lintegral_rpow_le_of_measure_le_one hvol_Ico0 hp1 hmeas_v.aemeasurable
      _ ≤ ∫⁻ v in Ico (0 : ℝ) 1, ∫⁻ u in unitCube d 0, ‖G u v x‖ₑ ^ p := by
          refine lintegral_mono fun v => ?_
          have hmap_u : Continuous (fun u : Space d => ((x, v), u)) :=
            (continuous_const : Continuous fun _ : Space d => (x, v)).prodMk continuous_id
          exact lintegral_rpow_le_of_measure_le_one hvol_cube0 hp1
            (hG_enorm.comp hmap_u.measurable).aemeasurable
  have hmeas_vx : Measurable (fun q : Space d × ℝ => ∫⁻ u in unitCube d 0, ‖G u q.2 q.1‖ₑ ^ p) :=
    (hG_enorm.pow_const p).lintegral_prod_right'
  calc ∫⁻ x : Space d, ‖∫ v in Ico (0 : ℝ) 1, ∫ u in unitCube d 0, G u v x‖ₑ ^ p
      ≤ ∫⁻ x : Space d, ∫⁻ v in Ico (0 : ℝ) 1, ∫⁻ u in unitCube d 0, ‖G u v x‖ₑ ^ p :=
        lintegral_mono hpt_x
    _ = ∫⁻ v in Ico (0 : ℝ) 1, ∫⁻ x : Space d, ∫⁻ u in unitCube d 0, ‖G u v x‖ₑ ^ p :=
        lintegral_lintegral_swap hmeas_vx.aemeasurable
    _ = ∫⁻ v in Ico (0 : ℝ) 1, ∫⁻ u in unitCube d 0, ∫⁻ x : Space d, ‖G u v x‖ₑ ^ p := by
        refine lintegral_congr fun v => ?_
        have hmap_ux : Continuous (fun q : Space d × Space d => ((q.1, v), q.2)) :=
          (continuous_fst.prodMk (continuous_const : Continuous fun _ : Space d × Space d => v)).prodMk
            continuous_snd
        have hm_ux : Measurable (fun q : Space d × Space d => ‖G q.2 v q.1‖ₑ ^ p) :=
          (hG_enorm.comp hmap_ux.measurable).pow_const p
        exact lintegral_lintegral_swap hm_ux.aemeasurable

private lemma lintegral_Ico_cube_sum_eq {d : ℕ} (N : ℕ)
    (F_rhs : Space d × ℝ → ℝ≥0∞) (hFrhs_meas : Measurable F_rhs) :
    let M_N : Finset (Fin d → ℤ) := Fintype.piFinset fun _ : Fin d => Finset.Icc (-(N : ℤ)) (N : ℤ)
    let S_N : Finset ((Fin d → ℤ) × ℕ) := M_N ×ˢ Finset.Icc 1 N
    let A_N : Set (Space d) := ⋃ m ∈ M_N, unitCube d m
    let I_N : Set ℝ := ⋃ n ∈ Finset.Icc 1 N, Ico (n : ℝ) ((n : ℝ) + 1)
    (∫⁻ v in Ico (0 : ℝ) 1, ∫⁻ u in unitCube d 0,
      ∑ q ∈ S_N, F_rhs (intVec d q.1 + u, (q.2 : ℝ) + v)) =
    ∫⁻ r in I_N, ∫⁻ y in A_N, F_rhs (y, r) := by
  dsimp only
  let M_N : Finset (Fin d → ℤ) := Fintype.piFinset fun _ : Fin d => Finset.Icc (-(N : ℤ)) (N : ℤ)
  let S_N : Finset ((Fin d → ℤ) × ℕ) := M_N ×ˢ Finset.Icc 1 N
  let A_N : Set (Space d) := ⋃ m ∈ M_N, unitCube d m
  let I_N : Set ℝ := ⋃ n ∈ Finset.Icc 1 N, Ico (n : ℝ) ((n : ℝ) + 1)
  have hA_meas : MeasurableSet A_N :=
    MeasurableSet.iUnion fun m => MeasurableSet.iUnion fun _ => measurableSet_unitCube d m
  have hIco_disj : Pairwise (fun n₁ n₂ : ℕ =>
      Disjoint (Ico (n₁ : ℝ) ((n₁ : ℝ) + 1)) (Ico (n₂ : ℝ) ((n₂ : ℝ) + 1))) := by
    intro n₁ n₂ hne
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    have h1 : n₁ < n₂ + 1 := by exact_mod_cast lt_of_le_of_lt hx₁.1 hx₂.2
    have h2 : n₂ < n₁ + 1 := by exact_mod_cast lt_of_le_of_lt hx₂.1 hx₁.2
    omega
  have hsum_v_eq : ∀ v : ℝ,
      (∫⁻ u in unitCube d 0, ∑ q ∈ S_N, F_rhs (intVec d q.1 + u, (q.2 : ℝ) + v)) =
        ∑ n ∈ Finset.Icc 1 N, ∫⁻ y in A_N, F_rhs (y, (n : ℝ) + v) := by
    intro v
    have hswap_fin : ∀ u : Space d,
        (∑ q ∈ S_N, F_rhs (intVec d q.1 + u, (q.2 : ℝ) + v)) =
          ∑ n ∈ Finset.Icc 1 N, ∑ m ∈ M_N, F_rhs (intVec d m + u, (n : ℝ) + v) := fun u => by
      rw [Finset.sum_product, Finset.sum_comm]
    simp_rw [hswap_fin]
    have hm_n : ∀ n ∈ Finset.Icc 1 N, Measurable (fun u : Space d =>
        ∑ m ∈ M_N, F_rhs (intVec d m + u, (n : ℝ) + v)) := fun n _ =>
      measurable_finset_sum M_N fun m _ =>
        hFrhs_meas.comp ((continuous_const.add continuous_id).prodMk continuous_const).measurable
    rw [lintegral_finset_sum_of_measurable (Finset.Icc 1 N) hm_n]
    refine Finset.sum_congr rfl fun n _ => ?_
    have hm_m : ∀ m ∈ M_N, Measurable (fun u : Space d =>
        F_rhs (intVec d m + u, (n : ℝ) + v)) := fun m _ =>
      hFrhs_meas.comp ((continuous_const.add continuous_id).prodMk continuous_const).measurable
    rw [lintegral_finset_sum_of_measurable M_N hm_m]
    rw [Finset.sum_congr rfl fun m _ =>
      (setLIntegral_unitCube_shift m (fun y => F_rhs (y, (n : ℝ) + v))).symm]
    exact (setLIntegral_biUnion_finset_eq M_N (unitCube_pairwiseDisjoint d)
      (fun m _ => measurableSet_unitCube d m)
      (hFrhs_meas.comp (continuous_id.prodMk continuous_const).measurable)).symm
  have hA_lint_meas : Measurable (fun r : ℝ => ∫⁻ y in A_N, F_rhs (y, r)) := by
    have heq : (fun r : ℝ => ∫⁻ y in A_N, F_rhs (y, r)) =
        fun r => ∫⁻ y : Space d, (A_N ×ˢ (Set.univ : Set ℝ)).indicator F_rhs (y, r) := by
      funext r
      rw [← lintegral_indicator hA_meas]
      congr 1; funext y
      by_cases hy : y ∈ A_N <;> simp [Set.indicator_apply, hy]
    rw [heq]
    exact (hFrhs_meas.indicator (hA_meas.prod MeasurableSet.univ)).lintegral_prod_left'
  calc (∫⁻ v in Ico (0 : ℝ) 1, ∫⁻ u in unitCube d 0,
          ∑ q ∈ S_N, F_rhs (intVec d q.1 + u, (q.2 : ℝ) + v))
      = ∫⁻ v in Ico (0 : ℝ) 1, ∑ n ∈ Finset.Icc 1 N, ∫⁻ y in A_N, F_rhs (y, (n : ℝ) + v) :=
        lintegral_congr hsum_v_eq
    _ = ∑ n ∈ Finset.Icc 1 N, ∫⁻ v in Ico (0 : ℝ) 1, ∫⁻ y in A_N, F_rhs (y, (n : ℝ) + v) :=
        lintegral_finset_sum_of_measurable (Finset.Icc 1 N)
          (fun n _ => hA_lint_meas.comp (continuous_const.add continuous_id).measurable)
    _ = ∑ n ∈ Finset.Icc 1 N, ∫⁻ r in Ico (n : ℝ) ((n : ℝ) + 1), ∫⁻ y in A_N, F_rhs (y, r) :=
        Finset.sum_congr rfl fun n _ =>
          (setLIntegral_Ico_shift n (fun r => ∫⁻ y in A_N, F_rhs (y, r))).symm
    _ = ∫⁻ r in I_N, ∫⁻ y in A_N, F_rhs (y, r) :=
        (setLIntegral_biUnion_finset_eq (Finset.Icc 1 N) hIco_disj
          (fun _ _ => measurableSet_Ico) hA_lint_meas).symm

private lemma cont_Ici_one_disc_uv {d : ℕ} {p : ℝ} (hp1 : 1 < p)
    (K : Param d → Space d → ℂ)
    {C_disc : ℝ} (hC : 0 < C_disc)
    (hDisc : ∀ (Pset : Finset (Param d)), IsParamSeparated 1 Pset →
      (∀ P ∈ Pset, 1 ≤ P.2) →
      ∀ (c : Param d → ℂ),
        (eLpNorm (fun x => ∑ P ∈ Pset, c P * K P x) (ENNReal.ofReal p) volume) ^ p ≤
          ENNReal.ofReal (C_disc * ∑ P ∈ Pset, P.2 ^ (d - 1) * ‖c P‖ ^ p))
    (K₁ : Param d → Space d → ℂ)
    (hK₁_eq : ∀ (y : Space d) (r : ℝ), 1 ≤ r → ∀ x : Space d, K₁ (y, r) x = K (y, r) x)
    (h₀ : Space d × ℝ → ℂ)
    (S_N : Finset ((Fin d → ℤ) × ℕ))
    (hSN_r : ∀ q ∈ S_N, 1 ≤ q.2)
    (G : Space d → ℝ → Space d → ℂ)
    (hG_def : ∀ u v x, G u v x =
      ∑ q ∈ S_N, h₀ (intVec d q.1 + u, (q.2 : ℝ) + v) * K₁ (intVec d q.1 + u, (q.2 : ℝ) + v) x)
    (h1_sm : StronglyMeasurable (fun q : (Space d × ℝ) × Space d => G q.2 q.1.2 q.1.1))
    {v : ℝ} (hv : v ∈ Ico (0 : ℝ) 1) (u : Space d) :
    ∫⁻ x : Space d, ‖G u v x‖ₑ ^ p ≤
      ENNReal.ofReal C_disc *
        ∑ q ∈ S_N, ENNReal.ofReal (((q.2 : ℝ) + v) ^ (d - 1)) *
          (ENNReal.ofReal ‖h₀ (intVec d q.1 + u, (q.2 : ℝ) + v)‖) ^ p := by
  classical
  have hp0 : 0 < p := by linarith
  have hp0_e : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  have hp_top_e : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  let ι : (Fin d → ℤ) × ℕ → Param d := fun q => (intVec d q.1 + u, (q.2 : ℝ) + v)
  let Pset : Finset (Param d) := S_N.image ι
  have hSep : IsParamSeparated 1 Pset := lattice_param_separated u v S_N
  have hP_r : ∀ P ∈ Pset, 1 ≤ P.2 := by
    intro P hP
    rcases Finset.mem_image.mp hP with ⟨q, hq, rfl⟩
    have hn' : (1 : ℝ) ≤ (q.2 : ℝ) := by exact_mod_cast hSN_r q hq
    linarith [hv.1]
  have hG_eq_Pset : (fun x : Space d => G u v x) = fun x => ∑ P ∈ Pset, h₀ P * K P x := by
    funext x
    rw [hG_def]
    rw [Finset.sum_congr rfl fun q hq => by
      have hn' : (1 : ℝ) ≤ (q.2 : ℝ) := by exact_mod_cast hSN_r q hq
      rw [hK₁_eq (intVec d q.1 + u) ((q.2 : ℝ) + v) (by linarith [hv.1]) x]]
    exact (Finset.sum_image (f := fun P : Param d => h₀ P * K P x) (g := ι)
      (fun a _ b _ hab => lattice_param_injective u v hab)).symm
  have hmap_x : Continuous (fun x : Space d => ((x, v), u)) :=
    (continuous_id.prodMk (continuous_const : Continuous fun _ : Space d => v)).prodMk
      (continuous_const : Continuous fun _ : Space d => u)
  have hG_x_sm : StronglyMeasurable (fun x : Space d => G u v x) :=
    h1_sm.comp_measurable hmap_x.measurable
  have hlhs : ∫⁻ x : Space d, ‖G u v x‖ₑ ^ p =
      (eLpNorm (fun x => ∑ P ∈ Pset, h₀ P * K P x) (ENNReal.ofReal p) volume) ^ p := by
    rw [← hG_eq_Pset, eLpNorm_eq_eLpNorm' hp0_e hp_top_e hG_x_sm.aestronglyMeasurable,
        ENNReal.toReal_ofReal hp0.le]
    change ∫⁻ x : Space d, ‖G u v x‖ₑ ^ p = ((∫⁻ x : Space d, ‖G u v x‖ₑ ^ p) ^ (1 / p)) ^ p
    rw [one_div, ENNReal.rpow_inv_rpow hp0.ne']
  rw [hlhs]
  refine le_trans (hDisc Pset hSep hP_r h₀) (le_of_eq ?_)
  rw [ENNReal.ofReal_mul hC.le,
      ENNReal.ofReal_sum_of_nonneg (s := Pset) (f := fun P : Param d => P.2 ^ (d - 1) * ‖h₀ P‖ ^ p)
        (fun P hP =>
          mul_nonneg (pow_nonneg (by linarith [hP_r P hP]) _) (Real.rpow_nonneg (norm_nonneg _) _))]
  congr 1
  dsimp only [Pset]
  rw [Finset.sum_image (f := fun P : Param d => ENNReal.ofReal (P.2 ^ (d - 1) * ‖h₀ P‖ ^ p))
    (g := ι) (fun a _ b _ hab => lattice_param_injective u v hab)]
  refine Finset.sum_congr rfl fun q hq => ?_
  have hn' : (1 : ℝ) ≤ (q.2 : ℝ) := by exact_mod_cast hSN_r q hq
  rw [ENNReal.ofReal_mul (pow_nonneg (by linarith [hv.1]) _),
      ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]

private lemma cont_Ici_one_of_discrete {d : ℕ} {p : ℝ} (hp1 : 1 < p)
    (K : Param d → Space d → ℂ)
    {C_disc : ℝ} (hC : 0 < C_disc)
    (hDisc : ∀ (Pset : Finset (Param d)), IsParamSeparated 1 Pset →
      (∀ P ∈ Pset, 1 ≤ P.2) →
      ∀ (c : Param d → ℂ),
        (eLpNorm (fun x => ∑ P ∈ Pset, c P * K P x) (ENNReal.ofReal p) volume) ^ p ≤
          ENNReal.ofReal (C_disc * ∑ P ∈ Pset, P.2 ^ (d - 1) * ‖c P‖ ^ p))
    (hK_cont : ContinuousOn (fun z : Param d × Space d => K z.1 z.2)
      {z : Param d × Space d | 1 ≤ z.1.2})
    (h : Space d × ℝ → ℂ)
    (hh_meas : AEStronglyMeasurable h (volume.prod volume))
    (hh_supp : ∃ M R₁ R₂ : ℝ, 0 < R₁ ∧ R₁ < R₂ ∧ (∀ z, ‖h z‖ ≤ M) ∧
      (∀ y r, h (y, r) ≠ 0 → ‖y‖ ≤ R₂ ∧ r ∈ Icc R₁ R₂)) :
    eLpNorm (fun x : Space d => ∫ r in Ici (1 : ℝ), ∫ y : Space d, h (y, r) * K (y, r) x)
      (ENNReal.ofReal p) volume ≤
    ENNReal.ofReal (C_disc ^ (1 / p)) *
      (∫⁻ r in Ici (1 : ℝ), ENNReal.ofReal (r ^ (d - 1)) *
        ∫⁻ y : Space d, (ENNReal.ofReal ‖h (y, r)‖) ^ p) ^ (1 / p) := by
  classical
  have hp0 : 0 < p := by linarith
  have hp0_e : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  have hp_top_e : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  rcases hh_supp with ⟨M, R₁, R₂, hR₁_pos, hR₁₂, hM, hsupp⟩
  let M₀ : ℝ := max M 0
  have hM₀_nn : 0 ≤ M₀ := le_max_right M 0
  let K₁ : Param d → Space d → ℂ := fun P x => K (P.1, max 1 P.2) x
  have hK₁_cont : Continuous (fun z : Param d × Space d => K₁ z.1 z.2) := by
    have hmap : Continuous (fun z : Param d × Space d => ((z.1.1, max 1 z.1.2), z.2)) :=
      ((continuous_fst.comp continuous_fst).prodMk
        ((continuous_const : Continuous fun _ : Param d × Space d => (1 : ℝ)).max
          (continuous_snd.comp continuous_fst))).prodMk continuous_snd
    exact hK_cont.comp_continuous hmap fun z => le_max_left (1 : ℝ) z.1.2
  have hK₁_eq : ∀ (y : Space d) (r : ℝ), 1 ≤ r → ∀ x : Space d, K₁ (y, r) x = K (y, r) x := by
    intro y r hr x
    simp [K₁, max_eq_right hr]
  let h' : Space d × ℝ → ℂ := hh_meas.mk h
  have hh'_sm : StronglyMeasurable h' := hh_meas.stronglyMeasurable_mk
  have hh'_ae : h =ᵐ[volume.prod volume] h' := hh_meas.ae_eq_mk
  let E_supp : Set (Space d × ℝ) :=
    {z : Space d × ℝ | ‖z.1‖ ≤ R₂ ∧ z.2 ∈ Icc R₁ R₂ ∧ ‖h' z‖ ≤ M}
  have hE_meas : MeasurableSet E_supp :=
    (measurableSet_Iic.preimage (continuous_norm.comp continuous_fst).measurable).inter
      ((measurableSet_Icc.preimage continuous_snd.measurable).inter
        (measurableSet_Iic.preimage (continuous_norm.measurable.comp hh'_sm.measurable)))
  let h₀ : Space d × ℝ → ℂ := E_supp.indicator h'
  have hh₀_sm : StronglyMeasurable h₀ := hh'_sm.indicator hE_meas
  have hh₀_ae : h =ᵐ[volume.prod volume] h₀ := by
    filter_upwards [hh'_ae] with z hz
    by_cases hz0 : h z = 0
    · have h'0 : h' z = 0 := by rw [← hz, hz0]
      simp [h₀, Set.indicator_apply, hz0, h'0]
    · have hs := hsupp z.1 z.2 hz0
      have hmem : z ∈ E_supp := ⟨hs.1, hs.2, by rw [← hz]; exact hM z⟩
      simp [h₀, Set.indicator_apply, hmem, hz]
  have hh₀_bound : ∀ z : Space d × ℝ, ‖h₀ z‖ ≤ M₀ := fun z => by
    simp only [h₀, Set.indicator_apply]
    split_ifs with hz
    · exact le_trans hz.2.2 (le_max_left M 0)
    · rw [norm_zero]; exact hM₀_nn
  have hh₀_supp : ∀ y r, h₀ (y, r) ≠ 0 → ‖y‖ ≤ R₂ ∧ r ∈ Icc R₁ R₂ := by
    intro y r hne
    have hmem : (y, r) ∈ E_supp := by
      by_contra hnot
      exact hne (by simp [h₀, Set.indicator_apply, hnot])
    exact ⟨hmem.1, hmem.2.1⟩
  have hae_r_y : ∀ᵐ r ∂volume, ∀ᵐ y ∂volume, h (y, r) = h₀ (y, r) := ae_prod_swap_eq hh₀_ae
  let N : ℕ := ⌈R₂⌉₊ + 1
  let M_N : Finset (Fin d → ℤ) := Fintype.piFinset fun _ : Fin d => Finset.Icc (-(N : ℤ)) (N : ℤ)
  let S_N : Finset ((Fin d → ℤ) × ℕ) := M_N ×ˢ Finset.Icc 1 N
  let A_N : Set (Space d) := ⋃ m ∈ M_N, unitCube d m
  let I_N : Set ℝ := ⋃ n ∈ Finset.Icc 1 N, Ico (n : ℝ) ((n : ℝ) + 1)
  have hI_sub : I_N ⊆ Ici (1 : ℝ) := by
    intro r hr
    simp only [I_N, Set.mem_iUnion, exists_prop, Finset.mem_Icc, Set.mem_Ico] at hr
    rcases hr with ⟨n, ⟨hn1, _⟩, hr1, _⟩
    have hn1' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    exact le_trans hn1' hr1
  let G : Space d → ℝ → Space d → ℂ := fun u v x =>
    ∑ p ∈ S_N, h₀ (intVec d p.1 + u, (p.2 : ℝ) + v) * K₁ (intVec d p.1 + u, (p.2 : ℝ) + v) x
  have hrepr : ∀ x : Space d,
      (∫ r in Ici (1 : ℝ), ∫ y : Space d, h (y, r) * K (y, r) x) =
        ∫ v in Ico (0 : ℝ) 1, ∫ u in unitCube d 0, G u v x := by
    intro x
    have h1 : (∫ r in Ici (1 : ℝ), ∫ y : Space d, h (y, r) * K (y, r) x) =
        ∫ r in Ici (1 : ℝ), ∫ y : Space d, h₀ (y, r) * K₁ (y, r) x := by
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_of_ae hae_r_y, ae_restrict_mem measurableSet_Ici] with r hr_y hr1
      refine integral_congr_ae ?_
      filter_upwards [hr_y] with y hy
      rw [hy, hK₁_eq y r hr1 x]
    rw [h1]
    exact cont_Ici_one_lattice_repr K₁ hK₁_cont h₀ hh₀_sm hM₀_nn hR₁_pos hR₁₂ hh₀_bound hh₀_supp x
  have hfun_eq : (fun x : Space d => ∫ r in Ici (1 : ℝ), ∫ y : Space d, h (y, r) * K (y, r) x) =
      fun x : Space d => ∫ v in Ico (0 : ℝ) 1, ∫ u in unitCube d 0, G u v x := funext hrepr
  rw [hfun_eq]
  have h1_sm : StronglyMeasurable (fun q : (Space d × ℝ) × Space d => G q.2 q.1.2 q.1.1) := by
    refine stronglyMeasurable_finset_sum S_N fun p _ => ?_
    have harg : Continuous (fun q : (Space d × ℝ) × Space d =>
        (intVec d p.1 + q.2, (p.2 : ℝ) + q.1.2)) :=
      (continuous_const.add continuous_snd).prodMk
        (continuous_const.add (continuous_snd.comp continuous_fst))
    exact (hh₀_sm.comp_measurable harg.measurable).mul
      (hK₁_cont.comp (harg.prodMk (continuous_fst.comp continuous_fst))).stronglyMeasurable
  have houter_sm : StronglyMeasurable
      (fun x : Space d => ∫ v in Ico (0 : ℝ) 1, ∫ u in unitCube d 0, G u v x) :=
    h1_sm.integral_prod_right'.integral_prod_right'
  have hdisc_uv : ∀ v ∈ Ico (0 : ℝ) 1, ∀ u : Space d,
      ∫⁻ x : Space d, ‖G u v x‖ₑ ^ p ≤
        ENNReal.ofReal C_disc *
          ∑ p_idx ∈ S_N, ENNReal.ofReal (((p_idx.2 : ℝ) + v) ^ (d - 1)) *
            (ENNReal.ofReal ‖h₀ (intVec d p_idx.1 + u, (p_idx.2 : ℝ) + v)‖) ^ p :=
    fun v hv u => cont_Ici_one_disc_uv hp1 K hC hDisc K₁ hK₁_eq h₀ S_N
      (fun q hq => (Finset.mem_Icc.mp (Finset.mem_product.mp hq).2).1)
      G (fun _ _ _ => rfl) h1_sm hv u
  let F_rhs : Space d × ℝ → ℝ≥0∞ := fun z =>
    ENNReal.ofReal (z.2 ^ (d - 1)) * (ENNReal.ofReal ‖h₀ z‖) ^ p
  have hFrhs_meas : Measurable F_rhs :=
    (ENNReal.continuous_ofReal.measurable.comp (continuous_snd.pow (d - 1)).measurable).mul
      ((ENNReal.continuous_ofReal.measurable.comp
        (continuous_norm.measurable.comp hh₀_sm.measurable)).pow_const p)
  have hlint_p :
      ∫⁻ x : Space d, ‖∫ v in Ico (0 : ℝ) 1, ∫ u in unitCube d 0, G u v x‖ₑ ^ p ≤
        ENNReal.ofReal C_disc *
          ∫⁻ r in Ici (1 : ℝ), ENNReal.ofReal (r ^ (d - 1)) *
            ∫⁻ y : Space d, (ENNReal.ofReal ‖h (y, r)‖) ^ p := by
    calc ∫⁻ x : Space d, ‖∫ v in Ico (0 : ℝ) 1, ∫ u in unitCube d 0, G u v x‖ₑ ^ p
        ≤ ∫⁻ v in Ico (0 : ℝ) 1, ∫⁻ u in unitCube d 0, ∫⁻ x : Space d, ‖G u v x‖ₑ ^ p :=
          cont_Ici_one_fubini_holder hp1 G h1_sm
      _ ≤ ∫⁻ v in Ico (0 : ℝ) 1, ∫⁻ u in unitCube d 0,
            ENNReal.ofReal C_disc * ∑ q ∈ S_N, F_rhs (intVec d q.1 + u, (q.2 : ℝ) + v) := by
          refine setLIntegral_mono_ae' measurableSet_Ico ?_
          filter_upwards with v hv
          exact lintegral_mono fun u => hdisc_uv v hv u
      _ = ENNReal.ofReal C_disc *
            ∫⁻ v in Ico (0 : ℝ) 1, ∫⁻ u in unitCube d 0,
              ∑ q ∈ S_N, F_rhs (intVec d q.1 + u, (q.2 : ℝ) + v) := by
          have hpull_u : ∀ v : ℝ,
              (∫⁻ u in unitCube d 0,
                ENNReal.ofReal C_disc * ∑ q ∈ S_N, F_rhs (intVec d q.1 + u, (q.2 : ℝ) + v)) =
              ENNReal.ofReal C_disc * ∫⁻ u in unitCube d 0,
                ∑ q ∈ S_N, F_rhs (intVec d q.1 + u, (q.2 : ℝ) + v) := fun v =>
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
          simp_rw [hpull_u]
          exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ = ENNReal.ofReal C_disc * ∫⁻ r in I_N, ∫⁻ y in A_N, F_rhs (y, r) := by
          congr 1
          exact lintegral_Ico_cube_sum_eq N F_rhs hFrhs_meas
      _ ≤ ENNReal.ofReal C_disc * ∫⁻ r in Ici (1 : ℝ), ∫⁻ y : Space d, F_rhs (y, r) := by
          refine mul_le_mul' le_rfl ?_
          refine le_trans (lintegral_mono_set hI_sub) ?_
          exact lintegral_mono fun r => setLIntegral_le_lintegral A_N _
      _ = ENNReal.ofReal C_disc *
            ∫⁻ r in Ici (1 : ℝ), ENNReal.ofReal (r ^ (d - 1)) *
              ∫⁻ y : Space d, (ENNReal.ofReal ‖h (y, r)‖) ^ p := by
          congr 1
          refine lintegral_congr_ae ?_
          filter_upwards [ae_restrict_of_ae hae_r_y] with r hr_y
          dsimp only [F_rhs]
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          congr 1
          refine lintegral_congr_ae ?_
          filter_upwards [hr_y] with y hy
          rw [hy]
  rw [eLpNorm_eq_eLpNorm' hp0_e hp_top_e houter_sm.aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le]
  calc eLpNorm' (fun x : Space d => ∫ v in Ico (0 : ℝ) 1, ∫ u in unitCube d 0, G u v x) p volume
      = (∫⁻ x : Space d, ‖∫ v in Ico (0 : ℝ) 1, ∫ u in unitCube d 0, G u v x‖ₑ ^ p) ^ (1 / p) := rfl
    _ ≤ (ENNReal.ofReal C_disc *
          ∫⁻ r in Ici (1 : ℝ), ENNReal.ofReal (r ^ (d - 1)) *
            ∫⁻ y : Space d, (ENNReal.ofReal ‖h (y, r)‖) ^ p) ^ (1 / p) :=
        ENNReal.rpow_le_rpow hlint_p (by positivity)
    _ = ENNReal.ofReal (C_disc ^ (1 / p)) *
          (∫⁻ r in Ici (1 : ℝ), ENNReal.ofReal (r ^ (d - 1)) *
            ∫⁻ y : Space d, (ENNReal.ofReal ‖h (y, r)‖) ^ p) ^ (1 / p) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ENNReal.ofReal_rpow_of_pos hC]

private lemma invFourierTransform_radial_continuous_and_bound {d : ℕ}
    {χ : ℝ → ℂ} (hχ_smooth : ContDiff ℝ (∞ : WithTop ℕ∞) χ)
    (hχ_cpt : HasCompactSupport χ) (hχ_supp : tsupport χ ⊆ Ioi (0 : ℝ)) :
    let K : Space d → ℂ := invFourierTransform (fun ξ : Space d => χ ‖ξ‖)
    Continuous K ∧ ∃ C_K : ℝ, 0 ≤ C_K ∧ ∀ w : Space d, ‖K w‖ ≤ C_K := by
  dsimp only
  let K : Space d → ℂ := invFourierTransform (fun ξ : Space d => χ ‖ξ‖)
  obtain ⟨a, b, ha, hab, hχ_Ioo⟩ := exists_Ioo_bounds_of_compact_subset_Ioi hχ_cpt hχ_supp
  let bound : Space d → ℝ := fun ξ => ‖χ ‖ξ‖‖
  have hbound_cont : Continuous bound := (hχ_smooth.continuous.comp continuous_norm).norm
  have hbound_supp : tsupport bound ⊆ Metric.closedBall (0 : Space d) b := by
    refine closure_minimal ?_ Metric.isClosed_closedBall
    intro ξ hξ
    have hχ_ne : χ ‖ξ‖ ≠ 0 := fun h0 => hξ (by simp [bound, h0])
    have hlt := (hχ_Ioo (subset_tsupport χ hχ_ne)).2
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hlt.le
  have hbound_cpt : HasCompactSupport bound :=
    (isCompact_closedBall (0 : Space d) b).of_isClosed_subset (isClosed_tsupport bound) hbound_supp
  have hbound_int : Integrable bound volume :=
    hbound_cont.integrable_of_hasCompactSupport hbound_cpt
  have hK_cont : Continuous K := by
    rw [continuous_iff_continuousAt]
    intro w₀
    refine continuousAt_of_dominated
      (F := fun w ξ => χ ‖ξ‖ * ePhase (inner ℝ w ξ))
      (bound := bound) ?_ ?_ hbound_int ?_
    · exact Filter.Eventually.of_forall fun w =>
        ((hχ_smooth.continuous.comp continuous_norm).mul
          (continuous_ePhase.comp
            (continuous_const.inner (continuous_id : Continuous (fun ξ : Space d => ξ))))).aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun w => ae_of_all _ fun ξ => by
        simp only [bound, norm_mul, norm_ePhase, mul_one, le_rfl]
    · exact ae_of_all _ fun ξ =>
        (continuous_const.mul
          (continuous_ePhase.comp
            ((continuous_id : Continuous (fun w : Space d => w)).inner continuous_const))).continuousAt
  refine ⟨hK_cont, ∫ ξ : Space d, bound ξ, integral_nonneg fun ξ => norm_nonneg _, fun w => ?_⟩
  calc ‖K w‖
      = ‖∫ ξ : Space d, χ ‖ξ‖ * ePhase (inner ℝ w ξ)‖ := rfl
    _ ≤ ∫ ξ : Space d, ‖χ ‖ξ‖ * ePhase (inner ℝ w ξ)‖ := norm_integral_le_integral_norm _
    _ = ∫ ξ : Space d, bound ξ := by
        congr 1; funext ξ
        simp only [bound, norm_mul, norm_ePhase, mul_one]

private lemma smoothedSphereMeasure_eq_sphere_integral {d : ℕ}
    {χ : ℝ → ℂ} (hχ_smooth : ContDiff ℝ (∞ : WithTop ℕ∞) χ)
    (hχ_cpt : HasCompactSupport χ) (hχ_supp : tsupport χ ⊆ Ioi (0 : ℝ))
    {P : Param d} (hr : 0 ≤ P.2) (x : Space d) :
    smoothedSphereMeasure χ P x =
      (P.2 ^ (d - 1)) •
        ∫ u : Metric.sphere (0 : Space d) 1,
          invFourierTransform (fun ξ : Space d => χ ‖ξ‖) (x - P.1 - P.2 • (u : Space d))
          ∂(volume : Measure (Space d)).toSphere := by
  obtain ⟨hK_cont, _⟩ := invFourierTransform_radial_continuous_and_bound hχ_smooth hχ_cpt hχ_supp
  unfold smoothedSphereMeasure sphereMeasure
  let c : NNReal := ⟨P.2 ^ (d - 1), pow_nonneg hr _⟩
  have hc : ENNReal.ofReal (P.2 ^ (d - 1)) = (c : ℝ≥0∞) :=
    ENNReal.ofReal_eq_coe_nnreal (pow_nonneg hr _)
  rw [hc]
  change ∫ z : Space d,
      invFourierTransform (fun ξ : Space d => χ ‖ξ‖) (x - P.1 - z)
      ∂(c • Measure.map (fun u : Metric.sphere (0 : Space d) 1 => P.2 • (u : Space d))
        (volume : Measure (Space d)).toSphere) = _
  rw [integral_smul_nnreal_measure, NNReal.smul_def]
  congr 1
  have hφ : Measurable (fun u : Metric.sphere (0 : Space d) 1 => P.2 • (u : Space d)) :=
    ((continuous_const_smul P.2).comp continuous_subtype_val).measurable
  have hfm : StronglyMeasurable
      (fun z : Space d => invFourierTransform (fun ξ : Space d => χ ‖ξ‖) (x - P.1 - z)) :=
    (hK_cont.comp (continuous_const.sub (continuous_id : Continuous (fun z : Space d => z)))).stronglyMeasurable
  exact integral_map_of_stronglyMeasurable hφ hfm

private lemma smoothedSphereMeasure_formula_continuous {d : ℕ}
    {χ : ℝ → ℂ} (hχ_smooth : ContDiff ℝ (∞ : WithTop ℕ∞) χ)
    (hχ_cpt : HasCompactSupport χ) (hχ_supp : tsupport χ ⊆ Ioi (0 : ℝ)) :
    Continuous (fun z : Param d × Space d =>
      (z.1.2 ^ (d - 1)) •
        ∫ u : Metric.sphere (0 : Space d) 1,
          invFourierTransform (fun ξ : Space d => χ ‖ξ‖) (z.2 - z.1.1 - z.1.2 • (u : Space d))
          ∂(volume : Measure (Space d)).toSphere) := by
  obtain ⟨hK_cont, C_K, _, hK_bound⟩ :=
    invFourierTransform_radial_continuous_and_bound hχ_smooth hχ_cpt hχ_supp
  have hpow : Continuous (fun z : Param d × Space d => z.1.2 ^ (d - 1)) :=
    (continuous_snd.comp continuous_fst).pow (d - 1)
  have hint : Continuous (fun z : Param d × Space d =>
      ∫ u : Metric.sphere (0 : Space d) 1,
        invFourierTransform (fun ξ : Space d => χ ‖ξ‖) (z.2 - z.1.1 - z.1.2 • (u : Space d))
        ∂(volume : Measure (Space d)).toSphere) := by
    rw [continuous_iff_continuousAt]
    intro z₀
    refine continuousAt_of_dominated
      (F := fun (z : Param d × Space d) (u : Metric.sphere (0 : Space d) 1) =>
        invFourierTransform (fun ξ : Space d => χ ‖ξ‖) (z.2 - z.1.1 - z.1.2 • (u : Space d)))
      (bound := fun _ => C_K) ?_ ?_ (integrable_const C_K) ?_
    · exact Filter.Eventually.of_forall fun z =>
        (hK_cont.comp ((continuous_const : Continuous fun _ : Metric.sphere (0 : Space d) 1 => z.2 - z.1.1).sub
          ((continuous_const_smul z.1.2).comp continuous_subtype_val))).aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun z => ae_of_all _ fun u => hK_bound _
    · exact ae_of_all _ fun u =>
        (hK_cont.comp ((continuous_snd.sub (continuous_fst.comp continuous_fst)).sub
          (continuous_smul.comp
            ((continuous_snd.comp continuous_fst).prodMk
              (continuous_const : Continuous fun _ : Param d × Space d => (u : Space d)))))).continuousAt
  exact continuous_smul.comp (hpow.prodMk hint)

private lemma cont_Ioo_zero_one_spheres (d : ℕ) (hd : 3 ≤ d) (p : ℝ) (hp1 : 1 < p)
    (χ : ℝ → ℂ) (hχ_smooth : ContDiff ℝ (∞ : WithTop ℕ∞) χ)
    (hχ_cpt : HasCompactSupport χ) (hχ_supp : tsupport χ ⊆ Ioi (0 : ℝ)) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (h : Space d × ℝ → ℂ),
        AEStronglyMeasurable h (volume.prod volume) →
        (∃ M R₁ R₂ : ℝ, 0 < R₁ ∧ R₁ < R₂ ∧
          (∀ z, ‖h z‖ ≤ M) ∧
          (∀ y r, h (y, r) ≠ 0 → ‖y‖ ≤ R₂ ∧ r ∈ Icc R₁ R₂)) →
        eLpNorm (fun x : Space d =>
            ∫ r in Ioo (0 : ℝ) 1, ∫ y : Space d, h (y, r) * smoothedSphereMeasure χ (y, r) x)
            (ENNReal.ofReal p) volume ≤
          ENNReal.ofReal C *
            (∫⁻ r in Ioo (0 : ℝ) 1,
              ENNReal.ofReal (r ^ (d - 1)) *
                ∫⁻ y : Space d, (ENNReal.ofReal ‖h (y, r)‖) ^ p) ^ (1 / p) := by
  have hp0 : 0 < p := by linarith
  have hp0_e : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  have hp_top_e : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  obtain ⟨a, b, ha, hab, hχ_Ioo⟩ := exists_Ioo_bounds_of_compact_subset_Ioi hχ_cpt hχ_supp
  have hχ_Ioo4 : tsupport χ ⊆ Ioo (a / 4) (4 * b) := fun ρ hρ =>
    ⟨by linarith [(hχ_Ioo hρ).1], by linarith [(hχ_Ioo hρ).2]⟩
  obtain ⟨C_K, hC_K_pos, hK_L1_all⟩ :=
    radial_phase_multiplier_L1_bound d ha hab hχ_smooth hχ_cpt hχ_Ioo4
  let K : Space d → ℂ := invFourierTransform (fun ξ : Space d => χ ‖ξ‖)
  have hK_L1 : ∫⁻ x : Space d, ENNReal.ofReal ‖K x‖ ≤ ENNReal.ofReal C_K := by
    have h0 := hK_L1_all 0
    have hfun : (fun ξ : Space d => χ ‖ξ‖ * ePhase (((0 : ℤ) : ℝ) * ‖ξ‖ / (4 * b))) =
        fun ξ => χ ‖ξ‖ := by
      funext ξ; simp [ePhase_zero]
    have hnum : C_K * (1 + |((0 : ℤ) : ℝ)|) ^ ((d : ℝ) + 1) = C_K := by simp
    rwa [hfun, hnum] at h0
  obtain ⟨hK_cont, _⟩ := invFourierTransform_radial_continuous_and_bound hχ_smooth hχ_cpt hχ_supp
  let sVol_e : ℝ≥0∞ := (volume : Measure (Space d)).toSphere Set.univ
  have hsVol_ne_top : sVol_e ≠ ⊤ := measure_ne_top _ _
  let sVol : ℝ := sVol_e.toReal
  have hsVol_nn : 0 ≤ sVol := ENNReal.toReal_nonneg
  let C : ℝ := (sVol + 1) * C_K
  have hC_pos : 0 < C := mul_pos (by linarith) hC_K_pos
  refine ⟨C, hC_pos, ?_⟩
  intro h hh_meas _
  let h₀ : Space d × ℝ → ℂ := hh_meas.mk h
  have hh₀_sm : StronglyMeasurable h₀ := hh_meas.stronglyMeasurable_mk
  have hae_r_y : ∀ᵐ r ∂volume, ∀ᵐ y ∂volume, h (y, r) = h₀ (y, r) :=
    ae_prod_swap_eq hh_meas.ae_eq_mk
  let K_r : ℝ → Space d → ℂ := fun r w =>
    (r ^ (d - 1)) •
      ∫ u : Metric.sphere (0 : Space d) 1, K (w - r • (u : Space d))
        ∂(volume : Measure (Space d)).toSphere
  have hKr_cont : Continuous (fun q : ℝ × Space d => K_r q.1 q.2) := by
    have hmap : Continuous (fun q : ℝ × Space d => (((0 : Space d), q.1), q.2)) :=
      (continuous_const.prodMk continuous_fst).prodMk continuous_snd
    have heq : (fun q : ℝ × Space d => K_r q.1 q.2) =
        fun q => (q.1 ^ (d - 1)) •
          ∫ u : Metric.sphere (0 : Space d) 1,
            invFourierTransform (fun ξ : Space d => χ ‖ξ‖)
              (q.2 - (0 : Space d) - q.1 • (u : Space d))
            ∂(volume : Measure (Space d)).toSphere := by
      funext q; simp only [K_r, K, sub_zero]
    rw [heq]
    exact (smoothedSphereMeasure_formula_continuous hχ_smooth hχ_cpt hχ_supp).comp hmap
  have hKr_L1 : ∀ r : ℝ, 0 < r →
      ∫⁻ w : Space d, ENNReal.ofReal ‖K_r r w‖ ≤ ENNReal.ofReal (r ^ (d - 1) * C) := by
    intro r hr
    have hK_enorm : Measurable (fun q : Space d × Metric.sphere (0 : Space d) 1 =>
        ‖K (q.1 - r • (q.2 : Space d))‖ₑ) := by
      have heq : (fun q : Space d × Metric.sphere (0 : Space d) 1 =>
          ‖K (q.1 - r • (q.2 : Space d))‖ₑ) =
          fun q => ENNReal.ofReal ‖K (q.1 - r • (q.2 : Space d))‖ := by
        funext q; exact (ofReal_norm_eq_enorm' _).symm
      rw [heq]
      have hc : Continuous (fun q : Space d × Metric.sphere (0 : Space d) 1 =>
          q.1 - r • (q.2 : Space d)) :=
        continuous_fst.sub ((continuous_const_smul r).comp (continuous_subtype_val.comp continuous_snd))
      exact ENNReal.continuous_ofReal.measurable.comp
        (continuous_norm.measurable.comp (hK_cont.comp hc).measurable)
    have hpt : ∀ w : Space d, ENNReal.ofReal ‖K_r r w‖ ≤
        ENNReal.ofReal (r ^ (d - 1)) *
          ∫⁻ u : Metric.sphere (0 : Space d) 1, ‖K (w - r • (u : Space d))‖ₑ
            ∂(volume : Measure (Space d)).toSphere := by
      intro w
      dsimp only [K_r]
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hr.le _),
          ENNReal.ofReal_mul (pow_nonneg hr.le _), ofReal_norm_eq_enorm']
      exact mul_le_mul' le_rfl (enorm_integral_le_lintegral_enorm' _)
    calc ∫⁻ w : Space d, ENNReal.ofReal ‖K_r r w‖
        ≤ ∫⁻ w : Space d, ENNReal.ofReal (r ^ (d - 1)) *
            ∫⁻ u : Metric.sphere (0 : Space d) 1, ‖K (w - r • (u : Space d))‖ₑ
              ∂(volume : Measure (Space d)).toSphere := lintegral_mono hpt
      _ = ENNReal.ofReal (r ^ (d - 1)) *
            ∫⁻ w : Space d, ∫⁻ u : Metric.sphere (0 : Space d) 1, ‖K (w - r • (u : Space d))‖ₑ
              ∂(volume : Measure (Space d)).toSphere :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ = ENNReal.ofReal (r ^ (d - 1)) *
            ∫⁻ u : Metric.sphere (0 : Space d) 1, (∫⁻ w : Space d, ‖K (w - r • (u : Space d))‖ₑ)
              ∂(volume : Measure (Space d)).toSphere := by
          rw [lintegral_lintegral_swap hK_enorm.aemeasurable]
      _ ≤ ENNReal.ofReal (r ^ (d - 1)) *
            ∫⁻ _ : Metric.sphere (0 : Space d) 1, ENNReal.ofReal C_K
              ∂(volume : Measure (Space d)).toSphere := by
          refine mul_le_mul' le_rfl (lintegral_mono fun u => ?_)
          have heq : (fun w : Space d => ‖K (w - r • (u : Space d))‖ₑ) =
              fun w => ‖K (-(r • (u : Space d)) + w)‖ₑ := by
            funext w; rw [sub_eq_neg_add]
          rw [heq, lintegral_add_left_eq_self (fun w => ‖K w‖ₑ) (-(r • (u : Space d)))]
          simp_rw [← ofReal_norm_eq_enorm']
          exact hK_L1
      _ = ENNReal.ofReal (r ^ (d - 1)) * (ENNReal.ofReal C_K * sVol_e) := by
          rw [lintegral_const]
      _ ≤ ENNReal.ofReal (r ^ (d - 1) * C) := by
          have hsVol_le : sVol_e ≤ ENNReal.ofReal (sVol + 1) := by
            rw [← ENNReal.ofReal_toReal hsVol_ne_top]
            exact ENNReal.ofReal_le_ofReal (by linarith)
          rw [ENNReal.ofReal_mul (pow_nonneg hr.le _),
              ENNReal.ofReal_mul (by linarith : (0 : ℝ) ≤ sVol + 1), mul_comm (ENNReal.ofReal C_K)]
          exact mul_le_mul' le_rfl (mul_le_mul' hsVol_le le_rfl)
  let F : Space d × ℝ → ℂ := fun q => ∫ y : Space d, K_r q.2 (q.1 - y) * h₀ (y, q.2)
  have hF_sm : StronglyMeasurable F := by
    have hmap1 : Continuous (fun w : (Space d × ℝ) × Space d => (w.1.2, w.1.1 - w.2)) :=
      (continuous_snd.comp continuous_fst).prodMk ((continuous_fst.comp continuous_fst).sub continuous_snd)
    have hmap2 : Continuous (fun w : (Space d × ℝ) × Space d => (w.2, w.1.2)) :=
      continuous_snd.prodMk (continuous_snd.comp continuous_fst)
    have hjoint : StronglyMeasurable (fun w : (Space d × ℝ) × Space d =>
        K_r w.1.2 (w.1.1 - w.2) * h₀ (w.2, w.1.2)) :=
      (hKr_cont.comp hmap1).stronglyMeasurable.mul (hh₀_sm.comp_measurable hmap2.measurable)
    exact hjoint.integral_prod_right'
  have hfun_eq :
      (fun x : Space d =>
        ∫ r in Ioo (0 : ℝ) 1, ∫ y : Space d, h (y, r) * smoothedSphereMeasure χ (y, r) x) =
      fun x : Space d => ∫ r in Ioo (0 : ℝ) 1, F (x, r) := by
    funext x
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae hae_r_y, ae_restrict_mem measurableSet_Ioo] with r hr_y hr
    refine integral_congr_ae ?_
    filter_upwards [hr_y] with y hy
    rw [hy, mul_comm, smoothedSphereMeasure_eq_sphere_integral hχ_smooth hχ_cpt hχ_supp hr.1.le x]
  rw [hfun_eq]
  have houter_sm : StronglyMeasurable (fun x : Space d => ∫ r in Ioo (0 : ℝ) 1, F (x, r)) :=
    hF_sm.integral_prod_right'
  have hF_enorm : Measurable (fun q : Space d × ℝ => ‖F q‖ₑ) := by
    have heq : (fun q : Space d × ℝ => ‖F q‖ₑ) = fun q => ENNReal.ofReal ‖F q‖ := by
      funext q; exact (ofReal_norm_eq_enorm' _).symm
    rw [heq]
    exact ENNReal.continuous_ofReal.measurable.comp (continuous_norm.measurable.comp hF_sm.measurable)
  have hvol_Ioo : (volume.restrict (Ioo (0 : ℝ) 1)) Set.univ ≤ 1 := by
    rw [Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one]
  have hpt_x : ∀ x : Space d,
      ‖∫ r in Ioo (0 : ℝ) 1, F (x, r)‖ₑ ^ p ≤ ∫⁻ r in Ioo (0 : ℝ) 1, ‖F (x, r)‖ₑ ^ p := by
    intro x
    have hm_r : Measurable (fun r : ℝ => ‖F (x, r)‖ₑ) :=
      hF_enorm.comp (continuous_const.prodMk continuous_id).measurable
    calc ‖∫ r in Ioo (0 : ℝ) 1, F (x, r)‖ₑ ^ p
        ≤ (∫⁻ r in Ioo (0 : ℝ) 1, ‖F (x, r)‖ₑ) ^ p :=
          ENNReal.rpow_le_rpow (enorm_integral_le_lintegral_enorm' _) hp0.le
      _ ≤ ∫⁻ r in Ioo (0 : ℝ) 1, ‖F (x, r)‖ₑ ^ p :=
          lintegral_rpow_le_of_measure_le_one hvol_Ioo hp1 hm_r.aemeasurable
  have hslice_r : ∀ r ∈ Ioo (0 : ℝ) 1,
      ∫⁻ x : Space d, ‖F (x, r)‖ₑ ^ p ≤
        ENNReal.ofReal (C ^ p) *
          (ENNReal.ofReal (r ^ (d - 1)) * ∫⁻ y : Space d, (ENNReal.ofReal ‖h₀ (y, r)‖) ^ p) := by
    intro r hr
    have hFr_sm : StronglyMeasurable (fun x : Space d => F (x, r)) :=
      hF_sm.comp_measurable (continuous_id.prodMk continuous_const).measurable
    have hKrr_sm : StronglyMeasurable (K_r r) :=
      (hKr_cont.comp (continuous_const.prodMk continuous_id)).stronglyMeasurable
    have hhr_sm : StronglyMeasurable (fun y : Space d => h₀ (y, r)) :=
      hh₀_sm.comp_measurable (continuous_id.prodMk continuous_const).measurable
    have hY := young_conv_eLpNorm_le hp1 hKrr_sm.aestronglyMeasurable hhr_sm.aestronglyMeasurable
    have hF_lp : ∫⁻ x : Space d, ‖F (x, r)‖ₑ ^ p =
        (eLpNorm (fun x : Space d => F (x, r)) (ENNReal.ofReal p) volume) ^ p := by
      rw [eLpNorm_eq_eLpNorm' hp0_e hp_top_e hFr_sm.aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le]
      change ∫⁻ x : Space d, ‖F (x, r)‖ₑ ^ p = ((∫⁻ x : Space d, ‖F (x, r)‖ₑ ^ p) ^ (1 / p)) ^ p
      rw [one_div, ENNReal.rpow_inv_rpow hp0.ne']
    have hh_lp : (eLpNorm (fun y : Space d => h₀ (y, r)) (ENNReal.ofReal p) volume) ^ p =
        ∫⁻ y : Space d, (ENNReal.ofReal ‖h₀ (y, r)‖) ^ p := by
      rw [eLpNorm_eq_eLpNorm' hp0_e hp_top_e hhr_sm.aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le]
      change ((∫⁻ y : Space d, ‖h₀ (y, r)‖ₑ ^ p) ^ (1 / p)) ^ p = _
      rw [one_div, ENNReal.rpow_inv_rpow hp0.ne']
      simp_rw [ofReal_norm_eq_enorm']
    have hr_pow_pos : 0 < r ^ (d - 1) := pow_pos hr.1 (d - 1)
    have hr_pow_le1 : r ^ (d - 1) ≤ 1 := pow_le_one₀ hr.1.le hr.2.le
    have hpow_le : (r ^ (d - 1) * C) ^ p ≤ C ^ p * r ^ (d - 1) := by
      have h1 : (r ^ (d - 1)) ^ p ≤ r ^ (d - 1) :=
        calc (r ^ (d - 1)) ^ p
            ≤ (r ^ (d - 1)) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hr_pow_pos hr_pow_le1 hp1.le
          _ = r ^ (d - 1) := Real.rpow_one _
      rw [Real.mul_rpow hr_pow_pos.le hC_pos.le, mul_comm]
      exact mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hC_pos.le _)
    calc ∫⁻ x : Space d, ‖F (x, r)‖ₑ ^ p
        = (eLpNorm (fun x : Space d => F (x, r)) (ENNReal.ofReal p) volume) ^ p := hF_lp
      _ ≤ ((∫⁻ w : Space d, ENNReal.ofReal ‖K_r r w‖) *
            eLpNorm (fun y : Space d => h₀ (y, r)) (ENNReal.ofReal p) volume) ^ p :=
          ENNReal.rpow_le_rpow hY hp0.le
      _ = (∫⁻ w : Space d, ENNReal.ofReal ‖K_r r w‖) ^ p *
            (eLpNorm (fun y : Space d => h₀ (y, r)) (ENNReal.ofReal p) volume) ^ p :=
          ENNReal.mul_rpow_of_nonneg _ _ hp0.le
      _ ≤ (ENNReal.ofReal (r ^ (d - 1) * C)) ^ p *
            ∫⁻ y : Space d, (ENNReal.ofReal ‖h₀ (y, r)‖) ^ p := by
          rw [hh_lp]
          exact mul_le_mul' (ENNReal.rpow_le_rpow (hKr_L1 r hr.1) hp0.le) le_rfl
      _ = ENNReal.ofReal ((r ^ (d - 1) * C) ^ p) *
            ∫⁻ y : Space d, (ENNReal.ofReal ‖h₀ (y, r)‖) ^ p := by
          rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hr_pow_pos.le hC_pos.le) hp0.le]
      _ ≤ ENNReal.ofReal (C ^ p * r ^ (d - 1)) *
            ∫⁻ y : Space d, (ENNReal.ofReal ‖h₀ (y, r)‖) ^ p :=
          mul_le_mul' (ENNReal.ofReal_le_ofReal hpow_le) le_rfl
      _ = ENNReal.ofReal (C ^ p) *
            (ENNReal.ofReal (r ^ (d - 1)) * ∫⁻ y : Space d, (ENNReal.ofReal ‖h₀ (y, r)‖) ^ p) := by
          rw [ENNReal.ofReal_mul (Real.rpow_nonneg hC_pos.le _), mul_assoc]
  have hlint_p :
      ∫⁻ x : Space d, ‖∫ r in Ioo (0 : ℝ) 1, F (x, r)‖ₑ ^ p ≤
        ENNReal.ofReal (C ^ p) *
          ∫⁻ r in Ioo (0 : ℝ) 1,
            ENNReal.ofReal (r ^ (d - 1)) *
              ∫⁻ y : Space d, (ENNReal.ofReal ‖h (y, r)‖) ^ p := by
    calc ∫⁻ x : Space d, ‖∫ r in Ioo (0 : ℝ) 1, F (x, r)‖ₑ ^ p
        ≤ ∫⁻ x : Space d, ∫⁻ r in Ioo (0 : ℝ) 1, ‖F (x, r)‖ₑ ^ p := lintegral_mono hpt_x
      _ = ∫⁻ r in Ioo (0 : ℝ) 1, ∫⁻ x : Space d, ‖F (x, r)‖ₑ ^ p :=
          lintegral_lintegral_swap (hF_enorm.pow_const p).aemeasurable
      _ ≤ ∫⁻ r in Ioo (0 : ℝ) 1,
            ENNReal.ofReal (C ^ p) *
              (ENNReal.ofReal (r ^ (d - 1)) * ∫⁻ y : Space d, (ENNReal.ofReal ‖h₀ (y, r)‖) ^ p) := by
          refine setLIntegral_mono_ae' measurableSet_Ioo ?_
          filter_upwards with r hr
          exact hslice_r r hr
      _ = ENNReal.ofReal (C ^ p) *
            ∫⁻ r in Ioo (0 : ℝ) 1,
              ENNReal.ofReal (r ^ (d - 1)) * ∫⁻ y : Space d, (ENNReal.ofReal ‖h₀ (y, r)‖) ^ p :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ = ENNReal.ofReal (C ^ p) *
            ∫⁻ r in Ioo (0 : ℝ) 1,
              ENNReal.ofReal (r ^ (d - 1)) * ∫⁻ y : Space d, (ENNReal.ofReal ‖h (y, r)‖) ^ p := by
          congr 1
          refine lintegral_congr_ae ?_
          filter_upwards [ae_restrict_of_ae hae_r_y] with r hr_y
          congr 1
          refine lintegral_congr_ae ?_
          filter_upwards [hr_y] with y hy
          rw [hy]
  rw [eLpNorm_eq_eLpNorm' hp0_e hp_top_e houter_sm.aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le]
  calc eLpNorm' (fun x : Space d => ∫ r in Ioo (0 : ℝ) 1, F (x, r)) p volume
      = (∫⁻ x : Space d, ‖∫ r in Ioo (0 : ℝ) 1, F (x, r)‖ₑ ^ p) ^ (1 / p) := rfl
    _ ≤ (ENNReal.ofReal (C ^ p) *
          ∫⁻ r in Ioo (0 : ℝ) 1,
            ENNReal.ofReal (r ^ (d - 1)) *
              ∫⁻ y : Space d, (ENNReal.ofReal ‖h (y, r)‖) ^ p) ^ (1 / p) :=
        ENNReal.rpow_le_rpow hlint_p (by positivity)
    _ = ENNReal.ofReal C *
          (∫⁻ r in Ioo (0 : ℝ) 1,
            ENNReal.ofReal (r ^ (d - 1)) *
              ∫⁻ y : Space d, (ENNReal.ofReal ‖h (y, r)‖) ^ p) ^ (1 / p) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
            ← ENNReal.ofReal_rpow_of_pos hC_pos, one_div, ENNReal.rpow_rpow_inv hp0.ne']

private lemma smoothedSphereMeasure_continuousOn {d : ℕ}
    {χ : ℝ → ℂ} (hχ_smooth : ContDiff ℝ (∞ : WithTop ℕ∞) χ)
    (hχ_cpt : HasCompactSupport χ) (hχ_supp : tsupport χ ⊆ Ioi (0 : ℝ)) :
    ContinuousOn (fun z : Param d × Space d => smoothedSphereMeasure χ z.1 z.2)
      {z : Param d × Space d | 1 ≤ z.1.2} := by
  refine (smoothedSphereMeasure_formula_continuous hχ_smooth hχ_cpt hχ_supp).continuousOn.congr ?_
  intro z hz
  exact smoothedSphereMeasure_eq_sphere_integral hχ_smooth hχ_cpt hχ_supp
    (le_trans zero_le_one hz) z.2

private lemma halfWaveAtom_continuousOn {d : ℕ}
    {χ : ℝ → ℂ} (hχ_smooth : ContDiff ℝ (∞ : WithTop ℕ∞) χ)
    (hχ_cpt : HasCompactSupport χ) (hχ_supp : tsupport χ ⊆ Ioi (0 : ℝ)) :
    ContinuousOn (fun z : Param d × Space d => halfWaveAtom χ z.1 z.2)
      {z : Param d × Space d | 1 ≤ z.1.2} := by
  obtain ⟨a, b, ha, hab, hχ_Ioo⟩ := exists_Ioo_bounds_of_compact_subset_Ioi hχ_cpt hχ_supp
  have hχ_zero : χ 0 = 0 := by
    by_contra hne
    have hlt := (hχ_Ioo (subset_tsupport χ hne)).1
    linarith
  intro z₀ hz₀
  have hr₀ : (1 : ℝ) ≤ z₀.1.2 := hz₀
  apply ContinuousAt.continuousWithinAt
  let F : (Param d × Space d) → Space d → ℂ := fun z ξ =>
    (if ‖ξ‖ = 0 then (0 : ℂ)
     else ((z.1.2 / ‖ξ‖) ^ sDecay d : ℝ) •
       (χ ‖ξ‖ * ePhase (-(‖ξ‖ * z.1.2 + inner ℝ z.1.1 ξ)))) *
      ePhase (inner ℝ z.2 ξ)
  change ContinuousAt (fun z : Param d × Space d => ∫ ξ : Space d, F z ξ) z₀
  let M_s : ℝ := max (((z₀.1.2 / 2) / b) ^ sDecay d) (((z₀.1.2 + 1) / a) ^ sDecay d)
  have hM_s_nn : 0 ≤ M_s :=
    le_trans (Real.rpow_nonneg (div_nonneg (by linarith) (by linarith)) _) (le_max_left _ _)
  let bound : Space d → ℝ := fun ξ => M_s * ‖χ ‖ξ‖‖
  have hbound_cont : Continuous bound :=
    continuous_const.mul (hχ_smooth.continuous.comp continuous_norm).norm
  have hbound_supp : tsupport bound ⊆ Metric.closedBall (0 : Space d) b := by
    refine closure_minimal ?_ Metric.isClosed_closedBall
    intro ξ hξ
    have hχ_ne : χ ‖ξ‖ ≠ 0 := fun h0 => hξ (by simp [bound, h0])
    have hlt := (hχ_Ioo (subset_tsupport χ hχ_ne)).2
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hlt.le
  have hbound_cpt : HasCompactSupport bound :=
    (isCompact_closedBall (0 : Space d) b).of_isClosed_subset (isClosed_tsupport bound) hbound_supp
  have hbound_int : Integrable bound volume :=
    hbound_cont.integrable_of_hasCompactSupport hbound_cpt
  have hF_meas : ∀ z : Param d × Space d, AEStronglyMeasurable (F z) volume := by
    intro z
    have heq : F z = fun ξ : Space d =>
        ((((z.1.2 / ‖ξ‖) ^ sDecay d : ℝ) : ℂ) *
          (χ ‖ξ‖ * ePhase (-(‖ξ‖ * z.1.2 + inner ℝ z.1.1 ξ)))) *
          ePhase (inner ℝ z.2 ξ) := by
      funext ξ
      dsimp only [F]
      by_cases h0 : ‖ξ‖ = 0
      · simp [h0, hχ_zero]
      · simp [h0, Complex.real_smul]
    rw [heq]
    have hmeas : Measurable (fun ξ : Space d =>
        ((((z.1.2 / ‖ξ‖) ^ sDecay d : ℝ) : ℂ) *
          (χ ‖ξ‖ * ePhase (-(‖ξ‖ * z.1.2 + inner ℝ z.1.1 ξ)))) *
          ePhase (inner ℝ z.2 ξ)) :=
      ((Complex.continuous_ofReal.measurable.comp
          ((measurable_const.div continuous_norm.measurable).pow_const (sDecay d))).mul
        (((hχ_smooth.continuous.comp continuous_norm).measurable).mul
          (continuous_ePhase.comp
            ((continuous_norm.mul continuous_const).add
              (continuous_const.inner continuous_id)).neg).measurable)).mul
        (continuous_ePhase.comp (continuous_const.inner continuous_id)).measurable
    exact hmeas.aestronglyMeasurable
  let U : Set (Param d × Space d) :=
    {z : Param d × Space d | z₀.1.2 / 2 < z.1.2 ∧ z.1.2 < z₀.1.2 + 1}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const (continuous_snd.comp continuous_fst)).inter
      (isOpen_lt (continuous_snd.comp continuous_fst) continuous_const)
  have hU_mem : U ∈ nhds z₀ := hU_open.mem_nhds ⟨by linarith, by linarith⟩
  refine continuousAt_of_dominated (Filter.Eventually.of_forall hF_meas) ?_ hbound_int ?_
  · filter_upwards [hU_mem] with z hz
    refine ae_of_all _ fun ξ => ?_
    dsimp only [F, bound]
    by_cases h0 : ‖ξ‖ = 0
    · simp only [if_pos h0, zero_mul, norm_zero]
      exact mul_nonneg hM_s_nn (norm_nonneg _)
    · simp only [if_neg h0]
      by_cases hχ0 : χ ‖ξ‖ = 0
      · simp only [hχ0, zero_mul, smul_zero, norm_zero, mul_zero, le_rfl]
      · have hξ_Ioo : ‖ξ‖ ∈ Ioo a b := hχ_Ioo (subset_tsupport χ hχ0)
        have hξ_pos : 0 < ‖ξ‖ := lt_trans ha hξ_Ioo.1
        have ht_lo : (z₀.1.2 / 2) / b ≤ z.1.2 / ‖ξ‖ :=
          div_le_div₀ (by linarith [hz.1]) hz.1.le hξ_pos hξ_Ioo.2.le
        have ht_hi : z.1.2 / ‖ξ‖ ≤ (z₀.1.2 + 1) / a :=
          div_le_div₀ (by linarith) hz.2.le ha hξ_Ioo.1.le
        have hrpow_le : (z.1.2 / ‖ξ‖) ^ sDecay d ≤ M_s := by
          rcases le_total 0 (sDecay d) with hsd | hsd
          · exact le_trans
              (Real.rpow_le_rpow (div_nonneg (by linarith [hz.1]) hξ_pos.le) ht_hi hsd)
              (le_max_right _ _)
          · exact le_trans
              (Real.rpow_le_rpow_of_nonpos (div_pos (by linarith) (by linarith)) ht_lo hsd)
              (le_max_left _ _)
        have hrpow_nn : 0 ≤ (z.1.2 / ‖ξ‖) ^ sDecay d :=
          Real.rpow_nonneg (div_nonneg (by linarith [hz.1]) hξ_pos.le) _
        rw [norm_mul, norm_ePhase, mul_one, norm_smul, Real.norm_eq_abs, abs_of_nonneg hrpow_nn,
            norm_mul, norm_ePhase, mul_one]
        exact mul_le_mul_of_nonneg_right hrpow_le (norm_nonneg _)
  · refine ae_of_all _ fun ξ => ?_
    dsimp only [F]
    by_cases h0 : ‖ξ‖ = 0
    · simp only [if_pos h0, zero_mul]
      exact continuousAt_const
    · simp only [if_neg h0]
      have hdiv_ne : z₀.1.2 / ‖ξ‖ ≠ 0 := div_ne_zero (by linarith) h0
      have hrpow_at :
          ContDiffAt ℝ (∞ : WithTop ℕ∞) (fun t : ℝ => t ^ sDecay d) (z₀.1.2 / ‖ξ‖) :=
        (contDiffWithinAt_id.rpow_const_of_ne hdiv_ne).contDiffAt Filter.univ_mem
      have hdiv_cont : Continuous (fun z : Param d × Space d => z.1.2 / ‖ξ‖) :=
        (continuous_snd.comp continuous_fst).div_const ‖ξ‖
      have hrpow_cont :
          ContinuousAt (fun z : Param d × Space d => (z.1.2 / ‖ξ‖) ^ sDecay d) z₀ :=
        ContinuousAt.comp (g := fun t : ℝ => t ^ sDecay d)
          (f := fun z : Param d × Space d => z.1.2 / ‖ξ‖)
          hrpow_at.continuousAt hdiv_cont.continuousAt
      have hphase1 : ContinuousAt
          (fun z : Param d × Space d => ePhase (-(‖ξ‖ * z.1.2 + inner ℝ z.1.1 ξ))) z₀ :=
        (continuous_ePhase.comp
          ((continuous_const.mul (continuous_snd.comp continuous_fst)).add
            ((continuous_fst.comp continuous_fst).inner continuous_const)).neg).continuousAt
      have hphase2 : ContinuousAt (fun z : Param d × Space d => ePhase (inner ℝ z.2 ξ)) z₀ :=
        (continuous_ePhase.comp (continuous_snd.inner continuous_const)).continuousAt
      exact (hrpow_cont.smul (continuousAt_const.mul hphase1)).mul hphase2

private lemma smoothedSphereMeasure_Ioi_split {d : ℕ}
    {χ : ℝ → ℂ} (hχ_smooth : ContDiff ℝ (∞ : WithTop ℕ∞) χ)
    (hχ_cpt : HasCompactSupport χ) (hχ_supp : tsupport χ ⊆ Ioi (0 : ℝ))
    {h : Space d × ℝ → ℂ} (hh_meas : AEStronglyMeasurable h (volume.prod volume))
    (hh_supp : ∃ M R₁ R₂ : ℝ, 0 < R₁ ∧ R₁ < R₂ ∧ (∀ z, ‖h z‖ ≤ M) ∧
      (∀ y r, h (y, r) ≠ 0 → ‖y‖ ≤ R₂ ∧ r ∈ Icc R₁ R₂)) :
    (fun x : Space d =>
        ∫ r in Ioi (0 : ℝ), ∫ y : Space d, h (y, r) * smoothedSphereMeasure χ (y, r) x) =
      (fun x : Space d =>
        (∫ r in Ioo (0 : ℝ) 1, ∫ y : Space d, h (y, r) * smoothedSphereMeasure χ (y, r) x) +
        (∫ r in Ici (1 : ℝ), ∫ y : Space d, h (y, r) * smoothedSphereMeasure χ (y, r) x)) ∧
    AEStronglyMeasurable
      (fun x : Space d =>
        ∫ r in Ioo (0 : ℝ) 1, ∫ y : Space d, h (y, r) * smoothedSphereMeasure χ (y, r) x) volume ∧
    AEStronglyMeasurable
      (fun x : Space d =>
        ∫ r in Ici (1 : ℝ), ∫ y : Space d, h (y, r) * smoothedSphereMeasure χ (y, r) x) volume := by
  classical
  rcases hh_supp with ⟨M, R₁, R₂, hR₁_pos, hR₁₂, hM, hsupp⟩
  let M₀ : ℝ := max M 0
  obtain ⟨hK_cont, C_K, hCK_nn, hK_bound⟩ :=
    invFourierTransform_radial_continuous_and_bound hχ_smooth hχ_cpt hχ_supp
  let Kform : Param d × Space d → ℂ := fun z =>
    (z.1.2 ^ (d - 1)) •
      ∫ u : Metric.sphere (0 : Space d) 1,
        invFourierTransform (fun ξ : Space d => χ ‖ξ‖) (z.2 - z.1.1 - z.1.2 • (u : Space d))
        ∂(volume : Measure (Space d)).toSphere
  have hKform_cont : Continuous Kform :=
    smoothedSphereMeasure_formula_continuous hχ_smooth hχ_cpt hχ_supp
  let C_sph : ℝ := ∫ _ : Metric.sphere (0 : Space d) 1, C_K ∂(volume : Measure (Space d)).toSphere
  have hCsph_nn : 0 ≤ C_sph := integral_nonneg fun _ => hCK_nn
  have hKform_bound : ∀ (y x : Space d) (r : ℝ), 0 ≤ r →
      ‖Kform ((y, r), x)‖ ≤ r ^ (d - 1) * C_sph := by
    intro y x r hr
    dsimp only [Kform, C_sph]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hr _)]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hr _)
    calc ‖∫ u : Metric.sphere (0 : Space d) 1,
            invFourierTransform (fun ξ : Space d => χ ‖ξ‖) (x - y - r • (u : Space d))
            ∂(volume : Measure (Space d)).toSphere‖
        ≤ ∫ u : Metric.sphere (0 : Space d) 1,
            ‖invFourierTransform (fun ξ : Space d => χ ‖ξ‖) (x - y - r • (u : Space d))‖
            ∂(volume : Measure (Space d)).toSphere := norm_integral_le_integral_norm _
      _ ≤ ∫ _ : Metric.sphere (0 : Space d) 1, C_K
            ∂(volume : Measure (Space d)).toSphere := by
          refine integral_mono ?_ (integrable_const C_K) (fun u => hK_bound _)
          exact (integrable_const C_K).mono'
            (hK_cont.comp ((continuous_const : Continuous fun _ : Metric.sphere (0 : Space d) 1 => x - y).sub
              ((continuous_const_smul r).comp continuous_subtype_val))).norm.aestronglyMeasurable
            (ae_of_all _ fun u => by
              rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
              exact hK_bound _)
  let h' : Space d × ℝ → ℂ := hh_meas.mk h
  have hh'_sm : StronglyMeasurable h' := hh_meas.stronglyMeasurable_mk
  have hae_r_y : ∀ᵐ r ∂volume, ∀ᵐ y ∂volume, h (y, r) = h' (y, r) := by
    let S : Set (Space d × ℝ) := {p : Space d × ℝ | h p ≠ h' p}
    let N : Set (Space d × ℝ) := toMeasurable (volume.prod volume) S
    have hN_meas : MeasurableSet N := measurableSet_toMeasurable _ S
    have hSN : S ⊆ N := subset_toMeasurable _ S
    have hN_vol : (volume.prod volume) N = 0 := by
      rw [measure_toMeasurable S]
      exact ae_iff.mp hh_meas.ae_eq_mk
    let F : Space d × ℝ → ℝ≥0∞ := N.indicator (fun _ => (1 : ℝ≥0∞))
    have hF_meas : Measurable F := measurable_const.indicator hN_meas
    have hzero : ∫⁻ r : ℝ, ∫⁻ y : Space d, F (y, r) = 0 := by
      rw [← lintegral_lintegral_swap (f := fun y r => F (y, r)) hF_meas.aemeasurable]
      rw [← lintegral_prod F hF_meas.aemeasurable]
      rw [lintegral_indicator hN_meas, lintegral_const, Measure.restrict_apply_univ, hN_vol,
        mul_zero]
    have hae_r : ∀ᵐ r ∂volume, ∫⁻ y : Space d, F (y, r) = 0 :=
      (lintegral_eq_zero_iff hF_meas.lintegral_prod_left').mp hzero
    filter_upwards [hae_r] with r hr
    have hFr_meas : Measurable (fun y : Space d => F (y, r)) :=
      hF_meas.comp ((continuous_id : Continuous (fun y : Space d => y)).prodMk continuous_const).measurable
    have hae_y : ∀ᵐ y ∂volume, F (y, r) = 0 := (lintegral_eq_zero_iff hFr_meas).mp hr
    filter_upwards [hae_y] with y hy
    by_contra hne
    have h1 : F (y, r) = 1 := by simp [F, Set.indicator_apply, hSN hne]
    rw [h1] at hy
    exact one_ne_zero hy
  have hinner_sm : StronglyMeasurable
      (fun p : Space d × ℝ => ∫ y : Space d, h' (y, p.2) * Kform ((y, p.2), p.1)) := by
    have hjoint : StronglyMeasurable
        (fun p : (Space d × ℝ) × Space d => h' (p.2, p.1.2) * Kform ((p.2, p.1.2), p.1.1)) :=
      (hh'_sm.comp_measurable
          (continuous_snd.prodMk (continuous_snd.comp continuous_fst)).measurable).mul
        (hKform_cont.comp
          ((continuous_snd.prodMk (continuous_snd.comp continuous_fst)).prodMk
            (continuous_fst.comp continuous_fst))).stronglyMeasurable
    exact hjoint.integral_prod_right'
  have heq_set : ∀ (s : Set ℝ), MeasurableSet s → s ⊆ Ioi (0 : ℝ) → ∀ x : Space d,
      (∫ r in s, ∫ y : Space d, h (y, r) * smoothedSphereMeasure χ (y, r) x) =
        ∫ r in s, ∫ y : Space d, h' (y, r) * Kform ((y, r), x) := by
    intro s hs_meas hs_sub x
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae hae_r_y, ae_restrict_mem hs_meas] with r hr_y hr_mem
    have hr_pos : 0 < r := hs_sub hr_mem
    refine integral_congr_ae ?_
    filter_upwards [hr_y] with y hy
    rw [hy, smoothedSphereMeasure_eq_sphere_integral hχ_smooth hχ_cpt hχ_supp hr_pos.le x]
  have haesm_set : ∀ (s : Set ℝ), MeasurableSet s → s ⊆ Ioi (0 : ℝ) →
      AEStronglyMeasurable
        (fun x : Space d => ∫ r in s, ∫ y : Space d, h (y, r) * smoothedSphereMeasure χ (y, r) x)
        volume := by
    intro s hs_meas hs_sub
    have hfun : (fun x : Space d =>
        ∫ r in s, ∫ y : Space d, h (y, r) * smoothedSphereMeasure χ (y, r) x) =
        (fun x : Space d => ∫ r in s, ∫ y : Space d, h' (y, r) * Kform ((y, r), x)) :=
      funext (heq_set s hs_meas hs_sub)
    rw [hfun]
    have hsm : StronglyMeasurable
        (fun x : Space d => ∫ r in s, ∫ y : Space d, h' (y, r) * Kform ((y, r), x)) :=
      hinner_sm.integral_prod_right'
    exact hsm.aestronglyMeasurable
  refine ⟨?_, haesm_set (Ioo 0 1) measurableSet_Ioo Ioo_subset_Ioi_self,
    haesm_set (Ici 1) measurableSet_Ici (fun r hr => lt_of_lt_of_le zero_lt_one hr)⟩
  funext x
  let g : ℝ → ℂ := fun r => ∫ y : Space d, h (y, r) * smoothedSphereMeasure χ (y, r) x
  obtain ⟨φ_y, hφy_sm, _, hφy_supp, hφy_one⟩ :=
    exists_real_bump (c := (0 : ℝ)) (rIn := R₂) (rOut := R₂ + 1) (by linarith) (by linarith)
  let B_y : ℝ := M₀ * (R₂ ^ (d - 1) * C_sph)
  have hBy_nn : 0 ≤ B_y :=
    mul_nonneg (le_max_right M 0) (mul_nonneg (pow_nonneg (by linarith) _) hCsph_nn)
  let ψ_y : Space d → ℝ := fun y => B_y * ‖φ_y ‖y‖‖
  have hψy_nn : ∀ y : Space d, 0 ≤ ψ_y y := fun y => mul_nonneg hBy_nn (norm_nonneg _)
  have hψy_cont : Continuous ψ_y :=
    continuous_const.mul (hφy_sm.continuous.comp continuous_norm).norm
  have hψy_supp : tsupport ψ_y ⊆ Metric.closedBall (0 : Space d) (R₂ + 1) := by
    refine closure_minimal ?_ Metric.isClosed_closedBall
    intro y hy
    have hφ_ne : φ_y ‖y‖ ≠ 0 := fun h0 => hy (by simp [ψ_y, h0])
    have hmem : ‖y‖ ∈ Icc ((0 : ℝ) - (R₂ + 1)) ((0 : ℝ) + (R₂ + 1)) :=
      hφy_supp ▸ subset_tsupport φ_y hφ_ne
    rw [Metric.mem_closedBall, dist_zero_right]
    linarith [hmem.2]
  have hψy_cpt : HasCompactSupport ψ_y :=
    (isCompact_closedBall (0 : Space d) (R₂ + 1)).of_isClosed_subset
      (isClosed_tsupport ψ_y) hψy_supp
  have hψy_int : Integrable ψ_y volume := hψy_cont.integrable_of_hasCompactSupport hψy_cpt
  obtain ⟨φ_r, hφr_sm, hφr_cpt, _, hφr_one⟩ :=
    exists_real_bump (c := (R₁ + R₂) / 2) (rIn := (R₂ - R₁) / 2) (rOut := (R₂ - R₁) / 2 + 1)
      (by linarith) (by linarith)
  let B_r : ℝ := ∫ y : Space d, ψ_y y
  have hBr_nn : 0 ≤ B_r := integral_nonneg hψy_nn
  let ψ_r : ℝ → ℝ := fun r => B_r * ‖φ_r r‖
  have hψr_nn : ∀ r : ℝ, 0 ≤ ψ_r r := fun r => mul_nonneg hBr_nn (norm_nonneg _)
  have hψr_cont : Continuous ψ_r := continuous_const.mul hφr_sm.continuous.norm
  have hψr_cpt : HasCompactSupport ψ_r :=
    hφr_cpt.of_isClosed_subset (isClosed_tsupport ψ_r)
      (closure_minimal (fun r hr => subset_tsupport φ_r fun h0 => hr (by simp [ψ_r, h0]))
        (isClosed_tsupport φ_r))
  have hψr_int : Integrable ψ_r volume := hψr_cont.integrable_of_hasCompactSupport hψr_cpt
  have hg_ae : (fun r : ℝ => ∫ y : Space d, h' (y, r) * Kform ((y, r), x)) =ᵐ[volume.restrict (Ioi (0 : ℝ))] g := by
    filter_upwards [ae_restrict_of_ae hae_r_y, ae_restrict_mem measurableSet_Ioi] with r hr_y hr_pos
    refine integral_congr_ae ?_
    filter_upwards [hr_y] with y hy
    rw [hy, smoothedSphereMeasure_eq_sphere_integral hχ_smooth hχ_cpt hχ_supp hr_pos.le x]
  have hg_aesm : AEStronglyMeasurable g (volume.restrict (Ioi (0 : ℝ))) :=
    (hinner_sm.comp_measurable
      (continuous_const.prodMk (continuous_id : Continuous (fun r : ℝ => r))).measurable).aestronglyMeasurable.congr hg_ae
  have hg_bound : ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), ‖g r‖ ≤ ψ_r r := by
    filter_upwards [ae_restrict_of_ae hae_r_y, ae_restrict_mem measurableSet_Ioi] with r hr_y hr_pos
    by_cases hr_Icc : r ∈ Icc R₁ R₂
    · have hφr1 : φ_r r = 1 :=
        hφr_one r ⟨by linarith [hr_Icc.1], by linarith [hr_Icc.2]⟩
      have hψr_eq : ψ_r r = B_r := by simp only [ψ_r, hφr1, norm_one, mul_one]
      rw [hψr_eq]
      have h_y_bound : ∀ y : Space d, ‖h (y, r) * smoothedSphereMeasure χ (y, r) x‖ ≤ ψ_y y := by
        intro y
        by_cases hy0 : h (y, r) = 0
        · simp only [hy0, zero_mul, norm_zero]
          exact hψy_nn y
        · have hy_le : ‖y‖ ≤ R₂ := (hsupp y r hy0).1
          have hφy1 : φ_y ‖y‖ = 1 :=
            hφy_one ‖y‖ ⟨by linarith [norm_nonneg y], by linarith⟩
          have hψy_eq : ψ_y y = M₀ * (R₂ ^ (d - 1) * C_sph) := by
            simp only [ψ_y, B_y, hφy1, norm_one, mul_one]
          rw [hψy_eq, norm_mul,
              smoothedSphereMeasure_eq_sphere_integral hχ_smooth hχ_cpt hχ_supp hr_pos.le x]
          have h1 : ‖h (y, r)‖ ≤ M₀ := le_trans (hM (y, r)) (le_max_left M 0)
          have h2 : ‖Kform ((y, r), x)‖ ≤ R₂ ^ (d - 1) * C_sph :=
            le_trans (hKform_bound y x r hr_pos.le)
              (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr_pos.le hr_Icc.2 (d - 1)) hCsph_nn)
          exact mul_le_mul h1 h2 (norm_nonneg _) (le_max_right M 0)
      have h_y_aesm : AEStronglyMeasurable
          (fun y : Space d => h (y, r) * smoothedSphereMeasure χ (y, r) x) volume := by
        have hsm_y : StronglyMeasurable (fun y : Space d => h' (y, r) * Kform ((y, r), x)) :=
          (hh'_sm.comp_measurable
              ((continuous_id : Continuous (fun y : Space d => y)).prodMk continuous_const).measurable).mul
            (hKform_cont.comp
              (((continuous_id : Continuous (fun y : Space d => y)).prodMk continuous_const).prodMk
                continuous_const)).stronglyMeasurable
        refine hsm_y.aestronglyMeasurable.congr ?_
        filter_upwards [hr_y] with y hy
        rw [hy, smoothedSphereMeasure_eq_sphere_integral hχ_smooth hχ_cpt hχ_supp hr_pos.le x]
      have h_y_int : Integrable (fun y : Space d => h (y, r) * smoothedSphereMeasure χ (y, r) x) volume :=
        hψy_int.mono' h_y_aesm (ae_of_all _ h_y_bound)
      calc ‖g r‖
          ≤ ∫ y : Space d, ‖h (y, r) * smoothedSphereMeasure χ (y, r) x‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ y : Space d, ψ_y y := integral_mono h_y_int.norm hψy_int h_y_bound
    · have hzero_y : ∀ y : Space d, h (y, r) * smoothedSphereMeasure χ (y, r) x = 0 := fun y => by
        have h0 : h (y, r) = 0 := by
          by_contra hne
          exact hr_Icc (hsupp y r hne).2
        simp [h0]
      have hg0 : g r = 0 := by
        dsimp only [g]
        simp [hzero_y]
      rw [hg0, norm_zero]
      exact hψr_nn r
  have hg_int : IntegrableOn g (Ioi (0 : ℝ)) volume :=
    hψr_int.integrableOn.mono' hg_aesm hg_bound
  have hunion : Ioo (0 : ℝ) 1 ∪ Ici (1 : ℝ) = Ioi (0 : ℝ) := by
    ext r
    simp only [Set.mem_union, Set.mem_Ioo, Set.mem_Ici, Set.mem_Ioi]
    constructor
    · rintro (⟨h1, _⟩ | h1) <;> linarith
    · intro h
      by_cases h1 : r < 1
      · exact Or.inl ⟨h, h1⟩
      · exact Or.inr (not_lt.mp h1)
  have hdisj : Disjoint (Ioo (0 : ℝ) 1) (Ici (1 : ℝ)) :=
    Set.disjoint_left.mpr fun r h1 h2 => not_lt_of_ge h2 h1.2
  change ∫ r in Ioi (0 : ℝ), g r = (∫ r in Ioo (0 : ℝ) 1, g r) + ∫ r in Ici (1 : ℝ), g r
  rw [← hunion]
  exact setIntegral_union hdisj measurableSet_Ici
    (hg_int.mono_set Ioo_subset_Ioi_self)
    (hg_int.mono_set fun r hr => lt_of_lt_of_le zero_lt_one hr)

/-- **Corollary 7.1 (`cor:cont-annular`)**: Continuous annular spherical-measure and
half-wave estimates from the discrete estimates of Theorem 1.1(i). -/
theorem cor_7_1_cont_annular
    (d : ℕ) (hd : 3 ≤ d) (p : ℝ) (hp1 : 1 < p) (hpc : p < pCrit d)
    (hHW : DiscreteHalfWaveBound d p)
    (hSph : DiscreteSphereBound d p) :
    ContAnnularProp d p := by
  intro χ hχ_smooth hχ_cpt hχ_supp
  have hp0 : 0 < p := by linarith
  obtain ⟨C_hw, hC_hw_pos, hHW_bound⟩ := hHW χ hχ_smooth hχ_cpt hχ_supp
  obtain ⟨C_sph, hC_sph_pos, hSph_bound⟩ := hSph χ hχ_smooth hχ_cpt hχ_supp
  obtain ⟨C_small, hC_small_pos, hSmall_bound⟩ :=
    cont_Ioo_zero_one_spheres d hd p hp1 χ hχ_smooth hχ_cpt hχ_supp
  let C₁ : ℝ := C_small + C_sph ^ (1 / p)
  let C₂ : ℝ := C_hw ^ (1 / p)
  let C : ℝ := max C₁ C₂
  have hC₁_pos : 0 < C₁ := add_pos hC_small_pos (Real.rpow_pos_of_pos hC_sph_pos _)
  have hC_pos : 0 < C := lt_of_lt_of_le hC₁_pos (le_max_left C₁ C₂)
  refine ⟨C, hC_pos, ?_, ?_⟩
  · intro h hh_meas hh_supp
    obtain ⟨hsplit, hmeas1, hmeas2⟩ :=
      smoothedSphereMeasure_Ioi_split hχ_smooth hχ_cpt hχ_supp hh_meas hh_supp
    rw [hsplit]
    have h1 := hSmall_bound h hh_meas hh_supp
    have h2 := cont_Ici_one_of_discrete hp1 (smoothedSphereMeasure χ) hC_sph_pos hSph_bound
      (smoothedSphereMeasure_continuousOn hχ_smooth hχ_cpt hχ_supp) h hh_meas hh_supp
    have hsub1 : Ioo (0 : ℝ) 1 ⊆ Ioi (0 : ℝ) := Ioo_subset_Ioi_self
    have hsub2 : Ici (1 : ℝ) ⊆ Ioi (0 : ℝ) := fun r hr => lt_of_lt_of_le zero_lt_one hr
    let I_all : ℝ≥0∞ :=
      (∫⁻ r in Ioi (0 : ℝ),
        ENNReal.ofReal (r ^ (d - 1)) *
          ∫⁻ y : Space d, (ENNReal.ofReal ‖h (y, r)‖) ^ p) ^ (1 / p)
    have hI1 :
        (∫⁻ r in Ioo (0 : ℝ) 1,
          ENNReal.ofReal (r ^ (d - 1)) *
            ∫⁻ y : Space d, (ENNReal.ofReal ‖h (y, r)‖) ^ p) ^ (1 / p) ≤ I_all :=
      ENNReal.rpow_le_rpow (lintegral_mono_set hsub1) (by positivity)
    have hI2 :
        (∫⁻ r in Ici (1 : ℝ),
          ENNReal.ofReal (r ^ (d - 1)) *
            ∫⁻ y : Space d, (ENNReal.ofReal ‖h (y, r)‖) ^ p) ^ (1 / p) ≤ I_all :=
      ENNReal.rpow_le_rpow (lintegral_mono_set hsub2) (by positivity)
    calc eLpNorm (fun x =>
            (∫ r in Ioo (0 : ℝ) 1, ∫ y : Space d, h (y, r) * smoothedSphereMeasure χ (y, r) x) +
            (∫ r in Ici (1 : ℝ), ∫ y : Space d, h (y, r) * smoothedSphereMeasure χ (y, r) x))
            (ENNReal.ofReal p) volume
        ≤ eLpNorm (fun x =>
            ∫ r in Ioo (0 : ℝ) 1, ∫ y : Space d, h (y, r) * smoothedSphereMeasure χ (y, r) x)
            (ENNReal.ofReal p) volume +
          eLpNorm (fun x =>
            ∫ r in Ici (1 : ℝ), ∫ y : Space d, h (y, r) * smoothedSphereMeasure χ (y, r) x)
            (ENNReal.ofReal p) volume := eLpNorm_add_le_of_one_lt hp1 hmeas1 hmeas2
      _ ≤ ENNReal.ofReal C_small * I_all + ENNReal.ofReal (C_sph ^ (1 / p)) * I_all :=
            add_le_add (le_trans h1 (mul_le_mul' le_rfl hI1))
              (le_trans h2 (mul_le_mul' le_rfl hI2))
      _ = ENNReal.ofReal C₁ * I_all := by
            rw [← add_mul, ← ENNReal.ofReal_add hC_small_pos.le (Real.rpow_pos_of_pos hC_sph_pos _).le]
      _ ≤ ENNReal.ofReal C * I_all :=
            mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_left C₁ C₂)) le_rfl
  · intro h hh_meas hh_supp
    have hh_supp' : ∃ M R₁ R₂ : ℝ, 0 < R₁ ∧ R₁ < R₂ ∧ (∀ z, ‖h z‖ ≤ M) ∧
        (∀ y r, h (y, r) ≠ 0 → ‖y‖ ≤ R₂ ∧ r ∈ Icc R₁ R₂) := by
      rcases hh_supp with ⟨M, R₁, R₂, hR₁, hR12, hM, hsupp⟩
      exact ⟨M, R₁, R₂, lt_of_lt_of_le zero_lt_one hR₁, hR12, hM, hsupp⟩
    have h2 := cont_Ici_one_of_discrete hp1 (halfWaveAtom χ) hC_hw_pos hHW_bound
      (halfWaveAtom_continuousOn hχ_smooth hχ_cpt hχ_supp) h hh_meas hh_supp'
    exact le_trans h2 (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_right C₁ C₂)) le_rfl)

/-! ### 4. Section 7.2b Helpers and Proof (`thm_1_1_ii_from_cont_annular`) -/

private lemma exists_dyadic_radial_partition :
    ∃ η χ : ℝ → ℂ,
      ContDiff ℝ (∞ : WithTop ℕ∞) η ∧ HasCompactSupport η ∧
      tsupport η ⊆ Ioo (1 / 2 : ℝ) 2 ∧
      ContDiff ℝ (∞ : WithTop ℕ∞) χ ∧ HasCompactSupport χ ∧
      tsupport χ ⊆ Ioo (1 / 4 : ℝ) 4 ∧
      (∀ ρ ∈ Icc (1 / 2 : ℝ) 2, χ ρ = 1) ∧
      (∀ ρ : ℝ, 0 < ρ → HasSum (fun k : ℤ => η ((2 : ℝ) ^ (-k) * ρ)) 1) := by
  obtain ⟨χ, _, hχ_sm, hχ_cpt, hχ_Ioo, _, hχ_one, _, _, _, _⟩ :=
    exists_nested_real_cutoffs (a := 1 / 2) (b := 2) (by norm_num) (by norm_num)
  have hχ_Ioo' : tsupport χ ⊆ Ioo (1 / 4 : ℝ) 4 := by
    intro ρ hρ
    have h := hχ_Ioo hρ
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  obtain ⟨ψ, hψ_sm, _, hψ_supp, hψ_one⟩ :=
    exists_real_bump (c := (0 : ℝ)) (rIn := 9 / 8) (rOut := 7 / 4) (by norm_num) (by norm_num)
  have hψ_one' : ∀ t : ℝ, 0 ≤ t → t ≤ 9 / 8 → ψ t = 1 := fun t ht0 ht1 =>
    hψ_one t ⟨by linarith, by linarith⟩
  have hψ_zero' : ∀ t : ℝ, 7 / 4 < t → ψ t = 0 := fun t ht => by
    by_contra hne
    have hmem : t ∈ Icc ((0 : ℝ) - 7 / 4) ((0 : ℝ) + 7 / 4) := hψ_supp ▸ subset_tsupport ψ hne
    linarith [hmem.2]
  let η : ℝ → ℂ := fun ρ => χ ρ * (((ψ ρ - ψ (2 * ρ) : ℝ) : ℂ))
  have hη_sm : ContDiff ℝ (∞ : WithTop ℕ∞) η :=
    hχ_sm.mul (Complex.ofRealCLM.contDiff.comp
      (hψ_sm.sub (hψ_sm.comp (contDiff_const.mul contDiff_id))))
  have hη_supp_Icc : tsupport η ⊆ Icc (9 / 16 : ℝ) (7 / 4) := by
    refine closure_minimal ?_ isClosed_Icc
    intro ρ hρ
    have hχ_ne : χ ρ ≠ 0 := fun h0 => hρ (by simp [η, h0])
    have hρ_pos : 0 < ρ := by
      have h := hχ_Ioo' (subset_tsupport χ hχ_ne)
      linarith [h.1]
    have hdiff_ne : ψ ρ - ψ (2 * ρ) ≠ 0 := fun h0 => hρ (by dsimp only [η]; rw [h0]; simp)
    constructor
    · by_contra hlt
      push_neg at hlt
      have h1 : ψ ρ = 1 := hψ_one' ρ hρ_pos.le (by linarith)
      have h2 : ψ (2 * ρ) = 1 := hψ_one' (2 * ρ) (by linarith) (by linarith)
      exact hdiff_ne (by linarith)
    · by_contra hgt
      push_neg at hgt
      have h1 : ψ ρ = 0 := hψ_zero' ρ hgt
      have h2 : ψ (2 * ρ) = 0 := hψ_zero' (2 * ρ) (by linarith)
      exact hdiff_ne (by linarith)
  have hη_cpt : HasCompactSupport η :=
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport η) hη_supp_Icc
  have hη_Ioo : tsupport η ⊆ Ioo (1 / 2 : ℝ) 2 := fun ρ hρ => by
    have h := hη_supp_Icc hρ
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hη_pos : ∀ ρ : ℝ, 0 < ρ → η ρ = (((ψ ρ - ψ (2 * ρ) : ℝ) : ℂ)) := by
    intro ρ hρ
    by_cases h1 : ρ < 1 / 2
    · have hψ1 : ψ ρ = 1 := hψ_one' ρ hρ.le (by linarith)
      have hψ2 : ψ (2 * ρ) = 1 := hψ_one' (2 * ρ) (by linarith) (by linarith)
      simp [η, hψ1, hψ2]
    · by_cases h2 : 2 < ρ
      · have hψ1 : ψ ρ = 0 := hψ_zero' ρ (by linarith)
        have hψ2 : ψ (2 * ρ) = 0 := hψ_zero' (2 * ρ) (by linarith)
        simp [η, hψ1, hψ2]
      · push_neg at h1 h2
        simp [η, hχ_one ρ ⟨h1, h2⟩]
  refine ⟨η, χ, hη_sm, hη_cpt, hη_Ioo, hχ_sm, hχ_cpt, hχ_Ioo', hχ_one, ?_⟩
  intro ρ hρ
  let N : ℕ := ⌈max (2 * ρ) (2 / ρ)⌉₊ + 1
  have h2N_gt : (N : ℝ) < (2 : ℝ) ^ N := by exact_mod_cast Nat.lt_two_pow_self
  have hN_ge1 : 2 * ρ < (2 : ℝ) ^ N := by
    have h1 : 2 * ρ ≤ (⌈max (2 * ρ) (2 / ρ)⌉₊ : ℝ) :=
      le_trans (le_max_left _ _) (Nat.le_ceil _)
    have h2 : (⌈max (2 * ρ) (2 / ρ)⌉₊ : ℝ) < (N : ℝ) := by
      simp only [N, Nat.cast_add, Nat.cast_one]; linarith
    linarith
  have hN_ge2 : 2 / ρ < (2 : ℝ) ^ N := by
    have h1 : 2 / ρ ≤ (⌈max (2 * ρ) (2 / ρ)⌉₊ : ℝ) :=
      le_trans (le_max_right _ _) (Nat.le_ceil _)
    have h2 : (⌈max (2 * ρ) (2 / ρ)⌉₊ : ℝ) < (N : ℝ) := by
      simp only [N, Nat.cast_add, Nat.cast_one]; linarith
    linarith
  have hlow : (2 : ℝ) ^ (-(N : ℤ)) * ρ < 9 / 16 := by
    rw [zpow_neg, zpow_natCast, inv_mul_eq_div, div_lt_iff₀ (pow_pos two_pos N)]
    linarith
  have hhigh : 7 / 4 < (2 : ℝ) ^ (N : ℤ) * ρ := by
    rw [zpow_natCast]
    have hmul : 2 < (2 : ℝ) ^ N * ρ := (div_lt_iff₀ hρ).mp hN_ge2
    linarith
  let s : Finset ℤ := Finset.Icc (-(N : ℤ)) (N : ℤ)
  have hzero_outside : ∀ k : ℤ, k ∉ s → η ((2 : ℝ) ^ (-k) * ρ) = 0 := by
    intro k hk
    by_contra hne
    have hmem : (2 : ℝ) ^ (-k) * ρ ∈ Icc (9 / 16 : ℝ) (7 / 4) :=
      hη_supp_Icc (subset_tsupport η hne)
    simp only [s, Finset.mem_Icc, not_and_or, not_le] at hk
    rcases hk with hlt | hgt
    · have hk_ge : (N : ℤ) ≤ -k := by omega
      have hpow : (2 : ℝ) ^ (N : ℤ) ≤ (2 : ℝ) ^ (-k) :=
        zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hk_ge
      have : (2 : ℝ) ^ (N : ℤ) * ρ ≤ (2 : ℝ) ^ (-k) * ρ :=
        mul_le_mul_of_nonneg_right hpow hρ.le
      linarith [hmem.2]
    · have hk_le : -k ≤ -(N : ℤ) := by omega
      have hpow : (2 : ℝ) ^ (-k) ≤ (2 : ℝ) ^ (-(N : ℤ)) :=
        zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hk_le
      have : (2 : ℝ) ^ (-k) * ρ ≤ (2 : ℝ) ^ (-(N : ℤ)) * ρ :=
        mul_le_mul_of_nonneg_right hpow hρ.le
      linarith [hmem.1]
  have htele : ∀ M : ℕ,
      ∑ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
        (((ψ ((2 : ℝ) ^ (-k) * ρ) - ψ ((2 : ℝ) ^ (-(k - 1)) * ρ) : ℝ) : ℂ)) =
      (((ψ ((2 : ℝ) ^ (-(M : ℤ)) * ρ) - ψ ((2 : ℝ) ^ ((M : ℤ) + 1) * ρ) : ℝ) : ℂ)) := by
    intro M
    induction M with
    | zero =>
      have h0 : Finset.Icc (-((0 : ℕ) : ℤ)) ((0 : ℕ) : ℤ) = {0} := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_singleton]; omega
      rw [h0, Finset.sum_singleton]
      norm_num
    | succ M ih =>
      rw [Icc_neg_succ_eq]
      have hmem1 : ((M + 1 : ℕ) : ℤ) ∉
          insert (-((M + 1 : ℕ) : ℤ)) (Finset.Icc (-(M : ℤ)) (M : ℤ)) := by
        simp only [Finset.mem_insert, Finset.mem_Icc]; omega
      have hmem2 : -((M + 1 : ℕ) : ℤ) ∉ Finset.Icc (-(M : ℤ)) (M : ℤ) := by
        simp only [Finset.mem_Icc]; omega
      rw [Finset.sum_insert hmem1, Finset.sum_insert hmem2, ih]
      have he1 : -(((M + 1 : ℕ) : ℤ) - 1) = -(M : ℤ) := by omega
      have he2 : -(-((M + 1 : ℕ) : ℤ)) = (M : ℤ) + 1 := by omega
      have he3 : -(-((M + 1 : ℕ) : ℤ) - 1) = ((M + 1 : ℕ) : ℤ) + 1 := by omega
      rw [he1, he2, he3]
      push_cast
      ring
  have hsum_s : ∑ k ∈ s, η ((2 : ℝ) ^ (-k) * ρ) = 1 := by
    have hcongr : ∑ k ∈ s, η ((2 : ℝ) ^ (-k) * ρ) =
        ∑ k ∈ s, (((ψ ((2 : ℝ) ^ (-k) * ρ) - ψ ((2 : ℝ) ^ (-(k - 1)) * ρ) : ℝ) : ℂ)) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hη_pos _ (mul_pos (zpow_pos two_pos _) hρ)]
      have h2k : 2 * ((2 : ℝ) ^ (-k) * ρ) = (2 : ℝ) ^ (-(k - 1)) * ρ := by
        have hstep : -(k - 1) = -k + 1 := by ring
        rw [hstep, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
        ring
      rw [h2k]
    rw [hcongr, htele N]
    have hψL : ψ ((2 : ℝ) ^ (-(N : ℤ)) * ρ) = 1 :=
      hψ_one' _ (mul_pos (zpow_pos two_pos _) hρ).le (by linarith)
    have hψR : ψ ((2 : ℝ) ^ ((N : ℤ) + 1) * ρ) = 0 := by
      apply hψ_zero'
      have hstep : (2 : ℝ) ^ ((N : ℤ) + 1) * ρ = 2 * ((2 : ℝ) ^ (N : ℤ) * ρ) := by
        rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]; ring
      linarith
    rw [hψL, hψR]
    norm_num
  rw [← hsum_s]
  refine tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨s, fun t ht => ?_⟩)
  exact Finset.sum_subset ht fun k _ hks => hzero_outside k hks

private lemma map_smul_volume {d : ℕ} {c : ℝ} (hc : 0 < c) :
    Measure.map (fun x : Space d => c • x) volume = ENNReal.ofReal (c⁻¹ ^ d) • volume := by
  refine Measure.ext fun s hs => ?_
  rw [Measure.map_apply (continuous_const_smul c).measurable hs, Measure.smul_apply, smul_eq_mul]
  have hpre : (fun x : Space d => c • x) ⁻¹' s = c⁻¹ • s := by
    ext x
    constructor
    · intro hx
      refine ⟨c • x, hx, ?_⟩
      dsimp only
      exact inv_smul_smul₀ hc.ne' x
    · rintro ⟨y, hy, rfl⟩
      simpa [smul_inv_smul₀ hc.ne'] using hy
  rw [hpre, Measure.addHaar_smul_of_nonneg volume (inv_nonneg.mpr hc.le) s]
  have hfin : Module.finrank ℝ (Space d) = d := by simp
  rw [hfin]

private lemma taylor_vanishing_bound {d : ℕ} (r : ℕ) :
    ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      (G : Space d → E), ContDiff ℝ (∞ : WithTop ℕ∞) G →
      (∀ m < r, iteratedFDeriv ℝ m G 0 = 0) →
      ∀ (R B : ℝ), 0 ≤ R → 0 ≤ B →
        (∀ y : Space d, ‖y‖ ≤ R → ‖iteratedFDeriv ℝ r G y‖ ≤ B) →
        ∀ y : Space d, ‖y‖ ≤ R → ‖G y‖ ≤ B * ‖y‖ ^ r := by
  induction r with
  | zero =>
    intro E _ _ _ G _ _ R B _ _ hB y hy
    simpa [norm_iteratedFDeriv_zero] using hB y hy
  | succ r ih =>
    intro E _ _ _ G hG hvan R B hR hB hbound y hy
    have hG0 : G 0 = 0 := by
      have h0 := hvan 0 (Nat.zero_lt_succ r)
      have := congrArg (fun f => f Fin.elim0) h0
      simpa [iteratedFDeriv_zero_apply] using this
    have hfd_sm : ContDiff ℝ (∞ : WithTop ℕ∞) (fderiv ℝ G) :=
      hG.fderiv_right (by simp)
    have hfd_van : ∀ m < r, iteratedFDeriv ℝ m (fderiv ℝ G) 0 = 0 := by
      intro m hm
      have h0 : iteratedFDeriv ℝ (m + 1) G 0 = 0 := hvan (m + 1) (Nat.succ_lt_succ hm)
      rw [← norm_eq_zero, norm_iteratedFDeriv_fderiv, h0, norm_zero]
    have hfd_bound : ∀ z : Space d, ‖z‖ ≤ R → ‖iteratedFDeriv ℝ r (fderiv ℝ G) z‖ ≤ B := by
      intro z hz
      rw [norm_iteratedFDeriv_fderiv]
      exact hbound z hz
    have hfd_est : ∀ z : Space d, ‖z‖ ≤ R → ‖fderiv ℝ G z‖ ≤ B * ‖z‖ ^ r :=
      ih (fderiv ℝ G) hfd_sm hfd_van R B hR hB hfd_bound
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ => G (s • y)) (fderiv ℝ G (t • y) y) t := by
      intro t _
      have h1 : HasDerivAt (fun s : ℝ => s • y) y t := by
        simpa [one_smul] using (hasDerivAt_id t).smul_const y
      have h2 : HasFDerivAt G (fderiv ℝ G (t • y)) (t • y) :=
        (hG.differentiable (by simp) (t • y)).hasFDerivAt
      simpa [Function.comp_def] using h2.comp_hasDerivAt t h1
    have hcont_d : Continuous (fun s : ℝ => fderiv ℝ G (s • y) y) :=
      ((hfd_sm.continuous.comp (continuous_id.smul continuous_const)).clm_apply continuous_const)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont_d.intervalIntegrable 0 1)
    rw [one_smul, zero_smul, hG0, sub_zero] at hftc
    rw [← hftc]
    calc ‖∫ s in (0 : ℝ)..1, fderiv ℝ G (s • y) y‖
        ≤ ∫ s in (0 : ℝ)..1, ‖fderiv ℝ G (s • y) y‖ :=
          intervalIntegral.norm_integral_le_integral_norm zero_le_one
      _ ≤ ∫ _ in (0 : ℝ)..1, B * ‖y‖ ^ (r + 1) := by
          refine intervalIntegral.integral_mono_on zero_le_one
            (hcont_d.norm.intervalIntegrable 0 1) intervalIntegrable_const fun s hs => ?_
          have hsy : ‖s • y‖ ≤ R := by
            rw [norm_smul, Real.norm_of_nonneg hs.1]
            calc s * ‖y‖ ≤ 1 * ‖y‖ := mul_le_mul_of_nonneg_right hs.2 (norm_nonneg y)
              _ = ‖y‖ := one_mul _
              _ ≤ R := hy
          calc ‖fderiv ℝ G (s • y) y‖
              ≤ ‖fderiv ℝ G (s • y)‖ * ‖y‖ := ContinuousLinearMap.le_opNorm _ _
            _ ≤ (B * ‖s • y‖ ^ r) * ‖y‖ := mul_le_mul_of_nonneg_right (hfd_est (s • y) hsy) (norm_nonneg y)
            _ ≤ (B * ‖y‖ ^ r) * ‖y‖ := by
                have hsy_le : ‖s • y‖ ≤ ‖y‖ := by
                  rw [norm_smul, Real.norm_of_nonneg hs.1]
                  exact (mul_le_mul_of_nonneg_right hs.2 (norm_nonneg y)).trans (one_mul _).le
                gcongr
            _ = B * ‖y‖ ^ (r + 1) := by rw [pow_succ]; ring
      _ = B * ‖y‖ ^ (r + 1) := by simp

private lemma taylor_iteratedFDeriv_bound {d : ℕ} (r : ℕ) :
    ∀ (j : ℕ) (F : Space d → ℂ), ContDiff ℝ (∞ : WithTop ℕ∞) F →
      (∀ m < r, iteratedFDeriv ℝ (j + m) F 0 = 0) →
      ∀ (R B : ℝ), 0 ≤ R → 0 ≤ B →
        (∀ y : Space d, ‖y‖ ≤ R → ‖iteratedFDeriv ℝ (j + r) F y‖ ≤ B) →
        ∀ y : Space d, ‖y‖ ≤ R → ‖iteratedFDeriv ℝ j F y‖ ≤ B * ‖y‖ ^ r := by
  induction r with
  | zero =>
    intro j F _ _ R B _ _ hB y hy
    simpa using hB y hy
  | succ r ih =>
    intro j F hF hvan R B hR hB hbound y hy
    have hG0 : iteratedFDeriv ℝ j F 0 = 0 := by simpa using hvan 0 (Nat.zero_lt_succ r)
    have hG_sm : ContDiff ℝ (∞ : WithTop ℕ∞) (iteratedFDeriv ℝ j F) :=
      hF.iteratedFDeriv_right (by simp)
    have hfd_est : ∀ z : Space d, ‖z‖ ≤ R → ‖fderiv ℝ (iteratedFDeriv ℝ j F) z‖ ≤ B * ‖z‖ ^ r := by
      intro z hz
      have hnorm_eq : ‖fderiv ℝ (iteratedFDeriv ℝ j F) z‖ = ‖iteratedFDeriv ℝ (j + 1) F z‖ := by
        rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, LinearIsometryEquiv.norm_map]
      rw [hnorm_eq]
      refine ih (j + 1) F hF (fun m hm => ?_) R B hR hB (fun w hw => ?_) z hz
      · rw [show j + 1 + m = j + (m + 1) by omega]; exact hvan (m + 1) (Nat.succ_lt_succ hm)
      · rw [show j + 1 + r = j + (r + 1) by omega]; exact hbound w hw
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ => iteratedFDeriv ℝ j F (s • y))
          (fderiv ℝ (iteratedFDeriv ℝ j F) (t • y) y) t := by
      intro t _
      have h1 : HasDerivAt (fun s : ℝ => s • y) y t := by
        simpa [one_smul] using (hasDerivAt_id t).smul_const y
      have h2 : HasFDerivAt (iteratedFDeriv ℝ j F) (fderiv ℝ (iteratedFDeriv ℝ j F) (t • y)) (t • y) :=
        (hG_sm.differentiable (by simp) (t • y)).hasFDerivAt
      simpa [Function.comp_def] using h2.comp_hasDerivAt t h1
    have hcont_d : Continuous (fun s : ℝ => fderiv ℝ (iteratedFDeriv ℝ j F) (s • y) y) :=
      ((hG_sm.continuous_fderiv (by simp)).comp (continuous_id.smul continuous_const)).clm_apply
        continuous_const
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont_d.intervalIntegrable 0 1)
    rw [one_smul, zero_smul, hG0, sub_zero] at hftc
    rw [← hftc]
    calc ‖∫ s in (0 : ℝ)..1, fderiv ℝ (iteratedFDeriv ℝ j F) (s • y) y‖
        ≤ ∫ s in (0 : ℝ)..1, ‖fderiv ℝ (iteratedFDeriv ℝ j F) (s • y) y‖ :=
          intervalIntegral.norm_integral_le_integral_norm zero_le_one
      _ ≤ ∫ _ in (0 : ℝ)..1, B * ‖y‖ ^ (r + 1) := by
          refine intervalIntegral.integral_mono_on zero_le_one
            (hcont_d.norm.intervalIntegrable 0 1) intervalIntegrable_const fun s hs => ?_
          have hsy : ‖s • y‖ ≤ R := by
            rw [norm_smul, Real.norm_of_nonneg hs.1]
            calc s * ‖y‖ ≤ 1 * ‖y‖ := mul_le_mul_of_nonneg_right hs.2 (norm_nonneg y)
              _ = ‖y‖ := one_mul _
              _ ≤ R := hy
          calc ‖fderiv ℝ (iteratedFDeriv ℝ j F) (s • y) y‖
              ≤ ‖fderiv ℝ (iteratedFDeriv ℝ j F) (s • y)‖ * ‖y‖ := ContinuousLinearMap.le_opNorm _ _
            _ ≤ (B * ‖s • y‖ ^ r) * ‖y‖ := mul_le_mul_of_nonneg_right (hfd_est (s • y) hsy) (norm_nonneg y)
            _ ≤ (B * ‖y‖ ^ r) * ‖y‖ := by
                have hsy_le : ‖s • y‖ ≤ ‖y‖ := by
                  rw [norm_smul, Real.norm_of_nonneg hs.1]
                  exact (mul_le_mul_of_nonneg_right hs.2 (norm_nonneg y)).trans (one_mul _).le
                gcongr
            _ = B * ‖y‖ ^ (r + 1) := by rw [pow_succ]; ring
      _ = B * ‖y‖ ^ (r + 1) := by simp

private lemma iteratedDeriv_comp_scale_line {d : ℕ} {F : Space d → ℂ}
    (hF : ContDiff ℝ (∞ : WithTop ℕ∞) F) (lam : ℝ) (v : Space d) :
    ∀ (k : ℕ) (ζ : Space d),
      iteratedDeriv k (fun u : ℝ => F (lam • (ζ + u • v))) 0 =
        ((lam ^ k : ℝ) : ℂ) * iteratedFDeriv ℝ k F (lam • ζ) (fun _ => v) := by
  intro k
  induction k with
  | zero => intro ζ; simp [iteratedDeriv_zero]
  | succ k ih =>
    intro ζ
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv k (fun u : ℝ => F (lam • (ζ + u • v))) =
        fun u => ((lam ^ k : ℝ) : ℂ) * iteratedFDeriv ℝ k F (lam • (ζ + u • v)) (fun _ => v) := by
      funext u
      have hshift : (fun t : ℝ => F (lam • (ζ + t • v))) =
          fun t => (fun s => F (lam • ((ζ + u • v) + s • v))) (t - u) := by
        funext t; congr 2; rw [sub_smul]; abel
      have h1 := iteratedDeriv_comp_sub_const (f := fun s => F (lam • ((ζ + u • v) + s • v))) k u
      have h2 := congrFun h1 u
      rw [sub_self] at h2
      rw [hshift, h2]
      exact ih (ζ + u • v)
    rw [hev]
    let heval := ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => Space d) ℂ (fun _ => v)
    have hcd : ContDiffAt ℝ (1 : WithTop ℕ∞) (iteratedFDeriv ℝ k F) (lam • ζ) :=
      hF.contDiffAt.iteratedFDeriv_right (m := (1 : WithTop ℕ∞)) (by simp)
    have hlin : HasDerivAt (fun u : ℝ => lam • (ζ + u • v)) (lam • v) (0 : ℝ) := by
      have h1 : HasDerivAt (fun u : ℝ => ζ + u • v) v (0 : ℝ) := by
        simpa [one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add ζ
      exact h1.const_smul lam
    have hfx : HasFDerivAt (fun y : Space d => heval (iteratedFDeriv ℝ k F y))
        (heval.comp (fderiv ℝ (iteratedFDeriv ℝ k F) (lam • ζ))) (lam • ζ) :=
      heval.hasFDerivAt.comp (lam • ζ) (hcd.differentiableAt (by simp)).hasFDerivAt
    have hfx0 : HasFDerivAt (fun y : Space d => heval (iteratedFDeriv ℝ k F y))
        (heval.comp (fderiv ℝ (iteratedFDeriv ℝ k F) (lam • ζ))) (lam • (ζ + (0 : ℝ) • v)) := by
      simpa using hfx
    have hcomp : HasDerivAt
        (fun u : ℝ => iteratedFDeriv ℝ k F (lam • (ζ + u • v)) (fun _ => v))
        (heval (fderiv ℝ (iteratedFDeriv ℝ k F) (lam • ζ) (lam • v))) (0 : ℝ) := by
      simpa [Function.comp_def, heval] using hfx0.comp_hasDerivAt (0 : ℝ) hlin
    have htot := hcomp.const_mul ((lam ^ k : ℝ) : ℂ)
    rw [htot.deriv]
    have hlin_map : fderiv ℝ (iteratedFDeriv ℝ k F) (lam • ζ) (lam • v) =
        lam • (fderiv ℝ (iteratedFDeriv ℝ k F) (lam • ζ) v) := map_smul _ lam v
    rw [hlin_map, map_smul, Complex.real_smul, pow_succ, Complex.ofReal_mul]
    simp only [heval, ContinuousMultilinearMap.apply_apply]
    rw [iteratedFDeriv_succ_apply_left]
    change ((lam ^ k : ℝ) : ℂ) * (((lam : ℝ) : ℂ) *
      (fderiv ℝ (iteratedFDeriv ℝ k F) (lam • ζ) v) (fun _ => v)) =
      ((lam ^ k : ℝ) : ℂ) * ((lam : ℝ) : ℂ) *
      (fderiv ℝ (iteratedFDeriv ℝ k F) (lam • ζ) v) (Fin.tail fun _ => v)
    rw [mul_assoc]; rfl

private lemma dyadic_piece_L1_bound {d : ℕ} (hd : 3 ≤ d)
    (ψ : SchwartzMap (Space d) ℂ)
    (hψ_vanish : ∀ k : ℕ, k < d + 2 →
      iteratedFDeriv ℝ k (fourierTransform (fun x => ψ x)) 0 = 0)
    {η : ℝ → ℂ} (hη_smooth : ContDiff ℝ (∞ : WithTop ℕ∞) η)
    (hη_cpt : HasCompactSupport η) (hη_supp : tsupport η ⊆ Ioo (1 / 2 : ℝ) 2) :
    ∃ C_K : ℝ, 0 < C_K ∧
      ∀ k : ℤ,
        ∫⁻ x : Space d,
          ENNReal.ofReal
            ‖invFourierTransform
              (fun ξ : Space d => η ((2 : ℝ) ^ (-k) * ‖ξ‖) * fourierTransform (fun y => ψ y) ξ)
              x‖ ≤
        ENNReal.ofReal
          (C_K * (if k ≤ 0 then ((2 : ℝ) ^ k) ^ ((d : ℝ) + 2)
                  else ((2 : ℝ) ^ k) ^ (-((d : ℝ) + 2)))) := by
  have hη_Ioi : tsupport η ⊆ Ioi (0 : ℝ) := hη_supp.trans fun ρ hρ => lt_trans (by norm_num) hρ.1
  obtain ⟨hη_rad_sm, hη_rad_cpt⟩ := contDiff_radial_of_tsupport_Ioi (d := d) hη_smooth hη_cpt hη_Ioi
  let ψhat : Space d → ℂ := fourierTransform (fun y => ψ y)
  have hψhat_sm : ContDiff ℝ (∞ : WithTop ℕ∞) ψhat := schwartz_fourier_contDiff ψ
  have hψhat_eq_sch : ∀ w : Space d, ψhat w = (𝓕 ψ : SchwartzMap (Space d) ℂ) w := by
    intro w; dsimp only [ψhat]; rw [fourierTransform_eq_mathlib_fourier, ← SchwartzMap.fourier_coe ψ]
  let K_0 : Set (Space d) := {ζ : Space d | (1 / 2 : ℝ) ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ 2}
  have hK0_cpt : IsCompact K_0 :=
    (isCompact_closedBall (0 : Space d) 2).of_isClosed_subset
      ((isClosed_Ici.preimage continuous_norm).inter (isClosed_Iic.preimage continuous_norm))
      fun ζ hζ => by simpa [Metric.mem_closedBall, dist_zero_right] using hζ.2
  have hvol_K0 : volume K_0 < ⊤ := hK0_cpt.measure_lt_top
  let V0 : ℝ := (volume K_0).toReal
  have hV0_nn : 0 ≤ V0 := ENNReal.toReal_nonneg
  let basis : Fin d → Space d := fun i => EuclideanSpace.single i (1 : ℝ)
  have hbasis_norm : ∀ i : Fin d, ‖basis i‖ = 1 := fun i => by simp [basis]
  have hη_deriv_bdd : ∀ (i : Fin d) (j : ℕ), ∃ M : ℝ, 0 ≤ M ∧
      ∀ ζ ∈ K_0, ‖iteratedDeriv j (fun u : ℝ => η ‖ζ + u • basis i‖) 0‖ ≤ M := by
    intro i j
    have heq : ∀ ζ : Space d,
        iteratedDeriv j (fun u : ℝ => η ‖ζ + u • basis i‖) 0 =
          iteratedFDeriv ℝ j (fun x : Space d => η ‖x‖) ζ (fun _ => basis i) := by
      intro ζ
      simpa [one_smul] using iteratedDeriv_comp_scale_line hη_rad_sm 1 (basis i) j ζ
    let heval := ContinuousMultilinearMap.apply ℝ (fun _ : Fin j => Space d) ℂ (fun _ => basis i)
    have hcont : ContinuousOn (fun ζ : Space d => iteratedDeriv j (fun u : ℝ => η ‖ζ + u • basis i‖) 0) K_0 :=
      (heval.continuous.comp (hη_rad_sm.continuous_iteratedFDeriv (by simp))).continuousOn.congr
        fun ζ _ => heq ζ
    obtain ⟨M, hM⟩ := hK0_cpt.exists_bound_of_continuousOn hcont
    exact ⟨max M 0, le_max_right _ _, fun ζ hζ => (hM ζ hζ).trans (le_max_left _ _)⟩
  choose Mη hMη_nn hMη using hη_deriv_bdd
  obtain ⟨M_hi, hMhi_nn, hMhi⟩ : ∃ M : ℝ, 0 ≤ M ∧
      ∀ y : Space d, ‖y‖ ≤ 2 → ‖iteratedFDeriv ℝ (d + 2) ψhat y‖ ≤ M := by
    obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : Space d) 2).exists_bound_of_continuousOn
      (hψhat_sm.continuous_iteratedFDeriv (by simp)).continuousOn
    exact ⟨max M 0, le_max_right _ _, fun y hy =>
      (hM y (by simpa [Metric.mem_closedBall, dist_zero_right] using hy)).trans (le_max_left _ _)⟩
  have hdec_j : ∀ j : ℕ, ∃ Cj : ℝ, 0 ≤ Cj ∧
      ∀ w : Space d, ‖w‖ ^ (d + 2 + j) * ‖iteratedFDeriv ℝ j ψhat w‖ ≤ Cj := by
    intro j
    obtain ⟨Cj, hCj⟩ := (𝓕 ψ : SchwartzMap (Space d) ℂ).decay' (d + 2 + j) j
    refine ⟨max Cj 0, le_max_right _ _, fun w => ?_⟩
    have heq_f : ψhat = ((𝓕 ψ : SchwartzMap (Space d) ℂ) : Space d → ℂ) := funext hψhat_eq_sch
    rw [heq_f]
    exact (hCj w).trans (le_max_left _ _)
  choose Cdec hCdec_nn hCdec using hdec_j
  have hψhat_scale_bound : ∀ (j : ℕ), j ≤ d + 1 →
      ∃ B_j : ℝ, 0 ≤ B_j ∧
        ∀ (k : ℤ) (ζ : Space d), ζ ∈ K_0 →
          ((2 : ℝ) ^ k) ^ j * ‖iteratedFDeriv ℝ j ψhat (((2 : ℝ) ^ k) • ζ)‖ ≤
            B_j * (if k ≤ 0 then ((2 : ℝ) ^ k) ^ ((d : ℝ) + 2)
                   else ((2 : ℝ) ^ k) ^ (-((d : ℝ) + 2))) := by
    intro j hj
    let Bj : ℝ := max (M_hi * (2 : ℝ) ^ (d + 2 - j)) (Cdec j * (2 : ℝ) ^ (d + 2 + j))
    refine ⟨Bj, le_trans (mul_nonneg hMhi_nn (by positivity)) (le_max_left _ _), fun k ζ hζ => ?_⟩
    set lam : ℝ := (2 : ℝ) ^ k
    have hlam_pos : 0 < lam := zpow_pos two_pos k
    by_cases hk : k ≤ 0
    · simp only [if_pos hk]
      have hlam_le1 : lam ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) hk
      have hw_le2 : ‖lam • ζ‖ ≤ 2 := by
        rw [norm_smul, Real.norm_of_nonneg hlam_pos.le]
        calc lam * ‖ζ‖ ≤ 1 * 2 := mul_le_mul hlam_le1 hζ.2 (norm_nonneg ζ) zero_le_one
          _ = 2 := one_mul 2
      have htay := taylor_iteratedFDeriv_bound (d + 2 - j) j ψhat hψhat_sm
        (fun m hm => hψ_vanish (j + m) (by omega))
        2 M_hi (by norm_num) hMhi_nn
        (fun y hy => by rw [show j + (d + 2 - j) = d + 2 by omega]; exact hMhi y hy) (lam • ζ) hw_le2
      have hnorm_w : ‖lam • ζ‖ ≤ 2 * lam := by
        rw [norm_smul, Real.norm_of_nonneg hlam_pos.le]
        nlinarith [hζ.2]
      calc lam ^ j * ‖iteratedFDeriv ℝ j ψhat (lam • ζ)‖
          ≤ lam ^ j * (M_hi * ‖lam • ζ‖ ^ (d + 2 - j)) :=
            mul_le_mul_of_nonneg_left htay (pow_nonneg hlam_pos.le j)
        _ ≤ lam ^ j * (M_hi * (2 * lam) ^ (d + 2 - j)) := by gcongr
        _ = (M_hi * (2 : ℝ) ^ (d + 2 - j)) * (lam ^ j * lam ^ (d + 2 - j)) := by rw [mul_pow]; ring
        _ = (M_hi * (2 : ℝ) ^ (d + 2 - j)) * lam ^ ((d : ℝ) + 2) := by
            rw [← pow_add, show j + (d + 2 - j) = d + 2 by omega,
                show (d : ℝ) + 2 = ((d + 2 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
        _ ≤ Bj * lam ^ ((d : ℝ) + 2) := by
            gcongr; exact le_max_left _ _
    · simp only [if_neg hk]
      have hw_ge : lam / 2 ≤ ‖lam • ζ‖ := by
        rw [norm_smul, Real.norm_of_nonneg hlam_pos.le]
        nlinarith [hζ.1]
      have hw_pos : 0 < ‖lam • ζ‖ := lt_of_lt_of_le (by positivity) hw_ge
      have hdec := hCdec j (lam • ζ)
      have hnorm_le : ‖iteratedFDeriv ℝ j ψhat (lam • ζ)‖ ≤ Cdec j / (lam / 2) ^ (d + 2 + j) := by
        rw [le_div_iff₀ (pow_pos (by positivity) _)]
        calc ‖iteratedFDeriv ℝ j ψhat (lam • ζ)‖ * (lam / 2) ^ (d + 2 + j)
            ≤ ‖iteratedFDeriv ℝ j ψhat (lam • ζ)‖ * ‖lam • ζ‖ ^ (d + 2 + j) := by gcongr
          _ = ‖lam • ζ‖ ^ (d + 2 + j) * ‖iteratedFDeriv ℝ j ψhat (lam • ζ)‖ := mul_comm _ _
          _ ≤ Cdec j := hdec
      have hexp : lam ^ j / (lam / 2) ^ (d + 2 + j) = (2 : ℝ) ^ (d + 2 + j) * lam ^ (-((d : ℝ) + 2)) := by
        rw [div_pow,
            show -((d : ℝ) + 2) = -(((d + 2 : ℕ) : ℝ)) by push_cast; ring,
            Real.rpow_neg hlam_pos.le, Real.rpow_natCast, pow_add lam (d + 2) j]
        field_simp [hlam_pos.ne']
      have hCdec_j_nn : 0 ≤ Cdec j := hCdec_nn j
      calc lam ^ j * ‖iteratedFDeriv ℝ j ψhat (lam • ζ)‖
          ≤ lam ^ j * (Cdec j / (lam / 2) ^ (d + 2 + j)) :=
            mul_le_mul_of_nonneg_left hnorm_le (pow_nonneg hlam_pos.le j)
        _ = Cdec j * (lam ^ j / (lam / 2) ^ (d + 2 + j)) := by ring
        _ = (Cdec j * (2 : ℝ) ^ (d + 2 + j)) * lam ^ (-((d : ℝ) + 2)) := by rw [hexp]; ring
        _ ≤ Bj * lam ^ (-((d : ℝ) + 2)) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hlam_pos.le _)
  have hB_all : ∀ j : ℕ, ∃ B : ℝ, 0 ≤ B ∧
      ∀ (hj : j ≤ d + 1) (k : ℤ) (ζ : Space d), ζ ∈ K_0 →
        ((2 : ℝ) ^ k) ^ j * ‖iteratedFDeriv ℝ j ψhat (((2 : ℝ) ^ k) • ζ)‖ ≤
          B * (if k ≤ 0 then ((2 : ℝ) ^ k) ^ ((d : ℝ) + 2)
               else ((2 : ℝ) ^ k) ^ (-((d : ℝ) + 2))) := by
    intro j
    by_cases hj : j ≤ d + 1
    · obtain ⟨B, hB_nn, hB⟩ := hψhat_scale_bound j hj
      exact ⟨B, hB_nn, fun _ => hB⟩
    · exact ⟨0, le_rfl, fun h => absurd h hj⟩
  choose B_sc hBsc_nn hBsc using hB_all
  obtain ⟨Mη0, hMη0_nn, hMη0⟩ : ∃ M : ℝ, 0 ≤ M ∧ ∀ ζ ∈ K_0, ‖η ‖ζ‖‖ ≤ M := by
    obtain ⟨M, hM⟩ := hK0_cpt.exists_bound_of_continuousOn hη_rad_sm.continuous.continuousOn
    exact ⟨max M 0, le_max_right _ _, fun ζ hζ => (hM ζ hζ).trans (le_max_left _ _)⟩
  let C_hi : Fin d → ℝ := fun i =>
    ∑ j ∈ Finset.range (d + 2), ((d + 1).choose j : ℝ) * Mη i (d + 1 - j) * B_sc j
  have hChi_nn : ∀ i : Fin d, 0 ≤ C_hi i := fun i =>
    Finset.sum_nonneg fun j _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hMη_nn i _)) (hBsc_nn j)
  let C_pt : ℝ :=
    2 ^ (d + 1) * (Mη0 * B_sc 0 * V0 +
      (d : ℝ) ^ (d + 1) * ∑ i : Fin d, (2 * Real.pi)⁻¹ ^ (d + 1) * (C_hi i * V0)) + 1
  have hCpt_pos : 0 < C_pt := by
    have h1 : 0 ≤ Mη0 * B_sc 0 * V0 := mul_nonneg (mul_nonneg hMη0_nn (hBsc_nn 0)) hV0_nn
    have h2 : 0 ≤ ∑ i : Fin d, (2 * Real.pi)⁻¹ ^ (d + 1) * (C_hi i * V0) :=
      Finset.sum_nonneg fun i _ => mul_nonneg (by positivity) (mul_nonneg (hChi_nn i) hV0_nn)
    positivity
  have hint_dec : Integrable (fun x : Space d => (1 + ‖x‖) ^ (-((d : ℝ) + 1))) volume := by
    have h1 := integrable_one_add_norm (E := Space d) (μ := volume) (r := (d : ℝ) + 1) (by
      have hdim : Module.finrank ℝ (Space d) = d := by simp [Space]
      rw [hdim]; linarith)
    exact h1.congr (ae_of_all _ fun x => by simp [Real.rpow_neg (by positivity : (0 : ℝ) ≤ 1 + ‖x‖)])
  let I_d : ℝ := ∫ x : Space d, (1 + ‖x‖) ^ (-((d : ℝ) + 1))
  have hId_nn : 0 ≤ I_d := integral_nonneg fun x => Real.rpow_nonneg (by positivity) _
  refine ⟨C_pt * I_d + 1, by positivity, fun k => ?_⟩
  set lam : ℝ := (2 : ℝ) ^ k
  have hlam_pos : 0 < lam := zpow_pos two_pos k
  set A_k : ℝ := if k ≤ 0 then lam ^ ((d : ℝ) + 2) else lam ^ (-((d : ℝ) + 2))
  have hAk_pos : 0 < A_k := by
    dsimp only [A_k]; split_ifs <;> exact Real.rpow_pos_of_pos hlam_pos _
  let gk_sc : Space d → ℂ := fun ζ => η ‖ζ‖ * ψhat (lam • ζ)
  have hgk_sm : ContDiff ℝ (∞ : WithTop ℕ∞) gk_sc :=
    hη_rad_sm.mul (hψhat_sm.comp (contDiff_id.const_smul lam))
  have hgk_cpt : HasCompactSupport gk_sc :=
    hη_rad_cpt.of_isClosed_subset (isClosed_tsupport _) (closure_mono fun ζ hζ h0 => hζ (by simp [gk_sc, h0]))
  have hscale_pt : ∀ x : Space d,
      invFourierTransform (fun ξ : Space d => η ((2 : ℝ) ^ (-k) * ‖ξ‖) * ψhat ξ) x =
        ((lam ^ d : ℝ) : ℂ) * invFourierTransform gk_sc (lam • x) := by
    intro x
    unfold invFourierTransform
    have heq : (fun ξ : Space d => η ((2 : ℝ) ^ (-k) * ‖ξ‖) * ψhat ξ * ePhase (inner ℝ x ξ)) =
        fun ξ => (fun ζ => gk_sc ζ * ePhase (inner ℝ (lam • x) ζ)) (lam⁻¹ • ξ) := by
      funext ξ
      dsimp only [gk_sc]
      rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hlam_pos).le, smul_inv_smul₀ hlam_pos.ne',
          real_inner_smul_left, real_inner_smul_right, ← mul_assoc, mul_inv_cancel₀ hlam_pos.ne', one_mul]
      congr 2; rw [zpow_neg]
    rw [heq, Measure.integral_comp_smul_of_nonneg (μ := volume)
      (fun ζ : Space d => gk_sc ζ * ePhase (inner ℝ (lam • x) ζ)) lam⁻¹]
    · have hfin : Module.finrank ℝ (Space d) = d := by simp [Space]
      rw [hfin, inv_pow, inv_inv, Complex.real_smul]
    · exact (inv_pos.mpr hlam_pos).le
  have hlhs_eq :
      ∫⁻ x : Space d,
        ENNReal.ofReal
          ‖invFourierTransform
            (fun ξ : Space d => η ((2 : ℝ) ^ (-k) * ‖ξ‖) * ψhat ξ) x‖ =
      ∫⁻ y : Space d, ENNReal.ofReal ‖invFourierTransform gk_sc y‖ := by
    have hfun : (fun x : Space d => ENNReal.ofReal
        ‖invFourierTransform (fun ξ : Space d => η ((2 : ℝ) ^ (-k) * ‖ξ‖) * ψhat ξ) x‖) =
        fun x => ENNReal.ofReal (lam ^ d) * ENNReal.ofReal ‖invFourierTransform gk_sc (lam • x)‖ := by
      funext x
      rw [hscale_pt x, norm_mul, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg hlam_pos.le d),
          ENNReal.ofReal_mul (pow_nonneg hlam_pos.le d)]
    rw [hfun, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hmeas_g : Measurable (fun y : Space d => ENNReal.ofReal ‖invFourierTransform gk_sc y‖) :=
      ENNReal.continuous_ofReal.measurable.comp
        (invFourierTransform_continuous_and_bound hgk_sm.continuous hgk_cpt).1.norm.measurable
    have hmap := lintegral_map hmeas_g (continuous_const_smul lam).measurable (μ := volume)
    rw [map_smul_volume hlam_pos, lintegral_smul_measure, smul_eq_mul] at hmap
    rw [← hmap, ← mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg hlam_pos.le d),
        inv_pow, mul_inv_cancel₀ (pow_pos hlam_pos d).ne', ENNReal.ofReal_one, one_mul]
  rw [hlhs_eq]
  have hC0 : ∀ y : Space d, ‖invFourierTransform gk_sc y‖ ≤ Mη0 * B_sc 0 * V0 * A_k := by
    intro y
    unfold invFourierTransform
    calc ‖∫ ζ : Space d, gk_sc ζ * ePhase (inner ℝ y ζ)‖
        ≤ ∫ ζ : Space d, ‖gk_sc ζ * ePhase (inner ℝ y ζ)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ ζ : Space d, K_0.indicator (fun _ => Mη0 * B_sc 0 * A_k) ζ := by
          refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
            ((integrable_indicator_iff hK0_cpt.measurableSet).mpr
              (integrableOn_const (hs := hvol_K0.ne))) (ae_of_all _ fun ζ => ?_)
          dsimp only [gk_sc]
          rw [norm_mul, norm_mul, norm_ePhase, mul_one]
          by_cases hζ : ζ ∈ K_0
          · simp only [Set.indicator_apply, if_pos hζ]
            have h1 := hMη0 ζ hζ
            have h2 := hBsc 0 (by omega) k ζ hζ
            rw [pow_zero, one_mul, norm_iteratedFDeriv_zero] at h2
            calc ‖η ‖ζ‖‖ * ‖ψhat (lam • ζ)‖ ≤ Mη0 * (B_sc 0 * A_k) :=
                  mul_le_mul h1 h2 (norm_nonneg _) hMη0_nn
              _ = Mη0 * B_sc 0 * A_k := by ring
          · simp only [Set.indicator_apply, if_neg hζ]
            have h0 : η ‖ζ‖ = 0 := by
              by_contra hne
              have h := hη_supp (subset_tsupport η hne)
              exact hζ ⟨h.1.le, h.2.le⟩
            simp [h0]
      _ = Mη0 * B_sc 0 * V0 * A_k := by
          rw [integral_indicator hK0_cpt.measurableSet, setIntegral_const, smul_eq_mul, Measure.real]
          dsimp only [V0]; ring
  have hCd : ∀ (i : Fin d) (y : Space d),
      |y i| ^ (d + 1) * ‖invFourierTransform gk_sc y‖ ≤
        (2 * Real.pi)⁻¹ ^ (d + 1) * (C_hi i * V0) * A_k := by
    intro i y
    let fs : SchwartzMap (Space d) ℂ := hgk_cpt.toSchwartzMap hgk_sm
    have hinner_eq : inner ℝ y (basis i) = y i := by rw [EuclideanSpace.inner_single_right]; simp
    have h1 := schwartz_fourierInv_iter_lineDeriv_norm_le_cw d (basis i) y (d + 1) fs
    rw [hinner_eq] at h1
    refine le_trans h1 ?_
    have hint_le :
        ∫ ζ : Space d,
            ‖(((fun h : SchwartzMap (Space d) ℂ => LineDeriv.lineDerivOp (basis i) h)^[d + 1] fs) :
                Space d → ℂ) ζ‖ ≤
          (C_hi i * A_k) * V0 := by
      have hpw : ∀ ζ : Space d,
          ‖(((fun h : SchwartzMap (Space d) ℂ => LineDeriv.lineDerivOp (basis i) h)^[d + 1] fs) :
              Space d → ℂ) ζ‖ ≤
            K_0.indicator (fun _ => C_hi i * A_k) ζ := by
        intro ζ
        have heq := schwartz_iter_lineDeriv_eq_iteratedDeriv_cw d (basis i) (d + 1) fs ζ 0
        rw [zero_smul, add_zero] at heq
        rw [← heq]
        by_cases hζ : ζ ∈ K_0
        · rw [Set.indicator_of_mem hζ]
          have hfn : (fun u : ℝ => (fs : Space d → ℂ) (ζ + u • basis i)) =
              fun u => η ‖ζ + u • basis i‖ * ψhat (lam • (ζ + u • basis i)) := rfl
          have hf1 : ContDiff ℝ (∞ : WithTop ℕ∞) (fun u : ℝ => η ‖ζ + u • basis i‖) :=
            hη_rad_sm.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
          have hf2 : ContDiff ℝ (∞ : WithTop ℕ∞) (fun u : ℝ => ψhat (lam • (ζ + u • basis i))) :=
            hψhat_sm.comp ((contDiff_const.add (contDiff_id.smul contDiff_const)).const_smul lam)
          rw [hfn, iteratedDeriv_mul_on isOpen_univ hf1.contDiffOn hf2.contDiffOn
            (d + 1) 0 (Set.mem_univ _)]
          dsimp only [C_hi]; rw [Finset.sum_mul]
          refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun j hj => ?_)
          have hj_le : j ≤ d + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          rw [iteratedDeriv_comp_scale_line hψhat_sm lam (basis i) j ζ,
              norm_mul, norm_mul, norm_mul, Complex.norm_natCast,
              Complex.norm_real, Real.norm_of_nonneg (pow_nonneg hlam_pos.le j)]
          have h1' := hMη i (d + 1 - j) ζ hζ
          have h2' : lam ^ j * ‖iteratedFDeriv ℝ j ψhat (lam • ζ) (fun _ => basis i)‖ ≤ B_sc j * A_k := by
            have hop : ‖iteratedFDeriv ℝ j ψhat (lam • ζ) (fun _ => basis i)‖ ≤
                ‖iteratedFDeriv ℝ j ψhat (lam • ζ)‖ := by
              have := ContinuousMultilinearMap.le_opNorm (iteratedFDeriv ℝ j ψhat (lam • ζ)) (fun _ => basis i)
              simpa [hbasis_norm] using this
            exact (mul_le_mul_of_nonneg_left hop (pow_nonneg hlam_pos.le j)).trans (hBsc j hj_le k ζ hζ)
          have hMη_nn' := hMη_nn i (d + 1 - j)
          calc ((d + 1).choose j : ℝ) * ‖iteratedDeriv (d + 1 - j) (fun u : ℝ => η ‖ζ + u • basis i‖) 0‖ *
                (lam ^ j * ‖iteratedFDeriv ℝ j ψhat (lam • ζ) (fun _ => basis i)‖)
              ≤ ((d + 1).choose j : ℝ) * Mη i (d + 1 - j) * (B_sc j * A_k) := by
                refine mul_le_mul (mul_le_mul_of_nonneg_left h1' (Nat.cast_nonneg _)) h2'
                  (mul_nonneg (pow_nonneg hlam_pos.le j) (norm_nonneg _))
                  (mul_nonneg (Nat.cast_nonneg _) hMη_nn')
            _ = ((d + 1).choose j : ℝ) * Mη i (d + 1 - j) * B_sc j * A_k := by ring
        · simp only [Set.indicator_apply, if_neg hζ]
          have h0 : iteratedDeriv (d + 1) (fun u : ℝ => (fs : Space d → ℂ) (ζ + u • basis i)) 0 = 0 := by
            by_cases hlt : ‖ζ‖ < 1 / 2
            · have hev : (fun u : ℝ => (fs : Space d → ℂ) (ζ + u • basis i)) =ᶠ[nhds (0 : ℝ)] fun _ => (0 : ℂ) := by
                have hopen : IsOpen {u : ℝ | ‖ζ + u • basis i‖ < 1 / 2} :=
                  isOpen_Iio.preimage (continuous_const.add (continuous_id.smul continuous_const)).norm
                filter_upwards [hopen.mem_nhds (by simpa using hlt)] with u hu
                have hη0 : η ‖ζ + u • basis i‖ = 0 := by
                  by_contra hne; linarith [(hη_supp (subset_tsupport η hne)).1]
                simp [fs, gk_sc, hη0]
              rw [hev.iteratedDeriv_eq]; simp [iteratedDeriv_const]
            · have hgt : 2 < ‖ζ‖ := by by_contra hle; exact hζ ⟨not_lt.mp hlt, not_lt.mp hle⟩
              have hev : (fun u : ℝ => (fs : Space d → ℂ) (ζ + u • basis i)) =ᶠ[nhds (0 : ℝ)] fun _ => (0 : ℂ) := by
                have hopen : IsOpen {u : ℝ | 2 < ‖ζ + u • basis i‖} :=
                  isOpen_Ioi.preimage (continuous_const.add (continuous_id.smul continuous_const)).norm
                filter_upwards [hopen.mem_nhds (by simpa using hgt)] with u hu
                have hη0 : η ‖ζ + u • basis i‖ = 0 := by
                  by_contra hne; linarith [(hη_supp (subset_tsupport η hne)).2]
                simp [fs, gk_sc, hη0]
              rw [hev.iteratedDeriv_eq]; simp [iteratedDeriv_const]
          rw [h0, norm_zero]
      calc ∫ ζ : Space d,
              ‖(((fun h : SchwartzMap (Space d) ℂ => LineDeriv.lineDerivOp (basis i) h)^[d + 1] fs) :
                  Space d → ℂ) ζ‖
          ≤ ∫ ζ : Space d, K_0.indicator (fun _ => C_hi i * A_k) ζ :=
            integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
              ((integrable_indicator_iff hK0_cpt.measurableSet).mpr
                (integrableOn_const (hs := hvol_K0.ne))) (ae_of_all _ hpw)
        _ = (C_hi i * A_k) * V0 := by
            rw [integral_indicator hK0_cpt.measurableSet, setIntegral_const, smul_eq_mul, mul_comm]; rfl
    calc (2 * Real.pi)⁻¹ ^ (d + 1) *
          ∫ ζ : Space d,
            ‖(((fun h : SchwartzMap (Space d) ℂ => LineDeriv.lineDerivOp (basis i) h)^[d + 1] fs) :
                Space d → ℂ) ζ‖
        ≤ (2 * Real.pi)⁻¹ ^ (d + 1) * ((C_hi i * A_k) * V0) :=
          mul_le_mul_of_nonneg_left hint_le (by positivity)
      _ = (2 * Real.pi)⁻¹ ^ (d + 1) * (C_hi i * V0) * A_k := by ring
  have hpt : ∀ y : Space d,
      ‖invFourierTransform gk_sc y‖ ≤ C_pt * A_k * (1 + ‖y‖) ^ (-((d : ℝ) + 1)) := by
    intro y
    have h1y : 0 < 1 + ‖y‖ := by positivity
    have hnorm_coord : ‖y‖ ^ (d + 1) ≤ (d : ℝ) ^ (d + 1) * ∑ i : Fin d, |y i| ^ (d + 1) := by
      have hd0 : d ≠ 0 := by omega
      have hle_sum : ‖y‖ ≤ ∑ i : Fin d, |y i| := by
        rw [EuclideanSpace.norm_eq]
        have hsq : ∑ i : Fin d, ‖y i‖ ^ 2 ≤ (∑ i : Fin d, |y i|) ^ 2 := by
          rw [sq, Finset.sum_mul_sum]
          have hdiag : ∑ i : Fin d, ‖y i‖ ^ 2 = ∑ i : Fin d, |y i| * |y i| :=
            Finset.sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq]
          rw [hdiag]
          exact Finset.sum_le_sum fun i hi =>
            Finset.single_le_sum (f := fun j : Fin d => |y i| * |y j|)
              (fun j _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)) hi
        exact Real.sqrt_le_iff.mpr ⟨Finset.sum_nonneg fun _ _ => abs_nonneg _, hsq⟩
      obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ (fun i : Fin d => |y i|)
        (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hd0)))
      have h1 : ‖y‖ ≤ (d : ℝ) * |y i₀| := by
        calc ‖y‖ ≤ ∑ i : Fin d, |y i| := hle_sum
          _ ≤ ∑ _ : Fin d, |y i₀| := Finset.sum_le_sum fun i hi => hi₀ i hi
          _ = (d : ℝ) * |y i₀| := by simp
      calc ‖y‖ ^ (d + 1) ≤ ((d : ℝ) * |y i₀|) ^ (d + 1) := pow_le_pow_left₀ (norm_nonneg y) h1 _
        _ = (d : ℝ) ^ (d + 1) * |y i₀| ^ (d + 1) := mul_pow _ _ _
        _ ≤ (d : ℝ) ^ (d + 1) * ∑ i : Fin d, |y i| ^ (d + 1) :=
            mul_le_mul_of_nonneg_left
              (Finset.single_le_sum (f := fun i : Fin d => |y i| ^ (d + 1))
                (fun i _ => pow_nonneg (abs_nonneg _) _) (Finset.mem_univ i₀)) (by positivity)
    have hpow : (1 + ‖y‖) ^ (d + 1) ≤ 2 ^ (d + 1) * (1 + ‖y‖ ^ (d + 1)) := by
      have hmax : 1 + ‖y‖ ≤ 2 * max 1 ‖y‖ := by linarith [le_max_left (1 : ℝ) ‖y‖, le_max_right (1 : ℝ) ‖y‖]
      calc (1 + ‖y‖) ^ (d + 1) ≤ (2 * max 1 ‖y‖) ^ (d + 1) := pow_le_pow_left₀ h1y.le hmax _
        _ = 2 ^ (d + 1) * (max 1 ‖y‖) ^ (d + 1) := mul_pow _ _ _
        _ ≤ 2 ^ (d + 1) * (1 + ‖y‖ ^ (d + 1)) := by
            gcongr
            rcases le_total 1 ‖y‖ with hle | hle
            · rw [max_eq_right hle]; linarith
            · rw [max_eq_left hle, one_pow]; linarith [pow_nonneg (norm_nonneg y) (d + 1)]
    rw [show -((d : ℝ) + 1) = -(((d + 1 : ℕ) : ℝ)) by push_cast; ring,
        Real.rpow_neg h1y.le, Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ (pow_pos h1y (d + 1))]
    set Ky := ‖invFourierTransform gk_sc y‖
    have hsum_hi : ‖y‖ ^ (d + 1) * Ky ≤
        (d : ℝ) ^ (d + 1) * (∑ i : Fin d, (2 * Real.pi)⁻¹ ^ (d + 1) * (C_hi i * V0)) * A_k := by
      calc ‖y‖ ^ (d + 1) * Ky
          ≤ ((d : ℝ) ^ (d + 1) * ∑ i : Fin d, |y i| ^ (d + 1)) * Ky :=
            mul_le_mul_of_nonneg_right hnorm_coord (norm_nonneg _)
        _ = (d : ℝ) ^ (d + 1) * ∑ i : Fin d, |y i| ^ (d + 1) * Ky := by rw [mul_assoc, Finset.sum_mul]
        _ ≤ (d : ℝ) ^ (d + 1) * ∑ i : Fin d, (2 * Real.pi)⁻¹ ^ (d + 1) * (C_hi i * V0) * A_k :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hCd i y) (by positivity)
        _ = (d : ℝ) ^ (d + 1) * (∑ i : Fin d, (2 * Real.pi)⁻¹ ^ (d + 1) * (C_hi i * V0)) * A_k := by
            rw [← Finset.sum_mul]; ring
    calc Ky * (1 + ‖y‖) ^ (d + 1)
        ≤ Ky * (2 ^ (d + 1) * (1 + ‖y‖ ^ (d + 1))) := mul_le_mul_of_nonneg_left hpow (norm_nonneg _)
      _ = 2 ^ (d + 1) * (Ky + ‖y‖ ^ (d + 1) * Ky) := by ring
      _ ≤ 2 ^ (d + 1) * (Mη0 * B_sc 0 * V0 * A_k +
            (d : ℝ) ^ (d + 1) * (∑ i : Fin d, (2 * Real.pi)⁻¹ ^ (d + 1) * (C_hi i * V0)) * A_k) := by
          gcongr; exact hC0 y
      _ = (2 ^ (d + 1) * (Mη0 * B_sc 0 * V0 +
            (d : ℝ) ^ (d + 1) * ∑ i : Fin d, (2 * Real.pi)⁻¹ ^ (d + 1) * (C_hi i * V0))) * A_k := by ring
      _ ≤ C_pt * A_k := by gcongr; dsimp only [C_pt]; linarith
  have hle : ∫⁻ y : Space d, ENNReal.ofReal ‖invFourierTransform gk_sc y‖ ≤
      ENNReal.ofReal (C_pt * A_k) * ∫⁻ y : Space d, ENNReal.ofReal ((1 + ‖y‖) ^ (-((d : ℝ) + 1))) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun y => ?_
    rw [← ENNReal.ofReal_mul (mul_nonneg hCpt_pos.le hAk_pos.le)]
    exact ENNReal.ofReal_le_ofReal (hpt y)
  refine le_trans hle ?_
  rw [← ofReal_integral_eq_lintegral_ofReal hint_dec (ae_of_all _ fun y => Real.rpow_nonneg (by positivity) _),
      ← ENNReal.ofReal_mul (mul_nonneg hCpt_pos.le hAk_pos.le)]
  refine ENNReal.ofReal_le_ofReal ?_
  nlinarith

private lemma map_mul_volume_Ioi {c : ℝ} (hc : 0 < c) :
    Measure.map (fun r : ℝ => c * r) (volume.restrict (Ioi (0 : ℝ))) =
      ENNReal.ofReal c⁻¹ • volume.restrict (Ioi (0 : ℝ)) := by
  refine Measure.ext fun s hs => ?_
  have hmeas : Measurable (fun r : ℝ => c * r) := (continuous_const.mul continuous_id).measurable
  rw [Measure.map_apply hmeas hs, Measure.smul_apply, smul_eq_mul,
      Measure.restrict_apply (hmeas hs), Measure.restrict_apply hs]
  have hpre : (fun r : ℝ => c * r) ⁻¹' s ∩ Ioi (0 : ℝ) = c⁻¹ • (s ∩ Ioi (0 : ℝ)) := by
    ext r
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioi, Set.mem_smul_set, smul_eq_mul]
    constructor
    · rintro ⟨hr_s, hr_pos⟩
      exact ⟨c * r, ⟨hr_s, mul_pos hc hr_pos⟩, by field_simp [hc.ne']⟩
    · rintro ⟨y, ⟨hy_s, hy_pos⟩, rfl⟩
      exact ⟨by convert hy_s using 1; field_simp [hc.ne'], mul_pos (inv_pos.mpr hc) hy_pos⟩
  rw [hpre, Measure.addHaar_smul_of_nonneg volume (inv_nonneg.mpr hc.le) (s ∩ Ioi (0 : ℝ)),
      Module.finrank_self, pow_one]

private lemma invFourierTransform_scale {d : ℕ}
    {χ : ℝ → ℂ} (hχ_smooth : ContDiff ℝ (∞ : WithTop ℕ∞) χ)
    {lam : ℝ} (hlam : 0 < lam) (w : Space d) :
    invFourierTransform (fun ξ : Space d => χ (‖ξ‖ / lam)) w =
      (lam ^ d) • invFourierTransform (fun η : Space d => χ ‖η‖) (lam • w) := by
  unfold invFourierTransform
  let f : Space d → ℂ := fun η => χ ‖η‖ * ePhase (inner ℝ (lam • w) η)
  have hf_sm : StronglyMeasurable f :=
    ((hχ_smooth.continuous.comp continuous_norm).mul
      (continuous_ePhase.comp (continuous_const.inner continuous_id))).stronglyMeasurable
  have heq : (fun ξ : Space d => χ (‖ξ‖ / lam) * ePhase (inner ℝ w ξ)) =
      fun ξ => f (lam⁻¹ • ξ) := by
    funext ξ
    dsimp only [f]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hlam), inv_mul_eq_div,
        real_inner_smul_left, real_inner_smul_right]
    congr 2
    field_simp [hlam.ne']
  rw [heq]
  have hmap := integral_map_of_stronglyMeasurable (continuous_const_smul lam⁻¹).measurable hf_sm (μ := volume)
  rw [map_smul_volume (inv_pos.mpr hlam), inv_inv] at hmap
  change ∫ ξ : Space d, f (lam⁻¹ • ξ) = (lam ^ d) • ∫ η : Space d, f η
  rw [← hmap, integral_ofReal_smul_measure (pow_nonneg hlam.le d) f]

private lemma smoothedSphereMeasure_scale {d : ℕ} (hd : 3 ≤ d)
    {χ : ℝ → ℂ} (hχ_smooth : ContDiff ℝ (∞ : WithTop ℕ∞) χ)
    (hχ_cpt : HasCompactSupport χ) (hχ_supp : tsupport χ ⊆ Ioi (0 : ℝ))
    {lam : ℝ} (hlam : 0 < lam) {y x : Space d} {r : ℝ} (hr : 0 < r) :
    smoothedSphereMeasure (fun ρ => χ (ρ / lam)) (y, r) x =
      lam • smoothedSphereMeasure χ (lam • y, lam * r) (lam • x) := by
  have hχlam_sm : ContDiff ℝ (∞ : WithTop ℕ∞) (fun ρ => χ (ρ / lam)) :=
    hχ_smooth.comp (contDiff_id.div_const lam)
  obtain ⟨a, b, ha, _, hχ_Ioo⟩ := exists_Ioo_bounds_of_compact_subset_Ioi hχ_cpt hχ_supp
  have hχlam_Icc : tsupport (fun ρ => χ (ρ / lam)) ⊆ Icc (lam * a) (lam * b) := by
    refine closure_minimal ?_ isClosed_Icc
    intro ρ hρ
    have hmem : ρ / lam ∈ Ioo a b := hχ_Ioo (subset_tsupport χ hρ)
    exact ⟨by rw [mul_comm]; exact (le_div_iff₀ hlam).mp hmem.1.le,
      by rw [mul_comm]; exact (div_le_iff₀ hlam).mp hmem.2.le⟩
  have hχlam_cpt : HasCompactSupport (fun ρ => χ (ρ / lam)) :=
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) hχlam_Icc
  have hχlam_supp : tsupport (fun ρ => χ (ρ / lam)) ⊆ Ioi (0 : ℝ) :=
    hχlam_Icc.trans fun ρ hρ => lt_of_lt_of_le (mul_pos hlam ha) hρ.1
  rw [smoothedSphereMeasure_eq_sphere_integral hχlam_sm hχlam_cpt hχlam_supp hr.le x,
      smoothedSphereMeasure_eq_sphere_integral hχ_smooth hχ_cpt hχ_supp (mul_pos hlam hr).le (lam • x)]
  have hinner : ∀ u : Metric.sphere (0 : Space d) 1,
      invFourierTransform (fun ξ : Space d => χ (‖ξ‖ / lam)) (x - y - r • (u : Space d)) =
        (lam ^ d) • invFourierTransform (fun η : Space d => χ ‖η‖)
          (lam • x - lam • y - (lam * r) • (u : Space d)) := by
    intro u
    rw [invFourierTransform_scale hχ_smooth hlam, smul_sub, smul_sub, mul_smul]
  simp_rw [hinner]
  rw [integral_smul, smul_smul, smul_smul]
  congr 1
  have hlam_pow : lam ^ d = lam * lam ^ (d - 1) := by
    have h : d = (d - 1) + 1 := by omega
    conv_lhs => rw [h]
    rw [pow_succ']
  rw [hlam_pow, mul_pow]
  ring

private lemma scaled_cont_annular_bound {d : ℕ} (hd : 3 ≤ d) {p : ℝ} (hp1 : 1 < p)
    {χ : ℝ → ℂ} (hχ_smooth : ContDiff ℝ (∞ : WithTop ℕ∞) χ)
    (hχ_cpt : HasCompactSupport χ) (hχ_supp : tsupport χ ⊆ Ioi (0 : ℝ))
    {C_χ : ℝ} (hC_χ : 0 < C_χ)
    (hCont_χ : ∀ (h : Space d × ℝ → ℂ),
      AEStronglyMeasurable h (volume.prod volume) →
      (∃ M R₁ R₂ : ℝ, 0 < R₁ ∧ R₁ < R₂ ∧
        (∀ z, ‖h z‖ ≤ M) ∧
        (∀ y r, h (y, r) ≠ 0 → ‖y‖ ≤ R₂ ∧ r ∈ Icc R₁ R₂)) →
      eLpNorm (fun x : Space d =>
          ∫ r in Ioi (0 : ℝ), ∫ y : Space d, h (y, r) * smoothedSphereMeasure χ (y, r) x)
          (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal C_χ *
          (∫⁻ r in Ioi (0 : ℝ),
            ENNReal.ofReal (r ^ (d - 1)) *
              ∫⁻ y : Space d, (ENNReal.ofReal ‖h (y, r)‖) ^ p) ^ (1 / p))
    (lam : ℝ) (hlam : 0 < lam)
    (h : Space d × ℝ → ℂ)
    (hh_meas : AEStronglyMeasurable h (volume.prod volume))
    (hh_supp : ∃ M R₁ R₂ : ℝ, 0 < R₁ ∧ R₁ < R₂ ∧
      (∀ z, ‖h z‖ ≤ M) ∧
      (∀ y r, h (y, r) ≠ 0 → ‖y‖ ≤ R₂ ∧ r ∈ Icc R₁ R₂)) :
    eLpNorm (fun x : Space d =>
        ∫ r in Ioi (0 : ℝ),
          ∫ y : Space d, h (y, r) * smoothedSphereMeasure (fun ρ => χ (ρ / lam)) (y, r) x)
        (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal (C_χ * lam ^ (-(d : ℝ) + (d : ℝ) / p)) *
        (∫⁻ r in Ioi (0 : ℝ),
          ENNReal.ofReal (r ^ (d - 1)) *
            ∫⁻ y : Space d, (ENNReal.ofReal ‖h (y, r)‖) ^ p) ^ (1 / p) := by
  classical
  have hp0 : 0 < p := by linarith
  have hp0_e : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  have hp_top_e : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  rcases hh_supp with ⟨M, R₁, R₂, hR₁_pos, hR₁₂, hM, hsupp⟩
  let M₀ : ℝ := max M 0
  let h' : Space d × ℝ → ℂ := hh_meas.mk h
  have hh'_sm : StronglyMeasurable h' := hh_meas.stronglyMeasurable_mk
  have hh'_ae : h =ᵐ[volume.prod volume] h' := hh_meas.ae_eq_mk
  let E_supp : Set (Space d × ℝ) :=
    {z : Space d × ℝ | ‖z.1‖ ≤ R₂ ∧ z.2 ∈ Icc R₁ R₂ ∧ ‖h' z‖ ≤ M}
  have hE_meas : MeasurableSet E_supp :=
    (measurableSet_Iic.preimage (continuous_norm.comp continuous_fst).measurable).inter
      ((measurableSet_Icc.preimage continuous_snd.measurable).inter
        (measurableSet_Iic.preimage (continuous_norm.measurable.comp hh'_sm.measurable)))
  let h₀ : Space d × ℝ → ℂ := E_supp.indicator h'
  have hh₀_sm : StronglyMeasurable h₀ := hh'_sm.indicator hE_meas
  have hh₀_ae : h =ᵐ[volume.prod volume] h₀ := by
    filter_upwards [hh'_ae] with z hz
    by_cases hz0 : h z = 0
    · have h'0 : h' z = 0 := by rw [← hz, hz0]
      simp [h₀, Set.indicator_apply, hz0, h'0]
    · have hs := hsupp z.1 z.2 hz0
      have hmem : z ∈ E_supp := ⟨hs.1, hs.2, by rw [← hz]; exact hM z⟩
      simp [h₀, Set.indicator_apply, hmem, hz]
  have hae_r_y : ∀ᵐ r ∂volume, ∀ᵐ y ∂volume, h (y, r) = h₀ (y, r) := ae_prod_swap_eq hh₀_ae
  let h_lam : Space d × ℝ → ℂ := fun p => h₀ (lam⁻¹ • p.1, lam⁻¹ * p.2)
  have hhlam_sm : StronglyMeasurable h_lam :=
    hh₀_sm.comp_measurable
      (((continuous_const_smul lam⁻¹).comp continuous_fst).prodMk
        (continuous_const.mul continuous_snd)).measurable
  have hhlam_supp : ∃ M' R₁' R₂' : ℝ, 0 < R₁' ∧ R₁' < R₂' ∧
      (∀ z, ‖h_lam z‖ ≤ M') ∧ (∀ y r, h_lam (y, r) ≠ 0 → ‖y‖ ≤ R₂' ∧ r ∈ Icc R₁' R₂') := by
    refine ⟨M₀, lam * R₁, lam * R₂, mul_pos hlam hR₁_pos, mul_lt_mul_of_pos_left hR₁₂ hlam, ?_, ?_⟩
    · intro z
      simp only [h_lam, h₀, Set.indicator_apply]
      split_ifs with hz
      · exact le_trans hz.2.2 (le_max_left M 0)
      · rw [norm_zero]; exact le_max_right M 0
    · intro y r hne
      have hmem : (lam⁻¹ • y, lam⁻¹ * r) ∈ E_supp := by
        by_contra hnot
        exact hne (by simp [h_lam, h₀, Set.indicator_apply, hnot])
      have hy : ‖lam⁻¹ • y‖ ≤ R₂ := hmem.1
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hlam), inv_mul_eq_div,
          div_le_iff₀ hlam] at hy
      have hr1 : R₁ ≤ lam⁻¹ * r := hmem.2.1.1
      have hr2 : lam⁻¹ * r ≤ R₂ := hmem.2.1.2
      rw [inv_mul_eq_div, le_div_iff₀ hlam] at hr1
      rw [inv_mul_eq_div, div_le_iff₀ hlam] at hr2
      exact ⟨by linarith, ⟨by linarith, by linarith⟩⟩
  let Kform : Param d × Space d → ℂ := fun z =>
    (z.1.2 ^ (d - 1)) •
      ∫ u : Metric.sphere (0 : Space d) 1,
        invFourierTransform (fun ξ : Space d => χ ‖ξ‖) (z.2 - z.1.1 - z.1.2 • (u : Space d))
        ∂(volume : Measure (Space d)).toSphere
  have hKform_cont : Continuous Kform :=
    smoothedSphereMeasure_formula_continuous hχ_smooth hχ_cpt hχ_supp
  let H : Space d → ℂ := fun x' =>
    ∫ r' in Ioi (0 : ℝ), ∫ y' : Space d, h_lam (y', r') * Kform ((y', r'), x')
  have hH_sm : StronglyMeasurable H := by
    have h1 : StronglyMeasurable (fun q : (Space d × ℝ) × Space d =>
        h_lam (q.2, q.1.2) * Kform ((q.2, q.1.2), q.1.1)) :=
      (hhlam_sm.comp_measurable
        (continuous_snd.prodMk (continuous_snd.comp continuous_fst)).measurable).mul
      (hKform_cont.comp
        ((continuous_snd.prodMk (continuous_snd.comp continuous_fst)).prodMk
          (continuous_fst.comp continuous_fst))).stronglyMeasurable
    exact h1.integral_prod_right'.integral_prod_right'
  have hH_eq : ∀ x' : Space d,
      H x' = ∫ r' in Ioi (0 : ℝ), ∫ y' : Space d, h_lam (y', r') * smoothedSphereMeasure χ (y', r') x' := by
    intro x'
    refine setIntegral_congr_fun measurableSet_Ioi fun r' hr' => ?_
    congr 1; funext y'
    rw [smoothedSphereMeasure_eq_sphere_integral hχ_smooth hχ_cpt hχ_supp (Set.mem_Ioi.mp hr').le x']
  have hscale_pt : ∀ x : Space d,
      (∫ r in Ioi (0 : ℝ),
        ∫ y : Space d, h (y, r) * smoothedSphereMeasure (fun ρ => χ (ρ / lam)) (y, r) x) =
      (lam⁻¹ ^ d) • H (lam • x) := by
    intro x
    have hstep1 :
        (∫ r in Ioi (0 : ℝ),
          ∫ y : Space d, h (y, r) * smoothedSphereMeasure (fun ρ => χ (ρ / lam)) (y, r) x) =
        ∫ r in Ioi (0 : ℝ),
          ∫ y : Space d, h₀ (y, r) * (lam • Kform ((lam • y, lam * r), lam • x)) := by
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_of_ae hae_r_y, ae_restrict_mem measurableSet_Ioi] with r hr_y hr_pos
      refine integral_congr_ae ?_
      filter_upwards [hr_y] with y hy
      rw [hy, smoothedSphereMeasure_scale hd hχ_smooth hχ_cpt hχ_supp hlam hr_pos,
          smoothedSphereMeasure_eq_sphere_integral hχ_smooth hχ_cpt hχ_supp
            (mul_pos hlam hr_pos).le (lam • x)]
    rw [hstep1]
    have hinner : ∀ r : ℝ,
        (∫ y : Space d, h₀ (y, r) * (lam • Kform ((lam • y, lam * r), lam • x))) =
          (lam⁻¹ ^ d * lam) •
            ∫ y' : Space d, h_lam (y', lam * r) * Kform ((y', lam * r), lam • x) := by
      intro r
      let F_r : Space d → ℂ := fun y' => h_lam (y', lam * r) * Kform ((y', lam * r), lam • x)
      have hFr_sm : StronglyMeasurable F_r :=
        (hhlam_sm.comp_measurable (continuous_id.prodMk continuous_const).measurable).mul
          (hKform_cont.comp ((continuous_id.prodMk continuous_const).prodMk continuous_const)).stronglyMeasurable
      have hcongr_y : (fun y : Space d => h₀ (y, r) * (lam • Kform ((lam • y, lam * r), lam • x))) =
          fun y => lam • F_r (lam • y) := by
        funext y
        dsimp only [F_r, h_lam]
        rw [inv_smul_smul₀ hlam.ne', inv_mul_cancel_left₀ hlam.ne', mul_smul_comm]
      rw [hcongr_y, integral_smul]
      have hmap := integral_map_of_stronglyMeasurable (continuous_const_smul lam).measurable hFr_sm (μ := volume)
      rw [map_smul_volume hlam] at hmap
      rw [← hmap, integral_ofReal_smul_measure (pow_nonneg (inv_nonneg.mpr hlam.le) d) F_r,
          smul_smul, mul_comm]
    simp_rw [hinner]
    rw [integral_smul]
    let G_x : ℝ → ℂ := fun r' => ∫ y' : Space d, h_lam (y', r') * Kform ((y', r'), lam • x)
    have hGx_sm : StronglyMeasurable G_x := by
      have hjoint : StronglyMeasurable (fun q : ℝ × Space d =>
          h_lam (q.2, q.1) * Kform ((q.2, q.1), lam • x)) :=
        (hhlam_sm.comp_measurable (continuous_snd.prodMk continuous_fst).measurable).mul
          (hKform_cont.comp ((continuous_snd.prodMk continuous_fst).prodMk continuous_const)).stronglyMeasurable
      exact hjoint.integral_prod_right'
    have hmul_meas : Measurable (fun r : ℝ => lam * r) :=
      (continuous_const.mul continuous_id).measurable
    have hmap_r := integral_map_of_stronglyMeasurable hmul_meas
      hGx_sm (μ := volume.restrict (Ioi (0 : ℝ)))
    rw [map_mul_volume_Ioi hlam] at hmap_r
    change (lam⁻¹ ^ d * lam) • ∫ r in Ioi (0 : ℝ), G_x (lam * r) = (lam⁻¹ ^ d) • ∫ r' in Ioi (0 : ℝ), G_x r'
    rw [← hmap_r, integral_ofReal_smul_measure (inv_nonneg.mpr hlam.le) G_x, smul_smul]
    congr 1
    rw [mul_assoc, mul_inv_cancel₀ hlam.ne', mul_one]
  have hfun_eq :
      (fun x : Space d =>
        ∫ r in Ioi (0 : ℝ),
          ∫ y : Space d, h (y, r) * smoothedSphereMeasure (fun ρ => χ (ρ / lam)) (y, r) x) =
      fun x : Space d => (lam⁻¹ ^ d) • H (lam • x) := funext hscale_pt
  rw [hfun_eq]
  have hLHS_sm : StronglyMeasurable (fun x : Space d => (lam⁻¹ ^ d) • H (lam • x)) :=
    (hH_sm.comp_measurable (continuous_const_smul lam).measurable).const_smul (lam⁻¹ ^ d)
  have hH_enorm_meas : Measurable (fun x' : Space d => ‖H x'‖ₑ ^ p) := by
    have heq : (fun x' : Space d => ‖H x'‖ₑ ^ p) = fun x' => (ENNReal.ofReal ‖H x'‖) ^ p := by
      funext x'; rw [ofReal_norm_eq_enorm']
    rw [heq]
    exact (ENNReal.continuous_ofReal.measurable.comp (continuous_norm.measurable.comp hH_sm.measurable)).pow_const p
  have hLHS_norm :
      eLpNorm (fun x : Space d => (lam⁻¹ ^ d) • H (lam • x)) (ENNReal.ofReal p) volume =
        ENNReal.ofReal (lam ^ (-(d : ℝ) - (d : ℝ) / p)) * eLpNorm H (ENNReal.ofReal p) volume := by
    rw [eLpNorm_eq_eLpNorm' hp0_e hp_top_e hLHS_sm.aestronglyMeasurable,
        eLpNorm_eq_eLpNorm' hp0_e hp_top_e hH_sm.aestronglyMeasurable,
        ENNReal.toReal_ofReal hp0.le]
    have hpt_enorm : ∀ x : Space d,
        ‖(lam⁻¹ ^ d) • H (lam • x)‖ₑ ^ p = ENNReal.ofReal ((lam⁻¹ ^ d) ^ p) * ‖H (lam • x)‖ₑ ^ p := by
      intro x
      have hc_nn : 0 ≤ lam⁻¹ ^ d := pow_nonneg (inv_nonneg.mpr hlam.le) d
      rw [← ofReal_norm_eq_enorm', norm_smul, Real.norm_eq_abs, abs_of_nonneg hc_nn,
          ENNReal.ofReal_mul hc_nn, ENNReal.mul_rpow_of_nonneg _ _ hp0.le,
          ENNReal.ofReal_rpow_of_nonneg hc_nn hp0.le, ofReal_norm_eq_enorm']
    have hlint_map : ∫⁻ x : Space d, ‖H (lam • x)‖ₑ ^ p =
        ENNReal.ofReal (lam⁻¹ ^ d) * ∫⁻ x' : Space d, ‖H x'‖ₑ ^ p := by
      have hm := lintegral_map hH_enorm_meas (continuous_const_smul lam).measurable (μ := volume)
      rw [map_smul_volume hlam, lintegral_smul_measure] at hm
      exact hm.symm
    change (∫⁻ x : Space d, ‖(lam⁻¹ ^ d) • H (lam • x)‖ₑ ^ p) ^ (1 / p) =
      ENNReal.ofReal (lam ^ (-(d : ℝ) - (d : ℝ) / p)) * (∫⁻ x' : Space d, ‖H x'‖ₑ ^ p) ^ (1 / p)
    simp_rw [hpt_enorm]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        hlint_map, ← mul_assoc,
        ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
        ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
    congr 1
    have hc_pos : 0 < lam⁻¹ ^ d := pow_pos (inv_pos.mpr hlam) d
    rw [← ENNReal.ofReal_rpow_of_pos hc_pos, one_div, ENNReal.rpow_rpow_inv hp0.ne',
        ENNReal.ofReal_rpow_of_pos hc_pos, ← ENNReal.ofReal_mul hc_pos.le]
    congr 1
    rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg hlam.le, ← Real.rpow_mul hlam.le,
        ← Real.rpow_add hlam]
    congr 1
    ring
  have hCont_applied : eLpNorm H (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal C_χ *
        (∫⁻ r' in Ioi (0 : ℝ), ENNReal.ofReal (r' ^ (d - 1)) *
          ∫⁻ y' : Space d, (ENNReal.ofReal ‖h_lam (y', r')‖) ^ p) ^ (1 / p) := by
    have hH_fun : H = fun x' =>
        ∫ r' in Ioi (0 : ℝ), ∫ y' : Space d, h_lam (y', r') * smoothedSphereMeasure χ (y', r') x' :=
      funext hH_eq
    rw [hH_fun]
    exact hCont_χ h_lam hhlam_sm.aestronglyMeasurable hhlam_supp
  have hRHS_eq :
      (∫⁻ r' in Ioi (0 : ℝ), ENNReal.ofReal (r' ^ (d - 1)) *
          ∫⁻ y' : Space d, (ENNReal.ofReal ‖h_lam (y', r')‖) ^ p) =
        ENNReal.ofReal (lam ^ (2 * d)) *
          ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (d - 1)) *
            ∫⁻ y : Space d, (ENNReal.ofReal ‖h (y, r)‖) ^ p := by
    have hh₀_enorm : Measurable (fun z : Space d × ℝ => (ENNReal.ofReal ‖h₀ z‖) ^ p) :=
      (ENNReal.continuous_ofReal.measurable.comp (continuous_norm.measurable.comp hh₀_sm.measurable)).pow_const p
    have hinner_y : ∀ r' : ℝ,
        (∫⁻ y' : Space d, (ENNReal.ofReal ‖h_lam (y', r')‖) ^ p) =
          ENNReal.ofReal (lam ^ d) * ∫⁻ y : Space d, (ENNReal.ofReal ‖h₀ (y, lam⁻¹ * r')‖) ^ p := by
      intro r'
      have hm_y : Measurable (fun y : Space d => (ENNReal.ofReal ‖h₀ (y, lam⁻¹ * r')‖) ^ p) :=
        hh₀_enorm.comp (continuous_id.prodMk continuous_const).measurable
      have hm := lintegral_map hm_y (continuous_const_smul lam⁻¹).measurable (μ := volume)
      rw [map_smul_volume (inv_pos.mpr hlam), inv_inv, lintegral_smul_measure] at hm
      exact hm.symm
    simp_rw [hinner_y]
    let Ψ : ℝ → ℝ≥0∞ := fun r =>
      ENNReal.ofReal ((lam * r) ^ (d - 1)) *
        (ENNReal.ofReal (lam ^ d) * ∫⁻ y : Space d, (ENNReal.ofReal ‖h₀ (y, r)‖) ^ p)
    have hΨ_meas : Measurable Ψ :=
      (ENNReal.continuous_ofReal.measurable.comp ((continuous_const.mul continuous_id).pow (d - 1)).measurable).mul
        (measurable_const.mul hh₀_enorm.lintegral_prod_left')
    have hcongr_r :
        (fun r' : ℝ => ENNReal.ofReal (r' ^ (d - 1)) *
          (ENNReal.ofReal (lam ^ d) * ∫⁻ y : Space d, (ENNReal.ofReal ‖h₀ (y, lam⁻¹ * r')‖) ^ p)) =
        fun r' => Ψ (lam⁻¹ * r') := by
      funext r'
      simp only [Ψ, mul_inv_cancel_left₀ hlam.ne']
    rw [hcongr_r]
    have hmul_inv_meas : Measurable (fun r' : ℝ => lam⁻¹ * r') :=
      (continuous_const.mul continuous_id).measurable
    have hm_r := lintegral_map hΨ_meas hmul_inv_meas
      (μ := volume.restrict (Ioi (0 : ℝ)))
    rw [map_mul_volume_Ioi (inv_pos.mpr hlam), inv_inv, lintegral_smul_measure] at hm_r
    rw [← hm_r]
    have hΨ_factor : ∀ r : ℝ, 0 < r →
        Ψ r = ENNReal.ofReal (lam ^ (d - 1) * lam ^ d) *
          (ENNReal.ofReal (r ^ (d - 1)) * ∫⁻ y : Space d, (ENNReal.ofReal ‖h₀ (y, r)‖) ^ p) := by
      intro r hr
      dsimp only [Ψ]
      rw [mul_pow, ENNReal.ofReal_mul (pow_nonneg hlam.le _),
          ENNReal.ofReal_mul (pow_nonneg hlam.le _)]
      ring
    have hstep :
        ∫⁻ r in Ioi (0 : ℝ), Ψ r =
          ENNReal.ofReal (lam ^ (d - 1) * lam ^ d) *
            ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (d - 1)) *
              ∫⁻ y : Space d, (ENNReal.ofReal ‖h₀ (y, r)‖) ^ p := by
      have hae_eq : Ψ =ᵐ[volume.restrict (Ioi (0 : ℝ))]
          fun r => ENNReal.ofReal (lam ^ (d - 1) * lam ^ d) *
            (ENNReal.ofReal (r ^ (d - 1)) * ∫⁻ y : Space d, (ENNReal.ofReal ‖h₀ (y, r)‖) ^ p) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
        exact hΨ_factor r hr
      rw [lintegral_congr_ae hae_eq]
      exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    rw [hstep, smul_eq_mul, ← mul_assoc, ← ENNReal.ofReal_mul hlam.le]
    have hpow_2d : lam * (lam ^ (d - 1) * lam ^ d) = lam ^ (2 * d) := by
      have hd1 : d = (d - 1) + 1 := by omega
      have h2d : 2 * d = 1 + (d - 1) + d := by omega
      rw [h2d, pow_add, pow_add, pow_one, mul_assoc]
    rw [hpow_2d]
    congr 1
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae hae_r_y] with r hr_y
    congr 1
    refine lintegral_congr_ae ?_
    filter_upwards [hr_y] with y hy
    rw [hy]
  rw [hLHS_norm]
  refine le_trans (mul_le_mul' le_rfl hCont_applied) ?_
  rw [hRHS_eq, ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ENNReal.ofReal_rpow_of_pos (pow_pos hlam (2 * d)), ← mul_assoc, ← mul_assoc]
  refine mul_le_mul' (le_of_eq ?_) le_rfl
  have h1_nn : 0 ≤ lam ^ (-(d : ℝ) - (d : ℝ) / p) := (Real.rpow_pos_of_pos hlam _).le
  have h2_nn : 0 ≤ lam ^ (-(d : ℝ) - (d : ℝ) / p) * C_χ := mul_nonneg h1_nn hC_χ.le
  rw [← ENNReal.ofReal_mul h1_nn, ← ENNReal.ofReal_mul h2_nn]
  congr 1
  have hexp : lam ^ (-(d : ℝ) - (d : ℝ) / p) * (lam ^ (2 * d)) ^ (1 / p) =
      lam ^ (-(d : ℝ) + (d : ℝ) / p) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hlam.le, ← Real.rpow_add hlam]
    congr 1
    push_cast
    ring
  calc lam ^ (-(d : ℝ) - (d : ℝ) / p) * C_χ * (lam ^ (2 * d)) ^ (1 / p)
      = C_χ * (lam ^ (-(d : ℝ) - (d : ℝ) / p) * (lam ^ (2 * d)) ^ (1 / p)) := by ring
    _ = C_χ * lam ^ (-(d : ℝ) + (d : ℝ) / p) := by rw [hexp]

private lemma integral_sphereMeasure_eq_toSphere {d : ℕ} (r : ℝ)
    {f : Space d → ℂ} (hf : Continuous f) :
    (∫ w : Space d, f w ∂(sphereMeasure d r)) =
      max (r ^ (d - 1)) 0 •
        ∫ u : Metric.sphere (0 : Space d) 1, f (r • (u : Space d))
          ∂(volume : Measure (Space d)).toSphere := by
  unfold sphereMeasure
  rw [integral_smul_measure, ENNReal.toReal_ofReal']
  congr 1
  have hmap_cont : Continuous (fun u : Metric.sphere (0 : Space d) 1 => r • (u : Space d)) :=
    (continuous_const_smul r).comp continuous_subtypeVal
  exact integral_map hmap_cont.measurable.aemeasurable hf.aestronglyMeasurable

private lemma continuous_integral_sphereMeasure_sub {d : ℕ}
    {F : Space d → ℂ} (hF : Continuous F) {C : ℝ} (hC : ∀ w : Space d, ‖F w‖ ≤ C) :
    Continuous (fun q : (Space d × Space d) × ℝ =>
      ∫ w : Space d, F (q.1.1 - q.1.2 - w) ∂(sphereMeasure d q.2)) := by
  have heq : (fun q : (Space d × Space d) × ℝ =>
      ∫ w : Space d, F (q.1.1 - q.1.2 - w) ∂(sphereMeasure d q.2)) =
      fun q => max (q.2 ^ (d - 1)) 0 •
        ∫ u : Metric.sphere (0 : Space d) 1, F (q.1.1 - q.1.2 - q.2 • (u : Space d))
          ∂(volume : Measure (Space d)).toSphere := by
    funext q
    exact integral_sphereMeasure_eq_toSphere q.2 (hF.comp (continuous_const.sub continuous_id))
  rw [heq]
  refine ((continuous_snd.pow (d - 1)).max continuous_const).smul ?_
  rw [continuous_iff_continuousAt]
  intro q₀
  refine continuousAt_of_dominated (bound := fun _ : Metric.sphere (0 : Space d) 1 => C)
    (Filter.Eventually.of_forall fun q =>
      (hF.comp (continuous_const.sub ((continuous_const_smul q.2).comp continuous_subtypeVal))).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun q => ae_of_all _ fun u => hC _)
    (integrable_const C) (ae_of_all _ fun u => by
      have harg : Continuous (fun q : (Space d × Space d) × ℝ => q.1.1 - q.1.2 - q.2 • (u : Space d)) := by
        fun_prop
      exact (hF.comp harg).continuousAt)

private lemma norm_integral_sphereMeasure_sub_le {d : ℕ} {R₁ R₂ : ℝ} (hR₁ : 0 < R₁)
    {F : Space d → ℂ} (hF : Continuous F) {C : ℝ} (hC : ∀ w : Space d, ‖F w‖ ≤ C)
    (z y : Space d) {r : ℝ} (hr : r ∈ Icc R₁ R₂) :
    ‖∫ w : Space d, F (z - y - w) ∂(sphereMeasure d r)‖ ≤
      R₂ ^ (d - 1) * ((volume : Measure (Space d)).toSphere univ).toReal * C := by
  have hfc : Continuous (fun w : Space d => F (z - y - w)) :=
    hF.comp (continuous_const.sub continuous_id)
  rw [integral_sphereMeasure_eq_toSphere r hfc,
      norm_smul, Real.norm_of_nonneg (le_max_right _ _),
      max_eq_left (pow_nonneg (lt_of_lt_of_le hR₁ hr.1).le _)]
  have hint_le : ‖∫ u : Metric.sphere (0 : Space d) 1, F (z - y - r • (u : Space d))
      ∂(volume : Measure (Space d)).toSphere‖ ≤
      ((volume : Measure (Space d)).toSphere univ).toReal * C := by
    calc _ ≤ ∫ u : Metric.sphere (0 : Space d) 1, ‖F (z - y - r • (u : Space d))‖
          ∂(volume : Measure (Space d)).toSphere := norm_integral_le_integral_norm _
      _ ≤ ∫ _ : Metric.sphere (0 : Space d) 1, C ∂(volume : Measure (Space d)).toSphere :=
          integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) (integrable_const C)
            (ae_of_all _ fun _ => hC _)
      _ = ((volume : Measure (Space d)).toSphere univ).toReal * C := by
          rw [integral_const, smul_eq_mul]; rfl
  calc r ^ (d - 1) * ‖∫ u : Metric.sphere (0 : Space d) 1, F (z - y - r • (u : Space d))
          ∂(volume : Measure (Space d)).toSphere‖
      ≤ R₂ ^ (d - 1) * (((volume : Measure (Space d)).toSphere univ).toReal * C) :=
        mul_le_mul (pow_le_pow_left₀ (lt_of_lt_of_le hR₁ hr.1).le hr.2 _) hint_le
          (norm_nonneg _) (pow_nonneg (lt_of_lt_of_le hR₁ (hr.1.trans hr.2)).le _)
    _ = R₂ ^ (d - 1) * ((volume : Measure (Space d)).toSphere univ).toReal * C := by ring

private lemma sphereConvOp_dyadic_decomp {d : ℕ} (hd : 3 ≤ d)
    (ψ : SchwartzMap (Space d) ℂ)
    (hψ_vanish : ∀ k : ℕ, k < d + 2 →
      iteratedFDeriv ℝ k (fourierTransform (fun x => ψ x)) 0 = 0)
    {η χ : ℝ → ℂ}
    (hη_smooth : ContDiff ℝ (∞ : WithTop ℕ∞) η) (hη_cpt : HasCompactSupport η)
    (hη_supp : tsupport η ⊆ Ioo (1 / 2 : ℝ) 2)
    (hχ_smooth : ContDiff ℝ (∞ : WithTop ℕ∞) χ) (hχ_cpt : HasCompactSupport χ)
    (hχ_supp : tsupport χ ⊆ Ioo (1 / 4 : ℝ) 4)
    (hχ_one : ∀ ρ ∈ Icc (1 / 2 : ℝ) 2, χ ρ = 1)
    (hη_sum : ∀ ρ : ℝ, 0 < ρ → HasSum (fun k : ℤ => η ((2 : ℝ) ^ (-k) * ρ)) 1)
    (h : Space d × ℝ → ℂ)
    (hh_meas : AEStronglyMeasurable h (volume.prod volume))
    (hh_supp : ∃ M R₁ R₂ : ℝ, 0 < R₁ ∧ R₁ < R₂ ∧
      (∀ z, ‖h z‖ ≤ M) ∧
      (∀ y r, h (y, r) ≠ 0 → ‖y‖ ≤ R₂ ∧ r ∈ Icc R₁ R₂)) :
    (∀ x : Space d,
      sphereConvOp (fun y => ψ y) h x =
        ∑' k : ℤ,
          let K_k : Space d → ℂ := invFourierTransform
            (fun ξ : Space d => η ((2 : ℝ) ^ (-k) * ‖ξ‖) * fourierTransform (fun y => ψ y) ξ)
          let S_k : Space d → ℂ := fun z =>
            ∫ r in Ioi (0 : ℝ),
              ∫ y : Space d,
                h (y, r) * smoothedSphereMeasure (fun ρ => χ (ρ / (2 : ℝ) ^ k)) (y, r) z
          ∫ z : Space d, K_k (x - z) * S_k z) ∧
    (∀ k : ℤ,
      let K_k : Space d → ℂ := invFourierTransform
        (fun ξ : Space d => η ((2 : ℝ) ^ (-k) * ‖ξ‖) * fourierTransform (fun y => ψ y) ξ)
      let S_k : Space d → ℂ := fun z =>
        ∫ r in Ioi (0 : ℝ),
          ∫ y : Space d,
            h (y, r) * smoothedSphereMeasure (fun ρ => χ (ρ / (2 : ℝ) ^ k)) (y, r) z
      AEStronglyMeasurable K_k volume ∧
      AEStronglyMeasurable S_k volume ∧
      AEStronglyMeasurable (fun x : Space d => ∫ z : Space d, K_k (x - z) * S_k z) volume) := by
  rcases hh_supp with ⟨M, R₁, R₂, hR₁_pos, hR₁₂, hM, hsupp⟩
  let M₀ : ℝ := max M 0
  have hM₀_nn : 0 ≤ M₀ := le_max_right M 0
  have hη_Ioi : tsupport η ⊆ Ioi (0 : ℝ) := hη_supp.trans fun ρ hρ => lt_trans (by norm_num) hρ.1
  have hχ_Ioi : tsupport χ ⊆ Ioi (0 : ℝ) := hχ_supp.trans fun ρ hρ => lt_trans (by norm_num) hρ.1
  obtain ⟨hη_rad_sm, hη_rad_cpt⟩ := contDiff_radial_of_tsupport_Ioi (d := d) hη_smooth hη_cpt hη_Ioi
  obtain ⟨hχ_rad_sm, hχ_rad_cpt⟩ := contDiff_radial_of_tsupport_Ioi (d := d) hχ_smooth hχ_cpt hχ_Ioi
  let ψhat : Space d → ℂ := fourierTransform (fun y => ψ y)
  have hψhat_sm : ContDiff ℝ (∞ : WithTop ℕ∞) ψhat := schwartz_fourier_contDiff ψ
  let g_k : ℤ → Space d → ℂ := fun k ξ => η ((2 : ℝ) ^ (-k) * ‖ξ‖) * ψhat ξ
  let K_k : ℤ → Space d → ℂ := fun k => invFourierTransform (g_k k)
  let χ_k : ℤ → ℝ → ℂ := fun k ρ => χ (ρ / (2 : ℝ) ^ k)
  have hgk_sm_cpt : ∀ k : ℤ, ContDiff ℝ (∞ : WithTop ℕ∞) (g_k k) ∧ HasCompactSupport (g_k k) := by
    intro k
    have hlam : 0 < (2 : ℝ) ^ (-k) := zpow_pos two_pos (-k)
    have hηk_sm : ContDiff ℝ (∞ : WithTop ℕ∞) (fun ξ : Space d => η ((2 : ℝ) ^ (-k) * ‖ξ‖)) := by
      have heq : (fun ξ : Space d => η ((2 : ℝ) ^ (-k) * ‖ξ‖)) =
          fun ξ => (fun ζ : Space d => η ‖ζ‖) (((2 : ℝ) ^ (-k)) • ξ) := by
        funext ξ; dsimp only; rw [norm_smul, Real.norm_of_nonneg hlam.le]
      rw [heq]
      exact hη_rad_sm.comp (contDiff_id.const_smul ((2 : ℝ) ^ (-k)))
    have hηk_cpt : HasCompactSupport (fun ξ : Space d => η ((2 : ℝ) ^ (-k) * ‖ξ‖)) := by
      have hsub : tsupport (fun ξ : Space d => η ((2 : ℝ) ^ (-k) * ‖ξ‖)) ⊆
          Metric.closedBall (0 : Space d) (2 * (2 : ℝ) ^ k) := by
        refine closure_minimal ?_ Metric.isClosed_closedBall
        intro ξ hξ
        have hlt := (hη_supp (subset_tsupport η hξ)).2
        rw [Metric.mem_closedBall, dist_zero_right]
        have hmul := mul_le_mul_of_nonneg_left hlt.le (zpow_pos two_pos k).le
        rw [← mul_assoc, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), add_neg_cancel, zpow_zero, one_mul] at hmul
        linarith
      exact (isCompact_closedBall (0 : Space d) _).of_isClosed_subset (isClosed_tsupport _) hsub
    exact ⟨hηk_sm.mul hψhat_sm,
      hηk_cpt.of_isClosed_subset (isClosed_tsupport _)
        (closure_mono (show Function.support (g_k k) ⊆ Function.support (fun ξ : Space d => η ((2 : ℝ) ^ (-k) * ‖ξ‖)) from
          fun ξ (hξ : g_k k ξ ≠ 0) h0 => hξ (by simp only [g_k, h0, zero_mul])))⟩
  have hχk_sm_cpt : ∀ k : ℤ,
      ContDiff ℝ (∞ : WithTop ℕ∞) (fun ξ : Space d => χ_k k ‖ξ‖) ∧
      HasCompactSupport (fun ξ : Space d => χ_k k ‖ξ‖) := by
    intro k
    have hlam : 0 < (2 : ℝ) ^ k := zpow_pos two_pos k
    have hsm : ContDiff ℝ (∞ : WithTop ℕ∞) (χ_k k) := hχ_smooth.comp (contDiff_id.div_const _)
    have hsupp' : tsupport (χ_k k) ⊆ Ioi (0 : ℝ) := by
      have hsub1 : Function.support (χ_k k) ⊆ (fun ρ => ρ / (2 : ℝ) ^ k) ⁻¹' (Ioo (1 / 4 : ℝ) 4) :=
        fun ρ hρ => hχ_supp (subset_tsupport χ hρ)
      refine (closure_mono hsub1).trans ?_
      refine (closure_minimal (Set.preimage_mono Set.Ioo_subset_Icc_self)
            (isClosed_Icc.preimage (continuous_id.div_const _))).trans ?_
      intro ρ hρ
      have h1 : 1 / 4 ≤ ρ / (2 : ℝ) ^ k := hρ.1
      rw [le_div_iff₀ hlam] at h1
      show 0 < ρ; linarith
    have hcpt : HasCompactSupport (χ_k k) := by
      have hsub : tsupport (χ_k k) ⊆ Icc 0 (4 * (2 : ℝ) ^ k) := by
        refine closure_minimal ?_ isClosed_Icc
        intro ρ hρ
        have h := hχ_supp (subset_tsupport χ hρ)
        have h1 : (1 / 4 : ℝ) < ρ / (2 : ℝ) ^ k := h.1
        have h2 : ρ / (2 : ℝ) ^ k < 4 := h.2
        rw [lt_div_iff₀ hlam] at h1
        rw [div_lt_iff₀ hlam] at h2
        exact ⟨by linarith, by linarith⟩
      exact isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) hsub
    exact contDiff_radial_of_tsupport_Ioi (d := d) hsm hcpt hsupp'
  let h' : Space d × ℝ → ℂ := hh_meas.mk h
  have hh'_sm : StronglyMeasurable h' := hh_meas.stronglyMeasurable_mk
  have hh'_ae : h =ᵐ[volume.prod volume] h' := hh_meas.ae_eq_mk
  let E_h : Set (Space d × ℝ) := {z : Space d × ℝ | ‖z.1‖ ≤ R₂ ∧ z.2 ∈ Icc R₁ R₂ ∧ ‖h' z‖ ≤ M}
  have hEh_meas : MeasurableSet E_h :=
    (measurableSet_Iic.preimage (continuous_norm.comp continuous_fst).measurable).inter
      ((measurableSet_Icc.preimage continuous_snd.measurable).inter
        (measurableSet_Iic.preimage (continuous_norm.measurable.comp hh'_sm.measurable)))
  let h₀ : Space d × ℝ → ℂ := E_h.indicator h'
  have hh₀_sm : StronglyMeasurable h₀ := hh'_sm.indicator hEh_meas
  have hh₀_ae : h =ᵐ[volume.prod volume] h₀ := by
    filter_upwards [hh'_ae] with z hz
    by_cases hz0 : h z = 0
    · have h'0 : h' z = 0 := by rw [← hz, hz0]
      simp [h₀, Set.indicator_apply, hz0, h'0]
    · have hs := hsupp z.1 z.2 hz0
      have hmem : z ∈ E_h := ⟨hs.1, hs.2, by rw [← hz]; exact hM z⟩
      simp [h₀, Set.indicator_apply, hmem, hz]
  have hh₀_bdd : ∀ z, ‖h₀ z‖ ≤ M₀ := fun z => by
    simp only [h₀, Set.indicator_apply]; split_ifs with hz
    · exact le_trans hz.2.2 (le_max_left M 0)
    · rw [norm_zero]; exact hM₀_nn
  have hh₀_supp : ∀ y r, h₀ (y, r) ≠ 0 → ‖y‖ ≤ R₂ ∧ r ∈ Icc R₁ R₂ := by
    intro y r hne
    have hmem : (y, r) ∈ E_h := by by_contra hn; exact hne (by simp [h₀, hn])
    exact ⟨hmem.1, hmem.2.1⟩
  have hae_r_y : ∀ᵐ r ∂volume, ∀ᵐ y ∂volume, h (y, r) = h₀ (y, r) := ae_prod_swap_eq hh₀_ae
  have hS_meas_all : ∀ k : ℤ,
      let S_k : Space d → ℂ := fun z =>
        ∫ r in Ioi (0 : ℝ), ∫ y : Space d, h (y, r) * smoothedSphereMeasure (χ_k k) (y, r) z
      AEStronglyMeasurable (K_k k) volume ∧
      AEStronglyMeasurable S_k volume ∧
      AEStronglyMeasurable (fun x : Space d => ∫ z : Space d, K_k k (x - z) * S_k z) volume := by
    intro k
    have hKk_cont : Continuous (K_k k) :=
      (invFourierTransform_continuous_and_bound (hgk_sm_cpt k).1.continuous (hgk_sm_cpt k).2).1
    have hKχk_cont_bdd := invFourierTransform_continuous_and_bound (hχk_sm_cpt k).1.continuous (hχk_sm_cpt k).2
    have hSm_cont : Continuous (fun p : (Space d × Space d) × ℝ =>
        smoothedSphereMeasure (χ_k k) (p.1.2, p.2) p.1.1) :=
      continuous_integral_sphereMeasure_sub hKχk_cont_bdd.1 hKχk_cont_bdd.2.choose_spec.2
    have hSk_eq : (fun z : Space d =>
        ∫ r in Ioi (0 : ℝ), ∫ y : Space d, h (y, r) * smoothedSphereMeasure (χ_k k) (y, r) z) =
        fun z => ∫ r in Ioi (0 : ℝ), ∫ y : Space d, h₀ (y, r) * smoothedSphereMeasure (χ_k k) (y, r) z := by
      funext z
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_of_ae hae_r_y] with r hr_y
      refine integral_congr_ae ?_
      filter_upwards [hr_y] with y hy
      rw [hy]
    have hSk_sm : StronglyMeasurable (fun z : Space d =>
        ∫ r in Ioi (0 : ℝ), ∫ y : Space d, h (y, r) * smoothedSphereMeasure (χ_k k) (y, r) z) := by
      rw [hSk_eq]
      have hinner : StronglyMeasurable (fun q : (Space d × ℝ) × Space d =>
          h₀ (q.2, q.1.2) * smoothedSphereMeasure (χ_k k) (q.2, q.1.2) q.1.1) :=
        (hh₀_sm.comp_measurable (continuous_snd.prodMk (continuous_snd.comp continuous_fst)).measurable).mul
          (hSm_cont.comp (((continuous_fst.comp continuous_fst).prodMk continuous_snd).prodMk
            (continuous_snd.comp continuous_fst))).stronglyMeasurable
      exact hinner.integral_prod_right'.integral_prod_right'
    have hconv_sm : StronglyMeasurable (fun x : Space d =>
        ∫ z : Space d, K_k k (x - z) *
          (∫ r in Ioi (0 : ℝ), ∫ y : Space d, h (y, r) * smoothedSphereMeasure (χ_k k) (y, r) z)) :=
      ((hKk_cont.comp (continuous_fst.sub continuous_snd)).stronglyMeasurable.mul
        (hSk_sm.comp_measurable measurable_snd)).integral_prod_right'
    exact ⟨hKk_cont.aestronglyMeasurable, hSk_sm.aestronglyMeasurable, hconv_sm.aestronglyMeasurable⟩
  refine ⟨?_, hS_meas_all⟩
  intro x
  have hconv_piece : ∀ (k : ℤ) (y : Space d) (r : ℝ), 0 < r →
      (∫ z : Space d, K_k k (x - z) * smoothedSphereMeasure (χ_k k) (y, r) z) =
        ∫ w : Space d, K_k k (x - y - w) ∂(sphereMeasure d r) := by
    intro k y r hr
    haveI : IsFiniteMeasure (sphereMeasure d r) := by
      haveI : IsFiniteMeasure (Measure.map (fun u : Metric.sphere (0 : Space d) 1 => r • (u : Space d))
          (volume : Measure (Space d)).toSphere) := Measure.isFiniteMeasure_map _ _
      exact ⟨by simp only [sphereMeasure, smul_apply, smul_eq_mul]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
    have hKk_int : Integrable (K_k k) volume := smooth_compact_invFourier_integrable_cw (hgk_sm_cpt k).1 (hgk_sm_cpt k).2
    have hKk_cont : Continuous (K_k k) :=
      (invFourierTransform_continuous_and_bound (hgk_sm_cpt k).1.continuous (hgk_sm_cpt k).2).1
    obtain ⟨hKχk_cont, Cχ, hCχ_nn, hCχ⟩ :=
      invFourierTransform_continuous_and_bound (hχk_sm_cpt k).1.continuous (hχk_sm_cpt k).2
    let F : Space d → Space d → ℂ := fun z w =>
      K_k k (x - z) * invFourierTransform (fun ξ : Space d => χ_k k ‖ξ‖) (z - y - w)
    have hF_cont : Continuous (Function.uncurry F) :=
      (hKk_cont.comp (continuous_const.sub continuous_fst)).mul
        (hKχk_cont.comp ((continuous_fst.sub continuous_const).sub continuous_snd))
    have hF_int : Integrable (Function.uncurry F) (volume.prod (sphereMeasure d r)) := by
      refine ⟨hF_cont.aestronglyMeasurable, ?_⟩
      change ∫⁻ p : Space d × Space d, ‖Function.uncurry F p‖ₑ ∂(volume.prod (sphereMeasure d r)) < ⊤
      have hF_m : Measurable (fun p : Space d × Space d => ‖Function.uncurry F p‖ₑ) := by
        have heq : (fun p : Space d × Space d => ‖Function.uncurry F p‖ₑ) = fun p => ENNReal.ofReal ‖Function.uncurry F p‖ :=
          funext fun p => (ofReal_norm_eq_enorm' _).symm
        rw [heq]; exact ENNReal.continuous_ofReal.measurable.comp hF_cont.norm.measurable
      rw [lintegral_prod _ hF_m.aemeasurable]
      have hle : ∀ z : Space d, ∫⁻ w : Space d, ‖Function.uncurry F (z, w)‖ₑ ∂(sphereMeasure d r) ≤
          ‖K_k k (x - z)‖ₑ * (ENNReal.ofReal Cχ * sphereMeasure d r univ) := by
        intro z
        calc ∫⁻ w : Space d, ‖Function.uncurry F (z, w)‖ₑ ∂(sphereMeasure d r)
            ≤ ∫⁻ _ : Space d, ‖K_k k (x - z)‖ₑ * ENNReal.ofReal Cχ ∂(sphereMeasure d r) := by
              refine lintegral_mono fun w => ?_
              dsimp only [Function.uncurry, F]
              rw [← ofReal_norm_eq_enorm', norm_mul, ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm_eq_enorm']
              exact mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (hCχ _))
          _ = ‖K_k k (x - z)‖ₑ * (ENNReal.ofReal Cχ * sphereMeasure d r univ) := by
              rw [lintegral_const, mul_assoc]
      have htot : ∫⁻ z : Space d, ∫⁻ w : Space d, ‖Function.uncurry F (z, w)‖ₑ ∂(sphereMeasure d r) ≤
          (∫⁻ z : Space d, ‖K_k k (x - z)‖ₑ) * (ENNReal.ofReal Cχ * sphereMeasure d r univ) := by
        calc ∫⁻ z : Space d, ∫⁻ w : Space d, ‖Function.uncurry F (z, w)‖ₑ ∂(sphereMeasure d r)
            ≤ ∫⁻ z : Space d, ‖K_k k (x - z)‖ₑ * (ENNReal.ofReal Cχ * sphereMeasure d r univ) :=
              lintegral_mono hle
          _ = (∫⁻ z : Space d, ‖K_k k (x - z)‖ₑ) * (ENNReal.ofReal Cχ * sphereMeasure d r univ) := by
              refine lintegral_mul_const _ ?_
              have heq : (fun z : Space d => ‖K_k k (x - z)‖ₑ) = fun z => ENNReal.ofReal ‖K_k k (x - z)‖ :=
                funext fun z => (ofReal_norm_eq_enorm' _).symm
              rw [heq]; exact ENNReal.continuous_ofReal.measurable.comp
                (hKk_cont.comp (continuous_const.sub continuous_id)).norm.measurable
      have hshift_int : ∫⁻ z : Space d, ‖K_k k (x - z)‖ₑ = ∫⁻ u : Space d, ‖K_k k u‖ₑ := by
        have h1 : (fun z : Space d => ‖K_k k (x - z)‖ₑ) = fun z => ‖K_k k (-(z - x))‖ₑ := by
          funext z; rw [neg_sub]
        rw [h1, lintegral_sub_right_eq_self (fun u => ‖K_k k (-u)‖ₑ) x]
        exact lintegral_neg_eq_self (fun u => ‖K_k k u‖ₑ)
      rw [hshift_int] at htot
      exact lt_of_le_of_lt htot (ENNReal.mul_lt_top hKk_int.2
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)))
    have h1 : (∫ z : Space d, K_k k (x - z) * smoothedSphereMeasure (χ_k k) (y, r) z) =
        ∫ z : Space d, ∫ w : Space d, F z w ∂(sphereMeasure d r) := by
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      dsimp only
      unfold smoothedSphereMeasure; rw [← integral_const_mul]
    rw [h1, integral_integral_swap hF_int]
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    dsimp only [F]
    have htrans : (∫ z : Space d, K_k k (x - z) *
        invFourierTransform (fun ξ : Space d => χ_k k ‖ξ‖) (z - y - w)) =
        ∫ u : Space d, K_k k ((x - y - w) - u) * invFourierTransform (fun ξ : Space d => χ_k k ‖ξ‖) u := by
      rw [← integral_add_right_eq_self (μ := volume) _ (y + w)]
      congr 1; funext u
      have h1' : x - (u + (y + w)) = x - y - w - u := by abel
      have h2' : u + (y + w) - y - w = u := by abel
      rw [h1', h2']
    rw [htrans]
    have hconv_eq := conv_invFourier_eq_invFourier_mul_of_cont
      (hgk_sm_cpt k).1.continuous ((hgk_sm_cpt k).1.continuous.integrable_of_hasCompactSupport (hgk_sm_cpt k).2)
      hKχk_cont (smooth_compact_invFourier_integrable_cw (hχk_sm_cpt k).1 (hχk_sm_cpt k).2) (x - y - w)
    rw [hconv_eq]
    unfold invFourierTransform K_k
    congr 1; funext ξ
    change (g_k k ξ * fourierTransform (invFourierTransform (fun ξ : Space d => χ_k k ‖ξ‖)) ξ) *
        ePhase (inner ℝ (x - y - w) ξ) = g_k k ξ * ePhase (inner ℝ (x - y - w) ξ)
    rw [fourier_invFourier_of_smooth_compact (hχk_sm_cpt k).1 (hχk_sm_cpt k).2 ξ]
    congr 1
    by_cases hη0 : η ((2 : ℝ) ^ (-k) * ‖ξ‖) = 0
    · dsimp only [g_k]; rw [hη0, zero_mul, zero_mul]
    · have hmem := hη_supp (subset_tsupport η hη0)
      have hdiv_eq : ‖ξ‖ / (2 : ℝ) ^ k = (2 : ℝ) ^ (-k) * ‖ξ‖ := by
        rw [zpow_neg, inv_mul_eq_div]
      have hχ1 : χ_k k ‖ξ‖ = 1 := hχ_one (‖ξ‖ / (2 : ℝ) ^ k) (by rw [hdiv_eq]; exact ⟨hmem.1.le, hmem.2.le⟩)
      rw [hχ1, mul_one]
  have hSk_conv_eq : ∀ k : ℤ,
      (∫ z : Space d, K_k k (x - z) *
        (∫ r in Ioi (0 : ℝ), ∫ y : Space d, h (y, r) * smoothedSphereMeasure (χ_k k) (y, r) z)) =
      ∫ r in Ioi (0 : ℝ), ∫ y : Space d, (∫ w : Space d, K_k k (x - y - w) ∂(sphereMeasure d r)) * h (y, r) := by
    intro k
    have hKk_int : Integrable (K_k k) volume := smooth_compact_invFourier_integrable_cw (hgk_sm_cpt k).1 (hgk_sm_cpt k).2
    have hKk_cont : Continuous (K_k k) :=
      (invFourierTransform_continuous_and_bound (hgk_sm_cpt k).1.continuous (hgk_sm_cpt k).2).1
    obtain ⟨hKχk_cont, Cχ, hCχ_nn, hCχ⟩ :=
      invFourierTransform_continuous_and_bound (hχk_sm_cpt k).1.continuous (hχk_sm_cpt k).2
    let ω_d : ℝ := ((volume : Measure (Space d)).toSphere univ).toReal
    have hSm_bdd : ∀ (y : Space d) (r : ℝ), r ∈ Icc R₁ R₂ → ∀ z : Space d,
        ‖smoothedSphereMeasure (χ_k k) (y, r) z‖ ≤ R₂ ^ (d - 1) * ω_d * Cχ :=
      fun y r hr z => norm_integral_sphereMeasure_sub_le hR₁_pos hKχk_cont hCχ z y hr
    let μ_ry : Measure (Space d × ℝ) := volume.prod (volume.restrict (Ioi (0 : ℝ)))
    let F_all : Space d → Space d × ℝ → ℂ := fun z p =>
      K_k k (x - z) * (h₀ p * smoothedSphereMeasure (χ_k k) p z)
    have hSm_cont : Continuous (fun q : Space d × (Space d × ℝ) => smoothedSphereMeasure (χ_k k) q.2 q.1) :=
      (continuous_integral_sphereMeasure_sub hKχk_cont hCχ).comp
        ((continuous_fst.prodMk (continuous_fst.comp continuous_snd)).prodMk (continuous_snd.comp continuous_snd))
    let B_box : Set (Space d × ℝ) := Metric.closedBall (0 : Space d) R₂ ×ˢ Icc R₁ R₂
    have hBbox_fin : μ_ry B_box < ⊤ := by
      dsimp only [μ_ry, B_box]
      rw [Measure.prod_prod]
      exact ENNReal.mul_lt_top measure_closedBall_lt_top
        (lt_of_le_of_lt (Measure.restrict_le_self _) (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top))
    let C_box : ℝ := M₀ * (R₂ ^ (d - 1) * ω_d * Cχ)
    have hF_all_int : Integrable (Function.uncurry F_all) (volume.prod μ_ry) := by
      have hF_sm : StronglyMeasurable (Function.uncurry F_all) :=
        ((hKk_cont.comp (continuous_const.sub continuous_fst)).stronglyMeasurable).mul
          ((hh₀_sm.comp_measurable measurable_snd).mul hSm_cont.stronglyMeasurable)
      refine ⟨hF_sm.aestronglyMeasurable, ?_⟩
      change ∫⁻ q : Space d × (Space d × ℝ), ‖Function.uncurry F_all q‖ₑ ∂(volume.prod μ_ry) < ⊤
      have hF_m : Measurable (fun q : Space d × (Space d × ℝ) => ‖Function.uncurry F_all q‖ₑ) := by
        have heq : (fun q => ‖Function.uncurry F_all q‖ₑ) = fun q => ENNReal.ofReal ‖Function.uncurry F_all q‖ :=
          funext fun q => (ofReal_norm_eq_enorm' _).symm
        rw [heq]; exact ENNReal.continuous_ofReal.measurable.comp hF_sm.norm.measurable
      rw [lintegral_prod _ hF_m.aemeasurable]
      have hle_z : ∀ z : Space d, ∫⁻ p : Space d × ℝ, ‖Function.uncurry F_all (z, p)‖ₑ ∂μ_ry ≤
          ‖K_k k (x - z)‖ₑ * (ENNReal.ofReal C_box * μ_ry B_box) := by
        intro z
        calc ∫⁻ p : Space d × ℝ, ‖Function.uncurry F_all (z, p)‖ₑ ∂μ_ry
            ≤ ∫⁻ p : Space d × ℝ, B_box.indicator (fun _ => ‖K_k k (x - z)‖ₑ * ENNReal.ofReal C_box) p ∂μ_ry := by
              refine lintegral_mono fun p => ?_
              dsimp only [Function.uncurry, F_all]
              by_cases hp : p ∈ B_box
              · rw [Set.indicator_of_mem hp]
                rw [← ofReal_norm_eq_enorm', norm_mul, norm_mul, ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm_eq_enorm']
                refine mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal ?_)
                exact mul_le_mul (hh₀_bdd p) (hSm_bdd p.1 p.2 hp.2 z) (norm_nonneg _) hM₀_nn
              · rw [Set.indicator_of_notMem hp]
                have h0 : h₀ p = 0 := by
                  by_contra hne
                  have hs := hh₀_supp p.1 p.2 hne
                  exact hp ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hs.1, hs.2⟩
                rw [h0, zero_mul, mul_zero, enorm_zero]
          _ = ‖K_k k (x - z)‖ₑ * (ENNReal.ofReal C_box * μ_ry B_box) := by
              rw [lintegral_indicator (measurableSet_closedBall.prod measurableSet_Icc),
                  setLIntegral_const, mul_assoc]
      have htot : ∫⁻ z : Space d, ∫⁻ p : Space d × ℝ, ‖Function.uncurry F_all (z, p)‖ₑ ∂μ_ry ≤
          (∫⁻ u : Space d, ‖K_k k u‖ₑ) * (ENNReal.ofReal C_box * μ_ry B_box) := by
        calc _ ≤ ∫⁻ z : Space d, ‖K_k k (x - z)‖ₑ * (ENNReal.ofReal C_box * μ_ry B_box) := lintegral_mono hle_z
          _ = (∫⁻ z : Space d, ‖K_k k (x - z)‖ₑ) * (ENNReal.ofReal C_box * μ_ry B_box) := by
              refine lintegral_mul_const _ ?_
              have heq : (fun z => ‖K_k k (x - z)‖ₑ) = fun z => ENNReal.ofReal ‖K_k k (x - z)‖ :=
                funext fun z => (ofReal_norm_eq_enorm' _).symm
              rw [heq]; exact ENNReal.continuous_ofReal.measurable.comp
                (hKk_cont.comp (continuous_const.sub continuous_id)).norm.measurable
          _ = (∫⁻ u : Space d, ‖K_k k u‖ₑ) * (ENNReal.ofReal C_box * μ_ry B_box) := by
              congr 1
              have h1 : (fun z : Space d => ‖K_k k (x - z)‖ₑ) = fun z => ‖K_k k (-(z - x))‖ₑ := by
                funext z; rw [neg_sub]
              rw [h1, lintegral_sub_right_eq_self (fun u => ‖K_k k (-u)‖ₑ) x]
              exact lintegral_neg_eq_self (fun u => ‖K_k k u‖ₑ)
      exact lt_of_le_of_lt htot (ENNReal.mul_lt_top hKk_int.2 (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hBbox_fin))
    have hlhs_fub :
        (∫ z : Space d, K_k k (x - z) *
          (∫ r in Ioi (0 : ℝ), ∫ y : Space d, h (y, r) * smoothedSphereMeasure (χ_k k) (y, r) z)) =
        ∫ z : Space d, ∫ p : Space d × ℝ, F_all z p ∂μ_ry := by
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      dsimp only
      have heq_h0 : (∫ r in Ioi (0 : ℝ), ∫ y : Space d, h (y, r) * smoothedSphereMeasure (χ_k k) (y, r) z) =
          ∫ r in Ioi (0 : ℝ), ∫ y : Space d, h₀ (y, r) * smoothedSphereMeasure (χ_k k) (y, r) z := by
        refine integral_congr_ae ?_
        filter_upwards [ae_restrict_of_ae hae_r_y] with r hr_y
        refine integral_congr_ae ?_
        filter_upwards [hr_y] with y hy; rw [hy]
      rw [heq_h0]
      have hprod_z : Integrable (fun p : Space d × ℝ => h₀ p * smoothedSphereMeasure (χ_k k) p z) μ_ry := by
        have hsm_z : StronglyMeasurable (fun p : Space d × ℝ => h₀ p * smoothedSphereMeasure (χ_k k) p z) :=
          hh₀_sm.mul (hSm_cont.comp (continuous_const.prodMk continuous_id)).stronglyMeasurable
        refine ⟨hsm_z.aestronglyMeasurable, ?_⟩
        change ∫⁻ p : Space d × ℝ, ‖h₀ p * smoothedSphereMeasure (χ_k k) p z‖ₑ ∂μ_ry < ⊤
        have hle : ∫⁻ p : Space d × ℝ, ‖h₀ p * smoothedSphereMeasure (χ_k k) p z‖ₑ ∂μ_ry ≤
            ENNReal.ofReal C_box * μ_ry B_box := by
          calc _ ≤ ∫⁻ p : Space d × ℝ, B_box.indicator (fun _ => ENNReal.ofReal C_box) p ∂μ_ry := by
                refine lintegral_mono fun p => ?_
                by_cases hp : p ∈ B_box
                · rw [Set.indicator_of_mem hp]
                  rw [← ofReal_norm_eq_enorm', norm_mul]
                  exact ENNReal.ofReal_le_ofReal (mul_le_mul (hh₀_bdd p) (hSm_bdd p.1 p.2 hp.2 z) (norm_nonneg _) hM₀_nn)
                · rw [Set.indicator_of_notMem hp]
                  have h0 : h₀ p = 0 := by
                    by_contra hne; have hs := hh₀_supp p.1 p.2 hne
                    exact hp ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hs.1, hs.2⟩
                  rw [h0, zero_mul, enorm_zero]
            _ = ENNReal.ofReal C_box * μ_ry B_box := by
                rw [lintegral_indicator (measurableSet_closedBall.prod measurableSet_Icc), setLIntegral_const]
        exact lt_of_le_of_lt hle (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hBbox_fin)
      rw [← integral_prod_symm _ hprod_z, ← integral_const_mul]
    rw [hlhs_fub, integral_integral_swap hF_all_int]
    have hprod_res : Integrable (fun p : Space d × ℝ => ∫ z : Space d, F_all z p) μ_ry :=
      hF_all_int.integral_prod_right
    rw [integral_prod_symm _ hprod_res]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi, ae_restrict_of_ae hae_r_y] with r hr hr_y
    refine integral_congr_ae ?_
    filter_upwards [hr_y] with y hy
    have hpull : (∫ z : Space d, F_all z (y, r)) =
        h₀ (y, r) * ∫ z : Space d, K_k k (x - z) * smoothedSphereMeasure (χ_k k) (y, r) z := by
      rw [← integral_const_mul]; congr 1; funext z; dsimp only [F_all]; ring
    rw [hpull, hconv_piece k y r hr, hy, mul_comm]
  have hgk_L1_summ : Summable (fun k : ℤ => ∫ ξ : Space d, ‖g_k k ξ‖) := by
    obtain ⟨Mη, hMη⟩ := hη_rad_cpt.exists_bound_of_continuousOn hη_rad_sm.continuous.continuousOn
    let Mη' : ℝ := max Mη 0
    have hη_le : ∀ ρ : ℝ, ‖η ρ‖ ≤ Mη' := fun ρ => by
      by_cases hρ : ρ ∈ Ioo (1 / 2 : ℝ) 2
      · let v : Space d := EuclideanSpace.single (⟨0, by omega⟩ : Fin d) ρ
        have hv : ‖v‖ = ρ := by
          simp [v, Real.norm_of_nonneg (lt_trans (by norm_num) hρ.1).le]
        by_cases hm : v ∈ tsupport (fun ζ : Space d => η ‖ζ‖)
        · have := hMη v hm; rw [hv] at this; exact this.trans (le_max_left _ _)
        · have := image_eq_zero_of_notMem_tsupport hm; rw [hv] at this
          rw [this, norm_zero]; exact le_max_right _ _
      · have h0 : η ρ = 0 := by by_contra hne; exact hρ (hη_supp (subset_tsupport η hne))
        rw [h0, norm_zero]; exact le_max_right _ _
    obtain ⟨C0, hC0⟩ := (𝓕 ψ : SchwartzMap (Space d) ℂ).decay' 0 0
    obtain ⟨Chi, hChi⟩ := (𝓕 ψ : SchwartzMap (Space d) ℂ).decay' (d + 2) 0
    have hψhat_eq : ∀ ξ : Space d, ψhat ξ = (𝓕 ψ : SchwartzMap (Space d) ℂ) ξ := fun ξ => by
      dsimp only [ψhat]; rw [fourierTransform_eq_mathlib_fourier, ← SchwartzMap.fourier_coe ψ]
    let B0 : ℝ := max C0 0
    let Bhi : ℝ := max Chi 0
    let V2 : ℝ := (volume (Metric.closedBall (0 : Space d) 2)).toReal
    have hV2_nn : 0 ≤ V2 := ENNReal.toReal_nonneg
    have hbd_k : ∀ k : ℤ,
        ∫ ξ : Space d, ‖g_k k ξ‖ ≤
          Mη' * V2 * (if k ≤ 0 then B0 * ((2 : ℝ) ^ k) ^ d
                      else Bhi * (2 : ℝ) ^ (d + 2) * ((2 : ℝ) ^ (-k)) ^ 2) := by
      intro k
      set lam : ℝ := (2 : ℝ) ^ k
      have hlam_pos : 0 < lam := zpow_pos two_pos k
      have hscale_int : ∫ ξ : Space d, ‖g_k k ξ‖ = lam ^ d * ∫ ζ : Space d, ‖η ‖ζ‖ * ψhat (lam • ζ)‖ := by
        have heq : (fun ξ : Space d => ‖g_k k ξ‖) =
            fun ξ => (fun ζ => ‖η ‖ζ‖ * ψhat (lam • ζ)‖) (lam⁻¹ • ξ) := by
          funext ξ; dsimp only [g_k]
          rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hlam_pos).le, smul_inv_smul₀ hlam_pos.ne', zpow_neg]
        rw [heq, Measure.integral_comp_smul_of_nonneg (μ := volume)
          (fun ζ : Space d => ‖η ‖ζ‖ * ψhat (lam • ζ)‖) lam⁻¹]
        · have hfin : Module.finrank ℝ (Space d) = d := by simp [Space]
          rw [hfin, inv_pow, inv_inv, smul_eq_mul]
        · exact (inv_pos.mpr hlam_pos).le
      rw [hscale_int]
      let K2 : Set (Space d) := Metric.closedBall (0 : Space d) 2
      have hK2_fin : volume K2 < ⊤ := measure_closedBall_lt_top
      by_cases hk : k ≤ 0
      · simp only [if_pos hk]
        have hint_le : ∫ ζ : Space d, ‖η ‖ζ‖ * ψhat (lam • ζ)‖ ≤ Mη' * B0 * V2 := by
          calc _ ≤ ∫ ζ : Space d, K2.indicator (fun _ => Mη' * B0) ζ := by
                refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
                  ((integrable_indicator_iff measurableSet_closedBall).mpr
                    (integrableOn_const (hs := hK2_fin.ne))) (ae_of_all _ fun ζ => ?_)
                dsimp only
                by_cases hζ : ζ ∈ K2
                · rw [Set.indicator_of_mem hζ, norm_mul]
                  have h1 : ‖ψhat (lam • ζ)‖ ≤ B0 := by
                    rw [hψhat_eq]; have := hC0 (lam • ζ)
                    simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at this
                    exact this.trans (le_max_left _ _)
                  exact mul_le_mul (hη_le _) h1 (norm_nonneg _) (le_max_right _ _)
                · rw [Set.indicator_of_notMem hζ]
                  have h0 : η ‖ζ‖ = 0 := by
                    by_contra hne; have h := hη_supp (subset_tsupport η hne)
                    exact hζ (by simpa [K2, Metric.mem_closedBall, dist_zero_right] using h.2.le)
                  simp [h0]
            _ = Mη' * B0 * V2 := by
                rw [integral_indicator measurableSet_closedBall, setIntegral_const, smul_eq_mul, Measure.real]
                dsimp [V2]; ring
        calc lam ^ d * ∫ ζ : Space d, ‖η ‖ζ‖ * ψhat (lam • ζ)‖
            ≤ lam ^ d * (Mη' * B0 * V2) := mul_le_mul_of_nonneg_left hint_le (pow_nonneg hlam_pos.le d)
          _ = Mη' * V2 * (B0 * lam ^ d) := by ring
      · simp only [if_neg hk]
        have hint_le : ∫ ζ : Space d, ‖η ‖ζ‖ * ψhat (lam • ζ)‖ ≤
            Mη' * (Bhi * (2 : ℝ) ^ (d + 2) * lam⁻¹ ^ (d + 2)) * V2 := by
          calc _ ≤ ∫ ζ : Space d, K2.indicator (fun _ => Mη' * (Bhi * (2 : ℝ) ^ (d + 2) * lam⁻¹ ^ (d + 2))) ζ := by
                refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
                  ((integrable_indicator_iff measurableSet_closedBall).mpr
                    (integrableOn_const (hs := hK2_fin.ne))) (ae_of_all _ fun ζ => ?_)
                dsimp only
                by_cases hζ : ζ ∈ K2
                · rw [Set.indicator_of_mem hζ, norm_mul]
                  by_cases hη0 : η ‖ζ‖ = 0
                  · simp only [hη0, norm_zero, zero_mul]
                    have hMη'_nn : 0 ≤ Mη' := le_max_right _ _
                    have hBhi_nn : 0 ≤ Bhi := le_max_right _ _
                    positivity
                  · have hζ_lo : 1 / 2 ≤ ‖ζ‖ := (hη_supp (subset_tsupport η hη0)).1.le
                    have hw_ge : lam / 2 ≤ ‖lam • ζ‖ := by
                      rw [norm_smul, Real.norm_of_nonneg hlam_pos.le]; nlinarith
                    have h1 : ‖ψhat (lam • ζ)‖ ≤ Bhi * (2 : ℝ) ^ (d + 2) * lam⁻¹ ^ (d + 2) := by
                      rw [hψhat_eq]
                      have hdec : ‖lam • ζ‖ ^ (d + 2) * ‖(𝓕 ψ : SchwartzMap (Space d) ℂ) (lam • ζ)‖ ≤ Bhi := by
                        have h0 := hChi (lam • ζ)
                        simp only [norm_iteratedFDeriv_zero] at h0
                        exact h0.trans (le_max_left _ _)
                      have hle' : (lam / 2) ^ (d + 2) * ‖(𝓕 ψ : SchwartzMap (Space d) ℂ) (lam • ζ)‖ ≤ Bhi :=
                        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hw_ge _) (norm_nonneg _)).trans hdec
                      have hpos : 0 < (lam / 2) ^ (d + 2) := pow_pos (by positivity) _
                      have hdiv : ‖(𝓕 ψ : SchwartzMap (Space d) ℂ) (lam • ζ)‖ ≤ Bhi / (lam / 2) ^ (d + 2) :=
                        (le_div_iff₀' hpos).mpr hle'
                      have heq_rhs : Bhi / (lam / 2) ^ (d + 2) = Bhi * (2 : ℝ) ^ (d + 2) * lam⁻¹ ^ (d + 2) := by
                        rw [div_pow, inv_pow]; field_simp [hlam_pos.ne']
                      rwa [heq_rhs] at hdiv
                    exact mul_le_mul (hη_le _) h1 (norm_nonneg _) (le_max_right _ _)
                · rw [Set.indicator_of_notMem hζ]
                  have h0 : η ‖ζ‖ = 0 := by
                    by_contra hne; have h := hη_supp (subset_tsupport η hne)
                    exact hζ (by simpa [K2, Metric.mem_closedBall, dist_zero_right] using h.2.le)
                  simp [h0]
            _ = Mη' * (Bhi * (2 : ℝ) ^ (d + 2) * lam⁻¹ ^ (d + 2)) * V2 := by
                rw [integral_indicator measurableSet_closedBall, setIntegral_const, smul_eq_mul, Measure.real]
                dsimp only [V2, K2]; ring
        have hcancel : lam ^ d * lam⁻¹ ^ (d + 2) = ((2 : ℝ) ^ (-k)) ^ 2 := by
          have hlam_inv : (2 : ℝ) ^ (-k) = lam⁻¹ := zpow_neg (2 : ℝ) k
          rw [hlam_inv, inv_pow, inv_pow, pow_add]; field_simp [hlam_pos.ne']
        calc lam ^ d * ∫ ζ : Space d, ‖η ‖ζ‖ * ψhat (lam • ζ)‖
            ≤ lam ^ d * (Mη' * (Bhi * (2 : ℝ) ^ (d + 2) * lam⁻¹ ^ (d + 2)) * V2) :=
              mul_le_mul_of_nonneg_left hint_le (pow_nonneg hlam_pos.le d)
          _ = Mη' * V2 * (Bhi * (2 : ℝ) ^ (d + 2) * (lam ^ d * lam⁻¹ ^ (d + 2))) := by ring
          _ = Mη' * V2 * (Bhi * (2 : ℝ) ^ (d + 2) * ((2 : ℝ) ^ (-k)) ^ 2) := by rw [hcancel]
    have hgeom : Summable (fun k : ℤ =>
        if k ≤ 0 then B0 * ((2 : ℝ) ^ k) ^ d
        else Bhi * (2 : ℝ) ^ (d + 2) * ((2 : ℝ) ^ (-k)) ^ 2) := by
      rw [summable_int_iff_summable_nat_and_neg]
      refine ⟨?_, ?_⟩
      · have h1 : Summable (fun n : ℕ => Bhi * (2 : ℝ) ^ (d + 2) * ((1 / 4 : ℝ) ^ n)) :=
          (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
        refine (summable_nat_add_iff 1).mp ?_
        refine (h1.comp_injective Nat.succ_injective).congr fun n => ?_
        have hnot : ¬ ((n + 1 : ℕ) : ℤ) ≤ 0 := by omega
        simp only [Function.comp_apply, if_neg hnot, Nat.cast_succ, zpow_neg]
        congr 1
        have h1' : (2 : ℝ) ^ ((n : ℤ) + 1) = (2 : ℝ) ^ (n + 1 : ℕ) := by norm_cast
        rw [h1', inv_pow, ← pow_mul, mul_comm, pow_mul, ← inv_pow]
        norm_num
      · have h1 : Summable (fun n : ℕ => B0 * (((2 : ℝ) ^ d)⁻¹ ^ n)) :=
          (summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ (by
            have : (2 : ℝ) ^ (1 : ℕ) < (2 : ℝ) ^ d := pow_lt_pow_right₀ (by norm_num) (by omega)
            linarith [pow_one (2 : ℝ)]))).mul_left _
        refine h1.congr fun n => ?_
        have hle0 : (-(n : ℤ)) ≤ 0 := by omega
        simp only [if_pos hle0, zpow_neg, zpow_natCast]
        rw [inv_pow, inv_pow, ← pow_mul, ← pow_mul, mul_comm d n]
    exact Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) hbd_k (hgeom.mul_left _)
  have hKk_tsum_eq_ψ : ∀ u : Space d, ∑' k : ℤ, K_k k u = ψ u := by
    intro u
    have hterm_int : ∀ k : ℤ, Integrable (fun ξ : Space d => g_k k ξ * ePhase (inner ℝ u ξ)) volume := fun k =>
      ((hgk_sm_cpt k).1.continuous.mul (continuous_ePhase.comp (continuous_const.inner continuous_id))).integrable_of_hasCompactSupport
        ((hgk_sm_cpt k).2.of_isClosed_subset (isClosed_tsupport _) (closure_mono fun ξ hξ h0 => hξ (by simp [h0])))
    have hnorm_sum : Summable (fun k : ℤ => ∫ ξ : Space d, ‖g_k k ξ * ePhase (inner ℝ u ξ)‖) := by
      refine hgk_L1_summ.congr fun k => ?_
      congr 1; funext ξ; rw [norm_mul (g_k k ξ), norm_ePhase, mul_one]
    have hswap := integral_tsum_of_summable_integral_norm hterm_int hnorm_sum
    dsimp only [K_k, invFourierTransform]
    rw [hswap]
    have hae_sum : (fun ξ : Space d => ∑' k : ℤ, g_k k ξ * ePhase (inner ℝ u ξ)) =ᵐ[volume]
        fun ξ : Space d => ψhat ξ * ePhase (inner ℝ u ξ) := by
      haveI : Nontrivial (Space d) := by
        refine ⟨⟨EuclideanSpace.single (⟨0, by omega⟩ : Fin d) (1 : ℝ), 0, fun h => ?_⟩⟩
        have h1 : ‖EuclideanSpace.single (⟨0, by omega⟩ : Fin d) (1 : ℝ)‖ = ‖(0 : Space d)‖ := congrArg norm h
        simp at h1
      have h0_null : volume ({(0 : Space d)} : Set (Space d)) = 0 := measure_singleton 0
      filter_upwards [compl_mem_ae_iff.mpr h0_null] with ξ hξ
      have hξ_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
      have hs := (hη_sum ‖ξ‖ hξ_pos).mul_right (ψhat ξ * ePhase (inner ℝ u ξ))
      rw [one_mul] at hs
      refine (hs.congr_fun fun k => ?_).tsum_eq
      dsimp only [g_k]; ring
    rw [integral_congr_ae hae_sum]
    have hinv_eq : ∫ ξ : Space d, ψhat ξ * ePhase (inner ℝ u ξ) = (𝓕⁻ (𝓕 ψ : SchwartzMap (Space d) ℂ)) u := by
      have h1 : (fun ξ : Space d => ψhat ξ * ePhase (inner ℝ u ξ)) =
          fun ξ => (𝓕 ψ : SchwartzMap (Space d) ℂ) ξ * ePhase (inner ℝ u ξ) := by
        funext ξ; dsimp only [ψhat]; rw [fourierTransform_eq_mathlib_fourier, ← SchwartzMap.fourier_coe ψ]
      rw [h1]
      change invFourierTransform (fun ξ => (𝓕 ψ : SchwartzMap (Space d) ℂ) ξ) u = _
      rw [invFourierTransform_eq_mathlib_fourierInv]
      exact (congrFun (SchwartzMap.fourierInv_coe (𝓕 ψ : SchwartzMap (Space d) ℂ)) u).symm
    rw [hinv_eq, FourierTransform.fourierInv_fourier_eq ψ]
  have hKk_bdd : ∀ (k : ℤ) (u : Space d), ‖K_k k u‖ ≤ ∫ ξ : Space d, ‖g_k k ξ‖ := fun k u => by
    unfold K_k invFourierTransform
    calc ‖∫ ξ : Space d, g_k k ξ * ePhase (inner ℝ u ξ)‖
        ≤ ∫ ξ : Space d, ‖g_k k ξ * ePhase (inner ℝ u ξ)‖ := norm_integral_le_integral_norm _
      _ = ∫ ξ : Space d, ‖g_k k ξ‖ := by congr 1; funext ξ; rw [norm_mul, norm_ePhase, mul_one]
  dsimp only
  simp_rw [show ∀ k : ℤ,
      (∫ z : Space d, invFourierTransform (fun ξ : Space d => η ((2 : ℝ) ^ (-k) * ‖ξ‖) * fourierTransform (fun y => ψ y) ξ) (x - z) *
        (∫ r in Ioi (0 : ℝ), ∫ y : Space d, h (y, r) * smoothedSphereMeasure (fun ρ => χ (ρ / (2 : ℝ) ^ k)) (y, r) z)) =
      ∫ r in Ioi (0 : ℝ), ∫ y : Space d, (∫ w : Space d, K_k k (x - y - w) ∂(sphereMeasure d r)) * h (y, r) from hSk_conv_eq]
  let ω_d : ℝ := ((volume : Measure (Space d)).toSphere univ).toReal
  have hω_nn : 0 ≤ ω_d := ENNReal.toReal_nonneg
  let μ_ry : Measure (Space d × ℝ) := volume.prod (volume.restrict (Ioi (0 : ℝ)))
  let B_box : Set (Space d × ℝ) := Metric.closedBall (0 : Space d) R₂ ×ˢ Icc R₁ R₂
  have hBbox_fin : μ_ry B_box < ⊤ := by
    dsimp only [μ_ry, B_box]; rw [Measure.prod_prod]
    exact ENNReal.mul_lt_top measure_closedBall_lt_top
      (lt_of_le_of_lt (Measure.restrict_le_self _) (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top))
  have hinner_cont_k : ∀ (k : ℤ),
      Continuous (fun p : Space d × ℝ => ∫ w : Space d, K_k k (x - p.1 - w) ∂(sphereMeasure d p.2)) := fun k =>
    (continuous_integral_sphereMeasure_sub
      (invFourierTransform_continuous_and_bound (hgk_sm_cpt k).1.continuous (hgk_sm_cpt k).2).1
      (hKk_bdd k)).comp ((continuous_const.prodMk continuous_fst).prodMk continuous_snd)
  have hint_k_ry : ∀ k : ℤ,
      Integrable (fun p : Space d × ℝ => (∫ w : Space d, K_k k (x - p.1 - w) ∂(sphereMeasure d p.2)) * h₀ p) μ_ry := by
    intro k
    have hKk_cont : Continuous (K_k k) :=
      (invFourierTransform_continuous_and_bound (hgk_sm_cpt k).1.continuous (hgk_sm_cpt k).2).1
    refine ⟨((hinner_cont_k k).stronglyMeasurable.mul hh₀_sm).aestronglyMeasurable, ?_⟩
    change ∫⁻ p : Space d × ℝ, ‖(∫ w : Space d, K_k k (x - p.1 - w) ∂(sphereMeasure d p.2)) * h₀ p‖ₑ ∂μ_ry < ⊤
    let Ck : ℝ := R₂ ^ (d - 1) * ω_d * (∫ ξ : Space d, ‖g_k k ξ‖) * M₀
    have hle : ∫⁻ p : Space d × ℝ, ‖(∫ w : Space d, K_k k (x - p.1 - w) ∂(sphereMeasure d p.2)) * h₀ p‖ₑ ∂μ_ry ≤
        ENNReal.ofReal Ck * μ_ry B_box := by
      calc _ ≤ ∫⁻ p : Space d × ℝ, B_box.indicator (fun _ => ENNReal.ofReal Ck) p ∂μ_ry := by
            refine lintegral_mono fun p => ?_
            by_cases hp : p ∈ B_box
            · rw [Set.indicator_of_mem hp]
              rw [← ofReal_norm_eq_enorm', norm_mul]
              refine ENNReal.ofReal_le_ofReal ?_
              have hsph_le := norm_integral_sphereMeasure_sub_le hR₁_pos hKk_cont (hKk_bdd k) x p.1 hp.2
              exact mul_le_mul hsph_le (hh₀_bdd p) (norm_nonneg _)
                (mul_nonneg (mul_nonneg (pow_nonneg (by linarith) _) hω_nn) (integral_nonneg fun _ => norm_nonneg _))
            · rw [Set.indicator_of_notMem hp]
              have h0 : h₀ p = 0 := by
                by_contra hne; have hs := hh₀_supp p.1 p.2 hne
                exact hp ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hs.1, hs.2⟩
              rw [h0, mul_zero, enorm_zero]
        _ = ENNReal.ofReal Ck * μ_ry B_box := by
            rw [lintegral_indicator (measurableSet_closedBall.prod measurableSet_Icc), setLIntegral_const]
    exact lt_of_le_of_lt hle (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hBbox_fin)
  have hterm_ry_eq : ∀ k : ℤ,
      (∫ r in Ioi (0 : ℝ), ∫ y : Space d, (∫ w : Space d, K_k k (x - y - w) ∂(sphereMeasure d r)) * h (y, r)) =
      ∫ p : Space d × ℝ, (∫ w : Space d, K_k k (x - p.1 - w) ∂(sphereMeasure d p.2)) * h₀ p ∂μ_ry := by
    intro k
    rw [integral_prod_symm _ (hint_k_ry k)]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae hae_r_y] with r hr_y
    refine integral_congr_ae ?_
    filter_upwards [hr_y] with y hy; rw [hy]
  simp_rw [hterm_ry_eq]
  have hsumm_ry : Summable (fun k : ℤ =>
      ∫ p : Space d × ℝ, ‖(∫ w : Space d, K_k k (x - p.1 - w) ∂(sphereMeasure d p.2)) * h₀ p‖ ∂μ_ry) := by
    let C_ry : ℝ := R₂ ^ (d - 1) * ω_d * M₀ * (μ_ry B_box).toReal
    refine Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) (fun k => ?_)
      (hgk_L1_summ.mul_left C_ry)
    have hKk_cont : Continuous (K_k k) :=
      (invFourierTransform_continuous_and_bound (hgk_sm_cpt k).1.continuous (hgk_sm_cpt k).2).1
    calc ∫ p : Space d × ℝ, ‖(∫ w : Space d, K_k k (x - p.1 - w) ∂(sphereMeasure d p.2)) * h₀ p‖ ∂μ_ry
        ≤ ∫ p : Space d × ℝ, B_box.indicator (fun _ => R₂ ^ (d - 1) * ω_d * (∫ ξ : Space d, ‖g_k k ξ‖) * M₀) p ∂μ_ry := by
          refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
            ((integrable_indicator_iff (measurableSet_closedBall.prod measurableSet_Icc)).mpr
              (integrableOn_const (hs := hBbox_fin.ne))) (ae_of_all _ fun p => ?_)
          dsimp only
          by_cases hp : p ∈ B_box
          · rw [Set.indicator_of_mem hp, norm_mul]
            have hsph_le := norm_integral_sphereMeasure_sub_le hR₁_pos hKk_cont (hKk_bdd k) x p.1 hp.2
            exact mul_le_mul hsph_le (hh₀_bdd p) (norm_nonneg _)
              (mul_nonneg (mul_nonneg (pow_nonneg (by linarith) _) hω_nn) (integral_nonneg fun _ => norm_nonneg _))
          · rw [Set.indicator_of_notMem hp]
            have h0 : h₀ p = 0 := by
              by_contra hne; have hs := hh₀_supp p.1 p.2 hne
              exact hp ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hs.1, hs.2⟩
            rw [h0, mul_zero, norm_zero]
      _ = C_ry * ∫ ξ : Space d, ‖g_k k ξ‖ := by
          rw [integral_indicator (measurableSet_closedBall.prod measurableSet_Icc), setIntegral_const, smul_eq_mul, Measure.real]
          dsimp only [C_ry]; ring
  rw [integral_tsum_of_summable_integral_norm hint_k_ry hsumm_ry]
  have hpt_sph : ∀ p : Space d × ℝ, 0 < p.2 →
      (∑' k : ℤ, (∫ w : Space d, K_k k (x - p.1 - w) ∂(sphereMeasure d p.2)) * h₀ p) =
        (∫ w : Space d, ψ (x - p.1 - w) ∂(sphereMeasure d p.2)) * h₀ p := by
    intro p hp
    haveI : IsFiniteMeasure (sphereMeasure d p.2) := by
      haveI : IsFiniteMeasure (Measure.map (fun u : Metric.sphere (0 : Space d) 1 => p.2 • (u : Space d))
          (volume : Measure (Space d)).toSphere) := Measure.isFiniteMeasure_map _ _
      exact ⟨by simp only [sphereMeasure, smul_apply, smul_eq_mul]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
    rw [tsum_mul_right]
    congr 1
    have hint_w : ∀ k : ℤ, Integrable (fun w : Space d => K_k k (x - p.1 - w)) (sphereMeasure d p.2) := fun k =>
      (integrable_const (∫ ξ : Space d, ‖g_k k ξ‖)).mono'
        (((invFourierTransform_continuous_and_bound (hgk_sm_cpt k).1.continuous (hgk_sm_cpt k).2).1.comp
          (continuous_const.sub continuous_id)).aestronglyMeasurable)
        (ae_of_all _ fun w => hKk_bdd k _)
    have hsumm_w : Summable (fun k : ℤ => ∫ w : Space d, ‖K_k k (x - p.1 - w)‖ ∂(sphereMeasure d p.2)) := by
      refine Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) (fun k => ?_)
        (hgk_L1_summ.mul_left ((sphereMeasure d p.2 univ).toReal))
      calc ∫ w : Space d, ‖K_k k (x - p.1 - w)‖ ∂(sphereMeasure d p.2)
          ≤ ∫ _ : Space d, (∫ ξ : Space d, ‖g_k k ξ‖) ∂(sphereMeasure d p.2) :=
            integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) (integrable_const _)
              (ae_of_all _ fun w => hKk_bdd k _)
        _ = (sphereMeasure d p.2 univ).toReal * ∫ ξ : Space d, ‖g_k k ξ‖ := by
            rw [integral_const, smul_eq_mul]; rfl
    rw [integral_tsum_of_summable_integral_norm hint_w hsumm_w]
    congr 1; funext w; exact hKk_tsum_eq_ψ (x - p.1 - w)
  have hae_pos : ∀ᵐ p ∂μ_ry, 0 < p.2 :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi)
  rw [integral_congr_ae (hae_pos.mono fun p hp => hpt_sph p hp)]
  have hint_ψ_ry : Integrable (fun p : Space d × ℝ => (∫ w : Space d, ψ (x - p.1 - w) ∂(sphereMeasure d p.2)) * h₀ p) μ_ry := by
    obtain ⟨Cψ, hCψ⟩ := ψ.decay' 0 0
    let Cψ' : ℝ := max Cψ 0
    have hψ_bdd : ∀ u : Space d, ‖ψ u‖ ≤ Cψ' := fun u => by
      have := hCψ u; simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at this
      exact this.trans (le_max_left _ _)
    have hinner_cont : Continuous (fun p : Space d × ℝ => ∫ w : Space d, ψ (x - p.1 - w) ∂(sphereMeasure d p.2)) :=
      (continuous_integral_sphereMeasure_sub ψ.continuous hψ_bdd).comp
        ((continuous_const.prodMk continuous_fst).prodMk continuous_snd)
    refine ⟨(hinner_cont.stronglyMeasurable.mul hh₀_sm).aestronglyMeasurable, ?_⟩
    change ∫⁻ p : Space d × ℝ, ‖(∫ w : Space d, ψ (x - p.1 - w) ∂(sphereMeasure d p.2)) * h₀ p‖ₑ ∂μ_ry < ⊤
    let Ctot : ℝ := R₂ ^ (d - 1) * ω_d * Cψ' * M₀
    have hle : ∫⁻ p : Space d × ℝ, ‖(∫ w : Space d, ψ (x - p.1 - w) ∂(sphereMeasure d p.2)) * h₀ p‖ₑ ∂μ_ry ≤
        ENNReal.ofReal Ctot * μ_ry B_box := by
      calc _ ≤ ∫⁻ p : Space d × ℝ, B_box.indicator (fun _ => ENNReal.ofReal Ctot) p ∂μ_ry := by
            refine lintegral_mono fun p => ?_
            by_cases hp : p ∈ B_box
            · rw [Set.indicator_of_mem hp]
              rw [← ofReal_norm_eq_enorm', norm_mul]
              refine ENNReal.ofReal_le_ofReal ?_
              have hsph_le := norm_integral_sphereMeasure_sub_le hR₁_pos ψ.continuous hψ_bdd x p.1 hp.2
              exact mul_le_mul hsph_le (hh₀_bdd p) (norm_nonneg _)
                (mul_nonneg (mul_nonneg (pow_nonneg (by linarith) _) hω_nn) (le_max_right _ _))
            · rw [Set.indicator_of_notMem hp]
              have h0 : h₀ p = 0 := by
                by_contra hne; have hs := hh₀_supp p.1 p.2 hne
                exact hp ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hs.1, hs.2⟩
              rw [h0, mul_zero, enorm_zero]
        _ = ENNReal.ofReal Ctot * μ_ry B_box := by
            rw [lintegral_indicator (measurableSet_closedBall.prod measurableSet_Icc), setLIntegral_const]
    exact lt_of_le_of_lt hle (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hBbox_fin)
  rw [integral_prod_symm _ hint_ψ_ry]
  unfold sphereConvOp
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae hae_r_y] with r hr_y
  refine integral_congr_ae ?_
  filter_upwards [hr_y] with y hy; rw [hy]

/-- **Section 7.2 (Theorem 1.1(ii))**: Problem 10 & Hypothesis `Sph(p, d)` for every
Schwartz `ψ ∈ 𝒮(ℝ^d)` with `∂^α ψ̂(0) = 0` (`|α| < d + 2`). -/
theorem thm_1_1_ii_from_cont_annular
    (d : ℕ) (hd : 3 ≤ d) (p : ℝ) (hp1 : 1 < p) (hpc : p < pCrit d)
    (hCont : ContAnnularProp d p)
    (ψ : SchwartzMap (Space d) ℂ)
    (hψ_vanish : ∀ k : ℕ, k < d + 2 →
      iteratedFDeriv ℝ k (fourierTransform (fun x => ψ x)) 0 = 0) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (h : Space d × ℝ → ℂ),
        AEStronglyMeasurable h (volume.prod volume) →
        (∃ M R₁ R₂ : ℝ, 0 < R₁ ∧ R₁ < R₂ ∧
          (∀ z, ‖h z‖ ≤ M) ∧
          (∀ y r, h (y, r) ≠ 0 → ‖y‖ ≤ R₂ ∧ r ∈ Icc R₁ R₂)) →
        eLpNorm (sphereConvOp (fun x => ψ x) h) (ENNReal.ofReal p) volume ≤
          ENNReal.ofReal C *
            (∫⁻ r in Ioi (0 : ℝ),
              ENNReal.ofReal (r ^ (d - 1)) *
                ∫⁻ y : Space d, (ENNReal.ofReal ‖h (y, r)‖) ^ p) ^ (1 / p) := by
  obtain ⟨η, χ, hη_smooth, hη_cpt, hη_supp, hχ_smooth, hχ_cpt, hχ_supp, hχ_one, hη_sum⟩ :=
    exists_dyadic_radial_partition
  have hχ_Ioi : tsupport χ ⊆ Ioi (0 : ℝ) :=
    hχ_supp.trans (fun ρ hρ => lt_trans (by norm_num : (0 : ℝ) < 1 / 4) hρ.1)
  obtain ⟨C_χ, hC_χ_pos, hCont_sph, _⟩ := hCont χ hχ_smooth hχ_cpt hχ_Ioi
  obtain ⟨C_K, hC_K_pos, hK_L1⟩ := dyadic_piece_L1_bound hd ψ hψ_vanish hη_smooth hη_cpt hη_supp
  obtain ⟨S_dyad, hS_dyad_pos, hS_dyad_bound⟩ :=
    tsum_ofReal_dyadic_two_sided_le (dyadic_low_exp_pos hd hp1) (dyadic_high_exp_neg hd hp1)
  refine ⟨S_dyad * (C_K * C_χ), by positivity, ?_⟩
  intro h hh_meas hh_supp
  obtain ⟨hdecomp, hmeas_k⟩ :=
    sphereConvOp_dyadic_decomp hd ψ hψ_vanish hη_smooth hη_cpt hη_supp
      hχ_smooth hχ_cpt hχ_supp hχ_one hη_sum h hh_meas hh_supp
  let Hnorm : ℝ≥0∞ :=
    (∫⁻ r in Ioi (0 : ℝ),
      ENNReal.ofReal (r ^ (d - 1)) *
        ∫⁻ y : Space d, (ENNReal.ofReal ‖h (y, r)‖) ^ p) ^ (1 / p)
  have hfun_eq :
      sphereConvOp (fun x => ψ x) h =
        (fun x => ∑' k : ℤ,
          let K_k : Space d → ℂ := invFourierTransform
            (fun ξ : Space d => η ((2 : ℝ) ^ (-k) * ‖ξ‖) * fourierTransform (fun y => ψ y) ξ)
          let S_k : Space d → ℂ := fun z =>
            ∫ r in Ioi (0 : ℝ),
              ∫ y : Space d,
                h (y, r) * smoothedSphereMeasure (fun ρ => χ (ρ / (2 : ℝ) ^ k)) (y, r) z
          ∫ z : Space d, K_k (x - z) * S_k z) := funext hdecomp
  rw [hfun_eq]
  have htsum := eLpNorm_tsum_le_of_one_lt hp1 (F := fun k x =>
    let K_k : Space d → ℂ := invFourierTransform
      (fun ξ : Space d => η ((2 : ℝ) ^ (-k) * ‖ξ‖) * fourierTransform (fun y => ψ y) ξ)
    let S_k : Space d → ℂ := fun z =>
      ∫ r in Ioi (0 : ℝ),
        ∫ y : Space d,
          h (y, r) * smoothedSphereMeasure (fun ρ => χ (ρ / (2 : ℝ) ^ k)) (y, r) z
    ∫ z : Space d, K_k (x - z) * S_k z) (fun k => (hmeas_k k).2.2)
  refine le_trans htsum ?_
  have hterm : ∀ k : ℤ,
      eLpNorm (fun x =>
        let K_k : Space d → ℂ := invFourierTransform
          (fun ξ : Space d => η ((2 : ℝ) ^ (-k) * ‖ξ‖) * fourierTransform (fun y => ψ y) ξ)
        let S_k : Space d → ℂ := fun z =>
          ∫ r in Ioi (0 : ℝ),
            ∫ y : Space d,
              h (y, r) * smoothedSphereMeasure (fun ρ => χ (ρ / (2 : ℝ) ^ k)) (y, r) z
        ∫ z : Space d, K_k (x - z) * S_k z) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal
        (if k ≤ 0 then ((2 : ℝ) ^ k) ^ ((2 : ℝ) + (d : ℝ) / p)
         else ((2 : ℝ) ^ k) ^ (-2 * (d : ℝ) - 2 + (d : ℝ) / p)) *
      (ENNReal.ofReal (C_K * C_χ) * Hnorm) := by
    intro k
    have hlam_pos : (0 : ℝ) < (2 : ℝ) ^ k := zpow_pos two_pos k
    have hm := hmeas_k k
    have hY := young_conv_eLpNorm_le hp1 hm.1 hm.2.1
    have hS := scaled_cont_annular_bound hd hp1 hχ_smooth hχ_cpt hχ_Ioi hC_χ_pos hCont_sph
      ((2 : ℝ) ^ k) hlam_pos h hh_meas hh_supp
    have hK := hK_L1 k
    refine le_trans hY ?_
    refine le_trans (mul_le_mul' hK hS) ?_
    rw [← mul_assoc, ← mul_assoc]
    refine mul_le_mul' (le_of_eq ?_) le_rfl
    by_cases hk : k ≤ 0
    · simp only [if_pos hk]
      have h1 : 0 ≤ C_K * ((2 : ℝ) ^ k) ^ ((d : ℝ) + 2) :=
        mul_nonneg hC_K_pos.le (Real.rpow_pos_of_pos hlam_pos _).le
      have h2 : 0 ≤ ((2 : ℝ) ^ k) ^ ((2 : ℝ) + (d : ℝ) / p) :=
        (Real.rpow_pos_of_pos hlam_pos _).le
      rw [← ENNReal.ofReal_mul h1, ← ENNReal.ofReal_mul h2]
      congr 1
      have hexp :
          ((2 : ℝ) ^ k) ^ ((d : ℝ) + 2) * ((2 : ℝ) ^ k) ^ (-(d : ℝ) + (d : ℝ) / p) =
            ((2 : ℝ) ^ k) ^ ((2 : ℝ) + (d : ℝ) / p) := by
        rw [← Real.rpow_add hlam_pos]
        congr 1
        ring
      calc C_K * ((2 : ℝ) ^ k) ^ ((d : ℝ) + 2) * (C_χ * ((2 : ℝ) ^ k) ^ (-(d : ℝ) + (d : ℝ) / p))
          = (((2 : ℝ) ^ k) ^ ((d : ℝ) + 2) * ((2 : ℝ) ^ k) ^ (-(d : ℝ) + (d : ℝ) / p)) * (C_K * C_χ) := by
            ring
        _ = ((2 : ℝ) ^ k) ^ ((2 : ℝ) + (d : ℝ) / p) * (C_K * C_χ) := by rw [hexp]
    · simp only [if_neg hk]
      have h1 : 0 ≤ C_K * ((2 : ℝ) ^ k) ^ (-((d : ℝ) + 2)) :=
        mul_nonneg hC_K_pos.le (Real.rpow_pos_of_pos hlam_pos _).le
      have h2 : 0 ≤ ((2 : ℝ) ^ k) ^ (-2 * (d : ℝ) - 2 + (d : ℝ) / p) :=
        (Real.rpow_pos_of_pos hlam_pos _).le
      rw [← ENNReal.ofReal_mul h1, ← ENNReal.ofReal_mul h2]
      congr 1
      have hexp :
          ((2 : ℝ) ^ k) ^ (-((d : ℝ) + 2)) * ((2 : ℝ) ^ k) ^ (-(d : ℝ) + (d : ℝ) / p) =
            ((2 : ℝ) ^ k) ^ (-2 * (d : ℝ) - 2 + (d : ℝ) / p) := by
        rw [← Real.rpow_add hlam_pos]
        congr 1
        ring
      calc C_K * ((2 : ℝ) ^ k) ^ (-((d : ℝ) + 2)) * (C_χ * ((2 : ℝ) ^ k) ^ (-(d : ℝ) + (d : ℝ) / p))
          = (((2 : ℝ) ^ k) ^ (-((d : ℝ) + 2)) * ((2 : ℝ) ^ k) ^ (-(d : ℝ) + (d : ℝ) / p)) * (C_K * C_χ) := by
            ring
        _ = ((2 : ℝ) ^ k) ^ (-2 * (d : ℝ) - 2 + (d : ℝ) / p) * (C_K * C_χ) := by rw [hexp]
  calc ∑' k : ℤ, eLpNorm (fun x =>
          let K_k : Space d → ℂ := invFourierTransform
            (fun ξ : Space d => η ((2 : ℝ) ^ (-k) * ‖ξ‖) * fourierTransform (fun y => ψ y) ξ)
          let S_k : Space d → ℂ := fun z =>
            ∫ r in Ioi (0 : ℝ),
              ∫ y : Space d,
                h (y, r) * smoothedSphereMeasure (fun ρ => χ (ρ / (2 : ℝ) ^ k)) (y, r) z
          ∫ z : Space d, K_k (x - z) * S_k z) (ENNReal.ofReal p) volume
      ≤ ∑' k : ℤ,
          ENNReal.ofReal
            (if k ≤ 0 then ((2 : ℝ) ^ k) ^ ((2 : ℝ) + (d : ℝ) / p)
             else ((2 : ℝ) ^ k) ^ (-2 * (d : ℝ) - 2 + (d : ℝ) / p)) *
          (ENNReal.ofReal (C_K * C_χ) * Hnorm) :=
        ENNReal.tsum_le_tsum hterm
    _ = (∑' k : ℤ,
          ENNReal.ofReal
            (if k ≤ 0 then ((2 : ℝ) ^ k) ^ ((2 : ℝ) + (d : ℝ) / p)
             else ((2 : ℝ) ^ k) ^ (-2 * (d : ℝ) - 2 + (d : ℝ) / p))) *
          (ENNReal.ofReal (C_K * C_χ) * Hnorm) := ENNReal.tsum_mul_right
    _ ≤ ENNReal.ofReal S_dyad * (ENNReal.ofReal (C_K * C_χ) * Hnorm) :=
        mul_le_mul' hS_dyad_bound le_rfl
    _ = ENNReal.ofReal (S_dyad * (C_K * C_χ)) * Hnorm := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul hS_dyad_pos.le]

end

end ZeroLossLocalSmoothing.Proofs
