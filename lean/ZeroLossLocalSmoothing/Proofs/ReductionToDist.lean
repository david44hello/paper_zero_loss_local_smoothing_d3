-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ZeroLossLocalSmoothing.Proofs.Wave2Interfaces
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Proposition 2.5 (`prop:reduction-to-dist`): Reduction of Theorem 1.1(i) to the Master Distribution Estimate

Proves `prop_2_5_reduction_to_dist`: for every `d ≥ 3` and `1 < p < pCrit d`,
`MasterDistEst d` + `FPAsympProp d` imply `DiscreteHalfWaveBound d p`.
-/

@[expose] public section

open Finset MeasureTheory Set
open scoped ENNReal ContDiff RealInnerProductSpace

namespace ZeroLossLocalSmoothing.Proofs

noncomputable section

/-! ### 1. Basic Metric Properties of `euclidParamNorm` -/

private lemma euclidParamNorm_nonneg {d : ℕ} (P : Param d) : 0 ≤ euclidParamNorm P :=
  Real.sqrt_nonneg _

private lemma euclidParamNorm_self_sub {d : ℕ} (P : Param d) : euclidParamNorm (P - P) = 0 := by
  simp [euclidParamNorm]

private lemma euclidParamNorm_sub_comm {d : ℕ} (P Q : Param d) :
    euclidParamNorm (P - Q) = euclidParamNorm (Q - P) := by
  unfold euclidParamNorm
  have h1 : ‖(P - Q).1‖ = ‖(Q - P).1‖ := by simpa using norm_sub_rev P.1 Q.1
  have h2 : (P - Q).2 ^ 2 = (Q - P).2 ^ 2 := by
    show (P.2 - Q.2) ^ 2 = (Q.2 - P.2) ^ 2
    ring
  rw [h1, h2]

private lemma norm_fst_le_euclidParamNorm {d : ℕ} (P : Param d) :
    ‖P.1‖ ≤ euclidParamNorm P := by
  unfold euclidParamNorm
  calc ‖P.1‖ = Real.sqrt (‖P.1‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt (‖P.1‖ ^ 2 + P.2 ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg P.2])

private lemma abs_snd_le_euclidParamNorm {d : ℕ} (P : Param d) :
    |P.2| ≤ euclidParamNorm P := by
  unfold euclidParamNorm
  calc |P.2| = Real.sqrt (P.2 ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ Real.sqrt (‖P.1‖ ^ 2 + P.2 ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖P.1‖])

private lemma euclidParamNorm_add_le {d : ℕ} (P Q : Param d) :
    euclidParamNorm (P + Q) ≤ euclidParamNorm P + euclidParamNorm Q := by
  unfold euclidParamNorm
  have h1 : ‖(P + Q).1‖ ≤ ‖P.1‖ + ‖Q.1‖ := norm_add_le P.1 Q.1
  have h2 : |(P + Q).2| ≤ |P.2| + |Q.2| := abs_add_le P.2 Q.2
  have hsq : ‖(P + Q).1‖ ^ 2 + (P + Q).2 ^ 2 ≤
      (Real.sqrt (‖P.1‖ ^ 2 + P.2 ^ 2) + Real.sqrt (‖Q.1‖ ^ 2 + Q.2 ^ 2)) ^ 2 := by
    have hcs : ‖P.1‖ * ‖Q.1‖ + |P.2| * |Q.2| ≤
        Real.sqrt (‖P.1‖ ^ 2 + P.2 ^ 2) * Real.sqrt (‖Q.1‖ ^ 2 + Q.2 ^ 2) := by
      have hnonneg : 0 ≤ ‖P.1‖ * ‖Q.1‖ + |P.2| * |Q.2| := by positivity
      rw [← Real.sqrt_mul (by positivity)]
      rw [← Real.sqrt_sq hnonneg]
      apply Real.sqrt_le_sqrt
      have hsqP : |P.2| ^ 2 = P.2 ^ 2 := sq_abs _
      have hsqQ : |Q.2| ^ 2 = Q.2 ^ 2 := sq_abs _
      nlinarith [sq_nonneg (‖P.1‖ * |Q.2| - |P.2| * ‖Q.1‖)]
    have hA : ‖(P + Q).1‖ ^ 2 ≤ (‖P.1‖ + ‖Q.1‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h1 2
    have hB : (P + Q).2 ^ 2 ≤ (|P.2| + |Q.2|) ^ 2 := by
      rw [← sq_abs (P + Q).2]
      exact pow_le_pow_left₀ (abs_nonneg _) h2 2
    rw [add_sq, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    have hsqP : |P.2| ^ 2 = P.2 ^ 2 := sq_abs _
    have hsqQ : |Q.2| ^ 2 = Q.2 ^ 2 := sq_abs _
    nlinarith
  exact Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩

private lemma euclidParamNorm_sub_le {d : ℕ} (P Q R : Param d) :
    euclidParamNorm (P - R) ≤ euclidParamNorm (P - Q) + euclidParamNorm (Q - R) := by
  have h : P - R = (P - Q) + (Q - R) := by abel
  rw [h]
  exact euclidParamNorm_add_le _ _

/-! ### 2. Continuity of `halfWaveAtom χ P` -/

private lemma ofReal_norm_eq_eNorm_r2d {E : Type*} [SeminormedAddCommGroup E] (x : E) :
    ENNReal.ofReal ‖x‖ = ‖x‖ₑ := by
  rw [ENNReal.ofReal_eq_coe_nnreal (norm_nonneg x)]
  rfl

private lemma continuous_ePhase {d : ℕ} (t : Space d → ℝ) (ht : Continuous t) :
    Continuous (fun x => ePhase (t x)) := by
  unfold ePhase
  fun_prop

private lemma norm_ePhase (t : ℝ) : ‖ePhase t‖ = 1 := by
  unfold ePhase
  have h : (2 * Real.pi * Complex.I * (t : ℂ)) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

private lemma continuous_halfWaveAtom {d : ℕ} (hd : 1 ≤ d)
    (χ : ℝ → ℂ)
    (hχ_smooth : ContDiff ℝ (∞ : WithTop ℕ∞) χ)
    (hχ_cs : HasCompactSupport χ)
    (hχ_supp : tsupport χ ⊆ Ioi (0 : ℝ))
    (P : Param d) :
    Continuous (halfWaveAtom χ P) := by
  unfold halfWaveAtom invFourierTransform
  set g : Space d → ℂ := fun ξ =>
    if ‖ξ‖ = 0 then 0
    else ((P.2 / ‖ξ‖) ^ sDecay d : ℝ) •
      (χ ‖ξ‖ * ePhase (-(‖ξ‖ * P.2 + inner ℝ P.1 ξ)))
  have hχ_cont : Continuous χ := hχ_smooth.continuous
  have h0_notin : (0 : ℝ) ∉ tsupport χ := fun h => by
    have := hχ_supp h
    exact lt_irrefl 0 this
  have hs_nn : 0 ≤ sDecay d := by
    unfold sDecay
    have hdR : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hg_cont : Continuous g := by
    rw [continuous_iff_continuousAt]
    intro ξ₀
    by_cases hξ₀ : ‖ξ₀‖ = 0
    · have hopen : (tsupport χ)ᶜ ∈ nhds (0 : ℝ) :=
        isClosed_tsupport χ |>.isOpen_compl.mem_nhds h0_notin
      have hpre : (fun ξ : Space d => ‖ξ‖) ⁻¹' (tsupport χ)ᶜ ∈ nhds ξ₀ := by
        rw [← hξ₀] at hopen
        exact continuous_norm.continuousAt.preimage_mem_nhds hopen
      have hEq : g =ᶠ[nhds ξ₀] fun _ => (0 : ℂ) := by
        filter_upwards [hpre] with ξ hξ
        simp only [g]
        split_ifs with h0
        · rfl
        · have hχ0 : χ ‖ξ‖ = 0 := image_eq_zero_of_notMem_tsupport hξ
          simp [hχ0]
      exact continuousAt_const.congr hEq.symm
    · have hopen : {ξ : Space d | ‖ξ‖ ≠ 0} ∈ nhds ξ₀ :=
        (isOpen_ne.preimage continuous_norm).mem_nhds hξ₀
      have hEq : g =ᶠ[nhds ξ₀] fun ξ =>
          ((P.2 / ‖ξ‖) ^ sDecay d : ℝ) •
            (χ ‖ξ‖ * ePhase (-(‖ξ‖ * P.2 + inner ℝ P.1 ξ))) := by
        filter_upwards [hopen] with ξ hξ
        simp only [g]
        rw [if_neg hξ]
      refine ContinuousAt.congr ?_ hEq.symm
      have h1 : ContinuousAt (fun ξ : Space d => (P.2 / ‖ξ‖) ^ sDecay d) ξ₀ :=
        (continuousAt_const.div continuous_norm.continuousAt hξ₀).rpow_const (Or.inr hs_nn)
      have h2 : ContinuousAt (fun ξ : Space d => χ ‖ξ‖) ξ₀ :=
        hχ_cont.continuousAt.comp continuous_norm.continuousAt
      have h3 : ContinuousAt (fun ξ : Space d => ePhase (-(‖ξ‖ * P.2 + inner ℝ P.1 ξ))) ξ₀ :=
        (continuous_ePhase (fun ξ : Space d => -(‖ξ‖ * P.2 + inner ℝ P.1 ξ))
          (by fun_prop)).continuousAt
      exact h1.smul (h2.mul h3)
  have hg_cs : HasCompactSupport g := by
    obtain ⟨B, _, hB⟩ := (hχ_cs.isBounded.subset subset_rfl).exists_pos_norm_le
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Space d) B) ?_
    intro ξ hξ
    have hχne : χ ‖ξ‖ ≠ 0 := by
      intro h0
      apply hξ
      simp only [g]
      split_ifs <;> simp [h0]
    have hmem : ‖ξ‖ ∈ tsupport χ := subset_tsupport χ hχne
    have hle : ‖‖ξ‖‖ ≤ B := hB ‖ξ‖ hmem
    simpa [Metric.mem_closedBall, dist_eq_norm, Real.norm_of_nonneg (norm_nonneg ξ)] using hle
  have hg_int : Integrable (fun ξ => ‖g ξ‖) volume :=
    (hg_cont.integrable_of_hasCompactSupport hg_cs).norm
  refine MeasureTheory.continuous_of_dominated (bound := fun ξ => ‖g ξ‖) ?_ ?_ hg_int ?_
  · intro x
    refine (hg_cont.mul (continuous_ePhase (fun ξ : Space d => inner ℝ x ξ)
      (by fun_prop))).aestronglyMeasurable
  · intro x
    refine Filter.Eventually.of_forall fun ξ => ?_
    rw [norm_mul, norm_ePhase, mul_one]
  · refine Filter.Eventually.of_forall fun ξ => ?_
    exact continuous_const.mul (continuous_ePhase (fun x : Space d => inner ℝ x ξ) (by fun_prop))

/-! ### 3. Annulus Volume and Tail Integral Bounds (Pure Ball Volumes, No Polar Coordinates) -/

private lemma pow_sub_pow_le_mul_sub {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ∀ n : ℕ, 1 ≤ n → b ^ n - a ^ n ≤ (n : ℝ) * (b - a) * b ^ (n - 1) := by
  intro n hn
  induction n with
  | zero => omega
  | succ k ih =>
    rcases eq_or_ne k 0 with rfl | hk
    · simp
    · have ih' := ih (Nat.one_le_iff_ne_zero.mpr hk)
      have hstep : b ^ (k + 1) - a ^ (k + 1) = (b - a) * b ^ k + a * (b ^ k - a ^ k) := by
        rw [pow_succ, pow_succ]; ring
      have hkb : b * b ^ (k - 1) = b ^ k := by
        conv_rhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
        ring
      have h1 : a * (b ^ k - a ^ k) ≤ b * ((k : ℝ) * (b - a) * b ^ (k - 1)) := by
        have hba : 0 ≤ b ^ k - a ^ k := sub_nonneg.mpr (pow_le_pow_left₀ ha hab k)
        calc a * (b ^ k - a ^ k)
            ≤ b * (b ^ k - a ^ k) := mul_le_mul_of_nonneg_right hab hba
          _ ≤ b * ((k : ℝ) * (b - a) * b ^ (k - 1)) :=
              mul_le_mul_of_nonneg_left ih' (ha.trans hab)
      have h2 : b * ((k : ℝ) * (b - a) * b ^ (k - 1)) = (k : ℝ) * (b - a) * b ^ k := by
        calc b * ((k : ℝ) * (b - a) * b ^ (k - 1))
            = (k : ℝ) * (b - a) * (b * b ^ (k - 1)) := by ring
          _ = (k : ℝ) * (b - a) * b ^ k := by rw [hkb]
      rw [hstep, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      linarith

private lemma volume_closedBall_eq_volume_ball {d : ℕ} (hd : 1 ≤ d) (y : Space d)
    {r : ℝ} (_hr : 0 < r) :
    volume (Metric.closedBall y r) = volume (Metric.ball y r) := by
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have hsph : volume (Metric.sphere y r) = 0 := Measure.addHaar_sphere volume y r
  have hunion : Metric.closedBall y r = Metric.sphere y r ∪ Metric.ball y r := by
    ext x
    simp only [Metric.mem_closedBall, Metric.mem_ball, Metric.mem_sphere, Set.mem_union,
      le_iff_lt_or_eq, or_comm]
  rw [hunion]
  exact le_antisymm ((measure_union_le _ _).trans (by rw [hsph, zero_add]))
    (measure_mono Set.subset_union_right)

private lemma volume_annulus_le {d : ℕ} (hd : 3 ≤ d) (y : Space d) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) :
    volume {x : Space d | a ≤ ‖x - y‖ ∧ ‖x - y‖ ≤ b} ≤
      ENNReal.ofReal ((d : ℝ) * (b - a) * b ^ (d - 1)) *
        volume (Metric.closedBall (0 : Space d) 1) := by
  have hsub : {x : Space d | a ≤ ‖x - y‖ ∧ ‖x - y‖ ≤ b} ⊆
      Metric.closedBall y b \ Metric.ball y a := by
    intro x hx
    refine ⟨?_, ?_⟩
    · simpa [Metric.mem_closedBall, dist_eq_norm] using hx.2
    · simpa [Metric.mem_ball, dist_eq_norm, not_lt] using hx.1
  calc volume {x : Space d | a ≤ ‖x - y‖ ∧ ‖x - y‖ ≤ b}
      ≤ volume (Metric.closedBall y b \ Metric.ball y a) := measure_mono hsub
    _ = volume (Metric.closedBall y b) - volume (Metric.ball y a) := by
        refine measure_sdiff (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall hab))
          measurableSet_ball.nullMeasurableSet ?_
        exact (measure_ball_lt_top).ne
    _ = ENNReal.ofReal (b ^ d) * volume (Metric.closedBall (0 : Space d) 1) -
          ENNReal.ofReal (a ^ d) * volume (Metric.closedBall (0 : Space d) 1) := by
        have hb : 0 ≤ b := ha.trans hab
        have hfb : volume (Metric.closedBall y b) =
            ENNReal.ofReal (b ^ d) * volume (Metric.closedBall (0 : Space d) 1) := by
          rw [Measure.addHaar_closedBall volume y hb, finrank_euclideanSpace_fin,
              volume_closedBall_eq_volume_ball (by omega) (0 : Space d) zero_lt_one]
        have hfa : volume (Metric.ball y a) =
            ENNReal.ofReal (a ^ d) * volume (Metric.closedBall (0 : Space d) 1) := by
          rcases ha.eq_or_lt with rfl | ha_pos
          · have hd0 : d ≠ 0 := by omega
            simp [zero_pow hd0]
          · rw [← volume_closedBall_eq_volume_ball (by omega) y ha_pos,
                Measure.addHaar_closedBall volume y ha_pos.le, finrank_euclideanSpace_fin,
                volume_closedBall_eq_volume_ball (by omega) (0 : Space d) zero_lt_one]
        rw [hfb, hfa]
    _ = ENNReal.ofReal (b ^ d - a ^ d) * volume (Metric.closedBall (0 : Space d) 1) := by
        rw [← ENNReal.sub_mul (fun _ _ => (measure_closedBall_lt_top).ne)]
        rw [ENNReal.ofReal_sub _ (pow_nonneg ha d)]
    _ ≤ ENNReal.ofReal ((d : ℝ) * (b - a) * b ^ (d - 1)) *
          volume (Metric.closedBall (0 : Space d) 1) := by
        refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
        exact pow_sub_pow_le_mul_sub ha hab d (by omega)

private lemma tsum_inv_mul_succ_le_one :
    (∑' k : ℕ, ENNReal.ofReal (((k + 1 : ℝ) * (k + 2 : ℝ))⁻¹)) ≤ 1 := by
  refine ENNReal.tsum_le_of_sum_range_le fun n => ?_
  have hsum : ∑ k ∈ Finset.range n, ENNReal.ofReal (((k + 1 : ℝ) * (k + 2 : ℝ))⁻¹) =
      ENNReal.ofReal (∑ k ∈ Finset.range n, ((k + 1 : ℝ) * (k + 2 : ℝ))⁻¹) := by
    rw [ENNReal.ofReal_sum_of_nonneg]
    intro k _; positivity
  rw [hsum]
  refine ENNReal.ofReal_le_one.mpr ?_
  have htel : ∑ k ∈ Finset.range n, ((k + 1 : ℝ) * (k + 2 : ℝ))⁻¹ =
      1 - ((n + 1 : ℝ))⁻¹ := by
    have hsplit : ∀ k : ℕ, ((k + 1 : ℝ) * (k + 2 : ℝ))⁻¹ =
        ((k + 1 : ℝ))⁻¹ - (((k + 1 : ℕ) + 1 : ℝ))⁻¹ := by
      intro k
      push_cast
      have h1 : (k : ℝ) + 1 ≠ 0 := by positivity
      have h2 : (k : ℝ) + 1 + 1 ≠ 0 := by positivity
      have h3 : (k : ℝ) + 2 = (k : ℝ) + 1 + 1 := by ring
      rw [h3]
      field_simp
      ring
    simp_rw [hsplit]
    have := Finset.sum_range_sub' (fun k : ℕ => ((k + 1 : ℝ))⁻¹) n
    simpa using this
  rw [htel]
  have : 0 ≤ ((n + 1 : ℝ))⁻¹ := by positivity
  linarith

private lemma tail_lintegral_le {d : ℕ} (hd : 3 ≤ d) (y : Space d) {r R : ℝ}
    (hr : 1 ≤ r) (hR : 1 ≤ R) (N : ℕ) (hN : d + 1 ≤ N) :
    ∫⁻ x in {x : Space d | R < |‖x - y‖ - r|},
      ENNReal.ofReal ((1 + |‖x - y‖ - r|) ^ (-(N : ℝ))) ≤
      ENNReal.ofReal (2 ^ (N + 1) * (d : ℝ) * r ^ (d - 1) *
        R ^ (-((N - d - 1 : ℕ) : ℝ))) * volume (Metric.closedBall (0 : Space d) 1) := by
  let A : ℕ → Set (Space d) := fun k =>
    {x : Space d | R + (k : ℝ) ≤ |‖x - y‖ - r| ∧ |‖x - y‖ - r| ≤ R + (k : ℝ) + 1}
  have hcov : {x : Space d | R < |‖x - y‖ - r|} ⊆ ⋃ k : ℕ, A k := by
    intro x hx
    simp only [mem_ofPred_eq] at hx
    refine mem_iUnion.mpr ⟨Nat.floor (|‖x - y‖ - r| - R), ?_⟩
    have hnn : 0 ≤ |‖x - y‖ - r| - R := by linarith
    have hle : (Nat.floor (|‖x - y‖ - r| - R) : ℝ) ≤ |‖x - y‖ - r| - R := Nat.floor_le hnn
    have hlt : |‖x - y‖ - r| - R < (Nat.floor (|‖x - y‖ - r| - R) : ℝ) + 1 := Nat.lt_floor_add_one _
    exact ⟨by linarith, by linarith⟩
  calc ∫⁻ x in {x : Space d | R < |‖x - y‖ - r|},
          ENNReal.ofReal ((1 + |‖x - y‖ - r|) ^ (-(N : ℝ)))
      ≤ ∫⁻ x in ⋃ k : ℕ, A k, ENNReal.ofReal ((1 + |‖x - y‖ - r|) ^ (-(N : ℝ))) :=
        lintegral_mono_set hcov
    _ ≤ ∑' k : ℕ, ∫⁻ x in A k, ENNReal.ofReal ((1 + |‖x - y‖ - r|) ^ (-(N : ℝ))) :=
        lintegral_iUnion_le _ _
    _ ≤ ∑' k : ℕ,
          (ENNReal.ofReal (2 ^ (N + 1) * (d : ℝ) * r ^ (d - 1) *
              R ^ (-((N - d - 1 : ℕ) : ℝ))) * volume (Metric.closedBall (0 : Space d) 1)) *
            ENNReal.ofReal (((k + 1 : ℝ) * (k + 2 : ℝ))⁻¹) := by
        have hterm_le : ∀ k : ℕ,
            ∫⁻ x in A k, ENNReal.ofReal ((1 + |‖x - y‖ - r|) ^ (-(N : ℝ))) ≤
              (ENNReal.ofReal (2 ^ (N + 1) * (d : ℝ) * r ^ (d - 1) *
                  R ^ (-((N - d - 1 : ℕ) : ℝ))) * volume (Metric.closedBall (0 : Space d) 1)) *
                ENNReal.ofReal (((k + 1 : ℝ) * (k + 2 : ℝ))⁻¹) := by
         intro k
         have hvol_k : volume (A k) ≤
             ENNReal.ofReal (2 * (d : ℝ) * r ^ (d - 1) * (2 + R + (k : ℝ)) ^ (d - 1)) *
               volume (Metric.closedBall (0 : Space d) 1) := by
           let B₁ : Set (Space d) :=
             {x | r + R + (k : ℝ) ≤ ‖x - y‖ ∧ ‖x - y‖ ≤ r + R + (k : ℝ) + 1}
           let B₂ : Set (Space d) :=
             {x | max 0 (r - (R + (k : ℝ) + 1)) ≤ ‖x - y‖ ∧
                  ‖x - y‖ ≤ max 0 (r - (R + (k : ℝ)))}
           have hsub_k : A k ⊆ B₁ ∪ B₂ := by
             intro x hx
             simp only [A, mem_ofPred_eq] at hx
             by_cases hge : r ≤ ‖x - y‖
             · left
               have habs : |‖x - y‖ - r| = ‖x - y‖ - r := abs_of_nonneg (by linarith)
               rw [habs] at hx
               exact ⟨by linarith, by linarith⟩
             · right
               have habs : |‖x - y‖ - r| = r - ‖x - y‖ := by rw [abs_of_neg (by linarith)]; ring
               rw [habs] at hx
               exact ⟨max_le (norm_nonneg _) (by linarith), le_max_of_le_right (by linarith)⟩
           have hB1 : volume B₁ ≤
               ENNReal.ofReal ((d : ℝ) * r ^ (d - 1) * (2 + R + (k : ℝ)) ^ (d - 1)) *
                 volume (Metric.closedBall (0 : Space d) 1) := by
             have h1 := volume_annulus_le hd y
               (a := r + R + (k : ℝ)) (b := r + R + (k : ℝ) + 1) (by positivity) (by linarith)
             refine h1.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl)
             have hdiff : r + R + (k : ℝ) + 1 - (r + R + (k : ℝ)) = 1 := by ring
             rw [hdiff, mul_one]
             have hrad : r + R + (k : ℝ) + 1 ≤ r * (2 + R + (k : ℝ)) := by nlinarith
             calc (d : ℝ) * (r + R + (k : ℝ) + 1) ^ (d - 1)
                 ≤ (d : ℝ) * (r * (2 + R + (k : ℝ))) ^ (d - 1) := by gcongr
               _ = (d : ℝ) * r ^ (d - 1) * (2 + R + (k : ℝ)) ^ (d - 1) := by
                   rw [mul_pow]; ring
           have hB2 : volume B₂ ≤
               ENNReal.ofReal ((d : ℝ) * r ^ (d - 1) * (2 + R + (k : ℝ)) ^ (d - 1)) *
                 volume (Metric.closedBall (0 : Space d) 1) := by
             have h1 := volume_annulus_le hd y
               (a := max 0 (r - (R + (k : ℝ) + 1))) (b := max 0 (r - (R + (k : ℝ))))
               (le_max_left _ _) (max_le_max_left 0 (by linarith))
             refine h1.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl)
             have hdiff : max 0 (r - (R + (k : ℝ))) - max 0 (r - (R + (k : ℝ) + 1)) ≤ 1 := by
               rcases le_total 0 (r - (R + (k : ℝ) + 1)) with h | h
               · rw [max_eq_right h, max_eq_right (by linarith)]; linarith
               · rw [max_eq_left h]
                 rcases le_total 0 (r - (R + (k : ℝ))) with h' | h'
                 · rw [max_eq_right h']; linarith
                 · rw [max_eq_left h']; linarith
             have hrad : max 0 (r - (R + (k : ℝ))) ≤ r * (2 + R + (k : ℝ)) := by
               refine max_le (by positivity) ?_
               nlinarith
             calc (d : ℝ) * (max 0 (r - (R + (k : ℝ))) - max 0 (r - (R + (k : ℝ) + 1))) *
                     (max 0 (r - (R + (k : ℝ)))) ^ (d - 1)
                 ≤ (d : ℝ) * 1 * (r * (2 + R + (k : ℝ))) ^ (d - 1) := by
                   have hnn_d : 0 ≤ max 0 (r - (R + (k : ℝ))) - max 0 (r - (R + (k : ℝ) + 1)) :=
                     sub_nonneg.mpr (max_le_max_left 0 (by linarith))
                   gcongr
               _ = (d : ℝ) * r ^ (d - 1) * (2 + R + (k : ℝ)) ^ (d - 1) := by
                   rw [mul_one, mul_pow]; ring
           calc volume (A k) ≤ volume (B₁ ∪ B₂) := measure_mono hsub_k
             _ ≤ volume B₁ + volume B₂ := measure_union_le _ _
             _ ≤ ENNReal.ofReal ((d : ℝ) * r ^ (d - 1) * (2 + R + (k : ℝ)) ^ (d - 1)) *
                   volume (Metric.closedBall (0 : Space d) 1) +
                 ENNReal.ofReal ((d : ℝ) * r ^ (d - 1) * (2 + R + (k : ℝ)) ^ (d - 1)) *
                   volume (Metric.closedBall (0 : Space d) 1) := add_le_add hB1 hB2
             _ = ENNReal.ofReal (2 * (d : ℝ) * r ^ (d - 1) * (2 + R + (k : ℝ)) ^ (d - 1)) *
                   volume (Metric.closedBall (0 : Space d) 1) := by
                 rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
                 congr 2; ring
         have hint_k : ∀ x ∈ A k,
             ENNReal.ofReal ((1 + |‖x - y‖ - r|) ^ (-(N : ℝ))) ≤
               ENNReal.ofReal (2 ^ N * (2 + R + (k : ℝ)) ^ (-(N : ℝ))) := by
           intro x hx
           refine ENNReal.ofReal_le_ofReal ?_
           have hpos : 0 < (2 + R + (k : ℝ)) / 2 := by positivity
           have hge : (2 + R + (k : ℝ)) / 2 ≤ 1 + |‖x - y‖ - r| := by linarith [hx.1]
           calc (1 + |‖x - y‖ - r|) ^ (-(N : ℝ))
               ≤ ((2 + R + (k : ℝ)) / 2) ^ (-(N : ℝ)) :=
                 Real.rpow_le_rpow_of_nonpos hpos hge (by simp)
             _ = 2 ^ N * (2 + R + (k : ℝ)) ^ (-(N : ℝ)) := by
                 rw [Real.rpow_neg (by positivity), Real.rpow_natCast, div_pow, inv_div,
                     Real.rpow_neg (by positivity), Real.rpow_natCast, div_eq_mul_inv, mul_comm]
         have hAk_meas : MeasurableSet (A k) := by
           have hc : Continuous (fun x : Space d => |‖x - y‖ - r|) := by fun_prop
           exact (isClosed_le continuous_const hc).measurableSet.inter
             (isClosed_le hc continuous_const).measurableSet
         calc ∫⁻ x in A k, ENNReal.ofReal ((1 + |‖x - y‖ - r|) ^ (-(N : ℝ)))
             ≤ ∫⁻ _x in A k, ENNReal.ofReal (2 ^ N * (2 + R + (k : ℝ)) ^ (-(N : ℝ))) :=
               setLIntegral_mono' hAk_meas hint_k
           _ = ENNReal.ofReal (2 ^ N * (2 + R + (k : ℝ)) ^ (-(N : ℝ))) * volume (A k) := by
               simp
           _ ≤ ENNReal.ofReal (2 ^ N * (2 + R + (k : ℝ)) ^ (-(N : ℝ))) *
                 (ENNReal.ofReal (2 * (d : ℝ) * r ^ (d - 1) * (2 + R + (k : ℝ)) ^ (d - 1)) *
                   volume (Metric.closedBall (0 : Space d) 1)) :=
               mul_le_mul' le_rfl hvol_k
           _ = ENNReal.ofReal (2 ^ (N + 1) * (d : ℝ) * r ^ (d - 1) *
                 ((2 + R + (k : ℝ)) ^ (d - 1) * (2 + R + (k : ℝ)) ^ (-(N : ℝ)))) *
                 volume (Metric.closedBall (0 : Space d) 1) := by
               rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
               congr 2; rw [pow_succ]; ring
           _ ≤ (ENNReal.ofReal (2 ^ (N + 1) * (d : ℝ) * r ^ (d - 1) *
                 R ^ (-((N - d - 1 : ℕ) : ℝ))) * volume (Metric.closedBall (0 : Space d) 1)) *
               ENNReal.ofReal (((k + 1 : ℝ) * (k + 2 : ℝ))⁻¹) := by
               rw [mul_right_comm _ (volume (Metric.closedBall (0 : Space d) 1)),
                   ← ENNReal.ofReal_mul (by positivity)]
               refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
               have hbase : 0 < 2 + R + (k : ℝ) := by positivity
               have hexp : (2 + R + (k : ℝ)) ^ (d - 1) * (2 + R + (k : ℝ)) ^ (-(N : ℝ)) =
                   (2 + R + (k : ℝ)) ^ (-(2 : ℝ)) *
                     (2 + R + (k : ℝ)) ^ (-((N - d - 1 : ℕ) : ℝ)) := by
                 rw [← Real.rpow_natCast (2 + R + (k : ℝ)) (d - 1),
                     ← Real.rpow_add hbase, ← Real.rpow_add hbase]
                 congr 1
                 have hcast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
                   rw [Nat.cast_sub (by omega : 1 ≤ d)]; simp
                 have hcast2 : ((N - d - 1 : ℕ) : ℝ) = (N : ℝ) - (d : ℝ) - 1 := by
                   rw [Nat.cast_sub (by omega : 1 ≤ N - d), Nat.cast_sub (by omega : d ≤ N)]; simp
                 rw [hcast, hcast2]; ring
               rw [hexp]
               have hpart1 : (2 + R + (k : ℝ)) ^ (-(2 : ℝ)) ≤
                   ((k + 1 : ℝ) * (k + 2 : ℝ))⁻¹ := by
                 rw [Real.rpow_neg hbase.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
                     Real.rpow_natCast]
                 rw [inv_le_inv₀ (by positivity) (by positivity)]
                 nlinarith
               have hpart2 : (2 + R + (k : ℝ)) ^ (-((N - d - 1 : ℕ) : ℝ)) ≤
                   R ^ (-((N - d - 1 : ℕ) : ℝ)) :=
                 Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by simp)
               have hprod : (2 + R + (k : ℝ)) ^ (-(2 : ℝ)) *
                   (2 + R + (k : ℝ)) ^ (-((N - d - 1 : ℕ) : ℝ)) ≤
                   ((k + 1 : ℝ) * (k + 2 : ℝ))⁻¹ * R ^ (-((N - d - 1 : ℕ) : ℝ)) :=
                 mul_le_mul hpart1 hpart2 (by positivity) (by positivity)
               calc 2 ^ (N + 1) * (d : ℝ) * r ^ (d - 1) *
                     ((2 + R + (k : ℝ)) ^ (-(2 : ℝ)) *
                       (2 + R + (k : ℝ)) ^ (-((N - d - 1 : ℕ) : ℝ)))
                   ≤ 2 ^ (N + 1) * (d : ℝ) * r ^ (d - 1) *
                     (((k + 1 : ℝ) * (k + 2 : ℝ))⁻¹ * R ^ (-((N - d - 1 : ℕ) : ℝ))) := by
                     gcongr
                   _ = 2 ^ (N + 1) * (d : ℝ) * r ^ (d - 1) *
                       R ^ (-((N - d - 1 : ℕ) : ℝ)) * ((k + 1 : ℝ) * (k + 2 : ℝ))⁻¹ := by ring
        rw [tsum_eq_iSup_sum, tsum_eq_iSup_sum]
        exact iSup_le fun s => le_iSup_of_le s (Finset.sum_le_sum fun k _ => hterm_le k)
    _ = (ENNReal.ofReal (2 ^ (N + 1) * (d : ℝ) * r ^ (d - 1) *
            R ^ (-((N - d - 1 : ℕ) : ℝ))) * volume (Metric.closedBall (0 : Space d) 1)) *
          ∑' k : ℕ, ENNReal.ofReal (((k + 1 : ℝ) * (k + 2 : ℝ))⁻¹) := by
        rw [ENNReal.tsum_mul_left]
    _ ≤ (ENNReal.ofReal (2 ^ (N + 1) * (d : ℝ) * r ^ (d - 1) *
            R ^ (-((N - d - 1 : ℕ) : ℝ))) * volume (Metric.closedBall (0 : Space d) 1)) * 1 :=
        mul_le_mul' le_rfl tsum_inv_mul_succ_le_one
    _ = ENNReal.ofReal (2 ^ (N + 1) * (d : ℝ) * r ^ (d - 1) *
          R ^ (-((N - d - 1 : ℕ) : ℝ))) * volume (Metric.closedBall (0 : Space d) 1) := mul_one _

/-! ### 4. Finite Vitali `3B` Greedy Ball Covering -/

private lemma finite_vitali_3B {d : ℕ}
    (S : Finset (Param d)) (center : Param d → Param d) (rad : Param d → ℝ)
    (hrad : ∀ P ∈ S, 0 < rad P) :
    ∃ D : Finset (Param d),
      D ⊆ S ∧
      (∀ P ∈ D, ∀ Q ∈ D, P ≠ Q → rad P + rad Q ≤ euclidParamNorm (center P - center Q)) ∧
      (∀ P ∈ S, ∃ Q ∈ D, rad P ≤ rad Q ∧ euclidParamNorm (center P - center Q) < rad P + rad Q) := by
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | _ n ih =>
    rcases S.eq_empty_or_nonempty with rfl | hS
    · exact ⟨∅, Finset.empty_subset _, by simp, by simp⟩
    · obtain ⟨Q, hQ_mem, hQ_max⟩ := Finset.exists_max_image S rad hS
      let S' : Finset (Param d) :=
        S.filter (fun P => rad P + rad Q ≤ euclidParamNorm (center P - center Q))
      have hS'_sub : S' ⊆ S := Finset.filter_subset _ _
      have hQ_not : Q ∉ S' := by
        simp only [S', Finset.mem_filter, euclidParamNorm_self_sub, not_and, not_le]
        intro _
        linarith [hrad Q hQ_mem]
      have hcard : S'.card < n := by
        rw [← hn]
        exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hS'_sub, fun h => hQ_not (h ▸ hQ_mem)⟩)
      obtain ⟨D', hD'_sub, hD'_disj, hD'_cov⟩ :=
        ih S'.card hcard S' (fun P hP => hrad P (hS'_sub hP)) rfl
      refine ⟨insert Q D', Finset.insert_subset hQ_mem (hD'_sub.trans hS'_sub), ?_, ?_⟩
      · intro P₁ hP₁ P₂ hP₂ hne
        rcases Finset.mem_insert.mp hP₁ with rfl | hP₁'
        · rcases Finset.mem_insert.mp hP₂ with rfl | hP₂'
          · exact absurd rfl hne
          · have hmem := (Finset.mem_filter.mp (hD'_sub hP₂')).2
            rw [euclidParamNorm_sub_comm]
            linarith
        · rcases Finset.mem_insert.mp hP₂ with rfl | hP₂'
          · exact (Finset.mem_filter.mp (hD'_sub hP₁')).2
          · exact hD'_disj P₁ hP₁' P₂ hP₂' hne
      · intro P hP
        by_cases hlt : euclidParamNorm (center P - center Q) < rad P + rad Q
        · exact ⟨Q, Finset.mem_insert_self Q D', hQ_max P hP, hlt⟩
        · have hP' : P ∈ S' := Finset.mem_filter.mpr ⟨hP, not_lt.mp hlt⟩
          obtain ⟨Q', hQ'_mem, hQ'_rad, hQ'_dist⟩ := hD'_cov P hP'
          exact ⟨Q', Finset.mem_insert_of_mem hQ'_mem, hQ'_rad, hQ'_dist⟩

/-! ### 5. One-Dimensional Parameter Density `u(P)` -/

private def densitySet {d : ℕ} (E : Finset (Param d)) (L : ℝ) (P : Param d) : Set ℝ :=
  {v : ℝ | ∃ x : Param d, ∃ h : ℝ,
    1 ≤ h ∧ h ≤ L ∧ euclidParamNorm (P - x) < h ∧
    v = ((E.filter (fun Q => euclidParamNorm (Q - x) < h)).card : ℝ) / h}

private def paramDensity {d : ℕ} (E : Finset (Param d)) (L : ℝ) (P : Param d) : ℝ :=
  sSup (densitySet E L P)

private lemma densitySet_nonempty {d : ℕ} {E : Finset (Param d)} {L : ℝ} {P : Param d}
    (hL : 1 ≤ L) : (densitySet E L P).Nonempty :=
  ⟨((E.filter (fun Q => euclidParamNorm (Q - P) < 1)).card : ℝ) / 1,
    P, 1, le_rfl, hL, by rw [euclidParamNorm_self_sub]; norm_num, rfl⟩

private lemma densitySet_bddAbove {d : ℕ} (E : Finset (Param d)) (L : ℝ) (P : Param d) :
    BddAbove (densitySet E L P) := by
  refine ⟨(E.card : ℝ), ?_⟩
  rintro v ⟨x, h, hh1, _, _, rfl⟩
  have hcard : ((E.filter (fun Q => euclidParamNorm (Q - x) < h)).card : ℝ) ≤ (E.card : ℝ) := by
    exact_mod_cast Finset.card_filter_le _ _
  calc ((E.filter (fun Q => euclidParamNorm (Q - x) < h)).card : ℝ) / h
      ≤ ((E.filter (fun Q => euclidParamNorm (Q - x) < h)).card : ℝ) / 1 :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg _) zero_lt_one hh1
    _ ≤ (E.card : ℝ) := by simpa using hcard

private lemma one_le_paramDensity {d : ℕ} {E : Finset (Param d)} {L : ℝ} {P : Param d}
    (hP : P ∈ E) (hL : 1 ≤ L) : 1 ≤ paramDensity E L P := by
  have hmem : ((E.filter (fun Q => euclidParamNorm (Q - P) < 1)).card : ℝ) / 1 ∈
      densitySet E L P :=
    ⟨P, 1, le_rfl, hL, by rw [euclidParamNorm_self_sub]; norm_num, rfl⟩
  have h1 : (1 : ℝ) ≤ ((E.filter (fun Q => euclidParamNorm (Q - P) < 1)).card : ℝ) / 1 := by
    rw [div_one]
    have : 1 ≤ (E.filter (fun Q => euclidParamNorm (Q - P) < 1)).card :=
      Finset.one_le_card.mpr ⟨P, Finset.mem_filter.mpr ⟨hP, by rw [euclidParamNorm_self_sub]; norm_num⟩⟩
    exact_mod_cast this
  exact h1.trans (le_csSup (densitySet_bddAbove E L P) hmem)

private lemma paramDensity_le_card {d : ℕ} {E : Finset (Param d)} {L : ℝ} {P : Param d}
    (hL : 1 ≤ L) : paramDensity E L P ≤ (E.card : ℝ) :=
  csSup_le (densitySet_nonempty hL) fun _ ⟨x, h, hh1, _, _, hv⟩ => by
    rw [hv]
    have hcard : ((E.filter (fun Q => euclidParamNorm (Q - x) < h)).card : ℝ) ≤ (E.card : ℝ) := by
      exact_mod_cast Finset.card_filter_le _ _
    exact (div_le_div_of_nonneg_left (by positivity) zero_lt_one hh1).trans (by simpa using hcard)

private lemma card_div_le_paramDensity {d : ℕ} {E : Finset (Param d)} {L : ℝ} {P x : Param d}
    {h : ℝ} (hh1 : 1 ≤ h) (hhL : h ≤ L) (hPx : euclidParamNorm (P - x) < h) :
    ((E.filter (fun Q => euclidParamNorm (Q - x) < h)).card : ℝ) / h ≤ paramDensity E L P :=
  le_csSup (densitySet_bddAbove E L P) ⟨x, h, hh1, hhL, hPx, rfl⟩

private lemma exists_density_witness {d : ℕ} {E : Finset (Param d)} {L : ℝ} {P : Param d}
    (hP : P ∈ E) (hL : 1 ≤ L) :
    ∃ x : Param d, ∃ h : ℝ,
      1 ≤ h ∧ h ≤ L ∧ euclidParamNorm (P - x) < h ∧
      paramDensity E L P / 2 < ((E.filter (fun Q => euclidParamNorm (Q - x) < h)).card : ℝ) / h := by
  have hpos : 0 < paramDensity E L P := by linarith [one_le_paramDensity hP hL]
  obtain ⟨v, ⟨x, h, hh1, hhL, hPx, rfl⟩, hv⟩ :=
    exists_lt_of_lt_csSup (densitySet_nonempty hL) (half_lt_self hpos)
  exact ⟨x, h, hh1, hhL, hPx, hv⟩

/-! ### 6. Dyadic Scale Helpers and Geometric Series -/

private lemma nat_log2_bounds {x : ℝ} (hx : 1 ≤ x) :
    let m := Nat.log 2 (Nat.floor x)
    (2 : ℝ) ^ m ≤ x ∧ x < 2 * (2 : ℝ) ^ m := by
  intro m
  have hfl_pos : 0 < Nat.floor x := Nat.floor_pos.mpr hx
  have hlo : 2 ^ m ≤ Nat.floor x := Nat.pow_log_le_self 2 hfl_pos.ne'
  have hhi : Nat.floor x < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by norm_num) (Nat.floor x)
  have hloR : ((2 : ℝ) ^ m) ≤ (Nat.floor x : ℝ) := by exact_mod_cast hlo
  have hhiR : (Nat.floor x : ℝ) + 1 ≤ (2 : ℝ) ^ (m + 1) := by
    have : Nat.floor x + 1 ≤ 2 ^ (m + 1) := hhi
    exact_mod_cast this
  constructor
  · exact hloR.trans (Nat.floor_le (by linarith))
  · calc x < (Nat.floor x : ℝ) + 1 := Nat.lt_floor_add_one x
      _ ≤ (2 : ℝ) ^ (m + 1) := hhiR
      _ = 2 * (2 : ℝ) ^ m := by rw [pow_succ]; ring

private lemma int_log2_bounds {x : ℝ} (hx : 0 < x) :
    let j := Int.floor (Real.logb 2 x)
    (2 : ℝ) ^ j ≤ x ∧ x < (2 : ℝ) ^ (j + 1) := by
  intro j
  have hlo : (j : ℝ) ≤ Real.logb 2 x := Int.floor_le _
  have hhi : Real.logb 2 x < (j : ℝ) + 1 := Int.lt_floor_add_one _
  have h2gt : (1 : ℝ) < 2 := by norm_num
  have hrpow : (2 : ℝ) ^ (Real.logb 2 x) = x := Real.rpow_logb (by norm_num) (by norm_num) hx
  constructor
  · rw [← hrpow, ← Real.rpow_intCast]
    exact Real.rpow_le_rpow_of_exponent_le h2gt.le hlo
  · rw [← hrpow, ← Real.rpow_intCast, Int.cast_add, Int.cast_one]
    exact Real.rpow_lt_rpow_of_exponent_lt h2gt hhi

private lemma sum_two_zpow_le_two_mul_max (A : Finset ℤ) (hA : A.Nonempty) :
    ∑ j ∈ A, (2 : ℝ) ^ j ≤ 2 * (2 : ℝ) ^ (A.max' hA) := by
  let j₀ := A.max' hA
  let m₀ : ℕ := (j₀ - A.min' hA).toNat
  have hsub : A ⊆ (Finset.range (m₀ + 1)).image (fun t : ℕ => j₀ - (t : ℤ)) := by
    intro j hj
    have hle : j ≤ j₀ := Finset.le_max' A j hj
    have hge : A.min' hA ≤ j := Finset.min'_le A j hj
    refine Finset.mem_image.mpr ⟨(j₀ - j).toNat, ?_, ?_⟩
    · refine Finset.mem_range.mpr ?_
      dsimp only [m₀]; omega
    · dsimp only [j₀]; omega
  have hinj : Set.InjOn (fun t : ℕ => j₀ - (t : ℤ)) (Finset.range (m₀ + 1)) := by
    intro t₁ _ t₂ _ h
    dsimp only at h
    omega
  calc ∑ j ∈ A, (2 : ℝ) ^ j
      ≤ ∑ j ∈ (Finset.range (m₀ + 1)).image (fun t : ℕ => j₀ - (t : ℤ)), (2 : ℝ) ^ j :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    _ = ∑ t ∈ Finset.range (m₀ + 1), (2 : ℝ) ^ (j₀ - (t : ℤ)) :=
        Finset.sum_image (fun a ha b hb h => hinj ha hb h)
    _ = (2 : ℝ) ^ j₀ * ∑ t ∈ Finset.range (m₀ + 1), ((1 / 2 : ℝ)) ^ t := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast, one_div, inv_pow, div_eq_mul_inv]
    _ ≤ (2 : ℝ) ^ j₀ * 2 := by
        gcongr
        have hgeom : ∑ t ∈ Finset.range (m₀ + 1), ((1 / 2 : ℝ)) ^ t =
            2 * (1 - ((1 / 2 : ℝ)) ^ (m₀ + 1)) := by
          rw [geom_sum_eq (by norm_num)]
          ring
        rw [hgeom]
        have hnn : 0 ≤ ((1 / 2 : ℝ)) ^ (m₀ + 1) := by positivity
        linarith
    _ = 2 * (2 : ℝ) ^ j₀ := by ring

private lemma geom_sum_le_inv {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (s : Finset ℕ) :
    ∑ k ∈ s, r ^ k ≤ (1 - r)⁻¹ := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · rw [Finset.sum_empty]; exact inv_nonneg.mpr (sub_nonneg.mpr hr1.le)
  · let N := s.max' hs + 1
    have hsub : s ⊆ Finset.range N := fun k hk =>
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_max' s k hk))
    calc ∑ k ∈ s, r ^ k
        ≤ ∑ k ∈ Finset.range N, r ^ k :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => pow_nonneg hr0 _
      _ = (1 - r ^ N) / (1 - r) := by
          rw [geom_sum_eq hr1.ne]
          have hne : r - 1 ≠ 0 := sub_ne_zero.mpr hr1.ne
          have hne' : 1 - r ≠ 0 := sub_ne_zero.mpr hr1.ne'
          field_simp; ring
      _ ≤ 1 / (1 - r) := by
          refine div_le_div_of_nonneg_right ?_ (sub_nonneg.mpr hr1.le)
          linarith [pow_nonneg hr0 N]
      _ = (1 - r)⁻¹ := one_div _

private lemma tsum_int_dyadic_bound {p p₁ : ℝ} (hp1 : 1 < p) (hp_lt : p < p₁) :
    let r₁ : ℝ := (2 : ℝ) ^ (-(1 - 1 / p))
    let r₂ : ℝ := (2 : ℝ) ^ (1 - p₁ / p)
    (∑' n : ℤ, ENNReal.ofReal ((2 : ℝ) ^ n *
      (if n < 0 then (2 : ℝ) ^ (-n) else ((2 : ℝ) ^ n) ^ (-p₁)) ^ (1 / p))) ≤
      ENNReal.ofReal ((1 - r₁)⁻¹ + (1 - r₂)⁻¹) := by
  intro r₁ r₂
  have hp0 : 0 < p := by linarith
  have hr1_lt : r₁ < 1 := by
    refine Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) ?_
    have : 1 / p < 1 := (div_lt_one hp0).mpr hp1
    linarith
  have hr2_lt : r₂ < 1 := by
    refine Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) ?_
    have : 1 < p₁ / p := (one_lt_div hp0).mpr hp_lt
    linarith
  have hr1_pos : 0 < r₁ := Real.rpow_pos_of_pos (by norm_num) _
  have hr2_pos : 0 < r₂ := Real.rpow_pos_of_pos (by norm_num) _
  let f : ℤ → ℝ≥0∞ := fun n =>
    ENNReal.ofReal ((2 : ℝ) ^ n *
      (if n < 0 then (2 : ℝ) ^ (-n) else ((2 : ℝ) ^ n) ^ (-p₁)) ^ (1 / p))
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun s => ?_
  let sNeg : Finset ℕ := (s.filter (fun n => n < 0)).image Int.natAbs
  let sPos : Finset ℕ := (s.filter (fun n => ¬ n < 0)).image Int.toNat
  have hsplit : ∑ n ∈ s, f n =
      ∑ n ∈ s.filter (fun n => n < 0), f n + ∑ n ∈ s.filter (fun n => ¬ n < 0), f n :=
    (Finset.sum_filter_add_sum_filter_not s (fun n => n < 0) f).symm
  rw [hsplit]
  have hneg : ∑ n ∈ s.filter (fun n => n < 0), f n ≤ ENNReal.ofReal ((1 - r₁)⁻¹) := by
    have hle : ∑ n ∈ s.filter (fun n => n < 0), f n ≤
        ∑ m ∈ sNeg, ENNReal.ofReal (r₁ ^ m) := by
      have hterm : ∀ n ∈ s.filter (fun n => n < 0), f n = ENNReal.ofReal (r₁ ^ n.natAbs) := by
        intro n hn
        have hnlt : n < 0 := (Finset.mem_filter.mp hn).2
        simp only [f, if_pos hnlt]
        congr 1
        have hn_eq : -n = (n.natAbs : ℤ) := by omega
        have hn_eq' : n = -(n.natAbs : ℤ) := by omega
        generalize hm : n.natAbs = m at hn_eq hn_eq' ⊢
        rw [hn_eq, zpow_natCast, hn_eq', zpow_neg, zpow_natCast]
        have h2pow : (2 : ℝ) ^ m = (2 : ℝ) ^ (m : ℝ) :=
          (Real.rpow_natCast (2 : ℝ) m).symm
        rw [h2pow, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
            ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
            ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        have hr1pow : r₁ ^ m = (2 : ℝ) ^ (-(1 - 1 / p) * (m : ℝ)) := by
          dsimp only [r₁]
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        rw [hr1pow]
        congr 1; ring
      rw [Finset.sum_congr rfl hterm]
      have hinj : Set.InjOn Int.natAbs (s.filter (fun n => n < 0)) := by
        intro a ha b hb hab
        have ha' : a < 0 := (Finset.mem_filter.mp ha).2
        have hb' : b < 0 := (Finset.mem_filter.mp hb).2
        omega
      dsimp only [sNeg]
      rw [Finset.sum_image (fun a ha b hb h => hinj ha hb h)]
    refine hle.trans ?_
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => pow_nonneg hr1_pos.le _)]
    exact ENNReal.ofReal_le_ofReal (geom_sum_le_inv hr1_pos.le hr1_lt sNeg)
  have hpos : ∑ n ∈ s.filter (fun n => ¬ n < 0), f n ≤ ENNReal.ofReal ((1 - r₂)⁻¹) := by
    have hle : ∑ n ∈ s.filter (fun n => ¬ n < 0), f n ≤
        ∑ m ∈ sPos, ENNReal.ofReal (r₂ ^ m) := by
      have hterm : ∀ n ∈ s.filter (fun n => ¬ n < 0), f n = ENNReal.ofReal (r₂ ^ n.toNat) := by
        intro n hn
        have hnge : ¬ n < 0 := (Finset.mem_filter.mp hn).2
        simp only [f, if_neg hnge]
        congr 1
        have hn_eq : n = (n.toNat : ℤ) := by omega
        generalize hm : n.toNat = m at hn_eq ⊢
        rw [hn_eq, zpow_natCast]
        have h2pow : (2 : ℝ) ^ m = (2 : ℝ) ^ (m : ℝ) :=
          (Real.rpow_natCast (2 : ℝ) m).symm
        rw [h2pow, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
            ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
            ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        have hr2pow : r₂ ^ m = (2 : ℝ) ^ ((1 - p₁ / p) * (m : ℝ)) := by
          dsimp only [r₂]
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        rw [hr2pow]
        congr 1; ring
      rw [Finset.sum_congr rfl hterm]
      have hinj : Set.InjOn Int.toNat (s.filter (fun n => ¬ n < 0)) := by
        intro a ha b hb hab
        have ha' : 0 ≤ a := not_lt.mp (Finset.mem_filter.mp ha).2
        have hb' : 0 ≤ b := not_lt.mp (Finset.mem_filter.mp hb).2
        omega
      dsimp only [sPos]
      rw [Finset.sum_image (fun a ha b hb h => hinj ha hb h)]
    refine hle.trans ?_
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => pow_nonneg hr2_pos.le _)]
    exact ENNReal.ofReal_le_ofReal (geom_sum_le_inv hr2_pos.le hr2_lt sPos)
  calc ∑ n ∈ s.filter (fun n => n < 0), f n + ∑ n ∈ s.filter (fun n => ¬ n < 0), f n
      ≤ ENNReal.ofReal ((1 - r₁)⁻¹) + ENNReal.ofReal ((1 - r₂)⁻¹) := add_le_add hneg hpos
    _ = ENNReal.ofReal ((1 - r₁)⁻¹ + (1 - r₂)⁻¹) :=
        (ENNReal.ofReal_add (by positivity) (by positivity)).symm

private lemma lintegral_finset_sum_r2d {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ≥0∞} (hf : ∀ i ∈ s, Measurable (f i)) :
    ∫⁻ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫⁻ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hf_a : Measurable (f a) := hf a (Finset.mem_insert_self a s)
    have hf_s : ∀ i ∈ s, Measurable (f i) := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    rw [lintegral_add_left hf_a, ih hf_s]

/-! ### 7. Main Theorem: Proposition 2.5 (`prop:reduction-to-dist`) -/

set_option maxHeartbeats 800000 in
/-- **Proposition 2.5 (`prop:reduction-to-dist`)**: The master distribution estimate
`MasterDistEst d` together with the pointwise shell decay of `FPAsympProp d` implies
the discrete arbitrary-coefficient half-wave estimate `DiscreteHalfWaveBound d p` for
every `1 < p < pCrit d`. -/
theorem prop_2_5_reduction_to_dist
    (d : ℕ) (hd : 3 ≤ d)
    (hDist : MasterDistEst d)
    (hFP : FPAsympProp d)
    (p : ℝ) (hp1 : 1 < p) (hpc : p < pCrit d) :
    DiscreteHalfWaveBound d p := by
  intro χ hχ_smooth hχ_cs hχ_supp
  have hdR : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hp0 : 0 < p := by linarith
  have hpc_pos : 0 < pCrit d := by linarith
  -- Choose `δ := (1 - p / pCrit d) / 2 ∈ (0, 1)` so `p₁ := pCrit d * (1 - δ) > p`
  set δ : ℝ := (1 - p / pCrit d) / 2
  have hδ_pos : 0 < δ := by
    have : p / pCrit d < 1 := (div_lt_one hpc_pos).mpr hpc
    dsimp only [δ]; linarith
  have hδ_lt1 : δ < 1 := by
    have : 0 < p / pCrit d := div_pos hp0 hpc_pos
    dsimp only [δ]; linarith
  set p₁ : ℝ := pCrit d * (1 - δ)
  have hp_lt_p1 : p < p₁ := by
    dsimp only [p₁, δ]
    have : pCrit d * (1 - (1 - p / pCrit d) / 2) = (pCrit d + p) / 2 := by
      field_simp; ring
    linarith
  have hγ_pos : 0 < (1 - δ) / p - 1 / pCrit d := by
    have h1 : p / (p * pCrit d) < p₁ / (p * pCrit d) :=
      div_lt_div_of_pos_right hp_lt_p1 (mul_pos hp0 hpc_pos)
    have h2 : p / (p * pCrit d) = 1 / pCrit d := by field_simp
    have h3 : p₁ / (p * pCrit d) = (1 - δ) / p := by dsimp only [p₁]; field_simp
    linarith
  set γ : ℝ := (1 - δ) / p - 1 / pCrit d
  -- Obtain MasterDistEst constant `C_dist` and pointwise decay constant `C_N`
  obtain ⟨C_dist, hCdist_pos, hDist_bound⟩ := hDist χ hχ_smooth hχ_cs hχ_supp δ hδ_pos hδ_lt1
  obtain ⟨hFP_pt, _, _⟩ := hFP χ hχ_smooth hχ_cs hχ_supp
  set ζ : ℝ := δ / (2 * (d : ℝ))
  have hζ_pos : 0 < ζ := div_pos hδ_pos (by linarith)
  have hdζ_le : (d : ℝ) * ζ ≤ δ := by
    dsimp only [ζ]
    have hd_ne : (d : ℝ) ≠ 0 := by linarith
    have : (d : ℝ) * (δ / (2 * (d : ℝ))) = δ / 2 := by field_simp
    linarith
  set N_tail : ℕ := d + 1 + Nat.ceil (1 / ζ)
  have hN_ge : d + 1 ≤ N_tail := Nat.le_add_right _ _
  have hN_exp : (1 : ℝ) ≤ ((N_tail - d - 1 : ℕ) : ℝ) * ζ := by
    have hsub : N_tail - d - 1 = Nat.ceil (1 / ζ) := by dsimp only [N_tail]; omega
    rw [hsub]
    have hceil : 1 / ζ ≤ (Nat.ceil (1 / ζ) : ℝ) := Nat.le_ceil _
    have := mul_le_mul_of_nonneg_right hceil hζ_pos.le
    rwa [div_mul_cancel₀ _ hζ_pos.ne'] at this
  obtain ⟨C_N, hCN_pos, hFP_N⟩ := hFP_pt N_tail
  -- Unit closed ball volume as a finite positive real
  set cVol : ℝ := (volume (Metric.closedBall (0 : Space d) 1)).toReal
  have hcVol_ne_top : volume (Metric.closedBall (0 : Space d) 1) ≠ ⊤ :=
    (measure_closedBall_lt_top).ne
  have hcVol_eq : volume (Metric.closedBall (0 : Space d) 1) = ENNReal.ofReal cVol :=
    (ENNReal.ofReal_toReal hcVol_ne_top).symm
  have hcVol_nonneg : 0 ≤ cVol := ENNReal.toReal_nonneg
  -- Define all global constants independent of `Pset` and `c`
  set C_ann : ℝ := 28 * (d : ℝ) * (10 : ℝ) ^ (d - 1) * cVol
  set C_tail : ℝ := C_N * 2 ^ (N_tail + 1) * (d : ℝ) * 2 ^ (d - 1) * cVol
  set C_small : ℝ := max C_ann C_tail + 1
  have hCsmall_pos : 0 < C_small := by positivity
  set C_0 : ℝ := max (2 * C_small) C_dist
  have hC0_pos : 0 < C_0 := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  set r₁ : ℝ := (2 : ℝ) ^ (-(1 - 1 / p))
  set r₂ : ℝ := (2 : ℝ) ^ (1 - p₁ / p)
  set r₃ : ℝ := (2 : ℝ) ^ (-γ)
  have hr1_lt : r₁ < 1 := by
    refine Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) ?_
    have : 1 / p < 1 := (div_lt_one hp0).mpr hp1
    linarith
  have hr2_lt : r₂ < 1 := by
    refine Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) ?_
    have : 1 < p₁ / p := (one_lt_div hp0).mpr hp_lt_p1
    linarith
  have hr3_lt : r₃ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hr3_pos : 0 < r₃ := Real.rpow_pos_of_pos (by norm_num) _
  set S_n : ℝ := (1 - r₁)⁻¹ + (1 - r₂)⁻¹
  have hSn_pos : 0 < S_n := by
    have : 0 < (1 - r₁)⁻¹ := inv_pos.mpr (sub_pos.mpr hr1_lt)
    have : 0 < (1 - r₂)⁻¹ := inv_pos.mpr (sub_pos.mpr hr2_lt)
    linarith
  set C_final : ℝ :=
    2 * (1 - r₃)⁻¹ * ((4 : ℝ) ^ (1 / pCrit d) * (4 * C_0 ^ (1 / p) * S_n))
  have hCfinal_pos : 0 < C_final := by
    have : 0 < (1 - r₃)⁻¹ := inv_pos.mpr (sub_pos.mpr hr3_lt)
    positivity
  refine ⟨C_final ^ p, Real.rpow_pos_of_pos hCfinal_pos p, ?_⟩
  -- Main proof for fixed `Pset`, `c`
  intro Pset hsep hr c
  let Pset₀ : Finset (Param d) := Pset.filter (fun P => c P ≠ 0)
  have hsum_eq : (fun x => ∑ P ∈ Pset, c P * halfWaveAtom χ P x) =
      (fun x => ∑ P ∈ Pset₀, c P * halfWaveAtom χ P x) := by
    ext x
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun P _ hnot => ?_
    have hc0 : c P = 0 := by
      by_contra hne
      exact hnot (Finset.mem_filter.mpr ⟨‹_›, hne⟩)
    simp [hc0]
  rw [hsum_eq]
  -- Radius scale `radScale P = Nat.log 2 (Nat.floor P.2)` and amplitude scale `ampScale P = ⌊log₂ ‖c P‖⌋`
  let radScale : Param d → ℕ := fun P => Nat.log 2 (Nat.floor P.2)
  let ampScale : Param d → ℤ := fun P => Int.floor (Real.logb 2 ‖c P‖)
  let Mset : Finset ℕ := Pset₀.image radScale
  let Jset : Finset ℤ := Pset₀.image ampScale
  let E : ℕ → ℤ → Finset (Param d) := fun m j =>
    Pset₀.filter (fun P => radScale P = m ∧ ampScale P = j)
  let Mj : ℤ → ℝ := fun j => ∑ m ∈ Mset, ((2 : ℝ) ^ m) ^ (d - 1) * ((E m j).card : ℝ)
  let densScale : ℕ → ℤ → Param d → ℕ := fun m j P =>
    Nat.log 2 (Nat.floor (paramDensity (E m j) ((2 : ℝ) ^ m) P))
  let Kset : Finset ℕ := Finset.range (Pset₀.card + 1)
  let S : ℕ → ℤ → ℕ → Finset (Param d) := fun m j k =>
    (E m j).filter (fun P => densScale m j P = k)
  let G : ℤ → ℕ → Space d → ℂ := fun j k x =>
    ∑ m ∈ Mset, ∑ P ∈ S m j k, ((((2 : ℝ) ^ (j + 1) : ℝ)⁻¹ : ℝ) : ℂ) * c P * halfWaveAtom χ P x
  -- Bound `∑ j ∈ Jset, ((2 : ℝ)^j)^p * Mj j ≤ ∑ P ∈ Pset, P.2^(d-1) * ‖c P‖^p`
  have hRHS_bound : ∑ j ∈ Jset, ((2 : ℝ) ^ j) ^ p * Mj j ≤
      ∑ P ∈ Pset, P.2 ^ (d - 1) * ‖c P‖ ^ p := by
    have hE_sum : ∑ j ∈ Jset, ((2 : ℝ) ^ j) ^ p * Mj j ≤
        ∑ P ∈ Pset₀, P.2 ^ (d - 1) * ‖c P‖ ^ p := by
      calc ∑ j ∈ Jset, ((2 : ℝ) ^ j) ^ p * Mj j
          = ∑ j ∈ Jset, ∑ m ∈ Mset,
              ((2 : ℝ) ^ j) ^ p * (((2 : ℝ) ^ m) ^ (d - 1) * ((E m j).card : ℝ)) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.mul_sum]
        _ = ∑ j ∈ Jset, ∑ m ∈ Mset, ∑ _P ∈ E m j,
              ((2 : ℝ) ^ m) ^ (d - 1) * ((2 : ℝ) ^ j) ^ p := by
            refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun m _ => ?_
            rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ ∑ j ∈ Jset, ∑ m ∈ Mset, ∑ P ∈ E m j,
              P.2 ^ (d - 1) * ‖c P‖ ^ p := by
            refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun m _ =>
              Finset.sum_le_sum fun P hP => ?_
            have hP0 : P ∈ Pset₀ := (Finset.mem_filter.mp hP).1
            have hPm : radScale P = m := (Finset.mem_filter.mp hP).2.1
            have hPj : ampScale P = j := (Finset.mem_filter.mp hP).2.2
            have hPr : 1 ≤ P.2 := hr P (Finset.mem_filter.mp hP0).1
            have hPc : 0 < ‖c P‖ := norm_pos_iff.mpr (Finset.mem_filter.mp hP0).2
            have hm_lo : (2 : ℝ) ^ m ≤ P.2 := hPm ▸ (nat_log2_bounds hPr).1
            have hj_lo : (2 : ℝ) ^ j ≤ ‖c P‖ := hPj ▸ (int_log2_bounds hPc).1
            refine mul_le_mul (pow_le_pow_left₀ (by positivity) hm_lo _)
              (Real.rpow_le_rpow (by positivity) hj_lo hp0.le)
              (by positivity) (by positivity)
        _ = ∑ P ∈ Pset₀, P.2 ^ (d - 1) * ‖c P‖ ^ p := by
            have hbi : Pset₀ = Jset.biUnion (fun j => Mset.biUnion (fun m => E m j)) := by
              ext P
              simp only [Finset.mem_biUnion, E, Finset.mem_filter, Mset, Jset, Finset.mem_image]
              constructor
              · intro hP
                exact ⟨ampScale P, ⟨P, hP, rfl⟩, radScale P, ⟨P, hP, rfl⟩, hP, rfl, rfl⟩
              · rintro ⟨_, _, _, _, hP, _, _⟩
                exact hP
            have hdisj_j : Set.PairwiseDisjoint (Jset : Set ℤ)
                (fun j => Mset.biUnion (fun m => E m j)) := by
              intro j₁ _ j₂ _ hne
              dsimp only [Function.onFun]
              rw [Finset.disjoint_left]
              intro P h1 h2
              simp only [Finset.mem_biUnion, E, Finset.mem_filter] at h1 h2
              obtain ⟨_, _, _, _, h1j⟩ := h1
              obtain ⟨_, _, _, _, h2j⟩ := h2
              exact hne (h1j.symm.trans h2j)
            have hdisj_m : ∀ j : ℤ, Set.PairwiseDisjoint (Mset : Set ℕ) (fun m => E m j) := by
              intro j m₁ _ m₂ _ hne
              dsimp only [Function.onFun]
              rw [Finset.disjoint_left]
              intro P h1 h2
              exact hne ((Finset.mem_filter.mp h1).2.1.symm.trans (Finset.mem_filter.mp h2).2.1)
            conv_rhs => rw [hbi]
            rw [Finset.sum_biUnion hdisj_j]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_biUnion (hdisj_m j)]
    exact hE_sum.trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun P hP _ => mul_nonneg (pow_nonneg (by linarith [hr P hP]) _) (by positivity))
  set B_sum : ℝ := ∑ j ∈ Jset, ((2 : ℝ) ^ j) ^ p * Mj j
  have hBsum_nonneg : 0 ≤ B_sum :=
    Finset.sum_nonneg fun j _ => mul_nonneg (by positivity)
      (Finset.sum_nonneg fun m _ => by positivity)
  -- Key algebraic decomposition: `∑ P ∈ Pset₀, c P * F_P = 2 * ∑ k ∈ Kset, ∑ j ∈ Jset, 2^j * G j k`
  have hdecomp : ∀ x : Space d,
      ∑ P ∈ Pset₀, c P * halfWaveAtom χ P x =
        (2 : ℂ) * ∑ k ∈ Kset, ∑ j ∈ Jset, ((2 : ℝ) ^ j : ℂ) * G j k x := by
    intro x
    have hE_part : ∀ m ∈ Mset, ∀ j ∈ Jset,
        (E m j) = Kset.biUnion (fun k => S m j k) := by
      intro m _ j _
      ext P
      simp only [Finset.mem_biUnion, S, Finset.mem_filter, Kset, Finset.mem_range]
      constructor
      · intro hP
        refine ⟨densScale m j P, ?_, hP, rfl⟩
        have hL : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
        have hdens_le : paramDensity (E m j) ((2 : ℝ) ^ m) P ≤ (Pset₀.card : ℝ) := by
          refine (paramDensity_le_card hL).trans ?_
          exact_mod_cast Finset.card_filter_le _ _
        have hfl_le : Nat.floor (paramDensity (E m j) ((2 : ℝ) ^ m) P) ≤ Pset₀.card :=
          Nat.floor_le_of_le hdens_le
        have hlog_le : Nat.log 2 (Nat.floor (paramDensity (E m j) ((2 : ℝ) ^ m) P)) ≤ Pset₀.card :=
          (Nat.log_le_self 2 _).trans hfl_le
        dsimp only [densScale]
        omega
      · rintro ⟨_, _, hP, _⟩
        exact hP
    calc ∑ P ∈ Pset₀, c P * halfWaveAtom χ P x
        = ∑ j ∈ Jset, ∑ m ∈ Mset, ∑ P ∈ E m j, c P * halfWaveAtom χ P x := by
          have hbi : Pset₀ = Jset.biUnion (fun j => Mset.biUnion (fun m => E m j)) := by
            ext P
            simp only [Finset.mem_biUnion, E, Finset.mem_filter, Mset, Jset, Finset.mem_image]
            constructor
            · intro hP; exact ⟨ampScale P, ⟨P, hP, rfl⟩, radScale P, ⟨P, hP, rfl⟩, hP, rfl, rfl⟩
            · rintro ⟨_, _, _, _, hP, _, _⟩; exact hP
          have hdisj_j : Set.PairwiseDisjoint (Jset : Set ℤ)
              (fun j => Mset.biUnion (fun m => E m j)) := by
            intro j₁ _ j₂ _ hne
            dsimp only [Function.onFun]
            rw [Finset.disjoint_left]
            intro P h1 h2
            simp only [Finset.mem_biUnion, E, Finset.mem_filter] at h1 h2
            obtain ⟨_, _, _, _, h1j⟩ := h1
            obtain ⟨_, _, _, _, h2j⟩ := h2
            exact hne (h1j.symm.trans h2j)
          have hdisj_m : ∀ j : ℤ, Set.PairwiseDisjoint (Mset : Set ℕ) (fun m => E m j) := by
            intro j m₁ _ m₂ _ hne
            dsimp only [Function.onFun]
            rw [Finset.disjoint_left]
            intro P h1 h2
            exact hne ((Finset.mem_filter.mp h1).2.1.symm.trans (Finset.mem_filter.mp h2).2.1)
          conv_lhs => rw [hbi]
          rw [Finset.sum_biUnion hdisj_j]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_biUnion (hdisj_m j)]
      _ = ∑ j ∈ Jset, ∑ m ∈ Mset, ∑ k ∈ Kset, ∑ P ∈ S m j k, c P * halfWaveAtom χ P x := by
          refine Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun m hm => ?_
          have hdisj_k : Set.PairwiseDisjoint (Kset : Set ℕ) (fun k => S m j k) := by
            intro k₁ _ k₂ _ hne
            dsimp only [Function.onFun]
            rw [Finset.disjoint_left]
            intro P h1 h2
            exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
          conv_lhs => rw [hE_part m hm j hj]
          rw [Finset.sum_biUnion hdisj_k]
      _ = ∑ k ∈ Kset, ∑ j ∈ Jset, ∑ m ∈ Mset, ∑ P ∈ S m j k, c P * halfWaveAtom χ P x := by
          calc ∑ j ∈ Jset, ∑ m ∈ Mset, ∑ k ∈ Kset, ∑ P ∈ S m j k, c P * halfWaveAtom χ P x
              = ∑ j ∈ Jset, ∑ k ∈ Kset, ∑ m ∈ Mset, ∑ P ∈ S m j k, c P * halfWaveAtom χ P x :=
                Finset.sum_congr rfl fun j _ => Finset.sum_comm
            _ = ∑ k ∈ Kset, ∑ j ∈ Jset, ∑ m ∈ Mset, ∑ P ∈ S m j k, c P * halfWaveAtom χ P x :=
                Finset.sum_comm
      _ = (2 : ℂ) * ∑ k ∈ Kset, ∑ j ∈ Jset, ((2 : ℝ) ^ j : ℂ) * G j k x := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [G, Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun P _ => ?_
          have h2j : (2 : ℂ) * ((2 : ℝ) ^ j : ℂ) * ((((2 : ℝ) ^ (j + 1) : ℝ)⁻¹ : ℝ) : ℂ) = 1 := by
            have hne : ((2 : ℝ) ^ j : ℝ) ≠ 0 := by positivity
            have h21 : (2 : ℝ) ^ (j + 1) = 2 * (2 : ℝ) ^ j := by
              rw [zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0)]; ring
            rw [h21]
            push_cast
            have hneC : ((2 : ℝ) ^ j : ℂ) ≠ 0 := by exact_mod_cast hne
            field_simp
          calc c P * halfWaveAtom χ P x
              = 1 * (c P * halfWaveAtom χ P x) := (one_mul _).symm
            _ = (2 : ℂ) * ((2 : ℝ) ^ j : ℂ) * ((((2 : ℝ) ^ (j + 1) : ℝ)⁻¹ : ℝ) : ℂ) *
                  (c P * halfWaveAtom χ P x) := by rw [h2j]
            _ = (2 : ℂ) * (((2 : ℝ) ^ j : ℂ) *
                  (((((2 : ℝ) ^ (j + 1) : ℝ)⁻¹ : ℝ) : ℂ) * c P * halfWaveAtom χ P x)) := by ring
  -- Step A: Full distribution estimate for fixed `(j, k)`
  have hfull_dist : ∀ j ∈ Jset, ∀ k ∈ Kset, ∀ lam : ℝ, 0 < lam →
      let u : ℝ := (2 : ℝ) ^ k
      let Λ : ℝ := (4 * u) ^ (1 / pCrit d)
      volume {x : Space d | lam ≤ ‖G j k x‖} ≤
        if Λ ≤ lam then
          ENNReal.ofReal (C_dist * lam ^ (-pCrit d * (1 - δ)) * Mj j)
        else
          ENNReal.ofReal (C_small * u ^ (-1 + δ) * (1 + lam⁻¹) * Mj j) := by
    intro j hj k hk lam hlam
    set u : ℝ := (2 : ℝ) ^ k
    set Λ : ℝ := (4 * u) ^ (1 / pCrit d)
    have hu_ge1 : (1 : ℝ) ≤ u := one_le_pow₀ (by norm_num)
    have hu_pos : 0 < u := by linarith
    have hcoeff_le1 : ∀ m ∈ Mset, ∀ P ∈ S m j k,
        ‖((((2 : ℝ) ^ (j + 1) : ℝ)⁻¹ : ℝ) : ℂ) * c P‖ ≤ 1 := by
      intro m _ P hP
      have hPE : P ∈ E m j := (Finset.mem_filter.mp hP).1
      have hP0 : P ∈ Pset₀ := (Finset.mem_filter.mp hPE).1
      have hPj : ampScale P = j := (Finset.mem_filter.mp hPE).2.2
      have hPc : 0 < ‖c P‖ := norm_pos_iff.mpr (Finset.mem_filter.mp hP0).2
      have hlt : ‖c P‖ < (2 : ℝ) ^ (j + 1) := hPj ▸ (int_log2_bounds hPc).2
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      rw [inv_mul_le_iff₀ (by positivity), mul_one]
      exact hlt.le
    dsimp only
    split_ifs with hge
    · -- Large level `lam ≥ Λ`: apply `hDist_bound` with `U = 2 * u ≥ 2`
      have hU2 : (2 : ℝ) ≤ 2 * u := by linarith
      have hlam_ge : (2 * (2 * u)) ^ (1 / pCrit d) ≤ lam := by
        have h4 : 2 * (2 * u) = 4 * u := by ring
        rw [h4]
        exact hge
      have hhyp : ∀ m ∈ Mset,
          IsParamSeparated 1 (S m j k) ∧
          (∀ P ∈ S m j k, (2 : ℝ) ^ m ≤ P.2 ∧ P.2 < 2 * (2 : ℝ) ^ m) ∧
          FrostmanBallBound (2 * (2 * u)) ((2 : ℝ) ^ m) (S m j k) := by
        intro m _
        refine ⟨?_, ?_, ?_⟩
        · intro P hP Q hQ hne
          exact hsep P (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hP).1).1).1
            Q (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hQ).1).1).1 hne
        · intro P hP
          have hPE := (Finset.mem_filter.mp hP).1
          have hP0 := (Finset.mem_filter.mp hPE).1
          have hPm : radScale P = m := (Finset.mem_filter.mp hPE).2.1
          exact hPm ▸ nat_log2_bounds (hr P (Finset.mem_filter.mp hP0).1)
        · intro x h hh1 hhL
          set F := (S m j k).filter (fun Q => euclidParamNorm (Q - x) < h)
          rcases F.eq_empty_or_nonempty with hFe | ⟨P, hPF⟩
          · simp [hFe]; positivity
          · have hPS : P ∈ S m j k := (Finset.mem_filter.mp hPF).1
            have hPx : euclidParamNorm (P - x) < h := (Finset.mem_filter.mp hPF).2
            have hPE : P ∈ E m j := (Finset.mem_filter.mp hPS).1
            have hPk : densScale m j P = k := (Finset.mem_filter.mp hPS).2
            have hL : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
            have hu_hi : paramDensity (E m j) ((2 : ℝ) ^ m) P < 2 * u := by
              have h1 := one_le_paramDensity hPE hL
              simpa [densScale, u, hPk] using (nat_log2_bounds h1).2
            have hF_sub : F ⊆ (E m j).filter (fun Q => euclidParamNorm (Q - x) < h) :=
              Finset.filter_subset_filter _ (Finset.filter_subset _ _)
            have hcard_le : (F.card : ℝ) / h ≤ paramDensity (E m j) ((2 : ℝ) ^ m) P :=
              (div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hF_sub) (by linarith)).trans
                (card_div_le_paramDensity hh1 hhL hPx)
            have hdiv : (F.card : ℝ) / h ≤ 2 * (2 * u) := by linarith
            exact (div_le_iff₀ (by linarith)).mp hdiv
      have hres := hDist_bound (2 * u) Mset (fun m => S m j k)
        (fun P => ((((2 : ℝ) ^ (j + 1) : ℝ)⁻¹ : ℝ) : ℂ) * c P) lam hU2 hhyp hcoeff_le1 hlam_ge
      refine hres.trans (ENNReal.ofReal_le_ofReal ?_)
      have hM_le : ∑ m ∈ Mset, ((2 : ℝ) ^ m) ^ (d - 1) * ((S m j k).card : ℝ) ≤ Mj j := by
        refine Finset.sum_le_sum fun m _ => ?_
        have hcard_le : ((S m j k).card : ℝ) ≤ ((E m j).card : ℝ) := by
          exact_mod_cast Finset.card_filter_le (E m j) _
        exact mul_le_mul_of_nonneg_left hcard_le (by positivity)
      have hnn : 0 ≤ C_dist * lam ^ (-pCrit d * (1 - δ)) := by positivity
      exact mul_le_mul_of_nonneg_left hM_le hnn
    · -- Small level `0 < lam < Λ`: Vitali `3B` near-shell union `Ω` + `L¹` tail outside `Ω`
      -- For each `m ∈ Mset`, choose witness balls and apply `finite_vitali_3B`
      have hwit : ∀ m ∈ Mset,
          ∃ D : Finset (Param d), ∃ center : Param d → Param d, ∃ rad : Param d → ℝ,
            D ⊆ S m j k ∧
            (∀ Q ∈ D, 1 ≤ rad Q ∧ rad Q ≤ (2 : ℝ) ^ m ∧ euclidParamNorm (Q - center Q) < rad Q) ∧
            (∑ Q ∈ D, rad Q ≤ (2 / u) * ((E m j).card : ℝ)) ∧
            (∀ P ∈ S m j k, ∃ Q ∈ D, euclidParamNorm (P - center Q) < 3 * rad Q) := by
        intro m _
        have hL : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
        have hex : ∀ P : Param d, ∃ p : Param d × ℝ,
            P ∈ S m j k →
              1 ≤ p.2 ∧ p.2 ≤ (2 : ℝ) ^ m ∧ euclidParamNorm (P - p.1) < p.2 ∧
              u / 2 < (((E m j).filter (fun Q => euclidParamNorm (Q - p.1) < p.2)).card : ℝ) / p.2 := by
          intro P
          by_cases hP : P ∈ S m j k
          · have hPE : P ∈ E m j := (Finset.mem_filter.mp hP).1
            have hPk : densScale m j P = k := (Finset.mem_filter.mp hP).2
            have hu_lo : u ≤ paramDensity (E m j) ((2 : ℝ) ^ m) P := by
              simpa [densScale, u, hPk] using (nat_log2_bounds (one_le_paramDensity hPE hL)).1
            obtain ⟨x, h, hh1, hhL, hPx, hdens⟩ := exists_density_witness hPE hL
            exact ⟨(x, h), fun _ => ⟨hh1, hhL, hPx, by linarith⟩⟩
          · exact ⟨((0, 0), 1), fun h => absurd h hP⟩
        choose f hf using hex
        let center : Param d → Param d := fun P => (f P).1
        let rad : Param d → ℝ := fun P => (f P).2
        obtain ⟨D, hD_sub, hD_disj, hD_cov⟩ :=
          finite_vitali_3B (S m j k) center rad (fun P hP => by linarith [(hf P hP).1])
        refine ⟨D, center, rad, hD_sub, ?_, ?_, ?_⟩
        · intro Q hQ
          have h := hf Q (hD_sub hQ)
          exact ⟨h.1, h.2.1, h.2.2.1⟩
        · -- Disjoint witness balls inside `E m j` give `∑ Q ∈ D, rad Q ≤ (2 / u) * #E_{m,j}`
          have hball_disj : Set.PairwiseDisjoint (D : Set (Param d))
              (fun Q => (E m j).filter (fun R => euclidParamNorm (R - center Q) < rad Q)) := by
            intro Q₁ hQ₁ Q₂ hQ₂ hne
            dsimp only [Function.onFun]
            rw [Finset.disjoint_left]
            intro R hR1 hR2
            have h1 := (Finset.mem_filter.mp hR1).2
            have h2 := (Finset.mem_filter.mp hR2).2
            have hsep_c := hD_disj Q₁ hQ₁ Q₂ hQ₂ hne
            have htri := euclidParamNorm_sub_le (center Q₁) R (center Q₂)
            rw [euclidParamNorm_sub_comm (center Q₁) R] at htri
            linarith
          have hcard_sum : ∑ Q ∈ D,
              ((E m j).filter (fun R => euclidParamNorm (R - center Q) < rad Q)).card ≤
              (E m j).card := by
            rw [← Finset.card_biUnion hball_disj]
            refine Finset.card_le_card ?_
            intro R hR
            obtain ⟨_, _, hR'⟩ := Finset.mem_biUnion.mp hR
            exact (Finset.mem_filter.mp hR').1
          have hrad_le : ∀ Q ∈ D, (u / 2) * rad Q ≤
              (((E m j).filter (fun R => euclidParamNorm (R - center Q) < rad Q)).card : ℝ) := by
            intro Q hQ
            have h := hf Q (hD_sub hQ)
            have hpos : 0 < rad Q := by linarith [h.1]
            exact ((lt_div_iff₀ hpos).mp h.2.2.2).le
          have hsum_le : (u / 2) * ∑ Q ∈ D, rad Q ≤ ((E m j).card : ℝ) := by
            rw [Finset.mul_sum]
            exact (Finset.sum_le_sum hrad_le).trans (by exact_mod_cast hcard_sum)
          have : (2 / u) * ((u / 2) * ∑ Q ∈ D, rad Q) ≤ (2 / u) * ((E m j).card : ℝ) :=
            mul_le_mul_of_nonneg_left hsum_le (by positivity)
          have hcancel : (2 / u) * (u / 2) = 1 := by field_simp
          nlinarith
        · intro P hP
          obtain ⟨Q, hQ_mem, hQ_rad, hQ_dist⟩ := hD_cov P hP
          refine ⟨Q, hQ_mem, ?_⟩
          have hP_ball := (hf P hP).2.2.1
          calc euclidParamNorm (P - center Q)
              ≤ euclidParamNorm (P - center P) + euclidParamNorm (center P - center Q) :=
                euclidParamNorm_sub_le P (center P) (center Q)
            _ < rad P + (rad P + rad Q) := add_lt_add hP_ball hQ_dist
            _ ≤ 3 * rad Q := by linarith
      have hwit' : ∀ m : ℕ,
          ∃ D : Finset (Param d), ∃ center : Param d → Param d, ∃ rad : Param d → ℝ,
            m ∈ Mset →
              D ⊆ S m j k ∧
              (∀ Q ∈ D, 1 ≤ rad Q ∧ rad Q ≤ (2 : ℝ) ^ m ∧ euclidParamNorm (Q - center Q) < rad Q) ∧
              (∑ Q ∈ D, rad Q ≤ (2 / u) * ((E m j).card : ℝ)) ∧
              (∀ P ∈ S m j k, ∃ Q ∈ D, euclidParamNorm (P - center Q) < 3 * rad Q) := by
        intro m
        by_cases hm : m ∈ Mset
        · obtain ⟨D, center, rad, hprop⟩ := hwit m hm
          exact ⟨D, center, rad, fun _ => hprop⟩
        · exact ⟨∅, fun _ => (0, 0), fun _ => 1, fun h => absurd h hm⟩
      choose D center rad hD_prop using hwit'
      -- Define near-shell union `Ω`
      let ann : ℕ → Param d → Set (Space d) := fun m Q =>
        {x : Space d |
          max 0 ((center m Q).2 - (6 * rad m Q + u ^ ζ)) ≤ ‖x - (center m Q).1‖ ∧
          ‖x - (center m Q).1‖ ≤ (center m Q).2 + (6 * rad m Q + u ^ ζ)}
      let Ω : Set (Space d) := ⋃ m ∈ Mset, ⋃ Q ∈ D m, ann m Q
      have hΩ_vol : volume Ω ≤ ENNReal.ofReal (C_ann * u ^ (-1 + δ) * Mj j) := by
        have h1 : volume Ω ≤ ∑ m ∈ Mset, ∑ Q ∈ D m, volume (ann m Q) := by
          calc volume Ω
              ≤ ∑ m ∈ Mset, volume (⋃ Q ∈ D m, ann m Q) := measure_biUnion_finset_le _ _
            _ ≤ ∑ m ∈ Mset, ∑ Q ∈ D m, volume (ann m Q) :=
                Finset.sum_le_sum fun m _ => measure_biUnion_finset_le _ _
        have huζ_ge1 : (1 : ℝ) ≤ u ^ ζ := Real.one_le_rpow hu_ge1 hζ_pos.le
        have h2 : ∀ m ∈ Mset, ∀ Q ∈ D m,
            volume (ann m Q) ≤
              ENNReal.ofReal (14 * (d : ℝ) * (10 : ℝ) ^ (d - 1) * cVol *
                u ^ ((d : ℝ) * ζ) * ((2 : ℝ) ^ m) ^ (d - 1) * rad m Q) := by
          intro m hm Q hQ
          obtain ⟨hD_sub, hD_rad, _, _⟩ := hD_prop m hm
          obtain ⟨hH1, hHL, hQball⟩ := hD_rad Q hQ
          have hQS : Q ∈ S m j k := hD_sub hQ
          have hQE : Q ∈ E m j := (Finset.mem_filter.mp hQS).1
          have hQ0 : Q ∈ Pset₀ := (Finset.mem_filter.mp hQE).1
          have hQm : radScale Q = m := (Finset.mem_filter.mp hQE).2.1
          have hQr : (2 : ℝ) ^ m ≤ Q.2 ∧ Q.2 < 2 * (2 : ℝ) ^ m := by
            rw [← hQm]
            exact nat_log2_bounds (hr Q (Finset.mem_filter.mp hQ0).1)
          have hxc2_pos : 0 ≤ (center m Q).2 := by
            have habs : |Q.2 - (center m Q).2| < rad m Q :=
              (abs_snd_le_euclidParamNorm (Q - center m Q)).trans_lt hQball
            rw [abs_lt] at habs
            linarith [hQr.1, hHL]
          have hxc2_hi : (center m Q).2 ≤ 3 * (2 : ℝ) ^ m := by
            have habs : |Q.2 - (center m Q).2| < rad m Q :=
              (abs_snd_le_euclidParamNorm (Q - center m Q)).trans_lt hQball
            rw [abs_lt] at habs
            linarith [hQr.2, hHL]
          have hL_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
          have ha_le_b : max 0 ((center m Q).2 - (6 * rad m Q + u ^ ζ)) ≤
              (center m Q).2 + (6 * rad m Q + u ^ ζ) := by
            refine max_le (by positivity) (by linarith)
          have hv := volume_annulus_le hd (center m Q).1 (le_max_left _ _) ha_le_b
          rw [hcVol_eq, ← ENNReal.ofReal_mul (by positivity)] at hv
          refine hv.trans (ENNReal.ofReal_le_ofReal ?_)
          have hthick : (center m Q).2 + (6 * rad m Q + u ^ ζ) -
              max 0 ((center m Q).2 - (6 * rad m Q + u ^ ζ)) ≤ 14 * rad m Q * u ^ ζ := by
            have : (center m Q).2 - (6 * rad m Q + u ^ ζ) ≤
                max 0 ((center m Q).2 - (6 * rad m Q + u ^ ζ)) := le_max_right _ _
            nlinarith
          have houter : (center m Q).2 + (6 * rad m Q + u ^ ζ) ≤
              10 * (2 : ℝ) ^ m * u ^ ζ := by nlinarith
          have hpow : ((center m Q).2 + (6 * rad m Q + u ^ ζ)) ^ (d - 1) ≤
              (10 : ℝ) ^ (d - 1) * ((2 : ℝ) ^ m) ^ (d - 1) * (u ^ ζ) ^ (d - 1) := by
            calc ((center m Q).2 + (6 * rad m Q + u ^ ζ)) ^ (d - 1)
                ≤ (10 * (2 : ℝ) ^ m * u ^ ζ) ^ (d - 1) :=
                  pow_le_pow_left₀ (by positivity) houter _
              _ = (10 : ℝ) ^ (d - 1) * ((2 : ℝ) ^ m) ^ (d - 1) * (u ^ ζ) ^ (d - 1) := by
                  rw [mul_pow, mul_pow]
          have hu_pow : u ^ ζ * (u ^ ζ) ^ (d - 1) = u ^ ((d : ℝ) * ζ) := by
            rw [← Real.rpow_natCast (u ^ ζ) (d - 1), ← Real.rpow_mul hu_pos.le,
                ← Real.rpow_add hu_pos]
            congr 1
            have hcast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
              rw [Nat.cast_sub (by omega)]; simp
            rw [hcast]; ring
          have hnn_diff : 0 ≤ (center m Q).2 + (6 * rad m Q + u ^ ζ) -
              max 0 ((center m Q).2 - (6 * rad m Q + u ^ ζ)) := sub_nonneg.mpr ha_le_b
          calc (d : ℝ) * ((center m Q).2 + (6 * rad m Q + u ^ ζ) -
                  max 0 ((center m Q).2 - (6 * rad m Q + u ^ ζ))) *
                  ((center m Q).2 + (6 * rad m Q + u ^ ζ)) ^ (d - 1) * cVol
              ≤ (d : ℝ) * (14 * rad m Q * u ^ ζ) *
                  ((10 : ℝ) ^ (d - 1) * ((2 : ℝ) ^ m) ^ (d - 1) * (u ^ ζ) ^ (d - 1)) * cVol := by
                gcongr
            _ = 14 * (d : ℝ) * (10 : ℝ) ^ (d - 1) * cVol *
                  (u ^ ζ * (u ^ ζ) ^ (d - 1)) * ((2 : ℝ) ^ m) ^ (d - 1) * rad m Q := by ring
            _ = 14 * (d : ℝ) * (10 : ℝ) ^ (d - 1) * cVol *
                  u ^ ((d : ℝ) * ζ) * ((2 : ℝ) ^ m) ^ (d - 1) * rad m Q := by rw [hu_pow]
        refine h1.trans ?_
        calc ∑ m ∈ Mset, ∑ Q ∈ D m, volume (ann m Q)
            ≤ ∑ m ∈ Mset, ∑ Q ∈ D m,
                ENNReal.ofReal (14 * (d : ℝ) * (10 : ℝ) ^ (d - 1) * cVol *
                  u ^ ((d : ℝ) * ζ) * ((2 : ℝ) ^ m) ^ (d - 1) * rad m Q) :=
              Finset.sum_le_sum fun m hm => Finset.sum_le_sum fun Q hQ => h2 m hm Q hQ
          _ = ENNReal.ofReal (∑ m ∈ Mset, ∑ Q ∈ D m,
                14 * (d : ℝ) * (10 : ℝ) ^ (d - 1) * cVol *
                  u ^ ((d : ℝ) * ζ) * ((2 : ℝ) ^ m) ^ (d - 1) * rad m Q) := by
              rw [ENNReal.ofReal_sum_of_nonneg]
              · refine Finset.sum_congr rfl fun m hm => ?_
                rw [ENNReal.ofReal_sum_of_nonneg]
                intro Q hQ
                have hH1 := (hD_prop m hm).2.1 Q hQ |>.1
                positivity
              · intro m hm
                refine Finset.sum_nonneg fun Q hQ => ?_
                have hH1 := (hD_prop m hm).2.1 Q hQ |>.1
                positivity
          _ ≤ ENNReal.ofReal (C_ann * u ^ (-1 + δ) * Mj j) := by
              refine ENNReal.ofReal_le_ofReal ?_
              have hrad_sum : ∀ m ∈ Mset,
                  ∑ Q ∈ D m, 14 * (d : ℝ) * (10 : ℝ) ^ (d - 1) * cVol *
                    u ^ ((d : ℝ) * ζ) * ((2 : ℝ) ^ m) ^ (d - 1) * rad m Q ≤
                  C_ann * u ^ (-1 + δ) * (((2 : ℝ) ^ m) ^ (d - 1) * ((E m j).card : ℝ)) := by
                intro m hm
                rw [← Finset.mul_sum]
                have hsumD := (hD_prop m hm).2.2.1
                have hu_exp : u ^ ((d : ℝ) * ζ) * (2 / u) ≤ 2 * u ^ (-1 + δ) := by
                  have h1 : u ^ ((d : ℝ) * ζ) * (2 / u) = 2 * u ^ (-1 + (d : ℝ) * ζ) := by
                    rw [div_eq_mul_inv, ← Real.rpow_neg_one u]
                    have : u ^ ((d : ℝ) * ζ) * (2 * u ^ (-1 : ℝ)) =
                        2 * (u ^ (-1 : ℝ) * u ^ ((d : ℝ) * ζ)) := by ring
                    rw [this, ← Real.rpow_add hu_pos]
                  rw [h1]
                  exact mul_le_mul_of_nonneg_left
                    (Real.rpow_le_rpow_of_exponent_le hu_ge1 (by linarith)) (by norm_num)
                calc 14 * (d : ℝ) * (10 : ℝ) ^ (d - 1) * cVol *
                        u ^ ((d : ℝ) * ζ) * ((2 : ℝ) ^ m) ^ (d - 1) * ∑ Q ∈ D m, rad m Q
                    ≤ 14 * (d : ℝ) * (10 : ℝ) ^ (d - 1) * cVol *
                        u ^ ((d : ℝ) * ζ) * ((2 : ℝ) ^ m) ^ (d - 1) * ((2 / u) * ((E m j).card : ℝ)) := by
                      gcongr
                  _ = 14 * (d : ℝ) * (10 : ℝ) ^ (d - 1) * cVol *
                        (u ^ ((d : ℝ) * ζ) * (2 / u)) *
                        (((2 : ℝ) ^ m) ^ (d - 1) * ((E m j).card : ℝ)) := by ring
                  _ ≤ 14 * (d : ℝ) * (10 : ℝ) ^ (d - 1) * cVol *
                        (2 * u ^ (-1 + δ)) *
                        (((2 : ℝ) ^ m) ^ (d - 1) * ((E m j).card : ℝ)) := by gcongr
                  _ = C_ann * u ^ (-1 + δ) * (((2 : ℝ) ^ m) ^ (d - 1) * ((E m j).card : ℝ)) := by
                      dsimp only [C_ann]; ring
              calc ∑ m ∈ Mset, ∑ Q ∈ D m,
                      14 * (d : ℝ) * (10 : ℝ) ^ (d - 1) * cVol *
                        u ^ ((d : ℝ) * ζ) * ((2 : ℝ) ^ m) ^ (d - 1) * rad m Q
                  ≤ ∑ m ∈ Mset, C_ann * u ^ (-1 + δ) *
                      (((2 : ℝ) ^ m) ^ (d - 1) * ((E m j).card : ℝ)) :=
                    Finset.sum_le_sum hrad_sum
                _ = C_ann * u ^ (-1 + δ) * Mj j := by rw [← Finset.mul_sum]
      -- Outside `Ω`, every `P ∈ S m j k` has `u^ζ < |‖x - P.1‖ - P.2|`
      have hout : ∀ x ∉ Ω, ∀ m ∈ Mset, ∀ P ∈ S m j k, u ^ ζ < |‖x - P.1‖ - P.2| := by
        intro x hxΩ m hm P hP
        by_contra hle
        push_neg at hle
        obtain ⟨Q, hQ_mem, hPQ⟩ := (hD_prop m hm).2.2.2 P hP
        apply hxΩ
        refine mem_iUnion₂.mpr ⟨m, hm, mem_iUnion₂.mpr ⟨Q, hQ_mem, ?_⟩⟩
        have h1 : ‖P.1 - (center m Q).1‖ < 3 * rad m Q :=
          (norm_fst_le_euclidParamNorm (P - center m Q)).trans_lt hPQ
        have h2 : |P.2 - (center m Q).2| < 3 * rad m Q :=
          (abs_snd_le_euclidParamNorm (P - center m Q)).trans_lt hPQ
        have h3 : |‖x - (center m Q).1‖ - ‖x - P.1‖| ≤ ‖P.1 - (center m Q).1‖ := by
          have : (x - (center m Q).1) - (x - P.1) = P.1 - (center m Q).1 := by abel
          rw [← this]
          exact abs_norm_sub_norm_le _ _
        have htot : |‖x - (center m Q).1‖ - (center m Q).2| ≤ 6 * rad m Q + u ^ ζ := by
          have htri : |‖x - (center m Q).1‖ - (center m Q).2| ≤
              |‖x - (center m Q).1‖ - ‖x - P.1‖| + |‖x - P.1‖ - P.2| + |P.2 - (center m Q).2| := by
            have ha1 := abs_sub_le (‖x - (center m Q).1‖) ‖x - P.1‖ P.2
            have ha2 := abs_sub_le (‖x - (center m Q).1‖) P.2 (center m Q).2
            linarith
          linarith
        rw [abs_le] at htot
        exact ⟨max_le (norm_nonneg _) (by linarith), by linarith⟩
      -- Bound `volume ({lam ≤ ‖G j k x‖} ∩ Ωᶜ)` by Markov via the continuous majorant
      let F_maj : Space d → ℝ≥0∞ := fun x =>
        ∑ m ∈ Mset, ∑ P ∈ S m j k,
          (if u ^ ζ < |‖x - P.1‖ - P.2| then
            ENNReal.ofReal (C_N * (1 + |‖x - P.1‖ - P.2|) ^ (-(N_tail : ℝ)))
          else 0)
      have hF_meas : Measurable F_maj := by
        refine Finset.measurable_sum _ fun m _ => Finset.measurable_sum _ fun P _ => ?_
        have hcont : Continuous (fun x : Space d => |‖x - P.1‖ - P.2|) := by fun_prop
        refine Measurable.ite (measurableSet_lt measurable_const hcont.measurable) ?_ measurable_const
        exact ENNReal.measurable_ofReal.comp
          (measurable_const.mul ((measurable_const.add hcont.measurable).pow_const _))
      have hsub_out : {x : Space d | lam ≤ ‖G j k x‖} ∩ Ωᶜ ⊆
          {x : Space d | ENNReal.ofReal lam ≤ F_maj x} := by
        intro x ⟨hlamx, hxΩ⟩
        refine ENNReal.ofReal_le_ofReal hlamx |>.trans ?_
        have hnorm : ‖G j k x‖ ≤ ∑ m ∈ Mset, ∑ P ∈ S m j k,
            C_N * (1 + |‖x - P.1‖ - P.2|) ^ (-(N_tail : ℝ)) := by
          calc ‖G j k x‖
              ≤ ∑ m ∈ Mset, ‖∑ P ∈ S m j k,
                  ((((2 : ℝ) ^ (j + 1) : ℝ)⁻¹ : ℝ) : ℂ) * c P * halfWaveAtom χ P x‖ :=
                norm_sum_le _ _
            _ ≤ ∑ m ∈ Mset, ∑ P ∈ S m j k,
                  ‖((((2 : ℝ) ^ (j + 1) : ℝ)⁻¹ : ℝ) : ℂ) * c P * halfWaveAtom χ P x‖ :=
                Finset.sum_le_sum fun m _ => norm_sum_le _ _
            _ ≤ ∑ m ∈ Mset, ∑ P ∈ S m j k,
                  C_N * (1 + |‖x - P.1‖ - P.2|) ^ (-(N_tail : ℝ)) := by
                refine Finset.sum_le_sum fun m hm => Finset.sum_le_sum fun P hP => ?_
                rw [norm_mul]
                have hc1 := hcoeff_le1 m hm P hP
                have hP1 : 1 ≤ P.2 :=
                  hr P (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hP).1).1).1
                have hpt := hFP_N P hP1 x
                calc ‖((((2 : ℝ) ^ (j + 1) : ℝ)⁻¹ : ℝ) : ℂ) * c P‖ * ‖halfWaveAtom χ P x‖
                    ≤ 1 * (C_N * (1 + |‖x - P.1‖ - P.2|) ^ (-(N_tail : ℝ))) :=
                      mul_le_mul hc1 hpt (norm_nonneg _) zero_le_one
                  _ = C_N * (1 + |‖x - P.1‖ - P.2|) ^ (-(N_tail : ℝ)) := one_mul _
        refine (ENNReal.ofReal_le_ofReal hnorm).trans ?_
        rw [ENNReal.ofReal_sum_of_nonneg (fun m _ => Finset.sum_nonneg fun P _ => by positivity)]
        refine Finset.sum_le_sum fun m hm => ?_
        rw [ENNReal.ofReal_sum_of_nonneg (fun P _ => by positivity)]
        refine Finset.sum_le_sum fun P hP => ?_
        rw [if_pos (hout x hxΩ m hm P hP)]
      have htail_vol : volume ({x : Space d | lam ≤ ‖G j k x‖} ∩ Ωᶜ) ≤
          ENNReal.ofReal (C_tail * u ^ (-1 + δ) * lam⁻¹ * Mj j) := by
        have hmarkov : ENNReal.ofReal lam * volume {x : Space d | ENNReal.ofReal lam ≤ F_maj x} ≤
            ∫⁻ x, F_maj x := mul_meas_ge_le_lintegral₀ hF_meas.aemeasurable _
        have hint_F : ∫⁻ x, F_maj x ≤ ENNReal.ofReal (C_tail * u ^ (-1 + δ) * Mj j) := by
          have hsum_int : ∫⁻ x, F_maj x =
              ∑ m ∈ Mset, ∑ P ∈ S m j k,
                ENNReal.ofReal C_N *
                  ∫⁻ x in {x : Space d | u ^ ζ < |‖x - P.1‖ - P.2|},
                    ENNReal.ofReal ((1 + |‖x - P.1‖ - P.2|) ^ (-(N_tail : ℝ))) := by
            simp only [F_maj]
            rw [lintegral_finset_sum_r2d]
            · refine Finset.sum_congr rfl fun m _ => ?_
              rw [lintegral_finset_sum_r2d]
              · refine Finset.sum_congr rfl fun P _ => ?_
                have hcont : Continuous (fun x : Space d => |‖x - P.1‖ - P.2|) := by fun_prop
                have hms : MeasurableSet {x : Space d | u ^ ζ < |‖x - P.1‖ - P.2|} :=
                  measurableSet_lt measurable_const hcont.measurable
                let f_ind : Space d → ℝ≥0∞ :=
                  {x : Space d | u ^ ζ < |‖x - P.1‖ - P.2|}.indicator
                    (fun x => ENNReal.ofReal ((1 + |‖x - P.1‖ - P.2|) ^ (-(N_tail : ℝ))))
                have hf_ind_meas : Measurable f_ind :=
                  (ENNReal.measurable_ofReal.comp
                    ((measurable_const.add hcont.measurable).pow_const _)).indicator hms
                have hlhs : ∫⁻ x in {x : Space d | u ^ ζ < |‖x - P.1‖ - P.2|},
                    ENNReal.ofReal ((1 + |‖x - P.1‖ - P.2|) ^ (-(N_tail : ℝ))) =
                    ∫⁻ x, f_ind x := (lintegral_indicator hms _).symm
                rw [hlhs, ← lintegral_const_mul _ hf_ind_meas]
                refine lintegral_congr fun x => ?_
                dsimp only [f_ind]
                by_cases hx : u ^ ζ < |‖x - P.1‖ - P.2|
                · rw [if_pos hx, Set.indicator_of_mem (show x ∈ {x : Space d | u ^ ζ < |‖x - P.1‖ - P.2|} from hx),
                      ENNReal.ofReal_mul hCN_pos.le]
                · rw [if_neg hx, Set.indicator_of_notMem (show x ∉ {x : Space d | u ^ ζ < |‖x - P.1‖ - P.2|} from hx),
                      mul_zero]
              · intro P _
                have hcont : Continuous (fun x : Space d => |‖x - P.1‖ - P.2|) := by fun_prop
                refine Measurable.ite (measurableSet_lt measurable_const hcont.measurable) ?_ measurable_const
                exact ENNReal.measurable_ofReal.comp
                  (measurable_const.mul ((measurable_const.add hcont.measurable).pow_const _))
            · intro m _
              refine Finset.measurable_sum _ fun P _ => ?_
              have hcont : Continuous (fun x : Space d => |‖x - P.1‖ - P.2|) := by fun_prop
              refine Measurable.ite (measurableSet_lt measurable_const hcont.measurable) ?_ measurable_const
              exact ENNReal.measurable_ofReal.comp
                (measurable_const.mul ((measurable_const.add hcont.measurable).pow_const _))
          rw [hsum_int]
          have huζ_ge1 : (1 : ℝ) ≤ u ^ ζ := Real.one_le_rpow hu_ge1 hζ_pos.le
          have hu_tail : (u ^ ζ) ^ (-((N_tail - d - 1 : ℕ) : ℝ)) ≤ u ^ (-1 + δ) := by
            rw [← Real.rpow_mul hu_pos.le]
            refine Real.rpow_le_rpow_of_exponent_le hu_ge1 ?_
            linarith
          calc ∑ m ∈ Mset, ∑ P ∈ S m j k,
                  ENNReal.ofReal C_N *
                    ∫⁻ x in {x : Space d | u ^ ζ < |‖x - P.1‖ - P.2|},
                      ENNReal.ofReal ((1 + |‖x - P.1‖ - P.2|) ^ (-(N_tail : ℝ)))
              ≤ ∑ m ∈ Mset, ∑ P ∈ S m j k,
                  ENNReal.ofReal (C_tail * u ^ (-1 + δ) * ((2 : ℝ) ^ m) ^ (d - 1)) := by
                refine Finset.sum_le_sum fun m _ => Finset.sum_le_sum fun P hP => ?_
                have hPE : P ∈ E m j := (Finset.mem_filter.mp hP).1
                have hP0 : P ∈ Pset₀ := (Finset.mem_filter.mp hPE).1
                have hPr : 1 ≤ P.2 := hr P (Finset.mem_filter.mp hP0).1
                have hPm : radScale P = m := (Finset.mem_filter.mp hPE).2.1
                have hP_hi : P.2 < 2 * (2 : ℝ) ^ m := hPm ▸ (nat_log2_bounds hPr).2
                have ht := tail_lintegral_le hd P.1 hPr huζ_ge1 N_tail hN_ge
                rw [hcVol_eq, ← ENNReal.ofReal_mul (by positivity)] at ht
                refine (mul_le_mul' le_rfl ht).trans ?_
                rw [← ENNReal.ofReal_mul hCN_pos.le]
                refine ENNReal.ofReal_le_ofReal ?_
                have hP_pow : P.2 ^ (d - 1) ≤ 2 ^ (d - 1) * ((2 : ℝ) ^ m) ^ (d - 1) := by
                  rw [← mul_pow]
                  exact pow_le_pow_left₀ (by linarith) hP_hi.le _
                calc C_N * (2 ^ (N_tail + 1) * (d : ℝ) * P.2 ^ (d - 1) *
                        (u ^ ζ) ^ (-((N_tail - d - 1 : ℕ) : ℝ)) * cVol)
                    ≤ C_N * (2 ^ (N_tail + 1) * (d : ℝ) *
                        (2 ^ (d - 1) * ((2 : ℝ) ^ m) ^ (d - 1)) * u ^ (-1 + δ) * cVol) := by
                      gcongr
                  _ = C_tail * u ^ (-1 + δ) * ((2 : ℝ) ^ m) ^ (d - 1) := by
                      dsimp only [C_tail]; ring
            _ = ENNReal.ofReal (∑ m ∈ Mset,
                  C_tail * u ^ (-1 + δ) * ((2 : ℝ) ^ m) ^ (d - 1) * ((S m j k).card : ℝ)) := by
                rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
                refine Finset.sum_congr rfl fun m _ => ?_
                rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
                    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
                congr 1; ring
            _ ≤ ENNReal.ofReal (C_tail * u ^ (-1 + δ) * Mj j) := by
                refine ENNReal.ofReal_le_ofReal ?_
                dsimp only [Mj]
                rw [Finset.mul_sum]
                refine Finset.sum_le_sum fun m _ => ?_
                have hle : ((S m j k).card : ℝ) ≤ ((E m j).card : ℝ) := by
                  exact_mod_cast Finset.card_filter_le _ _
                have hnn : 0 ≤ C_tail * u ^ (-1 + δ) * ((2 : ℝ) ^ m) ^ (d - 1) := by positivity
                calc C_tail * u ^ (-1 + δ) * ((2 : ℝ) ^ m) ^ (d - 1) * ((S m j k).card : ℝ)
                    ≤ C_tail * u ^ (-1 + δ) * ((2 : ℝ) ^ m) ^ (d - 1) * ((E m j).card : ℝ) :=
                      mul_le_mul_of_nonneg_left hle hnn
                  _ = C_tail * u ^ (-1 + δ) * (((2 : ℝ) ^ m) ^ (d - 1) * ((E m j).card : ℝ)) := by ring
        have hstep : volume ({x : Space d | lam ≤ ‖G j k x‖} ∩ Ωᶜ) ≤
            (ENNReal.ofReal lam)⁻¹ * ENNReal.ofReal (C_tail * u ^ (-1 + δ) * Mj j) := by
          have hlam_ne0 : ENNReal.ofReal lam ≠ 0 := (ENNReal.ofReal_pos.mpr hlam).ne'
          have hlam_netop : ENNReal.ofReal lam ≠ ⊤ := ENNReal.ofReal_ne_top
          have hmul : ENNReal.ofReal lam * volume ({x : Space d | lam ≤ ‖G j k x‖} ∩ Ωᶜ) ≤
              ENNReal.ofReal (C_tail * u ^ (-1 + δ) * Mj j) :=
            (mul_le_mul' le_rfl (measure_mono hsub_out)).trans (hmarkov.trans hint_F)
          calc volume ({x : Space d | lam ≤ ‖G j k x‖} ∩ Ωᶜ)
              = (ENNReal.ofReal lam)⁻¹ * (ENNReal.ofReal lam * volume ({x : Space d | lam ≤ ‖G j k x‖} ∩ Ωᶜ)) := by
                rw [← mul_assoc, ENNReal.inv_mul_cancel hlam_ne0 hlam_netop, one_mul]
            _ ≤ (ENNReal.ofReal lam)⁻¹ * ENNReal.ofReal (C_tail * u ^ (-1 + δ) * Mj j) :=
                mul_le_mul' le_rfl hmul
        refine hstep.trans ?_
        rw [← ENNReal.ofReal_inv_of_pos hlam, ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        ring_nf; rfl
      -- Combine `Ω` and `Ωᶜ`
      have hcov : {x : Space d | lam ≤ ‖G j k x‖} ⊆
          Ω ∪ ({x : Space d | lam ≤ ‖G j k x‖} ∩ Ωᶜ) := fun x hx => by
        by_cases hxΩ : x ∈ Ω
        · exact Or.inl hxΩ
        · exact Or.inr ⟨hx, hxΩ⟩
      calc volume {x : Space d | lam ≤ ‖G j k x‖}
          ≤ volume Ω + volume ({x : Space d | lam ≤ ‖G j k x‖} ∩ Ωᶜ) :=
            (measure_mono hcov).trans (measure_union_le _ _)
        _ ≤ ENNReal.ofReal (C_ann * u ^ (-1 + δ) * Mj j) +
              ENNReal.ofReal (C_tail * u ^ (-1 + δ) * lam⁻¹ * Mj j) :=
            add_le_add hΩ_vol htail_vol
        _ = ENNReal.ofReal (C_ann * u ^ (-1 + δ) * Mj j +
              C_tail * u ^ (-1 + δ) * lam⁻¹ * Mj j) :=
            (ENNReal.ofReal_add (by positivity) (by positivity)).symm
        _ ≤ ENNReal.ofReal (C_small * u ^ (-1 + δ) * (1 + lam⁻¹) * Mj j) := by
            refine ENNReal.ofReal_le_ofReal ?_
            have hMj_nn : 0 ≤ Mj j := Finset.sum_nonneg fun _ _ => by positivity
            have h1 : C_ann ≤ C_small := (le_max_left _ _).trans (by linarith)
            have h2 : C_tail ≤ C_small := (le_max_right _ _).trans (by linarith)
            have hu_nn : 0 ≤ u ^ (-1 + δ) := by positivity
            nlinarith [mul_nonneg hu_nn hMj_nn, mul_nonneg (mul_nonneg hu_nn (inv_nonneg.mpr hlam.le)) hMj_nn]
  -- Step B: For each `k ∈ Kset`, bound `eLpNorm (∑ j ∈ Jset, 2^j * G j k) p`
  have hG_meas : ∀ j k, Measurable (G j k) := by
    intro j k
    refine Finset.measurable_sum _ fun m _ => Finset.measurable_sum _ fun P _ => ?_
    exact measurable_const.mul (continuous_halfWaveAtom (by omega) χ hχ_smooth hχ_cs hχ_supp P).measurable
  have hslice_k : ∀ k ∈ Kset,
      eLpNorm (fun x => ∑ j ∈ Jset, ((2 : ℝ) ^ j : ℂ) * G j k x)
          (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal ((4 : ℝ) ^ (1 / pCrit d) * (4 * C_0 ^ (1 / p) * S_n) *
          r₃ ^ k * B_sum ^ (1 / p)) := by
    intro k hk
    set u : ℝ := (2 : ℝ) ^ k
    set Λ : ℝ := (4 * u) ^ (1 / pCrit d)
    have hu_ge1 : (1 : ℝ) ≤ u := one_le_pow₀ (by norm_num)
    have hu_pos : 0 < u := by linarith
    have hΛ_ge1 : (1 : ℝ) ≤ Λ := Real.one_le_rpow (by linarith) (by positivity)
    have hΛ_pos : 0 < Λ := by linarith
    let V : ℤ → Space d → ℂ := fun j x => ((Λ⁻¹ : ℝ) : ℂ) * G j k x
    let Vn : ℤ → ℤ → Space d → ℂ := fun j n x =>
      if (2 : ℝ) ^ n ≤ ‖V j x‖ ∧ ‖V j x‖ < (2 : ℝ) ^ (n + 1) then V j x else 0
    let Wn : ℤ → Space d → ℝ := fun n x =>
      ∑ j ∈ Jset, (2 : ℝ) ^ j * ‖Vn j n x‖
    have hVn_meas : ∀ j n, Measurable (Vn j n) := by
      intro j n
      have hV_meas : Measurable (V j) := measurable_const.mul (hG_meas j k)
      refine Measurable.ite ?_ hV_meas measurable_const
      exact (measurableSet_le measurable_const hV_meas.norm).inter
        (measurableSet_lt hV_meas.norm measurable_const)
    have hWn_meas : ∀ n, Measurable (Wn n) := fun n =>
      Finset.measurable_sum _ fun j _ => measurable_const.mul (hVn_meas j n).norm
    -- Pointwise `L^p` bound for each height slice `Wn n`
    let c_n : ℤ → ℝ := fun n => if n < 0 then (2 : ℝ) ^ (-n) else ((2 : ℝ) ^ n) ^ (-p₁)
    have hWn_Lp : ∀ n : ℤ,
        eLpNorm (Wn n) (ENNReal.ofReal p) volume ≤
          ENNReal.ofReal (4 * C_0 ^ (1 / p) * u ^ ((-1 + δ) / p) * B_sum ^ (1 / p)) *
            ENNReal.ofReal ((2 : ℝ) ^ n * (c_n n) ^ (1 / p)) := by
      intro n
      have hp_ne0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
      have hp_netop : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 hp_netop (hWn_meas n).aestronglyMeasurable,
          ENNReal.toReal_ofReal hp0.le]
      -- Pointwise bound: `(Wn n x)^p ≤ (4 * 2^n)^p * ∑ j ∈ Jset, (2^j)^p * 1_{2^n * Λ ≤ ‖G j k x‖}`
      have hpt : ∀ x : Space d,
          ‖Wn n x‖ₑ ^ p ≤
            ENNReal.ofReal ((4 * (2 : ℝ) ^ n) ^ p) *
              ∑ j ∈ Jset,
                (if (2 : ℝ) ^ n * Λ ≤ ‖G j k x‖ then ENNReal.ofReal (((2 : ℝ) ^ j) ^ p) else 0) := by
        intro x
        have hWn_nn : 0 ≤ Wn n x := Finset.sum_nonneg fun _ _ => by positivity
        rw [← ofReal_norm_eq_eNorm_r2d, Real.norm_of_nonneg hWn_nn,
            ENNReal.ofReal_rpow_of_nonneg hWn_nn hp0.le]
        let A := Jset.filter (fun j => Vn j n x ≠ 0)
        rcases A.eq_empty_or_nonempty with hAe | hAne
        · have hW0 : Wn n x = 0 := by
            refine Finset.sum_eq_zero fun j hj => ?_
            have hnot : j ∉ A := by simp [hAe]
            have h0 : Vn j n x = 0 := by
              by_contra hne
              exact hnot (Finset.mem_filter.mpr ⟨hj, hne⟩)
            simp [h0]
          rw [hW0, Real.zero_rpow hp0.ne', ENNReal.ofReal_zero]
          exact zero_le
        · let j₀ := A.max' hAne
          have hj₀A : j₀ ∈ A := Finset.max'_mem A hAne
          have hj₀J : j₀ ∈ Jset := (Finset.mem_filter.mp hj₀A).1
          have hj₀ne : Vn j₀ n x ≠ 0 := (Finset.mem_filter.mp hj₀A).2
          have hj₀_cond : (2 : ℝ) ^ n ≤ ‖V j₀ x‖ ∧ ‖V j₀ x‖ < (2 : ℝ) ^ (n + 1) := by
            by_contra hnot
            exact hj₀ne (by simp [Vn, hnot])
          have hj₀_G : (2 : ℝ) ^ n * Λ ≤ ‖G j₀ k x‖ := by
            have hVnrm : ‖V j₀ x‖ = Λ⁻¹ * ‖G j₀ k x‖ := by
              simp only [V, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hΛ_pos.le)]
            rw [hVnrm, inv_mul_eq_div, le_div_iff₀ hΛ_pos] at hj₀_cond
            exact hj₀_cond.1
          have hWn_le : Wn n x ≤ 4 * (2 : ℝ) ^ n * (2 : ℝ) ^ j₀ := by
            have hEq : Wn n x = ∑ j ∈ A, (2 : ℝ) ^ j * ‖Vn j n x‖ := by
              symm
              refine Finset.sum_subset (Finset.filter_subset _ _) fun j hj hnot => ?_
              have h0 : Vn j n x = 0 := by
                by_contra hne
                exact hnot (Finset.mem_filter.mpr ⟨hj, hne⟩)
              simp [h0]
            rw [hEq]
            calc ∑ j ∈ A, (2 : ℝ) ^ j * ‖Vn j n x‖
                ≤ ∑ j ∈ A, (2 : ℝ) ^ j * (2 : ℝ) ^ (n + 1) := by
                  refine Finset.sum_le_sum fun j hj => ?_
                  have hne : Vn j n x ≠ 0 := (Finset.mem_filter.mp hj).2
                  have hc : (2 : ℝ) ^ n ≤ ‖V j x‖ ∧ ‖V j x‖ < (2 : ℝ) ^ (n + 1) := by
                    by_contra hnot
                    exact hne (by simp [Vn, hnot])
                  have : ‖Vn j n x‖ ≤ (2 : ℝ) ^ (n + 1) := by
                    simp only [Vn, if_pos hc]; exact hc.2.le
                  gcongr
              _ = (2 : ℝ) ^ (n + 1) * ∑ j ∈ A, (2 : ℝ) ^ j := by
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => mul_comm _ _
              _ ≤ (2 : ℝ) ^ (n + 1) * (2 * (2 : ℝ) ^ j₀) := by
                  gcongr; exact sum_two_zpow_le_two_mul_max A hAne
              _ = 4 * (2 : ℝ) ^ n * (2 : ℝ) ^ j₀ := by
                  rw [zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0)]; ring
          have hpow : (Wn n x) ^ p ≤ (4 * (2 : ℝ) ^ n) ^ p * ((2 : ℝ) ^ j₀) ^ p := by
            rw [← Real.mul_rpow (by positivity) (by positivity)]
            exact Real.rpow_le_rpow hWn_nn hWn_le hp0.le
          refine (ENNReal.ofReal_le_ofReal hpow).trans ?_
          rw [ENNReal.ofReal_mul (by positivity)]
          refine mul_le_mul' le_rfl ?_
          have hterm : ENNReal.ofReal (((2 : ℝ) ^ j₀) ^ p) =
              (if (2 : ℝ) ^ n * Λ ≤ ‖G j₀ k x‖ then ENNReal.ofReal (((2 : ℝ) ^ j₀) ^ p) else 0) :=
            (if_pos hj₀_G).symm
          rw [hterm]
          exact Finset.single_le_sum
            (f := fun j => if (2 : ℝ) ^ n * Λ ≤ ‖G j k x‖ then ENNReal.ofReal (((2 : ℝ) ^ j) ^ p) else 0)
            (fun _ _ => zero_le) hj₀J
      -- Integrate the pointwise bound
      have hint_le : ∫⁻ x, ‖Wn n x‖ₑ ^ p ≤
          ENNReal.ofReal (((4 * (2 : ℝ) ^ n) ^ p) *
            (C_0 * u ^ (-1 + δ) * c_n n * B_sum)) := by
        calc ∫⁻ x, ‖Wn n x‖ₑ ^ p
            ≤ ∫⁻ x, ENNReal.ofReal ((4 * (2 : ℝ) ^ n) ^ p) *
                ∑ j ∈ Jset,
                  (if (2 : ℝ) ^ n * Λ ≤ ‖G j k x‖ then ENNReal.ofReal (((2 : ℝ) ^ j) ^ p) else 0) :=
              lintegral_mono hpt
          _ = ENNReal.ofReal ((4 * (2 : ℝ) ^ n) ^ p) *
                ∑ j ∈ Jset, ENNReal.ofReal (((2 : ℝ) ^ j) ^ p) *
                  volume {x : Space d | (2 : ℝ) ^ n * Λ ≤ ‖G j k x‖} := by
              rw [lintegral_const_mul _ (Finset.measurable_sum _ fun j _ =>
                Measurable.ite (measurableSet_le measurable_const (hG_meas j k).norm)
                  measurable_const measurable_const)]
              congr 1
              rw [lintegral_finset_sum_r2d]
              · refine Finset.sum_congr rfl fun j _ => ?_
                have hms : MeasurableSet {x : Space d | (2 : ℝ) ^ n * Λ ≤ ‖G j k x‖} :=
                  measurableSet_le measurable_const (hG_meas j k).norm
                have heq : (fun x : Space d =>
                    if (2 : ℝ) ^ n * Λ ≤ ‖G j k x‖ then ENNReal.ofReal (((2 : ℝ) ^ j) ^ p) else 0) =
                    Set.indicator {x : Space d | (2 : ℝ) ^ n * Λ ≤ ‖G j k x‖}
                      (fun _ => ENNReal.ofReal (((2 : ℝ) ^ j) ^ p)) := by
                  ext x; by_cases hx : (2 : ℝ) ^ n * Λ ≤ ‖G j k x‖ <;> simp [hx]
                rw [heq, lintegral_indicator_const hms]
              · intro j _
                exact Measurable.ite (measurableSet_le measurable_const (hG_meas j k).norm)
                  measurable_const measurable_const
          _ ≤ ENNReal.ofReal ((4 * (2 : ℝ) ^ n) ^ p) *
                ∑ j ∈ Jset, ENNReal.ofReal (((2 : ℝ) ^ j) ^ p) *
                  ENNReal.ofReal (C_0 * u ^ (-1 + δ) * c_n n * Mj j) := by
              refine mul_le_mul' le_rfl (Finset.sum_le_sum fun j hj => mul_le_mul' le_rfl ?_)
              have hlam_pos : 0 < (2 : ℝ) ^ n * Λ := by positivity
              have hfd := hfull_dist j hj k hk ((2 : ℝ) ^ n * Λ) hlam_pos
              dsimp only at hfd
              refine hfd.trans ?_
              split_ifs with hge
              · -- `Λ ≤ 2^n * Λ`, hence `0 ≤ n`
                have hn_ge : ¬ n < 0 := by
                  intro hlt
                  have h2lt : (2 : ℝ) ^ n < 1 := by
                    have : n ≤ -1 := by omega
                    calc (2 : ℝ) ^ n ≤ (2 : ℝ) ^ (-1 : ℤ) :=
                          zpow_le_zpow_right₀ (by norm_num) this
                      _ < 1 := by norm_num
                  nlinarith
                simp only [c_n, if_neg hn_ge]
                refine ENNReal.ofReal_le_ofReal ?_
                have hMj_nn : 0 ≤ Mj j := Finset.sum_nonneg fun _ _ => by positivity
                have hΛ_pow : Λ ^ (-p₁) ≤ u ^ (-1 + δ) := by
                  dsimp only [Λ, p₁]
                  rw [← Real.rpow_mul (by positivity)]
                  have hexp : 1 / pCrit d * -(pCrit d * (1 - δ)) = -(1 - δ) := by
                    field_simp
                  rw [hexp, Real.mul_rpow (by norm_num) hu_pos.le]
                  have h4le : (4 : ℝ) ^ (-1 + δ) ≤ 1 :=
                    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
                  have : -(1 - δ) = -1 + δ := by ring
                  rw [this]
                  nlinarith [Real.rpow_pos_of_pos hu_pos (-1 + δ)]
                have hprod : ((2 : ℝ) ^ n * Λ) ^ (-pCrit d * (1 - δ)) =
                    ((2 : ℝ) ^ n) ^ (-p₁) * Λ ^ (-p₁) := by
                  have : -pCrit d * (1 - δ) = -p₁ := by dsimp only [p₁]; ring
                  rw [this, Real.mul_rpow (by positivity) hΛ_pos.le]
                rw [hprod]
                have hC_le : C_dist ≤ C_0 := le_max_right _ _
                calc C_dist * (((2 : ℝ) ^ n) ^ (-p₁) * Λ ^ (-p₁)) * Mj j
                    ≤ C_0 * (((2 : ℝ) ^ n) ^ (-p₁) * u ^ (-1 + δ)) * Mj j := by gcongr
                  _ = C_0 * u ^ (-1 + δ) * ((2 : ℝ) ^ n) ^ (-p₁) * Mj j := by ring
              · -- `2^n * Λ < Λ`, hence `n < 0`
                have hn_lt : n < 0 := by
                  by_contra hge0
                  have h2ge : (1 : ℝ) ≤ (2 : ℝ) ^ n := by
                    have : (0 : ℤ) ≤ n := not_lt.mp hge0
                    simpa using zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) this
                  exact hge (by nlinarith)
                simp only [c_n, if_pos hn_lt]
                refine ENNReal.ofReal_le_ofReal ?_
                have hMj_nn : 0 ≤ Mj j := Finset.sum_nonneg fun _ _ => by positivity
                have hinv : 1 + ((2 : ℝ) ^ n * Λ)⁻¹ ≤ 2 * (2 : ℝ) ^ (-n) := by
                  have h2n_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (-n) := by
                    have : (0 : ℤ) ≤ -n := by omega
                    simpa using zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) this
                  have h1 : ((2 : ℝ) ^ n * Λ)⁻¹ ≤ ((2 : ℝ) ^ n)⁻¹ :=
                    inv_anti₀ (by positivity) (by nlinarith)
                  rw [← zpow_neg] at h1
                  linarith
                have hC_le : 2 * C_small ≤ C_0 := le_max_left _ _
                calc C_small * u ^ (-1 + δ) * (1 + ((2 : ℝ) ^ n * Λ)⁻¹) * Mj j
                    ≤ C_small * u ^ (-1 + δ) * (2 * (2 : ℝ) ^ (-n)) * Mj j := by gcongr
                  _ = (2 * C_small) * u ^ (-1 + δ) * (2 : ℝ) ^ (-n) * Mj j := by ring
                  _ ≤ C_0 * u ^ (-1 + δ) * (2 : ℝ) ^ (-n) * Mj j := by gcongr
          _ = ENNReal.ofReal (((4 * (2 : ℝ) ^ n) ^ p) *
                (C_0 * u ^ (-1 + δ) * c_n n * B_sum)) := by
              have hsum_eq' : ∑ j ∈ Jset, ENNReal.ofReal (((2 : ℝ) ^ j) ^ p) *
                    ENNReal.ofReal (C_0 * u ^ (-1 + δ) * c_n n * Mj j) =
                  ENNReal.ofReal (C_0 * u ^ (-1 + δ) * c_n n * B_sum) := by
                have hc_nn : 0 ≤ c_n n := by dsimp only [c_n]; split_ifs <;> positivity
                calc ∑ j ∈ Jset, ENNReal.ofReal (((2 : ℝ) ^ j) ^ p) *
                        ENNReal.ofReal (C_0 * u ^ (-1 + δ) * c_n n * Mj j)
                    = ∑ j ∈ Jset, ENNReal.ofReal ((((2 : ℝ) ^ j) ^ p) *
                        (C_0 * u ^ (-1 + δ) * c_n n * Mj j)) :=
                      Finset.sum_congr rfl fun j _ => (ENNReal.ofReal_mul (by positivity)).symm
                  _ = ENNReal.ofReal (∑ j ∈ Jset, (((2 : ℝ) ^ j) ^ p) *
                        (C_0 * u ^ (-1 + δ) * c_n n * Mj j)) := by
                      rw [ENNReal.ofReal_sum_of_nonneg]
                      intro j _
                      have hMj_nn : 0 ≤ Mj j := Finset.sum_nonneg fun _ _ => by positivity
                      positivity
                  _ = ENNReal.ofReal (C_0 * u ^ (-1 + δ) * c_n n * B_sum) := by
                      congr 1; dsimp only [B_sum]; rw [Finset.mul_sum]
                      refine Finset.sum_congr rfl fun j _ => by ring
              rw [hsum_eq', ← ENNReal.ofReal_mul (by positivity)]
      -- Raise to `1 / p`
      have hc_nn : 0 ≤ c_n n := by dsimp only [c_n]; split_ifs <;> positivity
      calc (∫⁻ x, ‖Wn n x‖ₑ ^ p) ^ (1 / p)
          ≤ (ENNReal.ofReal (((4 * (2 : ℝ) ^ n) ^ p) *
              (C_0 * u ^ (-1 + δ) * c_n n * B_sum))) ^ (1 / p) :=
            ENNReal.rpow_le_rpow hint_le (by positivity)
        _ = ENNReal.ofReal ((((4 * (2 : ℝ) ^ n) ^ p) *
              (C_0 * u ^ (-1 + δ) * c_n n * B_sum)) ^ (1 / p)) := by
            rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]
        _ = ENNReal.ofReal (4 * C_0 ^ (1 / p) * u ^ ((-1 + δ) / p) * B_sum ^ (1 / p)) *
              ENNReal.ofReal ((2 : ℝ) ^ n * (c_n n) ^ (1 / p)) := by
            rw [← ENNReal.ofReal_mul (by positivity)]
            congr 1
            rw [Real.mul_rpow (by positivity) (by positivity),
                ← Real.rpow_mul (by positivity), mul_one_div_cancel hp0.ne', Real.rpow_one,
                Real.mul_rpow (by positivity) hBsum_nonneg,
                Real.mul_rpow (by positivity) hc_nn,
                Real.mul_rpow hC0_pos.le (by positivity),
                ← Real.rpow_mul hu_pos.le]
            rw [show (-1 + δ) * (1 / p) = (-1 + δ) / p by ring]
            ring
    -- Sum `Wn n` over `n : ℤ` via monotone convergence on `Finset.Icc (-M) M`
    have hV_sum : eLpNorm (fun x => ∑ j ∈ Jset, ((2 : ℝ) ^ j : ℂ) * V j x)
        (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal (4 * C_0 ^ (1 / p) * u ^ ((-1 + δ) / p) * B_sum ^ (1 / p) * S_n) := by
      have hp_ge1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
        rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp1.le
      have hp_ne0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
      have hp_netop : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
      -- Pointwise monotone limit: `‖∑ j, 2^j V j x‖ ≤ ⨆ M : ℕ, ∑ n ∈ Icc (-M) M, Wn n x`
      let S_M : ℕ → Space d → ℝ := fun M x => ∑ n ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), Wn n x
      have hSM_mono : ∀ x, Monotone (fun M => ENNReal.ofReal (S_M M x) ^ p) := by
        intro x M₁ M₂ hM
        refine ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal ?_) hp0.le
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun n _ _ =>
          Finset.sum_nonneg fun _ _ => by positivity
        intro n hn
        simp only [Finset.mem_Icc] at hn ⊢
        omega
      have hpt_sup : ∀ x : Space d,
          ‖∑ j ∈ Jset, ((2 : ℝ) ^ j : ℂ) * V j x‖ₑ ^ p ≤
            ⨆ M : ℕ, ENNReal.ofReal (S_M M x) ^ p := by
        intro x
        -- Pick `M` large enough to capture all `Int.floor (Real.logb 2 ‖V j x‖)` for `j ∈ Jset`
        let M : ℕ := Jset.sup (fun j => (Int.floor (Real.logb 2 ‖V j x‖)).natAbs)
        refine le_iSup_of_le M ?_
        have hnorm_le : ‖∑ j ∈ Jset, ((2 : ℝ) ^ j : ℂ) * V j x‖ ≤ S_M M x := by
          calc ‖∑ j ∈ Jset, ((2 : ℝ) ^ j : ℂ) * V j x‖
              ≤ ∑ j ∈ Jset, ‖((2 : ℝ) ^ j : ℂ) * V j x‖ := norm_sum_le _ _
            _ = ∑ j ∈ Jset, (2 : ℝ) ^ j * ‖V j x‖ := by
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [norm_mul, norm_zpow, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
            _ = ∑ j ∈ Jset, ∑ n ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), (2 : ℝ) ^ j * ‖Vn j n x‖ := by
                refine Finset.sum_congr rfl fun j hj => ?_
                by_cases hV0 : V j x = 0
                · simp [hV0, Vn]
                · have hpos : 0 < ‖V j x‖ := norm_pos_iff.mpr hV0
                  let n₀ := Int.floor (Real.logb 2 ‖V j x‖)
                  have hn₀_mem : n₀ ∈ Finset.Icc (-(M : ℤ)) (M : ℤ) := by
                    have hle : n₀.natAbs ≤ M := Finset.le_sup (f := fun j => (Int.floor (Real.logb 2 ‖V j x‖)).natAbs) hj
                    simp only [Finset.mem_Icc]
                    omega
                  have hn₀_bnd : (2 : ℝ) ^ n₀ ≤ ‖V j x‖ ∧ ‖V j x‖ < (2 : ℝ) ^ (n₀ + 1) :=
                    int_log2_bounds hpos
                  symm
                  rw [Finset.sum_eq_single n₀]
                  · dsimp only [Vn]
                    rw [if_pos hn₀_bnd]
                  · intro n _ hne
                    have hnot : ¬ ((2 : ℝ) ^ n ≤ ‖V j x‖ ∧ ‖V j x‖ < (2 : ℝ) ^ (n + 1)) := by
                      rintro ⟨hlo, hhi⟩
                      rcases lt_or_gt_of_ne hne with hlt | hgt
                      · have : n + 1 ≤ n₀ := by omega
                        have : (2 : ℝ) ^ (n + 1) ≤ (2 : ℝ) ^ n₀ :=
                          zpow_le_zpow_right₀ (by norm_num) this
                        linarith [hn₀_bnd.1]
                      · have : n₀ + 1 ≤ n := by omega
                        have : (2 : ℝ) ^ (n₀ + 1) ≤ (2 : ℝ) ^ n :=
                          zpow_le_zpow_right₀ (by norm_num) this
                        linarith [hn₀_bnd.2]
                    simp [Vn, hnot]
                  · intro hnot; exact absurd hn₀_mem hnot
            _ = S_M M x := by
                dsimp only [S_M, Wn]
                rw [Finset.sum_comm]
        rw [← ofReal_norm_eq_eNorm_r2d]
        exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hnorm_le) hp0.le
      have hV_meas : Measurable (fun x : Space d => ∑ j ∈ Jset, ((2 : ℝ) ^ j : ℂ) * V j x) :=
        Finset.measurable_sum _ fun j _ => measurable_const.mul (measurable_const.mul (hG_meas j k))
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 hp_netop hV_meas.aestronglyMeasurable,
          ENNReal.toReal_ofReal hp0.le]
      have hM_bound : ∀ M : ℕ,
          (∫⁻ x, ENNReal.ofReal (S_M M x) ^ p) ^ (1 / p) ≤
            ENNReal.ofReal (4 * C_0 ^ (1 / p) * u ^ ((-1 + δ) / p) * B_sum ^ (1 / p) * S_n) := by
        intro M
        have hSM_meas : Measurable (S_M M) := Finset.measurable_sum _ fun n _ => hWn_meas n
        have hSM_eq : (∫⁻ x, ENNReal.ofReal (S_M M x) ^ p) ^ (1 / p) =
            eLpNorm (S_M M) (ENNReal.ofReal p) volume := by
          rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 hp_netop hSM_meas.aestronglyMeasurable,
              ENNReal.toReal_ofReal hp0.le]
          congr 1
          refine lintegral_congr fun x => ?_
          have hnn : 0 ≤ S_M M x :=
            Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
          rw [← ofReal_norm_eq_eNorm_r2d, Real.norm_of_nonneg hnn]
        rw [hSM_eq]
        have htri : eLpNorm (S_M M) (ENNReal.ofReal p) volume ≤
            ∑ n ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), eLpNorm (Wn n) (ENNReal.ofReal p) volume := by
          have hfn : S_M M = ∑ n ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), Wn n := by
            ext x; simp [S_M]
          rw [hfn]
          exact eLpNorm_sum_le hp_ge1
        calc eLpNorm (S_M M) (ENNReal.ofReal p) volume
            ≤ ∑ n ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), eLpNorm (Wn n) (ENNReal.ofReal p) volume := htri
          _ ≤ ∑ n ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
                ENNReal.ofReal (4 * C_0 ^ (1 / p) * u ^ ((-1 + δ) / p) * B_sum ^ (1 / p)) *
                  ENNReal.ofReal ((2 : ℝ) ^ n * (c_n n) ^ (1 / p)) :=
              Finset.sum_le_sum fun n _ => hWn_Lp n
          _ = ENNReal.ofReal (4 * C_0 ^ (1 / p) * u ^ ((-1 + δ) / p) * B_sum ^ (1 / p)) *
                ∑ n ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
                  ENNReal.ofReal ((2 : ℝ) ^ n * (c_n n) ^ (1 / p)) := by
              rw [Finset.mul_sum]
          _ ≤ ENNReal.ofReal (4 * C_0 ^ (1 / p) * u ^ ((-1 + δ) / p) * B_sum ^ (1 / p)) *
                ∑' n : ℤ, ENNReal.ofReal ((2 : ℝ) ^ n * (c_n n) ^ (1 / p)) :=
              mul_le_mul' le_rfl (sum_le_tsum _)
          _ ≤ ENNReal.ofReal (4 * C_0 ^ (1 / p) * u ^ ((-1 + δ) / p) * B_sum ^ (1 / p)) *
                ENNReal.ofReal S_n :=
              mul_le_mul' le_rfl (tsum_int_dyadic_bound hp1 hp_lt_p1)
          _ = ENNReal.ofReal (4 * C_0 ^ (1 / p) * u ^ ((-1 + δ) / p) * B_sum ^ (1 / p) * S_n) := by
              rw [← ENNReal.ofReal_mul (by positivity)]
      have hlim : ∫⁻ x, ‖∑ j ∈ Jset, ((2 : ℝ) ^ j : ℂ) * V j x‖ₑ ^ p ≤
          ⨆ M : ℕ, ∫⁻ x, ENNReal.ofReal (S_M M x) ^ p := by
        calc ∫⁻ x, ‖∑ j ∈ Jset, ((2 : ℝ) ^ j : ℂ) * V j x‖ₑ ^ p
            ≤ ∫⁻ x, ⨆ M : ℕ, ENNReal.ofReal (S_M M x) ^ p := lintegral_mono hpt_sup
          _ = ⨆ M : ℕ, ∫⁻ x, ENNReal.ofReal (S_M M x) ^ p := by
              refine lintegral_iSup (fun M => ?_) (fun M₁ M₂ hM x => hSM_mono x hM)
              exact (ENNReal.measurable_ofReal.comp
                (Finset.measurable_sum _ fun n _ => hWn_meas n)).pow_const p
      have hsup_le : (⨆ M : ℕ, ∫⁻ x, ENNReal.ofReal (S_M M x) ^ p) ≤
          (ENNReal.ofReal (4 * C_0 ^ (1 / p) * u ^ ((-1 + δ) / p) * B_sum ^ (1 / p) * S_n)) ^ p := by
        refine iSup_le fun M => ?_
        have hM := hM_bound M
        have hpow := ENNReal.rpow_le_rpow hM hp0.le
        rwa [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one] at hpow
      calc (∫⁻ x, ‖∑ j ∈ Jset, ((2 : ℝ) ^ j : ℂ) * V j x‖ₑ ^ p) ^ (1 / p)
          ≤ ((ENNReal.ofReal (4 * C_0 ^ (1 / p) * u ^ ((-1 + δ) / p) * B_sum ^ (1 / p) * S_n)) ^ p) ^ (1 / p) :=
            ENNReal.rpow_le_rpow (hlim.trans hsup_le) (by positivity)
        _ = ENNReal.ofReal (4 * C_0 ^ (1 / p) * u ^ ((-1 + δ) / p) * B_sum ^ (1 / p) * S_n) := by
            rw [← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one]
    -- Multiply by `Λ` to recover `∑ j ∈ Jset, 2^j * G j k`
    have hscale : (fun x => ∑ j ∈ Jset, ((2 : ℝ) ^ j : ℂ) * G j k x) =
        (Λ : ℂ) • (fun x => ∑ j ∈ Jset, ((2 : ℝ) ^ j : ℂ) * V j x) := by
      ext x
      simp only [Pi.smul_apply, smul_eq_mul, V, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hΛne : (Λ : ℂ) ≠ 0 := by exact_mod_cast hΛ_pos.ne'
      push_cast
      field_simp
    rw [hscale, eLpNorm_const_smul]
    calc ‖(Λ : ℂ)‖ₑ * eLpNorm (fun x => ∑ j ∈ Jset, ((2 : ℝ) ^ j : ℂ) * V j x)
            (ENNReal.ofReal p) volume
        ≤ ENNReal.ofReal Λ *
            ENNReal.ofReal (4 * C_0 ^ (1 / p) * u ^ ((-1 + δ) / p) * B_sum ^ (1 / p) * S_n) := by
          have hΛe : ‖(Λ : ℂ)‖ₑ = ENNReal.ofReal Λ := by
            rw [← ofReal_norm_eq_eNorm_r2d, Complex.norm_real, Real.norm_of_nonneg hΛ_pos.le]
          rw [hΛe]
          exact mul_le_mul' le_rfl hV_sum
      _ = ENNReal.ofReal ((4 : ℝ) ^ (1 / pCrit d) * (4 * C_0 ^ (1 / p) * S_n) *
            r₃ ^ k * B_sum ^ (1 / p)) := by
          rw [← ENNReal.ofReal_mul hΛ_pos.le]
          congr 1
          have hΛ_split : Λ = (4 : ℝ) ^ (1 / pCrit d) * u ^ (1 / pCrit d) :=
            Real.mul_rpow (by norm_num) hu_pos.le
          have hu_comb : u ^ (1 / pCrit d) * u ^ ((-1 + δ) / p) = r₃ ^ k := by
            rw [← Real.rpow_add hu_pos]
            have hexp : 1 / pCrit d + (-1 + δ) / p = -γ := by dsimp only [γ]; ring
            rw [hexp]
            dsimp only [u, r₃]
            rw [← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
                ← Real.rpow_natCast ((2 : ℝ) ^ (-γ)) k, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
            congr 1; ring
          rw [hΛ_split]
          calc (4 : ℝ) ^ (1 / pCrit d) * u ^ (1 / pCrit d) *
                (4 * C_0 ^ (1 / p) * u ^ ((-1 + δ) / p) * B_sum ^ (1 / p) * S_n)
              = (4 : ℝ) ^ (1 / pCrit d) * (4 * C_0 ^ (1 / p) * S_n) *
                  (u ^ (1 / pCrit d) * u ^ ((-1 + δ) / p)) * B_sum ^ (1 / p) := by ring
            _ = (4 : ℝ) ^ (1 / pCrit d) * (4 * C_0 ^ (1 / p) * S_n) *
                  r₃ ^ k * B_sum ^ (1 / p) := by rw [hu_comb]
  -- Step C: Sum over `k ∈ Kset` and raise to the `p`-th power
  have hp_ge1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp1.le
  have hLp_total : eLpNorm (fun x => ∑ P ∈ Pset₀, c P * halfWaveAtom χ P x)
      (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal (C_final * B_sum ^ (1 / p)) := by
    have hfn : (fun x => ∑ P ∈ Pset₀, c P * halfWaveAtom χ P x) =
        (2 : ℂ) • ∑ k ∈ Kset, (fun x => ∑ j ∈ Jset, ((2 : ℝ) ^ j : ℂ) * G j k x) := by
      ext x
      simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
      exact hdecomp x
    rw [hfn, eLpNorm_const_smul]
    have h2e : ‖(2 : ℂ)‖ₑ = ENNReal.ofReal 2 := by
      rw [← ofReal_norm_eq_eNorm_r2d]
      norm_num
    rw [h2e]
    calc ENNReal.ofReal 2 *
          eLpNorm (∑ k ∈ Kset, fun x => ∑ j ∈ Jset, ((2 : ℝ) ^ j : ℂ) * G j k x)
            (ENNReal.ofReal p) volume
        ≤ ENNReal.ofReal 2 *
            ∑ k ∈ Kset, eLpNorm (fun x => ∑ j ∈ Jset, ((2 : ℝ) ^ j : ℂ) * G j k x)
              (ENNReal.ofReal p) volume :=
          mul_le_mul' le_rfl (eLpNorm_sum_le hp_ge1)
      _ ≤ ENNReal.ofReal 2 *
            ∑ k ∈ Kset, ENNReal.ofReal ((4 : ℝ) ^ (1 / pCrit d) *
              (4 * C_0 ^ (1 / p) * S_n) * r₃ ^ k * B_sum ^ (1 / p)) :=
          mul_le_mul' le_rfl (Finset.sum_le_sum hslice_k)
      _ = ENNReal.ofReal (2 * ((4 : ℝ) ^ (1 / pCrit d) * (4 * C_0 ^ (1 / p) * S_n) *
            (∑ k ∈ Kset, r₃ ^ k) * B_sum ^ (1 / p))) := by
          rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity),
              ← ENNReal.ofReal_mul (by norm_num)]
          congr 1
          have hfactor : ∑ k ∈ Kset,
              (4 : ℝ) ^ (1 / pCrit d) * (4 * C_0 ^ (1 / p) * S_n) * r₃ ^ k * B_sum ^ (1 / p) =
              (4 : ℝ) ^ (1 / pCrit d) * (4 * C_0 ^ (1 / p) * S_n) *
                (∑ k ∈ Kset, r₃ ^ k) * B_sum ^ (1 / p) := by
            rw [Finset.mul_sum, Finset.sum_mul]
          rw [hfactor]
      _ ≤ ENNReal.ofReal (C_final * B_sum ^ (1 / p)) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hgeom := geom_sum_le_inv hr3_pos.le hr3_lt Kset
          calc 2 * ((4 : ℝ) ^ (1 / pCrit d) * (4 * C_0 ^ (1 / p) * S_n) *
                  (∑ k ∈ Kset, r₃ ^ k) * B_sum ^ (1 / p))
              ≤ 2 * ((4 : ℝ) ^ (1 / pCrit d) * (4 * C_0 ^ (1 / p) * S_n) *
                  (1 - r₃)⁻¹ * B_sum ^ (1 / p)) := by gcongr
            _ = C_final * B_sum ^ (1 / p) := by dsimp only [C_final]; ring
  -- Raise to `p`
  calc (eLpNorm (fun x => ∑ P ∈ Pset₀, c P * halfWaveAtom χ P x)
          (ENNReal.ofReal p) volume) ^ p
      ≤ (ENNReal.ofReal (C_final * B_sum ^ (1 / p))) ^ p :=
        ENNReal.rpow_le_rpow hLp_total hp0.le
    _ = ENNReal.ofReal ((C_final * B_sum ^ (1 / p)) ^ p) :=
        ENNReal.ofReal_rpow_of_nonneg (by positivity) hp0.le
    _ = ENNReal.ofReal (C_final ^ p * B_sum) := by
        congr 1
        rw [Real.mul_rpow hCfinal_pos.le (by positivity),
            ← Real.rpow_mul hBsum_nonneg, one_div_mul_cancel hp0.ne', Real.rpow_one]
    _ ≤ ENNReal.ofReal (C_final ^ p * ∑ P ∈ Pset, P.2 ^ (d - 1) * ‖c P‖ ^ p) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hRHS_bound (by positivity))

end

end ZeroLossLocalSmoothing.Proofs
