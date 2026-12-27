-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ZeroLossLocalSmoothing.Defs
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Section 9.4: Sharp Logarithmic Damping Criterion for Critical Bochner--Riesz Multipliers

Deduces Theorem 1.4(ii) (`thm_1_4_ii_log_bochner_riesz`) from the 1D Lorentz kernel
characterization of Theorem 1.4(i).
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal ContDiff

namespace ZeroLossLocalSmoothing.Proofs

noncomputable section

/-! ### 1. Elementary Arithmetic and Real Inequalities -/

private lemma alphaBR_pos {d : ℕ} (hd : 3 ≤ d) {p : ℝ} (hp1 : 1 < p) (hpc : p < pCrit d) :
    0 < alphaBR d p := by
  unfold alphaBR pCrit at *
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hd1_pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  have hp_pos : 0 < p := by linarith
  rw [sub_pos, div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 2) hp_pos]
  rw [lt_div_iff₀ hd1_pos] at hpc
  linarith

private lemma sDecay_add_one_add_alphaBR (d : ℕ) (p : ℝ) :
    sDecay d + 1 + alphaBR d p = (d : ℝ) / p := by
  unfold sDecay alphaBR
  ring

private lemma d_div_p_pos {d : ℕ} (hd : 3 ≤ d) {p : ℝ} (hp1 : 1 < p) :
    0 < (d : ℝ) / p := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hp_pos : 0 < p := by linarith
  exact div_pos hd_pos hp_pos

private lemma exp_one_le_four : Real.exp 1 ≤ 4 := by
  have h1 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
  have h2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    rw [Real.exp_neg] at h1
    have hpos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
    have hmul := mul_le_mul_of_nonneg_right h1 (le_of_lt hpos)
    rw [inv_mul_cancel₀ (ne_of_gt hpos)] at hmul
    linarith
  have h3 : Real.exp 1 = Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) := by
    rw [← Real.exp_add]
    norm_num
  rw [h3]
  nlinarith [Real.exp_pos (1 / 2 : ℝ)]

private lemma log_two_le_one : Real.log 2 ≤ 1 := by
  have h : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  calc Real.log 2 ≤ Real.log (Real.exp 1) := Real.log_le_log (by norm_num) h
    _ = 1 := Real.log_exp 1

private lemma log_exp_add_ge_one {r : ℝ} (hr : 0 ≤ r) :
    1 ≤ Real.log (Real.exp 1 + r) := by
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ ≤ Real.log (Real.exp 1 + r) := Real.log_le_log (Real.exp_pos 1) (by linarith)

private lemma log_exp_add_two_pow_ge (n : ℕ) :
    (Real.log 2 / 2) * ((n + 1 : ℕ) : ℝ) ≤ Real.log (Real.exp 1 + (2 : ℝ) ^ n) := by
  rcases n with _ | n
  · simp only [Nat.cast_zero, zero_add, Nat.cast_one, mul_one, pow_zero]
    have h1 : 1 ≤ Real.log (Real.exp 1 + 1) := log_exp_add_ge_one (by norm_num)
    linarith [log_two_le_one]
  · have hpos : (0 : ℝ) < (2 : ℝ) ^ (n + 1) := by positivity
    have hle : (2 : ℝ) ^ (n + 1) ≤ Real.exp 1 + (2 : ℝ) ^ (n + 1) := by
      linarith [Real.exp_pos 1]
    have hlog : ((n + 1 : ℕ) : ℝ) * Real.log 2 ≤ Real.log (Real.exp 1 + (2 : ℝ) ^ (n + 1)) := by
      calc ((n + 1 : ℕ) : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ (n + 1)) := (Real.log_pow 2 (n + 1)).symm
        _ ≤ Real.log (Real.exp 1 + (2 : ℝ) ^ (n + 1)) := Real.log_le_log hpos hle
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hnat : ((n + 1 + 1 : ℕ) : ℝ) ≤ 2 * ((n + 1 : ℕ) : ℝ) := by
      push_cast; linarith
    nlinarith

/-! ### 2. Smooth Cutoff Bump Function on `[1/2, 3/2]` -/

private def bumpReal : ContDiffBump (1 : ℝ) where
  rIn := 1 / 4
  rOut := 1 / 2
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

private def bumpPhi (ρ : ℝ) : ℂ := ((bumpReal ρ : ℝ) : ℂ)

private lemma bumpPhi_contDiff : ContDiff ℝ (∞ : WithTop ℕ∞) bumpPhi :=
  Complex.ofRealCLM.contDiff.comp bumpReal.contDiff

private lemma bumpPhi_eq_zero_of_not_mem {ρ : ℝ} (hρ : ρ ∉ Icc (1 / 2 : ℝ) (3 / 2 : ℝ)) :
    bumpPhi ρ = 0 := by
  have hdist : bumpReal.rOut ≤ dist ρ 1 := by
    rw [Real.dist_eq]
    change (1 / 2 : ℝ) ≤ |ρ - 1|
    by_contra h
    push_neg at h
    exact hρ ⟨by linarith [(abs_lt.mp h).1], by linarith [(abs_lt.mp h).2]⟩
  unfold bumpPhi
  rw [bumpReal.zero_of_le_dist hdist]
  simp

private lemma bumpPhi_tsupport_subset_Icc : tsupport bumpPhi ⊆ Icc (1 / 2 : ℝ) (3 / 2 : ℝ) := by
  refine closure_minimal ?_ isClosed_Icc
  intro ρ hρ
  by_contra hnot
  exact hρ (bumpPhi_eq_zero_of_not_mem hnot)

private lemma bumpPhi_hasCompactSupport : HasCompactSupport bumpPhi :=
  isCompact_Icc.of_isClosed_subset isClosed_closure bumpPhi_tsupport_subset_Icc

private lemma bumpPhi_tsupport_subset_Ioi : tsupport bumpPhi ⊆ Ioi (0 : ℝ) :=
  bumpPhi_tsupport_subset_Icc.trans fun _ hx => lt_of_lt_of_le (by norm_num) hx.1

private lemma bumpPhi_ne_zero : ∃ ρ : ℝ, bumpPhi ρ ≠ 0 := by
  refine ⟨1, ?_⟩
  unfold bumpPhi
  have h1 : bumpReal 1 = 1 :=
    bumpReal.one_of_mem_closedBall (Metric.mem_closedBall_self (le_of_lt bumpReal.rIn_pos))
  rw [h1]
  simp

/-! ### 3. Measurability and Uniform Boundedness of `dampedBochnerRiesz` -/

private lemma measurable_dampedBochnerRiesz (d : ℕ) (p b : ℝ) :
    Measurable (dampedBochnerRiesz d p b) := by
  set S : Set ℝ := {r : ℝ | 0 ≤ r ∧ r < 1}
  have hS : MeasurableSet S := measurableSet_Ici.inter measurableSet_Iio
  set g : ℝ → ℂ := fun r =>
    (((1 - r ^ 2) ^ alphaBR d p *
      (Real.log (Real.exp 1 / (1 - r ^ 2))) ^ (-b) : ℝ) : ℂ)
  have hcont : ContinuousOn g S := by
    refine Complex.continuous_ofReal.comp_continuousOn ?_
    refine ContinuousOn.mul ?_ ?_
    · refine ContinuousOn.rpow_const (continuous_const.sub (continuous_pow 2)).continuousOn ?_
      intro r hr
      left
      have : r ^ 2 < 1 := by nlinarith [hr.1, hr.2]
      linarith
    · refine ContinuousOn.rpow_const ?_ ?_
      · refine ContinuousOn.log ?_ ?_
        · refine ContinuousOn.div continuousOn_const
            (continuous_const.sub (continuous_pow 2)).continuousOn ?_
          intro r hr
          have : r ^ 2 < 1 := by nlinarith [hr.1, hr.2]
          linarith
        · intro r hr
          have h1 : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
          exact ne_of_gt (div_pos (Real.exp_pos 1) h1)
      · intro r hr
        left
        have h1 : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
        have h2 : 1 - r ^ 2 ≤ 1 := by nlinarith [hr.1, hr.2]
        have h3 : Real.exp 1 ≤ Real.exp 1 / (1 - r ^ 2) := by
          rw [le_div_iff₀ h1]
          nlinarith [Real.exp_pos 1]
        have h4 : 1 ≤ Real.log (Real.exp 1 / (1 - r ^ 2)) := by
          calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
            _ ≤ Real.log (Real.exp 1 / (1 - r ^ 2)) := Real.log_le_log (Real.exp_pos 1) h3
        linarith
  have hcont_r : Continuous (S.restrict g) :=
    continuousOn_iff_continuous_restrict.mp hcont
  refine measurable_of_isOpen fun U hU => ?_
  have hopen : IsOpen ((S.restrict g) ⁻¹' U) := hU.preimage hcont_r
  rw [isOpen_induced_iff] at hopen
  obtain ⟨V, hV_open, hV_eq⟩ := hopen
  have hmemV : ∀ r (hr : r ∈ S), g r ∈ U ↔ r ∈ V := by
    intro r hr
    change (⟨r, hr⟩ : S) ∈ (S.restrict g) ⁻¹' U ↔ (⟨r, hr⟩ : S) ∈ Subtype.val ⁻¹' V
    rw [hV_eq]
  by_cases h0 : (0 : ℂ) ∈ U
  · have hpre : dampedBochnerRiesz d p b ⁻¹' U = (S ∩ V) ∪ Sᶜ := by
      ext r
      simp only [mem_preimage, mem_union, mem_inter_iff, mem_compl_iff, dampedBochnerRiesz]
      by_cases hr : 0 ≤ r ∧ r < 1
      · rw [if_pos hr]
        have hrS : r ∈ S := hr
        simp only [hrS, true_and, not_true_eq_false, or_false]
        exact hmemV r hrS
      · rw [if_neg hr]
        exact iff_of_true h0 (Or.inr hr)
    rw [hpre]
    exact (hS.inter hV_open.measurableSet).union hS.compl
  · have hpre : dampedBochnerRiesz d p b ⁻¹' U = S ∩ V := by
      ext r
      simp only [mem_preimage, mem_inter_iff, dampedBochnerRiesz]
      by_cases hr : 0 ≤ r ∧ r < 1
      · rw [if_pos hr]
        have hrS : r ∈ S := hr
        simp only [hrS, true_and]
        exact hmemV r hrS
      · rw [if_neg hr]
        exact iff_of_false h0 (fun h => hr h.1)
    rw [hpre]
    exact hS.inter hV_open.measurableSet

private lemma bounded_dampedBochnerRiesz {d : ℕ} {p : ℝ} (hα : 0 < alphaBR d p) (b : ℝ) :
    ∃ M : ℝ, ∀ r : ℝ, ‖dampedBochnerRiesz d p b r‖ ≤ M := by
  set α := alphaBR d p
  by_cases hb : 0 ≤ b
  · refine ⟨1, fun r => ?_⟩
    unfold dampedBochnerRiesz
    split_ifs with hr
    · rw [Complex.norm_real, Real.norm_eq_abs]
      have hy_pos : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
      have hy_le : 1 - r ^ 2 ≤ 1 := by nlinarith [hr.1, hr.2]
      have hlog_ge : 1 ≤ Real.log (Real.exp 1 / (1 - r ^ 2)) := by
        have h3 : Real.exp 1 ≤ Real.exp 1 / (1 - r ^ 2) := by
          rw [le_div_iff₀ hy_pos]
          nlinarith [Real.exp_pos 1]
        calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
          _ ≤ Real.log (Real.exp 1 / (1 - r ^ 2)) := Real.log_le_log (Real.exp_pos 1) h3
      have h1 : 0 ≤ (1 - r ^ 2) ^ α := Real.rpow_nonneg (le_of_lt hy_pos) α
      have h2 : 0 ≤ (Real.log (Real.exp 1 / (1 - r ^ 2))) ^ (-b) :=
        Real.rpow_nonneg (by linarith) (-b)
      rw [abs_of_nonneg (mul_nonneg h1 h2)]
      have h3 : (1 - r ^ 2) ^ α ≤ 1 := Real.rpow_le_one (le_of_lt hy_pos) hy_le (le_of_lt hα)
      have h4 : (Real.log (Real.exp 1 / (1 - r ^ 2))) ^ (-b) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hlog_ge (by linarith)
      nlinarith
    · simp
  · push_neg at hb
    set k := -b
    have hk : 0 < k := by linarith
    set c := α / k
    have hc : 0 < c := div_pos hα hk
    set m := min 1 c
    have hm_pos : 0 < m := lt_min one_pos hc
    have hm_le1 : m ≤ 1 := min_le_left 1 c
    have hm_lec : m ≤ c := min_le_right 1 c
    refine ⟨(m⁻¹) ^ k, fun r => ?_⟩
    unfold dampedBochnerRiesz
    split_ifs with hr
    · rw [Complex.norm_real, Real.norm_eq_abs]
      set y := 1 - r ^ 2
      have hy_pos : 0 < y := by nlinarith [hr.1, hr.2]
      have hy_le : y ≤ 1 := by nlinarith [hr.1, hr.2]
      set z := -Real.log y
      have hz_nn : 0 ≤ z := by
        have : Real.log y ≤ 0 := Real.log_nonpos (le_of_lt hy_pos) hy_le
        linarith
      have hlog_eq : Real.log (Real.exp 1 / y) = 1 + z := by
        rw [Real.log_div (ne_of_gt (Real.exp_pos 1)) (ne_of_gt hy_pos), Real.log_exp]
        ring
      rw [hlog_eq]
      have hprod_nn : 0 ≤ y ^ α * (1 + z) ^ k :=
        mul_nonneg (Real.rpow_nonneg (le_of_lt hy_pos) α) (Real.rpow_nonneg (by linarith) k)
      change |y ^ α * (1 + z) ^ k| ≤ (m⁻¹) ^ k
      rw [abs_of_nonneg hprod_nn]
      have hlin : m * (1 + z) ≤ Real.exp (c * z) := by
        calc m * (1 + z) = m + m * z := by ring
          _ ≤ 1 + c * z := by nlinarith
          _ ≤ Real.exp (c * z) := by linarith [Real.add_one_le_exp (c * z)]
      have h1z : 1 + z ≤ m⁻¹ * Real.exp (c * z) := by
        have hmul := mul_le_mul_of_nonneg_left hlin (inv_nonneg.mpr (le_of_lt hm_pos))
        rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hm_pos), one_mul] at hmul
        exact hmul
      have hpow : (1 + z) ^ k ≤ (m⁻¹) ^ k * Real.exp (α * z) := by
        calc (1 + z) ^ k ≤ (m⁻¹ * Real.exp (c * z)) ^ k :=
              Real.rpow_le_rpow (by linarith) h1z (le_of_lt hk)
          _ = (m⁻¹) ^ k * (Real.exp (c * z)) ^ k :=
              Real.mul_rpow (inv_nonneg.mpr (le_of_lt hm_pos)) (le_of_lt (Real.exp_pos _))
          _ = (m⁻¹) ^ k * Real.exp (α * z) := by
              congr 1
              rw [← Real.exp_mul]
              congr 1
              have hck : c * k = α := div_mul_cancel₀ α (ne_of_gt hk)
              rw [← hck]; ring
      have hy_pow : y ^ α = Real.exp (-(α * z)) := by
        have hy_eq : y = Real.exp (-z) := by
          simp only [z, neg_neg, Real.exp_log hy_pos]
        conv_lhs => rw [hy_eq]
        rw [← Real.exp_mul]
        congr 1; ring
      calc y ^ α * (1 + z) ^ k
          ≤ Real.exp (-(α * z)) * ((m⁻¹) ^ k * Real.exp (α * z)) := by
            rw [hy_pow]
            exact mul_le_mul_of_nonneg_left hpow (le_of_lt (Real.exp_pos _))
        _ = (m⁻¹) ^ k * (Real.exp (-(α * z)) * Real.exp (α * z)) := by ring
        _ = (m⁻¹) ^ k := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    · simp only [norm_zero]
      exact Real.rpow_nonneg (inv_nonneg.mpr (le_of_lt hm_pos)) k

/-! ### 4. Weighted Measure `μ_w` and Lorentz Norm Monotonicity -/

private def muW (d : ℕ) : Measure ℝ :=
  volume.withDensity (fun u : ℝ => ENNReal.ofReal ((1 + |u|) ^ ((d : ℝ) - 1)))

private lemma muW_Icc_le {d : ℕ} (hd : 3 ≤ d) {R : ℝ} (hR : 0 ≤ R) :
    muW d (Icc (-R) R) ≤ ENNReal.ofReal (2 * (1 + R) ^ (d : ℝ)) := by
  unfold muW
  rw [withDensity_apply _ measurableSet_Icc]
  have h1 : ∀ u ∈ Icc (-R) R,
      ENNReal.ofReal ((1 + |u|) ^ ((d : ℝ) - 1)) ≤ ENNReal.ofReal ((1 + R) ^ ((d : ℝ) - 1)) := by
    intro u hu
    apply ENNReal.ofReal_le_ofReal
    have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    apply Real.rpow_le_rpow (by positivity) _ (by linarith)
    have : |u| ≤ R := abs_le.mpr hu
    linarith
  calc ∫⁻ u in Icc (-R) R, ENNReal.ofReal ((1 + |u|) ^ ((d : ℝ) - 1))
      ≤ ∫⁻ _ in Icc (-R) R, ENNReal.ofReal ((1 + R) ^ ((d : ℝ) - 1)) := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
        exact h1 u hu
    _ = ENNReal.ofReal ((1 + R) ^ ((d : ℝ) - 1)) * volume (Icc (-R) R) := by
        rw [setLIntegral_const]
    _ = ENNReal.ofReal ((1 + R) ^ ((d : ℝ) - 1)) * ENNReal.ofReal (R - (-R)) := by
        rw [Real.volume_Icc]
    _ = ENNReal.ofReal ((1 + R) ^ ((d : ℝ) - 1) * (2 * R)) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring
    _ ≤ ENNReal.ofReal (2 * (1 + R) ^ (d : ℝ)) := by
        apply ENNReal.ofReal_le_ofReal
        have hpos : 0 < 1 + R := by linarith
        have hrpow : (1 + R) ^ (d : ℝ) = (1 + R) ^ ((d : ℝ) - 1) * (1 + R) := by
          rw [← Real.rpow_add_one (ne_of_gt hpos)]
          congr 1; ring
        rw [hrpow]
        have hnn : 0 ≤ (1 + R) ^ ((d : ℝ) - 1) := by positivity
        nlinarith

private lemma muW_Icc_pos_ge {d : ℕ} (hd : 3 ≤ d) {R : ℝ} (hR : 0 < R) :
    ENNReal.ofReal (R ^ (d : ℝ)) ≤ muW d (Icc R (2 * R)) := by
  unfold muW
  rw [withDensity_apply _ measurableSet_Icc]
  have h1 : ∀ u ∈ Icc R (2 * R),
      ENNReal.ofReal (R ^ ((d : ℝ) - 1)) ≤ ENNReal.ofReal ((1 + |u|) ^ ((d : ℝ) - 1)) := by
    intro u hu
    apply ENNReal.ofReal_le_ofReal
    have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    apply Real.rpow_le_rpow (le_of_lt hR) _ (by linarith)
    have hu0 : 0 ≤ u := by linarith [hu.1]
    rw [abs_of_nonneg hu0]
    linarith [hu.1]
  calc ENNReal.ofReal (R ^ (d : ℝ))
      = ENNReal.ofReal (R ^ ((d : ℝ) - 1) * (2 * R - R)) := by
        congr 1
        have : R ^ (d : ℝ) = R ^ ((d : ℝ) - 1) * R := by
          rw [← Real.rpow_add_one (ne_of_gt hR)]; congr 1; ring
        linarith
    _ = ENNReal.ofReal (R ^ ((d : ℝ) - 1)) * ENNReal.ofReal (2 * R - R) := by
        rw [ENNReal.ofReal_mul (by positivity)]
    _ = ENNReal.ofReal (R ^ ((d : ℝ) - 1)) * volume (Icc R (2 * R)) := by
        rw [Real.volume_Icc]
    _ = ∫⁻ _ in Icc R (2 * R), ENNReal.ofReal (R ^ ((d : ℝ) - 1)) := by
        rw [setLIntegral_const]
    _ ≤ ∫⁻ u in Icc R (2 * R), ENNReal.ofReal ((1 + |u|) ^ ((d : ℝ) - 1)) := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
        exact h1 u hu

private lemma lintegral_Ioi_comp_mul_left {c : ℝ} (hc : 0 < c) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x in Ioi (0 : ℝ), f (c * x) = ENNReal.ofReal c⁻¹ * ∫⁻ x in Ioi (0 : ℝ), f x := by
  have hind : ∀ x : ℝ,
      (Ioi (0 : ℝ)).indicator (fun y => f (c * y)) x = (Ioi (0 : ℝ)).indicator f (c * x) := by
    intro x
    by_cases hx : x ∈ Ioi (0 : ℝ)
    · have hcx : c * x ∈ Ioi (0 : ℝ) := mul_pos hc hx
      rw [Set.indicator_of_mem hx, Set.indicator_of_mem hcx]
    · have hcx : c * x ∉ Ioi (0 : ℝ) := fun h => hx (pos_of_mul_pos_right h (le_of_lt hc))
      rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hcx]
  have hh : Measurable ((Ioi (0 : ℝ)).indicator f) := hf.indicator measurableSet_Ioi
  calc ∫⁻ x in Ioi (0 : ℝ), f (c * x)
      = ∫⁻ x, (Ioi (0 : ℝ)).indicator (fun y => f (c * y)) x :=
        (lintegral_indicator measurableSet_Ioi _).symm
    _ = ∫⁻ x, (Ioi (0 : ℝ)).indicator f (c * x) := by
        congr 1; ext x; exact hind x
    _ = ∫⁻ y, (Ioi (0 : ℝ)).indicator f y ∂(Measure.map (c * ·) volume) :=
        (lintegral_map hh (measurable_const_mul c)).symm
    _ = ∫⁻ y, (Ioi (0 : ℝ)).indicator f y ∂(ENNReal.ofReal |c⁻¹| • volume) := by
        rw [Real.map_volume_mul_left (ne_of_gt hc)]
    _ = ENNReal.ofReal c⁻¹ * ∫⁻ y, (Ioi (0 : ℝ)).indicator f y := by
        rw [abs_of_pos (inv_pos.mpr hc), lintegral_smul_measure, smul_eq_mul]
    _ = ENNReal.ofReal c⁻¹ * ∫⁻ x in Ioi (0 : ℝ), f x := by
        rw [lintegral_indicator measurableSet_Ioi]

private lemma eLorentzNorm_le_mul_of_norm_le
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {F G : α → ℂ} {p C : ℝ} {q : ℝ≥0∞}
    (hp : 0 < p) (hq : q ≠ 0) (hC : 0 < C)
    (hFG : ∀ x : α, ‖F x‖ ≤ C * ‖G x‖) :
    eLorentzNorm F p q μ ≤ ENNReal.ofReal C * eLorentzNorm G p q μ := by
  unfold eLorentzNorm
  simp only [not_le.mpr hp, hq, or_self, ↓reduceIte]
  by_cases hqtop : q = ⊤
  · simp only [hqtop, ↓reduceIte]
    refine iSup₂_le fun t ht => ?_
    set u := t / C
    have hu : u ∈ Ioi (0 : ℝ) := div_pos ht hC
    have hsub : {x : α | t < ‖F x‖} ⊆ {x : α | u < ‖G x‖} := by
      intro x hx
      rw [mem_setOf_eq] at hx ⊢
      show t / C < ‖G x‖
      rw [div_lt_iff₀ hC]
      have := hFG x
      linarith
    have ht_eq : ENNReal.ofReal t = ENNReal.ofReal C * ENNReal.ofReal u := by
      rw [← ENNReal.ofReal_mul (le_of_lt hC)]
      congr 1
      exact (mul_div_cancel₀ t (ne_of_gt hC)).symm
    calc ENNReal.ofReal t * (μ {x : α | t < ‖F x‖}) ^ (1 / p)
        ≤ ENNReal.ofReal C * (ENNReal.ofReal u * (μ {x : α | u < ‖G x‖}) ^ (1 / p)) := by
          rw [ht_eq, mul_assoc]
          exact mul_le_mul' le_rfl
            (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow (measure_mono hsub) (by positivity : (0 : ℝ) ≤ 1 / p)))
      _ ≤ ENNReal.ofReal C * ⨆ v ∈ Ioi (0 : ℝ), ENNReal.ofReal v * (μ {x : α | v < ‖G x‖}) ^ (1 / p) :=
          mul_le_mul' le_rfl (le_iSup₂ (f := fun v (_ : v ∈ Ioi (0 : ℝ)) =>
            ENNReal.ofReal v * (μ {x : α | v < ‖G x‖}) ^ (1 / p)) u hu)
  · simp only [hqtop, ↓reduceIte]
    have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq hqtop
    set g : ℝ → ℝ≥0∞ := fun u =>
      (ENNReal.ofReal u * (μ {x : α | u < ‖G x‖}) ^ (1 / p)) ^ q.toReal * (ENNReal.ofReal u)⁻¹
    have hpoint : ∀ t ∈ Ioi (0 : ℝ),
        (ENNReal.ofReal t * (μ {x : α | t < ‖F x‖}) ^ (1 / p)) ^ q.toReal * (ENNReal.ofReal t)⁻¹ ≤
          (ENNReal.ofReal C ^ q.toReal * (ENNReal.ofReal C)⁻¹) * g (C⁻¹ * t) := by
      intro t ht
      have hsub : {x : α | t < ‖F x‖} ⊆ {x : α | C⁻¹ * t < ‖G x‖} := by
        intro x hx
        show C⁻¹ * t < ‖G x‖
        have h1 : t < C * ‖G x‖ := lt_of_lt_of_le hx (hFG x)
        have h2 := mul_lt_mul_of_pos_left h1 (inv_pos.mpr hC)
        rwa [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hC), one_mul] at h2
      have ht_eq : ENNReal.ofReal t = ENNReal.ofReal C * ENNReal.ofReal (C⁻¹ * t) := by
        rw [← ENNReal.ofReal_mul (le_of_lt hC)]
        congr 1
        rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hC), one_mul]
      have ht_inv : (ENNReal.ofReal t)⁻¹ = (ENNReal.ofReal C)⁻¹ * (ENNReal.ofReal (C⁻¹ * t))⁻¹ := by
        rw [ht_eq, ENNReal.mul_inv (Or.inl (ENNReal.ofReal_pos.mpr hC).ne') (Or.inl ENNReal.ofReal_ne_top)]
      calc (ENNReal.ofReal t * (μ {x : α | t < ‖F x‖}) ^ (1 / p)) ^ q.toReal * (ENNReal.ofReal t)⁻¹
          ≤ (ENNReal.ofReal t * (μ {x : α | C⁻¹ * t < ‖G x‖}) ^ (1 / p)) ^ q.toReal * (ENNReal.ofReal t)⁻¹ := by
            gcongr
        _ = (ENNReal.ofReal C * (ENNReal.ofReal (C⁻¹ * t) * (μ {x : α | C⁻¹ * t < ‖G x‖}) ^ (1 / p))) ^ q.toReal *
              ((ENNReal.ofReal C)⁻¹ * (ENNReal.ofReal (C⁻¹ * t))⁻¹) := by
            rw [ht_eq, mul_assoc, ← ht_eq, ht_inv]
        _ = (ENNReal.ofReal C ^ q.toReal *
              (ENNReal.ofReal (C⁻¹ * t) * (μ {x : α | C⁻¹ * t < ‖G x‖}) ^ (1 / p)) ^ q.toReal) *
              ((ENNReal.ofReal C)⁻¹ * (ENNReal.ofReal (C⁻¹ * t))⁻¹) := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ (le_of_lt hq_pos)]
        _ = (ENNReal.ofReal C ^ q.toReal * (ENNReal.ofReal C)⁻¹) * g (C⁻¹ * t) := by
            simp only [g]; ring
    have hconst_ne_top : ENNReal.ofReal C ^ q.toReal * (ENNReal.ofReal C)⁻¹ ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (le_of_lt hq_pos) ENNReal.ofReal_ne_top)
        (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hC).ne')
    have hg_meas : Measurable g := by
      have h_ofReal : Measurable ENNReal.ofReal :=
        Monotone.measurable fun _ _ h => ENNReal.ofReal_le_ofReal h
      have h_tail : Measurable (fun u : ℝ => μ {x : α | u < ‖G x‖}) :=
        Antitone.measurable fun _ _ h => measure_mono fun _ hx => lt_of_le_of_lt h hx
      have h_rpow1 : Measurable (fun x : ℝ≥0∞ => x ^ (1 / p)) :=
        Monotone.measurable fun _ _ h => ENNReal.rpow_le_rpow h (by positivity)
      have h_rpowq : Measurable (fun x : ℝ≥0∞ => x ^ q.toReal) :=
        Monotone.measurable fun _ _ h => ENNReal.rpow_le_rpow h (le_of_lt hq_pos)
      have h_inv : Measurable (fun u : ℝ => (ENNReal.ofReal u)⁻¹) :=
        Antitone.measurable fun _ _ h => ENNReal.inv_le_inv.mpr (ENNReal.ofReal_le_ofReal h)
      exact (h_rpowq.comp (h_ofReal.mul (h_rpow1.comp h_tail))).mul h_inv
    have hint : ∫⁻ t in Ioi (0 : ℝ),
          (ENNReal.ofReal t * (μ {x : α | t < ‖F x‖}) ^ (1 / p)) ^ q.toReal * (ENNReal.ofReal t)⁻¹ ≤
        ENNReal.ofReal C ^ q.toReal * ∫⁻ u in Ioi (0 : ℝ), g u := by
      calc ∫⁻ t in Ioi (0 : ℝ),
            (ENNReal.ofReal t * (μ {x : α | t < ‖F x‖}) ^ (1 / p)) ^ q.toReal * (ENNReal.ofReal t)⁻¹
          ≤ ∫⁻ t in Ioi (0 : ℝ), (ENNReal.ofReal C ^ q.toReal * (ENNReal.ofReal C)⁻¹) * g (C⁻¹ * t) := by
            refine lintegral_mono_ae ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
            exact hpoint t ht
        _ = (ENNReal.ofReal C ^ q.toReal * (ENNReal.ofReal C)⁻¹) *
              ∫⁻ t in Ioi (0 : ℝ), g (C⁻¹ * t) :=
            lintegral_const_mul' _ _ hconst_ne_top
        _ = (ENNReal.ofReal C ^ q.toReal * (ENNReal.ofReal C)⁻¹) *
              (ENNReal.ofReal C * ∫⁻ u in Ioi (0 : ℝ), g u) := by
            rw [lintegral_Ioi_comp_mul_left (inv_pos.mpr hC) hg_meas, inv_inv]
        _ = ENNReal.ofReal C ^ q.toReal * ((ENNReal.ofReal C)⁻¹ * ENNReal.ofReal C) *
              ∫⁻ u in Ioi (0 : ℝ), g u := by ring
        _ = ENNReal.ofReal C ^ q.toReal * ∫⁻ u in Ioi (0 : ℝ), g u := by
            rw [ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hC).ne' ENNReal.ofReal_ne_top, mul_one]
    calc (∫⁻ t in Ioi (0 : ℝ),
            (ENNReal.ofReal t * (μ {x : α | t < ‖F x‖}) ^ (1 / p)) ^ q.toReal * (ENNReal.ofReal t)⁻¹) ^ (1 / q.toReal)
        ≤ (ENNReal.ofReal C ^ q.toReal * ∫⁻ u in Ioi (0 : ℝ), g u) ^ (1 / q.toReal) :=
          ENNReal.rpow_le_rpow hint (by positivity)
      _ = (ENNReal.ofReal C ^ q.toReal) ^ (1 / q.toReal) * (∫⁻ u in Ioi (0 : ℝ), g u) ^ (1 / q.toReal) :=
          ENNReal.mul_rpow_of_nonneg _ _ (by positivity)
      _ = ENNReal.ofReal C * (∫⁻ u in Ioi (0 : ℝ), g u) ^ (1 / q.toReal) := by
          rw [← ENNReal.rpow_mul, mul_one_div_cancel (ne_of_gt hq_pos), ENNReal.rpow_one]

/-! ### 5. Lorentz Norm Characterization of the Model Decay Profile `G` -/

private def modelGReal (d : ℕ) (p b r : ℝ) : ℝ :=
  (1 + r) ^ (-(d : ℝ) / p) * (Real.log (Real.exp 1 + r)) ^ (-b)

private def modelG (d : ℕ) (p b s : ℝ) : ℂ :=
  ((modelGReal d p b |s| : ℝ) : ℂ)

private def modelGTail (d : ℕ) (p b S₀ s : ℝ) : ℂ :=
  if S₀ ≤ |s| then modelG d p b s else 0

private lemma modelGReal_pos (d : ℕ) (p b : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    0 < modelGReal d p b r := by
  unfold modelGReal
  have h1 : 0 < 1 + r := by linarith
  have h2 : 0 < Real.log (Real.exp 1 + r) := lt_of_lt_of_le one_pos (log_exp_add_ge_one hr)
  exact mul_pos (Real.rpow_pos_of_pos h1 _) (Real.rpow_pos_of_pos h2 _)

private lemma norm_modelG (d : ℕ) (p b s : ℝ) :
    ‖modelG d p b s‖ = modelGReal d p b |s| := by
  unfold modelG
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (modelGReal_pos d p b (abs_nonneg s))]

private lemma modelGReal_le_one {d : ℕ} (hd : 3 ≤ d) {p : ℝ} (hp1 : 1 < p)
    {b : ℝ} (hb : 0 ≤ b) {r : ℝ} (hr : 0 ≤ r) :
    modelGReal d p b r ≤ 1 := by
  unfold modelGReal
  have ha : 0 < (d : ℝ) / p := d_div_p_pos hd hp1
  have h1 : (1 + r) ^ (-(d : ℝ) / p) ≤ 1 := by
    rw [neg_div]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
  have h2 : (Real.log (Real.exp 1 + r)) ^ (-b) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (log_exp_add_ge_one hr) (by linarith)
  have h1_nn : 0 ≤ (1 + r) ^ (-(d : ℝ) / p) := Real.rpow_nonneg (by linarith) _
  have h2_nn : 0 ≤ (Real.log (Real.exp 1 + r)) ^ (-b) :=
    Real.rpow_nonneg (le_trans zero_le_one (log_exp_add_ge_one hr)) _
  nlinarith

private lemma modelGReal_antitone {d : ℕ} (hd : 3 ≤ d) {p : ℝ} (hp1 : 1 < p)
    {b : ℝ} (hb : 0 ≤ b) {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (h12 : r₁ ≤ r₂) :
    modelGReal d p b r₂ ≤ modelGReal d p b r₁ := by
  unfold modelGReal
  have ha : 0 < (d : ℝ) / p := d_div_p_pos hd hp1
  have h1 : (1 + r₂) ^ (-(d : ℝ) / p) ≤ (1 + r₁) ^ (-(d : ℝ) / p) := by
    rw [neg_div]
    exact Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by linarith)
  have hlog1 : 0 < Real.log (Real.exp 1 + r₁) :=
    lt_of_lt_of_le one_pos (log_exp_add_ge_one hr₁)
  have hlog_le : Real.log (Real.exp 1 + r₁) ≤ Real.log (Real.exp 1 + r₂) :=
    Real.log_le_log (by linarith [Real.exp_pos 1]) (by linarith)
  have h2 : (Real.log (Real.exp 1 + r₂)) ^ (-b) ≤ (Real.log (Real.exp 1 + r₁)) ^ (-b) :=
    Real.rpow_le_rpow_of_nonpos hlog1 hlog_le (by linarith)
  exact mul_le_mul h1 h2 (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg (by linarith) _)

private lemma exists_modelGReal_two_pow_le {d : ℕ} (hd : 3 ≤ d) {p : ℝ} (hp1 : 1 < p)
    {b : ℝ} (hb : 0 ≤ b) {t : ℝ} (ht : 0 < t) :
    ∃ n : ℕ, modelGReal d p b ((2 : ℝ) ^ n) ≤ t := by
  set a := (d : ℝ) / p
  have ha : 0 < a := d_div_p_pos hd hp1
  obtain ⟨n, hn⟩ := exists_nat_gt (t ^ (-1 / a))
  refine ⟨n, ?_⟩
  have h2n : (n : ℝ) ≤ (2 : ℝ) ^ n := by
    exact_mod_cast le_of_lt (Nat.lt_two_pow_self (n := n))
  have hgt : t ^ (-1 / a) < 1 + (2 : ℝ) ^ n := by linarith
  have h1 : (1 + (2 : ℝ) ^ n) ^ (-a) ≤ t := by
    have hle := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos ht _) (le_of_lt hgt) (by linarith : -a ≤ 0)
    rw [← Real.rpow_mul (le_of_lt ht)] at hle
    have hexp : (-1 / a) * (-a) = 1 := by field_simp [ne_of_gt ha]
    rw [hexp, Real.rpow_one] at hle
    exact hle
  have h2 : (Real.log (Real.exp 1 + (2 : ℝ) ^ n)) ^ (-b) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (log_exp_add_ge_one (by positivity)) (by linarith)
  unfold modelGReal
  rw [neg_div]
  have h1_nn : 0 ≤ (1 + (2 : ℝ) ^ n) ^ (-a) := by positivity
  have h2_nn : 0 ≤ (Real.log (Real.exp 1 + (2 : ℝ) ^ n)) ^ (-b) :=
    Real.rpow_nonneg (le_trans zero_le_one (log_exp_add_ge_one (by positivity))) _
  nlinarith

private lemma modelGReal_two_pow_ratio_le {d : ℕ} (hd : 3 ≤ d) {p : ℝ} (hp1 : 1 < p)
    {b : ℝ} (hb : 0 ≤ b) (n : ℕ) :
    modelGReal d p b ((2 : ℝ) ^ n) / modelGReal d p b ((2 : ℝ) ^ (n + 1)) ≤
      (2 : ℝ) ^ ((d : ℝ) / p) * (2 : ℝ) ^ b := by
  set a := (d : ℝ) / p
  have ha : 0 < a := d_div_p_pos hd hp1
  have h1 : 0 < 1 + (2 : ℝ) ^ n := by positivity
  have h2 : 0 < 1 + (2 : ℝ) ^ (n + 1) := by positivity
  have hL1 : 1 ≤ Real.log (Real.exp 1 + (2 : ℝ) ^ n) := log_exp_add_ge_one (by positivity)
  have hL2 : 1 ≤ Real.log (Real.exp 1 + (2 : ℝ) ^ (n + 1)) := log_exp_add_ge_one (by positivity)
  have hpow_ratio :
      (1 + (2 : ℝ) ^ n) ^ (-a) / (1 + (2 : ℝ) ^ (n + 1)) ^ (-a) ≤ (2 : ℝ) ^ a := by
    rw [Real.rpow_neg (le_of_lt h1), Real.rpow_neg (le_of_lt h2), div_eq_mul_inv, inv_inv,
      mul_comm, ← div_eq_mul_inv, ← Real.div_rpow (le_of_lt h2) (le_of_lt h1)]
    refine Real.rpow_le_rpow (div_nonneg (le_of_lt h2) (le_of_lt h1)) ?_ (le_of_lt ha)
    rw [div_le_iff₀ h1, pow_succ]
    linarith
  have hlog_sq : Real.exp 1 + (2 : ℝ) ^ (n + 1) ≤ (Real.exp 1 + (2 : ℝ) ^ n) ^ 2 := by
    have he : 1 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h2n : (0 : ℝ) ≤ (2 : ℝ) ^ n := by positivity
    rw [pow_succ]
    nlinarith
  have hlog_le : Real.log (Real.exp 1 + (2 : ℝ) ^ (n + 1)) ≤
      2 * Real.log (Real.exp 1 + (2 : ℝ) ^ n) := by
    calc Real.log (Real.exp 1 + (2 : ℝ) ^ (n + 1))
        ≤ Real.log ((Real.exp 1 + (2 : ℝ) ^ n) ^ 2) :=
          Real.log_le_log (by linarith [Real.exp_pos 1, pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (n + 1)]) hlog_sq
      _ = 2 * Real.log (Real.exp 1 + (2 : ℝ) ^ n) := by
          rw [Real.log_pow]; norm_num
  have hlog_ratio :
      (Real.log (Real.exp 1 + (2 : ℝ) ^ n)) ^ (-b) /
        (Real.log (Real.exp 1 + (2 : ℝ) ^ (n + 1))) ^ (-b) ≤ (2 : ℝ) ^ b := by
    rw [Real.rpow_neg (by linarith), Real.rpow_neg (by linarith), div_eq_mul_inv, inv_inv,
      mul_comm, ← div_eq_mul_inv, ← Real.div_rpow (by linarith) (by linarith)]
    refine Real.rpow_le_rpow (div_nonneg (by linarith) (by linarith)) ?_ hb
    rw [div_le_iff₀ (by linarith)]
    linarith
  unfold modelGReal
  rw [neg_div, mul_div_mul_comm]
  exact mul_le_mul hpow_ratio hlog_ratio (div_nonneg (by positivity) (by positivity)) (by positivity)

private lemma eLorentzNorm_modelG_shell_bound
    {d : ℕ} (hd : 3 ≤ d) {p : ℝ} (hp1 : 1 < p) {b : ℝ} (hb : 0 ≤ b)
    (n : ℕ) {t : ℝ}
    (ht_lo : modelGReal d p b ((2 : ℝ) ^ (n + 1)) ≤ t)
    (ht_hi : t ≤ modelGReal d p b ((2 : ℝ) ^ n)) :
    ENNReal.ofReal t * (muW d {u : ℝ | t < ‖modelG d p b u‖}) ^ (1 / p) ≤
      ENNReal.ofReal ((2 * (3 : ℝ) ^ (d : ℝ)) ^ (1 / p) *
        (Real.log (Real.exp 1 + (2 : ℝ) ^ n)) ^ (-b)) := by
  have hp_pos : 0 < p := by linarith
  have hsub : {u : ℝ | t < ‖modelG d p b u‖} ⊆ Icc (-((2 : ℝ) ^ (n + 1))) ((2 : ℝ) ^ (n + 1)) := by
    intro u hu
    rw [mem_setOf_eq, norm_modelG] at hu
    apply abs_le.mp
    by_contra hgt
    push_neg at hgt
    have hanti := modelGReal_antitone hd hp1 hb (by positivity) (le_of_lt hgt)
    linarith
  have hmu : muW d {u : ℝ | t < ‖modelG d p b u‖} ≤
      ENNReal.ofReal (2 * (3 : ℝ) ^ (d : ℝ) * ((2 : ℝ) ^ n) ^ (d : ℝ)) := by
    calc muW d {u : ℝ | t < ‖modelG d p b u‖}
        ≤ muW d (Icc (-((2 : ℝ) ^ (n + 1))) ((2 : ℝ) ^ (n + 1))) := measure_mono hsub
      _ ≤ ENNReal.ofReal (2 * (1 + (2 : ℝ) ^ (n + 1)) ^ (d : ℝ)) := muW_Icc_le hd (by positivity)
      _ ≤ ENNReal.ofReal (2 * (3 : ℝ) ^ (d : ℝ) * ((2 : ℝ) ^ n) ^ (d : ℝ)) := by
          apply ENNReal.ofReal_le_ofReal
          have h3 : 1 + (2 : ℝ) ^ (n + 1) ≤ 3 * (2 : ℝ) ^ n := by
            have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
            rw [pow_succ]; linarith
          have hpow : (1 + (2 : ℝ) ^ (n + 1)) ^ (d : ℝ) ≤ (3 * (2 : ℝ) ^ n) ^ (d : ℝ) :=
            Real.rpow_le_rpow (by positivity) h3 (by positivity)
          rw [Real.mul_rpow (by norm_num) (by positivity)] at hpow
          linarith
  have hmu_p : (muW d {u : ℝ | t < ‖modelG d p b u‖}) ^ (1 / p) ≤
      ENNReal.ofReal ((2 * (3 : ℝ) ^ (d : ℝ)) ^ (1 / p) * ((2 : ℝ) ^ n) ^ ((d : ℝ) / p)) := by
    calc (muW d {u : ℝ | t < ‖modelG d p b u‖}) ^ (1 / p)
        ≤ (ENNReal.ofReal (2 * (3 : ℝ) ^ (d : ℝ) * ((2 : ℝ) ^ n) ^ (d : ℝ))) ^ (1 / p) :=
          ENNReal.rpow_le_rpow hmu (by positivity)
      _ = ENNReal.ofReal ((2 * (3 : ℝ) ^ (d : ℝ) * ((2 : ℝ) ^ n) ^ (d : ℝ)) ^ (1 / p)) :=
          ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)
      _ = ENNReal.ofReal ((2 * (3 : ℝ) ^ (d : ℝ)) ^ (1 / p) * ((2 : ℝ) ^ n) ^ ((d : ℝ) / p)) := by
          congr 1
          rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity)]
          congr 2; ring
  have ht_pos : 0 < t := lt_of_lt_of_le (modelGReal_pos d p b (by positivity)) ht_lo
  calc ENNReal.ofReal t * (muW d {u : ℝ | t < ‖modelG d p b u‖}) ^ (1 / p)
      ≤ ENNReal.ofReal (modelGReal d p b ((2 : ℝ) ^ n)) *
          ENNReal.ofReal ((2 * (3 : ℝ) ^ (d : ℝ)) ^ (1 / p) * ((2 : ℝ) ^ n) ^ ((d : ℝ) / p)) :=
        mul_le_mul' (ENNReal.ofReal_le_ofReal ht_hi) hmu_p
    _ = ENNReal.ofReal (modelGReal d p b ((2 : ℝ) ^ n) *
          ((2 * (3 : ℝ) ^ (d : ℝ)) ^ (1 / p) * ((2 : ℝ) ^ n) ^ ((d : ℝ) / p))) :=
        (ENNReal.ofReal_mul (le_of_lt (modelGReal_pos d p b (by positivity)))).symm
    _ ≤ ENNReal.ofReal ((2 * (3 : ℝ) ^ (d : ℝ)) ^ (1 / p) *
          (Real.log (Real.exp 1 + (2 : ℝ) ^ n)) ^ (-b)) := by
        apply ENNReal.ofReal_le_ofReal
        unfold modelGReal
        have ha : 0 < (d : ℝ) / p := d_div_p_pos hd hp1
        have hcancel : (1 + (2 : ℝ) ^ n) ^ (-(d : ℝ) / p) * ((2 : ℝ) ^ n) ^ ((d : ℝ) / p) ≤ 1 := by
          have h1 : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
          have h2 : (2 : ℝ) ^ n ≤ 1 + (2 : ℝ) ^ n := by linarith
          have hle := Real.rpow_le_rpow_of_nonpos h1 h2 (by rw [neg_div]; linarith : -(d : ℝ) / p ≤ 0)
          calc (1 + (2 : ℝ) ^ n) ^ (-(d : ℝ) / p) * ((2 : ℝ) ^ n) ^ ((d : ℝ) / p)
              ≤ ((2 : ℝ) ^ n) ^ (-(d : ℝ) / p) * ((2 : ℝ) ^ n) ^ ((d : ℝ) / p) :=
                mul_le_mul_of_nonneg_right hle (by positivity)
            _ = ((2 : ℝ) ^ n) ^ (-(d : ℝ) / p + (d : ℝ) / p) := (Real.rpow_add h1 _ _).symm
            _ = 1 := by rw [neg_div, neg_add_cancel, Real.rpow_zero]
        have hnn : 0 ≤ (2 * (3 : ℝ) ^ (d : ℝ)) ^ (1 / p) *
            (Real.log (Real.exp 1 + (2 : ℝ) ^ n)) ^ (-b) :=
          mul_nonneg (by positivity) (Real.rpow_nonneg (le_trans zero_le_one (log_exp_add_ge_one (by positivity))) _)
        calc (1 + (2 : ℝ) ^ n) ^ (-(d : ℝ) / p) * (Real.log (Real.exp 1 + (2 : ℝ) ^ n)) ^ (-b) *
              ((2 * (3 : ℝ) ^ (d : ℝ)) ^ (1 / p) * ((2 : ℝ) ^ n) ^ ((d : ℝ) / p))
            = ((1 + (2 : ℝ) ^ n) ^ (-(d : ℝ) / p) * ((2 : ℝ) ^ n) ^ ((d : ℝ) / p)) *
              ((2 * (3 : ℝ) ^ (d : ℝ)) ^ (1 / p) * (Real.log (Real.exp 1 + (2 : ℝ) ^ n)) ^ (-b)) := by ring
          _ ≤ 1 * ((2 * (3 : ℝ) ^ (d : ℝ)) ^ (1 / p) * (Real.log (Real.exp 1 + (2 : ℝ) ^ n)) ^ (-b)) :=
              mul_le_mul_of_nonneg_right hcancel hnn
          _ = _ := one_mul _

private lemma eLorentzNorm_modelG_top_lt_top
    {d : ℕ} (hd : 3 ≤ d) {p : ℝ} (hp1 : 1 < p) {b : ℝ} (hb : 0 ≤ b) :
    eLorentzNorm (modelG d p b) p ⊤ (muW d) < ⊤ := by
  have hp_pos : 0 < p := by linarith
  unfold eLorentzNorm
  simp only [not_le.mpr hp_pos, ENNReal.top_ne_zero, or_self, ↓reduceIte]
  set C := (2 * (3 : ℝ) ^ (d : ℝ)) ^ (1 / p)
  have hle : ⨆ t ∈ Ioi (0 : ℝ),
      ENNReal.ofReal t * (muW d {u : ℝ | t < ‖modelG d p b u‖}) ^ (1 / p) ≤ ENNReal.ofReal C := by
    refine iSup₂_le fun t ht => ?_
    by_cases ht1 : 1 ≤ t
    · have hempty : {u : ℝ | t < ‖modelG d p b u‖} = ∅ := by
        ext u
        simp only [mem_setOf_eq, mem_empty_iff_false, iff_false, not_lt, norm_modelG]
        exact le_trans (modelGReal_le_one hd hp1 hb (abs_nonneg u)) ht1
      rw [hempty, measure_empty, ENNReal.zero_rpow_of_pos (by positivity), mul_zero]
      exact zero_le
    · push_neg at ht1
      by_cases ht0 : modelGReal d p b 1 ≤ t
      · have hsub : {u : ℝ | t < ‖modelG d p b u‖} ⊆ Icc (-1) 1 := by
          intro u hu
          rw [mem_setOf_eq, norm_modelG] at hu
          apply abs_le.mp
          by_contra hgt
          push_neg at hgt
          have hanti := modelGReal_antitone hd hp1 hb zero_le_one (le_of_lt hgt)
          linarith
        have hmu : muW d {u : ℝ | t < ‖modelG d p b u‖} ≤ ENNReal.ofReal (2 * (3 : ℝ) ^ (d : ℝ)) := by
          calc muW d {u : ℝ | t < ‖modelG d p b u‖}
              ≤ muW d (Icc (-1) 1) := measure_mono hsub
            _ ≤ ENNReal.ofReal (2 * (1 + 1 : ℝ) ^ (d : ℝ)) := muW_Icc_le hd zero_le_one
            _ ≤ ENNReal.ofReal (2 * (3 : ℝ) ^ (d : ℝ)) := by
                apply ENNReal.ofReal_le_ofReal
                have h23 : (1 + 1 : ℝ) ^ (d : ℝ) ≤ (3 : ℝ) ^ (d : ℝ) :=
                  Real.rpow_le_rpow (by norm_num) (by norm_num) (by positivity)
                linarith
        calc ENNReal.ofReal t * (muW d {u : ℝ | t < ‖modelG d p b u‖}) ^ (1 / p)
            ≤ ENNReal.ofReal 1 * (ENNReal.ofReal (2 * (3 : ℝ) ^ (d : ℝ))) ^ (1 / p) :=
              mul_le_mul' (ENNReal.ofReal_le_ofReal (le_of_lt ht1)) (ENNReal.rpow_le_rpow hmu (by positivity))
          _ = ENNReal.ofReal C := by
              rw [ENNReal.ofReal_one, one_mul, ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]
      · push_neg at ht0
        have hex : ∃ n : ℕ, modelGReal d p b ((2 : ℝ) ^ n) ≤ t :=
          exists_modelGReal_two_pow_le hd hp1 hb ht
        classical
        set k := Nat.find hex
        have hk_le : modelGReal d p b ((2 : ℝ) ^ k) ≤ t := Nat.find_spec hex
        have hk_ne : k ≠ 0 := by
          intro h0
          rw [h0, pow_zero] at hk_le
          linarith
        obtain ⟨n, hk_eq⟩ := Nat.exists_eq_succ_of_ne_zero hk_ne
        rw [hk_eq] at hk_le
        have hn_gt : t < modelGReal d p b ((2 : ℝ) ^ n) := by
          by_contra hle'
          push_neg at hle'
          exact Nat.find_min hex (by omega : n < k) hle'
        calc ENNReal.ofReal t * (muW d {u : ℝ | t < ‖modelG d p b u‖}) ^ (1 / p)
            ≤ ENNReal.ofReal (C * (Real.log (Real.exp 1 + (2 : ℝ) ^ n)) ^ (-b)) :=
              eLorentzNorm_modelG_shell_bound hd hp1 hb n hk_le (le_of_lt hn_gt)
          _ ≤ ENNReal.ofReal C := by
              apply ENNReal.ofReal_le_ofReal
              have hlog_le : (Real.log (Real.exp 1 + (2 : ℝ) ^ n)) ^ (-b) ≤ 1 :=
                Real.rpow_le_one_of_one_le_of_nonpos (log_exp_add_ge_one (by positivity)) (by linarith)
              have hC_nn : 0 ≤ C := by positivity
              nlinarith
  exact lt_of_le_of_lt hle ENNReal.ofReal_lt_top

private lemma eLorentzNorm_modelG_lt_top
    {d : ℕ} (hd : 3 ≤ d) {p : ℝ} (hp1 : 1 < p) {b : ℝ}
    {q : ℝ≥0∞} (hpq : ENNReal.ofReal p ≤ q) (hqtop : q < ⊤) (hb : 1 / q.toReal < b) :
    eLorentzNorm (modelG d p b) p q (muW d) < ⊤ := by
  have hp_pos : 0 < p := by linarith
  have hq0 : q ≠ 0 := by
    intro h0
    rw [h0] at hpq
    have : (0 : ℝ≥0∞) < ENNReal.ofReal p := ENNReal.ofReal_pos.mpr hp_pos
    exact not_lt_of_ge hpq this
  have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq0 (ne_of_lt hqtop)
  have hb_pos : 0 < b := lt_trans (one_div_pos.mpr hq_pos) hb
  have hb_nn : 0 ≤ b := le_of_lt hb_pos
  have hbq : 1 < b * q.toReal := by
    have h1 := mul_lt_mul_of_pos_right hb hq_pos
    rwa [one_div_mul_cancel (ne_of_gt hq_pos)] at h1
  unfold eLorentzNorm
  simp only [not_le.mpr hp_pos, hq0, or_self, ne_of_lt hqtop, ↓reduceIte]
  refine ENNReal.rpow_lt_top_of_nonneg (by positivity) (ne_of_lt ?_)
  set F : ℝ → ℝ≥0∞ := fun t =>
    (ENNReal.ofReal t * (muW d {u : ℝ | t < ‖modelG d p b u‖}) ^ (1 / p)) ^ q.toReal *
      (ENNReal.ofReal t)⁻¹
  set lam : ℕ → ℝ := fun n => modelGReal d p b ((2 : ℝ) ^ n)
  have hlam0_pos : 0 < lam 0 := modelGReal_pos d p b (by positivity)
  have hcov : Ioi (0 : ℝ) ⊆ (Ioo 0 (lam 0) ∪ Ico (lam 0) 1) ∪ Ici 1 := by
    intro t ht
    by_cases h1 : t < lam 0
    · exact Or.inl (Or.inl ⟨ht, h1⟩)
    · by_cases h2 : t < 1
      · exact Or.inl (Or.inr ⟨not_lt.mp h1, h2⟩)
      · exact Or.inr (not_lt.mp h2)
  have hIci' : ∫⁻ t in Ici (1 : ℝ), F t ≤ 0 := by
    calc ∫⁻ t in Ici (1 : ℝ), F t
        ≤ ∫⁻ _ in Ici (1 : ℝ), (0 : ℝ≥0∞) := by
          refine lintegral_mono_ae ?_
          filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
          have hempty : {u : ℝ | t < ‖modelG d p b u‖} = ∅ := by
            ext u
            simp only [mem_setOf_eq, mem_empty_iff_false, iff_false, not_lt, norm_modelG]
            exact le_trans (modelGReal_le_one hd hp1 hb_nn (abs_nonneg u)) ht
          simp only [F, hempty, measure_empty, ENNReal.zero_rpow_of_pos (by positivity : 0 < 1 / p),
            mul_zero, ENNReal.zero_rpow_of_pos hq_pos, zero_mul, le_refl]
      _ = 0 := lintegral_zero
  have hIco : ∫⁻ t in Ico (lam 0) 1, F t < ⊤ := by
    set C0 := (2 * (3 : ℝ) ^ (d : ℝ)) ^ (1 / p)
    have hbd : ∀ t ∈ Ico (lam 0) 1,
        F t ≤ ENNReal.ofReal (C0 ^ q.toReal) * (ENNReal.ofReal (lam 0))⁻¹ := by
      intro t ht
      have hsub : {u : ℝ | t < ‖modelG d p b u‖} ⊆ Icc (-1) 1 := by
        intro u hu
        rw [mem_setOf_eq, norm_modelG] at hu
        apply abs_le.mp
        by_contra hgt
        push_neg at hgt
        have hanti := modelGReal_antitone hd hp1 hb_nn zero_le_one (le_of_lt hgt)
        have hlam0_eq : lam 0 = modelGReal d p b 1 := by simp [lam]
        linarith [ht.1]
      have hmu : muW d {u : ℝ | t < ‖modelG d p b u‖} ≤ ENNReal.ofReal (2 * (3 : ℝ) ^ (d : ℝ)) := by
        calc muW d {u : ℝ | t < ‖modelG d p b u‖}
            ≤ muW d (Icc (-1) 1) := measure_mono hsub
          _ ≤ ENNReal.ofReal (2 * (1 + 1 : ℝ) ^ (d : ℝ)) := muW_Icc_le hd zero_le_one
          _ ≤ ENNReal.ofReal (2 * (3 : ℝ) ^ (d : ℝ)) := by
              apply ENNReal.ofReal_le_ofReal
              have h23 : (1 + 1 : ℝ) ^ (d : ℝ) ≤ (3 : ℝ) ^ (d : ℝ) :=
                Real.rpow_le_rpow (by norm_num) (by norm_num) (by positivity)
              linarith
      have h1 : ENNReal.ofReal t * (muW d {u : ℝ | t < ‖modelG d p b u‖}) ^ (1 / p) ≤
          ENNReal.ofReal C0 := by
        calc ENNReal.ofReal t * (muW d {u : ℝ | t < ‖modelG d p b u‖}) ^ (1 / p)
            ≤ ENNReal.ofReal 1 * (ENNReal.ofReal (2 * (3 : ℝ) ^ (d : ℝ))) ^ (1 / p) :=
              mul_le_mul' (ENNReal.ofReal_le_ofReal (le_of_lt ht.2)) (ENNReal.rpow_le_rpow hmu (by positivity))
          _ = ENNReal.ofReal C0 := by
              rw [ENNReal.ofReal_one, one_mul, ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]
      have h2 : (ENNReal.ofReal t)⁻¹ ≤ (ENNReal.ofReal (lam 0))⁻¹ :=
        ENNReal.inv_le_inv.mpr (ENNReal.ofReal_le_ofReal ht.1)
      have h3 : (ENNReal.ofReal t * (muW d {u : ℝ | t < ‖modelG d p b u‖}) ^ (1 / p)) ^ q.toReal ≤
          ENNReal.ofReal (C0 ^ q.toReal) := by
        calc (ENNReal.ofReal t * (muW d {u : ℝ | t < ‖modelG d p b u‖}) ^ (1 / p)) ^ q.toReal
            ≤ (ENNReal.ofReal C0) ^ q.toReal := ENNReal.rpow_le_rpow h1 (le_of_lt hq_pos)
          _ = ENNReal.ofReal (C0 ^ q.toReal) := ENNReal.ofReal_rpow_of_nonneg (by positivity) (le_of_lt hq_pos)
      exact mul_le_mul' h3 h2
    calc ∫⁻ t in Ico (lam 0) 1, F t
        ≤ ∫⁻ _ in Ico (lam 0) 1, ENNReal.ofReal (C0 ^ q.toReal) * (ENNReal.ofReal (lam 0))⁻¹ := by
          refine lintegral_mono_ae ?_
          filter_upwards [ae_restrict_mem measurableSet_Ico] with t ht
          exact hbd t ht
      _ = ENNReal.ofReal (C0 ^ q.toReal) * (ENNReal.ofReal (lam 0))⁻¹ * volume (Ico (lam 0) 1) := by
          rw [setLIntegral_const]
      _ < ⊤ := by
          rw [Real.volume_Ico]
          refine ENNReal.mul_lt_top ?_ ENNReal.ofReal_lt_top
          exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
            (ENNReal.inv_lt_top.mpr (ENNReal.ofReal_pos.mpr hlam0_pos))
  have hIoo : ∫⁻ t in Ioo 0 (lam 0), F t < ⊤ := by
    have hcov_dyad : Ioo 0 (lam 0) ⊆ ⋃ n : ℕ, Ico (lam (n + 1)) (lam n) := by
      intro t ht
      have hex : ∃ n : ℕ, lam n ≤ t := exists_modelGReal_two_pow_le hd hp1 hb_nn ht.1
      classical
      set k := Nat.find hex
      have hk_le : lam k ≤ t := Nat.find_spec hex
      have hk_ne : k ≠ 0 := by
        intro h0
        rw [h0] at hk_le
        linarith [ht.2]
      obtain ⟨n, hk_eq⟩ := Nat.exists_eq_succ_of_ne_zero hk_ne
      rw [hk_eq] at hk_le
      have hn_gt : t < lam n := by
        by_contra hle'
        push_neg at hle'
        exact Nat.find_min hex (by omega : n < k) hle'
      exact mem_iUnion.mpr ⟨n, hk_le, hn_gt⟩
    set C0 := (2 * (3 : ℝ) ^ (d : ℝ)) ^ (1 / p)
    set K := (2 : ℝ) ^ ((d : ℝ) / p) * (2 : ℝ) ^ b
    set Ctot := C0 ^ q.toReal * K * (Real.log 2 / 2) ^ (-b * q.toReal)
    have hCtot_nn : 0 ≤ Ctot := by
      have hlog2 : 0 < Real.log 2 / 2 := div_pos (Real.log_pos (by norm_num)) (by norm_num)
      positivity
    have hshell : ∀ n : ℕ,
        ∫⁻ t in Ico (lam (n + 1)) (lam n), F t ≤
          ENNReal.ofReal (Ctot * ((n + 1 : ℕ) : ℝ) ^ (-b * q.toReal)) := by
      intro n
      have hlam_pos : 0 < lam (n + 1) := modelGReal_pos d p b (by positivity)
      have hbd : ∀ t ∈ Ico (lam (n + 1)) (lam n),
          F t ≤ ENNReal.ofReal ((C0 * (Real.log (Real.exp 1 + (2 : ℝ) ^ n)) ^ (-b)) ^ q.toReal) *
            (ENNReal.ofReal (lam (n + 1)))⁻¹ := by
        intro t ht
        have h1 := eLorentzNorm_modelG_shell_bound hd hp1 hb_nn n ht.1 (le_of_lt ht.2)
        have h2 : (ENNReal.ofReal t)⁻¹ ≤ (ENNReal.ofReal (lam (n + 1)))⁻¹ :=
          ENNReal.inv_le_inv.mpr (ENNReal.ofReal_le_ofReal ht.1)
        have h3 : (ENNReal.ofReal t * (muW d {u : ℝ | t < ‖modelG d p b u‖}) ^ (1 / p)) ^ q.toReal ≤
            ENNReal.ofReal ((C0 * (Real.log (Real.exp 1 + (2 : ℝ) ^ n)) ^ (-b)) ^ q.toReal) := by
          calc (ENNReal.ofReal t * (muW d {u : ℝ | t < ‖modelG d p b u‖}) ^ (1 / p)) ^ q.toReal
              ≤ (ENNReal.ofReal (C0 * (Real.log (Real.exp 1 + (2 : ℝ) ^ n)) ^ (-b))) ^ q.toReal :=
                ENNReal.rpow_le_rpow h1 (le_of_lt hq_pos)
            _ = ENNReal.ofReal ((C0 * (Real.log (Real.exp 1 + (2 : ℝ) ^ n)) ^ (-b)) ^ q.toReal) :=
                ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (by positivity)
                  (Real.rpow_nonneg (le_trans zero_le_one (log_exp_add_ge_one (by positivity))) _))
                  (le_of_lt hq_pos)
        exact mul_le_mul' h3 h2
      have hvol : (ENNReal.ofReal (lam (n + 1)))⁻¹ * volume (Ico (lam (n + 1)) (lam n)) ≤
          ENNReal.ofReal K := by
        rw [Real.volume_Ico]
        calc (ENNReal.ofReal (lam (n + 1)))⁻¹ * ENNReal.ofReal (lam n - lam (n + 1))
            ≤ (ENNReal.ofReal (lam (n + 1)))⁻¹ * ENNReal.ofReal (lam n) :=
              mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (by linarith))
          _ = ENNReal.ofReal ((lam (n + 1))⁻¹ * lam n) := by
              rw [← ENNReal.ofReal_inv_of_pos hlam_pos, ← ENNReal.ofReal_mul (inv_nonneg.mpr (le_of_lt hlam_pos))]
          _ = ENNReal.ofReal (lam n / lam (n + 1)) := by rw [div_eq_inv_mul]
          _ ≤ ENNReal.ofReal K := ENNReal.ofReal_le_ofReal (modelGReal_two_pow_ratio_le hd hp1 hb_nn n)
      calc ∫⁻ t in Ico (lam (n + 1)) (lam n), F t
          ≤ ∫⁻ _ in Ico (lam (n + 1)) (lam n),
              ENNReal.ofReal ((C0 * (Real.log (Real.exp 1 + (2 : ℝ) ^ n)) ^ (-b)) ^ q.toReal) *
                (ENNReal.ofReal (lam (n + 1)))⁻¹ := by
            refine lintegral_mono_ae ?_
            filter_upwards [ae_restrict_mem measurableSet_Ico] with t ht
            exact hbd t ht
        _ = ENNReal.ofReal ((C0 * (Real.log (Real.exp 1 + (2 : ℝ) ^ n)) ^ (-b)) ^ q.toReal) *
              ((ENNReal.ofReal (lam (n + 1)))⁻¹ * volume (Ico (lam (n + 1)) (lam n))) := by
            rw [setLIntegral_const, mul_assoc]
        _ ≤ ENNReal.ofReal ((C0 * (Real.log (Real.exp 1 + (2 : ℝ) ^ n)) ^ (-b)) ^ q.toReal) *
              ENNReal.ofReal K := mul_le_mul' le_rfl hvol
        _ = ENNReal.ofReal ((C0 * (Real.log (Real.exp 1 + (2 : ℝ) ^ n)) ^ (-b)) ^ q.toReal * K) :=
            (ENNReal.ofReal_mul (Real.rpow_nonneg (mul_nonneg (by positivity)
              (Real.rpow_nonneg (le_trans zero_le_one (log_exp_add_ge_one (by positivity))) _)) _)).symm
        _ ≤ ENNReal.ofReal (Ctot * ((n + 1 : ℕ) : ℝ) ^ (-b * q.toReal)) := by
            apply ENNReal.ofReal_le_ofReal
            have hlog2 : 0 < Real.log 2 / 2 := div_pos (Real.log_pos (by norm_num)) (by norm_num)
            have hn1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
            have hlog_ge := log_exp_add_two_pow_ge n
            have hrpow_log :
                (Real.log (Real.exp 1 + (2 : ℝ) ^ n)) ^ (-b * q.toReal) ≤
                  (Real.log 2 / 2) ^ (-b * q.toReal) * ((n + 1 : ℕ) : ℝ) ^ (-b * q.toReal) := by
              rw [← Real.mul_rpow (le_of_lt hlog2) (le_of_lt hn1)]
              exact Real.rpow_le_rpow_of_nonpos (mul_pos hlog2 hn1) hlog_ge (by nlinarith)
            have hrew : (C0 * (Real.log (Real.exp 1 + (2 : ℝ) ^ n)) ^ (-b)) ^ q.toReal =
                C0 ^ q.toReal * (Real.log (Real.exp 1 + (2 : ℝ) ^ n)) ^ (-b * q.toReal) := by
              rw [Real.mul_rpow (by positivity)
                (Real.rpow_nonneg (le_trans zero_le_one (log_exp_add_ge_one (by positivity))) _),
                ← Real.rpow_mul (le_trans zero_le_one (log_exp_add_ge_one (by positivity)))]
            rw [hrew]
            have hK_nn : 0 ≤ C0 ^ q.toReal * K := by positivity
            calc C0 ^ q.toReal * (Real.log (Real.exp 1 + (2 : ℝ) ^ n)) ^ (-b * q.toReal) * K
                = (C0 ^ q.toReal * K) * (Real.log (Real.exp 1 + (2 : ℝ) ^ n)) ^ (-b * q.toReal) := by ring
              _ ≤ (C0 ^ q.toReal * K) *
                    ((Real.log 2 / 2) ^ (-b * q.toReal) * ((n + 1 : ℕ) : ℝ) ^ (-b * q.toReal)) :=
                  mul_le_mul_of_nonneg_left hrpow_log hK_nn
              _ = Ctot * ((n + 1 : ℕ) : ℝ) ^ (-b * q.toReal) := by simp only [Ctot]; ring
    have hsum : Summable (fun n : ℕ => Ctot * ((n + 1 : ℕ) : ℝ) ^ (-b * q.toReal)) := by
      have hbase : Summable (fun n : ℕ => (n : ℝ) ^ (-b * q.toReal)) :=
        Real.summable_nat_rpow.mpr (by linarith)
      have hshift : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ (-b * q.toReal)) :=
        (summable_nat_add_iff 1).mpr hbase
      exact hshift.mul_left Ctot
    calc ∫⁻ t in Ioo 0 (lam 0), F t
        ≤ ∫⁻ t in ⋃ n : ℕ, Ico (lam (n + 1)) (lam n), F t := lintegral_mono_set hcov_dyad
      _ ≤ ∑' n : ℕ, ∫⁻ t in Ico (lam (n + 1)) (lam n), F t := lintegral_iUnion_le _ _
      _ ≤ ∑' n : ℕ, ENNReal.ofReal (Ctot * ((n + 1 : ℕ) : ℝ) ^ (-b * q.toReal)) :=
          ENNReal.tsum_le_tsum hshell
      _ = ENNReal.ofReal (∑' n : ℕ, Ctot * ((n + 1 : ℕ) : ℝ) ^ (-b * q.toReal)) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg hCtot_nn (by positivity)) hsum).symm
      _ < ⊤ := ENNReal.ofReal_lt_top
  calc ∫⁻ t in Ioi (0 : ℝ), F t
      ≤ ∫⁻ t in (Ioo 0 (lam 0) ∪ Ico (lam 0) 1) ∪ Ici 1, F t := lintegral_mono_set hcov
    _ ≤ (∫⁻ t in Ioo 0 (lam 0) ∪ Ico (lam 0) 1, F t) + ∫⁻ t in Ici 1, F t :=
        lintegral_union_le _ _ _
    _ ≤ ((∫⁻ t in Ioo 0 (lam 0), F t) + ∫⁻ t in Ico (lam 0) 1, F t) + 0 :=
        add_le_add (lintegral_union_le _ _ _) hIci'
    _ < ⊤ := by
        rw [add_zero]
        exact ENNReal.add_lt_top.mpr ⟨hIoo, hIco⟩

private lemma modelGTail_dyadic_lower_bound
    {d : ℕ} (hd : 3 ≤ d) {p : ℝ} (hp1 : 1 < p) (b : ℝ) {S₀ : ℝ} (hS₀ : 1 ≤ S₀) :
    ∃ (c₀ : ℝ) (N₀ : ℕ), 0 < c₀ ∧ 2 ≤ N₀ ∧ ∀ n : ℕ, N₀ ≤ n →
      let t_n := (c₀ / 2) * ((2 : ℝ) ^ n) ^ (-(d : ℝ) / p) * (n : ℝ) ^ (-b)
      0 < t_n ∧
      ENNReal.ofReal ((c₀ / 2) * (n : ℝ) ^ (-b)) ≤
        ENNReal.ofReal t_n * (muW d {u : ℝ | t_n < ‖modelGTail d p b S₀ u‖}) ^ (1 / p) ∧
      ENNReal.ofReal (((2 : ℝ) ^ n) ^ (d : ℝ)) ≤
        muW d {u : ℝ | t_n < ‖modelGTail d p b S₀ u‖} := by
  have hp_pos : 0 < p := by linarith
  have ha : 0 < (d : ℝ) / p := d_div_p_pos hd hp1
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set c_b := min ((2 : ℝ) ^ (-b)) ((Real.log 2) ^ (-b))
  have hcb_pos : 0 < c_b := lt_min (Real.rpow_pos_of_pos (by norm_num) _) (Real.rpow_pos_of_pos hlog2_pos _)
  set c₀ := (3 : ℝ) ^ (-(d : ℝ) / p) * c_b
  have hc₀_pos : 0 < c₀ := mul_pos (Real.rpow_pos_of_pos (by norm_num) _) hcb_pos
  set N₀ := Nat.ceil S₀ + 2
  refine ⟨c₀, N₀, hc₀_pos, Nat.le_add_left 2 _, fun n hn => ?_⟩
  have hn2 : 2 ≤ n := le_trans (Nat.le_add_left 2 _) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have h2n_ge_S₀ : S₀ ≤ (2 : ℝ) ^ n := by
    have h1 : S₀ ≤ (N₀ : ℝ) := by
      have hc : S₀ ≤ (Nat.ceil S₀ : ℝ) := Nat.le_ceil S₀
      have hN : (Nat.ceil S₀ : ℝ) ≤ (N₀ : ℝ) := by
        simp only [N₀, Nat.cast_add]; linarith
      linarith
    have h2 : (N₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have h3 : (n : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast le_of_lt (Nat.lt_two_pow_self (n := n))
    linarith
  set t_n := (c₀ / 2) * ((2 : ℝ) ^ n) ^ (-(d : ℝ) / p) * (n : ℝ) ^ (-b)
  have ht_pos : 0 < t_n :=
    mul_pos (mul_pos (half_pos hc₀_pos) (Real.rpow_pos_of_pos (by positivity) _))
      (Real.rpow_pos_of_pos hn_pos _)
  have hsub : Icc ((2 : ℝ) ^ n) (2 * (2 : ℝ) ^ n) ⊆ {u : ℝ | t_n < ‖modelGTail d p b S₀ u‖} := by
    intro u hu
    have hu_nn : 0 ≤ u := le_trans (by positivity) hu.1
    have hu_abs : |u| = u := abs_of_nonneg hu_nn
    have hu_S₀ : S₀ ≤ |u| := by rw [hu_abs]; linarith [hu.1]
    rw [mem_setOf_eq, modelGTail, if_pos hu_S₀, norm_modelG, hu_abs]
    unfold modelGReal
    have h1u : 1 + u ≤ 3 * (2 : ℝ) ^ n := by
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
      linarith [hu.2]
    have hpow_ge : (3 : ℝ) ^ (-(d : ℝ) / p) * ((2 : ℝ) ^ n) ^ (-(d : ℝ) / p) ≤ (1 + u) ^ (-(d : ℝ) / p) := by
      rw [← Real.mul_rpow (by norm_num) (by positivity)]
      exact Real.rpow_le_rpow_of_nonpos (by linarith) h1u (by rw [neg_div]; linarith)
    have hlog_lo : (n : ℝ) * Real.log 2 ≤ Real.log (Real.exp 1 + u) := by
      calc (n : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ n) := (Real.log_pow 2 n).symm
        _ ≤ Real.log (Real.exp 1 + u) := Real.log_le_log (by positivity) (by linarith [Real.exp_pos 1, hu.1])
    have hlog_hi : Real.log (Real.exp 1 + u) ≤ 2 * (n : ℝ) := by
      have h2pow : (4 : ℝ) ≤ 2 * (2 : ℝ) ^ n := by
        have h22 : (2 : ℝ) ^ 2 ≤ (2 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) hn2
        norm_num at h22; linarith
      have heu : Real.exp 1 + u ≤ (2 : ℝ) ^ (n + 2) := by
        have : (2 : ℝ) ^ (n + 2) = 4 * (2 : ℝ) ^ n := by rw [pow_add]; ring
        linarith [exp_one_le_four, hu.2]
      calc Real.log (Real.exp 1 + u)
          ≤ Real.log ((2 : ℝ) ^ (n + 2)) := Real.log_le_log (by linarith [Real.exp_pos 1]) heu
        _ = ((n + 2 : ℕ) : ℝ) * Real.log 2 := Real.log_pow 2 (n + 2)
        _ ≤ ((n + 2 : ℕ) : ℝ) * 1 := mul_le_mul_of_nonneg_left log_two_le_one (by positivity)
        _ ≤ 2 * (n : ℝ) := by
            have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
            push_cast; linarith
    have hlog_pow_ge : c_b * (n : ℝ) ^ (-b) ≤ (Real.log (Real.exp 1 + u)) ^ (-b) := by
      by_cases hb : 0 ≤ b
      · calc c_b * (n : ℝ) ^ (-b)
            ≤ (2 : ℝ) ^ (-b) * (n : ℝ) ^ (-b) :=
              mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
          _ = (2 * (n : ℝ)) ^ (-b) := (Real.mul_rpow (by norm_num) (le_of_lt hn_pos)).symm
          _ ≤ (Real.log (Real.exp 1 + u)) ^ (-b) :=
              Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le (mul_pos hn_pos hlog2_pos) hlog_lo) hlog_hi (by linarith)
      · push_neg at hb
        calc c_b * (n : ℝ) ^ (-b)
            ≤ (Real.log 2) ^ (-b) * (n : ℝ) ^ (-b) :=
              mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
          _ = (Real.log 2 * (n : ℝ)) ^ (-b) := (Real.mul_rpow (le_of_lt hlog2_pos) (le_of_lt hn_pos)).symm
          _ ≤ (Real.log (Real.exp 1 + u)) ^ (-b) := by
              rw [mul_comm]
              exact Real.rpow_le_rpow (mul_nonneg (le_of_lt hn_pos) (le_of_lt hlog2_pos)) hlog_lo (by linarith)
    have hprod_ge : c₀ * ((2 : ℝ) ^ n) ^ (-(d : ℝ) / p) * (n : ℝ) ^ (-b) ≤
        (1 + u) ^ (-(d : ℝ) / p) * (Real.log (Real.exp 1 + u)) ^ (-b) := by
      calc c₀ * ((2 : ℝ) ^ n) ^ (-(d : ℝ) / p) * (n : ℝ) ^ (-b)
          = ((3 : ℝ) ^ (-(d : ℝ) / p) * ((2 : ℝ) ^ n) ^ (-(d : ℝ) / p)) * (c_b * (n : ℝ) ^ (-b)) := by
            simp only [c₀]; ring
        _ ≤ (1 + u) ^ (-(d : ℝ) / p) * (Real.log (Real.exp 1 + u)) ^ (-b) :=
            mul_le_mul hpow_ge hlog_pow_ge (by positivity) (by positivity)
    have hstrict : t_n < c₀ * ((2 : ℝ) ^ n) ^ (-(d : ℝ) / p) * (n : ℝ) ^ (-b) := by
      have hpos_rest : 0 < ((2 : ℝ) ^ n) ^ (-(d : ℝ) / p) * (n : ℝ) ^ (-b) :=
        mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.rpow_pos_of_pos hn_pos _)
      have : t_n = (c₀ / 2) * (((2 : ℝ) ^ n) ^ (-(d : ℝ) / p) * (n : ℝ) ^ (-b)) := by
        simp only [t_n]; ring
      rw [this, mul_assoc]
      nlinarith
    exact lt_of_lt_of_le hstrict hprod_ge
  have hmu_ge : ENNReal.ofReal (((2 : ℝ) ^ n) ^ (d : ℝ)) ≤
      muW d {u : ℝ | t_n < ‖modelGTail d p b S₀ u‖} :=
    le_trans (muW_Icc_pos_ge hd (by positivity)) (measure_mono hsub)
  refine ⟨ht_pos, ?_, hmu_ge⟩
  have hmu_p : ENNReal.ofReal (((2 : ℝ) ^ n) ^ ((d : ℝ) / p)) ≤
      (muW d {u : ℝ | t_n < ‖modelGTail d p b S₀ u‖}) ^ (1 / p) := by
    calc ENNReal.ofReal (((2 : ℝ) ^ n) ^ ((d : ℝ) / p))
        = ENNReal.ofReal ((((2 : ℝ) ^ n) ^ (d : ℝ)) ^ (1 / p)) := by
          congr 1; rw [← Real.rpow_mul (by positivity)]; congr 1; ring
      _ = (ENNReal.ofReal (((2 : ℝ) ^ n) ^ (d : ℝ))) ^ (1 / p) :=
          (ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)).symm
      _ ≤ (muW d {u : ℝ | t_n < ‖modelGTail d p b S₀ u‖}) ^ (1 / p) :=
          ENNReal.rpow_le_rpow hmu_ge (by positivity)
  calc ENNReal.ofReal ((c₀ / 2) * (n : ℝ) ^ (-b))
      = ENNReal.ofReal (t_n * ((2 : ℝ) ^ n) ^ ((d : ℝ) / p)) := by
        congr 1
        simp only [t_n]
        have hcancel : ((2 : ℝ) ^ n) ^ (-(d : ℝ) / p) * ((2 : ℝ) ^ n) ^ ((d : ℝ) / p) = 1 := by
          rw [← Real.rpow_add (by positivity : (0 : ℝ) < (2 : ℝ) ^ n), neg_div, neg_add_cancel, Real.rpow_zero]
        calc (c₀ / 2) * (n : ℝ) ^ (-b)
            = (c₀ / 2) * (n : ℝ) ^ (-b) * 1 := (mul_one _).symm
          _ = (c₀ / 2) * (n : ℝ) ^ (-b) * (((2 : ℝ) ^ n) ^ (-(d : ℝ) / p) * ((2 : ℝ) ^ n) ^ ((d : ℝ) / p)) := by
              rw [hcancel]
          _ = _ := by ring
    _ = ENNReal.ofReal t_n * ENNReal.ofReal (((2 : ℝ) ^ n) ^ ((d : ℝ) / p)) :=
        ENNReal.ofReal_mul (le_of_lt ht_pos)
    _ ≤ ENNReal.ofReal t_n * (muW d {u : ℝ | t_n < ‖modelGTail d p b S₀ u‖}) ^ (1 / p) :=
        mul_le_mul' le_rfl hmu_p

private lemma b_nonneg_of_eLorentzNorm_tail_top_lt_top
    {d : ℕ} (hd : 3 ≤ d) {p : ℝ} (hp1 : 1 < p) {b S₀ : ℝ} (hS₀ : 1 ≤ S₀)
    (hfin : eLorentzNorm (modelGTail d p b S₀) p ⊤ (muW d) < ⊤) :
    0 ≤ b := by
  have hp_pos : 0 < p := by linarith
  unfold eLorentzNorm at hfin
  simp only [not_le.mpr hp_pos, ENNReal.top_ne_zero, or_self, ↓reduceIte] at hfin
  set L := ⨆ t ∈ Ioi (0 : ℝ),
    ENNReal.ofReal t * (muW d {u : ℝ | t < ‖modelGTail d p b S₀ u‖}) ^ (1 / p)
  obtain ⟨c₀, N₀, hc₀_pos, hN₀, hdyad⟩ := modelGTail_dyadic_lower_bound hd hp1 b hS₀
  by_contra hb
  push_neg at hb
  set k := -b
  have hk : 0 < k := by linarith
  obtain ⟨n, hn_gt⟩ := exists_nat_gt (max (N₀ : ℝ) ((2 * L.toReal / c₀ + 1) ^ (1 / k)))
  have hn_ge : N₀ ≤ n := by
    have : (N₀ : ℝ) < (n : ℝ) := lt_of_le_of_lt (le_max_left _ _) hn_gt
    exact_mod_cast le_of_lt this
  have hn_big : (2 * L.toReal / c₀ + 1) ^ (1 / k) < (n : ℝ) :=
    lt_of_le_of_lt (le_max_right _ _) hn_gt
  obtain ⟨ht_pos, hle_sup, _⟩ := hdyad n hn_ge
  set t_n := (c₀ / 2) * ((2 : ℝ) ^ n) ^ (-(d : ℝ) / p) * (n : ℝ) ^ (-b)
  have hbound : ENNReal.ofReal ((c₀ / 2) * (n : ℝ) ^ k) ≤ L :=
    le_trans hle_sup (le_iSup₂ (f := fun t (_ : t ∈ Ioi (0 : ℝ)) =>
      ENNReal.ofReal t * (muW d {u : ℝ | t < ‖modelGTail d p b S₀ u‖}) ^ (1 / p)) t_n ht_pos)
  have hreal : (c₀ / 2) * (n : ℝ) ^ k ≤ L.toReal :=
    (ENNReal.ofReal_le_iff_le_toReal (ne_of_lt hfin)).mp hbound
  have hbase_pos : 0 < 2 * L.toReal / c₀ + 1 := by
    have : 0 ≤ L.toReal := ENNReal.toReal_nonneg
    positivity
  have hpow_gt : 2 * L.toReal / c₀ + 1 < (n : ℝ) ^ k := by
    have h1 := Real.rpow_lt_rpow (Real.rpow_nonneg (le_of_lt hbase_pos) _) hn_big hk
    rw [← Real.rpow_mul (le_of_lt hbase_pos), one_div_mul_cancel (ne_of_gt hk), Real.rpow_one] at h1
    exact h1
  have hmul : (c₀ / 2) * (2 * L.toReal / c₀ + 1) < (c₀ / 2) * (n : ℝ) ^ k :=
    mul_lt_mul_of_pos_left hpow_gt (half_pos hc₀_pos)
  have hsimp : (c₀ / 2) * (2 * L.toReal / c₀ + 1) = L.toReal + c₀ / 2 := by
    field_simp [ne_of_gt hc₀_pos]
  linarith

private lemma inv_q_lt_b_of_eLorentzNorm_tail_lt_top
    {d : ℕ} (hd : 3 ≤ d) {p : ℝ} (hp1 : 1 < p) {b S₀ : ℝ} (hS₀ : 1 ≤ S₀)
    {q : ℝ≥0∞} (hpq : ENNReal.ofReal p ≤ q) (hqtop : q < ⊤)
    (hfin : eLorentzNorm (modelGTail d p b S₀) p q (muW d) < ⊤) :
    1 / q.toReal < b := by
  have hp_pos : 0 < p := by linarith
  have ha : 0 < (d : ℝ) / p := d_div_p_pos hd hp1
  have hq0 : q ≠ 0 := by
    intro h0
    rw [h0] at hpq
    exact not_lt_of_ge hpq (ENNReal.ofReal_pos.mpr hp_pos)
  have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq0 (ne_of_lt hqtop)
  unfold eLorentzNorm at hfin
  simp only [not_le.mpr hp_pos, hq0, or_self, ne_of_lt hqtop, ↓reduceIte] at hfin
  set F : ℝ → ℝ≥0∞ := fun t =>
    (ENNReal.ofReal t * (muW d {u : ℝ | t < ‖modelGTail d p b S₀ u‖}) ^ (1 / p)) ^ q.toReal *
      (ENNReal.ofReal t)⁻¹
  have hint_lt_top : ∫⁻ t in Ioi (0 : ℝ), F t < ⊤ := by
    by_contra htop
    rw [not_lt_top_iff] at htop
    rw [htop, ENNReal.top_rpow_of_pos (by positivity)] at hfin
    exact lt_irrefl ⊤ hfin
  obtain ⟨c₀, N₀, hc₀_pos, hN₀, hdyad⟩ := modelGTail_dyadic_lower_bound hd hp1 b hS₀
  set tSeq : ℕ → ℝ := fun n => (c₀ / 2) * ((2 : ℝ) ^ n) ^ (-(d : ℝ) / p) * (n : ℝ) ^ (-b)
  set α2 := (2 : ℝ) ^ (-(d : ℝ) / p)
  have hα2_pos : 0 < α2 := Real.rpow_pos_of_pos (by norm_num) _
  have hα2_lt1 : α2 < 1 := by
    simp only [α2, neg_div]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  set r₀ := (1 + α2) / 2
  have hr₀_pos : 0 < r₀ := by simp only [r₀]; linarith
  have hr₀_lt1 : r₀ < 1 := by simp only [r₀]; linarith
  have hα2_lt_r₀ : α2 < r₀ := by simp only [r₀]; linarith
  have hratio_exists : ∃ N₁ : ℕ, N₀ ≤ N₁ ∧ ∀ n : ℕ, N₁ ≤ n → tSeq (n + 1) ≤ r₀ * tSeq n := by
    set ρ := r₀ / α2
    have hρ_gt1 : 1 < ρ := (one_lt_div hα2_pos).mpr hα2_lt_r₀
    have hstep : ∀ n : ℕ, 1 ≤ n →
        tSeq (n + 1) = α2 * (1 + 1 / (n : ℝ)) ^ (-b) * tSeq n := by
      intro n hn1
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have h2pow : ((2 : ℝ) ^ (n + 1)) ^ (-(d : ℝ) / p) = α2 * ((2 : ℝ) ^ n) ^ (-(d : ℝ) / p) := by
        rw [pow_succ', Real.mul_rpow (by norm_num) (by positivity)]
      have hnpow : ((n + 1 : ℕ) : ℝ) ^ (-b) = (1 + 1 / (n : ℝ)) ^ (-b) * (n : ℝ) ^ (-b) := by
        rw [← Real.mul_rpow (by positivity) (le_of_lt hn_pos)]
        congr 1
        push_cast
        field_simp [ne_of_gt hn_pos]
      simp only [tSeq, h2pow, hnpow]
      ring
    by_cases hb : 0 ≤ b
    · refine ⟨N₀, le_refl _, fun n hn => ?_⟩
      have hn1 : 1 ≤ n := le_trans (by omega) (le_trans hN₀ hn)
      rw [hstep n hn1]
      have h1 : (1 + 1 / (n : ℝ)) ^ (-b) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (le_add_of_nonneg_right (by positivity)) (by linarith)
      have ht_nn : 0 ≤ tSeq n := le_of_lt (hdyad n hn).1
      have hle : α2 * (1 + 1 / (n : ℝ)) ^ (-b) ≤ r₀ := by nlinarith
      exact mul_le_mul_of_nonneg_right hle ht_nn
    · push_neg at hb
      set k := -b
      have hk : 0 < k := by linarith
      have hρk : 1 < ρ ^ (1 / k) := Real.one_lt_rpow hρ_gt1 (one_div_pos.mpr hk)
      obtain ⟨M, hM⟩ := exists_nat_gt ((ρ ^ (1 / k) - 1)⁻¹)
      refine ⟨max N₀ M, le_max_left _ _, fun n hn => ?_⟩
      have hnN₀ : N₀ ≤ n := le_trans (le_max_left _ _) hn
      have hnM : M ≤ n := le_trans (le_max_right _ _) hn
      have hn1 : 1 ≤ n := le_trans (by omega) (le_trans hN₀ hnN₀)
      rw [hstep n hn1]
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have hinv : 1 / (n : ℝ) ≤ ρ ^ (1 / k) - 1 := by
        have hdiff_pos : 0 < ρ ^ (1 / k) - 1 := by linarith
        have hn_gt : (ρ ^ (1 / k) - 1)⁻¹ < (n : ℝ) := lt_of_lt_of_le hM (by exact_mod_cast hnM)
        rw [div_le_iff₀ hn_pos]
        have hmul := mul_lt_mul_of_pos_left hn_gt hdiff_pos
        rw [mul_inv_cancel₀ (ne_of_gt hdiff_pos)] at hmul
        linarith
      have hpow_le : (1 + 1 / (n : ℝ)) ^ k ≤ ρ := by
        calc (1 + 1 / (n : ℝ)) ^ k
            ≤ (ρ ^ (1 / k)) ^ k := Real.rpow_le_rpow (by positivity) (by linarith) (le_of_lt hk)
          _ = ρ := by
              rw [← Real.rpow_mul (by linarith), one_div_mul_cancel (ne_of_gt hk), Real.rpow_one]
      have hle : α2 * (1 + 1 / (n : ℝ)) ^ (-b) ≤ r₀ := by
        change α2 * (1 + 1 / (n : ℝ)) ^ k ≤ r₀
        have := mul_le_mul_of_nonneg_left hpow_le (le_of_lt hα2_pos)
        rwa [mul_div_cancel₀ r₀ (ne_of_gt hα2_pos)] at this
      exact mul_le_mul_of_nonneg_right hle (le_of_lt (hdyad n hnN₀).1)
  obtain ⟨N₁, hN₀N₁, hdecay⟩ := hratio_exists
  have hanti : ∀ m n : ℕ, m ≤ n → tSeq (n + N₁) ≤ tSeq (m + N₁) := by
    intro m n hmn
    induction hmn with
    | refl => exact le_refl _
    | @step k hmk ih =>
      have hk_ge : N₁ ≤ k + N₁ := Nat.le_add_left N₁ k
      have ht_nn : 0 ≤ tSeq (k + N₁) := le_of_lt (hdyad (k + N₁) (le_trans hN₀N₁ hk_ge)).1
      have h1 : tSeq (k + 1 + N₁) ≤ r₀ * tSeq (k + N₁) := by
        rw [show k + 1 + N₁ = (k + N₁) + 1 by omega]
        exact hdecay (k + N₁) hk_ge
      exact le_trans h1 (le_trans (mul_le_of_le_one_left ht_nn (le_of_lt hr₀_lt1)) ih)
  set J : ℕ → Set ℝ := fun k => Ioo (r₀ * tSeq (k + N₁)) (tSeq (k + N₁))
  have hJ_disj : Pairwise (Function.onFun Disjoint J) := by
    intro i j hij
    wlog hlt : i < j generalizing i j
    · exact (this hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)).symm
    rw [Function.onFun, Set.disjoint_left]
    intro x hxi hxj
    have h1 : tSeq (j + N₁) ≤ tSeq (i + 1 + N₁) := hanti (i + 1) j hlt
    have h2 : tSeq (i + 1 + N₁) ≤ r₀ * tSeq (i + N₁) := by
      rw [show i + 1 + N₁ = (i + N₁) + 1 by omega]
      exact hdecay (i + N₁) (Nat.le_add_left N₁ i)
    linarith [hxi.1, hxj.2]
  have hJ_sub : (⋃ k : ℕ, J k) ⊆ Ioi (0 : ℝ) := by
    intro x hx
    obtain ⟨k, hk⟩ := mem_iUnion.mp hx
    have ht_pos : 0 < tSeq (k + N₁) := (hdyad (k + N₁) (le_trans hN₀N₁ (Nat.le_add_left N₁ k))).1
    exact lt_trans (mul_pos hr₀_pos ht_pos) hk.1
  set c_J := (1 - r₀) * (r₀ * (c₀ / 2)) ^ q.toReal
  have hcJ_pos : 0 < c_J :=
    mul_pos (by linarith) (Real.rpow_pos_of_pos (mul_pos hr₀_pos (half_pos hc₀_pos)) _)
  have hJ_lower : ∀ k : ℕ,
      ENNReal.ofReal (c_J * ((k + N₁ : ℕ) : ℝ) ^ (-b * q.toReal)) ≤ ∫⁻ t in J k, F t := by
    intro k
    have hkN₀ : N₀ ≤ k + N₁ := le_trans hN₀N₁ (Nat.le_add_left N₁ k)
    obtain ⟨ht_pos, hprod_ge, hmu_ge⟩ := hdyad (k + N₁) hkN₀
    have hpoint : ∀ t ∈ J k,
        ENNReal.ofReal ((r₀ * (c₀ / 2) * ((k + N₁ : ℕ) : ℝ) ^ (-b)) ^ q.toReal) *
          (ENNReal.ofReal (tSeq (k + N₁)))⁻¹ ≤ F t := by
      intro t ht
      have hsub_t : {u : ℝ | tSeq (k + N₁) < ‖modelGTail d p b S₀ u‖} ⊆
          {u : ℝ | t < ‖modelGTail d p b S₀ u‖} := fun u hu => lt_trans ht.2 hu
      have h1 : ENNReal.ofReal (r₀ * (c₀ / 2) * ((k + N₁ : ℕ) : ℝ) ^ (-b)) ≤
          ENNReal.ofReal t * (muW d {u : ℝ | t < ‖modelGTail d p b S₀ u‖}) ^ (1 / p) := by
        calc ENNReal.ofReal (r₀ * (c₀ / 2) * ((k + N₁ : ℕ) : ℝ) ^ (-b))
            = ENNReal.ofReal r₀ * ENNReal.ofReal ((c₀ / 2) * ((k + N₁ : ℕ) : ℝ) ^ (-b)) := by
              rw [← ENNReal.ofReal_mul (le_of_lt hr₀_pos)]; congr 1; ring
          _ ≤ ENNReal.ofReal r₀ *
                (ENNReal.ofReal (tSeq (k + N₁)) *
                  (muW d {u : ℝ | tSeq (k + N₁) < ‖modelGTail d p b S₀ u‖}) ^ (1 / p)) :=
              mul_le_mul' le_rfl hprod_ge
          _ = ENNReal.ofReal (r₀ * tSeq (k + N₁)) *
                (muW d {u : ℝ | tSeq (k + N₁) < ‖modelGTail d p b S₀ u‖}) ^ (1 / p) := by
              rw [← mul_assoc, ← ENNReal.ofReal_mul (le_of_lt hr₀_pos)]
          _ ≤ ENNReal.ofReal t * (muW d {u : ℝ | t < ‖modelGTail d p b S₀ u‖}) ^ (1 / p) :=
              mul_le_mul' (ENNReal.ofReal_le_ofReal (le_of_lt ht.1))
                (ENNReal.rpow_le_rpow (measure_mono hsub_t) (by positivity))
      have h2 : (ENNReal.ofReal (tSeq (k + N₁)))⁻¹ ≤ (ENNReal.ofReal t)⁻¹ :=
        ENNReal.inv_le_inv.mpr (ENNReal.ofReal_le_ofReal (le_of_lt ht.2))
      have h3 : ENNReal.ofReal ((r₀ * (c₀ / 2) * ((k + N₁ : ℕ) : ℝ) ^ (-b)) ^ q.toReal) ≤
          (ENNReal.ofReal t * (muW d {u : ℝ | t < ‖modelGTail d p b S₀ u‖}) ^ (1 / p)) ^ q.toReal := by
        rw [← ENNReal.ofReal_rpow_of_nonneg (by positivity) (le_of_lt hq_pos)]
        exact ENNReal.rpow_le_rpow h1 (le_of_lt hq_pos)
      exact mul_le_mul' h3 h2
    have hvol : (ENNReal.ofReal (tSeq (k + N₁)))⁻¹ * volume (J k) = ENNReal.ofReal (1 - r₀) := by
      simp only [J, Real.volume_Ioo]
      rw [show tSeq (k + N₁) - r₀ * tSeq (k + N₁) = (1 - r₀) * tSeq (k + N₁) by ring]
      rw [ENNReal.ofReal_mul (by linarith : 0 ≤ 1 - r₀), ← mul_assoc, mul_comm (ENNReal.ofReal (tSeq (k + N₁)))⁻¹,
        mul_assoc, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr ht_pos).ne' ENNReal.ofReal_ne_top, mul_one]
    calc ENNReal.ofReal (c_J * ((k + N₁ : ℕ) : ℝ) ^ (-b * q.toReal))
        = ENNReal.ofReal ((r₀ * (c₀ / 2) * ((k + N₁ : ℕ) : ℝ) ^ (-b)) ^ q.toReal) *
            ENNReal.ofReal (1 - r₀) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity)]
          simp only [c_J]; ring
      _ = ENNReal.ofReal ((r₀ * (c₀ / 2) * ((k + N₁ : ℕ) : ℝ) ^ (-b)) ^ q.toReal) *
            ((ENNReal.ofReal (tSeq (k + N₁)))⁻¹ * volume (J k)) := by rw [hvol]
      _ = ∫⁻ _ in J k, ENNReal.ofReal ((r₀ * (c₀ / 2) * ((k + N₁ : ℕ) : ℝ) ^ (-b)) ^ q.toReal) *
            (ENNReal.ofReal (tSeq (k + N₁)))⁻¹ := by
          rw [setLIntegral_const]
          exact (mul_assoc _ _ _).symm
      _ ≤ ∫⁻ t in J k, F t := by
          refine lintegral_mono_ae ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
          exact hpoint t ht
  have htsum_lt : ∑' k : ℕ, ENNReal.ofReal (c_J * ((k + N₁ : ℕ) : ℝ) ^ (-b * q.toReal)) < ⊤ := by
    calc ∑' k : ℕ, ENNReal.ofReal (c_J * ((k + N₁ : ℕ) : ℝ) ^ (-b * q.toReal))
        ≤ ∑' k : ℕ, ∫⁻ t in J k, F t := ENNReal.tsum_le_tsum hJ_lower
      _ = ∫⁻ t in ⋃ k : ℕ, J k, F t := (lintegral_iUnion (fun _ => measurableSet_Ioo) hJ_disj F).symm
      _ ≤ ∫⁻ t in Ioi (0 : ℝ), F t := lintegral_mono_set hJ_sub
      _ < ⊤ := hint_lt_top
  by_contra hnot
  push_neg at hnot
  have hbq_le : b * q.toReal ≤ 1 := by
    have h1 := mul_le_mul_of_nonneg_right hnot (le_of_lt hq_pos)
    rwa [one_div_mul_cancel (ne_of_gt hq_pos)] at h1
  have hge_inv : ∀ k : ℕ,
      ENNReal.ofReal c_J * ENNReal.ofReal (((k + N₁ : ℕ) : ℝ)⁻¹) ≤
        ENNReal.ofReal (c_J * ((k + N₁ : ℕ) : ℝ) ^ (-b * q.toReal)) := by
    intro k
    rw [← ENNReal.ofReal_mul (le_of_lt hcJ_pos)]
    apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_left _ (le_of_lt hcJ_pos)
    have h1 : (1 : ℝ) ≤ ((k + N₁ : ℕ) : ℝ) := by
      have : 2 ≤ k + N₁ := le_trans hN₀ (le_trans hN₀N₁ (Nat.le_add_left N₁ k))
      have : (2 : ℝ) ≤ ((k + N₁ : ℕ) : ℝ) := by exact_mod_cast this
      linarith
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le h1 (by linarith)
  have hinv_lt : ENNReal.ofReal c_J * ∑' k : ℕ, ENNReal.ofReal (((k + N₁ : ℕ) : ℝ)⁻¹) < ⊤ := by
    rw [← ENNReal.tsum_mul_left]
    exact lt_of_le_of_lt (ENNReal.tsum_le_tsum hge_inv) htsum_lt
  have hinv_ne_top : ∑' k : ℕ, ENNReal.ofReal (((k + N₁ : ℕ) : ℝ)⁻¹) ≠ ⊤ := by
    intro htop
    rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hcJ_pos).ne'] at hinv_lt
    exact lt_irrefl ⊤ hinv_lt
  have hsumm_shift : Summable (fun k : ℕ => ((k + N₁ : ℕ) : ℝ)⁻¹) := by
    have hs := ENNReal.summable_toReal hinv_ne_top
    exact hs.congr fun k => ENNReal.toReal_ofReal (inv_nonneg.mpr (Nat.cast_nonneg _))
  have hsumm : Summable (fun n : ℕ => (n : ℝ)⁻¹) :=
    (summable_nat_add_iff N₁).mp hsumm_shift
  have hns : ¬ Summable (fun n : ℕ => (n : ℝ)⁻¹) := by
    simpa only [Real.rpow_one] using (Real.summable_nat_rpow_inv (p := 1)).not.mpr (lt_irrefl 1)
  exact hns hsumm

/-! ### 6. 1D Oscillatory Integral Bounds for `kappa1D` -/

private lemma norm_ePhase (x : ℝ) : ‖ePhase x‖ = 1 := by
  unfold ePhase
  have : 2 * ↑Real.pi * Complex.I * (x : ℂ) = ↑(2 * Real.pi * x) * Complex.I := by
    push_cast; ring
  rw [this, Complex.norm_exp_ofReal_mul_I]

private lemma kappa1D_eq_zero_of_two_le
    (d : ℕ) (p b : ℝ) {t : ℝ} (ht : 2 ≤ t) (s : ℝ) :
    kappa1D bumpPhi (dampedBochnerRiesz d p b) t s = 0 := by
  unfold kappa1D
  refine MeasureTheory.integral_eq_zero_of_ae (Filter.Eventually.of_forall fun ρ => ?_)
  show bumpPhi ρ * dampedBochnerRiesz d p b (t * ρ) * ePhase (s * ρ) = 0
  by_cases hρ : ρ < 1 / 2
  · have hnot : ρ ∉ Icc (1 / 2 : ℝ) (3 / 2 : ℝ) := fun h => not_le_of_gt hρ h.1
    rw [bumpPhi_eq_zero_of_not_mem hnot]
    simp
  · push_neg at hρ
    have htr : 1 ≤ t * ρ := by nlinarith
    have h0 : dampedBochnerRiesz d p b (t * ρ) = 0 := by
      unfold dampedBochnerRiesz
      rw [if_neg]
      intro h; linarith [h.2]
    rw [h0]
    simp

private lemma norm_kappa1D_le_bound
    {d : ℕ} (hd : 3 ≤ d) {p : ℝ} (hp1 : 1 < p) (hpc : p < pCrit d) (b : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t s : ℝ,
      ‖kappa1D bumpPhi (dampedBochnerRiesz d p b) t s‖ ≤ M := by
  obtain ⟨M₀, hM₀⟩ := bounded_dampedBochnerRiesz (alphaBR_pos hd hp1 hpc) b
  refine ⟨max M₀ 0, le_max_right _ _, fun t s => ?_⟩
  set M := max M₀ 0
  have hM_nn : 0 ≤ M := le_max_right _ _
  have hM₀_le : M₀ ≤ M := le_max_left _ _
  have hg : Integrable ((Icc (1 / 2 : ℝ) (3 / 2 : ℝ)).indicator (fun _ => M))
      (volume.restrict (Ioi (0 : ℝ))) := by
    rw [integrable_indicator_iff measurableSet_Icc]
    refine integrableOn_const (ne_of_lt ?_)
    calc volume.restrict (Ioi (0 : ℝ)) (Icc (1 / 2 : ℝ) (3 / 2 : ℝ))
        ≤ volume (Icc (1 / 2 : ℝ) (3 / 2 : ℝ)) := Measure.restrict_apply_le _ _
      _ < ⊤ := by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top
  have hpt : ∀ ρ : ℝ,
      ‖bumpPhi ρ * dampedBochnerRiesz d p b (t * ρ) * ePhase (s * ρ)‖ ≤
        (Icc (1 / 2 : ℝ) (3 / 2 : ℝ)).indicator (fun _ => M) ρ := by
    intro ρ
    by_cases hρ : ρ ∈ Icc (1 / 2 : ℝ) (3 / 2 : ℝ)
    · rw [Set.indicator_of_mem hρ, norm_mul, norm_mul, norm_ePhase, mul_one]
      have hphi : ‖bumpPhi ρ‖ ≤ 1 := by
        unfold bumpPhi
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg bumpReal.nonneg]
        exact bumpReal.le_one
      have hm : ‖dampedBochnerRiesz d p b (t * ρ)‖ ≤ M := le_trans (hM₀ (t * ρ)) hM₀_le
      nlinarith [norm_nonneg (bumpPhi ρ), norm_nonneg (dampedBochnerRiesz d p b (t * ρ))]
    · rw [Set.indicator_of_notMem hρ, bumpPhi_eq_zero_of_not_mem hρ]
      simp
  unfold kappa1D
  calc ‖∫ ρ in Ioi (0 : ℝ), bumpPhi ρ * dampedBochnerRiesz d p b (t * ρ) * ePhase (s * ρ)‖
      ≤ ∫ ρ in Ioi (0 : ℝ), (Icc (1 / 2 : ℝ) (3 / 2 : ℝ)).indicator (fun _ => M) ρ :=
        norm_integral_le_of_norm_le hg (Filter.Eventually.of_forall hpt)
    _ = M := by
        have hsub : Icc (1 / 2 : ℝ) (3 / 2 : ℝ) ⊆ Ioi (0 : ℝ) := fun x hx =>
          lt_of_lt_of_le (by norm_num) hx.1
        rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul]
        dsimp only [Measure.real]
        rw [Measure.restrict_apply measurableSet_Icc, inter_eq_left.mpr hsub,
          Real.volume_Icc, ENNReal.toReal_ofReal (by norm_num)]
        ring

private lemma rpow_neg_max_le_log_rpow (b : ℝ) {s : ℝ} :
    (1 + |s|) ^ (-max b 0) ≤ (4 : ℝ) ^ (max b 0) * (Real.log (Real.exp 1 + |s|)) ^ (-b) := by
  have h1s : 0 < 1 + |s| := by positivity
  have hlog_ge : 1 ≤ Real.log (Real.exp 1 + |s|) := log_exp_add_ge_one (abs_nonneg s)
  by_cases hb : 0 ≤ b
  · rw [max_eq_left hb]
    have h1 : Real.log (Real.exp 1 + |s|) + 1 ≤ Real.exp 1 + |s| := by
      calc Real.log (Real.exp 1 + |s|) + 1
          ≤ Real.exp (Real.log (Real.exp 1 + |s|)) := Real.add_one_le_exp _
        _ = Real.exp 1 + |s| := Real.exp_log (by linarith [Real.exp_pos 1, abs_nonneg s])
    have hlog_le : Real.log (Real.exp 1 + |s|) ≤ 4 * (1 + |s|) := by
      linarith [exp_one_le_four, abs_nonneg s]
    have hpow : (4 * (1 + |s|)) ^ (-b) ≤ (Real.log (Real.exp 1 + |s|)) ^ (-b) :=
      Real.rpow_le_rpow_of_nonpos (by linarith) hlog_le (by linarith)
    rw [Real.mul_rpow (by norm_num) (le_of_lt h1s)] at hpow
    have hmul := mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 4) b)
    have hcancel : (4 : ℝ) ^ b * ((4 : ℝ) ^ (-b) * (1 + |s|) ^ (-b)) = (1 + |s|) ^ (-b) := by
      rw [← mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 4), add_neg_cancel,
        Real.rpow_zero, one_mul]
    rwa [hcancel] at hmul
  · push_neg at hb
    rw [max_eq_right (le_of_lt hb)]
    simp only [neg_zero, Real.rpow_zero, one_mul]
    exact Real.one_le_rpow hlog_ge (by linarith)

private lemma mid_t_y_bounds {t u : ℝ} (ht1 : 1 / 2 < t) (ht2 : t < 2)
    (hu0 : 0 < u) (hu1 : u ≤ 1 / t - 1 / 2) :
    1 - (1 - t * u) ^ 2 = u * (t * (2 - t * u)) ∧
    5 / 4 ≤ 2 - t * u ∧ 2 - t * u ≤ 2 ∧
    (5 / 8 : ℝ) * u ≤ u * (t * (2 - t * u)) ∧
    u * (t * (2 - t * u)) ≤ 4 * u ∧
    u * (t * (2 - t * u)) ≤ 1 ∧
    1 ≤ Real.log (Real.exp 1 / (u * (t * (2 - t * u)))) := by
  have ht_pos : 0 < t := by linarith
  have htu_pos : 0 < t * u := mul_pos ht_pos hu0
  have htu_le : t * u ≤ 1 - t / 2 := by
    have hmul := mul_le_mul_of_nonneg_left hu1 (le_of_lt ht_pos)
    have hrhs : t * (1 / t - 1 / 2) = 1 - t / 2 := by
      rw [mul_sub, mul_one_div_cancel (ne_of_gt ht_pos)]; ring
    linarith
  have htu_le34 : t * u ≤ 3 / 4 := by linarith
  have h2_lo : 5 / 4 ≤ 2 - t * u := by linarith
  have h2_hi : 2 - t * u ≤ 2 := by linarith
  have hw_lo : (5 / 8 : ℝ) ≤ t * (2 - t * u) := by nlinarith
  have hw_hi : t * (2 - t * u) ≤ 4 := by nlinarith
  have hy_eq : 1 - (1 - t * u) ^ 2 = u * (t * (2 - t * u)) := by ring
  have hy_lo : (5 / 8 : ℝ) * u ≤ u * (t * (2 - t * u)) := by nlinarith
  have hy_hi : u * (t * (2 - t * u)) ≤ 4 * u := by nlinarith
  have hy_le1 : u * (t * (2 - t * u)) ≤ 1 := by
    rw [← hy_eq]
    nlinarith [sq_nonneg (1 - t * u)]
  have hy_pos : 0 < u * (t * (2 - t * u)) := by nlinarith
  have hlog : 1 ≤ Real.log (Real.exp 1 / (u * (t * (2 - t * u)))) := by
    have hdiv : Real.exp 1 ≤ Real.exp 1 / (u * (t * (2 - t * u))) := by
      rw [le_div_iff₀ hy_pos]
      nlinarith [Real.exp_pos 1]
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (Real.exp 1 / (u * (t * (2 - t * u)))) := Real.log_le_log (Real.exp_pos 1) hdiv
  exact ⟨hy_eq, h2_lo, h2_hi, hy_lo, hy_hi, hy_le1, hlog⟩

private lemma mid_t_log_upper_of_inv_le {t u s : ℝ} (ht1 : 1 / 2 < t) (ht2 : t < 2)
    (hs : 100 ≤ |s|) (hu_lo : |s|⁻¹ ≤ u) (hu_hi : u ≤ 1 / t - 1 / 2) :
    Real.log (Real.exp 1 / (u * (t * (2 - t * u)))) ≤ 2 * Real.log (Real.exp 1 + |s|) := by
  have hs_pos : 0 < |s| := by linarith
  have hu0 : 0 < u := lt_of_lt_of_le (inv_pos.mpr hs_pos) hu_lo
  obtain ⟨_, _, _, hy_lo, _, _, _⟩ := mid_t_y_bounds ht1 ht2 hu0 hu_hi
  have hy_pos : 0 < u * (t * (2 - t * u)) := by linarith
  have hy_ge : (5 / 8 : ℝ) * |s|⁻¹ ≤ u * (t * (2 - t * u)) := by
    calc (5 / 8 : ℝ) * |s|⁻¹ ≤ (5 / 8 : ℝ) * u := by linarith
      _ ≤ u * (t * (2 - t * u)) := hy_lo
  have hdiv : Real.exp 1 / (u * (t * (2 - t * u))) ≤ (Real.exp 1 + |s|) ^ 2 := by
    rw [div_le_iff₀ hy_pos]
    have h1 : Real.exp 1 ≤ (5 / 8 : ℝ) * |s|⁻¹ * (Real.exp 1 + |s|) ^ 2 := by
      have hmul : Real.exp 1 * |s| ≤ (5 / 8 : ℝ) * (Real.exp 1 + |s|) ^ 2 := by
        nlinarith [exp_one_le_four, Real.exp_pos 1]
      have h2 := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr (le_of_lt hs_pos))
      have hlhs : |s|⁻¹ * (Real.exp 1 * |s|) = Real.exp 1 := by
        rw [mul_comm (Real.exp 1), ← mul_assoc, inv_mul_cancel₀ (ne_of_gt hs_pos), one_mul]
      linarith
    have hsq_nn : 0 ≤ (Real.exp 1 + |s|) ^ 2 := sq_nonneg _
    nlinarith
  calc Real.log (Real.exp 1 / (u * (t * (2 - t * u))))
      ≤ Real.log ((Real.exp 1 + |s|) ^ 2) :=
        Real.log_le_log (div_pos (Real.exp_pos 1) hy_pos) hdiv
    _ = 2 * Real.log (Real.exp 1 + |s|) := by rw [Real.log_pow]; norm_num

private lemma mid_t_log_lower_of_le_sqrt_inv {t u s : ℝ} (ht1 : 1 / 2 < t) (ht2 : t < 2)
    (hs : 100 ≤ |s|) (hu0 : 0 < u) (hu_le : u ≤ |s| ^ (-(1 / 2 : ℝ))) (hu_hi : u ≤ 1 / t - 1 / 2) :
    (1 / 4 : ℝ) * Real.log (Real.exp 1 + |s|) ≤ Real.log (Real.exp 1 / (u * (t * (2 - t * u)))) := by
  have hs_pos : 0 < |s| := by linarith
  obtain ⟨_, _, _, hy_lo, hy_hi, _, _⟩ := mid_t_y_bounds ht1 ht2 hu0 hu_hi
  have hy_pos : 0 < u * (t * (2 - t * u)) := by linarith
  have hy_le : u * (t * (2 - t * u)) ≤ 4 * |s| ^ (-(1 / 2 : ℝ)) := by linarith
  have he_ge : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h1 : Real.exp 1 + |s| ≤ (Real.exp 1 / (u * (t * (2 - t * u)))) ^ 4 := by
    have hbase : (1 / 2 : ℝ) * |s| ^ (1 / 2 : ℝ) ≤ Real.exp 1 / (u * (t * (2 - t * u))) := by
      rw [le_div_iff₀ hy_pos]
      have hcancel : |s| ^ (1 / 2 : ℝ) * |s| ^ (-(1 / 2 : ℝ)) = 1 := by
        rw [← Real.rpow_add hs_pos, add_neg_cancel, Real.rpow_zero]
      have hprod : (1 / 2 : ℝ) * |s| ^ (1 / 2 : ℝ) * (4 * |s| ^ (-(1 / 2 : ℝ))) = 2 := by
        calc (1 / 2 : ℝ) * |s| ^ (1 / 2 : ℝ) * (4 * |s| ^ (-(1 / 2 : ℝ)))
            = 2 * (|s| ^ (1 / 2 : ℝ) * |s| ^ (-(1 / 2 : ℝ))) := by ring
          _ = 2 := by rw [hcancel, mul_one]
      have hnn : 0 ≤ (1 / 2 : ℝ) * |s| ^ (1 / 2 : ℝ) := by positivity
      nlinarith
    have hpow4 : ((1 / 2 : ℝ) * |s| ^ (1 / 2 : ℝ)) ^ 4 ≤ (Real.exp 1 / (u * (t * (2 - t * u)))) ^ 4 :=
      pow_le_pow_left₀ (by positivity) hbase 4
    have hsq : (|s| ^ (1 / 2 : ℝ)) ^ 2 = |s| := by
      rw [sq, ← Real.rpow_add hs_pos, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one]
    have hlhs : ((1 / 2 : ℝ) * |s| ^ (1 / 2 : ℝ)) ^ 4 = (1 / 16 : ℝ) * |s| ^ 2 := by
      calc ((1 / 2 : ℝ) * |s| ^ (1 / 2 : ℝ)) ^ 4
          = (1 / 16 : ℝ) * ((|s| ^ (1 / 2 : ℝ)) ^ 2) ^ 2 := by ring
        _ = (1 / 16 : ℝ) * |s| ^ 2 := by rw [hsq]
    rw [hlhs] at hpow4
    nlinarith [exp_one_le_four]
  have hlog := Real.log_le_log (by linarith [Real.exp_pos 1]) h1
  rw [Real.log_pow] at hlog
  push_cast at hlog
  linarith

private lemma mid_t_log_lower_of_le_two_div {t u s : ℝ} (ht1 : 1 / 2 < t) (ht2 : t < 2)
    (hs : 100 ≤ |s|) (hu0 : 0 < u) (hu_le : u ≤ 2 / |s|) (hu_hi : u ≤ 1 / t - 1 / 2) :
    (1 / 2 : ℝ) * Real.log (Real.exp 1 + |s|) ≤ Real.log (Real.exp 1 / (u * (t * (2 - t * u)))) := by
  have hs_pos : 0 < |s| := by linarith
  obtain ⟨_, _, _, hy_lo, hy_hi, _, _⟩ := mid_t_y_bounds ht1 ht2 hu0 hu_hi
  have hy_pos : 0 < u * (t * (2 - t * u)) := by linarith
  have hy_le : u * (t * (2 - t * u)) ≤ 8 / |s| := by
    have h4 : 4 * u ≤ 4 * (2 / |s|) := by linarith
    have h8 : 4 * (2 / |s|) = 8 / |s| := by ring
    linarith
  have he_ge : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hbase : (1 / 4 : ℝ) * |s| ≤ Real.exp 1 / (u * (t * (2 - t * u))) := by
    rw [le_div_iff₀ hy_pos]
    have hprod : (1 / 4 : ℝ) * |s| * (8 / |s|) = 2 := by
      calc (1 / 4 : ℝ) * |s| * (8 / |s|)
          = 2 * (|s| * |s|⁻¹) := by rw [div_eq_mul_inv]; ring
        _ = 2 := by rw [mul_inv_cancel₀ (ne_of_gt hs_pos), mul_one]
    have hnn : 0 ≤ (1 / 4 : ℝ) * |s| := by positivity
    nlinarith
  have hpow2 : ((1 / 4 : ℝ) * |s|) ^ 2 ≤ (Real.exp 1 / (u * (t * (2 - t * u)))) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hbase 2
  have h1 : Real.exp 1 + |s| ≤ (Real.exp 1 / (u * (t * (2 - t * u)))) ^ 2 := by
    nlinarith [exp_one_le_four]
  have hlog := Real.log_le_log (by linarith [Real.exp_pos 1]) h1
  rw [Real.log_pow] at hlog
  push_cast at hlog
  linarith

private lemma ePhase_add (x y : ℝ) : ePhase (x + y) = ePhase x * ePhase y := by
  unfold ePhase
  rw [← Complex.exp_add]
  congr 1
  push_cast; ring

private lemma continuous_ePhase_mul (s : ℝ) : Continuous (fun y : ℝ => ePhase (s * y)) := by
  have heq : (fun y : ℝ => ePhase (s * y)) =
      fun y : ℝ => Complex.exp ((2 * Real.pi * Complex.I * (s : ℂ)) * (y : ℂ)) := by
    ext y; unfold ePhase; congr 1; push_cast; ring
  rw [heq]
  exact Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)

private lemma natCast_le_infty (n : ℕ) : ((n : ℕ) : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) := by
  exact_mod_cast (le_top : (n : ℕ∞) ≤ ⊤)

private lemma contDiff_infty_deriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : ℝ → F} (hg : ContDiff ℝ (∞ : WithTop ℕ∞) g) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (deriv g) :=
  (ContinuousLinearMap.apply ℝ F (1 : ℝ)).contDiff.comp
    (hg.fderiv_right (by exact_mod_cast (le_top : (⊤ : ℕ∞) + 1 ≤ ⊤)))

private lemma contDiffOn_infty_deriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : ℝ → F} {U : Set ℝ} (hU : IsOpen U) (hg : ContDiffOn ℝ (∞ : WithTop ℕ∞) g U) :
    ContDiffOn ℝ (∞ : WithTop ℕ∞) (deriv g) U := by
  intro x hx
  have h1 : ContDiffAt ℝ (∞ : WithTop ℕ∞) g x := hg.contDiffAt (hU.mem_nhds hx)
  have h2 : ContDiffAt ℝ (∞ : WithTop ℕ∞) (fderiv ℝ g) x :=
    h1.fderiv_right (by exact_mod_cast (le_top : (⊤ : ℕ∞) + 1 ≤ ⊤))
  exact ((ContinuousLinearMap.apply ℝ F (1 : ℝ)).contDiff.contDiffAt.comp x h2).contDiffWithinAt

private lemma contDiff_infty_iteratedDeriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] :
    ∀ (n : ℕ) {f : ℝ → F}, ContDiff ℝ (∞ : WithTop ℕ∞) f →
      ContDiff ℝ (∞ : WithTop ℕ∞) (iteratedDeriv n f)
  | 0, f, hf => by simpa [iteratedDeriv_zero] using hf
  | n + 1, f, hf => by
    rw [iteratedDeriv_succ']
    exact contDiff_infty_iteratedDeriv n (contDiff_infty_deriv hf)

private lemma contDiffOn_rpow_pos {n : WithTop ℕ∞} {f : ℝ → ℝ} {s : Set ℝ} {r : ℝ}
    (hf : ContDiffOn ℝ n f s) (hpos : ∀ x ∈ s, 0 < f x) :
    ContDiffOn ℝ n (fun x => (f x) ^ r) s := by
  refine (Real.contDiff_exp.comp_contDiffOn
    ((hf.log fun x hx => ne_of_gt (hpos x hx)).mul (contDiffOn_const (c := r)))).congr ?_
  intro x hx
  exact Real.rpow_def_of_pos (hpos x hx) r

private lemma eventuallyEq_iteratedDeriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : ℝ → F} : ∀ (n : ℕ) {x : ℝ}, f =ᶠ[nhds x] g →
    iteratedDeriv n f x = iteratedDeriv n g x
  | 0, x, h => by simpa [iteratedDeriv_zero] using h.eq_of_nhds
  | n + 1, x, h => by
    rw [iteratedDeriv_succ', iteratedDeriv_succ']
    exact eventuallyEq_iteratedDeriv n h.deriv

private lemma iteratedDeriv_zero_of_eventuallyEq_zero
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → F} {x : ℝ} (h : f =ᶠ[nhds x] fun _ => (0 : F)) (n : ℕ) :
    iteratedDeriv n f x = 0 := by
  rw [eventuallyEq_iteratedDeriv n h]
  have h0 : ∀ (m : ℕ) (y : ℝ), iteratedDeriv m (fun _ : ℝ => (0 : F)) y = 0 := by
    intro m
    induction m with
    | zero => intro y; simp [iteratedDeriv_zero]
    | succ m ih =>
      intro y
      rw [iteratedDeriv_succ']
      have hd : deriv (fun _ : ℝ => (0 : F)) = fun _ => (0 : F) := by
        ext z; exact deriv_const z (0 : F)
      rw [hd]
      exact ih y
  exact h0 n x

private lemma iteratedDeriv_const_mul_on
    {𝕜' : Type*} [NontriviallyNormedField 𝕜'] [NormedAlgebra ℝ 𝕜']
    {U : Set ℝ} (hU : IsOpen U) (c : 𝕜') :
    ∀ (n : ℕ) {f : ℝ → 𝕜'}, ContDiffOn ℝ (∞ : WithTop ℕ∞) f U → ∀ x ∈ U,
      iteratedDeriv n (fun y => c * f y) x = c * iteratedDeriv n f x
  | 0, f, _, x, _ => by simp [iteratedDeriv_zero]
  | n + 1, f, hf, x, hx => by
    rw [iteratedDeriv_succ', iteratedDeriv_succ']
    have heq : deriv (fun y => c * f y) =ᶠ[nhds x] fun y => c * deriv f y := by
      filter_upwards [hU.mem_nhds hx] with y hy
      have hd : DifferentiableAt ℝ f y := (hf.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)
      exact (hd.hasDerivAt.const_mul c).deriv
    rw [eventuallyEq_iteratedDeriv n heq]
    exact iteratedDeriv_const_mul_on hU c n (contDiffOn_infty_deriv hU hf) x hx

private lemma iteratedDeriv_add_on {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set ℝ} (hU : IsOpen U) :
    ∀ (n : ℕ) {f g : ℝ → F}, ContDiffOn ℝ (∞ : WithTop ℕ∞) f U →
      ContDiffOn ℝ (∞ : WithTop ℕ∞) g U → ∀ x ∈ U,
      iteratedDeriv n (fun y => f y + g y) x = iteratedDeriv n f x + iteratedDeriv n g x
  | 0, f, g, _, _, x, _ => by simp [iteratedDeriv_zero]
  | n + 1, f, g, hf, hg, x, hx => by
    rw [iteratedDeriv_succ', iteratedDeriv_succ', iteratedDeriv_succ']
    have heq : deriv (fun y => f y + g y) =ᶠ[nhds x] fun y => deriv f y + deriv g y := by
      filter_upwards [hU.mem_nhds hx] with y hy
      have hdf := (hf.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)
      have hdg := (hg.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)
      exact (hdf.hasDerivAt.add hdg.hasDerivAt).deriv
    rw [eventuallyEq_iteratedDeriv n heq]
    exact iteratedDeriv_add_on hU n (contDiffOn_infty_deriv hU hf) (contDiffOn_infty_deriv hU hg) x hx

private lemma hasDerivAt_ofReal_comp {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun y : ℝ => (f y : ℂ)) (f' : ℂ) x := by
  simpa [Function.comp_def, Complex.real_smul] using
    (Complex.ofRealCLM.hasDerivAt (x := f x)).scomp x hf

private lemma iteratedDeriv_ofReal_on {U : Set ℝ} (hU : IsOpen U) :
    ∀ (n : ℕ) {f : ℝ → ℝ}, ContDiffOn ℝ (∞ : WithTop ℕ∞) f U → ∀ x ∈ U,
      iteratedDeriv n (fun y => (f y : ℂ)) x = ((iteratedDeriv n f x : ℝ) : ℂ)
  | 0, f, _, x, _ => by simp [iteratedDeriv_zero]
  | n + 1, f, hf, x, hx => by
    rw [iteratedDeriv_succ', iteratedDeriv_succ']
    have heq : deriv (fun y => (f y : ℂ)) =ᶠ[nhds x] fun y => ((deriv f y : ℝ) : ℂ) := by
      filter_upwards [hU.mem_nhds hx] with y hy
      have hdf := (hf.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)
      exact (hasDerivAt_ofReal_comp hdf.hasDerivAt).deriv
    rw [eventuallyEq_iteratedDeriv n heq]
    exact iteratedDeriv_ofReal_on hU n (contDiffOn_infty_deriv hU hf) x hx

private lemma iteratedDeriv_comp_sub_left {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (a : ℝ) : ∀ (n : ℕ) {f : ℝ → F}, ContDiff ℝ (∞ : WithTop ℕ∞) f → ∀ x : ℝ,
    iteratedDeriv n (fun y => f (a - y)) x = ((-1 : ℝ) ^ n) • iteratedDeriv n f (a - x)
  | 0, f, _, x => by simp [iteratedDeriv_zero]
  | n + 1, f, hf, x => by
    rw [iteratedDeriv_succ', iteratedDeriv_succ']
    have heq : deriv (fun y => f (a - y)) = fun y => (-1 : ℝ) • deriv f (a - y) := by
      ext y
      have h1 : HasDerivAt (fun z : ℝ => a - z) (-1 : ℝ) y := by
        simpa using (hasDerivAt_id y).const_sub a
      have h2 : HasDerivAt f (deriv f (a - y)) (a - y) :=
        (hf.differentiable (by simp) (a - y)).hasDerivAt
      have hcomp : HasDerivAt (fun z : ℝ => f (a - z)) ((-1 : ℝ) • deriv f (a - y)) y :=
        h2.scomp y h1
      exact hcomp.deriv
    rw [heq]
    have hsmul : ∀ (m : ℕ) (g : ℝ → F), ContDiff ℝ (∞ : WithTop ℕ∞) g → ∀ y : ℝ,
        iteratedDeriv m (fun z => (-1 : ℝ) • g z) y = (-1 : ℝ) • iteratedDeriv m g y := by
      intro m
      induction m with
      | zero => intro g _ y; simp [iteratedDeriv_zero]
      | succ m ihm =>
        intro g hg y
        rw [iteratedDeriv_succ', iteratedDeriv_succ']
        have hd : deriv (fun z => (-1 : ℝ) • g z) = fun z => (-1 : ℝ) • deriv g z := by
          ext z
          exact ((hg.differentiable (by simp) z).hasDerivAt.const_smul (-1 : ℝ)).deriv
        rw [hd]
        exact ihm (deriv g) (contDiff_infty_deriv hg) y
    have hcomp : ContDiff ℝ (∞ : WithTop ℕ∞) (fun y => deriv f (a - y)) :=
      (contDiff_infty_deriv hf).comp (contDiff_const.sub contDiff_id)
    rw [hsmul n _ hcomp x, iteratedDeriv_comp_sub_left a n (contDiff_infty_deriv hf) x,
      smul_smul, pow_succ']

private lemma iteratedDeriv_mul_bound_of_rpow
    {U : Set ℝ} (hU : IsOpen U) {f g : ℝ → ℝ}
    (hf : ContDiffOn ℝ (∞ : WithTop ℕ∞) f U)
    (hg : ContDiffOn ℝ (∞ : WithTop ℕ∞) g U)
    {u : ℝ} (hu : u ∈ U) (hu_pos : 0 < u)
    {n : ℕ} {A B a₁ a₂ : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hf_bd : ∀ i ≤ n, |iteratedDeriv i f u| ≤ A * u ^ (a₁ - (i : ℝ)))
    (hg_bd : ∀ j ≤ n, |iteratedDeriv j g u| ≤ B * u ^ (a₂ - (j : ℝ))) :
    |iteratedDeriv n (fun v => f v * g v) u| ≤
      ((2 : ℝ) ^ n * A * B) * u ^ ((a₁ + a₂) - (n : ℝ)) := by
  have hf_at : ContDiffAt ℝ n f u := (hf.contDiffAt (hU.mem_nhds hu)).of_le (natCast_le_infty n)
  have hg_at : ContDiffAt ℝ n g u := (hg.contDiffAt (hU.mem_nhds hu)).of_le (natCast_le_infty n)
  rw [iteratedDeriv_fun_mul hf_at hg_at]
  calc |∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * iteratedDeriv i f u * iteratedDeriv (n - i) g u|
      ≤ ∑ i ∈ Finset.range (n + 1), |(n.choose i : ℝ) * iteratedDeriv i f u * iteratedDeriv (n - i) g u| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (A * B * u ^ ((a₁ + a₂) - (n : ℝ))) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [abs_mul, abs_mul, Nat.abs_cast]
        have h1 := hf_bd i hin
        have h2 := hg_bd (n - i) (Nat.sub_le n i)
        have hexp : (a₁ - (i : ℝ)) + (a₂ - ((n - i : ℕ) : ℝ)) = (a₁ + a₂) - (n : ℝ) := by
          rw [Nat.cast_sub hin]; ring
        have hprod : |iteratedDeriv i f u| * |iteratedDeriv (n - i) g u| ≤
            A * B * u ^ ((a₁ + a₂) - (n : ℝ)) := by
          calc |iteratedDeriv i f u| * |iteratedDeriv (n - i) g u|
              ≤ (A * u ^ (a₁ - (i : ℝ))) * (B * u ^ (a₂ - ((n - i : ℕ) : ℝ))) :=
                mul_le_mul h1 h2 (abs_nonneg _) (mul_nonneg hA (Real.rpow_nonneg (le_of_lt hu_pos) _))
            _ = A * B * (u ^ (a₁ - (i : ℝ)) * u ^ (a₂ - ((n - i : ℕ) : ℝ))) := by ring
            _ = A * B * u ^ ((a₁ + a₂) - (n : ℝ)) := by rw [← Real.rpow_add hu_pos, hexp]
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hprod (Nat.cast_nonneg _)
    _ = (∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ)) * (A * B * u ^ ((a₁ + a₂) - (n : ℝ))) := by
        rw [← Finset.sum_mul]
    _ = ((2 : ℝ) ^ n * A * B) * u ^ ((a₁ + a₂) - (n : ℝ)) := by
        have hch : (∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ)) = (2 : ℝ) ^ n := by
          exact_mod_cast Nat.sum_range_choose n
        rw [hch]; ring

private lemma hasDerivAt_cexp_real_parts {a b : ℝ → ℝ} {a' b' x : ℝ}
    (ha : HasDerivAt a a' x) (hb : HasDerivAt b b' x) :
    HasDerivAt (fun y : ℝ => Complex.exp ((a y : ℂ) + (b y : ℂ) * Complex.I))
      (((a' : ℂ) + (b' : ℂ) * Complex.I) * Complex.exp ((a x : ℂ) + (b x : ℂ) * Complex.I)) x := by
  have heq : (fun y : ℝ => Complex.exp ((a y : ℂ) + (b y : ℂ) * Complex.I)) =
      fun y : ℝ => ((Real.exp (a y) * Real.cos (b y) : ℝ) : ℂ) +
        ((Real.exp (a y) * Real.sin (b y) : ℝ) : ℂ) * Complex.I := by
    ext y
    rw [Complex.exp_add, ← Complex.ofReal_exp, Complex.exp_mul_I, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin]
    push_cast; ring
  have hre : HasDerivAt (fun y => Real.exp (a y) * Real.cos (b y))
      (Real.exp (a x) * a' * Real.cos (b x) + Real.exp (a x) * (-Real.sin (b x) * b')) x := by
    have h1 : HasDerivAt (fun y => Real.exp (a y)) (Real.exp (a x) * a') x :=
      (Real.hasDerivAt_exp (a x)).comp x ha
    have h2 : HasDerivAt (fun y => Real.cos (b y)) (-Real.sin (b x) * b') x :=
      (Real.hasDerivAt_cos (b x)).comp x hb
    exact h1.mul h2
  have him : HasDerivAt (fun y => Real.exp (a y) * Real.sin (b y))
      (Real.exp (a x) * a' * Real.sin (b x) + Real.exp (a x) * (Real.cos (b x) * b')) x := by
    have h1 : HasDerivAt (fun y => Real.exp (a y)) (Real.exp (a x) * a') x :=
      (Real.hasDerivAt_exp (a x)).comp x ha
    have h2 : HasDerivAt (fun y => Real.sin (b y)) (Real.cos (b x) * b') x :=
      (Real.hasDerivAt_sin (b x)).comp x hb
    exact h1.mul h2
  have hsum := (hasDerivAt_ofReal_comp hre).add ((hasDerivAt_ofReal_comp him).mul_const Complex.I)
  rw [heq]
  convert hsum using 1
  rw [Complex.exp_add, ← Complex.ofReal_exp, Complex.exp_mul_I, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin]
  push_cast; ring_nf; simp only [Complex.I_sq]; ring

private lemma hasDerivAt_ePhase_mul (s x : ℝ) :
    HasDerivAt (fun y : ℝ => ePhase (s * y))
      ((2 * Real.pi * Complex.I * (s : ℂ)) * ePhase (s * x)) x := by
  have ha : HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 x := hasDerivAt_const x 0
  have hb : HasDerivAt (fun y : ℝ => 2 * Real.pi * s * y) (2 * Real.pi * s) x := by
    simpa using (hasDerivAt_id x).const_mul (2 * Real.pi * s)
  have h := hasDerivAt_cexp_real_parts ha hb
  have heq : (fun y : ℝ => ePhase (s * y)) =
      fun y : ℝ => Complex.exp (((0 : ℝ) : ℂ) + ((2 * Real.pi * s * y : ℝ) : ℂ) * Complex.I) := by
    ext y; unfold ePhase; congr 1; push_cast; ring
  rw [heq, congrFun heq x]
  convert h using 1
  push_cast; ring

private lemma integral_ePhase_ibp {a b s : ℝ} (hs : s ≠ 0) :
    ∀ (N : ℕ) {g : ℝ → ℂ}, ContDiff ℝ (∞ : WithTop ℕ∞) g →
      (∀ k < N, iteratedDeriv k g a = 0 ∧ iteratedDeriv k g b = 0) →
      ∫ x in a..b, g x * ePhase (s * x) =
        (-(2 * Real.pi * Complex.I * (s : ℂ))⁻¹) ^ N *
          ∫ x in a..b, iteratedDeriv N g x * ePhase (s * x)
  | 0, g, _, _ => by simp [iteratedDeriv_zero]
  | N + 1, g, hg, hvan => by
    set c : ℂ := 2 * Real.pi * Complex.I * (s : ℂ)
    have hc : c ≠ 0 := by
      simp only [c, ne_eq, mul_eq_zero, OfNat.ofNat_ne_zero, Complex.ofReal_eq_zero,
        Real.pi_ne_zero, Complex.I_ne_zero, hs, or_self, not_false_eq_true]
    have hv : ∀ x ∈ uIcc a b, HasDerivAt (fun y => c⁻¹ * ePhase (s * y)) (ePhase (s * x)) x := by
      intro x _
      have h := (hasDerivAt_ePhase_mul s x).const_mul c⁻¹
      rwa [← mul_assoc, inv_mul_cancel₀ hc, one_mul] at h
    have hu : ∀ x ∈ uIcc a b, HasDerivAt g (deriv g x) x := fun x _ =>
      (hg.differentiable (by simp) x).hasDerivAt
    have hu' : IntervalIntegrable (deriv g) volume a b :=
      (contDiff_infty_deriv hg).continuous.intervalIntegrable a b
    have hv' : IntervalIntegrable (fun y => ePhase (s * y)) volume a b :=
      (continuous_ePhase_mul s).intervalIntegrable a b
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu' hv'
    have hga : g a = 0 := by simpa [iteratedDeriv_zero] using (hvan 0 (Nat.zero_lt_succ N)).1
    have hgb : g b = 0 := by simpa [iteratedDeriv_zero] using (hvan 0 (Nat.zero_lt_succ N)).2
    rw [hgb, hga, zero_mul, zero_mul, sub_self, zero_sub] at hibp
    have hpull : ∫ x in a..b, deriv g x * (c⁻¹ * ePhase (s * x)) =
        c⁻¹ * ∫ x in a..b, deriv g x * ePhase (s * x) := by
      rw [← intervalIntegral.integral_const_mul]
      congr 1; ext x; ring
    rw [hpull] at hibp
    have hvan' : ∀ k < N, iteratedDeriv k (deriv g) a = 0 ∧ iteratedDeriv k (deriv g) b = 0 := by
      intro k hk
      rw [← iteratedDeriv_succ']
      exact hvan (k + 1) (Nat.succ_lt_succ hk)
    have hih := integral_ePhase_ibp hs N (contDiff_infty_deriv hg) hvan'
    have hrew : (fun x => iteratedDeriv N (deriv g) x * ePhase (s * x)) =
        fun x => iteratedDeriv (N + 1) g x * ePhase (s * x) := by
      ext x; rw [iteratedDeriv_succ']
    rw [hrew] at hih
    calc ∫ x in a..b, g x * ePhase (s * x)
        = (-c⁻¹) * ∫ x in a..b, deriv g x * ePhase (s * x) := by rw [hibp]; ring
      _ = (-c⁻¹) * ((-c⁻¹) ^ N * ∫ x in a..b, iteratedDeriv (N + 1) g x * ePhase (s * x)) := by
          rw [hih]
      _ = (-c⁻¹) ^ (N + 1) * ∫ x in a..b, iteratedDeriv (N + 1) g x * ePhase (s * x) := by
          rw [pow_succ', mul_assoc]

private lemma norm_integral_ePhase_ibp_le {a b s : ℝ} (hab : a ≤ b) (hs : s ≠ 0)
    (N : ℕ) {g : ℝ → ℂ} (hg : ContDiff ℝ (∞ : WithTop ℕ∞) g)
    (hvan : ∀ k < N, iteratedDeriv k g a = 0 ∧ iteratedDeriv k g b = 0) :
    ‖∫ x in a..b, g x * ePhase (s * x)‖ ≤
      ((2 * Real.pi * |s|) ^ N)⁻¹ * ∫ x in a..b, ‖iteratedDeriv N g x‖ := by
  rw [integral_ePhase_ibp hs N hg hvan, norm_mul, norm_pow, norm_neg, norm_inv]
  have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
  have hnorm_c : ‖(2 * (Real.pi : ℂ) * Complex.I * (s : ℂ))‖ = 2 * Real.pi * |s| := by
    rw [norm_mul, norm_mul, norm_mul, h2, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm_c, inv_pow]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc ‖∫ x in a..b, iteratedDeriv N g x * ePhase (s * x)‖
      ≤ ∫ x in a..b, ‖iteratedDeriv N g x * ePhase (s * x)‖ :=
        intervalIntegral.norm_integral_le_integral_norm hab
    _ = ∫ x in a..b, ‖iteratedDeriv N g x‖ := by
        congr 1; ext x; rw [norm_mul, norm_ePhase, mul_one]

private def mSmooth (d : ℕ) (p b r : ℝ) : ℂ :=
  (((1 - r ^ 2) ^ alphaBR d p *
    (Real.log (Real.exp 1 / (1 - r ^ 2))) ^ (-b) : ℝ) : ℂ)

private lemma contDiffOn_mSmooth (d : ℕ) (p b : ℝ) :
    ContDiffOn ℝ (∞ : WithTop ℕ∞) (mSmooth d p b) (Ioo (-1 : ℝ) 1) := by
  have h1 : ContDiffOn ℝ (∞ : WithTop ℕ∞) (fun r : ℝ => 1 - r ^ 2) (Ioo (-1 : ℝ) 1) :=
    contDiffOn_const.sub (contDiffOn_id.pow 2)
  have h1_pos : ∀ r ∈ Ioo (-1 : ℝ) 1, 0 < 1 - r ^ 2 := by
    intro r hr; nlinarith [hr.1, hr.2]
  have hp1 : ContDiffOn ℝ (∞ : WithTop ℕ∞) (fun r : ℝ => (1 - r ^ 2) ^ alphaBR d p) (Ioo (-1 : ℝ) 1) :=
    contDiffOn_rpow_pos h1 h1_pos
  have hdiv : ContDiffOn ℝ (∞ : WithTop ℕ∞) (fun r : ℝ => Real.exp 1 / (1 - r ^ 2)) (Ioo (-1 : ℝ) 1) :=
    contDiffOn_const.div h1 fun r hr => ne_of_gt (h1_pos r hr)
  have hlog : ContDiffOn ℝ (∞ : WithTop ℕ∞)
      (fun r : ℝ => Real.log (Real.exp 1 / (1 - r ^ 2))) (Ioo (-1 : ℝ) 1) :=
    hdiv.log fun r hr => ne_of_gt (div_pos (Real.exp_pos 1) (h1_pos r hr))
  have hlog_pos : ∀ r ∈ Ioo (-1 : ℝ) 1, 0 < Real.log (Real.exp 1 / (1 - r ^ 2)) := by
    intro r hr
    have hpos := h1_pos r hr
    have hle : 1 - r ^ 2 ≤ 1 := by nlinarith [sq_nonneg r]
    have hge : Real.exp 1 ≤ Real.exp 1 / (1 - r ^ 2) := by
      rw [le_div_iff₀ hpos]; nlinarith [Real.exp_pos 1]
    have hge1 : 1 ≤ Real.log (Real.exp 1 / (1 - r ^ 2)) := by
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log (Real.exp 1 / (1 - r ^ 2)) := Real.log_le_log (Real.exp_pos 1) hge
    linarith
  have hp2 : ContDiffOn ℝ (∞ : WithTop ℕ∞)
      (fun r : ℝ => (Real.log (Real.exp 1 / (1 - r ^ 2))) ^ (-b)) (Ioo (-1 : ℝ) 1) :=
    contDiffOn_rpow_pos hlog hlog_pos
  exact Complex.ofRealCLM.contDiff.comp_contDiffOn (hp1.mul hp2)

private def cutUnit : ContDiffBump (0 : ℝ) where
  rIn := 7 / 8
  rOut := 15 / 16
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

private def mGlobal (d : ℕ) (p b r : ℝ) : ℂ :=
  if |r| < 1 then ((cutUnit r : ℝ) : ℂ) * mSmooth d p b r else 0

private lemma contDiff_mGlobal (d : ℕ) (p b : ℝ) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (mGlobal d p b) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : |x| < 1
  · have hmem : x ∈ Ioo (-1 : ℝ) 1 := abs_lt.mp hx
    have hcd : ContDiffOn ℝ (∞ : WithTop ℕ∞)
        (fun r => ((cutUnit r : ℝ) : ℂ) * mSmooth d p b r) (Ioo (-1 : ℝ) 1) :=
      (Complex.ofRealCLM.contDiff.comp cutUnit.contDiff).contDiffOn.mul (contDiffOn_mSmooth d p b)
    refine (hcd.contDiffAt (isOpen_Ioo.mem_nhds hmem)).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds hmem] with y hy
    unfold mGlobal
    rw [if_pos (abs_lt.mpr hy)]
  · push_neg at hx
    have hopen : IsOpen {y : ℝ | (15 / 16 : ℝ) < |y|} :=
      isOpen_lt continuous_const continuous_abs
    have hmem : x ∈ {y : ℝ | (15 / 16 : ℝ) < |y|} := by
      show (15 / 16 : ℝ) < |x|; linarith
    refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds hmem] with y hy
    unfold mGlobal
    split_ifs with hy1
    · have hdist : cutUnit.rOut ≤ dist y 0 := by
        rw [Real.dist_eq, sub_zero]
        exact le_of_lt hy
      rw [cutUnit.zero_of_le_dist hdist]
      simp
    · rfl

private lemma kappa1D_upper_bound_small_t
    {d : ℕ} (hd : 3 ≤ d) {p : ℝ} (hp1 : 1 < p) (hpc : p < pCrit d) (b : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Ioc (0 : ℝ) (1 / 2 : ℝ), ∀ s : ℝ, 10 < |s| →
      ‖kappa1D bumpPhi (dampedBochnerRiesz d p b) t s‖ ≤
        C * (1 + |s|) ^ (-1 - alphaBR d p) * (Real.log (Real.exp 1 + |s|)) ^ (-b) := by
  have hα : 0 < alphaBR d p := alphaBR_pos hd hp1 hpc
  set N : ℕ := Nat.ceil (1 + alphaBR d p + max b 0)
  have hN_ge : 1 + alphaBR d p + max b 0 ≤ (N : ℝ) := Nat.le_ceil _
  have hbound_phi : ∀ i : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ ρ ∈ Icc (1 / 4 : ℝ) (7 / 4 : ℝ),
      ‖iteratedDeriv i bumpPhi ρ‖ ≤ B := by
    intro i
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (contDiff_infty_iteratedDeriv i bumpPhi_contDiff).continuous.continuousOn
    exact ⟨max B 0, le_max_right _ _, fun ρ hρ => le_trans (hB ρ hρ) (le_max_left _ _)⟩
  have hbound_m : ∀ j : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ r ∈ Icc (0 : ℝ) 1,
      ‖iteratedDeriv j (mGlobal d p b) r‖ ≤ M := by
    intro j
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (contDiff_infty_iteratedDeriv j (contDiff_mGlobal d p b)).continuous.continuousOn
    exact ⟨max M 0, le_max_right _ _, fun r hr => le_trans (hM r hr) (le_max_left _ _)⟩
  choose Bphi hBphi_nn hBphi using hbound_phi
  choose Bm hBm_nn hBm using hbound_m
  set Btot : ℝ := ∑ i ∈ Finset.range (N + 1), (N.choose i : ℝ) * Bphi i * Bm (N - i)
  have hBtot_nn : 0 ≤ Btot := Finset.sum_nonneg fun i _ =>
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hBphi_nn i)) (hBm_nn (N - i))
  set C : ℝ := ((2 * Real.pi) ^ N)⁻¹ * (3 / 2 * Btot + 1) * (2 : ℝ) ^ N * (4 : ℝ) ^ (max b 0)
  have hC_pos : 0 < C := by
    have hpi : 0 < 2 * Real.pi := by positivity
    positivity
  refine ⟨C, hC_pos, fun t ht s hs => ?_⟩
  have hs_ne : s ≠ 0 := fun h0 => by rw [h0, abs_zero] at hs; linarith
  set g : ℝ → ℂ := fun ρ => bumpPhi ρ * mGlobal d p b (t * ρ)
  have hg_cd : ContDiff ℝ (∞ : WithTop ℕ∞) g :=
    bumpPhi_contDiff.mul ((contDiff_mGlobal d p b).comp (contDiff_const.mul contDiff_id))
  have hg_eq : ∀ ρ : ℝ, bumpPhi ρ * dampedBochnerRiesz d p b (t * ρ) = g ρ := by
    intro ρ
    by_cases hρ : ρ ∈ Icc (1 / 2 : ℝ) (3 / 2 : ℝ)
    · have htr_pos : 0 < t * ρ := mul_pos ht.1 (by linarith [hρ.1])
      have htr_le : t * ρ ≤ 3 / 4 := by nlinarith [ht.1, ht.2, hρ.1, hρ.2]
      have hdamp : dampedBochnerRiesz d p b (t * ρ) = mSmooth d p b (t * ρ) := by
        unfold dampedBochnerRiesz mSmooth
        rw [if_pos ⟨le_of_lt htr_pos, by linarith⟩]
      have hglob : mGlobal d p b (t * ρ) = mSmooth d p b (t * ρ) := by
        unfold mGlobal
        have habs : |t * ρ| < 1 := by rw [abs_of_pos htr_pos]; linarith
        rw [if_pos habs]
        have hmem : t * ρ ∈ Metric.closedBall (0 : ℝ) cutUnit.rIn := by
          rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_pos htr_pos]
          change t * ρ ≤ 7 / 8
          linarith
        rw [cutUnit.one_of_mem_closedBall hmem]
        simp
      simp only [g, hdamp, hglob]
    · simp only [g, bumpPhi_eq_zero_of_not_mem hρ, zero_mul]
  have hkap : kappa1D bumpPhi (dampedBochnerRiesz d p b) t s =
      ∫ ρ in (1 / 4 : ℝ)..(7 / 4 : ℝ), g ρ * ePhase (s * ρ) := by
    unfold kappa1D
    rw [intervalIntegral.integral_of_le (by norm_num : (1 / 4 : ℝ) ≤ 7 / 4),
      ← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioc]
    congr 1; ext ρ
    by_cases hρ : ρ ∈ Icc (1 / 2 : ℝ) (3 / 2 : ℝ)
    · have h1 : ρ ∈ Ioi (0 : ℝ) := lt_of_lt_of_le (by norm_num) hρ.1
      have h2 : ρ ∈ Ioc (1 / 4 : ℝ) (7 / 4 : ℝ) := ⟨by linarith [hρ.1], by linarith [hρ.2]⟩
      rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2, hg_eq ρ]
    · have hg0 : g ρ = 0 := by simp [g, bumpPhi_eq_zero_of_not_mem hρ]
      simp [Set.indicator, hg_eq, hg0]
  have hvan : ∀ k < N, iteratedDeriv k g (1 / 4) = 0 ∧ iteratedDeriv k g (7 / 4) = 0 := by
    intro k _
    constructor
    · refine iteratedDeriv_zero_of_eventuallyEq_zero ?_ k
      filter_upwards [isOpen_Iio.mem_nhds (by norm_num : (1 / 4 : ℝ) ∈ Iio (1 / 2 : ℝ))] with ρ hρ
      have hnot : ρ ∉ Icc (1 / 2 : ℝ) (3 / 2 : ℝ) := fun h => not_le_of_gt hρ h.1
      simp [g, bumpPhi_eq_zero_of_not_mem hnot]
    · refine iteratedDeriv_zero_of_eventuallyEq_zero ?_ k
      filter_upwards [isOpen_Ioi.mem_nhds (by norm_num : (7 / 4 : ℝ) ∈ Ioi (3 / 2 : ℝ))] with ρ hρ
      have hnot : ρ ∉ Icc (1 / 2 : ℝ) (3 / 2 : ℝ) := fun h => not_le_of_gt hρ h.2
      simp [g, bumpPhi_eq_zero_of_not_mem hnot]
  have hderiv_bd : ∀ ρ ∈ Icc (1 / 4 : ℝ) (7 / 4 : ℝ), ‖iteratedDeriv N g ρ‖ ≤ Btot := by
    intro ρ hρ
    have hf_at : ContDiffAt ℝ N bumpPhi ρ :=
      bumpPhi_contDiff.contDiffAt.of_le (natCast_le_infty N)
    have hgm_cd : ContDiff ℝ (∞ : WithTop ℕ∞) (fun y => mGlobal d p b (t * y)) :=
      (contDiff_mGlobal d p b).comp (contDiff_const.mul contDiff_id)
    have hg_at : ContDiffAt ℝ N (fun y => mGlobal d p b (t * y)) ρ :=
      hgm_cd.contDiffAt.of_le (natCast_le_infty N)
    rw [show g = fun y => bumpPhi y * mGlobal d p b (t * y) from rfl,
      iteratedDeriv_fun_mul hf_at hg_at]
    calc ‖∑ i ∈ Finset.range (N + 1), (N.choose i : ℂ) * iteratedDeriv i bumpPhi ρ *
            iteratedDeriv (N - i) (fun y => mGlobal d p b (t * y)) ρ‖
        ≤ ∑ i ∈ Finset.range (N + 1), ‖(N.choose i : ℂ) * iteratedDeriv i bumpPhi ρ *
            iteratedDeriv (N - i) (fun y => mGlobal d p b (t * y)) ρ‖ :=
          norm_sum_le _ _
      _ ≤ Btot := by
          refine Finset.sum_le_sum fun i hi => ?_
          rw [norm_mul, norm_mul, Complex.norm_natCast]
          have hcomp : iteratedDeriv (N - i) (fun y => mGlobal d p b (t * y)) ρ =
              (t ^ (N - i) : ℝ) • iteratedDeriv (N - i) (mGlobal d p b) (t * ρ) :=
            congrFun (iteratedDeriv_comp_const_smul
              ((contDiff_mGlobal d p b).of_le (natCast_le_infty (N - i))) t) ρ
          rw [hcomp, norm_smul, Real.norm_eq_abs, abs_of_pos (pow_pos ht.1 _)]
          have ht_le1 : t ^ (N - i) ≤ 1 := pow_le_one₀ (le_of_lt ht.1) (by linarith [ht.2])
          have htr_mem : t * ρ ∈ Icc (0 : ℝ) 1 :=
            ⟨by nlinarith [ht.1, hρ.1], by nlinarith [ht.1, ht.2, hρ.1, hρ.2]⟩
          have h1 : ‖iteratedDeriv i bumpPhi ρ‖ ≤ Bphi i := hBphi i ρ hρ
          have h2 : t ^ (N - i) * ‖iteratedDeriv (N - i) (mGlobal d p b) (t * ρ)‖ ≤ Bm (N - i) := by
            have h3 := hBm (N - i) (t * ρ) htr_mem
            nlinarith [norm_nonneg (iteratedDeriv (N - i) (mGlobal d p b) (t * ρ))]
          have hprod : ‖iteratedDeriv i bumpPhi ρ‖ *
              (t ^ (N - i) * ‖iteratedDeriv (N - i) (mGlobal d p b) (t * ρ)‖) ≤
              Bphi i * Bm (N - i) :=
            mul_le_mul h1 h2 (mul_nonneg (pow_nonneg (le_of_lt ht.1) _) (norm_nonneg _)) (hBphi_nn i)
          calc (N.choose i : ℝ) * ‖iteratedDeriv i bumpPhi ρ‖ *
                (t ^ (N - i) * ‖iteratedDeriv (N - i) (mGlobal d p b) (t * ρ)‖)
              = (N.choose i : ℝ) * (‖iteratedDeriv i bumpPhi ρ‖ *
                  (t ^ (N - i) * ‖iteratedDeriv (N - i) (mGlobal d p b) (t * ρ)‖)) := by ring
            _ ≤ (N.choose i : ℝ) * (Bphi i * Bm (N - i)) :=
                mul_le_mul_of_nonneg_left hprod (Nat.cast_nonneg _)
            _ = (N.choose i : ℝ) * Bphi i * Bm (N - i) := by ring
  have hint_bd : ∫ ρ in (1 / 4 : ℝ)..(7 / 4 : ℝ), ‖iteratedDeriv N g ρ‖ ≤ 3 / 2 * Btot := by
    have hcont : Continuous (fun ρ => ‖iteratedDeriv N g ρ‖) :=
      (contDiff_infty_iteratedDeriv N hg_cd).continuous.norm
    calc ∫ ρ in (1 / 4 : ℝ)..(7 / 4 : ℝ), ‖iteratedDeriv N g ρ‖
        ≤ ∫ _ in (1 / 4 : ℝ)..(7 / 4 : ℝ), Btot :=
          intervalIntegral.integral_mono_on (by norm_num) (hcont.intervalIntegrable _ _)
            intervalIntegrable_const hderiv_bd
      _ = 3 / 2 * Btot := by
          rw [intervalIntegral.integral_const, smul_eq_mul]; norm_num
  have h1s_le : 1 + |s| ≤ 2 * |s| := by linarith
  have hpow_s : (|s| ^ N)⁻¹ ≤ (2 : ℝ) ^ N * (1 + |s|) ^ (-(N : ℝ)) := by
    have hs_pos : 0 < |s| := by linarith
    have h1s_pos : 0 < 1 + |s| := by positivity
    rw [Real.rpow_neg (le_of_lt h1s_pos), Real.rpow_natCast]
    have hpow_le : (1 + |s|) ^ N ≤ (2 : ℝ) ^ N * |s| ^ N := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (le_of_lt h1s_pos) h1s_le N
    have hdiv := inv_anti₀ (pow_pos h1s_pos N) hpow_le
    rw [mul_inv] at hdiv
    have hmul := mul_le_mul_of_nonneg_left hdiv (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) N)
    rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero N (by norm_num : (2 : ℝ) ≠ 0)), one_mul] at hmul
    exact hmul
  have hdecay : (1 + |s|) ^ (-(N : ℝ)) ≤
      (4 : ℝ) ^ (max b 0) * (1 + |s|) ^ (-1 - alphaBR d p) * (Real.log (Real.exp 1 + |s|)) ^ (-b) := by
    have h1s_ge : (1 : ℝ) ≤ 1 + |s| := by linarith [abs_nonneg s]
    have h1 : (1 + |s|) ^ (-(N : ℝ)) ≤ (1 + |s|) ^ (-1 - alphaBR d p + (-max b 0)) :=
      Real.rpow_le_rpow_of_exponent_le h1s_ge (by linarith)
    rw [Real.rpow_add (by positivity : (0 : ℝ) < 1 + |s|)] at h1
    have h2 := rpow_neg_max_le_log_rpow b (s := s)
    have hnn : 0 ≤ (1 + |s|) ^ (-1 - alphaBR d p) := Real.rpow_nonneg (by positivity) _
    calc (1 + |s|) ^ (-(N : ℝ))
        ≤ (1 + |s|) ^ (-1 - alphaBR d p) * (1 + |s|) ^ (-max b 0) := h1
      _ ≤ (1 + |s|) ^ (-1 - alphaBR d p) *
            ((4 : ℝ) ^ (max b 0) * (Real.log (Real.exp 1 + |s|)) ^ (-b)) :=
          mul_le_mul_of_nonneg_left h2 hnn
      _ = (4 : ℝ) ^ (max b 0) * (1 + |s|) ^ (-1 - alphaBR d p) * (Real.log (Real.exp 1 + |s|)) ^ (-b) := by
          ring
  have hibp := norm_integral_ePhase_ibp_le (by norm_num : (1 / 4 : ℝ) ≤ 7 / 4) hs_ne N hg_cd hvan
  rw [hkap]
  calc ‖∫ ρ in (1 / 4 : ℝ)..(7 / 4 : ℝ), g ρ * ePhase (s * ρ)‖
      ≤ ((2 * Real.pi * |s|) ^ N)⁻¹ * ∫ ρ in (1 / 4 : ℝ)..(7 / 4 : ℝ), ‖iteratedDeriv N g ρ‖ := hibp
    _ ≤ ((2 * Real.pi * |s|) ^ N)⁻¹ * (3 / 2 * Btot + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = ((2 * Real.pi) ^ N)⁻¹ * (3 / 2 * Btot + 1) * (|s| ^ N)⁻¹ := by
        rw [mul_pow, mul_inv]; ring
    _ ≤ ((2 * Real.pi) ^ N)⁻¹ * (3 / 2 * Btot + 1) * ((2 : ℝ) ^ N * (1 + |s|) ^ (-(N : ℝ))) :=
        mul_le_mul_of_nonneg_left hpow_s (by positivity)
    _ = ((2 * Real.pi) ^ N)⁻¹ * (3 / 2 * Btot + 1) * (2 : ℝ) ^ N * (1 + |s|) ^ (-(N : ℝ)) := by ring
    _ ≤ ((2 * Real.pi) ^ N)⁻¹ * (3 / 2 * Btot + 1) * (2 : ℝ) ^ N *
          ((4 : ℝ) ^ (max b 0) * (1 + |s|) ^ (-1 - alphaBR d p) *
            (Real.log (Real.exp 1 + |s|)) ^ (-b)) :=
        mul_le_mul_of_nonneg_left hdecay (by positivity)
    _ = C * (1 + |s|) ^ (-1 - alphaBR d p) * (Real.log (Real.exp 1 + |s|)) ^ (-b) := by
        simp only [C]; ring

private def zetaBump : ContDiffBump (0 : ℝ) where
  rIn := 1
  rOut := 2
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

private lemma zetaBump_eq_one {x : ℝ} (hx : |x| ≤ 1) : zetaBump x = 1 := by
  refine zetaBump.one_of_mem_closedBall ?_
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
  exact hx

private lemma zetaBump_eq_zero {x : ℝ} (hx : 2 ≤ |x|) : zetaBump x = 0 := by
  refine zetaBump.zero_of_le_dist ?_
  rw [Real.dist_eq, sub_zero]
  exact hx

private lemma iteratedDeriv_bumpReal_le_bound :
    ∀ (N : ℕ), ∃ B : ℝ, 0 < B ∧ ∀ k ≤ N, ∀ x : ℝ, |iteratedDeriv k bumpReal x| ≤ B
  | 0 => ⟨1, one_pos, fun k hk x => by
      have hk0 : k = 0 := Nat.le_zero.mp hk
      subst hk0
      rw [iteratedDeriv_zero, abs_of_nonneg bumpReal.nonneg]
      exact bumpReal.le_one⟩
  | N + 1 => by
    obtain ⟨B₀, hB₀, ih⟩ := iteratedDeriv_bumpReal_le_bound N
    obtain ⟨B₁, hB₁⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (contDiff_infty_iteratedDeriv (N + 1) bumpReal.contDiff).continuous.continuousOn
    refine ⟨max B₀ (max B₁ 1), lt_of_lt_of_le hB₀ (le_max_left _ _), fun k hk x => ?_⟩
    rcases Nat.le_succ_iff.mp hk with hle | rfl
    · exact le_trans (ih k hle x) (le_max_left _ _)
    · by_cases hx : x ∈ Icc (1 / 2 : ℝ) (3 / 2 : ℝ)
      · exact le_trans (by simpa [Real.norm_eq_abs] using hB₁ x hx)
          (le_trans (le_max_left _ _) (le_max_right _ _))
      · have h0 : iteratedDeriv (N + 1) bumpReal x = 0 := by
          by_cases hx1 : x < 1 / 2
          · refine iteratedDeriv_zero_of_eventuallyEq_zero ?_ (N + 1)
            filter_upwards [isOpen_Iio.mem_nhds hx1] with y hy
            refine bumpReal.zero_of_le_dist ?_
            rw [Real.dist_eq, abs_of_neg (by linarith [hy.out] : y - 1 < 0)]
            change (1 / 2 : ℝ) ≤ -(y - 1); linarith [hy.out]
          · push_neg at hx1
            have hx2 : 3 / 2 < x := by
              by_contra hle2; push_neg at hle2; exact hx ⟨hx1, hle2⟩
            refine iteratedDeriv_zero_of_eventuallyEq_zero ?_ (N + 1)
            filter_upwards [isOpen_Ioi.mem_nhds hx2] with y hy
            refine bumpReal.zero_of_le_dist ?_
            rw [Real.dist_eq, abs_of_pos (by linarith [hy.out] : 0 < y - 1)]
            change (1 / 2 : ℝ) ≤ y - 1; linarith [hy.out]
        rw [h0, abs_zero]
        exact le_of_lt (lt_of_lt_of_le hB₀ (le_max_left _ _))

private lemma iteratedDeriv_zetaBump_scale_le_bound :
    ∀ (N : ℕ), ∃ C : ℝ, 0 < C ∧ ∀ k ≤ N, ∀ s : ℝ, 1 ≤ |s| → ∀ u : ℝ, 0 < u →
      |iteratedDeriv k (fun v => 1 - zetaBump (|s| * v)) u| ≤ C * u ^ (-(k : ℝ))
  | 0 => ⟨1, one_pos, fun k hk s _ u _ => by
      have hk0 : k = 0 := Nat.le_zero.mp hk
      subst hk0
      rw [iteratedDeriv_zero, Nat.cast_zero, neg_zero, Real.rpow_zero, mul_one,
        abs_of_nonneg (by linarith [zetaBump.le_one (x := |s| * u)])]
      linarith [zetaBump.nonneg (x := |s| * u)]⟩
  | N + 1 => by
    obtain ⟨C₀, hC₀, ih⟩ := iteratedDeriv_zetaBump_scale_le_bound N
    obtain ⟨B₁, hB₁⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (contDiff_infty_iteratedDeriv (N + 1) zetaBump.contDiff).continuous.continuousOn
    set C₁ := (max B₁ 1) * (2 : ℝ) ^ (N + 1)
    have hC₁ : 0 < C₁ := mul_pos (lt_of_lt_of_le one_pos (le_max_right _ _)) (by positivity)
    refine ⟨max C₀ C₁, lt_of_lt_of_le hC₀ (le_max_left _ _), fun k hk s hs u hu => ?_⟩
    rcases Nat.le_succ_iff.mp hk with hle | rfl
    · exact le_trans (ih k hle s hs u hu)
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (le_of_lt hu) _))
    · have hs_pos : 0 < |s| := by linarith
      by_cases hlt : |s| * u < 1
      · have hu_mem : u ∈ Ioo (0 : ℝ) (1 / |s|) := ⟨hu, (lt_div_iff₀ hs_pos).mpr (by linarith)⟩
        have h0 : iteratedDeriv (N + 1) (fun v => 1 - zetaBump (|s| * v)) u = 0 := by
          refine iteratedDeriv_zero_of_eventuallyEq_zero ?_ (N + 1)
          filter_upwards [isOpen_Ioo.mem_nhds hu_mem] with v hv
          have hv1 : |(|s| * v)| ≤ 1 := by
            rw [abs_of_pos (mul_pos hs_pos hv.1)]
            exact le_of_lt ((lt_div_iff₀ hs_pos).mp hv.2 |> fun h => by linarith)
          rw [zetaBump_eq_one hv1, sub_self]
        rw [h0, abs_zero]
        exact mul_nonneg (le_of_lt (lt_of_lt_of_le hC₀ (le_max_left _ _)))
          (Real.rpow_nonneg (le_of_lt hu) _)
      · push_neg at hlt
        by_cases hgt : 2 < |s| * u
        · have hu_mem : u ∈ Ioi (2 / |s|) := (div_lt_iff₀ hs_pos).mpr (by linarith)
          have heq1 : (fun v => 1 - zetaBump (|s| * v)) =ᶠ[nhds u] fun _ => (1 : ℝ) := by
            filter_upwards [isOpen_Ioi.mem_nhds hu_mem] with v hv
            have hv2 : 2 ≤ |(|s| * v)| := by
              have hv_pos : 0 < v := lt_trans (div_pos (by norm_num) hs_pos) hv
              rw [abs_of_pos (mul_pos hs_pos hv_pos)]
              exact le_of_lt ((div_lt_iff₀ hs_pos).mp hv |> fun h => by linarith)
            rw [zetaBump_eq_zero hv2, sub_zero]
          have h0 : iteratedDeriv (N + 1) (fun v => 1 - zetaBump (|s| * v)) u = 0 := by
            rw [eventuallyEq_iteratedDeriv (N + 1) heq1, iteratedDeriv_succ']
            have hd : deriv (fun _ : ℝ => (1 : ℝ)) = fun _ => (0 : ℝ) := by
              ext y; exact deriv_const y (1 : ℝ)
            rw [hd]
            exact iteratedDeriv_zero_of_eventuallyEq_zero Filter.EventuallyEq.rfl N
          rw [h0, abs_zero]
          exact mul_nonneg (le_of_lt (lt_of_lt_of_le hC₀ (le_max_left _ _)))
            (Real.rpow_nonneg (le_of_lt hu) _)
        · push_neg at hgt
          have hgz : ContDiff ℝ (∞ : WithTop ℕ∞) (fun v => zetaBump (|s| * v)) :=
            zetaBump.contDiff.comp (contDiff_const.mul contDiff_id)
          have hderiv_eq : deriv (fun v => 1 - zetaBump (|s| * v)) =
              fun v => (-1 : ℝ) * deriv (fun w => zetaBump (|s| * w)) v := by
            ext v
            have hd := (hgz.differentiable (by simp) v).hasDerivAt
            simpa using (hd.const_sub (1 : ℝ)).deriv
          have hit_eq : iteratedDeriv (N + 1) (fun v => 1 - zetaBump (|s| * v)) u =
              (-1 : ℝ) * iteratedDeriv (N + 1) (fun v => zetaBump (|s| * v)) u := by
            rw [iteratedDeriv_succ', hderiv_eq,
              iteratedDeriv_const_mul_on isOpen_univ (-1 : ℝ) N
                (contDiff_infty_deriv hgz).contDiffOn u (mem_univ u),
              ← iteratedDeriv_succ']
          have hcomp : iteratedDeriv (N + 1) (fun v => zetaBump (|s| * v)) u =
              |s| ^ (N + 1) * iteratedDeriv (N + 1) zetaBump (|s| * u) :=
            congrFun (iteratedDeriv_comp_const_mul
              (zetaBump.contDiff.of_le (natCast_le_infty (N + 1))) |s|) u
          rw [hit_eq, hcomp, abs_mul, abs_neg, abs_one, one_mul, abs_mul,
            abs_of_pos (pow_pos hs_pos _)]
          have hmem : |s| * u ∈ Icc (-2 : ℝ) 2 := ⟨by linarith, hgt⟩
          have hb : |iteratedDeriv (N + 1) zetaBump (|s| * u)| ≤ max B₁ 1 :=
            le_trans (by simpa [Real.norm_eq_abs] using hB₁ (|s| * u) hmem) (le_max_left _ _)
          have hs_le : |s| ≤ 2 * u⁻¹ := by
            rw [← div_eq_mul_inv, le_div_iff₀ hu]; exact hgt
          have hspow : |s| ^ (N + 1) ≤ (2 : ℝ) ^ (N + 1) * u ^ (-((N + 1 : ℕ) : ℝ)) := by
            calc |s| ^ (N + 1)
                ≤ (2 * u⁻¹) ^ (N + 1) := pow_le_pow_left₀ (le_of_lt hs_pos) hs_le _
              _ = (2 : ℝ) ^ (N + 1) * (u ^ (N + 1))⁻¹ := by rw [mul_pow, inv_pow]
              _ = (2 : ℝ) ^ (N + 1) * u ^ (-((N + 1 : ℕ) : ℝ)) := by
                  rw [Real.rpow_neg (le_of_lt hu), Real.rpow_natCast]
          calc |s| ^ (N + 1) * |iteratedDeriv (N + 1) zetaBump (|s| * u)|
              ≤ ((2 : ℝ) ^ (N + 1) * u ^ (-((N + 1 : ℕ) : ℝ))) * max B₁ 1 :=
                mul_le_mul hspow hb (abs_nonneg _) (by positivity)
            _ = C₁ * u ^ (-((N + 1 : ℕ) : ℝ)) := by simp only [C₁]; ring
            _ ≤ max C₀ C₁ * u ^ (-((N + 1 : ℕ) : ℝ)) :=
                mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (le_of_lt hu) _)

private lemma iteratedDeriv_rpow_Ioi_bound :
    ∀ (k : ℕ) (r : ℝ), ∃ C : ℝ, 0 < C ∧ ∀ u ∈ Ioi (0 : ℝ),
      |iteratedDeriv k (fun v : ℝ => v ^ r) u| ≤ C * u ^ (r - (k : ℝ))
  | 0, r => ⟨1, one_pos, fun u hu => by
      rw [iteratedDeriv_zero, Nat.cast_zero, sub_zero, one_mul,
        abs_of_pos (Real.rpow_pos_of_pos hu r)]⟩
  | k + 1, r => by
    obtain ⟨C, hC, ih⟩ := iteratedDeriv_rpow_Ioi_bound k (r - 1)
    refine ⟨(|r| + 1) * C, mul_pos (by positivity) hC, fun u hu => ?_⟩
    have heq : deriv (fun v : ℝ => v ^ r) =ᶠ[nhds u] fun v : ℝ => r * v ^ (r - 1) := by
      filter_upwards [isOpen_Ioi.mem_nhds hu] with v hv
      exact (Real.hasDerivAt_rpow_const (p := r) (x := v) (Or.inl (ne_of_gt hv))).deriv
    have hcd : ContDiffOn ℝ (∞ : WithTop ℕ∞) (fun v : ℝ => v ^ (r - 1)) (Ioi (0 : ℝ)) :=
      contDiffOn_rpow_pos contDiffOn_id fun _ hx => hx
    rw [iteratedDeriv_succ', eventuallyEq_iteratedDeriv k heq,
      iteratedDeriv_const_mul_on isOpen_Ioi r k hcd u hu, abs_mul]
    have h1 := ih u hu
    have hexp : r - 1 - (k : ℝ) = r - ((k + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [hexp] at h1
    have hnn : 0 ≤ C * u ^ (r - ((k + 1 : ℕ) : ℝ)) :=
      mul_nonneg (le_of_lt hC) (Real.rpow_nonneg (le_of_lt hu) _)
    calc |r| * |iteratedDeriv k (fun v : ℝ => v ^ (r - 1)) u|
        ≤ |r| * (C * u ^ (r - ((k + 1 : ℕ) : ℝ))) := mul_le_mul_of_nonneg_left h1 (abs_nonneg r)
      _ ≤ (|r| + 1) * C * u ^ (r - ((k + 1 : ℕ) : ℝ)) := by nlinarith

private lemma iteratedDeriv_rpow_Ioi_le_bound :
    ∀ (N : ℕ) (r : ℝ), ∃ C : ℝ, 0 < C ∧ ∀ k ≤ N, ∀ u ∈ Ioi (0 : ℝ),
      |iteratedDeriv k (fun v : ℝ => v ^ r) u| ≤ C * u ^ (r - (k : ℝ))
  | 0, r => by
    obtain ⟨C, hC, h⟩ := iteratedDeriv_rpow_Ioi_bound 0 r
    exact ⟨C, hC, fun k hk u hu => by rw [Nat.le_zero.mp hk]; exact h u hu⟩
  | N + 1, r => by
    obtain ⟨C₀, hC₀, ih⟩ := iteratedDeriv_rpow_Ioi_le_bound N r
    obtain ⟨C₁, hC₁, h1⟩ := iteratedDeriv_rpow_Ioi_bound (N + 1) r
    refine ⟨max C₀ C₁, lt_of_lt_of_le hC₀ (le_max_left _ _), fun k hk u hu => ?_⟩
    rcases Nat.le_succ_iff.mp hk with hle | rfl
    · exact le_trans (ih k hle u hu)
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (le_of_lt hu) _))
    · exact le_trans (h1 u hu)
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (le_of_lt hu) _))

private lemma iteratedDeriv_sub_rpow_Iio_bound :
    ∀ (k : ℕ) (r : ℝ), ∃ C : ℝ, 0 < C ∧ ∀ a u : ℝ, u < a →
      |iteratedDeriv k (fun v : ℝ => (a - v) ^ r) u| ≤ C * (a - u) ^ (r - (k : ℝ))
  | 0, r => ⟨1, one_pos, fun a u hu => by
      rw [iteratedDeriv_zero, Nat.cast_zero, sub_zero, one_mul,
        abs_of_pos (Real.rpow_pos_of_pos (sub_pos.mpr hu) r)]⟩
  | k + 1, r => by
    obtain ⟨C, hC, ih⟩ := iteratedDeriv_sub_rpow_Iio_bound k (r - 1)
    refine ⟨(|r| + 1) * C, mul_pos (by positivity) hC, fun a u hu => ?_⟩
    have heq : deriv (fun v : ℝ => (a - v) ^ r) =ᶠ[nhds u] fun v : ℝ => (-r) * (a - v) ^ (r - 1) := by
      filter_upwards [isOpen_Iio.mem_nhds hu] with v hv
      have hsub : HasDerivAt (fun w : ℝ => a - w) (-1) v := by
        simpa using (hasDerivAt_id v).const_sub a
      have hrp := Real.hasDerivAt_rpow_const (p := r) (x := a - v) (Or.inl (ne_of_gt (sub_pos.mpr hv)))
      have hcomp : HasDerivAt (fun w : ℝ => (a - w) ^ r) ((-r) * (a - v) ^ (r - 1)) v := by
        have h := hrp.comp v hsub
        have hrew : r * (a - v) ^ (r - 1) * (-1) = (-r) * (a - v) ^ (r - 1) := by ring
        rw [hrew] at h
        exact h
      exact hcomp.deriv
    have hcd : ContDiffOn ℝ (∞ : WithTop ℕ∞) (fun v : ℝ => (a - v) ^ (r - 1)) (Iio a) :=
      contDiffOn_rpow_pos (contDiffOn_const.sub contDiffOn_id) fun _ hv => sub_pos.mpr hv
    rw [iteratedDeriv_succ', eventuallyEq_iteratedDeriv k heq,
      iteratedDeriv_const_mul_on isOpen_Iio (-r) k hcd u hu, abs_mul, abs_neg]
    have h1 := ih a u hu
    have hexp : r - 1 - (k : ℝ) = r - ((k + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [hexp] at h1
    have hnn : 0 ≤ C * (a - u) ^ (r - ((k + 1 : ℕ) : ℝ)) :=
      mul_nonneg (le_of_lt hC) (Real.rpow_nonneg (le_of_lt (sub_pos.mpr hu)) _)
    calc |r| * |iteratedDeriv k (fun v : ℝ => (a - v) ^ (r - 1)) u|
        ≤ |r| * (C * (a - u) ^ (r - ((k + 1 : ℕ) : ℝ))) := mul_le_mul_of_nonneg_left h1 (abs_nonneg r)
      _ ≤ (|r| + 1) * C * (a - u) ^ (r - ((k + 1 : ℕ) : ℝ)) := by nlinarith

private lemma iteratedDeriv_sub_rpow_Iio_le_bound :
    ∀ (N : ℕ) (r : ℝ), ∃ C : ℝ, 0 < C ∧ ∀ k ≤ N, ∀ a u : ℝ, u < a →
      |iteratedDeriv k (fun v : ℝ => (a - v) ^ r) u| ≤ C * (a - u) ^ (r - (k : ℝ))
  | 0, r => by
    obtain ⟨C, hC, h⟩ := iteratedDeriv_sub_rpow_Iio_bound 0 r
    exact ⟨C, hC, fun k hk a u hu => by rw [Nat.le_zero.mp hk]; exact h a u hu⟩
  | N + 1, r => by
    obtain ⟨C₀, hC₀, ih⟩ := iteratedDeriv_sub_rpow_Iio_le_bound N r
    obtain ⟨C₁, hC₁, h1⟩ := iteratedDeriv_sub_rpow_Iio_bound (N + 1) r
    refine ⟨max C₀ C₁, lt_of_lt_of_le hC₀ (le_max_left _ _), fun k hk a u hu => ?_⟩
    rcases Nat.le_succ_iff.mp hk with hle | rfl
    · exact le_trans (ih k hle a u hu)
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (le_of_lt (sub_pos.mpr hu)) _))
    · exact le_trans (h1 a u hu)
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (le_of_lt (sub_pos.mpr hu)) _))

private def logFunc (t u : ℝ) : ℝ :=
  Real.log (Real.exp 1 / (u * (t * (2 - t * u))))

private lemma logFunc_ge_one_on_Ioo {t u : ℝ} (ht1 : 0 < t) (hu : u ∈ Ioo (0 : ℝ) (1 / t)) :
    1 ≤ logFunc t u := by
  have htu_pos : 0 < t * u := mul_pos ht1 hu.1
  have htu_lt1 : t * u < 1 := by
    have := mul_lt_mul_of_pos_left hu.2 ht1
    rwa [mul_one_div_cancel (ne_of_gt ht1)] at this
  have hy_eq : u * (t * (2 - t * u)) = 1 - (1 - t * u) ^ 2 := by ring
  have hy_pos : 0 < u * (t * (2 - t * u)) := by rw [hy_eq]; nlinarith
  have hy_le1 : u * (t * (2 - t * u)) ≤ 1 := by rw [hy_eq]; nlinarith [sq_nonneg (1 - t * u)]
  have hdiv : Real.exp 1 ≤ Real.exp 1 / (u * (t * (2 - t * u))) := by
    rw [le_div_iff₀ hy_pos]; nlinarith [Real.exp_pos 1]
  unfold logFunc
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ ≤ Real.log (Real.exp 1 / (u * (t * (2 - t * u)))) := Real.log_le_log (Real.exp_pos 1) hdiv

private lemma contDiffOn_logFunc {t : ℝ} (ht1 : 0 < t) :
    ContDiffOn ℝ (∞ : WithTop ℕ∞) (logFunc t) (Ioo (0 : ℝ) (1 / t)) := by
  have hy : ContDiffOn ℝ (∞ : WithTop ℕ∞) (fun u : ℝ => u * (t * (2 - t * u))) (Ioo (0 : ℝ) (1 / t)) :=
    contDiffOn_id.mul (contDiffOn_const.mul (contDiffOn_const.sub (contDiffOn_const.mul contDiffOn_id)))
  have hy_pos : ∀ u ∈ Ioo (0 : ℝ) (1 / t), 0 < u * (t * (2 - t * u)) := by
    intro u hu
    have htu_lt1 : t * u < 1 := by
      have := mul_lt_mul_of_pos_left hu.2 ht1
      rwa [mul_one_div_cancel (ne_of_gt ht1)] at this
    exact mul_pos hu.1 (mul_pos ht1 (by linarith))
  have hdiv : ContDiffOn ℝ (∞ : WithTop ℕ∞)
      (fun u : ℝ => Real.exp 1 / (u * (t * (2 - t * u)))) (Ioo (0 : ℝ) (1 / t)) :=
    contDiffOn_const.div hy fun u hu => ne_of_gt (hy_pos u hu)
  exact hdiv.log fun u hu => ne_of_gt (div_pos (Real.exp_pos 1) (hy_pos u hu))

private lemma hasDerivAt_logFunc {t u : ℝ} (ht1 : 0 < t) (hu : u ∈ Ioo (0 : ℝ) (1 / t)) :
    HasDerivAt (logFunc t) ((-1 : ℝ) * u ^ (-1 : ℝ) + (2 / t - u) ^ (-1 : ℝ)) u := by
  have htu_lt1 : t * u < 1 := by
    have := mul_lt_mul_of_pos_left hu.2 ht1
    rwa [mul_one_div_cancel (ne_of_gt ht1)] at this
  have h2tu : 0 < 2 / t - u := by
    rw [sub_pos, lt_div_iff₀ ht1]; linarith
  have heq : logFunc t =ᶠ[nhds u]
      fun v => 1 - Real.log (t ^ 2) - Real.log v - Real.log (2 / t - v) := by
    filter_upwards [isOpen_Ioo.mem_nhds hu] with v hv
    have htv_lt1 : t * v < 1 := by
      have := mul_lt_mul_of_pos_left hv.2 ht1
      rwa [mul_one_div_cancel (ne_of_gt ht1)] at this
    have h2tv : 0 < 2 / t - v := by rw [sub_pos, lt_div_iff₀ ht1]; linarith
    have hfac : v * (t * (2 - t * v)) = t ^ 2 * v * (2 / t - v) := by
      field_simp [ne_of_gt ht1]
    unfold logFunc
    rw [hfac, Real.log_div (ne_of_gt (Real.exp_pos 1)) (ne_of_gt (mul_pos (mul_pos (sq_pos_of_pos ht1) hv.1) h2tv)),
      Real.log_exp, Real.log_mul (ne_of_gt (mul_pos (sq_pos_of_pos ht1) hv.1)) (ne_of_gt h2tv),
      Real.log_mul (ne_of_gt (sq_pos_of_pos ht1)) (ne_of_gt hv.1)]
    ring
  have h1 : HasDerivAt (fun _ : ℝ => 1 - Real.log (t ^ 2)) 0 u := hasDerivAt_const u _
  have h2 : HasDerivAt Real.log u⁻¹ u := Real.hasDerivAt_log (ne_of_gt hu.1)
  have h3 : HasDerivAt (fun v : ℝ => Real.log (2 / t - v)) ((2 / t - u)⁻¹ * (-1)) u := by
    have hsub : HasDerivAt (fun v : ℝ => 2 / t - v) (-1) u := by
      simpa using (hasDerivAt_id u).const_sub (2 / t)
    exact (Real.hasDerivAt_log (ne_of_gt h2tu)).comp u hsub
  have hcomb := (h1.sub h2).sub h3
  have hval : 0 - u⁻¹ - (2 / t - u)⁻¹ * (-1) = (-1 : ℝ) * u ^ (-1 : ℝ) + (2 / t - u) ^ (-1 : ℝ) := by
    rw [Real.rpow_neg_one, Real.rpow_neg_one]; ring
  rw [hval] at hcomb
  exact hcomb.congr_of_eventuallyEq heq

private lemma iteratedDeriv_logFunc_succ_le_bound :
    ∀ (N : ℕ), ∃ C : ℝ, 0 < C ∧ ∀ k ≤ N,
      ∀ t ∈ Ioo (1 / 2 : ℝ) (2 : ℝ), ∀ u ∈ Ioc (0 : ℝ) (1 / t - 1 / 2),
        |iteratedDeriv (k + 1) (logFunc t) u| ≤ C * u ^ (-((k + 1 : ℕ) : ℝ))
  | N => by
    obtain ⟨C₁, hC₁, h1⟩ := iteratedDeriv_rpow_Ioi_le_bound N (-1 : ℝ)
    obtain ⟨C₂, hC₂, h2⟩ := iteratedDeriv_sub_rpow_Iio_le_bound N (-1 : ℝ)
    set C : ℝ := C₁ + C₂ * (12 / 5 : ℝ) ^ (N + 1)
    have hC_pos : 0 < C := by positivity
    refine ⟨C, hC_pos, fun k hk t ht u hu => ?_⟩
    have ht_pos : 0 < t := by linarith [ht.1]
    have hu_Ioo : u ∈ Ioo (0 : ℝ) (1 / t) := ⟨hu.1, by linarith [hu.2]⟩
    have hderiv_eq : deriv (logFunc t) =ᶠ[nhds u]
        fun v => (-1 : ℝ) * v ^ (-1 : ℝ) + (2 / t - v) ^ (-1 : ℝ) := by
      filter_upwards [isOpen_Ioo.mem_nhds hu_Ioo] with v hv
      exact (hasDerivAt_logFunc ht_pos hv).deriv
    have hcd1 : ContDiffOn ℝ (∞ : WithTop ℕ∞) (fun v : ℝ => v ^ (-1 : ℝ)) (Ioo (0 : ℝ) (1 / t)) :=
      contDiffOn_rpow_pos contDiffOn_id fun _ hv => hv.1
    have hcd2 : ContDiffOn ℝ (∞ : WithTop ℕ∞) (fun v : ℝ => (2 / t - v) ^ (-1 : ℝ)) (Ioo (0 : ℝ) (1 / t)) := by
      refine contDiffOn_rpow_pos (contDiffOn_const.sub contDiffOn_id) fun v hv => ?_
      rw [sub_pos, lt_div_iff₀ ht_pos]
      have htv : t * v < 1 := by
        have := mul_lt_mul_of_pos_left hv.2 ht_pos
        rwa [mul_one_div_cancel (ne_of_gt ht_pos)] at this
      linarith
    rw [iteratedDeriv_succ', eventuallyEq_iteratedDeriv k hderiv_eq,
      iteratedDeriv_add_on isOpen_Ioo k (contDiffOn_const.mul hcd1) hcd2 u hu_Ioo,
      iteratedDeriv_const_mul_on isOpen_Ioo (-1 : ℝ) k hcd1 u hu_Ioo]
    have htri : |(-1 : ℝ) * iteratedDeriv k (fun v : ℝ => v ^ (-1 : ℝ)) u +
        iteratedDeriv k (fun v : ℝ => (2 / t - v) ^ (-1 : ℝ)) u| ≤
        |iteratedDeriv k (fun v : ℝ => v ^ (-1 : ℝ)) u| +
        |iteratedDeriv k (fun v : ℝ => (2 / t - v) ^ (-1 : ℝ)) u| := by
      calc |(-1 : ℝ) * iteratedDeriv k (fun v : ℝ => v ^ (-1 : ℝ)) u +
              iteratedDeriv k (fun v : ℝ => (2 / t - v) ^ (-1 : ℝ)) u|
          ≤ |(-1 : ℝ) * iteratedDeriv k (fun v : ℝ => v ^ (-1 : ℝ)) u| +
              |iteratedDeriv k (fun v : ℝ => (2 / t - v) ^ (-1 : ℝ)) u| := abs_add_le _ _
        _ = _ := by rw [abs_mul, abs_neg, abs_one, one_mul]
    have h2t_gt : u < 2 / t := by
      have : 1 / t < 2 / t := div_lt_div_of_pos_right (by norm_num) ht_pos
      linarith [hu_Ioo.2]
    have hb1 := h1 k hk u hu.1
    have hb2 := h2 k hk (2 / t) u h2t_gt
    have hexp : (-1 : ℝ) - (k : ℝ) = -((k + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [hexp] at hb1 hb2
    obtain ⟨_, h2tu_lo, _, _, _, _, _⟩ := mid_t_y_bounds ht.1 ht.2 hu.1 hu.2
    have hu_le32 : u ≤ 3 / 2 := by
      have h1t : 1 / t < 2 := by rw [div_lt_iff₀ ht_pos]; linarith [ht.1]
      linarith [hu.2]
    have h2tu_ge : (5 / 12 : ℝ) * u ≤ 2 / t - u := by
      have hdiv_eq : 2 / t - u = (2 - t * u) / t := by field_simp [ne_of_gt ht_pos]
      rw [hdiv_eq, le_div_iff₀ ht_pos]
      nlinarith [ht.2, hu_le32]
    have hpow_cmp : (2 / t - u) ^ (-((k + 1 : ℕ) : ℝ)) ≤
        (12 / 5 : ℝ) ^ (N + 1) * u ^ (-((k + 1 : ℕ) : ℝ)) := by
      have hle := Real.rpow_le_rpow_of_nonpos (mul_pos (by norm_num : (0 : ℝ) < 5 / 12) hu.1)
        h2tu_ge (neg_nonpos.mpr (Nat.cast_nonneg (k + 1)))
      rw [Real.mul_rpow (by norm_num) (le_of_lt hu.1)] at hle
      have hcoeff : (5 / 12 : ℝ) ^ (-((k + 1 : ℕ) : ℝ)) ≤ (12 / 5 : ℝ) ^ (N + 1) := by
        rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, ← inv_pow,
          show ((5 / 12 : ℝ)⁻¹) = 12 / 5 by norm_num]
        exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 12 / 5) (Nat.succ_le_succ hk)
      calc (2 / t - u) ^ (-((k + 1 : ℕ) : ℝ))
          ≤ (5 / 12 : ℝ) ^ (-((k + 1 : ℕ) : ℝ)) * u ^ (-((k + 1 : ℕ) : ℝ)) := hle
        _ ≤ (12 / 5 : ℝ) ^ (N + 1) * u ^ (-((k + 1 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_right hcoeff (Real.rpow_nonneg (le_of_lt hu.1) _)
    calc |(-1 : ℝ) * iteratedDeriv k (fun v : ℝ => v ^ (-1 : ℝ)) u +
            iteratedDeriv k (fun v : ℝ => (2 / t - v) ^ (-1 : ℝ)) u|
        ≤ C₁ * u ^ (-((k + 1 : ℕ) : ℝ)) + C₂ * (2 / t - u) ^ (-((k + 1 : ℕ) : ℝ)) := by linarith
      _ ≤ C₁ * u ^ (-((k + 1 : ℕ) : ℝ)) + C₂ * ((12 / 5 : ℝ) ^ (N + 1) * u ^ (-((k + 1 : ℕ) : ℝ))) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hpow_cmp (le_of_lt hC₂))
      _ = C * u ^ (-((k + 1 : ℕ) : ℝ)) := by simp only [C]; ring

private lemma iteratedDeriv_logFunc_rpow_succ_le_bound :
    ∀ (N : ℕ) (r : ℝ), ∃ C : ℝ, 0 < C ∧ ∀ k ≤ N,
      ∀ t ∈ Ioo (1 / 2 : ℝ) (2 : ℝ), ∀ u ∈ Ioc (0 : ℝ) (1 / t - 1 / 2),
        |iteratedDeriv (k + 1) (fun v => (logFunc t v) ^ r) u| ≤
          C * u ^ (-((k + 1 : ℕ) : ℝ)) * (logFunc t u) ^ (r - 1)
  | 0, r => by
    obtain ⟨C_L, hCL, hL⟩ := iteratedDeriv_logFunc_succ_le_bound 0
    refine ⟨(|r| + 1) * C_L, mul_pos (by positivity) hCL, fun k hk t ht u hu => ?_⟩
    have hk0 : k = 0 := Nat.le_zero.mp hk
    subst hk0
    have ht_pos : 0 < t := by linarith [ht.1]
    have hu_Ioo : u ∈ Ioo (0 : ℝ) (1 / t) := ⟨hu.1, by linarith [hu.2]⟩
    have hlog1 : 1 ≤ logFunc t u := logFunc_ge_one_on_Ioo ht_pos hu_Ioo
    have hlog_pos : 0 < logFunc t u := by linarith
    have hd_L : HasDerivAt (logFunc t) (deriv (logFunc t) u) u :=
      ((contDiffOn_logFunc ht_pos).contDiffAt (isOpen_Ioo.mem_nhds hu_Ioo)).differentiableAt (by simp)
        |>.hasDerivAt
    have hd_rpow : HasDerivAt (fun v => (logFunc t v) ^ r)
        (r * (logFunc t u) ^ (r - 1) * deriv (logFunc t) u) u :=
      (Real.hasDerivAt_rpow_const (p := r) (x := logFunc t u) (Or.inl (ne_of_gt hlog_pos))).comp u hd_L
    rw [zero_add, iteratedDeriv_one,
      hd_rpow.deriv, abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hlog_pos _)]
    have hL1 : |deriv (logFunc t) u| ≤ C_L * u ^ (-((0 + 1 : ℕ) : ℝ)) := by
      simpa [iteratedDeriv_one] using hL 0 le_rfl t ht u hu
    have hnn : 0 ≤ C_L * u ^ (-((0 + 1 : ℕ) : ℝ)) * (logFunc t u) ^ (r - 1) :=
      mul_nonneg (mul_nonneg (le_of_lt hCL) (Real.rpow_nonneg (le_of_lt hu.1) _))
        (Real.rpow_nonneg (le_of_lt hlog_pos) _)
    calc |r| * (logFunc t u) ^ (r - 1) * |deriv (logFunc t) u|
        ≤ |r| * (logFunc t u) ^ (r - 1) * (C_L * u ^ (-((0 + 1 : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_left hL1 (mul_nonneg (abs_nonneg r) (Real.rpow_nonneg (le_of_lt hlog_pos) _))
      _ = |r| * (C_L * u ^ (-((0 + 1 : ℕ) : ℝ)) * (logFunc t u) ^ (r - 1)) := by ring
      _ ≤ (|r| + 1) * C_L * u ^ (-((0 + 1 : ℕ) : ℝ)) * (logFunc t u) ^ (r - 1) := by nlinarith
  | N + 1, r => by
    obtain ⟨C_same, hCsame, hsame⟩ := iteratedDeriv_logFunc_rpow_succ_le_bound N r
    obtain ⟨C_prev, hCprev, hprev⟩ := iteratedDeriv_logFunc_rpow_succ_le_bound N (r - 1)
    obtain ⟨C_L, hCL, hL⟩ := iteratedDeriv_logFunc_succ_le_bound (N + 1)
    set C_new : ℝ := (|r| + 1) * ((2 : ℝ) ^ (N + 1) * (max C_prev 1) * C_L)
    have hCnew : 0 < C_new :=
      mul_pos (by positivity) (mul_pos (mul_pos (by positivity) (lt_of_lt_of_le one_pos (le_max_right _ _))) hCL)
    refine ⟨max C_same C_new, lt_of_lt_of_le hCsame (le_max_left _ _), fun k hk t ht u hu => ?_⟩
    rcases Nat.le_succ_iff.mp hk with hle | rfl
    · have hlog1 : 1 ≤ logFunc t u :=
        logFunc_ge_one_on_Ioo (by linarith [ht.1]) ⟨hu.1, by linarith [hu.2]⟩
      exact le_trans (hsame k hle t ht u hu)
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (le_of_lt hu.1) _))
          (Real.rpow_nonneg (le_trans zero_le_one hlog1) _))
    · have ht_pos : 0 < t := by linarith [ht.1]
      have hu_Ioo : u ∈ Ioo (0 : ℝ) (1 / t) := ⟨hu.1, by linarith [hu.2]⟩
      have hlog1 : 1 ≤ logFunc t u := logFunc_ge_one_on_Ioo ht_pos hu_Ioo
      have hlog_pos : 0 < logFunc t u := by linarith
      have hcd_f : ContDiffOn ℝ (∞ : WithTop ℕ∞) (fun v => (logFunc t v) ^ (r - 1)) (Ioo (0 : ℝ) (1 / t)) :=
        contDiffOn_rpow_pos (contDiffOn_logFunc ht_pos) fun v hv =>
          lt_of_lt_of_le one_pos (logFunc_ge_one_on_Ioo ht_pos hv)
      have hcd_g : ContDiffOn ℝ (∞ : WithTop ℕ∞) (deriv (logFunc t)) (Ioo (0 : ℝ) (1 / t)) :=
        contDiffOn_infty_deriv isOpen_Ioo (contDiffOn_logFunc ht_pos)
      have hderiv_eq : deriv (fun v => (logFunc t v) ^ r) =ᶠ[nhds u]
          fun v => r * ((logFunc t v) ^ (r - 1) * deriv (logFunc t) v) := by
        filter_upwards [isOpen_Ioo.mem_nhds hu_Ioo] with v hv
        have hlv_pos : 0 < logFunc t v := lt_of_lt_of_le one_pos (logFunc_ge_one_on_Ioo ht_pos hv)
        have hd_L : HasDerivAt (logFunc t) (deriv (logFunc t) v) v :=
          ((contDiffOn_logFunc ht_pos).contDiffAt (isOpen_Ioo.mem_nhds hv)).differentiableAt (by simp)
            |>.hasDerivAt
        have hd_rp : HasDerivAt (fun w => (logFunc t w) ^ r)
            (r * ((logFunc t v) ^ (r - 1) * deriv (logFunc t) v)) v := by
          have h : HasDerivAt (fun w => (logFunc t w) ^ r)
              (r * (logFunc t v) ^ (r - 1) * deriv (logFunc t) v) v :=
            (Real.hasDerivAt_rpow_const (p := r) (x := logFunc t v)
              (Or.inl (ne_of_gt hlv_pos))).comp v hd_L
          rwa [mul_assoc] at h
        exact hd_rp.deriv
      rw [iteratedDeriv_succ', eventuallyEq_iteratedDeriv (N + 1) hderiv_eq,
        iteratedDeriv_const_mul_on isOpen_Ioo r (N + 1) (hcd_f.mul hcd_g) u hu_Ioo, abs_mul]
      have hf_bd : ∀ i ≤ N + 1, |iteratedDeriv i (fun v => (logFunc t v) ^ (r - 1)) u| ≤
          (max C_prev 1 * (logFunc t u) ^ (r - 1)) * u ^ ((0 : ℝ) - (i : ℝ)) := by
        intro i hi
        cases i with
        | zero =>
          rw [iteratedDeriv_zero, Nat.cast_zero, sub_zero, Real.rpow_zero, mul_one,
            abs_of_pos (Real.rpow_pos_of_pos hlog_pos _)]
          have h1 : (1 : ℝ) ≤ max C_prev 1 := le_max_right _ _
          nlinarith [Real.rpow_pos_of_pos hlog_pos (r - 1)]
        | succ m =>
          have hm : m ≤ N := Nat.succ_le_succ_iff.mp hi
          have h1 := hprev m hm t ht u hu
          have hlog_le : (logFunc t u) ^ (r - 1 - 1) ≤ (logFunc t u) ^ (r - 1) :=
            Real.rpow_le_rpow_of_exponent_le hlog1 (by linarith)
          have hC_le : C_prev ≤ max C_prev 1 := le_max_left _ _
          have hexp : (0 : ℝ) - ((m + 1 : ℕ) : ℝ) = -((m + 1 : ℕ) : ℝ) := by ring
          rw [hexp]
          calc |iteratedDeriv (m + 1) (fun v => (logFunc t v) ^ (r - 1)) u|
              ≤ C_prev * u ^ (-((m + 1 : ℕ) : ℝ)) * (logFunc t u) ^ (r - 1 - 1) := h1
            _ ≤ max C_prev 1 * u ^ (-((m + 1 : ℕ) : ℝ)) * (logFunc t u) ^ (r - 1) := by
                have hu_nn : 0 ≤ u ^ (-((m + 1 : ℕ) : ℝ)) := Real.rpow_nonneg (le_of_lt hu.1) _
                have hl_nn : 0 ≤ (logFunc t u) ^ (r - 1 - 1) := Real.rpow_nonneg (le_of_lt hlog_pos) _
                calc C_prev * u ^ (-((m + 1 : ℕ) : ℝ)) * (logFunc t u) ^ (r - 1 - 1)
                    ≤ max C_prev 1 * u ^ (-((m + 1 : ℕ) : ℝ)) * (logFunc t u) ^ (r - 1 - 1) :=
                      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC_le hu_nn) hl_nn
                  _ ≤ max C_prev 1 * u ^ (-((m + 1 : ℕ) : ℝ)) * (logFunc t u) ^ (r - 1) :=
                      mul_le_mul_of_nonneg_left hlog_le (mul_nonneg (le_trans zero_le_one (le_max_right _ _)) hu_nn)
            _ = (max C_prev 1 * (logFunc t u) ^ (r - 1)) * u ^ (-((m + 1 : ℕ) : ℝ)) := by ring
      have hg_bd : ∀ j ≤ N + 1, |iteratedDeriv j (deriv (logFunc t)) u| ≤
          C_L * u ^ ((-1 : ℝ) - (j : ℝ)) := by
        intro j hj
        rw [← iteratedDeriv_succ']
        have hexp : (-1 : ℝ) - (j : ℝ) = -((j + 1 : ℕ) : ℝ) := by push_cast; ring
        rw [hexp]
        exact hL j hj t ht u hu
      have hmul_bd := iteratedDeriv_mul_bound_of_rpow isOpen_Ioo hcd_f hcd_g hu_Ioo hu.1
        (mul_nonneg (le_trans zero_le_one (le_max_right _ _)) (Real.rpow_nonneg (le_of_lt hlog_pos) _))
        (le_of_lt hCL) hf_bd hg_bd
      have hexp2 : ((0 : ℝ) + (-1 : ℝ)) - ((N + 1 : ℕ) : ℝ) = -((N + 1 + 1 : ℕ) : ℝ) := by
        push_cast; ring
      rw [hexp2] at hmul_bd
      have hnn : 0 ≤ ((2 : ℝ) ^ (N + 1) * max C_prev 1 * C_L) *
          u ^ (-((N + 1 + 1 : ℕ) : ℝ)) * (logFunc t u) ^ (r - 1) :=
        mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by positivity)
          (le_trans zero_le_one (le_max_right _ _))) (le_of_lt hCL))
          (Real.rpow_nonneg (le_of_lt hu.1) _)) (Real.rpow_nonneg (le_of_lt hlog_pos) _)
      calc |r| * |iteratedDeriv (N + 1) (fun v => (logFunc t v) ^ (r - 1) * deriv (logFunc t) v) u|
          ≤ |r| * (((2 : ℝ) ^ (N + 1) * (max C_prev 1 * (logFunc t u) ^ (r - 1)) * C_L) *
              u ^ (-((N + 1 + 1 : ℕ) : ℝ))) := mul_le_mul_of_nonneg_left hmul_bd (abs_nonneg r)
        _ = |r| * (((2 : ℝ) ^ (N + 1) * max C_prev 1 * C_L) *
              u ^ (-((N + 1 + 1 : ℕ) : ℝ)) * (logFunc t u) ^ (r - 1)) := by ring
        _ ≤ C_new * u ^ (-((N + 1 + 1 : ℕ) : ℝ)) * (logFunc t u) ^ (r - 1) := by
            simp only [C_new]; nlinarith
        _ ≤ max C_same C_new * u ^ (-((N + 1 + 1 : ℕ) : ℝ)) * (logFunc t u) ^ (r - 1) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (le_of_lt hu.1) _))
              (Real.rpow_nonneg (le_of_lt hlog_pos) _)

private lemma integral_rpow_le_of_lt_neg_one {a b r : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hr : r < -1) :
    ∫ u in a..b, u ^ r ≤ a ^ (r + 1) / (-(r + 1)) := by
  have hr1 : r + 1 ≠ 0 := by linarith
  have hderiv : ∀ x ∈ uIcc a b, HasDerivAt (fun y : ℝ => y ^ (r + 1) / (r + 1)) (x ^ r) x := by
    intro x hx
    rw [uIcc_of_le hab] at hx
    have hx_pos : 0 < x := lt_of_lt_of_le ha hx.1
    have h1 := (Real.hasDerivAt_rpow_const (p := r + 1) (x := x) (Or.inl (ne_of_gt hx_pos))).div_const (r + 1)
    rwa [mul_div_cancel_left₀ _ hr1, add_sub_cancel_right] at h1
  have hint : IntervalIntegrable (fun y : ℝ => y ^ r) volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hab]
    exact ContinuousOn.rpow_const continuousOn_id fun x hx =>
      Or.inl (ne_of_gt (lt_of_lt_of_le ha hx.1))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hb_nn : 0 ≤ b ^ (r + 1) := Real.rpow_nonneg (le_trans (le_of_lt ha) hab) _
  have hneg : 0 < -(r + 1) := by linarith
  have heq : b ^ (r + 1) / (r + 1) - a ^ (r + 1) / (r + 1) =
      (a ^ (r + 1) - b ^ (r + 1)) / (-(r + 1)) := by
    field_simp [hr1, ne_of_gt hneg]
    all_goals ring
  rw [heq]
  exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hneg)

private lemma kappa1D_mid_t_change_of_vars
    (d : ℕ) (p b : ℝ) {t : ℝ} (ht1 : 1 / 2 < t) (ht2 : t < 2) (s : ℝ) :
    kappa1D bumpPhi (dampedBochnerRiesz d p b) t s =
      ePhase (s / t) * ∫ u in Ioc (0 : ℝ) (1 / t - 1 / 2),
        ((bumpReal (1 / t - u) * (t * (2 - t * u)) ^ alphaBR d p *
          u ^ alphaBR d p * (logFunc t u) ^ (-b) : ℝ) : ℂ) * ePhase ((-s) * u) := by
  have ht_pos : 0 < t := by linarith
  have h1t_gt : 1 / 2 < 1 / t := by rw [lt_div_iff₀ ht_pos]; linarith
  have h0U : 0 ≤ 1 / t - 1 / 2 := by linarith
  have hstep1 : kappa1D bumpPhi (dampedBochnerRiesz d p b) t s =
      ∫ ρ in (1 / 2 : ℝ)..(1 / t), bumpPhi ρ * dampedBochnerRiesz d p b (t * ρ) * ePhase (s * ρ) := by
    unfold kappa1D
    rw [intervalIntegral.integral_of_le (le_of_lt h1t_gt),
      ← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioc]
    congr 1; ext ρ
    by_cases hρ : ρ ∈ Ioc (1 / 2 : ℝ) (1 / t)
    · have h1 : ρ ∈ Ioi (0 : ℝ) := lt_trans (by norm_num) hρ.1
      rw [Set.indicator_of_mem h1, Set.indicator_of_mem hρ]
    · have hzero : bumpPhi ρ * dampedBochnerRiesz d p b (t * ρ) * ePhase (s * ρ) = 0 := by
        by_cases hle : ρ ≤ 1 / 2
        · have hdist : bumpReal.rOut ≤ dist ρ 1 := by
            rw [Real.dist_eq, abs_of_neg (by linarith : ρ - 1 < 0)]
            change (1 / 2 : ℝ) ≤ -(ρ - 1); linarith
          simp [bumpPhi, bumpReal.zero_of_le_dist hdist]
        · push_neg at hle
          have hge : 1 / t ≤ ρ := by
            by_contra hlt; push_neg at hlt; exact hρ ⟨hle, le_of_lt hlt⟩
          have htr : 1 ≤ t * ρ := by
            have := mul_le_mul_of_nonneg_left hge (le_of_lt ht_pos)
            rwa [mul_one_div_cancel (ne_of_gt ht_pos)] at this
          unfold dampedBochnerRiesz
          rw [if_neg (fun h => not_lt_of_ge htr h.2)]
          simp
      simp [Set.indicator, hzero]
  rw [hstep1]
  have hsub := intervalIntegral.integral_comp_sub_left
    (f := fun ρ => bumpPhi ρ * dampedBochnerRiesz d p b (t * ρ) * ePhase (s * ρ))
    (a := (0 : ℝ)) (b := 1 / t - 1 / 2) (1 / t)
  have hbounds1 : 1 / t - (1 / t - 1 / 2) = 1 / 2 := by ring
  have hbounds2 : 1 / t - 0 = 1 / t := sub_zero _
  rw [hbounds1, hbounds2] at hsub
  rw [← hsub, intervalIntegral.integral_of_le h0U, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
  have htr_eq : t * (1 / t - u) = 1 - t * u := by
    rw [mul_sub, mul_one_div_cancel (ne_of_gt ht_pos)]
  have htu_le : t * u ≤ 1 - t / 2 := by
    have := mul_le_mul_of_nonneg_left hu.2 (le_of_lt ht_pos)
    have hr : t * (1 / t - 1 / 2) = 1 - t / 2 := by
      rw [mul_sub, mul_one_div_cancel (ne_of_gt ht_pos)]; ring
    linarith
  have hmem : 0 ≤ 1 - t * u ∧ 1 - t * u < 1 := ⟨by linarith, by nlinarith [ht_pos, hu.1]⟩
  obtain ⟨hy_eq, _, _, _, _, _, _⟩ := mid_t_y_bounds ht1 ht2 hu.1 hu.2
  have heph : ePhase (s * (1 / t - u)) = ePhase (s / t) * ePhase ((-s) * u) := by
    rw [← ePhase_add]; congr 1; ring
  have hrpow : (u * (t * (2 - t * u))) ^ alphaBR d p =
      u ^ alphaBR d p * (t * (2 - t * u)) ^ alphaBR d p :=
    Real.mul_rpow (le_of_lt hu.1) (by nlinarith [ht_pos, hu.1, htu_le])
  unfold dampedBochnerRiesz bumpPhi logFunc
  rw [htr_eq, if_pos hmem, hy_eq, hrpow, heph]
  push_cast
  ring

private lemma kappa1D_mid_t_near_bound
    {d : ℕ} (hd : 3 ≤ d) {p : ℝ} (hp1 : 1 < p) (hpc : p < pCrit d) (b : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Ioo (1 / 2 : ℝ) (2 : ℝ), ∀ s : ℝ, 100 ≤ |s| →
      ‖∫ u in Ioc (0 : ℝ) (1 / t - 1 / 2),
        ((zetaBump (|s| * u) * bumpReal (1 / t - u) * (t * (2 - t * u)) ^ alphaBR d p *
          u ^ alphaBR d p * (logFunc t u) ^ (-b) : ℝ) : ℂ) * ePhase ((-s) * u)‖ ≤
        C * (1 + |s|) ^ (-1 - alphaBR d p) * (Real.log (Real.exp 1 + |s|)) ^ (-b) := by
  set α := alphaBR d p
  have hα : 0 < α := alphaBR_pos hd hp1 hpc
  have hpt_core : ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ t ∈ Ioo (1 / 2 : ℝ) (2 : ℝ), ∀ s : ℝ, 100 ≤ |s| →
      ∀ u ∈ Ioc (0 : ℝ) (1 / t - 1 / 2), u ≤ 2 / |s| →
        u ^ α * (logFunc t u) ^ (-b) ≤
          C₀ * |s| ^ (-α) * (Real.log (Real.exp 1 + |s|)) ^ (-b) := by
    by_cases hb : 0 ≤ b
    · refine ⟨(2 : ℝ) ^ α * (2 : ℝ) ^ b, by positivity, fun t ht s hs u hu hu2 => ?_⟩
      have hs_pos : 0 < |s| := by linarith
      have hu_pow : u ^ α ≤ (2 : ℝ) ^ α * |s| ^ (-α) := by
        calc u ^ α ≤ (2 / |s|) ^ α := Real.rpow_le_rpow (le_of_lt hu.1) hu2 (le_of_lt hα)
          _ = (2 : ℝ) ^ α * |s| ^ (-α) := by
              rw [div_eq_mul_inv, Real.mul_rpow (by norm_num) (inv_nonneg.mpr (le_of_lt hs_pos)),
                Real.inv_rpow (le_of_lt hs_pos), Real.rpow_neg (le_of_lt hs_pos)]
      have hlog_lo : (1 / 2 : ℝ) * Real.log (Real.exp 1 + |s|) ≤ logFunc t u :=
        mid_t_log_lower_of_le_two_div ht.1 ht.2 hs hu.1 hu2 hu.2
      have hLs_pos : 0 < Real.log (Real.exp 1 + |s|) :=
        lt_of_lt_of_le one_pos (log_exp_add_ge_one (abs_nonneg s))
      have hlog_pow : (logFunc t u) ^ (-b) ≤ (2 : ℝ) ^ b * (Real.log (Real.exp 1 + |s|)) ^ (-b) := by
        calc (logFunc t u) ^ (-b)
            ≤ ((1 / 2 : ℝ) * Real.log (Real.exp 1 + |s|)) ^ (-b) :=
              Real.rpow_le_rpow_of_nonpos (mul_pos (by norm_num) hLs_pos) hlog_lo (by linarith)
          _ = (2 : ℝ) ^ b * (Real.log (Real.exp 1 + |s|)) ^ (-b) := by
              rw [Real.mul_rpow (by norm_num) (le_of_lt hLs_pos),
                show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.inv_rpow (by norm_num),
                Real.rpow_neg (by norm_num), inv_inv]
      calc u ^ α * (logFunc t u) ^ (-b)
          ≤ ((2 : ℝ) ^ α * |s| ^ (-α)) * ((2 : ℝ) ^ b * (Real.log (Real.exp 1 + |s|)) ^ (-b)) :=
            mul_le_mul hu_pow hlog_pow (Real.rpow_nonneg (by linarith [hlog_lo, hLs_pos]) _) (by positivity)
        _ = (2 : ℝ) ^ α * (2 : ℝ) ^ b * |s| ^ (-α) * (Real.log (Real.exp 1 + |s|)) ^ (-b) := by ring
    · push_neg at hb
      set k := -b
      have hk : 0 < k := by linarith
      set c := α / k
      have hc : 0 < c := div_pos hα hk
      set m := min (1 / 2 : ℝ) c
      have hm_pos : 0 < m := lt_min (by norm_num) hc
      refine ⟨(2 : ℝ) ^ α * (m⁻¹) ^ k, by positivity, fun t ht s hs u hu hu2 => ?_⟩
      have hs_pos : 0 < |s| := by linarith
      set v := |s| * u
      have hv_pos : 0 < v := mul_pos hs_pos hu.1
      have hv_le2 : v ≤ 2 := by
        have := mul_le_mul_of_nonneg_left hu2 (le_of_lt hs_pos)
        rwa [mul_div_cancel₀ _ (ne_of_gt hs_pos)] at this
      have hu_eq : u = v / |s| := by
        simp only [v]; rw [mul_div_cancel_left₀ _ (ne_of_gt hs_pos)]
      obtain ⟨_, _, _, hy_lo, _, _, hlog1⟩ := mid_t_y_bounds ht.1 ht.2 hu.1 hu.2
      have hy_pos : 0 < u * (t * (2 - t * u)) := by linarith [hu.1]
      have harg_le : Real.exp 1 / (u * (t * (2 - t * u))) ≤ (Real.exp 1 + |s|) ^ 2 * (2 / v) := by
        have h1 : Real.exp 1 / (u * (t * (2 - t * u))) ≤ Real.exp 1 / ((5 / 8 : ℝ) * u) :=
          div_le_div_of_nonneg_left (le_of_lt (Real.exp_pos 1)) (by linarith [hu.1]) hy_lo
        have h2 : Real.exp 1 / ((5 / 8 : ℝ) * u) ≤ (Real.exp 1 + |s|) ^ 2 * (2 / v) := by
          rw [hu_eq, div_le_iff₀ (by positivity)]
          have hmul : (8 / 5 : ℝ) * Real.exp 1 * |s| ≤ 2 * (Real.exp 1 + |s|) ^ 2 := by
            nlinarith [exp_one_le_four, Real.exp_pos 1]
          have hrew : (Real.exp 1 + |s|) ^ 2 * (2 / v) * (5 / 8 * (v / |s|)) =
              (5 / 8) * (2 * (Real.exp 1 + |s|) ^ 2) / |s| := by
            field_simp [ne_of_gt hv_pos, ne_of_gt hs_pos]
            all_goals ring
          rw [hrew, le_div_iff₀ hs_pos]
          nlinarith
        exact le_trans h1 h2
      set z := Real.log (2 / v)
      have hz_nn : 0 ≤ z := Real.log_nonneg ((one_le_div hv_pos).mpr hv_le2)
      have hLs_ge1 : 1 ≤ Real.log (Real.exp 1 + |s|) := log_exp_add_ge_one (abs_nonneg s)
      have hlog_le : logFunc t u ≤ (2 + z) * Real.log (Real.exp 1 + |s|) := by
        unfold logFunc
        calc Real.log (Real.exp 1 / (u * (t * (2 - t * u))))
            ≤ Real.log ((Real.exp 1 + |s|) ^ 2 * (2 / v)) :=
              Real.log_le_log (div_pos (Real.exp_pos 1) hy_pos) harg_le
          _ = 2 * Real.log (Real.exp 1 + |s|) + z := by
              rw [Real.log_mul (ne_of_gt (sq_pos_of_pos (by linarith [Real.exp_pos 1])))
                (ne_of_gt (div_pos (by norm_num) hv_pos)), Real.log_pow]
              push_cast; rfl
          _ ≤ (2 + z) * Real.log (Real.exp 1 + |s|) := by nlinarith
      have hlin : m * (2 + z) ≤ Real.exp (c * z) := by
        have hm1 : m ≤ 1 / 2 := min_le_left _ _
        have hm2 : m ≤ c := min_le_right _ _
        calc m * (2 + z) = 2 * m + m * z := by ring
          _ ≤ 1 + c * z := by nlinarith
          _ ≤ Real.exp (c * z) := by linarith [Real.add_one_le_exp (c * z)]
      have h2z : 2 + z ≤ m⁻¹ * Real.exp (c * z) := by
        have hmul := mul_le_mul_of_nonneg_left hlin (inv_nonneg.mpr (le_of_lt hm_pos))
        rwa [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hm_pos), one_mul] at hmul
      have h2z_pow : (2 + z) ^ k ≤ (m⁻¹) ^ k * Real.exp (α * z) := by
        calc (2 + z) ^ k ≤ (m⁻¹ * Real.exp (c * z)) ^ k :=
              Real.rpow_le_rpow (by linarith) h2z (le_of_lt hk)
          _ = (m⁻¹) ^ k * (Real.exp (c * z)) ^ k :=
              Real.mul_rpow (inv_nonneg.mpr (le_of_lt hm_pos)) (le_of_lt (Real.exp_pos _))
          _ = (m⁻¹) ^ k * Real.exp (α * z) := by
              congr 1; rw [← Real.exp_mul]; congr 1
              have hck : c * k = α := div_mul_cancel₀ α (ne_of_gt hk)
              rw [← hck]; ring
      have hv_pow : v ^ α = (2 : ℝ) ^ α * Real.exp (-(α * z)) := by
        have hv_eq : v = 2 * Real.exp (-z) := by
          simp only [z]
          rw [Real.exp_neg, Real.exp_log (div_pos (by norm_num) hv_pos), inv_div,
            mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
        conv_lhs => rw [hv_eq]
        rw [Real.mul_rpow (by norm_num) (le_of_lt (Real.exp_pos _)), ← Real.exp_mul]
        congr 2; ring
      have hv_prod : v ^ α * (2 + z) ^ k ≤ (2 : ℝ) ^ α * (m⁻¹) ^ k := by
        calc v ^ α * (2 + z) ^ k
            ≤ (2 : ℝ) ^ α * Real.exp (-(α * z)) * ((m⁻¹) ^ k * Real.exp (α * z)) := by
              rw [hv_pow]
              exact mul_le_mul_of_nonneg_left h2z_pow (by positivity)
          _ = (2 : ℝ) ^ α * (m⁻¹) ^ k * (Real.exp (-(α * z)) * Real.exp (α * z)) := by ring
          _ = (2 : ℝ) ^ α * (m⁻¹) ^ k := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      have hu_pow : u ^ α = |s| ^ (-α) * v ^ α := by
        rw [hu_eq, div_eq_mul_inv, Real.mul_rpow (le_of_lt hv_pos) (inv_nonneg.mpr (le_of_lt hs_pos)),
          Real.inv_rpow (le_of_lt hs_pos), Real.rpow_neg (le_of_lt hs_pos), mul_comm]
      have hlog1' : 1 ≤ logFunc t u := hlog1
      have hlog_pow : (logFunc t u) ^ k ≤ (2 + z) ^ k * (Real.log (Real.exp 1 + |s|)) ^ k := by
        calc (logFunc t u) ^ k
            ≤ ((2 + z) * Real.log (Real.exp 1 + |s|)) ^ k :=
              Real.rpow_le_rpow (by linarith [hlog1']) hlog_le (le_of_lt hk)
          _ = (2 + z) ^ k * (Real.log (Real.exp 1 + |s|)) ^ k :=
              Real.mul_rpow (by linarith) (by linarith)
      change u ^ α * (logFunc t u) ^ k ≤ _
      calc u ^ α * (logFunc t u) ^ k
          ≤ (|s| ^ (-α) * v ^ α) * ((2 + z) ^ k * (Real.log (Real.exp 1 + |s|)) ^ k) := by
            rw [hu_pow]
            exact mul_le_mul_of_nonneg_left hlog_pow (by positivity)
        _ = (v ^ α * (2 + z) ^ k) * (|s| ^ (-α) * (Real.log (Real.exp 1 + |s|)) ^ k) := by ring
        _ ≤ ((2 : ℝ) ^ α * (m⁻¹) ^ k) * (|s| ^ (-α) * (Real.log (Real.exp 1 + |s|)) ^ k) :=
            mul_le_mul_of_nonneg_right hv_prod (by positivity)
        _ = (2 : ℝ) ^ α * (m⁻¹) ^ k * |s| ^ (-α) * (Real.log (Real.exp 1 + |s|)) ^ k := by ring
  obtain ⟨C₀, hC₀, hcore⟩ := hpt_core
  set C : ℝ := 2 * (4 : ℝ) ^ α * C₀ * (2 : ℝ) ^ (1 + α)
  refine ⟨C, by positivity, fun t ht s hs => ?_⟩
  have hs_pos : 0 < |s| := by linarith
  set B : ℝ := (4 : ℝ) ^ α * C₀ * |s| ^ (-α) * (Real.log (Real.exp 1 + |s|)) ^ (-b)
  have hB_nn : 0 ≤ B :=
    mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (le_of_lt hC₀))
      (Real.rpow_nonneg (le_of_lt hs_pos) _))
      (Real.rpow_nonneg (le_trans zero_le_one (log_exp_add_ge_one (abs_nonneg s))) _)
  have hg_int : Integrable ((Ioc (0 : ℝ) (2 / |s|)).indicator (fun _ => B))
      (volume.restrict (Ioc (0 : ℝ) (1 / t - 1 / 2))) := by
    rw [integrable_indicator_iff measurableSet_Ioc]
    refine integrableOn_const (ne_of_lt ?_)
    calc volume.restrict (Ioc (0 : ℝ) (1 / t - 1 / 2)) (Ioc (0 : ℝ) (2 / |s|))
        ≤ volume (Ioc (0 : ℝ) (2 / |s|)) := Measure.restrict_apply_le _ _
      _ < ⊤ := by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top
  have hpt : ∀ u ∈ Ioc (0 : ℝ) (1 / t - 1 / 2),
      ‖((zetaBump (|s| * u) * bumpReal (1 / t - u) * (t * (2 - t * u)) ^ α *
          u ^ α * (logFunc t u) ^ (-b) : ℝ) : ℂ) * ePhase ((-s) * u)‖ ≤
        (Ioc (0 : ℝ) (2 / |s|)).indicator (fun _ => B) u := by
    intro u hu
    rw [norm_mul, norm_ePhase, mul_one, Complex.norm_real, Real.norm_eq_abs]
    by_cases hu2 : u ≤ 2 / |s|
    · have hmem : u ∈ Ioc (0 : ℝ) (2 / |s|) := ⟨hu.1, hu2⟩
      rw [Set.indicator_of_mem hmem]
      obtain ⟨_, h2_lo, h2_hi, _, _, _, hlog1⟩ := mid_t_y_bounds ht.1 ht.2 hu.1 hu.2
      have hw_pos : 0 < t * (2 - t * u) := by nlinarith [ht.1]
      have hw_le : t * (2 - t * u) ≤ 4 := by nlinarith [ht.2]
      have hw_pow : (t * (2 - t * u)) ^ α ≤ (4 : ℝ) ^ α :=
        Real.rpow_le_rpow (le_of_lt hw_pos) hw_le (le_of_lt hα)
      have hlog_nn : 0 ≤ (logFunc t u) ^ (-b) :=
        Real.rpow_nonneg (by unfold logFunc; linarith) _
      have hprod_nn : 0 ≤ zetaBump (|s| * u) * bumpReal (1 / t - u) * (t * (2 - t * u)) ^ α *
          u ^ α * (logFunc t u) ^ (-b) :=
        mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg zetaBump.nonneg bumpReal.nonneg)
          (Real.rpow_nonneg (le_of_lt hw_pos) _)) (Real.rpow_nonneg (le_of_lt hu.1) _)) hlog_nn
      rw [abs_of_nonneg hprod_nn]
      have hzb : zetaBump (|s| * u) * bumpReal (1 / t - u) ≤ 1 := by
        nlinarith [zetaBump.nonneg (x := |s| * u), zetaBump.le_one (x := |s| * u),
          bumpReal.nonneg (x := 1 / t - u), bumpReal.le_one (x := 1 / t - u)]
      have hprod1 : zetaBump (|s| * u) * bumpReal (1 / t - u) * (t * (2 - t * u)) ^ α ≤ (4 : ℝ) ^ α := by
        nlinarith [Real.rpow_nonneg (le_of_lt hw_pos) α,
          mul_nonneg (zetaBump.nonneg (x := |s| * u)) (bumpReal.nonneg (x := 1 / t - u))]
      have hcore_u := hcore t ht s hs u hu hu2
      calc zetaBump (|s| * u) * bumpReal (1 / t - u) * (t * (2 - t * u)) ^ α *
              u ^ α * (logFunc t u) ^ (-b)
          = (zetaBump (|s| * u) * bumpReal (1 / t - u) * (t * (2 - t * u)) ^ α) *
              (u ^ α * (logFunc t u) ^ (-b)) := by ring
        _ ≤ (4 : ℝ) ^ α * (C₀ * |s| ^ (-α) * (Real.log (Real.exp 1 + |s|)) ^ (-b)) :=
            mul_le_mul hprod1 hcore_u (mul_nonneg (Real.rpow_nonneg (le_of_lt hu.1) _) hlog_nn) (by positivity)
        _ = B := by simp only [B]; ring
    · push_neg at hu2
      have hnot : u ∉ Ioc (0 : ℝ) (2 / |s|) := fun h => not_le_of_gt hu2 h.2
      rw [Set.indicator_of_notMem hnot]
      have hge2 : 2 ≤ |(|s| * u)| := by
        rw [abs_of_pos (mul_pos hs_pos hu.1)]
        have := mul_lt_mul_of_pos_left hu2 hs_pos
        rw [mul_div_cancel₀ _ (ne_of_gt hs_pos)] at this
        exact le_of_lt this
      rw [zetaBump_eq_zero hge2]; simp
  have hnorm_le : ‖∫ u in Ioc (0 : ℝ) (1 / t - 1 / 2),
      ((zetaBump (|s| * u) * bumpReal (1 / t - u) * (t * (2 - t * u)) ^ α *
        u ^ α * (logFunc t u) ^ (-b) : ℝ) : ℂ) * ePhase ((-s) * u)‖ ≤ (2 / |s|) * B := by
    calc ‖∫ u in Ioc (0 : ℝ) (1 / t - 1 / 2),
            ((zetaBump (|s| * u) * bumpReal (1 / t - u) * (t * (2 - t * u)) ^ α *
              u ^ α * (logFunc t u) ^ (-b) : ℝ) : ℂ) * ePhase ((-s) * u)‖
        ≤ ∫ u in Ioc (0 : ℝ) (1 / t - 1 / 2), (Ioc (0 : ℝ) (2 / |s|)).indicator (fun _ => B) u := by
          refine norm_integral_le_of_norm_le hg_int ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
          exact hpt u hu
      _ = B * (volume.restrict (Ioc (0 : ℝ) (1 / t - 1 / 2))).real (Ioc (0 : ℝ) (2 / |s|)) := by
          rw [integral_indicator measurableSet_Ioc, setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ B * (2 / |s|) := by
          refine mul_le_mul_of_nonneg_left ?_ hB_nn
          dsimp only [Measure.real]
          have hvol_le : volume.restrict (Ioc (0 : ℝ) (1 / t - 1 / 2)) (Ioc (0 : ℝ) (2 / |s|)) ≤
              ENNReal.ofReal (2 / |s|) := by
            calc volume.restrict (Ioc (0 : ℝ) (1 / t - 1 / 2)) (Ioc (0 : ℝ) (2 / |s|))
                ≤ volume (Ioc (0 : ℝ) (2 / |s|)) := Measure.restrict_apply_le _ _
              _ = ENNReal.ofReal (2 / |s|) := by rw [Real.volume_Ioc, sub_zero]
          exact (ENNReal.toReal_le_of_le_ofReal (by positivity) hvol_le)
      _ = (2 / |s|) * B := mul_comm _ _
  have hs_cmp : |s| ^ (-1 - α) ≤ (2 : ℝ) ^ (1 + α) * (1 + |s|) ^ (-1 - α) := by
    have h1s : 1 + |s| ≤ 2 * |s| := by linarith
    have hle := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < 1 + |s|) h1s (by linarith : -1 - α ≤ 0)
    rw [Real.mul_rpow (by norm_num) (le_of_lt hs_pos)] at hle
    have hmul := mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (1 + α))
    have hcancel : (2 : ℝ) ^ (1 + α) * ((2 : ℝ) ^ (-1 - α) * |s| ^ (-1 - α)) = |s| ^ (-1 - α) := by
      rw [← mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
        show (1 + α) + (-1 - α) = 0 by ring, Real.rpow_zero, one_mul]
    rwa [hcancel] at hmul
  have hs_mul : (2 / |s|) * |s| ^ (-α) = 2 * |s| ^ (-1 - α) := by
    rw [div_eq_mul_inv, mul_assoc, ← Real.rpow_neg_one, ← Real.rpow_add hs_pos]
    congr 2
  calc ‖∫ u in Ioc (0 : ℝ) (1 / t - 1 / 2),
          ((zetaBump (|s| * u) * bumpReal (1 / t - u) * (t * (2 - t * u)) ^ α *
            u ^ α * (logFunc t u) ^ (-b) : ℝ) : ℂ) * ePhase ((-s) * u)‖
      ≤ (2 / |s|) * B := hnorm_le
    _ = ((2 / |s|) * |s| ^ (-α)) * ((4 : ℝ) ^ α * C₀ * (Real.log (Real.exp 1 + |s|)) ^ (-b)) := by
        simp only [B]; ring
    _ = 2 * |s| ^ (-1 - α) * ((4 : ℝ) ^ α * C₀ * (Real.log (Real.exp 1 + |s|)) ^ (-b)) := by
        rw [hs_mul]
    _ ≤ 2 * ((2 : ℝ) ^ (1 + α) * (1 + |s|) ^ (-1 - α)) *
          ((4 : ℝ) ^ α * C₀ * (Real.log (Real.exp 1 + |s|)) ^ (-b)) := by
        have hnn : 0 ≤ (4 : ℝ) ^ α * C₀ * (Real.log (Real.exp 1 + |s|)) ^ (-b) :=
          mul_nonneg (mul_nonneg (by positivity) (le_of_lt hC₀))
            (Real.rpow_nonneg (le_trans zero_le_one (log_exp_add_ge_one (abs_nonneg s))) _)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs_cmp (by norm_num)) hnn
    _ = C * (1 + |s|) ^ (-1 - α) * (Real.log (Real.exp 1 + |s|)) ^ (-b) := by
        simp only [C]; ring

private def hFarReal (d : ℕ) (p b t s u : ℝ) : ℝ :=
  if u ∈ Ioo (0 : ℝ) (1 / t) then
    (1 - zetaBump (|s| * u)) * bumpReal (1 / t - u) *
      (t * (2 - t * u)) ^ alphaBR d p * u ^ alphaBR d p * (logFunc t u) ^ (-b)
  else 0

private lemma contDiff_hFarReal (d : ℕ) (p b : ℝ) {t s : ℝ} (ht1 : 1 / 2 < t) (ht2 : t < 2)
    (hs : 100 ≤ |s|) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (hFarReal d p b t s) := by
  have ht_pos : 0 < t := by linarith
  have hs_pos : 0 < |s| := by linarith
  have hcd_Ioo : ContDiffOn ℝ (∞ : WithTop ℕ∞)
      (fun u => (1 - zetaBump (|s| * u)) * bumpReal (1 / t - u) *
        (t * (2 - t * u)) ^ alphaBR d p * u ^ alphaBR d p * (logFunc t u) ^ (-b))
      (Ioo (0 : ℝ) (1 / t)) := by
    have h1 : ContDiffOn ℝ (∞ : WithTop ℕ∞) (fun u => 1 - zetaBump (|s| * u)) (Ioo (0 : ℝ) (1 / t)) :=
      (contDiff_const.sub (zetaBump.contDiff.comp (contDiff_const.mul contDiff_id))).contDiffOn
    have h2 : ContDiffOn ℝ (∞ : WithTop ℕ∞) (fun u => bumpReal (1 / t - u)) (Ioo (0 : ℝ) (1 / t)) :=
      (bumpReal.contDiff.comp (contDiff_const.sub contDiff_id)).contDiffOn
    have h3 : ContDiffOn ℝ (∞ : WithTop ℕ∞) (fun u => (t * (2 - t * u)) ^ alphaBR d p) (Ioo (0 : ℝ) (1 / t)) := by
      refine contDiffOn_rpow_pos (contDiffOn_const.mul (contDiffOn_const.sub (contDiffOn_const.mul contDiffOn_id))) ?_
      intro u hu
      have htu : t * u < 1 := by
        have := mul_lt_mul_of_pos_left hu.2 ht_pos
        rwa [mul_one_div_cancel (ne_of_gt ht_pos)] at this
      exact mul_pos ht_pos (by linarith)
    have h4 : ContDiffOn ℝ (∞ : WithTop ℕ∞) (fun u : ℝ => u ^ alphaBR d p) (Ioo (0 : ℝ) (1 / t)) :=
      contDiffOn_rpow_pos contDiffOn_id fun _ hu => hu.1
    have h5 : ContDiffOn ℝ (∞ : WithTop ℕ∞) (fun u => (logFunc t u) ^ (-b)) (Ioo (0 : ℝ) (1 / t)) :=
      contDiffOn_rpow_pos (contDiffOn_logFunc ht_pos) fun u hu =>
        lt_of_lt_of_le one_pos (logFunc_ge_one_on_Ioo ht_pos hu)
    exact (((h1.mul h2).mul h3).mul h4).mul h5
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ Ioo (0 : ℝ) (1 / t)
  · refine (hcd_Ioo.contDiffAt (isOpen_Ioo.mem_nhds hx)).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    unfold hFarReal; rw [if_pos hy]
  · by_cases hx0 : x ≤ 0
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      have hx_mem : x ∈ Iio (1 / |s|) := lt_of_le_of_lt hx0 (div_pos one_pos hs_pos)
      filter_upwards [isOpen_Iio.mem_nhds hx_mem] with y hy
      unfold hFarReal
      split_ifs with hyI
      · have hy1 : |(|s| * y)| ≤ 1 := by
          rw [abs_of_pos (mul_pos hs_pos hyI.1)]
          have := mul_lt_mul_of_pos_left hy hs_pos
          rw [mul_one_div_cancel (ne_of_gt hs_pos)] at this
          exact le_of_lt this
        rw [zetaBump_eq_one hy1]; simp
      · rfl
    · push_neg at hx0
      have hx1 : 1 / t ≤ x := by
        by_contra hlt; push_neg at hlt; exact hx ⟨hx0, hlt⟩
      refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      have hx_mem : x ∈ Ioi (1 / t - 1 / 2) := by change 1 / t - 1 / 2 < x; linarith
      filter_upwards [isOpen_Ioi.mem_nhds hx_mem] with y hy
      unfold hFarReal
      split_ifs with hyI
      · have hdist : bumpReal.rOut ≤ dist (1 / t - y) 1 := by
          rw [Real.dist_eq, abs_of_neg (by linarith [hy.out] : 1 / t - y - 1 < 0)]
          change (1 / 2 : ℝ) ≤ -(1 / t - y - 1); linarith [hy.out]
        rw [bumpReal.zero_of_le_dist hdist]; simp
      · rfl

private lemma hFarReal_eq_zero_of_lt_inv {d : ℕ} {p b t s u : ℝ} (hs : 0 < |s|) (hu : u < 1 / |s|) :
    hFarReal d p b t s u = 0 := by
  unfold hFarReal
  split_ifs with huI
  · have hu1 : |(|s| * u)| ≤ 1 := by
      rw [abs_of_pos (mul_pos hs huI.1)]
      have := mul_lt_mul_of_pos_left hu hs
      rw [mul_one_div_cancel (ne_of_gt hs)] at this
      exact le_of_lt this
    rw [zetaBump_eq_one hu1]; simp
  · rfl

private lemma hFarReal_eq_zero_of_gt_end {d : ℕ} {p b t s u : ℝ} (hu : 1 / t - 1 / 2 < u) :
    hFarReal d p b t s u = 0 := by
  unfold hFarReal
  split_ifs with huI
  · have hdist : bumpReal.rOut ≤ dist (1 / t - u) 1 := by
      rw [Real.dist_eq, abs_of_neg (by linarith : 1 / t - u - 1 < 0)]
      change (1 / 2 : ℝ) ≤ -(1 / t - u - 1); linarith
    rw [bumpReal.zero_of_le_dist hdist]; simp
  · rfl

private lemma kappa1D_mid_t_far_bound
    {d : ℕ} (hd : 3 ≤ d) {p : ℝ} (hp1 : 1 < p) (hpc : p < pCrit d) (b : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Ioo (1 / 2 : ℝ) (2 : ℝ), ∀ s : ℝ, 100 ≤ |s| →
      ‖∫ u in Ioc (0 : ℝ) (1 / t - 1 / 2),
        (((1 - zetaBump (|s| * u)) * bumpReal (1 / t - u) * (t * (2 - t * u)) ^ alphaBR d p *
          u ^ alphaBR d p * (logFunc t u) ^ (-b) : ℝ) : ℂ) * ePhase ((-s) * u)‖ ≤
        C * (1 + |s|) ^ (-1 - alphaBR d p) * (Real.log (Real.exp 1 + |s|)) ^ (-b) := by
  set α := alphaBR d p
  have hα : 0 < α := alphaBR_pos hd hp1 hpc
  set M : ℕ := Nat.ceil (α + 2 * max b 0) + 3
  have hM_ge : α + 2 * max b 0 + 3 ≤ (M : ℝ) := by
    have : α + 2 * max b 0 ≤ (Nat.ceil (α + 2 * max b 0) : ℝ) := Nat.le_ceil _
    simp only [M, Nat.cast_add, Nat.cast_ofNat]; linarith
  have hαM_lt : α - (M : ℝ) < -1 := by
    have : 0 ≤ max b 0 := le_max_right _ _
    linarith
  have hMα_pos : 0 < (M : ℝ) - α - 1 := by linarith
  -- Uniform derivative bounds for the 5 factors up to order M
  obtain ⟨C1, hC1, hbd1⟩ := iteratedDeriv_zetaBump_scale_le_bound M
  obtain ⟨B2, hB2, hbd2⟩ := iteratedDeriv_bumpReal_le_bound M
  obtain ⟨C3, hC3, hbd3⟩ := iteratedDeriv_sub_rpow_Iio_le_bound M α
  obtain ⟨C4, hC4, hbd4⟩ := iteratedDeriv_rpow_Ioi_le_bound M α
  obtain ⟨C5, hC5, hbd5⟩ := iteratedDeriv_logFunc_rpow_succ_le_bound M (-b)
  set A2 : ℝ := B2 * (3 / 2 : ℝ) ^ M
  set A3 : ℝ := (4 : ℝ) ^ α * C3 * (max ((5 / 8 : ℝ) ^ (α - (M : ℝ))) ((4 : ℝ) ^ α)) * (3 / 2 : ℝ) ^ M
  set A5 : ℝ := max C5 1
  have hA2_pos : 0 < A2 := by positivity
  have hA3_pos : 0 < A3 := by
    have hm : 0 < max ((5 / 8 : ℝ) ^ (α - (M : ℝ))) ((4 : ℝ) ^ α) :=
      lt_of_lt_of_le (Real.rpow_pos_of_pos (by norm_num) _) (le_max_right _ _)
    positivity
  have hA5_pos : 0 < A5 := lt_of_lt_of_le one_pos (le_max_right _ _)
  set C_der : ℝ := (2 : ℝ) ^ (4 * M) * C1 * A2 * A3 * C4 * A5
  have hCder_pos : 0 < C_der := by positivity
  -- Step 1: pointwise bound on |iteratedDeriv M (hFarReal d p b t s) u|
  have hfar_der : ∀ t ∈ Ioo (1 / 2 : ℝ) (2 : ℝ), ∀ s : ℝ, 100 ≤ |s| →
      ∀ u ∈ Ioc (0 : ℝ) (1 / t - 1 / 2),
        |iteratedDeriv M (hFarReal d p b t s) u| ≤
          C_der * u ^ (α - (M : ℝ)) * (logFunc t u) ^ (-b) := by
    intro t ht s hs u hu
    have ht_pos : 0 < t := by linarith [ht.1]
    have hs_pos : 0 < |s| := by linarith
    have hu_Ioo : u ∈ Ioo (0 : ℝ) (1 / t) := ⟨hu.1, by linarith [hu.2]⟩
    have hu_le32 : u ≤ 3 / 2 := by
      have h1t : 1 / t < 2 := by rw [div_lt_iff₀ ht_pos]; linarith [ht.1]
      linarith [hu.2]
    have h1_u : ∀ i ≤ M, (1 : ℝ) ≤ (3 / 2 : ℝ) ^ M * u ^ (-(i : ℝ)) := by
      intro i hi
      have hle : u ≤ 3 / 2 := hu_le32
      have hpow : u ^ (i : ℝ) ≤ (3 / 2 : ℝ) ^ M := by
        rw [Real.rpow_natCast]
        calc u ^ i ≤ (3 / 2 : ℝ) ^ i := pow_le_pow_left₀ (le_of_lt hu.1) hle i
          _ ≤ (3 / 2 : ℝ) ^ M := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3 / 2) hi
      have hmul := mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg (le_of_lt hu.1) (-(i : ℝ)))
      rw [← Real.rpow_add hu.1, add_neg_cancel, Real.rpow_zero] at hmul
      exact hmul
    set f1 : ℝ → ℝ := fun v => 1 - zetaBump (|s| * v)
    set f2 : ℝ → ℝ := fun v => bumpReal (1 / t - v)
    set f3 : ℝ → ℝ := fun v => (t * (2 - t * v)) ^ α
    set f4 : ℝ → ℝ := fun v => v ^ α
    set f5 : ℝ → ℝ := fun v => (logFunc t v) ^ (-b)
    have hcd1 : ContDiffOn ℝ (∞ : WithTop ℕ∞) f1 (Ioo (0 : ℝ) (1 / t)) :=
      (contDiff_const.sub (zetaBump.contDiff.comp (contDiff_const.mul contDiff_id))).contDiffOn
    have hcd2 : ContDiffOn ℝ (∞ : WithTop ℕ∞) f2 (Ioo (0 : ℝ) (1 / t)) :=
      (bumpReal.contDiff.comp (contDiff_const.sub contDiff_id)).contDiffOn
    have hcd3 : ContDiffOn ℝ (∞ : WithTop ℕ∞) f3 (Ioo (0 : ℝ) (1 / t)) := by
      refine contDiffOn_rpow_pos
        (contDiffOn_const.mul (contDiffOn_const.sub (contDiffOn_const.mul contDiffOn_id))) ?_
      intro v hv
      have htv : t * v < 1 := by
        have := mul_lt_mul_of_pos_left hv.2 ht_pos
        rwa [mul_one_div_cancel (ne_of_gt ht_pos)] at this
      exact mul_pos ht_pos (by linarith)
    have hcd4 : ContDiffOn ℝ (∞ : WithTop ℕ∞) f4 (Ioo (0 : ℝ) (1 / t)) :=
      contDiffOn_rpow_pos contDiffOn_id fun _ hv => hv.1
    have hcd5 : ContDiffOn ℝ (∞ : WithTop ℕ∞) f5 (Ioo (0 : ℝ) (1 / t)) :=
      contDiffOn_rpow_pos (contDiffOn_logFunc ht_pos) fun v hv =>
        lt_of_lt_of_le one_pos (logFunc_ge_one_on_Ioo ht_pos hv)
    have heq_far : hFarReal d p b t s =ᶠ[nhds u] fun v => (((f1 v * f2 v) * f3 v) * f4 v) * f5 v := by
      filter_upwards [isOpen_Ioo.mem_nhds hu_Ioo] with v hv
      unfold hFarReal; rw [if_pos hv]
    rw [eventuallyEq_iteratedDeriv M heq_far]
    have hf1 : ∀ i ≤ M, |iteratedDeriv i f1 u| ≤ C1 * u ^ ((0 : ℝ) - (i : ℝ)) := by
      intro i hi; rw [zero_sub]; exact hbd1 i hi s (by linarith) u hu.1
    have hf2 : ∀ i ≤ M, |iteratedDeriv i f2 u| ≤ A2 * u ^ ((0 : ℝ) - (i : ℝ)) := by
      intro i hi
      rw [zero_sub]
      have hcomp := iteratedDeriv_comp_sub_left (1 / t) i bumpReal.contDiff u
      rw [show f2 = fun y => bumpReal (1 / t - y) from rfl, hcomp, smul_eq_mul, abs_mul,
        abs_pow, abs_neg, abs_one, one_pow, one_mul]
      calc |iteratedDeriv i bumpReal (1 / t - u)|
          ≤ B2 := hbd2 i hi (1 / t - u)
        _ = B2 * 1 := (mul_one _).symm
        _ ≤ B2 * ((3 / 2 : ℝ) ^ M * u ^ (-(i : ℝ))) := mul_le_mul_of_nonneg_left (h1_u i hi) (le_of_lt hB2)
        _ = A2 * u ^ (-(i : ℝ)) := by simp only [A2]; ring
    have hf3 : ∀ i ≤ M, |iteratedDeriv i f3 u| ≤ A3 * u ^ ((0 : ℝ) - (i : ℝ)) := by
      intro i hi
      rw [zero_sub]
      have h2t_gt : u < 2 / t := by
        have : 1 / t < 2 / t := div_lt_div_of_pos_right (by norm_num) ht_pos
        linarith [hu_Ioo.2]
      have hfac : f3 =ᶠ[nhds u] fun v => (t ^ 2) ^ α * (2 / t - v) ^ α := by
        filter_upwards [isOpen_Ioo.mem_nhds hu_Ioo] with v hv
        have htv : t * v < 1 := by
          have := mul_lt_mul_of_pos_left hv.2 ht_pos
          rwa [mul_one_div_cancel (ne_of_gt ht_pos)] at this
        have h2tv : 0 < 2 / t - v := by rw [sub_pos, lt_div_iff₀ ht_pos]; linarith
        have hmul_eq : t * (2 - t * v) = t ^ 2 * (2 / t - v) := by
          field_simp [ne_of_gt ht_pos]
          all_goals ring
        simp only [f3, hmul_eq]
        exact Real.mul_rpow (sq_nonneg t) (le_of_lt h2tv)
      have hcd_sub : ContDiffOn ℝ (∞ : WithTop ℕ∞) (fun v : ℝ => (2 / t - v) ^ α) (Ioo (0 : ℝ) (1 / t)) :=
        contDiffOn_rpow_pos (contDiffOn_const.sub contDiffOn_id) fun v hv => by
          have htv : t * v < 1 := by
            have := mul_lt_mul_of_pos_left hv.2 ht_pos
            rwa [mul_one_div_cancel (ne_of_gt ht_pos)] at this
          rw [sub_pos, lt_div_iff₀ ht_pos]; linarith
      rw [eventuallyEq_iteratedDeriv i hfac,
        iteratedDeriv_const_mul_on isOpen_Ioo ((t ^ 2) ^ α) i hcd_sub u hu_Ioo,
        abs_mul, abs_of_pos (Real.rpow_pos_of_pos (sq_pos_of_pos ht_pos) _)]
      have ht2_le : (t ^ 2) ^ α ≤ (4 : ℝ) ^ α :=
        Real.rpow_le_rpow (sq_nonneg t) (by nlinarith [ht.1, ht.2]) (le_of_lt hα)
      obtain ⟨_, h2tu_lo, h2tu_hi, _, _, _, _⟩ := mid_t_y_bounds ht.1 ht.2 hu.1 hu.2
      have hw_lo : (5 / 8 : ℝ) ≤ 2 / t - u := by
        have hdiv_eq : 2 / t - u = (2 - t * u) / t := by field_simp [ne_of_gt ht_pos]
        rw [hdiv_eq, le_div_iff₀ ht_pos]; nlinarith [ht.2]
      have hw_hi : 2 / t - u ≤ 4 := by
        have hdiv_eq : 2 / t - u = (2 - t * u) / t := by field_simp [ne_of_gt ht_pos]
        rw [hdiv_eq, div_le_iff₀ ht_pos]; nlinarith [ht.1]
      have hw_rpow : (2 / t - u) ^ (α - (i : ℝ)) ≤
          max ((5 / 8 : ℝ) ^ (α - (M : ℝ))) ((4 : ℝ) ^ α) := by
        by_cases h1 : 1 ≤ 2 / t - u
        · refine le_trans ?_ (le_max_right _ _)
          calc (2 / t - u) ^ (α - (i : ℝ))
              ≤ (2 / t - u) ^ α := Real.rpow_le_rpow_of_exponent_le h1 (by linarith [Nat.cast_nonneg (α := ℝ) i])
            _ ≤ (4 : ℝ) ^ α := Real.rpow_le_rpow (by linarith) hw_hi (le_of_lt hα)
        · push_neg at h1
          refine le_trans ?_ (le_max_left _ _)
          have hle_exp : (2 / t - u) ^ (α - (i : ℝ)) ≤ (2 / t - u) ^ (α - (M : ℝ)) := by
            have hinv : 1 ≤ (2 / t - u)⁻¹ := (one_le_inv₀ (by linarith)).mpr (le_of_lt h1)
            have hmi : (α - (M : ℝ)) ≤ α - (i : ℝ) := by
              have : (i : ℝ) ≤ (M : ℝ) := by exact_mod_cast hi
              linarith
            have hneg := Real.rpow_le_rpow_of_exponent_le hinv (by linarith : -(α - (i : ℝ)) ≤ -(α - (M : ℝ)))
            rwa [Real.inv_rpow (by linarith), Real.inv_rpow (by linarith),
              Real.rpow_neg (by linarith), Real.rpow_neg (by linarith), inv_inv, inv_inv] at hneg
          have hneg_exp : α - (M : ℝ) ≤ 0 := by linarith
          exact le_trans hle_exp (Real.rpow_le_rpow_of_nonpos (by norm_num) hw_lo hneg_exp)
      have hb3 := hbd3 i hi (2 / t) u h2t_gt
      have hmax_pos : 0 ≤ max ((5 / 8 : ℝ) ^ (α - (M : ℝ))) ((4 : ℝ) ^ α) :=
        le_trans (Real.rpow_nonneg (by norm_num) _) (le_max_right _ _)
      have hprod3 : (t ^ 2) ^ α * |iteratedDeriv i (fun v : ℝ => (2 / t - v) ^ α) u| ≤
          (4 : ℝ) ^ α * C3 * max ((5 / 8 : ℝ) ^ (α - (M : ℝ))) ((4 : ℝ) ^ α) := by
        calc (t ^ 2) ^ α * |iteratedDeriv i (fun v : ℝ => (2 / t - v) ^ α) u|
            ≤ (4 : ℝ) ^ α * (C3 * (2 / t - u) ^ (α - (i : ℝ))) :=
              mul_le_mul ht2_le hb3 (abs_nonneg _) (by positivity)
          _ ≤ (4 : ℝ) ^ α * (C3 * max ((5 / 8 : ℝ) ^ (α - (M : ℝ))) ((4 : ℝ) ^ α)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw_rpow (le_of_lt hC3)) (by positivity)
          _ = _ := by ring
      calc (t ^ 2) ^ α * |iteratedDeriv i (fun v : ℝ => (2 / t - v) ^ α) u|
          ≤ ((4 : ℝ) ^ α * C3 * max ((5 / 8 : ℝ) ^ (α - (M : ℝ))) ((4 : ℝ) ^ α)) * 1 := by linarith
        _ ≤ ((4 : ℝ) ^ α * C3 * max ((5 / 8 : ℝ) ^ (α - (M : ℝ))) ((4 : ℝ) ^ α)) *
              ((3 / 2 : ℝ) ^ M * u ^ (-(i : ℝ))) :=
            mul_le_mul_of_nonneg_left (h1_u i hi) (by positivity)
        _ = A3 * u ^ (-(i : ℝ)) := by simp only [A3]; ring
    have hf4 : ∀ i ≤ M, |iteratedDeriv i f4 u| ≤ C4 * u ^ (α - (i : ℝ)) :=
      fun i hi => hbd4 i hi u hu.1
    have hlog1 : 1 ≤ logFunc t u := logFunc_ge_one_on_Ioo ht_pos hu_Ioo
    have hlog_pos : 0 < logFunc t u := by linarith
    have hf5 : ∀ i ≤ M, |iteratedDeriv i f5 u| ≤ (A5 * (logFunc t u) ^ (-b)) * u ^ ((0 : ℝ) - (i : ℝ)) := by
      intro i hi
      cases i with
      | zero =>
        rw [iteratedDeriv_zero, Nat.cast_zero, sub_zero, Real.rpow_zero, mul_one,
          abs_of_pos (Real.rpow_pos_of_pos hlog_pos _)]
        have hA5_ge : 1 ≤ A5 := le_max_right _ _
        nlinarith [Real.rpow_pos_of_pos hlog_pos (-b)]
      | succ k =>
        have hk : k ≤ M := le_trans (Nat.le_succ k) hi
        have h1 := hbd5 k hk t ht u hu
        have hlog_le : (logFunc t u) ^ (-b - 1) ≤ (logFunc t u) ^ (-b) :=
          Real.rpow_le_rpow_of_exponent_le hlog1 (by linarith)
        have hC5_le : C5 ≤ A5 := le_max_left _ _
        rw [zero_sub]
        calc |iteratedDeriv (k + 1) f5 u|
            ≤ C5 * u ^ (-((k + 1 : ℕ) : ℝ)) * (logFunc t u) ^ (-b - 1) := h1
          _ ≤ A5 * u ^ (-((k + 1 : ℕ) : ℝ)) * (logFunc t u) ^ (-b) := by
              have hu_nn : 0 ≤ u ^ (-((k + 1 : ℕ) : ℝ)) := Real.rpow_nonneg (le_of_lt hu.1) _
              calc C5 * u ^ (-((k + 1 : ℕ) : ℝ)) * (logFunc t u) ^ (-b - 1)
                  ≤ A5 * u ^ (-((k + 1 : ℕ) : ℝ)) * (logFunc t u) ^ (-b - 1) :=
                    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC5_le hu_nn)
                      (Real.rpow_nonneg (le_of_lt hlog_pos) _)
                _ ≤ A5 * u ^ (-((k + 1 : ℕ) : ℝ)) * (logFunc t u) ^ (-b) :=
                    mul_le_mul_of_nonneg_left hlog_le (mul_nonneg (le_of_lt hA5_pos) hu_nn)
          _ = (A5 * (logFunc t u) ^ (-b)) * u ^ (-((k + 1 : ℕ) : ℝ)) := by ring
    -- Combine the 5 factors via 4 applications of iteratedDeriv_mul_bound_of_rpow
    have h12 : ∀ j ≤ M, |iteratedDeriv j (fun v => f1 v * f2 v) u| ≤
        ((2 : ℝ) ^ M * C1 * A2) * u ^ ((0 : ℝ) - (j : ℝ)) := by
      intro j hj
      have hb := iteratedDeriv_mul_bound_of_rpow isOpen_Ioo hcd1 hcd2 hu_Ioo hu.1
        (le_of_lt hC1) (le_of_lt hA2_pos) (fun i hi => hf1 i (le_trans hi hj))
        (fun i hi => hf2 i (le_trans hi hj))
      rw [add_zero] at hb
      have h2le : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ M := pow_le_pow_right₀ (by norm_num) hj
      have hu_nn : 0 ≤ u ^ ((0 : ℝ) - (j : ℝ)) := Real.rpow_nonneg (le_of_lt hu.1) _
      calc |iteratedDeriv j (fun v => f1 v * f2 v) u|
          ≤ ((2 : ℝ) ^ j * C1 * A2) * u ^ ((0 : ℝ) - (j : ℝ)) := hb
        _ ≤ ((2 : ℝ) ^ M * C1 * A2) * u ^ ((0 : ℝ) - (j : ℝ)) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2le (le_of_lt hC1)) (le_of_lt hA2_pos)) hu_nn
    have h123 : ∀ j ≤ M, |iteratedDeriv j (fun v => (f1 v * f2 v) * f3 v) u| ≤
        ((2 : ℝ) ^ (2 * M) * C1 * A2 * A3) * u ^ ((0 : ℝ) - (j : ℝ)) := by
      intro j hj
      have hb := iteratedDeriv_mul_bound_of_rpow isOpen_Ioo (hcd1.mul hcd2) hcd3 hu_Ioo hu.1
        (by positivity) (le_of_lt hA3_pos) (fun i hi => h12 i (le_trans hi hj))
        (fun i hi => hf3 i (le_trans hi hj))
      rw [add_zero] at hb
      have h2le : (2 : ℝ) ^ j * (2 : ℝ) ^ M ≤ (2 : ℝ) ^ (2 * M) := by
        rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega)
      have hu_nn : 0 ≤ u ^ ((0 : ℝ) - (j : ℝ)) := Real.rpow_nonneg (le_of_lt hu.1) _
      calc |iteratedDeriv j (fun v => (f1 v * f2 v) * f3 v) u|
          ≤ ((2 : ℝ) ^ j * ((2 : ℝ) ^ M * C1 * A2) * A3) * u ^ ((0 : ℝ) - (j : ℝ)) := hb
        _ = ((2 : ℝ) ^ j * (2 : ℝ) ^ M) * (C1 * A2 * A3 * u ^ ((0 : ℝ) - (j : ℝ))) := by ring
        _ ≤ (2 : ℝ) ^ (2 * M) * (C1 * A2 * A3 * u ^ ((0 : ℝ) - (j : ℝ))) :=
            mul_le_mul_of_nonneg_right h2le (by positivity)
        _ = ((2 : ℝ) ^ (2 * M) * C1 * A2 * A3) * u ^ ((0 : ℝ) - (j : ℝ)) := by ring
    have h1234 : ∀ j ≤ M, |iteratedDeriv j (fun v => ((f1 v * f2 v) * f3 v) * f4 v) u| ≤
        ((2 : ℝ) ^ (3 * M) * C1 * A2 * A3 * C4) * u ^ (α - (j : ℝ)) := by
      intro j hj
      have hb := iteratedDeriv_mul_bound_of_rpow isOpen_Ioo ((hcd1.mul hcd2).mul hcd3) hcd4 hu_Ioo hu.1
        (by positivity) (le_of_lt hC4) (fun i hi => h123 i (le_trans hi hj))
        (fun i hi => hf4 i (le_trans hi hj))
      rw [zero_add] at hb
      have h2le : (2 : ℝ) ^ j * (2 : ℝ) ^ (2 * M) ≤ (2 : ℝ) ^ (3 * M) := by
        rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega)
      have hu_nn : 0 ≤ u ^ (α - (j : ℝ)) := Real.rpow_nonneg (le_of_lt hu.1) _
      calc |iteratedDeriv j (fun v => ((f1 v * f2 v) * f3 v) * f4 v) u|
          ≤ ((2 : ℝ) ^ j * ((2 : ℝ) ^ (2 * M) * C1 * A2 * A3) * C4) * u ^ (α - (j : ℝ)) := hb
        _ = ((2 : ℝ) ^ j * (2 : ℝ) ^ (2 * M)) * (C1 * A2 * A3 * C4 * u ^ (α - (j : ℝ))) := by ring
        _ ≤ (2 : ℝ) ^ (3 * M) * (C1 * A2 * A3 * C4 * u ^ (α - (j : ℝ))) :=
            mul_le_mul_of_nonneg_right h2le (by positivity)
        _ = ((2 : ℝ) ^ (3 * M) * C1 * A2 * A3 * C4) * u ^ (α - (j : ℝ)) := by ring
    have h12345 := iteratedDeriv_mul_bound_of_rpow isOpen_Ioo
      (((hcd1.mul hcd2).mul hcd3).mul hcd4) hcd5 hu_Ioo hu.1
      (by positivity) (mul_nonneg (le_of_lt hA5_pos) (Real.rpow_nonneg (le_of_lt hlog_pos) _))
      h1234 hf5
    rw [add_zero] at h12345
    have hpow4 : (2 : ℝ) ^ M * (2 : ℝ) ^ (3 * M) = (2 : ℝ) ^ (4 * M) := by
      rw [← pow_add]; congr 1; omega
    calc |iteratedDeriv M (fun v => (((f1 v * f2 v) * f3 v) * f4 v) * f5 v) u|
        ≤ ((2 : ℝ) ^ M * ((2 : ℝ) ^ (3 * M) * C1 * A2 * A3 * C4) * (A5 * (logFunc t u) ^ (-b))) *
            u ^ (α - (M : ℝ)) := h12345
      _ = ((2 : ℝ) ^ M * (2 : ℝ) ^ (3 * M)) * C1 * A2 * A3 * C4 * A5 *
            u ^ (α - (M : ℝ)) * (logFunc t u) ^ (-b) := by ring
      _ = C_der * u ^ (α - (M : ℝ)) * (logFunc t u) ^ (-b) := by rw [hpow4]
  -- Step 2: Assemble the global constant and bound the integral via M-fold IBP
  set C_log : ℝ := max ((4 : ℝ) ^ b) ((2 : ℝ) ^ (-b))
  have hClog_pos : 0 < C_log := lt_of_lt_of_le (Real.rpow_pos_of_pos (by norm_num) _) (le_max_left _ _)
  set C_part1 : ℝ := ((2 * Real.pi) ^ M)⁻¹ * (C_der * C_log / ((M : ℝ) - α - 1)) * (2 : ℝ) ^ (1 + α)
  set C_part2 : ℝ := ((2 * Real.pi) ^ M)⁻¹ * (C_der / ((M : ℝ) - α - 1)) *
    (2 : ℝ) ^ (1 + α + max b 0) * (4 : ℝ) ^ (max b 0)
  set C : ℝ := C_part1 + C_part2
  refine ⟨C, by positivity, fun t ht s hs => ?_⟩
  have ht_pos : 0 < t := by linarith [ht.1]
  have hs_pos : 0 < |s| := by linarith
  have hs_ne : -s ≠ 0 := by
    intro h
    have : s = 0 := by linarith
    rw [this, abs_zero] at hs
    linarith
  have hU_lt2 : 1 / t - 1 / 2 < 2 := by
    have h1t : 1 / t < 2 := by rw [div_lt_iff₀ ht_pos]; linarith [ht.1]
    linarith
  have h0U : 0 < 1 / t - 1 / 2 := by
    have : 1 / 2 < 1 / t := by rw [lt_div_iff₀ ht_pos]; linarith [ht.2]
    linarith
  -- Rewrite the Ioc integral as a 0..2 integral of hFarReal
  have hint_eq : ∫ u in Ioc (0 : ℝ) (1 / t - 1 / 2),
      (((1 - zetaBump (|s| * u)) * bumpReal (1 / t - u) * (t * (2 - t * u)) ^ α *
        u ^ α * (logFunc t u) ^ (-b) : ℝ) : ℂ) * ePhase ((-s) * u) =
      ∫ u in (0 : ℝ)..2, ((hFarReal d p b t s u : ℝ) : ℂ) * ePhase ((-s) * u) := by
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 2),
      ← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
    congr 1; ext u
    by_cases hu : u ∈ Ioc (0 : ℝ) (1 / t - 1 / 2)
    · have hu2 : u ∈ Ioc (0 : ℝ) 2 := ⟨hu.1, le_of_lt (lt_of_le_of_lt hu.2 hU_lt2)⟩
      have huI : u ∈ Ioo (0 : ℝ) (1 / t) := ⟨hu.1, by linarith [hu.2]⟩
      rw [Set.indicator_of_mem hu, Set.indicator_of_mem hu2]
      unfold hFarReal; rw [if_pos huI]
    · rw [Set.indicator_of_notMem hu]
      by_cases hu2 : u ∈ Ioc (0 : ℝ) 2
      · rw [Set.indicator_of_mem hu2]
        have hgt : 1 / t - 1 / 2 < u := by
          by_contra hle; push_neg at hle; exact hu ⟨hu2.1, hle⟩
        rw [hFarReal_eq_zero_of_gt_end hgt]; simp
      · rw [Set.indicator_of_notMem hu2]
  rw [hint_eq]
  -- If 1 / t - 1 / 2 ≤ 1 / |s|, hFarReal vanishes identically
  by_cases hshort : 1 / t - 1 / 2 ≤ 1 / |s|
  · have hzero : ∀ u : ℝ, hFarReal d p b t s u = 0 := by
      intro u
      by_cases hu : u < 1 / |s|
      · exact hFarReal_eq_zero_of_lt_inv hs_pos hu
      · push_neg at hu
        by_cases hgt : 1 / t - 1 / 2 < u
        · exact hFarReal_eq_zero_of_gt_end hgt
        · push_neg at hgt
          have heq : u = 1 / |s| := le_antisymm (le_trans hgt hshort) hu
          unfold hFarReal
          split_ifs with huI
          · have hu1 : |(|s| * u)| ≤ 1 := by
              rw [heq, abs_of_pos (mul_pos hs_pos (div_pos one_pos hs_pos)),
                mul_one_div_cancel (ne_of_gt hs_pos)]
            rw [zetaBump_eq_one hu1]; simp
          · rfl
    have hint0 : ∫ u in (0 : ℝ)..2, ((hFarReal d p b t s u : ℝ) : ℂ) * ePhase ((-s) * u) = 0 := by
      have : (fun u => ((hFarReal d p b t s u : ℝ) : ℂ) * ePhase ((-s) * u)) = fun _ => 0 := by
        ext u; rw [hzero u]; simp
      rw [this, intervalIntegral.integral_zero]
    rw [hint0, norm_zero]
    exact mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg (by positivity) _))
      (Real.rpow_nonneg (le_trans zero_le_one (log_exp_add_ge_one (abs_nonneg s))) _)
  push_neg at hshort
  -- Apply M-fold IBP on 0..2
  set gC : ℝ → ℂ := fun u => (hFarReal d p b t s u : ℂ)
  have hgR_cd : ContDiff ℝ (∞ : WithTop ℕ∞) (hFarReal d p b t s) :=
    contDiff_hFarReal d p b ht.1 ht.2 hs
  have hgC_cd : ContDiff ℝ (∞ : WithTop ℕ∞) gC := Complex.ofRealCLM.contDiff.comp hgR_cd
  have hvan : ∀ k < M, iteratedDeriv k gC 0 = 0 ∧ iteratedDeriv k gC 2 = 0 := by
    intro k _
    constructor
    · refine iteratedDeriv_zero_of_eventuallyEq_zero ?_ k
      filter_upwards [isOpen_Iio.mem_nhds (div_pos one_pos hs_pos : (0 : ℝ) ∈ Iio (1 / |s|))] with u hu
      simp [gC, hFarReal_eq_zero_of_lt_inv hs_pos hu]
    · refine iteratedDeriv_zero_of_eventuallyEq_zero ?_ k
      filter_upwards [isOpen_Ioi.mem_nhds hU_lt2] with u hu
      simp [gC, hFarReal_eq_zero_of_gt_end hu]
  have hibp := norm_integral_ePhase_ibp_le (by norm_num : (0 : ℝ) ≤ 2) hs_ne M hgC_cd hvan
  rw [abs_neg] at hibp
  -- Reduce the derivative integral from 0..2 to (1/|s|)..(1/t - 1/2)
  have hnorm_der : ∀ u : ℝ, ‖iteratedDeriv M gC u‖ = |iteratedDeriv M (hFarReal d p b t s) u| := by
    intro u
    rw [show gC = fun y => (hFarReal d p b t s y : ℂ) from rfl,
      iteratedDeriv_ofReal_on isOpen_univ M hgR_cd.contDiffOn u (mem_univ u),
      Complex.norm_real, Real.norm_eq_abs]
  have hred : ∫ u in (0 : ℝ)..2, ‖iteratedDeriv M gC u‖ =
      ∫ u in (1 / |s|)..(1 / t - 1 / 2), |iteratedDeriv M (hFarReal d p b t s) u| := by
    simp_rw [hnorm_der]
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 2),
      intervalIntegral.integral_of_le (le_of_lt hshort),
      ← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae ?_
    have hne : ∀ᵐ u ∂volume, u ≠ 1 / |s| := by
      rw [ae_iff]; simp
    filter_upwards [hne] with u hu_ne
    by_cases hu : u ∈ Ioc (1 / |s|) (1 / t - 1 / 2)
    · have hu2 : u ∈ Ioc (0 : ℝ) 2 :=
        ⟨lt_trans (div_pos one_pos hs_pos) hu.1, le_of_lt (lt_of_le_of_lt hu.2 hU_lt2)⟩
      rw [Set.indicator_of_mem hu2, Set.indicator_of_mem hu]
    · rw [Set.indicator_of_notMem hu]
      by_cases hu2 : u ∈ Ioc (0 : ℝ) 2
      · rw [Set.indicator_of_mem hu2]
        by_cases hlt : u < 1 / |s|
        · have h0 : iteratedDeriv M (hFarReal d p b t s) u = 0 := by
            refine iteratedDeriv_zero_of_eventuallyEq_zero ?_ M
            filter_upwards [isOpen_Iio.mem_nhds hlt] with v hv
            exact hFarReal_eq_zero_of_lt_inv hs_pos hv
          rw [h0, abs_zero]
        · push_neg at hlt
          have hgt : 1 / t - 1 / 2 < u := by
            have hlt' : 1 / |s| < u := lt_of_le_of_ne hlt hu_ne.symm
            by_contra hle; push_neg at hle; exact hu ⟨hlt', hle⟩
          have h0 : iteratedDeriv M (hFarReal d p b t s) u = 0 := by
            refine iteratedDeriv_zero_of_eventuallyEq_zero ?_ M
            filter_upwards [isOpen_Ioi.mem_nhds hgt] with v hv
            exact hFarReal_eq_zero_of_gt_end hv
          rw [h0, abs_zero]
      · rw [Set.indicator_of_notMem hu2]
  -- Helper: bound for (1 + |s|)^(-1 - α) vs |s|^(-1 - α)
  have hs_cmp : |s| ^ (-1 - α) ≤ (2 : ℝ) ^ (1 + α) * (1 + |s|) ^ (-1 - α) := by
    have h1s : 1 + |s| ≤ 2 * |s| := by linarith
    have hle := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < 1 + |s|) h1s (by linarith : -1 - α ≤ 0)
    rw [Real.mul_rpow (by norm_num) (le_of_lt hs_pos)] at hle
    have hmul := mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (1 + α))
    have hcancel : (2 : ℝ) ^ (1 + α) * ((2 : ℝ) ^ (-1 - α) * |s| ^ (-1 - α)) = |s| ^ (-1 - α) := by
      rw [← mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
        show (1 + α) + (-1 - α) = 0 by ring, Real.rpow_zero, one_mul]
    rwa [hcancel] at hmul
  have hLs_ge1 : 1 ≤ Real.log (Real.exp 1 + |s|) := log_exp_add_ge_one (abs_nonneg s)
  have hLs_pos : 0 < Real.log (Real.exp 1 + |s|) := by linarith
  have hcont_der : Continuous (fun u => |iteratedDeriv M (hFarReal d p b t s) u|) :=
    (contDiff_infty_iteratedDeriv M hgR_cd).continuous.abs
  have h_inv_pow : (|s| ^ M)⁻¹ * (1 / |s|) ^ (α - (M : ℝ) + 1) = |s| ^ (-1 - α) := by
    rw [one_div, Real.inv_rpow (le_of_lt hs_pos), ← Real.rpow_neg (le_of_lt hs_pos),
      ← Real.rpow_natCast |s| M, ← Real.rpow_neg (le_of_lt hs_pos), ← Real.rpow_add hs_pos]
    congr 1; ring
  have hder_int_bd :
      ((2 * Real.pi * |s|) ^ M)⁻¹ * ∫ u in (1 / |s|)..(1 / t - 1 / 2), |iteratedDeriv M (hFarReal d p b t s) u| ≤
        C * (1 + |s|) ^ (-1 - α) * (Real.log (Real.exp 1 + |s|)) ^ (-b) := by
    by_cases hb : 0 ≤ b
    · -- Split at mid := min (1 / t - 1 / 2) (|s| ^ (-(1 / 2 : ℝ)))
      set mid : ℝ := min (1 / t - 1 / 2) (|s| ^ (-(1 / 2 : ℝ)))
      have hinv_le_sqrt : 1 / |s| ≤ |s| ^ (-(1 / 2 : ℝ)) := by
        rw [one_div, ← Real.rpow_neg_one]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      have hinv_le_mid : 1 / |s| ≤ mid := le_min (le_of_lt hshort) hinv_le_sqrt
      have hmid_le_U : mid ≤ 1 / t - 1 / 2 := min_le_left _ _
      have hmid_le_sqrt : mid ≤ |s| ^ (-(1 / 2 : ℝ)) := min_le_right _ _
      have hsplit : ∫ u in (1 / |s|)..(1 / t - 1 / 2), |iteratedDeriv M (hFarReal d p b t s) u| =
          (∫ u in (1 / |s|)..mid, |iteratedDeriv M (hFarReal d p b t s) u|) +
          (∫ u in mid..(1 / t - 1 / 2), |iteratedDeriv M (hFarReal d p b t s) u|) :=
        (intervalIntegral.integral_add_adjacent_intervals
          (hcont_der.intervalIntegrable _ _) (hcont_der.intervalIntegrable _ _)).symm
      -- First piece: [1/|s|, mid]
      have hpiece1 : ∫ u in (1 / |s|)..mid, |iteratedDeriv M (hFarReal d p b t s) u| ≤
          (C_der * C_log * (Real.log (Real.exp 1 + |s|)) ^ (-b)) *
            ((1 / |s|) ^ (α - (M : ℝ) + 1) / ((M : ℝ) - α - 1)) := by
        have hint_rhs : IntervalIntegrable
            (fun u : ℝ => (C_der * C_log * (Real.log (Real.exp 1 + |s|)) ^ (-b)) * u ^ (α - (M : ℝ)))
            volume (1 / |s|) mid := by
          refine ContinuousOn.intervalIntegrable ?_
          rw [uIcc_of_le hinv_le_mid]
          exact continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id fun u hu =>
            Or.inl (ne_of_gt (lt_of_lt_of_le (div_pos one_pos hs_pos) hu.1)))
        have hmono : ∫ u in (1 / |s|)..mid, |iteratedDeriv M (hFarReal d p b t s) u| ≤
            ∫ u in (1 / |s|)..mid, (C_der * C_log * (Real.log (Real.exp 1 + |s|)) ^ (-b)) * u ^ (α - (M : ℝ)) := by
          refine intervalIntegral.integral_mono_on hinv_le_mid (hcont_der.intervalIntegrable _ _) hint_rhs ?_
          intro u hu
          have hu_pos : 0 < u := lt_of_lt_of_le (div_pos one_pos hs_pos) hu.1
          have hu_leU : u ≤ 1 / t - 1 / 2 := le_trans hu.2 hmid_le_U
          have hu_sqrt : u ≤ |s| ^ (-(1 / 2 : ℝ)) := le_trans hu.2 hmid_le_sqrt
          have hlog_lo := mid_t_log_lower_of_le_sqrt_inv ht.1 ht.2 hs hu_pos hu_sqrt hu_leU
          have hlog_pow : (logFunc t u) ^ (-b) ≤ C_log * (Real.log (Real.exp 1 + |s|)) ^ (-b) := by
            calc (logFunc t u) ^ (-b)
                ≤ ((1 / 4 : ℝ) * Real.log (Real.exp 1 + |s|)) ^ (-b) :=
                  Real.rpow_le_rpow_of_nonpos (mul_pos (by norm_num) hLs_pos) hlog_lo (by linarith)
              _ = (4 : ℝ) ^ b * (Real.log (Real.exp 1 + |s|)) ^ (-b) := by
                  rw [Real.mul_rpow (by norm_num) (le_of_lt hLs_pos),
                    show (1 / 4 : ℝ) = (4 : ℝ)⁻¹ by norm_num, Real.inv_rpow (by norm_num),
                    Real.rpow_neg (by norm_num), inv_inv]
              _ ≤ C_log * (Real.log (Real.exp 1 + |s|)) ^ (-b) :=
                  mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (le_of_lt hLs_pos) _)
          have hfd := hfar_der t ht s hs u ⟨hu_pos, hu_leU⟩
          calc |iteratedDeriv M (hFarReal d p b t s) u|
              ≤ C_der * u ^ (α - (M : ℝ)) * (logFunc t u) ^ (-b) := hfd
            _ ≤ C_der * u ^ (α - (M : ℝ)) * (C_log * (Real.log (Real.exp 1 + |s|)) ^ (-b)) :=
                mul_le_mul_of_nonneg_left hlog_pow (mul_nonneg (le_of_lt hCder_pos) (Real.rpow_nonneg (le_of_lt hu_pos) _))
            _ = (C_der * C_log * (Real.log (Real.exp 1 + |s|)) ^ (-b)) * u ^ (α - (M : ℝ)) := by ring
        calc ∫ u in (1 / |s|)..mid, |iteratedDeriv M (hFarReal d p b t s) u|
            ≤ ∫ u in (1 / |s|)..mid, (C_der * C_log * (Real.log (Real.exp 1 + |s|)) ^ (-b)) * u ^ (α - (M : ℝ)) := hmono
          _ = (C_der * C_log * (Real.log (Real.exp 1 + |s|)) ^ (-b)) * ∫ u in (1 / |s|)..mid, u ^ (α - (M : ℝ)) :=
              intervalIntegral.integral_const_mul _ _
          _ ≤ (C_der * C_log * (Real.log (Real.exp 1 + |s|)) ^ (-b)) *
                ((1 / |s|) ^ (α - (M : ℝ) + 1) / ((M : ℝ) - α - 1)) := by
              have h1 := integral_rpow_le_of_lt_neg_one (div_pos one_pos hs_pos) hinv_le_mid hαM_lt
              rw [show -(α - (M : ℝ) + 1) = (M : ℝ) - α - 1 by ring] at h1
              exact mul_le_mul_of_nonneg_left h1 (by positivity)
      -- Second piece: [mid, 1/t - 1/2]
      have hpiece2 : ∫ u in mid..(1 / t - 1 / 2), |iteratedDeriv M (hFarReal d p b t s) u| ≤
          C_der * ((|s| ^ (-(1 / 2 : ℝ))) ^ (α - (M : ℝ) + 1) / ((M : ℝ) - α - 1)) := by
        by_cases htriv : 1 / t - 1 / 2 ≤ |s| ^ (-(1 / 2 : ℝ))
        · have hmeq : mid = 1 / t - 1 / 2 := min_eq_left htriv
          rw [hmeq, intervalIntegral.integral_same]
          exact mul_nonneg (le_of_lt hCder_pos) (div_nonneg (Real.rpow_nonneg (Real.rpow_nonneg (le_of_lt hs_pos) _) _) (le_of_lt hMα_pos))
        · push_neg at htriv
          have hmeq : mid = |s| ^ (-(1 / 2 : ℝ)) := min_eq_right (le_of_lt htriv)
          rw [hmeq]
          have hsqrt_pos : 0 < |s| ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hs_pos _
          have hint_rhs : IntervalIntegrable (fun u : ℝ => C_der * u ^ (α - (M : ℝ)))
              volume (|s| ^ (-(1 / 2 : ℝ))) (1 / t - 1 / 2) := by
            refine ContinuousOn.intervalIntegrable ?_
            rw [uIcc_of_le (le_of_lt htriv)]
            exact continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id fun u hu =>
              Or.inl (ne_of_gt (lt_of_lt_of_le hsqrt_pos hu.1)))
          have hmono : ∫ u in (|s| ^ (-(1 / 2 : ℝ)))..(1 / t - 1 / 2), |iteratedDeriv M (hFarReal d p b t s) u| ≤
              ∫ u in (|s| ^ (-(1 / 2 : ℝ)))..(1 / t - 1 / 2), C_der * u ^ (α - (M : ℝ)) := by
            refine intervalIntegral.integral_mono_on (le_of_lt htriv) (hcont_der.intervalIntegrable _ _) hint_rhs ?_
            intro u hu
            have hu_pos : 0 < u := lt_of_lt_of_le hsqrt_pos hu.1
            have hlog1 : 1 ≤ logFunc t u := logFunc_ge_one_on_Ioo ht_pos ⟨hu_pos, by linarith [hu.2]⟩
            have hlog_le1 : (logFunc t u) ^ (-b) ≤ 1 :=
              Real.rpow_le_one_of_one_le_of_nonpos hlog1 (by linarith)
            have hfd := hfar_der t ht s hs u ⟨hu_pos, hu.2⟩
            have hnn : 0 ≤ C_der * u ^ (α - (M : ℝ)) := mul_nonneg (le_of_lt hCder_pos) (Real.rpow_nonneg (le_of_lt hu_pos) _)
            calc |iteratedDeriv M (hFarReal d p b t s) u|
                ≤ C_der * u ^ (α - (M : ℝ)) * (logFunc t u) ^ (-b) := hfd
              _ ≤ C_der * u ^ (α - (M : ℝ)) * 1 := mul_le_mul_of_nonneg_left hlog_le1 hnn
              _ = C_der * u ^ (α - (M : ℝ)) := mul_one _
          calc ∫ u in (|s| ^ (-(1 / 2 : ℝ)))..(1 / t - 1 / 2), |iteratedDeriv M (hFarReal d p b t s) u|
              ≤ ∫ u in (|s| ^ (-(1 / 2 : ℝ)))..(1 / t - 1 / 2), C_der * u ^ (α - (M : ℝ)) := hmono
            _ = C_der * ∫ u in (|s| ^ (-(1 / 2 : ℝ)))..(1 / t - 1 / 2), u ^ (α - (M : ℝ)) :=
                intervalIntegral.integral_const_mul _ _
            _ ≤ C_der * ((|s| ^ (-(1 / 2 : ℝ))) ^ (α - (M : ℝ) + 1) / ((M : ℝ) - α - 1)) := by
                have h1 := integral_rpow_le_of_lt_neg_one hsqrt_pos (le_of_lt htriv) hαM_lt
                rw [show -(α - (M : ℝ) + 1) = (M : ℝ) - α - 1 by ring] at h1
                exact mul_le_mul_of_nonneg_left h1 (le_of_lt hCder_pos)
      -- Combine piece 1 and piece 2
      have hterm1 : ((2 * Real.pi * |s|) ^ M)⁻¹ *
          ((C_der * C_log * (Real.log (Real.exp 1 + |s|)) ^ (-b)) *
            ((1 / |s|) ^ (α - (M : ℝ) + 1) / ((M : ℝ) - α - 1))) ≤
          C_part1 * (1 + |s|) ^ (-1 - α) * (Real.log (Real.exp 1 + |s|)) ^ (-b) := by
        have hrew : ((2 * Real.pi * |s|) ^ M)⁻¹ *
            ((C_der * C_log * (Real.log (Real.exp 1 + |s|)) ^ (-b)) *
              ((1 / |s|) ^ (α - (M : ℝ) + 1) / ((M : ℝ) - α - 1))) =
            ((2 * Real.pi) ^ M)⁻¹ * (C_der * C_log / ((M : ℝ) - α - 1)) *
              ((|s| ^ M)⁻¹ * (1 / |s|) ^ (α - (M : ℝ) + 1)) * (Real.log (Real.exp 1 + |s|)) ^ (-b) := by
          rw [mul_pow, mul_inv]; ring
        rw [hrew, h_inv_pow]
        have hnn : 0 ≤ (Real.log (Real.exp 1 + |s|)) ^ (-b) := Real.rpow_nonneg (le_of_lt hLs_pos) _
        calc ((2 * Real.pi) ^ M)⁻¹ * (C_der * C_log / ((M : ℝ) - α - 1)) *
                |s| ^ (-1 - α) * (Real.log (Real.exp 1 + |s|)) ^ (-b)
            ≤ ((2 * Real.pi) ^ M)⁻¹ * (C_der * C_log / ((M : ℝ) - α - 1)) *
                ((2 : ℝ) ^ (1 + α) * (1 + |s|) ^ (-1 - α)) * (Real.log (Real.exp 1 + |s|)) ^ (-b) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs_cmp (by positivity)) hnn
          _ = C_part1 * (1 + |s|) ^ (-1 - α) * (Real.log (Real.exp 1 + |s|)) ^ (-b) := by
              simp only [C_part1]; ring
      have hterm2 : ((2 * Real.pi * |s|) ^ M)⁻¹ *
          (C_der * ((|s| ^ (-(1 / 2 : ℝ))) ^ (α - (M : ℝ) + 1) / ((M : ℝ) - α - 1))) ≤
          C_part2 * (1 + |s|) ^ (-1 - α) * (Real.log (Real.exp 1 + |s|)) ^ (-b) := by
        have hpow2 : (|s| ^ M)⁻¹ * (|s| ^ (-(1 / 2 : ℝ))) ^ (α - (M : ℝ) + 1) ≤
            (2 : ℝ) ^ (1 + α + max b 0) * (4 : ℝ) ^ (max b 0) *
              (1 + |s|) ^ (-1 - α) * (Real.log (Real.exp 1 + |s|)) ^ (-b) := by
          rw [← Real.rpow_mul (le_of_lt hs_pos), ← Real.rpow_natCast |s| M,
            ← Real.rpow_neg (le_of_lt hs_pos), ← Real.rpow_add hs_pos]
          have hexp_le : -(M : ℝ) + -(1 / 2 : ℝ) * (α - (M : ℝ) + 1) ≤ -(1 + α + max b 0) := by
            linarith
          have h1 : |s| ^ (-(M : ℝ) + -(1 / 2 : ℝ) * (α - (M : ℝ) + 1)) ≤ |s| ^ (-(1 + α + max b 0)) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) hexp_le
          have h1s_le : 1 + |s| ≤ 2 * |s| := by linarith
          have h2 : |s| ^ (-(1 + α + max b 0)) ≤
              (2 : ℝ) ^ (1 + α + max b 0) * (1 + |s|) ^ (-(1 + α + max b 0)) := by
            have hle := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < 1 + |s|) h1s_le
              (by linarith [le_max_right b 0] : -(1 + α + max b 0) ≤ 0)
            rw [Real.mul_rpow (by norm_num) (le_of_lt hs_pos)] at hle
            have hmul := mul_le_mul_of_nonneg_left hle
              (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (1 + α + max b 0))
            have hcancel : (2 : ℝ) ^ (1 + α + max b 0) *
                ((2 : ℝ) ^ (-(1 + α + max b 0)) * |s| ^ (-(1 + α + max b 0))) =
                |s| ^ (-(1 + α + max b 0)) := by
              rw [← mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
                add_neg_cancel, Real.rpow_zero, one_mul]
            rwa [hcancel] at hmul
          have h3 : (1 + |s|) ^ (-(1 + α + max b 0)) =
              (1 + |s|) ^ (-1 - α) * (1 + |s|) ^ (-max b 0) := by
            rw [← Real.rpow_add (by positivity : (0 : ℝ) < 1 + |s|)]
            congr 1; ring
          have h4 := rpow_neg_max_le_log_rpow b (s := s)
          calc |s| ^ (-(M : ℝ) + -(1 / 2 : ℝ) * (α - (M : ℝ) + 1))
              ≤ |s| ^ (-(1 + α + max b 0)) := h1
            _ ≤ (2 : ℝ) ^ (1 + α + max b 0) * (1 + |s|) ^ (-(1 + α + max b 0)) := h2
            _ = (2 : ℝ) ^ (1 + α + max b 0) * (1 + |s|) ^ (-1 - α) * (1 + |s|) ^ (-max b 0) := by
                rw [h3]; ring
            _ ≤ (2 : ℝ) ^ (1 + α + max b 0) * (1 + |s|) ^ (-1 - α) *
                  ((4 : ℝ) ^ (max b 0) * (Real.log (Real.exp 1 + |s|)) ^ (-b)) :=
                mul_le_mul_of_nonneg_left h4 (by positivity)
            _ = (2 : ℝ) ^ (1 + α + max b 0) * (4 : ℝ) ^ (max b 0) *
                  (1 + |s|) ^ (-1 - α) * (Real.log (Real.exp 1 + |s|)) ^ (-b) := by ring
        have hrew : ((2 * Real.pi * |s|) ^ M)⁻¹ *
            (C_der * ((|s| ^ (-(1 / 2 : ℝ))) ^ (α - (M : ℝ) + 1) / ((M : ℝ) - α - 1))) =
            ((2 * Real.pi) ^ M)⁻¹ * (C_der / ((M : ℝ) - α - 1)) *
              ((|s| ^ M)⁻¹ * (|s| ^ (-(1 / 2 : ℝ))) ^ (α - (M : ℝ) + 1)) := by
          rw [mul_pow, mul_inv]; ring
        rw [hrew]
        calc ((2 * Real.pi) ^ M)⁻¹ * (C_der / ((M : ℝ) - α - 1)) *
                ((|s| ^ M)⁻¹ * (|s| ^ (-(1 / 2 : ℝ))) ^ (α - (M : ℝ) + 1))
            ≤ ((2 * Real.pi) ^ M)⁻¹ * (C_der / ((M : ℝ) - α - 1)) *
                ((2 : ℝ) ^ (1 + α + max b 0) * (4 : ℝ) ^ (max b 0) *
                  (1 + |s|) ^ (-1 - α) * (Real.log (Real.exp 1 + |s|)) ^ (-b)) :=
              mul_le_mul_of_nonneg_left hpow2 (by positivity)
          _ = C_part2 * (1 + |s|) ^ (-1 - α) * (Real.log (Real.exp 1 + |s|)) ^ (-b) := by
              simp only [C_part2]; ring
      rw [hsplit, mul_add]
      have htot := add_le_add (le_trans (mul_le_mul_of_nonneg_left hpiece1 (by positivity)) hterm1)
        (le_trans (mul_le_mul_of_nonneg_left hpiece2 (by positivity)) hterm2)
      calc (((2 * Real.pi * |s|) ^ M)⁻¹ * ∫ u in (1 / |s|)..mid, |iteratedDeriv M (hFarReal d p b t s) u|) +
              ((2 * Real.pi * |s|) ^ M)⁻¹ * ∫ u in mid..(1 / t - 1 / 2), |iteratedDeriv M (hFarReal d p b t s) u|
          ≤ C_part1 * (1 + |s|) ^ (-1 - α) * (Real.log (Real.exp 1 + |s|)) ^ (-b) +
              C_part2 * (1 + |s|) ^ (-1 - α) * (Real.log (Real.exp 1 + |s|)) ^ (-b) := htot
        _ = C * (1 + |s|) ^ (-1 - α) * (Real.log (Real.exp 1 + |s|)) ^ (-b) := by simp only [C]; ring
    · -- Case b < 0: L_t(u) ≤ 2 * log(e + |s|) on all of [1/|s|, 1/t - 1/2]
      push_neg at hb
      have hint_rhs : IntervalIntegrable
          (fun u : ℝ => (C_der * C_log * (Real.log (Real.exp 1 + |s|)) ^ (-b)) * u ^ (α - (M : ℝ)))
          volume (1 / |s|) (1 / t - 1 / 2) := by
        refine ContinuousOn.intervalIntegrable ?_
        rw [uIcc_of_le (le_of_lt hshort)]
        exact continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id fun u hu =>
          Or.inl (ne_of_gt (lt_of_lt_of_le (div_pos one_pos hs_pos) hu.1)))
      have hmono : ∫ u in (1 / |s|)..(1 / t - 1 / 2), |iteratedDeriv M (hFarReal d p b t s) u| ≤
          ∫ u in (1 / |s|)..(1 / t - 1 / 2),
            (C_der * C_log * (Real.log (Real.exp 1 + |s|)) ^ (-b)) * u ^ (α - (M : ℝ)) := by
        refine intervalIntegral.integral_mono_on (le_of_lt hshort) (hcont_der.intervalIntegrable _ _) hint_rhs ?_
        intro u hu
        have hu_pos : 0 < u := lt_of_lt_of_le (div_pos one_pos hs_pos) hu.1
        have hlog_hi := mid_t_log_upper_of_inv_le ht.1 ht.2 hs (by rw [← one_div]; exact hu.1) hu.2
        have hlog1 : 1 ≤ logFunc t u := logFunc_ge_one_on_Ioo ht_pos ⟨hu_pos, by linarith [hu.2]⟩
        have hlog_pow : (logFunc t u) ^ (-b) ≤ C_log * (Real.log (Real.exp 1 + |s|)) ^ (-b) := by
          calc (logFunc t u) ^ (-b)
              ≤ (2 * Real.log (Real.exp 1 + |s|)) ^ (-b) :=
                Real.rpow_le_rpow (by linarith) hlog_hi (by linarith)
            _ = (2 : ℝ) ^ (-b) * (Real.log (Real.exp 1 + |s|)) ^ (-b) :=
                Real.mul_rpow (by norm_num) (le_of_lt hLs_pos)
            _ ≤ C_log * (Real.log (Real.exp 1 + |s|)) ^ (-b) :=
                mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (le_of_lt hLs_pos) _)
        have hfd := hfar_der t ht s hs u ⟨hu_pos, hu.2⟩
        calc |iteratedDeriv M (hFarReal d p b t s) u|
            ≤ C_der * u ^ (α - (M : ℝ)) * (logFunc t u) ^ (-b) := hfd
          _ ≤ C_der * u ^ (α - (M : ℝ)) * (C_log * (Real.log (Real.exp 1 + |s|)) ^ (-b)) :=
              mul_le_mul_of_nonneg_left hlog_pow (mul_nonneg (le_of_lt hCder_pos) (Real.rpow_nonneg (le_of_lt hu_pos) _))
          _ = (C_der * C_log * (Real.log (Real.exp 1 + |s|)) ^ (-b)) * u ^ (α - (M : ℝ)) := by ring
      have hpiece : ∫ u in (1 / |s|)..(1 / t - 1 / 2), |iteratedDeriv M (hFarReal d p b t s) u| ≤
          (C_der * C_log * (Real.log (Real.exp 1 + |s|)) ^ (-b)) *
            ((1 / |s|) ^ (α - (M : ℝ) + 1) / ((M : ℝ) - α - 1)) := by
        calc ∫ u in (1 / |s|)..(1 / t - 1 / 2), |iteratedDeriv M (hFarReal d p b t s) u|
            ≤ ∫ u in (1 / |s|)..(1 / t - 1 / 2),
                (C_der * C_log * (Real.log (Real.exp 1 + |s|)) ^ (-b)) * u ^ (α - (M : ℝ)) := hmono
          _ = (C_der * C_log * (Real.log (Real.exp 1 + |s|)) ^ (-b)) *
                ∫ u in (1 / |s|)..(1 / t - 1 / 2), u ^ (α - (M : ℝ)) :=
              intervalIntegral.integral_const_mul _ _
          _ ≤ (C_der * C_log * (Real.log (Real.exp 1 + |s|)) ^ (-b)) *
                ((1 / |s|) ^ (α - (M : ℝ) + 1) / ((M : ℝ) - α - 1)) := by
              have h1 := integral_rpow_le_of_lt_neg_one (div_pos one_pos hs_pos) (le_of_lt hshort) hαM_lt
              rw [show -(α - (M : ℝ) + 1) = (M : ℝ) - α - 1 by ring] at h1
              exact mul_le_mul_of_nonneg_left h1 (by positivity)
      have hrew : ((2 * Real.pi * |s|) ^ M)⁻¹ *
          ((C_der * C_log * (Real.log (Real.exp 1 + |s|)) ^ (-b)) *
            ((1 / |s|) ^ (α - (M : ℝ) + 1) / ((M : ℝ) - α - 1))) =
          ((2 * Real.pi) ^ M)⁻¹ * (C_der * C_log / ((M : ℝ) - α - 1)) *
            ((|s| ^ M)⁻¹ * (1 / |s|) ^ (α - (M : ℝ) + 1)) * (Real.log (Real.exp 1 + |s|)) ^ (-b) := by
        rw [mul_pow, mul_inv]; ring
      have hnn : 0 ≤ (Real.log (Real.exp 1 + |s|)) ^ (-b) := Real.rpow_nonneg (le_of_lt hLs_pos) _
      calc ((2 * Real.pi * |s|) ^ M)⁻¹ * ∫ u in (1 / |s|)..(1 / t - 1 / 2), |iteratedDeriv M (hFarReal d p b t s) u|
          ≤ ((2 * Real.pi * |s|) ^ M)⁻¹ *
              ((C_der * C_log * (Real.log (Real.exp 1 + |s|)) ^ (-b)) *
                ((1 / |s|) ^ (α - (M : ℝ) + 1) / ((M : ℝ) - α - 1))) :=
            mul_le_mul_of_nonneg_left hpiece (by positivity)
        _ = ((2 * Real.pi) ^ M)⁻¹ * (C_der * C_log / ((M : ℝ) - α - 1)) *
              |s| ^ (-1 - α) * (Real.log (Real.exp 1 + |s|)) ^ (-b) := by rw [hrew, h_inv_pow]
        _ ≤ ((2 * Real.pi) ^ M)⁻¹ * (C_der * C_log / ((M : ℝ) - α - 1)) *
              ((2 : ℝ) ^ (1 + α) * (1 + |s|) ^ (-1 - α)) * (Real.log (Real.exp 1 + |s|)) ^ (-b) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs_cmp (by positivity)) hnn
        _ = C_part1 * (1 + |s|) ^ (-1 - α) * (Real.log (Real.exp 1 + |s|)) ^ (-b) := by
            simp only [C_part1]; ring
        _ ≤ C * (1 + |s|) ^ (-1 - α) * (Real.log (Real.exp 1 + |s|)) ^ (-b) := by
            have hC1_le : C_part1 ≤ C := by simp only [C]; linarith [show 0 < C_part2 by positivity]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hC1_le (Real.rpow_nonneg (by positivity) _)) hnn
  calc ‖∫ u in (0 : ℝ)..2, gC u * ePhase ((-s) * u)‖
      ≤ ((2 * Real.pi * |s|) ^ M)⁻¹ * ∫ u in (0 : ℝ)..2, ‖iteratedDeriv M gC u‖ := hibp
    _ = ((2 * Real.pi * |s|) ^ M)⁻¹ * ∫ u in (1 / |s|)..(1 / t - 1 / 2), |iteratedDeriv M (hFarReal d p b t s) u| := by
        rw [hred]
    _ ≤ C * (1 + |s|) ^ (-1 - α) * (Real.log (Real.exp 1 + |s|)) ^ (-b) := hder_int_bd

private lemma kappa1D_upper_bound_mid_t
    {d : ℕ} (hd : 3 ≤ d) {p : ℝ} (hp1 : 1 < p) (hpc : p < pCrit d) (b : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Ioo (1 / 2 : ℝ) (2 : ℝ), ∀ s : ℝ, 10 < |s| →
      ‖kappa1D bumpPhi (dampedBochnerRiesz d p b) t s‖ ≤
        C * (1 + |s|) ^ (-1 - alphaBR d p) * (Real.log (Real.exp 1 + |s|)) ^ (-b) := by
  have hα : 0 < alphaBR d p := alphaBR_pos hd hp1 hpc
  obtain ⟨M, hM_nn, hM⟩ := norm_kappa1D_le_bound hd hp1 hpc b
  obtain ⟨M₀, hM₀⟩ := bounded_dampedBochnerRiesz hα b
  obtain ⟨C_near, hCnear, hnear⟩ := kappa1D_mid_t_near_bound hd hp1 hpc b
  obtain ⟨C_far, hCfar, hfar⟩ := kappa1D_mid_t_far_bound hd hp1 hpc b
  set c_log := min (1 : ℝ) ((Real.log (Real.exp 1 + 100)) ^ (-b))
  have hclog_pos : 0 < c_log :=
    lt_min one_pos (Real.rpow_pos_of_pos (lt_of_lt_of_le one_pos (log_exp_add_ge_one (by norm_num))) _)
  set c_small := (101 : ℝ) ^ (-1 - alphaBR d p) * c_log
  have hcsmall_pos : 0 < c_small := mul_pos (Real.rpow_pos_of_pos (by norm_num) _) hclog_pos
  set C₀ := max (M / c_small) 1
  set C := max C₀ (C_near + C_far)
  have hC_pos : 0 < C := lt_of_lt_of_le (lt_of_lt_of_le one_pos (le_max_right _ _)) (le_max_left _ _)
  refine ⟨C, hC_pos, fun t ht s hs => ?_⟩
  by_cases hs100 : |s| < 100
  · have h1s : (101 : ℝ) ^ (-1 - alphaBR d p) ≤ (1 + |s|) ^ (-1 - alphaBR d p) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
    have hlog_ge : c_log ≤ (Real.log (Real.exp 1 + |s|)) ^ (-b) := by
      have hL1 : 1 ≤ Real.log (Real.exp 1 + |s|) := log_exp_add_ge_one (abs_nonneg s)
      have hL2 : Real.log (Real.exp 1 + |s|) ≤ Real.log (Real.exp 1 + 100) :=
        Real.log_le_log (by linarith [Real.exp_pos 1, abs_nonneg s]) (by linarith)
      by_cases hb : 0 ≤ b
      · exact le_trans (min_le_right _ _) (Real.rpow_le_rpow_of_nonpos (by linarith) hL2 (by linarith))
      · push_neg at hb
        exact le_trans (min_le_left _ _) (Real.one_le_rpow hL1 (by linarith))
    have hprod : c_small ≤ (1 + |s|) ^ (-1 - alphaBR d p) * (Real.log (Real.exp 1 + |s|)) ^ (-b) :=
      mul_le_mul h1s hlog_ge (le_of_lt hclog_pos) (Real.rpow_nonneg (by positivity) _)
    calc ‖kappa1D bumpPhi (dampedBochnerRiesz d p b) t s‖
        ≤ M := hM t s
      _ = (M / c_small) * c_small := (div_mul_cancel₀ M (ne_of_gt hcsmall_pos)).symm
      _ ≤ C * c_small := mul_le_mul_of_nonneg_right
          (le_trans (le_max_left _ _) (le_max_left _ _)) (le_of_lt hcsmall_pos)
      _ ≤ C * ((1 + |s|) ^ (-1 - alphaBR d p) * (Real.log (Real.exp 1 + |s|)) ^ (-b)) :=
          mul_le_mul_of_nonneg_left hprod (le_of_lt hC_pos)
      _ = _ := by ring
  · push_neg at hs100
    rw [kappa1D_mid_t_change_of_vars d p b ht.1 ht.2 s, norm_mul, norm_ePhase, one_mul]
    set U : ℝ := 1 / t - 1 / 2
    set F_near : ℝ → ℂ := fun u =>
      ((zetaBump (|s| * u) * bumpReal (1 / t - u) * (t * (2 - t * u)) ^ alphaBR d p *
        u ^ alphaBR d p * (logFunc t u) ^ (-b) : ℝ) : ℂ) * ePhase ((-s) * u)
    set F_far : ℝ → ℂ := fun u =>
      (((1 - zetaBump (|s| * u)) * bumpReal (1 / t - u) * (t * (2 - t * u)) ^ alphaBR d p *
        u ^ alphaBR d p * (logFunc t u) ^ (-b) : ℝ) : ℂ) * ePhase ((-s) * u)
    have hF_far_int : IntegrableOn F_far (Ioc (0 : ℝ) U) volume := by
      have hcd : Continuous (fun u => ((hFarReal d p b t s u : ℝ) : ℂ) * ePhase ((-s) * u)) :=
        (Complex.continuous_ofReal.comp (contDiff_hFarReal d p b ht.1 ht.2 hs100).continuous).mul
          (continuous_ePhase_mul (-s))
      have hint_h : IntegrableOn (fun u => ((hFarReal d p b t s u : ℝ) : ℂ) * ePhase ((-s) * u))
          (Ioc (0 : ℝ) U) volume :=
        hcd.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
      refine hint_h.congr_fun (fun u hu => ?_) measurableSet_Ioc
      have huI : u ∈ Ioo (0 : ℝ) (1 / t) := ⟨hu.1, by linarith [show u ≤ 1 / t - 1 / 2 from hu.2]⟩
      simp only [F_far, hFarReal, if_pos huI]
    have hF_tot_int : IntegrableOn (fun u => F_near u + F_far u) (Ioc (0 : ℝ) U) volume := by
      have hmeas : Measurable (fun u : ℝ =>
          bumpPhi (1 / t - u) * dampedBochnerRiesz d p b (1 - t * u) * ePhase ((-s) * u)) :=
        ((bumpPhi_contDiff.continuous.comp (continuous_const.sub continuous_id)).measurable.mul
          ((measurable_dampedBochnerRiesz d p b).comp
            (continuous_const.sub (continuous_const.mul continuous_id)).measurable)).mul
          (continuous_ePhase_mul (-s)).measurable
      have hbd_tot : IntegrableOn (fun u : ℝ =>
          bumpPhi (1 / t - u) * dampedBochnerRiesz d p b (1 - t * u) * ePhase ((-s) * u))
          (Ioc (0 : ℝ) U) volume := by
        have hconst : IntegrableOn (fun _ : ℝ => max M₀ 0) (Ioc (0 : ℝ) U) volume :=
          integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top.ne)
        refine hconst.mono' hmeas.aestronglyMeasurable ?_
        filter_upwards with u
        rw [norm_mul, norm_mul, norm_ePhase, mul_one]
        have hphi : ‖bumpPhi (1 / t - u)‖ ≤ 1 := by
          unfold bumpPhi; rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg bumpReal.nonneg]
          exact bumpReal.le_one
        have hm := hM₀ (1 - t * u)
        have hM_nn' : 0 ≤ max M₀ 0 := le_max_right _ _
        nlinarith [norm_nonneg (bumpPhi (1 / t - u)), norm_nonneg (dampedBochnerRiesz d p b (1 - t * u)),
          le_max_left M₀ 0]
      refine hbd_tot.congr_fun (fun u hu => ?_) measurableSet_Ioc
      have ht_pos : 0 < t := by linarith [ht.1]
      have htu_le : t * u ≤ 1 - t / 2 := by
        have := mul_le_mul_of_nonneg_left (show u ≤ 1 / t - 1 / 2 from hu.2) (le_of_lt ht_pos)
        have hr : t * (1 / t - 1 / 2) = 1 - t / 2 := by
          rw [mul_sub, mul_one_div_cancel (ne_of_gt ht_pos)]; ring
        linarith
      have hmem : 0 ≤ 1 - t * u ∧ 1 - t * u < 1 := ⟨by linarith, by nlinarith [ht_pos, hu.1]⟩
      obtain ⟨hy_eq, _, _, _, _, _, _⟩ := mid_t_y_bounds ht.1 ht.2 hu.1 hu.2
      have hrpow : (u * (t * (2 - t * u))) ^ alphaBR d p =
          u ^ alphaBR d p * (t * (2 - t * u)) ^ alphaBR d p :=
        Real.mul_rpow (le_of_lt hu.1) (by nlinarith [ht_pos, hu.1, htu_le])
      simp only [F_near, F_far, bumpPhi, dampedBochnerRiesz, logFunc, if_pos hmem, hy_eq, hrpow]
      push_cast; ring
    have hF_near_int : IntegrableOn F_near (Ioc (0 : ℝ) U) volume := by
      have := hF_tot_int.sub hF_far_int
      refine this.congr_fun (fun u _ => ?_) measurableSet_Ioc
      simp only [Pi.sub_apply, add_sub_cancel_right]
    have hsplit : ∫ u in Ioc (0 : ℝ) U,
        ((bumpReal (1 / t - u) * (t * (2 - t * u)) ^ alphaBR d p *
          u ^ alphaBR d p * (logFunc t u) ^ (-b) : ℝ) : ℂ) * ePhase ((-s) * u) =
        (∫ u in Ioc (0 : ℝ) U, F_near u) + (∫ u in Ioc (0 : ℝ) U, F_far u) := by
      rw [← integral_add hF_near_int hF_far_int]
      refine setIntegral_congr_fun measurableSet_Ioc fun u _ => ?_
      simp only [F_near, F_far]; push_cast; ring
    rw [hsplit]
    have h1 := hnear t ht s hs100
    have h2 := hfar t ht s hs100
    have hnn : 0 ≤ (1 + |s|) ^ (-1 - alphaBR d p) * (Real.log (Real.exp 1 + |s|)) ^ (-b) :=
      mul_nonneg (Real.rpow_nonneg (by positivity) _)
        (Real.rpow_nonneg (le_trans zero_le_one (log_exp_add_ge_one (abs_nonneg s))) _)
    calc ‖(∫ u in Ioc (0 : ℝ) U, F_near u) + (∫ u in Ioc (0 : ℝ) U, F_far u)‖
        ≤ ‖∫ u in Ioc (0 : ℝ) U, F_near u‖ + ‖∫ u in Ioc (0 : ℝ) U, F_far u‖ := norm_add_le _ _
      _ ≤ C_near * (1 + |s|) ^ (-1 - alphaBR d p) * (Real.log (Real.exp 1 + |s|)) ^ (-b) +
            C_far * (1 + |s|) ^ (-1 - alphaBR d p) * (Real.log (Real.exp 1 + |s|)) ^ (-b) :=
          add_le_add h1 h2
      _ = (C_near + C_far) * ((1 + |s|) ^ (-1 - alphaBR d p) * (Real.log (Real.exp 1 + |s|)) ^ (-b)) := by ring
      _ ≤ C * ((1 + |s|) ^ (-1 - alphaBR d p) * (Real.log (Real.exp 1 + |s|)) ^ (-b)) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) hnn
      _ = C * (1 + |s|) ^ (-1 - alphaBR d p) * (Real.log (Real.exp 1 + |s|)) ^ (-b) := by ring

private lemma kappa1D_upper_bound
    {d : ℕ} (hd : 3 ≤ d) {p : ℝ} (hp1 : 1 < p) (hpc : p < pCrit d) (b : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Ioi (0 : ℝ), ∀ s : ℝ,
      ‖kappa1D bumpPhi (dampedBochnerRiesz d p b) t s‖ ≤
        C * (1 + |s|) ^ (-1 - alphaBR d p) * (Real.log (Real.exp 1 + |s|)) ^ (-b) := by
  have hα : 0 < alphaBR d p := alphaBR_pos hd hp1 hpc
  obtain ⟨M, hM_nn, hM⟩ := norm_kappa1D_le_bound hd hp1 hpc b
  obtain ⟨C₁, hC₁, hsmall⟩ := kappa1D_upper_bound_small_t hd hp1 hpc b
  obtain ⟨C₂, hC₂, hmid⟩ := kappa1D_upper_bound_mid_t hd hp1 hpc b
  set c_log := min (1 : ℝ) ((Real.log (Real.exp 1 + 10)) ^ (-b))
  have hclog_pos : 0 < c_log :=
    lt_min one_pos (Real.rpow_pos_of_pos (lt_of_lt_of_le one_pos (log_exp_add_ge_one (by norm_num))) _)
  set c_small := (11 : ℝ) ^ (-1 - alphaBR d p) * c_log
  have hcsmall_pos : 0 < c_small := mul_pos (Real.rpow_pos_of_pos (by norm_num) _) hclog_pos
  set C₀ := max (M / c_small) 1
  have hC₀_pos : 0 < C₀ := lt_of_lt_of_le one_pos (le_max_right _ _)
  set C := max C₀ (max C₁ C₂)
  have hC_pos : 0 < C := lt_of_lt_of_le hC₀_pos (le_max_left _ _)
  refine ⟨C, hC_pos, fun t ht s => ?_⟩
  have hrhs_nn : 0 ≤ (1 + |s|) ^ (-1 - alphaBR d p) * (Real.log (Real.exp 1 + |s|)) ^ (-b) :=
    mul_nonneg (Real.rpow_nonneg (by positivity) _)
      (Real.rpow_nonneg (le_trans zero_le_one (log_exp_add_ge_one (abs_nonneg s))) _)
  by_cases ht2 : 2 ≤ t
  · rw [kappa1D_eq_zero_of_two_le d p b ht2 s, norm_zero, mul_assoc]
    exact mul_nonneg (le_of_lt hC_pos) hrhs_nn
  · push_neg at ht2
    by_cases hs : |s| ≤ 10
    · have h1s : (11 : ℝ) ^ (-1 - alphaBR d p) ≤ (1 + |s|) ^ (-1 - alphaBR d p) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
      have hlog_ge : c_log ≤ (Real.log (Real.exp 1 + |s|)) ^ (-b) := by
        have hL1 : 1 ≤ Real.log (Real.exp 1 + |s|) := log_exp_add_ge_one (abs_nonneg s)
        have hL2 : Real.log (Real.exp 1 + |s|) ≤ Real.log (Real.exp 1 + 10) :=
          Real.log_le_log (by linarith [Real.exp_pos 1, abs_nonneg s]) (by linarith)
        by_cases hb : 0 ≤ b
        · exact le_trans (min_le_right _ _) (Real.rpow_le_rpow_of_nonpos (by linarith) hL2 (by linarith))
        · push_neg at hb
          exact le_trans (min_le_left _ _) (Real.one_le_rpow hL1 (by linarith))
      have hprod : c_small ≤ (1 + |s|) ^ (-1 - alphaBR d p) * (Real.log (Real.exp 1 + |s|)) ^ (-b) :=
        mul_le_mul h1s hlog_ge (le_of_lt hclog_pos) (Real.rpow_nonneg (by positivity) _)
      calc ‖kappa1D bumpPhi (dampedBochnerRiesz d p b) t s‖
          ≤ M := hM t s
        _ = (M / c_small) * c_small := (div_mul_cancel₀ M (ne_of_gt hcsmall_pos)).symm
        _ ≤ C * c_small := mul_le_mul_of_nonneg_right
            (le_trans (le_max_left _ _) (le_max_left _ _)) (le_of_lt hcsmall_pos)
        _ ≤ C * ((1 + |s|) ^ (-1 - alphaBR d p) * (Real.log (Real.exp 1 + |s|)) ^ (-b)) :=
            mul_le_mul_of_nonneg_left hprod (le_of_lt hC_pos)
        _ = _ := by ring
    · push_neg at hs
      by_cases ht12 : t ≤ 1 / 2
      · have hle := hsmall t ⟨ht, ht12⟩ s hs
        have hC₁_le : C₁ ≤ C := le_trans (le_max_left _ _) (le_max_right _ _)
        calc ‖kappa1D bumpPhi (dampedBochnerRiesz d p b) t s‖
            ≤ C₁ * ((1 + |s|) ^ (-1 - alphaBR d p) * (Real.log (Real.exp 1 + |s|)) ^ (-b)) := by
              rw [← mul_assoc]; exact hle
          _ ≤ C * ((1 + |s|) ^ (-1 - alphaBR d p) * (Real.log (Real.exp 1 + |s|)) ^ (-b)) :=
              mul_le_mul_of_nonneg_right hC₁_le hrhs_nn
          _ = _ := by ring
      · push_neg at ht12
        have hle := hmid t ⟨ht12, ht2⟩ s hs
        have hC₂_le : C₂ ≤ C := le_trans (le_max_right _ _) (le_max_right _ _)
        calc ‖kappa1D bumpPhi (dampedBochnerRiesz d p b) t s‖
            ≤ C₂ * ((1 + |s|) ^ (-1 - alphaBR d p) * (Real.log (Real.exp 1 + |s|)) ^ (-b)) := by
              rw [← mul_assoc]; exact hle
          _ ≤ C * ((1 + |s|) ^ (-1 - alphaBR d p) * (Real.log (Real.exp 1 + |s|)) ^ (-b)) :=
              mul_le_mul_of_nonneg_right hC₂_le hrhs_nn
          _ = _ := by ring

private lemma tendsto_rpow_mul_exp_neg_atTop (r : ℝ) :
    Filter.Tendsto (fun u : ℝ => u ^ r * Real.exp (-u)) Filter.atTop (nhds 0) := by
  set m : ℕ := Nat.ceil (max r 0) + 2
  have hm_ge : max r 0 + 2 ≤ (m : ℝ) := by
    have : max r 0 ≤ (Nat.ceil (max r 0) : ℝ) := Nat.le_ceil _
    simp only [m, Nat.cast_add, Nat.cast_ofNat]; linarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hle : ∀ᶠ u : ℝ in Filter.atTop, ‖u ^ r * Real.exp (-u)‖ ≤ (m : ℝ) ^ m * u⁻¹ := by
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with u hu
    have hu_pos : 0 < u := by linarith
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (le_of_lt hu_pos) _) (le_of_lt (Real.exp_pos _)))]
    have hexp : (u / (m : ℝ)) ^ m ≤ Real.exp u := by
      have h1 : u / (m : ℝ) ≤ Real.exp (u / (m : ℝ)) := by
        linarith [Real.add_one_le_exp (u / (m : ℝ))]
      calc (u / (m : ℝ)) ^ m ≤ (Real.exp (u / (m : ℝ))) ^ m :=
            pow_le_pow_left₀ (div_nonneg (le_of_lt hu_pos) (le_of_lt hm_pos)) h1 m
        _ = Real.exp ((m : ℝ) * (u / (m : ℝ))) := by rw [Real.exp_nat_mul]
        _ = Real.exp u := by rw [mul_div_cancel₀ _ (ne_of_gt hm_pos)]
    have hinv_exp : Real.exp (-u) ≤ (m : ℝ) ^ m * (u ^ m)⁻¹ := by
      rw [Real.exp_neg]
      have hpos_lhs : 0 < (u / (m : ℝ)) ^ m := pow_pos (div_pos hu_pos hm_pos) m
      have h1 := inv_anti₀ hpos_lhs hexp
      rw [div_pow, inv_div, div_eq_mul_inv] at h1
      exact h1
    have hrpow : u ^ r ≤ u ^ (m - 1) := by
      rw [← Real.rpow_natCast]
      refine Real.rpow_le_rpow_of_exponent_le hu ?_
      have hm1 : 1 ≤ m := by dsimp only [m]; omega
      rw [Nat.cast_sub hm1, Nat.cast_one]
      linarith [le_max_left r 0]
    have hcancel : u ^ (m - 1) * (u ^ m)⁻¹ = u⁻¹ := by
      have hm1 : m = (m - 1) + 1 := by dsimp only [m]; omega
      have hpow_m : u ^ m = u ^ (m - 1) * u := by
        conv_lhs => rw [hm1]
        rw [pow_succ]
      rw [hpow_m, mul_inv, ← mul_assoc,
        mul_inv_cancel₀ (pow_ne_zero _ (ne_of_gt hu_pos)), one_mul]
    calc u ^ r * Real.exp (-u)
        ≤ u ^ (m - 1) * ((m : ℝ) ^ m * (u ^ m)⁻¹) :=
          mul_le_mul hrpow hinv_exp (le_of_lt (Real.exp_pos _)) (by positivity)
      _ = (m : ℝ) ^ m * (u ^ (m - 1) * (u ^ m)⁻¹) := by ring
      _ = (m : ℝ) ^ m * u⁻¹ := by rw [hcancel]
  have h0 : Filter.Tendsto (fun u : ℝ => (m : ℝ) ^ m * u⁻¹) Filter.atTop (nhds 0) := by
    simpa using tendsto_inv_atTop_zero.const_mul ((m : ℝ) ^ m)
  exact squeeze_zero_norm' hle h0

private lemma integral_Ioi_mul_deriv_eq_neg_of_zero
    {u u' v v' : ℝ → ℂ}
    (hu : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt u (u' x) x)
    (hv : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt v (v' x) x)
    (huv' : IntegrableOn (u * v') (Ioi (0 : ℝ)) volume)
    (hu'v : IntegrableOn (u' * v) (Ioi (0 : ℝ)) volume)
    (h_zero : Filter.Tendsto (u * v) (nhdsWithin (0 : ℝ) (Ioi (0 : ℝ))) (nhds (0 : ℂ)))
    (h_infty : Filter.Tendsto (u * v) Filter.atTop (nhds (0 : ℂ))) :
    ∫ x in Ioi (0 : ℝ), u x * v' x = -∫ x in Ioi (0 : ℝ), u' x * v x := by
  let a : ℕ → ℝ := fun n => ((n : ℝ) + 1)⁻¹
  let b : ℕ → ℝ := fun n => (n : ℝ) + 1
  have ha_pos : ∀ n : ℕ, 0 < a n := fun n => by dsimp only [a]; positivity
  have ha_le_b : ∀ n : ℕ, a n ≤ b n := fun n => by
    dsimp only [a, b]
    rw [← one_div, div_le_iff₀ (by positivity)]
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    nlinarith
  let F : ℝ → ℂ := fun x => u x * v' x + u' x * v x
  have hF_int : IntegrableOn F (Ioi (0 : ℝ)) volume := huv'.add hu'v
  have hsub : ∀ n : ℕ, Ioc (a n) (b n) ⊆ Ioi (0 : ℝ) := fun n _ hx => lt_trans (ha_pos n) hx.1
  have hF_eq : ∀ n : ℕ, ∫ x in Ioc (a n) (b n), F x = u (b n) * v (b n) - u (a n) * v (a n) := by
    intro n
    have hsub_uIcc : uIcc (a n) (b n) ⊆ Ioi (0 : ℝ) := by
      rw [uIcc_of_le (ha_le_b n)]
      exact fun _ hx => lt_of_lt_of_le (ha_pos n) hx.1
    have hd : ∀ x ∈ uIcc (a n) (b n), HasDerivAt (fun y => u y * v y) (F x) x := by
      intro x hx
      have hx0 : x ∈ Ioi (0 : ℝ) := hsub_uIcc hx
      have hprod := (hu x hx0).mul (hv x hx0)
      convert hprod using 1
      dsimp only [F]; ring
    have hF_ii : IntervalIntegrable F volume (a n) (b n) :=
      ⟨hF_int.mono_set (hsub n), by rw [Set.Ioc_eq_empty (not_lt.mpr (ha_le_b n))]; exact integrableOn_empty⟩
    rw [← intervalIntegral.integral_of_le (ha_le_b n)]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd hF_ii
  have hind_eq : ∀ n : ℕ, ∫ x in Ioc (a n) (b n), F x =
      ∫ x in Ioi (0 : ℝ), (Ioc (a n) (b n)).indicator F x := by
    intro n
    rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioi]
    congr 1; ext x
    by_cases hx : x ∈ Ioc (a n) (b n)
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (hsub n hx), Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx]
      by_cases hx0 : x ∈ Ioi (0 : ℝ)
      · rw [Set.indicator_of_mem hx0, Set.indicator_of_notMem hx]
      · rw [Set.indicator_of_notMem hx0]
  have hlim_int : Filter.Tendsto (fun n : ℕ => ∫ x in Ioc (a n) (b n), F x)
      Filter.atTop (nhds (∫ x in Ioi (0 : ℝ), F x)) := by
    simp_rw [hind_eq]
    refine tendsto_integral_of_dominated_convergence (fun x => ‖F x‖)
      (fun n => hF_int.aestronglyMeasurable.indicator measurableSet_Ioc) hF_int.norm
      (fun n => Filter.Eventually.of_forall fun x => by
        by_cases hx : x ∈ Ioc (a n) (b n)
        · rw [Set.indicator_of_mem hx]
        · rw [Set.indicator_of_notMem hx, norm_zero]; exact norm_nonneg _)
      ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx_pos : 0 < x := hx
    refine tendsto_const_nhds.congr' ?_
    refine Filter.eventually_atTop.mpr ⟨max (Nat.ceil x⁻¹) (Nat.ceil x) + 1, fun n hn => ?_⟩
    have hn_inv : x⁻¹ < (n : ℝ) + 1 := by
      have h1 : x⁻¹ ≤ (Nat.ceil x⁻¹ : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil x⁻¹ : ℝ) ≤ (n : ℝ) :=
        Nat.cast_le.mpr (le_trans (le_max_left _ _) (le_trans (Nat.le_succ _) hn))
      linarith
    have ha_lt : a n < x := by
      dsimp only [a]
      rw [← one_div, div_lt_iff₀ (by positivity)]
      have hmul := mul_lt_mul_of_pos_left hn_inv hx_pos
      rwa [mul_inv_cancel₀ (ne_of_gt hx_pos)] at hmul
    have hx_le : x ≤ b n := by
      have h1 : x ≤ (Nat.ceil x : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil x : ℝ) ≤ (n : ℝ) :=
        Nat.cast_le.mpr (le_trans (le_max_right _ _) (le_trans (Nat.le_succ _) hn))
      dsimp only [b]; linarith
    exact (Set.indicator_of_mem (⟨ha_lt, hx_le⟩ : x ∈ Ioc (a n) (b n)) F).symm
  have hb_top : Filter.Tendsto b Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun R => ⟨Nat.ceil (max R 0), fun n hn => by
      have h1 : R ≤ max R 0 := le_max_left _ _
      have h2 : max R 0 ≤ (Nat.ceil (max R 0) : ℝ) := Nat.le_ceil _
      have h3 : (Nat.ceil (max R 0) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
      dsimp only [b]; linarith⟩
  have ha_zero : Filter.Tendsto a Filter.atTop (nhdsWithin (0 : ℝ) (Ioi (0 : ℝ))) := by
    rw [tendsto_nhdsWithin_iff]
    exact ⟨tendsto_inv_atTop_zero.comp hb_top, Filter.Eventually.of_forall ha_pos⟩
  have hlim_int_zero : Filter.Tendsto (fun n : ℕ => ∫ x in Ioc (a n) (b n), F x)
      Filter.atTop (nhds (0 : ℂ)) := by
    simp_rw [hF_eq]
    simpa only [Function.comp_def, Pi.mul_apply, sub_zero] using (h_infty.comp hb_top).sub (h_zero.comp ha_zero)
  have hF_zero : ∫ x in Ioi (0 : ℝ), F x = 0 := tendsto_nhds_unique hlim_int hlim_int_zero
  have hadd : ∫ x in Ioi (0 : ℝ), F x =
      (∫ x in Ioi (0 : ℝ), u x * v' x) + (∫ x in Ioi (0 : ℝ), u' x * v x) :=
    integral_add huv' hu'v
  rw [hF_zero] at hadd
  exact eq_neg_of_add_eq_zero_left hadd.symm

private lemma laplace_rpow_norm_lower_bound {α : ℝ} (hα : 0 < α) :
    ∃ c : ℝ, 0 < c ∧ ∀ s : ℝ,
      c * (1 + |s|) ^ (-1 - α) ≤
        ‖∫ u in Ioi (0 : ℝ), ((Real.exp (-u) * u ^ α : ℝ) : ℂ) * ePhase ((-s) * u)‖ := by
  have hG_int : IntegrableOn (fun u : ℝ => Real.exp (-u) * u ^ α) (Ioi (0 : ℝ)) volume := by
    have h := Real.GammaIntegral_convergent (by linarith : 0 < α + 1)
    rwa [show (fun u : ℝ => Real.exp (-u) * u ^ ((α + 1) - 1)) =
      fun u : ℝ => Real.exp (-u) * u ^ α by ext u; rw [add_sub_cancel_right]] at h
  have hG1_int : IntegrableOn (fun u : ℝ => Real.exp (-u) * u ^ (α + 1)) (Ioi (0 : ℝ)) volume := by
    have h := Real.GammaIntegral_convergent (by linarith : 0 < α + 2)
    rwa [show (fun u : ℝ => Real.exp (-u) * u ^ ((α + 2) - 1)) =
      fun u : ℝ => Real.exp (-u) * u ^ (α + 1) by ext u; congr 2; ring] at h
  set Γ₀ : ℝ := ∫ u in Ioi (0 : ℝ), Real.exp (-u) * u ^ α
  have hΓ₀_pos : 0 < Γ₀ := by
    have hIcc_le : ∫ u in Icc (1 : ℝ) 2, Real.exp (-2) ≤
        ∫ u in Icc (1 : ℝ) 2, Real.exp (-u) * u ^ α := by
      refine setIntegral_mono_on (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top.ne))
        (hG_int.mono_set fun _ hu => lt_of_lt_of_le one_pos hu.1) measurableSet_Icc fun u hu => ?_
      have he : Real.exp (-2) ≤ Real.exp (-u) := Real.exp_le_exp.mpr (by linarith [hu.2])
      have hp : (1 : ℝ) ≤ u ^ α := Real.one_le_rpow hu.1 (le_of_lt hα)
      nlinarith [Real.exp_pos (-2)]
    have hIcc_val : ∫ _ in Icc (1 : ℝ) 2, Real.exp (-2) = Real.exp (-2) := by
      rw [setIntegral_const, smul_eq_mul]
      dsimp only [Measure.real]
      rw [Real.volume_Icc, ENNReal.toReal_ofReal (by norm_num)]
      ring
    have hset_le : ∫ u in Icc (1 : ℝ) 2, Real.exp (-u) * u ^ α ≤ Γ₀ := by
      dsimp only [Γ₀]
      rw [← integral_indicator measurableSet_Icc, ← integral_indicator measurableSet_Ioi]
      refine integral_mono
        ((integrable_indicator_iff measurableSet_Icc).mpr
          (hG_int.mono_set fun _ hu => lt_of_lt_of_le one_pos hu.1))
        ((integrable_indicator_iff measurableSet_Ioi).mpr hG_int) fun u => ?_
      by_cases hu : u ∈ Icc (1 : ℝ) 2
      · have hu0 : u ∈ Ioi (0 : ℝ) := lt_of_lt_of_le one_pos hu.1
        simp only [Set.indicator_of_mem hu, Set.indicator_of_mem hu0, le_refl]
      · rw [Set.indicator_of_notMem hu]
        by_cases hu0 : u ∈ Ioi (0 : ℝ)
        · rw [Set.indicator_of_mem hu0]
          exact mul_nonneg (le_of_lt (Real.exp_pos _)) (Real.rpow_nonneg (le_of_lt hu0) _)
        · simp only [Set.indicator_of_notMem hu0, le_refl]
    linarith [Real.exp_pos (-2)]
  set F : ℝ → ℝ → ℂ := fun t u =>
    Complex.exp (((-u : ℝ) : ℂ) + ((t * (-u) : ℝ) : ℂ) * Complex.I) * ((u ^ α : ℝ) : ℂ)
  set F' : ℝ → ℝ → ℂ := fun t u =>
    (((0 : ℝ) : ℂ) + ((-u : ℝ) : ℂ) * Complex.I) *
      Complex.exp (((-u : ℝ) : ℂ) + ((t * (-u) : ℝ) : ℂ) * Complex.I) * ((u ^ α : ℝ) : ℂ)
  set H : ℝ → ℂ := fun t => ∫ u in Ioi (0 : ℝ), F t u
  have hnorm_exp : ∀ x u : ℝ,
      ‖Complex.exp (((-u : ℝ) : ℂ) + ((x * (-u) : ℝ) : ℂ) * Complex.I)‖ = Real.exp (-u) := by
    intro x u
    rw [Complex.norm_exp]
    congr 1
    simp [Complex.add_re, Complex.mul_re]
  have hF_meas : ∀ x : ℝ, Measurable (F x) := fun x =>
    (Complex.continuous_exp.measurable.comp
      ((Complex.continuous_ofReal.comp continuous_neg).measurable.add
        ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_neg)).measurable.mul
          measurable_const))).mul
      (Complex.continuous_ofReal.measurable.comp (continuous_id.measurable.pow_const α))
  have hF'_meas : ∀ x : ℝ, Measurable (F' x) := fun x =>
    (((measurable_const.add ((Complex.continuous_ofReal.comp continuous_neg).measurable.mul measurable_const)).mul
      (Complex.continuous_exp.measurable.comp
        ((Complex.continuous_ofReal.comp continuous_neg).measurable.add
          ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_neg)).measurable.mul
            measurable_const)))).mul
      (Complex.continuous_ofReal.measurable.comp (continuous_id.measurable.pow_const α)))
  have hH_deriv : ∀ t : ℝ,
      HasDerivAt H ((-Complex.I * (((α + 1 : ℝ) : ℂ) / (1 + (t : ℂ) * Complex.I))) * H t) t := by
    intro t
    have hF_int : Integrable (F t) (volume.restrict (Ioi (0 : ℝ))) := by
      refine hG_int.mono' (hF_meas t).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      rw [norm_mul, hnorm_exp, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.rpow_nonneg (le_of_lt hu) _)]
    have hbound : ∀ᵐ u ∂volume.restrict (Ioi (0 : ℝ)), ∀ x ∈ (Set.univ : Set ℝ),
        ‖F' x u‖ ≤ Real.exp (-u) * u ^ (α + 1) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu x _
      simp only [F', norm_mul, hnorm_exp, Complex.ofReal_zero, zero_add, Complex.norm_real,
        Real.norm_eq_abs, abs_neg, abs_of_pos hu, Complex.norm_I, mul_one,
        abs_of_nonneg (Real.rpow_nonneg (le_of_lt hu) _)]
      rw [Real.rpow_add_one (ne_of_gt hu)]
      exact le_of_eq (by ring)
    have hdiff : ∀ᵐ u ∂volume.restrict (Ioi (0 : ℝ)), ∀ x ∈ (Set.univ : Set ℝ),
        HasDerivAt (fun y => F y u) (F' x u) x := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _ x _
      have ha : HasDerivAt (fun _ : ℝ => -u) 0 x := hasDerivAt_const x (-u)
      have hb : HasDerivAt (fun y : ℝ => y * (-u)) (-u) x := by
        simpa using (hasDerivAt_id x).mul_const (-u)
      exact (hasDerivAt_cexp_real_parts ha hb).mul_const ((u ^ α : ℝ) : ℂ)
    have hparam := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Filter.univ_mem : Set.univ ∈ nhds t)
      (Filter.Eventually.of_forall fun x => (hF_meas x).aestronglyMeasurable)
      hF_int (hF'_meas t).aestronglyMeasurable hbound hG1_int hdiff).2
    -- Relate ∫ F' t u to H t via integration by parts on Ioi 0
    set z : ℂ := 1 + (t : ℂ) * Complex.I
    have hz_ne : z ≠ 0 := by
      intro h0
      have hre := congrArg Complex.re h0
      simp [z] at hre
    set u_f : ℝ → ℂ := fun x => ((x ^ (α + 1) : ℝ) : ℂ)
    set u_f' : ℝ → ℂ := fun x => (((α + 1) * x ^ α : ℝ) : ℂ)
    set v_f : ℝ → ℂ := fun x => (-z)⁻¹ * Complex.exp (((-x : ℝ) : ℂ) + ((t * (-x) : ℝ) : ℂ) * Complex.I)
    set v_f' : ℝ → ℂ := fun x => Complex.exp (((-x : ℝ) : ℂ) + ((t * (-x) : ℝ) : ℂ) * Complex.I)
    have hu_d : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt u_f (u_f' x) x := by
      intro x hx
      have h1 : HasDerivAt (fun y : ℝ => y ^ (α + 1)) ((α + 1) * x ^ α) x := by
        simpa [add_sub_cancel_right] using
          Real.hasDerivAt_rpow_const (p := α + 1) (x := x) (Or.inl (ne_of_gt hx))
      exact hasDerivAt_ofReal_comp h1
    have hv_d : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt v_f (v_f' x) x := by
      intro x _
      have ha : HasDerivAt (fun y : ℝ => -y) (-1 : ℝ) x := by
        simpa using (hasDerivAt_id x).const_sub (0 : ℝ)
      have hb : HasDerivAt (fun y : ℝ => t * (-y)) (-t) x := by
        simpa using ha.const_mul t
      have hexp_d := (hasDerivAt_cexp_real_parts ha hb).const_mul (-z)⁻¹
      convert hexp_d using 1
      have hcoef : (((-1 : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * Complex.I) = -z := by
        simp only [z]; push_cast; ring
      rw [hcoef, ← mul_assoc, inv_mul_cancel₀ (neg_ne_zero.mpr hz_ne), one_mul]
    have huv'_int : IntegrableOn (u_f * v_f') (Ioi (0 : ℝ)) volume := by
      have hmeas : Measurable (u_f * v_f') :=
        (Complex.continuous_ofReal.measurable.comp (continuous_id.measurable.pow_const (α + 1))).mul
          (Complex.continuous_exp.measurable.comp
            ((Complex.continuous_ofReal.comp continuous_neg).measurable.add
              ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_neg)).measurable.mul
                measurable_const)))
      refine hG1_int.mono' hmeas.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      simp only [Pi.mul_apply, u_f, v_f', norm_mul, hnorm_exp, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.rpow_nonneg (le_of_lt hx) _)]
      rw [mul_comm]
    have hu'v_int : IntegrableOn (u_f' * v_f) (Ioi (0 : ℝ)) volume := by
      have hmeas : Measurable (u_f' * v_f) :=
        (Complex.continuous_ofReal.measurable.comp
          (measurable_const.mul (continuous_id.measurable.pow_const α))).mul
          (measurable_const.mul (Complex.continuous_exp.measurable.comp
            ((Complex.continuous_ofReal.comp continuous_neg).measurable.add
              ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_neg)).measurable.mul
                measurable_const))))
      refine (hG_int.const_mul ((α + 1) * ‖(-z)⁻¹‖)).mono' hmeas.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      simp only [Pi.mul_apply, u_f', v_f, norm_mul, hnorm_exp, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by linarith : (0 : ℝ) < α + 1), abs_of_nonneg (Real.rpow_nonneg (le_of_lt hx) α)]
      exact le_of_eq (by ring)
    have h_zero : Filter.Tendsto (u_f * v_f) (nhdsWithin (0 : ℝ) (Ioi (0 : ℝ))) (nhds (0 : ℂ)) := by
      have hbd : ∀ᶠ x : ℝ in nhdsWithin (0 : ℝ) (Ioi (0 : ℝ)),
          ‖(u_f * v_f) x‖ ≤ ‖(-z)⁻¹‖ * x ^ (α + 1) := by
        filter_upwards [self_mem_nhdsWithin] with x hx
        simp only [Pi.mul_apply, u_f, v_f, norm_mul, hnorm_exp, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (Real.rpow_nonneg (le_of_lt hx) _)]
        have hexp_le : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hx.out])
        have hnn : 0 ≤ x ^ (α + 1) * ‖(-z)⁻¹‖ :=
          mul_nonneg (Real.rpow_nonneg (le_of_lt hx) _) (norm_nonneg _)
        calc x ^ (α + 1) * (‖(-z)⁻¹‖ * Real.exp (-x))
            = (x ^ (α + 1) * ‖(-z)⁻¹‖) * Real.exp (-x) := by ring
          _ ≤ (x ^ (α + 1) * ‖(-z)⁻¹‖) * 1 := mul_le_mul_of_nonneg_left hexp_le hnn
          _ = ‖(-z)⁻¹‖ * x ^ (α + 1) := by ring
      have hlim : Filter.Tendsto (fun x : ℝ => ‖(-z)⁻¹‖ * x ^ (α + 1))
          (nhdsWithin (0 : ℝ) (Ioi (0 : ℝ))) (nhds 0) := by
        have hcont : Continuous (fun x : ℝ => ‖(-z)⁻¹‖ * x ^ (α + 1)) :=
          continuous_const.mul (continuous_id.rpow_const fun _ => Or.inr (by linarith))
        have h0 : ‖(-z)⁻¹‖ * (0 : ℝ) ^ (α + 1) = 0 := by
          rw [Real.zero_rpow (ne_of_gt (by linarith)), mul_zero]
        simpa only [h0] using (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
      exact squeeze_zero_norm' hbd hlim
    have h_infty : Filter.Tendsto (u_f * v_f) Filter.atTop (nhds (0 : ℂ)) := by
      have hbd : ∀ᶠ x : ℝ in Filter.atTop,
          ‖(u_f * v_f) x‖ ≤ ‖(-z)⁻¹‖ * (x ^ (α + 1) * Real.exp (-x)) := by
        filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
        simp only [Pi.mul_apply, u_f, v_f, norm_mul, hnorm_exp, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (Real.rpow_nonneg (le_of_lt hx) _)]
        exact le_of_eq (by ring)
      have hlim : Filter.Tendsto (fun x : ℝ => ‖(-z)⁻¹‖ * (x ^ (α + 1) * Real.exp (-x)))
          Filter.atTop (nhds 0) := by
        simpa using (tendsto_rpow_mul_exp_neg_atTop (α + 1)).const_mul ‖(-z)⁻¹‖
      exact squeeze_zero_norm' hbd hlim
    have hibp := integral_Ioi_mul_deriv_eq_neg_of_zero hu_d hv_d huv'_int hu'v_int h_zero h_infty
    have hval : ∫ u in Ioi (0 : ℝ), F' t u =
        (-Complex.I * (((α + 1 : ℝ) : ℂ) / z)) * H t := by
      have h1 : ∫ u in Ioi (0 : ℝ), F' t u =
          (-Complex.I) * ∫ u in Ioi (0 : ℝ), u_f u * v_f' u := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
        simp only [F', u_f, v_f', Complex.ofReal_zero, zero_add, Real.rpow_add_one (ne_of_gt hu)]
        push_cast; ring
      have h2 : -(∫ u in Ioi (0 : ℝ), u_f' u * v_f u) = (((α + 1 : ℝ) : ℂ) / z) * H t := by
        have hpull : ∫ u in Ioi (0 : ℝ), u_f' u * v_f u =
            (((α + 1 : ℝ) : ℂ) * (-z)⁻¹) * H t := by
          dsimp only [H]
          rw [← integral_const_mul]
          refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
          simp only [u_f', v_f, F]
          push_cast; ring
        rw [hpull, div_eq_mul_inv, inv_neg]; ring
      rw [h1, hibp, h2]; ring
    rwa [hval] at hparam
  -- Integrating factor W(t) = exp((α+1)/2 * log(1+t^2) + (α+1) * arctan(t) * i)
  set W : ℝ → ℂ := fun t =>
    Complex.exp ((((α + 1) / 2 * Real.log (1 + t ^ 2) : ℝ) : ℂ) +
      (((α + 1) * Real.arctan t : ℝ) : ℂ) * Complex.I)
  have hΦ_deriv : ∀ t : ℝ, HasDerivAt (fun x => W x * H x) 0 t := by
    intro t
    have h1t_pos : 0 < 1 + t ^ 2 := by positivity
    have ha_d : HasDerivAt (fun x : ℝ => (α + 1) / 2 * Real.log (1 + x ^ 2))
        ((α + 1) * t / (1 + t ^ 2)) t := by
      have hpoly : HasDerivAt (fun x : ℝ => 1 + x ^ 2) (2 * t) t := by
        simpa using (hasDerivAt_pow 2 t).const_add (1 : ℝ)
      have hlog : HasDerivAt (fun x : ℝ => Real.log (1 + x ^ 2)) ((1 + t ^ 2)⁻¹ * (2 * t)) t := by
        have h := (Real.hasDerivAt_log (ne_of_gt h1t_pos)).comp t hpoly
        simpa only [Function.comp_def] using h
      have hmul := hlog.const_mul ((α + 1) / 2)
      convert hmul using 1
      field_simp [ne_of_gt h1t_pos]
      all_goals ring
    have hb_d : HasDerivAt (fun x : ℝ => (α + 1) * Real.arctan x)
        ((α + 1) / (1 + t ^ 2)) t := by
      have h := (Real.hasDerivAt_arctan t).const_mul (α + 1)
      convert h using 1
      ring
    have hW_d := hasDerivAt_cexp_real_parts ha_d hb_d
    have hprod := hW_d.mul (hH_deriv t)
    convert hprod using 1
    have hsum_zero :
        ((((α + 1) * t / (1 + t ^ 2) : ℝ) : ℂ) + (((α + 1) / (1 + t ^ 2) : ℝ) : ℂ) * Complex.I) +
          (-Complex.I * (((α + 1 : ℝ) : ℂ) / (1 + (t : ℂ) * Complex.I))) = 0 := by
      have hD_ne : (1 : ℂ) + (t : ℂ) ^ 2 ≠ 0 := by
        have hcast : ((1 + t ^ 2 : ℝ) : ℂ) = 1 + (t : ℂ) ^ 2 := by push_cast; ring
        rw [← hcast]
        exact Complex.ofReal_ne_zero.mpr (ne_of_gt h1t_pos)
      have hz_ne : (1 : ℂ) + (t : ℂ) * Complex.I ≠ 0 := by
        intro h0
        have hre := congrArg Complex.re h0
        simp at hre
      have hD_fac : (1 : ℂ) + (t : ℂ) ^ 2 = (1 + (t : ℂ) * Complex.I) * (1 - (t : ℂ) * Complex.I) := by
        calc (1 : ℂ) + (t : ℂ) ^ 2
            = 1 - (t : ℂ) ^ 2 * Complex.I ^ 2 := by rw [Complex.I_sq]; ring
          _ = (1 + (t : ℂ) * Complex.I) * (1 - (t : ℂ) * Complex.I) := by ring
      apply mul_left_cancel₀ hD_ne
      rw [mul_zero]
      have h1 : ((1 : ℂ) + (t : ℂ) ^ 2) * (((α + 1) * t / (1 + t ^ 2) : ℝ) : ℂ) =
          (((α + 1 : ℝ) : ℂ) * (t : ℂ)) := by
        push_cast
        exact mul_div_cancel₀ _ hD_ne
      have h2 : ((1 : ℂ) + (t : ℂ) ^ 2) * ((((α + 1) / (1 + t ^ 2) : ℝ) : ℂ) * Complex.I) =
          (((α + 1 : ℝ) : ℂ) * Complex.I) := by
        push_cast
        rw [← mul_assoc, mul_div_cancel₀ _ hD_ne]
      have h3 : ((1 : ℂ) + (t : ℂ) ^ 2) * (-Complex.I * (((α + 1 : ℝ) : ℂ) / (1 + (t : ℂ) * Complex.I))) =
          -Complex.I * (((α + 1 : ℝ) : ℂ) * (1 - (t : ℂ) * Complex.I)) := by
        rw [hD_fac]
        have hcancel : (1 + (t : ℂ) * Complex.I) * (((α + 1 : ℝ) : ℂ) / (1 + (t : ℂ) * Complex.I)) =
            ((α + 1 : ℝ) : ℂ) := mul_div_cancel₀ _ hz_ne
        calc (1 + (t : ℂ) * Complex.I) * (1 - (t : ℂ) * Complex.I) *
              (-Complex.I * (((α + 1 : ℝ) : ℂ) / (1 + (t : ℂ) * Complex.I)))
            = -Complex.I * ((1 + (t : ℂ) * Complex.I) * (((α + 1 : ℝ) : ℂ) / (1 + (t : ℂ) * Complex.I))) *
                (1 - (t : ℂ) * Complex.I) := by ring
          _ = -Complex.I * ((α + 1 : ℝ) : ℂ) * (1 - (t : ℂ) * Complex.I) := by rw [hcancel]
          _ = -Complex.I * (((α + 1 : ℝ) : ℂ) * (1 - (t : ℂ) * Complex.I)) := by ring
      rw [mul_add, mul_add, h1, h2, h3]
      have hI2 : Complex.I * Complex.I = -1 := by rw [← sq, Complex.I_sq]
      calc (((α + 1 : ℝ) : ℂ) * (t : ℂ)) + (((α + 1 : ℝ) : ℂ) * Complex.I) +
            -Complex.I * (((α + 1 : ℝ) : ℂ) * (1 - (t : ℂ) * Complex.I))
          = ((α + 1 : ℝ) : ℂ) * (t : ℂ) * (1 + Complex.I * Complex.I) := by ring
        _ = ((α + 1 : ℝ) : ℂ) * (t : ℂ) * (1 + (-1)) := by rw [hI2]
        _ = 0 := by ring
    calc (0 : ℂ)
        = ((((α + 1) * t / (1 + t ^ 2) : ℝ) : ℂ) + (((α + 1) / (1 + t ^ 2) : ℝ) : ℂ) * Complex.I +
            (-Complex.I * (((α + 1 : ℝ) : ℂ) / (1 + (t : ℂ) * Complex.I)))) * (W t * H t) := by
          rw [hsum_zero, zero_mul]
      _ = _ := by dsimp only [W]; ring
  have hconst : ∀ t : ℝ, W t * H t = W 0 * H 0 := fun t =>
    is_const_of_deriv_eq_zero (fun x => (hΦ_deriv x).differentiableAt)
      (fun x => (hΦ_deriv x).deriv) t 0
  have hW0 : W 0 = 1 := by simp [W]
  have hH0 : H 0 = (Γ₀ : ℂ) := by
    have hcomm := Complex.ofRealCLM.integral_comp_comm hG_int
    change ∫ u in Ioi (0 : ℝ), ((Real.exp (-u) * u ^ α : ℝ) : ℂ) = (Γ₀ : ℂ) at hcomm
    rw [← hcomm]
    dsimp only [H]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
    simp only [F, zero_mul, Complex.ofReal_zero, add_zero, ← Complex.ofReal_exp, Complex.ofReal_mul]
  have hnorm_W : ∀ t : ℝ, ‖W t‖ = (1 + t ^ 2) ^ ((α + 1) / 2) := by
    intro t
    simp only [W, Complex.norm_exp, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, zero_mul, sub_self, add_zero]
    rw [Real.rpow_def_of_pos (by positivity : (0 : ℝ) < 1 + t ^ 2), mul_comm]
  set Kπ : ℝ := max 1 (2 * Real.pi)
  have hKπ_pos : 0 < Kπ := lt_of_lt_of_le one_pos (le_max_left _ _)
  refine ⟨Γ₀ * Kπ ^ (-1 - α), mul_pos hΓ₀_pos (Real.rpow_pos_of_pos hKπ_pos _), fun s => ?_⟩
  set t : ℝ := 2 * Real.pi * s
  have hHeq : H t = ∫ u in Ioi (0 : ℝ), ((Real.exp (-u) * u ^ α : ℝ) : ℂ) * ePhase ((-s) * u) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
    simp only [F, t, ePhase]
    rw [Complex.exp_add, ← Complex.ofReal_exp]
    have harg : (((2 * Real.pi * s * (-u) : ℝ) : ℂ) * Complex.I) =
        2 * Real.pi * Complex.I * (((-s) * u : ℝ) : ℂ) := by push_cast; ring
    rw [harg]
    push_cast; ring
  have hprod_norm : ‖W t‖ * ‖H t‖ = Γ₀ := by
    rw [← norm_mul, hconst t, hW0, one_mul, hH0, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hΓ₀_pos]
  have hW_le : ‖W t‖ ≤ (Kπ * (1 + |s|)) ^ (α + 1) := by
    rw [hnorm_W t]
    have h1 : 1 + t ^ 2 ≤ (1 + |t|) ^ 2 := by nlinarith [abs_nonneg t, sq_abs t]
    have h2 : 1 + |t| ≤ Kπ * (1 + |s|) := by
      have habs : |t| = 2 * Real.pi * |s| := by
        simp only [t, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
      rw [habs]
      have hK1 : 1 ≤ Kπ := le_max_left (1 : ℝ) (2 * Real.pi)
      have hK2 : 2 * Real.pi ≤ Kπ := le_max_right (1 : ℝ) (2 * Real.pi)
      nlinarith [abs_nonneg s]
    have hsq : 1 + t ^ 2 ≤ (Kπ * (1 + |s|)) ^ 2 :=
      le_trans h1 (pow_le_pow_left₀ (by positivity) h2 2)
    calc (1 + t ^ 2) ^ ((α + 1) / 2)
        ≤ ((Kπ * (1 + |s|)) ^ 2) ^ ((α + 1) / 2) :=
          Real.rpow_le_rpow (by positivity) hsq (by linarith)
      _ = (Kπ * (1 + |s|)) ^ (α + 1) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
          congr 1; push_cast; ring
  have hW_pos : 0 < (Kπ * (1 + |s|)) ^ (α + 1) := Real.rpow_pos_of_pos (by positivity) _
  have hΓ_le : Γ₀ ≤ (Kπ * (1 + |s|)) ^ (α + 1) * ‖H t‖ := by
    rw [← hprod_norm]
    exact mul_le_mul_of_nonneg_right hW_le (norm_nonneg _)
  have hmul := mul_le_mul_of_nonneg_left hΓ_le
    (Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ Kπ * (1 + |s|)) (-1 - α))
  have hcancel : (Kπ * (1 + |s|)) ^ (-1 - α) * ((Kπ * (1 + |s|)) ^ (α + 1) * ‖H t‖) = ‖H t‖ := by
    rw [← mul_assoc, ← Real.rpow_add (by positivity : (0 : ℝ) < Kπ * (1 + |s|)),
      show (-1 - α) + (α + 1) = 0 by ring, Real.rpow_zero, one_mul]
  rw [hcancel, Real.mul_rpow (le_of_lt hKπ_pos) (by positivity)] at hmul
  rw [← hHeq]
  calc Γ₀ * Kπ ^ (-1 - α) * (1 + |s|) ^ (-1 - α)
      = Kπ ^ (-1 - α) * (1 + |s|) ^ (-1 - α) * Γ₀ := by ring
    _ ≤ ‖H t‖ := hmul

private lemma abs_rpow_sub_rpow_le (r : ℝ) {x y : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) :
    |x ^ r - y ^ r| ≤ |r| * max (x ^ (r - 1)) (y ^ (r - 1)) * |x - y| := by
  by_cases hxy : x = y
  · subst hxy; simp
  · wlog hlt : x < y generalizing x y
    · have hgt : y < x := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hxy)
      have h := this hy hx (Ne.symm hxy) hgt
      rwa [abs_sub_comm y x, abs_sub_comm (y ^ r), max_comm] at h
    · have hcont : ContinuousOn (fun w : ℝ => w ^ r) (Icc x y) :=
        ContinuousOn.rpow_const continuousOn_id fun w hw => Or.inl (ne_of_gt (by linarith [hw.1]))
      have hderiv : ∀ w ∈ Ioo x y, HasDerivAt (fun z : ℝ => z ^ r) (r * w ^ (r - 1)) w :=
        fun w hw => Real.hasDerivAt_rpow_const (p := r) (x := w) (Or.inl (ne_of_gt (by linarith [hw.1])))
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun w : ℝ => w ^ r)
        (fun w : ℝ => r * w ^ (r - 1)) hlt hcont hderiv
      have hdiff : y ^ r - x ^ r = (r * c ^ (r - 1)) * (y - x) := by
        rw [hslope, div_mul_cancel₀ _ (sub_ne_zero.mpr (ne_of_gt hlt))]
      have hc_pos : 0 < c := by linarith [hc.1]
      have hc_bd : c ^ (r - 1) ≤ max (x ^ (r - 1)) (y ^ (r - 1)) := by
        by_cases hr1 : 0 ≤ r - 1
        · exact le_trans (Real.rpow_le_rpow (le_of_lt hc_pos) (le_of_lt hc.2) hr1) (le_max_right _ _)
        · push_neg at hr1
          exact le_trans (Real.rpow_le_rpow_of_nonpos (by linarith) (le_of_lt hc.1) (le_of_lt hr1))
            (le_max_left _ _)
      rw [abs_sub_comm (x ^ r), hdiff, abs_mul, abs_mul, abs_sub_comm y x,
        abs_of_pos (Real.rpow_pos_of_pos hc_pos _)]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc_bd (abs_nonneg r)) (abs_nonneg _)

private lemma abs_logFunc_one_sub_log_le {s u : ℝ} (hs : 100 ≤ |s|) (hu0 : 0 < u) (hu2 : u ≤ 1 / 2) :
    |logFunc 1 u - Real.log (Real.exp 1 + |s|)| ≤ 3 + |Real.log (|s| * u)| := by
  have hs_pos : 0 < |s| := by linarith
  have h2u_pos : 0 < 2 - u := by linarith
  have hlog1 : logFunc 1 u = 1 - Real.log u - Real.log (2 - u) := by
    unfold logFunc
    rw [one_mul, one_mul, Real.log_div (ne_of_gt (Real.exp_pos 1)) (ne_of_gt (mul_pos hu0 h2u_pos)),
      Real.log_exp, Real.log_mul (ne_of_gt hu0) (ne_of_gt h2u_pos)]
    ring
  have hlog_s : Real.log (Real.exp 1 + |s|) = Real.log |s| + Real.log (1 + Real.exp 1 / |s|) := by
    have heq : Real.exp 1 + |s| = |s| * (1 + Real.exp 1 / |s|) := by
      field_simp [ne_of_gt hs_pos]; all_goals ring
    rw [heq, Real.log_mul (ne_of_gt hs_pos) (by positivity)]
  have hlog_su : Real.log (|s| * u) = Real.log |s| + Real.log u :=
    Real.log_mul (ne_of_gt hs_pos) (ne_of_gt hu0)
  have hdiff : logFunc 1 u - Real.log (Real.exp 1 + |s|) =
      (1 - Real.log (2 - u) - Real.log (1 + Real.exp 1 / |s|)) - Real.log (|s| * u) := by
    linarith
  have hL1_lo : 0 ≤ Real.log (2 - u) := Real.log_nonneg (by linarith)
  have hL1_hi : Real.log (2 - u) ≤ 1 :=
    le_trans (Real.log_le_log h2u_pos (by linarith)) log_two_le_one
  have hL2_lo : 0 ≤ Real.log (1 + Real.exp 1 / |s|) :=
    Real.log_nonneg (by linarith [div_nonneg (le_of_lt (Real.exp_pos 1)) (le_of_lt hs_pos)])
  have hL2_hi : Real.log (1 + Real.exp 1 / |s|) ≤ 1 := by
    have hdiv : Real.exp 1 / |s| ≤ 1 := (div_le_one hs_pos).mpr (by linarith [exp_one_le_four])
    exact le_trans (Real.log_le_log (by positivity) (by linarith)) log_two_le_one
  have hc_bd : |1 - Real.log (2 - u) - Real.log (1 + Real.exp 1 / |s|)| ≤ 3 :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  rw [hdiff]
  calc |(1 - Real.log (2 - u) - Real.log (1 + Real.exp 1 / |s|)) - Real.log (|s| * u)|
      ≤ |1 - Real.log (2 - u) - Real.log (1 + Real.exp 1 / |s|)| + |Real.log (|s| * u)| :=
        abs_sub _ _
    _ ≤ 3 + |Real.log (|s| * u)| := by linarith

private def hLogDiffFar (d : ℕ) (p b s u : ℝ) : ℝ :=
  if u ∈ Ioo (0 : ℝ) 1 then
    (1 - zetaBump (|s| * u)) * bumpReal (1 - u) * (2 - u) ^ alphaBR d p * u ^ alphaBR d p *
      ((logFunc 1 u) ^ (-b) - (Real.log (Real.exp 1 + |s|)) ^ (-b))
  else 0

private lemma contDiff_hLogDiffFar (d : ℕ) (p b : ℝ) {s : ℝ} (hs : 100 ≤ |s|) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (hLogDiffFar d p b s) := by
  have hs_pos : 0 < |s| := by linarith
  have hcd_Ioo : ContDiffOn ℝ (∞ : WithTop ℕ∞)
      (fun u => (1 - zetaBump (|s| * u)) * bumpReal (1 - u) * (2 - u) ^ alphaBR d p *
        u ^ alphaBR d p * ((logFunc 1 u) ^ (-b) - (Real.log (Real.exp 1 + |s|)) ^ (-b)))
      (Ioo (0 : ℝ) 1) := by
    have h1 : ContDiffOn ℝ (∞ : WithTop ℕ∞) (fun u => 1 - zetaBump (|s| * u)) (Ioo (0 : ℝ) 1) :=
      (contDiff_const.sub (zetaBump.contDiff.comp (contDiff_const.mul contDiff_id))).contDiffOn
    have h2 : ContDiffOn ℝ (∞ : WithTop ℕ∞) (fun u => bumpReal (1 - u)) (Ioo (0 : ℝ) 1) :=
      (bumpReal.contDiff.comp (contDiff_const.sub contDiff_id)).contDiffOn
    have h3 : ContDiffOn ℝ (∞ : WithTop ℕ∞) (fun u : ℝ => (2 - u) ^ alphaBR d p) (Ioo (0 : ℝ) 1) :=
      contDiffOn_rpow_pos (contDiffOn_const.sub contDiffOn_id) fun u hu => by linarith [hu.2]
    have h4 : ContDiffOn ℝ (∞ : WithTop ℕ∞) (fun u : ℝ => u ^ alphaBR d p) (Ioo (0 : ℝ) 1) :=
      contDiffOn_rpow_pos contDiffOn_id fun _ hu => hu.1
    have h5 : ContDiffOn ℝ (∞ : WithTop ℕ∞)
        (fun u => (logFunc 1 u) ^ (-b) - (Real.log (Real.exp 1 + |s|)) ^ (-b)) (Ioo (0 : ℝ) 1) :=
      (contDiffOn_rpow_pos (by simpa using contDiffOn_logFunc one_pos) fun u hu =>
        lt_of_lt_of_le one_pos (logFunc_ge_one_on_Ioo one_pos (by simpa using hu))).sub contDiffOn_const
    exact (((h1.mul h2).mul h3).mul h4).mul h5
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ Ioo (0 : ℝ) 1
  · refine (hcd_Ioo.contDiffAt (isOpen_Ioo.mem_nhds hx)).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    unfold hLogDiffFar; rw [if_pos hy]
  · by_cases hx0 : x ≤ 0
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      have hx_mem : x ∈ Iio (1 / |s|) := lt_of_le_of_lt hx0 (div_pos one_pos hs_pos)
      filter_upwards [isOpen_Iio.mem_nhds hx_mem] with y hy
      unfold hLogDiffFar
      split_ifs with hyI
      · have hy1 : |(|s| * y)| ≤ 1 := by
          rw [abs_of_pos (mul_pos hs_pos hyI.1)]
          have := mul_lt_mul_of_pos_left hy hs_pos
          rw [mul_one_div_cancel (ne_of_gt hs_pos)] at this
          exact le_of_lt this
        rw [zetaBump_eq_one hy1]; simp
      · rfl
    · push_neg at hx0
      have hx1 : 1 ≤ x := by
        by_contra hlt; push_neg at hlt; exact hx ⟨hx0, hlt⟩
      refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      have hx_mem : x ∈ Ioi (1 / 2 : ℝ) := by change (1 / 2 : ℝ) < x; linarith
      filter_upwards [isOpen_Ioi.mem_nhds hx_mem] with y hy
      unfold hLogDiffFar
      split_ifs with hyI
      · have hdist : bumpReal.rOut ≤ dist (1 - y) 1 := by
          rw [Real.dist_eq, abs_of_neg (by linarith [hy.out] : 1 - y - 1 < 0)]
          change (1 / 2 : ℝ) ≤ -(1 - y - 1); linarith [hy.out]
        rw [bumpReal.zero_of_le_dist hdist]; simp
      · rfl

private lemma hLogDiffFar_eq_zero_of_lt_inv {d : ℕ} {p b s u : ℝ} (hs : 0 < |s|) (hu : u < 1 / |s|) :
    hLogDiffFar d p b s u = 0 := by
  unfold hLogDiffFar
  split_ifs with huI
  · have hu1 : |(|s| * u)| ≤ 1 := by
      rw [abs_of_pos (mul_pos hs huI.1)]
      have := mul_lt_mul_of_pos_left hu hs
      rw [mul_one_div_cancel (ne_of_gt hs)] at this
      exact le_of_lt this
    rw [zetaBump_eq_one hu1]; simp
  · rfl

private lemma hLogDiffFar_eq_zero_of_gt_half {d : ℕ} {p b s u : ℝ} (hu : 1 / 2 < u) :
    hLogDiffFar d p b s u = 0 := by
  unfold hLogDiffFar
  split_ifs with huI
  · have hdist : bumpReal.rOut ≤ dist (1 - u) 1 := by
      rw [Real.dist_eq, abs_of_neg (by linarith : 1 - u - 1 < 0)]
      change (1 / 2 : ℝ) ≤ -(1 - u - 1); linarith
    rw [bumpReal.zero_of_le_dist hdist]; simp
  · rfl

private lemma kappa1D_lower_log_diff_near_bound
    {d : ℕ} (hd : 3 ≤ d) {p : ℝ} (hp1 : 1 < p) (hpc : p < pCrit d) (b : ℝ) :
    ∃ C_near : ℝ, 0 < C_near ∧ ∀ s : ℝ, 100 ≤ |s| →
      ‖∫ u in Ioc (0 : ℝ) (1 / 2 : ℝ),
        ((zetaBump (|s| * u) * bumpReal (1 - u) * (2 - u) ^ alphaBR d p * u ^ alphaBR d p *
          ((logFunc 1 u) ^ (-b) - (Real.log (Real.exp 1 + |s|)) ^ (-b)) : ℝ) : ℂ) *
          ePhase ((-s) * u)‖ ≤
        C_near * (1 + |s|) ^ (-1 - alphaBR d p) * (Real.log (Real.exp 1 + |s|)) ^ (-b - 1) := by
  set α := alphaBR d p
  have hα : 0 < α := alphaBR_pos hd hp1 hpc
  set K₀ : ℝ := max ((2 : ℝ) ^ (b + 1)) 1
  have hK₀_pos : 0 < K₀ := lt_of_lt_of_le one_pos (le_max_right _ _)
  set k₁ : ℝ := max (-b - 1) 0 + 1
  have hk₁_pos : 0 < k₁ := by dsimp only [k₁]; linarith [le_max_right (-b - 1) 0]
  set c_n : ℝ := α / k₁
  have hcn_pos : 0 < c_n := div_pos hα hk₁_pos
  set m_n : ℝ := min (1 / 4 : ℝ) c_n
  have hmn_pos : 0 < m_n := lt_min (by norm_num) hcn_pos
  set C_n0 : ℝ := (2 : ℝ) ^ α * (|b| * K₀ * ((2 : ℝ) ^ α * (m_n⁻¹) ^ k₁))
  have hCn0_nn : 0 ≤ C_n0 := by dsimp only [C_n0]; positivity
  set C_near : ℝ := 2 * C_n0 * (2 : ℝ) ^ (1 + α) + 1
  have hCnear_pos : 0 < C_near := by positivity
  refine ⟨C_near, hCnear_pos, ?_⟩
  have hnear : ∀ s : ℝ, 100 ≤ |s| →
      ‖∫ u in Ioc (0 : ℝ) (1 / 2 : ℝ),
        ((zetaBump (|s| * u) * bumpReal (1 - u) * (2 - u) ^ α * u ^ α *
          ((logFunc 1 u) ^ (-b) - (Real.log (Real.exp 1 + |s|)) ^ (-b)) : ℝ) : ℂ) *
          ePhase ((-s) * u)‖ ≤
        C_near * (1 + |s|) ^ (-1 - α) * (Real.log (Real.exp 1 + |s|)) ^ (-b - 1) := by
    intro s hs
    have hs_pos : 0 < |s| := by linarith
    set Ls : ℝ := Real.log (Real.exp 1 + |s|)
    have hLs_ge1 : 1 ≤ Ls := log_exp_add_ge_one (abs_nonneg s)
    have hLs_pos : 0 < Ls := by linarith
    set B : ℝ := C_n0 * |s| ^ (-α) * Ls ^ (-b - 1)
    have hB_nn : 0 ≤ B := mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg (le_of_lt hs_pos) _))
      (Real.rpow_nonneg (le_of_lt hLs_pos) _)
    have hg_int : Integrable ((Ioc (0 : ℝ) (2 / |s|)).indicator (fun _ => B))
        (volume.restrict (Ioc (0 : ℝ) (1 / 2 : ℝ))) := by
      rw [integrable_indicator_iff measurableSet_Ioc]
      refine integrableOn_const (ne_of_lt ?_)
      calc volume.restrict (Ioc (0 : ℝ) (1 / 2 : ℝ)) (Ioc (0 : ℝ) (2 / |s|))
          ≤ volume (Ioc (0 : ℝ) (2 / |s|)) := Measure.restrict_apply_le _ _
        _ < ⊤ := by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top
    have hpt : ∀ u ∈ Ioc (0 : ℝ) (1 / 2 : ℝ),
        ‖((zetaBump (|s| * u) * bumpReal (1 - u) * (2 - u) ^ α * u ^ α *
            ((logFunc 1 u) ^ (-b) - Ls ^ (-b)) : ℝ) : ℂ) * ePhase ((-s) * u)‖ ≤
          (Ioc (0 : ℝ) (2 / |s|)).indicator (fun _ => B) u := by
      intro u hu
      rw [norm_mul, norm_ePhase, mul_one, Complex.norm_real, Real.norm_eq_abs]
      by_cases hu2 : u ≤ 2 / |s|
      · have hmem : u ∈ Ioc (0 : ℝ) (2 / |s|) := ⟨hu.1, hu2⟩
        rw [Set.indicator_of_mem hmem]
        set v : ℝ := |s| * u
        have hv_pos : 0 < v := mul_pos hs_pos hu.1
        have hv_le2 : v ≤ 2 := by
          have := mul_le_mul_of_nonneg_left hu2 (le_of_lt hs_pos)
          rwa [mul_div_cancel₀ _ (ne_of_gt hs_pos)] at this
        set z : ℝ := Real.log (2 / v)
        have hz_nn : 0 ≤ z := Real.log_nonneg ((one_le_div hv_pos).mpr hv_le2)
        have hlogv_bd : |Real.log v| ≤ 1 + z := by
          have h1 : Real.log v = Real.log 2 - z := by
            dsimp only [z]
            rw [Real.log_div (by norm_num : (2 : ℝ) ≠ 0) (ne_of_gt hv_pos)]
            ring
          rw [h1]
          calc |Real.log 2 - z| ≤ |Real.log 2| + |z| := abs_sub _ _
            _ = Real.log 2 + z := by rw [abs_of_pos (Real.log_pos (by norm_num)), abs_of_nonneg hz_nn]
            _ ≤ 1 + z := by linarith [log_two_le_one]
        have hdiff_log : |logFunc 1 u - Ls| ≤ 4 + z := by
          have h1 : |logFunc 1 u - Ls| ≤ 3 + |Real.log v| := abs_logFunc_one_sub_log_le hs hu.1 hu.2
          linarith
        have hlog1 : 1 ≤ logFunc 1 u := logFunc_ge_one_on_Ioo one_pos ⟨hu.1, by linarith [hu.2]⟩
        have hlog_lo : (1 / 2 : ℝ) * Ls ≤ logFunc 1 u :=
          mid_t_log_lower_of_le_two_div (t := 1) (by norm_num) (by norm_num) hs hu.1 hu2 (by linarith [hu.2])
        have hlog_hi : logFunc 1 u ≤ (2 + z) * Ls := by
          have hu_eq : u = v / |s| := by simp only [v]; rw [mul_div_cancel_left₀ _ (ne_of_gt hs_pos)]
          obtain ⟨_, _, _, hy_lo, _, _, _⟩ := mid_t_y_bounds (t := 1) (by norm_num) (by norm_num) hu.1 (by linarith [hu.2])
          have hy_pos : 0 < u * (1 * (2 - 1 * u)) := by linarith [hu.1]
          have harg_le : Real.exp 1 / (u * (1 * (2 - 1 * u))) ≤ (Real.exp 1 + |s|) ^ 2 * (2 / v) := by
            have h1 : Real.exp 1 / (u * (1 * (2 - 1 * u))) ≤ Real.exp 1 / ((5 / 8 : ℝ) * u) :=
              div_le_div_of_nonneg_left (le_of_lt (Real.exp_pos 1)) (by linarith [hu.1]) hy_lo
            have h2 : Real.exp 1 / ((5 / 8 : ℝ) * u) ≤ (Real.exp 1 + |s|) ^ 2 * (2 / v) := by
              rw [hu_eq, div_le_iff₀ (by positivity)]
              have hmul : (8 / 5 : ℝ) * Real.exp 1 * |s| ≤ 2 * (Real.exp 1 + |s|) ^ 2 := by
                nlinarith [exp_one_le_four, Real.exp_pos 1]
              have hrew : (Real.exp 1 + |s|) ^ 2 * (2 / v) * (5 / 8 * (v / |s|)) =
                  (5 / 8) * (2 * (Real.exp 1 + |s|) ^ 2) / |s| := by
                field_simp [ne_of_gt hv_pos, ne_of_gt hs_pos]; all_goals ring
              rw [hrew, le_div_iff₀ hs_pos]; nlinarith
            exact le_trans h1 h2
          unfold logFunc
          calc Real.log (Real.exp 1 / (u * (1 * (2 - 1 * u))))
              ≤ Real.log ((Real.exp 1 + |s|) ^ 2 * (2 / v)) :=
                Real.log_le_log (div_pos (Real.exp_pos 1) hy_pos) harg_le
            _ = 2 * Ls + z := by
                rw [Real.log_mul (ne_of_gt (sq_pos_of_pos (by linarith [Real.exp_pos 1])))
                  (ne_of_gt (div_pos (by norm_num) hv_pos)), Real.log_pow]
                push_cast; rfl
            _ ≤ (2 + z) * Ls := by nlinarith
        have hmax_bd : max ((logFunc 1 u) ^ (-b - 1)) (Ls ^ (-b - 1)) * (4 + z) ≤
            K₀ * (4 + z) ^ k₁ * Ls ^ (-b - 1) := by
          by_cases hb1 : -b - 1 ≤ 0
          · have hk1_eq : k₁ = 1 := by simp only [k₁, max_eq_right hb1, zero_add]
            have h1 : (logFunc 1 u) ^ (-b - 1) ≤ K₀ * Ls ^ (-b - 1) := by
              calc (logFunc 1 u) ^ (-b - 1)
                  ≤ ((1 / 2 : ℝ) * Ls) ^ (-b - 1) :=
                    Real.rpow_le_rpow_of_nonpos (mul_pos (by norm_num) hLs_pos) hlog_lo hb1
                _ = (2 : ℝ) ^ (b + 1) * Ls ^ (-b - 1) := by
                    rw [Real.mul_rpow (by norm_num) (le_of_lt hLs_pos),
                      show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.inv_rpow (by norm_num),
                      show (-b - 1 : ℝ) = -(b + 1) by ring, Real.rpow_neg (by norm_num), inv_inv]
                _ ≤ K₀ * Ls ^ (-b - 1) :=
                    mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (le_of_lt hLs_pos) _)
            have h2 : Ls ^ (-b - 1) ≤ K₀ * Ls ^ (-b - 1) := by
              have hK1 : 1 ≤ K₀ := le_max_right _ _
              nlinarith [Real.rpow_nonneg (le_of_lt hLs_pos) (-b - 1)]
            rw [hk1_eq, Real.rpow_one]
            calc max ((logFunc 1 u) ^ (-b - 1)) (Ls ^ (-b - 1)) * (4 + z)
                ≤ (K₀ * Ls ^ (-b - 1)) * (4 + z) := mul_le_mul_of_nonneg_right (max_le h1 h2) (by linarith)
              _ = K₀ * (4 + z) * Ls ^ (-b - 1) := by ring
          · push_neg at hb1
            have hk1_eq : k₁ = (-b - 1) + 1 := by simp only [k₁, max_eq_left (le_of_lt hb1)]
            have h1 : (logFunc 1 u) ^ (-b - 1) ≤ K₀ * (4 + z) ^ (-b - 1) * Ls ^ (-b - 1) := by
              have hK1 : 1 ≤ K₀ := le_max_right _ _
              calc (logFunc 1 u) ^ (-b - 1)
                  ≤ ((2 + z) * Ls) ^ (-b - 1) := Real.rpow_le_rpow (by linarith) hlog_hi (le_of_lt hb1)
                _ = (2 + z) ^ (-b - 1) * Ls ^ (-b - 1) := Real.mul_rpow (by linarith) (le_of_lt hLs_pos)
                _ ≤ (4 + z) ^ (-b - 1) * Ls ^ (-b - 1) :=
                    mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by linarith) (by linarith) (le_of_lt hb1))
                      (Real.rpow_nonneg (le_of_lt hLs_pos) _)
                _ ≤ K₀ * (4 + z) ^ (-b - 1) * Ls ^ (-b - 1) := by
                    rw [mul_assoc]
                    exact le_mul_of_one_le_left (by positivity) hK1
            have h2 : Ls ^ (-b - 1) ≤ K₀ * (4 + z) ^ (-b - 1) * Ls ^ (-b - 1) := by
              have hK1 : 1 ≤ K₀ := le_max_right _ _
              have h4z : 1 ≤ (4 + z) ^ (-b - 1) := Real.one_le_rpow (by linarith) (le_of_lt hb1)
              have hprod1 : 1 ≤ K₀ * (4 + z) ^ (-b - 1) := one_le_mul_of_one_le_of_one_le hK1 h4z
              exact le_mul_of_one_le_left (Real.rpow_nonneg (le_of_lt hLs_pos) _) hprod1
            rw [hk1_eq, Real.rpow_add_one (ne_of_gt (by linarith : (0 : ℝ) < 4 + z))]
            calc max ((logFunc 1 u) ^ (-b - 1)) (Ls ^ (-b - 1)) * (4 + z)
                ≤ (K₀ * (4 + z) ^ (-b - 1) * Ls ^ (-b - 1)) * (4 + z) :=
                  mul_le_mul_of_nonneg_right (max_le h1 h2) (by linarith)
              _ = K₀ * ((4 + z) ^ (-b - 1) * (4 + z)) * Ls ^ (-b - 1) := by ring
        have hdelta : |(logFunc 1 u) ^ (-b) - Ls ^ (-b)| ≤
            |b| * K₀ * (4 + z) ^ k₁ * Ls ^ (-b - 1) := by
          have hmvt := abs_rpow_sub_rpow_le (-b) hlog1 hLs_ge1
          rw [abs_neg] at hmvt
          calc |(logFunc 1 u) ^ (-b) - Ls ^ (-b)|
              ≤ |b| * max ((logFunc 1 u) ^ (-b - 1)) (Ls ^ (-b - 1)) * |logFunc 1 u - Ls| := hmvt
            _ ≤ |b| * (max ((logFunc 1 u) ^ (-b - 1)) (Ls ^ (-b - 1)) * (4 + z)) := by
                rw [mul_assoc]
                exact mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left hdiff_log
                    (le_trans (Real.rpow_nonneg (le_of_lt hLs_pos) _) (le_max_right _ _))) (abs_nonneg b)
            _ ≤ |b| * (K₀ * (4 + z) ^ k₁ * Ls ^ (-b - 1)) :=
                mul_le_mul_of_nonneg_left hmax_bd (abs_nonneg b)
            _ = |b| * K₀ * (4 + z) ^ k₁ * Ls ^ (-b - 1) := by ring
        have hv_prod : v ^ α * (4 + z) ^ k₁ ≤ (2 : ℝ) ^ α * (m_n⁻¹) ^ k₁ := by
          have hlin : m_n * (4 + z) ≤ Real.exp (c_n * z) := by
            have hm1 : m_n ≤ 1 / 4 := min_le_left _ _
            have hm2 : m_n ≤ c_n := min_le_right _ _
            calc m_n * (4 + z) = 4 * m_n + m_n * z := by ring
              _ ≤ 1 + c_n * z := by nlinarith
              _ ≤ Real.exp (c_n * z) := by linarith [Real.add_one_le_exp (c_n * z)]
          have h4z : 4 + z ≤ m_n⁻¹ * Real.exp (c_n * z) := by
            have hmul := mul_le_mul_of_nonneg_left hlin (inv_nonneg.mpr (le_of_lt hmn_pos))
            rwa [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hmn_pos), one_mul] at hmul
          have h4z_pow : (4 + z) ^ k₁ ≤ (m_n⁻¹) ^ k₁ * Real.exp (α * z) := by
            calc (4 + z) ^ k₁ ≤ (m_n⁻¹ * Real.exp (c_n * z)) ^ k₁ :=
                  Real.rpow_le_rpow (by linarith) h4z (le_of_lt hk₁_pos)
              _ = (m_n⁻¹) ^ k₁ * (Real.exp (c_n * z)) ^ k₁ :=
                  Real.mul_rpow (inv_nonneg.mpr (le_of_lt hmn_pos)) (le_of_lt (Real.exp_pos _))
              _ = (m_n⁻¹) ^ k₁ * Real.exp (α * z) := by
                  congr 1; rw [← Real.exp_mul]; congr 1
                  have hck : c_n * k₁ = α := div_mul_cancel₀ α (ne_of_gt hk₁_pos)
                  rw [← hck]; ring
          have hv_pow : v ^ α = (2 : ℝ) ^ α * Real.exp (-(α * z)) := by
            have hv_eq : v = 2 * Real.exp (-z) := by
              simp only [z]
              rw [Real.exp_neg, Real.exp_log (div_pos (by norm_num) hv_pos), inv_div,
                mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
            conv_lhs => rw [hv_eq]
            rw [Real.mul_rpow (by norm_num) (le_of_lt (Real.exp_pos _)), ← Real.exp_mul]
            congr 2; ring
          calc v ^ α * (4 + z) ^ k₁
              ≤ (2 : ℝ) ^ α * Real.exp (-(α * z)) * ((m_n⁻¹) ^ k₁ * Real.exp (α * z)) := by
                rw [hv_pow]
                exact mul_le_mul_of_nonneg_left h4z_pow (by positivity)
            _ = (2 : ℝ) ^ α * (m_n⁻¹) ^ k₁ * (Real.exp (-(α * z)) * Real.exp (α * z)) := by ring
            _ = (2 : ℝ) ^ α * (m_n⁻¹) ^ k₁ := by
                rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
        have hu_pow : u ^ α = |s| ^ (-α) * v ^ α := by
          have hu_eq : u = v / |s| := by simp only [v]; rw [mul_div_cancel_left₀ _ (ne_of_gt hs_pos)]
          rw [hu_eq, div_eq_mul_inv, Real.mul_rpow (le_of_lt hv_pos) (inv_nonneg.mpr (le_of_lt hs_pos)),
            Real.inv_rpow (le_of_lt hs_pos), Real.rpow_neg (le_of_lt hs_pos), mul_comm]
        have hpref : |zetaBump (|s| * u) * bumpReal (1 - u) * (2 - u) ^ α| ≤ (2 : ℝ) ^ α := by
          rw [abs_of_nonneg (mul_nonneg (mul_nonneg zetaBump.nonneg bumpReal.nonneg)
            (Real.rpow_nonneg (by linarith [hu.2]) _))]
          have hzb : zetaBump (|s| * u) * bumpReal (1 - u) ≤ 1 := by
            nlinarith [zetaBump.nonneg (x := |s| * u), zetaBump.le_one (x := |s| * u),
              bumpReal.nonneg (x := 1 - u), bumpReal.le_one (x := 1 - u)]
          have h2u : (2 - u) ^ α ≤ (2 : ℝ) ^ α :=
            Real.rpow_le_rpow (by linarith [hu.2]) (by linarith [hu.1]) (le_of_lt hα)
          nlinarith [Real.rpow_nonneg (by linarith [hu.2] : (0 : ℝ) ≤ 2 - u) α,
            mul_nonneg (zetaBump.nonneg (x := |s| * u)) (bumpReal.nonneg (x := 1 - u))]
        rw [abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg (le_of_lt hu.1) _)]
        have hmid : u ^ α * |(logFunc 1 u) ^ (-b) - Ls ^ (-b)| ≤
            |b| * K₀ * ((2 : ℝ) ^ α * (m_n⁻¹) ^ k₁) * |s| ^ (-α) * Ls ^ (-b - 1) := by
          calc u ^ α * |(logFunc 1 u) ^ (-b) - Ls ^ (-b)|
              ≤ (|s| ^ (-α) * v ^ α) * (|b| * K₀ * (4 + z) ^ k₁ * Ls ^ (-b - 1)) := by
                rw [hu_pow]
                exact mul_le_mul_of_nonneg_left hdelta (by positivity)
            _ = (|b| * K₀ * |s| ^ (-α) * Ls ^ (-b - 1)) * (v ^ α * (4 + z) ^ k₁) := by ring
            _ ≤ (|b| * K₀ * |s| ^ (-α) * Ls ^ (-b - 1)) * ((2 : ℝ) ^ α * (m_n⁻¹) ^ k₁) :=
                mul_le_mul_of_nonneg_left hv_prod (mul_nonneg (mul_nonneg (mul_nonneg (abs_nonneg b)
                  (le_of_lt hK₀_pos)) (Real.rpow_nonneg (le_of_lt hs_pos) _))
                  (Real.rpow_nonneg (le_of_lt hLs_pos) _))
            _ = _ := by ring
        calc |zetaBump (|s| * u) * bumpReal (1 - u) * (2 - u) ^ α| * u ^ α *
                |(logFunc 1 u) ^ (-b) - Ls ^ (-b)|
            = |zetaBump (|s| * u) * bumpReal (1 - u) * (2 - u) ^ α| *
                (u ^ α * |(logFunc 1 u) ^ (-b) - Ls ^ (-b)|) := by ring
          _ ≤ (2 : ℝ) ^ α * (|b| * K₀ * ((2 : ℝ) ^ α * (m_n⁻¹) ^ k₁) * |s| ^ (-α) * Ls ^ (-b - 1)) :=
              mul_le_mul hpref hmid (mul_nonneg (Real.rpow_nonneg (le_of_lt hu.1) _) (abs_nonneg _))
                (by positivity)
          _ = B := by simp only [B, C_n0]; ring
      · push_neg at hu2
        have hnot : u ∉ Ioc (0 : ℝ) (2 / |s|) := fun h => not_le_of_gt hu2 h.2
        rw [Set.indicator_of_notMem hnot]
        have hge2 : 2 ≤ |(|s| * u)| := by
          rw [abs_of_pos (mul_pos hs_pos hu.1)]
          have := mul_lt_mul_of_pos_left hu2 hs_pos
          rw [mul_div_cancel₀ _ (ne_of_gt hs_pos)] at this
          exact le_of_lt this
        rw [zetaBump_eq_zero hge2]; simp
    have hnorm_le : ‖∫ u in Ioc (0 : ℝ) (1 / 2 : ℝ),
        ((zetaBump (|s| * u) * bumpReal (1 - u) * (2 - u) ^ α * u ^ α *
          ((logFunc 1 u) ^ (-b) - Ls ^ (-b)) : ℝ) : ℂ) * ePhase ((-s) * u)‖ ≤ (2 / |s|) * B := by
      calc ‖∫ u in Ioc (0 : ℝ) (1 / 2 : ℝ),
              ((zetaBump (|s| * u) * bumpReal (1 - u) * (2 - u) ^ α * u ^ α *
                ((logFunc 1 u) ^ (-b) - Ls ^ (-b)) : ℝ) : ℂ) * ePhase ((-s) * u)‖
          ≤ ∫ u in Ioc (0 : ℝ) (1 / 2 : ℝ), (Ioc (0 : ℝ) (2 / |s|)).indicator (fun _ => B) u := by
            refine norm_integral_le_of_norm_le hg_int ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
            exact hpt u hu
        _ = B * (volume.restrict (Ioc (0 : ℝ) (1 / 2 : ℝ))).real (Ioc (0 : ℝ) (2 / |s|)) := by
            rw [integral_indicator measurableSet_Ioc, setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ B * (2 / |s|) := by
            refine mul_le_mul_of_nonneg_left ?_ hB_nn
            dsimp only [Measure.real]
            have hvol_le : volume.restrict (Ioc (0 : ℝ) (1 / 2 : ℝ)) (Ioc (0 : ℝ) (2 / |s|)) ≤
                ENNReal.ofReal (2 / |s|) :=
              le_trans (Measure.restrict_apply_le _ _) (by rw [Real.volume_Ioc, sub_zero])
            exact ENNReal.toReal_le_of_le_ofReal (by positivity) hvol_le
        _ = (2 / |s|) * B := mul_comm _ _
    have hs_cmp : |s| ^ (-1 - α) ≤ (2 : ℝ) ^ (1 + α) * (1 + |s|) ^ (-1 - α) := by
      have h1s : 1 + |s| ≤ 2 * |s| := by linarith
      have hle := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < 1 + |s|) h1s (by linarith : -1 - α ≤ 0)
      rw [Real.mul_rpow (by norm_num) (le_of_lt hs_pos)] at hle
      have hmul := mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (1 + α))
      have hcancel : (2 : ℝ) ^ (1 + α) * ((2 : ℝ) ^ (-1 - α) * |s| ^ (-1 - α)) = |s| ^ (-1 - α) := by
        rw [← mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
          show (1 + α) + (-1 - α) = 0 by ring, Real.rpow_zero, one_mul]
      rwa [hcancel] at hmul
    have hs_mul : (2 / |s|) * |s| ^ (-α) = 2 * |s| ^ (-1 - α) := by
      rw [div_eq_mul_inv, mul_assoc, ← Real.rpow_neg_one, ← Real.rpow_add hs_pos]
      congr 2
    have hC0_le : 2 * C_n0 * (2 : ℝ) ^ (1 + α) ≤ C_near := by simp only [C_near]; linarith
    calc ‖∫ u in Ioc (0 : ℝ) (1 / 2 : ℝ),
            ((zetaBump (|s| * u) * bumpReal (1 - u) * (2 - u) ^ α * u ^ α *
              ((logFunc 1 u) ^ (-b) - Ls ^ (-b)) : ℝ) : ℂ) * ePhase ((-s) * u)‖
        ≤ (2 / |s|) * B := hnorm_le
      _ = ((2 / |s|) * |s| ^ (-α)) * (C_n0 * Ls ^ (-b - 1)) := by simp only [B]; ring
      _ = 2 * |s| ^ (-1 - α) * (C_n0 * Ls ^ (-b - 1)) := by rw [hs_mul]
      _ ≤ 2 * ((2 : ℝ) ^ (1 + α) * (1 + |s|) ^ (-1 - α)) * (C_n0 * Ls ^ (-b - 1)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs_cmp (by norm_num))
            (mul_nonneg (by positivity) (Real.rpow_nonneg (le_of_lt hLs_pos) _))
      _ = (2 * C_n0 * (2 : ℝ) ^ (1 + α)) * ((1 + |s|) ^ (-1 - α) * Ls ^ (-b - 1)) := by ring
      _ ≤ C_near * ((1 + |s|) ^ (-1 - α) * Ls ^ (-b - 1)) :=
          mul_le_mul_of_nonneg_right hC0_le
            (mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg (le_of_lt hLs_pos) _))
      _ = C_near * (1 + |s|) ^ (-1 - α) * Ls ^ (-b - 1) := by ring
  exact hnear

private lemma kappa1D_lower_log_diff_far_der_bound
    {d : ℕ} (hd : 3 ≤ d) {p : ℝ} (hp1 : 1 < p) (hpc : p < pCrit d) (b : ℝ) (M : ℕ) :
    ∃ C_der : ℝ, 0 < C_der ∧ ∀ s : ℝ, 100 ≤ |s| → ∀ u ∈ Icc (1 / |s|) (1 / 2 : ℝ),
      |iteratedDeriv M (hLogDiffFar d p b s) u| ≤
        C_der * |s| ^ (1 / 2 : ℝ) * u ^ (alphaBR d p + 1 / 2 - (M : ℝ)) *
          max ((logFunc 1 u) ^ (-b - 1)) ((Real.log (Real.exp 1 + |s|)) ^ (-b - 1)) := by
  set α := alphaBR d p
  have hα : 0 < α := alphaBR_pos hd hp1 hpc
  obtain ⟨C1, hC1, hbd1⟩ := iteratedDeriv_zetaBump_scale_le_bound M
  obtain ⟨B2, hB2, hbd2⟩ := iteratedDeriv_bumpReal_le_bound M
  obtain ⟨C3, hC3, hbd3⟩ := iteratedDeriv_sub_rpow_Iio_le_bound M α
  obtain ⟨C4, hC4, hbd4⟩ := iteratedDeriv_rpow_Ioi_le_bound M α
  obtain ⟨C5, hC5, hbd5⟩ := iteratedDeriv_logFunc_rpow_succ_le_bound M (-b)
  set A2 : ℝ := B2 * (3 / 2 : ℝ) ^ M
  set A3 : ℝ := C3 * max ((3 / 2 : ℝ) ^ (α - (M : ℝ))) ((2 : ℝ) ^ α) * (3 / 2 : ℝ) ^ M
  set A5 : ℝ := max (5 * |b|) C5 + 1
  have hA2_pos : 0 < A2 := by positivity
  have hA3_pos : 0 < A3 := by
    have hm : 0 < max ((3 / 2 : ℝ) ^ (α - (M : ℝ))) ((2 : ℝ) ^ α) :=
      lt_of_lt_of_le (Real.rpow_pos_of_pos (by norm_num) _) (le_max_right _ _)
    positivity
  have hA5_pos : 0 < A5 := by dsimp only [A5]; linarith [le_max_right (5 * |b|) C5]
  set C_der : ℝ := (2 : ℝ) ^ (4 * M) * C1 * A2 * A3 * C4 * A5
  have hCder_pos : 0 < C_der := by positivity
  refine ⟨C_der, hCder_pos, fun s hs => ?_⟩
  have hs_pos : 0 < |s| := by linarith
  set Ls : ℝ := Real.log (Real.exp 1 + |s|)
  have hLs_ge1 : 1 ≤ Ls := log_exp_add_ge_one (abs_nonneg s)
  have hLs_pos : 0 < Ls := by linarith
  have hfar_der : ∀ u ∈ Icc (1 / |s|) (1 / 2 : ℝ),
      |iteratedDeriv M (hLogDiffFar d p b s) u| ≤
        C_der * |s| ^ (1 / 2 : ℝ) * u ^ (α + 1 / 2 - (M : ℝ)) *
          max ((logFunc 1 u) ^ (-b - 1)) (Ls ^ (-b - 1)) := by
      intro u hu
      have hu_pos : 0 < u := lt_of_lt_of_le (div_pos one_pos hs_pos) hu.1
      have hu_Ioo : u ∈ Ioo (0 : ℝ) 1 := ⟨hu_pos, by linarith [hu.2]⟩
      have hsu_ge1 : 1 ≤ |s| * u := by
        have := mul_le_mul_of_nonneg_left hu.1 (le_of_lt hs_pos)
        rwa [mul_one_div_cancel (ne_of_gt hs_pos)] at this
      have hsu_pos : 0 < |s| * u := by linarith
      have h1_u : ∀ i ≤ M, (1 : ℝ) ≤ (3 / 2 : ℝ) ^ M * u ^ (-(i : ℝ)) := by
        intro i hi
        have hpow : u ^ (i : ℝ) ≤ (3 / 2 : ℝ) ^ M := by
          rw [Real.rpow_natCast]
          calc u ^ i ≤ (3 / 2 : ℝ) ^ i := pow_le_pow_left₀ (le_of_lt hu_pos) (by linarith [hu.2]) i
            _ ≤ (3 / 2 : ℝ) ^ M := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3 / 2) hi
        have hmul := mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg (le_of_lt hu_pos) (-(i : ℝ)))
        rw [← Real.rpow_add hu_pos, add_neg_cancel, Real.rpow_zero] at hmul
        exact hmul
      set f1 : ℝ → ℝ := fun v => 1 - zetaBump (|s| * v)
      set f2 : ℝ → ℝ := fun v => bumpReal (1 - v)
      set f3 : ℝ → ℝ := fun v => (2 - v) ^ α
      set f4 : ℝ → ℝ := fun v => v ^ α
      set f5 : ℝ → ℝ := fun v => (logFunc 1 v) ^ (-b) - Ls ^ (-b)
      have hcd1 : ContDiffOn ℝ (∞ : WithTop ℕ∞) f1 (Ioo (0 : ℝ) 1) :=
        (contDiff_const.sub (zetaBump.contDiff.comp (contDiff_const.mul contDiff_id))).contDiffOn
      have hcd2 : ContDiffOn ℝ (∞ : WithTop ℕ∞) f2 (Ioo (0 : ℝ) 1) :=
        (bumpReal.contDiff.comp (contDiff_const.sub contDiff_id)).contDiffOn
      have hcd3 : ContDiffOn ℝ (∞ : WithTop ℕ∞) f3 (Ioo (0 : ℝ) 1) :=
        contDiffOn_rpow_pos (contDiffOn_const.sub contDiffOn_id) fun v hv => by linarith [hv.2]
      have hcd4 : ContDiffOn ℝ (∞ : WithTop ℕ∞) f4 (Ioo (0 : ℝ) 1) :=
        contDiffOn_rpow_pos contDiffOn_id fun _ hv => hv.1
      have hcd5 : ContDiffOn ℝ (∞ : WithTop ℕ∞) f5 (Ioo (0 : ℝ) 1) :=
        (contDiffOn_rpow_pos (by simpa using contDiffOn_logFunc one_pos) fun v hv =>
          lt_of_lt_of_le one_pos (logFunc_ge_one_on_Ioo one_pos (by simpa using hv))).sub contDiffOn_const
      have heq_far : hLogDiffFar d p b s =ᶠ[nhds u] fun v => (((f1 v * f2 v) * f3 v) * f4 v) * f5 v := by
        filter_upwards [isOpen_Ioo.mem_nhds hu_Ioo] with v hv
        unfold hLogDiffFar; rw [if_pos hv]
      rw [eventuallyEq_iteratedDeriv M heq_far]
      have hf1 : ∀ i ≤ M, |iteratedDeriv i f1 u| ≤ C1 * u ^ ((0 : ℝ) - (i : ℝ)) := by
        intro i hi; rw [zero_sub]; exact hbd1 i hi s (by linarith) u hu_pos
      have hf2 : ∀ i ≤ M, |iteratedDeriv i f2 u| ≤ A2 * u ^ ((0 : ℝ) - (i : ℝ)) := by
        intro i hi
        rw [zero_sub]
        have hcomp := iteratedDeriv_comp_sub_left 1 i bumpReal.contDiff u
        rw [show f2 = fun y => bumpReal (1 - y) from rfl, hcomp, smul_eq_mul, abs_mul,
          abs_pow, abs_neg, abs_one, one_pow, one_mul]
        calc |iteratedDeriv i bumpReal (1 - u)|
            ≤ B2 := hbd2 i hi (1 - u)
          _ = B2 * 1 := (mul_one _).symm
          _ ≤ B2 * ((3 / 2 : ℝ) ^ M * u ^ (-(i : ℝ))) := mul_le_mul_of_nonneg_left (h1_u i hi) (le_of_lt hB2)
          _ = A2 * u ^ (-(i : ℝ)) := by simp only [A2]; ring
      have hf3 : ∀ i ≤ M, |iteratedDeriv i f3 u| ≤ A3 * u ^ ((0 : ℝ) - (i : ℝ)) := by
        intro i hi
        rw [zero_sub]
        have h2u_lo : (3 / 2 : ℝ) ≤ 2 - u := by linarith [hu.2]
        have h2u_hi : 2 - u ≤ 2 := by linarith [hu_pos]
        have h2u_rpow : (2 - u) ^ (α - (i : ℝ)) ≤ max ((3 / 2 : ℝ) ^ (α - (M : ℝ))) ((2 : ℝ) ^ α) := by
          refine le_trans ?_ (le_max_right _ _)
          calc (2 - u) ^ (α - (i : ℝ))
              ≤ (2 - u) ^ α := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) i])
            _ ≤ (2 : ℝ) ^ α := Real.rpow_le_rpow (by linarith) h2u_hi (le_of_lt hα)
        have hb3 := hbd3 i hi 2 u (by linarith [hu.2])
        have hmax_nn : 0 ≤ max ((3 / 2 : ℝ) ^ (α - (M : ℝ))) ((2 : ℝ) ^ α) :=
          le_trans (Real.rpow_nonneg (by norm_num) _) (le_max_right _ _)
        calc |iteratedDeriv i f3 u|
            ≤ C3 * (2 - u) ^ (α - (i : ℝ)) := hb3
          _ ≤ C3 * max ((3 / 2 : ℝ) ^ (α - (M : ℝ))) ((2 : ℝ) ^ α) :=
              mul_le_mul_of_nonneg_left h2u_rpow (le_of_lt hC3)
          _ = (C3 * max ((3 / 2 : ℝ) ^ (α - (M : ℝ))) ((2 : ℝ) ^ α)) * 1 := (mul_one _).symm
          _ ≤ (C3 * max ((3 / 2 : ℝ) ^ (α - (M : ℝ))) ((2 : ℝ) ^ α)) * ((3 / 2 : ℝ) ^ M * u ^ (-(i : ℝ))) :=
              mul_le_mul_of_nonneg_left (h1_u i hi) (mul_nonneg (le_of_lt hC3) hmax_nn)
          _ = A3 * u ^ (-(i : ℝ)) := by simp only [A3]; ring
      have hf4 : ∀ i ≤ M, |iteratedDeriv i f4 u| ≤ C4 * u ^ (α - (i : ℝ)) :=
        fun i hi => hbd4 i hi u hu_pos
      have hlog1 : 1 ≤ logFunc 1 u := logFunc_ge_one_on_Ioo one_pos (by simpa using hu_Ioo)
      have hsqrt_ge1 : (1 : ℝ) ≤ (|s| * u) ^ (1 / 2 : ℝ) := Real.one_le_rpow hsu_ge1 (by norm_num)
      have hmax_nn : 0 ≤ max ((logFunc 1 u) ^ (-b - 1)) (Ls ^ (-b - 1)) :=
        le_trans (Real.rpow_nonneg (le_of_lt hLs_pos) _) (le_max_right _ _)
      have hf5 : ∀ i ≤ M, |iteratedDeriv i f5 u| ≤
          (A5 * (|s| * u) ^ (1 / 2 : ℝ) * max ((logFunc 1 u) ^ (-b - 1)) (Ls ^ (-b - 1))) *
            u ^ ((0 : ℝ) - (i : ℝ)) := by
        intro i hi
        cases i with
        | zero =>
          rw [iteratedDeriv_zero, Nat.cast_zero, sub_zero, Real.rpow_zero, mul_one]
          have hlog_su_le : |Real.log (|s| * u)| ≤ 2 * (|s| * u) ^ (1 / 2 : ℝ) := by
            rw [abs_of_nonneg (Real.log_nonneg hsu_ge1)]
            have h1 : Real.log ((|s| * u) ^ (1 / 2 : ℝ)) ≤ (|s| * u) ^ (1 / 2 : ℝ) := by
              linarith [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hsu_pos (1 / 2 : ℝ))]
            rw [Real.log_rpow hsu_pos] at h1
            linarith
          have h3_le : 3 + |Real.log (|s| * u)| ≤ 5 * (|s| * u) ^ (1 / 2 : ℝ) := by linarith
          have hmvt := abs_rpow_sub_rpow_le (-b) hlog1 hLs_ge1
          rw [abs_neg] at hmvt
          have h5b : 5 * |b| ≤ A5 := by
            simp only [A5]; linarith [le_max_left (5 * |b|) C5]
          calc |f5 u| ≤ |b| * max ((logFunc 1 u) ^ (-b - 1)) (Ls ^ (-b - 1)) * |logFunc 1 u - Ls| := hmvt
            _ ≤ |b| * max ((logFunc 1 u) ^ (-b - 1)) (Ls ^ (-b - 1)) * (5 * (|s| * u) ^ (1 / 2 : ℝ)) :=
                mul_le_mul_of_nonneg_left (le_trans (abs_logFunc_one_sub_log_le hs hu_pos hu.2) h3_le)
                  (mul_nonneg (abs_nonneg b) hmax_nn)
            _ = (5 * |b|) * ((|s| * u) ^ (1 / 2 : ℝ) * max ((logFunc 1 u) ^ (-b - 1)) (Ls ^ (-b - 1))) := by ring
            _ ≤ A5 * ((|s| * u) ^ (1 / 2 : ℝ) * max ((logFunc 1 u) ^ (-b - 1)) (Ls ^ (-b - 1))) :=
                mul_le_mul_of_nonneg_right h5b (mul_nonneg (by positivity) hmax_nn)
            _ = _ := by ring
        | succ k =>
          have hk : k ≤ M := le_trans (Nat.le_succ k) hi
          have hd_sub : deriv f5 =ᶠ[nhds u] deriv (fun v => (logFunc 1 v) ^ (-b)) := by
            filter_upwards [isOpen_Ioo.mem_nhds hu_Ioo] with v hv
            have hcd_lp : ContDiffOn ℝ (∞ : WithTop ℕ∞) (fun w => (logFunc 1 w) ^ (-b)) (Ioo (0 : ℝ) 1) :=
              contDiffOn_rpow_pos (by simpa using contDiffOn_logFunc one_pos) fun w hw =>
                lt_of_lt_of_le one_pos (logFunc_ge_one_on_Ioo one_pos (by simpa using hw))
            have hdf := (hcd_lp.contDiffAt (isOpen_Ioo.mem_nhds hv)).differentiableAt (by simp)
            exact (hdf.hasDerivAt.sub_const (Ls ^ (-b))).deriv
          rw [iteratedDeriv_succ', eventuallyEq_iteratedDeriv k hd_sub, ← iteratedDeriv_succ', zero_sub]
          have h1 := hbd5 k hk 1 ⟨by norm_num, by norm_num⟩ u ⟨hu_pos, by linarith [hu.2]⟩
          have hC5_le : C5 ≤ A5 := by simp only [A5]; linarith [le_max_right (5 * |b|) C5]
          have hmax_le : (logFunc 1 u) ^ (-b - 1) ≤ max ((logFunc 1 u) ^ (-b - 1)) (Ls ^ (-b - 1)) :=
            le_max_left _ _
          have hC5_sqrt : C5 ≤ A5 * (|s| * u) ^ (1 / 2 : ℝ) := by nlinarith
          calc |iteratedDeriv (k + 1) (fun v => (logFunc 1 v) ^ (-b)) u|
              ≤ C5 * u ^ (-((k + 1 : ℕ) : ℝ)) * (logFunc 1 u) ^ (-b - 1) := h1
            _ ≤ (A5 * (|s| * u) ^ (1 / 2 : ℝ)) * u ^ (-((k + 1 : ℕ) : ℝ)) *
                  max ((logFunc 1 u) ^ (-b - 1)) (Ls ^ (-b - 1)) :=
                mul_le_mul (mul_le_mul_of_nonneg_right hC5_sqrt (Real.rpow_nonneg (le_of_lt hu_pos) _))
                  hmax_le (Real.rpow_nonneg (by linarith) _) (mul_nonneg (by positivity) (Real.rpow_nonneg (le_of_lt hu_pos) _))
            _ = _ := by ring
      -- Combine f1..f5 via 4 applications of iteratedDeriv_mul_bound_of_rpow
      have h12 : ∀ j ≤ M, |iteratedDeriv j (fun v => f1 v * f2 v) u| ≤
          ((2 : ℝ) ^ M * C1 * A2) * u ^ ((0 : ℝ) - (j : ℝ)) := by
        intro j hj
        have hb := iteratedDeriv_mul_bound_of_rpow isOpen_Ioo hcd1 hcd2 hu_Ioo hu_pos
          (le_of_lt hC1) (le_of_lt hA2_pos) (fun i hi => hf1 i (le_trans hi hj))
          (fun i hi => hf2 i (le_trans hi hj))
        rw [add_zero] at hb
        have h2le : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ M := pow_le_pow_right₀ (by norm_num) hj
        exact le_trans hb (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2le (le_of_lt hC1)) (le_of_lt hA2_pos))
          (Real.rpow_nonneg (le_of_lt hu_pos) _))
      have h123 : ∀ j ≤ M, |iteratedDeriv j (fun v => (f1 v * f2 v) * f3 v) u| ≤
          ((2 : ℝ) ^ (2 * M) * C1 * A2 * A3) * u ^ ((0 : ℝ) - (j : ℝ)) := by
        intro j hj
        have hb := iteratedDeriv_mul_bound_of_rpow isOpen_Ioo (hcd1.mul hcd2) hcd3 hu_Ioo hu_pos
          (by positivity) (le_of_lt hA3_pos) (fun i hi => h12 i (le_trans hi hj))
          (fun i hi => hf3 i (le_trans hi hj))
        rw [add_zero] at hb
        have h2le : (2 : ℝ) ^ j * (2 : ℝ) ^ M ≤ (2 : ℝ) ^ (2 * M) := by
          rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega)
        calc |iteratedDeriv j (fun v => (f1 v * f2 v) * f3 v) u|
            ≤ ((2 : ℝ) ^ j * ((2 : ℝ) ^ M * C1 * A2) * A3) * u ^ ((0 : ℝ) - (j : ℝ)) := hb
          _ = ((2 : ℝ) ^ j * (2 : ℝ) ^ M) * (C1 * A2 * A3 * u ^ ((0 : ℝ) - (j : ℝ))) := by ring
          _ ≤ (2 : ℝ) ^ (2 * M) * (C1 * A2 * A3 * u ^ ((0 : ℝ) - (j : ℝ))) :=
              mul_le_mul_of_nonneg_right h2le (by positivity)
          _ = ((2 : ℝ) ^ (2 * M) * C1 * A2 * A3) * u ^ ((0 : ℝ) - (j : ℝ)) := by ring
      have h1234 : ∀ j ≤ M, |iteratedDeriv j (fun v => ((f1 v * f2 v) * f3 v) * f4 v) u| ≤
          ((2 : ℝ) ^ (3 * M) * C1 * A2 * A3 * C4) * u ^ (α - (j : ℝ)) := by
        intro j hj
        have hb := iteratedDeriv_mul_bound_of_rpow isOpen_Ioo ((hcd1.mul hcd2).mul hcd3) hcd4 hu_Ioo hu_pos
          (by positivity) (le_of_lt hC4) (fun i hi => h123 i (le_trans hi hj))
          (fun i hi => hf4 i (le_trans hi hj))
        rw [zero_add] at hb
        have h2le : (2 : ℝ) ^ j * (2 : ℝ) ^ (2 * M) ≤ (2 : ℝ) ^ (3 * M) := by
          rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega)
        calc |iteratedDeriv j (fun v => ((f1 v * f2 v) * f3 v) * f4 v) u|
            ≤ ((2 : ℝ) ^ j * ((2 : ℝ) ^ (2 * M) * C1 * A2 * A3) * C4) * u ^ (α - (j : ℝ)) := hb
          _ = ((2 : ℝ) ^ j * (2 : ℝ) ^ (2 * M)) * (C1 * A2 * A3 * C4 * u ^ (α - (j : ℝ))) := by ring
          _ ≤ (2 : ℝ) ^ (3 * M) * (C1 * A2 * A3 * C4 * u ^ (α - (j : ℝ))) :=
              mul_le_mul_of_nonneg_right h2le (by positivity)
          _ = ((2 : ℝ) ^ (3 * M) * C1 * A2 * A3 * C4) * u ^ (α - (j : ℝ)) := by ring
      have h12345 := iteratedDeriv_mul_bound_of_rpow isOpen_Ioo
        (((hcd1.mul hcd2).mul hcd3).mul hcd4) hcd5 hu_Ioo hu_pos
        (by positivity) (mul_nonneg (mul_nonneg (le_of_lt hA5_pos) (by positivity)) hmax_nn)
        h1234 hf5
      rw [add_zero] at h12345
      have hpow4 : (2 : ℝ) ^ M * (2 : ℝ) ^ (3 * M) = (2 : ℝ) ^ (4 * M) := by
        rw [← pow_add]; congr 1; omega
      have hsu_split : (|s| * u) ^ (1 / 2 : ℝ) * u ^ (α - (M : ℝ)) =
          |s| ^ (1 / 2 : ℝ) * u ^ (α + 1 / 2 - (M : ℝ)) := by
        rw [Real.mul_rpow (le_of_lt hs_pos) (le_of_lt hu_pos), mul_assoc, ← Real.rpow_add hu_pos]
        congr 2; ring
      calc |iteratedDeriv M (fun v => (((f1 v * f2 v) * f3 v) * f4 v) * f5 v) u|
          ≤ ((2 : ℝ) ^ M * ((2 : ℝ) ^ (3 * M) * C1 * A2 * A3 * C4) *
              (A5 * (|s| * u) ^ (1 / 2 : ℝ) * max ((logFunc 1 u) ^ (-b - 1)) (Ls ^ (-b - 1)))) *
              u ^ (α - (M : ℝ)) := h12345
        _ = ((2 : ℝ) ^ M * (2 : ℝ) ^ (3 * M)) * C1 * A2 * A3 * C4 * A5 *
              ((|s| * u) ^ (1 / 2 : ℝ) * u ^ (α - (M : ℝ))) *
              max ((logFunc 1 u) ^ (-b - 1)) (Ls ^ (-b - 1)) := by ring
        _ = C_der * |s| ^ (1 / 2 : ℝ) * u ^ (α + 1 / 2 - (M : ℝ)) *
              max ((logFunc 1 u) ^ (-b - 1)) (Ls ^ (-b - 1)) := by
            rw [hpow4, hsu_split]; simp only [C_der]; ring
  exact hfar_der

private lemma kappa1D_lower_log_diff_far_bound
    {d : ℕ} (hd : 3 ≤ d) {p : ℝ} (hp1 : 1 < p) (hpc : p < pCrit d) (b : ℝ) :
    ∃ C_far : ℝ, 0 < C_far ∧ ∀ s : ℝ, 100 ≤ |s| →
      ‖∫ u in Ioc (0 : ℝ) (1 / 2 : ℝ),
        (((1 - zetaBump (|s| * u)) * bumpReal (1 - u) * (2 - u) ^ alphaBR d p * u ^ alphaBR d p *
          ((logFunc 1 u) ^ (-b) - (Real.log (Real.exp 1 + |s|)) ^ (-b)) : ℝ) : ℂ) *
          ePhase ((-s) * u)‖ ≤
        C_far * (1 + |s|) ^ (-1 - alphaBR d p) * (Real.log (Real.exp 1 + |s|)) ^ (-b - 1) := by
  set α := alphaBR d p
  have hα : 0 < α := alphaBR_pos hd hp1 hpc
  set M : ℕ := Nat.ceil (α + 2 * max (b + 1) 0) + 5
  have hM_ge : α + 2 * max (b + 1) 0 + 5 ≤ (M : ℝ) := by
    have : α + 2 * max (b + 1) 0 ≤ (Nat.ceil (α + 2 * max (b + 1) 0) : ℝ) := Nat.le_ceil _
    simp only [M, Nat.cast_add, Nat.cast_ofNat]; linarith
  have hαM_lt : α + 1 / 2 - (M : ℝ) < -1 := by linarith [le_max_right (b + 1) 0]
  have hMα_pos : 0 < (M : ℝ) - α - 3 / 2 := by linarith
  obtain ⟨C_der, hCder_pos, hfar_der_all⟩ := kappa1D_lower_log_diff_far_der_bound hd hp1 hpc b M
  set C_log : ℝ := max (max ((4 : ℝ) ^ (b + 1)) 1) (max ((2 : ℝ) ^ (-b - 1)) 1)
  have hClog_pos : 0 < C_log :=
    lt_of_lt_of_le (lt_of_lt_of_le one_pos (le_max_right _ _)) (le_max_left _ _)
  set C_part1 : ℝ := ((2 * Real.pi) ^ M)⁻¹ * (C_der * C_log / ((M : ℝ) - α - 3 / 2)) * (2 : ℝ) ^ (1 + α)
  set C_part2 : ℝ := ((2 * Real.pi) ^ M)⁻¹ * (C_der / ((M : ℝ) - α - 3 / 2)) *
    (2 : ℝ) ^ (1 + α + max (b + 1) 0) * (4 : ℝ) ^ (max (b + 1) 0)
  have hCpart2_pos : 0 < C_part2 := by dsimp only [C_part2]; positivity
  set C_far : ℝ := C_part1 + C_part2
  have hCfar_pos : 0 < C_far := by positivity
  refine ⟨C_far, hCfar_pos, fun s hs => ?_⟩
  have hs_pos : 0 < |s| := by linarith
  have hs_ne : -s ≠ 0 := by
    intro h
    have : s = 0 := by linarith
    rw [this, abs_zero] at hs
    linarith
  set Ls : ℝ := Real.log (Real.exp 1 + |s|)
  have hLs_ge1 : 1 ≤ Ls := log_exp_add_ge_one (abs_nonneg s)
  have hLs_pos : 0 < Ls := by linarith
  have hshort : 1 / |s| < 1 / 2 := by rw [div_lt_iff₀ hs_pos]; linarith
  have hfar_der : ∀ u ∈ Icc (1 / |s|) (1 / 2 : ℝ),
      |iteratedDeriv M (hLogDiffFar d p b s) u| ≤
        C_der * |s| ^ (1 / 2 : ℝ) * u ^ (α + 1 / 2 - (M : ℝ)) *
          max ((logFunc 1 u) ^ (-b - 1)) (Ls ^ (-b - 1)) := hfar_der_all s hs
  have hgoal : ‖∫ u in Ioc (0 : ℝ) (1 / 2 : ℝ),
      (((1 - zetaBump (|s| * u)) * bumpReal (1 - u) * (2 - u) ^ α * u ^ α *
        ((logFunc 1 u) ^ (-b) - Ls ^ (-b)) : ℝ) : ℂ) * ePhase ((-s) * u)‖ ≤
      C_far * (1 + |s|) ^ (-1 - α) * Ls ^ (-b - 1) := by
    have hint_eq : ∫ u in Ioc (0 : ℝ) (1 / 2 : ℝ),
        (((1 - zetaBump (|s| * u)) * bumpReal (1 - u) * (2 - u) ^ α * u ^ α *
          ((logFunc 1 u) ^ (-b) - Ls ^ (-b)) : ℝ) : ℂ) * ePhase ((-s) * u) =
        ∫ u in (0 : ℝ)..1, ((hLogDiffFar d p b s u : ℝ) : ℂ) * ePhase ((-s) * u) := by
      rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
        ← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
      congr 1; ext u
      by_cases hu : u ∈ Ioc (0 : ℝ) (1 / 2 : ℝ)
      · have hu1 : u ∈ Ioc (0 : ℝ) 1 := ⟨hu.1, by linarith [hu.2]⟩
        have huI : u ∈ Ioo (0 : ℝ) 1 := ⟨hu.1, by linarith [hu.2]⟩
        rw [Set.indicator_of_mem hu, Set.indicator_of_mem hu1]
        unfold hLogDiffFar; rw [if_pos huI]
      · rw [Set.indicator_of_notMem hu]
        by_cases hu1 : u ∈ Ioc (0 : ℝ) 1
        · rw [Set.indicator_of_mem hu1]
          have hgt : 1 / 2 < u := by by_contra hle; push_neg at hle; exact hu ⟨hu1.1, hle⟩
          rw [hLogDiffFar_eq_zero_of_gt_half hgt]; simp
        · rw [Set.indicator_of_notMem hu1]
    rw [hint_eq]
    set gC : ℝ → ℂ := fun u => (hLogDiffFar d p b s u : ℂ)
    have hgR_cd : ContDiff ℝ (∞ : WithTop ℕ∞) (hLogDiffFar d p b s) := contDiff_hLogDiffFar d p b hs
    have hgC_cd : ContDiff ℝ (∞ : WithTop ℕ∞) gC := Complex.ofRealCLM.contDiff.comp hgR_cd
    have hvan : ∀ k < M, iteratedDeriv k gC 0 = 0 ∧ iteratedDeriv k gC 1 = 0 := by
      intro k _
      constructor
      · refine iteratedDeriv_zero_of_eventuallyEq_zero ?_ k
        filter_upwards [isOpen_Iio.mem_nhds (div_pos one_pos hs_pos : (0 : ℝ) ∈ Iio (1 / |s|))] with u hu
        simp [gC, hLogDiffFar_eq_zero_of_lt_inv hs_pos hu]
      · refine iteratedDeriv_zero_of_eventuallyEq_zero ?_ k
        filter_upwards [isOpen_Ioi.mem_nhds (by change (1 / 2 : ℝ) < 1; norm_num : (1 : ℝ) ∈ Ioi (1 / 2 : ℝ))] with u hu
        simp [gC, hLogDiffFar_eq_zero_of_gt_half hu]
    have hibp := norm_integral_ePhase_ibp_le (by norm_num : (0 : ℝ) ≤ 1) hs_ne M hgC_cd hvan
    rw [abs_neg] at hibp
    have hnorm_der : ∀ u : ℝ, ‖iteratedDeriv M gC u‖ = |iteratedDeriv M (hLogDiffFar d p b s) u| := by
      intro u
      rw [show gC = fun y => (hLogDiffFar d p b s y : ℂ) from rfl,
        iteratedDeriv_ofReal_on isOpen_univ M hgR_cd.contDiffOn u (mem_univ u),
        Complex.norm_real, Real.norm_eq_abs]
    have hred : ∫ u in (0 : ℝ)..1, ‖iteratedDeriv M gC u‖ =
        ∫ u in (1 / |s|)..(1 / 2 : ℝ), |iteratedDeriv M (hLogDiffFar d p b s) u| := by
      simp_rw [hnorm_der]
      rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
        intervalIntegral.integral_of_le (le_of_lt hshort),
        ← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
      refine integral_congr_ae ?_
      have hne : ∀ᵐ u ∂volume, u ≠ 1 / |s| := by rw [ae_iff]; simp
      filter_upwards [hne] with u hu_ne
      by_cases hu : u ∈ Ioc (1 / |s|) (1 / 2 : ℝ)
      · rw [Set.indicator_of_mem (⟨lt_trans (div_pos one_pos hs_pos) hu.1, by linarith [hu.2]⟩ : u ∈ Ioc (0 : ℝ) 1),
          Set.indicator_of_mem hu]
      · rw [Set.indicator_of_notMem hu]
        by_cases hu1 : u ∈ Ioc (0 : ℝ) 1
        · rw [Set.indicator_of_mem hu1]
          by_cases hlt : u < 1 / |s|
          · have h0 : iteratedDeriv M (hLogDiffFar d p b s) u = 0 := by
              refine iteratedDeriv_zero_of_eventuallyEq_zero ?_ M
              filter_upwards [isOpen_Iio.mem_nhds hlt] with v hv
              exact hLogDiffFar_eq_zero_of_lt_inv hs_pos hv
            rw [h0, abs_zero]
          · push_neg at hlt
            have hgt : 1 / 2 < u := by
              have hlt' : 1 / |s| < u := lt_of_le_of_ne hlt hu_ne.symm
              by_contra hle; push_neg at hle; exact hu ⟨hlt', hle⟩
            have h0 : iteratedDeriv M (hLogDiffFar d p b s) u = 0 := by
              refine iteratedDeriv_zero_of_eventuallyEq_zero ?_ M
              filter_upwards [isOpen_Ioi.mem_nhds hgt] with v hv
              exact hLogDiffFar_eq_zero_of_gt_half hv
            rw [h0, abs_zero]
        · rw [Set.indicator_of_notMem hu1]
    have hcont_der : Continuous (fun u => |iteratedDeriv M (hLogDiffFar d p b s) u|) :=
      (contDiff_infty_iteratedDeriv M hgR_cd).continuous.abs
    have hs_cmp : |s| ^ (-1 - α) ≤ (2 : ℝ) ^ (1 + α) * (1 + |s|) ^ (-1 - α) := by
      have h1s : 1 + |s| ≤ 2 * |s| := by linarith
      have hle := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < 1 + |s|) h1s (by linarith : -1 - α ≤ 0)
      rw [Real.mul_rpow (by norm_num) (le_of_lt hs_pos)] at hle
      have hmul := mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (1 + α))
      have hcancel : (2 : ℝ) ^ (1 + α) * ((2 : ℝ) ^ (-1 - α) * |s| ^ (-1 - α)) = |s| ^ (-1 - α) := by
        rw [← mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
          show (1 + α) + (-1 - α) = 0 by ring, Real.rpow_zero, one_mul]
      rwa [hcancel] at hmul
    have h_inv_pow : (|s| ^ M)⁻¹ * |s| ^ (1 / 2 : ℝ) * (1 / |s|) ^ (α + 1 / 2 - (M : ℝ) + 1) =
        |s| ^ (-1 - α) := by
      rw [one_div |s|, Real.inv_rpow (le_of_lt hs_pos), ← Real.rpow_neg (le_of_lt hs_pos),
        ← Real.rpow_natCast |s| M, ← Real.rpow_neg (le_of_lt hs_pos),
        ← Real.rpow_add hs_pos, ← Real.rpow_add hs_pos]
      congr 1; ring
    have hder_int_bd :
        ((2 * Real.pi * |s|) ^ M)⁻¹ * ∫ u in (1 / |s|)..(1 / 2 : ℝ), |iteratedDeriv M (hLogDiffFar d p b s) u| ≤
          C_far * (1 + |s|) ^ (-1 - α) * Ls ^ (-b - 1) := by
      by_cases hb1 : 0 ≤ b + 1
      · set mid : ℝ := |s| ^ (-(1 / 2 : ℝ))
        have hmid_pos : 0 < mid := Real.rpow_pos_of_pos hs_pos _
        have hinv_le_mid : 1 / |s| ≤ mid := by
          rw [one_div |s|, ← Real.rpow_neg_one]
          exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        have hmid_le_half : mid ≤ 1 / 2 := by
          have h4_half : (4 : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / 2 := by
            have h4 : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
              rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num,
                ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
              norm_num
            rw [Real.rpow_neg (by norm_num), h4]; norm_num
          rw [← h4_half]
          exact Real.rpow_le_rpow_of_nonpos (by norm_num) (by linarith) (by norm_num)
        have hsplit : ∫ u in (1 / |s|)..(1 / 2 : ℝ), |iteratedDeriv M (hLogDiffFar d p b s) u| =
            (∫ u in (1 / |s|)..mid, |iteratedDeriv M (hLogDiffFar d p b s) u|) +
            (∫ u in mid..(1 / 2 : ℝ), |iteratedDeriv M (hLogDiffFar d p b s) u|) :=
          (intervalIntegral.integral_add_adjacent_intervals
            (hcont_der.intervalIntegrable _ _) (hcont_der.intervalIntegrable _ _)).symm
        have hpiece1 : ∫ u in (1 / |s|)..mid, |iteratedDeriv M (hLogDiffFar d p b s) u| ≤
            (C_der * C_log * |s| ^ (1 / 2 : ℝ) * Ls ^ (-b - 1)) *
              ((1 / |s|) ^ (α + 1 / 2 - (M : ℝ) + 1) / ((M : ℝ) - α - 3 / 2)) := by
          have hint_rhs : IntervalIntegrable
              (fun u : ℝ => (C_der * C_log * |s| ^ (1 / 2 : ℝ) * Ls ^ (-b - 1)) * u ^ (α + 1 / 2 - (M : ℝ)))
              volume (1 / |s|) mid := by
            refine ContinuousOn.intervalIntegrable ?_
            rw [uIcc_of_le hinv_le_mid]
            exact continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id fun u hu =>
              Or.inl (ne_of_gt (lt_of_lt_of_le (div_pos one_pos hs_pos) hu.1)))
          have hmono : ∫ u in (1 / |s|)..mid, |iteratedDeriv M (hLogDiffFar d p b s) u| ≤
              ∫ u in (1 / |s|)..mid,
                (C_der * C_log * |s| ^ (1 / 2 : ℝ) * Ls ^ (-b - 1)) * u ^ (α + 1 / 2 - (M : ℝ)) := by
            refine intervalIntegral.integral_mono_on hinv_le_mid (hcont_der.intervalIntegrable _ _) hint_rhs ?_
            intro u hu
            have hu_pos : 0 < u := lt_of_lt_of_le (div_pos one_pos hs_pos) hu.1
            have hu_le2 : u ≤ 1 / 2 := le_trans hu.2 hmid_le_half
            have hlog_lo : (1 / 4 : ℝ) * Ls ≤ logFunc 1 u :=
              mid_t_log_lower_of_le_sqrt_inv (t := 1) (by norm_num) (by norm_num) hs hu_pos hu.2 (by linarith)
            have hmax_le : max ((logFunc 1 u) ^ (-b - 1)) (Ls ^ (-b - 1)) ≤ C_log * Ls ^ (-b - 1) := by
              have h1 : (logFunc 1 u) ^ (-b - 1) ≤ C_log * Ls ^ (-b - 1) := by
                calc (logFunc 1 u) ^ (-b - 1)
                    ≤ ((1 / 4 : ℝ) * Ls) ^ (-b - 1) :=
                      Real.rpow_le_rpow_of_nonpos (mul_pos (by norm_num) hLs_pos) hlog_lo (by linarith)
                  _ = (4 : ℝ) ^ (b + 1) * Ls ^ (-b - 1) := by
                      rw [Real.mul_rpow (by norm_num) (le_of_lt hLs_pos),
                        show (1 / 4 : ℝ) = (4 : ℝ)⁻¹ by norm_num, Real.inv_rpow (by norm_num),
                        show (-b - 1 : ℝ) = -(b + 1) by ring, Real.rpow_neg (by norm_num), inv_inv]
                  _ ≤ C_log * Ls ^ (-b - 1) :=
                      mul_le_mul_of_nonneg_right (le_trans (le_max_left _ _) (le_max_left _ _))
                        (Real.rpow_nonneg (le_of_lt hLs_pos) _)
              have h2 : Ls ^ (-b - 1) ≤ C_log * Ls ^ (-b - 1) := by
                have hC1 : 1 ≤ C_log := le_trans (le_max_right _ _) (le_max_left _ _)
                nlinarith [Real.rpow_nonneg (le_of_lt hLs_pos) (-b - 1)]
              exact max_le h1 h2
            calc |iteratedDeriv M (hLogDiffFar d p b s) u|
                ≤ C_der * |s| ^ (1 / 2 : ℝ) * u ^ (α + 1 / 2 - (M : ℝ)) *
                    max ((logFunc 1 u) ^ (-b - 1)) (Ls ^ (-b - 1)) := hfar_der u ⟨hu.1, hu_le2⟩
              _ ≤ C_der * |s| ^ (1 / 2 : ℝ) * u ^ (α + 1 / 2 - (M : ℝ)) * (C_log * Ls ^ (-b - 1)) :=
                  mul_le_mul_of_nonneg_left hmax_le (by positivity)
              _ = _ := by ring
          calc ∫ u in (1 / |s|)..mid, |iteratedDeriv M (hLogDiffFar d p b s) u|
              ≤ ∫ u in (1 / |s|)..mid,
                  (C_der * C_log * |s| ^ (1 / 2 : ℝ) * Ls ^ (-b - 1)) * u ^ (α + 1 / 2 - (M : ℝ)) := hmono
            _ = (C_der * C_log * |s| ^ (1 / 2 : ℝ) * Ls ^ (-b - 1)) *
                  ∫ u in (1 / |s|)..mid, u ^ (α + 1 / 2 - (M : ℝ)) :=
                intervalIntegral.integral_const_mul _ _
            _ ≤ (C_der * C_log * |s| ^ (1 / 2 : ℝ) * Ls ^ (-b - 1)) *
                  ((1 / |s|) ^ (α + 1 / 2 - (M : ℝ) + 1) / ((M : ℝ) - α - 3 / 2)) := by
                have h1 := integral_rpow_le_of_lt_neg_one (div_pos one_pos hs_pos) hinv_le_mid hαM_lt
                rw [show -(α + 1 / 2 - (M : ℝ) + 1) = (M : ℝ) - α - 3 / 2 by ring] at h1
                exact mul_le_mul_of_nonneg_left h1 (by positivity)
        have hpiece2 : ∫ u in mid..(1 / 2 : ℝ), |iteratedDeriv M (hLogDiffFar d p b s) u| ≤
            (C_der * |s| ^ (1 / 2 : ℝ)) * (mid ^ (α + 1 / 2 - (M : ℝ) + 1) / ((M : ℝ) - α - 3 / 2)) := by
          have hint_rhs : IntervalIntegrable
              (fun u : ℝ => (C_der * |s| ^ (1 / 2 : ℝ)) * u ^ (α + 1 / 2 - (M : ℝ)))
              volume mid (1 / 2 : ℝ) := by
            refine ContinuousOn.intervalIntegrable ?_
            rw [uIcc_of_le hmid_le_half]
            exact continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id fun u hu =>
              Or.inl (ne_of_gt (lt_of_lt_of_le hmid_pos hu.1)))
          have hmono : ∫ u in mid..(1 / 2 : ℝ), |iteratedDeriv M (hLogDiffFar d p b s) u| ≤
              ∫ u in mid..(1 / 2 : ℝ), (C_der * |s| ^ (1 / 2 : ℝ)) * u ^ (α + 1 / 2 - (M : ℝ)) := by
            refine intervalIntegral.integral_mono_on hmid_le_half (hcont_der.intervalIntegrable _ _) hint_rhs ?_
            intro u hu
            have hu_pos : 0 < u := lt_of_lt_of_le hmid_pos hu.1
            have hlog1 : 1 ≤ logFunc 1 u := logFunc_ge_one_on_Ioo one_pos ⟨hu_pos, by linarith [hu.2]⟩
            have hmax1 : max ((logFunc 1 u) ^ (-b - 1)) (Ls ^ (-b - 1)) ≤ 1 :=
              max_le (Real.rpow_le_one_of_one_le_of_nonpos hlog1 (by linarith))
                (Real.rpow_le_one_of_one_le_of_nonpos hLs_ge1 (by linarith))
            have hnn : 0 ≤ C_der * |s| ^ (1 / 2 : ℝ) * u ^ (α + 1 / 2 - (M : ℝ)) := by positivity
            calc |iteratedDeriv M (hLogDiffFar d p b s) u|
                ≤ C_der * |s| ^ (1 / 2 : ℝ) * u ^ (α + 1 / 2 - (M : ℝ)) *
                    max ((logFunc 1 u) ^ (-b - 1)) (Ls ^ (-b - 1)) :=
                  hfar_der u ⟨le_trans hinv_le_mid hu.1, hu.2⟩
              _ ≤ C_der * |s| ^ (1 / 2 : ℝ) * u ^ (α + 1 / 2 - (M : ℝ)) * 1 :=
                  mul_le_mul_of_nonneg_left hmax1 hnn
              _ = (C_der * |s| ^ (1 / 2 : ℝ)) * u ^ (α + 1 / 2 - (M : ℝ)) := by ring
          calc ∫ u in mid..(1 / 2 : ℝ), |iteratedDeriv M (hLogDiffFar d p b s) u|
              ≤ ∫ u in mid..(1 / 2 : ℝ), (C_der * |s| ^ (1 / 2 : ℝ)) * u ^ (α + 1 / 2 - (M : ℝ)) := hmono
            _ = (C_der * |s| ^ (1 / 2 : ℝ)) * ∫ u in mid..(1 / 2 : ℝ), u ^ (α + 1 / 2 - (M : ℝ)) :=
                intervalIntegral.integral_const_mul _ _
            _ ≤ (C_der * |s| ^ (1 / 2 : ℝ)) * (mid ^ (α + 1 / 2 - (M : ℝ) + 1) / ((M : ℝ) - α - 3 / 2)) := by
                have h1 := integral_rpow_le_of_lt_neg_one hmid_pos hmid_le_half hαM_lt
                rw [show -(α + 1 / 2 - (M : ℝ) + 1) = (M : ℝ) - α - 3 / 2 by ring] at h1
                exact mul_le_mul_of_nonneg_left h1 (by positivity)
        have hterm1 : ((2 * Real.pi * |s|) ^ M)⁻¹ *
            ((C_der * C_log * |s| ^ (1 / 2 : ℝ) * Ls ^ (-b - 1)) *
              ((1 / |s|) ^ (α + 1 / 2 - (M : ℝ) + 1) / ((M : ℝ) - α - 3 / 2))) ≤
            C_part1 * (1 + |s|) ^ (-1 - α) * Ls ^ (-b - 1) := by
          have hrew : ((2 * Real.pi * |s|) ^ M)⁻¹ *
              ((C_der * C_log * |s| ^ (1 / 2 : ℝ) * Ls ^ (-b - 1)) *
                ((1 / |s|) ^ (α + 1 / 2 - (M : ℝ) + 1) / ((M : ℝ) - α - 3 / 2))) =
              ((2 * Real.pi) ^ M)⁻¹ * (C_der * C_log / ((M : ℝ) - α - 3 / 2)) *
                ((|s| ^ M)⁻¹ * |s| ^ (1 / 2 : ℝ) * (1 / |s|) ^ (α + 1 / 2 - (M : ℝ) + 1)) * Ls ^ (-b - 1) := by
            rw [mul_pow, mul_inv]; ring
          rw [hrew, h_inv_pow]
          calc ((2 * Real.pi) ^ M)⁻¹ * (C_der * C_log / ((M : ℝ) - α - 3 / 2)) *
                  |s| ^ (-1 - α) * Ls ^ (-b - 1)
              ≤ ((2 * Real.pi) ^ M)⁻¹ * (C_der * C_log / ((M : ℝ) - α - 3 / 2)) *
                  ((2 : ℝ) ^ (1 + α) * (1 + |s|) ^ (-1 - α)) * Ls ^ (-b - 1) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs_cmp (by positivity))
                  (Real.rpow_nonneg (le_of_lt hLs_pos) _)
            _ = C_part1 * (1 + |s|) ^ (-1 - α) * Ls ^ (-b - 1) := by simp only [C_part1]; ring
        have hterm2 : ((2 * Real.pi * |s|) ^ M)⁻¹ *
            ((C_der * |s| ^ (1 / 2 : ℝ)) * (mid ^ (α + 1 / 2 - (M : ℝ) + 1) / ((M : ℝ) - α - 3 / 2))) ≤
            C_part2 * (1 + |s|) ^ (-1 - α) * Ls ^ (-b - 1) := by
          have hpow2 : (|s| ^ M)⁻¹ * |s| ^ (1 / 2 : ℝ) * mid ^ (α + 1 / 2 - (M : ℝ) + 1) ≤
              (2 : ℝ) ^ (1 + α + max (b + 1) 0) * (4 : ℝ) ^ (max (b + 1) 0) *
                (1 + |s|) ^ (-1 - α) * Ls ^ (-b - 1) := by
            simp only [mid]
            rw [← Real.rpow_mul (le_of_lt hs_pos), ← Real.rpow_natCast |s| M,
              ← Real.rpow_neg (le_of_lt hs_pos), ← Real.rpow_add hs_pos, ← Real.rpow_add hs_pos]
            have hexp_le : -(M : ℝ) + (1 / 2 : ℝ) + -(1 / 2 : ℝ) * (α + 1 / 2 - (M : ℝ) + 1) ≤
                -(1 + α + max (b + 1) 0) := by linarith
            have h1 : |s| ^ (-(M : ℝ) + (1 / 2 : ℝ) + -(1 / 2 : ℝ) * (α + 1 / 2 - (M : ℝ) + 1)) ≤
                |s| ^ (-(1 + α + max (b + 1) 0)) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith) hexp_le
            have h2 : |s| ^ (-(1 + α + max (b + 1) 0)) ≤
                (2 : ℝ) ^ (1 + α + max (b + 1) 0) * (1 + |s|) ^ (-(1 + α + max (b + 1) 0)) := by
              have hle := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < 1 + |s|) (by linarith : 1 + |s| ≤ 2 * |s|)
                (by linarith [le_max_right (b + 1) 0] : -(1 + α + max (b + 1) 0) ≤ 0)
              rw [Real.mul_rpow (by norm_num) (le_of_lt hs_pos)] at hle
              have hmul := mul_le_mul_of_nonneg_left hle
                (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (1 + α + max (b + 1) 0))
              have hcancel : (2 : ℝ) ^ (1 + α + max (b + 1) 0) *
                  ((2 : ℝ) ^ (-(1 + α + max (b + 1) 0)) * |s| ^ (-(1 + α + max (b + 1) 0))) =
                  |s| ^ (-(1 + α + max (b + 1) 0)) := by
                rw [← mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
                  add_neg_cancel, Real.rpow_zero, one_mul]
              rwa [hcancel] at hmul
            have h3 : (1 + |s|) ^ (-(1 + α + max (b + 1) 0)) =
                (1 + |s|) ^ (-1 - α) * (1 + |s|) ^ (-max (b + 1) 0) := by
              rw [← Real.rpow_add (by positivity : (0 : ℝ) < 1 + |s|)]; congr 1; ring
            have h4 : (1 + |s|) ^ (-max (b + 1) 0) ≤ (4 : ℝ) ^ (max (b + 1) 0) * Ls ^ (-b - 1) := by
              have h := rpow_neg_max_le_log_rpow (b + 1) (s := s)
              rwa [show -(b + 1 : ℝ) = -b - 1 by ring] at h
            calc |s| ^ (-(M : ℝ) + (1 / 2 : ℝ) + -(1 / 2 : ℝ) * (α + 1 / 2 - (M : ℝ) + 1))
                ≤ |s| ^ (-(1 + α + max (b + 1) 0)) := h1
              _ ≤ (2 : ℝ) ^ (1 + α + max (b + 1) 0) * (1 + |s|) ^ (-(1 + α + max (b + 1) 0)) := h2
              _ = (2 : ℝ) ^ (1 + α + max (b + 1) 0) * (1 + |s|) ^ (-1 - α) * (1 + |s|) ^ (-max (b + 1) 0) := by
                  rw [h3]; ring
              _ ≤ (2 : ℝ) ^ (1 + α + max (b + 1) 0) * (1 + |s|) ^ (-1 - α) *
                    ((4 : ℝ) ^ (max (b + 1) 0) * Ls ^ (-b - 1)) :=
                  mul_le_mul_of_nonneg_left h4 (by positivity)
              _ = _ := by ring
          have hrew : ((2 * Real.pi * |s|) ^ M)⁻¹ *
              ((C_der * |s| ^ (1 / 2 : ℝ)) * (mid ^ (α + 1 / 2 - (M : ℝ) + 1) / ((M : ℝ) - α - 3 / 2))) =
              ((2 * Real.pi) ^ M)⁻¹ * (C_der / ((M : ℝ) - α - 3 / 2)) *
                ((|s| ^ M)⁻¹ * |s| ^ (1 / 2 : ℝ) * mid ^ (α + 1 / 2 - (M : ℝ) + 1)) := by
            rw [mul_pow, mul_inv]; ring
          rw [hrew]
          calc ((2 * Real.pi) ^ M)⁻¹ * (C_der / ((M : ℝ) - α - 3 / 2)) *
                  ((|s| ^ M)⁻¹ * |s| ^ (1 / 2 : ℝ) * mid ^ (α + 1 / 2 - (M : ℝ) + 1))
              ≤ ((2 * Real.pi) ^ M)⁻¹ * (C_der / ((M : ℝ) - α - 3 / 2)) *
                  ((2 : ℝ) ^ (1 + α + max (b + 1) 0) * (4 : ℝ) ^ (max (b + 1) 0) *
                    (1 + |s|) ^ (-1 - α) * Ls ^ (-b - 1)) :=
                mul_le_mul_of_nonneg_left hpow2 (by positivity)
            _ = C_part2 * (1 + |s|) ^ (-1 - α) * Ls ^ (-b - 1) := by simp only [C_part2]; ring
        rw [hsplit, mul_add]
        have htot := add_le_add (le_trans (mul_le_mul_of_nonneg_left hpiece1 (by positivity)) hterm1)
          (le_trans (mul_le_mul_of_nonneg_left hpiece2 (by positivity)) hterm2)
        calc (((2 * Real.pi * |s|) ^ M)⁻¹ * ∫ u in (1 / |s|)..mid, |iteratedDeriv M (hLogDiffFar d p b s) u|) +
                ((2 * Real.pi * |s|) ^ M)⁻¹ * ∫ u in mid..(1 / 2 : ℝ), |iteratedDeriv M (hLogDiffFar d p b s) u|
            ≤ C_part1 * (1 + |s|) ^ (-1 - α) * Ls ^ (-b - 1) +
                C_part2 * (1 + |s|) ^ (-1 - α) * Ls ^ (-b - 1) := htot
          _ = C_far * (1 + |s|) ^ (-1 - α) * Ls ^ (-b - 1) := by simp only [C_far]; ring
      · push_neg at hb1
        have hint_rhs : IntervalIntegrable
            (fun u : ℝ => (C_der * C_log * |s| ^ (1 / 2 : ℝ) * Ls ^ (-b - 1)) * u ^ (α + 1 / 2 - (M : ℝ)))
            volume (1 / |s|) (1 / 2 : ℝ) := by
          refine ContinuousOn.intervalIntegrable ?_
          rw [uIcc_of_le (le_of_lt hshort)]
          exact continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id fun u hu =>
            Or.inl (ne_of_gt (lt_of_lt_of_le (div_pos one_pos hs_pos) hu.1)))
        have hmono : ∫ u in (1 / |s|)..(1 / 2 : ℝ), |iteratedDeriv M (hLogDiffFar d p b s) u| ≤
            ∫ u in (1 / |s|)..(1 / 2 : ℝ),
              (C_der * C_log * |s| ^ (1 / 2 : ℝ) * Ls ^ (-b - 1)) * u ^ (α + 1 / 2 - (M : ℝ)) := by
          refine intervalIntegral.integral_mono_on (le_of_lt hshort) (hcont_der.intervalIntegrable _ _) hint_rhs ?_
          intro u hu
          have hu_pos : 0 < u := lt_of_lt_of_le (div_pos one_pos hs_pos) hu.1
          have hlog_hi : logFunc 1 u ≤ 2 * Ls :=
            mid_t_log_upper_of_inv_le (t := 1) (by norm_num) (by norm_num) hs (by rw [← one_div]; exact hu.1) (by linarith [hu.2])
          have hlog1 : 1 ≤ logFunc 1 u := logFunc_ge_one_on_Ioo one_pos ⟨hu_pos, by linarith [hu.2]⟩
          have hmax_le : max ((logFunc 1 u) ^ (-b - 1)) (Ls ^ (-b - 1)) ≤ C_log * Ls ^ (-b - 1) := by
            have h1 : (logFunc 1 u) ^ (-b - 1) ≤ C_log * Ls ^ (-b - 1) := by
              calc (logFunc 1 u) ^ (-b - 1)
                  ≤ (2 * Ls) ^ (-b - 1) := Real.rpow_le_rpow (by linarith) hlog_hi (by linarith)
                _ = (2 : ℝ) ^ (-b - 1) * Ls ^ (-b - 1) := Real.mul_rpow (by norm_num) (le_of_lt hLs_pos)
                _ ≤ C_log * Ls ^ (-b - 1) :=
                    mul_le_mul_of_nonneg_right (le_trans (le_max_left _ _) (le_max_right _ _))
                      (Real.rpow_nonneg (le_of_lt hLs_pos) _)
            have h2 : Ls ^ (-b - 1) ≤ C_log * Ls ^ (-b - 1) := by
              have hC1 : 1 ≤ C_log := le_trans (le_max_right _ _) (le_max_right _ _)
              nlinarith [Real.rpow_nonneg (le_of_lt hLs_pos) (-b - 1)]
            exact max_le h1 h2
          calc |iteratedDeriv M (hLogDiffFar d p b s) u|
              ≤ C_der * |s| ^ (1 / 2 : ℝ) * u ^ (α + 1 / 2 - (M : ℝ)) *
                  max ((logFunc 1 u) ^ (-b - 1)) (Ls ^ (-b - 1)) := hfar_der u hu
            _ ≤ C_der * |s| ^ (1 / 2 : ℝ) * u ^ (α + 1 / 2 - (M : ℝ)) * (C_log * Ls ^ (-b - 1)) :=
                mul_le_mul_of_nonneg_left hmax_le (by positivity)
            _ = _ := by ring
        have hpiece : ∫ u in (1 / |s|)..(1 / 2 : ℝ), |iteratedDeriv M (hLogDiffFar d p b s) u| ≤
            (C_der * C_log * |s| ^ (1 / 2 : ℝ) * Ls ^ (-b - 1)) *
              ((1 / |s|) ^ (α + 1 / 2 - (M : ℝ) + 1) / ((M : ℝ) - α - 3 / 2)) := by
          calc ∫ u in (1 / |s|)..(1 / 2 : ℝ), |iteratedDeriv M (hLogDiffFar d p b s) u|
              ≤ ∫ u in (1 / |s|)..(1 / 2 : ℝ),
                  (C_der * C_log * |s| ^ (1 / 2 : ℝ) * Ls ^ (-b - 1)) * u ^ (α + 1 / 2 - (M : ℝ)) := hmono
            _ = (C_der * C_log * |s| ^ (1 / 2 : ℝ) * Ls ^ (-b - 1)) *
                  ∫ u in (1 / |s|)..(1 / 2 : ℝ), u ^ (α + 1 / 2 - (M : ℝ)) :=
                intervalIntegral.integral_const_mul _ _
            _ ≤ (C_der * C_log * |s| ^ (1 / 2 : ℝ) * Ls ^ (-b - 1)) *
                  ((1 / |s|) ^ (α + 1 / 2 - (M : ℝ) + 1) / ((M : ℝ) - α - 3 / 2)) := by
                have h1 := integral_rpow_le_of_lt_neg_one (div_pos one_pos hs_pos) (le_of_lt hshort) hαM_lt
                rw [show -(α + 1 / 2 - (M : ℝ) + 1) = (M : ℝ) - α - 3 / 2 by ring] at h1
                exact mul_le_mul_of_nonneg_left h1 (by positivity)
        have hrew : ((2 * Real.pi * |s|) ^ M)⁻¹ *
            ((C_der * C_log * |s| ^ (1 / 2 : ℝ) * Ls ^ (-b - 1)) *
              ((1 / |s|) ^ (α + 1 / 2 - (M : ℝ) + 1) / ((M : ℝ) - α - 3 / 2))) =
            ((2 * Real.pi) ^ M)⁻¹ * (C_der * C_log / ((M : ℝ) - α - 3 / 2)) *
              ((|s| ^ M)⁻¹ * |s| ^ (1 / 2 : ℝ) * (1 / |s|) ^ (α + 1 / 2 - (M : ℝ) + 1)) * Ls ^ (-b - 1) := by
          rw [mul_pow, mul_inv]; ring
        have hnn : 0 ≤ Ls ^ (-b - 1) := Real.rpow_nonneg (le_of_lt hLs_pos) _
        calc ((2 * Real.pi * |s|) ^ M)⁻¹ * ∫ u in (1 / |s|)..(1 / 2 : ℝ), |iteratedDeriv M (hLogDiffFar d p b s) u|
            ≤ ((2 * Real.pi * |s|) ^ M)⁻¹ *
                ((C_der * C_log * |s| ^ (1 / 2 : ℝ) * Ls ^ (-b - 1)) *
                  ((1 / |s|) ^ (α + 1 / 2 - (M : ℝ) + 1) / ((M : ℝ) - α - 3 / 2))) :=
              mul_le_mul_of_nonneg_left hpiece (by positivity)
          _ = ((2 * Real.pi) ^ M)⁻¹ * (C_der * C_log / ((M : ℝ) - α - 3 / 2)) *
                |s| ^ (-1 - α) * Ls ^ (-b - 1) := by rw [hrew, h_inv_pow]
          _ ≤ ((2 * Real.pi) ^ M)⁻¹ * (C_der * C_log / ((M : ℝ) - α - 3 / 2)) *
                ((2 : ℝ) ^ (1 + α) * (1 + |s|) ^ (-1 - α)) * Ls ^ (-b - 1) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs_cmp (by positivity)) hnn
          _ = C_part1 * (1 + |s|) ^ (-1 - α) * Ls ^ (-b - 1) := by simp only [C_part1]; ring
          _ ≤ C_far * (1 + |s|) ^ (-1 - α) * Ls ^ (-b - 1) := by
              have hC1_le : C_part1 ≤ C_far := by simp only [C_far]; linarith [hCpart2_pos]
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hC1_le (Real.rpow_nonneg (by positivity) _)) hnn
    calc ‖∫ u in (0 : ℝ)..1, gC u * ePhase ((-s) * u)‖
        ≤ ((2 * Real.pi * |s|) ^ M)⁻¹ * ∫ u in (0 : ℝ)..1, ‖iteratedDeriv M gC u‖ := hibp
      _ = ((2 * Real.pi * |s|) ^ M)⁻¹ * ∫ u in (1 / |s|)..(1 / 2 : ℝ), |iteratedDeriv M (hLogDiffFar d p b s) u| := by
          rw [hred]
      _ ≤ C_far * (1 + |s|) ^ (-1 - α) * Ls ^ (-b - 1) := hder_int_bd
  exact hgoal

private lemma kappa1D_lower_log_diff_bound
    {d : ℕ} (hd : 3 ≤ d) {p : ℝ} (hp1 : 1 < p) (hpc : p < pCrit d) (b : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℝ, 100 ≤ |s| →
      ‖∫ u in Ioc (0 : ℝ) (1 / 2 : ℝ),
        ((bumpReal (1 - u) * (2 - u) ^ alphaBR d p * u ^ alphaBR d p *
          ((logFunc 1 u) ^ (-b) - (Real.log (Real.exp 1 + |s|)) ^ (-b)) : ℝ) : ℂ) *
          ePhase ((-s) * u)‖ ≤
        C * (1 + |s|) ^ (-1 - alphaBR d p) * (Real.log (Real.exp 1 + |s|)) ^ (-b - 1) := by
  set α := alphaBR d p
  have hα : 0 < α := alphaBR_pos hd hp1 hpc
  obtain ⟨C_near, hCnear_pos, hnear⟩ := kappa1D_lower_log_diff_near_bound hd hp1 hpc b
  obtain ⟨C_far, hCfar_pos, hfar⟩ := kappa1D_lower_log_diff_far_bound hd hp1 hpc b
  obtain ⟨M₀, hM₀⟩ := bounded_dampedBochnerRiesz hα b
  refine ⟨C_near + C_far, by positivity, fun s hs => ?_⟩
  set Ls : ℝ := Real.log (Real.exp 1 + |s|)
  set F_near : ℝ → ℂ := fun u =>
    ((zetaBump (|s| * u) * bumpReal (1 - u) * (2 - u) ^ α * u ^ α *
      ((logFunc 1 u) ^ (-b) - Ls ^ (-b)) : ℝ) : ℂ) * ePhase ((-s) * u)
  set F_far : ℝ → ℂ := fun u =>
    (((1 - zetaBump (|s| * u)) * bumpReal (1 - u) * (2 - u) ^ α * u ^ α *
      ((logFunc 1 u) ^ (-b) - Ls ^ (-b)) : ℝ) : ℂ) * ePhase ((-s) * u)
  have hF_far_int : IntegrableOn F_far (Ioc (0 : ℝ) (1 / 2 : ℝ)) volume := by
    have hcd : Continuous (fun u => ((hLogDiffFar d p b s u : ℝ) : ℂ) * ePhase ((-s) * u)) :=
      (Complex.continuous_ofReal.comp (contDiff_hLogDiffFar d p b hs).continuous).mul
        (continuous_ePhase_mul (-s))
    refine (hcd.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self).congr_fun
      (fun u hu => ?_) measurableSet_Ioc
    have huI : u ∈ Ioo (0 : ℝ) 1 := ⟨hu.1, by linarith [hu.2]⟩
    simp only [F_far, hLogDiffFar, α, Ls]
    rw [if_pos huI]
  have hF_tot_int : IntegrableOn (fun u => F_near u + F_far u) (Ioc (0 : ℝ) (1 / 2 : ℝ)) volume := by
    have hmeas1 : Measurable (fun u : ℝ =>
        bumpPhi (1 - u) * dampedBochnerRiesz d p b (1 - u) * ePhase ((-s) * u)) :=
      ((bumpPhi_contDiff.continuous.comp (continuous_const.sub continuous_id)).measurable.mul
        ((measurable_dampedBochnerRiesz d p b).comp (continuous_const.sub continuous_id).measurable)).mul
        (continuous_ePhase_mul (-s)).measurable
    have hint1 : IntegrableOn (fun u : ℝ =>
        bumpPhi (1 - u) * dampedBochnerRiesz d p b (1 - u) * ePhase ((-s) * u))
        (Ioc (0 : ℝ) (1 / 2 : ℝ)) volume := by
      have hconst : IntegrableOn (fun _ : ℝ => max M₀ 0) (Ioc (0 : ℝ) (1 / 2 : ℝ)) volume :=
        integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top.ne)
      refine hconst.mono' hmeas1.aestronglyMeasurable ?_
      filter_upwards with u
      rw [norm_mul, norm_mul, norm_ePhase, mul_one]
      have hphi : ‖bumpPhi (1 - u)‖ ≤ 1 := by
        unfold bumpPhi; rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg bumpReal.nonneg]
        exact bumpReal.le_one
      have hm := hM₀ (1 - u)
      nlinarith [norm_nonneg (bumpPhi (1 - u)), norm_nonneg (dampedBochnerRiesz d p b (1 - u)),
        le_max_left M₀ 0, le_max_right M₀ 0]
    have hint2 : IntegrableOn (fun u : ℝ =>
        ((bumpReal (1 - u) * (2 - u) ^ α * u ^ α * Ls ^ (-b) : ℝ) : ℂ) * ePhase ((-s) * u))
        (Ioc (0 : ℝ) (1 / 2 : ℝ)) volume := by
      have hcont : ContinuousOn (fun u : ℝ =>
          ((bumpReal (1 - u) * (2 - u) ^ α * u ^ α * Ls ^ (-b) : ℝ) : ℂ) * ePhase ((-s) * u))
          (Icc (0 : ℝ) (1 / 2 : ℝ)) := by
        refine (Complex.continuous_ofReal.comp_continuousOn ?_).mul (continuous_ePhase_mul (-s)).continuousOn
        refine ((((bumpReal.contDiff : ContDiff ℝ (∞ : WithTop ℕ∞) bumpReal).continuous.comp
          (continuous_const.sub continuous_id)).continuousOn.mul ?_).mul ?_).mul continuousOn_const
        · exact ContinuousOn.rpow_const (continuous_const.sub continuous_id).continuousOn
            fun u hu => Or.inl (ne_of_gt (by linarith [hu.2]))
        · exact ContinuousOn.rpow_const continuousOn_id fun _ _ => Or.inr (le_of_lt hα)
      exact hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    refine (hint1.sub hint2).congr_fun (fun u hu => ?_) measurableSet_Ioc
    have hmem : 0 ≤ 1 - u ∧ 1 - u < 1 := ⟨by linarith [hu.2], by linarith [hu.1]⟩
    have hy_eq : 1 - (1 - u) ^ 2 = u * (2 - u) := by ring
    have hrpow : (u * (2 - u)) ^ alphaBR d p = u ^ alphaBR d p * (2 - u) ^ alphaBR d p :=
      Real.mul_rpow (le_of_lt hu.1) (by linarith [hu.2])
    simp only [Pi.sub_apply, F_near, F_far, bumpPhi, dampedBochnerRiesz, logFunc, α,
      if_pos hmem, hy_eq, hrpow, one_mul]
    push_cast; ring
  have hF_near_int : IntegrableOn F_near (Ioc (0 : ℝ) (1 / 2 : ℝ)) volume :=
    (hF_tot_int.sub hF_far_int).congr_fun (fun u _ => by simp only [Pi.sub_apply, add_sub_cancel_right]) measurableSet_Ioc
  have hsplit : ∫ u in Ioc (0 : ℝ) (1 / 2 : ℝ),
      ((bumpReal (1 - u) * (2 - u) ^ α * u ^ α * ((logFunc 1 u) ^ (-b) - Ls ^ (-b)) : ℝ) : ℂ) *
        ePhase ((-s) * u) =
      (∫ u in Ioc (0 : ℝ) (1 / 2 : ℝ), F_near u) + (∫ u in Ioc (0 : ℝ) (1 / 2 : ℝ), F_far u) := by
    rw [← integral_add hF_near_int hF_far_int]
    refine setIntegral_congr_fun measurableSet_Ioc fun u _ => ?_
    simp only [F_near, F_far]; push_cast; ring
  rw [hsplit]
  calc ‖(∫ u in Ioc (0 : ℝ) (1 / 2 : ℝ), F_near u) + (∫ u in Ioc (0 : ℝ) (1 / 2 : ℝ), F_far u)‖
      ≤ ‖∫ u in Ioc (0 : ℝ) (1 / 2 : ℝ), F_near u‖ + ‖∫ u in Ioc (0 : ℝ) (1 / 2 : ℝ), F_far u‖ :=
        norm_add_le _ _
    _ ≤ C_near * (1 + |s|) ^ (-1 - α) * Ls ^ (-b - 1) +
          C_far * (1 + |s|) ^ (-1 - α) * Ls ^ (-b - 1) := add_le_add (hnear s hs) (hfar s hs)
    _ = (C_near + C_far) * (1 + |s|) ^ (-1 - α) * Ls ^ (-b - 1) := by ring

private lemma integral_Ioi_ePhase_ibp {s : ℝ} (hs : s ≠ 0) :
    ∀ (N : ℕ) {g : ℝ → ℂ}, ContDiff ℝ (∞ : WithTop ℕ∞) g →
      (∀ k < N, iteratedDeriv k g 0 = 0) →
      (∀ k ≤ N, IntegrableOn (iteratedDeriv k g) (Ioi (0 : ℝ)) volume) →
      (∀ k < N, Filter.Tendsto (iteratedDeriv k g) Filter.atTop (nhds 0)) →
      ∫ u in Ioi (0 : ℝ), g u * ePhase (s * u) =
        (-(2 * Real.pi * Complex.I * (s : ℂ))⁻¹) ^ N *
          ∫ u in Ioi (0 : ℝ), iteratedDeriv N g u * ePhase (s * u)
  | 0, g, _, _, _, _ => by simp [iteratedDeriv_zero]
  | N + 1, g, hg, hvan, hint, htend => by
    set c : ℂ := 2 * Real.pi * Complex.I * (s : ℂ)
    have hc : c ≠ 0 := by
      simp only [c, ne_eq, mul_eq_zero, OfNat.ofNat_ne_zero, Complex.ofReal_eq_zero,
        Real.pi_ne_zero, Complex.I_ne_zero, hs, or_self, not_false_eq_true]
    have hu : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt g (deriv g x) x := fun x _ =>
      (hg.differentiable (by simp) x).hasDerivAt
    have hv : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt (fun y => c⁻¹ * ePhase (s * y)) (ePhase (s * x)) x := by
      intro x _
      have h := (hasDerivAt_ePhase_mul s x).const_mul c⁻¹
      rwa [← mul_assoc, inv_mul_cancel₀ hc, one_mul] at h
    have huv' : IntegrableOn (g * fun y => ePhase (s * y)) (Ioi (0 : ℝ)) volume := by
      have hg_int : IntegrableOn g (Ioi (0 : ℝ)) volume := by
        simpa [iteratedDeriv_zero] using hint 0 (Nat.zero_le (N + 1))
      refine hg_int.norm.mono' (hg.continuous.mul (continuous_ePhase_mul s)).aestronglyMeasurable ?_
      filter_upwards with y
      simp only [Pi.mul_apply, norm_mul, norm_ePhase, mul_one, le_refl]
    have hu'v : IntegrableOn (deriv g * fun y => c⁻¹ * ePhase (s * y)) (Ioi (0 : ℝ)) volume := by
      have hdg_int : IntegrableOn (deriv g) (Ioi (0 : ℝ)) volume := by
        simpa [iteratedDeriv_one] using hint 1 (Nat.succ_le_succ (Nat.zero_le N))
      refine (hdg_int.norm.const_mul ‖c⁻¹‖).mono'
        ((contDiff_infty_deriv hg).continuous.mul (continuous_const.mul (continuous_ePhase_mul s))).aestronglyMeasurable ?_
      filter_upwards with y
      simp only [Pi.mul_apply, norm_mul, norm_ePhase, mul_one]
      rw [mul_comm]
    have hg0 : g 0 = 0 := by simpa [iteratedDeriv_zero] using hvan 0 (Nat.zero_lt_succ N)
    have h_zero : Filter.Tendsto (g * fun y => c⁻¹ * ePhase (s * y))
        (nhdsWithin (0 : ℝ) (Ioi (0 : ℝ))) (nhds (0 : ℂ)) := by
      have hcont : Continuous (g * fun y => c⁻¹ * ePhase (s * y)) :=
        hg.continuous.mul (continuous_const.mul (continuous_ePhase_mul s))
      have h0 : (g * fun y => c⁻¹ * ePhase (s * y)) 0 = 0 := by
        simp only [Pi.mul_apply, hg0, zero_mul]
      rw [← h0]
      exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have h_infty : Filter.Tendsto (g * fun y => c⁻¹ * ePhase (s * y)) Filter.atTop (nhds (0 : ℂ)) := by
      have hbd : ∀ᶠ y : ℝ in Filter.atTop, ‖(g * fun y => c⁻¹ * ePhase (s * y)) y‖ ≤ ‖c⁻¹‖ * ‖g y‖ := by
        refine Filter.Eventually.of_forall fun y => ?_
        simp only [Pi.mul_apply, norm_mul, norm_ePhase, mul_one]
        rw [mul_comm]
      have hlim : Filter.Tendsto (fun y : ℝ => ‖c⁻¹‖ * ‖g y‖) Filter.atTop (nhds 0) := by
        have ht0 : Filter.Tendsto g Filter.atTop (nhds 0) := by
          simpa [iteratedDeriv_zero] using htend 0 (Nat.zero_lt_succ N)
        simpa using ht0.norm.const_mul ‖c⁻¹‖
      exact squeeze_zero_norm' hbd hlim
    have hibp := integral_Ioi_mul_deriv_eq_neg_of_zero hu hv huv' hu'v h_zero h_infty
    have hpull : ∫ u in Ioi (0 : ℝ), deriv g u * (c⁻¹ * ePhase (s * u)) =
        c⁻¹ * ∫ u in Ioi (0 : ℝ), deriv g u * ePhase (s * u) := by
      rw [← integral_const_mul]
      congr 1; ext u; ring
    rw [hpull] at hibp
    have hvan' : ∀ k < N, iteratedDeriv k (deriv g) 0 = 0 := fun k hk => by
      rw [← iteratedDeriv_succ']; exact hvan (k + 1) (Nat.succ_lt_succ hk)
    have hint' : ∀ k ≤ N, IntegrableOn (iteratedDeriv k (deriv g)) (Ioi (0 : ℝ)) volume := fun k hk => by
      rw [← iteratedDeriv_succ']; exact hint (k + 1) (Nat.succ_le_succ hk)
    have htend' : ∀ k < N, Filter.Tendsto (iteratedDeriv k (deriv g)) Filter.atTop (nhds 0) := fun k hk => by
      rw [← iteratedDeriv_succ']; exact htend (k + 1) (Nat.succ_lt_succ hk)
    have hih := integral_Ioi_ePhase_ibp hs N (contDiff_infty_deriv hg) hvan' hint' htend'
    have hrew : (fun u => iteratedDeriv N (deriv g) u * ePhase (s * u)) =
        fun u => iteratedDeriv (N + 1) g u * ePhase (s * u) := by
      ext u; rw [iteratedDeriv_succ']
    rw [hrew] at hih
    calc ∫ u in Ioi (0 : ℝ), g u * ePhase (s * u)
        = (-c⁻¹) * ∫ u in Ioi (0 : ℝ), deriv g u * ePhase (s * u) := by rw [hibp]; ring
      _ = (-c⁻¹) * ((-c⁻¹) ^ N * ∫ u in Ioi (0 : ℝ), iteratedDeriv (N + 1) g u * ePhase (s * u)) := by
          rw [hih]
      _ = (-c⁻¹) ^ (N + 1) * ∫ u in Ioi (0 : ℝ), iteratedDeriv (N + 1) g u * ePhase (s * u) := by
          rw [pow_succ', mul_assoc]

private lemma iteratedDeriv_exp_neg :
    ∀ (k : ℕ) (u : ℝ), iteratedDeriv k (fun v : ℝ => Real.exp (-v)) u = (-1 : ℝ) ^ k * Real.exp (-u)
  | 0, u => by simp [iteratedDeriv_zero]
  | k + 1, u => by
    have heq : deriv (fun v : ℝ => Real.exp (-v)) = fun v : ℝ => (-1 : ℝ) * Real.exp (-v) := by
      ext v
      have h1 : HasDerivAt (fun w : ℝ => -w) (-1 : ℝ) v := by
        simpa using (hasDerivAt_id v).const_sub (0 : ℝ)
      have h2 : HasDerivAt (fun w : ℝ => Real.exp (-w)) ((-1 : ℝ) * Real.exp (-v)) v := by
        have h := (Real.hasDerivAt_exp (-v)).comp v h1
        have hrew : Real.exp (-v) * (-1 : ℝ) = (-1 : ℝ) * Real.exp (-v) := by ring
        rw [hrew] at h
        simpa only [Function.comp_def] using h
      exact h2.deriv
    have hcd : ContDiff ℝ (∞ : WithTop ℕ∞) (fun v : ℝ => Real.exp (-v)) :=
      Real.contDiff_exp.comp contDiff_neg
    rw [iteratedDeriv_succ', heq,
      iteratedDeriv_const_mul_on isOpen_univ (-1 : ℝ) k hcd.contDiffOn u (mem_univ u),
      iteratedDeriv_exp_neg k u, pow_succ', mul_assoc]

private def psiGlobal (α u : ℝ) : ℝ :=
  (if u < 1 then bumpReal (1 - u) * (2 - u) ^ α else 0) - (2 : ℝ) ^ α * Real.exp (-u)

private lemma contDiff_psiGlobal (α : ℝ) : ContDiff ℝ (∞ : WithTop ℕ∞) (psiGlobal α) := by
  have h1 : ContDiff ℝ (∞ : WithTop ℕ∞) (fun u : ℝ => if u < 1 then bumpReal (1 - u) * (2 - u) ^ α else 0) := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x < 1
    · have hcd : ContDiffOn ℝ (∞ : WithTop ℕ∞) (fun u : ℝ => bumpReal (1 - u) * (2 - u) ^ α) (Iio (1 : ℝ)) :=
        (bumpReal.contDiff.comp (contDiff_const.sub contDiff_id)).contDiffOn.mul
          (contDiffOn_rpow_pos (contDiffOn_const.sub contDiffOn_id) fun u hu => by linarith [hu.out])
      refine (hcd.contDiffAt (isOpen_Iio.mem_nhds hx)).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Iio.mem_nhds hx] with y hy
      rw [if_pos hy.out]
    · push_neg at hx
      refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioi.mem_nhds (by change (1 / 2 : ℝ) < x; linarith : x ∈ Ioi (1 / 2 : ℝ))] with y hy
      split_ifs with hy1
      · have hdist : bumpReal.rOut ≤ dist (1 - y) 1 := by
          rw [Real.dist_eq, abs_of_neg (by linarith [hy.out] : 1 - y - 1 < 0)]
          change (1 / 2 : ℝ) ≤ -(1 - y - 1); linarith [hy.out]
        rw [bumpReal.zero_of_le_dist hdist, zero_mul]
      · rfl
  exact h1.sub (contDiff_const.mul (Real.contDiff_exp.comp contDiff_neg))

private lemma psiGlobal_zero (α : ℝ) : psiGlobal α 0 = 0 := by
  unfold psiGlobal
  rw [if_pos (by norm_num : (0 : ℝ) < 1), sub_zero, sub_zero, neg_zero, Real.exp_zero, mul_one]
  have h1 : bumpReal 1 = 1 :=
    bumpReal.one_of_mem_closedBall (Metric.mem_closedBall_self (le_of_lt bumpReal.rIn_pos))
  rw [h1, one_mul, sub_self]

private lemma psiGlobal_eq_on_Ioi (α : ℝ) {u : ℝ} (hu : 0 < u) :
    psiGlobal α u = bumpReal (1 - u) * (2 - u) ^ α - (2 : ℝ) ^ α * Real.exp (-u) := by
  unfold psiGlobal
  split_ifs with hu1
  · rfl
  · push_neg at hu1
    have hdist : bumpReal.rOut ≤ dist (1 - u) 1 := by
      rw [Real.dist_eq, abs_of_neg (by linarith : 1 - u - 1 < 0)]
      change (1 / 2 : ℝ) ≤ -(1 - u - 1); linarith
    rw [bumpReal.zero_of_le_dist hdist, zero_mul]

private lemma psiGlobal_eq_neg_exp {α u : ℝ} (hu : 1 / 2 < u) :
    psiGlobal α u = -(2 : ℝ) ^ α * Real.exp (-u) := by
  unfold psiGlobal
  split_ifs with hu1
  · have hdist : bumpReal.rOut ≤ dist (1 - u) 1 := by
      rw [Real.dist_eq, abs_of_neg (by linarith : 1 - u - 1 < 0)]
      change (1 / 2 : ℝ) ≤ -(1 - u - 1); linarith
    rw [bumpReal.zero_of_le_dist hdist, zero_mul, zero_sub, neg_mul]
  · rw [zero_sub, neg_mul]

private lemma abs_psiGlobal_le_mul (α : ℝ) :
    ∃ B₁ : ℝ, 0 < B₁ ∧ ∀ u ∈ Icc (0 : ℝ) 1, |psiGlobal α u| ≤ B₁ * u := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (contDiff_infty_deriv (contDiff_psiGlobal α)).continuous.continuousOn
  refine ⟨max B 1, lt_of_lt_of_le one_pos (le_max_right _ _), fun u hu => ?_⟩
  by_cases hu0 : u = 0
  · subst hu0; rw [psiGlobal_zero, abs_zero, mul_zero]
  · have hu_pos : 0 < u := lt_of_le_of_ne hu.1 (Ne.symm hu0)
    have hcont : ContinuousOn (psiGlobal α) (Icc (0 : ℝ) u) :=
      (contDiff_psiGlobal α).continuous.continuousOn
    have hderiv : ∀ v ∈ Ioo (0 : ℝ) u, HasDerivAt (psiGlobal α) (deriv (psiGlobal α) v) v :=
      fun v _ => ((contDiff_psiGlobal α).differentiable (by simp) v).hasDerivAt
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (psiGlobal α) (deriv (psiGlobal α))
      hu_pos hcont hderiv
    rw [psiGlobal_zero, sub_zero, sub_zero] at hslope
    have heq : psiGlobal α u = deriv (psiGlobal α) c * u := by
      rw [hslope, div_mul_cancel₀ _ (ne_of_gt hu_pos)]
    rw [heq, abs_mul, abs_of_pos hu_pos]
    have hc_mem : c ∈ Icc (0 : ℝ) 1 := ⟨le_of_lt hc.1, le_trans (le_of_lt hc.2) hu.2⟩
    have hbd : |deriv (psiGlobal α) c| ≤ max B 1 :=
      le_trans (by simpa [Real.norm_eq_abs] using hB c hc_mem) (le_max_left _ _)
    exact mul_le_mul_of_nonneg_right hbd (le_of_lt hu_pos)

private def gSmoothFar (α s u : ℝ) : ℝ :=
  if 0 < u then (1 - zetaBump (|s| * u)) * psiGlobal α u * u ^ α else 0

private lemma contDiff_gSmoothFar (α : ℝ) {s : ℝ} (hs : 100 ≤ |s|) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (gSmoothFar α s) := by
  have hs_pos : 0 < |s| := by linarith
  have hcd_Ioi : ContDiffOn ℝ (∞ : WithTop ℕ∞)
      (fun u => (1 - zetaBump (|s| * u)) * psiGlobal α u * u ^ α) (Ioi (0 : ℝ)) :=
    (((contDiff_const.sub (zetaBump.contDiff.comp (contDiff_const.mul contDiff_id))).contDiffOn).mul
      (contDiff_psiGlobal α).contDiffOn).mul (contDiffOn_rpow_pos contDiffOn_id fun _ hu => hu)
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : 0 < x
  · refine (hcd_Ioi.contDiffAt (isOpen_Ioi.mem_nhds hx)).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
    unfold gSmoothFar; rw [if_pos hy.out]
  · push_neg at hx
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    have hx_mem : x ∈ Iio (1 / |s|) := lt_of_le_of_lt hx (div_pos one_pos hs_pos)
    filter_upwards [isOpen_Iio.mem_nhds hx_mem] with y hy
    unfold gSmoothFar
    split_ifs with hy0
    · have hy1 : |(|s| * y)| ≤ 1 := by
        rw [abs_of_pos (mul_pos hs_pos hy0)]
        have := mul_lt_mul_of_pos_left hy hs_pos
        rw [mul_one_div_cancel (ne_of_gt hs_pos)] at this
        exact le_of_lt this
      rw [zetaBump_eq_one hy1]; simp
    · rfl

private lemma gSmoothFar_eq_zero_of_lt_inv {α s u : ℝ} (hs : 0 < |s|) (hu : u < 1 / |s|) :
    gSmoothFar α s u = 0 := by
  unfold gSmoothFar
  split_ifs with hu0
  · have hu1 : |(|s| * u)| ≤ 1 := by
      rw [abs_of_pos (mul_pos hs hu0)]
      have := mul_lt_mul_of_pos_left hu hs
      rw [mul_one_div_cancel (ne_of_gt hs)] at this
      exact le_of_lt this
    rw [zetaBump_eq_one hu1]; simp
  · rfl

private lemma kappa1D_lower_smooth_diff_far_bound
    {d : ℕ} (hd : 3 ≤ d) {p : ℝ} (hp1 : 1 < p) (hpc : p < pCrit d) :
    ∃ C_far : ℝ, 0 < C_far ∧ ∀ s : ℝ, 100 ≤ |s| →
      IntegrableOn (fun u : ℝ => (gSmoothFar (alphaBR d p) s u : ℂ) * ePhase ((-s) * u))
        (Ioi (0 : ℝ)) volume ∧
      ‖∫ u in Ioi (0 : ℝ), (gSmoothFar (alphaBR d p) s u : ℂ) * ePhase ((-s) * u)‖ ≤
        C_far * (1 + |s|) ^ (-2 - alphaBR d p) := by
  set α := alphaBR d p
  have hα : 0 < α := alphaBR_pos hd hp1 hpc
  obtain ⟨B₁, hB₁, hpsi_lin⟩ := abs_psiGlobal_le_mul α
  set M : ℕ := Nat.ceil (α + 2) + 2
  have hM_ge : α + 4 ≤ (M : ℝ) := by
    have : α + 2 ≤ (Nat.ceil (α + 2) : ℝ) := Nat.le_ceil _
    simp only [M, Nat.cast_add, Nat.cast_ofNat]; linarith
  have hαM_lt : 1 + α - (M : ℝ) < -1 := by linarith
  have hMα_pos : 0 < (M : ℝ) - α - 2 := by linarith
  have hIoi_split : Ioi (0 : ℝ) = Ioc (0 : ℝ) 1 ∪ Ioi (1 : ℝ) := by
    ext u
    simp only [mem_union, mem_Ioi, mem_Ioc]
    constructor
    · intro h
      by_cases h1 : u ≤ 1
      · exact Or.inl ⟨h, h1⟩
      · exact Or.inr (not_le.mp h1)
    · rintro (⟨h0, _⟩ | h1)
      · exact h0
      · linarith
  -- Uniform derivative bounds on [0, 1] for psiGlobal up to order M
  have hbound_psi : ∀ i : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ u ∈ Icc (0 : ℝ) 1,
      |iteratedDeriv i (psiGlobal α) u| ≤ B := by
    intro i
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (contDiff_infty_iteratedDeriv i (contDiff_psiGlobal α)).continuous.continuousOn
    exact ⟨max B 0, le_max_right _ _, fun u hu => le_trans (by simpa [Real.norm_eq_abs] using hB u hu) (le_max_left _ _)⟩
  choose Bpsi hBpsi_nn hBpsi using hbound_psi
  set B_psi : ℝ := max B₁ (∑ i ∈ Finset.range (M + 1), Bpsi i)
  have hBpsi_pos : 0 < B_psi := lt_of_lt_of_le hB₁ (le_max_left _ _)
  have hBpsi_le : ∀ i ≤ M, Bpsi i ≤ B_psi := fun i hi =>
    le_trans (Finset.single_le_sum (fun j _ => hBpsi_nn j) (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)))
      (le_max_right _ _)
  obtain ⟨C1, hC1, hbd1⟩ := iteratedDeriv_zetaBump_scale_le_bound M
  obtain ⟨C4, hC4, hbd4⟩ := iteratedDeriv_rpow_Ioi_le_bound M α
  have hG_int : IntegrableOn (fun u : ℝ => Real.exp (-u) * u ^ α) (Ioi (0 : ℝ)) volume := by
    have h := Real.GammaIntegral_convergent (by linarith : 0 < α + 1)
    rwa [show (fun u : ℝ => Real.exp (-u) * u ^ ((α + 1) - 1)) =
      fun u : ℝ => Real.exp (-u) * u ^ α by ext u; rw [add_sub_cancel_right]] at h
  set Γ₀ : ℝ := ∫ u in Ioi (0 : ℝ), Real.exp (-u) * u ^ α
  have hΓ₀_nn : 0 ≤ Γ₀ := by
    refine setIntegral_nonneg measurableSet_Ioi fun u hu => ?_
    exact mul_nonneg (le_of_lt (Real.exp_pos _)) (Real.rpow_nonneg (le_of_lt hu) _)
  set C_mid : ℝ := (2 : ℝ) ^ (2 * M) * C1 * B_psi * C4
  have hCmid_pos : 0 < C_mid := by dsimp only [C_mid]; positivity
  set C_tail : ℝ := (2 : ℝ) ^ α * (2 : ℝ) ^ M * C4
  have hCtail_pos : 0 < C_tail := by dsimp only [C_tail]; positivity
  set C_far : ℝ := ((2 * Real.pi) ^ M)⁻¹ * (C_mid / ((M : ℝ) - α - 2) + C_tail * Γ₀) * (2 : ℝ) ^ (2 + α)
  have hCfar_pos : 0 < C_far := by positivity
  refine ⟨C_far, hCfar_pos, fun s hs => ?_⟩
  have hs_pos : 0 < |s| := by linarith
  have hs_ne : -s ≠ 0 := by
    intro h
    have : s = 0 := by linarith
    rw [this, abs_zero] at hs
    linarith
  have hshort : 1 / |s| < 1 := by rw [div_lt_iff₀ hs_pos]; linarith
  have hs_cmp2 : |s| ^ (-2 - α) ≤ (2 : ℝ) ^ (2 + α) * (1 + |s|) ^ (-2 - α) := by
    have h1s : 1 + |s| ≤ 2 * |s| := by linarith
    have hle := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < 1 + |s|) h1s (by linarith : -2 - α ≤ 0)
    rw [Real.mul_rpow (by norm_num) (le_of_lt hs_pos)] at hle
    have hmul := mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (2 + α))
    have hcancel : (2 : ℝ) ^ (2 + α) * ((2 : ℝ) ^ (-2 - α) * |s| ^ (-2 - α)) = |s| ^ (-2 - α) := by
      rw [← mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
        show (2 + α) + (-2 - α) = 0 by ring, Real.rpow_zero, one_mul]
    rwa [hcancel] at hmul
  -- Tail derivative bound on Ioi 1 for all k ≤ M
  have htail_der : ∀ k ≤ M, ∀ u ∈ Ioi (1 : ℝ),
      |iteratedDeriv k (gSmoothFar α s) u| ≤ C_tail * (Real.exp (-u) * u ^ α) := by
    intro k hk u hu
    have hu_pos : 0 < u := lt_trans one_pos hu
    have heq : gSmoothFar α s =ᶠ[nhds u] fun v => (-(2 : ℝ) ^ α) * (Real.exp (-v) * v ^ α) := by
      filter_upwards [isOpen_Ioi.mem_nhds hu] with v hv
      have hv_pos : 0 < v := lt_trans one_pos hv
      have hge2 : 2 ≤ |(|s| * v)| := by
        rw [abs_of_pos (mul_pos hs_pos hv_pos)]; nlinarith [hv.out]
      unfold gSmoothFar
      rw [if_pos hv_pos, zetaBump_eq_zero hge2, sub_zero, one_mul,
        psiGlobal_eq_neg_exp (by linarith [hv.out])]
      ring
    have hcd_prod : ContDiffOn ℝ (∞ : WithTop ℕ∞) (fun v : ℝ => Real.exp (-v) * v ^ α) (Ioi (1 : ℝ)) :=
      (Real.contDiff_exp.comp contDiff_neg).contDiffOn.mul
        (contDiffOn_rpow_pos contDiffOn_id fun _ hv => lt_trans one_pos hv)
    rw [eventuallyEq_iteratedDeriv k heq,
      iteratedDeriv_const_mul_on isOpen_Ioi (-(2 : ℝ) ^ α) k hcd_prod u hu,
      abs_mul, abs_neg, abs_of_pos (Real.rpow_pos_of_pos (by norm_num) _)]
    have hf_at : ContDiffAt ℝ k (fun v : ℝ => Real.exp (-v)) u :=
      (Real.contDiff_exp.comp contDiff_neg).contDiffAt.of_le (natCast_le_infty k)
    have hg_at : ContDiffAt ℝ k (fun v : ℝ => v ^ α) u :=
      ((contDiffOn_rpow_pos contDiffOn_id fun _ hv => hv).contDiffAt
        (isOpen_Ioi.mem_nhds hu_pos)).of_le (natCast_le_infty k)
    rw [iteratedDeriv_fun_mul hf_at hg_at]
    have hsum_bd : |∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) *
        iteratedDeriv i (fun v : ℝ => Real.exp (-v)) u * iteratedDeriv (k - i) (fun v : ℝ => v ^ α) u| ≤
        (2 : ℝ) ^ M * C4 * (Real.exp (-u) * u ^ α) := by
      calc |∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) *
              iteratedDeriv i (fun v : ℝ => Real.exp (-v)) u * iteratedDeriv (k - i) (fun v : ℝ => v ^ α) u|
          ≤ ∑ i ∈ Finset.range (k + 1), |(k.choose i : ℝ) *
              iteratedDeriv i (fun v : ℝ => Real.exp (-v)) u * iteratedDeriv (k - i) (fun v : ℝ => v ^ α) u| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * (C4 * (Real.exp (-u) * u ^ α)) := by
            refine Finset.sum_le_sum fun i hi => ?_
            rw [abs_mul, abs_mul, Nat.abs_cast, iteratedDeriv_exp_neg i u, abs_mul, abs_pow,
              abs_neg, abs_one, one_pow, one_mul, abs_of_pos (Real.exp_pos _)]
            have hki : k - i ≤ M := le_trans (Nat.sub_le k i) hk
            have h4 := hbd4 (k - i) hki u hu_pos
            have hpow_le : u ^ (α - ((k - i : ℕ) : ℝ)) ≤ u ^ α :=
              Real.rpow_le_rpow_of_exponent_le (le_of_lt hu) (by linarith [Nat.cast_nonneg (α := ℝ) (k - i)])
            have hprod : Real.exp (-u) * |iteratedDeriv (k - i) (fun v : ℝ => v ^ α) u| ≤
                C4 * (Real.exp (-u) * u ^ α) := by
              calc Real.exp (-u) * |iteratedDeriv (k - i) (fun v : ℝ => v ^ α) u|
                  ≤ Real.exp (-u) * (C4 * u ^ (α - ((k - i : ℕ) : ℝ))) :=
                    mul_le_mul_of_nonneg_left h4 (le_of_lt (Real.exp_pos _))
                _ ≤ Real.exp (-u) * (C4 * u ^ α) :=
                    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow_le (le_of_lt hC4))
                      (le_of_lt (Real.exp_pos _))
                _ = C4 * (Real.exp (-u) * u ^ α) := by ring
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left hprod (Nat.cast_nonneg _)
        _ = (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ)) * (C4 * (Real.exp (-u) * u ^ α)) := by
            rw [← Finset.sum_mul]
        _ ≤ (2 : ℝ) ^ M * C4 * (Real.exp (-u) * u ^ α) := by
            have hch : (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ)) = (2 : ℝ) ^ k := by
              exact_mod_cast Nat.sum_range_choose k
            rw [hch, mul_assoc]
            exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hk)
              (mul_nonneg (le_of_lt hC4) (mul_nonneg (le_of_lt (Real.exp_pos _)) (Real.rpow_nonneg (le_of_lt hu_pos) _)))
    calc (2 : ℝ) ^ α * |∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) *
            iteratedDeriv i (fun v : ℝ => Real.exp (-v)) u * iteratedDeriv (k - i) (fun v : ℝ => v ^ α) u|
        ≤ (2 : ℝ) ^ α * ((2 : ℝ) ^ M * C4 * (Real.exp (-u) * u ^ α)) :=
          mul_le_mul_of_nonneg_left hsum_bd (by positivity)
      _ = C_tail * (Real.exp (-u) * u ^ α) := by simp only [C_tail]; ring
  -- Mid derivative bound on Icc (1/|s|) 1 for order M
  have hmid_der : ∀ u ∈ Icc (1 / |s|) 1,
      |iteratedDeriv M (gSmoothFar α s) u| ≤ C_mid * u ^ (1 + α - (M : ℝ)) := by
    intro u hu
    have hu_pos : 0 < u := lt_of_lt_of_le (div_pos one_pos hs_pos) hu.1
    set f1 : ℝ → ℝ := fun v => 1 - zetaBump (|s| * v)
    set f2 : ℝ → ℝ := psiGlobal α
    set f3 : ℝ → ℝ := fun v => v ^ α
    have hcd1 : ContDiffOn ℝ (∞ : WithTop ℕ∞) f1 (Ioi (0 : ℝ)) :=
      (contDiff_const.sub (zetaBump.contDiff.comp (contDiff_const.mul contDiff_id))).contDiffOn
    have hcd2 : ContDiffOn ℝ (∞ : WithTop ℕ∞) f2 (Ioi (0 : ℝ)) := (contDiff_psiGlobal α).contDiffOn
    have hcd3 : ContDiffOn ℝ (∞ : WithTop ℕ∞) f3 (Ioi (0 : ℝ)) :=
      contDiffOn_rpow_pos contDiffOn_id fun _ hv => hv
    have heq : gSmoothFar α s =ᶠ[nhds u] fun v => (f1 v * f2 v) * f3 v := by
      filter_upwards [isOpen_Ioi.mem_nhds hu_pos] with v hv
      unfold gSmoothFar; rw [if_pos hv.out]
    rw [eventuallyEq_iteratedDeriv M heq]
    have hf1 : ∀ i ≤ M, |iteratedDeriv i f1 u| ≤ C1 * u ^ ((0 : ℝ) - (i : ℝ)) := fun i hi => by
      rw [zero_sub]; exact hbd1 i hi s (by linarith) u hu_pos
    have hf2 : ∀ i ≤ M, |iteratedDeriv i f2 u| ≤ B_psi * u ^ ((1 : ℝ) - (i : ℝ)) := by
      intro i hi
      cases i with
      | zero =>
        rw [iteratedDeriv_zero, Nat.cast_zero, sub_zero, Real.rpow_one]
        exact le_trans (hpsi_lin u ⟨le_of_lt hu_pos, hu.2⟩)
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (le_of_lt hu_pos))
      | succ k =>
        have h1_le : (1 : ℝ) ≤ u ^ ((1 : ℝ) - ((k + 1 : ℕ) : ℝ)) := by
          have hexp : (1 : ℝ) - ((k + 1 : ℕ) : ℝ) ≤ 0 := by
            push_cast; linarith [Nat.cast_nonneg (α := ℝ) k]
          calc (1 : ℝ) = (1 : ℝ) ^ ((1 : ℝ) - ((k + 1 : ℕ) : ℝ)) := (Real.one_rpow _).symm
            _ ≤ u ^ ((1 : ℝ) - ((k + 1 : ℕ) : ℝ)) := Real.rpow_le_rpow_of_nonpos hu_pos hu.2 hexp
        calc |iteratedDeriv (k + 1) f2 u|
            ≤ Bpsi (k + 1) := hBpsi (k + 1) u ⟨le_of_lt hu_pos, hu.2⟩
          _ ≤ B_psi := hBpsi_le (k + 1) hi
          _ = B_psi * 1 := (mul_one _).symm
          _ ≤ B_psi * u ^ ((1 : ℝ) - ((k + 1 : ℕ) : ℝ)) := mul_le_mul_of_nonneg_left h1_le (le_of_lt hBpsi_pos)
    have hf3 : ∀ i ≤ M, |iteratedDeriv i f3 u| ≤ C4 * u ^ (α - (i : ℝ)) := fun i hi =>
      hbd4 i hi u hu_pos
    have h12 : ∀ j ≤ M, |iteratedDeriv j (fun v => f1 v * f2 v) u| ≤
        ((2 : ℝ) ^ M * C1 * B_psi) * u ^ ((1 : ℝ) - (j : ℝ)) := by
      intro j hj
      have hb := iteratedDeriv_mul_bound_of_rpow isOpen_Ioi hcd1 hcd2 hu_pos hu_pos
        (le_of_lt hC1) (le_of_lt hBpsi_pos) (fun i hi => hf1 i (le_trans hi hj))
        (fun i hi => hf2 i (le_trans hi hj))
      rw [zero_add] at hb
      have h2le : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ M := pow_le_pow_right₀ (by norm_num) hj
      exact le_trans hb (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2le (le_of_lt hC1)) (le_of_lt hBpsi_pos))
        (Real.rpow_nonneg (le_of_lt hu_pos) _))
    have h123 := iteratedDeriv_mul_bound_of_rpow isOpen_Ioi (hcd1.mul hcd2) hcd3 hu_pos hu_pos
      (by positivity) (le_of_lt hC4) h12 hf3
    have hpow2 : (2 : ℝ) ^ M * (2 : ℝ) ^ M = (2 : ℝ) ^ (2 * M) := by rw [← pow_add]; congr 1; omega
    calc |iteratedDeriv M (fun v => (f1 v * f2 v) * f3 v) u|
        ≤ ((2 : ℝ) ^ M * ((2 : ℝ) ^ M * C1 * B_psi) * C4) * u ^ ((1 + α) - (M : ℝ)) := h123
      _ = ((2 : ℝ) ^ M * (2 : ℝ) ^ M) * C1 * B_psi * C4 * u ^ (1 + α - (M : ℝ)) := by ring
      _ = C_mid * u ^ (1 + α - (M : ℝ)) := by rw [hpow2]
  -- Far piece bound via M-fold improper IBP on Ioi 0
  set gC : ℝ → ℂ := fun u => (gSmoothFar α s u : ℂ)
  have hgR_cd : ContDiff ℝ (∞ : WithTop ℕ∞) (gSmoothFar α s) := contDiff_gSmoothFar α hs
  have hgC_cd : ContDiff ℝ (∞ : WithTop ℕ∞) gC := Complex.ofRealCLM.contDiff.comp hgR_cd
  have hnorm_der : ∀ k (u : ℝ), ‖iteratedDeriv k gC u‖ = |iteratedDeriv k (gSmoothFar α s) u| := by
    intro k u
    rw [show gC = fun y => (gSmoothFar α s y : ℂ) from rfl,
      iteratedDeriv_ofReal_on isOpen_univ k hgR_cd.contDiffOn u (mem_univ u),
      Complex.norm_real, Real.norm_eq_abs]
  have hvan : ∀ k < M, iteratedDeriv k gC 0 = 0 := by
    intro k _
    refine iteratedDeriv_zero_of_eventuallyEq_zero ?_ k
    filter_upwards [isOpen_Iio.mem_nhds (div_pos one_pos hs_pos : (0 : ℝ) ∈ Iio (1 / |s|))] with u hu
    simp [gC, gSmoothFar_eq_zero_of_lt_inv hs_pos hu.out]
  have hint_k : ∀ k ≤ M, IntegrableOn (iteratedDeriv k gC) (Ioi (0 : ℝ)) volume := by
    intro k hk
    rw [hIoi_split]
    refine IntegrableOn.union ?_ ?_
    · exact (contDiff_infty_iteratedDeriv k hgC_cd).continuous.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    · refine ((hG_int.mono_set (fun _ hu => lt_trans one_pos hu)).const_mul C_tail).mono'
        (contDiff_infty_iteratedDeriv k hgC_cd).continuous.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      rw [hnorm_der k u]
      exact htail_der k hk u hu
  have htend_k : ∀ k < M, Filter.Tendsto (iteratedDeriv k gC) Filter.atTop (nhds 0) := by
    intro k hk
    have hbd : ∀ᶠ u : ℝ in Filter.atTop, ‖iteratedDeriv k gC u‖ ≤ C_tail * (u ^ α * Real.exp (-u)) := by
      filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with u hu
      rw [hnorm_der k u, mul_comm (u ^ α)]
      exact htail_der k (le_of_lt hk) u hu
    have hlim : Filter.Tendsto (fun u : ℝ => C_tail * (u ^ α * Real.exp (-u))) Filter.atTop (nhds 0) := by
      simpa using (tendsto_rpow_mul_exp_neg_atTop α).const_mul C_tail
    exact squeeze_zero_norm' hbd hlim
  have hibp := integral_Ioi_ePhase_ibp hs_ne M hgC_cd hvan hint_k htend_k
  have hfar_bd : ‖∫ u in Ioi (0 : ℝ), gC u * ePhase ((-s) * u)‖ ≤ C_far * (1 + |s|) ^ (-2 - α) := by
    rw [hibp, norm_mul, norm_pow, norm_neg, norm_inv]
    have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
    have hnorm_c : ‖(2 * (Real.pi : ℂ) * Complex.I * ((-s : ℝ) : ℂ))‖ = 2 * Real.pi * |s| := by
      rw [norm_mul, norm_mul, norm_mul, h2, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos Real.pi_pos, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_neg]
    rw [hnorm_c, inv_pow]
    have hint_norm_M : IntegrableOn (fun u => |iteratedDeriv M (gSmoothFar α s) u|) (Ioi (0 : ℝ)) volume := by
      have h := (hint_k M le_rfl).norm
      simp_rw [hnorm_der M] at h
      exact h
    have hnorm_int : ‖∫ u in Ioi (0 : ℝ), iteratedDeriv M gC u * ePhase ((-s) * u)‖ ≤
        ∫ u in Ioi (0 : ℝ), |iteratedDeriv M (gSmoothFar α s) u| := by
      refine norm_integral_le_of_norm_le hint_norm_M ?_
      filter_upwards with u
      rw [norm_mul, norm_ePhase, mul_one, hnorm_der M u]
    have hsplit_int : ∫ u in Ioi (0 : ℝ), |iteratedDeriv M (gSmoothFar α s) u| =
        (∫ u in Ioc (0 : ℝ) 1, |iteratedDeriv M (gSmoothFar α s) u|) +
        (∫ u in Ioi (1 : ℝ), |iteratedDeriv M (gSmoothFar α s) u|) := by
      have hint1 : Integrable ((Ioc (0 : ℝ) 1).indicator (fun u => |iteratedDeriv M (gSmoothFar α s) u|)) volume :=
        (integrable_indicator_iff measurableSet_Ioc).mpr
          (hint_norm_M.mono_set (show Ioc (0 : ℝ) 1 ⊆ Ioi (0 : ℝ) from fun _ h => h.1))
      have hint2 : Integrable ((Ioi (1 : ℝ)).indicator (fun u => |iteratedDeriv M (gSmoothFar α s) u|)) volume :=
        (integrable_indicator_iff measurableSet_Ioi).mpr
          (hint_norm_M.mono_set (show Ioi (1 : ℝ) ⊆ Ioi (0 : ℝ) from fun _ h => lt_trans one_pos h))
      rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioc,
        ← integral_indicator measurableSet_Ioi, ← integral_add hint1 hint2]
      congr 1; ext u
      by_cases hu0 : 0 < u
      · rw [Set.indicator_of_mem (hu0 : u ∈ Ioi (0 : ℝ))]
        by_cases hu1 : u ≤ 1
        · have hmem1 : u ∈ Ioc (0 : ℝ) 1 := ⟨hu0, hu1⟩
          have hnot2 : u ∉ Ioi (1 : ℝ) := not_lt.mpr hu1
          rw [Set.indicator_of_mem hmem1, Set.indicator_of_notMem hnot2, add_zero]
        · push_neg at hu1
          have hnot1 : u ∉ Ioc (0 : ℝ) 1 := fun h => not_le_of_gt hu1 h.2
          have hmem2 : u ∈ Ioi (1 : ℝ) := hu1
          rw [Set.indicator_of_notMem hnot1, Set.indicator_of_mem hmem2, zero_add]
      · have hnot0 : u ∉ Ioi (0 : ℝ) := hu0
        have hnot1 : u ∉ Ioc (0 : ℝ) 1 := fun h => hu0 h.1
        have hnot2 : u ∉ Ioi (1 : ℝ) := fun h => hu0 (lt_trans one_pos h)
        rw [Set.indicator_of_notMem hnot0, Set.indicator_of_notMem hnot1,
          Set.indicator_of_notMem hnot2, add_zero]
    have hpart1 : ∫ u in Ioc (0 : ℝ) 1, |iteratedDeriv M (gSmoothFar α s) u| ≤
        C_mid * ((1 / |s|) ^ (1 + α - (M : ℝ) + 1) / ((M : ℝ) - α - 2)) := by
      have hred : ∫ u in Ioc (0 : ℝ) 1, |iteratedDeriv M (gSmoothFar α s) u| =
          ∫ u in (1 / |s|)..(1 : ℝ), |iteratedDeriv M (gSmoothFar α s) u| := by
        rw [intervalIntegral.integral_of_le (le_of_lt hshort),
          ← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
        refine integral_congr_ae ?_
        have hne : ∀ᵐ u ∂volume, u ≠ 1 / |s| := by rw [ae_iff]; simp
        filter_upwards [hne] with u hu_ne
        by_cases hu : u ∈ Ioc (1 / |s|) 1
        · rw [Set.indicator_of_mem (⟨lt_trans (div_pos one_pos hs_pos) hu.1, hu.2⟩ : u ∈ Ioc (0 : ℝ) 1),
            Set.indicator_of_mem hu]
        · rw [Set.indicator_of_notMem hu]
          by_cases hu1 : u ∈ Ioc (0 : ℝ) 1
          · rw [Set.indicator_of_mem hu1]
            have hlt : u < 1 / |s| := by
              by_contra hge; push_neg at hge
              exact hu ⟨lt_of_le_of_ne hge hu_ne.symm, hu1.2⟩
            have h0 : iteratedDeriv M (gSmoothFar α s) u = 0 := by
              refine iteratedDeriv_zero_of_eventuallyEq_zero ?_ M
              filter_upwards [isOpen_Iio.mem_nhds hlt] with v hv
              exact gSmoothFar_eq_zero_of_lt_inv hs_pos hv
            rw [h0, abs_zero]
          · rw [Set.indicator_of_notMem hu1]
      rw [hred]
      have hcont : Continuous (fun u => |iteratedDeriv M (gSmoothFar α s) u|) :=
        (contDiff_infty_iteratedDeriv M hgR_cd).continuous.abs
      have hint_rhs : IntervalIntegrable (fun u : ℝ => C_mid * u ^ (1 + α - (M : ℝ))) volume (1 / |s|) 1 := by
        refine ContinuousOn.intervalIntegrable ?_
        rw [uIcc_of_le (le_of_lt hshort)]
        exact continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id fun u hu =>
          Or.inl (ne_of_gt (lt_of_lt_of_le (div_pos one_pos hs_pos) hu.1)))
      calc ∫ u in (1 / |s|)..(1 : ℝ), |iteratedDeriv M (gSmoothFar α s) u|
          ≤ ∫ u in (1 / |s|)..(1 : ℝ), C_mid * u ^ (1 + α - (M : ℝ)) :=
            intervalIntegral.integral_mono_on (le_of_lt hshort) (hcont.intervalIntegrable _ _) hint_rhs hmid_der
        _ = C_mid * ∫ u in (1 / |s|)..(1 : ℝ), u ^ (1 + α - (M : ℝ)) := intervalIntegral.integral_const_mul _ _
        _ ≤ C_mid * ((1 / |s|) ^ (1 + α - (M : ℝ) + 1) / ((M : ℝ) - α - 2)) := by
            have h1 := integral_rpow_le_of_lt_neg_one (div_pos one_pos hs_pos) (le_of_lt hshort) hαM_lt
            rw [show -(1 + α - (M : ℝ) + 1) = (M : ℝ) - α - 2 by ring] at h1
            exact mul_le_mul_of_nonneg_left h1 (by positivity)
    have hpart2 : ∫ u in Ioi (1 : ℝ), |iteratedDeriv M (gSmoothFar α s) u| ≤ C_tail * Γ₀ := by
      calc ∫ u in Ioi (1 : ℝ), |iteratedDeriv M (gSmoothFar α s) u|
          ≤ ∫ u in Ioi (1 : ℝ), C_tail * (Real.exp (-u) * u ^ α) :=
            setIntegral_mono_on (hint_norm_M.mono_set fun _ h => lt_trans one_pos h)
              ((hG_int.mono_set fun _ h => lt_trans one_pos h).const_mul C_tail)
              measurableSet_Ioi (htail_der M le_rfl)
        _ = C_tail * ∫ u in Ioi (1 : ℝ), Real.exp (-u) * u ^ α := integral_const_mul _ _
        _ ≤ C_tail * Γ₀ := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            dsimp only [Γ₀]
            rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
            refine integral_mono
              ((integrable_indicator_iff measurableSet_Ioi).mpr (hG_int.mono_set fun _ h => lt_trans one_pos h))
              ((integrable_indicator_iff measurableSet_Ioi).mpr hG_int) fun u => ?_
            by_cases hu : u ∈ Ioi (1 : ℝ)
            · have hu0 : u ∈ Ioi (0 : ℝ) := lt_trans one_pos hu
              simp only [Set.indicator_of_mem hu, Set.indicator_of_mem hu0, le_refl]
            · rw [Set.indicator_of_notMem hu]
              by_cases hu0 : u ∈ Ioi (0 : ℝ)
              · rw [Set.indicator_of_mem hu0]
                exact mul_nonneg (le_of_lt (Real.exp_pos _)) (Real.rpow_nonneg (le_of_lt hu0) _)
              · simp only [Set.indicator_of_notMem hu0, le_refl]
    have h_inv_pow : (|s| ^ M)⁻¹ * (1 / |s|) ^ (1 + α - (M : ℝ) + 1) = |s| ^ (-2 - α) := by
      rw [one_div |s|, Real.inv_rpow (le_of_lt hs_pos), ← Real.rpow_neg (le_of_lt hs_pos),
        ← Real.rpow_natCast |s| M, ← Real.rpow_neg (le_of_lt hs_pos), ← Real.rpow_add hs_pos]
      congr 1; ring
    have h_inv_M : (|s| ^ M)⁻¹ ≤ |s| ^ (-2 - α) := by
      rw [← Real.rpow_natCast |s| M, ← Real.rpow_neg (le_of_lt hs_pos)]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    calc ((2 * Real.pi * |s|) ^ M)⁻¹ * ‖∫ u in Ioi (0 : ℝ), iteratedDeriv M gC u * ePhase ((-s) * u)‖
        ≤ ((2 * Real.pi * |s|) ^ M)⁻¹ *
            (C_mid * ((1 / |s|) ^ (1 + α - (M : ℝ) + 1) / ((M : ℝ) - α - 2)) + C_tail * Γ₀) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact le_trans hnorm_int (by rw [hsplit_int]; exact add_le_add hpart1 hpart2)
      _ = ((2 * Real.pi) ^ M)⁻¹ * ((C_mid / ((M : ℝ) - α - 2)) *
            ((|s| ^ M)⁻¹ * (1 / |s|) ^ (1 + α - (M : ℝ) + 1)) + (C_tail * Γ₀) * (|s| ^ M)⁻¹) := by
          rw [mul_pow, mul_inv]; ring
      _ ≤ ((2 * Real.pi) ^ M)⁻¹ * ((C_mid / ((M : ℝ) - α - 2)) * |s| ^ (-2 - α) +
            (C_tail * Γ₀) * |s| ^ (-2 - α)) := by
          rw [h_inv_pow]
          exact mul_le_mul_of_nonneg_left
            (add_le_add le_rfl (mul_le_mul_of_nonneg_left h_inv_M (mul_nonneg (by positivity) hΓ₀_nn)))
            (by positivity)
      _ = ((2 * Real.pi) ^ M)⁻¹ * (C_mid / ((M : ℝ) - α - 2) + C_tail * Γ₀) * |s| ^ (-2 - α) := by ring
      _ ≤ ((2 * Real.pi) ^ M)⁻¹ * (C_mid / ((M : ℝ) - α - 2) + C_tail * Γ₀) *
            ((2 : ℝ) ^ (2 + α) * (1 + |s|) ^ (-2 - α)) :=
          mul_le_mul_of_nonneg_left hs_cmp2 (mul_nonneg (by positivity) (add_nonneg (by positivity) (mul_nonneg (by positivity) hΓ₀_nn)))
      _ = C_far * (1 + |s|) ^ (-2 - α) := by simp only [C_far]; ring
  have hF_far_int : IntegrableOn (fun u => gC u * ePhase ((-s) * u)) (Ioi (0 : ℝ)) volume := by
    have hg0 : IntegrableOn gC (Ioi (0 : ℝ)) volume := by
      simpa [iteratedDeriv_zero] using hint_k 0 (Nat.zero_le M)
    refine hg0.norm.mono' (hgC_cd.continuous.mul (continuous_ePhase_mul (-s))).aestronglyMeasurable ?_
    filter_upwards with u
    rw [norm_mul, norm_ePhase, mul_one]
  exact ⟨hF_far_int, hfar_bd⟩

private lemma kappa1D_lower_smooth_diff_bound
    {d : ℕ} (hd : 3 ≤ d) {p : ℝ} (hp1 : 1 < p) (hpc : p < pCrit d) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℝ, 100 ≤ |s| →
      ‖∫ u in Ioi (0 : ℝ),
        (((bumpReal (1 - u) * (2 - u) ^ alphaBR d p - (2 : ℝ) ^ alphaBR d p * Real.exp (-u)) *
          u ^ alphaBR d p : ℝ) : ℂ) * ePhase ((-s) * u)‖ ≤
        C * (1 + |s|) ^ (-2 - alphaBR d p) := by
  set α := alphaBR d p
  have hα : 0 < α := alphaBR_pos hd hp1 hpc
  obtain ⟨B₁, hB₁, hpsi_lin⟩ := abs_psiGlobal_le_mul α
  obtain ⟨C_far, hCfar_pos, hfar_all⟩ := kappa1D_lower_smooth_diff_far_bound hd hp1 hpc
  set C_near : ℝ := B₁ * (2 : ℝ) ^ (2 + α) * (2 : ℝ) ^ (2 + α)
  have hCnear_pos : 0 < C_near := by positivity
  refine ⟨C_near + C_far, by positivity, fun s hs => ?_⟩
  have hs_pos : 0 < |s| := by linarith
  have hs_cmp2 : |s| ^ (-2 - α) ≤ (2 : ℝ) ^ (2 + α) * (1 + |s|) ^ (-2 - α) := by
    have h1s : 1 + |s| ≤ 2 * |s| := by linarith
    have hle := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < 1 + |s|) h1s (by linarith : -2 - α ≤ 0)
    rw [Real.mul_rpow (by norm_num) (le_of_lt hs_pos)] at hle
    have hmul := mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (2 + α))
    have hcancel : (2 : ℝ) ^ (2 + α) * ((2 : ℝ) ^ (-2 - α) * |s| ^ (-2 - α)) = |s| ^ (-2 - α) := by
      rw [← mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
        show (2 + α) + (-2 - α) = 0 by ring, Real.rpow_zero, one_mul]
    rwa [hcancel] at hmul
  set gC : ℝ → ℂ := fun u => (gSmoothFar α s u : ℂ)
  have hF_far_int : IntegrableOn (fun u => gC u * ePhase ((-s) * u)) (Ioi (0 : ℝ)) volume :=
    (hfar_all s hs).1
  have hfar_bd : ‖∫ u in Ioi (0 : ℝ), gC u * ePhase ((-s) * u)‖ ≤ C_far * (1 + |s|) ^ (-2 - α) :=
    (hfar_all s hs).2
  -- Near piece bound on Ioi 0
  set F_near : ℝ → ℂ := fun u =>
    ((zetaBump (|s| * u) * psiGlobal α u * u ^ α : ℝ) : ℂ) * ePhase ((-s) * u)
  set B_n : ℝ := B₁ * (2 / |s|) ^ (1 + α)
  have hBn_nn : 0 ≤ B_n := by positivity
  have hnear_dom : Integrable ((Ioc (0 : ℝ) (2 / |s|)).indicator (fun _ => B_n))
      (volume.restrict (Ioi (0 : ℝ))) := by
    rw [integrable_indicator_iff measurableSet_Ioc]
    refine integrableOn_const (ne_of_lt ?_)
    calc volume.restrict (Ioi (0 : ℝ)) (Ioc (0 : ℝ) (2 / |s|))
        ≤ volume (Ioc (0 : ℝ) (2 / |s|)) := Measure.restrict_apply_le _ _
      _ < ⊤ := by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top
  have hnear_pt : ∀ u ∈ Ioi (0 : ℝ), ‖F_near u‖ ≤ (Ioc (0 : ℝ) (2 / |s|)).indicator (fun _ => B_n) u := by
    intro u hu
    simp only [F_near, norm_mul, norm_ePhase, mul_one, Complex.norm_real, Real.norm_eq_abs]
    by_cases hu2 : u ≤ 2 / |s|
    · have hmem : u ∈ Ioc (0 : ℝ) (2 / |s|) := ⟨hu, hu2⟩
      rw [Set.indicator_of_mem hmem,
        abs_of_nonneg zetaBump.nonneg, abs_of_nonneg (Real.rpow_nonneg (le_of_lt hu) _)]
      have hu1 : u ≤ 1 := le_trans hu2 (by rw [div_le_iff₀ hs_pos]; linarith)
      have hpsi_u := hpsi_lin u ⟨le_of_lt hu, hu1⟩
      have hzb : zetaBump (|s| * u) ≤ 1 := zetaBump.le_one
      have h1 : zetaBump (|s| * u) * |psiGlobal α u| ≤ B₁ * u := by
        nlinarith [zetaBump.nonneg (x := |s| * u), abs_nonneg (psiGlobal α u)]
      have hpow : u * u ^ α ≤ (2 / |s|) ^ (1 + α) := by
        rw [show u * u ^ α = u ^ (1 + α) by rw [Real.rpow_add hu, Real.rpow_one]]
        exact Real.rpow_le_rpow (le_of_lt hu) hu2 (by linarith)
      calc zetaBump (|s| * u) * |psiGlobal α u| * u ^ α
          ≤ (B₁ * u) * u ^ α := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg (le_of_lt hu) _)
        _ = B₁ * (u * u ^ α) := by ring
        _ ≤ B₁ * (2 / |s|) ^ (1 + α) := mul_le_mul_of_nonneg_left hpow (le_of_lt hB₁)
    · push_neg at hu2
      have hnot : u ∉ Ioc (0 : ℝ) (2 / |s|) := fun h => not_le_of_gt hu2 h.2
      rw [Set.indicator_of_notMem hnot]
      have hge2 : 2 ≤ |(|s| * u)| := by
        rw [abs_of_pos (mul_pos hs_pos hu)]
        have := mul_lt_mul_of_pos_left hu2 hs_pos
        rw [mul_div_cancel₀ _ (ne_of_gt hs_pos)] at this
        exact le_of_lt this
      rw [zetaBump_eq_zero hge2]; simp
  have hnear_meas : Measurable F_near :=
    (Complex.continuous_ofReal.measurable.comp
      ((((zetaBump.contDiff : ContDiff ℝ (∞ : WithTop ℕ∞) zetaBump).continuous.comp
        (continuous_const.mul continuous_id)).measurable.mul
        (contDiff_psiGlobal α).continuous.measurable).mul (continuous_id.measurable.pow_const α))).mul
      (continuous_ePhase_mul (-s)).measurable
  have hF_near_int : IntegrableOn F_near (Ioi (0 : ℝ)) volume := by
    refine hnear_dom.mono' hnear_meas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    exact hnear_pt u hu
  have hnear_bd : ‖∫ u in Ioi (0 : ℝ), F_near u‖ ≤ C_near * (1 + |s|) ^ (-2 - α) := by
    have h1 : ‖∫ u in Ioi (0 : ℝ), F_near u‖ ≤ (2 / |s|) * B_n := by
      calc ‖∫ u in Ioi (0 : ℝ), F_near u‖
          ≤ ∫ u in Ioi (0 : ℝ), (Ioc (0 : ℝ) (2 / |s|)).indicator (fun _ => B_n) u := by
            refine norm_integral_le_of_norm_le hnear_dom ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
            exact hnear_pt u hu
        _ = B_n * (volume.restrict (Ioi (0 : ℝ))).real (Ioc (0 : ℝ) (2 / |s|)) := by
            rw [integral_indicator measurableSet_Ioc, setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ B_n * (2 / |s|) := by
            refine mul_le_mul_of_nonneg_left ?_ hBn_nn
            dsimp only [Measure.real]
            have hvol : volume.restrict (Ioi (0 : ℝ)) (Ioc (0 : ℝ) (2 / |s|)) ≤ ENNReal.ofReal (2 / |s|) :=
              le_trans (Measure.restrict_apply_le _ _) (by rw [Real.volume_Ioc, sub_zero])
            exact ENNReal.toReal_le_of_le_ofReal (by positivity) hvol
        _ = (2 / |s|) * B_n := mul_comm _ _
    have hpow : (2 / |s|) * (2 / |s|) ^ (1 + α) = (2 : ℝ) ^ (2 + α) * |s| ^ (-2 - α) := by
      have h2s : 0 < 2 / |s| := by positivity
      have hmul_pow : (2 / |s|) * (2 / |s|) ^ (1 + α) = (2 / |s|) ^ (2 + α) := by
        calc (2 / |s|) * (2 / |s|) ^ (1 + α)
            = (2 / |s|) ^ (1 : ℝ) * (2 / |s|) ^ (1 + α) := by rw [Real.rpow_one]
          _ = (2 / |s|) ^ (1 + (1 + α)) := (Real.rpow_add h2s _ _).symm
          _ = (2 / |s|) ^ (2 + α) := by congr 1; ring
      rw [hmul_pow,
        div_eq_mul_inv, Real.mul_rpow (by norm_num) (inv_nonneg.mpr (le_of_lt hs_pos)),
        Real.inv_rpow (le_of_lt hs_pos), ← Real.rpow_neg (le_of_lt hs_pos),
        show -(2 + α) = -2 - α by ring]
    calc ‖∫ u in Ioi (0 : ℝ), F_near u‖
        ≤ (2 / |s|) * B_n := h1
      _ = B₁ * ((2 / |s|) * (2 / |s|) ^ (1 + α)) := by simp only [B_n]; ring
      _ = B₁ * (2 : ℝ) ^ (2 + α) * |s| ^ (-2 - α) := by rw [hpow]; ring
      _ ≤ B₁ * (2 : ℝ) ^ (2 + α) * ((2 : ℝ) ^ (2 + α) * (1 + |s|) ^ (-2 - α)) :=
          mul_le_mul_of_nonneg_left hs_cmp2 (by positivity)
      _ = C_near * (1 + |s|) ^ (-2 - α) := by simp only [C_near]; ring
  -- Combine near + far on Ioi 0
  have hsplit : ∫ u in Ioi (0 : ℝ),
      (((bumpReal (1 - u) * (2 - u) ^ α - (2 : ℝ) ^ α * Real.exp (-u)) * u ^ α : ℝ) : ℂ) *
        ePhase ((-s) * u) =
      (∫ u in Ioi (0 : ℝ), F_near u) + (∫ u in Ioi (0 : ℝ), gC u * ePhase ((-s) * u)) := by
    rw [← integral_add hF_near_int hF_far_int]
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
    simp only [F_near, gC, gSmoothFar]
    rw [if_pos hu.out, ← psiGlobal_eq_on_Ioi α hu.out]
    push_cast; ring
  rw [hsplit]
  calc ‖(∫ u in Ioi (0 : ℝ), F_near u) + (∫ u in Ioi (0 : ℝ), gC u * ePhase ((-s) * u))‖
      ≤ ‖∫ u in Ioi (0 : ℝ), F_near u‖ + ‖∫ u in Ioi (0 : ℝ), gC u * ePhase ((-s) * u)‖ :=
        norm_add_le _ _
    _ ≤ C_near * (1 + |s|) ^ (-2 - α) + C_far * (1 + |s|) ^ (-2 - α) := add_le_add hnear_bd hfar_bd
    _ = (C_near + C_far) * (1 + |s|) ^ (-2 - α) := by ring

private lemma kappa1D_lower_bound
    {d : ℕ} (hd : 3 ≤ d) {p : ℝ} (hp1 : 1 < p) (hpc : p < pCrit d) (b : ℝ) :
    ∃ c S₀ : ℝ, 0 < c ∧ 1 ≤ S₀ ∧ ∀ s : ℝ, S₀ ≤ |s| →
      c * (1 + |s|) ^ (-1 - alphaBR d p) * (Real.log (Real.exp 1 + |s|)) ^ (-b) ≤
        ‖kappa1D bumpPhi (dampedBochnerRiesz d p b) 1 s‖ := by
  set α := alphaBR d p
  have hα : 0 < α := alphaBR_pos hd hp1 hpc
  obtain ⟨cΓ, hcΓ, hlap⟩ := laplace_rpow_norm_lower_bound hα
  obtain ⟨C₁, hC₁, hlog_diff⟩ := kappa1D_lower_log_diff_bound hd hp1 hpc b
  obtain ⟨C₂, hC₂, hsm_diff⟩ := kappa1D_lower_smooth_diff_bound hd hp1 hpc
  set c_main : ℝ := (2 : ℝ) ^ α * cΓ
  have hcmain : 0 < c_main := mul_pos (Real.rpow_pos_of_pos (by norm_num) _) hcΓ
  set S₀ : ℝ := max 100 (max (Real.exp (4 * C₁ / c_main)) (4 * C₂ / c_main))
  have hS₀_ge100 : 100 ≤ S₀ := le_max_left _ _
  refine ⟨c_main / 2, S₀, half_pos hcmain, by linarith, fun s hs => ?_⟩
  have hs100 : 100 ≤ |s| := le_trans hS₀_ge100 hs
  set Ls : ℝ := Real.log (Real.exp 1 + |s|)
  have hLs_ge1 : 1 ≤ Ls := log_exp_add_ge_one (abs_nonneg s)
  have hLs_pos : 0 < Ls := by linarith
  -- Change of variables at t = 1
  have hcov := kappa1D_mid_t_change_of_vars d p b (t := 1) (by norm_num) (by norm_num) s
  simp only [div_one, one_mul, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at hcov
  change kappa1D bumpPhi (dampedBochnerRiesz d p b) 1 s =
    ePhase s * ∫ u in Ioc (0 : ℝ) (1 / 2 : ℝ),
      ((bumpReal (1 - u) * (2 - u) ^ α * u ^ α * (logFunc 1 u) ^ (-b) : ℝ) : ℂ) * ePhase ((-s) * u) at hcov
  -- Define the three pieces
  set J : ℂ := ∫ u in Ioi (0 : ℝ), ((Real.exp (-u) * u ^ α : ℝ) : ℂ) * ePhase ((-s) * u)
  set D₁ : ℂ := ∫ u in Ioc (0 : ℝ) (1 / 2 : ℝ),
    ((bumpReal (1 - u) * (2 - u) ^ α * u ^ α * ((logFunc 1 u) ^ (-b) - Ls ^ (-b)) : ℝ) : ℂ) *
      ePhase ((-s) * u)
  set D₂ : ℂ := ∫ u in Ioi (0 : ℝ),
    (((bumpReal (1 - u) * (2 - u) ^ α - (2 : ℝ) ^ α * Real.exp (-u)) * u ^ α : ℝ) : ℂ) *
      ePhase ((-s) * u)
  -- Integrability on Ioi 0
  have hJ_int : IntegrableOn
      (fun u : ℝ => ((Real.exp (-u) * u ^ α : ℝ) : ℂ) * ePhase ((-s) * u)) (Ioi (0 : ℝ)) volume := by
    have hG : IntegrableOn (fun u : ℝ => Real.exp (-u) * u ^ ((α + 1) - 1)) (Ioi (0 : ℝ)) volume :=
      Real.GammaIntegral_convergent (by linarith)
    rw [show (fun u : ℝ => Real.exp (-u) * u ^ ((α + 1) - 1)) =
        fun u : ℝ => Real.exp (-u) * u ^ α by ext u; rw [add_sub_cancel_right]] at hG
    have hmeas : Measurable (fun u : ℝ => ((Real.exp (-u) * u ^ α : ℝ) : ℂ) * ePhase ((-s) * u)) :=
      (Complex.continuous_ofReal.measurable.comp
        ((Real.continuous_exp.comp continuous_neg).measurable.mul
          (continuous_id.measurable.pow_const α))).mul (continuous_ePhase_mul (-s)).measurable
    refine hG.mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    rw [norm_mul, norm_ePhase, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (le_of_lt (Real.exp_pos _)) (Real.rpow_nonneg (le_of_lt hu) _))]
  have hA_Ioc_int : IntegrableOn
      (fun u : ℝ => ((bumpReal (1 - u) * (2 - u) ^ α * u ^ α : ℝ) : ℂ) * ePhase ((-s) * u))
      (Ioc (0 : ℝ) (1 / 2 : ℝ)) volume := by
    have hcont : ContinuousOn
        (fun u : ℝ => ((bumpReal (1 - u) * (2 - u) ^ α * u ^ α : ℝ) : ℂ) * ePhase ((-s) * u))
        (Icc (0 : ℝ) (1 / 2 : ℝ)) := by
      refine (Complex.continuous_ofReal.comp_continuousOn ?_).mul (continuous_ePhase_mul (-s)).continuousOn
      refine (((bumpReal.contDiff : ContDiff ℝ (∞ : WithTop ℕ∞) bumpReal).continuous.comp
        (continuous_const.sub continuous_id)).continuousOn.mul ?_).mul ?_
      · exact ContinuousOn.rpow_const (continuous_const.sub continuous_id).continuousOn
          fun u hu => Or.inl (ne_of_gt (by linarith [hu.2]))
      · exact ContinuousOn.rpow_const continuousOn_id fun _ _ => Or.inr (le_of_lt hα)
    exact hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hA_Ioi_eq : ∀ u ∈ Ioi (0 : ℝ),
      (Ioc (0 : ℝ) (1 / 2 : ℝ)).indicator
        (fun v => ((bumpReal (1 - v) * (2 - v) ^ α * v ^ α : ℝ) : ℂ) * ePhase ((-s) * v)) u =
      ((bumpReal (1 - u) * (2 - u) ^ α * u ^ α : ℝ) : ℂ) * ePhase ((-s) * u) := by
    intro u hu
    by_cases hu2 : u ≤ 1 / 2
    · have hmem : u ∈ Ioc (0 : ℝ) (1 / 2 : ℝ) := ⟨hu, hu2⟩
      rw [Set.indicator_of_mem hmem]
    · push_neg at hu2
      have hnot : u ∉ Ioc (0 : ℝ) (1 / 2 : ℝ) := fun h => not_le_of_gt hu2 h.2
      rw [Set.indicator_of_notMem hnot]
      have hdist : bumpReal.rOut ≤ dist (1 - u) 1 := by
        rw [Real.dist_eq, abs_of_neg (by linarith : (1 - u) - 1 < 0)]
        change (1 / 2 : ℝ) ≤ -((1 - u) - 1); linarith
      rw [bumpReal.zero_of_le_dist hdist]; simp
  have hA_Ioi_int : IntegrableOn
      (fun u : ℝ => ((bumpReal (1 - u) * (2 - u) ^ α * u ^ α : ℝ) : ℂ) * ePhase ((-s) * u))
      (Ioi (0 : ℝ)) volume := by
    have hind : Integrable
        ((Ioc (0 : ℝ) (1 / 2 : ℝ)).indicator
          (fun v => ((bumpReal (1 - v) * (2 - v) ^ α * v ^ α : ℝ) : ℂ) * ePhase ((-s) * v)))
        (volume.restrict (Ioi (0 : ℝ))) := by
      rw [integrable_indicator_iff measurableSet_Ioc, IntegrableOn,
        Measure.restrict_restrict measurableSet_Ioc,
        inter_eq_left.mpr (show Ioc (0 : ℝ) (1 / 2 : ℝ) ⊆ Ioi (0 : ℝ) from fun _ h => h.1)]
      exact hA_Ioc_int
    exact hind.congr (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu; exact hA_Ioi_eq u hu)
  have hA_int_eq : ∫ u in Ioc (0 : ℝ) (1 / 2 : ℝ),
      ((bumpReal (1 - u) * (2 - u) ^ α * u ^ α : ℝ) : ℂ) * ePhase ((-s) * u) =
      ∫ u in Ioi (0 : ℝ), ((bumpReal (1 - u) * (2 - u) ^ α * u ^ α : ℝ) : ℂ) * ePhase ((-s) * u) := by
    rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioi]
    congr 1; ext u
    by_cases hu : u ∈ Ioi (0 : ℝ)
    · rw [Set.indicator_of_mem hu]; exact hA_Ioi_eq u hu
    · have hnot : u ∉ Ioc (0 : ℝ) (1 / 2 : ℝ) := fun h => hu h.1
      rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem hnot]
  have hA_split : ∫ u in Ioi (0 : ℝ),
      ((bumpReal (1 - u) * (2 - u) ^ α * u ^ α : ℝ) : ℂ) * ePhase ((-s) * u) =
      D₂ + (((2 : ℝ) ^ α : ℝ) : ℂ) * J := by
    have h1 : D₂ = (∫ u in Ioi (0 : ℝ),
        ((bumpReal (1 - u) * (2 - u) ^ α * u ^ α : ℝ) : ℂ) * ePhase ((-s) * u)) -
        (((2 : ℝ) ^ α : ℝ) : ℂ) * J := by
      dsimp only [D₂, J]
      rw [← integral_const_mul, ← integral_sub hA_Ioi_int (hJ_int.const_mul _)]
      refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
      push_cast; ring
    rw [h1]; ring
  have htot_int : IntegrableOn
      (fun u : ℝ => ((bumpReal (1 - u) * (2 - u) ^ α * u ^ α * (logFunc 1 u) ^ (-b) : ℝ) : ℂ) *
        ePhase ((-s) * u)) (Ioc (0 : ℝ) (1 / 2 : ℝ)) volume := by
    obtain ⟨M₀, hM₀⟩ := bounded_dampedBochnerRiesz hα b
    have hmeas : Measurable (fun u : ℝ =>
        bumpPhi (1 - u) * dampedBochnerRiesz d p b (1 - u) * ePhase ((-s) * u)) :=
      ((bumpPhi_contDiff.continuous.comp (continuous_const.sub continuous_id)).measurable.mul
        ((measurable_dampedBochnerRiesz d p b).comp (continuous_const.sub continuous_id).measurable)).mul
        (continuous_ePhase_mul (-s)).measurable
    have hbd : IntegrableOn (fun u : ℝ =>
        bumpPhi (1 - u) * dampedBochnerRiesz d p b (1 - u) * ePhase ((-s) * u))
        (Ioc (0 : ℝ) (1 / 2 : ℝ)) volume := by
      have hconst : IntegrableOn (fun _ : ℝ => max M₀ 0) (Ioc (0 : ℝ) (1 / 2 : ℝ)) volume :=
        integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top.ne)
      refine hconst.mono' hmeas.aestronglyMeasurable ?_
      filter_upwards with u
      rw [norm_mul, norm_mul, norm_ePhase, mul_one]
      have hphi : ‖bumpPhi (1 - u)‖ ≤ 1 := by
        unfold bumpPhi; rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg bumpReal.nonneg]
        exact bumpReal.le_one
      have hm := hM₀ (1 - u)
      nlinarith [norm_nonneg (bumpPhi (1 - u)), norm_nonneg (dampedBochnerRiesz d p b (1 - u)),
        le_max_left M₀ 0, le_max_right M₀ 0]
    refine hbd.congr_fun (fun u hu => ?_) measurableSet_Ioc
    have hmem : 0 ≤ 1 - u ∧ 1 - u < 1 := ⟨by linarith [hu.2], by linarith [hu.1]⟩
    have hy_eq : 1 - (1 - u) ^ 2 = u * (2 - u) := by ring
    have hrpow : (u * (2 - u)) ^ alphaBR d p = u ^ alphaBR d p * (2 - u) ^ alphaBR d p :=
      Real.mul_rpow (le_of_lt hu.1) (by linarith [hu.2])
    simp only [bumpPhi, dampedBochnerRiesz, logFunc, α]
    rw [if_pos hmem, hy_eq, hrpow]
    simp only [one_mul]
    push_cast; ring
  have hmain_eq : ∫ u in Ioc (0 : ℝ) (1 / 2 : ℝ),
      ((bumpReal (1 - u) * (2 - u) ^ α * u ^ α * (logFunc 1 u) ^ (-b) : ℝ) : ℂ) * ePhase ((-s) * u) =
      (((2 : ℝ) ^ α * Ls ^ (-b) : ℝ) : ℂ) * J + D₁ + ((Ls ^ (-b) : ℝ) : ℂ) * D₂ := by
    have hD1_eq : D₁ = (∫ u in Ioc (0 : ℝ) (1 / 2 : ℝ),
        ((bumpReal (1 - u) * (2 - u) ^ α * u ^ α * (logFunc 1 u) ^ (-b) : ℝ) : ℂ) * ePhase ((-s) * u)) -
        ((Ls ^ (-b) : ℝ) : ℂ) * ∫ u in Ioc (0 : ℝ) (1 / 2 : ℝ),
          ((bumpReal (1 - u) * (2 - u) ^ α * u ^ α : ℝ) : ℂ) * ePhase ((-s) * u) := by
      dsimp only [D₁]
      rw [← integral_const_mul, ← integral_sub htot_int (hA_Ioc_int.const_mul _)]
      refine setIntegral_congr_fun measurableSet_Ioc fun u _ => ?_
      push_cast; ring
    rw [hD1_eq, hA_int_eq, hA_split]
    push_cast; ring
  -- Now compare norms
  have hnorm_kap : ‖kappa1D bumpPhi (dampedBochnerRiesz d p b) 1 s‖ =
      ‖(((2 : ℝ) ^ α * Ls ^ (-b) : ℝ) : ℂ) * J + (D₁ + ((Ls ^ (-b) : ℝ) : ℂ) * D₂)‖ := by
    rw [hcov, norm_mul, norm_ePhase, one_mul, hmain_eq, add_assoc]
  have hmain_lo : c_main * (1 + |s|) ^ (-1 - α) * Ls ^ (-b) ≤
      ‖(((2 : ℝ) ^ α * Ls ^ (-b) : ℝ) : ℂ) * J‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.rpow_pos_of_pos hLs_pos _))]
    calc c_main * (1 + |s|) ^ (-1 - α) * Ls ^ (-b)
        = ((2 : ℝ) ^ α * Ls ^ (-b)) * (cΓ * (1 + |s|) ^ (-1 - α)) := by simp only [c_main]; ring
      _ ≤ ((2 : ℝ) ^ α * Ls ^ (-b)) * ‖J‖ :=
          mul_le_mul_of_nonneg_left (hlap s) (by positivity)
  have hD1_hi : ‖D₁‖ ≤ (c_main / 4) * (1 + |s|) ^ (-1 - α) * Ls ^ (-b) := by
    have hLs_ge : 4 * C₁ / c_main ≤ Ls := by
      have hexp_le : Real.exp (4 * C₁ / c_main) ≤ Real.exp 1 + |s| := by
        have h1 : Real.exp (4 * C₁ / c_main) ≤ S₀ :=
          le_trans (le_max_left _ _) (le_max_right _ _)
        linarith [Real.exp_pos 1]
      calc 4 * C₁ / c_main = Real.log (Real.exp (4 * C₁ / c_main)) := (Real.log_exp _).symm
        _ ≤ Real.log (Real.exp 1 + |s|) := Real.log_le_log (Real.exp_pos _) hexp_le
    have hC1_div : C₁ * Ls⁻¹ ≤ c_main / 4 := by
      rw [← div_eq_mul_inv, div_le_iff₀ hLs_pos]
      have hmul := mul_le_mul_of_nonneg_left hLs_ge (le_of_lt (div_pos hcmain (by norm_num : (0 : ℝ) < 4)))
      have hlhs : c_main / 4 * (4 * C₁ / c_main) = C₁ := by field_simp [ne_of_gt hcmain]; all_goals ring
      rwa [hlhs] at hmul
    have hLs_split : Ls ^ (-b - 1) = Ls ^ (-b) * Ls⁻¹ := by
      rw [sub_eq_add_neg, Real.rpow_add hLs_pos, Real.rpow_neg_one]
    calc ‖D₁‖ ≤ C₁ * (1 + |s|) ^ (-1 - α) * Ls ^ (-b - 1) := hlog_diff s hs100
      _ = (C₁ * Ls⁻¹) * ((1 + |s|) ^ (-1 - α) * Ls ^ (-b)) := by rw [hLs_split]; ring
      _ ≤ (c_main / 4) * ((1 + |s|) ^ (-1 - α) * Ls ^ (-b)) :=
          mul_le_mul_of_nonneg_right hC1_div (mul_nonneg (Real.rpow_nonneg (by positivity) _)
            (Real.rpow_nonneg (le_of_lt hLs_pos) _))
      _ = (c_main / 4) * (1 + |s|) ^ (-1 - α) * Ls ^ (-b) := by ring
  have hD2_hi : ‖((Ls ^ (-b) : ℝ) : ℂ) * D₂‖ ≤ (c_main / 4) * (1 + |s|) ^ (-1 - α) * Ls ^ (-b) := by
    have h1s_pos : 0 < 1 + |s| := by positivity
    have h1s_ge : 4 * C₂ / c_main ≤ 1 + |s| := by
      have h1 : 4 * C₂ / c_main ≤ S₀ := le_trans (le_max_right _ _) (le_max_right _ _)
      linarith
    have hC2_div : C₂ * (1 + |s|)⁻¹ ≤ c_main / 4 := by
      rw [← div_eq_mul_inv, div_le_iff₀ h1s_pos]
      have hmul := mul_le_mul_of_nonneg_left h1s_ge (le_of_lt (div_pos hcmain (by norm_num : (0 : ℝ) < 4)))
      have hlhs : c_main / 4 * (4 * C₂ / c_main) = C₂ := by field_simp [ne_of_gt hcmain]; all_goals ring
      rwa [hlhs] at hmul
    have h1s_split : (1 + |s|) ^ (-2 - α) = (1 + |s|) ^ (-1 - α) * (1 + |s|)⁻¹ := by
      rw [show (-2 - α : ℝ) = (-1 - α) + (-1) by ring, Real.rpow_add h1s_pos, Real.rpow_neg_one]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hLs_pos _)]
    calc Ls ^ (-b) * ‖D₂‖
        ≤ Ls ^ (-b) * (C₂ * (1 + |s|) ^ (-2 - α)) :=
          mul_le_mul_of_nonneg_left (hsm_diff s hs100) (Real.rpow_nonneg (le_of_lt hLs_pos) _)
      _ = (C₂ * (1 + |s|)⁻¹) * ((1 + |s|) ^ (-1 - α) * Ls ^ (-b)) := by rw [h1s_split]; ring
      _ ≤ (c_main / 4) * ((1 + |s|) ^ (-1 - α) * Ls ^ (-b)) :=
          mul_le_mul_of_nonneg_right hC2_div (mul_nonneg (Real.rpow_nonneg (le_of_lt h1s_pos) _)
            (Real.rpow_nonneg (le_of_lt hLs_pos) _))
      _ = (c_main / 4) * (1 + |s|) ^ (-1 - α) * Ls ^ (-b) := by ring
  have hrev : ‖(((2 : ℝ) ^ α * Ls ^ (-b) : ℝ) : ℂ) * J‖ -
      ‖D₁ + ((Ls ^ (-b) : ℝ) : ℂ) * D₂‖ ≤
      ‖(((2 : ℝ) ^ α * Ls ^ (-b) : ℝ) : ℂ) * J + (D₁ + ((Ls ^ (-b) : ℝ) : ℂ) * D₂)‖ := by
    have h := norm_sub_norm_le
      ((((2 : ℝ) ^ α * Ls ^ (-b) : ℝ) : ℂ) * J) (-(D₁ + ((Ls ^ (-b) : ℝ) : ℂ) * D₂))
    rwa [sub_neg_eq_add, norm_neg] at h
  have herr : ‖D₁ + ((Ls ^ (-b) : ℝ) : ℂ) * D₂‖ ≤ (c_main / 2) * (1 + |s|) ^ (-1 - α) * Ls ^ (-b) := by
    calc ‖D₁ + ((Ls ^ (-b) : ℝ) : ℂ) * D₂‖
        ≤ ‖D₁‖ + ‖((Ls ^ (-b) : ℝ) : ℂ) * D₂‖ := norm_add_le _ _
      _ ≤ (c_main / 4) * (1 + |s|) ^ (-1 - α) * Ls ^ (-b) +
            (c_main / 4) * (1 + |s|) ^ (-1 - α) * Ls ^ (-b) := add_le_add hD1_hi hD2_hi
      _ = (c_main / 2) * (1 + |s|) ^ (-1 - α) * Ls ^ (-b) := by ring
  change (c_main / 2) * (1 + |s|) ^ (-1 - α) * Ls ^ (-b) ≤ _
  rw [hnorm_kap]
  have hhalf : c_main * (1 + |s|) ^ (-1 - α) * Ls ^ (-b) -
      (c_main / 2) * (1 + |s|) ^ (-1 - α) * Ls ^ (-b) =
      (c_main / 2) * (1 + |s|) ^ (-1 - α) * Ls ^ (-b) := by ring
  linarith

/-! ### 7. Main Theorem (`thm_1_4_ii_from_1d_criterion`) -/

/-- **Theorem 1.4(ii) (`thm:lorentz`(ii)) from the 1D Lorentz characterization**:
for `d ≥ 3`, `1 < p < pCrit d`, `b ∈ ℝ`, and `p ≤ q ≤ ∞`, the damped critical
Bochner--Riesz multiplier `dampedBochnerRiesz d p b` is bounded `L^p → L^{p,q}` iff
`1 / q.toReal < b` (when `q < ⊤`) or `0 ≤ b` (when `q = ⊤`). -/
theorem thm_1_4_ii_from_1d_criterion
    (d : ℕ) (hd : 3 ≤ d)
    (p : ℝ) (hp1 : 1 < p) (hpc : p < pCrit d)
    (b : ℝ) (q : ℝ≥0∞) (hpq : ENNReal.ofReal p ≤ q)
    (h1D : ∀ (φ : ℝ → ℂ),
      ContDiff ℝ (∞ : WithTop ℕ∞) φ →
      HasCompactSupport φ →
      tsupport φ ⊆ Ioi (0 : ℝ) →
      (∃ ρ : ℝ, φ ρ ≠ 0) →
      ∃ C : ℝ, 0 < C ∧
        ∀ (m₀ : ℝ → ℂ), Measurable m₀ → (∃ M : ℝ, ∀ r : ℝ, ‖m₀ r‖ ≤ M) →
          let L1 := radialMultiplierOpNorm d m₀ p q
          let μ_w : Measure ℝ :=
            volume.withDensity (fun u : ℝ => ENNReal.ofReal ((1 + |u|) ^ ((d : ℝ) - 1)))
          let L4 := ⨆ t ∈ Ioi (0 : ℝ),
            eLorentzNorm
              (fun u : ℝ => (((1 + |u|) ^ (-sDecay d) : ℝ) : ℂ) * kappa1D φ m₀ t u)
              p q μ_w
          L1 ≤ ENNReal.ofReal C * L4 ∧ L4 ≤ ENNReal.ofReal C * L1) :
    (q < ⊤ → (radialMultiplierOpNorm d (dampedBochnerRiesz d p b) p q < ⊤ ↔ 1 / q.toReal < b)) ∧
    (q = ⊤ → (radialMultiplierOpNorm d (dampedBochnerRiesz d p b) p ⊤ < ⊤ ↔ 0 ≤ b)) := by
  have hp_pos : 0 < p := by linarith
  have hα : 0 < alphaBR d p := alphaBR_pos hd hp1 hpc
  have hq0 : q ≠ 0 := by
    intro h0
    rw [h0] at hpq
    exact not_lt_of_ge hpq (ENNReal.ofReal_pos.mpr hp_pos)
  obtain ⟨C1D, hC1D_pos, hC1D⟩ :=
    h1D bumpPhi bumpPhi_contDiff bumpPhi_hasCompactSupport bumpPhi_tsupport_subset_Ioi bumpPhi_ne_zero
  obtain ⟨hL1_le, hL4_le⟩ :=
    hC1D (dampedBochnerRiesz d p b) (measurable_dampedBochnerRiesz d p b)
      (bounded_dampedBochnerRiesz hα b)
  set L1 := radialMultiplierOpNorm d (dampedBochnerRiesz d p b) p q
  set L4 := ⨆ t ∈ Ioi (0 : ℝ),
    eLorentzNorm
      (fun u : ℝ => (((1 + |u|) ^ (-sDecay d) : ℝ) : ℂ) *
        kappa1D bumpPhi (dampedBochnerRiesz d p b) t u)
      p q (muW d)
  have hiff_L1_L4 : L1 < ⊤ ↔ L4 < ⊤ := by
    constructor
    · intro h1
      exact lt_of_le_of_lt hL4_le (ENNReal.mul_lt_top ENNReal.ofReal_lt_top h1)
    · intro h4
      exact lt_of_le_of_lt hL1_le (ENNReal.mul_lt_top ENNReal.ofReal_lt_top h4)
  have hexp : ∀ u : ℝ,
      (1 + |u|) ^ (-sDecay d) * (1 + |u|) ^ (-1 - alphaBR d p) = (1 + |u|) ^ (-(d : ℝ) / p) := by
    intro u
    rw [← Real.rpow_add (by positivity : (0 : ℝ) < 1 + |u|)]
    congr 1
    have hsum := sDecay_add_one_add_alphaBR d p
    rw [neg_div]
    linarith
  obtain ⟨C_u, hCu_pos, hCu⟩ := kappa1D_upper_bound hd hp1 hpc b
  have hL4_le_G : L4 ≤ ENNReal.ofReal C_u * eLorentzNorm (modelG d p b) p q (muW d) := by
    refine iSup₂_le fun t ht => ?_
    refine eLorentzNorm_le_mul_of_norm_le hp_pos hq0 hCu_pos fun u => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (by positivity) _), norm_modelG]
    unfold modelGReal
    calc (1 + |u|) ^ (-sDecay d) * ‖kappa1D bumpPhi (dampedBochnerRiesz d p b) t u‖
        ≤ (1 + |u|) ^ (-sDecay d) *
            (C_u * (1 + |u|) ^ (-1 - alphaBR d p) * (Real.log (Real.exp 1 + |u|)) ^ (-b)) :=
          mul_le_mul_of_nonneg_left (hCu t ht u) (Real.rpow_nonneg (by positivity) _)
      _ = C_u * (((1 + |u|) ^ (-sDecay d) * (1 + |u|) ^ (-1 - alphaBR d p)) *
            (Real.log (Real.exp 1 + |u|)) ^ (-b)) := by ring
      _ = C_u * ((1 + |u|) ^ (-(d : ℝ) / p) * (Real.log (Real.exp 1 + |u|)) ^ (-b)) := by
          rw [hexp u]
  obtain ⟨c_l, S₀, hcl_pos, hS₀, hcl⟩ := kappa1D_lower_bound hd hp1 hpc b
  have htail_le_L4 :
      eLorentzNorm (modelGTail d p b S₀) p q (muW d) ≤ ENNReal.ofReal c_l⁻¹ * L4 := by
    have hF1_le : eLorentzNorm
        (fun u : ℝ => (((1 + |u|) ^ (-sDecay d) : ℝ) : ℂ) *
          kappa1D bumpPhi (dampedBochnerRiesz d p b) 1 u) p q (muW d) ≤ L4 :=
      le_iSup₂ (f := fun t (_ : t ∈ Ioi (0 : ℝ)) =>
        eLorentzNorm
          (fun u : ℝ => (((1 + |u|) ^ (-sDecay d) : ℝ) : ℂ) *
            kappa1D bumpPhi (dampedBochnerRiesz d p b) t u) p q (muW d))
        (1 : ℝ) (one_pos : (1 : ℝ) ∈ Ioi (0 : ℝ))
    have hpt : ∀ u : ℝ,
        ‖modelGTail d p b S₀ u‖ ≤
          c_l⁻¹ * ‖(((1 + |u|) ^ (-sDecay d) : ℝ) : ℂ) *
            kappa1D bumpPhi (dampedBochnerRiesz d p b) 1 u‖ := by
      intro u
      unfold modelGTail
      split_ifs with hu
      · rw [norm_modelG, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (Real.rpow_nonneg (by positivity) _)]
        unfold modelGReal
        rw [← hexp u]
        have h1 := hcl u hu
        have h2 := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 1 + |u|) (-sDecay d))
        have h3 := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr (le_of_lt hcl_pos))
        have hrew : c_l⁻¹ * ((1 + |u|) ^ (-sDecay d) *
            (c_l * (1 + |u|) ^ (-1 - alphaBR d p) * (Real.log (Real.exp 1 + |u|)) ^ (-b))) =
            (1 + |u|) ^ (-sDecay d) * (1 + |u|) ^ (-1 - alphaBR d p) * (Real.log (Real.exp 1 + |u|)) ^ (-b) := by
          calc c_l⁻¹ * ((1 + |u|) ^ (-sDecay d) *
                (c_l * (1 + |u|) ^ (-1 - alphaBR d p) * (Real.log (Real.exp 1 + |u|)) ^ (-b)))
              = (c_l⁻¹ * c_l) * ((1 + |u|) ^ (-sDecay d) * (1 + |u|) ^ (-1 - alphaBR d p) *
                  (Real.log (Real.exp 1 + |u|)) ^ (-b)) := by ring
            _ = _ := by rw [inv_mul_cancel₀ (ne_of_gt hcl_pos), one_mul]
        rwa [hrew] at h3
      · rw [norm_zero]
        exact mul_nonneg (inv_nonneg.mpr (le_of_lt hcl_pos)) (norm_nonneg _)
    exact le_trans (eLorentzNorm_le_mul_of_norm_le hp_pos hq0 (inv_pos.mpr hcl_pos) hpt)
      (mul_le_mul' le_rfl hF1_le)
  constructor
  · intro hqtop
    rw [hiff_L1_L4]
    constructor
    · intro hL4_fin
      have htail_fin : eLorentzNorm (modelGTail d p b S₀) p q (muW d) < ⊤ :=
        lt_of_le_of_lt htail_le_L4 (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hL4_fin)
      exact inv_q_lt_b_of_eLorentzNorm_tail_lt_top hd hp1 hS₀ hpq hqtop htail_fin
    · intro hb
      have hG_fin : eLorentzNorm (modelG d p b) p q (muW d) < ⊤ :=
        eLorentzNorm_modelG_lt_top hd hp1 hpq hqtop hb
      exact lt_of_le_of_lt hL4_le_G (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hG_fin)
  · intro hqtop
    subst hqtop
    rw [show radialMultiplierOpNorm d (dampedBochnerRiesz d p b) p ⊤ = L1 from rfl, hiff_L1_L4]
    constructor
    · intro hL4_fin
      have htail_fin : eLorentzNorm (modelGTail d p b S₀) p ⊤ (muW d) < ⊤ :=
        lt_of_le_of_lt htail_le_L4 (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hL4_fin)
      exact b_nonneg_of_eLorentzNorm_tail_top_lt_top hd hp1 hS₀ htail_fin
    · intro hb
      have hG_fin : eLorentzNorm (modelG d p b) p ⊤ (muW d) < ⊤ :=
        eLorentzNorm_modelG_top_lt_top hd hp1 hb
      exact lt_of_le_of_lt hL4_le_G (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hG_fin)

end

end ZeroLossLocalSmoothing.Proofs
