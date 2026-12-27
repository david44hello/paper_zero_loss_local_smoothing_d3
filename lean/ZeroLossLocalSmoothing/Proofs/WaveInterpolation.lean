-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ZeroLossLocalSmoothing.Proofs.LocalSmoothing
import all ZeroLossLocalSmoothing.Proofs.LocalSmoothingKernel
import all ZeroLossLocalSmoothing.Proofs.LocalSmoothing

/-!
# Interpolation for Theorem 1.2(i), v2

Interpolate the restricted sequence bounds
using the same dyadic level sets of the majorant for all frequencies.

The Stein--Weiss change of measure makes the output space independent of the
exponent. The distribution function argument below adapts the scalar proof in
`LocalSmoothing` to a split controlled by a common input majorant.
-/

open Finset MeasureTheory Set
open scoped ENNReal ContDiff Pointwise

namespace ZeroLossLocalSmoothing.Proofs

noncomputable section

set_option maxHeartbeats 600000 in
/-- Dyadic distribution function estimate. At height `2^m` the high and low
outputs have bounds from opposite ends of the interpolation interval. -/
private lemma wave_dyadic_interpolation {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (νS : Measure Y) (p_a p p_b C_a C_b : ℝ)
    (hpa1 : 1 < p_a) (hpap : p_a < p) (hppb : p < p_b)
    (hCa_pos : 0 < C_a) (hCb_pos : 0 < C_b) :
    ∃ C : ℝ, 0 < C ∧ ∀ (G : X → ℂ) (A : ℤ → Set X)
      (T : Y → ℂ) (T_hi T_lo : ℤ → Y → ℂ),
      StronglyMeasurable G →
      (∀ ℓ, MeasurableSet (A ℓ)) →
      Pairwise (fun i j => Disjoint (A i) (A j)) →
      (∀ ℓ z, z ∈ A ℓ → (2 : ℝ) ^ (ℓ - 1) < ‖G z‖) →
      StronglyMeasurable T →
      (∀ m, StronglyMeasurable (T_hi m)) →
      (∀ m, StronglyMeasurable (T_lo m)) →
      (∀ m z, T z = T_hi m z + T_lo m z) →
      (∀ m : ℤ, eLpNorm (T_hi m) (ENNReal.ofReal p_a) νS ≤
        ∑' ℓ : ℤ, if m < ℓ then ENNReal.ofReal (C_a * (2 : ℝ) ^ ℓ) * (μ (A ℓ)) ^ (1 / p_a) else 0) →
      (∀ m : ℤ, eLpNorm (T_lo m) (ENNReal.ofReal p_b) νS ≤
        ∑' ℓ : ℤ, if ℓ ≤ m then ENNReal.ofReal (C_b * (2 : ℝ) ^ ℓ) * (μ (A ℓ)) ^ (1 / p_b) else 0) →
      eLpNorm T (ENNReal.ofReal p) νS ≤ ENNReal.ofReal C * eLpNorm G (ENNReal.ofReal p) μ := by
  have hp0 : 0 < p := by linarith
  have hpa0 : 0 < p_a := by linarith
  have hpb0 : 0 < p_b := by linarith
  have hpb1 : 1 < p_b := by linarith
  -- Helper reindexing lemmas for `ℤ` ↔ `ℕ`
  have hsum_lt : ∀ (ℓ : ℤ) (a : ℤ → ℝ≥0∞),
      (∑' m : ℤ, if m < ℓ then a m else 0) = ∑' n : ℕ, a (ℓ - 1 - (n : ℤ)) := by
    intro ℓ a
    let e : ℕ ≃ {m : ℤ // m < ℓ} :=
      { toFun := fun n => ⟨ℓ - 1 - (n : ℤ), by omega⟩
        invFun := fun m => (ℓ - 1 - m.1).toNat
        left_inv := fun n => by dsimp only; omega
        right_inv := fun ⟨m, hm⟩ => Subtype.ext (by dsimp only; omega) }
    have hsub : (∑' m : ℤ, if m < ℓ then a m else 0) = ∑' m : {m : ℤ // m < ℓ}, a m.1 := by
      rw [show (∑' m : {m : ℤ // m < ℓ}, a m.1) = ∑' m : ↑{m : ℤ | m < ℓ}, a m.1 from rfl,
        tsum_subtype {m : ℤ | m < ℓ} a]
      refine tsum_congr fun m => ?_
      simp [Set.indicator]
    rw [hsub, ← Equiv.tsum_eq e (fun m => a m.1)]; rfl
  have hsum_ge : ∀ (ℓ : ℤ) (a : ℤ → ℝ≥0∞),
      (∑' m : ℤ, if ℓ ≤ m then a m else 0) = ∑' n : ℕ, a (ℓ + (n : ℤ)) := by
    intro ℓ a
    let e : ℕ ≃ {m : ℤ // ℓ ≤ m} :=
      { toFun := fun n => ⟨ℓ + (n : ℤ), by omega⟩
        invFun := fun m => (m.1 - ℓ).toNat
        left_inv := fun n => by dsimp only; omega
        right_inv := fun ⟨m, hm⟩ => Subtype.ext (by dsimp only; omega) }
    have hsub : (∑' m : ℤ, if ℓ ≤ m then a m else 0) = ∑' m : {m : ℤ // ℓ ≤ m}, a m.1 := by
      rw [show (∑' m : {m : ℤ // ℓ ≤ m}, a m.1) = ∑' m : ↑{m : ℤ | ℓ ≤ m}, a m.1 from rfl,
        tsum_subtype {m : ℤ | ℓ ≤ m} a]
      refine tsum_congr fun m => ?_
      simp [Set.indicator]
    rw [hsub, ← Equiv.tsum_eq e (fun m => a m.1)]; rfl
  -- Hölder / geometric series constants for the `T_hi` and `T_lo` branches
  let qa : ℝ := Real.conjExponent p_a
  let qb : ℝ := Real.conjExponent p_b
  have hconj_a : Real.HolderConjugate qa p_a :=
    (Real.holderConjugate_iff.mpr ⟨hpa1, by
      dsimp only [qa]; unfold Real.conjExponent
      have hsub : p_a - 1 ≠ 0 := (sub_pos.mpr hpa1).ne'
      field_simp [hpa0.ne', hsub]; ring⟩).symm
  have hconj_b : Real.HolderConjugate qb p_b :=
    (Real.holderConjugate_iff.mpr ⟨hpb1, by
      dsimp only [qb]; unfold Real.conjExponent
      have hsub : p_b - 1 ≠ 0 := (sub_pos.mpr hpb1).ne'
      field_simp [hpb0.ne', hsub]; ring⟩).symm
  let εa : ℝ := (p - p_a) / (2 * p_a)
  let εb : ℝ := (p_b - p) / (2 * p_b)
  have hεa_pos : 0 < εa := div_pos (by linarith) (by positivity)
  have hεb_pos : 0 < εb := div_pos (by linarith) (by positivity)
  let r_a1 : ℝ := (2 : ℝ) ^ (-(εa * qa))
  let r_a2 : ℝ := (2 : ℝ) ^ (-((p - p_a) / 2))
  let r_b1 : ℝ := (2 : ℝ) ^ (-(εb * qb))
  let r_b2 : ℝ := (2 : ℝ) ^ (-((p_b - p) / 2))
  have hra1_lt1 : r_a1 < 1 := by
    dsimp only [r_a1]; rw [← Real.rpow_zero (2 : ℝ)]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (neg_lt_zero.mpr (mul_pos hεa_pos hconj_a.pos))
  have hra2_lt1 : r_a2 < 1 := by
    dsimp only [r_a2]; rw [← Real.rpow_zero (2 : ℝ)]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
  have hrb1_lt1 : r_b1 < 1 := by
    dsimp only [r_b1]; rw [← Real.rpow_zero (2 : ℝ)]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (neg_lt_zero.mpr (mul_pos hεb_pos hconj_b.pos))
  have hrb2_lt1 : r_b2 < 1 := by
    dsimp only [r_b2]; rw [← Real.rpow_zero (2 : ℝ)]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
  set K_a : ℝ := (2 : ℝ) ^ p_a * C_a ^ p_a * (1 / (1 - r_a1)) ^ (p_a / qa) * (1 / (1 - r_a2)) with hKa
  set K_b : ℝ := (2 : ℝ) ^ p_b * C_b ^ p_b * (1 / (1 - r_b1)) ^ (p_b / qb) * (1 / (1 - r_b2)) with hKb
  set C_sw : ℝ := ((2 : ℝ) ^ (2 * p) * (K_a + K_b)) ^ (1 / p) with hCsw
  have hKa_pos : 0 < K_a := by
    dsimp only [K_a]
    exact mul_pos (mul_pos (mul_pos (by positivity) (by positivity))
      (Real.rpow_pos_of_pos (div_pos one_pos (by linarith)) _)) (div_pos one_pos (by linarith))
  have hKb_pos : 0 < K_b := by
    dsimp only [K_b]
    exact mul_pos (mul_pos (mul_pos (by positivity) (by positivity))
      (Real.rpow_pos_of_pos (div_pos one_pos (by linarith)) _)) (div_pos one_pos (by linarith))
  have hCsw_pos : 0 < C_sw := Real.rpow_pos_of_pos (mul_pos (by positivity) (by linarith)) _
  refine ⟨C_sw, hCsw_pos, ?_⟩
  intro G A T T_hi T_lo hG_sm hA_m hA_disj hA_lower hT_sm_g hT_sm_hi hT_sm_lo
    hT_split hghi_bound hglo_bound
  -- Step 1: Layer cake for `∫⁻ z, ‖T z‖ₑ ^ p ∂νS`
  let D : ℤ → Set (Y) := fun m => {z | ENNReal.ofReal ((2 : ℝ) ^ m) < ‖T z‖ₑ}
  have hlayer : ∫⁻ z : Y, ‖T z‖ₑ ^ p ∂νS ≤
      ENNReal.ofReal ((2 : ℝ) ^ p) * ∑' m : ℤ, ENNReal.ofReal (((2 : ℝ) ^ m) ^ p) * νS (D m) := by
    let B : ℤ → Set (Y) := fun m =>
      {z | ENNReal.ofReal ((2 : ℝ) ^ m) < ‖T z‖ₑ ∧ ‖T z‖ₑ ≤ ENNReal.ofReal ((2 : ℝ) ^ (m + 1))}
    have hB_m : ∀ m, MeasurableSet (B m) := fun m =>
      (measurableSet_lt measurable_const hT_sm_g.measurable.eNorm).inter
        (measurableSet_le hT_sm_g.measurable.eNorm measurable_const)
    have hB_disj : Pairwise (fun m₁ m₂ : ℤ => Disjoint (B m₁) (B m₂)) := by
      intro m₁ m₂ hne; rw [Set.disjoint_left]; intro z h1 h2
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : ENNReal.ofReal ((2 : ℝ) ^ (m₁ + 1)) ≤ ENNReal.ofReal ((2 : ℝ) ^ m₂) :=
          ENNReal.ofReal_le_ofReal (zpow_le_zpow_right₀ (by norm_num) (by omega))
        exact (h1.2.trans hle).not_gt h2.1
      · have hle : ENNReal.ofReal ((2 : ℝ) ^ (m₂ + 1)) ≤ ENNReal.ofReal ((2 : ℝ) ^ m₁) :=
          ENNReal.ofReal_le_ofReal (zpow_le_zpow_right₀ (by norm_num) (by omega))
        exact (h2.2.trans hle).not_gt h1.1
    have hcov : ∫⁻ z : Y, ‖T z‖ₑ ^ p ∂νS = ∫⁻ z in ⋃ m : ℤ, B m, ‖T z‖ₑ ^ p ∂νS := by
      rw [← lintegral_indicator (MeasurableSet.iUnion hB_m)]
      refine lintegral_congr fun z => ?_
      by_cases h0 : T z = 0
      · by_cases hm : z ∈ ⋃ m : ℤ, B m
        · rw [Set.indicator_of_mem hm]
        · rw [Set.indicator_of_notMem hm, h0, eNorm_zero, ENNReal.zero_rpow_of_pos hp0]
      · have hpos : 0 < ‖T z‖ := norm_pos_iff.mpr h0
        let m₀ : ℤ := Int.ceil (Real.log ‖T z‖ / Real.log 2) - 1
        have hmem : z ∈ B m₀ := by
          have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
          have hlt : (m₀ : ℝ) < Real.log ‖T z‖ / Real.log 2 := by
            dsimp only [m₀]; push_cast; linarith [Int.ceil_lt_add_one (Real.log ‖T z‖ / Real.log 2)]
          have hle : Real.log ‖T z‖ / Real.log 2 ≤ ((m₀ + 1 : ℤ) : ℝ) := by
            dsimp only [m₀]; push_cast; linarith [Int.le_ceil (Real.log ‖T z‖ / Real.log 2)]
          refine ⟨?_, ?_⟩
          · rw [← ofReal_norm]; refine (ENNReal.ofReal_lt_ofReal_iff hpos).mpr ?_
            rw [← Real.exp_log hpos, ← Real.rpow_intCast, Real.rpow_def_of_pos (by norm_num)]
            exact Real.exp_lt_exp.mpr (by rw [mul_comm]; exact (lt_div_iff₀ hlog2).mp hlt)
          · rw [← ofReal_norm]; refine ENNReal.ofReal_le_ofReal ?_
            rw [← Real.exp_log hpos, ← Real.rpow_intCast, Real.rpow_def_of_pos (by norm_num)]
            exact Real.exp_le_exp.mpr (by rw [mul_comm]; exact (div_le_iff₀ hlog2).mp hle)
        rw [Set.indicator_of_mem (Set.mem_iUnion.mpr ⟨m₀, hmem⟩)]
    rw [hcov, lintegral_iUnion hB_m hB_disj, ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun m => ?_
    calc ∫⁻ z in B m, ‖T z‖ₑ ^ p ∂νS
        ≤ ∫⁻ _z in B m, ENNReal.ofReal (((2 : ℝ) ^ (m + 1)) ^ p) ∂νS :=
          setLIntegral_mono' (hB_m m) fun z hz => by
            rw [← ENNReal.ofReal_rpow_of_nonneg (by positivity) hp0.le]
            exact ENNReal.rpow_le_rpow hz.2 hp0.le
      _ = ENNReal.ofReal (((2 : ℝ) ^ (m + 1)) ^ p) * νS (B m) := by rw [setLIntegral_const]
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ p) * (ENNReal.ofReal (((2 : ℝ) ^ m) ^ p) * νS (D m)) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
          refine mul_le_mul' (le_of_eq (congrArg ENNReal.ofReal ?_)) (measure_mono fun z hz => hz.1)
          rw [zpow_add₀ (by norm_num), zpow_one, Real.mul_rpow (by positivity) (by positivity), mul_comm]
  -- Step 2: Split `νS (D m)` via Markov on `T_hi m` (`L^{p_a}`) and `T_lo m` (`L^{p_b}`)
  have hDm_le : ∀ m : ℤ,
      νS (D m) ≤
        ENNReal.ofReal (((2 : ℝ) ^ (m - 1)) ^ (-p_a)) * (eLpNorm (T_hi m) (ENNReal.ofReal p_a) νS) ^ p_a +
        ENNReal.ofReal (((2 : ℝ) ^ (m - 1)) ^ (-p_b)) * (eLpNorm (T_lo m) (ENNReal.ofReal p_b) νS) ^ p_b := by
    intro m
    let E1 : Set (Y) := {z | ENNReal.ofReal ((2 : ℝ) ^ (m - 1)) ≤ ‖T_hi m z‖ₑ}
    let E2 : Set (Y) := {z | ENNReal.ofReal ((2 : ℝ) ^ (m - 1)) ≤ ‖T_lo m z‖ₑ}
    have hsub : D m ⊆ E1 ∪ E2 := by
      intro z hz
      by_contra hnot; rw [Set.mem_union, not_or] at hnot
      have h1 : ‖T_hi m z‖ₑ < ENNReal.ofReal ((2 : ℝ) ^ (m - 1)) := not_le.mp hnot.1
      have h2 : ‖T_lo m z‖ₑ < ENNReal.ofReal ((2 : ℝ) ^ (m - 1)) := not_le.mp hnot.2
      have htri : ‖T z‖ₑ ≤ ‖T_hi m z‖ₑ + ‖T_lo m z‖ₑ := by rw [hT_split m z]; exact eNorm_add_le _ _
      have hadd : ENNReal.ofReal ((2 : ℝ) ^ (m - 1)) + ENNReal.ofReal ((2 : ℝ) ^ (m - 1)) =
          ENNReal.ofReal ((2 : ℝ) ^ m) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; rw [zpow_sub₀ (by norm_num), zpow_one]; ring
      exact hz.not_ge (htri.trans ((add_le_add h1.le h2.le).trans (le_of_eq hadd)))
    have hmarkov : ∀ (r : ℝ), 0 < r → ∀ (F : Y → ℂ), StronglyMeasurable F →
        νS {z | ENNReal.ofReal ((2 : ℝ) ^ (m - 1)) ≤ ‖F z‖ₑ} ≤
          ENNReal.ofReal (((2 : ℝ) ^ (m - 1)) ^ (-r)) * (eLpNorm F (ENNReal.ofReal r) νS) ^ r := by
      intro r hr0 F hF
      have hsub_r : {z | ENNReal.ofReal ((2 : ℝ) ^ (m - 1)) ≤ ‖F z‖ₑ} ⊆
          {z | ENNReal.ofReal (((2 : ℝ) ^ (m - 1)) ^ r) ≤ ‖F z‖ₑ ^ r} := fun z hz => by
        rw [← ENNReal.ofReal_rpow_of_nonneg (by positivity) hr0.le]
        exact ENNReal.rpow_le_rpow hz hr0.le
      have hm := mul_meas_ge_le_lintegral₀ (μ := νS) (hF.measurable.eNorm.pow_const r).aemeasurable
        (ENNReal.ofReal (((2 : ℝ) ^ (m - 1)) ^ r))
      have hLp : ∫⁻ z : Y, ‖F z‖ₑ ^ r ∂νS = (eLpNorm F (ENNReal.ofReal r) νS) ^ r := by
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hr0).ne' ENNReal.ofReal_ne_top hF.aestronglyMeasurable,
          ENNReal.toReal_ofReal hr0.le, ← ENNReal.rpow_mul, one_div_mul_cancel hr0.ne', ENNReal.rpow_one]
      refine (measure_mono hsub_r).trans ?_
      calc νS {z | ENNReal.ofReal (((2 : ℝ) ^ (m - 1)) ^ r) ≤ ‖F z‖ₑ ^ r}
          = ENNReal.ofReal (((2 : ℝ) ^ (m - 1)) ^ (-r)) *
              (ENNReal.ofReal (((2 : ℝ) ^ (m - 1)) ^ r) * νS {z | ENNReal.ofReal (((2 : ℝ) ^ (m - 1)) ^ r) ≤ ‖F z‖ₑ ^ r}) := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add (by positivity),
              neg_add_cancel, Real.rpow_zero, ENNReal.ofReal_one, one_mul]
        _ ≤ ENNReal.ofReal (((2 : ℝ) ^ (m - 1)) ^ (-r)) * (eLpNorm F (ENNReal.ofReal r) νS) ^ r := by
            rw [← hLp]; exact mul_le_mul' le_rfl hm
    exact (measure_mono hsub).trans ((measure_union_le E1 E2).trans
      (add_le_add (hmarkov p_a hpa0 _ (hT_sm_hi m)) (hmarkov p_b hpb0 _ (hT_sm_lo m))))
  -- Step 3: Bound the `T_hi` sum via Hölder + Tonelli
  have hsum_hi :
      ∑' m : ℤ, ENNReal.ofReal (((2 : ℝ) ^ m) ^ p) *
          (ENNReal.ofReal (((2 : ℝ) ^ (m - 1)) ^ (-p_a)) * (eLpNorm (T_hi m) (ENNReal.ofReal p_a) νS) ^ p_a) ≤
        ENNReal.ofReal K_a * ∑' ℓ : ℤ, ENNReal.ofReal (((2 : ℝ) ^ ℓ) ^ p) * μ (A ℓ) := by
    have hterm_m : ∀ m : ℤ,
        (eLpNorm (T_hi m) (ENNReal.ofReal p_a) νS) ^ p_a ≤
          ENNReal.ofReal (C_a ^ p_a * (1 / (1 - r_a1)) ^ (p_a / qa)) *
            ∑' ℓ : ℤ, if m < ℓ then ENNReal.ofReal ((2 : ℝ) ^ (εa * p_a * ((ℓ - m : ℤ) : ℝ)) * ((2 : ℝ) ^ ℓ) ^ p_a) * μ (A ℓ) else 0 := by
      intro m
      let f_a : ℤ → ℝ≥0∞ := fun ℓ => if m < ℓ then ENNReal.ofReal ((2 : ℝ) ^ (-εa * qa * ((ℓ - m : ℤ) : ℝ))) else 0
      let h_a : ℤ → ℝ≥0∞ := fun ℓ => if m < ℓ then ENNReal.ofReal ((2 : ℝ) ^ (εa * p_a * ((ℓ - m : ℤ) : ℝ)) * ((2 : ℝ) ^ ℓ) ^ p_a) * μ (A ℓ) else 0
      have hfactor : ∀ ℓ : ℤ,
          (if m < ℓ then ENNReal.ofReal (C_a * (2 : ℝ) ^ ℓ) * (μ (A ℓ)) ^ (1 / p_a) else 0) =
          ENNReal.ofReal C_a * ((f_a ℓ) ^ (1 / qa) * (h_a ℓ) ^ (1 / p_a)) := by
        intro ℓ; by_cases hlt : m < ℓ
        · rw [ite_eq_left hlt]; dsimp only [f_a, h_a]; rw [ite_eq_left hlt, ite_eq_left hlt]
          rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.mpr hpa0).le,
            ENNReal.ofReal_rpow_of_nonneg (by positivity) (one_div_pos.mpr hconj_a.pos).le,
            ENNReal.ofReal_rpow_of_nonneg (by positivity) (one_div_pos.mpr hpa0).le,
            ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 2
          rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by norm_num),
            ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by positivity),
            mul_one_div_cancel hpa0.ne', Real.rpow_one,
            show -εa * qa * ((ℓ - m : ℤ) : ℝ) * (1 / qa) = -(εa * ((ℓ - m : ℤ) : ℝ)) by field_simp [hconj_a.pos.ne'],
            show εa * p_a * ((ℓ - m : ℤ) : ℝ) * (1 / p_a) = εa * ((ℓ - m : ℤ) : ℝ) by field_simp [hpa0.ne'],
            mul_assoc C_a, ← mul_assoc ((2 : ℝ) ^ _), ← Real.rpow_add (by norm_num),
            neg_add_cancel, Real.rpow_zero, one_mul]
        · rw [ite_eq_right hlt]; dsimp only [f_a, h_a]; rw [ite_eq_right hlt, ite_eq_right hlt,
            ENNReal.zero_rpow_of_pos (one_div_pos.mpr hconj_a.pos), zero_mul, mul_zero]
      have hfa_sum : ∑' ℓ : ℤ, f_a ℓ ≤ ENNReal.ofReal (1 / (1 - r_a1)) := by
        have h1 : ∑' ℓ : ℤ, f_a ℓ = ∑' n : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (-εa * qa * ((n + 1 : ℕ) : ℝ))) := by
          dsimp only [f_a]
          have hrew : ∀ ℓ : ℤ, (if m < ℓ then ENNReal.ofReal ((2 : ℝ) ^ (-εa * qa * ((ℓ - m : ℤ) : ℝ))) else 0) =
              if m + 1 ≤ ℓ then ENNReal.ofReal ((2 : ℝ) ^ (-εa * qa * ((ℓ - m : ℤ) : ℝ))) else 0 := fun ℓ => by
            by_cases h : m < ℓ
            · rw [ite_eq_left h, ite_eq_left (by omega)]
            · rw [ite_eq_right h, ite_eq_right (by omega)]
          simp_rw [hrew, hsum_ge (m + 1)]
          refine tsum_congr fun n => ?_; congr 3; push_cast; ring
        rw [h1]
        have hle_n : ∀ n : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (-εa * qa * ((n + 1 : ℕ) : ℝ))) ≤ ENNReal.ofReal (r_a1 ^ n) := by
          intro n; refine ENNReal.ofReal_le_ofReal ?_
          dsimp only [r_a1]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
          refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
          have hpos : 0 < εa * qa := mul_pos hεa_pos hconj_a.pos
          push_cast; nlinarith
        refine (tsum_le_tsum hle_n).trans (le_of_eq ?_)
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity)
          (summable_geometric_of_lt_one (by positivity) hra1_lt1),
          tsum_geometric_of_lt_one (by positivity) hra1_lt1, one_div]
      have hbase : eLpNorm (T_hi m) (ENNReal.ofReal p_a) νS ≤
          ENNReal.ofReal C_a * ((ENNReal.ofReal (1 / (1 - r_a1))) ^ (1 / qa) * (∑' ℓ : ℤ, h_a ℓ) ^ (1 / p_a)) := by
        refine (hghi_bound m).trans ?_
        simp_rw [hfactor]; rw [ENNReal.tsum_mul_left]
        refine mul_le_mul' le_rfl ((ennreal_tsum_rpow_mul_le hconj_a f_a h_a).trans
          (mul_le_mul' (ENNReal.rpow_le_rpow hfa_sum (one_div_pos.mpr hconj_a.pos).le) le_rfl))
      refine (ENNReal.rpow_le_rpow hbase hpa0.le).trans (le_of_eq ?_)
      rw [ENNReal.mul_rpow_of_nonneg _ _ hpa0.le, ENNReal.mul_rpow_of_nonneg _ _ hpa0.le,
        ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, one_div_mul_cancel hpa0.ne', ENNReal.rpow_one,
        ENNReal.ofReal_rpow_of_nonneg hCa_pos.le hpa0.le,
        ENNReal.ofReal_rpow_of_nonneg (div_nonneg zero_le_one (sub_nonneg.mpr hra1_lt1.le))
          (mul_nonneg (one_div_nonneg.mpr hconj_a.pos.le) hpa0.le),
        ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      rw [show 1 / qa * p_a = p_a / qa by ring]
    calc ∑' m : ℤ, ENNReal.ofReal (((2 : ℝ) ^ m) ^ p) *
            (ENNReal.ofReal (((2 : ℝ) ^ (m - 1)) ^ (-p_a)) * (eLpNorm (T_hi m) (ENNReal.ofReal p_a) νS) ^ p_a)
        ≤ ∑' m : ℤ, ENNReal.ofReal (((2 : ℝ) ^ m) ^ p) *
            (ENNReal.ofReal (((2 : ℝ) ^ (m - 1)) ^ (-p_a)) *
              (ENNReal.ofReal (C_a ^ p_a * (1 / (1 - r_a1)) ^ (p_a / qa)) *
                ∑' ℓ : ℤ, if m < ℓ then ENNReal.ofReal ((2 : ℝ) ^ (εa * p_a * ((ℓ - m : ℤ) : ℝ)) * ((2 : ℝ) ^ ℓ) ^ p_a) * μ (A ℓ) else 0)) :=
          tsum_le_tsum fun m => mul_le_mul' le_rfl (mul_le_mul' le_rfl (hterm_m m))
      _ = ENNReal.ofReal ((2 : ℝ) ^ p_a * C_a ^ p_a * (1 / (1 - r_a1)) ^ (p_a / qa)) *
            ∑' m : ℤ, ∑' ℓ : ℤ,
              if m < ℓ then ENNReal.ofReal ((2 : ℝ) ^ (-((p - p_a) / 2 * ((ℓ - m : ℤ) : ℝ))) * ((2 : ℝ) ^ ℓ) ^ p) * μ (A ℓ) else 0 := by
          rw [← ENNReal.tsum_mul_left]
          refine tsum_congr fun m => ?_
          rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
          refine tsum_congr fun ℓ => ?_
          by_cases hlt : m < ℓ
          · rw [ite_eq_left hlt, ite_eq_left hlt]
            simp only [← mul_assoc]
            congr 1
            rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
            congr 1
            have hpow_m : ((2 : ℝ) ^ m) ^ p * ((2 : ℝ) ^ (m - 1)) ^ (-p_a) *
                ((2 : ℝ) ^ (εa * p_a * ((ℓ - m : ℤ) : ℝ)) * ((2 : ℝ) ^ ℓ) ^ p_a) =
                (2 : ℝ) ^ p_a * ((2 : ℝ) ^ (-((p - p_a) / 2 * ((ℓ - m : ℤ) : ℝ))) * ((2 : ℝ) ^ ℓ) ^ p) := by
              rw [← Real.rpow_intCast (2 : ℝ) m, ← Real.rpow_intCast (2 : ℝ) (m - 1), ← Real.rpow_intCast (2 : ℝ) ℓ,
                ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num),
                ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num),
                ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num),
                ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
              congr 1; dsimp only [εa]; push_cast
              have hcancel : (p - p_a) / (2 * p_a) * p_a = (p - p_a) / 2 := by field_simp [hpa0.ne']
              rw [hcancel]; ring
            linear_combination (C_a ^ p_a * (1 / (1 - r_a1)) ^ (p_a / qa)) * hpow_m
          · rw [ite_eq_right hlt, ite_eq_right hlt]; simp
      _ = ENNReal.ofReal ((2 : ℝ) ^ p_a * C_a ^ p_a * (1 / (1 - r_a1)) ^ (p_a / qa)) *
            ∑' ℓ : ℤ, (∑' m : ℤ, if m < ℓ then ENNReal.ofReal ((2 : ℝ) ^ (-((p - p_a) / 2 * ((ℓ - m : ℤ) : ℝ)))) else 0) *
              (ENNReal.ofReal (((2 : ℝ) ^ ℓ) ^ p) * μ (A ℓ)) := by
          rw [tsum_comm]
          congr 1; refine tsum_congr fun ℓ => ?_
          rw [← ENNReal.tsum_mul_right]
          refine tsum_congr fun m => ?_
          by_cases hlt : m < ℓ
          · rw [ite_eq_left hlt, ite_eq_left hlt, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
          · rw [ite_eq_right hlt, ite_eq_right hlt, zero_mul]
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ p_a * C_a ^ p_a * (1 / (1 - r_a1)) ^ (p_a / qa)) *
            ∑' ℓ : ℤ, ENNReal.ofReal (1 / (1 - r_a2)) * (ENNReal.ofReal (((2 : ℝ) ^ ℓ) ^ p) * μ (A ℓ)) := by
          refine mul_le_mul' le_rfl (tsum_le_tsum fun ℓ => mul_le_mul' ?_ le_rfl)
          rw [hsum_lt ℓ]
          have hle_n : ∀ n : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (-((p - p_a) / 2 * ((ℓ - (ℓ - 1 - (n : ℤ)) : ℤ) : ℝ)))) ≤
              ENNReal.ofReal (r_a2 ^ n) := by
            intro n; refine ENNReal.ofReal_le_ofReal ?_
            dsimp only [r_a2]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
            refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
            push_cast; nlinarith
          refine (tsum_le_tsum hle_n).trans (le_of_eq ?_)
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity)
            (summable_geometric_of_lt_one (by positivity) hra2_lt1),
            tsum_geometric_of_lt_one (by positivity) hra2_lt1, one_div]
      _ = ENNReal.ofReal K_a * ∑' ℓ : ℤ, ENNReal.ofReal (((2 : ℝ) ^ ℓ) ^ p) * μ (A ℓ) := by
          rw [ENNReal.tsum_mul_left, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), hKa]
  -- Step 4: Bound the `T_lo` sum via Hölder + Tonelli
  have hsum_lo :
      ∑' m : ℤ, ENNReal.ofReal (((2 : ℝ) ^ m) ^ p) *
          (ENNReal.ofReal (((2 : ℝ) ^ (m - 1)) ^ (-p_b)) * (eLpNorm (T_lo m) (ENNReal.ofReal p_b) νS) ^ p_b) ≤
        ENNReal.ofReal K_b * ∑' ℓ : ℤ, ENNReal.ofReal (((2 : ℝ) ^ ℓ) ^ p) * μ (A ℓ) := by
    have hterm_m : ∀ m : ℤ,
        (eLpNorm (T_lo m) (ENNReal.ofReal p_b) νS) ^ p_b ≤
          ENNReal.ofReal (C_b ^ p_b * (1 / (1 - r_b1)) ^ (p_b / qb)) *
            ∑' ℓ : ℤ, if ℓ ≤ m then ENNReal.ofReal ((2 : ℝ) ^ (εb * p_b * ((m - ℓ : ℤ) : ℝ)) * ((2 : ℝ) ^ ℓ) ^ p_b) * μ (A ℓ) else 0 := by
      intro m
      let f_b : ℤ → ℝ≥0∞ := fun ℓ => if ℓ ≤ m then ENNReal.ofReal ((2 : ℝ) ^ (-εb * qb * ((m - ℓ : ℤ) : ℝ))) else 0
      let h_b : ℤ → ℝ≥0∞ := fun ℓ => if ℓ ≤ m then ENNReal.ofReal ((2 : ℝ) ^ (εb * p_b * ((m - ℓ : ℤ) : ℝ)) * ((2 : ℝ) ^ ℓ) ^ p_b) * μ (A ℓ) else 0
      have hfactor : ∀ ℓ : ℤ,
          (if ℓ ≤ m then ENNReal.ofReal (C_b * (2 : ℝ) ^ ℓ) * (μ (A ℓ)) ^ (1 / p_b) else 0) =
          ENNReal.ofReal C_b * ((f_b ℓ) ^ (1 / qb) * (h_b ℓ) ^ (1 / p_b)) := by
        intro ℓ; by_cases hle : ℓ ≤ m
        · rw [ite_eq_left hle]; dsimp only [f_b, h_b]; rw [ite_eq_left hle, ite_eq_left hle]
          rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.mpr hpb0).le,
            ENNReal.ofReal_rpow_of_nonneg (by positivity) (one_div_pos.mpr hconj_b.pos).le,
            ENNReal.ofReal_rpow_of_nonneg (by positivity) (one_div_pos.mpr hpb0).le,
            ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 2
          rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by norm_num),
            ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by positivity),
            mul_one_div_cancel hpb0.ne', Real.rpow_one,
            show -εb * qb * ((m - ℓ : ℤ) : ℝ) * (1 / qb) = -(εb * ((m - ℓ : ℤ) : ℝ)) by field_simp [hconj_b.pos.ne'],
            show εb * p_b * ((m - ℓ : ℤ) : ℝ) * (1 / p_b) = εb * ((m - ℓ : ℤ) : ℝ) by field_simp [hpb0.ne'],
            mul_assoc C_b, ← mul_assoc ((2 : ℝ) ^ _), ← Real.rpow_add (by norm_num),
            neg_add_cancel, Real.rpow_zero, one_mul]
        · rw [ite_eq_right hle]; dsimp only [f_b, h_b]; rw [ite_eq_right hle, ite_eq_right hle,
            ENNReal.zero_rpow_of_pos (one_div_pos.mpr hconj_b.pos), zero_mul, mul_zero]
      have hfb_sum : ∑' ℓ : ℤ, f_b ℓ = ENNReal.ofReal (1 / (1 - r_b1)) := by
        have h1 : ∑' ℓ : ℤ, f_b ℓ = ∑' n : ℕ, ENNReal.ofReal (r_b1 ^ n) := by
          dsimp only [f_b]
          have hrew : ∀ ℓ : ℤ, (if ℓ ≤ m then ENNReal.ofReal ((2 : ℝ) ^ (-εb * qb * ((m - ℓ : ℤ) : ℝ))) else 0) =
              if ℓ < m + 1 then ENNReal.ofReal ((2 : ℝ) ^ (-εb * qb * ((m - ℓ : ℤ) : ℝ))) else 0 := fun ℓ => by
            by_cases h : ℓ ≤ m
            · rw [ite_eq_left h, ite_eq_left (by omega)]
            · rw [ite_eq_right h, ite_eq_right (by omega)]
          simp_rw [hrew, hsum_lt (m + 1)]
          refine tsum_congr fun n => ?_; congr 1
          dsimp only [r_b1]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
          congr 1; push_cast; ring
        rw [h1, ← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity)
          (summable_geometric_of_lt_one (by positivity) hrb1_lt1),
          tsum_geometric_of_lt_one (by positivity) hrb1_lt1, one_div]
      have hbase : eLpNorm (T_lo m) (ENNReal.ofReal p_b) νS ≤
          ENNReal.ofReal C_b * ((ENNReal.ofReal (1 / (1 - r_b1))) ^ (1 / qb) * (∑' ℓ : ℤ, h_b ℓ) ^ (1 / p_b)) := by
        refine (hglo_bound m).trans ?_
        simp_rw [hfactor]; rw [ENNReal.tsum_mul_left, ← hfb_sum]
        exact mul_le_mul' le_rfl (ennreal_tsum_rpow_mul_le hconj_b f_b h_b)
      refine (ENNReal.rpow_le_rpow hbase hpb0.le).trans (le_of_eq ?_)
      rw [ENNReal.mul_rpow_of_nonneg _ _ hpb0.le, ENNReal.mul_rpow_of_nonneg _ _ hpb0.le,
        ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, one_div_mul_cancel hpb0.ne', ENNReal.rpow_one,
        ENNReal.ofReal_rpow_of_nonneg hCb_pos.le hpb0.le,
        ENNReal.ofReal_rpow_of_nonneg (div_nonneg zero_le_one (sub_nonneg.mpr hrb1_lt1.le))
          (mul_nonneg (one_div_nonneg.mpr hconj_b.pos.le) hpb0.le),
        ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      rw [show 1 / qb * p_b = p_b / qb by ring]
    calc ∑' m : ℤ, ENNReal.ofReal (((2 : ℝ) ^ m) ^ p) *
            (ENNReal.ofReal (((2 : ℝ) ^ (m - 1)) ^ (-p_b)) * (eLpNorm (T_lo m) (ENNReal.ofReal p_b) νS) ^ p_b)
        ≤ ∑' m : ℤ, ENNReal.ofReal (((2 : ℝ) ^ m) ^ p) *
            (ENNReal.ofReal (((2 : ℝ) ^ (m - 1)) ^ (-p_b)) *
              (ENNReal.ofReal (C_b ^ p_b * (1 / (1 - r_b1)) ^ (p_b / qb)) *
                ∑' ℓ : ℤ, if ℓ ≤ m then ENNReal.ofReal ((2 : ℝ) ^ (εb * p_b * ((m - ℓ : ℤ) : ℝ)) * ((2 : ℝ) ^ ℓ) ^ p_b) * μ (A ℓ) else 0)) :=
          tsum_le_tsum fun m => mul_le_mul' le_rfl (mul_le_mul' le_rfl (hterm_m m))
      _ = ENNReal.ofReal ((2 : ℝ) ^ p_b * C_b ^ p_b * (1 / (1 - r_b1)) ^ (p_b / qb)) *
            ∑' m : ℤ, ∑' ℓ : ℤ,
              if ℓ ≤ m then ENNReal.ofReal ((2 : ℝ) ^ (-((p_b - p) / 2 * ((m - ℓ : ℤ) : ℝ))) * ((2 : ℝ) ^ ℓ) ^ p) * μ (A ℓ) else 0 := by
          rw [← ENNReal.tsum_mul_left]
          refine tsum_congr fun m => ?_
          rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
          refine tsum_congr fun ℓ => ?_
          by_cases hle : ℓ ≤ m
          · rw [ite_eq_left hle, ite_eq_left hle]
            simp only [← mul_assoc]
            congr 1
            rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
            congr 1
            have hpow_m : ((2 : ℝ) ^ m) ^ p * ((2 : ℝ) ^ (m - 1)) ^ (-p_b) *
                ((2 : ℝ) ^ (εb * p_b * ((m - ℓ : ℤ) : ℝ)) * ((2 : ℝ) ^ ℓ) ^ p_b) =
                (2 : ℝ) ^ p_b * ((2 : ℝ) ^ (-((p_b - p) / 2 * ((m - ℓ : ℤ) : ℝ))) * ((2 : ℝ) ^ ℓ) ^ p) := by
              rw [← Real.rpow_intCast (2 : ℝ) m, ← Real.rpow_intCast (2 : ℝ) (m - 1), ← Real.rpow_intCast (2 : ℝ) ℓ,
                ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num),
                ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num),
                ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num),
                ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
              congr 1; dsimp only [εb]; push_cast
              have hcancel : (p_b - p) / (2 * p_b) * p_b = (p_b - p) / 2 := by field_simp [hpb0.ne']
              rw [hcancel]; ring
            linear_combination (C_b ^ p_b * (1 / (1 - r_b1)) ^ (p_b / qb)) * hpow_m
          · rw [ite_eq_right hle, ite_eq_right hle]; simp
      _ = ENNReal.ofReal ((2 : ℝ) ^ p_b * C_b ^ p_b * (1 / (1 - r_b1)) ^ (p_b / qb)) *
            ∑' ℓ : ℤ, (∑' m : ℤ, if ℓ ≤ m then ENNReal.ofReal ((2 : ℝ) ^ (-((p_b - p) / 2 * ((m - ℓ : ℤ) : ℝ)))) else 0) *
              (ENNReal.ofReal (((2 : ℝ) ^ ℓ) ^ p) * μ (A ℓ)) := by
          rw [tsum_comm]
          congr 1; refine tsum_congr fun ℓ => ?_
          rw [← ENNReal.tsum_mul_right]
          refine tsum_congr fun m => ?_
          by_cases hle : ℓ ≤ m
          · rw [ite_eq_left hle, ite_eq_left hle, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
          · rw [ite_eq_right hle, ite_eq_right hle, zero_mul]
      _ = ENNReal.ofReal ((2 : ℝ) ^ p_b * C_b ^ p_b * (1 / (1 - r_b1)) ^ (p_b / qb)) *
            ∑' ℓ : ℤ, ENNReal.ofReal (1 / (1 - r_b2)) * (ENNReal.ofReal (((2 : ℝ) ^ ℓ) ^ p) * μ (A ℓ)) := by
          congr 1; refine tsum_congr fun ℓ => ?_; congr 1
          rw [hsum_ge ℓ]
          have heq_n : ∀ n : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (-((p_b - p) / 2 * ((ℓ + (n : ℤ) - ℓ : ℤ) : ℝ)))) =
              ENNReal.ofReal (r_b2 ^ n) := fun n => by
            congr 1; dsimp only [r_b2]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
            congr 1; push_cast; ring
          simp_rw [heq_n]
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity)
            (summable_geometric_of_lt_one (by positivity) hrb2_lt1),
            tsum_geometric_of_lt_one (by positivity) hrb2_lt1, one_div]
      _ = ENNReal.ofReal K_b * ∑' ℓ : ℤ, ENNReal.ofReal (((2 : ℝ) ^ ℓ) ^ p) * μ (A ℓ) := by
          rw [ENNReal.tsum_mul_left, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), hKb]
  -- Step 5: Bound `∑' ℓ, 2^{ℓ p} μ (A ℓ) ≤ 2^p * ∫⁻ z, ‖G z‖ₑ ^ p ∂μ` and conclude!
  have hA_sum : ∑' ℓ : ℤ, ENNReal.ofReal (((2 : ℝ) ^ ℓ) ^ p) * μ (A ℓ) ≤
      ENNReal.ofReal ((2 : ℝ) ^ p) * ∫⁻ z : X, ‖G z‖ₑ ^ p ∂μ := by
    have hterm_ℓ : ∀ ℓ : ℤ, ENNReal.ofReal (((2 : ℝ) ^ ℓ) ^ p) * μ (A ℓ) ≤
        ENNReal.ofReal ((2 : ℝ) ^ p) * ∫⁻ z in A ℓ, ‖G z‖ₑ ^ p ∂μ := by
      intro ℓ
      rw [← lintegral_const_mul _ (hG_sm.measurable.eNorm.pow_const p), ← setLIntegral_const]
      refine setLIntegral_mono' (hA_m ℓ) fun z hz => ?_
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le,
        ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [← Real.mul_rpow (by norm_num) (norm_nonneg _)]
      refine Real.rpow_le_rpow (by positivity) ?_ hp0.le
      have h1 : (2 : ℝ) ^ ℓ = 2 * (2 : ℝ) ^ (ℓ - 1) := by rw [zpow_sub₀ (by norm_num), zpow_one]; ring
      linarith [hA_lower ℓ z hz]
    calc ∑' ℓ : ℤ, ENNReal.ofReal (((2 : ℝ) ^ ℓ) ^ p) * μ (A ℓ)
        ≤ ∑' ℓ : ℤ, ENNReal.ofReal ((2 : ℝ) ^ p) * ∫⁻ z in A ℓ, ‖G z‖ₑ ^ p ∂μ := tsum_le_tsum hterm_ℓ
      _ = ENNReal.ofReal ((2 : ℝ) ^ p) * ∑' ℓ : ℤ, ∫⁻ z in A ℓ, ‖G z‖ₑ ^ p ∂μ := ENNReal.tsum_mul_left
      _ = ENNReal.ofReal ((2 : ℝ) ^ p) * ∫⁻ z in ⋃ ℓ : ℤ, A ℓ, ‖G z‖ₑ ^ p ∂μ := by
          rw [lintegral_iUnion hA_m hA_disj]
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ p) * ∫⁻ z : X, ‖G z‖ₑ ^ p ∂μ :=
          mul_le_mul' le_rfl (setLIntegral_le_lintegral _ _)
  have hmain_p : ∫⁻ z : Y, ‖T z‖ₑ ^ p ∂νS ≤
      ENNReal.ofReal ((2 : ℝ) ^ (2 * p) * (K_a + K_b)) * ∫⁻ z : X, ‖G z‖ₑ ^ p ∂μ := by
    calc ∫⁻ z : Y, ‖T z‖ₑ ^ p ∂νS
        ≤ ENNReal.ofReal ((2 : ℝ) ^ p) * ∑' m : ℤ, ENNReal.ofReal (((2 : ℝ) ^ m) ^ p) * νS (D m) := hlayer
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ p) *
            ∑' m : ℤ, (ENNReal.ofReal (((2 : ℝ) ^ m) ^ p) *
                (ENNReal.ofReal (((2 : ℝ) ^ (m - 1)) ^ (-p_a)) * (eLpNorm (T_hi m) (ENNReal.ofReal p_a) νS) ^ p_a) +
              ENNReal.ofReal (((2 : ℝ) ^ m) ^ p) *
                (ENNReal.ofReal (((2 : ℝ) ^ (m - 1)) ^ (-p_b)) * (eLpNorm (T_lo m) (ENNReal.ofReal p_b) νS) ^ p_b)) := by
          refine mul_le_mul' le_rfl (tsum_le_tsum fun m => ?_)
          rw [← mul_add]; exact mul_le_mul' le_rfl (hDm_le m)
      _ = ENNReal.ofReal ((2 : ℝ) ^ p) *
            ((∑' m : ℤ, ENNReal.ofReal (((2 : ℝ) ^ m) ^ p) *
                (ENNReal.ofReal (((2 : ℝ) ^ (m - 1)) ^ (-p_a)) * (eLpNorm (T_hi m) (ENNReal.ofReal p_a) νS) ^ p_a)) +
              (∑' m : ℤ, ENNReal.ofReal (((2 : ℝ) ^ m) ^ p) *
                (ENNReal.ofReal (((2 : ℝ) ^ (m - 1)) ^ (-p_b)) * (eLpNorm (T_lo m) (ENNReal.ofReal p_b) νS) ^ p_b))) := by
          rw [tsum_add]
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ p) *
            (ENNReal.ofReal (K_a + K_b) * ∑' ℓ : ℤ, ENNReal.ofReal (((2 : ℝ) ^ ℓ) ^ p) * μ (A ℓ)) := by
          refine mul_le_mul' le_rfl ((add_le_add hsum_hi hsum_lo).trans (le_of_eq ?_))
          rw [← add_mul, ← ENNReal.ofReal_add hKa_pos.le hKb_pos.le]
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ p) *
            (ENNReal.ofReal (K_a + K_b) * (ENNReal.ofReal ((2 : ℝ) ^ p) * ∫⁻ z : X, ‖G z‖ₑ ^ p ∂μ)) :=
          mul_le_mul' le_rfl (mul_le_mul' le_rfl hA_sum)
      _ = ENNReal.ofReal ((2 : ℝ) ^ (2 * p) * (K_a + K_b)) * ∫⁻ z : X, ‖G z‖ₑ ^ p ∂μ := by
          have hre : ENNReal.ofReal ((2 : ℝ) ^ p) * (ENNReal.ofReal (K_a + K_b) * (ENNReal.ofReal ((2 : ℝ) ^ p) *
              ∫⁻ z : X, ‖G z‖ₑ ^ p ∂μ)) =
              (ENNReal.ofReal ((2 : ℝ) ^ p) * ENNReal.ofReal ((2 : ℝ) ^ p) * ENNReal.ofReal (K_a + K_b)) *
                ∫⁻ z : X, ‖G z‖ₑ ^ p ∂μ := by ring
          rw [hre]; congr 1
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← Real.rpow_add (by norm_num), show p + p = 2 * p by ring]
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top hT_sm_g.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top hG_sm.aestronglyMeasurable,
    ENNReal.toReal_ofReal hp0.le]
  refine (ENNReal.rpow_le_rpow hmain_p (one_div_pos.mpr hp0).le).trans (le_of_eq ?_)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.mpr hp0).le,
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (one_div_pos.mpr hp0).le, hCsw]

set_option maxHeartbeats 600000 in
/-- The interpolation step of Theorem 1.2(i). A single majorant controls every
component. The entry with index `k` belongs to the frequency piece `k + 1`.
All dependence on the continuous annular estimate is in the restricted bound. -/
private lemma dualWaveOp_sequence_strong_Lp (d : ℕ) (hd : 3 ≤ d)
    (hCont : ∀ p : ℝ, 1 < p → p < pCrit d → ContAnnularProp d p)
    (part : RadialDyadicPartition d)
    (hrestricted : ∀ (p : ℝ), 1 < p → p < pCrit d → ∃ C : ℝ, 0 < C ∧
      ∀ (g : ℕ → Space d × ℝ → ℂ) (E : Set (Space d × ℝ)),
        (∀ k, StronglyMeasurable (g k)) → MeasurableSet E → (volume.prod volume) E < ⊤ →
        (∀ k z, ‖g k z‖ ≤ 1) → (∀ k z, z ∉ E → g k z = 0) →
        (∃ R : ℝ, 0 < R ∧ ∀ k y s, g k (y, s) ≠ 0 → ‖y‖ ≤ R ∧ s ∈ Icc (1 : ℝ) 2) →
        ellpLpNorm (fun k => (2 : ℝ) ^ (-(((k + 1 : ℕ) : ℝ) * sPlus d (Real.conjExponent p)))) p
          (fun k => dualWaveOp part (k + 1) (g k)) ≤
          ENNReal.ofReal C * ((volume.prod volume) E) ^ (1 / p)) :
    ∀ (p : ℝ), 1 < p → p < pCrit d → ∃ C : ℝ, 0 < C ∧
      ∀ (g : ℕ → Space d × ℝ → ℂ) (G : Space d × ℝ → ℂ),
        (∀ k, StronglyMeasurable (g k)) → StronglyMeasurable G →
        (∀ k z, ‖g k z‖ ≤ ‖G z‖) →
        (∃ M R : ℝ, 0 < R ∧ (∀ z, ‖G z‖ ≤ M) ∧
          (∀ y s, G (y, s) ≠ 0 → ‖y‖ ≤ R ∧ s ∈ Icc (1 : ℝ) 2)) →
        ellpLpNorm (fun k => (2 : ℝ) ^ (-(((k + 1 : ℕ) : ℝ) * sPlus d (Real.conjExponent p)))) p
          (fun k => dualWaveOp part (k + 1) (g k)) ≤
          ENNReal.ofReal C * eLpNorm G (ENNReal.ofReal p) (volume.prod volume) := by
  clear hd hCont
  intro p hp1 hpc
  -- Choose endpoints `1 < p_a < p < p_b < pCrit d`
  let p_a : ℝ := (1 + p) / 2
  let p_b : ℝ := (p + pCrit d) / 2
  have hpa1 : 1 < p_a := by dsimp only [p_a]; linarith
  have hpap : p_a < p := by dsimp only [p_a]; linarith
  have hppb : p < p_b := by dsimp only [p_b]; linarith
  have hpbc : p_b < pCrit d := by dsimp only [p_b]; linarith
  have hpb0 : 0 < p_b := by linarith
  have hpb1 : 1 < p_b := hp1.trans hppb
  have hpac : p_a < pCrit d := hpap.trans hpc
  let μ : Measure (Space d × ℝ) := volume.prod volume
  -- Neither the weighted output measure nor the operator depends on the exponent.
  let νS : Measure (ℕ × Space d) :=
    (Measure.count.withDensity (fun k : ℕ => ENNReal.ofReal ((2 : ℝ) ^ (-(((k + 1 : ℕ) : ℝ) * (d : ℝ)))))).prod volume
  let TS : (ℕ → Space d × ℝ → ℂ) → ℕ × Space d → ℂ := fun h z =>
    (((2 : ℝ) ^ (((z.1 + 1 : ℕ) : ℝ) * (((d : ℝ) + 1) / 2)) : ℝ) : ℂ) * dualWaveOp part (z.1 + 1) (h z.1) z.2
  have hTS_sm : ∀ h : ℕ → Space d × ℝ → ℂ,
      (∀ k, StronglyMeasurable (dualWaveOp part (k + 1) (h k))) → StronglyMeasurable (TS h) :=
    fun h hh => stronglyMeasurable_nat_prod (f := fun k x =>
      (((2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * (((d : ℝ) + 1) / 2)) : ℝ) : ℂ) *
        dualWaveOp part (k + 1) (h k) x) fun k => stronglyMeasurable_const.mul (hh k)
  have hSW_eq : ∀ (r : ℝ), 1 < r → ∀ (h : ℕ → Space d × ℝ → ℂ),
      (∀ k : ℕ, StronglyMeasurable (dualWaveOp part (k + 1) (h k))) →
      eLpNorm (TS h) (ENNReal.ofReal r) νS =
        ellpLpNorm (fun k => (2 : ℝ) ^ (-(((k + 1 : ℕ) : ℝ) * sPlus d (Real.conjExponent r)))) r
          (fun k => dualWaveOp part (k + 1) (h k)) := by
    intro r hr1 h hh_sm
    have hr0 : 0 < r := by linarith
    have hne : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.mpr hr0).ne'
    have hT_sm := hTS_sm h hh_sm
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hne ENNReal.ofReal_ne_top hT_sm.aestronglyMeasurable,
      ENNReal.toReal_ofReal hr0.le, lintegral_prod _ (hT_sm.measurable.eNorm.pow_const r).aemeasurable,
      lintegral_withDensity_eq_lintegral_mul _ (measurable_of_countable _)
        (measurable_of_countable _),
      lintegral_count]
    unfold ellpLpNorm
    congr 1; refine tsum_congr fun k => ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ hr0.le,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hne ENNReal.ofReal_ne_top (hh_sm k).aestronglyMeasurable,
      ENNReal.toReal_ofReal hr0.le, ← ENNReal.rpow_mul, one_div_mul_cancel hr0.ne', ENNReal.rpow_one]
    have hinner : ∫⁻ x : Space d, ‖TS h (k, x)‖ₑ ^ r =
        (ENNReal.ofReal ((2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * (((d : ℝ) + 1) / 2)))) ^ r *
          ∫⁻ x : Space d, ‖dualWaveOp part (k + 1) (h k) x‖ₑ ^ r := by
      rw [← lintegral_const_mul _ ((hh_sm k).measurable.eNorm.pow_const r)]
      refine lintegral_congr fun x => ?_
      dsimp only [TS]
      rw [eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ hr0.le,
        ← ofReal_norm ((((2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * (((d : ℝ) + 1) / 2)) : ℝ) : ℂ)),
        Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    simp only [Pi.mul_apply]
    rw [hinner, ← mul_assoc]
    congr 1
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hr0.le,
      ENNReal.ofReal_rpow_of_nonneg (by positivity) hr0.le,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
    congr 1
    unfold sPlus Real.conjExponent
    have hr_sub : r - 1 ≠ 0 := (sub_pos.mpr hr1).ne'
    field_simp [hr0.ne', hr_sub]; ring
  -- Rescale the restricted bound once, for any common support and dyadic height.
  have hscaled : ∀ r : ℝ, 1 < r → r < pCrit d → ∃ C : ℝ, 0 < C ∧
      ∀ (h : ℕ → Space d × ℝ → ℂ) (E : Set (Space d × ℝ)) (ℓ : ℤ),
        (∀ k, StronglyMeasurable (h k)) → MeasurableSet E → μ E < ⊤ →
        (∀ k z, ‖h k z‖ ≤ (2 : ℝ) ^ ℓ) → (∀ k z, z ∉ E → h k z = 0) →
        (∃ R : ℝ, 0 < R ∧ ∀ k y s, h k (y, s) ≠ 0 → ‖y‖ ≤ R ∧ s ∈ Icc (1 : ℝ) 2) →
        eLpNorm (TS h) (ENNReal.ofReal r) νS ≤
          ENNReal.ofReal (C * (2 : ℝ) ^ ℓ) * (μ E) ^ (1 / r) := by
    intro r hr1 hrc
    obtain ⟨C, hC, hrest⟩ := hrestricted r hr1 hrc
    refine ⟨C, hC, ?_⟩
    intro h E ℓ hh hE hE_lt hbd hE_supp hR'
    obtain ⟨R, hR, hsupp⟩ := hR'
    let u : ℕ → Space d × ℝ → ℂ := fun k z => (((2 : ℝ) ^ (-ℓ) : ℝ) : ℂ) * h k z
    have hu_sm : ∀ k, StronglyMeasurable (u k) := fun k =>
      stronglyMeasurable_const.mul (hh k)
    have hu_le : ∀ k z, ‖u k z‖ ≤ 1 := by
      intro k z
      dsimp only [u]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), zpow_neg]
      exact (mul_le_mul_of_nonneg_left (hbd k z) (by positivity)).trans_eq
        (inv_mul_cancel₀ (by positivity))
    have hu_E : ∀ k z, z ∉ E → u k z = 0 := fun k z hz => by
      dsimp only [u]
      rw [hE_supp k z hz, mul_zero]
    have hu_R : ∀ k y s, u k (y, s) ≠ 0 → ‖y‖ ≤ R ∧ s ∈ Icc (1 : ℝ) 2 := by
      intro k y s hne
      exact hsupp k y s (fun he => hne (by simp [u, he]))
    have huT : ∀ k, StronglyMeasurable (dualWaveOp part (k + 1) (u k)) := fun k =>
      (dualWaveOp_linear_and_sm part (k + 1) (by omega)).1 (u k) (hu_sm k)
        ⟨1, R, hR, hu_le k, hu_R k⟩
    have hT_eq : TS h = fun z => (((2 : ℝ) ^ ℓ : ℝ) : ℂ) * TS u z := by
      funext ⟨k, x⟩
      dsimp only [TS, u]
      rw [(dualWaveOp_linear_and_sm part (k + 1) (by omega)).2.2
        (((2 : ℝ) ^ (-ℓ) : ℝ) : ℂ) (h k) x]
      have hinv : (((2 : ℝ) ^ ℓ : ℝ) : ℂ) * (((2 : ℝ) ^ (-ℓ) : ℝ) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, zpow_neg, mul_inv_cancel₀ (by positivity), Complex.ofReal_one]
      rw [mul_left_comm (((2 : ℝ) ^ ℓ : ℝ) : ℂ), ← mul_assoc (((2 : ℝ) ^ ℓ : ℝ) : ℂ),
        hinv, one_mul]
    rw [hT_eq]
    refine (eLpNorm_const_smul_le (c := (((2 : ℝ) ^ ℓ : ℝ) : ℂ))).trans ?_
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (by positivity), hSW_eq r hr1 u huT]
    refine (mul_le_mul' le_rfl (hrest u E hu_sm hE hE_lt hu_le hu_E ⟨R, hR, hu_R⟩)).trans_eq ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), mul_comm ((2 : ℝ) ^ ℓ) C]
  obtain ⟨C_a, hCa_pos, hrest_a⟩ := hscaled p_a hpa1 hpac
  obtain ⟨C_b, hCb_pos, hrest_b⟩ := hscaled p_b hpb1 hpbc
  obtain ⟨C, hC, hinterp⟩ := wave_dyadic_interpolation μ νS p_a p p_b C_a C_b
    hpa1 hpap hppb hCa_pos hCb_pos
  refine ⟨C, hC, ?_⟩
  intro g G hg_sm hG_sm hdom hcompact
  obtain ⟨M, R, hR, hM, hsupp⟩ := hcompact
  -- All coordinates vanish on the zero set of G, including outside the support box.
  have hzero : ∀ k z, G z = 0 → g k z = 0 := by
    intro k z hz
    exact norm_le_zero_iff.mp ((hdom k z).trans_eq (by rw [hz, norm_zero]))
  have hg_R : ∀ k y s, g k (y, s) ≠ 0 → ‖y‖ ≤ R ∧ s ∈ Icc (1 : ℝ) 2 :=
    fun k y s hne => hsupp y s (fun hz => hne (hzero k _ hz))
  have hsm_g : ∀ k, StronglyMeasurable (dualWaveOp part (k + 1) (g k)) := fun k =>
    (dualWaveOp_linear_and_sm part (k + 1) (by omega)).1 (g k) (hg_sm k)
      ⟨M, R, hR, fun z => (hdom k z).trans (hM z), hg_R k⟩
  have hT_sm_g := hTS_sm g hsm_g
  rw [← hSW_eq p hp1 g hsm_g]
  let Kset : Set (Space d × ℝ) := Metric.closedBall (0 : Space d) R ×ˢ Icc (1 : ℝ) 2
  have hKset_m : MeasurableSet Kset := measurableSet_closedBall.prod measurableSet_Icc
  have hKset_lt : μ Kset < ⊤ := by
    rw [show μ Kset = volume (Metric.closedBall (0 : Space d) R) * volume (Icc (1 : ℝ) 2)
      from Measure.prod_prod _ _]
    exact ENNReal.mul_lt_top (isCompact_closedBall (0 : Space d) R).measure_lt_top (by rw [Real.volume_Icc]; norm_num)
  have hG_Ksupp : ∀ z, z ∉ Kset → G z = 0 := fun ⟨y, s⟩ hz => by
    by_contra hne; exact hz ⟨mem_closedBall_zero_iff.mpr (hsupp y s hne).1, (hsupp y s hne).2⟩
  -- Dyadic level sets `A ℓ = {2^{ℓ-1} < ‖G z‖ ≤ 2^ℓ}` for every coordinate
  let A : ℤ → Set (Space d × ℝ) := fun ℓ =>
    {z : Space d × ℝ | (2 : ℝ) ^ (ℓ - 1) < ‖G z‖ ∧ ‖G z‖ ≤ (2 : ℝ) ^ ℓ}
  have hA_m : ∀ ℓ : ℤ, MeasurableSet (A ℓ) := fun ℓ =>
    (measurableSet_lt measurable_const hG_sm.norm.measurable).inter
      (measurableSet_le hG_sm.norm.measurable measurable_const)
  have hA_sub : ∀ ℓ : ℤ, A ℓ ⊆ Kset := fun ℓ z hz => by
    by_contra hnot
    have h0 : G z = 0 := hG_Ksupp z hnot
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (ℓ - 1) := by positivity
    have hlt : (2 : ℝ) ^ (ℓ - 1) < ‖G z‖ := hz.1
    rw [h0, norm_zero] at hlt; linarith
  have hA_lt : ∀ ℓ : ℤ, μ (A ℓ) < ⊤ := fun ℓ => (measure_mono (hA_sub ℓ)).trans_lt hKset_lt
  have hA_disj : Pairwise (fun ℓ₁ ℓ₂ : ℤ => Disjoint (A ℓ₁) (A ℓ₂)) := by
    intro ℓ₁ ℓ₂ hne
    rw [Set.disjoint_left]
    intro z h1 h2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hpow : (2 : ℝ) ^ ℓ₁ ≤ (2 : ℝ) ^ (ℓ₂ - 1) := zpow_le_zpow_right₀ (by norm_num) (by omega)
      linarith [h1.2, h2.1]
    · have hpow : (2 : ℝ) ^ ℓ₂ ≤ (2 : ℝ) ^ (ℓ₁ - 1) := zpow_le_zpow_right₀ (by norm_num) (by omega)
      linarith [h2.2, h1.1]
  -- Cut every input by the same indicator. The support radius is uniform in k.
  let cut : Set (Space d × ℝ) → ℕ → Space d × ℝ → ℂ := fun E k => E.indicator (g k)
  have hcut_sm : ∀ E, MeasurableSet E → ∀ k, StronglyMeasurable (cut E k) :=
    fun E hE k => (hg_sm k).indicator hE
  have hcut_dom : ∀ E k z, ‖cut E k z‖ ≤ ‖G z‖ := by
    intro E k z
    dsimp only [cut]
    by_cases hz : z ∈ E
    · rw [Set.indicator_of_mem hz]
      exact hdom k z
    · rw [Set.indicator_of_notMem hz, norm_zero]
      exact norm_nonneg _
  have hcut_R : ∀ E k y s, cut E k (y, s) ≠ 0 → ‖y‖ ≤ R ∧ s ∈ Icc (1 : ℝ) 2 := by
    intro E k y s hne
    apply hg_R k y s
    intro he
    exact hne (by simp [cut, Set.indicator, he])
  have hcut_bd : ∀ E k, ∃ M' R' : ℝ, 0 < R' ∧ (∀ z, ‖cut E k z‖ ≤ M') ∧
      (∀ y s, cut E k (y, s) ≠ 0 → ‖y‖ ≤ R' ∧ s ∈ Icc (1 : ℝ) 2) :=
    fun E k => ⟨M, R, hR, fun z => (hcut_dom E k z).trans (hM z), hcut_R E k⟩
  have hT_cut_sm : ∀ E, MeasurableSet E → StronglyMeasurable (TS (cut E)) :=
    fun E hE => hTS_sm (cut E) fun k =>
      (dualWaveOp_linear_and_sm part (k + 1) (by omega)).1
        (cut E k) (hcut_sm E hE k) (hcut_bd E k)
  have hT_add : ∀ (f : ℕ → Space d × ℝ → ℂ) E F, MeasurableSet E → MeasurableSet F →
      (∀ k z, f k z = cut E k z + cut F k z) →
      ∀ z, TS f z = TS (cut E) z + TS (cut F) z := by
    intro f E F hE hF heq ⟨k, x⟩
    dsimp only [TS]
    rw [show f k = fun z => cut E k z + cut F k z from funext (heq k),
      (dualWaveOp_linear_and_sm part (k + 1) (by omega)).2.1 _ _
        (hcut_sm E hE k) (hcut_sm F hF k) (hcut_bd E k) (hcut_bd F k) x, mul_add]
  let H : ℤ → Set (Space d × ℝ) := fun m => {z | (2 : ℝ) ^ m < ‖G z‖}
  let L : ℤ → Set (Space d × ℝ) := fun m => {z | ‖G z‖ ≤ (2 : ℝ) ^ m}
  have hH : ∀ m, MeasurableSet (H m) := fun _ =>
    measurableSet_lt measurable_const hG_sm.norm.measurable
  have hL : ∀ m, MeasurableSet (L m) := fun _ =>
    measurableSet_le hG_sm.norm.measurable measurable_const
  have hT_split : ∀ m z, TS g z = TS (cut (H m)) z + TS (cut (L m)) z := by
    intro m
    refine hT_add g (H m) (L m) (hH m) (hL m) ?_
    intro k z
    dsimp only [cut, H, L]
    by_cases h : (2 : ℝ) ^ m < ‖G z‖
    · rw [Set.indicator_of_mem h, Set.indicator_of_notMem (not_le.mpr h), add_zero]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_mem (not_lt.mp h), zero_add]
  -- Consecutive cutoffs differ by exactly one common dyadic piece.
  have hstep : ∀ m z, TS (cut (L (m + 1))) z =
      TS (cut (A (m + 1))) z + TS (cut (L m)) z := by
    intro m
    refine hT_add _ _ _ (hA_m (m + 1)) (hL m) ?_
    intro k z
    dsimp only [cut, A, L]
    rw [add_sub_cancel_right]
    by_cases hz : ‖G z‖ ≤ (2 : ℝ) ^ m
    · have hz' := hz.trans (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
        (show m ≤ m + 1 by omega))
      simp [Set.indicator, hz, hz', not_lt.mpr hz]
    · simp [Set.indicator, hz, not_le.mp hz]
  have htel : ∀ a b : ℤ, a ≤ b → ∀ z,
      TS (cut (L b)) z =
        (∑ ℓ ∈ Finset.Ioc a b, TS (cut (A ℓ)) z) + TS (cut (L a)) z := by
    intro a b hab
    induction b, hab using Int.leInduction with
    | base => simp
    | succ b hab ih =>
      intro z
      rw [hstep b z, ih z, ← Finset.insert_Ioc_right_eq_Ioc_add_one hab,
        Finset.sum_insert (by simp), add_assoc]
  have hpiece_le : ∀ ℓ k z, ‖cut (A ℓ) k z‖ ≤ (2 : ℝ) ^ ℓ := by
    intro ℓ k z
    by_cases hz : z ∈ A ℓ
    · exact (hcut_dom _ _ _).trans hz.2
    · rw [show cut (A ℓ) k z = 0 from Set.indicator_of_notMem hz _, norm_zero]
      positivity
  have hpiece_supp : ∀ ℓ k z, z ∉ A ℓ → cut (A ℓ) k z = 0 :=
    fun _ _ _ hz => Set.indicator_of_notMem hz _
  have hpiece_bd_a := fun ℓ => hrest_a (cut (A ℓ)) (A ℓ) ℓ (hcut_sm _ (hA_m ℓ))
    (hA_m ℓ) (hA_lt ℓ) (hpiece_le ℓ) (hpiece_supp ℓ) ⟨R, hR, hcut_R _⟩
  have hpiece_bd_b := fun ℓ => hrest_b (cut (A ℓ)) (A ℓ) ℓ (hcut_sm _ (hA_m ℓ))
    (hA_m ℓ) (hA_lt ℓ) (hpiece_le ℓ) (hpiece_supp ℓ) ⟨R, hR, hcut_R _⟩
  have heLp_finset_sum : ∀ (r : ℝ), 1 ≤ r → ∀ (s : Finset ℤ),
      eLpNorm (fun z => ∑ ℓ ∈ s, TS (cut (A ℓ)) z) (ENNReal.ofReal r) νS ≤
        ∑ ℓ ∈ s, eLpNorm (TS (cut (A ℓ))) (ENNReal.ofReal r) νS := by
    intro r hr s
    have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal r := by rw [ENNReal.one_le_ofReal]; exact hr
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s' ha ih =>
      simp_rw [Finset.sum_cons]
      exact (eLpNorm_add_le h1).trans (add_le_add le_rfl ih)
  refine hinterp G A (TS g) (fun m => TS (cut (H m))) (fun m => TS (cut (L m)))
    hG_sm hA_m hA_disj (fun _ _ hz => hz.1) hT_sm_g
    (fun m => hT_cut_sm _ (hH m)) (fun m => hT_cut_sm _ (hL m)) hT_split ?_ ?_
  · -- Above level m, boundedness of G gives a finite sum.
    intro m
    obtain ⟨N, hN⟩ := exists_nat_gt M
    let L_hi : ℤ := max m (N : ℤ)
    have htop : cut (L L_hi) = g := by
      funext k z
      have hpow : (N : ℝ) ≤ (2 : ℝ) ^ N := by exact_mod_cast (Nat.lt_two_pow_self (n := N)).le
      have hz : z ∈ L L_hi := by
        refine (hM z).trans (hN.le.trans (hpow.trans ?_))
        rw [← zpow_natCast]
        exact zpow_le_zpow_right₀ (by norm_num) (le_max_right _ _)
      exact Set.indicator_of_mem hz _
    have hhi : TS (cut (H m)) = fun z => ∑ ℓ ∈ Finset.Ioc m L_hi, TS (cut (A ℓ)) z := by
      funext z
      refine add_right_cancel (show TS (cut (H m)) z + TS (cut (L m)) z =
        (∑ ℓ ∈ Finset.Ioc m L_hi, TS (cut (A ℓ)) z) + TS (cut (L m)) z from ?_)
      rw [← hT_split m z, ← htop]
      exact htel m L_hi (le_max_left _ _) z
    rw [hhi]
    refine (heLp_finset_sum p_a hpa1.le _).trans ((Finset.sum_le_sum fun ℓ _ => hpiece_bd_a ℓ).trans ?_)
    refine le_trans ?_ (sum_le_tsum (Finset.Ioc m L_hi))
    exact le_of_eq (Finset.sum_congr rfl fun ℓ hℓ => (ite_eq_left (Finset.mem_Ioc.mp hℓ).1).symm)
  · -- Below level m, keep finitely many pieces and bound the rest on the whole box.
    intro m
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    have hε_pos : (0 : ℝ) < (ε : ℝ) := NNReal.coe_pos.mpr hε
    let B_rem : ℝ := C_b * (2 : ℝ) ^ m * ((μ Kset) ^ (1 / p_b)).toReal + 1
    have hB_pos : 0 < B_rem := by positivity
    obtain ⟨N, hN⟩ := exists_nat_gt (B_rem / (ε : ℝ))
    let m_lo : ℤ := m - (N : ℤ)
    have hrem_bd : eLpNorm (TS (cut (L m_lo))) (ENNReal.ofReal p_b) νS ≤ (ε : ℝ≥0∞) := by
      have hrem_le : ∀ k z, ‖cut (L m_lo) k z‖ ≤ (2 : ℝ) ^ m_lo := by
        intro k z
        by_cases hz : z ∈ L m_lo
        · exact (hcut_dom _ _ _).trans hz
        · rw [show cut (L m_lo) k z = 0 from Set.indicator_of_notMem hz _, norm_zero]
          positivity
      have hrem_supp : ∀ k z, z ∉ Kset → cut (L m_lo) k z = 0 := by
        intro k z hz
        exact norm_le_zero_iff.mp ((hcut_dom _ _ _).trans_eq (by rw [hG_Ksupp z hz, norm_zero]))
      refine (hrest_b _ Kset m_lo (hcut_sm _ (hL m_lo)) hKset_m hKset_lt
        hrem_le hrem_supp ⟨R, hR, hcut_R _⟩).trans ?_
      have hK_lt_rpow : (μ Kset) ^ (1 / p_b) ≠ ⊤ :=
        (ENNReal.rpow_lt_top_of_nonneg (one_div_pos.mpr hpb0).le hKset_lt.ne).ne
      rw [← ENNReal.ofReal_toReal hK_lt_rpow, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_coe_nnreal]
      refine ENNReal.ofReal_le_ofReal ?_
      have h2mlo : (2 : ℝ) ^ m_lo = (2 : ℝ) ^ m / (2 : ℝ) ^ N := by
        dsimp only [m_lo]; rw [zpow_sub₀ (by norm_num), zpow_natCast]
      rw [h2mlo]
      have hN_le : (N : ℝ) ≤ (2 : ℝ) ^ N := by exact_mod_cast (Nat.lt_two_pow_self (n := N)).le
      have hdiv : B_rem / (2 : ℝ) ^ N ≤ (ε : ℝ) := by
        rw [div_le_iff₀ (by positivity)]
        have := (div_lt_iff₀ hε_pos).mp hN
        nlinarith
      calc C_b * ((2 : ℝ) ^ m / (2 : ℝ) ^ N) * ((μ Kset) ^ (1 / p_b)).toReal
          = (C_b * (2 : ℝ) ^ m * ((μ Kset) ^ (1 / p_b)).toReal) / (2 : ℝ) ^ N := by ring
        _ ≤ B_rem / (2 : ℝ) ^ N := div_le_div_of_nonneg_right (by dsimp only [B_rem]; linarith) (by positivity)
        _ ≤ (ε : ℝ) := hdiv
    have hT_de : TS (cut (L m)) =
        (fun z => ∑ ℓ ∈ Finset.Ioc m_lo m, TS (cut (A ℓ)) z) + TS (cut (L m_lo)) :=
      funext (htel m_lo m (by dsimp only [m_lo]; omega))
    rw [hT_de]
    have h1b : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p_b := by rw [ENNReal.one_le_ofReal]; exact hpb1.le
    refine (eLpNorm_add_le h1b).trans (add_le_add ?_ hrem_bd)
    refine (heLp_finset_sum p_b hpb1.le _).trans ((Finset.sum_le_sum fun ℓ _ => hpiece_bd_b ℓ).trans ?_)
    refine le_trans ?_ (sum_le_tsum (Finset.Ioc m_lo m))
    exact le_of_eq (Finset.sum_congr rfl fun ℓ hℓ => (ite_eq_left (Finset.mem_Ioc.mp hℓ).2).symm)

end

end ZeroLossLocalSmoothing.Proofs
