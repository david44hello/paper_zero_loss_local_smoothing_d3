-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ZeroLossLocalSmoothing.Proofs.Wave2Interfaces
public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
public import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Lemmas 3.1 and 3.2 (`j = 0`): Local Extension Operator `E_φ` and Single-Scale Discrete Bound

Proves:
- `lem_3_1_local_Ephi`: from `CriticalAnnularLocalSmoothing d` (`(LS)`) and `SigmaExpansionProp d`,
  proves `LocalEphiProp d`.
- `lem_3_2_iterated_RS_j0`: from `LocalEphiProp d` (NO `(RS)` needed at `j = 0`!), proves
  `IteratedRSj0Prop d`.
-/

@[expose] public section

open Finset MeasureTheory Set Filter Topology FourierTransform
open scoped ENNReal ContDiff FourierTransform RealInnerProductSpace SchwartzMap Pointwise

namespace ZeroLossLocalSmoothing.Proofs

noncomputable section

/-! ### Basic Exponent, Phase, Logarithm, and Geometry Lemmas -/

private lemma d_real_ge_three {d : ℕ} (hd : 3 ≤ d) : (3 : ℝ) ≤ (d : ℝ) := by
  exact_mod_cast hd

private lemma d_real_pos {d : ℕ} (hd : 3 ≤ d) : (0 : ℝ) < (d : ℝ) := by
  linarith [d_real_ge_three hd]

private lemma d_sub_one_pos {d : ℕ} (hd : 3 ≤ d) : (0 : ℝ) < (d : ℝ) - 1 := by
  linarith [d_real_ge_three hd]

private lemma d_add_one_pos {d : ℕ} (hd : 3 ≤ d) : (0 : ℝ) < (d : ℝ) + 1 := by
  linarith [d_real_ge_three hd]

private lemma sDecay_pos {d : ℕ} (hd : 3 ≤ d) : 0 < sDecay d := by
  unfold sDecay
  linarith [d_real_ge_three hd]

private lemma qCrit_pos {d : ℕ} (hd : 3 ≤ d) : 0 < qCrit d := by
  unfold qCrit
  have h1 := d_sub_one_pos hd
  have h2 := d_real_pos hd
  positivity

private lemma two_lt_qCrit {d : ℕ} (hd : 3 ≤ d) : 2 < qCrit d := by
  unfold qCrit
  have h1 := d_sub_one_pos hd
  rw [lt_div_iff₀ h1]
  linarith [d_real_ge_three hd]

private lemma one_lt_qCrit {d : ℕ} (hd : 3 ≤ d) : 1 < qCrit d := by
  linarith [two_lt_qCrit hd]

private lemma pCrit_pos {d : ℕ} (hd : 3 ≤ d) : 0 < pCrit d := by
  unfold pCrit
  have h1 := d_add_one_pos hd
  have h2 := d_real_pos hd
  positivity

private lemma one_lt_pCrit {d : ℕ} (hd : 3 ≤ d) : 1 < pCrit d := by
  unfold pCrit
  have h1 := d_add_one_pos hd
  rw [lt_div_iff₀ h1]
  linarith [d_real_ge_three hd]

private lemma pCrit_lt_two {d : ℕ} (hd : 3 ≤ d) : pCrit d < 2 := by
  unfold pCrit
  have h1 := d_add_one_pos hd
  rw [div_lt_iff₀ h1]
  linarith [d_real_ge_three hd]

private lemma half_le_pCrit_sub_one {d : ℕ} (hd : 3 ≤ d) : (1 / 2 : ℝ) ≤ pCrit d - 1 := by
  unfold pCrit
  have h1 := d_add_one_pos hd
  rw [le_sub_iff_add_le, le_div_iff₀ h1]
  linarith [d_real_ge_three hd]

private lemma inv_pCrit_add_inv_qCrit {d : ℕ} (hd : 3 ≤ d) : 1 / pCrit d + 1 / qCrit d = 1 := by
  unfold pCrit qCrit
  have hd0 : (d : ℝ) ≠ 0 := ne_of_gt (d_real_pos hd)
  have h1 : (d : ℝ) - 1 ≠ 0 := ne_of_gt (d_sub_one_pos hd)
  have h2 : (d : ℝ) + 1 ≠ 0 := ne_of_gt (d_add_one_pos hd)
  field_simp
  ring

private lemma pCrit_sub_one_mul_qCrit {d : ℕ} (hd : 3 ≤ d) : (pCrit d - 1) * qCrit d = pCrit d := by
  unfold pCrit qCrit
  have hd0 : (d : ℝ) ≠ 0 := ne_of_gt (d_real_pos hd)
  have h1 : (d : ℝ) - 1 ≠ 0 := ne_of_gt (d_sub_one_pos hd)
  have h2 : (d : ℝ) + 1 ≠ 0 := ne_of_gt (d_add_one_pos hd)
  field_simp
  ring

private lemma scaling_exponent_cancel {d : ℕ} (hd : 3 ≤ d) :
    -sDecay d + 1 / qCrit d + ((d : ℝ) - 1) / qCrit d = 0 := by
  unfold sDecay qCrit
  have hd0 : (d : ℝ) ≠ 0 := ne_of_gt (d_real_pos hd)
  have h1 : (d : ℝ) - 1 ≠ 0 := ne_of_gt (d_sub_one_pos hd)
  field_simp
  ring

private lemma rpow_scaling_cancel {d : ℕ} (hd : 3 ≤ d) {R : ℝ} (hR : 0 < R) :
    R ^ (-sDecay d) * R ^ (1 / qCrit d) * R ^ (((d : ℝ) - 1) / qCrit d) = 1 := by
  rw [← Real.rpow_add hR, ← Real.rpow_add hR, scaling_exponent_cancel hd, Real.rpow_zero]

private lemma norm_ePhase (t : ℝ) : ‖ePhase t‖ = 1 := by
  unfold ePhase
  rw [Complex.norm_exp]
  have hre : (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ)).re = 0 := by
    simp [Complex.mul_re, Complex.mul_im]
  rw [hre, Real.exp_zero]

private lemma ePhase_zero : ePhase 0 = 1 := by
  simp [ePhase]

private lemma ePhase_add (a b : ℝ) : ePhase (a + b) = ePhase a * ePhase b := by
  unfold ePhase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma ePhase_neg (a : ℝ) : ePhase (-a) = (ePhase a)⁻¹ := by
  unfold ePhase
  rw [← Complex.exp_neg]
  congr 1
  push_cast
  ring

private lemma ePhase_ne_zero (t : ℝ) : ePhase t ≠ 0 :=
  Complex.exp_ne_zero _

private lemma ePhase_sub (a b : ℝ) : ePhase (a - b) = ePhase a * ePhase (-b) := by
  rw [sub_eq_add_neg, ePhase_add]

private lemma continuous_ePhase : Continuous ePhase := by
  unfold ePhase
  exact Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)

private lemma rpow_sub_one_mul_self {x p : ℝ} (hx : 0 ≤ x) (hp : 1 < p) :
    x ^ (p - 1) * x = x ^ p := by
  by_cases hx0 : x = 0
  · subst hx0
    rw [Real.zero_rpow (by linarith), Real.zero_rpow (by linarith), zero_mul]
  · have hpos : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
    rw [← Real.rpow_add_one (ne_of_gt hpos)]
    congr 1
    ring

private lemma rpow_pCrit_div_qCrit {d : ℕ} (hd : 3 ≤ d) {x : ℝ} (hx : 0 < x) :
    x / x ^ (1 / qCrit d) = x ^ (1 / pCrit d) := by
  calc x / x ^ (1 / qCrit d)
      = x ^ (1 : ℝ) / x ^ (1 / qCrit d) := by rw [Real.rpow_one]
    _ = x ^ (1 - 1 / qCrit d) := (Real.rpow_sub hx 1 (1 / qCrit d)).symm
    _ = x ^ (1 / pCrit d) := by
        congr 1
        linarith [inv_pCrit_add_inv_qCrit hd]

private lemma inv_sq_le_two_inv_one_add_sq {s : ℝ} (hs : 1 ≤ |s|) :
    |s| ^ (-2 : ℝ) ≤ 2 * (1 + s ^ 2)⁻¹ := by
  have hs2 : 1 ≤ s ^ 2 := by
    rw [← sq_abs]
    nlinarith
  have hs_pos : 0 < |s| := by linarith
  have hpow : |s| ^ (-2 : ℝ) = (s ^ 2)⁻¹ := by
    rw [Real.rpow_neg hs_pos.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast, sq_abs]
  rw [hpow, ← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

private lemma one_le_lLog {v : ℝ} (hv : 0 ≤ v) : 1 ≤ lLog v := by
  unfold lLog
  have h : 0 ≤ Real.log (2 + v) := Real.log_nonneg (by linarith)
  linarith

private lemma lLog_pos {v : ℝ} (hv : 0 ≤ v) : 0 < lLog v := by
  linarith [one_le_lLog hv]

private lemma lLog_mono {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) : lLog u ≤ lLog v := by
  unfold lLog
  have h := Real.log_le_log (by linarith : (0 : ℝ) < 2 + u) (by linarith : 2 + u ≤ 2 + v)
  linarith

private lemma lLog_mul_le {a Z : ℝ} (ha : 1 ≤ a) (hZ : 0 ≤ Z) :
    lLog (a * Z) ≤ (1 + Real.log a) * lLog Z := by
  unfold lLog
  have ha0 : 0 < a := by linarith
  have hZ2 : 0 < 2 + Z := by linarith
  have hle : 2 + a * Z ≤ a * (2 + Z) := by nlinarith
  have hlog : Real.log (2 + a * Z) ≤ Real.log a + Real.log (2 + Z) := by
    calc Real.log (2 + a * Z)
        ≤ Real.log (a * (2 + Z)) := Real.log_le_log (by positivity) hle
      _ = Real.log a + Real.log (2 + Z) := Real.log_mul (ne_of_gt ha0) (ne_of_gt hZ2)
  have hloga : 0 ≤ Real.log a := Real.log_nonneg ha
  have hlogZ : 0 ≤ Real.log (2 + Z) := Real.log_nonneg (by linarith)
  nlinarith

private lemma lLog_pow_mul_le {a Z : ℝ} {k : ℕ} (ha : 1 ≤ a) (hZ : 2 ≤ Z) (hk : 1 ≤ k) :
    lLog ((a * Z) ^ k) ≤ (k : ℝ) * (1 + Real.log (2 * a)) * lLog Z := by
  unfold lLog
  have haZ : 2 ≤ a * Z := by nlinarith
  have h2pow : (2 : ℝ) ≤ (2 : ℝ) ^ k := by
    calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
      _ ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hk
  have hle1 : 2 + (a * Z) ^ k ≤ (2 * a * (2 + Z)) ^ k := by
    have h1 : 2 + (a * Z) ^ k ≤ 2 * (a * Z) ^ k := by
      have : (2 : ℝ) ≤ (a * Z) ^ k := by
        calc (2 : ℝ) ≤ (2 : ℝ) ^ k := h2pow
          _ ≤ (a * Z) ^ k := pow_le_pow_left₀ (by norm_num) haZ k
      linarith
    have h2 : 2 * (a * Z) ^ k ≤ (2 : ℝ) ^ k * (a * Z) ^ k :=
      mul_le_mul_of_nonneg_right h2pow (by positivity)
    have h3 : (2 : ℝ) ^ k * (a * Z) ^ k = (2 * a * Z) ^ k := by
      rw [← mul_pow]
      ring_nf
    have h4 : (2 * a * Z) ^ k ≤ (2 * a * (2 + Z)) ^ k :=
      pow_le_pow_left₀ (by positivity) (by nlinarith) k
    linarith
  have hlog : Real.log (2 + (a * Z) ^ k) ≤ (k : ℝ) * (Real.log (2 * a) + Real.log (2 + Z)) := by
    have h2a_ne : (2 * a : ℝ) ≠ 0 := ne_of_gt (by linarith)
    have hZ2_ne : (2 + Z : ℝ) ≠ 0 := ne_of_gt (by linarith)
    calc Real.log (2 + (a * Z) ^ k)
        ≤ Real.log ((2 * a * (2 + Z)) ^ k) := Real.log_le_log (by positivity) hle1
      _ = (k : ℝ) * Real.log (2 * a * (2 + Z)) := Real.log_pow _ _
      _ = (k : ℝ) * (Real.log (2 * a) + Real.log (2 + Z)) := by
          rw [Real.log_mul h2a_ne hZ2_ne]
  have hk_real : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hlog2a : 0 ≤ Real.log (2 * a) := Real.log_nonneg (by linarith)
  have hlogZ : 0 ≤ Real.log (2 + Z) := Real.log_nonneg (by linarith)
  have hprod_nn : 0 ≤ (k : ℝ) * Real.log (2 * a) * Real.log (2 + Z) := by positivity
  have hexp : (k : ℝ) * (1 + Real.log (2 * a)) * (1 + Real.log (2 + Z)) =
      (k : ℝ) + (k : ℝ) * (Real.log (2 * a) + Real.log (2 + Z)) +
        (k : ℝ) * Real.log (2 * a) * Real.log (2 + Z) := by ring
  linarith

private lemma lLog_two_pow_mul_le {Z : ℝ} (hZ : 0 ≤ Z) (l : ℕ) :
    lLog ((2 : ℝ) ^ (l + 1) * Z) ≤ ((l : ℝ) + 2) * lLog Z := by
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (l + 1) := one_le_pow₀ (by norm_num)
  have hmul := lLog_mul_le h1 hZ
  have hlog2 : Real.log 2 ≤ 1 :=
    (Real.log_le_iff_le_exp (by norm_num)).mpr (by linarith [Real.add_one_le_exp (1 : ℝ)])
  have hlogpow : Real.log ((2 : ℝ) ^ (l + 1)) = ((l + 1 : ℕ) : ℝ) * Real.log 2 :=
    Real.log_pow 2 (l + 1)
  have hcoeff : 1 + Real.log ((2 : ℝ) ^ (l + 1)) ≤ (l : ℝ) + 2 := by
    rw [hlogpow]
    push_cast
    nlinarith
  have hlpos : 0 ≤ lLog Z := (lLog_pos hZ).le
  exact le_trans hmul (mul_le_mul_of_nonneg_right hcoeff hlpos)

private lemma euclidParamNorm_nonneg {d : ℕ} (P : Param d) : 0 ≤ euclidParamNorm P :=
  Real.sqrt_nonneg _

private lemma euclidParamNorm_neg {d : ℕ} (P : Param d) :
    euclidParamNorm (-P) = euclidParamNorm P := by
  unfold euclidParamNorm
  simp

private lemma norm_fst_le_euclidParamNorm {d : ℕ} (P : Param d) : ‖P.1‖ ≤ euclidParamNorm P := by
  unfold euclidParamNorm
  calc ‖P.1‖ = Real.sqrt (‖P.1‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt (‖P.1‖ ^ 2 + P.2 ^ 2) :=
        Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))

private lemma abs_snd_le_euclidParamNorm {d : ℕ} (P : Param d) : |P.2| ≤ euclidParamNorm P := by
  unfold euclidParamNorm
  calc |P.2| = Real.sqrt (P.2 ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ Real.sqrt (‖P.1‖ ^ 2 + P.2 ^ 2) :=
        Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))

private lemma euclidParamNorm_add_le {d : ℕ} (P Q : Param d) :
    euclidParamNorm (P + Q) ≤ euclidParamNorm P + euclidParamNorm Q := by
  unfold euclidParamNorm
  rw [Real.sqrt_le_left (by positivity)]
  have h1 : ‖(P + Q).1‖ ≤ ‖P.1‖ + ‖Q.1‖ := norm_add_le P.1 Q.1
  have h2 : |(P + Q).2| ≤ |P.2| + |Q.2| := abs_add_le P.2 Q.2
  have hsq1 : ‖(P + Q).1‖ ^ 2 ≤ (‖P.1‖ + ‖Q.1‖) ^ 2 := by nlinarith [norm_nonneg (P + Q).1]
  have hsq2 : (P + Q).2 ^ 2 ≤ (|P.2| + |Q.2|) ^ 2 := by
    have : (P + Q).2 ^ 2 = |(P + Q).2| ^ 2 := (sq_abs _).symm
    rw [this]
    nlinarith [abs_nonneg (P + Q).2]
  have hP2 : |P.2| ^ 2 = P.2 ^ 2 := sq_abs P.2
  have hQ2 : |Q.2| ^ 2 = Q.2 ^ 2 := sq_abs Q.2
  have hcs_sq : (‖P.1‖ * ‖Q.1‖ + |P.2| * |Q.2|) ^ 2 ≤
      (‖P.1‖ ^ 2 + P.2 ^ 2) * (‖Q.1‖ ^ 2 + Q.2 ^ 2) := by
    nlinarith [sq_nonneg (‖P.1‖ * |Q.2| - |P.2| * ‖Q.1‖)]
  have hcs : ‖P.1‖ * ‖Q.1‖ + |P.2| * |Q.2| ≤
      Real.sqrt (‖P.1‖ ^ 2 + P.2 ^ 2) * Real.sqrt (‖Q.1‖ ^ 2 + Q.2 ^ 2) := by
    rw [← Real.sqrt_mul (by positivity)]
    exact Real.le_sqrt_of_sq_le hcs_sq
  have hPsq : Real.sqrt (‖P.1‖ ^ 2 + P.2 ^ 2) ^ 2 = ‖P.1‖ ^ 2 + P.2 ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hQsq : Real.sqrt (‖Q.1‖ ^ 2 + Q.2 ^ 2) ^ 2 = ‖Q.1‖ ^ 2 + Q.2 ^ 2 :=
    Real.sq_sqrt (by positivity)
  linarith

private lemma euclidParamNorm_sub_rev {d : ℕ} (P Q : Param d) :
    euclidParamNorm (P - Q) = euclidParamNorm (Q - P) := by
  rw [← neg_sub Q P, euclidParamNorm_neg]

private lemma euclidParamNorm_sub_le {d : ℕ} (P Q R : Param d) :
    euclidParamNorm (P - R) ≤ euclidParamNorm (P - Q) + euclidParamNorm (Q - R) := by
  have h : P - R = (P - Q) + (Q - R) := by abel
  rw [h]
  exact euclidParamNorm_add_le (P - Q) (Q - R)

private lemma disjoint_paramBall_of_separated {d : ℕ} {Pset : Finset (Param d)}
    (hsep : IsParamSeparated 1 Pset) {P Q : Param d}
    (hP : P ∈ Pset) (hQ : Q ∈ Pset) (hne : P ≠ Q) :
    Disjoint (paramBall P (1 / 2)) (paramBall Q (1 / 2)) := by
  rw [Set.disjoint_left]
  intro W hWP hWQ
  have hdist : (1 : ℝ) ≤ euclidParamNorm (P - Q) := hsep P hP Q hQ hne
  have h1 : euclidParamNorm (W - P) < 1 / 2 := hWP
  have h2 : euclidParamNorm (W - Q) < 1 / 2 := hWQ
  have htri : euclidParamNorm (P - Q) ≤ euclidParamNorm (P - W) + euclidParamNorm (W - Q) :=
    euclidParamNorm_sub_le P W Q
  rw [euclidParamNorm_sub_rev P W] at htri
  linarith

private lemma paramBall_subset_prod_closedBall_Icc {d : ℕ} (Z : ℝ) :
    paramBall (0 : Param d) Z ⊆ Metric.closedBall (0 : Space d) Z ×ˢ Icc (-Z) Z := by
  intro P hP
  have hnorm : euclidParamNorm P < Z := by simpa [paramBall] using hP
  have h1 : ‖P.1‖ ≤ Z := le_trans (norm_fst_le_euclidParamNorm P) hnorm.le
  have h2 : |P.2| ≤ Z := le_trans (abs_snd_le_euclidParamNorm P) hnorm.le
  refine ⟨?_, abs_le.mp h2⟩
  simpa [Metric.mem_closedBall, dist_zero_right] using h1

private lemma annulus_dist_lower_bound {d : ℕ} {P₀ P Q W : Param d} {Z : ℝ} {l : ℕ}
    (hZ : 2 ≤ Z) (hP : P ∈ paramBall P₀ Z) (hW : W ∈ paramBall P (1 / 2))
    (hQ : (2 : ℝ) ^ (l + 1) * Z ≤ euclidParamNorm (Q - P₀)) :
    (2 : ℝ) ^ l ≤ euclidParamNorm (W - Q) := by
  have hP' : euclidParamNorm (P - P₀) < Z := hP
  have hW' : euclidParamNorm (W - P) < 1 / 2 := hW
  have htri1 : euclidParamNorm (Q - P₀) ≤ euclidParamNorm (Q - W) + euclidParamNorm (W - P₀) :=
    euclidParamNorm_sub_le Q W P₀
  have htri2 : euclidParamNorm (W - P₀) ≤ euclidParamNorm (W - P) + euclidParamNorm (P - P₀) :=
    euclidParamNorm_sub_le W P P₀
  rw [euclidParamNorm_sub_rev Q W] at htri1
  have hpow1 : (1 : ℝ) ≤ (2 : ℝ) ^ l := one_le_pow₀ (by norm_num)
  have hpow_succ : (2 : ℝ) ^ (l + 1) = 2 * (2 : ℝ) ^ l := by rw [pow_succ]; ring
  rw [hpow_succ] at hQ
  nlinarith [mul_nonneg (sub_nonneg.mpr hpow1) (sub_nonneg.mpr hZ)]

private lemma sq_add_three_le_nine_mul_two_pow (l : ℕ) :
    ((l : ℝ) + 3) ^ 2 ≤ 9 * (2 : ℝ) ^ l := by
  induction l with
  | zero => norm_num
  | succ k ih =>
    push_cast
    rw [pow_succ (2 : ℝ) k]
    have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hstep : ((k : ℝ) + 1 + 3) ^ 2 ≤ 2 * ((k : ℝ) + 3) ^ 2 := by nlinarith
    linarith

private lemma piProj_add {d : ℕ} (u : Space d) (P Q : Param d) :
    piProj u (P + Q) = piProj u P + piProj u Q := by
  unfold piProj
  simp [inner_add_left]
  ring

private lemma piProj_neg {d : ℕ} (u : Space d) (P : Param d) :
    piProj u (-P) = -piProj u P := by
  unfold piProj
  simp [inner_neg_left]
  ring

private lemma abs_piProj_le {d : ℕ} {u : Space d} (hu : ‖u‖ = 1) (P : Param d) :
    |piProj u P| ≤ 2 * euclidParamNorm P := by
  unfold piProj
  have h1 : |P.2| ≤ euclidParamNorm P := abs_snd_le_euclidParamNorm P
  have h2 : |inner ℝ P.1 u| ≤ ‖P.1‖ * ‖u‖ := abs_real_inner_le_norm P.1 u
  rw [hu, mul_one] at h2
  have h3 : ‖P.1‖ ≤ euclidParamNorm P := norm_fst_le_euclidParamNorm P
  linarith [abs_add_le P.2 (inner ℝ P.1 u)]

private lemma tail_phase_dist_lower_bound {d : ℕ} {u : Space d} {P : Param d} {Z s : ℝ}
    (hu : ‖u‖ = 1) (hP : P ∈ paramBall 0 Z) (hZ : 2 ≤ Z) (hs : ¬(|s| ≤ 5 * Z)) :
    (1 / 2 : ℝ) * |s| ≤ |piProj u P - s| ∧ Z ≤ |piProj u P - s| := by
  have hs_gt : 5 * Z < |s| := lt_of_not_ge hs
  have hP' : euclidParamNorm P < Z := by simpa [paramBall] using hP
  have hpi : |piProj u P| ≤ 2 * Z := le_trans (abs_piProj_le hu P) (by linarith)
  have htri : |s| ≤ |piProj u P| + |piProj u P - s| := by
    have h : s = piProj u P - (piProj u P - s) := by ring
    calc |s| = |piProj u P - (piProj u P - s)| := congrArg abs h
      _ ≤ |piProj u P| + |piProj u P - s| := abs_sub _ _
  exact ⟨by linarith, by linarith⟩

private lemma dist_shell_phase_approx {d : ℕ} {u y : Space d} {R s Z : ℝ}
    (hu : ‖u‖ = 1) (hy : ‖y‖ ≤ Z) (hs : |s| ≤ 5 * Z) (hZ : 2 ≤ Z) (hR : 100 * Z ≤ R) :
    0 ≤ ‖y - (R + s) • u‖ - (R + s - inner ℝ y u) ∧
    ‖y - (R + s) • u‖ - (R + s - inner ℝ y u) ≤ Z ^ 2 / R ∧
    R / 2 ≤ ‖y - (R + s) • u‖ ∧
    ‖y - (R + s) • u‖ ≤ 2 * R := by
  have hs_lo : -5 * Z ≤ s := by linarith [(abs_le.mp hs).1]
  have hs_hi : s ≤ 5 * Z := (abs_le.mp hs).2
  have hRs_pos : 0 < R + s := by linarith
  have hinner_abs : |inner ℝ y u| ≤ Z := by
    have h1 := abs_real_inner_le_norm y u
    rw [hu, mul_one] at h1
    linarith
  have hinner_lo : -Z ≤ inner ℝ y u := (abs_le.mp hinner_abs).1
  have hinner_hi : inner ℝ y u ≤ Z := (abs_le.mp hinner_abs).2
  have hnorm_Rs : ‖(R + s) • u‖ = R + s := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hRs_pos, hu, mul_one]
  have hb_eq : ‖y - (R + s) • u‖ = ‖(R + s) • u - y‖ := norm_sub_rev y ((R + s) • u)
  have hsq : ‖(R + s) • u - y‖ ^ 2 =
      (R + s - inner ℝ y u) ^ 2 + (‖y‖ ^ 2 - (inner ℝ y u) ^ 2) := by
    have hexp : ‖(R + s) • u - y‖ ^ 2 =
        ‖(R + s) • u‖ ^ 2 - 2 * inner ℝ ((R + s) • u) y + ‖y‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
        inner_sub_left, inner_sub_right, inner_sub_right, real_inner_comm y ((R + s) • u)]
      ring
    rw [hexp, hnorm_Rs, real_inner_smul_left, real_inner_comm u y]
    ring
  have hdiff_nn : 0 ≤ ‖y‖ ^ 2 - (inner ℝ y u) ^ 2 := by
    have h1 : |inner ℝ y u| ≤ ‖y‖ := by
      have := abs_real_inner_le_norm y u
      rwa [hu, mul_one] at this
    have h2 : (inner ℝ y u) ^ 2 = |inner ℝ y u| ^ 2 := (sq_abs _).symm
    rw [h2]
    nlinarith [abs_nonneg (inner ℝ y u), norm_nonneg y]
  have ha_ge : R / 2 ≤ R + s - inner ℝ y u := by linarith
  have hb_ge_a : R + s - inner ℝ y u ≤ ‖y - (R + s) • u‖ := by
    rw [hb_eq]
    by_contra hlt
    push_neg at hlt
    nlinarith [norm_nonneg ((R + s) • u - y)]
  have hb_ge_half : R / 2 ≤ ‖y - (R + s) • u‖ := by linarith
  have hb_le_two : ‖y - (R + s) • u‖ ≤ 2 * R := by
    have h1 : ‖y - (R + s) • u‖ ≤ ‖y‖ + ‖(R + s) • u‖ := norm_sub_le y ((R + s) • u)
    rw [hnorm_Rs] at h1
    linarith
  have hdiff_le : ‖y - (R + s) • u‖ - (R + s - inner ℝ y u) ≤ Z ^ 2 / R := by
    have hRpos : 0 < R := by linarith
    rw [le_div_iff₀ hRpos]
    have hsum_ge : R ≤ ‖y - (R + s) • u‖ + (R + s - inner ℝ y u) := by linarith
    have hprod : (‖y - (R + s) • u‖ - (R + s - inner ℝ y u)) *
        (‖y - (R + s) • u‖ + (R + s - inner ℝ y u)) = ‖y‖ ^ 2 - (inner ℝ y u) ^ 2 := by
      rw [hb_eq]
      linarith
    have hy_sq : ‖y‖ ^ 2 ≤ Z ^ 2 := by nlinarith [norm_nonneg y]
    nlinarith [sq_nonneg (inner ℝ y u)]
  exact ⟨by linarith, hdiff_le, hb_ge_half, hb_le_two⟩

private lemma abs_pow_sub_one_le {t ε : ℝ} (ht0 : 0 ≤ t) (ht2 : t ≤ 2) (hε : |t - 1| ≤ ε)
    (n : ℕ) : |t ^ n - 1| ≤ (n : ℝ) * (2 : ℝ) ^ n * ε := by
  have hε0 : 0 ≤ ε := le_trans (abs_nonneg _) hε
  induction n with
  | zero => simp
  | succ k ih =>
    have hdecomp : t ^ (k + 1) - 1 = t * (t ^ k - 1) + (t - 1) := by ring
    rw [hdecomp]
    have h1 : |t * (t ^ k - 1) + (t - 1)| ≤ |t * (t ^ k - 1)| + |t - 1| := abs_add_le _ _
    have h2 : |t * (t ^ k - 1)| = t * |t ^ k - 1| := by rw [abs_mul, abs_of_nonneg ht0]
    have h3 : t * |t ^ k - 1| ≤ 2 * ((k : ℝ) * (2 : ℝ) ^ k * ε) := by
      calc t * |t ^ k - 1| ≤ 2 * |t ^ k - 1| := mul_le_mul_of_nonneg_right ht2 (abs_nonneg _)
        _ ≤ 2 * ((k : ℝ) * (2 : ℝ) ^ k * ε) := mul_le_mul_of_nonneg_left ih (by norm_num)
    have hε_le : ε ≤ (2 : ℝ) ^ (k + 1) * ε :=
      le_mul_of_one_le_left hε0 (one_le_pow₀ (by norm_num))
    have hrhs : ((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (k + 1) * ε =
        2 * ((k : ℝ) * (2 : ℝ) ^ k * ε) + (2 : ℝ) ^ (k + 1) * ε := by
      push_cast
      rw [pow_succ]
      ring
    linarith

private lemma abs_sqrt_sub_one_le {u : ℝ} (hu : 0 ≤ u) : |Real.sqrt u - 1| ≤ |u - 1| := by
  have hprod : (Real.sqrt u - 1) * (Real.sqrt u + 1) = u - 1 := by
    have := Real.mul_self_sqrt hu
    nlinarith
  have hpos : 1 ≤ Real.sqrt u + 1 := by linarith [Real.sqrt_nonneg u]
  have habs : |Real.sqrt u - 1| * (Real.sqrt u + 1) = |u - 1| := by
    rw [← hprod, abs_mul, abs_of_pos (show (0 : ℝ) < Real.sqrt u + 1 by linarith)]
  nlinarith [abs_nonneg (Real.sqrt u - 1)]

private lemma amplitude_approx {d : ℕ} (hd : 3 ≤ d) {u y : Space d} {R s Z : ℝ}
    (hu : ‖u‖ = 1) (hy : ‖y‖ ≤ Z) (hs : |s| ≤ 5 * Z) (hZ : 2 ≤ Z) (hR : 100 * Z ≤ R) :
    |R ^ (-sDecay d) * ‖y - (R + s) • u‖ ^ (-sDecay d) * (R + s) ^ (d - 1) - 1| ≤
      ((d - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (d - 1) * (22 * Z / R) := by
  have hdist := dist_shell_phase_approx hu hy hs hZ hR
  set b := ‖y - (R + s) • u‖
  have hRpos : 0 < R := by linarith
  have hbpos : 0 < b := by linarith [hdist.2.2.1]
  have hs_lo : -5 * Z ≤ s := by linarith [(abs_le.mp hs).1]
  have hs_hi : s ≤ 5 * Z := (abs_le.mp hs).2
  have hRs_pos : 0 < R + s := by linarith
  have hnorm_Rs : ‖(R + s) • u‖ = R + s := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hRs_pos, hu, mul_one]
  have hRs_sub_b : |R + s - b| ≤ Z := by
    have h1 : b ≤ R + s + Z := by
      have := norm_sub_le y ((R + s) • u)
      rw [hnorm_Rs] at this
      linarith
    have h2 : R + s ≤ b + Z := by
      have htri : ‖(R + s) • u‖ ≤ ‖(R + s) • u - y‖ + ‖y‖ := by
        simpa [sub_add_cancel] using norm_add_le ((R + s) • u - y) y
      rw [hnorm_Rs, ← norm_sub_rev y ((R + s) • u)] at htri
      linarith
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  set t := ((R + s) / R) * ((R + s) / b)
  have ht0 : 0 ≤ t := by positivity
  have hprod_eq : R ^ (-sDecay d) * b ^ (-sDecay d) * (R + s) ^ (d - 1) =
      Real.sqrt (t ^ (d - 1)) := by
    have hcast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
    have hRs_split : (R + s) ^ (d - 1) = (R + s) ^ sDecay d * (R + s) ^ sDecay d := by
      rw [← Real.rpow_add hRs_pos, ← Real.rpow_natCast, hcast]
      congr 1
      unfold sDecay
      ring
    have hrew : R ^ (-sDecay d) * b ^ (-sDecay d) * (R + s) ^ (d - 1) = t ^ sDecay d := by
      rw [hRs_split]
      have h1 : ((R + s) / R) ^ sDecay d = (R + s) ^ sDecay d * R ^ (-sDecay d) := by
        rw [Real.div_rpow hRs_pos.le hRpos.le, Real.rpow_neg hRpos.le, div_eq_mul_inv]
      have h2 : ((R + s) / b) ^ sDecay d = (R + s) ^ sDecay d * b ^ (-sDecay d) := by
        rw [Real.div_rpow hRs_pos.le hbpos.le, Real.rpow_neg hbpos.le, div_eq_mul_inv]
      rw [Real.mul_rpow (by positivity) (by positivity), h1, h2]
      ring
    rw [hrew]
    have hs_eq : sDecay d = ((d - 1 : ℕ) : ℝ) * (1 / 2 : ℝ) := by
      rw [hcast]
      unfold sDecay
      ring
    rw [hs_eq, Real.rpow_mul ht0, Real.rpow_natCast, ← Real.sqrt_eq_rpow]
  rw [hprod_eq]
  have ht_sub : |t - 1| ≤ 22 * Z / R := by
    have hden_pos : 0 < R * b := mul_pos hRpos hbpos
    have hteq : t - 1 = (s * (R + s) + R * (R + s - b)) / (R * b) := by
      dsimp only [t]
      field_simp [ne_of_gt hRpos, ne_of_gt hbpos]
      ring
    rw [hteq, abs_div, abs_of_pos hden_pos, div_le_div_iff₀ hden_pos hRpos]
    have hnum : |s * (R + s) + R * (R + s - b)| ≤ 11 * R * Z := by
      have h1 : |s * (R + s) + R * (R + s - b)| ≤ |s * (R + s)| + |R * (R + s - b)| :=
        abs_add_le _ _
      rw [abs_mul, abs_mul, abs_of_pos hRs_pos, abs_of_pos hRpos] at h1
      have h2 : |s| * (R + s) ≤ 5 * Z * (2 * R) := by nlinarith
      have h3 : R * |R + s - b| ≤ R * Z := by nlinarith
      linarith
    have hRb : R ^ 2 / 2 ≤ R * b := by nlinarith [hdist.2.2.1]
    nlinarith
  have ht2 : t ≤ 2 := by
    have hsmall : 22 * Z / R ≤ 1 := by
      rw [div_le_one hRpos]
      linarith
    linarith [(abs_le.mp ht_sub).2]
  exact le_trans (abs_sqrt_sub_one_le (by positivity))
    (abs_pow_sub_one_le ht0 ht2 ht_sub (d - 1))

/-! ### Auxiliary Definitions for `lem_3_1_local_Ephi` -/

private def unitDir {d : ℕ} (x : Space d) (hx : x ≠ 0) : Metric.sphere (0 : Space d) 1 :=
  ⟨‖x‖⁻¹ • x, by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (norm_nonneg x))]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)⟩

private def etaMultiplier (d : ℕ) (φ : SchwartzMap ℝ ℂ) (ξ : Space d) : ℂ :=
  if ξ = 0 then 0
  else (∫ t : ℝ, φ t * ePhase (-(t * ‖ξ‖))) /
    (ePhase (((d : ℝ) - 1) / 8) * (((‖ξ‖ ^ sDecay d : ℝ) : ℂ)))

private def waveKernel (d : ℕ) (η : Space d → ℂ) (T : ℝ) (z : Space d) : ℂ :=
  invFourierTransform (fun ξ => ePhase (T * ‖ξ‖) * η ξ) z

private def waveConvOp (d : ℕ) (η : Space d → ℂ) (f : Space d → ℂ) (P : Param d) : ℂ :=
  ∫ x : Space d, waveKernel d η P.2 (P.1 - x) * f x

/-! ### Analytic Sub-lemmas for `lem_3_1_local_Ephi` -/

private lemma eLpNorm_add_le_aux {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℂ} {p : ℝ≥0∞}
    (_hf : AEStronglyMeasurable f μ) (_hg : AEStronglyMeasurable g μ) (hp : 1 ≤ p) :
    eLpNorm (fun x => f x + g x) p μ ≤ eLpNorm f p μ + eLpNorm g p μ := by
  change eLpNorm (f + g) p μ ≤ eLpNorm f p μ + eLpNorm g p μ
  exact eLpNorm_add_le hp

private lemma ofReal_norm_eq_eNorm_le {E : Type*} [SeminormedAddCommGroup E] (x : E) :
    ENNReal.ofReal ‖x‖ = ‖x‖ₑ := by
  rw [ENNReal.ofReal_eq_coe_nnreal (norm_nonneg x)]
  rfl

private lemma fourier_space_eq_le {d : ℕ} (f : Space d → ℂ) (ξ : Space d) :
    𝓕 f ξ = fourierTransform f ξ := by
  simp only [Real.fourier_eq, Circle.smul_def, smul_eq_mul, Real.fourierChar_apply,
    fourierTransform, ePhase]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [mul_comm]
  congr 2
  push_cast
  ring

private lemma fourierInv_space_eq_le {d : ℕ} (g : Space d → ℂ) (x : Space d) :
    𝓕⁻ g x = invFourierTransform g x := by
  simp only [Real.fourierInv_eq, Circle.smul_def, smul_eq_mul, Real.fourierChar_apply,
    invFourierTransform, ePhase]
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  dsimp only
  rw [mul_comm]
  congr 2
  rw [real_inner_comm]
  push_cast
  ring

private lemma fourier_1d_eq_le (f : ℝ → ℂ) (ρ : ℝ) :
    𝓕 f ρ = ∫ t : ℝ, f t * ePhase (-(t * ρ)) := by
  simp only [Real.fourier_eq, Circle.smul_def, smul_eq_mul, Real.fourierChar_apply, ePhase]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  dsimp only
  rw [mul_comm]
  congr 2
  simp only [RCLike.inner_apply, conj_trivial]
  push_cast
  ring

private lemma fourierInv_1d_eq_le (g : ℝ → ℂ) (t : ℝ) :
    𝓕⁻ g t = ∫ ρ : ℝ, g ρ * ePhase (t * ρ) := by
  simp only [Real.fourierInv_eq, Circle.smul_def, smul_eq_mul, Real.fourierChar_apply, ePhase]
  refine integral_congr_ae (Eventually.of_forall fun ρ => ?_)
  dsimp only
  rw [mul_comm]
  congr 2
  simp only [RCLike.inner_apply, conj_trivial]
  push_cast
  ring

private lemma schwartz_decay_rpow_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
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

private lemma toSphere_univ_lt_top (d : ℕ) :
    (volume : Measure (Space d)).toSphere Set.univ < ⊤ := by
  haveI : IsFiniteMeasure (volume : Measure (Space d)).toSphere := inferInstance
  exact measure_lt_top _ _

private lemma lintegral_one_add_abs_sq_lt_top_le :
    ∫⁻ s : ℝ, ENNReal.ofReal ((1 + |s|) ^ (-(2 : ℝ))) < ⊤ := by
  have hle : ∫⁻ s : ℝ, ENNReal.ofReal ((1 + |s|) ^ (-(2 : ℝ))) ≤
      ∫⁻ s : ℝ, ENNReal.ofReal (2 * (1 + s ^ 2)⁻¹) := by
    refine lintegral_mono fun s => ENNReal.ofReal_le_ofReal ?_
    have h1 : 1 + s ^ 2 ≤ 2 * (1 + |s|) ^ 2 := by
      have : s ^ 2 = |s| ^ 2 := (sq_abs s).symm
      rw [this]
      nlinarith [abs_nonneg s]
    rw [Real.rpow_neg (by positivity), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast, inv_eq_one_div, ← div_eq_mul_inv,
        div_le_div_iff₀ (by positivity) (by positivity)]
    push_cast
    linarith
  have hint : Integrable (fun s : ℝ => 2 * (1 + s ^ 2)⁻¹) volume :=
    integrable_inv_one_add_sq.const_mul 2
  have hlt : ∫⁻ s : ℝ, ENNReal.ofReal (2 * (1 + s ^ 2)⁻¹) < ⊤ := by
    have h2 := hint.2
    refine lt_of_le_of_lt (lintegral_mono fun s => ?_) h2
    rw [← ofReal_norm_eq_eNorm_le, Real.norm_of_nonneg (by positivity)]
  exact lt_of_le_of_lt hle hlt

private lemma pCrit_holderConjugate_qCrit {d : ℕ} (hd : 3 ≤ d) :
    (pCrit d).HolderConjugate (qCrit d) := by
  rw [Real.holderConjugate_iff]
  exact ⟨one_lt_pCrit hd, by simpa [one_div] using inv_pCrit_add_inv_qCrit hd⟩

private lemma dualExtOp_prod_integrable {d : ℕ} (hd : 3 ≤ d) (φ : SchwartzMap ℝ ℂ)
    {g : Metric.sphere (0 : Space d) 1 × ℝ → ℂ}
    (hg : AEStronglyMeasurable g ((volume : Measure (Space d)).toSphere.prod volume))
    (hg_fin : eLpNorm g (ENNReal.ofReal (qCrit d))
      ((volume : Measure (Space d)).toSphere.prod volume) ≠ ⊤)
    (P : Param d) :
    Integrable (fun z : Metric.sphere (0 : Space d) 1 × ℝ =>
        φ (piProj (z.1 : Space d) P - z.2) * g z)
      ((volume : Measure (Space d)).toSphere.prod volume) := by
  set σ : Measure (Metric.sphere (0 : Space d) 1) := (volume : Measure (Space d)).toSphere
  set μ : Measure (Metric.sphere (0 : Space d) 1 × ℝ) := σ.prod volume
  have hp1 : 1 < pCrit d := one_lt_pCrit hd
  have hp0 : 0 < pCrit d := pCrit_pos hd
  have hq0 : 0 < qCrit d := qCrit_pos hd
  have hpq : (pCrit d).HolderConjugate (qCrit d) := pCrit_holderConjugate_qCrit hd
  have hcont_phi : Continuous (fun z : Metric.sphere (0 : Space d) 1 × ℝ =>
      φ (piProj (z.1 : Space d) P - z.2)) := by
    refine φ.continuous.comp ?_
    have hpi : Continuous (fun u : Metric.sphere (0 : Space d) 1 => piProj (u : Space d) P) := by
      unfold piProj
      exact continuous_const.add (continuous_const.inner continuous_subtype_val)
    exact (hpi.comp continuous_fst).sub continuous_snd
  refine ⟨hcont_phi.aestronglyMeasurable.mul hg, ?_⟩
  obtain ⟨C, hC_pos, hC⟩ := schwartz_decay_rpow_le φ 2
  set M : ℝ := 1 + 2 * euclidParamNorm P
  have hM_ge1 : 1 ≤ M := by linarith [euclidParamNorm_nonneg P]
  have hM_pos : 0 < M := by linarith
  have hphi_bound : ∀ z : Metric.sphere (0 : Space d) 1 × ℝ,
      ‖φ (piProj (z.1 : Space d) P - z.2)‖ ≤ C * M ^ 2 * (1 + |z.2|) ^ (-(2 : ℝ)) := by
    intro z
    have hu : ‖(z.1 : Space d)‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using z.1.2
    have hpi : |piProj (z.1 : Space d) P| ≤ 2 * euclidParamNorm P := abs_piProj_le hu P
    have htri : 1 + |z.2| ≤ M * (1 + |piProj (z.1 : Space d) P - z.2|) := by
      have hsub : |z.2| ≤ |piProj (z.1 : Space d) P| + |piProj (z.1 : Space d) P - z.2| := by
        have : z.2 = piProj (z.1 : Space d) P - (piProj (z.1 : Space d) P - z.2) := by ring
        calc |z.2| = |piProj (z.1 : Space d) P - (piProj (z.1 : Space d) P - z.2)| :=
              congrArg abs this
          _ ≤ |piProj (z.1 : Space d) P| + |piProj (z.1 : Space d) P - z.2| := abs_sub _ _
      dsimp only [M]
      nlinarith [abs_nonneg (piProj (z.1 : Space d) P - z.2), euclidParamNorm_nonneg P]
    have hpow := Real.rpow_le_rpow_of_nonpos (show 0 < 1 + |z.2| by positivity) htri (by norm_num : -(2 : ℝ) ≤ 0)
    rw [Real.mul_rpow hM_pos.le (by positivity), Real.rpow_neg hM_pos.le,
        show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hpow
    have hmul : (1 + |piProj (z.1 : Space d) P - z.2|) ^ (-(2 : ℝ)) ≤
        M ^ 2 * (1 + |z.2|) ^ (-(2 : ℝ)) := by
      have hM2 : 0 < M ^ 2 := by positivity
      have := mul_le_mul_of_nonneg_left hpow hM2.le
      rwa [← mul_assoc, mul_inv_cancel₀ hM2.ne', one_mul] at this
    calc ‖φ (piProj (z.1 : Space d) P - z.2)‖
        ≤ C * (1 + ‖piProj (z.1 : Space d) P - z.2‖) ^ (-((2 : ℕ) : ℝ)) := hC _
      _ = C * (1 + |piProj (z.1 : Space d) P - z.2|) ^ (-(2 : ℝ)) := by
          simp [Real.norm_eq_abs]
      _ ≤ C * (M ^ 2 * (1 + |z.2|) ^ (-(2 : ℝ))) :=
          mul_le_mul_of_nonneg_left hmul hC_pos.le
      _ = C * M ^ 2 * (1 + |z.2|) ^ (-(2 : ℝ)) := by ring
  have hphi_Lp : ∫⁻ z, ‖φ (piProj (z.1 : Space d) P - z.2)‖ₑ ^ pCrit d ∂μ < ⊤ := by
    have hpt : ∀ z : Metric.sphere (0 : Space d) 1 × ℝ,
        ‖φ (piProj (z.1 : Space d) P - z.2)‖ₑ ^ pCrit d ≤
          ENNReal.ofReal ((C * M ^ 2) ^ pCrit d) * ENNReal.ofReal ((1 + |z.2|) ^ (-(2 : ℝ))) := by
      intro z
      rw [← ofReal_norm_eq_eNorm_le, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le,
          ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 : ‖φ (piProj (z.1 : Space d) P - z.2)‖ ^ pCrit d ≤
          (C * M ^ 2 * (1 + |z.2|) ^ (-(2 : ℝ))) ^ pCrit d :=
        Real.rpow_le_rpow (norm_nonneg _) (hphi_bound z) hp0.le
      rw [Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_mul (by positivity)] at h1
      have h2 : (1 + |z.2|) ^ (-(2 : ℝ) * pCrit d) ≤ (1 + |z.2|) ^ (-(2 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg z.2]) (by linarith)
      exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
    refine lt_of_le_of_lt (lintegral_mono hpt) ?_
    have hmeas_snd : Measurable (fun z : Metric.sphere (0 : Space d) 1 × ℝ =>
        ENNReal.ofReal ((1 + |z.2|) ^ (-(2 : ℝ)))) :=
      ENNReal.measurable_ofReal.comp
        (((continuous_const.add (continuous_abs.comp continuous_snd)).measurable).pow_const _)
    rw [lintegral_const_mul _ hmeas_snd, lintegral_prod _ hmeas_snd.aemeasurable]
    simp only [lintegral_const]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.mul_lt_top lintegral_one_add_abs_sq_lt_top_le (toSphere_univ_lt_top d))
  have hg_Lq : ∫⁻ z, ‖g z‖ₑ ^ qCrit d ∂μ < ⊤ := by
    have hq_ne0 : ENNReal.ofReal (qCrit d) ≠ 0 := (ENNReal.ofReal_pos.mpr hq0).ne'
    have hq_netop : ENNReal.ofReal (qCrit d) ≠ ⊤ := ENNReal.ofReal_ne_top
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq_ne0 hq_netop hg,
        ENNReal.toReal_ofReal hq0.le] at hg_fin
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    apply hg_fin
    rw [htop, ENNReal.top_rpow_of_pos (by positivity)]
  have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq
    hcont_phi.eNorm.measurable.aemeasurable hg.eNorm
  have hnorm_eq : (∫⁻ z, ‖φ (piProj (z.1 : Space d) P - z.2) * g z‖ₑ ∂μ) =
      ∫⁻ z, ‖φ (piProj (z.1 : Space d) P - z.2)‖ₑ * ‖g z‖ₑ ∂μ := by
    refine lintegral_congr fun z => eNorm_mul _ _
  change (∫⁻ z, ‖φ (piProj (z.1 : Space d) P - z.2) * g z‖ₑ ∂μ) < ⊤
  rw [hnorm_eq]
  exact lt_of_le_of_lt hH
    (ENNReal.mul_lt_top
      (ENNReal.rpow_lt_top_of_nonneg (by positivity) hphi_Lp.ne)
      (ENNReal.rpow_lt_top_of_nonneg (by positivity) hg_Lq.ne))

private lemma dualExtOp_eq_prod_integral {d : ℕ} (hd : 3 ≤ d) (φ : SchwartzMap ℝ ℂ)
    {g : Metric.sphere (0 : Space d) 1 × ℝ → ℂ}
    (hg : AEStronglyMeasurable g ((volume : Measure (Space d)).toSphere.prod volume))
    (hg_fin : eLpNorm g (ENNReal.ofReal (qCrit d))
      ((volume : Measure (Space d)).toSphere.prod volume) ≠ ⊤)
    (P : Param d) :
    dualExtOp (fun t => φ t) g P =
      ∫ z : Metric.sphere (0 : Space d) 1 × ℝ,
        φ (piProj (z.1 : Space d) P - z.2) * g z
        ∂((volume : Measure (Space d)).toSphere.prod volume) := by
  exact (integral_prod _ (dualExtOp_prod_integrable hd φ hg hg_fin P)).symm

private lemma continuous_dualExtOp {d : ℕ} (hd : 3 ≤ d) (φ : SchwartzMap ℝ ℂ)
    {g : Metric.sphere (0 : Space d) 1 × ℝ → ℂ}
    (hg : AEStronglyMeasurable g ((volume : Measure (Space d)).toSphere.prod volume))
    (hg_fin : eLpNorm g (ENNReal.ofReal (qCrit d))
      ((volume : Measure (Space d)).toSphere.prod volume) ≠ ⊤) :
    Continuous (dualExtOp (fun t => φ t) g) := by
  set σ : Measure (Metric.sphere (0 : Space d) 1) := (volume : Measure (Space d)).toSphere
  set μ : Measure (Metric.sphere (0 : Space d) 1 × ℝ) := σ.prod volume
  have hfun : dualExtOp (fun t => φ t) g = fun P =>
      ∫ z : Metric.sphere (0 : Space d) 1 × ℝ,
        φ (piProj (z.1 : Space d) P - z.2) * g z ∂μ :=
    funext fun P => dualExtOp_eq_prod_integral hd φ hg hg_fin P
  rw [hfun, continuous_iff_continuousAt]
  intro P₀
  obtain ⟨C, hC_pos, hC⟩ := schwartz_decay_rpow_le φ 2
  set M : ℝ := 1 + 2 * (euclidParamNorm P₀ + 2)
  have hM_pos : 0 < M := by linarith [euclidParamNorm_nonneg P₀]
  have hM_ge1 : 1 ≤ M := by linarith [euclidParamNorm_nonneg P₀]
  let bound : Metric.sphere (0 : Space d) 1 × ℝ → ℝ := fun z =>
    C * M ^ 2 * (1 + |z.2|) ^ (-(2 : ℝ)) * ‖g z‖
  have hbound_int : Integrable bound μ := by
    have hp0 : 0 < pCrit d := pCrit_pos hd
    have hq0 : 0 < qCrit d := qCrit_pos hd
    have hpq : (pCrit d).HolderConjugate (qCrit d) := pCrit_holderConjugate_qCrit hd
    have hmeas_w : Measurable (fun z : Metric.sphere (0 : Space d) 1 × ℝ =>
        C * M ^ 2 * (1 + |z.2|) ^ (-(2 : ℝ))) :=
      measurable_const.mul
        (((continuous_const.add (continuous_abs.comp continuous_snd)).measurable).pow_const _)
    refine ⟨hmeas_w.aestronglyMeasurable.mul hg.norm, ?_⟩
    have hw_Lp : ∫⁻ z, ‖C * M ^ 2 * (1 + |z.2|) ^ (-(2 : ℝ))‖ₑ ^ pCrit d ∂μ < ⊤ := by
      have hpt : ∀ z : Metric.sphere (0 : Space d) 1 × ℝ,
          ‖C * M ^ 2 * (1 + |z.2|) ^ (-(2 : ℝ))‖ₑ ^ pCrit d ≤
            ENNReal.ofReal ((C * M ^ 2) ^ pCrit d) * ENNReal.ofReal ((1 + |z.2|) ^ (-(2 : ℝ))) := by
        intro z
        rw [← ofReal_norm_eq_eNorm_le, Real.norm_of_nonneg (by positivity),
            ENNReal.ofReal_rpow_of_nonneg (by positivity) hp0.le,
            ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity)]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg z.2])
            (by linarith [one_lt_pCrit hd]))
          (by positivity)
      refine lt_of_le_of_lt (lintegral_mono hpt) ?_
      have hmeas_snd : Measurable (fun z : Metric.sphere (0 : Space d) 1 × ℝ =>
          ENNReal.ofReal ((1 + |z.2|) ^ (-(2 : ℝ)))) :=
        ENNReal.measurable_ofReal.comp
          (((continuous_const.add (continuous_abs.comp continuous_snd)).measurable).pow_const _)
      rw [lintegral_const_mul _ hmeas_snd, lintegral_prod _ hmeas_snd.aemeasurable]
      simp only [lintegral_const]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (ENNReal.mul_lt_top lintegral_one_add_abs_sq_lt_top_le (toSphere_univ_lt_top d))
    have hg_Lq : ∫⁻ z, ‖‖g z‖‖ₑ ^ qCrit d ∂μ < ⊤ := by
      have hq_ne0 : ENNReal.ofReal (qCrit d) ≠ 0 := (ENNReal.ofReal_pos.mpr hq0).ne'
      have hq_netop : ENNReal.ofReal (qCrit d) ≠ ⊤ := ENNReal.ofReal_ne_top
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq_ne0 hq_netop hg,
          ENNReal.toReal_ofReal hq0.le] at hg_fin
      have hsame : (∫⁻ z, ‖‖g z‖‖ₑ ^ qCrit d ∂μ) = ∫⁻ z, ‖g z‖ₑ ^ qCrit d ∂μ :=
        lintegral_congr fun z => by simp [eNorm_norm]
      rw [hsame]
      by_contra htop
      rw [not_lt, top_le_iff] at htop
      apply hg_fin
      rw [htop, ENNReal.top_rpow_of_pos (by positivity)]
    have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq
      hmeas_w.eNorm.aemeasurable hg.norm.eNorm
    have hnorm_eq : (∫⁻ z, ‖bound z‖ₑ ∂μ) =
        ∫⁻ z, ‖C * M ^ 2 * (1 + |z.2|) ^ (-(2 : ℝ))‖ₑ * ‖‖g z‖‖ₑ ∂μ :=
      lintegral_congr fun z => eNorm_mul _ _
    change (∫⁻ z, ‖bound z‖ₑ ∂μ) < ⊤
    rw [hnorm_eq]
    exact lt_of_le_of_lt hH
      (ENNReal.mul_lt_top
        (ENNReal.rpow_lt_top_of_nonneg (by positivity) hw_Lp.ne)
        (ENNReal.rpow_lt_top_of_nonneg (by positivity) hg_Lq.ne))
  refine continuousAt_of_dominated (bound := bound) ?_ ?_ hbound_int ?_
  · refine Eventually.of_forall fun P => ?_
    exact (dualExtOp_prod_integrable hd φ hg hg_fin P).aestronglyMeasurable
  · have hnhds : Metric.ball P₀ 1 ∈ nhds P₀ := Metric.ball_mem_nhds P₀ zero_lt_one
    filter_upwards [hnhds] with P hP
    refine Eventually.of_forall fun z => ?_
    have hdist : dist P P₀ < 1 := Metric.mem_ball.mp hP
    have h1 : ‖P.1 - P₀.1‖ ≤ 1 := by
      have : dist P.1 P₀.1 ≤ dist P P₀ := by rw [Prod.dist_eq]; exact le_max_left _ _
      rw [dist_eq_norm] at this
      linarith
    have h2 : |P.2 - P₀.2| ≤ 1 := by
      have : dist P.2 P₀.2 ≤ dist P P₀ := by rw [Prod.dist_eq]; exact le_max_right _ _
      rw [Real.dist_eq] at this
      linarith
    have hPdiff : euclidParamNorm (P - P₀) ≤ 2 := by
      unfold euclidParamNorm
      have hsq : ‖(P - P₀).1‖ ^ 2 + (P - P₀).2 ^ 2 ≤ 4 := by
        have ha : ‖P.1 - P₀.1‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (P.1 - P₀.1)]
        have hb : (P.2 - P₀.2) ^ 2 ≤ 1 := by
          rw [← sq_abs]; nlinarith [abs_nonneg (P.2 - P₀.2)]
        change ‖P.1 - P₀.1‖ ^ 2 + (P.2 - P₀.2) ^ 2 ≤ 4
        linarith
      exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num; exact hsq⟩
    have hPnorm : euclidParamNorm P ≤ euclidParamNorm P₀ + 2 := by
      have := euclidParamNorm_add_le (P - P₀) P₀
      simpa [sub_add_cancel] using this.trans (by linarith)
    have hu : ‖(z.1 : Space d)‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using z.1.2
    have hpi : |piProj (z.1 : Space d) P| ≤ 2 * (euclidParamNorm P₀ + 2) :=
      (abs_piProj_le hu P).trans (by linarith)
    have htri : 1 + |z.2| ≤ M * (1 + |piProj (z.1 : Space d) P - z.2|) := by
      have hsub : |z.2| ≤ |piProj (z.1 : Space d) P| + |piProj (z.1 : Space d) P - z.2| := by
        have : z.2 = piProj (z.1 : Space d) P - (piProj (z.1 : Space d) P - z.2) := by ring
        calc |z.2| = |piProj (z.1 : Space d) P - (piProj (z.1 : Space d) P - z.2)| :=
              congrArg abs this
          _ ≤ |piProj (z.1 : Space d) P| + |piProj (z.1 : Space d) P - z.2| := abs_sub _ _
      dsimp only [M]
      nlinarith [abs_nonneg (piProj (z.1 : Space d) P - z.2), euclidParamNorm_nonneg P₀]
    have hpow := Real.rpow_le_rpow_of_nonpos (show 0 < 1 + |z.2| by positivity) htri (by norm_num : -(2 : ℝ) ≤ 0)
    rw [Real.mul_rpow hM_pos.le (by positivity), Real.rpow_neg hM_pos.le,
        show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hpow
    have hmul : (1 + |piProj (z.1 : Space d) P - z.2|) ^ (-(2 : ℝ)) ≤
        M ^ 2 * (1 + |z.2|) ^ (-(2 : ℝ)) := by
      have hM2 : 0 < M ^ 2 := by positivity
      have := mul_le_mul_of_nonneg_left hpow hM2.le
      rwa [← mul_assoc, mul_inv_cancel₀ hM2.ne', one_mul] at this
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    calc ‖φ (piProj (z.1 : Space d) P - z.2)‖
        ≤ C * (1 + ‖piProj (z.1 : Space d) P - z.2‖) ^ (-((2 : ℕ) : ℝ)) := hC _
      _ = C * (1 + |piProj (z.1 : Space d) P - z.2|) ^ (-(2 : ℝ)) := by
          simp [Real.norm_eq_abs]
      _ ≤ C * (M ^ 2 * (1 + |z.2|) ^ (-(2 : ℝ))) :=
          mul_le_mul_of_nonneg_left hmul hC_pos.le
      _ = C * M ^ 2 * (1 + |z.2|) ^ (-(2 : ℝ)) := by ring
  · refine Eventually.of_forall fun z => ?_
    have hpi : Continuous (fun P : Param d => piProj (z.1 : Space d) P - z.2) := by
      unfold piProj
      exact (continuous_snd.add (continuous_fst.inner continuous_const)).sub continuous_const
    exact ((φ.continuous.comp hpi).mul continuous_const).continuousAt

private lemma dualExtOp_aestronglyMeasurable {d : ℕ} (hd : 3 ≤ d) (φ : SchwartzMap ℝ ℂ)
    {g : Metric.sphere (0 : Space d) 1 × ℝ → ℂ}
    (hg : AEStronglyMeasurable g ((volume : Measure (Space d)).toSphere.prod volume))
    (hg_fin : eLpNorm g (ENNReal.ofReal (qCrit d))
      ((volume : Measure (Space d)).toSphere.prod volume) ≠ ⊤)
    (S : Set (Param d)) :
    AEStronglyMeasurable (dualExtOp (fun t => φ t) g) ((volume.prod volume).restrict S) :=
  (continuous_dualExtOp hd φ hg hg_fin).aestronglyMeasurable

private lemma dualExtOp_add_profile {d : ℕ} (hd : 3 ≤ d) (φ₁ φ₂ : SchwartzMap ℝ ℂ)
    {g : Metric.sphere (0 : Space d) 1 × ℝ → ℂ}
    (hg : AEStronglyMeasurable g ((volume : Measure (Space d)).toSphere.prod volume))
    (hg_fin : eLpNorm g (ENNReal.ofReal (qCrit d))
      ((volume : Measure (Space d)).toSphere.prod volume) ≠ ⊤) (P : Param d) :
    dualExtOp (fun t => φ₁ t + φ₂ t) g P =
      dualExtOp (fun t => φ₁ t) g P + dualExtOp (fun t => φ₂ t) g P := by
  have h1 := dualExtOp_prod_integrable hd φ₁ hg hg_fin P
  have h2 := dualExtOp_prod_integrable hd φ₂ hg hg_fin P
  have hsum_int : Integrable (fun z : Metric.sphere (0 : Space d) 1 × ℝ =>
      (φ₁ (piProj (z.1 : Space d) P - z.2) + φ₂ (piProj (z.1 : Space d) P - z.2)) * g z)
      ((volume : Measure (Space d)).toSphere.prod volume) := by
    have heq : (fun z : Metric.sphere (0 : Space d) 1 × ℝ =>
        (φ₁ (piProj (z.1 : Space d) P - z.2) + φ₂ (piProj (z.1 : Space d) P - z.2)) * g z) =
      (fun z => φ₁ (piProj (z.1 : Space d) P - z.2) * g z +
        φ₂ (piProj (z.1 : Space d) P - z.2) * g z) := by
      funext z; ring
    rw [heq]
    exact h1.add h2
  have hL : dualExtOp (fun t => φ₁ t + φ₂ t) g P =
      ∫ z, (φ₁ (piProj (z.1 : Space d) P - z.2) + φ₂ (piProj (z.1 : Space d) P - z.2)) * g z
        ∂((volume : Measure (Space d)).toSphere.prod volume) :=
    (integral_prod _ hsum_int).symm
  rw [hL, dualExtOp_eq_prod_integral hd φ₁ hg hg_fin P, dualExtOp_eq_prod_integral hd φ₂ hg hg_fin P]
  have heq : (fun z : Metric.sphere (0 : Space d) 1 × ℝ =>
      (φ₁ (piProj (z.1 : Space d) P - z.2) + φ₂ (piProj (z.1 : Space d) P - z.2)) * g z) =
    (fun z => φ₁ (piProj (z.1 : Space d) P - z.2) * g z +
      φ₂ (piProj (z.1 : Space d) P - z.2) * g z) := by
    funext z; ring
  rw [heq, integral_add h1 h2]

private lemma dualExtOp_split_trunc {d : ℕ} (hd : 3 ≤ d) (φ : SchwartzMap ℝ ℂ)
    (Z : ℝ) {g : Metric.sphere (0 : Space d) 1 × ℝ → ℂ}
    (hg : AEStronglyMeasurable g ((volume : Measure (Space d)).toSphere.prod volume))
    (hg_fin : eLpNorm g (ENNReal.ofReal (qCrit d))
      ((volume : Measure (Space d)).toSphere.prod volume) ≠ ⊤) (P : Param d) :
    dualExtOp (fun t => φ t) g P =
      dualExtOp (fun t => φ t)
          (Set.indicator {z : Metric.sphere (0 : Space d) 1 × ℝ | |z.2| ≤ 5 * Z} g) P +
        dualExtOp (fun t => φ t)
          (Set.indicator {z : Metric.sphere (0 : Space d) 1 × ℝ | |z.2| ≤ 5 * Z}ᶜ g) P := by
  set S : Set (Metric.sphere (0 : Space d) 1 × ℝ) := {z | |z.2| ≤ 5 * Z}
  have hS_meas : MeasurableSet S :=
    isClosed_le (continuous_abs.comp continuous_snd) continuous_const |>.measurableSet
  have h_in_meas : AEStronglyMeasurable (S.indicator g)
      ((volume : Measure (Space d)).toSphere.prod volume) := hg.indicator hS_meas
  have h_out_meas : AEStronglyMeasurable (Sᶜ.indicator g)
      ((volume : Measure (Space d)).toSphere.prod volume) := hg.indicator hS_meas.compl
  have h_in_fin : eLpNorm (S.indicator g) (ENNReal.ofReal (qCrit d))
      ((volume : Measure (Space d)).toSphere.prod volume) ≠ ⊤ := by
    have hle : eLpNorm (S.indicator g) (ENNReal.ofReal (qCrit d))
        ((volume : Measure (Space d)).toSphere.prod volume) ≤
        eLpNorm g (ENNReal.ofReal (qCrit d))
          ((volume : Measure (Space d)).toSphere.prod volume) :=
      eLpNorm_mono_eNorm h_in_meas fun z => by
        by_cases hz : z ∈ S <;> simp [Set.indicator_apply, hz]
    exact ne_top_of_le_ne_top hg_fin hle
  have h_out_fin : eLpNorm (Sᶜ.indicator g) (ENNReal.ofReal (qCrit d))
      ((volume : Measure (Space d)).toSphere.prod volume) ≠ ⊤ := by
    have hle : eLpNorm (Sᶜ.indicator g) (ENNReal.ofReal (qCrit d))
        ((volume : Measure (Space d)).toSphere.prod volume) ≤
        eLpNorm g (ENNReal.ofReal (qCrit d))
          ((volume : Measure (Space d)).toSphere.prod volume) :=
      eLpNorm_mono_eNorm h_out_meas fun z => by
        by_cases hz : z ∈ Sᶜ <;> simp [Set.indicator_apply, hz]
    exact ne_top_of_le_ne_top hg_fin hle
  rw [dualExtOp_eq_prod_integral hd φ hg hg_fin P,
      dualExtOp_eq_prod_integral hd φ h_in_meas h_in_fin P,
      dualExtOp_eq_prod_integral hd φ h_out_meas h_out_fin P]
  have h1 := dualExtOp_prod_integrable hd φ h_in_meas h_in_fin P
  have h2 := dualExtOp_prod_integrable hd φ h_out_meas h_out_fin P
  rw [← integral_add h1 h2]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  by_cases hz : z ∈ S <;> simp [hz]

private lemma measurePreserving_sphere_shift {d : ℕ} (P₀ : Param d) :
    MeasurePreserving
      (fun z : Metric.sphere (0 : Space d) 1 × ℝ => (z.1, z.2 + piProj (z.1 : Space d) P₀))
      ((volume : Measure (Space d)).toSphere.prod volume)
      ((volume : Measure (Space d)).toSphere.prod volume) := by
  set σ : Measure (Metric.sphere (0 : Space d) 1) := (volume : Measure (Space d)).toSphere
  set T : Metric.sphere (0 : Space d) 1 × ℝ → Metric.sphere (0 : Space d) 1 × ℝ :=
    fun z => (z.1, z.2 + piProj (z.1 : Space d) P₀)
  have hT_cont : Continuous T := by
    have hpi : Continuous (fun u : Metric.sphere (0 : Space d) 1 => piProj (u : Space d) P₀) := by
      unfold piProj
      exact continuous_const.add (continuous_const.inner continuous_subtypeVal)
    exact continuous_fst.prodMk (continuous_snd.add (hpi.comp continuous_fst))
  refine ⟨hT_cont.measurable, ?_⟩
  refine Measure.ext fun s hs => ?_
  rw [Measure.map_apply hT_cont.measurable hs, Measure.prod_apply (hT_cont.measurable hs),
      Measure.prod_apply hs]
  refine lintegral_congr fun u => ?_
  have hpre : Prod.mk u ⁻¹' (T ⁻¹' s) =
      (fun r : ℝ => r + piProj (u : Space d) P₀) ⁻¹' (Prod.mk u ⁻¹' s) := rfl
  rw [hpre, measure_preimage_add_right]

private lemma localEphi_translate_zero {d : ℕ} (hd : 3 ≤ d) (φ : SchwartzMap ℝ ℂ)
    (C : ℝ) (hC : 0 < C)
    (h0 : ∀ (Z : ℝ) (g : Metric.sphere (0 : Space d) 1 × ℝ → ℂ),
      2 ≤ Z →
      AEStronglyMeasurable g ((volume : Measure (Space d)).toSphere.prod volume) →
      eLpNorm g (ENNReal.ofReal (qCrit d))
        ((volume : Measure (Space d)).toSphere.prod volume) ≠ ⊤ →
      eLpNorm (dualExtOp (fun t => φ t) g) (ENNReal.ofReal (qCrit d))
          ((volume.prod volume).restrict (paramBall 0 Z)) ≤
        ENNReal.ofReal (C * lLog Z ^ (2 / qCrit d)) *
          eLpNorm g (ENNReal.ofReal (qCrit d))
            ((volume : Measure (Space d)).toSphere.prod volume)) :
    ∀ (Z : ℝ) (P₀ : Param d) (g : Metric.sphere (0 : Space d) 1 × ℝ → ℂ),
      2 ≤ Z →
      AEStronglyMeasurable g ((volume : Measure (Space d)).toSphere.prod volume) →
      eLpNorm g (ENNReal.ofReal (qCrit d))
        ((volume : Measure (Space d)).toSphere.prod volume) ≠ ⊤ →
      eLpNorm (dualExtOp (fun t => φ t) g) (ENNReal.ofReal (qCrit d))
          ((volume.prod volume).restrict (paramBall P₀ Z)) ≤
        ENNReal.ofReal (C * lLog Z ^ (2 / qCrit d)) *
          eLpNorm g (ENNReal.ofReal (qCrit d))
            ((volume : Measure (Space d)).toSphere.prod volume) := by
  intro Z P₀ g hZ hg hg_fin
  set σ : Measure (Metric.sphere (0 : Space d) 1) := (volume : Measure (Space d)).toSphere
  set μ : Measure (Metric.sphere (0 : Space d) 1 × ℝ) := σ.prod volume
  set T : Metric.sphere (0 : Space d) 1 × ℝ → Metric.sphere (0 : Space d) 1 × ℝ :=
    fun z => (z.1, z.2 + piProj (z.1 : Space d) P₀)
  have hT_mp : MeasurePreserving T μ μ := measurePreserving_sphere_shift P₀
  set g1 : Metric.sphere (0 : Space d) 1 × ℝ → ℂ := g ∘ T
  have hg1_meas : AEStronglyMeasurable g1 μ := hg.comp_measurePreserving hT_mp
  have hg1_norm : eLpNorm g1 (ENNReal.ofReal (qCrit d)) μ =
      eLpNorm g (ENNReal.ofReal (qCrit d)) μ :=
    eLpNorm_comp_measurePreserving hg hT_mp
  have hg1_fin : eLpNorm g1 (ENNReal.ofReal (qCrit d)) μ ≠ ⊤ := by
    rw [hg1_norm]; exact hg_fin
  have hshift_op : ∀ P : Param d,
      dualExtOp (fun t => φ t) g (P + P₀) = dualExtOp (fun t => φ t) g1 P := by
    intro P
    unfold dualExtOp
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    dsimp only
    have hsub := integral_add_right_eq_self (μ := (volume : Measure ℝ))
      (fun s : ℝ => φ (piProj (u : Space d) (P + P₀) - s) * g (u, s))
      (piProj (u : Space d) P₀)
    rw [← hsub]
    refine integral_congr_ae (Eventually.of_forall fun s => ?_)
    dsimp only
    have harg : piProj (u : Space d) (P + P₀) - (s + piProj (u : Space d) P₀) =
        piProj (u : Space d) P - s := by
      rw [piProj_add]; ring
    rw [harg]
    rfl
  set S : Param d → Param d := fun P => P + P₀
  have hS_mp_full : MeasurePreserving S (volume.prod volume) (volume.prod volume) :=
    (measurePreserving_add_right (volume : Measure (Space d)) P₀.1).prod
      (measurePreserving_add_right (volume : Measure ℝ) P₀.2)
  have hS_mp : MeasurePreserving S
      ((volume.prod volume).restrict (paramBall 0 Z))
      ((volume.prod volume).restrict (paramBall P₀ Z)) := by
    have hpre : S ⁻¹' paramBall P₀ Z = paramBall 0 Z := by
      ext P
      simp [S, paramBall]
    have hmeas_ball : MeasurableSet (paramBall P₀ Z) := by
      have hc : Continuous (fun P : Param d => euclidParamNorm (P - P₀)) := by
        unfold euclidParamNorm
        exact Real.continuous_sqrt.comp
          (((continuous_fst.sub continuous_const).norm.pow 2).add
            ((continuous_snd.sub continuous_const).pow 2))
      exact (isOpen_lt hc continuous_const).measurableSet
    rw [← hpre]
    exact hS_mp_full.restrict_preimage hmeas_ball
  have hLHS : eLpNorm (dualExtOp (fun t => φ t) g) (ENNReal.ofReal (qCrit d))
      ((volume.prod volume).restrict (paramBall P₀ Z)) =
      eLpNorm (dualExtOp (fun t => φ t) g1) (ENNReal.ofReal (qCrit d))
        ((volume.prod volume).restrict (paramBall 0 Z)) := by
    have hcomp := eLpNorm_comp_measurePreserving (p := ENNReal.ofReal (qCrit d))
      (dualExtOp_aestronglyMeasurable hd φ hg hg_fin (paramBall P₀ Z)) hS_mp
    rw [← hcomp]
    congr 1
    funext P
    exact hshift_op P
  rw [hLHS, ← hg1_norm]
  exact h0 Z g1 hZ hg1_meas hg1_fin

private lemma localEphi_of_zero_center {d : ℕ} (hd : 3 ≤ d) (φ : SchwartzMap ℝ ℂ)
    (h0 : ∃ C : ℝ, 0 < C ∧
      ∀ (Z : ℝ) (g : Metric.sphere (0 : Space d) 1 × ℝ → ℂ),
        2 ≤ Z →
        AEStronglyMeasurable g ((volume : Measure (Space d)).toSphere.prod volume) →
        eLpNorm g (ENNReal.ofReal (qCrit d))
          ((volume : Measure (Space d)).toSphere.prod volume) ≠ ⊤ →
        eLpNorm (dualExtOp (fun t => φ t) g) (ENNReal.ofReal (qCrit d))
            ((volume.prod volume).restrict (paramBall 0 Z)) ≤
          ENNReal.ofReal (C * lLog Z ^ (2 / qCrit d)) *
            eLpNorm g (ENNReal.ofReal (qCrit d))
              ((volume : Measure (Space d)).toSphere.prod volume)) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (Z : ℝ) (P₀ : Param d) (g : Metric.sphere (0 : Space d) 1 × ℝ → ℂ),
        2 ≤ Z →
        AEStronglyMeasurable g ((volume : Measure (Space d)).toSphere.prod volume) →
        eLpNorm (dualExtOp (fun t => φ t) g) (ENNReal.ofReal (qCrit d))
            ((volume.prod volume).restrict (paramBall P₀ Z)) ≤
          ENNReal.ofReal (C * lLog Z ^ (2 / qCrit d)) *
            eLpNorm g (ENNReal.ofReal (qCrit d))
              ((volume : Measure (Space d)).toSphere.prod volume) := by
  rcases h0 with ⟨C, hC, hbound⟩
  refine ⟨C, hC, fun Z P₀ g hZ hg => ?_⟩
  by_cases hg_top : eLpNorm g (ENNReal.ofReal (qCrit d))
      ((volume : Measure (Space d)).toSphere.prod volume) = ⊤
  · rw [hg_top]
    have hpos : 0 < C * lLog Z ^ (2 / qCrit d) :=
      mul_pos hC (Real.rpow_pos_of_pos (lLog_pos (by linarith)) _)
    have hne : ENNReal.ofReal (C * lLog Z ^ (2 / qCrit d)) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr hpos).ne'
    rw [ENNReal.mul_top hne]
    exact le_top
  · exact localEphi_translate_zero hd φ C hC hbound Z P₀ g hZ hg hg_top

private lemma schwartz_split_pos_neg (φ : SchwartzMap ℝ ℂ)
    (hcomp : HasCompactSupport (fun ρ : ℝ => ∫ t : ℝ, φ t * ePhase (-(t * ρ))))
    (hzero : (0 : ℝ) ∉ tsupport (fun ρ : ℝ => ∫ t : ℝ, φ t * ePhase (-(t * ρ)))) :
    ∃ (c C₀ : ℝ) (φ₁ φ₂ : SchwartzMap ℝ ℂ),
      0 < c ∧ c < C₀ ∧
      (∀ t : ℝ, φ t = φ₁ t + φ₂ t) ∧
      (∀ ρ : ℝ, (∫ t : ℝ, φ₁ t * ePhase (-(t * ρ))) ≠ 0 → ρ ∈ Icc c C₀) ∧
      (∀ ρ : ℝ, (∫ t : ℝ, φ₂ t * ePhase (-(t * ρ))) ≠ 0 → ρ ∈ Icc (-C₀) (-c)) := by
  set h : ℝ → ℂ := fun ρ => ∫ t : ℝ, φ t * ePhase (-(t * ρ))
  have hh_eq : h = fun ρ => (𝓕 φ : 𝓢(ℝ, ℂ)) ρ := by
    funext ρ
    rw [SchwartzMap.fourier_coe, fourier_1d_eq_le]
  have hopen : (tsupport h)ᶜ ∈ nhds (0 : ℝ) :=
    (isClosed_tsupport h).isOpen_compl.mem_nhds hzero
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.mem_nhds_iff.mp hopen
  obtain ⟨R, _, hR⟩ := (hcomp.isBounded.subset subset_rfl).exists_pos_norm_le
  set c : ℝ := δ / 2
  set C₀ : ℝ := max R (2 * c)
  have hc_pos : 0 < c := half_pos hδ_pos
  have hc_lt : c < C₀ := lt_of_lt_of_le (show c < 2 * c by dsimp only [c]; linarith) (le_max_right _ _)
  have hsupp_h : ∀ ρ : ℝ, h ρ ≠ 0 → c ≤ |ρ| ∧ |ρ| ≤ C₀ := by
    intro ρ hne
    have hmem : ρ ∈ tsupport h := subset_tsupport h hne
    have hge : δ ≤ |ρ| := by
      by_contra hlt
      push_neg at hlt
      have hb : ρ ∈ Metric.ball (0 : ℝ) δ := by
        simpa [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using hlt
      exact hδ_ball hb hmem
    have hle : |ρ| ≤ R := by
      simpa [Real.norm_eq_abs] using hR ρ hmem
    exact ⟨by dsimp only [c]; linarith, hle.trans (le_max_left _ _)⟩
  let b : ContDiffBump ((c + C₀) / 2) :=
    ⟨(C₀ - c) / 2, C₀ / 2, by linarith, by linarith⟩
  let h₁_fun : ℝ → ℂ := fun ρ => ((b ρ : ℝ) : ℂ) * (𝓕 φ : 𝓢(ℝ, ℂ)) ρ
  let h₂_fun : ℝ → ℂ := fun ρ => ((1 - b ρ : ℝ) : ℂ) * (𝓕 φ : 𝓢(ℝ, ℂ)) ρ
  have hh₁_cd : ContDiff ℝ (∞ : WithTop ℕ∞) h₁_fun :=
    (Complex.ofRealCLM.contDiff.comp b.contDiff).mul ((𝓕 φ : 𝓢(ℝ, ℂ)).smooth ⊤)
  have hh₂_cd : ContDiff ℝ (∞ : WithTop ℕ∞) h₂_fun :=
    (Complex.ofRealCLM.contDiff.comp (contDiff_const.sub b.contDiff)).mul ((𝓕 φ : 𝓢(ℝ, ℂ)).smooth ⊤)
  have hh₁_cs : HasCompactSupport h₁_fun := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -C₀) (b := C₀)) ?_
    intro ρ hρ
    have hne : h ρ ≠ 0 := by
      intro hz
      apply hρ
      rw [hh_eq] at hz
      simp [h₁_fun, hz]
    exact abs_le.mp (hsupp_h ρ hne).2
  have hh₂_cs : HasCompactSupport h₂_fun := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -C₀) (b := C₀)) ?_
    intro ρ hρ
    have hne : h ρ ≠ 0 := by
      intro hz
      apply hρ
      rw [hh_eq] at hz
      simp [h₂_fun, hz]
    exact abs_le.mp (hsupp_h ρ hne).2
  let h₁ : 𝓢(ℝ, ℂ) := hh₁_cs.toSchwartzMap hh₁_cd
  let h₂ : 𝓢(ℝ, ℂ) := hh₂_cs.toSchwartzMap hh₂_cd
  let φ₁ : 𝓢(ℝ, ℂ) := 𝓕⁻ h₁
  let φ₂ : 𝓢(ℝ, ℂ) := 𝓕⁻ h₂
  have hsum_h : h₁ + h₂ = 𝓕 φ := by
    ext ρ
    change h₁_fun ρ + h₂_fun ρ = (𝓕 φ : 𝓢(ℝ, ℂ)) ρ
    dsimp only [h₁_fun, h₂_fun]
    push_cast
    ring
  refine ⟨c, C₀, φ₁, φ₂, hc_pos, hc_lt, ?_, ?_, ?_⟩
  · intro t
    have hinv : φ = φ₁ + φ₂ := by
      calc φ = 𝓕⁻ (𝓕 φ) := (fourierInv_fourier_eq φ).symm
        _ = 𝓕⁻ (h₁ + h₂) := by rw [hsum_h]
        _ = 𝓕⁻ h₁ + 𝓕⁻ h₂ := map_add _ _ _
    rw [hinv]
    rfl
  · intro ρ hne
    have hft : (∫ t : ℝ, φ₁ t * ePhase (-(t * ρ))) = h₁_fun ρ := by
      rw [← fourier_1d_eq_le, ← SchwartzMap.fourier_coe]
      change (𝓕 (𝓕⁻ h₁)) ρ = h₁_fun ρ
      rw [fourier_fourierInv_eq]
      rfl
    rw [hft] at hne
    have hb_ne : b ρ ≠ 0 := by
      intro hz; apply hne; simp [h₁_fun, hz]
    have hh_ne : h ρ ≠ 0 := by
      intro hz; apply hne; rw [hh_eq] at hz; simp [h₁_fun, hz]
    have hmem_b : ρ ∈ Metric.ball ((c + C₀) / 2) (C₀ / 2) := by
      have : Function.support b ⊆ Metric.ball ((c + C₀) / 2) (C₀ / 2) := by rw [b.support_eq]
      exact this hb_ne
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hmem_b
    have hρ_pos : 0 < ρ := by linarith [hmem_b.1]
    have habs := hsupp_h ρ hh_ne
    rw [abs_of_pos hρ_pos] at habs
    exact habs
  · intro ρ hne
    have hft : (∫ t : ℝ, φ₂ t * ePhase (-(t * ρ))) = h₂_fun ρ := by
      rw [← fourier_1d_eq_le, ← SchwartzMap.fourier_coe]
      change (𝓕 (𝓕⁻ h₂)) ρ = h₂_fun ρ
      rw [fourier_fourierInv_eq]
      rfl
    rw [hft] at hne
    have h1b_ne : 1 - b ρ ≠ 0 := by
      intro hz; apply hne; dsimp only [h₂_fun]; rw [hz]; simp
    have hh_ne : h ρ ≠ 0 := by
      intro hz; apply hne; rw [hh_eq] at hz; simp [h₂_fun, hz]
    have habs := hsupp_h ρ hh_ne
    have hρ_neg : ρ < 0 := by
      by_contra hge
      push_neg at hge
      rw [abs_of_nonneg hge] at habs
      have hmem : ρ ∈ Metric.closedBall ((c + C₀) / 2) b.rIn := by
        rw [Metric.mem_closedBall, Real.dist_eq]
        change |ρ - (c + C₀) / 2| ≤ (C₀ - c) / 2
        rw [abs_le]
        exact ⟨by linarith [habs.1], by linarith [habs.2]⟩
      have hb1 : b ρ = 1 := b.one_of_mem_closedBall hmem
      exact h1b_ne (by linarith)
    rw [abs_of_neg hρ_neg] at habs
    exact ⟨by linarith [habs.2], by linarith [habs.1]⟩

private lemma schwartz_refl_deriv (φ : SchwartzMap ℝ ℂ) :
    ∃ ψ : SchwartzMap ℝ ℂ,
      (∀ t : ℝ, ψ t = φ (-t)) ∧
      (∀ ρ : ℝ, (∫ t : ℝ, ψ t * ePhase (-(t * ρ))) =
        ∫ t : ℝ, φ t * ePhase (-(t * (-ρ)))) ∧
      (∀ (k : ℕ) (ρ : ℝ),
        ‖iteratedDeriv k (fun r => ∫ t : ℝ, ψ t * ePhase (-(t * r))) ρ‖ =
        ‖iteratedDeriv k (fun r => ∫ t : ℝ, φ t * ePhase (-(t * r))) (-ρ)‖) := by
  let ψ : 𝓢(ℝ, ℂ) :=
    { toFun := fun t => φ (-t)
      smooth' := (φ.smooth ⊤).comp contDiff_neg
      decay' := fun k n => by
        obtain ⟨C, hC⟩ := φ.decay' k n
        refine ⟨C, fun t => ?_⟩
        have h1 : ‖iteratedFDeriv ℝ n (fun s : ℝ => φ (-s)) t‖ =
            ‖iteratedFDeriv ℝ n φ (-t)‖ := by
          rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, norm_iteratedFDeriv_eq_norm_iteratedDeriv,
              iteratedDeriv_comp_neg, norm_smul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
        rw [h1, ← norm_neg t]
        exact hC (-t) }
  have hft : ∀ ρ : ℝ, (∫ t : ℝ, ψ t * ePhase (-(t * ρ))) =
      ∫ t : ℝ, φ t * ePhase (-(t * (-ρ))) := by
    intro ρ
    have hsub := integral_neg_eq_self (fun t : ℝ => φ t * ePhase (-(t * (-ρ)))) volume
    rw [← hsub]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    dsimp only
    have harg : -((-t) * (-ρ)) = -(t * ρ) := by ring
    rw [harg]
    rfl
  refine ⟨ψ, fun _ => rfl, hft, fun k ρ => ?_⟩
  set F : ℝ → ℂ := fun s => ∫ t : ℝ, φ t * ePhase (-(t * s))
  have hfun : (fun r : ℝ => ∫ t : ℝ, ψ t * ePhase (-(t * r))) = fun r => F (-r) :=
    funext hft
  rw [hfun, iteratedDeriv_comp_neg, norm_smul, norm_pow, norm_neg, norm_one, one_pow, one_mul]

private lemma dualExtOp_refl_eLpNorm {d : ℕ} (hd : 3 ≤ d) (φ ψ : SchwartzMap ℝ ℂ)
    (hψ : ∀ t : ℝ, ψ t = φ (-t))
    (C : ℝ) (hC : 0 < C)
    (hpos : ∀ (Z : ℝ) (g : Metric.sphere (0 : Space d) 1 × ℝ → ℂ),
      2 ≤ Z →
      AEStronglyMeasurable g ((volume : Measure (Space d)).toSphere.prod volume) →
      eLpNorm g (ENNReal.ofReal (qCrit d))
        ((volume : Measure (Space d)).toSphere.prod volume) ≠ ⊤ →
      eLpNorm (dualExtOp (fun t => ψ t) g) (ENNReal.ofReal (qCrit d))
          ((volume.prod volume).restrict (paramBall 0 Z)) ≤
        ENNReal.ofReal (C * lLog Z ^ (2 / qCrit d)) *
          eLpNorm g (ENNReal.ofReal (qCrit d))
            ((volume : Measure (Space d)).toSphere.prod volume)) :
    ∀ (Z : ℝ) (g : Metric.sphere (0 : Space d) 1 × ℝ → ℂ),
      2 ≤ Z →
      AEStronglyMeasurable g ((volume : Measure (Space d)).toSphere.prod volume) →
      eLpNorm g (ENNReal.ofReal (qCrit d))
        ((volume : Measure (Space d)).toSphere.prod volume) ≠ ⊤ →
      eLpNorm (dualExtOp (fun t => φ t) g) (ENNReal.ofReal (qCrit d))
          ((volume.prod volume).restrict (paramBall 0 Z)) ≤
        ENNReal.ofReal (C * lLog Z ^ (2 / qCrit d)) *
          eLpNorm g (ENNReal.ofReal (qCrit d))
            ((volume : Measure (Space d)).toSphere.prod volume) := by
  intro Z g hZ hg hg_fin
  set σ : Measure (Metric.sphere (0 : Space d) 1) := (volume : Measure (Space d)).toSphere
  set μ : Measure (Metric.sphere (0 : Space d) 1 × ℝ) := σ.prod volume
  set R_s : Metric.sphere (0 : Space d) 1 × ℝ → Metric.sphere (0 : Space d) 1 × ℝ :=
    fun z => (z.1, -z.2)
  have hRs_mp : MeasurePreserving R_s μ μ :=
    (MeasurePreserving.id σ).prod (Measure.measurePreserving_neg volume)
  set g1 : Metric.sphere (0 : Space d) 1 × ℝ → ℂ := g ∘ R_s
  have hg1_meas : AEStronglyMeasurable g1 μ := hg.comp_measurePreserving hRs_mp
  have hg1_norm : eLpNorm g1 (ENNReal.ofReal (qCrit d)) μ =
      eLpNorm g (ENNReal.ofReal (qCrit d)) μ :=
    eLpNorm_comp_measurePreserving hg hRs_mp
  have hg1_fin : eLpNorm g1 (ENNReal.ofReal (qCrit d)) μ ≠ ⊤ := by
    rw [hg1_norm]; exact hg_fin
  have hrefl_op : ∀ P : Param d,
      dualExtOp (fun t => φ t) g P = dualExtOp (fun t => ψ t) g1 (-P) := by
    intro P
    unfold dualExtOp
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    dsimp only
    have hsub := integral_neg_eq_self
      (fun s : ℝ => φ (piProj (u : Space d) P - s) * g (u, s)) volume
    rw [← hsub]
    refine integral_congr_ae (Eventually.of_forall fun s => ?_)
    dsimp only
    have harg : -(piProj (u : Space d) (-P) - s) = piProj (u : Space d) P - (-s) := by
      rw [piProj_neg]; ring
    rw [hψ, harg]
    rfl
  set negP : Param d → Param d := fun P => -P
  have hnegP_mp_full : MeasurePreserving negP (volume.prod volume) (volume.prod volume) :=
    (Measure.measurePreserving_neg volume).prod (Measure.measurePreserving_neg volume)
  have hnegP_mp : MeasurePreserving negP
      ((volume.prod volume).restrict (paramBall 0 Z))
      ((volume.prod volume).restrict (paramBall 0 Z)) := by
    have hpre : negP ⁻¹' paramBall 0 Z = paramBall 0 Z := by
      ext P
      simp [negP, paramBall, euclidParamNorm_neg]
    have hmeas_ball : MeasurableSet (paramBall (0 : Param d) Z) := by
      have hc : Continuous (fun P : Param d => euclidParamNorm (P - 0)) := by
        unfold euclidParamNorm
        exact Real.continuous_sqrt.comp
          (((continuous_fst.sub continuous_const).norm.pow 2).add
            ((continuous_snd.sub continuous_const).pow 2))
      exact (isOpen_lt hc continuous_const).measurableSet
    simpa only [hpre] using hnegP_mp_full.restrict_preimage hmeas_ball
  have hLHS : eLpNorm (dualExtOp (fun t => φ t) g) (ENNReal.ofReal (qCrit d))
      ((volume.prod volume).restrict (paramBall 0 Z)) =
      eLpNorm (dualExtOp (fun t => ψ t) g1) (ENNReal.ofReal (qCrit d))
        ((volume.prod volume).restrict (paramBall 0 Z)) := by
    have hcomp := eLpNorm_comp_measurePreserving (p := ENNReal.ofReal (qCrit d))
      (dualExtOp_aestronglyMeasurable hd ψ hg1_meas hg1_fin (paramBall 0 Z)) hnegP_mp
    rw [← hcomp]
    congr 1
    funext P
    exact hrefl_op P
  rw [hLHS, ← hg1_norm]
  exact hpos Z g1 hZ hg1_meas hg1_fin

private lemma dualExtOp_tail_bound {d : ℕ} (hd : 3 ≤ d) (φ : SchwartzMap ℝ ℂ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (Z : ℝ) (g : Metric.sphere (0 : Space d) 1 × ℝ → ℂ),
        2 ≤ Z →
        AEStronglyMeasurable g ((volume : Measure (Space d)).toSphere.prod volume) →
        eLpNorm g (ENNReal.ofReal (qCrit d))
          ((volume : Measure (Space d)).toSphere.prod volume) ≠ ⊤ →
        let g_out := Set.indicator {z : Metric.sphere (0 : Space d) 1 × ℝ | |z.2| ≤ 5 * Z}ᶜ g
        AEStronglyMeasurable (dualExtOp (fun t => φ t) g_out)
            ((volume.prod volume).restrict (paramBall 0 Z)) ∧
        eLpNorm (dualExtOp (fun t => φ t) g_out) (ENNReal.ofReal (qCrit d))
            ((volume.prod volume).restrict (paramBall 0 Z)) ≤
          ENNReal.ofReal C *
            eLpNorm g (ENNReal.ofReal (qCrit d))
              ((volume : Measure (Space d)).toSphere.prod volume) := by
  set σ : Measure (Metric.sphere (0 : Space d) 1) := (volume : Measure (Space d)).toSphere
  set μ : Measure (Metric.sphere (0 : Space d) 1 × ℝ) := σ.prod volume
  obtain ⟨Cφ, hCφ_pos, hCφ⟩ := schwartz_decay_rpow_le φ (d + 3)
  set I_s : ℝ≥0∞ := ∫⁻ s : ℝ, ENNReal.ofReal ((1 + |s|) ^ (-(2 : ℝ)))
  have hIs_lt : I_s < ⊤ := lintegral_one_add_abs_sq_lt_top_le
  set V_s : ℝ≥0∞ := σ Set.univ
  have hVs_lt : V_s < ⊤ := toSphere_univ_lt_top d
  set V_b : ℝ≥0∞ := volume (Metric.closedBall (0 : Space d) 1)
  have hVb_lt : V_b < ⊤ := measure_closedBall_lt_top
  have hp0 : 0 < pCrit d := pCrit_pos hd
  have hp1 : 1 < pCrit d := one_lt_pCrit hd
  have hq0 : 0 < qCrit d := qCrit_pos hd
  have hq1 : 1 < qCrit d := one_lt_qCrit hd
  set C_tot : ℝ :=
    Cφ * 4 * (V_s.toReal * I_s.toReal) ^ (1 / pCrit d) * (2 * V_b.toReal) ^ (1 / qCrit d) + 1
  have hCtot_pos : 0 < C_tot := by positivity
  refine ⟨C_tot, hCtot_pos, fun Z g hZ hg hg_fin => ?_⟩
  set S : Set (Metric.sphere (0 : Space d) 1 × ℝ) := {z | |z.2| ≤ 5 * Z}
  set g_out := Sᶜ.indicator g
  have hS_meas : MeasurableSet S :=
    isClosed_le (continuous_abs.comp continuous_snd) continuous_const |>.measurableSet
  have hgout_meas : AEStronglyMeasurable g_out μ := hg.indicator hS_meas.compl
  have hgout_le : eLpNorm g_out (ENNReal.ofReal (qCrit d)) μ ≤
      eLpNorm g (ENNReal.ofReal (qCrit d)) μ :=
    eLpNorm_mono_eNorm hgout_meas fun z => by
      by_cases hz : z ∈ Sᶜ <;> simp [g_out, Set.indicator_apply, hz]
  have hgout_fin : eLpNorm g_out (ENNReal.ofReal (qCrit d)) μ ≠ ⊤ :=
    ne_top_of_le_ne_top hg_fin hgout_le
  refine ⟨dualExtOp_aestronglyMeasurable hd φ hgout_meas hgout_fin (paramBall 0 Z), ?_⟩
  have hpt : ∀ P ∈ paramBall (0 : Param d) Z,
      ‖dualExtOp (fun t => φ t) g_out P‖ₑ ≤
        ENNReal.ofReal (Cφ * 4 * Z ^ (-((d + 1 : ℕ) : ℝ)) *
            (V_s.toReal * I_s.toReal) ^ (1 / pCrit d)) *
          eLpNorm g (ENNReal.ofReal (qCrit d)) μ := by
    intro P hP
    rw [dualExtOp_eq_prod_integral hd φ hgout_meas hgout_fin P]
    have hnorm_le : ‖∫ z, φ (piProj (z.1 : Space d) P - z.2) * g_out z ∂μ‖ₑ ≤
        ∫⁻ z, ENNReal.ofReal (Cφ * 4 * Z ^ (-((d + 1 : ℕ) : ℝ)) *
            (1 + |z.2|) ^ (-(2 : ℝ))) * ‖g z‖ₑ ∂μ := by
      refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun z => ?_)
      by_cases hz : |z.2| ≤ 5 * Z
      · have h0 : g_out z = 0 := by simp [g_out, S, hz]
        simp [h0]
      · have hg_eq : g_out z = g z := by simp [g_out, S, hz]
        rw [hg_eq, eNorm_mul]
        refine mul_le_mul' ?_ le_rfl
        rw [← ofReal_norm_eq_eNorm_le]
        refine ENNReal.ofReal_le_ofReal ?_
        have hu : ‖(z.1 : Space d)‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using z.1.2
        have htail := tail_phase_dist_lower_bound hu hP hZ hz
        have h1 : 1 + |piProj (z.1 : Space d) P - z.2| ≥ Z := by linarith [htail.2]
        have h2 : 1 + |piProj (z.1 : Space d) P - z.2| ≥ (1 / 2 : ℝ) * (1 + |z.2|) := by
          linarith [htail.1]
        have hpos_t : 0 < 1 + |piProj (z.1 : Space d) P - z.2| := by positivity
        have hsplit : (1 + |piProj (z.1 : Space d) P - z.2|) ^ (-((d + 3 : ℕ) : ℝ)) =
            (1 + |piProj (z.1 : Space d) P - z.2|) ^ (-((d + 1 : ℕ) : ℝ)) *
              (1 + |piProj (z.1 : Space d) P - z.2|) ^ (-(2 : ℝ)) := by
          rw [← Real.rpow_add hpos_t]
          congr 1
          push_cast
          ring
        have hA : (1 + |piProj (z.1 : Space d) P - z.2|) ^ (-((d + 1 : ℕ) : ℝ)) ≤
            Z ^ (-((d + 1 : ℕ) : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos (by linarith) h1 (by positivity |> neg_nonpos.mpr)
        have hB : (1 + |piProj (z.1 : Space d) P - z.2|) ^ (-(2 : ℝ)) ≤
            4 * (1 + |z.2|) ^ (-(2 : ℝ)) := by
          have hpow := Real.rpow_le_rpow_of_nonpos (by positivity) h2 (by norm_num : -(2 : ℝ) ≤ 0)
          rw [Real.mul_rpow (by norm_num) (by positivity)] at hpow
          have hhalf : ((1 / 2 : ℝ)) ^ (-(2 : ℝ)) = 4 := by norm_num
          rw [hhalf] at hpow
          exact hpow
        calc ‖φ (piProj (z.1 : Space d) P - z.2)‖
            ≤ Cφ * (1 + ‖piProj (z.1 : Space d) P - z.2‖) ^ (-((d + 3 : ℕ) : ℝ)) := hCφ _
          _ = Cφ * (1 + |piProj (z.1 : Space d) P - z.2|) ^ (-((d + 3 : ℕ) : ℝ)) := by
              simp [Real.norm_eq_abs]
          _ = Cφ * ((1 + |piProj (z.1 : Space d) P - z.2|) ^ (-((d + 1 : ℕ) : ℝ)) *
                (1 + |piProj (z.1 : Space d) P - z.2|) ^ (-(2 : ℝ))) := by rw [hsplit]
          _ ≤ Cφ * (Z ^ (-((d + 1 : ℕ) : ℝ)) * (4 * (1 + |z.2|) ^ (-(2 : ℝ)))) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul hA hB (by positivity) (by positivity)) hCφ_pos.le
          _ = Cφ * 4 * Z ^ (-((d + 1 : ℕ) : ℝ)) * (1 + |z.2|) ^ (-(2 : ℝ)) := by ring
    have hpq : (pCrit d).HolderConjugate (qCrit d) := pCrit_holderConjugate_qCrit hd
    have hmeas_w : Measurable (fun z : Metric.sphere (0 : Space d) 1 × ℝ =>
        ENNReal.ofReal (Cφ * 4 * Z ^ (-((d + 1 : ℕ) : ℝ)) * (1 + |z.2|) ^ (-(2 : ℝ)))) :=
      ENNReal.measurable_ofReal.comp
        (measurable_const.mul
          (((continuous_const.add (continuous_abs.comp continuous_snd)).measurable).pow_const _))
    have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq hmeas_w.aemeasurable hg.eNorm
    have hq_ne0 : ENNReal.ofReal (qCrit d) ≠ 0 := (ENNReal.ofReal_pos.mpr hq0).ne'
    have hq_netop : ENNReal.ofReal (qCrit d) ≠ ⊤ := ENNReal.ofReal_ne_top
    have hg_eq : (∫⁻ z, ‖g z‖ₑ ^ qCrit d ∂μ) ^ (1 / qCrit d) =
        eLpNorm g (ENNReal.ofReal (qCrit d)) μ := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq_ne0 hq_netop hg,
          ENNReal.toReal_ofReal hq0.le]
    have hw_Lp : (∫⁻ z, ENNReal.ofReal (Cφ * 4 * Z ^ (-((d + 1 : ℕ) : ℝ)) *
          (1 + |z.2|) ^ (-(2 : ℝ))) ^ pCrit d ∂μ) ^ (1 / pCrit d) ≤
        ENNReal.ofReal (Cφ * 4 * Z ^ (-((d + 1 : ℕ) : ℝ)) *
          (V_s.toReal * I_s.toReal) ^ (1 / pCrit d)) := by
      set A : ℝ := Cφ * 4 * Z ^ (-((d + 1 : ℕ) : ℝ))
      have hA_nn : 0 ≤ A := by positivity
      have hpt2 : ∀ z : Metric.sphere (0 : Space d) 1 × ℝ,
          ENNReal.ofReal (A * (1 + |z.2|) ^ (-(2 : ℝ))) ^ pCrit d ≤
            ENNReal.ofReal (A ^ pCrit d) * ENNReal.ofReal ((1 + |z.2|) ^ (-(2 : ℝ))) := by
        intro z
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hp0.le,
            ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [Real.mul_rpow hA_nn (by positivity), ← Real.rpow_mul (by positivity)]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg z.2]) (by linarith))
          (by positivity)
      have hmeas_snd : Measurable (fun z : Metric.sphere (0 : Space d) 1 × ℝ =>
          ENNReal.ofReal ((1 + |z.2|) ^ (-(2 : ℝ)))) :=
        ENNReal.measurable_ofReal.comp
          (((continuous_const.add (continuous_abs.comp continuous_snd)).measurable).pow_const _)
      calc (∫⁻ z, ENNReal.ofReal (A * (1 + |z.2|) ^ (-(2 : ℝ))) ^ pCrit d ∂μ) ^ (1 / pCrit d)
          ≤ (∫⁻ z, ENNReal.ofReal (A ^ pCrit d) * ENNReal.ofReal ((1 + |z.2|) ^ (-(2 : ℝ))) ∂μ) ^
              (1 / pCrit d) :=
            ENNReal.rpow_le_rpow (lintegral_mono hpt2) (by positivity)
        _ = (ENNReal.ofReal (A ^ pCrit d) * (V_s * I_s)) ^ (1 / pCrit d) := by
            rw [lintegral_const_mul _ hmeas_snd, lintegral_prod _ hmeas_snd.aemeasurable]
            simp only [lintegral_const]
            dsimp only [I_s, V_s]
            rw [mul_comm (∫⁻ s : ℝ, ENNReal.ofReal ((1 + |s|) ^ (-(2 : ℝ)))) (σ Set.univ)]
        _ = ENNReal.ofReal (A * (V_s.toReal * I_s.toReal) ^ (1 / pCrit d)) := by
            rw [← ENNReal.ofReal_toReal (ENNReal.mul_ne_top hVs_lt.ne hIs_lt.ne),
                ENNReal.toReal_mul, ← ENNReal.ofReal_mul (by positivity),
                ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
                Real.mul_rpow (by positivity) (by positivity),
                ← Real.rpow_mul hA_nn, mul_one_div_cancel hp0.ne', Real.rpow_one]
    exact (hnorm_le.trans hH).trans (by rw [hg_eq]; exact mul_le_mul' hw_Lp le_rfl)
  have hvol_ball : (volume.prod volume) (paramBall (0 : Param d) Z) ≤
      ENNReal.ofReal (2 * V_b.toReal * Z ^ (d + 1)) := by
    have hsub := paramBall_subset_prod_closedBall_Icc (d := d) Z
    calc (volume.prod volume) (paramBall (0 : Param d) Z)
        ≤ (volume.prod volume) (Metric.closedBall (0 : Space d) Z ×ˢ Icc (-Z) Z) :=
          measure_mono hsub
      _ = volume (Metric.closedBall (0 : Space d) Z) * volume (Icc (-Z) Z) := Measure.prod_prod _ _
      _ = (ENNReal.ofReal (Z ^ d) * V_b) * ENNReal.ofReal (2 * Z) := by
          have hball_eq : Metric.closedBall (0 : Space d) Z =
              Z • Metric.closedBall (0 : Space d) 1 := by
            ext x
            simp only [Metric.mem_closedBall, dist_zero_right, Set.mem_smul_set]
            constructor
            · intro hx
              refine ⟨Z⁻¹ • x, ?_, by rw [smul_smul, mul_inv_cancel₀ (by linarith), one_smul]⟩
              rw [norm_smul, Real.norm_of_nonneg (by positivity)]
              exact (inv_mul_le_iff₀ (by linarith)).mpr (by linarith)
            · rintro ⟨y, hy, rfl⟩
              rw [norm_smul, Real.norm_of_nonneg (by linarith)]
              nlinarith
          have hfinrank : Module.finrank ℝ (Space d) = d := finrank_euclideanSpace_fin
          rw [hball_eq, Measure.addHaar_smul_of_nonneg volume (by linarith : 0 ≤ Z),
              hfinrank, Real.volume_Icc, show Z - -Z = 2 * Z by ring]
      _ = ENNReal.ofReal (2 * V_b.toReal * Z ^ (d + 1)) := by
          have hVb_eq : V_b = ENNReal.ofReal V_b.toReal := (ENNReal.ofReal_toReal hVb_lt.ne).symm
          have hZd_nn : 0 ≤ Z ^ d := pow_nonneg (by linarith) d
          nth_rw 1 [hVb_eq]
          rw [← ENNReal.ofReal_mul hZd_nn,
              ← ENNReal.ofReal_mul (mul_nonneg hZd_nn ENNReal.toReal_nonneg)]
          congr 1
          rw [pow_succ]
          ring
  have hq_ne0 : ENNReal.ofReal (qCrit d) ≠ 0 := (ENNReal.ofReal_pos.mpr hq0).ne'
  have hq_netop : ENNReal.ofReal (qCrit d) ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq_ne0 hq_netop
        (dualExtOp_aestronglyMeasurable hd φ hgout_meas hgout_fin (paramBall 0 Z)),
      ENNReal.toReal_ofReal hq0.le]
  have hball_meas : MeasurableSet (paramBall (0 : Param d) Z) := by
    have hc : Continuous (fun P : Param d => euclidParamNorm (P - 0)) := by
      unfold euclidParamNorm
      exact Real.continuous_sqrt.comp
        (((continuous_fst.sub continuous_const).norm.pow 2).add
          ((continuous_snd.sub continuous_const).pow 2))
    exact (isOpen_lt hc continuous_const).measurableSet
  set K₀ : ℝ := Cφ * 4 * Z ^ (-((d + 1 : ℕ) : ℝ)) * (V_s.toReal * I_s.toReal) ^ (1 / pCrit d)
  have hK0_nn : 0 ≤ K₀ := by positivity
  calc (∫⁻ P in paramBall 0 Z, ‖dualExtOp (fun t => φ t) g_out P‖ₑ ^ qCrit d ∂(volume.prod volume)) ^
        (1 / qCrit d)
      ≤ (∫⁻ _P in paramBall 0 Z,
          (ENNReal.ofReal K₀ * eLpNorm g (ENNReal.ofReal (qCrit d)) μ) ^ qCrit d
          ∂(volume.prod volume)) ^ (1 / qCrit d) := by
        refine ENNReal.rpow_le_rpow (setLIntegral_mono' hball_meas fun P hP => ?_) (by positivity)
        exact ENNReal.rpow_le_rpow (hpt P hP) hq0.le
    _ = ((ENNReal.ofReal K₀ * eLpNorm g (ENNReal.ofReal (qCrit d)) μ) ^ qCrit d *
          (volume.prod volume) (paramBall 0 Z)) ^ (1 / qCrit d) := by
        rw [setLIntegral_const]
    _ = (ENNReal.ofReal K₀ * eLpNorm g (ENNReal.ofReal (qCrit d)) μ) *
          ((volume.prod volume) (paramBall 0 Z)) ^ (1 / qCrit d) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
            mul_one_div_cancel hq0.ne', ENNReal.rpow_one]
    _ ≤ (ENNReal.ofReal K₀ * eLpNorm g (ENNReal.ofReal (qCrit d)) μ) *
          (ENNReal.ofReal (2 * V_b.toReal * Z ^ (d + 1))) ^ (1 / qCrit d) :=
        mul_le_mul' le_rfl (ENNReal.rpow_le_rpow hvol_ball (by positivity))
    _ = ENNReal.ofReal (K₀ * (2 * V_b.toReal * Z ^ (d + 1)) ^ (1 / qCrit d)) *
          eLpNorm g (ENNReal.ofReal (qCrit d)) μ := by
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
            mul_right_comm, ← ENNReal.ofReal_mul hK0_nn]
    _ ≤ ENNReal.ofReal C_tot * eLpNorm g (ENNReal.ofReal (qCrit d)) μ := by
        refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
        have hZ_pow : Z ^ (-((d + 1 : ℕ) : ℝ)) * (Z ^ (d + 1)) ^ (1 / qCrit d) ≤ 1 := by
          rw [← Real.rpow_natCast Z (d + 1), ← Real.rpow_mul (by linarith),
              ← Real.rpow_add (by linarith)]
          refine Real.rpow_le_one_of_one_le_of_nonpos (by linarith) ?_
          have h1 : ((d + 1 : ℕ) : ℝ) * (1 / qCrit d) ≤ ((d + 1 : ℕ) : ℝ) := by
            have hinv : 1 / qCrit d ≤ 1 := by rw [div_le_one hq0]; linarith
            nlinarith [Nat.cast_nonneg (α := ℝ) (d + 1)]
          linarith
        have hprod_eq : K₀ * (2 * V_b.toReal * Z ^ (d + 1)) ^ (1 / qCrit d) =
            Cφ * 4 * (V_s.toReal * I_s.toReal) ^ (1 / pCrit d) * (2 * V_b.toReal) ^ (1 / qCrit d) *
              (Z ^ (-((d + 1 : ℕ) : ℝ)) * (Z ^ (d + 1)) ^ (1 / qCrit d)) := by
          dsimp only [K₀]
          rw [Real.mul_rpow (mul_nonneg (by norm_num) ENNReal.toReal_nonneg) (by positivity)]
          ring
        rw [hprod_eq]
        have hcoeff_nn : 0 ≤ Cφ * 4 * (V_s.toReal * I_s.toReal) ^ (1 / pCrit d) *
            (2 * V_b.toReal) ^ (1 / qCrit d) := by positivity
        calc _ ≤ Cφ * 4 * (V_s.toReal * I_s.toReal) ^ (1 / pCrit d) *
                (2 * V_b.toReal) ^ (1 / qCrit d) * 1 :=
              mul_le_mul_of_nonneg_left hZ_pow hcoeff_nn
          _ ≤ C_tot := by dsimp only [C_tot]; linarith

private lemma etaMultiplier_vanish_ball {d : ℕ} (φ : SchwartzMap ℝ ℂ) (c C₀ : ℝ)
    (hsupp : ∀ ρ : ℝ, (∫ t : ℝ, φ t * ePhase (-(t * ρ))) ≠ 0 → ρ ∈ Icc c C₀)
    {ξ : Space d} (hξ : ξ ∈ Metric.ball (0 : Space d) c) :
    etaMultiplier d φ ξ = 0 := by
  unfold etaMultiplier
  split_ifs with h0
  · rfl
  · have hlt : ‖ξ‖ < c := by simpa [Metric.mem_ball, dist_zero_right] using hξ
    have hzero : (∫ t : ℝ, φ t * ePhase (-(t * ‖ξ‖))) = 0 := by
      by_contra hne
      linarith [(hsupp ‖ξ‖ hne).1]
    simp [hzero]

private lemma etaMultiplier_hasCompactSupport {d : ℕ} (φ : SchwartzMap ℝ ℂ) (c C₀ : ℝ)
    (hsupp : ∀ ρ : ℝ, (∫ t : ℝ, φ t * ePhase (-(t * ρ))) ≠ 0 → ρ ∈ Icc c C₀) :
    HasCompactSupport (etaMultiplier d φ) := by
  have hsub : Function.support (etaMultiplier d φ) ⊆ Metric.closedBall (0 : Space d) C₀ := by
    intro ξ hξ
    rw [Function.mem_support] at hξ
    unfold etaMultiplier at hξ
    split_ifs at hξ with h0
    · exact False.elim (hξ rfl)
    · have hne : (∫ t : ℝ, φ t * ePhase (-(t * ‖ξ‖))) ≠ 0 := by
        intro hz
        apply hξ
        simp [hz]
      have hle : ‖ξ‖ ≤ C₀ := (hsupp ‖ξ‖ hne).2
      simpa [Metric.mem_closedBall, dist_zero_right] using hle
  exact (isCompact_closedBall (0 : Space d) C₀).of_isClosed_subset isClosed_closure
    (closure_minimal hsub Metric.isClosed_closedBall)

private lemma etaMultiplier_zero_not_mem_tsupport {d : ℕ} (φ : SchwartzMap ℝ ℂ) (c C₀ : ℝ)
    (hc : 0 < c)
    (hsupp : ∀ ρ : ℝ, (∫ t : ℝ, φ t * ePhase (-(t * ρ))) ≠ 0 → ρ ∈ Icc c C₀) :
    (0 : Space d) ∉ tsupport (etaMultiplier d φ) := by
  intro hmem
  rw [tsupport, mem_closure_iff] at hmem
  obtain ⟨ξ, hξ_ball, hξ_supp⟩ :=
    hmem (Metric.ball (0 : Space d) c) Metric.isOpen_ball (Metric.mem_ball_self hc)
  exact hξ_supp (etaMultiplier_vanish_ball φ c C₀ hsupp hξ_ball)

private lemma etaMultiplier_smooth_compact_away_zero {d : ℕ} (hd : 3 ≤ d)
    (φ : SchwartzMap ℝ ℂ) (c C₀ : ℝ) (hc : 0 < c) (_hcC : c < C₀)
    (hsupp : ∀ ρ : ℝ, (∫ t : ℝ, φ t * ePhase (-(t * ρ))) ≠ 0 → ρ ∈ Icc c C₀) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (etaMultiplier d φ) ∧
    HasCompactSupport (etaMultiplier d φ) ∧
    (0 : Space d) ∉ tsupport (etaMultiplier d φ) := by
  refine ⟨?_, etaMultiplier_hasCompactSupport φ c C₀ hsupp,
    etaMultiplier_zero_not_mem_tsupport φ c C₀ hc hsupp⟩
  rw [contDiff_iff_contDiffAt]
  intro ξ₀
  by_cases hξ₀ : ξ₀ = 0
  · subst hξ₀
    have hEq0 : etaMultiplier d φ =ᶠ[nhds (0 : Space d)] fun _ => (0 : ℂ) := by
      filter_upwards [Metric.ball_mem_nhds (0 : Space d) hc] with ξ hξ
      exact etaMultiplier_vanish_ball φ c C₀ hsupp hξ
    exact contDiffAt_const.congr_of_eventuallyEq hEq0
  · have hnorm_ne : ‖ξ₀‖ ≠ 0 := norm_ne_zero_iff.mpr hξ₀
    have hopen : {ξ : Space d | ξ ≠ 0} ∈ nhds ξ₀ := isOpen_ne.mem_nhds hξ₀
    have hEq : etaMultiplier d φ =ᶠ[nhds ξ₀] fun ξ =>
        (ePhase (((d : ℝ) - 1) / 8))⁻¹ * (((‖ξ‖ ^ (-sDecay d) : ℝ) : ℂ)) *
          (𝓕 φ : 𝓢(ℝ, ℂ)) ‖ξ‖ := by
      filter_upwards [hopen] with ξ hξ
      unfold etaMultiplier
      rw [if_neg hξ, SchwartzMap.fourier_coe, fourier_1d_eq_le]
      have hr : (‖ξ‖ ^ (-sDecay d) : ℝ) = (‖ξ‖ ^ sDecay d)⁻¹ :=
        Real.rpow_neg (norm_nonneg ξ) (sDecay d)
      rw [hr, Complex.ofReal_inv, div_eq_mul_inv, mul_inv]
      ring
    refine ContDiffAt.congr_of_eventuallyEq ?_ hEq
    have hnorm_cd : ContDiffAt ℝ (∞ : WithTop ℕ∞) (fun ξ : Space d => ‖ξ‖) ξ₀ :=
      contDiffAt_id.norm ℝ hξ₀
    have hnum : ContDiffAt ℝ (∞ : WithTop ℕ∞) (fun ξ : Space d => (𝓕 φ : 𝓢(ℝ, ℂ)) ‖ξ‖) ξ₀ :=
      ((𝓕 φ : 𝓢(ℝ, ℂ)).smooth ⊤).contDiffAt.comp ξ₀ hnorm_cd
    have hrpow : ContDiffAt ℝ (∞ : WithTop ℕ∞) (fun ξ : Space d => ‖ξ‖ ^ (-sDecay d)) ξ₀ :=
      (Real.contDiffAt_rpow_const_of_ne (x := ‖ξ₀‖) (p := -sDecay d) hnorm_ne).comp ξ₀ hnorm_cd
    exact (contDiffAt_const.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp ξ₀ hrpow)).mul hnum

private lemma nontrivial_space {d : ℕ} (hd : 3 ≤ d) : Nontrivial (Space d) := by
  have hpos : 0 < d := by omega
  refine ⟨⟨0, EuclideanSpace.single ⟨0, hpos⟩ 1, ?_⟩⟩
  intro h0
  have := congr_arg (fun x : Space d => x ⟨0, hpos⟩) h0
  simp at this

private lemma homeomorphUnitSphereProd_symm_val {d : ℕ}
    (u : Metric.sphere (0 : Space d) 1) (r : Ioi (0 : ℝ)) :
    ((homeomorphUnitSphereProd (Space d)).symm (u, r) : Space d) = (r : ℝ) • (u : Space d) :=
  rfl

private lemma polar_lintegral_eq_measurable {d : ℕ} (hd : 3 ≤ d)
    (F : Space d → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ x : Space d, F x =
      ∫⁻ u : Metric.sphere (0 : Space d) 1,
        (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (d - 1)) * F (r • (u : Space d)))
        ∂(volume : Measure (Space d)).toSphere := by
  haveI : Nontrivial (Space d) := nontrivial_space hd
  set σ : Measure (Metric.sphere (0 : Space d) 1) := (volume : Measure (Space d)).toSphere
  have hdim : Module.finrank ℝ (Space d) = d := finrank_euclideanSpace_fin
  have hmp := (volume : Measure (Space d)).measurePreserving_homeomorphUnitSphereProd
  have h0 : ∫⁻ x : Space d, F x =
      ∫⁻ x : ({(0 : Space d)}ᶜ : Set (Space d)), F x.val ∂(volume.comap Subtype.val) := by
    rw [lintegral_subtype_comap (measurableSet_singleton (0 : Space d)).compl F,
        restrict_compl_singleton]
  have h1 : ∫⁻ x : ({(0 : Space d)}ᶜ : Set (Space d)), F x.val ∂(volume.comap Subtype.val) =
      ∫⁻ p : Metric.sphere (0 : Space d) 1 × Ioi (0 : ℝ), F ((p.2 : ℝ) • (p.1 : Space d))
        ∂(σ.prod (Measure.volumeIoiPow (Module.finrank ℝ (Space d) - 1))) := by
    have hcomp := hmp.lintegral_comp_emb (Homeomorph.measurableEmbedding _)
      (fun p : Metric.sphere (0 : Space d) 1 × Ioi (0 : ℝ) => F ((p.2 : ℝ) • (p.1 : Space d)))
    rw [← hcomp]
    refine lintegral_congr fun x => ?_
    have hrt : ((homeomorphUnitSphereProd (Space d) x).2 : ℝ) •
        ((homeomorphUnitSphereProd (Space d) x).1 : Space d) = x.val :=
      congr_arg Subtype.val ((homeomorphUnitSphereProd (Space d)).symm_apply_apply x)
    exact congr_arg F hrt.symm
  rw [h0, h1, hdim]
  have hF_comp : Measurable
      (fun p : Metric.sphere (0 : Space d) 1 × Ioi (0 : ℝ) => F ((p.2 : ℝ) • (p.1 : Space d))) :=
    hF.comp ((continuous_subtypeVal.comp continuous_snd).smul
      (continuous_subtypeVal.comp continuous_fst)).measurable
  rw [lintegral_prod _ hF_comp.aemeasurable]
  refine lintegral_congr fun u => ?_
  unfold Measure.volumeIoiPow
  have hdens_meas : Measurable (fun r : Ioi (0 : ℝ) => ENNReal.ofReal ((r : ℝ) ^ (d - 1))) :=
    ENNReal.measurable_ofReal.comp (measurable_subtype_coe.pow_const _)
  have hF_r : Measurable (fun r : Ioi (0 : ℝ) => F ((r : ℝ) • (u : Space d))) :=
    hF.comp (continuous_subtypeVal.smul continuous_const).measurable
  rw [lintegral_withDensity_eq_lintegral_mul _ hdens_meas hF_r]
  simp only [Pi.mul_apply]
  rw [lintegral_subtype_comap measurableSet_Ioi
    (fun r : ℝ => ENNReal.ofReal (r ^ (d - 1)) * F (r • (u : Space d)))]

private lemma polar_lintegral_eq {d : ℕ} (hd : 3 ≤ d)
    (F : Space d → ℝ≥0∞) (hF : AEMeasurable F volume) :
    ∫⁻ x : Space d, F x =
      ∫⁻ u : Metric.sphere (0 : Space d) 1,
        (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (d - 1)) * F (r • (u : Space d)))
        ∂(volume : Measure (Space d)).toSphere := by
  let F' := hF.mk F
  have hF'_m : Measurable F' := hF.measurable_mk
  have hF_ae : F =ᵐ[volume] F' := hF.ae_eq_mk
  rw [lintegral_congr_ae hF_ae, polar_lintegral_eq_measurable hd F' hF'_m]
  -- Show for a.e. u ∂σ and a.e. r ∈ Ioi 0, F (r • u) = F' (r • u)
  set N : Set (Space d) := toMeasurable volume {x : Space d | F x ≠ F' x}
  have hN_meas : MeasurableSet N := measurableSet_toMeasurable _ _
  have hN_null : volume N = 0 := by
    rw [measure_toMeasurable]; exact ae_iff.mp hF_ae
  have hN_sub : {x : Space d | F x ≠ F' x} ⊆ N := subset_toMeasurable _ _
  have h0 : ∫⁻ x : Space d, N.indicator (fun _ => (1 : ℝ≥0∞)) x = 0 := by
    rw [lintegral_indicator hN_meas, setLIntegral_one, hN_null]
  rw [polar_lintegral_eq_measurable hd _ (measurable_const.indicator hN_meas)] at h0
  have hm_u : Measurable (fun u : Metric.sphere (0 : Space d) 1 =>
      ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (d - 1)) *
        N.indicator (fun _ => (1 : ℝ≥0∞)) (r • (u : Space d))) := by
    have hm_prod : Measurable (fun p : Metric.sphere (0 : Space d) 1 × ℝ =>
        ENNReal.ofReal (p.2 ^ (d - 1)) *
          N.indicator (fun _ => (1 : ℝ≥0∞)) (p.2 • (p.1 : Space d))) :=
      (ENNReal.measurable_ofReal.comp (measurable_snd.pow_const _)).mul
        ((measurable_const.indicator hN_meas).comp
          (continuous_snd.smul (continuous_subtypeVal.comp continuous_fst)).measurable)
    exact Measurable.lintegral_prod_right' hm_prod
  have hae_u := (lintegral_eq_zero_iff hm_u).mp h0
  refine lintegral_congr_ae ?_
  filter_upwards [hae_u] with u hu
  have hm_r : Measurable (fun r : ℝ => ENNReal.ofReal (r ^ (d - 1)) *
      N.indicator (fun _ => (1 : ℝ≥0∞)) (r • (u : Space d))) :=
    (ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)).mul
      ((measurable_const.indicator hN_meas).comp (continuous_id.smul continuous_const).measurable)
  have hae_r : ∀ᵐ r : ℝ ∂(volume.restrict (Ioi (0 : ℝ))),
      ENNReal.ofReal (r ^ (d - 1)) * N.indicator (fun _ => (1 : ℝ≥0∞)) (r • (u : Space d)) = 0 :=
    (lintegral_eq_zero_iff hm_r).mp hu
  refine lintegral_congr_ae ?_
  show ∀ᵐ r : ℝ ∂(volume.restrict (Ioi (0 : ℝ))),
      ENNReal.ofReal (r ^ (d - 1)) * F' (r • (u : Space d)) =
        ENNReal.ofReal (r ^ (d - 1)) * F (r • (u : Space d))
  rw [ae_restrict_iff' measurableSet_Ioi] at hae_r ⊢
  filter_upwards [hae_r] with r hr hr_pos
  have hr0 : 0 < r := hr_pos
  have hpow_ne : ENNReal.ofReal (r ^ (d - 1)) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (pow_pos hr0 _)).ne'
  have hind0 : N.indicator (fun _ => (1 : ℝ≥0∞)) (r • (u : Space d)) = 0 :=
    (mul_eq_zero.mp (hr hr_pos)).resolve_left hpow_ne
  have hnotN : r • (u : Space d) ∉ N := by
    intro hmem; rw [Set.indicator_of_mem hmem] at hind0; exact one_ne_zero hind0
  have heq : F (r • (u : Space d)) = F' (r • (u : Space d)) := by
    by_contra hne; exact hnotN (hN_sub hne)
  rw [heq]

private lemma polar_aestronglyMeasurable_of_sphere {d : ℕ} (hd : 3 ≤ d) (R : ℝ)
    {g_in : Metric.sphere (0 : Space d) 1 × ℝ → ℂ}
    (hgin_meas : AEStronglyMeasurable g_in ((volume : Measure (Space d)).toSphere.prod volume)) :
    AEStronglyMeasurable
      (fun x : Space d => if hx : x = 0 then 0 else g_in (unitDir x hx, ‖x‖ - R)) volume := by
  haveI : Nontrivial (Space d) := nontrivial_space hd
  set σ : Measure (Metric.sphere (0 : Space d) 1) := (volume : Measure (Space d)).toSphere
  set μ : Measure (Metric.sphere (0 : Space d) 1 × ℝ) := σ.prod volume
  let g' := hgin_meas.mk g_in
  have hg'_sm : StronglyMeasurable g' := hgin_meas.stronglyMeasurable_mk
  have hg'_ae : g_in =ᵐ[μ] g' := hgin_meas.ae_eq_mk
  let f : Space d → ℂ := fun x => if hx : x = 0 then 0 else g_in (unitDir x hx, ‖x‖ - R)
  let f' : Space d → ℂ := fun x => if hx : x = 0 then 0 else g' (unitDir x hx, ‖x‖ - R)
  let u0 : Metric.sphere (0 : Space d) 1 :=
    ⟨(WithLp.equiv 2 (Fin d → ℝ)).symm (fun i => if i.val = 0 then 1 else 0), by
      rw [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq]
      rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin d)]
      · simp
      · intro i _ hi
        have hne : i.val ≠ 0 := fun h => hi (Fin.ext h)
        simp [hne]
      · intro h; exact False.elim (h (Finset.mem_univ _))⟩
  let map_all : Space d → Metric.sphere (0 : Space d) 1 × ℝ :=
    fun x => (if hx : x = 0 then u0 else unitDir x hx, ‖x‖ - R)
  have hmap_meas : Measurable map_all := by
    refine Measurable.prodMk ?_ (continuous_norm.sub continuous_const).measurable
    have hval : Measurable (fun x : Space d =>
        ((if hx : x = 0 then u0 else unitDir x hx : Metric.sphere (0 : Space d) 1) : Space d)) := by
      have heq : (fun x : Space d =>
          ((if hx : x = 0 then u0 else unitDir x hx : Metric.sphere (0 : Space d) 1) : Space d)) =
          fun x => if x = 0 then (u0 : Space d) else ‖x‖⁻¹ • x := by
        funext x; split_ifs <;> rfl
      rw [heq]
      exact Measurable.ite (measurableSet_singleton 0) measurable_const
        ((continuous_norm.measurable.inv).smul measurable_id)
    exact hval.subtype_mk
  have hf'_sm : StronglyMeasurable f' := by
    have hf'_eq : f' = fun x => if x = 0 then 0 else g' (map_all x) := by
      funext x; dsimp only [f', map_all]; split_ifs <;> rfl
    rw [hf'_eq]
    exact StronglyMeasurable.ite (measurableSet_singleton 0) stronglyMeasurable_const
      (hg'_sm.comp_measurable hmap_meas)
  -- Show f =ᵐ[volume] f' using polar_lintegral_eq_measurable on the measurable null set containing {g_in ≠ g'}
  set N : Set (Metric.sphere (0 : Space d) 1 × ℝ) := toMeasurable μ {z | g_in z ≠ g' z}
  have hN_meas : MeasurableSet N := measurableSet_toMeasurable _ _
  have hN_null : μ N = 0 := by rw [measure_toMeasurable]; exact ae_iff.mp hg'_ae
  have hN_sub : {z | g_in z ≠ g' z} ⊆ N := subset_toMeasurable _ _
  let bad : Set (Space d) := {x : Space d | ∃ hx : x ≠ 0, (unitDir x hx, ‖x‖ - R) ∈ N}
  have hbad_meas : MeasurableSet bad := by
    have hbad_eq : bad = ({(0 : Space d)}ᶜ : Set (Space d)) ∩ map_all ⁻¹' N := by
      ext x
      simp only [bad, mem_inter_iff, mem_compl_iff, mem_singleton_iff, Set.mem_preimage, mem_setOf_eq]
      constructor
      · rintro ⟨hx, hmem⟩; refine ⟨hx, ?_⟩; dsimp only [map_all]; rwa [dif_neg hx]
      · rintro ⟨hx, hmem⟩; refine ⟨hx, ?_⟩; dsimp only [map_all] at hmem; rwa [dif_neg hx] at hmem
    rw [hbad_eq]
    exact (measurableSet_singleton 0).compl.inter (hmap_meas hN_meas)
  have hbad_null : volume bad = 0 := by
    have h0 : ∫⁻ x : Space d, bad.indicator (fun _ => (1 : ℝ≥0∞)) x = volume bad := by
      rw [lintegral_indicator hbad_meas, setLIntegral_one]
    rw [← h0, polar_lintegral_eq_measurable hd _ (measurable_const.indicator hbad_meas)]
    have hN0 : ∫⁻ z, N.indicator (fun _ => (1 : ℝ≥0∞)) z ∂μ = 0 := by
      rw [lintegral_indicator hN_meas, setLIntegral_one, hN_null]
    rw [lintegral_prod _ (measurable_const.indicator hN_meas).aemeasurable] at hN0
    have hae_u := (lintegral_eq_zero_iff (Measurable.lintegral_prod_right' (measurable_const.indicator hN_meas))).mp hN0
    refine lintegral_eq_zero_iff' ?_ |>.mpr ?_
    · have hm : Measurable (fun p : Metric.sphere (0 : Space d) 1 × ℝ =>
          ENNReal.ofReal (p.2 ^ (d - 1)) * bad.indicator (fun _ => (1 : ℝ≥0∞)) (p.2 • (p.1 : Space d))) :=
        (ENNReal.measurable_ofReal.comp (measurable_snd.pow_const _)).mul
          ((measurable_const.indicator hbad_meas).comp
            (continuous_snd.smul (continuous_subtypeVal.comp continuous_fst)).measurable)
      exact (Measurable.lintegral_prod_right' hm).aemeasurable
    · filter_upwards [hae_u] with u hu
      have hu_norm : ‖(u : Space d)‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using u.2
      have hae_s : ∀ᵐ s : ℝ ∂volume, (u, s) ∉ N := by
        have h : ∀ᵐ s : ℝ ∂volume, N.indicator (fun _ => (1 : ℝ≥0∞)) (u, s) = 0 :=
          (lintegral_eq_zero_iff ((measurable_const.indicator hN_meas).comp
            (measurable_const.prodMk measurable_id))).mp hu
        filter_upwards [h] with s hs
        intro hmem; rw [Set.indicator_of_mem hmem] at hs; exact one_ne_zero hs
      have hae_r : ∀ᵐ r : ℝ ∂volume, (u, r - R) ∉ N := by
        have hmp_sub := measurePreserving_sub_right (volume : Measure ℝ) R
        exact hmp_sub.quasiMeasurePreserving.ae hae_s
      refine lintegral_eq_zero_iff' ?_ |>.mpr ?_
      · exact ((ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)).mul
          ((measurable_const.indicator hbad_meas).comp
            (continuous_id.smul continuous_const).measurable)).aemeasurable
      · change ∀ᵐ r : ℝ ∂(volume.restrict (Ioi (0 : ℝ))),
            ENNReal.ofReal (r ^ (d - 1)) * bad.indicator (fun _ => (1 : ℝ≥0∞)) (r • (u : Space d)) = 0
        rw [ae_restrict_iff' measurableSet_Ioi]
        filter_upwards [hae_r] with r hr hr_pos
        have hr0 : 0 < r := hr_pos
        have hne : r • (u : Space d) ≠ 0 := by
          intro h0; have : ‖r • (u : Space d)‖ = 0 := by rw [h0, norm_zero]
          rw [norm_smul, Real.norm_of_nonneg hr0.le, hu_norm, mul_one] at this; linarith
        have hnorm_ru : ‖r • (u : Space d)‖ = r := by
          rw [norm_smul, Real.norm_of_nonneg hr0.le, hu_norm, mul_one]
        have hunit : unitDir (r • (u : Space d)) hne = u := by
          ext; simp only [unitDir, hnorm_ru, smul_smul, inv_mul_cancel₀ hr0.ne', one_smul]
        have hnotbad : r • (u : Space d) ∉ bad := by
          rintro ⟨_, hmem⟩; rw [hunit, hnorm_ru] at hmem; exact hr hmem
        simp [Set.indicator_of_notMem hnotbad]
  have hf_ae : f =ᵐ[volume] f' := by
    have hnotbad : ∀ᵐ x : Space d ∂volume, x ∉ bad := ae_iff.mpr (by simpa using hbad_null)
    filter_upwards [hnotbad] with x hx
    dsimp only [f, f']
    split_ifs with hx0
    · rfl
    · by_contra hne
      exact hx ⟨hx0, hN_sub hne⟩
  exact ⟨f', hf'_sm, hf_ae⟩

private lemma polar_integral_eq {d : ℕ} (hd : 3 ≤ d)
    (F : Space d → ℂ) (hF : Integrable F volume) :
    ∫ x : Space d, F x =
      ∫ u : Metric.sphere (0 : Space d) 1,
        (∫ r in Ioi (0 : ℝ), ((r ^ (d - 1) : ℝ) : ℂ) * F (r • (u : Space d)))
        ∂(volume : Measure (Space d)).toSphere := by
  haveI : Nontrivial (Space d) := nontrivial_space hd
  set σ : Measure (Metric.sphere (0 : Space d) 1) := (volume : Measure (Space d)).toSphere
  have hdim : Module.finrank ℝ (Space d) = d := finrank_euclideanSpace_fin
  have hmp := (volume : Measure (Space d)).measurePreserving_homeomorphUnitSphereProd
  have h0 : ∫ x : Space d, F x =
      ∫ x : ({(0 : Space d)}ᶜ : Set (Space d)), F x.val ∂(volume.comap Subtype.val) := by
    rw [integral_subtype_comap (measurableSet_singleton (0 : Space d)).compl F,
        restrict_compl_singleton]
  have h1 : ∫ x : ({(0 : Space d)}ᶜ : Set (Space d)), F x.val ∂(volume.comap Subtype.val) =
      ∫ p : Metric.sphere (0 : Space d) 1 × Ioi (0 : ℝ), F ((p.2 : ℝ) • (p.1 : Space d))
        ∂(σ.prod (Measure.volumeIoiPow (d - 1))) := by
    have hcomp := hmp.integral_comp (Homeomorph.measurableEmbedding _)
      (fun p : Metric.sphere (0 : Space d) 1 × Ioi (0 : ℝ) => F ((p.2 : ℝ) • (p.1 : Space d)))
    rw [hdim] at hcomp
    rw [← hcomp]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    have hrt : ((homeomorphUnitSphereProd (Space d) x).2 : ℝ) •
        ((homeomorphUnitSphereProd (Space d) x).1 : Space d) = x.val :=
      congr_arg Subtype.val ((homeomorphUnitSphereProd (Space d)).symm_apply_apply x)
    exact congr_arg F hrt.symm
  have hF_prod_int : Integrable
      (fun p : Metric.sphere (0 : Space d) 1 × Ioi (0 : ℝ) => F ((p.2 : ℝ) • (p.1 : Space d)))
      (σ.prod (Measure.volumeIoiPow (d - 1))) := by
    have hcomap_int : Integrable (fun x : ({(0 : Space d)}ᶜ : Set (Space d)) => F x.val)
        (volume.comap Subtype.val) := by
      change Integrable (F ∘ Subtype.val) (volume.comap Subtype.val)
      rw [← integrableOn_iff_comap_subtypeVal (measurableSet_singleton (0 : Space d)).compl]
      exact hF.integrableOn
    have := (hmp.integrable_comp_emb (Homeomorph.measurableEmbedding _)
      (g := fun p : Metric.sphere (0 : Space d) 1 × Ioi (0 : ℝ) => F ((p.2 : ℝ) • (p.1 : Space d)))).mp
    rw [hdim] at this
    refine this ?_
    refine hcomap_int.congr (Eventually.of_forall fun x => ?_)
    have hrt : ((homeomorphUnitSphereProd (Space d) x).2 : ℝ) •
        ((homeomorphUnitSphereProd (Space d) x).1 : Space d) = x.val :=
      congr_arg Subtype.val ((homeomorphUnitSphereProd (Space d)).symm_apply_apply x)
    exact congr_arg F hrt.symm
  rw [h0, h1, integral_prod _ hF_prod_int]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  dsimp only
  simp only [Measure.volumeIoiPow, ENNReal.ofReal]
  rw [integral_withDensity_eq_integral_smul (measurable_subtype_coe.pow_const _).real_toNNReal,
      integral_subtype_comap measurableSet_Ioi
        (fun r : ℝ => Real.toNNReal (r ^ (d - 1)) • F (r • (u : Space d)))]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  have hr0 : 0 < r := hr
  rw [NNReal.smul_def, Real.coe_toNNReal _ (pow_nonneg hr0.le _), Complex.real_smul]

private lemma waveKernel_norm_le {d : ℕ} {η : Space d → ℂ}
    (hη_int : Integrable η volume) (T : ℝ) (z : Space d) :
    ‖waveKernel d η T z‖ ≤ ∫ ξ : Space d, ‖η ξ‖ := by
  unfold waveKernel invFourierTransform
  calc ‖∫ ξ : Space d, (ePhase (T * ‖ξ‖) * η ξ) * ePhase (inner ℝ z ξ)‖
      ≤ ∫ ξ : Space d, ‖(ePhase (T * ‖ξ‖) * η ξ) * ePhase (inner ℝ z ξ)‖ :=
        norm_integral_le_integral_norm _
    _ = ∫ ξ : Space d, ‖η ξ‖ := by
        refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
        dsimp only
        rw [norm_mul, norm_mul, norm_ePhase, norm_ePhase, one_mul, mul_one]

private lemma continuous_waveKernel {d : ℕ} {η : Space d → ℂ}
    (hη_cont : Continuous η) (hη_int : Integrable η volume) :
    Continuous (fun p : ℝ × Space d => waveKernel d η p.1 p.2) := by
  unfold waveKernel invFourierTransform
  refine continuous_of_dominated (bound := fun ξ : Space d => ‖η ξ‖) ?_ ?_ hη_int.norm ?_
  · intro p
    exact (((continuous_ePhase.comp (continuous_const.mul continuous_norm)).mul hη_cont).mul
      (continuous_ePhase.comp (continuous_const.inner continuous_id))).aestronglyMeasurable
  · intro p
    exact Eventually.of_forall fun ξ => by
      rw [norm_mul, norm_mul, norm_ePhase, norm_ePhase, one_mul, mul_one]
  · refine Eventually.of_forall fun ξ => ?_
    exact (((continuous_ePhase.comp (continuous_fst.mul continuous_const)).mul continuous_const).mul
      (continuous_ePhase.comp (continuous_snd.inner continuous_const)))

private lemma waveConvOp_eq_halfWave_freqProj {d : ℕ} {η : Space d → ℂ}
    (hη_cd : ContDiff ℝ (∞ : WithTop ℕ∞) η) (hη_cs : HasCompactSupport η)
    (g : SchwartzMap (Space d) ℂ) (P : Param d) :
    waveConvOp d η (fun x => g x) P = halfWave P.2 (freqProj η (fun x => g x)) P.1 := by
  let η_sch : 𝓢(Space d, ℂ) := hη_cs.toSchwartzMap hη_cd
  let prod_fun : Space d → ℂ := fun ξ => η ξ * (𝓕 g : 𝓢(Space d, ℂ)) ξ
  have hprod_cd : ContDiff ℝ (∞ : WithTop ℕ∞) prod_fun :=
    hη_cd.mul ((𝓕 g : 𝓢(Space d, ℂ)).smooth ⊤)
  have hprod_cs : HasCompactSupport prod_fun :=
    hη_cs.mul_right
  let h_sch : 𝓢(Space d, ℂ) := hprod_cs.toSchwartzMap hprod_cd
  have hfreq_eq : freqProj η (fun x => g x) = fun x => (𝓕⁻ h_sch : 𝓢(Space d, ℂ)) x := by
    funext x
    unfold freqProj
    rw [SchwartzMap.fourierInv_coe, fourierInv_space_eq_le]
    congr 1; funext ξ
    rw [← fourier_space_eq_le, ← SchwartzMap.fourier_coe]
    rfl
  have hft_freq : ∀ ξ : Space d,
      fourierTransform (freqProj η (fun x => g x)) ξ = η ξ * fourierTransform (fun x => g x) ξ := by
    intro ξ
    rw [hfreq_eq, ← fourier_space_eq_le, ← SchwartzMap.fourier_coe]
    change (𝓕 (𝓕⁻ h_sch)) ξ = _
    rw [fourier_fourierInv_eq]
    change η ξ * (𝓕 g : 𝓢(Space d, ℂ)) ξ = _
    rw [SchwartzMap.fourier_coe, fourier_space_eq_le]
  have hint_xξ : Integrable (fun q : Space d × Space d =>
      ((ePhase (P.2 * ‖q.2‖) * η q.2) * ePhase (inner ℝ (P.1 - q.1) q.2)) * g q.1)
      (volume.prod volume) := by
    have hcont : Continuous (fun q : Space d × Space d =>
        ((ePhase (P.2 * ‖q.2‖) * η q.2) * ePhase (inner ℝ (P.1 - q.1) q.2)) * g q.1) :=
      (((continuous_ePhase.comp (continuous_const.mul (continuous_norm.comp continuous_snd))).mul
        (hη_cd.continuous.comp continuous_snd)).mul
        (continuous_ePhase.comp ((continuous_const.sub continuous_fst).inner continuous_snd))).mul
        (g.continuous.comp continuous_fst)
    have hdom : Integrable (fun q : Space d × Space d => ‖g q.1‖ * ‖η q.2‖) (volume.prod volume) :=
      (g.integrable (μ := volume)).norm.mul_prod (hη_cd.continuous.integrable_of_hasCompactSupport hη_cs).norm
    refine hdom.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun q => ?_)
    rw [norm_mul, norm_mul, norm_mul, norm_ePhase, norm_ePhase, one_mul, mul_one, mul_comm]
  unfold waveConvOp waveKernel halfWave invFourierTransform
  calc ∫ x : Space d, (∫ ξ : Space d, (ePhase (P.2 * ‖ξ‖) * η ξ) * ePhase (inner ℝ (P.1 - x) ξ)) * g x
      = ∫ x : Space d, (∫ ξ : Space d,
          ((ePhase (P.2 * ‖ξ‖) * η ξ) * ePhase (inner ℝ (P.1 - x) ξ)) * g x) := by
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        exact (integral_mul_const _ _).symm
    _ = ∫ ξ : Space d, (∫ x : Space d,
          ((ePhase (P.2 * ‖ξ‖) * η ξ) * ePhase (inner ℝ (P.1 - x) ξ)) * g x) :=
        integral_integral_swap hint_xξ
    _ = ∫ ξ : Space d, (ePhase (P.2 * ‖ξ‖) * (η ξ * fourierTransform (fun x => g x) ξ)) *
          ePhase (inner ℝ P.1 ξ) := by
        refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
        have hrew : ∀ x : Space d,
            ((ePhase (P.2 * ‖ξ‖) * η ξ) * ePhase (inner ℝ (P.1 - x) ξ)) * g x =
            ((ePhase (P.2 * ‖ξ‖) * η ξ) * ePhase (inner ℝ P.1 ξ)) *
              (g x * ePhase (-inner ℝ x ξ)) := fun x => by
          rw [inner_sub_left, sub_eq_add_neg, ePhase_add]; ring
        simp_rw [hrew]
        rw [integral_const_mul]
        unfold fourierTransform
        ring
    _ = ∫ ξ : Space d, (ePhase (P.2 * ‖ξ‖) * fourierTransform (freqProj η (fun x => g x)) ξ) *
          ePhase (inner ℝ P.1 ξ) := by
        refine integral_congr_ae (Eventually.of_forall fun ξ => by dsimp only; rw [hft_freq ξ])

private lemma waveConvOp_LS_bound {d : ℕ} (hd : 3 ≤ d) (φ : SchwartzMap ℝ ℂ)
    (hη_cd : ContDiff ℝ (∞ : WithTop ℕ∞) (etaMultiplier d φ))
    (hη_cs : HasCompactSupport (etaMultiplier d φ))
    (C_scale : ℝ) (hCs : 100 ≤ C_scale)
    (C_LS : ℝ) (hCLS : 0 < C_LS)
    (hLS_est : ∀ (R : ℝ), 2 ≤ R →
      ∀ (σ : ℤ), (σ = 1 ∨ σ = -1) →
        ∀ (g : SchwartzMap (Space d) ℂ),
          eLpNorm
            (fun z : Space d × ℝ =>
              halfWave ((σ : ℝ) * z.2) (freqProj (etaMultiplier d φ) (fun x => g x)) z.1)
            (ENNReal.ofReal (qCrit d))
            (volume.prod (volume.restrict (Icc R (2 * R)))) ≤
          ENNReal.ofReal (C_LS * R ^ (1 / qCrit d) * lLog R ^ (2 / qCrit d)) *
            eLpNorm (fun x => g x) (ENNReal.ofReal (qCrit d)) volume) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (Z : ℝ) (g : Metric.sphere (0 : Space d) 1 × ℝ → ℂ),
        2 ≤ Z →
        AEStronglyMeasurable g ((volume : Measure (Space d)).toSphere.prod volume) →
        eLpNorm g (ENNReal.ofReal (qCrit d))
          ((volume : Measure (Space d)).toSphere.prod volume) ≠ ⊤ →
        let R := (C_scale * Z) ^ (4 * d + 10)
        let g_in := Set.indicator {z : Metric.sphere (0 : Space d) 1 × ℝ | |z.2| ≤ 5 * Z} g
        let f : Space d → ℂ := fun x => if hx : x = 0 then 0 else g_in (unitDir x hx, ‖x‖ - R)
        let mainTerm : Param d → ℂ := fun P =>
          (((R ^ (-sDecay d) : ℝ) : ℂ)) * waveConvOp d (etaMultiplier d φ) f (P.1, R + P.2)
        AEStronglyMeasurable mainTerm ((volume.prod volume).restrict (paramBall 0 Z)) ∧
        eLpNorm mainTerm (ENNReal.ofReal (qCrit d))
            ((volume.prod volume).restrict (paramBall 0 Z)) ≤
          ENNReal.ofReal (C * lLog Z ^ (2 / qCrit d)) *
            eLpNorm g (ENNReal.ofReal (qCrit d))
              ((volume : Measure (Space d)).toSphere.prod volume) := by
  haveI : Nontrivial (Space d) := nontrivial_space hd
  set σ : Measure (Metric.sphere (0 : Space d) 1) := (volume : Measure (Space d)).toSphere
  set μ : Measure (Metric.sphere (0 : Space d) 1 × ℝ) := σ.prod volume
  set η : Space d → ℂ := etaMultiplier d φ
  have hη_int : Integrable η volume := hη_cd.continuous.integrable_of_hasCompactSupport hη_cs
  set M_η : ℝ := ∫ ξ : Space d, ‖η ξ‖
  have hMη_nn : 0 ≤ M_η := integral_nonneg fun _ => norm_nonneg _
  have hp0 : 0 < pCrit d := pCrit_pos hd
  have hq0 : 0 < qCrit d := qCrit_pos hd
  have hq1 : 1 < qCrit d := one_lt_qCrit hd
  have hq_ne0 : ENNReal.ofReal (qCrit d) ≠ 0 := (ENNReal.ofReal_pos.mpr hq0).ne'
  have hq_netop : ENNReal.ofReal (qCrit d) ≠ ⊤ := ENNReal.ofReal_ne_top
  have hq_ge1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (qCrit d) := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hq1.le
  set K_log : ℝ := ((4 * d + 10 : ℕ) : ℝ) * (1 + Real.log (2 * C_scale))
  have hKlog_pos : 0 < K_log := by
    have hlog_nn : 0 ≤ Real.log (2 * C_scale) := Real.log_nonneg (by linarith)
    positivity
  set C_tot : ℝ := 2 * C_LS * (2 : ℝ) ^ (((d : ℝ) - 1) / qCrit d) * K_log ^ (2 / qCrit d) + 1
  refine ⟨C_tot, by positivity, fun Z g hZ hg_meas hg_fin => ?_⟩
  set R : ℝ := (C_scale * Z) ^ (4 * d + 10)
  have hCZ : 200 ≤ C_scale * Z := by nlinarith
  have hR_ge_CZ : C_scale * Z ≤ R := by
    dsimp only [R]
    calc C_scale * Z = (C_scale * Z) ^ 1 := (pow_one _).symm
      _ ≤ (C_scale * Z) ^ (4 * d + 10) := pow_le_pow_right₀ (by linarith) (by omega)
  have hR_ge : 100 * Z ≤ R := by nlinarith
  have hR_ge4 : 4 ≤ R := by linarith
  have hR_pos : 0 < R := by linarith
  set S_in : Set (Metric.sphere (0 : Space d) 1 × ℝ) := {z | |z.2| ≤ 5 * Z}
  have hSin_meas : MeasurableSet S_in :=
    (isClosed_le (continuous_abs.comp continuous_snd) continuous_const).measurableSet
  set g_in := S_in.indicator g
  have hgin_meas : AEStronglyMeasurable g_in μ := hg_meas.indicator hSin_meas
  set f : Space d → ℂ := fun x => if hx : x = 0 then 0 else g_in (unitDir x hx, ‖x‖ - R)
  set mainTerm : Param d → ℂ := fun P =>
    (((R ^ (-sDecay d) : ℝ) : ℂ)) * waveConvOp d η f (P.1, R + P.2)
  -- Step 1: f is AEStronglyMeasurable, supported in closedBall 0 (R + 5*Z), and ‖f‖_{q_c} ≤ (2R)^{(d-1)/q_c} ‖g‖_{q_c}
  have hf_meas : AEStronglyMeasurable f volume :=
    polar_aestronglyMeasurable_of_sphere hd R hgin_meas
  have hf_Lp : eLpNorm f (ENNReal.ofReal (qCrit d)) volume ≤
      ENNReal.ofReal ((2 * R) ^ (((d : ℝ) - 1) / qCrit d)) *
        eLpNorm g (ENNReal.ofReal (qCrit d)) μ := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq_ne0 hq_netop hf_meas,
        eLpNorm_eq_lintegral_rpow_eNorm_toReal hq_ne0 hq_netop hg_meas,
        ENNReal.toReal_ofReal hq0.le]
    have hlint : ∫⁻ x : Space d, ‖f x‖ₑ ^ qCrit d ≤
        ENNReal.ofReal ((2 * R) ^ (d - 1)) * ∫⁻ z, ‖g z‖ₑ ^ qCrit d ∂μ := by
      rw [polar_lintegral_eq hd _ (hf_meas.eNorm.pow_const _)]
      have hinner : ∀ u : Metric.sphere (0 : Space d) 1,
          (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (d - 1)) * ‖f (r • (u : Space d))‖ₑ ^ qCrit d) ≤
            ENNReal.ofReal ((2 * R) ^ (d - 1)) * (∫⁻ s : ℝ, ‖g (u, s)‖ₑ ^ qCrit d) := by
        intro u
        have hu : ‖(u : Space d)‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using u.2
        have hpt : ∀ r ∈ Ioi (0 : ℝ),
            ENNReal.ofReal (r ^ (d - 1)) * ‖f (r • (u : Space d))‖ₑ ^ qCrit d ≤
              ENNReal.ofReal ((2 * R) ^ (d - 1)) * ‖g (u, r - R)‖ₑ ^ qCrit d := by
          intro r hr
          have hr0 : 0 < r := hr
          have hne : r • (u : Space d) ≠ 0 := by
            intro h0
            have : ‖r • (u : Space d)‖ = 0 := by rw [h0, norm_zero]
            rw [norm_smul, Real.norm_of_nonneg hr0.le, hu, mul_one] at this
            linarith
          have hnorm_ru : ‖r • (u : Space d)‖ = r := by
            rw [norm_smul, Real.norm_of_nonneg hr0.le, hu, mul_one]
          have hunit : unitDir (r • (u : Space d)) hne = u := by
            ext
            simp only [unitDir, hnorm_ru, smul_smul, inv_mul_cancel₀ hr0.ne', one_smul]
          have hfval : f (r • (u : Space d)) = g_in (u, r - R) := by
            dsimp only [f]; rw [dif_neg hne, hunit, hnorm_ru]
          rw [hfval]
          by_cases hin : |r - R| ≤ 5 * Z
          · have hgin_eq : g_in (u, r - R) = g (u, r - R) := Set.indicator_of_mem hin g
            rw [hgin_eq]
            refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
            have hr_le : r ≤ 2 * R := by linarith [(abs_le.mp hin).2]
            exact pow_le_pow_left₀ hr0.le hr_le (d - 1)
          · have hgin_eq : g_in (u, r - R) = 0 := Set.indicator_of_notMem hin g
            rw [hgin_eq, eNorm_zero, ENNReal.zero_rpow_of_pos hq0, mul_zero]
            exact zero_le
        calc ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (d - 1)) * ‖f (r • (u : Space d))‖ₑ ^ qCrit d
            ≤ ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal ((2 * R) ^ (d - 1)) * ‖g (u, r - R)‖ₑ ^ qCrit d :=
              setLIntegral_mono_ae' measurableSet_Ioi (Eventually.of_forall hpt)
          _ ≤ ∫⁻ r : ℝ, ENNReal.ofReal ((2 * R) ^ (d - 1)) * ‖g (u, r - R)‖ₑ ^ qCrit d :=
              setLIntegral_le_lintegral _ _
          _ = ENNReal.ofReal ((2 * R) ^ (d - 1)) * ∫⁻ r : ℝ, ‖g (u, r - R)‖ₑ ^ qCrit d := by
              -- use lintegral_const_mul' with finiteness of ENNReal.ofReal
              exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
          _ = ENNReal.ofReal ((2 * R) ^ (d - 1)) * ∫⁻ s : ℝ, ‖g (u, s)‖ₑ ^ qCrit d := by
              congr 1; exact lintegral_sub_right_eq_self (fun s : ℝ => ‖g (u, s)‖ₑ ^ qCrit d) R
      calc ∫⁻ u, (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (d - 1)) * ‖f (r • (u : Space d))‖ₑ ^ qCrit d) ∂σ
          ≤ ∫⁻ u, (ENNReal.ofReal ((2 * R) ^ (d - 1)) * (∫⁻ s : ℝ, ‖g (u, s)‖ₑ ^ qCrit d)) ∂σ :=
            lintegral_mono hinner
        _ = ENNReal.ofReal ((2 * R) ^ (d - 1)) * ∫⁻ u, (∫⁻ s : ℝ, ‖g (u, s)‖ₑ ^ qCrit d) ∂σ :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ = ENNReal.ofReal ((2 * R) ^ (d - 1)) * ∫⁻ z, ‖g z‖ₑ ^ qCrit d ∂μ := by
            rw [← lintegral_prod _ (hg_meas.eNorm.pow_const _)]
    calc (∫⁻ x : Space d, ‖f x‖ₑ ^ qCrit d) ^ (1 / qCrit d)
        ≤ (ENNReal.ofReal ((2 * R) ^ (d - 1)) * ∫⁻ z, ‖g z‖ₑ ^ qCrit d ∂μ) ^ (1 / qCrit d) :=
          ENNReal.rpow_le_rpow hlint (by positivity)
      _ = ENNReal.ofReal ((2 * R) ^ (((d : ℝ) - 1) / qCrit d)) *
            (∫⁻ z, ‖g z‖ₑ ^ qCrit d ∂μ) ^ (1 / qCrit d) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
              ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
              ← Real.rpow_natCast (2 * R) (d - 1), ← Real.rpow_mul (by positivity)]
          congr 2
          rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]; ring
  have hf_fin : eLpNorm f (ENNReal.ofReal (qCrit d)) volume ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hg_fin) hf_Lp
  have hf_memLp : MemLp f (ENNReal.ofReal (qCrit d)) volume :=
    (memLp_iff_eLpNorm_of_ne_zero hq_ne0).mpr (lt_top_iff_ne_top.mpr hf_fin)
  have hf_supp : ∀ x : Space d, R + 5 * Z < ‖x‖ → f x = 0 := by
    intro x hx
    dsimp only [f]
    split_ifs with h0
    · rfl
    · refine Set.indicator_of_notMem ?_ g
      change ¬(|‖x‖ - R| ≤ 5 * Z)
      rw [abs_of_pos (by linarith)]; linarith
  have hf_int : Integrable f volume := by
    refine ⟨hf_meas, ?_⟩
    set Kset : Set (Space d) := Metric.closedBall 0 (R + 5 * Z)
    have hK_lt : volume Kset < ⊤ := measure_closedBall_lt_top
    have hle : ∫⁻ x : Space d, ‖f x‖ₑ = ∫⁻ x in Kset, ‖f x‖ₑ := by
      symm
      rw [← lintegral_indicator measurableSet_closedBall]
      refine lintegral_congr fun x => ?_
      by_cases hx : x ∈ Kset
      · rw [Set.indicator_of_mem (by simpa [Kset] using hx)]
      · have hgt : R + 5 * Z < ‖x‖ := by
          simpa [Kset, Metric.mem_closedBall, dist_zero_right] using hx
        have hfx : f x = 0 := hf_supp x hgt
        rw [Set.indicator_of_notMem (by simpa [Kset] using hx), hfx, eNorm_zero]
    change (∫⁻ x : Space d, ‖f x‖ₑ) < ⊤
    rw [hle]
    have hpq : (qCrit d).HolderConjugate (pCrit d) := (pCrit_holderConjugate_qCrit hd).symm
    have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict Kset) hpq
      hf_meas.restrict.eNorm (g := fun _ => (1 : ℝ≥0∞)) measurable_const.aemeasurable
    have h1 : (∫⁻ x in Kset, ‖f x‖ₑ) ≤
        (∫⁻ x in Kset, ‖f x‖ₑ ^ qCrit d) ^ (1 / qCrit d) * (volume Kset) ^ (1 / pCrit d) := by
      simpa using hH
    have h2 : (∫⁻ x in Kset, ‖f x‖ₑ ^ qCrit d) ^ (1 / qCrit d) ≤
        eLpNorm f (ENNReal.ofReal (qCrit d)) volume := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq_ne0 hq_netop hf_meas,
          ENNReal.toReal_ofReal hq0.le]
      exact ENNReal.rpow_le_rpow (setLIntegral_le_lintegral _ _) (by positivity)
    exact lt_of_le_of_lt (h1.trans (mul_le_mul' h2 le_rfl))
      (ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr hf_fin)
        (ENNReal.rpow_lt_top_of_nonneg (by positivity) hK_lt.ne))
  -- Step 2: mainTerm is continuous (hence AEStronglyMeasurable)
  have hmain_cont : Continuous mainTerm := by
    refine continuous_const.mul ?_
    unfold waveConvOp
    refine continuous_of_dominated (bound := fun x : Space d => M_η * ‖f x‖) ?_ ?_
      (hf_int.norm.const_mul M_η) ?_
    · intro P
      have hkc : Continuous (fun x : Space d => waveKernel d η (R + P.2) (P.1 - x)) :=
        (continuous_waveKernel hη_cd.continuous hη_int).comp
          (continuous_const.prodMk (continuous_const.sub continuous_id))
      exact hkc.aestronglyMeasurable.mul hf_meas
    · intro P
      refine Eventually.of_forall fun x => ?_
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (waveKernel_norm_le hη_int _ _) (norm_nonneg _)
    · refine Eventually.of_forall fun x => ?_
      have hkc : Continuous (fun P : Param d => waveKernel d η (R + P.2) (P.1 - x)) :=
        (continuous_waveKernel hη_cd.continuous hη_int).comp
          ((continuous_const.add continuous_snd).prodMk (continuous_fst.sub continuous_const))
      exact hkc.mul continuous_const
  refine ⟨hmain_cont.aestronglyMeasurable, ?_⟩
  -- Step 3: Smooth approximation to apply hLS_est on [R/2, R] and [R, 2R]
  set ν_B : Measure (Param d) := (volume.prod volume).restrict (paramBall 0 Z)
  have hB_lt : (volume.prod volume) (paramBall (0 : Param d) Z) < ⊤ := by
    refine lt_of_le_of_lt (measure_mono (paramBall_subset_prod_closedBall_Icc (d := d) Z)) ?_
    rw [Measure.prod_prod]
    exact ENNReal.mul_lt_top measure_closedBall_lt_top (by simp [Real.volume_Icc])
  set K_cut : Set (Space d) := Metric.closedBall 0 (R + 5 * Z + 1)
  have hKcut_lt : volume K_cut < ⊤ := measure_closedBall_lt_top
  let χ_cut : ContDiffBump (0 : Space d) :=
    ⟨R + 5 * Z, R + 5 * Z + 1, by positivity, by linarith⟩
  -- Bound mainTerm for any Schwartz g_s via hLS_est on [R/2, R] and [R, 2R]
  have hLS_on_B : ∀ g_s : 𝓢(Space d, ℂ),
      eLpNorm (fun P : Param d => waveConvOp d η (fun x => g_s x) (P.1, R + P.2))
          (ENNReal.ofReal (qCrit d)) ν_B ≤
        ENNReal.ofReal (2 * C_LS * R ^ (1 / qCrit d) * lLog R ^ (2 / qCrit d)) *
          eLpNorm (fun x => g_s x) (ENNReal.ofReal (qCrit d)) volume := by
    intro g_s
    have hconv_eq : ∀ P : Param d,
        waveConvOp d η (fun x => g_s x) (P.1, R + P.2) =
          halfWave ((1 : ℤ) * (R + P.2)) (freqProj η (fun x => g_s x)) P.1 := fun P => by
      have := waveConvOp_eq_halfWave_freqProj hη_cd hη_cs g_s (P.1, R + P.2)
      simpa using this
    set S_R : Param d → Param d := fun P => (P.1, R + P.2)
    have hSR_mp_full : MeasurePreserving S_R (volume.prod volume) (volume.prod volume) :=
      (MeasurePreserving.id (volume : Measure (Space d))).prod (measurePreserving_add_left (volume : Measure ℝ) R)
    set B_lo : Set (Param d) := Set.univ ×ˢ Icc (R / 2) R
    set B_hi : Set (Param d) := Set.univ ×ˢ Icc R (2 * R)
    have hsub_img : S_R '' paramBall (0 : Param d) Z ⊆ B_lo ∪ B_hi := by
      rintro ⟨y, T⟩ ⟨P, hP, hEq⟩
      have hPnorm : euclidParamNorm P < Z := by simpa [paramBall] using hP
      have hP2 : |P.2| ≤ Z := le_trans (abs_snd_le_euclidParamNorm P) hPnorm.le
      have hT : T = R + P.2 := (Prod.ext_iff.mp hEq).2.symm
      rcases le_total P.2 0 with hle | hge
      · left; exact ⟨trivial, by linarith [(abs_le.mp hP2).1], by linarith⟩
      · right; exact ⟨trivial, by linarith, by linarith [(abs_le.mp hP2).2]⟩
    have hSR_pre : paramBall (0 : Param d) Z ⊆ S_R ⁻¹' (B_lo ∪ B_hi) :=
      fun P hP => hsub_img ⟨P, hP, rfl⟩
    have hmeas_F : AEStronglyMeasurable
        (fun z : Space d × ℝ => halfWave ((1 : ℤ) * z.2) (freqProj η (fun x => g_s x)) z.1)
        (volume.prod volume) := by
      have heq : (fun z : Space d × ℝ => halfWave ((1 : ℤ) * z.2) (freqProj η (fun x => g_s x)) z.1) =
          fun z => waveConvOp d η (fun x => g_s x) z := by
        funext z; symm; simpa using waveConvOp_eq_halfWave_freqProj hη_cd hη_cs g_s z
      rw [heq]
      have hcont_g : Continuous (fun z : Space d × ℝ => waveConvOp d η (fun x => g_s x) z) := by
        unfold waveConvOp
        refine continuous_of_dominated (bound := fun x : Space d => M_η * ‖g_s x‖) ?_ ?_
          ((g_s.integrable (μ := volume)).norm.const_mul M_η) ?_
        · intro z
          exact (((continuous_waveKernel hη_cd.continuous hη_int).comp
            (continuous_const.prodMk (continuous_const.sub continuous_id))).mul g_s.continuous).aestronglyMeasurable
        · intro z
          exact Eventually.of_forall fun x => by
            rw [norm_mul]; exact mul_le_mul_of_nonneg_right (waveKernel_norm_le hη_int _ _) (norm_nonneg _)
        · exact Eventually.of_forall fun x =>
            ((continuous_waveKernel hη_cd.continuous hη_int).comp
              (continuous_snd.prodMk (continuous_fst.sub continuous_const))).mul continuous_const
      exact hcont_g.aestronglyMeasurable
    have h1_est : eLpNorm (fun z : Space d × ℝ => halfWave ((1 : ℤ) * z.2) (freqProj η (fun x => g_s x)) z.1)
        (ENNReal.ofReal (qCrit d)) ((volume.prod volume).restrict B_lo) ≤
        ENNReal.ofReal (C_LS * R ^ (1 / qCrit d) * lLog R ^ (2 / qCrit d)) *
          eLpNorm (fun x => g_s x) (ENNReal.ofReal (qCrit d)) volume := by
      have hrest : (volume.prod volume).restrict B_lo =
          volume.prod (volume.restrict (Icc (R / 2) (2 * (R / 2)))) := by
        rw [show 2 * (R / 2) = R by ring]
        dsimp only [B_lo]
        rw [← Measure.prod_restrict, Measure.restrict_univ]
      rw [hrest]
      refine (hLS_est (R / 2) (by linarith) 1 (Or.inl rfl) g_s).trans ?_
      refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
      have hRhalf : (R / 2) ^ (1 / qCrit d) ≤ R ^ (1 / qCrit d) :=
        Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)
      have hlhalf : lLog (R / 2) ^ (2 / qCrit d) ≤ lLog R ^ (2 / qCrit d) :=
        Real.rpow_le_rpow (lLog_pos (by positivity)).le
          (lLog_mono (by positivity) (by linarith)) (by positivity)
      exact mul_le_mul (mul_le_mul_of_nonneg_left hRhalf hCLS.le) hlhalf
        (Real.rpow_nonneg (lLog_pos (by positivity)).le _) (by positivity)
    have h2_est : eLpNorm (fun z : Space d × ℝ => halfWave ((1 : ℤ) * z.2) (freqProj η (fun x => g_s x)) z.1)
        (ENNReal.ofReal (qCrit d)) ((volume.prod volume).restrict B_hi) ≤
        ENNReal.ofReal (C_LS * R ^ (1 / qCrit d) * lLog R ^ (2 / qCrit d)) *
          eLpNorm (fun x => g_s x) (ENNReal.ofReal (qCrit d)) volume := by
      have hrest : (volume.prod volume).restrict B_hi = volume.prod (volume.restrict (Icc R (2 * R))) := by
        dsimp only [B_hi]
        rw [← Measure.prod_restrict, Measure.restrict_univ]
      rw [hrest]
      exact hLS_est R (by linarith) 1 (Or.inl rfl) g_s
    have hcomp_B : eLpNorm (fun P : Param d => waveConvOp d η (fun x => g_s x) (P.1, R + P.2))
        (ENNReal.ofReal (qCrit d)) ν_B ≤
        eLpNorm (fun z : Space d × ℝ => halfWave ((1 : ℤ) * z.2) (freqProj η (fun x => g_s x)) z.1)
          (ENNReal.ofReal (qCrit d)) ((volume.prod volume).restrict (B_lo ∪ B_hi)) := by
      have hfun_eq : (fun P : Param d => waveConvOp d η (fun x => g_s x) (P.1, R + P.2)) =
          (fun z : Space d × ℝ => halfWave ((1 : ℤ) * z.2) (freqProj η (fun x => g_s x)) z.1) ∘ S_R :=
        funext hconv_eq
      rw [hfun_eq]
      have hmono := eLpNorm_mono_measure (f := (fun z : Space d × ℝ =>
          halfWave ((1 : ℤ) * z.2) (freqProj η (fun x => g_s x)) z.1) ∘ S_R)
        (p := ENNReal.ofReal (qCrit d))
        (Measure.restrict_mono (μ := (volume.prod volume : Measure (Param d))) hSR_pre le_rfl)
      have hmeas_union : MeasurableSet (B_lo ∪ B_hi) :=
        (MeasurableSet.univ.prod measurableSet_Icc).union (MeasurableSet.univ.prod measurableSet_Icc)
      have hmp_u := hSR_mp_full.restrict_preimage hmeas_union
      rw [eLpNorm_comp_measurePreserving (p := ENNReal.ofReal (qCrit d)) hmeas_F.restrict hmp_u] at hmono
      exact hmono
    have hunion_le : eLpNorm (fun z : Space d × ℝ => halfWave ((1 : ℤ) * z.2) (freqProj η (fun x => g_s x)) z.1)
        (ENNReal.ofReal (qCrit d)) ((volume.prod volume).restrict (B_lo ∪ B_hi)) ≤
        eLpNorm (fun z : Space d × ℝ => halfWave ((1 : ℤ) * z.2) (freqProj η (fun x => g_s x)) z.1)
          (ENNReal.ofReal (qCrit d)) ((volume.prod volume).restrict B_lo) +
        eLpNorm (fun z : Space d × ℝ => halfWave ((1 : ℤ) * z.2) (freqProj η (fun x => g_s x)) z.1)
          (ENNReal.ofReal (qCrit d)) ((volume.prod volume).restrict B_hi) := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq_ne0 hq_netop hmeas_F.restrict,
          eLpNorm_eq_lintegral_rpow_eNorm_toReal hq_ne0 hq_netop hmeas_F.restrict,
          eLpNorm_eq_lintegral_rpow_eNorm_toReal hq_ne0 hq_netop hmeas_F.restrict,
          ENNReal.toReal_ofReal hq0.le]
      have hlu := lintegral_union_le
        (fun z : Space d × ℝ => ‖halfWave ((1 : ℤ) * z.2) (freqProj η (fun x => g_s x)) z.1‖ₑ ^ qCrit d)
        B_lo B_hi (μ := volume.prod volume)
      refine (ENNReal.rpow_le_rpow hlu (by positivity)).trans ?_
      exact ENNReal.rpow_add_le_add_rpow _ _ (by positivity) (by rw [div_le_one hq0]; linarith)
    calc _ ≤ _ := hcomp_B.trans hunion_le
      _ ≤ ENNReal.ofReal (C_LS * R ^ (1 / qCrit d) * lLog R ^ (2 / qCrit d)) *
            eLpNorm (fun x => g_s x) (ENNReal.ofReal (qCrit d)) volume +
          ENNReal.ofReal (C_LS * R ^ (1 / qCrit d) * lLog R ^ (2 / qCrit d)) *
            eLpNorm (fun x => g_s x) (ENNReal.ofReal (qCrit d)) volume := add_le_add h1_est h2_est
      _ = ENNReal.ofReal (2 * C_LS * R ^ (1 / qCrit d) * lLog R ^ (2 / qCrit d)) *
            eLpNorm (fun x => g_s x) (ENNReal.ofReal (qCrit d)) volume := by
          have hc_nn : 0 ≤ C_LS * R ^ (1 / qCrit d) * lLog R ^ (2 / qCrit d) :=
            mul_nonneg (mul_nonneg hCLS.le (Real.rpow_nonneg hR_pos.le _))
              (Real.rpow_nonneg (lLog_pos hR_pos.le).le _)
          rw [← add_mul, ← ENNReal.ofReal_add hc_nn hc_nn]
          congr 2; ring
  -- Now extend from g_s to f via MemLp.exist_eLpNorm_sub_le + χ_cut + ε → 0
  have hwave_f : eLpNorm (fun P : Param d => waveConvOp d η f (P.1, R + P.2))
      (ENNReal.ofReal (qCrit d)) ν_B ≤
      ENNReal.ofReal (2 * C_LS * R ^ (1 / qCrit d) * lLog R ^ (2 / qCrit d)) *
        eLpNorm f (ENNReal.ofReal (qCrit d)) volume := by
    refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ => ?_
    set A_LS : ℝ := 2 * C_LS * R ^ (1 / qCrit d) * lLog R ^ (2 / qCrit d)
    have hALS_nn : 0 ≤ A_LS :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCLS.le) (Real.rpow_nonneg hR_pos.le _))
        (Real.rpow_nonneg (lLog_pos hR_pos.le).le _)
    set V_K : ℝ := (volume K_cut).toReal ^ (1 / pCrit d)
    set V_B : ℝ := ((volume.prod volume) (paramBall (0 : Param d) Z)).toReal ^ (1 / qCrit d)
    set denom : ℝ := A_LS + M_η * V_K * V_B + 1
    have hden_pos : 0 < denom := by
      have hVK_nn : 0 ≤ V_K := Real.rpow_nonneg ENNReal.toReal_nonneg _
      have hVB_nn : 0 ≤ V_B := Real.rpow_nonneg ENNReal.toReal_nonneg _
      have : 0 ≤ M_η * V_K * V_B := mul_nonneg (mul_nonneg hMη_nn hVK_nn) hVB_nn
      linarith
    set ε : ℝ := (δ : ℝ) / denom
    have hε_pos : 0 < ε := div_pos hδ hden_pos
    obtain ⟨g₀, hg₀_cs, hg₀_cd, hg₀_approx⟩ :=
      hf_memLp.exist_eLpNorm_sub_le hq_netop hq_ge1 hε_pos
    let gs_fun : Space d → ℂ := fun x => ((χ_cut x : ℝ) : ℂ) * g₀ x
    have hgs_cd : ContDiff ℝ (∞ : WithTop ℕ∞) gs_fun :=
      (Complex.ofRealCLM.contDiff.comp χ_cut.contDiff).mul hg₀_cd
    have hgs_cs : HasCompactSupport gs_fun := hg₀_cs.mul_left
    let g_s : 𝓢(Space d, ℂ) := hgs_cs.toSchwartzMap hgs_cd
    have hdiff_le : eLpNorm (f - fun x => g_s x) (ENNReal.ofReal (qCrit d)) volume ≤ ENNReal.ofReal ε := by
      have hpt_diff : ∀ x : Space d, ‖(f - fun x => g_s x) x‖ₑ ≤ ‖(f - g₀) x‖ₑ := by
        intro x
        simp only [Pi.sub_apply]
        change ‖f x - ((χ_cut x : ℝ) : ℂ) * g₀ x‖ₑ ≤ ‖f x - g₀ x‖ₑ
        have hf_chi : f x = ((χ_cut x : ℝ) : ℂ) * f x := by
          by_cases hx : ‖x‖ ≤ R + 5 * Z
          · have hmem : x ∈ Metric.closedBall (0 : Space d) χ_cut.rIn := by
              rw [Metric.mem_closedBall, dist_zero_right]; exact hx
            rw [χ_cut.one_of_mem_closedBall hmem]; simp
          · push_neg at hx
            rw [hf_supp x hx, mul_zero]
        conv_lhs => rw [hf_chi]
        rw [← mul_sub, eNorm_mul, ← ofReal_norm_eq_eNorm_le, Complex.norm_real,
            Real.norm_of_nonneg χ_cut.nonneg]
        calc ENNReal.ofReal (χ_cut x) * ‖f x - g₀ x‖ₑ
            ≤ ENNReal.ofReal 1 * ‖f x - g₀ x‖ₑ :=
              mul_le_mul' (ENNReal.ofReal_le_ofReal χ_cut.le_one) le_rfl
          _ = ‖f x - g₀ x‖ₑ := by simp
      exact (eLpNorm_mono_eNorm (hf_meas.sub g_s.continuous.aestronglyMeasurable) hpt_diff).trans hg₀_approx
    have hgs_norm : eLpNorm (fun x => g_s x) (ENNReal.ofReal (qCrit d)) volume ≤
        eLpNorm f (ENNReal.ofReal (qCrit d)) volume + ENNReal.ofReal ε := by
      have hrew : (fun x => g_s x) = f + (fun x => g_s x - f x) := by funext x; simp [Pi.add_apply]
      rw [hrew]
      refine (eLpNorm_add_le hq_ge1).trans (add_le_add le_rfl ?_)
      have hneg : (fun x => g_s x - f x) = -(f - fun x => g_s x) := by funext x; simp
      rw [hneg, eLpNorm_neg]
      exact hdiff_le
    -- Pointwise bound on waveConvOp(f - g_s)
    have hgs_supp : ∀ x : Space d, x ∉ K_cut → g_s x = 0 := by
      intro x hx
      have hchi0 : χ_cut x = 0 := by
        by_contra hne
        have hmem : x ∈ Metric.ball (0 : Space d) χ_cut.rOut := by
          have : Function.support χ_cut ⊆ Metric.ball (0 : Space d) χ_cut.rOut := by rw [χ_cut.support_eq]
          exact this hne
        apply hx
        exact Metric.ball_subset_closedBall hmem
      change ((χ_cut x : ℝ) : ℂ) * g₀ x = 0
      rw [hchi0]; simp
    have hdiff_L1 : ∫⁻ x : Space d, ‖f x - g_s x‖ₑ ≤ ENNReal.ofReal (V_K * ε) := by
      have hrest : ∫⁻ x : Space d, ‖f x - g_s x‖ₑ = ∫⁻ x in K_cut, ‖f x - g_s x‖ₑ := by
        symm
        rw [← lintegral_indicator measurableSet_closedBall]
        refine lintegral_congr fun x => ?_
        by_cases hx : x ∈ K_cut
        · rw [Set.indicator_of_mem (by simpa [K_cut] using hx)]
        · have hgt : R + 5 * Z < ‖x‖ := by
            simp only [K_cut, Metric.mem_closedBall, dist_zero_right, not_le] at hx
            linarith
          have hfx : f x = 0 := hf_supp x hgt
          have hgx : g_s x = 0 := hgs_supp x hx
          rw [Set.indicator_of_notMem (by simpa [K_cut] using hx), hfx, hgx, sub_zero, eNorm_zero]
      rw [hrest]
      have hpq : (qCrit d).HolderConjugate (pCrit d) := (pCrit_holderConjugate_qCrit hd).symm
      have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict K_cut) hpq
        (hf_meas.sub g_s.continuous.aestronglyMeasurable).restrict.eNorm
        (g := fun _ => (1 : ℝ≥0∞)) measurable_const.aemeasurable
      have h1 : (∫⁻ x in K_cut, ‖f x - g_s x‖ₑ) ≤
          (∫⁻ x in K_cut, ‖f x - g_s x‖ₑ ^ qCrit d) ^ (1 / qCrit d) * (volume K_cut) ^ (1 / pCrit d) := by
        simpa using hH
      have h2 : (∫⁻ x in K_cut, ‖f x - g_s x‖ₑ ^ qCrit d) ^ (1 / qCrit d) ≤ ENNReal.ofReal ε := by
        refine le_trans ?_ hdiff_le
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq_ne0 hq_netop
              (hf_meas.sub g_s.continuous.aestronglyMeasurable),
            ENNReal.toReal_ofReal hq0.le]
        exact ENNReal.rpow_le_rpow (setLIntegral_le_lintegral _ _) (by positivity)
      calc ∫⁻ x in K_cut, ‖f x - g_s x‖ₑ
          ≤ ENNReal.ofReal ε * (volume K_cut) ^ (1 / pCrit d) := h1.trans (mul_le_mul' h2 le_rfl)
        _ = ENNReal.ofReal (V_K * ε) := by
            rw [← ENNReal.ofReal_toReal hKcut_lt.ne,
                ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by positivity),
                mul_comm, ← ENNReal.ofReal_mul (by positivity)]
    have hdiff_op : eLpNorm (fun P : Param d =>
          waveConvOp d η f (P.1, R + P.2) - waveConvOp d η (fun x => g_s x) (P.1, R + P.2))
        (ENNReal.ofReal (qCrit d)) ν_B ≤ ENNReal.ofReal (M_η * V_K * V_B * ε) := by
      have hpt : ∀ P : Param d,
          ‖waveConvOp d η f (P.1, R + P.2) - waveConvOp d η (fun x => g_s x) (P.1, R + P.2)‖ₑ ≤
            ENNReal.ofReal (M_η * V_K * ε) := by
        intro P
        unfold waveConvOp
        have hkc : Continuous (fun x : Space d => waveKernel d η (R + P.2) (P.1 - x)) :=
          (continuous_waveKernel hη_cd.continuous hη_int).comp
            (continuous_const.prodMk (continuous_const.sub continuous_id))
        have hint1 : Integrable (fun x : Space d => waveKernel d η (R + P.2) (P.1 - x) * f x) volume :=
          (hf_int.norm.const_mul M_η).mono' (hkc.aestronglyMeasurable.mul hf_meas)
            (Eventually.of_forall fun x => by
              rw [norm_mul]; exact mul_le_mul_of_nonneg_right (waveKernel_norm_le hη_int _ _) (norm_nonneg _))
        have hint2 : Integrable (fun x : Space d => waveKernel d η (R + P.2) (P.1 - x) * g_s x) volume :=
          ((g_s.integrable (μ := volume)).norm.const_mul M_η).mono'
            (hkc.aestronglyMeasurable.mul g_s.continuous.aestronglyMeasurable)
            (Eventually.of_forall fun x => by
              rw [norm_mul]; exact mul_le_mul_of_nonneg_right (waveKernel_norm_le hη_int _ _) (norm_nonneg _))
        rw [← integral_sub hint1 hint2]
        have hrew : (fun x : Space d =>
            waveKernel d η (R + P.2) (P.1 - x) * f x - waveKernel d η (R + P.2) (P.1 - x) * g_s x) =
          fun x => waveKernel d η (R + P.2) (P.1 - x) * (f x - g_s x) := by funext x; ring
        rw [hrew]
        calc ‖∫ x : Space d, waveKernel d η (R + P.2) (P.1 - x) * (f x - g_s x)‖ₑ
            ≤ ∫⁻ x : Space d, ENNReal.ofReal M_η * ‖f x - g_s x‖ₑ := by
              refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun x => ?_)
              rw [eNorm_mul, ← ofReal_norm_eq_eNorm_le (waveKernel _ _ _ _)]
              exact mul_le_mul' (ENNReal.ofReal_le_ofReal (waveKernel_norm_le hη_int _ _)) le_rfl
          _ = ENNReal.ofReal M_η * ∫⁻ x : Space d, ‖f x - g_s x‖ₑ :=
              lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
          _ ≤ ENNReal.ofReal M_η * ENNReal.ofReal (V_K * ε) := mul_le_mul' le_rfl hdiff_L1
          _ = ENNReal.ofReal (M_η * V_K * ε) := by
              rw [← ENNReal.ofReal_mul hMη_nn]; congr 1; ring
      have hm_diff : AEStronglyMeasurable (fun P : Param d =>
          waveConvOp d η f (P.1, R + P.2) - waveConvOp d η (fun x => g_s x) (P.1, R + P.2)) ν_B := by
        have h1 : AEStronglyMeasurable (fun P : Param d => waveConvOp d η f (P.1, R + P.2)) ν_B := by
          have hrew : (fun P : Param d => waveConvOp d η f (P.1, R + P.2)) =
              fun P => (((R ^ sDecay d : ℝ) : ℂ)) * mainTerm P := by
            funext P; dsimp only [mainTerm]
            rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.rpow_add hR_pos, add_neg_cancel,
                Real.rpow_zero, Complex.ofReal_one, one_mul]
          rw [hrew]; exact (continuous_const.mul hmain_cont).aestronglyMeasurable
        have h2 : Continuous (fun P : Param d => waveConvOp d η (fun x => g_s x) (P.1, R + P.2)) := by
          unfold waveConvOp
          refine continuous_of_dominated (bound := fun x : Space d => M_η * ‖g_s x‖) ?_ ?_
            ((g_s.integrable (μ := volume)).norm.const_mul M_η) ?_
          · intro P
            exact (((continuous_waveKernel hη_cd.continuous hη_int).comp
              (continuous_const.prodMk (continuous_const.sub continuous_id))).mul g_s.continuous).aestronglyMeasurable
          · intro P
            exact Eventually.of_forall fun x => by
              rw [norm_mul]; exact mul_le_mul_of_nonneg_right (waveKernel_norm_le hη_int _ _) (norm_nonneg _)
          · exact Eventually.of_forall fun x =>
              ((continuous_waveKernel hη_cd.continuous hη_int).comp
                ((continuous_const.add continuous_snd).prodMk (continuous_fst.sub continuous_const))).mul
                continuous_const
        exact h1.sub h2.aestronglyMeasurable
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq_ne0 hq_netop hm_diff, ENNReal.toReal_ofReal hq0.le]
      calc (∫⁻ P, ‖waveConvOp d η f (P.1, R + P.2) - waveConvOp d η (fun x => g_s x) (P.1, R + P.2)‖ₑ ^
              qCrit d ∂ν_B) ^ (1 / qCrit d)
          ≤ (∫⁻ _P, (ENNReal.ofReal (M_η * V_K * ε)) ^ qCrit d ∂ν_B) ^ (1 / qCrit d) :=
            ENNReal.rpow_le_rpow (lintegral_mono fun P => ENNReal.rpow_le_rpow (hpt P) hq0.le) (by positivity)
        _ = ENNReal.ofReal (M_η * V_K * ε) * (ν_B Set.univ) ^ (1 / qCrit d) := by
            rw [lintegral_const, ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
                ← ENNReal.rpow_mul, mul_one_div_cancel hq0.ne', ENNReal.rpow_one]
        _ = ENNReal.ofReal (M_η * V_K * V_B * ε) := by
            have hvol : ν_B Set.univ = (volume.prod volume) (paramBall (0 : Param d) Z) :=
              Measure.restrict_apply_univ (paramBall (0 : Param d) Z)
            have hMVe_nn : 0 ≤ M_η * V_K * ε :=
              mul_nonneg (mul_nonneg hMη_nn (Real.rpow_nonneg ENNReal.toReal_nonneg _)) hε_pos.le
            rw [hvol, ← ENNReal.ofReal_toReal hB_lt.ne,
                ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by positivity),
                ← ENNReal.ofReal_mul hMVe_nn]
            dsimp only [V_B]
            congr 1; ring
    have htri_eq : (fun P : Param d => waveConvOp d η f (P.1, R + P.2)) =
        fun P => waveConvOp d η (fun x => g_s x) (P.1, R + P.2) +
          (waveConvOp d η f (P.1, R + P.2) - waveConvOp d η (fun x => g_s x) (P.1, R + P.2)) := by
      funext P; ring
    calc eLpNorm (fun P : Param d => waveConvOp d η f (P.1, R + P.2)) (ENNReal.ofReal (qCrit d)) ν_B
        = eLpNorm (fun P : Param d => waveConvOp d η (fun x => g_s x) (P.1, R + P.2) +
            (waveConvOp d η f (P.1, R + P.2) - waveConvOp d η (fun x => g_s x) (P.1, R + P.2)))
            (ENNReal.ofReal (qCrit d)) ν_B := by rw [htri_eq]
      _ ≤ eLpNorm (fun P : Param d => waveConvOp d η (fun x => g_s x) (P.1, R + P.2))
            (ENNReal.ofReal (qCrit d)) ν_B +
          eLpNorm (fun P : Param d => waveConvOp d η f (P.1, R + P.2) -
            waveConvOp d η (fun x => g_s x) (P.1, R + P.2))
            (ENNReal.ofReal (qCrit d)) ν_B := eLpNorm_add_le hq_ge1
      _ ≤ ENNReal.ofReal A_LS * (eLpNorm f (ENNReal.ofReal (qCrit d)) volume + ENNReal.ofReal ε) +
          ENNReal.ofReal (M_η * V_K * V_B * ε) :=
          add_le_add ((hLS_on_B g_s).trans (mul_le_mul' le_rfl hgs_norm)) hdiff_op
      _ = ENNReal.ofReal A_LS * eLpNorm f (ENNReal.ofReal (qCrit d)) volume +
          ENNReal.ofReal ((A_LS + M_η * V_K * V_B) * ε) := by
          rw [mul_add, add_assoc, ← ENNReal.ofReal_mul hALS_nn,
              ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 2; ring
      _ ≤ ENNReal.ofReal A_LS * eLpNorm f (ENNReal.ofReal (qCrit d)) volume + (δ : ℝ≥0∞) := by
          refine add_le_add le_rfl ?_
          rw [← ENNReal.ofReal_coe_nnreal]
          refine ENNReal.ofReal_le_ofReal ?_
          dsimp only [ε]
          have h1 : A_LS + M_η * V_K * V_B ≤ denom := by dsimp only [denom]; linarith
          calc (A_LS + M_η * V_K * V_B) * ((δ : ℝ) / denom)
              ≤ denom * ((δ : ℝ) / denom) := mul_le_mul_of_nonneg_right h1 (by positivity)
            _ = (δ : ℝ) := mul_div_cancel₀ _ hden_pos.ne'
  -- Step 4: Multiply by R^{-s} and cancel R powers via rpow_scaling_cancel
  have hmain_scale : eLpNorm mainTerm (ENNReal.ofReal (qCrit d)) ν_B =
      ENNReal.ofReal (R ^ (-sDecay d)) *
        eLpNorm (fun P : Param d => waveConvOp d η f (P.1, R + P.2)) (ENNReal.ofReal (qCrit d)) ν_B := by
    have hsmul : mainTerm = (((R ^ (-sDecay d) : ℝ) : ℂ)) •
        (fun P : Param d => waveConvOp d η f (P.1, R + P.2)) := rfl
    rw [hsmul, eLpNorm_const_smul, ← ofReal_norm_eq_eNorm_le, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg hR_pos.le _)]
  have hlog_R : lLog R ^ (2 / qCrit d) ≤ K_log ^ (2 / qCrit d) * lLog Z ^ (2 / qCrit d) := by
    have h1 := lLog_pow_mul_le (a := C_scale) (Z := Z) (k := 4 * d + 10) (by linarith) hZ (by omega)
    rw [← Real.mul_rpow hKlog_pos.le (lLog_pos (by linarith)).le]
    exact Real.rpow_le_rpow (lLog_pos (by positivity)).le h1 (by positivity)
  calc eLpNorm mainTerm (ENNReal.ofReal (qCrit d)) ν_B
      = ENNReal.ofReal (R ^ (-sDecay d)) *
          eLpNorm (fun P : Param d => waveConvOp d η f (P.1, R + P.2)) (ENNReal.ofReal (qCrit d)) ν_B :=
        hmain_scale
    _ ≤ ENNReal.ofReal (R ^ (-sDecay d)) *
          (ENNReal.ofReal (2 * C_LS * R ^ (1 / qCrit d) * lLog R ^ (2 / qCrit d)) *
            (ENNReal.ofReal ((2 * R) ^ (((d : ℝ) - 1) / qCrit d)) *
              eLpNorm g (ENNReal.ofReal (qCrit d)) μ)) :=
        mul_le_mul' le_rfl (hwave_f.trans (mul_le_mul' le_rfl hf_Lp))
    _ = ENNReal.ofReal (2 * C_LS * (2 : ℝ) ^ (((d : ℝ) - 1) / qCrit d) * lLog R ^ (2 / qCrit d)) *
          eLpNorm g (ENNReal.ofReal (qCrit d)) μ := by
        have h2c_nn : 0 ≤ 2 * C_LS * R ^ (1 / qCrit d) * lLog R ^ (2 / qCrit d) :=
          mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCLS.le) (Real.rpow_nonneg hR_pos.le _))
            (Real.rpow_nonneg (lLog_pos hR_pos.le).le _)
        rw [← mul_assoc, ← mul_assoc,
            ← ENNReal.ofReal_mul (Real.rpow_nonneg hR_pos.le _),
            ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg hR_pos.le _) h2c_nn)]
        congr 2
        rw [Real.mul_rpow (by norm_num) hR_pos.le]
        have hcancel := rpow_scaling_cancel hd hR_pos
        calc R ^ (-sDecay d) * (2 * C_LS * R ^ (1 / qCrit d) * lLog R ^ (2 / qCrit d)) *
                ((2 : ℝ) ^ (((d : ℝ) - 1) / qCrit d) * R ^ (((d : ℝ) - 1) / qCrit d))
            = (2 * C_LS * (2 : ℝ) ^ (((d : ℝ) - 1) / qCrit d) * lLog R ^ (2 / qCrit d)) *
                (R ^ (-sDecay d) * R ^ (1 / qCrit d) * R ^ (((d : ℝ) - 1) / qCrit d)) := by ring
          _ = 2 * C_LS * (2 : ℝ) ^ (((d : ℝ) - 1) / qCrit d) * lLog R ^ (2 / qCrit d) := by
              rw [hcancel, mul_one]
    _ ≤ ENNReal.ofReal (C_tot * lLog Z ^ (2 / qCrit d)) *
          eLpNorm g (ENNReal.ofReal (qCrit d)) μ := by
        refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
        have hnn : 0 ≤ 2 * C_LS * (2 : ℝ) ^ (((d : ℝ) - 1) / qCrit d) := by positivity
        have hlZ_ge1 : 1 ≤ lLog Z ^ (2 / qCrit d) :=
          Real.one_le_rpow (one_le_lLog (by linarith)) (by positivity)
        calc 2 * C_LS * (2 : ℝ) ^ (((d : ℝ) - 1) / qCrit d) * lLog R ^ (2 / qCrit d)
            ≤ 2 * C_LS * (2 : ℝ) ^ (((d : ℝ) - 1) / qCrit d) *
                (K_log ^ (2 / qCrit d) * lLog Z ^ (2 / qCrit d)) :=
              mul_le_mul_of_nonneg_left hlog_R hnn
          _ ≤ C_tot * lLog Z ^ (2 / qCrit d) := by
              dsimp only [C_tot]; nlinarith

private lemma waveKernel_asymp {d : ℕ} (hd : 3 ≤ d)
    (hSig : SigmaExpansionProp d)
    (φ : SchwartzMap ℝ ℂ) (c C₀ : ℝ) (hc : 0 < c) (hcC : c < C₀)
    (hsupp : ∀ ρ : ℝ, (∫ t : ℝ, φ t * ePhase (-(t * ρ))) ≠ 0 → ρ ∈ Icc c C₀) :
    ∃ C_K : ℝ, 0 < C_K ∧
      ∀ (R T : ℝ) (z : Space d),
        2 / c + 2 ≤ R →
        R / 2 ≤ T → T ≤ 2 * R →
        R / 2 ≤ ‖z‖ → ‖z‖ ≤ 2 * R →
        ‖waveKernel d (etaMultiplier d φ) T z -
            (((‖z‖ ^ (-sDecay d) : ℝ) : ℂ)) * φ (T - ‖z‖)‖ ≤
          C_K * R ^ (-sDecay d - 1) := by
  obtain ⟨b_pos, b_neg, hbpos_cd, hbneg_cd, hsig_eq, hderiv_all, hderiv_asymp⟩ := hSig
  obtain ⟨C_b0, hCb0_pos, hCb0⟩ := hderiv_all 0
  obtain ⟨C_b1, hCb1_pos, hCb1⟩ := hderiv_all 1
  obtain ⟨C_neg, hCneg_pos, hCneg⟩ := hderiv_asymp 0
  obtain ⟨hη_cd, hη_cs, _⟩ := etaMultiplier_smooth_compact_away_zero hd φ c C₀ hc hcC hsupp
  set F : ℝ → ℂ := fun ρ => (𝓕 φ : 𝓢(ℝ, ℂ)) ρ
  have hF_cd : ContDiff ℝ (∞ : WithTop ℕ∞) F := (𝓕 φ : 𝓢(ℝ, ℂ)).smooth ⊤
  have hF_eq : ∀ ρ : ℝ, F ρ = ∫ t : ℝ, φ t * ePhase (-(t * ρ)) := fun ρ => by
    dsimp only [F]
    rw [SchwartzMap.fourier_coe, fourier_1d_eq_le]
  have hF_zero_out : ∀ ρ : ℝ, ρ ∉ Icc c C₀ → F ρ = 0 := by
    intro ρ hρ
    by_contra hne
    rw [hF_eq] at hne
    exact hρ (hsupp ρ hne)
  -- Uniform bounds on ‖F‖ and ‖deriv F‖
  obtain ⟨M_F0, hMF0⟩ := (𝓕 φ : 𝓢(ℝ, ℂ)).decay' 0 0
  obtain ⟨M_F1, hMF1⟩ := (𝓕 φ : 𝓢(ℝ, ℂ)).decay' 0 1
  set B_F : ℝ := max (max M_F0 M_F1) 1
  have hBF_pos : 0 < B_F := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hF_bdd : ∀ ρ : ℝ, ‖F ρ‖ ≤ B_F := fun ρ => by
    have := hMF0 ρ
    simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at this
    change ‖F ρ‖ ≤ M_F0 at this
    exact this.trans ((le_max_left _ _).trans (le_max_left _ _))
  have hF'_bdd : ∀ ρ : ℝ, ‖deriv F ρ‖ ≤ B_F := fun ρ => by
    have := hMF1 ρ
    simp only [pow_zero, one_mul, norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_one] at this
    change ‖deriv F ρ‖ ≤ M_F1 at this
    exact this.trans ((le_max_right _ _).trans (le_max_left _ _))
  set C_K : ℝ := (2 : ℝ) ^ sDecay d *
    (C₀ * B_F * (2 * C_neg / c) + C₀ * (B_F * C_b0 + B_F * C_b1 / c)) + 1
  have hC0_pos : 0 < C₀ := lt_trans hc hcC
  refine ⟨C_K, by positivity, fun R T z hR hT1 hT2 hz1 hz2 => ?_⟩
  have hR_pos : 0 < R := by
    have : 0 < 2 / c := by positivity
    linarith
  have hz_pos : 0 < ‖z‖ := by linarith
  have hz_ne : z ≠ 0 := norm_ne_zero_iff.mp hz_pos.ne'
  set η : Space d → ℂ := etaMultiplier d φ
  have hη_int : Integrable η volume := hη_cd.continuous.integrable_of_hasCompactSupport hη_cs
  have hker_int : Integrable (fun ξ : Space d => (ePhase (T * ‖ξ‖) * η ξ) * ePhase (inner ℝ z ξ)) volume := by
    refine hη_int.norm.mono' ?_ (Eventually.of_forall fun ξ => by
      rw [norm_mul, norm_mul, norm_ePhase, norm_ePhase, one_mul, mul_one])
    exact (((continuous_ePhase.comp (continuous_const.mul continuous_norm)).mul hη_cd.continuous).mul
      (continuous_ePhase.comp (continuous_const.inner continuous_id))).aestronglyMeasurable
  -- Step 1: Polar coordinates on waveKernel + Fubini to put sphere integral inside
  have hpol := polar_integral_eq hd _ hker_int
  have hsph_eval : ∀ ρ : ℝ, 0 < ρ →
      (∫ u : Metric.sphere (0 : Space d) 1, ePhase (inner ℝ z (ρ • (u : Space d)))
          ∂(volume : Measure (Space d)).toSphere) =
        (((1 / (ρ * ‖z‖)) ^ sDecay d : ℝ) : ℂ) *
          (ePhase (ρ * ‖z‖) * b_pos (ρ * ‖z‖) + ePhase (-(ρ * ‖z‖)) * b_neg (ρ * ‖z‖)) := by
    intro ρ hρ
    have hξ_ne : -(ρ • z) ≠ 0 := neg_ne_zero.mpr (smul_ne_zero hρ.ne' hz_ne)
    have hξ_norm : ‖-(ρ • z)‖ = ρ * ‖z‖ := by
      rw [norm_neg, norm_smul, Real.norm_of_nonneg hρ.le]
    have hsig1 := hsig_eq 1 zero_lt_one (-(ρ • z)) hξ_ne
    rw [hξ_norm, one_mul] at hsig1
    rw [← hsig1]
    unfold sphereMeasure
    simp only [one_pow, ENNReal.ofReal_one, one_smul]
    have hmeas_em : AEStronglyMeasurable (fun x : Space d => ePhase (-inner ℝ x (-(ρ • z))))
        (Measure.map (Subtype.val : Metric.sphere (0 : Space d) 1 → Space d)
          (volume : Measure (Space d)).toSphere) :=
      (continuous_ePhase.comp (continuous_neg.comp (continuous_id.inner continuous_const))).aestronglyMeasurable
    rw [integral_map continuous_subtypeVal.aemeasurable hmeas_em]
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    dsimp only
    rw [inner_neg_right, neg_neg, real_inner_smul_right, real_inner_smul_right, real_inner_comm]
  -- Step 2: Combine polar integral with hsph_eval
  have hker_1d : waveKernel d η T z =
      (((‖z‖ ^ (-sDecay d) : ℝ) : ℂ)) *
        ∫ ρ in Ioi (0 : ℝ),
          F ρ * (ePhase (((d : ℝ) - 1) / 8))⁻¹ *
            (ePhase ((T + ‖z‖) * ρ) * b_pos (ρ * ‖z‖) +
             ePhase ((T - ‖z‖) * ρ) * b_neg (ρ * ‖z‖)) := by
    unfold waveKernel invFourierTransform
    rw [hpol]
    -- Swap ∫_u and ∫_{ρ > 0} using integrability on sphere × Ioi 0
    have hprod_int : Integrable (fun p : Metric.sphere (0 : Space d) 1 × ℝ =>
        ((p.2 ^ (d - 1) : ℝ) : ℂ) *
          ((ePhase (T * ‖p.2 • (p.1 : Space d)‖) * η (p.2 • (p.1 : Space d))) *
            ePhase (inner ℝ z (p.2 • (p.1 : Space d)))))
        ((volume : Measure (Space d)).toSphere.prod (volume.restrict (Ioi (0 : ℝ)))) := by
      have hcont : Continuous (fun p : Metric.sphere (0 : Space d) 1 × ℝ =>
          ((p.2 ^ (d - 1) : ℝ) : ℂ) *
            ((ePhase (T * ‖p.2 • (p.1 : Space d)‖) * η (p.2 • (p.1 : Space d))) *
              ePhase (inner ℝ z (p.2 • (p.1 : Space d))))) := by
        have hsmul : Continuous (fun p : Metric.sphere (0 : Space d) 1 × ℝ => p.2 • (p.1 : Space d)) :=
          continuous_snd.smul (continuous_subtypeVal.comp continuous_fst)
        exact (Complex.continuous_ofReal.comp (continuous_snd.pow (d - 1))).mul
          (((continuous_ePhase.comp (continuous_const.mul hsmul.norm)).mul (hη_cd.continuous.comp hsmul)).mul
            (continuous_ePhase.comp (continuous_const.inner hsmul)))
      have hdom : Integrable (fun p : Metric.sphere (0 : Space d) 1 × ℝ =>
          (1 : ℝ) * (Icc c C₀).indicator (fun ρ => C₀ ^ (d - 1) * (B_F * c ^ (-sDecay d))) p.2)
          ((volume : Measure (Space d)).toSphere.prod (volume.restrict (Ioi (0 : ℝ)))) := by
        haveI : IsFiniteMeasure (volume : Measure (Space d)).toSphere := inferInstance
        refine (integrable_const (1 : ℝ)).mul_prod ?_
        have h1 : IntegrableOn (fun _ : ℝ => C₀ ^ (d - 1) * (B_F * c ^ (-sDecay d))) (Icc c C₀)
            (volume.restrict (Ioi (0 : ℝ))) :=
          integrableOn_const (by
            have hle : (volume.restrict (Ioi (0 : ℝ))) (Icc c C₀) ≤ volume (Icc c C₀) :=
              Measure.restrict_apply_le _ _
            exact (lt_of_le_of_lt hle (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)).ne)
        exact (integrable_indicator_iff measurableSet_Icc).mpr h1
      refine hdom.mono' hcont.aestronglyMeasurable ?_
      have hIoi : ∀ᵐ p : Metric.sphere (0 : Space d) 1 × ℝ
          ∂((volume : Measure (Space d)).toSphere.prod (volume.restrict (Ioi (0 : ℝ)))), 0 < p.2 :=
        Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi)
      filter_upwards [hIoi] with ⟨u, ρ⟩ hρ
      have hρ0 : 0 < ρ := hρ
      have hu : ‖(u : Space d)‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using u.2
      have hnorm : ‖ρ • (u : Space d)‖ = ρ := by rw [norm_smul, Real.norm_of_nonneg hρ0.le, hu, mul_one]
      have hne : ρ • (u : Space d) ≠ 0 := by intro h0; rw [h0, norm_zero] at hnorm; linarith
      rw [one_mul, norm_mul, norm_mul, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (pow_nonneg hρ0.le _), norm_ePhase, norm_ePhase, one_mul, mul_one]
      by_cases hmem : ρ ∈ Icc c C₀
      · rw [Set.indicator_of_mem hmem]
        have hη_val : ‖η (ρ • (u : Space d))‖ ≤ B_F * c ^ (-sDecay d) := by
          dsimp only [η]; unfold etaMultiplier
          rw [if_neg hne, hnorm, ← hF_eq, norm_div, norm_mul, norm_ePhase, one_mul,
              Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hρ0.le _)]
          rw [div_eq_mul_inv, ← Real.rpow_neg hρ0.le]
          exact mul_le_mul (hF_bdd ρ)
            (Real.rpow_le_rpow_of_nonpos hc hmem.1 (neg_nonpos.mpr (sDecay_pos hd).le))
            (Real.rpow_nonneg hρ0.le _) hBF_pos.le
        exact mul_le_mul (pow_le_pow_left₀ hρ0.le hmem.2 (d - 1)) hη_val (norm_nonneg _)
          (pow_nonneg hC0_pos.le _)
      · rw [Set.indicator_of_notMem hmem]
        have hη0 : η (ρ • (u : Space d)) = 0 := by
          dsimp only [η]; unfold etaMultiplier
          rw [if_neg hne, hnorm, ← hF_eq, hF_zero_out ρ hmem, zero_div]
        rw [hη0, norm_zero, mul_zero]
    rw [integral_integral_swap hprod_int, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun ρ hρ => ?_
    have hρ0 : 0 < ρ := hρ
    have hrad : ∀ u : Metric.sphere (0 : Space d) 1,
        ((ρ ^ (d - 1) : ℝ) : ℂ) *
          ((ePhase (T * ‖ρ • (u : Space d)‖) * η (ρ • (u : Space d))) *
            ePhase (inner ℝ z (ρ • (u : Space d)))) =
        (((ρ ^ (d - 1) : ℝ) : ℂ) * ePhase (T * ρ) *
          (F ρ / (ePhase (((d : ℝ) - 1) / 8) * ((ρ ^ sDecay d : ℝ) : ℂ)))) *
          ePhase (inner ℝ z (ρ • (u : Space d))) := by
      intro u
      have hu : ‖(u : Space d)‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using u.2
      have hnorm : ‖ρ • (u : Space d)‖ = ρ := by rw [norm_smul, Real.norm_of_nonneg hρ0.le, hu, mul_one]
      have hne : ρ • (u : Space d) ≠ 0 := by intro h0; rw [h0, norm_zero] at hnorm; linarith
      dsimp only [η]; unfold etaMultiplier
      rw [if_neg hne, hnorm, ← hF_eq]; ring
    simp_rw [hrad]
    rw [integral_const_mul, hsph_eval ρ hρ0]
    have hpow_cancel : (ρ ^ (d - 1) : ℝ) * (1 / (ρ * ‖z‖)) ^ sDecay d / ρ ^ sDecay d =
        ‖z‖ ^ (-sDecay d) := by
      rw [one_div, Real.inv_rpow (by positivity), Real.mul_rpow hρ0.le hz_pos.le,
          Real.rpow_neg hz_pos.le, ← Real.rpow_natCast ρ (d - 1)]
      have h2s : ((d - 1 : ℕ) : ℝ) = sDecay d + sDecay d := by
        rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]; unfold sDecay; ring
      rw [h2s, Real.rpow_add hρ0]
      have hρs_ne : ρ ^ sDecay d ≠ 0 := (Real.rpow_pos_of_pos hρ0 _).ne'
      field_simp [hρs_ne]
    have hpow_c : (((ρ ^ (d - 1) : ℝ) : ℂ) * (((1 / (ρ * ‖z‖)) ^ sDecay d : ℝ) : ℂ)) /
        ((ρ ^ sDecay d : ℝ) : ℂ) = ((‖z‖ ^ (-sDecay d) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_div, hpow_cancel]
    have he1 : ePhase (T * ρ) * ePhase (ρ * ‖z‖) = ePhase ((T + ‖z‖) * ρ) := by
      rw [← ePhase_add]; congr 1; ring
    have he2 : ePhase (T * ρ) * ePhase (-(ρ * ‖z‖)) = ePhase ((T - ‖z‖) * ρ) := by
      rw [← ePhase_add]; congr 1; ring
    calc (((ρ ^ (d - 1) : ℝ) : ℂ) * ePhase (T * ρ) *
            (F ρ / (ePhase (((d : ℝ) - 1) / 8) * ((ρ ^ sDecay d : ℝ) : ℂ)))) *
          ((((1 / (ρ * ‖z‖)) ^ sDecay d : ℝ) : ℂ) *
            (ePhase (ρ * ‖z‖) * b_pos (ρ * ‖z‖) + ePhase (-(ρ * ‖z‖)) * b_neg (ρ * ‖z‖)))
        = ((((ρ ^ (d - 1) : ℝ) : ℂ) * (((1 / (ρ * ‖z‖)) ^ sDecay d : ℝ) : ℂ)) /
            ((ρ ^ sDecay d : ℝ) : ℂ)) *
          (F ρ * (ePhase (((d : ℝ) - 1) / 8))⁻¹ *
            ((ePhase (T * ρ) * ePhase (ρ * ‖z‖)) * b_pos (ρ * ‖z‖) +
             (ePhase (T * ρ) * ePhase (-(ρ * ‖z‖))) * b_neg (ρ * ‖z‖))) := by
          have hρs_ne : ((ρ ^ sDecay d : ℝ) : ℂ) ≠ 0 :=
            Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hρ0 _).ne'
          have hep_ne : ePhase (((d : ℝ) - 1) / 8) ≠ 0 := ePhase_ne_zero _
          field_simp [hρs_ne, hep_ne]
      _ = _ := by rw [hpow_c, he1, he2]
  -- Step 3: Split into main term φ(T - ‖z‖) + neg remainder + pos non-stationary term
  have hφ_Ioi : φ (T - ‖z‖) = ∫ ρ in Ioi (0 : ℝ), F ρ * ePhase ((T - ‖z‖) * ρ) := by
    have hinv : φ (T - ‖z‖) = ∫ ρ : ℝ, F ρ * ePhase ((T - ‖z‖) * ρ) := by
      have h1 : φ (T - ‖z‖) = (𝓕⁻ (𝓕 φ) : 𝓢(ℝ, ℂ)) (T - ‖z‖) := by rw [fourierInv_fourier_eq]
      rw [h1, SchwartzMap.fourierInv_coe, fourierInv_1d_eq_le]
    rw [hinv]
    symm
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun ρ hρ => ?_
    have hnot : ρ ∉ Icc c C₀ := fun h => hρ (lt_of_lt_of_le hc h.1)
    simp [hF_zero_out ρ hnot]
  -- Integrability on Icc c C₀ of all three pieces
  have hint_pos_term : IntegrableOn (fun ρ : ℝ =>
      F ρ * (ePhase (((d : ℝ) - 1) / 8))⁻¹ * (ePhase ((T + ‖z‖) * ρ) * b_pos (ρ * ‖z‖)))
      (Ioi (0 : ℝ)) volume := by
    have hcont : ContinuousOn (fun ρ : ℝ =>
        F ρ * (ePhase (((d : ℝ) - 1) / 8))⁻¹ * (ePhase ((T + ‖z‖) * ρ) * b_pos (ρ * ‖z‖)))
        (Icc c C₀) := by
      refine ((hF_cd.continuous.continuousOn.mul continuousOn_const).mul
        ((continuous_ePhase.comp (continuous_const.mul continuous_id)).continuousOn.mul ?_))
      refine hbpos_cd.continuousOn.comp (continuous_id.mul continuous_const).continuousOn ?_
      intro ρ hρ; exact mul_pos (lt_of_lt_of_le hc hρ.1) hz_pos
    have hIcc : IntegrableOn (fun ρ : ℝ =>
        F ρ * (ePhase (((d : ℝ) - 1) / 8))⁻¹ * (ePhase ((T + ‖z‖) * ρ) * b_pos (ρ * ‖z‖)))
        (Icc c C₀) volume := hcont.integrableOn_Icc
    rw [integrableOn_iff_integrable_of_support_subset (s := Ioi 0)]
    · rw [← integrable_indicator_iff measurableSet_Icc] at hIcc
      refine hIcc.congr (Eventually.of_forall fun ρ => ?_)
      by_cases hρ : ρ ∈ Icc c C₀
      · simp [Set.indicator_apply, hρ]
      · simp [Set.indicator_apply, hρ, hF_zero_out ρ hρ]
    · intro ρ hρ
      have hFne : F ρ ≠ 0 := by intro hz; apply hρ; simp [hz]
      exact lt_of_lt_of_le hc (hsupp ρ (by rwa [← hF_eq])).1
  have hint_neg_rem : IntegrableOn (fun ρ : ℝ =>
      F ρ * (ePhase (((d : ℝ) - 1) / 8))⁻¹ *
        (ePhase ((T - ‖z‖) * ρ) * (b_neg (ρ * ‖z‖) - ePhase (((d : ℝ) - 1) / 8))))
      (Ioi (0 : ℝ)) volume := by
    have hcont : ContinuousOn (fun ρ : ℝ =>
        F ρ * (ePhase (((d : ℝ) - 1) / 8))⁻¹ *
          (ePhase ((T - ‖z‖) * ρ) * (b_neg (ρ * ‖z‖) - ePhase (((d : ℝ) - 1) / 8))))
        (Set.Icc c C₀) := by
      refine ((hF_cd.continuous.continuousOn.mul continuousOn_const).mul
        ((continuous_ePhase.comp (continuous_const.mul continuous_id)).continuousOn.mul
          ((hbneg_cd.continuousOn.comp (continuous_id.mul continuous_const).continuousOn
            (fun ρ hρ => mul_pos (lt_of_lt_of_le hc (Set.mem_Icc.mp hρ).1) hz_pos)).sub continuousOn_const)))
    have hIcc : IntegrableOn (fun ρ : ℝ =>
        F ρ * (ePhase (((d : ℝ) - 1) / 8))⁻¹ *
          (ePhase ((T - ‖z‖) * ρ) * (b_neg (ρ * ‖z‖) - ePhase (((d : ℝ) - 1) / 8))))
        (Set.Icc c C₀) volume := hcont.integrableOn_Icc
    rw [integrableOn_iff_integrable_of_support_subset (s := Ioi 0)]
    · rw [← integrable_indicator_iff measurableSet_Icc] at hIcc
      refine hIcc.congr (Eventually.of_forall fun ρ => ?_)
      by_cases hρ : ρ ∈ Set.Icc c C₀
      · simp [Set.indicator_apply, hρ]
      · simp [Set.indicator_apply, hρ, hF_zero_out ρ hρ]
    · intro ρ hρ
      have hFne : F ρ ≠ 0 := by intro hz; apply hρ; simp [hz]
      exact lt_of_lt_of_le hc (hsupp ρ (by rwa [← hF_eq])).1
  have hint_main : IntegrableOn (fun ρ : ℝ => F ρ * ePhase ((T - ‖z‖) * ρ)) (Ioi (0 : ℝ)) volume := by
    refine ((𝓕 φ : 𝓢(ℝ, ℂ)).integrable (μ := volume)).norm.integrableOn.mono' ?_
      (Eventually.of_forall fun ρ => by rw [norm_mul, norm_ePhase, mul_one])
    exact (hF_cd.continuous.mul
      (continuous_ePhase.comp (continuous_const.mul continuous_id))).aestronglyMeasurable
  -- Algebraic identity for the difference
  have hdiff_eq : waveKernel d η T z - (((‖z‖ ^ (-sDecay d) : ℝ) : ℂ)) * φ (T - ‖z‖) =
      (((‖z‖ ^ (-sDecay d) : ℝ) : ℂ)) *
        ((∫ ρ in Ioi (0 : ℝ), F ρ * (ePhase (((d : ℝ) - 1) / 8))⁻¹ *
            (ePhase ((T - ‖z‖) * ρ) * (b_neg (ρ * ‖z‖) - ePhase (((d : ℝ) - 1) / 8)))) +
         (∫ ρ in Ioi (0 : ℝ), F ρ * (ePhase (((d : ℝ) - 1) / 8))⁻¹ *
            (ePhase ((T + ‖z‖) * ρ) * b_pos (ρ * ‖z‖)))) := by
    rw [hker_1d, hφ_Ioi, ← mul_sub]
    congr 1
    have hsplit : (∫ ρ in Ioi (0 : ℝ), F ρ * (ePhase (((d : ℝ) - 1) / 8))⁻¹ *
          (ePhase ((T + ‖z‖) * ρ) * b_pos (ρ * ‖z‖) +
           ePhase ((T - ‖z‖) * ρ) * b_neg (ρ * ‖z‖))) =
        (∫ ρ in Ioi (0 : ℝ), F ρ * ePhase ((T - ‖z‖) * ρ)) +
        ((∫ ρ in Ioi (0 : ℝ), F ρ * (ePhase (((d : ℝ) - 1) / 8))⁻¹ *
            (ePhase ((T - ‖z‖) * ρ) * (b_neg (ρ * ‖z‖) - ePhase (((d : ℝ) - 1) / 8)))) +
         (∫ ρ in Ioi (0 : ℝ), F ρ * (ePhase (((d : ℝ) - 1) / 8))⁻¹ *
            (ePhase ((T + ‖z‖) * ρ) * b_pos (ρ * ‖z‖)))) := by
      have hint12 : IntegrableOn (fun ρ : ℝ =>
          F ρ * (ePhase (((d : ℝ) - 1) / 8))⁻¹ *
            (ePhase ((T - ‖z‖) * ρ) * (b_neg (ρ * ‖z‖) - ePhase (((d : ℝ) - 1) / 8))) +
          F ρ * (ePhase (((d : ℝ) - 1) / 8))⁻¹ *
            (ePhase ((T + ‖z‖) * ρ) * b_pos (ρ * ‖z‖))) (Ioi (0 : ℝ)) volume :=
        hint_neg_rem.add hint_pos_term
      have hadd1 := integral_add hint_neg_rem hint_pos_term
      have hadd2 := integral_add hint_main hint12
      rw [← hadd1, ← hadd2]
      refine setIntegral_congr_fun measurableSet_Ioi fun ρ _ => ?_
      have hep_ne : ePhase (((d : ℝ) - 1) / 8) ≠ 0 := ePhase_ne_zero _
      field_simp [hep_ne]; ring
    rw [hsplit]; ring
  -- Bound 1: neg remainder ≤ C₀ * B_F * (2 * C_neg / c) * R⁻¹
  have hbd_neg : ‖∫ ρ in Ioi (0 : ℝ), F ρ * (ePhase (((d : ℝ) - 1) / 8))⁻¹ *
        (ePhase ((T - ‖z‖) * ρ) * (b_neg (ρ * ‖z‖) - ePhase (((d : ℝ) - 1) / 8)))‖ ≤
      C₀ * B_F * (2 * C_neg / c) * R⁻¹ := by
    let g_neg : ℝ → ℂ := fun ρ => F ρ * (ePhase (((d : ℝ) - 1) / 8))⁻¹ *
        (ePhase ((T - ‖z‖) * ρ) * (b_neg (ρ * ‖z‖) - ePhase (((d : ℝ) - 1) / 8)))
    have hIcc_eq : (∫ ρ in Ioi (0 : ℝ), g_neg ρ) = ∫ ρ in Set.Icc c C₀, g_neg ρ := by
      have h1 : (∫ ρ in Ioi (0 : ℝ), g_neg ρ) = ∫ ρ : ℝ, g_neg ρ :=
        setIntegral_eq_integral_of_forall_compl_eq_zero fun ρ hρ => by
          have hnot : ρ ∉ Set.Icc c C₀ := fun h => hρ (lt_of_lt_of_le hc h.1)
          dsimp only [g_neg]; rw [hF_zero_out ρ hnot]; simp
      have h2 : (∫ ρ in Set.Icc c C₀, g_neg ρ) = ∫ ρ : ℝ, g_neg ρ :=
        setIntegral_eq_integral_of_forall_compl_eq_zero fun ρ hρ => by
          dsimp only [g_neg]; rw [hF_zero_out ρ hρ]; simp
      rw [h1, h2]
    change ‖∫ ρ in Ioi (0 : ℝ), g_neg ρ‖ ≤ _
    rw [hIcc_eq]
    calc ‖∫ ρ in Set.Icc c C₀, g_neg ρ‖
        ≤ ∫ ρ in Set.Icc c C₀, ‖g_neg ρ‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ _ρ in Set.Icc c C₀, (B_F * (2 * C_neg / c) * R⁻¹) := by
          refine setIntegral_mono_on (hint_neg_rem.mono_set (fun ρ hρ => lt_of_lt_of_le hc (Set.mem_Icc.mp hρ).1)).norm
            (integrableOn_const (by simp)) measurableSet_Icc fun ρ hρ => ?_
          dsimp only [g_neg]
          rw [norm_mul, norm_mul, norm_mul, norm_inv, norm_ePhase, norm_ePhase,
              inv_one, mul_one, one_mul]
          have hv1 : 1 ≤ ρ * ‖z‖ := by
            have h1 : c * (R / 2) ≤ ρ * ‖z‖ :=
              mul_le_mul (Set.mem_Icc.mp hρ).1 hz1 (by positivity) (by linarith [(Set.mem_Icc.mp hρ).1])
            have h2 : 1 ≤ c * (R / 2) := by
              have : 2 / c ≤ R := by linarith
              have := mul_le_mul_of_nonneg_left this hc.le
              rw [mul_div_cancel₀ _ hc.ne'] at this
              linarith
            linarith
          have hbn := (hCneg (ρ * ‖z‖) hv1).2
          simp only [iteratedDeriv_zero, Nat.cast_zero, sub_zero, Real.rpow_neg_one] at hbn
          have hinv_le : (ρ * ‖z‖)⁻¹ ≤ (2 / c) * R⁻¹ := by
            have h1 : c * R / 2 ≤ ρ * ‖z‖ := by
              have := mul_le_mul (Set.mem_Icc.mp hρ).1 hz1 (by positivity) (by linarith [(Set.mem_Icc.mp hρ).1])
              linarith
            calc (ρ * ‖z‖)⁻¹ ≤ (c * R / 2)⁻¹ := inv_anti₀ (by positivity) h1
              _ = (2 / c) * R⁻¹ := by field_simp [hc.ne', hR_pos.ne']
          calc ‖F ρ‖ * ‖b_neg (ρ * ‖z‖) - ePhase (((d : ℝ) - 1) / 8)‖
              ≤ B_F * (C_neg * (ρ * ‖z‖)⁻¹) := mul_le_mul (hF_bdd ρ) hbn (norm_nonneg _) hBF_pos.le
            _ ≤ B_F * (C_neg * ((2 / c) * R⁻¹)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hinv_le hCneg_pos.le) hBF_pos.le
            _ = B_F * (2 * C_neg / c) * R⁻¹ := by ring
      _ = (C₀ - c) * (B_F * (2 * C_neg / c) * R⁻¹) := by
          rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le hcC.le]
      _ ≤ C₀ * B_F * (2 * C_neg / c) * R⁻¹ := by
          have : 0 ≤ B_F * (2 * C_neg / c) * R⁻¹ := by positivity
          nlinarith
  -- Bound 2: pos non-stationary term via 1D IBP on [c/2, C₀ + 1]
  have hbd_pos : ‖∫ ρ in Ioi (0 : ℝ), F ρ * (ePhase (((d : ℝ) - 1) / 8))⁻¹ *
        (ePhase ((T + ‖z‖) * ρ) * b_pos (ρ * ‖z‖))‖ ≤
      C₀ * (B_F * C_b0 + B_F * C_b1 / c) * R⁻¹ := by
    set a_lo : ℝ := c / 2
    set a_hi : ℝ := C₀ + 1
    have hI_eq : (∫ ρ in Ioi (0 : ℝ), F ρ * (ePhase (((d : ℝ) - 1) / 8))⁻¹ *
          (ePhase ((T + ‖z‖) * ρ) * b_pos (ρ * ‖z‖))) =
        (ePhase (((d : ℝ) - 1) / 8))⁻¹ *
          ∫ ρ in a_lo..a_hi, (F ρ * b_pos (ρ * ‖z‖)) * ePhase ((T + ‖z‖) * ρ) := by
      rw [intervalIntegral.integral_of_le (by dsimp only [a_lo, a_hi]; linarith),
          ← integral_const_mul]
      have h1 : (∫ ρ in Ioi (0 : ℝ), F ρ * (ePhase (((d : ℝ) - 1) / 8))⁻¹ *
            (ePhase ((T + ‖z‖) * ρ) * b_pos (ρ * ‖z‖))) =
          ∫ ρ : ℝ, F ρ * (ePhase (((d : ℝ) - 1) / 8))⁻¹ *
            (ePhase ((T + ‖z‖) * ρ) * b_pos (ρ * ‖z‖)) :=
        setIntegral_eq_integral_of_forall_compl_eq_zero fun ρ hρ => by
          have hnot : ρ ∉ Icc c C₀ := fun h => hρ (lt_of_lt_of_le hc h.1)
          simp [hF_zero_out ρ hnot]
      have h2 : (∫ ρ in Ioc a_lo a_hi, (ePhase (((d : ℝ) - 1) / 8))⁻¹ *
            ((F ρ * b_pos (ρ * ‖z‖)) * ePhase ((T + ‖z‖) * ρ))) =
          ∫ ρ : ℝ, (ePhase (((d : ℝ) - 1) / 8))⁻¹ *
            ((F ρ * b_pos (ρ * ‖z‖)) * ePhase ((T + ‖z‖) * ρ)) :=
        setIntegral_eq_integral_of_forall_compl_eq_zero fun ρ hρ => by
          have hnot : ρ ∉ Icc c C₀ := fun h => hρ ⟨by dsimp only [a_lo]; linarith [h.1],
            by dsimp only [a_hi]; linarith [h.2]⟩
          simp [hF_zero_out ρ hnot]
      rw [h1, h2]
      refine integral_congr_ae (Eventually.of_forall fun ρ => by dsimp only; ring)
    rw [hI_eq, norm_mul, norm_inv, norm_ePhase, inv_one, one_mul]
    set ωc : ℂ := 2 * (Real.pi : ℂ) * Complex.I * ((T + ‖z‖ : ℝ) : ℂ)
    have hTz_ge : R ≤ T + ‖z‖ := by linarith
    have hω_ne : ωc ≠ 0 := by
      dsimp only [ωc]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
        (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)
        (Complex.ofReal_ne_zero.mpr (by linarith))
    have hphase_deriv : ∀ ρ : ℝ,
        HasDerivAt (fun r : ℝ => ωc⁻¹ * ePhase ((T + ‖z‖) * r)) (ePhase ((T + ‖z‖) * ρ)) ρ := by
      intro ρ
      have h1 : HasDerivAt (fun r : ℝ => ωc * (r : ℂ)) ωc ρ := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := ρ)).const_mul ωc
      have h2 : HasDerivAt (fun r : ℝ => ePhase ((T + ‖z‖) * r)) (ωc * ePhase ((T + ‖z‖) * ρ)) ρ := by
        have heq : (fun r : ℝ => ePhase ((T + ‖z‖) * r)) = fun r : ℝ => Complex.exp (ωc * (r : ℂ)) := by
          funext r; unfold ePhase; dsimp only [ωc]; congr 1; push_cast; ring
        have hval : Complex.exp (ωc * (ρ : ℂ)) = ePhase ((T + ‖z‖) * ρ) := by
          unfold ePhase; dsimp only [ωc]; congr 1; push_cast; ring
        rw [heq, ← hval, mul_comm]; exact h1.cexp
      simpa [← mul_assoc, inv_mul_cancel₀ hω_ne] using h2.const_mul ωc⁻¹
    let G : ℝ → ℂ := fun ρ => F ρ * b_pos (ρ * ‖z‖)
    let G' : ℝ → ℂ := fun ρ => deriv F ρ * b_pos (ρ * ‖z‖) + F ρ * (deriv b_pos (ρ * ‖z‖) * (‖z‖ : ℂ))
    have hG_deriv : ∀ ρ ∈ uIcc a_lo a_hi, HasDerivAt G (G' ρ) ρ := by
      intro ρ hρ
      rw [Set.uIcc_of_le (by dsimp only [a_lo, a_hi]; linarith)] at hρ
      have hρ_pos : 0 < ρ := lt_of_lt_of_le (by dsimp only [a_lo]; positivity) hρ.1
      have hF_d : HasDerivAt F (deriv F ρ) ρ :=
        (hF_cd.differentiable (by simp)).differentiableAt.hasDerivAt
      have hbp_d : HasDerivAt (fun r : ℝ => b_pos (r * ‖z‖)) (deriv b_pos (ρ * ‖z‖) * (‖z‖ : ℂ)) ρ := by
        have hdiff_bp : DifferentiableAt ℝ b_pos (ρ * ‖z‖) :=
          (hbpos_cd.differentiableOn (by simp)).differentiableAt
            (isOpen_Ioi.mem_nhds (mul_pos hρ_pos hz_pos))
        have hlin : HasDerivAt (fun r : ℝ => r * ‖z‖) ‖z‖ ρ := by
          simpa using (hasDerivAt_id ρ).mul_const ‖z‖
        convert hdiff_bp.hasDerivAt.scomp ρ hlin using 1
        · rfl
        · rw [Complex.real_smul, mul_comm]
      exact hF_d.mul hbp_d
    have hG'_cont : ContinuousOn G' (uIcc a_lo a_hi) := by
      rw [Set.uIcc_of_le (by dsimp only [a_lo, a_hi]; linarith)]
      have hmap : MapsTo (fun r : ℝ => r * ‖z‖) (Icc a_lo a_hi) (Ioi (0 : ℝ)) := fun r hr =>
        mul_pos (lt_of_lt_of_le (by dsimp only [a_lo]; positivity) hr.1) hz_pos
      have hbp_c : ContinuousOn (fun r : ℝ => b_pos (r * ‖z‖)) (Icc a_lo a_hi) :=
        hbpos_cd.continuousOn.comp (continuous_id.mul continuous_const).continuousOn hmap
      have hbp_cd1 : ContDiffOn ℝ 1 b_pos (Ioi (0 : ℝ)) := hbpos_cd.of_le (by simp)
      have hbp'_c : ContinuousOn (fun r : ℝ => deriv b_pos (r * ‖z‖)) (Icc a_lo a_hi) :=
        ((hbp_cd1.deriv_of_isOpen (m := 0) isOpen_Ioi (by norm_num)).continuousOn).comp
          (continuous_id.mul continuous_const).continuousOn hmap
      exact (((contDiff_infty_iff_deriv.mp hF_cd).2.continuous.continuousOn).mul hbp_c).add
        (hF_cd.continuous.continuousOn.mul (hbp'_c.mul continuousOn_const))
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      hG_deriv (fun ρ _ => hphase_deriv ρ)
      hG'_cont.intervalIntegrable
      ((continuous_ePhase.comp (continuous_const.mul continuous_id)).intervalIntegrable a_lo a_hi)
    have hGa1 : G a_lo = 0 := by
      dsimp only [G]
      rw [hF_zero_out a_lo (fun h => by dsimp only [a_lo] at h; linarith [h.1]), zero_mul]
    have hGa2 : G a_hi = 0 := by
      dsimp only [G]
      rw [hF_zero_out a_hi (fun h => by dsimp only [a_hi] at h; linarith [h.2]), zero_mul]
    simp only [hGa1, hGa2, zero_mul, sub_zero] at hibp
    have hfact : (∫ ρ in a_lo..a_hi, G' ρ * (ωc⁻¹ * ePhase ((T + ‖z‖) * ρ))) =
        ωc⁻¹ * ∫ ρ in a_lo..a_hi, G' ρ * ePhase ((T + ‖z‖) * ρ) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun ρ _ => by ring
    rw [hfact] at hibp
    have hibp' : (∫ ρ in a_lo..a_hi, G ρ * ePhase ((T + ‖z‖) * ρ)) =
        -(ωc⁻¹ * ∫ ρ in a_lo..a_hi, G' ρ * ePhase ((T + ‖z‖) * ρ)) := by
      rw [hibp]; ring
    rw [hibp', norm_neg, norm_mul, norm_inv]
    have hω_norm : ‖ωc‖ = 2 * Real.pi * (T + ‖z‖) := by
      dsimp only [ωc]
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
          Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one,
          Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    have hω_inv_le : ‖ωc‖⁻¹ ≤ R⁻¹ := by
      rw [hω_norm]
      refine inv_anti₀ hR_pos ?_
      have := Real.two_le_pi
      nlinarith
    have hG'_zero_out : ∀ ρ : ℝ, ρ ∉ Icc c C₀ → G' ρ = 0 := by
      intro ρ hρ
      dsimp only [G']
      have hF0 : F ρ = 0 := hF_zero_out ρ hρ
      have hF'0 : deriv F ρ = 0 := by
        have hopen : (Icc c C₀)ᶜ ∈ nhds ρ := isClosed_Icc.isOpen_compl.mem_nhds hρ
        have hEq : F =ᶠ[nhds ρ] fun _ => (0 : ℂ) := by
          filter_upwards [hopen] with r hr; exact hF_zero_out r hr
        rw [Filter.EventuallyEq.deriv_eq hEq, deriv_const]
      rw [hF0, hF'0]; simp
    have hI2_le : ‖∫ ρ in a_lo..a_hi, G' ρ * ePhase ((T + ‖z‖) * ρ)‖ ≤
        C₀ * (B_F * C_b0 + B_F * C_b1 / c) := by
      rw [intervalIntegral.integral_of_le (by dsimp only [a_lo, a_hi]; linarith)]
      have hI2_eq : (∫ ρ in Ioc a_lo a_hi, G' ρ * ePhase ((T + ‖z‖) * ρ)) =
          ∫ ρ in Icc c C₀, G' ρ * ePhase ((T + ‖z‖) * ρ) := by
        have h1 : (∫ ρ in Ioc a_lo a_hi, G' ρ * ePhase ((T + ‖z‖) * ρ)) =
            ∫ ρ : ℝ, G' ρ * ePhase ((T + ‖z‖) * ρ) :=
          setIntegral_eq_integral_of_forall_compl_eq_zero fun ρ hρ => by
            have hnot : ρ ∉ Icc c C₀ := fun h => hρ ⟨by dsimp only [a_lo]; linarith [h.1],
              by dsimp only [a_hi]; linarith [h.2]⟩
            simp [hG'_zero_out ρ hnot]
        have h2 : (∫ ρ in Icc c C₀, G' ρ * ePhase ((T + ‖z‖) * ρ)) =
            ∫ ρ : ℝ, G' ρ * ePhase ((T + ‖z‖) * ρ) :=
          setIntegral_eq_integral_of_forall_compl_eq_zero fun ρ hρ => by simp [hG'_zero_out ρ hρ]
        rw [h1, h2]
      rw [hI2_eq]
      have hG'_Icc : ContinuousOn (fun ρ => G' ρ * ePhase ((T + ‖z‖) * ρ)) (Icc c C₀) :=
        (hG'_cont.mono (by
          rw [Set.uIcc_of_le (by dsimp only [a_lo, a_hi]; linarith)]
          exact fun ρ hρ => ⟨by dsimp only [a_lo]; linarith [hρ.1],
            by dsimp only [a_hi]; linarith [hρ.2]⟩)).mul
          (continuous_ePhase.comp (continuous_const.mul continuous_id)).continuousOn
      calc ‖∫ ρ in Icc c C₀, G' ρ * ePhase ((T + ‖z‖) * ρ)‖
          ≤ ∫ ρ in Icc c C₀, ‖G' ρ * ePhase ((T + ‖z‖) * ρ)‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ _ρ in Icc c C₀, (B_F * C_b0 + B_F * C_b1 / c) := by
            refine setIntegral_mono_on hG'_Icc.norm.integrableOn_Icc
              (integrableOn_const (by simp)) measurableSet_Icc fun ρ hρ => ?_
            rw [norm_mul, norm_ePhase, mul_one]
            have hρ_pos : 0 < ρ := lt_of_lt_of_le hc hρ.1
            have hb0 := (hCb0 (ρ * ‖z‖) (mul_pos hρ_pos hz_pos)).1
            simp only [iteratedDeriv_zero, Nat.cast_zero, neg_zero, Real.rpow_zero, mul_one] at hb0
            have hb1 := (hCb1 (ρ * ‖z‖) (mul_pos hρ_pos hz_pos)).1
            simp only [iteratedDeriv_one, Nat.cast_one, Real.rpow_neg_one] at hb1
            have ht1 : ‖deriv F ρ * b_pos (ρ * ‖z‖)‖ ≤ B_F * C_b0 := by
              rw [norm_mul]; exact mul_le_mul (hF'_bdd ρ) hb0 (norm_nonneg _) hBF_pos.le
            have ht2 : ‖F ρ * (deriv b_pos (ρ * ‖z‖) * (‖z‖ : ℂ))‖ ≤ B_F * C_b1 / c := by
              rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hz_pos.le]
              have h1 : ‖deriv b_pos (ρ * ‖z‖)‖ * ‖z‖ ≤ C_b1 / c := by
                calc ‖deriv b_pos (ρ * ‖z‖)‖ * ‖z‖
                    ≤ (C_b1 * (ρ * ‖z‖)⁻¹) * ‖z‖ := mul_le_mul_of_nonneg_right hb1 hz_pos.le
                  _ = C_b1 / ρ := by field_simp [hρ_pos.ne', hz_pos.ne']
                  _ ≤ C_b1 / c := div_le_div_of_nonneg_left hCb1_pos.le hc hρ.1
              calc ‖F ρ‖ * (‖deriv b_pos (ρ * ‖z‖)‖ * ‖z‖)
                  ≤ B_F * (C_b1 / c) := mul_le_mul (hF_bdd ρ) h1 (by positivity) hBF_pos.le
                _ = B_F * C_b1 / c := by ring
            exact (norm_add_le _ _).trans (add_le_add ht1 ht2)
        _ = (C₀ - c) * (B_F * C_b0 + B_F * C_b1 / c) := by
            rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le hcC.le]
        _ ≤ C₀ * (B_F * C_b0 + B_F * C_b1 / c) := by
            have : 0 ≤ B_F * C_b0 + B_F * C_b1 / c := by positivity
            nlinarith
    calc ‖ωc‖⁻¹ * ‖∫ ρ in a_lo..a_hi, G' ρ * ePhase ((T + ‖z‖) * ρ)‖
        ≤ R⁻¹ * (C₀ * (B_F * C_b0 + B_F * C_b1 / c)) :=
          mul_le_mul hω_inv_le hI2_le (norm_nonneg _) (by positivity)
      _ = C₀ * (B_F * C_b0 + B_F * C_b1 / c) * R⁻¹ := by ring
  -- Combine Bound 1 + Bound 2 with ‖z‖^{-s} ≤ 2^s * R^{-s}
  rw [hdiff_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hz_pos.le _)]
  have hzs_le : ‖z‖ ^ (-sDecay d) ≤ (2 : ℝ) ^ sDecay d * R ^ (-sDecay d) := by
    have h1 : ‖z‖ ^ (-sDecay d) ≤ (R / 2) ^ (-sDecay d) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hz1 (neg_nonpos.mpr (sDecay_pos hd).le)
    have h2 : (R / 2) ^ (-sDecay d) = (2 : ℝ) ^ sDecay d * R ^ (-sDecay d) := by
      rw [div_eq_mul_inv, Real.mul_rpow hR_pos.le (by positivity),
          Real.rpow_neg (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹),
          Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2), inv_inv]
      ring
    linarith
  have hsum_le : ‖(∫ ρ in Ioi (0 : ℝ), F ρ * (ePhase (((d : ℝ) - 1) / 8))⁻¹ *
          (ePhase ((T - ‖z‖) * ρ) * (b_neg (ρ * ‖z‖) - ePhase (((d : ℝ) - 1) / 8)))) +
        (∫ ρ in Ioi (0 : ℝ), F ρ * (ePhase (((d : ℝ) - 1) / 8))⁻¹ *
          (ePhase ((T + ‖z‖) * ρ) * b_pos (ρ * ‖z‖)))‖ ≤
      (C₀ * B_F * (2 * C_neg / c) + C₀ * (B_F * C_b0 + B_F * C_b1 / c)) * R⁻¹ := by
    calc _ ≤ _ := norm_add_le _ _
      _ ≤ _ := add_le_add hbd_neg hbd_pos
      _ = _ := by ring
  have hrpow_s1 : R ^ (-sDecay d) * R⁻¹ = R ^ (-sDecay d - 1) := by
    rw [sub_eq_add_neg, Real.rpow_add hR_pos, Real.rpow_neg_one]
  calc ‖z‖ ^ (-sDecay d) * _
      ≤ ((2 : ℝ) ^ sDecay d * R ^ (-sDecay d)) *
          ((C₀ * B_F * (2 * C_neg / c) + C₀ * (B_F * C_b0 + B_F * C_b1 / c)) * R⁻¹) :=
        mul_le_mul hzs_le hsum_le (norm_nonneg _) (by positivity)
    _ = ((2 : ℝ) ^ sDecay d *
          (C₀ * B_F * (2 * C_neg / c) + C₀ * (B_F * C_b0 + B_F * C_b1 / c))) * R ^ (-sDecay d - 1) := by
        rw [← hrpow_s1]; ring
    _ ≤ C_K * R ^ (-sDecay d - 1) :=
        mul_le_mul_of_nonneg_right (by dsimp only [C_K]; linarith) (Real.rpow_nonneg hR_pos.le _)

private lemma dualExtOp_waveConv_error {d : ℕ} (hd : 3 ≤ d)
    (hSig : SigmaExpansionProp d)
    (φ : SchwartzMap ℝ ℂ) (c C₀ : ℝ) (hc : 0 < c) (hcC : c < C₀)
    (hsupp : ∀ ρ : ℝ, (∫ t : ℝ, φ t * ePhase (-(t * ρ))) ≠ 0 → ρ ∈ Icc c C₀)
    (C_scale : ℝ) (hCs1 : 100 ≤ C_scale) (hCs2 : 2 / c + 2 ≤ C_scale) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (Z : ℝ) (g : Metric.sphere (0 : Space d) 1 × ℝ → ℂ),
        2 ≤ Z →
        AEStronglyMeasurable g ((volume : Measure (Space d)).toSphere.prod volume) →
        eLpNorm g (ENNReal.ofReal (qCrit d))
          ((volume : Measure (Space d)).toSphere.prod volume) ≠ ⊤ →
        let R := (C_scale * Z) ^ (4 * d + 10)
        let g_in := Set.indicator {z : Metric.sphere (0 : Space d) 1 × ℝ | |z.2| ≤ 5 * Z} g
        let f : Space d → ℂ := fun x => if hx : x = 0 then 0 else g_in (unitDir x hx, ‖x‖ - R)
        let errTerm : Param d → ℂ := fun P =>
          dualExtOp (fun t => φ t) g_in P -
            (((R ^ (-sDecay d) : ℝ) : ℂ)) * waveConvOp d (etaMultiplier d φ) f (P.1, R + P.2)
        AEStronglyMeasurable errTerm ((volume.prod volume).restrict (paramBall 0 Z)) ∧
        eLpNorm errTerm (ENNReal.ofReal (qCrit d))
            ((volume.prod volume).restrict (paramBall 0 Z)) ≤
          ENNReal.ofReal C *
            eLpNorm g (ENNReal.ofReal (qCrit d))
              ((volume : Measure (Space d)).toSphere.prod volume) := by
  haveI : Nontrivial (Space d) := nontrivial_space hd
  set σ : Measure (Metric.sphere (0 : Space d) 1) := (volume : Measure (Space d)).toSphere
  set μ : Measure (Metric.sphere (0 : Space d) 1 × ℝ) := σ.prod volume
  set η : Space d → ℂ := etaMultiplier d φ
  obtain ⟨hη_cd, hη_cs, _⟩ := etaMultiplier_smooth_compact_away_zero hd φ c C₀ hc hcC hsupp
  have hη_int : Integrable η volume := hη_cd.continuous.integrable_of_hasCompactSupport hη_cs
  set M_η : ℝ := ∫ ξ : Space d, ‖η ξ‖
  have hMη_nn : 0 ≤ M_η := integral_nonneg fun _ => norm_nonneg _
  obtain ⟨C_K, hCK_pos, hCK⟩ := waveKernel_asymp hd hSig φ c C₀ hc hcC hsupp
  obtain ⟨M_φ0, hMφ0⟩ := φ.decay' 0 0
  obtain ⟨M_φ1, hMφ1⟩ := φ.decay' 0 1
  set B_φ : ℝ := max (max M_φ0 M_φ1) 1
  have hBφ_pos : 0 < B_φ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hφ_bdd : ∀ t : ℝ, ‖φ t‖ ≤ B_φ := fun t => by
    have := hMφ0 t
    simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at this
    change ‖φ t‖ ≤ M_φ0 at this
    exact this.trans ((le_max_left _ _).trans (le_max_left _ _))
  have hφ'_bdd : ∀ t : ℝ, ‖deriv φ t‖ ≤ B_φ := fun t => by
    have := hMφ1 t
    simp only [pow_zero, one_mul, norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_one] at this
    change ‖deriv φ t‖ ≤ M_φ1 at this
    exact this.trans ((le_max_right _ _).trans (le_max_left _ _))
  set V_s : ℝ≥0∞ := σ Set.univ
  have hVs_lt : V_s < ⊤ := toSphere_univ_lt_top d
  set V_b : ℝ≥0∞ := volume (Metric.closedBall (0 : Space d) 1)
  have hVb_lt : V_b < ⊤ := measure_closedBall_lt_top
  have hp0 : 0 < pCrit d := pCrit_pos hd
  have hp1 : 1 < pCrit d := one_lt_pCrit hd
  have hq0 : 0 < qCrit d := qCrit_pos hd
  have hq1 : 1 < qCrit d := one_lt_qCrit hd
  set C_amp : ℝ := ((d - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (d - 1) * 22
  set C_ker : ℝ := (2 : ℝ) ^ (d - 1) * C_K + C_amp * B_φ + B_φ
  set C_tot : ℝ := C_ker * (10 * V_s.toReal) ^ (1 / pCrit d) * (2 * V_b.toReal) ^ (1 / qCrit d) + 1
  refine ⟨C_tot, by positivity, fun Z g hZ hg_meas hg_fin => ?_⟩
  set R : ℝ := (C_scale * Z) ^ (4 * d + 10)
  have hCZ : 200 ≤ C_scale * Z := by nlinarith
  have hR_ge_CZ : C_scale * Z ≤ R := by
    dsimp only [R]
    calc C_scale * Z = (C_scale * Z) ^ 1 := (pow_one _).symm
      _ ≤ (C_scale * Z) ^ (4 * d + 10) := pow_le_pow_right₀ (by linarith) (by omega)
  have hR_ge100 : 100 * Z ≤ R := by nlinarith
  have hR_ge_c : 2 / c + 2 ≤ R := by nlinarith
  have hR_pos : 0 < R := by linarith
  set S_in : Set (Metric.sphere (0 : Space d) 1 × ℝ) := {z | |z.2| ≤ 5 * Z}
  have hSin_meas : MeasurableSet S_in :=
    (isClosed_le (continuous_abs.comp continuous_snd) continuous_const).measurableSet
  set g_in := S_in.indicator g
  have hgin_meas : AEStronglyMeasurable g_in μ := hg_meas.indicator hSin_meas
  have hgin_le : eLpNorm g_in (ENNReal.ofReal (qCrit d)) μ ≤ eLpNorm g (ENNReal.ofReal (qCrit d)) μ :=
    eLpNorm_mono_eNorm hgin_meas fun z => by by_cases hz : z ∈ S_in <;> simp [g_in, Set.indicator_apply, hz]
  have hgin_fin : eLpNorm g_in (ENNReal.ofReal (qCrit d)) μ ≠ ⊤ := ne_top_of_le_ne_top hg_fin hgin_le
  set f : Space d → ℂ := fun x => if hx : x = 0 then 0 else g_in (unitDir x hx, ‖x‖ - R)
  set mainTerm : Param d → ℂ := fun P =>
    (((R ^ (-sDecay d) : ℝ) : ℂ)) * waveConvOp d η f (P.1, R + P.2)
  set errTerm : Param d → ℂ := fun P => dualExtOp (fun t => φ t) g_in P - mainTerm P
  -- Integrability of g_in on μ (since g_in is supported on S_in of finite measure 10 * Z * V_s)
  have hgin_int : Integrable g_in μ := by
    refine ⟨hgin_meas, ?_⟩
    have hSin_vol : μ S_in = V_s * ENNReal.ofReal (10 * Z) := by
      have hS_eq : S_in = Set.univ ×ˢ Icc (-(5 * Z)) (5 * Z) := by
        ext ⟨u, s⟩; simp [S_in, abs_le]
      rw [hS_eq, Measure.prod_prod, Real.volume_Icc, show 5 * Z - -(5 * Z) = 10 * Z by ring]
    have hrest : ∫⁻ z, ‖g_in z‖ₑ ∂μ = ∫⁻ z in S_in, ‖g_in z‖ₑ ∂μ := by
      symm; rw [← lintegral_indicator hSin_meas]
      refine lintegral_congr fun z => by by_cases hz : z ∈ S_in <;> simp [g_in, Set.indicator_apply, hz]
    change (∫⁻ z, ‖g_in z‖ₑ ∂μ) < ⊤
    rw [hrest]
    have hpq : (qCrit d).HolderConjugate (pCrit d) := (pCrit_holderConjugate_qCrit hd).symm
    have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq (μ.restrict S_in) hpq
      hgin_meas.restrict.eNorm (g := fun _ => (1 : ℝ≥0∞)) measurable_const.aemeasurable
    have h1 : (∫⁻ z in S_in, ‖g_in z‖ₑ ∂μ) ≤
        eLpNorm g (ENNReal.ofReal (qCrit d)) μ * (μ S_in) ^ (1 / pCrit d) := by
      have hq_ne0 : ENNReal.ofReal (qCrit d) ≠ 0 := (ENNReal.ofReal_pos.mpr hq0).ne'
      have hq_netop : ENNReal.ofReal (qCrit d) ≠ ⊤ := ENNReal.ofReal_ne_top
      have h2 : (∫⁻ z in S_in, ‖g_in z‖ₑ ^ qCrit d ∂μ) ^ (1 / qCrit d) ≤
          eLpNorm g (ENNReal.ofReal (qCrit d)) μ := by
        refine le_trans ?_ hgin_le
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq_ne0 hq_netop hgin_meas,
            ENNReal.toReal_ofReal hq0.le]
        exact ENNReal.rpow_le_rpow (setLIntegral_le_lintegral _ _) (by positivity)
      exact (by simpa using hH : (∫⁻ z in S_in, ‖g_in z‖ₑ ∂μ) ≤ _).trans (mul_le_mul' h2 le_rfl)
    exact lt_of_le_of_lt h1
      (ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr hg_fin)
        (ENNReal.rpow_lt_top_of_nonneg (by positivity)
          (by rw [hSin_vol]; exact ENNReal.mul_ne_top hVs_lt.ne ENNReal.ofReal_ne_top)))
  -- f is integrable via polar_lintegral_eq and mainTerm is continuous
  have hf_int : Integrable f volume := by
    have hf_meas : AEStronglyMeasurable f volume :=
      polar_aestronglyMeasurable_of_sphere hd R hgin_meas
    refine ⟨hf_meas, ?_⟩
    change (∫⁻ x : Space d, ‖f x‖ₑ) < ⊤
    rw [polar_lintegral_eq hd _ hf_meas.eNorm]
    have hinner : ∀ u : Metric.sphere (0 : Space d) 1,
        (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (d - 1)) * ‖f (r • (u : Space d))‖ₑ) ≤
          ENNReal.ofReal ((2 * R) ^ (d - 1)) * (∫⁻ s : ℝ, ‖g_in (u, s)‖ₑ) := by
      intro u
      have hu : ‖(u : Space d)‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using u.2
      have hpt : ∀ r ∈ Ioi (0 : ℝ),
          ENNReal.ofReal (r ^ (d - 1)) * ‖f (r • (u : Space d))‖ₑ ≤
            ENNReal.ofReal ((2 * R) ^ (d - 1)) * ‖g_in (u, r - R)‖ₑ := by
        intro r hr
        have hr0 : 0 < r := hr
        have hne : r • (u : Space d) ≠ 0 := by
          intro h0; have : ‖r • (u : Space d)‖ = 0 := by rw [h0, norm_zero]
          rw [norm_smul, Real.norm_of_nonneg hr0.le, hu, mul_one] at this; linarith
        have hnorm_ru : ‖r • (u : Space d)‖ = r := by
          rw [norm_smul, Real.norm_of_nonneg hr0.le, hu, mul_one]
        have hunit : unitDir (r • (u : Space d)) hne = u := by
          ext; simp only [unitDir, hnorm_ru, smul_smul, inv_mul_cancel₀ hr0.ne', one_smul]
        have hfval : f (r • (u : Space d)) = g_in (u, r - R) := by
          dsimp only [f]; rw [dif_neg hne, hunit, hnorm_ru]
        rw [hfval]
        by_cases hin : |r - R| ≤ 5 * Z
        · refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
          exact pow_le_pow_left₀ hr0.le (by linarith [(abs_le.mp hin).2]) (d - 1)
        · have h0 : g_in (u, r - R) = 0 := Set.indicator_of_notMem hin g
          rw [h0, eNorm_zero, mul_zero]; exact zero_le
      calc ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (d - 1)) * ‖f (r • (u : Space d))‖ₑ
          ≤ ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal ((2 * R) ^ (d - 1)) * ‖g_in (u, r - R)‖ₑ :=
            setLIntegral_mono_ae' measurableSet_Ioi (Eventually.of_forall hpt)
        _ ≤ ∫⁻ r : ℝ, ENNReal.ofReal ((2 * R) ^ (d - 1)) * ‖g_in (u, r - R)‖ₑ :=
            setLIntegral_le_lintegral _ _
        _ = ENNReal.ofReal ((2 * R) ^ (d - 1)) * ∫⁻ r : ℝ, ‖g_in (u, r - R)‖ₑ :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ = ENNReal.ofReal ((2 * R) ^ (d - 1)) * ∫⁻ s : ℝ, ‖g_in (u, s)‖ₑ := by
            congr 1; exact lintegral_sub_right_eq_self (fun s : ℝ => ‖g_in (u, s)‖ₑ) R
    calc ∫⁻ u, (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (d - 1)) * ‖f (r • (u : Space d))‖ₑ) ∂σ
        ≤ ∫⁻ u, (ENNReal.ofReal ((2 * R) ^ (d - 1)) * (∫⁻ s : ℝ, ‖g_in (u, s)‖ₑ)) ∂σ :=
          lintegral_mono hinner
      _ = ENNReal.ofReal ((2 * R) ^ (d - 1)) * ∫⁻ z, ‖g_in z‖ₑ ∂μ := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_prod _ hgin_meas.eNorm]
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hgin_int.2
  have hmain_cont : Continuous mainTerm := by
    refine continuous_const.mul ?_
    unfold waveConvOp
    refine continuous_of_dominated (bound := fun x : Space d => M_η * ‖f x‖) ?_ ?_
      (hf_int.norm.const_mul M_η) ?_
    · intro P
      exact (((continuous_waveKernel hη_cd.continuous hη_int).comp
        (continuous_const.prodMk (continuous_const.sub continuous_id))).aestronglyMeasurable).mul
        hf_int.aestronglyMeasurable
    · intro P
      exact Eventually.of_forall fun x => by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_right (waveKernel_norm_le hη_int _ _) (norm_nonneg _)
    · exact Eventually.of_forall fun x =>
        ((continuous_waveKernel hη_cd.continuous hη_int).comp
          ((continuous_const.add continuous_snd).prodMk (continuous_fst.sub continuous_const))).mul
          continuous_const
  have herr_meas : AEStronglyMeasurable errTerm ((volume.prod volume).restrict (paramBall 0 Z)) :=
    (dualExtOp_aestronglyMeasurable hd φ hgin_meas hgin_fin (paramBall 0 Z)).sub
      hmain_cont.aestronglyMeasurable
  refine ⟨herr_meas, ?_⟩
  -- Pointwise bound on errTerm P for P ∈ paramBall 0 Z
  have hpt_err : ∀ P ∈ paramBall (0 : Param d) Z,
      ‖errTerm P‖ₑ ≤ ENNReal.ofReal (C_ker * (Z ^ 2 / R) * (10 * Z * V_s.toReal) ^ (1 / pCrit d)) *
        eLpNorm g (ENNReal.ofReal (qCrit d)) μ := by
    intro P hP
    have hPnorm : euclidParamNorm P < Z := by simpa [paramBall] using hP
    have hy : ‖P.1‖ ≤ Z := le_trans (norm_fst_le_euclidParamNorm P) hPnorm.le
    have hr : |P.2| ≤ Z := le_trans (abs_snd_le_euclidParamNorm P) hPnorm.le
    have hT1 : R / 2 ≤ R + P.2 := by linarith [(abs_le.mp hr).1]
    have hT2 : R + P.2 ≤ 2 * R := by linarith [(abs_le.mp hr).2]
    -- Rewrite mainTerm P as an integral over μ = σ × vol via polar_integral_eq
    have hmain_pol : mainTerm P =
        ∫ z : Metric.sphere (0 : Space d) 1 × ℝ,
          (((R ^ (-sDecay d) * (R + z.2) ^ (d - 1) : ℝ) : ℂ)) *
            waveKernel d η (R + P.2) (P.1 - (R + z.2) • (z.1 : Space d)) * g_in z ∂μ := by
      have hconv_int : Integrable (fun x : Space d => waveKernel d η (R + P.2) (P.1 - x) * f x) volume :=
        (hf_int.norm.const_mul M_η).mono'
          ((((continuous_waveKernel hη_cd.continuous hη_int).comp
            (continuous_const.prodMk (continuous_const.sub continuous_id))).aestronglyMeasurable).mul
            hf_int.aestronglyMeasurable)
          (Eventually.of_forall fun x => by
            rw [norm_mul]; exact mul_le_mul_of_nonneg_right (waveKernel_norm_le hη_int _ _) (norm_nonneg _))
      have hpol_P := polar_integral_eq hd _ hconv_int
      have hprod_rhs_int : Integrable (fun z : Metric.sphere (0 : Space d) 1 × ℝ =>
          (((R ^ (-sDecay d) * (R + z.2) ^ (d - 1) : ℝ) : ℂ)) *
            waveKernel d η (R + P.2) (P.1 - (R + z.2) • (z.1 : Space d)) * g_in z) μ := by
        have hkc : Continuous (fun z : Metric.sphere (0 : Space d) 1 × ℝ =>
            (((R ^ (-sDecay d) * (R + z.2) ^ (d - 1) : ℝ) : ℂ)) *
              waveKernel d η (R + P.2) (P.1 - (R + z.2) • (z.1 : Space d))) :=
          (Complex.continuous_ofReal.comp
            (continuous_const.mul ((continuous_const.add continuous_snd).pow (d - 1)))).mul
            ((continuous_waveKernel hη_cd.continuous hη_int).comp
              (continuous_const.prodMk
                (continuous_const.sub
                  ((continuous_const.add continuous_snd).smul (continuous_subtypeVal.comp continuous_fst)))))
        refine (hgin_int.norm.const_mul (R ^ (-sDecay d) * (2 * R) ^ (d - 1) * M_η)).mono'
          (hkc.aestronglyMeasurable.mul hgin_meas) (Eventually.of_forall fun z => ?_)
        by_cases hz : |z.2| ≤ 5 * Z
        · rw [norm_mul, norm_mul, Complex.norm_real,
              Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hR_pos.le _)
                (pow_nonneg (by linarith [(abs_le.mp hz).1]) _))]
          have h1 : (R + z.2) ^ (d - 1) ≤ (2 * R) ^ (d - 1) :=
            pow_le_pow_left₀ (by linarith [(abs_le.mp hz).1]) (by linarith [(abs_le.mp hz).2]) (d - 1)
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul (mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hR_pos.le _))
              (waveKernel_norm_le hη_int _ _) (norm_nonneg _) (by positivity))
            (norm_nonneg _)
        · have h0 : g_in z = 0 := Set.indicator_of_notMem hz g
          rw [h0, mul_zero, norm_zero, mul_zero]
      rw [integral_prod _ hprod_rhs_int]
      dsimp only [mainTerm]; unfold waveConvOp
      rw [hpol_P, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun u => ?_)
      dsimp only
      have hu : ‖(u : Space d)‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using u.2
      rw [← integral_const_mul]
      have hshift := integral_add_right_eq_self (μ := (volume : Measure ℝ))
        (fun s : ℝ => (((R ^ (-sDecay d) * (R + s) ^ (d - 1) : ℝ) : ℂ)) *
          waveKernel d η (R + P.2) (P.1 - (R + s) • (u : Space d)) * g_in (u, s)) (-R)
      have hIoi_eq : (∫ r in Ioi (0 : ℝ),
            (((R ^ (-sDecay d) : ℝ) : ℂ)) *
              (((r ^ (d - 1) : ℝ) : ℂ) * (waveKernel d η (R + P.2) (P.1 - r • (u : Space d)) *
                f (r • (u : Space d))))) =
          ∫ r : ℝ,
            (((R ^ (-sDecay d) * r ^ (d - 1) : ℝ) : ℂ)) *
              waveKernel d η (R + P.2) (P.1 - r • (u : Space d)) * g_in (u, r - R) := by
        have h1 : (∫ r in Ioi (0 : ℝ),
              (((R ^ (-sDecay d) : ℝ) : ℂ)) *
                (((r ^ (d - 1) : ℝ) : ℂ) * (waveKernel d η (R + P.2) (P.1 - r • (u : Space d)) *
                  f (r • (u : Space d))))) =
            ∫ r in Ioi (0 : ℝ),
              (((R ^ (-sDecay d) * r ^ (d - 1) : ℝ) : ℂ)) *
                waveKernel d η (R + P.2) (P.1 - r • (u : Space d)) * g_in (u, r - R) := by
          refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
          have hr0 : 0 < r := hr
          have hne : r • (u : Space d) ≠ 0 := by
            intro h0; have : ‖r • (u : Space d)‖ = 0 := by rw [h0, norm_zero]
            rw [norm_smul, Real.norm_of_nonneg hr0.le, hu, mul_one] at this; linarith
          have hnorm_ru : ‖r • (u : Space d)‖ = r := by
            rw [norm_smul, Real.norm_of_nonneg hr0.le, hu, mul_one]
          have hunit : unitDir (r • (u : Space d)) hne = u := by
            ext; simp only [unitDir, hnorm_ru, smul_smul, inv_mul_cancel₀ hr0.ne', one_smul]
          have hfval : f (r • (u : Space d)) = g_in (u, r - R) := by
            dsimp only [f]; rw [dif_neg hne, hunit, hnorm_ru]
          rw [hfval, Complex.ofReal_mul]; ring
        rw [h1]
        refine setIntegral_eq_integral_of_forall_compl_eq_zero fun r hr => ?_
        have hr_le : r ≤ 0 := not_lt.mp hr
        have hnot : ¬(|r - R| ≤ 5 * Z) := by
          rw [abs_of_neg (by linarith)]; linarith
        have h0 : g_in (u, r - R) = 0 := Set.indicator_of_notMem hnot g
        rw [h0, mul_zero]
      rw [hIoi_eq, ← hshift]
      refine integral_congr_ae (Eventually.of_forall fun r => ?_)
      dsimp only
      have harg : R + (r + -R) = r := by ring
      have harg2 : r + -R = r - R := by ring
      rw [harg, harg2]
    -- Subtract dualExtOp φ g_in P and mainTerm P
    have herr_int_eq : errTerm P =
        ∫ z : Metric.sphere (0 : Space d) 1 × ℝ,
          (φ (piProj (z.1 : Space d) P - z.2) -
            (((R ^ (-sDecay d) * (R + z.2) ^ (d - 1) : ℝ) : ℂ)) *
              waveKernel d η (R + P.2) (P.1 - (R + z.2) • (z.1 : Space d))) * g_in z ∂μ := by
      dsimp only [errTerm]
      rw [dualExtOp_eq_prod_integral hd φ hgin_meas hgin_fin P, hmain_pol]
      have h1 := dualExtOp_prod_integrable hd φ hgin_meas hgin_fin P
      have h2 : Integrable (fun z : Metric.sphere (0 : Space d) 1 × ℝ =>
          (((R ^ (-sDecay d) * (R + z.2) ^ (d - 1) : ℝ) : ℂ)) *
            waveKernel d η (R + P.2) (P.1 - (R + z.2) • (z.1 : Space d)) * g_in z) μ := by
        have hkc : Continuous (fun z : Metric.sphere (0 : Space d) 1 × ℝ =>
            (((R ^ (-sDecay d) * (R + z.2) ^ (d - 1) : ℝ) : ℂ)) *
              waveKernel d η (R + P.2) (P.1 - (R + z.2) • (z.1 : Space d))) :=
          (Complex.continuous_ofReal.comp
            (continuous_const.mul ((continuous_const.add continuous_snd).pow (d - 1)))).mul
            ((continuous_waveKernel hη_cd.continuous hη_int).comp
              (continuous_const.prodMk
                (continuous_const.sub
                  ((continuous_const.add continuous_snd).smul (continuous_subtypeVal.comp continuous_fst)))))
        refine (hgin_int.norm.const_mul (R ^ (-sDecay d) * (2 * R) ^ (d - 1) * M_η)).mono'
          (hkc.aestronglyMeasurable.mul hgin_meas) (Eventually.of_forall fun z => ?_)
        by_cases hz : |z.2| ≤ 5 * Z
        · rw [norm_mul, norm_mul, Complex.norm_real,
              Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hR_pos.le _)
                (pow_nonneg (by linarith [(abs_le.mp hz).1]) _))]
          have hle : (R + z.2) ^ (d - 1) ≤ (2 * R) ^ (d - 1) :=
            pow_le_pow_left₀ (by linarith [(abs_le.mp hz).1]) (by linarith [(abs_le.mp hz).2]) (d - 1)
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul (mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg hR_pos.le _))
              (waveKernel_norm_le hη_int _ _) (norm_nonneg _) (by positivity))
            (norm_nonneg _)
        · have h0 : g_in z = 0 := Set.indicator_of_notMem hz g
          rw [h0, mul_zero, norm_zero, mul_zero]
      rw [← integral_sub h1 h2]
      refine integral_congr_ae (Eventually.of_forall fun z => by dsimp only; ring)
    -- Kernel difference bound ≤ C_ker * (Z^2 / R) for |z.2| ≤ 5 * Z
    have hker_diff : ∀ z : Metric.sphere (0 : Space d) 1 × ℝ, |z.2| ≤ 5 * Z →
        ‖φ (piProj (z.1 : Space d) P - z.2) -
          (((R ^ (-sDecay d) * (R + z.2) ^ (d - 1) : ℝ) : ℂ)) *
            waveKernel d η (R + P.2) (P.1 - (R + z.2) • (z.1 : Space d))‖ ≤
          C_ker * (Z ^ 2 / R) := by
      intro z hz
      have hu : ‖(z.1 : Space d)‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using z.1.2
      have hdist := dist_shell_phase_approx hu hy hz hZ hR_ge100
      have hamp := amplitude_approx hd hu hy hz hZ hR_ge100
      set w : Space d := P.1 - (R + z.2) • (z.1 : Space d)
      have hwk := hCK R (R + P.2) w hR_ge_c hT1 hT2 hdist.2.2.1 hdist.2.2.2
      have hRs_pos : 0 < R + z.2 := by linarith [(abs_le.mp hz).1]
      have hRs_le : R + z.2 ≤ 2 * R := by linarith [(abs_le.mp hz).2]
      -- Triangle inequality with 3 terms:
      -- (1) kernel asymp error
      have ht1 : ‖(((R ^ (-sDecay d) * (R + z.2) ^ (d - 1) : ℝ) : ℂ)) *
          (waveKernel d η (R + P.2) w - (((‖w‖ ^ (-sDecay d) : ℝ) : ℂ)) * φ (R + P.2 - ‖w‖))‖ ≤
          (2 : ℝ) ^ (d - 1) * C_K * (Z ^ 2 / R) := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        have hpow_R : R ^ (-sDecay d) * (2 * R) ^ (d - 1) * R ^ (-sDecay d - 1) =
            (2 : ℝ) ^ (d - 1) * R⁻¹ := by
          rw [mul_pow, ← Real.rpow_natCast R (d - 1)]
          have h2s : ((d - 1 : ℕ) : ℝ) = sDecay d + sDecay d := by
            rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]; unfold sDecay; ring
          rw [h2s, sub_eq_add_neg, Real.rpow_add hR_pos (-sDecay d) (-1),
              Real.rpow_neg_one R, Real.rpow_add hR_pos]
          have h1 : R ^ (-sDecay d) * R ^ sDecay d = 1 := by
            rw [← Real.rpow_add hR_pos, neg_add_cancel, Real.rpow_zero]
          calc R ^ (-sDecay d) * ((2 : ℝ) ^ (d - 1) * (R ^ sDecay d * R ^ sDecay d)) *
                  (R ^ (-sDecay d) * R⁻¹)
              = (2 : ℝ) ^ (d - 1) * (R ^ (-sDecay d) * R ^ sDecay d) *
                  (R ^ (-sDecay d) * R ^ sDecay d) * R⁻¹ := by ring
            _ = (2 : ℝ) ^ (d - 1) * R⁻¹ := by rw [h1]; ring
        have hZ2 : (1 : ℝ) ≤ Z ^ 2 := by nlinarith
        calc R ^ (-sDecay d) * (R + z.2) ^ (d - 1) *
                ‖waveKernel d η (R + P.2) w - (((‖w‖ ^ (-sDecay d) : ℝ) : ℂ)) * φ (R + P.2 - ‖w‖)‖
            ≤ R ^ (-sDecay d) * (2 * R) ^ (d - 1) * (C_K * R ^ (-sDecay d - 1)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ hRs_pos.le hRs_le (d - 1)) (Real.rpow_nonneg hR_pos.le _))
                hwk (norm_nonneg _) (by positivity)
          _ = C_K * (R ^ (-sDecay d) * (2 * R) ^ (d - 1) * R ^ (-sDecay d - 1)) := by ring
          _ = (2 : ℝ) ^ (d - 1) * C_K * R⁻¹ := by rw [hpow_R]; ring
          _ ≤ (2 : ℝ) ^ (d - 1) * C_K * (Z ^ 2 / R) := by
              rw [div_eq_mul_inv]
              have : 0 ≤ (2 : ℝ) ^ (d - 1) * C_K * R⁻¹ := by positivity
              nlinarith
      -- (2) amplitude error
      have ht2 : ‖(((R ^ (-sDecay d) * ‖w‖ ^ (-sDecay d) * (R + z.2) ^ (d - 1) - 1 : ℝ) : ℂ)) *
          φ (R + P.2 - ‖w‖)‖ ≤ C_amp * B_φ * (Z ^ 2 / R) := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have hZle : Z ≤ Z ^ 2 := by nlinarith
        calc |R ^ (-sDecay d) * ‖w‖ ^ (-sDecay d) * (R + z.2) ^ (d - 1) - 1| * ‖φ (R + P.2 - ‖w‖)‖
            ≤ (((d - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (d - 1) * (22 * Z / R)) * B_φ :=
              mul_le_mul hamp (hφ_bdd _) (norm_nonneg _) (by positivity)
          _ = C_amp * B_φ * (Z / R) := by dsimp only [C_amp]; ring
          _ ≤ C_amp * B_φ * (Z ^ 2 / R) :=
              mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hZle hR_pos.le) (by positivity)
      -- (3) phase error via MVT on φ
      have ht3 : ‖φ (piProj (z.1 : Space d) P - z.2) - φ (R + P.2 - ‖w‖)‖ ≤ B_φ * (Z ^ 2 / R) := by
        have hdiff_arg : |(piProj (z.1 : Space d) P - z.2) - (R + P.2 - ‖w‖)| ≤ Z ^ 2 / R := by
          have heq : (piProj (z.1 : Space d) P - z.2) - (R + P.2 - ‖w‖) =
              ‖w‖ - (R + z.2 - inner ℝ P.1 (z.1 : Space d)) := by unfold piProj; ring
          rw [heq, abs_of_nonneg hdist.1]
          exact hdist.2.1
        have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (f := fun t : ℝ => φ t)
          (s := Set.univ) (x := R + P.2 - ‖w‖) (y := piProj (z.1 : Space d) P - z.2) (C := B_φ)
          (fun t _ => (φ.smooth ⊤).differentiable (by simp) t)
          (fun t _ => hφ'_bdd t) convex_univ (mem_univ _) (mem_univ _)
        rw [Real.norm_eq_abs] at hmvt
        calc ‖φ (piProj (z.1 : Space d) P - z.2) - φ (R + P.2 - ‖w‖)‖
            ≤ B_φ * |(piProj (z.1 : Space d) P - z.2) - (R + P.2 - ‖w‖)| := hmvt
          _ ≤ B_φ * (Z ^ 2 / R) := mul_le_mul_of_nonneg_left hdiff_arg hBφ_pos.le
      have hdecomp : φ (piProj (z.1 : Space d) P - z.2) -
            (((R ^ (-sDecay d) * (R + z.2) ^ (d - 1) : ℝ) : ℂ)) * waveKernel d η (R + P.2) w =
          (φ (piProj (z.1 : Space d) P - z.2) - φ (R + P.2 - ‖w‖)) -
          (((R ^ (-sDecay d) * ‖w‖ ^ (-sDecay d) * (R + z.2) ^ (d - 1) - 1 : ℝ) : ℂ)) *
            φ (R + P.2 - ‖w‖) -
          (((R ^ (-sDecay d) * (R + z.2) ^ (d - 1) : ℝ) : ℂ)) *
            (waveKernel d η (R + P.2) w - (((‖w‖ ^ (-sDecay d) : ℝ) : ℂ)) * φ (R + P.2 - ‖w‖)) := by
        push_cast; ring
      rw [hdecomp]
      calc ‖_‖ ≤ ‖φ (piProj (z.1 : Space d) P - z.2) - φ (R + P.2 - ‖w‖)‖ +
            ‖(((R ^ (-sDecay d) * ‖w‖ ^ (-sDecay d) * (R + z.2) ^ (d - 1) - 1 : ℝ) : ℂ)) *
              φ (R + P.2 - ‖w‖)‖ +
            ‖(((R ^ (-sDecay d) * (R + z.2) ^ (d - 1) : ℝ) : ℂ)) *
              (waveKernel d η (R + P.2) w - (((‖w‖ ^ (-sDecay d) : ℝ) : ℂ)) * φ (R + P.2 - ‖w‖))‖ :=
          (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
        _ ≤ B_φ * (Z ^ 2 / R) + C_amp * B_φ * (Z ^ 2 / R) + (2 : ℝ) ^ (d - 1) * C_K * (Z ^ 2 / R) :=
          add_le_add (add_le_add ht3 ht2) ht1
        _ = C_ker * (Z ^ 2 / R) := by dsimp only [C_ker]; ring
    -- Apply Hölder on S_in
    rw [herr_int_eq]
    have hSin_vol : μ S_in = V_s * ENNReal.ofReal (10 * Z) := by
      have hS_eq : S_in = Set.univ ×ˢ Icc (-(5 * Z)) (5 * Z) := by
        ext ⟨u, s⟩; simp [S_in, abs_le]
      rw [hS_eq, Measure.prod_prod, Real.volume_Icc, show 5 * Z - -(5 * Z) = 10 * Z by ring]
    have hnorm_le : ‖∫ z, (φ (piProj (z.1 : Space d) P - z.2) -
          (((R ^ (-sDecay d) * (R + z.2) ^ (d - 1) : ℝ) : ℂ)) *
            waveKernel d η (R + P.2) (P.1 - (R + z.2) • (z.1 : Space d))) * g_in z ∂μ‖ₑ ≤
        ENNReal.ofReal (C_ker * (Z ^ 2 / R)) * ∫⁻ z in S_in, ‖g z‖ₑ ∂μ := by
      calc _ ≤ ∫⁻ z, ‖(φ (piProj (z.1 : Space d) P - z.2) -
              (((R ^ (-sDecay d) * (R + z.2) ^ (d - 1) : ℝ) : ℂ)) *
                waveKernel d η (R + P.2) (P.1 - (R + z.2) • (z.1 : Space d))) * g_in z‖ₑ ∂μ :=
            eNorm_integral_le_lintegral_eNorm _
        _ ≤ ∫⁻ z, S_in.indicator (fun z => ENNReal.ofReal (C_ker * (Z ^ 2 / R)) * ‖g z‖ₑ) z ∂μ := by
            refine lintegral_mono fun z => ?_
            by_cases hz : z ∈ S_in
            · rw [Set.indicator_of_mem hz, show g_in z = g z from Set.indicator_of_mem hz g,
                  eNorm_mul, ← ofReal_norm_eq_eNorm_le (_ - _)]
              exact mul_le_mul' (ENNReal.ofReal_le_ofReal (hker_diff z hz)) le_rfl
            · rw [Set.indicator_of_notMem hz, show g_in z = 0 from Set.indicator_of_notMem hz g,
                  mul_zero, eNorm_zero]
        _ = ∫⁻ z in S_in, ENNReal.ofReal (C_ker * (Z ^ 2 / R)) * ‖g z‖ₑ ∂μ :=
            lintegral_indicator hSin_meas _
        _ = ENNReal.ofReal (C_ker * (Z ^ 2 / R)) * ∫⁻ z in S_in, ‖g z‖ₑ ∂μ :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    have hpq : (qCrit d).HolderConjugate (pCrit d) := (pCrit_holderConjugate_qCrit hd).symm
    have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq (μ.restrict S_in) hpq
      hg_meas.restrict.eNorm (g := fun _ => (1 : ℝ≥0∞)) measurable_const.aemeasurable
    have hq_ne0 : ENNReal.ofReal (qCrit d) ≠ 0 := (ENNReal.ofReal_pos.mpr hq0).ne'
    have hq_netop : ENNReal.ofReal (qCrit d) ≠ ⊤ := ENNReal.ofReal_ne_top
    have hg_Sin : ∫⁻ z in S_in, ‖g z‖ₑ ∂μ ≤
        eLpNorm g (ENNReal.ofReal (qCrit d)) μ * ENNReal.ofReal ((10 * Z * V_s.toReal) ^ (1 / pCrit d)) := by
      have h1 : (∫⁻ z in S_in, ‖g z‖ₑ ∂μ) ≤
          (∫⁻ z in S_in, ‖g z‖ₑ ^ qCrit d ∂μ) ^ (1 / qCrit d) * (μ S_in) ^ (1 / pCrit d) := by
        simpa using hH
      have h2 : (∫⁻ z in S_in, ‖g z‖ₑ ^ qCrit d ∂μ) ^ (1 / qCrit d) ≤
          eLpNorm g (ENNReal.ofReal (qCrit d)) μ := by
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq_ne0 hq_netop hg_meas,
            ENNReal.toReal_ofReal hq0.le]
        exact ENNReal.rpow_le_rpow (setLIntegral_le_lintegral _ _) (by positivity)
      have h3 : (μ S_in) ^ (1 / pCrit d) = ENNReal.ofReal ((10 * Z * V_s.toReal) ^ (1 / pCrit d)) := by
        have hVs_eq : V_s = ENNReal.ofReal V_s.toReal := (ENNReal.ofReal_toReal hVs_lt.ne).symm
        rw [hSin_vol]
        nth_rw 1 [hVs_eq]
        rw [← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
            ENNReal.ofReal_rpow_of_nonneg (mul_nonneg ENNReal.toReal_nonneg (by positivity)) (by positivity)]
        congr 2; ring
      exact h1.trans (by rw [h3]; exact mul_le_mul' h2 le_rfl)
    have hCker_nn : 0 ≤ C_ker := by dsimp only [C_ker, C_amp]; positivity
    calc ‖∫ z, _ ∂μ‖ₑ
        ≤ ENNReal.ofReal (C_ker * (Z ^ 2 / R)) *
            (eLpNorm g (ENNReal.ofReal (qCrit d)) μ * ENNReal.ofReal ((10 * Z * V_s.toReal) ^ (1 / pCrit d))) :=
          hnorm_le.trans (mul_le_mul' le_rfl hg_Sin)
      _ = ENNReal.ofReal (C_ker * (Z ^ 2 / R) * (10 * Z * V_s.toReal) ^ (1 / pCrit d)) *
            eLpNorm g (ENNReal.ofReal (qCrit d)) μ := by
          rw [mul_left_comm, ← ENNReal.ofReal_mul (mul_nonneg hCker_nn (by positivity)), mul_comm]
  -- Integrate over paramBall 0 Z
  have hvol_ball : (volume.prod volume) (paramBall (0 : Param d) Z) ≤
      ENNReal.ofReal (2 * V_b.toReal * Z ^ (d + 1)) := by
    have hsub := paramBall_subset_prod_closedBall_Icc (d := d) Z
    calc (volume.prod volume) (paramBall (0 : Param d) Z)
        ≤ (volume.prod volume) (Metric.closedBall (0 : Space d) Z ×ˢ Icc (-Z) Z) := measure_mono hsub
      _ = volume (Metric.closedBall (0 : Space d) Z) * volume (Icc (-Z) Z) := Measure.prod_prod _ _
      _ = (ENNReal.ofReal (Z ^ d) * V_b) * ENNReal.ofReal (2 * Z) := by
          have hball_eq : Metric.closedBall (0 : Space d) Z = Z • Metric.closedBall (0 : Space d) 1 := by
            ext x; simp only [Metric.mem_closedBall, dist_zero_right, Set.mem_smul_set]
            constructor
            · intro hx
              refine ⟨Z⁻¹ • x, ?_, by rw [smul_smul, mul_inv_cancel₀ (by linarith), one_smul]⟩
              rw [norm_smul, Real.norm_of_nonneg (by positivity)]
              exact (inv_mul_le_iff₀ (by linarith)).mpr (by linarith)
            · rintro ⟨y, hy, rfl⟩
              rw [norm_smul, Real.norm_of_nonneg (by linarith)]; nlinarith
          have hfinrank : Module.finrank ℝ (Space d) = d := finrank_euclideanSpace_fin
          rw [hball_eq, Measure.addHaar_smul_of_nonneg volume (by linarith : 0 ≤ Z),
              hfinrank, Real.volume_Icc, show Z - -Z = 2 * Z by ring]
      _ = ENNReal.ofReal (2 * V_b.toReal * Z ^ (d + 1)) := by
          have hVb_eq : V_b = ENNReal.ofReal V_b.toReal := (ENNReal.ofReal_toReal hVb_lt.ne).symm
          have hZd_nn : 0 ≤ Z ^ d := pow_nonneg (by linarith) d
          nth_rw 1 [hVb_eq]
          rw [← ENNReal.ofReal_mul hZd_nn,
              ← ENNReal.ofReal_mul (mul_nonneg hZd_nn ENNReal.toReal_nonneg)]
          congr 1; rw [pow_succ]; ring
  have hq_ne0 : ENNReal.ofReal (qCrit d) ≠ 0 := (ENNReal.ofReal_pos.mpr hq0).ne'
  have hq_netop : ENNReal.ofReal (qCrit d) ≠ ⊤ := ENNReal.ofReal_ne_top
  have hball_meas : MeasurableSet (paramBall (0 : Param d) Z) := by
    have hc : Continuous (fun P : Param d => euclidParamNorm (P - 0)) := by
      unfold euclidParamNorm
      exact Real.continuous_sqrt.comp
        (((continuous_fst.sub continuous_const).norm.pow 2).add
          ((continuous_snd.sub continuous_const).pow 2))
    exact (isOpen_lt hc continuous_const).measurableSet
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq_ne0 hq_netop herr_meas, ENNReal.toReal_ofReal hq0.le]
  set K₀ : ℝ := C_ker * (Z ^ 2 / R) * (10 * Z * V_s.toReal) ^ (1 / pCrit d)
  have hK0_nn : 0 ≤ K₀ := by positivity
  calc (∫⁻ P in paramBall 0 Z, ‖errTerm P‖ₑ ^ qCrit d ∂(volume.prod volume)) ^ (1 / qCrit d)
      ≤ (∫⁻ _P in paramBall 0 Z, (ENNReal.ofReal K₀ * eLpNorm g (ENNReal.ofReal (qCrit d)) μ) ^ qCrit d
          ∂(volume.prod volume)) ^ (1 / qCrit d) :=
        ENNReal.rpow_le_rpow (setLIntegral_mono' hball_meas fun P hP =>
          ENNReal.rpow_le_rpow (hpt_err P hP) hq0.le) (by positivity)
    _ = (ENNReal.ofReal K₀ * eLpNorm g (ENNReal.ofReal (qCrit d)) μ) *
          ((volume.prod volume) (paramBall 0 Z)) ^ (1 / qCrit d) := by
        rw [setLIntegral_const, ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
            ← ENNReal.rpow_mul, mul_one_div_cancel hq0.ne', ENNReal.rpow_one]
    _ ≤ ENNReal.ofReal (K₀ * (2 * V_b.toReal * Z ^ (d + 1)) ^ (1 / qCrit d)) *
          eLpNorm g (ENNReal.ofReal (qCrit d)) μ := by
        refine (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow hvol_ball (by positivity))).trans_eq ?_
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
            mul_right_comm, ← ENNReal.ofReal_mul hK0_nn]
    _ ≤ ENNReal.ofReal C_tot * eLpNorm g (ENNReal.ofReal (qCrit d)) μ := by
        refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
        have hZ_pow : (Z ^ 2 / R) * Z ^ (1 / pCrit d) * (Z ^ (d + 1)) ^ (1 / qCrit d) ≤ 1 := by
          have hR_ge_Z : Z ^ (4 * d + 10) ≤ R := by
            dsimp only [R]
            exact pow_le_pow_left₀ (by linarith) (by nlinarith) (4 * d + 10)
          have hZp : Z ^ (1 / pCrit d) ≤ Z := by
            have : 1 / pCrit d ≤ 1 := by rw [div_le_one hp0]; linarith
            simpa using Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ Z) this
          have hZq : (Z ^ (d + 1)) ^ (1 / qCrit d) ≤ Z ^ (d + 1) := by
            have h1 : 1 / qCrit d ≤ 1 := by rw [div_le_one hq0]; linarith
            have hZge1 : 1 ≤ Z ^ (d + 1) := one_le_pow₀ (by linarith)
            simpa using Real.rpow_le_rpow_of_exponent_le hZge1 h1
          have hnum : Z ^ 2 * Z * Z ^ (d + 1) ≤ Z ^ (4 * d + 10) := by
            have heq : Z ^ 2 * Z * Z ^ (d + 1) = Z ^ (d + 4) := by
              rw [← pow_succ, ← pow_add]; congr 1; omega
            rw [heq]
            exact pow_le_pow_right₀ (by linarith) (by omega)
          have hprod : Z ^ 2 * Z ^ (1 / pCrit d) * (Z ^ (d + 1)) ^ (1 / qCrit d) ≤ R := by
            calc Z ^ 2 * Z ^ (1 / pCrit d) * (Z ^ (d + 1)) ^ (1 / qCrit d)
                ≤ Z ^ 2 * Z * Z ^ (d + 1) :=
                  mul_le_mul (mul_le_mul_of_nonneg_left hZp (by positivity)) hZq (by positivity) (by positivity)
              _ ≤ Z ^ (4 * d + 10) := hnum
              _ ≤ R := hR_ge_Z
          rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_one hR_pos]
          exact hprod
        have hrew : K₀ * (2 * V_b.toReal * Z ^ (d + 1)) ^ (1 / qCrit d) =
            (C_ker * (10 * V_s.toReal) ^ (1 / pCrit d) * (2 * V_b.toReal) ^ (1 / qCrit d)) *
              ((Z ^ 2 / R) * Z ^ (1 / pCrit d) * (Z ^ (d + 1)) ^ (1 / qCrit d)) := by
          dsimp only [K₀]
          have h1 : (10 * Z * V_s.toReal) ^ (1 / pCrit d) =
              (10 * V_s.toReal) ^ (1 / pCrit d) * Z ^ (1 / pCrit d) := by
            rw [show 10 * Z * V_s.toReal = (10 * V_s.toReal) * Z by ring,
                Real.mul_rpow (mul_nonneg (by norm_num) ENNReal.toReal_nonneg) (by linarith)]
          have h2 : (2 * V_b.toReal * Z ^ (d + 1)) ^ (1 / qCrit d) =
              (2 * V_b.toReal) ^ (1 / qCrit d) * (Z ^ (d + 1)) ^ (1 / qCrit d) :=
            Real.mul_rpow (mul_nonneg (by norm_num) ENNReal.toReal_nonneg) (by positivity)
          rw [h1, h2]; ring
        rw [hrew]
        have hcoeff_nn : 0 ≤ C_ker * (10 * V_s.toReal) ^ (1 / pCrit d) * (2 * V_b.toReal) ^ (1 / qCrit d) :=
          by positivity
        calc _ ≤ C_ker * (10 * V_s.toReal) ^ (1 / pCrit d) * (2 * V_b.toReal) ^ (1 / qCrit d) * 1 :=
              mul_le_mul_of_nonneg_left hZ_pow hcoeff_nn
          _ ≤ C_tot := by dsimp only [C_tot]; linarith

private lemma localEphi_pos_freq
    (d : ℕ) (hd : 3 ≤ d)
    (hLS : CriticalAnnularLocalSmoothing d)
    (hSig : SigmaExpansionProp d)
    (φ : SchwartzMap ℝ ℂ)
    (c C₀ : ℝ) (hc : 0 < c) (hcC : c < C₀)
    (hsupp : ∀ ρ : ℝ, (∫ t : ℝ, φ t * ePhase (-(t * ρ))) ≠ 0 → ρ ∈ Icc c C₀) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (Z : ℝ) (g : Metric.sphere (0 : Space d) 1 × ℝ → ℂ),
        2 ≤ Z →
        AEStronglyMeasurable g ((volume : Measure (Space d)).toSphere.prod volume) →
        eLpNorm g (ENNReal.ofReal (qCrit d))
          ((volume : Measure (Space d)).toSphere.prod volume) ≠ ⊤ →
        eLpNorm (dualExtOp (fun t => φ t) g) (ENNReal.ofReal (qCrit d))
            ((volume.prod volume).restrict (paramBall 0 Z)) ≤
          ENNReal.ofReal (C * lLog Z ^ (2 / qCrit d)) *
            eLpNorm g (ENNReal.ofReal (qCrit d))
              ((volume : Measure (Space d)).toSphere.prod volume) := by
  obtain ⟨C_tail, hC_tail, hTail⟩ := dualExtOp_tail_bound hd φ
  obtain ⟨hη_smooth, hη_comp, hη_zero⟩ :=
    etaMultiplier_smooth_compact_away_zero hd φ c C₀ hc hcC hsupp
  obtain ⟨C_LS, hC_LS, hLS_est⟩ := hLS (by omega) (etaMultiplier d φ) hη_smooth hη_comp hη_zero
  set C_scale : ℝ := max 100 (2 / c + 2)
  obtain ⟨C_main, hC_main, hMain⟩ :=
    waveConvOp_LS_bound hd φ hη_smooth hη_comp C_scale (le_max_left _ _) C_LS hC_LS hLS_est
  obtain ⟨C_err, hC_err, hErr⟩ :=
    dualExtOp_waveConv_error hd hSig φ c C₀ hc hcC hsupp C_scale
      (le_max_left _ _) (le_max_right _ _)
  refine ⟨C_main + C_err + C_tail, by linarith, fun Z g hZ hg_meas hg_fin => ?_⟩
  set R : ℝ := (C_scale * Z) ^ (4 * d + 10)
  set g_in := Set.indicator {z : Metric.sphere (0 : Space d) 1 × ℝ | |z.2| ≤ 5 * Z} g
  set g_out := Set.indicator {z : Metric.sphere (0 : Space d) 1 × ℝ | |z.2| ≤ 5 * Z}ᶜ g
  set f : Space d → ℂ := fun x => if hx : x = 0 then 0 else g_in (unitDir x hx, ‖x‖ - R)
  set mainTerm : Param d → ℂ := fun P =>
    (((R ^ (-sDecay d) : ℝ) : ℂ)) * waveConvOp d (etaMultiplier d φ) f (P.1, R + P.2)
  set errTerm : Param d → ℂ := fun P => dualExtOp (fun t => φ t) g_in P - mainTerm P
  set ν := (volume.prod volume).restrict (paramBall (0 : Param d) Z)
  set G := eLpNorm g (ENNReal.ofReal (qCrit d))
      ((volume : Measure (Space d)).toSphere.prod volume)
  have hMain_Z := hMain Z g hZ hg_meas hg_fin
  have hErr_Z := hErr Z g hZ hg_meas hg_fin
  have hTail_Z := hTail Z g hZ hg_meas hg_fin
  have hq1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (qCrit d) := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (le_of_lt (one_lt_qCrit hd))
  have hl_ge1 : (1 : ℝ) ≤ lLog Z ^ (2 / qCrit d) := by
    have hq_pos := qCrit_pos hd
    exact Real.one_le_rpow (one_le_lLog (by linarith)) (by positivity)
  have hl_nn : 0 ≤ lLog Z ^ (2 / qCrit d) := by linarith
  have hdecomp : dualExtOp (fun t => φ t) g =
      fun P => (mainTerm P + errTerm P) + dualExtOp (fun t => φ t) g_out P := by
    funext P
    have h1 := dualExtOp_split_trunc hd φ Z hg_meas hg_fin P
    have h2 : mainTerm P + errTerm P = dualExtOp (fun t => φ t) g_in P := by
      dsimp only [errTerm]
      ring
    rw [h2]
    exact h1
  have hmeas_sum : AEStronglyMeasurable (fun P => mainTerm P + errTerm P) ν :=
    hMain_Z.1.add hErr_Z.1
  have hbound_err : eLpNorm errTerm (ENNReal.ofReal (qCrit d)) ν ≤
      ENNReal.ofReal (C_err * lLog Z ^ (2 / qCrit d)) * G := by
    refine le_trans hErr_Z.2 (mul_le_mul_of_nonneg_right ?_ zero_le)
    exact ENNReal.ofReal_le_ofReal (by nlinarith)
  have hbound_tail : eLpNorm (dualExtOp (fun t => φ t) g_out) (ENNReal.ofReal (qCrit d)) ν ≤
      ENNReal.ofReal (C_tail * lLog Z ^ (2 / qCrit d)) * G := by
    refine le_trans hTail_Z.2 (mul_le_mul_of_nonneg_right ?_ zero_le)
    exact ENNReal.ofReal_le_ofReal (by nlinarith)
  calc eLpNorm (dualExtOp (fun t => φ t) g) (ENNReal.ofReal (qCrit d)) ν
      = eLpNorm (fun P => (mainTerm P + errTerm P) + dualExtOp (fun t => φ t) g_out P)
          (ENNReal.ofReal (qCrit d)) ν := by rw [hdecomp]
    _ ≤ eLpNorm (fun P => mainTerm P + errTerm P) (ENNReal.ofReal (qCrit d)) ν +
          eLpNorm (dualExtOp (fun t => φ t) g_out) (ENNReal.ofReal (qCrit d)) ν :=
        eLpNorm_add_le_aux hmeas_sum hTail_Z.1 hq1
    _ ≤ (eLpNorm mainTerm (ENNReal.ofReal (qCrit d)) ν +
          eLpNorm errTerm (ENNReal.ofReal (qCrit d)) ν) +
          eLpNorm (dualExtOp (fun t => φ t) g_out) (ENNReal.ofReal (qCrit d)) ν :=
        add_le_add (eLpNorm_add_le_aux hMain_Z.1 hErr_Z.1 hq1) le_rfl
    _ ≤ (ENNReal.ofReal (C_main * lLog Z ^ (2 / qCrit d)) * G +
          ENNReal.ofReal (C_err * lLog Z ^ (2 / qCrit d)) * G) +
          ENNReal.ofReal (C_tail * lLog Z ^ (2 / qCrit d)) * G :=
        add_le_add (add_le_add hMain_Z.2 hbound_err) hbound_tail
    _ = ENNReal.ofReal ((C_main + C_err + C_tail) * lLog Z ^ (2 / qCrit d)) * G := by
        rw [← add_mul, ← add_mul,
          ← ENNReal.ofReal_add (mul_nonneg hC_main.le hl_nn) (mul_nonneg hC_err.le hl_nn),
          ← ENNReal.ofReal_add (by nlinarith) (mul_nonneg hC_tail.le hl_nn)]
        congr 2
        ring

/-- **Lemma 3.1 (`lem:local-Ephi`)**: Local `L^{q_c}` estimate for the dual spherical
extension operator `E_φ` from `(LS)` and stationary phase for `widehat(σ_1)`. -/
theorem lem_3_1_local_Ephi
    (d : ℕ) (hd : 3 ≤ d)
    (hLS : CriticalAnnularLocalSmoothing d)
    (hSig : SigmaExpansionProp d) :
    LocalEphiProp d := by
  intro φ hcomp hzero
  obtain ⟨c, C₀, φ₁, φ₂, hc, hcC, hsum, hsupp₁, hsupp₂⟩ :=
    schwartz_split_pos_neg φ hcomp hzero
  obtain ⟨C₁, hC₁, hbound₁⟩ := localEphi_pos_freq d hd hLS hSig φ₁ c C₀ hc hcC hsupp₁
  obtain ⟨ψ₂, hψ₂_val, hψ₂_ft, _⟩ := schwartz_refl_deriv φ₂
  have hsupp_ψ₂ : ∀ ρ : ℝ, (∫ t : ℝ, ψ₂ t * ePhase (-(t * ρ))) ≠ 0 → ρ ∈ Icc c C₀ := by
    intro ρ hne
    rw [hψ₂_ft] at hne
    have hmem := hsupp₂ (-ρ) hne
    exact ⟨by linarith [hmem.2], by linarith [hmem.1]⟩
  obtain ⟨C₂, hC₂, hbound_ψ₂⟩ := localEphi_pos_freq d hd hLS hSig ψ₂ c C₀ hc hcC hsupp_ψ₂
  have hbound₂ := dualExtOp_refl_eLpNorm hd φ₂ ψ₂ hψ₂_val C₂ hC₂ hbound_ψ₂
  apply localEphi_of_zero_center hd φ
  refine ⟨C₁ + C₂, by linarith, fun Z g hZ hg_meas hg_fin => ?_⟩
  set ν := (volume.prod volume).restrict (paramBall (0 : Param d) Z)
  set G := eLpNorm g (ENNReal.ofReal (qCrit d))
      ((volume : Measure (Space d)).toSphere.prod volume)
  have hq1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (qCrit d) := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (le_of_lt (one_lt_qCrit hd))
  have hl_nn : 0 ≤ lLog Z ^ (2 / qCrit d) :=
    Real.rpow_nonneg (lLog_pos (by linarith)).le _
  have hm₁ := dualExtOp_aestronglyMeasurable hd φ₁ hg_meas hg_fin (paramBall (0 : Param d) Z)
  have hm₂ := dualExtOp_aestronglyMeasurable hd φ₂ hg_meas hg_fin (paramBall (0 : Param d) Z)
  have hfun : dualExtOp (fun t => φ t) g =
      fun P => dualExtOp (fun t => φ₁ t) g P + dualExtOp (fun t => φ₂ t) g P := by
    funext P
    have hrew : (fun t => φ t) = (fun t => φ₁ t + φ₂ t) := funext hsum
    rw [hrew]
    exact dualExtOp_add_profile hd φ₁ φ₂ hg_meas hg_fin P
  calc eLpNorm (dualExtOp (fun t => φ t) g) (ENNReal.ofReal (qCrit d)) ν
      = eLpNorm (fun P => dualExtOp (fun t => φ₁ t) g P + dualExtOp (fun t => φ₂ t) g P)
          (ENNReal.ofReal (qCrit d)) ν := by rw [hfun]
    _ ≤ eLpNorm (dualExtOp (fun t => φ₁ t) g) (ENNReal.ofReal (qCrit d)) ν +
          eLpNorm (dualExtOp (fun t => φ₂ t) g) (ENNReal.ofReal (qCrit d)) ν :=
        eLpNorm_add_le_aux hm₁ hm₂ hq1
    _ ≤ ENNReal.ofReal (C₁ * lLog Z ^ (2 / qCrit d)) * G +
          ENNReal.ofReal (C₂ * lLog Z ^ (2 / qCrit d)) * G :=
        add_le_add (hbound₁ Z g hZ hg_meas hg_fin) (hbound₂ Z g hZ hg_meas hg_fin)
    _ = ENNReal.ofReal ((C₁ + C₂) * lLog Z ^ (2 / qCrit d)) * G := by
        rw [← add_mul,
          ← ENNReal.ofReal_add (mul_nonneg hC₁.le hl_nn) (mul_nonneg hC₂.le hl_nn)]
        congr 2
        ring

/-! ### Analytic Sub-lemmas for `lem_3_2_iterated_RS_j0` -/

private lemma exists_reproducing_schwartz (c C_b : ℝ) (hc : 0 < c) (hcb : c < C_b) :
    ∃ φ₀ : SchwartzMap ℝ ℂ,
      HasCompactSupport (fun ρ : ℝ => ∫ t : ℝ, φ₀ t * ePhase (-(t * ρ))) ∧
      (0 : ℝ) ∉ tsupport (fun ρ : ℝ => ∫ t : ℝ, φ₀ t * ePhase (-(t * ρ))) ∧
      (∀ ρ : ℝ, (∫ t : ℝ, φ₀ t * ePhase (-(t * ρ))) ≠ 0 → |ρ| ≤ 2 * C_b) ∧
      (∀ ρ : ℝ, c ≤ |ρ| → |ρ| ≤ C_b → (∫ t : ℝ, φ₀ t * ePhase (-(t * ρ))) = 1) := by
  let b : ContDiffBump ((c + C_b) / 2) :=
    ⟨(C_b - c) / 2, C_b / 2, by linarith, by linarith⟩
  let h_fun : ℝ → ℂ := fun ρ => ((b ρ + b (-ρ) : ℝ) : ℂ)
  have hh_cd : ContDiff ℝ (∞ : WithTop ℕ∞) h_fun :=
    Complex.ofRealCLM.contDiff.comp (b.contDiff.add (b.contDiff.comp contDiff_neg))
  have hb_supp : ∀ ρ : ℝ, b ρ ≠ 0 → c / 2 < ρ ∧ ρ < C_b + c / 2 := by
    intro ρ hne
    have hmem : ρ ∈ Metric.ball ((c + C_b) / 2) (C_b / 2) := by
      have : Function.support b ⊆ Metric.ball ((c + C_b) / 2) (C_b / 2) := by rw [b.support_eq]
      exact this hne
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hmem
    exact ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
  have hh_cs : HasCompactSupport h_fun := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc (a := -(2 * C_b)) (b := 2 * C_b)) ?_
    intro ρ hρ
    by_cases h1 : b ρ ≠ 0
    · have hb := hb_supp ρ h1
      exact ⟨by linarith [hb.1], by linarith [hb.2]⟩
    · push_neg at h1
      have h2 : b (-ρ) ≠ 0 := by
        intro hz; apply hρ; simp [h_fun, h1, hz]
      have hb := hb_supp (-ρ) h2
      exact ⟨by linarith [hb.2], by linarith [hb.1]⟩
  let h : 𝓢(ℝ, ℂ) := hh_cs.toSchwartzMap hh_cd
  let φ₀ : 𝓢(ℝ, ℂ) := 𝓕⁻ h
  have hft_eq : (fun ρ : ℝ => ∫ t : ℝ, φ₀ t * ePhase (-(t * ρ))) = h_fun := by
    funext ρ
    rw [← fourier_1d_eq_le, ← SchwartzMap.fourier_coe]
    change (𝓕 (𝓕⁻ h)) ρ = h_fun ρ
    rw [fourier_fourierInv_eq]
    rfl
  refine ⟨φ₀, ?_, ?_, ?_, ?_⟩
  · rw [hft_eq]; exact hh_cs
  · rw [hft_eq]
    refine notMem_tsupport_iff_eventuallyEq.mpr ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (show 0 < c / 2 by linarith)] with ρ hρ
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hρ
    have hb1 : b ρ = 0 := by
      by_contra hne
      have := (hb_supp ρ hne).1
      linarith [(abs_lt.mp hρ).2]
    have hb2 : b (-ρ) = 0 := by
      by_contra hne
      have := (hb_supp (-ρ) hne).1
      linarith [(abs_lt.mp hρ).1]
    simp [h_fun, hb1, hb2]
  · intro ρ hne
    rw [congr_fun hft_eq ρ] at hne
    by_cases h1 : b ρ ≠ 0
    · have hb := hb_supp ρ h1
      rw [abs_of_pos (by linarith [hb.1])]
      linarith [hb.2]
    · push_neg at h1
      have h2 : b (-ρ) ≠ 0 := by
        intro hz; apply hne; simp [h_fun, h1, hz]
      have hb := hb_supp (-ρ) h2
      rw [abs_of_neg (by linarith [hb.1])]
      linarith [hb.2]
  · intro ρ hcρ hCρ
    rw [congr_fun hft_eq ρ]
    rcases le_total 0 ρ with hnn | hnp
    · rw [abs_of_nonneg hnn] at hcρ hCρ
      have hb1 : b ρ = 1 := b.one_of_mem_closedBall (by
        rw [Metric.mem_closedBall, Real.dist_eq]
        change |ρ - (c + C_b) / 2| ≤ (C_b - c) / 2
        rw [abs_le]
        exact ⟨by linarith, by linarith⟩)
      have hb2 : b (-ρ) = 0 := by
        by_contra hne
        linarith [(hb_supp (-ρ) hne).1]
      simp [h_fun, hb1, hb2]
    · rw [abs_of_nonpos hnp] at hcρ hCρ
      have hb1 : b ρ = 0 := by
        by_contra hne
        linarith [(hb_supp ρ hne).1]
      have hb2 : b (-ρ) = 1 := b.one_of_mem_closedBall (by
        rw [Metric.mem_closedBall, Real.dist_eq]
        change |-ρ - (c + C_b) / 2| ≤ (C_b - c) / 2
        rw [abs_le]
        exact ⟨by linarith, by linarith⟩)
      simp [h_fun, hb1, hb2]

private lemma schwartz_L1_bound_from_C2 (C_b B_sch : ℝ) (hCb : 0 < C_b) (hB : 0 < B_sch)
    (φ : SchwartzMap ℝ ℂ)
    (hsupp : ∀ ρ : ℝ, (∫ t : ℝ, φ t * ePhase (-(t * ρ))) ≠ 0 → |ρ| ≤ C_b)
    (hderiv : ∀ k ≤ 2, ∀ ρ : ℝ,
      ‖iteratedDeriv k (fun r => ∫ t : ℝ, φ t * ePhase (-(t * r))) ρ‖ ≤ B_sch) :
    (∫ t : ℝ, ‖φ t‖) ≤ 4 * Real.pi * C_b * B_sch := by
  set F : ℝ → ℂ := fun r => ∫ t : ℝ, φ t * ePhase (-(t * r))
  have hF_eq : F = fun r => (𝓕 φ : 𝓢(ℝ, ℂ)) r := by
    funext r
    rw [SchwartzMap.fourier_coe, fourier_1d_eq_le]
  have hF_cd : ContDiff ℝ (∞ : WithTop ℕ∞) F := by
    rw [hF_eq]; exact (𝓕 φ : 𝓢(ℝ, ℂ)).smooth ⊤
  have hφ_inv : ∀ t : ℝ, φ t = ∫ ρ : ℝ, F ρ * ePhase (t * ρ) := by
    intro t
    have h1 : φ t = (𝓕⁻ (𝓕 φ) : 𝓢(ℝ, ℂ)) t := by rw [fourierInv_fourier_eq]
    rw [h1, SchwartzMap.fourierInv_coe, fourierInv_1d_eq_le, hF_eq]
  have hF_zero_out : ∀ ρ : ℝ, C_b < |ρ| → F ρ = 0 := by
    intro ρ hgt
    by_contra hne
    linarith [hsupp ρ hne]
  have hderiv_zero_out : ∀ (k : ℕ) (ρ : ℝ), C_b < |ρ| → iteratedDeriv k F ρ = 0 := by
    intro k ρ hgt
    have hopen : {r : ℝ | C_b < |r|} ∈ nhds ρ :=
      (isOpen_lt continuous_const continuous_abs).mem_nhds hgt
    have hEq : F =ᶠ[nhds ρ] fun _ => (0 : ℂ) := by
      filter_upwards [hopen] with r hr
      exact hF_zero_out r hr
    rw [Filter.EventuallyEq.iteratedDeriv_eq k hEq]
    simp [iteratedDeriv_const_zero]
  set A : ℝ := C_b + 1
  have hA_gt : C_b < A := by linarith
  have hpt : ∀ t : ℝ, ‖φ t‖ ≤ 4 * C_b * B_sch * (1 + t ^ 2)⁻¹ := by
    intro t
    have hF_int : Integrable (fun ρ : ℝ => F ρ * ePhase (t * ρ)) volume := by
      have h1 : (fun ρ : ℝ => F ρ * ePhase (t * ρ)) =
          fun ρ => (𝓕 φ : 𝓢(ℝ, ℂ)) ρ * ePhase (t * ρ) := by rw [hF_eq]
      rw [h1]
      exact ((𝓕 φ : 𝓢(ℝ, ℂ)).integrable (μ := volume)).norm.mono'
        (((𝓕 φ : 𝓢(ℝ, ℂ)).continuous.mul
          (continuous_ePhase.comp (continuous_const.mul continuous_id))).aestronglyMeasurable)
        (Eventually.of_forall fun ρ => by rw [norm_mul, norm_ePhase, mul_one])
    have hφ_Icc : φ t = ∫ ρ in Icc (-C_b) C_b, F ρ * ePhase (t * ρ) := by
      rw [hφ_inv t]
      symm
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun ρ hρ => ?_
      have hgt : C_b < |ρ| := by
        rw [Set.mem_Icc, not_and_or] at hρ
        push_neg at hρ
        rcases hρ with h1 | h2
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      simp [hF_zero_out ρ hgt]
    have hbound0 : ‖φ t‖ ≤ 2 * C_b * B_sch := by
      rw [hφ_Icc]
      calc ‖∫ ρ in Icc (-C_b) C_b, F ρ * ePhase (t * ρ)‖
          ≤ ∫ ρ in Icc (-C_b) C_b, ‖F ρ * ePhase (t * ρ)‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ _ρ in Icc (-C_b) C_b, B_sch := by
            refine setIntegral_mono_on hF_int.norm.integrableOn
              (integrableOn_const (by simp)) measurableSet_Icc fun ρ _ => ?_
            rw [norm_mul, norm_ePhase, mul_one]
            simpa [iteratedDeriv_zero] using hderiv 0 (by omega) ρ
        _ = 2 * C_b * B_sch := by
            rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by linarith)]
            ring
    by_cases ht : |t| ≤ 1
    · have h1t : 1 + t ^ 2 ≤ 2 := by
        have : t ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg t]
        linarith
      have hfrac : (1 : ℝ) ≤ 2 * (1 + t ^ 2)⁻¹ := by
        rw [← div_eq_mul_inv, one_le_div (by positivity)]; linarith
      calc ‖φ t‖ ≤ 2 * C_b * B_sch * 1 := by linarith
        _ ≤ 2 * C_b * B_sch * (2 * (1 + t ^ 2)⁻¹) :=
            mul_le_mul_of_nonneg_left hfrac (by positivity)
        _ = 4 * C_b * B_sch * (1 + t ^ 2)⁻¹ := by ring
    · push_neg at ht
      have ht_ne : t ≠ 0 := by intro hz; rw [hz, abs_zero] at ht; linarith
      have hφ_interval : φ t = ∫ ρ in (-A)..A, F ρ * ePhase (t * ρ) := by
        rw [intervalIntegral.integral_of_le (by linarith : -A ≤ A), hφ_inv t]
        symm
        refine setIntegral_eq_integral_of_forall_compl_eq_zero fun ρ hρ => ?_
        have hgt : C_b < |ρ| := by
          rw [Set.mem_Ioc, not_and_or] at hρ
          push_neg at hρ
          rcases hρ with h1 | h2
          · rw [abs_of_neg (by linarith)]; linarith
          · rw [abs_of_pos (by linarith)]; linarith
        simp [hF_zero_out ρ hgt]
      set ωc : ℂ := 2 * (Real.pi : ℂ) * Complex.I * (t : ℂ)
      have hω_ne : ωc ≠ 0 := by
        dsimp only [ωc]
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
          (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)
          (Complex.ofReal_ne_zero.mpr ht_ne)
      have hphase_deriv : ∀ ρ : ℝ,
          HasDerivAt (fun r : ℝ => ωc⁻¹ * ePhase (t * r)) (ePhase (t * ρ)) ρ := by
        intro ρ
        have h1 : HasDerivAt (fun r : ℝ => ωc * (r : ℂ)) ωc ρ := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := ρ)).const_mul ωc
        have h2 : HasDerivAt (fun r : ℝ => ePhase (t * r)) (ωc * ePhase (t * ρ)) ρ := by
          have heq : (fun r : ℝ => ePhase (t * r)) = fun r : ℝ => Complex.exp (ωc * (r : ℂ)) := by
            funext r; unfold ePhase; dsimp only [ωc]; congr 1; push_cast; ring
          have hcexp := h1.cexp
          have hval : Complex.exp (ωc * (ρ : ℂ)) = ePhase (t * ρ) := by
            unfold ePhase; dsimp only [ωc]; congr 1; push_cast; ring
          rw [heq, ← hval, mul_comm]
          exact hcexp
        simpa [← mul_assoc, inv_mul_cancel₀ hω_ne] using h2.const_mul ωc⁻¹
      have hstep_ibp : ∀ (G : ℝ → ℂ), ContDiff ℝ (∞ : WithTop ℕ∞) G →
          G (-A) = 0 → G A = 0 →
          (∫ ρ in (-A)..A, G ρ * ePhase (t * ρ)) =
            -(ωc⁻¹ * ∫ ρ in (-A)..A, deriv G ρ * ePhase (t * ρ)) := by
        intro G hG_cd hGA1 hGA2
        have hG_deriv : ∀ ρ ∈ uIcc (-A) A, HasDerivAt G (deriv G ρ) ρ :=
          fun ρ _ => (hG_cd.differentiable (by simp)).differentiableAt.hasDerivAt
        have hG'_int : IntervalIntegrable (deriv G) volume (-A) A :=
          (hG_cd.continuous_deriv (by simp)).intervalIntegrable _ _
        have hE_int : IntervalIntegrable (fun ρ => ePhase (t * ρ)) volume (-A) A :=
          (continuous_ePhase.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
        have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
          hG_deriv (fun ρ _ => hphase_deriv ρ) hG'_int hE_int
        simp only [hGA1, hGA2, zero_mul, sub_zero] at hibp
        have hfact : (∫ ρ in (-A)..A, deriv G ρ * (ωc⁻¹ * ePhase (t * ρ))) =
            ωc⁻¹ * ∫ ρ in (-A)..A, deriv G ρ * ePhase (t * ρ) := by
          rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr fun ρ _ => by ring
        rw [hfact] at hibp
        rw [hibp]
        ring
      have hF_A1 : F (-A) = 0 := hF_zero_out (-A) (by rw [abs_neg, abs_of_pos (by linarith)]; exact hA_gt)
      have hF_A2 : F A = 0 := hF_zero_out A (by rw [abs_of_pos (by linarith)]; exact hA_gt)
      have hF'_A1 : deriv F (-A) = 0 := by
        simpa [iteratedDeriv_one] using hderiv_zero_out 1 (-A)
          (by rw [abs_neg, abs_of_pos (by linarith)]; exact hA_gt)
      have hF'_A2 : deriv F A = 0 := by
        simpa [iteratedDeriv_one] using hderiv_zero_out 1 A
          (by rw [abs_of_pos (by linarith)]; exact hA_gt)
      have hF'_cd : ContDiff ℝ (∞ : WithTop ℕ∞) (deriv F) :=
        (contDiff_infty_iff_deriv.mp hF_cd).2
      have hφ_ibp2 : φ t = (ωc⁻¹) ^ 2 * ∫ ρ in (-A)..A, iteratedDeriv 2 F ρ * ePhase (t * ρ) := by
        rw [hφ_interval, hstep_ibp F hF_cd hF_A1 hF_A2,
            hstep_ibp (deriv F) hF'_cd hF'_A1 hF'_A2]
        have h2 : deriv (deriv F) = iteratedDeriv 2 F := by
          funext ρ; rw [iteratedDeriv_succ, iteratedDeriv_one]
        rw [h2]; ring
      have hI2_le : ‖∫ ρ in (-A)..A, iteratedDeriv 2 F ρ * ePhase (t * ρ)‖ ≤ 2 * C_b * B_sch := by
        rw [intervalIntegral.integral_of_le (by linarith : -A ≤ A)]
        have hI2_eq : (∫ ρ in Ioc (-A) A, iteratedDeriv 2 F ρ * ePhase (t * ρ)) =
            ∫ ρ in Icc (-C_b) C_b, iteratedDeriv 2 F ρ * ePhase (t * ρ) := by
          have h1 : (∫ ρ in Ioc (-A) A, iteratedDeriv 2 F ρ * ePhase (t * ρ)) =
              ∫ ρ : ℝ, iteratedDeriv 2 F ρ * ePhase (t * ρ) := by
            refine setIntegral_eq_integral_of_forall_compl_eq_zero fun ρ hρ => ?_
            have hgt : C_b < |ρ| := by
              rw [Set.mem_Ioc, not_and_or] at hρ
              push_neg at hρ
              rcases hρ with h1 | h2
              · rw [abs_of_neg (by linarith)]; linarith
              · rw [abs_of_pos (by linarith)]; linarith
            simp [hderiv_zero_out 2 ρ hgt]
          have h2 : (∫ ρ in Icc (-C_b) C_b, iteratedDeriv 2 F ρ * ePhase (t * ρ)) =
              ∫ ρ : ℝ, iteratedDeriv 2 F ρ * ePhase (t * ρ) := by
            refine setIntegral_eq_integral_of_forall_compl_eq_zero fun ρ hρ => ?_
            have hgt : C_b < |ρ| := by
              rw [Set.mem_Icc, not_and_or] at hρ
              push_neg at hρ
              rcases hρ with h1 | h2
              · rw [abs_of_neg (by linarith)]; linarith
              · rw [abs_of_pos (by linarith)]; linarith
            simp [hderiv_zero_out 2 ρ hgt]
          rw [h1, h2]
        rw [hI2_eq]
        have hcont2 : Continuous (fun ρ : ℝ => iteratedDeriv 2 F ρ * ePhase (t * ρ)) := by
          have h2 : iteratedDeriv 2 F = deriv (deriv F) := by
            funext ρ; rw [iteratedDeriv_succ, iteratedDeriv_one]
          rw [h2]
          exact (hF'_cd.continuous_deriv (by simp)).mul
            (continuous_ePhase.comp (continuous_const.mul continuous_id))
        calc ‖∫ ρ in Icc (-C_b) C_b, iteratedDeriv 2 F ρ * ePhase (t * ρ)‖
            ≤ ∫ ρ in Icc (-C_b) C_b, ‖iteratedDeriv 2 F ρ * ePhase (t * ρ)‖ :=
              norm_integral_le_integral_norm _
          _ ≤ ∫ _ρ in Icc (-C_b) C_b, B_sch := by
              refine setIntegral_mono_on (hcont2.norm.integrableOn_Icc)
                (integrableOn_const (by simp)) measurableSet_Icc fun ρ _ => ?_
              rw [norm_mul, norm_ePhase, mul_one]
              exact hderiv 2 le_rfl ρ
          _ = 2 * C_b * B_sch := by
              rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by linarith)]
              ring
      have hω_norm : ‖ωc‖ = 2 * Real.pi * |t| := by
        dsimp only [ωc]
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
            Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one,
            Complex.norm_real, Real.norm_eq_abs]
      have hbound2 : ‖φ t‖ ≤ (2 * C_b * B_sch) * (t ^ 2)⁻¹ := by
        rw [hφ_ibp2, norm_mul, norm_pow, norm_inv, hω_norm]
        have hpi1 : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
        have hden : t ^ 2 ≤ (2 * Real.pi * |t|) ^ 2 := by
          have : |t| ≤ 2 * Real.pi * |t| := by nlinarith [abs_nonneg t]
          rw [← sq_abs t]
          nlinarith [abs_nonneg t]
        have hinv : ((2 * Real.pi * |t|) ^ 2)⁻¹ ≤ (t ^ 2)⁻¹ :=
          inv_anti₀ (by positivity) hden
        calc ((2 * Real.pi * |t|)⁻¹) ^ 2 * ‖∫ ρ in (-A)..A, iteratedDeriv 2 F ρ * ePhase (t * ρ)‖
            ≤ ((2 * Real.pi * |t|)⁻¹) ^ 2 * (2 * C_b * B_sch) :=
              mul_le_mul_of_nonneg_left hI2_le (by positivity)
          _ = (2 * C_b * B_sch) * ((2 * Real.pi * |t|) ^ 2)⁻¹ := by rw [inv_pow]; ring
          _ ≤ (2 * C_b * B_sch) * (t ^ 2)⁻¹ :=
              mul_le_mul_of_nonneg_left hinv (by positivity)
      have hfrac : (t ^ 2)⁻¹ ≤ 2 * (1 + t ^ 2)⁻¹ := by
        have ht2 : 1 ≤ t ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg t]
        rw [inv_eq_one_div, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
        linarith
      calc ‖φ t‖ ≤ (2 * C_b * B_sch) * (t ^ 2)⁻¹ := hbound2
        _ ≤ (2 * C_b * B_sch) * (2 * (1 + t ^ 2)⁻¹) :=
            mul_le_mul_of_nonneg_left hfrac (by positivity)
        _ = 4 * C_b * B_sch * (1 + t ^ 2)⁻¹ := by ring
  calc ∫ t : ℝ, ‖φ t‖
      ≤ ∫ t : ℝ, (4 * C_b * B_sch) * (1 + t ^ 2)⁻¹ :=
        integral_mono (φ.integrable (μ := volume)).norm
          (integrable_inv_one_add_sq.const_mul (4 * C_b * B_sch)) hpt
    _ = (4 * C_b * B_sch) * ∫ t : ℝ, (1 + t ^ 2)⁻¹ := integral_const_mul _ _
    _ = 4 * Real.pi * C_b * B_sch := by rw [integral_univ_inv_one_add_sq]; ring

private lemma schwartz_conv_reproducing (c C_b : ℝ)
    (φ₀ φ : SchwartzMap ℝ ℂ)
    (hsupp : ∀ ρ : ℝ, (∫ t : ℝ, φ t * ePhase (-(t * ρ))) ≠ 0 → c ≤ |ρ| ∧ |ρ| ≤ C_b)
    (hone : ∀ ρ : ℝ, c ≤ |ρ| → |ρ| ≤ C_b → (∫ t : ℝ, φ₀ t * ePhase (-(t * ρ))) = 1)
    (τ : ℝ) :
    (∫ s : ℝ, φ₀ (τ - s) * φ s) = φ τ := by
  have hinv₀ : ∀ u : ℝ, φ₀ u = ∫ ρ : ℝ, (𝓕 φ₀ : 𝓢(ℝ, ℂ)) ρ * ePhase (u * ρ) := fun u => by
    have h1 : φ₀ u = (𝓕⁻ (𝓕 φ₀) : 𝓢(ℝ, ℂ)) u := by rw [fourierInv_fourier_eq]
    rw [h1, SchwartzMap.fourierInv_coe, fourierInv_1d_eq_le]
  have hinvφ : φ τ = ∫ ρ : ℝ, (𝓕 φ : 𝓢(ℝ, ℂ)) ρ * ePhase (τ * ρ) := by
    have h1 : φ τ = (𝓕⁻ (𝓕 φ) : 𝓢(ℝ, ℂ)) τ := by rw [fourierInv_fourier_eq]
    rw [h1, SchwartzMap.fourierInv_coe, fourierInv_1d_eq_le]
  have hint_prod : Integrable (fun p : ℝ × ℝ =>
      ((𝓕 φ₀ : 𝓢(ℝ, ℂ)) p.2 * ePhase ((τ - p.1) * p.2)) * φ p.1) (volume.prod volume) := by
    have hcont : Continuous (fun p : ℝ × ℝ =>
        ((𝓕 φ₀ : 𝓢(ℝ, ℂ)) p.2 * ePhase ((τ - p.1) * p.2)) * φ p.1) :=
      (((𝓕 φ₀ : 𝓢(ℝ, ℂ)).continuous.comp continuous_snd).mul
        (continuous_ePhase.comp ((continuous_const.sub continuous_fst).mul continuous_snd))).mul
        (φ.continuous.comp continuous_fst)
    have hdom : Integrable (fun p : ℝ × ℝ => ‖φ p.1‖ * ‖(𝓕 φ₀ : 𝓢(ℝ, ℂ)) p.2‖)
        (volume.prod volume) :=
      (φ.integrable (μ := volume)).norm.mul_prod ((𝓕 φ₀ : 𝓢(ℝ, ℂ)).integrable (μ := volume)).norm
    refine hdom.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun p => ?_)
    rw [norm_mul, norm_mul, norm_ePhase, mul_one, mul_comm]
  calc ∫ s : ℝ, φ₀ (τ - s) * φ s
      = ∫ s : ℝ, (∫ ρ : ℝ, ((𝓕 φ₀ : 𝓢(ℝ, ℂ)) ρ * ePhase ((τ - s) * ρ)) * φ s) := by
          refine integral_congr_ae (Eventually.of_forall fun s => ?_)
          dsimp only
          rw [hinv₀ (τ - s)]
          exact (integral_mul_const _ _).symm
    _ = ∫ ρ : ℝ, (∫ s : ℝ, ((𝓕 φ₀ : 𝓢(ℝ, ℂ)) ρ * ePhase ((τ - s) * ρ)) * φ s) :=
          integral_integral_swap hint_prod
    _ = ∫ ρ : ℝ, (𝓕 φ₀ : 𝓢(ℝ, ℂ)) ρ * ePhase (τ * ρ) * (𝓕 φ : 𝓢(ℝ, ℂ)) ρ := by
          refine integral_congr_ae (Eventually.of_forall fun ρ => ?_)
          dsimp only
          have hrew : ∀ s : ℝ, ((𝓕 φ₀ : 𝓢(ℝ, ℂ)) ρ * ePhase ((τ - s) * ρ)) * φ s =
              ((𝓕 φ₀ : 𝓢(ℝ, ℂ)) ρ * ePhase (τ * ρ)) * (φ s * ePhase (-(s * ρ))) := by
            intro s
            have harg : (τ - s) * ρ = τ * ρ + -(s * ρ) := by ring
            rw [harg, ePhase_add]; ring
          simp_rw [hrew]
          rw [integral_const_mul, ← fourier_1d_eq_le, ← SchwartzMap.fourier_coe]
    _ = ∫ ρ : ℝ, (𝓕 φ : 𝓢(ℝ, ℂ)) ρ * ePhase (τ * ρ) := by
          refine integral_congr_ae (Eventually.of_forall fun ρ => ?_)
          dsimp only
          by_cases h0 : (𝓕 φ : 𝓢(ℝ, ℂ)) ρ = 0
          · simp [h0]
          · have hne : (∫ t : ℝ, φ t * ePhase (-(t * ρ))) ≠ 0 := by
              rwa [← fourier_1d_eq_le, ← SchwartzMap.fourier_coe]
            have hband := hsupp ρ hne
            have h1 : (𝓕 φ₀ : 𝓢(ℝ, ℂ)) ρ = 1 := by
              rw [SchwartzMap.fourier_coe, fourier_1d_eq_le]
              exact hone ρ hband.1 hband.2
            rw [h1, one_mul, mul_comm]
    _ = φ τ := hinvφ.symm

private lemma dualExtOp_factor_reproducing {d : ℕ} (hd : 3 ≤ d)
    (c C_b : ℝ) (_hc : 0 < c) (_hcb : c < C_b)
    (φ₀ φ : SchwartzMap ℝ ℂ)
    (hsupp : ∀ ρ : ℝ, (∫ t : ℝ, φ t * ePhase (-(t * ρ))) ≠ 0 → c ≤ |ρ| ∧ |ρ| ≤ C_b)
    (hone : ∀ ρ : ℝ, c ≤ |ρ| → |ρ| ≤ C_b → (∫ t : ℝ, φ₀ t * ePhase (-(t * ρ))) = 1)
    (g : Metric.sphere (0 : Space d) 1 × ℝ → ℂ)
    (hg_meas : AEStronglyMeasurable g ((volume : Measure (Space d)).toSphere.prod volume))
    (hg_int : Integrable g ((volume : Measure (Space d)).toSphere.prod volume))
    (_hg_fin : eLpNorm g (ENNReal.ofReal (qCrit d))
      ((volume : Measure (Space d)).toSphere.prod volume) ≠ ⊤) :
    ∃ h : Metric.sphere (0 : Space d) 1 × ℝ → ℂ,
      AEStronglyMeasurable h ((volume : Measure (Space d)).toSphere.prod volume) ∧
      Integrable h ((volume : Measure (Space d)).toSphere.prod volume) ∧
      (∀ P : Param d, dualExtOp (fun t => φ t) g P = dualExtOp (fun t => φ₀ t) h P) ∧
      eLpNorm h (ENNReal.ofReal (qCrit d))
          ((volume : Measure (Space d)).toSphere.prod volume) ≤
        ENNReal.ofReal (∫ t : ℝ, ‖φ t‖) *
          eLpNorm g (ENNReal.ofReal (qCrit d))
            ((volume : Measure (Space d)).toSphere.prod volume) := by
  set σ : Measure (Metric.sphere (0 : Space d) 1) := (volume : Measure (Space d)).toSphere
  set μ : Measure (Metric.sphere (0 : Space d) 1 × ℝ) := σ.prod volume
  let h : Metric.sphere (0 : Space d) 1 × ℝ → ℂ := fun z =>
    ∫ t : ℝ, φ (z.2 - t) * g (z.1, t)
  have hmeas_F : AEStronglyMeasurable
      (fun p : (Metric.sphere (0 : Space d) 1 × ℝ) × ℝ => φ (p.1.2 - p.2) * g (p.1.1, p.2))
      (μ.prod volume) := by
    have hphi_m : AEStronglyMeasurable
        (fun p : (Metric.sphere (0 : Space d) 1 × ℝ) × ℝ => φ (p.1.2 - p.2)) (μ.prod volume) :=
      (φ.continuous.comp ((continuous_snd.comp continuous_fst).sub continuous_snd)).aestronglyMeasurable
    have hqmp : Measure.QuasiMeasurePreserving
        (fun p : (Metric.sphere (0 : Space d) 1 × ℝ) × ℝ => (p.1.1, p.2))
        (μ.prod volume) μ := by
      let sw : (Metric.sphere (0 : Space d) 1 × ℝ) × ℝ → (Metric.sphere (0 : Space d) 1 × ℝ) × ℝ :=
        fun p => ((p.1.1, p.2), p.1.2)
      have hsw_meas : Measurable sw := by fun_prop
      have hsw_mp : MeasurePreserving sw (μ.prod volume) (μ.prod volume) := by
        refine ⟨hsw_meas, Measure.ext fun s hs => ?_⟩
        rw [Measure.map_apply hsw_meas hs]
        have hind_lhs : (μ.prod volume) (sw ⁻¹' s) =
            ∫⁻ p, (s.indicator (fun _ => (1 : ℝ≥0∞))) (sw p) ∂(μ.prod volume) := by
          rw [← setLIntegral_one, ← lintegral_indicator (hsw_meas hs)]
          refine lintegral_congr fun p => ?_
          by_cases hp : sw p ∈ s <;> simp [Set.indicator_apply, hp]
        have hind_rhs : (μ.prod volume) s =
            ∫⁻ p, (s.indicator (fun _ => (1 : ℝ≥0∞))) p ∂(μ.prod volume) := by
          rw [← setLIntegral_one, ← lintegral_indicator hs]
        rw [hind_lhs, hind_rhs]
        have hm_ind : Measurable (s.indicator (fun _ => (1 : ℝ≥0∞))) :=
          measurable_const.indicator hs
        have hm_sw : Measurable (fun p : (Metric.sphere (0 : Space d) 1 × ℝ) × ℝ =>
            s.indicator (fun _ => (1 : ℝ≥0∞)) (sw p)) := hm_ind.comp hsw_meas
        rw [lintegral_prod _ hm_sw.aemeasurable,
            lintegral_prod _ hm_ind.aemeasurable,
            lintegral_prod _ (Measurable.lintegral_prod_right' hm_sw).aemeasurable,
            lintegral_prod _ (Measurable.lintegral_prod_right' hm_ind).aemeasurable]
        refine lintegral_congr fun u => ?_
        have hm_u : Measurable (fun q : ℝ × ℝ => s.indicator (fun _ => (1 : ℝ≥0∞)) ((u, q.2), q.1)) :=
          hm_ind.comp (((measurable_const.prodMk measurable_snd).prodMk measurable_fst))
        exact lintegral_lintegral_swap hm_u.aemeasurable
      exact Measure.quasiMeasurePreserving_fst.comp hsw_mp.quasiMeasurePreserving
    exact hphi_m.mul (hg_meas.comp_quasiMeasurePreserving hqmp)
  have hg_ae_meas : ∀ᵐ u ∂σ, AEStronglyMeasurable (fun t : ℝ => g (u, t)) volume := by
    have hmk := hg_meas.stronglyMeasurable_mk
    have hae : g =ᵐ[μ] hg_meas.mk g := hg_meas.ae_eq_mk
    have hae_u : ∀ᵐ u ∂σ, ∀ᵐ t : ℝ ∂volume, g (u, t) = hg_meas.mk g (u, t) :=
      Measure.ae_ae_of_ae_prod hae
    filter_upwards [hae_u] with u hu
    exact (hmk.comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable.congr
      (hu.mono fun _ h => h.symm)
  have hh_meas : AEStronglyMeasurable h μ := hmeas_F.integral_prod_right'
  have hphi_L1 : Integrable (fun t : ℝ => ‖φ t‖) volume := (φ.integrable (μ := volume)).norm
  have hphi_L1_nn : 0 ≤ ∫ t : ℝ, ‖φ t‖ := integral_nonneg fun _ => norm_nonneg _
  have hphi_lint : ∫⁻ t : ℝ, ‖φ t‖ₑ = ENNReal.ofReal (∫ t : ℝ, ‖φ t‖) := by
    rw [ofReal_integral_eq_lintegral_ofReal hphi_L1 (Eventually.of_forall fun _ => norm_nonneg _)]
    exact lintegral_congr fun t => (ofReal_norm_eq_eNorm_le (φ t)).symm
  have hh_int : Integrable h μ := by
    refine ⟨hh_meas, ?_⟩
    have hpt : ∀ z : Metric.sphere (0 : Space d) 1 × ℝ,
        ‖h z‖ₑ ≤ ∫⁻ t : ℝ, ‖φ (z.2 - t)‖ₑ * ‖g (z.1, t)‖ₑ := fun z =>
      (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun t => by rw [eNorm_mul])
    have hm_prod : AEMeasurable
        (fun p : (Metric.sphere (0 : Space d) 1 × ℝ) × ℝ => ‖φ (p.1.2 - p.2)‖ₑ * ‖g (p.1.1, p.2)‖ₑ)
        (μ.prod volume) :=
      hmeas_F.eNorm.congr (Eventually.of_forall fun p => eNorm_mul _ _)
    calc ∫⁻ z, ‖h z‖ₑ ∂μ
        ≤ ∫⁻ z, (∫⁻ t : ℝ, ‖φ (z.2 - t)‖ₑ * ‖g (z.1, t)‖ₑ) ∂μ := lintegral_mono hpt
      _ = ∫⁻ u, (∫⁻ s : ℝ, ∫⁻ t : ℝ, ‖φ (s - t)‖ₑ * ‖g (u, t)‖ₑ) ∂σ := by
          rw [lintegral_prod _ (AEMeasurable.lintegral_prod_right' hm_prod)]
      _ = ∫⁻ u, ((∫⁻ t : ℝ, ‖φ t‖ₑ) * ∫⁻ t : ℝ, ‖g (u, t)‖ₑ) ∂σ := by
          refine lintegral_congr_ae ?_
          filter_upwards [hg_ae_meas] with u hu
          have hm_u : AEMeasurable (fun q : ℝ × ℝ => ‖φ (q.1 - q.2)‖ₑ * ‖g (u, q.2)‖ₑ)
              (volume.prod volume) :=
            ((φ.continuous.comp (continuous_fst.sub continuous_snd)).eNorm.measurable.aemeasurable).mul
              (hu.eNorm.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
          rw [lintegral_lintegral_swap hm_u]
          calc ∫⁻ t : ℝ, ∫⁻ s : ℝ, ‖φ (s - t)‖ₑ * ‖g (u, t)‖ₑ
              = ∫⁻ t : ℝ, (∫⁻ s : ℝ, ‖φ (s - t)‖ₑ) * ‖g (u, t)‖ₑ := by
                refine lintegral_congr fun t =>
                  lintegral_mul_const _ ((φ.continuous.comp (continuous_id.sub continuous_const)).eNorm.measurable)
            _ = ∫⁻ t : ℝ, (∫⁻ r : ℝ, ‖φ r‖ₑ) * ‖g (u, t)‖ₑ := by
                refine lintegral_congr fun t => by
                  rw [lintegral_sub_right_eq_self (fun r : ℝ => ‖φ r‖ₑ) t]
            _ = (∫⁻ r : ℝ, ‖φ r‖ₑ) * ∫⁻ t : ℝ, ‖g (u, t)‖ₑ :=
                lintegral_const_mul'' _ hu.eNorm
      _ = (∫⁻ t : ℝ, ‖φ t‖ₑ) * ∫⁻ z, ‖g z‖ₑ ∂μ := by
          rw [lintegral_const_mul'' _ (AEMeasurable.lintegral_prod_right' hg_meas.eNorm),
              ← lintegral_prod _ hg_meas.eNorm]
      _ < ⊤ := ENNReal.mul_lt_top (by rw [hphi_lint]; exact ENNReal.ofReal_lt_top) hg_int.2
  have hP_eq : ∀ P : Param d, dualExtOp (fun t => φ t) g P = dualExtOp (fun t => φ₀ t) h P := by
    intro P
    unfold dualExtOp
    have hg_int_ae : ∀ᵐ u ∂σ, Integrable (fun t : ℝ => g (u, t)) volume := hg_int.prod_right_ae
    refine integral_congr_ae ?_
    filter_upwards [hg_int_ae] with u hu
    dsimp only [h]
    have hprod_int : Integrable (fun p : ℝ × ℝ =>
        φ₀ (piProj (u : Space d) P - p.1) * (φ (p.1 - p.2) * g (u, p.2))) (volume.prod volume) := by
      have hm1 : AEStronglyMeasurable (fun p : ℝ × ℝ => φ₀ (piProj (u : Space d) P - p.1))
          (volume.prod volume) :=
        (φ₀.continuous.comp (continuous_const.sub continuous_fst)).aestronglyMeasurable
      have hm2 : AEStronglyMeasurable (fun p : ℝ × ℝ => φ (p.1 - p.2)) (volume.prod volume) :=
        (φ.continuous.comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable
      have hm3 : AEStronglyMeasurable (fun p : ℝ × ℝ => g (u, p.2)) (volume.prod volume) :=
        hu.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
      refine ⟨hm1.mul (hm2.mul hm3), ?_⟩
      have hnorm : (∫⁻ p : ℝ × ℝ, ‖φ₀ (piProj (u : Space d) P - p.1) * (φ (p.1 - p.2) * g (u, p.2))‖ₑ) =
          ∫⁻ p : ℝ × ℝ, ‖φ₀ (piProj (u : Space d) P - p.1)‖ₑ * (‖φ (p.1 - p.2)‖ₑ * ‖g (u, p.2)‖ₑ) :=
        lintegral_congr fun p => by rw [eNorm_mul, eNorm_mul]
      change (∫⁻ p : ℝ × ℝ, ‖φ₀ (piProj (u : Space d) P - p.1) * (φ (p.1 - p.2) * g (u, p.2))‖ₑ) < ⊤
      rw [hnorm]
      have hm_n : AEMeasurable (fun p : ℝ × ℝ =>
          ‖φ₀ (piProj (u : Space d) P - p.1)‖ₑ * (‖φ (p.1 - p.2)‖ₑ * ‖g (u, p.2)‖ₑ))
          (volume.prod volume) :=
        (hm1.eNorm).mul ((hm2.eNorm).mul hm3.eNorm)
      rw [Measure.volume_eq_prod, lintegral_prod _ hm_n]
      obtain ⟨C₀, hC₀⟩ := φ₀.decay' 0 0
      have hφ₀_le : ∀ x : ℝ, ‖φ₀ x‖ₑ ≤ ENNReal.ofReal (max C₀ 0) := fun x => by
        rw [← ofReal_norm_eq_eNorm_le]
        refine ENNReal.ofReal_le_ofReal ?_
        have := hC₀ x
        simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at this
        change ‖φ₀ x‖ ≤ C₀ at this
        exact this.trans (le_max_left _ _)
      have hbound : ∫⁻ s : ℝ, ∫⁻ t : ℝ, ‖φ₀ (piProj (u : Space d) P - s)‖ₑ *
            (‖φ (s - t)‖ₑ * ‖g (u, t)‖ₑ) ≤
          ENNReal.ofReal (max C₀ 0) * ((∫⁻ r : ℝ, ‖φ r‖ₑ) * ∫⁻ t : ℝ, ‖g (u, t)‖ₑ) := by
        have hstep1 : ∀ s : ℝ, ∫⁻ t : ℝ, ‖φ₀ (piProj (u : Space d) P - s)‖ₑ *
              (‖φ (s - t)‖ₑ * ‖g (u, t)‖ₑ) ≤
            ENNReal.ofReal (max C₀ 0) * ∫⁻ t : ℝ, ‖φ (s - t)‖ₑ * ‖g (u, t)‖ₑ := fun s => by
          have hm_t : AEMeasurable (fun t : ℝ => ‖φ (s - t)‖ₑ * ‖g (u, t)‖ₑ) volume :=
            ((φ.continuous.comp (continuous_const.sub continuous_id)).eNorm.measurable.aemeasurable).mul
              hu.aestronglyMeasurable.eNorm
          rw [← lintegral_const_mul'' _ hm_t]
          exact lintegral_mono fun t => mul_le_mul' (hφ₀_le _) le_rfl
        have hm_st : AEMeasurable (fun p : ℝ × ℝ => ‖φ (p.1 - p.2)‖ₑ * ‖g (u, p.2)‖ₑ)
            (volume.prod volume) :=
          ((φ.continuous.comp (continuous_fst.sub continuous_snd)).eNorm.measurable.aemeasurable).mul
            (hu.aestronglyMeasurable.eNorm.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
        calc _ ≤ ∫⁻ s : ℝ, ENNReal.ofReal (max C₀ 0) * ∫⁻ t : ℝ, ‖φ (s - t)‖ₑ * ‖g (u, t)‖ₑ :=
              lintegral_mono hstep1
          _ = ENNReal.ofReal (max C₀ 0) * ∫⁻ s : ℝ, ∫⁻ t : ℝ, ‖φ (s - t)‖ₑ * ‖g (u, t)‖ₑ :=
              lintegral_const_mul'' _ (AEMeasurable.lintegral_prod_right' hm_st)
          _ = ENNReal.ofReal (max C₀ 0) * ∫⁻ t : ℝ, ∫⁻ s : ℝ, ‖φ (s - t)‖ₑ * ‖g (u, t)‖ₑ := by
              rw [lintegral_lintegral_swap hm_st]
          _ = ENNReal.ofReal (max C₀ 0) * ((∫⁻ r : ℝ, ‖φ r‖ₑ) * ∫⁻ t : ℝ, ‖g (u, t)‖ₑ) := by
              congr 1
              calc ∫⁻ t : ℝ, ∫⁻ s : ℝ, ‖φ (s - t)‖ₑ * ‖g (u, t)‖ₑ
                  = ∫⁻ t : ℝ, (∫⁻ s : ℝ, ‖φ (s - t)‖ₑ) * ‖g (u, t)‖ₑ :=
                    lintegral_congr fun t =>
                      lintegral_mul_const _ ((φ.continuous.comp (continuous_id.sub continuous_const)).eNorm.measurable)
                _ = ∫⁻ t : ℝ, (∫⁻ r : ℝ, ‖φ r‖ₑ) * ‖g (u, t)‖ₑ :=
                    lintegral_congr fun t => by rw [lintegral_sub_right_eq_self (fun r : ℝ => ‖φ r‖ₑ) t]
                _ = (∫⁻ r : ℝ, ‖φ r‖ₑ) * ∫⁻ t : ℝ, ‖g (u, t)‖ₑ :=
                    lintegral_const_mul'' _ hu.aestronglyMeasurable.eNorm
      exact lt_of_le_of_lt hbound
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
          (ENNReal.mul_lt_top (by rw [hphi_lint]; exact ENNReal.ofReal_lt_top) hu.2))
    symm
    calc ∫ s : ℝ, φ₀ (piProj (u : Space d) P - s) * (∫ t : ℝ, φ (s - t) * g (u, t))
        = ∫ s : ℝ, ∫ t : ℝ, φ₀ (piProj (u : Space d) P - s) * (φ (s - t) * g (u, t)) :=
          integral_congr_ae (Eventually.of_forall fun s => (integral_const_mul _ _).symm)
      _ = ∫ t : ℝ, ∫ s : ℝ, φ₀ (piProj (u : Space d) P - s) * (φ (s - t) * g (u, t)) :=
          integral_integral_swap hprod_int
      _ = ∫ t : ℝ, (∫ s : ℝ, φ₀ (piProj (u : Space d) P - s) * φ (s - t)) * g (u, t) := by
          refine integral_congr_ae (Eventually.of_forall fun t => ?_)
          dsimp only
          rw [← integral_mul_const]
          refine integral_congr_ae (Eventually.of_forall fun s => ?_)
          dsimp only; ring
      _ = ∫ t : ℝ, φ (piProj (u : Space d) P - t) * g (u, t) := by
          refine integral_congr_ae (Eventually.of_forall fun t => ?_)
          dsimp only
          congr 1
          have h1 : (∫ s : ℝ, φ₀ (piProj (u : Space d) P - s) * φ (s - t)) =
              ∫ r : ℝ, φ₀ ((piProj (u : Space d) P - t) - r) * φ r := by
            have hsub := integral_add_right_eq_self (μ := (volume : Measure ℝ))
              (fun s : ℝ => φ₀ (piProj (u : Space d) P - s) * φ (s - t)) t
            rw [← hsub]
            refine integral_congr_ae (Eventually.of_forall fun r => ?_)
            dsimp only
            have ha : piProj (u : Space d) P - (r + t) = (piProj (u : Space d) P - t) - r := by ring
            have hb : r + t - t = r := by ring
            rw [ha, hb]
          rw [h1]
          exact schwartz_conv_reproducing c C_b φ₀ φ hsupp hone (piProj (u : Space d) P - t)
  -- Young's inequality in 1D integrated over `u ∈ 𝕊^{d-1}`
  have hh_lp : eLpNorm h (ENNReal.ofReal (qCrit d)) μ ≤
      ENNReal.ofReal (∫ t : ℝ, ‖φ t‖) * eLpNorm g (ENNReal.ofReal (qCrit d)) μ := by
    have hp0 : 0 < pCrit d := pCrit_pos hd
    have hq0 : 0 < qCrit d := qCrit_pos hd
    have hq_ne0 : ENNReal.ofReal (qCrit d) ≠ 0 := (ENNReal.ofReal_pos.mpr hq0).ne'
    have hq_netop : ENNReal.ofReal (qCrit d) ≠ ⊤ := ENNReal.ofReal_ne_top
    have hqp : (qCrit d).HolderConjugate (pCrit d) := (pCrit_holderConjugate_qCrit hd).symm
    have hconj : 1 / pCrit d + 1 / qCrit d = 1 := inv_pCrit_add_inv_qCrit hd
    set C_φ : ℝ := ∫ t : ℝ, ‖φ t‖
    have hpt_u : ∀ᵐ u ∂σ,
        (∫⁻ s : ℝ, ‖h (u, s)‖ₑ ^ qCrit d) ≤
          ENNReal.ofReal (C_φ ^ qCrit d) * (∫⁻ t : ℝ, ‖g (u, t)‖ₑ ^ qCrit d) := by
      filter_upwards [hg_ae_meas] with u hu
      have hpt_s : ∀ s : ℝ,
          ‖h (u, s)‖ₑ ^ qCrit d ≤
            (∫⁻ t : ℝ, ‖g (u, t)‖ₑ ^ qCrit d * ‖φ (s - t)‖ₑ) *
              (ENNReal.ofReal C_φ) ^ (qCrit d / pCrit d) := by
        intro s
        have hnorm : ‖h (u, s)‖ₑ ≤ ∫⁻ t : ℝ, ‖g (u, t)‖ₑ * ‖φ (s - t)‖ₑ :=
          (eNorm_integral_le_lintegral_eNorm _).trans
            (lintegral_mono fun t => by rw [eNorm_mul, mul_comm])
        have hsplit : ∀ t : ℝ, ‖g (u, t)‖ₑ * ‖φ (s - t)‖ₑ =
            (‖g (u, t)‖ₑ * ‖φ (s - t)‖ₑ ^ (1 / qCrit d)) * (‖φ (s - t)‖ₑ ^ (1 / pCrit d)) := by
          intro t
          rw [mul_assoc, ← ENNReal.rpow_add_of_nonneg (1 / qCrit d) (1 / pCrit d)
            (div_nonneg zero_le_one hq0.le) (div_nonneg zero_le_one hp0.le)]
          have : 1 / qCrit d + 1 / pCrit d = 1 := by linarith
          rw [this, ENNReal.rpow_one]
        have hm1 : AEMeasurable (fun t : ℝ => ‖g (u, t)‖ₑ * ‖φ (s - t)‖ₑ ^ (1 / qCrit d)) volume :=
          hu.eNorm.mul
            ((φ.continuous.comp (continuous_const.sub continuous_id)).eNorm.measurable.pow_const _).aemeasurable
        have hm2 : AEMeasurable (fun t : ℝ => ‖φ (s - t)‖ₑ ^ (1 / pCrit d)) volume :=
          ((φ.continuous.comp (continuous_const.sub continuous_id)).eNorm.measurable.pow_const _).aemeasurable
        have hhold : ∫⁻ t : ℝ, ‖g (u, t)‖ₑ * ‖φ (s - t)‖ₑ ≤
            (∫⁻ t : ℝ, ‖g (u, t)‖ₑ ^ qCrit d * ‖φ (s - t)‖ₑ) ^ (1 / qCrit d) *
              (∫⁻ t : ℝ, ‖φ (s - t)‖ₑ) ^ (1 / pCrit d) := by
          simp_rw [hsplit]
          refine (ENNReal.lintegral_mul_le_Lp_mul_Lq volume hqp hm1 hm2).trans
            (mul_le_mul' (ENNReal.rpow_le_rpow (lintegral_mono fun t => ?_) (by positivity))
              (ENNReal.rpow_le_rpow (lintegral_mono fun t => ?_) (by positivity)))
          · rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ← ENNReal.rpow_mul,
                one_div_mul_cancel hq0.ne', ENNReal.rpow_one]
          · rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
        have hshift : ∫⁻ t : ℝ, ‖φ (s - t)‖ₑ = ENNReal.ofReal C_φ := by
          rw [lintegral_sub_left_eq_self (fun r : ℝ => ‖φ r‖ₑ) s, hphi_lint]
        have hle := (hnorm.trans hhold).trans (by rw [hshift])
        calc ‖h (u, s)‖ₑ ^ qCrit d
            ≤ ((∫⁻ t : ℝ, ‖g (u, t)‖ₑ ^ qCrit d * ‖φ (s - t)‖ₑ) ^ (1 / qCrit d) *
                (ENNReal.ofReal C_φ) ^ (1 / pCrit d)) ^ qCrit d :=
              ENNReal.rpow_le_rpow hle hq0.le
          _ = (∫⁻ t : ℝ, ‖g (u, t)‖ₑ ^ qCrit d * ‖φ (s - t)‖ₑ) *
                (ENNReal.ofReal C_φ) ^ (qCrit d / pCrit d) := by
              rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ← ENNReal.rpow_mul,
                  one_div_mul_cancel hq0.ne', ENNReal.rpow_one, ← ENNReal.rpow_mul,
                  show 1 / pCrit d * qCrit d = qCrit d / pCrit d by ring]
      have hm_st : AEMeasurable (fun q : ℝ × ℝ => ‖g (u, q.2)‖ₑ ^ qCrit d * ‖φ (q.1 - q.2)‖ₑ)
          (volume.prod volume) :=
        ((hu.eNorm.pow_const _).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd).mul
          ((φ.continuous.comp (continuous_fst.sub continuous_snd)).eNorm.measurable.aemeasurable)
      calc ∫⁻ s : ℝ, ‖h (u, s)‖ₑ ^ qCrit d
          ≤ ∫⁻ s : ℝ, (∫⁻ t : ℝ, ‖g (u, t)‖ₑ ^ qCrit d * ‖φ (s - t)‖ₑ) *
              (ENNReal.ofReal C_φ) ^ (qCrit d / pCrit d) := lintegral_mono hpt_s
        _ = (∫⁻ s : ℝ, ∫⁻ t : ℝ, ‖g (u, t)‖ₑ ^ qCrit d * ‖φ (s - t)‖ₑ) *
              (ENNReal.ofReal C_φ) ^ (qCrit d / pCrit d) :=
            lintegral_mul_const'' _ (AEMeasurable.lintegral_prod_right' hm_st)
        _ = (∫⁻ t : ℝ, ∫⁻ s : ℝ, ‖g (u, t)‖ₑ ^ qCrit d * ‖φ (s - t)‖ₑ) *
              (ENNReal.ofReal C_φ) ^ (qCrit d / pCrit d) := by
            rw [lintegral_lintegral_swap hm_st]
        _ = (∫⁻ t : ℝ, ‖g (u, t)‖ₑ ^ qCrit d * ENNReal.ofReal C_φ) *
              (ENNReal.ofReal C_φ) ^ (qCrit d / pCrit d) := by
            congr 1
            refine lintegral_congr fun t => ?_
            have hm_phi : Measurable (fun s : ℝ => ‖φ (s - t)‖ₑ) :=
              (φ.continuous.comp (continuous_id.sub continuous_const)).eNorm.measurable
            rw [lintegral_const_mul _ hm_phi,
                lintegral_sub_right_eq_self (fun r : ℝ => ‖φ r‖ₑ) t, hphi_lint]
        _ = ENNReal.ofReal (C_φ ^ qCrit d) * ∫⁻ t : ℝ, ‖g (u, t)‖ₑ ^ qCrit d := by
            rw [lintegral_mul_const'' _ (hu.eNorm.pow_const _), mul_assoc, mul_comm]
            congr 1
            have h1 : ENNReal.ofReal C_φ * ENNReal.ofReal C_φ ^ (qCrit d / pCrit d) =
                ENNReal.ofReal C_φ ^ (1 : ℝ) * ENNReal.ofReal C_φ ^ (qCrit d / pCrit d) := by
              rw [ENNReal.rpow_one]
            have hq_eq : 1 + qCrit d / pCrit d = qCrit d := by
              have hpne : pCrit d ≠ 0 := hp0.ne'
              have hqne : qCrit d ≠ 0 := hq0.ne'
              field_simp at hconj ⊢
              nlinarith
            rw [h1, ← ENNReal.rpow_add_of_nonneg (1 : ℝ) (qCrit d / pCrit d) zero_le_one
                  (div_nonneg hq0.le hp0.le),
                hq_eq, ENNReal.ofReal_rpow_of_nonneg hphi_L1_nn hq0.le]
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq_ne0 hq_netop hh_meas,
        eLpNorm_eq_lintegral_rpow_eNorm_toReal hq_ne0 hq_netop hg_meas,
        ENNReal.toReal_ofReal hq0.le]
    have htot : ∫⁻ z, ‖h z‖ₑ ^ qCrit d ∂μ ≤
        ENNReal.ofReal (C_φ ^ qCrit d) * ∫⁻ z, ‖g z‖ₑ ^ qCrit d ∂μ := by
      rw [lintegral_prod _ (hh_meas.eNorm.pow_const _),
          lintegral_prod _ (hg_meas.eNorm.pow_const _)]
      calc ∫⁻ u, (∫⁻ s : ℝ, ‖h (u, s)‖ₑ ^ qCrit d) ∂σ
          ≤ ∫⁻ u, (ENNReal.ofReal (C_φ ^ qCrit d) * (∫⁻ t : ℝ, ‖g (u, t)‖ₑ ^ qCrit d)) ∂σ :=
            lintegral_mono_ae hpt_u
        _ = ENNReal.ofReal (C_φ ^ qCrit d) * ∫⁻ u, (∫⁻ t : ℝ, ‖g (u, t)‖ₑ ^ qCrit d) ∂σ :=
            lintegral_const_mul'' _ (AEMeasurable.lintegral_prod_right' (hg_meas.eNorm.pow_const _))
    calc (∫⁻ z, ‖h z‖ₑ ^ qCrit d ∂μ) ^ (1 / qCrit d)
        ≤ (ENNReal.ofReal (C_φ ^ qCrit d) * ∫⁻ z, ‖g z‖ₑ ^ qCrit d ∂μ) ^ (1 / qCrit d) :=
          ENNReal.rpow_le_rpow htot (by positivity)
      _ = ENNReal.ofReal C_φ * (∫⁻ z, ‖g z‖ₑ ^ qCrit d ∂μ) ^ (1 / qCrit d) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
              ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
              ← Real.rpow_mul hphi_L1_nn, mul_one_div_cancel hq0.ne', Real.rpow_one]
  exact ⟨h, hh_meas, hh_int, hP_eq, hh_lp⟩

private lemma lintegral_one_add_norm_rpow_lt_top_le {d : ℕ} (hd : 3 ≤ d) :
    ∫⁻ u : Space d, ENNReal.ofReal ((1 + ‖u‖) ^ (-((d + 1 : ℕ) : ℝ))) < ⊤ := by
  haveI : Nontrivial (Space d) := by
    have hpos : 0 < d := by omega
    refine ⟨⟨0, EuclideanSpace.single ⟨0, hpos⟩ 1, ?_⟩⟩
    intro h0
    have := congr_arg (fun x : Space d => x ⟨0, hpos⟩) h0
    simp at this
  have hrad : Integrable (fun u : Space d => (1 + ‖u‖) ^ (-((d + 1 : ℕ) : ℝ))) volume := by
    rw [integrable_fun_norm_addHaar (μ := (volume : Measure (Space d)))
      (f := fun r : ℝ => (1 + r) ^ (-((d + 1 : ℕ) : ℝ)))]
    have hdim : Module.finrank ℝ (Space d) = d := finrank_euclideanSpace_fin
    rw [hdim]
    have hdom : IntegrableOn (fun y : ℝ => 2 * (1 + y ^ 2)⁻¹) (Ioi 0) volume :=
      (integrable_inv_one_add_sq.const_mul 2).integrableOn
    refine hdom.mono' ?_ ?_
    · have hc : ContinuousOn (fun y : ℝ => y ^ (d - 1) • (1 + y) ^ (-((d + 1 : ℕ) : ℝ))) (Ioi 0) := by
        refine (continuous_pow (d - 1)).continuousOn.smul ?_
        refine (continuous_const.add continuous_id).continuousOn.rpow_const fun y hy => ?_
        left
        have hy' : 0 < y := hy
        exact (show (0 : ℝ) < 1 + y by linarith).ne'
      exact hc.aestronglyMeasurable measurableSet_Ioi
    · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun y hy => ?_)
      have hy0 : 0 < y := hy
      have hnn : 0 ≤ y ^ (d - 1) * (1 + y) ^ (-((d + 1 : ℕ) : ℝ)) := by positivity
      rw [smul_eq_mul, Real.norm_of_nonneg hnn]
      have hpow_le : y ^ (d - 1) ≤ (1 + y) ^ (d - 1) :=
        pow_le_pow_left₀ hy0.le (by linarith) (d - 1)
      have hmul : (1 + y) ^ (d - 1) * (1 + y) ^ (-((d + 1 : ℕ) : ℝ)) =
          (1 + y) ^ (-(2 : ℝ)) := by
        rw [← Real.rpow_natCast (1 + y) (d - 1), ← Real.rpow_add (by linarith)]
        congr 1
        rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one, Nat.cast_add, Nat.cast_one]
        ring
      have h1 : (1 + y) ^ (-(2 : ℝ)) ≤ 2 * (1 + y ^ 2)⁻¹ := by
        have hsq : 1 + y ^ 2 ≤ 2 * (1 + y) ^ 2 := by nlinarith
        rw [Real.rpow_neg (by positivity), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
            Real.rpow_natCast, inv_eq_one_div, ← div_eq_mul_inv,
            div_le_div_iff₀ (by positivity) (by positivity)]
        push_cast
        nlinarith
      calc y ^ (d - 1) * (1 + y) ^ (-((d + 1 : ℕ) : ℝ))
          ≤ (1 + y) ^ (d - 1) * (1 + y) ^ (-((d + 1 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_right hpow_le (by positivity)
        _ = (1 + y) ^ (-(2 : ℝ)) := hmul
        _ ≤ 2 * (1 + y ^ 2)⁻¹ := h1
  refine lt_of_le_of_lt (lintegral_mono fun u => ?_) hrad.2
  rw [← ofReal_norm_eq_eNorm_le, Real.norm_of_nonneg (by positivity)]

private lemma schwartz_separated_sum_weight {d : ℕ} (hd : 3 ≤ d) :
    ∃ C_pack : ℝ, 0 < C_pack ∧
      ∀ (Pset : Finset (Param d)), IsParamSeparated 1 Pset →
        ∀ (W : Param d),
          ∑ P ∈ Pset,
            (1 + ‖P.1 - W.1‖) ^ (-((d + 1 : ℕ) : ℝ)) * (1 + |P.2 - W.2|) ^ (-(2 : ℝ)) ≤
              C_pack := by
  set Ix : ℝ≥0∞ := ∫⁻ u : Space d, ENNReal.ofReal ((1 + ‖u‖) ^ (-((d + 1 : ℕ) : ℝ)))
  set Ir : ℝ≥0∞ := ∫⁻ t : ℝ, ENNReal.ofReal ((1 + |t|) ^ (-(2 : ℝ)))
  have hIx_lt : Ix < ⊤ := lintegral_one_add_norm_rpow_lt_top_le hd
  have hIr_lt : Ir < ⊤ := lintegral_one_add_abs_sq_lt_top_le
  set v0 : ℝ≥0∞ := volume (Metric.ball (0 : Space d) (1 / 4)) * volume (Metric.ball (0 : ℝ) (1 / 4))
  have hv0_pos : 0 < v0 :=
    ENNReal.mul_pos (Metric.measure_ball_pos volume 0 (by norm_num)).ne'
      (Metric.measure_ball_pos volume 0 (by norm_num)).ne'
  have hv0_lt : v0 < ⊤ := ENNReal.mul_lt_top measure_ball_lt_top measure_ball_lt_top
  set C_pack : ℝ := 2 ^ (d + 3) * (Ix.toReal * Ir.toReal) / v0.toReal + 1
  have hCpack_pos : 0 < C_pack := by
    have hv0_r : 0 < v0.toReal := ENNReal.toReal_pos hv0_pos.ne' hv0_lt.ne
    have : 0 ≤ 2 ^ (d + 3) * (Ix.toReal * Ir.toReal) / v0.toReal := by positivity
    linarith
  refine ⟨C_pack, hCpack_pos, fun Pset hsep W => ?_⟩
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
      have := Real.le_sqrt (by norm_num)
        (by positivity : 0 ≤ ‖(P - Q).1‖ ^ 2 + (P - Q).2 ^ 2) |>.mp hsep_PQ
      linarith
    have hlt1 : ‖P.1 - Q.1‖ ^ 2 + (P.2 - Q.2) ^ 2 < 1 := by
      have h1sq : ‖P.1 - Q.1‖ ^ 2 < (1 / 2) ^ 2 :=
        sq_lt_sq' (by linarith [norm_nonneg (P.1 - Q.1)]) h1
      have h2sq : (P.2 - Q.2) ^ 2 < (1 / 2) ^ 2 := by
        rw [← sq_abs]; exact sq_lt_sq' (by linarith [abs_nonneg (P.2 - Q.2)]) h2
      linarith
    exact not_lt_of_ge hsq hlt1
  let K : Space d × ℝ → ℝ≥0∞ := fun p =>
    ENNReal.ofReal ((1 + ‖p.1 - W.1‖) ^ (-((d + 1 : ℕ) : ℝ)) * (1 + |p.2 - W.2|) ^ (-(2 : ℝ)))
  have hK_meas : Measurable K := by
    have hc1 : Continuous (fun p : Space d × ℝ => 1 + ‖p.1 - W.1‖) := by fun_prop
    have hc2 : Continuous (fun p : Space d × ℝ => 1 + |p.2 - W.2|) := by fun_prop
    exact ENNReal.measurable_ofReal.comp
      ((hc1.measurable.pow_const _).mul (hc2.measurable.pow_const _))
  have hterm : ∀ P ∈ Pset,
      v0 * ENNReal.ofReal ((1 + ‖P.1 - W.1‖) ^ (-((d + 1 : ℕ) : ℝ)) * (1 + |P.2 - W.2|) ^ (-(2 : ℝ))) ≤
        ENNReal.ofReal (2 ^ (d + 3)) * ∫⁻ p in U P, K p ∂(volume.prod volume) := by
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
        ENNReal.ofReal ((1 + ‖P.1 - W.1‖) ^ (-((d + 1 : ℕ) : ℝ)) * (1 + |P.2 - W.2|) ^ (-(2 : ℝ))) ≤
          ENNReal.ofReal (2 ^ (d + 3)) * K p := by
      rintro ⟨z, s⟩ ⟨hz, hs⟩
      rw [Metric.mem_ball, dist_eq_norm] at hz hs
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hx_le : 1 + ‖z - W.1‖ ≤ 2 * (1 + ‖P.1 - W.1‖) := by
        have htri : ‖z - W.1‖ ≤ ‖z - P.1‖ + ‖P.1 - W.1‖ := by
          simpa [sub_add_sub_cancel] using norm_add_le (z - P.1) (P.1 - W.1)
        linarith [norm_nonneg (P.1 - W.1)]
      have hr_le : 1 + |s - W.2| ≤ 2 * (1 + |P.2 - W.2|) := by
        have hs' : |s - P.2| < 1 / 4 := by simpa [Real.norm_eq_abs] using hs
        have htri : |s - W.2| ≤ |s - P.2| + |P.2 - W.2| := by
          simpa [sub_add_sub_cancel] using abs_add_le (s - P.2) (P.2 - W.2)
        linarith [abs_nonneg (P.2 - W.2)]
      have h1 : (1 + ‖P.1 - W.1‖) ^ (-((d + 1 : ℕ) : ℝ)) ≤
          2 ^ (d + 1) * (1 + ‖z - W.1‖) ^ (-((d + 1 : ℕ) : ℝ)) := by
        have hpow := Real.rpow_le_rpow_of_nonpos (show 0 < 1 + ‖z - W.1‖ by positivity)
          hx_le (neg_nonpos.mpr (Nat.cast_nonneg (d + 1)))
        rw [Real.mul_rpow (by norm_num) (by positivity),
            Real.rpow_neg (by norm_num), Real.rpow_natCast] at hpow
        have h2p : (0 : ℝ) < 2 ^ (d + 1) := by positivity
        have hmul := mul_le_mul_of_nonneg_left hpow h2p.le
        have hcancel : (2 : ℝ) ^ (d + 1) * (((2 : ℝ) ^ (d + 1))⁻¹ *
            (1 + ‖P.1 - W.1‖) ^ (-((d + 1 : ℕ) : ℝ))) =
            (1 + ‖P.1 - W.1‖) ^ (-((d + 1 : ℕ) : ℝ)) := by
          rw [← mul_assoc, mul_inv_cancel₀ h2p.ne', one_mul]
        linarith
      have h2 : (1 + |P.2 - W.2|) ^ (-(2 : ℝ)) ≤ 2 ^ 2 * (1 + |s - W.2|) ^ (-(2 : ℝ)) := by
        have hpow := Real.rpow_le_rpow_of_nonpos (show 0 < 1 + |s - W.2| by positivity)
          hr_le (by norm_num : -(2 : ℝ) ≤ 0)
        rw [Real.mul_rpow (by norm_num) (by positivity),
            Real.rpow_neg (by norm_num), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
            Real.rpow_natCast] at hpow
        nlinarith
      calc (1 + ‖P.1 - W.1‖) ^ (-((d + 1 : ℕ) : ℝ)) * (1 + |P.2 - W.2|) ^ (-(2 : ℝ))
          ≤ (2 ^ (d + 1) * (1 + ‖z - W.1‖) ^ (-((d + 1 : ℕ) : ℝ))) *
              (2 ^ 2 * (1 + |s - W.2|) ^ (-(2 : ℝ))) :=
            mul_le_mul h1 h2 (by positivity) (by positivity)
        _ = 2 ^ (d + 3) * ((1 + ‖z - W.1‖) ^ (-((d + 1 : ℕ) : ℝ)) * (1 + |s - W.2|) ^ (-(2 : ℝ))) := by
            rw [show d + 3 = (d + 1) + 2 by omega, pow_add]; ring
    have hU_meas : MeasurableSet (U P) := measurableSet_ball.prod measurableSet_ball
    calc v0 * ENNReal.ofReal ((1 + ‖P.1 - W.1‖) ^ (-((d + 1 : ℕ) : ℝ)) * (1 + |P.2 - W.2|) ^ (-(2 : ℝ)))
        = ∫⁻ _p in U P, ENNReal.ofReal ((1 + ‖P.1 - W.1‖) ^ (-((d + 1 : ℕ) : ℝ)) *
            (1 + |P.2 - W.2|) ^ (-(2 : ℝ))) ∂(volume.prod volume) := by
          rw [setLIntegral_const, hvolP, mul_comm]
      _ ≤ ∫⁻ p in U P, ENNReal.ofReal (2 ^ (d + 3)) * K p ∂(volume.prod volume) :=
          setLIntegral_mono' hU_meas hpt
      _ = ENNReal.ofReal (2 ^ (d + 3)) * ∫⁻ p in U P, K p ∂(volume.prod volume) :=
          lintegral_const_mul _ hK_meas
  have hsum_enn :
      v0 * ENNReal.ofReal (∑ P ∈ Pset, (1 + ‖P.1 - W.1‖) ^ (-((d + 1 : ℕ) : ℝ)) *
          (1 + |P.2 - W.2|) ^ (-(2 : ℝ))) ≤
        ENNReal.ofReal (2 ^ (d + 3)) * (Ix * Ir) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity), Finset.mul_sum]
    calc ∑ P ∈ Pset, v0 * ENNReal.ofReal ((1 + ‖P.1 - W.1‖) ^ (-((d + 1 : ℕ) : ℝ)) *
            (1 + |P.2 - W.2|) ^ (-(2 : ℝ)))
        ≤ ∑ P ∈ Pset, ENNReal.ofReal (2 ^ (d + 3)) * ∫⁻ p in U P, K p ∂(volume.prod volume) :=
          Finset.sum_le_sum hterm
      _ = ENNReal.ofReal (2 ^ (d + 3)) * ∑ P ∈ Pset, ∫⁻ p in U P, K p ∂(volume.prod volume) := by
          rw [← Finset.mul_sum]
      _ = ENNReal.ofReal (2 ^ (d + 3)) *
            ∫⁻ p in ⋃ P ∈ Pset, U P, K p ∂(volume.prod volume) := by
          congr 1
          exact (lintegral_biUnion_finset hU_disj
            (fun P _ => measurableSet_ball.prod measurableSet_ball) K).symm
      _ ≤ ENNReal.ofReal (2 ^ (d + 3)) * ∫⁻ p, K p ∂(volume.prod volume) :=
          mul_le_mul' le_rfl (setLIntegral_le_lintegral _ _)
      _ = ENNReal.ofReal (2 ^ (d + 3)) * (Ix * Ir) := by
          congr 1
          rw [lintegral_prod _ hK_meas.aemeasurable]
          have hsplit : ∀ z : Space d,
              ∫⁻ s : ℝ, K (z, s) =
                ENNReal.ofReal ((1 + ‖z - W.1‖) ^ (-((d + 1 : ℕ) : ℝ))) * Ir := by
            intro z
            have h1 : ∀ s : ℝ, K (z, s) =
                ENNReal.ofReal ((1 + ‖z - W.1‖) ^ (-((d + 1 : ℕ) : ℝ))) *
                  ENNReal.ofReal ((1 + |s - W.2|) ^ (-(2 : ℝ))) := fun s => by
              dsimp only [K]; rw [ENNReal.ofReal_mul (by positivity)]
            simp_rw [h1]
            rw [lintegral_const_mul _ (by fun_prop)]
            congr 1
            exact lintegral_sub_right_eq_self (fun t : ℝ => ENNReal.ofReal ((1 + |t|) ^ (-(2 : ℝ)))) W.2
          simp_rw [hsplit]
          rw [lintegral_mul_const _ (by fun_prop)]
          congr 1
          exact lintegral_sub_right_eq_self
            (fun u : Space d => ENNReal.ofReal ((1 + ‖u‖) ^ (-((d + 1 : ℕ) : ℝ)))) W.1
  have hv0_r : 0 < v0.toReal := ENNReal.toReal_pos hv0_pos.ne' hv0_lt.ne
  have hto := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top hIx_lt.ne hIr_lt.ne)) hsum_enn
  have hL_to : (v0 * ENNReal.ofReal (∑ P ∈ Pset, (1 + ‖P.1 - W.1‖) ^ (-((d + 1 : ℕ) : ℝ)) *
      (1 + |P.2 - W.2|) ^ (-(2 : ℝ)))).toReal =
      v0.toReal * ∑ P ∈ Pset, (1 + ‖P.1 - W.1‖) ^ (-((d + 1 : ℕ) : ℝ)) * (1 + |P.2 - W.2|) ^ (-(2 : ℝ)) := by
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ => by positivity)]
  have hR_to : (ENNReal.ofReal (2 ^ (d + 3)) * (Ix * Ir)).toReal =
      2 ^ (d + 3) * (Ix.toReal * Ir.toReal) := by
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_mul]
  rw [hL_to, hR_to] at hto
  have hdiv : ∑ P ∈ Pset, (1 + ‖P.1 - W.1‖) ^ (-((d + 1 : ℕ) : ℝ)) * (1 + |P.2 - W.2|) ^ (-(2 : ℝ)) ≤
      2 ^ (d + 3) * (Ix.toReal * Ir.toReal) / v0.toReal :=
    (le_div_iff₀ hv0_r).mpr (by linarith)
  linarith

private lemma dualExtOp_reproducing_kernel {d : ℕ}
    (C_b : ℝ) (hCb : 0 < C_b)
    (φ₀ : SchwartzMap ℝ ℂ)
    (hsupp : ∀ ρ : ℝ, (∫ t : ℝ, φ₀ t * ePhase (-(t * ρ))) ≠ 0 → |ρ| ≤ 2 * C_b) :
    ∃ (ψ_x : 𝓢(Space d, ℂ)) (ψ_r : 𝓢(ℝ, ℂ)),
      ∀ (h : Metric.sphere (0 : Space d) 1 × ℝ → ℂ),
        Integrable h ((volume : Measure (Space d)).toSphere.prod volume) →
        ∀ P : Param d,
          dualExtOp (fun t => φ₀ t) h P =
            ∫ W : Param d, ψ_x (P.1 - W.1) * ψ_r (P.2 - W.2) *
              dualExtOp (fun t => φ₀ t) h W ∂(volume.prod volume) := by
  let b_x : ContDiffBump (0 : Space d) := ⟨2 * C_b, 2 * C_b + 1, by positivity, by linarith⟩
  let b_r : ContDiffBump (0 : ℝ) := ⟨2 * C_b, 2 * C_b + 1, by positivity, by linarith⟩
  let η_x : 𝓢(Space d, ℂ) :=
    (b_x.hasCompactSupport.comp_left (g := Complex.ofRealCLM) rfl).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp b_x.contDiff)
  let η_r : 𝓢(ℝ, ℂ) :=
    (b_r.hasCompactSupport.comp_left (g := Complex.ofRealCLM) rfl).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp b_r.contDiff)
  let ψ_x : 𝓢(Space d, ℂ) := 𝓕⁻ η_x
  let ψ_r : 𝓢(ℝ, ℂ) := 𝓕⁻ η_r
  refine ⟨ψ_x, ψ_r, fun h hh_int P => ?_⟩
  set σ : Measure (Metric.sphere (0 : Space d) 1) := (volume : Measure (Space d)).toSphere
  set μ : Measure (Metric.sphere (0 : Space d) 1 × ℝ) := σ.prod volume
  -- Step 1: pointwise reproducing identity for φ₀(π_u W - s)
  have hphi_repro : ∀ (u : Metric.sphere (0 : Space d) 1) (s : ℝ),
      ∫ W : Param d, ψ_x (P.1 - W.1) * ψ_r (P.2 - W.2) * φ₀ (piProj (u : Space d) W - s)
          ∂(volume.prod volume) =
        φ₀ (piProj (u : Space d) P - s) := by
    intro u s
    have hu : ‖(u : Space d)‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using u.2
    have hinv₀ : ∀ τ : ℝ, φ₀ τ = ∫ ρ : ℝ, (𝓕 φ₀ : 𝓢(ℝ, ℂ)) ρ * ePhase (τ * ρ) := fun τ => by
      have h1 : φ₀ τ = (𝓕⁻ (𝓕 φ₀) : 𝓢(ℝ, ℂ)) τ := by rw [fourierInv_fourier_eq]
      rw [h1, SchwartzMap.fourierInv_coe, fourierInv_1d_eq_le]
    have hint_Wρ : Integrable (fun q : Param d × ℝ =>
        (ψ_x (P.1 - q.1.1) * ψ_r (P.2 - q.1.2)) *
          ((𝓕 φ₀ : 𝓢(ℝ, ℂ)) q.2 * ePhase ((piProj (u : Space d) q.1 - s) * q.2)))
        ((volume.prod volume).prod volume) := by
      have hcont : Continuous (fun q : Param d × ℝ =>
          (ψ_x (P.1 - q.1.1) * ψ_r (P.2 - q.1.2)) *
            ((𝓕 φ₀ : 𝓢(ℝ, ℂ)) q.2 * ePhase ((piProj (u : Space d) q.1 - s) * q.2))) := by
        have hpi : Continuous (fun W : Param d => piProj (u : Space d) W - s) := by
          unfold piProj
          exact (continuous_snd.add (continuous_fst.inner continuous_const)).sub continuous_const
        exact ((ψ_x.continuous.comp (continuous_const.sub (continuous_fst.comp continuous_fst))).mul
          (ψ_r.continuous.comp (continuous_const.sub (continuous_snd.comp continuous_fst)))).mul
          (((𝓕 φ₀ : 𝓢(ℝ, ℂ)).continuous.comp continuous_snd).mul
            (continuous_ePhase.comp ((hpi.comp continuous_fst).mul continuous_snd)))
      have hint_x : Integrable (fun y : Space d => ‖ψ_x (P.1 - y)‖) volume := by
        simpa using (ψ_x.integrable (μ := volume)).norm.comp_sub_left P.1
      have hint_r : Integrable (fun r : ℝ => ‖ψ_r (P.2 - r)‖) volume := by
        simpa using (ψ_r.integrable (μ := volume)).norm.comp_sub_left P.2
      have hdom : Integrable (fun q : Param d × ℝ =>
          (‖ψ_x (P.1 - q.1.1)‖ * ‖ψ_r (P.2 - q.1.2)‖) * ‖(𝓕 φ₀ : 𝓢(ℝ, ℂ)) q.2‖)
          ((volume.prod volume).prod volume) :=
        (hint_x.mul_prod hint_r).mul_prod ((𝓕 φ₀ : 𝓢(ℝ, ℂ)).integrable (μ := volume)).norm
      refine hdom.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun q => ?_)
      rw [norm_mul, norm_mul, norm_mul, norm_ePhase, mul_one]
    calc ∫ W : Param d, ψ_x (P.1 - W.1) * ψ_r (P.2 - W.2) * φ₀ (piProj (u : Space d) W - s)
            ∂(volume.prod volume)
        = ∫ W : Param d, (∫ ρ : ℝ,
            (ψ_x (P.1 - W.1) * ψ_r (P.2 - W.2)) *
              ((𝓕 φ₀ : 𝓢(ℝ, ℂ)) ρ * ePhase ((piProj (u : Space d) W - s) * ρ)))
            ∂(volume.prod volume) := by
          refine integral_congr_ae (Eventually.of_forall fun W => ?_)
          dsimp only
          rw [hinv₀ (piProj (u : Space d) W - s)]
          exact (integral_const_mul _ _).symm
      _ = ∫ ρ : ℝ, (∫ W : Param d,
            (ψ_x (P.1 - W.1) * ψ_r (P.2 - W.2)) *
              ((𝓕 φ₀ : 𝓢(ℝ, ℂ)) ρ * ePhase ((piProj (u : Space d) W - s) * ρ))
            ∂(volume.prod volume)) := integral_integral_swap hint_Wρ
      _ = ∫ ρ : ℝ, (𝓕 φ₀ : 𝓢(ℝ, ℂ)) ρ * ePhase ((piProj (u : Space d) P - s) * ρ) := by
          refine integral_congr_ae (Eventually.of_forall fun ρ => ?_)
          dsimp only
          by_cases h0 : (𝓕 φ₀ : 𝓢(ℝ, ℂ)) ρ = 0
          · simp [h0]
          · have hne : (∫ t : ℝ, φ₀ t * ePhase (-(t * ρ))) ≠ 0 := by
              rwa [← fourier_1d_eq_le, ← SchwartzMap.fourier_coe]
            have hρ_le : |ρ| ≤ 2 * C_b := hsupp ρ hne
            have hfact : ∀ W : Param d,
                (ψ_x (P.1 - W.1) * ψ_r (P.2 - W.2)) *
                  ((𝓕 φ₀ : 𝓢(ℝ, ℂ)) ρ * ePhase ((piProj (u : Space d) W - s) * ρ)) =
                ((𝓕 φ₀ : 𝓢(ℝ, ℂ)) ρ * ePhase (-(s * ρ))) *
                  ((ψ_x (P.1 - W.1) * ePhase (inner ℝ W.1 (ρ • (u : Space d)))) *
                   (ψ_r (P.2 - W.2) * ePhase (W.2 * ρ))) := by
              intro W
              unfold piProj
              rw [real_inner_smul_right]
              have harg : (W.2 + inner ℝ W.1 (u : Space d) - s) * ρ =
                  -(s * ρ) + (ρ * inner ℝ W.1 (u : Space d) + W.2 * ρ) := by ring
              rw [harg, ePhase_add, ePhase_add]
              ring
            simp_rw [hfact]
            rw [integral_const_mul]
            have hpm : (∫ W : Space d × ℝ,
                (ψ_x (P.1 - W.1) * ePhase (inner ℝ W.1 (ρ • (u : Space d)))) *
                (ψ_r (P.2 - W.2) * ePhase (W.2 * ρ)) ∂(volume.prod volume)) =
                (∫ y : Space d, ψ_x (P.1 - y) * ePhase (inner ℝ y (ρ • (u : Space d)))) *
                (∫ r : ℝ, ψ_r (P.2 - r) * ePhase (r * ρ)) :=
              integral_prod_mul
                (fun y : Space d => ψ_x (P.1 - y) * ePhase (inner ℝ y (ρ • (u : Space d))))
                (fun r : ℝ => ψ_r (P.2 - r) * ePhase (r * ρ))
            rw [hpm]
            have hIx : (∫ y : Space d, ψ_x (P.1 - y) * ePhase (inner ℝ y (ρ • (u : Space d)))) =
                ePhase (inner ℝ P.1 (ρ • (u : Space d))) := by
              have hsub := integral_sub_left_eq_self
                (fun y : Space d => ψ_x y * ePhase (inner ℝ (P.1 - y) (ρ • (u : Space d))))
                volume P.1
              have hrew : (∫ y : Space d, ψ_x (P.1 - y) * ePhase (inner ℝ y (ρ • (u : Space d)))) =
                  ∫ v : Space d, ψ_x v * ePhase (inner ℝ (P.1 - v) (ρ • (u : Space d))) := by
                rw [← hsub]
                refine integral_congr_ae (Eventually.of_forall fun y => ?_)
                simp only [sub_sub_cancel]
              rw [hrew]
              have hsplit : ∀ v : Space d,
                  ψ_x v * ePhase (inner ℝ (P.1 - v) (ρ • (u : Space d))) =
                  ePhase (inner ℝ P.1 (ρ • (u : Space d))) *
                    (ψ_x v * ePhase (-inner ℝ v (ρ • (u : Space d)))) := fun v => by
                rw [inner_sub_left, sub_eq_add_neg, ePhase_add]; ring
              simp_rw [hsplit]
              rw [integral_const_mul]
              change ePhase (inner ℝ P.1 (ρ • (u : Space d))) *
                fourierTransform (fun v => ψ_x v) (ρ • (u : Space d)) = _
              rw [← fourier_space_eq_le, ← SchwartzMap.fourier_coe]
              have h1 : (𝓕 ψ_x : 𝓢(Space d, ℂ)) (ρ • (u : Space d)) = 1 := by
                change (𝓕 (𝓕⁻ η_x)) (ρ • (u : Space d)) = 1
                rw [fourier_fourierInv_eq]
                change ((b_x (ρ • (u : Space d)) : ℝ) : ℂ) = 1
                have hmem : ρ • (u : Space d) ∈ Metric.closedBall (0 : Space d) b_x.rIn := by
                  rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, hu, mul_one]
                  exact hρ_le
                rw [b_x.one_of_mem_closedBall hmem]; simp
              rw [h1, mul_one]
            have hIr : (∫ r : ℝ, ψ_r (P.2 - r) * ePhase (r * ρ)) = ePhase (P.2 * ρ) := by
              have hsub := integral_sub_left_eq_self
                (fun r : ℝ => ψ_r r * ePhase ((P.2 - r) * ρ)) volume P.2
              have hrew : (∫ r : ℝ, ψ_r (P.2 - r) * ePhase (r * ρ)) =
                  ∫ τ : ℝ, ψ_r τ * ePhase ((P.2 - τ) * ρ) := by
                rw [← hsub]
                refine integral_congr_ae (Eventually.of_forall fun r => ?_)
                simp only [sub_sub_cancel]
              rw [hrew]
              have hsplit : ∀ τ : ℝ,
                  ψ_r τ * ePhase ((P.2 - τ) * ρ) =
                  ePhase (P.2 * ρ) * (ψ_r τ * ePhase (-(τ * ρ))) := fun τ => by
                have harg : (P.2 - τ) * ρ = P.2 * ρ + -(τ * ρ) := by ring
                rw [harg, ePhase_add]; ring
              simp_rw [hsplit]
              rw [integral_const_mul, ← fourier_1d_eq_le, ← SchwartzMap.fourier_coe]
              have h1 : (𝓕 ψ_r : 𝓢(ℝ, ℂ)) ρ = 1 := by
                change (𝓕 (𝓕⁻ η_r)) ρ = 1
                rw [fourier_fourierInv_eq]
                change ((b_r ρ : ℝ) : ℂ) = 1
                have hmem : ρ ∈ Metric.closedBall (0 : ℝ) b_r.rIn := by
                  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
                  exact hρ_le
                rw [b_r.one_of_mem_closedBall hmem]; simp
              rw [h1, mul_one]
            rw [hIx, hIr]
            unfold piProj
            rw [real_inner_smul_right]
            have harg : (P.2 + inner ℝ P.1 (u : Space d) - s) * ρ =
                -(s * ρ) + (ρ * inner ℝ P.1 (u : Space d) + P.2 * ρ) := by ring
            rw [harg, ePhase_add, ePhase_add]
            ring
      _ = φ₀ (piProj (u : Space d) P - s) := (hinv₀ _).symm
  -- Step 2: swap ∫_W with ∫_{(u,s)} using h ∈ L¹(σ × vol)
  obtain ⟨C₀, hC₀⟩ := φ₀.decay' 0 0
  have hφ₀_bdd : ∀ t : ℝ, ‖φ₀ t‖ ≤ max C₀ 0 := fun t => by
    have := hC₀ t
    simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at this
    change ‖φ₀ t‖ ≤ C₀ at this
    exact this.trans (le_max_left _ _)
  have hdual_eq : ∀ W : Param d, dualExtOp (fun t => φ₀ t) h W =
      ∫ z : Metric.sphere (0 : Space d) 1 × ℝ, φ₀ (piProj (z.1 : Space d) W - z.2) * h z ∂μ := by
    intro W
    have hint_W : Integrable (fun z : Metric.sphere (0 : Space d) 1 × ℝ =>
        φ₀ (piProj (z.1 : Space d) W - z.2) * h z) μ := by
      have hcont : Continuous (fun z : Metric.sphere (0 : Space d) 1 × ℝ =>
          φ₀ (piProj (z.1 : Space d) W - z.2)) := by
        refine φ₀.continuous.comp ?_
        unfold piProj
        exact ((continuous_const.add (continuous_const.inner continuous_subtypeVal)).comp
          continuous_fst).sub continuous_snd
      exact (hh_int.norm.const_mul (max C₀ 0)).mono'
        (hcont.aestronglyMeasurable.mul hh_int.aestronglyMeasurable)
        (Eventually.of_forall fun z => by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right (hφ₀_bdd _) (norm_nonneg _))
    exact (integral_prod _ hint_W).symm
  have hint_Wz : Integrable (fun q : Param d × (Metric.sphere (0 : Space d) 1 × ℝ) =>
      (ψ_x (P.1 - q.1.1) * ψ_r (P.2 - q.1.2)) * (φ₀ (piProj (q.2.1 : Space d) q.1 - q.2.2) * h q.2))
      ((volume.prod volume).prod μ) := by
    have hcont_K : Continuous (fun q : Param d × (Metric.sphere (0 : Space d) 1 × ℝ) =>
        (ψ_x (P.1 - q.1.1) * ψ_r (P.2 - q.1.2)) * φ₀ (piProj (q.2.1 : Space d) q.1 - q.2.2)) := by
      have hpi : Continuous (fun q : Param d × (Metric.sphere (0 : Space d) 1 × ℝ) =>
          piProj (q.2.1 : Space d) q.1 - q.2.2) := by
        unfold piProj
        exact ((continuous_snd.comp continuous_fst).add
          ((continuous_fst.comp continuous_fst).inner
            (continuous_subtypeVal.comp (continuous_fst.comp continuous_snd)))).sub
          (continuous_snd.comp continuous_snd)
      exact ((ψ_x.continuous.comp (continuous_const.sub (continuous_fst.comp continuous_fst))).mul
        (ψ_r.continuous.comp (continuous_const.sub (continuous_snd.comp continuous_fst)))).mul
        (φ₀.continuous.comp hpi)
    have hmeas : AEStronglyMeasurable (fun q : Param d × (Metric.sphere (0 : Space d) 1 × ℝ) =>
        (ψ_x (P.1 - q.1.1) * ψ_r (P.2 - q.1.2)) * (φ₀ (piProj (q.2.1 : Space d) q.1 - q.2.2) * h q.2))
        ((volume.prod volume).prod μ) := by
      have heq : (fun q : Param d × (Metric.sphere (0 : Space d) 1 × ℝ) =>
          (ψ_x (P.1 - q.1.1) * ψ_r (P.2 - q.1.2)) * (φ₀ (piProj (q.2.1 : Space d) q.1 - q.2.2) * h q.2)) =
        fun q => ((ψ_x (P.1 - q.1.1) * ψ_r (P.2 - q.1.2)) * φ₀ (piProj (q.2.1 : Space d) q.1 - q.2.2)) * h q.2 := by
        funext q; ring
      rw [heq]
      exact hcont_K.aestronglyMeasurable.mul
        (hh_int.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
    have hint_x : Integrable (fun y : Space d => ‖ψ_x (P.1 - y)‖) volume := by
      simpa using (ψ_x.integrable (μ := volume)).norm.comp_sub_left P.1
    have hint_r : Integrable (fun r : ℝ => ‖ψ_r (P.2 - r)‖) volume := by
      simpa using (ψ_r.integrable (μ := volume)).norm.comp_sub_left P.2
    have hdom : Integrable (fun q : Param d × (Metric.sphere (0 : Space d) 1 × ℝ) =>
        (‖ψ_x (P.1 - q.1.1)‖ * ‖ψ_r (P.2 - q.1.2)‖) * (max C₀ 0 * ‖h q.2‖))
        ((volume.prod volume).prod μ) :=
      (hint_x.mul_prod hint_r).mul_prod (hh_int.norm.const_mul (max C₀ 0))
    refine hdom.mono' hmeas (Eventually.of_forall fun q => ?_)
    rw [norm_mul, norm_mul, norm_mul]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (hφ₀_bdd _) (norm_nonneg _)) (by positivity)
  symm
  calc ∫ W : Param d, ψ_x (P.1 - W.1) * ψ_r (P.2 - W.2) * dualExtOp (fun t => φ₀ t) h W
          ∂(volume.prod volume)
      = ∫ W : Param d, ∫ z : Metric.sphere (0 : Space d) 1 × ℝ,
          (ψ_x (P.1 - W.1) * ψ_r (P.2 - W.2)) * (φ₀ (piProj (z.1 : Space d) W - z.2) * h z) ∂μ
          ∂(volume.prod volume) := by
        refine integral_congr_ae (Eventually.of_forall fun W => ?_)
        dsimp only
        rw [hdual_eq W, ← integral_const_mul]
    _ = ∫ z : Metric.sphere (0 : Space d) 1 × ℝ, ∫ W : Param d,
          (ψ_x (P.1 - W.1) * ψ_r (P.2 - W.2)) * (φ₀ (piProj (z.1 : Space d) W - z.2) * h z)
          ∂(volume.prod volume) ∂μ := integral_integral_swap hint_Wz
    _ = ∫ z : Metric.sphere (0 : Space d) 1 × ℝ,
          (∫ W : Param d, ψ_x (P.1 - W.1) * ψ_r (P.2 - W.2) * φ₀ (piProj (z.1 : Space d) W - z.2)
            ∂(volume.prod volume)) * h z ∂μ := by
        refine integral_congr_ae (Eventually.of_forall fun z => ?_)
        dsimp only
        rw [← integral_mul_const]
        refine integral_congr_ae (Eventually.of_forall fun W => by ring)
    _ = ∫ z : Metric.sphere (0 : Space d) 1 × ℝ, φ₀ (piProj (z.1 : Space d) P - z.2) * h z ∂μ := by
        refine integral_congr_ae (Eventually.of_forall fun z => by dsimp only; rw [hphi_repro z.1 z.2])
    _ = dualExtOp (fun t => φ₀ t) h P := (hdual_eq P).symm

private lemma discrete_sampling_dualExtOp {d : ℕ} (hd : 3 ≤ d)
    (hEphi : LocalEphiProp d)
    (C_b : ℝ) (hCb : 0 < C_b)
    (φ₀ : SchwartzMap ℝ ℂ)
    (hcomp : HasCompactSupport (fun ρ : ℝ => ∫ t : ℝ, φ₀ t * ePhase (-(t * ρ))))
    (hzero : (0 : ℝ) ∉ tsupport (fun ρ : ℝ => ∫ t : ℝ, φ₀ t * ePhase (-(t * ρ))))
    (hsupp : ∀ ρ : ℝ, (∫ t : ℝ, φ₀ t * ePhase (-(t * ρ))) ≠ 0 → |ρ| ≤ 2 * C_b) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (Z : ℝ) (P₀ : Param d) (Pset : Finset (Param d))
        (h : Metric.sphere (0 : Space d) 1 × ℝ → ℂ),
        2 ≤ Z →
        IsParamSeparated 1 Pset →
        (∀ P ∈ Pset, P ∈ paramBall P₀ Z) →
        AEStronglyMeasurable h ((volume : Measure (Space d)).toSphere.prod volume) →
        Integrable h ((volume : Measure (Space d)).toSphere.prod volume) →
        eLpNorm h (ENNReal.ofReal (qCrit d))
          ((volume : Measure (Space d)).toSphere.prod volume) ≠ ⊤ →
        (∑ P ∈ Pset, ‖dualExtOp (fun t => φ₀ t) h P‖ ^ qCrit d) ^ (1 / qCrit d) ≤
          C * lLog Z ^ (2 / qCrit d) *
            (eLpNorm h (ENNReal.ofReal (qCrit d))
              ((volume : Measure (Space d)).toSphere.prod volume)).toReal := by
  obtain ⟨C_E, hCE_pos, hCE⟩ := hEphi φ₀ hcomp hzero
  obtain ⟨ψ_x, ψ_r, hrepro⟩ := dualExtOp_reproducing_kernel (d := d) C_b hCb φ₀ hsupp
  obtain ⟨Cx, hCx_pos, hCx⟩ := schwartz_decay_rpow_le ψ_x (d + 5)
  obtain ⟨Cr, hCr_pos, hCr⟩ := schwartz_decay_rpow_le ψ_r 6
  obtain ⟨C_pack, hCpack_pos, hCpack⟩ := schwartz_separated_sum_weight hd
  set Ix : ℝ≥0∞ := ∫⁻ u : Space d, ENNReal.ofReal ((1 + ‖u‖) ^ (-((d + 1 : ℕ) : ℝ)))
  set Ir : ℝ≥0∞ := ∫⁻ t : ℝ, ENNReal.ofReal ((1 + |t|) ^ (-(2 : ℝ)))
  have hIx_lt : Ix < ⊤ := lintegral_one_add_norm_rpow_lt_top_le hd
  have hIr_lt : Ir < ⊤ := lintegral_one_add_abs_sq_lt_top_le
  set M_K : ℝ := Cx * Cr * (Ix.toReal * Ir.toReal) + 1
  have hMK_pos : 0 < M_K := by positivity
  have hp0 : 0 < pCrit d := pCrit_pos hd
  have hq0 : 0 < qCrit d := qCrit_pos hd
  have hqp : (qCrit d).HolderConjugate (pCrit d) := (pCrit_holderConjugate_qCrit hd).symm
  -- Total constant from geometric series over dyadic shells
  set C_tot : ℝ :=
    (M_K ^ (qCrit d / pCrit d) * Cx * Cr * C_pack * (4 + 288)) ^ (1 / qCrit d) * C_E + 1
  have hCtot_pos : 0 < C_tot := by positivity
  refine ⟨C_tot, hCtot_pos, fun Z P₀ Pset h hZ hsep hball hh_meas hh_int hh_fin => ?_⟩
  set σ : Measure (Metric.sphere (0 : Space d) 1) := (volume : Measure (Space d)).toSphere
  set μ : Measure (Metric.sphere (0 : Space d) 1 × ℝ) := σ.prod volume
  set ν : Measure (Param d) := volume.prod volume
  set E : Param d → ℂ := dualExtOp (fun t => φ₀ t) h
  set G : ℝ := (eLpNorm h (ENNReal.ofReal (qCrit d)) μ).toReal
  have hG_nn : 0 ≤ G := ENNReal.toReal_nonneg
  have hE_cont : Continuous E := continuous_dualExtOp hd φ₀ hh_meas hh_fin
  -- Kernel upper bound K_0(P, W) = (1 + ‖P.1 - W.1‖)^{-(d+1)} (1 + |P.2 - W.2|)^{-2}
  let K0 : Param d → Param d → ℝ := fun P W =>
    (1 + ‖P.1 - W.1‖) ^ (-((d + 1 : ℕ) : ℝ)) * (1 + |P.2 - W.2|) ^ (-(2 : ℝ))
  let K : Param d → Param d → ℝ := fun P W => ‖ψ_x (P.1 - W.1)‖ * ‖ψ_r (P.2 - W.2)‖
  have hK_le : ∀ P W : Param d, K P W ≤ Cx * Cr * K0 P W := fun P W => by
    have hx : ‖ψ_x (P.1 - W.1)‖ ≤ Cx * (1 + ‖P.1 - W.1‖) ^ (-((d + 1 : ℕ) : ℝ)) := by
      refine (hCx (P.1 - W.1)).trans (mul_le_mul_of_nonneg_left ?_ hCx_pos.le)
      refine Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg (P.1 - W.1)]) ?_
      push_cast; linarith
    have hr : ‖ψ_r (P.2 - W.2)‖ ≤ Cr * (1 + |P.2 - W.2|) ^ (-(2 : ℝ)) := by
      refine (hCr (P.2 - W.2)).trans (mul_le_mul_of_nonneg_left ?_ hCr_pos.le)
      rw [Real.norm_eq_abs]
      refine Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg (P.2 - W.2)]) ?_
      norm_num
    calc K P W ≤ (Cx * (1 + ‖P.1 - W.1‖) ^ (-((d + 1 : ℕ) : ℝ))) *
            (Cr * (1 + |P.2 - W.2|) ^ (-(2 : ℝ))) :=
          mul_le_mul hx hr (norm_nonneg _) (by positivity)
      _ = Cx * Cr * K0 P W := by dsimp only [K0]; ring
  have hK_decay : ∀ (P W : Param d) (l : ℕ),
      (2 : ℝ) ^ l ≤ euclidParamNorm (W - P) →
      K P W ≤ Cx * Cr * 16 * ((2 : ℝ) ^ l) ^ (-(4 : ℝ)) * K0 P W := by
    intro P W l hdist
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ l := by positivity
    have hsplit_x : (1 + ‖P.1 - W.1‖) ^ (-((d + 5 : ℕ) : ℝ)) =
        (1 + ‖P.1 - W.1‖) ^ (-(4 : ℝ)) * (1 + ‖P.1 - W.1‖) ^ (-((d + 1 : ℕ) : ℝ)) := by
      rw [← Real.rpow_add (by positivity)]
      congr 1; push_cast; ring
    have hsplit_r : (1 + |P.2 - W.2|) ^ (-((6 : ℕ) : ℝ)) =
        (1 + |P.2 - W.2|) ^ (-(4 : ℝ)) * (1 + |P.2 - W.2|) ^ (-(2 : ℝ)) := by
      rw [← Real.rpow_add (by positivity)]
      congr 1; push_cast; ring
    have hmax_ge : (2 : ℝ) ^ l / 2 ≤ max ‖P.1 - W.1‖ |P.2 - W.2| := by
      by_contra hlt
      push_neg at hlt
      have h1 : ‖W.1 - P.1‖ < (2 : ℝ) ^ l / 2 := by
        rw [norm_sub_rev]; exact lt_of_le_of_lt (le_max_left _ _) hlt
      have h2 : |W.2 - P.2| < (2 : ℝ) ^ l / 2 := by
        rw [abs_sub_comm]; exact lt_of_le_of_lt (le_max_right _ _) hlt
      have hsq : ‖(W - P).1‖ ^ 2 + (W - P).2 ^ 2 < ((2 : ℝ) ^ l) ^ 2 := by
        have ha : ‖W.1 - P.1‖ ^ 2 < ((2 : ℝ) ^ l / 2) ^ 2 :=
          sq_lt_sq' (by linarith [norm_nonneg (W.1 - P.1)]) h1
        have hb : (W.2 - P.2) ^ 2 < ((2 : ℝ) ^ l / 2) ^ 2 := by
          rw [← sq_abs]; exact sq_lt_sq' (by linarith [abs_nonneg (W.2 - P.2)]) h2
        change ‖W.1 - P.1‖ ^ 2 + (W.2 - P.2) ^ 2 < _
        nlinarith
      have hle : ((2 : ℝ) ^ l) ^ 2 ≤ ‖(W - P).1‖ ^ 2 + (W - P).2 ^ 2 := by
        unfold euclidParamNorm at hdist
        exact (Real.le_sqrt hpow_pos.le (by positivity)).mp hdist
      linarith
    have hprod_le : (1 + ‖P.1 - W.1‖) ^ (-(4 : ℝ)) * (1 + |P.2 - W.2|) ^ (-(4 : ℝ)) ≤
        16 * ((2 : ℝ) ^ l) ^ (-(4 : ℝ)) := by
      have h16 : ((2 : ℝ) ^ l / 2) ^ (-(4 : ℝ)) = 16 * ((2 : ℝ) ^ l) ^ (-(4 : ℝ)) := by
        rw [div_eq_mul_inv, Real.mul_rpow hpow_pos.le (by positivity)]
        have : ((2 : ℝ)⁻¹) ^ (-(4 : ℝ)) = 16 := by norm_num
        rw [this]; ring
      rcases le_total |P.2 - W.2| ‖P.1 - W.1‖ with hge | hge
      · rw [max_eq_left hge] at hmax_ge
        have ha : (1 + ‖P.1 - W.1‖) ^ (-(4 : ℝ)) ≤ ((2 : ℝ) ^ l / 2) ^ (-(4 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by norm_num)
        have hb : (1 + |P.2 - W.2|) ^ (-(4 : ℝ)) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos (by linarith [abs_nonneg (P.2 - W.2)]) (by norm_num)
        calc _ ≤ ((2 : ℝ) ^ l / 2) ^ (-(4 : ℝ)) * 1 :=
              mul_le_mul ha hb (by positivity) (by positivity)
          _ = 16 * ((2 : ℝ) ^ l) ^ (-(4 : ℝ)) := by rw [mul_one, h16]
      · rw [max_eq_right hge] at hmax_ge
        have ha : (1 + ‖P.1 - W.1‖) ^ (-(4 : ℝ)) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg (P.1 - W.1)]) (by norm_num)
        have hb : (1 + |P.2 - W.2|) ^ (-(4 : ℝ)) ≤ ((2 : ℝ) ^ l / 2) ^ (-(4 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by norm_num)
        calc _ ≤ 1 * ((2 : ℝ) ^ l / 2) ^ (-(4 : ℝ)) :=
              mul_le_mul ha hb (by positivity) (by positivity)
          _ = 16 * ((2 : ℝ) ^ l) ^ (-(4 : ℝ)) := by rw [one_mul, h16]
    have hx := hCx (P.1 - W.1)
    have hr := hCr (P.2 - W.2)
    rw [Real.norm_eq_abs] at hr
    calc K P W ≤ (Cx * (1 + ‖P.1 - W.1‖) ^ (-((d + 5 : ℕ) : ℝ))) *
            (Cr * (1 + |P.2 - W.2|) ^ (-((6 : ℕ) : ℝ))) :=
          mul_le_mul hx hr (norm_nonneg _) (by positivity)
      _ = Cx * Cr * ((1 + ‖P.1 - W.1‖) ^ (-(4 : ℝ)) * (1 + |P.2 - W.2|) ^ (-(4 : ℝ))) * K0 P W := by
          rw [hsplit_x, hsplit_r]; dsimp only [K0]; ring
      _ ≤ Cx * Cr * (16 * ((2 : ℝ) ^ l) ^ (-(4 : ℝ))) * K0 P W :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hprod_le (by positivity)) (by dsimp only [K0]; positivity)
      _ = Cx * Cr * 16 * ((2 : ℝ) ^ l) ^ (-(4 : ℝ)) * K0 P W := by ring
  -- Integral of K P W over W is ≤ M_K
  have hK_L1 : ∀ P : Param d, ∫⁻ W : Param d, ENNReal.ofReal (K P W) ∂ν ≤ ENNReal.ofReal M_K := by
    intro P
    have h1 : ∫⁻ W : Param d, ENNReal.ofReal (K P W) ∂ν ≤
        ∫⁻ W : Param d, ENNReal.ofReal (Cx * Cr) * ENNReal.ofReal (K0 P W) ∂ν := by
      refine lintegral_mono fun W => ?_
      rw [← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal (hK_le P W)
    have hK0_meas : Measurable (fun W : Param d => ENNReal.ofReal (K0 P W)) := by
      have hc1 : Continuous (fun W : Param d => 1 + ‖P.1 - W.1‖) := by fun_prop
      have hc2 : Continuous (fun W : Param d => 1 + |P.2 - W.2|) := by fun_prop
      exact ENNReal.measurable_ofReal.comp
        ((hc1.measurable.pow_const _).mul (hc2.measurable.pow_const _))
    have hK0_int : ∫⁻ W : Param d, ENNReal.ofReal (K0 P W) ∂ν = Ix * Ir := by
      rw [lintegral_prod _ hK0_meas.aemeasurable]
      have hsplit : ∀ y : Space d,
          ∫⁻ r : ℝ, ENNReal.ofReal (K0 P (y, r)) =
            ENNReal.ofReal ((1 + ‖P.1 - y‖) ^ (-((d + 1 : ℕ) : ℝ))) * Ir := by
        intro y
        have heq : ∀ r : ℝ, ENNReal.ofReal (K0 P (y, r)) =
            ENNReal.ofReal ((1 + ‖P.1 - y‖) ^ (-((d + 1 : ℕ) : ℝ))) *
              ENNReal.ofReal ((1 + |P.2 - r|) ^ (-(2 : ℝ))) := fun r => by
          dsimp only [K0]; rw [ENNReal.ofReal_mul (by positivity)]
        simp_rw [heq]
        rw [lintegral_const_mul _ (by fun_prop)]
        congr 1
        exact lintegral_sub_left_eq_self (fun t : ℝ => ENNReal.ofReal ((1 + |t|) ^ (-(2 : ℝ)))) P.2
      simp_rw [hsplit]
      rw [lintegral_mul_const _ (by fun_prop)]
      congr 1
      exact lintegral_sub_left_eq_self
        (fun u : Space d => ENNReal.ofReal ((1 + ‖u‖) ^ (-((d + 1 : ℕ) : ℝ)))) P.1
    calc ∫⁻ W : Param d, ENNReal.ofReal (K P W) ∂ν
        ≤ ENNReal.ofReal (Cx * Cr) * (Ix * Ir) := by
          refine h1.trans ?_
          rw [lintegral_const_mul _ hK0_meas, hK0_int]
      _ = ENNReal.ofReal (Cx * Cr * (Ix.toReal * Ir.toReal)) := by
          rw [← ENNReal.ofReal_toReal (ENNReal.mul_ne_top hIx_lt.ne hIr_lt.ne),
              ENNReal.toReal_mul, ← ENNReal.ofReal_mul (by positivity)]
      _ ≤ ENNReal.ofReal M_K := ENNReal.ofReal_le_ofReal (by dsimp only [M_K]; linarith)
  -- Pointwise Hölder: ‖E P‖ₑ^{q_c} ≤ M_K^{q_c / p_c} * ∫⁻ W, K(P, W) * ‖E W‖ₑ^{q_c} dW
  have hE_pt : ∀ P : Param d,
      ‖E P‖ₑ ^ qCrit d ≤
        ENNReal.ofReal (M_K ^ (qCrit d / pCrit d)) *
          ∫⁻ W : Param d, ENNReal.ofReal (K P W) * ‖E W‖ₑ ^ qCrit d ∂ν := by
    intro P
    have hnorm : ‖E P‖ₑ ≤ ∫⁻ W : Param d, ‖E W‖ₑ * ENNReal.ofReal (K P W) ∂ν := by
      dsimp only [E]
      rw [hrepro h hh_int P]
      refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun W => ?_)
      rw [eNorm_mul, eNorm_mul, mul_comm (‖ψ_x (P.1 - W.1)‖ₑ * ‖ψ_r (P.2 - W.2)‖ₑ),
          ← ofReal_norm_eq_eNorm_le (ψ_x (P.1 - W.1)),
          ← ofReal_norm_eq_eNorm_le (ψ_r (P.2 - W.2)),
          ← ENNReal.ofReal_mul (norm_nonneg _)]
    have hK_cont : Continuous (fun W : Param d => ENNReal.ofReal (K P W)) :=
      ENNReal.continuous_ofReal.comp
        ((ψ_x.continuous.comp (continuous_const.sub continuous_fst)).norm.mul
         (ψ_r.continuous.comp (continuous_const.sub continuous_snd)).norm)
    have hsplit : ∀ W : Param d, ‖E W‖ₑ * ENNReal.ofReal (K P W) =
        (‖E W‖ₑ * ENNReal.ofReal (K P W) ^ (1 / qCrit d)) *
          (ENNReal.ofReal (K P W) ^ (1 / pCrit d)) := fun W => by
      rw [mul_assoc, ← ENNReal.rpow_add_of_nonneg (1 / qCrit d) (1 / pCrit d)
        (div_nonneg zero_le_one hq0.le) (div_nonneg zero_le_one hp0.le)]
      have : 1 / qCrit d + 1 / pCrit d = 1 := by linarith [inv_pCrit_add_inv_qCrit hd]
      rw [this, ENNReal.rpow_one]
    have hhold : ∫⁻ W : Param d, ‖E W‖ₑ * ENNReal.ofReal (K P W) ∂ν ≤
        (∫⁻ W : Param d, ‖E W‖ₑ ^ qCrit d * ENNReal.ofReal (K P W) ∂ν) ^ (1 / qCrit d) *
          (ENNReal.ofReal M_K) ^ (1 / pCrit d) := by
      simp_rw [hsplit]
      have hm1 : AEMeasurable (fun W : Param d => ‖E W‖ₑ * ENNReal.ofReal (K P W) ^ (1 / qCrit d)) ν :=
        (hE_cont.eNorm.measurable.mul (hK_cont.measurable.pow_const _)).aemeasurable
      have hm2 : AEMeasurable (fun W : Param d => ENNReal.ofReal (K P W) ^ (1 / pCrit d)) ν :=
        (hK_cont.measurable.pow_const _).aemeasurable
      refine (ENNReal.lintegral_mul_le_Lp_mul_Lq ν hqp hm1 hm2).trans
        (mul_le_mul' (ENNReal.rpow_le_rpow (lintegral_mono fun W => ?_) (by positivity))
          (ENNReal.rpow_le_rpow ((lintegral_mono fun W => ?_).trans (hK_L1 P)) (by positivity)))
      · rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ← ENNReal.rpow_mul,
            one_div_mul_cancel hq0.ne', ENNReal.rpow_one]
      · rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
    calc ‖E P‖ₑ ^ qCrit d
        ≤ ((∫⁻ W : Param d, ‖E W‖ₑ ^ qCrit d * ENNReal.ofReal (K P W) ∂ν) ^ (1 / qCrit d) *
            (ENNReal.ofReal M_K) ^ (1 / pCrit d)) ^ qCrit d :=
          ENNReal.rpow_le_rpow (hnorm.trans hhold) hq0.le
      _ = (∫⁻ W : Param d, ‖E W‖ₑ ^ qCrit d * ENNReal.ofReal (K P W) ∂ν) *
            ENNReal.ofReal (M_K ^ (qCrit d / pCrit d)) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ← ENNReal.rpow_mul,
              one_div_mul_cancel hq0.ne', ENNReal.rpow_one, ← ENNReal.rpow_mul,
              show 1 / pCrit d * qCrit d = qCrit d / pCrit d by ring,
              ENNReal.ofReal_rpow_of_nonneg hMK_pos.le (by positivity)]
      _ = ENNReal.ofReal (M_K ^ (qCrit d / pCrit d)) *
            ∫⁻ W : Param d, ENNReal.ofReal (K P W) * ‖E W‖ₑ ^ qCrit d ∂ν := by
          rw [mul_comm]
          congr 1
          exact lintegral_congr fun W => mul_comm _ _
  -- Ball L^{q_c} bound from hCE
  have hE_ball : ∀ R : ℝ, 2 ≤ R →
      ∫⁻ W in paramBall P₀ R, ‖E W‖ₑ ^ qCrit d ∂ν ≤
        ENNReal.ofReal (C_E ^ qCrit d * lLog R ^ 2 * G ^ qCrit d) := by
    intro R hR
    have hq_ne0 : ENNReal.ofReal (qCrit d) ≠ 0 := (ENNReal.ofReal_pos.mpr hq0).ne'
    have hq_netop : ENNReal.ofReal (qCrit d) ≠ ⊤ := ENNReal.ofReal_ne_top
    have hbd := hCE R P₀ h hR hh_meas
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq_ne0 hq_netop
          (dualExtOp_aestronglyMeasurable hd φ₀ hh_meas hh_fin (paramBall P₀ R)),
        ENNReal.toReal_ofReal hq0.le] at hbd
    have hpow := ENNReal.rpow_le_rpow hbd hq0.le
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne', ENNReal.rpow_one] at hpow
    refine hpow.trans_eq ?_
    have hlR_nn : 0 ≤ lLog R := (lLog_pos (by linarith)).le
    have hlR_pow_nn : 0 ≤ lLog R ^ (2 / qCrit d) := Real.rpow_nonneg hlR_nn _
    have hCG_nn : 0 ≤ C_E * lLog R ^ (2 / qCrit d) := mul_nonneg hCE_pos.le hlR_pow_nn
    rw [← ENNReal.ofReal_toReal hh_fin, ← ENNReal.ofReal_mul hCG_nn,
        ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hCG_nn hG_nn) hq0.le]
    congr 1
    rw [Real.mul_rpow hCG_nn hG_nn,
        Real.mul_rpow hCE_pos.le hlR_pow_nn,
        ← Real.rpow_mul hlR_nn, div_mul_cancel₀ _ hq0.ne',
        show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  -- Dyadic shell cover of Param d: B₀ = paramBall P₀ (2Z), S l = {2^{l+1} Z ≤ ‖W - P₀‖ < 2^{l+2} Z}
  let B0 : Set (Param d) := paramBall P₀ (2 * Z)
  let Sl : ℕ → Set (Param d) := fun l =>
    {W : Param d | (2 : ℝ) ^ (l + 1) * Z ≤ euclidParamNorm (W - P₀) ∧
      euclidParamNorm (W - P₀) < (2 : ℝ) ^ (l + 2) * Z}
  have hcov : (Set.univ : Set (Param d)) ⊆ B0 ∪ ⋃ l : ℕ, Sl l := by
    intro W _
    by_cases h0 : euclidParamNorm (W - P₀) < 2 * Z
    · exact Or.inl h0
    · right
      push_neg at h0
      have hratio : 2 ≤ euclidParamNorm (W - P₀) / Z := (le_div_iff₀ (by linarith)).mpr (by linarith)
      obtain ⟨k, hk⟩ := exists_nat_gt (euclidParamNorm (W - P₀) / Z)
      have hpow_gt : euclidParamNorm (W - P₀) / Z < (2 : ℝ) ^ (k + 1) := by
        have h1 : (k : ℝ) < (2 : ℝ) ^ (k + 1) := by
          have : k < 2 ^ (k + 1) := lt_trans (Nat.lt_succ_self k) Nat.lt_two_pow_self
          exact_mod_cast this
        linarith
      have hex : ∃ n : ℕ, euclidParamNorm (W - P₀) / Z < (2 : ℝ) ^ (n + 2) := ⟨k, by
        have : (2 : ℝ) ^ (k + 1) ≤ (2 : ℝ) ^ (k + 2) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        linarith⟩
      let l := Nat.find hex
      have hl_lt : euclidParamNorm (W - P₀) / Z < (2 : ℝ) ^ (l + 2) := Nat.find_spec hex
      have hl_ge : (2 : ℝ) ^ (l + 1) ≤ euclidParamNorm (W - P₀) / Z := by
        rcases Nat.eq_zero_or_pos l with hl0 | hlpos
        · simp [hl0]; exact hratio
        · have hnot := Nat.find_min hex (Nat.sub_lt hlpos zero_lt_one)
          push_neg at hnot
          have heq : l - 1 + 2 = l + 1 := by omega
          rwa [heq] at hnot
      refine mem_iUnion.mpr ⟨l, ?_, ?_⟩
      · exact (le_div_iff₀ (by linarith)).mp hl_ge
      · exact (div_lt_iff₀ (by linarith)).mp hl_lt
  -- Sum over P ∈ Pset of ∫_W K(P, W) * ‖E W‖ₑ^{q_c}
  have hsum_K_meas : Measurable (fun W : Param d =>
      (∑ P ∈ Pset, ENNReal.ofReal (K P W)) * ‖E W‖ₑ ^ qCrit d) := by
    refine Measurable.mul ?_ (hE_cont.eNorm.measurable.pow_const _)
    refine Finset.measurable_sum Pset fun P _ => ?_
    exact (ENNReal.continuous_ofReal.comp
      ((ψ_x.continuous.comp (continuous_const.sub continuous_fst)).norm.mul
       (ψ_r.continuous.comp (continuous_const.sub continuous_snd)).norm)).measurable
  have hsum_B0 : ∫⁻ W in B0, (∑ P ∈ Pset, ENNReal.ofReal (K P W)) * ‖E W‖ₑ ^ qCrit d ∂ν ≤
      ENNReal.ofReal (Cx * Cr * C_pack * 4 * C_E ^ qCrit d * lLog Z ^ 2 * G ^ qCrit d) := by
    have hpt : ∀ W : Param d,
        (∑ P ∈ Pset, ENNReal.ofReal (K P W)) ≤ ENNReal.ofReal (Cx * Cr * C_pack) := fun W => by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun P _ => by dsimp only [K]; positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      calc ∑ P ∈ Pset, K P W
          ≤ ∑ P ∈ Pset, Cx * Cr * K0 P W := Finset.sum_le_sum fun P _ => hK_le P W
        _ = Cx * Cr * ∑ P ∈ Pset, K0 P W := (Finset.mul_sum _ _ _).symm
        _ ≤ Cx * Cr * C_pack := mul_le_mul_of_nonneg_left (hCpack Pset hsep W) (by positivity)
    have hB0_bd := hE_ball (2 * Z) (by linarith)
    have hl2 : lLog (2 * Z) ^ 2 ≤ 4 * lLog Z ^ 2 := by
      have h1 := lLog_two_pow_mul_le (show 0 ≤ Z by linarith) 0
      simp only [pow_one, Nat.cast_zero, zero_add] at h1
      nlinarith [lLog_pos (show 0 ≤ Z by linarith), lLog_pos (show 0 ≤ 2 * Z by linarith)]
    calc ∫⁻ W in B0, (∑ P ∈ Pset, ENNReal.ofReal (K P W)) * ‖E W‖ₑ ^ qCrit d ∂ν
        ≤ ∫⁻ W in B0, ENNReal.ofReal (Cx * Cr * C_pack) * ‖E W‖ₑ ^ qCrit d ∂ν :=
          lintegral_mono fun W => mul_le_mul' (hpt W) le_rfl
      _ = ENNReal.ofReal (Cx * Cr * C_pack) * ∫⁻ W in B0, ‖E W‖ₑ ^ qCrit d ∂ν :=
          lintegral_const_mul _ (hE_cont.eNorm.measurable.pow_const _)
      _ ≤ ENNReal.ofReal (Cx * Cr * C_pack) *
            ENNReal.ofReal (C_E ^ qCrit d * lLog (2 * Z) ^ 2 * G ^ qCrit d) :=
          mul_le_mul' le_rfl hB0_bd
      _ ≤ ENNReal.ofReal (Cx * Cr * C_pack * 4 * C_E ^ qCrit d * lLog Z ^ 2 * G ^ qCrit d) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have hnn : 0 ≤ Cx * Cr * C_pack * C_E ^ qCrit d * G ^ qCrit d := by positivity
          nlinarith
  have hsum_Sl : ∀ l : ℕ,
      ∫⁻ W in Sl l, (∑ P ∈ Pset, ENNReal.ofReal (K P W)) * ‖E W‖ₑ ^ qCrit d ∂ν ≤
        ENNReal.ofReal (Cx * Cr * C_pack * 144 * C_E ^ qCrit d * lLog Z ^ 2 * G ^ qCrit d) *
          ENNReal.ofReal ((2 : ℝ)⁻¹ ^ l) := by
    intro l
    have hSl_meas : MeasurableSet (Sl l) := by
      have hc : Continuous (fun W : Param d => euclidParamNorm (W - P₀)) := by
        unfold euclidParamNorm
        exact Real.continuous_sqrt.comp
          (((continuous_fst.sub continuous_const).norm.pow 2).add
            ((continuous_snd.sub continuous_const).pow 2))
      exact (isClosed_le continuous_const hc).measurableSet.inter
        (isOpen_lt hc continuous_const).measurableSet
    have hSl_sub : Sl l ⊆ paramBall P₀ ((2 : ℝ) ^ (l + 2) * Z) := fun W hW => hW.2
    have hpt : ∀ W ∈ Sl l,
        (∑ P ∈ Pset, ENNReal.ofReal (K P W)) ≤
          ENNReal.ofReal (Cx * Cr * 16 * ((2 : ℝ) ^ l) ^ (-(4 : ℝ)) * C_pack) := by
      intro W hW
      rw [← ENNReal.ofReal_sum_of_nonneg (fun P _ => by dsimp only [K]; positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hterm_P : ∀ P ∈ Pset, K P W ≤ Cx * Cr * 16 * ((2 : ℝ) ^ l) ^ (-(4 : ℝ)) * K0 P W := by
        intro P hP
        have hPball : P ∈ paramBall P₀ Z := hball P hP
        have hPself : P ∈ paramBall P (1 / 2) := by
          simp [paramBall, euclidParamNorm]
        have hdist : (2 : ℝ) ^ l ≤ euclidParamNorm (W - P) := by
          have := annulus_dist_lower_bound hZ hPball hPself hW.1
          rwa [euclidParamNorm_sub_rev P W] at this
        exact hK_decay P W l hdist
      calc ∑ P ∈ Pset, K P W
          ≤ ∑ P ∈ Pset, Cx * Cr * 16 * ((2 : ℝ) ^ l) ^ (-(4 : ℝ)) * K0 P W :=
            Finset.sum_le_sum hterm_P
        _ = Cx * Cr * 16 * ((2 : ℝ) ^ l) ^ (-(4 : ℝ)) * ∑ P ∈ Pset, K0 P W :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ Cx * Cr * 16 * ((2 : ℝ) ^ l) ^ (-(4 : ℝ)) * C_pack :=
            mul_le_mul_of_nonneg_left (hCpack Pset hsep W) (by positivity)
    have hR_ge2 : 2 ≤ (2 : ℝ) ^ (l + 2) * Z := by
      have : (1 : ℝ) ≤ (2 : ℝ) ^ (l + 2) := one_le_pow₀ (by norm_num)
      nlinarith
    have hSl_E : ∫⁻ W in Sl l, ‖E W‖ₑ ^ qCrit d ∂ν ≤
        ENNReal.ofReal (C_E ^ qCrit d * lLog ((2 : ℝ) ^ (l + 2) * Z) ^ 2 * G ^ qCrit d) :=
      (lintegral_mono_set hSl_sub).trans (hE_ball ((2 : ℝ) ^ (l + 2) * Z) hR_ge2)
    have hl_bd : lLog ((2 : ℝ) ^ (l + 2) * Z) ^ 2 ≤ 9 * (2 : ℝ) ^ l * lLog Z ^ 2 := by
      have h1 := lLog_two_pow_mul_le (show 0 ≤ Z by linarith) (l + 1)
      have h2 := sq_add_three_le_nine_mul_two_pow l
      have hl_nn : 0 ≤ lLog Z := (lLog_pos (by linarith)).le
      have hl_nn2 : 0 ≤ lLog ((2 : ℝ) ^ (l + 2) * Z) := (lLog_pos (by positivity)).le
      have h1' : lLog ((2 : ℝ) ^ (l + 2) * Z) ≤ ((l : ℝ) + 3) * lLog Z := by
        have heq1 : l + 1 + 1 = l + 2 := by omega
        rw [heq1] at h1
        push_cast at h1
        linarith
      calc lLog ((2 : ℝ) ^ (l + 2) * Z) ^ 2
          ≤ (((l : ℝ) + 3) * lLog Z) ^ 2 := by nlinarith
        _ = ((l : ℝ) + 3) ^ 2 * lLog Z ^ 2 := by ring
        _ ≤ (9 * (2 : ℝ) ^ l) * lLog Z ^ 2 := mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
        _ = 9 * (2 : ℝ) ^ l * lLog Z ^ 2 := by ring
    calc ∫⁻ W in Sl l, (∑ P ∈ Pset, ENNReal.ofReal (K P W)) * ‖E W‖ₑ ^ qCrit d ∂ν
        ≤ ∫⁻ W in Sl l, ENNReal.ofReal (Cx * Cr * 16 * ((2 : ℝ) ^ l) ^ (-(4 : ℝ)) * C_pack) *
            ‖E W‖ₑ ^ qCrit d ∂ν :=
          setLIntegral_mono' hSl_meas fun W hW => mul_le_mul' (hpt W hW) le_rfl
      _ = ENNReal.ofReal (Cx * Cr * 16 * ((2 : ℝ) ^ l) ^ (-(4 : ℝ)) * C_pack) *
            ∫⁻ W in Sl l, ‖E W‖ₑ ^ qCrit d ∂ν :=
          lintegral_const_mul _ (hE_cont.eNorm.measurable.pow_const _)
      _ ≤ ENNReal.ofReal (Cx * Cr * 16 * ((2 : ℝ) ^ l) ^ (-(4 : ℝ)) * C_pack) *
            ENNReal.ofReal (C_E ^ qCrit d * lLog ((2 : ℝ) ^ (l + 2) * Z) ^ 2 * G ^ qCrit d) :=
          mul_le_mul' le_rfl hSl_E
      _ ≤ ENNReal.ofReal (Cx * Cr * C_pack * 144 * C_E ^ qCrit d * lLog Z ^ 2 * G ^ qCrit d) *
            ENNReal.ofReal ((2 : ℝ)⁻¹ ^ l) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have hpow_le : ((2 : ℝ) ^ l) ^ (-(4 : ℝ)) * (2 : ℝ) ^ l ≤ (2 : ℝ)⁻¹ ^ l := by
            have h2l_pos : (0 : ℝ) < (2 : ℝ) ^ l := by positivity
            rw [Real.rpow_neg h2l_pos.le, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num,
                Real.rpow_natCast, inv_pow]
            have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ l := one_le_pow₀ (by norm_num)
            have hinv : (((2 : ℝ) ^ l) ^ 4)⁻¹ * (2 : ℝ) ^ l = (((2 : ℝ) ^ l) ^ 3)⁻¹ := by
              field_simp [h2l_pos.ne']
            rw [hinv]
            have hle3 : (2 : ℝ) ^ l ≤ ((2 : ℝ) ^ l) ^ 3 := by
              calc (2 : ℝ) ^ l = (2 : ℝ) ^ l * 1 ^ 2 := by ring
                _ ≤ (2 : ℝ) ^ l * ((2 : ℝ) ^ l) ^ 2 :=
                  mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le_one hge1 2) h2l_pos.le
                _ = ((2 : ℝ) ^ l) ^ 3 := by ring
            exact inv_anti₀ h2l_pos hle3
          have hcoeff_nn : 0 ≤ Cx * Cr * 16 * ((2 : ℝ) ^ l) ^ (-(4 : ℝ)) * C_pack *
              C_E ^ qCrit d * G ^ qCrit d := by positivity
          calc (Cx * Cr * 16 * ((2 : ℝ) ^ l) ^ (-(4 : ℝ)) * C_pack) *
                  (C_E ^ qCrit d * lLog ((2 : ℝ) ^ (l + 2) * Z) ^ 2 * G ^ qCrit d)
              ≤ (Cx * Cr * 16 * ((2 : ℝ) ^ l) ^ (-(4 : ℝ)) * C_pack) *
                  (C_E ^ qCrit d * (9 * (2 : ℝ) ^ l * lLog Z ^ 2) * G ^ qCrit d) := by
                have h1 : 0 ≤ Cx * Cr * 16 * ((2 : ℝ) ^ l) ^ (-(4 : ℝ)) * C_pack := by positivity
                have h2 : 0 ≤ C_E ^ qCrit d := by positivity
                have h3 : 0 ≤ G ^ qCrit d := by positivity
                nlinarith
            _ = (Cx * Cr * C_pack * 144 * C_E ^ qCrit d * lLog Z ^ 2 * G ^ qCrit d) *
                  (((2 : ℝ) ^ l) ^ (-(4 : ℝ)) * (2 : ℝ) ^ l) := by ring
            _ ≤ (Cx * Cr * C_pack * 144 * C_E ^ qCrit d * lLog Z ^ 2 * G ^ qCrit d) *
                  (2 : ℝ)⁻¹ ^ l :=
                mul_le_mul_of_nonneg_left hpow_le (by positivity)
  -- Sum geometric series ∑' l, (1/2)^l ≤ 2
  have hgeom : (∑' l : ℕ, ENNReal.ofReal ((2 : ℝ)⁻¹ ^ l)) ≤ ENNReal.ofReal 2 := by
    refine ENNReal.tsum_le_of_sum_range_le fun n => ?_
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hgs := geom_sum_eq (by norm_num : (2 : ℝ)⁻¹ ≠ 1) n
    rw [hgs]
    have hnn : 0 ≤ (2 : ℝ)⁻¹ ^ n := by positivity
    have hrew : ((2 : ℝ)⁻¹ ^ n - 1) / ((2 : ℝ)⁻¹ - 1) = 2 * (1 - (2 : ℝ)⁻¹ ^ n) := by ring
    linarith
  have htot_enn :
      ENNReal.ofReal (∑ P ∈ Pset, ‖E P‖ ^ qCrit d) ≤
        ENNReal.ofReal (M_K ^ (qCrit d / pCrit d) * Cx * Cr * C_pack * (4 + 288) *
          C_E ^ qCrit d * lLog Z ^ 2 * G ^ qCrit d) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => Real.rpow_nonneg (norm_nonneg _) _)]
    have hrew_sum : ∑ P ∈ Pset, ENNReal.ofReal (‖E P‖ ^ qCrit d) =
        ∑ P ∈ Pset, ‖E P‖ₑ ^ qCrit d := by
      refine Finset.sum_congr rfl fun P _ => ?_
      rw [← ofReal_norm_eq_eNorm_le, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq0.le]
    rw [hrew_sum]
    calc ∑ P ∈ Pset, ‖E P‖ₑ ^ qCrit d
        ≤ ∑ P ∈ Pset, ENNReal.ofReal (M_K ^ (qCrit d / pCrit d)) *
            ∫⁻ W : Param d, ENNReal.ofReal (K P W) * ‖E W‖ₑ ^ qCrit d ∂ν :=
          Finset.sum_le_sum fun P _ => hE_pt P
      _ = ENNReal.ofReal (M_K ^ (qCrit d / pCrit d)) *
            ∫⁻ W : Param d, (∑ P ∈ Pset, ENNReal.ofReal (K P W)) * ‖E W‖ₑ ^ qCrit d ∂ν := by
          rw [← Finset.mul_sum]
          congr 1
          have hlsum : ∀ S : Finset (Param d),
              ∑ P ∈ S, ∫⁻ W : Param d, ENNReal.ofReal (K P W) * ‖E W‖ₑ ^ qCrit d ∂ν =
                ∫⁻ W : Param d, (∑ P ∈ S, ENNReal.ofReal (K P W)) * ‖E W‖ₑ ^ qCrit d ∂ν := by
            intro S
            induction S using Finset.induction_on with
            | empty => simp
            | @insert P S hP ih =>
              rw [Finset.sum_insert hP, ih]
              have hmP : Measurable (fun W : Param d => ENNReal.ofReal (K P W) * ‖E W‖ₑ ^ qCrit d) :=
                (ENNReal.continuous_ofReal.comp
                  ((ψ_x.continuous.comp (continuous_const.sub continuous_fst)).norm.mul
                   (ψ_r.continuous.comp (continuous_const.sub continuous_snd)).norm)).measurable.mul
                  (hE_cont.eNorm.measurable.pow_const _)
              rw [← lintegral_add_left hmP]
              refine lintegral_congr fun W => by rw [Finset.sum_insert hP, add_mul]
          exact hlsum Pset
      _ ≤ ENNReal.ofReal (M_K ^ (qCrit d / pCrit d)) *
            ((∫⁻ W in B0, (∑ P ∈ Pset, ENNReal.ofReal (K P W)) * ‖E W‖ₑ ^ qCrit d ∂ν) +
              ∑' l : ℕ, ∫⁻ W in Sl l, (∑ P ∈ Pset, ENNReal.ofReal (K P W)) * ‖E W‖ₑ ^ qCrit d ∂ν) := by
          refine mul_le_mul' le_rfl ?_
          calc ∫⁻ W : Param d, (∑ P ∈ Pset, ENNReal.ofReal (K P W)) * ‖E W‖ₑ ^ qCrit d ∂ν
              = ∫⁻ W in Set.univ, (∑ P ∈ Pset, ENNReal.ofReal (K P W)) * ‖E W‖ₑ ^ qCrit d ∂ν :=
                (setLIntegral_univ _).symm
            _ ≤ ∫⁻ W in B0 ∪ ⋃ l : ℕ, Sl l,
                  (∑ P ∈ Pset, ENNReal.ofReal (K P W)) * ‖E W‖ₑ ^ qCrit d ∂ν :=
                lintegral_mono_set hcov
            _ ≤ (∫⁻ W in B0, (∑ P ∈ Pset, ENNReal.ofReal (K P W)) * ‖E W‖ₑ ^ qCrit d ∂ν) +
                  ∫⁻ W in ⋃ l : ℕ, Sl l, (∑ P ∈ Pset, ENNReal.ofReal (K P W)) * ‖E W‖ₑ ^ qCrit d ∂ν :=
                lintegral_union_le _ _ _
            _ ≤ _ := add_le_add le_rfl (lintegral_iUnion_le _ _)
      _ ≤ ENNReal.ofReal (M_K ^ (qCrit d / pCrit d)) *
            (ENNReal.ofReal (Cx * Cr * C_pack * 4 * C_E ^ qCrit d * lLog Z ^ 2 * G ^ qCrit d) +
              ENNReal.ofReal (Cx * Cr * C_pack * 144 * C_E ^ qCrit d * lLog Z ^ 2 * G ^ qCrit d) *
                ENNReal.ofReal 2) := by
          refine mul_le_mul' le_rfl (add_le_add hsum_B0 ?_)
          calc ∑' l : ℕ, ∫⁻ W in Sl l, (∑ P ∈ Pset, ENNReal.ofReal (K P W)) * ‖E W‖ₑ ^ qCrit d ∂ν
              ≤ ∑' l : ℕ, ENNReal.ofReal (Cx * Cr * C_pack * 144 * C_E ^ qCrit d * lLog Z ^ 2 * G ^ qCrit d) *
                  ENNReal.ofReal ((2 : ℝ)⁻¹ ^ l) := ENNReal.tsum_le_tsum hsum_Sl
            _ = ENNReal.ofReal (Cx * Cr * C_pack * 144 * C_E ^ qCrit d * lLog Z ^ 2 * G ^ qCrit d) *
                  ∑' l : ℕ, ENNReal.ofReal ((2 : ℝ)⁻¹ ^ l) := ENNReal.tsum_mul_left
            _ ≤ _ := mul_le_mul' le_rfl hgeom
      _ = ENNReal.ofReal (M_K ^ (qCrit d / pCrit d) * Cx * Cr * C_pack * (4 + 288) *
            C_E ^ qCrit d * lLog Z ^ 2 * G ^ qCrit d) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
              ← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
  have htot_real : ∑ P ∈ Pset, ‖E P‖ ^ qCrit d ≤
      M_K ^ (qCrit d / pCrit d) * Cx * Cr * C_pack * (4 + 288) *
        C_E ^ qCrit d * lLog Z ^ 2 * G ^ qCrit d :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp htot_enn
  calc (∑ P ∈ Pset, ‖E P‖ ^ qCrit d) ^ (1 / qCrit d)
      ≤ (M_K ^ (qCrit d / pCrit d) * Cx * Cr * C_pack * (4 + 288) *
          C_E ^ qCrit d * lLog Z ^ 2 * G ^ qCrit d) ^ (1 / qCrit d) :=
        Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _)
          htot_real (by positivity)
    _ = (M_K ^ (qCrit d / pCrit d) * Cx * Cr * C_pack * (4 + 288)) ^ (1 / qCrit d) *
          C_E * lLog Z ^ (2 / qCrit d) * G := by
        set A0 : ℝ := M_K ^ (qCrit d / pCrit d) * Cx * Cr * C_pack * (4 + 288)
        have hA0_nn : 0 ≤ A0 := by positivity
        have hlZ_nn : 0 ≤ lLog Z := (lLog_pos (by linarith)).le
        have hrew : M_K ^ (qCrit d / pCrit d) * Cx * Cr * C_pack * (4 + 288) *
              C_E ^ qCrit d * lLog Z ^ 2 * G ^ qCrit d =
            A0 * (C_E ^ qCrit d * (lLog Z ^ 2 * G ^ qCrit d)) := by dsimp only [A0]; ring
        rw [hrew,
            Real.mul_rpow (x := A0) hA0_nn (by positivity),
            Real.mul_rpow (x := C_E ^ qCrit d) (by positivity) (by positivity),
            Real.mul_rpow (x := lLog Z ^ 2) (sq_nonneg _) (Real.rpow_nonneg hG_nn _),
            ← Real.rpow_mul hCE_pos.le, mul_one_div_cancel hq0.ne', Real.rpow_one,
            ← Real.rpow_natCast (lLog Z) 2, ← Real.rpow_mul hlZ_nn,
            show ((2 : ℕ) : ℝ) * (1 / qCrit d) = 2 / qCrit d by push_cast; ring,
            ← Real.rpow_mul hG_nn, mul_one_div_cancel hq0.ne', Real.rpow_one]
        ring
    _ ≤ C_tot * lLog Z ^ (2 / qCrit d) * G := by
        have h1 : (M_K ^ (qCrit d / pCrit d) * Cx * Cr * C_pack * (4 + 288)) ^ (1 / qCrit d) * C_E ≤
            C_tot := by dsimp only [C_tot]; linarith
        have h2 : 0 ≤ lLog Z ^ (2 / qCrit d) * G :=
          mul_nonneg (Real.rpow_nonneg (lLog_pos (by linarith)).le _) hG_nn
        nlinarith

private lemma duality_discrete_extension {d : ℕ} (hd : 3 ≤ d)
    (φ : SchwartzMap ℝ ℂ) (Pset : Finset (Param d)) (a : Param d → ℂ)
    (K : ℝ) (hK : 0 ≤ K)
    (hdual : ∀ g : Metric.sphere (0 : Space d) 1 × ℝ → ℂ,
      AEStronglyMeasurable g ((volume : Measure (Space d)).toSphere.prod volume) →
      Integrable g ((volume : Measure (Space d)).toSphere.prod volume) →
      eLpNorm g (ENNReal.ofReal (qCrit d))
        ((volume : Measure (Space d)).toSphere.prod volume) ≠ ⊤ →
      (∑ P ∈ Pset, ‖dualExtOp (fun t => φ (-t)) g P‖ ^ qCrit d) ^ (1 / qCrit d) ≤
        K * (eLpNorm g (ENNReal.ofReal (qCrit d))
          ((volume : Measure (Space d)).toSphere.prod volume)).toReal) :
    eLpNorm
        (fun z : Metric.sphere (0 : Space d) 1 × ℝ =>
          ∑ P ∈ Pset, a P * φ (z.2 - piProj (z.1 : Space d) P))
        (ENNReal.ofReal (pCrit d))
        ((volume : Measure (Space d)).toSphere.prod volume) ≤
      ENNReal.ofReal (K * (∑ P ∈ Pset, ‖a P‖ ^ pCrit d) ^ (1 / pCrit d)) := by
  set σ : Measure (Metric.sphere (0 : Space d) 1) := (volume : Measure (Space d)).toSphere
  set μ : Measure (Metric.sphere (0 : Space d) 1 × ℝ) := σ.prod volume
  have hp0 : 0 < pCrit d := pCrit_pos hd
  have hp1 : 1 < pCrit d := one_lt_pCrit hd
  have hp2 : pCrit d < 2 := pCrit_lt_two hd
  have hq0 : 0 < qCrit d := qCrit_pos hd
  have hq1 : 1 < qCrit d := one_lt_qCrit hd
  have hp_ne0 : ENNReal.ofReal (pCrit d) ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  have hp_netop : ENNReal.ofReal (pCrit d) ≠ ⊤ := ENNReal.ofReal_ne_top
  have hq_ne0 : ENNReal.ofReal (qCrit d) ≠ 0 := (ENNReal.ofReal_pos.mpr hq0).ne'
  have hq_netop : ENNReal.ofReal (qCrit d) ≠ ⊤ := ENNReal.ofReal_ne_top
  let F : Metric.sphere (0 : Space d) 1 × ℝ → ℂ := fun z =>
    ∑ P ∈ Pset, a P * φ (z.2 - piProj (z.1 : Space d) P)
  have hF_cont : Continuous F := by
    have hcont_S : ∀ S : Finset (Param d),
        Continuous (fun z : Metric.sphere (0 : Space d) 1 × ℝ =>
          ∑ P ∈ S, a P * φ (z.2 - piProj (z.1 : Space d) P)) := by
      intro S
      induction S using Finset.induction_on with
      | empty => simpa using continuous_const
      | @insert P S hP ih =>
        have heq : (fun z : Metric.sphere (0 : Space d) 1 × ℝ =>
            ∑ Q ∈ insert P S, a Q * φ (z.2 - piProj (z.1 : Space d) Q)) =
            fun z => a P * φ (z.2 - piProj (z.1 : Space d) P) +
              ∑ Q ∈ S, a Q * φ (z.2 - piProj (z.1 : Space d) Q) := by
          funext z; exact Finset.sum_insert hP
        rw [heq]
        refine (continuous_const.mul (φ.continuous.comp (continuous_snd.sub ?_))).add ih
        unfold piProj
        exact (continuous_const.add (continuous_const.inner continuous_subtypeVal)).comp continuous_fst
    exact hcont_S Pset
  -- Rapid decay of F(u, s) in s
  obtain ⟨Cφ, hCφ_pos, hCφ⟩ := schwartz_decay_rpow_le φ 4
  have hF_decay : ∃ M_F : ℝ, 0 < M_F ∧ ∀ z : Metric.sphere (0 : Space d) 1 × ℝ,
      ‖F z‖ ≤ M_F * (1 + |z.2|) ^ (-(4 : ℝ)) := by
    set M_F : ℝ := (∑ P ∈ Pset, ‖a P‖ * Cφ * (1 + 2 * euclidParamNorm P) ^ 4) + 1
    refine ⟨M_F, by positivity, fun z => ?_⟩
    have hu : ‖(z.1 : Space d)‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using z.1.2
    have hterm : ∀ P ∈ Pset,
        ‖a P * φ (z.2 - piProj (z.1 : Space d) P)‖ ≤
          (‖a P‖ * Cφ * (1 + 2 * euclidParamNorm P) ^ 4) * (1 + |z.2|) ^ (-(4 : ℝ)) := by
      intro P _
      set MP : ℝ := 1 + 2 * euclidParamNorm P
      have hMP_pos : 0 < MP := by linarith [euclidParamNorm_nonneg P]
      have hpi : |piProj (z.1 : Space d) P| ≤ 2 * euclidParamNorm P := abs_piProj_le hu P
      have htri : 1 + |z.2| ≤ MP * (1 + |z.2 - piProj (z.1 : Space d) P|) := by
        have hsub : |z.2| ≤ |piProj (z.1 : Space d) P| + |z.2 - piProj (z.1 : Space d) P| := by
          have : z.2 = piProj (z.1 : Space d) P + (z.2 - piProj (z.1 : Space d) P) := by ring
          calc |z.2| = |piProj (z.1 : Space d) P + (z.2 - piProj (z.1 : Space d) P)| :=
                congrArg abs this
            _ ≤ |piProj (z.1 : Space d) P| + |z.2 - piProj (z.1 : Space d) P| := abs_add_le _ _
        dsimp only [MP]
        nlinarith [abs_nonneg (z.2 - piProj (z.1 : Space d) P), euclidParamNorm_nonneg P]
      have hpow := Real.rpow_le_rpow_of_nonpos (show 0 < 1 + |z.2| by positivity) htri (by norm_num : -(4 : ℝ) ≤ 0)
      rw [Real.mul_rpow hMP_pos.le (by positivity), Real.rpow_neg hMP_pos.le,
          show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hpow
      have hmul : (1 + |z.2 - piProj (z.1 : Space d) P|) ^ (-(4 : ℝ)) ≤
          MP ^ 4 * (1 + |z.2|) ^ (-(4 : ℝ)) := by
        have hMP4 : 0 < MP ^ 4 := by positivity
        have := mul_le_mul_of_nonneg_left hpow hMP4.le
        rwa [← mul_assoc, mul_inv_cancel₀ hMP4.ne', one_mul] at this
      rw [norm_mul]
      calc ‖a P‖ * ‖φ (z.2 - piProj (z.1 : Space d) P)‖
          ≤ ‖a P‖ * (Cφ * (1 + |z.2 - piProj (z.1 : Space d) P|) ^ (-(4 : ℝ))) := by
            have := hCφ (z.2 - piProj (z.1 : Space d) P)
            rw [Real.norm_eq_abs] at this
            exact mul_le_mul_of_nonneg_left (by simpa using this) (norm_nonneg _)
        _ ≤ ‖a P‖ * (Cφ * (MP ^ 4 * (1 + |z.2|) ^ (-(4 : ℝ)))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmul hCφ_pos.le) (norm_nonneg _)
        _ = (‖a P‖ * Cφ * MP ^ 4) * (1 + |z.2|) ^ (-(4 : ℝ)) := by ring
    calc ‖F z‖ ≤ ∑ P ∈ Pset, ‖a P * φ (z.2 - piProj (z.1 : Space d) P)‖ := norm_sum_le _ _
      _ ≤ ∑ P ∈ Pset, (‖a P‖ * Cφ * (1 + 2 * euclidParamNorm P) ^ 4) * (1 + |z.2|) ^ (-(4 : ℝ)) :=
          Finset.sum_le_sum hterm
      _ = (∑ P ∈ Pset, ‖a P‖ * Cφ * (1 + 2 * euclidParamNorm P) ^ 4) * (1 + |z.2|) ^ (-(4 : ℝ)) :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ M_F * (1 + |z.2|) ^ (-(4 : ℝ)) :=
          mul_le_mul_of_nonneg_right (by dsimp only [M_F]; linarith) (by positivity)
  obtain ⟨M_F, hMF_pos, hMF⟩ := hF_decay
  -- Define dual test function g(z) = ‖F z‖^{p_c - 2} * star (F z)
  let g : Metric.sphere (0 : Space d) 1 × ℝ → ℂ := fun z =>
    if F z = 0 then 0 else ((‖F z‖ ^ (pCrit d - 2) : ℝ) : ℂ) * star (F z)
  have hg_norm_eq : ∀ z, ‖g z‖ = ‖F z‖ ^ (pCrit d - 1) := by
    intro z
    dsimp only [g]
    split_ifs with h0
    · rw [h0, norm_zero, Real.zero_rpow (by linarith)]
    · have hFpos : 0 < ‖F z‖ := norm_pos_iff.mpr h0
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), norm_star,
          ← Real.rpow_add_one hFpos.ne']
      congr 1; ring
  have hg_pair_eq : ∀ z, F z * g z = ((‖F z‖ ^ pCrit d : ℝ) : ℂ) := by
    intro z
    dsimp only [g]
    split_ifs with h0
    · rw [h0, mul_zero, norm_zero, Real.zero_rpow hp0.ne', Complex.ofReal_zero]
    · have hFpos : 0 < ‖F z‖ := norm_pos_iff.mpr h0
      have hconj : F z * star (F z) = ((‖F z‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      calc F z * (((‖F z‖ ^ (pCrit d - 2) : ℝ) : ℂ) * star (F z))
          = ((‖F z‖ ^ (pCrit d - 2) : ℝ) : ℂ) * (F z * star (F z)) := by ring
        _ = ((‖F z‖ ^ (pCrit d - 2) * ‖F z‖ ^ 2 : ℝ) : ℂ) := by rw [hconj, Complex.ofReal_mul]
        _ = ((‖F z‖ ^ pCrit d : ℝ) : ℂ) := by
            congr 1
            rw [← Real.rpow_natCast ‖F z‖ 2, ← Real.rpow_add hFpos]
            congr 1; push_cast; ring
  have hg_meas : AEStronglyMeasurable g μ := by
    have hset : MeasurableSet {z : Metric.sphere (0 : Space d) 1 × ℝ | F z = 0} :=
      (isClosed_eq hF_cont continuous_const).measurableSet
    have hm_else : Measurable (fun z : Metric.sphere (0 : Space d) 1 × ℝ =>
        ((‖F z‖ ^ (pCrit d - 2) : ℝ) : ℂ) * star (F z)) :=
      (Complex.continuous_ofReal.measurable.comp
        (hF_cont.norm.measurable.pow_const _)).mul (continuous_star.comp hF_cont).measurable
    exact (Measurable.ite hset measurable_const hm_else).aestronglyMeasurable
  have hg_int : Integrable g μ := by
    refine ⟨hg_meas, ?_⟩
    have hpt : ∀ z : Metric.sphere (0 : Space d) 1 × ℝ,
        ‖g z‖ₑ ≤ ENNReal.ofReal (M_F ^ (pCrit d - 1)) * ENNReal.ofReal ((1 + |z.2|) ^ (-(2 : ℝ))) := by
      intro z
      rw [← ofReal_norm_eq_eNorm_le, hg_norm_eq z, ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 : ‖F z‖ ^ (pCrit d - 1) ≤ (M_F * (1 + |z.2|) ^ (-(4 : ℝ))) ^ (pCrit d - 1) :=
        Real.rpow_le_rpow (norm_nonneg _) (hMF z) (by linarith)
      rw [Real.mul_rpow hMF_pos.le (by positivity), ← Real.rpow_mul (by positivity)] at h1
      have hexp : -(4 : ℝ) * (pCrit d - 1) ≤ -(2 : ℝ) := by linarith [half_le_pCrit_sub_one hd]
      have h2 : (1 + |z.2|) ^ (-(4 : ℝ) * (pCrit d - 1)) ≤ (1 + |z.2|) ^ (-(2 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg z.2]) hexp
      exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
    refine lt_of_le_of_lt (lintegral_mono hpt) ?_
    have hmeas_snd : Measurable (fun z : Metric.sphere (0 : Space d) 1 × ℝ =>
        ENNReal.ofReal ((1 + |z.2|) ^ (-(2 : ℝ)))) :=
      ENNReal.measurable_ofReal.comp
        (((continuous_const.add (continuous_abs.comp continuous_snd)).measurable).pow_const _)
    rw [lintegral_const_mul _ hmeas_snd, lintegral_prod _ hmeas_snd.aemeasurable]
    simp only [lintegral_const]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.mul_lt_top lintegral_one_add_abs_sq_lt_top_le (toSphere_univ_lt_top d))
  -- Show F ∈ L^{p_c}(μ) and ∫ ‖g‖^{q_c} = ∫ ‖F‖^{p_c} < ⊤
  set I : ℝ≥0∞ := ∫⁻ z, ‖F z‖ₑ ^ pCrit d ∂μ
  have hI_lt_top : I < ⊤ := by
    have hpt : ∀ z : Metric.sphere (0 : Space d) 1 × ℝ,
        ‖F z‖ₑ ^ pCrit d ≤ ENNReal.ofReal (M_F ^ pCrit d) * ENNReal.ofReal ((1 + |z.2|) ^ (-(2 : ℝ))) := by
      intro z
      rw [← ofReal_norm_eq_eNorm_le, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le,
          ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 : ‖F z‖ ^ pCrit d ≤ (M_F * (1 + |z.2|) ^ (-(4 : ℝ))) ^ pCrit d :=
        Real.rpow_le_rpow (norm_nonneg _) (hMF z) hp0.le
      rw [Real.mul_rpow hMF_pos.le (by positivity), ← Real.rpow_mul (by positivity)] at h1
      have h2 : (1 + |z.2|) ^ (-(4 : ℝ) * pCrit d) ≤ (1 + |z.2|) ^ (-(2 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg z.2]) (by linarith)
      exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
    refine lt_of_le_of_lt (lintegral_mono hpt) ?_
    have hmeas_snd : Measurable (fun z : Metric.sphere (0 : Space d) 1 × ℝ =>
        ENNReal.ofReal ((1 + |z.2|) ^ (-(2 : ℝ)))) :=
      ENNReal.measurable_ofReal.comp
        (((continuous_const.add (continuous_abs.comp continuous_snd)).measurable).pow_const _)
    rw [lintegral_const_mul _ hmeas_snd, lintegral_prod _ hmeas_snd.aemeasurable]
    simp only [lintegral_const]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.mul_lt_top lintegral_one_add_abs_sq_lt_top_le (toSphere_univ_lt_top d))
  have hg_Lq_eq : eLpNorm g (ENNReal.ofReal (qCrit d)) μ = I ^ (1 / qCrit d) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq_ne0 hq_netop hg_meas,
        ENNReal.toReal_ofReal hq0.le]
    congr 1
    refine lintegral_congr fun z => ?_
    rw [← ofReal_norm_eq_eNorm_le, ← ofReal_norm_eq_eNorm_le, hg_norm_eq z,
        ENNReal.ofReal_rpow_of_nonneg (by positivity) hq0.le,
        ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le,
        ← Real.rpow_mul (norm_nonneg _), pCrit_sub_one_mul_qCrit hd]
  have hg_fin : eLpNorm g (ENNReal.ofReal (qCrit d)) μ ≠ ⊤ := by
    rw [hg_Lq_eq]
    exact (ENNReal.rpow_lt_top_of_nonneg (by positivity) hI_lt_top.ne).ne
  -- Compute ∫ F * g = I.toReal and also = ∑ a P * dualExtOp (φ(-·)) g P
  have hFg_int : Integrable (fun z => F z * g z) μ := by
    have hF_bdd : ∀ z, ‖F z‖ ≤ M_F := fun z => by
      refine (hMF z).trans ?_
      have h1 : (1 + |z.2|) ^ (-(4 : ℝ)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by linarith [abs_nonneg z.2]) (by norm_num)
      nlinarith
    exact (hg_int.norm.const_mul M_F).mono' (hF_cont.aestronglyMeasurable.mul hg_meas)
      (Eventually.of_forall fun z => by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hF_bdd z) (norm_nonneg _))
  have hI_eq_int : I.toReal = ‖∫ z, F z * g z ∂μ‖ := by
    have hnorm_int : Integrable (fun z => ‖F z‖ ^ pCrit d) μ := by
      have hre : (fun z => (F z * g z).re) = fun z => ‖F z‖ ^ pCrit d := by
        funext z; rw [hg_pair_eq z]; simp
      rw [← hre]; exact hFg_int.re
    have hval : ∫ z, F z * g z ∂μ = ((∫ z, ‖F z‖ ^ pCrit d ∂μ : ℝ) : ℂ) := by
      simp_rw [hg_pair_eq]; exact integral_ofReal
    rw [hval, Complex.norm_real, Real.norm_of_nonneg (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _)]
    have hlint : I = ENNReal.ofReal (∫ z, ‖F z‖ ^ pCrit d ∂μ) := by
      rw [ofReal_integral_eq_lintegral_ofReal hnorm_int
            (Eventually.of_forall fun _ => Real.rpow_nonneg (norm_nonneg _) _)]
      refine lintegral_congr fun z => ?_
      rw [← ofReal_norm_eq_eNorm_le, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]
    rw [hlint, ENNReal.toReal_ofReal (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _)]
  have hpair_sum : ∫ z, F z * g z ∂μ =
      ∑ P ∈ Pset, a P * dualExtOp (fun t => φ (-t)) g P := by
    obtain ⟨C0, hC0⟩ := φ.decay' 0 0
    have hφ_bdd : ∀ t : ℝ, ‖φ t‖ ≤ max C0 0 := fun t => by
      have := hC0 t
      simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at this
      change ‖φ t‖ ≤ C0 at this
      exact this.trans (le_max_left _ _)
    have hterm_int : ∀ P ∈ Pset, Integrable (fun z : Metric.sphere (0 : Space d) 1 × ℝ =>
        a P * (φ (z.2 - piProj (z.1 : Space d) P) * g z)) μ := fun P _ => by
      have hcont : Continuous (fun z : Metric.sphere (0 : Space d) 1 × ℝ =>
          φ (z.2 - piProj (z.1 : Space d) P)) := by
        refine φ.continuous.comp (continuous_snd.sub ?_)
        unfold piProj
        exact (continuous_const.add (continuous_const.inner continuous_subtypeVal)).comp continuous_fst
      exact ((hg_int.norm.const_mul (max C0 0)).const_mul ‖a P‖).mono'
        (continuous_const.aestronglyMeasurable.mul (hcont.aestronglyMeasurable.mul hg_meas))
        (Eventually.of_forall fun z => by
          rw [norm_mul, norm_mul]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (hφ_bdd _) (norm_nonneg _)) (norm_nonneg _))
    have hrew : (fun z => F z * g z) = fun z =>
        ∑ P ∈ Pset, a P * (φ (z.2 - piProj (z.1 : Space d) P) * g z) := by
      funext z; dsimp only [F]; rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun P _ => by ring
    have hint_sum : ∀ S : Finset (Param d),
        (∀ P ∈ S, Integrable (fun z : Metric.sphere (0 : Space d) 1 × ℝ =>
          a P * (φ (z.2 - piProj (z.1 : Space d) P) * g z)) μ) →
        ∫ z, (∑ P ∈ S, a P * (φ (z.2 - piProj (z.1 : Space d) P) * g z)) ∂μ =
          ∑ P ∈ S, ∫ z, a P * (φ (z.2 - piProj (z.1 : Space d) P) * g z) ∂μ := by
      intro S
      induction S using Finset.induction_on with
      | empty => intro _; simp
      | @insert P S hP ih =>
        intro hS
        have hP_int := hS P (Finset.mem_insert_self P S)
        have hS_int : ∀ Q ∈ S, Integrable (fun z : Metric.sphere (0 : Space d) 1 × ℝ =>
            a Q * (φ (z.2 - piProj (z.1 : Space d) Q) * g z)) μ :=
          fun Q hQ => hS Q (Finset.mem_insert_of_mem hQ)
        have hS_sum_int : Integrable (fun z : Metric.sphere (0 : Space d) 1 × ℝ =>
            ∑ Q ∈ S, a Q * (φ (z.2 - piProj (z.1 : Space d) Q) * g z)) μ := by
          clear ih hP_int hS hP P
          induction S using Finset.induction_on with
          | empty => simpa using integrable_zero _ _ _
          | @insert Q T hQ ihT =>
            have heq : (fun z : Metric.sphere (0 : Space d) 1 × ℝ =>
                ∑ R ∈ insert Q T, a R * (φ (z.2 - piProj (z.1 : Space d) R) * g z)) =
                fun z => a Q * (φ (z.2 - piProj (z.1 : Space d) Q) * g z) +
                  ∑ R ∈ T, a R * (φ (z.2 - piProj (z.1 : Space d) R) * g z) := by
              funext z; exact Finset.sum_insert hQ
            rw [heq]
            exact (hS_int Q (Finset.mem_insert_self Q T)).add
              (ihT fun R hR => hS_int R (Finset.mem_insert_of_mem hR))
        have heq : (fun z : Metric.sphere (0 : Space d) 1 × ℝ =>
            ∑ Q ∈ insert P S, a Q * (φ (z.2 - piProj (z.1 : Space d) Q) * g z)) =
            fun z => a P * (φ (z.2 - piProj (z.1 : Space d) P) * g z) +
              ∑ Q ∈ S, a Q * (φ (z.2 - piProj (z.1 : Space d) Q) * g z) := by
          funext z; exact Finset.sum_insert hP
        rw [heq, integral_add hP_int hS_sum_int, ih hS_int, Finset.sum_insert hP]
    rw [hrew, hint_sum Pset hterm_int]
    refine Finset.sum_congr rfl fun P hP => ?_
    rw [integral_const_mul]
    congr 1
    have hP_int : Integrable (fun z : Metric.sphere (0 : Space d) 1 × ℝ =>
        φ (z.2 - piProj (z.1 : Space d) P) * g z) μ := by
      have hcont : Continuous (fun z : Metric.sphere (0 : Space d) 1 × ℝ =>
          φ (z.2 - piProj (z.1 : Space d) P)) := by
        refine φ.continuous.comp (continuous_snd.sub ?_)
        unfold piProj
        exact (continuous_const.add (continuous_const.inner continuous_subtypeVal)).comp continuous_fst
      exact (hg_int.norm.const_mul (max C0 0)).mono'
        (hcont.aestronglyMeasurable.mul hg_meas)
        (Eventually.of_forall fun z => by
          rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hφ_bdd _) (norm_nonneg _))
    rw [integral_prod _ hP_int]
    unfold dualExtOp
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    refine integral_congr_ae (Eventually.of_forall fun s => ?_)
    dsimp only
    have hneg : -(piProj (u : Space d) P - s) = s - piProj (u : Space d) P := by ring
    rw [hneg]
  -- Discrete Hölder on Pset
  have hI_real_le : I.toReal ≤
      (∑ P ∈ Pset, ‖a P‖ ^ pCrit d) ^ (1 / pCrit d) *
        (K * (eLpNorm g (ENNReal.ofReal (qCrit d)) μ).toReal) := by
    rw [hI_eq_int, hpair_sum]
    have hhold := Real.inner_le_Lp_mul_Lq Pset (fun P => ‖a P‖)
      (fun P => ‖dualExtOp (fun t => φ (-t)) g P‖) (pCrit_holderConjugate_qCrit hd)
    have hnorm_sum : ‖∑ P ∈ Pset, a P * dualExtOp (fun t => φ (-t)) g P‖ ≤
        ∑ P ∈ Pset, ‖a P‖ * ‖dualExtOp (fun t => φ (-t)) g P‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun P _ => by rw [norm_mul])
    have hhold' : ∑ P ∈ Pset, ‖a P‖ * ‖dualExtOp (fun t => φ (-t)) g P‖ ≤
        (∑ P ∈ Pset, ‖a P‖ ^ pCrit d) ^ (1 / pCrit d) *
          (∑ P ∈ Pset, ‖dualExtOp (fun t => φ (-t)) g P‖ ^ qCrit d) ^ (1 / qCrit d) := by
      simpa only [abs_of_nonneg (norm_nonneg _)] using hhold
    exact (hnorm_sum.trans hhold').trans
      (mul_le_mul_of_nonneg_left (hdual g hg_meas hg_int hg_fin) (by positivity))
  -- Cancel I.toReal^{1/qCrit d}
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 hp_netop hF_cont.aestronglyMeasurable,
      ENNReal.toReal_ofReal hp0.le]
  change I ^ (1 / pCrit d) ≤ ENNReal.ofReal (K * (∑ P ∈ Pset, ‖a P‖ ^ pCrit d) ^ (1 / pCrit d))
  rw [← ENNReal.ofReal_toReal hI_lt_top.ne,
      ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := I)) with hI0 | hIpos
  · rw [← hI0, Real.zero_rpow (by positivity)]
    exact mul_nonneg hK (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _) _)
  · have hg_toReal : (eLpNorm g (ENNReal.ofReal (qCrit d)) μ).toReal = I.toReal ^ (1 / qCrit d) := by
      rw [hg_Lq_eq, ← ENNReal.ofReal_toReal hI_lt_top.ne,
          ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by positivity),
          ENNReal.toReal_ofReal (by positivity),
          ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
    rw [hg_toReal] at hI_real_le
    have hIq_pos : 0 < I.toReal ^ (1 / qCrit d) := Real.rpow_pos_of_pos hIpos _
    have hsplit : I.toReal = I.toReal ^ (1 / pCrit d) * I.toReal ^ (1 / qCrit d) := by
      rw [← Real.rpow_add hIpos, inv_pCrit_add_inv_qCrit hd, Real.rpow_one]
    have hmul : I.toReal ^ (1 / pCrit d) * I.toReal ^ (1 / qCrit d) ≤
        (K * (∑ P ∈ Pset, ‖a P‖ ^ pCrit d) ^ (1 / pCrit d)) * I.toReal ^ (1 / qCrit d) := by
      linarith
    exact le_of_mul_le_mul_right hmul hIq_pos

/-- **Lemma 3.2 (`lem:iterated-RS`, `j = 0` case)**: Dual sampling of `E_φ` yields the
uniform `ℓ^{p_c} → L^{p_c}(𝕊^{d-1} × ℝ)` bound needed for Lemma 5.4 (`Mult3D`). -/
theorem lem_3_2_iterated_RS_j0
    (d : ℕ) (hd : 3 ≤ d)
    (hEphi : LocalEphiProp d) :
    IteratedRSj0Prop d := by
  intro c C_b B_sch hc hcb hB
  have hCb : 0 < C_b := lt_trans hc hcb
  obtain ⟨φ₀, hcomp₀, hzero₀, hsupp₀, hone₀⟩ := exists_reproducing_schwartz c C_b hc hcb
  obtain ⟨C_samp, hCsamp, hsamp⟩ :=
    discrete_sampling_dualExtOp hd hEphi C_b hCb φ₀ hcomp₀ hzero₀ hsupp₀
  have hpi : 0 < Real.pi := Real.pi_pos
  refine ⟨2, C_samp * (4 * Real.pi * C_b * B_sch), by positivity, ?_⟩
  intro φ hsupp_φ hderiv_φ Z P₀ Pset a hZ hsep hball
  obtain ⟨φ_refl, hrefl_val, hrefl_ft, hrefl_deriv⟩ := schwartz_refl_deriv φ
  have hsupp_refl : ∀ ρ : ℝ, (∫ t : ℝ, φ_refl t * ePhase (-(t * ρ))) ≠ 0 →
      c ≤ |ρ| ∧ |ρ| ≤ C_b := by
    intro ρ hne
    rw [hrefl_ft] at hne
    simpa [abs_neg] using hsupp_φ (-ρ) hne
  have hderiv_refl : ∀ k ≤ 2, ∀ ρ : ℝ,
      ‖iteratedDeriv k (fun r => ∫ t : ℝ, φ_refl t * ePhase (-(t * r))) ρ‖ ≤ B_sch := by
    intro k hk ρ
    rw [hrefl_deriv k ρ]
    exact hderiv_φ k hk (-ρ)
  have hL1 : (∫ t : ℝ, ‖φ_refl t‖) ≤ 4 * Real.pi * C_b * B_sch :=
    schwartz_L1_bound_from_C2 C_b B_sch hCb hB φ_refl
      (fun ρ hne => (hsupp_refl ρ hne).2) hderiv_refl
  have hL1_nn : 0 ≤ ∫ t : ℝ, ‖φ_refl t‖ := integral_nonneg (fun _ => norm_nonneg _)
  have hl_pos : 0 < lLog Z ^ (2 / qCrit d) :=
    Real.rpow_pos_of_pos (lLog_pos (by linarith)) _
  set K : ℝ := C_samp * (4 * Real.pi * C_b * B_sch) * lLog Z ^ (2 / qCrit d)
  have hK : 0 ≤ K := by positivity
  apply duality_discrete_extension hd φ Pset a K hK
  intro g hg_meas hg_int hg_fin
  obtain ⟨h, hh_meas, hh_int, hh_eq, hh_lp⟩ :=
    dualExtOp_factor_reproducing hd c C_b hc hcb φ₀ φ_refl hsupp_refl hone₀ g
      hg_meas hg_int hg_fin
  have hh_fin : eLpNorm h (ENNReal.ofReal (qCrit d))
      ((volume : Measure (Space d)).toSphere.prod volume) ≠ ⊤ := by
    have hlt : eLpNorm h (ENNReal.ofReal (qCrit d))
        ((volume : Measure (Space d)).toSphere.prod volume) < ⊤ :=
      lt_of_le_of_lt hh_lp
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_top_iff_ne_top.mpr hg_fin))
    exact hlt.ne
  have hstep := hsamp Z P₀ Pset h hZ hsep hball hh_meas hh_int hh_fin
  have hh_toReal : (eLpNorm h (ENNReal.ofReal (qCrit d))
      ((volume : Measure (Space d)).toSphere.prod volume)).toReal ≤
      (4 * Real.pi * C_b * B_sch) *
        (eLpNorm g (ENNReal.ofReal (qCrit d))
          ((volume : Measure (Space d)).toSphere.prod volume)).toReal := by
    have h1 : (eLpNorm h (ENNReal.ofReal (qCrit d))
        ((volume : Measure (Space d)).toSphere.prod volume)).toReal ≤
        (ENNReal.ofReal (∫ t : ℝ, ‖φ_refl t‖) *
          eLpNorm g (ENNReal.ofReal (qCrit d))
            ((volume : Measure (Space d)).toSphere.prod volume)).toReal :=
      ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hg_fin) hh_lp
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hL1_nn] at h1
    exact le_trans h1 (mul_le_mul_of_nonneg_right hL1 ENNReal.toReal_nonneg)
  have hsum_eq : (∑ P ∈ Pset, ‖dualExtOp (fun t => φ (-t)) g P‖ ^ qCrit d) =
      ∑ P ∈ Pset, ‖dualExtOp (fun t => φ₀ t) h P‖ ^ qCrit d := by
    refine Finset.sum_congr rfl fun P _ => ?_
    have hfun : (fun t => φ (-t)) = (fun t => φ_refl t) := funext fun t => (hrefl_val t).symm
    rw [hfun, hh_eq P]
  rw [hsum_eq]
  have hcoeff_nn : 0 ≤ C_samp * lLog Z ^ (2 / qCrit d) := by positivity
  calc (∑ P ∈ Pset, ‖dualExtOp (fun t => φ₀ t) h P‖ ^ qCrit d) ^ (1 / qCrit d)
      ≤ C_samp * lLog Z ^ (2 / qCrit d) *
          (eLpNorm h (ENNReal.ofReal (qCrit d))
            ((volume : Measure (Space d)).toSphere.prod volume)).toReal := hstep
    _ ≤ C_samp * lLog Z ^ (2 / qCrit d) *
          ((4 * Real.pi * C_b * B_sch) *
            (eLpNorm g (ENNReal.ofReal (qCrit d))
              ((volume : Measure (Space d)).toSphere.prod volume)).toReal) :=
        mul_le_mul_of_nonneg_left hh_toReal hcoeff_nn
    _ = K * (eLpNorm g (ENNReal.ofReal (qCrit d))
          ((volume : Measure (Space d)).toSphere.prod volume)).toReal := by
        dsimp only [K]
        ring

end

end ZeroLossLocalSmoothing.Proofs
