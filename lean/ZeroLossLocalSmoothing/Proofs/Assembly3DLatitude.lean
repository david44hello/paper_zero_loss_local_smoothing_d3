-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ZeroLossLocalSmoothing.Proofs.Wave2Interfaces
public import ZeroLossLocalSmoothing.Proofs.LocalIteration
public import ZeroLossLocalSmoothing.Proofs.Matching3D
public import ZeroLossLocalSmoothing.Proofs.WideContact3D
public import ZeroLossLocalSmoothing.Proofs.StationaryPhase
public import ZeroLossLocalSmoothing.Proofs.Assembly3DProp63L1
public import ZeroLossLocalSmoothing.Proofs.Assembly3DProp63IP
public import ZeroLossLocalSmoothing.Proofs.Assembly3DProp63Op
public import ZeroLossLocalSmoothing.Proofs.Assembly3DProp63Main
public import ZeroLossLocalSmoothing.Proofs.Assembly3DProp63Step
public import ZeroLossLocalSmoothing.Proofs.Assembly3DProp63Assemble
public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
public import Mathlib.MeasureTheory.Function.LpSeminorm.ChebyshevMarkov
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Section 6: Phase-Space Deletion and Multi-Scale `L^2` Assembly in Dimension Three

Proves `prop_2_4_master_dist_est_3d : MasterDistEst 3` from:
- `SingleScaleProp 3` (Lemma 2.3),
- `LocalIterRegimeI3DProp` (Proposition 3.3, Regime I),
- `AvgProjMult3D` (Lemma 5.4, via `WideContact3D.thm_1_7_ii_from_mult`),
- `Matching3D.thm_1_7_i_four_light_cone_matching_proved` (Theorem 1.7(i)).
-/

@[expose] public section

open Finset MeasureTheory Set Classical
open scoped ENNReal ContDiff RealInnerProductSpace FourierTransform

namespace ZeroLossLocalSmoothing.Proofs

noncomputable section

/-! ### 1. Exact 3D Exponents, Logarithmic Growth, and Iteration Scale Algebra -/

private lemma pCrit_three : pCrit 3 = 3 / 2 := by
  unfold pCrit
  norm_num

private lemma qCrit_three : qCrit 3 = 3 := by
  unfold qCrit
  norm_num

private lemma sDecay_three : sDecay 3 = 1 := by
  unfold sDecay
  norm_num

private lemma lam_ge_two_of_U {U lam : ℝ} (hU : 2 ≤ U)
    (hlam : (2 * U) ^ (1 / pCrit 3) ≤ lam) : 2 ≤ lam := by
  have hp : 1 / pCrit 3 = (2 : ℝ) / 3 := by rw [pCrit_three]; norm_num
  rw [hp] at hlam
  have h4 : (4 : ℝ) ≤ 2 * U := by linarith
  have h2_le_4 : (2 : ℝ) ≤ (4 : ℝ) ^ ((2 : ℝ) / 3) := by
    rw [← Real.rpow_le_rpow_iff (by norm_num : (0 : ℝ) ≤ 2)
      (Real.rpow_nonneg (by norm_num) _) (by norm_num : (0 : ℝ) < 3),
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4)]
    norm_num
  exact h2_le_4.trans ((Real.rpow_le_rpow (by norm_num) h4 (by norm_num)).trans hlam)

private lemma two_mul_U_le_V_rpow {U lam V : ℝ} (hU : 2 ≤ U)
    (hlam : (2 * U) ^ (1 / pCrit 3) ≤ lam) (hV : lam ≤ V) :
    2 * U ≤ V ^ ((3 : ℝ) / 2) := by
  have hp : 1 / pCrit 3 = (2 : ℝ) / 3 := by rw [pCrit_three]; norm_num
  rw [hp] at hlam
  have h2U_nonneg : 0 ≤ 2 * U := by linarith
  have hstep : ((2 * U) ^ ((2 : ℝ) / 3)) ^ ((3 : ℝ) / 2) ≤ V ^ ((3 : ℝ) / 2) :=
    Real.rpow_le_rpow (Real.rpow_nonneg h2U_nonneg _) (hlam.trans hV) (by norm_num)
  rwa [← Real.rpow_mul h2U_nonneg, (by norm_num : (2 : ℝ) / 3 * ((3 : ℝ) / 2) = 1),
    Real.rpow_one] at hstep

private lemma log_le_rpow_div {x α : ℝ} (hx : 0 < x) (hα : 0 < α) :
    Real.log x ≤ x ^ α / α := by
  have h1 : Real.log (x ^ α) ≤ x ^ α - 1 :=
    Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx α)
  rw [Real.log_rpow hx α] at h1
  rw [le_div_iff₀ hα, mul_comm]
  linarith

private lemma lLog_pos_of_nonneg {v : ℝ} (hv : 0 ≤ v) : 0 < lLog v := by
  unfold lLog
  have h1 : (1 : ℝ) < 2 + v := by linarith
  have hlog : 0 < Real.log (2 + v) := Real.log_pos h1
  linarith

private lemma lLog_mono_of_nonneg {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    lLog u ≤ lLog v := by
  unfold lLog
  have h2u : 0 < 2 + u := by linarith
  have hle : 2 + u ≤ 2 + v := by linarith
  linarith [Real.log_le_log h2u hle]

private lemma one_le_pow_of_one_le {x : ℝ} (hx : 1 ≤ x) (n : ℕ) : 1 ≤ x ^ n := by
  induction n with
  | zero => norm_num
  | succ m ih =>
    rw [pow_succ]
    nlinarith

private lemma lLog_pow_le_rpow (M : ℕ) (K η : ℝ) (hK : 0 ≤ K) (hη : 0 < η) :
    ∃ C_log : ℝ, 0 < C_log ∧ ∀ V : ℝ, 2 ≤ V → lLog (V ^ M) ^ K ≤ C_log * V ^ η := by
  let β : ℝ := η / (K + 1)
  have hK1 : 0 < K + 1 := by linarith
  have hβ : 0 < β := div_pos hη hK1
  let A : ℝ := 1 + ((M + 2 : ℕ) : ℝ) / β
  have hA_pos : 0 < A := by
    have hM_nonneg : (0 : ℝ) ≤ ((M + 2 : ℕ) : ℝ) := Nat.cast_nonneg (M + 2)
    have hdiv_nonneg : 0 ≤ ((M + 2 : ℕ) : ℝ) / β := div_nonneg hM_nonneg hβ.le
    linarith
  refine ⟨A ^ K, Real.rpow_pos_of_pos hA_pos K, ?_⟩
  intro V hV
  have hV_pos : 0 < V := by linarith
  have hV1 : 1 ≤ V := by linarith
  have hVM_pos : 0 < V ^ M := pow_pos hV_pos M
  have h1_le_VM : 1 ≤ V ^ M := one_le_pow_of_one_le hV1 M
  have hVM_le : V ^ M ≤ V ^ (M + 1) := by
    rw [pow_succ]
    nlinarith
  have h2_le_VM1 : 2 ≤ V ^ (M + 1) := by
    rw [pow_succ]
    nlinarith
  have h2VM_le : 2 + V ^ M ≤ V ^ (M + 2) := by
    have hstep1 : 2 + V ^ M ≤ 2 * V ^ (M + 1) := by linarith
    have hstep2 : 2 * V ^ (M + 1) ≤ V ^ (M + 2) := by
      have hVM1_pos : 0 < V ^ (M + 1) := pow_pos hV_pos (M + 1)
      calc
        2 * V ^ (M + 1) ≤ V * V ^ (M + 1) := mul_le_mul_of_nonneg_right hV hVM1_pos.le
        _ = V ^ (M + 2) := by rw [← pow_succ']
    exact hstep1.trans hstep2
  have hlog_le : Real.log (2 + V ^ M) ≤ ((M + 2 : ℕ) : ℝ) * (V ^ β / β) := by
    have h1 : Real.log (2 + V ^ M) ≤ Real.log (V ^ (M + 2)) :=
      Real.log_le_log (by linarith) h2VM_le
    rw [Real.log_pow V (M + 2)] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (log_le_rpow_div hV_pos hβ) (Nat.cast_nonneg _))
  have h1_le_Vβ : 1 ≤ V ^ β := by
    simpa using Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 1) hV1 hβ.le
  have hlLog_le : lLog (V ^ M) ≤ A * V ^ β := by
    have hrew : A * V ^ β = V ^ β + ((M + 2 : ℕ) : ℝ) * (V ^ β / β) := by
      dsimp [A]
      ring
    unfold lLog
    linarith
  have hlLog_nonneg : 0 ≤ lLog (V ^ M) := (lLog_pos_of_nonneg hVM_pos.le).le
  have hVβ_nonneg : 0 ≤ V ^ β := Real.rpow_nonneg hV_pos.le β
  calc
    lLog (V ^ M) ^ K ≤ (A * V ^ β) ^ K :=
      Real.rpow_le_rpow hlLog_nonneg hlLog_le hK
    _ = A ^ K * (V ^ β) ^ K := Real.mul_rpow hA_pos.le hVβ_nonneg
    _ = A ^ K * V ^ (β * K) := by rw [← Real.rpow_mul hV_pos.le]
    _ ≤ A ^ K * V ^ η := by
      have hβK_le : β * K ≤ η := by
        dsimp [β]
        rw [div_mul_eq_mul_div, div_le_iff₀ hK1]
        nlinarith
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hV1 hβK_le)
        (Real.rpow_pos_of_pos hA_pos K).le

private lemma bernoulli_three_halves (k : ℕ) :
    1 + (k : ℝ) / 2 ≤ ((3 : ℝ) / 2) ^ k := by
  induction k with
  | zero => norm_num
  | succ n ih =>
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    rw [pow_succ]
    push_cast
    nlinarith

private lemma exists_iter_step_count (δ : ℝ) (hδ0 : 0 < δ) :
    ∃ k : ℕ, 1 ≤ k ∧ (1 / 2 : ℝ) * (2 / 3 : ℝ) ^ k ≤ δ / 8 := by
  let k : ℕ := Nat.ceil (8 / δ) + 1
  refine ⟨k, Nat.succ_le_succ (Nat.zero_le _), ?_⟩
  have hk_ge : 8 / δ ≤ (k : ℝ) := by
    have h1 : 8 / δ ≤ (Nat.ceil (8 / δ) : ℝ) := Nat.le_ceil (8 / δ)
    dsimp [k]
    push_cast
    linarith
  have h4d_le : 4 / δ ≤ ((3 : ℝ) / 2) ^ k := by
    have hb := bernoulli_three_halves k
    have hhalf : 4 / δ ≤ (k : ℝ) / 2 := by
      have hrew : 8 / δ = 2 * (4 / δ) := by ring
      linarith
    linarith
  have hprod : ((2 : ℝ) / 3) ^ k * ((3 : ℝ) / 2) ^ k = 1 := by
    rw [← mul_pow]
    norm_num
  have hinv : ((2 : ℝ) / 3) ^ k ≤ δ / 4 := by
    have hmul : (4 / δ) * ((2 : ℝ) / 3) ^ k ≤ 1 := by
      have h23_nonneg : (0 : ℝ) ≤ ((2 : ℝ) / 3) ^ k := pow_nonneg (by norm_num) k
      calc
        (4 / δ) * ((2 : ℝ) / 3) ^ k ≤ ((3 : ℝ) / 2) ^ k * ((2 : ℝ) / 3) ^ k :=
          mul_le_mul_of_nonneg_right h4d_le h23_nonneg
        _ = 1 := by rw [mul_comm]; exact hprod
    have h4_pos : (0 : ℝ) < 4 / δ := div_pos (by norm_num) hδ0
    rw [← one_div_div 4 δ, le_div_iff₀ h4_pos, mul_comm]
    exact hmul
  linarith

/-- Exact exponent recurrence for `Z_sc j = V ^ (zExp B j)` in `LocalIterRegimeI3DProp`. -/
private def zExp (B : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => 2 + 2 * B * (1 + zExp B j)

private lemma iter_scales_eq_pow {k B : ℕ} {V : ℝ}
    {D_sc X_sc Z_sc : Fin (k + 1) → ℝ}
    (hZ0 : Z_sc 0 = 1)
    (hrec : ∀ i : Fin k,
      D_sc i.succ = (V * Z_sc i.castSucc) ^ B ∧
      X_sc i.succ = D_sc i.succ ^ 2 ∧
      Z_sc i.succ = V ^ 2 * D_sc i.succ ^ 2) :
    (∀ j : Fin (k + 1), Z_sc j = V ^ zExp B j.val) ∧
    (∀ i : Fin k,
      D_sc i.succ = V ^ (B * (1 + zExp B i.val)) ∧
      X_sc i.succ = V ^ (2 * B * (1 + zExp B i.val))) := by
  have hZ : ∀ (m : ℕ) (hm : m < k + 1), Z_sc ⟨m, hm⟩ = V ^ zExp B m := by
    intro m
    induction m with
    | zero =>
      intro hm
      have h0 : (⟨0, hm⟩ : Fin (k + 1)) = 0 := Fin.ext (by simp)
      rw [h0, hZ0]
      simp [zExp]
    | succ n ih =>
      intro hm
      let i : Fin k := ⟨n, Nat.lt_of_succ_lt_succ hm⟩
      have hisucc : i.succ = ⟨n + 1, hm⟩ := Fin.ext (by simp [i])
      have hicast : i.castSucc = ⟨n, Nat.lt_succ_of_lt i.isLt⟩ := Fin.ext (by simp [i])
      obtain ⟨hD, _, hZs⟩ := hrec i
      rw [← hisucc, hZs, hD, hicast, ih (Nat.lt_succ_of_lt i.isLt)]
      have hVz : V * V ^ zExp B n = V ^ (1 + zExp B n) := by
        calc
          V * V ^ zExp B n = V ^ 1 * V ^ zExp B n := by rw [pow_one]
          _ = V ^ (1 + zExp B n) := (pow_add V 1 (zExp B n)).symm
      rw [hVz, ← pow_mul, ← pow_mul, ← pow_add]
      congr 1
      dsimp [zExp]
      ring
  refine ⟨fun j => hZ j.val j.isLt, fun i => ?_⟩
  obtain ⟨hD, hX, _⟩ := hrec i
  have hicast : (i.castSucc : Fin (k + 1)).val = i.val := rfl
  have hDi : D_sc i.succ = V ^ (B * (1 + zExp B i.val)) := by
    rw [hD, hZ (i.castSucc).val (i.castSucc).isLt, hicast]
    have hVz : V * V ^ zExp B i.val = V ^ (1 + zExp B i.val) := by
      calc
        V * V ^ zExp B i.val = V ^ 1 * V ^ zExp B i.val := by rw [pow_one]
        _ = V ^ (1 + zExp B i.val) := (pow_add V 1 (zExp B i.val)).symm
    rw [hVz, ← pow_mul, mul_comm]
  refine ⟨hDi, ?_⟩
  rw [hX, hDi, ← pow_mul]
  congr 1
  ring

private lemma mStar_main_exponent_bound (V₀ : ℝ) (hV₀ : 2 ≤ V₀)
    {k : ℕ} {δ ε C_k : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hε : ε ≤ δ / 8)
    (hCk : 0 < C_k)
    (hk : (1 / 2 : ℝ) * (2 / 3 : ℝ) ^ k ≤ δ / 8) :
    ∃ C_m : ℝ, 0 < C_m ∧
      ∀ lam : ℝ, 2 ≤ lam →
        lam⁻¹ * ((max lam V₀) ^ ε * lLog (max lam V₀) ^ C_k *
          mStar 3 ((max lam V₀) ^ ((1 : ℝ) / 2)) k) ≤
          C_m * lam ^ (-pCrit 3 * (1 - δ)) := by
  obtain ⟨C_log, hC_log_pos, hC_log⟩ :=
    lLog_pow_le_rpow 1 C_k (δ / 8) hCk.le (by linarith)
  let C_m : ℝ := C_log * (1 + V₀ ^ ((3 : ℝ) / 2))
  have hCm_pos : 0 < C_m := mul_pos hC_log_pos (by positivity)
  refine ⟨C_m, hCm_pos, ?_⟩
  intro lam hlam2
  set V : ℝ := max lam V₀
  have hV2 : 2 ≤ V := le_trans hV₀ (le_max_right lam V₀)
  have hV1 : 1 ≤ V := by linarith
  have hV_pos : 0 < V := by linarith
  have hE_pos : 0 < V ^ ((1 : ℝ) / 2) := Real.rpow_pos_of_pos hV_pos _
  have hmStar : mStar 3 (V ^ ((1 : ℝ) / 2)) k ≤ V ^ (-(1 : ℝ) / 2 + δ / 8) := by
    rw [mStar_closed_form (le_rfl : 3 ≤ 3) hE_pos k, sDecay_three, qCrit_three,
      ← Real.rpow_mul hV_pos.le]
    refine Real.rpow_le_rpow_of_exponent_le hV1 ?_
    have hexp_eq : ((1 : ℝ) / 2) * (-1 * (1 - (2 / (3 : ℝ)) ^ k)) =
        -(1 : ℝ) / 2 + (1 / 2 : ℝ) * (2 / 3 : ℝ) ^ k := by ring
    linarith
  have hlLog : lLog V ^ C_k ≤ C_log * V ^ (δ / 8) := by
    simpa [pow_one] using hC_log V hV2
  have hVε : V ^ ε ≤ V ^ (δ / 8) := Real.rpow_le_rpow_of_exponent_le hV1 hε
  have hprodV : V ^ ε * lLog V ^ C_k * mStar 3 (V ^ ((1 : ℝ) / 2)) k ≤
      C_log * V ^ (-(1 : ℝ) / 2 + 3 * δ / 8) := by
    have hmStar_nonneg : 0 ≤ mStar 3 (V ^ ((1 : ℝ) / 2)) k := by
      rw [mStar_closed_form (le_rfl : 3 ≤ 3) hE_pos k]
      exact Real.rpow_nonneg hE_pos.le _
    have h12 : V ^ ε * lLog V ^ C_k ≤ C_log * (V ^ (δ / 8) * V ^ (δ / 8)) := by
      calc
        V ^ ε * lLog V ^ C_k ≤ V ^ (δ / 8) * (C_log * V ^ (δ / 8)) :=
          mul_le_mul hVε hlLog (Real.rpow_nonneg (lLog_pos_of_nonneg hV_pos.le).le _)
            (Real.rpow_nonneg hV_pos.le _)
        _ = C_log * (V ^ (δ / 8) * V ^ (δ / 8)) := by ring
    calc
      V ^ ε * lLog V ^ C_k * mStar 3 (V ^ ((1 : ℝ) / 2)) k
        ≤ (C_log * (V ^ (δ / 8) * V ^ (δ / 8))) * V ^ (-(1 : ℝ) / 2 + δ / 8) :=
          mul_le_mul h12 hmStar hmStar_nonneg
            (mul_nonneg hC_log_pos.le (mul_nonneg (Real.rpow_nonneg hV_pos.le _)
              (Real.rpow_nonneg hV_pos.le _)))
      _ = C_log * (V ^ (δ / 8) * V ^ (δ / 8) * V ^ (-(1 : ℝ) / 2 + δ / 8)) := by ring
      _ = C_log * V ^ (-(1 : ℝ) / 2 + 3 * δ / 8) := by
          rw [← Real.rpow_add hV_pos, ← Real.rpow_add hV_pos]
          congr 2
          ring
  refine (mul_le_mul_of_nonneg_left hprodV (by positivity : 0 ≤ lam⁻¹)).trans ?_
  rw [pCrit_three]
  by_cases hcase : V₀ ≤ lam
  · have hV_eq : V = lam := max_eq_left hcase
    rw [hV_eq]
    have hlam_pos : 0 < lam := by linarith
    calc
      lam⁻¹ * (C_log * lam ^ (-(1 : ℝ) / 2 + 3 * δ / 8))
        = C_log * (lam ^ (-1 : ℝ) * lam ^ (-(1 : ℝ) / 2 + 3 * δ / 8)) := by
          rw [Real.rpow_neg_one]
          ring
      _ = C_log * lam ^ (-(3 : ℝ) / 2 + 3 * δ / 8) := by
          rw [← Real.rpow_add hlam_pos]
          congr 2
          ring
      _ ≤ C_m * lam ^ (-((3 : ℝ) / 2) * (1 - δ)) := by
          have hC_le : C_log ≤ C_m := by
            dsimp [C_m]
            have h0 : 0 ≤ V₀ ^ ((3 : ℝ) / 2) := Real.rpow_nonneg (by linarith) _
            nlinarith
          have hrpow : lam ^ (-(3 : ℝ) / 2 + 3 * δ / 8) ≤ lam ^ (-((3 : ℝ) / 2) * (1 - δ)) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ lam) (by linarith)
          exact mul_le_mul hC_le hrpow (Real.rpow_nonneg (by linarith) _)
            (hC_log_pos.le.trans hC_le)
  · push Not at hcase
    have hV_eq : V = V₀ := max_eq_right hcase.le
    rw [hV_eq]
    have hlam_inv_le1 : lam⁻¹ ≤ 1 := by
      rw [← Real.rpow_neg_one]
      exact (Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ lam)
        (by norm_num : (-1 : ℝ) ≤ 0)).trans (by simp)
    have hV0_le1 : V₀ ^ (-(1 : ℝ) / 2 + 3 * δ / 8) ≤ 1 :=
      (Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ V₀)
        (by linarith : -(1 : ℝ) / 2 + 3 * δ / 8 ≤ 0)).trans (by simp)
    have h1_le_V0lam : 1 ≤ V₀ ^ ((3 : ℝ) / 2) * lam ^ (-((3 : ℝ) / 2) * (1 - δ)) := by
      have hpos_exp : 0 ≤ ((3 : ℝ) / 2) * (1 - δ) := by nlinarith
      have hlam_le_V0 : lam ^ (((3 : ℝ) / 2) * (1 - δ)) ≤ V₀ ^ ((3 : ℝ) / 2) :=
        (Real.rpow_le_rpow (by linarith) hcase.le hpos_exp).trans
          (Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ V₀) (by nlinarith))
      have hcancel : lam ^ (((3 : ℝ) / 2) * (1 - δ)) *
          lam ^ (-((3 : ℝ) / 2) * (1 - δ)) = 1 := by
        rw [← Real.rpow_add (by linarith : 0 < lam),
          (by ring : ((3 : ℝ) / 2) * (1 - δ) + -((3 : ℝ) / 2) * (1 - δ) = 0),
          Real.rpow_zero]
      conv_lhs => rw [← hcancel]
      exact mul_le_mul_of_nonneg_right hlam_le_V0 (Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ lam) _)
    have hprod_le1 : lam⁻¹ * V₀ ^ (-(1 : ℝ) / 2 + 3 * δ / 8) ≤ 1 := by
      calc
        lam⁻¹ * V₀ ^ (-(1 : ℝ) / 2 + 3 * δ / 8) ≤ 1 * 1 :=
          mul_le_mul hlam_inv_le1 hV0_le1 (Real.rpow_nonneg (by linarith) _) zero_le_one
        _ = 1 := mul_one 1
    have hstep : lam⁻¹ * V₀ ^ (-(1 : ℝ) / 2 + 3 * δ / 8) ≤
        (1 + V₀ ^ ((3 : ℝ) / 2)) * lam ^ (-((3 : ℝ) / 2) * (1 - δ)) := by
      have hnonneg : 0 ≤ lam ^ (-((3 : ℝ) / 2) * (1 - δ)) := Real.rpow_nonneg (by linarith) _
      linarith [hprod_le1.trans h1_le_V0lam]
    calc
      lam⁻¹ * (C_log * V₀ ^ (-(1 : ℝ) / 2 + 3 * δ / 8))
        = C_log * (lam⁻¹ * V₀ ^ (-(1 : ℝ) / 2 + 3 * δ / 8)) := by ring
      _ ≤ C_log * ((1 + V₀ ^ ((3 : ℝ) / 2)) * lam ^ (-((3 : ℝ) / 2) * (1 - δ))) :=
          mul_le_mul_of_nonneg_left hstep hC_log_pos.le
      _ = C_m * lam ^ (-((3 : ℝ) / 2) * (1 - δ)) := by dsimp [C_m]; ring

private lemma step_L2_exponent_bound (V₀ : ℝ) (hV₀ : 2 ≤ V₀)
    {δ ε C_k : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hε : ε ≤ δ / 8)
    (hCk : 0 < C_k) :
    ∃ C_s : ℝ, 0 < C_s ∧
      ∀ lam : ℝ, 2 ≤ lam →
        lam ^ (-2 : ℝ) * ((max lam V₀) ^ ε * lLog (max lam V₀) ^ C_k *
          (max lam V₀) ^ ((1 : ℝ) / 2)) ≤
          C_s * lam ^ (-pCrit 3 * (1 - δ)) := by
  obtain ⟨C_log, hC_log_pos, hC_log⟩ :=
    lLog_pow_le_rpow 1 C_k (δ / 8) hCk.le (by linarith)
  let C_s : ℝ := C_log * (1 + V₀ ^ ((3 : ℝ) / 2))
  refine ⟨C_s, mul_pos hC_log_pos (by positivity), ?_⟩
  intro lam hlam2
  set V : ℝ := max lam V₀
  have hV2 : 2 ≤ V := le_trans hV₀ (le_max_right lam V₀)
  have hV1 : 1 ≤ V := by linarith
  have hV_pos : 0 < V := by linarith
  have hlLog : lLog V ^ C_k ≤ C_log * V ^ (δ / 8) := by
    simpa [pow_one] using hC_log V hV2
  have hVε : V ^ ε ≤ V ^ (δ / 8) := Real.rpow_le_rpow_of_exponent_le hV1 hε
  have hprodV : V ^ ε * lLog V ^ C_k * V ^ ((1 : ℝ) / 2) ≤
      C_log * V ^ ((1 : ℝ) / 2 + δ / 4) := by
    have h12 : V ^ ε * lLog V ^ C_k ≤ C_log * (V ^ (δ / 8) * V ^ (δ / 8)) := by
      calc
        V ^ ε * lLog V ^ C_k ≤ V ^ (δ / 8) * (C_log * V ^ (δ / 8)) :=
          mul_le_mul hVε hlLog (Real.rpow_nonneg (lLog_pos_of_nonneg hV_pos.le).le _)
            (Real.rpow_nonneg hV_pos.le _)
        _ = C_log * (V ^ (δ / 8) * V ^ (δ / 8)) := by ring
    calc
      V ^ ε * lLog V ^ C_k * V ^ ((1 : ℝ) / 2)
        ≤ (C_log * (V ^ (δ / 8) * V ^ (δ / 8))) * V ^ ((1 : ℝ) / 2) :=
          mul_le_mul_of_nonneg_right h12 (Real.rpow_nonneg hV_pos.le _)
      _ = C_log * (V ^ (δ / 8) * V ^ (δ / 8) * V ^ ((1 : ℝ) / 2)) := by ring
      _ = C_log * V ^ ((1 : ℝ) / 2 + δ / 4) := by
          rw [← Real.rpow_add hV_pos, ← Real.rpow_add hV_pos]
          congr 2
          ring
  refine (mul_le_mul_of_nonneg_left hprodV (Real.rpow_nonneg (by linarith) _)).trans ?_
  rw [pCrit_three]
  by_cases hcase : V₀ ≤ lam
  · have hV_eq : V = lam := max_eq_left hcase
    rw [hV_eq]
    have hlam_pos : 0 < lam := by linarith
    calc
      lam ^ (-2 : ℝ) * (C_log * lam ^ ((1 : ℝ) / 2 + δ / 4))
        = C_log * (lam ^ (-2 : ℝ) * lam ^ ((1 : ℝ) / 2 + δ / 4)) := by ring
      _ = C_log * lam ^ (-(3 : ℝ) / 2 + δ / 4) := by
          rw [← Real.rpow_add hlam_pos]
          congr 2
          ring
      _ ≤ C_s * lam ^ (-((3 : ℝ) / 2) * (1 - δ)) := by
          have hC_le : C_log ≤ C_s := by
            dsimp [C_s]
            have h0 : 0 ≤ V₀ ^ ((3 : ℝ) / 2) := Real.rpow_nonneg (by linarith) _
            nlinarith
          have hrpow : lam ^ (-(3 : ℝ) / 2 + δ / 4) ≤ lam ^ (-((3 : ℝ) / 2) * (1 - δ)) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ lam) (by linarith)
          exact mul_le_mul hC_le hrpow (Real.rpow_nonneg (by linarith) _)
            (hC_log_pos.le.trans hC_le)
  · push Not at hcase
    have hV_eq : V = V₀ := max_eq_right hcase.le
    rw [hV_eq]
    have hlam_rpow : lam ^ (-2 : ℝ) ≤ lam ^ (-((3 : ℝ) / 2) * (1 - δ)) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ lam) (by nlinarith)
    have hV0_rpow : V₀ ^ ((1 : ℝ) / 2 + δ / 4) ≤ V₀ ^ ((3 : ℝ) / 2) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ V₀) (by linarith)
    have hprod_le : lam ^ (-2 : ℝ) * V₀ ^ ((1 : ℝ) / 2 + δ / 4) ≤
        (1 + V₀ ^ ((3 : ℝ) / 2)) * lam ^ (-((3 : ℝ) / 2) * (1 - δ)) := by
      have h1 : lam ^ (-2 : ℝ) * V₀ ^ ((1 : ℝ) / 2 + δ / 4) ≤
          lam ^ (-((3 : ℝ) / 2) * (1 - δ)) * V₀ ^ ((3 : ℝ) / 2) :=
        mul_le_mul hlam_rpow hV0_rpow (Real.rpow_nonneg (by linarith) _)
          (Real.rpow_nonneg (by linarith) _)
      have h2 : 0 ≤ lam ^ (-((3 : ℝ) / 2) * (1 - δ)) := Real.rpow_nonneg (by linarith) _
      nlinarith
    calc
      lam ^ (-2 : ℝ) * (C_log * V₀ ^ ((1 : ℝ) / 2 + δ / 4))
        = C_log * (lam ^ (-2 : ℝ) * V₀ ^ ((1 : ℝ) / 2 + δ / 4)) := by ring
      _ ≤ C_log * ((1 + V₀ ^ ((3 : ℝ) / 2)) * lam ^ (-((3 : ℝ) / 2) * (1 - δ))) :=
          mul_le_mul_of_nonneg_left hprod_le hC_log_pos.le
      _ = C_s * lam ^ (-((3 : ℝ) / 2) * (1 - δ)) := by dsimp [C_s]; ring

/-! ### 2. Level-Set Subadditivity, Chebyshev-Markov, and Low-Scale Single-Scale Estimate -/

private lemma level_set_add_le (f g : Space 3 → ℂ) {t₁ t₂ : ℝ} :
    volume {x : Space 3 | t₁ + t₂ ≤ ‖f x + g x‖} ≤
      volume {x : Space 3 | t₁ ≤ ‖f x‖} + volume {x : Space 3 | t₂ ≤ ‖g x‖} := by
  refine (measure_mono ?_).trans (measure_union_le _ _)
  intro x hx
  simp only [mem_ofPred_eq, mem_union] at hx ⊢
  by_contra hnot
  push Not at hnot
  have hnorm := norm_add_le (f x) (g x)
  linarith

private lemma level_set_finset_sum_le {ι : Type*} (I : Finset ι)
    (f : ι → Space 3 → ℂ) {t : ℝ} (hI : 0 < I.card) :
    volume {x : Space 3 | t ≤ ‖∑ i ∈ I, f i x‖} ≤
      ∑ i ∈ I, volume {x : Space 3 | t / (I.card : ℝ) ≤ ‖f i x‖} := by
  refine (measure_mono ?_).trans (measure_biUnion_finset_le I _)
  intro x hx
  simp only [mem_ofPred_eq] at hx
  by_contra hnot
  have hlt : ∀ i ∈ I, ‖f i x‖ < t / (I.card : ℝ) := fun i hi =>
    lt_of_not_ge fun hge => hnot (mem_iUnion₂.2 ⟨i, hi, hge⟩)
  have hI_pos : (0 : ℝ) < (I.card : ℝ) := Nat.cast_pos.2 hI
  have hsum_lt : ∑ i ∈ I, ‖f i x‖ < ∑ _i ∈ I, (t / (I.card : ℝ)) :=
    Finset.sum_lt_sum_of_nonempty (Finset.card_pos.1 hI) hlt
  have hconst : ∑ _i ∈ I, (t / (I.card : ℝ)) = t := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ t hI_pos.ne']
  have hnorm : ‖∑ i ∈ I, f i x‖ ≤ ∑ i ∈ I, ‖f i x‖ := norm_sum_le I (fun i => f i x)
  linarith

private lemma markov_eLpNorm_le (f : Space 3 → ℂ) {p t B : ℝ}
    (hp : 0 < p) (ht : 0 < t) (hB : 0 ≤ B)
    (hbound : eLpNorm f (ENNReal.ofReal p) volume ≤ ENNReal.ofReal B) :
    volume {x : Space 3 | t ≤ ‖f x‖} ≤ ENNReal.ofReal (t ^ (-p) * B ^ p) := by
  let q : ℝ≥0∞ := ENNReal.ofReal p
  have hq0 : q ≠ 0 := (ENNReal.ofReal_pos.2 hp).ne'
  have hqtop : q ≠ ⊤ := ENNReal.ofReal_ne_top
  have hq_toReal : q.toReal = p := ENNReal.toReal_ofReal hp.le
  let ε : ℝ≥0∞ := ENNReal.ofReal t
  have hε0 : ε ≠ 0 := (ENNReal.ofReal_pos.2 ht).ne'
  have hεtop : ε ≠ ⊤ := ENNReal.ofReal_ne_top
  have hsub : {x : Space 3 | t ≤ ‖f x‖} ⊆ {x : Space 3 | ε ≤ ‖f x‖ₑ} := by
    intro x hx
    simp only [mem_ofPred_eq] at hx ⊢
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal hx
  have hcheb : volume {x : Space 3 | ε ≤ ‖f x‖ₑ} ≤
      ε⁻¹ ^ q.toReal * eLpNorm f q volume ^ q.toReal :=
    meas_ge_le_mul_pow_eLpNorm_eNorm volume hq0 hqtop hε0 (fun h => (hεtop h).elim)
  have h1 : ε⁻¹ ^ q.toReal = ENNReal.ofReal (t ^ (-p)) := by
    rw [hq_toReal]
    dsimp [ε]
    rw [← ENNReal.ofReal_inv_of_pos ht, ENNReal.ofReal_rpow_of_pos (inv_pos.2 ht),
      Real.inv_rpow ht.le, ← Real.rpow_neg ht.le]
  have h2 : eLpNorm f q volume ^ q.toReal ≤ ENNReal.ofReal (B ^ p) := by
    rw [hq_toReal]
    calc
      eLpNorm f q volume ^ p ≤ (ENNReal.ofReal B) ^ p := ENNReal.rpow_le_rpow hbound hp.le
      _ = ENNReal.ofReal (B ^ p) := ENNReal.ofReal_rpow_of_nonneg hB hp.le
  calc
    volume {x : Space 3 | t ≤ ‖f x‖} ≤ volume {x : Space 3 | ε ≤ ‖f x‖ₑ} := measure_mono hsub
    _ ≤ ε⁻¹ ^ q.toReal * eLpNorm f q volume ^ q.toReal := hcheb
    _ ≤ ENNReal.ofReal (t ^ (-p)) * ENNReal.ofReal (B ^ p) := by
      rw [h1]
      gcongr
    _ = ENNReal.ofReal (t ^ (-p) * B ^ p) :=
      (ENNReal.ofReal_mul (Real.rpow_nonneg ht.le (-p))).symm

/-- Low-scale level-set estimate (Section 6.4) proved completely from `SingleScaleProp 3`
by Minkowski across the `O(log V)` dyadic scales `2^m ≤ V^M` and `L^{3/2}` Chebyshev. -/
private lemma low_scales_level_set_bound
    (hSS : SingleScaleProp 3)
    (χ : ℝ → ℂ)
    (hχ_smooth : ContDiff ℝ (∞ : WithTop ℕ∞) χ)
    (hχ_supp : HasCompactSupport χ)
    (hχ_pos : tsupport χ ⊆ Ioi (0 : ℝ))
    (M : ℕ) (V₀ : ℝ) (hV₀ : 2 ≤ V₀)
    (δ : ℝ) (hδ0 : 0 < δ) (_hδ1 : δ < 1) :
    ∃ C_low : ℝ, 0 < C_low ∧
      ∀ (scales_low : Finset ℕ) (S : ℕ → Finset (Param 3)) (a : Param 3 → ℂ) (lam : ℝ),
        2 ≤ lam →
        (∀ m ∈ scales_low, (2 : ℝ) ^ m ≤ (max lam V₀) ^ M) →
        (∀ m ∈ scales_low,
          IsParamSeparated 1 (S m) ∧
          (∀ P ∈ S m, (2 : ℝ) ^ m ≤ P.2 ∧ P.2 < 2 * (2 : ℝ) ^ m)) →
        (∀ m ∈ scales_low, ∀ P ∈ S m, ‖a P‖ ≤ 1) →
        volume {x : Space 3 | lam / 2 ≤ ‖∑ m ∈ scales_low, ∑ P ∈ S m, a P * halfWaveAtom χ P x‖} ≤
          ENNReal.ofReal (C_low * lam ^ (-pCrit 3 * (1 - δ)) *
            ∑ m ∈ scales_low, ((2 : ℝ) ^ m) ^ 2 * ((S m).card : ℝ)) := by
  obtain ⟨C_SS, hC_SS_pos, hC_SS⟩ := hSS χ hχ_smooth hχ_supp hχ_pos
  obtain ⟨C_log, hC_log_pos, hC_log⟩ :=
    lLog_pow_le_rpow M ((5 : ℝ) / 2) (δ / 2) (by norm_num) (by linarith)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let K₀ : ℝ := (1 / Real.log 2 + 1) * C_SS
  have hK₀_pos : 0 < K₀ := mul_pos (by positivity) hC_SS_pos
  let C_base : ℝ := (2 : ℝ) ^ ((3 : ℝ) / 2) * K₀ ^ ((3 : ℝ) / 2) * C_log
  have hC_base_pos : 0 < C_base :=
    mul_pos (mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.rpow_pos_of_pos hK₀_pos _))
      hC_log_pos
  let C_low : ℝ := C_base * (1 + V₀ ^ ((3 : ℝ) / 2))
  refine ⟨C_low, mul_pos hC_base_pos (by positivity), ?_⟩
  intro scales_low S a lam hlam2 hm_upper hS_low ha_low
  set V : ℝ := max lam V₀
  have hV2 : 2 ≤ V := le_trans hV₀ (le_max_right lam V₀)
  have hV1 : 1 ≤ V := by linarith
  have h1_le_VM : 1 ≤ V ^ M := one_le_pow_of_one_le hV1 M
  let W : ℕ → ℝ := fun m => ((2 : ℝ) ^ m) ^ 2 * ((S m).card : ℝ)
  let W_tot : ℝ := ∑ m ∈ scales_low, W m
  have hW_nonneg : ∀ m : ℕ, 0 ≤ W m := fun m => by
    dsimp [W]
    positivity
  have hW_tot_nonneg : 0 ≤ W_tot := Finset.sum_nonneg (fun m _ => hW_nonneg m)
  let f_m : ℕ → Space 3 → ℂ := fun m x => ∑ P ∈ S m, a P * halfWaveAtom χ P x
  have hfm_bound : ∀ m ∈ scales_low,
      eLpNorm (f_m m) (ENNReal.ofReal (pCrit 3)) volume ≤
        ENNReal.ofReal (C_SS * lLog (V ^ M) ^ ((2 : ℝ) / 3) * W_tot ^ ((2 : ℝ) / 3)) := by
    intro m hm
    have hm_le : (2 : ℝ) ^ m ≤ V ^ M := hm_upper m hm
    obtain ⟨hsep_m, hrad_m⟩ := hS_low m hm
    have h1_le_2m : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow_of_one_le (by norm_num) m
    have hss_m := hC_SS ((2 : ℝ) ^ m) (S m) a h1_le_2m hsep_m hrad_m
    refine hss_m.trans (ENNReal.ofReal_le_ofReal ?_)
    have hq3 : 2 / qCrit 3 = (2 : ℝ) / 3 := by rw [qCrit_three]
    have hp_inv : 1 / pCrit 3 = (2 : ℝ) / 3 := by rw [pCrit_three]; norm_num
    have hp_exp : (((3 : ℕ) : ℝ) - 1) / pCrit 3 = 2 * ((2 : ℝ) / 3) := by rw [pCrit_three]; norm_num
    rw [hq3, hp_inv, hp_exp]
    have hlLog_m : lLog ((2 : ℝ) ^ m) ^ ((2 : ℝ) / 3) ≤ lLog (V ^ M) ^ ((2 : ℝ) / 3) :=
      Real.rpow_le_rpow (lLog_pos_of_nonneg (by positivity)).le
        (lLog_mono_of_nonneg (by positivity) hm_le) (by norm_num)
    have ha_sum : ∑ P ∈ S m, ‖a P‖ ^ pCrit 3 ≤ ((S m).card : ℝ) := by
      calc
        ∑ P ∈ S m, ‖a P‖ ^ pCrit 3 ≤ ∑ _P ∈ S m, (1 : ℝ) := by
          refine Finset.sum_le_sum fun P hP => ?_
          have haP : ‖a P‖ ≤ 1 := ha_low m hm P hP
          have hp_nonneg : 0 ≤ pCrit 3 := by rw [pCrit_three]; norm_num
          simpa using Real.rpow_le_rpow (norm_nonneg (a P)) haP hp_nonneg
        _ = ((S m).card : ℝ) := by simp
    have ha_sum_nonneg : 0 ≤ ∑ P ∈ S m, ‖a P‖ ^ pCrit 3 :=
      Finset.sum_nonneg fun P _ => Real.rpow_nonneg (norm_nonneg (a P)) _
    have hW_m_le : ((2 : ℝ) ^ m) ^ (2 * ((2 : ℝ) / 3)) *
        (∑ P ∈ S m, ‖a P‖ ^ pCrit 3) ^ ((2 : ℝ) / 3) ≤ W_tot ^ ((2 : ℝ) / 3) := by
      have h2m_sq : ((2 : ℝ) ^ m) ^ (2 * ((2 : ℝ) / 3)) =
          (((2 : ℝ) ^ m) ^ 2) ^ ((2 : ℝ) / 3) := by
        rw [Real.rpow_mul (by positivity), Real.rpow_two]
      rw [h2m_sq, ← Real.mul_rpow (by positivity) ha_sum_nonneg]
      refine Real.rpow_le_rpow (mul_nonneg (by positivity) ha_sum_nonneg) ?_ (by norm_num)
      have h1 : ((2 : ℝ) ^ m) ^ 2 * ∑ P ∈ S m, ‖a P‖ ^ pCrit 3 ≤ W m :=
        mul_le_mul_of_nonneg_left ha_sum (by positivity)
      have h2 : W m ≤ W_tot := Finset.single_le_sum (fun n _ => hW_nonneg n) hm
      exact h1.trans h2
    have hprod_nonneg : 0 ≤ ((2 : ℝ) ^ m) ^ (2 * ((2 : ℝ) / 3)) *
        (∑ P ∈ S m, ‖a P‖ ^ pCrit 3) ^ ((2 : ℝ) / 3) :=
      mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg ha_sum_nonneg _)
    calc
      C_SS * lLog ((2 : ℝ) ^ m) ^ ((2 : ℝ) / 3) * ((2 : ℝ) ^ m) ^ (2 * ((2 : ℝ) / 3)) *
          (∑ P ∈ S m, ‖a P‖ ^ pCrit 3) ^ ((2 : ℝ) / 3)
        = C_SS * (lLog ((2 : ℝ) ^ m) ^ ((2 : ℝ) / 3) *
            (((2 : ℝ) ^ m) ^ (2 * ((2 : ℝ) / 3)) *
              (∑ P ∈ S m, ‖a P‖ ^ pCrit 3) ^ ((2 : ℝ) / 3))) := by ring
      _ ≤ C_SS * (lLog (V ^ M) ^ ((2 : ℝ) / 3) * W_tot ^ ((2 : ℝ) / 3)) := by
        refine mul_le_mul_of_nonneg_left ?_ hC_SS_pos.le
        exact mul_le_mul hlLog_m hW_m_le hprod_nonneg
          (Real.rpow_nonneg (lLog_pos_of_nonneg (by positivity)).le _)
      _ = C_SS * lLog (V ^ M) ^ ((2 : ℝ) / 3) * W_tot ^ ((2 : ℝ) / 3) := by ring
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (pCrit 3) := by
    rw [← ENNReal.ofReal_one, pCrit_three]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  have hsum_fn : (fun x : Space 3 => ∑ m ∈ scales_low, f_m m x) = ∑ m ∈ scales_low, f_m m := by
    ext x
    simp only [Finset.sum_apply]
  let U_m : ℝ := C_SS * lLog (V ^ M) ^ ((2 : ℝ) / 3) * W_tot ^ ((2 : ℝ) / 3)
  have hUm_nonneg : 0 ≤ U_m := by
    dsimp [U_m]
    exact mul_nonneg (mul_nonneg hC_SS_pos.le
      (Real.rpow_nonneg (lLog_pos_of_nonneg (by positivity)).le _))
      (Real.rpow_nonneg hW_tot_nonneg _)
  have hsum_eLp :
      eLpNorm (fun x : Space 3 => ∑ m ∈ scales_low, f_m m x)
        (ENNReal.ofReal (pCrit 3)) volume ≤
      ENNReal.ofReal ((scales_low.card : ℝ) * U_m) := by
    rw [hsum_fn]
    calc
      eLpNorm (∑ m ∈ scales_low, f_m m) (ENNReal.ofReal (pCrit 3)) volume
        ≤ ∑ m ∈ scales_low, eLpNorm (f_m m) (ENNReal.ofReal (pCrit 3)) volume :=
          eLpNorm_sum_le hp1
      _ ≤ ∑ _m ∈ scales_low, ENNReal.ofReal U_m :=
          Finset.sum_le_sum fun m hm => hfm_bound m hm
      _ = ENNReal.ofReal ((scales_low.card : ℝ) * U_m) := by
          rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  have hcard_le : (scales_low.card : ℝ) ≤ (1 / Real.log 2 + 1) * lLog (V ^ M) := by
    let K_nat : ℕ := Nat.floor (Real.log (V ^ M) / Real.log 2) + 1
    have hsub : scales_low ⊆ Finset.range K_nat := by
      intro m hm
      have hm_le : (2 : ℝ) ^ m ≤ V ^ M := hm_upper m hm
      have hlog_m : Real.log ((2 : ℝ) ^ m) ≤ Real.log (V ^ M) :=
        Real.log_le_log (by positivity) hm_le
      rw [Real.log_pow 2 m] at hlog_m
      have hm_div : (m : ℝ) ≤ Real.log (V ^ M) / Real.log 2 :=
        (le_div_iff₀ hlog2_pos).2 hlog_m
      have hlt_floor : Real.log (V ^ M) / Real.log 2 <
          (Nat.floor (Real.log (V ^ M) / Real.log 2) : ℝ) + 1 :=
        Nat.lt_floor_add_one _
      have hm_lt : (m : ℝ) < (K_nat : ℝ) := by
        dsimp [K_nat]
        push_cast
        linarith
      exact Finset.mem_range.2 (Nat.cast_lt.1 hm_lt)
    have hcard_nat : scales_low.card ≤ K_nat := by
      simpa using Finset.card_le_card hsub
    have hK_real : (scales_low.card : ℝ) ≤ (K_nat : ℝ) := Nat.cast_le.2 hcard_nat
    have hlogVM_nonneg : 0 ≤ Real.log (V ^ M) := Real.log_nonneg h1_le_VM
    have hfloor_le : (Nat.floor (Real.log (V ^ M) / Real.log 2) : ℝ) ≤
        Real.log (V ^ M) / Real.log 2 :=
      Nat.floor_le (div_nonneg hlogVM_nonneg hlog2_pos.le)
    have hlog_le_lLog : Real.log (V ^ M) ≤ lLog (V ^ M) := by
      unfold lLog
      have h1 : Real.log (V ^ M) ≤ Real.log (2 + V ^ M) :=
        Real.log_le_log (by linarith) (by linarith)
      linarith
    have h1_le_lLog : 1 ≤ lLog (V ^ M) := by
      unfold lLog
      have h0 : 0 ≤ Real.log (2 + V ^ M) := Real.log_nonneg (by linarith)
      linarith
    have hdiv_le : Real.log (V ^ M) / Real.log 2 ≤ lLog (V ^ M) / Real.log 2 :=
      div_le_div_of_nonneg_right hlog_le_lLog hlog2_pos.le
    have hK_eq : (K_nat : ℝ) = (Nat.floor (Real.log (V ^ M) / Real.log 2) : ℝ) + 1 := by
      dsimp [K_nat]
      push_cast
      ring
    have hrew : (1 / Real.log 2 + 1) * lLog (V ^ M) =
        lLog (V ^ M) / Real.log 2 + lLog (V ^ M) := by ring
    linarith
  let B_lp : ℝ := K₀ * lLog (V ^ M) ^ ((5 : ℝ) / 3) * W_tot ^ ((2 : ℝ) / 3)
  have hlLog_pos : 0 < lLog (V ^ M) := lLog_pos_of_nonneg (by linarith)
  have hB_lp_nonneg : 0 ≤ B_lp := by
    dsimp [B_lp]
    exact mul_nonneg (mul_nonneg hK₀_pos.le (Real.rpow_nonneg hlLog_pos.le _))
      (Real.rpow_nonneg hW_tot_nonneg _)
  have hcard_Um_le : (scales_low.card : ℝ) * U_m ≤ B_lp := by
    have hpow53 : lLog (V ^ M) * lLog (V ^ M) ^ ((2 : ℝ) / 3) =
        lLog (V ^ M) ^ ((5 : ℝ) / 3) := by
      calc
        lLog (V ^ M) * lLog (V ^ M) ^ ((2 : ℝ) / 3)
          = lLog (V ^ M) ^ (1 : ℝ) * lLog (V ^ M) ^ ((2 : ℝ) / 3) := by rw [Real.rpow_one]
        _ = lLog (V ^ M) ^ ((1 : ℝ) + (2 : ℝ) / 3) := (Real.rpow_add hlLog_pos _ _).symm
        _ = lLog (V ^ M) ^ ((5 : ℝ) / 3) := by norm_num
    calc
      (scales_low.card : ℝ) * U_m
        ≤ ((1 / Real.log 2 + 1) * lLog (V ^ M)) * U_m :=
          mul_le_mul_of_nonneg_right hcard_le hUm_nonneg
      _ = K₀ * (lLog (V ^ M) * lLog (V ^ M) ^ ((2 : ℝ) / 3)) * W_tot ^ ((2 : ℝ) / 3) := by
          dsimp [U_m, K₀]
          ring
      _ = B_lp := by
          dsimp [B_lp]
          rw [hpow53]
  have heLp_final :
      eLpNorm (fun x : Space 3 => ∑ m ∈ scales_low, f_m m x)
        (ENNReal.ofReal (pCrit 3)) volume ≤ ENNReal.ofReal B_lp :=
    hsum_eLp.trans (ENNReal.ofReal_le_ofReal hcard_Um_le)
  have hp_pos : 0 < pCrit 3 := by rw [pCrit_three]; norm_num
  have hlam_half_pos : 0 < lam / 2 := by linarith
  have hmarkov := markov_eLpNorm_le
    (fun x : Space 3 => ∑ m ∈ scales_low, f_m m x) hp_pos hlam_half_pos hB_lp_nonneg heLp_final
  refine hmarkov.trans (ENNReal.ofReal_le_ofReal ?_)
  have hBp_eq : B_lp ^ pCrit 3 = K₀ ^ ((3 : ℝ) / 2) * lLog (V ^ M) ^ ((5 : ℝ) / 2) * W_tot := by
    rw [pCrit_three]
    dsimp [B_lp]
    have h1_nonneg : 0 ≤ K₀ * lLog (V ^ M) ^ ((5 : ℝ) / 3) :=
      mul_nonneg hK₀_pos.le (Real.rpow_nonneg hlLog_pos.le _)
    rw [Real.mul_rpow h1_nonneg (Real.rpow_nonneg hW_tot_nonneg _),
      Real.mul_rpow hK₀_pos.le (Real.rpow_nonneg hlLog_pos.le _),
      ← Real.rpow_mul hlLog_pos.le,
      ← Real.rpow_mul hW_tot_nonneg,
      (by norm_num : (5 : ℝ) / 3 * (3 / 2) = 5 / 2),
      (by norm_num : (2 : ℝ) / 3 * (3 / 2) = 1),
      Real.rpow_one]
  have hlam_half_pow : (lam / 2) ^ (-pCrit 3) =
      (2 : ℝ) ^ ((3 : ℝ) / 2) * lam ^ (-(3 : ℝ) / 2) := by
    rw [pCrit_three, (by norm_num : -((3 : ℝ) / 2) = -(3 : ℝ) / 2),
      div_eq_mul_inv, Real.mul_rpow (by linarith) (by norm_num),
      Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2),
      ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
      (by norm_num : -(-(3 : ℝ) / 2) = (3 : ℝ) / 2), mul_comm]
  rw [hBp_eq, hlam_half_pow]
  have hlLog52 : lLog (V ^ M) ^ ((5 : ℝ) / 2) ≤ C_log * V ^ (δ / 2) := hC_log V hV2
  have hcoeff_le : (2 : ℝ) ^ ((3 : ℝ) / 2) * lam ^ (-(3 : ℝ) / 2) *
      (K₀ ^ ((3 : ℝ) / 2) * lLog (V ^ M) ^ ((5 : ℝ) / 2)) ≤
      C_low * lam ^ (-pCrit 3 * (1 - δ)) := by
    have hstep1 : (2 : ℝ) ^ ((3 : ℝ) / 2) * lam ^ (-(3 : ℝ) / 2) *
        (K₀ ^ ((3 : ℝ) / 2) * lLog (V ^ M) ^ ((5 : ℝ) / 2)) ≤
        C_base * (lam ^ (-(3 : ℝ) / 2) * V ^ (δ / 2)) := by
      have hnonneg : 0 ≤ (2 : ℝ) ^ ((3 : ℝ) / 2) * lam ^ (-(3 : ℝ) / 2) * K₀ ^ ((3 : ℝ) / 2) :=
        mul_nonneg (mul_nonneg (Real.rpow_nonneg (by norm_num) _)
          (Real.rpow_nonneg (by linarith) _)) (Real.rpow_nonneg hK₀_pos.le _)
      calc
        (2 : ℝ) ^ ((3 : ℝ) / 2) * lam ^ (-(3 : ℝ) / 2) *
            (K₀ ^ ((3 : ℝ) / 2) * lLog (V ^ M) ^ ((5 : ℝ) / 2))
          = ((2 : ℝ) ^ ((3 : ℝ) / 2) * lam ^ (-(3 : ℝ) / 2) * K₀ ^ ((3 : ℝ) / 2)) *
              lLog (V ^ M) ^ ((5 : ℝ) / 2) := by ring
        _ ≤ ((2 : ℝ) ^ ((3 : ℝ) / 2) * lam ^ (-(3 : ℝ) / 2) * K₀ ^ ((3 : ℝ) / 2)) *
              (C_log * V ^ (δ / 2)) := mul_le_mul_of_nonneg_left hlLog52 hnonneg
        _ = C_base * (lam ^ (-(3 : ℝ) / 2) * V ^ (δ / 2)) := by dsimp [C_base]; ring
    refine hstep1.trans ?_
    rw [pCrit_three]
    by_cases hcase : V₀ ≤ lam
    · have hV_eq : V = lam := max_eq_left hcase
      rw [hV_eq, ← Real.rpow_add (by linarith : 0 < lam)]
      have hexp : -(3 : ℝ) / 2 + δ / 2 ≤ -((3 : ℝ) / 2) * (1 - δ) := by linarith
      have hrpow : lam ^ (-(3 : ℝ) / 2 + δ / 2) ≤ lam ^ (-((3 : ℝ) / 2) * (1 - δ)) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ lam) hexp
      have hC_le : C_base ≤ C_low := by
        dsimp [C_low]
        have hV0_rpow : 0 ≤ V₀ ^ ((3 : ℝ) / 2) := Real.rpow_nonneg (by linarith) _
        nlinarith
      exact mul_le_mul hC_le hrpow (Real.rpow_nonneg (by linarith) _)
        (hC_base_pos.le.trans hC_le)
    · push Not at hcase
      have hV_eq : V = V₀ := max_eq_right hcase.le
      rw [hV_eq]
      have hV0_d_le : V₀ ^ (δ / 2) ≤ V₀ ^ ((3 : ℝ) / 2) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ V₀) (by linarith)
      have hlam_rpow : lam ^ (-(3 : ℝ) / 2) ≤ lam ^ (-((3 : ℝ) / 2) * (1 - δ)) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ lam) (by linarith)
      have hprod_le : lam ^ (-(3 : ℝ) / 2) * V₀ ^ (δ / 2) ≤
          (1 + V₀ ^ ((3 : ℝ) / 2)) * lam ^ (-((3 : ℝ) / 2) * (1 - δ)) := by
        have h1 : lam ^ (-(3 : ℝ) / 2) * V₀ ^ (δ / 2) ≤
            lam ^ (-((3 : ℝ) / 2) * (1 - δ)) * V₀ ^ ((3 : ℝ) / 2) :=
          mul_le_mul hlam_rpow hV0_d_le (Real.rpow_nonneg (by linarith) _)
            (Real.rpow_nonneg (by linarith) _)
        have h2 : 0 ≤ lam ^ (-((3 : ℝ) / 2) * (1 - δ)) := Real.rpow_nonneg (by linarith) _
        nlinarith
      calc
        C_base * (lam ^ (-(3 : ℝ) / 2) * V₀ ^ (δ / 2))
          ≤ C_base * ((1 + V₀ ^ ((3 : ℝ) / 2)) * lam ^ (-((3 : ℝ) / 2) * (1 - δ))) :=
            mul_le_mul_of_nonneg_left hprod_le hC_base_pos.le
        _ = C_low * lam ^ (-((3 : ℝ) / 2) * (1 - δ)) := by dsimp [C_low]; ring
  calc
    (2 : ℝ) ^ ((3 : ℝ) / 2) * lam ^ (-(3 : ℝ) / 2) *
        (K₀ ^ ((3 : ℝ) / 2) * lLog (V ^ M) ^ ((5 : ℝ) / 2) * W_tot)
      = ((2 : ℝ) ^ ((3 : ℝ) / 2) * lam ^ (-(3 : ℝ) / 2) *
          (K₀ ^ ((3 : ℝ) / 2) * lLog (V ^ M) ^ ((5 : ℝ) / 2))) * W_tot := by ring
    _ ≤ (C_low * lam ^ (-pCrit 3 * (1 - δ))) * W_tot :=
        mul_le_mul_of_nonneg_right hcoeff_le hW_tot_nonneg

/-! ### 3. Polar Radon Schwartz Profile, `paramCube` Partitioning, and Mask Telescoping -/

private def radonSymbol (χ : ℝ → ℂ) (ρ : ℝ) : ℂ :=
  (ρ : ℂ) * χ ρ

/-- Construction of the 1D Schwartz profile `φ` from `χ` via inverse Fourier transform,
verifying `φ̂(ρ) = ρ χ(ρ)` with compact support away from `0` (Section 6.1). -/
private lemma exists_radon_profile
    (χ : ℝ → ℂ)
    (hχ_smooth : ContDiff ℝ (∞ : WithTop ℕ∞) χ)
    (hχ_supp : HasCompactSupport χ)
    (hχ_pos : tsupport χ ⊆ Ioi (0 : ℝ)) :
    ∃ φ : SchwartzMap ℝ ℂ,
      (∀ ρ : ℝ, (∫ t : ℝ, φ t * ePhase (-(t * ρ))) = radonSymbol χ ρ) ∧
      HasCompactSupport (fun ρ : ℝ => ∫ t : ℝ, φ t * ePhase (-(t * ρ))) ∧
      (0 : ℝ) ∉ tsupport (fun ρ : ℝ => ∫ t : ℝ, φ t * ePhase (-(t * ρ))) := by
  have hψ_smooth : ContDiff ℝ (∞ : WithTop ℕ∞) (radonSymbol χ) := by
    unfold radonSymbol
    exact Complex.ofRealCLM.contDiff.mul hχ_smooth
  have hψ_supp : HasCompactSupport (radonSymbol χ) := by
    unfold radonSymbol
    exact hχ_supp.mul_left
  let ψ_sch : SchwartzMap ℝ ℂ := hψ_supp.toSchwartzMap hψ_smooth
  let φ : SchwartzMap ℝ ℂ := 𝓕⁻ ψ_sch
  have hft : ∀ ρ : ℝ, (∫ t : ℝ, φ t * ePhase (-(t * ρ))) = radonSymbol χ ρ := by
    intro ρ
    have hinv : (𝓕 φ : SchwartzMap ℝ ℂ) ρ = ψ_sch ρ :=
      congr_arg (fun g : SchwartzMap ℝ ℂ => g ρ) (FourierTransform.fourier_fourierInv_eq ψ_sch)
    have hcoe : (𝓕 φ : SchwartzMap ℝ ℂ) ρ = 𝓕 (φ : ℝ → ℂ) ρ := rfl
    have hreal : 𝓕 (φ : ℝ → ℂ) ρ = ∫ t : ℝ, φ t * ePhase (-(t * ρ)) := by
      rw [Real.fourier_real_eq_integral_exp_smul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
      unfold ePhase
      simp only [smul_eq_mul]
      rw [mul_comm _ (φ t)]
      refine congr_arg (fun z : ℂ => φ t * Complex.exp z) ?_
      push_cast
      ring
    have hψ_apply : ψ_sch ρ = radonSymbol χ ρ := rfl
    rw [← hreal, ← hcoe, hinv, hψ_apply]
  have hft_fun : (fun ρ : ℝ => ∫ t : ℝ, φ t * ePhase (-(t * ρ))) = radonSymbol χ :=
    funext hft
  refine ⟨φ, hft, ?_, ?_⟩
  · rw [hft_fun]
    exact hψ_supp
  · rw [hft_fun]
    intro h0
    have hsub : tsupport (radonSymbol χ) ⊆ Ioi (0 : ℝ) := by
      unfold radonSymbol
      exact (tsupport_mul_subset_right (f := fun ρ : ℝ => (ρ : ℂ)) (g := χ)).trans hχ_pos
    have hpos : (0 : ℝ) < 0 := hsub h0
    exact lt_irrefl (0 : ℝ) hpos

private lemma norm_a_norm_le_one {R : ℝ} {P : Param 3} {z : ℂ}
    (hR : 0 < R) (hlo : R ≤ P.2) (hhi : P.2 < 2 * R) (hz : ‖z‖ ≤ 1) :
    ‖((P.2 / (2 * R) : ℝ) : ℂ) * z‖ ≤ 1 := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hpos : 0 < P.2 / (2 * R) := div_pos (lt_of_lt_of_le hR hlo) (by linarith)
  have hle1 : P.2 / (2 * R) ≤ 1 := (div_le_iff₀ (by linarith : 0 < 2 * R)).2 (by linarith)
  rw [abs_of_pos hpos]
  have hznn : 0 ≤ ‖z‖ := norm_nonneg z
  nlinarith

private def cubeIdxOf (L : ℝ) (v P : Param 3) : (Fin 3 → ℤ) × ℤ :=
  (fun i => Int.floor ((P.1 i - v.1 i) / L), Int.floor ((P.2 - v.2) / L))

private def activeIdx (L : ℝ) (v : Param 3) (S_fin : Finset (Param 3)) :
    Finset ((Fin 3 → ℤ) × ℤ) :=
  S_fin.image (cubeIdxOf L v)

private lemma coord_in_interval_iff_floor_eq {L v₀ p : ℝ} (hL : 0 < L) (z : ℤ) :
    (v₀ + (z : ℝ) * L ≤ p ∧ p < v₀ + ((z : ℝ) + 1) * L) ↔
      Int.floor ((p - v₀) / L) = z := by
  rw [Int.floor_eq_iff, le_div_iff₀ hL, div_lt_iff₀ hL]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩

private lemma mem_paramCube_iff_cubeIdxOf {L : ℝ} (hL : 0 < L)
    (v P : Param 3) (idx : (Fin 3 → ℤ) × ℤ) :
    P ∈ paramCube L v idx ↔ cubeIdxOf L v P = idx := by
  unfold paramCube cubeIdxOf
  simp only [mem_ofPred_eq, Prod.ext_iff, funext_iff]
  exact and_congr
    (forall_congr' fun i => coord_in_interval_iff_floor_eq hL (idx.1 i))
    (coord_in_interval_iff_floor_eq hL idx.2)

private lemma filter_paramCube_empty_of_not_mem {L : ℝ} (hL : 0 < L)
    (v : Param 3) (S_fin : Finset (Param 3)) (idx : (Fin 3 → ℤ) × ℤ)
    (hnot : idx ∉ activeIdx L v S_fin) :
    S_fin.filter (fun P => P ∈ paramCube L v idx) = ∅ := by
  rw [Finset.filter_eq_empty_iff]
  intro P hP hmem
  have heq : cubeIdxOf L v P = idx := (mem_paramCube_iff_cubeIdxOf hL v P idx).1 hmem
  exact hnot (heq ▸ Finset.mem_image_of_mem (cubeIdxOf L v) hP)

private lemma flattenedWaveSum_empty (a_norm : Param 3 → ℂ)
    (φ : ℝ → ℂ) (β : Param 3 → Space 3 → ℂ) :
    flattenedWaveSum (∅ : Finset (Param 3)) a_norm φ β = 0 := by
  ext z
  simp [flattenedWaveSum]

private lemma tsum_flattenedWaveSum_L1_eq_sum {L : ℝ} (hL : 0 < L)
    (v : Param 3) (S_fin : Finset (Param 3)) (a_norm : Param 3 → ℂ)
    (φ : ℝ → ℂ) (β : Param 3 → Space 3 → ℂ) :
    (∑' idx : (Fin 3 → ℤ) × ℤ,
      eLpNorm (flattenedWaveSum (S_fin.filter (fun P => P ∈ paramCube L v idx)) a_norm φ β)
        1 ((volume : Measure (Space 3)).toSphere.prod volume)) =
    ∑ idx ∈ activeIdx L v S_fin,
      eLpNorm (flattenedWaveSum (S_fin.filter (fun P => P ∈ paramCube L v idx)) a_norm φ β)
        1 ((volume : Measure (Space 3)).toSphere.prod volume) := by
  refine tsum_eq_sum fun idx hnot => ?_
  rw [filter_paramCube_empty_of_not_mem hL v S_fin idx hnot,
    flattenedWaveSum_empty, eLpNorm_zero]

private lemma tsum_flattenedWaveSum_L2_eq_sum {L : ℝ} (hL : 0 < L)
    (v : Param 3) (S_fin : Finset (Param 3)) (a_norm : Param 3 → ℂ)
    (φ : ℝ → ℂ) (β : Param 3 → Space 3 → ℂ) :
    (∑' idx : (Fin 3 → ℤ) × ℤ,
      (eLpNorm (flattenedWaveSum (S_fin.filter (fun P => P ∈ paramCube L v idx)) a_norm φ β)
        2 ((volume : Measure (Space 3)).toSphere.prod volume)) ^ (2 : ℕ)) =
    ∑ idx ∈ activeIdx L v S_fin,
      (eLpNorm (flattenedWaveSum (S_fin.filter (fun P => P ∈ paramCube L v idx)) a_norm φ β)
        2 ((volume : Measure (Space 3)).toSphere.prod volume)) ^ (2 : ℕ) := by
  refine tsum_eq_sum fun idx hnot => ?_
  rw [filter_paramCube_empty_of_not_mem hL v S_fin idx hnot,
    flattenedWaveSum_empty, eLpNorm_zero]
  norm_num

private lemma flattenedWaveSum_partition_cubes {L : ℝ} (hL : 0 < L)
    (v : Param 3) (S_fin : Finset (Param 3)) (a_norm : Param 3 → ℂ)
    (φ : ℝ → ℂ) (β : Param 3 → Space 3 → ℂ)
    (z : Metric.sphere (0 : Space 3) 1 × ℝ) :
    flattenedWaveSum S_fin a_norm φ β z =
      ∑ idx ∈ activeIdx L v S_fin,
        flattenedWaveSum (S_fin.filter (fun P => P ∈ paramCube L v idx)) a_norm φ β z := by
  unfold flattenedWaveSum activeIdx
  rw [← Finset.sum_fiberwise_of_maps_to
    (fun P hP => Finset.mem_image_of_mem (cubeIdxOf L v) hP)]
  refine Finset.sum_congr rfl fun idx _ => ?_
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext P
  simp only [Finset.mem_filter, mem_paramCube_iff_cubeIdxOf hL v P idx]

private lemma fin_telescope_sum (k : ℕ) (f : Fin (k + 1) → ℂ) :
    f 0 = f (Fin.last k) + ∑ i : Fin k, (f i.castSucc - f i.succ) := by
  have h1 : f 0 + ∑ i : Fin k, f i.succ = (∑ i : Fin k, f i.castSucc) + f (Fin.last k) :=
    (Fin.sum_univ_succ f).symm.trans (Fin.sum_univ_castSucc f)
  rw [Finset.sum_sub_distrib]
  calc
    f 0 = (f 0 + ∑ i : Fin k, f i.succ) - ∑ i : Fin k, f i.succ :=
      (add_sub_cancel_right (f 0) _).symm
    _ = ((∑ i : Fin k, f i.castSucc) + f (Fin.last k)) - ∑ i : Fin k, f i.succ := by
      rw [h1]
    _ = f (Fin.last k) + ((∑ i : Fin k, f i.castSucc) - ∑ i : Fin k, f i.succ) := by
      ring

/-- Dual-Radon spatial wave sum with angular mask `β` at radius scale `R`. -/
private def maskedWaveSum (R : ℝ) (Q : Finset (Param 3)) (a_norm : Param 3 → ℂ)
    (φ : ℝ → ℂ) (β : Param 3 → Space 3 → ℂ) (x : Space 3) : ℂ :=
  ((2 * R : ℝ) : ℂ) *
    ∫ ω_sph : Metric.sphere (0 : Space 3) 1,
      flattenedWaveSum Q a_norm φ β (ω_sph, inner ℝ x (ω_sph : Space 3))
      ∂(volume : Measure (Space 3)).toSphere

private lemma integrable_flattenedWaveSum_sphere
    (Q : Finset (Param 3)) (a_norm : Param 3 → ℂ)
    (φ : ℝ → ℂ) (hφ : Continuous φ)
    (β : Param 3 → Space 3 → ℂ) (hβ : ∀ P ∈ Q, Continuous (β P))
    (x : Space 3) :
    Integrable
      (fun ω_sph : Metric.sphere (0 : Space 3) 1 =>
        flattenedWaveSum Q a_norm φ β (ω_sph, inner ℝ x (ω_sph : Space 3)))
      (volume : Measure (Space 3)).toSphere := by
  have hcont : Continuous
      (fun ω_sph : Metric.sphere (0 : Space 3) 1 =>
        flattenedWaveSum Q a_norm φ β (ω_sph, inner ℝ x (ω_sph : Space 3))) := by
    unfold flattenedWaveSum
    refine continuous_finsetSum Q fun P hP => ?_
    refine (continuous_const.mul ((hβ P hP).comp continuous_subtypeVal)).mul ?_
    refine hφ.comp ?_
    unfold piProj
    exact (continuous_const.inner continuous_subtypeVal).sub
      (continuous_const.add (continuous_const.inner continuous_subtypeVal))
  exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma maskedWaveSum_partition_cubes {L : ℝ} (hL : 0 < L)
    (R : ℝ) (v : Param 3) (S_fin : Finset (Param 3)) (a_norm : Param 3 → ℂ)
    (φ : ℝ → ℂ) (hφ : Continuous φ)
    (β : Param 3 → Space 3 → ℂ) (hβ : ∀ P ∈ S_fin, Continuous (β P))
    (x : Space 3) :
    maskedWaveSum R S_fin a_norm φ β x =
      ∑ idx ∈ activeIdx L v S_fin,
        maskedWaveSum R (S_fin.filter (fun P => P ∈ paramCube L v idx)) a_norm φ β x := by
  unfold maskedWaveSum
  rw [← Finset.mul_sum]
  congr 1
  have hpt : (fun ω_sph : Metric.sphere (0 : Space 3) 1 =>
      flattenedWaveSum S_fin a_norm φ β (ω_sph, inner ℝ x (ω_sph : Space 3))) =
    (fun ω_sph : Metric.sphere (0 : Space 3) 1 =>
      ∑ idx ∈ activeIdx L v S_fin,
        flattenedWaveSum (S_fin.filter (fun P => P ∈ paramCube L v idx)) a_norm φ β
          (ω_sph, inner ℝ x (ω_sph : Space 3))) := by
    ext ω_sph
    exact flattenedWaveSum_partition_cubes hL v S_fin a_norm φ β (ω_sph, inner ℝ x (ω_sph : Space 3))
  rw [hpt]
  refine integral_finsetSum (activeIdx L v S_fin) fun idx _ => ?_
  exact integrable_flattenedWaveSum_sphere _ a_norm φ hφ β
    (fun P hP => hβ P (Finset.mem_filter.1 hP).1) x

private lemma maskedWaveSum_telescope
    {k : ℕ} {L_top : ℝ} (hL_top : 0 < L_top)
    {L_step : Fin k → ℝ} (hL_step : ∀ i : Fin k, 0 < L_step i)
    (R : ℝ) (v : Param 3) (S_fin : Finset (Param 3)) (a_norm : Param 3 → ℂ)
    (φ : ℝ → ℂ) (hφ : Continuous φ)
    (b : Fin (k + 1) → Param 3 → Space 3 → ℂ)
    (hb_cont : ∀ j : Fin (k + 1), ∀ P ∈ S_fin, Continuous (b j P))
    (x : Space 3) :
    maskedWaveSum R S_fin a_norm φ (b 0) x =
      (∑ idx ∈ activeIdx L_top v S_fin,
        maskedWaveSum R (S_fin.filter (fun P => P ∈ paramCube L_top v idx))
          a_norm φ (b (Fin.last k)) x) +
      ∑ i : Fin k, ∑ idx ∈ activeIdx (L_step i) v S_fin,
        maskedWaveSum R (S_fin.filter (fun P => P ∈ paramCube (L_step i) v idx))
          a_norm φ (fun P u => b i.castSucc P u - b i.succ P u) x := by
  rw [← maskedWaveSum_partition_cubes hL_top R v S_fin a_norm φ hφ (b (Fin.last k))
    (hb_cont (Fin.last k)) x]
  have hsteps : ∀ i : Fin k,
      (∑ idx ∈ activeIdx (L_step i) v S_fin,
        maskedWaveSum R (S_fin.filter (fun P => P ∈ paramCube (L_step i) v idx))
          a_norm φ (fun P u => b i.castSucc P u - b i.succ P u) x) =
      maskedWaveSum R S_fin a_norm φ (fun P u => b i.castSucc P u - b i.succ P u) x := by
    intro i
    exact (maskedWaveSum_partition_cubes (hL_step i) R v S_fin a_norm φ hφ
      (fun P u => b i.castSucc P u - b i.succ P u)
      (fun P hP => (hb_cont i.castSucc P hP).sub (hb_cont i.succ P hP)) x).symm
  simp_rw [hsteps]
  unfold maskedWaveSum
  rw [← Finset.mul_sum, ← mul_add]
  congr 1
  have hpt : (fun ω_sph : Metric.sphere (0 : Space 3) 1 =>
      flattenedWaveSum S_fin a_norm φ (b 0) (ω_sph, inner ℝ x (ω_sph : Space 3))) =
    (fun ω_sph : Metric.sphere (0 : Space 3) 1 =>
      flattenedWaveSum S_fin a_norm φ (b (Fin.last k)) (ω_sph, inner ℝ x (ω_sph : Space 3)) +
      ∑ i : Fin k, flattenedWaveSum S_fin a_norm φ
        (fun P u => b i.castSucc P u - b i.succ P u) (ω_sph, inner ℝ x (ω_sph : Space 3))) := by
    ext ω_sph
    unfold flattenedWaveSum
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun P _ => ?_
    have htel := fin_telescope_sum k (fun j => b j P (ω_sph : Space 3))
    rw [htel, mul_add, add_mul, Finset.mul_sum, Finset.sum_mul]
  rw [hpt, integral_add
    (integrable_flattenedWaveSum_sphere S_fin a_norm φ hφ (b (Fin.last k))
      (hb_cont (Fin.last k)) x)
    (integrable_finsetSum Finset.univ fun i _ =>
      integrable_flattenedWaveSum_sphere S_fin a_norm φ hφ
        (fun P u => b i.castSucc P u - b i.succ P u)
        (fun P hP => (hb_cont i.castSucc P hP).sub (hb_cont i.succ P hP)) x),
    integral_finsetSum Finset.univ fun i _ =>
      integrable_flattenedWaveSum_sphere S_fin a_norm φ hφ
        (fun P u => b i.castSucc P u - b i.succ P u)
        (fun P hP => (hb_cont i.castSucc P hP).sub (hb_cont i.succ P hP)) x]

/-! ### 4. Geometric Rescaling & Cap-Overlap Helpers for `Matching3D` and `WideContact3D` -/

/-- Uniform `A`-independent overlap bound for `(c_sep / A)`-separated direction nets on `𝕊²`. -/
private lemma cap_neighbor_count_le (c_sep K_ov : ℝ) (hcsep : 0 < c_sep) (hK : 1 ≤ K_ov) :
    ∃ C_ov : ℝ, 0 < C_ov ∧
      ∀ (A : ℝ), 2 ≤ A →
        ∀ (Θ : Finset (Space 3)),
          (∀ θ ∈ Θ, θ ∈ unitSphere 3) →
          IsSeparated (c_sep / A) Θ →
          ∀ (ω₀ : Space 3), ω₀ ∈ unitSphere 3 →
            ((Θ.filter (fun ω_sph => ‖ω_sph - ω₀‖ ≤ K_ov / A)).card : ℝ) ≤ C_ov := by
  obtain ⟨C_cap, hC_cap_pos, hC_cap⟩ := lem_5_2_spherical_cap_count c_sep hcsep
  refine ⟨C_cap * K_ov ^ 2, mul_pos hC_cap_pos (by positivity), ?_⟩
  intro A hA Θ hΘ_sph hΘ_sep ω₀ hω₀
  have hA_pos : 0 < A := by linarith
  have hr : 1 / A ≤ K_ov / A := div_le_div_of_nonneg_right hK hA_pos.le
  have hbound := hC_cap A hA Θ hΘ_sph hΘ_sep ω₀ hω₀ (K_ov / A) hr
  have hrew : C_cap * (K_ov / A) ^ 2 * A ^ 2 = C_cap * K_ov ^ 2 := by
    rw [div_pow, mul_assoc C_cap, div_mul_cancel₀ (K_ov ^ 2) (pow_ne_zero 2 hA_pos.ne')]
  rwa [hrew] at hbound

/-- Transfer of `FrostmanBallBound (2 * U) R` to `D^2`-rescaled cube representatives at scale
`H = R / D^2`, directly providing the Frostman hypothesis for `Matching3D` and `WideContact3D`. -/
private lemma frostman_rescaled_cubes
    {U R D η₀ : ℝ} {S_fin X_cubes : Finset (Param 3)}
    (P_base : Param 3) (rep : Param 3 → Param 3)
    (hD : 1 ≤ D)
    (hFrost : FrostmanBallBound (2 * U) R S_fin)
    (hU_bound : (2 * U) * D ^ 2 ≤ (R / D ^ 2) ^ η₀)
    (hmaps : ∀ Q ∈ X_cubes, rep Q ∈ S_fin)
    (hrep_eq : ∀ Q ∈ X_cubes, Q = (1 / D ^ 2) • (rep Q - P_base))
    (hinj : Set.InjOn rep (X_cubes : Set (Param 3))) :
    FrostmanBallBound ((R / D ^ 2) ^ η₀) (R / D ^ 2) X_cubes := by
  intro x h hh1 hhH
  have hD2_pos : 0 < D ^ 2 := by positivity
  let S_sub := S_fin.filter (fun P => euclidParamNorm (P - (P_base + (D ^ 2) • x)) < D ^ 2 * h)
  let X_sub := X_cubes.filter (fun Q => euclidParamNorm (Q - x) < h)
  have hsub_maps : Set.MapsTo rep (X_sub : Set (Param 3)) (S_sub : Set (Param 3)) := by
    intro Q hQ
    have hQ_mem : Q ∈ X_sub := hQ
    obtain ⟨hQX, hQdist⟩ := Finset.mem_filter.1 hQ_mem
    refine Finset.mem_filter.2 ⟨hmaps Q hQX, ?_⟩
    have hdiff : rep Q - (P_base + (D ^ 2) • x) = (D ^ 2) • (Q - x) := by
      have hQeq := hrep_eq Q hQX
      have hcancel : (D ^ 2) • Q = rep Q - P_base := by
        conv_lhs => rw [hQeq]
        rw [smul_smul, one_div, mul_inv_cancel₀ hD2_pos.ne', one_smul]
      rw [smul_sub, hcancel, sub_add_eq_sub_sub]
    rw [hdiff, euclidParamNorm_smul, abs_of_pos hD2_pos]
    exact mul_lt_mul_of_pos_left hQdist hD2_pos
  have hinj_sub : Set.InjOn rep (X_sub : Set (Param 3)) :=
    hinj.mono fun Q hQ => (Finset.mem_filter.1 hQ).1
  have hcard_nat : X_sub.card ≤ S_sub.card :=
    Finset.card_le_card_of_injOn rep hsub_maps hinj_sub
  have hcard_real : (X_sub.card : ℝ) ≤ (S_sub.card : ℝ) := Nat.cast_le.2 hcard_nat
  have hD2h_ge : 1 ≤ D ^ 2 * h := by
    have hD2_ge : 1 ≤ D ^ 2 := by nlinarith
    nlinarith
  have hD2h_le : D ^ 2 * h ≤ R := by
    have h1 : D ^ 2 * h ≤ D ^ 2 * (R / D ^ 2) := mul_le_mul_of_nonneg_left hhH hD2_pos.le
    have h2 : D ^ 2 * (R / D ^ 2) = R := mul_div_cancel₀ R hD2_pos.ne'
    linarith
  have hS_bound : (S_sub.card : ℝ) ≤ (2 * U) * (D ^ 2 * h) :=
    hFrost (P_base + (D ^ 2) • x) (D ^ 2 * h) hD2h_ge hD2h_le
  calc
    (X_sub.card : ℝ) ≤ (S_sub.card : ℝ) := hcard_real
    _ ≤ (2 * U) * (D ^ 2 * h) := hS_bound
    _ = ((2 * U) * D ^ 2) * h := by ring
    _ ≤ (R / D ^ 2) ^ η₀ * h := mul_le_mul_of_nonneg_right hU_bound (by linarith)

/-! ### 5A. Polar Fourier Representation, Plancherel Isometry, and Single-Atom `L^1` Bound -/

private lemma ePhase_norm (t : ℝ) : ‖ePhase t‖ = 1 := by
  rw [ePhase]
  have hre : (2 * Real.pi * Complex.I * (t : ℂ)).re = 0 := by
    simp [Complex.mul_re]
  rw [Complex.norm_exp, hre, Real.exp_zero]

private lemma ePhase_add (a b : ℝ) : ePhase (a + b) = ePhase a * ePhase b := by
  simp only [ePhase, Complex.ofReal_add, mul_add, Complex.exp_add]

private lemma ePhase_neg (a : ℝ) : ePhase (-a) = (ePhase a)⁻¹ := by
  simp only [ePhase, Complex.ofReal_neg, mul_neg, Complex.exp_neg]

private lemma ePhase_sub (a b : ℝ) : ePhase (a - b) = ePhase a * ePhase (-b) := by
  rw [sub_eq_add_neg, ePhase_add]

private lemma ePhase_zero : ePhase 0 = 1 := by
  simp [ePhase]

private lemma continuous_ePhase : Continuous ePhase := by
  unfold ePhase
  fun_prop

private lemma exists_support_Icc_of_tsupport_Ioi (χ : ℝ → ℂ)
    (hχ_supp : HasCompactSupport χ) (hχ_pos : tsupport χ ⊆ Ioi (0 : ℝ)) :
    ∃ c₀ C₀ : ℝ, 0 < c₀ ∧ c₀ < C₀ ∧ ∀ ρ : ℝ, ρ ∉ Icc c₀ C₀ → χ ρ = 0 := by
  by_cases hne : (tsupport χ).Nonempty
  · obtain ⟨c₀, hc₀_mem, hc₀_min⟩ :=
      hχ_supp.isCompact.exists_isMinOn hne continuousOn_id
    obtain ⟨C₁, hC₁_mem, hC₁_max⟩ :=
      hχ_supp.isCompact.exists_isMaxOn hne continuousOn_id
    have hc₀_pos : 0 < c₀ := hχ_pos hc₀_mem
    have hc₀_le : c₀ ≤ C₁ := hc₀_min hC₁_mem
    refine ⟨c₀, C₁ + 1, hc₀_pos, by linarith, ?_⟩
    intro ρ hρ
    refine image_eq_zero_of_notMem_tsupport ?_
    intro hmem
    have hmin : c₀ ≤ ρ := hc₀_min hmem
    have hmax : ρ ≤ C₁ := hC₁_max hmem
    exact hρ ⟨hmin, le_trans hmax (by linarith)⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    refine ⟨1, 2, by norm_num, by norm_num, ?_⟩
    intro ρ _
    refine image_eq_zero_of_notMem_tsupport ?_
    rw [hne]
    exact Set.notMem_empty ρ

/-- Construction of the 1D Schwartz profile `φ_χ = 𝓕⁻¹ χ` with `𝓕 φ_χ = χ`,
used in Section 6.4 (`Proposition 3.3`, eq. (6.2), and Plancherel in the radial variable). -/
private lemma exists_chi_profile
    (χ : ℝ → ℂ)
    (hχ_smooth : ContDiff ℝ (∞ : WithTop ℕ∞) χ)
    (hχ_supp : HasCompactSupport χ)
    (hχ_pos : tsupport χ ⊆ Ioi (0 : ℝ)) :
    ∃ φ : SchwartzMap ℝ ℂ,
      (∀ ρ : ℝ, (∫ t : ℝ, φ t * ePhase (-(t * ρ))) = χ ρ) ∧
      HasCompactSupport (fun ρ : ℝ => ∫ t : ℝ, φ t * ePhase (-(t * ρ))) ∧
      (0 : ℝ) ∉ tsupport (fun ρ : ℝ => ∫ t : ℝ, φ t * ePhase (-(t * ρ))) := by
  let ψ_sch : SchwartzMap ℝ ℂ := hχ_supp.toSchwartzMap hχ_smooth
  let φ : SchwartzMap ℝ ℂ := 𝓕⁻ ψ_sch
  have hft : ∀ ρ : ℝ, (∫ t : ℝ, φ t * ePhase (-(t * ρ))) = χ ρ := by
    intro ρ
    have hinv : (𝓕 φ : SchwartzMap ℝ ℂ) ρ = ψ_sch ρ :=
      congr_arg (fun g : SchwartzMap ℝ ℂ => g ρ) (FourierTransform.fourier_fourierInv_eq ψ_sch)
    have hcoe : (𝓕 φ : SchwartzMap ℝ ℂ) ρ = 𝓕 (φ : ℝ → ℂ) ρ := rfl
    have hreal : 𝓕 (φ : ℝ → ℂ) ρ = ∫ t : ℝ, φ t * ePhase (-(t * ρ)) := by
      rw [Real.fourier_real_eq_integral_exp_smul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
      unfold ePhase
      simp only [smul_eq_mul]
      rw [mul_comm _ (φ t)]
      refine congr_arg (fun z : ℂ => φ t * Complex.exp z) ?_
      push_cast
      ring
    have hψ_apply : ψ_sch ρ = χ ρ := rfl
    rw [← hreal, ← hcoe, hinv, hψ_apply]
  have hft_fun : (fun ρ : ℝ => ∫ t : ℝ, φ t * ePhase (-(t * ρ))) = χ := funext hft
  refine ⟨φ, hft, ?_, ?_⟩
  · rw [hft_fun]; exact hχ_supp
  · rw [hft_fun]
    intro h0
    exact lt_irrefl (0 : ℝ) (hχ_pos h0)

/-- Polar `L²`-normalized density `g_P[h](ω, ρ) = r e(-ρ π_ω P) h(ρ, ω)` (eq. (6.1)). -/
private def polarDensity (P : Param 3) (h : ℝ → Space 3 → ℂ)
    (p : Metric.sphere (0 : Space 3) 1 × ℝ) : ℂ :=
  ((P.2 : ℝ) : ℂ) * ePhase (-(p.2 * piProj (p.1 : Space 3) P)) * h p.2 (p.1 : Space 3)

/-- Conversion from polar `L²`-normalized density `g(ω, ρ)` on `𝕊² × ℝ` to Cartesian
frequency density `ξ ↦ ‖ξ‖⁻¹ g(ξ / ‖ξ‖, ‖ξ‖)` on `ℝ³`. -/
private def polarToFreq (g : Metric.sphere (0 : Space 3) 1 × ℝ → ℂ) (ξ : Space 3) : ℂ :=
  if hξ : ‖ξ‖ = 0 then 0
  else ((‖ξ‖ : ℂ)⁻¹) *
    g (⟨‖ξ‖⁻¹ • ξ, by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm,
          inv_mul_cancel₀ hξ]⟩, ‖ξ‖)

/-- Polar inverse Fourier transform `ℛ g = ℱ⁻¹[polarToFreq g]` (Section 6.1). -/
private def polarInvFourier (g : Metric.sphere (0 : Space 3) 1 × ℝ → ℂ) (x : Space 3) : ℂ :=
  invFourierTransform (polarToFreq g) x

private lemma halfWaveAtom_eq_polarInvFourier (χ : ℝ → ℂ) (P : Param 3) (x : Space 3) :
    halfWaveAtom χ P x = polarInvFourier (polarDensity P (fun ρ _ => χ ρ)) x := by
  unfold halfWaveAtom polarInvFourier invFourierTransform
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  by_cases hξ : ‖ξ‖ = 0
  · simp [polarToFreq, hξ]
  · simp only [polarToFreq, hξ, ↓reduceDIte, ↓reduceIte, polarDensity, sDecay_three,
      Real.rpow_one, Complex.real_smul, piProj, real_inner_smul_right]
    have hmul : ‖ξ‖ * (‖ξ‖⁻¹ * inner ℝ P.1 ξ) = inner ℝ P.1 ξ := by
      rw [← mul_assoc, mul_inv_cancel₀ hξ, one_mul]
    have hphase : ‖ξ‖ * (P.2 + ‖ξ‖⁻¹ * inner ℝ P.1 ξ) = ‖ξ‖ * P.2 + inner ℝ P.1 ξ := by
      rw [mul_add, hmul]
    rw [hphase]
    push_cast
    ring

private lemma invFourierTransform_eq_fourierInv_3d (g : Space 3 → ℂ) (x : Space 3) :
    invFourierTransform g x = 𝓕⁻ g x := by
  simp only [invFourierTransform, Real.fourierInv_eq, Circle.smul_def, Real.fourierChar_apply,
    ePhase]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  dsimp only
  rw [smul_eq_mul, mul_comm, real_inner_comm]
  congr 1
  congr 1
  push_cast
  ring

private lemma continuous_invFourierTransform_3d {g : Space 3 → ℂ}
    (hg1 : Integrable g volume) : Continuous (invFourierTransform g) := by
  have heq : invFourierTransform g = 𝓕⁻ g := funext (invFourierTransform_eq_fourierInv_3d g)
  rw [heq]
  have hcont_bilin : Continuous (fun p : Space 3 × Space 3 => ((-innerₗ (Space 3)) p.1) p.2) := by
    change Continuous (fun p : Space 3 × Space 3 => -(inner ℝ p.1 p.2))
    exact continuous_inner.neg
  exact VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar hcont_bilin hg1

private lemma invFourierTransform_ae_eq_L2_3d (g : Space 3 → ℂ)
    (hg1 : Integrable g volume) (hg2 : MemLp g 2 volume) :
    invFourierTransform g =ᵐ[volume] ((𝓕⁻ (hg2.toLp g) : Lp ℂ 2 volume) : Space 3 → ℂ) := by
  let H_Lp : Lp ℂ 2 volume := 𝓕⁻ (hg2.toLp g)
  let H : Space 3 → ℂ := (H_Lp : Space 3 → ℂ)
  have hcont_inv : Continuous (invFourierTransform g) := continuous_invFourierTransform_3d hg1
  have hloc_diff : LocallyIntegrable (fun x => invFourierTransform g x - H x) volume :=
    hcont_inv.locallyIntegrable.sub ((Lp.memLp H_Lp).locallyIntegrable (by norm_num))
  have hzero : (fun x => invFourierTransform g x - H x) =ᵐ[volume] 0 := by
    refine ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc_diff ?_
    intro φ hφ_smooth hφ_cpt
    let ψ : SchwartzMap (Space 3) ℂ :=
      (hφ_cpt.comp_left (g := Complex.ofRealCLM) rfl).toSchwartzMap
        (Complex.ofRealCLM.contDiff.comp hφ_smooth)
    have hψ_apply : ∀ x : Space 3, ψ x = (φ x : ℂ) := fun _ => rfl
    have h1 : ∫ x : Space 3, φ x • H x = ∫ ξ : Space 3, (𝓕⁻ ψ) ξ * g ξ := by
      have htd : (Lp.toTemperedDistributionCLM ℂ volume 2 H_Lp) ψ =
          ∫ x : Space 3, ψ x • H x := by
        simp [H]
      have htd2 : (Lp.toTemperedDistributionCLM ℂ volume 2 H_Lp) ψ =
          (Lp.toTemperedDistributionCLM ℂ volume 2 (hg2.toLp g)) (𝓕⁻ ψ) := by
        change ((𝓕⁻ (hg2.toLp g) : Lp ℂ 2 volume) : TemperedDistribution (Space 3) ℂ) ψ = _
        rw [← Lp.fourierInv_toTemperedDistribution_eq]
        rfl
      have htd3 : (Lp.toTemperedDistributionCLM ℂ volume 2 (hg2.toLp g)) (𝓕⁻ ψ) =
          ∫ ξ : Space 3, (𝓕⁻ ψ) ξ * g ξ := by
        simp only [Lp.toTemperedDistributionCLM_apply, Lp.toTemperedDistribution_apply]
        refine integral_congr_ae ?_
        filter_upwards [hg2.coeFn_toLp] with ξ hξ
        simp [smul_eq_mul, hξ]
      have hsmul : ∀ x : Space 3, φ x • H x = ψ x • H x := fun x => by
        rw [hψ_apply, Complex.real_smul, smul_eq_mul]
      simp_rw [hsmul]
      rw [← htd, htd2, htd3]
    have h2 : ∫ x : Space 3, φ x • invFourierTransform g x = ∫ ξ : Space 3, (𝓕⁻ ψ) ξ * g ξ := by
      have hsmul : ∀ x : Space 3, φ x • invFourierTransform g x =
          ∫ ξ : Space 3, ψ x * g ξ * ePhase (inner ℝ x ξ) := by
        intro x
        rw [Complex.real_smul, ← hψ_apply, invFourierTransform, ← integral_const_mul]
        refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => by ring)
      simp_rw [hsmul]
      have hint_prod : Integrable (fun p : Space 3 × Space 3 =>
          ψ p.1 * g p.2 * ePhase (inner ℝ p.1 p.2)) (volume.prod volume) := by
        have hmeas : AEStronglyMeasurable
            (fun p : Space 3 × Space 3 => ψ p.1 * g p.2 * ePhase (inner ℝ p.1 p.2))
            (volume.prod volume) := by
          have hm1 : AEStronglyMeasurable (fun p : Space 3 × Space 3 => ψ p.1) (volume.prod volume) :=
            ψ.continuous.aestronglyMeasurable.comp_fst
          have hm2 : AEStronglyMeasurable (fun p : Space 3 × Space 3 => g p.2) (volume.prod volume) :=
            hg1.aestronglyMeasurable.comp_snd
          have hm3 : Continuous (fun p : Space 3 × Space 3 => ePhase (inner ℝ p.1 p.2)) :=
            continuous_ePhase.comp continuous_inner
          exact (hm1.mul hm2).mul hm3.aestronglyMeasurable
        refine Integrable.mono' ((ψ.integrable (μ := volume)).norm.mul_prod hg1.norm) hmeas ?_
        refine Filter.Eventually.of_forall fun p => ?_
        simp [ePhase_norm]
      rw [integral_integral_swap hint_prod]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
      dsimp only
      have hψinv : (𝓕⁻ ψ) ξ = ∫ x : Space 3, ψ x * ePhase (inner ℝ x ξ) := by
        have h := invFourierTransform_eq_fourierInv_3d (fun x => ψ x) ξ
        rw [← SchwartzMap.fourierInv_coe] at h
        simpa [invFourierTransform, real_inner_comm] using h.symm
      rw [hψinv, ← integral_mul_const]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => by ring)
    have hint1 : Integrable (fun x : Space 3 => φ x • invFourierTransform g x) volume :=
      (hφ_smooth.continuous.smul hcont_inv).integrable_of_hasCompactSupport hφ_cpt.smul_right
    have hint2 : Integrable (fun x : Space 3 => φ x • H x) volume := by
      have hlocH : LocallyIntegrable H volume := (Lp.memLp H_Lp).locallyIntegrable (by norm_num)
      obtain ⟨M, hM⟩ := hφ_cpt.exists_bound_of_continuous hφ_smooth.continuous
      have hsupp : Function.support (fun x => φ x • H x) ⊆ tsupport φ := by
        intro x hx
        apply subset_tsupport φ
        intro h0
        exact hx (by simp [h0])
      refine (integrableOn_iff_integrable_of_support_subset hsupp).mp ?_
      have hH_on : IntegrableOn H (tsupport φ) volume :=
        hlocH.integrableOn_isCompact hφ_cpt.isCompact
      exact (hH_on.norm.const_mul (max M 0)).mono'
        (hφ_smooth.continuous.aestronglyMeasurable.restrict.smul (Lp.aestronglyMeasurable _).restrict)
        (Filter.Eventually.of_forall fun x => by
          rw [norm_smul]
          exact mul_le_mul_of_nonneg_right (le_trans (hM x) (le_max_left _ _)) (norm_nonneg _))
    have hsub_eq : (fun x : Space 3 => φ x • (invFourierTransform g x - H x)) =
        fun x => φ x • invFourierTransform g x - φ x • H x := by
      ext x; rw [smul_sub]
    rw [hsub_eq, integral_sub hint1 hint2, h2, h1, sub_self]
  filter_upwards [hzero] with x hx
  exact sub_eq_zero.mp hx

private lemma invFourierTransform_eLpNorm_two_3d (g : Space 3 → ℂ)
    (hg1 : Integrable g volume) (hg2 : MemLp g 2 volume) :
    eLpNorm (invFourierTransform g) 2 volume = eLpNorm g 2 volume := by
  have hae := invFourierTransform_ae_eq_L2_3d g hg1 hg2
  rw [eLpNorm_congr_ae hae]
  have h1 : eLpNorm ((𝓕⁻ (hg2.toLp g) : Lp ℂ 2 volume) : Space 3 → ℂ) 2 volume =
      ENNReal.ofReal ‖(𝓕⁻ (hg2.toLp g) : Lp ℂ 2 volume)‖ := by
    rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
  have h2 : ‖(𝓕⁻ (hg2.toLp g) : Lp ℂ 2 volume)‖ = ‖hg2.toLp g‖ :=
    (Lp.fourierTransformₗᵢ (Space 3) ℂ).symm.norm_map (hg2.toLp g)
  have h3 : ENNReal.ofReal ‖hg2.toLp g‖ = eLpNorm g 2 volume := by
    rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _),
      eLpNorm_congr_ae hg2.coeFn_toLp]
  rw [h1, h2, h3]

private lemma fourier1D_eq_fourier (f : ℝ → ℂ) (ρ : ℝ) :
    (∫ t : ℝ, f t * ePhase (-(t * ρ))) = 𝓕 f ρ := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  unfold ePhase
  simp only [smul_eq_mul]
  rw [mul_comm _ (f t)]
  refine congr_arg (fun z : ℂ => f t * Complex.exp z) ?_
  push_cast
  ring

private lemma fourier1D_ae_eq_L2 (f : ℝ → ℂ)
    (hf1 : Integrable f volume) (hf2 : MemLp f 2 volume) :
    (fun ρ : ℝ => ∫ t : ℝ, f t * ePhase (-(t * ρ))) =ᵐ[volume]
      ((𝓕 (hf2.toLp f) : Lp ℂ 2 volume) : ℝ → ℂ) := by
  let H_Lp : Lp ℂ 2 volume := 𝓕 (hf2.toLp f)
  let H : ℝ → ℂ := (H_Lp : ℝ → ℂ)
  have hfeq : (fun ρ : ℝ => ∫ t : ℝ, f t * ePhase (-(t * ρ))) = 𝓕 f :=
    funext (fourier1D_eq_fourier f)
  have hcont_f : Continuous (fun ρ : ℝ => ∫ t : ℝ, f t * ePhase (-(t * ρ))) := by
    rw [hfeq]
    have hcont_bilin : Continuous (fun p : ℝ × ℝ => ((innerₗ ℝ) p.1) p.2) :=
      continuous_inner
    exact VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar hcont_bilin hf1
  have hloc_diff : LocallyIntegrable
      (fun ρ => (∫ t : ℝ, f t * ePhase (-(t * ρ))) - H ρ) volume :=
    hcont_f.locallyIntegrable.sub ((Lp.memLp H_Lp).locallyIntegrable (by norm_num))
  have hzero : (fun ρ => (∫ t : ℝ, f t * ePhase (-(t * ρ))) - H ρ) =ᵐ[volume] 0 := by
    refine ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc_diff ?_
    intro φ hφ_smooth hφ_cpt
    let ψ : SchwartzMap ℝ ℂ :=
      (hφ_cpt.comp_left (g := Complex.ofRealCLM) rfl).toSchwartzMap
        (Complex.ofRealCLM.contDiff.comp hφ_smooth)
    have hψ_apply : ∀ ρ : ℝ, ψ ρ = (φ ρ : ℂ) := fun _ => rfl
    have h1 : ∫ ρ : ℝ, φ ρ • H ρ = ∫ t : ℝ, (𝓕 ψ) t * f t := by
      have htd : (Lp.toTemperedDistributionCLM ℂ volume 2 H_Lp) ψ =
          ∫ ρ : ℝ, ψ ρ • H ρ := by
        simp [H]
      have htd2 : (Lp.toTemperedDistributionCLM ℂ volume 2 H_Lp) ψ =
          (Lp.toTemperedDistributionCLM ℂ volume 2 (hf2.toLp f)) (𝓕 ψ) := by
        change ((𝓕 (hf2.toLp f) : Lp ℂ 2 volume) : TemperedDistribution ℝ ℂ) ψ = _
        rw [← Lp.fourier_toTemperedDistribution_eq]
        rfl
      have htd3 : (Lp.toTemperedDistributionCLM ℂ volume 2 (hf2.toLp f)) (𝓕 ψ) =
          ∫ t : ℝ, (𝓕 ψ) t * f t := by
        simp only [Lp.toTemperedDistributionCLM_apply, Lp.toTemperedDistribution_apply]
        refine integral_congr_ae ?_
        filter_upwards [hf2.coeFn_toLp] with t ht
        simp [smul_eq_mul, ht]
      have hsmul : ∀ ρ : ℝ, φ ρ • H ρ = ψ ρ • H ρ := fun ρ => by
        rw [hψ_apply, Complex.real_smul, smul_eq_mul]
      simp_rw [hsmul]
      rw [← htd, htd2, htd3]
    have h2 : ∫ ρ : ℝ, φ ρ • (∫ t : ℝ, f t * ePhase (-(t * ρ))) = ∫ t : ℝ, (𝓕 ψ) t * f t := by
      have hsmul : ∀ ρ : ℝ, φ ρ • (∫ t : ℝ, f t * ePhase (-(t * ρ))) =
          ∫ t : ℝ, ψ ρ * f t * ePhase (-(t * ρ)) := by
        intro ρ
        rw [Complex.real_smul, ← hψ_apply, ← integral_const_mul]
        refine integral_congr_ae (Filter.Eventually.of_forall fun t => by ring)
      simp_rw [hsmul]
      have hint_prod : Integrable (fun p : ℝ × ℝ =>
          ψ p.1 * f p.2 * ePhase (-(p.2 * p.1))) (volume.prod volume) := by
        have hmeas : AEStronglyMeasurable
            (fun p : ℝ × ℝ => ψ p.1 * f p.2 * ePhase (-(p.2 * p.1)))
            (volume.prod volume) := by
          have hm1 : AEStronglyMeasurable (fun p : ℝ × ℝ => ψ p.1) (volume.prod volume) :=
            ψ.continuous.aestronglyMeasurable.comp_fst
          have hm2 : AEStronglyMeasurable (fun p : ℝ × ℝ => f p.2) (volume.prod volume) :=
            hf1.aestronglyMeasurable.comp_snd
          have hm3 : Continuous (fun p : ℝ × ℝ => ePhase (-(p.2 * p.1))) :=
            continuous_ePhase.comp ((continuous_snd.mul continuous_fst).neg)
          exact (hm1.mul hm2).mul hm3.aestronglyMeasurable
        refine Integrable.mono' ((ψ.integrable (μ := volume)).norm.mul_prod hf1.norm) hmeas ?_
        refine Filter.Eventually.of_forall fun p => ?_
        simp [ePhase_norm]
      rw [integral_integral_swap hint_prod]
      refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
      dsimp only
      have hψf : (𝓕 ψ) t = ∫ ρ : ℝ, ψ ρ * ePhase (-(ρ * t)) :=
        (fourier1D_eq_fourier (fun ρ => ψ ρ) t).symm
      rw [hψf, ← integral_mul_const]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ρ => ?_)
      dsimp only
      rw [mul_comm t ρ]
      ring
    have hint1 : Integrable (fun ρ : ℝ => φ ρ • (∫ t : ℝ, f t * ePhase (-(t * ρ)))) volume :=
      (hφ_smooth.continuous.smul hcont_f).integrable_of_hasCompactSupport hφ_cpt.smul_right
    have hint2 : Integrable (fun ρ : ℝ => φ ρ • H ρ) volume := by
      have hlocH : LocallyIntegrable H volume := (Lp.memLp H_Lp).locallyIntegrable (by norm_num)
      obtain ⟨M, hM⟩ := hφ_cpt.exists_bound_of_continuous hφ_smooth.continuous
      have hsupp : Function.support (fun ρ => φ ρ • H ρ) ⊆ tsupport φ := by
        intro ρ hρ
        apply subset_tsupport φ
        intro h0
        exact hρ (by simp [h0])
      refine (integrableOn_iff_integrable_of_support_subset hsupp).mp ?_
      have hH_on : IntegrableOn H (tsupport φ) volume :=
        hlocH.integrableOn_isCompact hφ_cpt.isCompact
      exact (hH_on.norm.const_mul (max M 0)).mono'
        (hφ_smooth.continuous.aestronglyMeasurable.restrict.smul (Lp.aestronglyMeasurable _).restrict)
        (Filter.Eventually.of_forall fun ρ => by
          rw [norm_smul]
          exact mul_le_mul_of_nonneg_right (le_trans (hM ρ) (le_max_left _ _)) (norm_nonneg _))
    have hsub_eq : (fun ρ : ℝ => φ ρ • ((∫ t : ℝ, f t * ePhase (-(t * ρ))) - H ρ)) =
        fun ρ => φ ρ • (∫ t : ℝ, f t * ePhase (-(t * ρ))) - φ ρ • H ρ := by
      ext ρ; rw [smul_sub]
    rw [hsub_eq, integral_sub hint1 hint2, h2, h1, sub_self]
  filter_upwards [hzero] with ρ hρ
  exact sub_eq_zero.mp hρ

private lemma fourier1D_eLpNorm_two (f : ℝ → ℂ)
    (hf1 : Integrable f volume) (hf2 : MemLp f 2 volume) :
    eLpNorm (fun ρ : ℝ => ∫ t : ℝ, f t * ePhase (-(t * ρ))) 2 volume = eLpNorm f 2 volume := by
  have hae := fourier1D_ae_eq_L2 f hf1 hf2
  rw [eLpNorm_congr_ae hae]
  have h1 : eLpNorm ((𝓕 (hf2.toLp f) : Lp ℂ 2 volume) : ℝ → ℂ) 2 volume =
      ENNReal.ofReal ‖(𝓕 (hf2.toLp f) : Lp ℂ 2 volume)‖ := by
    rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
  have h2 : ‖(𝓕 (hf2.toLp f) : Lp ℂ 2 volume)‖ = ‖hf2.toLp f‖ :=
    Lp.norm_fourier_eq (hf2.toLp f)
  have h3 : ENNReal.ofReal ‖hf2.toLp f‖ = eLpNorm f 2 volume := by
    rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _),
      eLpNorm_congr_ae hf2.coeFn_toLp]
  rw [h1, h2, h3]

/-- Exact polar `L^2` isometry `‖ℛ g‖_{L²(ℝ³)} = ‖g‖_{L²(𝕊² × ℝ)}` (Section 6.1). -/
private lemma polar_eLpNorm_two_eq
    (g : Metric.sphere (0 : Space 3) 1 × ℝ → ℂ)
    (hg_pos : ∀ ω_sph ρ, ρ ≤ 0 → g (ω_sph, ρ) = 0)
    (hg_meas : Measurable g)
    (h1 : Integrable (polarToFreq g) volume)
    (h2 : MemLp (polarToFreq g) 2 volume) :
    eLpNorm (polarInvFourier g) 2 volume =
      eLpNorm g 2 ((volume : Measure (Space 3)).toSphere.prod volume) := by
  unfold polarInvFourier
  rw [invFourierTransform_eLpNorm_two_3d (polarToFreq g) h1 h2]
  have hp0 : (2 : ℝ≥0∞) ≠ 0 := by norm_num
  have hptop : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop h2.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop hg_meas.aestronglyMeasurable]
  congr 1
  simp only [ENNReal.toReal_ofNat]
  have hcompl : ({(0 : Space 3)}ᶜ : Set (Space 3)) =ᵐ[volume] Set.univ := by
    rw [ae_eq_univ]
    simp [measure_singleton]
  have hstep1 : (∫⁻ ξ : Space 3, ‖polarToFreq g ξ‖ₑ ^ (2 : ℝ)) =
      ∫⁻ ξ in ({(0 : Space 3)}ᶜ : Set (Space 3)), ‖polarToFreq g ξ‖ₑ ^ (2 : ℝ) := by
    rw [← setLIntegral_univ, setLIntegral_congr hcompl.symm]
  have hstep2 : (∫⁻ ξ in ({(0 : Space 3)}ᶜ : Set (Space 3)), ‖polarToFreq g ξ‖ₑ ^ (2 : ℝ)) =
      ∫⁻ ξ : ({(0 : Space 3)}ᶜ : Set (Space 3)), ‖polarToFreq g ξ.1‖ₑ ^ (2 : ℝ)
        ∂((volume : Measure (Space 3)).comap Subtype.val) :=
    (lintegral_subtype_comap (measurableSet_singleton (0 : Space 3)).compl _).symm
  let e := homeomorphUnitSphereProd (Space 3)
  have hmp : MeasurePreserving e
      ((volume : Measure (Space 3)).comap Subtype.val)
      ((volume : Measure (Space 3)).toSphere.prod (Measure.volumeIoiPow 2)) := by
    simpa [finrank_euclideanSpace_fin] using
      Measure.measurePreserving_homeomorphUnitSphereProd
        (E := Space 3) (μ := (volume : Measure (Space 3)))
  have hstep3 := hmp.lintegral_comp_emb e.measurableEmbedding
    (fun p => ‖polarToFreq g (e.symm p).1‖ₑ ^ (2 : ℝ))
  have hstep4 :
      (∫⁻ ξ : ({(0 : Space 3)}ᶜ : Set (Space 3)), ‖polarToFreq g (e.symm (e ξ)).1‖ₑ ^ (2 : ℝ)
        ∂((volume : Measure (Space 3)).comap Subtype.val)) =
      ∫⁻ ξ : ({(0 : Space 3)}ᶜ : Set (Space 3)), ‖polarToFreq g ξ.1‖ₑ ^ (2 : ℝ)
        ∂((volume : Measure (Space 3)).comap Subtype.val) := by
    congr 1; ext ξ; rw [e.symm_apply_apply]
  rw [hstep1, hstep2, ← hstep4, hstep3]
  have hmeas_p : AEMeasurable
      (fun p : Metric.sphere (0 : Space 3) 1 × Ioi (0 : ℝ) =>
        ‖polarToFreq g (e.symm p).1‖ₑ ^ (2 : ℝ))
      ((volume : Measure (Space 3)).toSphere.prod (Measure.volumeIoiPow 2)) := by
    have hqmp_val : QuasiMeasurePreserving
        (Subtype.val : ({(0 : Space 3)}ᶜ : Set (Space 3)) → Space 3)
        ((volume : Measure (Space 3)).comap Subtype.val) volume := by
      refine ⟨measurable_subtypeVal.aemeasurable, Measure.AbsolutelyContinuous.mk fun s hs hs0 => ?_⟩
      rw [Measure.map_apply measurable_subtypeVal hs,
        Measure.comap_apply Subtype.val Subtype.val_injective
          (fun t ht => (MeasurableEmbedding.subtypeVal
            (measurableSet_singleton (0 : Space 3)).compl).measurableSet_image.2 ht)
          volume (measurable_subtypeVal hs)]
      exact measure_mono_null (Set.image_preimage_subset Subtype.val s) hs0
    have hcomp : AEMeasurable (fun ξ : ({(0 : Space 3)}ᶜ : Set (Space 3)) =>
        ‖polarToFreq g ξ.1‖ₑ ^ (2 : ℝ))
        ((volume : Measure (Space 3)).comap Subtype.val) :=
      (h2.aestronglyMeasurable.eNorm.pow_const (2 : ℝ)).comp_quasiMeasurePreserving hqmp_val
    have he_inv : MeasurePreserving e.toMeasurableEquiv.symm
        ((volume : Measure (Space 3)).toSphere.prod (Measure.volumeIoiPow 2))
        ((volume : Measure (Space 3)).comap Subtype.val) :=
      hmp.symm e.toMeasurableEquiv
    exact hcomp.comp_quasiMeasurePreserving he_inv.quasiMeasurePreserving
  rw [lintegral_prod _ hmeas_p]
  have hmeas_g : AEMeasurable
      (fun p : Metric.sphere (0 : Space 3) 1 × ℝ => ‖g p‖ₑ ^ (2 : ℝ))
      ((volume : Measure (Space 3)).toSphere.prod volume) :=
    hg_meas.aestronglyMeasurable.eNorm.pow_const (2 : ℝ)
  rw [lintegral_prod _ hmeas_g]
  refine lintegral_congr fun ω_sph => ?_
  have hpt_eq : (fun ρ : Ioi (0 : ℝ) => ‖polarToFreq g (e.symm (ω_sph, ρ)).1‖ₑ ^ (2 : ℝ)) =
      fun ρ : Ioi (0 : ℝ) => ENNReal.ofReal ((ρ.1⁻¹) ^ 2) * ‖g (ω_sph, ρ.1)‖ₑ ^ (2 : ℝ) := by
    ext ⟨ρ, hρ⟩
    have hρ_pos : 0 < ρ := hρ
    have hsymm : (e.symm (ω_sph, ⟨ρ, hρ⟩)).1 = ρ • (ω_sph : Space 3) := by
      simp [e, homeomorphUnitSphereProd_symm_apply_coe]
    have hnorm : ‖ρ • (ω_sph : Space 3)‖ = ρ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hρ_pos,
        mem_sphere_zero_iff_norm.mp ω_sph.2, mul_one]
    simp only [polarToFreq, hsymm, hnorm, hρ_pos.ne', ↓reduceDIte]
    have hpt : (⟨ρ⁻¹ • (ρ • (ω_sph : Space 3)), by
        rw [smul_smul, inv_mul_cancel₀ hρ_pos.ne', one_smul]; exact ω_sph.2⟩ :
        Metric.sphere (0 : Space 3) 1) = ω_sph := by
      apply Subtype.ext
      change ρ⁻¹ • (ρ • (ω_sph : Space 3)) = (ω_sph : Space 3)
      rw [smul_smul, inv_mul_cancel₀ hρ_pos.ne', one_smul]
    rw [hpt, eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1
    rw [← ofReal_norm, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ_pos,
      ENNReal.ofReal_rpow_of_nonneg (inv_nonneg.2 hρ_pos.le) (by norm_num : (0 : ℝ) ≤ 2),
      Real.rpow_two]
  rw [hpt_eq]
  have hmeas_slice : Measurable (fun ρ : Ioi (0 : ℝ) =>
      ENNReal.ofReal ((ρ.1⁻¹) ^ 2) * ‖g (ω_sph, ρ.1)‖ₑ ^ (2 : ℝ)) := by
    refine Measurable.mul (by fun_prop) ?_
    have hg_slice : Measurable (fun ρ : Ioi (0 : ℝ) => g (ω_sph, ρ.1)) :=
      hg_meas.comp (measurable_const.prodMk measurable_subtypeVal)
    exact hg_slice.eNorm.pow_const (2 : ℝ)
  rw [Measure.volumeIoiPow, lintegral_withDensity_eq_lintegral_mul _
    (by fun_prop : Measurable (fun ρ : Ioi (0 : ℝ) => ENNReal.ofReal (ρ.1 ^ 2)))
    hmeas_slice]
  have hsimp : (fun ρ : Ioi (0 : ℝ) =>
      ((fun r : Ioi (0 : ℝ) => ENNReal.ofReal (r.1 ^ 2)) *
        fun y : Ioi (0 : ℝ) => ENNReal.ofReal ((y.1⁻¹) ^ 2) * ‖g (ω_sph, y.1)‖ₑ ^ (2 : ℝ)) ρ) =
      fun ρ : Ioi (0 : ℝ) => ‖g (ω_sph, ρ.1)‖ₑ ^ (2 : ℝ) := by
    ext ⟨ρ, hρ⟩
    have hρ_pos : 0 < ρ := hρ
    simp only [Pi.mul_apply, ← mul_assoc]
    have hcancel : ENNReal.ofReal (ρ ^ 2) * ENNReal.ofReal ((ρ⁻¹) ^ 2) = 1 := by
      rw [← ENNReal.ofReal_mul (sq_nonneg ρ), inv_pow,
        mul_inv_cancel₀ (pow_ne_zero 2 hρ_pos.ne'), ENNReal.ofReal_one]
    rw [hcancel, one_mul]
  rw [hsimp]
  have hsub_ioi : (∫⁻ ρ : Ioi (0 : ℝ), ‖g (ω_sph, ρ.1)‖ₑ ^ (2 : ℝ)
      ∂((volume : Measure ℝ).comap Subtype.val)) =
      ∫⁻ ρ in Ioi (0 : ℝ), ‖g (ω_sph, ρ)‖ₑ ^ (2 : ℝ) :=
    lintegral_subtype_comap measurableSet_Ioi (fun ρ => ‖g (ω_sph, ρ)‖ₑ ^ (2 : ℝ))
  rw [hsub_ioi]
  have huniv : (Set.univ : Set ℝ) = Ioi (0 : ℝ) ∪ Iic (0 : ℝ) := by
    ext ρ; simp
  conv_rhs => rw [← setLIntegral_univ, huniv]
  rw [lintegral_union measurableSet_Iic (Ioi_disjoint_Iic le_rfl)]
  have hzero : ∫⁻ ρ in Iic (0 : ℝ), ‖g (ω_sph, ρ)‖ₑ ^ (2 : ℝ) = 0 := by
    refine setLIntegral_eq_zero measurableSet_Iic ?_
    intro ρ hρ
    dsimp only
    rw [hg_pos ω_sph ρ hρ]
    simp
  rw [hzero, add_zero]

/-- Exact radial Plancherel identity on each cube `Q ⊆ S_L` (Section 6.4):
`‖∑_{P ∈ Q} g_P[a_P χ β_P]‖_{L²(dσ dρ)} = 2 L · ‖H_Q(φ_χ, β)‖_{L²(dσ dt)}`. -/
private lemma polar_L2_cube_eq_flattened
    (χ : ℝ → ℂ)
    (hχ_smooth : ContDiff ℝ (∞ : WithTop ℕ∞) χ)
    (_hχ_supp : HasCompactSupport χ)
    (φ : SchwartzMap ℝ ℂ)
    (hφ_ft : ∀ ρ : ℝ, (∫ t : ℝ, φ t * ePhase (-(t * ρ))) = χ ρ)
    (L : ℝ) (hL : 0 < L)
    (Q : Finset (Param 3)) (a : Param 3 → ℂ)
    (β : Param 3 → Space 3 → ℂ) (hβ : ∀ P ∈ Q, Continuous (β P)) :
    eLpNorm (fun p : Metric.sphere (0 : Space 3) 1 × ℝ =>
        ∑ P ∈ Q, polarDensity P (fun ρ u => a P * χ ρ * β P u) p)
      2 ((volume : Measure (Space 3)).toSphere.prod volume) =
    ENNReal.ofReal (2 * L) *
      eLpNorm (flattenedWaveSum Q (fun P => ((P.2 / (2 * L) : ℝ) : ℂ) * a P) (fun t => φ t) β)
        2 ((volume : Measure (Space 3)).toSphere.prod volume) := by
  let a_norm : Param 3 → ℂ := fun P => ((P.2 / (2 * L) : ℝ) : ℂ) * a P
  have hp0 : (2 : ℝ≥0∞) ≠ 0 := by norm_num
  have hptop : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have hcont_lhs : Continuous (fun p : Metric.sphere (0 : Space 3) 1 × ℝ =>
      ∑ P ∈ Q, polarDensity P (fun ρ u => a P * χ ρ * β P u) p) := by
    refine continuous_finsetSum Q fun P hP => ?_
    unfold polarDensity
    refine (continuous_const.mul (continuous_ePhase.comp ?_)).mul ?_
    · unfold piProj
      exact (continuous_snd.mul
        (continuous_const.add (continuous_const.inner (continuous_subtypeVal.comp continuous_fst)))).neg
    · exact (continuous_const.mul (hχ_smooth.continuous.comp continuous_snd)).mul
        ((hβ P hP).comp (continuous_subtypeVal.comp continuous_fst))
  have hcont_rhs : Continuous (flattenedWaveSum Q a_norm (fun t => φ t) β) := by
    unfold flattenedWaveSum
    refine continuous_finsetSum Q fun P hP => ?_
    refine (continuous_const.mul ((hβ P hP).comp (continuous_subtypeVal.comp continuous_fst))).mul ?_
    refine φ.continuous.comp ?_
    unfold piProj
    exact continuous_snd.sub
      (continuous_const.add (continuous_const.inner (continuous_subtypeVal.comp continuous_fst)))
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop hcont_lhs.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop hcont_rhs.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat]
  have h2L_pos : 0 < 2 * L := by linarith
  have hpull : ENNReal.ofReal (2 * L) = (ENNReal.ofReal ((2 * L) ^ 2)) ^ (1 / (2 : ℝ)) := by
    rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg (2 * L)) (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    congr 1
    rw [← Real.rpow_two, ← Real.rpow_mul h2L_pos.le]
    norm_num
  rw [hpull, ← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  congr 1
  rw [lintegral_prod _ (hcont_lhs.aestronglyMeasurable.eNorm.pow_const (2 : ℝ)),
    lintegral_prod _ (hcont_rhs.aestronglyMeasurable.eNorm.pow_const (2 : ℝ)),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun ω_sph => ?_
  let f : ℝ → ℂ := fun t => flattenedWaveSum Q a_norm (fun s => φ s) β (ω_sph, t)
  have hf1 : Integrable f volume := by
    dsimp [f, flattenedWaveSum]
    refine integrable_finsetSum Q fun P _ => ?_
    exact ((φ.integrable (μ := volume)).comp_sub_right (piProj (ω_sph : Space 3) P)).const_mul _
  have hf2 : MemLp f 2 volume := by
    have hfun : f = ∑ P ∈ Q, fun t : ℝ =>
        a_norm P * β P (ω_sph : Space 3) * φ (t - piProj (ω_sph : Space 3) P) := by
      ext t
      simp [f, flattenedWaveSum]
    rw [hfun]
    refine Finset.induction_on Q (by simp [MemLp.zero]) ?_
    intro P s hPs ih
    rw [Finset.sum_insert hPs]
    refine MemLp.add ?_ ih
    have hmp : MeasurePreserving (fun t : ℝ => t - piProj (ω_sph : Space 3) P) volume volume :=
      measurePreserving_sub_right volume (piProj (ω_sph : Space 3) P)
    exact ((φ.memLp 2 (by norm_num) volume).comp_measurePreserving hmp).const_mul _
  have hft_eq : ∀ ρ : ℝ,
      (∑ P ∈ Q, polarDensity P (fun r u => a P * χ r * β P u) (ω_sph, ρ)) =
      ((2 * L : ℝ) : ℂ) * (∫ t : ℝ, f t * ePhase (-(t * ρ))) := by
    intro ρ
    have hint_term : ∀ P ∈ Q,
        Integrable (fun t : ℝ =>
          (a_norm P * β P (ω_sph : Space 3) * φ (t - piProj (ω_sph : Space 3) P)) *
            ePhase (-(t * ρ))) volume := by
      intro P _
      have h1 : Integrable (fun t : ℝ =>
          a_norm P * β P (ω_sph : Space 3) * φ (t - piProj (ω_sph : Space 3) P)) volume :=
        ((φ.integrable (μ := volume)).comp_sub_right (piProj (ω_sph : Space 3) P)).const_mul _
      refine h1.norm.mono' (h1.aestronglyMeasurable.mul
        (continuous_ePhase.comp ((continuous_id.mul continuous_const).neg)).aestronglyMeasurable) ?_
      refine Filter.Eventually.of_forall fun t => ?_
      simp [ePhase_norm]
    have hsum_int : (∫ t : ℝ, f t * ePhase (-(t * ρ))) =
        ∑ P ∈ Q, ∫ t : ℝ, (a_norm P * β P (ω_sph : Space 3) *
          φ (t - piProj (ω_sph : Space 3) P)) * ePhase (-(t * ρ)) := by
      have hrew : (fun t : ℝ => f t * ePhase (-(t * ρ))) =
          fun t => ∑ P ∈ Q, (a_norm P * β P (ω_sph : Space 3) *
            φ (t - piProj (ω_sph : Space 3) P)) * ePhase (-(t * ρ)) := by
        ext t
        dsimp [f, flattenedWaveSum]
        rw [Finset.sum_mul]
      rw [hrew, integral_finsetSum Q hint_term]
    rw [hsum_int, Finset.mul_sum]
    refine Finset.sum_congr rfl fun P _ => ?_
    let c : ℝ := piProj (ω_sph : Space 3) P
    have hsub : (∫ t : ℝ, (a_norm P * β P (ω_sph : Space 3) * φ (t - c)) * ePhase (-(t * ρ))) =
        a_norm P * β P (ω_sph : Space 3) * ePhase (-(ρ * c)) * χ ρ := by
      have h1 : (fun t : ℝ => (a_norm P * β P (ω_sph : Space 3) * φ (t - c)) * ePhase (-(t * ρ))) =
          fun t => (a_norm P * β P (ω_sph : Space 3)) * (φ (t - c) * ePhase (-(t * ρ))) := by
        ext t; ring
      rw [h1, integral_const_mul]
      have h2 : (∫ t : ℝ, φ (t - c) * ePhase (-(t * ρ))) =
          ePhase (-(ρ * c)) * (∫ s : ℝ, φ s * ePhase (-(s * ρ))) := by
        have h3 : (∫ t : ℝ, φ (t - c) * ePhase (-(t * ρ))) =
            ∫ s : ℝ, φ s * ePhase (-((s + c) * ρ)) := by
          have heq : (fun t : ℝ => φ (t - c) * ePhase (-(t * ρ))) =
              fun t => φ (t - c) * ePhase (-((t - c + c) * ρ)) := by
            ext t; simp [sub_add_cancel]
          rw [heq]
          exact integral_sub_right_eq_self (fun s : ℝ => φ s * ePhase (-((s + c) * ρ))) c
        rw [h3]
        have h4 : (fun s : ℝ => φ s * ePhase (-((s + c) * ρ))) =
            fun s => ePhase (-(ρ * c)) * (φ s * ePhase (-(s * ρ))) := by
          ext s
          have hp : -((s + c) * ρ) = -(ρ * c) + -(s * ρ) := by ring
          rw [hp, ePhase_add]
          ring
        rw [h4, integral_const_mul]
      rw [h2, hφ_ft ρ]
      ring
    rw [hsub]
    unfold polarDensity
    dsimp [a_norm, c]
    have hcancel : ((2 * L : ℝ) : ℂ) * ((P.2 / (2 * L) : ℝ) : ℂ) = ((P.2 : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, mul_div_cancel₀ P.2 h2L_pos.ne']
    calc
      ((P.2 : ℝ) : ℂ) * ePhase (-(ρ * piProj (ω_sph : Space 3) P)) *
          (a P * χ ρ * β P (ω_sph : Space 3))
        = (((2 * L : ℝ) : ℂ) * ((P.2 / (2 * L) : ℝ) : ℂ)) *
            ePhase (-(ρ * piProj (ω_sph : Space 3) P)) *
            (a P * χ ρ * β P (ω_sph : Space 3)) := by rw [hcancel]
      _ = ((2 * L : ℝ) : ℂ) *
            (((P.2 / (2 * L) : ℝ) : ℂ) * a P * β P (ω_sph : Space 3) *
              ePhase (-(ρ * piProj (ω_sph : Space 3) P)) * χ ρ) := by ring
  have hpl := fourier1D_eLpNorm_two f hf1 hf2
  have hft_meas : AEStronglyMeasurable (fun ρ : ℝ => ∫ t : ℝ, f t * ePhase (-(t * ρ))) volume := by
    have hfeq : (fun ρ : ℝ => ∫ t : ℝ, f t * ePhase (-(t * ρ))) = 𝓕 f :=
      funext (fourier1D_eq_fourier f)
    rw [hfeq]
    have hcont_bilin : Continuous (fun p : ℝ × ℝ => ((innerₗ ℝ) p.1) p.2) :=
      continuous_inner
    exact (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar hcont_bilin hf1).aestronglyMeasurable
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop hft_meas,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop hf2.aestronglyMeasurable] at hpl
  simp only [ENNReal.toReal_ofNat] at hpl
  have hpl_sq : (∫⁻ ρ : ℝ, ‖∫ t : ℝ, f t * ePhase (-(t * ρ))‖ₑ ^ (2 : ℝ)) =
      ∫⁻ t : ℝ, ‖f t‖ₑ ^ (2 : ℝ) := by
    have hsq := congr_arg (fun z : ℝ≥0∞ => z ^ (2 : ℝ)) hpl
    rwa [← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      (by norm_num : (1 : ℝ) / 2 * 2 = 1), ENNReal.rpow_one, ENNReal.rpow_one] at hsq
  calc
    (∫⁻ ρ : ℝ, ‖∑ P ∈ Q, polarDensity P (fun r u => a P * χ r * β P u) (ω_sph, ρ)‖ₑ ^ (2 : ℝ))
      = ∫⁻ ρ : ℝ, ENNReal.ofReal ((2 * L) ^ 2) *
          ‖∫ t : ℝ, f t * ePhase (-(t * ρ))‖ₑ ^ (2 : ℝ) := by
        refine lintegral_congr fun ρ => ?_
        rw [hft_eq ρ, eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
        congr 1
        rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h2L_pos,
          ENNReal.ofReal_rpow_of_nonneg h2L_pos.le (by norm_num : (0 : ℝ) ≤ 2),
          Real.rpow_two]
    _ = ENNReal.ofReal ((2 * L) ^ 2) *
          ∫⁻ ρ : ℝ, ‖∫ t : ℝ, f t * ePhase (-(t * ρ))‖ₑ ^ (2 : ℝ) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal ((2 * L) ^ 2) * ∫⁻ t : ℝ, ‖f t‖ₑ ^ (2 : ℝ) := by rw [hpl_sq]

/-- Single-atom `L^1(ℝ³)` bound `‖F_P^χ‖_{L¹} ≤ C P.2²` from already-proved
`StationaryPhase.lem_2_1_sigma_expansion` and `StationaryPhase.lem_2_2_FP_asymp`. -/
private lemma halfWaveAtom_L1_le
    (χ : ℝ → ℂ)
    (hχ_smooth : ContDiff ℝ (∞ : WithTop ℕ∞) χ)
    (hχ_supp : HasCompactSupport χ)
    (hχ_pos : tsupport χ ⊆ Ioi (0 : ℝ)) :
    ∃ C : ℝ, 0 < C ∧
      ∀ P : Param 3, 1 ≤ P.2 →
        eLpNorm (halfWaveAtom χ P) 1 volume ≤ ENNReal.ofReal (C * P.2 ^ 2) := by
  obtain ⟨c₀, C₀, hc₀, hc₀C₀, hχ_zero⟩ := exists_support_Icc_of_tsupport_Ioi χ hχ_supp hχ_pos
  have hSig := lem_2_1_sigma_expansion 3 (by omega)
  have hFP := lem_2_2_FP_asymp 3 (by omega) hSig χ hχ_smooth hχ_supp hχ_pos
  obtain ⟨C, hC_pos, hL1⟩ := hFP.2.2
  refine ⟨C, hC_pos, ?_⟩
  intro P hP
  have hbound := hL1 P hP
  have hexp : ((3 : ℕ) : ℝ) - 1 = (2 : ℝ) := by norm_num
  rw [hexp, Real.rpow_two] at hbound
  have hcont_atom : Continuous (halfWaveAtom χ P) := by
    unfold halfWaveAtom
    refine continuous_invFourierTransform_3d ?_
    let F : Space 3 → ℂ := fun ξ =>
      if ‖ξ‖ = 0 then 0
      else ((P.2 / ‖ξ‖) ^ sDecay 3 : ℝ) •
        (χ ‖ξ‖ * ePhase (-(‖ξ‖ * P.2 + inner ℝ P.1 ξ)))
    have hF_cont : Continuous F := by
      refine continuous_iff_continuousAt.2 fun ξ => ?_
      by_cases hξ : ‖ξ‖ < c₀
      · have hopen : IsOpen {η : Space 3 | ‖η‖ < c₀} := isOpen_lt continuous_norm continuous_const
        have hEq : F =ᶠ[nhds ξ] (fun _ => (0 : ℂ)) := by
          filter_upwards [hopen.mem_nhds hξ] with η hη
          by_cases h0 : ‖η‖ = 0
          · simp only [F, h0, ↓reduceIte]
          · have hnot : ‖η‖ ∉ Icc c₀ C₀ := fun h => not_lt_of_ge h.1 hη
            simp only [F, h0, ↓reduceIte, hχ_zero ‖η‖ hnot, zero_mul, smul_zero]
        exact continuousAt_const.congr hEq.symm
      · have hpos : 0 < ‖ξ‖ := lt_of_lt_of_le hc₀ (not_lt.1 hξ)
        have hopen : IsOpen {η : Space 3 | 0 < ‖η‖} := isOpen_lt continuous_const continuous_norm
        have hEq : F =ᶠ[nhds ξ] fun η =>
            ((P.2 / ‖η‖) ^ sDecay 3 : ℝ) • (χ ‖η‖ * ePhase (-(‖η‖ * P.2 + inner ℝ P.1 η))) := by
          filter_upwards [hopen.mem_nhds hpos] with η hη
          simp only [F, hη.ne', ↓reduceIte]
        have hc : ContinuousAt (fun η : Space 3 =>
            ((P.2 / ‖η‖) ^ sDecay 3 : ℝ) •
              (χ ‖η‖ * ePhase (-(‖η‖ * P.2 + inner ℝ P.1 η)))) ξ := by
          have h1 : ContinuousAt (fun η : Space 3 => ((P.2 / ‖η‖) ^ sDecay 3 : ℝ)) ξ := by
            simp only [sDecay_three, Real.rpow_one]
            exact continuousAt_const.div continuous_norm.continuousAt hpos.ne'
          have h2 : ContinuousAt (fun η : Space 3 => χ ‖η‖) ξ :=
            (hχ_smooth.continuous.comp continuous_norm).continuousAt
          have h3 : ContinuousAt (fun η : Space 3 => ePhase (-(‖η‖ * P.2 + inner ℝ P.1 η))) ξ :=
            (continuous_ePhase.comp (((continuous_norm.mul continuous_const).add
              (continuous_const.inner continuous_id)).neg)).continuousAt
          exact h1.smul (h2.mul h3)
        exact hc.congr hEq.symm
    have hF_supp : HasCompactSupport F := by
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Space 3) C₀) ?_
      intro ξ hξ
      simp only [Function.mem_support, ne_eq] at hξ
      rw [Metric.mem_closedBall, dist_zero_right]
      by_contra hgt
      push Not at hgt
      have h0 : ‖ξ‖ ≠ 0 := (lt_trans (lt_trans hc₀ hc₀C₀) hgt).ne'
      have hnot : ‖ξ‖ ∉ Icc c₀ C₀ := fun h => not_lt_of_ge h.2 hgt
      exact hξ (by simp only [F, h0, ↓reduceIte, hχ_zero ‖ξ‖ hnot, zero_mul, smul_zero])
    exact hF_cont.integrable_of_hasCompactSupport hF_supp
  rw [eLpNorm_one_eq_lintegral_eNorm hcont_atom.aestronglyMeasurable]
  have hpt : (fun x : Space 3 => ‖halfWaveAtom χ P x‖ₑ) =
      fun x => ENNReal.ofReal ‖halfWaveAtom χ P x‖ := by
    ext x
    exact (ofReal_norm (halfWaveAtom χ P x)).symm
  rw [hpt]
  exact hbound

/-! ### 5B. Proposition 6.3 Step 1: Radius Groups, Dyadic Chains, and Finite Probabilistic Grid Shift -/

/-- Radius group exponent sequence `n_0, n_1, ...` with `τ = 10⁻¹⁶` growth
(Section 6.3, Step 1). -/
private def grpExp (e0 : ℕ) : ℕ → ℕ
  | 0 => e0
  | l + 1 => grpExp e0 l + grpExp e0 l / (2 * 10 ^ 16) + 1

private lemma grpExp_lt_succ (e0 l : ℕ) : grpExp e0 l < grpExp e0 (l + 1) := by
  dsimp [grpExp]
  omega

private lemma grpExp_strictMono (e0 : ℕ) : StrictMono (grpExp e0) :=
  strictMono_nat_of_lt_succ (grpExp_lt_succ e0)

private lemma grpExp_ge_self (e0 l : ℕ) : e0 ≤ grpExp e0 l := by
  simpa [grpExp] using (grpExp_strictMono e0).monotone (Nat.zero_le l)

private lemma grpExp_ge_add (e0 l : ℕ) : e0 + l ≤ grpExp e0 l := by
  induction l with
  | zero => simp [grpExp]
  | succ n ih =>
    have hlt := grpExp_lt_succ e0 n
    omega

private lemma grpExp_step_tau {e0 : ℕ} (he0 : 2 * 10 ^ 16 ≤ e0) (l : ℕ) :
    grpExp e0 (l + 1) * (10 ^ 16 - 1) ≤ grpExp e0 l * 10 ^ 16 := by
  set n : ℕ := grpExp e0 l
  set D : ℕ := 10 ^ 16
  have hn : 2 * D ≤ n := le_trans he0 (grpExp_ge_self e0 l)
  set q : ℕ := n / (2 * D)
  have hq : 2 * D * q ≤ n := Nat.mul_div_le n (2 * D)
  have hD_pos : 1 ≤ D := by dsimp [D]; norm_num
  have hDq : D * (q + 1) ≤ n := by nlinarith
  change (n + q + 1) * (D - 1) ≤ n * D
  zify [hD_pos]
  nlinarith

/-- Number of color classes `b_color` so strictly later groups in the same class satisfy `R ≥ T^8`. -/
private def bColor : ℕ := 14 * 10 ^ 16 + 1

private lemma grpExp_color_sep (e0 l : ℕ) :
    8 * grpExp e0 (l + 1) ≤ grpExp e0 (l + bColor) := by
  set a : ℕ := grpExp e0 (l + 1)
  set D : ℕ := 2 * 10 ^ 16
  set d : ℕ := a / D + 1
  have hD_pos : 0 < D := by dsimp [D]; norm_num
  have hstep : ∀ m : ℕ, a + m * d ≤ grpExp e0 (l + 1 + m) := by
    intro m
    induction m with
    | zero => simp [a]
    | succ n ih =>
      have hge : a ≤ grpExp e0 (l + 1 + n) :=
        (grpExp_strictMono e0).monotone (by omega)
      have hdiv : a / D ≤ grpExp e0 (l + 1 + n) / D :=
        Nat.div_le_div_right hge
      have hrew : l + 1 + (n + 1) = (l + 1 + n) + 1 := by omega
      rw [hrew, grpExp]
      have hmul : a + (n + 1) * d = (a + n * d) + (a / D + 1) := by dsimp [d]; ring
      have hD_eq : 2 * 10 ^ 16 = D := rfl
      rw [hD_eq]
      linarith
  have hspec := hstep (14 * 10 ^ 16)
  have hrew : l + 1 + 14 * 10 ^ 16 = l + bColor := by unfold bColor; ring
  rw [hrew] at hspec
  have hdiv_bound : a ≤ D * d := by
    dsimp [d]
    exact le_of_lt (Nat.lt_mul_div_succ a hD_pos)
  have h7 : 7 * a ≤ 14 * 10 ^ 16 * d := by
    have hD7 : 7 * D = 14 * 10 ^ 16 := by show 7 * (2 * 10 ^ 16) = 14 * 10 ^ 16; ring
    nlinarith
  linarith

private lemma exists_grp_idx (e0 m : ℕ) (hm : e0 ≤ m) :
    ∃ l : ℕ, grpExp e0 l ≤ m ∧ m < grpExp e0 (l + 1) := by
  have hex : ∃ n : ℕ, m < grpExp e0 n := ⟨m + 1, lt_of_lt_of_le (by omega) (grpExp_ge_add e0 (m + 1))⟩
  let n := Nat.find hex
  have hn_lt : m < grpExp e0 n := Nat.find_spec hex
  have hn_pos : 0 < n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    rw [hn0, grpExp] at hn_lt
    omega
  refine ⟨n - 1, ?_, ?_⟩
  · have hpred : ¬ (m < grpExp e0 (n - 1)) := Nat.find_min hex (by omega)
    omega
  · rwa [Nat.sub_add_cancel hn_pos]

/-- Nested dyadic chain of exponents from `e_bot` up to `e_top` with step ratio
`H_j^{1 - 2γ} ≤ H_{j-1} ≤ H_j^{1 - γ/2}` (`γ = 10⁻⁹`). -/
private def buildChain (e_top : ℕ) : ℕ → ℕ → List ℕ
  | 0, cur => [cur, e_top]
  | fuel + 1, cur =>
    if cur + cur / 1000000000 ≥ e_top - e_top / 1000000000 then [cur, e_top]
    else cur :: buildChain e_top fuel (cur + cur / 1000000000)

private lemma buildChain_ne_nil (e_top fuel cur : ℕ) : buildChain e_top fuel cur ≠ [] := by
  cases fuel with
  | zero => simp [buildChain]
  | succ f =>
    dsimp [buildChain]
    split_ifs <;> simp

private lemma buildChain_head (e_top fuel cur : ℕ) :
    (buildChain e_top fuel cur).head (buildChain_ne_nil e_top fuel cur) = cur := by
  cases fuel with
  | zero => simp [buildChain]
  | succ f =>
    dsimp [buildChain]
    split_ifs <;> rfl

private lemma buildChain_getLast (e_top fuel cur : ℕ) :
    (buildChain e_top fuel cur).getLast (buildChain_ne_nil e_top fuel cur) = e_top := by
  induction fuel generalizing cur with
  | zero => simp [buildChain]
  | succ f ih =>
    dsimp [buildChain]
    split_ifs with h
    · simp
    · rw [List.getLast_cons (buildChain_ne_nil e_top f _)]
      exact ih _

/-- Every consecutive pair `(a, b)` in a valid dyadic chain satisfies the `γ = 10⁻⁹` step bounds
and `a ≥ 2 * 10¹⁸`. -/
private def IsValidChain (e_top : ℕ) : List ℕ → Prop
  | [] => False
  | [x] => x = e_top
  | a :: b :: rest =>
    2000000000000000000 ≤ a ∧
    a + 1000000000 ≤ b ∧
    a + a / 2000000000 ≤ b ∧
    b * 999999998 ≤ a * 1000000000 ∧
    b ≤ e_top ∧
    IsValidChain e_top (b :: rest)

private lemma buildChain_valid (e_top fuel cur : ℕ)
    (hcur : 2000000000000000000 ≤ cur)
    (hlt : cur < e_top - e_top / 1000000000)
    (hfuel : e_top - cur ≤ fuel) :
    IsValidChain e_top (buildChain e_top fuel cur) := by
  have hsym_step : ∀ (G Gm2 e c : ℕ), Gm2 + 2 = G →
      G * (c / G) ≤ c → G * (e / G) ≤ e → e - e / G ≤ c + c / G →
      e * Gm2 ≤ c * G := by
    intro G Gm2 e c hGm2 hcG heG hle
    have hG2 : 2 ≤ G := by omega
    have heq : e ≤ c + c / G + e / G := Nat.sub_le_iff_le_add.1 hle
    have h1 : G * e ≤ G * c + G * (c / G) + G * (e / G) := by
      calc G * e ≤ G * (c + c / G + e / G) := Nat.mul_le_mul_left G heq
        _ = G * c + G * (c / G) + G * (e / G) := by ring
    have h2 : G * e ≤ G * c + c + e := by omega
    have h3z : ((G : ℤ) - 1) * (e : ℤ) ≤ ((G : ℤ) + 1) * (c : ℤ) := by
      have h2z : (G : ℤ) * e ≤ G * c + c + e := by exact_mod_cast h2
      linarith
    have h4z : (e : ℤ) * (Gm2 : ℤ) * ((G : ℤ) + 1) ≤ (c : ℤ) * (G : ℤ) * ((G : ℤ) + 1) := by
      have hGm2z : (Gm2 : ℤ) + 2 = (G : ℤ) := by exact_mod_cast hGm2
      have hGz : (2 : ℤ) ≤ (G : ℤ) := by exact_mod_cast hG2
      have he0 : (0 : ℤ) ≤ (e : ℤ) := Nat.cast_nonneg e
      have hdiff : ((G : ℤ) - 1) * (e : ℤ) * (G : ℤ) - (e : ℤ) * (Gm2 : ℤ) * ((G : ℤ) + 1) =
          2 * (e : ℤ) := by
        have hsub : (Gm2 : ℤ) = (G : ℤ) - 2 := by linarith
        rw [hsub]; ring
      have hmid1 : (e : ℤ) * (Gm2 : ℤ) * ((G : ℤ) + 1) ≤ ((G : ℤ) - 1) * (e : ℤ) * (G : ℤ) := by
        linarith
      have hmid2 : ((G : ℤ) - 1) * (e : ℤ) * (G : ℤ) ≤ ((G : ℤ) + 1) * (c : ℤ) * (G : ℤ) :=
        mul_le_mul_of_nonneg_right h3z (by linarith)
      linarith
    have h5z : (e : ℤ) * (Gm2 : ℤ) ≤ (c : ℤ) * (G : ℤ) := by
      have hGp : (0 : ℤ) < (G : ℤ) + 1 := by omega
      nlinarith
    exact_mod_cast h5z
  have hsym_mid : ∀ (G Gm2 c : ℕ), Gm2 + 2 = G → G * (c / G) ≤ c →
      (c + c / G) * Gm2 ≤ c * G := by
    intro G Gm2 c hGm2 hcG
    have hGm2z : (Gm2 : ℤ) + 2 = (G : ℤ) := by exact_mod_cast hGm2
    have hcGz : (G : ℤ) * (c / G : ℕ) ≤ c := by exact_mod_cast hcG
    have hresz : ((c : ℤ) + (c / G : ℕ)) * (Gm2 : ℤ) ≤ (c : ℤ) * (G : ℤ) := by nlinarith
    exact_mod_cast hresz
  have hGm2_eq : 999999998 + 2 = 1000000000 := by norm_num
  induction fuel generalizing cur with
  | zero =>
    have : cur < e_top := lt_of_lt_of_le hlt (Nat.sub_le _ _)
    omega
  | succ f ih =>
    dsimp [buildChain]
    have hG : 0 < 1000000000 := by norm_num
    have hcurG : 1000000000 * (cur / 1000000000) ≤ cur := Nat.mul_div_le cur 1000000000
    have hcurG_ge : 1000000000 ≤ cur / 1000000000 := by
      rw [Nat.le_div_iff_mul_le hG]
      have hGsq : 1000000000 * 1000000000 ≤ 2000000000000000000 := by norm_num
      exact hGsq.trans hcur
    have hetG : 1000000000 * (e_top / 1000000000) ≤ e_top := Nat.mul_div_le e_top 1000000000
    split_ifs with h
    · have hcur_lt_et : cur < e_top := lt_of_lt_of_le hlt (Nat.sub_le _ _)
      have hdiv2 : cur / 2000000000 ≤ e_top / 1000000000 := by
        have h1 : cur / 2000000000 ≤ cur / 1000000000 :=
          Nat.div_le_div_left (by norm_num) hG
        have h2 : cur / 1000000000 ≤ e_top / 1000000000 := Nat.div_le_div_right hcur_lt_et.le
        exact h1.trans h2
      refine ⟨hcur, ?_, ?_, ?_, le_rfl, rfl⟩
      · have hq : 1000000000 ≤ e_top / 1000000000 :=
          hcurG_ge.trans (Nat.div_le_div_right hcur_lt_et.le)
        omega
      · omega
      · exact hsym_step 1000000000 999999998 e_top cur hGm2_eq hcurG hetG h
    · push Not at h
      set nxt : ℕ := cur + cur / 1000000000
      have hnext_ge : 2000000000000000000 ≤ nxt := by dsimp [nxt]; omega
      have hnext_step : cur + 1000000000 ≤ nxt := by dsimp [nxt]; omega
      have hnext_fuel : e_top - nxt ≤ f := by
        have hle_et : nxt ≤ e_top := le_trans (le_of_lt h) (Nat.sub_le _ _)
        omega
      have ih_res := ih nxt hnext_ge h hnext_fuel
      have hcons_head : buildChain e_top f nxt = nxt :: (buildChain e_top f nxt).tail := by
        cases hbc : buildChain e_top f nxt with
        | nil => exact (buildChain_ne_nil e_top f nxt hbc).elim
        | cons x xs =>
          have hx := buildChain_head e_top f nxt
          simp only [hbc, List.head_cons] at hx
          simp [hx]
      rw [hcons_head] at ih_res ⊢
      refine ⟨hcur, hnext_step, ?_, ?_, ?_, ih_res⟩
      · have h2 : cur / 2000000000 ≤ cur / 1000000000 :=
          Nat.div_le_div_left (by norm_num) hG
        dsimp [nxt]; omega
      · exact hsym_mid 1000000000 999999998 cur hGm2_eq hcurG
      · exact le_trans (le_of_lt h) (Nat.sub_le _ _)

/-- Geometric sum bound `∑_{a ∈ chain.dropLast} (2^a)^{-10⁻⁹} ≤ 2 * (2^{e_bot})^{-10⁻⁹}`
along any valid dyadic chain. -/
private lemma validChain_geom_sum_le (e_top : ℕ) :
    ∀ (L : List ℕ), IsValidChain e_top L →
      (L.dropLast.map (fun a : ℕ => ((2 : ℝ) ^ a) ^ (-(1 : ℝ) / 10 ^ 9))).sum ≤
        match L with
        | [] => 0
        | a :: _ => 2 * ((2 : ℝ) ^ a) ^ (-(1 : ℝ) / 10 ^ 9) := by
  intro L
  induction L with
  | nil =>
    intro hL
    exact hL.elim
  | cons a rest ih =>
    cases rest with
    | nil =>
      intro _
      simp only [List.dropLast_singleton, List.map_nil, List.sum_nil]
      positivity
    | cons b tail =>
      intro hvalid
      obtain ⟨_, hab_gap, _, _, _, htail_valid⟩ := hvalid
      have hih := ih htail_valid
      simp only [List.dropLast_cons_of_ne_nil (List.cons_ne_nil b tail),
        List.map_cons, List.sum_cons]
      have hratio : ((2 : ℝ) ^ b) ^ (-(1 : ℝ) / 10 ^ 9) ≤
          (1 / 2 : ℝ) * ((2 : ℝ) ^ a) ^ (-(1 : ℝ) / 10 ^ 9) := by
        have h2a : ((2 : ℝ) ^ a) ^ (-(1 : ℝ) / 10 ^ 9) = (2 : ℝ) ^ ((a : ℝ) * (-(1 : ℝ) / 10 ^ 9)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        have h2b : ((2 : ℝ) ^ b) ^ (-(1 : ℝ) / 10 ^ 9) = (2 : ℝ) ^ ((b : ℝ) * (-(1 : ℝ) / 10 ^ 9)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        rw [h2a, h2b]
        have hhalf : (1 / 2 : ℝ) * (2 : ℝ) ^ ((a : ℝ) * (-(1 : ℝ) / 10 ^ 9)) =
            (2 : ℝ) ^ (-1 + (a : ℝ) * (-(1 : ℝ) / 10 ^ 9)) := by
          rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_neg_one]
          ring
        rw [hhalf]
        refine Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) ?_
        have hgap_r : (a : ℝ) + (1000000000 : ℝ) ≤ (b : ℝ) := by
          exact_mod_cast hab_gap
        linarith
      linarith

/-- One-dimensional modular bad-shift counting lemma: for `H ∣ T_max`, at most
`(2 ⌈r⌉ + 3) * (T_max / H)` integer shifts `w ∈ Fin T_max` place `p` within `< r` of `w + H ℤ`. -/
private lemma bad_shift_1d_card_le (p r : ℝ) (H T_max : ℕ)
    (hH : 0 < H) (hdiv : H ∣ T_max) (_hr : 0 < r) :
    ((Finset.univ.filter (fun w : Fin T_max =>
        ∃ z : ℤ, |p - ((w.val : ℝ) + (z : ℝ) * (H : ℝ))| < r)).card : ℝ) ≤
      (2 * (Nat.ceil r : ℝ) + 3) * ((T_max / H : ℕ) : ℝ) := by
  let R : ℕ := Nat.ceil r + 1
  have hr_le_R : r ≤ (R : ℝ) := by
    have := Nat.le_ceil r
    dsimp [R]
    push_cast
    linarith
  let p0 : ℤ := Int.floor p
  have hp0_lo : (p0 : ℝ) ≤ p := Int.floor_le p
  have hp0_hi : p < (p0 : ℝ) + 1 := Int.lt_floor_add_one p
  let badRes : Finset ℕ := (Finset.range (2 * R + 1)).image (fun k : ℕ =>
    Int.toNat (((p0 - (R : ℤ) + (k : ℤ)) % (H : ℤ))))
  have hbadRes_card : badRes.card ≤ 2 * R + 1 :=
    (Finset.card_image_le).trans (by simp)
  let S_bad : Finset (Fin T_max) := Finset.univ.filter (fun w : Fin T_max =>
    ∃ z : ℤ, |p - ((w.val : ℝ) + (z : ℝ) * (H : ℝ))| < r)
  have hS_sub : S_bad ⊆ Finset.univ.filter (fun w : Fin T_max => w.val % H ∈ badRes) := by
    intro w hw
    obtain ⟨z, hz⟩ := (Finset.mem_filter.1 hw).2
    refine Finset.mem_filter.2 ⟨Finset.mem_univ w, ?_⟩
    have hdiff_lt : |(p0 : ℝ) - ((w.val : ℝ) + (z : ℝ) * (H : ℝ))| < (R : ℝ) + 1 := by
      rw [abs_lt] at hz ⊢
      constructor <;> linarith
    have hdiff_int : -(R : ℤ) ≤ p0 - ((w.val : ℤ) + z * (H : ℤ)) ∧
        p0 - ((w.val : ℤ) + z * (H : ℤ)) ≤ (R : ℤ) := by
      have hlt_r := abs_lt.1 hdiff_lt
      have h1 : -((R : ℤ) + 1 : ℤ) < p0 - ((w.val : ℤ) + z * (H : ℤ)) := by
        exact_mod_cast (by linarith : -((R : ℝ) + 1) < (p0 : ℝ) - ((w.val : ℝ) + (z : ℝ) * (H : ℝ)))
      have h2 : p0 - ((w.val : ℤ) + z * (H : ℤ)) < ((R : ℤ) + 1 : ℤ) := by
        exact_mod_cast (by linarith : (p0 : ℝ) - ((w.val : ℝ) + (z : ℝ) * (H : ℝ)) < (R : ℝ) + 1)
      omega
    let k_int : ℤ := (w.val : ℤ) + z * (H : ℤ) - (p0 - (R : ℤ))
    have hk_lo : 0 ≤ k_int := by dsimp [k_int]; omega
    have hk_hi : k_int ≤ 2 * (R : ℤ) := by dsimp [k_int]; omega
    let k : ℕ := Int.toNat k_int
    have hk_cast : (k : ℤ) = k_int := Int.toNat_of_nonneg hk_lo
    have hk_lt : k < 2 * R + 1 := by omega
    refine Finset.mem_image.2 ⟨k, Finset.mem_range.2 hk_lt, ?_⟩
    have hmod_eq : (p0 - (R : ℤ) + (k : ℤ)) % (H : ℤ) = ((w.val % H : ℕ) : ℤ) := by
      have hsum : p0 - (R : ℤ) + (k : ℤ) = (w.val : ℤ) + z * (H : ℤ) := by
        rw [hk_cast]; dsimp [k_int]; ring
      rw [hsum, Int.add_mul_emod_self_right, Int.natCast_emod]
    rw [hmod_eq, Int.toNat_natCast]
  have hfiber_card : ∀ r₀ ∈ badRes,
      (Finset.univ.filter (fun w : Fin T_max => w.val % H = r₀)).card ≤ T_max / H := by
    intro r₀ _
    let f : Fin T_max → Fin (T_max / H) := fun w =>
      ⟨w.val / H, by
        obtain ⟨q, hq⟩ := hdiv
        have hq_eq : T_max / H = q := by rw [hq, Nat.mul_div_cancel_left q hH]
        rw [hq_eq]
        have hlt : w.val < H * q := by rw [← hq]; exact w.isLt
        exact Nat.div_lt_of_lt_mul (by linarith)⟩
    have hinj : Set.InjOn f ((Finset.univ.filter (fun w : Fin T_max => w.val % H = r₀) : Finset (Fin T_max)) : Set (Fin T_max)) := by
      intro w₁ hw₁ w₂ hw₂ hfeq
      have hr₁ : w₁.val % H = r₀ := (Finset.mem_filter.1 hw₁).2
      have hr₂ : w₂.val % H = r₀ := (Finset.mem_filter.1 hw₂).2
      have hdiv_eq : w₁.val / H = w₂.val / H := congr_arg Fin.val hfeq
      apply Fin.ext
      have h1 := Nat.div_add_mod w₁.val H
      have h2 := Nat.div_add_mod w₂.val H
      rw [← h1, ← h2, hdiv_eq, hr₁, hr₂]
    calc
      (Finset.univ.filter (fun w : Fin T_max => w.val % H = r₀)).card
        ≤ (Finset.univ : Finset (Fin (T_max / H))).card :=
          Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_univ _) hinj
      _ = T_max / H := by simp
  have hcard_union : (Finset.univ.filter (fun w : Fin T_max => w.val % H ∈ badRes)).card ≤
      badRes.card * (T_max / H) := by
    have hbi : Finset.univ.filter (fun w : Fin T_max => w.val % H ∈ badRes) =
        badRes.biUnion (fun r₀ => Finset.univ.filter (fun w : Fin T_max => w.val % H = r₀)) := by
      ext w
      simp [Finset.mem_biUnion]
    rw [hbi]
    calc
      (badRes.biUnion (fun r₀ => Finset.univ.filter (fun w : Fin T_max => w.val % H = r₀))).card
        ≤ ∑ r₀ ∈ badRes, (Finset.univ.filter (fun w : Fin T_max => w.val % H = r₀)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _r₀ ∈ badRes, (T_max / H) := Finset.sum_le_sum hfiber_card
      _ = badRes.card * (T_max / H) := by simp
  have hnat : S_bad.card ≤ (2 * R + 1) * (T_max / H) :=
    (Finset.card_le_card hS_sub).trans (hcard_union.trans (Nat.mul_le_mul_right _ hbadRes_card))
  have hcast : (S_bad.card : ℝ) ≤ ((2 * R + 1 : ℕ) : ℝ) * ((T_max / H : ℕ) : ℝ) := by
    exact_mod_cast hnat
  have hR_eq : ((2 * R + 1 : ℕ) : ℝ) = 2 * (Nat.ceil r : ℝ) + 3 := by
    dsimp [R]
    push_cast
    ring
  rwa [hR_eq] at hcast

/-- Four-dimensional bad-shift counting lemma: for `H ∣ T_max`, `4 ≤ r`,
at most `16 * (r / H) * T_max⁴` grid shifts `g ∈ (Fin T_max)⁴` place `P ∈ ℝ⁴` within `< r`
of the boundary of a shifted `H`-cube. -/
private lemma bad_shift_4d_card_le (P : Param 3) (r : ℝ) (H T_max : ℕ)
    (hH : 0 < H) (hT : 0 < T_max) (hdiv : H ∣ T_max) (hr4 : 4 ≤ r) :
    ((Finset.univ.filter (fun g : Fin 4 → Fin T_max =>
        (∃ i : Fin 3, ∃ z : ℤ, |P.1 i - ((g i.castSucc : ℝ) + (z : ℝ) * (H : ℝ))| < r) ∨
        (∃ z : ℤ, |P.2 - ((g 3 : ℝ) + (z : ℝ) * (H : ℝ))| < r))).card : ℝ) ≤
      16 * (r / (H : ℝ)) * ((T_max : ℝ) ^ 4) := by
  have hH_pos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.2 hH
  have hdiv_r : ((T_max / H : ℕ) : ℝ) = (T_max : ℝ) / (H : ℝ) := by
    obtain ⟨q, hq⟩ := hdiv
    rw [hq, Nat.mul_div_cancel_left q hH]
    push_cast
    field_simp [hH_pos.ne']
  have hceil_le : 2 * (Nat.ceil r : ℝ) + 3 ≤ 4 * r := by
    have hlt : (Nat.ceil r : ℝ) < r + 1 := Nat.ceil_lt_add_one (by linarith)
    linarith
  have h1d_coord : ∀ (j : Fin 4) (p : ℝ),
      ((Finset.univ.filter (fun g : Fin 4 → Fin T_max =>
          ∃ z : ℤ, |p - ((g j : ℝ) + (z : ℝ) * (H : ℝ))| < r)).card : ℝ) ≤
        4 * (r / (H : ℝ)) * ((T_max : ℝ) ^ 4) := by
    intro j p
    let S1 : Finset (Fin T_max) := Finset.univ.filter (fun w : Fin T_max =>
      ∃ z : ℤ, |p - ((w.val : ℝ) + (z : ℝ) * (H : ℝ))| < r)
    let f_eqv : (Fin 4 → Fin T_max) ≃ Fin T_max × (Fin 3 → Fin T_max) :=
      (Fin.insertNthEquiv (fun _ : Fin 4 => Fin T_max) j).symm
    have hcard_eq : (Finset.univ.filter (fun g : Fin 4 → Fin T_max =>
        ∃ z : ℤ, |p - ((g j : ℝ) + (z : ℝ) * (H : ℝ))| < r)).card =
        (S1 ×ˢ (Finset.univ : Finset (Fin 3 → Fin T_max))).card := by
      refine Finset.card_bij (fun g _ => f_eqv g) ?_ ?_ ?_
      · intro g hg
        have hmem := (Finset.mem_filter.1 hg).2
        refine Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, Finset.mem_univ _⟩
        have hfst : (f_eqv g).1 = g j := rfl
        rwa [hfst]
      · intro g₁ _ g₂ _ h; exact f_eqv.injective h
      · intro q hq
        refine ⟨f_eqv.symm q, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, f_eqv.apply_symm_apply q⟩
        have h1 := (Finset.mem_filter.1 (Finset.mem_product.1 hq).1).2
        have hgj : f_eqv.symm q j = q.1 := by simp [f_eqv]
        rwa [hgj]
    rw [hcard_eq, Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_fin, Nat.cast_mul, Nat.cast_pow]
    have h1d := bad_shift_1d_card_le p r H T_max hH hdiv (by linarith)
    rw [hdiv_r] at h1d
    have hstep1 : (S1.card : ℝ) ≤ 4 * (r / (H : ℝ)) * (T_max : ℝ) := by
      calc (S1.card : ℝ) ≤ (2 * (Nat.ceil r : ℝ) + 3) * ((T_max : ℝ) / (H : ℝ)) := h1d
        _ ≤ (4 * r) * ((T_max : ℝ) / (H : ℝ)) :=
          mul_le_mul_of_nonneg_right hceil_le (by positivity)
        _ = 4 * (r / (H : ℝ)) * (T_max : ℝ) := by ring
    calc (S1.card : ℝ) * (T_max : ℝ) ^ 3
        ≤ (4 * (r / (H : ℝ)) * (T_max : ℝ)) * (T_max : ℝ) ^ 3 :=
          mul_le_mul_of_nonneg_right hstep1 (by positivity)
      _ = 4 * (r / (H : ℝ)) * (T_max : ℝ) ^ 4 := by ring
  let pCoord : Fin 4 → ℝ := fun j =>
    if h : j.val < 3 then P.1 ⟨j.val, h⟩ else P.2
  have hsub : Finset.univ.filter (fun g : Fin 4 → Fin T_max =>
        (∃ i : Fin 3, ∃ z : ℤ, |P.1 i - ((g i.castSucc : ℝ) + (z : ℝ) * (H : ℝ))| < r) ∨
        (∃ z : ℤ, |P.2 - ((g 3 : ℝ) + (z : ℝ) * (H : ℝ))| < r)) ⊆
      Finset.univ.biUnion fun j : Fin 4 =>
        Finset.univ.filter (fun g : Fin 4 → Fin T_max =>
          ∃ z : ℤ, |pCoord j - ((g j : ℝ) + (z : ℝ) * (H : ℝ))| < r) := by
    intro g hg
    have hor := (Finset.mem_filter.1 hg).2
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
    rcases hor with ⟨i, z, hz⟩ | ⟨z, hz⟩
    · refine ⟨i.castSucc, z, ?_⟩
      simpa [pCoord, i.isLt] using hz
    · refine ⟨3, z, ?_⟩
      simpa [pCoord] using hz
  have hnat : (Finset.univ.filter (fun g : Fin 4 → Fin T_max =>
        (∃ i : Fin 3, ∃ z : ℤ, |P.1 i - ((g i.castSucc : ℝ) + (z : ℝ) * (H : ℝ))| < r) ∨
        (∃ z : ℤ, |P.2 - ((g 3 : ℝ) + (z : ℝ) * (H : ℝ))| < r))).card ≤
      ∑ j : Fin 4, (Finset.univ.filter (fun g : Fin 4 → Fin T_max =>
        ∃ z : ℤ, |pCoord j - ((g j : ℝ) + (z : ℝ) * (H : ℝ))| < r)).card :=
    (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hreal : ((Finset.univ.filter (fun g : Fin 4 → Fin T_max =>
        (∃ i : Fin 3, ∃ z : ℤ, |P.1 i - ((g i.castSucc : ℝ) + (z : ℝ) * (H : ℝ))| < r) ∨
        (∃ z : ℤ, |P.2 - ((g 3 : ℝ) + (z : ℝ) * (H : ℝ))| < r))).card : ℝ) ≤
      ∑ j : Fin 4, ((Finset.univ.filter (fun g : Fin 4 → Fin T_max =>
        ∃ z : ℤ, |pCoord j - ((g j : ℝ) + (z : ℝ) * (H : ℝ))| < r)).card : ℝ) := by
    exact_mod_cast hnat
  calc
    _ ≤ ∑ j : Fin 4, ((Finset.univ.filter (fun g : Fin 4 → Fin T_max =>
          ∃ z : ℤ, |pCoord j - ((g j : ℝ) + (z : ℝ) * (H : ℝ))| < r)).card : ℝ) := hreal
    _ ≤ ∑ _j : Fin 4, (4 * (r / (H : ℝ)) * (T_max : ℝ) ^ 4) :=
        Finset.sum_le_sum fun j _ => h1d_coord j (pCoord j)
    _ = 16 * (r / (H : ℝ)) * (T_max : ℝ) ^ 4 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        norm_num; ring

/-- If `P` is at distance `≥ r` from every hyperplane `v + H ℤ` and `Q` lies in a different
shifted `H`-cube from `P`, then `r ≤ euclidParamNorm (P - Q)`. -/
private lemma child_sep_of_far_from_bdy {H r : ℝ} (_hH : 0 < H) (v P Q : Param 3)
    (hfar : (∀ i : Fin 3, ∀ z : ℤ, r ≤ |P.1 i - (v.1 i + (z : ℝ) * H)|) ∧
            (∀ z : ℤ, r ≤ |P.2 - (v.2 + (z : ℝ) * H)|))
    (hdiff : ∃ idx : (Fin 3 → ℤ) × ℤ, P ∈ paramCube H v idx ∧ Q ∉ paramCube H v idx) :
    r ≤ euclidParamNorm (P - Q) := by
  obtain ⟨idx, hP, hQ⟩ := hdiff
  have hcoord : (∃ i : Fin 3, r ≤ |P.1 i - Q.1 i|) ∨ r ≤ |P.2 - Q.2| := by
    by_cases h1 : ∀ i : Fin 3, v.1 i + (idx.1 i : ℝ) * H ≤ Q.1 i ∧ Q.1 i < v.1 i + ((idx.1 i : ℝ) + 1) * H
    · right
      have hnot2 : ¬ (v.2 + (idx.2 : ℝ) * H ≤ Q.2 ∧ Q.2 < v.2 + ((idx.2 : ℝ) + 1) * H) :=
        fun h2 => hQ ⟨h1, h2⟩
      have hP2 := hP.2
      rw [not_and_or, not_le, not_lt] at hnot2
      rcases hnot2 with hlt | hge
      · have h := hfar.2 idx.2
        rw [abs_of_nonneg (by linarith : 0 ≤ P.2 - (v.2 + (idx.2 : ℝ) * H))] at h
        rw [abs_of_pos (by linarith : 0 < P.2 - Q.2)]
        linarith
      · have h := hfar.2 (idx.2 + 1)
        push_cast at h
        rw [abs_of_neg (by linarith : P.2 - (v.2 + ((idx.2 : ℝ) + 1) * H) < 0)] at h
        rw [abs_of_neg (by linarith : P.2 - Q.2 < 0)]
        linarith
    · left
      push Not at h1
      obtain ⟨i, hi⟩ := h1
      refine ⟨i, ?_⟩
      have hPi := hP.1 i
      by_cases hlo : Q.1 i < v.1 i + (idx.1 i : ℝ) * H
      · have h := hfar.1 i (idx.1 i)
        rw [abs_of_nonneg (by linarith : 0 ≤ P.1 i - (v.1 i + (idx.1 i : ℝ) * H))] at h
        rw [abs_of_pos (by linarith : 0 < P.1 i - Q.1 i)]
        linarith
      · push Not at hlo
        have hhi : v.1 i + ((idx.1 i : ℝ) + 1) * H ≤ Q.1 i := hi hlo
        have h := hfar.1 i (idx.1 i + 1)
        push_cast at h
        rw [abs_of_neg (by linarith : P.1 i - (v.1 i + ((idx.1 i : ℝ) + 1) * H) < 0)] at h
        rw [abs_of_neg (by linarith : P.1 i - Q.1 i < 0)]
        linarith
  rcases hcoord with ⟨i, hi⟩ | h2
  · have hnorm_i : |P.1 i - Q.1 i| ≤ ‖P.1 - Q.1‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (P.1 - Q.1) i
    have hfst : ‖(P - Q).1‖ ≤ euclidParamNorm (P - Q) := by
      unfold euclidParamNorm
      exact Real.le_sqrt_of_sq_le (by linarith [sq_nonneg (P - Q).2])
    exact hi.trans (hnorm_i.trans hfst)
  · have hsnd : |(P - Q).2| ≤ euclidParamNorm (P - Q) := by
      unfold euclidParamNorm
      have : |(P - Q).2| ^ 2 ≤ ‖(P - Q).1‖ ^ 2 + (P - Q).2 ^ 2 := by
        rw [sq_abs]; linarith [sq_nonneg ‖(P - Q).1‖]
      exact Real.le_sqrt_of_sq_le this
    exact h2.trans hsnd

/-- **Proposition 6.3 Step 1 — General Finite-Combinatorial Probabilistic Grid Shift**:
For any finite `P_all ⊂ ℝ⁴`, common period `T_max > 0`, and per-point dyadic scale lists
`scalesFor P` with `2^a ∣ T_max` and `∑_{a ∈ scalesFor P} (2^a)^{-γ} ≤ B_prob`,
there exists a shift `v : Param 3` and retained subset `P_ret ⊆ P_all` with
discarded weight `≤ 16 * B_prob * ∑ P ∈ P_all, P.2²` and child boundary separation
`((2 : ℝ)^a)^{1 - γ} ≤ euclidParamNorm (P - Q)` for every `P ∈ P_ret`, `a ∈ scalesFor P`,
and `Q` in a different shifted `2^a`-cube. -/
private lemma exists_good_grid_shift_general
    (P_all : Finset (Param 3)) (T_max : ℕ) (hT : 0 < T_max)
    (γ B_prob : ℝ) (_hγ0 : 0 < γ) (_hγ1 : γ < 1) (_hB_nn : 0 ≤ B_prob)
    (scalesFor : Param 3 → Finset ℕ)
    (hdvd : ∀ P ∈ P_all, ∀ a ∈ scalesFor P, 2 ^ a ∣ T_max)
    (hge4 : ∀ P ∈ P_all, ∀ a ∈ scalesFor P, 4 ≤ ((2 : ℝ) ^ a) ^ (1 - γ))
    (hsum_prob : ∀ P ∈ P_all, ∑ a ∈ scalesFor P, ((2 : ℝ) ^ a) ^ (-γ) ≤ B_prob) :
    ∃ (v : Param 3) (P_ret : Finset (Param 3)),
      P_ret ⊆ P_all ∧
      (∑ P ∈ P_all \ P_ret, P.2 ^ 2) ≤ 16 * B_prob * ∑ P ∈ P_all, P.2 ^ 2 ∧
      ∀ P ∈ P_ret, ∀ a ∈ scalesFor P, ∀ (Q : Param 3) (idx : (Fin 3 → ℤ) × ℤ),
        P ∈ paramCube ((2 : ℝ) ^ a) v idx → Q ∉ paramCube ((2 : ℝ) ^ a) v idx →
        ((2 : ℝ) ^ a) ^ (1 - γ) ≤ euclidParamNorm (P - Q) := by
  let shiftOf : (Fin 4 → Fin T_max) → Param 3 := fun g =>
    ((WithLp.equiv 2 (Fin 3 → ℝ)).symm (fun i => (g i.castSucc : ℝ)), (g 3 : ℝ))
  let isNearScale : ℕ → Param 3 → (Fin 4 → Fin T_max) → Prop := fun a P g =>
    (∃ i : Fin 3, ∃ z : ℤ,
      |P.1 i - ((g i.castSucc : ℝ) + (z : ℝ) * ((2 ^ a : ℕ) : ℝ))| < ((2 : ℝ) ^ a) ^ (1 - γ)) ∨
    (∃ z : ℤ,
      |P.2 - ((g 3 : ℝ) + (z : ℝ) * ((2 ^ a : ℕ) : ℝ))| < ((2 : ℝ) ^ a) ^ (1 - γ))
  let isBad : Param 3 → (Fin 4 → Fin T_max) → Prop := fun P g =>
    ∃ a ∈ scalesFor P, isNearScale a P g
  have hbad_count : ∀ P ∈ P_all,
      ((Finset.univ.filter (isBad P)).card : ℝ) ≤ 16 * B_prob * ((T_max : ℝ) ^ 4) := by
    intro P hP
    have hsub : Finset.univ.filter (isBad P) ⊆
        (scalesFor P).biUnion (fun a => Finset.univ.filter (isNearScale a P)) := by
      intro g hg
      obtain ⟨a, ha, hnear⟩ := (Finset.mem_filter.1 hg).2
      exact Finset.mem_biUnion.2 ⟨a, ha, Finset.mem_filter.2 ⟨Finset.mem_univ g, hnear⟩⟩
    have hnat : (Finset.univ.filter (isBad P)).card ≤
        ∑ a ∈ scalesFor P, (Finset.univ.filter (isNearScale a P)).card :=
      (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    have hreal : ((Finset.univ.filter (isBad P)).card : ℝ) ≤
        ∑ a ∈ scalesFor P, ((Finset.univ.filter (isNearScale a P)).card : ℝ) := by
      exact_mod_cast hnat
    calc
      ((Finset.univ.filter (isBad P)).card : ℝ)
        ≤ ∑ a ∈ scalesFor P, ((Finset.univ.filter (isNearScale a P)).card : ℝ) := hreal
      _ ≤ ∑ a ∈ scalesFor P, (16 * (((2 : ℝ) ^ a) ^ (-γ)) * ((T_max : ℝ) ^ 4)) := by
          refine Finset.sum_le_sum fun a ha => ?_
          have h4d := bad_shift_4d_card_le P (((2 : ℝ) ^ a) ^ (1 - γ)) (2 ^ a) T_max
            (pow_pos (by norm_num) a) hT (hdvd P hP a ha) (hge4 P hP a ha)
          have hdiv_eq : (((2 : ℝ) ^ a) ^ (1 - γ)) / ((2 ^ a : ℕ) : ℝ) = ((2 : ℝ) ^ a) ^ (-γ) := by
            have h2a_pos : (0 : ℝ) < (2 : ℝ) ^ a := by positivity
            push_cast
            rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add h2a_pos]
            congr 1; ring
          rwa [hdiv_eq] at h4d
      _ = (16 * ∑ a ∈ scalesFor P, ((2 : ℝ) ^ a) ^ (-γ)) * ((T_max : ℝ) ^ 4) := by
          rw [← Finset.sum_mul, ← Finset.mul_sum]
      _ ≤ (16 * B_prob) * ((T_max : ℝ) ^ 4) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hsum_prob P hP) (by norm_num))
            (by positivity)
      _ = 16 * B_prob * ((T_max : ℝ) ^ 4) := by ring
  -- Average discarded weight over all `g : Fin 4 → Fin T_max` and apply pigeonhole
  let badWeight : (Fin 4 → Fin T_max) → ℝ := fun g =>
    ∑ P ∈ P_all.filter (fun P => isBad P g), P.2 ^ 2
  have hsum_avg : ∑ g : Fin 4 → Fin T_max, badWeight g ≤
      ((Finset.univ : Finset (Fin 4 → Fin T_max)).card : ℝ) *
        (16 * B_prob * ∑ P ∈ P_all, P.2 ^ 2) := by
    have hcard_grid : ((Finset.univ : Finset (Fin 4 → Fin T_max)).card : ℝ) = (T_max : ℝ) ^ 4 := by
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
      push_cast; rfl
    rw [hcard_grid]
    have hswap : ∑ g : Fin 4 → Fin T_max, badWeight g =
        ∑ P ∈ P_all, ((Finset.univ.filter (isBad P)).card : ℝ) * P.2 ^ 2 := by
      dsimp [badWeight]
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun P _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [hswap]
    calc
      ∑ P ∈ P_all, ((Finset.univ.filter (isBad P)).card : ℝ) * P.2 ^ 2
        ≤ ∑ P ∈ P_all, (16 * B_prob * (T_max : ℝ) ^ 4) * P.2 ^ 2 :=
          Finset.sum_le_sum fun P hP => mul_le_mul_of_nonneg_right (hbad_count P hP) (sq_nonneg _)
      _ = (T_max : ℝ) ^ 4 * (16 * B_prob * ∑ P ∈ P_all, P.2 ^ 2) := by
          rw [← Finset.mul_sum]; ring
  have hne_grid : (Finset.univ : Finset (Fin 4 → Fin T_max)).Nonempty :=
    ⟨fun _ => ⟨0, hT⟩, Finset.mem_univ _⟩
  have hsum_avg' : ∑ g : Fin 4 → Fin T_max, badWeight g ≤
      ∑ _g : Fin 4 → Fin T_max, (16 * B_prob * ∑ P ∈ P_all, P.2 ^ 2) := by
    rwa [Finset.sum_const, nsmul_eq_mul]
  obtain ⟨g₀, _, hg₀_le⟩ := Finset.exists_le_of_sum_le hne_grid hsum_avg'
  let P_ret : Finset (Param 3) := P_all.filter (fun P => ¬ isBad P g₀)
  refine ⟨shiftOf g₀, P_ret, Finset.filter_subset _ _, ?_, ?_⟩
  · have hsdiff : P_all \ P_ret = P_all.filter (fun P => isBad P g₀) := by
      ext P; simp only [P_ret, Finset.mem_sdiff, Finset.mem_filter]
      by_cases h : isBad P g₀ <;> simp [h]
    rw [hsdiff]
    exact hg₀_le
  · intro P hP a ha Q idx hPcube hQcube
    have hnot_bad : ¬ isBad P g₀ := (Finset.mem_filter.1 hP).2
    have hnot_near : ¬ isNearScale a P g₀ := fun h => hnot_bad ⟨a, ha, h⟩
    have hfar : (∀ i : Fin 3, ∀ z : ℤ,
          ((2 : ℝ) ^ a) ^ (1 - γ) ≤ |P.1 i - ((shiftOf g₀).1 i + (z : ℝ) * ((2 : ℝ) ^ a))|) ∧
        (∀ z : ℤ, ((2 : ℝ) ^ a) ^ (1 - γ) ≤ |P.2 - ((shiftOf g₀).2 + (z : ℝ) * ((2 : ℝ) ^ a))|) := by
      dsimp [isNearScale] at hnot_near
      push Not at hnot_near
      refine ⟨fun i z => ?_, fun z => ?_⟩
      · simpa [shiftOf] using hnot_near.1 i z
      · simpa [shiftOf] using hnot_near.2 z
    exact child_sep_of_far_from_bdy (by positivity) (shiftOf g₀) P Q hfar ⟨idx, hPcube, hQcube⟩

/-- **Proposition 6.3 Step 1 — Non-Top Parent Cube Frostman Bound**:
A parent cube `paramCube H v idx` of side `H < 2^{n_lo}` intersects at most two dyadic
radius slices `S m` (`m ≥ n_lo`), hence satisfies `FrostmanBallBound (4 * U) H`. -/
private lemma parent_frostman_bound
    (U H : ℝ) (n_lo : ℕ) (scales_g : Finset ℕ) (S : ℕ → Finset (Param 3))
    (v : Param 3) (idx : (Fin 3 → ℤ) × ℤ)
    (hU : 0 ≤ U) (hH_pos : 0 < H) (hH_lt : H < (2 : ℝ) ^ n_lo)
    (hscales_ge : ∀ m ∈ scales_g, n_lo ≤ m)
    (hS : ∀ m ∈ scales_g,
      (∀ P ∈ S m, (2 : ℝ) ^ m ≤ P.2 ∧ P.2 < 2 * (2 : ℝ) ^ m) ∧
      FrostmanBallBound (2 * U) ((2 : ℝ) ^ m) (S m)) :
    let P_par : Finset (Param 3) := (scales_g.biUnion S).filter (fun P => P ∈ paramCube H v idx)
    FrostmanBallBound (4 * U) H P_par := by
  intro P_par x h hh1 hhH
  let act : Finset ℕ := scales_g.filter (fun m => ((S m).filter (fun P => P ∈ paramCube H v idx)).Nonempty)
  have hact_card : act.card ≤ 2 := by
    by_cases hempty : act = ∅
    · simp [hempty]
    · have hne : act.Nonempty := Finset.ne_empty_iff_nonempty.1 hempty
      let m_min : ℕ := act.min' hne
      have hm_min_mem : m_min ∈ act := Finset.min'_mem act hne
      have hm_min_sc : m_min ∈ scales_g := (Finset.mem_filter.1 hm_min_mem).1
      obtain ⟨P₀, hP₀⟩ := (Finset.mem_filter.1 hm_min_mem).2
      obtain ⟨hP₀S, hP₀c⟩ := Finset.mem_filter.1 hP₀
      have hP₀_hi : P₀.2 < 2 * (2 : ℝ) ^ m_min := ((hS m_min hm_min_sc).1 P₀ hP₀S).2
      have hsub : act ⊆ {m_min, m_min + 1} := by
        intro m hm
        have hm_ge : m_min ≤ m := Finset.min'_le act m hm
        have hm_sc : m ∈ scales_g := (Finset.mem_filter.1 hm).1
        obtain ⟨P₁, hP₁⟩ := (Finset.mem_filter.1 hm).2
        obtain ⟨hP₁S, hP₁c⟩ := Finset.mem_filter.1 hP₁
        have hP₁_lo : (2 : ℝ) ^ m ≤ P₁.2 := ((hS m hm_sc).1 P₁ hP₁S).1
        have hdiff : P₁.2 - P₀.2 < H := by
          have h0 := hP₀c.2
          have h1 := hP₁c.2
          linarith
        have hH_le_m : H < (2 : ℝ) ^ m_min :=
          lt_of_lt_of_le hH_lt (pow_le_pow_right₀ (by norm_num) (hscales_ge m_min hm_min_sc))
        have hlt_pow : (2 : ℝ) ^ m < 4 * (2 : ℝ) ^ m_min := by linarith
        have hlt_exp : m < m_min + 2 := by
          by_contra hge
          push Not at hge
          have h4 : 4 * (2 : ℝ) ^ m_min ≤ (2 : ℝ) ^ m := by
            have h1 : (2 : ℝ) ^ (m_min + 2) ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hge
            have h2 : (2 : ℝ) ^ (m_min + 2) = 4 * (2 : ℝ) ^ m_min := by
              rw [pow_add]; norm_num; ring
            linarith
          linarith
        have hcases : m = m_min ∨ m = m_min + 1 := by omega
        rcases hcases with rfl | rfl <;> simp
      exact (Finset.card_le_card hsub).trans (Finset.card_le_two)
  have hsub_ball : P_par.filter (fun P => euclidParamNorm (P - x) < h) ⊆
      act.biUnion (fun m => (S m).filter (fun P => euclidParamNorm (P - x) < h)) := by
    intro P hP
    obtain ⟨hPpar, hPdist⟩ := Finset.mem_filter.1 hP
    obtain ⟨hPbi, hPcube⟩ := Finset.mem_filter.1 hPpar
    obtain ⟨m, hm_sc, hPS⟩ := Finset.mem_biUnion.1 hPbi
    refine Finset.mem_biUnion.2 ⟨m, ?_, Finset.mem_filter.2 ⟨hPS, hPdist⟩⟩
    exact Finset.mem_filter.2 ⟨hm_sc, ⟨P, Finset.mem_filter.2 ⟨hPS, hPcube⟩⟩⟩
  have hnat : (P_par.filter (fun P => euclidParamNorm (P - x) < h)).card ≤
      ∑ m ∈ act, ((S m).filter (fun P => euclidParamNorm (P - x) < h)).card :=
    (Finset.card_le_card hsub_ball).trans Finset.card_biUnion_le
  have hreal : ((P_par.filter (fun P => euclidParamNorm (P - x) < h)).card : ℝ) ≤
      ∑ m ∈ act, (((S m).filter (fun P => euclidParamNorm (P - x) < h)).card : ℝ) := by
    exact_mod_cast hnat
  calc
    ((P_par.filter (fun P => euclidParamNorm (P - x) < h)).card : ℝ)
      ≤ ∑ m ∈ act, (((S m).filter (fun P => euclidParamNorm (P - x) < h)).card : ℝ) := hreal
    _ ≤ ∑ _m ∈ act, (2 * U * h) := by
        refine Finset.sum_le_sum fun m hm => ?_
        have hm_sc : m ∈ scales_g := (Finset.mem_filter.1 hm).1
        have hh_le_2m : h ≤ (2 : ℝ) ^ m :=
          le_trans hhH (le_trans hH_lt.le (pow_le_pow_right₀ (by norm_num) (hscales_ge m hm_sc)))
        exact (hS m hm_sc).2 x h hh1 hh_le_2m
    _ = (act.card : ℝ) * (2 * U * h) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 2 * (2 * U * h) := by
        have hact_r : (act.card : ℝ) ≤ 2 := by exact_mod_cast hact_card
        exact mul_le_mul_of_nonneg_right hact_r (by positivity)
    _ = 4 * U * h := by ring

/-- **Proposition 6.3 Step 1 — Group Ball Density Bound (eq. (6.12))**:
For a single dyadic slice `S m` (`2^m ≤ P.2 < 2 * 2^m`) obeying `FrostmanBallBound (2 * U) (2^m) (S m)`,
and ANY radius `h ≥ 1` (possibly `h > 2^m`), covering `B(x, h) ∩ {2^m ≤ r < 2 * 2^m}` by
`≤ 1500 * (h / 2^m)^3` parameter balls of radius `2^m` yields
`#(S m ∩ B(x, h)) ≤ 3000 * U * (max 1 (h / 2^m))^2 * h`. -/
private lemma slice_large_ball_bound
    (U : ℝ) (m : ℕ) (S_m : Finset (Param 3))
    (hU : 0 ≤ U)
    (hrad : ∀ P ∈ S_m, (2 : ℝ) ^ m ≤ P.2 ∧ P.2 < 2 * (2 : ℝ) ^ m)
    (hFrost : FrostmanBallBound (2 * U) ((2 : ℝ) ^ m) S_m)
    (x : Param 3) (h : ℝ) (hh1 : 1 ≤ h) :
    ((S_m.filter (fun P => euclidParamNorm (P - x) < h)).card : ℝ) ≤
      3000 * U * (max 1 (h / (2 : ℝ) ^ m)) ^ 2 * h := by
  set L : ℝ := (2 : ℝ) ^ m
  have hL_ge1 : 1 ≤ L := by
    dsimp [L]; exact one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  have hL_pos : 0 < L := by linarith
  by_cases hhL : h ≤ L
  · have h1 := hFrost x h hh1 hhL
    have hmax1 : 1 ≤ max 1 (h / L) := le_max_left _ _
    have hsq1 : 1 ≤ (max 1 (h / L)) ^ 2 := by nlinarith
    have hUh : 0 ≤ U * h := mul_nonneg hU (by linarith)
    nlinarith
  · push Not at hhL
    have hratio_gt1 : 1 < h / L := (one_lt_div hL_pos).2 hhL
    let K : ℕ := Nat.ceil (4 * h / L)
    have hK_ge : 4 * h / L ≤ (K : ℝ) := Nat.le_ceil _
    have hK_lt : (K : ℝ) < 4 * h / L + 1 := Nat.ceil_lt_add_one (by positivity)
    let grid : Finset (Fin 3 → ℤ) :=
      Fintype.piFinset fun _ : Fin 3 => Finset.Icc (-(K : ℤ)) (K : ℤ)
    let center : (Fin 3 → ℤ) → Param 3 := fun g =>
      ((WithLp.equiv 2 (Fin 3 → ℝ)).symm (fun i => x.1 i + (g i : ℝ) * (L / 4)),
        (3 / 2 : ℝ) * L)
    have hcover : S_m.filter (fun P => euclidParamNorm (P - x) < h) ⊆
        grid.biUnion (fun g => S_m.filter (fun P => euclidParamNorm (P - center g) < L)) := by
      intro P hP
      obtain ⟨hPS, hPdist⟩ := Finset.mem_filter.1 hP
      let g : Fin 3 → ℤ := fun i => Int.floor ((P.1 i - x.1 i) / (L / 4))
      have hg_mem : g ∈ grid := by
        simp only [grid, Fintype.mem_piFinset, Finset.mem_Icc]
        intro i
        have hcoord : |P.1 i - x.1 i| < h := by
          have h1 : |P.1 i - x.1 i| ≤ ‖P.1 - x.1‖ := by
            simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (P.1 - x.1) i
          have h2 : ‖P.1 - x.1‖ ≤ euclidParamNorm (P - x) := by
            unfold euclidParamNorm
            have hfst : (P - x).1 = P.1 - x.1 := rfl
            rw [hfst]
            exact Real.le_sqrt_of_sq_le (by linarith [sq_nonneg (P - x).2])
          linarith
        have hdiv_lt : |(P.1 i - x.1 i) / (L / 4)| < (K : ℝ) := by
          rw [abs_div, abs_of_pos (by linarith : 0 < L / 4)]
          have h1 : |P.1 i - x.1 i| / (L / 4) < h / (L / 4) :=
            div_lt_div_of_pos_right hcoord (by linarith)
          have h2 : h / (L / 4) = 4 * h / L := by ring
          linarith
        have habs := abs_lt.1 hdiv_lt
        have hfl_le : (g i : ℝ) ≤ (P.1 i - x.1 i) / (L / 4) := Int.floor_le _
        have hfl_hi : (P.1 i - x.1 i) / (L / 4) < (g i : ℝ) + 1 := Int.lt_floor_add_one _
        have hfl_gt : (P.1 i - x.1 i) / (L / 4) - 1 < (g i : ℝ) := by linarith
        have hlo_r : -((K : ℤ) : ℝ) - 1 < (g i : ℝ) := by push_cast; linarith
        have hhi_r : (g i : ℝ) < ((K : ℤ) : ℝ) := by push_cast; linarith
        have hlo_z : -(K : ℤ) - 1 < g i := by exact_mod_cast hlo_r
        have hhi_z : g i < (K : ℤ) := by exact_mod_cast hhi_r
        omega
      refine Finset.mem_biUnion.2 ⟨g, hg_mem, Finset.mem_filter.2 ⟨hPS, ?_⟩⟩
      have hsq_lt : ‖(P - center g).1‖ ^ 2 + (P - center g).2 ^ 2 < L ^ 2 := by
        have h1 : ‖(P - center g).1‖ ^ 2 ≤ 3 * (L / 4) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          have hci : ∀ i : Fin 3, ‖(P - center g).1 i‖ ^ 2 ≤ (L / 4) ^ 2 := by
            intro i
            have hfl_lo : (g i : ℝ) ≤ (P.1 i - x.1 i) / (L / 4) := Int.floor_le _
            have hfl_hi : (P.1 i - x.1 i) / (L / 4) < (g i : ℝ) + 1 := Int.lt_floor_add_one _
            have hci_eq : (P - center g).1 i = (P.1 i - x.1 i) - (g i : ℝ) * (L / 4) := by
              change P.1 i - (x.1 i + (g i : ℝ) * (L / 4)) = _; ring
            rw [hci_eq, Real.norm_eq_abs, sq_abs]
            have h0 : 0 ≤ (P.1 i - x.1 i) - (g i : ℝ) * (L / 4) := by
              have := (le_div_iff₀ (by linarith : 0 < L / 4)).1 hfl_lo; linarith
            have hlt : (P.1 i - x.1 i) - (g i : ℝ) * (L / 4) < L / 4 := by
              have := (div_lt_iff₀ (by linarith : 0 < L / 4)).1 hfl_hi; linarith
            nlinarith
          calc ∑ i : Fin 3, ‖(P - center g).1 i‖ ^ 2 ≤ ∑ _i : Fin 3, (L / 4) ^ 2 :=
                Finset.sum_le_sum fun i _ => hci i
            _ = 3 * (L / 4) ^ 2 := by simp
        have h2 : (P - center g).2 ^ 2 ≤ (L / 2) ^ 2 := by
          have hrP := hrad P hPS
          have hdiff : |(P - center g).2| ≤ L / 2 := by
            change |P.2 - (3 / 2 : ℝ) * L| ≤ L / 2
            rw [abs_le]; constructor <;> linarith
          rw [← sq_abs]
          nlinarith [abs_nonneg (P - center g).2]
        nlinarith
      unfold euclidParamNorm
      exact (Real.sqrt_lt' hL_pos).2 hsq_lt
    have hgrid_card : (grid.card : ℝ) ≤ 1500 * (h / L) ^ 3 := by
      have hcard_nat : grid.card = (2 * K + 1) ^ 3 := by
        dsimp [grid]
        rw [Fintype.card_piFinset]
        simp only [Int.card_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        congr 1
        omega
      rw [hcard_nat, Nat.cast_pow]
      have hbase : ((2 * K + 1 : ℕ) : ℝ) ≤ 11 * (h / L) := by
        have h4 : 4 * h / L = 4 * (h / L) := by ring
        push_cast
        linarith
      calc ((2 * K + 1 : ℕ) : ℝ) ^ 3 ≤ (11 * (h / L)) ^ 3 :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hbase 3
        _ = 1331 * (h / L) ^ 3 := by ring
        _ ≤ 1500 * (h / L) ^ 3 := by
            have : (0 : ℝ) ≤ (h / L) ^ 3 := by positivity
            linarith
    have hnat : (S_m.filter (fun P => euclidParamNorm (P - x) < h)).card ≤
        ∑ g ∈ grid, (S_m.filter (fun P => euclidParamNorm (P - center g) < L)).card :=
      (Finset.card_le_card hcover).trans Finset.card_biUnion_le
    have hreal : ((S_m.filter (fun P => euclidParamNorm (P - x) < h)).card : ℝ) ≤
        ∑ g ∈ grid, ((S_m.filter (fun P => euclidParamNorm (P - center g) < L)).card : ℝ) := by
      exact_mod_cast hnat
    have hmax_eq : max 1 (h / L) = h / L := max_eq_right hratio_gt1.le
    rw [hmax_eq]
    calc
      ((S_m.filter (fun P => euclidParamNorm (P - x) < h)).card : ℝ)
        ≤ ∑ g ∈ grid, ((S_m.filter (fun P => euclidParamNorm (P - center g) < L)).card : ℝ) := hreal
      _ ≤ ∑ _g ∈ grid, (2 * U * L) :=
          Finset.sum_le_sum fun g _ => hFrost (center g) L hL_ge1 le_rfl
      _ = (grid.card : ℝ) * (2 * U * L) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (1500 * (h / L) ^ 3) * (2 * U * L) :=
          mul_le_mul_of_nonneg_right hgrid_card (by positivity)
      _ = 3000 * U * (h / L) ^ 2 * h := by field_simp [hL_pos.ne']; ring


/-! ### 5C. Maximal `(1/A)`-Separated Net on `𝕊²` & Cross-Child Direction Matching (`Matching3D`) -/

/-- Existence of a maximal `(1 / A)`-separated finite net on `𝕊²` for any `A ≥ 2`,
using the uniform cardinality bound from `lem_5_2_spherical_cap_count`. -/
private lemma exists_maximal_separated_sphere (A : ℝ) (hA : 2 ≤ A) :
    ∃ Θ : Finset (Space 3), IsMaximalSeparated (1 / A) Θ := by
  obtain ⟨C_cap, hC_cap_pos, hC_cap⟩ := lem_5_2_spherical_cap_count 1 (by norm_num)
  have hA_pos : 0 < A := by linarith
  let ω₀ : Space 3 := EuclideanSpace.single 0 1
  have hω₀ : ω₀ ∈ unitSphere 3 := by
    simp [unitSphere, ω₀]
  have hcard_le : ∀ Θ : Finset (Space 3),
      (∀ θ ∈ Θ, θ ∈ unitSphere 3) → IsSeparated (1 / A) Θ →
      Θ.card ≤ Nat.ceil (C_cap * 4 * A ^ 2) := by
    intro Θ hΘ_sph hΘ_sep
    have hr : 1 / A ≤ (2 : ℝ) := by
      rw [div_le_iff₀ hA_pos]; linarith
    have hfilt : Θ.filter (fun u => ‖u - ω₀‖ ≤ 2) = Θ := by
      rw [Finset.filter_eq_self]
      intro u hu
      have hu1 : ‖u‖ = 1 := by simpa [unitSphere, Metric.mem_sphere] using hΘ_sph u hu
      have hω1 : ‖ω₀‖ = 1 := by simpa [unitSphere, Metric.mem_sphere] using hω₀
      calc
        ‖u - ω₀‖ ≤ ‖u‖ + ‖ω₀‖ := norm_sub_le u ω₀
        _ = 2 := by rw [hu1, hω1]; norm_num
    have hbd := hC_cap A hA Θ hΘ_sph hΘ_sep ω₀ hω₀ 2 hr
    rw [hfilt] at hbd
    have hrew : C_cap * (2 : ℝ) ^ 2 * A ^ 2 = C_cap * 4 * A ^ 2 := by ring
    rw [hrew] at hbd
    exact Nat.cast_le.1 (hbd.trans (Nat.le_ceil _))
  let N_max : ℕ := Nat.ceil (C_cap * 4 * A ^ 2)
  have hex_k : ∃ k : ℕ, k ≤ N_max ∧
      ∃ Θ : Finset (Space 3), Θ.card = N_max - k ∧
        (∀ θ ∈ Θ, θ ∈ unitSphere 3) ∧ IsSeparated (1 / A) Θ :=
    ⟨N_max, le_rfl, ∅, by simp, fun _ h => (Finset.notMem_empty _ h).elim,
      fun _ h => (Finset.notMem_empty _ h).elim⟩
  let k_min : ℕ := Nat.find hex_k
  obtain ⟨hk_le, Θ, hΘ_card, hΘ_sph, hΘ_sep⟩ := Nat.find_spec hex_k
  refine ⟨Θ, hΘ_sph, hΘ_sep, ?_⟩
  intro u hu
  by_contra hnot
  push Not at hnot
  have hu_not : u ∉ Θ := fun hmem => by
    have hle := hnot u hmem
    simp only [sub_self, norm_zero] at hle
    exact not_lt_of_ge hle (div_pos one_pos hA_pos)
  let Θ' : Finset (Space 3) := insert u Θ
  have hΘ'_sph : ∀ θ ∈ Θ', θ ∈ unitSphere 3 := by
    intro θ hθ
    rcases Finset.mem_insert.1 hθ with rfl | hmem
    · exact hu
    · exact hΘ_sph θ hmem
  have hΘ'_sep : IsSeparated (1 / A) Θ' := by
    intro x hx y hy hxy
    rcases Finset.mem_insert.1 hx with rfl | hx' <;>
    rcases Finset.mem_insert.1 hy with rfl | hy'
    · exact (hxy rfl).elim
    · exact hnot y hy'
    · rw [norm_sub_rev]; exact hnot x hx'
    · exact hΘ_sep x hx' y hy' hxy
  have hcard' : Θ'.card = Θ.card + 1 := Finset.card_insert_of_notMem hu_not
  have hle_N : Θ'.card ≤ N_max := hcard_le Θ' hΘ'_sph hΘ'_sep
  have hk_pos : 0 < k_min := by omega
  have hbetter : k_min - 1 ≤ N_max ∧
      ∃ T : Finset (Space 3), T.card = N_max - (k_min - 1) ∧
        (∀ θ ∈ T, θ ∈ unitSphere 3) ∧ IsSeparated (1 / A) T :=
    ⟨by omega, Θ', by omega, hΘ'_sph, hΘ'_sep⟩
  exact Nat.find_min hex_k (by omega : k_min - 1 < k_min) hbetter

/-- Pure finite-combinatorics cross-child matching lemma (Section 6.2):
for any finset `B` with a coloring `c : α → ι` whose largest color class `c_star` has size `n_*`,
there exists a true bipartite matching `M ⊆ B × B` with distinct colors on every edge
and `M.card ≥ B.card - n_*`. -/
private lemma exists_cross_child_matching {α ι : Type*} [DecidableEq α] [DecidableEq ι]
    (B : Finset α) (c : α → ι) (c_star : ι)
    (hmax : ∀ i : ι, (B.filter (fun x => c x = i)).card ≤ (B.filter (fun x => c x = c_star)).card) :
    ∃ M : Finset (α × α),
      (∀ e ∈ M, e.1 ∈ B ∧ e.2 ∈ B ∧ c e.1 ≠ c e.2) ∧
      (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁.1 = e₂.1 → e₁ = e₂) ∧
      (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁.2 = e₂.2 → e₁ = e₂) ∧
      B.card - (B.filter (fun x => c x = c_star)).card ≤ M.card := by
  let C_star : Finset α := B.filter (fun x => c x = c_star)
  let n_star : ℕ := C_star.card
  let n : ℕ := B.card
  by_cases hhalf : n ≤ 2 * n_star
  · let R : Finset α := B \ C_star
    have hR_card : R.card = n - n_star := by
      have hsub : C_star ⊆ B := Finset.filter_subset _ _
      exact Finset.card_sdiff_of_subset hsub
    have hR_le : R.card ≤ C_star.card := by omega
    let eR : R ≃ Fin R.card := Finset.equivFin R
    let eC : C_star ≃ Fin C_star.card := Finset.equivFin C_star
    let f : R → C_star := fun x => eC.symm (Fin.castLE hR_le (eR x))
    have hf_inj : Function.Injective f := fun x₁ x₂ h => by
      have h1 := eC.symm.injective h
      have h2 : eR x₁ = eR x₂ := Fin.ext (by simpa using congr_arg Fin.val h1)
      exact eR.injective h2
    let M : Finset (α × α) := R.attach.image (fun x => (x.1, (f x).1))
    refine ⟨M, ?_, ?_, ?_, ?_⟩
    · intro e he
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.1 he
      have hxR : x.1 ∈ B ∧ x.1 ∉ C_star := Finset.mem_sdiff.1 x.2
      have hyC : (f x).1 ∈ B ∧ c (f x).1 = c_star := Finset.mem_filter.1 (f x).2
      refine ⟨hxR.1, hyC.1, ?_⟩
      intro heq
      exact hxR.2 (Finset.mem_filter.2 ⟨hxR.1, heq.trans hyC.2⟩)
    · intro e₁ he₁ e₂ he₂ hfst
      obtain ⟨x₁, _, rfl⟩ := Finset.mem_image.1 he₁
      obtain ⟨x₂, _, rfl⟩ := Finset.mem_image.1 he₂
      have hx : x₁ = x₂ := Subtype.ext hfst
      subst hx; rfl
    · intro e₁ he₁ e₂ he₂ hsnd
      obtain ⟨x₁, _, rfl⟩ := Finset.mem_image.1 he₁
      obtain ⟨x₂, _, rfl⟩ := Finset.mem_image.1 he₂
      have hf_eq : f x₁ = f x₂ := Subtype.ext hsnd
      have hx : x₁ = x₂ := hf_inj hf_eq
      subst hx; rfl
    · have hM_card : M.card = R.attach.card := by
        refine Finset.card_image_of_injective _ fun x₁ x₂ h => ?_
        exact Subtype.ext (congr_arg Prod.fst h)
      rw [hM_card, Finset.card_attach, hR_card]
  · push Not at hhalf
    have hn_pos : 0 < n := by omega
    have hns_pos : 0 < n_star := by
      by_contra h0
      have hns0 : (B.filter (fun x => c x = c_star)).card = 0 := by
        dsimp [n_star, C_star] at h0; omega
      obtain ⟨x, hx⟩ := Finset.card_pos.1 hn_pos
      have hle := hmax (c x)
      have hpos : 0 < (B.filter (fun y => c y = c x)).card :=
        Finset.card_pos.2 ⟨x, Finset.mem_filter.2 ⟨hx, rfl⟩⟩
      omega
    -- Group `B` by color classes into a flat `Nodup` list `L` of length `n`
    let cols : List ι := (B.image c).toList
    have hcols_nodup : cols.Nodup := Finset.nodup_toList _
    let blk : ι → List α := fun i => (B.filter (fun x => c x = i)).toList
    let L : List α := cols.flatMap blk
    have hL_mem : ∀ x : α, x ∈ L ↔ x ∈ B := by
      intro x
      simp only [L, List.mem_flatMap, cols, Finset.mem_toList, blk, Finset.mem_filter,
        Finset.mem_image]
      constructor
      · rintro ⟨_, _, hxB, _⟩; exact hxB
      · intro hxB; exact ⟨c x, ⟨x, hxB, rfl⟩, hxB, rfl⟩
    have hL_nodup : L.Nodup := by
      rw [List.nodup_flatMap]
      refine ⟨fun i _ => Finset.nodup_toList _, ?_⟩
      refine hcols_nodup.imp_of_mem fun {i} {j} _ _ hij x hxi hxj => ?_
      have hi : c x = i := (Finset.mem_filter.1 (Finset.mem_toList.1 hxi)).2
      have hj : c x = j := (Finset.mem_filter.1 (Finset.mem_toList.1 hxj)).2
      exact hij (hi.symm.trans hj)
    have hL_len : L.length = n := by
      have h1 : L.toFinset = B := by
        ext x; simp [hL_mem]
      dsimp [n]
      rw [← h1, List.toFinset_card_of_nodup hL_nodup]
    -- Helper: any two positions in `L` with the same color have distance `< n_star`
    have hsame_color_dist : ∀ (cs : List ι), cs.Nodup →
        ∀ (p q : ℕ) (hp : p < (cs.flatMap blk).length) (hq : q < (cs.flatMap blk).length),
          p ≤ q → c ((cs.flatMap blk)[p]'hp) = c ((cs.flatMap blk)[q]'hq) →
          q - p < n_star := by
      intro cs
      induction cs with
      | nil => intro _ p _ hp; simp at hp
      | cons i rest ih =>
        intro hnd p q hp hq hpq hceq
        have hnd' := List.nodup_cons.1 hnd
        simp only [List.flatMap_cons] at hp hq hceq ⊢
        by_cases hp_in : p < (blk i).length
        · by_cases hq_in : q < (blk i).length
          · have hlen_le : (blk i).length ≤ n_star := by
              simpa [blk, n_star, C_star] using hmax i
            omega
          · push Not at hq_in
            have hxp : ((blk i ++ rest.flatMap blk)[p]'hp) ∈ blk i := by
              rw [List.getElem_append_left hp_in]
              exact List.getElem_mem hp_in
            have hxq : ((blk i ++ rest.flatMap blk)[q]'hq) ∈ rest.flatMap blk := by
              rw [List.getElem_append_right hq_in]
              exact List.getElem_mem _
            have hcp : c ((blk i ++ rest.flatMap blk)[p]'hp) = i :=
              (Finset.mem_filter.1 (Finset.mem_toList.1 hxp)).2
            obtain ⟨j, hj_mem, hxj⟩ := List.mem_flatMap.1 hxq
            have hcq : c ((blk i ++ rest.flatMap blk)[q]'hq) = j :=
              (Finset.mem_filter.1 (Finset.mem_toList.1 hxj)).2
            have hij : i = j := hcp.symm.trans (hceq.trans hcq)
            exact (hnd'.1 (hij ▸ hj_mem)).elim
        · push Not at hp_in
          have hq_ge : (blk i).length ≤ q := le_trans hp_in hpq
          have hp' : p - (blk i).length < (rest.flatMap blk).length := by
            rw [List.length_append] at hp; omega
          have hq' : q - (blk i).length < (rest.flatMap blk).length := by
            rw [List.length_append] at hq; omega
          rw [List.getElem_append_right hp_in, List.getElem_append_right hq_ge] at hceq
          have hres := ih hnd'.2 (p - (blk i).length) (q - (blk i).length) hp' hq' (by omega) hceq
          omega
    -- Cyclic shift by `n_star` gives a perfect matching of size `n`!
    let idxFn : Fin n → α := fun p => L[p.val]'(by omega)
    have hidx_inj : Function.Injective idxFn := fun p₁ p₂ h => by
      have hval := (List.Nodup.getElem_inj_iff hL_nodup).1 h
      exact Fin.ext hval
    let rot : Fin n → Fin n := fun p => ⟨(p.val + n_star) % n, Nat.mod_lt _ hn_pos⟩
    have hrot_inj : Function.Injective rot := fun p₁ p₂ h => by
      have hmod : (p₁.val + n_star) % n = (p₂.val + n_star) % n := congr_arg Fin.val h
      have hlt1 : p₁.val < n := p₁.isLt
      have hlt2 : p₂.val < n := p₂.isLt
      have hns_lt : n_star < n := by omega
      apply Fin.ext
      by_cases h1 : p₁.val + n_star < n <;> by_cases h2 : p₂.val + n_star < n
      · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hmod; omega
      · rw [Nat.mod_eq_of_lt h1] at hmod
        have h2' : (p₂.val + n_star) % n = p₂.val + n_star - n := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [h2'] at hmod; omega
      · rw [Nat.mod_eq_of_lt h2] at hmod
        have h1' : (p₁.val + n_star) % n = p₁.val + n_star - n := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [h1'] at hmod; omega
      · have h1' : (p₁.val + n_star) % n = p₁.val + n_star - n := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        have h2' : (p₂.val + n_star) % n = p₂.val + n_star - n := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [h1', h2'] at hmod; omega
    let M : Finset (α × α) := Finset.univ.image (fun p : Fin n => (idxFn p, idxFn (rot p)))
    refine ⟨M, ?_, ?_, ?_, ?_⟩
    · intro e he
      obtain ⟨p, _, rfl⟩ := Finset.mem_image.1 he
      have h1 : idxFn p ∈ B := (hL_mem _).1 (List.getElem_mem _)
      have h2 : idxFn (rot p) ∈ B := (hL_mem _).1 (List.getElem_mem _)
      refine ⟨h1, h2, ?_⟩
      intro hceq
      have hltp : p.val < n := p.isLt
      have hlen_flat : (cols.flatMap blk).length = n := hL_len
      by_cases hwrap : p.val + n_star < n
      · have hq : (rot p).val = p.val + n_star := Nat.mod_eq_of_lt hwrap
        have hdist := hsame_color_dist cols hcols_nodup p.val (rot p).val
          (by omega) (by omega) (by omega) hceq
        omega
      · have hq : (rot p).val = p.val + n_star - n := by
          dsimp [rot]
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        have hdist := hsame_color_dist cols hcols_nodup (rot p).val p.val
          (by omega) (by omega) (by omega) hceq.symm
        omega
    · intro e₁ he₁ e₂ he₂ hfst
      obtain ⟨p₁, _, rfl⟩ := Finset.mem_image.1 he₁
      obtain ⟨p₂, _, rfl⟩ := Finset.mem_image.1 he₂
      have hp : p₁ = p₂ := hidx_inj hfst
      subst hp; rfl
    · intro e₁ he₁ e₂ he₂ hsnd
      obtain ⟨p₁, _, rfl⟩ := Finset.mem_image.1 he₁
      obtain ⟨p₂, _, rfl⟩ := Finset.mem_image.1 he₂
      have hp : p₁ = p₂ := hrot_inj (hidx_inj hsnd)
      subst hp; rfl
    · have hM_card : M.card = (Finset.univ : Finset (Fin n)).card :=
        Finset.card_image_of_injective _ fun p₁ p₂ h => hidx_inj (congr_arg Prod.fst h)
      rw [hM_card, Finset.card_univ, Fintype.card_fin]
      omega

/-- **Section 6.2 Deleted-Direction Count via `Matching3D`**:
Applies `Matching3D.thm_1_7_i_four_light_cone_matching_proved` across the `101³` congruence
classes of `K²`-cubes `q` to bound the total number of deleted `(P, θ)` pairs by
`C_del * N * H^{9/10}`. -/
private lemma child_deletion_count_le :
    ∃ C_del : ℝ, 0 < C_del ∧
      ∀ {ι : Type*} [DecidableEq ι]
        (H N A η₀ γ κ τ : ℝ) (P_star : Param 3)
        (Y : Finset (Param 3)) (Θ : Finset (Space 3))
        (childOf : Param 3 → ι)
        (e₁ e₂ : Space 3 → Space 3),
        2 ≤ H →
        0 < η₀ → η₀ ≤ 1 / 100000 →
        0 < γ → γ ≤ 1 / 100000 →
        0 < κ → κ ≤ 1 / 100000 →
        0 ≤ τ → τ ≤ 1 / 100000 →
        H ^ ((1 - τ) / 2) ≤ A → A ≤ H ^ ((1 : ℝ) / 2) →
        0 ≤ N → N ≤ H ^ (1 + η₀) →
        (∀ P ∈ Y, euclidParamNorm (P - P_star) < 4 * H) →
        (Y.card : ℝ) ≤ N →
        FrostmanBallBound (H ^ η₀) H Y →
        (∀ P ∈ Y, ∀ Q ∈ Y, childOf P ≠ childOf Q → H ^ (1 - 4 * γ) ≤ euclidParamNorm (P - Q)) →
        (∀ θ ∈ Θ, θ ∈ unitSphere 3) →
        IsSeparated (1 / A) Θ →
        (∀ θ ∈ Θ, ‖e₁ θ‖ = 1 ∧ ‖e₂ θ‖ = 1 ∧
          (∀ v : Space 3, v = (inner ℝ v (e₁ θ)) • e₁ θ + (inner ℝ v (e₂ θ)) • e₂ θ + (inner ℝ v θ) • θ)) →
        let K2 : ℝ := H ^ (2 * κ)
        let qIdx : Param 3 → Space 3 → Fin 3 → ℤ := fun P θ j =>
          match j with
          | 0 => Int.floor (piProj θ (P - P_star) / K2)
          | 1 => Int.floor (inner ℝ (P.1 - P_star.1) (e₁ θ) / (A * K2))
          | 2 => Int.floor (inner ℝ (P.1 - P_star.1) (e₂ θ) / (A * K2))
        let bigBox : Space 3 → (Fin 3 → ℤ) → Finset (Param 3) := fun θ q =>
          Y.filter (fun P => ∀ j : Fin 3, |qIdx P θ j - q j| ≤ 50)
        ∀ (c_star : Space 3 → (Fin 3 → ℤ) → ι),
          (∀ θ ∈ Θ, ∀ q : Fin 3 → ℤ, ∀ c : ι,
            ((bigBox θ q).filter (fun P => childOf P = c)).card ≤
            ((bigBox θ q).filter (fun P => childOf P = c_star θ q)).card) →
          (((Y ×ˢ Θ).filter (fun p =>
            ∃ q : Fin 3 → ℤ,
              (∀ j : Fin 3, |qIdx p.1 p.2 j - q j| ≤ 12) ∧
              childOf p.1 ≠ c_star p.2 q)).card : ℝ) ≤
            C_del * N * H ^ ((9 : ℝ) / 10) := by
  obtain ⟨C_match, hC_match_pos, hMatch⟩ :=
    thm_1_7_i_four_light_cone_matching_proved 4 300 1 (by norm_num) (by norm_num) (by norm_num)
  refine ⟨(101 ^ 3 : ℝ) * C_match, mul_pos (by norm_num) hC_match_pos, ?_⟩
  intro ι _ H N A η₀ γ κ τ P_star Y Θ childOf e₁ e₂
    hH hη0 hη1 hγ0 hγ1 hκ0 hκ1 hτ0 hτ1 hA_lo hA_hi hN0 hN_hi
    hY_ball hY_card hY_frost hchild_sep hΘ_sph hΘ_sep hframe
    K2 qIdx bigBox c_star hmax
  have hH_pos : 0 < H := by linarith
  have hK2_pos : 0 < K2 := Real.rpow_pos_of_pos hH_pos _
  have hA_pos : 0 < A := lt_of_lt_of_le (Real.rpow_pos_of_pos hH_pos _) hA_lo
  -- Shifted copy `Y0 = Y - P_star` inside `paramBall 0 (4 * H)`
  let shift : Param 3 → Param 3 := fun P => P - P_star
  have hshift_inj : Function.Injective shift := fun P Q h => sub_left_injective h
  let Y0 : Finset (Param 3) := Y.image shift
  have hY0_ball : ∀ P ∈ Y0, P ∈ paramBall 0 (4 * H) := by
    intro P hP
    obtain ⟨P', hP', rfl⟩ := Finset.mem_image.1 hP
    simpa [paramBall, shift] using hY_ball P' hP'
  have hY0_card : (Y0.card : ℝ) ≤ N := by
    rw [Finset.card_image_of_injective Y hshift_inj]
    exact hY_card
  have hY0_frost : FrostmanBallBound (H ^ η₀) H Y0 := by
    intro x h hh1 hhH
    have hfilt : (Y0.filter (fun P => euclidParamNorm (P - x) < h)) =
        (Y.filter (fun P' => euclidParamNorm (P' - (x + P_star)) < h)).image shift := by
      ext P
      simp only [Finset.mem_filter, Finset.mem_image, Y0, shift]
      constructor
      · rintro ⟨⟨P', hP', rfl⟩, hdist⟩
        refine ⟨P', ⟨hP', ?_⟩, rfl⟩
        have heq : P' - (x + P_star) = (P' - P_star) - x := by abel
        rwa [heq]
      · rintro ⟨P', ⟨hP', hdist⟩, rfl⟩
        refine ⟨⟨P', hP', rfl⟩, ?_⟩
        have heq : (P' - P_star) - x = P' - (x + P_star) := by abel
        rwa [heq]
    rw [hfilt, Finset.card_image_of_injective _ hshift_inj]
    exact hY_frost (x + P_star) h hh1 hhH
  -- Active `q` vectors: those within `≤ 12` of some `qIdx P θ` for `P ∈ Y, θ ∈ Θ`
  let offs : Finset (Fin 3 → ℤ) :=
    Fintype.piFinset fun _ : Fin 3 => Finset.Icc (-12 : ℤ) 12
  let activeQ : Space 3 → Finset (Fin 3 → ℤ) := fun θ =>
    (Y ×ˢ offs).image (fun p => fun j => qIdx p.1 θ j + p.2 j)
  -- For each `(θ, q)` pick a cross-child matching `M_box θ q` of `bigBox θ q`
  let M_box : Space 3 → (Fin 3 → ℤ) → Finset (Param 3 × Param 3) := fun θ q =>
    if hθ : θ ∈ Θ then
      Classical.choose (exists_cross_child_matching (bigBox θ q) childOf (c_star θ q) (hmax θ hθ q))
    else ∅
  have hM_box_spec : ∀ θ ∈ Θ, ∀ q : Fin 3 → ℤ,
      (∀ e ∈ M_box θ q, e.1 ∈ bigBox θ q ∧ e.2 ∈ bigBox θ q ∧ childOf e.1 ≠ childOf e.2) ∧
      (∀ e₁ ∈ M_box θ q, ∀ e₂ ∈ M_box θ q, e₁.1 = e₂.1 → e₁ = e₂) ∧
      (∀ e₁ ∈ M_box θ q, ∀ e₂ ∈ M_box θ q, e₁.2 = e₂.2 → e₁ = e₂) ∧
      (bigBox θ q).card - ((bigBox θ q).filter (fun P => childOf P = c_star θ q)).card ≤
        (M_box θ q).card := by
    intro θ hθ q
    simp only [M_box, hθ, ↓reduceDIte]
    exact Classical.choose_spec
      (exists_cross_child_matching (bigBox θ q) childOf (c_star θ q) (hmax θ hθ q))
  -- Partition `activeQ θ` by residue modulo `101` in each of the 3 coordinates
  let res101 : (Fin 3 → ℤ) → (Fin 3 → Fin 101) := fun q j =>
    ⟨Int.toNat (q j % 101), by
      have h0 : 0 ≤ q j % 101 := Int.emod_nonneg (q j) (by norm_num)
      have h1 : q j % 101 < 101 := Int.emod_lt_of_pos (q j) (by norm_num)
      omega⟩
  have hdisj_boxes : ∀ θ, ∀ q₁ q₂ : Fin 3 → ℤ,
      res101 q₁ = res101 q₂ → q₁ ≠ q₂ → Disjoint (bigBox θ q₁) (bigBox θ q₂) := by
    intro θ q₁ q₂ hres hne
    rw [Finset.disjoint_left]
    intro P hP1 hP2
    have h1 := (Finset.mem_filter.1 hP1).2
    have h2 := (Finset.mem_filter.1 hP2).2
    have hex : ∃ j : Fin 3, q₁ j ≠ q₂ j := by
      by_contra hall
      push Not at hall
      exact hne (funext hall)
    obtain ⟨j, hj⟩ := hex
    have hmod_eq : q₁ j % 101 = q₂ j % 101 := by
      have hval := congr_arg (fun f : Fin 3 → Fin 101 => (f j).val) hres
      dsimp [res101] at hval
      have h10 : 0 ≤ q₁ j % 101 := Int.emod_nonneg _ (by norm_num)
      have h20 : 0 ≤ q₂ j % 101 := Int.emod_nonneg _ (by norm_num)
      omega
    have h1j := h1 j
    have h2j := h2 j
    have hdiff : |q₁ j - q₂ j| ≤ 100 := by
      have := abs_sub_le (q₁ j) (qIdx P θ j) (q₂ j)
      rw [abs_sub_comm (q₁ j) (qIdx P θ j)] at this
      linarith
    have hdvd : (101 : ℤ) ∣ (q₁ j - q₂ j) := Int.dvd_iff_emod_eq_zero.2 (by
      rw [Int.sub_emod, hmod_eq, sub_self, Int.zero_emod])
    obtain ⟨m, hm⟩ := hdvd
    have hm0 : m ≠ 0 := fun hm0 => hj (by rw [hm0, mul_zero] at hm; omega)
    have habs : 101 ≤ |q₁ j - q₂ j| := by
      rw [hm, abs_mul, abs_of_pos (by norm_num : (0 : ℤ) < 101)]
      have hm1 : 1 ≤ |m| := Int.one_le_abs hm0
      linarith
    omega
  -- For each residue class `r`, the union of `M_box θ q` over `θ ∈ Θ` and `q ∈ activeQ θ` with `res101 q = r`
  -- forms a single `IsDirectionMatching Y0 Y0 Θ`
  let M_class : (Fin 3 → Fin 101) → Finset ((Param 3 × Space 3) × (Param 3 × Space 3)) := fun r =>
    Θ.biUnion fun θ =>
      ((activeQ θ).filter (fun q => res101 q = r)).biUnion fun q =>
        (M_box θ q).image fun e => ((shift e.1, θ), (shift e.2, θ))
  have hM_class_bound : ∀ r : Fin 3 → Fin 101,
      ((M_class r).card : ℝ) ≤ C_match * N * H ^ ((9 : ℝ) / 10) := by
    intro r
    refine hMatch H N A η₀ γ κ τ hH hη0 hη1 hγ0 hγ1 hκ0 hκ1 hτ0 hτ1 hA_lo hA_hi hN0 hN_hi
      Y0 Y0 Θ (M_class r) hY0_ball hY0_ball hY0_card hY0_card hY0_frost hΘ_sph hΘ_sep ?_ ?_
    · -- Verify `IsDirectionMatching Y0 Y0 Θ (M_class r)`
      refine ⟨?_, ?_, ?_⟩
      · intro edge hedge
        simp only [M_class, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_image] at hedge
        obtain ⟨θ, hθ, q, ⟨_, _⟩, e, he, rfl⟩ := hedge
        have hspec := (hM_box_spec θ hθ q).1 e he
        exact ⟨Finset.mem_image_of_mem shift (Finset.mem_filter.1 hspec.1).1,
          Finset.mem_image_of_mem shift (Finset.mem_filter.1 hspec.2.1).1, hθ, rfl⟩
      · intro edge₁ hedge₁ edge₂ hedge₂ hfst
        simp only [M_class, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_image] at hedge₁ hedge₂
        obtain ⟨θ₁, hθ₁, q₁, ⟨_, hr₁⟩, e₁, he₁, rfl⟩ := hedge₁
        obtain ⟨θ₂, hθ₂, q₂, ⟨_, hr₂⟩, e₂, he₂, rfl⟩ := hedge₂
        have hθ_eq : θ₁ = θ₂ := congr_arg Prod.snd hfst
        subst hθ_eq
        have he1_eq : e₁.1 = e₂.1 := hshift_inj (congr_arg Prod.fst hfst)
        have hq_eq : q₁ = q₂ := by
          by_contra hne
          have hdisj := hdisj_boxes θ₁ q₁ q₂ (hr₁.trans hr₂.symm) hne
          have h1 := (hM_box_spec θ₁ hθ₁ q₁).1 e₁ he₁
          have h2 := (hM_box_spec θ₁ hθ₁ q₂).1 e₂ he₂
          rw [← he1_eq] at h2
          exact (Finset.disjoint_left.1 hdisj) h1.1 h2.1
        subst hq_eq
        have he_eq : e₁ = e₂ := (hM_box_spec θ₁ hθ₁ q₁).2.1 e₁ he₁ e₂ he₂ he1_eq
        subst he_eq; rfl
      · intro edge₁ hedge₁ edge₂ hedge₂ hsnd
        simp only [M_class, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_image] at hedge₁ hedge₂
        obtain ⟨θ₁, hθ₁, q₁, ⟨_, hr₁⟩, e₁, he₁, rfl⟩ := hedge₁
        obtain ⟨θ₂, hθ₂, q₂, ⟨_, hr₂⟩, e₂, he₂, rfl⟩ := hedge₂
        have hθ_eq : θ₁ = θ₂ := congr_arg Prod.snd hsnd
        subst hθ_eq
        have he2_eq : e₁.2 = e₂.2 := hshift_inj (congr_arg Prod.fst hsnd)
        have hq_eq : q₁ = q₂ := by
          by_contra hne
          have hdisj := hdisj_boxes θ₁ q₁ q₂ (hr₁.trans hr₂.symm) hne
          have h1 := (hM_box_spec θ₁ hθ₁ q₁).1 e₁ he₁
          have h2 := (hM_box_spec θ₁ hθ₁ q₂).1 e₂ he₂
          rw [← he2_eq] at h2
          exact (Finset.disjoint_left.1 hdisj) h1.2.1 h2.2.1
        subst hq_eq
        have he_eq : e₁ = e₂ := (hM_box_spec θ₁ hθ₁ q₁).2.2.1 e₁ he₁ e₂ he₂ he2_eq
        subst he_eq; rfl
    · -- Verify edge separation and phase-space proximity conditions
      intro edge hedge
      simp only [M_class, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_image] at hedge
      obtain ⟨θ, hθ, q, ⟨_, _⟩, e, he, rfl⟩ := hedge
      have hspec := (hM_box_spec θ hθ q).1 e he
      have h1Y : e.1 ∈ Y := (Finset.mem_filter.1 hspec.1).1
      have h2Y : e.2 ∈ Y := (Finset.mem_filter.1 hspec.2.1).1
      have h1q := (Finset.mem_filter.1 hspec.1).2
      have h2q := (Finset.mem_filter.1 hspec.2.1).2
      have hdiff_eq : shift e.1 - shift e.2 = e.1 - e.2 := by dsimp [shift]; abel
      refine ⟨?_, ?_, ?_⟩
      · rw [hdiff_eq]; exact hchild_sep e.1 h1Y e.2 h2Y hspec.2.2
      · rw [hdiff_eq]
        have h0 := abs_sub_le (qIdx e.1 θ 0) (q 0) (qIdx e.2 θ 0)
        rw [abs_sub_comm (q 0) (qIdx e.2 θ 0)] at h0
        have h0_le : |qIdx e.1 θ 0 - qIdx e.2 θ 0| ≤ 100 := by linarith [h1q 0, h2q 0]
        have hf1_lo : ((qIdx e.1 θ 0 : ℤ) : ℝ) ≤ piProj θ (e.1 - P_star) / K2 := Int.floor_le _
        have hf1_hi : piProj θ (e.1 - P_star) / K2 < ((qIdx e.1 θ 0 : ℤ) : ℝ) + 1 := Int.lt_floor_add_one _
        have hf2_lo : ((qIdx e.2 θ 0 : ℤ) : ℝ) ≤ piProj θ (e.2 - P_star) / K2 := Int.floor_le _
        have hf2_hi : piProj θ (e.2 - P_star) / K2 < ((qIdx e.2 θ 0 : ℤ) : ℝ) + 1 := Int.lt_floor_add_one _
        have h0_r : |((qIdx e.1 θ 0 : ℤ) : ℝ) - ((qIdx e.2 θ 0 : ℤ) : ℝ)| ≤ 100 := by
          exact_mod_cast h0_le
        have hpi_sub : piProj θ (e.1 - e.2) = piProj θ (e.1 - P_star) - piProj θ (e.2 - P_star) := by
          unfold piProj
          simp [inner_sub_left]
          ring
        rw [hpi_sub]
        have hdiv : |piProj θ (e.1 - P_star) - piProj θ (e.2 - P_star)| / K2 ≤ 101 := by
          rw [← abs_of_pos hK2_pos, ← abs_div, sub_div]
          rw [abs_le] at h0_r ⊢
          constructor <;> linarith
        have hmul : |piProj θ (e.1 - P_star) - piProj θ (e.2 - P_star)| ≤ 101 * K2 :=
          (div_le_iff₀ hK2_pos).1 hdiv
        linarith
      · have hfst_eq : (shift e.1).1 - (shift e.2).1 = e.1.1 - e.2.1 := by dsimp [shift]; abel
        rw [hfst_eq]
        obtain ⟨he1n, he2n, hspan⟩ := hframe θ hθ
        have horth_le : ∀ v : Space 3,
            ‖orthProj θ v‖ ≤ |inner ℝ v (e₁ θ)| + |inner ℝ v (e₂ θ)| := by
          intro v
          have horth_eq : orthProj θ v = (inner ℝ v (e₁ θ)) • e₁ θ + (inner ℝ v (e₂ θ)) • e₂ θ := by
            unfold orthProj
            nth_rw 1 [hspan v]
            abel
          rw [horth_eq]
          calc
            ‖(inner ℝ v (e₁ θ)) • e₁ θ + (inner ℝ v (e₂ θ)) • e₂ θ‖
              ≤ ‖(inner ℝ v (e₁ θ)) • e₁ θ‖ + ‖(inner ℝ v (e₂ θ)) • e₂ θ‖ := norm_add_le _ _
            _ = |inner ℝ v (e₁ θ)| + |inner ℝ v (e₂ θ)| := by
              rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, he1n, he2n,
                mul_one, mul_one]
        have hAK2_pos : 0 < A * K2 := mul_pos hA_pos hK2_pos
        have hcomp_le : ∀ (j : Fin 3) (u : Space 3),
            (j = 1 → u = e₁ θ) → (j = 2 → u = e₂ θ) → (j = 1 ∨ j = 2) →
            |inner ℝ (e.1.1 - e.2.1) u| ≤ 101 * (A * K2) := by
          intro j u hj1 hj2 hj12
          have hqdiff := abs_sub_le (qIdx e.1 θ j) (q j) (qIdx e.2 θ j)
          rw [abs_sub_comm (q j) (qIdx e.2 θ j)] at hqdiff
          have hq_le : |qIdx e.1 θ j - qIdx e.2 θ j| ≤ 100 := by linarith [h1q j, h2q j]
          have hq_r : |((qIdx e.1 θ j : ℤ) : ℝ) - ((qIdx e.2 θ j : ℤ) : ℝ)| ≤ 100 := by
            exact_mod_cast hq_le
          have hval_eq : ∀ P : Param 3, qIdx P θ j = Int.floor (inner ℝ (P.1 - P_star.1) u / (A * K2)) := by
            intro P
            rcases hj12 with rfl | rfl
            · rw [hj1 rfl]
            · rw [hj2 rfl]
          have hf1_lo : ((qIdx e.1 θ j : ℤ) : ℝ) ≤ inner ℝ (e.1.1 - P_star.1) u / (A * K2) := by
            rw [hval_eq e.1]; exact Int.floor_le _
          have hf1_hi : inner ℝ (e.1.1 - P_star.1) u / (A * K2) < ((qIdx e.1 θ j : ℤ) : ℝ) + 1 := by
            rw [hval_eq e.1]; exact Int.lt_floor_add_one _
          have hf2_lo : ((qIdx e.2 θ j : ℤ) : ℝ) ≤ inner ℝ (e.2.1 - P_star.1) u / (A * K2) := by
            rw [hval_eq e.2]; exact Int.floor_le _
          have hf2_hi : inner ℝ (e.2.1 - P_star.1) u / (A * K2) < ((qIdx e.2 θ j : ℤ) : ℝ) + 1 := by
            rw [hval_eq e.2]; exact Int.lt_floor_add_one _
          have hlin : inner ℝ (e.1.1 - e.2.1) u =
              inner ℝ (e.1.1 - P_star.1) u - inner ℝ (e.2.1 - P_star.1) u := by
            have : e.1.1 - e.2.1 = (e.1.1 - P_star.1) - (e.2.1 - P_star.1) := by abel
            rw [this, inner_sub_left]
          rw [hlin]
          have hdiv : |inner ℝ (e.1.1 - P_star.1) u - inner ℝ (e.2.1 - P_star.1) u| / (A * K2) ≤ 101 := by
            rw [← abs_of_pos hAK2_pos, ← abs_div, sub_div]
            rw [abs_le] at hq_r ⊢
            constructor <;> linarith
          exact (div_le_iff₀ hAK2_pos).1 hdiv
        have hc1 := hcomp_le 1 (e₁ θ) (fun _ => rfl) (fun h => by cases h) (Or.inl rfl)
        have hc2 := hcomp_le 2 (e₂ θ) (fun h => by cases h) (fun _ => rfl) (Or.inr rfl)
        have hAK2_le : A * K2 ≤ H ^ ((1 : ℝ) / 2 + 2 * κ) := by
          rw [Real.rpow_add hH_pos]
          exact mul_le_mul_of_nonneg_right hA_hi hK2_pos.le
        have hnorm_le := horth_le (e.1.1 - e.2.1)
        linarith
  -- Relate the deleted `(P, θ)` count to `∑ r, (M_class r).card`
  let Del : Finset (Param 3 × Space 3) := (Y ×ˢ Θ).filter (fun p =>
    ∃ q : Fin 3 → ℤ,
      (∀ j : Fin 3, |qIdx p.1 p.2 j - q j| ≤ 12) ∧
      childOf p.1 ≠ c_star p.2 q)
  have hDel_le : Del.card ≤ ∑ r : Fin 3 → Fin 101, (M_class r).card := by
    -- Every `p = (P, θ) ∈ Del` belongs to `bigBox θ q \ C_star(θ, q)` for some `q ∈ activeQ θ`
    have hDel_sub : Del ⊆
        Θ.biUnion fun θ =>
          (activeQ θ).biUnion fun q =>
            ((bigBox θ q).filter (fun P => childOf P ≠ c_star θ q)).image (fun P => (P, θ)) := by
      intro p hp
      obtain ⟨hpYT, q, hq12, hqne⟩ := Finset.mem_filter.1 hp
      obtain ⟨hPY, hθΘ⟩ := Finset.mem_product.1 hpYT
      simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter, bigBox]
      refine ⟨p.2, hθΘ, q, ?_, p.1, ⟨⟨hPY, fun j => by linarith [hq12 j]⟩, hqne⟩, rfl⟩
      simp only [activeQ, Finset.mem_image, Finset.mem_product, offs, Fintype.mem_piFinset,
        Finset.mem_Icc]
      refine ⟨(p.1, fun j => q j - qIdx p.1 p.2 j), ⟨hPY, fun j => ?_⟩, ?_⟩
      · dsimp only
        have hj := abs_le.1 (hq12 j)
        omega
      · ext j; simp
    have hcard_step1 : Del.card ≤ ∑ θ ∈ Θ, ∑ q ∈ activeQ θ,
        ((bigBox θ q).filter (fun P => childOf P ≠ c_star θ q)).card := by
      calc
        Del.card ≤ (Θ.biUnion fun θ =>
            (activeQ θ).biUnion fun q =>
              ((bigBox θ q).filter (fun P => childOf P ≠ c_star θ q)).image (fun P => (P, θ))).card :=
          Finset.card_le_card hDel_sub
        _ ≤ ∑ θ ∈ Θ, ((activeQ θ).biUnion fun q =>
              ((bigBox θ q).filter (fun P => childOf P ≠ c_star θ q)).image (fun P => (P, θ))).card :=
          Finset.card_biUnion_le
        _ ≤ ∑ θ ∈ Θ, ∑ q ∈ activeQ θ,
              (((bigBox θ q).filter (fun P => childOf P ≠ c_star θ q)).image (fun P => (P, θ))).card :=
          Finset.sum_le_sum fun θ _ => Finset.card_biUnion_le
        _ ≤ ∑ θ ∈ Θ, ∑ q ∈ activeQ θ,
              ((bigBox θ q).filter (fun P => childOf P ≠ c_star θ q)).card :=
          Finset.sum_le_sum fun θ _ => Finset.sum_le_sum fun q _ => Finset.card_image_le
    have hcard_step2 : (∑ θ ∈ Θ, ∑ q ∈ activeQ θ,
        ((bigBox θ q).filter (fun P => childOf P ≠ c_star θ q)).card) ≤
        ∑ θ ∈ Θ, ∑ q ∈ activeQ θ, (M_box θ q).card := by
      refine Finset.sum_le_sum fun θ hθ => Finset.sum_le_sum fun q _ => ?_
      have hcomp := Finset.card_filter_add_card_filter_not
        (s := bigBox θ q) (p := fun P => childOf P = c_star θ q)
      have hspec := (hM_box_spec θ hθ q).2.2.2
      simp only [ne_eq]
      omega
    -- Exact disjointness gives `(M_class r).card = ∑ θ ∈ Θ, ∑ q ∈ (activeQ θ).filter (res101 q = r), (M_box θ q).card`
    have hM_class_card : ∀ r : Fin 3 → Fin 101,
        (M_class r).card = ∑ θ ∈ Θ, ∑ q ∈ (activeQ θ).filter (fun q => res101 q = r), (M_box θ q).card := by
      intro r
      dsimp only [M_class]
      rw [Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun θ hθ => ?_
        rw [Finset.card_biUnion]
        · refine Finset.sum_congr rfl fun q _ => ?_
          refine Finset.card_image_of_injective _ fun e₁ e₂ h => ?_
          have h1 : e₁.1 = e₂.1 := hshift_inj (congr_arg (fun z => z.1.1) h)
          have h2 : e₁.2 = e₂.2 := hshift_inj (congr_arg (fun z => z.2.1) h)
          exact Prod.ext h1 h2
        · intro q₁ hq₁ q₂ hq₂ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro edge he1 he2
          obtain ⟨e₁, he₁, rfl⟩ := Finset.mem_image.1 he1
          obtain ⟨e₂, he₂, hEq⟩ := Finset.mem_image.1 he2
          have h1eq : e₁.1 = e₂.1 := hshift_inj (congr_arg (fun z => z.1.1) hEq.symm)
          have hbox1 := ((hM_box_spec θ hθ q₁).1 e₁ he₁).1
          have hbox2 := ((hM_box_spec θ hθ q₂).1 e₂ he₂).1
          rw [← h1eq] at hbox2
          exact Finset.disjoint_left.1
            (hdisj_boxes θ q₁ q₂ ((Finset.mem_filter.1 hq₁).2.trans (Finset.mem_filter.1 hq₂).2.symm) hne)
            hbox1 hbox2
      · intro θ₁ _ θ₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro edge he1 he2
        simp only [Finset.mem_biUnion, Finset.mem_image] at he1 he2
        obtain ⟨_, _, _, _, rfl⟩ := he1
        obtain ⟨_, _, _, _, hEq⟩ := he2
        exact hne (congr_arg (fun z => z.1.2) hEq).symm
    have hsum_part : (∑ θ ∈ Θ, ∑ q ∈ activeQ θ, (M_box θ q).card) =
        ∑ r : Fin 3 → Fin 101, (M_class r).card := by
      simp_rw [hM_class_card]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun θ _ => ?_
      rw [← Finset.sum_fiberwise_of_maps_to (g := res101) (t := Finset.univ)
        (fun _ _ => Finset.mem_univ _)]
    exact hcard_step1.trans (hcard_step2.trans hsum_part.le)
  have hDel_real : (Del.card : ℝ) ≤ ∑ r : Fin 3 → Fin 101, ((M_class r).card : ℝ) := by
    exact_mod_cast hDel_le
  calc
    (Del.card : ℝ) ≤ ∑ r : Fin 3 → Fin 101, ((M_class r).card : ℝ) := hDel_real
    _ ≤ ∑ _r : Fin 3 → Fin 101, (C_match * N * H ^ ((9 : ℝ) / 10)) :=
        Finset.sum_le_sum fun r _ => hM_class_bound r
    _ = ((101 ^ 3 : ℝ) * C_match) * N * H ^ ((9 : ℝ) / 10) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring

/-- **Section 6.3 Step 3 Sphere-Cube Shell Counting in `ℝ³`**:
For any center `Y ∈ ℝ³`, radius `R`, and cube side `T > 0` with `22 * T ≤ R`,
at most `1600 * (R / T)²` shifted spatial cubes of side `T` have center `x₀` within
`|‖x₀ - Y‖ - R| ≤ 20 * T`. -/
private lemma sphere_shell_cube_count_le :
      ∀ (v : Space 3) (T : ℝ) (Y : Space 3) (R : ℝ) (I : Finset (Fin 3 → ℤ)),
        0 < T → 22 * T ≤ R →
        (∀ idx ∈ I,
          let x₀ : Space 3 := (WithLp.equiv 2 (Fin 3 → ℝ)).symm
            (fun i => v i + ((idx i : ℝ) + 1 / 2) * T)
          |‖x₀ - Y‖ - R| ≤ 20 * T) →
        (I.card : ℝ) ≤ 1600 * (R / T) ^ 2 := by
  intro v T Y R I hT hTR hI
  let centerOf : (Fin 3 → ℤ) → Space 3 := fun idx =>
    (WithLp.equiv 2 (Fin 3 → ℝ)).symm (fun i => v i + ((idx i : ℝ) + 1 / 2) * T)
  let cube : (Fin 3 → ℤ) → Set (Space 3) := fun idx =>
    {z : Space 3 | ∀ i : Fin 3, v i + (idx i : ℝ) * T ≤ z i ∧ z i < v i + ((idx i : ℝ) + 1) * T}
  let inBall : (Fin 3 → ℤ) → Set (Space 3) := fun idx => Metric.ball (centerOf idx) (T / 2)
  have hinBall_sub : ∀ idx : Fin 3 → ℤ, inBall idx ⊆ cube idx := by
    intro idx z hz
    rw [Metric.mem_ball, dist_eq_norm] at hz
    intro i
    have hcoord : |z i - (centerOf idx) i| ≤ ‖z - centerOf idx‖ := by
      have h1 := PiLp.norm_apply_le (z - centerOf idx) i
      simpa [Real.norm_eq_abs] using h1
    have hlt : |z i - (centerOf idx) i| < T / 2 := lt_of_le_of_lt hcoord hz
    rw [abs_lt] at hlt
    have hci : (centerOf idx) i = v i + ((idx i : ℝ) + 1 / 2) * T := rfl
    rw [hci] at hlt
    constructor <;> linarith
  have hinBall_disj : PairwiseDisjoint (I : Set (Fin 3 → ℤ)) inBall := by
    intro idx₁ _ idx₂ _ hne
    change Disjoint _ _
    rw [Set.disjoint_left]
    intro z hz1 hz2
    have hc1 := hinBall_sub idx₁ hz1
    have hc2 := hinBall_sub idx₂ hz2
    have hex : ∃ i : Fin 3, idx₁ i ≠ idx₂ i := by
      by_contra hall; push Not at hall; exact hne (funext hall)
    obtain ⟨i, hi⟩ := hex
    have h1 := hc1 i
    have h2 := hc2 i
    rcases lt_or_gt_of_ne hi with hlt | hgt
    · have hle : (idx₁ i : ℝ) + 1 ≤ (idx₂ i : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hlt
      nlinarith
    · have hle : (idx₂ i : ℝ) + 1 ≤ (idx₁ i : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hgt
      nlinarith
  let shell : Set (Space 3) := Metric.closedBall Y (R + 22 * T) \ Metric.ball Y (R - 22 * T)
  have hsub_shell : (⋃ idx ∈ I, inBall idx) ⊆ shell := by
    intro z hz
    simp only [Set.mem_iUnion] at hz
    obtain ⟨idx, hidx, hzb⟩ := hz
    have hzx0 : ‖z - centerOf idx‖ < T / 2 := by
      rwa [Metric.mem_ball, dist_eq_norm] at hzb
    have hx0_shell : |‖centerOf idx - Y‖ - R| ≤ 20 * T := hI idx hidx
    rw [abs_le] at hx0_shell
    have htri1 : ‖z - Y‖ ≤ ‖z - centerOf idx‖ + ‖centerOf idx - Y‖ := by
      have : z - Y = (z - centerOf idx) + (centerOf idx - Y) := by abel
      rw [this]; exact norm_add_le _ _
    have htri2 : ‖centerOf idx - Y‖ ≤ ‖z - centerOf idx‖ + ‖z - Y‖ := by
      have : centerOf idx - Y = (centerOf idx - z) + (z - Y) := by abel
      rw [this]
      calc ‖(centerOf idx - z) + (z - Y)‖ ≤ ‖centerOf idx - z‖ + ‖z - Y‖ := norm_add_le _ _
        _ = ‖z - centerOf idx‖ + ‖z - Y‖ := by rw [norm_sub_rev]
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_eq_norm]; linarith
    · rw [Metric.mem_ball, dist_eq_norm, not_lt]; linarith
  set B1 : ℝ≥0∞ := volume (Metric.ball (0 : Space 3) 1)
  have hB1_pos : 0 < B1 := Metric.measure_ball_pos volume (0 : Space 3) one_pos
  have hB1_fin : B1 ≠ ⊤ := measure_ball_lt_top.ne
  have hball_vol : ∀ (c : Space 3) (r : ℝ), 0 ≤ r →
      volume (Metric.ball c r) = ENNReal.ofReal (r ^ 3) * B1 := by
    intro c r hr
    rw [Measure.addHaar_ball volume c hr, finrank_euclideanSpace_fin,
      ENNReal.ofReal_pow hr]
  have hcball_vol : ∀ (c : Space 3) (r : ℝ), 0 ≤ r →
      volume (Metric.closedBall c r) = ENNReal.ofReal (r ^ 3) * B1 := by
    intro c r hr
    rw [Measure.addHaar_closedBall volume c hr, finrank_euclideanSpace_fin,
      ENNReal.ofReal_pow hr]
  have hvol_union : volume (⋃ idx ∈ I, inBall idx) =
      ENNReal.ofReal ((I.card : ℝ) * (T / 2) ^ 3) * B1 := by
    rw [measure_biUnion_finset hinBall_disj (fun idx _ => measurableSet_ball)]
    have hterm : ∀ idx : Fin 3 → ℤ, volume (inBall idx) = ENNReal.ofReal ((T / 2) ^ 3) * B1 :=
      fun idx => hball_vol (centerOf idx) (T / 2) (by linarith)
    simp_rw [hterm]
    rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  have hvol_shell : volume shell ≤ ENNReal.ofReal (200 * R ^ 2 * T) * B1 := by
    have hsub_ball : Metric.ball Y (R - 22 * T) ⊆ Metric.closedBall Y (R + 22 * T) :=
      (Metric.ball_subset_closedBall).trans (Metric.closedBall_subset_closedBall (by linarith))
    have hdiff_vol : volume shell = volume (Metric.closedBall Y (R + 22 * T)) -
        volume (Metric.ball Y (R - 22 * T)) :=
      measure_sdiff hsub_ball measurableSet_ball.nullMeasurableSet measure_ball_lt_top.ne
    rw [hdiff_vol, hcball_vol Y (R + 22 * T) (by linarith), hball_vol Y (R - 22 * T) (by linarith),
      ← ENNReal.sub_mul (fun _ _ => hB1_fin),
      ← ENNReal.ofReal_sub _ (pow_nonneg (by linarith) 3)]
    refine mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) zero_le
    have hcube_diff : (R + 22 * T) ^ 3 - (R - 22 * T) ^ 3 = 132 * R ^ 2 * T + 21296 * T ^ 3 := by ring
    have hT2 : 21296 * T ^ 3 ≤ 68 * R ^ 2 * T := by
      have : (22 * T) ^ 2 ≤ R ^ 2 := by nlinarith
      nlinarith
    nlinarith
  have hineq : ENNReal.ofReal ((I.card : ℝ) * (T / 2) ^ 3) * B1 ≤
      ENNReal.ofReal (200 * R ^ 2 * T) * B1 := by
    rw [← hvol_union]
    exact (measure_mono hsub_shell).trans hvol_shell
  have hineq' : ENNReal.ofReal ((I.card : ℝ) * (T / 2) ^ 3) ≤
      ENNReal.ofReal (200 * R ^ 2 * T) := by
    have hmul := mul_le_mul_of_nonneg_right hineq (zero_le : (0 : ℝ≥0∞) ≤ B1⁻¹)
    rwa [mul_assoc, mul_assoc, ENNReal.mul_inv_cancel hB1_pos.ne' hB1_fin, mul_one, mul_one] at hmul
  have hreal : (I.card : ℝ) * (T / 2) ^ 3 ≤ 200 * R ^ 2 * T :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hineq'
  rw [div_pow, mul_div_assoc', le_div_iff₀ (sq_pos_of_pos hT)]
  nlinarith

/-- **Section 6.3 Step 3 Top-Scale Wide-Contact Deletion Bound via `WideContact3D`**:
Direct application of `WideContact3D.thm_1_7_ii_from_mult hMult` on a top cube of side `T`. -/
private lemma wide_contact_deletion_count_le (hMult : AvgProjMult3D) :
    ∃ C_wide : ℝ, 0 < C_wide ∧
      ∀ (T A : ℝ) (X : Finset (Param 3)) (Θ : Finset (Space 3))
        (B : ℕ) (ω_list : Fin B → Space 3) (s_list : Fin B → ℝ),
        2 ≤ T →
        T ^ ((49 : ℝ) / 100) ≤ A → A ≤ T ^ ((1 : ℝ) / 2) →
        (∀ Q ∈ X, Q ∈ paramBall 0 (4 * T)) →
        FrostmanBallBound (4 * T ^ ((1 : ℝ) / 100)) (20 * T) X →
        (∀ θ ∈ Θ, θ ∈ unitSphere 3) →
        IsSeparated (1 / A) Θ →
        (∀ j : Fin B, ω_list j ∈ unitSphere 3) →
        (((X ×ˢ Θ).filter (fun p =>
          ∃ j : Fin B, ‖ω_list j - p.2‖ ≤ 20 / A ∧
            |piProj (ω_list j) p.1 - s_list j| ≤ T ^ ((1 : ℝ) / 16))).card : ℝ) ≤
          C_wide * A ^ 2 * T ^ (-(1 : ℝ) / 25) * ((X.card : ℝ) + (B : ℝ)) :=
  thm_1_7_ii_from_mult hMult 4 20 20 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-! ### 5C-bis. 1D IBP, Whitney Even-Function Lemma, Archimedes' Latitude Theorem,
Smooth Radial Mask Extension, 4-Fold `D_lat` IBP, and Spherical Partition of Unity -/

private lemma contDiff_iteratedDeriv_infty {h : ℝ → ℂ} (hh : ContDiff ℝ (∞ : WithTop ℕ∞) h) (k : ℕ) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (iteratedDeriv k h) := by
  induction k with
  | zero => simpa [iteratedDeriv_zero] using hh
  | succ m ih =>
    rw [iteratedDeriv_succ]
    exact (contDiff_infty_iff_deriv.1 ih).2

private lemma hasDerivAt_ePhase_mul (ξ₀ u : ℝ) :
    HasDerivAt (fun t : ℝ => ePhase (ξ₀ * t))
      ((2 * (Real.pi : ℂ) * Complex.I * (ξ₀ : ℂ)) * ePhase (ξ₀ * u)) u := by
  unfold ePhase
  have h1 : HasDerivAt (fun t : ℝ => 2 * (Real.pi : ℂ) * Complex.I * ((ξ₀ * t : ℝ) : ℂ))
      (2 * (Real.pi : ℂ) * Complex.I * (ξ₀ : ℂ)) u := by
    have hmul : (fun t : ℝ => 2 * (Real.pi : ℂ) * Complex.I * ((ξ₀ * t : ℝ) : ℂ)) =
        fun t : ℝ => (2 * (Real.pi : ℂ) * Complex.I * (ξ₀ : ℂ)) * (t : ℂ) := by
      ext t; push_cast; ring
    rw [hmul]
    have h0 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 u := Complex.ofRealCLM.hasDerivAt
    simpa using h0.const_mul (2 * (Real.pi : ℂ) * Complex.I * (ξ₀ : ℂ))
  simpa [mul_comm] using h1.cexp

/-! ### 1. Exact 1D Integration by Parts for `ePhase (ξ₀ * u)` -/

private lemma ibp_ePhase_one {a b ξ₀ : ℝ} (hξ₀ : ξ₀ ≠ 0) (f : ℝ → ℂ)
    (hf : ∀ u ∈ uIcc a b, DifferentiableAt ℝ f u)
    (hf' : IntervalIntegrable (deriv f) volume a b) :
    (∫ u in a..b, ePhase (ξ₀ * u) * f u) =
      (2 * (Real.pi : ℂ) * Complex.I * (ξ₀ : ℂ))⁻¹ *
        (ePhase (ξ₀ * b) * f b - ePhase (ξ₀ * a) * f a -
          ∫ u in a..b, ePhase (ξ₀ * u) * deriv f u) := by
  let c : ℂ := 2 * (Real.pi : ℂ) * Complex.I * (ξ₀ : ℂ)
  have hc : c ≠ 0 := by
    dsimp [c]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
      (Complex.ofReal_ne_zero.2 Real.pi_ne_zero)) Complex.I_ne_zero)
      (Complex.ofReal_ne_zero.2 hξ₀)
  have hF : ∀ u ∈ uIcc a b,
      HasDerivAt (fun t => ePhase (ξ₀ * t) * f t)
        (c * (ePhase (ξ₀ * u) * f u) + ePhase (ξ₀ * u) * deriv f u) u := by
    intro u hu
    have h1 := (hasDerivAt_ePhase_mul ξ₀ u).mul (hf u hu).hasDerivAt
    convert h1 using 1
    dsimp [c]; ring
  have hf_cont : ContinuousOn f (uIcc a b) := fun u hu => (hf u hu).continuousAt.continuousWithinAt
  have h_int1 : IntervalIntegrable (fun u => ePhase (ξ₀ * u) * f u) volume a b :=
    ((continuous_ePhase.comp (continuous_const.mul continuous_id)).continuousOn.mul hf_cont).intervalIntegrable
  have h_int2 : IntervalIntegrable (fun u => ePhase (ξ₀ * u) * deriv f u) volume a b := by
    have hcont : ContinuousOn (fun u : ℝ => ePhase (ξ₀ * u)) (uIcc a b) :=
      (continuous_ePhase.comp (continuous_const.mul continuous_id)).continuousOn
    exact hf'.continuousOn_mul hcont
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF ((h_int1.const_mul c).add h_int2)
  rw [intervalIntegral.integral_add (h_int1.const_mul c) h_int2,
    intervalIntegral.integral_const_mul] at hftc
  have hsol : c * (∫ u in a..b, ePhase (ξ₀ * u) * f u) =
      ePhase (ξ₀ * b) * f b - ePhase (ξ₀ * a) * f a - ∫ u in a..b, ePhase (ξ₀ * u) * deriv f u :=
    eq_sub_of_add_eq hftc
  rw [← hsol, inv_mul_cancel_left₀ hc]

/-- Iterated `M`-fold 1D integration by parts for `∫ u in a..b, ePhase (ξ₀ * u) * f u` (`ξ₀ ≠ 0`). -/
private lemma ibp_ePhase_iter (M : ℕ) {a b ξ₀ : ℝ} (hξ₀ : ξ₀ ≠ 0) (f : ℝ → ℂ)
    (hf : ContDiff ℝ (∞ : WithTop ℕ∞) f) :
    let c : ℂ := 2 * (Real.pi : ℂ) * Complex.I * (ξ₀ : ℂ)
    (∫ u in a..b, ePhase (ξ₀ * u) * f u) =
      (∑ j ∈ Finset.range M, (-1 : ℂ) ^ j * (c⁻¹) ^ (j + 1) *
        (ePhase (ξ₀ * b) * iteratedDeriv j f b - ePhase (ξ₀ * a) * iteratedDeriv j f a)) +
      (-1 : ℂ) ^ M * (c⁻¹) ^ M * ∫ u in a..b, ePhase (ξ₀ * u) * iteratedDeriv M f u := by
  intro c
  induction M with
  | zero => simp
  | succ m ih =>
    rw [ih, Finset.sum_range_succ, add_assoc]
    congr 1
    have hfm_diff : ∀ u ∈ uIcc a b, DifferentiableAt ℝ (iteratedDeriv m f) u :=
      fun u _ => hf.differentiable_iteratedDeriv m (by simp) u
    have hfm_int : IntervalIntegrable (deriv (iteratedDeriv m f)) volume a b := by
      have hcont : Continuous (deriv (iteratedDeriv m f)) := by
        rw [← iteratedDeriv_succ]
        exact hf.continuous_iteratedDeriv (m + 1) (by simp)
      exact hcont.intervalIntegrable a b
    have h1 := ibp_ePhase_one hξ₀ (iteratedDeriv m f) hfm_diff hfm_int
    change (-1 : ℂ) ^ m * c⁻¹ ^ m * (∫ u in a..b, ePhase (ξ₀ * u) * iteratedDeriv m f u) = _
    rw [h1, iteratedDeriv_succ]
    ring

/-- Compactly supported 1D integration-by-parts decay bound:
for `f ∈ C_c^∞(ℝ)` supported in `[c₀, C₀]`, `‖∫ ρ, ePhase (t * ρ) * f ρ‖ ≤ (2π |t|)^{-M} ∫_{[c₀, C₀]} ‖f^{(M)}‖`. -/
private lemma ibp_ePhase_compact (M : ℕ) {c₀ C₀ t : ℝ} (hc₀C₀ : c₀ ≤ C₀) (ht : t ≠ 0)
    (f : ℝ → ℂ) (hf : ContDiff ℝ (∞ : WithTop ℕ∞) f)
    (hsupp : ∀ ρ : ℝ, ρ ∉ Icc c₀ C₀ → f ρ = 0) :
    ‖∫ ρ : ℝ, ePhase (t * ρ) * f ρ‖ ≤
      (2 * Real.pi * |t|) ^ (-(M : ℤ)) *
        ∫ ρ in c₀..C₀, ‖iteratedDeriv M f ρ‖ := by
  let a : ℝ := c₀ - 1
  let b : ℝ := C₀ + 1
  have hab : a ≤ b := by dsimp [a, b]; linarith
  have hzero_out : ∀ k : ℕ, ∀ ρ : ℝ, ρ ∉ Icc c₀ C₀ → iteratedDeriv k f ρ = 0 := by
    intro k
    induction k with
    | zero => intro ρ hρ; simpa [iteratedDeriv_zero] using hsupp ρ hρ
    | succ n ih =>
      intro ρ hρ
      rw [iteratedDeriv_succ]
      have hopen : IsOpen ((Icc c₀ C₀)ᶜ : Set ℝ) := isClosed_Icc.isOpen_compl
      have hEq : iteratedDeriv n f =ᶠ[nhds ρ] (fun _ => (0 : ℂ)) := by
        filter_upwards [hopen.mem_nhds hρ] with x hx
        exact ih x hx
      rw [hEq.deriv_eq, deriv_const]
  have hint_eq : (∫ ρ : ℝ, ePhase (t * ρ) * f ρ) = ∫ ρ in a..b, ePhase (t * ρ) * f ρ := by
    rw [intervalIntegral.integral_of_le hab]
    have hsub : Function.support (fun ρ => ePhase (t * ρ) * f ρ) ⊆ Ioc a b := by
      intro ρ hρ
      simp only [Function.mem_support, ne_eq] at hρ
      have hmem : ρ ∈ Icc c₀ C₀ := by
        by_contra hnot
        exact hρ (by simp [hsupp ρ hnot])
      exact ⟨by dsimp [a]; linarith [hmem.1], by dsimp [b]; linarith [hmem.2]⟩
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun ρ hρ => by
      by_contra hne
      exact hρ (hsub hne)).symm
  rw [hint_eq, ibp_ePhase_iter M ht f hf]
  have hsum0 : ∑ j ∈ Finset.range M,
      (-1 : ℂ) ^ j * (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ))⁻¹ ^ (j + 1) *
        (ePhase (t * b) * iteratedDeriv j f b - ePhase (t * a) * iteratedDeriv j f a) = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    have hb : b ∉ Icc c₀ C₀ := fun h => by dsimp [b] at h; linarith [h.2]
    have ha : a ∉ Icc c₀ C₀ := fun h => by dsimp [a] at h; linarith [h.1]
    rw [hzero_out j b hb, hzero_out j a ha]
    simp
  rw [hsum0, zero_add, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    norm_pow, norm_inv]
  have hcnorm : ‖(2 * (Real.pi : ℂ) * Complex.I * (t : ℂ))‖ = 2 * Real.pi * |t| := by
    simp [Complex.norm_real, abs_of_pos Real.pi_pos]
  rw [hcnorm, inv_pow, ← zpow_natCast, ← zpow_neg]
  have hM_int_eq : (∫ ρ in a..b, ePhase (t * ρ) * iteratedDeriv M f ρ) =
      ∫ ρ in c₀..C₀, ePhase (t * ρ) * iteratedDeriv M f ρ := by
    rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hc₀C₀,
      setIntegral_congr_set Ioc_ae_eq_Icc, setIntegral_congr_set Ioc_ae_eq_Icc]
    have h1 : (∫ ρ in Icc a b, ePhase (t * ρ) * iteratedDeriv M f ρ) =
        ∫ ρ : ℝ, ePhase (t * ρ) * iteratedDeriv M f ρ :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun ρ hρ => by
        have hnot : ρ ∉ Icc c₀ C₀ := fun h => hρ ⟨by dsimp [a]; linarith [h.1], by dsimp [b]; linarith [h.2]⟩
        simp [hzero_out M ρ hnot]
    have h2 : (∫ ρ in Icc c₀ C₀, ePhase (t * ρ) * iteratedDeriv M f ρ) =
        ∫ ρ : ℝ, ePhase (t * ρ) * iteratedDeriv M f ρ :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun ρ hρ => by
        simp [hzero_out M ρ hρ]
    rw [h1, h2]
  rw [hM_int_eq]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc
    ‖∫ ρ in c₀..C₀, ePhase (t * ρ) * iteratedDeriv M f ρ‖
      ≤ ∫ ρ in c₀..C₀, ‖ePhase (t * ρ) * iteratedDeriv M f ρ‖ :=
        intervalIntegral.norm_integral_le_integral_norm hc₀C₀
    _ = ∫ ρ in c₀..C₀, ‖iteratedDeriv M f ρ‖ := by
        refine intervalIntegral.integral_congr fun ρ _ => ?_
        rw [norm_mul, ePhase_norm, one_mul]

/-! ### 2. Whitney Even-Function Lemma `t ↦ h(√t)` -/

/-- One Whitney even-function step: `evenStep h v = (1/2) ∫_0^1 h''(s v) ds`. -/
private def evenStep (h : ℝ → ℂ) (v : ℝ) : ℂ :=
  (1 / 2 : ℂ) * ∫ s in (0 : ℝ)..1, iteratedDeriv 2 h (s * v)

private lemma deriv_even_odd {h : ℝ → ℂ} (heven : ∀ v, h (-v) = h v) (x : ℝ) :
    deriv h (-x) = -deriv h x := by
  have h1 := deriv_comp_neg h x
  have h2 : (fun y => h (-y)) = h := funext heven
  rw [h2] at h1
  linear_combination h1

private lemma deriv_odd_even {h : ℝ → ℂ} (hodd : ∀ v, h (-v) = -h v) (x : ℝ) :
    deriv h (-x) = deriv h x := by
  have h1 := deriv_comp_neg h x
  have h2 : (fun y => h (-y)) = -h := funext hodd
  rw [h2, deriv.neg] at h1
  linear_combination h1

private lemma evenStep_even {h : ℝ → ℂ} (heven : ∀ v, h (-v) = h v) (v : ℝ) :
    evenStep h (-v) = evenStep h v := by
  have h2_even : ∀ x : ℝ, iteratedDeriv 2 h (-x) = iteratedDeriv 2 h x := by
    intro x
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact deriv_odd_even (deriv_even_odd heven) x
  dsimp [evenStep]
  congr 1
  refine intervalIntegral.integral_congr fun s _ => ?_
  rw [mul_neg, h2_even]

/-- Parametric derivative of `v ↦ ∫_0^1 s^k * g(s * v) ds`. -/
private lemma hasDerivAt_integral_pow_mul (k : ℕ) (g : ℝ → ℂ)
    (hg : ContDiff ℝ (∞ : WithTop ℕ∞) g) (v₀ : ℝ) :
    HasDerivAt (fun v : ℝ => ∫ s in (0 : ℝ)..1, ((s ^ k : ℝ) : ℂ) * g (s * v))
      (∫ s in (0 : ℝ)..1, ((s ^ (k + 1) : ℝ) : ℂ) * deriv g (s * v₀)) v₀ := by
  let s_nbhd : Set ℝ := Ioo (v₀ - 1) (v₀ + 1)
  have hs_mem : s_nbhd ∈ nhds v₀ := Ioo_mem_nhds (by linarith) (by linarith)
  let K : Set ℝ := Icc (-(|v₀| + 2)) (|v₀| + 2)
  have hdg_cont : Continuous (deriv g) := hg.continuous_deriv (by simp)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hdg_cont.continuousOn
  have hbound : ∀ s ∈ uIoc (0 : ℝ) 1, ∀ v ∈ s_nbhd,
      ‖((s ^ (k + 1) : ℝ) : ℂ) * deriv g (s * v)‖ ≤ max M 0 := by
    intro s hs v hv
    rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hs
    have hs0 : 0 ≤ s := hs.1.le
    have hs1 : s ≤ 1 := hs.2
    have hsv_mem : s * v ∈ K := by
      have hv_abs : |v| ≤ |v₀| + 1 := by
        rw [abs_le]
        have hv1 := hv.1; have hv2 := hv.2
        constructor <;> linarith [le_abs_self v₀, neg_le_abs v₀]
      have habs : |s * v| ≤ |v₀| + 2 := by
        rw [abs_mul, abs_of_nonneg hs0]
        nlinarith [abs_nonneg v]
      exact abs_le.1 habs
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hs0 _)]
    have hpow1 : s ^ (k + 1) ≤ 1 := pow_le_one₀ hs0 hs1
    calc s ^ (k + 1) * ‖deriv g (s * v)‖ ≤ 1 * max M 0 :=
          mul_le_mul hpow1 (le_trans (hM (s * v) hsv_mem) (le_max_left _ _))
            (norm_nonneg _) zero_le_one
      _ = max M 0 := one_mul _
  have hdiff : ∀ s ∈ uIoc (0 : ℝ) 1, ∀ v ∈ s_nbhd,
      HasDerivAt (fun x : ℝ => ((s ^ k : ℝ) : ℂ) * g (s * x))
        (((s ^ (k + 1) : ℝ) : ℂ) * deriv g (s * v)) v := by
    intro s _ v _
    have hmul : HasDerivAt (fun x : ℝ => s * x) s v := by
      simpa using (hasDerivAt_id v).const_mul s
    have hcomp := (hg.differentiable (by simp) (s * v)).hasDerivAt.scomp v hmul
    change HasDerivAt (fun x : ℝ => g (s * x)) (s • deriv g (s * v)) v at hcomp
    have hsc := hcomp.const_mul ((s ^ k : ℝ) : ℂ)
    convert hsc using 1
    rw [Complex.real_smul]
    push_cast
    ring
  have hres := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := (0 : ℝ)) (b := 1)
    (F := fun v s => ((s ^ k : ℝ) : ℂ) * g (s * v))
    (F' := fun v s => ((s ^ (k + 1) : ℝ) : ℂ) * deriv g (s * v))
    (bound := fun _ => max M 0)
    hs_mem
    (Filter.Eventually.of_forall fun v =>
      ((Complex.continuous_ofReal.comp (continuous_pow k)).mul
        (hg.continuous.comp (continuous_id.mul continuous_const))).aestronglyMeasurable)
    (((Complex.continuous_ofReal.comp (continuous_pow k)).mul
      (hg.continuous.comp (continuous_id.mul continuous_const))).intervalIntegrable 0 1)
    (((Complex.continuous_ofReal.comp (continuous_pow (k + 1))).mul
      (hdg_cont.comp (continuous_id.mul continuous_const))).aestronglyMeasurable)
    (Filter.Eventually.of_forall hbound)
    intervalIntegrable_const
    (Filter.Eventually.of_forall hdiff)
  exact hres.2

private lemma contDiff_integral_pow_mul (n : ℕ) :
    ∀ (k : ℕ) (g : ℝ → ℂ), ContDiff ℝ (∞ : WithTop ℕ∞) g →
      ContDiff ℝ (n : WithTop ℕ∞) (fun v : ℝ => ∫ s in (0 : ℝ)..1, ((s ^ k : ℝ) : ℂ) * g (s * v)) := by
  induction n with
  | zero =>
    intro k g hg
    rw [Nat.cast_zero, contDiff_zero, continuous_iff_continuousAt]
    exact fun v₀ => (hasDerivAt_integral_pow_mul k g hg v₀).continuousAt
  | succ m ih =>
    intro k g hg
    rw [Nat.cast_succ, contDiff_succ_iff_deriv]
    refine ⟨fun v₀ => (hasDerivAt_integral_pow_mul k g hg v₀).differentiableAt, by simp, ?_⟩
    have hderiv_eq : deriv (fun v : ℝ => ∫ s in (0 : ℝ)..1, ((s ^ k : ℝ) : ℂ) * g (s * v)) =
        fun v : ℝ => ∫ s in (0 : ℝ)..1, ((s ^ (k + 1) : ℝ) : ℂ) * deriv g (s * v) :=
      funext fun v₀ => (hasDerivAt_integral_pow_mul k g hg v₀).deriv
    rw [hderiv_eq]
    exact ih (k + 1) (deriv g) ((contDiff_infty_iff_deriv.1 hg).2)

private lemma contDiff_evenStep (h : ℝ → ℂ) (hh : ContDiff ℝ (∞ : WithTop ℕ∞) h) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (evenStep h) := by
  refine contDiff_const.mul ?_
  rw [contDiff_infty]
  intro n
  simpa [pow_zero] using
    contDiff_integral_pow_mul n 0 (iteratedDeriv 2 h) (contDiff_iteratedDeriv_infty hh 2)

private lemma iteratedDeriv_evenStep (k : ℕ) (h : ℝ → ℂ)
    (hh : ContDiff ℝ (∞ : WithTop ℕ∞) h) (v : ℝ) :
    iteratedDeriv k (evenStep h) v =
      (1 / 2 : ℂ) * ∫ s in (0 : ℝ)..1, ((s ^ k : ℝ) : ℂ) * iteratedDeriv (k + 2) h (s * v) := by
  induction k generalizing v with
  | zero =>
    simp [iteratedDeriv_zero, evenStep]
  | succ m ih =>
    rw [iteratedDeriv_succ]
    have hfn : iteratedDeriv m (evenStep h) =
        fun x => (1 / 2 : ℂ) * ∫ s in (0 : ℝ)..1,
          ((s ^ m : ℝ) : ℂ) * iteratedDeriv (m + 2) h (s * x) := funext ih
    rw [hfn]
    have hsmooth_m2 : ContDiff ℝ (∞ : WithTop ℕ∞) (iteratedDeriv (m + 2) h) :=
      contDiff_iteratedDeriv_infty hh (m + 2)
    have hd := (hasDerivAt_integral_pow_mul m (iteratedDeriv (m + 2) h) hsmooth_m2 v).const_mul (1 / 2 : ℂ)
    rw [hd.deriv]
    congr 1
    refine intervalIntegral.integral_congr fun s _ => ?_
    have hstep : deriv (iteratedDeriv (m + 2) h) (s * v) = iteratedDeriv (m + 1 + 2) h (s * v) := by
      have hm : m + 1 + 2 = (m + 2) + 1 := by omega
      conv_rhs => rw [hm, iteratedDeriv_succ]
    exact congr_arg (fun z => ((s ^ (m + 1) : ℝ) : ℂ) * z) hstep

private lemma hasDerivAt_even_sqrt {h : ℝ → ℂ} (hh : ContDiff ℝ (∞ : WithTop ℕ∞) h)
    (heven : ∀ v, h (-v) = h v) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun τ : ℝ => h (Real.sqrt τ)) (evenStep h (Real.sqrt t)) t := by
  have hsq : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt t)) t := by
    simpa [one_div] using Real.hasDerivAt_sqrt ht.ne'
  have hcomp := (hh.differentiable (by simp) (Real.sqrt t)).hasDerivAt.scomp t hsq
  change HasDerivAt (fun τ : ℝ => h (Real.sqrt τ)) ((1 / (2 * Real.sqrt t)) • deriv h (Real.sqrt t)) t at hcomp
  have h0 : deriv h 0 = 0 := by
    have := deriv_even_odd heven 0
    simp only [neg_zero] at this
    have h2 : (2 : ℂ) * deriv h 0 = 0 := by linear_combination this
    exact (mul_eq_zero.1 h2).resolve_left (by norm_num)
  have hftc : deriv h (Real.sqrt t) =
      (Real.sqrt t : ℂ) * ∫ s in (0 : ℝ)..1, iteratedDeriv 2 h (s * Real.sqrt t) := by
    have hF : ∀ s ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun u : ℝ => deriv h (u * Real.sqrt t))
          ((Real.sqrt t : ℂ) * iteratedDeriv 2 h (s * Real.sqrt t)) s := by
      intro s _
      have hm : HasDerivAt (fun u : ℝ => u * Real.sqrt t) (Real.sqrt t) s := by
        simpa using (hasDerivAt_id s).mul_const (Real.sqrt t)
      have hc := (hh.differentiable_iteratedDeriv 1 (by simp) (s * Real.sqrt t)).hasDerivAt.scomp s hm
      rw [iteratedDeriv_one] at hc
      change HasDerivAt (fun u : ℝ => deriv h (u * Real.sqrt t))
        ((Real.sqrt t) • deriv (deriv h) (s * Real.sqrt t)) s at hc
      convert hc using 1
      rw [iteratedDeriv_succ, iteratedDeriv_one, Complex.real_smul]
    have hint : IntervalIntegrable (fun s : ℝ => (Real.sqrt t : ℂ) * iteratedDeriv 2 h (s * Real.sqrt t))
        volume 0 1 :=
      (continuous_const.mul ((hh.continuous_iteratedDeriv 2 (by simp)).comp
        (continuous_id.mul continuous_const))).intervalIntegrable 0 1
    have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint
    rw [intervalIntegral.integral_const_mul] at hsub
    simpa [h0] using hsub.symm
  convert hcomp using 1
  dsimp [evenStep]
  rw [hftc]
  have hrt_ne : (Real.sqrt t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 ht).ne'
  push_cast
  calc
    (1 / 2 : ℂ) * ∫ (s : ℝ) in (0 : ℝ)..1, iteratedDeriv 2 h (s * Real.sqrt t)
      = ((1 : ℂ) / (2 * (Real.sqrt t : ℂ))) * ((Real.sqrt t : ℂ) *
          ∫ (s : ℝ) in (0 : ℝ)..1, iteratedDeriv 2 h (s * Real.sqrt t)) := by
        rw [← mul_assoc]
        congr 1
        field_simp [hrt_ne]

/-! ### 3. Archimedes Exact Latitude Integral on `𝕊²` -/

set_option maxHeartbeats 600000 in
/-- Exact 3D spherical-coordinates change of variables (Archimedes' theorem):
for any orthonormal frame `(e₁, e₂, ν)` of `ℝ³` and continuous `f : Space 3 → ℂ`,
`∫_{𝕊²} f(ω) dσ(ω) = ∫_{-1}^1 ∫_0^{2π} f(u ν + √(1 - u²) (cos θ e₁ + sin θ e₂)) dθ du`. -/
private lemma archimedes_sphere_integral
    (e₁ e₂ ν : Space 3)
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (hν : ‖ν‖ = 1)
    (h12 : inner ℝ e₁ e₂ = 0) (h1ν : inner ℝ e₁ ν = 0) (h2ν : inner ℝ e₂ ν = 0)
    (f : Space 3 → ℂ) (hf : Continuous f) :
    (∫ ω_sph : Metric.sphere (0 : Space 3) 1, f (ω_sph : Space 3)
        ∂(volume : Measure (Space 3)).toSphere) =
      ∫ u in (-1 : ℝ)..1, ∫ θ in (0 : ℝ)..(2 * Real.pi),
        f (u • ν + Real.sqrt (1 - u ^ 2) • (Real.cos θ • e₁ + Real.sin θ • e₂)) := by
  -- Step 1: Build orthonormal linear isometry `U : Space 3 ≃ₗᵢ[ℝ] Space 3`
  let L_fwd : Space 3 →ₗ[ℝ] Space 3 :=
    { toFun := fun x => x 0 • e₁ + x 1 • e₂ + x 2 • ν
      map_add' := fun x y => by simp [add_smul]; abel
      map_smul' := fun c x => by simp [mul_smul, smul_add] }
  have hL_norm : ∀ x : Space 3, ‖L_fwd x‖ = ‖x‖ := by
    intro x
    have h21 : inner ℝ e₂ e₁ = 0 := by rw [real_inner_comm]; exact h12
    have hν1 : inner ℝ ν e₁ = 0 := by rw [real_inner_comm]; exact h1ν
    have hν2 : inner ℝ ν e₂ = 0 := by rw [real_inner_comm]; exact h2ν
    have hsq : ‖L_fwd x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.norm_sq_eq]
      dsimp [L_fwd]
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_self_eq_norm_sq, h12, h1ν, h2ν, h21, hν1, hν2,
        norm_smul, Real.norm_eq_abs, he₁, he₂, hν, mul_one,
        Fin.sum_univ_three, sq_abs]
      ring
    nlinarith [norm_nonneg (L_fwd x), norm_nonneg x]
  let U_li : Space 3 →ₗᵢ[ℝ] Space 3 := ⟨L_fwd, hL_norm⟩
  let U : Space 3 ≃ₗᵢ[ℝ] Space 3 := U_li.toLinearIsometryEquiv (by simp)
  have hU_apply : ∀ x : Space 3, U x = x 0 • e₁ + x 1 • e₂ + x 2 • ν := fun _ => rfl
  -- Step 2: Define `g : Space 3 → ℂ` on the unit ball
  let g : Space 3 → ℂ := fun x => if ‖x‖ = 0 then 0 else f (‖x‖⁻¹ • U x)
  -- Way A: Polar coordinates on `Metric.ball 0 1` give `(1/3) * ∫_{𝕊²} f dσ`
  have hwayA : (∫ x in Metric.ball (0 : Space 3) 1, g x) =
      ((1 / 3 : ℝ) : ℂ) * ∫ ω_sph : Metric.sphere (0 : Space 3) 1, f (ω_sph : Space 3)
        ∂(volume : Measure (Space 3)).toSphere := by
    have hU_mp : MeasurePreserving (U : Space 3 → Space 3) volume volume := U.measurePreserving
    have hrot : (∫ x in Metric.ball (0 : Space 3) 1, g x) =
        ∫ y in Metric.ball (0 : Space 3) 1, (if ‖y‖ = 0 then 0 else f (‖y‖⁻¹ • y)) := by
      have hpre : U ⁻¹' Metric.ball (0 : Space 3) 1 = Metric.ball (0 : Space 3) 1 := by
        ext x; simp [Metric.mem_ball, dist_zero_right]
      have h1 := hU_mp.setIntegral_preimage_emb U.toHomeomorph.measurableEmbedding
        (fun y : Space 3 => if ‖y‖ = 0 then 0 else f (‖y‖⁻¹ • y)) (Metric.ball (0 : Space 3) 1)
      rw [hpre] at h1
      rw [← h1]
      refine setIntegral_congr_fun measurableSet_ball fun x _ => ?_
      simp [g]
    rw [hrot, ← integral_indicator measurableSet_ball]
    have hcompl : ({(0 : Space 3)}ᶜ : Set (Space 3)) =ᵐ[volume] Set.univ := by
      rw [ae_eq_univ]; simp [measure_singleton]
    rw [← setIntegral_univ, setIntegral_congr_set hcompl.symm,
      ← integral_subtype_comap (measurableSet_singleton (0 : Space 3)).compl]
    let e := homeomorphUnitSphereProd (Space 3)
    have hmp : MeasurePreserving e
        ((volume : Measure (Space 3)).comap Subtype.val)
        ((volume : Measure (Space 3)).toSphere.prod (Measure.volumeIoiPow 2)) := by
      simpa [finrank_euclideanSpace_fin] using
        Measure.measurePreserving_homeomorphUnitSphereProd
          (E := Space 3) (μ := (volume : Measure (Space 3)))
    have hcomp := hmp.integral_comp e.measurableEmbedding
      (fun p => (Metric.ball (0 : Space 3) 1).indicator
        (fun y => if ‖y‖ = 0 then 0 else f (‖y‖⁻¹ • y)) (e.symm p).1)
    have hid : (∫ a : ({(0 : Space 3)}ᶜ : Set (Space 3)),
        (Metric.ball (0 : Space 3) 1).indicator
          (fun y => if ‖y‖ = 0 then 0 else f (‖y‖⁻¹ • y)) (e.symm (e a)).1
          ∂((volume : Measure (Space 3)).comap Subtype.val)) =
        ∫ a : ({(0 : Space 3)}ᶜ : Set (Space 3)),
          (Metric.ball (0 : Space 3) 1).indicator
            (fun y => if ‖y‖ = 0 then 0 else f (‖y‖⁻¹ • y)) a.1
            ∂((volume : Measure (Space 3)).comap Subtype.val) := by
      congr 1; ext a; rw [e.symm_apply_apply]
    rw [← hid, hcomp]
    have hsimp : (fun p : Metric.sphere (0 : Space 3) 1 × Ioi (0 : ℝ) =>
        (Metric.ball (0 : Space 3) 1).indicator
          (fun y => if ‖y‖ = 0 then 0 else f (‖y‖⁻¹ • y)) (e.symm p).1) =
        fun p => f (p.1 : Space 3) * (if p.2.1 < 1 then (1 : ℂ) else 0) := by
      ext ⟨ω_sph, ⟨r, hr⟩⟩
      have hr_pos : 0 < r := hr
      have hsymm : (e.symm (ω_sph, ⟨r, hr⟩)).1 = r • (ω_sph : Space 3) := by
        simp [e, homeomorphUnitSphereProd_symm_apply_coe]
      have hnorm : ‖r • (ω_sph : Space 3)‖ = r := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr_pos,
          mem_sphere_zero_iff_norm.mp ω_sph.2, mul_one]
      rw [hsymm]
      by_cases hr1 : r < 1
      · have hmem : r • (ω_sph : Space 3) ∈ Metric.ball (0 : Space 3) 1 := by
          rw [Metric.mem_ball, dist_zero_right, hnorm]; exact hr1
        rw [Set.indicator_of_mem hmem, ite_eq_right (by rw [hnorm]; exact hr_pos.ne'),
          ite_eq_left hr1, mul_one, hnorm, smul_smul, inv_mul_cancel₀ hr_pos.ne', one_smul]
      · have hnot : r • (ω_sph : Space 3) ∉ Metric.ball (0 : Space 3) 1 := by
          rw [Metric.mem_ball, dist_zero_right, hnorm]; exact hr1
        rw [Set.indicator_of_notMem hnot, ite_eq_right hr1, mul_zero]
    rw [hsimp, integral_prod_mul (f := fun ω_sph : Metric.sphere (0 : Space 3) 1 => f (ω_sph : Space 3))
      (g := fun r : Ioi (0 : ℝ) => if r.1 < 1 then (1 : ℂ) else 0)]
    have hrad : (∫ r : Ioi (0 : ℝ), (if r.1 < 1 then (1 : ℂ) else 0) ∂Measure.volumeIoiPow 2) =
        ((1 / 3 : ℝ) : ℂ) := by
      rw [Measure.volumeIoiPow, integral_withDensity_eq_integral_toReal_smul
        (by fun_prop : Measurable (fun r : Ioi (0 : ℝ) => ENNReal.ofReal (r.1 ^ 2)))
        (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      have hrew : (fun r : Ioi (0 : ℝ) =>
          (ENNReal.ofReal (r.1 ^ 2)).toReal • (if r.1 < 1 then (1 : ℂ) else 0)) =
          fun r : Ioi (0 : ℝ) => if r.1 < 1 then ((r.1 ^ 2 : ℝ) : ℂ) else 0 := by
        ext ⟨r, hr⟩
        rw [ENNReal.toReal_ofReal (sq_nonneg r)]
        split_ifs <;> simp [Complex.real_smul]
      rw [hrew, integral_subtype_comap measurableSet_Ioi (fun r : ℝ => if r < 1 then ((r ^ 2 : ℝ) : ℂ) else 0)]
      have hIoo : (∫ r in Ioi (0 : ℝ), (if r < 1 then ((r ^ 2 : ℝ) : ℂ) else 0)) =
          ∫ r in Ioo (0 : ℝ) 1, ((r ^ 2 : ℝ) : ℂ) := by
        rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioo]
        congr 1; ext r
        by_cases h1 : 0 < r <;> by_cases h2 : r < 1 <;> simp [h1, h2]
      rw [hIoo, setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]
      have hreal : (∫ r in (0 : ℝ)..1, ((r ^ 2 : ℝ) : ℂ)) =
          ((∫ r in (0 : ℝ)..1, r ^ 2 : ℝ) : ℂ) :=
        Complex.ofRealCLM.intervalIntegral_comp_comm ((continuous_pow 2).intervalIntegrable 0 1)
      rw [hreal, integral_pow]
      norm_num
    rw [hrad, mul_comm]
  -- Way B: Spherical coordinates `(r, u, θ) ∈ (0, 1) × (-1, 1) × (0, 2π)` via `Φ : (Fin 3 → ℝ) → (Fin 3 → ℝ)`
  have hwayB : (∫ x in Metric.ball (0 : Space 3) 1, g x) =
      ((1 / 3 : ℝ) : ℂ) * ∫ u in (-1 : ℝ)..1, ∫ θ in (0 : ℝ)..(2 * Real.pi),
        f (u • ν + Real.sqrt (1 - u ^ 2) • (Real.cos θ • e₁ + Real.sin θ • e₂)) := by
    let toL := (WithLp.equiv 2 (Fin 3 → ℝ)).symm
    have hmp_to : MeasurePreserving toL volume volume := PiLp.volume_preserving_toLp (Fin 3)
    let B_pi : Set (Fin 3 → ℝ) := {x | x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 < 1}
    have hpre_ball : toL ⁻¹' Metric.ball (0 : Space 3) 1 = B_pi := by
      ext x
      simp only [Set.mem_preimage, Metric.mem_ball, dist_zero_right, B_pi, Set.mem_ofPred_eq]
      have hsq : ‖toL x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
        simp [toL, Real.norm_eq_abs, sq_abs]
      constructor
      · intro h; nlinarith [norm_nonneg (toL x)]
      · intro h; nlinarith [norm_nonneg (toL x)]
    have hemb_to : MeasurableEmbedding toL :=
      (PiLp.homeomorph 2 (fun _ : Fin 3 => ℝ)).symm.measurableEmbedding
    rw [← hmp_to.setIntegral_preimage_emb hemb_to g (Metric.ball (0 : Space 3) 1), hpre_ball]
    -- Spherical coordinate map `Φ` on the open box `Box = (0, 1) × (-1, 1) × (0, 2π)`
    let Box : Set (Fin 3 → ℝ) := Set.univ.pi ![Ioo (0 : ℝ) 1, Ioo (-1 : ℝ) 1, Ioo (0 : ℝ) (2 * Real.pi)]
    have hBox_meas : MeasurableSet Box :=
      MeasurableSet.univ_pi fun i => by fin_cases i <;> exact measurableSet_Ioo
    let Φ : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun p =>
      ![p 0 * Real.sqrt (1 - p 1 ^ 2) * Real.cos (p 2),
        p 0 * Real.sqrt (1 - p 1 ^ 2) * Real.sin (p 2),
        p 0 * p 1]
    -- Explicit Fréchet derivative of `Φ` on `Box` and `|det| = (p 0)^2`
    let M : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ := fun p =>
      let s := Real.sqrt (1 - p 1 ^ 2)
      !![s * Real.cos (p 2), -(p 0 * p 1 / s) * Real.cos (p 2), -(p 0 * s) * Real.sin (p 2);
         s * Real.sin (p 2), -(p 0 * p 1 / s) * Real.sin (p 2), (p 0 * s) * Real.cos (p 2);
         p 1, p 0, 0]
    have hΦ_fderiv : ∀ p ∈ Box, HasFDerivWithinAt Φ ((M p).mulVecLin).toContinuousLinearMap Box p := by
      intro p hp
      have hp0 : 0 < p 0 ∧ p 0 < 1 := hp 0 (Set.mem_univ _)
      have hp1 : -1 < p 1 ∧ p 1 < 1 := hp 1 (Set.mem_univ _)
      have h1u : 0 < 1 - p 1 ^ 2 := by nlinarith
      have hs_pos : 0 < Real.sqrt (1 - p 1 ^ 2) := Real.sqrt_pos.2 h1u
      have hs_ne : Real.sqrt (1 - p 1 ^ 2) ≠ 0 := hs_pos.ne'
      have hproj : ∀ i : Fin 3, HasFDerivAt (fun q : Fin 3 → ℝ => q i)
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i) p :=
        fun i => hasFDerivAt_apply i p
      have hsqrt : HasFDerivAt (fun q : Fin 3 → ℝ => Real.sqrt (1 - q 1 ^ 2))
          ((-(p 1 / Real.sqrt (1 - p 1 ^ 2))) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1) p := by
        have h1 : HasFDerivAt (fun q : Fin 3 → ℝ => 1 - q 1 ^ 2)
            ((-(2 * p 1)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1) p := by
          have hsq : HasFDerivAt (fun q : Fin 3 → ℝ => q 1 ^ 2)
              ((2 * p 1) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1) p := by
            have h := (hasDerivAt_pow 2 (p 1)).comp_hasFDerivAt p (hproj 1)
            convert h using 1
            congr 1; norm_num
          have hsub := (hasFDerivAt_const (1 : ℝ) p).sub hsq
          convert hsub using 1
          ext v; simp
        have hc : HasFDerivAt (fun q : Fin 3 → ℝ => Real.sqrt (1 - q 1 ^ 2))
            ((1 / (2 * Real.sqrt (1 - p 1 ^ 2))) • (-(2 * p 1)) •
              ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1) p :=
          (Real.hasDerivAt_sqrt h1u.ne').comp_hasFDerivAt p h1
        convert hc using 1
        rw [smul_smul]
        congr 1
        field_simp [hs_ne]
      have hcos : HasFDerivAt (fun q : Fin 3 → ℝ => Real.cos (q 2))
          ((-Real.sin (p 2)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2) p := by
        have h := (Real.hasDerivAt_cos (p 2)).comp_hasFDerivAt p (hproj 2)
        exact h
      have hsin : HasFDerivAt (fun q : Fin 3 → ℝ => Real.sin (q 2))
          ((Real.cos (p 2)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2) p := by
        simpa [Function.comp_def] using (Real.hasDerivAt_sin (p 2)).comp_hasFDerivAt p (hproj 2)
      let Lp : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) := ((M p).mulVecLin).toContinuousLinearMap
      have hcomp0 : HasFDerivAt (fun q : Fin 3 → ℝ => Φ q 0)
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0).comp Lp) p := by
        have h0 : HasFDerivAt (fun q : Fin 3 → ℝ => Φ q 0) _ p := ((hproj 0).mul hsqrt).mul hcos
        convert h0 using 1
        ext v
        have hM00 : M p 0 0 = Real.sqrt (1 - p 1 ^ 2) * Real.cos (p 2) := rfl
        have hM01 : M p 0 1 = -(p 0 * p 1 / Real.sqrt (1 - p 1 ^ 2)) * Real.cos (p 2) := rfl
        have hM02 : M p 0 2 = -(p 0 * Real.sqrt (1 - p 1 ^ 2)) * Real.sin (p 2) := rfl
        simp [Lp, Matrix.mulVec, dotProduct, Fin.sum_univ_three, hM00, hM01, hM02]
        ring
      have hcomp1 : HasFDerivAt (fun q : Fin 3 → ℝ => Φ q 1)
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1).comp Lp) p := by
        have h1 : HasFDerivAt (fun q : Fin 3 → ℝ => Φ q 1) _ p := ((hproj 0).mul hsqrt).mul hsin
        convert h1 using 1
        ext v
        have hM10 : M p 1 0 = Real.sqrt (1 - p 1 ^ 2) * Real.sin (p 2) := rfl
        have hM11 : M p 1 1 = -(p 0 * p 1 / Real.sqrt (1 - p 1 ^ 2)) * Real.sin (p 2) := rfl
        have hM12 : M p 1 2 = (p 0 * Real.sqrt (1 - p 1 ^ 2)) * Real.cos (p 2) := rfl
        simp [Lp, Matrix.mulVec, dotProduct, Fin.sum_univ_three, hM10, hM11, hM12]
        ring
      have hcomp2 : HasFDerivAt (fun q : Fin 3 → ℝ => Φ q 2)
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2).comp Lp) p := by
        have h2 : HasFDerivAt (fun q : Fin 3 → ℝ => Φ q 2) _ p := (hproj 0).mul (hproj 1)
        convert h2 using 1
        ext v
        have hM20 : M p 2 0 = p 1 := rfl
        have hM21 : M p 2 1 = p 0 := rfl
        have hM22 : M p 2 2 = 0 := rfl
        simp [Lp, Matrix.mulVec, dotProduct, Fin.sum_univ_three, hM20, hM21, hM22]
        ring
      have hpi : HasFDerivAt Φ Lp p := by
        have hLp_eq : Lp = ContinuousLinearMap.pi
            (fun i => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).comp Lp) := by
          ext v i; simp
        rw [hLp_eq, hasFDerivAt_pi]
        intro i
        fin_cases i
        · exact hcomp0
        · exact hcomp1
        · exact hcomp2
      exact hpi.hasFDerivWithinAt
    have hdet : ∀ p ∈ Box, |(((M p).mulVecLin).toContinuousLinearMap).det| = p 0 ^ 2 := by
      intro p hp
      have hp0 : 0 < p 0 := (hp 0 (Set.mem_univ _)).1
      have hp1 : -1 < p 1 ∧ p 1 < 1 := hp 1 (Set.mem_univ _)
      have h1u : 0 < 1 - p 1 ^ 2 := by nlinarith
      have hs_sq : Real.sqrt (1 - p 1 ^ 2) ^ 2 = 1 - p 1 ^ 2 := Real.sq_sqrt h1u.le
      have hs_ne : Real.sqrt (1 - p 1 ^ 2) ≠ 0 := (Real.sqrt_pos.2 h1u).ne'
      have hdet_eq : (((M p).mulVecLin).toContinuousLinearMap).det = (M p).det := by
        change LinearMap.det ((M p).mulVecLin) = (M p).det
        exact Matrix.det_mulVecLin (M p)
      rw [hdet_eq]
      have hMdet : (M p).det = -(p 0 ^ 2) := by
        rw [Matrix.det_fin_three]
        have h00 : M p 0 0 = Real.sqrt (1 - p 1 ^ 2) * Real.cos (p 2) := rfl
        have h01 : M p 0 1 = -(p 0 * p 1 / Real.sqrt (1 - p 1 ^ 2)) * Real.cos (p 2) := rfl
        have h02 : M p 0 2 = -(p 0 * Real.sqrt (1 - p 1 ^ 2)) * Real.sin (p 2) := rfl
        have h10 : M p 1 0 = Real.sqrt (1 - p 1 ^ 2) * Real.sin (p 2) := rfl
        have h11 : M p 1 1 = -(p 0 * p 1 / Real.sqrt (1 - p 1 ^ 2)) * Real.sin (p 2) := rfl
        have h12 : M p 1 2 = (p 0 * Real.sqrt (1 - p 1 ^ 2)) * Real.cos (p 2) := rfl
        have h20 : M p 2 0 = p 1 := rfl
        have h21 : M p 2 1 = p 0 := rfl
        have h22 : M p 2 2 = 0 := rfl
        rw [h00, h01, h02, h10, h11, h12, h20, h21, h22]
        have htrig := Real.sin_sq_add_cos_sq (p 2)
        have h1 :
            Real.sqrt (1 - p 1 ^ 2) * Real.cos (p 2) *
              (-(p 0 * p 1 / Real.sqrt (1 - p 1 ^ 2)) * Real.sin (p 2)) * 0 -
            Real.sqrt (1 - p 1 ^ 2) * Real.cos (p 2) *
              (p 0 * Real.sqrt (1 - p 1 ^ 2) * Real.cos (p 2)) * p 0 -
            -(p 0 * p 1 / Real.sqrt (1 - p 1 ^ 2)) * Real.cos (p 2) *
              (Real.sqrt (1 - p 1 ^ 2) * Real.sin (p 2)) * 0 +
            -(p 0 * p 1 / Real.sqrt (1 - p 1 ^ 2)) * Real.cos (p 2) *
              (p 0 * Real.sqrt (1 - p 1 ^ 2) * Real.cos (p 2)) * p 1 +
            -(p 0 * Real.sqrt (1 - p 1 ^ 2)) * Real.sin (p 2) *
              (Real.sqrt (1 - p 1 ^ 2) * Real.sin (p 2)) * p 0 -
            -(p 0 * Real.sqrt (1 - p 1 ^ 2)) * Real.sin (p 2) *
              (-(p 0 * p 1 / Real.sqrt (1 - p 1 ^ 2)) * Real.sin (p 2)) * p 1 =
            -(p 0 ^ 2) * (Real.sqrt (1 - p 1 ^ 2) ^ 2 + p 1 ^ 2) *
              (Real.sin (p 2) ^ 2 + Real.cos (p 2) ^ 2) := by
          field_simp [hs_ne]; ring
        rw [h1, hs_sq, htrig]
        ring
      rw [hMdet, abs_neg, abs_of_nonneg (sq_nonneg (p 0))]
    have hΦ_inj : Set.InjOn Φ Box := by
      intro p hp q hq heq
      have hp0 : 0 < p 0 := (hp 0 (Set.mem_univ _)).1
      have hq0 : 0 < q 0 := (hq 0 (Set.mem_univ _)).1
      have hp1 : -1 < p 1 ∧ p 1 < 1 := hp 1 (Set.mem_univ _)
      have hq1 : -1 < q 1 ∧ q 1 < 1 := hq 1 (Set.mem_univ _)
      have hp2 : 0 < p 2 ∧ p 2 < 2 * Real.pi := hp 2 (Set.mem_univ _)
      have hq2 : 0 < q 2 ∧ q 2 < 2 * Real.pi := hq 2 (Set.mem_univ _)
      have h0 : Φ p 0 = Φ q 0 := congr_fun heq 0
      have h1 : Φ p 1 = Φ q 1 := congr_fun heq 1
      have h2 : Φ p 2 = Φ q 2 := congr_fun heq 2
      have hnorm_p : Φ p 0 ^ 2 + Φ p 1 ^ 2 + Φ p 2 ^ 2 = p 0 ^ 2 := by
        simp only [Φ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
        have hsq := Real.sq_sqrt (by nlinarith : 0 ≤ 1 - p 1 ^ 2)
        have htr := Real.sin_sq_add_cos_sq (p 2)
        calc
          (p 0 * Real.sqrt (1 - p 1 ^ 2) * Real.cos (p 2)) ^ 2 +
              (p 0 * Real.sqrt (1 - p 1 ^ 2) * Real.sin (p 2)) ^ 2 + (p 0 * p 1) ^ 2
            = p 0 ^ 2 * Real.sqrt (1 - p 1 ^ 2) ^ 2 * (Real.sin (p 2) ^ 2 + Real.cos (p 2) ^ 2) +
                p 0 ^ 2 * p 1 ^ 2 := by ring
          _ = p 0 ^ 2 := by rw [htr, hsq]; ring
      have hnorm_q : Φ q 0 ^ 2 + Φ q 1 ^ 2 + Φ q 2 ^ 2 = q 0 ^ 2 := by
        simp only [Φ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
        have hsq := Real.sq_sqrt (by nlinarith : 0 ≤ 1 - q 1 ^ 2)
        have htr := Real.sin_sq_add_cos_sq (q 2)
        calc
          (q 0 * Real.sqrt (1 - q 1 ^ 2) * Real.cos (q 2)) ^ 2 +
              (q 0 * Real.sqrt (1 - q 1 ^ 2) * Real.sin (q 2)) ^ 2 + (q 0 * q 1) ^ 2
            = q 0 ^ 2 * Real.sqrt (1 - q 1 ^ 2) ^ 2 * (Real.sin (q 2) ^ 2 + Real.cos (q 2) ^ 2) +
                q 0 ^ 2 * q 1 ^ 2 := by ring
          _ = q 0 ^ 2 := by rw [htr, hsq]; ring
      have hp0_eq : p 0 = q 0 := by
        have hsq_eq : p 0 ^ 2 = q 0 ^ 2 := by rw [← hnorm_p, ← hnorm_q, h0, h1, h2]
        nlinarith
      have hp1_eq : p 1 = q 1 := by
        simp only [Φ, Matrix.cons_val_two] at h2
        rw [hp0_eq] at h2
        exact mul_left_cancel₀ hq0.ne' h2
      have hs_pos : 0 < q 0 * Real.sqrt (1 - q 1 ^ 2) :=
        mul_pos hq0 (Real.sqrt_pos.2 (by nlinarith))
      have hcos_eq : Real.cos (p 2) = Real.cos (q 2) := by
        simp only [Φ, Matrix.cons_val_zero] at h0
        rw [hp0_eq, hp1_eq] at h0
        exact mul_left_cancel₀ hs_pos.ne' h0
      have hsin_eq : Real.sin (p 2) = Real.sin (q 2) := by
        simp only [Φ, Matrix.cons_val_one] at h1
        rw [hp0_eq, hp1_eq] at h1
        exact mul_left_cancel₀ hs_pos.ne' h1
      have hsin_neg_pi : ∀ θ : ℝ, Real.pi < θ → θ < 2 * Real.pi → Real.sin θ < 0 := by
        intro θ h1 h2
        have hpos := Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < 2 * Real.pi - θ) (by linarith)
        rw [Real.sin_two_pi_sub] at hpos
        linarith
      have hp2_eq : p 2 = q 2 := by
        by_cases hsp : p 2 ≤ Real.pi
        · have hsin_nn : 0 ≤ Real.sin (q 2) := by
            rw [← hsin_eq]; exact Real.sin_nonneg_of_nonneg_of_le_pi hp2.1.le hsp
          have hsq : q 2 ≤ Real.pi := by
            by_contra hgt; push Not at hgt
            linarith [hsin_neg_pi (q 2) hgt hq2.2]
          exact Real.injOn_cos ⟨hp2.1.le, hsp⟩ ⟨hq2.1.le, hsq⟩ hcos_eq
        · push Not at hsp
          have hsin_neg : Real.sin (q 2) < 0 := by
            rw [← hsin_eq]; exact hsin_neg_pi (p 2) hsp hp2.2
          have hsq : Real.pi < q 2 := by
            by_contra hle; push Not at hle
            have hnn := Real.sin_nonneg_of_nonneg_of_le_pi hq2.1.le hle
            linarith
          have hcos2 : Real.cos (2 * Real.pi - p 2) = Real.cos (2 * Real.pi - q 2) := by
            rw [Real.cos_two_pi_sub, Real.cos_two_pi_sub, hcos_eq]
          have heq' := Real.injOn_cos
            ⟨by linarith [hp2.2], by linarith⟩ ⟨by linarith [hq2.2], by linarith⟩ hcos2
          linarith
      ext i; fin_cases i <;> assumption
    have hΦ_img_ae : (Φ '' Box : Set (Fin 3 → ℝ)) =ᵐ[volume] B_pi := by
      have hsub : Φ '' Box ⊆ B_pi := by
        rintro _ ⟨p, hp, rfl⟩
        have hp0 : 0 < p 0 ∧ p 0 < 1 := hp 0 (Set.mem_univ _)
        have hp1 : -1 < p 1 ∧ p 1 < 1 := hp 1 (Set.mem_univ _)
        simp only [B_pi, Set.mem_ofPred_eq]
        have hf0 : Φ p 0 = p 0 * Real.sqrt (1 - p 1 ^ 2) * Real.cos (p 2) := rfl
        have hf1 : Φ p 1 = p 0 * Real.sqrt (1 - p 1 ^ 2) * Real.sin (p 2) := rfl
        have hf2 : Φ p 2 = p 0 * p 1 := rfl
        rw [hf0, hf1, hf2]
        have hsq := Real.sq_sqrt (by nlinarith : 0 ≤ 1 - p 1 ^ 2)
        have htr := Real.sin_sq_add_cos_sq (p 2)
        have h1 : (p 0 * Real.sqrt (1 - p 1 ^ 2) * Real.cos (p 2)) ^ 2 +
            (p 0 * Real.sqrt (1 - p 1 ^ 2) * Real.sin (p 2)) ^ 2 + (p 0 * p 1) ^ 2 = p 0 ^ 2 := by
          calc
            (p 0 * Real.sqrt (1 - p 1 ^ 2) * Real.cos (p 2)) ^ 2 +
                (p 0 * Real.sqrt (1 - p 1 ^ 2) * Real.sin (p 2)) ^ 2 + (p 0 * p 1) ^ 2
              = p 0 ^ 2 * Real.sqrt (1 - p 1 ^ 2) ^ 2 * (Real.sin (p 2) ^ 2 + Real.cos (p 2) ^ 2) +
                  p 0 ^ 2 * p 1 ^ 2 := by ring
            _ = p 0 ^ 2 := by rw [htr, hsq]; ring
        rw [h1]
        nlinarith [hp0.1, hp0.2]
      have hdiff_sub : B_pi \ (Φ '' Box) ⊆ {x : Fin 3 → ℝ | x 1 = 0} := by
        intro x ⟨hxB, hxnot⟩
        simp only [B_pi, Set.mem_ofPred_eq] at hxB
        by_contra hx1
        simp only [Set.mem_ofPred_eq] at hx1
        apply hxnot
        have hx1_sq : 0 < x 1 ^ 2 := sq_pos_of_ne_zero hx1
        have hr_sq_pos : 0 < x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 2)]
        let r : ℝ := Real.sqrt (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2)
        have hr_pos : 0 < r := Real.sqrt_pos.2 hr_sq_pos
        have hr2 : r ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := Real.sq_sqrt hr_sq_pos.le
        have hr_lt1 : r < 1 := by nlinarith
        let u : ℝ := x 2 / r
        have hu_abs : |u| < 1 := by
          rw [abs_div, abs_of_pos hr_pos, div_lt_one hr_pos]
          have : x 2 ^ 2 < r ^ 2 := by nlinarith [sq_nonneg (x 0)]
          nlinarith [abs_nonneg (x 2), sq_abs (x 2)]
        have hu_mem : u ∈ Ioo (-1 : ℝ) 1 := abs_lt.1 hu_abs
        let ρ : ℝ := Real.sqrt (x 0 ^ 2 + x 1 ^ 2)
        have hρ_pos : 0 < ρ := Real.sqrt_pos.2 (by nlinarith [sq_nonneg (x 0)])
        have hρ2 : ρ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := Real.sq_sqrt (by nlinarith [sq_nonneg (x 0)])
        have hρ_eq : r * Real.sqrt (1 - u ^ 2) = ρ := by
          have h1 : (r * Real.sqrt (1 - u ^ 2)) ^ 2 = ρ ^ 2 := by
            have hsq_u : Real.sqrt (1 - u ^ 2) ^ 2 = 1 - u ^ 2 :=
              Real.sq_sqrt (by nlinarith [hu_mem.1, hu_mem.2])
            rw [mul_pow, hsq_u]
            have h2 : r ^ 2 * (1 - u ^ 2) = r ^ 2 - x 2 ^ 2 := by
              dsimp [u]; field_simp [hr_pos.ne']
            rw [h2, hr2, hρ2]; ring
          nlinarith [mul_nonneg hr_pos.le (Real.sqrt_nonneg (1 - u ^ 2))]
        have hratio_abs : |x 0 / ρ| < 1 := by
          rw [abs_div, abs_of_pos hρ_pos, div_lt_one hρ_pos]
          have : x 0 ^ 2 < ρ ^ 2 := by nlinarith
          nlinarith [abs_nonneg (x 0), sq_abs (x 0)]
        have hratio_Icc : x 0 / ρ ∈ Icc (-1 : ℝ) 1 :=
          ⟨(abs_lt.1 hratio_abs).1.le, (abs_lt.1 hratio_abs).2.le⟩
        let α : ℝ := Real.arccos (x 0 / ρ)
        have hα_pos : 0 < α := Real.arccos_pos.2 (abs_lt.1 hratio_abs).2
        have hα_lt : α < Real.pi := Real.arccos_lt_pi.2 (abs_lt.1 hratio_abs).1
        have hcos_α : Real.cos α = x 0 / ρ := Real.cos_arccos hratio_Icc.1 hratio_Icc.2
        have hsin_α_pos : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα_pos hα_lt
        have hsin_α_sq : Real.sin α ^ 2 = (x 1 / ρ) ^ 2 := by
          have htr := Real.sin_sq_add_cos_sq α
          rw [hcos_α] at htr
          have h1 : Real.sin α ^ 2 = 1 - (x 0 / ρ) ^ 2 := by linarith
          rw [h1]
          field_simp [hρ_pos.ne']
          linarith [hρ2]
        have hpi := Real.pi_pos
        rcases lt_or_gt_of_ne hx1 with hx1_neg | hx1_pos
        · refine ⟨![r, u, 2 * Real.pi - α], ?_, ?_⟩
          · intro i _
            fin_cases i
            · exact ⟨hr_pos, hr_lt1⟩
            · exact hu_mem
            · change 2 * Real.pi - α ∈ Ioo (0 : ℝ) (2 * Real.pi)
              exact ⟨by linarith, by linarith⟩
          · have hsin_eq : Real.sin (2 * Real.pi - α) = x 1 / ρ := by
              rw [Real.sin_two_pi_sub]
              have : x 1 / ρ < 0 := div_neg_of_neg_of_pos hx1_neg hρ_pos
              nlinarith
            ext i; fin_cases i
            · change r * Real.sqrt (1 - u ^ 2) * Real.cos (2 * Real.pi - α) = x 0
              rw [hρ_eq, Real.cos_two_pi_sub, hcos_α]
              exact mul_div_cancel₀ (x 0) hρ_pos.ne'
            · change r * Real.sqrt (1 - u ^ 2) * Real.sin (2 * Real.pi - α) = x 1
              rw [hρ_eq, hsin_eq]
              exact mul_div_cancel₀ (x 1) hρ_pos.ne'
            · change r * u = x 2
              exact mul_div_cancel₀ (x 2) hr_pos.ne'
        · refine ⟨![r, u, α], ?_, ?_⟩
          · intro i _
            fin_cases i
            · exact ⟨hr_pos, hr_lt1⟩
            · exact hu_mem
            · change α ∈ Ioo (0 : ℝ) (2 * Real.pi)
              exact ⟨hα_pos, by linarith⟩
          · have hsin_eq : Real.sin α = x 1 / ρ := by
              have : 0 < x 1 / ρ := div_pos hx1_pos hρ_pos
              nlinarith
            ext i; fin_cases i
            · change r * Real.sqrt (1 - u ^ 2) * Real.cos α = x 0
              rw [hρ_eq, hcos_α]
              exact mul_div_cancel₀ (x 0) hρ_pos.ne'
            · change r * Real.sqrt (1 - u ^ 2) * Real.sin α = x 1
              rw [hρ_eq, hsin_eq]
              exact mul_div_cancel₀ (x 1) hρ_pos.ne'
            · change r * u = x 2
              exact mul_div_cancel₀ (x 2) hr_pos.ne'
      have hplane_null : volume ({x : Fin 3 → ℝ | x 1 = 0} : Set (Fin 3 → ℝ)) = 0 := by
        have hker : ({x : Fin 3 → ℝ | x 1 = 0} : Set (Fin 3 → ℝ)) =
            (LinearMap.ker (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1) : Set (Fin 3 → ℝ)) := by
          ext x; simp
        rw [hker]
        refine Measure.addHaar_submodule volume _ ?_
        intro htop
        have hmem : (Pi.single 1 (1 : ℝ) : Fin 3 → ℝ) ∈
            LinearMap.ker (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1) := by
          rw [htop]; trivial
        simp at hmem
      exact MeasureTheory.ae_eq_set.2 ⟨by simp [Set.sdiff_eq_empty.2 hsub],
        measure_mono_null hdiff_sub hplane_null⟩
    rw [← setIntegral_congr_set hΦ_img_ae,
      integral_image_eq_integral_abs_det_fderiv_smul volume hBox_meas hΦ_fderiv hΦ_inj (fun x => g (toL x))]
    have hcongr : ∀ p ∈ Box,
        |(((M p).mulVecLin).toContinuousLinearMap).det| • g (toL (Φ p)) =
        ((p 0 ^ 2 : ℝ) : ℂ) *
          f (p 1 • ν + Real.sqrt (1 - p 1 ^ 2) • (Real.cos (p 2) • e₁ + Real.sin (p 2) • e₂)) := by
      intro p hp
      rw [hdet p hp, Complex.real_smul]
      congr 1
      have hp0 : 0 < p 0 := (hp 0 (Set.mem_univ _)).1
      have hp1 : -1 < p 1 ∧ p 1 < 1 := hp 1 (Set.mem_univ _)
      have hnorm : ‖toL (Φ p)‖ = p 0 := by
        have hsq : ‖toL (Φ p)‖ ^ 2 = p 0 ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
          have h0 : (toL (Φ p)) 0 = p 0 * Real.sqrt (1 - p 1 ^ 2) * Real.cos (p 2) := rfl
          have h1 : (toL (Φ p)) 1 = p 0 * Real.sqrt (1 - p 1 ^ 2) * Real.sin (p 2) := rfl
          have h2 : (toL (Φ p)) 2 = p 0 * p 1 := rfl
          rw [h0, h1, h2]
          simp only [Real.norm_eq_abs, sq_abs]
          have hsq1 := Real.sq_sqrt (by nlinarith : 0 ≤ 1 - p 1 ^ 2)
          have htr := Real.sin_sq_add_cos_sq (p 2)
          calc
            (p 0 * Real.sqrt (1 - p 1 ^ 2) * Real.cos (p 2)) ^ 2 +
                (p 0 * Real.sqrt (1 - p 1 ^ 2) * Real.sin (p 2)) ^ 2 + (p 0 * p 1) ^ 2
              = p 0 ^ 2 * Real.sqrt (1 - p 1 ^ 2) ^ 2 * (Real.sin (p 2) ^ 2 + Real.cos (p 2) ^ 2) +
                  p 0 ^ 2 * p 1 ^ 2 := by ring
            _ = p 0 ^ 2 := by rw [htr, hsq1]; ring
        nlinarith [norm_nonneg (toL (Φ p))]
      simp only [g, hnorm, hp0.ne', ↓reduceIte, hU_apply]
      congr 1
      have h0 : (toL (Φ p)) 0 = p 0 * Real.sqrt (1 - p 1 ^ 2) * Real.cos (p 2) := rfl
      have h1 : (toL (Φ p)) 1 = p 0 * Real.sqrt (1 - p 1 ^ 2) * Real.sin (p 2) := rfl
      have h2 : (toL (Φ p)) 2 = p 0 * p 1 := rfl
      rw [h0, h1, h2, smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_add, smul_smul, smul_smul]
      have h1' : (p 0)⁻¹ * (p 0 * Real.sqrt (1 - p 1 ^ 2) * Real.cos (p 2)) =
          Real.sqrt (1 - p 1 ^ 2) * Real.cos (p 2) := by field_simp [hp0.ne']
      have h2' : (p 0)⁻¹ * (p 0 * Real.sqrt (1 - p 1 ^ 2) * Real.sin (p 2)) =
          Real.sqrt (1 - p 1 ^ 2) * Real.sin (p 2) := by field_simp [hp0.ne']
      have h3' : (p 0)⁻¹ * (p 0 * p 1) = p 1 := by field_simp [hp0.ne']
      rw [h1', h2', h3']
      abel
    rw [setIntegral_congr_fun hBox_meas hcongr]
    -- Factor the box integral over `(Fin 3 → ℝ) ≃ ℝ × (ℝ × ℝ)` by Fubini!
    let e3 : (Fin 3 → ℝ) ≃ᵐ ℝ × (ℝ × ℝ) :=
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).trans
        (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ)
          ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 => ℝ) 0).trans
            (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ)
              (MeasurableEquiv.funUnique (Fin 1) ℝ))))
    have hmp_e3 : MeasurePreserving e3 volume (volume.prod (volume.prod volume)) := by
      dsimp [e3]
      refine ((MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).trans ?_)
      refine MeasurePreserving.prod (MeasurePreserving.id _) ?_
      refine ((MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 2 => ℝ) 0).trans ?_)
      exact MeasurePreserving.prod (MeasurePreserving.id _)
        (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ)
    have he3_apply : ∀ p : Fin 3 → ℝ, e3 p = (p 0, (p 1, p 2)) := fun p => rfl
    have hpre_box : e3 ⁻¹' (Ioo (0 : ℝ) 1 ×ˢ (Ioo (-1 : ℝ) 1 ×ˢ Ioo (0 : ℝ) (2 * Real.pi))) = Box := by
      ext p
      simp only [Set.mem_preimage, he3_apply, Set.mem_prod, Box, Set.mem_univ_pi]
      constructor
      · rintro ⟨h0, h1, h2⟩ i
        fin_cases i
        · exact h0
        · exact h1
        · exact h2
      · intro h
        exact ⟨h 0, h 1, h 2⟩
    let F_prod : ℝ × (ℝ × ℝ) → ℂ := fun z =>
      ((z.1 ^ 2 : ℝ) : ℂ) *
        f (z.2.1 • ν + Real.sqrt (1 - z.2.1 ^ 2) • (Real.cos z.2.2 • e₁ + Real.sin z.2.2 • e₂))
    have hrew_fn : (fun p : Fin 3 → ℝ =>
        ((p 0 ^ 2 : ℝ) : ℂ) *
          f (p 1 • ν + Real.sqrt (1 - p 1 ^ 2) • (Real.cos (p 2) • e₁ + Real.sin (p 2) • e₂))) =
        fun p => F_prod (e3 p) := by
      ext p; simp [F_prod, he3_apply]
    rw [hrew_fn, ← hpre_box,
      hmp_e3.setIntegral_preimage_emb e3.measurableEmbedding F_prod
        (Ioo (0 : ℝ) 1 ×ˢ (Ioo (-1 : ℝ) 1 ×ˢ Ioo (0 : ℝ) (2 * Real.pi)))]
    rw [setIntegral_prod_mul (f := fun r : ℝ => ((r ^ 2 : ℝ) : ℂ))
      (g := fun z : ℝ × ℝ =>
        f (z.1 • ν + Real.sqrt (1 - z.1 ^ 2) • (Real.cos z.2 • e₁ + Real.sin z.2 • e₂)))]
    have hrad : (∫ r in Ioo (0 : ℝ) 1, ((r ^ 2 : ℝ) : ℂ)) = ((1 / 3 : ℝ) : ℂ) := by
      rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]
      have hreal : (∫ r in (0 : ℝ)..1, ((r ^ 2 : ℝ) : ℂ)) =
          ((∫ r in (0 : ℝ)..1, r ^ 2 : ℝ) : ℂ) :=
        Complex.ofRealCLM.intervalIntegral_comp_comm ((continuous_pow 2).intervalIntegrable 0 1)
      rw [hreal, integral_pow]; norm_num
    rw [hrad]
    congr 1
    have hcont_2d : Continuous (fun z : ℝ × ℝ =>
        f (z.1 • ν + Real.sqrt (1 - z.1 ^ 2) • (Real.cos z.2 • e₁ + Real.sin z.2 • e₂))) := by
      refine hf.comp ?_
      refine (continuous_fst.smul continuous_const).add ?_
      refine (Real.continuous_sqrt.comp (continuous_const.sub (continuous_fst.pow 2))).smul ?_
      exact ((Real.continuous_cos.comp continuous_snd).smul continuous_const).add
        ((Real.continuous_sin.comp continuous_snd).smul continuous_const)
    have hint_2d : IntegrableOn (fun z : ℝ × ℝ =>
        f (z.1 • ν + Real.sqrt (1 - z.1 ^ 2) • (Real.cos z.2 • e₁ + Real.sin z.2 • e₂)))
        (Ioo (-1 : ℝ) 1 ×ˢ Ioo (0 : ℝ) (2 * Real.pi)) (volume.prod volume) := by
      refine (hcont_2d.continuousOn.integrableOn_compact
        ((isCompact_Icc (a := (-1 : ℝ)) (b := 1)).prod
          (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)))).mono_set ?_
      exact Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
    rw [setIntegral_prod _ hint_2d]
    have hinner : ∀ u : ℝ,
        (∫ θ in Ioo (0 : ℝ) (2 * Real.pi),
          f (u • ν + Real.sqrt (1 - u ^ 2) • (Real.cos θ • e₁ + Real.sin θ • e₂))) =
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          f (u • ν + Real.sqrt (1 - u ^ 2) • (Real.cos θ • e₁ + Real.sin θ • e₂)) := by
      intro u
      rw [setIntegral_congr_set Ioo_ae_eq_Ioc,
        ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
    simp_rw [hinner]
    rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]
  have h13_ne : (((1 / 3 : ℝ) : ℂ)) ≠ 0 := by norm_num
  exact mul_left_cancel₀ h13_ne (hwayA.symm.trans hwayB)

/-! ### 4. Smooth Radial Extension of Spherical Masks & Iterated `D_lat` IBP -/

/-- Smooth shell cutoff `ψ_shell` equal to `1` on `[3/4, 5/4]` and `0` outside `(1/2, 3/2)`. -/
private def shellBump : ContDiffBump (1 : ℝ) :=
  ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩

/-- Smooth global extension of a spherical mask `b : Space 3 → ℂ` to all of `Space 3`
that agrees with `b` on `𝕊²`, vanishes on `‖x‖ ≤ 1/2`, and preserves `‖D^j b‖ ≤ C'_j D^j`
everywhere on `Space 3`. -/
private def sphereExtend (b : Space 3 → ℂ) (x : Space 3) : ℂ :=
  if ‖x‖ ≤ 1 / 4 then 0
  else ((shellBump ‖x‖ : ℝ) : ℂ) * b (‖x‖⁻¹ • x)

private lemma sphereExtend_on_sphere (b : Space 3 → ℂ) {u : Space 3} (hu : u ∈ unitSphere 3) :
    sphereExtend b u = b u := by
  have hu1 : ‖u‖ = 1 := by simpa [unitSphere, Metric.mem_sphere] using hu
  have hnot : ¬ (‖u‖ ≤ 1 / 4) := by linarith
  have hbump1 : shellBump ‖u‖ = 1 := by
    rw [hu1]
    exact shellBump.one_of_mem_closedBall (by simp [shellBump])
  unfold sphereExtend
  rw [ite_eq_right hnot, hbump1, hu1, inv_one, one_smul, Complex.ofReal_one, one_mul]

private lemma sphereExtend_eq_zero_of_lt_half (b : Space 3 → ℂ) {x : Space 3} (hx : ‖x‖ < 1 / 2) :
    sphereExtend b x = 0 := by
  by_cases h4 : ‖x‖ ≤ 1 / 4
  · simp only [sphereExtend, h4, ↓reduceIte]
  · have hzero : shellBump ‖x‖ = 0 := by
      refine shellBump.zero_of_le_dist ?_
      rw [Real.dist_eq, abs_of_neg (by linarith)]
      dsimp [shellBump]; linarith
    simp only [sphereExtend, h4, ↓reduceIte, hzero, Complex.ofReal_zero, zero_mul]

private lemma sphereExtend_eq_zero_of_gt_three_halves (b : Space 3 → ℂ) {x : Space 3}
    (hx : 3 / 2 < ‖x‖) : sphereExtend b x = 0 := by
  have hnot : ¬ (‖x‖ ≤ 1 / 4) := by linarith
  have hzero : shellBump ‖x‖ = 0 := by
    refine shellBump.zero_of_le_dist ?_
    rw [Real.dist_eq, abs_of_pos (by linarith)]
    dsimp [shellBump]; linarith
  simp only [sphereExtend, hnot, ↓reduceIte, hzero, Complex.ofReal_zero, zero_mul]

private lemma contDiff_sphereExtend {b : Space 3 → ℂ} (hb : ContDiff ℝ (∞ : WithTop ℕ∞) b) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (sphereExtend b) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : ‖x‖ < 1 / 2
  · have hopen : IsOpen {y : Space 3 | ‖y‖ < 1 / 2} := isOpen_lt continuous_norm continuous_const
    have hEq : sphereExtend b =ᶠ[nhds x] (fun _ => (0 : ℂ)) := by
      filter_upwards [hopen.mem_nhds hx] with y hy
      exact sphereExtend_eq_zero_of_lt_half b hy
    exact contDiffAt_const.congr_of_eventuallyEq hEq
  · push Not at hx
    have hx_ne : x ≠ 0 := fun h => by rw [h, norm_zero] at hx; linarith
    have hopen : IsOpen {y : Space 3 | 1 / 4 < ‖y‖} := isOpen_lt continuous_const continuous_norm
    have hEq : sphereExtend b =ᶠ[nhds x]
        fun y => ((shellBump ‖y‖ : ℝ) : ℂ) * b (‖y‖⁻¹ • y) := by
      filter_upwards [hopen.mem_nhds (by linarith : 1 / 4 < ‖x‖)] with y hy
      simp only [sphereExtend, not_le.2 hy, ↓reduceIte]
    have hnorm_cd : ContDiffAt ℝ (∞ : WithTop ℕ∞) (fun y : Space 3 => ‖y‖) x :=
      contDiffAt_norm ℝ hx_ne
    have h1 : ContDiffAt ℝ (∞ : WithTop ℕ∞) (fun y : Space 3 => ((shellBump ‖y‖ : ℝ) : ℂ)) x :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp x (shellBump.contDiff.contDiffAt.comp x hnorm_cd)
    have hunit_cd : ContDiffAt ℝ (∞ : WithTop ℕ∞) (fun y : Space 3 => ‖y‖⁻¹ • y) x :=
      (hnorm_cd.inv (by linarith : ‖x‖ ≠ 0)).smul contDiffAt_id
    have h2 : ContDiffAt ℝ (∞ : WithTop ℕ∞) (fun y : Space 3 => b (‖y‖⁻¹ • y)) x :=
      hb.contDiffAt.comp x hunit_cd
    exact (h1.mul h2).congr_of_eventuallyEq hEq

/-- Global derivative bound for `sphereExtend b` on all of `Space 3` from the spherical
derivative bound on `unitSphere 3`. -/
private lemma exists_sphereExtend_deriv_bound (N_max : ℕ) (C_d : ℕ → ℝ) (hC_d : ∀ j, 0 < C_d j) :
    ∃ C_ext : ℕ → ℝ, (∀ j, 0 < C_ext j) ∧
      ∀ (D : ℝ) (b : Space 3 → ℂ),
        1 ≤ D →
        ContDiff ℝ (∞ : WithTop ℕ∞) b →
        (∀ j ≤ N_max, ∀ u ∈ unitSphere 3, ‖iteratedFDeriv ℝ j b u‖ ≤ C_d j * D ^ j) →
        ∀ j ≤ N_max, ∀ x : Space 3,
          ‖iteratedFDeriv ℝ j (sphereExtend b) x‖ ≤ C_ext j * D ^ j := by
  -- Smooth functions `f_sh(x) = shellBump ‖x‖` and `f_unit(x) = ‖x‖⁻¹ • x` on the compact annulus `A = {1/2 ≤ ‖x‖ ≤ 3/2}`
  let Ann : Set (Space 3) := {x : Space 3 | 1 / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ 3 / 2}
  have hAnn_cpt : IsCompact Ann := by
    have hsub : Ann ⊆ Metric.closedBall (0 : Space 3) (3 / 2) := fun x hx => by
      rw [Metric.mem_closedBall, dist_zero_right]; exact hx.2
    have hclosed : IsClosed Ann :=
      (isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)
    exact (isCompact_closedBall (0 : Space 3) (3 / 2)).of_isClosed_subset hclosed hsub
  let OpenAnn : Set (Space 3) := {x : Space 3 | 1 / 4 < ‖x‖ ∧ ‖x‖ < 2}
  have hOpenAnn_open : IsOpen OpenAnn :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hAnn_sub : Ann ⊆ OpenAnn := fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  let f_sh : Space 3 → ℂ := fun x => ((shellBump ‖x‖ : ℝ) : ℂ)
  let f_unit : Space 3 → Space 3 := fun x => ‖x‖⁻¹ • x
  have hf_sh_cd : ContDiffOn ℝ (∞ : WithTop ℕ∞) f_sh OpenAnn := fun x hx => by
    have hx_ne : x ≠ 0 := fun h0 => by
      have hx1 : 1 / 4 < ‖x‖ := hx.1
      rw [h0, norm_zero] at hx1; linarith
    exact (Complex.ofRealCLM.contDiff.contDiffAt.comp x
      (shellBump.contDiff.contDiffAt.comp x (contDiffAt_norm ℝ hx_ne))).contDiffWithinAt
  have hf_unit_cd : ContDiffOn ℝ (∞ : WithTop ℕ∞) f_unit OpenAnn := fun x hx => by
    have hx1 : 1 / 4 < ‖x‖ := hx.1
    have hx_ne : x ≠ 0 := fun h0 => by rw [h0, norm_zero] at hx1; linarith
    have hncd : ContDiffAt ℝ (∞ : WithTop ℕ∞) (fun y : Space 3 => ‖y‖) x := contDiffAt_norm ℝ hx_ne
    exact ((hncd.inv (by linarith : ‖x‖ ≠ 0)).smul contDiffAt_id).contDiffWithinAt
  -- Uniform bounds on `f_sh` and `f_unit` derivatives over compact `Ann`
  have hsh_bdd : ∀ j : ℕ, ∃ M : ℝ, 0 < M ∧ ∀ x ∈ Ann, ‖iteratedFDeriv ℝ j f_sh x‖ ≤ M := by
    intro j
    have hcont : ContinuousOn (fun x => iteratedFDeriv ℝ j f_sh x) Ann := by
      have hcd_ann : ContDiffOn ℝ (∞ : WithTop ℕ∞) f_sh OpenAnn := hf_sh_cd
      intro x hx
      have hca := (hcd_ann.contDiffAt (hOpenAnn_open.mem_nhds (hAnn_sub hx))).continuousAt_iteratedFDeriv
        (by simp : (j : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))
      exact hca.continuousWithinAt
    obtain ⟨M, hM⟩ := hAnn_cpt.exists_bound_of_continuousOn hcont
    exact ⟨max M 0 + 1, by positivity, fun x hx => le_trans (hM x hx) (by linarith [le_max_left M 0])⟩
  have hunit_bdd : ∀ j : ℕ, ∃ M : ℝ, 1 ≤ M ∧ ∀ x ∈ Ann, ‖iteratedFDeriv ℝ j f_unit x‖ ≤ M := by
    intro j
    have hcont : ContinuousOn (fun x => iteratedFDeriv ℝ j f_unit x) Ann := by
      intro x hx
      have hca := (hf_unit_cd.contDiffAt (hOpenAnn_open.mem_nhds (hAnn_sub hx))).continuousAt_iteratedFDeriv
        (by simp : (j : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))
      exact hca.continuousWithinAt
    obtain ⟨M, hM⟩ := hAnn_cpt.exists_bound_of_continuousOn hcont
    exact ⟨max M 1, le_max_right _ _, fun x hx => le_trans (hM x hx) (le_max_left _ _)⟩
  let M_sh : ℕ → ℝ := fun j => Classical.choose (hsh_bdd j)
  have hM_sh : ∀ j, 0 < M_sh j ∧ ∀ x ∈ Ann, ‖iteratedFDeriv ℝ j f_sh x‖ ≤ M_sh j :=
    fun j => Classical.choose_spec (hsh_bdd j)
  let M_unit_raw : ℕ → ℝ := fun j => Classical.choose (hunit_bdd j)
  have hM_unit_raw : ∀ j, 1 ≤ M_unit_raw j ∧ ∀ x ∈ Ann, ‖iteratedFDeriv ℝ j f_unit x‖ ≤ M_unit_raw j :=
    fun j => Classical.choose_spec (hunit_bdd j)
  let M_u : ℝ := (Finset.range (N_max + 1)).sup' ⟨0, Finset.mem_range.2 (Nat.succ_pos _)⟩ M_unit_raw
  have hMu_ge1 : 1 ≤ M_u := le_trans (hM_unit_raw 0).1
    (Finset.le_sup' M_unit_raw (Finset.mem_range.2 (Nat.succ_pos _)))
  let C_d_max : ℝ := (Finset.range (N_max + 1)).sup' ⟨0, Finset.mem_range.2 (Nat.succ_pos _)⟩ C_d
  have hCdmax_pos : 0 < C_d_max := lt_of_lt_of_le (hC_d 0)
    (Finset.le_sup' C_d (Finset.mem_range.2 (Nat.succ_pos _)))
  let C_ext : ℕ → ℝ := fun j =>
    ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * M_sh i *
      (((j - i).factorial : ℝ) * C_d_max * M_u ^ (j - i)) + 1
  have hC_ext_pos : ∀ j : ℕ, 0 < C_ext j := fun j => by
    dsimp [C_ext]
    have hsum_nn : 0 ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * M_sh i *
        (((j - i).factorial : ℝ) * C_d_max * M_u ^ (j - i)) :=
      Finset.sum_nonneg fun i _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hM_sh i).1.le)
        (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hCdmax_pos.le) (pow_nonneg (by linarith) _))
    linarith
  refine ⟨C_ext, hC_ext_pos, ?_⟩
  intro D b hD hb hbd j hj x
  by_cases hx_lo : ‖x‖ < 1 / 2
  · have hEq : sphereExtend b =ᶠ[nhds x] (fun _ => (0 : ℂ)) := by
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hx_lo] with y hy
      exact sphereExtend_eq_zero_of_lt_half b hy
    rw [(Filter.EventuallyEq.iteratedFDeriv ℝ hEq j).self_of_nhds]
    cases j with
    | zero => simp; exact (hC_ext_pos 0).le
    | succ m =>
      rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero m), Pi.zero_apply, norm_zero]
      exact mul_nonneg (hC_ext_pos _).le (by positivity)
  · by_cases hx_hi : 3 / 2 < ‖x‖
    · have hEq : sphereExtend b =ᶠ[nhds x] (fun _ => (0 : ℂ)) := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx_hi] with y hy
        exact sphereExtend_eq_zero_of_gt_three_halves b hy
      rw [(Filter.EventuallyEq.iteratedFDeriv ℝ hEq j).self_of_nhds]
      cases j with
      | zero => simp; exact (hC_ext_pos 0).le
      | succ m =>
        rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero m), Pi.zero_apply, norm_zero]
        exact mul_nonneg (hC_ext_pos _).le (by positivity)
    · push Not at hx_lo hx_hi
      have hxAnn : x ∈ Ann := ⟨hx_lo, hx_hi⟩
      have hxOpen : x ∈ OpenAnn := hAnn_sub hxAnn
      have hEq : sphereExtend b =ᶠ[nhds x] fun y => f_sh y * (b ∘ f_unit) y := by
        filter_upwards [hOpenAnn_open.mem_nhds hxOpen] with y hy
        simp only [sphereExtend, f_sh, f_unit, Function.comp_apply, not_le.2 hy.1, ↓reduceIte]
      rw [(Filter.EventuallyEq.iteratedFDeriv ℝ hEq j).self_of_nhds]
      have hcomp_cd : ContDiffOn ℝ (∞ : WithTop ℕ∞) (b ∘ f_unit) OpenAnn :=
        hb.contDiffOn.comp hf_unit_cd (Set.mapsTo_univ _ _)
      have hmul_eq : iteratedFDeriv ℝ j (fun y => f_sh y * (b ∘ f_unit) y) x =
          iteratedFDerivWithin ℝ j (fun y => f_sh y * (b ∘ f_unit) y) OpenAnn x :=
        (iteratedFDerivWithin_of_isOpen j hOpenAnn_open hxOpen).symm
      rw [hmul_eq]
      have hmul_le := norm_iteratedFDerivWithin_mul_le hf_sh_cd hcomp_cd hOpenAnn_open.uniqueDiffOn
        hxOpen (by simp : (j : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))
      refine hmul_le.trans ?_
      have hterm_le : ∀ i ∈ Finset.range (j + 1),
          (j.choose i : ℝ) * ‖iteratedFDerivWithin ℝ i f_sh OpenAnn x‖ *
            ‖iteratedFDerivWithin ℝ (j - i) (b ∘ f_unit) OpenAnn x‖ ≤
          ((j.choose i : ℝ) * M_sh i * (((j - i).factorial : ℝ) * C_d_max * M_u ^ (j - i))) * D ^ j := by
        intro i hi
        have hi_le : i ≤ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
        rw [iteratedFDerivWithin_of_isOpen i hOpenAnn_open hxOpen]
        have h1 : ‖iteratedFDeriv ℝ i f_sh x‖ ≤ M_sh i := (hM_sh i).2 x hxAnn
        have hfx_sph : f_unit x ∈ unitSphere 3 := by
          simp only [unitSphere, Metric.mem_sphere, dist_zero_right, f_unit, norm_smul, norm_inv,
            norm_norm]
          exact inv_mul_cancel₀ (by linarith : ‖x‖ ≠ 0)
        have hcomp_le : ‖iteratedFDerivWithin ℝ (j - i) (b ∘ f_unit) OpenAnn x‖ ≤
            ((j - i).factorial : ℝ) * (C_d_max * D ^ (j - i)) * M_u ^ (j - i) := by
          refine norm_iteratedFDerivWithin_comp_le hb.contDiffOn hf_unit_cd
            (by simp : ((j - i : ℕ) : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞)) uniqueDiffOn_univ
            hOpenAnn_open.uniqueDiffOn (Set.mapsTo_univ _ _) hxOpen ?_ ?_
          · intro l hl
            rw [iteratedFDerivWithin_univ]
            have hl_N : l ≤ N_max := by omega
            have hbl := hbd l hl_N (f_unit x) hfx_sph
            have hCd_le : C_d l ≤ C_d_max := Finset.le_sup' C_d (Finset.mem_range.2 (by omega))
            have hDl : D ^ l ≤ D ^ (j - i) := pow_le_pow_right₀ hD hl
            exact hbl.trans (mul_le_mul hCd_le hDl (by positivity) hCdmax_pos.le)
          · intro l _ hl
            rw [iteratedFDerivWithin_of_isOpen l hOpenAnn_open hxOpen]
            have h1u := (hM_unit_raw l).2 x hxAnn
            have hMu_l : M_unit_raw l ≤ M_u := Finset.le_sup' M_unit_raw (Finset.mem_range.2 (by omega))
            have hpow : M_u ≤ M_u ^ l := by
              calc M_u = M_u ^ 1 := (pow_one M_u).symm
                _ ≤ M_u ^ l := pow_le_pow_right₀ hMu_ge1 (by omega)
            exact h1u.trans (hMu_l.trans hpow)
        have hD_le : D ^ (j - i) ≤ D ^ j := pow_le_pow_right₀ hD (Nat.sub_le j i)
        have hprod1 : (j.choose i : ℝ) * ‖iteratedFDeriv ℝ i f_sh x‖ ≤ (j.choose i : ℝ) * M_sh i :=
          mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
        have hcomp_le' : ‖iteratedFDerivWithin ℝ (j - i) (b ∘ f_unit) OpenAnn x‖ ≤
            (((j - i).factorial : ℝ) * C_d_max * M_u ^ (j - i)) * D ^ j := by
          have hfac_nn : 0 ≤ ((j - i).factorial : ℝ) * C_d_max * M_u ^ (j - i) :=
            mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hCdmax_pos.le) (pow_nonneg (by linarith) _)
          have := mul_le_mul_of_nonneg_left hD_le hfac_nn
          linarith
        calc
          (j.choose i : ℝ) * ‖iteratedFDeriv ℝ i f_sh x‖ *
              ‖iteratedFDerivWithin ℝ (j - i) (b ∘ f_unit) OpenAnn x‖
            ≤ ((j.choose i : ℝ) * M_sh i) *
                ((((j - i).factorial : ℝ) * C_d_max * M_u ^ (j - i)) * D ^ j) :=
              mul_le_mul hprod1 hcomp_le' (norm_nonneg _)
                (mul_nonneg (Nat.cast_nonneg _) (hM_sh i).1.le)
          _ = ((j.choose i : ℝ) * M_sh i *
                (((j - i).factorial : ℝ) * C_d_max * M_u ^ (j - i))) * D ^ j := by ring
      calc
        ∑ i ∈ Finset.range (j + 1),
            (j.choose i : ℝ) * ‖iteratedFDerivWithin ℝ i f_sh OpenAnn x‖ *
              ‖iteratedFDerivWithin ℝ (j - i) (b ∘ f_unit) OpenAnn x‖
          ≤ ∑ i ∈ Finset.range (j + 1),
              ((j.choose i : ℝ) * M_sh i *
                (((j - i).factorial : ℝ) * C_d_max * M_u ^ (j - i))) * D ^ j :=
            Finset.sum_le_sum hterm_le
        _ = (∑ i ∈ Finset.range (j + 1),
              (j.choose i : ℝ) * M_sh i *
                (((j - i).factorial : ℝ) * C_d_max * M_u ^ (j - i))) * D ^ j :=
            (Finset.sum_mul _ _ _).symm
        _ ≤ C_ext j * D ^ j := by
            refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (by linarith) j)
            dsimp [C_ext]; linarith

/-! ### 5. Latitude Derivative Operator `D_lat` and 4-Fold IBP on `[-1, 1]` -/

/-- Exact 1D integration by parts on `[a, b]` requiring differentiability only on the open
interval `(a, b)` (so square-root endpoints `u = ±1` require no limiting argument!). -/
private lemma ibp_ePhase_Ioo {a b ξ₀ : ℝ} (hab : a ≤ b) (hξ₀ : ξ₀ ≠ 0) (f f' : ℝ → ℂ)
    (hf_cont : ContinuousOn f (Icc a b))
    (hf_deriv : ∀ u ∈ Ioo a b, HasDerivAt f (f' u) u)
    (hf'_cont : ContinuousOn f' (Icc a b)) :
    (∫ u in a..b, ePhase (ξ₀ * u) * f u) =
      (2 * (Real.pi : ℂ) * Complex.I * (ξ₀ : ℂ))⁻¹ *
        (ePhase (ξ₀ * b) * f b - ePhase (ξ₀ * a) * f a -
          ∫ u in a..b, ePhase (ξ₀ * u) * f' u) := by
  let c : ℂ := 2 * (Real.pi : ℂ) * Complex.I * (ξ₀ : ℂ)
  have hc : c ≠ 0 := by
    dsimp [c]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
      (Complex.ofReal_ne_zero.2 Real.pi_ne_zero)) Complex.I_ne_zero)
      (Complex.ofReal_ne_zero.2 hξ₀)
  have hF_cont : ContinuousOn (fun u => ePhase (ξ₀ * u) * f u) (Icc a b) :=
    (continuous_ePhase.comp (continuous_const.mul continuous_id)).continuousOn.mul hf_cont
  have hF_deriv : ∀ u ∈ Ioo a b,
      HasDerivAt (fun t => ePhase (ξ₀ * t) * f t)
        (c * (ePhase (ξ₀ * u) * f u) + ePhase (ξ₀ * u) * f' u) u := by
    intro u hu
    have h1 := (hasDerivAt_ePhase_mul ξ₀ u).mul (hf_deriv u hu)
    convert h1 using 1
    dsimp [c]; ring
  have h_int1 : IntervalIntegrable (fun u => ePhase (ξ₀ * u) * f u) volume a b :=
    hF_cont.intervalIntegrable_of_Icc hab
  have h_int2 : IntervalIntegrable (fun u => ePhase (ξ₀ * u) * f' u) volume a b :=
    ((continuous_ePhase.comp (continuous_const.mul continuous_id)).continuousOn.mul
      hf'_cont).intervalIntegrable_of_Icc hab
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hF_cont hF_deriv
    ((h_int1.const_mul c).add h_int2)
  rw [intervalIntegral.integral_add (h_int1.const_mul c) h_int2,
    intervalIntegral.integral_const_mul] at hftc
  have hsol : c * (∫ u in a..b, ePhase (ξ₀ * u) * f u) =
      ePhase (ξ₀ * b) * f b - ePhase (ξ₀ * a) * f a - ∫ u in a..b, ePhase (ξ₀ * u) * f' u :=
    eq_sub_of_add_eq hftc
  rw [← hsol, inv_mul_cancel_left₀ hc]

/-- Latitude derivative operator `D_lat H u v = ∂_u H(u, v) - 2 u · evenStep (H u) v`,
satisfying `d/du [H(u, √(1 - u²))] = (D_lat H)(u, √(1 - u²))` for every smooth `v`-even `H`. -/
private def D_lat (H : ℝ → ℝ → ℂ) (u v : ℝ) : ℂ :=
  deriv (fun x => H x v) u - ((2 * u : ℝ) : ℂ) * evenStep (H u) v

private lemma D_lat_even {H : ℝ → ℝ → ℂ} (heven : ∀ u v, H u (-v) = H u v) (u v : ℝ) :
    D_lat H u (-v) = D_lat H u v := by
  dsimp [D_lat]
  have h1 : (fun x => H x (-v)) = fun x => H x v := funext fun x => heven x v
  rw [h1, evenStep_even (heven u) v]

private lemma hasDerivAt_lat_sqrt {H : ℝ → ℝ → ℂ}
    (hH : ContDiff ℝ (∞ : WithTop ℕ∞) (fun p : ℝ × ℝ => H p.1 p.2))
    (heven : ∀ u v, H u (-v) = H u v)
    {u : ℝ} (hu : u ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (fun x => H x (Real.sqrt (1 - x ^ 2)))
      (D_lat H u (Real.sqrt (1 - u ^ 2))) u := by
  have h1u : 0 < 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
  let v₀ : ℝ := Real.sqrt (1 - u ^ 2)
  have hv₀_pos : 0 < v₀ := Real.sqrt_pos.2 h1u
  have hγ : HasDerivAt (fun x : ℝ => (x, Real.sqrt (1 - x ^ 2)))
      ((1 : ℝ), -(u / v₀)) u := by
    have hsub : HasDerivAt (fun x : ℝ => 1 - x ^ 2) (-(2 * u)) u := by
      have hsq : HasDerivAt (fun x : ℝ => x ^ 2) (2 * u) u := by
        simpa [pow_one] using hasDerivAt_pow 2 u
      have h := (hasDerivAt_const u (1 : ℝ)).sub hsq
      convert h using 1
      ring
    have h2 : HasDerivAt (fun x : ℝ => Real.sqrt (1 - x ^ 2)) (-(u / v₀)) u := by
      have hsq := (Real.hasDerivAt_sqrt h1u.ne').comp u hsub
      change HasDerivAt (fun x : ℝ => Real.sqrt (1 - x ^ 2)) _ u at hsq
      convert hsq using 1
      dsimp [v₀]
      field_simp [hv₀_pos.ne']
    exact (hasDerivAt_id u).prodMk h2
  have hH_fd := (hH.differentiable (by simp) (u, v₀)).hasFDerivAt
  have hcomp := hH_fd.comp_hasDerivAt u hγ
  have hlin_split : (fderiv ℝ (fun p : ℝ × ℝ => H p.1 p.2) (u, v₀)) ((1 : ℝ), -(u / v₀)) =
      deriv (fun x => H x v₀) u + (-(u / v₀)) • deriv (H u) v₀ := by
    have hdecomp : ((1 : ℝ), -(u / v₀)) = ((1 : ℝ), (0 : ℝ)) + (-(u / v₀)) • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    rw [hdecomp, map_add, map_smul]
    congr 1
    · have h1 : HasDerivAt (fun x : ℝ => (x, v₀)) ((1 : ℝ), (0 : ℝ)) u :=
        (hasDerivAt_id u).prodMk (hasDerivAt_const u v₀)
      exact (hH_fd.comp_hasDerivAt u h1).deriv.symm
    · congr 1
      have h2 : HasDerivAt (fun y : ℝ => (u, y)) ((0 : ℝ), (1 : ℝ)) v₀ :=
        (hasDerivAt_const v₀ u).prodMk (hasDerivAt_id v₀)
      exact (hH_fd.comp_hasDerivAt v₀ h2).deriv.symm
  have hHu_cd : ContDiff ℝ (∞ : WithTop ℕ∞) (H u) :=
    hH.comp (contDiff_const.prodMk contDiff_id)
  have heven_d := hasDerivAt_even_sqrt hHu_cd (heven u) h1u
  have hchain_d : HasDerivAt (fun τ : ℝ => H u (Real.sqrt τ))
      ((1 / (2 * v₀)) • deriv (H u) v₀) (1 - u ^ 2) := by
    have hsq : HasDerivAt Real.sqrt (1 / (2 * v₀)) (1 - u ^ 2) := by
      simpa [one_div, v₀] using Real.hasDerivAt_sqrt h1u.ne'
    exact (hHu_cd.differentiable (by simp) v₀).hasDerivAt.scomp (1 - u ^ 2) hsq
  have hev_eq : (1 / (2 * v₀)) • deriv (H u) v₀ = evenStep (H u) v₀ :=
    hchain_d.unique heven_d
  have hterm2 : (-(u / v₀)) • deriv (H u) v₀ = -(((2 * u : ℝ) : ℂ) * evenStep (H u) v₀) := by
    rw [← hev_eq, Complex.real_smul, Complex.real_smul]
    have hv₀_ne : (v₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hv₀_pos.ne'
    push_cast
    field_simp [hv₀_ne]
  have hderiv_eq : (fderiv ℝ (fun p : ℝ × ℝ => H p.1 p.2) (u, v₀)) ((1 : ℝ), -(u / v₀)) =
      D_lat H u v₀ := by
    rw [hlin_split, hterm2]
    dsimp [D_lat]; ring
  rw [hderiv_eq] at hcomp
  exact hcomp

/-- 4-fold iterated integration by parts on `[-1, 1]` using `D_lat^[0..4]`. -/
private lemma ibp_latitude_4 {H : ℝ → ℝ → ℂ} {ξ₀ : ℝ} (hξ₀ : ξ₀ ≠ 0)
    (hH0 : ContDiff ℝ (∞ : WithTop ℕ∞) (fun p : ℝ × ℝ => H p.1 p.2))
    (hH1 : ContDiff ℝ (∞ : WithTop ℕ∞) (fun p : ℝ × ℝ => D_lat H p.1 p.2))
    (hH2 : ContDiff ℝ (∞ : WithTop ℕ∞) (fun p : ℝ × ℝ => D_lat^[2] H p.1 p.2))
    (hH3 : ContDiff ℝ (∞ : WithTop ℕ∞) (fun p : ℝ × ℝ => D_lat^[3] H p.1 p.2))
    (hH4 : Continuous (fun p : ℝ × ℝ => D_lat^[4] H p.1 p.2))
    (heven : ∀ u v, H u (-v) = H u v) :
    let c : ℂ := 2 * (Real.pi : ℂ) * Complex.I * (ξ₀ : ℂ)
    (∫ u in (-1 : ℝ)..1, ePhase (ξ₀ * u) * H u (Real.sqrt (1 - u ^ 2))) =
      (∑ j ∈ Finset.range 4, (-1 : ℂ) ^ j * (c⁻¹) ^ (j + 1) *
        (ePhase ξ₀ * (D_lat^[j] H) 1 0 - ePhase (-ξ₀) * (D_lat^[j] H) (-1) 0)) +
      (c⁻¹) ^ 4 * ∫ u in (-1 : ℝ)..1, ePhase (ξ₀ * u) * (D_lat^[4] H) u (Real.sqrt (1 - u ^ 2)) := by
  intro c
  have hev1 : ∀ u v, D_lat H u (-v) = D_lat H u v := D_lat_even heven
  have hev2 : ∀ u v, D_lat^[2] H u (-v) = D_lat^[2] H u v := D_lat_even hev1
  have hev3 : ∀ u v, D_lat^[3] H u (-v) = D_lat^[3] H u v := D_lat_even hev2
  have hcont_path : Continuous (fun u : ℝ => (u, Real.sqrt (1 - u ^ 2))) :=
    continuous_id.prodMk (Real.continuous_sqrt.comp (continuous_const.sub (continuous_pow 2)))
  have h0 := ibp_ePhase_Ioo (by norm_num : (-1 : ℝ) ≤ 1) hξ₀
    (fun u => H u (Real.sqrt (1 - u ^ 2))) (fun u => D_lat H u (Real.sqrt (1 - u ^ 2)))
    (hH0.continuous.comp hcont_path).continuousOn
    (fun u hu => hasDerivAt_lat_sqrt hH0 heven hu)
    (hH1.continuous.comp hcont_path).continuousOn
  have h1 := ibp_ePhase_Ioo (by norm_num : (-1 : ℝ) ≤ 1) hξ₀
    (fun u => D_lat H u (Real.sqrt (1 - u ^ 2))) (fun u => D_lat^[2] H u (Real.sqrt (1 - u ^ 2)))
    (hH1.continuous.comp hcont_path).continuousOn
    (fun u hu => hasDerivAt_lat_sqrt hH1 hev1 hu)
    (hH2.continuous.comp hcont_path).continuousOn
  have h2 := ibp_ePhase_Ioo (by norm_num : (-1 : ℝ) ≤ 1) hξ₀
    (fun u => D_lat^[2] H u (Real.sqrt (1 - u ^ 2))) (fun u => D_lat^[3] H u (Real.sqrt (1 - u ^ 2)))
    (hH2.continuous.comp hcont_path).continuousOn
    (fun u hu => hasDerivAt_lat_sqrt hH2 hev2 hu)
    (hH3.continuous.comp hcont_path).continuousOn
  have h3 := ibp_ePhase_Ioo (by norm_num : (-1 : ℝ) ≤ 1) hξ₀
    (fun u => D_lat^[3] H u (Real.sqrt (1 - u ^ 2))) (fun u => D_lat^[4] H u (Real.sqrt (1 - u ^ 2)))
    (hH3.continuous.comp hcont_path).continuousOn
    (fun u hu => hasDerivAt_lat_sqrt hH3 hev3 hu)
    (hH4.comp hcont_path).continuousOn
  have hsq1 : Real.sqrt (1 - (1 : ℝ) ^ 2) = 0 := by norm_num
  have hsqm1 : Real.sqrt (1 - (-1 : ℝ) ^ 2) = 0 := by norm_num
  simp only [mul_one, mul_neg_one, hsq1, hsqm1] at h0 h1 h2 h3
  rw [h0, h1, h2, h3]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Function.iterate_zero, id_eq, Function.iterate_one]
  dsimp [c]
  ring

/-! ### 6. Smooth Spherical Partition of Unity `∑ λ_θ² = 1` on `𝕊²` (Section 6.2) -/

/-- Smooth real spherical partition of unity `{λ_θ}_{θ ∈ Θ}` associated with any maximal
`(1 / A)`-separated net `Θ ⊂ 𝕊²` (`A ≥ 2`): globally `C^∞` on `Space 3`, `∑_{θ ∈ Θ} (λ_θ ω)² = 1`
on `𝕊²`, `0 ≤ λ_θ x ≤ 1`, and `λ_θ x = 0` for `‖x - θ‖ ≥ 2 / A` (Section 6.2). -/
private lemma exists_sphere_partition_of_unity (A : ℝ) (hA : 2 ≤ A)
    (Θ : Finset (Space 3)) (hΘ : IsMaximalSeparated (1 / A) Θ) :
    ∃ lam_fn : Space 3 → Space 3 → ℝ,
      (∀ θ ∈ Θ, ContDiff ℝ (∞ : WithTop ℕ∞) (lam_fn θ)) ∧
      (∀ θ ∈ Θ, ∀ x : Space 3, 0 ≤ lam_fn θ x ∧ lam_fn θ x ≤ 1) ∧
      (∀ ω_sph ∈ unitSphere 3, ∑ θ ∈ Θ, (lam_fn θ ω_sph) ^ 2 = 1) ∧
      (∀ θ ∈ Θ, ∀ x : Space 3, 2 / A ≤ ‖x - θ‖ → lam_fn θ x = 0) := by
  have hA_pos : 0 < A := by linarith
  let bumpCap : ContDiffBump (0 : ℝ) := ⟨1, 4, by norm_num, by norm_num⟩
  let bumpZero : ContDiffBump (0 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  let φ_cap : Space 3 → Space 3 → ℝ := fun θ x => bumpCap (A ^ 2 * ‖x - θ‖ ^ 2)
  have hφ_cd : ∀ θ : Space 3, ContDiff ℝ (∞ : WithTop ℕ∞) (φ_cap θ) := fun θ =>
    bumpCap.contDiff.comp (contDiff_const.mul ((contDiff_id.sub contDiff_const).norm_sq ℝ))
  have hφ_nn : ∀ θ x, 0 ≤ φ_cap θ x := fun θ x => bumpCap.nonneg
  let S : Space 3 → ℝ := fun x => ∑ θ ∈ Θ, (φ_cap θ x) ^ 2
  have hS_cd : ContDiff ℝ (∞ : WithTop ℕ∞) S :=
    ContDiff.sum fun θ _ => (hφ_cd θ).pow 2
  have hS_nn : ∀ x, 0 ≤ S x := fun x => Finset.sum_nonneg fun θ _ => sq_nonneg _
  let S_glob : Space 3 → ℝ := fun x => S x + bumpZero (S x)
  have hSglob_cd : ContDiff ℝ (∞ : WithTop ℕ∞) S_glob :=
    hS_cd.add (bumpZero.contDiff.comp hS_cd)
  have hSglob_pos : ∀ x : Space 3, 0 < S_glob x := by
    intro x
    dsimp [S_glob]
    by_cases hle : S x ≤ 1 / 4
    · have hb1 : bumpZero (S x) = 1 := bumpZero.one_of_mem_closedBall (by
        rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg (hS_nn x)]
        exact hle)
      linarith [hS_nn x]
    · linarith [bumpZero.nonneg (x := S x)]
  have hS_ge1_sph : ∀ ω_sph ∈ unitSphere 3, 1 ≤ S ω_sph := by
    intro ω_sph hω
    obtain ⟨θ₀, hθ₀_mem, hdist⟩ := hΘ.2.2 ω_sph hω
    have hsq_lt : A ^ 2 * ‖ω_sph - θ₀‖ ^ 2 ≤ 1 := by
      have h1 : A * ‖ω_sph - θ₀‖ < 1 := by
        have := (lt_div_iff₀' hA_pos).1 hdist
        linarith
      have hnn : 0 ≤ A * ‖ω_sph - θ₀‖ := mul_nonneg hA_pos.le (norm_nonneg _)
      calc A ^ 2 * ‖ω_sph - θ₀‖ ^ 2 = (A * ‖ω_sph - θ₀‖) ^ 2 := by ring
        _ ≤ 1 ^ 2 := by nlinarith
        _ = 1 := one_pow 2
    have hφ1 : φ_cap θ₀ ω_sph = 1 := bumpCap.one_of_mem_closedBall (by
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
      exact hsq_lt)
    have hsingle : (φ_cap θ₀ ω_sph) ^ 2 ≤ S ω_sph :=
      Finset.single_le_sum (fun θ _ => sq_nonneg (φ_cap θ ω_sph)) hθ₀_mem
    rw [hφ1, one_pow] at hsingle
    exact hsingle
  have hSglob_eq_S : ∀ ω_sph ∈ unitSphere 3, S_glob ω_sph = S ω_sph := by
    intro ω_sph hω
    dsimp [S_glob]
    have hge := hS_ge1_sph ω_sph hω
    have hb0 : bumpZero (S ω_sph) = 0 := bumpZero.zero_of_le_dist (by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by linarith)]
      dsimp [bumpZero]; linarith)
    linarith
  let lam_fn : Space 3 → Space 3 → ℝ := fun θ x => φ_cap θ x / Real.sqrt (S_glob x)
  refine ⟨lam_fn, ?_, ?_, ?_, ?_⟩
  · intro θ _
    refine (hφ_cd θ).div ?_ (fun x => (Real.sqrt_pos.2 (hSglob_pos x)).ne')
    rw [contDiff_iff_contDiffAt]
    intro x
    exact (Real.contDiffAt_sqrt (hSglob_pos x).ne').comp x hSglob_cd.contDiffAt
  · intro θ hθ x
    have hrt_pos : 0 < Real.sqrt (S_glob x) := Real.sqrt_pos.2 (hSglob_pos x)
    refine ⟨div_nonneg (hφ_nn θ x) hrt_pos.le, ?_⟩
    rw [div_le_one hrt_pos]
    have hle_S : (φ_cap θ x) ^ 2 ≤ S_glob x := by
      have h1 : (φ_cap θ x) ^ 2 ≤ S x :=
        Finset.single_le_sum (fun θ' _ => sq_nonneg (φ_cap θ' x)) hθ
      have h2 : S x ≤ S_glob x := by
        dsimp [S_glob]; linarith [bumpZero.nonneg (x := S x)]
      exact h1.trans h2
    have hsq : (φ_cap θ x) ^ 2 ≤ (Real.sqrt (S_glob x)) ^ 2 := by
      rwa [Real.sq_sqrt (hSglob_pos x).le]
    nlinarith [hφ_nn θ x]
  · intro ω_sph hω
    have hS_pos : 0 < S ω_sph := lt_of_lt_of_le zero_lt_one (hS_ge1_sph ω_sph hω)
    have hterm : ∀ θ ∈ Θ, (lam_fn θ ω_sph) ^ 2 = (φ_cap θ ω_sph) ^ 2 / S ω_sph := by
      intro θ _
      dsimp [lam_fn]
      rw [div_pow, hSglob_eq_S ω_sph hω, Real.sq_sqrt hS_pos.le]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_div]
    exact div_self hS_pos.ne'
  · intro θ _ x hdist
    have hge4 : 4 ≤ A ^ 2 * ‖x - θ‖ ^ 2 := by
      have h1 : 2 ≤ A * ‖x - θ‖ := by
        have := (div_le_iff₀' hA_pos).1 hdist
        linarith
      calc (4 : ℝ) = 2 ^ 2 := by norm_num
        _ ≤ (A * ‖x - θ‖) ^ 2 := by nlinarith
        _ = A ^ 2 * ‖x - θ‖ ^ 2 := by ring
    have h0 : φ_cap θ x = 0 := bumpCap.zero_of_le_dist (by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
      dsimp [bumpCap]; linarith)
    simp [lam_fn, h0]


/-! ### 5D. Smooth Amplitude Bounds, Core Section 6.1–6.3 Interfaces, and Complete Section 6.4 Assembly -/

/-- Uniform-derivative-constant version of `LocalIterRegimeI3DProp` (`C_deriv : ℕ → ℝ` hoisted
outside `∀ V E ... ∀ v Pset a`), matching the uniform bound `iterDerivConst C_cap k j` proved in
`LocalIteration.lean`. -/
private def LocalIterRegimeI3DUniform : Prop :=
  ∀ (φ : SchwartzMap ℝ ℂ),
    HasCompactSupport (fun ρ : ℝ => ∫ t : ℝ, φ t * ePhase (-(t * ρ))) →
    (0 : ℝ) ∉ tsupport (fun ρ : ℝ => ∫ t : ℝ, φ t * ePhase (-(t * ρ))) →
    ∀ (k B : ℕ) (ε : ℝ), 1 ≤ k → 10 ≤ B → 0 < ε → ε < 1 / 4 →
      ∃ (C_iter C_k : ℝ) (C_deriv : ℕ → ℝ),
        0 < C_iter ∧ 0 < C_k ∧ (∀ j : ℕ, 0 < C_deriv j) ∧
        ∀ (V E : ℝ), 2 ≤ V → 1 ≤ E → E ≤ V ^ (4 : ℕ) →
          ∃ (D_sc X_sc Z_sc : Fin (k + 1) → ℝ),
            Z_sc 0 = 1 ∧
            (∀ i : Fin k,
              D_sc i.succ = (V * Z_sc i.castSucc) ^ B ∧
              X_sc i.succ = D_sc i.succ ^ 2 ∧
              Z_sc i.succ = V ^ 2 * D_sc i.succ ^ 2) ∧
            ∀ (v : Param 3) (Pset : Finset (Param 3)) (a : Param 3 → ℂ),
              IsParamSeparated 1 Pset →
              (∀ P ∈ Pset, ‖a P‖ ≤ 1) →
              ∃ (b : Fin (k + 1) → Param 3 → Space 3 → ℂ),
                (∀ P u, b 0 P u = 1) ∧
                (∀ i : Fin (k + 1), ∀ P : Param 3, ContDiff ℝ (∞ : WithTop ℕ∞) (b i P)) ∧
                (∀ i : Fin (k + 1), ∀ P u, ‖b i P u‖ ≤ 1) ∧
                (∀ j : ℕ, ∀ i : Fin (k + 1), ∀ P : Param 3, ∀ u : Space 3,
                  u ∈ unitSphere 3 → ‖iteratedFDeriv ℝ j (b i P) u‖ ≤ C_deriv j * D_sc i ^ j) ∧
                (∑' idx : (Fin 3 → ℤ) × ℤ,
                  eLpNorm
                    (flattenedWaveSum (Pset.filter (fun P => P ∈ paramCube (Z_sc (Fin.last k)) v idx))
                      a (fun t => φ t) (b (Fin.last k)))
                    1 ((volume : Measure (Space 3)).toSphere.prod volume) ≤
                  ENNReal.ofReal (C_iter * V ^ ε * lLog V ^ C_k * mStar 3 E k * (Pset.card : ℝ))) ∧
                (∀ i : Fin k,
                  ∑' idx : (Fin 3 → ℤ) × ℤ,
                    (eLpNorm
                      (flattenedWaveSum (Pset.filter (fun P => P ∈ paramCube (X_sc i.succ) v idx))
                        a (fun t => φ t) (fun P u => b i.castSucc P u - b i.succ P u))
                      2 ((volume : Measure (Space 3)).toSphere.prod volume)) ^ (2 : ℕ) ≤
                    ENNReal.ofReal (C_iter * V ^ ε * lLog V ^ C_k * E * (Pset.card : ℝ)))

/-- Scaled `C^J` amplitude smoothness bound `B_J(A, h) ≤ C` on `ℝ × 𝕊²` (Section 6.1). -/
private def HasAmpBound (J : ℕ) (A C : ℝ) (h : ℝ → Space 3 → ℂ) : Prop :=
  (∀ a b : ℕ, a + b ≤ J → ∀ ρ : ℝ, ∀ u : Space 3, u ∈ unitSphere 3 →
    ‖iteratedDeriv a (fun r => iteratedFDeriv ℝ b (h r) u) ρ‖ ≤ C * A ^ b) ∧
  (∀ ρ : ℝ, ContDiff ℝ (∞ : WithTop ℕ∞) (h ρ)) ∧
  (∀ u : Space 3, ContDiff ℝ (∞ : WithTop ℕ∞) (fun ρ => h ρ u)) ∧
  ContDiff ℝ (∞ : WithTop ℕ∞) (fun p : ℝ × Space 3 => h p.1 p.2)

/-- Uniform rescaling constant `C_amp > 0` for product amplitudes
`(ρ, u) ↦ a_P χ(ρ) (b_{i-1}(P, u) - b_i(P, u))`. -/
private lemma exists_amp_rescale (J : ℕ) (χ : ℝ → ℂ)
    (hχ_smooth : ContDiff ℝ (∞ : WithTop ℕ∞) χ)
    (hχ_supp : HasCompactSupport χ)
    (C_d : ℕ → ℝ) (hC_d : ∀ j : ℕ, 0 < C_d j) :
    ∃ C_amp : ℝ, 1 ≤ C_amp ∧
      ∀ (A : ℝ) (c : ℂ) (β₁ β₂ : Space 3 → ℂ),
        1 ≤ A → ‖c‖ ≤ 1 →
        ContDiff ℝ (∞ : WithTop ℕ∞) β₁ →
        ContDiff ℝ (∞ : WithTop ℕ∞) β₂ →
        (∀ j ≤ J, ∀ u ∈ unitSphere 3,
          ‖iteratedFDeriv ℝ j β₁ u‖ ≤ C_d j * A ^ j ∧
          ‖iteratedFDeriv ℝ j β₂ u‖ ≤ C_d j * A ^ j) →
        HasAmpBound J A 1 (fun ρ u => ((C_amp⁻¹ : ℝ) : ℂ) * (c * χ ρ * (β₁ u - β₂ u))) := by
  have hχ_supp_iter : ∀ a : ℕ, HasCompactSupport (iteratedDeriv a χ) := by
    intro a
    induction a with
    | zero => simpa [iteratedDeriv_zero] using hχ_supp
    | succ n ih =>
      rw [iteratedDeriv_succ]
      exact ih.deriv
  have hχ_bdd : ∀ a : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ ρ : ℝ, ‖iteratedDeriv a χ ρ‖ ≤ M := by
    intro a
    have hcont : Continuous (iteratedDeriv a χ) :=
      hχ_smooth.continuous_iteratedDeriv a (by simp)
    obtain ⟨M, hM⟩ := (hχ_supp_iter a).exists_bound_of_continuous hcont
    exact ⟨max M 0, le_max_right _ _, fun ρ => le_trans (hM ρ) (le_max_left _ _)⟩
  let M_χ : ℕ → ℝ := fun a => Classical.choose (hχ_bdd a)
  have hM_χ : ∀ a : ℕ, 0 ≤ M_χ a ∧ ∀ ρ : ℝ, ‖iteratedDeriv a χ ρ‖ ≤ M_χ a :=
    fun a => Classical.choose_spec (hχ_bdd a)
  let S_range : Finset ℕ := Finset.range (J + 1)
  have hne : S_range.Nonempty := ⟨0, Finset.mem_range.2 (Nat.succ_pos J)⟩
  let C_χ : ℝ := S_range.sup' hne M_χ
  let C_b : ℝ := S_range.sup' hne C_d
  have hC_χ_nn : 0 ≤ C_χ := le_trans (hM_χ 0).1 (Finset.le_sup' M_χ (Finset.mem_range.2 (Nat.succ_pos J)))
  have hC_b_pos : 0 < C_b := lt_of_lt_of_le (hC_d 0) (Finset.le_sup' C_d (Finset.mem_range.2 (Nat.succ_pos J)))
  let C_amp : ℝ := 2 * C_χ * C_b + 1
  have hC_amp_ge1 : 1 ≤ C_amp := by dsimp [C_amp]; nlinarith
  have hC_amp_pos : 0 < C_amp := by linarith
  refine ⟨C_amp, hC_amp_ge1, ?_⟩
  intro A c β₁ β₂ hA hc hβ₁ hβ₂ hderiv
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b hab ρ u hu
    have ha_mem : a ∈ S_range := Finset.mem_range.2 (by omega)
    have hb_mem : b ∈ S_range := Finset.mem_range.2 (by omega)
    have hβ_sub : ContDiff ℝ (∞ : WithTop ℕ∞) (fun x => β₁ x - β₂ x) := hβ₁.sub hβ₂
    have hfn_eq : (fun r : ℝ =>
        iteratedFDeriv ℝ b (fun x => ((C_amp⁻¹ : ℝ) : ℂ) * (c * χ r * (β₁ x - β₂ x))) u) =
        fun r : ℝ => (((C_amp⁻¹ : ℝ) : ℂ) * c * χ r) • iteratedFDeriv ℝ b (fun x => β₁ x - β₂ x) u := by
      ext r
      have hconst : (fun x : Space 3 => ((C_amp⁻¹ : ℝ) : ℂ) * (c * χ r * (β₁ x - β₂ x))) =
          (((C_amp⁻¹ : ℝ) : ℂ) * c * χ r) • (fun x => β₁ x - β₂ x) := by
        ext x; simp only [Pi.smul_apply, smul_eq_mul]; ring
      rw [hconst, iteratedFDeriv_const_smul_apply (hβ_sub.contDiffAt.of_le (by simp))]
    rw [hfn_eq]
    have hsmul_lin : ∀ (n : ℕ) (s : ℝ → ℂ)
        (v : ContinuousMultilinearMap ℝ (fun _ : Fin b => Space 3) ℂ),
        ContDiff ℝ (∞ : WithTop ℕ∞) s →
        ∀ t : ℝ, iteratedDeriv n (fun r => s r • v) t = (iteratedDeriv n s t) • v := by
      intro n
      induction n with
      | zero => intro s v _ t; simp [iteratedDeriv_zero]
      | succ m ih =>
        intro s v hs t
        rw [iteratedDeriv_succ, iteratedDeriv_succ]
        have hfn_m : iteratedDeriv m (fun r => s r • v) = fun r => (iteratedDeriv m s r) • v :=
          funext (ih s v hs)
        rw [hfn_m]
        have hdiff : DifferentiableAt ℝ (iteratedDeriv m s) t :=
          hs.differentiable_iteratedDeriv m (by simp) t
        exact (hdiff.hasDerivAt.smul_const v).deriv
    have hderiv_smul : iteratedDeriv a
        (fun r : ℝ => (((C_amp⁻¹ : ℝ) : ℂ) * c * χ r) • iteratedFDeriv ℝ b (fun x => β₁ x - β₂ x) u) ρ =
        (((C_amp⁻¹ : ℝ) : ℂ) * c * iteratedDeriv a χ ρ) • iteratedFDeriv ℝ b (fun x => β₁ x - β₂ x) u := by
      rw [hsmul_lin a (fun r => (((C_amp⁻¹ : ℝ) : ℂ) * c) * χ r) _ (contDiff_const.mul hχ_smooth) ρ]
      have hmul_c : (fun r : ℝ => (((C_amp⁻¹ : ℝ) : ℂ) * c) * χ r) =
          ((((C_amp⁻¹ : ℝ) : ℂ) * c) • χ) := by
        ext r; simp [Pi.smul_apply, smul_eq_mul]
      rw [hmul_c, iteratedDeriv_const_smul_field]
      simp [smul_eq_mul, mul_assoc]
    rw [hderiv_smul, norm_smul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (inv_pos.2 hC_amp_pos)]
    have hsub_deriv : ‖iteratedFDeriv ℝ b (fun x => β₁ x - β₂ x) u‖ ≤ 2 * C_d b * A ^ b := by
      have hsub_eq : (fun x => β₁ x - β₂ x) = β₁ - β₂ := rfl
      rw [hsub_eq, iteratedFDeriv_sub_apply (hβ₁.contDiffAt.of_le (by simp))
        (hβ₂.contDiffAt.of_le (by simp))]
      have h12 := hderiv b (by omega) u hu
      calc
        ‖iteratedFDeriv ℝ b β₁ u - iteratedFDeriv ℝ b β₂ u‖
          ≤ ‖iteratedFDeriv ℝ b β₁ u‖ + ‖iteratedFDeriv ℝ b β₂ u‖ := norm_sub_le _ _
        _ ≤ C_d b * A ^ b + C_d b * A ^ b := add_le_add h12.1 h12.2
        _ = 2 * C_d b * A ^ b := by ring
    have hχa : ‖iteratedDeriv a χ ρ‖ ≤ C_χ :=
      le_trans ((hM_χ a).2 ρ) (Finset.le_sup' M_χ ha_mem)
    have hCb : C_d b ≤ C_b := Finset.le_sup' C_d hb_mem
    have hAb_nn : 0 ≤ A ^ b := pow_nonneg (by linarith) b
    have hprod_le : C_amp⁻¹ * ‖c‖ * ‖iteratedDeriv a χ ρ‖ * (2 * C_d b * A ^ b) ≤ 1 * A ^ b := by
      have hstep1 : ‖c‖ * ‖iteratedDeriv a χ ρ‖ ≤ C_χ := by
        calc ‖c‖ * ‖iteratedDeriv a χ ρ‖ ≤ 1 * C_χ := mul_le_mul hc hχa (norm_nonneg _) zero_le_one
          _ = C_χ := one_mul C_χ
      have hstep2 : 2 * C_d b ≤ 2 * C_b := by linarith
      have hstep3 : C_χ * (2 * C_b) ≤ C_amp := by dsimp [C_amp]; linarith
      calc
        C_amp⁻¹ * ‖c‖ * ‖iteratedDeriv a χ ρ‖ * (2 * C_d b * A ^ b)
          = C_amp⁻¹ * ((‖c‖ * ‖iteratedDeriv a χ ρ‖) * (2 * C_d b)) * A ^ b := by ring
        _ ≤ C_amp⁻¹ * (C_χ * (2 * C_b)) * A ^ b := by
            refine mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left
                (mul_le_mul hstep1 hstep2 (by linarith [hC_d b]) hC_χ_nn)
                (inv_nonneg.2 hC_amp_pos.le)) hAb_nn
        _ ≤ C_amp⁻¹ * C_amp * A ^ b := by
            refine mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hstep3 (inv_nonneg.2 hC_amp_pos.le)) hAb_nn
        _ = 1 * A ^ b := by rw [inv_mul_cancel₀ hC_amp_pos.ne']
    exact (mul_le_mul_of_nonneg_left hsub_deriv (by positivity)).trans hprod_le
  · intro ρ
    exact contDiff_const.mul (contDiff_const.mul (hβ₁.sub hβ₂))
  · intro u
    exact contDiff_const.mul ((contDiff_const.mul hχ_smooth).mul contDiff_const)
  · exact contDiff_const.mul
      ((contDiff_const.mul (hχ_smooth.comp contDiff_fst)).mul ((hβ₁.sub hβ₂).comp contDiff_snd))

private lemma integrable_polarToFreq_density
    (χ : ℝ → ℂ) (hχ_smooth : ContDiff ℝ (∞ : WithTop ℕ∞) χ)
    (hχ_supp : HasCompactSupport χ) (hχ_pos : tsupport χ ⊆ Ioi (0 : ℝ))
    (P : Param 3) (c : ℂ) (β : Space 3 → ℂ) (hβ : Continuous β) :
    Integrable (polarToFreq (polarDensity P (fun ρ u => c * χ ρ * β u))) volume := by
  obtain ⟨c₀, C₀, hc₀, hc₀C₀, hχ_zero⟩ := exists_support_Icc_of_tsupport_Ioi χ hχ_supp hχ_pos
  let F : Space 3 → ℂ := polarToFreq (polarDensity P (fun ρ u => c * χ ρ * β u))
  have hF_cont : Continuous F := by
    refine continuous_iff_continuousAt.2 fun ξ => ?_
    by_cases hξ : ‖ξ‖ < c₀
    · have hopen : IsOpen {η : Space 3 | ‖η‖ < c₀} := isOpen_lt continuous_norm continuous_const
      have hEq : F =ᶠ[nhds ξ] (fun _ => (0 : ℂ)) := by
        filter_upwards [hopen.mem_nhds hξ] with η hη
        by_cases h0 : ‖η‖ = 0
        · simp only [F, polarToFreq, h0, ↓reduceDIte]
        · have hnot : ‖η‖ ∉ Icc c₀ C₀ := fun h => not_lt_of_ge h.1 hη
          simp only [F, polarToFreq, h0, ↓reduceDIte, polarDensity, hχ_zero ‖η‖ hnot,
            mul_zero, zero_mul]
      exact continuousAt_const.congr hEq.symm
    · have hpos : 0 < ‖ξ‖ := lt_of_lt_of_le hc₀ (not_lt.1 hξ)
      have hopen : IsOpen {η : Space 3 | 0 < ‖η‖} := isOpen_lt continuous_const continuous_norm
      have hEq : F =ᶠ[nhds ξ] fun η =>
          ((‖η‖ : ℂ)⁻¹) * (((P.2 : ℝ) : ℂ) *
            ePhase (-(‖η‖ * P.2 + inner ℝ P.1 η)) * (c * χ ‖η‖ * β (‖η‖⁻¹ • η))) := by
        filter_upwards [hopen.mem_nhds hpos] with η hη
        simp only [F, polarToFreq, hη.ne', ↓reduceDIte, polarDensity, piProj, real_inner_smul_right]
        have hmul : ‖η‖ * (P.2 + ‖η‖⁻¹ * inner ℝ P.1 η) = ‖η‖ * P.2 + inner ℝ P.1 η := by
          rw [mul_add, ← mul_assoc, mul_inv_cancel₀ hη.ne', one_mul]
        rw [hmul]
      have hinv_cont : ContinuousAt (fun η : Space 3 => ‖η‖⁻¹) ξ :=
        continuous_norm.continuousAt.inv₀ hpos.ne'
      have hunit_cont : ContinuousAt (fun η : Space 3 => ‖η‖⁻¹ • η) ξ :=
        hinv_cont.smul continuousAt_id
      have hc1 : ContinuousAt (fun η : Space 3 => ((‖η‖ : ℂ)⁻¹)) ξ :=
        (Complex.continuous_ofReal.continuousAt.comp continuous_norm.continuousAt).inv₀
          (Complex.ofReal_ne_zero.2 hpos.ne')
      have hc2 : ContinuousAt (fun η : Space 3 => ePhase (-(‖η‖ * P.2 + inner ℝ P.1 η))) ξ :=
        (continuous_ePhase.comp (((continuous_norm.mul continuous_const).add
          (continuous_const.inner continuous_id)).neg)).continuousAt
      have hc3 : ContinuousAt (fun η : Space 3 => χ ‖η‖) ξ :=
        (hχ_smooth.continuous.comp continuous_norm).continuousAt
      have hc4 : ContinuousAt (fun η : Space 3 => β (‖η‖⁻¹ • η)) ξ :=
        hβ.continuousAt.comp hunit_cont
      exact (hc1.mul ((continuousAt_const.mul hc2).mul ((continuousAt_const.mul hc3).mul hc4))).congr hEq.symm
  have hF_supp : HasCompactSupport F := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Space 3) C₀) ?_
    intro ξ hξ
    simp only [Function.mem_support, ne_eq] at hξ
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra hgt
    push Not at hgt
    have h0 : ‖ξ‖ ≠ 0 := (lt_trans (lt_trans hc₀ hc₀C₀) hgt).ne'
    have hnot : ‖ξ‖ ∉ Icc c₀ C₀ := fun h => not_lt_of_ge h.2 hgt
    exact hξ (by simp only [F, polarToFreq, h0, ↓reduceDIte, polarDensity, hχ_zero ‖ξ‖ hnot,
      mul_zero, zero_mul])
  exact hF_cont.integrable_of_hasCompactSupport hF_supp

/-! ### NEW PROOF CODE FOR `eq_6_2_cube_L1_bound` -/

/-! #### A1. Orthonormal Frame Completion in `ℝ³` -/

/-- Any unit vector `ν ∈ 𝕊²` extends to an orthonormal basis `(e₁, e₂, ν)` of `Space 3`. -/
private lemma exists_orthonormal_frame_3d (ν : Space 3) (hν : ‖ν‖ = 1) :
    ∃ e₁ e₂ : Space 3,
      ‖e₁‖ = 1 ∧ ‖e₂‖ = 1 ∧
      inner ℝ e₁ e₂ = 0 ∧ inner ℝ e₁ ν = 0 ∧ inner ℝ e₂ ν = 0 ∧
      ∀ v : Space 3, v = (inner ℝ v e₁) • e₁ + (inner ℝ v e₂) • e₂ + (inner ℝ v ν) • ν := by
  have hν_sq : ν 0 ^ 2 + ν 1 ^ 2 + ν 2 ^ 2 = 1 := by
    have h := congr_arg (fun t : ℝ => t ^ 2) hν
    rw [one_pow, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h
    simpa [Real.norm_eq_abs, sq_abs] using h
  have he₁_ex : ∃ e₁ : Space 3, ‖e₁‖ = 1 ∧ inner ℝ e₁ ν = 0 := by
    by_cases h01 : (1 / 2 : ℝ) ≤ ν 0 ^ 2 + ν 1 ^ 2
    · let u : Space 3 := (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![ν 1, -ν 0, 0]
      have hu_sq : ‖u‖ ^ 2 = ν 0 ^ 2 + ν 1 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
        simp [u, Real.norm_eq_abs, sq_abs]; ring
      have hu_pos : 0 < ‖u‖ := by nlinarith [norm_nonneg u]
      refine ⟨‖u‖⁻¹ • u, ?_, ?_⟩
      · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hu_pos), inv_mul_cancel₀ hu_pos.ne']
      · rw [real_inner_smul_left]
        have huν : inner ℝ u ν = 0 := by
          rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
          simp [u]; ring
        rw [huν, mul_zero]
    · push Not at h01
      have h12 : (1 / 2 : ℝ) ≤ ν 1 ^ 2 + ν 2 ^ 2 := by nlinarith [sq_nonneg (ν 1)]
      let u : Space 3 := (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![0, ν 2, -ν 1]
      have hu_sq : ‖u‖ ^ 2 = ν 1 ^ 2 + ν 2 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
        simp [u, Real.norm_eq_abs, sq_abs]; ring
      have hu_pos : 0 < ‖u‖ := by nlinarith [norm_nonneg u]
      refine ⟨‖u‖⁻¹ • u, ?_, ?_⟩
      · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hu_pos), inv_mul_cancel₀ hu_pos.ne']
      · rw [real_inner_smul_left]
        have huν : inner ℝ u ν = 0 := by
          rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
          simp [u]; ring
        rw [huν, mul_zero]
  obtain ⟨e₁, he₁, h1ν⟩ := he₁_ex
  have he₁_sq : e₁ 0 ^ 2 + e₁ 1 ^ 2 + e₁ 2 ^ 2 = 1 := by
    have h := congr_arg (fun t : ℝ => t ^ 2) he₁
    rw [one_pow, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h
    simpa [Real.norm_eq_abs, sq_abs] using h
  have h1ν_coord : ν 0 * e₁ 0 + ν 1 * e₁ 1 + ν 2 * e₁ 2 = 0 := by
    have h := h1ν
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three] at h
    simpa [mul_comm] using h
  let e₂ : Space 3 := (WithLp.equiv 2 (Fin 3 → ℝ)).symm
    ![ν 1 * e₁ 2 - ν 2 * e₁ 1, ν 2 * e₁ 0 - ν 0 * e₁ 2, ν 0 * e₁ 1 - ν 1 * e₁ 0]
  have he₂_sq : e₂ 0 ^ 2 + e₂ 1 ^ 2 + e₂ 2 ^ 2 = 1 := by
    have hlag : (ν 1 * e₁ 2 - ν 2 * e₁ 1) ^ 2 + (ν 2 * e₁ 0 - ν 0 * e₁ 2) ^ 2 +
        (ν 0 * e₁ 1 - ν 1 * e₁ 0) ^ 2 =
        (ν 0 ^ 2 + ν 1 ^ 2 + ν 2 ^ 2) * (e₁ 0 ^ 2 + e₁ 1 ^ 2 + e₁ 2 ^ 2) -
        (ν 0 * e₁ 0 + ν 1 * e₁ 1 + ν 2 * e₁ 2) ^ 2 := by ring
    change (ν 1 * e₁ 2 - ν 2 * e₁ 1) ^ 2 + (ν 2 * e₁ 0 - ν 0 * e₁ 2) ^ 2 +
        (ν 0 * e₁ 1 - ν 1 * e₁ 0) ^ 2 = 1
    rw [hlag, hν_sq, he₁_sq, h1ν_coord]; ring
  have he₂ : ‖e₂‖ = 1 := by
    have hsq : ‖e₂‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simpa [Real.norm_eq_abs, sq_abs] using he₂_sq
    nlinarith [norm_nonneg e₂]
  have h12 : inner ℝ e₁ e₂ = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
    simp [e₂]; ring
  have h2ν : inner ℝ e₂ ν = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
    simp [e₂]; ring
  refine ⟨e₁, e₂, he₁, he₂, h12, h1ν, h2ν, ?_⟩
  let M : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun i j => match j with | 0 => e₁ i | 1 => e₂ i | 2 => ν i
  have hMtM : M.transpose * M = 1 := by
    ext a b
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    have hinner : ∀ u w : Space 3, u 0 * w 0 + u 1 * w 1 + u 2 * w 2 = inner ℝ u w := by
      intro u w
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
      simp [mul_comm]
    fin_cases a <;> fin_cases b <;>
      simp only [M, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply, ↓reduceIte,
        Fin.isValue]
    · simpa [sq] using he₁_sq
    · rw [hinner]; exact h12
    · rw [hinner]; exact h1ν
    · rw [hinner, real_inner_comm]; exact h12
    · simpa [sq] using he₂_sq
    · rw [hinner]; exact h2ν
    · rw [hinner, real_inner_comm]; exact h1ν
    · rw [hinner, real_inner_comm]; exact h2ν
    · simpa [sq] using hν_sq
  have hMMt : M * M.transpose = 1 := mul_eq_one_comm.1 hMtM
  intro v
  ext i
  have hrow := congr_arg (fun A : Matrix (Fin 3) (Fin 3) ℝ => (A.mulVec fun k => v k) i) hMMt
  rw [Matrix.one_mulVec] at hrow
  have hmul : (M * M.transpose).mulVec (fun k => v k) i =
      (inner ℝ v e₁) * e₁ i + (inner ℝ v e₂) * e₂ i + (inner ℝ v ν) * ν i := by
    rw [← Matrix.mulVec_mulVec]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, M, Matrix.transpose_apply,
      Matrix.of_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    ring
  rw [hmul] at hrow
  simpa using hrow.symm

/-! #### A2. Fourier Inversion for `φ` and Schwartz Fourth-Power Decay -/

private lemma fourierInv_chi_eq_phi
    (χ : ℝ → ℂ) (hχ_smooth : ContDiff ℝ (∞ : WithTop ℕ∞) χ) (hχ_supp : HasCompactSupport χ)
    (φ : SchwartzMap ℝ ℂ) (hφ_ft : ∀ ρ : ℝ, (∫ t : ℝ, φ t * ePhase (-(t * ρ))) = χ ρ)
    (t : ℝ) :
    (∫ ρ : ℝ, χ ρ * ePhase (t * ρ)) = φ t := by
  let ψ_sch : SchwartzMap ℝ ℂ := hχ_supp.toSchwartzMap hχ_smooth
  have hF_eq : (𝓕 φ : SchwartzMap ℝ ℂ) = ψ_sch := by
    ext ρ
    change 𝓕 (φ : ℝ → ℂ) ρ = χ ρ
    rw [Real.fourier_real_eq_integral_exp_smul, ← hφ_ft ρ]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    unfold ePhase
    simp only [smul_eq_mul]
    rw [mul_comm _ (φ u)]
    refine congr_arg (fun z : ℂ => φ u * Complex.exp z) ?_
    push_cast; ring
  have hinv : (𝓕⁻ (𝓕 φ : SchwartzMap ℝ ℂ) : SchwartzMap ℝ ℂ) t = φ t :=
    congr_arg (fun g : SchwartzMap ℝ ℂ => g t) (FourierTransform.fourierInv_fourier_eq φ)
  rw [hF_eq] at hinv
  have hcoe : (𝓕⁻ ψ_sch : SchwartzMap ℝ ℂ) t = 𝓕⁻ (ψ_sch : ℝ → ℂ) t :=
    congr_fun (SchwartzMap.fourierInv_coe ψ_sch) t
  rw [← hinv, hcoe]
  simp only [Real.fourierInv_eq, Circle.smul_def, Real.fourierChar_apply, ePhase]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ρ => ?_)
  change χ ρ * Complex.exp (2 * ↑Real.pi * Complex.I * ↑(t * ρ)) =
    Complex.exp (↑(2 * Real.pi * inner ℝ ρ t) * Complex.I) • χ ρ
  rw [smul_eq_mul, mul_comm (χ ρ), RCLike.inner_apply, conj_trivial]
  congr 2; push_cast; ring

private lemma schwartz_decay_four (φ : SchwartzMap ℝ ℂ) :
    ∃ C_φ : ℝ, 0 < C_φ ∧ ∀ t : ℝ, ‖φ t‖ ≤ C_φ / (1 + |t|) ^ 4 := by
  let C0 : ℝ := SchwartzMap.seminorm ℝ 0 0 φ
  let C4 : ℝ := SchwartzMap.seminorm ℝ 4 0 φ
  have h0 : ∀ t : ℝ, ‖φ t‖ ≤ C0 := fun t => by
    simpa [norm_iteratedFDeriv_zero, pow_zero, one_mul] using SchwartzMap.le_seminorm ℝ 0 0 φ t
  have h4 : ∀ t : ℝ, |t| ^ 4 * ‖φ t‖ ≤ C4 := fun t => by
    simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using SchwartzMap.le_seminorm ℝ 4 0 φ t
  let C_φ : ℝ := 8 * (C0 + C4) + 1
  have hC0_nn : 0 ≤ C0 := (norm_nonneg (φ 0)).trans (h0 0)
  have hC4_nn : 0 ≤ C4 := by
    have := h4 0; simpa using this
  refine ⟨C_φ, by dsimp [C_φ]; linarith, fun t => ?_⟩
  have hpos : 0 < (1 + |t|) ^ 4 := by positivity
  rw [le_div_iff₀ hpos]
  have hpow : (1 + |t|) ^ 4 ≤ 8 * (1 + |t| ^ 4) := by
    have ha : 0 ≤ |t| := abs_nonneg t
    have h1 : 0 ≤ (1 - |t|) ^ 2 * (7 + 10 * |t| + 7 * |t| ^ 2) := by positivity
    nlinarith
  calc
    ‖φ t‖ * (1 + |t|) ^ 4 ≤ ‖φ t‖ * (8 * (1 + |t| ^ 4)) :=
      mul_le_mul_of_nonneg_left hpow (norm_nonneg _)
    _ = 8 * (‖φ t‖ + |t| ^ 4 * ‖φ t‖) := by ring
    _ ≤ 8 * (C0 + C4) := by linarith [h0 t, h4 t]
    _ ≤ C_φ := by dsimp [C_φ]; linarith

/-! #### A3. Polar Coordinate Representations of `polarInvFourier (polarDensity P ...)` -/

private lemma polarInvFourier_density_prod
    (χ : ℝ → ℂ) (hχ_smooth : ContDiff ℝ (∞ : WithTop ℕ∞) χ)
    (hχ_supp : HasCompactSupport χ) (hχ_pos : tsupport χ ⊆ Ioi (0 : ℝ))
    (P : Param 3) (c : ℂ) (β : Space 3 → ℂ) (hβ : Continuous β) (x : Space 3) :
    (Integrable (fun p : Metric.sphere (0 : Space 3) 1 × ℝ =>
        if p.2 ≤ 0 then 0 else ((p.2 : ℝ) : ℂ) * χ p.2 * ePhase (-(P.2 * p.2)) *
          ePhase (p.2 * inner ℝ (x - P.1) (p.1 : Space 3)) * β (p.1 : Space 3))
      ((volume : Measure (Space 3)).toSphere.prod volume)) ∧
    polarInvFourier (polarDensity P (fun ρ u => c * χ ρ * β u)) x =
      c * ((P.2 : ℝ) : ℂ) * ∫ p : Metric.sphere (0 : Space 3) 1 × ℝ,
        (if p.2 ≤ 0 then 0 else ((p.2 : ℝ) : ℂ) * χ p.2 * ePhase (-(P.2 * p.2)) *
          ePhase (p.2 * inner ℝ (x - P.1) (p.1 : Space 3)) * β (p.1 : Space 3))
        ∂((volume : Measure (Space 3)).toSphere.prod volume) := by
  obtain ⟨c₀, C₀, hc₀, hc₀C₀, hχ_zero⟩ := exists_support_Icc_of_tsupport_Ioi χ hχ_supp hχ_pos
  -- Direct integrability of the polar integrand on `𝕊² × ℝ` (supported on `𝕊² × [c₀, C₀]`)
  let F_pol : Metric.sphere (0 : Space 3) 1 × ℝ → ℂ := fun p =>
    if p.2 ≤ 0 then 0 else ((p.2 : ℝ) : ℂ) * χ p.2 * ePhase (-(P.2 * p.2)) *
      ePhase (p.2 * inner ℝ (x - P.1) (p.1 : Space 3)) * β (p.1 : Space 3)
  have hF_pol_eq : F_pol = fun p =>
      ((p.2 : ℝ) : ℂ) * χ p.2 * ePhase (-(P.2 * p.2)) *
        ePhase (p.2 * inner ℝ (x - P.1) (p.1 : Space 3)) * β (p.1 : Space 3) := by
    ext ⟨ω_sph, ρ⟩
    dsimp [F_pol]
    split_ifs with hρ
    · have hnot : ρ ∉ Icc c₀ C₀ := fun h => not_lt_of_ge hρ (lt_of_lt_of_le hc₀ h.1)
      simp [hχ_zero ρ hnot]
    · rfl
  have hF_pol_cont : Continuous F_pol := by
    rw [hF_pol_eq]
    refine (((((Complex.continuous_ofReal.comp continuous_snd).mul
      (hχ_smooth.continuous.comp continuous_snd)).mul
      (continuous_ePhase.comp ((continuous_const.mul continuous_snd).neg))).mul
      (continuous_ePhase.comp (continuous_snd.mul
        (continuous_const.inner (continuous_subtypeVal.comp continuous_fst))))).mul
      (hβ.comp (continuous_subtypeVal.comp continuous_fst)))
  have hF_pol_supp : HasCompactSupport F_pol := by
    refine HasCompactSupport.of_support_subset_isCompact
      ((isCompact_univ (X := Metric.sphere (0 : Space 3) 1)).prod (isCompact_Icc (a := c₀) (b := C₀))) ?_
    rintro ⟨ω_sph, ρ⟩ hmem
    simp only [Function.mem_support, ne_eq, hF_pol_eq] at hmem
    refine ⟨Set.mem_univ _, ?_⟩
    by_contra hnot
    exact hmem (by simp [hχ_zero ρ hnot])
  have hF_pol_int : Integrable F_pol ((volume : Measure (Space 3)).toSphere.prod volume) :=
    hF_pol_cont.integrable_of_hasCompactSupport hF_pol_supp
  refine ⟨hF_pol_int, ?_⟩
  -- Compute `polarInvFourier` by switching to polar coordinates `homeomorphUnitSphereProd`
  unfold polarInvFourier invFourierTransform
  have hcompl : ({(0 : Space 3)}ᶜ : Set (Space 3)) =ᵐ[volume] Set.univ := by
    rw [ae_eq_univ]; simp [measure_singleton]
  rw [← setIntegral_univ, setIntegral_congr_set hcompl.symm,
    ← integral_subtype_comap (measurableSet_singleton (0 : Space 3)).compl]
  let e := homeomorphUnitSphereProd (Space 3)
  have hmp : MeasurePreserving e
      ((volume : Measure (Space 3)).comap Subtype.val)
      ((volume : Measure (Space 3)).toSphere.prod (Measure.volumeIoiPow 2)) := by
    simpa [finrank_euclideanSpace_fin] using
      Measure.measurePreserving_homeomorphUnitSphereProd
        (E := Space 3) (μ := (volume : Measure (Space 3)))
  let G : Space 3 → ℂ := fun ξ =>
    polarToFreq (polarDensity P (fun ρ u => c * χ ρ * β u)) ξ * ePhase (inner ℝ x ξ)
  have hcomp := hmp.integral_comp e.measurableEmbedding (fun p => G (e.symm p).1)
  have hid : (∫ a : ({(0 : Space 3)}ᶜ : Set (Space 3)), G (e.symm (e a)).1
      ∂((volume : Measure (Space 3)).comap Subtype.val)) =
      ∫ a : ({(0 : Space 3)}ᶜ : Set (Space 3)), G a.1
        ∂((volume : Measure (Space 3)).comap Subtype.val) := by
    congr 1; ext a; rw [e.symm_apply_apply]
  rw [← hid, hcomp]
  have hG_int_p : Integrable (fun p : Metric.sphere (0 : Space 3) 1 × Ioi (0 : ℝ) => G (e.symm p).1)
      ((volume : Measure (Space 3)).toSphere.prod (Measure.volumeIoiPow 2)) := by
    have hG_int : Integrable G volume := by
      have h1 := integrable_polarToFreq_density χ hχ_smooth hχ_supp hχ_pos P c β hβ
      refine Integrable.mono' h1.norm ?_ (Filter.Eventually.of_forall fun ξ => ?_)
      · exact h1.aestronglyMeasurable.mul
          (continuous_ePhase.comp (continuous_const.inner continuous_id)).aestronglyMeasurable
      · rw [norm_mul, ePhase_norm, mul_one]
    have hG_sub : Integrable (fun a : ({(0 : Space 3)}ᶜ : Set (Space 3)) => G a.1)
        ((volume : Measure (Space 3)).comap Subtype.val) := by
      have hmp_sub := measurePreserving_subtypeVal (μa := (volume : Measure (Space 3)))
        (measurableSet_singleton (0 : Space 3)).compl
      exact (hmp_sub.integrable_comp_emb
        (MeasurableEmbedding.subtypeVal (measurableSet_singleton (0 : Space 3)).compl)).2
        hG_int.integrableOn
    rw [← hmp.integrable_comp_emb e.measurableEmbedding]
    convert hG_sub using 1
    ext a; simp [e.symm_apply_apply]
  rw [integral_prod _ hG_int_p, integral_prod _ hF_pol_int, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω_sph => ?_)
  dsimp only
  rw [Measure.volumeIoiPow, integral_withDensity_eq_integral_toReal_smul
    (by fun_prop : Measurable (fun r : Ioi (0 : ℝ) => ENNReal.ofReal (r.1 ^ 2)))
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have hpt : (fun r : Ioi (0 : ℝ) => (ENNReal.ofReal (r.1 ^ 2)).toReal • G (e.symm (ω_sph, r)).1) =
      fun r : Ioi (0 : ℝ) => c * ((P.2 : ℝ) : ℂ) * F_pol (ω_sph, r.1) := by
    ext ⟨ρ, hρ⟩
    have hρ_pos : 0 < ρ := hρ
    have hsymm : (e.symm (ω_sph, ⟨ρ, hρ⟩)).1 = ρ • (ω_sph : Space 3) := by
      simp [e, homeomorphUnitSphereProd_symm_apply_coe]
    have hnorm : ‖ρ • (ω_sph : Space 3)‖ = ρ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hρ_pos,
        mem_sphere_zero_iff_norm.mp ω_sph.2, mul_one]
    have hpt_sph : (⟨ρ⁻¹ • (ρ • (ω_sph : Space 3)), by
        rw [smul_smul, inv_mul_cancel₀ hρ_pos.ne', one_smul]; exact ω_sph.2⟩ :
        Metric.sphere (0 : Space 3) 1) = ω_sph := by
      apply Subtype.ext
      change ρ⁻¹ • (ρ • (ω_sph : Space 3)) = (ω_sph : Space 3)
      rw [smul_smul, inv_mul_cancel₀ hρ_pos.ne', one_smul]
    rw [ENNReal.toReal_ofReal (sq_nonneg ρ), Complex.real_smul]
    simp only [G, hsymm, polarToFreq, hnorm, hρ_pos.ne', ↓reduceDIte, polarDensity,
      F_pol, not_le.2 hρ_pos, ↓reduceIte, piProj, real_inner_smul_right, inner_sub_left]
    have hcan1 : ρ⁻¹ • ρ • (ω_sph : Space 3) = (ω_sph : Space 3) := by
      rw [smul_smul, inv_mul_cancel₀ hρ_pos.ne', one_smul]
    have hcan2 : ρ⁻¹ * (ρ * inner ℝ P.1 (ω_sph : Space 3)) = inner ℝ P.1 (ω_sph : Space 3) := by
      rw [← mul_assoc, inv_mul_cancel₀ hρ_pos.ne', one_mul]
    rw [hcan1, hcan2]
    have hph : ePhase (ρ * inner ℝ x (ω_sph : Space 3)) *
        ePhase (-(ρ * (P.2 + inner ℝ P.1 (ω_sph : Space 3)))) =
        ePhase (-(P.2 * ρ)) * ePhase (ρ * (inner ℝ x (ω_sph : Space 3) - inner ℝ P.1 (ω_sph : Space 3))) := by
      rw [← ePhase_add, ← ePhase_add]
      congr 1; ring
    have hρ2 : ((ρ ^ 2 : ℝ) : ℂ) * ((ρ : ℂ)⁻¹) = (ρ : ℂ) := by
      push_cast
      have hne : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hρ_pos.ne'
      field_simp [hne]
    calc
      ((ρ ^ 2 : ℝ) : ℂ) * (((ρ : ℂ)⁻¹ * (((P.2 : ℝ) : ℂ) * ePhase (-(ρ * (P.2 + inner ℝ P.1 (ω_sph : Space 3)))) *
            (c * χ ρ * β (ω_sph : Space 3)))) * ePhase (ρ * inner ℝ x (ω_sph : Space 3)))
        = c * ((P.2 : ℝ) : ℂ) * ((((ρ ^ 2 : ℝ) : ℂ) * (ρ : ℂ)⁻¹) * χ ρ *
            (ePhase (ρ * inner ℝ x (ω_sph : Space 3)) *
              ePhase (-(ρ * (P.2 + inner ℝ P.1 (ω_sph : Space 3))))) * β (ω_sph : Space 3)) := by ring
      _ = c * ((P.2 : ℝ) : ℂ) * ((ρ : ℂ) * χ ρ * ePhase (-(P.2 * ρ)) *
            ePhase (ρ * (inner ℝ x (ω_sph : Space 3) - inner ℝ P.1 (ω_sph : Space 3))) *
            β (ω_sph : Space 3)) := by rw [hρ2, hph]; ring
  rw [hpt, integral_const_mul, integral_subtype_comap measurableSet_Ioi (fun ρ => F_pol (ω_sph, ρ))]
  congr 1
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun ρ hρ => ?_
  have hle : ρ ≤ 0 := not_lt.1 hρ
  simp [F_pol, hle]

/-! #### A5. Three-Variable Coordinate Partials & `D_lat_3` Derivative Growth -/

private def p0 (F : ℝ → ℝ → ℝ → ℂ) (ρ u v : ℝ) : ℂ := deriv (fun r => F r u v) ρ
private def p1 (F : ℝ → ℝ → ℝ → ℂ) (ρ u v : ℝ) : ℂ := deriv (fun x => F ρ x v) u
private def p2 (F : ℝ → ℝ → ℝ → ℂ) (ρ u v : ℝ) : ℂ := deriv (fun y => F ρ u y) v

private abbrev uncurry3 (F : ℝ → ℝ → ℝ → ℂ) : ℝ × ℝ × ℝ → ℂ := fun q => F q.1 q.2.1 q.2.2

private lemma p0_eq_fderiv {F : ℝ → ℝ → ℝ → ℂ} (hF : ContDiff ℝ (∞ : WithTop ℕ∞) (uncurry3 F))
    (ρ u v : ℝ) :
    p0 F ρ u v = fderiv ℝ (uncurry3 F) (ρ, u, v) ((1 : ℝ), (0 : ℝ), (0 : ℝ)) := by
  have h1 : HasDerivAt (fun r : ℝ => (r, u, v)) ((1 : ℝ), (0 : ℝ), (0 : ℝ)) ρ :=
    (hasDerivAt_id ρ).prodMk ((hasDerivAt_const ρ u).prodMk (hasDerivAt_const ρ v))
  exact ((hF.differentiable (by simp) (ρ, u, v)).hasFDerivAt.comp_hasDerivAt ρ h1).deriv

private lemma p1_eq_fderiv {F : ℝ → ℝ → ℝ → ℂ} (hF : ContDiff ℝ (∞ : WithTop ℕ∞) (uncurry3 F))
    (ρ u v : ℝ) :
    p1 F ρ u v = fderiv ℝ (uncurry3 F) (ρ, u, v) ((0 : ℝ), (1 : ℝ), (0 : ℝ)) := by
  have h1 : HasDerivAt (fun x : ℝ => (ρ, x, v)) ((0 : ℝ), (1 : ℝ), (0 : ℝ)) u :=
    (hasDerivAt_const u ρ).prodMk ((hasDerivAt_id u).prodMk (hasDerivAt_const u v))
  exact ((hF.differentiable (by simp) (ρ, u, v)).hasFDerivAt.comp_hasDerivAt u h1).deriv

private lemma p2_eq_fderiv {F : ℝ → ℝ → ℝ → ℂ} (hF : ContDiff ℝ (∞ : WithTop ℕ∞) (uncurry3 F))
    (ρ u v : ℝ) :
    p2 F ρ u v = fderiv ℝ (uncurry3 F) (ρ, u, v) ((0 : ℝ), (0 : ℝ), (1 : ℝ)) := by
  have h1 : HasDerivAt (fun y : ℝ => (ρ, u, y)) ((0 : ℝ), (0 : ℝ), (1 : ℝ)) v :=
    (hasDerivAt_const v ρ).prodMk ((hasDerivAt_const v u).prodMk (hasDerivAt_id v))
  exact ((hF.differentiable (by simp) (ρ, u, v)).hasFDerivAt.comp_hasDerivAt v h1).deriv

private lemma contDiff_p0 {F : ℝ → ℝ → ℝ → ℂ} (hF : ContDiff ℝ (∞ : WithTop ℕ∞) (uncurry3 F)) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (uncurry3 (p0 F)) := by
  have heq : uncurry3 (p0 F) = fun q : ℝ × ℝ × ℝ => fderiv ℝ (uncurry3 F) q ((1 : ℝ), (0 : ℝ), (0 : ℝ)) :=
    funext fun q => p0_eq_fderiv hF q.1 q.2.1 q.2.2
  rw [heq]
  exact (hF.fderiv_right (by simp)).clm_apply contDiff_const

private lemma contDiff_p1 {F : ℝ → ℝ → ℝ → ℂ} (hF : ContDiff ℝ (∞ : WithTop ℕ∞) (uncurry3 F)) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (uncurry3 (p1 F)) := by
  have heq : uncurry3 (p1 F) = fun q : ℝ × ℝ × ℝ => fderiv ℝ (uncurry3 F) q ((0 : ℝ), (1 : ℝ), (0 : ℝ)) :=
    funext fun q => p1_eq_fderiv hF q.1 q.2.1 q.2.2
  rw [heq]
  exact (hF.fderiv_right (by simp)).clm_apply contDiff_const

private lemma contDiff_p2 {F : ℝ → ℝ → ℝ → ℂ} (hF : ContDiff ℝ (∞ : WithTop ℕ∞) (uncurry3 F)) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (uncurry3 (p2 F)) := by
  have heq : uncurry3 (p2 F) = fun q : ℝ × ℝ × ℝ => fderiv ℝ (uncurry3 F) q ((0 : ℝ), (0 : ℝ), (1 : ℝ)) :=
    funext fun q => p2_eq_fderiv hF q.1 q.2.1 q.2.2
  rw [heq]
  exact (hF.fderiv_right (by simp)).clm_apply contDiff_const

private lemma fderiv_apply_comm {g : ℝ × ℝ × ℝ → ℂ} (hg : ContDiff ℝ (∞ : WithTop ℕ∞) g)
    (v₁ v₂ q : ℝ × ℝ × ℝ) :
    fderiv ℝ (fun x => fderiv ℝ g x v₁) q v₂ = fderiv ℝ (fun x => fderiv ℝ g x v₂) q v₁ := by
  have hsymm := ContDiffAt.isSymmSndFDerivAt (hg.contDiffAt (x := q)) (by simp)
  have h1 : fderiv ℝ (fun x => fderiv ℝ g x v₁) q v₂ = fderiv ℝ (fderiv ℝ g) q v₂ v₁ := by
    have hfd := ((hg.fderiv_right (m := (∞ : WithTop ℕ∞)) (by simp)).differentiable (by simp) q).hasFDerivAt
    have hclm := (ContinuousLinearMap.apply ℝ ℂ v₁).hasFDerivAt.comp q hfd
    exact congr_arg (fun L => L v₂) hclm.fderiv
  have h2 : fderiv ℝ (fun x => fderiv ℝ g x v₂) q v₁ = fderiv ℝ (fderiv ℝ g) q v₁ v₂ := by
    have hfd := ((hg.fderiv_right (m := (∞ : WithTop ℕ∞)) (by simp)).differentiable (by simp) q).hasFDerivAt
    have hclm := (ContinuousLinearMap.apply ℝ ℂ v₂).hasFDerivAt.comp q hfd
    exact congr_arg (fun L => L v₁) hclm.fderiv
  rw [h1, h2]
  exact hsymm.eq v₂ v₁

private lemma p0_p1_comm {F : ℝ → ℝ → ℝ → ℂ} (hF : ContDiff ℝ (∞ : WithTop ℕ∞) (uncurry3 F)) :
    p0 (p1 F) = p1 (p0 F) := by
  ext ρ u v
  rw [p0_eq_fderiv (contDiff_p1 hF), p1_eq_fderiv (contDiff_p0 hF)]
  have h1 : uncurry3 (p1 F) = fun q => fderiv ℝ (uncurry3 F) q (0, 1, 0) :=
    funext fun q => p1_eq_fderiv hF q.1 q.2.1 q.2.2
  have h2 : uncurry3 (p0 F) = fun q => fderiv ℝ (uncurry3 F) q (1, 0, 0) :=
    funext fun q => p0_eq_fderiv hF q.1 q.2.1 q.2.2
  rw [h1, h2]
  exact fderiv_apply_comm hF (0, 1, 0) (1, 0, 0) (ρ, u, v)

private lemma p0_p2_comm {F : ℝ → ℝ → ℝ → ℂ} (hF : ContDiff ℝ (∞ : WithTop ℕ∞) (uncurry3 F)) :
    p0 (p2 F) = p2 (p0 F) := by
  ext ρ u v
  rw [p0_eq_fderiv (contDiff_p2 hF), p2_eq_fderiv (contDiff_p0 hF)]
  have h1 : uncurry3 (p2 F) = fun q => fderiv ℝ (uncurry3 F) q (0, 0, 1) :=
    funext fun q => p2_eq_fderiv hF q.1 q.2.1 q.2.2
  have h2 : uncurry3 (p0 F) = fun q => fderiv ℝ (uncurry3 F) q (1, 0, 0) :=
    funext fun q => p0_eq_fderiv hF q.1 q.2.1 q.2.2
  rw [h1, h2]
  exact fderiv_apply_comm hF (0, 0, 1) (1, 0, 0) (ρ, u, v)

private lemma p1_p2_comm {F : ℝ → ℝ → ℝ → ℂ} (hF : ContDiff ℝ (∞ : WithTop ℕ∞) (uncurry3 F)) :
    p1 (p2 F) = p2 (p1 F) := by
  ext ρ u v
  rw [p1_eq_fderiv (contDiff_p2 hF), p2_eq_fderiv (contDiff_p1 hF)]
  have h1 : uncurry3 (p2 F) = fun q => fderiv ℝ (uncurry3 F) q (0, 0, 1) :=
    funext fun q => p2_eq_fderiv hF q.1 q.2.1 q.2.2
  have h2 : uncurry3 (p1 F) = fun q => fderiv ℝ (uncurry3 F) q (0, 1, 0) :=
    funext fun q => p1_eq_fderiv hF q.1 q.2.1 q.2.2
  rw [h1, h2]
  exact fderiv_apply_comm hF (0, 0, 1) (0, 1, 0) (ρ, u, v)

private lemma contDiff_p0_iter (n : ℕ) {F : ℝ → ℝ → ℝ → ℂ}
    (hF : ContDiff ℝ (∞ : WithTop ℕ∞) (uncurry3 F)) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (uncurry3 (p0^[n] F)) := by
  induction n with
  | zero => simpa using hF
  | succ m ih => rw [Function.iterate_succ_apply']; exact contDiff_p0 ih

private lemma contDiff_p1_iter (n : ℕ) {F : ℝ → ℝ → ℝ → ℂ}
    (hF : ContDiff ℝ (∞ : WithTop ℕ∞) (uncurry3 F)) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (uncurry3 (p1^[n] F)) := by
  induction n with
  | zero => simpa using hF
  | succ m ih => rw [Function.iterate_succ_apply']; exact contDiff_p1 ih

private lemma contDiff_p2_iter (n : ℕ) {F : ℝ → ℝ → ℝ → ℂ}
    (hF : ContDiff ℝ (∞ : WithTop ℕ∞) (uncurry3 F)) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (uncurry3 (p2^[n] F)) := by
  induction n with
  | zero => simpa using hF
  | succ m ih => rw [Function.iterate_succ_apply']; exact contDiff_p2 ih

private lemma p0_iter_p1_comm (a : ℕ) {F : ℝ → ℝ → ℝ → ℂ}
    (hF : ContDiff ℝ (∞ : WithTop ℕ∞) (uncurry3 F)) :
    p0^[a] (p1 F) = p1 (p0^[a] F) := by
  induction a with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, p0_p1_comm (contDiff_p0_iter m hF)]
    rw [Function.iterate_succ_apply']

private lemma p0_iter_p2_comm (a : ℕ) {F : ℝ → ℝ → ℝ → ℂ}
    (hF : ContDiff ℝ (∞ : WithTop ℕ∞) (uncurry3 F)) :
    p0^[a] (p2 F) = p2 (p0^[a] F) := by
  induction a with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, p0_p2_comm (contDiff_p0_iter m hF)]
    rw [Function.iterate_succ_apply']

private lemma p1_iter_p2_comm (b : ℕ) {F : ℝ → ℝ → ℝ → ℂ}
    (hF : ContDiff ℝ (∞ : WithTop ℕ∞) (uncurry3 F)) :
    p1^[b] (p2 F) = p2 (p1^[b] F) := by
  induction b with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, p1_p2_comm (contDiff_p1_iter m hF)]
    rw [Function.iterate_succ_apply']

private lemma p0_iter_eq_iteratedDeriv (a : ℕ) (F : ℝ → ℝ → ℝ → ℂ) (ρ u v : ℝ) :
    (p0^[a] F) ρ u v = iteratedDeriv a (fun r => F r u v) ρ := by
  induction a generalizing F ρ with
  | zero => simp [iteratedDeriv_zero]
  | succ m ih =>
    rw [Function.iterate_succ_apply, ih, iteratedDeriv_succ']
    rfl

private lemma p2_iter_eq_iteratedDeriv (c : ℕ) (F : ℝ → ℝ → ℝ → ℂ) (ρ u v : ℝ) :
    (p2^[c] F) ρ u v = iteratedDeriv c (fun y => F ρ u y) v := by
  induction c generalizing F v with
  | zero => simp [iteratedDeriv_zero]
  | succ m ih =>
    rw [Function.iterate_succ_apply, ih, iteratedDeriv_succ']
    rfl

/-- Parametric Fréchet derivative of `q ↦ ∫ s in a..b, Φ s q` for jointly `C^∞` `Φ : ℝ → ℝ×ℝ×ℝ → ℂ`. -/
private lemma hasFDerivAt_intervalIntegral_3 {a b : ℝ} (hab : a ≤ b)
    (Φ : ℝ → ℝ × ℝ × ℝ → ℂ)
    (hΦ : ContDiff ℝ (∞ : WithTop ℕ∞) (fun p : ℝ × (ℝ × ℝ × ℝ) => Φ p.1 p.2))
    (q₀ : ℝ × ℝ × ℝ) :
    HasFDerivAt (fun q : ℝ × ℝ × ℝ => ∫ s in a..b, Φ s q)
      (∫ s in a..b, fderiv ℝ (Φ s) q₀) q₀ := by
  -- Express `fderiv ℝ (Φ s) q` continuously in `(s, q)` via `fderiv` of the uncurried map
  let inclR : (ℝ × ℝ × ℝ) →L[ℝ] (ℝ × (ℝ × ℝ × ℝ)) := ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ × ℝ)
  let F' : ℝ × ℝ × ℝ → ℝ → (ℝ × ℝ × ℝ) →L[ℝ] ℂ := fun q s =>
    (fderiv ℝ (fun p : ℝ × (ℝ × ℝ × ℝ) => Φ p.1 p.2) (s, q)).comp inclR
  have hF'_eq : ∀ s q, F' q s = fderiv ℝ (Φ s) q := by
    intro s q
    have hcomp : HasFDerivAt (fun x : ℝ × ℝ × ℝ => (s, x)) inclR q :=
      (hasFDerivAt_const s q).prodMk (hasFDerivAt_id q)
    exact ((hΦ.differentiable (by simp) (s, q)).hasFDerivAt.comp q hcomp).fderiv.symm
  have hF'_cont : Continuous (fun p : ℝ × (ℝ × ℝ × ℝ) => F' p.2 p.1) := by
    have h1 : Continuous (fun p : ℝ × (ℝ × ℝ × ℝ) =>
        fderiv ℝ (fun z : ℝ × (ℝ × ℝ × ℝ) => Φ z.1 z.2) p) :=
      (hΦ.fderiv_right (m := (∞ : WithTop ℕ∞)) (by simp)).continuous
    exact ((ContinuousLinearMap.compL ℝ (ℝ × ℝ × ℝ) (ℝ × (ℝ × ℝ × ℝ)) ℂ).flip inclR).continuous.comp h1
  let K : Set (ℝ × (ℝ × ℝ × ℝ)) := Icc a b ×ˢ Metric.closedBall q₀ 1
  have hK_cpt : IsCompact K := isCompact_Icc.prod (isCompact_closedBall q₀ 1)
  obtain ⟨M, hM⟩ := hK_cpt.exists_bound_of_continuousOn hF'_cont.continuousOn
  have hμ_int : ∀ q, IntervalIntegrable (fun s => Φ s q) volume a b := fun q =>
    (hΦ.continuous.comp (continuous_id.prodMk continuous_const)).intervalIntegrable a b
  have hres := hasFDerivAt_integral_of_dominated_of_fderiv_le
    (μ := volume.restrict (Ioc a b))
    (F := fun q s => Φ s q) (F' := F') (x₀ := q₀)
    (s := Metric.ball q₀ 1) (bound := fun _ => max M 0)
    (Metric.ball_mem_nhds q₀ one_pos)
    (Filter.Eventually.of_forall fun q =>
      (hΦ.continuous.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable)
    ((hμ_int q₀).1)
    ((hF'_cont.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable)
    (by
      refine (ae_restrict_mem measurableSet_Ioc).mono fun s hs q hq => ?_
      have hmem : (s, q) ∈ K := ⟨Ioc_subset_Icc_self hs, Metric.ball_subset_closedBall hq⟩
      exact (hM (s, q) hmem).trans (le_max_left _ _))
    (integrableOn_const (by simp))
    ((ae_restrict_mem measurableSet_Ioc).mono fun s _ q _ => by
      have hcomp : HasFDerivAt (fun x : ℝ × ℝ × ℝ => (s, x)) inclR q :=
        (hasFDerivAt_const s q).prodMk (hasFDerivAt_id q)
      exact (hΦ.differentiable (by simp) (s, q)).hasFDerivAt.comp q hcomp)
  have heq_fun : (fun q : ℝ × ℝ × ℝ => ∫ s in a..b, Φ s q) =
      fun q => ∫ s in Ioc a b, Φ s q :=
    funext fun q => intervalIntegral.integral_of_le hab
  have heq_fderiv : (∫ s in a..b, fderiv ℝ (Φ s) q₀) = ∫ s in Ioc a b, F' q₀ s := by
    rw [intervalIntegral.integral_of_le hab]
    exact setIntegral_congr_fun measurableSet_Ioc fun s _ => (hF'_eq s q₀).symm
  rw [heq_fun, heq_fderiv]
  exact hres

private lemma contDiff_intervalIntegral_3_nat (n : ℕ) {a b : ℝ} (hab : a ≤ b) :
    ∀ (Φ : ℝ → ℝ × ℝ × ℝ → ℂ),
      ContDiff ℝ (∞ : WithTop ℕ∞) (fun p : ℝ × (ℝ × ℝ × ℝ) => Φ p.1 p.2) →
      ContDiff ℝ (n : WithTop ℕ∞) (fun q : ℝ × ℝ × ℝ => ∫ s in a..b, Φ s q) := by
  induction n with
  | zero =>
    intro Φ hΦ
    rw [Nat.cast_zero, contDiff_zero, continuous_iff_continuousAt]
    exact fun q₀ => (hasFDerivAt_intervalIntegral_3 hab Φ hΦ q₀).continuousAt
  | succ m ih =>
    intro Φ hΦ
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
    refine ⟨fun q₀ => (hasFDerivAt_intervalIntegral_3 hab Φ hΦ q₀).differentiableAt, by simp, ?_⟩
    have hfd_eq : fderiv ℝ (fun q : ℝ × ℝ × ℝ => ∫ s in a..b, Φ s q) =
        fun q => ∫ s in a..b, fderiv ℝ (Φ s) q :=
      funext fun q₀ => (hasFDerivAt_intervalIntegral_3 hab Φ hΦ q₀).fderiv
    rw [hfd_eq]
    -- Represent `L : (ℝ×ℝ×ℝ) →L[ℝ] ℂ` continuously from its 3 coordinate values
    let e0 : ℝ × ℝ × ℝ := (1, 0, 0)
    let e1 : ℝ × ℝ × ℝ := (0, 1, 0)
    let e2 : ℝ × ℝ × ℝ := (0, 0, 1)
    let c0 : (ℝ × ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
    let c1 : (ℝ × ℝ × ℝ) →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
    let c2 : (ℝ × ℝ × ℝ) →L[ℝ] ℝ := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
    let mkCLM : ℂ × ℂ × ℂ → (ℝ × ℝ × ℝ) →L[ℝ] ℂ := fun w =>
      c0.smulRight w.1 + c1.smulRight w.2.1 + c2.smulRight w.2.2
    have hmk_cd : ContDiff ℝ (∞ : WithTop ℕ∞) mkCLM := by
      let mkLin : (ℂ × ℂ × ℂ) →ₗ[ℝ] ((ℝ × ℝ × ℝ) →L[ℝ] ℂ) :=
        { toFun := mkCLM
          map_add' := fun x y => by
            apply ContinuousLinearMap.ext; intro h
            simp [mkCLM, smul_add]; abel
          map_smul' := fun r x => by
            apply ContinuousLinearMap.ext; intro h
            simp [mkCLM, smul_add]; ring }
      exact mkLin.toContinuousLinearMap.contDiff
    have hL_eq : ∀ L : (ℝ × ℝ × ℝ) →L[ℝ] ℂ, L = mkCLM (L e0, L e1, L e2) := by
      intro L
      apply ContinuousLinearMap.ext
      intro h
      have hdec : h = h.1 • e0 + h.2.1 • e1 + h.2.2 • e2 := by ext <;> simp [e0, e1, e2]
      conv_lhs => rw [hdec]
      simp [mkCLM, c0, c1, c2, map_add, map_smul]
    let inclR : (ℝ × ℝ × ℝ) →L[ℝ] (ℝ × (ℝ × ℝ × ℝ)) := ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ × ℝ)
    have hΦ_dir : ∀ v : ℝ × ℝ × ℝ,
        ContDiff ℝ (∞ : WithTop ℕ∞) (fun p : ℝ × (ℝ × ℝ × ℝ) => fderiv ℝ (Φ p.1) p.2 v) := by
      intro v
      have heq : (fun p : ℝ × (ℝ × ℝ × ℝ) => fderiv ℝ (Φ p.1) p.2 v) =
          fun p => fderiv ℝ (fun z : ℝ × (ℝ × ℝ × ℝ) => Φ z.1 z.2) p (inclR v) := by
        ext ⟨s, q⟩
        have hcomp : HasFDerivAt (fun x : ℝ × ℝ × ℝ => (s, x)) inclR q :=
          (hasFDerivAt_const s q).prodMk (hasFDerivAt_id q)
        have hfd := ((hΦ.differentiable (by simp) (s, q)).hasFDerivAt.comp q hcomp).fderiv
        exact congr_arg (fun L => L v) hfd
      rw [heq]
      exact (hΦ.fderiv_right (by simp)).clm_apply contDiff_const
    have hrew : (fun q : ℝ × ℝ × ℝ => ∫ s in a..b, fderiv ℝ (Φ s) q) =
        fun q => mkCLM (∫ s in a..b, fderiv ℝ (Φ s) q e0,
          ∫ s in a..b, fderiv ℝ (Φ s) q e1, ∫ s in a..b, fderiv ℝ (Φ s) q e2) := by
      funext q
      rw [hL_eq (∫ s in a..b, fderiv ℝ (Φ s) q)]
      have hintL : IntervalIntegrable (fun s => fderiv ℝ (Φ s) q) volume a b := by
        have hcontL : Continuous (fun s => fderiv ℝ (Φ s) q) := by
          have heq : (fun s => fderiv ℝ (Φ s) q) =
              fun s => (fderiv ℝ (fun z : ℝ × (ℝ × ℝ × ℝ) => Φ z.1 z.2) (s, q)).comp inclR := by
            funext s
            apply ContinuousLinearMap.ext
            intro v
            have hcomp : HasFDerivAt (fun x : ℝ × ℝ × ℝ => (s, x)) inclR q :=
              (hasFDerivAt_const s q).prodMk (hasFDerivAt_id q)
            exact congr_arg (fun L => L v)
              ((hΦ.differentiable (by simp) (s, q)).hasFDerivAt.comp q hcomp).fderiv
          rw [heq]
          exact ((ContinuousLinearMap.compL ℝ (ℝ × ℝ × ℝ) (ℝ × (ℝ × ℝ × ℝ)) ℂ).flip inclR).continuous.comp
            ((hΦ.fderiv_right (m := (∞ : WithTop ℕ∞)) (by simp)).continuous.comp
              (continuous_id.prodMk continuous_const))
        exact hcontL.intervalIntegrable a b
      have happly : ∀ v : ℝ × ℝ × ℝ,
          (∫ s in a..b, fderiv ℝ (Φ s) q) v = ∫ s in a..b, fderiv ℝ (Φ s) q v := fun v =>
        ((ContinuousLinearMap.apply ℝ ℂ v).intervalIntegral_comp_comm hintL).symm
      rw [happly e0, happly e1, happly e2]
    rw [hrew]
    refine (hmk_cd.of_le (by simp)).comp ?_
    exact (ih (fun s q => fderiv ℝ (Φ s) q e0) (hΦ_dir e0)).prodMk
      ((ih (fun s q => fderiv ℝ (Φ s) q e1) (hΦ_dir e1)).prodMk
        (ih (fun s q => fderiv ℝ (Φ s) q e2) (hΦ_dir e2)))

private lemma contDiff_intervalIntegral_3 {a b : ℝ} (hab : a ≤ b)
    (Φ : ℝ → ℝ × ℝ × ℝ → ℂ)
    (hΦ : ContDiff ℝ (∞ : WithTop ℕ∞) (fun p : ℝ × (ℝ × ℝ × ℝ) => Φ p.1 p.2)) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (fun q : ℝ × ℝ × ℝ => ∫ s in a..b, Φ s q) := by
  rw [contDiff_infty]
  exact fun n => contDiff_intervalIntegral_3_nat n hab Φ hΦ

private lemma fderiv_intervalIntegral_3_apply {a b : ℝ} (hab : a ≤ b)
    (Φ : ℝ → ℝ × ℝ × ℝ → ℂ)
    (hΦ : ContDiff ℝ (∞ : WithTop ℕ∞) (fun p : ℝ × (ℝ × ℝ × ℝ) => Φ p.1 p.2))
    (q v : ℝ × ℝ × ℝ) :
    fderiv ℝ (fun x : ℝ × ℝ × ℝ => ∫ s in a..b, Φ s x) q v =
      ∫ s in a..b, fderiv ℝ (Φ s) q v := by
  rw [(hasFDerivAt_intervalIntegral_3 hab Φ hΦ q).fderiv]
  let inclR : (ℝ × ℝ × ℝ) →L[ℝ] (ℝ × (ℝ × ℝ × ℝ)) := ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ × ℝ)
  have hintL : IntervalIntegrable (fun s => fderiv ℝ (Φ s) q) volume a b := by
    have hcontL : Continuous (fun s => fderiv ℝ (Φ s) q) := by
      have heq : (fun s => fderiv ℝ (Φ s) q) =
          fun s => (fderiv ℝ (fun z : ℝ × (ℝ × ℝ × ℝ) => Φ z.1 z.2) (s, q)).comp inclR := by
        funext s
        apply ContinuousLinearMap.ext
        intro w
        have hcomp : HasFDerivAt (fun x : ℝ × ℝ × ℝ => (s, x)) inclR q :=
          (hasFDerivAt_const s q).prodMk (hasFDerivAt_id q)
        exact congr_arg (fun L => L w)
          ((hΦ.differentiable (by simp) (s, q)).hasFDerivAt.comp q hcomp).fderiv
      rw [heq]
      exact ((ContinuousLinearMap.compL ℝ (ℝ × ℝ × ℝ) (ℝ × (ℝ × ℝ × ℝ)) ℂ).flip inclR).continuous.comp
        ((hΦ.fderiv_right (m := (∞ : WithTop ℕ∞)) (by simp)).continuous.comp
          (continuous_id.prodMk continuous_const))
    exact hcontL.intervalIntegrable a b
  exact ((ContinuousLinearMap.apply ℝ ℂ v).intervalIntegral_comp_comm hintL).symm

/-- Box derivative bounds `‖∂_ρ^a ∂_u^b ∂_v^c F‖ ≤ M * A^{a+b+c}` on `[c₀, C₀] × [-1, 1] × [-1, 1]`. -/
private def HasBoxDerivBounds (N : ℕ) (M A c₀ C₀ : ℝ) (F : ℝ → ℝ → ℝ → ℂ) : Prop :=
  ContDiff ℝ (∞ : WithTop ℕ∞) (uncurry3 F) ∧
  ∀ a b c : ℕ, a + b + c ≤ N →
    ∀ ρ ∈ Icc c₀ C₀, ∀ u ∈ Icc (-1 : ℝ) 1, ∀ v ∈ Icc (-1 : ℝ) 1,
      ‖(p0^[a] (p1^[b] (p2^[c] F))) ρ u v‖ ≤ M * A ^ (a + b + c)

/-- Three-variable latitude operator `D_lat_3 F ρ u v = ∂_u F(ρ, u, v) - u ∫_0^1 ∂_v² F(ρ, u, s v) ds`. -/
private def D_lat_3 (F : ℝ → ℝ → ℝ → ℂ) (ρ u v : ℝ) : ℂ :=
  p1 F ρ u v - (u : ℂ) * ∫ s in (0 : ℝ)..1, (p2^[2] F) ρ u (s * v)

private lemma D_lat_3_eq_D_lat (F : ℝ → ℝ → ℝ → ℂ) (ρ u v : ℝ) :
    D_lat_3 F ρ u v = D_lat (F ρ) u v := by
  unfold D_lat_3 D_lat p1 evenStep
  have h2 : ∀ s : ℝ, (p2^[2] F) ρ u (s * v) = iteratedDeriv 2 (F ρ u) (s * v) :=
    fun s => p2_iter_eq_iteratedDeriv 2 F ρ u (s * v)
  simp_rw [h2]
  push_cast
  ring

private lemma D_lat_3_iter_eq (j : ℕ) (F : ℝ → ℝ → ℝ → ℂ) (ρ : ℝ) :
    (D_lat_3^[j] F) ρ = D_lat^[j] (F ρ) := by
  induction j generalizing F with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih]
    congr 1
    ext u v
    exact D_lat_3_eq_D_lat F ρ u v

private def scaleInt3 (k : ℕ) (G : ℝ → ℝ → ℝ → ℂ) (ρ u v : ℝ) : ℂ :=
  ∫ s in (0 : ℝ)..1, ((s ^ k : ℝ) : ℂ) * G ρ u (s * v)

private lemma contDiff_scaleInt3 (k : ℕ) {G : ℝ → ℝ → ℝ → ℂ}
    (hG : ContDiff ℝ (∞ : WithTop ℕ∞) (uncurry3 G)) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (uncurry3 (scaleInt3 k G)) := by
  refine contDiff_intervalIntegral_3 (by norm_num) (fun s q => ((s ^ k : ℝ) : ℂ) * G q.1 q.2.1 (s * q.2.2)) ?_
  have h1 : ContDiff ℝ (∞ : WithTop ℕ∞) (fun p : ℝ × (ℝ × ℝ × ℝ) => ((p.1 ^ k : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_fst.pow k)
  have h2 : ContDiff ℝ (∞ : WithTop ℕ∞) (fun p : ℝ × (ℝ × ℝ × ℝ) => (p.2.1, p.2.2.1, p.1 * p.2.2.2)) :=
    (contDiff_fst.comp contDiff_snd).prodMk
      ((contDiff_fst.comp (contDiff_snd.comp contDiff_snd)).prodMk
        (contDiff_fst.mul (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))))
  exact h1.mul (hG.comp h2)

private lemma p0_scaleInt3 (k : ℕ) {G : ℝ → ℝ → ℝ → ℂ}
    (hG : ContDiff ℝ (∞ : WithTop ℕ∞) (uncurry3 G)) :
    p0 (scaleInt3 k G) = scaleInt3 k (p0 G) := by
  ext ρ u v
  rw [p0_eq_fderiv (contDiff_scaleInt3 k hG)]
  let Φ : ℝ → ℝ × ℝ × ℝ → ℂ := fun s q => ((s ^ k : ℝ) : ℂ) * G q.1 q.2.1 (s * q.2.2)
  have hΦ : ContDiff ℝ (∞ : WithTop ℕ∞) (fun p : ℝ × (ℝ × ℝ × ℝ) => Φ p.1 p.2) := by
    have h1 : ContDiff ℝ (∞ : WithTop ℕ∞) (fun p : ℝ × (ℝ × ℝ × ℝ) => ((p.1 ^ k : ℝ) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (contDiff_fst.pow k)
    have h2 : ContDiff ℝ (∞ : WithTop ℕ∞) (fun p : ℝ × (ℝ × ℝ × ℝ) => (p.2.1, p.2.2.1, p.1 * p.2.2.2)) :=
      (contDiff_fst.comp contDiff_snd).prodMk
        ((contDiff_fst.comp (contDiff_snd.comp contDiff_snd)).prodMk
          (contDiff_fst.mul (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))))
    exact h1.mul (hG.comp h2)
  change fderiv ℝ (fun q => ∫ s in (0 : ℝ)..1, Φ s q) (ρ, u, v) (1, 0, 0) = _
  rw [fderiv_intervalIntegral_3_apply (by norm_num) Φ hΦ (ρ, u, v) (1, 0, 0)]
  refine intervalIntegral.integral_congr fun s _ => ?_
  have hcomp : HasDerivAt (fun r : ℝ => Φ s (r, u, v)) (((s ^ k : ℝ) : ℂ) * p0 G ρ u (s * v)) ρ := by
    have h1 : HasDerivAt (fun r : ℝ => (r, u, s * v)) ((1 : ℝ), (0 : ℝ), (0 : ℝ)) ρ :=
      (hasDerivAt_id ρ).prodMk ((hasDerivAt_const ρ u).prodMk (hasDerivAt_const ρ (s * v)))
    have h2 := ((hG.differentiable (by simp) (ρ, u, s * v)).hasFDerivAt.comp_hasDerivAt ρ h1).const_mul ((s ^ k : ℝ) : ℂ)
    rw [← p0_eq_fderiv hG ρ u (s * v)] at h2
    exact h2
  have hlin : HasDerivAt (fun r : ℝ => (r, u, v)) ((1 : ℝ), (0 : ℝ), (0 : ℝ)) ρ :=
    (hasDerivAt_id ρ).prodMk ((hasDerivAt_const ρ u).prodMk (hasDerivAt_const ρ v))
  have hΦs : DifferentiableAt ℝ (Φ s) (ρ, u, v) :=
    (hΦ.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) (ρ, u, v)
  have hchain : HasDerivAt (fun r : ℝ => Φ s (r, u, v)) (fderiv ℝ (Φ s) (ρ, u, v) (1, 0, 0)) ρ := by
    simpa [Function.comp_def] using hΦs.hasFDerivAt.comp_hasDerivAt ρ hlin
  exact hchain.unique hcomp

private lemma p1_scaleInt3 (k : ℕ) {G : ℝ → ℝ → ℝ → ℂ}
    (hG : ContDiff ℝ (∞ : WithTop ℕ∞) (uncurry3 G)) :
    p1 (scaleInt3 k G) = scaleInt3 k (p1 G) := by
  ext ρ u v
  rw [p1_eq_fderiv (contDiff_scaleInt3 k hG)]
  let Φ : ℝ → ℝ × ℝ × ℝ → ℂ := fun s q => ((s ^ k : ℝ) : ℂ) * G q.1 q.2.1 (s * q.2.2)
  have hΦ : ContDiff ℝ (∞ : WithTop ℕ∞) (fun p : ℝ × (ℝ × ℝ × ℝ) => Φ p.1 p.2) := by
    have h1 : ContDiff ℝ (∞ : WithTop ℕ∞) (fun p : ℝ × (ℝ × ℝ × ℝ) => ((p.1 ^ k : ℝ) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (contDiff_fst.pow k)
    have h2 : ContDiff ℝ (∞ : WithTop ℕ∞) (fun p : ℝ × (ℝ × ℝ × ℝ) => (p.2.1, p.2.2.1, p.1 * p.2.2.2)) :=
      (contDiff_fst.comp contDiff_snd).prodMk
        ((contDiff_fst.comp (contDiff_snd.comp contDiff_snd)).prodMk
          (contDiff_fst.mul (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))))
    exact h1.mul (hG.comp h2)
  change fderiv ℝ (fun q => ∫ s in (0 : ℝ)..1, Φ s q) (ρ, u, v) (0, 1, 0) = _
  rw [fderiv_intervalIntegral_3_apply (by norm_num) Φ hΦ (ρ, u, v) (0, 1, 0)]
  refine intervalIntegral.integral_congr fun s _ => ?_
  have hcomp : HasDerivAt (fun x : ℝ => Φ s (ρ, x, v)) (((s ^ k : ℝ) : ℂ) * p1 G ρ u (s * v)) u := by
    have h1 : HasDerivAt (fun x : ℝ => (ρ, x, s * v)) ((0 : ℝ), (1 : ℝ), (0 : ℝ)) u :=
      (hasDerivAt_const u ρ).prodMk ((hasDerivAt_id u).prodMk (hasDerivAt_const u (s * v)))
    have h2 := ((hG.differentiable (by simp) (ρ, u, s * v)).hasFDerivAt.comp_hasDerivAt u h1).const_mul ((s ^ k : ℝ) : ℂ)
    rw [← p1_eq_fderiv hG ρ u (s * v)] at h2
    exact h2
  have hlin : HasDerivAt (fun x : ℝ => (ρ, x, v)) ((0 : ℝ), (1 : ℝ), (0 : ℝ)) u :=
    (hasDerivAt_const u ρ).prodMk ((hasDerivAt_id u).prodMk (hasDerivAt_const u v))
  have hΦs : DifferentiableAt ℝ (Φ s) (ρ, u, v) :=
    (hΦ.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) (ρ, u, v)
  have hchain : HasDerivAt (fun x : ℝ => Φ s (ρ, x, v)) (fderiv ℝ (Φ s) (ρ, u, v) (0, 1, 0)) u := by
    simpa [Function.comp_def] using hΦs.hasFDerivAt.comp_hasDerivAt u hlin
  exact hchain.unique hcomp

private lemma p2_scaleInt3 (k : ℕ) {G : ℝ → ℝ → ℝ → ℂ}
    (hG : ContDiff ℝ (∞ : WithTop ℕ∞) (uncurry3 G)) :
    p2 (scaleInt3 k G) = scaleInt3 (k + 1) (p2 G) := by
  ext ρ u v
  rw [p2_eq_fderiv (contDiff_scaleInt3 k hG)]
  let Φ : ℝ → ℝ × ℝ × ℝ → ℂ := fun s q => ((s ^ k : ℝ) : ℂ) * G q.1 q.2.1 (s * q.2.2)
  have hΦ : ContDiff ℝ (∞ : WithTop ℕ∞) (fun p : ℝ × (ℝ × ℝ × ℝ) => Φ p.1 p.2) := by
    have h1 : ContDiff ℝ (∞ : WithTop ℕ∞) (fun p : ℝ × (ℝ × ℝ × ℝ) => ((p.1 ^ k : ℝ) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (contDiff_fst.pow k)
    have h2 : ContDiff ℝ (∞ : WithTop ℕ∞) (fun p : ℝ × (ℝ × ℝ × ℝ) => (p.2.1, p.2.2.1, p.1 * p.2.2.2)) :=
      (contDiff_fst.comp contDiff_snd).prodMk
        ((contDiff_fst.comp (contDiff_snd.comp contDiff_snd)).prodMk
          (contDiff_fst.mul (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))))
    exact h1.mul (hG.comp h2)
  change fderiv ℝ (fun q => ∫ s in (0 : ℝ)..1, Φ s q) (ρ, u, v) (0, 0, 1) = _
  rw [fderiv_intervalIntegral_3_apply (by norm_num) Φ hΦ (ρ, u, v) (0, 0, 1)]
  refine intervalIntegral.integral_congr fun s _ => ?_
  have hcomp : HasDerivAt (fun y : ℝ => Φ s (ρ, u, y)) (((s ^ (k + 1) : ℝ) : ℂ) * p2 G ρ u (s * v)) v := by
    have h1 : HasDerivAt (fun y : ℝ => (ρ, u, s * y)) ((0 : ℝ), (0 : ℝ), s) v := by
      have hm : HasDerivAt (fun y : ℝ => s * y) s v := by simpa using (hasDerivAt_id v).const_mul s
      exact (hasDerivAt_const v ρ).prodMk ((hasDerivAt_const v u).prodMk hm)
    have h2 := ((hG.differentiable (by simp) (ρ, u, s * v)).hasFDerivAt.comp_hasDerivAt v h1).const_mul ((s ^ k : ℝ) : ℂ)
    have hsmul : ((0 : ℝ), (0 : ℝ), s) = s • ((0 : ℝ), (0 : ℝ), (1 : ℝ)) := by ext <;> simp
    rw [hsmul, map_smul, ← p2_eq_fderiv hG ρ u (s * v), Complex.real_smul] at h2
    have hval : ((s ^ k : ℝ) : ℂ) * ((s : ℂ) * p2 G ρ u (s * v)) =
        ((s ^ (k + 1) : ℝ) : ℂ) * p2 G ρ u (s * v) := by
      push_cast; ring
    rw [hval] at h2
    simpa [Φ, Function.comp_def] using h2
  have hlin : HasDerivAt (fun y : ℝ => (ρ, u, y)) ((0 : ℝ), (0 : ℝ), (1 : ℝ)) v :=
    (hasDerivAt_const v ρ).prodMk ((hasDerivAt_const v u).prodMk (hasDerivAt_id v))
  have hΦs : DifferentiableAt ℝ (Φ s) (ρ, u, v) :=
    (hΦ.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) (ρ, u, v)
  have hchain : HasDerivAt (fun y : ℝ => Φ s (ρ, u, y)) (fderiv ℝ (Φ s) (ρ, u, v) (0, 0, 1)) v := by
    simpa [Function.comp_def] using hΦs.hasFDerivAt.comp_hasDerivAt v hlin
  exact hchain.unique hcomp

private lemma D_lat_3_hasBoxDerivBounds {N : ℕ} {M A c₀ C₀ : ℝ} {F : ℝ → ℝ → ℝ → ℂ}
    (hM : 0 ≤ M) (hA : 1 ≤ A) (hF : HasBoxDerivBounds (N + 2) M A c₀ C₀ F) :
    HasBoxDerivBounds N (((N : ℝ) + 3) * M * A ^ 2) A c₀ C₀ (D_lat_3 F) := by
  have hF_cd : ContDiff ℝ (∞ : WithTop ℕ∞) (uncurry3 F) := hF.1
  let G : ℝ → ℝ → ℝ → ℂ := p2^[2] F
  have hG_cd : ContDiff ℝ (∞ : WithTop ℕ∞) (uncurry3 G) := contDiff_p2_iter 2 hF_cd
  let I : ℝ → ℝ → ℝ → ℂ := scaleInt3 0 G
  have hI_cd : ContDiff ℝ (∞ : WithTop ℕ∞) (uncurry3 I) := contDiff_scaleInt3 0 hG_cd
  have hD_eq : D_lat_3 F = fun ρ u v => p1 F ρ u v - (u : ℂ) * I ρ u v := by
    ext ρ u v; simp [D_lat_3, I, scaleInt3, G]
  have hD_cd : ContDiff ℝ (∞ : WithTop ℕ∞) (uncurry3 (D_lat_3 F)) := by
    rw [hD_eq]
    have h1 := contDiff_p1 hF_cd
    have hu : ContDiff ℝ (∞ : WithTop ℕ∞) (fun q : ℝ × ℝ × ℝ => (q.2.1 : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (contDiff_fst.comp contDiff_snd)
    exact h1.sub (hu.mul hI_cd)
  refine ⟨hD_cd, ?_⟩
  -- Compute `p0^[a] (p1^[b] (p2^[c] I))`
  have hI_iter : ∀ a b c : ℕ, p0^[a] (p1^[b] (p2^[c] I)) =
      scaleInt3 c (p0^[a] (p1^[b] (p2^[c] G))) := by
    intro a b c
    have hc : ∀ n : ℕ, p2^[n] I = scaleInt3 n (p2^[n] G) := by
      intro n
      induction n with
      | zero => rfl
      | succ m ih =>
        rw [Function.iterate_succ_apply', ih, p2_scaleInt3 m (contDiff_p2_iter m hG_cd),
          Function.iterate_succ_apply']
    have hb : ∀ n (k : ℕ) (H : ℝ → ℝ → ℝ → ℂ), ContDiff ℝ (∞ : WithTop ℕ∞) (uncurry3 H) →
        p1^[n] (scaleInt3 k H) = scaleInt3 k (p1^[n] H) := by
      intro n k H hH
      induction n with
      | zero => rfl
      | succ m ih =>
        rw [Function.iterate_succ_apply', ih, p1_scaleInt3 k (contDiff_p1_iter m hH),
          Function.iterate_succ_apply']
    have ha : ∀ n (k : ℕ) (H : ℝ → ℝ → ℝ → ℂ), ContDiff ℝ (∞ : WithTop ℕ∞) (uncurry3 H) →
        p0^[n] (scaleInt3 k H) = scaleInt3 k (p0^[n] H) := by
      intro n k H hH
      induction n with
      | zero => rfl
      | succ m ih =>
        rw [Function.iterate_succ_apply', ih, p0_scaleInt3 k (contDiff_p0_iter m hH),
          Function.iterate_succ_apply']
    rw [hc c, hb b c _ (contDiff_p2_iter c hG_cd),
      ha a c _ (contDiff_p1_iter b (contDiff_p2_iter c hG_cd))]
  -- Bound `‖p0^[a] (p1^[b] (p2^[c] I)) ρ u v‖ ≤ M * A^(a+b+c+2)`
  have hI_bound : ∀ a b c : ℕ, a + b + c ≤ N →
      ∀ ρ ∈ Icc c₀ C₀, ∀ u ∈ Icc (-1 : ℝ) 1, ∀ v ∈ Icc (-1 : ℝ) 1,
        ‖(p0^[a] (p1^[b] (p2^[c] I))) ρ u v‖ ≤ M * A ^ (a + b + c + 2) := by
    intro a b c habc ρ hρ u hu v hv
    rw [hI_iter a b c]
    unfold scaleInt3
    have hG_rew : p0^[a] (p1^[b] (p2^[c] G)) = p0^[a] (p1^[b] (p2^[c + 2] F)) := rfl
    rw [hG_rew]
    calc
      ‖∫ s in (0 : ℝ)..1, ((s ^ c : ℝ) : ℂ) * (p0^[a] (p1^[b] (p2^[c + 2] F))) ρ u (s * v)‖
        ≤ ∫ s in (0 : ℝ)..1, ‖((s ^ c : ℝ) : ℂ) * (p0^[a] (p1^[b] (p2^[c + 2] F))) ρ u (s * v)‖ :=
          intervalIntegral.norm_integral_le_integral_norm (by norm_num)
      _ ≤ ∫ _s in (0 : ℝ)..1, (M * A ^ (a + b + (c + 2))) := by
          refine intervalIntegral.integral_mono_on (by norm_num) ?_ intervalIntegrable_const ?_
          · have hcd := contDiff_p0_iter a (contDiff_p1_iter b (contDiff_p2_iter (c + 2) hF_cd))
            have hcont : Continuous (fun s : ℝ => ‖((s ^ c : ℝ) : ℂ) *
                (p0^[a] (p1^[b] (p2^[c + 2] F))) ρ u (s * v)‖) := by
              refine Continuous.norm ((Complex.continuous_ofReal.comp (continuous_pow c)).mul ?_)
              exact hcd.continuous.comp (continuous_const.prodMk (continuous_const.prodMk
                (continuous_id.mul continuous_const)))
            exact hcont.intervalIntegrable 0 1
          · intro s hs
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hs.1 c)]
            have hsv : s * v ∈ Icc (-1 : ℝ) 1 := by
              constructor <;> nlinarith [hs.1, hs.2, hv.1, hv.2]
            have h1 := hF.2 a b (c + 2) (by omega) ρ hρ u hu (s * v) hsv
            have hsc : s ^ c ≤ 1 := pow_le_one₀ hs.1 hs.2
            calc s ^ c * ‖(p0^[a] (p1^[b] (p2^[c + 2] F))) ρ u (s * v)‖
                ≤ 1 * (M * A ^ (a + b + (c + 2))) :=
                  mul_le_mul hsc h1 (norm_nonneg _) zero_le_one
              _ = M * A ^ (a + b + (c + 2)) := one_mul _
      _ = M * A ^ (a + b + c + 2) := by
          rw [intervalIntegral.integral_const, sub_zero, one_smul]
          congr 2
  -- Helper for 1D slice differentiability of smooth 3-variable functions
  have hdiff0 : ∀ (X : ℝ → ℝ → ℝ → ℂ), ContDiff ℝ (∞ : WithTop ℕ∞) (uncurry3 X) →
      ∀ ρ u v : ℝ, DifferentiableAt ℝ (fun r => X r u v) ρ := fun X hX ρ u v =>
    (hX.comp (contDiff_id.prodMk (contDiff_const.prodMk contDiff_const))).differentiable (by simp) ρ
  have hdiff1 : ∀ (X : ℝ → ℝ → ℝ → ℂ), ContDiff ℝ (∞ : WithTop ℕ∞) (uncurry3 X) →
      ∀ ρ u v : ℝ, DifferentiableAt ℝ (fun x => X ρ x v) u := fun X hX ρ u v =>
    (hX.comp (contDiff_const.prodMk (contDiff_id.prodMk contDiff_const))).differentiable (by simp) u
  have hdiff2 : ∀ (X : ℝ → ℝ → ℝ → ℂ), ContDiff ℝ (∞ : WithTop ℕ∞) (uncurry3 X) →
      ∀ ρ u v : ℝ, DifferentiableAt ℝ (fun y => X ρ u y) v := fun X hX ρ u v =>
    (hX.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))).differentiable (by simp) v
  -- Compute `p0^[a] (p1^[b] (p2^[c] (D_lat_3 F)))` explicitly
  have hsub_p2 : ∀ c (X Y : ℝ → ℝ → ℝ → ℂ),
      ContDiff ℝ (∞ : WithTop ℕ∞) (uncurry3 X) → ContDiff ℝ (∞ : WithTop ℕ∞) (uncurry3 Y) →
      p2^[c] (fun ρ u v => X ρ u v - Y ρ u v) = fun ρ u v => (p2^[c] X) ρ u v - (p2^[c] Y) ρ u v := by
    intro c
    induction c with
    | zero => intro X Y _ _; rfl
    | succ m ih =>
      intro X Y hX hY
      rw [Function.iterate_succ_apply', ih X Y hX hY]
      ext ρ u v
      change deriv (fun y => (p2^[m] X) ρ u y - (p2^[m] Y) ρ u y) v = _
      rw [deriv_fun_sub (hdiff2 _ (contDiff_p2_iter m hX) ρ u v) (hdiff2 _ (contDiff_p2_iter m hY) ρ u v)]
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']; rfl
  have hsub_p1 : ∀ b (X Y : ℝ → ℝ → ℝ → ℂ),
      ContDiff ℝ (∞ : WithTop ℕ∞) (uncurry3 X) → ContDiff ℝ (∞ : WithTop ℕ∞) (uncurry3 Y) →
      p1^[b] (fun ρ u v => X ρ u v - Y ρ u v) = fun ρ u v => (p1^[b] X) ρ u v - (p1^[b] Y) ρ u v := by
    intro b
    induction b with
    | zero => intro X Y _ _; rfl
    | succ m ih =>
      intro X Y hX hY
      rw [Function.iterate_succ_apply', ih X Y hX hY]
      ext ρ u v
      change deriv (fun x => (p1^[m] X) ρ x v - (p1^[m] Y) ρ x v) u = _
      rw [deriv_fun_sub (hdiff1 _ (contDiff_p1_iter m hX) ρ u v) (hdiff1 _ (contDiff_p1_iter m hY) ρ u v)]
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']; rfl
  have hsub_p0 : ∀ a (X Y : ℝ → ℝ → ℝ → ℂ),
      ContDiff ℝ (∞ : WithTop ℕ∞) (uncurry3 X) → ContDiff ℝ (∞ : WithTop ℕ∞) (uncurry3 Y) →
      p0^[a] (fun ρ u v => X ρ u v - Y ρ u v) = fun ρ u v => (p0^[a] X) ρ u v - (p0^[a] Y) ρ u v := by
    intro a
    induction a with
    | zero => intro X Y _ _; rfl
    | succ m ih =>
      intro X Y hX hY
      rw [Function.iterate_succ_apply', ih X Y hX hY]
      ext ρ u v
      change deriv (fun r => (p0^[m] X) r u v - (p0^[m] Y) r u v) ρ = _
      rw [deriv_fun_sub (hdiff0 _ (contDiff_p0_iter m hX) ρ u v) (hdiff0 _ (contDiff_p0_iter m hY) ρ u v)]
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']; rfl
  have hmul_u_p2 : ∀ c (X : ℝ → ℝ → ℝ → ℂ), ContDiff ℝ (∞ : WithTop ℕ∞) (uncurry3 X) →
      p2^[c] (fun (ρ u v : ℝ) => (u : ℂ) * X ρ u v) = fun (ρ u v : ℝ) => (u : ℂ) * (p2^[c] X) ρ u v := by
    intro c
    induction c with
    | zero => intro X _; rfl
    | succ m ih =>
      intro X hX
      rw [Function.iterate_succ_apply', ih X hX]
      ext ρ u v
      change deriv (fun y => (u : ℂ) * (p2^[m] X) ρ u y) v = _
      rw [deriv_const_mul (u : ℂ) (hdiff2 _ (contDiff_p2_iter m hX) ρ u v)]
      rw [Function.iterate_succ_apply']; rfl
  have hmul_u_p1 : ∀ b (X : ℝ → ℝ → ℝ → ℂ), ContDiff ℝ (∞ : WithTop ℕ∞) (uncurry3 X) →
      p1^[b] (fun (ρ u v : ℝ) => (u : ℂ) * X ρ u v) =
        fun (ρ u v : ℝ) => (u : ℂ) * (p1^[b] X) ρ u v +
          (b : ℂ) * (if b = 0 then 0 else (p1^[b - 1] X) ρ u v) := by
    intro b
    induction b with
    | zero => intro X _; ext ρ u v; simp
    | succ m ih =>
      intro X hX
      rw [Function.iterate_succ_apply', ih X hX]
      ext ρ u v
      have dm := hdiff1 _ (contDiff_p1_iter m hX) ρ u v
      have hu_d : DifferentiableAt ℝ (fun x : ℝ => (x : ℂ)) u := Complex.ofRealCLM.differentiableAt
      have hu_dv : deriv (fun x : ℝ => (x : ℂ)) u = 1 := Complex.ofRealCLM.hasDerivAt.deriv
      cases m with
      | zero =>
        simp only [Function.iterate_zero, id_eq] at dm
        simp only [Nat.cast_zero, zero_mul, add_zero, Function.iterate_zero, id_eq,
          one_ne_zero, ↓reduceIte, Nat.zero_add, Function.iterate_one, Nat.cast_one, one_mul]
        change deriv (fun (x : ℝ) => (x : ℂ) * X ρ x v) u = (u : ℂ) * p1 X ρ u v + X ρ u v
        rw [deriv_fun_mul hu_d dm, hu_dv, one_mul, add_comm]
        rfl
      | succ k =>
        have dk := hdiff1 _ (contDiff_p1_iter k hX) ρ u v
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
        change deriv (fun (x : ℝ) => (x : ℂ) * (p1^[k + 1] X) ρ x v +
            ((k + 1 : ℕ) : ℂ) * (p1^[k] X) ρ x v) u = _
        rw [deriv_fun_add (hu_d.fun_mul dm) (dk.const_mul _), deriv_fun_mul hu_d dm, hu_dv,
          deriv_const_mul _ dk]
        have hk1 : deriv (fun (x : ℝ) => (p1^[k] X) ρ x v) u = (p1^[k + 1] X) ρ u v :=
          congr_fun (congr_fun (congr_fun (Function.iterate_succ_apply' p1 k X).symm ρ) u) v
        have hk2 : deriv (fun (x : ℝ) => (p1^[k + 1] X) ρ x v) u = (p1^[k + 2] X) ρ u v :=
          congr_fun (congr_fun (congr_fun (Function.iterate_succ_apply' p1 (k + 1) X).symm ρ) u) v
        rw [hk1, hk2]
        push_cast; ring
  have hmul_u_p0 : ∀ a (X : ℝ → ℝ → ℝ → ℂ), ContDiff ℝ (∞ : WithTop ℕ∞) (uncurry3 X) →
      p0^[a] (fun (ρ u v : ℝ) => (u : ℂ) * X ρ u v) = fun (ρ u v : ℝ) => (u : ℂ) * (p0^[a] X) ρ u v := by
    intro a
    induction a with
    | zero => intro X _; rfl
    | succ m ih =>
      intro X hX
      rw [Function.iterate_succ_apply', ih X hX]
      ext ρ u v
      change deriv (fun r => (u : ℂ) * (p0^[m] X) r u v) ρ = _
      rw [deriv_const_mul (u : ℂ) (hdiff0 _ (contDiff_p0_iter m hX) ρ u v)]
      rw [Function.iterate_succ_apply']; rfl
  have hconst_p0 : ∀ a (c0 : ℂ) (X : ℝ → ℝ → ℝ → ℂ), ContDiff ℝ (∞ : WithTop ℕ∞) (uncurry3 X) →
      p0^[a] (fun (ρ u v : ℝ) => c0 * X ρ u v) = fun (ρ u v : ℝ) => c0 * (p0^[a] X) ρ u v := by
    intro a c0
    induction a with
    | zero => intro X _; rfl
    | succ m ih =>
      intro X hX
      rw [Function.iterate_succ_apply', ih X hX]
      ext ρ u v
      change deriv (fun r => c0 * (p0^[m] X) r u v) ρ = _
      rw [deriv_const_mul c0 (hdiff0 _ (contDiff_p0_iter m hX) ρ u v)]
      rw [Function.iterate_succ_apply']; rfl
  have hadd_p0 : ∀ a (X Y : ℝ → ℝ → ℝ → ℂ),
      ContDiff ℝ (∞ : WithTop ℕ∞) (uncurry3 X) → ContDiff ℝ (∞ : WithTop ℕ∞) (uncurry3 Y) →
      p0^[a] (fun (ρ u v : ℝ) => X ρ u v + Y ρ u v) = fun (ρ u v : ℝ) => (p0^[a] X) ρ u v + (p0^[a] Y) ρ u v := by
    intro a
    induction a with
    | zero => intro X Y _ _; rfl
    | succ m ih =>
      intro X Y hX hY
      rw [Function.iterate_succ_apply', ih X Y hX hY]
      ext ρ u v
      change deriv (fun r => (p0^[m] X) r u v + (p0^[m] Y) r u v) ρ = _
      rw [deriv_fun_add (hdiff0 _ (contDiff_p0_iter m hX) ρ u v) (hdiff0 _ (contDiff_p0_iter m hY) ρ u v)]
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']; rfl
  have hzero_p0 : ∀ n : ℕ, p0^[n] (fun _ _ _ => (0 : ℂ)) = fun _ _ _ => (0 : ℂ) := by
    intro n
    induction n with
    | zero => rfl
    | succ m ihm => rw [Function.iterate_succ_apply', ihm]; ext _ _ _; simp [p0]
  have hp1_shift : ∀ c (X : ℝ → ℝ → ℝ → ℂ), ContDiff ℝ (∞ : WithTop ℕ∞) (uncurry3 X) →
      p2^[c] (p1 X) = p1 (p2^[c] X) := by
    intro c
    induction c with
    | zero => intro X _; rfl
    | succ m ih =>
      intro X hX
      rw [Function.iterate_succ_apply', ih X hX, ← p1_p2_comm (contDiff_p2_iter m hX),
        Function.iterate_succ_apply']
  intro a b c habc ρ hρ u hu v hv
  have huI_cd : ContDiff ℝ (∞ : WithTop ℕ∞) (uncurry3 (fun (ρ u v : ℝ) => (u : ℂ) * I ρ u v)) :=
    (Complex.ofRealCLM.contDiff.comp (contDiff_fst.comp contDiff_snd)).mul hI_cd
  have h1 := hsub_p2 c (p1 F) (fun ρ u v => (u : ℂ) * I ρ u v) (contDiff_p1 hF_cd) huI_cd
  have h2 := hsub_p1 b (p2^[c] (p1 F)) (p2^[c] (fun ρ u v => (u : ℂ) * I ρ u v))
    (contDiff_p2_iter c (contDiff_p1 hF_cd)) (contDiff_p2_iter c huI_cd)
  have h3 := hsub_p0 a (p1^[b] (p2^[c] (p1 F))) (p1^[b] (p2^[c] (fun ρ u v => (u : ℂ) * I ρ u v)))
    (contDiff_p1_iter b (contDiff_p2_iter c (contDiff_p1 hF_cd)))
    (contDiff_p1_iter b (contDiff_p2_iter c huI_cd))
  rw [hD_eq, h1, h2, h3]
  dsimp only
  have hterm1_eq : (p0^[a] (p1^[b] (p2^[c] (p1 F)))) ρ u v =
      (p0^[a] (p1^[b + 1] (p2^[c] F))) ρ u v := by
    rw [hp1_shift c F hF_cd, ← Function.iterate_succ_apply]
  rw [hterm1_eq]
  have hterm1 : ‖(p0^[a] (p1^[b + 1] (p2^[c] F))) ρ u v‖ ≤ M * A ^ (a + b + c + 1) := by
    have h := hF.2 a (b + 1) c (by omega) ρ hρ u hu v hv
    have heq : a + (b + 1) + c = a + b + c + 1 := by omega
    rwa [heq] at h
  have hterm2 : ‖(p0^[a] (p1^[b] (p2^[c] (fun ρ u v => (u : ℂ) * I ρ u v)))) ρ u v‖ ≤
      ((b : ℝ) + 1) * M * A ^ (a + b + c + 2) := by
    rw [hmul_u_p2 c I hI_cd, hmul_u_p1 b (p2^[c] I) (contDiff_p2_iter c hI_cd)]
    have hX_cd : ContDiff ℝ (∞ : WithTop ℕ∞) (uncurry3 (fun ρ u v => (u : ℂ) * (p1^[b] (p2^[c] I)) ρ u v)) :=
      (Complex.ofRealCLM.contDiff.comp (contDiff_fst.comp contDiff_snd)).mul
        (contDiff_p1_iter b (contDiff_p2_iter c hI_cd))
    have hY_cd : ContDiff ℝ (∞ : WithTop ℕ∞) (uncurry3 (fun ρ u v =>
        (b : ℂ) * (if b = 0 then 0 else (p1^[b - 1] (p2^[c] I)) ρ u v))) := by
      by_cases hb0 : b = 0
      · simp [hb0]; exact contDiff_const
      · simp only [hb0, ↓reduceIte]
        exact contDiff_const.mul (contDiff_p1_iter (b - 1) (contDiff_p2_iter c hI_cd))
    rw [hadd_p0 a _ _ hX_cd hY_cd, hmul_u_p0 a _ (contDiff_p1_iter b (contDiff_p2_iter c hI_cd))]
    have hY_norm : ‖(p0^[a] (fun ρ u v =>
        (b : ℂ) * (if b = 0 then 0 else (p1^[b - 1] (p2^[c] I)) ρ u v))) ρ u v‖ ≤
        (b : ℝ) * M * A ^ (a + b + c + 2) := by
      by_cases hb0 : b = 0
      · simp [hb0, hzero_p0 a]
      · simp only [hb0, ↓reduceIte]
        rw [hconst_p0 a (b : ℂ) _ (contDiff_p1_iter (b - 1) (contDiff_p2_iter c hI_cd))]
        rw [norm_mul, Complex.norm_natCast]
        have hb1 := hI_bound a (b - 1) c (by omega) ρ hρ u hu v hv
        have hApow : A ^ (a + (b - 1) + c + 2) ≤ A ^ (a + b + c + 2) :=
          pow_le_pow_right₀ hA (by omega)
        calc
          (b : ℝ) * ‖(p0^[a] (p1^[b - 1] (p2^[c] I))) ρ u v‖
            ≤ (b : ℝ) * (M * A ^ (a + (b - 1) + c + 2)) := mul_le_mul_of_nonneg_left hb1 (Nat.cast_nonneg _)
          _ ≤ (b : ℝ) * (M * A ^ (a + b + c + 2)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hApow hM) (Nat.cast_nonneg _)
          _ = (b : ℝ) * M * A ^ (a + b + c + 2) := by ring
    have hu_abs : |u| ≤ 1 := abs_le.2 ⟨hu.1, hu.2⟩
    have hX_norm : ‖(u : ℂ) * (p0^[a] (p1^[b] (p2^[c] I))) ρ u v‖ ≤ M * A ^ (a + b + c + 2) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hi := hI_bound a b c habc ρ hρ u hu v hv
      calc |u| * ‖(p0^[a] (p1^[b] (p2^[c] I))) ρ u v‖
          ≤ 1 * (M * A ^ (a + b + c + 2)) := mul_le_mul hu_abs hi (norm_nonneg _) zero_le_one
        _ = M * A ^ (a + b + c + 2) := one_mul _
    calc
      ‖(u : ℂ) * (p0^[a] (p1^[b] (p2^[c] I))) ρ u v +
          (p0^[a] (fun ρ u v => (b : ℂ) * (if b = 0 then 0 else (p1^[b - 1] (p2^[c] I)) ρ u v))) ρ u v‖
        ≤ ‖(u : ℂ) * (p0^[a] (p1^[b] (p2^[c] I))) ρ u v‖ +
          ‖(p0^[a] (fun ρ u v => (b : ℂ) * (if b = 0 then 0 else (p1^[b - 1] (p2^[c] I)) ρ u v))) ρ u v‖ :=
          norm_add_le _ _
      _ ≤ M * A ^ (a + b + c + 2) + (b : ℝ) * M * A ^ (a + b + c + 2) := add_le_add hX_norm hY_norm
      _ = ((b : ℝ) + 1) * M * A ^ (a + b + c + 2) := by ring
  have hA1 : A ^ (a + b + c + 1) ≤ A ^ (a + b + c + 2) := pow_le_pow_right₀ hA (by omega)
  have hb_le_N : (b : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : b ≤ N)
  have hpow_split : A ^ (a + b + c + 2) = A ^ 2 * A ^ (a + b + c) := by rw [← pow_add]; congr 1; omega
  calc
    ‖(p0^[a] (p1^[b + 1] (p2^[c] F))) ρ u v -
        (p0^[a] (p1^[b] (p2^[c] (fun ρ u v => (u : ℂ) * I ρ u v)))) ρ u v‖
      ≤ ‖(p0^[a] (p1^[b + 1] (p2^[c] F))) ρ u v‖ +
        ‖(p0^[a] (p1^[b] (p2^[c] (fun ρ u v => (u : ℂ) * I ρ u v)))) ρ u v‖ := norm_sub_le _ _
    _ ≤ M * A ^ (a + b + c + 1) + ((b : ℝ) + 1) * M * A ^ (a + b + c + 2) :=
        add_le_add hterm1 hterm2
    _ ≤ M * A ^ (a + b + c + 2) + ((b : ℝ) + 1) * M * A ^ (a + b + c + 2) :=
        add_le_add (mul_le_mul_of_nonneg_left hA1 hM) le_rfl
    _ = ((b : ℝ) + 2) * M * A ^ (a + b + c + 2) := by ring
    _ ≤ ((N : ℝ) + 3) * M * A ^ (a + b + c + 2) := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hM) (by positivity)
    _ = (((N : ℝ) + 3) * M * A ^ 2) * A ^ (a + b + c) := by rw [hpow_split]; ring

/-! #### A5b. Product Rule, Phase & Mask Box Derivative Bounds, and `H_P` -/

private lemma hasBoxDerivBounds_p0 {N : ℕ} {M A c₀ C₀ : ℝ} {F : ℝ → ℝ → ℝ → ℂ}
    (hF : HasBoxDerivBounds (N + 1) M A c₀ C₀ F) :
    HasBoxDerivBounds N (M * A) A c₀ C₀ (p0 F) := by
  refine ⟨contDiff_p0 hF.1, fun a b c habc ρ hρ u hu v hv => ?_⟩
  have hcomm : p0^[a] (p1^[b] (p2^[c] (p0 F))) = p0^[a + 1] (p1^[b] (p2^[c] F)) := by
    have h1 : ∀ n (X : ℝ → ℝ → ℝ → ℂ), ContDiff ℝ (∞ : WithTop ℕ∞) (uncurry3 X) →
        p2^[n] (p0 X) = p0 (p2^[n] X) := by
      intro n
      induction n with
      | zero => intro X _; rfl
      | succ m ih =>
        intro X hX
        rw [Function.iterate_succ_apply', ih X hX, ← p0_p2_comm (contDiff_p2_iter m hX),
          Function.iterate_succ_apply']
    have h2 : ∀ n (X : ℝ → ℝ → ℝ → ℂ), ContDiff ℝ (∞ : WithTop ℕ∞) (uncurry3 X) →
        p1^[n] (p0 X) = p0 (p1^[n] X) := by
      intro n
      induction n with
      | zero => intro X _; rfl
      | succ m ih =>
        intro X hX
        rw [Function.iterate_succ_apply', ih X hX, ← p0_p1_comm (contDiff_p1_iter m hX),
          Function.iterate_succ_apply']
    rw [h1 c F hF.1, h2 b (p2^[c] F) (contDiff_p2_iter c hF.1), ← Function.iterate_succ_apply]
  rw [hcomm]
  have h := hF.2 (a + 1) b c (by omega) ρ hρ u hu v hv
  have hpow : A ^ (a + 1 + b + c) = A * A ^ (a + b + c) := by
    rw [← pow_succ']; congr 1; omega
  rw [hpow] at h
  linarith

private lemma hasBoxDerivBounds_p1 {N : ℕ} {M A c₀ C₀ : ℝ} {F : ℝ → ℝ → ℝ → ℂ}
    (hF : HasBoxDerivBounds (N + 1) M A c₀ C₀ F) :
    HasBoxDerivBounds N (M * A) A c₀ C₀ (p1 F) := by
  refine ⟨contDiff_p1 hF.1, fun a b c habc ρ hρ u hu v hv => ?_⟩
  have h1 : ∀ n (X : ℝ → ℝ → ℝ → ℂ), ContDiff ℝ (∞ : WithTop ℕ∞) (uncurry3 X) →
      p2^[n] (p1 X) = p1 (p2^[n] X) := by
    intro n
    induction n with
    | zero => intro X _; rfl
    | succ m ih =>
      intro X hX
      rw [Function.iterate_succ_apply', ih X hX, ← p1_p2_comm (contDiff_p2_iter m hX),
        Function.iterate_succ_apply']
  rw [h1 c F hF.1, ← Function.iterate_succ_apply]
  have h := hF.2 a (b + 1) c (by omega) ρ hρ u hu v hv
  have hpow : A ^ (a + (b + 1) + c) = A * A ^ (a + b + c) := by
    rw [← pow_succ']; congr 1; omega
  rw [hpow] at h
  linarith

private lemma hasBoxDerivBounds_p2 {N : ℕ} {M A c₀ C₀ : ℝ} {F : ℝ → ℝ → ℝ → ℂ}
    (hF : HasBoxDerivBounds (N + 1) M A c₀ C₀ F) :
    HasBoxDerivBounds N (M * A) A c₀ C₀ (p2 F) := by
  refine ⟨contDiff_p2 hF.1, fun a b c habc ρ hρ u hu v hv => ?_⟩
  rw [← Function.iterate_succ_apply]
  have h := hF.2 a b (c + 1) (by omega) ρ hρ u hu v hv
  have hpow : A ^ (a + b + (c + 1)) = A * A ^ (a + b + c) := by
    rw [← Nat.add_assoc, pow_succ']
  rw [hpow] at h
  linarith

private lemma add_hasBoxDerivBounds {N : ℕ} {M₁ M₂ A c₀ C₀ : ℝ} {F G : ℝ → ℝ → ℝ → ℂ}
    (hF : HasBoxDerivBounds N M₁ A c₀ C₀ F) (hG : HasBoxDerivBounds N M₂ A c₀ C₀ G) :
    HasBoxDerivBounds N (M₁ + M₂) A c₀ C₀ (fun ρ u v => F ρ u v + G ρ u v) := by
  have hFcd := hF.1; have hGcd := hG.1
  have hdiff0 : ∀ (X : ℝ → ℝ → ℝ → ℂ), ContDiff ℝ (∞ : WithTop ℕ∞) (uncurry3 X) →
      ∀ ρ u v : ℝ, DifferentiableAt ℝ (fun r => X r u v) ρ := fun X hX ρ u v =>
    (hX.comp (contDiff_id.prodMk (contDiff_const.prodMk contDiff_const))).differentiable (by simp) ρ
  have hdiff1 : ∀ (X : ℝ → ℝ → ℝ → ℂ), ContDiff ℝ (∞ : WithTop ℕ∞) (uncurry3 X) →
      ∀ ρ u v : ℝ, DifferentiableAt ℝ (fun x => X ρ x v) u := fun X hX ρ u v =>
    (hX.comp (contDiff_const.prodMk (contDiff_id.prodMk contDiff_const))).differentiable (by simp) u
  have hdiff2 : ∀ (X : ℝ → ℝ → ℝ → ℂ), ContDiff ℝ (∞ : WithTop ℕ∞) (uncurry3 X) →
      ∀ ρ u v : ℝ, DifferentiableAt ℝ (fun y => X ρ u y) v := fun X hX ρ u v =>
    (hX.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))).differentiable (by simp) v
  have hadd2 : ∀ c (X Y : ℝ → ℝ → ℝ → ℂ),
      ContDiff ℝ (∞ : WithTop ℕ∞) (uncurry3 X) → ContDiff ℝ (∞ : WithTop ℕ∞) (uncurry3 Y) →
      p2^[c] (fun ρ u v => X ρ u v + Y ρ u v) = fun ρ u v => (p2^[c] X) ρ u v + (p2^[c] Y) ρ u v := by
    intro c
    induction c with
    | zero => intro X Y _ _; rfl
    | succ m ih =>
      intro X Y hX hY
      rw [Function.iterate_succ_apply', ih X Y hX hY]
      ext ρ u v
      change deriv (fun y => (p2^[m] X) ρ u y + (p2^[m] Y) ρ u y) v = _
      rw [deriv_fun_add (hdiff2 _ (contDiff_p2_iter m hX) ρ u v) (hdiff2 _ (contDiff_p2_iter m hY) ρ u v)]
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']; rfl
  have hadd1 : ∀ b (X Y : ℝ → ℝ → ℝ → ℂ),
      ContDiff ℝ (∞ : WithTop ℕ∞) (uncurry3 X) → ContDiff ℝ (∞ : WithTop ℕ∞) (uncurry3 Y) →
      p1^[b] (fun ρ u v => X ρ u v + Y ρ u v) = fun ρ u v => (p1^[b] X) ρ u v + (p1^[b] Y) ρ u v := by
    intro b
    induction b with
    | zero => intro X Y _ _; rfl
    | succ m ih =>
      intro X Y hX hY
      rw [Function.iterate_succ_apply', ih X Y hX hY]
      ext ρ u v
      change deriv (fun x => (p1^[m] X) ρ x v + (p1^[m] Y) ρ x v) u = _
      rw [deriv_fun_add (hdiff1 _ (contDiff_p1_iter m hX) ρ u v) (hdiff1 _ (contDiff_p1_iter m hY) ρ u v)]
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']; rfl
  have hadd0 : ∀ a (X Y : ℝ → ℝ → ℝ → ℂ),
      ContDiff ℝ (∞ : WithTop ℕ∞) (uncurry3 X) → ContDiff ℝ (∞ : WithTop ℕ∞) (uncurry3 Y) →
      p0^[a] (fun ρ u v => X ρ u v + Y ρ u v) = fun ρ u v => (p0^[a] X) ρ u v + (p0^[a] Y) ρ u v := by
    intro a
    induction a with
    | zero => intro X Y _ _; rfl
    | succ m ih =>
      intro X Y hX hY
      rw [Function.iterate_succ_apply', ih X Y hX hY]
      ext ρ u v
      change deriv (fun r => (p0^[m] X) r u v + (p0^[m] Y) r u v) ρ = _
      rw [deriv_fun_add (hdiff0 _ (contDiff_p0_iter m hX) ρ u v) (hdiff0 _ (contDiff_p0_iter m hY) ρ u v)]
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']; rfl
  refine ⟨hFcd.add hGcd, fun a b c habc ρ hρ u hu v hv => ?_⟩
  rw [hadd2 c F G hFcd hGcd, hadd1 b _ _ (contDiff_p2_iter c hFcd) (contDiff_p2_iter c hGcd),
    hadd0 a _ _ (contDiff_p1_iter b (contDiff_p2_iter c hFcd)) (contDiff_p1_iter b (contDiff_p2_iter c hGcd))]
  dsimp only
  calc
    ‖(p0^[a] (p1^[b] (p2^[c] F))) ρ u v + (p0^[a] (p1^[b] (p2^[c] G))) ρ u v‖
      ≤ ‖(p0^[a] (p1^[b] (p2^[c] F))) ρ u v‖ + ‖(p0^[a] (p1^[b] (p2^[c] G))) ρ u v‖ := norm_add_le _ _
    _ ≤ M₁ * A ^ (a + b + c) + M₂ * A ^ (a + b + c) :=
        add_le_add (hF.2 a b c habc ρ hρ u hu v hv) (hG.2 a b c habc ρ hρ u hu v hv)
    _ = (M₁ + M₂) * A ^ (a + b + c) := by ring

private lemma mul_hasBoxDerivBounds (N : ℕ) :
    ∀ {M₁ M₂ A c₀ C₀ : ℝ} {F G : ℝ → ℝ → ℝ → ℂ},
      0 ≤ M₁ → 0 ≤ M₂ → 0 ≤ A →
      HasBoxDerivBounds N M₁ A c₀ C₀ F → HasBoxDerivBounds N M₂ A c₀ C₀ G →
      HasBoxDerivBounds N ((2 : ℝ) ^ N * M₁ * M₂) A c₀ C₀ (fun ρ u v => F ρ u v * G ρ u v) := by
  induction N with
  | zero =>
    intro M₁ M₂ A c₀ C₀ F G hM₁ _ _ hF hG
    refine ⟨hF.1.mul hG.1, fun a b c habc ρ hρ u hu v hv => ?_⟩
    have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    have hc : c = 0 := by omega
    subst ha; subst hb; subst hc
    simp only [Function.iterate_zero, id_eq, pow_zero, one_mul, norm_mul]
    have h1 := hF.2 0 0 0 le_rfl ρ hρ u hu v hv
    have h2 := hG.2 0 0 0 le_rfl ρ hρ u hu v hv
    simp only [Function.iterate_zero, id_eq, Nat.add_zero, pow_zero, mul_one] at h1 h2
    simpa [mul_one] using mul_le_mul h1 h2 (norm_nonneg _) hM₁
  | succ n ih =>
    intro M₁ M₂ A c₀ C₀ F G hM₁ hM₂ hA hF hG
    have hF_le : HasBoxDerivBounds n M₁ A c₀ C₀ F :=
      ⟨hF.1, fun a b c habc => hF.2 a b c (by omega)⟩
    have hG_le : HasBoxDerivBounds n M₂ A c₀ C₀ G :=
      ⟨hG.1, fun a b c habc => hG.2 a b c (by omega)⟩
    have hdiff0 : ∀ (X : ℝ → ℝ → ℝ → ℂ), ContDiff ℝ (∞ : WithTop ℕ∞) (uncurry3 X) →
        ∀ ρ u v : ℝ, DifferentiableAt ℝ (fun r => X r u v) ρ := fun X hX ρ u v =>
      (hX.comp (contDiff_id.prodMk (contDiff_const.prodMk contDiff_const))).differentiable (by simp) ρ
    have hdiff1 : ∀ (X : ℝ → ℝ → ℝ → ℂ), ContDiff ℝ (∞ : WithTop ℕ∞) (uncurry3 X) →
        ∀ ρ u v : ℝ, DifferentiableAt ℝ (fun x => X ρ x v) u := fun X hX ρ u v =>
      (hX.comp (contDiff_const.prodMk (contDiff_id.prodMk contDiff_const))).differentiable (by simp) u
    have hdiff2 : ∀ (X : ℝ → ℝ → ℝ → ℂ), ContDiff ℝ (∞ : WithTop ℕ∞) (uncurry3 X) →
        ∀ ρ u v : ℝ, DifferentiableAt ℝ (fun y => X ρ u y) v := fun X hX ρ u v =>
      (hX.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))).differentiable (by simp) v
    refine ⟨hF.1.mul hG.1, fun a b c habc ρ hρ u hu v hv => ?_⟩
    cases c with
    | succ c' =>
      have hp2_mul : p2 (fun ρ u v => F ρ u v * G ρ u v) =
          fun ρ u v => p2 F ρ u v * G ρ u v + F ρ u v * p2 G ρ u v := by
        ext r x y
        change deriv (fun z => F r x z * G r x z) y = _
        rw [deriv_fun_mul (hdiff2 F hF.1 r x y) (hdiff2 G hG.1 r x y)]
        rfl
      rw [Function.iterate_succ_apply, hp2_mul]
      have h1 := ih (mul_nonneg hM₁ hA) hM₂ hA (hasBoxDerivBounds_p2 hF) hG_le
      have h2 := ih hM₁ (mul_nonneg hM₂ hA) hA hF_le (hasBoxDerivBounds_p2 hG)
      have hsum := add_hasBoxDerivBounds h1 h2
      have hbd := hsum.2 a b c' (by omega) ρ hρ u hu v hv
      have hcoef : ((2 : ℝ) ^ n * (M₁ * A) * M₂ + (2 : ℝ) ^ n * M₁ * (M₂ * A)) * A ^ (a + b + c') =
          (2 : ℝ) ^ (n + 1) * M₁ * M₂ * A ^ (a + b + (c' + 1)) := by
        have h1' : A ^ (a + b + (c' + 1)) = A * A ^ (a + b + c') := by rw [← Nat.add_assoc, pow_succ']
        rw [h1', pow_succ]; ring
      rwa [hcoef] at hbd
    | zero =>
      cases b with
      | succ b' =>
        have hp1_mul : p1 (fun ρ u v => F ρ u v * G ρ u v) =
            fun ρ u v => p1 F ρ u v * G ρ u v + F ρ u v * p1 G ρ u v := by
          ext r x y
          change deriv (fun z => F r z y * G r z y) x = _
          rw [deriv_fun_mul (hdiff1 F hF.1 r x y) (hdiff1 G hG.1 r x y)]
          rfl
        simp only [Function.iterate_zero, id_eq]
        rw [Function.iterate_succ_apply, hp1_mul]
        have h1 := ih (mul_nonneg hM₁ hA) hM₂ hA (hasBoxDerivBounds_p1 hF) hG_le
        have h2 := ih hM₁ (mul_nonneg hM₂ hA) hA hF_le (hasBoxDerivBounds_p1 hG)
        have hsum := add_hasBoxDerivBounds h1 h2
        have hbd := hsum.2 a b' 0 (by omega) ρ hρ u hu v hv
        simp only [Function.iterate_zero, id_eq] at hbd
        have hcoef : ((2 : ℝ) ^ n * (M₁ * A) * M₂ + (2 : ℝ) ^ n * M₁ * (M₂ * A)) * A ^ (a + b' + 0) =
            (2 : ℝ) ^ (n + 1) * M₁ * M₂ * A ^ (a + (b' + 1) + 0) := by
          have h1' : A ^ (a + (b' + 1) + 0) = A * A ^ (a + b' + 0) := by
            have heq : a + (b' + 1) + 0 = (a + b' + 0) + 1 := by omega
            rw [heq, pow_succ']; simp
          rw [h1', pow_succ]; ring
        rwa [hcoef] at hbd
      | zero =>
        cases a with
        | succ a' =>
          have hp0_mul : p0 (fun ρ u v => F ρ u v * G ρ u v) =
              fun ρ u v => p0 F ρ u v * G ρ u v + F ρ u v * p0 G ρ u v := by
            ext r x y
            change deriv (fun z => F z x y * G z x y) r = _
            rw [deriv_fun_mul (hdiff0 F hF.1 r x y) (hdiff0 G hG.1 r x y)]
            rfl
          simp only [Function.iterate_zero, id_eq]
          rw [Function.iterate_succ_apply, hp0_mul]
          have h1 := ih (mul_nonneg hM₁ hA) hM₂ hA (hasBoxDerivBounds_p0 hF) hG_le
          have h2 := ih hM₁ (mul_nonneg hM₂ hA) hA hF_le (hasBoxDerivBounds_p0 hG)
          have hsum := add_hasBoxDerivBounds h1 h2
          have hbd := hsum.2 a' 0 0 (by omega) ρ hρ u hu v hv
          simp only [Function.iterate_zero, id_eq] at hbd
          have hcoef : ((2 : ℝ) ^ n * (M₁ * A) * M₂ + (2 : ℝ) ^ n * M₁ * (M₂ * A)) * A ^ (a' + 0 + 0) =
              (2 : ℝ) ^ (n + 1) * M₁ * M₂ * A ^ (a' + 1 + 0 + 0) := by
            have h1' : A ^ (a' + 1 + 0 + 0) = A * A ^ (a' + 0 + 0) := by
              have heq : a' + 1 + 0 + 0 = (a' + 0 + 0) + 1 := by omega
              rw [heq, pow_succ']; simp
            rw [h1', pow_succ]; ring
          rwa [hcoef] at hbd
        | zero =>
          simp only [Function.iterate_zero, id_eq, Nat.add_zero, pow_zero, mul_one, norm_mul]
          have h1 := hF.2 0 0 0 (by omega) ρ hρ u hu v hv
          have h2 := hG.2 0 0 0 (by omega) ρ hρ u hu v hv
          simp only [Function.iterate_zero, id_eq, Nat.add_zero, pow_zero, mul_one] at h1 h2
          have hpow1 : (1 : ℝ) ≤ (2 : ℝ) ^ (n + 1) := one_le_pow₀ (by norm_num)
          calc
            ‖F ρ u v‖ * ‖G ρ u v‖ ≤ M₁ * M₂ := mul_le_mul h1 h2 (norm_nonneg _) hM₁
            _ = 1 * (M₁ * M₂) := (one_mul _).symm
            _ ≤ (2 : ℝ) ^ (n + 1) * (M₁ * M₂) :=
                mul_le_mul_of_nonneg_right hpow1 (mul_nonneg hM₁ hM₂)
            _ = (2 : ℝ) ^ (n + 1) * M₁ * M₂ := by ring

private lemma iteratedDeriv_pow_mul_ePhase (a : ℕ) :
    ∀ (k : ℕ) (β ρ C_max : ℝ), 0 ≤ ρ → ρ ≤ C_max → 1 ≤ C_max →
      ‖iteratedDeriv a (fun r : ℝ => (r : ℂ) ^ k * ePhase (β * r)) ρ‖ ≤
        (2 * ((k + a + 1 : ℕ) : ℝ) * (1 + 2 * Real.pi * |β|)) ^ a * C_max ^ k := by
  induction a with
  | zero =>
    intro k β ρ C_max hρ0 hρC _
    simp only [iteratedDeriv_zero, pow_zero, one_mul, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg hρ0, ePhase_norm, mul_one]
    exact pow_le_pow_left₀ hρ0 hρC k
  | succ m ih =>
    intro k β ρ C_max hρ0 hρC hC1
    rw [iteratedDeriv_succ']
    have hderiv_eq : deriv (fun r : ℝ => (r : ℂ) ^ k * ePhase (β * r)) =
        fun r : ℝ => (if k = 0 then (0 : ℂ) else (k : ℂ) * ((r : ℂ) ^ (k - 1) * ePhase (β * r))) +
          (2 * (Real.pi : ℂ) * Complex.I * (β : ℂ)) * ((r : ℂ) ^ k * ePhase (β * r)) := by
      ext r
      have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) ^ k)
          (if k = 0 then 0 else (k : ℂ) * (r : ℂ) ^ (k - 1)) r := by
        cases k with
        | zero => simpa using hasDerivAt_const r (1 : ℂ)
        | succ k' =>
          have h := (Complex.ofRealCLM.hasDerivAt (x := r)).fun_pow (k' + 1)
          simpa [Nat.add_sub_cancel] using h
      have h2 : HasDerivAt (fun t : ℝ => ePhase (β * t))
          ((2 * (Real.pi : ℂ) * Complex.I * (β : ℂ)) * ePhase (β * r)) r := by
        unfold ePhase
        have hlin : HasDerivAt (fun t : ℝ => 2 * (Real.pi : ℂ) * Complex.I * ((β * t : ℝ) : ℂ))
            (2 * (Real.pi : ℂ) * Complex.I * (β : ℂ)) r := by
          have hm : (fun t : ℝ => 2 * (Real.pi : ℂ) * Complex.I * ((β * t : ℝ) : ℂ)) =
              fun t : ℝ => (2 * (Real.pi : ℂ) * Complex.I * (β : ℂ)) * (t : ℂ) := by
            ext t; push_cast; ring
          rw [hm]
          simpa using (Complex.ofRealCLM.hasDerivAt (x := r)).const_mul
            (2 * (Real.pi : ℂ) * Complex.I * (β : ℂ))
        simpa [mul_comm] using hlin.cexp
      have hprod := h1.fun_mul h2
      rw [hprod.deriv]
      cases k <;> simp [mul_assoc, mul_left_comm]
    rw [hderiv_eq]
    have hsm_e : ContDiff ℝ (∞ : WithTop ℕ∞) (fun r : ℝ => ePhase (β * r)) := by
      unfold ePhase
      exact Complex.contDiff_exp.comp (contDiff_const.mul
        (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)))
    have hsm_p : ∀ j : ℕ, ContDiff ℝ (∞ : WithTop ℕ∞) (fun r : ℝ => (r : ℂ) ^ j * ePhase (β * r)) :=
      fun j => (Complex.ofRealCLM.contDiff.pow j).mul hsm_e
    have hsm1 : ContDiff ℝ (∞ : WithTop ℕ∞)
        (fun r : ℝ => if k = 0 then (0 : ℂ) else (k : ℂ) * ((r : ℂ) ^ (k - 1) * ePhase (β * r))) := by
      by_cases hk0 : k = 0
      · simp [hk0]; exact contDiff_const
      · simp only [hk0, ↓reduceIte]; exact contDiff_const.mul (hsm_p (k - 1))
    have hsm2 : ContDiff ℝ (∞ : WithTop ℕ∞)
        (fun r : ℝ => (2 * (Real.pi : ℂ) * Complex.I * (β : ℂ)) * ((r : ℂ) ^ k * ePhase (β * r))) :=
      contDiff_const.mul (hsm_p k)
    have hadd_id : iteratedDeriv m
        (fun r : ℝ => (if k = 0 then (0 : ℂ) else (k : ℂ) * ((r : ℂ) ^ (k - 1) * ePhase (β * r))) +
          (2 * (Real.pi : ℂ) * Complex.I * (β : ℂ)) * ((r : ℂ) ^ k * ePhase (β * r))) ρ =
        iteratedDeriv m (fun r : ℝ => if k = 0 then (0 : ℂ) else (k : ℂ) * ((r : ℂ) ^ (k - 1) * ePhase (β * r))) ρ +
        iteratedDeriv m (fun r : ℝ => (2 * (Real.pi : ℂ) * Complex.I * (β : ℂ)) * ((r : ℂ) ^ k * ePhase (β * r))) ρ :=
      iteratedDeriv_fun_add (hsm1.contDiffAt.of_le (by simp)) (hsm2.contDiffAt.of_le (by simp))
    rw [hadd_id]
    have hconst_id : ∀ (c0 : ℂ) (f : ℝ → ℂ),
        iteratedDeriv m (fun r => c0 * f r) ρ = c0 * iteratedDeriv m f ρ := fun c0 f => by
      simp
    have hterm1 : ‖iteratedDeriv m (fun r : ℝ =>
        if k = 0 then (0 : ℂ) else (k : ℂ) * ((r : ℂ) ^ (k - 1) * ePhase (β * r))) ρ‖ ≤
        (k : ℝ) * (2 * ((k + m + 1 : ℕ) : ℝ) * (1 + 2 * Real.pi * |β|)) ^ m * C_max ^ k := by
      by_cases hk0 : k = 0
      · simp only [hk0, ↓reduceIte, Nat.cast_zero, zero_mul]
        have hz : ∀ (n : ℕ) (x : ℝ), iteratedDeriv n (fun _ : ℝ => (0 : ℂ)) x = 0 := by
          intro n
          induction n with
          | zero => intro x; simp
          | succ n' ihn => intro x; rw [iteratedDeriv_succ, funext ihn]; simp
        rw [hz m ρ, norm_zero]
      · simp only [hk0, ↓reduceIte]
        rw [hconst_id, norm_mul, Complex.norm_natCast]
        have hih := ih (k - 1) β ρ C_max hρ0 hρC hC1
        have hbase_le : (2 * (((k - 1) + m + 1 : ℕ) : ℝ) * (1 + 2 * Real.pi * |β|)) ^ m ≤
            (2 * ((k + m + 1 : ℕ) : ℝ) * (1 + 2 * Real.pi * |β|)) ^ m := by
          refine pow_le_pow_left₀ (by positivity) ?_ m
          have hkle : (((k - 1) + m + 1 : ℕ) : ℝ) ≤ ((k + m + 1 : ℕ) : ℝ) := by
            exact_mod_cast (by omega : k - 1 + m + 1 ≤ k + m + 1)
          have hposβ : 0 ≤ 1 + 2 * Real.pi * |β| := by positivity
          exact mul_le_mul_of_nonneg_right (by linarith) hposβ
        have hCk : C_max ^ (k - 1) ≤ C_max ^ k := pow_le_pow_right₀ hC1 (Nat.sub_le k 1)
        calc
          (k : ℝ) * ‖iteratedDeriv m (fun r : ℝ => (r : ℂ) ^ (k - 1) * ePhase (β * r)) ρ‖
            ≤ (k : ℝ) * ((2 * (((k - 1) + m + 1 : ℕ) : ℝ) * (1 + 2 * Real.pi * |β|)) ^ m * C_max ^ (k - 1)) :=
              mul_le_mul_of_nonneg_left hih (Nat.cast_nonneg _)
          _ ≤ (k : ℝ) * ((2 * ((k + m + 1 : ℕ) : ℝ) * (1 + 2 * Real.pi * |β|)) ^ m * C_max ^ k) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul hbase_le hCk (by positivity) (by positivity)) (Nat.cast_nonneg _)
          _ = (k : ℝ) * (2 * ((k + m + 1 : ℕ) : ℝ) * (1 + 2 * Real.pi * |β|)) ^ m * C_max ^ k := by ring
    have hterm2 : ‖iteratedDeriv m (fun r : ℝ =>
        (2 * (Real.pi : ℂ) * Complex.I * (β : ℂ)) * ((r : ℂ) ^ k * ePhase (β * r))) ρ‖ ≤
        (2 * Real.pi * |β|) * (2 * ((k + m + 1 : ℕ) : ℝ) * (1 + 2 * Real.pi * |β|)) ^ m * C_max ^ k := by
      rw [hconst_id, norm_mul]
      have hcn : ‖(2 * (Real.pi : ℂ) * Complex.I * (β : ℂ))‖ = 2 * Real.pi * |β| := by
        simp [Complex.norm_real, abs_of_pos Real.pi_pos]
      rw [hcn]
      have hih := ih k β ρ C_max hρ0 hρC hC1
      calc
        (2 * Real.pi * |β|) * ‖iteratedDeriv m (fun r : ℝ => (r : ℂ) ^ k * ePhase (β * r)) ρ‖
          ≤ (2 * Real.pi * |β|) * ((2 * ((k + m + 1 : ℕ) : ℝ) * (1 + 2 * Real.pi * |β|)) ^ m * C_max ^ k) :=
            mul_le_mul_of_nonneg_left hih (by positivity)
        _ = (2 * Real.pi * |β|) * (2 * ((k + m + 1 : ℕ) : ℝ) * (1 + 2 * Real.pi * |β|)) ^ m * C_max ^ k := by ring
    have hstep : (k : ℝ) + 2 * Real.pi * |β| ≤ 2 * ((k + (m + 1) + 1 : ℕ) : ℝ) * (1 + 2 * Real.pi * |β|) := by
      have h1 : (k : ℝ) ≤ ((k + (m + 1) + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : k ≤ k + (m + 1) + 1)
      have h2 : (1 : ℝ) ≤ ((k + (m + 1) + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k + (m + 1) + 1)
      have hpb : 0 ≤ 2 * Real.pi * |β| := by positivity
      nlinarith
    have hbase_up : (2 * ((k + m + 1 : ℕ) : ℝ) * (1 + 2 * Real.pi * |β|)) ^ m ≤
        (2 * ((k + (m + 1) + 1 : ℕ) : ℝ) * (1 + 2 * Real.pi * |β|)) ^ m := by
      refine pow_le_pow_left₀ (by positivity) ?_ m
      have hle : ((k + m + 1 : ℕ) : ℝ) ≤ ((k + (m + 1) + 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : k + m + 1 ≤ k + (m + 1) + 1)
      have hposβ : 0 ≤ 1 + 2 * Real.pi * |β| := by positivity
      exact mul_le_mul_of_nonneg_right (by linarith) hposβ
    calc
      ‖_ + _‖ ≤ ‖_‖ + ‖_‖ := norm_add_le _ _
      _ ≤ (k : ℝ) * (2 * ((k + m + 1 : ℕ) : ℝ) * (1 + 2 * Real.pi * |β|)) ^ m * C_max ^ k +
          (2 * Real.pi * |β|) * (2 * ((k + m + 1 : ℕ) : ℝ) * (1 + 2 * Real.pi * |β|)) ^ m * C_max ^ k :=
        add_le_add hterm1 hterm2
      _ = ((k : ℝ) + 2 * Real.pi * |β|) *
          (2 * ((k + m + 1 : ℕ) : ℝ) * (1 + 2 * Real.pi * |β|)) ^ m * C_max ^ k := by ring
      _ ≤ (2 * ((k + (m + 1) + 1 : ℕ) : ℝ) * (1 + 2 * Real.pi * |β|)) *
          (2 * ((k + (m + 1) + 1 : ℕ) : ℝ) * (1 + 2 * Real.pi * |β|)) ^ m * C_max ^ k := by
        refine mul_le_mul_of_nonneg_right
          (mul_le_mul hstep hbase_up (by positivity) (by positivity)) (by positivity)
      _ = (2 * ((k + (m + 1) + 1 : ℕ) : ℝ) * (1 + 2 * Real.pi * |β|)) ^ (m + 1) * C_max ^ k := by
        rw [pow_succ']

private lemma ePhase_lin_hasBoxDerivBounds (c₀ C₀ D Z α₁ α₂ : ℝ)
    (hc₀ : 0 < c₀) (hD : 1 ≤ D) (hZ : 1 ≤ Z)
    (hα₁ : |α₁| ≤ 2 * Z) (hα₂ : |α₂| ≤ 2 * Z) :
    let M_E : ℝ := (44 * (1 + 8 * Real.pi)) ^ 10 * (max C₀ 1) ^ 10
    HasBoxDerivBounds 10 M_E (D + Z) c₀ C₀ (fun ρ u v => ePhase (ρ * (α₁ * u + α₂ * v))) := by
  intro M_E
  let E : ℝ → ℝ → ℝ → ℂ := fun ρ u v => ePhase (ρ * (α₁ * u + α₂ * v))
  have hE_cd : ContDiff ℝ (∞ : WithTop ℕ∞) (uncurry3 E) := by
    unfold uncurry3 E ePhase
    refine Complex.contDiff_exp.comp (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp ?_))
    exact contDiff_fst.mul ((contDiff_const.mul (contDiff_fst.comp contDiff_snd)).add
      (contDiff_const.mul (contDiff_snd.comp contDiff_snd)))
  refine ⟨hE_cd, fun a b c habc ρ hρ u hu v hv => ?_⟩
  have hp2E : ∀ n : ℕ, p2^[n] E = fun (ρ u v : ℝ) =>
      ((2 * (Real.pi : ℂ) * Complex.I * (α₂ : ℂ)) * (ρ : ℂ)) ^ n * E ρ u v := by
    intro n
    induction n with
    | zero => ext ρ u v; simp [E]
    | succ m ih =>
      rw [Function.iterate_succ_apply', ih]
      ext ρ u v
      change deriv (fun y => ((2 * (Real.pi : ℂ) * Complex.I * (α₂ : ℂ)) * (ρ : ℂ)) ^ m *
          ePhase (ρ * (α₁ * u + α₂ * y))) v = _
      have harg : HasDerivAt (fun y : ℝ => 2 * (Real.pi : ℂ) * Complex.I * ((ρ * (α₁ * u + α₂ * y) : ℝ) : ℂ))
          ((2 * (Real.pi : ℂ) * Complex.I * (α₂ : ℂ)) * (ρ : ℂ)) v := by
        have hm : (fun y : ℝ => 2 * (Real.pi : ℂ) * Complex.I * ((ρ * (α₁ * u + α₂ * y) : ℝ) : ℂ)) =
            fun y : ℝ => (2 * (Real.pi : ℂ) * Complex.I * (ρ : ℂ) * (α₁ : ℂ) * (u : ℂ)) +
              ((2 * (Real.pi : ℂ) * Complex.I * (α₂ : ℂ)) * (ρ : ℂ)) * (y : ℂ) := by
          ext y; push_cast; ring
        rw [hm]
        simpa using (hasDerivAt_const v (2 * (Real.pi : ℂ) * Complex.I * (ρ : ℂ) * (α₁ : ℂ) * (u : ℂ))).fun_add
          ((Complex.ofRealCLM.hasDerivAt (x := v)).const_mul
            ((2 * (Real.pi : ℂ) * Complex.I * (α₂ : ℂ)) * (ρ : ℂ)))
      have he : HasDerivAt (fun y : ℝ => ePhase (ρ * (α₁ * u + α₂ * y)))
          (((2 * (Real.pi : ℂ) * Complex.I * (α₂ : ℂ)) * (ρ : ℂ)) * E ρ u v) v := by
        simpa [E, ePhase, mul_comm] using harg.cexp
      rw [(he.const_mul _).deriv, pow_succ]
      ring
  have hp1E : ∀ n : ℕ, p1^[n] (p2^[c] E) = fun (ρ u v : ℝ) =>
      ((2 * (Real.pi : ℂ) * Complex.I * (α₁ : ℂ)) * (ρ : ℂ)) ^ n *
      ((2 * (Real.pi : ℂ) * Complex.I * (α₂ : ℂ)) * (ρ : ℂ)) ^ c * E ρ u v := by
    intro n
    induction n with
    | zero => rw [hp2E c]; ext ρ u v; simp
    | succ m ih =>
      rw [Function.iterate_succ_apply', ih]
      ext ρ u v
      change deriv (fun x => (((2 * (Real.pi : ℂ) * Complex.I * (α₁ : ℂ)) * (ρ : ℂ)) ^ m *
          ((2 * (Real.pi : ℂ) * Complex.I * (α₂ : ℂ)) * (ρ : ℂ)) ^ c) *
          ePhase (ρ * (α₁ * x + α₂ * v))) u = _
      have harg : HasDerivAt (fun x : ℝ => 2 * (Real.pi : ℂ) * Complex.I * ((ρ * (α₁ * x + α₂ * v) : ℝ) : ℂ))
          ((2 * (Real.pi : ℂ) * Complex.I * (α₁ : ℂ)) * (ρ : ℂ)) u := by
        have hm : (fun x : ℝ => 2 * (Real.pi : ℂ) * Complex.I * ((ρ * (α₁ * x + α₂ * v) : ℝ) : ℂ)) =
            fun x : ℝ => ((2 * (Real.pi : ℂ) * Complex.I * (α₁ : ℂ)) * (ρ : ℂ)) * (x : ℂ) +
              (2 * (Real.pi : ℂ) * Complex.I * (ρ : ℂ) * (α₂ : ℂ) * (v : ℂ)) := by
          ext x; push_cast; ring
        rw [hm]
        simpa using ((Complex.ofRealCLM.hasDerivAt (x := u)).const_mul
          ((2 * (Real.pi : ℂ) * Complex.I * (α₁ : ℂ)) * (ρ : ℂ))).fun_add
          (hasDerivAt_const u (2 * (Real.pi : ℂ) * Complex.I * (ρ : ℂ) * (α₂ : ℂ) * (v : ℂ)))
      have he : HasDerivAt (fun x : ℝ => ePhase (ρ * (α₁ * x + α₂ * v)))
          (((2 * (Real.pi : ℂ) * Complex.I * (α₁ : ℂ)) * (ρ : ℂ)) * E ρ u v) u := by
        simpa [E, ePhase, mul_comm] using harg.cexp
      rw [(he.const_mul _).deriv, pow_succ]
      ring
  rw [p0_iter_eq_iteratedDeriv, hp1E b]
  let coeff : ℂ := (2 * (Real.pi : ℂ) * Complex.I * (α₁ : ℂ)) ^ b *
    (2 * (Real.pi : ℂ) * Complex.I * (α₂ : ℂ)) ^ c
  let β : ℝ := α₁ * u + α₂ * v
  have hfn_eq : (fun r : ℝ =>
      ((2 * (Real.pi : ℂ) * Complex.I * (α₁ : ℂ)) * (r : ℂ)) ^ b *
      ((2 * (Real.pi : ℂ) * Complex.I * (α₂ : ℂ)) * (r : ℂ)) ^ c * E r u v) =
      fun r : ℝ => coeff * ((r : ℂ) ^ (b + c) * ePhase (β * r)) := by
    ext r
    dsimp [coeff, β, E]
    rw [mul_pow, mul_pow, mul_comm r (α₁ * u + α₂ * v), pow_add]
    ring
  rw [hfn_eq]
  have hcmul : iteratedDeriv a (fun r : ℝ => coeff * ((r : ℂ) ^ (b + c) * ePhase (β * r))) ρ =
      coeff * iteratedDeriv a (fun r : ℝ => (r : ℂ) ^ (b + c) * ePhase (β * r)) ρ := by
    simp
  rw [hcmul, norm_mul]
  have hρ0 : 0 ≤ ρ := le_trans hc₀.le hρ.1
  have hρC : ρ ≤ max C₀ 1 := le_trans hρ.2 (le_max_left _ _)
  have hC1 : 1 ≤ max C₀ 1 := le_max_right _ _
  have hmain := iteratedDeriv_pow_mul_ePhase a (b + c) β ρ (max C₀ 1) hρ0 hρC hC1
  have hβ_le : |β| ≤ 4 * Z := by
    have hu1 : |u| ≤ 1 := abs_le.2 ⟨hu.1, hu.2⟩
    have hv1 : |v| ≤ 1 := abs_le.2 ⟨hv.1, hv.2⟩
    calc |α₁ * u + α₂ * v| ≤ |α₁ * u| + |α₂ * v| := abs_add_le _ _
      _ = |α₁| * |u| + |α₂| * |v| := by rw [abs_mul, abs_mul]
      _ ≤ (2 * Z) * 1 + (2 * Z) * 1 := add_le_add
          (mul_le_mul hα₁ hu1 (abs_nonneg _) (by linarith))
          (mul_le_mul hα₂ hv1 (abs_nonneg _) (by linarith))
      _ = 4 * Z := by ring
  have hDZ : 1 ≤ D + Z := by linarith
  have hZ_le : Z ≤ D + Z := by linarith
  have hcoeff_le : ‖coeff‖ ≤ (4 * Real.pi) ^ (b + c) * (D + Z) ^ (b + c) := by
    dsimp [coeff]
    rw [norm_mul, norm_pow, norm_pow]
    have hc1 : ‖2 * (Real.pi : ℂ) * Complex.I * (α₁ : ℂ)‖ ≤ 4 * Real.pi * (D + Z) := by
      simp only [norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos Real.pi_pos, Complex.norm_I, mul_one]
      nlinarith [Real.pi_pos]
    have hc2 : ‖2 * (Real.pi : ℂ) * Complex.I * (α₂ : ℂ)‖ ≤ 4 * Real.pi * (D + Z) := by
      simp only [norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos Real.pi_pos, Complex.norm_I, mul_one]
      nlinarith [Real.pi_pos]
    calc
      ‖2 * (Real.pi : ℂ) * Complex.I * (α₁ : ℂ)‖ ^ b *
          ‖2 * (Real.pi : ℂ) * Complex.I * (α₂ : ℂ)‖ ^ c
        ≤ (4 * Real.pi * (D + Z)) ^ b * (4 * Real.pi * (D + Z)) ^ c :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hc1 b)
            (pow_le_pow_left₀ (norm_nonneg _) hc2 c) (by positivity) (by positivity)
      _ = (4 * Real.pi * (D + Z)) ^ (b + c) := (pow_add _ b c).symm
      _ = (4 * Real.pi) ^ (b + c) * (D + Z) ^ (b + c) := mul_pow _ _ _
  have hfac_a : (2 * (((b + c) + a + 1 : ℕ) : ℝ) * (1 + 2 * Real.pi * |β|)) ^ a ≤
      (44 * (1 + 8 * Real.pi)) ^ a * (D + Z) ^ a := by
    have h1 : 2 * (((b + c) + a + 1 : ℕ) : ℝ) ≤ 44 := by
      have : (((b + c) + a + 1 : ℕ) : ℝ) ≤ 11 := by exact_mod_cast (by omega : b + c + a + 1 ≤ 11)
      linarith
    have h2 : 1 + 2 * Real.pi * |β| ≤ (1 + 8 * Real.pi) * (D + Z) := by
      nlinarith [Real.pi_pos]
    have hbase : 2 * (((b + c) + a + 1 : ℕ) : ℝ) * (1 + 2 * Real.pi * |β|) ≤
        (44 * (1 + 8 * Real.pi)) * (D + Z) := by
      calc _ ≤ 44 * ((1 + 8 * Real.pi) * (D + Z)) :=
            mul_le_mul h1 h2 (by positivity) (by norm_num)
        _ = (44 * (1 + 8 * Real.pi)) * (D + Z) := by ring
    calc _ ≤ ((44 * (1 + 8 * Real.pi)) * (D + Z)) ^ a :=
          pow_le_pow_left₀ (by positivity) hbase a
      _ = (44 * (1 + 8 * Real.pi)) ^ a * (D + Z) ^ a := mul_pow _ _ _
  have h4pi_le : (4 * Real.pi) ^ (b + c) ≤ (44 * (1 + 8 * Real.pi)) ^ (b + c) :=
    pow_le_pow_left₀ (by positivity) (by nlinarith [Real.pi_pos]) (b + c)
  have h44_ge1 : (1 : ℝ) ≤ 44 * (1 + 8 * Real.pi) := by nlinarith [Real.pi_pos]
  have hCpow : (max C₀ 1) ^ (b + c) ≤ (max C₀ 1) ^ 10 := pow_le_pow_right₀ hC1 (by omega)
  have h44_pow : (44 * (1 + 8 * Real.pi)) ^ (a + b + c) ≤ (44 * (1 + 8 * Real.pi)) ^ 10 :=
    pow_le_pow_right₀ h44_ge1 habc
  calc
    ‖coeff‖ * ‖iteratedDeriv a (fun r : ℝ => (r : ℂ) ^ (b + c) * ePhase (β * r)) ρ‖
      ≤ ((4 * Real.pi) ^ (b + c) * (D + Z) ^ (b + c)) *
          (((44 * (1 + 8 * Real.pi)) ^ a * (D + Z) ^ a) * (max C₀ 1) ^ (b + c)) := by
        refine mul_le_mul hcoeff_le (hmain.trans (mul_le_mul_of_nonneg_right hfac_a (by positivity)))
          (norm_nonneg _) (by positivity)
    _ ≤ ((44 * (1 + 8 * Real.pi)) ^ (b + c) * (D + Z) ^ (b + c)) *
          (((44 * (1 + 8 * Real.pi)) ^ a * (D + Z) ^ a) * (max C₀ 1) ^ 10) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_right h4pi_le (by positivity))
          (mul_le_mul_of_nonneg_left hCpow (by positivity)) (by positivity) (by positivity)
    _ = (44 * (1 + 8 * Real.pi)) ^ (a + b + c) * (max C₀ 1) ^ 10 * (D + Z) ^ (a + b + c) := by
        have h1 : (44 * (1 + 8 * Real.pi)) ^ (b + c) * (44 * (1 + 8 * Real.pi)) ^ a =
            (44 * (1 + 8 * Real.pi)) ^ (a + b + c) := by rw [← pow_add]; congr 1; omega
        have h2 : (D + Z) ^ (b + c) * (D + Z) ^ a = (D + Z) ^ (a + b + c) := by
          rw [← pow_add]; congr 1; omega
        calc _ = ((44 * (1 + 8 * Real.pi)) ^ (b + c) * (44 * (1 + 8 * Real.pi)) ^ a) *
              (max C₀ 1) ^ 10 * ((D + Z) ^ (b + c) * (D + Z) ^ a) := by ring
          _ = _ := by rw [h1, h2]
    _ ≤ M_E * (D + Z) ^ (a + b + c) := by
        dsimp [M_E]
        refine mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right h44_pow (by positivity)) (by positivity)

private lemma sphereExtend_lin_hasBoxDerivBounds (c₀ C₀ D Z : ℝ) (C_ext : ℕ → ℝ)
    (hC_ext : ∀ j, 0 < C_ext j) (hD : 1 ≤ D) (hZ : 1 ≤ Z)
    (B_ext : Space 3 → ℂ) (hB_cd : ContDiff ℝ (∞ : WithTop ℕ∞) B_ext)
    (hB_bd : ∀ j ≤ 10, ∀ x : Space 3, ‖iteratedFDeriv ℝ j B_ext x‖ ≤ C_ext j * D ^ j)
    (ν w₀ : Space 3) (hν : ‖ν‖ = 1) (hw₀ : ‖w₀‖ = 1) :
    let C_B : ℝ := (Finset.range 11).sup' ⟨0, Finset.mem_range.2 (by norm_num)⟩ C_ext
    HasBoxDerivBounds 10 C_B (D + Z) c₀ C₀ (fun _ u v => B_ext (u • ν + v • w₀)) := by
  intro C_B
  have hC_B_pos : 0 < C_B := lt_of_lt_of_le (hC_ext 0)
    (Finset.le_sup' C_ext (Finset.mem_range.2 (by norm_num)))
  let Lmap : ℝ × ℝ × ℝ → Space 3 := fun q => q.2.1 • ν + q.2.2 • w₀
  have hL_cd : ContDiff ℝ (∞ : WithTop ℕ∞) Lmap :=
    ((contDiff_fst.comp contDiff_snd).smul contDiff_const).add
      ((contDiff_snd.comp contDiff_snd).smul contDiff_const)
  refine ⟨hB_cd.comp hL_cd, ?_⟩
  let sliceB : ∀ k : ℕ, (Fin k → Space 3) → ℝ → ℝ → ℝ → ℂ := fun k m _ u v =>
    iteratedFDeriv ℝ k B_ext (u • ν + v • w₀) m
  have hp2_slice : ∀ k (m : Fin k → Space 3),
      p2 (sliceB k m) = sliceB (k + 1) (Fin.cons w₀ m) := by
    intro k m
    ext ρ u v
    dsimp [p2, sliceB]
    have hpath : HasDerivAt (fun y : ℝ => u • ν + y • w₀) w₀ v := by
      have h1 : HasDerivAt (fun y : ℝ => y • w₀) w₀ v := by
        simpa using (hasDerivAt_id v).smul_const w₀
      simpa using (hasDerivAt_const v (u • ν)).fun_add h1
    have hfd_k := (hB_cd.differentiable_iteratedFDeriv (m := k) (by simp) (u • ν + v • w₀)).hasFDerivAt
    have hcomp := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => Space 3) ℂ m).hasFDerivAt.comp
      (u • ν + v • w₀) hfd_k
    have hd := hcomp.comp_hasDerivAt v hpath
    have hval : (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => Space 3) ℂ m)
        (fderiv ℝ (iteratedFDeriv ℝ k B_ext) (u • ν + v • w₀) w₀) =
        iteratedFDeriv ℝ (k + 1) B_ext (u • ν + v • w₀) (Fin.cons w₀ m) := by
      rw [ContinuousMultilinearMap.apply_apply, iteratedFDeriv_succ_apply_left]
      simp [fderiv_iteratedFDeriv]
    simpa [Function.comp_def, hval] using hd.deriv
  have hp1_slice : ∀ k (m : Fin k → Space 3),
      p1 (sliceB k m) = sliceB (k + 1) (Fin.cons ν m) := by
    intro k m
    ext ρ u v
    dsimp [p1, sliceB]
    have hpath : HasDerivAt (fun x : ℝ => x • ν + v • w₀) ν u := by
      have h1 : HasDerivAt (fun x : ℝ => x • ν) ν u := by
        simpa using (hasDerivAt_id u).smul_const ν
      simpa using h1.fun_add (hasDerivAt_const u (v • w₀))
    have hfd_k := (hB_cd.differentiable_iteratedFDeriv (m := k) (by simp) (u • ν + v • w₀)).hasFDerivAt
    have hcomp := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => Space 3) ℂ m).hasFDerivAt.comp
      (u • ν + v • w₀) hfd_k
    have hd := hcomp.comp_hasDerivAt u hpath
    have hval : (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => Space 3) ℂ m)
        (fderiv ℝ (iteratedFDeriv ℝ k B_ext) (u • ν + v • w₀) ν) =
        iteratedFDeriv ℝ (k + 1) B_ext (u • ν + v • w₀) (Fin.cons ν m) := by
      rw [ContinuousMultilinearMap.apply_apply, iteratedFDeriv_succ_apply_left]
      simp [fderiv_iteratedFDeriv]
    simpa [Function.comp_def, hval] using hd.deriv
  have hunit_iter : ∀ b c : ℕ, ∃ m : Fin (c + b) → Space 3,
      (∀ i, ‖m i‖ = 1) ∧
      p1^[b] (p2^[c] (fun _ u v => B_ext (u • ν + v • w₀))) = sliceB (c + b) m := by
    intro b c
    have hc_ex : ∀ n : ℕ, ∃ m : Fin n → Space 3,
        (∀ i, ‖m i‖ = 1) ∧ p2^[n] (fun _ u v => B_ext (u • ν + v • w₀)) = sliceB n m := by
      intro n
      induction n with
      | zero =>
        refine ⟨Fin.elim0, fun i => i.elim0, ?_⟩
        ext ρ u v; simp [sliceB, iteratedFDeriv_zero_apply]
      | succ k ih =>
        obtain ⟨m, hm, heq⟩ := ih
        refine ⟨Fin.cons w₀ m, fun i => Fin.cases hw₀ hm i, ?_⟩
        rw [Function.iterate_succ_apply', heq, hp2_slice]
    obtain ⟨mc, hmc, heqc⟩ := hc_ex c
    rw [heqc]
    induction b with
    | zero => exact ⟨mc, hmc, rfl⟩
    | succ k ih =>
      obtain ⟨m, hm, heq⟩ := ih
      refine ⟨Fin.cons ν m, fun i => Fin.cases hν hm i, ?_⟩
      rw [Function.iterate_succ_apply', heq, hp1_slice]
      rfl
  intro a b c habc ρ hρ u hu v hv
  obtain ⟨m, hm, heq⟩ := hunit_iter b c
  rw [heq]
  cases a with
  | succ a' =>
    have hp0_zero : p0 (sliceB (c + b) m) = fun _ _ _ => (0 : ℂ) := by
      ext r x y; simp [p0, sliceB]
    have hz : ∀ n : ℕ, p0^[n] (fun _ _ _ => (0 : ℂ)) = fun _ _ _ => (0 : ℂ) := by
      intro n
      induction n with
      | zero => rfl
      | succ k ihk => rw [Function.iterate_succ_apply', ihk]; ext _ _ _; simp [p0]
    rw [Function.iterate_succ_apply, hp0_zero, hz a', norm_zero]
    positivity
  | zero =>
    simp only [Function.iterate_zero, id_eq, zero_add]
    dsimp [sliceB]
    have hop := ContinuousMultilinearMap.le_opNorm (iteratedFDeriv ℝ (c + b) B_ext (u • ν + v • w₀)) m
    have hprod1 : (∏ i : Fin (c + b), ‖m i‖) = 1 := Finset.prod_eq_one fun i _ => hm i
    rw [hprod1, mul_one] at hop
    have hbd := hB_bd (c + b) (by omega) (u • ν + v • w₀)
    have hC_le : C_ext (c + b) ≤ C_B := Finset.le_sup' C_ext (Finset.mem_range.2 (by omega))
    have hD_le : D ^ (c + b) ≤ (D + Z) ^ (c + b) := pow_le_pow_left₀ (by linarith) (by linarith) (c + b)
    have hfin := hop.trans (hbd.trans (mul_le_mul hC_le hD_le (by positivity) hC_B_pos.le))
    exact hfin.trans_eq (by rw [Nat.add_comm c b])

end

end ZeroLossLocalSmoothing.Proofs
