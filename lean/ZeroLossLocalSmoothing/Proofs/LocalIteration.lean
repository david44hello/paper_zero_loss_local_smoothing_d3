-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ZeroLossLocalSmoothing.Proofs.LocalIterationPackets
import all ZeroLossLocalSmoothing.Proofs.LocalIterationPackets
public import ZeroLossLocalSmoothing.Proofs.LocalIterationKernel
import all ZeroLossLocalSmoothing.Proofs.LocalIterationKernel
public import ZeroLossLocalSmoothing.Proofs.Wave2Interfaces
public import ZeroLossLocalSmoothing.Proofs.Exponents
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
public import Mathlib.MeasureTheory.Group.LIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Fourier.FourierTransformDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Topology.Algebra.Monoid

@[expose] public section

open Finset MeasureTheory Set Classical Filter FourierTransform
open scoped ENNReal ContDiff RealInnerProductSpace FourierTransform SchwartzMap

namespace ZeroLossLocalSmoothing.Proofs

noncomputable section

namespace S3Asm3

private def kappaD_a3 (D : ℝ) (v : ℝ × ℝ) : ℝ :=
  (v.1 ^ 2 + v.2 ^ 2) / (1 + Real.sqrt (1 - (v.1 ^ 2 + v.2 ^ 2) / D ^ 2))

private def capOmega_a3 (D : ℝ) (θ e₁ e₂ : Space 3) (v : ℝ × ℝ) : Space 3 :=
  Real.sqrt (1 - (v.1 ^ 2 + v.2 ^ 2) / D ^ 2) • θ + (v.1 / D) • e₁ + (v.2 / D) • e₂

private def chartL_a3 (D : ℝ) (θ : Space 3) (P : Param 3) : Param 3 :=
  ((1 / D) • orthProj θ P.1 + ((1 / D ^ 2) * inner ℝ P.1 θ) • θ, piProj θ P)

private def deltaCoord_a3 (D : ℝ) (θ e₁ e₂ : Space 3) (P P_q : Param 3) (v : ℝ × ℝ) (i : Fin 4) : ℝ :=
  let Q := chartL_a3 D θ (P - P_q)
  match i with
  | 0 => inner ℝ Q.1 θ
  | 1 => inner ℝ Q.1 e₁
  | 2 => inner ℝ Q.1 e₂
  | 3 => -v.1 * inner ℝ Q.1 e₁ - v.2 * inner ℝ Q.1 e₂ + inner ℝ Q.1 θ * kappaD_a3 D v

/-- 1D-slice derivative bound `‖iteratedDeriv k (fun s => capOmega D θ e₁ e₂ (s, c)) s‖ ≤ C_om / D`
for `1 ≤ k ≤ 6`, `D ≥ 10`, `s^2 + c^2 < 9`. -/
private lemma capOmega_slice_deriv_bound
    (hsqrt_bd : ∀ k : ℕ, 1 ≤ k → ∃ C : ℝ, 0 < C ∧
      ∀ (D c s : ℝ), 10 ≤ D → s ^ 2 + c ^ 2 < 9 →
        ContDiffAt ℝ (∞ : WithTop ℕ∞) (fun t => Real.sqrt (1 - (t ^ 2 + c ^ 2) / D ^ 2)) s ∧
        ‖iteratedDeriv k (fun t => Real.sqrt (1 - (t ^ 2 + c ^ 2) / D ^ 2)) s‖ ≤ C / D ^ 2) :
    ∃ C_om : ℝ, 1 ≤ C_om ∧
      ∀ (D c s : ℝ), 10 ≤ D → s ^ 2 + c ^ 2 < 9 →
        ∀ {θ e₁ e₂ : Space 3}, ‖θ‖ = 1 → ‖e₁‖ = 1 → ‖e₂‖ = 1 →
          ContDiffAt ℝ (∞ : WithTop ℕ∞) (fun t => capOmega_a3 D θ e₁ e₂ (t, c)) s ∧
          ∀ k, 1 ≤ k → k ≤ 6 → ‖iteratedDeriv k (fun t => capOmega_a3 D θ e₁ e₂ (t, c)) s‖ ≤ C_om / D := by
  let Cs : ℕ → ℝ := fun k => if h : 1 ≤ k then (hsqrt_bd k h).choose else 1
  have hCs_pos : ∀ k, 0 < Cs k := fun k => by
    dsimp only [Cs]; by_cases h : 1 ≤ k
    · rw [dif_pos h]; exact (hsqrt_bd k h).choose_spec.1
    · rw [dif_neg h]; exact zero_lt_one
  let C_om : ℝ := 2 + ∑ k ∈ Finset.Icc 1 6, Cs k
  have hC_om1 : 1 ≤ C_om := by
    dsimp only [C_om]
    have hsnn : 0 ≤ ∑ k ∈ Finset.Icc 1 6, Cs k := Finset.sum_nonneg fun k _ => (hCs_pos k).le
    linarith
  refine ⟨C_om, hC_om1, fun D c s hD hsc {θ e₁ e₂} hθ he1 he2 => ?_⟩
  have hsqrt_cd : ContDiffAt ℝ (∞ : WithTop ℕ∞) (fun t => Real.sqrt (1 - (t ^ 2 + c ^ 2) / D ^ 2)) s :=
    ((hsqrt_bd 1 le_rfl).choose_spec.2 D c s hD hsc).1
  have hcd_om : ContDiffAt ℝ (∞ : WithTop ℕ∞) (fun t => capOmega_a3 D θ e₁ e₂ (t, c)) s := by
    unfold capOmega_a3
    exact ((hsqrt_cd.smul contDiffAt_const).add ((contDiffAt_id.div_const D).smul contDiffAt_const)).add
      (contDiffAt_const (c := (c / D) • e₂))
  refine ⟨hcd_om, fun k hk1 hk6 => ?_⟩
  -- `iteratedDeriv k (fun t => f t • θ + (t / D) • e₁ + (c / D) • e₂) s`
  -- `= (iteratedDeriv k f s) • θ + (if k = 1 then (1 / D) • e₁ else 0)`!
  let f : ℝ → ℝ := fun t => Real.sqrt (1 - (t ^ 2 + c ^ 2) / D ^ 2)
  let L_θ : ℝ →L[ℝ] Space 3 := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) θ
  have hsmul_iter : ∀ (p : ℕ) (g : ℝ → ℝ),
      ContDiffAt ℝ (∞ : WithTop ℕ∞) g s →
      iteratedDeriv p (fun t => g t • θ) s = (iteratedDeriv p g s) • θ := by
    intro p
    induction p with
    | zero => intro g _; simp [iteratedDeriv_zero]
    | succ p ihp =>
      intro g hg
      conv_lhs => rw [iteratedDeriv_succ']
      conv_rhs => arg 1; rw [iteratedDeriv_succ']
      have hd_ev : deriv (fun t => g t • θ) =ᶠ[nhds s] fun t => deriv g t • θ := by
        refine ((hg.of_le (by simp : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))).eventually (by simp)).mono fun t hgt => ?_
        exact ((hgt.differentiableAt (by simp)).hasDerivAt.smul_const θ).deriv
      have hcd_dg : ContDiffAt ℝ (∞ : WithTop ℕ∞) (deriv g) s := by
        have hfd := hg.fderiv_right (m := (∞ : WithTop ℕ∞)) (by simp)
        have heq : deriv g = fun t => (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)) (fderiv ℝ g t) :=
          funext fun t => by simp
        rw [heq]; exact hfd.continuousLinearMap_comp (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ))
      rw [hd_ev.iteratedDeriv_eq p, ihp (deriv g) hcd_dg]
  have hlin_iter : iteratedDeriv k (fun t : ℝ => (t / D) • e₁ + (c / D) • e₂) s =
      if k = 1 then (1 / D) • e₁ else 0 := by
    have hd1 : deriv (fun t : ℝ => (t / D) • e₁ + (c / D) • e₂) = fun _ => (1 / D) • e₁ := by
      funext t
      have h1 : HasDerivAt (fun x : ℝ => x / D) (1 / D) t := (hasDerivAt_id t).div_const D
      have h2 : HasDerivAt (fun x : ℝ => (x / D) • e₁ + (c / D) • e₂) ((1 / D) • e₁) t := by
        convert (h1.smul_const e₁).fun_add (hasDerivAt_const t ((c / D) • e₂)) using 1
        rw [add_zero]
      exact h2.deriv
    cases k with
    | zero => omega
    | succ m =>
      cases m with
      | zero => rw [iteratedDeriv_one, hd1]; simp
      | succ p =>
        rw [iteratedDeriv_succ', hd1, iteratedDeriv_succ']
        have hd0 : deriv (fun _ : ℝ => (1 / D) • e₁) = (0 : ℝ → Space 3) := funext fun _ => deriv_const _ _
        rw [hd0, iteratedDeriv_const_zero, if_neg (by omega)]
  have hadd_eq : iteratedDeriv k (fun t => capOmega_a3 D θ e₁ e₂ (t, c)) s =
      (iteratedDeriv k f s) • θ + (if k = 1 then (1 / D) • e₁ else 0) := by
    have hsplit : (fun t => capOmega_a3 D θ e₁ e₂ (t, c)) =
        (fun t => f t • θ) + (fun t => (t / D) • e₁ + (c / D) • e₂) := by
      funext t; simp only [Pi.add_apply]; unfold capOmega_a3 f; abel
    rw [hsplit]
    have hcd1 : ContDiffAt ℝ (k : WithTop ℕ∞) (fun t => f t • θ) s :=
      (hsqrt_cd.smul contDiffAt_const).of_le (by simp)
    have hcd2 : ContDiffAt ℝ (k : WithTop ℕ∞) (fun t : ℝ => (t / D) • e₁ + (c / D) • e₂) s :=
      (((contDiff_id.div_const D).smul contDiff_const).add contDiff_const).contDiffAt.of_le le_top
    rw [iteratedDeriv_add hcd1 hcd2, hsmul_iter k f hsqrt_cd, hlin_iter]
  rw [hadd_eq]
  have h1 : ‖(iteratedDeriv k f s) • θ‖ ≤ Cs k / D := by
    rw [norm_smul, hθ, mul_one]
    have hb := (hsqrt_bd k hk1).choose_spec.2 D c s hD hsc
    have hCs_eq : (hsqrt_bd k hk1).choose = Cs k := by dsimp only [Cs]; rw [dif_pos hk1]
    rw [hCs_eq] at hb
    refine hb.2.trans ?_
    have hD_le : D ≤ D ^ 2 := by nlinarith
    exact div_le_div_of_nonneg_left (hCs_pos k).le (by linarith) hD_le
  have h2 : ‖if k = 1 then (1 / D) • e₁ else (0 : Space 3)‖ ≤ 1 / D := by
    split_ifs
    · rw [norm_smul, he1, mul_one, Real.norm_of_nonneg (by positivity)]
    · rw [norm_zero]; positivity
  have hCs_sum : Cs k ≤ ∑ j ∈ Finset.Icc 1 6, Cs j :=
    Finset.single_le_sum (fun j _ => (hCs_pos j).le) (Finset.mem_Icc.mpr ⟨hk1, hk6⟩)
  refine (norm_add_le _ _).trans ?_
  calc ‖iteratedDeriv k f s • θ‖ + ‖if k = 1 then (1 / D) • e₁ else (0 : Space 3)‖ ≤
        Cs k / D + 1 / D := add_le_add h1 h2
    _ = (Cs k + 1) / D := by ring
    _ ≤ C_om / D := div_le_div_of_nonneg_right (by dsimp only [C_om]; linarith) (by linarith)

set_option maxHeartbeats 800000 in
/-- Uniform `C^6` bound for 1D slices of `φ_prev (x - w_P (slice s))` and `b_prev P (capOmega (slice s))`
and `∏ r : Fin m, deltaCoord P P_q (slice s) (σ r)` on `s^2 + c^2 < 6`. -/
private lemma single_point_wave_slice_deriv_bound
    (φ_prev : SchwartzMap ℝ ℂ)
    (C_deriv : ℕ → ℝ) (hC_deriv : ∀ m, 1 ≤ C_deriv m)
    -- Imported proved building blocks:
    (hfaa : ∀ k : ℕ, 1 ≤ k → ∃ K : ℝ, 0 < K ∧
      ∀ {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
        [NormedAddCommGroup F] [NormedSpace ℝ F]
        {f : E → F} {γ : ℝ → E} {s : ℝ},
        ContDiff ℝ (∞ : WithTop ℕ∞) f →
        ContDiffAt ℝ (∞ : WithTop ℕ∞) γ s →
        ∀ {Mf : ℕ → ℝ} {Bγ : ℝ}, (∀ j, 0 ≤ Mf j) → 0 ≤ Bγ →
        (∀ j, 1 ≤ j → j ≤ k → ‖iteratedFDeriv ℝ j f (γ s)‖ ≤ Mf j) →
        (∀ r, 1 ≤ r → r ≤ k → ‖iteratedDeriv r γ s‖ ≤ Bγ) →
        ‖iteratedDeriv k (fun t => f (γ t)) s‖ ≤ K * ∑ j ∈ Finset.Icc 1 k, Mf j * Bγ ^ j)
    {C_om C_kap6 : ℝ} (hC_om : 1 ≤ C_om) (hC_kap6 : 1 ≤ C_kap6)
    (hcap_bd : ∀ (D c s : ℝ), 10 ≤ D → s ^ 2 + c ^ 2 < 9 →
      ∀ {θ e₁ e₂ : Space 3}, ‖θ‖ = 1 → ‖e₁‖ = 1 → ‖e₂‖ = 1 →
        ContDiffAt ℝ (∞ : WithTop ℕ∞) (fun t => capOmega_a3 D θ e₁ e₂ (t, c)) s ∧
        ∀ k, 1 ≤ k → k ≤ 6 → ‖iteratedDeriv k (fun t => capOmega_a3 D θ e₁ e₂ (t, c)) s‖ ≤ C_om / D)
    (hkap_bd6 : ∀ (D c s : ℝ), 10 ≤ D → s ^ 2 + c ^ 2 < 9 →
      ContDiffAt ℝ (∞ : WithTop ℕ∞) (fun t => kappaD_a3 D (t, c)) s ∧
      ∀ k ≤ 6, ‖iteratedDeriv k (fun t => kappaD_a3 D (t, c)) s‖ ≤ C_kap6)
    (hpiProj_eq : ∀ {D : ℝ}, 10 ≤ D → ∀ {θ e₁ e₂ : Space 3},
      ‖θ‖ = 1 → ‖e₁‖ = 1 → ‖e₂‖ = 1 →
      inner ℝ θ e₁ = 0 → inner ℝ θ e₂ = 0 → inner ℝ e₁ e₂ = 0 →
      (∀ y : Space 3, y = inner ℝ y θ • θ + inner ℝ y e₁ • e₁ + inner ℝ y e₂ • e₂) →
      ∀ {v : ℝ × ℝ}, v.1 ^ 2 + v.2 ^ 2 ≤ 9 → ∀ P : Param 3,
        piProj (capOmega_a3 D θ e₁ e₂ v) P =
          (chartL_a3 D θ P).2 + v.1 * inner ℝ (chartL_a3 D θ P).1 e₁ +
          v.2 * inner ℝ (chartL_a3 D θ P).1 e₂ - inner ℝ (chartL_a3 D θ P).1 θ * kappaD_a3 D v) :
    ∃ C_pt : ℝ, 1 ≤ C_pt ∧
      ∀ {D_prev Z_prev D_next : ℝ}, 1 ≤ D_prev → D_prev ≤ Z_prev → 10 ≤ D_next → Z_prev ≤ D_next →
        ∀ {θ e₁ e₂ : Space 3}, ‖θ‖ = 1 → ‖e₁‖ = 1 → ‖e₂‖ = 1 →
          inner ℝ θ e₁ = 0 → inner ℝ θ e₂ = 0 → inner ℝ e₁ e₂ = 0 →
          (∀ y : Space 3, y = inner ℝ y θ • θ + inner ℝ y e₁ • e₁ + inner ℝ y e₂ • e₂) →
          ∀ {b_prev : Space 3 → ℂ}, ContDiff ℝ (∞ : WithTop ℕ∞) b_prev →
            (∀ u, ‖b_prev u‖ ≤ 1) →
            (∀ m ≤ 6, ∀ u, ‖iteratedFDeriv ℝ m b_prev u‖ ≤ C_deriv m * D_prev ^ m) →
            ∀ {P P_q : Param 3}, ‖(P - P_q).1‖ ≤ 2 * Z_prev →
              ∀ (c s : ℝ), s ^ 2 + c ^ 2 < 6 → ∀ (x : ℝ) (m : ℕ), m < 5 → ∀ (σ : Fin m → Fin 4),
                ContDiffAt ℝ (∞ : WithTop ℕ∞)
                  (fun t => b_prev (capOmega_a3 D_next θ e₁ e₂ (t, c)) *
                    ((∏ r : Fin m, deltaCoord_a3 D_next θ e₁ e₂ P P_q (t, c) (σ r) : ℝ) : ℂ) *
                    φ_prev (x - piProj (capOmega_a3 D_next θ e₁ e₂ (t, c)) (P - P_q))) s ∧
                ∀ k ≤ 6, 1 ≤ k ∨ 1 ≤ m →
                  ‖iteratedDeriv k
                    (fun t => b_prev (capOmega_a3 D_next θ e₁ e₂ (t, c)) *
                      ((∏ r : Fin m, deltaCoord_a3 D_next θ e₁ e₂ P P_q (t, c) (σ r) : ℝ) : ℂ) *
                      φ_prev (x - piProj (capOmega_a3 D_next θ e₁ e₂ (t, c)) (P - P_q))) s‖ ≤
                    C_pt * (Z_prev / D_next) * (1 + |x - piProj θ (P - P_q)|) ^ (-(12 : ℝ)) := by
  -- Extract Schwartz decay of `φ_prev` for derivatives `j = 0..6`
  have hφ_dec : ∀ j : ℕ, ∃ C : ℝ, 1 ≤ C ∧ ∀ t : ℝ, ‖iteratedFDeriv ℝ j (fun u => φ_prev u) t‖ ≤ C * (1 + |t|) ^ (-(12 : ℝ)) := by
    intro j
    obtain ⟨C0, hC0⟩ := φ_prev.decay' 0 j
    obtain ⟨C12, hC12⟩ := φ_prev.decay' 12 j
    let M : ℝ := max 1 (2 ^ (12 : ℕ) * (max 0 C0 + max 0 C12))
    refine ⟨M, le_max_left _ _, fun t => ?_⟩
    have hpos : 0 < (1 + |t|) ^ 12 := by positivity
    rw [show (1 + |t|) ^ (-(12 : ℝ)) = ((1 + |t|) ^ 12)⁻¹ by
      rw [Real.rpow_neg (by linarith [abs_nonneg t]), ← Real.rpow_natCast]; norm_num]
    rw [← div_eq_mul_inv, le_div_iff₀ hpos]
    have hpow : (1 + |t|) ^ 12 ≤ 2 ^ 12 * (1 + |t| ^ 12) := by
      rcases le_or_gt |t| 1 with hle | hgt
      · have h1 : (1 + |t|) ^ 12 ≤ 2 ^ 12 := pow_le_pow_left₀ (by linarith [abs_nonneg t]) (by linarith) 12
        nlinarith [pow_nonneg (abs_nonneg t) 12]
      · have h1 : (1 + |t|) ^ 12 ≤ (2 * |t|) ^ 12 := pow_le_pow_left₀ (by linarith [abs_nonneg t]) (by linarith) 12
        rw [mul_pow] at h1; linarith
    have hb0 : ‖iteratedFDeriv ℝ j (fun u => φ_prev u) t‖ ≤ max 0 C0 := by
      have := hC0 t; rw [pow_zero, one_mul] at this; exact this.trans (le_max_right _ _)
    have hb12 : |t| ^ 12 * ‖iteratedFDeriv ℝ j (fun u => φ_prev u) t‖ ≤ max 0 C12 := by
      have := hC12 t; rw [Real.norm_eq_abs] at this; exact this.trans (le_max_right _ _)
    calc ‖iteratedFDeriv ℝ j (fun u => φ_prev u) t‖ * (1 + |t|) ^ 12 ≤
          ‖iteratedFDeriv ℝ j (fun u => φ_prev u) t‖ * (2 ^ 12 * (1 + |t| ^ 12)) :=
        mul_le_mul_of_nonneg_left hpow (norm_nonneg _)
      _ = 2 ^ 12 * (‖iteratedFDeriv ℝ j (fun u => φ_prev u) t‖ + |t| ^ 12 * ‖iteratedFDeriv ℝ j (fun u => φ_prev u) t‖) := by ring
      _ ≤ 2 ^ 12 * (max 0 C0 + max 0 C12) := mul_le_mul_of_nonneg_left (add_le_add hb0 hb12) (by positivity)
      _ ≤ M := le_max_right _ _
  choose Cφ hCφ1 hCφ using hφ_dec
  let K_faa : ℕ → ℝ := fun k => if h : 1 ≤ k then (hfaa k h).choose else 1
  have hK_faa_pos : ∀ k, 0 < K_faa k := fun k => by
    dsimp only [K_faa]; by_cases h : 1 ≤ k
    · rw [dif_pos h]; exact (hfaa k h).choose_spec.1
    · rw [dif_neg h]; exact zero_lt_one
  let K_f : ℝ := 1 + ∑ k ∈ Finset.Icc 1 6, K_faa k
  let M_Cd : ℝ := 1 + ∑ j ∈ Finset.Icc 1 6, C_deriv j
  let M_Cφ : ℝ := 1 + ∑ j ∈ Finset.range 7, Cφ j
  -- Elementary constants for each of the 3 factors: `b_prev ∘ capOmega`, `∏ Δ`, and `φ_prev (x - w_P)`!
  let B_om_fac : ℝ := 6 * K_f * M_Cd * C_om ^ 6
  let B_w_fac : ℝ := 2 * (3 + C_kap6)
  let B_phi_shift : ℝ := (1 + 2 * (6 + C_kap6)) ^ 12
  let B_phi_fac : ℝ := 6 * K_f * M_Cφ * B_w_fac ^ 6 * B_phi_shift
  let B_delta_one : ℝ := 2 * (3 + 3 + C_kap6)
  let B_delta_prod : ℝ := (64 : ℝ) ^ 4 * (max 1 B_delta_one) ^ 4
  let C_pt : ℝ := max 1 (64 * 64 * (max 1 B_om_fac) * B_delta_prod * (max (M_Cφ * B_phi_shift) B_phi_fac))
  refine ⟨C_pt, le_max_left _ _, fun {D_prev Z_prev D_next} hDp1 hDpZ hDn10 hZDn
      {θ e₁ e₂} hθ he1 he2 hθ1 hθ2 h12 hframe {b_prev} hb_cd hb_norm hb_deriv {P P_q} hPPq c s hsc x m hm σ => ?_⟩
  have hQ1_norm : ‖(chartL_a3 D_next θ (P - P_q)).1‖ ≤ 2 * (Z_prev / D_next) := by
    have hθ_sq : inner ℝ θ θ = 1 := by rw [real_inner_self_eq_norm_sq, hθ, one_pow]
    have horth_pyth : ‖orthProj θ (P - P_q).1‖ ^ 2 + (inner ℝ (P - P_q).1 θ) ^ 2 = ‖(P - P_q).1‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, orthProj]
      simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real, hθ_sq]
      rw [real_inner_comm θ (P - P_q).1]; ring
    have hsq : ‖(chartL_a3 D_next θ (P - P_q)).1‖ ^ 2 =
        (1 / D_next) ^ 2 * ‖orthProj θ (P - P_q).1‖ ^ 2 + ((1 / D_next ^ 2) * inner ℝ (P - P_q).1 θ) ^ 2 := by
      dsimp only [chartL_a3]
      have horth : inner ℝ (orthProj θ (P - P_q).1) θ = 0 := by
        rw [orthProj, inner_sub_left, inner_smul_left, RCLike.conj_to_real, hθ_sq, mul_one, sub_self]
      have horth' : inner ℝ θ (orthProj θ (P - P_q).1) = 0 := by rw [real_inner_comm]; exact horth
      rw [← real_inner_self_eq_norm_sq]
      simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real, horth, horth', hθ_sq, real_inner_self_eq_norm_sq]
      ring
    have hD2_ge : D_next ≤ D_next ^ 2 := by nlinarith
    have h1 : ‖(chartL_a3 D_next θ (P - P_q)).1‖ ^ 2 ≤ (1 / D_next) ^ 2 * ‖(P - P_q).1‖ ^ 2 := by
      have hinv_le : (1 / D_next ^ 2) ^ 2 ≤ (1 / D_next) ^ 2 := by
        have h1' : 1 / D_next ^ 2 ≤ 1 / D_next := div_le_div_of_nonneg_left zero_le_one (by linarith) hD2_ge
        exact pow_le_pow_left₀ (by positivity) h1' 2
      rw [hsq, mul_pow]
      nlinarith [sq_nonneg (inner ℝ (P - P_q).1 θ), horth_pyth]
    have h2 : ‖(chartL_a3 D_next θ (P - P_q)).1‖ ≤ (1 / D_next) * ‖(P - P_q).1‖ := by
      have : ‖(chartL_a3 D_next θ (P - P_q)).1‖ ^ 2 ≤ ((1 / D_next) * ‖(P - P_q).1‖) ^ 2 := by
        rw [mul_pow]; exact h1
      nlinarith [norm_nonneg (chartL_a3 D_next θ (P - P_q)).1, mul_nonneg (show (0:ℝ) ≤ 1 / D_next by positivity) (norm_nonneg (P - P_q).1)]
    calc ‖(chartL_a3 D_next θ (P - P_q)).1‖ ≤ (1 / D_next) * (2 * Z_prev) :=
          h2.trans (mul_le_mul_of_nonneg_left hPPq (by positivity))
      _ = 2 * (Z_prev / D_next) := by ring
  -- Inner products of `Q.1` with `θ, e₁, e₂` are all `≤ 2 * (Z_prev / D_next)`!
  let Q := chartL_a3 D_next θ (P - P_q)
  have hqθ : |inner ℝ Q.1 θ| ≤ 2 * (Z_prev / D_next) :=
    (abs_real_inner_le_norm _ _).trans (by rw [hθ, mul_one]; exact hQ1_norm)
  have hq1 : |inner ℝ Q.1 e₁| ≤ 2 * (Z_prev / D_next) :=
    (abs_real_inner_le_norm _ _).trans (by rw [he1, mul_one]; exact hQ1_norm)
  have hq2 : |inner ℝ Q.1 e₂| ≤ 2 * (Z_prev / D_next) :=
    (abs_real_inner_le_norm _ _).trans (by rw [he2, mul_one]; exact hQ1_norm)
  have hZD_le1 : Z_prev / D_next ≤ 1 := (div_le_one (by linarith)).mpr hZDn
  have hZD_nn : 0 ≤ Z_prev / D_next := div_nonneg (by linarith) (by linarith)
  -- Smoothness at `s` of the three factors
  have hcap_s := hcap_bd D_next c s hDn10 (by linarith) hθ he1 he2
  have hkap_s := hkap_bd6 D_next c s hDn10 (by linarith)
  have hcd_b : ContDiffAt ℝ (∞ : WithTop ℕ∞) (fun t => b_prev (capOmega_a3 D_next θ e₁ e₂ (t, c))) s :=
    hb_cd.contDiffAt.comp s hcap_s.1
  have hcd_Δi : ∀ i : Fin 4, ContDiffAt ℝ (∞ : WithTop ℕ∞) (fun t => deltaCoord_a3 D_next θ e₁ e₂ P P_q (t, c) i) s := by
    intro i; fin_cases i
    · exact contDiffAt_const
    · exact contDiffAt_const
    · exact contDiffAt_const
    · change ContDiffAt ℝ (∞ : WithTop ℕ∞)
        (fun t => -t * inner ℝ Q.1 e₁ - c * inner ℝ Q.1 e₂ + inner ℝ Q.1 θ * kappaD_a3 D_next (t, c)) s
      exact ((contDiffAt_id.neg.mul contDiffAt_const).sub contDiffAt_const).add (contDiffAt_const.mul hkap_s.1)
  have hcd_Δprod : ContDiffAt ℝ (∞ : WithTop ℕ∞)
      (fun t => ((∏ r : Fin m, deltaCoord_a3 D_next θ e₁ e₂ P P_q (t, c) (σ r) : ℝ) : ℂ)) s := by
    have hprod_R : ContDiffAt ℝ (∞ : WithTop ℕ∞) (fun t => ∏ r : Fin m, deltaCoord_a3 D_next θ e₁ e₂ P P_q (t, c) (σ r)) s := by
      have hgen : ∀ (S : Finset (Fin m)),
          ContDiffAt ℝ (∞ : WithTop ℕ∞) (fun t => ∏ r ∈ S, deltaCoord_a3 D_next θ e₁ e₂ P P_q (t, c) (σ r)) s := by
        intro S; induction S using Finset.induction_on with
        | empty => simpa using contDiffAt_const
        | insert r S hr ih =>
          have hrew : (fun t => ∏ j ∈ insert r S, deltaCoord_a3 D_next θ e₁ e₂ P P_q (t, c) (σ j)) =
              fun t => deltaCoord_a3 D_next θ e₁ e₂ P P_q (t, c) (σ r) *
                ∏ j ∈ S, deltaCoord_a3 D_next θ e₁ e₂ P P_q (t, c) (σ j) := funext fun t => Finset.prod_insert hr
          rw [hrew]; exact (hcd_Δi (σ r)).mul ih
      exact hgen Finset.univ
    exact Complex.ofRealCLM.contDiff.contDiffAt.comp s hprod_R
  have hcd_w : ContDiffAt ℝ (∞ : WithTop ℕ∞) (fun t => x - piProj (capOmega_a3 D_next θ e₁ e₂ (t, c)) (P - P_q)) s := by
    unfold piProj
    exact contDiffAt_const.sub (contDiffAt_const.add ((innerSL ℝ (P - P_q).1).contDiff.contDiffAt.comp s hcap_s.1))
  have hcd_φ : ContDiffAt ℝ (∞ : WithTop ℕ∞) (fun t => φ_prev (x - piProj (capOmega_a3 D_next θ e₁ e₂ (t, c)) (P - P_q))) s :=
    φ_prev.smooth'.contDiffAt.comp s hcd_w
  refine ⟨(hcd_b.mul hcd_Δprod).mul hcd_φ, fun k hk hkm => ?_⟩
  -- Factor 1 (`b_prev ∘ capOmega`): `‖iteratedDeriv j‖ ≤ 1` for `j = 0`, `≤ B_om_fac * (Z_prev / D_next)` for `1 ≤ j ≤ 6`!
  have hbd_b : ∀ j ≤ 6, ‖iteratedDeriv j (fun t => b_prev (capOmega_a3 D_next θ e₁ e₂ (t, c))) s‖ ≤
      if j = 0 then 1 else B_om_fac * (Z_prev / D_next) := by
    intro j hj
    cases j with
    | zero => simpa [iteratedDeriv_zero] using hb_norm _
    | succ j =>
      simp only [Nat.succ_ne_zero, ite_false]
      have h1 := (hfaa (j + 1) (by omega)).choose_spec.2 (E := Space 3) (F := ℂ) hb_cd hcap_s.1
        (Mf := fun l => C_deriv l * D_prev ^ l) (Bγ := C_om / D_next)
        (fun l => mul_nonneg (by linarith [hC_deriv l]) (pow_nonneg (by linarith) l)) (by positivity)
        (fun l _ hl => hb_deriv l (by omega) _)
        (fun r hr1 hr => hcap_s.2 r hr1 (by omega))
      have hK_eq : (hfaa (j + 1) (by omega)).choose = K_faa (j + 1) := by
        dsimp only [K_faa]; rw [dif_pos (by omega)]
      rw [hK_eq] at h1
      have hK_le : K_faa (j + 1) ≤ K_f := by
        dsimp only [K_f]
        have hmem : j + 1 ∈ Finset.Icc 1 6 := Finset.mem_Icc.mpr ⟨by omega, hj⟩
        have hle := Finset.single_le_sum (s := Finset.Icc 1 6) (f := K_faa) (fun l _ => (hK_faa_pos l).le) hmem
        linarith
      have hM_Cd_nn : 0 ≤ M_Cd := by
        dsimp only [M_Cd]
        have hsnn : 0 ≤ ∑ r ∈ Finset.Icc 1 6, C_deriv r := Finset.sum_nonneg fun r _ => by linarith [hC_deriv r]
        linarith
      have hsum_le : ∑ l ∈ Finset.Icc 1 (j + 1), C_deriv l * D_prev ^ l * (C_om / D_next) ^ l ≤
          6 * M_Cd * C_om ^ 6 * (Z_prev / D_next) := by
        have hterm : ∀ l ∈ Finset.Icc 1 (j + 1),
            C_deriv l * D_prev ^ l * (C_om / D_next) ^ l ≤ M_Cd * C_om ^ 6 * (Z_prev / D_next) := by
          intro l hl
          rw [Finset.mem_Icc] at hl
          have hCl : C_deriv l ≤ M_Cd := by
            dsimp only [M_Cd]
            have hmem : l ∈ Finset.Icc 1 6 := Finset.mem_Icc.mpr ⟨hl.1, by omega⟩
            have hle := Finset.single_le_sum (s := Finset.Icc 1 6) (f := C_deriv) (fun r _ => by linarith [hC_deriv r]) hmem
            linarith
          have hCom_l : C_om ^ l ≤ C_om ^ 6 := pow_le_pow_right₀ hC_om (by omega)
          have hrat : (D_prev / D_next) ^ l ≤ Z_prev / D_next := by
            have h1' : D_prev / D_next ≤ Z_prev / D_next := div_le_div_of_nonneg_right hDpZ (by linarith)
            have h2' : (D_prev / D_next) ^ l ≤ (Z_prev / D_next) ^ l := pow_le_pow_left₀ (by positivity) h1' l
            have h3' : (Z_prev / D_next) ^ l ≤ (Z_prev / D_next) ^ 1 := pow_le_pow_of_le_one hZD_nn hZD_le1 hl.1
            simpa using h2'.trans h3'
          calc C_deriv l * D_prev ^ l * (C_om / D_next) ^ l =
                C_deriv l * C_om ^ l * (D_prev / D_next) ^ l := by rw [div_pow, div_pow]; ring
            _ ≤ M_Cd * C_om ^ 6 * (Z_prev / D_next) :=
                mul_le_mul (mul_le_mul hCl hCom_l (by positivity) hM_Cd_nn) hrat (by positivity) (by positivity)
        calc ∑ l ∈ Finset.Icc 1 (j + 1), C_deriv l * D_prev ^ l * (C_om / D_next) ^ l ≤
              ∑ _l ∈ Finset.Icc 1 (j + 1), (M_Cd * C_om ^ 6 * (Z_prev / D_next)) := Finset.sum_le_sum hterm
          _ = ((j + 1 : ℕ) : ℝ) * (M_Cd * C_om ^ 6 * (Z_prev / D_next)) := by
              rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
          _ ≤ 6 * (M_Cd * C_om ^ 6 * (Z_prev / D_next)) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hj) (by positivity)
          _ = 6 * M_Cd * C_om ^ 6 * (Z_prev / D_next) := by ring
      have hK_nn : 0 ≤ K_f := by
        dsimp only [K_f]
        have hsnn : 0 ≤ ∑ l ∈ Finset.Icc 1 6, K_faa l := Finset.sum_nonneg fun l _ => (hK_faa_pos l).le
        linarith
      refine h1.trans ?_
      calc K_faa (j + 1) * ∑ l ∈ Finset.Icc 1 (j + 1), C_deriv l * D_prev ^ l * (C_om / D_next) ^ l ≤
            K_f * (6 * M_Cd * C_om ^ 6 * (Z_prev / D_next)) :=
          mul_le_mul hK_le hsum_le (Finset.sum_nonneg fun l _ => by have := hC_deriv l; positivity) hK_nn
        _ = B_om_fac * (Z_prev / D_next) := by dsimp only [B_om_fac]; ring
  -- Factor 2 (`∏ r : Fin m, deltaCoord`): `1` for `m = 0` (`j = 0`, `0` for `j ≥ 1`), and `≤ B_delta_prod * (Z_prev / D_next)` for `m ≥ 1`!
  have hs_abs : |s| ≤ 3 := by
    have : |s| ^ 2 ≤ 3 ^ 2 := by rw [sq_abs]; nlinarith [sq_nonneg c]
    nlinarith [abs_nonneg s]
  have hc_abs : |c| ≤ 3 := by
    have : |c| ^ 2 ≤ 3 ^ 2 := by rw [sq_abs]; nlinarith [sq_nonneg s]
    nlinarith [abs_nonneg c]
  have hbd_Δi : ∀ (i : Fin 4) (j : ℕ), j ≤ 6 →
      ‖iteratedDeriv j (fun t => deltaCoord_a3 D_next θ e₁ e₂ P P_q (t, c) i) s‖ ≤
        B_delta_one * (Z_prev / D_next) := by
    intro i j hj
    have hconst_bd : ∀ (val : ℝ), |val| ≤ 2 * (Z_prev / D_next) →
        ‖iteratedDeriv j (fun _ : ℝ => val) s‖ ≤ B_delta_one * (Z_prev / D_next) := by
      intro val hval
      cases j with
      | zero =>
        simp only [iteratedDeriv_zero, Real.norm_eq_abs]
        exact hval.trans (mul_le_mul_of_nonneg_right (by dsimp only [B_delta_one]; linarith [hC_kap6]) hZD_nn)
      | succ p =>
        rw [iteratedDeriv_succ']
        have hd0 : deriv (fun _ : ℝ => val) = (0 : ℝ → ℝ) := funext fun _ => deriv_const _ _
        rw [hd0, iteratedDeriv_const_zero, norm_zero]
        dsimp only [B_delta_one]; linarith [hC_kap6, mul_nonneg (show (0 : ℝ) ≤ 2 * (3 + 3 + C_kap6) by linarith [hC_kap6]) hZD_nn]
    fin_cases i
    · exact hconst_bd (inner ℝ Q.1 θ) hqθ
    · exact hconst_bd (inner ℝ Q.1 e₁) hq1
    · exact hconst_bd (inner ℝ Q.1 e₂) hq2
    · -- `deltaCoord ... 3 = (-t * q1 - c * q2) + qθ * kappaD (t, c)`
      change ‖iteratedDeriv j (fun t => deltaCoord_a3 D_next θ e₁ e₂ P P_q (t, c) 3) s‖ ≤ _
      have hrew : (fun t => deltaCoord_a3 D_next θ e₁ e₂ P P_q (t, c) 3) =
          (fun t => -t * inner ℝ Q.1 e₁ - c * inner ℝ Q.1 e₂) +
          (fun t => inner ℝ Q.1 θ * kappaD_a3 D_next (t, c)) := rfl
      rw [hrew]
      have hcd1 : ContDiffAt ℝ (j : WithTop ℕ∞) (fun t => -t * inner ℝ Q.1 e₁ - c * inner ℝ Q.1 e₂) s :=
        ((contDiff_id.neg.mul contDiff_const).sub contDiff_const).contDiffAt.of_le le_top
      have hcd2 : ContDiffAt ℝ (j : WithTop ℕ∞) (fun t => inner ℝ Q.1 θ * kappaD_a3 D_next (t, c)) s :=
        (contDiffAt_const.mul hkap_s.1).of_le (by simp)
      rw [iteratedDeriv_add hcd1 hcd2, iteratedDeriv_const_mul_field]
      have hlin_bd : ‖iteratedDeriv j (fun t => -t * inner ℝ Q.1 e₁ - c * inner ℝ Q.1 e₂) s‖ ≤
          2 * (3 + 3) * (Z_prev / D_next) := by
        have hd1 : deriv (fun t => -t * inner ℝ Q.1 e₁ - c * inner ℝ Q.1 e₂) = fun _ => -inner ℝ Q.1 e₁ := by
          funext t
          have h1 : HasDerivAt (fun u : ℝ => -u * inner ℝ Q.1 e₁ - c * inner ℝ Q.1 e₂)
              (-1 * inner ℝ Q.1 e₁ - 0) t :=
            (((hasDerivAt_id t).neg).mul_const _).fun_sub (hasDerivAt_const t _)
          rw [h1.deriv]; ring
        match j with
        | 0 =>
          simp only [iteratedDeriv_zero, Real.norm_eq_abs]
          have h1 : |-s * inner ℝ Q.1 e₁| ≤ 3 * (2 * (Z_prev / D_next)) := by
            rw [abs_mul, abs_neg]; exact mul_le_mul hs_abs hq1 (abs_nonneg _) (by norm_num)
          have h2 : |c * inner ℝ Q.1 e₂| ≤ 3 * (2 * (Z_prev / D_next)) := by
            rw [abs_mul]; exact mul_le_mul hc_abs hq2 (abs_nonneg _) (by norm_num)
          linarith [abs_sub (-s * inner ℝ Q.1 e₁) (c * inner ℝ Q.1 e₂)]
        | 1 =>
          rw [iteratedDeriv_one, hd1, Real.norm_eq_abs, abs_neg]; linarith [hq1, hZD_nn]
        | p + 2 =>
          rw [iteratedDeriv_succ', hd1, iteratedDeriv_succ']
          have hd0 : deriv (fun _ : ℝ => -inner ℝ Q.1 e₁) = (0 : ℝ → ℝ) := funext fun _ => deriv_const _ _
          rw [hd0, iteratedDeriv_const_zero, norm_zero]; positivity
      have hkap_term : ‖inner ℝ Q.1 θ * iteratedDeriv j (fun t => kappaD_a3 D_next (t, c)) s‖ ≤
          2 * C_kap6 * (Z_prev / D_next) := by
        rw [norm_mul, Real.norm_eq_abs]
        calc |inner ℝ Q.1 θ| * ‖iteratedDeriv j (fun t => kappaD_a3 D_next (t, c)) s‖ ≤
              (2 * (Z_prev / D_next)) * C_kap6 := mul_le_mul hqθ (hkap_s.2 j hj) (norm_nonneg _) (by positivity)
          _ = 2 * C_kap6 * (Z_prev / D_next) := by ring
      refine (norm_add_le _ _).trans ?_
      dsimp only [B_delta_one]; linarith
  -- Now bound `iteratedDeriv j (fun t => (∏ r : Fin m, deltaCoord ... : ℂ)) s` for `m < 5`
  have hbd_Δprod : ∀ j ≤ 6,
      ‖iteratedDeriv j (fun t => ((∏ r : Fin m, deltaCoord_a3 D_next θ e₁ e₂ P P_q (t, c) (σ r) : ℝ) : ℂ)) s‖ ≤
        if m = 0 then (if j = 0 then 1 else 0) else B_delta_prod * (Z_prev / D_next) := by
    intro j hj
    cases m with
    | zero =>
      simp only [Finset.univ_eq_empty, Finset.prod_empty, Complex.ofReal_one, ite_true]
      cases j with
      | zero => simp [iteratedDeriv_zero]
      | succ p =>
        simp only [Nat.succ_ne_zero, ite_false]
        rw [iteratedDeriv_succ']
        have hd0 : deriv (fun _ : ℝ => (1 : ℂ)) = (0 : ℝ → ℂ) := funext fun _ => deriv_const _ _
        rw [hd0, iteratedDeriv_const_zero, norm_zero]
    | succ m' =>
      simp only [Nat.succ_ne_zero, ite_false]
      -- Induction over `S : Finset (Fin (m' + 1))` using 1D Leibniz rule (`≤ 64` per factor)
      have hmul_R : ∀ (f₁ f₂ : ℝ → ℝ) (M₁ M₂ : ℝ), 0 ≤ M₁ → 0 ≤ M₂ →
          ContDiffAt ℝ (∞ : WithTop ℕ∞) f₁ s → ContDiffAt ℝ (∞ : WithTop ℕ∞) f₂ s →
          (∀ l ≤ 6, ‖iteratedDeriv l f₁ s‖ ≤ M₁) → (∀ l ≤ 6, ‖iteratedDeriv l f₂ s‖ ≤ M₂) →
          ∀ l ≤ 6, ‖iteratedDeriv l (fun t => f₁ t * f₂ t) s‖ ≤ 64 * M₁ * M₂ := by
        intro f₁ f₂ M₁ M₂ hM₁ hM₂ hf₁ hf₂ hb₁ hb₂ l hl
        have hleib := iteratedDeriv_mul (n := l) (hf₁.of_le (by simp)) (hf₂.of_le (by simp))
        change ‖iteratedDeriv l (f₁ * f₂) s‖ ≤ 64 * M₁ * M₂
        rw [hleib]
        refine (norm_sum_le _ _).trans ?_
        calc ∑ r ∈ Finset.range (l + 1), ‖(Nat.choose l r : ℝ) * iteratedDeriv r f₁ s * iteratedDeriv (l - r) f₂ s‖ ≤
              ∑ r ∈ Finset.range (l + 1), (Nat.choose l r : ℝ) * (M₁ * M₂) := by
                refine Finset.sum_le_sum fun r hr => ?_
                have hr_le : r ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
                rw [norm_mul, norm_mul, Real.norm_natCast, mul_assoc]
                exact mul_le_mul_of_nonneg_left (mul_le_mul (hb₁ r (by omega)) (hb₂ (l - r) (by omega)) (norm_nonneg _) hM₁) (Nat.cast_nonneg _)
          _ = (2 ^ l : ℝ) * (M₁ * M₂) := by
                rw [← Finset.sum_mul]
                have hsum : (∑ r ∈ Finset.range (l + 1), Nat.choose l r) = 2 ^ l := Nat.sum_range_choose l
                have hcast : (∑ r ∈ Finset.range (l + 1), (Nat.choose l r : ℝ)) = ((2 ^ l : ℕ) : ℝ) := by exact_mod_cast hsum
                rw [hcast]; push_cast; rfl
          _ ≤ 64 * M₁ * M₂ := by
                have h2l : (2 : ℝ) ^ l ≤ 64 := (pow_le_pow_right₀ (by norm_num) hl).trans (by norm_num)
                nlinarith [mul_nonneg hM₁ hM₂]
      have hprod_ind : ∀ (S : Finset (Fin (m' + 1))), S.Nonempty →
          ContDiffAt ℝ (∞ : WithTop ℕ∞) (fun t => ∏ r ∈ S, deltaCoord_a3 D_next θ e₁ e₂ P P_q (t, c) (σ r)) s ∧
          ∀ l ≤ 6, ‖iteratedDeriv l (fun t => ∏ r ∈ S, deltaCoord_a3 D_next θ e₁ e₂ P P_q (t, c) (σ r)) s‖ ≤
            (64 : ℝ) ^ S.card * (max 1 B_delta_one) ^ S.card * (Z_prev / D_next) := by
        intro S hS
        induction S using Finset.induction_on with
        | empty => exact (Finset.not_nonempty_empty hS).elim
        | insert a S ha ih =>
          have hrew : (fun t => ∏ r ∈ insert a S, deltaCoord_a3 D_next θ e₁ e₂ P P_q (t, c) (σ r)) =
              fun t => deltaCoord_a3 D_next θ e₁ e₂ P P_q (t, c) (σ a) *
                ∏ r ∈ S, deltaCoord_a3 D_next θ e₁ e₂ P P_q (t, c) (σ r) := funext fun t => Finset.prod_insert ha
          rw [hrew, Finset.card_insert_of_notMem ha]
          by_cases hSe : S = ∅
          · subst hSe
            simp only [Finset.prod_empty, mul_one, Finset.card_empty, zero_add, pow_one]
            refine ⟨hcd_Δi (σ a), fun l hl => (hbd_Δi (σ a) l hl).trans ?_⟩
            have h1 : B_delta_one ≤ 64 * max 1 B_delta_one := by linarith [le_max_left 1 B_delta_one, le_max_right 1 B_delta_one]
            exact mul_le_mul_of_nonneg_right h1 hZD_nn
          · obtain ⟨hcd_S, hbd_S⟩ := ih (Finset.nonempty_iff_ne_empty.mpr hSe)
            refine ⟨(hcd_Δi (σ a)).mul hcd_S, fun l hl => ?_⟩
            have hm_le := hmul_R _ _ (max 1 B_delta_one * (Z_prev / D_next))
              ((64 : ℝ) ^ S.card * (max 1 B_delta_one) ^ S.card * (Z_prev / D_next))
              (mul_nonneg (le_trans zero_le_one (le_max_left _ _)) hZD_nn)
              (by have := le_trans zero_le_one (le_max_left 1 B_delta_one); positivity)
              (hcd_Δi (σ a)) hcd_S
              (fun r hr => (hbd_Δi (σ a) r hr).trans (mul_le_mul_of_nonneg_right (le_max_right 1 B_delta_one) hZD_nn))
              hbd_S l hl
            refine hm_le.trans ?_
            have hsq_le : (Z_prev / D_next) * (Z_prev / D_next) ≤ Z_prev / D_next := by nlinarith [hZD_nn, hZD_le1]
            have hpow1 : (64 : ℝ) ^ (S.card + 1) = 64 * (64 : ℝ) ^ S.card := by rw [pow_succ']
            have hpow2 : (max 1 B_delta_one) ^ (S.card + 1) = max 1 B_delta_one * (max 1 B_delta_one) ^ S.card := by rw [pow_succ']
            rw [hpow1, hpow2]
            have hnn : 0 ≤ 64 * (64 : ℝ) ^ S.card * (max 1 B_delta_one * (max 1 B_delta_one) ^ S.card) := by
              have := le_trans zero_le_one (le_max_left 1 B_delta_one); positivity
            calc 64 * (max 1 B_delta_one * (Z_prev / D_next)) *
                  ((64 : ℝ) ^ S.card * (max 1 B_delta_one) ^ S.card * (Z_prev / D_next)) =
                (64 * (64 : ℝ) ^ S.card * (max 1 B_delta_one * (max 1 B_delta_one) ^ S.card)) *
                  ((Z_prev / D_next) * (Z_prev / D_next)) := by ring
              _ ≤ (64 * (64 : ℝ) ^ S.card * (max 1 B_delta_one * (max 1 B_delta_one) ^ S.card)) * (Z_prev / D_next) :=
                mul_le_mul_of_nonneg_left hsq_le hnn
              _ = _ := by ring
      -- Pull `Complex.ofReal` out of `iteratedDeriv j`
      have hofReal_iter : ∀ (p : ℕ) (h : ℝ → ℝ), iteratedDeriv p (fun t => (h t : ℂ)) s = Complex.ofReal (iteratedDeriv p h s) := by
        intro p
        induction p with
        | zero => intro h; simp [iteratedDeriv_zero]
        | succ p ihp =>
          intro h
          conv_lhs => rw [iteratedDeriv_succ']
          conv_rhs => arg 1; rw [iteratedDeriv_succ']
          have hd_ofReal : deriv (fun t => (h t : ℂ)) = fun t => Complex.ofReal (deriv h t) := by
            funext t
            by_cases hd : DifferentiableAt ℝ h t
            · exact hd.hasDerivAt.ofReal_comp.deriv
            · have hnd : ¬ DifferentiableAt ℝ (fun u => (h u : ℂ)) t := fun h1 => by
                have := (Complex.reCLM.hasFDerivAt.comp t h1.hasFDerivAt).differentiableAt
                exact hd (by simpa [Function.comp_def] using this)
              rw [deriv_zero_of_not_differentiableAt hnd, deriv_zero_of_not_differentiableAt hd, Complex.ofReal_zero]
          rw [hd_ofReal, ihp (deriv h)]
      rw [hofReal_iter j _, Complex.norm_real]
      have hres := (hprod_ind Finset.univ ⟨0, Finset.mem_univ _⟩).2 j hj
      rw [Finset.card_univ, Fintype.card_fin] at hres
      refine hres.trans ?_
      have h64 : (64 : ℝ) ^ (m' + 1) ≤ (64 : ℝ) ^ 4 := pow_le_pow_right₀ (by norm_num) (by omega)
      have hB : (max 1 B_delta_one) ^ (m' + 1) ≤ (max 1 B_delta_one) ^ 4 := pow_le_pow_right₀ (le_max_left _ _) (by omega)
      exact mul_le_mul_of_nonneg_right (mul_le_mul h64 hB (by positivity) (by positivity)) hZD_nn
  -- Factor 3 (`φ_prev (x - w_P (t, c))`): `≤ M_Cφ * B_phi_shift * (1 + |x - π_θ(P-P_q)|)^{-12}` for `j = 0`,
  -- and `≤ B_phi_fac * (Z_prev / D_next) * (1 + |x - π_θ(P-P_q)|)^{-12}` for `1 ≤ j ≤ 6`!
  have hw_eq_ev : (fun t => x - piProj (capOmega_a3 D_next θ e₁ e₂ (t, c)) (P - P_q)) =ᶠ[nhds s]
      fun t => (x - Q.2 - c * inner ℝ Q.1 e₂) - t * inner ℝ Q.1 e₁ + inner ℝ Q.1 θ * kappaD_a3 D_next (t, c) := by
    have hopen : IsOpen {t : ℝ | t ^ 2 + c ^ 2 < 9} := isOpen_lt ((continuous_id.pow 2).add continuous_const) continuous_const
    exact Filter.eventually_of_mem (hopen.mem_nhds (by show s ^ 2 + c ^ 2 < 9; linarith)) fun t ht => by
      dsimp only
      rw [hpiProj_eq hDn10 hθ he1 he2 hθ1 hθ2 h12 hframe ht.le (P - P_q)]
      dsimp only [Q]; ring
  have hw_gap : |piProj (capOmega_a3 D_next θ e₁ e₂ (s, c)) (P - P_q) - piProj θ (P - P_q)| ≤ 2 * (6 + C_kap6) := by
    rw [hpiProj_eq hDn10 hθ he1 he2 hθ1 hθ2 h12 hframe (by linarith) (P - P_q)]
    have hQ2 : (chartL_a3 D_next θ (P - P_q)).2 = piProj θ (P - P_q) := rfl
    rw [hQ2]
    have hrew : piProj θ (P - P_q) + s * inner ℝ Q.1 e₁ + c * inner ℝ Q.1 e₂ -
        inner ℝ Q.1 θ * kappaD_a3 D_next (s, c) - piProj θ (P - P_q) =
        (s * inner ℝ Q.1 e₁ + c * inner ℝ Q.1 e₂) - inner ℝ Q.1 θ * kappaD_a3 D_next (s, c) := by ring
    change |piProj θ (P - P_q) + s * inner ℝ Q.1 e₁ + c * inner ℝ Q.1 e₂ -
        inner ℝ Q.1 θ * kappaD_a3 D_next (s, c) - piProj θ (P - P_q)| ≤ _
    rw [hrew]
    have h1 : |s * inner ℝ Q.1 e₁| ≤ 6 := by rw [abs_mul]; nlinarith [hs_abs, hq1, hZD_le1, abs_nonneg s, abs_nonneg (inner ℝ Q.1 e₁)]
    have h2 : |c * inner ℝ Q.1 e₂| ≤ 6 := by rw [abs_mul]; nlinarith [hc_abs, hq2, hZD_le1, abs_nonneg c, abs_nonneg (inner ℝ Q.1 e₂)]
    have h3 : |inner ℝ Q.1 θ * kappaD_a3 D_next (s, c)| ≤ 2 * C_kap6 := by
      have hk0 : |kappaD_a3 D_next (s, c)| ≤ C_kap6 := by simpa [iteratedDeriv_zero] using hkap_s.2 0 (by omega)
      rw [abs_mul]; nlinarith [hqθ, hk0, hZD_le1, abs_nonneg (inner ℝ Q.1 θ), abs_nonneg (kappaD_a3 D_next (s, c))]
    calc |(s * inner ℝ Q.1 e₁ + c * inner ℝ Q.1 e₂) - inner ℝ Q.1 θ * kappaD_a3 D_next (s, c)| ≤
          |s * inner ℝ Q.1 e₁ + c * inner ℝ Q.1 e₂| + |inner ℝ Q.1 θ * kappaD_a3 D_next (s, c)| := abs_sub _ _
      _ ≤ |s * inner ℝ Q.1 e₁| + |c * inner ℝ Q.1 e₂| + |inner ℝ Q.1 θ * kappaD_a3 D_next (s, c)| :=
          add_le_add (abs_add_le _ _) le_rfl
      _ ≤ 2 * (6 + C_kap6) := by linarith only [h1, h2, h3]
  have hpeetre_pt : (1 + |x - piProj (capOmega_a3 D_next θ e₁ e₂ (s, c)) (P - P_q)|) ^ (-(12 : ℝ)) ≤
      B_phi_shift * (1 + |x - piProj θ (P - P_q)|) ^ (-(12 : ℝ)) := by
    have htri : 1 + |x - piProj θ (P - P_q)| ≤
        (1 + 2 * (6 + C_kap6)) * (1 + |x - piProj (capOmega_a3 D_next θ e₁ e₂ (s, c)) (P - P_q)|) := by
      have h1 : |x - piProj θ (P - P_q)| ≤
          |x - piProj (capOmega_a3 D_next θ e₁ e₂ (s, c)) (P - P_q)| +
          |piProj (capOmega_a3 D_next θ e₁ e₂ (s, c)) (P - P_q) - piProj θ (P - P_q)| := by
        have : x - piProj θ (P - P_q) =
            (x - piProj (capOmega_a3 D_next θ e₁ e₂ (s, c)) (P - P_q)) +
            (piProj (capOmega_a3 D_next θ e₁ e₂ (s, c)) (P - P_q) - piProj θ (P - P_q)) := by ring
        rw [this]; exact abs_add_le _ _
      nlinarith only [h1, hw_gap, hC_kap6, abs_nonneg (x - piProj (capOmega_a3 D_next θ e₁ e₂ (s, c)) (P - P_q))]
    have hpos1 : 0 < 1 + |x - piProj θ (P - P_q)| := by linarith [abs_nonneg (x - piProj θ (P - P_q))]
    have hpos2 : 0 < 1 + 2 * (6 + C_kap6) := by linarith [hC_kap6]
    have hrp := Real.rpow_le_rpow_of_nonpos hpos1 htri (by norm_num : (-(12 : ℝ)) ≤ 0)
    rw [Real.mul_rpow hpos2.le (by linarith [abs_nonneg (x - piProj (capOmega_a3 D_next θ e₁ e₂ (s, c)) (P - P_q))])] at hrp
    have hinv : (1 + 2 * (6 + C_kap6)) ^ (-(12 : ℝ)) * B_phi_shift = 1 := by
      dsimp only [B_phi_shift]
      rw [Real.rpow_neg hpos2.le]
      norm_cast
      exact inv_mul_cancel₀ (pow_ne_zero 12 hpos2.ne')
    have hmul := mul_le_mul_of_nonneg_right hrp (by dsimp only [B_phi_shift]; positivity : 0 ≤ B_phi_shift)
    have heq_p : (1 + |x - piProj (capOmega_a3 D_next θ e₁ e₂ (s, c)) (P - P_q)|) ^ (-(12 : ℝ)) =
        ((1 + 2 * (6 + C_kap6)) ^ (-(12 : ℝ)) * (1 + |x - piProj (capOmega_a3 D_next θ e₁ e₂ (s, c)) (P - P_q)|) ^ (-(12 : ℝ))) * B_phi_shift := by
      calc (1 + |x - piProj (capOmega_a3 D_next θ e₁ e₂ (s, c)) (P - P_q)|) ^ (-(12 : ℝ)) =
            ((1 + 2 * (6 + C_kap6)) ^ (-(12 : ℝ)) * B_phi_shift) *
              (1 + |x - piProj (capOmega_a3 D_next θ e₁ e₂ (s, c)) (P - P_q)|) ^ (-(12 : ℝ)) := by rw [hinv, one_mul]
        _ = ((1 + 2 * (6 + C_kap6)) ^ (-(12 : ℝ)) * (1 + |x - piProj (capOmega_a3 D_next θ e₁ e₂ (s, c)) (P - P_q)|) ^ (-(12 : ℝ))) * B_phi_shift := by ring
    calc (1 + |x - piProj (capOmega_a3 D_next θ e₁ e₂ (s, c)) (P - P_q)|) ^ (-(12 : ℝ)) =
          ((1 + 2 * (6 + C_kap6)) ^ (-(12 : ℝ)) * (1 + |x - piProj (capOmega_a3 D_next θ e₁ e₂ (s, c)) (P - P_q)|) ^ (-(12 : ℝ))) * B_phi_shift := heq_p
      _ ≤ (1 + |x - piProj θ (P - P_q)|) ^ (-(12 : ℝ)) * B_phi_shift := hmul
      _ = B_phi_shift * (1 + |x - piProj θ (P - P_q)|) ^ (-(12 : ℝ)) := mul_comm _ _
  have hw_deriv_bd : ∀ r, 1 ≤ r → r ≤ 6 →
      ‖iteratedDeriv r (fun t => x - piProj (capOmega_a3 D_next θ e₁ e₂ (t, c)) (P - P_q)) s‖ ≤
        B_w_fac * (Z_prev / D_next) := by
    intro r hr1 hr6
    rw [hw_eq_ev.iteratedDeriv_eq r]
    have hcd1 : ContDiffAt ℝ (r : WithTop ℕ∞) (fun t => (x - Q.2 - c * inner ℝ Q.1 e₂) - t * inner ℝ Q.1 e₁) s :=
      (contDiff_const.sub (contDiff_id.mul contDiff_const)).contDiffAt.of_le le_top
    have hcd2 : ContDiffAt ℝ (r : WithTop ℕ∞) (fun t => inner ℝ Q.1 θ * kappaD_a3 D_next (t, c)) s :=
      (contDiffAt_const.mul hkap_s.1).of_le (by simp)
    change ‖iteratedDeriv r ((fun t => (x - Q.2 - c * inner ℝ Q.1 e₂) - t * inner ℝ Q.1 e₁) +
      fun t => inner ℝ Q.1 θ * kappaD_a3 D_next (t, c)) s‖ ≤ _
    rw [iteratedDeriv_add hcd1 hcd2, iteratedDeriv_const_mul_field]
    have h1 : ‖iteratedDeriv r (fun t => (x - Q.2 - c * inner ℝ Q.1 e₂) - t * inner ℝ Q.1 e₁) s‖ ≤
        2 * (Z_prev / D_next) := by
      have hd1 : deriv (fun t => (x - Q.2 - c * inner ℝ Q.1 e₂) - t * inner ℝ Q.1 e₁) = fun _ => -inner ℝ Q.1 e₁ := by
        funext t
        have h := (hasDerivAt_const t (x - Q.2 - c * inner ℝ Q.1 e₂)).fun_sub ((hasDerivAt_id' t).mul_const (inner ℝ Q.1 e₁))
        rw [h.deriv]; ring
      match r, hr1 with
      | 1, _ => rw [iteratedDeriv_one, hd1, Real.norm_eq_abs, abs_neg]; exact hq1
      | p + 2, _ =>
        rw [iteratedDeriv_succ', hd1, iteratedDeriv_succ']
        have hd0 : deriv (fun _ : ℝ => -inner ℝ Q.1 e₁) = (0 : ℝ → ℝ) := funext fun _ => deriv_const _ _
        rw [hd0, iteratedDeriv_const_zero, norm_zero]; positivity
    have h2 : ‖inner ℝ Q.1 θ * iteratedDeriv r (fun t => kappaD_a3 D_next (t, c)) s‖ ≤
        2 * C_kap6 * (Z_prev / D_next) := by
      rw [norm_mul, Real.norm_eq_abs]
      calc |inner ℝ Q.1 θ| * ‖iteratedDeriv r (fun t => kappaD_a3 D_next (t, c)) s‖ ≤
            (2 * (Z_prev / D_next)) * C_kap6 := mul_le_mul hqθ (hkap_s.2 r hr6) (norm_nonneg _) (by positivity)
        _ = 2 * C_kap6 * (Z_prev / D_next) := by ring
    refine (norm_add_le _ _).trans ?_
    dsimp only [B_w_fac]; linarith [hZD_nn]
  have hbd_φ : ∀ j ≤ 6,
      ‖iteratedDeriv j (fun t => φ_prev (x - piProj (capOmega_a3 D_next θ e₁ e₂ (t, c)) (P - P_q))) s‖ ≤
        (if j = 0 then M_Cφ * B_phi_shift else B_phi_fac * (Z_prev / D_next)) *
          (1 + |x - piProj θ (P - P_q)|) ^ (-(12 : ℝ)) := by
    intro j hj
    have hdec_nn : 0 ≤ (1 + |x - piProj θ (P - P_q)|) ^ (-(12 : ℝ)) :=
      Real.rpow_nonneg (by linarith [abs_nonneg (x - piProj θ (P - P_q))]) _
    cases j with
    | zero =>
      simp only [ite_true, iteratedDeriv_zero]
      have h0 := hCφ 0 (x - piProj (capOmega_a3 D_next θ e₁ e₂ (s, c)) (P - P_q))
      rw [norm_iteratedFDeriv_zero] at h0
      have hC0_le : Cφ 0 ≤ M_Cφ := by
        dsimp only [M_Cφ]
        have hmem : 0 ∈ Finset.range 7 := Finset.mem_range.mpr (by omega)
        have hle := Finset.single_le_sum (s := Finset.range 7) (f := Cφ) (fun r _ => by linarith [hCφ1 r]) hmem
        linarith
      have hM_Cφ_nn : 0 ≤ M_Cφ := by
        dsimp only [M_Cφ]
        have hsnn : 0 ≤ ∑ r ∈ Finset.range 7, Cφ r := Finset.sum_nonneg fun r _ => by linarith [hCφ1 r]
        linarith
      calc ‖φ_prev (x - piProj (capOmega_a3 D_next θ e₁ e₂ (s, c)) (P - P_q))‖ ≤
            Cφ 0 * (1 + |x - piProj (capOmega_a3 D_next θ e₁ e₂ (s, c)) (P - P_q)|) ^ (-(12 : ℝ)) := h0
        _ ≤ M_Cφ * (B_phi_shift * (1 + |x - piProj θ (P - P_q)|) ^ (-(12 : ℝ))) :=
            mul_le_mul hC0_le hpeetre_pt
              (Real.rpow_nonneg (by linarith [abs_nonneg (x - piProj (capOmega_a3 D_next θ e₁ e₂ (s, c)) (P - P_q))]) _) hM_Cφ_nn
        _ = (M_Cφ * B_phi_shift) * (1 + |x - piProj θ (P - P_q)|) ^ (-(12 : ℝ)) := by ring
    | succ j =>
      simp only [Nat.succ_ne_zero, ite_false]
      have h1 := (hfaa (j + 1) (by omega)).choose_spec.2 (E := ℝ) (F := ℂ) φ_prev.smooth' hcd_w
        (Mf := fun l => Cφ l * B_phi_shift * (1 + |x - piProj θ (P - P_q)|) ^ (-(12 : ℝ)))
        (Bγ := B_w_fac * (Z_prev / D_next))
        (fun l => mul_nonneg (mul_nonneg (by linarith [hCφ1 l]) (by dsimp only [B_phi_shift]; positivity)) hdec_nn)
        (mul_nonneg (by dsimp only [B_w_fac]; linarith [hC_kap6]) hZD_nn)
        (fun l _ hl => (hCφ l (x - piProj (capOmega_a3 D_next θ e₁ e₂ (s, c)) (P - P_q))).trans (by
          have h1' := mul_le_mul_of_nonneg_left hpeetre_pt (show (0 : ℝ) ≤ Cφ l by linarith [hCφ1 l])
          calc Cφ l * (1 + |x - piProj (capOmega_a3 D_next θ e₁ e₂ (s, c)) (P - P_q)|) ^ (-(12 : ℝ)) ≤
                Cφ l * (B_phi_shift * (1 + |x - piProj θ (P - P_q)|) ^ (-(12 : ℝ))) := h1'
            _ = Cφ l * B_phi_shift * (1 + |x - piProj θ (P - P_q)|) ^ (-(12 : ℝ)) := by ring))
        (fun r hr1 hr => hw_deriv_bd r hr1 (by omega))
      have hK_eq : (hfaa (j + 1) (by omega)).choose = K_faa (j + 1) := by
        dsimp only [K_faa]; rw [dif_pos (by omega)]
      rw [hK_eq] at h1
      have hK_le : K_faa (j + 1) ≤ K_f := by
        dsimp only [K_f]
        have hmem : j + 1 ∈ Finset.Icc 1 6 := Finset.mem_Icc.mpr ⟨by omega, hj⟩
        have hle := Finset.single_le_sum (s := Finset.Icc 1 6) (f := K_faa) (fun l _ => (hK_faa_pos l).le) hmem
        linarith
      have hBw_ge1 : 1 ≤ B_w_fac := by dsimp only [B_w_fac]; linarith [hC_kap6]
      have hM_Cφ_nn : 0 ≤ M_Cφ := by
        dsimp only [M_Cφ]; linarith [Finset.sum_nonneg (s := Finset.range 7) fun r _ => show (0:ℝ) ≤ Cφ r by linarith [hCφ1 r]]
      have hsum_le : ∑ l ∈ Finset.Icc 1 (j + 1),
          Cφ l * B_phi_shift * (1 + |x - piProj θ (P - P_q)|) ^ (-(12 : ℝ)) * (B_w_fac * (Z_prev / D_next)) ^ l ≤
          6 * M_Cφ * B_w_fac ^ 6 * B_phi_shift * (Z_prev / D_next) * (1 + |x - piProj θ (P - P_q)|) ^ (-(12 : ℝ)) := by
        have hterm : ∀ l ∈ Finset.Icc 1 (j + 1),
            Cφ l * B_phi_shift * (1 + |x - piProj θ (P - P_q)|) ^ (-(12 : ℝ)) * (B_w_fac * (Z_prev / D_next)) ^ l ≤
            M_Cφ * B_w_fac ^ 6 * B_phi_shift * (Z_prev / D_next) * (1 + |x - piProj θ (P - P_q)|) ^ (-(12 : ℝ)) := by
          intro l hl
          rw [Finset.mem_Icc] at hl
          have hCl : Cφ l ≤ M_Cφ := by
            dsimp only [M_Cφ]
            have hmem : l ∈ Finset.range 7 := Finset.mem_range.mpr (by omega)
            have hle := Finset.single_le_sum (s := Finset.range 7) (f := Cφ) (fun r _ => by linarith [hCφ1 r]) hmem
            linarith
          have hBwl : B_w_fac ^ l ≤ B_w_fac ^ 6 := pow_le_pow_right₀ hBw_ge1 (by omega)
          have hZDl : (Z_prev / D_next) ^ l ≤ Z_prev / D_next := by
            simpa using pow_le_pow_of_le_one hZD_nn hZD_le1 hl.1
          rw [mul_pow]
          have hprod1 : Cφ l * B_w_fac ^ l ≤ M_Cφ * B_w_fac ^ 6 :=
            mul_le_mul hCl hBwl (by positivity) hM_Cφ_nn
          have hprod2 : (Cφ l * B_w_fac ^ l) * (Z_prev / D_next) ^ l ≤ (M_Cφ * B_w_fac ^ 6) * (Z_prev / D_next) :=
            mul_le_mul hprod1 hZDl (by positivity) (by positivity)
          have hBsh_nn : 0 ≤ B_phi_shift * (1 + |x - piProj θ (P - P_q)|) ^ (-(12 : ℝ)) :=
            mul_nonneg (by dsimp only [B_phi_shift]; positivity) hdec_nn
          calc Cφ l * B_phi_shift * (1 + |x - piProj θ (P - P_q)|) ^ (-(12 : ℝ)) * (B_w_fac ^ l * (Z_prev / D_next) ^ l) =
                ((Cφ l * B_w_fac ^ l) * (Z_prev / D_next) ^ l) * (B_phi_shift * (1 + |x - piProj θ (P - P_q)|) ^ (-(12 : ℝ))) := by ring
            _ ≤ ((M_Cφ * B_w_fac ^ 6) * (Z_prev / D_next)) * (B_phi_shift * (1 + |x - piProj θ (P - P_q)|) ^ (-(12 : ℝ))) :=
                mul_le_mul_of_nonneg_right hprod2 hBsh_nn
            _ = _ := by ring
        calc ∑ l ∈ Finset.Icc 1 (j + 1), _ ≤
              ∑ _l ∈ Finset.Icc 1 (j + 1),
                (M_Cφ * B_w_fac ^ 6 * B_phi_shift * (Z_prev / D_next) * (1 + |x - piProj θ (P - P_q)|) ^ (-(12 : ℝ))) :=
            Finset.sum_le_sum hterm
          _ = ((j + 1 : ℕ) : ℝ) * (M_Cφ * B_w_fac ^ 6 * B_phi_shift * (Z_prev / D_next) * (1 + |x - piProj θ (P - P_q)|) ^ (-(12 : ℝ))) := by
            rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
          _ ≤ 6 * (M_Cφ * B_w_fac ^ 6 * B_phi_shift * (Z_prev / D_next) * (1 + |x - piProj θ (P - P_q)|) ^ (-(12 : ℝ))) := by
            refine mul_le_mul_of_nonneg_right (by exact_mod_cast hj) ?_
            have : 0 ≤ B_phi_shift := by dsimp only [B_phi_shift]; positivity
            positivity
          _ = _ := by ring
      have hK_nn : 0 ≤ K_f := by
        dsimp only [K_f]; linarith [Finset.sum_nonneg (s := Finset.Icc 1 6) fun l _ => (hK_faa_pos l).le]
      refine h1.trans ?_
      calc K_faa (j + 1) * ∑ l ∈ Finset.Icc 1 (j + 1), _ ≤
            K_f * (6 * M_Cφ * B_w_fac ^ 6 * B_phi_shift * (Z_prev / D_next) * (1 + |x - piProj θ (P - P_q)|) ^ (-(12 : ℝ))) :=
          mul_le_mul hK_le hsum_le (Finset.sum_nonneg fun l _ => by
            have := hCφ1 l; have : 0 ≤ B_phi_shift := by dsimp only [B_phi_shift]; positivity
            have : 0 ≤ B_w_fac := by linarith
            positivity) hK_nn
        _ = B_phi_fac * (Z_prev / D_next) * (1 + |x - piProj θ (P - P_q)|) ^ (-(12 : ℝ)) := by dsimp only [B_phi_fac]; ring
  -- Combine the 3 factors via 2 applications of the 1D Leibniz rule!
  -- Notice: in EVERY term of the double Leibniz sum `j₁ + j₂ + j₃ = k`:
  -- since `k ≥ 1` OR `m ≥ 1`, at least ONE of `m ≥ 1`, `j₁ ≥ 1`, `j₃ ≥ 1` holds (or `m = 0` and `j₂ ≥ 1`, which gives `0`!),
  -- so EVERY nonzero term picks up at least ONE factor of `Z_prev / D_next`!!
  let f1 : ℝ → ℂ := fun t => b_prev (capOmega_a3 D_next θ e₁ e₂ (t, c))
  let f2 : ℝ → ℂ := fun t => ((∏ r : Fin m, deltaCoord_a3 D_next θ e₁ e₂ P P_q (t, c) (σ r) : ℝ) : ℂ)
  let f3 : ℝ → ℂ := fun t => φ_prev (x - piProj (capOmega_a3 D_next θ e₁ e₂ (t, c)) (P - P_q))
  have hdec_nn : 0 ≤ (1 + |x - piProj θ (P - P_q)|) ^ (-(12 : ℝ)) :=
    Real.rpow_nonneg (by linarith [abs_nonneg (x - piProj θ (P - P_q))]) _
  have hleib1 := iteratedDeriv_mul (n := k) (f := f1 * f2) (g := f3)
    ((hcd_b.mul hcd_Δprod).of_le (by simp)) (hcd_φ.of_le (by simp))
  change ‖iteratedDeriv k ((f1 * f2) * f3) s‖ ≤ _
  rw [hleib1]
  have hB1_nn : 0 ≤ max 1 B_om_fac := le_trans zero_le_one (le_max_left _ _)
  have hB2_nn : 0 ≤ B_delta_prod := by dsimp only [B_delta_prod]; have := le_trans zero_le_one (le_max_left 1 B_delta_one); positivity
  have hB2_ge1 : 1 ≤ B_delta_prod := by
    dsimp only [B_delta_prod]
    have h1 : (1 : ℝ) ≤ (64 : ℝ) ^ 4 := by norm_num
    have h2 : (1 : ℝ) ≤ (max 1 B_delta_one) ^ 4 := one_le_pow₀ (le_max_left _ _)
    nlinarith
  have hB3_nn : 0 ≤ max (M_Cφ * B_phi_shift) B_phi_fac := by
    refine le_trans ?_ (le_max_left _ _)
    have h1 : 0 ≤ M_Cφ := by dsimp only [M_Cφ]; linarith [Finset.sum_nonneg (s := Finset.range 7) fun r _ => show (0:ℝ) ≤ Cφ r by linarith [hCφ1 r]]
    have h2 : 0 ≤ B_phi_shift := by dsimp only [B_phi_shift]; positivity
    exact mul_nonneg h1 h2
  have hterm_all : ∀ a ∈ Finset.range (k + 1),
      ‖((Nat.choose k a : ℕ) : ℂ) * iteratedDeriv a (f1 * f2) s * iteratedDeriv (k - a) f3 s‖ ≤
        (Nat.choose k a : ℝ) * (64 * (max 1 B_om_fac) * B_delta_prod * (max (M_Cφ * B_phi_shift) B_phi_fac)) *
          (Z_prev / D_next) * (1 + |x - piProj θ (P - P_q)|) ^ (-(12 : ℝ)) := by
    intro a ha
    have ha_le : a ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    rw [norm_mul, norm_mul, Complex.norm_natCast]
    have hleib2 := iteratedDeriv_mul (n := a) (hcd_b.of_le (by simp)) (hcd_Δprod.of_le (by simp))
    rw [hleib2]
    have hinner_sum : ‖∑ b ∈ Finset.range (a + 1),
          ((Nat.choose a b : ℕ) : ℂ) * iteratedDeriv b f1 s * iteratedDeriv (a - b) f2 s‖ *
        ‖iteratedDeriv (k - a) f3 s‖ ≤
        64 * (max 1 B_om_fac) * B_delta_prod * (max (M_Cφ * B_phi_shift) B_phi_fac) *
          (Z_prev / D_next) * (1 + |x - piProj θ (P - P_q)|) ^ (-(12 : ℝ)) := by
      refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (norm_nonneg _)).trans ?_
      rw [Finset.sum_mul]
      have hterm_b : ∀ b ∈ Finset.range (a + 1),
          ‖((Nat.choose a b : ℕ) : ℂ) * iteratedDeriv b f1 s * iteratedDeriv (a - b) f2 s‖ *
            ‖iteratedDeriv (k - a) f3 s‖ ≤
          (Nat.choose a b : ℝ) * ((max 1 B_om_fac) * B_delta_prod * (max (M_Cφ * B_phi_shift) B_phi_fac) *
            (Z_prev / D_next) * (1 + |x - piProj θ (P - P_q)|) ^ (-(12 : ℝ))) := by
        intro b hb
        have hb_le : b ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
        rw [norm_mul, norm_mul, Complex.norm_natCast, mul_assoc, mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        have h1 := hbd_b b (by omega)
        have h2 := hbd_Δprod (a - b) (by omega)
        have h3 := hbd_φ (k - a) (by omega)
        -- Key case split: at least one of `m ≥ 1`, `b ≥ 1`, `k - a ≥ 1`, or `(m = 0 ∧ a - b ≥ 1)` holds!
        by_cases hm0 : m = 0
        · rw [if_pos hm0] at h2
          by_cases hab0 : a - b = 0
          · rw [if_pos hab0] at h2
            -- Here `m = 0` and `a = b`, so `1 ≤ k` (from `hkm`), hence either `b ≥ 1` or `k - a ≥ 1`!
            have hk1 : 1 ≤ k := by rcases hkm with h | h; exact h; omega
            by_cases hb0 : b = 0
            · have hka_ne : k - a ≠ 0 := by omega
              rw [if_pos hb0] at h1
              rw [if_neg hka_ne] at h3
              calc ‖iteratedDeriv b f1 s‖ * (‖iteratedDeriv (a - b) f2 s‖ * ‖iteratedDeriv (k - a) f3 s‖) ≤
                    1 * (1 * (B_phi_fac * (Z_prev / D_next) * (1 + |x - piProj θ (P - P_q)|) ^ (-(12 : ℝ)))) :=
                  mul_le_mul h1 (mul_le_mul h2 h3 (norm_nonneg _) zero_le_one) (by positivity) zero_le_one
                _ ≤ (max 1 B_om_fac) * B_delta_prod * (max (M_Cφ * B_phi_shift) B_phi_fac) *
                    (Z_prev / D_next) * (1 + |x - piProj θ (P - P_q)|) ^ (-(12 : ℝ)) := by
                  have hle1 : (1 : ℝ) ≤ max 1 B_om_fac * B_delta_prod := by nlinarith [le_max_left 1 B_om_fac, hB2_ge1]
                  have hle3 : B_phi_fac ≤ max (M_Cφ * B_phi_shift) B_phi_fac := le_max_right _ _
                  have hBphi_nn : 0 ≤ B_phi_fac := by
                    dsimp only [B_phi_fac]
                    have h1' : 0 ≤ K_f := by dsimp only [K_f]; linarith [Finset.sum_nonneg (s := Finset.Icc 1 6) fun l _ => (hK_faa_pos l).le]
                    have h2' : 0 ≤ M_Cφ := by dsimp only [M_Cφ]; linarith [Finset.sum_nonneg (s := Finset.range 7) fun r _ => show (0:ℝ) ≤ Cφ r by linarith [hCφ1 r]]
                    have h3' : 0 ≤ B_w_fac := by dsimp only [B_w_fac]; linarith [hC_kap6]
                    have h4' : 0 ≤ B_phi_shift := by dsimp only [B_phi_shift]; positivity
                    positivity
                  have hmul1 : 1 * B_phi_fac ≤ (max 1 B_om_fac * B_delta_prod) * max (M_Cφ * B_phi_shift) B_phi_fac :=
                    mul_le_mul hle1 hle3 hBphi_nn (by positivity)
                  calc 1 * (1 * (B_phi_fac * (Z_prev / D_next) * (1 + |x - piProj θ (P - P_q)|) ^ (-(12 : ℝ)))) =
                        (1 * B_phi_fac) * ((Z_prev / D_next) * (1 + |x - piProj θ (P - P_q)|) ^ (-(12 : ℝ))) := by ring
                    _ ≤ ((max 1 B_om_fac * B_delta_prod) * max (M_Cφ * B_phi_shift) B_phi_fac) *
                          ((Z_prev / D_next) * (1 + |x - piProj θ (P - P_q)|) ^ (-(12 : ℝ))) :=
                        mul_le_mul_of_nonneg_right hmul1 (mul_nonneg hZD_nn hdec_nn)
                    _ = _ := by ring
            · rw [if_neg hb0] at h1
              have h3' : ‖iteratedDeriv (k - a) f3 s‖ ≤ max (M_Cφ * B_phi_shift) B_phi_fac * (1 + |x - piProj θ (P - P_q)|) ^ (-(12 : ℝ)) := by
                refine h3.trans (mul_le_mul_of_nonneg_right ?_ hdec_nn)
                split_ifs
                · exact le_max_left _ _
                · have hBphi_nn : 0 ≤ B_phi_fac := by
                    dsimp only [B_phi_fac]
                    have h1' : 0 ≤ K_f := by dsimp only [K_f]; linarith [Finset.sum_nonneg (s := Finset.Icc 1 6) fun l _ => (hK_faa_pos l).le]
                    have h2' : 0 ≤ M_Cφ := by dsimp only [M_Cφ]; linarith [Finset.sum_nonneg (s := Finset.range 7) fun r _ => show (0:ℝ) ≤ Cφ r by linarith [hCφ1 r]]
                    have h3' : 0 ≤ B_w_fac := by dsimp only [B_w_fac]; linarith [hC_kap6]
                    have h4' : 0 ≤ B_phi_shift := by dsimp only [B_phi_shift]; positivity
                    positivity
                  exact (mul_le_of_le_one_right hBphi_nn hZD_le1).trans (le_max_right _ _)
              have hBom_nn : 0 ≤ B_om_fac := by
                dsimp only [B_om_fac]
                have h1' : 0 ≤ K_f := by dsimp only [K_f]; linarith [Finset.sum_nonneg (s := Finset.Icc 1 6) fun l _ => (hK_faa_pos l).le]
                have h2' : 0 ≤ M_Cd := by dsimp only [M_Cd]; linarith [Finset.sum_nonneg (s := Finset.Icc 1 6) fun l _ => show (0:ℝ) ≤ C_deriv l by linarith [hC_deriv l]]
                have h3' : 0 ≤ C_om := by linarith [hC_om]
                positivity
              calc ‖iteratedDeriv b f1 s‖ * (‖iteratedDeriv (a - b) f2 s‖ * ‖iteratedDeriv (k - a) f3 s‖) ≤
                    (B_om_fac * (Z_prev / D_next)) * (1 * (max (M_Cφ * B_phi_shift) B_phi_fac * (1 + |x - piProj θ (P - P_q)|) ^ (-(12 : ℝ)))) :=
                  mul_le_mul h1 (mul_le_mul h2 h3' (norm_nonneg _) zero_le_one) (by positivity) (mul_nonneg hBom_nn hZD_nn)
                _ ≤ (max 1 B_om_fac) * B_delta_prod * (max (M_Cφ * B_phi_shift) B_phi_fac) *
                    (Z_prev / D_next) * (1 + |x - piProj θ (P - P_q)|) ^ (-(12 : ℝ)) := by
                  have h1' : B_om_fac ≤ max 1 B_om_fac * B_delta_prod := by
                    have := le_max_right 1 B_om_fac; nlinarith [hB1_nn, hB2_ge1]
                  have htail_nn : 0 ≤ max (M_Cφ * B_phi_shift) B_phi_fac * (Z_prev / D_next) * (1 + |x - piProj θ (P - P_q)|) ^ (-(12 : ℝ)) :=
                    mul_le_mul_of_nonneg_right (mul_nonneg hB3_nn hZD_nn) hdec_nn |> fun _ => mul_nonneg (mul_nonneg hB3_nn hZD_nn) hdec_nn
                  calc (B_om_fac * (Z_prev / D_next)) * (1 * (max (M_Cφ * B_phi_shift) B_phi_fac * (1 + |x - piProj θ (P - P_q)|) ^ (-(12 : ℝ)))) =
                        B_om_fac * (max (M_Cφ * B_phi_shift) B_phi_fac * (Z_prev / D_next) * (1 + |x - piProj θ (P - P_q)|) ^ (-(12 : ℝ))) := by ring
                    _ ≤ (max 1 B_om_fac * B_delta_prod) * (max (M_Cφ * B_phi_shift) B_phi_fac * (Z_prev / D_next) * (1 + |x - piProj θ (P - P_q)|) ^ (-(12 : ℝ))) :=
                        mul_le_mul_of_nonneg_right h1' htail_nn
                    _ = _ := by ring
          · rw [if_neg hab0] at h2
            have h2z : ‖iteratedDeriv (a - b) f2 s‖ = 0 := le_antisymm h2 (norm_nonneg _)
            rw [h2z, zero_mul, mul_zero]
            exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hB1_nn hB2_nn) hB3_nn) hZD_nn) hdec_nn
        · -- `m ≥ 1`: factor `f2` ALREADY supplies `B_delta_prod * (Z_prev / D_next)`!
          simp only [hm0, ite_false] at h2
          have h1' : ‖iteratedDeriv b f1 s‖ ≤ max 1 B_om_fac := by
            refine h1.trans ?_
            split_ifs
            · exact le_max_left _ _
            · have hBom_nn : 0 ≤ B_om_fac := by
                dsimp only [B_om_fac]
                have h1' : 0 ≤ K_f := by dsimp only [K_f]; linarith [Finset.sum_nonneg (s := Finset.Icc 1 6) fun l _ => (hK_faa_pos l).le]
                have h2' : 0 ≤ M_Cd := by dsimp only [M_Cd]; linarith [Finset.sum_nonneg (s := Finset.Icc 1 6) fun l _ => show (0:ℝ) ≤ C_deriv l by linarith [hC_deriv l]]
                positivity
              exact (mul_le_of_le_one_right hBom_nn hZD_le1).trans (le_max_right _ _)
          have h3' : ‖iteratedDeriv (k - a) f3 s‖ ≤ max (M_Cφ * B_phi_shift) B_phi_fac * (1 + |x - piProj θ (P - P_q)|) ^ (-(12 : ℝ)) := by
            refine h3.trans (mul_le_mul_of_nonneg_right ?_ hdec_nn)
            split_ifs
            · exact le_max_left _ _
            · have hBphi_nn : 0 ≤ B_phi_fac := by
                dsimp only [B_phi_fac]
                have h1' : 0 ≤ K_f := by dsimp only [K_f]; linarith [Finset.sum_nonneg (s := Finset.Icc 1 6) fun l _ => (hK_faa_pos l).le]
                have h2' : 0 ≤ M_Cφ := by dsimp only [M_Cφ]; linarith [Finset.sum_nonneg (s := Finset.range 7) fun r _ => show (0:ℝ) ≤ Cφ r by linarith [hCφ1 r]]
                have h3' : 0 ≤ B_w_fac := by dsimp only [B_w_fac]; linarith [hC_kap6]
                have h4' : 0 ≤ B_phi_shift := by dsimp only [B_phi_shift]; positivity
                positivity
              exact (mul_le_of_le_one_right hBphi_nn hZD_le1).trans (le_max_right _ _)
          calc ‖iteratedDeriv b f1 s‖ * (‖iteratedDeriv (a - b) f2 s‖ * ‖iteratedDeriv (k - a) f3 s‖) ≤
                max 1 B_om_fac * ((B_delta_prod * (Z_prev / D_next)) *
                  (max (M_Cφ * B_phi_shift) B_phi_fac * (1 + |x - piProj θ (P - P_q)|) ^ (-(12 : ℝ)))) :=
              mul_le_mul h1' (mul_le_mul h2 h3' (norm_nonneg _) (mul_nonneg hB2_nn hZD_nn)) (by positivity) hB1_nn
            _ = _ := by ring
      calc ∑ b ∈ Finset.range (a + 1), _ ≤
            ∑ b ∈ Finset.range (a + 1),
              (Nat.choose a b : ℝ) * ((max 1 B_om_fac) * B_delta_prod * (max (M_Cφ * B_phi_shift) B_phi_fac) *
                (Z_prev / D_next) * (1 + |x - piProj θ (P - P_q)|) ^ (-(12 : ℝ))) := Finset.sum_le_sum hterm_b
        _ = (2 ^ a : ℝ) * ((max 1 B_om_fac) * B_delta_prod * (max (M_Cφ * B_phi_shift) B_phi_fac) *
              (Z_prev / D_next) * (1 + |x - piProj θ (P - P_q)|) ^ (-(12 : ℝ))) := by
            rw [← Finset.sum_mul]
            have hsum : (∑ b ∈ Finset.range (a + 1), Nat.choose a b) = 2 ^ a := Nat.sum_range_choose a
            have hcast : (∑ b ∈ Finset.range (a + 1), (Nat.choose a b : ℝ)) = ((2 ^ a : ℕ) : ℝ) := by exact_mod_cast hsum
            rw [hcast]; push_cast; rfl
        _ ≤ 64 * (max 1 B_om_fac) * B_delta_prod * (max (M_Cφ * B_phi_shift) B_phi_fac) *
              (Z_prev / D_next) * (1 + |x - piProj θ (P - P_q)|) ^ (-(12 : ℝ)) := by
            have h2a : (2 : ℝ) ^ a ≤ 64 := (pow_le_pow_right₀ (by norm_num) (by omega : a ≤ 6)).trans (by norm_num)
            have hnn : 0 ≤ (max 1 B_om_fac) * B_delta_prod * (max (M_Cφ * B_phi_shift) B_phi_fac) *
                (Z_prev / D_next) * (1 + |x - piProj θ (P - P_q)|) ^ (-(12 : ℝ)) :=
              mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hB1_nn hB2_nn) hB3_nn) hZD_nn) hdec_nn
            calc (2 ^ a : ℝ) * ((max 1 B_om_fac) * B_delta_prod * (max (M_Cφ * B_phi_shift) B_phi_fac) *
                  (Z_prev / D_next) * (1 + |x - piProj θ (P - P_q)|) ^ (-(12 : ℝ))) ≤
                64 * ((max 1 B_om_fac) * B_delta_prod * (max (M_Cφ * B_phi_shift) B_phi_fac) *
                  (Z_prev / D_next) * (1 + |x - piProj θ (P - P_q)|) ^ (-(12 : ℝ))) :=
              mul_le_mul_of_nonneg_right h2a hnn
              _ = _ := by ring
    calc (Nat.choose k a : ℝ) * ‖∑ b ∈ Finset.range (a + 1), _‖ * ‖iteratedDeriv (k - a) f3 s‖ =
          (Nat.choose k a : ℝ) * (‖∑ b ∈ Finset.range (a + 1), _‖ * ‖iteratedDeriv (k - a) f3 s‖) := by ring
      _ ≤ (Nat.choose k a : ℝ) * (64 * (max 1 B_om_fac) * B_delta_prod * (max (M_Cφ * B_phi_shift) B_phi_fac) *
            (Z_prev / D_next) * (1 + |x - piProj θ (P - P_q)|) ^ (-(12 : ℝ))) :=
          mul_le_mul_of_nonneg_left hinner_sum (Nat.cast_nonneg _)
      _ = _ := by ring
  refine (norm_sum_le _ _).trans ?_
  calc ∑ a ∈ Finset.range (k + 1), _ ≤
        ∑ a ∈ Finset.range (k + 1),
          (Nat.choose k a : ℝ) * (64 * (max 1 B_om_fac) * B_delta_prod * (max (M_Cφ * B_phi_shift) B_phi_fac)) *
            (Z_prev / D_next) * (1 + |x - piProj θ (P - P_q)|) ^ (-(12 : ℝ)) := Finset.sum_le_sum hterm_all
    _ = (2 ^ k : ℝ) * ((64 * (max 1 B_om_fac) * B_delta_prod * (max (M_Cφ * B_phi_shift) B_phi_fac)) *
          (Z_prev / D_next) * (1 + |x - piProj θ (P - P_q)|) ^ (-(12 : ℝ))) := by
        have hpull : ∑ a ∈ Finset.range (k + 1),
            (Nat.choose k a : ℝ) * (64 * (max 1 B_om_fac) * B_delta_prod * (max (M_Cφ * B_phi_shift) B_phi_fac)) *
              (Z_prev / D_next) * (1 + |x - piProj θ (P - P_q)|) ^ (-(12 : ℝ)) =
            (∑ a ∈ Finset.range (k + 1), (Nat.choose k a : ℝ)) *
              ((64 * (max 1 B_om_fac) * B_delta_prod * (max (M_Cφ * B_phi_shift) B_phi_fac)) *
                (Z_prev / D_next) * (1 + |x - piProj θ (P - P_q)|) ^ (-(12 : ℝ))) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ => by ring
        rw [hpull]
        have hsum : (∑ a ∈ Finset.range (k + 1), Nat.choose k a) = 2 ^ k := Nat.sum_range_choose k
        have hcast : (∑ a ∈ Finset.range (k + 1), (Nat.choose k a : ℝ)) = ((2 ^ k : ℕ) : ℝ) := by exact_mod_cast hsum
        rw [hcast]; push_cast; rfl
    _ ≤ C_pt * (Z_prev / D_next) * (1 + |x - piProj θ (P - P_q)|) ^ (-(12 : ℝ)) := by
        have h2k : (2 : ℝ) ^ k ≤ 64 := (pow_le_pow_right₀ (by norm_num) hk).trans (by norm_num)
        have hnn : 0 ≤ (64 * (max 1 B_om_fac) * B_delta_prod * (max (M_Cφ * B_phi_shift) B_phi_fac)) *
            (Z_prev / D_next) * (1 + |x - piProj θ (P - P_q)|) ^ (-(12 : ℝ)) :=
          mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hB1_nn) hB2_nn) hB3_nn) hZD_nn) hdec_nn
        have hle1 : (2 ^ k : ℝ) * ((64 * (max 1 B_om_fac) * B_delta_prod * (max (M_Cφ * B_phi_shift) B_phi_fac)) *
              (Z_prev / D_next) * (1 + |x - piProj θ (P - P_q)|) ^ (-(12 : ℝ))) ≤
            (64 * 64 * (max 1 B_om_fac) * B_delta_prod * (max (M_Cφ * B_phi_shift) B_phi_fac)) *
              (Z_prev / D_next) * (1 + |x - piProj θ (P - P_q)|) ^ (-(12 : ℝ)) := by
          calc _ ≤ 64 * ((64 * (max 1 B_om_fac) * B_delta_prod * (max (M_Cφ * B_phi_shift) B_phi_fac)) *
                (Z_prev / D_next) * (1 + |x - piProj θ (P - P_q)|) ^ (-(12 : ℝ))) := mul_le_mul_of_nonneg_right h2k hnn
            _ = _ := by ring
        refine hle1.trans ?_
        have hC : 64 * 64 * (max 1 B_om_fac) * B_delta_prod * (max (M_Cφ * B_phi_shift) B_phi_fac) ≤ C_pt := le_max_right _ _
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC hZD_nn) hdec_nn


end S3Asm3

namespace S3Asm4

private def kappaD_a4 (D : ℝ) (v : ℝ × ℝ) : ℝ :=
  (v.1 ^ 2 + v.2 ^ 2) / (1 + Real.sqrt (1 - (v.1 ^ 2 + v.2 ^ 2) / D ^ 2))

private def capOmega_a4 (D : ℝ) (θ e₁ e₂ : Space 3) (v : ℝ × ℝ) : Space 3 :=
  Real.sqrt (1 - (v.1 ^ 2 + v.2 ^ 2) / D ^ 2) • θ + (v.1 / D) • e₁ + (v.2 / D) • e₂

private def chartL_a4 (D : ℝ) (θ : Space 3) (P : Param 3) : Param 3 :=
  ((1 / D) • orthProj θ P.1 + ((1 / D ^ 2) * inner ℝ P.1 θ) • θ, piProj θ P)

private def deltaCoord_a4 (D : ℝ) (θ e₁ e₂ : Space 3) (P P_q : Param 3) (v : ℝ × ℝ) (i : Fin 4) : ℝ :=
  let Q := chartL_a4 D θ (P - P_q)
  match i with
  | 0 => inner ℝ Q.1 θ
  | 1 => inner ℝ Q.1 e₁
  | 2 => inner ℝ Q.1 e₂
  | 3 => -v.1 * inner ℝ Q.1 e₁ - v.2 * inner ℝ Q.1 e₂ + inner ℝ Q.1 θ * kappaD_a4 D v

/-- If `F : ℝ × ℝ → ℂ` is `C^∞` on `U × ℝ` (`U` open), then `(t, y) ↦ iteratedDeriv k (fun s => F (s, y)) t`
is continuous on `U × ℝ`. -/
private lemma continuousOn_iteratedDeriv_fst {U : Set ℝ} (hU : IsOpen U) {F : ℝ × ℝ → ℂ}
    (hF : ContDiffOn ℝ (∞ : WithTop ℕ∞) F (U ×ˢ Set.univ)) (k : ℕ) :
    ContinuousOn (fun p : ℝ × ℝ => iteratedDeriv k (fun s => F (s, p.2)) p.1) (U ×ˢ Set.univ) := by
  have hopen : IsOpen (U ×ˢ (Set.univ : Set ℝ)) := hU.prod isOpen_univ
  have heq : ∀ (m : ℕ) (p : ℝ × ℝ), p ∈ U ×ˢ (Set.univ : Set ℝ) →
      iteratedDeriv m (fun s => F (s, p.2)) p.1 =
        (iteratedFDeriv ℝ m F p) (fun _ => ((1 : ℝ), (0 : ℝ))) := by
    intro m
    induction m with
    | zero => intro p _; simp [iteratedDeriv_zero, iteratedFDeriv_zero_apply]
    | succ m ih =>
      intro p hp
      rw [iteratedDeriv_succ]
      have hev : iteratedDeriv m (fun s => F (s, p.2)) =ᶠ[nhds p.1]
          fun s => (iteratedFDeriv ℝ m F (s, p.2)) (fun _ => ((1 : ℝ), (0 : ℝ))) :=
        Filter.eventually_of_mem (hU.mem_nhds hp.1) fun s hs => ih (s, p.2) ⟨hs, trivial⟩
      rw [hev.deriv_eq]
      have hcd_m : ContDiffAt ℝ (∞ : WithTop ℕ∞) (iteratedFDeriv ℝ m F) p :=
        ((hF.contDiffAt (hopen.mem_nhds hp)).iteratedFDeriv_right (i := m) (by simp))
      have hfd := (hcd_m.differentiableAt (by simp)).hasFDerivAt
      have hline : HasDerivAt (fun s : ℝ => (s, p.2)) ((1 : ℝ), (0 : ℝ)) p.1 :=
        (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
      have hev_clm := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin m => ℝ × ℝ) ℂ
        (fun _ => ((1 : ℝ), (0 : ℝ)))).hasFDerivAt (x := iteratedFDeriv ℝ m F p)
      have hcomp := (hev_clm.comp p hfd).comp_hasDerivAt p.1 hline
      have hd := hcomp.deriv
      change deriv (fun s => (iteratedFDeriv ℝ m F (s, p.2)) (fun _ => ((1 : ℝ), (0 : ℝ)))) p.1 = _ at hd
      rw [hd]
      simp only [ContinuousLinearMap.comp_apply, ContinuousMultilinearMap.apply_apply,
        iteratedFDeriv_succ_eq_comp_left, Function.comp_apply,
        continuousMultilinearCurryLeftEquiv_symm_apply]
      rfl
  have hcont_rhs : ContinuousOn (fun p : ℝ × ℝ => (iteratedFDeriv ℝ k F p) (fun _ => ((1 : ℝ), (0 : ℝ))))
      (U ×ˢ Set.univ) := by
    have h1 : ContinuousOn (iteratedFDeriv ℝ k F) (U ×ˢ Set.univ) := by
      have h2 := hF.continuousOn_iteratedFDerivWithin (m := k) (by simp) hopen.uniqueDiffOn
      refine h2.congr fun p hp => ?_
      exact (iteratedFDerivWithin_of_isOpen k hopen hp).symm
    exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => ℝ × ℝ) ℂ
      (fun _ => ((1 : ℝ), (0 : ℝ)))).continuous.comp_continuousOn h1
  exact hcont_rhs.congr (fun p hp => heq k p hp)

/-- Cap cutoff `ψ_θ (capOmega D θ e₁ e₂ v)` vanishes for `4 < v.1^2 + v.2^2` (and hence for `21/5 < v.1^2 + v.2^2`),
and its 1D-slice derivatives of order `0..6` are uniformly bounded by `C_ψ` on `s^2 + c^2 < 6`. -/
private lemma psi_capOmega_bounds
    (C_cap : ℕ → ℝ) (hC_cap : ∀ m, 1 ≤ C_cap m)
    (hfaa : ∀ k : ℕ, 1 ≤ k → ∃ K : ℝ, 0 < K ∧
      ∀ {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
        [NormedAddCommGroup F] [NormedSpace ℝ F]
        {f : E → F} {γ : ℝ → E} {s : ℝ},
        ContDiff ℝ (∞ : WithTop ℕ∞) f →
        ContDiffAt ℝ (∞ : WithTop ℕ∞) γ s →
        ∀ {Mf : ℕ → ℝ} {Bγ : ℝ}, (∀ j, 0 ≤ Mf j) → 0 ≤ Bγ →
        (∀ j, 1 ≤ j → j ≤ k → ‖iteratedFDeriv ℝ j f (γ s)‖ ≤ Mf j) →
        (∀ r, 1 ≤ r → r ≤ k → ‖iteratedDeriv r γ s‖ ≤ Bγ) →
        ‖iteratedDeriv k (fun t => f (γ t)) s‖ ≤ K * ∑ j ∈ Finset.Icc 1 k, Mf j * Bγ ^ j)
    {C_om : ℝ} (hC_om : 1 ≤ C_om)
    (hcap_bd : ∀ (D c s : ℝ), 10 ≤ D → s ^ 2 + c ^ 2 < 9 →
      ∀ {θ e₁ e₂ : Space 3}, ‖θ‖ = 1 → ‖e₁‖ = 1 → ‖e₂‖ = 1 →
        ContDiffAt ℝ (∞ : WithTop ℕ∞) (fun t => capOmega_a4 D θ e₁ e₂ (t, c)) s ∧
        ∀ k, 1 ≤ k → k ≤ 6 → ‖iteratedDeriv k (fun t => capOmega_a4 D θ e₁ e₂ (t, c)) s‖ ≤ C_om / D) :
    ∃ C_ψ : ℝ, 1 ≤ C_ψ ∧
      ∀ {D : ℝ}, 10 ≤ D → ∀ {θ e₁ e₂ : Space 3},
        ‖θ‖ = 1 → ‖e₁‖ = 1 → ‖e₂‖ = 1 →
        inner ℝ θ e₁ = 0 → inner ℝ θ e₂ = 0 → inner ℝ e₁ e₂ = 0 →
        ∀ {ψ_θ : Space 3 → ℝ},
          ContDiff ℝ (∞ : WithTop ℕ∞) ψ_θ →
          (∀ u, 0 ≤ ψ_θ u ∧ ψ_θ u ≤ 1) →
          (∀ u, ψ_θ u ≠ 0 → ‖u - θ‖ ≤ 2 / D) →
          (∀ m ≤ 6, ∀ u, ‖iteratedFDeriv ℝ m ψ_θ u‖ ≤ C_cap m * D ^ m) →
          (∀ v : ℝ × ℝ, 4 < v.1 ^ 2 + v.2 ^ 2 → ψ_θ (capOmega_a4 D θ e₁ e₂ v) = 0) ∧
          (∀ c s : ℝ, s ^ 2 + c ^ 2 < 6 →
            ContDiffAt ℝ (∞ : WithTop ℕ∞) (fun t => (ψ_θ (capOmega_a4 D θ e₁ e₂ (t, c)) : ℂ)) s ∧
            ∀ k ≤ 6, ‖iteratedDeriv k (fun t => (ψ_θ (capOmega_a4 D θ e₁ e₂ (t, c)) : ℂ)) s‖ ≤ C_ψ) := by
  let K_faa : ℕ → ℝ := fun k => if h : 1 ≤ k then (hfaa k h).choose else 1
  have hK_faa_pos : ∀ k, 0 < K_faa k := fun k => by
    dsimp only [K_faa]; by_cases h : 1 ≤ k
    · rw [dif_pos h]; exact (hfaa k h).choose_spec.1
    · rw [dif_neg h]; exact zero_lt_one
  let K_f : ℝ := 1 + ∑ k ∈ Finset.Icc 1 6, K_faa k
  let M_Cc : ℝ := 1 + ∑ j ∈ Finset.Icc 1 6, C_cap j
  let C_ψ : ℝ := max 1 (6 * K_f * M_Cc * C_om ^ 6)
  refine ⟨C_ψ, le_max_left _ _, fun {D} hD {θ e₁ e₂} hθ he1 he2 hθ1 hθ2 h12 {ψ_θ} hψ_cd hψ_bd hψ_supp hψ_deriv => ?_⟩
  have h1θ : inner ℝ e₁ θ = 0 := by rw [real_inner_comm]; exact hθ1
  have h2θ : inner ℝ e₂ θ = 0 := by rw [real_inner_comm]; exact hθ2
  have h21 : inner ℝ e₂ e₁ = 0 := by rw [real_inner_comm]; exact h12
  constructor
  · intro v hv
    by_contra hne
    have hclose := hψ_supp _ hne
    have hsq : (v.1 / D) ^ 2 + (v.2 / D) ^ 2 ≤ ‖capOmega_a4 D θ e₁ e₂ v - θ‖ ^ 2 := by
      have hdiff : capOmega_a4 D θ e₁ e₂ v - θ =
          (Real.sqrt (1 - (v.1 ^ 2 + v.2 ^ 2) / D ^ 2) - 1) • θ + (v.1 / D) • e₁ + (v.2 / D) • e₂ := by
        unfold capOmega_a4; rw [sub_smul, one_smul]; abel
      rw [hdiff, ← real_inner_self_eq_norm_sq]
      simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real, real_inner_self_eq_norm_sq, hθ, he1, he2, one_pow,
        hθ1, hθ2, h12, h1θ, h2θ, h21, mul_zero, add_zero, zero_add, mul_one]
      nlinarith [sq_nonneg (Real.sqrt (1 - (v.1 ^ 2 + v.2 ^ 2) / D ^ 2) - 1)]
    have hclose_sq : ‖capOmega_a4 D θ e₁ e₂ v - θ‖ ^ 2 ≤ (2 / D) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hclose 2
    have hDne : D ≠ 0 := by linarith
    have heq : (v.1 / D) ^ 2 + (v.2 / D) ^ 2 = (v.1 ^ 2 + v.2 ^ 2) / D ^ 2 := by field_simp [hDne]
    have h4 : (2 / D) ^ 2 = 4 / D ^ 2 := by field_simp [hDne]; ring
    have hle : (v.1 ^ 2 + v.2 ^ 2) / D ^ 2 ≤ 4 / D ^ 2 := by linarith
    have hle' : v.1 ^ 2 + v.2 ^ 2 ≤ 4 := by
      have := mul_le_mul_of_nonneg_right hle (sq_nonneg D)
      rwa [div_mul_cancel₀ _ (pow_ne_zero 2 hDne), div_mul_cancel₀ _ (pow_ne_zero 2 hDne)] at this
    linarith
  · intro c s hsc
    have hcap_s := hcap_bd D c s hD (by linarith) hθ he1 he2
    have hψC_cd : ContDiff ℝ (∞ : WithTop ℕ∞) (fun u : Space 3 => (ψ_θ u : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp hψ_cd
    refine ⟨hψC_cd.contDiffAt.comp s hcap_s.1, fun k hk => ?_⟩
    cases k with
    | zero =>
      simp only [iteratedDeriv_zero, Complex.norm_real, Real.norm_of_nonneg (hψ_bd _).1]
      exact (hψ_bd _).2.trans (le_max_left _ _)
    | succ k =>
      have hψC_deriv : ∀ j, 1 ≤ j → j ≤ k + 1 → ∀ u, ‖iteratedFDeriv ℝ j (fun w => (ψ_θ w : ℂ)) u‖ ≤ C_cap j * D ^ j := by
        intro j _ hj u
        have hle := Complex.ofRealCLM.norm_iteratedFDeriv_comp_left (hψ_cd.contDiffAt (x := u)) (mod_cast (le_top : (j : ℕ∞) ≤ ⊤))
        have hclm : ‖Complex.ofRealCLM‖ ≤ 1 := by
          refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
          simp
        refine hle.trans ?_
        calc ‖Complex.ofRealCLM‖ * ‖iteratedFDeriv ℝ j ψ_θ u‖ ≤ 1 * (C_cap j * D ^ j) :=
              mul_le_mul hclm (hψ_deriv j (by omega) u) (norm_nonneg _) zero_le_one
          _ = C_cap j * D ^ j := one_mul _
      have h1 := (hfaa (k + 1) (by omega)).choose_spec.2 hψC_cd hcap_s.1
        (Mf := fun l => C_cap l * D ^ l) (Bγ := C_om / D)
        (fun l => mul_nonneg (by linarith [hC_cap l]) (pow_nonneg (by linarith) l)) (by positivity)
        (fun l hl1 hl => hψC_deriv l hl1 hl _)
        (fun r hr1 hr => hcap_s.2 r hr1 (by omega))
      have hK_eq : (hfaa (k + 1) (by omega)).choose = K_faa (k + 1) := by dsimp only [K_faa]; rw [dif_pos (by omega)]
      rw [hK_eq] at h1
      have hK_le : K_faa (k + 1) ≤ K_f := by
        dsimp only [K_f]
        have hmem : k + 1 ∈ Finset.Icc 1 6 := Finset.mem_Icc.mpr ⟨by omega, hk⟩
        have hle := Finset.single_le_sum (s := Finset.Icc 1 6) (f := K_faa) (fun l _ => (hK_faa_pos l).le) hmem
        linarith
      have hDne : D ≠ 0 := by linarith
      have hM_Cc_nn : 0 ≤ M_Cc := by
        dsimp only [M_Cc]; linarith [Finset.sum_nonneg (s := Finset.Icc 1 6) fun r _ => show (0:ℝ) ≤ C_cap r by linarith [hC_cap r]]
      have hsum_le : ∑ l ∈ Finset.Icc 1 (k + 1), C_cap l * D ^ l * (C_om / D) ^ l ≤ 6 * M_Cc * C_om ^ 6 := by
        have hterm : ∀ l ∈ Finset.Icc 1 (k + 1), C_cap l * D ^ l * (C_om / D) ^ l ≤ M_Cc * C_om ^ 6 := by
          intro l hl
          rw [Finset.mem_Icc] at hl
          have hCl : C_cap l ≤ M_Cc := by
            dsimp only [M_Cc]
            have hmem : l ∈ Finset.Icc 1 6 := Finset.mem_Icc.mpr ⟨hl.1, by omega⟩
            have hle := Finset.single_le_sum (s := Finset.Icc 1 6) (f := C_cap) (fun r _ => by linarith [hC_cap r]) hmem
            linarith
          have hCom : C_om ^ l ≤ C_om ^ 6 := pow_le_pow_right₀ hC_om (by omega)
          have hcancel : C_cap l * D ^ l * (C_om / D) ^ l = C_cap l * C_om ^ l := by
            rw [div_pow]; field_simp [hDne]
          rw [hcancel]
          exact mul_le_mul hCl hCom (by positivity) hM_Cc_nn
        calc ∑ l ∈ Finset.Icc 1 (k + 1), _ ≤ ∑ _l ∈ Finset.Icc 1 (k + 1), (M_Cc * C_om ^ 6) := Finset.sum_le_sum hterm
          _ = ((k + 1 : ℕ) : ℝ) * (M_Cc * C_om ^ 6) := by rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
          _ ≤ 6 * (M_Cc * C_om ^ 6) := mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (by positivity)
          _ = 6 * M_Cc * C_om ^ 6 := by ring
      have hK_nn : 0 ≤ K_f := by
        dsimp only [K_f]; linarith [Finset.sum_nonneg (s := Finset.Icc 1 6) fun l _ => (hK_faa_pos l).le]
      refine h1.trans ?_
      calc K_faa (k + 1) * ∑ l ∈ Finset.Icc 1 (k + 1), _ ≤ K_f * (6 * M_Cc * C_om ^ 6) :=
            mul_le_mul hK_le hsum_le (Finset.sum_nonneg fun l _ => by have := hC_cap l; positivity) hK_nn
        _ = 6 * K_f * M_Cc * C_om ^ 6 := by ring
        _ ≤ C_ψ := le_max_right _ _

/-- `C^0` bound for `h_q(v, n + y)` on `v.1^2 + v.2^2 ≤ 21/5`, `y ∈ [-2, 2]`, via `exists_reproducing_kernel_1d`,
`square_avg_bound_2d`, `integral_one_add_abs_neg12_le`, and `single_point_wave_slice_deriv_bound`! -/
private lemma step1_h0_c0_bound
    (φ_prev K_prev : SchwartzMap ℝ ℂ)
    (hK_repro : ∀ s : ℝ, φ_prev s = ∫ t : ℝ, K_prev (s - t) * φ_prev t)
    {C_peet : ℝ} (hC_peet : 0 < C_peet)
    (hpeet : ∀ n s : ℝ, ∫ t : ℝ, (1 + |n - t|) ^ (-(12 : ℝ)) * (1 + |t - s|) ^ (-(12 : ℝ)) ≤
      C_peet * (1 + |n - s|) ^ (-(12 : ℝ)))
    (hsq_avg : ∀ (f : ℝ × ℝ → ℂ), ContinuousOn f {w : ℝ × ℝ | w.1 ^ 2 + w.2 ^ 2 < 6} →
      IntegrableOn (fun w : ℝ × ℝ => ‖f w‖) {w : ℝ × ℝ | w.1 ^ 2 + w.2 ^ 2 < 6} volume →
      ∀ {M₁ M₂ : ℝ}, 0 ≤ M₁ → 0 ≤ M₂ →
      (∀ w : ℝ × ℝ, w.1 ^ 2 + w.2 ^ 2 < 6 →
        DifferentiableAt ℝ (fun s => f (s, w.2)) w.1 ∧ ‖deriv (fun s => f (s, w.2)) w.1‖ ≤ M₁) →
      (∀ w : ℝ × ℝ, w.1 ^ 2 + w.2 ^ 2 < 6 →
        DifferentiableAt ℝ (fun s => f (w.1, s)) w.2 ∧ ‖deriv (fun s => f (w.1, s)) w.2‖ ≤ M₂) →
      ∀ {v : ℝ × ℝ}, v.1 ^ 2 + v.2 ^ 2 ≤ 21 / 5 →
      ‖f v‖ ≤ 4 * (∫ w in {w : ℝ × ℝ | w.1 ^ 2 + w.2 ^ 2 < 6}, ‖f w‖) + (1 / 4) * M₁ + (1 / 4) * M₂)
    {C_pt : ℝ} (hC_pt : 1 ≤ C_pt) :
    ∃ C_c0 : ℝ, 1 ≤ C_c0 ∧
      ∀ {Z_prev D_next : ℝ}, 1 ≤ Z_prev → 10 ≤ D_next →
        ∀ {θ e₁ e₂ : Space 3}, ‖θ‖ = 1 →
        ∀ (S_q : Finset (Param 3)) (P_q : Param 3) (a : Param 3 → ℂ) (b_prev : Param 3 → Space 3 → ℂ),
          (∀ P ∈ S_q, ‖a P‖ ≤ 1) →
          (∀ P ∈ S_q, Continuous (b_prev P)) →
          let h_q : (ℝ × ℝ) → ℝ → ℂ := fun w t =>
            ∑ P ∈ S_q, a P * b_prev P (capOmega_a4 D_next θ e₁ e₂ w) *
              φ_prev (t - piProj (capOmega_a4 D_next θ e₁ e₂ w) (P - P_q))
          (∀ w : ℝ × ℝ, w.1 ^ 2 + w.2 ^ 2 < 6 → ∀ t : ℝ,
            DifferentiableAt ℝ (fun s => h_q (s, w.2) t) w.1 ∧
            ‖deriv (fun s => h_q (s, w.2) t) w.1‖ ≤
              C_pt * (Z_prev / D_next) * ∑ P ∈ S_q, (1 + |t - piProj θ (P - P_q)|) ^ (-(12 : ℝ)) ∧
            DifferentiableAt ℝ (fun s => h_q (w.1, s) t) w.2 ∧
            ‖deriv (fun s => h_q (w.1, s) t) w.2‖ ≤
              C_pt * (Z_prev / D_next) * ∑ P ∈ S_q, (1 + |t - piProj θ (P - P_q)|) ^ (-(12 : ℝ))) →
          ∀ (n : ℤ) (v : ℝ × ℝ) (y : ℝ), v.1 ^ 2 + v.2 ^ 2 ≤ 21 / 5 → y ∈ Set.Icc (-2 : ℝ) 2 →
            IntegrableOn (fun p : (ℝ × ℝ) × ℝ => (1 + |(n : ℝ) - p.2|) ^ (-(12 : ℝ)) * ‖h_q p.1 p.2‖)
              ({w : ℝ × ℝ | w.1 ^ 2 + w.2 ^ 2 < 6} ×ˢ Set.univ) volume →
            ‖h_q v ((n : ℝ) + y)‖ ≤
              C_c0 * ((∫ w in {w : ℝ × ℝ | w.1 ^ 2 + w.2 ^ 2 < 6},
                  ∫ t : ℝ, (1 + |(n : ℝ) - t|) ^ (-(12 : ℝ)) * ‖h_q w t‖) +
                (Z_prev / D_next) * ∑ P ∈ S_q, (1 + |(n : ℝ) - piProj θ (P - P_q)|) ^ (-(12 : ℝ))) := by
  -- Extract decay `‖K_prev u‖ ≤ M_K * (1 + |u|)^{-12}`
  obtain ⟨C0, hC0⟩ := K_prev.decay' 0 0
  obtain ⟨C12, hC12⟩ := K_prev.decay' 12 0
  let M_K : ℝ := max 1 (2 ^ (12 : ℕ) * (max 0 C0 + max 0 C12))
  have hK_dec : ∀ u : ℝ, ‖K_prev u‖ ≤ M_K * (1 + |u|) ^ (-(12 : ℝ)) := by
    intro u
    have hpos : 0 < (1 + |u|) ^ 12 := by positivity
    rw [show (1 + |u|) ^ (-(12 : ℝ)) = ((1 + |u|) ^ 12)⁻¹ by
      rw [Real.rpow_neg (by linarith [abs_nonneg u]), ← Real.rpow_natCast]; norm_num]
    rw [← div_eq_mul_inv, le_div_iff₀ hpos]
    have hpow : (1 + |u|) ^ 12 ≤ 2 ^ 12 * (1 + |u| ^ 12) := by
      rcases le_or_gt |u| 1 with hle | hgt
      · have h1 : (1 + |u|) ^ 12 ≤ 2 ^ 12 := pow_le_pow_left₀ (by linarith [abs_nonneg u]) (by linarith) 12
        nlinarith [pow_nonneg (abs_nonneg u) 12]
      · have h1 : (1 + |u|) ^ 12 ≤ (2 * |u|) ^ 12 := pow_le_pow_left₀ (by linarith [abs_nonneg u]) (by linarith) 12
        rw [mul_pow] at h1; linarith
    have hb0 : ‖K_prev u‖ ≤ max 0 C0 := by
      have := hC0 u; simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at this; exact this.trans (le_max_right _ _)
    have hb12 : |u| ^ 12 * ‖K_prev u‖ ≤ max 0 C12 := by
      have := hC12 u; simp only [Real.norm_eq_abs, norm_iteratedFDeriv_zero] at this; exact this.trans (le_max_right _ _)
    calc ‖K_prev u‖ * (1 + |u|) ^ 12 ≤ ‖K_prev u‖ * (2 ^ 12 * (1 + |u| ^ 12)) := mul_le_mul_of_nonneg_left hpow (norm_nonneg _)
      _ = 2 ^ 12 * (‖K_prev u‖ + |u| ^ 12 * ‖K_prev u‖) := by ring
      _ ≤ 2 ^ 12 * (max 0 C0 + max 0 C12) := mul_le_mul_of_nonneg_left (add_le_add hb0 hb12) (by positivity)
      _ ≤ M_K := le_max_right _ _
  let C_shift : ℝ := 3 ^ 12 * M_K
  let C_c0 : ℝ := max 1 (C_shift * max 4 (C_pt * C_peet))
  refine ⟨C_c0, le_max_left _ _, fun {Z_prev D_next} hZ1 hDn10 {θ e₁ e₂} hθ S_q P_q a b_prev ha hb_cont hderiv n v y hv hy hint_prod => ?_⟩
  let h_q : (ℝ × ℝ) → ℝ → ℂ := fun w t =>
    ∑ P ∈ S_q, a P * b_prev P (capOmega_a4 D_next θ e₁ e₂ w) *
      φ_prev (t - piProj (capOmega_a4 D_next θ e₁ e₂ w) (P - P_q))
  -- Step 1: Reproduce `h_q v (n + y) = ∫ t, K_prev (n + y - t) * h_q v t`
  have hrepro_hq : h_q v ((n : ℝ) + y) = ∫ t : ℝ, K_prev ((n : ℝ) + y - t) * h_q v t := by
    dsimp only [h_q]
    have hint_P : ∀ P ∈ S_q, Integrable (fun t : ℝ =>
        K_prev ((n : ℝ) + y - t) * (a P * b_prev P (capOmega_a4 D_next θ e₁ e₂ v) *
          φ_prev (t - piProj (capOmega_a4 D_next θ e₁ e₂ v) (P - P_q)))) volume := by
      intro P _
      have hK_int : Integrable (fun t : ℝ => K_prev ((n : ℝ) + y - t)) volume := by
        have hmp : MeasurePreserving (fun t : ℝ => (n : ℝ) + y - t) volume volume := by
          have hcomp := (measurePreserving_add_left (volume : Measure ℝ) ((n : ℝ) + y)).comp
            (Measure.measurePreserving_neg (volume : Measure ℝ))
          convert hcomp using 1; funext t; simp [Function.comp_apply, sub_eq_add_neg]
        exact (hmp.integrable_comp_emb (Homeomorph.subLeft ((n : ℝ) + y)).measurableEmbedding).mpr K_prev.integrable
      obtain ⟨Mφ, hMφ⟩ := φ_prev.decay' 0 0
      refine (hK_int.norm.mul_const (‖a P * b_prev P (capOmega_a4 D_next θ e₁ e₂ v)‖ * max 0 Mφ)).mono' ?_ (Eventually.of_forall fun t => ?_)
      · exact ((K_prev.continuous.comp (continuous_const.sub continuous_id)).mul
          (continuous_const.mul (φ_prev.continuous.comp (continuous_id.sub continuous_const)))).aestronglyMeasurable
      · rw [norm_mul, norm_mul, ← mul_assoc]
        have hφ_le : ‖φ_prev (t - piProj (capOmega_a4 D_next θ e₁ e₂ v) (P - P_q))‖ ≤ max 0 Mφ := by
          have := hMφ (t - piProj (capOmega_a4 D_next θ e₁ e₂ v) (P - P_q))
          simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at this; exact this.trans (le_max_right _ _)
        calc ‖K_prev ((n : ℝ) + y - t)‖ * ‖a P * b_prev P (capOmega_a4 D_next θ e₁ e₂ v)‖ *
              ‖φ_prev (t - piProj (capOmega_a4 D_next θ e₁ e₂ v) (P - P_q))‖ ≤
            ‖K_prev ((n : ℝ) + y - t)‖ * ‖a P * b_prev P (capOmega_a4 D_next θ e₁ e₂ v)‖ * max 0 Mφ :=
          mul_le_mul_of_nonneg_left hφ_le (by positivity)
          _ = _ := by ring
    have hmul_sum : (fun t : ℝ => K_prev ((n : ℝ) + y - t) * ∑ P ∈ S_q, a P * b_prev P (capOmega_a4 D_next θ e₁ e₂ v) *
          φ_prev (t - piProj (capOmega_a4 D_next θ e₁ e₂ v) (P - P_q))) =
        fun t => ∑ P ∈ S_q, K_prev ((n : ℝ) + y - t) * (a P * b_prev P (capOmega_a4 D_next θ e₁ e₂ v) *
          φ_prev (t - piProj (capOmega_a4 D_next θ e₁ e₂ v) (P - P_q))) := funext fun t => Finset.mul_sum _ _ _
    rw [hmul_sum]
    have hint_sum : ∀ (S : Finset (Param 3)) (F : Param 3 → ℝ → ℂ), (∀ P ∈ S, Integrable (F P) volume) →
        (∫ t : ℝ, ∑ P ∈ S, F P t) = ∑ P ∈ S, ∫ t : ℝ, F P t := by
      intro S F hF; induction S using Finset.induction_on with
      | empty => simp
      | insert P S hP ih =>
        simp_rw [Finset.sum_insert hP]
        have hs : Integrable (fun t => ∑ Q ∈ S, F Q t) volume := by
          have hFS : ∀ Q ∈ S, Integrable (F Q) volume := fun Q hQ => hF Q (Finset.mem_insert_of_mem hQ)
          clear ih hF hP P
          induction S using Finset.induction_on with
          | empty => simp
          | insert Q S' hQ ih' =>
            simp_rw [Finset.sum_insert hQ]
            exact (hFS Q (Finset.mem_insert_self Q S')).add
              (ih' fun R hR => hFS R (Finset.mem_insert_of_mem hR))
        rw [integral_add (hF P (Finset.mem_insert_self P S)) hs, ih fun Q hQ => hF Q (Finset.mem_insert_of_mem hQ)]
    rw [hint_sum S_q _ hint_P]
    refine Finset.sum_congr rfl fun P _ => ?_
    set sP := piProj (capOmega_a4 D_next θ e₁ e₂ v) (P - P_q)
    have hmp := (measurePreserving_add_right (volume : Measure ℝ) sP).integral_comp
      (Homeomorph.addRight sP).measurableEmbedding
      (fun t : ℝ => K_prev ((n : ℝ) + y - t) * (a P * b_prev P (capOmega_a4 D_next θ e₁ e₂ v) * φ_prev (t - sP)))
    rw [← hmp]
    have hrew : (fun u : ℝ => K_prev ((n : ℝ) + y - (u + sP)) * (a P * b_prev P (capOmega_a4 D_next θ e₁ e₂ v) * φ_prev (u + sP - sP))) =
        fun u => (a P * b_prev P (capOmega_a4 D_next θ e₁ e₂ v)) * (K_prev (((n : ℝ) + y - sP) - u) * φ_prev u) := by
      funext u
      have h1 : (n : ℝ) + y - (u + sP) = ((n : ℝ) + y - sP) - u := by ring
      have h2 : u + sP - sP = u := by ring
      rw [h1, h2]; ring
    rw [hrew, integral_const_mul, ← hK_repro]
  -- Step 2: Bound `‖K_prev (n + y - t)‖ ≤ C_shift * (1 + |n - t|)^{-12}` (since `|y| ≤ 2`)
  have hK_shift : ∀ t : ℝ, ‖K_prev ((n : ℝ) + y - t)‖ ≤ C_shift * (1 + |(n : ℝ) - t|) ^ (-(12 : ℝ)) := by
    intro t
    refine (hK_dec _).trans ?_
    have hy2 : |y| ≤ 2 := abs_le.mpr hy
    have htri : 1 + |(n : ℝ) - t| ≤ 3 * (1 + |(n : ℝ) + y - t|) := by
      have h1 : |(n : ℝ) - t| ≤ |(n : ℝ) + y - t| + |y| := by
        have : (n : ℝ) - t = ((n : ℝ) + y - t) + (-y) := by ring
        rw [this]; exact (abs_add_le _ _).trans (by rw [abs_neg])
      linarith [abs_nonneg ((n : ℝ) + y - t)]
    have hrp := Real.rpow_le_rpow_of_nonpos (by linarith [abs_nonneg ((n : ℝ) - t)]) htri (by norm_num : (-(12 : ℝ)) ≤ 0)
    rw [Real.mul_rpow (by norm_num) (by linarith [abs_nonneg ((n : ℝ) + y - t)])] at hrp
    have h3inv : (3 : ℝ) ^ (-(12 : ℝ)) * (3 ^ 12 : ℝ) = 1 := by
      rw [Real.rpow_neg (by norm_num), show (12 : ℝ) = ((12 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, inv_mul_cancel₀ (by norm_num)]
    have h1 : (1 + |(n : ℝ) + y - t|) ^ (-(12 : ℝ)) ≤ (3 ^ 12 : ℝ) * (1 + |(n : ℝ) - t|) ^ (-(12 : ℝ)) := by
      have hmul := mul_le_mul_of_nonneg_right hrp (by positivity : (0 : ℝ) ≤ 3 ^ 12)
      have heq : (1 + |(n : ℝ) + y - t|) ^ (-(12 : ℝ)) =
          ((3 : ℝ) ^ (-(12 : ℝ)) * (1 + |(n : ℝ) + y - t|) ^ (-(12 : ℝ))) * (3 ^ 12 : ℝ) := by
        calc (1 + |(n : ℝ) + y - t|) ^ (-(12 : ℝ)) =
              ((3 : ℝ) ^ (-(12 : ℝ)) * (3 ^ 12 : ℝ)) * (1 + |(n : ℝ) + y - t|) ^ (-(12 : ℝ)) := by rw [h3inv, one_mul]
          _ = ((3 : ℝ) ^ (-(12 : ℝ)) * (1 + |(n : ℝ) + y - t|) ^ (-(12 : ℝ))) * (3 ^ 12 : ℝ) := by ring
      calc (1 + |(n : ℝ) + y - t|) ^ (-(12 : ℝ)) =
            ((3 : ℝ) ^ (-(12 : ℝ)) * (1 + |(n : ℝ) + y - t|) ^ (-(12 : ℝ))) * (3 ^ 12 : ℝ) := heq
        _ ≤ (1 + |(n : ℝ) - t|) ^ (-(12 : ℝ)) * (3 ^ 12 : ℝ) := hmul
        _ = (3 ^ 12 : ℝ) * (1 + |(n : ℝ) - t|) ^ (-(12 : ℝ)) := mul_comm _ _
    have hMK_nn : 0 ≤ M_K := le_trans zero_le_one (le_max_left _ _)
    calc M_K * (1 + |(n : ℝ) + y - t|) ^ (-(12 : ℝ)) ≤ M_K * ((3 ^ 12 : ℝ) * (1 + |(n : ℝ) - t|) ^ (-(12 : ℝ))) :=
          mul_le_mul_of_nonneg_left h1 hMK_nn
      _ = C_shift * (1 + |(n : ℝ) - t|) ^ (-(12 : ℝ)) := by dsimp only [C_shift]; ring
  -- Step 3: For each `t`, bound `‖h_q v t‖` via `hsq_avg`, then multiply by `(1 + |n - t|)^{-12}` and integrate in `t`!
  let D6 : Set (ℝ × ℝ) := {w : ℝ × ℝ | w.1 ^ 2 + w.2 ^ 2 < 6}
  have hD6_meas : MeasurableSet D6 :=
    (isOpen_lt ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const).measurableSet
  have hcap_cont : Continuous (capOmega_a4 D_next θ e₁ e₂) := by
    unfold capOmega_a4
    exact (((Real.continuous_sqrt.comp (continuous_const.sub
      (((continuous_fst.pow 2).add (continuous_snd.pow 2)).div_const _))).smul continuous_const).add
      ((continuous_fst.div_const _).smul continuous_const)).add
      ((continuous_snd.div_const _).smul continuous_const)
  have hhq_cont_w : ∀ t : ℝ, Continuous (fun w : ℝ × ℝ => h_q w t) := fun t => by
    dsimp only [h_q]
    have hcsum : ∀ (S : Finset (Param 3)) (F : Param 3 → ℝ × ℝ → ℂ),
        (∀ P ∈ S, Continuous (F P)) → Continuous (fun w => ∑ P ∈ S, F P w) := by
      intro S F hF; induction S using Finset.induction_on with
      | empty => simpa using continuous_const
      | insert P S hP ih =>
        simp_rw [Finset.sum_insert hP]
        exact (hF P (Finset.mem_insert_self _ _)).add (ih fun Q hQ => hF Q (Finset.mem_insert_of_mem hQ))
    refine hcsum S_q _ fun P hP => ?_
    refine (continuous_const.mul ((hb_cont P hP).comp hcap_cont)).mul ?_
    exact φ_prev.continuous.comp (continuous_const.sub (continuous_const.add
      ((innerSL ℝ (P - P_q).1).continuous.comp hcap_cont)))
  have hD6_sub : D6 ⊆ Metric.closedBall (0 : ℝ × ℝ) 3 := by
    intro w hw
    rw [Metric.mem_closedBall, dist_zero_right]
    have h1 : |w.1| ≤ 3 := by
      have hsq : |w.1| ^ 2 ≤ 3 ^ 2 := by rw [sq_abs]; nlinarith [sq_nonneg w.2, show w.1^2 + w.2^2 < 6 from hw]
      nlinarith [abs_nonneg w.1]
    have h2 : |w.2| ≤ 3 := by
      have hsq : |w.2| ^ 2 ≤ 3 ^ 2 := by rw [sq_abs]; nlinarith [sq_nonneg w.1, show w.1^2 + w.2^2 < 6 from hw]
      nlinarith [abs_nonneg w.2]
    exact max_le (Real.norm_eq_abs _ ▸ h1) (Real.norm_eq_abs _ ▸ h2)
  have hD6_fin : (volume : Measure (ℝ × ℝ)) D6 ≠ ⊤ :=
    ne_top_of_le_ne_top measure_closedBall_lt_top.ne (measure_mono hD6_sub)
  have hhq_pt : ∀ t : ℝ,
      ‖h_q v t‖ ≤ 4 * (∫ w in D6, ‖h_q w t‖) +
        (1 / 2) * (C_pt * (Z_prev / D_next) * ∑ P ∈ S_q, (1 + |t - piProj θ (P - P_q)|) ^ (-(12 : ℝ))) := by
    intro t
    have hbd_w : IntegrableOn (fun w : ℝ × ℝ => ‖h_q w t‖) D6 volume :=
      ((hhq_cont_w t).norm.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set hD6_sub
    have hM_nn : 0 ≤ C_pt * (Z_prev / D_next) * ∑ P ∈ S_q, (1 + |t - piProj θ (P - P_q)|) ^ (-(12 : ℝ)) :=
      mul_nonneg (mul_nonneg (by linarith) (div_nonneg (by linarith) (by linarith)))
        (Finset.sum_nonneg fun P _ => Real.rpow_nonneg (by linarith [abs_nonneg (t - piProj θ (P - P_q))]) _)
    have havg := hsq_avg (fun w => h_q w t) (hhq_cont_w t).continuousOn hbd_w hM_nn hM_nn
      (fun w hw => ⟨(hderiv w hw t).1, (hderiv w hw t).2.1⟩)
      (fun w hw => ⟨(hderiv w hw t).2.2.1, (hderiv w hw t).2.2.2⟩) hv
    linarith
  -- Integrate `‖K_prev (n + y - t)‖ * ‖h_q v t‖` over `t`!
  have hint_prod' : Integrable (fun p : (ℝ × ℝ) × ℝ => (1 + |(n : ℝ) - p.2|) ^ (-(12 : ℝ)) * ‖h_q p.1 p.2‖)
      ((volume.restrict D6).prod volume) := by
    have hmeas_eq : (volume : Measure ((ℝ × ℝ) × ℝ)).restrict (D6 ×ˢ Set.univ) =
        (volume.restrict D6).prod volume := by
      rw [Measure.volume_eq_prod, ← Measure.restrict_univ (μ := (volume : Measure ℝ)), Measure.prod_restrict,
        Measure.restrict_univ]
    rwa [IntegrableOn, hmeas_eq] at hint_prod
  have hint_t1 : Integrable (fun t : ℝ => (1 + |(n : ℝ) - t|) ^ (-(12 : ℝ)) * (∫ w in D6, ‖h_q w t‖)) volume := by
    have h1 := hint_prod'.integral_prod_right
    refine h1.congr (Eventually.of_forall fun t => ?_)
    exact integral_const_mul ((1 + |(n : ℝ) - t|) ^ (-(12 : ℝ))) (fun w : ℝ × ℝ => ‖h_q w t‖)
  have hterm_int_all : ∀ P : Param 3, Integrable (fun t : ℝ =>
      (1 + |(n : ℝ) - t|) ^ (-(12 : ℝ)) * (1 + |t - piProj θ (P - P_q)|) ^ (-(12 : ℝ))) volume := by
    intro P
    have h1_int : Integrable (fun t : ℝ => (1 + |(n : ℝ) - t|) ^ (-(12 : ℝ))) volume := by
      have hbase := integrable_rpow_neg_one_add_norm_sq (E := ℝ) (μ := volume) (r := (12 : ℝ)) (by simp)
      have h0 : Integrable (fun u : ℝ => (1 + |u|) ^ (-(12 : ℝ))) volume :=
        hbase.mono' (((continuous_const.add continuous_abs).rpow_const (fun u => Or.inl (by show (1:ℝ) + |u| ≠ 0; linarith [abs_nonneg u]))).aestronglyMeasurable)
          (Eventually.of_forall fun u => by
            rw [Real.norm_of_nonneg (Real.rpow_nonneg (by linarith [abs_nonneg u]) _)]
            have h1 : 1 + ‖u‖ ^ 2 ≤ (1 + |u|) ^ 2 := by rw [Real.norm_eq_abs]; nlinarith [abs_nonneg u]
            have h2 := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < 1 + ‖u‖ ^ 2) h1 (by norm_num : (-(6 : ℝ)) ≤ 0)
            have heq1 : (1 + |u|) ^ (-(12 : ℝ)) = ((1 + |u|) ^ 2) ^ (-(6 : ℝ)) := by
              rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by linarith [abs_nonneg u])]; norm_num
            have heq2 : (1 + ‖u‖ ^ 2) ^ (-(12 : ℝ) / 2) = (1 + ‖u‖ ^ 2) ^ (-(6 : ℝ)) := by norm_num
            rw [heq1, heq2]; exact h2)
      have hmp : MeasurePreserving (fun t : ℝ => (n : ℝ) - t) volume volume := by
        have hcomp := (measurePreserving_add_left (volume : Measure ℝ) (n : ℝ)).comp
          (Measure.measurePreserving_neg (volume : Measure ℝ))
        convert hcomp using 1; funext t; simp [Function.comp_apply, sub_eq_add_neg]
      exact (hmp.integrable_comp_emb (Homeomorph.subLeft (n : ℝ)).measurableEmbedding).mpr h0
    refine h1_int.mono' ?_ (Eventually.of_forall fun t => ?_)
    · exact (((continuous_const.add (continuous_const.sub continuous_id).abs).rpow_const
        (fun t => Or.inl (by show (1:ℝ) + |(n:ℝ) - t| ≠ 0; linarith [abs_nonneg ((n:ℝ) - t)]))).mul
        ((continuous_const.add (continuous_id.sub continuous_const).abs).rpow_const
        (fun t => Or.inl (by show (1:ℝ) + |t - piProj θ (P - P_q)| ≠ 0; linarith [abs_nonneg (t - piProj θ (P - P_q))])))).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (by linarith [abs_nonneg ((n:ℝ) - t)]) _)
          (Real.rpow_nonneg (by linarith [abs_nonneg (t - piProj θ (P - P_q))]) _))]
      have hle1 : (1 + |t - piProj θ (P - P_q)|) ^ (-(12 : ℝ)) ≤ 1 := by
        calc (1 + |t - piProj θ (P - P_q)|) ^ (-(12 : ℝ)) ≤ (1 : ℝ) ^ (-(12 : ℝ)) :=
              Real.rpow_le_rpow_of_nonpos zero_lt_one (by linarith [abs_nonneg (t - piProj θ (P - P_q))]) (by norm_num)
          _ = 1 := Real.one_rpow _
      exact mul_le_of_le_one_right (Real.rpow_nonneg (by linarith [abs_nonneg ((n:ℝ) - t)]) _) hle1
  have hint_t2 : Integrable (fun t : ℝ => (1 + |(n : ℝ) - t|) ^ (-(12 : ℝ)) *
      ∑ P ∈ S_q, (1 + |t - piProj θ (P - P_q)|) ^ (-(12 : ℝ))) volume := by
    have hrew : (fun t : ℝ => (1 + |(n : ℝ) - t|) ^ (-(12 : ℝ)) * ∑ P ∈ S_q, (1 + |t - piProj θ (P - P_q)|) ^ (-(12 : ℝ))) =
        fun t => ∑ P ∈ S_q, (1 + |(n : ℝ) - t|) ^ (-(12 : ℝ)) * (1 + |t - piProj θ (P - P_q)|) ^ (-(12 : ℝ)) :=
      funext fun t => Finset.mul_sum _ _ _
    rw [hrew]
    have hsum_int : ∀ S : Finset (Param 3), Integrable (fun t : ℝ =>
        ∑ P ∈ S, (1 + |(n : ℝ) - t|) ^ (-(12 : ℝ)) * (1 + |t - piProj θ (P - P_q)|) ^ (-(12 : ℝ))) volume := by
      intro S; induction S using Finset.induction_on with
      | empty => simp
      | insert P S hP ih => simp_rw [Finset.sum_insert hP]; exact (hterm_int_all P).add ih
    exact hsum_int S_q
  have hint_dom : Integrable (fun t : ℝ => C_shift * (4 * ((1 + |(n : ℝ) - t|) ^ (-(12 : ℝ)) * ∫ w in D6, ‖h_q w t‖) +
      ((1 / 2) * (C_pt * (Z_prev / D_next))) *
        ((1 + |(n : ℝ) - t|) ^ (-(12 : ℝ)) * ∑ P ∈ S_q, (1 + |t - piProj θ (P - P_q)|) ^ (-(12 : ℝ))))) volume :=
    ((hint_t1.const_mul 4).add (hint_t2.const_mul _)).const_mul C_shift
  have hpt_int : ∀ t : ℝ, ‖K_prev ((n : ℝ) + y - t) * h_q v t‖ ≤
      C_shift * (4 * ((1 + |(n : ℝ) - t|) ^ (-(12 : ℝ)) * ∫ w in D6, ‖h_q w t‖) +
        ((1 / 2) * (C_pt * (Z_prev / D_next))) *
          ((1 + |(n : ℝ) - t|) ^ (-(12 : ℝ)) * ∑ P ∈ S_q, (1 + |t - piProj θ (P - P_q)|) ^ (-(12 : ℝ)))) := by
    intro t
    rw [norm_mul]
    have h1 := hK_shift t
    have h2 := hhq_pt t
    have hCsh_nn : 0 ≤ C_shift := by dsimp only [C_shift]; have := le_trans zero_le_one (le_max_left 1 (2 ^ (12 : ℕ) * (max 0 C0 + max 0 C12))); positivity
    have hdec_nn : 0 ≤ (1 + |(n : ℝ) - t|) ^ (-(12 : ℝ)) := Real.rpow_nonneg (by linarith [abs_nonneg ((n:ℝ) - t)]) _
    calc ‖K_prev ((n : ℝ) + y - t)‖ * ‖h_q v t‖ ≤
          (C_shift * (1 + |(n : ℝ) - t|) ^ (-(12 : ℝ))) *
            (4 * (∫ w in D6, ‖h_q w t‖) +
              (1 / 2) * (C_pt * (Z_prev / D_next) * ∑ P ∈ S_q, (1 + |t - piProj θ (P - P_q)|) ^ (-(12 : ℝ)))) :=
        mul_le_mul h1 h2 (norm_nonneg _) (mul_nonneg hCsh_nn hdec_nn)
      _ = _ := by ring
  have hlhs_int : Integrable (fun t : ℝ => ‖K_prev ((n : ℝ) + y - t) * h_q v t‖) volume := by
    refine hint_dom.mono' ?_ (Eventually.of_forall fun t => by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hpt_int t)
    have hhq_cont_t : Continuous (fun t : ℝ => h_q v t) := by
      dsimp only [h_q]
      have hcsum : ∀ (S : Finset (Param 3)) (F : Param 3 → ℝ → ℂ),
          (∀ P ∈ S, Continuous (F P)) → Continuous (fun t => ∑ P ∈ S, F P t) := by
        intro S F hF; induction S using Finset.induction_on with
        | empty => simpa using continuous_const
        | insert P S hP ih =>
          simp_rw [Finset.sum_insert hP]
          exact (hF P (Finset.mem_insert_self _ _)).add (ih fun Q hQ => hF Q (Finset.mem_insert_of_mem hQ))
      exact hcsum S_q _ fun P _ => continuous_const.mul (φ_prev.continuous.comp (continuous_id.sub continuous_const))
    exact ((K_prev.continuous.comp (continuous_const.sub continuous_id)).mul hhq_cont_t).norm.aestronglyMeasurable
  change ‖h_q v ((n : ℝ) + y)‖ ≤ _
  rw [hrepro_hq]
  refine (norm_integral_le_integral_norm _).trans ((integral_mono hlhs_int hint_dom hpt_int).trans ?_)
  rw [integral_const_mul, integral_add (hint_t1.const_mul 4) (hint_t2.const_mul _),
    integral_const_mul, integral_const_mul]
  -- Swap `∫ t` and `∫ w in D6` in the first term, and apply `hpeet` in the second term!
  have hswap1 : (∫ t : ℝ, (1 + |(n : ℝ) - t|) ^ (-(12 : ℝ)) * ∫ w in D6, ‖h_q w t‖) =
      ∫ w in D6, ∫ t : ℝ, (1 + |(n : ℝ) - t|) ^ (-(12 : ℝ)) * ‖h_q w t‖ := by
    have h1 : (∫ t : ℝ, (1 + |(n : ℝ) - t|) ^ (-(12 : ℝ)) * ∫ w in D6, ‖h_q w t‖) =
        ∫ t : ℝ, ∫ w in D6, (1 + |(n : ℝ) - t|) ^ (-(12 : ℝ)) * ‖h_q w t‖ :=
      integral_congr_ae (Eventually.of_forall fun t => (integral_const_mul _ _).symm)
    have hswap_int : Integrable (Function.uncurry fun t (w : ℝ × ℝ) => (1 + |(n : ℝ) - t|) ^ (-(12 : ℝ)) * ‖h_q w t‖)
        (volume.prod (volume.restrict D6)) := hint_prod'.swap
    rw [h1, integral_integral_swap hswap_int]
  have hterm2_bd : (∫ t : ℝ, (1 + |(n : ℝ) - t|) ^ (-(12 : ℝ)) * ∑ P ∈ S_q, (1 + |t - piProj θ (P - P_q)|) ^ (-(12 : ℝ))) ≤
      C_peet * ∑ P ∈ S_q, (1 + |(n : ℝ) - piProj θ (P - P_q)|) ^ (-(12 : ℝ)) := by
    have hrew : (fun t : ℝ => (1 + |(n : ℝ) - t|) ^ (-(12 : ℝ)) * ∑ P ∈ S_q, (1 + |t - piProj θ (P - P_q)|) ^ (-(12 : ℝ))) =
        fun t => ∑ P ∈ S_q, (1 + |(n : ℝ) - t|) ^ (-(12 : ℝ)) * (1 + |t - piProj θ (P - P_q)|) ^ (-(12 : ℝ)) :=
      funext fun t => Finset.mul_sum _ _ _
    rw [hrew]
    have hterm_int : ∀ P ∈ S_q, Integrable (fun t : ℝ =>
        (1 + |(n : ℝ) - t|) ^ (-(12 : ℝ)) * (1 + |t - piProj θ (P - P_q)|) ^ (-(12 : ℝ))) volume :=
      fun P _ => hterm_int_all P
    have hint_sum : ∀ (S : Finset (Param 3)) (F : Param 3 → ℝ → ℝ), (∀ P ∈ S, Integrable (F P) volume) →
        (∫ t : ℝ, ∑ P ∈ S, F P t) = ∑ P ∈ S, ∫ t : ℝ, F P t := by
      intro S F hF; induction S using Finset.induction_on with
      | empty => simp
      | insert P S hP ih =>
        simp_rw [Finset.sum_insert hP]
        have hs : Integrable (fun t => ∑ Q ∈ S, F Q t) volume := by
          have hFS : ∀ Q ∈ S, Integrable (F Q) volume := fun Q hQ => hF Q (Finset.mem_insert_of_mem hQ)
          clear ih hF hP P
          induction S using Finset.induction_on with
          | empty => simp
          | insert Q S' hQ ih' =>
            simp_rw [Finset.sum_insert hQ]
            exact (hFS Q (Finset.mem_insert_self Q S')).add
              (ih' fun R hR => hFS R (Finset.mem_insert_of_mem hR))
        rw [integral_add (hF P (Finset.mem_insert_self P S)) hs, ih fun Q hQ => hF Q (Finset.mem_insert_of_mem hQ)]
    rw [hint_sum S_q _ hterm_int, Finset.mul_sum]
    exact Finset.sum_le_sum fun P _ => hpeet (n : ℝ) (piProj θ (P - P_q))
  rw [hswap1]
  have hCsh_nn : 0 ≤ C_shift := by dsimp only [C_shift]; have := le_trans zero_le_one (le_max_left 1 (2 ^ (12 : ℕ) * (max 0 C0 + max 0 C12))); positivity
  have h1_nn : 0 ≤ ∫ w in D6, ∫ t : ℝ, (1 + |(n : ℝ) - t|) ^ (-(12 : ℝ)) * ‖h_q w t‖ :=
    setIntegral_nonneg hD6_meas fun w _ => integral_nonneg fun t =>
      mul_nonneg (Real.rpow_nonneg (by linarith [abs_nonneg ((n : ℝ) - t)]) _) (norm_nonneg _)
  have h2_nn : 0 ≤ (Z_prev / D_next) * ∑ P ∈ S_q, (1 + |(n : ℝ) - piProj θ (P - P_q)|) ^ (-(12 : ℝ)) :=
    mul_nonneg (div_nonneg (by linarith) (by linarith))
      (Finset.sum_nonneg fun P _ => Real.rpow_nonneg (by linarith [abs_nonneg ((n : ℝ) - piProj θ (P - P_q))]) _)
  have hterm2_le : (1 / 2) * (C_pt * (Z_prev / D_next)) *
      (∫ t : ℝ, (1 + |(n : ℝ) - t|) ^ (-(12 : ℝ)) * ∑ P ∈ S_q, (1 + |t - piProj θ (P - P_q)|) ^ (-(12 : ℝ))) ≤
      (C_pt * C_peet) * ((Z_prev / D_next) * ∑ P ∈ S_q, (1 + |(n : ℝ) - piProj θ (P - P_q)|) ^ (-(12 : ℝ))) := by
    have hmul := mul_le_mul_of_nonneg_left hterm2_bd (show 0 ≤ (1 / 2) * (C_pt * (Z_prev / D_next)) by
      have : 0 ≤ C_pt := by linarith
      positivity)
    refine hmul.trans ?_
    have hnn : 0 ≤ (C_pt * C_peet) * ((Z_prev / D_next) * ∑ P ∈ S_q, (1 + |(n : ℝ) - piProj θ (P - P_q)|) ^ (-(12 : ℝ))) :=
      mul_nonneg (mul_nonneg (by linarith) hC_peet.le) h2_nn
    linarith
  have hcomb : C_shift * (4 * (∫ w in D6, ∫ t : ℝ, (1 + |(n : ℝ) - t|) ^ (-(12 : ℝ)) * ‖h_q w t‖) +
      (1 / 2) * (C_pt * (Z_prev / D_next)) *
        (∫ t : ℝ, (1 + |(n : ℝ) - t|) ^ (-(12 : ℝ)) * ∑ P ∈ S_q, (1 + |t - piProj θ (P - P_q)|) ^ (-(12 : ℝ)))) ≤
      (C_shift * max 4 (C_pt * C_peet)) *
        ((∫ w in D6, ∫ t : ℝ, (1 + |(n : ℝ) - t|) ^ (-(12 : ℝ)) * ‖h_q w t‖) +
          (Z_prev / D_next) * ∑ P ∈ S_q, (1 + |(n : ℝ) - piProj θ (P - P_q)|) ^ (-(12 : ℝ))) := by
    have hmax1 : 4 ≤ max 4 (C_pt * C_peet) := le_max_left _ _
    have hmax2 : C_pt * C_peet ≤ max 4 (C_pt * C_peet) := le_max_right _ _
    have hadd_le : 4 * (∫ w in D6, ∫ t : ℝ, (1 + |(n : ℝ) - t|) ^ (-(12 : ℝ)) * ‖h_q w t‖) +
        (1 / 2) * (C_pt * (Z_prev / D_next)) *
          (∫ t : ℝ, (1 + |(n : ℝ) - t|) ^ (-(12 : ℝ)) * ∑ P ∈ S_q, (1 + |t - piProj θ (P - P_q)|) ^ (-(12 : ℝ))) ≤
        max 4 (C_pt * C_peet) *
          ((∫ w in D6, ∫ t : ℝ, (1 + |(n : ℝ) - t|) ^ (-(12 : ℝ)) * ‖h_q w t‖) +
            (Z_prev / D_next) * ∑ P ∈ S_q, (1 + |(n : ℝ) - piProj θ (P - P_q)|) ^ (-(12 : ℝ))) := by
      have ha1 := mul_le_mul_of_nonneg_right hmax1 h1_nn
      have ha2 := hterm2_le.trans (mul_le_mul_of_nonneg_right hmax2 h2_nn)
      linarith
    calc _ ≤ C_shift * (max 4 (C_pt * C_peet) * _) := mul_le_mul_of_nonneg_left hadd_le hCsh_nn
      _ = _ := by ring
  refine hcomb.trans ?_
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) (add_nonneg h1_nn h2_nn)


end S3Asm4

namespace S3Glue12

private abbrev CubeIdx := (Fin 3 → ℤ) × ℤ

private def sphereProdMeas_g : Measure (Metric.sphere (0 : Space 3) 1 × ℝ) :=
  (volume : Measure (Space 3)).toSphere.prod volume

private def chartL_g (D : ℝ) (θ : Space 3) (P : Param 3) : Param 3 :=
  ((1 / D) • orthProj θ P.1 + ((1 / D ^ 2) * inner ℝ P.1 θ) • θ, piProj θ P)

private def chartLInv_g (D : ℝ) (θ : Space 3) (Q : Param 3) : Param 3 :=
  (D • orthProj θ Q.1 + (D ^ (2 : ℕ) * inner ℝ Q.1 θ) • θ,
   Q.2 - D ^ (2 : ℕ) * inner ℝ Q.1 θ)

private def cubeCenter_g (H₀ : ℝ) (c : CubeIdx) : Param 3 :=
  (WithLp.toLp 2 (fun j : Fin 3 => ((c.1 j : ℝ) + 1 / 2) * H₀), ((c.2 : ℝ) + 1 / 2) * H₀)

private def dilatedCube_g (r H₀ : ℝ) (c : CubeIdx) : Set (Param 3) :=
  {W : Param 3 |
    (∀ j : Fin 3, |W.1 j - (cubeCenter_g H₀ c).1 j| ≤ (r / 2) * H₀) ∧
    |W.2 - (cubeCenter_g H₀ c).2| ≤ (r / 2) * H₀}

private def paramCube_g (L : ℝ) (v : Param 3) (idx : CubeIdx) : Set (Param 3) :=
  {P : Param 3 |
    (∀ i : Fin 3, v.1 i + (idx.1 i : ℝ) * L ≤ P.1 i ∧ P.1 i < v.1 i + ((idx.1 i : ℝ) + 1) * L) ∧
    (v.2 + (idx.2 : ℝ) * L ≤ P.2 ∧ P.2 < v.2 + ((idx.2 : ℝ) + 1) * L)}

private def fourier4_g (f : Param 3 → ℂ) (ξ : Space 3) (τ : ℝ) : ℂ :=
  ∫ z : Param 3, f z * ePhase (-(inner ℝ z.1 ξ + z.2 * τ))

private def schwartzConj_g {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : SchwartzMap E ℂ) : SchwartzMap E ℂ :=
  SchwartzMap.postcompCLM Complex.conjCLE.toContinuousLinearMap f

private def schwartzMul_g {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f g : SchwartzMap E ℂ) : SchwartzMap E ℂ :=
  SchwartzMap.smulLeftCLM ℂ (fun x => f x) g

private def flattenedWaveSum_g (S : Finset (Param 3)) (a : Param 3 → ℂ)
    (φ : ℝ → ℂ) (b : Param 3 → Space 3 → ℂ) (z : Metric.sphere (0 : Space 3) 1 × ℝ) : ℂ :=
  ∑ P ∈ S, a P * b P (z.1 : Space 3) * φ (z.2 - piProj (z.1 : Space 3) P)

/-- Glue 1: Construct a nonnegative real-valued Schwartz kernel `β : SchwartzMap (Param 3) ℂ`
with `∫ W, (β W).re = 1` and `fourier4 β` supported in `‖ξ‖ ≤ δ ∧ |τ| ≤ δ`. -/
private lemma exists_nonneg_schwartz_kernel_3d
    (hwin : ∀ (δ : ℝ), 0 < δ → ∃ w : SchwartzMap (Param 3) ℂ,
      (∀ P ∈ paramBall (0 : Param 3) 1, 1 ≤ ‖w P‖) ∧
      (∀ ξ : Space 3, ∀ τ : ℝ, fourier4_g (fun P => w P) ξ τ ≠ 0 → ‖ξ‖ ≤ δ ∧ |τ| ≤ δ))
    (hmul_supp : ∀ (f g : SchwartzMap (Param 3) ℂ) (ξ : Space 3) (τ : ℝ) (r₁ r₂ : ℝ),
      (∀ ξ' τ', fourier4_g (fun z => f z) ξ' τ' ≠ 0 → ‖ξ'‖ ≤ r₁ ∧ |τ'| ≤ r₁) →
      (∀ ξ' τ', fourier4_g (fun z => g z) ξ' τ' ≠ 0 → ‖ξ'‖ ≤ r₂ ∧ |τ'| ≤ r₂) →
      fourier4_g (fun z => f z * g z) ξ τ ≠ 0 → ‖ξ‖ ≤ r₁ + r₂ ∧ |τ| ≤ r₁ + r₂)
    (hint_sch : ∀ f : SchwartzMap (Param 3) ℂ, Integrable (fun z => f z) volume)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ β : SchwartzMap (Param 3) ℂ,
      (∀ W, (β W).im = 0 ∧ 0 ≤ (β W).re) ∧
      (∫ W : Param 3, (β W).re = 1) ∧
      (∀ ξ : Space 3, ∀ τ : ℝ, fourier4_g (fun W => β W) ξ τ ≠ 0 → ‖ξ‖ ≤ δ ∧ |τ| ≤ δ) := by
  obtain ⟨w, hw_ball, hw_supp⟩ := hwin (δ / 2) (by positivity)
  let β_raw : SchwartzMap (Param 3) ℂ := schwartzMul_g w (schwartzConj_g w)
  have hraw_mul : ∀ W : Param 3, β_raw W = w W * (schwartzConj_g w) W := fun W => by
    dsimp only [β_raw, schwartzMul_g]
    rw [SchwartzMap.smulLeftCLM_apply_apply (SchwartzMap.hasTemperateGrowth w)]; rfl
  have hraw_eq : ∀ W : Param 3, β_raw W = ((‖w W‖ ^ 2 : ℝ) : ℂ) := fun W => by
    rw [hraw_mul W]
    change w W * star (w W) = _
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hraw_re : ∀ W : Param 3, (β_raw W).im = 0 ∧ 0 ≤ (β_raw W).re := fun W => by
    rw [hraw_eq W]; exact ⟨Complex.ofReal_im _, by rw [Complex.ofReal_re]; exact sq_nonneg _⟩
  have hraw_int : Integrable (fun W : Param 3 => (β_raw W).re) volume :=
    Complex.reCLM.integrable_comp (hint_sch β_raw)
  have hI_pos : 0 < ∫ W : Param 3, (β_raw W).re := by
    refine integral_pos_of_integrable_nonneg_ne_zero
      (Complex.continuous_re.comp β_raw.continuous) hraw_int (fun W => (hraw_re W).2) (x := (0 : Param 3)) ?_
    rw [hraw_eq 0, Complex.ofReal_re]
    have h0_mem : (0 : Param 3) ∈ paramBall (0 : Param 3) 1 := by
      unfold paramBall euclidParamNorm; simp
    have h1 := hw_ball 0 h0_mem
    nlinarith
  let c : ℝ := (∫ W : Param 3, (β_raw W).re)⁻¹
  have hc_pos : 0 < c := inv_pos.mpr hI_pos
  let β : SchwartzMap (Param 3) ℂ := c • β_raw
  have hconj_supp : ∀ ξ : Space 3, ∀ τ : ℝ, fourier4_g (fun z => (schwartzConj_g w) z) ξ τ ≠ 0 →
      ‖ξ‖ ≤ δ / 2 ∧ |τ| ≤ δ / 2 := by
    intro ξ τ hne
    have hft_conj : fourier4_g (fun z => (schwartzConj_g w) z) ξ τ =
        star (fourier4_g (fun z => w z) (-ξ) (-τ)) := by
      unfold fourier4_g
      have hrew : (fun z : Param 3 => (schwartzConj_g w) z * ePhase (-(inner ℝ z.1 ξ + z.2 * τ))) =
          fun z => star (w z * ePhase (-(inner ℝ z.1 (-ξ) + z.2 * (-τ)))) := by
        funext z
        change star (w z) * ePhase _ = star (w z * ePhase _)
        rw [star_mul']
        have heph_neg : ∀ a : ℝ, star (ePhase a) = ePhase (-a) := fun a => by
          unfold ePhase
          rw [Complex.star_def, ← Complex.exp_conj]
          congr 1; simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]; push_cast; ring
        rw [heph_neg]
        have harg : -(inner ℝ z.1 ξ + z.2 * τ) = -(-(inner ℝ z.1 (-ξ) + z.2 * (-τ))) := by
          rw [inner_neg_right]; ring
        rw [harg, mul_comm]
      rw [hrew]
      simpa only [Complex.star_def] using integral_conj (f := fun z : Param 3 => w z * ePhase (-(inner ℝ z.1 (-ξ) + z.2 * (-τ))))
    rw [hft_conj] at hne
    have hne' : fourier4_g (fun z => w z) (-ξ) (-τ) ≠ 0 := fun h0 => hne (by simp [h0])
    obtain ⟨h1, h2⟩ := hw_supp (-ξ) (-τ) hne'
    simpa [norm_neg, abs_neg] using And.intro h1 h2
  refine ⟨β, ?_, ?_, ?_⟩
  · intro W
    change (c • β_raw W).im = 0 ∧ 0 ≤ (c • β_raw W).re
    rw [Complex.real_smul, Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, zero_mul, add_zero, sub_zero]
    exact ⟨by rw [(hraw_re W).1, mul_zero], mul_nonneg hc_pos.le (hraw_re W).2⟩
  · have hrew : (fun W : Param 3 => (β W).re) = fun W => c * (β_raw W).re := by
      funext W; change (c • β_raw W).re = _
      rw [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [hrew, integral_const_mul]
    exact inv_mul_cancel₀ hI_pos.ne'
  · intro ξ τ hne
    have hft_scale : fourier4_g (fun W => β W) ξ τ = (c : ℂ) * fourier4_g (fun W => w W * (schwartzConj_g w) W) ξ τ := by
      unfold fourier4_g
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun W => ?_)
      change (c • β_raw W) * ePhase _ = (c : ℂ) * (w W * (schwartzConj_g w) W * ePhase _)
      rw [Complex.real_smul, hraw_mul W]; ring
    rw [hft_scale] at hne
    have hne' : fourier4_g (fun W => w W * (schwartzConj_g w) W) ξ τ ≠ 0 := right_ne_zero_of_mul hne
    have hsum := hmul_supp w (schwartzConj_g w) ξ τ (δ / 2) (δ / 2) hw_supp hconj_supp hne'
    have hhalf : δ / 2 + δ / 2 = δ := by ring
    rwa [hhalf] at hsum

/-- Glue 2: Complete Step 2 footprint construction, Chebyshev measure sum bound,
and off-footprint `L^1` tail bound! -/
private lemma lem_3_3_footprint_and_tail_3d
    (φ_next : SchwartzMap ℝ ℂ)
    {N_tail : ℕ} {C_β_tail C_φ_tail : ℝ} (hCβ : 0 < C_β_tail) (hCφ : 0 < C_φ_tail)
    {V D_next Z_next H₀ : ℝ}
    (hV : 2 ≤ V) (hD : 10 ≤ D_next) (hZ : 0 < Z_next) (hH₀ : 1 ≤ H₀)
    (hDHZ : 14 * D_next ^ 2 * H₀ ≤ 1400 * Z_next)
    (hH₀_V : 1 / H₀ ^ N_tail ≤ 1 / V ^ (4 : ℕ))
    (Θ : Finset (Space 3)) (hΘ : IsMaximalSeparated (1 / D_next) Θ)
    (ψ : Space 3 → Space 3 → ℝ)
    (hψ_cont : ∀ θ ∈ Θ, Continuous (ψ θ))
    (hψ_nn : ∀ θ ∈ Θ, ∀ u, 0 ≤ ψ θ u)
    (hψ_supp : ∀ θ ∈ Θ, ∀ u, ψ θ u ≠ 0 → ‖u - θ‖ ≤ 2 / D_next)
    (hψ_sum : ∀ u, ∑ θ ∈ Θ, ψ θ u ≤ 1)
    (ℬ : Space 3 → Finset CubeIdx)
    (Γ : Space 3 → SchwartzMap (Param 3) ℂ)
    (hΓ_norm : ∀ θ ∈ Θ, ∀ W, ‖Γ θ W‖ ≤ 1)
    (hΓ_out : ∀ θ ∈ Θ, ∀ W : Param 3,
      (∀ c ∈ ℬ θ, W ∉ dilatedCube_g 7 H₀ c) → ‖Γ θ W‖ ≤ C_β_tail / H₀ ^ N_tail)
    (hφ_tail : ∀ R : ℝ, 1 ≤ R → ∫⁻ t in {t : ℝ | R ≤ |t|}, ‖φ_next t‖ₑ ≤ ENNReal.ofReal (C_φ_tail / R ^ N_tail))
    (hstrip_meas : ∀ θ ∈ Θ, ∀ c : CubeIdx,
      sphereProdMeas_g {z : Metric.sphere (0 : Space 3) 1 × ℝ |
        ‖(z.1 : Space 3) - θ‖ ≤ 2 / D_next ∧
        |z.2 - piProj (z.1 : Space 3) (chartLInv_g D_next θ (cubeCenter_g H₀ c))| ≤ 300 * H₀} ≤
      ENNReal.ofReal (60000 * H₀ / D_next ^ 2))
    (hpi_close : ∀ θ ∈ Θ, ∀ (u : Space 3), ‖u‖ = 1 → ‖u - θ‖ ≤ 2 / D_next →
      ∀ c : CubeIdx, ∀ P : Param 3, chartL_g D_next θ P ∈ dilatedCube_g 7 H₀ c →
        |piProj u P - piProj u (chartLInv_g D_next θ (cubeCenter_g H₀ c))| ≤ 100 * H₀)
    (hcard_hit : ∀ θ ∈ Θ, ∀ c : CubeIdx, ∀ (v : Param 3) (S_cubes : Finset CubeIdx),
      (S_cubes.filter (fun idx_R => ∃ P ∈ paramCube_g Z_next v idx_R, chartL_g D_next θ P ∈ dilatedCube_g 7 H₀ c)).card ≤
        2805 ^ 4)
    (v : Param 3) (S_cubes : Finset CubeIdx) (a : Param 3 → ℂ) (b_prev : Param 3 → Space 3 → ℂ)
    (hb_cont : ∀ P, Continuous (b_prev P))
    (hb_norm : ∀ P u, ‖b_prev P u‖ ≤ 1) :
    let M_new : Param 3 → Space 3 → ℂ := fun P u => ∑ θ ∈ Θ, (ψ θ u : ℂ) * Γ θ (chartL_g D_next θ P)
    let I_φ : ℝ := ∫ t : ℝ, ‖φ_next t‖
    let volS : ℝ := ((volume : Measure (Space 3)).toSphere Set.univ).toReal
    ∃ (Ω : CubeIdx → Set (Metric.sphere (0 : Space 3) 1 × ℝ)) (w_fp : CubeIdx → ℝ),
      (∀ idx_R, MeasurableSet (Ω idx_R)) ∧
      (∀ idx_R, 0 ≤ w_fp idx_R) ∧
      (∀ idx_R ∈ S_cubes, sphereProdMeas_g (Ω idx_R) ≤ ENNReal.ofReal (w_fp idx_R)) ∧
      (∑ idx_R ∈ S_cubes, w_fp idx_R ≤
        (2805 ^ 4 * 60000 : ℝ) * (1 / D_next ^ 2) * ∑ θ ∈ Θ, ((ℬ θ).card : ℝ) * H₀) ∧
      (∀ idx_R ∈ S_cubes, ∀ S' : Finset (Param 3),
        (∀ P ∈ S', P ∈ paramCube_g Z_next v idx_R ∧ ‖a P‖ ≤ 1) →
        ∫⁻ z in (Ω idx_R)ᶜ,
          ‖flattenedWaveSum_g S' a (fun t => φ_next t) (fun P u => b_prev P u * M_new P u) z‖ₑ ∂sphereProdMeas_g ≤
        ENNReal.ofReal ((volS * (C_β_tail * I_φ + C_φ_tail)) * (1 / V ^ (4 : ℕ)) * (S'.card : ℝ))) := by
  intro M_new I_φ volS
  -- Define `activePairs idx_R ⊆ Θ.sigma ℬ` and `Ω idx_R`, `w_fp idx_R`
  let strip : Space 3 → CubeIdx → Set (Metric.sphere (0 : Space 3) 1 × ℝ) := fun θ c =>
    {z | ‖(z.1 : Space 3) - θ‖ ≤ 2 / D_next ∧
      |z.2 - piProj (z.1 : Space 3) (chartLInv_g D_next θ (cubeCenter_g H₀ c))| ≤ 300 * H₀}
  have hstrip_m : ∀ θ c, MeasurableSet (strip θ c) := fun θ c => by
    have h1 : MeasurableSet {z : Metric.sphere (0 : Space 3) 1 × ℝ | ‖(z.1 : Space 3) - θ‖ ≤ 2 / D_next} :=
      (isClosed_le ((continuous_subtypeVal.comp continuous_fst).sub continuous_const).norm continuous_const).measurableSet
    have h2 : MeasurableSet {z : Metric.sphere (0 : Space 3) 1 × ℝ |
        |z.2 - piProj (z.1 : Space 3) (chartLInv_g D_next θ (cubeCenter_g H₀ c))| ≤ 300 * H₀} := by
      have hpi : Continuous (fun z : Metric.sphere (0 : Space 3) 1 × ℝ =>
          piProj (z.1 : Space 3) (chartLInv_g D_next θ (cubeCenter_g H₀ c))) := by
        unfold piProj
        exact continuous_const.add ((innerSL ℝ _).continuous.comp (continuous_subtypeVal.comp continuous_fst))
      exact (isClosed_le (continuous_snd.sub hpi).abs continuous_const).measurableSet
    exact h1.inter h2
  let allPairs : Finset (Σ _ : Space 3, CubeIdx) := Θ.sigma ℬ
  let activePairs : CubeIdx → Finset (Σ _ : Space 3, CubeIdx) := fun idx_R =>
    allPairs.filter (fun p => ∃ P ∈ paramCube_g Z_next v idx_R, chartL_g D_next p.1 P ∈ dilatedCube_g 7 H₀ p.2)
  let Ω : CubeIdx → Set (Metric.sphere (0 : Space 3) 1 × ℝ) := fun idx_R =>
    ⋃ p ∈ activePairs idx_R, strip p.1 p.2
  let w_fp : CubeIdx → ℝ := fun idx_R => ((activePairs idx_R).card : ℝ) * (60000 * H₀ / D_next ^ 2)
  refine ⟨Ω, w_fp, ?_, ?_, ?_, ?_, ?_⟩
  -- (1) Measurability of `Ω idx_R`
  · intro idx_R
    exact Finset.measurableSet_biUnion _ fun p _ => hstrip_m p.1 p.2
  -- (2) Nonnegativity of `w_fp idx_R`
  · intro idx_R
    dsimp only [w_fp]; positivity
  -- (3) Measure bound `sphereProdMeas_g (Ω idx_R) ≤ ENNReal.ofReal (w_fp idx_R)`
  · intro idx_R _
    calc sphereProdMeas_g (Ω idx_R) ≤ ∑ p ∈ activePairs idx_R, sphereProdMeas_g (strip p.1 p.2) :=
          measure_biUnion_finset_le _ _
      _ ≤ ∑ _p ∈ activePairs idx_R, ENNReal.ofReal (60000 * H₀ / D_next ^ 2) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hp_all := (Finset.mem_filter.mp hp).1
          have hθ_mem : p.1 ∈ Θ := (Finset.mem_sigma.mp hp_all).1
          exact hstrip_meas p.1 hθ_mem p.2
      _ = ((activePairs idx_R).card : ℝ≥0∞) * ENNReal.ofReal (60000 * H₀ / D_next ^ 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = ENNReal.ofReal (w_fp idx_R) := by
          dsimp only [w_fp]; rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  -- (4) Sum of `w_fp` over `S_cubes`
  · dsimp only [w_fp]
    rw [← Finset.sum_mul]
    have hcard_swap : (∑ idx_R ∈ S_cubes, (activePairs idx_R).card) ≤ 2805 ^ 4 * allPairs.card := by
      have h1 : ∀ idx_R, (activePairs idx_R).card =
          ∑ p ∈ allPairs, if ∃ P ∈ paramCube_g Z_next v idx_R, chartL_g D_next p.1 P ∈ dilatedCube_g 7 H₀ p.2 then 1 else 0 := by
        intro idx_R; rw [Finset.card_filter]
      simp_rw [h1]
      rw [Finset.sum_comm]
      calc ∑ p ∈ allPairs, ∑ idx_R ∈ S_cubes,
            (if ∃ P ∈ paramCube_g Z_next v idx_R, chartL_g D_next p.1 P ∈ dilatedCube_g 7 H₀ p.2 then 1 else 0) =
          ∑ p ∈ allPairs, (S_cubes.filter (fun idx_R => ∃ P ∈ paramCube_g Z_next v idx_R, chartL_g D_next p.1 P ∈ dilatedCube_g 7 H₀ p.2)).card := by
            refine Finset.sum_congr rfl fun p _ => by rw [Finset.card_filter]
        _ ≤ ∑ _p ∈ allPairs, 2805 ^ 4 := by
            refine Finset.sum_le_sum fun p hp => hcard_hit p.1 (Finset.mem_sigma.mp hp).1 p.2 v S_cubes
        _ = allPairs.card * 2805 ^ 4 := by rw [Finset.sum_const, smul_eq_mul]
        _ = 2805 ^ 4 * allPairs.card := mul_comm _ _
    have hall_card : allPairs.card = ∑ θ ∈ Θ, (ℬ θ).card := Finset.card_sigma Θ ℬ
    have hcard_R : (∑ idx_R ∈ S_cubes, ((activePairs idx_R).card : ℝ)) ≤
        (2805 ^ 4 : ℝ) * ∑ θ ∈ Θ, ((ℬ θ).card : ℝ) := by
      have hcast : ((∑ idx_R ∈ S_cubes, (activePairs idx_R).card : ℕ) : ℝ) ≤
          ((2805 ^ 4 * ∑ θ ∈ Θ, (ℬ θ).card : ℕ) : ℝ) := by
        rw [← hall_card]; exact_mod_cast hcard_swap
      simpa only [Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hcast
    calc (∑ idx_R ∈ S_cubes, ((activePairs idx_R).card : ℝ)) * (60000 * H₀ / D_next ^ 2) ≤
          ((2805 ^ 4 : ℝ) * ∑ θ ∈ Θ, ((ℬ θ).card : ℝ)) * (60000 * H₀ / D_next ^ 2) :=
        mul_le_mul_of_nonneg_right hcard_R (by positivity)
      _ = (2805 ^ 4 * 60000 : ℝ) * (1 / D_next ^ 2) * ∑ θ ∈ Θ, ((ℬ θ).card : ℝ) * H₀ := by
        rw [← Finset.sum_mul]; ring
  -- (5) Off-footprint `L^1` tail bound!
  · intro idx_R _ S' hS'
    have hvolS_fin : (volume : Measure (Space 3)).toSphere Set.univ ≠ ⊤ := measure_ne_top _ _
    have hvolS_eq : (volume : Measure (Space 3)).toSphere Set.univ = ENNReal.ofReal volS :=
      (ENNReal.ofReal_toReal hvolS_fin).symm
    have hIφ_nn : 0 ≤ I_φ := integral_nonneg fun _ => norm_nonneg _
    have hIφ_eq : (∫⁻ t : ℝ, ‖φ_next t‖ₑ) = ENNReal.ofReal I_φ := by
      rw [ofReal_integral_eq_lintegral_ofReal φ_next.integrable.norm (Eventually.of_forall fun _ => norm_nonneg _)]
      refine lintegral_congr fun t => ?_
      rw [← Real.enorm_eq_ofReal (norm_nonneg _), enorm_norm]
    have hpoint_bd : ∀ P ∈ S',
        ∫⁻ z in (Ω idx_R)ᶜ,
          ‖a P * (b_prev P (z.1 : Space 3) * M_new P (z.1 : Space 3)) * φ_next (z.2 - piProj (z.1 : Space 3) P)‖ₑ ∂sphereProdMeas_g ≤
        ENNReal.ofReal ((volS * (C_β_tail * I_φ + C_φ_tail)) * (1 / V ^ (4 : ℕ))) := by
      intro P hP
      obtain ⟨hP_cube, haP⟩ := hS' P hP
      -- For each `u ∈ 𝕊²` and `t ∈ ℝ` with `(u, t) ∉ Ω idx_R`:
      -- split `M_new P u = ∑_{θ ∈ Θ} ψ θ u * Γ θ (chartL D_next θ P)` into
      -- Case 1: `∀ c ∈ ℬ θ, chartL P ∉ 7B` (giving `‖Γ θ (chartL P)‖ ≤ C_β_tail / H₀^N_tail`),
      -- Case 2: `∃ c ∈ ℬ θ, chartL P ∈ 7B` (giving `(θ, c) ∈ activePairs idx_R`, so `|t - π_u P| ≥ 200 * H₀` whenever `ψ θ u ≠ 0`!).
      have hpt_z : ∀ z : Metric.sphere (0 : Space 3) 1 × ℝ, z ∈ (Ω idx_R)ᶜ →
          ‖a P * (b_prev P (z.1 : Space 3) * M_new P (z.1 : Space 3)) * φ_next (z.2 - piProj (z.1 : Space 3) P)‖ₑ ≤
          ENNReal.ofReal (C_β_tail / H₀ ^ N_tail) * ‖φ_next (z.2 - piProj (z.1 : Space 3) P)‖ₑ +
          ({t : ℝ | 200 * H₀ ≤ |t - piProj (z.1 : Space 3) P|}).indicator (fun t => ‖φ_next (t - piProj (z.1 : Space 3) P)‖ₑ) z.2 := by
        intro z hz
        have hM_le : ‖M_new P (z.1 : Space 3)‖ ≤
            C_β_tail / H₀ ^ N_tail + if 200 * H₀ ≤ |z.2 - piProj (z.1 : Space 3) P| then 1 else 0 := by
          dsimp only [M_new]
          refine (norm_sum_le _ _).trans ?_
          have hterm_θ : ∀ θ ∈ Θ,
              ‖(ψ θ (z.1 : Space 3) : ℂ) * Γ θ (chartL_g D_next θ P)‖ ≤
                ψ θ (z.1 : Space 3) * (C_β_tail / H₀ ^ N_tail + if 200 * H₀ ≤ |z.2 - piProj (z.1 : Space 3) P| then 1 else 0) := by
            intro θ hθ
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hψ_nn θ hθ _)]
            by_cases hψ0 : ψ θ (z.1 : Space 3) = 0
            · simp [hψ0]
            · by_cases hout : ∀ c ∈ ℬ θ, chartL_g D_next θ P ∉ dilatedCube_g 7 H₀ c
              · have h1 := hΓ_out θ hθ _ hout
                have h2 : C_β_tail / H₀ ^ N_tail ≤ C_β_tail / H₀ ^ N_tail + if 200 * H₀ ≤ |z.2 - piProj (z.1 : Space 3) P| then 1 else 0 := by
                  split_ifs <;> linarith
                exact mul_le_mul_of_nonneg_left (h1.trans h2) (hψ_nn θ hθ _)
              · push Not at hout
                rcases hout with ⟨c, hc, hP_in7⟩
                have hp_act : (⟨θ, c⟩ : Σ _ : Space 3, CubeIdx) ∈ activePairs idx_R :=
                  Finset.mem_filter.mpr ⟨Finset.mem_sigma.mpr ⟨hθ, hc⟩, ⟨P, hP_cube, hP_in7⟩⟩
                have hz_not_strip : z ∉ strip θ c := fun hs => hz (Set.mem_biUnion hp_act hs)
                have huθ : ‖(z.1 : Space 3) - θ‖ ≤ 2 / D_next := hψ_supp θ hθ _ hψ0
                have hfar_c : 300 * H₀ < |z.2 - piProj (z.1 : Space 3) (chartLInv_g D_next θ (cubeCenter_g H₀ c))| := by
                  by_contra hle; push Not at hle; exact hz_not_strip ⟨huθ, hle⟩
                have hu_norm : ‖(z.1 : Space 3)‖ = 1 := mem_sphere_zero_iff_norm.mp z.1.2
                have hclose := hpi_close θ hθ (z.1 : Space 3) hu_norm huθ c P hP_in7
                have hfar_P : 200 * H₀ ≤ |z.2 - piProj (z.1 : Space 3) P| := by
                  have htri : |z.2 - piProj (z.1 : Space 3) (chartLInv_g D_next θ (cubeCenter_g H₀ c))| ≤
                      |z.2 - piProj (z.1 : Space 3) P| +
                      |piProj (z.1 : Space 3) P - piProj (z.1 : Space 3) (chartLInv_g D_next θ (cubeCenter_g H₀ c))| := by
                    have : z.2 - piProj (z.1 : Space 3) (chartLInv_g D_next θ (cubeCenter_g H₀ c)) =
                        (z.2 - piProj (z.1 : Space 3) P) +
                        (piProj (z.1 : Space 3) P - piProj (z.1 : Space 3) (chartLInv_g D_next θ (cubeCenter_g H₀ c))) := by ring
                    rw [this]; exact abs_add_le _ _
                  linarith
                rw [if_pos hfar_P]
                have h1 := hΓ_norm θ hθ (chartL_g D_next θ P)
                have h2 : (1 : ℝ) ≤ C_β_tail / H₀ ^ N_tail + 1 := by linarith [div_nonneg hCβ.le (pow_nonneg (by linarith : 0 ≤ H₀) N_tail)]
                exact mul_le_mul_of_nonneg_left (h1.trans h2) (hψ_nn θ hθ _)
          calc ∑ θ ∈ Θ, ‖(ψ θ (z.1 : Space 3) : ℂ) * Γ θ (chartL_g D_next θ P)‖ ≤
                ∑ θ ∈ Θ, ψ θ (z.1 : Space 3) * (C_β_tail / H₀ ^ N_tail + if 200 * H₀ ≤ |z.2 - piProj (z.1 : Space 3) P| then 1 else 0) :=
              Finset.sum_le_sum hterm_θ
            _ = (∑ θ ∈ Θ, ψ θ (z.1 : Space 3)) * (C_β_tail / H₀ ^ N_tail + if 200 * H₀ ≤ |z.2 - piProj (z.1 : Space 3) P| then 1 else 0) := by
              rw [← Finset.sum_mul]
            _ ≤ 1 * (C_β_tail / H₀ ^ N_tail + if 200 * H₀ ≤ |z.2 - piProj (z.1 : Space 3) P| then 1 else 0) :=
              mul_le_mul_of_nonneg_right (hψ_sum _) (by split_ifs <;> positivity)
            _ = _ := one_mul _
        have hnorm_tot : ‖a P * (b_prev P (z.1 : Space 3) * M_new P (z.1 : Space 3)) * φ_next (z.2 - piProj (z.1 : Space 3) P)‖ ≤
            (C_β_tail / H₀ ^ N_tail) * ‖φ_next (z.2 - piProj (z.1 : Space 3) P)‖ +
            (if 200 * H₀ ≤ |z.2 - piProj (z.1 : Space 3) P| then ‖φ_next (z.2 - piProj (z.1 : Space 3) P)‖ else 0) := by
          rw [norm_mul, norm_mul, norm_mul]
          have h1 : ‖a P‖ * (‖b_prev P (z.1 : Space 3)‖ * ‖M_new P (z.1 : Space 3)‖) ≤
              C_β_tail / H₀ ^ N_tail + if 200 * H₀ ≤ |z.2 - piProj (z.1 : Space 3) P| then 1 else 0 := by
            calc ‖a P‖ * (‖b_prev P (z.1 : Space 3)‖ * ‖M_new P (z.1 : Space 3)‖) ≤
                  1 * (1 * ‖M_new P (z.1 : Space 3)‖) :=
                mul_le_mul haP (mul_le_mul (hb_norm P _) le_rfl (norm_nonneg _) zero_le_one) (by positivity) zero_le_one
              _ = ‖M_new P (z.1 : Space 3)‖ := by ring
              _ ≤ _ := hM_le
          have h2 := mul_le_mul_of_nonneg_right h1 (norm_nonneg (φ_next (z.2 - piProj (z.1 : Space 3) P)))
          refine h2.trans (le_of_eq ?_)
          split_ifs <;> ring
        calc ‖a P * (b_prev P (z.1 : Space 3) * M_new P (z.1 : Space 3)) * φ_next (z.2 - piProj (z.1 : Space 3) P)‖ₑ =
              ENNReal.ofReal ‖a P * (b_prev P (z.1 : Space 3) * M_new P (z.1 : Space 3)) * φ_next (z.2 - piProj (z.1 : Space 3) P)‖ := by
              rw [← Real.enorm_eq_ofReal (norm_nonneg _), enorm_norm]
          _ ≤ ENNReal.ofReal ((C_β_tail / H₀ ^ N_tail) * ‖φ_next (z.2 - piProj (z.1 : Space 3) P)‖ +
                (if 200 * H₀ ≤ |z.2 - piProj (z.1 : Space 3) P| then ‖φ_next (z.2 - piProj (z.1 : Space 3) P)‖ else 0)) :=
              ENNReal.ofReal_le_ofReal hnorm_tot
          _ = ENNReal.ofReal (C_β_tail / H₀ ^ N_tail) * ‖φ_next (z.2 - piProj (z.1 : Space 3) P)‖ₑ +
                ({t : ℝ | 200 * H₀ ≤ |t - piProj (z.1 : Space 3) P|}).indicator
                  (fun t => ‖φ_next (t - piProj (z.1 : Space 3) P)‖ₑ) z.2 := by
              have hif_nn : 0 ≤ (if 200 * H₀ ≤ |z.2 - piProj (z.1 : Space 3) P| then ‖φ_next (z.2 - piProj (z.1 : Space 3) P)‖ else 0) := by
                split_ifs
                · exact norm_nonneg _
                · exact le_rfl
              rw [ENNReal.ofReal_add (by positivity) hif_nn,
                ENNReal.ofReal_mul (by positivity), ← Real.enorm_eq_ofReal (norm_nonneg _), enorm_norm]
              congr 1
              rw [Set.indicator_apply]
              by_cases hfar : 200 * H₀ ≤ |z.2 - piProj (z.1 : Space 3) P|
              · have hmem : z.2 ∈ {t : ℝ | 200 * H₀ ≤ |t - piProj (z.1 : Space 3) P|} := hfar
                rw [if_pos hfar, if_pos hmem, ← Real.enorm_eq_ofReal (norm_nonneg _), enorm_norm]
              · have hmem : z.2 ∉ {t : ℝ | 200 * H₀ ≤ |t - piProj (z.1 : Space 3) P|} := hfar
                rw [if_neg hfar, if_neg hmem, ENNReal.ofReal_zero]
      -- Integrate the RHS over `sphereProdMeas_g` via Tonelli!
      have hmeas_Ω : MeasurableSet (Ω idx_R)ᶜ := (Finset.measurableSet_biUnion _ fun p _ => hstrip_m p.1 p.2).compl
      have hterm1_int : (∫⁻ z : Metric.sphere (0 : Space 3) 1 × ℝ,
            ENNReal.ofReal (C_β_tail / H₀ ^ N_tail) * ‖φ_next (z.2 - piProj (z.1 : Space 3) P)‖ₑ ∂sphereProdMeas_g) =
          ENNReal.ofReal (volS * (C_β_tail * I_φ) * (1 / H₀ ^ N_tail)) := by
        have hpi_m : Measurable (fun z : Metric.sphere (0 : Space 3) 1 × ℝ => z.2 - piProj (z.1 : Space 3) P) := by
          unfold piProj
          exact (continuous_snd.sub (continuous_const.add
            ((innerSL ℝ P.1).continuous.comp (continuous_subtypeVal.comp continuous_fst)))).measurable
        have hm1 : Measurable (fun z : Metric.sphere (0 : Space 3) 1 × ℝ =>
            ENNReal.ofReal (C_β_tail / H₀ ^ N_tail) * ‖φ_next (z.2 - piProj (z.1 : Space 3) P)‖ₑ) :=
          measurable_const.mul (φ_next.continuous.enorm.measurable.comp hpi_m)
        rw [sphereProdMeas_g, lintegral_prod _ hm1.aemeasurable]
        have hinner : ∀ u : Metric.sphere (0 : Space 3) 1,
            (∫⁻ t : ℝ, ENNReal.ofReal (C_β_tail / H₀ ^ N_tail) * ‖φ_next (t - piProj (u : Space 3) P)‖ₑ) =
            ENNReal.ofReal (C_β_tail / H₀ ^ N_tail) * ENNReal.ofReal I_φ := by
          intro u
          have hmt : Measurable (fun t : ℝ => ‖φ_next (t - piProj (u : Space 3) P)‖ₑ) :=
            φ_next.continuous.enorm.measurable.comp (continuous_id.sub continuous_const).measurable
          rw [lintegral_const_mul _ hmt]
          congr 1
          have hmp := (measurePreserving_add_right (volume : Measure ℝ) (-piProj (u : Space 3) P)).lintegral_comp_emb
            (Homeomorph.addRight _).measurableEmbedding (fun s : ℝ => ‖φ_next s‖ₑ)
          have heq : (fun t : ℝ => ‖φ_next (t + -piProj (u : Space 3) P)‖ₑ) =
              fun t => ‖φ_next (t - piProj (u : Space 3) P)‖ₑ := funext fun t => by simp [sub_eq_add_neg]
          rw [heq] at hmp; rw [hmp, hIφ_eq]
        simp_rw [hinner]
        rw [lintegral_const, hvolS_eq, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring
      have hterm2_int : (∫⁻ z : Metric.sphere (0 : Space 3) 1 × ℝ,
            ({t : ℝ | 200 * H₀ ≤ |t - piProj (z.1 : Space 3) P|}).indicator
              (fun t => ‖φ_next (t - piProj (z.1 : Space 3) P)‖ₑ) z.2 ∂sphereProdMeas_g) ≤
          ENNReal.ofReal (volS * C_φ_tail * (1 / H₀ ^ N_tail)) := by
        have hpi_cont : Continuous (fun z : Metric.sphere (0 : Space 3) 1 × ℝ => z.2 - piProj (z.1 : Space 3) P) := by
          unfold piProj
          exact continuous_snd.sub (continuous_const.add
            ((innerSL ℝ P.1).continuous.comp (continuous_subtypeVal.comp continuous_fst)))
        have hset_m : MeasurableSet {z : Metric.sphere (0 : Space 3) 1 × ℝ | 200 * H₀ ≤ |z.2 - piProj (z.1 : Space 3) P|} :=
          (isClosed_le continuous_const hpi_cont.abs).measurableSet
        have hrew : (fun z : Metric.sphere (0 : Space 3) 1 × ℝ =>
            ({t : ℝ | 200 * H₀ ≤ |t - piProj (z.1 : Space 3) P|}).indicator
              (fun t => ‖φ_next (t - piProj (z.1 : Space 3) P)‖ₑ) z.2) =
            ({z : Metric.sphere (0 : Space 3) 1 × ℝ | 200 * H₀ ≤ |z.2 - piProj (z.1 : Space 3) P|}).indicator
              (fun z => ‖φ_next (z.2 - piProj (z.1 : Space 3) P)‖ₑ) := by
          funext z; simp [Set.indicator_apply]
        have hm : Measurable (fun z : Metric.sphere (0 : Space 3) 1 × ℝ =>
            ({t : ℝ | 200 * H₀ ≤ |t - piProj (z.1 : Space 3) P|}).indicator
              (fun t => ‖φ_next (t - piProj (z.1 : Space 3) P)‖ₑ) z.2) := by
          rw [hrew]; exact (φ_next.continuous.enorm.measurable.comp hpi_cont.measurable).indicator hset_m
        rw [sphereProdMeas_g, lintegral_prod _ hm.aemeasurable]
        have hinner : ∀ u : Metric.sphere (0 : Space 3) 1,
            (∫⁻ t : ℝ, ({t : ℝ | 200 * H₀ ≤ |t - piProj (u : Space 3) P|}).indicator
              (fun t => ‖φ_next (t - piProj (u : Space 3) P)‖ₑ) t) ≤
            ENNReal.ofReal (C_φ_tail / H₀ ^ N_tail) := by
          intro u
          have hmp := (measurePreserving_add_right (volume : Measure ℝ) (-piProj (u : Space 3) P)).lintegral_comp_emb
            (Homeomorph.addRight _).measurableEmbedding
            (fun s : ℝ => ({s : ℝ | 200 * H₀ ≤ |s|}).indicator (fun s => ‖φ_next s‖ₑ) s)
          have heq : (fun t : ℝ => ({s : ℝ | 200 * H₀ ≤ |s|}).indicator (fun s => ‖φ_next s‖ₑ) (t + -piProj (u : Space 3) P)) =
              fun t => ({t : ℝ | 200 * H₀ ≤ |t - piProj (u : Space 3) P|}).indicator
                (fun t => ‖φ_next (t - piProj (u : Space 3) P)‖ₑ) t := by
            funext t; simp [Set.indicator_apply, sub_eq_add_neg]
          rw [heq] at hmp
          rw [hmp, lintegral_indicator (isClosed_le continuous_const continuous_abs).measurableSet]
          have hsub : {s : ℝ | 200 * H₀ ≤ |s|} ⊆ {s : ℝ | H₀ ≤ |s|} := fun s hs => by
            show H₀ ≤ |s|; linarith [show 200 * H₀ ≤ |s| from hs]
          exact (lintegral_mono_set hsub).trans (hφ_tail H₀ hH₀)
        calc ∫⁻ u, _ ∂(volume : Measure (Space 3)).toSphere ≤
              ∫⁻ _u, ENNReal.ofReal (C_φ_tail / H₀ ^ N_tail) ∂(volume : Measure (Space 3)).toSphere :=
            lintegral_mono hinner
          _ = ENNReal.ofReal (C_φ_tail / H₀ ^ N_tail) * (volume : Measure (Space 3)).toSphere Set.univ := by
            rw [lintegral_const]
          _ = ENNReal.ofReal (volS * C_φ_tail * (1 / H₀ ^ N_tail)) := by
            rw [hvolS_eq, ← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
      calc ∫⁻ z in (Ω idx_R)ᶜ, ‖a P * (b_prev P (z.1 : Space 3) * M_new P (z.1 : Space 3)) * φ_next (z.2 - piProj (z.1 : Space 3) P)‖ₑ ∂sphereProdMeas_g ≤
            ∫⁻ z in (Ω idx_R)ᶜ, (ENNReal.ofReal (C_β_tail / H₀ ^ N_tail) * ‖φ_next (z.2 - piProj (z.1 : Space 3) P)‖ₑ +
              ({t : ℝ | 200 * H₀ ≤ |t - piProj (z.1 : Space 3) P|}).indicator
                (fun t => ‖φ_next (t - piProj (z.1 : Space 3) P)‖ₑ) z.2) ∂sphereProdMeas_g :=
            setLIntegral_mono' hmeas_Ω hpt_z
        _ ≤ ∫⁻ z, (ENNReal.ofReal (C_β_tail / H₀ ^ N_tail) * ‖φ_next (z.2 - piProj (z.1 : Space 3) P)‖ₑ +
              ({t : ℝ | 200 * H₀ ≤ |t - piProj (z.1 : Space 3) P|}).indicator
                (fun t => ‖φ_next (t - piProj (z.1 : Space 3) P)‖ₑ) z.2) ∂sphereProdMeas_g :=
            setLIntegral_le_lintegral _ _
        _ = (∫⁻ z, ENNReal.ofReal (C_β_tail / H₀ ^ N_tail) * ‖φ_next (z.2 - piProj (z.1 : Space 3) P)‖ₑ ∂sphereProdMeas_g) +
            (∫⁻ z, ({t : ℝ | 200 * H₀ ≤ |t - piProj (z.1 : Space 3) P|}).indicator
              (fun t => ‖φ_next (t - piProj (z.1 : Space 3) P)‖ₑ) z.2 ∂sphereProdMeas_g) := by
            refine lintegral_add_left ?_ _
            have hpi_m : Measurable (fun z : Metric.sphere (0 : Space 3) 1 × ℝ => z.2 - piProj (z.1 : Space 3) P) := by
              unfold piProj
              exact (continuous_snd.sub (continuous_const.add
                ((innerSL ℝ P.1).continuous.comp (continuous_subtypeVal.comp continuous_fst)))).measurable
            exact measurable_const.mul (φ_next.continuous.enorm.measurable.comp hpi_m)
        _ ≤ ENNReal.ofReal (volS * (C_β_tail * I_φ) * (1 / H₀ ^ N_tail)) +
            ENNReal.ofReal (volS * C_φ_tail * (1 / H₀ ^ N_tail)) := add_le_add hterm1_int.le hterm2_int
        _ = ENNReal.ofReal ((volS * (C_β_tail * I_φ + C_φ_tail)) * (1 / H₀ ^ N_tail)) := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
        _ ≤ ENNReal.ofReal ((volS * (C_β_tail * I_φ + C_φ_tail)) * (1 / V ^ (4 : ℕ))) :=
            ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hH₀_V (by positivity))
    -- Triangle inequality over `P ∈ S'`
    have htri : ∀ z : Metric.sphere (0 : Space 3) 1 × ℝ,
        ‖flattenedWaveSum_g S' a (fun t => φ_next t) (fun P u => b_prev P u * M_new P u) z‖ₑ ≤
        ∑ P ∈ S', ‖a P * (b_prev P (z.1 : Space 3) * M_new P (z.1 : Space 3)) * φ_next (z.2 - piProj (z.1 : Space 3) P)‖ₑ :=
      fun z => enorm_sum_le S' _
    have hlint_sum : ∀ (S : Finset (Param 3)) (F : Param 3 → Metric.sphere (0 : Space 3) 1 × ℝ → ℝ≥0∞),
        (∀ P ∈ S, Measurable (F P)) →
        (∫⁻ z in (Ω idx_R)ᶜ, ∑ P ∈ S, F P z ∂sphereProdMeas_g) =
          ∑ P ∈ S, ∫⁻ z in (Ω idx_R)ᶜ, F P z ∂sphereProdMeas_g := by
      intro S F hF; induction S using Finset.induction_on with
      | empty => simp
      | insert P S hP ih =>
        simp_rw [Finset.sum_insert hP]
        rw [lintegral_add_left (hF P (Finset.mem_insert_self _ _)), ih fun Q hQ => hF Q (Finset.mem_insert_of_mem hQ)]
    calc ∫⁻ z in (Ω idx_R)ᶜ, ‖flattenedWaveSum_g S' a (fun t => φ_next t) (fun P u => b_prev P u * M_new P u) z‖ₑ ∂sphereProdMeas_g ≤
          ∫⁻ z in (Ω idx_R)ᶜ, ∑ P ∈ S', ‖a P * (b_prev P (z.1 : Space 3) * M_new P (z.1 : Space 3)) * φ_next (z.2 - piProj (z.1 : Space 3) P)‖ₑ ∂sphereProdMeas_g :=
        lintegral_mono htri
      _ = ∑ P ∈ S', ∫⁻ z in (Ω idx_R)ᶜ, ‖a P * (b_prev P (z.1 : Space 3) * M_new P (z.1 : Space 3)) * φ_next (z.2 - piProj (z.1 : Space 3) P)‖ₑ ∂sphereProdMeas_g := by
        refine hlint_sum S' _ fun P _ => ?_
        have hM_cont : Continuous (fun z : Metric.sphere (0 : Space 3) 1 × ℝ => M_new P (z.1 : Space 3)) := by
          dsimp only [M_new]
          have hcsum : ∀ (S : Finset (Space 3)) (F : Space 3 → Metric.sphere (0 : Space 3) 1 × ℝ → ℂ),
              (∀ θ ∈ S, Continuous (F θ)) → Continuous (fun z => ∑ θ ∈ S, F θ z) := by
            intro S F hF; induction S using Finset.induction_on with
            | empty => simpa using continuous_const
            | insert θ S hθ ih =>
              simp_rw [Finset.sum_insert hθ]
              exact (hF θ (Finset.mem_insert_self _ _)).add (ih fun θ' hθ' => hF θ' (Finset.mem_insert_of_mem hθ'))
          exact hcsum Θ _ fun θ hθ =>
            (Complex.continuous_ofReal.comp ((hψ_cont θ hθ).comp (continuous_subtypeVal.comp continuous_fst))).mul continuous_const
        have hb_c : Continuous (fun z : Metric.sphere (0 : Space 3) 1 × ℝ => b_prev P (z.1 : Space 3)) :=
          (hb_cont P).comp (continuous_subtypeVal.comp continuous_fst)
        have hpi_c : Continuous (fun z : Metric.sphere (0 : Space 3) 1 × ℝ => z.2 - piProj (z.1 : Space 3) P) := by
          unfold piProj
          exact continuous_snd.sub (continuous_const.add
            ((innerSL ℝ P.1).continuous.comp (continuous_subtypeVal.comp continuous_fst)))
        exact (continuous_const.mul (hb_c.mul hM_cont) |>.mul (φ_next.continuous.comp hpi_c)).enorm.measurable
      _ ≤ ∑ _P ∈ S', ENNReal.ofReal ((volS * (C_β_tail * I_φ + C_φ_tail)) * (1 / V ^ (4 : ℕ))) :=
        Finset.sum_le_sum hpoint_bd
      _ = ENNReal.ofReal ((volS * (C_β_tail * I_φ + C_φ_tail)) * (1 / V ^ (4 : ℕ)) * (S'.card : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]


end S3Glue12

namespace S3Glue3

private abbrev CubeIdx3 := (Fin 3 → ℤ) × ℤ

private def kappaD_g3 (D : ℝ) (v : ℝ × ℝ) : ℝ :=
  (v.1 ^ 2 + v.2 ^ 2) / (1 + Real.sqrt (1 - (v.1 ^ 2 + v.2 ^ 2) / D ^ 2))

private def capOmega_g3 (D : ℝ) (θ e₁ e₂ : Space 3) (v : ℝ × ℝ) : Space 3 :=
  Real.sqrt (1 - (v.1 ^ 2 + v.2 ^ 2) / D ^ 2) • θ + (v.1 / D) • e₁ + (v.2 / D) • e₂

private def chartL_g3 (D : ℝ) (θ : Space 3) (P : Param 3) : Param 3 :=
  ((1 / D) • orthProj θ P.1 + ((1 / D ^ 2) * inner ℝ P.1 θ) • θ, piProj θ P)

private def deltaCoord_g3 (D : ℝ) (θ e₁ e₂ : Space 3) (P P_q : Param 3) (v : ℝ × ℝ) (i : Fin 4) : ℝ :=
  let Q := chartL_g3 D θ (P - P_q)
  match i with
  | 0 => inner ℝ Q.1 θ
  | 1 => inner ℝ Q.1 e₁
  | 2 => inner ℝ Q.1 e₂
  | 3 => -v.1 * inner ℝ Q.1 e₁ - v.2 * inner ℝ Q.1 e₂ + inner ℝ Q.1 θ * kappaD_g3 D v

private def basis4_g3 (θ e₁ e₂ : Space 3) : Fin 4 → Param 3
  | 0 => (θ, 0)
  | 1 => (e₁, 0)
  | 2 => (e₂, 0)
  | 3 => (0, 1)

private def swap12_g3 : Fin 4 → Fin 4
  | 0 => 0
  | 1 => 2
  | 2 => 1
  | 3 => 3

private def cubeIdxH0_g3 (H₀ : ℝ) (W : Param 3) : CubeIdx3 :=
  (fun j : Fin 3 => ⌊W.1 j / H₀⌋, ⌊W.2 / H₀⌋)

private def cubeCenter_g3 (H₀ : ℝ) (c : CubeIdx3) : Param 3 :=
  (WithLp.toLp 2 (fun j : Fin 3 => ((c.1 j : ℝ) + 1 / 2) * H₀), ((c.2 : ℝ) + 1 / 2) * H₀)

private def dilatedCube_g3 (r H₀ : ℝ) (c : CubeIdx3) : Set (Param 3) :=
  {W : Param 3 |
    (∀ j : Fin 3, |W.1 j - (cubeCenter_g3 H₀ c).1 j| ≤ (r / 2) * H₀) ∧
    |W.2 - (cubeCenter_g3 H₀ c).2| ≤ (r / 2) * H₀}

private lemma continuous_finset_sum_g3 {α β : Type*} [TopologicalSpace α]
    (S : Finset β) (F : β → α → ℂ) (hF : ∀ b ∈ S, Continuous (F b)) :
    Continuous (fun x => ∑ b ∈ S, F b x) := by
  induction S using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert b S hb ih =>
    simp_rw [Finset.sum_insert hb]
    exact (hF b (Finset.mem_insert_self _ _)).add (ih fun c hc => hF c (Finset.mem_insert_of_mem hc))

private lemma integral_finset_sum_g3 {β E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (S : Finset β) (F : β → α → E) (hF : ∀ b ∈ S, Integrable (F b) μ) :
    Integrable (fun x => ∑ b ∈ S, F b x) μ ∧
    (∫ x, ∑ b ∈ S, F b x ∂μ) = ∑ b ∈ S, ∫ x, F b x ∂μ := by
  induction S using Finset.induction_on with
  | empty => simp [integrable_zero]
  | insert b S hb ih =>
    simp_rw [Finset.sum_insert hb]
    obtain ⟨hS_int, hS_eq⟩ := ih fun c hc => hF c (Finset.mem_insert_of_mem hc)
    have hb_int := hF b (Finset.mem_insert_self _ _)
    exact ⟨hb_int.add hS_int, by rw [integral_add hb_int hS_int, hS_eq]⟩

private lemma norm_sum_sq_le_card_mul_sum_sq {β : Type*} (S : Finset β) (f : β → ℂ) :
    ‖∑ b ∈ S, f b‖ ^ 2 ≤ (S.card : ℝ) * ∑ b ∈ S, ‖f b‖ ^ 2 := by
  have h1 : ‖∑ b ∈ S, f b‖ ≤ ∑ b ∈ S, ‖f b‖ := norm_sum_le S f
  have h2 : (∑ b ∈ S, ‖f b‖) ^ 2 ≤ (S.card : ℝ) * ∑ b ∈ S, ‖f b‖ ^ 2 := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) (fun b => ‖f b‖)
    simpa [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul] using hcs
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2

/-- Elementary `D6 := {v : ℝ × ℝ | v.1^2 + v.2^2 < 6}` measure bound: `volume.real D6 ≤ 36`. -/
private lemma volume_real_D6_le :
    (volume : Measure (ℝ × ℝ)).real {v : ℝ × ℝ | v.1 ^ 2 + v.2 ^ 2 < 6} ≤ 36 := by
  have hsub : {v : ℝ × ℝ | v.1 ^ 2 + v.2 ^ 2 < 6} ⊆ Set.Icc (-3 : ℝ) 3 ×ˢ Set.Icc (-3 : ℝ) 3 := by
    intro v hv
    have h1 : |v.1| ≤ 3 := by
      have hsq : |v.1| ^ 2 ≤ 3 ^ 2 := by rw [sq_abs]; nlinarith [sq_nonneg v.2, show v.1^2 + v.2^2 < 6 from hv]
      nlinarith [abs_nonneg v.1]
    have h2 : |v.2| ≤ 3 := by
      have hsq : |v.2| ^ 2 ≤ 3 ^ 2 := by rw [sq_abs]; nlinarith [sq_nonneg v.1, show v.1^2 + v.2^2 < 6 from hv]
      nlinarith [abs_nonneg v.2]
    exact ⟨abs_le.mp h1, abs_le.mp h2⟩
  have hbox : (volume : Measure (ℝ × ℝ)) (Set.Icc (-3 : ℝ) 3 ×ˢ Set.Icc (-3 : ℝ) 3) = ENNReal.ofReal 36 := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  have hle : (volume : Measure (ℝ × ℝ)) {v : ℝ × ℝ | v.1 ^ 2 + v.2 ^ 2 < 6} ≤ ENNReal.ofReal 36 :=
    (measure_mono hsub).trans hbox.le
  rw [Measure.real]
  calc ((volume : Measure (ℝ × ℝ)) {v : ℝ × ℝ | v.1 ^ 2 + v.2 ^ 2 < 6}).toReal ≤ (ENNReal.ofReal 36).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    _ = 36 := ENNReal.toReal_ofReal (by norm_num)

/-- Algebraic Taylor shift identity:
`chartL D θ P = (chartL D θ P_q + piProj (capOmega v) (P - P_q) • (0, 1)) + ∑ i : Fin 4, deltaCoord ... i • basis4 i`. -/
private lemma chartL_taylor_shift_eq
    {D : ℝ} (hD : 10 ≤ D) {θ e₁ e₂ : Space 3}
    (hθ : ‖θ‖ = 1) (he1 : ‖e₁‖ = 1) (he2 : ‖e₂‖ = 1)
    (hθ1 : inner ℝ θ e₁ = 0) (hθ2 : inner ℝ θ e₂ = 0) (h12 : inner ℝ e₁ e₂ = 0)
    (hframe : ∀ y : Space 3, y = inner ℝ y θ • θ + inner ℝ y e₁ • e₁ + inner ℝ y e₂ • e₂)
    (hpiProj_eq : ∀ {v : ℝ × ℝ}, v.1 ^ 2 + v.2 ^ 2 ≤ 9 → ∀ P : Param 3,
      piProj (capOmega_g3 D θ e₁ e₂ v) P =
        (chartL_g3 D θ P).2 + v.1 * inner ℝ (chartL_g3 D θ P).1 e₁ +
        v.2 * inner ℝ (chartL_g3 D θ P).1 e₂ - inner ℝ (chartL_g3 D θ P).1 θ * kappaD_g3 D v)
    (P P_q : Param 3) {v : ℝ × ℝ} (hv : v.1 ^ 2 + v.2 ^ 2 ≤ 9) :
    chartL_g3 D θ P =
      (chartL_g3 D θ P_q + piProj (capOmega_g3 D θ e₁ e₂ v) (P - P_q) • ((0 : Space 3), (1 : ℝ))) +
        ∑ i : Fin 4, deltaCoord_g3 D θ e₁ e₂ P P_q v i • basis4_g3 θ e₁ e₂ i := by
  have hlin : chartL_g3 D θ (P - P_q) = chartL_g3 D θ P - chartL_g3 D θ P_q := by
    ext1
    · simp only [chartL_g3, Prod.fst_sub, orthProj, inner_sub_left, smul_sub, sub_smul]
      module
    · simp only [chartL_g3, Prod.snd_sub, piProj, Prod.fst_sub, inner_sub_left]
      ring
  have hsum : ∑ i : Fin 4, deltaCoord_g3 D θ e₁ e₂ P P_q v i • basis4_g3 θ e₁ e₂ i =
      ((chartL_g3 D θ (P - P_q)).1, deltaCoord_g3 D θ e₁ e₂ P P_q v 3) := by
    rw [Fin.sum_univ_four]
    ext1
    · simp only [Prod.fst_add, Prod.smul_fst, basis4_g3, smul_zero, add_zero, deltaCoord_g3]
      exact (hframe (chartL_g3 D θ (P - P_q)).1).symm
    · simp only [Prod.snd_add, Prod.smul_snd, basis4_g3, smul_zero, zero_add, add_zero, smul_eq_mul, mul_one, mul_zero]
  rw [hsum]
  ext1
  · simp only [Prod.fst_add, Prod.smul_fst, smul_zero, add_zero]
    have h1 : (chartL_g3 D θ (P - P_q)).1 = (chartL_g3 D θ P).1 - (chartL_g3 D θ P_q).1 :=
      congrArg Prod.fst hlin
    rw [h1]; abel
  · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, mul_one]
    have h2 : (chartL_g3 D θ (P - P_q)).2 = (chartL_g3 D θ P).2 - (chartL_g3 D θ P_q).2 :=
      congrArg Prod.snd hlin
    rw [hpiProj_eq hv (P - P_q)]
    dsimp only [deltaCoord_g3]
    linarith

/-- Norm bound on the Taylor displacement `H = ∑ i : Fin 4, deltaCoord ... i • basis4 i`:
`‖H‖ ≤ 30 * (Z_prev / D_next)` when `‖(P - P_q).1‖ ≤ 2 * Z_prev` and `v.1^2 + v.2^2 < 6`. -/
private lemma norm_taylor_shift_le
    {D Z_prev : ℝ} (hD : 10 ≤ D) (hZ : 0 ≤ Z_prev) {θ e₁ e₂ : Space 3}
    (hθ : ‖θ‖ = 1) (he1 : ‖e₁‖ = 1) (he2 : ‖e₂‖ = 1)
    {P P_q : Param 3} (hPQ : ‖(P - P_q).1‖ ≤ 2 * Z_prev)
    {v : ℝ × ℝ} (hv : v.1 ^ 2 + v.2 ^ 2 < 6) :
    ‖∑ i : Fin 4, deltaCoord_g3 D θ e₁ e₂ P P_q v i • basis4_g3 θ e₁ e₂ i‖ ≤ 30 * (Z_prev / D) := by
  set Q := chartL_g3 D θ (P - P_q)
  have hQ1_le : ‖Q.1‖ ≤ 2 * (Z_prev / D) := by
    dsimp only [Q, chartL_g3]
    have horth : ‖orthProj θ (P - P_q).1‖ ≤ ‖(P - P_q).1‖ := by
      have hpyth : ‖orthProj θ (P - P_q).1‖ ^ 2 + (inner ℝ (P - P_q).1 θ) ^ 2 = ‖(P - P_q).1‖ ^ 2 := by
        unfold orthProj
        rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
        simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
          RCLike.conj_to_real, real_inner_self_eq_norm_sq, hθ, one_pow, mul_one]
        rw [real_inner_comm θ (P - P_q).1]; ring
      nlinarith [sq_nonneg (inner ℝ (P - P_q).1 θ), norm_nonneg (orthProj θ (P - P_q).1), norm_nonneg (P - P_q).1]
    have h1 : ‖(1 / D) • orthProj θ (P - P_q).1‖ ≤ (1 / D) * (2 * Z_prev) := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (horth.trans hPQ) (by positivity)
    have h2 : ‖((1 / D ^ 2) * inner ℝ (P - P_q).1 θ) • θ‖ ≤ (1 / D ^ 2) * (2 * Z_prev) := by
      rw [norm_smul, hθ, mul_one, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
      have hin : |inner ℝ (P - P_q).1 θ| ≤ 2 * Z_prev :=
        (abs_real_inner_le_norm _ _).trans (by rw [hθ, mul_one]; exact hPQ)
      exact mul_le_mul_of_nonneg_left hin (by positivity)
    have hD2 : (1 / D ^ 2) * (2 * Z_prev) ≤ (1 / D) * (2 * Z_prev) := by
      have : 1 / D ^ 2 ≤ 1 / D := by rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
      exact mul_le_mul_of_nonneg_right this (by positivity)
    -- Better: orthogonality gives `‖Q.1‖^2 ≤ (2 Z / D)^2` directly!
    have hQ_sq : ‖(1 / D) • orthProj θ (P - P_q).1 + ((1 / D ^ 2) * inner ℝ (P - P_q).1 θ) • θ‖ ^ 2 ≤
        (2 * (Z_prev / D)) ^ 2 := by
      have horth_inner : inner ℝ (orthProj θ (P - P_q).1) θ = 0 := by
        unfold orthProj
        rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq, hθ, one_pow, mul_one, sub_self]
      have horth_inner' : inner ℝ θ (orthProj θ (P - P_q).1) = 0 := by
        rw [real_inner_comm]; exact horth_inner
      rw [← real_inner_self_eq_norm_sq]
      simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real, real_inner_self_eq_norm_sq, hθ, one_pow, mul_one,
        horth_inner, horth_inner', mul_zero, add_zero, zero_add]
      have hpyth : ‖orthProj θ (P - P_q).1‖ ^ 2 + (inner ℝ (P - P_q).1 θ) ^ 2 = ‖(P - P_q).1‖ ^ 2 := by
        unfold orthProj
        rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
        simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
          RCLike.conj_to_real, real_inner_self_eq_norm_sq, hθ, one_pow, mul_one]
        rw [real_inner_comm θ (P - P_q).1]; ring
      have hD4 : (1 / D ^ 2) ^ 2 ≤ (1 / D) ^ 2 := by
        rw [div_pow, div_pow, one_pow, div_le_div_iff₀ (by positivity) (by positivity)]
        have hD2 : 1 ≤ D ^ 2 := by nlinarith
        nlinarith [sq_nonneg D]
      have h1' : (1 / D) ^ 2 * ‖orthProj θ (P - P_q).1‖ ^ 2 +
          (1 / D ^ 2) ^ 2 * (inner ℝ (P - P_q).1 θ) ^ 2 ≤ (1 / D) ^ 2 * ‖(P - P_q).1‖ ^ 2 := by
        have := mul_le_mul_of_nonneg_right hD4 (sq_nonneg (inner ℝ (P - P_q).1 θ))
        nlinarith [hpyth]
      have h2' : ‖(P - P_q).1‖ ^ 2 ≤ (2 * Z_prev) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hPQ 2
      have h3' : (1 / D) ^ 2 * ‖(P - P_q).1‖ ^ 2 ≤ (1 / D) ^ 2 * (2 * Z_prev) ^ 2 :=
        mul_le_mul_of_nonneg_left h2' (by positivity)
      calc (1 / D) * ((1 / D) * ‖orthProj θ (P - P_q).1‖ ^ 2) +
            (1 / D ^ 2 * inner ℝ (P - P_q).1 θ) * (1 / D ^ 2 * inner ℝ (P - P_q).1 θ) =
            (1 / D) ^ 2 * ‖orthProj θ (P - P_q).1‖ ^ 2 + (1 / D ^ 2) ^ 2 * (inner ℝ (P - P_q).1 θ) ^ 2 := by ring
        _ ≤ (1 / D) ^ 2 * (2 * Z_prev) ^ 2 := h1'.trans h3'
        _ = (2 * (Z_prev / D)) ^ 2 := by ring
    nlinarith [norm_nonneg ((1 / D) • orthProj θ (P - P_q).1 + ((1 / D ^ 2) * inner ℝ (P - P_q).1 θ) • θ),
      show (0 : ℝ) ≤ 2 * (Z_prev / D) by positivity]
  have hv1 : |v.1| ≤ 3 := by
    have hsq : |v.1| ^ 2 ≤ 3 ^ 2 := by rw [sq_abs]; nlinarith [sq_nonneg v.2, hv]
    nlinarith [abs_nonneg v.1]
  have hv2 : |v.2| ≤ 3 := by
    have hsq : |v.2| ^ 2 ≤ 3 ^ 2 := by rw [sq_abs]; nlinarith [sq_nonneg v.1, hv]
    nlinarith [abs_nonneg v.2]
  have hkap : |kappaD_g3 D v| ≤ 6 := by
    unfold kappaD_g3
    have hnn : 0 ≤ (v.1 ^ 2 + v.2 ^ 2) / (1 + Real.sqrt (1 - (v.1 ^ 2 + v.2 ^ 2) / D ^ 2)) :=
      div_nonneg (by positivity) (by linarith [Real.sqrt_nonneg (1 - (v.1 ^ 2 + v.2 ^ 2) / D ^ 2)])
    rw [abs_of_nonneg hnn, div_le_iff₀ (by linarith [Real.sqrt_nonneg (1 - (v.1 ^ 2 + v.2 ^ 2) / D ^ 2)])]
    nlinarith [Real.sqrt_nonneg (1 - (v.1 ^ 2 + v.2 ^ 2) / D ^ 2), hv]
  have hqθ : |inner ℝ Q.1 θ| ≤ 2 * (Z_prev / D) :=
    (abs_real_inner_le_norm _ _).trans (by rw [hθ, mul_one]; exact hQ1_le)
  have hq1 : |inner ℝ Q.1 e₁| ≤ 2 * (Z_prev / D) :=
    (abs_real_inner_le_norm _ _).trans (by rw [he1, mul_one]; exact hQ1_le)
  have hq2 : |inner ℝ Q.1 e₂| ≤ 2 * (Z_prev / D) :=
    (abs_real_inner_le_norm _ _).trans (by rw [he2, mul_one]; exact hQ1_le)
  have hΔ_le : ∀ i : Fin 4, |deltaCoord_g3 D θ e₁ e₂ P P_q v i| * ‖basis4_g3 θ e₁ e₂ i‖ ≤
      (if i = 3 then 24 else 2) * (Z_prev / D) := by
    intro i
    have hbn : ‖basis4_g3 θ e₁ e₂ i‖ = 1 := by
      fin_cases i <;> simp [basis4_g3, Prod.norm_def, hθ, he1, he2]
    rw [hbn, mul_one]
    fin_cases i
    · simpa [deltaCoord_g3] using hqθ
    · simpa [deltaCoord_g3] using hq1
    · simpa [deltaCoord_g3] using hq2
    · simp only [Fin.isValue, ite_true, deltaCoord_g3]
      have ht1 : |-v.1 * inner ℝ Q.1 e₁| ≤ 6 * (Z_prev / D) := by
        rw [abs_mul, abs_neg]
        calc |v.1| * |inner ℝ Q.1 e₁| ≤ 3 * (2 * (Z_prev / D)) :=
              mul_le_mul hv1 hq1 (abs_nonneg _) (by norm_num)
          _ = 6 * (Z_prev / D) := by ring
      have ht2 : |v.2 * inner ℝ Q.1 e₂| ≤ 6 * (Z_prev / D) := by
        rw [abs_mul]
        calc |v.2| * |inner ℝ Q.1 e₂| ≤ 3 * (2 * (Z_prev / D)) :=
              mul_le_mul hv2 hq2 (abs_nonneg _) (by norm_num)
          _ = 6 * (Z_prev / D) := by ring
      have ht3 : |inner ℝ Q.1 θ * kappaD_g3 D v| ≤ 12 * (Z_prev / D) := by
        rw [abs_mul]
        calc |inner ℝ Q.1 θ| * |kappaD_g3 D v| ≤ (2 * (Z_prev / D)) * 6 :=
              mul_le_mul hqθ hkap (abs_nonneg _) (by positivity)
          _ = 12 * (Z_prev / D) := by ring
      have htri1 : |-v.1 * inner ℝ Q.1 e₁ - v.2 * inner ℝ Q.1 e₂| ≤ |-v.1 * inner ℝ Q.1 e₁| + |v.2 * inner ℝ Q.1 e₂| := by
        rw [sub_eq_add_neg]; exact (abs_add_le _ _).trans (by rw [abs_neg])
      have htri2 := abs_add_le (-v.1 * inner ℝ Q.1 e₁ - v.2 * inner ℝ Q.1 e₂) (inner ℝ Q.1 θ * kappaD_g3 D v)
      change |-v.1 * inner ℝ Q.1 e₁ - v.2 * inner ℝ Q.1 e₂ + inner ℝ Q.1 θ * kappaD_g3 D v| ≤ 24 * (Z_prev / D)
      linarith
  calc ‖∑ i : Fin 4, deltaCoord_g3 D θ e₁ e₂ P P_q v i • basis4_g3 θ e₁ e₂ i‖ ≤
        ∑ i : Fin 4, ‖deltaCoord_g3 D θ e₁ e₂ P P_q v i • basis4_g3 θ e₁ e₂ i‖ := norm_sum_le _ _
    _ = ∑ i : Fin 4, |deltaCoord_g3 D θ e₁ e₂ P P_q v i| * ‖basis4_g3 θ e₁ e₂ i‖ := by
        refine Finset.sum_congr rfl fun i _ => by rw [norm_smul, Real.norm_eq_abs]
    _ ≤ ∑ i : Fin 4, (if i = 3 then (24 : ℝ) else 2) * (Z_prev / D) := Finset.sum_le_sum fun i _ => hΔ_le i
    _ = 30 * (Z_prev / D) := by rw [Fin.sum_univ_four]; simp; ring

/-- Unified `L^2(D6 × ℝ)` bound for convolution tail terms (`T_high_n` and `T_heavy`):
if `∀ v ∈ D6, ∀ q ∈ A_X, Continuous (F_q v) ∧ Integrable (fun y => ‖F_q v y‖^2) ∧ ∫ y, ‖F_q v y‖^2 ≤ B_tail * (#S_q)^2`,
then `∫ p in D6 ×ˢ univ, ‖ψ_θ(capOmega p.1) * ∑ q ∈ A_X, ∫ y, φ_L2 (p.2 - s_q p.1 - y) * F_q p.1 y‖^2 ≤
36 * (∫ ‖φ_L2‖)^2 * B_tail * (#S_X)^3`. -/
private lemma glue3_conv_l2_of_energy_bound
    {ι : Type*} [DecidableEq ι]
    (φ_L2 : SchwartzMap ℝ ℂ)
    (hyoung : ∀ (F : ℝ → ℂ), Continuous F → Integrable (fun y : ℝ => ‖F y‖ ^ 2) volume →
      Integrable (fun t : ℝ => ‖∫ y : ℝ, φ_L2 (t - y) * F y‖ ^ 2) volume ∧
      ∫ t : ℝ, ‖∫ y : ℝ, φ_L2 (t - y) * F y‖ ^ 2 ≤ (∫ s : ℝ, ‖φ_L2 s‖) ^ 2 * ∫ y : ℝ, ‖F y‖ ^ 2)
    (A_X : Finset ι) (S_q : ι → Finset (Param 3)) (S_X : Finset (Param 3))
    (hA_card : A_X.card ≤ S_X.card)
    (hSq_sum : ∑ q ∈ A_X, (S_q q).card ≤ S_X.card)
    (w_cap : ℝ × ℝ → ℝ) (hw_cap : ∀ v, 0 ≤ w_cap v ∧ w_cap v ≤ 1)
    (s_q : ι → (ℝ × ℝ) → ℝ) (F_q : ι → (ℝ × ℝ) → ℝ → ℂ)
    {B_tail : ℝ} (hB_tail : 0 ≤ B_tail)
    (hF_cont : ∀ q ∈ A_X, ∀ v : ℝ × ℝ, v.1 ^ 2 + v.2 ^ 2 < 6 → Continuous (F_q q v))
    (hF_l2 : ∀ q ∈ A_X, ∀ v : ℝ × ℝ, v.1 ^ 2 + v.2 ^ 2 < 6 →
      Integrable (fun y : ℝ => ‖F_q q v y‖ ^ 2) volume ∧
      ∫ y : ℝ, ‖F_q q v y‖ ^ 2 ≤ B_tail * ((S_q q).card : ℝ) ^ 2)
    (hmeas_tot : AEStronglyMeasurable
      (fun p : (ℝ × ℝ) × ℝ => ‖(w_cap p.1 : ℂ) * ∑ q ∈ A_X, ∫ y : ℝ, φ_L2 (p.2 - s_q q p.1 - y) * F_q q p.1 y‖ ^ 2)
      ((volume.restrict {v : ℝ × ℝ | v.1 ^ 2 + v.2 ^ 2 < 6}).prod volume)) :
    let D6 : Set (ℝ × ℝ) := {v : ℝ × ℝ | v.1 ^ 2 + v.2 ^ 2 < 6}
    Integrable (fun p : (ℝ × ℝ) × ℝ =>
        ‖(w_cap p.1 : ℂ) * ∑ q ∈ A_X, ∫ y : ℝ, φ_L2 (p.2 - s_q q p.1 - y) * F_q q p.1 y‖ ^ 2)
      ((volume.restrict D6).prod volume) ∧
    ∫ p : (ℝ × ℝ) × ℝ,
        ‖(w_cap p.1 : ℂ) * ∑ q ∈ A_X, ∫ y : ℝ, φ_L2 (p.2 - s_q q p.1 - y) * F_q q p.1 y‖ ^ 2
      ∂((volume.restrict D6).prod volume) ≤
      36 * (∫ s : ℝ, ‖φ_L2 s‖) ^ 2 * B_tail * (S_X.card : ℝ) ^ 3 := by
  intro D6
  let Iφ : ℝ := ∫ s : ℝ, ‖φ_L2 s‖
  have hIφ_nn : 0 ≤ Iφ := integral_nonneg fun _ => norm_nonneg _
  have hD6_meas : MeasurableSet D6 :=
    (isOpen_lt ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const).measurableSet
  have hD6_fin : (volume : Measure (ℝ × ℝ)) D6 ≠ ⊤ := by
    have hsub : D6 ⊆ Set.Icc (-3 : ℝ) 3 ×ˢ Set.Icc (-3 : ℝ) 3 := by
      intro v hv
      have h1 : |v.1| ≤ 3 := by
        have hsq : |v.1| ^ 2 ≤ 3 ^ 2 := by rw [sq_abs]; nlinarith [sq_nonneg v.2, show v.1^2 + v.2^2 < 6 from hv]
        nlinarith [abs_nonneg v.1]
      have h2 : |v.2| ≤ 3 := by
        have hsq : |v.2| ^ 2 ≤ 3 ^ 2 := by rw [sq_abs]; nlinarith [sq_nonneg v.1, show v.1^2 + v.2^2 < 6 from hv]
        nlinarith [abs_nonneg v.2]
      exact ⟨abs_le.mp h1, abs_le.mp h2⟩
    have hbox : (volume : Measure (ℝ × ℝ)) (Set.Icc (-3 : ℝ) 3 ×ˢ Set.Icc (-3 : ℝ) 3) = ENNReal.ofReal 36 := by
      rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, ← ENNReal.ofReal_mul (by norm_num)]
      norm_num
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((measure_mono hsub).trans hbox.le)
  have hsum_sq_card : ∑ q ∈ A_X, ((S_q q).card : ℝ) ^ 2 ≤ (S_X.card : ℝ) ^ 2 := by
    have hle1 : ∑ q ∈ A_X, ((S_q q).card : ℝ) ^ 2 ≤ (∑ q ∈ A_X, ((S_q q).card : ℝ)) ^ 2 := by
      have h1 : ∀ q ∈ A_X, ((S_q q).card : ℝ) ≤ ∑ q' ∈ A_X, ((S_q q').card : ℝ) :=
        fun q hq => Finset.single_le_sum (f := fun q' => ((S_q q').card : ℝ)) (fun _ _ => Nat.cast_nonneg _) hq
      calc ∑ q ∈ A_X, ((S_q q).card : ℝ) ^ 2 = ∑ q ∈ A_X, ((S_q q).card : ℝ) * ((S_q q).card : ℝ) := by
            refine Finset.sum_congr rfl fun _ _ => sq _
        _ ≤ ∑ q ∈ A_X, ((S_q q).card : ℝ) * (∑ q' ∈ A_X, ((S_q q').card : ℝ)) :=
            Finset.sum_le_sum fun q hq => mul_le_mul_of_nonneg_left (h1 q hq) (Nat.cast_nonneg _)
        _ = (∑ q ∈ A_X, ((S_q q).card : ℝ)) ^ 2 := by rw [← Finset.sum_mul, sq]
    have hsum_R : ∑ q ∈ A_X, ((S_q q).card : ℝ) ≤ (S_X.card : ℝ) := by exact_mod_cast hSq_sum
    exact hle1.trans (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) hsum_R 2)
  -- For each `v ∈ D6`, prove integrability in `t` and fiberwise `L^2` bound `≤ Iφ^2 * B_tail * (#S_X)^3`
  have hfiber : ∀ v ∈ D6,
      Integrable (fun t : ℝ => ‖(w_cap v : ℂ) * ∑ q ∈ A_X, ∫ y : ℝ, φ_L2 (t - s_q q v - y) * F_q q v y‖ ^ 2) volume ∧
      ∫ t : ℝ, ‖(w_cap v : ℂ) * ∑ q ∈ A_X, ∫ y : ℝ, φ_L2 (t - s_q q v - y) * F_q q v y‖ ^ 2 ≤
        Iφ ^ 2 * B_tail * (S_X.card : ℝ) ^ 3 := by
    intro v hv
    have hq_shift : ∀ q ∈ A_X,
        Integrable (fun t : ℝ => ‖∫ y : ℝ, φ_L2 (t - s_q q v - y) * F_q q v y‖ ^ 2) volume ∧
        ∫ t : ℝ, ‖∫ y : ℝ, φ_L2 (t - s_q q v - y) * F_q q v y‖ ^ 2 ≤
          Iφ ^ 2 * (B_tail * ((S_q q).card : ℝ) ^ 2) := by
      intro q hq
      obtain ⟨hl2, hl2_bd⟩ := hF_l2 q hq v hv
      obtain ⟨hy_int, hy_bd⟩ := hyoung (F_q q v) (hF_cont q hq v hv) hl2
      have hmp := measurePreserving_add_right (volume : Measure ℝ) (-s_q q v)
      have hrew : (fun t : ℝ => ‖∫ y : ℝ, φ_L2 ((t + -s_q q v) - y) * F_q q v y‖ ^ 2) =
          fun t => ‖∫ y : ℝ, φ_L2 (t - s_q q v - y) * F_q q v y‖ ^ 2 := by
        funext t; simp [sub_eq_add_neg]
      have hint_s : Integrable (fun t : ℝ => ‖∫ y : ℝ, φ_L2 (t - s_q q v - y) * F_q q v y‖ ^ 2) volume := by
        rw [← hrew]
        exact (hmp.integrable_comp_emb (Homeomorph.addRight (-s_q q v)).measurableEmbedding).mpr hy_int
      have heq_s : ∫ t : ℝ, ‖∫ y : ℝ, φ_L2 (t - s_q q v - y) * F_q q v y‖ ^ 2 =
          ∫ t : ℝ, ‖∫ y : ℝ, φ_L2 (t - y) * F_q q v y‖ ^ 2 := by
        rw [← hrew]
        exact hmp.integral_comp (Homeomorph.addRight (-s_q q v)).measurableEmbedding
          (fun u => ‖∫ y : ℝ, φ_L2 (u - y) * F_q q v y‖ ^ 2)
      refine ⟨hint_s, ?_⟩
      rw [heq_s]
      exact hy_bd.trans (mul_le_mul_of_nonneg_left hl2_bd (sq_nonneg _))
    obtain ⟨hsum_int, hsum_eq⟩ := integral_finset_sum_g3 A_X
      (fun q t => ‖∫ y : ℝ, φ_L2 (t - s_q q v - y) * F_q q v y‖ ^ 2)
      (fun q hq => (hq_shift q hq).1)
    have hpt : ∀ t : ℝ,
        ‖(w_cap v : ℂ) * ∑ q ∈ A_X, ∫ y : ℝ, φ_L2 (t - s_q q v - y) * F_q q v y‖ ^ 2 ≤
          (A_X.card : ℝ) * ∑ q ∈ A_X, ‖∫ y : ℝ, φ_L2 (t - s_q q v - y) * F_q q v y‖ ^ 2 := by
      intro t
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw_cap v).1, mul_pow]
      have hw1 : (w_cap v) ^ 2 ≤ 1 := by nlinarith [(hw_cap v).1, (hw_cap v).2]
      calc (w_cap v) ^ 2 * ‖∑ q ∈ A_X, ∫ y : ℝ, φ_L2 (t - s_q q v - y) * F_q q v y‖ ^ 2 ≤
            1 * ‖∑ q ∈ A_X, ∫ y : ℝ, φ_L2 (t - s_q q v - y) * F_q q v y‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hw1 (sq_nonneg _)
        _ = ‖∑ q ∈ A_X, ∫ y : ℝ, φ_L2 (t - s_q q v - y) * F_q q v y‖ ^ 2 := one_mul _
        _ ≤ _ := norm_sum_sq_le_card_mul_sum_sq A_X _
    have hcont_t : Continuous (fun t : ℝ =>
        ‖(w_cap v : ℂ) * ∑ q ∈ A_X, ∫ y : ℝ, φ_L2 (t - s_q q v - y) * F_q q v y‖ ^ 2) := by
      -- Even simpler: continuity of `t ↦ ∫ y, φ_L2 (t - s - y) * F y` by dominated convergence / uniform continuity of `φ_L2`
      -- Or we can just use `hmeas_tot` via `integrable_prod_iff`! Wait: here we need AEStronglyMeasurable in `t` for fixed `v`.
      -- Prove continuity of each `q`-convolution using `φ_L2` boundedness + `F_q ∈ L^2` + `φ_L2 ∈ L^2`!
      have hconv_cont : ∀ q ∈ A_X, Continuous (fun t : ℝ => ∫ y : ℝ, φ_L2 (t - s_q q v - y) * F_q q v y) := by
        intro q hq
        obtain ⟨hl2, _⟩ := hF_l2 q hq v hv
        have hF_c := hF_cont q hq v hv
        -- Dominate on `Metric.ball t₀ 1` by `M_φ * (1 + |t₀ - s_q q v - y|)^{-6} * ‖F_q q v y‖`!
        obtain ⟨C0, hC0⟩ := φ_L2.decay' 0 0
        obtain ⟨C6, hC6⟩ := φ_L2.decay' 6 0
        let Mφ : ℝ := max 1 (2 ^ (6 : ℕ) * (max 0 C0 + max 0 C6))
        have hφ_dec : ∀ u : ℝ, ‖φ_L2 u‖ ≤ Mφ * (1 + |u|) ^ (-(6 : ℝ)) := by
          intro u
          have hpos : 0 < (1 + |u|) ^ 6 := by positivity
          rw [show (1 + |u|) ^ (-(6 : ℝ)) = ((1 + |u|) ^ 6)⁻¹ by
            rw [Real.rpow_neg (by linarith [abs_nonneg u]), ← Real.rpow_natCast]; norm_num]
          rw [← div_eq_mul_inv, le_div_iff₀ hpos]
          have hpow : (1 + |u|) ^ 6 ≤ 2 ^ 6 * (1 + |u| ^ 6) := by
            rcases le_or_gt |u| 1 with hle | hgt
            · have h1 : (1 + |u|) ^ 6 ≤ 2 ^ 6 := pow_le_pow_left₀ (by linarith [abs_nonneg u]) (by linarith) 6
              nlinarith [pow_nonneg (abs_nonneg u) 6]
            · have h1 : (1 + |u|) ^ 6 ≤ (2 * |u|) ^ 6 := pow_le_pow_left₀ (by linarith [abs_nonneg u]) (by linarith) 6
              rw [mul_pow] at h1; linarith
          have hb0 : ‖φ_L2 u‖ ≤ max 0 C0 := by
            have := hC0 u; simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at this; exact this.trans (le_max_right _ _)
          have hb6 : |u| ^ 6 * ‖φ_L2 u‖ ≤ max 0 C6 := by
            have := hC6 u; simp only [Real.norm_eq_abs, norm_iteratedFDeriv_zero] at this; exact this.trans (le_max_right _ _)
          calc ‖φ_L2 u‖ * (1 + |u|) ^ 6 ≤ ‖φ_L2 u‖ * (2 ^ 6 * (1 + |u| ^ 6)) := mul_le_mul_of_nonneg_left hpow (norm_nonneg _)
            _ = 2 ^ 6 * (‖φ_L2 u‖ + |u| ^ 6 * ‖φ_L2 u‖) := by ring
            _ ≤ 2 ^ 6 * (max 0 C0 + max 0 C6) := mul_le_mul_of_nonneg_left (add_le_add hb0 hb6) (by positivity)
            _ ≤ Mφ := le_max_right _ _
        refine continuous_iff_continuousAt.mpr fun t₀ => ?_
        let bound : ℝ → ℝ := fun y => (2 ^ 6 * Mφ) * (1 + |t₀ - s_q q v - y|) ^ (-(6 : ℝ)) * ‖F_q q v y‖
        have hdec_int : Integrable (fun y : ℝ => (1 + |t₀ - s_q q v - y|) ^ (-(12 : ℝ))) volume := by
          have hbase := integrable_rpow_neg_one_add_norm_sq (E := ℝ) (μ := volume) (r := (12 : ℝ)) (by simp)
          have h0 : Integrable (fun u : ℝ => (1 + |u|) ^ (-(12 : ℝ))) volume :=
            hbase.mono' (((continuous_const.add continuous_abs).rpow_const (fun u => Or.inl (by show (1:ℝ) + |u| ≠ 0; linarith [abs_nonneg u]))).aestronglyMeasurable)
              (Eventually.of_forall fun u => by
                rw [Real.norm_of_nonneg (Real.rpow_nonneg (by linarith [abs_nonneg u]) _)]
                have h1 : 1 + ‖u‖ ^ 2 ≤ (1 + |u|) ^ 2 := by rw [Real.norm_eq_abs]; nlinarith [abs_nonneg u]
                have h2 := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < 1 + ‖u‖ ^ 2) h1 (by norm_num : (-(6 : ℝ)) ≤ 0)
                have heq1 : (1 + |u|) ^ (-(12 : ℝ)) = ((1 + |u|) ^ 2) ^ (-(6 : ℝ)) := by
                  rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by linarith [abs_nonneg u])]; norm_num
                have heq2 : (1 + ‖u‖ ^ 2) ^ (-(12 : ℝ) / 2) = (1 + ‖u‖ ^ 2) ^ (-(6 : ℝ)) := by norm_num
                rw [heq1, heq2]; exact h2)
          have hmp : MeasurePreserving (fun y : ℝ => (t₀ - s_q q v) - y) volume volume := by
            have hcomp := (measurePreserving_add_left (volume : Measure ℝ) (t₀ - s_q q v)).comp
              (Measure.measurePreserving_neg (volume : Measure ℝ))
            convert hcomp using 1; funext y; simp [Function.comp_apply, sub_eq_add_neg]
          exact (hmp.integrable_comp_emb (Homeomorph.subLeft (t₀ - s_q q v)).measurableEmbedding).mpr h0
        have hbound_int : Integrable bound volume := by
          refine ((hdec_int.add hl2).const_mul (2 ^ 6 * Mφ)).mono' ?_ (Eventually.of_forall fun y => ?_)
          · exact ((continuous_const.mul ((continuous_const.add (continuous_const.sub continuous_id).abs).rpow_const
              (fun y => Or.inl (by show (1:ℝ) + |t₀ - s_q q v - y| ≠ 0; linarith [abs_nonneg (t₀ - s_q q v - y)])))).mul hF_c.norm).aestronglyMeasurable
          · have hM_nn : 0 ≤ Mφ := le_trans zero_le_one (le_max_left _ _)
            have ha_nn : 0 ≤ (1 + |t₀ - s_q q v - y|) ^ (-(6 : ℝ)) :=
              Real.rpow_nonneg (by linarith [abs_nonneg (t₀ - s_q q v - y)]) _
            rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (by positivity) ha_nn) (norm_nonneg _))]
            have hsq_eq : ((1 + |t₀ - s_q q v - y|) ^ (-(6 : ℝ))) ^ 2 = (1 + |t₀ - s_q q v - y|) ^ (-(12 : ℝ)) := by
              rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by linarith [abs_nonneg (t₀ - s_q q v - y)])]; norm_num
            have ham : (1 + |t₀ - s_q q v - y|) ^ (-(6 : ℝ)) * ‖F_q q v y‖ ≤
                (1 + |t₀ - s_q q v - y|) ^ (-(12 : ℝ)) + ‖F_q q v y‖ ^ 2 := by
              nlinarith [sq_nonneg ((1 + |t₀ - s_q q v - y|) ^ (-(6 : ℝ)) - ‖F_q q v y‖), hsq_eq]
            show (2 ^ 6 * Mφ) * (1 + |t₀ - s_q q v - y|) ^ (-(6 : ℝ)) * ‖F_q q v y‖ ≤
              (2 ^ 6 * Mφ) * ((1 + |t₀ - s_q q v - y|) ^ (-(12 : ℝ)) + ‖F_q q v y‖ ^ 2)
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left ham (by positivity)
        refine continuousAt_of_dominated (bound := bound) ?_ ?_ hbound_int ?_
        · exact Eventually.of_forall fun t =>
            ((φ_L2.continuous.comp (continuous_const.sub continuous_id)).mul hF_c).aestronglyMeasurable
        · filter_upwards [Metric.ball_mem_nhds t₀ zero_lt_one] with t ht
          refine Eventually.of_forall fun y => ?_
          rw [norm_mul]
          have ht1 : |t - t₀| < 1 := by rwa [Metric.mem_ball, Real.dist_eq] at ht
          have htri : 1 + |t₀ - s_q q v - y| ≤ 2 * (1 + |t - s_q q v - y|) := by
            have : |t₀ - s_q q v - y| ≤ |t - s_q q v - y| + |t - t₀| := by
              have heq : t₀ - s_q q v - y = (t - s_q q v - y) - (t - t₀) := by ring
              rw [heq]; exact abs_sub _ _
            linarith [abs_nonneg (t - s_q q v - y)]
          have hrp := Real.rpow_le_rpow_of_nonpos (by linarith [abs_nonneg (t₀ - s_q q v - y)]) htri (by norm_num : (-(6 : ℝ)) ≤ 0)
          rw [Real.mul_rpow (by norm_num) (by linarith [abs_nonneg (t - s_q q v - y)])] at hrp
          have h2inv : (2 : ℝ) ^ (-(6 : ℝ)) * (2 ^ 6 : ℝ) = 1 := by
            rw [Real.rpow_neg (by norm_num), show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, inv_mul_cancel₀ (by norm_num)]
          have h1 : (1 + |t - s_q q v - y|) ^ (-(6 : ℝ)) ≤ (2 ^ 6 : ℝ) * (1 + |t₀ - s_q q v - y|) ^ (-(6 : ℝ)) := by
            have hmul := mul_le_mul_of_nonneg_right hrp (by positivity : (0 : ℝ) ≤ 2 ^ 6)
            have heq1 : (1 + |t - s_q q v - y|) ^ (-(6 : ℝ)) =
                ((2 : ℝ) ^ (-(6 : ℝ)) * (1 + |t - s_q q v - y|) ^ (-(6 : ℝ))) * (2 ^ 6 : ℝ) := by
              rw [← mul_comm (2 ^ 6 : ℝ), ← mul_assoc, mul_comm (2 ^ 6 : ℝ), h2inv, one_mul]
            calc (1 + |t - s_q q v - y|) ^ (-(6 : ℝ)) =
                  ((2 : ℝ) ^ (-(6 : ℝ)) * (1 + |t - s_q q v - y|) ^ (-(6 : ℝ))) * (2 ^ 6 : ℝ) := heq1
              _ ≤ (1 + |t₀ - s_q q v - y|) ^ (-(6 : ℝ)) * (2 ^ 6 : ℝ) := hmul
              _ = _ := mul_comm _ _
          have hM_nn : 0 ≤ Mφ := le_trans zero_le_one (le_max_left _ _)
          have hφ_bd : ‖φ_L2 (t - s_q q v - y)‖ ≤ (2 ^ 6 * Mφ) * (1 + |t₀ - s_q q v - y|) ^ (-(6 : ℝ)) := by
            calc ‖φ_L2 (t - s_q q v - y)‖ ≤ Mφ * (1 + |t - s_q q v - y|) ^ (-(6 : ℝ)) := hφ_dec _
              _ ≤ Mφ * ((2 ^ 6 : ℝ) * (1 + |t₀ - s_q q v - y|) ^ (-(6 : ℝ))) := mul_le_mul_of_nonneg_left h1 hM_nn
              _ = _ := by ring
          exact mul_le_mul_of_nonneg_right hφ_bd (norm_nonneg _)
        · exact Eventually.of_forall fun y =>
            ((φ_L2.continuous.comp ((continuous_id.sub continuous_const).sub continuous_const)).mul continuous_const).continuousAt
      exact (continuous_const.mul (continuous_finset_sum_g3 A_X _ hconv_cont)).norm.pow 2
    have hfib_int : Integrable (fun t : ℝ => ‖(w_cap v : ℂ) * ∑ q ∈ A_X, ∫ y : ℝ, φ_L2 (t - s_q q v - y) * F_q q v y‖ ^ 2) volume :=
      (hsum_int.const_mul (A_X.card : ℝ)).mono' hcont_t.aestronglyMeasurable
        (Eventually.of_forall fun t => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt t)
    refine ⟨hfib_int, ?_⟩
    calc ∫ t : ℝ, ‖(w_cap v : ℂ) * ∑ q ∈ A_X, ∫ y : ℝ, φ_L2 (t - s_q q v - y) * F_q q v y‖ ^ 2 ≤
          ∫ t : ℝ, (A_X.card : ℝ) * ∑ q ∈ A_X, ‖∫ y : ℝ, φ_L2 (t - s_q q v - y) * F_q q v y‖ ^ 2 :=
        integral_mono hfib_int (hsum_int.const_mul _) hpt
      _ = (A_X.card : ℝ) * ∑ q ∈ A_X, ∫ t : ℝ, ‖∫ y : ℝ, φ_L2 (t - s_q q v - y) * F_q q v y‖ ^ 2 := by
        rw [integral_const_mul, hsum_eq]
      _ ≤ (A_X.card : ℝ) * ∑ q ∈ A_X, (Iφ ^ 2 * (B_tail * ((S_q q).card : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun q hq => (hq_shift q hq).2) (Nat.cast_nonneg _)
      _ = (A_X.card : ℝ) * (Iφ ^ 2 * B_tail) * ∑ q ∈ A_X, ((S_q q).card : ℝ) ^ 2 := by
        simp_rw [← mul_assoc]; rw [← Finset.mul_sum]; ring
      _ ≤ (S_X.card : ℝ) * (Iφ ^ 2 * B_tail) * (S_X.card : ℝ) ^ 2 := by
        refine mul_le_mul (mul_le_mul_of_nonneg_right (by exact_mod_cast hA_card) (by positivity))
          hsum_sq_card (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
      _ = Iφ ^ 2 * B_tail * (S_X.card : ℝ) ^ 3 := by ring
  have hprod_int : Integrable (fun p : (ℝ × ℝ) × ℝ =>
        ‖(w_cap p.1 : ℂ) * ∑ q ∈ A_X, ∫ y : ℝ, φ_L2 (p.2 - s_q q p.1 - y) * F_q q p.1 y‖ ^ 2)
      ((volume.restrict D6).prod volume) := by
    rw [integrable_prod_iff hmeas_tot]
    refine ⟨(ae_restrict_iff' hD6_meas).mpr (Eventually.of_forall fun v hv => (hfiber v hv).1), ?_⟩
    have hconst_int : Integrable (fun _ : ℝ × ℝ => Iφ ^ 2 * B_tail * (S_X.card : ℝ) ^ 3) (volume.restrict D6) :=
      integrableOn_const hD6_fin
    refine hconst_int.mono' ?_ ((ae_restrict_iff' hD6_meas).mpr (Eventually.of_forall fun v hv => ?_))
    · exact hmeas_tot.norm.integral_prod_right'
    · rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      have hnn : (fun t : ℝ => ‖‖(w_cap v : ℂ) * ∑ q ∈ A_X, ∫ y : ℝ, φ_L2 (t - s_q q v - y) * F_q q v y‖ ^ 2‖) =
          fun t => ‖(w_cap v : ℂ) * ∑ q ∈ A_X, ∫ y : ℝ, φ_L2 (t - s_q q v - y) * F_q q v y‖ ^ 2 :=
        funext fun t => Real.norm_of_nonneg (sq_nonneg _)
      rw [hnn]; exact (hfiber v hv).2
  refine ⟨hprod_int, ?_⟩
  rw [integral_prod _ hprod_int]
  calc ∫ v in D6, ∫ t : ℝ, ‖(w_cap v : ℂ) * ∑ q ∈ A_X, ∫ y : ℝ, φ_L2 (t - s_q q v - y) * F_q q v y‖ ^ 2 ≤
        ∫ _v in D6, (Iφ ^ 2 * B_tail * (S_X.card : ℝ) ^ 3) :=
      setIntegral_mono_on hprod_int.integral_prod_left (integrableOn_const hD6_fin) hD6_meas fun v hv => (hfiber v hv).2
    _ = (volume : Measure (ℝ × ℝ)).real D6 * (Iφ ^ 2 * B_tail * (S_X.card : ℝ) ^ 3) := by
      rw [setIntegral_const, smul_eq_mul]
    _ ≤ 36 * (Iφ ^ 2 * B_tail * (S_X.card : ℝ) ^ 3) :=
      mul_le_mul_of_nonneg_right volume_real_D6_le (by positivity)
    _ = 36 * Iφ ^ 2 * B_tail * (S_X.card : ℝ) ^ 3 := by ring

/-- Pointwise `C^6` slice bounds for a single non-heavy packet
`g(v, y) = (ψ_θ (capOmega v) : ℂ) * v_coef (n + y) * (ζ y : ℂ) * h_{q,m,σ}(v, n + y)`
in BOTH `v₁` and `v₂` (using `(e₁, e₂)` symmetry for `v₂`!). -/
private lemma glue3_nonheavy_packet_bounds
    {D_prev Z_prev D_next : ℝ} (hD_prev : 1 ≤ D_prev) (hDZ : D_prev ≤ Z_prev)
    (hD_next : 10 ≤ D_next) (hZD : Z_prev ≤ D_next)
    {θ e₁ e₂ : Space 3} (hθ : ‖θ‖ = 1) (he1 : ‖e₁‖ = 1) (he2 : ‖e₂‖ = 1)
    (hθ1 : inner ℝ θ e₁ = 0) (hθ2 : inner ℝ θ e₂ = 0) (h12 : inner ℝ e₁ e₂ = 0)
    (hframe : ∀ y : Space 3, y = inner ℝ y θ • θ + inner ℝ y e₁ • e₁ + inner ℝ y e₂ • e₂)
    (φ_prev : SchwartzMap ℝ ℂ) (C_deriv : ℕ → ℝ)
    (ψ_θ : Space 3 → ℝ) {C_ψ : ℝ} (hC_ψ : 1 ≤ C_ψ)
    (hψ_cd : ContDiff ℝ (∞ : WithTop ℕ∞) ψ_θ)
    (hψ_van : ∀ v : ℝ × ℝ, 4 < v.1 ^ 2 + v.2 ^ 2 → ψ_θ (capOmega_g3 D_next θ e₁ e₂ v) = 0)
    (hψ_v1 : ∀ c s : ℝ, s ^ 2 + c ^ 2 < 6 →
      ContDiffAt ℝ (∞ : WithTop ℕ∞) (fun t => (ψ_θ (capOmega_g3 D_next θ e₁ e₂ (t, c)) : ℂ)) s ∧
      ∀ k ≤ 6, ‖iteratedDeriv k (fun t => (ψ_θ (capOmega_g3 D_next θ e₁ e₂ (t, c)) : ℂ)) s‖ ≤ C_ψ)
    (hψ_v2 : ∀ c s : ℝ, c ^ 2 + s ^ 2 < 6 →
      ContDiffAt ℝ (∞ : WithTop ℕ∞) (fun t => (ψ_θ (capOmega_g3 D_next θ e₁ e₂ (c, t)) : ℂ)) s ∧
      ∀ k ≤ 6, ‖iteratedDeriv k (fun t => (ψ_θ (capOmega_g3 D_next θ e₁ e₂ (c, t)) : ℂ)) s‖ ≤ C_ψ)
    (hmul_le6 : ∀ {f g : ℝ → ℂ} {s Mf Mg : ℝ}, 0 ≤ Mf → 0 ≤ Mg →
      ContDiffAt ℝ (6 : WithTop ℕ∞) f s → ContDiffAt ℝ (6 : WithTop ℕ∞) g s →
      (∀ k ≤ 6, ‖iteratedDeriv k f s‖ ≤ Mf) → (∀ k ≤ 6, ‖iteratedDeriv k g s‖ ≤ Mg) →
      ∀ k ≤ 6, ‖iteratedDeriv k (fun t => f t * g t) s‖ ≤ 64 * Mf * Mg)
    (hcont_d : ∀ {U : Set ℝ}, IsOpen U → ∀ {F : ℝ × ℝ → ℂ},
      ContDiffOn ℝ (∞ : WithTop ℕ∞) F (U ×ˢ Set.univ) → ∀ k : ℕ,
      ContinuousOn (fun p : ℝ × ℝ => iteratedDeriv k (fun s => F (s, p.2)) p.1) (U ×ˢ Set.univ))
    {C_pt C_c0 : ℝ} (hC_pt : 1 ≤ C_pt) (hC_c0 : 1 ≤ C_c0)
    (S_q : Finset (Param 3)) (P_q : Param 3) (a : Param 3 → ℂ) (b_prev : Param 3 → Space 3 → ℂ)
    (ha : ∀ P ∈ S_q, ‖a P‖ ≤ 1)
    (hb_cd : ∀ P ∈ S_q, ContDiff ℝ (∞ : WithTop ℕ∞) (b_prev P))
    (hpt_v1 : ∀ P ∈ S_q, ∀ (c s : ℝ), s ^ 2 + c ^ 2 < 6 → ∀ (x : ℝ) (m : ℕ), m < 5 → ∀ (σ : Fin m → Fin 4),
      ContDiffAt ℝ (∞ : WithTop ℕ∞)
        (fun t => b_prev P (capOmega_g3 D_next θ e₁ e₂ (t, c)) *
          ((∏ r : Fin m, deltaCoord_g3 D_next θ e₁ e₂ P P_q (t, c) (σ r) : ℝ) : ℂ) *
          φ_prev (x - piProj (capOmega_g3 D_next θ e₁ e₂ (t, c)) (P - P_q))) s ∧
      ∀ k ≤ 6, 1 ≤ k ∨ 1 ≤ m →
        ‖iteratedDeriv k
          (fun t => b_prev P (capOmega_g3 D_next θ e₁ e₂ (t, c)) *
            ((∏ r : Fin m, deltaCoord_g3 D_next θ e₁ e₂ P P_q (t, c) (σ r) : ℝ) : ℂ) *
            φ_prev (x - piProj (capOmega_g3 D_next θ e₁ e₂ (t, c)) (P - P_q))) s‖ ≤
          C_pt * (Z_prev / D_next) * (1 + |x - piProj θ (P - P_q)|) ^ (-(12 : ℝ)))
    (hpt_v2 : ∀ P ∈ S_q, ∀ (c s : ℝ), c ^ 2 + s ^ 2 < 6 → ∀ (x : ℝ) (m : ℕ), m < 5 → ∀ (σ : Fin m → Fin 4),
      ContDiffAt ℝ (∞ : WithTop ℕ∞)
        (fun t => b_prev P (capOmega_g3 D_next θ e₁ e₂ (c, t)) *
          ((∏ r : Fin m, deltaCoord_g3 D_next θ e₁ e₂ P P_q (c, t) (σ r) : ℝ) : ℂ) *
          φ_prev (x - piProj (capOmega_g3 D_next θ e₁ e₂ (c, t)) (P - P_q))) s ∧
      ∀ k ≤ 6, 1 ≤ k ∨ 1 ≤ m →
        ‖iteratedDeriv k
          (fun t => b_prev P (capOmega_g3 D_next θ e₁ e₂ (c, t)) *
            ((∏ r : Fin m, deltaCoord_g3 D_next θ e₁ e₂ P P_q (c, t) (σ r) : ℝ) : ℂ) *
            φ_prev (x - piProj (capOmega_g3 D_next θ e₁ e₂ (c, t)) (P - P_q))) s‖ ≤
          C_pt * (Z_prev / D_next) * (1 + |x - piProj θ (P - P_q)|) ^ (-(12 : ℝ)))
    (ζ : ℝ → ℝ) (hζ_cd : ContDiff ℝ (∞ : WithTop ℕ∞) ζ)
    (hζ_bd : ∀ y, 0 ≤ ζ y ∧ ζ y ≤ 1) (hζ_supp : ∀ y, ζ y ≠ 0 → |y| < 5 / 4)
    (v_coef : ℝ → ℂ) {C_v : ℝ} (hC_v : 1 ≤ C_v)
    (hv_cd : ContDiff ℝ (∞ : WithTop ℕ∞) v_coef) (hv_bd : ∀ y, ‖v_coef y‖ ≤ C_v)
    (n : ℤ) (m : ℕ) (hm : m < 5) (σ : Fin m → Fin 4)
    {α_qn : ℝ} (hα_nn : 0 ≤ α_qn)
    (hα_tail : (Z_prev / D_next) * ∑ P ∈ S_q, (1 + |(n : ℝ) - piProj θ (P - P_q)|) ^ (-(12 : ℝ)) ≤ α_qn)
    (hα_c0 : ∀ v : ℝ × ℝ, v.1 ^ 2 + v.2 ^ 2 ≤ 21 / 5 → ∀ y ∈ Set.Icc (-2 : ℝ) 2,
      ‖∑ P ∈ S_q, a P * b_prev P (capOmega_g3 D_next θ e₁ e₂ v) *
        φ_prev (((n : ℝ) + y) - piProj (capOmega_g3 D_next θ e₁ e₂ v) (P - P_q))‖ ≤ C_c0 * α_qn) :
    let g : (ℝ × ℝ) → ℝ → ℂ := fun v y =>
      (ψ_θ (capOmega_g3 D_next θ e₁ e₂ v) : ℂ) * v_coef ((n : ℝ) + y) * (ζ y : ℂ) *
        ∑ P ∈ S_q, a P * b_prev P (capOmega_g3 D_next θ e₁ e₂ v) *
          ((∏ r : Fin m, deltaCoord_g3 D_next θ e₁ e₂ P P_q v (σ r) : ℝ) : ℂ) *
          φ_prev (((n : ℝ) + y) - piProj (capOmega_g3 D_next θ e₁ e₂ v) (P - P_q))
    let M_g : ℝ := (64 * C_ψ * C_v * max C_c0 (3 ^ (12 : ℕ) * C_pt)) * α_qn
    Continuous (fun p : (ℝ × ℝ) × ℝ => g p.1 p.2) ∧
    (∀ v y, (21 / 5 < v.1 ^ 2 + v.2 ^ 2 ∨ 2 < |y|) → g v y = 0) ∧
    (∀ v₂ : ℝ, v₂ ^ 2 < 6 →
      (∀ s, s ^ 2 + v₂ ^ 2 < 6 → ∀ y ∈ Set.Icc (-2 : ℝ) 2, ContDiffAt ℝ (6 : WithTop ℕ∞) (fun t => g (t, v₂) y) s) ∧
      (∀ k ≤ 6, ContinuousOn (fun p : ℝ × ℝ => iteratedDeriv k (fun t => g (t, v₂) p.2) p.1)
        ({s | s ^ 2 + v₂ ^ 2 < 6} ×ˢ Set.Icc (-2 : ℝ) 2)) ∧
      (∀ k ≤ 6, ∀ s, s ^ 2 + v₂ ^ 2 < 6 → ∀ y ∈ Set.Icc (-2 : ℝ) 2, ‖iteratedDeriv k (fun t => g (t, v₂) y) s‖ ≤ M_g)) ∧
    (∀ v₁ : ℝ, v₁ ^ 2 < 6 →
      (∀ s, v₁ ^ 2 + s ^ 2 < 6 → ∀ y ∈ Set.Icc (-2 : ℝ) 2, ContDiffAt ℝ (6 : WithTop ℕ∞) (fun t => g (v₁, t) y) s) ∧
      (∀ k ≤ 6, ContinuousOn (fun p : ℝ × ℝ => iteratedDeriv k (fun t => g (v₁, t) p.2) p.1)
        ({s | v₁ ^ 2 + s ^ 2 < 6} ×ˢ Set.Icc (-2 : ℝ) 2)) ∧
      (∀ k ≤ 6, ∀ s, v₁ ^ 2 + s ^ 2 < 6 → ∀ y ∈ Set.Icc (-2 : ℝ) 2, ‖iteratedDeriv k (fun t => g (v₁, t) y) s‖ ≤ M_g)) := by
  intro g M_g
  have hcap_cont : Continuous (capOmega_g3 D_next θ e₁ e₂) := by
    unfold capOmega_g3
    exact (((Real.continuous_sqrt.comp (continuous_const.sub
      (((continuous_fst.pow 2).add (continuous_snd.pow 2)).div_const _))).smul continuous_const).add
      ((continuous_fst.div_const _).smul continuous_const)).add
      ((continuous_snd.div_const _).smul continuous_const)
  have hkap_cont : Continuous (kappaD_g3 D_next) := by
    unfold kappaD_g3
    refine ((continuous_fst.pow 2).add (continuous_snd.pow 2)).div
      (continuous_const.add (Real.continuous_sqrt.comp (continuous_const.sub
        (((continuous_fst.pow 2).add (continuous_snd.pow 2)).div_const _)))) fun v => by
      linarith [Real.sqrt_nonneg (1 - (v.1 ^ 2 + v.2 ^ 2) / D_next ^ 2)]
  have hdelta_cont : ∀ P : Param 3, ∀ i : Fin 4, Continuous (fun v : ℝ × ℝ => deltaCoord_g3 D_next θ e₁ e₂ P P_q v i) := by
    intro P i; fin_cases i
    · exact continuous_const
    · exact continuous_const
    · exact continuous_const
    · dsimp only [deltaCoord_g3]
      exact (((continuous_fst.neg.mul continuous_const).sub (continuous_snd.mul continuous_const)).add
        (continuous_const.mul hkap_cont))
  have hprod_cont : ∀ P : Param 3, Continuous (fun v : ℝ × ℝ =>
      ((∏ r : Fin m, deltaCoord_g3 D_next θ e₁ e₂ P P_q v (σ r) : ℝ) : ℂ)) := by
    intro P
    refine Complex.continuous_ofReal.comp ?_
    have hcp : ∀ (s : Finset (Fin m)), Continuous (fun v : ℝ × ℝ => ∏ r ∈ s, deltaCoord_g3 D_next θ e₁ e₂ P P_q v (σ r)) := by
      intro s; induction s using Finset.induction_on with
      | empty => simpa using continuous_const
      | insert r s hr ih =>
        simp_rw [Finset.prod_insert hr]
        exact (hdelta_cont P (σ r)).mul ih
    exact hcp Finset.univ
  have hM_g_nn : 0 ≤ M_g := by
    dsimp only [M_g]
    have : 0 ≤ max C_c0 (3 ^ (12 : ℕ) * C_pt) := le_trans (by linarith) (le_max_left _ _)
    positivity
  -- Helper: smooth `(t, y) ↦ g (t, v₂) y` on `{s | s^2 + v₂^2 < 6} × ℝ` (and symmetrically for `v₁`)
  have hsqrt_cd_on : ∀ (U : Set ℝ) (f2 : ℝ → ℝ), IsOpen U → (∀ s ∈ U, f2 s < 6) →
      ContDiffOn ℝ (∞ : WithTop ℕ∞) (fun p : ℝ × ℝ => Real.sqrt (1 - f2 p.1 / D_next ^ 2)) (U ×ˢ Set.univ) →
      True := fun _ _ _ _ _ => trivial
  -- Joint continuity of `g`
  have hg_cont : Continuous (fun p : (ℝ × ℝ) × ℝ => g p.1 p.2) := by
    dsimp only [g]
    refine (((Complex.continuous_ofReal.comp (hψ_cd.continuous.comp (hcap_cont.comp continuous_fst))).mul
      (hv_cd.continuous.comp (continuous_const.add continuous_snd))).mul
      (Complex.continuous_ofReal.comp (hζ_cd.continuous.comp continuous_snd))).mul ?_
    refine continuous_finset_sum_g3 S_q _ fun P hP => ?_
    refine ((continuous_const.mul ((hb_cd P hP).continuous.comp (hcap_cont.comp continuous_fst))).mul
      ((hprod_cont P).comp continuous_fst)).mul ?_
    exact φ_prev.continuous.comp ((continuous_const.add continuous_snd).sub
      (continuous_const.add ((innerSL ℝ (P - P_q).1).continuous.comp (hcap_cont.comp continuous_fst))))
  -- Compact support of `g`
  have hg_supp : ∀ v y, (21 / 5 < v.1 ^ 2 + v.2 ^ 2 ∨ 2 < |y|) → g v y = 0 := by
    intro v y h
    dsimp only [g]
    rcases h with hv | hy
    · rw [hψ_van v (by linarith)]; simp
    · have hζ0 : ζ y = 0 := by
        by_contra hne; have := hζ_supp y hne; linarith
      rw [hζ0]; simp
  -- Shift Peetre factor for `y ∈ [-2, 2]`: `(1 + |n + y - s|)^{-12} ≤ 3^{12} * (1 + |n - s|)^{-12}`
  have hpeet_y : ∀ y ∈ Set.Icc (-2 : ℝ) 2, ∀ s : ℝ,
      (1 + |((n : ℝ) + y) - s|) ^ (-(12 : ℝ)) ≤ (3 ^ (12 : ℕ) : ℝ) * (1 + |(n : ℝ) - s|) ^ (-(12 : ℝ)) := by
    intro y hy s
    have hy2 : |y| ≤ 2 := abs_le.mpr hy
    have htri : 1 + |(n : ℝ) - s| ≤ 3 * (1 + |((n : ℝ) + y) - s|) := by
      have : |(n : ℝ) - s| ≤ |((n : ℝ) + y) - s| + |y| := by
        have heq : (n : ℝ) - s = (((n : ℝ) + y) - s) - y := by ring
        rw [heq]; exact abs_sub _ _
      linarith [abs_nonneg (((n : ℝ) + y) - s)]
    have hrp := Real.rpow_le_rpow_of_nonpos (by linarith [abs_nonneg ((n : ℝ) - s)]) htri (by norm_num : (-(12 : ℝ)) ≤ 0)
    rw [Real.mul_rpow (by norm_num) (by linarith [abs_nonneg (((n : ℝ) + y) - s)])] at hrp
    have h3inv : (3 : ℝ) ^ (-(12 : ℝ)) * (3 ^ (12 : ℕ) : ℝ) = 1 := by
      rw [Real.rpow_neg (by norm_num), show (12 : ℝ) = ((12 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, inv_mul_cancel₀ (by norm_num)]
    have hmul := mul_le_mul_of_nonneg_right hrp (by positivity : (0 : ℝ) ≤ 3 ^ (12 : ℕ))
    have heq1 : (1 + |((n : ℝ) + y) - s|) ^ (-(12 : ℝ)) =
        ((3 : ℝ) ^ (-(12 : ℝ)) * (1 + |((n : ℝ) + y) - s|) ^ (-(12 : ℝ))) * (3 ^ (12 : ℕ) : ℝ) := by
      rw [← mul_comm (3 ^ (12 : ℕ) : ℝ), ← mul_assoc, mul_comm (3 ^ (12 : ℕ) : ℝ), h3inv, one_mul]
    calc (1 + |((n : ℝ) + y) - s|) ^ (-(12 : ℝ)) =
          ((3 : ℝ) ^ (-(12 : ℝ)) * (1 + |((n : ℝ) + y) - s|) ^ (-(12 : ℝ))) * (3 ^ (12 : ℕ) : ℝ) := heq1
      _ ≤ (1 + |(n : ℝ) - s|) ^ (-(12 : ℝ)) * (3 ^ (12 : ℕ) : ℝ) := hmul
      _ = _ := mul_comm _ _
  -- Helper: `iteratedDeriv` of finite sum of smooth functions
  have hsum_iter : ∀ (S : Finset (Param 3)) (F : Param 3 → ℝ → ℂ) (s : ℝ) (k : ℕ),
      (∀ P ∈ S, ContDiffAt ℝ (∞ : WithTop ℕ∞) (F P) s) →
      ContDiffAt ℝ (∞ : WithTop ℕ∞) (fun t => ∑ P ∈ S, F P t) s ∧
      iteratedDeriv k (fun t => ∑ P ∈ S, F P t) s = ∑ P ∈ S, iteratedDeriv k (F P) s := by
    intro S F s k hF
    induction S using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact ⟨contDiffAt_const, by simp [iteratedDeriv_const_zero]⟩
    | insert P S hP ih =>
      simp_rw [Finset.sum_insert hP]
      obtain ⟨hS_cd, hS_eq⟩ := ih fun Q hQ => hF Q (Finset.mem_insert_of_mem hQ)
      have hP_cd := hF P (Finset.mem_insert_self _ _)
      refine ⟨hP_cd.add hS_cd, ?_⟩
      change iteratedDeriv k (F P + fun t => ∑ Q ∈ S, F Q t) s = _
      rw [iteratedDeriv_add (hP_cd.of_le (by simp)) (hS_cd.of_le (by simp)), hS_eq]
  -- Helper: joint `ContDiffOn` of `capOmega (t, c)` and `capOmega (c, t)` on `{s | s^2 + c^2 < 6} × ℝ`
  have hcap_cd_on : ∀ (c : ℝ) (swap : Bool),
      let U : Set ℝ := {s : ℝ | s ^ 2 + c ^ 2 < 6}
      ContDiffOn ℝ (∞ : WithTop ℕ∞)
        (fun p : ℝ × ℝ => capOmega_g3 D_next θ e₁ e₂ (if swap then (c, p.1) else (p.1, c))) (U ×ˢ Set.univ) ∧
      ContDiffOn ℝ (∞ : WithTop ℕ∞)
        (fun p : ℝ × ℝ => kappaD_g3 D_next (if swap then (c, p.1) else (p.1, c))) (U ×ˢ Set.univ) := by
    intro c swap U
    have hpos : ∀ p ∈ U ×ˢ (Set.univ : Set ℝ), 0 < 1 - (p.1 ^ 2 + c ^ 2) / D_next ^ 2 := by
      intro p hp
      have hlt : p.1 ^ 2 + c ^ 2 < 6 := hp.1
      have hD2 : (100 : ℝ) ≤ D_next ^ 2 := by nlinarith
      have : (p.1 ^ 2 + c ^ 2) / D_next ^ 2 < 6 / 100 := by
        rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith
      linarith
    have hrad_cd : ContDiffOn ℝ (∞ : WithTop ℕ∞)
        (fun p : ℝ × ℝ => Real.sqrt (1 - (p.1 ^ 2 + c ^ 2) / D_next ^ 2)) (U ×ˢ Set.univ) := by
      intro p hp
      have harg : ContDiffAt ℝ (∞ : WithTop ℕ∞) (fun q : ℝ × ℝ => 1 - (q.1 ^ 2 + c ^ 2) / D_next ^ 2) p :=
        contDiffAt_const.sub (((contDiffAt_fst.pow 2).add contDiffAt_const).div_const _)
      have hrp : ContDiffAt ℝ (∞ : WithTop ℕ∞) (fun q : ℝ × ℝ => (1 - (q.1 ^ 2 + c ^ 2) / D_next ^ 2) ^ (1 / 2 : ℝ)) p :=
        harg.rpow_const_of_ne (hpos p hp).ne'
      have heq : (fun q : ℝ × ℝ => Real.sqrt (1 - (q.1 ^ 2 + c ^ 2) / D_next ^ 2)) =
          fun q => (1 - (q.1 ^ 2 + c ^ 2) / D_next ^ 2) ^ (1 / 2 : ℝ) := funext fun _ => Real.sqrt_eq_rpow _
      rw [heq]; exact hrp.contDiffWithinAt
    have hsq_eq : ∀ p : ℝ × ℝ,
        ((if swap then (c, p.1) else (p.1, c)).1 ^ 2 + (if swap then (c, p.1) else (p.1, c)).2 ^ 2) =
        p.1 ^ 2 + c ^ 2 := fun p => by cases swap <;> simp [add_comm]
    constructor
    · cases swap
      · simp only [Bool.false_eq_true, ↓reduceIte, capOmega_g3]
        exact ((hrad_cd.smul contDiffOn_const).add ((contDiffOn_fst.div_const _).smul contDiffOn_const)).add
          contDiffOn_const
      · simp only [↓reduceIte, capOmega_g3]
        have hrad' : ContDiffOn ℝ (∞ : WithTop ℕ∞)
            (fun p : ℝ × ℝ => Real.sqrt (1 - (c ^ 2 + p.1 ^ 2) / D_next ^ 2)) (U ×ˢ Set.univ) :=
          hrad_cd.congr fun p _ => by ring_nf
        exact ((hrad'.smul contDiffOn_const).add contDiffOn_const).add
          ((contDiffOn_fst.div_const _).smul contDiffOn_const)
    · unfold kappaD_g3
      have hnum : ContDiffOn ℝ (∞ : WithTop ℕ∞) (fun p : ℝ × ℝ => p.1 ^ 2 + c ^ 2) (U ×ˢ Set.univ) :=
        (contDiffOn_fst.pow 2).add contDiffOn_const
      have hden : ContDiffOn ℝ (∞ : WithTop ℕ∞)
          (fun p : ℝ × ℝ => 1 + Real.sqrt (1 - (p.1 ^ 2 + c ^ 2) / D_next ^ 2)) (U ×ˢ Set.univ) :=
        contDiffOn_const.add hrad_cd
      have hq := hnum.div hden fun p _ => by
        linarith [Real.sqrt_nonneg (1 - (p.1 ^ 2 + c ^ 2) / D_next ^ 2)]
      exact hq.congr fun p _ => by simp only [Pi.div_apply, hsq_eq p]
  -- Helper: prove all 3 slice properties given `c` and `swap` (covers BOTH `v₁` and `v₂`!)
  have hslice_both : ∀ (c : ℝ) (swap : Bool), c ^ 2 < 6 →
      let U : Set ℝ := {s : ℝ | s ^ 2 + c ^ 2 < 6}
      (∀ s ∈ U, ∀ y ∈ Set.Icc (-2 : ℝ) 2,
        ContDiffAt ℝ (6 : WithTop ℕ∞) (fun t => g (if swap then (c, t) else (t, c)) y) s) ∧
      (∀ k ≤ 6, ContinuousOn (fun p : ℝ × ℝ => iteratedDeriv k (fun t => g (if swap then (c, t) else (t, c)) p.2) p.1)
        (U ×ˢ Set.Icc (-2 : ℝ) 2)) ∧
      (∀ k ≤ 6, ∀ s ∈ U, ∀ y ∈ Set.Icc (-2 : ℝ) 2,
        ‖iteratedDeriv k (fun t => g (if swap then (c, t) else (t, c)) y) s‖ ≤ M_g) := by
    intro c swap hc U
    have hU_open : IsOpen U :=
      isOpen_lt ((continuous_id.pow 2).add continuous_const) continuous_const
    obtain ⟨hcap_on, hkap_on⟩ := hcap_cd_on c swap
    have hF_cd_on : ContDiffOn ℝ (∞ : WithTop ℕ∞)
        (fun p : ℝ × ℝ => g (if swap then (c, p.1) else (p.1, c)) p.2) (U ×ˢ Set.univ) := by
      dsimp only [g]
      have h1 : ContDiffOn ℝ (∞ : WithTop ℕ∞)
          (fun p : ℝ × ℝ => (ψ_θ (capOmega_g3 D_next θ e₁ e₂ (if swap then (c, p.1) else (p.1, c))) : ℂ)) (U ×ˢ Set.univ) :=
        Complex.ofRealCLM.contDiff.comp_contDiffOn (hψ_cd.comp_contDiffOn hcap_on)
      have h2 : ContDiffOn ℝ (∞ : WithTop ℕ∞) (fun p : ℝ × ℝ => v_coef ((n : ℝ) + p.2)) (U ×ˢ Set.univ) :=
        hv_cd.comp_contDiffOn (contDiffOn_const.add contDiffOn_snd)
      have h3 : ContDiffOn ℝ (∞ : WithTop ℕ∞) (fun p : ℝ × ℝ => (ζ p.2 : ℂ)) (U ×ˢ Set.univ) :=
        Complex.ofRealCLM.contDiff.comp_contDiffOn (hζ_cd.comp_contDiffOn contDiffOn_snd)
      have h4 : ContDiffOn ℝ (∞ : WithTop ℕ∞)
          (fun p : ℝ × ℝ => ∑ P ∈ S_q, a P * b_prev P (capOmega_g3 D_next θ e₁ e₂ (if swap then (c, p.1) else (p.1, c))) *
            ((∏ r : Fin m, deltaCoord_g3 D_next θ e₁ e₂ P P_q (if swap then (c, p.1) else (p.1, c)) (σ r) : ℝ) : ℂ) *
            φ_prev (((n : ℝ) + p.2) - piProj (capOmega_g3 D_next θ e₁ e₂ (if swap then (c, p.1) else (p.1, c))) (P - P_q)))
          (U ×ˢ Set.univ) := by
        have hcd_sum : ∀ (S : Finset (Param 3)) (F : Param 3 → ℝ × ℝ → ℂ),
            (∀ P ∈ S, ContDiffOn ℝ (∞ : WithTop ℕ∞) (F P) (U ×ˢ Set.univ)) →
            ContDiffOn ℝ (∞ : WithTop ℕ∞) (fun p => ∑ P ∈ S, F P p) (U ×ˢ Set.univ) := by
          intro S F hF; induction S using Finset.induction_on with
          | empty => simpa using contDiffOn_const
          | insert P S hP ih =>
            simp_rw [Finset.sum_insert hP]
            exact (hF P (Finset.mem_insert_self _ _)).add (ih fun Q hQ => hF Q (Finset.mem_insert_of_mem hQ))
        refine hcd_sum S_q _ fun P hP => ?_
        have hdel : ∀ i : Fin 4, ContDiffOn ℝ (∞ : WithTop ℕ∞)
            (fun p : ℝ × ℝ => deltaCoord_g3 D_next θ e₁ e₂ P P_q (if swap then (c, p.1) else (p.1, c)) i) (U ×ˢ Set.univ) := by
          intro i; fin_cases i
          · exact contDiffOn_const
          · exact contDiffOn_const
          · exact contDiffOn_const
          · dsimp only [deltaCoord_g3]
            cases swap
            · simp only [Bool.false_eq_true, ↓reduceIte]
              exact ((contDiffOn_fst.neg.mul contDiffOn_const).sub contDiffOn_const).add
                (contDiffOn_const.mul (hkap_on.congr fun p _ => by simp))
            · simp only [↓reduceIte]
              exact (contDiffOn_const.sub (contDiffOn_fst.mul contDiffOn_const)).add
                (contDiffOn_const.mul (hkap_on.congr fun p _ => by simp))
        have hpr : ContDiffOn ℝ (∞ : WithTop ℕ∞)
            (fun p : ℝ × ℝ => ((∏ r : Fin m, deltaCoord_g3 D_next θ e₁ e₂ P P_q (if swap then (c, p.1) else (p.1, c)) (σ r) : ℝ) : ℂ))
            (U ×ˢ Set.univ) := by
          refine Complex.ofRealCLM.contDiff.comp_contDiffOn ?_
          have hcp : ∀ s : Finset (Fin m), ContDiffOn ℝ (∞ : WithTop ℕ∞)
              (fun p : ℝ × ℝ => ∏ r ∈ s, deltaCoord_g3 D_next θ e₁ e₂ P P_q (if swap then (c, p.1) else (p.1, c)) (σ r))
              (U ×ˢ Set.univ) := by
            intro s; induction s using Finset.induction_on with
            | empty => simpa using contDiffOn_const
            | insert r s hr ih => simp_rw [Finset.prod_insert hr]; exact (hdel (σ r)).mul ih
          exact hcp Finset.univ
        have hpi : ContDiffOn ℝ (∞ : WithTop ℕ∞)
            (fun p : ℝ × ℝ => ((n : ℝ) + p.2) - piProj (capOmega_g3 D_next θ e₁ e₂ (if swap then (c, p.1) else (p.1, c))) (P - P_q))
            (U ×ˢ Set.univ) :=
          (contDiffOn_const.add contDiffOn_snd).sub
            (contDiffOn_const.add ((innerSL ℝ (P - P_q).1).contDiff.comp_contDiffOn hcap_on))
        exact ((contDiffOn_const.mul ((hb_cd P hP).comp_contDiffOn hcap_on)).mul hpr).mul
          (φ_prev.smooth'.comp_contDiffOn hpi)
      exact ((h1.mul h2).mul h3).mul h4
    refine ⟨?_, ?_, ?_⟩
    · intro s hs y _
      have hopen : IsOpen (U ×ˢ (Set.univ : Set ℝ)) := hU_open.prod isOpen_univ
      have hcd_p : ContDiffAt ℝ (∞ : WithTop ℕ∞) (fun p : ℝ × ℝ => g (if swap then (c, p.1) else (p.1, c)) p.2) (s, y) :=
        hF_cd_on.contDiffAt (hopen.mem_nhds ⟨hs, trivial⟩)
      have hline : ContDiffAt ℝ (∞ : WithTop ℕ∞) (fun t : ℝ => (t, y)) s :=
        contDiffAt_id.prodMk contDiffAt_const
      exact (hcd_p.comp s hline).of_le (show ((6 : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) from WithTop.coe_le_coe.mpr le_top)
    · intro k _
      exact (hcont_d hU_open hF_cd_on k).mono (Set.prod_mono Subset.rfl (Set.subset_univ _))
    · intro k hk s hs y hy
      -- Case split: if `4 < s^2 + c^2`, then `ψ_θ ∘ capOmega = 0` on a neighborhood of `s`, so `iteratedDeriv k = 0`!
      by_cases hfar : 4 < s ^ 2 + c ^ 2
      · have hopen_far : IsOpen {t : ℝ | 4 < t ^ 2 + c ^ 2} :=
          isOpen_lt continuous_const ((continuous_id.pow 2).add continuous_const)
        have hev : (fun t : ℝ => g (if swap then (c, t) else (t, c)) y) =ᶠ[nhds s] 0 := by
          filter_upwards [hopen_far.mem_nhds hfar] with t ht
          dsimp only [g]
          have hv4 : 4 < (if swap then (c, t) else (t, c)).1 ^ 2 + (if swap then (c, t) else (t, c)).2 ^ 2 := by
            cases swap <;> simp at ht ⊢ <;> linarith
          rw [hψ_van _ hv4]; simp
        rw [hev.iteratedDeriv_eq k, iteratedDeriv_const_zero, norm_zero]
        exact hM_g_nn
      · push Not at hfar
        have hs_le21 : (if swap then (c, s) else (s, c)).1 ^ 2 + (if swap then (c, s) else (s, c)).2 ^ 2 ≤ 21 / 5 := by
          cases swap <;> simp <;> linarith
        -- Pull out constant `(v_coef (n + y) * ζ y)` and apply `hmul_le6` to `ψ_θ ∘ capOmega` and `h_{q,m,σ}`!
        let f1 : ℝ → ℂ := fun t => (ψ_θ (capOmega_g3 D_next θ e₁ e₂ (if swap then (c, t) else (t, c))) : ℂ)
        let f2 : ℝ → ℂ := fun t => ∑ P ∈ S_q, a P * (b_prev P (capOmega_g3 D_next θ e₁ e₂ (if swap then (c, t) else (t, c))) *
          ((∏ r : Fin m, deltaCoord_g3 D_next θ e₁ e₂ P P_q (if swap then (c, t) else (t, c)) (σ r) : ℝ) : ℂ) *
          φ_prev (((n : ℝ) + y) - piProj (capOmega_g3 D_next θ e₁ e₂ (if swap then (c, t) else (t, c))) (P - P_q)))
        have hg_eq : (fun t : ℝ => g (if swap then (c, t) else (t, c)) y) =
            fun t => (v_coef ((n : ℝ) + y) * (ζ y : ℂ)) * (f1 t * f2 t) := by
          funext t; dsimp only [g, f1, f2]
          have hsum_rew : (∑ P ∈ S_q, a P * b_prev P (capOmega_g3 D_next θ e₁ e₂ (if swap then (c, t) else (t, c))) *
              ((∏ r : Fin m, deltaCoord_g3 D_next θ e₁ e₂ P P_q (if swap then (c, t) else (t, c)) (σ r) : ℝ) : ℂ) *
              φ_prev (((n : ℝ) + y) - piProj (capOmega_g3 D_next θ e₁ e₂ (if swap then (c, t) else (t, c))) (P - P_q))) =
              ∑ P ∈ S_q, a P * (b_prev P (capOmega_g3 D_next θ e₁ e₂ (if swap then (c, t) else (t, c))) *
                ((∏ r : Fin m, deltaCoord_g3 D_next θ e₁ e₂ P P_q (if swap then (c, t) else (t, c)) (σ r) : ℝ) : ℂ) *
                φ_prev (((n : ℝ) + y) - piProj (capOmega_g3 D_next θ e₁ e₂ (if swap then (c, t) else (t, c))) (P - P_q))) :=
            Finset.sum_congr rfl fun P _ => by ring
          rw [hsum_rew]; ring
        rw [hg_eq, iteratedDeriv_const_mul_field, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hζ_bd y).1]
        have hf1_info : ContDiffAt ℝ (6 : WithTop ℕ∞) f1 s ∧ ∀ j ≤ 6, ‖iteratedDeriv j f1 s‖ ≤ C_ψ := by
          cases swap
          · have := hψ_v1 c s hs
            exact ⟨this.1.of_le (by simp), this.2⟩
          · have hs' : c ^ 2 + s ^ 2 < 6 := by linarith [show s ^ 2 + c ^ 2 < 6 from hs]
            have := hψ_v2 c s hs'
            exact ⟨this.1.of_le (by simp), this.2⟩
        have hP_info : ∀ P ∈ S_q,
            ContDiffAt ℝ (∞ : WithTop ℕ∞)
              (fun t => a P * (b_prev P (capOmega_g3 D_next θ e₁ e₂ (if swap then (c, t) else (t, c))) *
                ((∏ r : Fin m, deltaCoord_g3 D_next θ e₁ e₂ P P_q (if swap then (c, t) else (t, c)) (σ r) : ℝ) : ℂ) *
                φ_prev (((n : ℝ) + y) - piProj (capOmega_g3 D_next θ e₁ e₂ (if swap then (c, t) else (t, c))) (P - P_q)))) s ∧
            ∀ j ≤ 6, 1 ≤ j ∨ 1 ≤ m →
              ‖iteratedDeriv j
                (fun t => a P * (b_prev P (capOmega_g3 D_next θ e₁ e₂ (if swap then (c, t) else (t, c))) *
                  ((∏ r : Fin m, deltaCoord_g3 D_next θ e₁ e₂ P P_q (if swap then (c, t) else (t, c)) (σ r) : ℝ) : ℂ) *
                  φ_prev (((n : ℝ) + y) - piProj (capOmega_g3 D_next θ e₁ e₂ (if swap then (c, t) else (t, c))) (P - P_q)))) s‖ ≤
                C_pt * (Z_prev / D_next) * (1 + |((n : ℝ) + y) - piProj θ (P - P_q)|) ^ (-(12 : ℝ)) := by
          intro P hP
          have hbase : ContDiffAt ℝ (∞ : WithTop ℕ∞)
              (fun t => b_prev P (capOmega_g3 D_next θ e₁ e₂ (if swap then (c, t) else (t, c))) *
                ((∏ r : Fin m, deltaCoord_g3 D_next θ e₁ e₂ P P_q (if swap then (c, t) else (t, c)) (σ r) : ℝ) : ℂ) *
                φ_prev (((n : ℝ) + y) - piProj (capOmega_g3 D_next θ e₁ e₂ (if swap then (c, t) else (t, c))) (P - P_q))) s ∧
              ∀ j ≤ 6, 1 ≤ j ∨ 1 ≤ m →
                ‖iteratedDeriv j
                  (fun t => b_prev P (capOmega_g3 D_next θ e₁ e₂ (if swap then (c, t) else (t, c))) *
                    ((∏ r : Fin m, deltaCoord_g3 D_next θ e₁ e₂ P P_q (if swap then (c, t) else (t, c)) (σ r) : ℝ) : ℂ) *
                    φ_prev (((n : ℝ) + y) - piProj (capOmega_g3 D_next θ e₁ e₂ (if swap then (c, t) else (t, c))) (P - P_q))) s‖ ≤
                  C_pt * (Z_prev / D_next) * (1 + |((n : ℝ) + y) - piProj θ (P - P_q)|) ^ (-(12 : ℝ)) := by
            cases swap
            · simpa only [Bool.false_eq_true, ↓reduceIte] using hpt_v1 P hP c s hs ((n : ℝ) + y) m hm σ
            · simpa only [↓reduceIte] using hpt_v2 P hP c s (by linarith [show s ^ 2 + c ^ 2 < 6 from hs]) ((n : ℝ) + y) m hm σ
          refine ⟨contDiffAt_const.mul hbase.1, fun j hj hjm => ?_⟩
          rw [iteratedDeriv_const_mul_field, norm_mul]
          calc ‖a P‖ * ‖iteratedDeriv j _ s‖ ≤ 1 * (C_pt * (Z_prev / D_next) * (1 + |((n : ℝ) + y) - piProj θ (P - P_q)|) ^ (-(12 : ℝ))) :=
                mul_le_mul (ha P hP) (hbase.2 j hj hjm) (norm_nonneg _) zero_le_one
            _ = _ := one_mul _
        have hf2_cd : ContDiffAt ℝ (6 : WithTop ℕ∞) f2 s :=
          ((hsum_iter S_q _ s 0 (fun P hP => (hP_info P hP).1)).1).of_le (by simp)
        let M2 : ℝ := max C_c0 (3 ^ (12 : ℕ) * C_pt) * α_qn
        have hM2_nn : 0 ≤ M2 := mul_nonneg (le_trans (by linarith) (le_max_left _ _)) hα_nn
        have hf2_bd : ∀ j ≤ 6, ‖iteratedDeriv j f2 s‖ ≤ M2 := by
          intro j hj
          by_cases hjm : 1 ≤ j ∨ 1 ≤ m
          · rw [(hsum_iter S_q _ s j (fun P hP => (hP_info P hP).1)).2]
            refine (norm_sum_le _ _).trans ?_
            calc ∑ P ∈ S_q, ‖iteratedDeriv j _ s‖ ≤
                  ∑ P ∈ S_q, C_pt * (Z_prev / D_next) * (1 + |((n : ℝ) + y) - piProj θ (P - P_q)|) ^ (-(12 : ℝ)) :=
                Finset.sum_le_sum fun P hP => (hP_info P hP).2 j hj hjm
              _ ≤ ∑ P ∈ S_q, C_pt * (Z_prev / D_next) * ((3 ^ (12 : ℕ) : ℝ) * (1 + |(n : ℝ) - piProj θ (P - P_q)|) ^ (-(12 : ℝ))) :=
                Finset.sum_le_sum fun P _ => mul_le_mul_of_nonneg_left (hpeet_y y hy _) (mul_nonneg (by linarith) (div_nonneg (by linarith) (by linarith)))
              _ = (3 ^ (12 : ℕ) * C_pt) * ((Z_prev / D_next) * ∑ P ∈ S_q, (1 + |(n : ℝ) - piProj θ (P - P_q)|) ^ (-(12 : ℝ))) := by
                rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
              _ ≤ (3 ^ (12 : ℕ) * C_pt) * α_qn := mul_le_mul_of_nonneg_left hα_tail (mul_nonneg (by positivity) (by linarith))
              _ ≤ M2 := mul_le_mul_of_nonneg_right (le_max_right _ _) hα_nn
          · have hj0 : j = 0 := by omega
            have hm0 : m = 0 := by omega
            subst hj0; subst hm0
            rw [iteratedDeriv_zero]
            dsimp only [f2]
            have hrew0 : (∑ P ∈ S_q, a P * (b_prev P (capOmega_g3 D_next θ e₁ e₂ (if swap then (c, s) else (s, c))) *
                ((∏ r : Fin 0, deltaCoord_g3 D_next θ e₁ e₂ P P_q (if swap then (c, s) else (s, c)) (σ r) : ℝ) : ℂ) *
                φ_prev (((n : ℝ) + y) - piProj (capOmega_g3 D_next θ e₁ e₂ (if swap then (c, s) else (s, c))) (P - P_q)))) =
                ∑ P ∈ S_q, a P * b_prev P (capOmega_g3 D_next θ e₁ e₂ (if swap then (c, s) else (s, c))) *
                  φ_prev (((n : ℝ) + y) - piProj (capOmega_g3 D_next θ e₁ e₂ (if swap then (c, s) else (s, c))) (P - P_q)) := by
              refine Finset.sum_congr rfl fun P _ => by simp [mul_assoc]
            rw [hrew0]
            exact (hα_c0 _ hs_le21 y hy).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hα_nn)
        have hmul_bd := hmul_le6 (by linarith : 0 ≤ C_ψ) hM2_nn hf1_info.1 hf2_cd hf1_info.2 hf2_bd k hk
        calc ‖v_coef ((n : ℝ) + y)‖ * ζ y * ‖iteratedDeriv k (fun t => f1 t * f2 t) s‖ ≤
              (C_v * 1) * (64 * C_ψ * M2) :=
            mul_le_mul (mul_le_mul (hv_bd _) (hζ_bd y).2 (hζ_bd y).1 (by linarith)) hmul_bd (norm_nonneg _) (mul_nonneg (by linarith) zero_le_one)
          _ = M_g := by dsimp only [M_g, M2]; ring
  refine ⟨hg_cont, hg_supp, ?_, ?_⟩
  · intro v₂ hv₂
    have h := hslice_both v₂ false hv₂
    exact ⟨fun s hs => by simpa only [Bool.false_eq_true, ↓reduceIte] using h.1 s hs,
      fun k hk => by simpa only [Bool.false_eq_true, ↓reduceIte] using h.2.1 k hk,
      fun k hk s hs => by simpa only [Bool.false_eq_true, ↓reduceIte] using h.2.2 k hk s hs⟩
  · intro v₁ hv₁
    have h := hslice_both v₁ true hv₁
    have hset : {s : ℝ | s ^ 2 + v₁ ^ 2 < 6} = {s : ℝ | v₁ ^ 2 + s ^ 2 < 6} := by
      ext s; simp only [Set.mem_setOf_eq, add_comm]
    refine ⟨fun s hs => h.1 s (by show s ^ 2 + v₁ ^ 2 < 6; linarith),
      fun k hk => by rw [← hset]; simpa only [↓reduceIte] using h.2.1 k hk,
      fun k hk s hs => h.2.2 k hk s (by show s ^ 2 + v₁ ^ 2 < 6; linarith)⟩


end S3Glue3

namespace S3Glue3Main

private abbrev CubeIdx3 := (Fin 3 → ℤ) × ℤ
private abbrev MSIdx := Σ m : ℕ, Fin m → Fin 4

private def kappaD_m (D : ℝ) (v : ℝ × ℝ) : ℝ :=
  (v.1 ^ 2 + v.2 ^ 2) / (1 + Real.sqrt (1 - (v.1 ^ 2 + v.2 ^ 2) / D ^ 2))

private def capOmega_m (D : ℝ) (θ e₁ e₂ : Space 3) (v : ℝ × ℝ) : Space 3 :=
  Real.sqrt (1 - (v.1 ^ 2 + v.2 ^ 2) / D ^ 2) • θ + (v.1 / D) • e₁ + (v.2 / D) • e₂

private def chartL_m (D : ℝ) (θ : Space 3) (P : Param 3) : Param 3 :=
  ((1 / D) • orthProj θ P.1 + ((1 / D ^ 2) * inner ℝ P.1 θ) • θ, piProj θ P)

private def fourier4_m (f : Param 3 → ℂ) (ξ : Space 3) (τ : ℝ) : ℂ :=
  ∫ z : Param 3, f z * ePhase (-(inner ℝ z.1 ξ + z.2 * τ))

private def deltaCoord_m (D : ℝ) (θ e₁ e₂ : Space 3) (P P_q : Param 3) (v : ℝ × ℝ) (i : Fin 4) : ℝ :=
  let Q := chartL_m D θ (P - P_q)
  match i with
  | 0 => inner ℝ Q.1 θ
  | 1 => inner ℝ Q.1 e₁
  | 2 => inner ℝ Q.1 e₂
  | 3 => -v.1 * inner ℝ Q.1 e₁ - v.2 * inner ℝ Q.1 e₂ + inner ℝ Q.1 θ * kappaD_m D v

private def basis4_m (θ e₁ e₂ : Space 3) : Fin 4 → Param 3
  | 0 => (θ, 0)
  | 1 => (e₁, 0)
  | 2 => (e₂, 0)
  | 3 => (0, 1)

private def cubeIdxH0_m (H₀ : ℝ) (W : Param 3) : CubeIdx3 :=
  (fun j : Fin 3 => ⌊W.1 j / H₀⌋, ⌊W.2 / H₀⌋)

private def cubeCenter_m (H₀ : ℝ) (c : CubeIdx3) : Param 3 :=
  (WithLp.toLp 2 (fun j : Fin 3 => ((c.1 j : ℝ) + 1 / 2) * H₀), ((c.2 : ℝ) + 1 / 2) * H₀)

private def dilatedCube_m (r H₀ : ℝ) (c : CubeIdx3) : Set (Param 3) :=
  {W : Param 3 |
    (∀ j : Fin 3, |W.1 j - (cubeCenter_m H₀ c).1 j| ≤ (r / 2) * H₀) ∧
    |W.2 - (cubeCenter_m H₀ c).2| ≤ (r / 2) * H₀}

private def D6_m : Set (ℝ × ℝ) := {v : ℝ × ℝ | v.1 ^ 2 + v.2 ^ 2 < 6}

private def MS5_m : Finset MSIdx := (Finset.range 5).sigma fun _ => Finset.univ

private def Wq_m (D : ℝ) (θ : Space 3) (P₀ : Param 3) (y : ℝ) : Param 3 :=
  chartL_m D θ P₀ + y • ((0 : Space 3), (1 : ℝ))

private def vCoef_m (D : ℝ) (θ e₁ e₂ : Space 3) (Γ : SchwartzMap (Param 3) ℂ) (P₀ : Param 3) (ms : MSIdx) (y : ℝ) : ℂ :=
  if ms.1 = 0 then (1 : ℂ) - Γ (Wq_m D θ P₀ y)
  else -(((Nat.factorial ms.1 : ℝ)⁻¹ : ℝ) : ℂ) *
    (iteratedFDeriv ℝ ms.1 (fun P => Γ P) (Wq_m D θ P₀ y)) (fun r => basis4_m θ e₁ e₂ (ms.2 r))

private def hQm_m (D : ℝ) (θ e₁ e₂ : Space 3) (φ_prev : SchwartzMap ℝ ℂ)
    (a : Param 3 → ℂ) (b_prev : Param 3 → Space 3 → ℂ)
    (S : Finset (Param 3)) (P₀ : Param 3) (ms : MSIdx) (v : ℝ × ℝ) (y : ℝ) : ℂ :=
  ∑ P ∈ S, a P * b_prev P (capOmega_m D θ e₁ e₂ v) *
    ((∏ r : Fin ms.1, deltaCoord_m D θ e₁ e₂ P P₀ v (ms.2 r) : ℝ) : ℂ) *
    φ_prev (y - piProj (capOmega_m D θ e₁ e₂ v) (P - P₀))

private def rGamma_m (D : ℝ) (θ e₁ e₂ : Space 3) (Γ : SchwartzMap (Param 3) ℂ)
    (P₀ P : Param 3) (v : ℝ × ℝ) : ℂ :=
  ((1 : ℂ) - Γ (chartL_m D θ P)) -
    ∑ ms ∈ MS5_m, ((∏ r : Fin ms.1, deltaCoord_m D θ e₁ e₂ P P₀ v (ms.2 r) : ℝ) : ℂ) *
      vCoef_m D θ e₁ e₂ Γ P₀ ms (piProj (capOmega_m D θ e₁ e₂ v) (P - P₀))

private def R_tay_m {ι : Type*} (D : ℝ) (θ e₁ e₂ : Space 3) (φ_L2 : SchwartzMap ℝ ℂ)
    (ψ_θ : Space 3 → ℝ) (Γ_θ : SchwartzMap (Param 3) ℂ)
    (A_X : Finset ι) (S_q : ι → Finset (Param 3)) (P_q : ι → Param 3)
    (a : Param 3 → ℂ) (b_prev : Param 3 → Space 3 → ℂ) (v : ℝ × ℝ) (t : ℝ) : ℂ :=
  (ψ_θ (capOmega_m D θ e₁ e₂ v) : ℂ) *
    ∑ q ∈ A_X, ∑ P ∈ S_q q, a P * b_prev P (capOmega_m D θ e₁ e₂ v) *
      rGamma_m D θ e₁ e₂ Γ_θ (P_q q) P v * φ_L2 (t - piProj (capOmega_m D θ e₁ e₂ v) P)

private def T_w_m {ι : Type*} (D : ℝ) (θ e₁ e₂ : Space 3) (φ_prev φ_L2 : SchwartzMap ℝ ℂ)
    (ψ_θ : Space 3 → ℝ) (Γ_θ : SchwartzMap (Param 3) ℂ)
    (A_X : Finset ι) (S_q : ι → Finset (Param 3)) (P_q : ι → Param 3)
    (a : Param 3 → ℂ) (b_prev : Param 3 → Space 3 → ℂ)
    (w_q : ι → ℝ → ℝ) (ms : MSIdx) (v : ℝ × ℝ) (t : ℝ) : ℂ :=
  (ψ_θ (capOmega_m D θ e₁ e₂ v) : ℂ) *
    ∑ q ∈ A_X, ∫ y : ℝ, φ_L2 (t - piProj (capOmega_m D θ e₁ e₂ v) (P_q q) - y) *
      (vCoef_m D θ e₁ e₂ Γ_θ (P_q q) ms y * (w_q q y : ℂ) * hQm_m D θ e₁ e₂ φ_prev a b_prev (S_q q) (P_q q) ms v y)

private def U_p_m {ι : Type*} (D : ℝ) (θ e₁ e₂ : Space 3) (φ_prev φ_L2 : SchwartzMap ℝ ℂ)
    (ψ_θ : Space 3 → ℝ) (Γ_θ : SchwartzMap (Param 3) ℂ) (ζ : ℝ → ℝ)
    (S_q : ι → Finset (Param 3)) (P_q : ι → Param 3)
    (a : Param 3 → ℂ) (b_prev : Param 3 → Space 3 → ℂ)
    (ms : MSIdx) (p : ι × ℤ) (v : ℝ × ℝ) (t : ℝ) : ℂ :=
  ∫ y : ℝ, φ_L2 (t - piProj (capOmega_m D θ e₁ e₂ v) (P_q p.1 + ((0 : Space 3), (p.2 : ℝ))) - y) *
    ((ψ_θ (capOmega_m D θ e₁ e₂ v) : ℂ) * vCoef_m D θ e₁ e₂ Γ_θ (P_q p.1) ms ((p.2 : ℝ) + y) * (ζ y : ℂ) *
      hQm_m D θ e₁ e₂ φ_prev a b_prev (S_q p.1) (P_q p.1) ms v ((p.2 : ℝ) + y))

private def T_nh_m {ι : Type*} (D : ℝ) (θ e₁ e₂ : Space 3) (φ_prev φ_L2 : SchwartzMap ℝ ℂ)
    (ψ_θ : Space 3 → ℝ) (Γ_θ : SchwartzMap (Param 3) ℂ) (ζ : ℝ → ℝ)
    (S_q : ι → Finset (Param 3)) (P_q : ι → Param 3)
    (a : Param 3 → ℂ) (b_prev : Param 3 → Space 3 → ℂ)
    (I_nh : Finset (ι × ℤ)) (ms : MSIdx) (v : ℝ × ℝ) (t : ℝ) : ℂ :=
  ∑ p ∈ I_nh, U_p_m D θ e₁ e₂ φ_prev φ_L2 ψ_θ Γ_θ ζ S_q P_q a b_prev ms p v t

private lemma MS5_card_m : MS5_m.card = 341 := by
  dsimp only [MS5_m]; rw [Finset.card_sigma]; simp [Finset.sum_range_succ]

private lemma D6_meas_m : MeasurableSet D6_m :=
  (isOpen_lt ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const).measurableSet

private lemma D6_sub_box_m : D6_m ⊆ Set.Icc (-3 : ℝ) 3 ×ˢ Set.Icc (-3 : ℝ) 3 := by
  intro v hv
  have h1 : |v.1| ≤ 3 := by
    have hsq : |v.1| ^ 2 ≤ 3 ^ 2 := by rw [sq_abs]; nlinarith only [sq_nonneg v.2, show v.1 ^ 2 + v.2 ^ 2 < 6 from hv]
    nlinarith only [hsq, abs_nonneg v.1]
  have h2 : |v.2| ≤ 3 := by
    have hsq : |v.2| ^ 2 ≤ 3 ^ 2 := by rw [sq_abs]; nlinarith only [sq_nonneg v.1, show v.1 ^ 2 + v.2 ^ 2 < 6 from hv]
    nlinarith only [hsq, abs_nonneg v.2]
  exact ⟨abs_le.mp h1, abs_le.mp h2⟩

private lemma D6_vol_le_36_m : (volume : Measure (ℝ × ℝ)) D6_m ≤ ENNReal.ofReal 36 := by
  have hbox : (volume : Measure (ℝ × ℝ)) (Set.Icc (-3 : ℝ) 3 ×ˢ Set.Icc (-3 : ℝ) 3) = ENNReal.ofReal 36 := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  exact (measure_mono D6_sub_box_m).trans hbox.le

private lemma D6_fin_m : (volume : Measure (ℝ × ℝ)) D6_m ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top D6_vol_le_36_m

private lemma D6_real_le_36_m : (volume : Measure (ℝ × ℝ)).real D6_m ≤ 36 := by
  rw [Measure.real]
  calc ((volume : Measure (ℝ × ℝ)) D6_m).toReal ≤ (ENNReal.ofReal 36).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top D6_vol_le_36_m
    _ = 36 := ENNReal.toReal_ofReal (by norm_num)

private lemma prod_D6_eq_restrict_m :
    (volume.restrict D6_m).prod (volume : Measure ℝ) =
      (volume : Measure ((ℝ × ℝ) × ℝ)).restrict (D6_m ×ˢ Set.univ) := by
  have h1 : (volume.restrict D6_m).prod (volume : Measure ℝ) =
      (volume.restrict D6_m).prod ((volume : Measure ℝ).restrict Set.univ) := by rw [Measure.restrict_univ]
  rw [h1, Measure.prod_restrict, ← Measure.volume_eq_prod]

private lemma continuous_capOmega_m (D : ℝ) (θ e₁ e₂ : Space 3) : Continuous (capOmega_m D θ e₁ e₂) := by
  unfold capOmega_m
  exact (((Real.continuous_sqrt.comp (continuous_const.sub
    (((continuous_fst.pow 2).add (continuous_snd.pow 2)).div_const _))).smul continuous_const).add
    ((continuous_fst.div_const _).smul continuous_const)).add
    ((continuous_snd.div_const _).smul continuous_const)

private lemma continuous_kappaD_m (D : ℝ) : Continuous (kappaD_m D) := by
  unfold kappaD_m
  refine ((continuous_fst.pow 2).add (continuous_snd.pow 2)).div
    (continuous_const.add (Real.continuous_sqrt.comp (continuous_const.sub
      (((continuous_fst.pow 2).add (continuous_snd.pow 2)).div_const _)))) fun v => by
    linarith [Real.sqrt_nonneg (1 - (v.1 ^ 2 + v.2 ^ 2) / D ^ 2)]

private lemma continuous_vCoef_m (D : ℝ) (θ e₁ e₂ : Space 3) (Γ : SchwartzMap (Param 3) ℂ) (P₀ : Param 3) (ms : MSIdx) :
    Continuous (vCoef_m D θ e₁ e₂ Γ P₀ ms) := by
  unfold vCoef_m Wq_m
  split_ifs
  · exact continuous_const.sub (Γ.continuous.comp (continuous_const.add (continuous_id.smul continuous_const)))
  · exact continuous_const.mul ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin ms.1 => Param 3) ℂ _).continuous.comp
      ((Γ.smooth'.continuous_iteratedFDeriv (m := ms.1) (by simp)).comp
        (continuous_const.add (continuous_id.smul continuous_const))))

private lemma continuous_snd_slice_m {α β γ : Type*} [TopologicalSpace α] [TopologicalSpace β] [TopologicalSpace γ]
    {f : α × β → γ} (hf : Continuous f) (a : α) : Continuous (fun b : β => f (a, b)) :=
  hf.comp (continuous_const.prodMk continuous_id)

private lemma continuous_finset_sum_m {α β : Type*} [TopologicalSpace α]
    (S : Finset β) (F : β → α → ℂ) (hF : ∀ b ∈ S, Continuous (F b)) :
    Continuous (fun x => ∑ b ∈ S, F b x) := by
  induction S using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert b S hb ih =>
    simp_rw [Finset.sum_insert hb]
    exact (hF b (Finset.mem_insert_self _ _)).add (ih fun c hc => hF c (Finset.mem_insert_of_mem hc))

private lemma integral_finset_sum_m {β E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (S : Finset β) (F : β → α → E) (hF : ∀ b ∈ S, Integrable (F b) μ) :
    Integrable (fun x => ∑ b ∈ S, F b x) μ ∧
    (∫ x, ∑ b ∈ S, F b x ∂μ) = ∑ b ∈ S, ∫ x, F b x ∂μ := by
  induction S using Finset.induction_on with
  | empty => simp [integrable_zero]
  | insert b S hb ih =>
    simp_rw [Finset.sum_insert hb]
    obtain ⟨hS_int, hS_eq⟩ := ih fun c hc => hF c (Finset.mem_insert_of_mem hc)
    have hb_int := hF b (Finset.mem_insert_self _ _)
    exact ⟨hb_int.add hS_int, by rw [integral_add hb_int hS_int, hS_eq]⟩

private lemma norm_sum_sq_le_card_m {β : Type*} (S : Finset β) (f : β → ℂ) :
    ‖∑ b ∈ S, f b‖ ^ 2 ≤ (S.card : ℝ) * ∑ b ∈ S, ‖f b‖ ^ 2 := by
  have h1 : ‖∑ b ∈ S, f b‖ ≤ ∑ b ∈ S, ‖f b‖ := norm_sum_le S f
  have h2 : (∑ b ∈ S, ‖f b‖) ^ 2 ≤ (S.card : ℝ) * ∑ b ∈ S, ‖f b‖ ^ 2 := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) (fun b => ‖f b‖)
    simpa [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul] using hcs
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2

private lemma continuous_prod_delta_m (D : ℝ) (θ e₁ e₂ : Space 3) (P P₀ : Param 3) (ms : MSIdx) :
    Continuous (fun v : ℝ × ℝ => ((∏ r : Fin ms.1, deltaCoord_m D θ e₁ e₂ P P₀ v (ms.2 r) : ℝ) : ℂ)) := by
  have hdel : ∀ i : Fin 4, Continuous (fun v : ℝ × ℝ => deltaCoord_m D θ e₁ e₂ P P₀ v i) := by
    intro i; fin_cases i
    · exact continuous_const
    · exact continuous_const
    · exact continuous_const
    · dsimp only [deltaCoord_m]
      exact (((continuous_fst.neg.mul continuous_const).sub (continuous_snd.mul continuous_const)).add
        (continuous_const.mul (continuous_kappaD_m D)))
  refine Complex.continuous_ofReal.comp ?_
  have hcp : ∀ s : Finset (Fin ms.1), Continuous (fun v : ℝ × ℝ => ∏ r ∈ s, deltaCoord_m D θ e₁ e₂ P P₀ v (ms.2 r)) := by
    intro s; induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert r s hr ih => simp_rw [Finset.prod_insert hr]; exact (hdel (ms.2 r)).mul ih
  exact hcp Finset.univ

private lemma continuous_hQm_m (D : ℝ) (θ e₁ e₂ : Space 3) (φ_prev : SchwartzMap ℝ ℂ)
    (a : Param 3 → ℂ) (b_prev : Param 3 → Space 3 → ℂ) (hb : ∀ P, Continuous (b_prev P))
    (S : Finset (Param 3)) (P₀ : Param 3) (ms : MSIdx) :
    Continuous (fun r : (ℝ × ℝ) × ℝ => hQm_m D θ e₁ e₂ φ_prev a b_prev S P₀ ms r.1 r.2) := by
  unfold hQm_m
  refine continuous_finset_sum_m S _ fun P _ => ?_
  have hpi : Continuous (fun r : (ℝ × ℝ) × ℝ => r.2 - piProj (capOmega_m D θ e₁ e₂ r.1) (P - P₀)) := by
    unfold piProj
    exact continuous_snd.sub (continuous_const.add ((innerSL ℝ (P - P₀).1).continuous.comp ((continuous_capOmega_m D θ e₁ e₂).comp continuous_fst)))
  exact ((continuous_const.mul ((hb P).comp ((continuous_capOmega_m D θ e₁ e₂).comp continuous_fst))).mul
    ((continuous_prod_delta_m D θ e₁ e₂ P P₀ ms).comp continuous_fst)).mul (φ_prev.continuous.comp hpi)

private lemma norm_capOmega_eq_one_m {D : ℝ} (hD : 10 ≤ D) {θ e₁ e₂ : Space 3}
    (hθ : ‖θ‖ = 1) (he1 : ‖e₁‖ = 1) (he2 : ‖e₂‖ = 1)
    (hθ1 : inner ℝ θ e₁ = 0) (hθ2 : inner ℝ θ e₂ = 0) (h12 : inner ℝ e₁ e₂ = 0)
    {v : ℝ × ℝ} (hv : v ∈ D6_m) :
    ‖capOmega_m D θ e₁ e₂ v‖ = 1 := by
  have h1θ : inner ℝ e₁ θ = 0 := by rw [real_inner_comm]; exact hθ1
  have h2θ : inner ℝ e₂ θ = 0 := by rw [real_inner_comm]; exact hθ2
  have h21 : inner ℝ e₂ e₁ = 0 := by rw [real_inner_comm]; exact h12
  have hD_pos : 0 < D := by linarith
  have hsq_nn : 0 ≤ 1 - (v.1 ^ 2 + v.2 ^ 2) / D ^ 2 := by
    have hD2 : (100 : ℝ) ≤ D ^ 2 := by nlinarith
    have hlt : (v.1 ^ 2 + v.2 ^ 2) / D ^ 2 ≤ 6 / 100 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith only [show v.1 ^ 2 + v.2 ^ 2 < 6 from hv, hD2]
    linarith
  have hsq : ‖capOmega_m D θ e₁ e₂ v‖ ^ 2 = 1 := by
    unfold capOmega_m
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, real_inner_self_eq_norm_sq, hθ, he1, he2, one_pow,
      hθ1, hθ2, h12, h1θ, h2θ, h21, mul_zero, add_zero, zero_add, mul_one]
    have hrt : Real.sqrt (1 - (v.1 ^ 2 + v.2 ^ 2) / D ^ 2) * Real.sqrt (1 - (v.1 ^ 2 + v.2 ^ 2) / D ^ 2) =
        1 - (v.1 ^ 2 + v.2 ^ 2) / D ^ 2 := by rw [← sq, Real.sq_sqrt hsq_nn]
    rw [hrt]
    field_simp [hD_pos.ne']
    ring
  nlinarith only [hsq, norm_nonneg (capOmega_m D θ e₁ e₂ v)]

private lemma abs_deltaCoord_le_m {D Z_prev : ℝ} (hD : 10 ≤ D) (hZ : 0 ≤ Z_prev)
    {θ e₁ e₂ : Space 3} (hθ : ‖θ‖ = 1) (he1 : ‖e₁‖ = 1) (he2 : ‖e₂‖ = 1)
    {P P₀ : Param 3} (hPQ1 : ‖(P - P₀).1‖ ≤ 2 * Z_prev)
    {v : ℝ × ℝ} (hv : v ∈ D6_m) (i : Fin 4) :
    |deltaCoord_m D θ e₁ e₂ P P₀ v i| ≤ 30 * (Z_prev / D) := by
  have hD_pos : 0 < D := by linarith
  set Q := chartL_m D θ (P - P₀)
  have hQ1 : ‖Q.1‖ ≤ 2 * (Z_prev / D) := by
    dsimp only [Q, chartL_m]
    have horth : inner ℝ (orthProj θ (P - P₀).1) θ = 0 := by
      unfold orthProj; rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq, hθ, one_pow, mul_one, sub_self]
    have horth' : inner ℝ θ (orthProj θ (P - P₀).1) = 0 := by rw [real_inner_comm]; exact horth
    have hpyth : ‖orthProj θ (P - P₀).1‖ ^ 2 + (inner ℝ (P - P₀).1 θ) ^ 2 = ‖(P - P₀).1‖ ^ 2 := by
      unfold orthProj; rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
      simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real, real_inner_self_eq_norm_sq, hθ, one_pow, mul_one]
      rw [real_inner_comm θ (P - P₀).1]; ring
    have hsq : ‖(1 / D) • orthProj θ (P - P₀).1 + ((1 / D ^ 2) * inner ℝ (P - P₀).1 θ) • θ‖ ^ 2 ≤
        (2 * (Z_prev / D)) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real, real_inner_self_eq_norm_sq, hθ, one_pow, mul_one,
        horth, horth', mul_zero, add_zero, zero_add]
      have hD4 : (1 / D ^ 2) ^ 2 ≤ (1 / D) ^ 2 := by
        rw [div_pow, div_pow, one_pow, div_le_div_iff₀ (by positivity) (by positivity)]
        have hD2 : 1 ≤ D ^ 2 := by nlinarith
        nlinarith only [hD2, sq_nonneg D]
      have h1' : (1 / D) ^ 2 * ‖orthProj θ (P - P₀).1‖ ^ 2 +
          (1 / D ^ 2) ^ 2 * (inner ℝ (P - P₀).1 θ) ^ 2 ≤ (1 / D) ^ 2 * ‖(P - P₀).1‖ ^ 2 := by
        have := mul_le_mul_of_nonneg_right hD4 (sq_nonneg (inner ℝ (P - P₀).1 θ)); nlinarith only [this, hpyth]
      have h2' : (1 / D) ^ 2 * ‖(P - P₀).1‖ ^ 2 ≤ (1 / D) ^ 2 * (2 * Z_prev) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hPQ1 2) (by positivity)
      calc (1 / D) * ((1 / D) * ‖orthProj θ (P - P₀).1‖ ^ 2) +
            (1 / D ^ 2 * inner ℝ (P - P₀).1 θ) * (1 / D ^ 2 * inner ℝ (P - P₀).1 θ) =
            (1 / D) ^ 2 * ‖orthProj θ (P - P₀).1‖ ^ 2 + (1 / D ^ 2) ^ 2 * (inner ℝ (P - P₀).1 θ) ^ 2 := by ring
        _ ≤ (1 / D) ^ 2 * (2 * Z_prev) ^ 2 := h1'.trans h2'
        _ = (2 * (Z_prev / D)) ^ 2 := by ring
    nlinarith only [hsq, norm_nonneg ((1 / D) • orthProj θ (P - P₀).1 + ((1 / D ^ 2) * inner ℝ (P - P₀).1 θ) • θ),
      show (0 : ℝ) ≤ 2 * (Z_prev / D) by positivity]
  have hbox := D6_sub_box_m hv
  have hv1 : |v.1| ≤ 3 := abs_le.mpr hbox.1
  have hv2 : |v.2| ≤ 3 := abs_le.mpr hbox.2
  have hkap : |kappaD_m D v| ≤ 6 := by
    unfold kappaD_m
    have hnn : 0 ≤ (v.1 ^ 2 + v.2 ^ 2) / (1 + Real.sqrt (1 - (v.1 ^ 2 + v.2 ^ 2) / D ^ 2)) :=
      div_nonneg (by positivity) (by linarith [Real.sqrt_nonneg (1 - (v.1 ^ 2 + v.2 ^ 2) / D ^ 2)])
    rw [abs_of_nonneg hnn, div_le_iff₀ (by linarith [Real.sqrt_nonneg (1 - (v.1 ^ 2 + v.2 ^ 2) / D ^ 2)])]
    nlinarith only [Real.sqrt_nonneg (1 - (v.1 ^ 2 + v.2 ^ 2) / D ^ 2), show v.1 ^ 2 + v.2 ^ 2 < 6 from hv]
  have hqθ : |inner ℝ Q.1 θ| ≤ 2 * (Z_prev / D) :=
    (abs_real_inner_le_norm _ _).trans (by rw [hθ, mul_one]; exact hQ1)
  have hq1 : |inner ℝ Q.1 e₁| ≤ 2 * (Z_prev / D) :=
    (abs_real_inner_le_norm _ _).trans (by rw [he1, mul_one]; exact hQ1)
  have hq2 : |inner ℝ Q.1 e₂| ≤ 2 * (Z_prev / D) :=
    (abs_real_inner_le_norm _ _).trans (by rw [he2, mul_one]; exact hQ1)
  have hZD_nn : 0 ≤ Z_prev / D := div_nonneg hZ hD_pos.le
  fin_cases i
  · change |inner ℝ Q.1 θ| ≤ 30 * (Z_prev / D); linarith
  · change |inner ℝ Q.1 e₁| ≤ 30 * (Z_prev / D); linarith
  · change |inner ℝ Q.1 e₂| ≤ 30 * (Z_prev / D); linarith
  · change |-v.1 * inner ℝ Q.1 e₁ - v.2 * inner ℝ Q.1 e₂ + inner ℝ Q.1 θ * kappaD_m D v| ≤ 30 * (Z_prev / D)
    have ht1 : |-v.1 * inner ℝ Q.1 e₁| ≤ 6 * (Z_prev / D) := by
      rw [abs_mul, abs_neg]
      calc |v.1| * |inner ℝ Q.1 e₁| ≤ 3 * (2 * (Z_prev / D)) := mul_le_mul hv1 hq1 (abs_nonneg _) (by norm_num)
        _ = _ := by ring
    have ht2 : |v.2 * inner ℝ Q.1 e₂| ≤ 6 * (Z_prev / D) := by
      rw [abs_mul]
      calc |v.2| * |inner ℝ Q.1 e₂| ≤ 3 * (2 * (Z_prev / D)) := mul_le_mul hv2 hq2 (abs_nonneg _) (by norm_num)
        _ = _ := by ring
    have ht3 : |inner ℝ Q.1 θ * kappaD_m D v| ≤ 12 * (Z_prev / D) := by
      rw [abs_mul]
      calc |inner ℝ Q.1 θ| * |kappaD_m D v| ≤ (2 * (Z_prev / D)) * 6 := mul_le_mul hqθ hkap (abs_nonneg _) (by positivity)
        _ = _ := by ring
    have htri1 : |-v.1 * inner ℝ Q.1 e₁ - v.2 * inner ℝ Q.1 e₂| ≤ |-v.1 * inner ℝ Q.1 e₁| + |v.2 * inner ℝ Q.1 e₂| := by
      rw [sub_eq_add_neg]; exact (abs_add_le _ _).trans (by rw [abs_neg])
    have htri2 := abs_add_le (-v.1 * inner ℝ Q.1 e₁ - v.2 * inner ℝ Q.1 e₂) (inner ℝ Q.1 θ * kappaD_m D v)
    linarith

private lemma norm_prod_deltaCoord_le_m {D Z_prev : ℝ} (hD : 10 ≤ D) (hZ : 0 ≤ Z_prev) (hZD : Z_prev / D ≤ 1)
    {θ e₁ e₂ : Space 3} (hθ : ‖θ‖ = 1) (he1 : ‖e₁‖ = 1) (he2 : ‖e₂‖ = 1)
    {P P₀ : Param 3} (hPQ1 : ‖(P - P₀).1‖ ≤ 2 * Z_prev)
    {v : ℝ × ℝ} (hv : v ∈ D6_m) {ms : MSIdx} (hms : ms ∈ MS5_m) :
    ‖((∏ r : Fin ms.1, deltaCoord_m D θ e₁ e₂ P P₀ v (ms.2 r) : ℝ) : ℂ)‖ ≤ (30 ^ (4 : ℕ) : ℝ) := by
  have hm5 : ms.1 < 5 := Finset.mem_range.mp (Finset.mem_sigma.mp hms).1
  rw [Complex.norm_real, Real.norm_eq_abs, Finset.abs_prod]
  have hle30 : ∀ r : Fin ms.1, |deltaCoord_m D θ e₁ e₂ P P₀ v (ms.2 r)| ≤ 30 := fun r =>
    (abs_deltaCoord_le_m hD hZ hθ he1 he2 hPQ1 hv (ms.2 r)).trans (by linarith)
  have hgen : ∀ s : Finset (Fin ms.1), ∏ r ∈ s, |deltaCoord_m D θ e₁ e₂ P P₀ v (ms.2 r)| ≤ ∏ _r ∈ s, (30 : ℝ) := by
    intro s; induction s using Finset.induction_on with
    | empty => simp
    | insert r s hr ih =>
      rw [Finset.prod_insert hr, Finset.prod_insert hr]
      exact mul_le_mul (hle30 r) ih (Finset.prod_nonneg fun _ _ => abs_nonneg _) (by norm_num)
  refine (hgen Finset.univ).trans ?_
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

private lemma norm_vCoef_le_m (D : ℝ) {θ e₁ e₂ : Space 3} (hθ : ‖θ‖ = 1) (he1 : ‖e₁‖ = 1) (he2 : ‖e₂‖ = 1)
    {Γ : SchwartzMap (Param 3) ℂ} {M_Γ : ℝ} (hM_Γ : 1 ≤ M_Γ)
    (hΓ_norm : ∀ W, ‖Γ W‖ ≤ 1) (hΓ_deriv : ∀ m ≤ 5, ∀ W, ‖iteratedFDeriv ℝ m (fun P => Γ P) W‖ ≤ M_Γ)
    (P₀ : Param 3) {ms : MSIdx} (hms : ms ∈ MS5_m) (y : ℝ) :
    ‖vCoef_m D θ e₁ e₂ Γ P₀ ms y‖ ≤ 2 + M_Γ := by
  have hm5 : ms.1 < 5 := Finset.mem_range.mp (Finset.mem_sigma.mp hms).1
  unfold vCoef_m
  split_ifs with hm0
  · calc ‖(1 : ℂ) - Γ (Wq_m D θ P₀ y)‖ ≤ ‖(1 : ℂ)‖ + ‖Γ (Wq_m D θ P₀ y)‖ := norm_sub_le _ _
      _ ≤ 1 + 1 := add_le_add (by simp) (hΓ_norm _)
      _ ≤ 2 + M_Γ := by linarith
  · rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hfac1 : (Nat.factorial ms.1 : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast Nat.factorial_pos ms.1)
    have hbn : ∀ r : Fin ms.1, ‖basis4_m θ e₁ e₂ (ms.2 r)‖ = 1 := fun r => by
      generalize ms.2 r = i; fin_cases i <;> simp [basis4_m, Prod.norm_def, hθ, he1, he2]
    have hop : ‖(iteratedFDeriv ℝ ms.1 (fun P => Γ P) (Wq_m D θ P₀ y)) (fun r => basis4_m θ e₁ e₂ (ms.2 r))‖ ≤ M_Γ := by
      refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
      simp_rw [hbn, Finset.prod_const_one, mul_one]
      exact hΓ_deriv ms.1 (by omega) _
    calc (Nat.factorial ms.1 : ℝ)⁻¹ * ‖(iteratedFDeriv ℝ ms.1 (fun P => Γ P) (Wq_m D θ P₀ y)) _‖ ≤ 1 * M_Γ :=
          mul_le_mul hfac1 hop (norm_nonneg _) zero_le_one
      _ ≤ 2 + M_Γ := by linarith

private lemma norm_rGamma_le_m {D Z_prev : ℝ} (hD : 10 ≤ D) (hZ : 0 ≤ Z_prev)
    {θ e₁ e₂ : Space 3} (hθ : ‖θ‖ = 1) (he1 : ‖e₁‖ = 1) (he2 : ‖e₂‖ = 1)
    (hframe : ∀ y : Space 3, y = inner ℝ y θ • θ + inner ℝ y e₁ • e₁ + inner ℝ y e₂ • e₂)
    (hpiProj_eq : ∀ {v : ℝ × ℝ}, v.1 ^ 2 + v.2 ^ 2 ≤ 9 → ∀ P : Param 3,
      piProj (capOmega_m D θ e₁ e₂ v) P =
        (chartL_m D θ P).2 + v.1 * inner ℝ (chartL_m D θ P).1 e₁ +
        v.2 * inner ℝ (chartL_m D θ P).1 e₂ - inner ℝ (chartL_m D θ P).1 θ * kappaD_m D v)
    (htaylor5 : ∀ {f : Param 3 → ℂ}, ContDiff ℝ (∞ : WithTop ℕ∞) f →
      ∀ (W₀ H : Param 3) (c : Fin 4 → ℝ) (E : Fin 4 → Param 3),
        H = ∑ i : Fin 4, c i • E i →
        ∀ {M5 : ℝ}, 0 ≤ M5 → (∀ t ∈ Set.Icc (0 : ℝ) 1, ‖iteratedFDeriv ℝ 5 f (W₀ + t • H)‖ ≤ M5) →
        ‖f (W₀ + H) - ∑ m ∈ Finset.range 5, (((Nat.factorial m : ℝ)⁻¹ : ℝ) : ℂ) *
            ∑ σ : Fin m → Fin 4, ((∏ r : Fin m, c (σ r) : ℝ) : ℂ) *
              (iteratedFDeriv ℝ m f W₀) (fun r => E (σ r))‖ ≤ M5 * ‖H‖ ^ 5)
    {Γ : SchwartzMap (Param 3) ℂ} {M_Γ : ℝ} (hM_Γ : 1 ≤ M_Γ)
    (hΓ5 : ∀ W, ‖iteratedFDeriv ℝ 5 (fun P => Γ P) W‖ ≤ M_Γ)
    {P₀ P : Param 3} (hPQ1 : ‖(P - P₀).1‖ ≤ 2 * Z_prev) {v : ℝ × ℝ} (hv : v ∈ D6_m) :
    ‖rGamma_m D θ e₁ e₂ Γ P₀ P v‖ ≤ M_Γ * (30 * (Z_prev / D)) ^ 5 := by
  have hD_pos : 0 < D := by linarith
  set W₀ := Wq_m D θ P₀ (piProj (capOmega_m D θ e₁ e₂ v) (P - P₀))
  set H := ∑ i : Fin 4, deltaCoord_m D θ e₁ e₂ P P₀ v i • basis4_m θ e₁ e₂ i
  have hsum_H : H = ((chartL_m D θ (P - P₀)).1, deltaCoord_m D θ e₁ e₂ P P₀ v 3) := by
    dsimp only [H]; rw [Fin.sum_univ_four]
    ext1
    · simp only [Prod.fst_add, Prod.smul_fst, basis4_m, smul_zero, add_zero, deltaCoord_m]
      exact (hframe (chartL_m D θ (P - P₀)).1).symm
    · simp only [Prod.snd_add, Prod.smul_snd, basis4_m, smul_zero, zero_add, add_zero, smul_eq_mul, mul_one, mul_zero]
  have hH_eq : chartL_m D θ P = W₀ + H := by
    have hlin : chartL_m D θ (P - P₀) = chartL_m D θ P - chartL_m D θ P₀ := by
      ext1
      · simp only [chartL_m, Prod.fst_sub, orthProj, inner_sub_left, smul_sub, sub_smul]; module
      · simp only [chartL_m, Prod.snd_sub, piProj, Prod.fst_sub, inner_sub_left]; ring
    rw [hsum_H]; ext1
    · simp only [W₀, Wq_m, Prod.fst_add, Prod.smul_fst, smul_zero, add_zero]
      have h1 : (chartL_m D θ (P - P₀)).1 = (chartL_m D θ P).1 - (chartL_m D θ P₀).1 := congrArg Prod.fst hlin
      rw [h1]; abel
    · simp only [W₀, Wq_m, Prod.snd_add, Prod.smul_snd, smul_eq_mul, mul_one]
      have h2 : (chartL_m D θ (P - P₀)).2 = (chartL_m D θ P).2 - (chartL_m D θ P₀).2 := congrArg Prod.snd hlin
      rw [hpiProj_eq (by linarith [show v.1 ^ 2 + v.2 ^ 2 < 6 from hv]) (P - P₀)]
      dsimp only [deltaCoord_m]; linarith
  have hH_norm : ‖H‖ ≤ 30 * (Z_prev / D) := by
    rw [hsum_H, Prod.norm_def]
    refine max_le ?_ (by rw [Real.norm_eq_abs]; exact abs_deltaCoord_le_m hD hZ hθ he1 he2 hPQ1 hv 3)
    have h1' : ‖orthProj θ (P - P₀).1‖ ≤ 2 * Z_prev := by
      have hpyth : ‖orthProj θ (P - P₀).1‖ ^ 2 + (inner ℝ (P - P₀).1 θ) ^ 2 = ‖(P - P₀).1‖ ^ 2 := by
        unfold orthProj; rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
        simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
          RCLike.conj_to_real, real_inner_self_eq_norm_sq, hθ, one_pow, mul_one]
        rw [real_inner_comm θ (P - P₀).1]; ring
      nlinarith only [hpyth, sq_nonneg (inner ℝ (P - P₀).1 θ), norm_nonneg (orthProj θ (P - P₀).1), norm_nonneg (P - P₀).1, hPQ1]
    have h2' : |inner ℝ (P - P₀).1 θ| ≤ 2 * Z_prev :=
      (abs_real_inner_le_norm _ _).trans (by rw [hθ, mul_one]; exact hPQ1)
    dsimp only [chartL_m]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, hθ, mul_one, Real.norm_of_nonneg (by positivity), Real.norm_eq_abs,
      abs_mul, abs_of_nonneg (by positivity)]
    have hD2 : 1 / D ^ 2 ≤ 1 / D := by rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith only [hD]
    calc (1 / D) * ‖orthProj θ (P - P₀).1‖ + (1 / D ^ 2) * |inner ℝ (P - P₀).1 θ| ≤
          (1 / D) * (2 * Z_prev) + (1 / D) * (2 * Z_prev) :=
        add_le_add (mul_le_mul_of_nonneg_left h1' (by positivity))
          (mul_le_mul hD2 h2' (abs_nonneg _) (by positivity))
      _ = 4 * (Z_prev / D) := by ring
      _ ≤ 30 * (Z_prev / D) := by linarith [div_nonneg hZ hD_pos.le]
  have htay := htaylor5 Γ.smooth' W₀ H (deltaCoord_m D θ e₁ e₂ P P₀ v) (basis4_m θ e₁ e₂) rfl
    (by linarith) (fun s _ => hΓ5 _)
  have hr_eq : rGamma_m D θ e₁ e₂ Γ P₀ P v = -(Γ (W₀ + H) - ∑ m ∈ Finset.range 5, (((Nat.factorial m : ℝ)⁻¹ : ℝ) : ℂ) *
      ∑ σ : Fin m → Fin 4, ((∏ r : Fin m, deltaCoord_m D θ e₁ e₂ P P₀ v (σ r) : ℝ) : ℂ) *
        (iteratedFDeriv ℝ m (fun P => Γ P) W₀) (fun r => basis4_m θ e₁ e₂ (σ r))) := by
    unfold rGamma_m MS5_m
    rw [← hH_eq, Finset.sum_sigma, Finset.sum_range_succ']
    conv_rhs => rw [Finset.sum_range_succ']
    have h0L : ∑ σ : Fin 0 → Fin 4, ((∏ r : Fin 0, deltaCoord_m D θ e₁ e₂ P P₀ v (σ r) : ℝ) : ℂ) *
        vCoef_m D θ e₁ e₂ Γ P₀ ⟨0, σ⟩ (piProj (capOmega_m D θ e₁ e₂ v) (P - P₀)) = (1 : ℂ) - Γ W₀ := by
      rw [Fintype.sum_unique]; simp [vCoef_m, W₀]
    have h0R : (((Nat.factorial 0 : ℝ)⁻¹ : ℝ) : ℂ) * ∑ σ : Fin 0 → Fin 4,
        ((∏ r : Fin 0, deltaCoord_m D θ e₁ e₂ P P₀ v (σ r) : ℝ) : ℂ) *
          (iteratedFDeriv ℝ 0 (fun P => Γ P) W₀) (fun r => basis4_m θ e₁ e₂ (σ r)) = Γ W₀ := by
      rw [Fintype.sum_unique]; simp [iteratedFDeriv_zero_apply]
    rw [h0L, h0R]
    have hpos : ∑ m ∈ Finset.range 4, ∑ σ : Fin (m + 1) → Fin 4,
        ((∏ r : Fin (m + 1), deltaCoord_m D θ e₁ e₂ P P₀ v (σ r) : ℝ) : ℂ) *
          vCoef_m D θ e₁ e₂ Γ P₀ ⟨m + 1, σ⟩ (piProj (capOmega_m D θ e₁ e₂ v) (P - P₀)) =
        -(∑ m ∈ Finset.range 4, (((Nat.factorial (m + 1) : ℝ)⁻¹ : ℝ) : ℂ) *
          ∑ σ : Fin (m + 1) → Fin 4, ((∏ r : Fin (m + 1), deltaCoord_m D θ e₁ e₂ P P₀ v (σ r) : ℝ) : ℂ) *
            (iteratedFDeriv ℝ (m + 1) (fun P => Γ P) W₀) (fun r => basis4_m θ e₁ e₂ (σ r))) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun σ _ => ?_
      simp only [vCoef_m, Nat.succ_ne_zero, ↓reduceIte, W₀]; ring
    rw [hpos]; ring
  rw [hr_eq, norm_neg]
  exact htay.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg H) hH_norm 5) (by linarith))

private lemma sum_zeta_subset_le_one (ζ : ℝ → ℝ)
    (hζ_bd : ∀ x, 0 ≤ ζ x ∧ ζ x ≤ 1) (hζ_supp : ∀ x, ζ x ≠ 0 → |x| < 5 / 4)
    (hζ_sum : ∀ x, ∑ n ∈ Finset.Icc (⌊x⌋ - 2) (⌊x⌋ + 2), ζ (x - (n : ℝ)) = 1)
    (S : Finset ℤ) (y : ℝ) :
    0 ≤ ∑ n ∈ S, ζ (y - (n : ℝ)) ∧ ∑ n ∈ S, ζ (y - (n : ℝ)) ≤ 1 := by
  refine ⟨Finset.sum_nonneg fun _ _ => (hζ_bd _).1, ?_⟩
  let J := Finset.Icc (⌊y⌋ - 2) (⌊y⌋ + 2)
  have hsub : ∑ n ∈ S, ζ (y - (n : ℝ)) = ∑ n ∈ S ∩ J, ζ (y - (n : ℝ)) := by
    rw [Finset.sum_subset Finset.inter_subset_left]
    intro n hn hnot
    by_contra hne
    have hlt := hζ_supp (y - (n : ℝ)) hne
    have hfl : (⌊y⌋ : ℝ) ≤ y ∧ y < (⌊y⌋ : ℝ) + 1 := ⟨Int.floor_le y, Int.lt_floor_add_one y⟩
    have hab := abs_lt.mp hlt
    have hnJ : n ∈ J := by
      refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
      · have h1 : ((⌊y⌋ - 2 : ℤ) : ℝ) < (n : ℝ) := by push_cast; linarith
        exact_mod_cast h1.le
      · have h2 : (n : ℝ) < ((⌊y⌋ + 3 : ℤ) : ℝ) := by push_cast; linarith
        have h3 : n < ⌊y⌋ + 3 := by exact_mod_cast h2
        omega
    exact hnot (Finset.mem_inter.mpr ⟨hn, hnJ⟩)
  rw [hsub, ← hζ_sum y]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun _ _ _ => (hζ_bd _).1

private lemma mem_dilatedCube3_of_close_y {H₀ : ℝ} (hH₀ : 100 ≤ H₀)
    (W₀ : Param 3) {y n : ℝ} (hyn : |y - n| < 5 / 4) :
    W₀ + y • ((0 : Space 3), (1 : ℝ)) ∈
      dilatedCube_m 3 H₀ (cubeIdxH0_m H₀ (W₀ + n • ((0 : Space 3), (1 : ℝ)))) := by
  set Wn := W₀ + n • ((0 : Space 3), (1 : ℝ))
  set Wy := W₀ + y • ((0 : Space 3), (1 : ℝ))
  set c := cubeIdxH0_m H₀ Wn
  have hH₀_pos : 0 < H₀ := by linarith
  have hWn1 : ∀ j : Fin 3, |Wn.1 j - (cubeCenter_m H₀ c).1 j| ≤ H₀ / 2 := by
    intro j
    change |Wn.1 j - (((⌊Wn.1 j / H₀⌋ : ℝ) + 1 / 2) * H₀)| ≤ H₀ / 2
    have hfl := Int.floor_le (Wn.1 j / H₀)
    have hlt := Int.lt_floor_add_one (Wn.1 j / H₀)
    have h1 : (⌊Wn.1 j / H₀⌋ : ℝ) * H₀ ≤ Wn.1 j := (le_div_iff₀ hH₀_pos).mp hfl
    have h2 : Wn.1 j < ((⌊Wn.1 j / H₀⌋ : ℝ) + 1) * H₀ := (div_lt_iff₀ hH₀_pos).mp hlt
    rw [abs_le]; constructor <;> linarith
  have hWn2 : |Wn.2 - (cubeCenter_m H₀ c).2| ≤ H₀ / 2 := by
    dsimp only [cubeCenter_m, c, cubeIdxH0_m]
    have hfl := Int.floor_le (Wn.2 / H₀)
    have hlt := Int.lt_floor_add_one (Wn.2 / H₀)
    have h1 : (⌊Wn.2 / H₀⌋ : ℝ) * H₀ ≤ Wn.2 := (le_div_iff₀ hH₀_pos).mp hfl
    have h2 : Wn.2 < ((⌊Wn.2 / H₀⌋ : ℝ) + 1) * H₀ := (div_lt_iff₀ hH₀_pos).mp hlt
    rw [abs_le]; constructor <;> linarith
  constructor
  · intro j; have heq : Wy.1 j = Wn.1 j := by simp [Wy, Wn]
    rw [heq]; linarith [hWn1 j]
  · have heq : Wy.2 - Wn.2 = y - n := by simp [Wy, Wn]
    have htri : |Wy.2 - (cubeCenter_m H₀ c).2| ≤ |Wy.2 - Wn.2| + |Wn.2 - (cubeCenter_m H₀ c).2| := by
      have : Wy.2 - (cubeCenter_m H₀ c).2 = (Wy.2 - Wn.2) + (Wn.2 - (cubeCenter_m H₀ c).2) := by ring
      rw [this]; exact abs_add_le _ _
    rw [heq] at htri; linarith [hWn2]

private lemma integrable_one_add_abs_neg4_m :
    Integrable (fun u : ℝ => (1 + |u|) ^ (-(4 : ℝ))) volume ∧
    ∫ u : ℝ, (1 + |u|) ^ (-(4 : ℝ)) ≤ 4 := by
  have hbase := integrable_rpow_neg_one_add_norm_sq (E := ℝ) (μ := volume) (r := (4 : ℝ)) (by simp)
  have hint : Integrable (fun u : ℝ => (1 + |u|) ^ (-(4 : ℝ))) volume :=
    hbase.mono' (((continuous_const.add continuous_abs).rpow_const
      (fun u => Or.inl (by show (1 : ℝ) + |u| ≠ 0; linarith [abs_nonneg u]))).aestronglyMeasurable)
      (Eventually.of_forall fun u => by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (by linarith [abs_nonneg u]) _)]
        have h1 : 1 + ‖u‖ ^ 2 ≤ (1 + |u|) ^ 2 := by rw [Real.norm_eq_abs]; nlinarith only [abs_nonneg u]
        have h2 := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < 1 + ‖u‖ ^ 2) h1 (by norm_num : (-(2 : ℝ)) ≤ 0)
        have heq1 : (1 + |u|) ^ (-(4 : ℝ)) = ((1 + |u|) ^ 2) ^ (-(2 : ℝ)) := by
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by linarith [abs_nonneg u])]; norm_num
        have heq2 : (1 + ‖u‖ ^ 2) ^ (-(4 : ℝ) / 2) = (1 + ‖u‖ ^ 2) ^ (-(2 : ℝ)) := by norm_num
        rw [heq1, heq2]; exact h2)
  refine ⟨hint, ?_⟩
  have hle_inv : ∀ u : ℝ, (1 + |u|) ^ (-(4 : ℝ)) ≤ (1 + u ^ 2)⁻¹ := by
    intro u
    have h1 : 1 + u ^ 2 ≤ (1 + |u|) ^ 2 := by nlinarith only [sq_abs u, abs_nonneg u]
    have h2 : (1 + |u|) ^ (-(4 : ℝ)) ≤ (1 + |u|) ^ (-(2 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg u]) (by norm_num)
    have h3 : (1 + |u|) ^ (-(2 : ℝ)) = ((1 + |u|) ^ 2)⁻¹ := by
      rw [Real.rpow_neg (by linarith [abs_nonneg u]), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact h2.trans (h3 ▸ inv_anti₀ (by positivity) h1)
  calc ∫ u : ℝ, (1 + |u|) ^ (-(4 : ℝ)) ≤ ∫ u : ℝ, (1 + u ^ 2)⁻¹ := integral_mono hint integrable_inv_one_add_sq hle_inv
    _ = Real.pi := integral_univ_inv_one_add_sq
    _ ≤ 4 := Real.pi_le_four

/-- Sublemma 1: Exact pointwise Taylor + convolution + partition-of-unity decomposition on `D6 × ℝ`. -/
private lemma glue3_decomp_3d
    {ι : Type*} [DecidableEq ι]
    (φ_prev φ_L2 : SchwartzMap ℝ ℂ) {δ M_φL2 : ℝ} (hM_φL2 : 1 ≤ M_φL2) (hφL2_bd : ∀ u, ‖φ_L2 u‖ ≤ M_φL2)
    (ζ : ℝ → ℝ) (hζ_cd : ContDiff ℝ (∞ : WithTop ℕ∞) ζ)
    (hζ_bd : ∀ x, 0 ≤ ζ x ∧ ζ x ≤ 1) (hζ_supp : ∀ x, ζ x ≠ 0 → |x| < 5 / 4)
    (hζ_sum : ∀ x, ∑ n ∈ Finset.Icc (⌊x⌋ - 2) (⌊x⌋ + 2), ζ (x - (n : ℝ)) = 1)
    (hconv1 : ∀ (w x : ℝ), φ_L2 (x - w) = ∫ y : ℝ, φ_L2 (x - y) * φ_prev (y - w))
    (hconv_slice : ∀ (Γ : SchwartzMap (Param 3) ℂ),
      (∀ ξ : Space 3, ∀ τ : ℝ, fourier4_m (fun w => Γ w) ξ τ ≠ 0 → ‖ξ‖ ≤ δ ∧ |τ| ≤ δ) →
      ∀ (m : ℕ) (W₀ : Param 3) (v : Fin m → Param 3) (w x : ℝ),
      (iteratedFDeriv ℝ m (fun P => Γ P) (W₀ + w • ((0 : Space 3), (1 : ℝ)))) v * φ_L2 (x - w) =
        ∫ y : ℝ, φ_L2 (x - y) * (((iteratedFDeriv ℝ m (fun P => Γ P) (W₀ + y • ((0 : Space 3), (1 : ℝ)))) v) * φ_prev (y - w)))
    {D Z_prev H₀ : ℝ} (hD : 10 ≤ D) (hZ : 0 ≤ Z_prev) (hZD : Z_prev / D ≤ 1)
    {θ e₁ e₂ : Space 3} (hθ : ‖θ‖ = 1) (he1 : ‖e₁‖ = 1) (he2 : ‖e₂‖ = 1)
    (ψ_θ : Space 3 → ℝ) (Γ_θ : SchwartzMap (Param 3) ℂ) {M_Γ : ℝ} (hM_Γ : 1 ≤ M_Γ)
    (hΓ_norm : ∀ W, ‖Γ_θ W‖ ≤ 1) (hΓ_deriv : ∀ m ≤ 5, ∀ W, ‖iteratedFDeriv ℝ m (fun P => Γ_θ P) W‖ ≤ M_Γ)
    (hΓ_supp : ∀ ξ : Space 3, ∀ τ : ℝ, fourier4_m (fun w => Γ_θ w) ξ τ ≠ 0 → ‖ξ‖ ≤ δ ∧ |τ| ≤ δ)
    (ℬ_θ : Finset CubeIdx3) (I_n : Finset ℤ)
    (A_X : Finset ι) (S_q : ι → Finset (Param 3)) (P_q : ι → Param 3) (S_X : Finset (Param 3))
    (hpart : ∀ f : Param 3 → ℂ, ∑ P ∈ S_X, f P = ∑ q ∈ A_X, ∑ P ∈ S_q q, f P)
    (hPQ_bd : ∀ q ∈ A_X, ∀ P ∈ S_q q, ‖(P - P_q q).1‖ ≤ 2 * Z_prev)
    (a : Param 3 → ℂ) (b_prev : Param 3 → Space 3 → ℂ) (hb_norm : ∀ P u, ‖b_prev P u‖ ≤ 1)
    {v : ℝ × ℝ} (hv : v ∈ D6_m) (t : ℝ) :
    let ζ_high : ℝ → ℝ := fun y => 1 - ∑ n ∈ I_n, ζ (y - (n : ℝ))
    let I_hvy : ι → Finset ℤ := fun q => I_n.filter (fun n => cubeIdxH0_m H₀ (Wq_m D θ (P_q q) (n : ℝ)) ∈ ℬ_θ)
    let I_nh : Finset (ι × ℤ) := (A_X ×ˢ I_n).filter (fun p => cubeIdxH0_m H₀ (Wq_m D θ (P_q p.1) (p.2 : ℝ)) ∉ ℬ_θ)
    (ψ_θ (capOmega_m D θ e₁ e₂ v) : ℂ) *
      ∑ P ∈ S_X, a P * b_prev P (capOmega_m D θ e₁ e₂ v) * ((1 : ℂ) - Γ_θ (chartL_m D θ P)) *
        φ_L2 (t - piProj (capOmega_m D θ e₁ e₂ v) P) =
    R_tay_m D θ e₁ e₂ φ_L2 ψ_θ Γ_θ A_X S_q P_q a b_prev v t +
    ∑ ms ∈ MS5_m,
      (T_w_m D θ e₁ e₂ φ_prev φ_L2 ψ_θ Γ_θ A_X S_q P_q a b_prev (fun _ => ζ_high) ms v t +
       T_w_m D θ e₁ e₂ φ_prev φ_L2 ψ_θ Γ_θ A_X S_q P_q a b_prev (fun q y => ∑ n ∈ I_hvy q, ζ (y - (n : ℝ))) ms v t +
       T_nh_m D θ e₁ e₂ φ_prev φ_L2 ψ_θ Γ_θ ζ S_q P_q a b_prev I_nh ms v t) := by
  intro ζ_high I_hvy I_nh
  unfold R_tay_m T_w_m T_nh_m U_p_m
  rw [hpart]
  have hint_term : ∀ q ∈ A_X, ∀ ms ∈ MS5_m, ∀ P ∈ S_q q,
      Integrable (fun y : ℝ => φ_L2 (t - piProj (capOmega_m D θ e₁ e₂ v) (P_q q) - y) *
        (vCoef_m D θ e₁ e₂ Γ_θ (P_q q) ms y * (a P * b_prev P (capOmega_m D θ e₁ e₂ v) *
          ((∏ r : Fin ms.1, deltaCoord_m D θ e₁ e₂ P (P_q q) v (ms.2 r) : ℝ) : ℂ) *
          φ_prev (y - piProj (capOmega_m D θ e₁ e₂ v) (P - P_q q))))) volume := by
    intro q hq ms hms P hP
    set wP := piProj (capOmega_m D θ e₁ e₂ v) (P - P_q q)
    have hp : Integrable (fun y : ℝ => ‖φ_prev (y - wP)‖) volume :=
      (((measurePreserving_add_right (volume : Measure ℝ) (-wP)).integrable_comp_emb
        (Homeomorph.addRight (-wP)).measurableEmbedding).mpr φ_prev.integrable.norm).congr
        (Eventually.of_forall fun y => by show ‖φ_prev (y + -wP)‖ = ‖φ_prev (y - wP)‖; rw [← sub_eq_add_neg])
    refine (hp.const_mul (M_φL2 * (2 + M_Γ) * ‖a P‖ * (30 ^ (4 : ℕ) : ℝ))).mono' ?_ (Eventually.of_forall fun y => ?_)
    · exact ((φ_L2.continuous.comp (continuous_const.sub continuous_id)).mul
        ((continuous_vCoef_m D θ e₁ e₂ Γ_θ (P_q q) ms).mul
          (continuous_const.mul (φ_prev.continuous.comp (continuous_id.sub continuous_const))))).aestronglyMeasurable
    · rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul]
      have h1 := hφL2_bd (t - piProj (capOmega_m D θ e₁ e₂ v) (P_q q) - y)
      have h2 := norm_vCoef_le_m D hθ he1 he2 hM_Γ hΓ_norm hΓ_deriv (P_q q) hms y
      have h3 := hb_norm P (capOmega_m D θ e₁ e₂ v)
      have h4 := norm_prod_deltaCoord_le_m hD hZ hZD hθ he1 he2 (hPQ_bd q hq P hP) hv hms
      have h5 : ‖a P‖ * ‖b_prev P (capOmega_m D θ e₁ e₂ v)‖ *
          ‖((∏ r : Fin ms.1, deltaCoord_m D θ e₁ e₂ P (P_q q) v (ms.2 r) : ℝ) : ℂ)‖ ≤ ‖a P‖ * (30 ^ (4 : ℕ) : ℝ) := by
        calc ‖a P‖ * ‖b_prev P _‖ * ‖_‖ ≤ ‖a P‖ * 1 * (30 ^ (4 : ℕ) : ℝ) :=
              mul_le_mul (mul_le_mul_of_nonneg_left h3 (norm_nonneg _)) h4 (norm_nonneg _) (mul_nonneg (norm_nonneg _) zero_le_one)
          _ = _ := by ring
      calc ‖φ_L2 _‖ * (‖vCoef_m D θ e₁ e₂ Γ_θ (P_q q) ms y‖ * (‖a P‖ * ‖b_prev P _‖ * ‖_‖ * ‖φ_prev (y - wP)‖)) ≤
            M_φL2 * ((2 + M_Γ) * ((‖a P‖ * (30 ^ (4 : ℕ) : ℝ)) * ‖φ_prev (y - wP)‖)) :=
          mul_le_mul h1 (mul_le_mul h2 (mul_le_mul_of_nonneg_right h5 (norm_nonneg _)) (by positivity) (by linarith))
            (by positivity) (by linarith)
        _ = _ := by ring
  have hsplit_P : ∀ q ∈ A_X, ∀ P ∈ S_q q,
      a P * b_prev P (capOmega_m D θ e₁ e₂ v) * ((1 : ℂ) - Γ_θ (chartL_m D θ P)) *
        φ_L2 (t - piProj (capOmega_m D θ e₁ e₂ v) P) =
      a P * b_prev P (capOmega_m D θ e₁ e₂ v) * rGamma_m D θ e₁ e₂ Γ_θ (P_q q) P v *
        φ_L2 (t - piProj (capOmega_m D θ e₁ e₂ v) P) +
      ∑ ms ∈ MS5_m, ∫ y : ℝ, φ_L2 (t - piProj (capOmega_m D θ e₁ e₂ v) (P_q q) - y) *
        (vCoef_m D θ e₁ e₂ Γ_θ (P_q q) ms y * (a P * b_prev P (capOmega_m D θ e₁ e₂ v) *
          ((∏ r : Fin ms.1, deltaCoord_m D θ e₁ e₂ P (P_q q) v (ms.2 r) : ℝ) : ℂ) *
          φ_prev (y - piProj (capOmega_m D θ e₁ e₂ v) (P - P_q q)))) := by
    intro q hq P hP
    have h1 : (1 : ℂ) - Γ_θ (chartL_m D θ P) = rGamma_m D θ e₁ e₂ Γ_θ (P_q q) P v +
        ∑ ms ∈ MS5_m, ((∏ r : Fin ms.1, deltaCoord_m D θ e₁ e₂ P (P_q q) v (ms.2 r) : ℝ) : ℂ) *
          vCoef_m D θ e₁ e₂ Γ_θ (P_q q) ms (piProj (capOmega_m D θ e₁ e₂ v) (P - P_q q)) := by
      unfold rGamma_m; ring
    rw [h1, mul_add, add_mul]; congr 1
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun ms hms => ?_
    set wP := piProj (capOmega_m D θ e₁ e₂ v) (P - P_q q)
    set xq := t - piProj (capOmega_m D θ e₁ e₂ v) (P_q q)
    have harg_eq : t - piProj (capOmega_m D θ e₁ e₂ v) P = xq - wP := by
      dsimp only [xq, wP, piProj]; simp only [Prod.snd_sub, Prod.fst_sub, inner_sub_left]; ring
    rw [harg_eq]
    have hconv_ms : vCoef_m D θ e₁ e₂ Γ_θ (P_q q) ms wP * φ_L2 (xq - wP) =
        ∫ y : ℝ, φ_L2 (xq - y) * (vCoef_m D θ e₁ e₂ Γ_θ (P_q q) ms y * φ_prev (y - wP)) := by
      unfold vCoef_m
      split_ifs with hm0
      · have hp : Integrable (fun y : ℝ => ‖φ_prev (y - wP)‖) volume :=
          (((measurePreserving_add_right (volume : Measure ℝ) (-wP)).integrable_comp_emb
            (Homeomorph.addRight (-wP)).measurableEmbedding).mpr φ_prev.integrable.norm).congr
            (Eventually.of_forall fun y => by show ‖φ_prev (y + -wP)‖ = ‖φ_prev (y - wP)‖; rw [← sub_eq_add_neg])
        have hi1 : Integrable (fun y : ℝ => φ_L2 (xq - y) * φ_prev (y - wP)) volume :=
          (hp.const_mul M_φL2).mono'
            ((φ_L2.continuous.comp (continuous_const.sub continuous_id)).mul
              (φ_prev.continuous.comp (continuous_id.sub continuous_const))).aestronglyMeasurable
            (Eventually.of_forall fun y => by rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hφL2_bd _) (norm_nonneg _))
        have hi2 : Integrable (fun y : ℝ => φ_L2 (xq - y) * (Γ_θ (Wq_m D θ (P_q q) y) * φ_prev (y - wP))) volume :=
          hi1.norm.mono'
            ((φ_L2.continuous.comp (continuous_const.sub continuous_id)).mul
              ((Γ_θ.continuous.comp (continuous_const.add (continuous_id.smul continuous_const))).mul
                (φ_prev.continuous.comp (continuous_id.sub continuous_const)))).aestronglyMeasurable
            (Eventually.of_forall fun y => by
              rw [norm_mul, norm_mul, norm_mul]
              exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) (hΓ_norm _)) (norm_nonneg _))
        have h0c := hconv_slice Γ_θ hΓ_supp 0 (chartL_m D θ (P_q q)) Fin.elim0 wP xq
        simp only [iteratedFDeriv_zero_apply] at h0c
        have hsub : (fun y : ℝ => φ_L2 (xq - y) * (((1 : ℂ) - Γ_θ (Wq_m D θ (P_q q) y)) * φ_prev (y - wP))) =
            fun y => φ_L2 (xq - y) * φ_prev (y - wP) - φ_L2 (xq - y) * (Γ_θ (Wq_m D θ (P_q q) y) * φ_prev (y - wP)) :=
          funext fun y => by ring
        rw [hsub, integral_sub hi1 hi2, ← hconv1 wP xq]
        unfold Wq_m; rw [← h0c]; ring
      · have hs := hconv_slice Γ_θ hΓ_supp ms.1 (chartL_m D θ (P_q q)) (fun r => basis4_m θ e₁ e₂ (ms.2 r)) wP xq
        have hrew : (fun y : ℝ => φ_L2 (xq - y) * (-(((Nat.factorial ms.1 : ℝ)⁻¹ : ℝ) : ℂ) *
            (iteratedFDeriv ℝ ms.1 (fun P => Γ_θ P) (Wq_m D θ (P_q q) y)) (fun r => basis4_m θ e₁ e₂ (ms.2 r)) * φ_prev (y - wP))) =
            fun y => (-(((Nat.factorial ms.1 : ℝ)⁻¹ : ℝ) : ℂ)) * (φ_L2 (xq - y) *
              ((iteratedFDeriv ℝ ms.1 (fun P => Γ_θ P) (Wq_m D θ (P_q q) y)) (fun r => basis4_m θ e₁ e₂ (ms.2 r)) * φ_prev (y - wP))) :=
          funext fun y => by ring
        rw [hrew, integral_const_mul]
        unfold Wq_m; rw [← hs]; ring
    let cP : ℂ := a P * b_prev P (capOmega_m D θ e₁ e₂ v) * ((∏ r : Fin ms.1, deltaCoord_m D θ e₁ e₂ P (P_q q) v (ms.2 r) : ℝ) : ℂ)
    have hpull : (∫ y : ℝ, φ_L2 (xq - y) * (vCoef_m D θ e₁ e₂ Γ_θ (P_q q) ms y * (cP * φ_prev (y - wP)))) =
        cP * ∫ y : ℝ, φ_L2 (xq - y) * (vCoef_m D θ e₁ e₂ Γ_θ (P_q q) ms y * φ_prev (y - wP)) := by
      rw [← integral_const_mul]; refine integral_congr_ae (Eventually.of_forall fun y => by ring)
    change a P * b_prev P (capOmega_m D θ e₁ e₂ v) *
        (((∏ r : Fin ms.1, deltaCoord_m D θ e₁ e₂ P (P_q q) v (ms.2 r) : ℝ) : ℂ) * vCoef_m D θ e₁ e₂ Γ_θ (P_q q) ms wP) * φ_L2 (xq - wP) =
        ∫ y : ℝ, φ_L2 (xq - y) * (vCoef_m D θ e₁ e₂ Γ_θ (P_q q) ms y * (cP * φ_prev (y - wP)))
    rw [hpull, ← hconv_ms]; dsimp only [cP]; ring
  have hsum_q : ∀ q ∈ A_X,
      ∑ P ∈ S_q q, a P * b_prev P (capOmega_m D θ e₁ e₂ v) * ((1 : ℂ) - Γ_θ (chartL_m D θ P)) *
        φ_L2 (t - piProj (capOmega_m D θ e₁ e₂ v) P) =
      (∑ P ∈ S_q q, a P * b_prev P (capOmega_m D θ e₁ e₂ v) * rGamma_m D θ e₁ e₂ Γ_θ (P_q q) P v *
        φ_L2 (t - piProj (capOmega_m D θ e₁ e₂ v) P)) +
      ∑ ms ∈ MS5_m, ∫ y : ℝ, φ_L2 (t - piProj (capOmega_m D θ e₁ e₂ v) (P_q q) - y) *
        (vCoef_m D θ e₁ e₂ Γ_θ (P_q q) ms y * hQm_m D θ e₁ e₂ φ_prev a b_prev (S_q q) (P_q q) ms v y) := by
    intro q hq
    rw [Finset.sum_congr rfl (hsplit_P q hq), Finset.sum_add_distrib, Finset.sum_comm]; congr 1
    refine Finset.sum_congr rfl fun ms hms => ?_
    rw [← (integral_finset_sum_m (S_q q) _ (hint_term q hq ms hms)).2]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only; unfold hQm_m; rw [Finset.mul_sum, Finset.mul_sum]
  rw [Finset.sum_congr rfl hsum_q, Finset.sum_add_distrib, mul_add]
  congr 1
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ms hms => ?_
  let I_nh_q : ι → Finset ℤ := fun q => I_n.filter (fun n => cubeIdxH0_m H₀ (Wq_m D θ (P_q q) (n : ℝ)) ∉ ℬ_θ)
  have hζ_cont_sum : ∀ S : Finset ℤ, Continuous (fun y : ℝ => ∑ n ∈ S, ζ (y - (n : ℝ))) := fun S => by
    induction S using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert n S hn ih => simp_rw [Finset.sum_insert hn]; exact (hζ_cd.continuous.comp (continuous_id.sub continuous_const)).add ih
  have hsplit_q : ∀ q ∈ A_X,
      (ψ_θ (capOmega_m D θ e₁ e₂ v) : ℂ) *
        (∫ y : ℝ, φ_L2 (t - piProj (capOmega_m D θ e₁ e₂ v) (P_q q) - y) *
          (vCoef_m D θ e₁ e₂ Γ_θ (P_q q) ms y * hQm_m D θ e₁ e₂ φ_prev a b_prev (S_q q) (P_q q) ms v y)) =
      ((ψ_θ (capOmega_m D θ e₁ e₂ v) : ℂ) *
        (∫ y : ℝ, φ_L2 (t - piProj (capOmega_m D θ e₁ e₂ v) (P_q q) - y) *
          (vCoef_m D θ e₁ e₂ Γ_θ (P_q q) ms y * (ζ_high y : ℂ) * hQm_m D θ e₁ e₂ φ_prev a b_prev (S_q q) (P_q q) ms v y)) +
      (ψ_θ (capOmega_m D θ e₁ e₂ v) : ℂ) *
        (∫ y : ℝ, φ_L2 (t - piProj (capOmega_m D θ e₁ e₂ v) (P_q q) - y) *
          (vCoef_m D θ e₁ e₂ Γ_θ (P_q q) ms y * ((∑ n ∈ I_hvy q, ζ (y - (n : ℝ)) : ℝ) : ℂ) *
            hQm_m D θ e₁ e₂ φ_prev a b_prev (S_q q) (P_q q) ms v y))) +
      ∑ n ∈ I_nh_q q, ∫ y : ℝ, φ_L2 (t - piProj (capOmega_m D θ e₁ e₂ v) (P_q q + ((0 : Space 3), (n : ℝ))) - y) *
        ((ψ_θ (capOmega_m D θ e₁ e₂ v) : ℂ) * vCoef_m D θ e₁ e₂ Γ_θ (P_q q) ms ((n : ℝ) + y) * (ζ y : ℂ) *
          hQm_m D θ e₁ e₂ φ_prev a b_prev (S_q q) (P_q q) ms v ((n : ℝ) + y)) := by
    intro q hq
    have hbase : Integrable (fun y : ℝ => φ_L2 (t - piProj (capOmega_m D θ e₁ e₂ v) (P_q q) - y) *
        (vCoef_m D θ e₁ e₂ Γ_θ (P_q q) ms y * hQm_m D θ e₁ e₂ φ_prev a b_prev (S_q q) (P_q q) ms v y)) volume := by
      have hrew : (fun y : ℝ => φ_L2 (t - piProj (capOmega_m D θ e₁ e₂ v) (P_q q) - y) *
          (vCoef_m D θ e₁ e₂ Γ_θ (P_q q) ms y * hQm_m D θ e₁ e₂ φ_prev a b_prev (S_q q) (P_q q) ms v y)) =
          fun y => ∑ P ∈ S_q q, φ_L2 (t - piProj (capOmega_m D θ e₁ e₂ v) (P_q q) - y) *
            (vCoef_m D θ e₁ e₂ Γ_θ (P_q q) ms y * (a P * b_prev P (capOmega_m D θ e₁ e₂ v) *
              ((∏ r : Fin ms.1, deltaCoord_m D θ e₁ e₂ P (P_q q) v (ms.2 r) : ℝ) : ℂ) *
              φ_prev (y - piProj (capOmega_m D θ e₁ e₂ v) (P - P_q q)))) := by
        funext y; unfold hQm_m; rw [Finset.mul_sum, Finset.mul_sum]
      rw [hrew]; exact (integral_finset_sum_m (S_q q) _ (hint_term q hq ms hms)).1
    have hmult_int : ∀ (w : ℝ → ℝ), Continuous w → (∀ y, |w y| ≤ 1) →
        Integrable (fun y : ℝ => φ_L2 (t - piProj (capOmega_m D θ e₁ e₂ v) (P_q q) - y) *
          (vCoef_m D θ e₁ e₂ Γ_θ (P_q q) ms y * (w y : ℂ) * hQm_m D θ e₁ e₂ φ_prev a b_prev (S_q q) (P_q q) ms v y)) volume := by
      intro w hw hw1
      refine hbase.norm.mono' ?_ (Eventually.of_forall fun y => ?_)
      · have heq : (fun y : ℝ => φ_L2 (t - piProj (capOmega_m D θ e₁ e₂ v) (P_q q) - y) *
            (vCoef_m D θ e₁ e₂ Γ_θ (P_q q) ms y * (w y : ℂ) * hQm_m D θ e₁ e₂ φ_prev a b_prev (S_q q) (P_q q) ms v y)) =
          fun y => (w y : ℂ) * (φ_L2 (t - piProj (capOmega_m D θ e₁ e₂ v) (P_q q) - y) *
            (vCoef_m D θ e₁ e₂ Γ_θ (P_q q) ms y * hQm_m D θ e₁ e₂ φ_prev a b_prev (S_q q) (P_q q) ms v y)) := funext fun y => by ring
        rw [heq]; exact (Complex.continuous_ofReal.comp hw).aestronglyMeasurable.mul hbase.aestronglyMeasurable
      · have heq : φ_L2 (t - piProj (capOmega_m D θ e₁ e₂ v) (P_q q) - y) *
            (vCoef_m D θ e₁ e₂ Γ_θ (P_q q) ms y * (w y : ℂ) * hQm_m D θ e₁ e₂ φ_prev a b_prev (S_q q) (P_q q) ms v y) =
            (w y : ℂ) * (φ_L2 (t - piProj (capOmega_m D θ e₁ e₂ v) (P_q q) - y) *
              (vCoef_m D θ e₁ e₂ Γ_θ (P_q q) ms y * hQm_m D θ e₁ e₂ φ_prev a b_prev (S_q q) (P_q q) ms v y)) := by ring
        rw [heq, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_of_le_one_left (norm_nonneg _) (hw1 y)
    have hi1 := hmult_int ζ_high (continuous_const.sub (hζ_cont_sum I_n)) fun y => by
      have hb := sum_zeta_subset_le_one ζ hζ_bd hζ_supp hζ_sum I_n y
      dsimp only [ζ_high]; rw [abs_le]; constructor <;> linarith
    have hi2 := hmult_int (fun y => ∑ n ∈ I_hvy q, ζ (y - (n : ℝ))) (hζ_cont_sum (I_hvy q)) fun y => by
      have hb := sum_zeta_subset_le_one ζ hζ_bd hζ_supp hζ_sum (I_hvy q) y
      rw [abs_of_nonneg hb.1]; exact hb.2
    have hi3 := integral_finset_sum_m (I_nh_q q) (fun n y =>
        φ_L2 (t - piProj (capOmega_m D θ e₁ e₂ v) (P_q q) - y) *
          (vCoef_m D θ e₁ e₂ Γ_θ (P_q q) ms y * (ζ (y - (n : ℝ)) : ℂ) * hQm_m D θ e₁ e₂ φ_prev a b_prev (S_q q) (P_q q) ms v y))
      (fun n _ => hmult_int (fun y => ζ (y - (n : ℝ))) (hζ_cd.continuous.comp (continuous_id.sub continuous_const)) fun y => by
        rw [abs_of_nonneg (hζ_bd _).1]; exact (hζ_bd _).2)
    have hpart1 : ∀ y : ℝ, ζ_high y + (∑ n ∈ I_hvy q, ζ (y - (n : ℝ))) + (∑ n ∈ I_nh_q q, ζ (y - (n : ℝ))) = 1 := by
      intro y; dsimp only [ζ_high, I_hvy, I_nh_q]
      have hfp := Finset.sum_filter_add_sum_filter_not I_n (fun n => cubeIdxH0_m H₀ (Wq_m D θ (P_q q) (n : ℝ)) ∈ ℬ_θ) (fun n => ζ (y - (n : ℝ)))
      linarith
    have hfun_eq : (fun y : ℝ => φ_L2 (t - piProj (capOmega_m D θ e₁ e₂ v) (P_q q) - y) *
          (vCoef_m D θ e₁ e₂ Γ_θ (P_q q) ms y * hQm_m D θ e₁ e₂ φ_prev a b_prev (S_q q) (P_q q) ms v y)) =
        fun y => (φ_L2 (t - piProj (capOmega_m D θ e₁ e₂ v) (P_q q) - y) *
          (vCoef_m D θ e₁ e₂ Γ_θ (P_q q) ms y * (ζ_high y : ℂ) * hQm_m D θ e₁ e₂ φ_prev a b_prev (S_q q) (P_q q) ms v y) +
        φ_L2 (t - piProj (capOmega_m D θ e₁ e₂ v) (P_q q) - y) *
          (vCoef_m D θ e₁ e₂ Γ_θ (P_q q) ms y * ((∑ n ∈ I_hvy q, ζ (y - (n : ℝ)) : ℝ) : ℂ) *
            hQm_m D θ e₁ e₂ φ_prev a b_prev (S_q q) (P_q q) ms v y)) +
        ∑ n ∈ I_nh_q q, φ_L2 (t - piProj (capOmega_m D θ e₁ e₂ v) (P_q q) - y) *
          (vCoef_m D θ e₁ e₂ Γ_θ (P_q q) ms y * (ζ (y - (n : ℝ)) : ℂ) * hQm_m D θ e₁ e₂ φ_prev a b_prev (S_q q) (P_q q) ms v y) := by
      funext y
      have hsum_c : ∑ n ∈ I_nh_q q, φ_L2 (t - piProj (capOmega_m D θ e₁ e₂ v) (P_q q) - y) *
          (vCoef_m D θ e₁ e₂ Γ_θ (P_q q) ms y * (ζ (y - (n : ℝ)) : ℂ) * hQm_m D θ e₁ e₂ φ_prev a b_prev (S_q q) (P_q q) ms v y) =
          φ_L2 (t - piProj (capOmega_m D θ e₁ e₂ v) (P_q q) - y) *
            (vCoef_m D θ e₁ e₂ Γ_θ (P_q q) ms y * ((∑ n ∈ I_nh_q q, ζ (y - (n : ℝ)) : ℝ) : ℂ) *
              hQm_m D θ e₁ e₂ φ_prev a b_prev (S_q q) (P_q q) ms v y) := by
        rw [Complex.ofReal_sum, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum]
      rw [hsum_c]
      have h1c : ((ζ_high y : ℂ) + ((∑ n ∈ I_hvy q, ζ (y - (n : ℝ)) : ℝ) : ℂ) + ((∑ n ∈ I_nh_q q, ζ (y - (n : ℝ)) : ℝ) : ℂ)) = 1 := by
        rw [← Complex.ofReal_add, ← Complex.ofReal_add, hpart1 y, Complex.ofReal_one]
      calc φ_L2 _ * (vCoef_m D θ e₁ e₂ Γ_θ (P_q q) ms y * hQm_m D θ e₁ e₂ φ_prev a b_prev (S_q q) (P_q q) ms v y) =
            φ_L2 _ * (vCoef_m D θ e₁ e₂ Γ_θ (P_q q) ms y * (((ζ_high y : ℂ) + ((∑ n ∈ I_hvy q, ζ (y - (n : ℝ)) : ℝ) : ℂ) +
              ((∑ n ∈ I_nh_q q, ζ (y - (n : ℝ)) : ℝ) : ℂ))) * hQm_m D θ e₁ e₂ φ_prev a b_prev (S_q q) (P_q q) ms v y) := by rw [h1c, mul_one]
        _ = _ := by ring
    have hi12 : Integrable (fun y : ℝ =>
        φ_L2 (t - piProj (capOmega_m D θ e₁ e₂ v) (P_q q) - y) *
          (vCoef_m D θ e₁ e₂ Γ_θ (P_q q) ms y * (ζ_high y : ℂ) * hQm_m D θ e₁ e₂ φ_prev a b_prev (S_q q) (P_q q) ms v y) +
        φ_L2 (t - piProj (capOmega_m D θ e₁ e₂ v) (P_q q) - y) *
          (vCoef_m D θ e₁ e₂ Γ_θ (P_q q) ms y * ((∑ n ∈ I_hvy q, ζ (y - (n : ℝ)) : ℝ) : ℂ) *
            hQm_m D θ e₁ e₂ φ_prev a b_prev (S_q q) (P_q q) ms v y)) volume := hi1.add hi2
    rw [hfun_eq, integral_add hi12 hi3.1, integral_add hi1 hi2, hi3.2, mul_add, mul_add, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [← integral_const_mul]
    have hmp := (measurePreserving_add_left (volume : Measure ℝ) (n : ℝ)).integral_comp
      (Homeomorph.addLeft (n : ℝ)).measurableEmbedding
      (fun y : ℝ => (ψ_θ (capOmega_m D θ e₁ e₂ v) : ℂ) *
        (φ_L2 (t - piProj (capOmega_m D θ e₁ e₂ v) (P_q q) - y) *
          (vCoef_m D θ e₁ e₂ Γ_θ (P_q q) ms y * (ζ (y - (n : ℝ)) : ℂ) * hQm_m D θ e₁ e₂ φ_prev a b_prev (S_q q) (P_q q) ms v y)))
    rw [← hmp]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only
    have hpi_sh : piProj (capOmega_m D θ e₁ e₂ v) (P_q q + ((0 : Space 3), (n : ℝ))) =
        piProj (capOmega_m D θ e₁ e₂ v) (P_q q) + (n : ℝ) := by unfold piProj; simp; ring
    have h1 : t - piProj (capOmega_m D θ e₁ e₂ v) (P_q q) - ((n : ℝ) + y) =
        t - piProj (capOmega_m D θ e₁ e₂ v) (P_q q + ((0 : Space 3), (n : ℝ))) - y := by rw [hpi_sh]; ring
    have h2 : (n : ℝ) + y - (n : ℝ) = y := by ring
    rw [h1, h2]; ring
  rw [Finset.mul_sum, Finset.sum_congr rfl hsplit_q, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum]
  congr 1
  dsimp only [I_nh, I_nh_q]
  rw [Finset.sum_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun q _ => by rw [Finset.sum_filter]

/-- Sublemma 2: `L^2(D6 × ℝ)` bound for the 5th-order Taylor remainder `R_tay`. -/
private lemma glue3_rtay_l2_3d
    {ι : Type*} [DecidableEq ι]
    (φ_L2 : SchwartzMap ℝ ℂ) (hφL2_sq : Integrable (fun u : ℝ => ‖φ_L2 u‖ ^ 2) volume)
    (htaylor5 : ∀ {f : Param 3 → ℂ}, ContDiff ℝ (∞ : WithTop ℕ∞) f →
      ∀ (W₀ H : Param 3) (c : Fin 4 → ℝ) (E : Fin 4 → Param 3),
        H = ∑ i : Fin 4, c i • E i →
        ∀ {M5 : ℝ}, 0 ≤ M5 → (∀ t ∈ Set.Icc (0 : ℝ) 1, ‖iteratedFDeriv ℝ 5 f (W₀ + t • H)‖ ≤ M5) →
        ‖f (W₀ + H) - ∑ m ∈ Finset.range 5, (((Nat.factorial m : ℝ)⁻¹ : ℝ) : ℂ) *
            ∑ σ : Fin m → Fin 4, ((∏ r : Fin m, c (σ r) : ℝ) : ℂ) *
              (iteratedFDeriv ℝ m f W₀) (fun r => E (σ r))‖ ≤ M5 * ‖H‖ ^ 5)
    {B : ℕ} (hB : 10 ≤ B) {V Z_prev : ℝ} (hV : 2 ≤ V) (hZ : 1 ≤ Z_prev)
    {θ e₁ e₂ : Space 3} (hθ : ‖θ‖ = 1) (he1 : ‖e₁‖ = 1) (he2 : ‖e₂‖ = 1)
    (hframe : ∀ y : Space 3, y = inner ℝ y θ • θ + inner ℝ y e₁ • e₁ + inner ℝ y e₂ • e₂)
    (hpiProj_eq : ∀ {v : ℝ × ℝ}, v.1 ^ 2 + v.2 ^ 2 ≤ 9 → ∀ P : Param 3,
      piProj (capOmega_m ((V * Z_prev) ^ B) θ e₁ e₂ v) P =
        (chartL_m ((V * Z_prev) ^ B) θ P).2 + v.1 * inner ℝ (chartL_m ((V * Z_prev) ^ B) θ P).1 e₁ +
        v.2 * inner ℝ (chartL_m ((V * Z_prev) ^ B) θ P).1 e₂ - inner ℝ (chartL_m ((V * Z_prev) ^ B) θ P).1 θ * kappaD_m ((V * Z_prev) ^ B) v)
    (ψ_θ : Space 3 → ℝ) (hψ_cd : ContDiff ℝ (∞ : WithTop ℕ∞) ψ_θ) (hψ_bd : ∀ u, 0 ≤ ψ_θ u ∧ ψ_θ u ≤ 1)
    (Γ_θ : SchwartzMap (Param 3) ℂ) {M_Γ : ℝ} (hM_Γ : 1 ≤ M_Γ) (hΓ5 : ∀ W, ‖iteratedFDeriv ℝ 5 (fun P => Γ_θ P) W‖ ≤ M_Γ)
    (A_X : Finset ι) (S_q : ι → Finset (Param 3)) (P_q : ι → Param 3) (S_X : Finset (Param 3))
    (hSX_card : (S_X.card : ℝ) ≤ 256 * (((V * Z_prev) ^ B) ^ (2 : ℕ)) ^ 4)
    (hSq_sub : ∀ q ∈ A_X, S_q q ⊆ S_X) (hSq_sum : ∑ q ∈ A_X, (S_q q).card ≤ S_X.card)
    (hPQ1 : ∀ q ∈ A_X, ∀ P ∈ S_q q, ‖(P - P_q q).1‖ ≤ 2 * Z_prev)
    (a : Param 3 → ℂ) (b_prev : Param 3 → Space 3 → ℂ)
    (ha : ∀ P ∈ S_X, ‖a P‖ ≤ 1) (hb_cont : ∀ P, Continuous (b_prev P)) (hb_norm : ∀ P u, ‖b_prev P u‖ ≤ 1) :
    let D_next := (V * Z_prev) ^ B
    Integrable (fun p : (ℝ × ℝ) × ℝ => ‖R_tay_m D_next θ e₁ e₂ φ_L2 ψ_θ Γ_θ A_X S_q P_q a b_prev p.1 p.2‖ ^ 2) ((volume.restrict D6_m).prod volume) ∧
    ∫ p : (ℝ × ℝ) × ℝ, ‖R_tay_m D_next θ e₁ e₂ φ_L2 ψ_θ Γ_θ A_X S_q P_q a b_prev p.1 p.2‖ ^ 2 ∂((volume.restrict D6_m).prod volume) ≤
      (36 * (∫ s : ℝ, ‖φ_L2 s‖ ^ 2) * M_Γ ^ 2 * (30 ^ (10 : ℕ) : ℝ) * 256) * (1 / V ^ (12 : ℕ)) * (S_X.card : ℝ) := by
  intro D_next
  set R_tay := R_tay_m D_next θ e₁ e₂ φ_L2 ψ_θ Γ_θ A_X S_q P_q a b_prev
  have hD_ge10 : 10 ≤ D_next := by
    dsimp only [D_next]
    have h1 : (2 : ℝ) ^ 10 ≤ (V * Z_prev) ^ B :=
      (pow_le_pow_right₀ (by norm_num) hB).trans (pow_le_pow_left₀ (by norm_num) (by nlinarith only [hV, hZ]) B)
    norm_num at h1; linarith
  have hD_pos : 0 < D_next := by linarith
  let I_φ2 : ℝ := ∫ s : ℝ, ‖φ_L2 s‖ ^ 2
  have hI_φ2_nn : 0 ≤ I_φ2 := integral_nonneg fun _ => sq_nonneg _
  let M_tay : ℝ := M_Γ * (30 * (Z_prev / D_next)) ^ 5
  have hM_tay_nn : 0 ≤ M_tay :=
    mul_nonneg (by linarith) (pow_nonneg (mul_nonneg (by norm_num) (div_nonneg (by linarith) hD_pos.le)) 5)
  have hRtay_cont : Continuous (fun p : (ℝ × ℝ) × ℝ => ‖R_tay p.1 p.2‖ ^ 2) := by
    have hr_c : ∀ q P, Continuous (fun v : ℝ × ℝ => rGamma_m D_next θ e₁ e₂ Γ_θ (P_q q) P v) := by
      intro q P; unfold rGamma_m
      refine continuous_const.sub (continuous_finset_sum_m MS5_m _ fun ms _ => ?_)
      have hpi : Continuous (fun v : ℝ × ℝ => piProj (capOmega_m D_next θ e₁ e₂ v) (P - P_q q)) := by
        unfold piProj; exact continuous_const.add ((innerSL ℝ (P - P_q q).1).continuous.comp (continuous_capOmega_m D_next θ e₁ e₂))
      exact (continuous_prod_delta_m D_next θ e₁ e₂ P (P_q q) ms).mul ((continuous_vCoef_m D_next θ e₁ e₂ Γ_θ (P_q q) ms).comp hpi)
    dsimp only [R_tay]; unfold R_tay_m
    refine ((Complex.continuous_ofReal.comp (hψ_cd.continuous.comp ((continuous_capOmega_m D_next θ e₁ e₂).comp continuous_fst))).mul
      (continuous_finset_sum_m A_X _ fun q _ => continuous_finset_sum_m (S_q q) _ fun P _ => ?_)).norm.pow 2
    have hpi : Continuous (fun p : (ℝ × ℝ) × ℝ => p.2 - piProj (capOmega_m D_next θ e₁ e₂ p.1) P) := by
      unfold piProj; exact continuous_snd.sub (continuous_const.add ((innerSL ℝ P.1).continuous.comp ((continuous_capOmega_m D_next θ e₁ e₂).comp continuous_fst)))
    exact (((continuous_const.mul ((hb_cont P).comp ((continuous_capOmega_m D_next θ e₁ e₂).comp continuous_fst))).mul
      ((hr_c q P).comp continuous_fst)).mul (φ_L2.continuous.comp hpi))
  have hsigma_card : ((A_X.sigma S_q).card : ℝ) ≤ (S_X.card : ℝ) := by
    rw [Finset.card_sigma]; exact_mod_cast hSq_sum
  have hRtay_fiber : ∀ v ∈ D6_m,
      Integrable (fun t : ℝ => ‖R_tay v t‖ ^ 2) volume ∧
      ∫ t : ℝ, ‖R_tay v t‖ ^ 2 ≤ (S_X.card : ℝ) ^ 2 * M_tay ^ 2 * I_φ2 := by
    intro v hv
    have hpt : ∀ t : ℝ, ‖R_tay v t‖ ^ 2 ≤
        ((A_X.sigma S_q).card : ℝ) * ∑ p ∈ A_X.sigma S_q, M_tay ^ 2 * ‖φ_L2 (t - piProj (capOmega_m D_next θ e₁ e₂ v) p.2)‖ ^ 2 := by
      intro t
      have hrew : R_tay v t = (ψ_θ (capOmega_m D_next θ e₁ e₂ v) : ℂ) *
          ∑ p ∈ A_X.sigma S_q, a p.2 * b_prev p.2 (capOmega_m D_next θ e₁ e₂ v) *
            rGamma_m D_next θ e₁ e₂ Γ_θ (P_q p.1) p.2 v * φ_L2 (t - piProj (capOmega_m D_next θ e₁ e₂ v) p.2) := by
        dsimp only [R_tay]; unfold R_tay_m; rw [Finset.sum_sigma]
      rw [hrew, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hψ_bd _).1, mul_pow]
      have hψ1 : (ψ_θ (capOmega_m D_next θ e₁ e₂ v)) ^ 2 ≤ 1 := pow_le_one₀ (hψ_bd _).1 (hψ_bd _).2
      refine (mul_le_of_le_one_left (sq_nonneg _) hψ1).trans ((norm_sum_sq_le_card_m _ _).trans ?_)
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p hp => ?_) (Nat.cast_nonneg _)
      obtain ⟨hq, hP⟩ := Finset.mem_sigma.mp hp
      rw [norm_mul, norm_mul, norm_mul, mul_pow, mul_pow, mul_pow]
      have h1 : ‖a p.2‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) (ha p.2 (hSq_sub p.1 hq hP))
      have h2 : ‖b_prev p.2 (capOmega_m D_next θ e₁ e₂ v)‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) (hb_norm p.2 _)
      have h3 : ‖rGamma_m D_next θ e₁ e₂ Γ_θ (P_q p.1) p.2 v‖ ^ 2 ≤ M_tay ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_rGamma_le_m hD_ge10 (by linarith) hθ he1 he2 hframe hpiProj_eq htaylor5 hM_Γ hΓ5 (hPQ1 p.1 hq p.2 hP) hv) 2
      have h12 : ‖a p.2‖ ^ 2 * ‖b_prev p.2 (capOmega_m D_next θ e₁ e₂ v)‖ ^ 2 * ‖rGamma_m D_next θ e₁ e₂ Γ_θ (P_q p.1) p.2 v‖ ^ 2 ≤ M_tay ^ 2 := by
        calc _ ≤ 1 * 1 * M_tay ^ 2 := mul_le_mul (mul_le_mul h1 h2 (sq_nonneg _) zero_le_one) h3 (sq_nonneg _) (by norm_num)
          _ = M_tay ^ 2 := by ring
      exact mul_le_mul_of_nonneg_right h12 (sq_nonneg _)
    have hterm : ∀ p ∈ A_X.sigma S_q,
        Integrable (fun t : ℝ => M_tay ^ 2 * ‖φ_L2 (t - piProj (capOmega_m D_next θ e₁ e₂ v) p.2)‖ ^ 2) volume ∧
        ∫ t : ℝ, M_tay ^ 2 * ‖φ_L2 (t - piProj (capOmega_m D_next θ e₁ e₂ v) p.2)‖ ^ 2 = M_tay ^ 2 * I_φ2 := by
      intro p _; set sP := piProj (capOmega_m D_next θ e₁ e₂ v) p.2
      have hmp := measurePreserving_add_right (volume : Measure ℝ) (-sP)
      have hsh : Integrable (fun t : ℝ => ‖φ_L2 (t - sP)‖ ^ 2) volume :=
        ((hmp.integrable_comp_emb (Homeomorph.addRight (-sP)).measurableEmbedding).mpr hφL2_sq).congr
          (Eventually.of_forall fun t => by show ‖φ_L2 (t + -sP)‖ ^ 2 = ‖φ_L2 (t - sP)‖ ^ 2; rw [← sub_eq_add_neg])
      have hval : ∫ t : ℝ, ‖φ_L2 (t - sP)‖ ^ 2 = I_φ2 := by
        have := hmp.integral_comp (Homeomorph.addRight (-sP)).measurableEmbedding (fun u => ‖φ_L2 u‖ ^ 2)
        simpa [sub_eq_add_neg] using this
      exact ⟨hsh.const_mul _, by rw [integral_const_mul, hval]⟩
    obtain ⟨hsum_int, hsum_eq⟩ := integral_finset_sum_m (A_X.sigma S_q) _ fun p hp => (hterm p hp).1
    have hfib_int : Integrable (fun t : ℝ => ‖R_tay v t‖ ^ 2) volume :=
      (hsum_int.const_mul _).mono' (hRtay_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
        (Eventually.of_forall fun t => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt t)
    refine ⟨hfib_int, ?_⟩
    calc ∫ t : ℝ, ‖R_tay v t‖ ^ 2 ≤
          ∫ t : ℝ, ((A_X.sigma S_q).card : ℝ) * ∑ p ∈ A_X.sigma S_q, M_tay ^ 2 * ‖φ_L2 (t - piProj (capOmega_m D_next θ e₁ e₂ v) p.2)‖ ^ 2 :=
        integral_mono hfib_int (hsum_int.const_mul _) hpt
      _ = ((A_X.sigma S_q).card : ℝ) * ∑ p ∈ A_X.sigma S_q, ∫ t : ℝ, M_tay ^ 2 * ‖φ_L2 (t - piProj (capOmega_m D_next θ e₁ e₂ v) p.2)‖ ^ 2 := by
        rw [integral_const_mul, hsum_eq]
      _ = ((A_X.sigma S_q).card : ℝ) ^ 2 * (M_tay ^ 2 * I_φ2) := by
        rw [Finset.sum_congr rfl fun p hp => (hterm p hp).2, Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ (S_X.card : ℝ) ^ 2 * (M_tay ^ 2 * I_φ2) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hsigma_card 2) (by positivity)
      _ = (S_X.card : ℝ) ^ 2 * M_tay ^ 2 * I_φ2 := by ring
  have hRtay_int : Integrable (fun p : (ℝ × ℝ) × ℝ => ‖R_tay p.1 p.2‖ ^ 2) ((volume.restrict D6_m).prod volume) := by
    rw [integrable_prod_iff hRtay_cont.aestronglyMeasurable]
    refine ⟨(ae_restrict_iff' D6_meas_m).mpr (Eventually.of_forall fun v hv => (hRtay_fiber v hv).1), ?_⟩
    refine (integrableOn_const D6_fin_m : Integrable (fun _ : ℝ × ℝ => (S_X.card : ℝ) ^ 2 * M_tay ^ 2 * I_φ2) (volume.restrict D6_m)).mono'
      hRtay_cont.aestronglyMeasurable.norm.integral_prod_right'
      ((ae_restrict_iff' D6_meas_m).mpr (Eventually.of_forall fun v hv => by
        rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
        simp_rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact (hRtay_fiber v hv).2))
  have hscale_tay : (S_X.card : ℝ) * (Z_prev / D_next) ^ 10 ≤ 256 * (1 / V ^ (12 : ℕ)) := by
    have h1 : (S_X.card : ℝ) * (Z_prev / D_next) ^ 10 ≤ (256 * (D_next ^ (2 : ℕ)) ^ 4) * (Z_prev / D_next) ^ 10 :=
      mul_le_mul_of_nonneg_right hSX_card (by positivity)
    have h2 : (256 * (D_next ^ (2 : ℕ)) ^ 4) * (Z_prev / D_next) ^ 10 = 256 * (Z_prev ^ 10 / D_next ^ 2) := by
      field_simp [hD_pos.ne']
    have h3 : Z_prev ^ 10 / D_next ^ 2 ≤ 1 / V ^ (12 : ℕ) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      dsimp only [D_next]; rw [← pow_mul, mul_pow]
      have hVpow : V ^ (12 : ℕ) ≤ V ^ (B * 2) := pow_le_pow_right₀ (by linarith) (by omega)
      have hZpow : Z_prev ^ 10 ≤ Z_prev ^ (B * 2) := pow_le_pow_right₀ hZ (by omega)
      calc Z_prev ^ 10 * V ^ (12 : ℕ) ≤ Z_prev ^ (B * 2) * V ^ (B * 2) := mul_le_mul hZpow hVpow (by positivity) (by positivity)
        _ = V ^ (B * 2) * Z_prev ^ (B * 2) := mul_comm _ _
    linarith
  refine ⟨hRtay_int, ?_⟩
  rw [integral_prod _ hRtay_int]
  calc ∫ v in D6_m, ∫ t : ℝ, ‖R_tay v t‖ ^ 2 ≤ ∫ _v in D6_m, ((S_X.card : ℝ) ^ 2 * M_tay ^ 2 * I_φ2) :=
        setIntegral_mono_on hRtay_int.integral_prod_left (integrableOn_const D6_fin_m) D6_meas_m fun v hv => (hRtay_fiber v hv).2
    _ = (volume : Measure (ℝ × ℝ)).real D6_m * ((S_X.card : ℝ) ^ 2 * M_tay ^ 2 * I_φ2) := by rw [setIntegral_const, smul_eq_mul]
    _ ≤ 36 * ((S_X.card : ℝ) ^ 2 * M_tay ^ 2 * I_φ2) := mul_le_mul_of_nonneg_right D6_real_le_36_m (by positivity)
    _ = (36 * I_φ2 * M_Γ ^ 2 * (30 ^ (10 : ℕ) : ℝ)) * ((S_X.card : ℝ) * (Z_prev / D_next) ^ 10) * (S_X.card : ℝ) := by
        dsimp only [M_tay]; ring
    _ ≤ (36 * I_φ2 * M_Γ ^ 2 * (30 ^ (10 : ℕ) : ℝ)) * (256 * (1 / V ^ (12 : ℕ))) * (S_X.card : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hscale_tay (by positivity)) (Nat.cast_nonneg _)
    _ = _ := by ring

/-- Sublemma 3a: Joint continuity on `D6 × ℝ` for any bounded weight `w` multiplied into `vCoef * hQm`. -/
private lemma glue3_conv_cont_D6_3d
    (φ_prev φ_L2 : SchwartzMap ℝ ℂ) {M_φp M_φL2 : ℝ} (hM_φp : 1 ≤ M_φp) (hM_φL2 : 1 ≤ M_φL2)
    (hφp_dec : ∀ u, ‖φ_prev u‖ ≤ M_φp * (1 + |u|) ^ (-(12 : ℝ))) (hφL2_bd : ∀ u, ‖φ_L2 u‖ ≤ M_φL2)
    {D Z_prev : ℝ} (hD : 10 ≤ D) (hZ : 0 ≤ Z_prev) (hZD : Z_prev / D ≤ 1)
    {θ e₁ e₂ : Space 3} (hθ : ‖θ‖ = 1) (he1 : ‖e₁‖ = 1) (he2 : ‖e₂‖ = 1)
    (hpiProj_eq : ∀ {v : ℝ × ℝ}, v.1 ^ 2 + v.2 ^ 2 ≤ 9 → ∀ P : Param 3,
      piProj (capOmega_m D θ e₁ e₂ v) P =
        (chartL_m D θ P).2 + v.1 * inner ℝ (chartL_m D θ P).1 e₁ +
        v.2 * inner ℝ (chartL_m D θ P).1 e₂ - inner ℝ (chartL_m D θ P).1 θ * kappaD_m D v)
    (Γ_θ : SchwartzMap (Param 3) ℂ) {M_Γ : ℝ} (hM_Γ : 1 ≤ M_Γ)
    (hΓ_norm : ∀ W, ‖Γ_θ W‖ ≤ 1) (hΓ_deriv : ∀ m ≤ 5, ∀ W, ‖iteratedFDeriv ℝ m (fun P => Γ_θ P) W‖ ≤ M_Γ)
    (S : Finset (Param 3)) (P₀ : Param 3) (hPQ1 : ∀ P ∈ S, ‖(P - P₀).1‖ ≤ 2 * Z_prev)
    (a : Param 3 → ℂ) (b_prev : Param 3 → Space 3 → ℂ)
    (ha : ∀ P ∈ S, ‖a P‖ ≤ 1) (hb_cont : ∀ P, Continuous (b_prev P)) (hb_norm : ∀ P u, ‖b_prev P u‖ ≤ 1)
    {ms : MSIdx} (hms : ms ∈ MS5_m) (w : ℝ → ℝ) (hw : Continuous w) (hw1 : ∀ y, |w y| ≤ 1) :
    ContinuousOn (fun p : (ℝ × ℝ) × ℝ =>
      ∫ y : ℝ, φ_L2 (p.2 - piProj (capOmega_m D θ e₁ e₂ p.1) P₀ - y) *
        (vCoef_m D θ e₁ e₂ Γ_θ P₀ ms y * (w y : ℂ) * hQm_m D θ e₁ e₂ φ_prev a b_prev S P₀ ms p.1 y))
      (D6_m ×ˢ Set.univ) := by
  have hqm_c := continuous_hQm_m D θ e₁ e₂ φ_prev a b_prev hb_cont S P₀ ms
  have hv_c := continuous_vCoef_m D θ e₁ e₂ Γ_θ P₀ ms
  let M_dom : ℝ := M_φL2 * (2 + M_Γ) * (30 ^ (4 : ℕ) : ℝ) * M_φp * (31 ^ (12 : ℕ) : ℝ)
  let bound : ℝ → ℝ := fun y => M_dom * ∑ P ∈ S, (1 + |y - piProj θ (P - P₀)|) ^ (-(4 : ℝ))
  have hbound_int : Integrable bound volume := by
    have hterm : ∀ P ∈ S, Integrable (fun y : ℝ => (1 + |y - piProj θ (P - P₀)|) ^ (-(4 : ℝ))) volume := by
      intro P _; set sP := piProj θ (P - P₀)
      exact (((measurePreserving_add_right (volume : Measure ℝ) (-sP)).integrable_comp_emb
        (Homeomorph.addRight (-sP)).measurableEmbedding).mpr integrable_one_add_abs_neg4_m.1).congr
        (Eventually.of_forall fun y => by show (1 + |y + -sP|) ^ (-(4 : ℝ)) = (1 + |y - sP|) ^ (-(4 : ℝ)); rw [← sub_eq_add_neg])
    exact ((integral_finset_sum_m S _ hterm).1).const_mul M_dom
  have hD6_open : IsOpen (D6_m ×ˢ (Set.univ : Set ℝ)) :=
    (isOpen_lt ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const).prod isOpen_univ
  intro p₀ hp₀
  refine ContinuousAt.continuousWithinAt ?_
  refine continuousAt_of_dominated (bound := bound) ?_ ?_ hbound_int ?_
  · exact Eventually.of_forall fun p =>
      ((φ_L2.continuous.comp (continuous_const.sub continuous_id)).mul
        ((hv_c.mul (Complex.continuous_ofReal.comp hw)).mul (hqm_c.comp (continuous_const.prodMk continuous_id)))).aestronglyMeasurable
  · filter_upwards [hD6_open.mem_nhds hp₀] with p hp
    refine Eventually.of_forall fun y => ?_
    have hv : p.1 ∈ D6_m := hp.1
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h1 := hφL2_bd (p.2 - piProj (capOmega_m D θ e₁ e₂ p.1) P₀ - y)
    have h2 := norm_vCoef_le_m D hθ he1 he2 hM_Γ hΓ_norm hΓ_deriv P₀ hms y
    have h3 := hw1 y
    have h4 : ‖hQm_m D θ e₁ e₂ φ_prev a b_prev S P₀ ms p.1 y‖ ≤ ((30 ^ (4 : ℕ) : ℝ) * M_φp * (31 ^ (12 : ℕ) : ℝ)) *
        ∑ P ∈ S, (1 + |y - piProj θ (P - P₀)|) ^ (-(4 : ℝ)) := by
      unfold hQm_m; refine (norm_sum_le _ _).trans ?_; rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun P hP => ?_
      rw [norm_mul, norm_mul, norm_mul]
      have hdiff : |piProj (capOmega_m D θ e₁ e₂ p.1) (P - P₀) - piProj θ (P - P₀)| ≤ 30 := by
        rw [hpiProj_eq (by linarith [show p.1.1 ^ 2 + p.1.2 ^ 2 < 6 from hv]) (P - P₀)]
        have hsub_eq : (chartL_m D θ (P - P₀)).2 + p.1.1 * inner ℝ (chartL_m D θ (P - P₀)).1 e₁ +
            p.1.2 * inner ℝ (chartL_m D θ (P - P₀)).1 e₂ - inner ℝ (chartL_m D θ (P - P₀)).1 θ * kappaD_m D p.1 -
            piProj θ (P - P₀) = -deltaCoord_m D θ e₁ e₂ P P₀ p.1 3 := by dsimp only [chartL_m, deltaCoord_m]; ring
        rw [hsub_eq, abs_neg]
        exact (abs_deltaCoord_le_m hD hZ hθ he1 he2 (hPQ1 P hP) hv 3).trans (by linarith)
      have hpeet : (1 + |y - piProj (capOmega_m D θ e₁ e₂ p.1) (P - P₀)|) ^ (-(12 : ℝ)) ≤
          (31 ^ (12 : ℕ) : ℝ) * (1 + |y - piProj θ (P - P₀)|) ^ (-(4 : ℝ)) := by
        have htri : 1 + |y - piProj θ (P - P₀)| ≤ 31 * (1 + |y - piProj (capOmega_m D θ e₁ e₂ p.1) (P - P₀)|) := by
          have : |y - piProj θ (P - P₀)| ≤ |y - piProj (capOmega_m D θ e₁ e₂ p.1) (P - P₀)| +
              |piProj (capOmega_m D θ e₁ e₂ p.1) (P - P₀) - piProj θ (P - P₀)| := by
            have heq : y - piProj θ (P - P₀) = (y - piProj (capOmega_m D θ e₁ e₂ p.1) (P - P₀)) +
                (piProj (capOmega_m D θ e₁ e₂ p.1) (P - P₀) - piProj θ (P - P₀)) := by ring
            rw [heq]; exact abs_add_le _ _
          linarith [abs_nonneg (y - piProj (capOmega_m D θ e₁ e₂ p.1) (P - P₀))]
        have hrp := Real.rpow_le_rpow_of_nonpos (by linarith [abs_nonneg (y - piProj θ (P - P₀))]) htri (by norm_num : (-(12 : ℝ)) ≤ 0)
        rw [Real.mul_rpow (by norm_num) (by linarith [abs_nonneg (y - piProj (capOmega_m D θ e₁ e₂ p.1) (P - P₀))])] at hrp
        have h31inv : (31 : ℝ) ^ (-(12 : ℝ)) * (31 ^ (12 : ℕ) : ℝ) = 1 := by
          rw [Real.rpow_neg (by norm_num), show (12 : ℝ) = ((12 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, inv_mul_cancel₀ (by norm_num)]
        have hmul := mul_le_mul_of_nonneg_right hrp (by positivity : (0 : ℝ) ≤ 31 ^ (12 : ℕ))
        have heq1 : (1 + |y - piProj (capOmega_m D θ e₁ e₂ p.1) (P - P₀)|) ^ (-(12 : ℝ)) =
            ((31 : ℝ) ^ (-(12 : ℝ)) * (1 + |y - piProj (capOmega_m D θ e₁ e₂ p.1) (P - P₀)|) ^ (-(12 : ℝ))) * (31 ^ (12 : ℕ) : ℝ) := by
          rw [← mul_comm (31 ^ (12 : ℕ) : ℝ), ← mul_assoc, mul_comm (31 ^ (12 : ℕ) : ℝ), h31inv, one_mul]
        have h12_4 : (1 + |y - piProj θ (P - P₀)|) ^ (-(12 : ℝ)) ≤ (1 + |y - piProj θ (P - P₀)|) ^ (-(4 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg (y - piProj θ (P - P₀))]) (by norm_num)
        calc (1 + |y - piProj (capOmega_m D θ e₁ e₂ p.1) (P - P₀)|) ^ (-(12 : ℝ)) =
              ((31 : ℝ) ^ (-(12 : ℝ)) * (1 + |y - piProj (capOmega_m D θ e₁ e₂ p.1) (P - P₀)|) ^ (-(12 : ℝ))) * (31 ^ (12 : ℕ) : ℝ) := heq1
          _ ≤ (1 + |y - piProj θ (P - P₀)|) ^ (-(12 : ℝ)) * (31 ^ (12 : ℕ) : ℝ) := hmul
          _ = (31 ^ (12 : ℕ) : ℝ) * (1 + |y - piProj θ (P - P₀)|) ^ (-(12 : ℝ)) := mul_comm _ _
          _ ≤ (31 ^ (12 : ℕ) : ℝ) * (1 + |y - piProj θ (P - P₀)|) ^ (-(4 : ℝ)) := mul_le_mul_of_nonneg_left h12_4 (by positivity)
      have hpref : ‖a P‖ * ‖b_prev P (capOmega_m D θ e₁ e₂ p.1)‖ *
          ‖((∏ r : Fin ms.1, deltaCoord_m D θ e₁ e₂ P P₀ p.1 (ms.2 r) : ℝ) : ℂ)‖ ≤ (30 ^ (4 : ℕ) : ℝ) := by
        calc _ ≤ 1 * 1 * (30 ^ (4 : ℕ) : ℝ) :=
              mul_le_mul (mul_le_mul (ha P hP) (hb_norm P _) (norm_nonneg _) zero_le_one)
                (norm_prod_deltaCoord_le_m hD hZ hZD hθ he1 he2 (hPQ1 P hP) hv hms) (norm_nonneg _) (by norm_num)
          _ = _ := by ring
      have hφp := (hφp_dec _).trans (mul_le_mul_of_nonneg_left hpeet (by linarith))
      calc ‖a P‖ * ‖b_prev P _‖ * ‖_‖ * ‖φ_prev _‖ ≤
            (30 ^ (4 : ℕ) : ℝ) * (M_φp * ((31 ^ (12 : ℕ) : ℝ) * (1 + |y - piProj θ (P - P₀)|) ^ (-(4 : ℝ)))) :=
          mul_le_mul hpref hφp (norm_nonneg _) (by positivity)
        _ = _ := by ring
    calc ‖φ_L2 _‖ * (‖vCoef_m D θ e₁ e₂ Γ_θ P₀ ms y‖ * |w y| * ‖hQm_m D θ e₁ e₂ φ_prev a b_prev S P₀ ms p.1 y‖) ≤
          M_φL2 * ((2 + M_Γ) * 1 * (((30 ^ (4 : ℕ) : ℝ) * M_φp * (31 ^ (12 : ℕ) : ℝ)) *
            ∑ P ∈ S, (1 + |y - piProj θ (P - P₀)|) ^ (-(4 : ℝ)))) :=
        mul_le_mul h1 (mul_le_mul (mul_le_mul h2 h3 (abs_nonneg _) (by linarith)) h4 (norm_nonneg _) (by positivity))
          (by positivity) (by linarith)
      _ = bound y := by dsimp only [bound, M_dom]; ring
  · refine Eventually.of_forall fun y => ?_
    have hpi_q : Continuous (fun p : (ℝ × ℝ) × ℝ => p.2 - piProj (capOmega_m D θ e₁ e₂ p.1) P₀ - y) := by
      unfold piProj
      exact (continuous_snd.sub (continuous_const.add ((innerSL ℝ P₀.1).continuous.comp ((continuous_capOmega_m D θ e₁ e₂).comp continuous_fst)))).sub continuous_const
    exact ((φ_L2.continuous.comp hpi_q).mul (continuous_const.mul (hqm_c.comp (continuous_fst.prodMk continuous_const)))).continuousAt

set_option maxHeartbeats 600000 in
/-- Sublemma 3b: `L^2(D6 × ℝ)` bounds for BOTH `T_hi ms` and `T_hvy ms` for a fixed `ms ∈ MS5_m`. -/
private lemma glue3_hi_hvy_l2_3d
    {ι : Type*} [DecidableEq ι]
    (φ_prev φ_L2 : SchwartzMap ℝ ℂ) {M_φp M_φL2 : ℝ} (hM_φp : 1 ≤ M_φp) (hM_φL2 : 1 ≤ M_φL2)
    (hφp_dec : ∀ u, ‖φ_prev u‖ ≤ M_φp * (1 + |u|) ^ (-(12 : ℝ))) (hφL2_bd : ∀ u, ‖φ_L2 u‖ ≤ M_φL2)
    (hφp_sq : Integrable (fun u : ℝ => ‖φ_prev u‖ ^ 2) volume)
    (ζ : ℝ → ℝ) (hζ_cd : ContDiff ℝ (∞ : WithTop ℕ∞) ζ)
    (hζ_bd : ∀ x, 0 ≤ ζ x ∧ ζ x ≤ 1) (hζ_supp : ∀ x, ζ x ≠ 0 → |x| < 5 / 4)
    (hζ_sum : ∀ x, ∑ n ∈ Finset.Icc (⌊x⌋ - 2) (⌊x⌋ + 2), ζ (x - (n : ℝ)) = 1)
    (hζ_cut : ∀ (N : ℕ) (x : ℝ), |x| ≤ (N : ℝ) - 2 → ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ζ (x - (n : ℝ)) = 1)
    (hconv_l2 : ∀ (A_X : Finset ι) (S_q : ι → Finset (Param 3)) (S_X : Finset (Param 3)),
      A_X.card ≤ S_X.card → ∑ q ∈ A_X, (S_q q).card ≤ S_X.card →
      ∀ (w_cap : ℝ × ℝ → ℝ), (∀ v, 0 ≤ w_cap v ∧ w_cap v ≤ 1) →
      ∀ (s_q : ι → (ℝ × ℝ) → ℝ) (F_q : ι → (ℝ × ℝ) → ℝ → ℂ) {B_tail : ℝ}, 0 ≤ B_tail →
      (∀ q ∈ A_X, ∀ v : ℝ × ℝ, v.1 ^ 2 + v.2 ^ 2 < 6 → Continuous (F_q q v)) →
      (∀ q ∈ A_X, ∀ v : ℝ × ℝ, v.1 ^ 2 + v.2 ^ 2 < 6 →
        Integrable (fun y : ℝ => ‖F_q q v y‖ ^ 2) volume ∧
        ∫ y : ℝ, ‖F_q q v y‖ ^ 2 ≤ B_tail * ((S_q q).card : ℝ) ^ 2) →
      AEStronglyMeasurable
        (fun p : (ℝ × ℝ) × ℝ => ‖(w_cap p.1 : ℂ) * ∑ q ∈ A_X, ∫ y : ℝ, φ_L2 (p.2 - s_q q p.1 - y) * F_q q p.1 y‖ ^ 2)
        ((volume.restrict D6_m).prod volume) →
      Integrable (fun p : (ℝ × ℝ) × ℝ =>
          ‖(w_cap p.1 : ℂ) * ∑ q ∈ A_X, ∫ y : ℝ, φ_L2 (p.2 - s_q q p.1 - y) * F_q q p.1 y‖ ^ 2)
        ((volume.restrict D6_m).prod volume) ∧
      ∫ p : (ℝ × ℝ) × ℝ,
          ‖(w_cap p.1 : ℂ) * ∑ q ∈ A_X, ∫ y : ℝ, φ_L2 (p.2 - s_q q p.1 - y) * F_q q p.1 y‖ ^ 2
        ∂((volume.restrict D6_m).prod volume) ≤
        36 * (∫ s : ℝ, ‖φ_L2 s‖) ^ 2 * B_tail * (S_X.card : ℝ) ^ 3)
    {N_tail : ℕ} {V Z_prev D_next H₀ : ℝ}
    (hV : 2 ≤ V) (hZ : 1 ≤ Z_prev) (hD_ge10 : 10 ≤ D_next) (hZD : Z_prev / D_next ≤ 1) (hH₀ : 100 ≤ H₀)
    (hH₀_tail : (256 * (D_next ^ (2 : ℕ)) ^ 4) ^ 2 / H₀ ^ (2 * N_tail) ≤ 1 / V ^ (12 : ℕ))
    {θ e₁ e₂ : Space 3} (hθ : ‖θ‖ = 1) (he1 : ‖e₁‖ = 1) (he2 : ‖e₂‖ = 1)
    (hθ1 : inner ℝ θ e₁ = 0) (hθ2 : inner ℝ θ e₂ = 0) (h12 : inner ℝ e₁ e₂ = 0)
    (hpiProj_eq : ∀ {v : ℝ × ℝ}, v.1 ^ 2 + v.2 ^ 2 ≤ 9 → ∀ P : Param 3,
      piProj (capOmega_m D_next θ e₁ e₂ v) P =
        (chartL_m D_next θ P).2 + v.1 * inner ℝ (chartL_m D_next θ P).1 e₁ +
        v.2 * inner ℝ (chartL_m D_next θ P).1 e₂ - inner ℝ (chartL_m D_next θ P).1 θ * kappaD_m D_next v)
    (ψ_θ : Space 3 → ℝ) (hψ_cd : ContDiff ℝ (∞ : WithTop ℕ∞) ψ_θ) (hψ_bd : ∀ u, 0 ≤ ψ_θ u ∧ ψ_θ u ≤ 1)
    (Γ_θ : SchwartzMap (Param 3) ℂ) (ℬ_θ : Finset CubeIdx3)
    {M_Γ C_Γ_tail : ℝ} (hM_Γ : 1 ≤ M_Γ) (hC_Γ_tail : 1 ≤ C_Γ_tail)
    (hΓ_norm : ∀ W, ‖Γ_θ W‖ ≤ 1) (hΓ_deriv : ∀ m ≤ 5, ∀ W, ‖iteratedFDeriv ℝ m (fun P => Γ_θ P) W‖ ≤ M_Γ)
    (hΓ_in : ∀ c ∈ ℬ_θ, ∀ W ∈ dilatedCube_m 3 H₀ c,
      ‖(1 : ℂ) - Γ_θ W‖ ≤ C_Γ_tail / H₀ ^ N_tail ∧
      ∀ m, 1 ≤ m → m ≤ 4 → ‖iteratedFDeriv ℝ m (fun P => Γ_θ P) W‖ ≤ C_Γ_tail / H₀ ^ N_tail)
    (A_X : Finset ι) (S_q : ι → Finset (Param 3)) (P_q : ι → Param 3) (S_X : Finset (Param 3))
    (hSX_card : (S_X.card : ℝ) ≤ 256 * (D_next ^ (2 : ℕ)) ^ 4)
    (hAX_card : A_X.card ≤ S_X.card) (hSq_sub : ∀ q ∈ A_X, S_q q ⊆ S_X) (hSq_sum : ∑ q ∈ A_X, (S_q q).card ≤ S_X.card)
    (hPQ_bd : ∀ q ∈ A_X, ∀ P ∈ S_q q, ‖(P - P_q q).1‖ ≤ 2 * Z_prev ∧ |P.2 - (P_q q).2| ≤ Z_prev)
    (a : Param 3 → ℂ) (b_prev : Param 3 → Space 3 → ℂ)
    (ha : ∀ P ∈ S_X, ‖a P‖ ≤ 1) (hb_cont : ∀ P, Continuous (b_prev P)) (hb_norm : ∀ P u, ‖b_prev P u‖ ≤ 1)
    (N_cut : ℕ) (hN_cut : 10 * D_next ^ (2 : ℕ) * V ^ (10 : ℕ) ≤ (N_cut : ℝ) - 2)
    {ms : MSIdx} (hms : ms ∈ MS5_m) :
    let I_n := Finset.Icc (-(N_cut : ℤ)) (N_cut : ℤ)
    let ζ_high : ℝ → ℝ := fun y => 1 - ∑ n ∈ I_n, ζ (y - (n : ℝ))
    let I_hvy : ι → Finset ℤ := fun q => I_n.filter (fun n => cubeIdxH0_m H₀ (Wq_m D_next θ (P_q q) (n : ℝ)) ∈ ℬ_θ)
    let I_φ1 := ∫ s : ℝ, ‖φ_L2 s‖
    let I_prev2 := ∫ s : ℝ, ‖φ_prev s‖ ^ 2
    (Integrable (fun p : (ℝ × ℝ) × ℝ => ‖T_w_m D_next θ e₁ e₂ φ_prev φ_L2 ψ_θ Γ_θ A_X S_q P_q a b_prev (fun _ => ζ_high) ms p.1 p.2‖ ^ 2)
        ((volume.restrict D6_m).prod volume) ∧
      ∫ p : (ℝ × ℝ) × ℝ, ‖T_w_m D_next θ e₁ e₂ φ_prev φ_L2 ψ_θ Γ_θ A_X S_q P_q a b_prev (fun _ => ζ_high) ms p.1 p.2‖ ^ 2
        ∂((volume.restrict D6_m).prod volume) ≤
        (36 * I_φ1 ^ 2 * (4 * ((2 + M_Γ) * (30 ^ (4 : ℕ) : ℝ) * M_φp) ^ 2) * (256 ^ 2 : ℝ)) * (1 / V ^ (12 : ℕ)) * (S_X.card : ℝ)) ∧
    (Integrable (fun p : (ℝ × ℝ) × ℝ => ‖T_w_m D_next θ e₁ e₂ φ_prev φ_L2 ψ_θ Γ_θ A_X S_q P_q a b_prev (fun q y => ∑ n ∈ I_hvy q, ζ (y - (n : ℝ))) ms p.1 p.2‖ ^ 2)
        ((volume.restrict D6_m).prod volume) ∧
      ∫ p : (ℝ × ℝ) × ℝ, ‖T_w_m D_next θ e₁ e₂ φ_prev φ_L2 ψ_θ Γ_θ A_X S_q P_q a b_prev (fun q y => ∑ n ∈ I_hvy q, ζ (y - (n : ℝ))) ms p.1 p.2‖ ^ 2
        ∂((volume.restrict D6_m).prod volume) ≤
        (36 * I_φ1 ^ 2 * ((C_Γ_tail * (30 ^ (4 : ℕ) : ℝ)) ^ 2 * I_prev2)) * (1 / V ^ (12 : ℕ)) * (S_X.card : ℝ)) := by
  intro I_n ζ_high I_hvy I_φ1 I_prev2
  let X_next := D_next ^ (2 : ℕ)
  have hm5 : ms.1 < 5 := Finset.mem_range.mp (Finset.mem_sigma.mp hms).1
  have hX_ge1 : 1 ≤ X_next := by dsimp only [X_next]; nlinarith only [hD_ge10]
  have hZX : Z_prev ≤ X_next := by
    have h1 : Z_prev ≤ D_next := (div_le_one (by linarith : 0 < D_next)).mp hZD
    dsimp only [X_next]; nlinarith only [h1, hD_ge10]
  have hI_φ1_nn : 0 ≤ I_φ1 := integral_nonneg fun _ => norm_nonneg _
  have hI_prev2_nn : 0 ≤ I_prev2 := integral_nonneg fun _ => sq_nonneg _
  have hζ_cont_sum : ∀ S : Finset ℤ, Continuous (fun y : ℝ => ∑ n ∈ S, ζ (y - (n : ℝ))) := fun S => by
    induction S using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert n S hn ih => simp_rw [Finset.sum_insert hn]; exact (hζ_cd.continuous.comp (continuous_id.sub continuous_const)).add ih
  have hmeas_w : ∀ (w_q : ι → ℝ → ℝ), (∀ q ∈ A_X, Continuous (w_q q) ∧ ∀ y, |w_q q y| ≤ 1) →
      AEStronglyMeasurable (fun p : (ℝ × ℝ) × ℝ =>
        ‖(ψ_θ (capOmega_m D_next θ e₁ e₂ p.1) : ℂ) * ∑ q ∈ A_X,
          ∫ y : ℝ, φ_L2 (p.2 - piProj (capOmega_m D_next θ e₁ e₂ p.1) (P_q q) - y) *
            (vCoef_m D_next θ e₁ e₂ Γ_θ (P_q q) ms y * (w_q q y : ℂ) * hQm_m D_next θ e₁ e₂ φ_prev a b_prev (S_q q) (P_q q) ms p.1 y)‖ ^ 2)
        ((volume.restrict D6_m).prod volume) := by
    intro w_q hw_q
    have hcs : ∀ (S : Finset ι) (F : ι → (ℝ × ℝ) × ℝ → ℂ),
        (∀ q ∈ S, ContinuousOn (F q) (D6_m ×ˢ Set.univ)) → ContinuousOn (fun p => ∑ q ∈ S, F q p) (D6_m ×ˢ Set.univ) := by
      intro S F hF; induction S using Finset.induction_on with
      | empty => simpa using continuousOn_const
      | insert q S hq ih => simp_rw [Finset.sum_insert hq]; exact (hF q (Finset.mem_insert_self _ _)).add (ih fun r hr => hF r (Finset.mem_insert_of_mem hr))
    have hsum_on : ContinuousOn (fun p : (ℝ × ℝ) × ℝ => ∑ q ∈ A_X,
        ∫ y : ℝ, φ_L2 (p.2 - piProj (capOmega_m D_next θ e₁ e₂ p.1) (P_q q) - y) *
          (vCoef_m D_next θ e₁ e₂ Γ_θ (P_q q) ms y * (w_q q y : ℂ) * hQm_m D_next θ e₁ e₂ φ_prev a b_prev (S_q q) (P_q q) ms p.1 y))
        (D6_m ×ˢ Set.univ) :=
      hcs A_X _ fun q hq => glue3_conv_cont_D6_3d φ_prev φ_L2 hM_φp hM_φL2 hφp_dec hφL2_bd hD_ge10 (by linarith) hZD
        hθ he1 he2 hpiProj_eq Γ_θ hM_Γ hΓ_norm hΓ_deriv (S_q q) (P_q q) (fun P hP => (hPQ_bd q hq P hP).1)
        a b_prev (fun P hP => ha P (hSq_sub q hq hP)) hb_cont hb_norm hms (w_q q) (hw_q q hq).1 (hw_q q hq).2
    have hcont_on : ContinuousOn (fun p : (ℝ × ℝ) × ℝ =>
        ‖(ψ_θ (capOmega_m D_next θ e₁ e₂ p.1) : ℂ) * ∑ q ∈ A_X,
          ∫ y : ℝ, φ_L2 (p.2 - piProj (capOmega_m D_next θ e₁ e₂ p.1) (P_q q) - y) *
            (vCoef_m D_next θ e₁ e₂ Γ_θ (P_q q) ms y * (w_q q y : ℂ) * hQm_m D_next θ e₁ e₂ φ_prev a b_prev (S_q q) (P_q q) ms p.1 y)‖ ^ 2)
        (D6_m ×ˢ Set.univ) :=
      ((Complex.continuous_ofReal.comp (hψ_cd.continuous.comp ((continuous_capOmega_m D_next θ e₁ e₂).comp continuous_fst))).continuousOn.mul hsum_on).norm.pow 2
    rw [prod_D6_eq_restrict_m]; exact hcont_on.aestronglyMeasurable (D6_meas_m.prod MeasurableSet.univ)
  constructor
  -- Part A: `T_hi`
  · let B_hi : ℝ := 4 * ((2 + M_Γ) * (30 ^ (4 : ℕ) : ℝ) * M_φp) ^ 2 / (5 * X_next * V ^ (10 : ℕ)) ^ (20 : ℕ)
    have hζhi_cont : Continuous ζ_high := continuous_const.sub (hζ_cont_sum I_n)
    have hζhi_bd : ∀ y : ℝ, |ζ_high y| ≤ 1 := fun y => by
      have hb := sum_zeta_subset_le_one ζ hζ_bd hζ_supp hζ_sum I_n y
      dsimp only [ζ_high]; rw [abs_le]; constructor <;> linarith
    have hB_hi_nn : 0 ≤ B_hi :=
      div_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (pow_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith only [hX_ge1])) (pow_nonneg (by linarith only [hV]) 10)) 20)
    have hcl := hconv_l2 A_X S_q S_X hAX_card hSq_sum (fun v => ψ_θ (capOmega_m D_next θ e₁ e₂ v))
      (fun v => hψ_bd _) (fun q v => piProj (capOmega_m D_next θ e₁ e₂ v) (P_q q))
      (fun q v y => vCoef_m D_next θ e₁ e₂ Γ_θ (P_q q) ms y * (ζ_high y : ℂ) * hQm_m D_next θ e₁ e₂ φ_prev a b_prev (S_q q) (P_q q) ms v y)
      hB_hi_nn
      (fun q _ v _ => ((continuous_vCoef_m D_next θ e₁ e₂ Γ_θ (P_q q) ms).mul (Complex.continuous_ofReal.comp hζhi_cont)).mul
        (continuous_snd_slice_m (continuous_hQm_m D_next θ e₁ e₂ φ_prev a b_prev hb_cont (S_q q) (P_q q) ms) v))
      (fun q hq v hv => by
        let K_hi : ℝ := ((2 + M_Γ) * (30 ^ (4 : ℕ) : ℝ) * M_φp) / (5 * X_next * V ^ (10 : ℕ)) ^ (10 : ℕ)
        have hpt : ∀ y : ℝ, ‖vCoef_m D_next θ e₁ e₂ Γ_θ (P_q q) ms y * (ζ_high y : ℂ) * hQm_m D_next θ e₁ e₂ φ_prev a b_prev (S_q q) (P_q q) ms v y‖ ^ 2 ≤
            K_hi ^ 2 * ((S_q q).card : ℝ) * ∑ P ∈ S_q q, (1 + |y - piProj (capOmega_m D_next θ e₁ e₂ v) (P - P_q q)|) ^ (-(4 : ℝ)) := by
          intro y
          by_cases hzh0 : ζ_high y = 0
          · rw [hzh0]; simp only [Complex.ofReal_zero, mul_zero, zero_mul, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
            exact mul_nonneg (mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _))
              (Finset.sum_nonneg fun P _ => Real.rpow_nonneg (by linarith [abs_nonneg (y - piProj (capOmega_m D_next θ e₁ e₂ v) (P - P_q q))]) _)
          · have hy_big : (N_cut : ℝ) - 2 < |y| := by
              by_contra hle; push Not at hle; exact hzh0 (by dsimp only [ζ_high]; rw [hζ_cut N_cut y hle, sub_self])
            have hN_ge : 10 * X_next * V ^ (10 : ℕ) ≤ (N_cut : ℝ) - 2 := hN_cut
            have hsum_le : ‖hQm_m D_next θ e₁ e₂ φ_prev a b_prev (S_q q) (P_q q) ms v y‖ ≤
                ((30 ^ (4 : ℕ) : ℝ) * M_φp / (5 * X_next * V ^ (10 : ℕ)) ^ (10 : ℕ)) *
                  ∑ P ∈ S_q q, (1 + |y - piProj (capOmega_m D_next θ e₁ e₂ v) (P - P_q q)|) ^ (-(2 : ℝ)) := by
              unfold hQm_m; refine (norm_sum_le _ _).trans ?_; rw [Finset.mul_sum]
              refine Finset.sum_le_sum fun P hP => ?_
              rw [norm_mul, norm_mul, norm_mul]
              have hpref : ‖a P‖ * ‖b_prev P (capOmega_m D_next θ e₁ e₂ v)‖ *
                  ‖((∏ r : Fin ms.1, deltaCoord_m D_next θ e₁ e₂ P (P_q q) v (ms.2 r) : ℝ) : ℂ)‖ ≤ (30 ^ (4 : ℕ) : ℝ) := by
                calc _ ≤ 1 * 1 * (30 ^ (4 : ℕ) : ℝ) :=
                      mul_le_mul (mul_le_mul (ha P (hSq_sub q hq hP)) (hb_norm P _) (norm_nonneg _) zero_le_one)
                        (norm_prod_deltaCoord_le_m hD_ge10 (by linarith) hZD hθ he1 he2 (hPQ_bd q hq P hP).1 hv hms) (norm_nonneg _) (by norm_num)
                  _ = _ := by ring
              have hwP : |piProj (capOmega_m D_next θ e₁ e₂ v) (P - P_q q)| ≤ 3 * Z_prev := by
                unfold piProj
                have hnorm_om := norm_capOmega_eq_one_m hD_ge10 hθ he1 he2 hθ1 hθ2 h12 hv
                have h1 : |inner ℝ (P - P_q q).1 (capOmega_m D_next θ e₁ e₂ v)| ≤ 2 * Z_prev :=
                  (abs_real_inner_le_norm (P - P_q q).1 (capOmega_m D_next θ e₁ e₂ v)).trans
                    (by rw [hnorm_om, mul_one]; exact (hPQ_bd q hq P hP).1)
                have h2 : |(P - P_q q).2| ≤ Z_prev := (hPQ_bd q hq P hP).2
                linarith [abs_add_le (P - P_q q).2 (inner ℝ (P - P_q q).1 (capOmega_m D_next θ e₁ e₂ v))]
              have hdist : 5 * X_next * V ^ (10 : ℕ) ≤ 1 + |y - piProj (capOmega_m D_next θ e₁ e₂ v) (P - P_q q)| := by
                have hV10 : (1 : ℝ) ≤ V ^ (10 : ℕ) := one_le_pow₀ (by linarith)
                have htri : |y| ≤ |y - piProj (capOmega_m D_next θ e₁ e₂ v) (P - P_q q)| + |piProj (capOmega_m D_next θ e₁ e₂ v) (P - P_q q)| := by
                  have heq : y = (y - piProj (capOmega_m D_next θ e₁ e₂ v) (P - P_q q)) + piProj (capOmega_m D_next θ e₁ e₂ v) (P - P_q q) := by ring
                  conv_lhs => rw [heq]
                  exact abs_add_le _ _
                nlinarith only [hy_big, hN_ge, hwP, hZX, hV10, hX_ge1, htri, hZ]
              have hdec_split : (1 + |y - piProj (capOmega_m D_next θ e₁ e₂ v) (P - P_q q)|) ^ (-(12 : ℝ)) ≤
                  (1 / (5 * X_next * V ^ (10 : ℕ)) ^ (10 : ℕ)) *
                    (1 + |y - piProj (capOmega_m D_next θ e₁ e₂ v) (P - P_q q)|) ^ (-(2 : ℝ)) := by
                have hsp : (1 + |y - piProj (capOmega_m D_next θ e₁ e₂ v) (P - P_q q)|) ^ (-(12 : ℝ)) =
                    (1 + |y - piProj (capOmega_m D_next θ e₁ e₂ v) (P - P_q q)|) ^ (-(10 : ℝ)) *
                    (1 + |y - piProj (capOmega_m D_next θ e₁ e₂ v) (P - P_q q)|) ^ (-(2 : ℝ)) := by
                  rw [← Real.rpow_add (by linarith [abs_nonneg (y - piProj (capOmega_m D_next θ e₁ e₂ v) (P - P_q q))])]; norm_num
                rw [hsp]
                refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (by linarith [abs_nonneg (y - piProj (capOmega_m D_next θ e₁ e₂ v) (P - P_q q))]) _)
                refine (Real.rpow_le_rpow_of_nonpos (by positivity : 0 < 5 * X_next * V ^ (10 : ℕ)) hdist (by norm_num : (-(10 : ℝ)) ≤ 0)).trans (le_of_eq ?_)
                rw [Real.rpow_neg (by positivity), show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, one_div]
              have hφp := (hφp_dec _).trans (mul_le_mul_of_nonneg_left hdec_split (by linarith))
              calc ‖a P‖ * ‖b_prev P _‖ * ‖_‖ * ‖φ_prev _‖ ≤
                    (30 ^ (4 : ℕ) : ℝ) * (M_φp * ((1 / (5 * X_next * V ^ (10 : ℕ)) ^ (10 : ℕ)) *
                      (1 + |y - piProj (capOmega_m D_next θ e₁ e₂ v) (P - P_q q)|) ^ (-(2 : ℝ)))) :=
                  mul_le_mul hpref hφp (norm_nonneg _) (by positivity)
                _ = _ := by ring
            rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
            have htot : ‖vCoef_m D_next θ e₁ e₂ Γ_θ (P_q q) ms y‖ * |ζ_high y| * ‖hQm_m D_next θ e₁ e₂ φ_prev a b_prev (S_q q) (P_q q) ms v y‖ ≤
                K_hi * ∑ P ∈ S_q q, (1 + |y - piProj (capOmega_m D_next θ e₁ e₂ v) (P - P_q q)|) ^ (-(2 : ℝ)) := by
              calc _ ≤ (2 + M_Γ) * 1 * (((30 ^ (4 : ℕ) : ℝ) * M_φp / (5 * X_next * V ^ (10 : ℕ)) ^ (10 : ℕ)) *
                      ∑ P ∈ S_q q, (1 + |y - piProj (capOmega_m D_next θ e₁ e₂ v) (P - P_q q)|) ^ (-(2 : ℝ))) :=
                  mul_le_mul (mul_le_mul (norm_vCoef_le_m D_next hθ he1 he2 hM_Γ hΓ_norm hΓ_deriv (P_q q) hms y) (hζhi_bd y) (abs_nonneg _) (by linarith)) hsum_le (norm_nonneg _) (by positivity)
                _ = _ := by dsimp only [K_hi]; ring
            have hsq := (pow_le_pow_left₀ (by positivity) htot 2).trans_eq (mul_pow _ _ 2)
            have hcs := Finset.sum_mul_sq_le_sq_mul_sq (S_q q) (fun _ => (1 : ℝ))
              (fun P => (1 + |y - piProj (capOmega_m D_next θ e₁ e₂ v) (P - P_q q)|) ^ (-(2 : ℝ)))
            simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
            have hrp_sq : ∀ P : Param 3, ((1 + |y - piProj (capOmega_m D_next θ e₁ e₂ v) (P - P_q q)|) ^ (-(2 : ℝ))) ^ 2 =
                (1 + |y - piProj (capOmega_m D_next θ e₁ e₂ v) (P - P_q q)|) ^ (-(4 : ℝ)) := fun P => by
              rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by linarith [abs_nonneg (y - piProj (capOmega_m D_next θ e₁ e₂ v) (P - P_q q))])]; norm_num
            simp_rw [hrp_sq] at hcs
            calc (‖vCoef_m D_next θ e₁ e₂ Γ_θ (P_q q) ms y‖ * |ζ_high y| *
                  ‖hQm_m D_next θ e₁ e₂ φ_prev a b_prev (S_q q) (P_q q) ms v y‖) ^ 2 ≤
                  K_hi ^ 2 * (((S_q q).card : ℝ) * ∑ P ∈ S_q q, (1 + |y - piProj (capOmega_m D_next θ e₁ e₂ v) (P - P_q q)|) ^ (-(4 : ℝ))) :=
                  hsq.trans (mul_le_mul_of_nonneg_left hcs (sq_nonneg _))
              _ = _ := by ring
        have hterm : ∀ P ∈ S_q q, Integrable (fun y : ℝ => (1 + |y - piProj (capOmega_m D_next θ e₁ e₂ v) (P - P_q q)|) ^ (-(4 : ℝ))) volume ∧
            ∫ y : ℝ, (1 + |y - piProj (capOmega_m D_next θ e₁ e₂ v) (P - P_q q)|) ^ (-(4 : ℝ)) ≤ 4 := by
          intro P _; set sP := piProj (capOmega_m D_next θ e₁ e₂ v) (P - P_q q)
          have hmp := measurePreserving_add_right (volume : Measure ℝ) (-sP)
          have hint := ((hmp.integrable_comp_emb (Homeomorph.addRight (-sP)).measurableEmbedding).mpr integrable_one_add_abs_neg4_m.1).congr
            (Eventually.of_forall fun y => by show (1 + |y + -sP|) ^ (-(4 : ℝ)) = (1 + |y - sP|) ^ (-(4 : ℝ)); rw [← sub_eq_add_neg])
          have hval : ∫ y : ℝ, (1 + |y - sP|) ^ (-(4 : ℝ)) = ∫ u : ℝ, (1 + |u|) ^ (-(4 : ℝ)) := by
            have := hmp.integral_comp (Homeomorph.addRight (-sP)).measurableEmbedding (fun u => (1 + |u|) ^ (-(4 : ℝ)))
            simpa [sub_eq_add_neg] using this
          exact ⟨hint, hval ▸ integrable_one_add_abs_neg4_m.2⟩
        obtain ⟨hsum_int, hsum_eq⟩ := integral_finset_sum_m (S_q q) _ fun P hP => (hterm P hP).1
        have hF_int : Integrable (fun y : ℝ => ‖vCoef_m D_next θ e₁ e₂ Γ_θ (P_q q) ms y * (ζ_high y : ℂ) * hQm_m D_next θ e₁ e₂ φ_prev a b_prev (S_q q) (P_q q) ms v y‖ ^ 2) volume :=
          (hsum_int.const_mul _).mono'
            ((((continuous_vCoef_m D_next θ e₁ e₂ Γ_θ (P_q q) ms).mul (Complex.continuous_ofReal.comp hζhi_cont)).mul
              (continuous_snd_slice_m (continuous_hQm_m D_next θ e₁ e₂ φ_prev a b_prev hb_cont (S_q q) (P_q q) ms) v)).norm.pow 2).aestronglyMeasurable
            (Eventually.of_forall fun y => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt y)
        refine ⟨hF_int, ?_⟩
        calc ∫ y : ℝ, ‖vCoef_m D_next θ e₁ e₂ Γ_θ (P_q q) ms y * (ζ_high y : ℂ) * hQm_m D_next θ e₁ e₂ φ_prev a b_prev (S_q q) (P_q q) ms v y‖ ^ 2 ≤
              ∫ y : ℝ, K_hi ^ 2 * ((S_q q).card : ℝ) * ∑ P ∈ S_q q, (1 + |y - piProj (capOmega_m D_next θ e₁ e₂ v) (P - P_q q)|) ^ (-(4 : ℝ)) :=
            integral_mono hF_int (hsum_int.const_mul _) hpt
          _ = K_hi ^ 2 * ((S_q q).card : ℝ) * ∑ P ∈ S_q q, ∫ y : ℝ, (1 + |y - piProj (capOmega_m D_next θ e₁ e₂ v) (P - P_q q)|) ^ (-(4 : ℝ)) := by
            rw [integral_const_mul, hsum_eq]
          _ ≤ K_hi ^ 2 * ((S_q q).card : ℝ) * ∑ _P ∈ S_q q, (4 : ℝ) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun P hP => (hterm P hP).2) (by positivity)
          _ = B_hi * ((S_q q).card : ℝ) ^ 2 := by
            rw [Finset.sum_const, nsmul_eq_mul]; dsimp only [B_hi, K_hi]; rw [div_pow, ← pow_mul]; ring)
      (hmeas_w (fun _ => ζ_high) fun _ _ => ⟨hζhi_cont, hζhi_bd⟩)
    refine ⟨hcl.1, hcl.2.trans ?_⟩
    have hscale_hi : (S_X.card : ℝ) ^ 2 / (5 * X_next * V ^ (10 : ℕ)) ^ (20 : ℕ) ≤ (256 ^ 2 : ℝ) * (1 / V ^ (12 : ℕ)) := by
      have h1 : (S_X.card : ℝ) ^ 2 ≤ (256 * X_next ^ 4) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hSX_card 2
      have h2 : (256 * X_next ^ 4) ^ 2 / (5 * X_next * V ^ (10 : ℕ)) ^ (20 : ℕ) ≤ (256 ^ 2 : ℝ) * (1 / V ^ (12 : ℕ)) := by
        rw [mul_pow, ← pow_mul, mul_div_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
        have hX20 : X_next ^ 8 ≤ X_next ^ 20 := pow_le_pow_right₀ hX_ge1 (by omega)
        have hV200 : V ^ (12 : ℕ) ≤ (5 : ℝ) ^ 20 * (V ^ (10 : ℕ)) ^ 20 := by
          rw [← pow_mul]
          have h1' : V ^ (12 : ℕ) ≤ V ^ (10 * 20) := pow_le_pow_right₀ (by linarith) (by omega)
          have h5 : (1 : ℝ) ≤ (5 : ℝ) ^ 20 := one_le_pow₀ (by norm_num)
          nlinarith only [h1', h5, pow_nonneg (by linarith : (0 : ℝ) ≤ V) (10 * 20)]
        have hexp : (5 * X_next * V ^ (10 : ℕ)) ^ 20 = ((5 : ℝ) ^ 20 * (V ^ (10 : ℕ)) ^ 20) * X_next ^ 20 := by ring
        rw [hexp]
        calc X_next ^ 8 * V ^ (12 : ℕ) ≤ X_next ^ 20 * ((5 : ℝ) ^ 20 * (V ^ (10 : ℕ)) ^ 20) :=
              mul_le_mul hX20 hV200 (by positivity) (by positivity)
          _ = _ := mul_comm _ _
      exact (div_le_div_of_nonneg_right h1 (by positivity)).trans h2
    calc 36 * I_φ1 ^ 2 * B_hi * (S_X.card : ℝ) ^ 3 =
          36 * I_φ1 ^ 2 * (4 * ((2 + M_Γ) * (30 ^ (4 : ℕ) : ℝ) * M_φp) ^ 2) *
            ((S_X.card : ℝ) ^ 2 / (5 * X_next * V ^ (10 : ℕ)) ^ (20 : ℕ)) * (S_X.card : ℝ) := by dsimp only [B_hi]; ring
      _ ≤ 36 * I_φ1 ^ 2 * (4 * ((2 + M_Γ) * (30 ^ (4 : ℕ) : ℝ) * M_φp) ^ 2) *
            ((256 ^ 2 : ℝ) * (1 / V ^ (12 : ℕ))) * (S_X.card : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hscale_hi (by positivity)) (Nat.cast_nonneg _)
      _ = _ := by ring
  -- Part B: `T_hvy`
  · let B_hvy : ℝ := ((C_Γ_tail / H₀ ^ N_tail) * (30 ^ (4 : ℕ) : ℝ)) ^ 2 * I_prev2
    have hB_hvy_nn : 0 ≤ B_hvy := mul_nonneg (sq_nonneg _) hI_prev2_nn
    have hcl := hconv_l2 A_X S_q S_X hAX_card hSq_sum (fun v => ψ_θ (capOmega_m D_next θ e₁ e₂ v))
      (fun v => hψ_bd _) (fun q v => piProj (capOmega_m D_next θ e₁ e₂ v) (P_q q))
      (fun q v y => vCoef_m D_next θ e₁ e₂ Γ_θ (P_q q) ms y * ((∑ n ∈ I_hvy q, ζ (y - (n : ℝ)) : ℝ) : ℂ) *
        hQm_m D_next θ e₁ e₂ φ_prev a b_prev (S_q q) (P_q q) ms v y)
      hB_hvy_nn
      (fun q _ v _ => ((continuous_vCoef_m D_next θ e₁ e₂ Γ_θ (P_q q) ms).mul (Complex.continuous_ofReal.comp (hζ_cont_sum (I_hvy q)))).mul
        (continuous_snd_slice_m (continuous_hQm_m D_next θ e₁ e₂ φ_prev a b_prev hb_cont (S_q q) (P_q q) ms) v))
      (fun q hq v hv => by
        let K_hvy : ℝ := (C_Γ_tail / H₀ ^ N_tail) * (30 ^ (4 : ℕ) : ℝ)
        have hpt : ∀ y : ℝ, ‖vCoef_m D_next θ e₁ e₂ Γ_θ (P_q q) ms y * ((∑ n ∈ I_hvy q, ζ (y - (n : ℝ)) : ℝ) : ℂ) *
              hQm_m D_next θ e₁ e₂ φ_prev a b_prev (S_q q) (P_q q) ms v y‖ ^ 2 ≤
            K_hvy ^ 2 * ((S_q q).card : ℝ) * ∑ P ∈ S_q q, ‖φ_prev (y - piProj (capOmega_m D_next θ e₁ e₂ v) (P - P_q q))‖ ^ 2 := by
          intro y
          by_cases hsum0 : ∑ n ∈ I_hvy q, ζ (y - (n : ℝ)) = 0
          · rw [hsum0]; simp only [Complex.ofReal_zero, mul_zero, zero_mul, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
            exact mul_nonneg (mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _)) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
          · obtain ⟨n, hn_hvy, hζ_ne⟩ : ∃ n ∈ I_hvy q, ζ (y - (n : ℝ)) ≠ 0 := by
              by_contra hall; push Not at hall; exact hsum0 (Finset.sum_eq_zero hall)
            have hc_mem : cubeIdxH0_m H₀ (Wq_m D_next θ (P_q q) (n : ℝ)) ∈ ℬ_θ := (Finset.mem_filter.mp hn_hvy).2
            have hWy_in : Wq_m D_next θ (P_q q) y ∈ dilatedCube_m 3 H₀ (cubeIdxH0_m H₀ (Wq_m D_next θ (P_q q) (n : ℝ))) :=
              mem_dilatedCube3_of_close_y hH₀ (chartL_m D_next θ (P_q q)) (hζ_supp _ hζ_ne)
            have hv_tail : ‖vCoef_m D_next θ e₁ e₂ Γ_θ (P_q q) ms y‖ ≤ C_Γ_tail / H₀ ^ N_tail := by
              obtain ⟨h0, hhi⟩ := hΓ_in _ hc_mem _ hWy_in
              unfold vCoef_m; split_ifs with hm0
              · exact h0
              · rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
                have hfac1 : (Nat.factorial ms.1 : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast Nat.factorial_pos ms.1)
                have hbn : ∀ r : Fin ms.1, ‖basis4_m θ e₁ e₂ (ms.2 r)‖ = 1 := fun r => by
                  generalize ms.2 r = i; fin_cases i <;> simp [basis4_m, Prod.norm_def, hθ, he1, he2]
                have hop : ‖(iteratedFDeriv ℝ ms.1 (fun P => Γ_θ P) (Wq_m D_next θ (P_q q) y)) (fun r => basis4_m θ e₁ e₂ (ms.2 r))‖ ≤
                    C_Γ_tail / H₀ ^ N_tail := by
                  refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
                  simp_rw [hbn, Finset.prod_const_one, mul_one]; exact hhi ms.1 (by omega) (by omega)
                exact (mul_le_of_le_one_left (norm_nonneg _) hfac1).trans hop
            have hζ_le1 : |∑ n ∈ I_hvy q, ζ (y - (n : ℝ))| ≤ 1 := by
              have hb := sum_zeta_subset_le_one ζ hζ_bd hζ_supp hζ_sum (I_hvy q) y; rw [abs_of_nonneg hb.1]; exact hb.2
            have hhq_le : ‖hQm_m D_next θ e₁ e₂ φ_prev a b_prev (S_q q) (P_q q) ms v y‖ ≤
                (30 ^ (4 : ℕ) : ℝ) * ∑ P ∈ S_q q, ‖φ_prev (y - piProj (capOmega_m D_next θ e₁ e₂ v) (P - P_q q))‖ := by
              unfold hQm_m; refine (norm_sum_le _ _).trans ?_; rw [Finset.mul_sum]
              refine Finset.sum_le_sum fun P hP => ?_; rw [norm_mul, norm_mul, norm_mul]
              have hpref : ‖a P‖ * ‖b_prev P (capOmega_m D_next θ e₁ e₂ v)‖ *
                  ‖((∏ r : Fin ms.1, deltaCoord_m D_next θ e₁ e₂ P (P_q q) v (ms.2 r) : ℝ) : ℂ)‖ ≤ (30 ^ (4 : ℕ) : ℝ) := by
                calc _ ≤ 1 * 1 * (30 ^ (4 : ℕ) : ℝ) :=
                      mul_le_mul (mul_le_mul (ha P (hSq_sub q hq hP)) (hb_norm P _) (norm_nonneg _) zero_le_one)
                        (norm_prod_deltaCoord_le_m hD_ge10 (by linarith) hZD hθ he1 he2 (hPQ_bd q hq P hP).1 hv hms) (norm_nonneg _) (by norm_num)
                  _ = _ := by ring
              exact mul_le_mul_of_nonneg_right hpref (norm_nonneg _)
            rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
            have htot : ‖vCoef_m D_next θ e₁ e₂ Γ_θ (P_q q) ms y‖ * |∑ n ∈ I_hvy q, ζ (y - (n : ℝ))| *
                  ‖hQm_m D_next θ e₁ e₂ φ_prev a b_prev (S_q q) (P_q q) ms v y‖ ≤
                K_hvy * ∑ P ∈ S_q q, ‖φ_prev (y - piProj (capOmega_m D_next θ e₁ e₂ v) (P - P_q q))‖ := by
              calc _ ≤ (C_Γ_tail / H₀ ^ N_tail) * 1 * ((30 ^ (4 : ℕ) : ℝ) * ∑ P ∈ S_q q, ‖φ_prev _‖) :=
                  mul_le_mul (mul_le_mul hv_tail hζ_le1 (abs_nonneg _) (by positivity)) hhq_le (norm_nonneg _) (by positivity)
                _ = _ := by dsimp only [K_hvy]; ring
            have hsq := (pow_le_pow_left₀ (by positivity) htot 2).trans_eq (mul_pow _ _ 2)
            have hcs := Finset.sum_mul_sq_le_sq_mul_sq (S_q q) (fun _ => (1 : ℝ))
              (fun P => ‖φ_prev (y - piProj (capOmega_m D_next θ e₁ e₂ v) (P - P_q q))‖)
            simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
            calc (‖vCoef_m D_next θ e₁ e₂ Γ_θ (P_q q) ms y‖ * |∑ n ∈ I_hvy q, ζ (y - (n : ℝ))| *
                  ‖hQm_m D_next θ e₁ e₂ φ_prev a b_prev (S_q q) (P_q q) ms v y‖) ^ 2 ≤
                  K_hvy ^ 2 * (((S_q q).card : ℝ) * ∑ P ∈ S_q q, ‖φ_prev (y - piProj (capOmega_m D_next θ e₁ e₂ v) (P - P_q q))‖ ^ 2) :=
                  hsq.trans (mul_le_mul_of_nonneg_left hcs (sq_nonneg _))
              _ = _ := by ring
        have hterm : ∀ P ∈ S_q q, Integrable (fun y : ℝ => ‖φ_prev (y - piProj (capOmega_m D_next θ e₁ e₂ v) (P - P_q q))‖ ^ 2) volume ∧
            ∫ y : ℝ, ‖φ_prev (y - piProj (capOmega_m D_next θ e₁ e₂ v) (P - P_q q))‖ ^ 2 = I_prev2 := by
          intro P _; set sP := piProj (capOmega_m D_next θ e₁ e₂ v) (P - P_q q)
          have hmp := measurePreserving_add_right (volume : Measure ℝ) (-sP)
          have hint := ((hmp.integrable_comp_emb (Homeomorph.addRight (-sP)).measurableEmbedding).mpr hφp_sq).congr
            (Eventually.of_forall fun y => by show ‖φ_prev (y + -sP)‖ ^ 2 = ‖φ_prev (y - sP)‖ ^ 2; rw [← sub_eq_add_neg])
          have hval : ∫ y : ℝ, ‖φ_prev (y - sP)‖ ^ 2 = I_prev2 := by
            have := hmp.integral_comp (Homeomorph.addRight (-sP)).measurableEmbedding (fun u => ‖φ_prev u‖ ^ 2)
            simpa [sub_eq_add_neg] using this
          exact ⟨hint, hval⟩
        obtain ⟨hsum_int, hsum_eq⟩ := integral_finset_sum_m (S_q q) _ fun P hP => (hterm P hP).1
        have hF_int : Integrable (fun y : ℝ => ‖vCoef_m D_next θ e₁ e₂ Γ_θ (P_q q) ms y * ((∑ n ∈ I_hvy q, ζ (y - (n : ℝ)) : ℝ) : ℂ) *
            hQm_m D_next θ e₁ e₂ φ_prev a b_prev (S_q q) (P_q q) ms v y‖ ^ 2) volume :=
          (hsum_int.const_mul _).mono'
            ((((continuous_vCoef_m D_next θ e₁ e₂ Γ_θ (P_q q) ms).mul (Complex.continuous_ofReal.comp (hζ_cont_sum (I_hvy q)))).mul
              (continuous_snd_slice_m (continuous_hQm_m D_next θ e₁ e₂ φ_prev a b_prev hb_cont (S_q q) (P_q q) ms) v)).norm.pow 2).aestronglyMeasurable
            (Eventually.of_forall fun y => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt y)
        refine ⟨hF_int, ?_⟩
        calc ∫ y : ℝ, ‖vCoef_m D_next θ e₁ e₂ Γ_θ (P_q q) ms y * ((∑ n ∈ I_hvy q, ζ (y - (n : ℝ)) : ℝ) : ℂ) *
                hQm_m D_next θ e₁ e₂ φ_prev a b_prev (S_q q) (P_q q) ms v y‖ ^ 2 ≤
              ∫ y : ℝ, K_hvy ^ 2 * ((S_q q).card : ℝ) * ∑ P ∈ S_q q, ‖φ_prev (y - piProj (capOmega_m D_next θ e₁ e₂ v) (P - P_q q))‖ ^ 2 :=
            integral_mono hF_int (hsum_int.const_mul _) hpt
          _ = K_hvy ^ 2 * ((S_q q).card : ℝ) * ∑ P ∈ S_q q, ∫ y : ℝ, ‖φ_prev (y - piProj (capOmega_m D_next θ e₁ e₂ v) (P - P_q q))‖ ^ 2 := by
            rw [integral_const_mul, hsum_eq]
          _ = B_hvy * ((S_q q).card : ℝ) ^ 2 := by
            rw [Finset.sum_congr rfl fun P hP => (hterm P hP).2, Finset.sum_const, nsmul_eq_mul]; dsimp only [B_hvy, K_hvy]; ring)
      (hmeas_w (fun q y => ∑ n ∈ I_hvy q, ζ (y - (n : ℝ))) fun q _ => ⟨hζ_cont_sum (I_hvy q), fun y => by
        have hb := sum_zeta_subset_le_one ζ hζ_bd hζ_supp hζ_sum (I_hvy q) y; rw [abs_of_nonneg hb.1]; exact hb.2⟩)
    refine ⟨hcl.1, hcl.2.trans ?_⟩
    have hscale_hvy : (S_X.card : ℝ) ^ 2 / H₀ ^ (2 * N_tail) ≤ 1 / V ^ (12 : ℕ) :=
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hSX_card 2) (by positivity)).trans hH₀_tail
    calc 36 * I_φ1 ^ 2 * B_hvy * (S_X.card : ℝ) ^ 3 =
          36 * I_φ1 ^ 2 * ((C_Γ_tail * (30 ^ (4 : ℕ) : ℝ)) ^ 2 * I_prev2) *
            ((S_X.card : ℝ) ^ 2 / H₀ ^ (2 * N_tail)) * (S_X.card : ℝ) := by
          dsimp only [B_hvy]; have hpow : (H₀ ^ N_tail) ^ 2 = H₀ ^ (2 * N_tail) := by rw [← pow_mul, mul_comm]
          rw [mul_pow, div_pow, hpow]; ring
      _ ≤ 36 * I_φ1 ^ 2 * ((C_Γ_tail * (30 ^ (4 : ℕ) : ℝ)) ^ 2 * I_prev2) * (1 / V ^ (12 : ℕ)) * (S_X.card : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hscale_hvy (by positivity)) (Nat.cast_nonneg _)
      _ = _ := by ring

set_option maxHeartbeats 600000 in
/-- Sublemma 4: `L^2(D6 × ℝ)` bound for the non-heavy sum `T_nh ms` via `oscillatory_inner_prod_3d` + `gram_l2_bound_of_decay6`. -/
private lemma glue3_nh_l2_3d
    {ι : Type*} [DecidableEq ι]
    (φ_prev φ_L2 : SchwartzMap ℝ ℂ) {M_φL2 : ℝ} (hM_φL2 : 1 ≤ M_φL2) (hφL2_bd : ∀ u, ‖φ_L2 u‖ ≤ M_φL2)
    (hyoung : ∀ (F : ℝ → ℂ), Continuous F → Integrable (fun y : ℝ => ‖F y‖ ^ 2) volume →
      Integrable (fun t : ℝ => ‖∫ y : ℝ, φ_L2 (t - y) * F y‖ ^ 2) volume ∧
      ∫ t : ℝ, ‖∫ y : ℝ, φ_L2 (t - y) * F y‖ ^ 2 ≤ (∫ s : ℝ, ‖φ_L2 s‖) ^ 2 * ∫ y : ℝ, ‖F y‖ ^ 2)
    {C_osc C_g_fac : ℝ} (hC_osc : 1 ≤ C_osc) (hC_g_fac : 0 ≤ C_g_fac)
    (hosc : ∀ {D : ℝ}, 10 ≤ D → ∀ {θ e₁ e₂ : Space 3},
      ‖θ‖ = 1 → ‖e₁‖ = 1 → ‖e₂‖ = 1 →
      inner ℝ θ e₁ = 0 → inner ℝ θ e₂ = 0 → inner ℝ e₁ e₂ = 0 →
      (∀ y : Space 3, y = inner ℝ y θ • θ + inner ℝ y e₁ • e₁ + inner ℝ y e₂ • e₂) →
      ∀ (g₁ g₂ : (ℝ × ℝ) → ℝ → ℂ) {M₁ M₂ : ℝ}, 0 ≤ M₁ → 0 ≤ M₂ →
        Continuous (fun p : (ℝ × ℝ) × ℝ => g₁ p.1 p.2) →
        Continuous (fun p : (ℝ × ℝ) × ℝ => g₂ p.1 p.2) →
        (∀ v y, (21 / 5 < v.1 ^ 2 + v.2 ^ 2 ∨ 2 < |y|) → g₁ v y = 0) →
        (∀ v y, (21 / 5 < v.1 ^ 2 + v.2 ^ 2 ∨ 2 < |y|) → g₂ v y = 0) →
        (∀ v₂ : ℝ, v₂ ^ 2 < 6 →
          (∀ s, s ^ 2 + v₂ ^ 2 < 6 → ∀ y ∈ Set.Icc (-2 : ℝ) 2,
            ContDiffAt ℝ (6 : WithTop ℕ∞) (fun t => g₁ (t, v₂) y) s ∧
            ContDiffAt ℝ (6 : WithTop ℕ∞) (fun t => g₂ (t, v₂) y) s) ∧
          (∀ k ≤ 6,
            ContinuousOn (fun p : ℝ × ℝ => iteratedDeriv k (fun t => g₁ (t, v₂) p.2) p.1) ({s | s ^ 2 + v₂ ^ 2 < 6} ×ˢ Set.Icc (-2 : ℝ) 2) ∧
            ContinuousOn (fun p : ℝ × ℝ => iteratedDeriv k (fun t => g₂ (t, v₂) p.2) p.1) ({s | s ^ 2 + v₂ ^ 2 < 6} ×ˢ Set.Icc (-2 : ℝ) 2)) ∧
          (∀ k ≤ 6, ∀ s, s ^ 2 + v₂ ^ 2 < 6 → ∀ y ∈ Set.Icc (-2 : ℝ) 2,
            ‖iteratedDeriv k (fun t => g₁ (t, v₂) y) s‖ ≤ M₁ ∧
            ‖iteratedDeriv k (fun t => g₂ (t, v₂) y) s‖ ≤ M₂)) →
        (∀ v₁ : ℝ, v₁ ^ 2 < 6 →
          (∀ s, v₁ ^ 2 + s ^ 2 < 6 → ∀ y ∈ Set.Icc (-2 : ℝ) 2,
            ContDiffAt ℝ (6 : WithTop ℕ∞) (fun t => g₁ (v₁, t) y) s ∧
            ContDiffAt ℝ (6 : WithTop ℕ∞) (fun t => g₂ (v₁, t) y) s) ∧
          (∀ k ≤ 6,
            ContinuousOn (fun p : ℝ × ℝ => iteratedDeriv k (fun t => g₁ (v₁, t) p.2) p.1) ({s | v₁ ^ 2 + s ^ 2 < 6} ×ˢ Set.Icc (-2 : ℝ) 2) ∧
            ContinuousOn (fun p : ℝ × ℝ => iteratedDeriv k (fun t => g₂ (v₁, t) p.2) p.1) ({s | v₁ ^ 2 + s ^ 2 < 6} ×ˢ Set.Icc (-2 : ℝ) 2)) ∧
          (∀ k ≤ 6, ∀ s, v₁ ^ 2 + s ^ 2 < 6 → ∀ y ∈ Set.Icc (-2 : ℝ) 2,
            ‖iteratedDeriv k (fun t => g₁ (v₁, t) y) s‖ ≤ M₁ ∧
            ‖iteratedDeriv k (fun t => g₂ (v₁, t) y) s‖ ≤ M₂)) →
        ∀ (P₁ P₂ : Param 3),
          |inner ℝ (chartL_m D θ (P₁ - P₂)).1 θ| ≤ 2 →
          Integrable (fun p : (ℝ × ℝ) × ℝ =>
            (∫ y : ℝ, φ_L2 (p.2 - piProj (capOmega_m D θ e₁ e₂ p.1) P₁ - y) * g₁ p.1 y) *
              star (∫ y : ℝ, φ_L2 (p.2 - piProj (capOmega_m D θ e₁ e₂ p.1) P₂ - y) * g₂ p.1 y)) volume →
          ‖∫ p : (ℝ × ℝ) × ℝ,
            (∫ y : ℝ, φ_L2 (p.2 - piProj (capOmega_m D θ e₁ e₂ p.1) P₁ - y) * g₁ p.1 y) *
              star (∫ y : ℝ, φ_L2 (p.2 - piProj (capOmega_m D θ e₁ e₂ p.1) P₂ - y) * g₂ p.1 y)‖ ≤
            C_osc * M₁ * M₂ / (1 + ‖chartL_m D θ (P₁ - P₂)‖) ^ 6)
    (hsum_nh_cubes : ∀ (Iset : Finset (ι × ℤ)) (W : (ι × ℤ) → Param 3) (α : (ι × ℤ) → ℝ),
      (∀ i ∈ Iset, 0 ≤ α i) → ∀ {H₀ M_cube : ℝ}, 1 ≤ H₀ → 0 ≤ M_cube →
      (∀ c : CubeIdx3, ∑ i ∈ Iset.filter (fun i => cubeIdxH0_m H₀ (W i) = c), α i ≤ M_cube) →
      ∀ W₀ : Param 3, ∑ i ∈ Iset, α i / (1 + ‖W₀ - W i‖) ^ 6 ≤ 2000 * M_cube)
    (hgram : ∀ (Iset : Finset (ι × ℤ)) (U : (ι × ℤ) → (ℝ × ℝ) → ℝ → ℂ) (W : (ι × ℤ) → Param 3) (α : (ι × ℤ) → ℝ),
      (∀ i ∈ Iset, 0 ≤ α i) → ∀ {C_gram H₀ M_cube : ℝ}, 0 ≤ C_gram → 1 ≤ H₀ → 0 ≤ M_cube →
      (∀ i ∈ Iset, ∀ j ∈ Iset, Integrable (fun p : (ℝ × ℝ) × ℝ => U i p.1 p.2 * star (U j p.1 p.2)) volume) →
      (∀ i ∈ Iset, ∀ j ∈ Iset, ‖∫ p : (ℝ × ℝ) × ℝ, U i p.1 p.2 * star (U j p.1 p.2)‖ ≤
        C_gram * α i * α j / (1 + ‖W i - W j‖) ^ 6) →
      (∀ W₀ : Param 3, ∑ j ∈ Iset, α j / (1 + ‖W₀ - W j‖) ^ 6 ≤ 2000 * M_cube) →
      ∫ p : (ℝ × ℝ) × ℝ, ‖∑ i ∈ Iset, U i p.1 p.2‖ ^ 2 ≤ (2000 * C_gram * M_cube) * ∑ i ∈ Iset, α i)
    {D_next lam H₀ : ℝ} (hD_ge10 : 10 ≤ D_next) (hlam : 0 < lam) (hH₀ : 100 ≤ H₀)
    {θ e₁ e₂ : Space 3} (hθ : ‖θ‖ = 1) (he1 : ‖e₁‖ = 1) (he2 : ‖e₂‖ = 1)
    (hθ1 : inner ℝ θ e₁ = 0) (hθ2 : inner ℝ θ e₂ = 0) (h12 : inner ℝ e₁ e₂ = 0)
    (hframe : ∀ y : Space 3, y = inner ℝ y θ • θ + inner ℝ y e₁ • e₁ + inner ℝ y e₂ • e₂)
    (ψ_θ : Space 3 → ℝ) (Γ_θ : SchwartzMap (Param 3) ℂ) (ℬ_θ : Finset CubeIdx3) (ζ : ℝ → ℝ)
    (A_X : Finset ι) (I_n : Finset ℤ) (S_q : ι → Finset (Param 3)) (P_q : ι → Param 3)
    (hPq_X : ∀ q₁ ∈ A_X, ∀ q₂ ∈ A_X, |inner ℝ (chartL_m D_next θ (P_q q₁ - P_q q₂)).1 θ| ≤ 2)
    (a : Param 3 → ℂ) (b_prev : Param 3 → Space 3 → ℂ)
    (α : ι → ℤ → ℝ) (hα_nn : ∀ q ∈ A_X, ∀ n ∈ I_n, 0 ≤ α q n)
    (hnonheavy : ∀ c : CubeIdx3, c ∉ ℬ_θ →
      ∑ p ∈ (A_X ×ˢ I_n).filter (fun p => cubeIdxH0_m H₀ (Wq_m D_next θ (P_q p.1) (p.2 : ℝ)) = c), α p.1 p.2 ≤ lam * H₀)
    (ms : MSIdx)
    (hpack : ∀ q ∈ A_X, ∀ n ∈ I_n,
      let g : (ℝ × ℝ) → ℝ → ℂ := fun v y =>
        (ψ_θ (capOmega_m D_next θ e₁ e₂ v) : ℂ) * vCoef_m D_next θ e₁ e₂ Γ_θ (P_q q) ms ((n : ℝ) + y) * (ζ y : ℂ) *
          hQm_m D_next θ e₁ e₂ φ_prev a b_prev (S_q q) (P_q q) ms v ((n : ℝ) + y)
      Continuous (fun p : (ℝ × ℝ) × ℝ => g p.1 p.2) ∧
      (∀ v y, (21 / 5 < v.1 ^ 2 + v.2 ^ 2 ∨ 2 < |y|) → g v y = 0) ∧
      (∀ v₂ : ℝ, v₂ ^ 2 < 6 →
        (∀ s, s ^ 2 + v₂ ^ 2 < 6 → ∀ y ∈ Set.Icc (-2 : ℝ) 2, ContDiffAt ℝ (6 : WithTop ℕ∞) (fun t => g (t, v₂) y) s) ∧
        (∀ k ≤ 6, ContinuousOn (fun p : ℝ × ℝ => iteratedDeriv k (fun t => g (t, v₂) p.2) p.1) ({s | s ^ 2 + v₂ ^ 2 < 6} ×ˢ Set.Icc (-2 : ℝ) 2)) ∧
        (∀ k ≤ 6, ∀ s, s ^ 2 + v₂ ^ 2 < 6 → ∀ y ∈ Set.Icc (-2 : ℝ) 2, ‖iteratedDeriv k (fun t => g (t, v₂) y) s‖ ≤ C_g_fac * α q n)) ∧
      (∀ v₁ : ℝ, v₁ ^ 2 < 6 →
        (∀ s, v₁ ^ 2 + s ^ 2 < 6 → ∀ y ∈ Set.Icc (-2 : ℝ) 2, ContDiffAt ℝ (6 : WithTop ℕ∞) (fun t => g (v₁, t) y) s) ∧
        (∀ k ≤ 6, ContinuousOn (fun p : ℝ × ℝ => iteratedDeriv k (fun t => g (v₁, t) p.2) p.1) ({s | v₁ ^ 2 + s ^ 2 < 6} ×ˢ Set.Icc (-2 : ℝ) 2)) ∧
        (∀ k ≤ 6, ∀ s, v₁ ^ 2 + s ^ 2 < 6 → ∀ y ∈ Set.Icc (-2 : ℝ) 2, ‖iteratedDeriv k (fun t => g (v₁, t) y) s‖ ≤ C_g_fac * α q n))) :
    let I_nh : Finset (ι × ℤ) := (A_X ×ˢ I_n).filter (fun p => cubeIdxH0_m H₀ (Wq_m D_next θ (P_q p.1) (p.2 : ℝ)) ∉ ℬ_θ)
    Integrable (fun p : (ℝ × ℝ) × ℝ => ‖T_nh_m D_next θ e₁ e₂ φ_prev φ_L2 ψ_θ Γ_θ ζ S_q P_q a b_prev I_nh ms p.1 p.2‖ ^ 2)
      ((volume.restrict D6_m).prod volume) ∧
    ∫ p : (ℝ × ℝ) × ℝ, ‖T_nh_m D_next θ e₁ e₂ φ_prev φ_L2 ψ_θ Γ_θ ζ S_q P_q a b_prev I_nh ms p.1 p.2‖ ^ 2
      ∂((volume.restrict D6_m).prod volume) ≤
      (2000 * (C_osc * C_g_fac ^ 2)) * (lam * H₀) * ∑ q ∈ A_X, ∑ n ∈ I_n, α q n := by
  intro I_nh
  let I_φ1 : ℝ := ∫ s : ℝ, ‖φ_L2 s‖
  let g_p : (ι × ℤ) → (ℝ × ℝ) → ℝ → ℂ := fun p v y =>
    (ψ_θ (capOmega_m D_next θ e₁ e₂ v) : ℂ) * vCoef_m D_next θ e₁ e₂ Γ_θ (P_q p.1) ms ((p.2 : ℝ) + y) * (ζ y : ℂ) *
      hQm_m D_next θ e₁ e₂ φ_prev a b_prev (S_q p.1) (P_q p.1) ms v ((p.2 : ℝ) + y)
  let P_pt : (ι × ℤ) → Param 3 := fun p => P_q p.1 + ((0 : Space 3), (p.2 : ℝ))
  set U_p := U_p_m D_next θ e₁ e₂ φ_prev φ_L2 ψ_θ Γ_θ ζ S_q P_q a b_prev ms
  set T_nh := T_nh_m D_next θ e₁ e₂ φ_prev φ_L2 ψ_θ Γ_θ ζ S_q P_q a b_prev I_nh ms
  have hW_eq : ∀ p : ι × ℤ, chartL_m D_next θ (P_pt p) = Wq_m D_next θ (P_q p.1) (p.2 : ℝ) := fun p => by
    dsimp only [chartL_m, P_pt, Wq_m, piProj]; ext1
    · simp
    · simp; ring
  have hU_cont : ∀ p ∈ I_nh, Continuous (fun r : (ℝ × ℝ) × ℝ => U_p p r.1 r.2) := by
    intro p hp
    have hm := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
    obtain ⟨hgc, hgs, hg1, _⟩ := hpack p.1 hm.1 p.2 hm.2
    have hgc' : Continuous (fun r : (ℝ × ℝ) × ℝ => g_p p r.1 r.2) := hgc
    have hgs' : ∀ v y, (21 / 5 < v.1 ^ 2 + v.2 ^ 2 ∨ 2 < |y|) → g_p p v y = 0 := hgs
    have hMg_nn : 0 ≤ C_g_fac * α p.1 p.2 := mul_nonneg hC_g_fac (hα_nn p.1 hm.1 p.2 hm.2)
    have hgp_bd : ∀ v y, ‖g_p p v y‖ ≤ (Set.Icc (-2 : ℝ) 2).indicator (fun _ => C_g_fac * α p.1 p.2) y := by
      intro v y; rw [Set.indicator_apply]; split_ifs with hy
      · by_cases hv : v.1 ^ 2 + v.2 ^ 2 < 6
        · have h0 := (hg1 v.2 (by nlinarith only [sq_nonneg v.1, hv])).2.2 0 (by omega) v.1 hv y hy
          rw [iteratedDeriv_zero] at h0; exact h0
        · push Not at hv; rw [hgs' v y (Or.inl (by linarith)), norm_zero]; exact hMg_nn
      · have hgt : 2 < |y| := by
          rw [Set.mem_Icc, not_and_or, not_le, not_le] at hy
          rcases hy with h1 | h2
          · rw [abs_of_neg (by linarith)]; linarith
          · rw [abs_of_pos (by linarith)]; linarith
        rw [hgs' v y (Or.inr hgt), norm_zero]
    let bound : ℝ → ℝ := (Set.Icc (-2 : ℝ) 2).indicator (fun _ => M_φL2 * (C_g_fac * α p.1 p.2))
    have hbound_int : Integrable bound volume :=
      (integrableOn_const (by simp : (volume : Measure ℝ) (Set.Icc (-2 : ℝ) 2) ≠ ⊤)).integrable_indicator measurableSet_Icc
    refine continuous_iff_continuousAt.mpr fun r₀ => continuousAt_of_dominated (bound := bound) ?_ ?_ hbound_int ?_
    · exact Eventually.of_forall fun r =>
        ((φ_L2.continuous.comp (continuous_const.sub continuous_id)).mul (hgc'.comp (continuous_const.prodMk continuous_id))).aestronglyMeasurable
    · refine Eventually.of_forall fun r => Eventually.of_forall fun y => ?_
      rw [norm_mul]
      have h1 := hφL2_bd (r.2 - piProj (capOmega_m D_next θ e₁ e₂ r.1) (P_pt p) - y)
      have h2 := hgp_bd r.1 y
      dsimp only [bound]; rw [Set.indicator_apply] at h2 ⊢; split_ifs at h2 ⊢
      · exact mul_le_mul h1 h2 (norm_nonneg _) (by linarith)
      · rw [le_antisymm h2 (norm_nonneg _), mul_zero]
    · refine Eventually.of_forall fun y => ?_
      have hpi : Continuous (fun r : (ℝ × ℝ) × ℝ => r.2 - piProj (capOmega_m D_next θ e₁ e₂ r.1) (P_pt p) - y) := by
        unfold piProj
        exact (continuous_snd.sub (continuous_const.add ((innerSL ℝ (P_pt p).1).continuous.comp ((continuous_capOmega_m D_next θ e₁ e₂).comp continuous_fst)))).sub continuous_const
      exact ((φ_L2.continuous.comp hpi).mul (hgc'.comp (continuous_fst.prodMk continuous_const))).continuousAt
  have hU_l2_int : ∀ p ∈ I_nh, Integrable (fun r : (ℝ × ℝ) × ℝ => ‖U_p p r.1 r.2‖ ^ 2) volume := by
    intro p hp
    have hm := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
    obtain ⟨hgc, hgs, hg1, _⟩ := hpack p.1 hm.1 p.2 hm.2
    have hgc' : Continuous (fun r : (ℝ × ℝ) × ℝ => g_p p r.1 r.2) := hgc
    have hgs' : ∀ v y, (21 / 5 < v.1 ^ 2 + v.2 ^ 2 ∨ 2 < |y|) → g_p p v y = 0 := hgs
    have hm_sq : AEStronglyMeasurable (fun r : (ℝ × ℝ) × ℝ => ‖U_p p r.1 r.2‖ ^ 2) (volume.prod volume) :=
      ((hU_cont p hp).norm.pow 2).aestronglyMeasurable
    rw [Measure.volume_eq_prod (α := ℝ × ℝ) (β := ℝ), integrable_prod_iff hm_sq]
    have hfib : ∀ v : ℝ × ℝ, Integrable (fun t : ℝ => ‖U_p p v t‖ ^ 2) volume ∧
        ∫ t : ℝ, ‖U_p p v t‖ ^ 2 ≤ D6_m.indicator (fun _ => I_φ1 ^ 2 * (4 * (C_g_fac * α p.1 p.2) ^ 2)) v := by
      intro v
      by_cases hv : v ∈ D6_m
      · have hg_l2 : Integrable (fun y : ℝ => ‖g_p p v y‖ ^ 2) volume ∧ ∫ y : ℝ, ‖g_p p v y‖ ^ 2 ≤ 4 * (C_g_fac * α p.1 p.2) ^ 2 := by
          let dom : ℝ → ℝ := (Set.Icc (-2 : ℝ) 2).indicator (fun _ => (C_g_fac * α p.1 p.2) ^ 2)
          have hdom_int : Integrable dom volume :=
            (integrableOn_const (by simp : (volume : Measure ℝ) (Set.Icc (-2 : ℝ) 2) ≠ ⊤)).integrable_indicator measurableSet_Icc
          have hpt : ∀ y : ℝ, ‖g_p p v y‖ ^ 2 ≤ dom y := by
            intro y; dsimp only [dom]; rw [Set.indicator_apply]; split_ifs with hy
            · have h0 := (hg1 v.2 (by nlinarith only [sq_nonneg v.1, show v.1 ^ 2 + v.2 ^ 2 < 6 from hv])).2.2 0 (by omega) v.1 hv y hy
              rw [iteratedDeriv_zero] at h0; exact pow_le_pow_left₀ (norm_nonneg _) h0 2
            · have hgt : 2 < |y| := by
                rw [Set.mem_Icc, not_and_or, not_le, not_le] at hy
                rcases hy with h1 | h2
                · rw [abs_of_neg (by linarith)]; linarith
                · rw [abs_of_pos (by linarith)]; linarith
              rw [hgs' v y (Or.inr hgt), norm_zero]; norm_num
          have hgc_v : Continuous (g_p p v) := continuous_snd_slice_m hgc' v
          have hint : Integrable (fun y : ℝ => ‖g_p p v y‖ ^ 2) volume :=
            hdom_int.mono' (hgc_v.norm.pow 2).aestronglyMeasurable
              (Eventually.of_forall fun y => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt y)
          refine ⟨hint, (integral_mono hint hdom_int hpt).trans (le_of_eq ?_)⟩
          dsimp only [dom]; rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by norm_num)]; ring
        have hgc_v : Continuous (g_p p v) := continuous_snd_slice_m hgc' v
        obtain ⟨hy_int, hy_bd⟩ := hyoung (g_p p v) hgc_v hg_l2.1
        set sP := piProj (capOmega_m D_next θ e₁ e₂ v) (P_pt p)
        have hmp := measurePreserving_add_right (volume : Measure ℝ) (-sP)
        have hsh : Integrable (fun t : ℝ => ‖U_p p v t‖ ^ 2) volume :=
          ((hmp.integrable_comp_emb (Homeomorph.addRight (-sP)).measurableEmbedding).mpr hy_int).congr
            (Eventually.of_forall fun t => by
              change ‖∫ y : ℝ, φ_L2 ((t + -sP) - y) * g_p p v y‖ ^ 2 = ‖U_p_m D_next θ e₁ e₂ φ_prev φ_L2 ψ_θ Γ_θ ζ S_q P_q a b_prev ms p v t‖ ^ 2
              unfold U_p_m; simp only [sub_eq_add_neg]; rfl)
        have hval : ∫ t : ℝ, ‖U_p p v t‖ ^ 2 = ∫ t : ℝ, ‖∫ y : ℝ, φ_L2 (t - y) * g_p p v y‖ ^ 2 := by
          have h1 := hmp.integral_comp (Homeomorph.addRight (-sP)).measurableEmbedding (fun u => ‖∫ y : ℝ, φ_L2 (u - y) * g_p p v y‖ ^ 2)
          rw [← h1]
          refine integral_congr_ae (Eventually.of_forall fun t => ?_)
          change ‖U_p_m D_next θ e₁ e₂ φ_prev φ_L2 ψ_θ Γ_θ ζ S_q P_q a b_prev ms p v t‖ ^ 2 = ‖∫ y : ℝ, φ_L2 ((t + -sP) - y) * g_p p v y‖ ^ 2
          unfold U_p_m; simp only [sub_eq_add_neg]; rfl
        refine ⟨hsh, ?_⟩
        rw [Set.indicator_of_mem hv, hval]
        exact hy_bd.trans (mul_le_mul_of_nonneg_left hg_l2.2 (sq_nonneg _))
      · have hv0 : ∀ t : ℝ, U_p p v t = 0 := fun t => by
          dsimp only [U_p]; unfold U_p_m
          have hge : 21 / 5 < v.1 ^ 2 + v.2 ^ 2 := by
            have : 6 ≤ v.1 ^ 2 + v.2 ^ 2 := by by_contra hlt; push Not at hlt; exact hv hlt
            linarith
          have h0 : ∀ y : ℝ, g_p p v y = 0 := fun y => hgs' v y (Or.inl hge)
          change ∫ y : ℝ, φ_L2 (t - piProj (capOmega_m D_next θ e₁ e₂ v) (P_pt p) - y) * g_p p v y = 0
          simp [h0]
        simp_rw [hv0, norm_zero, show (0 : ℝ) ^ 2 = 0 by norm_num]
        exact ⟨integrable_zero _ _ _, by simp [Set.indicator_of_notMem hv]⟩
    refine ⟨Eventually.of_forall fun v => (hfib v).1, ?_⟩
    refine ((integrableOn_const D6_fin_m : IntegrableOn (fun _ : ℝ × ℝ => I_φ1 ^ 2 * (4 * (C_g_fac * α p.1 p.2) ^ 2)) D6_m volume).integrable_indicator D6_meas_m).mono'
      (((hU_cont p hp).norm.pow 2).aestronglyMeasurable.norm.integral_prod_right')
      (Eventually.of_forall fun v => by
        rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
        simp_rw [Real.norm_of_nonneg (sq_nonneg _)]; exact (hfib v).2)
  have hU_prod_int : ∀ p₁ ∈ I_nh, ∀ p₂ ∈ I_nh,
      Integrable (fun r : (ℝ × ℝ) × ℝ => U_p p₁ r.1 r.2 * star (U_p p₂ r.1 r.2)) volume := by
    intro p₁ hp₁ p₂ hp₂
    refine ((hU_l2_int p₁ hp₁).add (hU_l2_int p₂ hp₂)).mono'
      ((hU_cont p₁ hp₁).mul (continuous_star.comp (hU_cont p₂ hp₂))).aestronglyMeasurable
      (Eventually.of_forall fun r => ?_)
    rw [norm_mul, norm_star]
    show ‖U_p p₁ r.1 r.2‖ * ‖U_p p₂ r.1 r.2‖ ≤ ‖U_p p₁ r.1 r.2‖ ^ 2 + ‖U_p p₂ r.1 r.2‖ ^ 2
    nlinarith only [sq_nonneg (‖U_p p₁ r.1 r.2‖ - ‖U_p p₂ r.1 r.2‖), norm_nonneg (U_p p₁ r.1 r.2), norm_nonneg (U_p p₂ r.1 r.2)]
  have hU_inner_bd : ∀ p₁ ∈ I_nh, ∀ p₂ ∈ I_nh,
      ‖∫ r : (ℝ × ℝ) × ℝ, U_p p₁ r.1 r.2 * star (U_p p₂ r.1 r.2)‖ ≤
        (C_osc * C_g_fac ^ 2) * α p₁.1 p₁.2 * α p₂.1 p₂.2 / (1 + ‖Wq_m D_next θ (P_q p₁.1) (p₁.2 : ℝ) - Wq_m D_next θ (P_q p₂.1) (p₂.2 : ℝ)‖) ^ 6 := by
    intro p₁ hp₁ p₂ hp₂
    have hm1 := Finset.mem_product.mp (Finset.mem_filter.mp hp₁).1
    have hm2 := Finset.mem_product.mp (Finset.mem_filter.mp hp₂).1
    obtain ⟨h1c, h1s, h1v1, h1v2⟩ := hpack p₁.1 hm1.1 p₁.2 hm1.2
    obtain ⟨h2c, h2s, h2v1, h2v2⟩ := hpack p₂.1 hm2.1 p₂.2 hm2.2
    have ha'_bd : |inner ℝ (chartL_m D_next θ (P_pt p₁ - P_pt p₂)).1 θ| ≤ 2 := by
      have hfst : (P_pt p₁ - P_pt p₂).1 = (P_q p₁.1 - P_q p₂.1).1 := by simp [P_pt]
      have heq : (chartL_m D_next θ (P_pt p₁ - P_pt p₂)).1 = (chartL_m D_next θ (P_q p₁.1 - P_q p₂.1)).1 := by dsimp only [chartL_m]; rw [hfst]
      rw [heq]; exact hPq_X p₁.1 hm1.1 p₂.1 hm2.1
    have hlin_W : chartL_m D_next θ (P_pt p₁ - P_pt p₂) = Wq_m D_next θ (P_q p₁.1) (p₁.2 : ℝ) - Wq_m D_next θ (P_q p₂.1) (p₂.2 : ℝ) := by
      rw [← hW_eq p₁, ← hW_eq p₂]
      ext1
      · simp only [chartL_m, Prod.fst_sub, orthProj, inner_sub_left, smul_sub, sub_smul]; module
      · simp only [chartL_m, Prod.snd_sub, piProj, Prod.fst_sub, inner_sub_left]; ring
    have ho := hosc hD_ge10 hθ he1 he2 hθ1 hθ2 h12 hframe (g_p p₁) (g_p p₂)
      (mul_nonneg hC_g_fac (hα_nn p₁.1 hm1.1 p₁.2 hm1.2))
      (mul_nonneg hC_g_fac (hα_nn p₂.1 hm2.1 p₂.2 hm2.2))
      h1c h2c h1s h2s
      (fun v₂ hv₂ => ⟨fun s hs y hy => ⟨(h1v1 v₂ hv₂).1 s hs y hy, (h2v1 v₂ hv₂).1 s hs y hy⟩,
        fun k hk => ⟨(h1v1 v₂ hv₂).2.1 k hk, (h2v1 v₂ hv₂).2.1 k hk⟩,
        fun k hk s hs y hy => ⟨(h1v1 v₂ hv₂).2.2 k hk s hs y hy, (h2v1 v₂ hv₂).2.2 k hk s hs y hy⟩⟩)
      (fun v₁ hv₁ => ⟨fun s hs y hy => ⟨(h1v2 v₁ hv₁).1 s hs y hy, (h2v2 v₁ hv₁).1 s hs y hy⟩,
        fun k hk => ⟨(h1v2 v₁ hv₁).2.1 k hk, (h2v2 v₁ hv₁).2.1 k hk⟩,
        fun k hk s hs y hy => ⟨(h1v2 v₁ hv₁).2.2 k hk s hs y hy, (h2v2 v₁ hv₁).2.2 k hk s hs y hy⟩⟩)
      (P_pt p₁) (P_pt p₂) ha'_bd (hU_prod_int p₁ hp₁ p₂ hp₂)
    rw [hlin_W] at ho; exact ho.trans (le_of_eq (by ring))
  have hcube_nh : ∀ c : CubeIdx3,
      ∑ p ∈ I_nh.filter (fun p => cubeIdxH0_m H₀ (Wq_m D_next θ (P_q p.1) (p.2 : ℝ)) = c), α p.1 p.2 ≤ lam * H₀ := by
    intro c
    by_cases hc : c ∈ ℬ_θ
    · have hemp : I_nh.filter (fun p => cubeIdxH0_m H₀ (Wq_m D_next θ (P_q p.1) (p.2 : ℝ)) = c) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro p hp heq; exact (Finset.mem_filter.mp hp).2 (heq.symm ▸ hc)
      rw [hemp, Finset.sum_empty]; positivity
    · have hsub : I_nh.filter (fun p => cubeIdxH0_m H₀ (Wq_m D_next θ (P_q p.1) (p.2 : ℝ)) = c) ⊆
          (A_X ×ˢ I_n).filter (fun p => cubeIdxH0_m H₀ (Wq_m D_next θ (P_q p.1) (p.2 : ℝ)) = c) :=
        Finset.filter_subset_filter _ (Finset.filter_subset _ _)
      refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ => ?_).trans (hnonheavy c hc)
      have hm := Finset.mem_product.mp (Finset.mem_filter.mp hp).1; exact hα_nn p.1 hm.1 p.2 hm.2
  have hsum_nh := hsum_nh_cubes I_nh (fun p => Wq_m D_next θ (P_q p.1) (p.2 : ℝ)) (fun p => α p.1 p.2)
    (fun p hp => by have hm := Finset.mem_product.mp (Finset.mem_filter.mp hp).1; exact hα_nn p.1 hm.1 p.2 hm.2)
    (by linarith) (by positivity) hcube_nh
  have hgram_bd := hgram I_nh U_p (fun p => Wq_m D_next θ (P_q p.1) (p.2 : ℝ)) (fun p => α p.1 p.2)
    (fun p hp => by have hm := Finset.mem_product.mp (Finset.mem_filter.mp hp).1; exact hα_nn p.1 hm.1 p.2 hm.2)
    (H₀ := H₀) (by positivity) (by linarith) (by positivity) hU_prod_int hU_inner_bd hsum_nh
  have hTnh_global_int : Integrable (fun r : (ℝ × ℝ) × ℝ => ‖∑ p ∈ I_nh, U_p p r.1 r.2‖ ^ 2) volume := by
    have hpt : ∀ r : (ℝ × ℝ) × ℝ, ‖∑ p ∈ I_nh, U_p p r.1 r.2‖ ^ 2 ≤ (I_nh.card : ℝ) * ∑ p ∈ I_nh, ‖U_p p r.1 r.2‖ ^ 2 :=
      fun r => norm_sum_sq_le_card_m I_nh (fun p => U_p p r.1 r.2)
    have hsum_int := (integral_finset_sum_m (E := ℝ) (α := (ℝ × ℝ) × ℝ) (μ := volume) I_nh (fun p r => ‖U_p p r.1 r.2‖ ^ 2) hU_l2_int).1
    have hcont : Continuous (fun r : (ℝ × ℝ) × ℝ => ‖∑ p ∈ I_nh, U_p p r.1 r.2‖ ^ 2) :=
      (continuous_finset_sum_m (α := (ℝ × ℝ) × ℝ) (β := ι × ℤ) I_nh (fun p r => U_p p r.1 r.2) hU_cont).norm.pow 2
    exact (hsum_int.const_mul (I_nh.card : ℝ)).mono' hcont.aestronglyMeasurable
      (Eventually.of_forall fun r => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt r)
  have hTnh_eq_sum : (fun r : (ℝ × ℝ) × ℝ => ‖T_nh_m D_next θ e₁ e₂ φ_prev φ_L2 ψ_θ Γ_θ ζ S_q P_q a b_prev I_nh ms r.1 r.2‖ ^ 2) =
      fun r => ‖∑ p ∈ I_nh, U_p p r.1 r.2‖ ^ 2 := rfl
  rw [hTnh_eq_sum]
  refine ⟨prod_D6_eq_restrict_m ▸ hTnh_global_int.integrableOn, ?_⟩
  rw [prod_D6_eq_restrict_m]
  have hsum_α_le : ∑ p ∈ I_nh, α p.1 p.2 ≤ ∑ q ∈ A_X, ∑ n ∈ I_n, α q n := by
    rw [← Finset.sum_product']
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun p hp _ => by
      have hm := Finset.mem_product.mp hp; exact hα_nn p.1 hm.1 p.2 hm.2
  calc ∫ r in D6_m ×ˢ (Set.univ : Set ℝ), ‖∑ p ∈ I_nh, U_p p r.1 r.2‖ ^ 2 ≤ ∫ r : (ℝ × ℝ) × ℝ, ‖∑ p ∈ I_nh, U_p p r.1 r.2‖ ^ 2 :=
        setIntegral_le_integral hTnh_global_int (Eventually.of_forall fun _ => sq_nonneg _)
    _ ≤ (2000 * (C_osc * C_g_fac ^ 2) * (lam * H₀)) * ∑ p ∈ I_nh, α p.1 p.2 := hgram_bd
    _ ≤ (2000 * (C_osc * C_g_fac ^ 2) * (lam * H₀)) * ∑ q ∈ A_X, ∑ n ∈ I_n, α q n :=
        mul_le_mul_of_nonneg_left hsum_α_le (by positivity)
    _ = _ := by ring

set_option maxHeartbeats 600000 in
/-- Glue 3 Main Lemma: Single `X_next`-cube, single cap `θ` `L^2` bound for `(1 - Γ_θ) * waveSum`! -/
private lemma lem_3_3_l2_single_cube_cap_3d
    {ι : Type*} [DecidableEq ι]
    (φ_prev φ_L2 : SchwartzMap ℝ ℂ) {δ : ℝ}
    (ζ : ℝ → ℝ) (hζ_cd : ContDiff ℝ (∞ : WithTop ℕ∞) ζ)
    (hζ_bd : ∀ x, 0 ≤ ζ x ∧ ζ x ≤ 1) (hζ_supp : ∀ x, ζ x ≠ 0 → |x| < 5 / 4)
    (hζ_sum : ∀ x, ∑ n ∈ Finset.Icc (⌊x⌋ - 2) (⌊x⌋ + 2), ζ (x - (n : ℝ)) = 1)
    (hζ_cut : ∀ (N : ℕ) (x : ℝ), |x| ≤ (N : ℝ) - 2 → ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ζ (x - (n : ℝ)) = 1)
    {C_ψ C_pt C_c0 C_osc M_Γ C_Γ_tail : ℝ}
    (hC_ψ : 1 ≤ C_ψ) (hC_pt : 1 ≤ C_pt) (hC_c0 : 1 ≤ C_c0) (hC_osc : 1 ≤ C_osc)
    (hM_Γ : 1 ≤ M_Γ) (hC_Γ_tail : 1 ≤ C_Γ_tail)
    (htaylor5 : ∀ {f : Param 3 → ℂ}, ContDiff ℝ (∞ : WithTop ℕ∞) f →
      ∀ (W₀ H : Param 3) (c : Fin 4 → ℝ) (E : Fin 4 → Param 3),
        H = ∑ i : Fin 4, c i • E i →
        ∀ {M5 : ℝ}, 0 ≤ M5 → (∀ t ∈ Set.Icc (0 : ℝ) 1, ‖iteratedFDeriv ℝ 5 f (W₀ + t • H)‖ ≤ M5) →
        ‖f (W₀ + H) - ∑ m ∈ Finset.range 5, (((Nat.factorial m : ℝ)⁻¹ : ℝ) : ℂ) *
            ∑ σ : Fin m → Fin 4, ((∏ r : Fin m, c (σ r) : ℝ) : ℂ) *
              (iteratedFDeriv ℝ m f W₀) (fun r => E (σ r))‖ ≤ M5 * ‖H‖ ^ 5)
    (hconv1 : ∀ (w x : ℝ), φ_L2 (x - w) = ∫ y : ℝ, φ_L2 (x - y) * φ_prev (y - w))
    (hconv_slice : ∀ (Γ : SchwartzMap (Param 3) ℂ),
      (∀ ξ : Space 3, ∀ τ : ℝ, fourier4_m (fun w => Γ w) ξ τ ≠ 0 → ‖ξ‖ ≤ δ ∧ |τ| ≤ δ) →
      ∀ (m : ℕ) (W₀ : Param 3) (v : Fin m → Param 3) (w x : ℝ),
      (iteratedFDeriv ℝ m (fun P => Γ P) (W₀ + w • ((0 : Space 3), (1 : ℝ)))) v * φ_L2 (x - w) =
        ∫ y : ℝ, φ_L2 (x - y) * (((iteratedFDeriv ℝ m (fun P => Γ P) (W₀ + y • ((0 : Space 3), (1 : ℝ)))) v) * φ_prev (y - w)))
    (hyoung : ∀ (F : ℝ → ℂ), Continuous F → Integrable (fun y : ℝ => ‖F y‖ ^ 2) volume →
      Integrable (fun t : ℝ => ‖∫ y : ℝ, φ_L2 (t - y) * F y‖ ^ 2) volume ∧
      ∫ t : ℝ, ‖∫ y : ℝ, φ_L2 (t - y) * F y‖ ^ 2 ≤ (∫ s : ℝ, ‖φ_L2 s‖) ^ 2 * ∫ y : ℝ, ‖F y‖ ^ 2)
    (hconv_l2 : ∀ (A_X : Finset ι) (S_q : ι → Finset (Param 3)) (S_X : Finset (Param 3)),
      A_X.card ≤ S_X.card → ∑ q ∈ A_X, (S_q q).card ≤ S_X.card →
      ∀ (w_cap : ℝ × ℝ → ℝ), (∀ v, 0 ≤ w_cap v ∧ w_cap v ≤ 1) →
      ∀ (s_q : ι → (ℝ × ℝ) → ℝ) (F_q : ι → (ℝ × ℝ) → ℝ → ℂ) {B_tail : ℝ}, 0 ≤ B_tail →
      (∀ q ∈ A_X, ∀ v : ℝ × ℝ, v.1 ^ 2 + v.2 ^ 2 < 6 → Continuous (F_q q v)) →
      (∀ q ∈ A_X, ∀ v : ℝ × ℝ, v.1 ^ 2 + v.2 ^ 2 < 6 →
        Integrable (fun y : ℝ => ‖F_q q v y‖ ^ 2) volume ∧
        ∫ y : ℝ, ‖F_q q v y‖ ^ 2 ≤ B_tail * ((S_q q).card : ℝ) ^ 2) →
      AEStronglyMeasurable
        (fun p : (ℝ × ℝ) × ℝ => ‖(w_cap p.1 : ℂ) * ∑ q ∈ A_X, ∫ y : ℝ, φ_L2 (p.2 - s_q q p.1 - y) * F_q q p.1 y‖ ^ 2)
        ((volume.restrict D6_m).prod volume) →
      Integrable (fun p : (ℝ × ℝ) × ℝ =>
          ‖(w_cap p.1 : ℂ) * ∑ q ∈ A_X, ∫ y : ℝ, φ_L2 (p.2 - s_q q p.1 - y) * F_q q p.1 y‖ ^ 2)
        ((volume.restrict D6_m).prod volume) ∧
      ∫ p : (ℝ × ℝ) × ℝ,
          ‖(w_cap p.1 : ℂ) * ∑ q ∈ A_X, ∫ y : ℝ, φ_L2 (p.2 - s_q q p.1 - y) * F_q q p.1 y‖ ^ 2
        ∂((volume.restrict D6_m).prod volume) ≤
        36 * (∫ s : ℝ, ‖φ_L2 s‖) ^ 2 * B_tail * (S_X.card : ℝ) ^ 3)
    (hosc : ∀ {D : ℝ}, 10 ≤ D → ∀ {θ e₁ e₂ : Space 3},
      ‖θ‖ = 1 → ‖e₁‖ = 1 → ‖e₂‖ = 1 →
      inner ℝ θ e₁ = 0 → inner ℝ θ e₂ = 0 → inner ℝ e₁ e₂ = 0 →
      (∀ y : Space 3, y = inner ℝ y θ • θ + inner ℝ y e₁ • e₁ + inner ℝ y e₂ • e₂) →
      ∀ (g₁ g₂ : (ℝ × ℝ) → ℝ → ℂ) {M₁ M₂ : ℝ}, 0 ≤ M₁ → 0 ≤ M₂ →
        Continuous (fun p : (ℝ × ℝ) × ℝ => g₁ p.1 p.2) →
        Continuous (fun p : (ℝ × ℝ) × ℝ => g₂ p.1 p.2) →
        (∀ v y, (21 / 5 < v.1 ^ 2 + v.2 ^ 2 ∨ 2 < |y|) → g₁ v y = 0) →
        (∀ v y, (21 / 5 < v.1 ^ 2 + v.2 ^ 2 ∨ 2 < |y|) → g₂ v y = 0) →
        (∀ v₂ : ℝ, v₂ ^ 2 < 6 →
          (∀ s, s ^ 2 + v₂ ^ 2 < 6 → ∀ y ∈ Set.Icc (-2 : ℝ) 2,
            ContDiffAt ℝ (6 : WithTop ℕ∞) (fun t => g₁ (t, v₂) y) s ∧
            ContDiffAt ℝ (6 : WithTop ℕ∞) (fun t => g₂ (t, v₂) y) s) ∧
          (∀ k ≤ 6,
            ContinuousOn (fun p : ℝ × ℝ => iteratedDeriv k (fun t => g₁ (t, v₂) p.2) p.1) ({s | s ^ 2 + v₂ ^ 2 < 6} ×ˢ Set.Icc (-2 : ℝ) 2) ∧
            ContinuousOn (fun p : ℝ × ℝ => iteratedDeriv k (fun t => g₂ (t, v₂) p.2) p.1) ({s | s ^ 2 + v₂ ^ 2 < 6} ×ˢ Set.Icc (-2 : ℝ) 2)) ∧
          (∀ k ≤ 6, ∀ s, s ^ 2 + v₂ ^ 2 < 6 → ∀ y ∈ Set.Icc (-2 : ℝ) 2,
            ‖iteratedDeriv k (fun t => g₁ (t, v₂) y) s‖ ≤ M₁ ∧
            ‖iteratedDeriv k (fun t => g₂ (t, v₂) y) s‖ ≤ M₂)) →
        (∀ v₁ : ℝ, v₁ ^ 2 < 6 →
          (∀ s, v₁ ^ 2 + s ^ 2 < 6 → ∀ y ∈ Set.Icc (-2 : ℝ) 2,
            ContDiffAt ℝ (6 : WithTop ℕ∞) (fun t => g₁ (v₁, t) y) s ∧
            ContDiffAt ℝ (6 : WithTop ℕ∞) (fun t => g₂ (v₁, t) y) s) ∧
          (∀ k ≤ 6,
            ContinuousOn (fun p : ℝ × ℝ => iteratedDeriv k (fun t => g₁ (v₁, t) p.2) p.1) ({s | v₁ ^ 2 + s ^ 2 < 6} ×ˢ Set.Icc (-2 : ℝ) 2) ∧
            ContinuousOn (fun p : ℝ × ℝ => iteratedDeriv k (fun t => g₂ (v₁, t) p.2) p.1) ({s | v₁ ^ 2 + s ^ 2 < 6} ×ˢ Set.Icc (-2 : ℝ) 2)) ∧
          (∀ k ≤ 6, ∀ s, v₁ ^ 2 + s ^ 2 < 6 → ∀ y ∈ Set.Icc (-2 : ℝ) 2,
            ‖iteratedDeriv k (fun t => g₁ (v₁, t) y) s‖ ≤ M₁ ∧
            ‖iteratedDeriv k (fun t => g₂ (v₁, t) y) s‖ ≤ M₂)) →
        ∀ (P₁ P₂ : Param 3),
          |inner ℝ (chartL_m D θ (P₁ - P₂)).1 θ| ≤ 2 →
          Integrable (fun p : (ℝ × ℝ) × ℝ =>
            (∫ y : ℝ, φ_L2 (p.2 - piProj (capOmega_m D θ e₁ e₂ p.1) P₁ - y) * g₁ p.1 y) *
              star (∫ y : ℝ, φ_L2 (p.2 - piProj (capOmega_m D θ e₁ e₂ p.1) P₂ - y) * g₂ p.1 y)) volume →
          ‖∫ p : (ℝ × ℝ) × ℝ,
            (∫ y : ℝ, φ_L2 (p.2 - piProj (capOmega_m D θ e₁ e₂ p.1) P₁ - y) * g₁ p.1 y) *
              star (∫ y : ℝ, φ_L2 (p.2 - piProj (capOmega_m D θ e₁ e₂ p.1) P₂ - y) * g₂ p.1 y)‖ ≤
            C_osc * M₁ * M₂ / (1 + ‖chartL_m D θ (P₁ - P₂)‖) ^ 6)
    (hsum_nh_cubes : ∀ (Iset : Finset (ι × ℤ)) (W : (ι × ℤ) → Param 3) (α : (ι × ℤ) → ℝ),
      (∀ i ∈ Iset, 0 ≤ α i) → ∀ {H₀ M_cube : ℝ}, 1 ≤ H₀ → 0 ≤ M_cube →
      (∀ c : CubeIdx3, ∑ i ∈ Iset.filter (fun i => cubeIdxH0_m H₀ (W i) = c), α i ≤ M_cube) →
      ∀ W₀ : Param 3, ∑ i ∈ Iset, α i / (1 + ‖W₀ - W i‖) ^ 6 ≤ 2000 * M_cube)
    (hgram : ∀ (Iset : Finset (ι × ℤ)) (U : (ι × ℤ) → (ℝ × ℝ) → ℝ → ℂ) (W : (ι × ℤ) → Param 3) (α : (ι × ℤ) → ℝ),
      (∀ i ∈ Iset, 0 ≤ α i) → ∀ {C_gram H₀ M_cube : ℝ}, 0 ≤ C_gram → 1 ≤ H₀ → 0 ≤ M_cube →
      (∀ i ∈ Iset, ∀ j ∈ Iset, Integrable (fun p : (ℝ × ℝ) × ℝ => U i p.1 p.2 * star (U j p.1 p.2)) volume) →
      (∀ i ∈ Iset, ∀ j ∈ Iset, ‖∫ p : (ℝ × ℝ) × ℝ, U i p.1 p.2 * star (U j p.1 p.2)‖ ≤
        C_gram * α i * α j / (1 + ‖W i - W j‖) ^ 6) →
      (∀ W₀ : Param 3, ∑ j ∈ Iset, α j / (1 + ‖W₀ - W j‖) ^ 6 ≤ 2000 * M_cube) →
      ∫ p : (ℝ × ℝ) × ℝ, ‖∑ i ∈ Iset, U i p.1 p.2‖ ^ 2 ≤ (2000 * C_gram * M_cube) * ∑ i ∈ Iset, α i) :
    ∃ C_g3 : ℝ, 1 ≤ C_g3 ∧
      ∀ {B N_tail : ℕ}, 10 ≤ B →
      ∀ {V Z_prev D_prev lam H₀ : ℝ},
        2 ≤ V → 1 ≤ Z_prev → 1 ≤ D_prev → D_prev ≤ Z_prev → 0 < lam → 100 ≤ H₀ →
        let D_next := (V * Z_prev) ^ B
        let X_next := D_next ^ (2 : ℕ)
        let N_cut := Nat.ceil (10 * X_next * V ^ (10 : ℕ)) + 10
        let I_n := Finset.Icc (-(N_cut : ℤ)) (N_cut : ℤ)
        (256 * X_next ^ 4) ^ 2 / H₀ ^ (2 * N_tail) ≤ 1 / V ^ (12 : ℕ) →
        ∀ {θ e₁ e₂ : Space 3}, ‖θ‖ = 1 → ‖e₁‖ = 1 → ‖e₂‖ = 1 →
          inner ℝ θ e₁ = 0 → inner ℝ θ e₂ = 0 → inner ℝ e₁ e₂ = 0 →
          (∀ y : Space 3, y = inner ℝ y θ • θ + inner ℝ y e₁ • e₁ + inner ℝ y e₂ • e₂) →
          (∀ {v : ℝ × ℝ}, v.1 ^ 2 + v.2 ^ 2 ≤ 9 → ∀ P : Param 3,
            piProj (capOmega_m D_next θ e₁ e₂ v) P =
              (chartL_m D_next θ P).2 + v.1 * inner ℝ (chartL_m D_next θ P).1 e₁ +
              v.2 * inner ℝ (chartL_m D_next θ P).1 e₂ - inner ℝ (chartL_m D_next θ P).1 θ * kappaD_m D_next v) →
          ∀ (ψ_θ : Space 3 → ℝ) (Γ_θ : SchwartzMap (Param 3) ℂ) (ℬ_θ : Finset CubeIdx3),
            ContDiff ℝ (∞ : WithTop ℕ∞) ψ_θ → (∀ u, 0 ≤ ψ_θ u ∧ ψ_θ u ≤ 1) →
            (∀ W, ‖Γ_θ W‖ ≤ 1) → (∀ m ≤ 5, ∀ W, ‖iteratedFDeriv ℝ m (fun P => Γ_θ P) W‖ ≤ M_Γ) →
            (∀ ξ : Space 3, ∀ τ : ℝ, fourier4_m (fun w => Γ_θ w) ξ τ ≠ 0 → ‖ξ‖ ≤ δ ∧ |τ| ≤ δ) →
            (∀ c ∈ ℬ_θ, ∀ W ∈ dilatedCube_m 3 H₀ c,
              ‖(1 : ℂ) - Γ_θ W‖ ≤ C_Γ_tail / H₀ ^ N_tail ∧
              ∀ m, 1 ≤ m → m ≤ 4 → ‖iteratedFDeriv ℝ m (fun P => Γ_θ P) W‖ ≤ C_Γ_tail / H₀ ^ N_tail) →
            ∀ (A_X : Finset ι) (S_q : ι → Finset (Param 3)) (P_q : ι → Param 3) (S_X : Finset (Param 3)),
              (S_X.card : ℝ) ≤ 256 * X_next ^ 4 → A_X.card ≤ S_X.card →
              (∀ q ∈ A_X, S_q q ⊆ S_X) → ∑ q ∈ A_X, (S_q q).card ≤ S_X.card →
              (∀ f : Param 3 → ℂ, ∑ P ∈ S_X, f P = ∑ q ∈ A_X, ∑ P ∈ S_q q, f P) →
              (∀ q ∈ A_X, ∀ P ∈ S_q q, ‖(P - P_q q).1‖ ≤ 2 * Z_prev ∧ |P.2 - (P_q q).2| ≤ Z_prev) →
              (∀ q₁ ∈ A_X, ∀ q₂ ∈ A_X, |inner ℝ (chartL_m D_next θ (P_q q₁ - P_q q₂)).1 θ| ≤ 2) →
              ∀ (a : Param 3 → ℂ) (b_prev : Param 3 → Space 3 → ℂ),
                (∀ P ∈ S_X, ‖a P‖ ≤ 1) → (∀ P, Continuous (b_prev P)) → (∀ P u, ‖b_prev P u‖ ≤ 1) →
                ∀ (α : ι → ℤ → ℝ), (∀ q ∈ A_X, ∀ n ∈ I_n, 0 ≤ α q n) →
                  (∀ c : CubeIdx3, c ∉ ℬ_θ →
                    ∑ p ∈ (A_X ×ˢ I_n).filter (fun p => cubeIdxH0_m H₀ (Wq_m D_next θ (P_q p.1) (p.2 : ℝ)) = c), α p.1 p.2 ≤ lam * H₀) →
                  (∀ ms ∈ MS5_m, ∀ q ∈ A_X, ∀ n ∈ I_n,
                    let g : (ℝ × ℝ) → ℝ → ℂ := fun v y =>
                      (ψ_θ (capOmega_m D_next θ e₁ e₂ v) : ℂ) * vCoef_m D_next θ e₁ e₂ Γ_θ (P_q q) ms ((n : ℝ) + y) * (ζ y : ℂ) *
                        hQm_m D_next θ e₁ e₂ φ_prev a b_prev (S_q q) (P_q q) ms v ((n : ℝ) + y)
                    let M_g : ℝ := (64 * C_ψ * (2 + M_Γ) * max C_c0 (3 ^ (12 : ℕ) * C_pt)) * α q n
                    Continuous (fun p : (ℝ × ℝ) × ℝ => g p.1 p.2) ∧
                    (∀ v y, (21 / 5 < v.1 ^ 2 + v.2 ^ 2 ∨ 2 < |y|) → g v y = 0) ∧
                    (∀ v₂ : ℝ, v₂ ^ 2 < 6 →
                      (∀ s, s ^ 2 + v₂ ^ 2 < 6 → ∀ y ∈ Set.Icc (-2 : ℝ) 2, ContDiffAt ℝ (6 : WithTop ℕ∞) (fun t => g (t, v₂) y) s) ∧
                      (∀ k ≤ 6, ContinuousOn (fun p : ℝ × ℝ => iteratedDeriv k (fun t => g (t, v₂) p.2) p.1) ({s | s ^ 2 + v₂ ^ 2 < 6} ×ˢ Set.Icc (-2 : ℝ) 2)) ∧
                      (∀ k ≤ 6, ∀ s, s ^ 2 + v₂ ^ 2 < 6 → ∀ y ∈ Set.Icc (-2 : ℝ) 2, ‖iteratedDeriv k (fun t => g (t, v₂) y) s‖ ≤ M_g)) ∧
                    (∀ v₁ : ℝ, v₁ ^ 2 < 6 →
                      (∀ s, v₁ ^ 2 + s ^ 2 < 6 → ∀ y ∈ Set.Icc (-2 : ℝ) 2, ContDiffAt ℝ (6 : WithTop ℕ∞) (fun t => g (v₁, t) y) s) ∧
                      (∀ k ≤ 6, ContinuousOn (fun p : ℝ × ℝ => iteratedDeriv k (fun t => g (v₁, t) p.2) p.1) ({s | v₁ ^ 2 + s ^ 2 < 6} ×ˢ Set.Icc (-2 : ℝ) 2)) ∧
                      (∀ k ≤ 6, ∀ s, v₁ ^ 2 + s ^ 2 < 6 → ∀ y ∈ Set.Icc (-2 : ℝ) 2, ‖iteratedDeriv k (fun t => g (v₁, t) y) s‖ ≤ M_g))) →
                  ∫ p : (ℝ × ℝ) × ℝ,
                      ‖(ψ_θ (capOmega_m D_next θ e₁ e₂ p.1) : ℂ) *
                        ∑ P ∈ S_X, a P * b_prev P (capOmega_m D_next θ e₁ e₂ p.1) * ((1 : ℂ) - Γ_θ (chartL_m D_next θ P)) *
                          φ_L2 (p.2 - piProj (capOmega_m D_next θ e₁ e₂ p.1) P)‖ ^ 2
                    ∂((volume.restrict D6_m).prod volume) ≤
                    C_g3 * ((lam * H₀) * ∑ q ∈ A_X, ∑ n ∈ I_n, α q n + (1 / V ^ (12 : ℕ)) * (S_X.card : ℝ)) := by
  obtain ⟨C0_p, hC0_p⟩ := φ_prev.decay' 0 0
  obtain ⟨C12_p, hC12_p⟩ := φ_prev.decay' 12 0
  let M_φp : ℝ := max 1 (2 ^ (12 : ℕ) * (max 0 C0_p + max 0 C12_p))
  have hM_φp : 1 ≤ M_φp := le_max_left _ _
  have hφp_dec : ∀ u : ℝ, ‖φ_prev u‖ ≤ M_φp * (1 + |u|) ^ (-(12 : ℝ)) := by
    intro u
    have hpos : 0 < (1 + |u|) ^ 12 := by positivity
    rw [show (1 + |u|) ^ (-(12 : ℝ)) = ((1 + |u|) ^ 12)⁻¹ by
      rw [Real.rpow_neg (by linarith [abs_nonneg u]), ← Real.rpow_natCast]; norm_num, ← div_eq_mul_inv, le_div_iff₀ hpos]
    have hpow : (1 + |u|) ^ 12 ≤ 2 ^ 12 * (1 + |u| ^ 12) := by
      rcases le_or_gt |u| 1 with hle | hgt
      · nlinarith only [pow_le_pow_left₀ (by linarith [abs_nonneg u]) (show 1 + |u| ≤ 2 by linarith) 12, pow_nonneg (abs_nonneg u) 12]
      · have h1 := pow_le_pow_left₀ (by linarith [abs_nonneg u]) (show 1 + |u| ≤ 2 * |u| by linarith) 12
        rw [mul_pow] at h1; linarith
    have hb0 : ‖φ_prev u‖ ≤ max 0 C0_p := by have := hC0_p u; simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at this; exact this.trans (le_max_right _ _)
    have hb12 : |u| ^ 12 * ‖φ_prev u‖ ≤ max 0 C12_p := by have := hC12_p u; simp only [Real.norm_eq_abs, norm_iteratedFDeriv_zero] at this; exact this.trans (le_max_right _ _)
    calc ‖φ_prev u‖ * (1 + |u|) ^ 12 ≤ ‖φ_prev u‖ * (2 ^ 12 * (1 + |u| ^ 12)) := mul_le_mul_of_nonneg_left hpow (norm_nonneg _)
      _ = 2 ^ 12 * (‖φ_prev u‖ + |u| ^ 12 * ‖φ_prev u‖) := by ring
      _ ≤ 2 ^ 12 * (max 0 C0_p + max 0 C12_p) := mul_le_mul_of_nonneg_left (add_le_add hb0 hb12) (by positivity)
      _ ≤ M_φp := le_max_right _ _
  obtain ⟨M_φL2_raw, hM_φL2_raw⟩ := φ_L2.decay' 0 0
  let M_φL2 : ℝ := max 1 M_φL2_raw
  have hM_φL2 : 1 ≤ M_φL2 := le_max_left _ _
  have hφL2_bd : ∀ u : ℝ, ‖φ_L2 u‖ ≤ M_φL2 := fun u => by
    have := hM_φL2_raw u; simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at this; exact this.trans (le_max_right _ _)
  have hφL2_sq : Integrable (fun u : ℝ => ‖φ_L2 u‖ ^ 2) volume :=
    (φ_L2.integrable.norm.const_mul M_φL2).mono' (φ_L2.continuous.norm.pow 2).aestronglyMeasurable
      (Eventually.of_forall fun u => by rw [Real.norm_of_nonneg (sq_nonneg _), sq]; exact mul_le_mul_of_nonneg_right (hφL2_bd u) (norm_nonneg _))
  have hφp_sq : Integrable (fun u : ℝ => ‖φ_prev u‖ ^ 2) volume :=
    (φ_prev.integrable.norm.const_mul M_φp).mono' (φ_prev.continuous.norm.pow 2).aestronglyMeasurable
      (Eventually.of_forall fun u => by
        rw [Real.norm_of_nonneg (sq_nonneg _), sq]
        have h1 : ‖φ_prev u‖ ≤ M_φp := (hφp_dec u).trans (mul_le_of_le_one_right (by linarith) (by
          calc (1 + |u|) ^ (-(12 : ℝ)) ≤ (1 : ℝ) ^ (-(12 : ℝ)) :=
                Real.rpow_le_rpow_of_nonpos zero_lt_one (by linarith [abs_nonneg u]) (by norm_num)
            _ = 1 := Real.one_rpow _))
        exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _))
  let I_φ1 : ℝ := ∫ s : ℝ, ‖φ_L2 s‖
  let I_φ2 : ℝ := ∫ s : ℝ, ‖φ_L2 s‖ ^ 2
  let I_prev2 : ℝ := ∫ s : ℝ, ‖φ_prev s‖ ^ 2
  have hI_φ1_nn : 0 ≤ I_φ1 := integral_nonneg fun _ => norm_nonneg _
  have hI_φ2_nn : 0 ≤ I_φ2 := integral_nonneg fun _ => sq_nonneg _
  have hI_prev2_nn : 0 ≤ I_prev2 := integral_nonneg fun _ => sq_nonneg _
  let C_tay : ℝ := 36 * I_φ2 * M_Γ ^ 2 * (30 ^ (10 : ℕ) : ℝ) * 256
  let C_hi : ℝ := 36 * I_φ1 ^ 2 * (4 * ((2 + M_Γ) * (30 ^ (4 : ℕ) : ℝ) * M_φp) ^ 2) * (256 ^ 2 : ℝ)
  let C_hvy : ℝ := 36 * I_φ1 ^ 2 * ((C_Γ_tail * (30 ^ (4 : ℕ) : ℝ)) ^ 2 * I_prev2)
  let C_g_fac : ℝ := 64 * C_ψ * (2 + M_Γ) * max C_c0 (3 ^ (12 : ℕ) * C_pt)
  let C_nh : ℝ := 2000 * (C_osc * C_g_fac ^ 2)
  let C_g3 : ℝ := max 1 (2048 * (C_tay + 341 * C_hi + 341 * C_hvy + 341 * C_nh))
  have hC_g_fac_nn : 0 ≤ C_g_fac := by
    dsimp only [C_g_fac]; have : 0 ≤ max C_c0 (3 ^ (12 : ℕ) * C_pt) := le_trans (by linarith) (le_max_left _ _); positivity
  refine ⟨C_g3, le_max_left _ _, ?_⟩
  intro B N_tail hB V Z_prev D_prev lam H₀ hV hZ hD_prev hDZ hlam hH₀
    D_next X_next N_cut I_n hH₀_tail θ e₁ e₂ hθ he1 he2 hθ1 hθ2 h12 hframe hpiProj_eq
    ψ_θ Γ_θ ℬ_θ hψ_cd hψ_bd hΓ_norm hΓ_deriv hΓ_supp hΓ_in
    A_X S_q P_q S_X hSX_card hAX_card hSq_sub hSq_sum hpart hPQ_bd hPq_X
    a b_prev ha hb_cont hb_norm α hα_nn hnonheavy hpack
  have hD_ge10 : 10 ≤ D_next := by
    dsimp only [D_next]
    have h1 : (2 : ℝ) ^ 10 ≤ (V * Z_prev) ^ B :=
      (pow_le_pow_right₀ (by norm_num) hB).trans (pow_le_pow_left₀ (by norm_num) (by nlinarith only [hV, hZ]) B)
    norm_num at h1; linarith
  have hZD : Z_prev / D_next ≤ 1 := by
    rw [div_le_one (by linarith)]
    dsimp only [D_next]
    calc Z_prev ≤ V * Z_prev := by nlinarith only [hV, hZ]
      _ = (V * Z_prev) ^ 1 := (pow_one _).symm
      _ ≤ (V * Z_prev) ^ B := pow_le_pow_right₀ (by nlinarith only [hV, hZ]) (by omega)
  let μD : Measure ((ℝ × ℝ) × ℝ) := (volume.restrict D6_m).prod volume
  let ζ_high : ℝ → ℝ := fun y => 1 - ∑ n ∈ I_n, ζ (y - (n : ℝ))
  let I_hvy : ι → Finset ℤ := fun q => I_n.filter (fun n => cubeIdxH0_m H₀ (Wq_m D_next θ (P_q q) (n : ℝ)) ∈ ℬ_θ)
  let I_nh : Finset (ι × ℤ) := (A_X ×ˢ I_n).filter (fun p => cubeIdxH0_m H₀ (Wq_m D_next θ (P_q p.1) (p.2 : ℝ)) ∉ ℬ_θ)
  let R_tay := R_tay_m D_next θ e₁ e₂ φ_L2 ψ_θ Γ_θ A_X S_q P_q a b_prev
  let T_hi := T_w_m D_next θ e₁ e₂ φ_prev φ_L2 ψ_θ Γ_θ A_X S_q P_q a b_prev (fun _ => ζ_high)
  let T_hvy := T_w_m D_next θ e₁ e₂ φ_prev φ_L2 ψ_θ Γ_θ A_X S_q P_q a b_prev (fun q y => ∑ n ∈ I_hvy q, ζ (y - (n : ℝ)))
  let T_nh := T_nh_m D_next θ e₁ e₂ φ_prev φ_L2 ψ_θ Γ_θ ζ S_q P_q a b_prev I_nh
  have hRtay := glue3_rtay_l2_3d φ_L2 hφL2_sq htaylor5 hB hV hZ hθ he1 he2 hframe hpiProj_eq
    ψ_θ hψ_cd hψ_bd Γ_θ hM_Γ (hΓ_deriv 5 le_rfl) A_X S_q P_q S_X hSX_card hSq_sub hSq_sum
    (fun q hq P hP => (hPQ_bd q hq P hP).1) a b_prev ha hb_cont hb_norm
  have hN_cut : 10 * D_next ^ (2 : ℕ) * V ^ (10 : ℕ) ≤ (N_cut : ℝ) - 2 := by
    dsimp only [N_cut, X_next]; push_cast; linarith [Nat.le_ceil (10 * D_next ^ (2 : ℕ) * V ^ (10 : ℕ))]
  have hHH : ∀ ms ∈ MS5_m,
      (Integrable (fun p : (ℝ × ℝ) × ℝ => ‖T_hi ms p.1 p.2‖ ^ 2) μD ∧
        ∫ p : (ℝ × ℝ) × ℝ, ‖T_hi ms p.1 p.2‖ ^ 2 ∂μD ≤ C_hi * (1 / V ^ (12 : ℕ)) * (S_X.card : ℝ)) ∧
      (Integrable (fun p : (ℝ × ℝ) × ℝ => ‖T_hvy ms p.1 p.2‖ ^ 2) μD ∧
        ∫ p : (ℝ × ℝ) × ℝ, ‖T_hvy ms p.1 p.2‖ ^ 2 ∂μD ≤ C_hvy * (1 / V ^ (12 : ℕ)) * (S_X.card : ℝ)) :=
    fun ms hms => glue3_hi_hvy_l2_3d φ_prev φ_L2 hM_φp hM_φL2 hφp_dec hφL2_bd hφp_sq ζ hζ_cd hζ_bd hζ_supp hζ_sum hζ_cut
      hconv_l2 hV hZ hD_ge10 hZD hH₀ hH₀_tail hθ he1 he2 hθ1 hθ2 h12 hpiProj_eq ψ_θ hψ_cd hψ_bd Γ_θ ℬ_θ hM_Γ hC_Γ_tail
      hΓ_norm hΓ_deriv hΓ_in A_X S_q P_q S_X hSX_card hAX_card hSq_sub hSq_sum hPQ_bd a b_prev ha hb_cont hb_norm N_cut hN_cut hms
  have hNH : ∀ ms ∈ MS5_m,
      Integrable (fun p : (ℝ × ℝ) × ℝ => ‖T_nh ms p.1 p.2‖ ^ 2) μD ∧
      ∫ p : (ℝ × ℝ) × ℝ, ‖T_nh ms p.1 p.2‖ ^ 2 ∂μD ≤ C_nh * (lam * H₀) * ∑ q ∈ A_X, ∑ n ∈ I_n, α q n :=
    fun ms hms => glue3_nh_l2_3d φ_prev φ_L2 hM_φL2 hφL2_bd hyoung hC_osc hC_g_fac_nn hosc hsum_nh_cubes hgram
      hD_ge10 hlam hH₀ hθ he1 he2 hθ1 hθ2 h12 hframe ψ_θ Γ_θ ℬ_θ ζ A_X I_n S_q P_q hPq_X a b_prev α hα_nn hnonheavy ms
      (hpack ms hms)
  let LHS_fn : (ℝ × ℝ) × ℝ → ℝ := fun p =>
    ‖(ψ_θ (capOmega_m D_next θ e₁ e₂ p.1) : ℂ) *
      ∑ P ∈ S_X, a P * b_prev P (capOmega_m D_next θ e₁ e₂ p.1) * ((1 : ℂ) - Γ_θ (chartL_m D_next θ P)) *
        φ_L2 (p.2 - piProj (capOmega_m D_next θ e₁ e₂ p.1) P)‖ ^ 2
  let RHS_fn : (ℝ × ℝ) × ℝ → ℝ := fun p =>
    2048 * (‖R_tay p.1 p.2‖ ^ 2 + ∑ ms ∈ MS5_m, (‖T_hi ms p.1 p.2‖ ^ 2 + ‖T_hvy ms p.1 p.2‖ ^ 2 + ‖T_nh ms p.1 p.2‖ ^ 2))
  have hpt_comb : ∀ p : (ℝ × ℝ) × ℝ, p.1 ∈ D6_m → LHS_fn p ≤ RHS_fn p := by
    intro p hp; dsimp only [LHS_fn, RHS_fn]
    rw [glue3_decomp_3d φ_prev φ_L2 hM_φL2 hφL2_bd ζ hζ_cd hζ_bd hζ_supp hζ_sum hconv1 hconv_slice
      hD_ge10 (by linarith) hZD hθ he1 he2 ψ_θ Γ_θ hM_Γ hΓ_norm hΓ_deriv hΓ_supp ℬ_θ I_n A_X S_q P_q S_X hpart
      (fun q hq P hP => (hPQ_bd q hq P hP).1) a b_prev hb_norm hp p.2]
    have h2 : ‖R_tay p.1 p.2 + ∑ ms ∈ MS5_m, (T_hi ms p.1 p.2 + T_hvy ms p.1 p.2 + T_nh ms p.1 p.2)‖ ^ 2 ≤
        2 * ‖R_tay p.1 p.2‖ ^ 2 + 2 * ‖∑ ms ∈ MS5_m, (T_hi ms p.1 p.2 + T_hvy ms p.1 p.2 + T_nh ms p.1 p.2)‖ ^ 2 := by
      have htri := norm_add_le (R_tay p.1 p.2) (∑ ms ∈ MS5_m, (T_hi ms p.1 p.2 + T_hvy ms p.1 p.2 + T_nh ms p.1 p.2))
      nlinarith only [pow_le_pow_left₀ (norm_nonneg _) htri 2,
        sq_nonneg (‖R_tay p.1 p.2‖ - ‖∑ ms ∈ MS5_m, (T_hi ms p.1 p.2 + T_hvy ms p.1 p.2 + T_nh ms p.1 p.2)‖)]
    have hMS_cs : ‖∑ ms ∈ MS5_m, (T_hi ms p.1 p.2 + T_hvy ms p.1 p.2 + T_nh ms p.1 p.2)‖ ^ 2 ≤
        341 * ∑ ms ∈ MS5_m, 3 * (‖T_hi ms p.1 p.2‖ ^ 2 + ‖T_hvy ms p.1 p.2‖ ^ 2 + ‖T_nh ms p.1 p.2‖ ^ 2) := by
      have h1 := norm_sum_sq_le_card_m MS5_m (fun ms => T_hi ms p.1 p.2 + T_hvy ms p.1 p.2 + T_nh ms p.1 p.2)
      rw [MS5_card_m] at h1
      refine h1.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ms _ => ?_) (by norm_num))
      have h3 : ‖T_hi ms p.1 p.2 + T_hvy ms p.1 p.2 + T_nh ms p.1 p.2‖ ≤
          ‖T_hi ms p.1 p.2‖ + ‖T_hvy ms p.1 p.2‖ + ‖T_nh ms p.1 p.2‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      nlinarith only [pow_le_pow_left₀ (norm_nonneg _) h3 2,
        sq_nonneg (‖T_hi ms p.1 p.2‖ - ‖T_hvy ms p.1 p.2‖),
        sq_nonneg (‖T_hi ms p.1 p.2‖ - ‖T_nh ms p.1 p.2‖),
        sq_nonneg (‖T_hvy ms p.1 p.2‖ - ‖T_nh ms p.1 p.2‖)]
    have hnn_sum : 0 ≤ ∑ ms ∈ MS5_m, (‖T_hi ms p.1 p.2‖ ^ 2 + ‖T_hvy ms p.1 p.2‖ ^ 2 + ‖T_nh ms p.1 p.2‖ ^ 2) :=
      Finset.sum_nonneg fun _ _ => by positivity
    rw [← Finset.mul_sum] at hMS_cs
    nlinarith only [h2, hMS_cs, hnn_sum, sq_nonneg ‖R_tay p.1 p.2‖]
  have hMS_int : Integrable (fun p : (ℝ × ℝ) × ℝ =>
        ∑ ms ∈ MS5_m, (‖T_hi ms p.1 p.2‖ ^ 2 + ‖T_hvy ms p.1 p.2‖ ^ 2 + ‖T_nh ms p.1 p.2‖ ^ 2)) μD ∧
      (∫ p : (ℝ × ℝ) × ℝ, ∑ ms ∈ MS5_m, (‖T_hi ms p.1 p.2‖ ^ 2 + ‖T_hvy ms p.1 p.2‖ ^ 2 + ‖T_nh ms p.1 p.2‖ ^ 2) ∂μD) =
        ∑ ms ∈ MS5_m, (∫ p, ‖T_hi ms p.1 p.2‖ ^ 2 ∂μD + ∫ p, ‖T_hvy ms p.1 p.2‖ ^ 2 ∂μD + ∫ p, ‖T_nh ms p.1 p.2‖ ^ 2 ∂μD) := by
    have hms_i : ∀ ms ∈ MS5_m, Integrable (fun p : (ℝ × ℝ) × ℝ => ‖T_hi ms p.1 p.2‖ ^ 2 + ‖T_hvy ms p.1 p.2‖ ^ 2) μD :=
      fun ms hms => (hHH ms hms).1.1.add (hHH ms hms).2.1
    obtain ⟨hi, heq⟩ := integral_finset_sum_m (E := ℝ) (α := (ℝ × ℝ) × ℝ) (μ := μD) MS5_m
      (fun ms p => (‖T_hi ms p.1 p.2‖ ^ 2 + ‖T_hvy ms p.1 p.2‖ ^ 2) + ‖T_nh ms p.1 p.2‖ ^ 2)
      (fun ms hms => (hms_i ms hms).add (hNH ms hms).1)
    refine ⟨hi, heq.trans (Finset.sum_congr rfl fun ms hms => ?_)⟩
    have h1 := (hHH ms hms).1.1
    have h2 := (hHH ms hms).2.1
    have h3 := (hNH ms hms).1
    have h12 := hms_i ms hms
    calc ∫ p, (‖T_hi ms p.1 p.2‖ ^ 2 + ‖T_hvy ms p.1 p.2‖ ^ 2) + ‖T_nh ms p.1 p.2‖ ^ 2 ∂μD =
          (∫ p, ‖T_hi ms p.1 p.2‖ ^ 2 + ‖T_hvy ms p.1 p.2‖ ^ 2 ∂μD) + ∫ p, ‖T_nh ms p.1 p.2‖ ^ 2 ∂μD :=
        integral_add h12 h3
      _ = (∫ p, ‖T_hi ms p.1 p.2‖ ^ 2 ∂μD + ∫ p, ‖T_hvy ms p.1 p.2‖ ^ 2 ∂μD) + ∫ p, ‖T_nh ms p.1 p.2‖ ^ 2 ∂μD :=
        congrArg (· + _) (integral_add h1 h2)
  have hRHS_int : Integrable RHS_fn μD := (hRtay.1.add hMS_int.1).const_mul 2048
  have hLHS_cont : Continuous LHS_fn := by
    dsimp only [LHS_fn]
    refine ((Complex.continuous_ofReal.comp (hψ_cd.continuous.comp ((continuous_capOmega_m D_next θ e₁ e₂).comp continuous_fst))).mul
      (continuous_finset_sum_m S_X _ fun P _ => ?_)).norm.pow 2
    have hpi : Continuous (fun p : (ℝ × ℝ) × ℝ => p.2 - piProj (capOmega_m D_next θ e₁ e₂ p.1) P) := by
      unfold piProj; exact continuous_snd.sub (continuous_const.add ((innerSL ℝ P.1).continuous.comp ((continuous_capOmega_m D_next θ e₁ e₂).comp continuous_fst)))
    exact (((continuous_const.mul ((hb_cont P).comp ((continuous_capOmega_m D_next θ e₁ e₂).comp continuous_fst))).mul continuous_const).mul
      (φ_L2.continuous.comp hpi))
  have hae_D6 : ∀ᵐ p : (ℝ × ℝ) × ℝ ∂μD, p.1 ∈ D6_m := by
    dsimp only [μD]; rw [prod_D6_eq_restrict_m]
    exact (ae_restrict_iff' (D6_meas_m.prod MeasurableSet.univ)).mpr (Eventually.of_forall fun p hp => hp.1)
  have hLHS_int : Integrable LHS_fn μD :=
    hRHS_int.mono' hLHS_cont.aestronglyMeasurable
      (hae_D6.mono fun p hp => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt_comb p hp)
  have hα_sum_nn : 0 ≤ ∑ q ∈ A_X, ∑ n ∈ I_n, α q n :=
    Finset.sum_nonneg fun q hq => Finset.sum_nonneg fun n hn => hα_nn q hq n hn
  calc ∫ p : (ℝ × ℝ) × ℝ, LHS_fn p ∂μD ≤ ∫ p : (ℝ × ℝ) × ℝ, RHS_fn p ∂μD :=
        integral_mono_ae hLHS_int hRHS_int (hae_D6.mono fun p hp => hpt_comb p hp)
    _ = 2048 * (∫ p, ‖R_tay p.1 p.2‖ ^ 2 ∂μD +
          ∑ ms ∈ MS5_m, (∫ p, ‖T_hi ms p.1 p.2‖ ^ 2 ∂μD + ∫ p, ‖T_hvy ms p.1 p.2‖ ^ 2 ∂μD + ∫ p, ‖T_nh ms p.1 p.2‖ ^ 2 ∂μD)) := by
        dsimp only [RHS_fn]; rw [integral_const_mul, integral_add hRtay.1 hMS_int.1, hMS_int.2]
    _ ≤ 2048 * (C_tay * (1 / V ^ (12 : ℕ)) * (S_X.card : ℝ) +
          ∑ _ms ∈ MS5_m, (C_hi * (1 / V ^ (12 : ℕ)) * (S_X.card : ℝ) + C_hvy * (1 / V ^ (12 : ℕ)) * (S_X.card : ℝ) +
            C_nh * (lam * H₀) * ∑ q ∈ A_X, ∑ n ∈ I_n, α q n)) := by
        refine mul_le_mul_of_nonneg_left (add_le_add hRtay.2 (Finset.sum_le_sum fun ms hms => ?_)) (by norm_num)
        exact add_le_add (add_le_add (hHH ms hms).1.2 (hHH ms hms).2.2) (hNH ms hms).2
    _ = 2048 * ((C_tay + 341 * C_hi + 341 * C_hvy) * ((1 / V ^ (12 : ℕ)) * (S_X.card : ℝ)) +
          (341 * C_nh) * ((lam * H₀) * ∑ q ∈ A_X, ∑ n ∈ I_n, α q n)) := by
        rw [Finset.sum_const, MS5_card_m, nsmul_eq_mul]; ring
    _ ≤ 2048 * ((C_tay + 341 * C_hi + 341 * C_hvy + 341 * C_nh) *
          ((lam * H₀) * ∑ q ∈ A_X, ∑ n ∈ I_n, α q n + (1 / V ^ (12 : ℕ)) * (S_X.card : ℝ))) := by
        have h1 : 0 ≤ C_tay + 341 * C_hi + 341 * C_hvy := by dsimp only [C_tay, C_hi, C_hvy]; positivity
        have h2 : 0 ≤ 341 * C_nh := by dsimp only [C_nh]; positivity
        have h3 : 0 ≤ (1 / V ^ (12 : ℕ)) * (S_X.card : ℝ) := by positivity
        have h4 : 0 ≤ (lam * H₀) * ∑ q ∈ A_X, ∑ n ∈ I_n, α q n := mul_nonneg (by positivity) hα_sum_nn
        nlinarith only [h1, h2, h3, h4]
    _ ≤ C_g3 * ((lam * H₀) * ∑ q ∈ A_X, ∑ n ∈ I_n, α q n + (1 / V ^ (12 : ℕ)) * (S_X.card : ℝ)) := by
        have htot_nn : 0 ≤ (lam * H₀) * ∑ q ∈ A_X, ∑ n ∈ I_n, α q n + (1 / V ^ (12 : ℕ)) * (S_X.card : ℝ) :=
          add_nonneg (mul_nonneg (by positivity) hα_sum_nn) (by positivity)
        have hC_le : 2048 * (C_tay + 341 * C_hi + 341 * C_hvy + 341 * C_nh) ≤ C_g3 := le_max_right _ _
        calc _ = (2048 * (C_tay + 341 * C_hi + 341 * C_hvy + 341 * C_nh)) *
              ((lam * H₀) * ∑ q ∈ A_X, ∑ n ∈ I_n, α q n + (1 / V ^ (12 : ℕ)) * (S_X.card : ℝ)) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right hC_le htot_nn


end S3Glue3Main


/-! ### 7B. Final Assembly Helpers and Proof of `lem_3_3_wavepacket_high_low_step` (`d = 3`, Regime I) -/

/-- Elementary scale inequalities for `η₀ = min η (1 / 4)`, `H₀ = 100 * V ^ η₀`,
`N_tail = Nat.ceil ((8 * B * (M_Z + 1) + 100) / η₀) + 100`. -/
private lemma step3_scale_arith_3d
    {B M_Z : ℕ} (hB : 10 ≤ B) {η : ℝ} (hη : 0 < η)
    {V Z_prev lam S_L1 Pcard : ℝ}
    (hV : 2 ≤ V) (hZ1 : 1 ≤ Z_prev) (hZ_pow : Z_prev ≤ V ^ M_Z)
    (hlam1 : 1 ≤ lam) (hlam8 : lam ≤ V ^ (8 : ℕ)) (hS_nn : 0 ≤ S_L1) (hP_nn : 0 ≤ Pcard)
    (hZ_or_S : V ^ (2 : ℕ) ≤ Z_prev ∨ Pcard ≤ S_L1) :
    let η₀ : ℝ := min η (1 / 4)
    let H₀ : ℝ := 100 * V ^ η₀
    let N_tail : ℕ := Nat.ceil ((8 * (B : ℝ) * ((M_Z : ℝ) + 1) + 100) / η₀) + 100
    let D_next : ℝ := (V * Z_prev) ^ B
    let X_next : ℝ := D_next ^ (2 : ℕ)
    let Z_next : ℝ := V ^ (2 : ℕ) * X_next
    100 ≤ H₀ ∧
    H₀ ≤ 100 * V ^ η ∧
    14 * D_next ^ 2 * H₀ ≤ 1400 * Z_next ∧
    1 / H₀ ^ N_tail ≤ 1 / V ^ (4 : ℕ) ∧
    (256 * X_next ^ 4) ^ 2 / H₀ ^ (2 * N_tail) ≤ 1 / V ^ (12 : ℕ) ∧
    lam * H₀ * ((Z_prev / D_next) * Pcard) ≤ 100 * V ^ η * (lam * S_L1 + (1 / V ^ (12 : ℕ)) * Pcard) ∧
    (1 / lam) * ((Z_prev / D_next) * Pcard) ≤ (1 / lam) * S_L1 + (1 / V ^ (12 : ℕ)) * Pcard := by
  intro η₀ H₀ N_tail D_next X_next Z_next
  have hV_pos : 0 < V := by linarith
  have hV1 : 1 ≤ V := by linarith
  have hη₀_pos : 0 < η₀ := lt_min hη (by norm_num)
  have hη₀_le_η : η₀ ≤ η := min_le_left _ _
  have hη₀_le_q : η₀ ≤ 1 / 4 := min_le_right _ _
  have hVη₀_ge1 : 1 ≤ V ^ η₀ := by
    rw [← Real.rpow_zero V]; exact Real.rpow_le_rpow_of_exponent_le hV1 hη₀_pos.le
  have hVη₀_le_η : V ^ η₀ ≤ V ^ η := Real.rpow_le_rpow_of_exponent_le hV1 hη₀_le_η
  have hVη₀_le_V2 : V ^ η₀ ≤ V ^ (2 : ℕ) := by
    rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hV1 (by push_cast; linarith)
  have hVη₀_le_V : V ^ η₀ ≤ V := by
    calc V ^ η₀ ≤ V ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hV1 (by linarith)
      _ = V := Real.rpow_one V
  have hH₀_ge100 : 100 ≤ H₀ := by dsimp only [H₀]; linarith
  have hH₀_le : H₀ ≤ 100 * V ^ η := by dsimp only [H₀]; linarith
  have hDHZ : 14 * D_next ^ 2 * H₀ ≤ 1400 * Z_next := by
    dsimp only [Z_next, X_next, H₀]
    have hD2_nn : 0 ≤ D_next ^ 2 := sq_nonneg _
    nlinarith only [hVη₀_le_V2, hD2_nn]
  have hN_ge : (8 * (B : ℝ) * ((M_Z : ℝ) + 1) + 100) ≤ η₀ * (N_tail : ℝ) := by
    dsimp only [N_tail]; push_cast
    have h1 := Nat.le_ceil ((8 * (B : ℝ) * ((M_Z : ℝ) + 1) + 100) / η₀)
    have h2 : (8 * (B : ℝ) * ((M_Z : ℝ) + 1) + 100) ≤ (⌈(8 * (B : ℝ) * ((M_Z : ℝ) + 1) + 100) / η₀⌉₊ : ℝ) * η₀ :=
      (div_le_iff₀ hη₀_pos).mp h1
    nlinarith only [h2, hη₀_pos]
  have hH₀_pow_ge : V ^ (8 * B * (M_Z + 1) + 100) ≤ H₀ ^ N_tail := by
    have h1 : V ^ (8 * B * (M_Z + 1) + 100) ≤ (V ^ η₀) ^ N_tail := by
      rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hV_pos.le]
      refine Real.rpow_le_rpow_of_exponent_le hV1 ?_
      push_cast; exact hN_ge
    have h2 : (V ^ η₀) ^ N_tail ≤ H₀ ^ N_tail :=
      pow_le_pow_left₀ (Real.rpow_nonneg hV_pos.le _) (by dsimp only [H₀]; linarith) N_tail
    exact h1.trans h2
  have htail4 : 1 / H₀ ^ N_tail ≤ 1 / V ^ (4 : ℕ) := by
    refine one_div_le_one_div_of_le (by positivity) ?_
    exact (pow_le_pow_right₀ hV1 (by omega : 4 ≤ 8 * B * (M_Z + 1) + 100)).trans hH₀_pow_ge
  have hX_le_V : 256 * X_next ^ 4 ≤ V ^ (8 * B * (M_Z + 1) + 8) := by
    have hVZ : V * Z_prev ≤ V ^ (M_Z + 1) := by
      rw [pow_succ']; exact mul_le_mul_of_nonneg_left hZ_pow hV_pos.le
    have hD_le : D_next ≤ V ^ (B * (M_Z + 1)) := by
      dsimp only [D_next]; rw [mul_comm B, pow_mul]
      exact pow_le_pow_left₀ (by positivity) hVZ B
    have hX4_le : X_next ^ 4 ≤ V ^ (8 * B * (M_Z + 1)) := by
      dsimp only [X_next]; rw [← pow_mul]
      calc D_next ^ (2 * 4) ≤ (V ^ (B * (M_Z + 1))) ^ 8 := pow_le_pow_left₀ (by positivity) hD_le 8
        _ = V ^ (8 * B * (M_Z + 1)) := by rw [← pow_mul]; congr 1; ring
    have h256 : (256 : ℝ) ≤ V ^ (8 : ℕ) := by
      calc (256 : ℝ) = (2 : ℝ) ^ (8 : ℕ) := by norm_num
        _ ≤ V ^ (8 : ℕ) := pow_le_pow_left₀ (by norm_num) hV 8
    calc 256 * X_next ^ 4 ≤ V ^ (8 : ℕ) * V ^ (8 * B * (M_Z + 1)) :=
          mul_le_mul h256 hX4_le (by positivity) (by positivity)
      _ = V ^ (8 * B * (M_Z + 1) + 8) := by rw [← pow_add]; congr 1; ring
  have htail12 : (256 * X_next ^ 4) ^ 2 / H₀ ^ (2 * N_tail) ≤ 1 / V ^ (12 : ℕ) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    have h1 : (256 * X_next ^ 4) ^ 2 ≤ V ^ (2 * (8 * B * (M_Z + 1) + 8)) := by
      calc (256 * X_next ^ 4) ^ 2 ≤ (V ^ (8 * B * (M_Z + 1) + 8)) ^ 2 := pow_le_pow_left₀ (by positivity) hX_le_V 2
        _ = V ^ (2 * (8 * B * (M_Z + 1) + 8)) := by rw [← pow_mul, mul_comm]
    have h2 : V ^ (2 * (8 * B * (M_Z + 1) + 100)) ≤ H₀ ^ (2 * N_tail) := by
      conv_lhs => rw [mul_comm, pow_mul]
      conv_rhs => rw [mul_comm, pow_mul]
      exact pow_le_pow_left₀ (by positivity) hH₀_pow_ge 2
    calc (256 * X_next ^ 4) ^ 2 * V ^ (12 : ℕ) ≤ V ^ (2 * (8 * B * (M_Z + 1) + 8)) * V ^ (12 : ℕ) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = V ^ (2 * (8 * B * (M_Z + 1) + 8) + 12) := (pow_add _ _ _).symm
      _ ≤ V ^ (2 * (8 * B * (M_Z + 1) + 100)) := pow_le_pow_right₀ hV1 (by omega)
      _ ≤ H₀ ^ (2 * N_tail) := h2
  have hZD_le1 : Z_prev / D_next ≤ 1 := by
    rw [div_le_one (by dsimp only [D_next]; positivity)]
    dsimp only [D_next]
    calc Z_prev ≤ V * Z_prev := by nlinarith only [hV, hZ1]
      _ = (V * Z_prev) ^ 1 := (pow_one _).symm
      _ ≤ (V * Z_prev) ^ B := pow_le_pow_right₀ (by nlinarith only [hV, hZ1]) (by omega)
  have hZD_small_of_V2 : V ^ (2 : ℕ) ≤ Z_prev → Z_prev / D_next ≤ 1 / V ^ (21 : ℕ) := by
    intro hV2
    rw [div_le_div_iff₀ (by dsimp only [D_next]; positivity) (by positivity), one_mul]
    dsimp only [D_next]
    have hB_ge : (V * Z_prev) ^ 10 ≤ (V * Z_prev) ^ B :=
      pow_le_pow_right₀ (by nlinarith only [hV, hZ1]) hB
    have h10 : Z_prev * V ^ (21 : ℕ) ≤ (V * Z_prev) ^ 10 := by
      rw [mul_pow]
      have hZ9 : V ^ (18 : ℕ) ≤ Z_prev ^ 9 := by
        calc V ^ (18 : ℕ) = (V ^ (2 : ℕ)) ^ 9 := by rw [← pow_mul]
          _ ≤ Z_prev ^ 9 := pow_le_pow_left₀ (by positivity) hV2 9
      have hV_le : V ^ (21 : ℕ) ≤ V ^ 10 * V ^ (18 : ℕ) := by
        rw [← pow_add]; exact pow_le_pow_right₀ hV1 (by omega)
      calc Z_prev * V ^ (21 : ℕ) ≤ Z_prev * (V ^ 10 * V ^ (18 : ℕ)) := mul_le_mul_of_nonneg_left hV_le (by linarith)
        _ ≤ Z_prev * (V ^ 10 * Z_prev ^ 9) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hZ9 (by positivity)) (by linarith)
        _ = V ^ 10 * Z_prev ^ 10 := by ring
    exact h10.trans hB_ge
  have hVη_ge1 : 1 ≤ V ^ η := by
    rw [← Real.rpow_zero V]; exact Real.rpow_le_rpow_of_exponent_le hV1 hη.le
  refine ⟨hH₀_ge100, hH₀_le, hDHZ, htail4, htail12, ?_, ?_⟩
  · rcases hZ_or_S with hV2 | hPS
    · have hZD21 := hZD_small_of_V2 hV2
      have hlamH : lam * H₀ * (Z_prev / D_next) ≤ 100 * V ^ η * (1 / V ^ (12 : ℕ)) := by
        have h1 : lam * (V ^ η₀) * (1 / V ^ (21 : ℕ)) ≤ 1 / V ^ (12 : ℕ) := by
          have hlamV : lam * V ^ η₀ ≤ V ^ (9 : ℕ) := by
            calc lam * V ^ η₀ ≤ V ^ (8 : ℕ) * V := mul_le_mul hlam8 hVη₀_le_V (by positivity) (by positivity)
              _ = V ^ (9 : ℕ) := by ring
          calc lam * V ^ η₀ * (1 / V ^ (21 : ℕ)) ≤ V ^ (9 : ℕ) * (1 / V ^ (21 : ℕ)) :=
                mul_le_mul_of_nonneg_right hlamV (by positivity)
            _ = 1 / V ^ (12 : ℕ) := by field_simp [hV_pos.ne']
        have h2 : lam * H₀ * (Z_prev / D_next) ≤ 100 * (lam * V ^ η₀ * (1 / V ^ (21 : ℕ))) := by
          dsimp only [H₀]
          calc lam * (100 * V ^ η₀) * (Z_prev / D_next) = 100 * (lam * V ^ η₀ * (Z_prev / D_next)) := by ring
            _ ≤ 100 * (lam * V ^ η₀ * (1 / V ^ (21 : ℕ))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hZD21 (by positivity)) (by norm_num)
        calc lam * H₀ * (Z_prev / D_next) ≤ 100 * (1 / V ^ (12 : ℕ)) := h2.trans (mul_le_mul_of_nonneg_left h1 (by norm_num))
          _ ≤ 100 * V ^ η * (1 / V ^ (12 : ℕ)) := by
            have : (100 : ℝ) ≤ 100 * V ^ η := by linarith
            exact mul_le_mul_of_nonneg_right this (by positivity)
      calc lam * H₀ * ((Z_prev / D_next) * Pcard) = (lam * H₀ * (Z_prev / D_next)) * Pcard := by ring
        _ ≤ (100 * V ^ η * (1 / V ^ (12 : ℕ))) * Pcard := mul_le_mul_of_nonneg_right hlamH hP_nn
        _ ≤ 100 * V ^ η * (lam * S_L1 + (1 / V ^ (12 : ℕ)) * Pcard) := by
            have h0 : 0 ≤ 100 * V ^ η * (lam * S_L1) := by positivity
            linarith
    · calc lam * H₀ * ((Z_prev / D_next) * Pcard) ≤ lam * (100 * V ^ η) * (1 * S_L1) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hH₀_le (by linarith))
              (mul_le_mul hZD_le1 hPS hP_nn zero_le_one) (by positivity) (by positivity)
        _ = 100 * V ^ η * (lam * S_L1) := by ring
        _ ≤ 100 * V ^ η * (lam * S_L1 + (1 / V ^ (12 : ℕ)) * Pcard) := by
            have h0 : 0 ≤ 100 * V ^ η * ((1 / V ^ (12 : ℕ)) * Pcard) := by positivity
            linarith
  · rcases hZ_or_S with hV2 | hPS
    · have hZD21 := hZD_small_of_V2 hV2
      have hinv1 : 1 / lam ≤ 1 := div_le_one_of_le₀ hlam1 (by linarith)
      have hV12 : 1 / V ^ (21 : ℕ) ≤ 1 / V ^ (12 : ℕ) :=
        one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hV1 (by omega))
      calc (1 / lam) * ((Z_prev / D_next) * Pcard) ≤ 1 * ((1 / V ^ (12 : ℕ)) * Pcard) :=
            mul_le_mul hinv1 (mul_le_mul_of_nonneg_right (hZD21.trans hV12) hP_nn) (by positivity) zero_le_one
        _ ≤ (1 / lam) * S_L1 + (1 / V ^ (12 : ℕ)) * Pcard := by
            have h0 : 0 ≤ (1 / lam) * S_L1 := by positivity
            linarith
    · calc (1 / lam) * ((Z_prev / D_next) * Pcard) ≤ (1 / lam) * (1 * S_L1) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hZD_le1 hPS hP_nn zero_le_one) (by positivity)
        _ ≤ (1 / lam) * S_L1 + (1 / V ^ (12 : ℕ)) * Pcard := by
            have h0 : 0 ≤ (1 / V ^ (12 : ℕ)) * Pcard := by positivity
            linarith

/-- Mass sum bound across all caps `θ ∈ Θ`, active atoms `q`, and integer shifts `n ∈ I_n`. -/
private lemma step3_mass_sum_bound_3d
    (φ_prev : SchwartzMap ℝ ℂ)
    {D_next Z_prev X_next Z_next S_L1 : ℝ}
    (hD : 10 ≤ D_next) (hZ_prev : 0 < Z_prev) (hX_next : 0 < X_next) (hZ_next : 0 < Z_next) (hS_nn : 0 ≤ S_L1)
    (Θ : Finset (Space 3)) (hΘ : IsMaximalSeparated (1 / D_next) Θ)
    (e₁ e₂ : Space 3 → Space 3)
    (hframe : ∀ θ ∈ Θ, ‖e₁ θ‖ = 1 ∧ ‖e₂ θ‖ = 1 ∧
      inner ℝ θ (e₁ θ) = 0 ∧ inner ℝ θ (e₂ θ) = 0 ∧ inner ℝ (e₁ θ) (e₂ θ) = 0 ∧
      ∀ y : Space 3, y = inner ℝ y θ • θ + inner ℝ y (e₁ θ) • e₁ θ + inner ℝ y (e₂ θ) • e₂ θ)
    (v : Param 3) (Pset : Finset (Param 3)) (a : Param 3 → ℂ) (b_prev : Param 3 → Space 3 → ℂ)
    (hb_cont : ∀ P, Continuous (b_prev P))
    (hAtomSum : ∑ q ∈ activeAtoms Z_prev X_next Z_next v Pset,
      eLpNorm (flattenedWaveSum (atomSlice Z_prev X_next Z_next v Pset q) a (fun t => φ_prev t) b_prev) 1 (sphereProdMeas 3) ≤
      ENNReal.ofReal S_L1)
    (P_q : AtomIdx3D → Param 3) (N_cut : ℕ) :
    let I_n := Finset.Icc (-(N_cut : ℤ)) (N_cut : ℤ)
    let D6 := S3Glue3Main.D6_m
    let h_q0 : Space 3 → AtomIdx3D → (ℝ × ℝ) → ℝ → ℂ := fun θ q w t =>
      ∑ P ∈ atomSlice Z_prev X_next Z_next v Pset q,
        a P * b_prev P (S3Part1.capOmega D_next θ (e₁ θ) (e₂ θ) w) *
          φ_prev (t - piProj (S3Part1.capOmega D_next θ (e₁ θ) (e₂ θ) w) (P - P_q q))
    let α : Space 3 → AtomIdx3D → ℤ → ℝ := fun θ q n =>
      (∫ w in D6, ∫ t : ℝ, (1 + |(n : ℝ) - t|) ^ (-(12 : ℝ)) * ‖h_q0 θ q w t‖) +
      (Z_prev / D_next) * ∑ P ∈ atomSlice Z_prev X_next Z_next v Pset q, (1 + |(n : ℝ) - piProj θ (P - P_q q)|) ^ (-(12 : ℝ))
    (∀ θ ∈ Θ, ∀ q ∈ activeAtoms Z_prev X_next Z_next v Pset, ∀ n ∈ I_n,
      0 ≤ α θ q n ∧
      IntegrableOn (fun p : (ℝ × ℝ) × ℝ => (1 + |(n : ℝ) - p.2|) ^ (-(12 : ℝ)) * ‖h_q0 θ q p.1 p.2‖)
        (D6 ×ˢ Set.univ) volume) ∧
    (1 / D_next ^ 2) * ∑ θ ∈ Θ, ∑ q ∈ activeAtoms Z_prev X_next Z_next v Pset, ∑ n ∈ I_n, α θ q n ≤
      2160 * S_L1 + 250 * (Z_prev / D_next) * (Pset.card : ℝ) := by
  intro I_n D6 h_q0 α
  have hD_pos : 0 < D_next := by linarith
  have hθ_norm : ∀ θ ∈ Θ, ‖θ‖ = 1 := fun θ hθ => mem_sphere_zero_iff_norm.mp (hΘ.1 θ hθ)
  -- Integrability of `(w, t) ↦ ‖h_q0 θ q w t‖` on `D6 ×ˢ univ` (dominating by finite sum of `‖φ_prev‖`)
  have hhq0_int : ∀ θ ∈ Θ, ∀ q ∈ activeAtoms Z_prev X_next Z_next v Pset,
      IntegrableOn (fun p : (ℝ × ℝ) × ℝ => ‖h_q0 θ q p.1 p.2‖) (D6 ×ˢ Set.univ) volume := by
    intro θ hθ q _
    have hcap_c : Continuous (S3Part1.capOmega D_next θ (e₁ θ) (e₂ θ)) := S3Glue3Main.continuous_capOmega_m D_next θ (e₁ θ) (e₂ θ)
    have hcont : Continuous (fun p : (ℝ × ℝ) × ℝ => ‖h_q0 θ q p.1 p.2‖) := by
      dsimp only [h_q0]
      refine (S3Glue3Main.continuous_finset_sum_m _ _ fun P _ => ?_).norm
      have hpi : Continuous (fun p : (ℝ × ℝ) × ℝ => p.2 - piProj (S3Part1.capOmega D_next θ (e₁ θ) (e₂ θ) p.1) (P - P_q q)) := by
        unfold piProj; exact continuous_snd.sub (continuous_const.add ((innerSL ℝ (P - P_q q).1).continuous.comp (hcap_c.comp continuous_fst)))
      exact (continuous_const.mul ((hb_cont P).comp (hcap_c.comp continuous_fst))).mul (φ_prev.continuous.comp hpi)
    rw [IntegrableOn, ← S3Glue3Main.prod_D6_eq_restrict_m, integrable_prod_iff hcont.aestronglyMeasurable]
    have hfib : ∀ w ∈ D6, Integrable (fun t : ℝ => ‖h_q0 θ q w t‖) volume ∧
        ∫ t : ℝ, ‖h_q0 θ q w t‖ ≤
          ∑ P ∈ atomSlice Z_prev X_next Z_next v Pset q, ‖a P‖ * ‖b_prev P (S3Part1.capOmega D_next θ (e₁ θ) (e₂ θ) w)‖ * ∫ s : ℝ, ‖φ_prev s‖ := by
      intro w _
      have hterm : ∀ P ∈ atomSlice Z_prev X_next Z_next v Pset q,
          Integrable (fun t : ℝ => ‖a P‖ * ‖b_prev P (S3Part1.capOmega D_next θ (e₁ θ) (e₂ θ) w)‖ *
            ‖φ_prev (t - piProj (S3Part1.capOmega D_next θ (e₁ θ) (e₂ θ) w) (P - P_q q))‖) volume ∧
          ∫ t : ℝ, ‖a P‖ * ‖b_prev P (S3Part1.capOmega D_next θ (e₁ θ) (e₂ θ) w)‖ *
            ‖φ_prev (t - piProj (S3Part1.capOmega D_next θ (e₁ θ) (e₂ θ) w) (P - P_q q))‖ =
          ‖a P‖ * ‖b_prev P (S3Part1.capOmega D_next θ (e₁ θ) (e₂ θ) w)‖ * ∫ s : ℝ, ‖φ_prev s‖ := by
        intro P _; set sP := piProj (S3Part1.capOmega D_next θ (e₁ θ) (e₂ θ) w) (P - P_q q)
        have hmp := measurePreserving_add_right (volume : Measure ℝ) (-sP)
        have hi := ((hmp.integrable_comp_emb (Homeomorph.addRight (-sP)).measurableEmbedding).mpr φ_prev.integrable.norm).congr
          (Eventually.of_forall fun t => by show ‖φ_prev (t + -sP)‖ = ‖φ_prev (t - sP)‖; rw [← sub_eq_add_neg])
        have hv : ∫ t : ℝ, ‖φ_prev (t - sP)‖ = ∫ s : ℝ, ‖φ_prev s‖ := by
          have := hmp.integral_comp (Homeomorph.addRight (-sP)).measurableEmbedding (fun s => ‖φ_prev s‖)
          simpa [sub_eq_add_neg] using this
        exact ⟨hi.const_mul _, by rw [integral_const_mul, hv]⟩
      obtain ⟨hs_i, hs_eq⟩ := S3Glue3Main.integral_finset_sum_m (E := ℝ) (α := ℝ) (μ := volume) _ _ fun P hP => (hterm P hP).1
      have hpt : ∀ t : ℝ, ‖h_q0 θ q w t‖ ≤ ∑ P ∈ atomSlice Z_prev X_next Z_next v Pset q,
          ‖a P‖ * ‖b_prev P (S3Part1.capOmega D_next θ (e₁ θ) (e₂ θ) w)‖ *
            ‖φ_prev (t - piProj (S3Part1.capOmega D_next θ (e₁ θ) (e₂ θ) w) (P - P_q q))‖ := by
        intro t; dsimp only [h_q0]
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun P _ => by rw [norm_mul, norm_mul])
      have hi : Integrable (fun t : ℝ => ‖h_q0 θ q w t‖) volume :=
        hs_i.mono' (S3Glue3Main.continuous_snd_slice_m hcont w).aestronglyMeasurable
          (Eventually.of_forall fun t => by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hpt t)
      refine ⟨hi, (integral_mono hi hs_i hpt).trans (le_of_eq ?_)⟩
      rw [hs_eq]; exact Finset.sum_congr rfl fun P hP => (hterm P hP).2
    refine ⟨(ae_restrict_iff' S3Glue3Main.D6_meas_m).mpr (Eventually.of_forall fun w hw => (hfib w hw).1), ?_⟩
    have hdom_c : Continuous (fun w : ℝ × ℝ => ∑ P ∈ atomSlice Z_prev X_next Z_next v Pset q,
        ‖a P‖ * ‖b_prev P (S3Part1.capOmega D_next θ (e₁ θ) (e₂ θ) w)‖ * ∫ s : ℝ, ‖φ_prev s‖) := by
      have hcs : ∀ (S : Finset (Param 3)) (F : Param 3 → ℝ × ℝ → ℝ), (∀ P ∈ S, Continuous (F P)) → Continuous (fun w => ∑ P ∈ S, F P w) := by
        intro S F hF; induction S using Finset.induction_on with
        | empty => simpa using continuous_const
        | insert P S hP ih => simp_rw [Finset.sum_insert hP]; exact (hF P (Finset.mem_insert_self _ _)).add (ih fun Q hQ => hF Q (Finset.mem_insert_of_mem hQ))
      exact hcs _ _ fun P _ => (continuous_const.mul ((hb_cont P).comp hcap_c).norm).mul continuous_const
    have hdom_int : IntegrableOn (fun w : ℝ × ℝ => ∑ P ∈ atomSlice Z_prev X_next Z_next v Pset q,
        ‖a P‖ * ‖b_prev P (S3Part1.capOmega D_next θ (e₁ θ) (e₂ θ) w)‖ * ∫ s : ℝ, ‖φ_prev s‖) D6 volume :=
      (hdom_c.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set S3Glue3Main.D6_sub_box_m
    refine hdom_int.mono' hcont.aestronglyMeasurable.norm.integral_prod_right'
      ((ae_restrict_iff' S3Glue3Main.D6_meas_m).mpr (Eventually.of_forall fun w hw => ?_))
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    simp_rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact (hfib w hw).2
  have hpart1 : ∀ θ ∈ Θ, ∀ q ∈ activeAtoms Z_prev X_next Z_next v Pset, ∀ n ∈ I_n,
      0 ≤ α θ q n ∧
      IntegrableOn (fun p : (ℝ × ℝ) × ℝ => (1 + |(n : ℝ) - p.2|) ^ (-(12 : ℝ)) * ‖h_q0 θ q p.1 p.2‖)
        (D6 ×ˢ Set.univ) volume := by
    intro θ hθ q hq n _
    have h1_nn : 0 ≤ ∫ w in D6, ∫ t : ℝ, (1 + |(n : ℝ) - t|) ^ (-(12 : ℝ)) * ‖h_q0 θ q w t‖ :=
      setIntegral_nonneg S3Glue3Main.D6_meas_m fun w _ => integral_nonneg fun t =>
        mul_nonneg (Real.rpow_nonneg (by linarith [abs_nonneg ((n : ℝ) - t)]) _) (norm_nonneg _)
    have h2_nn : 0 ≤ (Z_prev / D_next) * ∑ P ∈ atomSlice Z_prev X_next Z_next v Pset q, (1 + |(n : ℝ) - piProj θ (P - P_q q)|) ^ (-(12 : ℝ)) :=
      mul_nonneg (div_nonneg hZ_prev.le hD_pos.le)
        (Finset.sum_nonneg fun P _ => Real.rpow_nonneg (by linarith [abs_nonneg ((n : ℝ) - piProj θ (P - P_q q))]) _)
    refine ⟨add_nonneg h1_nn h2_nn, ?_⟩
    have hbase := hhq0_int θ hθ q hq
    refine hbase.mono' ?_ (Eventually.of_forall fun p => ?_)
    · have hdec_c : Continuous (fun p : (ℝ × ℝ) × ℝ => (1 + |(n : ℝ) - p.2|) ^ (-(12 : ℝ))) :=
        (continuous_const.add (continuous_const.sub continuous_snd).abs).rpow_const fun p =>
          Or.inl (by show (1 : ℝ) + |(n : ℝ) - p.2| ≠ 0; linarith [abs_nonneg ((n : ℝ) - p.2)])
      exact hdec_c.aestronglyMeasurable.mul hbase.aestronglyMeasurable
    · rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (by linarith [abs_nonneg ((n : ℝ) - p.2)]) _) (norm_nonneg _))]
      have hle1 : (1 + |(n : ℝ) - p.2|) ^ (-(12 : ℝ)) ≤ 1 := by
        calc (1 + |(n : ℝ) - p.2|) ^ (-(12 : ℝ)) ≤ (1 : ℝ) ^ (-(12 : ℝ)) :=
              Real.rpow_le_rpow_of_nonpos zero_lt_one (by linarith [abs_nonneg ((n : ℝ) - p.2)]) (by norm_num)
          _ = 1 := Real.one_rpow _
      exact mul_le_of_le_one_left (norm_nonneg _) hle1
  refine ⟨hpart1, ?_⟩
  -- Split `∑ θ, ∑ q, ∑ n, α θ q n` into the `L^1` part and the `(Z_prev / D_next)` part!
  have hsum_α_n : ∀ θ ∈ Θ, ∀ q ∈ activeAtoms Z_prev X_next Z_next v Pset,
      ∑ n ∈ I_n, α θ q n ≤
        10 * (∫ w in D6, ∫ t : ℝ, ‖h_q0 θ q w t‖) +
        10 * (Z_prev / D_next) * ((atomSlice Z_prev X_next Z_next v Pset q).card : ℝ) := by
    intro θ hθ q hq
    dsimp only [α]; rw [Finset.sum_add_distrib]
    refine add_le_add ?_ ?_
    · -- Pull `∑ n ∈ I_n` inside `∫ w in D6, ∫ t` via `S3TailL2.sum_Icc_one_add_abs_neg12_le`!
      have hrew_n : ∀ n ∈ I_n, (∫ w in D6, ∫ t : ℝ, (1 + |(n : ℝ) - t|) ^ (-(12 : ℝ)) * ‖h_q0 θ q w t‖) =
          ∫ p : (ℝ × ℝ) × ℝ, (1 + |(n : ℝ) - p.2|) ^ (-(12 : ℝ)) * ‖h_q0 θ q p.1 p.2‖ ∂((volume.restrict D6).prod volume) := fun n hn => by
        have hi := (hpart1 θ hθ q hq n hn).2
        rw [IntegrableOn, ← S3Glue3Main.prod_D6_eq_restrict_m] at hi
        exact (integral_prod _ hi).symm
      rw [Finset.sum_congr rfl hrew_n]
      have hi_n : ∀ n ∈ I_n, Integrable (fun p : (ℝ × ℝ) × ℝ => (1 + |(n : ℝ) - p.2|) ^ (-(12 : ℝ)) * ‖h_q0 θ q p.1 p.2‖)
          ((volume.restrict D6).prod volume) := fun n hn => by
        have hi := (hpart1 θ hθ q hq n hn).2; rwa [IntegrableOn, ← S3Glue3Main.prod_D6_eq_restrict_m] at hi
      obtain ⟨hsi, hseq⟩ := S3Glue3Main.integral_finset_sum_m (E := ℝ) (α := (ℝ × ℝ) × ℝ) (μ := (volume.restrict D6).prod volume) I_n _ hi_n
      rw [← hseq]
      have hbase_p : Integrable (fun p : (ℝ × ℝ) × ℝ => ‖h_q0 θ q p.1 p.2‖) ((volume.restrict D6).prod volume) := by
        have hi := hhq0_int θ hθ q hq; rwa [IntegrableOn, ← S3Glue3Main.prod_D6_eq_restrict_m] at hi
      calc ∫ p, ∑ n ∈ I_n, (1 + |(n : ℝ) - p.2|) ^ (-(12 : ℝ)) * ‖h_q0 θ q p.1 p.2‖ ∂((volume.restrict D6).prod volume) ≤
            ∫ p, 10 * ‖h_q0 θ q p.1 p.2‖ ∂((volume.restrict D6).prod volume) := by
            refine integral_mono hsi (hbase_p.const_mul 10) fun p => ?_
            rw [← Finset.sum_mul]
            exact mul_le_mul_of_nonneg_right (S3TailL2.sum_Icc_one_add_abs_neg12_le N_cut p.2) (norm_nonneg _)
        _ = 10 * ∫ w in D6, ∫ t : ℝ, ‖h_q0 θ q w t‖ := by rw [integral_const_mul, integral_prod _ hbase_p]
    · rw [← Finset.mul_sum, Finset.sum_comm]
      calc (Z_prev / D_next) * ∑ P ∈ atomSlice Z_prev X_next Z_next v Pset q, ∑ n ∈ I_n, (1 + |(n : ℝ) - piProj θ (P - P_q q)|) ^ (-(12 : ℝ)) ≤
            (Z_prev / D_next) * ∑ _P ∈ atomSlice Z_prev X_next Z_next v Pset q, (10 : ℝ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun P _ => S3TailL2.sum_Icc_one_add_abs_neg12_le N_cut _) (by positivity)
        _ = 10 * (Z_prev / D_next) * ((atomSlice Z_prev X_next Z_next v Pset q).card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
  -- Bound `(1 / D_next^2) * ∑ θ ∈ Θ, ∫ w in D6, ∫ t, ‖h_q0 θ q w t‖ ≤ 216 * (eLpNorm ... 1).toReal` via `S3Part1.lintegral_sphere_cap_eq` + `cap_overlap_le_216`!
  have hcap_l1 : ∀ q ∈ activeAtoms Z_prev X_next Z_next v Pset,
      ENNReal.ofReal ((1 / D_next ^ 2) * ∑ θ ∈ Θ, ∫ w in D6, ∫ t : ℝ, ‖h_q0 θ q w t‖) ≤
        216 * eLpNorm (flattenedWaveSum (atomSlice Z_prev X_next Z_next v Pset q) a (fun t => φ_prev t) b_prev) 1 (sphereProdMeas 3) := by
    intro q hq
    let Fq : Metric.sphere (0 : Space 3) 1 × ℝ → ℂ :=
      flattenedWaveSum (atomSlice Z_prev X_next Z_next v Pset q) a (fun t => φ_prev t) b_prev
    have hFq_cont : Continuous Fq :=
      flattenedWaveSum_continuous _ a φ_prev b_prev hb_cont
    have hterm_θ : ∀ θ ∈ Θ,
        ENNReal.ofReal ((1 / D_next ^ 2) * ∫ w in D6, ∫ t : ℝ, ‖h_q0 θ q w t‖) ≤
          ∫⁻ u : Metric.sphere (0 : Space 3) 1,
            ({x : Space 3 | ‖x - θ‖ ≤ 5 / (2 * D_next)}).indicator (fun _ => ∫⁻ t : ℝ, ‖Fq (u, t)‖ₑ) (u : Space 3)
            ∂(volume : Measure (Space 3)).toSphere := by
      intro θ hθ
      obtain ⟨he1, he2, hθ1, hθ2, h12, hfr⟩ := hframe θ hθ
      have hbase_p : Integrable (fun p : (ℝ × ℝ) × ℝ => ‖h_q0 θ q p.1 p.2‖) ((volume.restrict D6).prod volume) := by
        have hi := hhq0_int θ hθ q hq; rwa [IntegrableOn, ← S3Glue3Main.prod_D6_eq_restrict_m] at hi
      have hofReal_int : ENNReal.ofReal (∫ w in D6, ∫ t : ℝ, ‖h_q0 θ q w t‖) =
          ∫⁻ w in D6, ∫⁻ t : ℝ, ‖h_q0 θ q w t‖ₑ := by
        rw [← integral_prod _ hbase_p, ofReal_integral_eq_lintegral_ofReal hbase_p (Eventually.of_forall fun _ => norm_nonneg _),
          lintegral_prod _ (hbase_p.aestronglyMeasurable.aemeasurable.ennreal_ofReal)]
        refine setLIntegral_congr_fun S3Glue3Main.D6_meas_m fun w _ => lintegral_congr fun t => ?_
        rw [← Real.eNorm_eq_ofReal (norm_nonneg _), eNorm_norm]
      -- Shift `t` by `-piProj (capOmega w) (P_q q)` to identify `h_q0 θ q w t` with `Fq (capOmega w, t)`!
      let g_sph : Space 3 → ℝ≥0∞ := fun u =>
        ({x : Space 3 | ‖x - θ‖ ≤ 5 / (2 * D_next)}).indicator
          (fun x => ∫⁻ t : ℝ, ‖∑ P ∈ atomSlice Z_prev X_next Z_next v Pset q, a P * b_prev P x * φ_prev (t - piProj x P)‖ₑ) u
      have hg_meas : Measurable g_sph := by
        have hS_m : MeasurableSet {x : Space 3 | ‖x - θ‖ ≤ 5 / (2 * D_next)} :=
          (isClosed_le (continuous_id.sub continuous_const).norm continuous_const).measurableSet
        have hcont_2 : Continuous (fun p : Space 3 × ℝ =>
            ‖∑ P ∈ atomSlice Z_prev X_next Z_next v Pset q, a P * b_prev P p.1 * φ_prev (p.2 - piProj p.1 P)‖ₑ) := by
          refine (S3Glue3Main.continuous_finset_sum_m _ _ fun P _ => ?_).eNorm
          have hpi : Continuous (fun p : Space 3 × ℝ => p.2 - piProj p.1 P) := by
            unfold piProj; exact continuous_snd.sub (continuous_const.add ((innerSL ℝ P.1).continuous.comp continuous_fst))
          exact (continuous_const.mul ((hb_cont P).comp continuous_fst)).mul (φ_prev.continuous.comp hpi)
        exact (hcont_2.measurable.lintegral_prod_right').indicator hS_m
      have hg_supp : ∀ u : Space 3, ‖u‖ = 1 → g_sph u ≠ 0 → ‖u - θ‖ ≤ 5 / (2 * D_next) := by
        intro u _ hne; by_contra hnot
        exact hne (Set.indicator_of_notMem hnot _)
      have hcap_eq := S3Part1.lintegral_sphere_cap_eq hD (hθ_norm θ hθ) he1 he2 hθ1 hθ2 h12 hfr g_sph hg_meas hg_supp
      have hlhs_eq : (∫⁻ u : Metric.sphere (0 : Space 3) 1, g_sph (u : Space 3) ∂(volume : Measure (Space 3)).toSphere) =
          ∫⁻ u : Metric.sphere (0 : Space 3) 1,
            ({x : Space 3 | ‖x - θ‖ ≤ 5 / (2 * D_next)}).indicator (fun _ => ∫⁻ t : ℝ, ‖Fq (u, t)‖ₑ) (u : Space 3)
            ∂(volume : Measure (Space 3)).toSphere := by
        refine lintegral_congr fun u => ?_; dsimp only [g_sph, Fq, flattenedWaveSum]
        by_cases hu : ‖(u : Space 3) - θ‖ ≤ 5 / (2 * D_next) <;> simp [hu]
      rw [← hlhs_eq, hcap_eq, ENNReal.ofReal_mul (by positivity), hofReal_int]
      refine mul_le_mul_of_nonneg_left ?_ bot_le
      have hD6_sub9 : D6 ⊆ {v : ℝ × ℝ | v.1 ^ 2 + v.2 ^ 2 < 9} := fun w hw => by
        show w.1 ^ 2 + w.2 ^ 2 < 9; linarith [show w.1 ^ 2 + w.2 ^ 2 < 6 from hw]
      refine (setLIntegral_mono' S3Glue3Main.D6_meas_m fun w hw => ?_).trans (lintegral_mono_set hD6_sub9)
      -- Pointwise on `w ∈ D6`: `‖capOmega w - θ‖ ≤ 5 / (2 D_next)` AND `1 ≤ 1 / √(1 - |w|^2 / D_next^2)`!
      have hw_close : ‖S3Part1.capOmega D_next θ (e₁ θ) (e₂ θ) w - θ‖ ≤ 5 / (2 * D_next) := by
        have h1θ : inner ℝ (e₁ θ) θ = 0 := by rw [real_inner_comm]; exact hθ1
        have h2θ : inner ℝ (e₂ θ) θ = 0 := by rw [real_inner_comm]; exact hθ2
        have h21 : inner ℝ (e₂ θ) (e₁ θ) = 0 := by rw [real_inner_comm]; exact h12
        have hw6 : w.1 ^ 2 + w.2 ^ 2 < 6 := hw
        have hrad_ge : (96 / 100 : ℝ) ^ 2 ≤ 1 - (w.1 ^ 2 + w.2 ^ 2) / D_next ^ 2 := by
          have : (w.1 ^ 2 + w.2 ^ 2) / D_next ^ 2 ≤ 6 / 100 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith only [hw6, hD]
          linarith
        have hsqrt_ge : 96 / 100 ≤ Real.sqrt (1 - (w.1 ^ 2 + w.2 ^ 2) / D_next ^ 2) := by
          rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 96 / 100)]
          exact Real.sqrt_le_sqrt hrad_ge
        have hnorm_om : ‖S3Part1.capOmega D_next θ (e₁ θ) (e₂ θ) w‖ = 1 :=
          S3Glue3Main.norm_capOmega_eq_one_m hD (hθ_norm θ hθ) he1 he2 hθ1 hθ2 h12 hw
        have hinner_om : inner ℝ (S3Part1.capOmega D_next θ (e₁ θ) (e₂ θ) w) θ = Real.sqrt (1 - (w.1 ^ 2 + w.2 ^ 2) / D_next ^ 2) := by
          unfold S3Part1.capOmega
          simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
            hθ_norm θ hθ, one_pow, mul_one, h1θ, h2θ, mul_zero, add_zero]
        have hinner_om' : inner ℝ θ (S3Part1.capOmega D_next θ (e₁ θ) (e₂ θ) w) = Real.sqrt (1 - (w.1 ^ 2 + w.2 ^ 2) / D_next ^ 2) := by
          rw [real_inner_comm]; exact hinner_om
        have hdist_sq : ‖S3Part1.capOmega D_next θ (e₁ θ) (e₂ θ) w - θ‖ ^ 2 =
            2 * (1 - Real.sqrt (1 - (w.1 ^ 2 + w.2 ^ 2) / D_next ^ 2)) := by
          rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
            real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hnorm_om, hθ_norm θ hθ,
            hinner_om, hinner_om']; ring
        have hsq_r : Real.sqrt (1 - (w.1 ^ 2 + w.2 ^ 2) / D_next ^ 2) ^ 2 = 1 - (w.1 ^ 2 + w.2 ^ 2) / D_next ^ 2 :=
          Real.sq_sqrt (by linarith)
        have hprod_eq : ‖S3Part1.capOmega D_next θ (e₁ θ) (e₂ θ) w - θ‖ ^ 2 *
            (1 + Real.sqrt (1 - (w.1 ^ 2 + w.2 ^ 2) / D_next ^ 2)) = 2 * ((w.1 ^ 2 + w.2 ^ 2) / D_next ^ 2) := by
          rw [hdist_sq]; nlinarith only [hsq_r]
        have hsq : ‖S3Part1.capOmega D_next θ (e₁ θ) (e₂ θ) w - θ‖ ^ 2 ≤ (5 / (2 * D_next)) ^ 2 := by
          have hv6 : 2 * ((w.1 ^ 2 + w.2 ^ 2) / D_next ^ 2) ≤ 12 / D_next ^ 2 := by
            have := div_le_div_of_nonneg_right hw6.le (by positivity : (0 : ℝ) ≤ D_next ^ 2)
            calc 2 * ((w.1 ^ 2 + w.2 ^ 2) / D_next ^ 2) ≤ 2 * (6 / D_next ^ 2) := mul_le_mul_of_nonneg_left this (by norm_num)
              _ = 12 / D_next ^ 2 := by ring
          have h196 : (196 / 100 : ℝ) * ‖S3Part1.capOmega D_next θ (e₁ θ) (e₂ θ) w - θ‖ ^ 2 ≤ 12 / D_next ^ 2 := by
            nlinarith only [hprod_eq, hsqrt_ge, hv6, sq_nonneg ‖S3Part1.capOmega D_next θ (e₁ θ) (e₂ θ) w - θ‖]
          calc ‖S3Part1.capOmega D_next θ (e₁ θ) (e₂ θ) w - θ‖ ^ 2 ≤ (100 / 196 : ℝ) * (12 / D_next ^ 2) := by linarith only [h196]
            _ = (300 / 49 : ℝ) * (1 / D_next ^ 2) := by ring
            _ ≤ (25 / 4 : ℝ) * (1 / D_next ^ 2) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
            _ = (5 / (2 * D_next)) ^ 2 := by ring
        nlinarith only [hsq, norm_nonneg (S3Part1.capOmega D_next θ (e₁ θ) (e₂ θ) w - θ),
          show (0 : ℝ) ≤ 5 / (2 * D_next) by positivity]
      have hjac_ge1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (1 / Real.sqrt (1 - (w.1 ^ 2 + w.2 ^ 2) / D_next ^ 2)) := by
        rw [← ENNReal.ofReal_one]; refine ENNReal.ofReal_le_ofReal ?_
        have hrad_pos : 0 < 1 - (w.1 ^ 2 + w.2 ^ 2) / D_next ^ 2 := by
          have : (w.1 ^ 2 + w.2 ^ 2) / D_next ^ 2 ≤ 6 / 100 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith only [show w.1 ^ 2 + w.2 ^ 2 < 6 from hw, hD]
          linarith
        rw [one_le_div (Real.sqrt_pos.mpr hrad_pos)]
        have hle1 : 1 - (w.1 ^ 2 + w.2 ^ 2) / D_next ^ 2 ≤ 1 := by
          have : 0 ≤ (w.1 ^ 2 + w.2 ^ 2) / D_next ^ 2 := by positivity
          linarith
        simpa using Real.sqrt_le_sqrt hle1
      have ht_sh : (∫⁻ t : ℝ, ‖h_q0 θ q w t‖ₑ) = g_sph (S3Part1.capOmega D_next θ (e₁ θ) (e₂ θ) w) := by
        dsimp only [g_sph]; rw [Set.indicator_of_mem hw_close]
        set s0 := piProj (S3Part1.capOmega D_next θ (e₁ θ) (e₂ θ) w) (P_q q)
        have hmp := (measurePreserving_add_right (volume : Measure ℝ) (-s0)).lintegral_comp_emb
          (Homeomorph.addRight (-s0)).measurableEmbedding (fun t => ‖h_q0 θ q w t‖ₑ)
        rw [← hmp]; refine lintegral_congr fun t => ?_
        congr 1; dsimp only [h_q0]; refine Finset.sum_congr rfl fun P _ => ?_
        congr 2; dsimp only [s0]; unfold piProj; simp only [Prod.snd_sub, Prod.fst_sub, inner_sub_left]; ring
      rw [ht_sh]
      calc g_sph (S3Part1.capOmega D_next θ (e₁ θ) (e₂ θ) w) = g_sph _ * 1 := (mul_one _).symm
        _ ≤ g_sph _ * ENNReal.ofReal (1 / Real.sqrt (1 - (w.1 ^ 2 + w.2 ^ 2) / D_next ^ 2)) :=
            mul_le_mul_of_nonneg_left hjac_ge1 bot_le
    -- Sum `hterm_θ` over `θ ∈ Θ` and apply `S3Bridge.cap_overlap_le_216`!
    have hnn_θ : ∀ θ ∈ Θ, 0 ≤ (1 / D_next ^ 2) * ∫ w in D6, ∫ t : ℝ, ‖h_q0 θ q w t‖ := fun θ _ =>
      mul_nonneg (by positivity) (setIntegral_nonneg S3Glue3Main.D6_meas_m fun _ _ => integral_nonneg fun _ => norm_nonneg _)
    rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg hnn_θ]
    have hlint_sum : ∀ (S : Finset (Space 3)) (F : Space 3 → Metric.sphere (0 : Space 3) 1 → ℝ≥0∞),
        (∀ θ ∈ S, Measurable (F θ)) →
        (∑ θ ∈ S, ∫⁻ u, F θ u ∂(volume : Measure (Space 3)).toSphere) =
          ∫⁻ u, ∑ θ ∈ S, F θ u ∂(volume : Measure (Space 3)).toSphere := by
      intro S F hF; induction S using Finset.induction_on with
      | empty => simp
      | insert θ S hθ ih =>
        simp_rw [Finset.sum_insert hθ]
        rw [ih fun θ' hθ' => hF θ' (Finset.mem_insert_of_mem hθ'), ← lintegral_add_left (hF θ (Finset.mem_insert_self _ _))]
    have hmeas_F : ∀ θ ∈ Θ, Measurable (fun u : Metric.sphere (0 : Space 3) 1 =>
        ({x : Space 3 | ‖x - θ‖ ≤ 5 / (2 * D_next)}).indicator (fun _ => ∫⁻ t : ℝ, ‖Fq (u, t)‖ₑ) (u : Space 3)) := by
      intro θ _
      have hset : MeasurableSet {u : Metric.sphere (0 : Space 3) 1 | ‖(u : Space 3) - θ‖ ≤ 5 / (2 * D_next)} :=
        (isClosed_le (continuous_subtypeVal.sub continuous_const).norm continuous_const).measurableSet
      have heq : (fun u : Metric.sphere (0 : Space 3) 1 =>
          ({x : Space 3 | ‖x - θ‖ ≤ 5 / (2 * D_next)}).indicator (fun _ => ∫⁻ t : ℝ, ‖Fq (u, t)‖ₑ) (u : Space 3)) =
          {u : Metric.sphere (0 : Space 3) 1 | ‖(u : Space 3) - θ‖ ≤ 5 / (2 * D_next)}.indicator
            (fun u => ∫⁻ t : ℝ, ‖Fq (u, t)‖ₑ) := funext fun u => by simp [Set.indicator_apply]
      rw [heq]; exact (hFq_cont.eNorm.measurable.lintegral_prod_right').indicator hset
    calc ∑ θ ∈ Θ, ENNReal.ofReal ((1 / D_next ^ 2) * ∫ w in D6, ∫ t : ℝ, ‖h_q0 θ q w t‖) ≤
          ∑ θ ∈ Θ, ∫⁻ u : Metric.sphere (0 : Space 3) 1,
            ({x : Space 3 | ‖x - θ‖ ≤ 5 / (2 * D_next)}).indicator (fun _ => ∫⁻ t : ℝ, ‖Fq (u, t)‖ₑ) (u : Space 3)
            ∂(volume : Measure (Space 3)).toSphere := Finset.sum_le_sum hterm_θ
      _ = ∫⁻ u : Metric.sphere (0 : Space 3) 1,
            ∑ θ ∈ Θ, ({x : Space 3 | ‖x - θ‖ ≤ 5 / (2 * D_next)}).indicator (fun _ => ∫⁻ t : ℝ, ‖Fq (u, t)‖ₑ) (u : Space 3)
            ∂(volume : Measure (Space 3)).toSphere := hlint_sum Θ _ hmeas_F
      _ ≤ ∫⁻ u : Metric.sphere (0 : Space 3) 1, (216 * ∫⁻ t : ℝ, ‖Fq (u, t)‖ₑ) ∂(volume : Measure (Space 3)).toSphere := by
          refine lintegral_mono fun u => ?_
          have hrew : ∑ θ ∈ Θ, ({x : Space 3 | ‖x - θ‖ ≤ 5 / (2 * D_next)}).indicator (fun _ => ∫⁻ t : ℝ, ‖Fq (u, t)‖ₑ) (u : Space 3) =
              ((Θ.filter (fun θ => ‖(u : Space 3) - θ‖ ≤ 5 / (2 * D_next))).card : ℝ≥0∞) * ∫⁻ t : ℝ, ‖Fq (u, t)‖ₑ := by
            symm
            calc ((Θ.filter (fun θ => ‖(u : Space 3) - θ‖ ≤ 5 / (2 * D_next))).card : ℝ≥0∞) * ∫⁻ t : ℝ, ‖Fq (u, t)‖ₑ =
                  ∑ _θ ∈ Θ.filter (fun θ => ‖(u : Space 3) - θ‖ ≤ 5 / (2 * D_next)), ∫⁻ t : ℝ, ‖Fq (u, t)‖ₑ := by
                  rw [Finset.sum_const, nsmul_eq_mul]
              _ = ∑ θ ∈ Θ.filter (fun θ => ‖(u : Space 3) - θ‖ ≤ 5 / (2 * D_next)),
                    ({x : Space 3 | ‖x - θ‖ ≤ 5 / (2 * D_next)}).indicator (fun _ => ∫⁻ t : ℝ, ‖Fq (u, t)‖ₑ) (u : Space 3) :=
                  Finset.sum_congr rfl fun θ hθ =>
                    (Set.indicator_of_mem (Finset.mem_filter.mp hθ).2 (fun _ => ∫⁻ t : ℝ, ‖Fq (u, t)‖ₑ)).symm
              _ = ∑ θ ∈ Θ, ({x : Space 3 | ‖x - θ‖ ≤ 5 / (2 * D_next)}).indicator (fun _ => ∫⁻ t : ℝ, ‖Fq (u, t)‖ₑ) (u : Space 3) :=
                  Finset.sum_subset (Finset.filter_subset _ _) fun θ hθ hnot =>
                    Set.indicator_of_notMem (fun h => hnot (Finset.mem_filter.mpr ⟨hθ, h⟩)) _
          rw [hrew]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast S3Bridge.cap_overlap_le_216 hD hΘ (u : Space 3)) bot_le
      _ = 216 * eLpNorm Fq 1 (sphereProdMeas 3) := by
          rw [lintegral_const_mul _ (hFq_cont.eNorm.measurable.lintegral_prod_right'), eLpNorm_one_eq_lintegral_enorm hFq_cont.aestronglyMeasurable]
          congr 1; exact (lintegral_prod _ hFq_cont.eNorm.measurable.aemeasurable).symm
  -- Combine over `q ∈ activeAtoms` and `θ ∈ Θ`!
  have hL1_tot : (1 / D_next ^ 2) * ∑ q ∈ activeAtoms Z_prev X_next Z_next v Pset,
      ∑ θ ∈ Θ, ∫ w in D6, ∫ t : ℝ, ‖h_q0 θ q w t‖ ≤ 216 * S_L1 := by
    have hnn_q : ∀ q ∈ activeAtoms Z_prev X_next Z_next v Pset,
        0 ≤ (1 / D_next ^ 2) * ∑ θ ∈ Θ, ∫ w in D6, ∫ t : ℝ, ‖h_q0 θ q w t‖ := fun q _ =>
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => setIntegral_nonneg S3Glue3Main.D6_meas_m fun _ _ => integral_nonneg fun _ => norm_nonneg _)
    have hle_enn : ENNReal.ofReal ((1 / D_next ^ 2) * ∑ q ∈ activeAtoms Z_prev X_next Z_next v Pset,
          ∑ θ ∈ Θ, ∫ w in D6, ∫ t : ℝ, ‖h_q0 θ q w t‖) ≤ ENNReal.ofReal (216 * S_L1) := by
      rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg hnn_q]
      calc ∑ q ∈ activeAtoms Z_prev X_next Z_next v Pset,
            ENNReal.ofReal ((1 / D_next ^ 2) * ∑ θ ∈ Θ, ∫ w in D6, ∫ t : ℝ, ‖h_q0 θ q w t‖) ≤
            ∑ q ∈ activeAtoms Z_prev X_next Z_next v Pset,
              216 * eLpNorm (flattenedWaveSum (atomSlice Z_prev X_next Z_next v Pset q) a (fun t => φ_prev t) b_prev) 1 (sphereProdMeas 3) :=
          Finset.sum_le_sum hcap_l1
        _ = 216 * ∑ q ∈ activeAtoms Z_prev X_next Z_next v Pset,
              eLpNorm (flattenedWaveSum (atomSlice Z_prev X_next Z_next v Pset q) a (fun t => φ_prev t) b_prev) 1 (sphereProdMeas 3) :=
          (Finset.mul_sum _ _ _).symm
        _ ≤ 216 * ENNReal.ofReal S_L1 := mul_le_mul_of_nonneg_left hAtomSum bot_le
        _ = ENNReal.ofReal (216 * S_L1) := by
          rw [ENNReal.ofReal_mul (by norm_num)]; norm_num
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hle_enn
  have hcard_atoms : ∑ q ∈ activeAtoms Z_prev X_next Z_next v Pset,
      ((atomSlice Z_prev X_next Z_next v Pset q).card : ℝ) = (Pset.card : ℝ) := by
    have h1 : ∑ q ∈ activeAtoms Z_prev X_next Z_next v Pset, (atomSlice Z_prev X_next Z_next v Pset q).card = Pset.card := by
      rw [sum_activeAtoms_eq_sum_activeCubes]
      calc ∑ idx₁ ∈ activeCubes Z_prev v Pset, ∑ q ∈ (activeAtoms Z_prev X_next Z_next v Pset).filter (fun q => q.1 = idx₁),
            (atomSlice Z_prev X_next Z_next v Pset q).card =
          ∑ idx₁ ∈ activeCubes Z_prev v Pset, (Pset.filter (fun P => P ∈ paramCube Z_prev v idx₁)).card :=
            Finset.sum_congr rfl fun idx₁ _ => sum_atoms_in_cube1_card hZ_prev hX_next hZ_next v Pset idx₁
        _ = Pset.card := sum_card_activeCubes_filter hZ_prev v Pset
    exact_mod_cast h1
  calc (1 / D_next ^ 2) * ∑ θ ∈ Θ, ∑ q ∈ activeAtoms Z_prev X_next Z_next v Pset, ∑ n ∈ I_n, α θ q n ≤
        (1 / D_next ^ 2) * ∑ θ ∈ Θ, ∑ q ∈ activeAtoms Z_prev X_next Z_next v Pset,
          (10 * (∫ w in D6, ∫ t : ℝ, ‖h_q0 θ q w t‖) +
            10 * (Z_prev / D_next) * ((atomSlice Z_prev X_next Z_next v Pset q).card : ℝ)) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun θ hθ => Finset.sum_le_sum fun q hq => hsum_α_n θ hθ q hq) (by positivity)
    _ = 10 * ((1 / D_next ^ 2) * ∑ q ∈ activeAtoms Z_prev X_next Z_next v Pset, ∑ θ ∈ Θ, ∫ w in D6, ∫ t : ℝ, ‖h_q0 θ q w t‖) +
        10 * ((Θ.card : ℝ) / D_next ^ 2) * (Z_prev / D_next) * (Pset.card : ℝ) := by
      simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, hcard_atoms, Finset.sum_const, nsmul_eq_mul]
      rw [Finset.sum_comm (s := Θ)]; ring
    _ ≤ 10 * (216 * S_L1) + 10 * 25 * (Z_prev / D_next) * (Pset.card : ℝ) := by
      have hΘ25 : (Θ.card : ℝ) / D_next ^ 2 ≤ 25 := by
        rw [div_le_iff₀ (by positivity)]; exact S3Bridge.cap_card_le_25_mul_D_sq hD hΘ
      exact add_le_add (mul_le_mul_of_nonneg_left hL1_tot (by norm_num))
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hΘ25 (by norm_num)) (by positivity)) (Nat.cast_nonneg _))
    _ = 2160 * S_L1 + 250 * (Z_prev / D_next) * (Pset.card : ℝ) := by ring

/-- Convert `eLpNorm (...) 2 (sphereProdMeas 3) ^ 2` to cap-chart `L^2(D6 × ℝ)` sum via `cap_overlap_le_216` + `lintegral_sphere_cap_eq`. -/
private lemma step3_sphere_l2_from_cap_3d
    (φ_L2 : SchwartzMap ℝ ℂ) {D_next : ℝ} (hD : 10 ≤ D_next)
    (Θ : Finset (Space 3)) (hΘ : IsMaximalSeparated (1 / D_next) Θ)
    (e₁ e₂ : Space 3 → Space 3)
    (hframe : ∀ θ ∈ Θ, ‖e₁ θ‖ = 1 ∧ ‖e₂ θ‖ = 1 ∧
      inner ℝ θ (e₁ θ) = 0 ∧ inner ℝ θ (e₂ θ) = 0 ∧ inner ℝ (e₁ θ) (e₂ θ) = 0 ∧
      ∀ y : Space 3, y = inner ℝ y θ • θ + inner ℝ y (e₁ θ) • e₁ θ + inner ℝ y (e₂ θ) • e₂ θ)
    (ψ : Space 3 → Space 3 → ℝ) (hψ_cont : ∀ θ ∈ Θ, Continuous (ψ θ))
    (hψ_supp : ∀ θ ∈ Θ, ∀ u, ψ θ u ≠ 0 → ‖u - θ‖ ≤ 2 / D_next)
    (hψ_one : ∀ u ∈ unitSphere 3, ∑ θ ∈ Θ, ψ θ u = 1)
    (Γ : Space 3 → SchwartzMap (Param 3) ℂ)
    (S_X : Finset (Param 3)) (a : Param 3 → ℂ) (b_prev : Param 3 → Space 3 → ℂ) (hb_cont : ∀ P, Continuous (b_prev P)) :
    let M_new : Param 3 → Space 3 → ℂ := fun P u => ∑ θ ∈ Θ, (ψ θ u : ℂ) * Γ θ (chartL D_next θ P)
    (eLpNorm (flattenedWaveSum S_X a (fun t => φ_L2 t) (fun P u => b_prev P u - b_prev P u * M_new P u)) 2 (sphereProdMeas 3)) ^ (2 : ℕ) ≤
      ENNReal.ofReal (432 * (1 / D_next ^ 2) * ∑ θ ∈ Θ,
        ∫ p : (ℝ × ℝ) × ℝ,
          ‖(ψ θ (S3Part1.capOmega D_next θ (e₁ θ) (e₂ θ) p.1) : ℂ) *
            ∑ P ∈ S_X, a P * b_prev P (S3Part1.capOmega D_next θ (e₁ θ) (e₂ θ) p.1) *
              ((1 : ℂ) - Γ θ (chartL D_next θ P)) *
              φ_L2 (p.2 - piProj (S3Part1.capOmega D_next θ (e₁ θ) (e₂ θ) p.1) P)‖ ^ 2
          ∂((volume.restrict S3Glue3Main.D6_m).prod volume)) := by
  intro M_new
  have hθ_norm : ∀ θ ∈ Θ, ‖θ‖ = 1 := fun θ hθ => mem_sphere_zero_iff_norm.mp (hΘ.1 θ hθ)
  let F_tot : Metric.sphere (0 : Space 3) 1 × ℝ → ℂ :=
    flattenedWaveSum S_X a (fun t => φ_L2 t) (fun P u => b_prev P u - b_prev P u * M_new P u)
  let F_cap : Space 3 → Space 3 → ℝ → ℂ := fun θ u t =>
    (ψ θ u : ℂ) * ∑ P ∈ S_X, a P * b_prev P u * ((1 : ℂ) - Γ θ (chartL D_next θ P)) * φ_L2 (t - piProj u P)
  have hF_split : ∀ z : Metric.sphere (0 : Space 3) 1 × ℝ, F_tot z = ∑ θ ∈ Θ, F_cap θ (z.1 : Space 3) z.2 := by
    intro z; dsimp only [F_tot, flattenedWaveSum, F_cap, M_new]
    have h1 : (∑ θ ∈ Θ, (ψ θ (z.1 : Space 3) : ℂ)) = 1 := by
      rw [← Complex.ofReal_sum, hψ_one (z.1 : Space 3) z.1.2, Complex.ofReal_one]
    have hpt : ∀ P ∈ S_X, a P * (b_prev P (z.1 : Space 3) - b_prev P (z.1 : Space 3) * ∑ θ ∈ Θ, (ψ θ (z.1 : Space 3) : ℂ) * Γ θ (chartL D_next θ P)) *
        φ_L2 (z.2 - piProj (z.1 : Space 3) P) =
        ∑ θ ∈ Θ, (ψ θ (z.1 : Space 3) : ℂ) * (a P * b_prev P (z.1 : Space 3) * ((1 : ℂ) - Γ θ (chartL D_next θ P)) * φ_L2 (z.2 - piProj (z.1 : Space 3) P)) := by
      intro P _
      have hsub : (1 : ℂ) - ∑ θ ∈ Θ, (ψ θ (z.1 : Space 3) : ℂ) * Γ θ (chartL D_next θ P) =
          ∑ θ ∈ Θ, (ψ θ (z.1 : Space 3) : ℂ) * ((1 : ℂ) - Γ θ (chartL D_next θ P)) := by
        conv_lhs => rw [← h1]
        rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun _ _ => by ring
      calc a P * (b_prev P (z.1 : Space 3) - b_prev P (z.1 : Space 3) * ∑ θ ∈ Θ, (ψ θ (z.1 : Space 3) : ℂ) * Γ θ (chartL D_next θ P)) * φ_L2 (z.2 - piProj (z.1 : Space 3) P) =
            (a P * b_prev P (z.1 : Space 3) * φ_L2 (z.2 - piProj (z.1 : Space 3) P)) * ((1 : ℂ) - ∑ θ ∈ Θ, (ψ θ (z.1 : Space 3) : ℂ) * Γ θ (chartL D_next θ P)) := by ring
        _ = (a P * b_prev P (z.1 : Space 3) * φ_L2 (z.2 - piProj (z.1 : Space 3) P)) * (∑ θ ∈ Θ, (ψ θ (z.1 : Space 3) : ℂ) * ((1 : ℂ) - Γ θ (chartL D_next θ P))) := by rw [hsub]
        _ = _ := by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
    rw [Finset.sum_congr rfl hpt, Finset.sum_comm]
    refine Finset.sum_congr rfl fun θ _ => (Finset.mul_sum _ _ _).symm
  have hpt_cs : ∀ z : Metric.sphere (0 : Space 3) 1 × ℝ,
      ‖F_tot z‖ₑ ^ (2 : ℕ) ≤ 216 * ∑ θ ∈ Θ, ‖F_cap θ (z.1 : Space 3) z.2‖ₑ ^ (2 : ℕ) := by
    intro z; rw [hF_split z]
    let Θ_u := Θ.filter (fun θ => ‖(z.1 : Space 3) - θ‖ ≤ 5 / (2 * D_next))
    have hsum_filt : ∑ θ ∈ Θ, F_cap θ (z.1 : Space 3) z.2 = ∑ θ ∈ Θ_u, F_cap θ (z.1 : Space 3) z.2 := by
      symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun θ hθ hnot => ?_
      have hnot' : ¬(‖(z.1 : Space 3) - θ‖ ≤ 5 / (2 * D_next)) := fun h => hnot (Finset.mem_filter.mpr ⟨hθ, h⟩)
      have hψ0 : ψ θ (z.1 : Space 3) = 0 := by
        by_contra hne; have := hψ_supp θ hθ _ hne
        exact hnot' (this.trans (by rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith))
      simp [F_cap, hψ0]
    rw [hsum_filt]
    have hreal := S3Glue3Main.norm_sum_sq_le_card_m Θ_u (fun θ => F_cap θ (z.1 : Space 3) z.2)
    have hcard : (Θ_u.card : ℝ) ≤ 216 := by exact_mod_cast S3Bridge.cap_overlap_le_216 hD hΘ (z.1 : Space 3)
    have hreal2 : ‖∑ θ ∈ Θ_u, F_cap θ (z.1 : Space 3) z.2‖ ^ 2 ≤ 216 * ∑ θ ∈ Θ, ‖F_cap θ (z.1 : Space 3) z.2‖ ^ 2 := by
      calc _ ≤ (Θ_u.card : ℝ) * ∑ θ ∈ Θ_u, ‖F_cap θ (z.1 : Space 3) z.2‖ ^ 2 := hreal
        _ ≤ 216 * ∑ θ ∈ Θ, ‖F_cap θ (z.1 : Space 3) z.2‖ ^ 2 :=
            mul_le_mul hcard (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => sq_nonneg _)
              (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by norm_num)
    have h1 := ENNReal.ofReal_le_ofReal hreal2
    rw [ENNReal.ofReal_pow (norm_nonneg _), ← Real.eNorm_eq_ofReal (norm_nonneg _), eNorm_norm,
      ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)] at h1
    refine h1.trans (le_of_eq ?_)
    have h216 : ENNReal.ofReal 216 = 216 := by norm_num
    rw [h216]; congr 1; refine Finset.sum_congr rfl fun θ _ => ?_
    rw [ENNReal.ofReal_pow (norm_nonneg _), ← Real.eNorm_eq_ofReal (norm_nonneg _), eNorm_norm]
  have hF_cap_cont : ∀ θ ∈ Θ, Continuous (fun p : Space 3 × ℝ => F_cap θ p.1 p.2) := fun θ hθ => by
    dsimp only [F_cap]
    refine (Complex.continuous_ofReal.comp ((hψ_cont θ hθ).comp continuous_fst)).mul
      (S3Glue3Main.continuous_finset_sum_m S_X _ fun P _ => ?_)
    have hpi : Continuous (fun p : Space 3 × ℝ => p.2 - piProj p.1 P) := by
      unfold piProj; exact continuous_snd.sub (continuous_const.add ((innerSL ℝ P.1).continuous.comp continuous_fst))
    exact (((continuous_const.mul ((hb_cont P).comp continuous_fst)).mul continuous_const).mul (φ_L2.continuous.comp hpi))
  have hF_tot_cont : Continuous F_tot := by
    have hrew : F_tot = fun z : Metric.sphere (0 : Space 3) 1 × ℝ => ∑ θ ∈ Θ, F_cap θ (z.1 : Space 3) z.2 := funext hF_split
    rw [hrew]
    exact S3Glue3Main.continuous_finset_sum_m Θ _ fun θ hθ =>
      (hF_cap_cont θ hθ).comp ((continuous_subtypeVal.comp continuous_fst).prodMk continuous_snd)
  have heLp2 : (eLpNorm F_tot 2 (sphereProdMeas 3)) ^ (2 : ℕ) = ∫⁻ z, ‖F_tot z‖ₑ ^ (2 : ℕ) ∂(sphereProdMeas 3) := by
    rw [eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num), eLpNorm']
    · simp only [ENNReal.toReal_ofNat]
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, Nat.cast_ofNat,
        one_div_mul_cancel (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one]
      refine lintegral_congr fun z => by rw [← ENNReal.rpow_natCast]; norm_cast
    · exact hF_tot_cont.aestronglyMeasurable
  have hlint_sum : ∀ (S : Finset (Space 3)) (F : Space 3 → Metric.sphere (0 : Space 3) 1 × ℝ → ℝ≥0∞),
      (∀ θ ∈ S, Measurable (F θ)) →
      (∫⁻ z, ∑ θ ∈ S, F θ z ∂(sphereProdMeas 3)) = ∑ θ ∈ S, ∫⁻ z, F θ z ∂(sphereProdMeas 3) := by
    intro S F hF; induction S using Finset.induction_on with
    | empty => simp
    | insert θ S hθ ih =>
      simp_rw [Finset.sum_insert hθ]; rw [lintegral_add_left (hF θ (Finset.mem_insert_self _ _)), ih fun θ' hθ' => hF θ' (Finset.mem_insert_of_mem hθ')]
  have hcap_bd : ∀ θ ∈ Θ,
      (∫⁻ z, ‖F_cap θ (z.1 : Space 3) z.2‖ₑ ^ (2 : ℕ) ∂(sphereProdMeas 3)) ≤
        ENNReal.ofReal (2 * (1 / D_next ^ 2) *
          ∫ p : (ℝ × ℝ) × ℝ, ‖F_cap θ (S3Part1.capOmega D_next θ (e₁ θ) (e₂ θ) p.1) p.2‖ ^ 2 ∂((volume.restrict S3Glue3Main.D6_m).prod volume)) := by
    intro θ hθ
    obtain ⟨he1, he2, hθ1, hθ2, h12, hfr⟩ := hframe θ hθ
    have hm_z : Measurable (fun z : Metric.sphere (0 : Space 3) 1 × ℝ => ‖F_cap θ (z.1 : Space 3) z.2‖ₑ ^ (2 : ℕ)) :=
      (((hF_cap_cont θ hθ).comp ((continuous_subtypeVal.comp continuous_fst).prodMk continuous_snd)).eNorm.measurable).pow_const 2
    rw [sphereProdMeas, lintegral_prod _ hm_z.aemeasurable]
    let g_θ : Space 3 → ℝ≥0∞ := fun u => ∫⁻ t : ℝ, ‖F_cap θ u t‖ₑ ^ (2 : ℕ)
    have hg_m : Measurable g_θ := ((hF_cap_cont θ hθ).eNorm.measurable.pow_const 2).lintegral_prod_right'
    have hg_supp : ∀ u : Space 3, ‖u‖ = 1 → g_θ u ≠ 0 → ‖u - θ‖ ≤ 5 / (2 * D_next) := by
      intro u _ hne; by_contra hnot
      have hψ0 : ψ θ u = 0 := by
        by_contra hne'; exact hnot ((hψ_supp θ hθ u hne').trans (by rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith))
      exact hne (by dsimp only [g_θ, F_cap]; simp [hψ0])
    rw [S3Part1.lintegral_sphere_cap_eq hD (hθ_norm θ hθ) he1 he2 hθ1 hθ2 h12 hfr g_θ hg_m hg_supp]
    -- On `v ∈ {v | v.1^2 + v.2^2 < 9}`: vanishes for `v ∉ D6` (since `ψ θ (capOmega v) = 0` for `v.1^2 + v.2^2 > 4`!), and `1/√ ≤ 2`!
    have hvan_out : ∀ v : ℝ × ℝ, 4 < v.1 ^ 2 + v.2 ^ 2 → g_θ (S3Part1.capOmega D_next θ (e₁ θ) (e₂ θ) v) = 0 := by
      intro v hv
      have hψ0 : ψ θ (S3Part1.capOmega D_next θ (e₁ θ) (e₂ θ) v) = 0 := by
        by_contra hne
        have hcl := hψ_supp θ hθ _ hne
        have h1θ : inner ℝ (e₁ θ) θ = 0 := by rw [real_inner_comm]; exact hθ1
        have h2θ : inner ℝ (e₂ θ) θ = 0 := by rw [real_inner_comm]; exact hθ2
        have h21 : inner ℝ (e₂ θ) (e₁ θ) = 0 := by rw [real_inner_comm]; exact h12
        have hdiff : S3Part1.capOmega D_next θ (e₁ θ) (e₂ θ) v - θ =
            (Real.sqrt (1 - (v.1 ^ 2 + v.2 ^ 2) / D_next ^ 2) - 1) • θ + (v.1 / D_next) • e₁ θ + (v.2 / D_next) • e₂ θ := by
          unfold S3Part1.capOmega; rw [sub_smul, one_smul]; abel
        have hsq : (v.1 / D_next) ^ 2 + (v.2 / D_next) ^ 2 ≤ ‖S3Part1.capOmega D_next θ (e₁ θ) (e₂ θ) v - θ‖ ^ 2 := by
          rw [hdiff, ← real_inner_self_eq_norm_sq]
          simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
            RCLike.conj_to_real, real_inner_self_eq_norm_sq, hθ_norm θ hθ, he1, he2, one_pow,
            hθ1, hθ2, h12, h1θ, h2θ, h21, mul_zero, add_zero, zero_add, mul_one]
          nlinarith only [sq_nonneg (Real.sqrt (1 - (v.1 ^ 2 + v.2 ^ 2) / D_next ^ 2) - 1)]
        have hcl2 := pow_le_pow_left₀ (norm_nonneg _) hcl 2
        have hD2_pos : 0 < D_next ^ 2 := by positivity
        have h1 : (v.1 ^ 2 + v.2 ^ 2) / D_next ^ 2 ≤ 4 / D_next ^ 2 := by
          have : (v.1 / D_next) ^ 2 + (v.2 / D_next) ^ 2 = (v.1 ^ 2 + v.2 ^ 2) / D_next ^ 2 := by ring
          have : (2 / D_next) ^ 2 = 4 / D_next ^ 2 := by ring
          linarith
        rw [div_le_div_iff_of_pos_right hD2_pos] at h1; linarith
      dsimp only [g_θ, F_cap]; simp [hψ0]
    have hpt9 : ∀ v ∈ {v : ℝ × ℝ | v.1 ^ 2 + v.2 ^ 2 < 9},
        g_θ (S3Part1.capOmega D_next θ (e₁ θ) (e₂ θ) v) * ENNReal.ofReal (1 / Real.sqrt (1 - (v.1 ^ 2 + v.2 ^ 2) / D_next ^ 2)) ≤
          S3Glue3Main.D6_m.indicator (fun v => 2 * g_θ (S3Part1.capOmega D_next θ (e₁ θ) (e₂ θ) v)) v := by
      intro v hv
      by_cases hv6 : v ∈ S3Glue3Main.D6_m
      · rw [Set.indicator_of_mem hv6, mul_comm]
        refine mul_le_mul_of_nonneg_right ?_ bot_le
        have h2 : ENNReal.ofReal (1 / Real.sqrt (1 - (v.1 ^ 2 + v.2 ^ 2) / D_next ^ 2)) ≤ ENNReal.ofReal 2 := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hrad : 1 / 4 ≤ 1 - (v.1 ^ 2 + v.2 ^ 2) / D_next ^ 2 := by
            have : (v.1 ^ 2 + v.2 ^ 2) / D_next ^ 2 ≤ 9 / 100 := by
              rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith only [show v.1 ^ 2 + v.2 ^ 2 < 9 from hv, hD]
            linarith
          have hrt : 1 / 2 ≤ Real.sqrt (1 - (v.1 ^ 2 + v.2 ^ 2) / D_next ^ 2) := by
            rw [show (1 / 2 : ℝ) = Real.sqrt (1 / 4) by rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
            exact Real.sqrt_le_sqrt hrad
          rw [div_le_iff₀ (by linarith)]; linarith
        simpa using h2
      · have hv4 : 4 < v.1 ^ 2 + v.2 ^ 2 := by
          have : 6 ≤ v.1 ^ 2 + v.2 ^ 2 := by by_contra hlt; push Not at hlt; exact hv6 hlt
          linarith
        rw [hvan_out v hv4, zero_mul]; exact bot_le
    -- Integrability of `‖F_cap θ (capOmega p.1) p.2‖^2` on `μD`
    have hF_sq_int : Integrable (fun p : (ℝ × ℝ) × ℝ => ‖F_cap θ (S3Part1.capOmega D_next θ (e₁ θ) (e₂ θ) p.1) p.2‖ ^ 2)
        ((volume.restrict S3Glue3Main.D6_m).prod volume) := by
      have hcont : Continuous (fun p : (ℝ × ℝ) × ℝ => ‖F_cap θ (S3Part1.capOmega D_next θ (e₁ θ) (e₂ θ) p.1) p.2‖ ^ 2) :=
        ((hF_cap_cont θ hθ).comp (((S3Glue3Main.continuous_capOmega_m D_next θ (e₁ θ) (e₂ θ)).comp continuous_fst).prodMk continuous_snd)).norm.pow 2
      obtain ⟨Mφ, hMφ⟩ := φ_L2.decay' 0 0
      have hφ2_int : Integrable (fun u : ℝ => ‖φ_L2 u‖ ^ 2) volume :=
        (φ_L2.integrable.norm.const_mul (max 1 Mφ)).mono' (φ_L2.continuous.norm.pow 2).aestronglyMeasurable
          (Eventually.of_forall fun u => by
            rw [Real.norm_of_nonneg (sq_nonneg _), sq]
            have h1 : ‖φ_L2 u‖ ≤ max 1 Mφ := by have := hMφ u; simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at this; exact this.trans (le_max_right _ _)
            exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _))
      -- Compactness of `Icc (-3) 3 × Icc (-3) 3` bounds `‖ψ θ‖ * ‖a P‖ * ‖b_prev P‖ * ‖1 - Γ‖` uniformly!
      have hK_c : Continuous (fun w : ℝ × ℝ => (S_X.card : ℝ) * ∑ P ∈ S_X,
          ‖(ψ θ (S3Part1.capOmega D_next θ (e₁ θ) (e₂ θ) w) : ℂ) * a P * b_prev P (S3Part1.capOmega D_next θ (e₁ θ) (e₂ θ) w) *
            ((1 : ℂ) - Γ θ (chartL D_next θ P))‖ ^ 2) := by
        have hcs : ∀ (S : Finset (Param 3)) (F : Param 3 → ℝ × ℝ → ℝ), (∀ P ∈ S, Continuous (F P)) → Continuous (fun w => ∑ P ∈ S, F P w) := by
          intro S F hF; induction S using Finset.induction_on with
          | empty => simpa using continuous_const
          | insert P S hP ih => simp_rw [Finset.sum_insert hP]; exact (hF P (Finset.mem_insert_self _ _)).add (ih fun Q hQ => hF Q (Finset.mem_insert_of_mem hQ))
        exact continuous_const.mul (hcs S_X _ fun P _ =>
          ((((Complex.continuous_ofReal.comp ((hψ_cont θ hθ).comp (S3Glue3Main.continuous_capOmega_m D_next θ (e₁ θ) (e₂ θ)))).mul continuous_const).mul
            ((hb_cont P).comp (S3Glue3Main.continuous_capOmega_m D_next θ (e₁ θ) (e₂ θ)))).mul continuous_const).norm.pow 2)
      obtain ⟨M_box, hM_box⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact (Set.Icc (-3 : ℝ) 3 ×ˢ Set.Icc (-3 : ℝ) 3)).exists_bound_of_continuousOn hK_c.continuousOn
      rw [integrable_prod_iff hcont.aestronglyMeasurable]
      have hfib : ∀ w ∈ S3Glue3Main.D6_m, Integrable (fun t : ℝ => ‖F_cap θ (S3Part1.capOmega D_next θ (e₁ θ) (e₂ θ) w) t‖ ^ 2) volume ∧
          ∫ t : ℝ, ‖F_cap θ (S3Part1.capOmega D_next θ (e₁ θ) (e₂ θ) w) t‖ ^ 2 ≤ max 0 M_box * ∫ u : ℝ, ‖φ_L2 u‖ ^ 2 := by
        intro w hw
        have hpt : ∀ t : ℝ, ‖F_cap θ (S3Part1.capOmega D_next θ (e₁ θ) (e₂ θ) w) t‖ ^ 2 ≤
            (S_X.card : ℝ) * ∑ P ∈ S_X,
              ‖(ψ θ (S3Part1.capOmega D_next θ (e₁ θ) (e₂ θ) w) : ℂ) * a P * b_prev P (S3Part1.capOmega D_next θ (e₁ θ) (e₂ θ) w) *
                ((1 : ℂ) - Γ θ (chartL D_next θ P))‖ ^ 2 * ‖φ_L2 (t - piProj (S3Part1.capOmega D_next θ (e₁ θ) (e₂ θ) w) P)‖ ^ 2 := by
          intro t; dsimp only [F_cap]; rw [Finset.mul_sum]
          refine (S3Glue3Main.norm_sum_sq_le_card_m S_X _).trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun P _ => ?_) (Nat.cast_nonneg _))
          have heq : (ψ θ (S3Part1.capOmega D_next θ (e₁ θ) (e₂ θ) w) : ℂ) * (a P * b_prev P (S3Part1.capOmega D_next θ (e₁ θ) (e₂ θ) w) *
              ((1 : ℂ) - Γ θ (chartL D_next θ P)) * φ_L2 (t - piProj (S3Part1.capOmega D_next θ (e₁ θ) (e₂ θ) w) P)) =
              ((ψ θ (S3Part1.capOmega D_next θ (e₁ θ) (e₂ θ) w) : ℂ) * a P * b_prev P (S3Part1.capOmega D_next θ (e₁ θ) (e₂ θ) w) *
                ((1 : ℂ) - Γ θ (chartL D_next θ P))) * φ_L2 (t - piProj (S3Part1.capOmega D_next θ (e₁ θ) (e₂ θ) w) P) := by ring
          rw [heq, norm_mul, mul_pow]
        have hterm : ∀ P ∈ S_X, Integrable (fun t : ℝ =>
            ‖(ψ θ (S3Part1.capOmega D_next θ (e₁ θ) (e₂ θ) w) : ℂ) * a P * b_prev P (S3Part1.capOmega D_next θ (e₁ θ) (e₂ θ) w) *
              ((1 : ℂ) - Γ θ (chartL D_next θ P))‖ ^ 2 * ‖φ_L2 (t - piProj (S3Part1.capOmega D_next θ (e₁ θ) (e₂ θ) w) P)‖ ^ 2) volume ∧
            ∫ t : ℝ, ‖(ψ θ (S3Part1.capOmega D_next θ (e₁ θ) (e₂ θ) w) : ℂ) * a P * b_prev P (S3Part1.capOmega D_next θ (e₁ θ) (e₂ θ) w) *
              ((1 : ℂ) - Γ θ (chartL D_next θ P))‖ ^ 2 * ‖φ_L2 (t - piProj (S3Part1.capOmega D_next θ (e₁ θ) (e₂ θ) w) P)‖ ^ 2 =
            ‖(ψ θ (S3Part1.capOmega D_next θ (e₁ θ) (e₂ θ) w) : ℂ) * a P * b_prev P (S3Part1.capOmega D_next θ (e₁ θ) (e₂ θ) w) *
              ((1 : ℂ) - Γ θ (chartL D_next θ P))‖ ^ 2 * ∫ u : ℝ, ‖φ_L2 u‖ ^ 2 := by
          intro P _; set sP := piProj (S3Part1.capOmega D_next θ (e₁ θ) (e₂ θ) w) P
          have hmp := measurePreserving_add_right (volume : Measure ℝ) (-sP)
          have hi := ((hmp.integrable_comp_emb (Homeomorph.addRight (-sP)).measurableEmbedding).mpr hφ2_int).congr
            (Eventually.of_forall fun t => by show ‖φ_L2 (t + -sP)‖ ^ 2 = ‖φ_L2 (t - sP)‖ ^ 2; rw [← sub_eq_add_neg])
          have hv : ∫ t : ℝ, ‖φ_L2 (t - sP)‖ ^ 2 = ∫ u : ℝ, ‖φ_L2 u‖ ^ 2 := by
            have := hmp.integral_comp (Homeomorph.addRight (-sP)).measurableEmbedding (fun u => ‖φ_L2 u‖ ^ 2)
            simpa [sub_eq_add_neg] using this
          exact ⟨hi.const_mul _, by rw [integral_const_mul, hv]⟩
        obtain ⟨hsi, hseq⟩ := S3Glue3Main.integral_finset_sum_m (E := ℝ) (α := ℝ) (μ := volume) S_X _ fun P hP => (hterm P hP).1
        have hi : Integrable (fun t : ℝ => ‖F_cap θ (S3Part1.capOmega D_next θ (e₁ θ) (e₂ θ) w) t‖ ^ 2) volume :=
          (hsi.const_mul _).mono' (S3Glue3Main.continuous_snd_slice_m hcont w).aestronglyMeasurable
            (Eventually.of_forall fun t => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt t)
        refine ⟨hi, (integral_mono hi (hsi.const_mul _) hpt).trans ?_⟩
        rw [integral_const_mul, hseq, Finset.sum_congr rfl fun P hP => (hterm P hP).2, ← Finset.sum_mul, ← mul_assoc]
        have hMb : (S_X.card : ℝ) * ∑ P ∈ S_X,
            ‖(ψ θ (S3Part1.capOmega D_next θ (e₁ θ) (e₂ θ) w) : ℂ) * a P * b_prev P (S3Part1.capOmega D_next θ (e₁ θ) (e₂ θ) w) *
              ((1 : ℂ) - Γ θ (chartL D_next θ P))‖ ^ 2 ≤ max 0 M_box := by
          have := hM_box w (S3Glue3Main.D6_sub_box_m hw)
          rw [Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _))] at this
          exact this.trans (le_max_right _ _)
        exact mul_le_mul_of_nonneg_right hMb (integral_nonneg fun _ => sq_nonneg _)
      refine ⟨(ae_restrict_iff' S3Glue3Main.D6_meas_m).mpr (Eventually.of_forall fun w hw => (hfib w hw).1), ?_⟩
      refine (integrableOn_const S3Glue3Main.D6_fin_m : Integrable (fun _ : ℝ × ℝ => max 0 M_box * ∫ u : ℝ, ‖φ_L2 u‖ ^ 2) (volume.restrict S3Glue3Main.D6_m)).mono'
        hcont.aestronglyMeasurable.norm.integral_prod_right'
        ((ae_restrict_iff' S3Glue3Main.D6_meas_m).mpr (Eventually.of_forall fun w hw => by
          rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
          simp_rw [Real.norm_of_nonneg (sq_nonneg _)]; exact (hfib w hw).2))
    have hB9_m : MeasurableSet {v : ℝ × ℝ | v.1 ^ 2 + v.2 ^ 2 < 9} :=
      (isOpen_lt ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const).measurableSet
    calc ENNReal.ofReal (1 / D_next ^ 2) * ∫⁻ v in {v : ℝ × ℝ | v.1 ^ 2 + v.2 ^ 2 < 9},
            g_θ (S3Part1.capOmega D_next θ (e₁ θ) (e₂ θ) v) * ENNReal.ofReal (1 / Real.sqrt (1 - (v.1 ^ 2 + v.2 ^ 2) / D_next ^ 2)) ≤
          ENNReal.ofReal (1 / D_next ^ 2) * ∫⁻ v in {v : ℝ × ℝ | v.1 ^ 2 + v.2 ^ 2 < 9},
            S3Glue3Main.D6_m.indicator (fun v => 2 * g_θ (S3Part1.capOmega D_next θ (e₁ θ) (e₂ θ) v)) v :=
        mul_le_mul_of_nonneg_left (setLIntegral_mono' hB9_m hpt9) bot_le
      _ ≤ ENNReal.ofReal (1 / D_next ^ 2) * ∫⁻ v : ℝ × ℝ,
            S3Glue3Main.D6_m.indicator (fun v => 2 * g_θ (S3Part1.capOmega D_next θ (e₁ θ) (e₂ θ) v)) v :=
        mul_le_mul_of_nonneg_left (setLIntegral_le_lintegral _ _) bot_le
      _ = ENNReal.ofReal (1 / D_next ^ 2) * (2 * ∫⁻ v in S3Glue3Main.D6_m, g_θ (S3Part1.capOmega D_next θ (e₁ θ) (e₂ θ) v)) := by
        have hm_g : Measurable (fun v : ℝ × ℝ => g_θ (S3Part1.capOmega D_next θ (e₁ θ) (e₂ θ) v)) :=
          hg_m.comp (S3Glue3Main.continuous_capOmega_m D_next θ (e₁ θ) (e₂ θ)).measurable
        rw [lintegral_indicator S3Glue3Main.D6_meas_m, lintegral_const_mul _ hm_g]
      _ = ENNReal.ofReal (2 * (1 / D_next ^ 2) *
            ∫ p : (ℝ × ℝ) × ℝ, ‖F_cap θ (S3Part1.capOmega D_next θ (e₁ θ) (e₂ θ) p.1) p.2‖ ^ 2 ∂((volume.restrict S3Glue3Main.D6_m).prod volume)) := by
        have hlint_eq : (∫⁻ v in S3Glue3Main.D6_m, g_θ (S3Part1.capOmega D_next θ (e₁ θ) (e₂ θ) v)) =
            ENNReal.ofReal (∫ p : (ℝ × ℝ) × ℝ, ‖F_cap θ (S3Part1.capOmega D_next θ (e₁ θ) (e₂ θ) p.1) p.2‖ ^ 2 ∂((volume.restrict S3Glue3Main.D6_m).prod volume)) := by
          rw [ofReal_integral_eq_lintegral_ofReal hF_sq_int (Eventually.of_forall fun _ => sq_nonneg _),
            lintegral_prod _ hF_sq_int.aestronglyMeasurable.aemeasurable.ennreal_ofReal]
          refine setLIntegral_congr_fun S3Glue3Main.D6_meas_m fun v _ => lintegral_congr fun t => ?_
          rw [ENNReal.ofReal_pow (norm_nonneg _), ← Real.eNorm_eq_ofReal (norm_nonneg _), eNorm_norm]
        rw [hlint_eq, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← mul_assoc,
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring
  rw [heLp2]
  have hnn_cap : ∀ θ ∈ Θ, 0 ≤ 2 * (1 / D_next ^ 2) *
      ∫ p : (ℝ × ℝ) × ℝ, ‖F_cap θ (S3Part1.capOmega D_next θ (e₁ θ) (e₂ θ) p.1) p.2‖ ^ 2 ∂((volume.restrict S3Glue3Main.D6_m).prod volume) :=
    fun θ _ => mul_nonneg (by positivity) (integral_nonneg fun _ => sq_nonneg _)
  calc ∫⁻ z, ‖F_tot z‖ₑ ^ (2 : ℕ) ∂(sphereProdMeas 3) ≤
        ∫⁻ z, 216 * ∑ θ ∈ Θ, ‖F_cap θ (z.1 : Space 3) z.2‖ₑ ^ (2 : ℕ) ∂(sphereProdMeas 3) := lintegral_mono hpt_cs
    _ = 216 * ∑ θ ∈ Θ, ∫⁻ z, ‖F_cap θ (z.1 : Space 3) z.2‖ₑ ^ (2 : ℕ) ∂(sphereProdMeas 3) := by
        have hm_each : ∀ θ ∈ Θ, Measurable (fun z : Metric.sphere (0 : Space 3) 1 × ℝ => ‖F_cap θ (z.1 : Space 3) z.2‖ₑ ^ (2 : ℕ)) :=
          fun θ hθ => (((hF_cap_cont θ hθ).comp ((continuous_subtypeVal.comp continuous_fst).prodMk continuous_snd)).eNorm.measurable).pow_const 2
        have hm_sum : Measurable (fun z : Metric.sphere (0 : Space 3) 1 × ℝ => ∑ θ ∈ Θ, ‖F_cap θ (z.1 : Space 3) z.2‖ₑ ^ (2 : ℕ)) := by
          have hms : ∀ (S : Finset (Space 3)) (F : Space 3 → Metric.sphere (0 : Space 3) 1 × ℝ → ℝ≥0∞),
              (∀ θ ∈ S, Measurable (F θ)) → Measurable (fun z => ∑ θ ∈ S, F θ z) := by
            intro S F hF; induction S using Finset.induction_on with
            | empty => exact measurable_const
            | insert θ S hθ ih => simp_rw [Finset.sum_insert hθ]; exact (hF θ (Finset.mem_insert_self _ _)).add (ih fun θ' hθ' => hF θ' (Finset.mem_insert_of_mem hθ'))
          exact hms Θ _ hm_each
        rw [lintegral_const_mul _ hm_sum, hlint_sum Θ _ hm_each]
    _ ≤ 216 * ∑ θ ∈ Θ, ENNReal.ofReal (2 * (1 / D_next ^ 2) *
          ∫ p : (ℝ × ℝ) × ℝ, ‖F_cap θ (S3Part1.capOmega D_next θ (e₁ θ) (e₂ θ) p.1) p.2‖ ^ 2 ∂((volume.restrict S3Glue3Main.D6_m).prod volume)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hcap_bd) bot_le
    _ = ENNReal.ofReal (432 * (1 / D_next ^ 2) * ∑ θ ∈ Θ,
          ∫ p : (ℝ × ℝ) × ℝ, ‖F_cap θ (S3Part1.capOmega D_next θ (e₁ θ) (e₂ θ) p.1) p.2‖ ^ 2 ∂((volume.restrict S3Glue3Main.D6_m).prod volume)) := by
        rw [← ENNReal.ofReal_sum_of_nonneg hnn_cap, show (216 : ℝ≥0∞) = ENNReal.ofReal 216 by norm_num,
          ← ENNReal.ofReal_mul (by norm_num), ← Finset.mul_sum]
        congr 1; ring

set_option maxHeartbeats 800000 in
/-- **Single high/low wavepacket density step (`lem_3_3_wavepacket_high_low_step`, Regime I, `d = 3`)**:
PROVED with 0 sorries, 0 new axioms, using nested frequency profiles `(φ_prev, φ_next, φ_L2)`. -/
private lemma lem_3_3_wavepacket_high_low_step
    (φ_prev φ_next φ_L2 : SchwartzMap ℝ ℂ)
    (hφ_L2_supp : HasCompactSupport (fun ρ : ℝ => ∫ t : ℝ, φ_L2 t * ePhase (-(t * ρ))))
    (hφ_L2_zero : (0 : ℝ) ∉ tsupport (fun ρ : ℝ => ∫ t : ℝ, φ_L2 t * ePhase (-(t * ρ))))
    (hφ_prev_supp : HasCompactSupport (fun ρ : ℝ => ∫ t : ℝ, φ_prev t * ePhase (-(t * ρ))))
    (B : ℕ) (hB : 10 ≤ B)
    (M_Z : ℕ)
    (C_cap : ℕ → ℝ) (hC_cap : ∀ m : ℕ, 1 ≤ C_cap m)
    (hCap : ∀ (D : ℝ), 10 ≤ D →
      ∃ (Θ : Finset (Space 3)) (ψ : Space 3 → Space 3 → ℝ),
        IsMaximalSeparated (1 / D) Θ ∧
        (∀ θ ∈ Θ, ContDiff ℝ (∞ : WithTop ℕ∞) (ψ θ)) ∧
        (∀ θ ∈ Θ, ∀ u, 0 ≤ ψ θ u) ∧
        (∀ θ ∈ Θ, ∀ u, ψ θ u ≠ 0 → ‖u - θ‖ ≤ 2 / D) ∧
        (∀ u, ∑ θ ∈ Θ, ψ θ u ≤ 1) ∧
        (∀ u ∈ unitSphere 3, ∑ θ ∈ Θ, ψ θ u = 1) ∧
        (∀ m : ℕ, ∀ u : Space 3,
          ∑ θ ∈ Θ, ‖iteratedFDeriv ℝ m (ψ θ) u‖ ≤ C_cap m * D ^ m))
    (δ : ℝ) (hδ : 0 < δ)
    (hφ_nest : ∀ ρ η : ℝ, fourier1 (fun t => φ_L2 t) ρ ≠ 0 → |η| ≤ δ →
      fourier1 (fun t => φ_prev t) (ρ - η) = 1)
    (C_deriv : ℕ → ℝ) (hC_deriv : ∀ m : ℕ, 1 ≤ C_deriv m)
    (η : ℝ) (hη : 0 < η) :
    ∃ C_step : ℝ, 1 ≤ C_step ∧
      ∀ (V Z_prev D_prev lam S_L1 : ℝ),
        2 ≤ V →
        1 ≤ Z_prev →
        Z_prev ≤ V ^ M_Z →
        1 ≤ D_prev →
        D_prev ≤ Z_prev →
        1 ≤ lam →
        lam ≤ V ^ (8 : ℕ) →
        0 ≤ S_L1 →
        let D_next := (V * Z_prev) ^ B
        let X_next := D_next ^ (2 : ℕ)
        let Z_next := V ^ (2 : ℕ) * X_next
        ∀ (v : Param 3) (Pset : Finset (Param 3)) (a : Param 3 → ℂ)
          (b_prev : Param 3 → Space 3 → ℂ),
          (V ^ (2 : ℕ) ≤ Z_prev ∨ (Pset.card : ℝ) ≤ S_L1) →
          IsParamSeparated 1 Pset →
          (∀ P ∈ Pset, ‖a P‖ ≤ 1) →
          (∀ P, ContDiff ℝ (∞ : WithTop ℕ∞) (b_prev P)) →
          (∀ P u, ‖b_prev P u‖ ≤ 1) →
          (∀ m ≤ 6, ∀ P u, ‖iteratedFDeriv ℝ m (b_prev P) u‖ ≤ C_deriv m * D_prev ^ m) →
          (∑ q ∈ activeAtoms Z_prev X_next Z_next v Pset,
            eLpNorm (flattenedWaveSum (atomSlice Z_prev X_next Z_next v Pset q)
              a (fun t => φ_prev t) b_prev) 1 (sphereProdMeas 3) ≤
            ENNReal.ofReal S_L1) →
          ∃ (M_new : Param 3 → Space 3 → ℂ)
            (Ω : CubeIdx3D → Set (Metric.sphere (0 : Space 3) 1 × ℝ))
            (w_fp : CubeIdx3D → ℝ),
            IsWavepacketLayer C_cap D_next δ M_new ∧
            (∀ idx_R, MeasurableSet (Ω idx_R)) ∧
            (∀ idx_R, 0 ≤ w_fp idx_R) ∧
            (∀ idx_R ∈ activeCubes Z_next v Pset,
              (sphereProdMeas 3) (Ω idx_R) ≤ ENNReal.ofReal (w_fp idx_R)) ∧
            (∑ idx_X ∈ activeCubes X_next v Pset,
              (eLpNorm
                (flattenedWaveSum (Pset.filter (fun P => P ∈ paramCube X_next v idx_X))
                  a (fun t => φ_L2 t) (fun P u => b_prev P u - b_prev P u * M_new P u))
                2 (sphereProdMeas 3)) ^ (2 : ℕ) ≤
              ENNReal.ofReal (C_step * V ^ η *
                (lam * S_L1 + (1 / V ^ (12 : ℕ)) * (Pset.card : ℝ)))) ∧
            (∑ idx_R ∈ activeCubes Z_next v Pset, w_fp idx_R ≤
              C_step * V ^ (3 * η) *
                ((1 / lam) * S_L1 + (1 / V ^ (12 : ℕ)) * (Pset.card : ℝ))) ∧
            (∀ idx_R ∈ activeCubes Z_next v Pset,
              ∀ S' : Finset (Param 3),
                S' ⊆ Pset.filter (fun P => P ∈ paramCube Z_next v idx_R) →
                ∫⁻ z in (Ω idx_R)ᶜ,
                  ‖flattenedWaveSum S' a (fun t => φ_next t)
                    (fun P u => b_prev P u * M_new P u) z‖ₑ ∂(sphereProdMeas 3) ≤
                ENNReal.ofReal (C_step * (1 / V ^ (4 : ℕ)) * (S'.card : ℝ))) := by
  -- 1. Build all `V`-independent objects & constants ONCE!
  let η₀ : ℝ := min η (1 / 4)
  have hη₀_pos : 0 < η₀ := lt_min hη (by norm_num)
  let N_tail : ℕ := Nat.ceil ((8 * (B : ℝ) * ((M_Z : ℝ) + 1) + 100) / η₀) + 100
  obtain ⟨β, hβ_re, hβ_int, hβ_supp⟩ :=
    S3Glue12.exists_nonneg_schwartz_kernel_3d exists_window_schwartz
      (fun f g ξ τ r₁ r₂ hf hg hne => by
        obtain ⟨ξ₁, τ₁, ξ₂, τ₂, h1, h2, rfl, rfl⟩ := fourier4_mul_supp f g ξ τ hne
        exact ⟨(norm_add_le _ _).trans (add_le_add (hf _ _ h1).1 (hg _ _ h2).1),
          (abs_add_le _ _).trans (add_le_add (hf _ _ h1).2 (hg _ _ h2).2)⟩)
      schwartz_param3_integrable δ hδ
  -- Uniform `L^1` derivative norms `M_Γ` and `N_tail`-decay `C_Γ_tail` from `β` alone!
  have hβ_int_norm : ∀ m : ℕ, Integrable (fun Z : Param 3 => ‖iteratedFDeriv ℝ m (fun Q => β Q) Z‖) volume :=
    fun m => S3KernelExt.schwartz_iteratedFDeriv_norm_integrable β m
  let M_Γ : ℝ := max 1 (∑ m ∈ Finset.range 6, ∫ Z : Param 3, ‖iteratedFDeriv ℝ m (fun Q => β Q) Z‖)
  have hM_Γ : 1 ≤ M_Γ := le_max_left _ _
  have hβ_tail_all : ∀ m : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 1 ≤ R →
      ∫ Z in {Z : Param 3 | R ≤ ‖Z‖}, ‖iteratedFDeriv ℝ m (fun Q => β Q) Z‖ ≤ C / R ^ N_tail :=
    fun m => S3Kernel.schwartz_param3_deriv_tail_bound β m N_tail
  choose Cβ_m hCβ_m_pos hCβ_m using hβ_tail_all
  let C_Γ_tail : ℝ := max 1 (∑ m ∈ Finset.range 5, Cβ_m m)
  have hC_Γ_tail : 1 ≤ C_Γ_tail := le_max_left _ _
  have hCβ_le : ∀ m ≤ 4, Cβ_m m ≤ C_Γ_tail := fun m hm =>
    (Finset.single_le_sum (f := Cβ_m) (fun r _ => (hCβ_m_pos r).le) (Finset.mem_range.mpr (by omega))).trans (le_max_right _ _)
  obtain ⟨C_φ_tail, hCφ_tail_pos, hφ_tail⟩ := S3FinalFP.schwartz_1d_tail_lintegral φ_next N_tail
  -- Partition of unity `ζ`, reproducing kernel `K_prev`, Peetre constant `C_peet`, annulus `(r_in, R_out, M_φ)`
  obtain ⟨ζ, hζ_cd, hζ_bd, hζ_supp, hζ_sum, hζ_cut⟩ := S3Taylor.exists_partition_unity_Z
  obtain ⟨K_prev, hK_repro⟩ := S3Step1.exists_reproducing_kernel_1d φ_prev hφ_prev_supp
  obtain ⟨C_peet, hC_peet_pos, hpeet⟩ := S3Step1.integral_one_add_abs_neg12_le
  obtain ⟨r_in, R_out, M_φ, hr_in, hR_out, hM_φ, hφL2_cd, hφL2_supp_a, hφL2_bd_a⟩ :=
    S3Asm1.exists_fourier1_annulus_bounds φ_L2 hφ_L2_supp hφ_L2_zero
  -- Instantiate Step 1 & Step 3 universal constants (`C_om, C_kap6, C_sl, C_rho, C_osc, C_pt, C_ψ, C_c0, C_g3`)!
  obtain ⟨C_om, hC_om, hcap_bd⟩ := S3Asm3.capOmega_slice_deriv_bound S3Taylor.sqrt_cap_slice_iteratedDeriv_bound
  obtain ⟨C_kap7, hC_kap7, hkap_bd7⟩ :=
    S3Osc3D.kappaD_slice_iteratedDeriv_bound S3Taylor.sqrt_cap_slice_iteratedDeriv_bound
      (fun {g a b Λ M} hΛ hM n hcd hlb hbd k hk s hs => S3Osc.norm_iteratedDeriv_inv_ofReal_le hΛ hM n hcd hlb hbd k hk s hs) 7
  have hkap_bd6 : ∀ (D c s : ℝ), 10 ≤ D → s ^ 2 + c ^ 2 < 9 →
      ContDiffAt ℝ (∞ : WithTop ℕ∞) (fun t => S3Osc3D.kappaD_o3 D (t, c)) s ∧
      ∀ k ≤ 6, ‖iteratedDeriv k (fun t => S3Osc3D.kappaD_o3 D (t, c)) s‖ ≤ C_kap7 :=
    fun D c s hD hsc => ⟨(hkap_bd7 D c s hD hsc).1, fun k hk => (hkap_bd7 D c s hD hsc).2 k (by omega)⟩
  obtain ⟨C_sl, hC_sl, hosc_v⟩ :=
    S3Osc3D2.osc_slice_v_bound (fun {a b} hab => S3Osc.oscillatory_1d_ibp_N hab 6)
      S3Taylor.deriv_kappaD_slice_abs_le hC_kap7 hkap_bd7 hr_in hR_out
  obtain ⟨C_rho, hC_rho, hosc_rho⟩ :=
    S3Osc3D3.osc_slice_rho_bound (fun {a b} hab => S3Osc.oscillatory_1d_ibp_N hab 6) hr_in hR_out
  obtain ⟨C_osc, hC_osc, hosc⟩ :=
    S3Asm2.oscillatory_inner_prod_3d φ_L2 hr_in hR_out hM_φ hφL2_cd hφL2_supp_a hφL2_bd_a
      (S3Bridge.plancherel_conv_1d φ_L2) S3Osc3D2.iteratedDeriv_star_eq S3Asm1.norm_iteratedDeriv_mul_le6
      S3Osc3D2.iteratedDeriv_integral_Icc2 hC_sl hosc_v hC_rho hosc_rho S3Part1.piProj_capOmega_eq_chartL
  obtain ⟨C_pt, hC_pt, hpt_bd⟩ :=
    S3Asm3.single_point_wave_slice_deriv_bound φ_prev C_deriv hC_deriv S3Chain.faa_di_bruno_banach_1d_zero
      hC_om hC_kap7 hcap_bd hkap_bd6 S3Part1.piProj_capOmega_eq_chartL
  obtain ⟨C_ψ, hC_ψ, hψ_cap_bd⟩ :=
    S3Asm4.psi_capOmega_bounds C_cap hC_cap S3Chain.faa_di_bruno_banach_1d_zero hC_om hcap_bd
  obtain ⟨C_c0, hC_c0, hc0_bd⟩ :=
    S3Asm4.step1_h0_c0_bound φ_prev K_prev hK_repro hC_peet_pos hpeet S3Step1.square_avg_bound_2d hC_pt
  have hconv1 : ∀ w x : ℝ, φ_L2 (x - w) = ∫ y : ℝ, φ_L2 (x - y) * φ_prev (y - w) := fun w x => by
    have h0 := S3Conv.conv_identity_ePhase_1d φ_prev φ_L2 hφ_nest (τ := 0) (by simp [hδ.le]) w x
    have he0 : ePhase 0 = 1 := by unfold ePhase; simp
    simpa [mul_zero, he0] using h0
  obtain ⟨C_g3, hC_g3, hg3⟩ :=
    S3Glue3Main.lem_3_3_l2_single_cube_cap_3d (ι := AtomIdx3D) φ_prev φ_L2 (δ := δ) ζ hζ_cd hζ_bd hζ_supp hζ_sum hζ_cut
      hC_ψ hC_pt hC_c0 hC_osc hM_Γ hC_Γ_tail S3Taylor.taylor_order5_param3 hconv1
      (fun Γ hΓ_s m W₀ v w x => S3Conv.conv_identity_slice_param3 Γ hδ hΓ_s φ_prev φ_L2 hφ_nest W₀ m v w x)
      (S3TailL2.young_l2_conv_1d φ_L2)
      (fun A_X S_q S_X hA hS w hw s F {B_tail} hBt hFc hFl hm =>
        S3Glue3.glue3_conv_l2_of_energy_bound φ_L2 (S3TailL2.young_l2_conv_1d φ_L2) A_X S_q S_X hA hS w hw s F hBt hFc hFl hm)
      hosc
      (fun Iset W α hα {H₀ M_cube} hH₀ hM hcube W₀ =>
        S3Osc.sum_nonheavy_cubes_decay6 Iset W α hα hH₀ hM (fun c => by
          have heq_f : Iset.filter (fun i => (∀ j : Fin 3, (c.1 j : ℝ) * H₀ ≤ (W i).1 j ∧ (W i).1 j < ((c.1 j : ℝ) + 1) * H₀) ∧
              (c.2 : ℝ) * H₀ ≤ (W i).2 ∧ (W i).2 < ((c.2 : ℝ) + 1) * H₀) =
              Iset.filter (fun i => S3Glue3Main.cubeIdxH0_m H₀ (W i) = c) := by
            refine Finset.filter_congr fun i _ => ?_
            have hH₀_pos : 0 < H₀ := by linarith
            unfold S3Glue3Main.cubeIdxH0_m
            rw [Prod.ext_iff, funext_iff]
            simp only [Int.floor_eq_iff, le_div_iff₀ hH₀_pos, div_lt_iff₀ hH₀_pos]
          rw [heq_f]; exact hcube c) W₀)
      S3Osc3D3.gram_l2_bound_of_decay6
  -- Final `C_step`
  let I_φn : ℝ := ∫ t : ℝ, ‖φ_next t‖
  let volS : ℝ := ((volume : Measure (Space 3)).toSphere Set.univ).toReal
  let C_tail_fp : ℝ := volS * (C_Γ_tail * I_φn + C_φ_tail)
  let C_meas_fp : ℝ := (2805 ^ 4 * 60000 : ℝ) * 2500
  let C_l2_tot : ℝ := 432 * C_g3 * 250000
  let C_step : ℝ := max 1 (max C_tail_fp (max C_meas_fp C_l2_tot))
  refine ⟨C_step, le_max_left _ _, ?_⟩
  intro V Z_prev D_prev lam S_L1 hV hZ1 hZ_pow hD_prev hDZ hlam1 hlam8 hS_nn
    D_next X_next Z_next v Pset a b_prev hZ_or_S hsep ha hb_cd hb_norm hb_deriv hAtomSum
  have hD_ge10 : 10 ≤ D_next := by
    dsimp only [D_next]
    have h1 : (2 : ℝ) ^ 10 ≤ (V * Z_prev) ^ B :=
      (pow_le_pow_right₀ (by norm_num) hB).trans (pow_le_pow_left₀ (by norm_num) (by nlinarith only [hV, hZ1]) B)
    norm_num at h1; linarith
  have hX_ge1 : 1 ≤ X_next := by dsimp only [X_next]; nlinarith only [hD_ge10]
  have hZ_next_pos : 0 < Z_next := by dsimp only [Z_next]; positivity
  let H₀ : ℝ := 100 * V ^ η₀
  let N_cut : ℕ := Nat.ceil (10 * X_next * V ^ (10 : ℕ)) + 10
  let I_n : Finset ℤ := Finset.Icc (-(N_cut : ℤ)) (N_cut : ℤ)
  obtain ⟨hH₀_100, hH₀_le, hDHZ, hH₀_4, hH₀_12, hscale_l2, hscale_fp⟩ :=
    step3_scale_arith_3d hB hη hV hZ1 hZ_pow hlam1 hlam8 hS_nn (Nat.cast_nonneg Pset.card) hZ_or_S
  -- Cap partition `(Θ, ψ)` and tangent frames `(e₁ θ, e₂ θ)`
  obtain ⟨Θ, ψ, hΘ, hψ_cd, hψ_nn, hψ_supp, hψ_sum_le, hψ_one, hψ_deriv⟩ := hCap D_next hD_ge10
  have hθ_norm : ∀ θ ∈ Θ, ‖θ‖ = 1 := fun θ hθ => mem_sphere_zero_iff_norm.mp (hΘ.1 θ hθ)
  have hfr_ex : ∀ θ : Space 3, ∃ e₁ e₂ : Space 3, ‖θ‖ = 1 →
      ‖e₁‖ = 1 ∧ ‖e₂‖ = 1 ∧ inner ℝ θ e₁ = 0 ∧ inner ℝ θ e₂ = 0 ∧ inner ℝ e₁ e₂ = 0 ∧
      ∀ y : Space 3, y = inner ℝ y θ • θ + inner ℝ y e₁ • e₁ + inner ℝ y e₂ • e₂ := by
    intro θ; by_cases h : ‖θ‖ = 1
    · obtain ⟨e₁, e₂, h1⟩ := S3Part1.exists_tangentFrame3 h; exact ⟨e₁, e₂, fun _ => h1⟩
    · exact ⟨0, 0, fun h' => (h h').elim⟩
  choose e₁ e₂ hfr_all using hfr_ex
  have hframe : ∀ θ ∈ Θ, ‖e₁ θ‖ = 1 ∧ ‖e₂ θ‖ = 1 ∧
      inner ℝ θ (e₁ θ) = 0 ∧ inner ℝ θ (e₂ θ) = 0 ∧ inner ℝ (e₁ θ) (e₂ θ) = 0 ∧
      ∀ y : Space 3, y = inner ℝ y θ • θ + inner ℝ y (e₁ θ) • e₁ θ + inner ℝ y (e₂ θ) • e₂ θ :=
    fun θ hθ => hfr_all θ (hθ_norm θ hθ)
  -- Representative point `P_q q ∈ atomSlice ... q` for each active atom `q`
  have hPq_ex : ∀ q : AtomIdx3D, ∃ P₀ : Param 3,
      q ∈ activeAtoms Z_prev X_next Z_next v Pset → P₀ ∈ atomSlice Z_prev X_next Z_next v Pset q := by
    intro q; by_cases hq : q ∈ activeAtoms Z_prev X_next Z_next v Pset
    · obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp hq
      refine ⟨P, fun _ => ?_⟩
      rw [atomSlice_eq_filter_idx (by linarith) (by linarith) hZ_next_pos]
      exact Finset.mem_filter.mpr ⟨hP, rfl⟩
    · exact ⟨0, fun h => (hq h).elim⟩
  choose P_q hPq_mem using hPq_ex
  -- Define `h_q0`, `α`, mass sum bound, heavy cubes `ℬ θ`, sets `E_θ`, and `Γ θ`!
  let D6 := S3Glue3Main.D6_m
  let h_q0 : Space 3 → AtomIdx3D → (ℝ × ℝ) → ℝ → ℂ := fun θ q w t =>
    ∑ P ∈ atomSlice Z_prev X_next Z_next v Pset q,
      a P * b_prev P (S3Part1.capOmega D_next θ (e₁ θ) (e₂ θ) w) *
        φ_prev (t - piProj (S3Part1.capOmega D_next θ (e₁ θ) (e₂ θ) w) (P - P_q q))
  let α : Space 3 → AtomIdx3D → ℤ → ℝ := fun θ q n =>
    (∫ w in D6, ∫ t : ℝ, (1 + |(n : ℝ) - t|) ^ (-(12 : ℝ)) * ‖h_q0 θ q w t‖) +
    (Z_prev / D_next) * ∑ P ∈ atomSlice Z_prev X_next Z_next v Pset q, (1 + |(n : ℝ) - piProj θ (P - P_q q)|) ^ (-(12 : ℝ))
  obtain ⟨hα_info, hmass_sum⟩ :=
    step3_mass_sum_bound_3d φ_prev hD_ge10 (by linarith) (by linarith) hZ_next_pos hS_nn Θ hΘ e₁ e₂ hframe
      v Pset a b_prev (fun P => (hb_cd P).continuous) hAtomSum P_q N_cut
  let I_all : Finset (AtomIdx3D × ℤ) := activeAtoms Z_prev X_next Z_next v Pset ×ˢ I_n
  let W_pt : Space 3 → AtomIdx3D × ℤ → Param 3 := fun θ p =>
    chartL D_next θ (P_q p.1) + (p.2 : ℝ) • ((0 : Space 3), (1 : ℝ))
  let ν : Space 3 → CubeIdx3D → ℝ := fun θ c =>
    ∑ p ∈ I_all.filter (fun p => S3Glue3Main.cubeIdxH0_m H₀ (W_pt θ p) = c), α θ p.1 p.2
  let ℬ : Space 3 → Finset CubeIdx3D := fun θ =>
    (I_all.image (fun p => S3Glue3Main.cubeIdxH0_m H₀ (W_pt θ p))).filter (fun c => lam * H₀ < ν θ c)
  -- Chebyshev bound on `(ℬ θ).card * H₀`!
  have hcheb : ∀ θ ∈ Θ, ((ℬ θ).card : ℝ) * H₀ ≤ (1 / lam) * ∑ q ∈ activeAtoms Z_prev X_next Z_next v Pset, ∑ n ∈ I_n, α θ q n := by
    intro θ hθ
    have hlam_pos : 0 < lam := by linarith
    have h1 : ((ℬ θ).card : ℝ) * (lam * H₀) ≤ ∑ c ∈ ℬ θ, ν θ c := by
      calc ((ℬ θ).card : ℝ) * (lam * H₀) = ∑ _c ∈ ℬ θ, (lam * H₀) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ c ∈ ℬ θ, ν θ c := Finset.sum_le_sum fun c hc => (Finset.mem_filter.mp hc).2.le
    have h2 : ∑ c ∈ ℬ θ, ν θ c ≤ ∑ p ∈ I_all, α θ p.1 p.2 := by
      dsimp only [ν]
      have hdisj : ∑ c ∈ I_all.image (fun p => S3Glue3Main.cubeIdxH0_m H₀ (W_pt θ p)),
          ∑ p ∈ I_all.filter (fun p => S3Glue3Main.cubeIdxH0_m H₀ (W_pt θ p) = c), α θ p.1 p.2 = ∑ p ∈ I_all, α θ p.1 p.2 :=
        Finset.sum_fiberwise_of_maps_to (fun p hp => Finset.mem_image_of_mem _ hp) _
      rw [← hdisj]
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun c _ _ => Finset.sum_nonneg fun p hp => ?_
      have hm := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
      exact (hα_info θ hθ p.1 hm.1 p.2 hm.2).1
    have h3 : ∑ p ∈ I_all, α θ p.1 p.2 = ∑ q ∈ activeAtoms Z_prev X_next Z_next v Pset, ∑ n ∈ I_n, α θ q n :=
      Finset.sum_product _ _ _
    rw [h3] at h2
    have h4 : ((ℬ θ).card : ℝ) * (lam * H₀) ≤ ∑ q ∈ activeAtoms Z_prev X_next Z_next v Pset, ∑ n ∈ I_n, α θ q n := h1.trans h2
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hlam_pos]
    linarith
  -- Construct `Γ θ` via `S3Kernel.exists_schwartzConvSet` on `E_θ = ⋃ c ∈ ℬ θ, dilatedCube 5 H₀ c`!
  let E_set : Space 3 → Set (Param 3) := fun θ => ⋃ c ∈ ℬ θ, S3Footprint.dilatedCube_f 5 H₀ c
  have hE_meas : ∀ θ, MeasurableSet (E_set θ) := fun θ =>
    Finset.measurableSet_biUnion _ fun c _ => S3Footprint.dilatedCube_f_measurable 5 H₀ c
  have hE_bdd : ∀ θ, Bornology.IsBounded (E_set θ) := fun θ => by
    have hbi : ∀ (S : Finset CubeIdx3D), Bornology.IsBounded (⋃ c ∈ S, S3Footprint.dilatedCube_f 5 H₀ c) := by
      intro S; induction S using Finset.induction_on with
      | empty => simpa using Bornology.isBounded_empty
      | insert c S _ ih =>
        rw [Finset.set_biUnion_insert]
        exact (S3Footprint.dilatedCube_f_isBounded 5 H₀ (by norm_num) (by linarith) c).union ih
    exact hbi (ℬ θ)
  have hΓ_ex : ∀ θ : Space 3, ∃ Γ_θ : SchwartzMap (Param 3) ℂ,
      (∀ W, Γ_θ W = ∫ U in E_set θ, β (W - U)) ∧
      (∀ W, (Γ_θ W).im = 0 ∧ 0 ≤ (Γ_θ W).re ∧ (Γ_θ W).re ≤ 1 ∧ ‖Γ_θ W‖ ≤ 1) ∧
      (∀ ξ : Space 3, ∀ τ : ℝ, fourier4 (fun W => Γ_θ W) ξ τ ≠ 0 → ‖ξ‖ ≤ δ ∧ |τ| ≤ δ) ∧
      (∀ (W : Param 3) (R : ℝ), 1 ≤ R → Disjoint (Metric.ball W R) (E_set θ) →
        ‖Γ_θ W‖ ≤ ∫ Z in {Z : Param 3 | R ≤ ‖Z‖}, (β Z).re) ∧
      (∀ (W : Param 3) (R : ℝ), 1 ≤ R → Metric.ball W R ⊆ E_set θ →
        ‖(1 : ℂ) - Γ_θ W‖ ≤ ∫ Z in {Z : Param 3 | R ≤ ‖Z‖}, (β Z).re) ∧
      (∀ (m : ℕ) (W : Param 3) (v : Fin m → Param 3),
        (iteratedFDeriv ℝ m (fun P => Γ_θ P) W) v = ∫ U in E_set θ, (iteratedFDeriv ℝ m (fun Q => β Q) (W - U)) v) :=
    fun θ => S3Kernel.exists_schwartzConvSet β hβ_re hβ_int hβ_supp (E_set θ) (hE_meas θ) (hE_bdd θ)
  choose Γ hΓ_eq hΓ_bd hΓ_supp hΓ_out_raw hΓ_in_raw hΓ_iter using hΓ_ex
  let M_new : Param 3 → Space 3 → ℂ := fun P u => ∑ θ ∈ Θ, (ψ θ u : ℂ) * Γ θ (chartL D_next θ P)
  have hM_layer : IsWavepacketLayer C_cap D_next δ M_new :=
    ⟨Θ, ψ, Γ, hΘ, hψ_cd, hψ_nn, hψ_supp, hψ_sum_le, hψ_one, hψ_deriv, fun θ _ W => (hΓ_bd θ W).2.2.2,
      fun θ _ ξ τ hne => hΓ_supp θ ξ τ hne, fun _ _ => rfl⟩
  -- Apply Glue 2 (`S3Glue12.lem_3_3_footprint_and_tail_3d`) for `Ω, w_fp`, measure sum, and off-footprint tail!
  have hΓ_out7 : ∀ θ ∈ Θ, ∀ W : Param 3, (∀ c ∈ ℬ θ, W ∉ S3Footprint.dilatedCube_f 7 H₀ c) →
      ‖Γ θ W‖ ≤ C_Γ_tail / H₀ ^ N_tail := by
    intro θ _ W hout
    have hdisj : Disjoint (Metric.ball W H₀) (E_set θ) :=
      Set.disjoint_iUnion₂_right.mpr fun c hc => S3Footprint.disjoint_ball_dilatedCube5_of_not_mem7 (by linarith) c (hout c hc)
    have h1 := hΓ_out_raw θ W H₀ (by linarith) hdisj
    have h2 : ∫ Z in {Z : Param 3 | H₀ ≤ ‖Z‖}, (β Z).re ≤ ∫ Z in {Z : Param 3 | H₀ ≤ ‖Z‖}, ‖iteratedFDeriv ℝ 0 (fun Q => β Q) Z‖ := by
      have hmS : MeasurableSet {Z : Param 3 | H₀ ≤ ‖Z‖} := (isClosed_le continuous_const continuous_norm).measurableSet
      refine setIntegral_mono_on (Complex.reCLM.integrable_comp (schwartz_param3_integrable β)).integrableOn
        (hβ_int_norm 0).integrableOn hmS fun Z _ => ?_
      rw [norm_iteratedFDeriv_zero]; exact Complex.re_le_norm _
    exact (h1.trans h2).trans ((hCβ_m 0 H₀ (by linarith)).trans (div_le_div_of_nonneg_right (hCβ_le 0 (by omega)) (by positivity)))
  obtain ⟨Ω, w_fp, hΩ_meas, hw_fp_nn, hΩ_le, hw_sum_raw, htail_raw⟩ :=
    S3Glue12.lem_3_3_footprint_and_tail_3d φ_next (by linarith : 0 < C_Γ_tail) hCφ_tail_pos hV hD_ge10 hZ_next_pos
      (by linarith : 1 ≤ H₀) hDHZ hH₀_4 Θ hΘ ψ (fun θ hθ => (hψ_cd θ hθ).continuous) hψ_nn hψ_supp hψ_sum_le
      ℬ Γ (fun θ _ W => (hΓ_bd θ W).2.2.2) hΓ_out7 hφ_tail
      (fun θ hθ c => by
        obtain ⟨he1, he2, hθ1, hθ2, h12, hfr⟩ := hframe θ hθ
        exact S3FinalFP.strip_measure_le hD_ge10 (by linarith) _
          (S3FinalFP.sphere_cap_measure_le S3Part1.lintegral_sphere_cap_eq hD_ge10 (hθ_norm θ hθ) he1 he2 hθ1 hθ2 h12 hfr))
      (fun θ hθ u hu huθ c P hP => S3Footprint.abs_piProj_sub_cubeCenter_le (by linarith) (by linarith) (hθ_norm θ hθ) hu huθ hP)
      (fun θ hθ c v' S_c => S3Footprint.card_cubes_hit_by_dilatedCube7 (by linarith) (by linarith) hZ_next_pos hDHZ (hθ_norm θ hθ) c v' S_c)
      v (activeCubes Z_next v Pset) a b_prev (fun P => (hb_cd P).continuous) hb_norm
  refine ⟨M_new, Ω, w_fp, hM_layer, hΩ_meas, hw_fp_nn, hΩ_le, ?_, ?_, ?_⟩
  -- Subgoal 1: `L^2` bound on `X_next`-cubes via `step3_sphere_l2_from_cap_3d` + `S3Glue3Main.lem_3_3_l2_single_cube_cap_3d`!
  · -- Uniform derivative bounds `‖D^m Γ θ W‖ ≤ M_Γ` and inside-`E_θ` tail `‖1 - Γ θ W‖, ‖D^m Γ θ W‖ ≤ C_Γ_tail / H₀^N_tail`
    have hΓ_deriv_bd : ∀ θ : Space 3, ∀ m ≤ 5, ∀ W : Param 3, ‖iteratedFDeriv ℝ m (fun P => Γ θ P) W‖ ≤ M_Γ := by
      intro θ m hm W
      have h1 : ‖iteratedFDeriv ℝ m (fun P => Γ θ P) W‖ ≤ ∫ Z : Param 3, ‖iteratedFDeriv ℝ m (fun Q => β Q) Z‖ := by
        refine ContinuousMultilinearMap.opNorm_le_bound (integral_nonneg fun _ => norm_nonneg _) fun v_vec => ?_
        rw [hΓ_iter θ m W v_vec]
        have hsub_int : Integrable (fun U : Param 3 => ‖iteratedFDeriv ℝ m (fun Q => β Q) (W - U)‖) volume :=
          ((S3KernelExt.param3_mp_sub_left W).integrable_comp_emb (Homeomorph.subLeft W).measurableEmbedding).mpr (hβ_int_norm m)
        have hv_int : Integrable (fun U : Param 3 => (iteratedFDeriv ℝ m (fun Q => β Q) (W - U)) v_vec) volume :=
          (hsub_int.mul_const _).mono'
            (((ContinuousMultilinearMap.apply ℝ (fun _ : Fin m => Param 3) ℂ v_vec).continuous.comp
              ((β.smooth'.continuous_iteratedFDeriv (m := m) (by simp)).comp (continuous_const.sub continuous_id)))).aestronglyMeasurable
            (Eventually.of_forall fun U => ContinuousMultilinearMap.le_opNorm _ v_vec)
        calc ‖∫ U in E_set θ, (iteratedFDeriv ℝ m (fun Q => β Q) (W - U)) v_vec‖ ≤
              ∫ U in E_set θ, ‖(iteratedFDeriv ℝ m (fun Q => β Q) (W - U)) v_vec‖ := norm_integral_le_integral_norm _
          _ ≤ ∫ U in E_set θ, ‖iteratedFDeriv ℝ m (fun Q => β Q) (W - U)‖ * ∏ i, ‖v_vec i‖ :=
              setIntegral_mono_on hv_int.integrableOn.norm (hsub_int.mul_const _).integrableOn (hE_meas θ) fun _ _ => ContinuousMultilinearMap.le_opNorm _ _
          _ = (∫ U in E_set θ, ‖iteratedFDeriv ℝ m (fun Q => β Q) (W - U)‖) * ∏ i, ‖v_vec i‖ := integral_mul_const _ _
          _ ≤ (∫ U : Param 3, ‖iteratedFDeriv ℝ m (fun Q => β Q) (W - U)‖) * ∏ i, ‖v_vec i‖ :=
              mul_le_mul_of_nonneg_right (setIntegral_le_integral hsub_int (Eventually.of_forall fun _ => norm_nonneg _))
                (Finset.prod_nonneg fun _ _ => norm_nonneg _)
          _ = (∫ Z : Param 3, ‖iteratedFDeriv ℝ m (fun Q => β Q) Z‖) * ∏ i, ‖v_vec i‖ := by
              have hmp := (S3KernelExt.param3_mp_sub_left W).integral_comp (Homeomorph.subLeft W).measurableEmbedding
                (fun Z : Param 3 => ‖iteratedFDeriv ℝ m (fun Q => β Q) Z‖)
              exact congrArg (· * ∏ i, ‖v_vec i‖) hmp
      exact h1.trans ((Finset.single_le_sum (f := fun r => ∫ Z : Param 3, ‖iteratedFDeriv ℝ r (fun Q => β Q) Z‖)
        (fun _ _ => integral_nonneg fun _ => norm_nonneg _) (Finset.mem_range.mpr (by omega))).trans (le_max_right _ _))
    have hΓ_in3 : ∀ θ ∈ Θ, ∀ c ∈ ℬ θ, ∀ W ∈ S3Footprint.dilatedCube_f 3 H₀ c,
        ‖(1 : ℂ) - Γ θ W‖ ≤ C_Γ_tail / H₀ ^ N_tail ∧
        ∀ m, 1 ≤ m → m ≤ 4 → ‖iteratedFDeriv ℝ m (fun P => Γ θ P) W‖ ≤ C_Γ_tail / H₀ ^ N_tail := by
      intro θ _ c hc W hW
      have hball : Metric.ball W H₀ ⊆ E_set θ :=
        (S3Footprint.ball_subset_dilatedCube5_of_mem3 (by linarith) c hW).trans (Set.subset_biUnion_of_mem hc)
      constructor
      · have h1 := hΓ_in_raw θ W H₀ (by linarith) hball
        have h2 : ∫ Z in {Z : Param 3 | H₀ ≤ ‖Z‖}, (β Z).re ≤ ∫ Z in {Z : Param 3 | H₀ ≤ ‖Z‖}, ‖iteratedFDeriv ℝ 0 (fun Q => β Q) Z‖ := by
          refine setIntegral_mono_on (Complex.reCLM.integrable_comp (schwartz_param3_integrable β)).integrableOn
            (hβ_int_norm 0).integrableOn (isClosed_le continuous_const continuous_norm).measurableSet fun Z _ => by
            rw [norm_iteratedFDeriv_zero]; exact Complex.re_le_norm _
        exact (h1.trans h2).trans ((hCβ_m 0 H₀ (by linarith)).trans (div_le_div_of_nonneg_right (hCβ_le 0 (by omega)) (by positivity)))
      · intro m hm1 hm4
        have h1 := S3KernelExt.schwartzConvSet_deriv_tail β (E_set θ) (hE_meas θ) (Γ θ) (hΓ_iter θ) m hm1 W H₀ hball
        exact h1.trans ((hCβ_m m H₀ (by linarith)).trans (div_le_div_of_nonneg_right (hCβ_le m hm4) (by positivity)))
    -- Bound each `X_next`-cube `idx_X` and cap `θ ∈ Θ` using `hg3`!
    have hcube_cap_bd : ∀ idx_X ∈ activeCubes X_next v Pset, ∀ θ ∈ Θ,
        ∫ p : (ℝ × ℝ) × ℝ,
          ‖(ψ θ (S3Part1.capOmega D_next θ (e₁ θ) (e₂ θ) p.1) : ℂ) *
            ∑ P ∈ Pset.filter (fun P => P ∈ paramCube X_next v idx_X),
              a P * b_prev P (S3Part1.capOmega D_next θ (e₁ θ) (e₂ θ) p.1) *
                ((1 : ℂ) - Γ θ (chartL D_next θ P)) *
                φ_L2 (p.2 - piProj (S3Part1.capOmega D_next θ (e₁ θ) (e₂ θ) p.1) P)‖ ^ 2
          ∂((volume.restrict D6).prod volume) ≤
        C_g3 * ((lam * H₀) * ∑ q ∈ (activeAtoms Z_prev X_next Z_next v Pset).filter (fun q => q.2.1 = idx_X), ∑ n ∈ I_n, α θ q n +
          (1 / V ^ (12 : ℕ)) * ((Pset.filter (fun P => P ∈ paramCube X_next v idx_X)).card : ℝ)) := by
      intro idx_X _ θ hθ
      obtain ⟨he1, he2, hθ1, hθ2, h12, hfr⟩ := hframe θ hθ
      let S_X := Pset.filter (fun P => P ∈ paramCube X_next v idx_X)
      let A_X := (activeAtoms Z_prev X_next Z_next v Pset).filter (fun q => q.2.1 = idx_X)
      let S_q : AtomIdx3D → Finset (Param 3) := atomSlice Z_prev X_next Z_next v Pset
      have hSX_card : (S_X.card : ℝ) ≤ 256 * X_next ^ 4 :=
        S3TailL2.card_separated_in_paramCube_le hX_ge1 v idx_X (isParamSeparated_mono hsep (Finset.filter_subset _ _))
          (fun P hP => (Finset.mem_filter.mp hP).2)
      have hSq_sub : ∀ q ∈ A_X, S_q q ⊆ S_X := fun q hq P hP => by
        have hq2 : q.2.1 = idx_X := (Finset.mem_filter.mp hq).2
        simp only [S_q, atomSlice, S_X, Finset.mem_filter] at hP ⊢
        exact ⟨hP.1, hq2 ▸ hP.2.2.1⟩
      have hpart : ∀ f : Param 3 → ℂ, ∑ P ∈ S_X, f P = ∑ q ∈ A_X, ∑ P ∈ S_q q, f P := by
        intro f
        have hmaps : (S_X : Set (Param 3)).MapsTo (paramAtomIdx Z_prev X_next Z_next v) A_X := by
          intro P hP; simp only [Finset.mem_coe, S_X, Finset.mem_filter] at hP
          simp only [Finset.mem_coe, A_X, Finset.mem_filter, activeAtoms]
          exact ⟨Finset.mem_image_of_mem _ hP.1, ((mem_paramCube_iff_eq_paramCubeIdx (by linarith) v P idx_X).mp hP.2).symm⟩
        rw [← Finset.sum_fiberwise_of_maps_to hmaps]
        refine Finset.sum_congr rfl fun q hq => Finset.sum_congr ?_ fun _ _ => rfl
        have hq2 : q.2.1 = idx_X := (Finset.mem_filter.mp hq).2
        dsimp only [S_q]
        rw [atomSlice_eq_filter_idx (by linarith) (by linarith) hZ_next_pos]
        ext P; simp only [S_X, Finset.mem_filter]
        exact ⟨fun ⟨⟨hP, _⟩, heq⟩ => ⟨hP, heq⟩, fun ⟨hP, heq⟩ => ⟨⟨hP, by rw [mem_paramCube_iff_eq_paramCubeIdx (by linarith), ← hq2, ← heq]; rfl⟩, heq⟩⟩
      have hSq_sum : ∑ q ∈ A_X, (S_q q).card ≤ S_X.card := by
        have h1 := hpart (fun _ => (1 : ℂ))
        simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h1
        have h2 : (S_X.card : ℝ) = ∑ q ∈ A_X, ((S_q q).card : ℝ) := by
          have := congrArg Complex.re h1; simpa using this
        exact_mod_cast h2.symm.le
      have hAX_card : A_X.card ≤ S_X.card := by
        calc A_X.card = ∑ _q ∈ A_X, 1 := by simp
          _ ≤ ∑ q ∈ A_X, (S_q q).card := Finset.sum_le_sum fun q hq =>
              Finset.card_pos.mpr ⟨P_q q, hPq_mem q (Finset.mem_filter.mp hq).1⟩
          _ ≤ S_X.card := hSq_sum
      have hPQ_bd : ∀ q ∈ A_X, ∀ P ∈ S_q q, ‖(P - P_q q).1‖ ≤ 2 * Z_prev ∧ |P.2 - (P_q q).2| ≤ Z_prev := by
        intro q hq P hP
        have hP_c : P ∈ paramCube Z_prev v q.1 := (Finset.mem_filter.mp hP).2.1
        have hPq_c : P_q q ∈ paramCube Z_prev v q.1 := (Finset.mem_filter.mp (hPq_mem q (Finset.mem_filter.mp hq).1)).2.1
        have hcoord : ∀ j : Fin 3, |P.1 j - (P_q q).1 j| ≤ Z_prev := fun j => by
          rw [abs_le]; constructor <;> linarith [(hP_c.1 j).1, (hP_c.1 j).2, (hPq_c.1 j).1, (hPq_c.1 j).2]
        constructor
        · have hsq : ‖(P - P_q q).1‖ ^ 2 ≤ (2 * Z_prev) ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq]
            have h1 : ∀ j : Fin 3, ‖(P - P_q q).1 j‖ ^ 2 ≤ Z_prev ^ 2 := fun j => by
              rw [Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hcoord j) 2
            calc ∑ j : Fin 3, ‖(P - P_q q).1 j‖ ^ 2 ≤ ∑ _j : Fin 3, Z_prev ^ 2 := Finset.sum_le_sum fun j _ => h1 j
              _ = 3 * Z_prev ^ 2 := by simp
              _ ≤ (2 * Z_prev) ^ 2 := by nlinarith only [sq_nonneg Z_prev]
          nlinarith only [hsq, norm_nonneg (P - P_q q).1, hZ1]
        · rw [abs_le]; constructor <;> linarith [hP_c.2.1, hP_c.2.2, hPq_c.2.1, hPq_c.2.2]
      have hPq_X : ∀ q₁ ∈ A_X, ∀ q₂ ∈ A_X, |inner ℝ (chartL D_next θ (P_q q₁ - P_q q₂)).1 θ| ≤ 2 := by
        intro q₁ hq₁ q₂ hq₂
        have h1_c : P_q q₁ ∈ paramCube X_next v idx_X := (Finset.mem_filter.mp (hSq_sub q₁ hq₁ (hPq_mem q₁ (Finset.mem_filter.mp hq₁).1))).2
        have h2_c : P_q q₂ ∈ paramCube X_next v idx_X := (Finset.mem_filter.mp (hSq_sub q₂ hq₂ (hPq_mem q₂ (Finset.mem_filter.mp hq₂).1))).2
        have hdiff_n : ‖(P_q q₁ - P_q q₂).1‖ ≤ 2 * X_next := by
          have hsq : ‖(P_q q₁ - P_q q₂).1‖ ^ 2 ≤ (2 * X_next) ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq]
            have hc : ∀ j : Fin 3, |(P_q q₁).1 j - (P_q q₂).1 j| ≤ X_next := fun j => by
              rw [abs_le]; constructor <;> linarith [(h1_c.1 j).1, (h1_c.1 j).2, (h2_c.1 j).1, (h2_c.1 j).2]
            calc ∑ j : Fin 3, ‖(P_q q₁ - P_q q₂).1 j‖ ^ 2 ≤ ∑ _j : Fin 3, X_next ^ 2 :=
                  Finset.sum_le_sum fun j _ => by rw [Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hc j) 2
              _ = 3 * X_next ^ 2 := by simp
              _ ≤ (2 * X_next) ^ 2 := by nlinarith only [sq_nonneg X_next]
          nlinarith only [hsq, norm_nonneg (P_q q₁ - P_q q₂).1, hX_ge1]
        have hin_eq : inner ℝ (chartL D_next θ (P_q q₁ - P_q q₂)).1 θ = (1 / D_next ^ 2) * inner ℝ (P_q q₁ - P_q q₂).1 θ := by
          unfold chartL orthProj
          rw [inner_add_left, inner_smul_left, inner_smul_left, inner_sub_left, inner_smul_left,
            RCLike.conj_to_real, RCLike.conj_to_real, RCLike.conj_to_real, real_inner_self_eq_norm_sq, hθ_norm θ hθ, one_pow, mul_one,
            sub_self, mul_zero, zero_add, mul_one]
        rw [hin_eq, abs_mul, abs_of_nonneg (by positivity)]
        have hin_le : |inner ℝ (P_q q₁ - P_q q₂).1 θ| ≤ 2 * X_next :=
          (abs_real_inner_le_norm (P_q q₁ - P_q q₂).1 θ).trans (by rw [hθ_norm θ hθ, mul_one]; exact hdiff_n)
        calc (1 / D_next ^ 2) * |inner ℝ (P_q q₁ - P_q q₂).1 θ| ≤ (1 / D_next ^ 2) * (2 * X_next) :=
              mul_le_mul_of_nonneg_left hin_le (by positivity)
          _ = 2 := by dsimp only [X_next]; field_simp [show D_next ≠ 0 by linarith]
      -- Verify Step 1 packet bounds `hpack` via `S3Glue3.glue3_nonheavy_packet_bounds`!
      have hψ_bd_θ := hψ_cap_bd hD_ge10 (hθ_norm θ hθ) he1 he2 hθ1 hθ2 h12 (hψ_cd θ hθ)
        (fun u => ⟨hψ_nn θ hθ u, (Finset.single_le_sum (f := fun θ' => ψ θ' u) (fun θ' hθ' => hψ_nn θ' hθ' u) hθ).trans (hψ_sum_le u)⟩)
        (hψ_supp θ hθ)
        (fun m _ u => (Finset.single_le_sum (f := fun θ' => ‖iteratedFDeriv ℝ m (ψ θ') u‖) (fun _ _ => norm_nonneg _) hθ).trans (hψ_deriv m u))
      have hψ_bd_swap := hψ_cap_bd hD_ge10 (hθ_norm θ hθ) he2 he1 hθ2 hθ1 (by rw [real_inner_comm]; exact h12) (hψ_cd θ hθ)
        (fun u => ⟨hψ_nn θ hθ u, (Finset.single_le_sum (f := fun θ' => ψ θ' u) (fun θ' hθ' => hψ_nn θ' hθ' u) hθ).trans (hψ_sum_le u)⟩)
        (hψ_supp θ hθ)
        (fun m _ u => (Finset.single_le_sum (f := fun θ' => ‖iteratedFDeriv ℝ m (ψ θ') u‖) (fun _ _ => norm_nonneg _) hθ).trans (hψ_deriv m u))
      have hfr_swap : ∀ y : Space 3, y = inner ℝ y θ • θ + inner ℝ y (e₂ θ) • e₂ θ + inner ℝ y (e₁ θ) • e₁ θ := fun y =>
        (hfr y).trans (by abel)
      have hZD_le1 : Z_prev / D_next ≤ 1 := by
        rw [div_le_one (by linarith)]; dsimp only [D_next]
        calc Z_prev ≤ V * Z_prev := by nlinarith only [hV, hZ1]
          _ = (V * Z_prev) ^ 1 := (pow_one _).symm
          _ ≤ (V * Z_prev) ^ B := pow_le_pow_right₀ (by nlinarith only [hV, hZ1]) (by omega)
      have hZ_le_D : Z_prev ≤ D_next := (div_le_one (by linarith)).mp hZD_le1
      -- Apply `hg3`!
      refine hg3 hB hV hZ1 hD_prev hDZ (by linarith : 0 < lam) hH₀_100 hH₀_12 (hθ_norm θ hθ) he1 he2 hθ1 hθ2 h12 hfr
        (fun {v} hv P => S3Part1.piProj_capOmega_eq_chartL hD_ge10 (hθ_norm θ hθ) he1 he2 hθ1 hθ2 h12 hfr hv P)
        (ψ θ) (Γ θ) (ℬ θ) (hψ_cd θ hθ)
        (fun u => ⟨hψ_nn θ hθ u, (Finset.single_le_sum (f := fun θ' => ψ θ' u) (fun θ' hθ' => hψ_nn θ' hθ' u) hθ).trans (hψ_sum_le u)⟩)
        (fun W => (hΓ_bd θ W).2.2.2) (hΓ_deriv_bd θ) (hΓ_supp θ) (hΓ_in3 θ hθ)
        A_X S_q P_q S_X hSX_card hAX_card hSq_sub hSq_sum hpart hPQ_bd hPq_X
        a b_prev (fun P hP => ha P (Finset.mem_filter.mp hP).1) (fun P => (hb_cd P).continuous) hb_norm
        (α θ) (fun q hq n hn => (hα_info θ hθ q (Finset.mem_filter.mp hq).1 n hn).1)
        (fun c hc => by
          have hsub : (A_X ×ˢ I_n).filter (fun p => S3Glue3Main.cubeIdxH0_m H₀ (W_pt θ p) = c) ⊆
              I_all.filter (fun p => S3Glue3Main.cubeIdxH0_m H₀ (W_pt θ p) = c) :=
            Finset.filter_subset_filter _ (Finset.product_subset_product_left (Finset.filter_subset _ _))
          have hle_nu : ∑ p ∈ (A_X ×ˢ I_n).filter (fun p => S3Glue3Main.cubeIdxH0_m H₀ (W_pt θ p) = c), α θ p.1 p.2 ≤ ν θ c :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ =>
              (hα_info θ hθ p.1 (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1 p.2 (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2).1
          by_cases hmem : c ∈ I_all.image (fun p => S3Glue3Main.cubeIdxH0_m H₀ (W_pt θ p))
          · have hle : ν θ c ≤ lam * H₀ := by
              by_contra hgt; push Not at hgt; exact hc (Finset.mem_filter.mpr ⟨hmem, hgt⟩)
            exact hle_nu.trans hle
          · have hemp : I_all.filter (fun p => S3Glue3Main.cubeIdxH0_m H₀ (W_pt θ p) = c) = ∅ := by
              rw [Finset.filter_eq_empty_iff]; intro p hp heq; exact hmem (heq ▸ Finset.mem_image_of_mem _ hp)
            have h0 : ν θ c = 0 := by dsimp only [ν]; rw [hemp, Finset.sum_empty]
            exact hle_nu.trans (by rw [h0]; positivity))
        (fun ms hms q hq n hn => by
          have hq_act : q ∈ activeAtoms Z_prev X_next Z_next v Pset := (Finset.mem_filter.mp hq).1
          have hm5 : ms.1 < 5 := Finset.mem_range.mp (Finset.mem_sigma.mp hms).1
          have hv_cd : ContDiff ℝ (∞ : WithTop ℕ∞) (S3Glue3Main.vCoef_m D_next θ (e₁ θ) (e₂ θ) (Γ θ) (P_q q) ms) := by
            unfold S3Glue3Main.vCoef_m S3Glue3Main.Wq_m; split_ifs
            · exact contDiff_const.sub ((Γ θ).smooth'.comp (contDiff_const.add (contDiff_id.smul contDiff_const)))
            · exact contDiff_const.mul ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin ms.1 => Param 3) ℂ _).contDiff.comp
                (((Γ θ).smooth'.iteratedFDeriv_right (i := ms.1) (by simp)).comp (contDiff_const.add (contDiff_id.smul contDiff_const))))
          have hpt_v1 : ∀ P ∈ S_q q, ∀ (c s : ℝ), s ^ 2 + c ^ 2 < 6 → ∀ (x : ℝ) (m : ℕ), m < 5 → ∀ (σ : Fin m → Fin 4),
              ContDiffAt ℝ (∞ : WithTop ℕ∞) (fun t => b_prev P (S3Glue3.capOmega_g3 D_next θ (e₁ θ) (e₂ θ) (t, c)) *
                ((∏ r : Fin m, S3Glue3.deltaCoord_g3 D_next θ (e₁ θ) (e₂ θ) P (P_q q) (t, c) (σ r) : ℝ) : ℂ) *
                φ_prev (x - piProj (S3Glue3.capOmega_g3 D_next θ (e₁ θ) (e₂ θ) (t, c)) (P - P_q q))) s ∧
              ∀ k ≤ 6, 1 ≤ k ∨ 1 ≤ m →
                ‖iteratedDeriv k (fun t => b_prev P (S3Glue3.capOmega_g3 D_next θ (e₁ θ) (e₂ θ) (t, c)) *
                  ((∏ r : Fin m, S3Glue3.deltaCoord_g3 D_next θ (e₁ θ) (e₂ θ) P (P_q q) (t, c) (σ r) : ℝ) : ℂ) *
                  φ_prev (x - piProj (S3Glue3.capOmega_g3 D_next θ (e₁ θ) (e₂ θ) (t, c)) (P - P_q q))) s‖ ≤
                C_pt * (Z_prev / D_next) * (1 + |x - piProj θ (P - P_q q)|) ^ (-(12 : ℝ)) :=
            fun P hP => hpt_bd hD_prev hDZ hD_ge10 hZ_le_D (hθ_norm θ hθ) he1 he2 hθ1 hθ2 h12 hfr
              (hb_cd P) (hb_norm P) (fun m hm u => hb_deriv m hm P u) (hPQ_bd q hq P hP).1
          have hpt_v2 : ∀ P ∈ S_q q, ∀ (c s : ℝ), c ^ 2 + s ^ 2 < 6 → ∀ (x : ℝ) (m : ℕ), m < 5 → ∀ (σ : Fin m → Fin 4),
              ContDiffAt ℝ (∞ : WithTop ℕ∞) (fun t => b_prev P (S3Glue3.capOmega_g3 D_next θ (e₁ θ) (e₂ θ) (c, t)) *
                ((∏ r : Fin m, S3Glue3.deltaCoord_g3 D_next θ (e₁ θ) (e₂ θ) P (P_q q) (c, t) (σ r) : ℝ) : ℂ) *
                φ_prev (x - piProj (S3Glue3.capOmega_g3 D_next θ (e₁ θ) (e₂ θ) (c, t)) (P - P_q q))) s ∧
              ∀ k ≤ 6, 1 ≤ k ∨ 1 ≤ m →
                ‖iteratedDeriv k (fun t => b_prev P (S3Glue3.capOmega_g3 D_next θ (e₁ θ) (e₂ θ) (c, t)) *
                  ((∏ r : Fin m, S3Glue3.deltaCoord_g3 D_next θ (e₁ θ) (e₂ θ) P (P_q q) (c, t) (σ r) : ℝ) : ℂ) *
                  φ_prev (x - piProj (S3Glue3.capOmega_g3 D_next θ (e₁ θ) (e₂ θ) (c, t)) (P - P_q q))) s‖ ≤
                C_pt * (Z_prev / D_next) * (1 + |x - piProj θ (P - P_q q)|) ^ (-(12 : ℝ)) := by
            intro P hP c s hcs x m hm σ
            have hsw := hpt_bd hD_prev hDZ hD_ge10 hZ_le_D (hθ_norm θ hθ) he2 he1 hθ2 hθ1 (by rw [real_inner_comm]; exact h12) hfr_swap
              (hb_cd P) (hb_norm P) (fun j hj u => hb_deriv j hj P u) (hPQ_bd q hq P hP).1 c s (by linarith) x m hm (S3Glue3.swap12_g3 ∘ σ)
            have hfun_eq : (fun t => b_prev P (S3Glue3.capOmega_g3 D_next θ (e₂ θ) (e₁ θ) (t, c)) *
                ((∏ r : Fin m, S3Glue3.deltaCoord_g3 D_next θ (e₂ θ) (e₁ θ) P (P_q q) (t, c) ((S3Glue3.swap12_g3 ∘ σ) r) : ℝ) : ℂ) *
                φ_prev (x - piProj (S3Glue3.capOmega_g3 D_next θ (e₂ θ) (e₁ θ) (t, c)) (P - P_q q))) =
                fun t => b_prev P (S3Glue3.capOmega_g3 D_next θ (e₁ θ) (e₂ θ) (c, t)) *
                ((∏ r : Fin m, S3Glue3.deltaCoord_g3 D_next θ (e₁ θ) (e₂ θ) P (P_q q) (c, t) (σ r) : ℝ) : ℂ) *
                φ_prev (x - piProj (S3Glue3.capOmega_g3 D_next θ (e₁ θ) (e₂ θ) (c, t)) (P - P_q q)) := by
              funext t
              have hcap_sw : S3Glue3.capOmega_g3 D_next θ (e₂ θ) (e₁ θ) (t, c) = S3Glue3.capOmega_g3 D_next θ (e₁ θ) (e₂ θ) (c, t) := by
                unfold S3Glue3.capOmega_g3; rw [add_comm (t ^ 2) (c ^ 2)]; abel
              have hdel_sw : ∀ r : Fin m, S3Glue3.deltaCoord_g3 D_next θ (e₂ θ) (e₁ θ) P (P_q q) (t, c) ((S3Glue3.swap12_g3 ∘ σ) r) =
                  S3Glue3.deltaCoord_g3 D_next θ (e₁ θ) (e₂ θ) P (P_q q) (c, t) (σ r) := fun r => by
                simp only [Function.comp_apply]; generalize σ r = i
                fin_cases i <;> simp [S3Glue3.swap12_g3, S3Glue3.deltaCoord_g3, S3Glue3.kappaD_g3]
                · rw [add_comm (t ^ 2) (c ^ 2)]; ring
              simp_rw [hcap_sw, hdel_sw]
            have hsw' : ContDiffAt ℝ (∞ : WithTop ℕ∞) (fun t => b_prev P (S3Glue3.capOmega_g3 D_next θ (e₂ θ) (e₁ θ) (t, c)) *
                ((∏ r : Fin m, S3Glue3.deltaCoord_g3 D_next θ (e₂ θ) (e₁ θ) P (P_q q) (t, c) ((S3Glue3.swap12_g3 ∘ σ) r) : ℝ) : ℂ) *
                φ_prev (x - piProj (S3Glue3.capOmega_g3 D_next θ (e₂ θ) (e₁ θ) (t, c)) (P - P_q q))) s ∧
              ∀ k ≤ 6, 1 ≤ k ∨ 1 ≤ m →
                ‖iteratedDeriv k (fun t => b_prev P (S3Glue3.capOmega_g3 D_next θ (e₂ θ) (e₁ θ) (t, c)) *
                  ((∏ r : Fin m, S3Glue3.deltaCoord_g3 D_next θ (e₂ θ) (e₁ θ) P (P_q q) (t, c) ((S3Glue3.swap12_g3 ∘ σ) r) : ℝ) : ℂ) *
                  φ_prev (x - piProj (S3Glue3.capOmega_g3 D_next θ (e₂ θ) (e₁ θ) (t, c)) (P - P_q q))) s‖ ≤
                C_pt * (Z_prev / D_next) * (1 + |x - piProj θ (P - P_q q)|) ^ (-(12 : ℝ)) := hsw
            rwa [hfun_eq] at hsw'
          have hψ_v2 : ∀ c s : ℝ, c ^ 2 + s ^ 2 < 6 →
              ContDiffAt ℝ (∞ : WithTop ℕ∞) (fun t => (ψ θ (S3Glue3.capOmega_g3 D_next θ (e₁ θ) (e₂ θ) (c, t)) : ℂ)) s ∧
              ∀ k ≤ 6, ‖iteratedDeriv k (fun t => (ψ θ (S3Glue3.capOmega_g3 D_next θ (e₁ θ) (e₂ θ) (c, t)) : ℂ)) s‖ ≤ C_ψ := by
            intro c s hcs
            have hsw := hψ_bd_swap.2 c s (by linarith)
            have heq : (fun t => (ψ θ (S3Glue3.capOmega_g3 D_next θ (e₂ θ) (e₁ θ) (t, c)) : ℂ)) =
                fun t => (ψ θ (S3Glue3.capOmega_g3 D_next θ (e₁ θ) (e₂ θ) (c, t)) : ℂ) := funext fun t => by
              congr 2; unfold S3Glue3.capOmega_g3; rw [add_comm (t ^ 2) (c ^ 2)]; abel
            have hsw' : ContDiffAt ℝ (∞ : WithTop ℕ∞) (fun t => (ψ θ (S3Glue3.capOmega_g3 D_next θ (e₂ θ) (e₁ θ) (t, c)) : ℂ)) s ∧
              ∀ k ≤ 6, ‖iteratedDeriv k (fun t => (ψ θ (S3Glue3.capOmega_g3 D_next θ (e₂ θ) (e₁ θ) (t, c)) : ℂ)) s‖ ≤ C_ψ := hsw
            rwa [heq] at hsw'
          have hα_c0 : ∀ v' : ℝ × ℝ, v'.1 ^ 2 + v'.2 ^ 2 ≤ 21 / 5 → ∀ y ∈ Set.Icc (-2 : ℝ) 2,
              ‖∑ P ∈ S_q q, a P * b_prev P (S3Glue3.capOmega_g3 D_next θ (e₁ θ) (e₂ θ) v') *
                φ_prev (((n : ℝ) + y) - piProj (S3Glue3.capOmega_g3 D_next θ (e₁ θ) (e₂ θ) v') (P - P_q q))‖ ≤ C_c0 * α θ q n := by
            intro v' hv' y hy
            refine hc0_bd hZ1 hD_ge10 (hθ_norm θ hθ) (S_q q) (P_q q) a b_prev
              (fun P hP => ha P (Finset.mem_filter.mp (hSq_sub q hq hP)).1) (fun P _ => (hb_cd P).continuous)
              (fun w hw t => by
                have hsum_d : ∀ (S : Finset (Param 3)) (F : Param 3 → ℝ → ℂ) (s : ℝ),
                    (∀ P ∈ S, DifferentiableAt ℝ (F P) s) →
                    DifferentiableAt ℝ (fun r => ∑ P ∈ S, F P r) s ∧ deriv (fun r => ∑ P ∈ S, F P r) s = ∑ P ∈ S, deriv (F P) s := by
                  intro S F s hF; induction S using Finset.induction_on with
                  | empty => simp [differentiableAt_const, deriv_const]
                  | insert P S hP ih =>
                    simp_rw [Finset.sum_insert hP]
                    obtain ⟨hdS, heqS⟩ := ih fun Q hQ => hF Q (Finset.mem_insert_of_mem hQ)
                    have hdP := hF P (Finset.mem_insert_self _ _)
                    exact ⟨hdP.add hdS, by rw [deriv_fun_add hdP hdS, heqS]⟩
                have hd1 : ∀ P ∈ S_q q, DifferentiableAt ℝ (fun s => a P * b_prev P (S3Glue3.capOmega_g3 D_next θ (e₁ θ) (e₂ θ) (s, w.2)) *
                    φ_prev (t - piProj (S3Glue3.capOmega_g3 D_next θ (e₁ θ) (e₂ θ) (s, w.2)) (P - P_q q))) w.1 ∧
                    ‖deriv (fun s => a P * b_prev P (S3Glue3.capOmega_g3 D_next θ (e₁ θ) (e₂ θ) (s, w.2)) *
                      φ_prev (t - piProj (S3Glue3.capOmega_g3 D_next θ (e₁ θ) (e₂ θ) (s, w.2)) (P - P_q q))) w.1‖ ≤
                    C_pt * (Z_prev / D_next) * (1 + |t - piProj θ (P - P_q q)|) ^ (-(12 : ℝ)) := by
                  intro P hP
                  have hp := hpt_v1 P hP w.2 w.1 hw t 0 (by omega) Fin.elim0
                  have hrew : (fun s => a P * b_prev P (S3Glue3.capOmega_g3 D_next θ (e₁ θ) (e₂ θ) (s, w.2)) *
                      φ_prev (t - piProj (S3Glue3.capOmega_g3 D_next θ (e₁ θ) (e₂ θ) (s, w.2)) (P - P_q q))) =
                      fun s => a P * (b_prev P (S3Glue3.capOmega_g3 D_next θ (e₁ θ) (e₂ θ) (s, w.2)) *
                        ((∏ r : Fin 0, S3Glue3.deltaCoord_g3 D_next θ (e₁ θ) (e₂ θ) P (P_q q) (s, w.2) (Fin.elim0 r) : ℝ) : ℂ) *
                        φ_prev (t - piProj (S3Glue3.capOmega_g3 D_next θ (e₁ θ) (e₂ θ) (s, w.2)) (P - P_q q))) := funext fun s => by simp [mul_assoc]
                  rw [hrew]
                  refine ⟨(contDiffAt_const.mul hp.1).differentiableAt (by simp), ?_⟩
                  rw [deriv_const_mul _ (hp.1.differentiableAt (by simp)), norm_mul, ← iteratedDeriv_one]
                  calc ‖a P‖ * ‖iteratedDeriv 1 _ w.1‖ ≤ 1 * (C_pt * (Z_prev / D_next) * (1 + |t - piProj θ (P - P_q q)|) ^ (-(12 : ℝ))) :=
                        mul_le_mul (ha P (Finset.mem_filter.mp (hSq_sub q hq hP)).1) (hp.2 1 (by omega) (Or.inl le_rfl)) (norm_nonneg _) zero_le_one
                    _ = _ := one_mul _
                have hd2 : ∀ P ∈ S_q q, DifferentiableAt ℝ (fun s => a P * b_prev P (S3Glue3.capOmega_g3 D_next θ (e₁ θ) (e₂ θ) (w.1, s)) *
                    φ_prev (t - piProj (S3Glue3.capOmega_g3 D_next θ (e₁ θ) (e₂ θ) (w.1, s)) (P - P_q q))) w.2 ∧
                    ‖deriv (fun s => a P * b_prev P (S3Glue3.capOmega_g3 D_next θ (e₁ θ) (e₂ θ) (w.1, s)) *
                      φ_prev (t - piProj (S3Glue3.capOmega_g3 D_next θ (e₁ θ) (e₂ θ) (w.1, s)) (P - P_q q))) w.2‖ ≤
                    C_pt * (Z_prev / D_next) * (1 + |t - piProj θ (P - P_q q)|) ^ (-(12 : ℝ)) := by
                  intro P hP
                  have hp := hpt_v2 P hP w.1 w.2 hw t 0 (by omega) Fin.elim0
                  have hrew : (fun s => a P * b_prev P (S3Glue3.capOmega_g3 D_next θ (e₁ θ) (e₂ θ) (w.1, s)) *
                      φ_prev (t - piProj (S3Glue3.capOmega_g3 D_next θ (e₁ θ) (e₂ θ) (w.1, s)) (P - P_q q))) =
                      fun s => a P * (b_prev P (S3Glue3.capOmega_g3 D_next θ (e₁ θ) (e₂ θ) (w.1, s)) *
                        ((∏ r : Fin 0, S3Glue3.deltaCoord_g3 D_next θ (e₁ θ) (e₂ θ) P (P_q q) (w.1, s) (Fin.elim0 r) : ℝ) : ℂ) *
                        φ_prev (t - piProj (S3Glue3.capOmega_g3 D_next θ (e₁ θ) (e₂ θ) (w.1, s)) (P - P_q q))) := funext fun s => by simp [mul_assoc]
                  rw [hrew]
                  refine ⟨(contDiffAt_const.mul hp.1).differentiableAt (by simp), ?_⟩
                  rw [deriv_const_mul _ (hp.1.differentiableAt (by simp)), norm_mul, ← iteratedDeriv_one]
                  calc ‖a P‖ * ‖iteratedDeriv 1 _ w.2‖ ≤ 1 * (C_pt * (Z_prev / D_next) * (1 + |t - piProj θ (P - P_q q)|) ^ (-(12 : ℝ))) :=
                        mul_le_mul (ha P (Finset.mem_filter.mp (hSq_sub q hq hP)).1) (hp.2 1 (by omega) (Or.inl le_rfl)) (norm_nonneg _) zero_le_one
                    _ = _ := one_mul _
                obtain ⟨h1d, h1e⟩ := hsum_d (S_q q) _ w.1 (fun P hP => (hd1 P hP).1)
                obtain ⟨h2d, h2e⟩ := hsum_d (S_q q) _ w.2 (fun P hP => (hd2 P hP).1)
                exact ⟨h1d, by
                  change ‖deriv (fun r => ∑ P ∈ S_q q, a P * b_prev P (S3Glue3.capOmega_g3 D_next θ (e₁ θ) (e₂ θ) (r, w.2)) *
                    φ_prev (t - piProj (S3Glue3.capOmega_g3 D_next θ (e₁ θ) (e₂ θ) (r, w.2)) (P - P_q q))) w.1‖ ≤ _
                  rw [h1e]; exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun P hP => (hd1 P hP).2).trans (by rw [← Finset.mul_sum])),
                  h2d, by
                  change ‖deriv (fun r => ∑ P ∈ S_q q, a P * b_prev P (S3Glue3.capOmega_g3 D_next θ (e₁ θ) (e₂ θ) (w.1, r)) *
                    φ_prev (t - piProj (S3Glue3.capOmega_g3 D_next θ (e₁ θ) (e₂ θ) (w.1, r)) (P - P_q q))) w.2‖ ≤ _
                  rw [h2e]; exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun P hP => (hd2 P hP).2).trans (by rw [← Finset.mul_sum]))⟩)
              n v' y hv' hy (hα_info θ hθ q hq_act n hn).2
          have hα_tail : (Z_prev / D_next) * ∑ P ∈ S_q q, (1 + |(n : ℝ) - piProj θ (P - P_q q)|) ^ (-(12 : ℝ)) ≤ α θ q n := by
            dsimp only [α]
            have h1_nn : 0 ≤ ∫ w in D6, ∫ t : ℝ, (1 + |(n : ℝ) - t|) ^ (-(12 : ℝ)) * ‖h_q0 θ q w t‖ :=
              setIntegral_nonneg S3Glue3Main.D6_meas_m fun _ _ => integral_nonneg fun t =>
                mul_nonneg (Real.rpow_nonneg (by linarith [abs_nonneg ((n : ℝ) - t)]) _) (norm_nonneg _)
            linarith
          exact S3Glue3.glue3_nonheavy_packet_bounds hD_prev hDZ hD_ge10 hZ_le_D (hθ_norm θ hθ) he1 he2 hθ1 hθ2 h12 hfr
            φ_prev C_deriv (ψ θ) hC_ψ (hψ_cd θ hθ) hψ_bd_θ.1 hψ_bd_θ.2 hψ_v2
            S3Asm1.norm_iteratedDeriv_mul_le6 S3Asm4.continuousOn_iteratedDeriv_fst hC_pt hC_c0
            (S_q q) (P_q q) a b_prev (fun P hP => ha P (Finset.mem_filter.mp (hSq_sub q hq hP)).1) (fun P _ => hb_cd P)
            hpt_v1 hpt_v2 ζ hζ_cd hζ_bd hζ_supp (S3Glue3Main.vCoef_m D_next θ (e₁ θ) (e₂ θ) (Γ θ) (P_q q) ms)
            (by linarith) hv_cd (S3Glue3Main.norm_vCoef_le_m D_next (hθ_norm θ hθ) he1 he2 hM_Γ (fun W => (hΓ_bd θ W).2.2.2) (hΓ_deriv_bd θ) (P_q q) hms)
            n ms.1 hm5 ms.2 (hα_info θ hθ q hq_act n hn).1 hα_tail hα_c0)
    -- Sum `step3_sphere_l2_from_cap_3d` + `hcube_cap_bd` over `idx_X ∈ activeCubes X_next v Pset`!
    have hcube_l2 : ∀ idx_X ∈ activeCubes X_next v Pset,
        (eLpNorm (flattenedWaveSum (Pset.filter (fun P => P ∈ paramCube X_next v idx_X))
          a (fun t => φ_L2 t) (fun P u => b_prev P u - b_prev P u * M_new P u)) 2 (sphereProdMeas 3)) ^ (2 : ℕ) ≤
        ENNReal.ofReal (432 * C_g3 * ((lam * H₀) * ((1 / D_next ^ 2) * ∑ θ ∈ Θ,
            ∑ q ∈ (activeAtoms Z_prev X_next Z_next v Pset).filter (fun q => q.2.1 = idx_X), ∑ n ∈ I_n, α θ q n) +
          25 * (1 / V ^ (12 : ℕ)) * ((Pset.filter (fun P => P ∈ paramCube X_next v idx_X)).card : ℝ))) := by
      intro idx_X hidx_X
      refine (step3_sphere_l2_from_cap_3d φ_L2 hD_ge10 Θ hΘ e₁ e₂ hframe ψ (fun θ hθ => (hψ_cd θ hθ).continuous) hψ_supp hψ_one Γ
        (Pset.filter (fun P => P ∈ paramCube X_next v idx_X)) a b_prev (fun P => (hb_cd P).continuous)).trans
        (ENNReal.ofReal_le_ofReal ?_)
      have hsum_θ := Finset.sum_le_sum fun θ hθ => hcube_cap_bd idx_X hidx_X θ hθ
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at hsum_θ
      have hΘ25 : (Θ.card : ℝ) / D_next ^ 2 ≤ 25 := by
        rw [div_le_iff₀ (by positivity)]; exact S3Bridge.cap_card_le_25_mul_D_sq hD_ge10 hΘ
      calc 432 * (1 / D_next ^ 2) * ∑ θ ∈ Θ, ∫ p, _ ∂((volume.restrict D6).prod volume) ≤
            432 * (1 / D_next ^ 2) * (C_g3 * ((lam * H₀) * ∑ θ ∈ Θ,
              ∑ q ∈ (activeAtoms Z_prev X_next Z_next v Pset).filter (fun q => q.2.1 = idx_X), ∑ n ∈ I_n, α θ q n +
              (Θ.card : ℝ) * ((1 / V ^ (12 : ℕ)) * ((Pset.filter (fun P => P ∈ paramCube X_next v idx_X)).card : ℝ)))) :=
          mul_le_mul_of_nonneg_left hsum_θ (by positivity)
        _ = 432 * C_g3 * ((lam * H₀) * ((1 / D_next ^ 2) * ∑ θ ∈ Θ,
              ∑ q ∈ (activeAtoms Z_prev X_next Z_next v Pset).filter (fun q => q.2.1 = idx_X), ∑ n ∈ I_n, α θ q n) +
            ((Θ.card : ℝ) / D_next ^ 2) * (1 / V ^ (12 : ℕ)) * ((Pset.filter (fun P => P ∈ paramCube X_next v idx_X)).card : ℝ)) := by ring
        _ ≤ 432 * C_g3 * ((lam * H₀) * ((1 / D_next ^ 2) * ∑ θ ∈ Θ,
              ∑ q ∈ (activeAtoms Z_prev X_next Z_next v Pset).filter (fun q => q.2.1 = idx_X), ∑ n ∈ I_n, α θ q n) +
            25 * (1 / V ^ (12 : ℕ)) * ((Pset.filter (fun P => P ∈ paramCube X_next v idx_X)).card : ℝ)) := by
          refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (by positivity)
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hΘ25 (by positivity)) (Nat.cast_nonneg _)
    have hnn_X : ∀ idx_X ∈ activeCubes X_next v Pset,
        0 ≤ 432 * C_g3 * ((lam * H₀) * ((1 / D_next ^ 2) * ∑ θ ∈ Θ,
          ∑ q ∈ (activeAtoms Z_prev X_next Z_next v Pset).filter (fun q => q.2.1 = idx_X), ∑ n ∈ I_n, α θ q n) +
          25 * (1 / V ^ (12 : ℕ)) * ((Pset.filter (fun P => P ∈ paramCube X_next v idx_X)).card : ℝ)) := fun idx_X _ => by
      have hα_s : 0 ≤ ∑ θ ∈ Θ, ∑ q ∈ (activeAtoms Z_prev X_next Z_next v Pset).filter (fun q => q.2.1 = idx_X), ∑ n ∈ I_n, α θ q n :=
        Finset.sum_nonneg fun θ hθ => Finset.sum_nonneg fun q hq => Finset.sum_nonneg fun n hn => (hα_info θ hθ q (Finset.mem_filter.mp hq).1 n hn).1
      exact mul_nonneg (by positivity) (add_nonneg (mul_nonneg (by positivity) (mul_nonneg (by positivity) hα_s)) (by positivity))
    have hsum_atoms_X : ∀ θ ∈ Θ,
        ∑ idx_X ∈ activeCubes X_next v Pset, ∑ q ∈ (activeAtoms Z_prev X_next Z_next v Pset).filter (fun q => q.2.1 = idx_X), ∑ n ∈ I_n, α θ q n =
        ∑ q ∈ activeAtoms Z_prev X_next Z_next v Pset, ∑ n ∈ I_n, α θ q n := fun θ _ => by
      refine Finset.sum_fiberwise_of_maps_to (fun q hq => ?_) _
      obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp hq
      exact Finset.mem_image_of_mem _ hP
    have hcard_X : ∑ idx_X ∈ activeCubes X_next v Pset, ((Pset.filter (fun P => P ∈ paramCube X_next v idx_X)).card : ℝ) = (Pset.card : ℝ) := by
      exact_mod_cast sum_card_activeCubes_filter (by linarith : 0 < X_next) v Pset
    calc ∑ idx_X ∈ activeCubes X_next v Pset,
          (eLpNorm (flattenedWaveSum (Pset.filter (fun P => P ∈ paramCube X_next v idx_X))
            a (fun t => φ_L2 t) (fun P u => b_prev P u - b_prev P u * M_new P u)) 2 (sphereProdMeas 3)) ^ (2 : ℕ) ≤
          ∑ idx_X ∈ activeCubes X_next v Pset, ENNReal.ofReal (432 * C_g3 * ((lam * H₀) * ((1 / D_next ^ 2) * ∑ θ ∈ Θ,
            ∑ q ∈ (activeAtoms Z_prev X_next Z_next v Pset).filter (fun q => q.2.1 = idx_X), ∑ n ∈ I_n, α θ q n) +
            25 * (1 / V ^ (12 : ℕ)) * ((Pset.filter (fun P => P ∈ paramCube X_next v idx_X)).card : ℝ))) :=
        Finset.sum_le_sum hcube_l2
      _ = ENNReal.ofReal (∑ idx_X ∈ activeCubes X_next v Pset, 432 * C_g3 * ((lam * H₀) * ((1 / D_next ^ 2) * ∑ θ ∈ Θ,
            ∑ q ∈ (activeAtoms Z_prev X_next Z_next v Pset).filter (fun q => q.2.1 = idx_X), ∑ n ∈ I_n, α θ q n) +
            25 * (1 / V ^ (12 : ℕ)) * ((Pset.filter (fun P => P ∈ paramCube X_next v idx_X)).card : ℝ))) :=
        (ENNReal.ofReal_sum_of_nonneg hnn_X).symm
      _ ≤ ENNReal.ofReal (C_step * V ^ η * (lam * S_L1 + (1 / V ^ (12 : ℕ)) * (Pset.card : ℝ))) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm (s := activeCubes X_next v Pset),
          Finset.sum_congr rfl fun θ hθ => hsum_atoms_X θ hθ, ← Finset.mul_sum, hcard_X]
        have h1 : (lam * H₀) * ((1 / D_next ^ 2) * ∑ θ ∈ Θ, ∑ q ∈ activeAtoms Z_prev X_next Z_next v Pset, ∑ n ∈ I_n, α θ q n) ≤
            (lam * H₀) * (2160 * S_L1 + 250 * (Z_prev / D_next) * (Pset.card : ℝ)) :=
          mul_le_mul_of_nonneg_left hmass_sum (by positivity)
        have h2 : (lam * H₀) * (2160 * S_L1) ≤ 216000 * V ^ η * (lam * S_L1) := by
          calc (lam * H₀) * (2160 * S_L1) ≤ (lam * (100 * V ^ η)) * (2160 * S_L1) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hH₀_le (by linarith)) (by positivity)
            _ = 216000 * V ^ η * (lam * S_L1) := by ring
        have h3 : (lam * H₀) * (250 * (Z_prev / D_next) * (Pset.card : ℝ)) ≤
            25000 * V ^ η * (lam * S_L1 + (1 / V ^ (12 : ℕ)) * (Pset.card : ℝ)) := by
          calc (lam * H₀) * (250 * (Z_prev / D_next) * (Pset.card : ℝ)) = 250 * (lam * H₀ * ((Z_prev / D_next) * (Pset.card : ℝ))) := by ring
            _ ≤ 250 * (100 * V ^ η * (lam * S_L1 + (1 / V ^ (12 : ℕ)) * (Pset.card : ℝ))) := mul_le_mul_of_nonneg_left hscale_l2 (by norm_num)
            _ = _ := by ring
        have hVη1 : 1 ≤ V ^ η := by rw [← Real.rpow_zero V]; exact Real.rpow_le_rpow_of_exponent_le (by linarith) hη.le
        have h4 : 25 * (1 / V ^ (12 : ℕ)) * (Pset.card : ℝ) ≤ 25 * V ^ η * ((1 / V ^ (12 : ℕ)) * (Pset.card : ℝ)) := by
          have : 25 ≤ 25 * V ^ η := by linarith
          calc 25 * (1 / V ^ (12 : ℕ)) * (Pset.card : ℝ) = 25 * ((1 / V ^ (12 : ℕ)) * (Pset.card : ℝ)) := by ring
            _ ≤ (25 * V ^ η) * ((1 / V ^ (12 : ℕ)) * (Pset.card : ℝ)) := mul_le_mul_of_nonneg_right this (by positivity)
            _ = _ := by ring
        have hcomb : (lam * H₀) * ((1 / D_next ^ 2) * ∑ θ ∈ Θ, ∑ q ∈ activeAtoms Z_prev X_next Z_next v Pset, ∑ n ∈ I_n, α θ q n) +
            25 * (1 / V ^ (12 : ℕ)) * (Pset.card : ℝ) ≤ 250000 * V ^ η * (lam * S_L1 + (1 / V ^ (12 : ℕ)) * (Pset.card : ℝ)) := by
          have hnn1 : 0 ≤ V ^ η * (lam * S_L1) := by positivity
          have hnn2 : 0 ≤ V ^ η * ((1 / V ^ (12 : ℕ)) * (Pset.card : ℝ)) := by positivity
          linarith only [h1, h2, h3, h4, hnn1, hnn2]
        have hCl2_le : C_l2_tot ≤ C_step := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
        calc 432 * C_g3 * _ ≤ 432 * C_g3 * (250000 * V ^ η * (lam * S_L1 + (1 / V ^ (12 : ℕ)) * (Pset.card : ℝ))) :=
              mul_le_mul_of_nonneg_left hcomb (by positivity)
          _ = C_l2_tot * V ^ η * (lam * S_L1 + (1 / V ^ (12 : ℕ)) * (Pset.card : ℝ)) := by dsimp only [C_l2_tot]; ring
          _ ≤ C_step * V ^ η * (lam * S_L1 + (1 / V ^ (12 : ℕ)) * (Pset.card : ℝ)) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCl2_le (by positivity)) (by positivity)
  -- Subgoal 2: Measure sum bound on `Z_next`-cubes via Chebyshev + `hmass_sum` + `hscale_fp`!
  · have hV3η : 1 ≤ V ^ (3 * η) := by rw [← Real.rpow_zero V]; exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have hcheb_sum : (1 / D_next ^ 2) * ∑ θ ∈ Θ, ((ℬ θ).card : ℝ) * H₀ ≤
        2500 * ((1 / lam) * S_L1 + (1 / V ^ (12 : ℕ)) * (Pset.card : ℝ)) := by
      have h1 : (1 / D_next ^ 2) * ∑ θ ∈ Θ, ((ℬ θ).card : ℝ) * H₀ ≤
          (1 / lam) * ((1 / D_next ^ 2) * ∑ θ ∈ Θ, ∑ q ∈ activeAtoms Z_prev X_next Z_next v Pset, ∑ n ∈ I_n, α θ q n) := by
        calc (1 / D_next ^ 2) * ∑ θ ∈ Θ, ((ℬ θ).card : ℝ) * H₀ ≤
              (1 / D_next ^ 2) * ∑ θ ∈ Θ, ((1 / lam) * ∑ q ∈ activeAtoms Z_prev X_next Z_next v Pset, ∑ n ∈ I_n, α θ q n) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hcheb) (by positivity)
          _ = _ := by rw [← Finset.mul_sum]; ring
      have h2 := h1.trans (mul_le_mul_of_nonneg_left hmass_sum (by positivity))
      have h3 : (1 / lam) * (250 * (Z_prev / D_next) * (Pset.card : ℝ)) ≤
          250 * ((1 / lam) * S_L1 + (1 / V ^ (12 : ℕ)) * (Pset.card : ℝ)) := by
        calc (1 / lam) * (250 * (Z_prev / D_next) * (Pset.card : ℝ)) = 250 * ((1 / lam) * ((Z_prev / D_next) * (Pset.card : ℝ))) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hscale_fp (by norm_num)
      have hnn1 : 0 ≤ (1 / lam) * S_L1 := by positivity
      have hnn2 : 0 ≤ (1 / V ^ (12 : ℕ)) * (Pset.card : ℝ) := by positivity
      linarith only [h2, h3, hnn1, hnn2]
    have hCm_le : C_meas_fp ≤ C_step := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    calc ∑ idx_R ∈ activeCubes Z_next v Pset, w_fp idx_R ≤
          (2805 ^ 4 * 60000 : ℝ) * (1 / D_next ^ 2) * ∑ θ ∈ Θ, ((ℬ θ).card : ℝ) * H₀ := hw_sum_raw
      _ = (2805 ^ 4 * 60000 : ℝ) * ((1 / D_next ^ 2) * ∑ θ ∈ Θ, ((ℬ θ).card : ℝ) * H₀) := by ring
      _ ≤ (2805 ^ 4 * 60000 : ℝ) * (2500 * ((1 / lam) * S_L1 + (1 / V ^ (12 : ℕ)) * (Pset.card : ℝ))) :=
          mul_le_mul_of_nonneg_left hcheb_sum (by positivity)
      _ = C_meas_fp * 1 * ((1 / lam) * S_L1 + (1 / V ^ (12 : ℕ)) * (Pset.card : ℝ)) := by dsimp only [C_meas_fp]; ring
      _ ≤ C_step * V ^ (3 * η) * ((1 / lam) * S_L1 + (1 / V ^ (12 : ℕ)) * (Pset.card : ℝ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul hCm_le hV3η zero_le_one (by linarith)) (by positivity)
  -- Subgoal 3: Off-footprint `L^1` tail bound directly from Glue 2!
  · intro idx_R hidx_R S' hS'
    have hS'_info : ∀ P ∈ S', P ∈ paramCube Z_next v idx_R ∧ ‖a P‖ ≤ 1 := fun P hP => by
      have hm := Finset.mem_filter.mp (hS' hP)
      exact ⟨hm.2, ha P hm.1⟩
    refine (htail_raw idx_R hidx_R S' hS'_info).trans (ENNReal.ofReal_le_ofReal ?_)
    have hCt_le : C_tail_fp ≤ C_step := (le_max_left _ _).trans (le_max_right _ _)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCt_le (by positivity)) (Nat.cast_nonneg _)


/-! ### 8. Recursive Constant Sequences and Proof of Proposition 3.3 (`Regime I`, `d = 3`) -/

private def pieceB (B_base B_step : ℝ) : ℕ → ℝ
  | 0 => B_base
  | _ + 1 => B_step

private def pieceLogExp (p_RS : ℝ) : ℕ → ℝ
  | 0 => 0
  | _ + 1 => p_RS

private def weightAlpha (η : ℝ) : ℕ → ℝ
  | 0 => 0
  | j + 1 => 3 * η + weightAlpha η j / 3

private def weightLogExp (p_RS : ℝ) : ℕ → ℝ
  | 0 => 0
  | j + 1 => pieceLogExp p_RS j + weightLogExp p_RS j / 3

private def weightK (B_base B_step C_step : ℝ) : ℕ → ℝ
  | 0 => 1
  | j + 1 =>
      C_step * (16 * pieceB B_base B_step j *
        (weightK B_base B_step C_step j) ^ (1 / (3 : ℝ)) + 1) + 1

private lemma pieceB_one_le {B_base B_step : ℝ} (h0 : 1 ≤ B_base) (h1 : 1 ≤ B_step)
    (j : ℕ) : 1 ≤ pieceB B_base B_step j := by
  cases j <;> simp [pieceB, h0, h1]

private lemma pieceLogExp_nonneg {p_RS : ℝ} (hp : 0 < p_RS) (j : ℕ) :
    0 ≤ pieceLogExp p_RS j := by
  cases j with
  | zero => simp [pieceLogExp]
  | succ _ => simp [pieceLogExp, hp.le]

private lemma weightAlpha_nonneg {η : ℝ} (hη : 0 < η) (j : ℕ) :
    0 ≤ weightAlpha η j := by
  induction j with
  | zero => simp [weightAlpha]
  | succ j ih =>
    simp only [weightAlpha]
    linarith

private lemma weightAlpha_le {η : ℝ} (hη : 0 < η) (j : ℕ) :
    weightAlpha η j ≤ (9 / 2 : ℝ) * η := by
  induction j with
  | zero =>
    simp only [weightAlpha]
    linarith
  | succ j ih =>
    simp only [weightAlpha]
    linarith

private lemma weightLogExp_nonneg {p_RS : ℝ} (hp : 0 < p_RS) (j : ℕ) :
    0 ≤ weightLogExp p_RS j := by
  induction j with
  | zero => simp [weightLogExp]
  | succ j ih =>
    simp only [weightLogExp]
    have hpB := pieceLogExp_nonneg hp j
    linarith

private lemma weightK_one_le {B_base B_step C_step : ℝ}
    (h0 : 1 ≤ B_base) (h1 : 1 ≤ B_step) (hC : 1 ≤ C_step) (j : ℕ) :
    1 ≤ weightK B_base B_step C_step j := by
  induction j with
  | zero => simp [weightK]
  | succ j ih =>
    simp only [weightK]
    have hpB : 0 ≤ pieceB B_base B_step j :=
      le_trans zero_le_one (pieceB_one_le h0 h1 j)
    have hrpow : 0 ≤ (weightK B_base B_step C_step j) ^ (1 / (3 : ℝ)) :=
      Real.rpow_nonneg (le_trans zero_le_one ih) _
    have hprod : 0 ≤ 16 * pieceB B_base B_step j *
        (weightK B_base B_step C_step j) ^ (1 / (3 : ℝ)) := by positivity
    nlinarith

/-- **Proposition 3.3 (`prop:local-iter`, Regime I, `d = 3`)** from `LocalEphiProp 3` and
`ConeReverseSquareFunction 3`. -/
theorem prop_3_3_local_iter_regime_I
    (hEphi : LocalEphiProp 3)
    (hRS : ConeReverseSquareFunction 3) :
    LocalIterRegimeI3DProp := by
  intro φ hφ_supp hφ_zero k B ε hk hB hε_pos hε_lt
  obtain ⟨C_cap, hC_cap, hCapPart⟩ := exists_capPartition_3d
  obtain ⟨step_f, φ_seq, hstep_f_pos, hφ_seq_k, hφ_seq_supp, hφ_seq_zero, hφ_seq_nest⟩ :=
    S3Part2.exists_nested_profiles_3d φ hφ_supp hφ_zero k
  -- Collect `lem_3_2_iterated_RS_3d` across all `r : Fin (k + 1)` for `φ_seq r`
  have hRS_all : ∀ r : Fin (k + 1), ∃ δ_r C_RS_r p_RS_r : ℝ,
      0 < δ_r ∧ 1 ≤ C_RS_r ∧ 0 < p_RS_r ∧
      ∀ (j : ℕ), j ≤ k →
        ∀ (D_seq : ℕ → ℝ) (M : ℕ → Param 3 → Space 3 → ℂ),
          (∀ s < j, 10 ≤ D_seq s) →
          (∀ s₁ < j, ∀ s₂ < j, s₁ < s₂ → (D_seq s₁) ^ (2 : ℕ) ≤ D_seq s₂) →
          (∀ s < j, IsWavepacketLayer C_cap (D_seq s) δ_r (M s)) →
          ∀ (Z : ℝ) (P₀ : Param 3) (S : Finset (Param 3)) (a : Param 3 → ℂ),
            2 ≤ Z →
            (∀ s < j, (D_seq s) ^ (2 : ℕ) ≤ Z) →
            IsParamSeparated 1 S →
            (∀ P ∈ S, P ∈ paramBall P₀ Z) →
            (∀ P ∈ S, ‖a P‖ ≤ 1) →
            eLpNorm (flattenedWaveSum S a (fun t => φ_seq r.val t) (maskProd M j))
              (ENNReal.ofReal (3 / 2)) (sphereProdMeas 3) ≤
            ENNReal.ofReal (C_RS_r * lLog Z ^ p_RS_r * (S.card : ℝ) ^ (2 / (3 : ℝ))) := fun r =>
    lem_3_2_iterated_RS_3d hEphi hRS (φ_seq r.val)
      (hφ_seq_supp r.val (Nat.le_of_lt_succ r.isLt))
      (hφ_seq_zero r.val (Nat.le_of_lt_succ r.isLt)) C_cap hC_cap k
  choose δ_r C_RS_r p_RS_r hδ_r_pos hC_RS_r hp_RS_r hIterRS_r using hRS_all
  let δ : ℝ := min step_f ((Finset.univ : Finset (Fin (k + 1))).inf' Finset.univ_nonempty δ_r)
  have hδ_pos : 0 < δ := lt_min hstep_f_pos ((Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun r _ => hδ_r_pos r)
  have hδ_le_step : δ ≤ step_f := min_le_left _ _
  have hδ_le_r : ∀ r : Fin (k + 1), δ ≤ δ_r r := fun r =>
    (min_le_right _ _).trans (Finset.inf'_le δ_r (Finset.mem_univ r))
  have hLayer_mono : ∀ {D δ₁ δ₂ : ℝ} {M : Param 3 → Space 3 → ℂ}, δ₁ ≤ δ₂ →
      IsWavepacketLayer C_cap D δ₁ M → IsWavepacketLayer C_cap D δ₂ M := by
    intro D δ₁ δ₂ M hle hM
    rcases hM with ⟨Θ, ψ, Γ, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
    exact ⟨Θ, ψ, Γ, h1, h2, h3, h4, h5, h6, h7, h8, fun θ hθ ξ τ hne =>
      ⟨(h9 θ hθ ξ τ hne).1.trans hle, (h9 θ hθ ξ τ hne).2.trans hle⟩, h10⟩
  let C_RS : ℝ := 1 + ∑ r : Fin (k + 1), C_RS_r r
  have hC_RS : 1 ≤ C_RS := by
    dsimp only [C_RS]; linarith [Finset.sum_nonneg (s := Finset.univ) fun r _ => show (0 : ℝ) ≤ C_RS_r r by linarith [hC_RS_r r]]
  have hC_RS_le : ∀ r : Fin (k + 1), C_RS_r r ≤ C_RS := fun r => by
    dsimp only [C_RS]
    have := Finset.single_le_sum (f := C_RS_r) (fun s _ => show (0 : ℝ) ≤ C_RS_r s by linarith [hC_RS_r s]) (Finset.mem_univ r)
    linarith
  let p_RS : ℝ := 1 + ∑ r : Fin (k + 1), p_RS_r r
  have hp_RS : 0 < p_RS := by
    dsimp only [p_RS]; linarith [Finset.sum_nonneg (s := Finset.univ) fun r _ => (hp_RS_r r).le]
  have hp_RS_le : ∀ r : Fin (k + 1), p_RS_r r ≤ p_RS := fun r => by
    dsimp only [p_RS]
    have := Finset.single_le_sum (f := p_RS_r) (fun s _ => (hp_RS_r s).le) (Finset.mem_univ r)
    linarith
  have hIterRS : ∀ (r : Fin (k + 1)) (j : ℕ), j ≤ k →
      ∀ (D_seq : ℕ → ℝ) (M : ℕ → Param 3 → Space 3 → ℂ),
        (∀ s < j, 10 ≤ D_seq s) →
        (∀ s₁ < j, ∀ s₂ < j, s₁ < s₂ → (D_seq s₁) ^ (2 : ℕ) ≤ D_seq s₂) →
        (∀ s < j, IsWavepacketLayer C_cap (D_seq s) δ (M s)) →
        ∀ (Z : ℝ) (P₀ : Param 3) (S : Finset (Param 3)) (a : Param 3 → ℂ),
          2 ≤ Z →
          (∀ s < j, (D_seq s) ^ (2 : ℕ) ≤ Z) →
          IsParamSeparated 1 S →
          (∀ P ∈ S, P ∈ paramBall P₀ Z) →
          (∀ P ∈ S, ‖a P‖ ≤ 1) →
          eLpNorm (flattenedWaveSum S a (fun t => φ_seq r.val t) (maskProd M j))
            (ENNReal.ofReal (3 / 2)) (sphereProdMeas 3) ≤
          ENNReal.ofReal (C_RS * lLog Z ^ p_RS * (S.card : ℝ) ^ (2 / (3 : ℝ))) := by
    intro r j hjk D_seq M hD10 hDsq hM Z P₀ S a hZ hDZ hsep hSb ha
    have h1 := hIterRS_r r j hjk D_seq M hD10 hDsq (fun s hs => hLayer_mono (hδ_le_r r) (hM s hs))
      Z P₀ S a hZ hDZ hsep hSb ha
    refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
    have hlZ1 : 1 ≤ lLog Z := one_le_lLog (by linarith)
    have hpow : lLog Z ^ p_RS_r r ≤ lLog Z ^ p_RS :=
      Real.rpow_le_rpow_of_exponent_le hlZ1 (hp_RS_le r)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (hC_RS_le r) hpow (Real.rpow_nonneg (by linarith) _) (by linarith))
      (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  let η : ℝ := ε / 5
  have hη_pos : 0 < η := by dsimp only [η]; linarith
  have hStep_all : ∀ r : Fin k, ∃ C_step_r : ℝ, 1 ≤ C_step_r ∧
      ∀ (V Z_prev D_prev lam S_L1 : ℝ),
        2 ≤ V → 1 ≤ Z_prev → Z_prev ≤ V ^ scaleExp B k → 1 ≤ D_prev → D_prev ≤ Z_prev →
        1 ≤ lam → lam ≤ V ^ (8 : ℕ) → 0 ≤ S_L1 →
        let D_next := (V * Z_prev) ^ B
        let X_next := D_next ^ (2 : ℕ)
        let Z_next := V ^ (2 : ℕ) * X_next
        ∀ (v : Param 3) (Pset : Finset (Param 3)) (a : Param 3 → ℂ) (b_prev : Param 3 → Space 3 → ℂ),
          (V ^ (2 : ℕ) ≤ Z_prev ∨ (Pset.card : ℝ) ≤ S_L1) →
          IsParamSeparated 1 Pset → (∀ P ∈ Pset, ‖a P‖ ≤ 1) →
          (∀ P, ContDiff ℝ (∞ : WithTop ℕ∞) (b_prev P)) → (∀ P u, ‖b_prev P u‖ ≤ 1) →
          (∀ m ≤ 6, ∀ P u, ‖iteratedFDeriv ℝ m (b_prev P) u‖ ≤ iterDerivConst C_cap k m * D_prev ^ m) →
          (∑ q ∈ activeAtoms Z_prev X_next Z_next v Pset,
            eLpNorm (flattenedWaveSum (atomSlice Z_prev X_next Z_next v Pset q)
              a (fun t => φ_seq r.val t) b_prev) 1 (sphereProdMeas 3) ≤ ENNReal.ofReal S_L1) →
          ∃ (M_new : Param 3 → Space 3 → ℂ)
            (Ω : CubeIdx3D → Set (Metric.sphere (0 : Space 3) 1 × ℝ))
            (w_fp : CubeIdx3D → ℝ),
            IsWavepacketLayer C_cap D_next δ M_new ∧
            (∀ idx_R, MeasurableSet (Ω idx_R)) ∧
            (∀ idx_R, 0 ≤ w_fp idx_R) ∧
            (∀ idx_R ∈ activeCubes Z_next v Pset, (sphereProdMeas 3) (Ω idx_R) ≤ ENNReal.ofReal (w_fp idx_R)) ∧
            (∑ idx_X ∈ activeCubes X_next v Pset,
              (eLpNorm (flattenedWaveSum (Pset.filter (fun P => P ∈ paramCube X_next v idx_X))
                a (fun t => φ t) (fun P u => b_prev P u - b_prev P u * M_new P u)) 2 (sphereProdMeas 3)) ^ (2 : ℕ) ≤
              ENNReal.ofReal (C_step_r * V ^ η * (lam * S_L1 + (1 / V ^ (12 : ℕ)) * (Pset.card : ℝ)))) ∧
            (∑ idx_R ∈ activeCubes Z_next v Pset, w_fp idx_R ≤
              C_step_r * V ^ (3 * η) * ((1 / lam) * S_L1 + (1 / V ^ (12 : ℕ)) * (Pset.card : ℝ))) ∧
            (∀ idx_R ∈ activeCubes Z_next v Pset, ∀ S' : Finset (Param 3),
              S' ⊆ Pset.filter (fun P => P ∈ paramCube Z_next v idx_R) →
              ∫⁻ z in (Ω idx_R)ᶜ,
                ‖flattenedWaveSum S' a (fun t => φ_seq (r.val + 1) t)
                  (fun P u => b_prev P u * M_new P u) z‖ₑ ∂(sphereProdMeas 3) ≤
              ENNReal.ofReal (C_step_r * (1 / V ^ (4 : ℕ)) * (S'.card : ℝ))) := fun r =>
    lem_3_3_wavepacket_high_low_step (φ_seq r.val) (φ_seq (r.val + 1)) φ hφ_supp hφ_zero
      (hφ_seq_supp r.val (Nat.le_of_lt r.isLt)) B hB (scaleExp B k) C_cap hC_cap hCapPart δ hδ_pos
      (fun ρ η' hne hη' => hφ_seq_nest r.val r.isLt ρ η' (Or.inr hne) (hη'.trans hδ_le_step))
      (fun m => iterDerivConst C_cap k m) (fun m => one_le_iterDerivConst hC_cap k m) η hη_pos
  choose C_step_r hC_step_r hWaveStep_r using hStep_all
  let C_step : ℝ := 1 + ∑ r : Fin k, C_step_r r
  have hC_step : 1 ≤ C_step := by
    dsimp only [C_step]; linarith [Finset.sum_nonneg (s := Finset.univ) fun r _ => show (0 : ℝ) ≤ C_step_r r by linarith [hC_step_r r]]
  have hC_step_le : ∀ r : Fin k, C_step_r r ≤ C_step := fun r => by
    dsimp only [C_step]
    have := Finset.single_le_sum (f := C_step_r) (fun s _ => show (0 : ℝ) ≤ C_step_r s by linarith [hC_step_r s]) (Finset.mem_univ r)
    linarith
  let C_log_max : ℝ := ((scaleExp B k + 3 : ℕ) : ℝ)
  have hC_log_max : 1 ≤ C_log_max := by
    dsimp only [C_log_max]
    exact_mod_cast Nat.succ_le_succ (Nat.zero_le (scaleExp B k + 2))
  let B_base : ℝ := singleWaveL1Const (φ_seq 0)
  have hB_base : 1 ≤ B_base := one_le_singleWaveL1Const (φ_seq 0)
  let B_step : ℝ := C_RS * (C_log_max ^ p_RS) + C_step
  have hB_step : 1 ≤ B_step := by
    dsimp only [B_step]
    have hpow : 0 ≤ C_log_max ^ p_RS := Real.rpow_nonneg (le_trans zero_le_one hC_log_max) _
    nlinarith
  let M_const : ℕ → ℝ := fun r =>
    16 * pieceB B_base B_step r * (weightK B_base B_step C_step r) ^ (1 / (3 : ℝ))
  have hM_nonneg : ∀ r : ℕ, 0 ≤ M_const r := by
    intro r
    dsimp only [M_const]
    have hpB : 0 ≤ pieceB B_base B_step r :=
      le_trans zero_le_one (pieceB_one_le hB_base hB_step r)
    have hwK : 0 ≤ weightK B_base B_step C_step r :=
      le_trans zero_le_one (weightK_one_le hB_base hB_step hC_step r)
    positivity
  let stepL2 : ℕ → ℝ := fun r => C_step * (M_const r + 1)
  have hstepL2_nonneg : ∀ r : ℕ, 0 ≤ stepL2 r := by
    intro r
    dsimp only [stepL2]
    have hm := hM_nonneg r
    nlinarith
  let finalL1 : ℝ :=
    pieceB B_base B_step k * (weightK B_base B_step C_step k) ^ (1 / (3 : ℝ))
  have hfinalL1_nonneg : 0 ≤ finalL1 := by
    dsimp only [finalL1]
    have hpB : 0 ≤ pieceB B_base B_step k :=
      le_trans zero_le_one (pieceB_one_le hB_base hB_step k)
    have hwK : 0 ≤ weightK B_base B_step C_step k :=
      le_trans zero_le_one (weightK_one_le hB_base hB_step hC_step k)
    positivity
  let C_iter : ℝ := 1 + finalL1 + ∑ r ∈ Finset.range k, stepL2 r
  let stepLog : ℕ → ℝ := fun r => pieceLogExp p_RS r + weightLogExp p_RS r / 3
  have hstepLog_nonneg : ∀ r : ℕ, 0 ≤ stepLog r := by
    intro r
    dsimp only [stepLog]
    have h1 := pieceLogExp_nonneg hp_RS r
    have h2 := weightLogExp_nonneg hp_RS r
    linarith
  let C_k : ℝ := 1 + stepLog k + ∑ r ∈ Finset.range k, stepLog r
  have hC_iter_pos : 0 < C_iter := by
    dsimp only [C_iter]
    have hsum : 0 ≤ ∑ r ∈ Finset.range k, stepL2 r :=
      Finset.sum_nonneg fun r _ => hstepL2_nonneg r
    linarith
  have hC_k_pos : 0 < C_k := by
    dsimp only [C_k]
    have hk_log := hstepLog_nonneg k
    have hsum : 0 ≤ ∑ r ∈ Finset.range k, stepLog r :=
      Finset.sum_nonneg fun r _ => hstepLog_nonneg r
    linarith
  refine ⟨C_iter, C_k, fun j => iterDerivConst C_cap k j, hC_iter_pos, hC_k_pos,
    fun j => lt_of_lt_of_le zero_lt_one (one_le_iterDerivConst hC_cap k j), ?_⟩
  intro V E hV hE1 hEV
  let D_sc : Fin (k + 1) → ℝ := fun i => iterD B V i.val
  let X_sc : Fin (k + 1) → ℝ := fun i => iterX B V i.val
  let Z_sc : Fin (k + 1) → ℝ := fun i => iterZ B V i.val
  refine ⟨D_sc, X_sc, Z_sc, rfl, ?_, ?_⟩
  · intro i
    simp [D_sc, X_sc, Z_sc, iterD, iterX, iterZ]
  · intro v Pset a hsep ha
    have hlLogV : 1 ≤ lLog V := one_le_lLog (by linarith)
    have hV1 : 1 ≤ V := by linarith
    have hV_pos : 0 < V := by linarith
    -- Main induction over `j ≤ k` constructing the wavepacket layers and hereditary weights
    have hInd : ∀ j : ℕ, j ≤ k →
        ∃ (M : ℕ → Param 3 → Space 3 → ℂ) (W : CubeIdx3D → ℝ),
          (∀ r < j, IsWavepacketLayer C_cap (iterD B V (r + 1)) δ (M r)) ∧
          (∀ idx, 0 ≤ W idx) ∧
          (∑ idx ∈ activeCubes (iterZ B V j) v Pset, W idx ≤
            weightK B_base B_step C_step j * V ^ (weightAlpha η j) *
              lLog V ^ (weightLogExp p_RS j) *
              (mStar 3 E j) ^ (3 : ℕ) * (Pset.card : ℝ)) ∧
          (∀ idx ∈ activeCubes (iterZ B V j) v Pset,
            ∀ S' : Finset (Param 3),
              S' ⊆ Pset.filter (fun P => P ∈ paramCube (iterZ B V j) v idx) →
              eLpNorm (flattenedWaveSum S' a (fun t => φ_seq j t) (maskProd M j))
                1 (sphereProdMeas 3) ≤
              ENNReal.ofReal (pieceB B_base B_step j *
                lLog V ^ (pieceLogExp p_RS j) *
                (W idx) ^ (1 / (3 : ℝ)) * (S'.card : ℝ) ^ (2 / (3 : ℝ)))) ∧
          (∀ r < j,
            ∑' idx : CubeIdx3D,
              (eLpNorm
                (flattenedWaveSum
                  (Pset.filter (fun P => P ∈ paramCube (iterX B V (r + 1)) v idx))
                  a (fun t => φ t)
                  (fun P u => maskProd M r P u - maskProd M (r + 1) P u))
                2 (sphereProdMeas 3)) ^ (2 : ℕ) ≤
              ENNReal.ofReal (stepL2 r * V ^ (η + weightAlpha η r / 3) *
                lLog V ^ (stepLog r) * E * (Pset.card : ℝ))) := by
      intro j
      induction j with
      | zero =>
        intro _
        let M₀ : ℕ → Param 3 → Space 3 → ℂ := fun _ _ _ => 1
        let W₀ : CubeIdx3D → ℝ := fun idx =>
          ((Pset.filter (fun P => P ∈ paramCube (iterZ B V 0) v idx)).card : ℝ)
        refine ⟨M₀, W₀, ?_, ?_, ?_, ?_, ?_⟩
        · intro r hr; exact (Nat.not_lt_zero r hr).elim
        · intro idx; exact Nat.cast_nonneg _
        · have hZ0_pos : 0 < iterZ B V 0 := by simp [iterZ]
          have hsumW : ∑ idx ∈ activeCubes (iterZ B V 0) v Pset, W₀ idx = (Pset.card : ℝ) := by
            dsimp only [W₀]
            exact_mod_cast sum_card_activeCubes_filter hZ0_pos v Pset
          rw [hsumW]
          simp [weightK, weightAlpha, weightLogExp, mStar]
        · intro idx _ S' hS'
          have haS' : ∀ P ∈ S', ‖a P‖ ≤ 1 :=
            fun P hP => ha P ((Finset.mem_filter.mp (hS' hP)).1)
          have hb0 := flattenedWaveSum_b0_eLpNorm_one_le (φ_seq 0) S' a haS'
          refine hb0.trans (ENNReal.ofReal_le_ofReal ?_)
          simp only [pieceB, pieceLogExp, Real.rpow_zero, mul_one]
          have hcard_le : (S'.card : ℝ) ≤ W₀ idx :=
            Nat.cast_le.mpr (Finset.card_le_card hS')
          have hcard_nonneg : 0 ≤ (S'.card : ℝ) := Nat.cast_nonneg _
          have hsplit : (S'.card : ℝ) =
              (S'.card : ℝ) ^ (1 / (3 : ℝ)) * (S'.card : ℝ) ^ (2 / (3 : ℝ)) := by
            rw [← Real.rpow_add' hcard_nonneg (by norm_num)]
            have hexp : (1 / (3 : ℝ)) + (2 / (3 : ℝ)) = 1 := by norm_num
            rw [hexp, Real.rpow_one]
          have hrpow_le : (S'.card : ℝ) ^ (1 / (3 : ℝ)) ≤ (W₀ idx) ^ (1 / (3 : ℝ)) :=
            Real.rpow_le_rpow hcard_nonneg hcard_le (by norm_num)
          calc
            singleWaveL1Const (φ_seq 0) * (S'.card : ℝ) =
                B_base * ((S'.card : ℝ) ^ (1 / (3 : ℝ)) * (S'.card : ℝ) ^ (2 / (3 : ℝ))) := by
              rw [← hsplit]
            _ ≤ B_base * ((W₀ idx) ^ (1 / (3 : ℝ)) * (S'.card : ℝ) ^ (2 / (3 : ℝ))) := by
              refine mul_le_mul_of_nonneg_left ?_ (le_trans zero_le_one hB_base)
              exact mul_le_mul_of_nonneg_right hrpow_le (Real.rpow_nonneg hcard_nonneg _)
            _ = B_base * (W₀ idx) ^ (1 / (3 : ℝ)) * (S'.card : ℝ) ^ (2 / (3 : ℝ)) := by ring
        · intro r hr; exact (Nat.not_lt_zero r hr).elim
      | succ j ih =>
        intro hjk
        have hj_le : j ≤ k := Nat.le_of_succ_le hjk
        obtain ⟨M, W, hM_layers, hW_nonneg, hW_sum, hHer, hL2_prev⟩ := ih hj_le
        let Z_prev := iterZ B V j
        let D_prev := iterD B V j
        let D_next := (V * Z_prev) ^ B
        let X_next := D_next ^ (2 : ℕ)
        let Z_next := V ^ (2 : ℕ) * X_next
        have hD_next_eq : D_next = iterD B V (j + 1) := rfl
        have hX_next_eq : X_next = iterX B V (j + 1) := rfl
        have hZ_next_eq : Z_next = iterZ B V (j + 1) := rfl
        have hZ_prev_one : 1 ≤ Z_prev := one_le_iterZ hV j
        have hD_prev_one : 1 ≤ D_prev := one_le_iterD hV j
        have hX_next_one : 1 ≤ X_next := one_le_iterX_succ hV j
        have hZ_next_one : 1 ≤ Z_next := one_le_iterZ hV (j + 1)
        have hZ_prev_pos : 0 < Z_prev := lt_of_lt_of_le zero_lt_one hZ_prev_one
        have hX_next_pos : 0 < X_next := lt_of_lt_of_le zero_lt_one hX_next_one
        have hZ_next_pos : 0 < Z_next := lt_of_lt_of_le zero_lt_one hZ_next_one
        -- Step A: Atomize the `Z_prev`-scale hereditary `L^1` bound across `(Z_prev, X_next, Z_next)`
        let S_L1 : ℝ :=
          M_const j * V ^ (weightAlpha η j / 3) *
            lLog V ^ (stepLog j) * mStar 3 E j * (Pset.card : ℝ)
        have hm_j_pos : 0 < mStar 3 E j := mStar_three_pos hE1 j
        have hS_L1_nonneg : 0 ≤ S_L1 := by
          dsimp only [S_L1]
          have hm0 := hM_nonneg j
          have hVpow : 0 ≤ V ^ (weightAlpha η j / 3) := Real.rpow_nonneg hV_pos.le _
          have hlpow : 0 ≤ lLog V ^ (stepLog j) :=
            Real.rpow_nonneg (le_trans zero_le_one hlLogV) _
          have hcard0 : 0 ≤ (Pset.card : ℝ) := Nat.cast_nonneg _
          positivity
        have hAtomSum :
            ∑ q ∈ activeAtoms Z_prev X_next Z_next v Pset,
              eLpNorm (flattenedWaveSum (atomSlice Z_prev X_next Z_next v Pset q)
                a (fun t => φ_seq j t) (maskProd M j)) 1 (sphereProdMeas 3) ≤
            ENNReal.ofReal S_L1 := by
          rw [sum_activeAtoms_eq_sum_activeCubes Z_prev X_next Z_next v Pset]
          have hcube_bound : ∀ idx₁ ∈ activeCubes Z_prev v Pset,
              ∑ q ∈ (activeAtoms Z_prev X_next Z_next v Pset).filter (fun q => q.1 = idx₁),
                eLpNorm (flattenedWaveSum (atomSlice Z_prev X_next Z_next v Pset q)
                  a (fun t => φ_seq j t) (maskProd M j)) 1 (sphereProdMeas 3) ≤
              ENNReal.ofReal (16 * pieceB B_base B_step j * lLog V ^ (pieceLogExp p_RS j) *
                (W idx₁) ^ (1 / (3 : ℝ)) *
                ((Pset.filter (fun P => P ∈ paramCube Z_prev v idx₁)).card : ℝ) ^
                  (2 / (3 : ℝ))) := by
            intro idx₁ hidx₁
            let A₁ := (activeAtoms Z_prev X_next Z_next v Pset).filter (fun q => q.1 = idx₁)
            have hterm_le : ∀ q ∈ A₁,
                eLpNorm (flattenedWaveSum (atomSlice Z_prev X_next Z_next v Pset q)
                  a (fun t => φ_seq j t) (maskProd M j)) 1 (sphereProdMeas 3) ≤
                ENNReal.ofReal (pieceB B_base B_step j * lLog V ^ (pieceLogExp p_RS j) *
                  (W idx₁) ^ (1 / (3 : ℝ)) *
                  ((atomSlice Z_prev X_next Z_next v Pset q).card : ℝ) ^ (2 / (3 : ℝ))) := by
              intro q hq
              have hq1 : q.1 = idx₁ := (Finset.mem_filter.mp hq).2
              have hsub : atomSlice Z_prev X_next Z_next v Pset q ⊆
                  Pset.filter (fun P => P ∈ paramCube Z_prev v idx₁) := by
                rw [← hq1]
                exact atomSlice_subset_cube1 Z_prev X_next Z_next v Pset q
              exact hHer idx₁ hidx₁ _ hsub
            have hterm_nonneg : ∀ q ∈ A₁,
                0 ≤ pieceB B_base B_step j * lLog V ^ (pieceLogExp p_RS j) *
                  (W idx₁) ^ (1 / (3 : ℝ)) *
                  ((atomSlice Z_prev X_next Z_next v Pset q).card : ℝ) ^ (2 / (3 : ℝ)) := by
              intro q _
              have hpB0 : 0 ≤ pieceB B_base B_step j :=
                le_trans zero_le_one (pieceB_one_le hB_base hB_step j)
              have hl0 : 0 ≤ lLog V ^ (pieceLogExp p_RS j) :=
                Real.rpow_nonneg (le_trans zero_le_one hlLogV) _
              have hW0 : 0 ≤ (W idx₁) ^ (1 / (3 : ℝ)) := Real.rpow_nonneg (hW_nonneg idx₁) _
              have hc0 : 0 ≤ ((atomSlice Z_prev X_next Z_next v Pset q).card : ℝ) ^
                  (2 / (3 : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg _) _
              positivity
            calc
              ∑ q ∈ A₁, eLpNorm (flattenedWaveSum (atomSlice Z_prev X_next Z_next v Pset q)
                  a (fun t => φ_seq j t) (maskProd M j)) 1 (sphereProdMeas 3) ≤
                  ∑ q ∈ A₁, ENNReal.ofReal (pieceB B_base B_step j *
                    lLog V ^ (pieceLogExp p_RS j) * (W idx₁) ^ (1 / (3 : ℝ)) *
                    ((atomSlice Z_prev X_next Z_next v Pset q).card : ℝ) ^ (2 / (3 : ℝ))) :=
                Finset.sum_le_sum hterm_le
              _ = ENNReal.ofReal (∑ q ∈ A₁, (pieceB B_base B_step j *
                    lLog V ^ (pieceLogExp p_RS j) * (W idx₁) ^ (1 / (3 : ℝ)) *
                    ((atomSlice Z_prev X_next Z_next v Pset q).card : ℝ) ^ (2 / (3 : ℝ)))) := by
                rw [ENNReal.ofReal_sum_of_nonneg hterm_nonneg]
              _ ≤ ENNReal.ofReal (16 * pieceB B_base B_step j * lLog V ^ (pieceLogExp p_RS j) *
                    (W idx₁) ^ (1 / (3 : ℝ)) *
                    ((Pset.filter (fun P => P ∈ paramCube Z_prev v idx₁)).card : ℝ) ^
                      (2 / (3 : ℝ))) := by
                refine ENNReal.ofReal_le_ofReal ?_
                rw [← Finset.mul_sum]
                have hholdA := holder_finset_three_three_halves A₁
                  (fun _ => (1 : ℝ))
                  (fun q => ((atomSlice Z_prev X_next Z_next v Pset q).card : ℝ))
                  (fun _ _ => zero_le_one)
                  (fun _ _ => Nat.cast_nonneg _)
                have hA_card : (A₁.card : ℝ) ≤ (16 : ℝ) ^ (3 : ℕ) := by
                  have h256 : A₁.card ≤ 256 :=
                    atoms_in_cube1_card_le_256 hZ_prev_pos
                      (iterZ_le_iterX_succ hB hV j) (iterZ_le_iterZ_succ hB hV j) v Pset idx₁
                  have h256_real : (A₁.card : ℝ) ≤ 256 := by exact_mod_cast h256
                  norm_num at h256_real ⊢
                  linarith
                have h1sum : (∑ _q ∈ A₁, (1 : ℝ)) ^ (1 / (3 : ℝ)) ≤ 16 := by
                  rw [Finset.sum_const, nsmul_eq_mul, mul_one]
                  calc
                    (A₁.card : ℝ) ^ (1 / (3 : ℝ)) ≤ ((16 : ℝ) ^ (3 : ℕ)) ^ (1 / (3 : ℝ)) :=
                      Real.rpow_le_rpow (Nat.cast_nonneg _) hA_card (by norm_num)
                    _ = 16 := cube_rpow_one_third (by norm_num)
                have hcsum : ∑ q ∈ A₁, ((atomSlice Z_prev X_next Z_next v Pset q).card : ℝ) =
                    ((Pset.filter (fun P => P ∈ paramCube Z_prev v idx₁)).card : ℝ) := by
                  exact_mod_cast sum_atoms_in_cube1_card hZ_prev_pos hX_next_pos hZ_next_pos
                    v Pset idx₁
                have hholdA' : ∑ q ∈ A₁,
                    ((atomSlice Z_prev X_next Z_next v Pset q).card : ℝ) ^ (2 / (3 : ℝ)) ≤
                    16 * ((Pset.filter (fun P => P ∈ paramCube Z_prev v idx₁)).card : ℝ) ^
                      (2 / (3 : ℝ)) := by
                  have h1one : ∑ q ∈ A₁,
                      (1 : ℝ) ^ (1 / (3 : ℝ)) *
                        ((atomSlice Z_prev X_next Z_next v Pset q).card : ℝ) ^ (2 / (3 : ℝ)) =
                      ∑ q ∈ A₁,
                        ((atomSlice Z_prev X_next Z_next v Pset q).card : ℝ) ^ (2 / (3 : ℝ)) := by
                    refine Finset.sum_congr rfl fun q _ => ?_
                    rw [Real.one_rpow, one_mul]
                  rw [← h1one]
                  refine hholdA.trans ?_
                  rw [hcsum]
                  exact mul_le_mul_of_nonneg_right h1sum (Real.rpow_nonneg (Nat.cast_nonneg _) _)
                have hpref_nonneg : 0 ≤ pieceB B_base B_step j *
                    lLog V ^ (pieceLogExp p_RS j) * (W idx₁) ^ (1 / (3 : ℝ)) := by
                  have hpB0 : 0 ≤ pieceB B_base B_step j :=
                    le_trans zero_le_one (pieceB_one_le hB_base hB_step j)
                  have hl0 : 0 ≤ lLog V ^ (pieceLogExp p_RS j) :=
                    Real.rpow_nonneg (le_trans zero_le_one hlLogV) _
                  have hW0 : 0 ≤ (W idx₁) ^ (1 / (3 : ℝ)) := Real.rpow_nonneg (hW_nonneg idx₁) _
                  positivity
                calc
                  (pieceB B_base B_step j * lLog V ^ (pieceLogExp p_RS j) *
                      (W idx₁) ^ (1 / (3 : ℝ))) *
                      ∑ q ∈ A₁,
                        ((atomSlice Z_prev X_next Z_next v Pset q).card : ℝ) ^ (2 / (3 : ℝ)) ≤
                      (pieceB B_base B_step j * lLog V ^ (pieceLogExp p_RS j) *
                        (W idx₁) ^ (1 / (3 : ℝ))) *
                        (16 * ((Pset.filter (fun P => P ∈ paramCube Z_prev v idx₁)).card : ℝ) ^
                          (2 / (3 : ℝ))) :=
                    mul_le_mul_of_nonneg_left hholdA' hpref_nonneg
                  _ = 16 * pieceB B_base B_step j * lLog V ^ (pieceLogExp p_RS j) *
                        (W idx₁) ^ (1 / (3 : ℝ)) *
                        ((Pset.filter (fun P => P ∈ paramCube Z_prev v idx₁)).card : ℝ) ^
                          (2 / (3 : ℝ)) := by ring
          have houter_nonneg : ∀ idx₁ ∈ activeCubes Z_prev v Pset,
              0 ≤ 16 * pieceB B_base B_step j * lLog V ^ (pieceLogExp p_RS j) *
                (W idx₁) ^ (1 / (3 : ℝ)) *
                ((Pset.filter (fun P => P ∈ paramCube Z_prev v idx₁)).card : ℝ) ^
                  (2 / (3 : ℝ)) := by
            intro idx₁ _
            have hpB0 : 0 ≤ pieceB B_base B_step j :=
              le_trans zero_le_one (pieceB_one_le hB_base hB_step j)
            have hl0 : 0 ≤ lLog V ^ (pieceLogExp p_RS j) :=
              Real.rpow_nonneg (le_trans zero_le_one hlLogV) _
            have hW0 : 0 ≤ (W idx₁) ^ (1 / (3 : ℝ)) := Real.rpow_nonneg (hW_nonneg idx₁) _
            have hc0 : 0 ≤ ((Pset.filter (fun P => P ∈ paramCube Z_prev v idx₁)).card : ℝ) ^
                (2 / (3 : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg _) _
            positivity
          calc
            ∑ idx₁ ∈ activeCubes Z_prev v Pset,
                ∑ q ∈ (activeAtoms Z_prev X_next Z_next v Pset).filter (fun q => q.1 = idx₁),
                  eLpNorm (flattenedWaveSum (atomSlice Z_prev X_next Z_next v Pset q)
                    a (fun t => φ_seq j t) (maskProd M j)) 1 (sphereProdMeas 3) ≤
                ∑ idx₁ ∈ activeCubes Z_prev v Pset,
                  ENNReal.ofReal (16 * pieceB B_base B_step j * lLog V ^ (pieceLogExp p_RS j) *
                    (W idx₁) ^ (1 / (3 : ℝ)) *
                    ((Pset.filter (fun P => P ∈ paramCube Z_prev v idx₁)).card : ℝ) ^
                      (2 / (3 : ℝ))) :=
              Finset.sum_le_sum hcube_bound
            _ = ENNReal.ofReal (∑ idx₁ ∈ activeCubes Z_prev v Pset,
                  (16 * pieceB B_base B_step j * lLog V ^ (pieceLogExp p_RS j) *
                    (W idx₁) ^ (1 / (3 : ℝ)) *
                    ((Pset.filter (fun P => P ∈ paramCube Z_prev v idx₁)).card : ℝ) ^
                      (2 / (3 : ℝ)))) := by
              rw [ENNReal.ofReal_sum_of_nonneg houter_nonneg]
            _ ≤ ENNReal.ofReal S_L1 := by
              refine ENNReal.ofReal_le_ofReal ?_
              have hpull : ∑ idx₁ ∈ activeCubes Z_prev v Pset,
                  (16 * pieceB B_base B_step j * lLog V ^ (pieceLogExp p_RS j) *
                    (W idx₁) ^ (1 / (3 : ℝ)) *
                    ((Pset.filter (fun P => P ∈ paramCube Z_prev v idx₁)).card : ℝ) ^
                      (2 / (3 : ℝ))) =
                  (16 * pieceB B_base B_step j * lLog V ^ (pieceLogExp p_RS j)) *
                    ∑ idx₁ ∈ activeCubes Z_prev v Pset,
                      (W idx₁) ^ (1 / (3 : ℝ)) *
                        ((Pset.filter (fun P => P ∈ paramCube Z_prev v idx₁)).card : ℝ) ^
                          (2 / (3 : ℝ)) := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun idx₁ _ => by ring
              rw [hpull]
              have hholdW := holder_finset_three_three_halves (activeCubes Z_prev v Pset)
                W (fun idx₁ => ((Pset.filter (fun P => P ∈ paramCube Z_prev v idx₁)).card : ℝ))
                (fun idx₁ _ => hW_nonneg idx₁)
                (fun _ _ => Nat.cast_nonneg _)
              have hcsumZ : ∑ idx₁ ∈ activeCubes Z_prev v Pset,
                  ((Pset.filter (fun P => P ∈ paramCube Z_prev v idx₁)).card : ℝ) =
                  (Pset.card : ℝ) := by
                exact_mod_cast sum_card_activeCubes_filter hZ_prev_pos v Pset
              have hWsum_nonneg : 0 ≤ ∑ idx₁ ∈ activeCubes Z_prev v Pset, W idx₁ :=
                Finset.sum_nonneg fun idx₁ _ => hW_nonneg idx₁
              have hWpow : (∑ idx₁ ∈ activeCubes Z_prev v Pset, W idx₁) ^ (1 / (3 : ℝ)) ≤
                  (weightK B_base B_step C_step j) ^ (1 / (3 : ℝ)) *
                    V ^ (weightAlpha η j / 3) *
                    lLog V ^ (weightLogExp p_RS j / 3) *
                    mStar 3 E j * (Pset.card : ℝ) ^ (1 / (3 : ℝ)) := by
                have hrp := Real.rpow_le_rpow hWsum_nonneg hW_sum (by norm_num : (0 : ℝ) ≤ 1 / 3)
                refine hrp.trans (le_of_eq ?_)
                have hwK0 : 0 ≤ weightK B_base B_step C_step j :=
                  le_trans zero_le_one (weightK_one_le hB_base hB_step hC_step j)
                have hV0 : 0 ≤ V ^ (weightAlpha η j) := Real.rpow_nonneg hV_pos.le _
                have hl0 : 0 ≤ lLog V ^ (weightLogExp p_RS j) :=
                  Real.rpow_nonneg (le_trans zero_le_one hlLogV) _
                have hm30 : 0 ≤ (mStar 3 E j) ^ (3 : ℕ) := pow_nonneg hm_j_pos.le 3
                have hc0 : 0 ≤ (Pset.card : ℝ) := Nat.cast_nonneg _
                rw [Real.mul_rpow (by positivity) hc0,
                  Real.mul_rpow (by positivity) hm30,
                  Real.mul_rpow (by positivity) hl0,
                  Real.mul_rpow hwK0 hV0,
                  cube_rpow_one_third hm_j_pos.le,
                  ← Real.rpow_mul hV_pos.le,
                  ← Real.rpow_mul (le_trans zero_le_one hlLogV)]
                have ha_eq : weightAlpha η j * (1 / (3 : ℝ)) = weightAlpha η j / 3 := by ring
                have hl_eq : weightLogExp p_RS j * (1 / (3 : ℝ)) =
                    weightLogExp p_RS j / 3 := by ring
                rw [ha_eq, hl_eq]
              have hpref0 : 0 ≤ 16 * pieceB B_base B_step j * lLog V ^ (pieceLogExp p_RS j) := by
                have hpB0 : 0 ≤ pieceB B_base B_step j :=
                  le_trans zero_le_one (pieceB_one_le hB_base hB_step j)
                have hl0 : 0 ≤ lLog V ^ (pieceLogExp p_RS j) :=
                  Real.rpow_nonneg (le_trans zero_le_one hlLogV) _
                positivity
              calc
                (16 * pieceB B_base B_step j * lLog V ^ (pieceLogExp p_RS j)) *
                    ∑ idx₁ ∈ activeCubes Z_prev v Pset,
                      (W idx₁) ^ (1 / (3 : ℝ)) *
                        ((Pset.filter (fun P => P ∈ paramCube Z_prev v idx₁)).card : ℝ) ^
                          (2 / (3 : ℝ)) ≤
                    (16 * pieceB B_base B_step j * lLog V ^ (pieceLogExp p_RS j)) *
                      (((weightK B_base B_step C_step j) ^ (1 / (3 : ℝ)) *
                        V ^ (weightAlpha η j / 3) *
                        lLog V ^ (weightLogExp p_RS j / 3) *
                        mStar 3 E j * (Pset.card : ℝ) ^ (1 / (3 : ℝ))) *
                        (Pset.card : ℝ) ^ (2 / (3 : ℝ))) := by
                  refine mul_le_mul_of_nonneg_left ?_ hpref0
                  rw [hcsumZ] at hholdW
                  exact hholdW.trans (mul_le_mul_of_nonneg_right hWpow
                    (Real.rpow_nonneg (Nat.cast_nonneg _) _))
                _ = S_L1 := by
                  dsimp only [S_L1, M_const, stepLog]
                  have hcard_comb : (Pset.card : ℝ) ^ (1 / (3 : ℝ)) *
                      (Pset.card : ℝ) ^ (2 / (3 : ℝ)) = (Pset.card : ℝ) := by
                    rw [← Real.rpow_add' (Nat.cast_nonneg _) (by norm_num)]
                    have hexp : (1 / (3 : ℝ)) + (2 / (3 : ℝ)) = 1 := by norm_num
                    rw [hexp, Real.rpow_one]
                  have hlog_comb : lLog V ^ (pieceLogExp p_RS j) *
                      lLog V ^ (weightLogExp p_RS j / 3) =
                      lLog V ^ (pieceLogExp p_RS j + weightLogExp p_RS j / 3) :=
                    (Real.rpow_add (lt_of_lt_of_le zero_lt_one hlLogV) _ _).symm
                  calc
                    (16 * pieceB B_base B_step j * lLog V ^ (pieceLogExp p_RS j)) *
                        (((weightK B_base B_step C_step j) ^ (1 / (3 : ℝ)) *
                          V ^ (weightAlpha η j / 3) *
                          lLog V ^ (weightLogExp p_RS j / 3) *
                          mStar 3 E j * (Pset.card : ℝ) ^ (1 / (3 : ℝ))) *
                          (Pset.card : ℝ) ^ (2 / (3 : ℝ))) =
                        (16 * pieceB B_base B_step j *
                          (weightK B_base B_step C_step j) ^ (1 / (3 : ℝ))) *
                          V ^ (weightAlpha η j / 3) *
                          (lLog V ^ (pieceLogExp p_RS j) *
                            lLog V ^ (weightLogExp p_RS j / 3)) *
                          mStar 3 E j *
                          ((Pset.card : ℝ) ^ (1 / (3 : ℝ)) *
                            (Pset.card : ℝ) ^ (2 / (3 : ℝ))) := by ring
                    _ = _ := by rw [hlog_comb, hcard_comb]
        -- Step B: Apply `lem_3_3_wavepacket_high_low_step` at threshold `lam = E / mStar 3 E j`
        let lam : ℝ := E / mStar 3 E j
        have hlam_pos : 0 < lam := div_pos (lt_of_lt_of_le zero_lt_one hE1) hm_j_pos
        have hm_j_le_one : mStar 3 E j ≤ 1 := by
          have hall : ∀ n : ℕ, mStar 3 E n ≤ 1 := by
            intro n; induction n with
            | zero => simp [mStar]
            | succ n ihn =>
              have h1 : (mStar 3 E (n + 1)) ^ (3 : ℕ) ≤ 1 := by
                rw [mStar_three_cube_succ hE1 n, div_le_one (by linarith)]
                exact (pow_le_one₀ (mStar_three_pos hE1 n).le ihn).trans hE1
              by_contra hgt; push Not at hgt
              have hsq : 1 < (mStar 3 E (n + 1)) ^ (2 : ℕ) := by nlinarith only [hgt]
              have hcub : 1 < (mStar 3 E (n + 1)) ^ (3 : ℕ) := by
                rw [pow_succ]; nlinarith only [hsq, hgt]
              linarith
          exact hall j
        have hlam_one : 1 ≤ lam := (one_le_div hm_j_pos).mpr (hm_j_le_one.trans hE1)
        have hlam_le : lam ≤ V ^ (8 : ℕ) := E_div_mStar_le_V_pow8 hV hE1 hEV j
        have hZ_pow : Z_prev ≤ V ^ scaleExp B k := by
          dsimp only [Z_prev]; rw [iterZ_eq_pow]; exact pow_le_pow_right₀ hV1 (scaleExp_mono B hj_le)
        have hZ_or_S : V ^ (2 : ℕ) ≤ Z_prev ∨ (Pset.card : ℝ) ≤ S_L1 := by
          cases j with
          | zero =>
            right
            dsimp only [S_L1, M_const, weightAlpha, stepLog, pieceB, pieceLogExp, weightLogExp, weightK, mStar]
            simp only [zero_div, Real.rpow_zero, mul_one, zero_add, Real.one_rpow]
            have h1 : (1 : ℝ) ≤ 16 * B_base := by linarith [hB_base]
            nlinarith only [h1, Nat.cast_nonneg (α := ℝ) Pset.card]
          | succ j' =>
            left
            change V ^ (2 : ℕ) ≤ V ^ (2 : ℕ) * iterX B V (j' + 1)
            have hX1 := one_le_iterX_succ (B := B) hV j'
            nlinarith only [hX1, pow_nonneg hV_pos.le 2]
        have hb_prev_smooth : ∀ P, ContDiff ℝ (∞ : WithTop ℕ∞) (maskProd M j P) :=
          maskProd_contDiff hM_layers
        have hb_prev_norm : ∀ P u, ‖maskProd M j P u‖ ≤ 1 :=
          maskProd_norm_le_one hM_layers
        have hb_prev_deriv : ∀ m ≤ 6, ∀ P u, ‖iteratedFDeriv ℝ m (maskProd M j P) u‖ ≤
            iterDerivConst C_cap k m * D_prev ^ m := by
          intro m _ P u
          have h1 := maskProd_iteratedFDeriv_le hC_cap hB hV hM_layers m P u
          exact h1.trans (mul_le_mul_of_nonneg_right
            (iterDerivConst_mono_left hC_cap m hj_le) (pow_nonneg (le_trans zero_le_one hD_prev_one) m))
        have hj_fin : j < k := hjk
        obtain ⟨M_new, Ω, w_fp, hM_new_layer, hΩ_meas, hw_fp_nonneg, hΩ_meas_le,
            hStep_L2_r, hStep_wfp_r, hStep_tail_r⟩ :=
          hWaveStep_r ⟨j, hj_fin⟩ V Z_prev D_prev lam S_L1 hV hZ_prev_one hZ_pow hD_prev_one
            (iterD_le_iterZ hV j) hlam_one hlam_le hS_L1_nonneg
            v Pset a (maskProd M j) hZ_or_S hsep ha
            hb_prev_smooth hb_prev_norm hb_prev_deriv hAtomSum
        have hStep_L2 : ∑ idx_X ∈ activeCubes X_next v Pset,
            (eLpNorm (flattenedWaveSum (Pset.filter (fun P => P ∈ paramCube X_next v idx_X))
              a (fun t => φ t) (fun P u => maskProd M j P u - maskProd M j P u * M_new P u))
              2 (sphereProdMeas 3)) ^ (2 : ℕ) ≤
            ENNReal.ofReal (C_step * V ^ η * (lam * S_L1 + (1 / V ^ (12 : ℕ)) * (Pset.card : ℝ))) :=
          hStep_L2_r.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (hC_step_le ⟨j, hj_fin⟩) (Real.rpow_nonneg hV_pos.le _)) (by positivity)))
        have hStep_wfp : ∑ idx_R ∈ activeCubes Z_next v Pset, w_fp idx_R ≤
            C_step * V ^ (3 * η) * ((1 / lam) * S_L1 + (1 / V ^ (12 : ℕ)) * (Pset.card : ℝ)) :=
          hStep_wfp_r.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (hC_step_le ⟨j, hj_fin⟩) (Real.rpow_nonneg hV_pos.le _)) (by positivity))
        have hStep_tail : ∀ idx_R ∈ activeCubes Z_next v Pset, ∀ S' : Finset (Param 3),
            S' ⊆ Pset.filter (fun P => P ∈ paramCube Z_next v idx_R) →
            ∫⁻ z in (Ω idx_R)ᶜ,
              ‖flattenedWaveSum S' a (fun t => φ_seq (j + 1) t)
                (fun P u => maskProd M j P u * M_new P u) z‖ₑ ∂(sphereProdMeas 3) ≤
            ENNReal.ofReal (C_step * (1 / V ^ (4 : ℕ)) * (S'.card : ℝ)) :=
          fun idx_R hidx_R S' hS' => (hStep_tail_r idx_R hidx_R S' hS').trans (ENNReal.ofReal_le_ofReal
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hC_step_le ⟨j, hj_fin⟩) (by positivity)) (Nat.cast_nonneg _)))
        -- Step C: Assemble updated layer sequence `M'` and hereditary weights `W'`
        let M' : ℕ → Param 3 → Space 3 → ℂ := Function.update M j M_new
        let W' : CubeIdx3D → ℝ := fun idx_R =>
          w_fp idx_R + (1 / V ^ (12 : ℕ)) *
            ((Pset.filter (fun P => P ∈ paramCube Z_next v idx_R)).card : ℝ)
        have hM'_layers : ∀ r < j + 1, IsWavepacketLayer C_cap (iterD B V (r + 1)) δ (M' r) := by
          intro r hr
          rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hlt | rfl
          · have hne : r ≠ j := Nat.ne_of_lt hlt
            dsimp only [M']
            rw [Function.update_of_ne hne]
            exact hM_layers r hlt
          · dsimp only [M']
            rw [Function.update_self]
            exact hM_new_layer
        have hW'_nonneg : ∀ idx_R, 0 ≤ W' idx_R := by
          intro idx_R
          dsimp only [W']
          have h1 := hw_fp_nonneg idx_R
          have h2 : 0 ≤ (1 / V ^ (12 : ℕ)) *
              ((Pset.filter (fun P => P ∈ paramCube Z_next v idx_R)).card : ℝ) := by positivity
          linarith
        refine ⟨M', W', hM'_layers, hW'_nonneg, ?_, ?_, ?_⟩
        -- Subgoal C1: Total weight bound at `j + 1`
        · rw [← hZ_next_eq]
          dsimp only [W']
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
          have hcsumR : ∑ idx_R ∈ activeCubes Z_next v Pset,
              ((Pset.filter (fun P => P ∈ paramCube Z_next v idx_R)).card : ℝ) =
              (Pset.card : ℝ) := by
            exact_mod_cast sum_card_activeCubes_filter hZ_next_pos v Pset
          rw [hcsumR]
          have hinv_lam_S : (1 / lam) * S_L1 =
              M_const j * V ^ (weightAlpha η j / 3) *
                lLog V ^ (stepLog j) * (mStar 3 E (j + 1)) ^ (3 : ℕ) * (Pset.card : ℝ) := by
            dsimp only [lam, S_L1]
            rw [mStar_three_cube_succ hE1 j]
            have hE_ne : E ≠ 0 := by linarith
            have hm_ne : mStar 3 E j ≠ 0 := hm_j_pos.ne'
            field_simp [hE_ne, hm_ne]
          have hV_ge1_a : 1 ≤ V ^ (weightAlpha η j / 3) := by
            rw [← Real.rpow_zero V]
            exact Real.rpow_le_rpow_of_exponent_le hV1
              (div_nonneg (weightAlpha_nonneg hη_pos j) (by norm_num))
          have hV_ge1_next : 1 ≤ V ^ (weightAlpha η (j + 1)) := by
            rw [← Real.rpow_zero V]
            exact Real.rpow_le_rpow_of_exponent_le hV1
              (weightAlpha_nonneg hη_pos (j + 1))
          have hl_ge1 : 1 ≤ lLog V ^ (stepLog j) := by
            rw [← Real.rpow_zero (lLog V)]
            exact Real.rpow_le_rpow_of_exponent_le hlLogV (hstepLog_nonneg j)
          have hm_inv12 : 1 / V ^ (12 : ℕ) ≤ (mStar 3 E (j + 1)) ^ (3 : ℕ) :=
            inv_V_pow12_le_mStar_cube hV hE1 hEV (j + 1)
          have hm_cube_nonneg : 0 ≤ (mStar 3 E (j + 1)) ^ (3 : ℕ) :=
            pow_nonneg (mStar_three_pos hE1 (j + 1)).le 3
          have hcard_nonneg : 0 ≤ (Pset.card : ℝ) := Nat.cast_nonneg _
          have htail1 : (1 / V ^ (12 : ℕ)) * (Pset.card : ℝ) ≤
              1 * V ^ (weightAlpha η j / 3) * lLog V ^ (stepLog j) *
                (mStar 3 E (j + 1)) ^ (3 : ℕ) * (Pset.card : ℝ) := by
            have hprod1 : 1 ≤ 1 * V ^ (weightAlpha η j / 3) * lLog V ^ (stepLog j) := by
              nlinarith only [hV_ge1_a, hl_ge1]
            calc
              (1 / V ^ (12 : ℕ)) * (Pset.card : ℝ) ≤
                  (mStar 3 E (j + 1)) ^ (3 : ℕ) * (Pset.card : ℝ) :=
                mul_le_mul_of_nonneg_right hm_inv12 hcard_nonneg
              _ = 1 * ((mStar 3 E (j + 1)) ^ (3 : ℕ) * (Pset.card : ℝ)) := by ring
              _ ≤ (1 * V ^ (weightAlpha η j / 3) * lLog V ^ (stepLog j)) *
                    ((mStar 3 E (j + 1)) ^ (3 : ℕ) * (Pset.card : ℝ)) :=
                mul_le_mul_of_nonneg_right hprod1 (by positivity)
              _ = 1 * V ^ (weightAlpha η j / 3) * lLog V ^ (stepLog j) *
                    (mStar 3 E (j + 1)) ^ (3 : ℕ) * (Pset.card : ℝ) := by ring
          have htail2 : (1 / V ^ (12 : ℕ)) * (Pset.card : ℝ) ≤
              1 * V ^ (weightAlpha η (j + 1)) * lLog V ^ (stepLog j) *
                (mStar 3 E (j + 1)) ^ (3 : ℕ) * (Pset.card : ℝ) := by
            have hprod1 : 1 ≤ 1 * V ^ (weightAlpha η (j + 1)) * lLog V ^ (stepLog j) := by
              nlinarith only [hV_ge1_next, hl_ge1]
            calc
              (1 / V ^ (12 : ℕ)) * (Pset.card : ℝ) ≤
                  (mStar 3 E (j + 1)) ^ (3 : ℕ) * (Pset.card : ℝ) :=
                mul_le_mul_of_nonneg_right hm_inv12 hcard_nonneg
              _ = 1 * ((mStar 3 E (j + 1)) ^ (3 : ℕ) * (Pset.card : ℝ)) := by ring
              _ ≤ (1 * V ^ (weightAlpha η (j + 1)) * lLog V ^ (stepLog j)) *
                    ((mStar 3 E (j + 1)) ^ (3 : ℕ) * (Pset.card : ℝ)) :=
                mul_le_mul_of_nonneg_right hprod1 (by positivity)
              _ = 1 * V ^ (weightAlpha η (j + 1)) * lLog V ^ (stepLog j) *
                    (mStar 3 E (j + 1)) ^ (3 : ℕ) * (Pset.card : ℝ) := by ring
          have hV_comb : V ^ (3 * η) * V ^ (weightAlpha η j / 3) =
              V ^ (weightAlpha η (j + 1)) := by
            rw [← Real.rpow_add hV_pos]
            rfl
          have hwfp_le : ∑ idx_R ∈ activeCubes Z_next v Pset, w_fp idx_R ≤
              C_step * (M_const j + 1) * V ^ (weightAlpha η (j + 1)) *
                lLog V ^ (stepLog j) * (mStar 3 E (j + 1)) ^ (3 : ℕ) * (Pset.card : ℝ) := by
            refine hStep_wfp.trans ?_
            rw [hinv_lam_S]
            have hV3η_pos : 0 ≤ C_step * V ^ (3 * η) := by
              have := Real.rpow_nonneg hV_pos.le (3 * η)
              have := le_trans zero_le_one hC_step
              positivity
            calc
              C_step * V ^ (3 * η) *
                  (M_const j * V ^ (weightAlpha η j / 3) * lLog V ^ (stepLog j) *
                    (mStar 3 E (j + 1)) ^ (3 : ℕ) * (Pset.card : ℝ) +
                    (1 / V ^ (12 : ℕ)) * (Pset.card : ℝ)) ≤
                  C_step * V ^ (3 * η) *
                    (M_const j * V ^ (weightAlpha η j / 3) * lLog V ^ (stepLog j) *
                      (mStar 3 E (j + 1)) ^ (3 : ℕ) * (Pset.card : ℝ) +
                      1 * V ^ (weightAlpha η j / 3) * lLog V ^ (stepLog j) *
                        (mStar 3 E (j + 1)) ^ (3 : ℕ) * (Pset.card : ℝ)) :=
                mul_le_mul_of_nonneg_left (add_le_add le_rfl htail1) hV3η_pos
              _ = C_step * (M_const j + 1) * (V ^ (3 * η) * V ^ (weightAlpha η j / 3)) *
                    lLog V ^ (stepLog j) * (mStar 3 E (j + 1)) ^ (3 : ℕ) *
                    (Pset.card : ℝ) := by ring
              _ = C_step * (M_const j + 1) * V ^ (weightAlpha η (j + 1)) *
                    lLog V ^ (stepLog j) * (mStar 3 E (j + 1)) ^ (3 : ℕ) *
                    (Pset.card : ℝ) := by rw [hV_comb]
          calc
            (∑ idx_R ∈ activeCubes Z_next v Pset, w_fp idx_R) +
                (1 / V ^ (12 : ℕ)) * (Pset.card : ℝ) ≤
                C_step * (M_const j + 1) * V ^ (weightAlpha η (j + 1)) *
                  lLog V ^ (stepLog j) * (mStar 3 E (j + 1)) ^ (3 : ℕ) * (Pset.card : ℝ) +
                1 * V ^ (weightAlpha η (j + 1)) * lLog V ^ (stepLog j) *
                  (mStar 3 E (j + 1)) ^ (3 : ℕ) * (Pset.card : ℝ) :=
              add_le_add hwfp_le htail2
            _ = weightK B_base B_step C_step (j + 1) * V ^ (weightAlpha η (j + 1)) *
                  lLog V ^ (weightLogExp p_RS (j + 1)) *
                  (mStar 3 E (j + 1)) ^ (3 : ℕ) * (Pset.card : ℝ) := by
              dsimp only [weightK, M_const, weightLogExp, stepLog]
              ring
        -- Subgoal C2: Hereditary sub-piece `L^1` bound at `j + 1` via Hölder + `lem_3_2_iterated_RS_3d`
        · rw [← hZ_next_eq]
          intro idx_R hidx_R S' hS'
          have hcontF : Continuous (flattenedWaveSum S' a (fun t => φ_seq (j + 1) t) (maskProd M' (j + 1))) :=
            flattenedWaveSum_continuous S' a (φ_seq (j + 1)) (maskProd M' (j + 1))
              (fun P => (maskProd_contDiff hM'_layers P).continuous)
          have hbridge := eLpNorm_one_le_of_footprint_and_three_halves (sphereProdMeas 3)
            (flattenedWaveSum S' a (fun t => φ_seq (j + 1) t) (maskProd M' (j + 1))) hcontF
            (Ω idx_R) (hΩ_meas idx_R)
          refine hbridge.trans ?_
          -- Bound `eLpNorm ... (3/2)` via `lem_3_2_iterated_RS_3d` on `paramBall _ (4 * Z_next)`
          have hZ_ball : 2 ≤ 4 * Z_next := by linarith
          have hD_le_Z : ∀ r < j + 1, (iterD B V (r + 1)) ^ (2 : ℕ) ≤ 4 * Z_next := by
            intro r hr
            have hr_le : r + 1 ≤ j + 1 := hr
            calc
              (iterD B V (r + 1)) ^ (2 : ℕ) ≤ (iterD B V (j + 1)) ^ (2 : ℕ) :=
                pow_le_pow_left₀ (le_trans zero_le_one (one_le_iterD hV (r + 1)))
                  (iterD_mono hB hV hr_le) 2
              _ = X_next := rfl
              _ ≤ Z_next := iterX_succ_le_iterZ_succ hV j
              _ ≤ 4 * Z_next := by linarith
          have hS'_sub_Pset : S' ⊆ Pset :=
            fun P hP => (Finset.mem_filter.mp (hS' hP)).1
          have hS'_sep : IsParamSeparated 1 S' :=
            isParamSeparated_mono hsep hS'_sub_Pset
          have hS'_ball : ∀ P ∈ S', P ∈ paramBall (cubeCorner Z_next v idx_R) (4 * Z_next) := by
            intro P hP
            exact paramCube_subset_paramBall hZ_next_pos v idx_R
              ((Finset.mem_filter.mp (hS' hP)).2)
          have hS'_a : ∀ P ∈ S', ‖a P‖ ≤ 1 :=
            fun P hP => ha P (hS'_sub_Pset hP)
          have hRS_bound := hIterRS ⟨j + 1, Nat.lt_succ_of_le hjk⟩ (j + 1) hjk (fun r => iterD B V (r + 1)) M'
            (fun r _ => ten_le_iterD_succ hB hV r)
            (fun r₁ _ r₂ _ h12 => iterD_succ_sq_le_of_lt hB hV h12)
            hM'_layers (4 * Z_next) (cubeCorner Z_next v idx_R) S' a
            hZ_ball hD_le_Z hS'_sep hS'_ball hS'_a
          have hlLog_ball : lLog (4 * Z_next) ^ p_RS ≤
              C_log_max ^ p_RS * lLog V ^ p_RS := by
            have hl1 : lLog (4 * Z_next) ≤ C_log_max * lLog V :=
              lLog_four_mul_iterZ_le hV hjk
            have hl0 : 0 ≤ lLog (4 * Z_next) :=
              le_trans zero_le_one (one_le_lLog (by positivity))
            calc
              lLog (4 * Z_next) ^ p_RS ≤ (C_log_max * lLog V) ^ p_RS :=
                Real.rpow_le_rpow hl0 hl1 hp_RS.le
              _ = C_log_max ^ p_RS * lLog V ^ p_RS :=
                Real.mul_rpow (le_trans zero_le_one hC_log_max)
                  (le_trans zero_le_one hlLogV)
          have hμ_le : ((sphereProdMeas 3) (Ω idx_R)) ^ (1 / (3 : ℝ)) ≤
              ENNReal.ofReal ((W' idx_R) ^ (1 / (3 : ℝ))) := by
            have hw_le_W' : w_fp idx_R ≤ W' idx_R := by
              dsimp only [W']
              have : 0 ≤ (1 / V ^ (12 : ℕ)) *
                  ((Pset.filter (fun P => P ∈ paramCube Z_next v idx_R)).card : ℝ) := by
                positivity
              linarith
            calc
              ((sphereProdMeas 3) (Ω idx_R)) ^ (1 / (3 : ℝ)) ≤
                  (ENNReal.ofReal (w_fp idx_R)) ^ (1 / (3 : ℝ)) :=
                ENNReal.rpow_le_rpow (hΩ_meas_le idx_R hidx_R) (by norm_num)
              _ = ENNReal.ofReal ((w_fp idx_R) ^ (1 / (3 : ℝ))) :=
                ENNReal.ofReal_rpow_of_nonneg (hw_fp_nonneg idx_R) (by norm_num)
              _ ≤ ENNReal.ofReal ((W' idx_R) ^ (1 / (3 : ℝ))) :=
                ENNReal.ofReal_le_ofReal
                  (Real.rpow_le_rpow (hw_fp_nonneg idx_R) hw_le_W' (by norm_num))
          have hmain_piece :
              ((sphereProdMeas 3) (Ω idx_R)) ^ (1 / (3 : ℝ)) *
                eLpNorm (flattenedWaveSum S' a (fun t => φ_seq (j + 1) t) (maskProd M' (j + 1)))
                  (ENNReal.ofReal (3 / 2)) (sphereProdMeas 3) ≤
              ENNReal.ofReal (C_RS * (C_log_max ^ p_RS) * lLog V ^ p_RS *
                (W' idx_R) ^ (1 / (3 : ℝ)) * (S'.card : ℝ) ^ (2 / (3 : ℝ))) := by
            calc
              ((sphereProdMeas 3) (Ω idx_R)) ^ (1 / (3 : ℝ)) *
                  eLpNorm (flattenedWaveSum S' a (fun t => φ_seq (j + 1) t) (maskProd M' (j + 1)))
                    (ENNReal.ofReal (3 / 2)) (sphereProdMeas 3) ≤
                  ENNReal.ofReal ((W' idx_R) ^ (1 / (3 : ℝ))) *
                    ENNReal.ofReal (C_RS * lLog (4 * Z_next) ^ p_RS *
                      (S'.card : ℝ) ^ (2 / (3 : ℝ))) :=
                mul_le_mul hμ_le hRS_bound (by positivity) (by positivity)
              _ = ENNReal.ofReal ((W' idx_R) ^ (1 / (3 : ℝ)) *
                    (C_RS * lLog (4 * Z_next) ^ p_RS * (S'.card : ℝ) ^ (2 / (3 : ℝ)))) := by
                rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (hW'_nonneg idx_R) _)]
              _ ≤ ENNReal.ofReal (C_RS * (C_log_max ^ p_RS) * lLog V ^ p_RS *
                    (W' idx_R) ^ (1 / (3 : ℝ)) * (S'.card : ℝ) ^ (2 / (3 : ℝ))) := by
                refine ENNReal.ofReal_le_ofReal ?_
                have hW'r : 0 ≤ (W' idx_R) ^ (1 / (3 : ℝ)) :=
                  Real.rpow_nonneg (hW'_nonneg idx_R) _
                have hcr : 0 ≤ (S'.card : ℝ) ^ (2 / (3 : ℝ)) :=
                  Real.rpow_nonneg (Nat.cast_nonneg _) _
                have hCRS0 : 0 ≤ C_RS := le_trans zero_le_one hC_RS
                calc
                  (W' idx_R) ^ (1 / (3 : ℝ)) *
                      (C_RS * lLog (4 * Z_next) ^ p_RS * (S'.card : ℝ) ^ (2 / (3 : ℝ))) =
                      (C_RS * (W' idx_R) ^ (1 / (3 : ℝ)) * (S'.card : ℝ) ^ (2 / (3 : ℝ))) *
                        lLog (4 * Z_next) ^ p_RS := by ring
                  _ ≤ (C_RS * (W' idx_R) ^ (1 / (3 : ℝ)) * (S'.card : ℝ) ^ (2 / (3 : ℝ))) *
                        (C_log_max ^ p_RS * lLog V ^ p_RS) :=
                    mul_le_mul_of_nonneg_left hlLog_ball (by positivity)
                  _ = C_RS * (C_log_max ^ p_RS) * lLog V ^ p_RS *
                        (W' idx_R) ^ (1 / (3 : ℝ)) * (S'.card : ℝ) ^ (2 / (3 : ℝ)) := by ring
          have htail_piece :
              ∫⁻ z in (Ω idx_R)ᶜ,
                ‖flattenedWaveSum S' a (fun t => φ_seq (j + 1) t) (maskProd M' (j + 1)) z‖ₑ
                  ∂(sphereProdMeas 3) ≤
              ENNReal.ofReal (C_step * lLog V ^ p_RS *
                (W' idx_R) ^ (1 / (3 : ℝ)) * (S'.card : ℝ) ^ (2 / (3 : ℝ))) := by
            rw [maskProd_update_succ M j M_new]
            refine (hStep_tail idx_R hidx_R S' hS').trans (ENNReal.ofReal_le_ofReal ?_)
            have hcard_le_R : (S'.card : ℝ) ≤
                ((Pset.filter (fun P => P ∈ paramCube Z_next v idx_R)).card : ℝ) :=
              Nat.cast_le.mpr (Finset.card_le_card hS')
            have hW'_ge : (1 / V ^ (12 : ℕ)) * (S'.card : ℝ) ≤ W' idx_R := by
              dsimp only [W']
              have h0 := hw_fp_nonneg idx_R
              have h1 : (1 / V ^ (12 : ℕ)) * (S'.card : ℝ) ≤
                  (1 / V ^ (12 : ℕ)) *
                    ((Pset.filter (fun P => P ∈ paramCube Z_next v idx_R)).card : ℝ) :=
                mul_le_mul_of_nonneg_left hcard_le_R (by positivity)
              linarith
            have hW'_rpow : (1 / V ^ (4 : ℕ)) * (S'.card : ℝ) ≤
                (W' idx_R) ^ (1 / (3 : ℝ)) * (S'.card : ℝ) ^ (2 / (3 : ℝ)) := by
              have h12_eq : 1 / V ^ (12 : ℕ) = (1 / V ^ (4 : ℕ)) ^ (3 : ℕ) := by
                field_simp [hV_pos.ne']
              have hc0 : 0 ≤ (S'.card : ℝ) := Nat.cast_nonneg _
              have hcard_comb : (S'.card : ℝ) ^ (1 / (3 : ℝ)) *
                  (S'.card : ℝ) ^ (2 / (3 : ℝ)) = (S'.card : ℝ) := by
                rw [← Real.rpow_add' hc0 (by norm_num)]
                have hexp : (1 / (3 : ℝ)) + (2 / (3 : ℝ)) = 1 := by norm_num
                rw [hexp, Real.rpow_one]
              calc
                (1 / V ^ (4 : ℕ)) * (S'.card : ℝ) =
                    (((1 / V ^ (4 : ℕ)) ^ (3 : ℕ)) ^ (1 / (3 : ℝ)) *
                      (S'.card : ℝ) ^ (1 / (3 : ℝ))) *
                      (S'.card : ℝ) ^ (2 / (3 : ℝ)) := by
                  rw [cube_rpow_one_third (by positivity), mul_assoc, hcard_comb]
                _ = ((1 / V ^ (12 : ℕ)) * (S'.card : ℝ)) ^ (1 / (3 : ℝ)) *
                      (S'.card : ℝ) ^ (2 / (3 : ℝ)) := by
                  rw [h12_eq, ← Real.mul_rpow (by positivity) hc0]
                _ ≤ (W' idx_R) ^ (1 / (3 : ℝ)) * (S'.card : ℝ) ^ (2 / (3 : ℝ)) :=
                  mul_le_mul_of_nonneg_right
                    (Real.rpow_le_rpow (by positivity) hW'_ge (by norm_num))
                    (Real.rpow_nonneg hc0 _)
            have hl_ge : 1 ≤ lLog V ^ p_RS := by
              rw [← Real.rpow_zero (lLog V)]
              exact Real.rpow_le_rpow_of_exponent_le hlLogV hp_RS.le
            have hCstep0 : 0 ≤ C_step := le_trans zero_le_one hC_step
            have hprod0 : 0 ≤ (W' idx_R) ^ (1 / (3 : ℝ)) * (S'.card : ℝ) ^ (2 / (3 : ℝ)) :=
              mul_nonneg (Real.rpow_nonneg (hW'_nonneg idx_R) _)
                (Real.rpow_nonneg (Nat.cast_nonneg _) _)
            calc
              C_step * (1 / V ^ (4 : ℕ)) * (S'.card : ℝ) =
                  C_step * 1 * ((1 / V ^ (4 : ℕ)) * (S'.card : ℝ)) := by ring
              _ ≤ C_step * lLog V ^ p_RS *
                    ((W' idx_R) ^ (1 / (3 : ℝ)) * (S'.card : ℝ) ^ (2 / (3 : ℝ))) := by
                refine mul_le_mul ?_ hW'_rpow (by positivity) (by positivity)
                exact mul_le_mul_of_nonneg_left hl_ge hCstep0
              _ = C_step * lLog V ^ p_RS *
                    (W' idx_R) ^ (1 / (3 : ℝ)) * (S'.card : ℝ) ^ (2 / (3 : ℝ)) := by ring
          have hm0 : 0 ≤ C_RS * (C_log_max ^ p_RS) * lLog V ^ p_RS *
              (W' idx_R) ^ (1 / (3 : ℝ)) * (S'.card : ℝ) ^ (2 / (3 : ℝ)) := by
            have h1 : 0 ≤ C_RS := le_trans zero_le_one hC_RS
            have h2 : 0 ≤ C_log_max ^ p_RS :=
              Real.rpow_nonneg (le_trans zero_le_one hC_log_max) _
            have h3 : 0 ≤ lLog V ^ p_RS :=
              Real.rpow_nonneg (le_trans zero_le_one hlLogV) _
            have h4 : 0 ≤ (W' idx_R) ^ (1 / (3 : ℝ)) := Real.rpow_nonneg (hW'_nonneg idx_R) _
            have h5 : 0 ≤ (S'.card : ℝ) ^ (2 / (3 : ℝ)) :=
              Real.rpow_nonneg (Nat.cast_nonneg _) _
            positivity
          have ht0 : 0 ≤ C_step * lLog V ^ p_RS *
              (W' idx_R) ^ (1 / (3 : ℝ)) * (S'.card : ℝ) ^ (2 / (3 : ℝ)) := by
            have h1 : 0 ≤ C_step := le_trans zero_le_one hC_step
            have h3 : 0 ≤ lLog V ^ p_RS :=
              Real.rpow_nonneg (le_trans zero_le_one hlLogV) _
            have h4 : 0 ≤ (W' idx_R) ^ (1 / (3 : ℝ)) := Real.rpow_nonneg (hW'_nonneg idx_R) _
            have h5 : 0 ≤ (S'.card : ℝ) ^ (2 / (3 : ℝ)) :=
              Real.rpow_nonneg (Nat.cast_nonneg _) _
            positivity
          calc
            ((sphereProdMeas 3) (Ω idx_R)) ^ (1 / (3 : ℝ)) *
                eLpNorm (flattenedWaveSum S' a (fun t => φ_seq (j + 1) t) (maskProd M' (j + 1)))
                  (ENNReal.ofReal (3 / 2)) (sphereProdMeas 3) +
                ∫⁻ z in (Ω idx_R)ᶜ,
                  ‖flattenedWaveSum S' a (fun t => φ_seq (j + 1) t) (maskProd M' (j + 1)) z‖ₑ
                    ∂(sphereProdMeas 3) ≤
                ENNReal.ofReal (C_RS * (C_log_max ^ p_RS) * lLog V ^ p_RS *
                  (W' idx_R) ^ (1 / (3 : ℝ)) * (S'.card : ℝ) ^ (2 / (3 : ℝ))) +
                ENNReal.ofReal (C_step * lLog V ^ p_RS *
                  (W' idx_R) ^ (1 / (3 : ℝ)) * (S'.card : ℝ) ^ (2 / (3 : ℝ))) :=
              add_le_add hmain_piece htail_piece
            _ = ENNReal.ofReal (pieceB B_base B_step (j + 1) *
                  lLog V ^ (pieceLogExp p_RS (j + 1)) *
                  (W' idx_R) ^ (1 / (3 : ℝ)) * (S'.card : ℝ) ^ (2 / (3 : ℝ))) := by
              rw [← ENNReal.ofReal_add hm0 ht0]
              dsimp only [pieceB, pieceLogExp, B_step]
              congr 1
              ring
        -- Subgoal C3: `L^2` bounds for all `r < j + 1`
        · intro r hr
          rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hlt | hr_eq
          · have hmr : maskProd M' r = maskProd M r :=
              maskProd_update_of_le M j M_new r (Nat.le_of_lt hlt)
            have hmr1 : maskProd M' (r + 1) = maskProd M (r + 1) :=
              maskProd_update_of_le M j M_new (r + 1) hlt
            rw [hmr, hmr1]
            exact hL2_prev r hlt
          · rw [hr_eq, ← hX_next_eq, tsum_l2_sq_eq_sum_activeCubes hX_next_pos,
              maskProd_update_of_le M j M_new j le_rfl,
              maskProd_update_succ M j M_new]
            refine hStep_L2.trans (ENNReal.ofReal_le_ofReal ?_)
            have hlam_S : lam * S_L1 =
                M_const j * V ^ (weightAlpha η j / 3) *
                  lLog V ^ (stepLog j) * E * (Pset.card : ℝ) := by
              dsimp only [lam, S_L1]
              have hm_ne : mStar 3 E j ≠ 0 := hm_j_pos.ne'
              field_simp [hm_ne]
            rw [hlam_S]
            have hV_ge1_a : 1 ≤ V ^ (weightAlpha η j / 3) := by
              rw [← Real.rpow_zero V]
              exact Real.rpow_le_rpow_of_exponent_le hV1
                (div_nonneg (weightAlpha_nonneg hη_pos j) (by norm_num))
            have hl_ge1 : 1 ≤ lLog V ^ (stepLog j) := by
              rw [← Real.rpow_zero (lLog V)]
              exact Real.rpow_le_rpow_of_exponent_le hlLogV (hstepLog_nonneg j)
            have hV12_le1 : 1 / V ^ (12 : ℕ) ≤ 1 :=
              div_le_one_of_le₀ (one_le_pow₀ hV1) (by positivity)
            have htailE : (1 / V ^ (12 : ℕ)) * (Pset.card : ℝ) ≤
                1 * V ^ (weightAlpha η j / 3) * lLog V ^ (stepLog j) * E * (Pset.card : ℝ) := by
              have hprodE : 1 / V ^ (12 : ℕ) ≤
                  1 * V ^ (weightAlpha η j / 3) * lLog V ^ (stepLog j) * E := by
                have h1 : 1 ≤ 1 * V ^ (weightAlpha η j / 3) * lLog V ^ (stepLog j) := by
                  nlinarith only [hV_ge1_a, hl_ge1]
                nlinarith only [h1, hE1, hV12_le1]
              calc
                (1 / V ^ (12 : ℕ)) * (Pset.card : ℝ) ≤
                    (1 * V ^ (weightAlpha η j / 3) * lLog V ^ (stepLog j) * E) *
                      (Pset.card : ℝ) :=
                  mul_le_mul_of_nonneg_right hprodE (Nat.cast_nonneg _)
                _ = 1 * V ^ (weightAlpha η j / 3) * lLog V ^ (stepLog j) * E *
                      (Pset.card : ℝ) := by ring
            have hV_comb : V ^ η * V ^ (weightAlpha η j / 3) =
                V ^ (η + weightAlpha η j / 3) :=
              (Real.rpow_add hV_pos _ _).symm
            have hCV0 : 0 ≤ C_step * V ^ η :=
              mul_nonneg (le_trans zero_le_one hC_step) (Real.rpow_nonneg hV_pos.le _)
            calc
              C_step * V ^ η *
                  (M_const j * V ^ (weightAlpha η j / 3) * lLog V ^ (stepLog j) *
                    E * (Pset.card : ℝ) + (1 / V ^ (12 : ℕ)) * (Pset.card : ℝ)) ≤
                  C_step * V ^ η *
                    (M_const j * V ^ (weightAlpha η j / 3) * lLog V ^ (stepLog j) *
                      E * (Pset.card : ℝ) +
                      1 * V ^ (weightAlpha η j / 3) * lLog V ^ (stepLog j) *
                        E * (Pset.card : ℝ)) :=
                mul_le_mul_of_nonneg_left (add_le_add le_rfl htailE) hCV0
              _ = stepL2 j * (V ^ η * V ^ (weightAlpha η j / 3)) *
                    lLog V ^ (stepLog j) * E * (Pset.card : ℝ) := by
                dsimp only [stepL2]
                ring
              _ = stepL2 j * V ^ (η + weightAlpha η j / 3) *
                    lLog V ^ (stepLog j) * E * (Pset.card : ℝ) := by rw [hV_comb]
    -- Extract the final `j = k` configuration and verify all 6 required properties of `b`
    obtain ⟨M_fin, W_fin, hM_fin, hW_fin_nonneg, hW_fin_sum, hHer_fin, hL2_fin⟩ :=
      hInd k le_rfl
    let b : Fin (k + 1) → Param 3 → Space 3 → ℂ := fun i => maskProd M_fin i.val
    refine ⟨b, ?_, ?_, ?_, ?_, ?_, ?_⟩
    -- (1) `b 0 P u = 1`
    · intro P u; rfl
    -- (2) `ContDiff ℝ ∞ (b i P)`
    · intro i P
      exact maskProd_contDiff
        (fun r hr => hM_fin r (lt_of_lt_of_le hr (Nat.le_of_lt_succ i.isLt))) P
    -- (3) `‖b i P u‖ ≤ 1`
    · intro i P u
      exact maskProd_norm_le_one
        (fun r hr => hM_fin r (lt_of_lt_of_le hr (Nat.le_of_lt_succ i.isLt))) P u
    -- (4) `‖iteratedFDeriv ℝ j (b i P) u‖ ≤ C_deriv j * D_sc i ^ j`
    · intro j i P u _
      have hi_le : i.val ≤ k := Nat.le_of_lt_succ i.isLt
      have hderiv := maskProd_iteratedFDeriv_le hC_cap hB hV
        (fun r hr => hM_fin r (lt_of_lt_of_le hr hi_le)) j P u
      refine hderiv.trans ?_
      exact mul_le_mul_of_nonneg_right
        (iterDerivConst_mono_left hC_cap j hi_le)
        (pow_nonneg (le_trans zero_le_one (one_le_iterD hV i.val)) j)
    -- (5) Final `L^1` bound on `Z_k`-cubes
    · have hZk_pos : 0 < Z_sc (Fin.last k) :=
        lt_of_lt_of_le zero_lt_one (one_le_iterZ hV k)
      change (∑' idx : CubeIdx3D,
          eLpNorm
            (flattenedWaveSum (Pset.filter (fun P => P ∈ paramCube (Z_sc (Fin.last k)) v idx))
              a (fun t => φ t) (b (Fin.last k)))
            1 (sphereProdMeas 3)) ≤ _
      rw [tsum_l1_eq_sum_activeCubes hZk_pos]
      have hZk_eq : Z_sc (Fin.last k) = iterZ B V k := rfl
      have hbk_eq : b (Fin.last k) = maskProd M_fin k := rfl
      rw [hZk_eq, hbk_eq]
      have hcube_k : ∀ idx ∈ activeCubes (iterZ B V k) v Pset,
          eLpNorm
            (flattenedWaveSum (Pset.filter (fun P => P ∈ paramCube (iterZ B V k) v idx))
              a (fun t => φ t) (maskProd M_fin k))
            1 (sphereProdMeas 3) ≤
          ENNReal.ofReal (pieceB B_base B_step k * lLog V ^ (pieceLogExp p_RS k) *
            (W_fin idx) ^ (1 / (3 : ℝ)) *
            ((Pset.filter (fun P => P ∈ paramCube (iterZ B V k) v idx)).card : ℝ) ^
              (2 / (3 : ℝ))) := by
        intro idx hidx; rw [← hφ_seq_k]; exact hHer_fin idx hidx _ (Finset.Subset.refl _)
      have hnonneg_k : ∀ idx ∈ activeCubes (iterZ B V k) v Pset,
          0 ≤ pieceB B_base B_step k * lLog V ^ (pieceLogExp p_RS k) *
            (W_fin idx) ^ (1 / (3 : ℝ)) *
            ((Pset.filter (fun P => P ∈ paramCube (iterZ B V k) v idx)).card : ℝ) ^
              (2 / (3 : ℝ)) := by
        intro idx _
        have h1 : 0 ≤ pieceB B_base B_step k :=
          le_trans zero_le_one (pieceB_one_le hB_base hB_step k)
        have h2 : 0 ≤ lLog V ^ (pieceLogExp p_RS k) :=
          Real.rpow_nonneg (le_trans zero_le_one hlLogV) _
        have h3 : 0 ≤ (W_fin idx) ^ (1 / (3 : ℝ)) :=
          Real.rpow_nonneg (hW_fin_nonneg idx) _
        have h4 : 0 ≤ ((Pset.filter (fun P => P ∈ paramCube (iterZ B V k) v idx)).card : ℝ) ^
            (2 / (3 : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg _) _
        positivity
      calc
        ∑ idx ∈ activeCubes (iterZ B V k) v Pset,
            eLpNorm
              (flattenedWaveSum (Pset.filter (fun P => P ∈ paramCube (iterZ B V k) v idx))
                a (fun t => φ t) (maskProd M_fin k))
              1 (sphereProdMeas 3) ≤
            ∑ idx ∈ activeCubes (iterZ B V k) v Pset,
              ENNReal.ofReal (pieceB B_base B_step k * lLog V ^ (pieceLogExp p_RS k) *
                (W_fin idx) ^ (1 / (3 : ℝ)) *
                ((Pset.filter (fun P => P ∈ paramCube (iterZ B V k) v idx)).card : ℝ) ^
                  (2 / (3 : ℝ))) :=
          Finset.sum_le_sum hcube_k
        _ = ENNReal.ofReal (∑ idx ∈ activeCubes (iterZ B V k) v Pset,
              (pieceB B_base B_step k * lLog V ^ (pieceLogExp p_RS k) *
                (W_fin idx) ^ (1 / (3 : ℝ)) *
                ((Pset.filter (fun P => P ∈ paramCube (iterZ B V k) v idx)).card : ℝ) ^
                  (2 / (3 : ℝ)))) := by
          rw [ENNReal.ofReal_sum_of_nonneg hnonneg_k]
        _ ≤ ENNReal.ofReal (C_iter * V ^ ε * lLog V ^ C_k * mStar 3 E k * (Pset.card : ℝ)) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hpull : ∑ idx ∈ activeCubes (iterZ B V k) v Pset,
              (pieceB B_base B_step k * lLog V ^ (pieceLogExp p_RS k) *
                (W_fin idx) ^ (1 / (3 : ℝ)) *
                ((Pset.filter (fun P => P ∈ paramCube (iterZ B V k) v idx)).card : ℝ) ^
                  (2 / (3 : ℝ))) =
              (pieceB B_base B_step k * lLog V ^ (pieceLogExp p_RS k)) *
                ∑ idx ∈ activeCubes (iterZ B V k) v Pset,
                  (W_fin idx) ^ (1 / (3 : ℝ)) *
                    ((Pset.filter (fun P => P ∈ paramCube (iterZ B V k) v idx)).card : ℝ) ^
                      (2 / (3 : ℝ)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun idx _ => by ring
          rw [hpull]
          have hhold_fin := holder_finset_three_three_halves (activeCubes (iterZ B V k) v Pset)
            W_fin
            (fun idx => ((Pset.filter (fun P => P ∈ paramCube (iterZ B V k) v idx)).card : ℝ))
            (fun idx _ => hW_fin_nonneg idx)
            (fun _ _ => Nat.cast_nonneg _)
          have hcsum_k : ∑ idx ∈ activeCubes (iterZ B V k) v Pset,
              ((Pset.filter (fun P => P ∈ paramCube (iterZ B V k) v idx)).card : ℝ) =
              (Pset.card : ℝ) := by
            exact_mod_cast sum_card_activeCubes_filter hZk_pos v Pset
          rw [hcsum_k] at hhold_fin
          have hmk_pos : 0 < mStar 3 E k := mStar_three_pos hE1 k
          have hW_fin_rpow : (∑ idx ∈ activeCubes (iterZ B V k) v Pset, W_fin idx) ^
              (1 / (3 : ℝ)) ≤
              (weightK B_base B_step C_step k) ^ (1 / (3 : ℝ)) *
                V ^ (weightAlpha η k / 3) *
                lLog V ^ (weightLogExp p_RS k / 3) *
                mStar 3 E k * (Pset.card : ℝ) ^ (1 / (3 : ℝ)) := by
            have hrp := Real.rpow_le_rpow
              (Finset.sum_nonneg fun idx _ => hW_fin_nonneg idx)
              hW_fin_sum (by norm_num : (0 : ℝ) ≤ 1 / 3)
            refine hrp.trans (le_of_eq ?_)
            have hwK0 : 0 ≤ weightK B_base B_step C_step k :=
              le_trans zero_le_one (weightK_one_le hB_base hB_step hC_step k)
            have hV0 : 0 ≤ V ^ (weightAlpha η k) := Real.rpow_nonneg hV_pos.le _
            have hl0 : 0 ≤ lLog V ^ (weightLogExp p_RS k) :=
              Real.rpow_nonneg (le_trans zero_le_one hlLogV) _
            have hm30 : 0 ≤ (mStar 3 E k) ^ (3 : ℕ) := pow_nonneg hmk_pos.le 3
            have hc0 : 0 ≤ (Pset.card : ℝ) := Nat.cast_nonneg _
            rw [Real.mul_rpow (by positivity) hc0,
              Real.mul_rpow (by positivity) hm30,
              Real.mul_rpow (by positivity) hl0,
              Real.mul_rpow hwK0 hV0,
              cube_rpow_one_third hmk_pos.le,
              ← Real.rpow_mul hV_pos.le,
              ← Real.rpow_mul (le_trans zero_le_one hlLogV)]
            have ha_eq : weightAlpha η k * (1 / (3 : ℝ)) = weightAlpha η k / 3 := by ring
            have hl_eq : weightLogExp p_RS k * (1 / (3 : ℝ)) =
                weightLogExp p_RS k / 3 := by ring
            rw [ha_eq, hl_eq]
          have hpref0 : 0 ≤ pieceB B_base B_step k * lLog V ^ (pieceLogExp p_RS k) := by
            have hpB0 : 0 ≤ pieceB B_base B_step k :=
              le_trans zero_le_one (pieceB_one_le hB_base hB_step k)
            have hl0 : 0 ≤ lLog V ^ (pieceLogExp p_RS k) :=
              Real.rpow_nonneg (le_trans zero_le_one hlLogV) _
            positivity
          have hstep1 :
              (pieceB B_base B_step k * lLog V ^ (pieceLogExp p_RS k)) *
                ∑ idx ∈ activeCubes (iterZ B V k) v Pset,
                  (W_fin idx) ^ (1 / (3 : ℝ)) *
                    ((Pset.filter (fun P => P ∈ paramCube (iterZ B V k) v idx)).card : ℝ) ^
                      (2 / (3 : ℝ)) ≤
              finalL1 * V ^ (weightAlpha η k / 3) *
                lLog V ^ (stepLog k) * mStar 3 E k * (Pset.card : ℝ) := by
            calc
              (pieceB B_base B_step k * lLog V ^ (pieceLogExp p_RS k)) *
                  ∑ idx ∈ activeCubes (iterZ B V k) v Pset,
                    (W_fin idx) ^ (1 / (3 : ℝ)) *
                      ((Pset.filter (fun P => P ∈ paramCube (iterZ B V k) v idx)).card : ℝ) ^
                        (2 / (3 : ℝ)) ≤
                  (pieceB B_base B_step k * lLog V ^ (pieceLogExp p_RS k)) *
                    (((weightK B_base B_step C_step k) ^ (1 / (3 : ℝ)) *
                      V ^ (weightAlpha η k / 3) *
                      lLog V ^ (weightLogExp p_RS k / 3) *
                      mStar 3 E k * (Pset.card : ℝ) ^ (1 / (3 : ℝ))) *
                      (Pset.card : ℝ) ^ (2 / (3 : ℝ))) := by
                refine mul_le_mul_of_nonneg_left ?_ hpref0
                exact hhold_fin.trans (mul_le_mul_of_nonneg_right hW_fin_rpow
                  (Real.rpow_nonneg (Nat.cast_nonneg _) _))
              _ = finalL1 * V ^ (weightAlpha η k / 3) *
                    lLog V ^ (stepLog k) * mStar 3 E k * (Pset.card : ℝ) := by
                dsimp only [finalL1, stepLog]
                have hcard_comb : (Pset.card : ℝ) ^ (1 / (3 : ℝ)) *
                    (Pset.card : ℝ) ^ (2 / (3 : ℝ)) = (Pset.card : ℝ) := by
                  rw [← Real.rpow_add' (Nat.cast_nonneg _) (by norm_num)]
                  have hexp : (1 / (3 : ℝ)) + (2 / (3 : ℝ)) = 1 := by norm_num
                  rw [hexp, Real.rpow_one]
                have hlog_comb : lLog V ^ (pieceLogExp p_RS k) *
                    lLog V ^ (weightLogExp p_RS k / 3) =
                    lLog V ^ (pieceLogExp p_RS k + weightLogExp p_RS k / 3) :=
                  (Real.rpow_add (lt_of_lt_of_le zero_lt_one hlLogV) _ _).symm
                calc
                  (pieceB B_base B_step k * lLog V ^ (pieceLogExp p_RS k)) *
                      (((weightK B_base B_step C_step k) ^ (1 / (3 : ℝ)) *
                        V ^ (weightAlpha η k / 3) *
                        lLog V ^ (weightLogExp p_RS k / 3) *
                        mStar 3 E k * (Pset.card : ℝ) ^ (1 / (3 : ℝ))) *
                        (Pset.card : ℝ) ^ (2 / (3 : ℝ))) =
                      (pieceB B_base B_step k *
                        (weightK B_base B_step C_step k) ^ (1 / (3 : ℝ))) *
                        V ^ (weightAlpha η k / 3) *
                        (lLog V ^ (pieceLogExp p_RS k) *
                          lLog V ^ (weightLogExp p_RS k / 3)) *
                        mStar 3 E k *
                        ((Pset.card : ℝ) ^ (1 / (3 : ℝ)) *
                          (Pset.card : ℝ) ^ (2 / (3 : ℝ))) := by ring
                  _ = _ := by rw [hlog_comb, hcard_comb]
          refine hstep1.trans ?_
          have hC_le : finalL1 ≤ C_iter := by
            dsimp only [C_iter]
            have hsum : 0 ≤ ∑ r ∈ Finset.range k, stepL2 r :=
              Finset.sum_nonneg fun r _ => hstepL2_nonneg r
            linarith
          have hV_le : V ^ (weightAlpha η k / 3) ≤ V ^ ε := by
            refine Real.rpow_le_rpow_of_exponent_le hV1 ?_
            have hwa := weightAlpha_le hη_pos k
            dsimp only [η] at hwa ⊢
            linarith
          have hl_le : lLog V ^ (stepLog k) ≤ lLog V ^ C_k := by
            refine Real.rpow_le_rpow_of_exponent_le hlLogV ?_
            dsimp only [C_k]
            have hsum : 0 ≤ ∑ r ∈ Finset.range k, stepLog r :=
              Finset.sum_nonneg fun r _ => hstepLog_nonneg r
            linarith
          have hprod1 : finalL1 * V ^ (weightAlpha η k / 3) * lLog V ^ (stepLog k) ≤
              C_iter * V ^ ε * lLog V ^ C_k := by
            have h12 : finalL1 * V ^ (weightAlpha η k / 3) ≤ C_iter * V ^ ε :=
              mul_le_mul hC_le hV_le (Real.rpow_nonneg hV_pos.le _) hC_iter_pos.le
            exact mul_le_mul h12 hl_le
              (Real.rpow_nonneg (le_trans zero_le_one hlLogV) _) (by positivity)
          have htail0 : 0 ≤ mStar 3 E k * (Pset.card : ℝ) :=
            mul_nonneg hmk_pos.le (Nat.cast_nonneg _)
          calc
            finalL1 * V ^ (weightAlpha η k / 3) * lLog V ^ (stepLog k) *
                mStar 3 E k * (Pset.card : ℝ) =
                (finalL1 * V ^ (weightAlpha η k / 3) * lLog V ^ (stepLog k)) *
                  (mStar 3 E k * (Pset.card : ℝ)) := by ring
            _ ≤ (C_iter * V ^ ε * lLog V ^ C_k) * (mStar 3 E k * (Pset.card : ℝ)) :=
              mul_le_mul_of_nonneg_right hprod1 htail0
            _ = C_iter * V ^ ε * lLog V ^ C_k * mStar 3 E k * (Pset.card : ℝ) := by ring
    -- (6) `L^2` bounds on `X_{i+1}`-cubes for every `i : Fin k`
    · intro i
      have hi_lt : i.val < k := i.isLt
      have hXi_eq : X_sc i.succ = iterX B V (i.val + 1) := rfl
      have hbc_eq : (fun P u => b i.castSucc P u - b i.succ P u) =
          (fun P u => maskProd M_fin i.val P u - maskProd M_fin (i.val + 1) P u) := rfl
      change (∑' idx : CubeIdx3D,
          (eLpNorm
            (flattenedWaveSum (Pset.filter (fun P => P ∈ paramCube (X_sc i.succ) v idx))
              a (fun t => φ t) (fun P u => b i.castSucc P u - b i.succ P u))
            2 (sphereProdMeas 3)) ^ (2 : ℕ)) ≤ _
      rw [hXi_eq, hbc_eq]
      refine (hL2_fin i.val hi_lt).trans (ENNReal.ofReal_le_ofReal ?_)
      have hi_mem : i.val ∈ Finset.range k := Finset.mem_range.mpr hi_lt
      have hC_le : stepL2 i.val ≤ C_iter := by
        dsimp only [C_iter]
        have h1 : stepL2 i.val ≤ ∑ r ∈ Finset.range k, stepL2 r :=
          Finset.single_le_sum (fun r _ => hstepL2_nonneg r) hi_mem
        linarith
      have hV_le : V ^ (η + weightAlpha η i.val / 3) ≤ V ^ ε := by
        refine Real.rpow_le_rpow_of_exponent_le hV1 ?_
        have hwa := weightAlpha_le hη_pos i.val
        dsimp only [η] at hwa ⊢
        linarith
      have hl_le : lLog V ^ (stepLog i.val) ≤ lLog V ^ C_k := by
        refine Real.rpow_le_rpow_of_exponent_le hlLogV ?_
        dsimp only [C_k]
        have h1 : stepLog i.val ≤ ∑ r ∈ Finset.range k, stepLog r :=
          Finset.single_le_sum (fun r _ => hstepLog_nonneg r) hi_mem
        have hk0 := hstepLog_nonneg k
        linarith
      have hprod1 : stepL2 i.val * V ^ (η + weightAlpha η i.val / 3) *
          lLog V ^ (stepLog i.val) ≤
          C_iter * V ^ ε * lLog V ^ C_k := by
        have h12 : stepL2 i.val * V ^ (η + weightAlpha η i.val / 3) ≤ C_iter * V ^ ε :=
          mul_le_mul hC_le hV_le (Real.rpow_nonneg hV_pos.le _) hC_iter_pos.le
        exact mul_le_mul h12 hl_le
          (Real.rpow_nonneg (le_trans zero_le_one hlLogV) _) (by positivity)
      have htail0 : 0 ≤ E * (Pset.card : ℝ) :=
        mul_nonneg (le_trans zero_le_one hE1) (Nat.cast_nonneg _)
      calc
        stepL2 i.val * V ^ (η + weightAlpha η i.val / 3) *
            lLog V ^ (stepLog i.val) * E * (Pset.card : ℝ) =
            (stepL2 i.val * V ^ (η + weightAlpha η i.val / 3) *
              lLog V ^ (stepLog i.val)) * (E * (Pset.card : ℝ)) := by ring
        _ ≤ (C_iter * V ^ ε * lLog V ^ C_k) * (E * (Pset.card : ℝ)) :=
          mul_le_mul_of_nonneg_right hprod1 htail0
        _ = C_iter * V ^ ε * lLog V ^ C_k * E * (Pset.card : ℝ) := by ring

end

end ZeroLossLocalSmoothing.Proofs
