-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ZeroLossLocalSmoothing.Proofs.Wave2Interfaces
public import ZeroLossLocalSmoothing.Proofs.LocalIteration
public import ZeroLossLocalSmoothing.Proofs.Matching3D
public import ZeroLossLocalSmoothing.Proofs.WideContact3D
public import ZeroLossLocalSmoothing.Proofs.StationaryPhase
public import ZeroLossLocalSmoothing.Proofs.Assembly3DProp63L1
public import ZeroLossLocalSmoothing.Proofs.Assembly3DProp63Op
public import ZeroLossLocalSmoothing.Proofs.Assembly3DProp63Main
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

@[expose] public section

open Finset MeasureTheory Set Classical
open scoped ENNReal ContDiff RealInnerProductSpace FourierTransform

namespace ZeroLossLocalSmoothing.Proofs.Assembly3DProp63Step

open ZeroLossLocalSmoothing.Proofs.Assembly3DProp63Op
  (S_norm_sq S_norm_sq_nonneg S_norm_sq_mono_A S_norm_sq_mono_J
   exists_mollifier_zeta zetaScaled bOmega bOmega_mem_Icc bOmega_lipschitz
   bOmega_le_tail_of_ball_subset one_sub_bOmega_le_tail_of_disjoint
   J_A ω_chart sphere_hemisphere_integral
   M_op Sob_sq H_norm_sq H_norm_sq_eq_Sob_sq Sob_sq_nonneg H_norm_sq_nonneg
   Sob_sq_le_sum_iteratedFDeriv_sq integral_norm_iteratedFDeriv_fourier_sq_le
   integral_norm_sq_fourierInv_3d integral_norm_sq_fourier_3d
   fourierInv_fourier_eq_of_L1_L2 sq_sum_le_card_mul_sum_sq
   fourier_contDiff_and_iteratedFDeriv lem_6_2_multiplier)

noncomputable section

private lemma ePhase_norm (t : ℝ) : ‖ePhase t‖ = 1 := by
  rw [ePhase]
  have hre : (2 * Real.pi * Complex.I * (t : ℂ)).re = 0 := by simp [Complex.mul_re]
  rw [Complex.norm_exp, hre, Real.exp_zero]

private lemma ePhase_add (a b : ℝ) : ePhase (a + b) = ePhase a * ePhase b := by
  simp only [ePhase, Complex.ofReal_add, mul_add, Complex.exp_add]

private lemma ePhase_zero : ePhase 0 = 1 := by simp [ePhase]

private lemma ePhase_neg_mul (t : ℝ) : ePhase (-t) * ePhase t = 1 := by
  rw [← ePhase_add, neg_add_cancel, ePhase_zero]

private lemma continuous_ePhase : Continuous ePhase := by
  unfold ePhase; fun_prop

private lemma integrable_finset_sum' {α ι E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] (s : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x => ∑ i ∈ s, f i x) μ := by
  induction s using Finset.induction_on with
  | empty => simpa using (integrable_zero α E μ)
  | insert a s ha ih =>
    have hfn : (fun x => ∑ i ∈ insert a s, f i x) = f a + fun x => ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [hfn]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_finset_sum' {α ι E : Type*} [TopologicalSpace α] [AddCommMonoid E]
    [TopologicalSpace E] [ContinuousAdd E] (s : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x => ∑ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum' {α ι E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (s : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum' s fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

/-! ### 1. Hemisphere Chart Maps & Exact Phase Identities -/

def toL2 (v : Fin 2 → ℝ) : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm v
def toL3 (v : Fin 3 → ℝ) : Space 3 := (WithLp.equiv 2 (Fin 3 → ℝ)).symm v

/-- Forward chart map `(ρ, w) ↦ (ρ, ω_chart A ρ θ e₁ e₂ w)` on `Space 3`. -/
def chartW (ξ : Space 3) : EuclideanSpace ℝ (Fin 2) := toL2 ![ξ 1, ξ 2]

def chartOmega (A : ℝ) (θ e₁ e₂ : Space 3) (ξ : Space 3) : Space 3 :=
  ω_chart A (ξ 0) θ e₁ e₂ (chartW ξ)

/-- Inverse chart map `(ρ, ω_dir) ↦ (ρ, A ρ ⟨ω_dir, e₁⟩, A ρ ⟨ω_dir, e₂⟩) ∈ Space 3`. -/
def chartXi (A : ℝ) (e₁ e₂ : Space 3) (ρ : ℝ) (ω_dir : Space 3) : Space 3 :=
  toL3 ![ρ, A * ρ * inner ℝ ω_dir e₁, A * ρ * inner ℝ ω_dir e₂]

/-- Center vector `β_{P, θ} = (π_θ(P - P_*), ⟨y - y_*, e₁⟩ / A, ⟨y - y_*, e₂⟩ / A) ∈ Space 3`. -/
def chartBeta (P P_star : Param 3) (A : ℝ) (θ e₁ e₂ : Space 3) : Space 3 :=
  toL3 ![piProj θ (P - P_star),
         inner ℝ (P.1 - P_star.1) e₁ / A,
         inner ℝ (P.1 - P_star.1) e₂ / A]

/-- Quadratic phase remainder `q_{P, θ}(ξ) = ⟨y - y_*, θ⟩ * ρ * (√(1 - ‖w‖² / (A ρ)²) - 1)`. -/
def chartQPhase (P P_star : Param 3) (A : ℝ) (θ : Space 3) (ξ : Space 3) : ℝ :=
  inner ℝ (P.1 - P_star.1) θ * ξ 0 *
    (Real.sqrt (1 - (ξ 1 ^ 2 + ξ 2 ^ 2) / (A * ξ 0) ^ 2) - 1)

/-- Auxiliary smooth chart functions in `(ξ, ε)` with `ε = A⁻¹`. -/
def jHalfAux (p : Space 3 × ℝ) : ℝ :=
  (p.1 0) ^ (-1 : ℤ) * (1 - p.2 ^ 2 * (p.1 1 ^ 2 + p.1 2 ^ 2) / p.1 0 ^ 2) ^ (-(1 / 4 : ℝ))

def jNegHalfAux (p : Space 3 × ℝ) : ℝ :=
  p.1 0 * (1 - p.2 ^ 2 * (p.1 1 ^ 2 + p.1 2 ^ 2) / p.1 0 ^ 2) ^ (1 / 4 : ℝ)

def qAux (p : Space 3 × ℝ) : ℝ :=
  -((p.1 1 ^ 2 + p.1 2 ^ 2) /
    (p.1 0 * (Real.sqrt (1 - p.2 ^ 2 * (p.1 1 ^ 2 + p.1 2 ^ 2) / p.1 0 ^ 2) + 1)))

def radAux (p : Space 3 × ℝ) : ℝ :=
  -((p.1 1 ^ 2 + p.1 2 ^ 2) /
    (p.1 0 ^ 2 * (Real.sqrt (1 - p.2 ^ 2 * (p.1 1 ^ 2 + p.1 2 ^ 2) / p.1 0 ^ 2) + 1)))

lemma chartW_norm_sq (ξ : Space 3) : ‖chartW ξ‖ ^ 2 = ξ 1 ^ 2 + ξ 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [chartW, toL2, Real.norm_eq_abs, sq_abs]

lemma jHalfAux_eq (A : ℝ) (hA : 0 < A) (ξ : Space 3) (hρ : 0 < ξ 0)
    (hdom : (ξ 1 ^ 2 + ξ 2 ^ 2) / (A * ξ 0) ^ 2 < 1) :
    jHalfAux (ξ, A⁻¹) = (J_A A (ξ 0) (chartW ξ)) ^ (1 / 2 : ℝ) := by
  have h1pos : 0 < 1 - (ξ 1 ^ 2 + ξ 2 ^ 2) / (A * ξ 0) ^ 2 := by linarith
  have hrew : (A⁻¹) ^ 2 * (ξ 1 ^ 2 + ξ 2 ^ 2) / ξ 0 ^ 2 = (ξ 1 ^ 2 + ξ 2 ^ 2) / (A * ξ 0) ^ 2 := by
    field_simp [hA.ne', hρ.ne']
  unfold jHalfAux J_A
  rw [chartW_norm_sq, hrew, Real.mul_rpow (zpow_nonneg hρ.le _) (Real.rpow_nonneg h1pos.le _),
    ← Real.rpow_intCast (ξ 0) (-2), ← Real.rpow_mul hρ.le, ← Real.rpow_mul h1pos.le,
    ← Real.rpow_intCast (ξ 0) (-1)]
  congr 1 <;> congr 1 <;> norm_num

lemma jNegHalfAux_eq (A : ℝ) (hA : 0 < A) (ξ : Space 3) (hρ : 0 < ξ 0)
    (hdom : (ξ 1 ^ 2 + ξ 2 ^ 2) / (A * ξ 0) ^ 2 < 1) :
    jNegHalfAux (ξ, A⁻¹) = (J_A A (ξ 0) (chartW ξ)) ^ (-(1 / 2 : ℝ)) := by
  have h1pos : 0 < 1 - (ξ 1 ^ 2 + ξ 2 ^ 2) / (A * ξ 0) ^ 2 := by linarith
  have hrew : (A⁻¹) ^ 2 * (ξ 1 ^ 2 + ξ 2 ^ 2) / ξ 0 ^ 2 = (ξ 1 ^ 2 + ξ 2 ^ 2) / (A * ξ 0) ^ 2 := by
    field_simp [hA.ne', hρ.ne']
  unfold jNegHalfAux J_A
  rw [chartW_norm_sq, hrew, Real.mul_rpow (zpow_nonneg hρ.le _) (Real.rpow_nonneg h1pos.le _),
    ← Real.rpow_intCast (ξ 0) (-2), ← Real.rpow_mul hρ.le, ← Real.rpow_mul h1pos.le]
  have h1 : ((-2 : ℤ) : ℝ) * -(1 / 2 : ℝ) = 1 := by norm_num
  have h2 : -(1 / 2 : ℝ) * -(1 / 2 : ℝ) = 1 / 4 := by norm_num
  rw [h1, h2, Real.rpow_one]

lemma jHalf_mul_jNegHalf (A : ℝ) (hA : 0 < A) (ξ : Space 3) (hρ : 0 < ξ 0)
    (hdom : (ξ 1 ^ 2 + ξ 2 ^ 2) / (A * ξ 0) ^ 2 < 1) :
    jHalfAux (ξ, A⁻¹) * jNegHalfAux (ξ, A⁻¹) = 1 := by
  have h1pos : 0 < 1 - (A⁻¹) ^ 2 * (ξ 1 ^ 2 + ξ 2 ^ 2) / ξ 0 ^ 2 := by
    have hrew : (A⁻¹) ^ 2 * (ξ 1 ^ 2 + ξ 2 ^ 2) / ξ 0 ^ 2 = (ξ 1 ^ 2 + ξ 2 ^ 2) / (A * ξ 0) ^ 2 := by
      field_simp [hA.ne', hρ.ne']
    linarith
  unfold jHalfAux jNegHalfAux
  rw [zpow_neg_one]
  calc (ξ 0)⁻¹ * (1 - (A⁻¹) ^ 2 * (ξ 1 ^ 2 + ξ 2 ^ 2) / ξ 0 ^ 2) ^ (-(1 / 4 : ℝ)) *
        (ξ 0 * (1 - (A⁻¹) ^ 2 * (ξ 1 ^ 2 + ξ 2 ^ 2) / ξ 0 ^ 2) ^ (1 / 4 : ℝ))
      = ((ξ 0)⁻¹ * ξ 0) * ((1 - (A⁻¹) ^ 2 * (ξ 1 ^ 2 + ξ 2 ^ 2) / ξ 0 ^ 2) ^ (-(1 / 4 : ℝ)) *
          (1 - (A⁻¹) ^ 2 * (ξ 1 ^ 2 + ξ 2 ^ 2) / ξ 0 ^ 2) ^ (1 / 4 : ℝ)) := by ring
    _ = 1 * 1 := by
        rw [inv_mul_cancel₀ hρ.ne', ← Real.rpow_add h1pos, neg_add_cancel, Real.rpow_zero]
    _ = 1 := one_mul 1

lemma chartQPhase_eq_qAux (P P_star : Param 3) (A : ℝ) (hA : 0 < A) (θ ξ : Space 3) (hρ : 0 < ξ 0)
    (hdom : (ξ 1 ^ 2 + ξ 2 ^ 2) / (A * ξ 0) ^ 2 ≤ 1) :
    chartQPhase P P_star A θ ξ = (inner ℝ (P.1 - P_star.1) θ / A ^ 2) * qAux (ξ, A⁻¹) := by
  have hrew : (A⁻¹) ^ 2 * (ξ 1 ^ 2 + ξ 2 ^ 2) / ξ 0 ^ 2 = (ξ 1 ^ 2 + ξ 2 ^ 2) / (A * ξ 0) ^ 2 := by
    field_simp [hA.ne', hρ.ne']
  set t : ℝ := (ξ 1 ^ 2 + ξ 2 ^ 2) / (A * ξ 0) ^ 2
  have ht1 : 0 ≤ 1 - t := by linarith
  have hden_pos : 0 < Real.sqrt (1 - t) + 1 := by linarith [Real.sqrt_nonneg (1 - t)]
  have hrat : Real.sqrt (1 - t) - 1 = -t / (Real.sqrt (1 - t) + 1) := by
    rw [eq_div_iff hden_pos.ne']
    have hsq : Real.sqrt (1 - t) ^ 2 = 1 - t := Real.sq_sqrt ht1
    nlinarith
  unfold chartQPhase qAux
  rw [hrew]
  change inner ℝ (P.1 - P_star.1) θ * ξ 0 * (Real.sqrt (1 - t) - 1) =
    inner ℝ (P.1 - P_star.1) θ / A ^ 2 * -((ξ 1 ^ 2 + ξ 2 ^ 2) / (ξ 0 * (Real.sqrt (1 - t) + 1)))
  rw [hrat]
  dsimp [t]
  field_simp [hA.ne', hρ.ne', hden_pos.ne']

lemma chartOmega_eq_radAux (A : ℝ) (hA : 0 < A) (θ e₁ e₂ ξ : Space 3) (hρ : 0 < ξ 0)
    (hdom : (ξ 1 ^ 2 + ξ 2 ^ 2) / (A * ξ 0) ^ 2 ≤ 1) :
    chartOmega A θ e₁ e₂ ξ =
      θ + A⁻¹ • ((A⁻¹ * radAux (ξ, A⁻¹)) • θ + (ξ 1 / ξ 0) • e₁ + (ξ 2 / ξ 0) • e₂) := by
  have hrew : (A⁻¹) ^ 2 * (ξ 1 ^ 2 + ξ 2 ^ 2) / ξ 0 ^ 2 = (ξ 1 ^ 2 + ξ 2 ^ 2) / (A * ξ 0) ^ 2 := by
    field_simp [hA.ne', hρ.ne']
  set t : ℝ := (ξ 1 ^ 2 + ξ 2 ^ 2) / (A * ξ 0) ^ 2
  have ht1 : 0 ≤ 1 - t := by linarith
  have hden_pos : 0 < Real.sqrt (1 - t) + 1 := by linarith [Real.sqrt_nonneg (1 - t)]
  have hrat : Real.sqrt (1 - t) = 1 + A⁻¹ * (A⁻¹ * radAux (ξ, A⁻¹)) := by
    unfold radAux
    rw [hrew]
    change Real.sqrt (1 - t) = 1 + A⁻¹ * (A⁻¹ * -((ξ 1 ^ 2 + ξ 2 ^ 2) / (ξ 0 ^ 2 * (Real.sqrt (1 - t) + 1))))
    have h1 : Real.sqrt (1 - t) - 1 = -t / (Real.sqrt (1 - t) + 1) := by
      rw [eq_div_iff hden_pos.ne']
      have hsq : Real.sqrt (1 - t) ^ 2 = 1 - t := Real.sq_sqrt ht1
      nlinarith
    have h2 : -t / (Real.sqrt (1 - t) + 1) =
        A⁻¹ * (A⁻¹ * -((ξ 1 ^ 2 + ξ 2 ^ 2) / (ξ 0 ^ 2 * (Real.sqrt (1 - t) + 1)))) := by
      dsimp [t]; field_simp [hA.ne', hρ.ne', hden_pos.ne']
    linarith
  unfold chartOmega ω_chart
  rw [chartW_norm_sq]
  change Real.sqrt (1 - t) • θ + (A * ξ 0)⁻¹ • (ξ 1 • e₁ + ξ 2 • e₂) = _
  rw [hrat, add_smul, one_smul]
  simp only [smul_add, smul_smul]
  have hc1 : (A * ξ 0)⁻¹ * ξ 1 = A⁻¹ * (ξ 1 / ξ 0) := by field_simp [hA.ne', hρ.ne']
  have hc2 : (A * ξ 0)⁻¹ * ξ 2 = A⁻¹ * (ξ 2 / ξ 0) := by field_simp [hA.ne', hρ.ne']
  rw [hc1, hc2]; abel

lemma chart_phase_identity (P P_star : Param 3) (A : ℝ) (hA : 0 < A)
    (θ e₁ e₂ : Space 3)
    (h12 : inner ℝ e₁ e₂ = 0) (h1θ : inner ℝ e₁ θ = 0) (h2θ : inner ℝ e₂ θ = 0)
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (hθ : ‖θ‖ = 1)
    (hframe : ∀ v : Space 3, v = (inner ℝ v e₁) • e₁ + (inner ℝ v e₂) • e₂ + (inner ℝ v θ) • θ)
    (ξ : Space 3) (hρ : 0 < ξ 0) :
    ξ 0 * piProj (chartOmega A θ e₁ e₂ ξ) (P - P_star) =
      inner ℝ ξ (chartBeta P P_star A θ e₁ e₂) + chartQPhase P P_star A θ ξ := by
  have h1 : inner ℝ (P.1 - P_star.1) (chartOmega A θ e₁ e₂ ξ) =
      Real.sqrt (1 - (ξ 1 ^ 2 + ξ 2 ^ 2) / (A * ξ 0) ^ 2) * inner ℝ (P.1 - P_star.1) θ +
      (A * ξ 0)⁻¹ * (ξ 1 * inner ℝ (P.1 - P_star.1) e₁ + ξ 2 * inner ℝ (P.1 - P_star.1) e₂) := by
    unfold chartOmega ω_chart
    rw [chartW_norm_sq, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      inner_add_right, real_inner_smul_right, real_inner_smul_right]
    simp [chartW, toL2]
  have h2 : inner ℝ ξ (chartBeta P P_star A θ e₁ e₂) =
      ξ 0 * piProj θ (P - P_star) +
      ξ 1 * (inner ℝ (P.1 - P_star.1) e₁ / A) +
      ξ 2 * (inner ℝ (P.1 - P_star.1) e₂ / A) := by
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp [chartBeta, toL3, mul_comm]
  unfold piProj chartQPhase
  simp only [Prod.fst_sub, Prod.snd_sub]
  rw [h1, h2]
  unfold piProj
  simp only [Prod.fst_sub, Prod.snd_sub]
  field_simp [hA.ne', hρ.ne']
  ring

lemma chartOmega_mem_sphere (A : ℝ) (hA : 0 < A) (θ e₁ e₂ : Space 3)
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (hθ : ‖θ‖ = 1)
    (h12 : inner ℝ e₁ e₂ = 0) (h1θ : inner ℝ e₁ θ = 0) (h2θ : inner ℝ e₂ θ = 0)
    (ξ : Space 3) (hρ : 0 < ξ 0) (hdom : (ξ 1 ^ 2 + ξ 2 ^ 2) / (A * ξ 0) ^ 2 ≤ 1) :
    chartOmega A θ e₁ e₂ ξ ∈ unitSphere 3 := by
  have h21 : inner ℝ e₂ e₁ = 0 := by rw [real_inner_comm]; exact h12
  have hθ1 : inner ℝ θ e₁ = 0 := by rw [real_inner_comm]; exact h1θ
  have hθ2 : inner ℝ θ e₂ = 0 := by rw [real_inner_comm]; exact h2θ
  have hsq : ‖chartOmega A θ e₁ e₂ ξ‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq]
    unfold chartOmega ω_chart
    rw [chartW_norm_sq]
    have ht : 0 ≤ 1 - (ξ 1 ^ 2 + ξ 2 ^ 2) / (A * ξ 0) ^ 2 := by linarith
    have hw0 : chartW ξ 0 = ξ 1 := rfl
    have hw1 : chartW ξ 1 = ξ 2 := rfl
    rw [hw0, hw1]
    have htang : ‖ξ 1 • e₁ + ξ 2 • e₂‖ ^ 2 = ξ 1 ^ 2 + ξ 2 ^ 2 := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_self_eq_norm_sq, h12, h21, norm_smul, Real.norm_eq_abs, he₁, he₂, mul_one, sq_abs]
      ring
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, h1θ, h2θ, hθ1, hθ2, norm_smul, Real.norm_eq_abs, hθ,
      mul_one, mul_pow, sq_abs, htang]
    rw [← mul_pow, Real.sq_sqrt ht]
    field_simp [hA.ne', hρ.ne']; ring
  rw [unitSphere, Metric.mem_sphere, dist_zero_right]
  nlinarith [norm_nonneg (chartOmega A θ e₁ e₂ ξ)]

lemma chartOmega_chartXi_cancel (A : ℝ) (hA : 0 < A) (θ e₁ e₂ : Space 3)
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (hθ : ‖θ‖ = 1)
    (h12 : inner ℝ e₁ e₂ = 0) (h1θ : inner ℝ e₁ θ = 0) (h2θ : inner ℝ e₂ θ = 0)
    (hframe : ∀ v : Space 3, v = (inner ℝ v e₁) • e₁ + (inner ℝ v e₂) • e₂ + (inner ℝ v θ) • θ)
    (ρ : ℝ) (hρ : 0 < ρ) (ω_dir : Space 3) (hω : ω_dir ∈ unitSphere 3) (hpos : 0 ≤ inner ℝ ω_dir θ) :
    chartOmega A θ e₁ e₂ (chartXi A e₁ e₂ ρ ω_dir) = ω_dir := by
  have hω1 : ‖ω_dir‖ = 1 := mem_sphere_zero_iff_norm.1 hω
  have h21 : inner ℝ e₂ e₁ = 0 := by rw [real_inner_comm]; exact h12
  have hθ1 : inner ℝ θ e₁ = 0 := by rw [real_inner_comm]; exact h1θ
  have hθ2 : inner ℝ θ e₂ = 0 := by rw [real_inner_comm]; exact h2θ
  have hpyth : (inner ℝ ω_dir e₁) ^ 2 + (inner ℝ ω_dir e₂) ^ 2 + (inner ℝ ω_dir θ) ^ 2 = 1 := by
    have h1 := congr_arg (fun v : Space 3 => ‖v‖ ^ 2) (hframe ω_dir)
    rw [hω1, one_pow] at h1
    rw [← real_inner_self_eq_norm_sq] at h1
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, h12, h21, h1θ, h2θ, hθ1, hθ2,
      norm_smul, Real.norm_eq_abs, he₁, he₂, hθ, mul_one, sq_abs] at h1
    linarith
  have hxi0 : (chartXi A e₁ e₂ ρ ω_dir) 0 = ρ := rfl
  have hxi1 : (chartXi A e₁ e₂ ρ ω_dir) 1 = A * ρ * inner ℝ ω_dir e₁ := rfl
  have hxi2 : (chartXi A e₁ e₂ ρ ω_dir) 2 = A * ρ * inner ℝ ω_dir e₂ := rfl
  unfold chartOmega ω_chart
  rw [chartW_norm_sq, hxi0, hxi1, hxi2]
  have hsub : 1 - ((A * ρ * inner ℝ ω_dir e₁) ^ 2 + (A * ρ * inner ℝ ω_dir e₂) ^ 2) / (A * ρ) ^ 2 =
      (inner ℝ ω_dir θ) ^ 2 := by
    have hAρ : (A * ρ) ^ 2 ≠ 0 := pow_ne_zero 2 (mul_pos hA hρ).ne'
    field_simp [hAρ]; nlinarith
  rw [hsub, Real.sqrt_sq hpos]
  have hw0 : chartW (chartXi A e₁ e₂ ρ ω_dir) 0 = A * ρ * inner ℝ ω_dir e₁ := rfl
  have hw1 : chartW (chartXi A e₁ e₂ ρ ω_dir) 1 = A * ρ * inner ℝ ω_dir e₂ := rfl
  rw [hw0, hw1, smul_add, smul_smul, smul_smul]
  have hc1 : (A * ρ)⁻¹ * (A * ρ * inner ℝ ω_dir e₁) = inner ℝ ω_dir e₁ := by field_simp [hA.ne', hρ.ne']
  have hc2 : (A * ρ)⁻¹ * (A * ρ * inner ℝ ω_dir e₂) = inner ℝ ω_dir e₂ := by field_simp [hA.ne', hρ.ne']
  rw [hc1, hc2]
  have hf := hframe ω_dir
  conv_rhs => rw [hf]
  abel

lemma chartXi_chartOmega_cancel (A : ℝ) (hA : 0 < A) (θ e₁ e₂ : Space 3)
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (hθ : ‖θ‖ = 1)
    (h12 : inner ℝ e₁ e₂ = 0) (h1θ : inner ℝ e₁ θ = 0) (h2θ : inner ℝ e₂ θ = 0)
    (ξ : Space 3) (hρ : 0 < ξ 0) :
    chartXi A e₁ e₂ (ξ 0) (chartOmega A θ e₁ e₂ ξ) = ξ := by
  have h21 : inner ℝ e₂ e₁ = 0 := by rw [real_inner_comm]; exact h12
  have hθ1 : inner ℝ θ e₁ = 0 := by rw [real_inner_comm]; exact h1θ
  have hθ2 : inner ℝ θ e₂ = 0 := by rw [real_inner_comm]; exact h2θ
  have hw0 : chartW ξ 0 = ξ 1 := rfl
  have hw1 : chartW ξ 1 = ξ 2 := rfl
  have hi1 : inner ℝ (chartOmega A θ e₁ e₂ ξ) e₁ = (A * ξ 0)⁻¹ * ξ 1 := by
    unfold chartOmega ω_chart
    rw [hw0, hw1]
    simp only [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hθ1, h21, he₁]
    ring
  have hi2 : inner ℝ (chartOmega A θ e₁ e₂ ξ) e₂ = (A * ξ 0)⁻¹ * ξ 2 := by
    unfold chartOmega ω_chart
    rw [hw0, hw1]
    simp only [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hθ2, h12, he₂]
    ring
  ext i
  fin_cases i
  · rfl
  · change A * ξ 0 * inner ℝ (chartOmega A θ e₁ e₂ ξ) e₁ = ξ 1
    rw [hi1]; field_simp [hA.ne', hρ.ne']
  · change A * ξ 0 * inner ℝ (chartOmega A θ e₁ e₂ ξ) e₂ = ξ 2
    rw [hi2]; field_simp [hA.ne', hρ.ne']

lemma chartXi_in_cone_of_cap (A : ℝ) (hA : 20 ≤ A) (θ e₁ e₂ : Space 3)
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (hθ : ‖θ‖ = 1)
    (h1θ : inner ℝ e₁ θ = 0) (h2θ : inner ℝ e₂ θ = 0)
    (h12 : inner ℝ e₁ e₂ = 0)
    (ρ : ℝ) (hρ : 0 < ρ) (ω_dir : Space 3) (hω : ω_dir ∈ unitSphere 3) (hcap : ‖ω_dir - θ‖ ≤ 3 / A) :
    0 < inner ℝ ω_dir θ ∧
    (chartXi A e₁ e₂ ρ ω_dir 1) ^ 2 + (chartXi A e₁ e₂ ρ ω_dir 2) ^ 2 ≤ (3 * ρ) ^ 2 := by
  have hω1 : ‖ω_dir‖ = 1 := mem_sphere_zero_iff_norm.1 hω
  have h21 : inner ℝ e₂ e₁ = 0 := by rw [real_inner_comm]; exact h12
  have hθ1 : inner ℝ θ e₁ = 0 := by rw [real_inner_comm]; exact h1θ
  have hθ2 : inner ℝ θ e₂ = 0 := by rw [real_inner_comm]; exact h2θ
  have hdist_sq : ‖ω_dir - θ‖ ^ 2 = 2 * (1 - inner ℝ ω_dir θ) := by
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hω1, hθ, real_inner_comm θ ω_dir]
    ring
  have hA_pos : 0 < A := by linarith
  have hpos : 0 < inner ℝ ω_dir θ := by
    have hle : ‖ω_dir - θ‖ ^ 2 ≤ (3 / 20 : ℝ) ^ 2 := by
      have h1 : 3 / A ≤ 3 / 20 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hA
      exact pow_le_pow_left₀ (norm_nonneg _) (hcap.trans h1) 2
    linarith
  refine ⟨hpos, ?_⟩
  have hproj : (inner ℝ ω_dir e₁) ^ 2 + (inner ℝ ω_dir e₂) ^ 2 ≤ ‖ω_dir - θ‖ ^ 2 := by
    have he1_eq : inner ℝ ω_dir e₁ = inner ℝ (ω_dir - θ) e₁ := by rw [inner_sub_left, hθ1, sub_zero]
    have he2_eq : inner ℝ ω_dir e₂ = inner ℝ (ω_dir - θ) e₂ := by rw [inner_sub_left, hθ2, sub_zero]
    rw [he1_eq, he2_eq]
    set u := ω_dir - θ
    have hnn : 0 ≤ ‖u - (inner ℝ u e₁) • e₁ - (inner ℝ u e₂) • e₂‖ ^ 2 := sq_nonneg _
    rw [← real_inner_self_eq_norm_sq] at hnn
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, h12, h21, norm_smul, Real.norm_eq_abs, he₁, he₂, mul_one, sq_abs,
      real_inner_comm u e₁, real_inner_comm u e₂] at hnn
    nlinarith
  change (A * ρ * inner ℝ ω_dir e₁) ^ 2 + (A * ρ * inner ℝ ω_dir e₂) ^ 2 ≤ (3 * ρ) ^ 2
  have hsq : (A * ρ * inner ℝ ω_dir e₁) ^ 2 + (A * ρ * inner ℝ ω_dir e₂) ^ 2 =
      (A * ρ) ^ 2 * ((inner ℝ ω_dir e₁) ^ 2 + (inner ℝ ω_dir e₂) ^ 2) := by ring
  rw [hsq]
  have hcap2 : ‖ω_dir - θ‖ ^ 2 ≤ (3 / A) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hcap 2
  calc (A * ρ) ^ 2 * ((inner ℝ ω_dir e₁) ^ 2 + (inner ℝ ω_dir e₂) ^ 2)
      ≤ (A * ρ) ^ 2 * (3 / A) ^ 2 := mul_le_mul_of_nonneg_left (hproj.trans hcap2) (sq_nonneg _)
    _ = (3 * ρ) ^ 2 := by field_simp [hA_pos.ne']

/-! ### 2. Uniform Compactness Bounds for Chart Auxiliary Functions -/

/-- Uniform derivative bounds for `jHalfAux`, `jNegHalfAux`, `qAux`, `radAux`, and `ξ ↦ ξ_j / ξ_0`
for ALL orders `k ≤ N`, ALL `A ≥ 20`, and ALL `ξ` in the compact cone
`ξ 0 ∈ [c₀/4, 2 C₀ + 2]` and `ξ 1² + ξ 2² ≤ (3 ξ 0)²`. -/
lemma exists_chart_geom_bounds (c₀ C₀ : ℝ) (hc₀ : 0 < c₀) (hc₀C₀ : c₀ < C₀) (N : ℕ) :
    ∃ C_g : ℝ, 1 ≤ C_g ∧
      ∀ (A : ℝ), 20 ≤ A →
        ∀ (ξ : Space 3), ξ 0 ∈ Icc (c₀ / 4) (2 * C₀ + 2) → ξ 1 ^ 2 + ξ 2 ^ 2 ≤ (3 * ξ 0) ^ 2 →
          ∀ k ≤ N,
            ‖iteratedFDeriv ℝ k (fun x : Space 3 => jHalfAux (x, A⁻¹)) ξ‖ ≤ C_g ∧
            ‖iteratedFDeriv ℝ k (fun x : Space 3 => jNegHalfAux (x, A⁻¹)) ξ‖ ≤ C_g ∧
            ‖iteratedFDeriv ℝ k (fun x : Space 3 => qAux (x, A⁻¹)) ξ‖ ≤ C_g ∧
            ‖iteratedFDeriv ℝ k (fun x : Space 3 => radAux (x, A⁻¹)) ξ‖ ≤ C_g ∧
            ‖iteratedFDeriv ℝ k (fun x : Space 3 => x 1 / x 0) ξ‖ ≤ C_g ∧
            ‖iteratedFDeriv ℝ k (fun x : Space 3 => x 2 / x 0) ξ‖ ≤ C_g := by
  let W_dom : Set (Space 3 × ℝ) :=
    {p : Space 3 × ℝ | 0 < p.1 0 ∧ p.2 ^ 2 * (p.1 1 ^ 2 + p.1 2 ^ 2) < (1 / 2 : ℝ) * p.1 0 ^ 2}
  have hW_open : IsOpen W_dom :=
    (isOpen_lt continuous_const ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0).comp continuous_fst)).inter
      (isOpen_lt ((continuous_snd.pow 2).mul
          (((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 1).comp continuous_fst).pow 2 |>.add
           (((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2).comp continuous_fst).pow 2)))
        (continuous_const.mul (((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0).comp continuous_fst).pow 2)))
  let K_dom : Set (Space 3 × ℝ) :=
    {p : Space 3 × ℝ | p.1 0 ∈ Icc (c₀ / 4) (2 * C₀ + 2) ∧
      p.1 1 ^ 2 + p.1 2 ^ 2 ≤ (3 * p.1 0) ^ 2 ∧ p.2 ∈ Icc (0 : ℝ) (1 / 20)}
  have hK_sub : K_dom ⊆ W_dom := by
    intro p hp
    have hρ : 0 < p.1 0 := by linarith [hp.1.1]
    have hε : p.2 ^ 2 ≤ (1 / 20 : ℝ) ^ 2 := by
      exact pow_le_pow_left₀ hp.2.2.1 hp.2.2.2 2
    refine ⟨hρ, ?_⟩
    calc p.2 ^ 2 * (p.1 1 ^ 2 + p.1 2 ^ 2)
        ≤ (1 / 20 : ℝ) ^ 2 * (3 * p.1 0) ^ 2 :=
          mul_le_mul hε hp.2.1 (by positivity) (by positivity)
      _ < (1 / 2 : ℝ) * p.1 0 ^ 2 := by nlinarith [sq_pos_of_pos hρ]
  have hK_compact : IsCompact K_dom := by
    let R_box : ℝ := 4 * (2 * C₀ + 2)
    have hbox : IsCompact (Metric.closedBall (0 : Space 3) R_box ×ˢ Icc (0 : ℝ) (1 / 20)) :=
      (isCompact_closedBall (0 : Space 3) R_box).prod isCompact_Icc
    have hclosed : IsClosed K_dom := by
      have h1 : IsClosed {p : Space 3 × ℝ | p.1 0 ∈ Icc (c₀ / 4) (2 * C₀ + 2)} :=
        isClosed_Icc.preimage ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0).comp continuous_fst)
      have h2 : IsClosed {p : Space 3 × ℝ | p.1 1 ^ 2 + p.1 2 ^ 2 ≤ (3 * p.1 0) ^ 2} :=
        isClosed_le
          ((((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 1).comp continuous_fst).pow 2).add
            (((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2).comp continuous_fst).pow 2))
          ((continuous_const.mul ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0).comp continuous_fst)).pow 2)
      have h3 : IsClosed {p : Space 3 × ℝ | p.2 ∈ Icc (0 : ℝ) (1 / 20)} :=
        isClosed_Icc.preimage continuous_snd
      exact h1.inter (h2.inter h3)
    refine hbox.of_isClosed_subset hclosed fun p hp => ⟨?_, hp.2.2⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖p.1‖ ^ 2 ≤ R_box ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp only [Real.norm_eq_abs, sq_abs]
      have h0 : p.1 0 ≤ 2 * C₀ + 2 := hp.1.2
      have h0nn : 0 ≤ p.1 0 := by linarith [hp.1.1]
      dsimp [R_box]; nlinarith [hp.2.1]
    exact le_of_sq_le_sq hsq (by dsimp [R_box]; linarith)
  -- Helper: smooth coordinate projections on `Space 3 × ℝ`
  have hcd_x0 : ContDiff ℝ (∞ : WithTop ℕ∞) (fun p : Space 3 × ℝ => p.1 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.comp contDiff_fst
  have hcd_x1 : ContDiff ℝ (∞ : WithTop ℕ∞) (fun p : Space 3 × ℝ => p.1 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.comp contDiff_fst
  have hcd_x2 : ContDiff ℝ (∞ : WithTop ℕ∞) (fun p : Space 3 × ℝ => p.1 2) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.comp contDiff_fst
  have hcd_w2 : ContDiff ℝ (∞ : WithTop ℕ∞) (fun p : Space 3 × ℝ => p.1 1 ^ 2 + p.1 2 ^ 2) :=
    (hcd_x1.pow 2).add (hcd_x2.pow 2)
  have hcd_rad : ContDiffOn ℝ (∞ : WithTop ℕ∞)
      (fun p : Space 3 × ℝ => 1 - p.2 ^ 2 * (p.1 1 ^ 2 + p.1 2 ^ 2) / p.1 0 ^ 2) W_dom :=
    contDiffOn_const.sub (((contDiff_snd.pow 2).mul hcd_w2).contDiffOn.div
      (hcd_x0.pow 2).contDiffOn fun p hp => pow_ne_zero 2 hp.1.ne')
  have hrad_pos : ∀ p ∈ W_dom, 0 < 1 - p.2 ^ 2 * (p.1 1 ^ 2 + p.1 2 ^ 2) / p.1 0 ^ 2 := fun p hp => by
    have hdiv : p.2 ^ 2 * (p.1 1 ^ 2 + p.1 2 ^ 2) / p.1 0 ^ 2 < 1 / 2 := by
      rw [div_lt_iff₀ (sq_pos_of_pos hp.1)]; exact hp.2
    linarith
  have hcd_jH : ContDiffOn ℝ (∞ : WithTop ℕ∞) jHalfAux W_dom := by
    have heq : Set.EqOn jHalfAux (fun p : Space 3 × ℝ =>
        (p.1 0)⁻¹ * (1 - p.2 ^ 2 * (p.1 1 ^ 2 + p.1 2 ^ 2) / p.1 0 ^ 2) ^ (-(1 / 4 : ℝ))) W_dom := by
      intro p _; simp [jHalfAux]
    exact (((hcd_x0.contDiffOn (s := W_dom)).inv fun p hp => hp.1.ne').mul
      (hcd_rad.rpow_const_of_ne fun p hp => (hrad_pos p hp).ne')).congr heq
  have hcd_jNH : ContDiffOn ℝ (∞ : WithTop ℕ∞) jNegHalfAux W_dom :=
    hcd_x0.contDiffOn.mul (hcd_rad.rpow_const_of_ne fun p hp => (hrad_pos p hp).ne')
  have hcd_sqrt1 : ContDiffOn ℝ (∞ : WithTop ℕ∞)
      (fun p : Space 3 × ℝ => Real.sqrt (1 - p.2 ^ 2 * (p.1 1 ^ 2 + p.1 2 ^ 2) / p.1 0 ^ 2) + 1) W_dom :=
    (hcd_rad.sqrt fun p hp => (hrad_pos p hp).ne').add contDiffOn_const
  have hcd_q : ContDiffOn ℝ (∞ : WithTop ℕ∞) qAux W_dom :=
    (hcd_w2.contDiffOn.div (hcd_x0.contDiffOn.mul hcd_sqrt1) fun p hp =>
      mul_ne_zero hp.1.ne' (by linarith [Real.sqrt_nonneg (1 - p.2 ^ 2 * (p.1 1 ^ 2 + p.1 2 ^ 2) / p.1 0 ^ 2)])).neg
  have hcd_r : ContDiffOn ℝ (∞ : WithTop ℕ∞) radAux W_dom :=
    (hcd_w2.contDiffOn.div ((hcd_x0.pow 2).contDiffOn.mul hcd_sqrt1) fun p hp =>
      mul_ne_zero (pow_ne_zero 2 hp.1.ne') (by linarith [Real.sqrt_nonneg (1 - p.2 ^ 2 * (p.1 1 ^ 2 + p.1 2 ^ 2) / p.1 0 ^ 2)])).neg
  have hcd_t1 : ContDiffOn ℝ (∞ : WithTop ℕ∞) (fun p : Space 3 × ℝ => p.1 1 / p.1 0) W_dom :=
    hcd_x1.contDiffOn.div hcd_x0.contDiffOn fun p hp => hp.1.ne'
  have hcd_t2 : ContDiffOn ℝ (∞ : WithTop ℕ∞) (fun p : Space 3 × ℝ => p.1 2 / p.1 0) W_dom :=
    hcd_x2.contDiffOn.div hcd_x0.contDiffOn fun p hp => hp.1.ne'
  -- Helper: uniform slice derivative bound for any `f` smooth on `W_dom`
  have hbound_fn : ∀ (f : Space 3 × ℝ → ℝ), ContDiffOn ℝ (∞ : WithTop ℕ∞) f W_dom →
      ∃ M : ℝ, 1 ≤ M ∧ ∀ p ∈ K_dom, ∀ k ≤ N, ‖iteratedFDeriv ℝ k (fun x : Space 3 => f (x, p.2)) p.1‖ ≤ M := by
    intro f hf
    have hslice_eq : ∀ (k : ℕ) (p : Space 3 × ℝ), p ∈ W_dom →
        ‖iteratedFDeriv ℝ k (fun x : Space 3 => f (x, p.2)) p.1‖ ≤ ‖iteratedFDeriv ℝ k f p‖ := by
      intro k p hp
      let inl := ContinuousLinearMap.inl ℝ (Space 3) ℝ
      have hcomp_eq : ∀ (j : ℕ) (x : Space 3), (x, p.2) ∈ W_dom →
          iteratedFDeriv ℝ j (fun y : Space 3 => f (y, p.2)) x =
            (iteratedFDeriv ℝ j f (x, p.2)).compContinuousLinearMap (fun _ => inl) := by
        intro j
        induction j with
        | zero => intro x _; ext v; simp [iteratedFDeriv_zero_apply]
        | succ j ih =>
          intro x hx
          have hopen_x : IsOpen {y : Space 3 | (y, p.2) ∈ W_dom} :=
            hW_open.preimage (continuous_id.prodMk continuous_const)
          have hEv : iteratedFDeriv ℝ j (fun y : Space 3 => f (y, p.2)) =ᶠ[nhds x]
              fun y => (iteratedFDeriv ℝ j f (y, p.2)).compContinuousLinearMap (fun _ => inl) := by
            filter_upwards [hopen_x.mem_nhds hx] with y hy using ih y hy
          ext v
          rw [iteratedFDeriv_succ_apply_left, hEv.fderiv_eq]
          let compL : ContinuousMultilinearMap ℝ (fun _ : Fin j => Space 3 × ℝ) ℝ →L[ℝ]
              ContinuousMultilinearMap ℝ (fun _ : Fin j => Space 3) ℝ :=
            LinearMap.mkContinuous
              { toFun := fun M => M.compContinuousLinearMap (fun _ => inl)
                map_add' := fun M₁ M₂ => by ext w; simp
                map_smul' := fun c M => by ext w; simp }
              1
              (fun M => by
                rw [one_mul]
                refine (M.norm_compContinuousLinearMap_le (fun _ => inl)).trans ?_
                have hinl : ‖inl‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by
                  simp [inl, Prod.norm_def]
                exact mul_le_of_le_one_right (norm_nonneg M)
                  (by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]; exact pow_le_one₀ (norm_nonneg _) hinl))
          have hf_j_diff : DifferentiableOn ℝ (iteratedFDerivWithin ℝ j f W_dom) W_dom :=
            hf.differentiableOn_iteratedFDerivWithin (by simp) hW_open.uniqueDiffOn
          have hEv_j : iteratedFDeriv ℝ j f =ᶠ[nhds (x, p.2)] iteratedFDerivWithin ℝ j f W_dom := by
            filter_upwards [hW_open.mem_nhds hx] with q hq
            exact (iteratedFDerivWithin_of_isOpen j hW_open hq).symm
          have hfd_f : HasFDerivAt (iteratedFDeriv ℝ j f) (fderiv ℝ (iteratedFDeriv ℝ j f) (x, p.2)) (x, p.2) :=
            ((hf_j_diff.differentiableAt (hW_open.mem_nhds hx)).congr_of_eventuallyEq hEv_j).hasFDerivAt
          have hfd_p : HasFDerivAt (fun y : Space 3 => (y, p.2)) inl x :=
            (hasFDerivAt_id x).prodMk (hasFDerivAt_const p.2 x)
          have hfd_tot := (compL.hasFDerivAt.comp (x, p.2) hfd_f).comp x hfd_p
          have hrew_fn : (fun y : Space 3 => (iteratedFDeriv ℝ j f (y, p.2)).compContinuousLinearMap (fun _ => inl)) =
              (compL ∘ iteratedFDeriv ℝ j f) ∘ fun y : Space 3 => (y, p.2) := rfl
          rw [hrew_fn, hfd_tot.fderiv]
          simp only [ContinuousLinearMap.comp_apply, compL, LinearMap.mkContinuous_apply,
            LinearMap.coe_mk, AddHom.coe_mk, ContinuousMultilinearMap.compContinuousLinearMap_apply]
          rw [iteratedFDeriv_succ_apply_left]
          rfl
      rw [hcomp_eq k p.1 hp]
      refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
      have hinl : ‖inl‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by
        simp [inl, Prod.norm_def]
      exact mul_le_of_le_one_right (norm_nonneg _)
        (by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]; exact pow_le_one₀ (norm_nonneg _) hinl)
    have hcont_k : ∀ k : ℕ, ContinuousOn (fun p : Space 3 × ℝ => ‖iteratedFDeriv ℝ k f p‖) K_dom := by
      intro k
      have h1 : ContinuousOn (iteratedFDerivWithin ℝ k f W_dom) W_dom :=
        hf.continuousOn_iteratedFDerivWithin (by simp) hW_open.uniqueDiffOn
      have h2 : ContinuousOn (iteratedFDeriv ℝ k f) W_dom :=
        h1.congr fun p hp => (iteratedFDerivWithin_of_isOpen k hW_open hp).symm
      exact (h2.mono hK_sub).norm
    have hbd_k : ∀ k : ℕ, ∃ M_k : ℝ, 1 ≤ M_k ∧ ∀ p ∈ K_dom, ‖iteratedFDeriv ℝ k f p‖ ≤ M_k := by
      intro k
      obtain ⟨M_k, hMk⟩ := hK_compact.exists_bound_of_continuousOn (hcont_k k)
      refine ⟨max M_k 1, le_max_right _ _, fun p hp => ?_⟩
      have h := hMk p hp
      rw [Real.norm_of_nonneg (norm_nonneg _)] at h
      exact h.trans (le_max_left _ _)
    let M_fn : ℕ → ℝ := fun k => Classical.choose (hbd_k k)
    have hM_fn : ∀ k, 1 ≤ M_fn k ∧ ∀ p ∈ K_dom, ‖iteratedFDeriv ℝ k f p‖ ≤ M_fn k :=
      fun k => Classical.choose_spec (hbd_k k)
    let M : ℝ := (Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.2 (Nat.succ_pos N)⟩ M_fn
    refine ⟨M, le_trans (hM_fn 0).1 (Finset.le_sup' M_fn (Finset.mem_range.2 (Nat.succ_pos N))),
      fun p hp k hk => ?_⟩
    exact (hslice_eq k p (hK_sub hp)).trans
      (((hM_fn k).2 p hp).trans (Finset.le_sup' M_fn (Finset.mem_range.2 (Nat.lt_succ_of_le hk))))
  obtain ⟨M1, hM1, h1⟩ := hbound_fn jHalfAux hcd_jH
  obtain ⟨M2, hM2, h2⟩ := hbound_fn jNegHalfAux hcd_jNH
  obtain ⟨M3, hM3, h3⟩ := hbound_fn qAux hcd_q
  obtain ⟨M4, hM4, h4⟩ := hbound_fn radAux hcd_r
  obtain ⟨M5, hM5, h5⟩ := hbound_fn (fun p => p.1 1 / p.1 0) hcd_t1
  obtain ⟨M6, hM6, h6⟩ := hbound_fn (fun p => p.1 2 / p.1 0) hcd_t2
  let C_g : ℝ := max (max (max M1 M2) (max M3 M4)) (max M5 M6)
  have hCg1 : 1 ≤ C_g := le_trans hM1 (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))
  refine ⟨C_g, hCg1, fun A hA ξ hξρ hξw k hk => ?_⟩
  have hmem : (ξ, A⁻¹) ∈ K_dom := ⟨hξρ, hξw, inv_nonneg.2 (by linarith),
    (inv_le_comm₀ (by linarith : (0 : ℝ) < A) (by norm_num)).2 (by norm_num; linarith)⟩
  refine ⟨(h1 (ξ, A⁻¹) hmem k hk).trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))),
          (h2 (ξ, A⁻¹) hmem k hk).trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))),
          (h3 (ξ, A⁻¹) hmem k hk).trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))),
          (h4 (ξ, A⁻¹) hmem k hk).trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))),
          (h5 (ξ, A⁻¹) hmem k hk).trans (le_trans (le_max_left _ _) (le_max_right _ _)),
          (h6 (ξ, A⁻¹) hmem k hk).trans (le_trans (le_max_right _ _) (le_max_right _ _))⟩

/-! ### 3. Exponential Phase `ePhase (± chartQPhase)` Derivative Bound -/

/-- Norm of `m`-th derivative of `ePhase : ℝ → ℂ` is `(2π)^m`. -/
private lemma norm_iteratedFDeriv_ePhase (m : ℕ) (t : ℝ) :
    ‖iteratedFDeriv ℝ m ePhase t‖ = (2 * Real.pi) ^ m := by
  have h1 : ∀ n : ℕ, ∀ x : ℝ, iteratedDeriv n ePhase x = (2 * (Real.pi : ℂ) * Complex.I) ^ n * ePhase x := by
    intro n
    induction n with
    | zero => intro x; simp
    | succ k ih =>
      intro x
      rw [iteratedDeriv_succ, show iteratedDeriv k ePhase =
        fun y => (2 * (Real.pi : ℂ) * Complex.I) ^ k * ePhase y from funext ih]
      have hd : HasDerivAt ePhase ((2 * (Real.pi : ℂ) * Complex.I) * ePhase x) x := by
        unfold ePhase
        have hlin : HasDerivAt (fun y : ℝ => (2 * (Real.pi : ℂ) * Complex.I) * (y : ℂ))
            (2 * (Real.pi : ℂ) * Complex.I) x := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (2 * (Real.pi : ℂ) * Complex.I)
        simpa [mul_comm] using hlin.cexp
      rw [(hd.const_mul _).deriv, pow_succ]; ring
  have hnorm : ‖iteratedFDeriv ℝ m ePhase t‖ = ‖iteratedDeriv m ePhase t‖ := by
    rw [iteratedDeriv_eq_iteratedFDeriv]
    refine le_antisymm ?_ ?_
    · refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _) fun v => ?_
      have hlin : iteratedFDeriv ℝ m ePhase t v =
          (∏ j : Fin m, v j) • iteratedFDeriv ℝ m ePhase t (fun _ => (1 : ℝ)) := by
        have h1v : v = fun j => (v j) • (1 : ℝ) := by ext j; simp
        conv_lhs => rw [h1v]
        exact ContinuousMultilinearMap.map_smul_univ _ _ _
      rw [hlin, norm_smul, Real.norm_eq_abs, abs_prod, mul_comm]
      exact le_of_eq (by congr 1)
    · have := ContinuousMultilinearMap.le_opNorm (iteratedFDeriv ℝ m ePhase t) (fun _ : Fin m => (1 : ℝ))
      simpa using this
  rw [hnorm, h1 m t, norm_mul, ePhase_norm, mul_one, norm_pow, norm_mul, norm_mul,
    Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
    Complex.norm_I, mul_one]

/-- For any `s` with `|s| ≤ 1`,
`‖D^k (ξ ↦ ePhase (s * chartQPhase P P_* A θ ξ)) ξ‖ ≤ C_eq * (1 + H / A²)^k`. -/
lemma iteratedFDeriv_ePhase_chartQ_le (c₀ C₀ : ℝ) (hc₀ : 0 < c₀) (hc₀C₀ : c₀ < C₀) (N : ℕ) :
    ∃ C_eq : ℝ, 1 ≤ C_eq ∧
      ∀ (H A s : ℝ) (P P_star : Param 3) (θ ξ : Space 3),
        0 ≤ H → 20 ≤ A → |s| ≤ 1 →
        ‖θ‖ = 1 → euclidParamNorm (P - P_star) < 4 * H →
        ξ 0 ∈ Icc (c₀ / 4) (2 * C₀ + 2) → ξ 1 ^ 2 + ξ 2 ^ 2 ≤ (3 * ξ 0) ^ 2 →
        ∀ k ≤ N,
          ‖iteratedFDeriv ℝ k (fun x : Space 3 => ePhase (s * chartQPhase P P_star A θ x)) ξ‖ ≤
            C_eq * (1 + H / A ^ 2) ^ k := by
  obtain ⟨C_g, hCg1, hGeom⟩ := exists_chart_geom_bounds c₀ C₀ hc₀ hc₀C₀ N
  let B : ℝ := 4 * C_g + 1
  have hB1 : 1 ≤ B := by dsimp [B]; linarith
  let C_eq : ℝ := (N.factorial : ℝ) * (2 * Real.pi) ^ N * B ^ N
  have hCeq1 : 1 ≤ C_eq := by
    dsimp [C_eq]
    have h1 : (1 : ℝ) ≤ (N.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos N
    have h2 : (1 : ℝ) ≤ (2 * Real.pi) ^ N := one_le_pow₀ (by linarith [Real.pi_gt_three])
    have h3 : (1 : ℝ) ≤ B ^ N := one_le_pow₀ hB1
    calc (1 : ℝ) = 1 * 1 * 1 := by norm_num
      _ ≤ (N.factorial : ℝ) * (2 * Real.pi) ^ N * B ^ N :=
          mul_le_mul (mul_le_mul h1 h2 zero_le_one (by linarith)) h3 zero_le_one (by positivity)
  refine ⟨C_eq, hCeq1, fun H A s P P_star θ ξ hH hA hs hθ hPdist hξρ hξw k hk => ?_⟩
  have hA_pos : 0 < A := by linarith
  have hρ_pos : 0 < ξ 0 := by linarith [hξρ.1]
  let α : ℝ := s * (inner ℝ (P.1 - P_star.1) θ / A ^ 2)
  have hα_le : |α| ≤ 4 * (H / A ^ 2) := by
    have hsp : ‖P.1 - P_star.1‖ ≤ 4 * H := by
      have h1 : ‖P.1 - P_star.1‖ ≤ euclidParamNorm (P - P_star) := by
        unfold euclidParamNorm
        exact Real.le_sqrt_of_sq_le (by simp only [Prod.fst_sub, Prod.snd_sub]; linarith [sq_nonneg (P.2 - P_star.2)])
      linarith
    have hin : |inner ℝ (P.1 - P_star.1) θ| ≤ 4 * H := by
      simpa [hθ] using (abs_real_inner_le_norm (P.1 - P_star.1) θ).trans (by simpa [hθ] using hsp)
    dsimp [α]
    rw [abs_mul, abs_div, abs_of_pos (sq_pos_of_pos hA_pos)]
    calc |s| * (|inner ℝ (P.1 - P_star.1) θ| / A ^ 2)
        ≤ 1 * ((4 * H) / A ^ 2) :=
          mul_le_mul hs (div_le_div_of_nonneg_right hin (sq_nonneg A)) (by positivity) zero_le_one
      _ = 4 * (H / A ^ 2) := by ring
  let U_open : Set (Space 3) :=
    {x : Space 3 | 0 < x 0 ∧ x 1 ^ 2 + x 2 ^ 2 < (1 / 2 : ℝ) * (A * x 0) ^ 2}
  have hU_open : IsOpen U_open :=
    (isOpen_lt continuous_const (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0)).inter
      (isOpen_lt (((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 1).pow 2).add
          ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2).pow 2))
        (continuous_const.mul ((continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0)).pow 2)))
  have hξ_U : ξ ∈ U_open := by
    refine ⟨hρ_pos, ?_⟩
    have hA2 : (400 : ℝ) ≤ A ^ 2 := by nlinarith
    have : (3 * ξ 0) ^ 2 < (1 / 2 : ℝ) * (A * ξ 0) ^ 2 := by
      rw [mul_pow, mul_pow]; nlinarith [sq_pos_of_pos hρ_pos]
    linarith
  have hEv : (fun x : Space 3 => s * chartQPhase P P_star A θ x) =ᶠ[nhds ξ]
      fun x : Space 3 => α * qAux (x, A⁻¹) := by
    filter_upwards [hU_open.mem_nhds hξ_U] with x hx
    have hdom : (x 1 ^ 2 + x 2 ^ 2) / (A * x 0) ^ 2 ≤ 1 := by
      rw [div_le_one (sq_pos_of_pos (mul_pos hA_pos hx.1))]
      linarith [hx.2, sq_pos_of_pos (mul_pos hA_pos hx.1)]
    rw [chartQPhase_eq_qAux P P_star A hA_pos θ x hx.1 hdom]; dsimp [α]; ring
  have hEv_e : (fun x : Space 3 => ePhase (s * chartQPhase P P_star A θ x)) =ᶠ[nhds ξ]
      ePhase ∘ (fun x : Space 3 => α * qAux (x, A⁻¹)) :=
    hEv.mono fun x hx => by simp [hx]
  rw [(hEv_e.iteratedFDeriv ℝ k).eq_of_nhds]
  have hq_cd : ContDiffOn ℝ (∞ : WithTop ℕ∞) (fun x : Space 3 => α * qAux (x, A⁻¹)) U_open := by
    have hx0 : ContDiff ℝ (∞ : WithTop ℕ∞) (fun x : Space 3 => x 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff
    have hx1 : ContDiff ℝ (∞ : WithTop ℕ∞) (fun x : Space 3 => x 1) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff
    have hx2 : ContDiff ℝ (∞ : WithTop ℕ∞) (fun x : Space 3 => x 2) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff
    have hrad : ContDiffOn ℝ (∞ : WithTop ℕ∞)
        (fun x : Space 3 => 1 - (A⁻¹) ^ 2 * (x 1 ^ 2 + x 2 ^ 2) / x 0 ^ 2) U_open :=
      contDiffOn_const.sub ((contDiff_const.mul ((hx1.pow 2).add (hx2.pow 2))).contDiffOn.div
        (hx0.pow 2).contDiffOn fun x hx => pow_ne_zero 2 hx.1.ne')
    have hrad_pos : ∀ x ∈ U_open, 0 < 1 - (A⁻¹) ^ 2 * (x 1 ^ 2 + x 2 ^ 2) / x 0 ^ 2 := fun x hx => by
      have hrew : (A⁻¹) ^ 2 * (x 1 ^ 2 + x 2 ^ 2) / x 0 ^ 2 = (x 1 ^ 2 + x 2 ^ 2) / (A * x 0) ^ 2 := by
        field_simp [hA_pos.ne', hx.1.ne']
      rw [hrew, sub_pos, div_lt_one (sq_pos_of_pos (mul_pos hA_pos hx.1))]
      linarith [hx.2, sq_pos_of_pos (mul_pos hA_pos hx.1)]
    have hden : ContDiffOn ℝ (∞ : WithTop ℕ∞)
        (fun x : Space 3 => x 0 * (Real.sqrt (1 - (A⁻¹) ^ 2 * (x 1 ^ 2 + x 2 ^ 2) / x 0 ^ 2) + 1)) U_open :=
      hx0.contDiffOn.mul ((hrad.sqrt fun x hx => (hrad_pos x hx).ne').add contDiffOn_const)
    exact contDiffOn_const.mul (((hx1.pow 2).add (hx2.pow 2)).contDiffOn.div hden fun x hx =>
      mul_ne_zero hx.1.ne' (by linarith [Real.sqrt_nonneg (1 - (A⁻¹) ^ 2 * (x 1 ^ 2 + x 2 ^ 2) / x 0 ^ 2)])).neg
  have he_cd : ContDiff ℝ (∞ : WithTop ℕ∞) ePhase := by
    unfold ePhase
    exact Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff)
  have hcomp := norm_iteratedFDerivWithin_comp_le (g := ePhase) (f := fun x : Space 3 => α * qAux (x, A⁻¹))
    (n := k) (C := (2 * Real.pi) ^ k) (D := B * (1 + H / A ^ 2))
    he_cd.contDiffOn hq_cd (by simp) uniqueDiffOn_univ hU_open.uniqueDiffOn
    (Set.mapsTo_univ _ _) hξ_U
    (fun m hm => by
      rw [iteratedFDerivWithin_univ, norm_iteratedFDeriv_ePhase]
      exact pow_le_pow_right₀ (by linarith [Real.pi_gt_three]) hm)
    (fun m hm1 hmk => by
      rw [iteratedFDerivWithin_of_isOpen m hU_open hξ_U]
      have hcd_q_at : ContDiffAt ℝ (∞ : WithTop ℕ∞) (fun x : Space 3 => qAux (x, A⁻¹)) ξ := by
        have h1 := hq_cd.contDiffAt (hU_open.mem_nhds hξ_U)
        by_cases hα0 : α = 0
        · -- Actually `qAux` itself is `C^∞` at `ξ` directly!
          have hx0 : ContDiff ℝ (∞ : WithTop ℕ∞) (fun x : Space 3 => x 0) :=
            (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff
          have hx1 : ContDiff ℝ (∞ : WithTop ℕ∞) (fun x : Space 3 => x 1) :=
            (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff
          have hx2 : ContDiff ℝ (∞ : WithTop ℕ∞) (fun x : Space 3 => x 2) :=
            (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff
          have hrad : ContDiffOn ℝ (∞ : WithTop ℕ∞)
              (fun x : Space 3 => 1 - (A⁻¹) ^ 2 * (x 1 ^ 2 + x 2 ^ 2) / x 0 ^ 2) U_open :=
            contDiffOn_const.sub ((contDiff_const.mul ((hx1.pow 2).add (hx2.pow 2))).contDiffOn.div
              (hx0.pow 2).contDiffOn fun x hx => pow_ne_zero 2 hx.1.ne')
          have hrad_pos : ∀ x ∈ U_open, 0 < 1 - (A⁻¹) ^ 2 * (x 1 ^ 2 + x 2 ^ 2) / x 0 ^ 2 := fun x hx => by
            have hrew : (A⁻¹) ^ 2 * (x 1 ^ 2 + x 2 ^ 2) / x 0 ^ 2 = (x 1 ^ 2 + x 2 ^ 2) / (A * x 0) ^ 2 := by
              field_simp [hA_pos.ne', hx.1.ne']
            rw [hrew, sub_pos, div_lt_one (sq_pos_of_pos (mul_pos hA_pos hx.1))]
            linarith [hx.2, sq_pos_of_pos (mul_pos hA_pos hx.1)]
          have hden : ContDiffOn ℝ (∞ : WithTop ℕ∞)
              (fun x : Space 3 => x 0 * (Real.sqrt (1 - (A⁻¹) ^ 2 * (x 1 ^ 2 + x 2 ^ 2) / x 0 ^ 2) + 1)) U_open :=
            hx0.contDiffOn.mul ((hrad.sqrt fun x hx => (hrad_pos x hx).ne').add contDiffOn_const)
          exact (((hx1.pow 2).add (hx2.pow 2)).contDiffOn.div hden fun x hx =>
            mul_ne_zero hx.1.ne' (by linarith [Real.sqrt_nonneg (1 - (A⁻¹) ^ 2 * (x 1 ^ 2 + x 2 ^ 2) / x 0 ^ 2)])).neg.contDiffAt
            (hU_open.mem_nhds hξ_U)
        · have hinv : (fun x : Space 3 => qAux (x, A⁻¹)) = fun x => α⁻¹ * (α * qAux (x, A⁻¹)) := by
            ext x; field_simp [hα0]
          rw [hinv]; exact contDiffAt_const.mul h1
      change ‖iteratedFDeriv ℝ m (α • fun x : Space 3 => qAux (x, A⁻¹)) ξ‖ ≤ _
      rw [iteratedFDeriv_const_smul_apply (hcd_q_at.of_le (by simp)), norm_smul, Real.norm_eq_abs]
      have hqg := (hGeom A hA ξ hξρ hξw m (hmk.trans hk)).2.2.1
      have hlin : |α| * C_g ≤ B * (1 + H / A ^ 2) := by
        dsimp [B]
        have h1 : |α| * C_g ≤ 4 * (H / A ^ 2) * C_g := mul_le_mul_of_nonneg_right hα_le (by linarith)
        have hHA : 0 ≤ H / A ^ 2 := by positivity
        nlinarith
      have hge1 : 1 ≤ B * (1 + H / A ^ 2) := by
        have hHA : 0 ≤ H / A ^ 2 := by positivity
        nlinarith
      calc |α| * ‖iteratedFDeriv ℝ m (fun x : Space 3 => qAux (x, A⁻¹)) ξ‖
          ≤ |α| * C_g := mul_le_mul_of_nonneg_left hqg (abs_nonneg _)
        _ ≤ B * (1 + H / A ^ 2) := hlin
        _ ≤ (B * (1 + H / A ^ 2)) ^ m := le_self_pow₀ hge1 (by omega))
  rw [iteratedFDerivWithin_of_isOpen k hU_open hξ_U] at hcomp
  rw [mul_pow B (1 + H / A ^ 2)] at hcomp
  have hfac : (k.factorial : ℝ) ≤ (N.factorial : ℝ) := by exact_mod_cast Nat.factorial_le hk
  have h2pi : (2 * Real.pi) ^ k ≤ (2 * Real.pi) ^ N := pow_le_pow_right₀ (by linarith [Real.pi_gt_three]) hk
  have hBk : B ^ k ≤ B ^ N := pow_le_pow_right₀ hB1 hk
  calc ‖iteratedFDeriv ℝ k (ePhase ∘ fun x : Space 3 => α * qAux (x, A⁻¹)) ξ‖
      ≤ (k.factorial : ℝ) * (2 * Real.pi) ^ k * (B ^ k * (1 + H / A ^ 2) ^ k) := hcomp
    _ = ((k.factorial : ℝ) * (2 * Real.pi) ^ k * B ^ k) * (1 + H / A ^ 2) ^ k := by ring
    _ ≤ ((N.factorial : ℝ) * (2 * Real.pi) ^ N * B ^ N) * (1 + H / A ^ 2) ^ k :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul (mul_le_mul hfac h2pi (by positivity) (by positivity)) hBk (by positivity) (by positivity))
          (by positivity)
    _ = C_eq * (1 + H / A ^ 2) ^ k := rfl

/-! ### 3.5. Pointwise Mixed-Derivative ↔ Joint-Derivative Rescaling Bounds -/

/-- For any jointly `C^∞` function `h : ℝ → Space 3 → ℂ`, `A > 0`, `θ : Space 3`, and point `(ρ₀, z₀)`:
- Forward: `‖D^k (p ↦ h p.1 (θ + A⁻¹ • p.2)) (ρ₀, z₀)‖ ≤ 2^k * ∑_{a+b ≤ k} A^{-b} * ‖∂_ρ^a D_ω^b h (ρ₀, θ + A⁻¹ • z₀)‖`
- Backward: `A^{-b} * ‖∂_ρ^a D_ω^b h (ρ₀, θ + A⁻¹ • z₀)‖ ≤ ‖D^{a+b} (p ↦ h p.1 (θ + A⁻¹ • p.2)) (ρ₀, z₀)‖`. -/
lemma rescale_mixed_deriv_bounds
    (h : ℝ → Space 3 → ℂ) (hh_cd : ContDiff ℝ (∞ : WithTop ℕ∞) (fun p : ℝ × Space 3 => h p.1 p.2))
    (A : ℝ) (hA : 0 < A) (θ : Space 3) (ρ₀ : ℝ) (z₀ : Space 3) :
    (∀ k : ℕ,
      ‖iteratedFDeriv ℝ k (fun p : ℝ × Space 3 => h p.1 (θ + A⁻¹ • p.2)) (ρ₀, z₀)‖ ≤
        (2 : ℝ) ^ k * ∑ a ∈ Finset.range (k + 1), ∑ b ∈ Finset.range (k + 1 - a),
          A ^ (-(b : ℤ)) *
            ‖iteratedDeriv a (fun r => iteratedFDeriv ℝ b (h r) (θ + A⁻¹ • z₀)) ρ₀‖) ∧
    (∀ a b : ℕ,
      A ^ (-(b : ℤ)) *
        ‖iteratedDeriv a (fun r => iteratedFDeriv ℝ b (h r) (θ + A⁻¹ • z₀)) ρ₀‖ ≤
        ‖iteratedFDeriv ℝ (a + b) (fun p : ℝ × Space 3 => h p.1 (θ + A⁻¹ • p.2)) (ρ₀, z₀)‖) := by
  set ε : ℝ := A⁻¹
  have hε : 0 < ε := inv_pos.2 hA
  let H_sc : ℝ × Space 3 → ℂ := fun p => h p.1 (θ + ε • p.2)
  let G : (a b : ℕ) → (Fin b → Space 3) → ℝ × Space 3 → ℂ := fun a b v p =>
    iteratedDeriv a (fun r => iteratedFDeriv ℝ b (h r) (θ + ε • p.2) (fun i => ε • v i)) p.1
  have hG_cd : ∀ (a b : ℕ) (v : Fin b → Space 3), ContDiff ℝ (∞ : WithTop ℕ∞) (G a b v) := by
    intro a
    induction a with
    | zero =>
      intro b v
      have hG0 : G 0 b v = fun p =>
          iteratedFDeriv ℝ b (fun q : ℝ × Space 3 => h q.1 q.2) (p.1, θ + ε • p.2)
            (fun i => ((0 : ℝ), ε • v i)) := by
        ext p; dsimp [G]; rw [iteratedDeriv_zero]
        have h1 := (ContinuousLinearMap.inr ℝ ℝ (Space 3)).iteratedFDeriv_comp_right
          (f := fun q : ℝ × Space 3 => h (p.1 + q.1) q.2)
          (hh_cd.comp ((contDiff_const.add contDiff_fst).prodMk contDiff_snd)) (θ + ε • p.2)
          (by simp : (b : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))
        have h2 : (fun q : ℝ × Space 3 => h (p.1 + q.1) q.2) ∘ ContinuousLinearMap.inr ℝ ℝ (Space 3) = h p.1 := by
          ext y; simp
        rw [h2] at h1
        have h3 : iteratedFDeriv ℝ b (fun q : ℝ × Space 3 => h (p.1 + q.1) q.2) (0, θ + ε • p.2) =
            iteratedFDeriv ℝ b (fun q : ℝ × Space 3 => h q.1 q.2) (p.1, θ + ε • p.2) := by
          have hadd : (fun q : ℝ × Space 3 => h (p.1 + q.1) q.2) =
              fun q => (fun z : ℝ × Space 3 => h z.1 z.2) (q + (p.1, 0)) := by
            ext ⟨a', b'⟩; simp [add_comm]
          rw [hadd]
          simpa using iteratedFDeriv_comp_add_right b (p.1, (0 : Space 3))
            (f := fun z : ℝ × Space 3 => h z.1 z.2) (0, θ + ε • p.2)
        have h4 := congr_arg (fun T => T (fun i => ε • v i)) h1
        simpa [ContinuousMultilinearMap.compContinuousLinearMap_apply, h3] using h4
      rw [hG0]
      exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin b => ℝ × Space 3) ℂ
        (fun i => ((0 : ℝ), ε • v i))).contDiff.comp
        ((hh_cd.iteratedFDeriv_right (m := (∞ : WithTop ℕ∞)) (by simp)).comp
          (contDiff_fst.prodMk (contDiff_const.add (contDiff_snd.const_smul ε))))
    | succ n ih =>
      intro b v
      have hsucc : G (n + 1) b v = fun p => fderiv ℝ (G n b v) p ((1 : ℝ), (0 : Space 3)) := by
        ext p; dsimp [G]; rw [iteratedDeriv_succ]
        have hpath : HasDerivAt (fun r : ℝ => (r, p.2)) ((1 : ℝ), (0 : Space 3)) p.1 :=
          (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
        exact (((ih b v).differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt p.1 hpath).deriv
      rw [hsucc]
      exact (ContinuousLinearMap.apply ℝ ℂ ((1 : ℝ), (0 : Space 3))).contDiff.comp
        ((ih b v).fderiv_right (m := (∞ : WithTop ℕ∞)) (by simp))
  have hG_dp2 : ∀ (a b : ℕ) (v : Fin b → Space 3) (p : ℝ × Space 3) (dp2 : Space 3),
      deriv (fun t : ℝ => G a b v (p.1, p.2 + t • dp2)) (0 : ℝ) = G a (b + 1) (Fin.cons dp2 v) p := by
    intro a
    induction a with
    | zero =>
      intro b v p dp2
      dsimp [G]; simp_rw [iteratedDeriv_zero]
      have hh_r : ContDiff ℝ (∞ : WithTop ℕ∞) (h p.1) := hh_cd.comp (contDiff_const.prodMk contDiff_id)
      have hcurve : HasDerivAt (fun t : ℝ => θ + ε • (p.2 + t • dp2)) (ε • dp2) 0 := by
        have h1 : (fun t : ℝ => θ + ε • (p.2 + t • dp2)) = fun t => (θ + ε • p.2) + t • (ε • dp2) := by
          ext t; rw [smul_add, smul_comm ε t, ← add_assoc]
        rw [h1]
        simpa using (hasDerivAt_const (0 : ℝ) (θ + ε • p.2)).fun_add
          ((hasDerivAt_id (0 : ℝ)).smul_const (ε • dp2))
      have hfd := (hh_r.differentiable_iteratedFDeriv (m := b)
        (WithTop.coe_lt_coe.2 (ENat.natCast_lt_top b)) (θ + ε • p.2)).hasFDerivAt
      have hcomp := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin b => Space 3) ℂ
        (fun i => ε • v i)).hasFDerivAt.comp (θ + ε • p.2) hfd
      have hcomp' : HasFDerivAt
          ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin b => Space 3) ℂ
            (fun i => ε • v i)) ∘ iteratedFDeriv ℝ b (h p.1))
          ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin b => Space 3) ℂ
            (fun i => ε • v i)).comp (fderiv ℝ (iteratedFDeriv ℝ b (h p.1)) (θ + ε • p.2)))
          (θ + ε • (p.2 + (0 : ℝ) • dp2)) := by
        simpa [zero_smul, add_zero] using hcomp
      have hd := (hcomp'.comp_hasDerivAt (0 : ℝ) hcurve).deriv
      rw [ContinuousLinearMap.comp_apply, ContinuousMultilinearMap.apply_apply] at hd
      have hleft := (iteratedFDeriv_succ_apply_left (𝕜 := ℝ) (n := b) (f := h p.1) (x := θ + ε • p.2)
        (m := fun i => ε • (Fin.cons dp2 v : Fin (b + 1) → Space 3) i)).symm
      have htail : Fin.tail (fun i => ε • (Fin.cons dp2 v : Fin (b + 1) → Space 3) i) = fun i => ε • v i := by
        ext i; simp [Fin.tail]
      simp only [Fin.cons_zero, htail] at hleft
      exact hd.trans hleft
    | succ n ih =>
      intro b v p dp2
      let Φ : ℝ × ℝ → ℂ := fun q => G n b v (q.1, p.2 + q.2 • dp2)
      have hΦ_cd : ContDiff ℝ (∞ : WithTop ℕ∞) Φ :=
        (hG_cd n b v).comp (contDiff_fst.prodMk (contDiff_const.add (contDiff_snd.smul contDiff_const)))
      have hsymm := (hΦ_cd.contDiffAt (x := (p.1, (0 : ℝ)))).isSymmSndFDerivAt (by simp)
      have hsymm_eq : fderiv ℝ (fderiv ℝ Φ) (p.1, (0 : ℝ)) ((1 : ℝ), (0 : ℝ)) ((0 : ℝ), (1 : ℝ)) =
          fderiv ℝ (fderiv ℝ Φ) (p.1, (0 : ℝ)) ((0 : ℝ), (1 : ℝ)) ((1 : ℝ), (0 : ℝ)) :=
        hsymm.eq ((1 : ℝ), (0 : ℝ)) ((0 : ℝ), (1 : ℝ))
      have hL1 : ∀ r : ℝ, fderiv ℝ Φ (r, (0 : ℝ)) ((0 : ℝ), (1 : ℝ)) = deriv (fun t : ℝ => Φ (r, t)) (0 : ℝ) := by
        intro r
        have hpt : HasDerivAt (fun t : ℝ => (r, t)) ((0 : ℝ), (1 : ℝ)) (0 : ℝ) :=
          (hasDerivAt_const (0 : ℝ) r).prodMk (hasDerivAt_id (0 : ℝ))
        exact ((hΦ_cd.differentiable (by simp) (r, (0 : ℝ))).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hpt).deriv.symm
      have hLHS : fderiv ℝ (fderiv ℝ Φ) (p.1, (0 : ℝ)) ((1 : ℝ), (0 : ℝ)) ((0 : ℝ), (1 : ℝ)) =
          G (n + 1) (b + 1) (Fin.cons dp2 v) p := by
        have hfd_f := ((hΦ_cd.fderiv_right (m := (∞ : WithTop ℕ∞)) (by simp)).differentiable (by simp)
          (p.1, (0 : ℝ))).hasFDerivAt
        have hcomp := (ContinuousLinearMap.apply ℝ ℂ ((0 : ℝ), (1 : ℝ))).hasFDerivAt.comp
          (p.1, (0 : ℝ)) hfd_f
        have hpt : HasDerivAt (fun r : ℝ => (r, (0 : ℝ))) ((1 : ℝ), (0 : ℝ)) p.1 :=
          (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 (0 : ℝ))
        have hd := (hcomp.comp_hasDerivAt p.1 hpt).deriv
        have hfun : (fun r : ℝ => fderiv ℝ Φ (r, (0 : ℝ)) ((0 : ℝ), (1 : ℝ))) =
            fun r => G n (b + 1) (Fin.cons dp2 v) (r, p.2) := by
          ext r; rw [hL1 r]; exact ih b v (r, p.2) dp2
        change deriv (fun r : ℝ => fderiv ℝ Φ (r, (0 : ℝ)) ((0 : ℝ), (1 : ℝ))) p.1 = _ at hd
        rw [hfun] at hd
        have hGsucc : deriv (fun r : ℝ => G n (b + 1) (Fin.cons dp2 v) (r, p.2)) p.1 =
            G (n + 1) (b + 1) (Fin.cons dp2 v) p := by
          dsimp [G]; rw [iteratedDeriv_succ]
        rw [hGsucc] at hd
        simpa [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply] using hd.symm
      have hR1 : ∀ t : ℝ, fderiv ℝ Φ (p.1, t) ((1 : ℝ), (0 : ℝ)) = G (n + 1) b v (p.1, p.2 + t • dp2) := by
        intro t
        have hpt : HasDerivAt (fun r : ℝ => (r, t)) ((1 : ℝ), (0 : ℝ)) p.1 :=
          (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 t)
        have hd := ((hΦ_cd.differentiable (by simp) (p.1, t)).hasFDerivAt.comp_hasDerivAt p.1 hpt).deriv
        have hGsucc : deriv (fun r : ℝ => G n b v (r, p.2 + t • dp2)) p.1 =
            G (n + 1) b v (p.1, p.2 + t • dp2) := by
          dsimp [G]; rw [iteratedDeriv_succ]
        exact hd.symm.trans hGsucc
      have hRHS : fderiv ℝ (fderiv ℝ Φ) (p.1, (0 : ℝ)) ((0 : ℝ), (1 : ℝ)) ((1 : ℝ), (0 : ℝ)) =
          deriv (fun t : ℝ => G (n + 1) b v (p.1, p.2 + t • dp2)) (0 : ℝ) := by
        have hfd_f := ((hΦ_cd.fderiv_right (m := (∞ : WithTop ℕ∞)) (by simp)).differentiable (by simp)
          (p.1, (0 : ℝ))).hasFDerivAt
        have hcomp := (ContinuousLinearMap.apply ℝ ℂ ((1 : ℝ), (0 : ℝ))).hasFDerivAt.comp
          (p.1, (0 : ℝ)) hfd_f
        have hpt : HasDerivAt (fun t : ℝ => (p.1, t)) ((0 : ℝ), (1 : ℝ)) (0 : ℝ) :=
          (hasDerivAt_const (0 : ℝ) p.1).prodMk (hasDerivAt_id (0 : ℝ))
        have hd := (hcomp.comp_hasDerivAt (0 : ℝ) hpt).deriv
        change deriv (fun t : ℝ => fderiv ℝ Φ (p.1, t) ((1 : ℝ), (0 : ℝ))) (0 : ℝ) = _ at hd
        simp_rw [hR1] at hd
        simpa [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply] using hd.symm
      rw [← hRHS, ← hsymm_eq, hLHS]
  have hG_smooth_and_fd : ∀ (a b : ℕ) (v : Fin b → Space 3),
      ContDiff ℝ (∞ : WithTop ℕ∞) (G a b v) ∧
      ∀ (p : ℝ × Space 3) (dp : ℝ × Space 3),
        fderiv ℝ (G a b v) p dp =
          dp.1 • G (a + 1) b v p + G a (b + 1) (Fin.cons dp.2 v) p := by
    intro a b v
    have hcd := hG_cd a b v
    refine ⟨hcd, fun p dp => ?_⟩
    have hsplit : dp = dp.1 • ((1 : ℝ), (0 : Space 3)) + ((0 : ℝ), dp.2) := by ext <;> simp
    conv_lhs => rw [hsplit, map_add, map_smul]
    congr 1
    · congr 1
      have h1 : HasDerivAt (fun r : ℝ => (r, p.2)) ((1 : ℝ), (0 : Space 3)) p.1 :=
        (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
      have hfd1 := ((hcd.differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt p.1 h1).deriv
      have hG1 : deriv (fun r : ℝ => G a b v (r, p.2)) p.1 = G (a + 1) b v p := by
        dsimp [G]; rw [iteratedDeriv_succ]
      simpa [Function.comp_def, hG1] using hfd1.symm
    · have h2 : HasDerivAt (fun t : ℝ => (p.1, p.2 + t • dp.2)) ((0 : ℝ), dp.2) 0 := by
        have ht : HasDerivAt (fun t : ℝ => p.2 + t • dp.2) dp.2 0 := by
          simpa using (hasDerivAt_const (0 : ℝ) p.2).fun_add ((hasDerivAt_id (0 : ℝ)).smul_const dp.2)
        exact (hasDerivAt_const (0 : ℝ) p.1).prodMk ht
      have hfd2_at : HasFDerivAt (G a b v) (fderiv ℝ (G a b v) p) (p.1, p.2 + (0 : ℝ) • dp.2) := by
        simpa [zero_smul, add_zero] using (hcd.differentiable (by simp) p).hasFDerivAt
      have hfd2 := (hfd2_at.comp_hasDerivAt (0 : ℝ) h2).deriv
      exact hfd2.symm.trans (hG_dp2 a b v p dp.2)
  have hG_eval : ∀ (a b : ℕ) (v : Fin b → Space 3) (p : ℝ × Space 3),
      G a b v p =
        (A ^ (-(b : ℤ)) : ℝ) •
          iteratedDeriv a (fun r => iteratedFDeriv ℝ b (h r) (θ + ε • p.2)) p.1 v := by
    intro a b v p
    dsimp [G]
    let L := ContinuousMultilinearMap.apply ℝ (fun _ : Fin b => Space 3) ℂ (fun i => ε • v i)
    have hcd_r : ContDiff ℝ (∞ : WithTop ℕ∞) (fun r : ℝ => iteratedFDeriv ℝ b (h r) (θ + ε • p.2)) := by
      have hmap : (fun r : ℝ => iteratedFDeriv ℝ b (h r) (θ + ε • p.2)) =
          fun r => (iteratedFDeriv ℝ b (fun q : ℝ × Space 3 => h q.1 q.2) (r, θ + ε • p.2)).compContinuousLinearMap
            (fun _ => ContinuousLinearMap.inr ℝ ℝ (Space 3)) := by
        ext r m
        have h1 := (ContinuousLinearMap.inr ℝ ℝ (Space 3)).iteratedFDeriv_comp_right
          (f := fun q : ℝ × Space 3 => h (r + q.1) q.2)
          (hh_cd.comp ((contDiff_const.add contDiff_fst).prodMk contDiff_snd)) (θ + ε • p.2)
          (by simp : (b : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))
        have h2 : (fun q : ℝ × Space 3 => h (r + q.1) q.2) ∘ ContinuousLinearMap.inr ℝ ℝ (Space 3) = h r := by
          ext y; simp
        rw [h2] at h1
        have h3 : iteratedFDeriv ℝ b (fun q : ℝ × Space 3 => h (r + q.1) q.2) (0, θ + ε • p.2) =
            iteratedFDeriv ℝ b (fun q : ℝ × Space 3 => h q.1 q.2) (r, θ + ε • p.2) := by
          have hadd : (fun q : ℝ × Space 3 => h (r + q.1) q.2) =
              fun q => (fun z : ℝ × Space 3 => h z.1 z.2) (q + (r, 0)) := by
            ext ⟨a', b'⟩; simp [add_comm]
          rw [hadd]
          simpa using iteratedFDeriv_comp_add_right b (r, (0 : Space 3))
            (f := fun z : ℝ × Space 3 => h z.1 z.2) (0, θ + ε • p.2)
        have h4 := congr_arg (fun T => T m) h1
        simpa [ContinuousMultilinearMap.compContinuousLinearMap_apply, h3] using h4
      rw [hmap]
      let compL : ContinuousMultilinearMap ℝ (fun _ : Fin b => ℝ × Space 3) ℂ →L[ℝ]
          ContinuousMultilinearMap ℝ (fun _ : Fin b => Space 3) ℂ :=
        LinearMap.mkContinuous
          { toFun := fun M => M.compContinuousLinearMap (fun _ => ContinuousLinearMap.inr ℝ ℝ (Space 3))
            map_add' := fun M₁ M₂ => by ext m; simp
            map_smul' := fun c M => by ext m; simp }
          1
          (fun M => by
            rw [one_mul]
            refine (M.norm_compContinuousLinearMap_le (fun _ => ContinuousLinearMap.inr ℝ ℝ (Space 3))).trans ?_
            have hinr_le : ‖ContinuousLinearMap.inr ℝ ℝ (Space 3)‖ ≤ 1 :=
              ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by simp
            have hprod_le : (∏ _i : Fin b, ‖ContinuousLinearMap.inr ℝ ℝ (Space 3)‖) ≤ 1 := by
              rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
              exact pow_le_one₀ (norm_nonneg _) hinr_le
            exact mul_le_of_le_one_right (norm_nonneg M) hprod_le)
      exact compL.contDiff.comp ((hh_cd.iteratedFDeriv_right (m := (∞ : WithTop ℕ∞)) (by simp)).comp
        (contDiff_id.prodMk contDiff_const))
    have hcomm_iter : ∀ (j : ℕ) (r : ℝ),
        iteratedDeriv j (fun s => L (iteratedFDeriv ℝ b (h s) (θ + ε • p.2))) r =
        L (iteratedDeriv j (fun s => iteratedFDeriv ℝ b (h s) (θ + ε • p.2)) r) := by
      intro j
      induction j with
      | zero => intro r; simp [iteratedDeriv_zero]
      | succ n ih =>
        intro r
        rw [iteratedDeriv_succ, iteratedDeriv_succ,
          show iteratedDeriv n (fun s => L (iteratedFDeriv ℝ b (h s) (θ + ε • p.2))) =
            fun s => L (iteratedDeriv n (fun t => iteratedFDeriv ℝ b (h t) (θ + ε • p.2)) s) from funext ih]
        have hd : DifferentiableAt ℝ (iteratedDeriv n (fun t => iteratedFDeriv ℝ b (h t) (θ + ε • p.2))) r :=
          (hcd_r.differentiable_iteratedDeriv n (by simp)) r
        exact (L.hasFDerivAt.comp_hasDerivAt r hd.hasDerivAt).deriv
    change iteratedDeriv a (fun s => L (iteratedFDeriv ℝ b (h s) (θ + ε • p.2))) p.1 = _
    rw [hcomm_iter a p.1]
    change iteratedDeriv a (fun r => iteratedFDeriv ℝ b (h r) (θ + ε • p.2)) p.1 (fun i => ε • v i) = _
    rw [ContinuousMultilinearMap.map_smul_univ]
    congr 1
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    dsimp [ε]; change A⁻¹ ^ b = A ^ (-(b : ℤ)); rw [zpow_neg, zpow_natCast, inv_pow]
  have hstep_ifd : ∀ (m a b : ℕ) (v : Fin b → Space 3) (p : ℝ × Space 3) (w : Fin (m + 1) → ℝ × Space 3),
      iteratedFDeriv ℝ (m + 1) (G a b v) p w =
        (w (Fin.last m)).1 • iteratedFDeriv ℝ m (G (a + 1) b v) p (Fin.init w) +
        iteratedFDeriv ℝ m (G a (b + 1) (Fin.cons (w (Fin.last m)).2 v)) p (Fin.init w) := by
    intro m a b v p w
    have hdir : (fun q => fderiv ℝ (G a b v) q (w (Fin.last m))) =
        (fun q => (w (Fin.last m)).1 • G (a + 1) b v q) + G a (b + 1) (Fin.cons (w (Fin.last m)).2 v) :=
      funext fun q => (hG_smooth_and_fd a b v).2 q (w (Fin.last m))
    have hifd_dir : iteratedFDeriv ℝ (m + 1) (G a b v) p w =
        iteratedFDeriv ℝ m (fun q => fderiv ℝ (G a b v) q (w (Fin.last m))) p (Fin.init w) := by
      rw [iteratedFDeriv_succ_apply_right]
      have hL := (ContinuousLinearMap.apply ℝ ℂ (w (Fin.last m))).iteratedFDeriv_comp_left
        (((hG_smooth_and_fd a b v).1.fderiv_right (m := (∞ : WithTop ℕ∞)) (by simp)).contDiffAt (x := p))
        (i := m) (by simp)
      exact (congr_arg (fun M => M (Fin.init w)) hL).symm
    rw [hifd_dir, hdir]
    have hadd := iteratedFDeriv_add_apply
      (((hG_smooth_and_fd (a + 1) b v).1.const_smul (w (Fin.last m)).1).contDiffAt.of_le (by simp))
      ((hG_smooth_and_fd a (b + 1) (Fin.cons (w (Fin.last m)).2 v)).1.contDiffAt.of_le (by simp))
      (i := m) (x := p)
    have hsm := iteratedFDeriv_const_smul_apply
      ((hG_smooth_and_fd (a + 1) b v).1.contDiffAt.of_le (by simp)) (a := (w (Fin.last m)).1) (i := m) (x := p)
    rw [hadd, add_apply]
    change iteratedFDeriv ℝ m ((w (Fin.last m)).1 • G (a + 1) b v) p (Fin.init w) + _ = _
    rw [hsm, smul_apply]
  constructor
  · -- Forward direction
    intro k
    let M : ℝ := ∑ a ∈ Finset.range (k + 1), ∑ b ∈ Finset.range (k + 1 - a),
      A ^ (-(b : ℤ)) * ‖iteratedDeriv a (fun r => iteratedFDeriv ℝ b (h r) (θ + ε • z₀)) ρ₀‖
    have hM_nn : 0 ≤ M := Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
      mul_nonneg (zpow_nonneg hA.le _) (norm_nonneg _)
    have hM_ge : ∀ a b : ℕ, a + b ≤ k →
        A ^ (-(b : ℤ)) * ‖iteratedDeriv a (fun r => iteratedFDeriv ℝ b (h r) (θ + ε • z₀)) ρ₀‖ ≤ M := by
      intro a b hab
      have ha : a ∈ Finset.range (k + 1) := Finset.mem_range.2 (by omega)
      have hb : b ∈ Finset.range (k + 1 - a) := Finset.mem_range.2 (by omega)
      have h1 : A ^ (-(b : ℤ)) * ‖iteratedDeriv a (fun r => iteratedFDeriv ℝ b (h r) (θ + ε • z₀)) ρ₀‖ ≤
          ∑ b' ∈ Finset.range (k + 1 - a),
            A ^ (-(b' : ℤ)) * ‖iteratedDeriv a (fun r => iteratedFDeriv ℝ b' (h r) (θ + ε • z₀)) ρ₀‖ :=
        Finset.single_le_sum (f := fun b' : ℕ =>
            A ^ (-(b' : ℤ)) * ‖iteratedDeriv a (fun r => iteratedFDeriv ℝ b' (h r) (θ + ε • z₀)) ρ₀‖)
          (fun b' _ => mul_nonneg (zpow_nonneg hA.le _) (norm_nonneg _)) hb
      exact h1.trans (Finset.single_le_sum (f := fun a' : ℕ =>
        ∑ b' ∈ Finset.range (k + 1 - a'),
          A ^ (-(b' : ℤ)) * ‖iteratedDeriv a' (fun r => iteratedFDeriv ℝ b' (h r) (θ + ε • z₀)) ρ₀‖)
        (fun a' _ => Finset.sum_nonneg fun b' _ => mul_nonneg (zpow_nonneg hA.le _) (norm_nonneg _)) ha)
    have hind : ∀ (m a b : ℕ) (v : Fin b → Space 3), a + b + m ≤ k →
        ‖iteratedFDeriv ℝ m (G a b v) (ρ₀, z₀)‖ ≤ (2 : ℝ) ^ m * M * ∏ i : Fin b, ‖v i‖ := by
      intro m
      induction m with
      | zero =>
        intro a b v hab
        rw [norm_iteratedFDeriv_zero, pow_zero, one_mul, hG_eval, norm_smul,
          Real.norm_of_nonneg (zpow_nonneg hA.le _)]
        have hop := ContinuousMultilinearMap.le_opNorm
          (iteratedDeriv a (fun r => iteratedFDeriv ℝ b (h r) (θ + ε • z₀)) ρ₀) v
        calc A ^ (-(b : ℤ)) * ‖iteratedDeriv a (fun r => iteratedFDeriv ℝ b (h r) (θ + ε • z₀)) ρ₀ v‖
            ≤ A ^ (-(b : ℤ)) * (‖iteratedDeriv a (fun r => iteratedFDeriv ℝ b (h r) (θ + ε • z₀)) ρ₀‖ *
                ∏ i : Fin b, ‖v i‖) := mul_le_mul_of_nonneg_left hop (zpow_nonneg hA.le _)
          _ = (A ^ (-(b : ℤ)) * ‖iteratedDeriv a (fun r => iteratedFDeriv ℝ b (h r) (θ + ε • z₀)) ρ₀‖) *
                ∏ i : Fin b, ‖v i‖ := by ring
          _ ≤ M * ∏ i : Fin b, ‖v i‖ :=
              mul_le_mul_of_nonneg_right (hM_ge a b (by omega)) (Finset.prod_nonneg fun _ _ => norm_nonneg _)
      | succ m ihm =>
        intro a b v hab
        rw [ContinuousMultilinearMap.opNorm_le_iff (by positivity)]
        intro w
        rw [hstep_ifd]
        have hbd1 := ihm (a + 1) b v (by omega)
        have hbd2 := ihm a (b + 1) (Fin.cons (w (Fin.last m)).2 v) (by omega)
        have hop1 := ContinuousMultilinearMap.le_opNorm (iteratedFDeriv ℝ m (G (a + 1) b v) (ρ₀, z₀)) (Fin.init w)
        have hop2 := ContinuousMultilinearMap.le_opNorm (iteratedFDeriv ℝ m (G a (b + 1) (Fin.cons (w (Fin.last m)).2 v)) (ρ₀, z₀)) (Fin.init w)
        have hwL_1 : ‖(w (Fin.last m)).1‖ ≤ ‖w (Fin.last m)‖ := le_max_left _ _
        have hwL_2 : ‖(w (Fin.last m)).2‖ ≤ ‖w (Fin.last m)‖ := le_max_right _ _
        have hprod_w : (∏ i : Fin m, ‖Fin.init w i‖) * ‖w (Fin.last m)‖ = ∏ i : Fin (m + 1), ‖w i‖ :=
          (Fin.prod_univ_castSucc (fun i => ‖w i‖)).symm
        have hprod_v2 : (∏ i : Fin (b + 1), ‖(Fin.cons (w (Fin.last m)).2 v : Fin (b + 1) → Space 3) i‖) =
            ‖(w (Fin.last m)).2‖ * ∏ i : Fin b, ‖v i‖ := by
          rw [Fin.prod_univ_succ]; simp [Fin.cons_zero, Fin.cons_succ]
        rw [hprod_v2] at hbd2
        have ht1 : ‖(w (Fin.last m)).1 • iteratedFDeriv ℝ m (G (a + 1) b v) (ρ₀, z₀) (Fin.init w)‖ ≤
            (2 : ℝ) ^ m * M * (∏ i : Fin b, ‖v i‖) * ∏ i : Fin (m + 1), ‖w i‖ := by
          rw [norm_smul]
          calc ‖(w (Fin.last m)).1‖ * ‖iteratedFDeriv ℝ m (G (a + 1) b v) (ρ₀, z₀) (Fin.init w)‖
              ≤ ‖w (Fin.last m)‖ * (((2 : ℝ) ^ m * M * ∏ i : Fin b, ‖v i‖) * ∏ i : Fin m, ‖Fin.init w i‖) :=
                mul_le_mul hwL_1 (hop1.trans (mul_le_mul_of_nonneg_right hbd1 (Finset.prod_nonneg fun _ _ => norm_nonneg _)))
                  (norm_nonneg _) (norm_nonneg _)
            _ = (2 : ℝ) ^ m * M * (∏ i : Fin b, ‖v i‖) * ((∏ i : Fin m, ‖Fin.init w i‖) * ‖w (Fin.last m)‖) := by ring
            _ = _ := by rw [hprod_w]
        have ht2 : ‖iteratedFDeriv ℝ m (G a (b + 1) (Fin.cons (w (Fin.last m)).2 v)) (ρ₀, z₀) (Fin.init w)‖ ≤
            (2 : ℝ) ^ m * M * (∏ i : Fin b, ‖v i‖) * ∏ i : Fin (m + 1), ‖w i‖ := by
          calc _ ≤ ((2 : ℝ) ^ m * M * (‖(w (Fin.last m)).2‖ * ∏ i : Fin b, ‖v i‖)) * ∏ i : Fin m, ‖Fin.init w i‖ :=
                hop2.trans (mul_le_mul_of_nonneg_right hbd2 (Finset.prod_nonneg fun _ _ => norm_nonneg _))
            _ ≤ ((2 : ℝ) ^ m * M * (‖w (Fin.last m)‖ * ∏ i : Fin b, ‖v i‖)) * ∏ i : Fin m, ‖Fin.init w i‖ := by
                refine mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hwL_2
                    (Finset.prod_nonneg fun _ _ => norm_nonneg _)) (by positivity))
                  (Finset.prod_nonneg fun _ _ => norm_nonneg _)
            _ = (2 : ℝ) ^ m * M * (∏ i : Fin b, ‖v i‖) * ((∏ i : Fin m, ‖Fin.init w i‖) * ‖w (Fin.last m)‖) := by ring
            _ = _ := by rw [hprod_w]
        calc ‖_ + _‖ ≤ ‖_‖ + ‖_‖ := norm_add_le _ _
          _ ≤ (2 : ℝ) ^ m * M * (∏ i : Fin b, ‖v i‖) * ∏ i : Fin (m + 1), ‖w i‖ +
              (2 : ℝ) ^ m * M * (∏ i : Fin b, ‖v i‖) * ∏ i : Fin (m + 1), ‖w i‖ := add_le_add ht1 ht2
          _ = (2 : ℝ) ^ (m + 1) * M * (∏ i : Fin b, ‖v i‖) * ∏ i : Fin (m + 1), ‖w i‖ := by rw [pow_succ]; ring
    have hG0 : G 0 0 Fin.elim0 = H_sc := by
      ext p; simp [G, H_sc, iteratedDeriv_zero, iteratedFDeriv_zero_apply]
    have h0 := hind k 0 0 Fin.elim0 (by omega)
    rw [hG0] at h0
    simpa [H_sc, M, ε] using h0
  · -- Backward direction: prove `‖G a b v (ρ₀, z₀)‖ ≤ ‖D^{a+b} H_sc (ρ₀, z₀)‖ * ∏ i, ‖v i‖`
    have hG_zero_cons : ∀ (a b : ℕ) (v : Fin b → Space 3),
        G a (b + 1) (Fin.cons (0 : Space 3) v) = 0 := by
      intro a b v
      ext p; dsimp [G]
      have hfn : (fun r => iteratedFDeriv ℝ (b + 1) (h r) (θ + ε • p.2)
          (fun i => ε • (Fin.cons (0 : Space 3) v : Fin (b + 1) → Space 3) i)) = fun _ => (0 : ℂ) := by
        ext r
        have h0 : (fun i => ε • (Fin.cons (0 : Space 3) v : Fin (b + 1) → Space 3) i) 0 = 0 := by simp
        exact ContinuousMultilinearMap.map_coord_zero _ 0 h0
      rw [hfn]
      cases a with
      | zero => simp
      | succ n => simp [iteratedDeriv_const]
    have hpull : ∀ (m a b : ℕ) (v : Fin b → Space 3),
        ‖G (a + m) b v (ρ₀, z₀)‖ ≤ ‖iteratedFDeriv ℝ m (G a b v) (ρ₀, z₀)‖ := by
      intro m
      induction m with
      | zero => intro a b v; simp [norm_iteratedFDeriv_zero]
      | succ m ih =>
        intro a b v
        have h1 := ih (a + 1) b v
        rw [show a + 1 + m = a + (m + 1) by omega] at h1
        refine h1.trans ?_
        -- Evaluate `iteratedFDeriv ℝ (m + 1) (G a b v) (ρ₀, z₀)` on `Fin.snoc w ((1, 0))`
        refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _) fun w => ?_
        let w' : Fin (m + 1) → ℝ × Space 3 := Fin.snoc w ((1 : ℝ), (0 : Space 3))
        have hlast : w' (Fin.last m) = ((1 : ℝ), (0 : Space 3)) := Fin.snoc_last _ _
        have hinit : Fin.init w' = w := Fin.init_snoc _ _
        have hst := hstep_ifd m a b v (ρ₀, z₀) w'
        rw [hlast, hinit, one_smul, hG_zero_cons] at hst
        have hzero_ifd : iteratedFDeriv ℝ m (0 : ℝ × Space 3 → ℂ) (ρ₀, z₀) w = 0 := by
          change iteratedFDeriv ℝ m (fun _ : ℝ × Space 3 => (0 : ℂ)) (ρ₀, z₀) w = 0
          cases m with
          | zero => simp
          | succ n => rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero n)]; simp
        rw [hzero_ifd, add_zero] at hst
        rw [← hst]
        have hop := ContinuousMultilinearMap.le_opNorm (iteratedFDeriv ℝ (m + 1) (G a b v) (ρ₀, z₀)) w'
        have hprod : ∏ i : Fin (m + 1), ‖w' i‖ = ∏ i : Fin m, ‖w i‖ := by
          rw [Fin.prod_univ_castSucc, hlast]
          have hinit_i : ∀ i : Fin m, w' i.castSucc = w i := fun i => Fin.snoc_castSucc _ _ i
          simp_rw [hinit_i]
          have hnorm1 : ‖((1 : ℝ), (0 : Space 3))‖ = 1 := by simp [Prod.norm_def]
          rw [hnorm1, mul_one]
        rwa [hprod] at hop
    have hpull_b : ∀ (b a : ℕ) (v : Fin b → Space 3),
        ‖iteratedFDeriv ℝ a (G 0 b v) (ρ₀, z₀)‖ ≤
          ‖iteratedFDeriv ℝ (a + b) (G 0 0 Fin.elim0) (ρ₀, z₀)‖ * ∏ i : Fin b, ‖v i‖ := by
      intro b
      induction b with
      | zero =>
        intro a v
        have hv0 : v = Fin.elim0 := funext fun i => i.elim0
        rw [hv0]; simp
      | succ b ih =>
        intro a v
        have hstep_b : ‖iteratedFDeriv ℝ a (G 0 (b + 1) v) (ρ₀, z₀)‖ ≤
            ‖iteratedFDeriv ℝ (a + 1) (G 0 b (Fin.tail v)) (ρ₀, z₀)‖ * ‖v 0‖ := by
          have hv_eq : v = Fin.cons (v 0) (Fin.tail v) := (Fin.cons_self_tail v).symm
          conv_lhs => rw [hv_eq]
          refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun w => ?_
          let w' : Fin (a + 1) → ℝ × Space 3 := Fin.snoc w ((0 : ℝ), v 0)
          have hlast : w' (Fin.last a) = ((0 : ℝ), v 0) := Fin.snoc_last _ _
          have hinit : Fin.init w' = w := Fin.init_snoc _ _
          have hst := hstep_ifd a 0 b (Fin.tail v) (ρ₀, z₀) w'
          rw [hlast, hinit, zero_smul, zero_add] at hst
          rw [← hst]
          have hop := ContinuousMultilinearMap.le_opNorm
            (iteratedFDeriv ℝ (a + 1) (G 0 b (Fin.tail v)) (ρ₀, z₀)) w'
          have hprod : ∏ i : Fin (a + 1), ‖w' i‖ = (∏ i : Fin a, ‖w i‖) * ‖v 0‖ := by
            rw [Fin.prod_univ_castSucc, hlast]
            have hinit_i : ∀ i : Fin a, w' i.castSucc = w i := fun i => Fin.snoc_castSucc _ _ i
            simp_rw [hinit_i]
            have hnorm0 : ‖((0 : ℝ), v 0)‖ = ‖v 0‖ := by simp [Prod.norm_def]
            rw [hnorm0]
          rw [hprod] at hop
          calc ‖iteratedFDeriv ℝ (a + 1) (G 0 b (Fin.tail v)) (ρ₀, z₀) w'‖
              ≤ ‖iteratedFDeriv ℝ (a + 1) (G 0 b (Fin.tail v)) (ρ₀, z₀)‖ * ((∏ i : Fin a, ‖w i‖) * ‖v 0‖) := hop
            _ = (‖iteratedFDeriv ℝ (a + 1) (G 0 b (Fin.tail v)) (ρ₀, z₀)‖ * ‖v 0‖) * ∏ i : Fin a, ‖w i‖ := by ring
        refine hstep_b.trans ?_
        have h1 := ih (a + 1) (Fin.tail v)
        rw [show a + 1 + b = a + (b + 1) by omega] at h1
        have hprod_v : (∏ i : Fin b, ‖Fin.tail v i‖) * ‖v 0‖ = ∏ i : Fin (b + 1), ‖v i‖ := by
          rw [Fin.prod_univ_succ, mul_comm]; rfl
        calc ‖iteratedFDeriv ℝ (a + 1) (G 0 b (Fin.tail v)) (ρ₀, z₀)‖ * ‖v 0‖
            ≤ (‖iteratedFDeriv ℝ (a + (b + 1)) (G 0 0 Fin.elim0) (ρ₀, z₀)‖ *
                ∏ i : Fin b, ‖Fin.tail v i‖) * ‖v 0‖ :=
              mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
          _ = ‖iteratedFDeriv ℝ (a + (b + 1)) (G 0 0 Fin.elim0) (ρ₀, z₀)‖ *
                ((∏ i : Fin b, ‖Fin.tail v i‖) * ‖v 0‖) := by ring
          _ = ‖iteratedFDeriv ℝ (a + (b + 1)) (G 0 0 Fin.elim0) (ρ₀, z₀)‖ *
                ∏ i : Fin (b + 1), ‖v i‖ := by rw [hprod_v]
    have hG0 : G 0 0 Fin.elim0 = H_sc := by
      ext p; simp [G, H_sc, iteratedDeriv_zero, iteratedFDeriv_zero_apply]
    intro a b
    have hpos : 0 < A ^ (-(b : ℤ)) := zpow_pos hA _
    rw [← le_div_iff₀' hpos]
    refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v => ?_
    rw [div_mul_eq_mul_div, le_div_iff₀' hpos]
    have hev := hG_eval a b v (ρ₀, z₀)
    have hnorm_ev : A ^ (-(b : ℤ)) *
        ‖iteratedDeriv a (fun r => iteratedFDeriv ℝ b (h r) (θ + ε • z₀)) ρ₀ v‖ =
        ‖G a b v (ρ₀, z₀)‖ := by
      rw [hev, norm_smul, Real.norm_of_nonneg hpos.le]
    rw [hnorm_ev]
    have h1 := hpull a 0 b v
    rw [zero_add] at h1
    have h2 := hpull_b b a v
    rw [hG0] at h2
    exact h1.trans h2

/-! ### 4. Forward Chart Map `vChart` & Sobolev Bound (`chart_forward_single`) -/

/-- Single-direction chart pullback `v_{P, θ}(ξ)` on `Space 3`, zero outside `K_dom`. -/
def vChart (c₀ C₀ : ℝ) (P P_star : Param 3) (A : ℝ) (θ e₁ e₂ : Space 3)
    (lam : Space 3 → ℝ) (h : ℝ → Space 3 → ℂ) (ξ : Space 3) : ℂ :=
  if ξ 0 ∈ Icc (c₀ / 4) (2 * C₀ + 2) ∧ ξ 1 ^ 2 + ξ 2 ^ 2 ≤ (3 * ξ 0) ^ 2 then
    ((jHalfAux (ξ, A⁻¹) : ℝ) : ℂ) * ((lam (chartOmega A θ e₁ e₂ ξ) : ℝ) : ℂ) *
      ePhase (-chartQPhase P P_star A θ ξ) * h (ξ 0) (chartOmega A θ e₁ e₂ ξ)
  else 0

/-- Smoothness, compact support, and exact cone support of `vChart`. -/
lemma vChart_contDiff_and_support
    (c₀ C₀ : ℝ) (hc₀ : 0 < c₀) (hc₀C₀ : c₀ < C₀)
    (P P_star : Param 3) (A : ℝ) (hA : 20 ≤ A)
    (θ e₁ e₂ : Space 3)
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (hθ : ‖θ‖ = 1)
    (h12 : inner ℝ e₁ e₂ = 0) (h1θ : inner ℝ e₁ θ = 0) (h2θ : inner ℝ e₂ θ = 0)
    (lam : Space 3 → ℝ) (hlam_cd : ContDiff ℝ (∞ : WithTop ℕ∞) lam)
    (hlam_supp : ∀ x : Space 3, 2 / A ≤ ‖x - θ‖ → lam x = 0)
    (h : ℝ → Space 3 → ℂ)
    (hh_cd : ContDiff ℝ (∞ : WithTop ℕ∞) (fun p : ℝ × Space 3 => h p.1 p.2))
    (hh_supp : ∀ ρ : ℝ, ρ ∉ Icc (c₀ / 2) (2 * C₀) → ∀ u : Space 3, h ρ u = 0) :
    let v := vChart c₀ C₀ P P_star A θ e₁ e₂ lam h
    ContDiff ℝ (∞ : WithTop ℕ∞) v ∧
    HasCompactSupport v ∧
    (∀ ξ : Space 3, ¬(ξ 0 ∈ Icc (c₀ / 2) (2 * C₀) ∧ ξ 1 ^ 2 + ξ 2 ^ 2 ≤ (2 * ξ 0) ^ 2) → v ξ = 0) := by
  have hA_pos : 0 < A := by linarith
  have hvanish : ∀ ξ : Space 3,
      ¬(ξ 0 ∈ Icc (c₀ / 2) (2 * C₀) ∧ ξ 1 ^ 2 + ξ 2 ^ 2 ≤ (2 * ξ 0) ^ 2) →
        vChart c₀ C₀ P P_star A θ e₁ e₂ lam h ξ = 0 := by
    intro ξ hnot
    unfold vChart
    split_ifs with hdom
    · by_cases hρ : ξ 0 ∈ Icc (c₀ / 2) (2 * C₀)
      · have hgt : (2 * ξ 0) ^ 2 < ξ 1 ^ 2 + ξ 2 ^ 2 := by
          by_contra hle; push Not at hle; exact hnot ⟨hρ, hle⟩
        have hρ_pos : 0 < ξ 0 := by linarith [hρ.1]
        have hdom1 : (ξ 1 ^ 2 + ξ 2 ^ 2) / (A * ξ 0) ^ 2 ≤ 1 := by
          rw [div_le_one (sq_pos_of_pos (mul_pos hA_pos hρ_pos))]
          have hA2 : (400 : ℝ) ≤ A ^ 2 := by nlinarith
          have : (3 * ξ 0) ^ 2 ≤ (A * ξ 0) ^ 2 := by rw [mul_pow, mul_pow]; nlinarith [sq_nonneg (ξ 0)]
          linarith [hdom.2]
        have hdist : 2 / A ≤ ‖chartOmega A θ e₁ e₂ ξ - θ‖ := by
          -- Project `chartOmega - θ` onto `e₁, e₂`: `‖u‖² ≥ ⟨u, e₁⟩² + ⟨u, e₂⟩²`
          let u := chartOmega A θ e₁ e₂ ξ - θ
          have hθ1 : inner ℝ θ e₁ = 0 := by rw [real_inner_comm]; exact h1θ
          have hθ2 : inner ℝ θ e₂ = 0 := by rw [real_inner_comm]; exact h2θ
          have h21 : inner ℝ e₂ e₁ = 0 := by rw [real_inner_comm]; exact h12
          have hw0 : chartW ξ 0 = ξ 1 := rfl
          have hw1 : chartW ξ 1 = ξ 2 := rfl
          have hu1 : inner ℝ u e₁ = ξ 1 / (A * ξ 0) := by
            dsimp [u]; unfold chartOmega ω_chart
            rw [hw0, hw1, inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
              inner_add_left, real_inner_smul_left, real_inner_smul_left,
              hθ1, real_inner_self_eq_norm_sq, he₁, h21]
            ring
          have hu2 : inner ℝ u e₂ = ξ 2 / (A * ξ 0) := by
            dsimp [u]; unfold chartOmega ω_chart
            rw [hw0, hw1, inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
              inner_add_left, real_inner_smul_left, real_inner_smul_left,
              hθ2, real_inner_self_eq_norm_sq, he₂, h12]
            ring
          have hbessel : inner ℝ u e₁ ^ 2 + inner ℝ u e₂ ^ 2 ≤ ‖u‖ ^ 2 := by
            have h0 : 0 ≤ ‖u - inner ℝ u e₁ • e₁ - inner ℝ u e₂ • e₂‖ ^ 2 := sq_nonneg _
            rw [← real_inner_self_eq_norm_sq] at h0
            simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
              real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs, he₁, he₂, mul_one, sq_abs,
              h12, h21, real_inner_comm u e₁, real_inner_comm u e₂] at h0
            nlinarith
          have hsq : (2 / A) ^ 2 ≤ ‖u‖ ^ 2 := by
            rw [hu1, hu2] at hbessel
            have h1 : (2 / A) ^ 2 ≤ (ξ 1 / (A * ξ 0)) ^ 2 + (ξ 2 / (A * ξ 0)) ^ 2 := by
              rw [div_pow, div_pow, div_pow, ← add_div, div_le_div_iff₀ (sq_pos_of_pos hA_pos)
                (sq_pos_of_pos (mul_pos hA_pos hρ_pos))]
              nlinarith [sq_pos_of_pos hA_pos]
            linarith
          exact le_of_sq_le_sq hsq (norm_nonneg u)
        rw [hlam_supp _ hdist]; simp
      · rw [hh_supp (ξ 0) hρ]; simp
    · rfl
  -- Smoothness: locally agrees with either `0` or the smooth formula on `U_open`
  let U_open : Set (Space 3) :=
    {x : Space 3 | c₀ / 4 < x 0 ∧ x 0 < 2 * C₀ + 2 ∧ x 1 ^ 2 + x 2 ^ 2 < (3 * x 0) ^ 2}
  have hU_open : IsOpen U_open :=
    (isOpen_lt continuous_const (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0)).inter
      ((isOpen_lt (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0) continuous_const).inter
        (isOpen_lt (((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 1).pow 2).add
            ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2).pow 2))
          ((continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0)).pow 2)))
  let V_zero : Set (Space 3) :=
    {x : Space 3 | x 0 < c₀ / 2 ∨ 2 * C₀ < x 0 ∨ (2 * x 0) ^ 2 < x 1 ^ 2 + x 2 ^ 2}
  have hV_open : IsOpen V_zero :=
    (isOpen_lt (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0) continuous_const).union
      ((isOpen_lt continuous_const (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0)).union
        (isOpen_lt ((continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0)).pow 2)
          (((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 1).pow 2).add
            ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2).pow 2))))
  have hcd_smooth_expr : ContDiffOn ℝ (∞ : WithTop ℕ∞)
      (fun ξ : Space 3 =>
        ((jHalfAux (ξ, A⁻¹) : ℝ) : ℂ) * ((lam (chartOmega A θ e₁ e₂ ξ) : ℝ) : ℂ) *
          ePhase (-chartQPhase P P_star A θ ξ) * h (ξ 0) (chartOmega A θ e₁ e₂ ξ)) U_open := by
    have hx0 : ContDiff ℝ (∞ : WithTop ℕ∞) (fun x : Space 3 => x 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff
    have hx1 : ContDiff ℝ (∞ : WithTop ℕ∞) (fun x : Space 3 => x 1) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff
    have hx2 : ContDiff ℝ (∞ : WithTop ℕ∞) (fun x : Space 3 => x 2) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff
    have hrad : ContDiffOn ℝ (∞ : WithTop ℕ∞)
        (fun x : Space 3 => 1 - (A⁻¹) ^ 2 * (x 1 ^ 2 + x 2 ^ 2) / x 0 ^ 2) U_open :=
      contDiffOn_const.sub ((contDiff_const.mul ((hx1.pow 2).add (hx2.pow 2))).contDiffOn.div
        (hx0.pow 2).contDiffOn fun x hx => pow_ne_zero 2 (by linarith [hx.1]))
    have hrad_pos : ∀ x ∈ U_open, 0 < 1 - (A⁻¹) ^ 2 * (x 1 ^ 2 + x 2 ^ 2) / x 0 ^ 2 := fun x hx => by
      have hρ : 0 < x 0 := by linarith [hx.1]
      have hrew : (A⁻¹) ^ 2 * (x 1 ^ 2 + x 2 ^ 2) / x 0 ^ 2 = (x 1 ^ 2 + x 2 ^ 2) / (A * x 0) ^ 2 := by
        field_simp [hA_pos.ne', hρ.ne']
      rw [hrew, sub_pos, div_lt_one (sq_pos_of_pos (mul_pos hA_pos hρ))]
      have hA2 : (400 : ℝ) ≤ A ^ 2 := by nlinarith
      have : (3 * x 0) ^ 2 < (A * x 0) ^ 2 := by rw [mul_pow, mul_pow]; nlinarith [sq_pos_of_pos hρ]
      linarith [hx.2.2]
    have hjH : ContDiffOn ℝ (∞ : WithTop ℕ∞) (fun x : Space 3 => jHalfAux (x, A⁻¹)) U_open := by
      have heq : Set.EqOn (fun x : Space 3 => jHalfAux (x, A⁻¹))
          (fun x : Space 3 => (x 0)⁻¹ * (1 - (A⁻¹) ^ 2 * (x 1 ^ 2 + x 2 ^ 2) / x 0 ^ 2) ^ (-(1 / 4 : ℝ))) U_open := by
        intro x _; simp [jHalfAux]
      exact ((hx0.contDiffOn.inv fun x hx => by linarith [hx.1]).mul
        (hrad.rpow_const_of_ne fun x hx => (hrad_pos x hx).ne')).congr heq
    have hom : ContDiffOn ℝ (∞ : WithTop ℕ∞) (fun x : Space 3 => chartOmega A θ e₁ e₂ x) U_open := by
      have heq : Set.EqOn (fun x : Space 3 => chartOmega A θ e₁ e₂ x)
          (fun x : Space 3 =>
            Real.sqrt (1 - (A⁻¹) ^ 2 * (x 1 ^ 2 + x 2 ^ 2) / x 0 ^ 2) • θ +
              (A * x 0)⁻¹ • (x 1 • e₁ + x 2 • e₂)) U_open := by
        intro x hx
        have hρ : 0 < x 0 := by linarith [hx.1]
        have hrew : (A⁻¹) ^ 2 * (x 1 ^ 2 + x 2 ^ 2) / x 0 ^ 2 = (x 1 ^ 2 + x 2 ^ 2) / (A * x 0) ^ 2 := by
          field_simp [hA_pos.ne', hρ.ne']
        dsimp only; unfold chartOmega ω_chart
        rw [chartW_norm_sq, hrew]; simp [chartW, toL2]
      refine (((hrad.sqrt fun x hx => (hrad_pos x hx).ne').smul contDiffOn_const).add
        (((contDiffOn_const.mul hx0.contDiffOn).inv fun x hx => mul_ne_zero hA_pos.ne' (by linarith [hx.1])).smul
          ((hx1.contDiffOn.smul contDiffOn_const).add (hx2.contDiffOn.smul contDiffOn_const)))).congr heq
    have hq : ContDiffOn ℝ (∞ : WithTop ℕ∞) (fun x : Space 3 => -chartQPhase P P_star A θ x) U_open := by
      have heq : Set.EqOn (fun x : Space 3 => -chartQPhase P P_star A θ x)
          (fun x : Space 3 => -(inner ℝ (P.1 - P_star.1) θ * x 0 *
            (Real.sqrt (1 - (A⁻¹) ^ 2 * (x 1 ^ 2 + x 2 ^ 2) / x 0 ^ 2) - 1))) U_open := by
        intro x hx
        have hρ : 0 < x 0 := by linarith [hx.1]
        have hrew : (A⁻¹) ^ 2 * (x 1 ^ 2 + x 2 ^ 2) / x 0 ^ 2 = (x 1 ^ 2 + x 2 ^ 2) / (A * x 0) ^ 2 := by
          field_simp [hA_pos.ne', hρ.ne']
        dsimp only; unfold chartQPhase; rw [hrew]
      exact (((contDiffOn_const.mul hx0.contDiffOn).mul
        ((hrad.sqrt fun x hx => (hrad_pos x hx).ne').sub contDiffOn_const)).neg).congr heq
    have he_cd : ContDiff ℝ (∞ : WithTop ℕ∞) ePhase := by
      unfold ePhase; exact Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff)
    have h1 := Complex.ofRealCLM.contDiff.comp_contDiffOn hjH
    have h2 := Complex.ofRealCLM.contDiff.comp_contDiffOn (hlam_cd.comp_contDiffOn hom)
    have h3 := he_cd.comp_contDiffOn hq
    have h4 := hh_cd.comp_contDiffOn (hx0.contDiffOn.prodMk hom)
    exact ((h1.mul h2).mul h3).mul h4
  have hcd : ContDiff ℝ (∞ : WithTop ℕ∞) (vChart c₀ C₀ P P_star A θ e₁ e₂ lam h) := by
    rw [contDiff_iff_contDiffAt]
    intro ξ
    by_cases hU : ξ ∈ U_open
    · have hEv : vChart c₀ C₀ P P_star A θ e₁ e₂ lam h =ᶠ[nhds ξ]
          fun x => ((jHalfAux (x, A⁻¹) : ℝ) : ℂ) * ((lam (chartOmega A θ e₁ e₂ x) : ℝ) : ℂ) *
            ePhase (-chartQPhase P P_star A θ x) * h (x 0) (chartOmega A θ e₁ e₂ x) := by
        filter_upwards [hU_open.mem_nhds hU] with x hx
        unfold vChart
        rw [if_pos ⟨⟨hx.1.le, hx.2.1.le⟩, hx.2.2.le⟩]
      exact (hcd_smooth_expr.contDiffAt (hU_open.mem_nhds hU)).congr_of_eventuallyEq hEv
    · have hV : ξ ∈ V_zero := by
        by_contra hnotV
        simp only [V_zero, Set.mem_setOf_eq, not_or, not_lt] at hnotV
        apply hU
        refine ⟨by linarith [hnotV.1], by linarith [hnotV.2.1], ?_⟩
        have hρ : 0 < ξ 0 := by linarith [hnotV.1]
        nlinarith [hnotV.2.2, sq_pos_of_pos hρ]
      have hEv : vChart c₀ C₀ P P_star A θ e₁ e₂ lam h =ᶠ[nhds ξ] fun _ => (0 : ℂ) := by
        filter_upwards [hV_open.mem_nhds hV] with x hx
        refine hvanish x fun hgood => ?_
        rcases hx with h1 | h2 | h3
        · linarith [hgood.1.1]
        · linarith [hgood.1.2]
        · linarith [hgood.2]
      exact contDiffAt_const.congr_of_eventuallyEq hEv
  have hcs : HasCompactSupport (vChart c₀ C₀ P P_star A θ e₁ e₂ lam h) := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Space 3) (6 * C₀)) ?_
    intro ξ hξ
    simp only [Function.mem_support, ne_eq] at hξ
    have hgood : ξ 0 ∈ Icc (c₀ / 2) (2 * C₀) ∧ ξ 1 ^ 2 + ξ 2 ^ 2 ≤ (2 * ξ 0) ^ 2 := by
      by_contra hnot; exact hξ (hvanish ξ hnot)
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖ξ‖ ^ 2 ≤ (6 * C₀) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp only [Real.norm_eq_abs, sq_abs]
      have hρ0 : 0 ≤ ξ 0 := by linarith [hgood.1.1]
      have hρ2 : ξ 0 ≤ 2 * C₀ := hgood.1.2
      nlinarith [hgood.2]
    exact le_of_sq_le_sq hsq (by linarith)
  exact ⟨hcd, hcs, hvanish⟩

/-- Fubini factorization of `Space 3` as `ℝ × EuclideanSpace ℝ (Fin 2)` via `ξ ↦ (ξ 0, chartW ξ)`. -/
lemma integral_space3_eq_iterated_chartW (f : Space 3 → ℝ)
    (hf : Integrable f volume) :
    (∫ ξ : Space 3, f ξ) =
      ∫ ρ : ℝ, ∫ w : EuclideanSpace ℝ (Fin 2), f (toL3 ![ρ, w 0, w 1]) := by
  let e3 : (Fin 3 → ℝ) ≃ᵐ ℝ × (Fin 2 → ℝ) :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0
  have hmp_e3 : MeasurePreserving e3 volume (volume.prod volume) :=
    MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0
  let e_to3 : (Fin 3 → ℝ) ≃ᵐ Space 3 := (PiLp.homeomorph 2 (fun _ : Fin 3 => ℝ)).symm.toMeasurableEquiv
  have hmp_to3 : MeasurePreserving e_to3 volume volume := PiLp.volume_preserving_toLp (Fin 3)
  let e_to2 : (Fin 2 → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin 2) :=
    (PiLp.homeomorph 2 (fun _ : Fin 2 => ℝ)).symm.toMeasurableEquiv
  have hmp_to2 : MeasurePreserving e_to2 volume volume := PiLp.volume_preserving_toLp (Fin 2)
  let Φ : ℝ × EuclideanSpace ℝ (Fin 2) ≃ᵐ Space 3 :=
    ((MeasurableEquiv.refl ℝ).prodCongr e_to2.symm).trans (e3.symm.trans e_to3)
  have hmp_Φ : MeasurePreserving Φ (volume.prod volume) volume :=
    ((MeasurePreserving.id volume).prod hmp_to2.symm).trans (hmp_e3.symm.trans hmp_to3)
  have hΦ_apply : ∀ (ρ : ℝ) (w : EuclideanSpace ℝ (Fin 2)),
      Φ (ρ, w) = toL3 ![ρ, w 0, w 1] := by
    intro ρ w
    ext i; fin_cases i <;> rfl
  have hcomp := hmp_Φ.integral_comp Φ.measurableEmbedding f
  rw [← hcomp]
  have hf_prod : Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin 2) => f (Φ p)) (volume.prod volume) :=
    (hmp_Φ.integrable_comp_emb Φ.measurableEmbedding).2 hf
  rw [integral_prod _ hf_prod]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ρ => ?_)
  refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
  dsimp only
  rw [hΦ_apply]

/-- Real-valued version of `sphere_hemisphere_integral`. -/
lemma sphere_hemisphere_integral_real
    (hArch : ∀ (e₁ e₂ ν : Space 3),
      ‖e₁‖ = 1 → ‖e₂‖ = 1 → ‖ν‖ = 1 →
      inner ℝ e₁ e₂ = 0 → inner ℝ e₁ ν = 0 → inner ℝ e₂ ν = 0 →
      ∀ (f : Space 3 → ℂ), Continuous f →
        (∫ ω_sph : Metric.sphere (0 : Space 3) 1, f (ω_sph : Space 3) ∂(volume : Measure (Space 3)).toSphere) =
        ∫ u in (-1 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi),
          f (u • ν + Real.sqrt (1 - u ^ 2) • (Real.cos φ • e₁ + Real.sin φ • e₂)))
    {θ e₁ e₂ : Space 3}
    (hθ : ‖θ‖ = 1) (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1)
    (h12 : inner ℝ e₁ e₂ = 0) (h1θ : inner ℝ e₁ θ = 0) (h2θ : inner ℝ e₂ θ = 0)
    {A ρ : ℝ} (hA : 20 ≤ A) (hρ : 0 < ρ)
    (f : Space 3 → ℝ) (hf : Continuous f)
    (hsupp : ∀ u : Space 3, u ∈ unitSphere 3 → 2 / A < ‖u - θ‖ → f u = 0) :
    (∫ ω_sph : Metric.sphere (0 : Space 3) 1, f (ω_sph : Space 3)
        ∂(volume : Measure (Space 3)).toSphere) =
      A ^ (-2 : ℤ) *
        ∫ w : EuclideanSpace ℝ (Fin 2),
          (if ‖w‖ < A * ρ / 2 then J_A A ρ w * f (ω_chart A ρ θ e₁ e₂ w) else 0) := by
  have hc := sphere_hemisphere_integral hArch hθ he₁ he₂ h12 h1θ h2θ hA hρ
    (fun u => (f u : ℂ)) (Complex.continuous_ofReal.comp hf)
    (fun u hu hgt => by simp [hsupp u hu hgt])
  have hL : ((∫ ω_sph : Metric.sphere (0 : Space 3) 1, f (ω_sph : Space 3)
      ∂(volume : Measure (Space 3)).toSphere : ℝ) : ℂ) =
      ∫ ω_sph : Metric.sphere (0 : Space 3) 1, ((f (ω_sph : Space 3) : ℝ) : ℂ)
        ∂(volume : Measure (Space 3)).toSphere := integral_ofReal.symm
  have hR : ((∫ w : EuclideanSpace ℝ (Fin 2),
      (if ‖w‖ < A * ρ / 2 then J_A A ρ w * f (ω_chart A ρ θ e₁ e₂ w) else 0) : ℝ) : ℂ) =
      ∫ w : EuclideanSpace ℝ (Fin 2),
        (if ‖w‖ < A * ρ / 2 then ((J_A A ρ w : ℝ) : ℂ) * ((f (ω_chart A ρ θ e₁ e₂ w) : ℝ) : ℂ) else 0) := by
    have h1 : ((∫ w : EuclideanSpace ℝ (Fin 2),
        (if ‖w‖ < A * ρ / 2 then J_A A ρ w * f (ω_chart A ρ θ e₁ e₂ w) else 0) : ℝ) : ℂ) =
        ∫ w : EuclideanSpace ℝ (Fin 2),
          ((if ‖w‖ < A * ρ / 2 then J_A A ρ w * f (ω_chart A ρ θ e₁ e₂ w) else 0 : ℝ) : ℂ) :=
      integral_ofReal.symm
    rw [h1]
    refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
    dsimp only; split_ifs <;> simp
  have heq : ((∫ ω_sph : Metric.sphere (0 : Space 3) 1, f (ω_sph : Space 3)
      ∂(volume : Measure (Space 3)).toSphere : ℝ) : ℂ) =
      ((A ^ (-2 : ℤ) * ∫ w : EuclideanSpace ℝ (Fin 2),
        (if ‖w‖ < A * ρ / 2 then J_A A ρ w * f (ω_chart A ρ θ e₁ e₂ w) else 0) : ℝ) : ℂ) := by
    rw [hL, hc, Complex.ofReal_mul, hR]
  exact Complex.ofReal_injective heq

/-- Helper: Leibniz bound for `iteratedFDeriv ℝ k (f * g) x` on an open neighborhood. -/
private lemma norm_iteratedFDeriv_mul_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℕ) (f g : E → ℂ) (x : E)
    (hf : ContDiffAt ℝ (∞ : WithTop ℕ∞) f x) (hg : ContDiffAt ℝ (∞ : WithTop ℕ∞) g x) :
    ‖iteratedFDeriv ℝ k (fun y => f y * g y) x‖ ≤
      ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) *
        ‖iteratedFDeriv ℝ i f x‖ * ‖iteratedFDeriv ℝ (k - i) g x‖ := by
  obtain ⟨U₁, hU₁_nhds, hfU₁⟩ := hf.contDiffOn (m := (k : WithTop ℕ∞)) (by simp) (by simp)
  obtain ⟨U₂, hU₂_nhds, hgU₂⟩ := hg.contDiffOn (m := (k : WithTop ℕ∞)) (by simp) (by simp)
  obtain ⟨U, hU_sub, hU_open, hxU⟩ := mem_nhds_iff.1 (Filter.inter_mem hU₁_nhds hU₂_nhds)
  have hfU : ContDiffOn ℝ (k : WithTop ℕ∞) f U := hfU₁.mono (hU_sub.trans Set.inter_subset_left)
  have hgU : ContDiffOn ℝ (k : WithTop ℕ∞) g U := hgU₂.mono (hU_sub.trans Set.inter_subset_right)
  have h := norm_iteratedFDerivWithin_mul_le (𝕜 := ℝ) hfU hgU hU_open.uniqueDiffOn hxU le_rfl
  rw [iteratedFDerivWithin_of_isOpen k hU_open hxU] at h
  refine h.trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
  rw [iteratedFDerivWithin_of_isOpen i hU_open hxU, iteratedFDerivWithin_of_isOpen (k - i) hU_open hxU]

/-- Helper: `iteratedFDeriv ℝ r L x = 0` for any continuous linear map `L` and `2 ≤ r`. -/
private lemma clm_iteratedFDeriv_ge_two {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) (x : E) (r : ℕ) (hr : 2 ≤ r) :
    iteratedFDeriv ℝ r L x = 0 := by
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 2 := ⟨r - 2, by omega⟩
  ext v
  rw [iteratedFDeriv_succ_apply_right]
  have h1 : fderiv ℝ L = fun _ => L := funext fun y => L.fderiv
  rw [h1, iteratedFDeriv_const_of_ne (Nat.succ_ne_zero r')]
  simp

/-- Helper: `‖D^k (Complex.ofReal ∘ f) x‖ ≤ ‖D^k f x‖` for `f : E → ℝ`. -/
private lemma norm_iteratedFDeriv_ofReal_comp_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℕ) (f : E → ℝ) (x : E) (hf : ContDiffAt ℝ (∞ : WithTop ℕ∞) f x) :
    ‖iteratedFDeriv ℝ k (fun y => (f y : ℂ)) x‖ ≤ ‖iteratedFDeriv ℝ k f x‖ := by
  have h := Complex.ofRealCLM.iteratedFDeriv_comp_left hf (i := k) (by simp)
  change ‖iteratedFDeriv ℝ k (Complex.ofRealCLM ∘ f) x‖ ≤ _
  rw [h]
  refine (Complex.ofRealCLM.norm_compContinuousMultilinearMap_le _).trans ?_
  have h1 : ‖Complex.ofRealCLM‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun r => ?_
    simp
  exact mul_le_of_le_one_left (norm_nonneg _) h1

/-- Pointwise derivative bound for `vChart` of every order `k ≤ N`. -/
lemma vChart_deriv_le (c₀ C₀ : ℝ) (hc₀ : 0 < c₀) (hc₀C₀ : c₀ < C₀) (N : ℕ)
    (C_lam : ℕ → ℝ) (hClam_pos : ∀ j, 0 < C_lam j) :
    ∃ C_v : ℝ, 1 ≤ C_v ∧
      ∀ (H A : ℝ) (P P_star : Param 3) (θ e₁ e₂ : Space 3)
        (lam : Space 3 → ℝ) (h : ℝ → Space 3 → ℂ),
        0 ≤ H → 20 ≤ A → euclidParamNorm (P - P_star) < 4 * H →
        ‖e₁‖ = 1 → ‖e₂‖ = 1 → ‖θ‖ = 1 →
        inner ℝ e₁ e₂ = 0 → inner ℝ e₁ θ = 0 → inner ℝ e₂ θ = 0 →
        ContDiff ℝ (∞ : WithTop ℕ∞) lam →
        (∀ x : Space 3, 2 / A ≤ ‖x - θ‖ → lam x = 0) →
        (∀ j ≤ N, ∀ u ∈ unitSphere 3, ‖iteratedFDeriv ℝ j lam u‖ ≤ C_lam j * A ^ j) →
        ContDiff ℝ (∞ : WithTop ℕ∞) (fun p : ℝ × Space 3 => h p.1 p.2) →
        (∀ ρ : ℝ, ρ ∉ Icc (c₀ / 2) (2 * C₀) → ∀ u : Space 3, h ρ u = 0) →
        ∀ k ≤ N, ∀ ξ : Space 3,
          ‖iteratedFDeriv ℝ k (vChart c₀ C₀ P P_star A θ e₁ e₂ lam h) ξ‖ ≤
            C_v * (1 + H / A ^ 2) ^ k *
              ∑ a ∈ Finset.range (k + 1), ∑ b ∈ Finset.range (k + 1 - a),
                A ^ (-(b : ℤ)) *
                  ‖iteratedDeriv a (fun r => iteratedFDeriv ℝ b (h r) (chartOmega A θ e₁ e₂ ξ)) (ξ 0)‖ := by
  obtain ⟨C_g, hCg1, hGeom⟩ := exists_chart_geom_bounds c₀ C₀ hc₀ hc₀C₀ N
  obtain ⟨C_eq, hCeq1, hEqPhase⟩ := iteratedFDeriv_ePhase_chartQ_le c₀ C₀ hc₀ hc₀C₀ N
  let C_lam_max : ℝ := max 1 ((Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.2 (Nat.succ_pos _)⟩ C_lam)
  have hClm1 : 1 ≤ C_lam_max := le_max_left _ _
  have hClm_ge : ∀ j ≤ N, C_lam j ≤ C_lam_max := fun j hj =>
    (Finset.le_sup' C_lam (Finset.mem_range.2 (Nat.lt_succ_of_le hj))).trans (le_max_right _ _)
  let D_psi : ℝ := 1 + 3 * C_g
  have hDpsi1 : 1 ≤ D_psi := by dsimp [D_psi]; linarith
  let C_f2 : ℝ := (N.factorial : ℝ) * C_lam_max * D_psi ^ N
  let C_f4 : ℝ := (N.factorial : ℝ) * (2 : ℝ) ^ N * D_psi ^ N
  let C_12 : ℝ := (2 : ℝ) ^ N * C_g * C_f2
  let C_123 : ℝ := (2 : ℝ) ^ N * C_12 * C_eq
  let C_v : ℝ := (2 : ℝ) ^ N * C_123 * C_f4 + 1
  have hCv1 : 1 ≤ C_v := by
    have hnn : 0 ≤ (2 : ℝ) ^ N * C_123 * C_f4 := by
      dsimp [C_123, C_12, C_f2, C_f4]; positivity
    dsimp [C_v]; linarith
  refine ⟨C_v, hCv1, fun H A P P_star θ e₁ e₂ lam h hH hA hPdist he₁ he₂ hθ h12 h1θ h2θ
    hlam_cd hlam_supp hlam_deriv hh_cd hh_supp k hk ξ => ?_⟩
  have hA_pos : 0 < A := by linarith
  have hHA_nn : 0 ≤ H / A ^ 2 := by positivity
  -- If `ξ` is outside the closed support `{x 0 ∈ [c₀/2, 2 C₀] ∧ x 1^2 + x 2^2 ≤ (2 x 0)^2}`, `vChart = 0` near `ξ`
  by_cases hsupp_ξ : ξ 0 ∈ Icc (c₀ / 2) (2 * C₀) ∧ ξ 1 ^ 2 + ξ 2 ^ 2 ≤ (2 * ξ 0) ^ 2
  · have hρ_pos : 0 < ξ 0 := by linarith [hsupp_ξ.1.1]
    have hξρ : ξ 0 ∈ Icc (c₀ / 4) (2 * C₀ + 2) := ⟨by linarith [hsupp_ξ.1.1], by linarith [hsupp_ξ.1.2]⟩
    have hξw : ξ 1 ^ 2 + ξ 2 ^ 2 ≤ (3 * ξ 0) ^ 2 := by nlinarith [hsupp_ξ.2, sq_pos_of_pos hρ_pos]
    let U_open : Set (Space 3) :=
      {x : Space 3 | c₀ / 4 < x 0 ∧ x 0 < 2 * C₀ + 2 ∧ x 1 ^ 2 + x 2 ^ 2 < (3 * x 0) ^ 2}
    have hU_open : IsOpen U_open :=
      (isOpen_lt continuous_const (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0)).inter
        ((isOpen_lt (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0) continuous_const).inter
          (isOpen_lt (((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 1).pow 2).add
              ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2).pow 2))
            ((continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0)).pow 2)))
    have hξ_U : ξ ∈ U_open := ⟨by linarith [hsupp_ξ.1.1], by linarith [hsupp_ξ.1.2],
      by nlinarith [hsupp_ξ.2, sq_pos_of_pos hρ_pos]⟩
    -- Define `ψ(x) = (A⁻¹ * radAux(x, A⁻¹)) • θ + (x 1 / x 0) • e₁ + (x 2 / x 0) • e₂`
    let ψ : Space 3 → Space 3 := fun x =>
      (A⁻¹ * radAux (x, A⁻¹)) • θ + (x 1 / x 0) • e₁ + (x 2 / x 0) • e₂
    have hdom_U : ∀ x ∈ U_open, (x 1 ^ 2 + x 2 ^ 2) / (A * x 0) ^ 2 ≤ 1 := fun x hx => by
      have hx0 : 0 < x 0 := by linarith [hx.1]
      rw [div_le_one (sq_pos_of_pos (mul_pos hA_pos hx0))]
      have hA2 : (400 : ℝ) ≤ A ^ 2 := by nlinarith
      have : (3 * x 0) ^ 2 ≤ (A * x 0) ^ 2 := by rw [mul_pow, mul_pow]; nlinarith [sq_nonneg (x 0)]
      linarith [hx.2.2]
    have hom_eq : ∀ x ∈ U_open, chartOmega A θ e₁ e₂ x = θ + A⁻¹ • ψ x := fun x hx =>
      chartOmega_eq_radAux A hA_pos θ e₁ e₂ x (by linarith [hx.1]) (hdom_U x hx)
    have hom_sph : chartOmega A θ e₁ e₂ ξ ∈ unitSphere 3 :=
      chartOmega_mem_sphere A hA_pos θ e₁ e₂ he₁ he₂ hθ h12 h1θ h2θ ξ hρ_pos (hdom_U ξ hξ_U)
    -- Smoothness of `jHalfAux`, `radAux`, `x 1 / x 0`, `x 2 / x 0`, `ψ`, `ePhase (-chartQPhase)` on `U_open`
    have hx0 : ContDiff ℝ (∞ : WithTop ℕ∞) (fun x : Space 3 => x 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff
    have hx1 : ContDiff ℝ (∞ : WithTop ℕ∞) (fun x : Space 3 => x 1) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff
    have hx2 : ContDiff ℝ (∞ : WithTop ℕ∞) (fun x : Space 3 => x 2) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff
    have hrad : ContDiffOn ℝ (∞ : WithTop ℕ∞)
        (fun x : Space 3 => 1 - (A⁻¹) ^ 2 * (x 1 ^ 2 + x 2 ^ 2) / x 0 ^ 2) U_open :=
      contDiffOn_const.sub ((contDiff_const.mul ((hx1.pow 2).add (hx2.pow 2))).contDiffOn.div
        (hx0.pow 2).contDiffOn fun x hx => pow_ne_zero 2 (by linarith [hx.1]))
    have hrad_pos : ∀ x ∈ U_open, 0 < 1 - (A⁻¹) ^ 2 * (x 1 ^ 2 + x 2 ^ 2) / x 0 ^ 2 := fun x hx => by
      have hx0 : 0 < x 0 := by linarith [hx.1]
      have hrew : (A⁻¹) ^ 2 * (x 1 ^ 2 + x 2 ^ 2) / x 0 ^ 2 = (x 1 ^ 2 + x 2 ^ 2) / (A * x 0) ^ 2 := by
        field_simp [hA_pos.ne', hx0.ne']
      rw [hrew, sub_pos, div_lt_one (sq_pos_of_pos (mul_pos hA_pos hx0))]
      have hA2 : (400 : ℝ) ≤ A ^ 2 := by nlinarith
      have : (3 * x 0) ^ 2 < (A * x 0) ^ 2 := by rw [mul_pow, mul_pow]; nlinarith [sq_pos_of_pos hx0]
      linarith [hx.2.2]
    have hjH_cd : ContDiffOn ℝ (∞ : WithTop ℕ∞) (fun x : Space 3 => jHalfAux (x, A⁻¹)) U_open := by
      have heq : Set.EqOn (fun x : Space 3 => jHalfAux (x, A⁻¹))
          (fun x : Space 3 => (x 0)⁻¹ * (1 - (A⁻¹) ^ 2 * (x 1 ^ 2 + x 2 ^ 2) / x 0 ^ 2) ^ (-(1 / 4 : ℝ))) U_open := by
        intro x _; simp [jHalfAux]
      exact ((hx0.contDiffOn.inv fun x hx => by linarith [hx.1]).mul
        (hrad.rpow_const_of_ne fun x hx => (hrad_pos x hx).ne')).congr heq
    have hradAux_cd : ContDiffOn ℝ (∞ : WithTop ℕ∞) (fun x : Space 3 => radAux (x, A⁻¹)) U_open := by
      have hden : ContDiffOn ℝ (∞ : WithTop ℕ∞)
          (fun x : Space 3 => x 0 ^ 2 * (Real.sqrt (1 - (A⁻¹) ^ 2 * (x 1 ^ 2 + x 2 ^ 2) / x 0 ^ 2) + 1)) U_open :=
        (hx0.pow 2).contDiffOn.mul ((hrad.sqrt fun x hx => (hrad_pos x hx).ne').add contDiffOn_const)
      exact (((hx1.pow 2).add (hx2.pow 2)).contDiffOn.div hden fun x hx =>
        mul_ne_zero (pow_ne_zero 2 (by linarith [hx.1]))
          (by linarith [Real.sqrt_nonneg (1 - (A⁻¹) ^ 2 * (x 1 ^ 2 + x 2 ^ 2) / x 0 ^ 2)])).neg
    have ht1_cd : ContDiffOn ℝ (∞ : WithTop ℕ∞) (fun x : Space 3 => x 1 / x 0) U_open :=
      hx1.contDiffOn.div hx0.contDiffOn fun x hx => by linarith [hx.1]
    have ht2_cd : ContDiffOn ℝ (∞ : WithTop ℕ∞) (fun x : Space 3 => x 2 / x 0) U_open :=
      hx2.contDiffOn.div hx0.contDiffOn fun x hx => by linarith [hx.1]
    have hψ_cd : ContDiffOn ℝ (∞ : WithTop ℕ∞) ψ U_open :=
      (((contDiffOn_const.mul hradAux_cd).smul contDiffOn_const).add
        (ht1_cd.smul contDiffOn_const)).add (ht2_cd.smul contDiffOn_const)
    -- Bound `‖iteratedFDeriv ℝ m ψ ξ‖ ≤ 3 * C_g` for `m ≤ N`
    have hψ_bd : ∀ m ≤ N, ‖iteratedFDeriv ℝ m ψ ξ‖ ≤ 3 * C_g := by
      intro m hm
      have hsmul_le : ∀ (f : Space 3 → ℝ) (v : Space 3), ContDiffAt ℝ (∞ : WithTop ℕ∞) f ξ → ‖v‖ = 1 →
          ‖iteratedFDeriv ℝ m (fun x => f x • v) ξ‖ ≤ ‖iteratedFDeriv ℝ m f ξ‖ := by
        intro f v hf hv
        let L : ℝ →L[ℝ] Space 3 := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) v
        have hrew : (fun x => f x • v) = L ∘ f := by ext x; simp [L]
        rw [hrew, L.iteratedFDeriv_comp_left hf (i := m) (by simp)]
        refine (L.norm_compContinuousMultilinearMap_le _).trans ?_
        have hL1 : ‖L‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun r => by
          simp [L, norm_smul, hv]
        exact mul_le_of_le_one_left (norm_nonneg _) hL1
      have h1_cd : ContDiffAt ℝ (∞ : WithTop ℕ∞) (fun x => (A⁻¹ * radAux (x, A⁻¹)) • θ) ξ :=
        ((contDiffOn_const.mul hradAux_cd).smul contDiffOn_const).contDiffAt (hU_open.mem_nhds hξ_U)
      have h2_cd : ContDiffAt ℝ (∞ : WithTop ℕ∞) (fun x => (x 1 / x 0) • e₁) ξ :=
        (ht1_cd.smul contDiffOn_const).contDiffAt (hU_open.mem_nhds hξ_U)
      have h3_cd : ContDiffAt ℝ (∞ : WithTop ℕ∞) (fun x => (x 2 / x 0) • e₂) ξ :=
        (ht2_cd.smul contDiffOn_const).contDiffAt (hU_open.mem_nhds hξ_U)
      have hadd := iteratedFDeriv_add_apply ((h1_cd.add h2_cd).of_le (by simp)) (h3_cd.of_le (by simp)) (i := m)
      have hadd2 := iteratedFDeriv_add_apply (h1_cd.of_le (by simp)) (h2_cd.of_le (by simp)) (i := m)
      change ‖iteratedFDeriv ℝ m ((fun x => (A⁻¹ * radAux (x, A⁻¹)) • θ + (x 1 / x 0) • e₁) +
          (fun x => (x 2 / x 0) • e₂)) ξ‖ ≤ _
      rw [hadd]
      change ‖iteratedFDeriv ℝ m ((fun x => (A⁻¹ * radAux (x, A⁻¹)) • θ) +
          (fun x => (x 1 / x 0) • e₁)) ξ + _‖ ≤ _
      rw [hadd2]
      have hG := hGeom A hA ξ hξρ hξw m hm
      have hb1 : ‖iteratedFDeriv ℝ m (fun x => (A⁻¹ * radAux (x, A⁻¹)) • θ) ξ‖ ≤ C_g := by
        refine (hsmul_le _ θ ((contDiffOn_const.mul hradAux_cd).contDiffAt (hU_open.mem_nhds hξ_U)) hθ).trans ?_
        change ‖iteratedFDeriv ℝ m (A⁻¹ • fun x => radAux (x, A⁻¹)) ξ‖ ≤ C_g
        rw [iteratedFDeriv_const_smul_apply ((hradAux_cd.contDiffAt (hU_open.mem_nhds hξ_U)).of_le (by simp)),
          norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hA_pos.le)]
        have hinv1 : A⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
        exact (mul_le_of_le_one_left (norm_nonneg _) hinv1).trans hG.2.2.2.1
      have hb2 : ‖iteratedFDeriv ℝ m (fun x => (x 1 / x 0) • e₁) ξ‖ ≤ C_g :=
        (hsmul_le _ e₁ (ht1_cd.contDiffAt (hU_open.mem_nhds hξ_U)) he₁).trans hG.2.2.2.2.1
      have hb3 : ‖iteratedFDeriv ℝ m (fun x => (x 2 / x 0) • e₂) ξ‖ ≤ C_g :=
        (hsmul_le _ e₂ (ht2_cd.contDiffAt (hU_open.mem_nhds hξ_U)) he₂).trans hG.2.2.2.2.2
      calc ‖_ + _ + _‖ ≤ ‖_ + _‖ + ‖_‖ := norm_add_le _ _
        _ ≤ (‖_‖ + ‖_‖) + ‖_‖ := add_le_add (norm_add_le _ _) le_rfl
        _ ≤ C_g + C_g + C_g := add_le_add (add_le_add hb1 hb2) hb3
        _ = 3 * C_g := by ring
    -- Define the 4 smooth factors on `U_open`
    let f1 : Space 3 → ℂ := fun x => (jHalfAux (x, A⁻¹) : ℂ)
    let f2 : Space 3 → ℂ := fun x => (lam (θ + A⁻¹ • ψ x) : ℂ)
    let f3 : Space 3 → ℂ := fun x => ePhase (-1 * chartQPhase P P_star A θ x)
    let f4 : Space 3 → ℂ := fun x => h (x 0) (θ + A⁻¹ • ψ x)
    have hf1_cd : ContDiffOn ℝ (∞ : WithTop ℕ∞) f1 U_open :=
      Complex.ofRealCLM.contDiff.comp_contDiffOn hjH_cd
    have hf2_cd : ContDiffOn ℝ (∞ : WithTop ℕ∞) f2 U_open :=
      Complex.ofRealCLM.contDiff.comp_contDiffOn
        (hlam_cd.comp_contDiffOn (contDiffOn_const.add (hψ_cd.const_smul A⁻¹)))
    have hf3_cd : ContDiffOn ℝ (∞ : WithTop ℕ∞) f3 U_open := by
      have he_cd : ContDiff ℝ (∞ : WithTop ℕ∞) ePhase := by
        unfold ePhase; exact Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff)
      have hq : ContDiffOn ℝ (∞ : WithTop ℕ∞) (fun x : Space 3 => -1 * chartQPhase P P_star A θ x) U_open := by
        have heq : Set.EqOn (fun x : Space 3 => -1 * chartQPhase P P_star A θ x)
            (fun x : Space 3 => -1 * (inner ℝ (P.1 - P_star.1) θ * x 0 *
              (Real.sqrt (1 - (A⁻¹) ^ 2 * (x 1 ^ 2 + x 2 ^ 2) / x 0 ^ 2) - 1))) U_open := by
          intro x hx
          have hx0 : 0 < x 0 := by linarith [hx.1]
          have hrew : (A⁻¹) ^ 2 * (x 1 ^ 2 + x 2 ^ 2) / x 0 ^ 2 = (x 1 ^ 2 + x 2 ^ 2) / (A * x 0) ^ 2 := by
            field_simp [hA_pos.ne', hx0.ne']
          dsimp only; unfold chartQPhase; rw [hrew]
        exact (contDiffOn_const.mul ((contDiffOn_const.mul hx0.contDiffOn).mul
          ((hrad.sqrt fun x hx => (hrad_pos x hx).ne').sub contDiffOn_const))).congr heq
      exact he_cd.comp_contDiffOn hq
    have hf4_cd : ContDiffOn ℝ (∞ : WithTop ℕ∞) f4 U_open :=
      hh_cd.comp_contDiffOn (hx0.contDiffOn.prodMk (contDiffOn_const.add (hψ_cd.const_smul A⁻¹)))
    -- Local equality `vChart =ᶠ[nhds ξ] f1 * f2 * f3 * f4`
    have hEv : vChart c₀ C₀ P P_star A θ e₁ e₂ lam h =ᶠ[nhds ξ]
        fun x => ((f1 x * f2 x) * f3 x) * f4 x := by
      filter_upwards [hU_open.mem_nhds hξ_U] with x hx
      unfold vChart
      rw [if_pos ⟨⟨hx.1.le, hx.2.1.le⟩, hx.2.2.le⟩, hom_eq x hx]
      simp [f1, f2, f3, f4]
    rw [(hEv.iteratedFDeriv ℝ k).eq_of_nhds]
    -- Derivative bounds for `f1, f2, f3, f4` of all orders `m ≤ k`
    have hf1_bd : ∀ m ≤ k, ‖iteratedFDeriv ℝ m f1 ξ‖ ≤ C_g := fun m hm =>
      (norm_iteratedFDeriv_ofReal_comp_le m _ ξ (hjH_cd.contDiffAt (hU_open.mem_nhds hξ_U))).trans
        (hGeom A hA ξ hξρ hξw m (hm.trans hk)).1
    have hf2_bd : ∀ m ≤ k, ‖iteratedFDeriv ℝ m f2 ξ‖ ≤ C_f2 := by
      intro m hm
      let lam_sc : Space 3 → ℂ := fun z => (lam (θ + A⁻¹ • z) : ℂ)
      have hlam_sc_cd : ContDiff ℝ (∞ : WithTop ℕ∞) lam_sc :=
        Complex.ofRealCLM.contDiff.comp (hlam_cd.comp (contDiff_const.add (contDiff_id.const_smul A⁻¹)))
      have hlam_sc_bd : ∀ r ≤ m, ‖iteratedFDeriv ℝ r lam_sc (ψ ξ)‖ ≤ C_lam_max := by
        intro r hr
        refine (norm_iteratedFDeriv_ofReal_comp_le r _ (ψ ξ)
          ((hlam_cd.comp (contDiff_const.add (contDiff_id.const_smul A⁻¹))).contDiffAt)).trans ?_
        let L : Space 3 →L[ℝ] Space 3 := A⁻¹ • ContinuousLinearMap.id ℝ (Space 3)
        have hcd_tr : ContDiff ℝ (∞ : WithTop ℕ∞) (fun y : Space 3 => lam (y + θ)) :=
          hlam_cd.comp (contDiff_id.add contDiff_const)
        have hrew : (fun z : Space 3 => lam (θ + A⁻¹ • z)) = (fun y => lam (y + θ)) ∘ L := by
          ext z; simp [L, add_comm]
        change ‖iteratedFDeriv ℝ r (fun z : Space 3 => lam (θ + A⁻¹ • z)) (ψ ξ)‖ ≤ C_lam_max
        rw [hrew, L.iteratedFDeriv_comp_right hcd_tr (ψ ξ) (by simp)]
        refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
        have htr : iteratedFDeriv ℝ r (fun y : Space 3 => lam (y + θ)) (L (ψ ξ)) =
            iteratedFDeriv ℝ r lam (L (ψ ξ) + θ) := iteratedFDeriv_comp_add_right r θ (f := lam) (L (ψ ξ))
        rw [htr]
        have hL_pt : L (ψ ξ) + θ = chartOmega A θ e₁ e₂ ξ := by
          rw [hom_eq ξ hξ_U]; simp [L, add_comm]
        rw [hL_pt]
        have hL_le : ‖L‖ ≤ A⁻¹ := by
          dsimp [L]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hA_pos.le)]
          exact mul_le_of_le_one_right (inv_nonneg.2 hA_pos.le) ContinuousLinearMap.norm_id_le
        have hprod : ∏ _i : Fin r, ‖L‖ ≤ (A⁻¹) ^ r := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          exact pow_le_pow_left₀ (norm_nonneg _) hL_le r
        have hld := hlam_deriv r ((hr.trans hm).trans hk) (chartOmega A θ e₁ e₂ ξ) hom_sph
        have hCl_nn : 0 ≤ C_lam r := (hClam_pos r).le
        calc ‖iteratedFDeriv ℝ r lam (chartOmega A θ e₁ e₂ ξ)‖ * ∏ _i : Fin r, ‖L‖
            ≤ (C_lam r * A ^ r) * (A⁻¹) ^ r := mul_le_mul hld hprod (by positivity) (by positivity)
          _ = C_lam r * (A * A⁻¹) ^ r := by rw [mul_pow]; ring
          _ = C_lam r := by rw [mul_inv_cancel₀ hA_pos.ne', one_pow, mul_one]
          _ ≤ C_lam_max := hClm_ge r ((hr.trans hm).trans hk)
      have hcomp := norm_iteratedFDerivWithin_comp_le (g := lam_sc) (f := ψ) (n := m)
        (C := C_lam_max) (D := D_psi) hlam_sc_cd.contDiffOn hψ_cd (by simp)
        uniqueDiffOn_univ hU_open.uniqueDiffOn (Set.mapsTo_univ _ _) hξ_U
        (fun r hr => by rw [iteratedFDerivWithin_univ]; exact hlam_sc_bd r hr)
        (fun r hr1 hrm => by
          rw [iteratedFDerivWithin_of_isOpen r hU_open hξ_U]
          exact ((hψ_bd r ((hrm.trans hm).trans hk)).trans (by dsimp [D_psi]; linarith)).trans
            (le_self_pow₀ hDpsi1 (by omega)))
      rw [iteratedFDerivWithin_of_isOpen m hU_open hξ_U] at hcomp
      change ‖iteratedFDeriv ℝ m (lam_sc ∘ ψ) ξ‖ ≤ C_f2
      refine hcomp.trans ?_
      have hfac : (m.factorial : ℝ) ≤ (N.factorial : ℝ) := by exact_mod_cast Nat.factorial_le (hm.trans hk)
      have hDp : D_psi ^ m ≤ D_psi ^ N := pow_le_pow_right₀ hDpsi1 (hm.trans hk)
      dsimp [C_f2]
      have hClm_nn : 0 ≤ C_lam_max := by linarith
      exact mul_le_mul (mul_le_mul_of_nonneg_right hfac (by linarith)) hDp (by positivity) (by positivity)
    have hf3_bd : ∀ m ≤ k, ‖iteratedFDeriv ℝ m f3 ξ‖ ≤ C_eq * (1 + H / A ^ 2) ^ m := fun m hm =>
      hEqPhase H A (-1) P P_star θ ξ hH hA (by norm_num) hθ hPdist hξρ hξw m (hm.trans hk)
    let M_h : ℝ := ∑ a ∈ Finset.range (k + 1), ∑ b ∈ Finset.range (k + 1 - a),
      A ^ (-(b : ℤ)) *
        ‖iteratedDeriv a (fun r => iteratedFDeriv ℝ b (h r) (chartOmega A θ e₁ e₂ ξ)) (ξ 0)‖
    have hMh_nn : 0 ≤ M_h := Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
      mul_nonneg (zpow_nonneg hA_pos.le _) (norm_nonneg _)
    have hf4_bd : ∀ m ≤ k, ‖iteratedFDeriv ℝ m f4 ξ‖ ≤ C_f4 * M_h := by
      intro m hm
      let H_sc : ℝ × Space 3 → ℂ := fun p => h p.1 (θ + A⁻¹ • p.2)
      let Φ_fwd : Space 3 → ℝ × Space 3 := fun x => (x 0, ψ x)
      have hHsc_cd : ContDiff ℝ (∞ : WithTop ℕ∞) H_sc :=
        hh_cd.comp (contDiff_fst.prodMk (contDiff_const.add (contDiff_snd.const_smul A⁻¹)))
      have hΦ_cd : ContDiffOn ℝ (∞ : WithTop ℕ∞) Φ_fwd U_open := hx0.contDiffOn.prodMk hψ_cd
      have hΦ_bd : ∀ r, 1 ≤ r → r ≤ m → ‖iteratedFDeriv ℝ r Φ_fwd ξ‖ ≤ D_psi := by
        intro r hr1 hrm
        let inl := ContinuousLinearMap.inl ℝ ℝ (Space 3)
        let inr := ContinuousLinearMap.inr ℝ ℝ (Space 3)
        have hrew : Φ_fwd = (inl ∘ fun x : Space 3 => x 0) + (inr ∘ ψ) := by
          ext x <;> simp [Φ_fwd, inl, inr]
        have h1_cd : ContDiffAt ℝ (∞ : WithTop ℕ∞) (inl ∘ fun x : Space 3 => x 0) ξ :=
          (inl.contDiff.comp hx0).contDiffAt
        have h2_cd : ContDiffAt ℝ (∞ : WithTop ℕ∞) (inr ∘ ψ) ξ :=
          inr.contDiff.contDiffAt.comp ξ (hψ_cd.contDiffAt (hU_open.mem_nhds hξ_U))
        rw [hrew, iteratedFDeriv_add_apply (h1_cd.of_le (by simp)) (h2_cd.of_le (by simp))]
        refine (norm_add_le _ _).trans ?_
        have hb1 : ‖iteratedFDeriv ℝ r (inl ∘ fun x : Space 3 => x 0) ξ‖ ≤ 1 := by
          let L0 : Space 3 →L[ℝ] ℝ × Space 3 := inl.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3))
          have hL0_eq : (inl ∘ fun x : Space 3 => x 0) = L0 := rfl
          rw [hL0_eq]
          cases r with
          | zero => omega
          | succ r' =>
            cases r' with
            | zero =>
              rw [norm_iteratedFDeriv_one, ContinuousLinearMap.fderiv]
              refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
              simp only [L0, ContinuousLinearMap.comp_apply,
                inl, ContinuousLinearMap.inl_apply, Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _),
                one_mul]
              exact PiLp.norm_apply_le x 0
            | succ r'' =>
              rw [clm_iteratedFDeriv_ge_two L0 ξ (r'' + 2) (by omega)]; simp
        have hb2 : ‖iteratedFDeriv ℝ r (inr ∘ ψ) ξ‖ ≤ 3 * C_g := by
          rw [inr.iteratedFDeriv_comp_left (hψ_cd.contDiffAt (hU_open.mem_nhds hξ_U)) (i := r) (by simp)]
          refine (inr.norm_compContinuousMultilinearMap_le _).trans ?_
          have hinr1 : ‖inr‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by simp [inr]
          exact (mul_le_of_le_one_left (norm_nonneg _) hinr1).trans (hψ_bd r ((hrm.trans hm).trans hk))
        dsimp [D_psi]; linarith
      have hHsc_bd : ∀ r ≤ m, ‖iteratedFDeriv ℝ r H_sc (Φ_fwd ξ)‖ ≤ (2 : ℝ) ^ N * M_h := by
        intro r hr
        have h1 := (rescale_mixed_deriv_bounds h hh_cd A hA_pos θ (ξ 0) (ψ ξ)).1 r
        rw [← hom_eq ξ hξ_U] at h1
        refine h1.trans ?_
        have hsum_sub : (∑ a ∈ Finset.range (r + 1), ∑ b ∈ Finset.range (r + 1 - a),
            A ^ (-(b : ℤ)) *
              ‖iteratedDeriv a (fun s => iteratedFDeriv ℝ b (h s) (chartOmega A θ e₁ e₂ ξ)) (ξ 0)‖) ≤ M_h := by
          have hrk : r ≤ k := hr.trans hm
          calc ∑ a ∈ Finset.range (r + 1), ∑ b ∈ Finset.range (r + 1 - a),
                A ^ (-(b : ℤ)) *
                  ‖iteratedDeriv a (fun s => iteratedFDeriv ℝ b (h s) (chartOmega A θ e₁ e₂ ξ)) (ξ 0)‖
              ≤ ∑ a ∈ Finset.range (r + 1), ∑ b ∈ Finset.range (k + 1 - a),
                  A ^ (-(b : ℤ)) *
                    ‖iteratedDeriv a (fun s => iteratedFDeriv ℝ b (h s) (chartOmega A θ e₁ e₂ ξ)) (ξ 0)‖ := by
                refine Finset.sum_le_sum fun a _ =>
                  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega : r + 1 - a ≤ k + 1 - a))
                    (fun b _ _ => mul_nonneg (zpow_nonneg hA_pos.le _) (norm_nonneg _))
            _ ≤ M_h :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega : r + 1 ≤ k + 1))
                  (fun a _ _ => Finset.sum_nonneg fun b _ => mul_nonneg (zpow_nonneg hA_pos.le _) (norm_nonneg _))
        have h2r : (2 : ℝ) ^ r ≤ (2 : ℝ) ^ N := pow_le_pow_right₀ (by norm_num) ((hr.trans hm).trans hk)
        exact mul_le_mul h2r hsum_sub
          (Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => mul_nonneg (zpow_nonneg hA_pos.le _) (norm_nonneg _))
          (by positivity)
      have hcomp := norm_iteratedFDerivWithin_comp_le (g := H_sc) (f := Φ_fwd) (n := m)
        (C := (2 : ℝ) ^ N * M_h) (D := D_psi) hHsc_cd.contDiffOn hΦ_cd (by simp)
        uniqueDiffOn_univ hU_open.uniqueDiffOn (Set.mapsTo_univ _ _) hξ_U
        (fun r hr => by rw [iteratedFDerivWithin_univ]; exact hHsc_bd r hr)
        (fun r hr1 hrm => by
          rw [iteratedFDerivWithin_of_isOpen r hU_open hξ_U]
          exact (hΦ_bd r hr1 hrm).trans (le_self_pow₀ hDpsi1 (by omega)))
      rw [iteratedFDerivWithin_of_isOpen m hU_open hξ_U] at hcomp
      change ‖iteratedFDeriv ℝ m (H_sc ∘ Φ_fwd) ξ‖ ≤ C_f4 * M_h
      refine hcomp.trans ?_
      have hfac : (m.factorial : ℝ) ≤ (N.factorial : ℝ) := by exact_mod_cast Nat.factorial_le (hm.trans hk)
      have hDp : D_psi ^ m ≤ D_psi ^ N := pow_le_pow_right₀ hDpsi1 (hm.trans hk)
      calc (m.factorial : ℝ) * ((2 : ℝ) ^ N * M_h) * D_psi ^ m
          = ((m.factorial : ℝ) * (2 : ℝ) ^ N * D_psi ^ m) * M_h := by ring
        _ ≤ ((N.factorial : ℝ) * (2 : ℝ) ^ N * D_psi ^ N) * M_h :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul (mul_le_mul_of_nonneg_right hfac (by positivity)) hDp (by positivity) (by positivity))
              hMh_nn
        _ = C_f4 * M_h := rfl
    -- Combine `f1 * f2`, `(f1 * f2) * f3`, `((f1 * f2) * f3) * f4` via `norm_iteratedFDeriv_mul_le`
    have hf12_bd : ∀ m ≤ k, ‖iteratedFDeriv ℝ m (fun x => f1 x * f2 x) ξ‖ ≤ C_12 := by
      intro m hm
      refine (norm_iteratedFDeriv_mul_le m f1 f2 ξ
        (hf1_cd.contDiffAt (hU_open.mem_nhds hξ_U)) (hf2_cd.contDiffAt (hU_open.mem_nhds hξ_U))).trans ?_
      calc ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * ‖iteratedFDeriv ℝ i f1 ξ‖ * ‖iteratedFDeriv ℝ (m - i) f2 ξ‖
          ≤ ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * C_g * C_f2 := by
            refine Finset.sum_le_sum fun i hi => ?_
            have him : i ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
            exact mul_le_mul (mul_le_mul_of_nonneg_left (hf1_bd i (him.trans hm)) (Nat.cast_nonneg _))
              (hf2_bd (m - i) (le_trans (Nat.sub_le m i) hm)) (norm_nonneg _) (by positivity)
        _ = (∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ)) * (C_g * C_f2) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
        _ = (2 : ℝ) ^ m * (C_g * C_f2) := by
            congr 1; exact_mod_cast Nat.sum_range_choose m
        _ ≤ (2 : ℝ) ^ N * (C_g * C_f2) :=
            mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (hm.trans hk))
              (by dsimp [C_f2]; positivity)
        _ = C_12 := by dsimp [C_12]; ring
    have hf123_bd : ∀ m ≤ k, ‖iteratedFDeriv ℝ m (fun x => (f1 x * f2 x) * f3 x) ξ‖ ≤
        C_123 * (1 + H / A ^ 2) ^ m := by
      intro m hm
      refine (norm_iteratedFDeriv_mul_le m (fun x => f1 x * f2 x) f3 ξ
        ((hf1_cd.mul hf2_cd).contDiffAt (hU_open.mem_nhds hξ_U))
        (hf3_cd.contDiffAt (hU_open.mem_nhds hξ_U))).trans ?_
      calc ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) *
              ‖iteratedFDeriv ℝ i (fun x => f1 x * f2 x) ξ‖ * ‖iteratedFDeriv ℝ (m - i) f3 ξ‖
          ≤ ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * C_12 * (C_eq * (1 + H / A ^ 2) ^ m) := by
            refine Finset.sum_le_sum fun i hi => ?_
            have him : i ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
            have hpow_le : (1 + H / A ^ 2) ^ (m - i) ≤ (1 + H / A ^ 2) ^ m :=
              pow_le_pow_right₀ (by linarith) (Nat.sub_le m i)
            exact mul_le_mul (mul_le_mul_of_nonneg_left (hf12_bd i (him.trans hm)) (Nat.cast_nonneg _))
              ((hf3_bd (m - i) (le_trans (Nat.sub_le m i) hm)).trans
                (mul_le_mul_of_nonneg_left hpow_le (by linarith)))
              (norm_nonneg _) (by dsimp [C_12, C_f2]; positivity)
        _ = (∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ)) * (C_12 * C_eq * (1 + H / A ^ 2) ^ m) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
        _ = (2 : ℝ) ^ m * (C_12 * C_eq * (1 + H / A ^ 2) ^ m) := by
            congr 1; exact_mod_cast Nat.sum_range_choose m
        _ ≤ (2 : ℝ) ^ N * (C_12 * C_eq * (1 + H / A ^ 2) ^ m) :=
            mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (hm.trans hk))
              (by dsimp [C_12, C_f2]; positivity)
        _ = C_123 * (1 + H / A ^ 2) ^ m := by dsimp [C_123]; ring
    refine (norm_iteratedFDeriv_mul_le k (fun x => (f1 x * f2 x) * f3 x) f4 ξ
      (((hf1_cd.mul hf2_cd).mul hf3_cd).contDiffAt (hU_open.mem_nhds hξ_U))
      (hf4_cd.contDiffAt (hU_open.mem_nhds hξ_U))).trans ?_
    calc ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) *
            ‖iteratedFDeriv ℝ i (fun x => (f1 x * f2 x) * f3 x) ξ‖ * ‖iteratedFDeriv ℝ (k - i) f4 ξ‖
        ≤ ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) *
            (C_123 * (1 + H / A ^ 2) ^ k) * (C_f4 * M_h) := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hik : i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
          have hpow_le : (1 + H / A ^ 2) ^ i ≤ (1 + H / A ^ 2) ^ k :=
            pow_le_pow_right₀ (by linarith) hik
          exact mul_le_mul
            (mul_le_mul_of_nonneg_left ((hf123_bd i hik).trans
              (mul_le_mul_of_nonneg_left hpow_le (by dsimp [C_123, C_12, C_f2]; positivity)))
              (Nat.cast_nonneg _))
            (hf4_bd (k - i) (Nat.sub_le k i)) (norm_nonneg _)
            (by dsimp [C_123, C_12, C_f2]; positivity)
      _ = (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ)) * ((C_123 * C_f4) * (1 + H / A ^ 2) ^ k * M_h) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
      _ = (2 : ℝ) ^ k * ((C_123 * C_f4) * (1 + H / A ^ 2) ^ k * M_h) := by
          congr 1; exact_mod_cast Nat.sum_range_choose k
      _ ≤ (2 : ℝ) ^ N * ((C_123 * C_f4) * (1 + H / A ^ 2) ^ k * M_h) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hk)
            (by dsimp [C_123, C_12, C_f2, C_f4]; positivity)
      _ ≤ C_v * (1 + H / A ^ 2) ^ k * M_h := by
          have hle : (2 : ℝ) ^ N * (C_123 * C_f4) ≤ C_v := by dsimp [C_v]; linarith
          calc (2 : ℝ) ^ N * ((C_123 * C_f4) * (1 + H / A ^ 2) ^ k * M_h)
              = ((2 : ℝ) ^ N * (C_123 * C_f4)) * ((1 + H / A ^ 2) ^ k * M_h) := by ring
            _ ≤ C_v * ((1 + H / A ^ 2) ^ k * M_h) :=
                mul_le_mul_of_nonneg_right hle (by positivity)
            _ = C_v * (1 + H / A ^ 2) ^ k * M_h := by ring
  · -- Outside closed support: `vChart = 0` on an open neighborhood of `ξ`, so derivative is `0`!
    have hvan := (vChart_contDiff_and_support c₀ C₀ hc₀ hc₀C₀ P P_star A hA θ e₁ e₂
      he₁ he₂ hθ h12 h1θ h2θ lam hlam_cd hlam_supp h hh_cd hh_supp).2.2
    let V_zero : Set (Space 3) :=
      {x : Space 3 | x 0 < c₀ / 2 ∨ 2 * C₀ < x 0 ∨ (2 * x 0) ^ 2 < x 1 ^ 2 + x 2 ^ 2}
    have hV_open : IsOpen V_zero :=
      (isOpen_lt (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0) continuous_const).union
        ((isOpen_lt continuous_const (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0)).union
          (isOpen_lt ((continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0)).pow 2)
            (((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 1).pow 2).add
              ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2).pow 2))))
    have hξ_V : ξ ∈ V_zero := by
      by_contra hnotV
      simp only [V_zero, Set.mem_setOf_eq, not_or, not_lt] at hnotV
      exact hsupp_ξ ⟨⟨hnotV.1, hnotV.2.1⟩, hnotV.2.2⟩
    have hEv0 : vChart c₀ C₀ P P_star A θ e₁ e₂ lam h =ᶠ[nhds ξ] fun _ => (0 : ℂ) := by
      filter_upwards [hV_open.mem_nhds hξ_V] with x hx
      refine hvan x fun hgood => ?_
      rcases hx with h1 | h2 | h3
      · linarith [hgood.1.1]
      · linarith [hgood.1.2]
      · linarith [hgood.2]
    rw [(hEv0.iteratedFDeriv ℝ k).eq_of_nhds]
    have h0 : ‖iteratedFDeriv ℝ k (fun _ : Space 3 => (0 : ℂ)) ξ‖ = 0 := by
      cases k with
      | zero => simp
      | succ k' => rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k')]; simp
    rw [h0]
    refine mul_nonneg (mul_nonneg (by linarith) (pow_nonneg (by linarith) k))
      (Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
        mul_nonneg (zpow_nonneg hA_pos.le _) (norm_nonneg _))

/-- Single-direction `L²` norm bound `∫ ‖vChart ξ‖² dξ ≤ C_L2 * M_inf²`. -/
lemma vChart_L2_le (c₀ C₀ : ℝ) (hc₀ : 0 < c₀) (hc₀C₀ : c₀ < C₀) :
    ∃ C_L2 : ℝ, 0 < C_L2 ∧
      ∀ (P P_star : Param 3) (A M_inf : ℝ) (θ e₁ e₂ : Space 3)
        (lam : Space 3 → ℝ) (h : ℝ → Space 3 → ℂ),
        20 ≤ A → 0 ≤ M_inf →
        ‖e₁‖ = 1 → ‖e₂‖ = 1 → ‖θ‖ = 1 →
        inner ℝ e₁ e₂ = 0 → inner ℝ e₁ θ = 0 → inner ℝ e₂ θ = 0 →
        ContDiff ℝ (∞ : WithTop ℕ∞) lam →
        (∀ x : Space 3, 0 ≤ lam x ∧ lam x ≤ 1) →
        (∀ x : Space 3, 2 / A ≤ ‖x - θ‖ → lam x = 0) →
        ContDiff ℝ (∞ : WithTop ℕ∞) (fun p : ℝ × Space 3 => h p.1 p.2) →
        (∀ ρ : ℝ, ρ ∉ Icc (c₀ / 2) (2 * C₀) → ∀ u : Space 3, h ρ u = 0) →
        (∀ ρ : ℝ, ∀ u ∈ unitSphere 3, ‖h ρ u‖ ≤ M_inf) →
        ∫ ξ : Space 3, ‖vChart c₀ C₀ P P_star A θ e₁ e₂ lam h ξ‖ ^ 2 ≤ C_L2 * M_inf ^ 2 := by
  obtain ⟨C_g, hCg1, hGeom⟩ := exists_chart_geom_bounds c₀ C₀ hc₀ hc₀C₀ 0
  let B : Set (Space 3) := Metric.closedBall (0 : Space 3) (6 * C₀)
  have hB_meas : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
  have hB_fin : volume B < ⊤ := measure_closedBall_lt_top
  let C_L2 : ℝ := C_g ^ 2 * ((volume B).toReal + 1)
  refine ⟨C_L2, by dsimp [C_L2]; positivity, fun P P_star A M_inf θ e₁ e₂ lam h hA hMinf
    he₁ he₂ hθ h12 h1θ h2θ hlam_cd hlam_Icc hlam_supp hh_cd hh_supp hM => ?_⟩
  have hA_pos : 0 < A := by linarith
  obtain ⟨hv_cd, hv_cs, hv_van⟩ := vChart_contDiff_and_support c₀ C₀ hc₀ hc₀C₀ P P_star A hA
    θ e₁ e₂ he₁ he₂ hθ h12 h1θ h2θ lam hlam_cd hlam_supp h hh_cd hh_supp
  have hpt : ∀ ξ : Space 3,
      ‖vChart c₀ C₀ P P_star A θ e₁ e₂ lam h ξ‖ ^ 2 ≤
        B.indicator (fun _ => C_g ^ 2 * M_inf ^ 2) ξ := by
    intro ξ
    by_cases hgood : ξ 0 ∈ Icc (c₀ / 2) (2 * C₀) ∧ ξ 1 ^ 2 + ξ 2 ^ 2 ≤ (2 * ξ 0) ^ 2
    · have hmemB : ξ ∈ B := by
        rw [Metric.mem_closedBall, dist_zero_right]
        have hsq : ‖ξ‖ ^ 2 ≤ (6 * C₀) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
          simp only [Real.norm_eq_abs, sq_abs]
          have hρ0 : 0 ≤ ξ 0 := by linarith [hgood.1.1]
          nlinarith [hgood.1.2, hgood.2]
        exact le_of_sq_le_sq hsq (by linarith)
      rw [Set.indicator_of_mem hmemB]
      have hρ_pos : 0 < ξ 0 := by linarith [hgood.1.1]
      have hξρ : ξ 0 ∈ Icc (c₀ / 4) (2 * C₀ + 2) := ⟨by linarith [hgood.1.1], by linarith [hgood.1.2]⟩
      have hξw : ξ 1 ^ 2 + ξ 2 ^ 2 ≤ (3 * ξ 0) ^ 2 := by nlinarith [hgood.2, sq_pos_of_pos hρ_pos]
      have hdom1 : (ξ 1 ^ 2 + ξ 2 ^ 2) / (A * ξ 0) ^ 2 ≤ 1 := by
        rw [div_le_one (sq_pos_of_pos (mul_pos hA_pos hρ_pos))]
        have hA2 : (400 : ℝ) ≤ A ^ 2 := by nlinarith
        have : (3 * ξ 0) ^ 2 ≤ (A * ξ 0) ^ 2 := by rw [mul_pow, mul_pow]; nlinarith [sq_nonneg (ξ 0)]
        linarith
      have hjH : |jHalfAux (ξ, A⁻¹)| ≤ C_g := by
        have h0 := (hGeom A hA ξ hξρ hξw 0 le_rfl).1
        rwa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h0
      have hom_sph : chartOmega A θ e₁ e₂ ξ ∈ unitSphere 3 :=
        chartOmega_mem_sphere A hA_pos θ e₁ e₂ he₁ he₂ hθ h12 h1θ h2θ ξ hρ_pos hdom1
      have hnorm : ‖vChart c₀ C₀ P P_star A θ e₁ e₂ lam h ξ‖ ≤ C_g * M_inf := by
        unfold vChart
        rw [if_pos ⟨hξρ, hξw⟩, norm_mul, norm_mul, norm_mul, ePhase_norm, mul_one,
          Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
          Real.norm_of_nonneg (hlam_Icc _).1]
        calc |jHalfAux (ξ, A⁻¹)| * lam (chartOmega A θ e₁ e₂ ξ) * ‖h (ξ 0) (chartOmega A θ e₁ e₂ ξ)‖
            ≤ C_g * 1 * M_inf :=
              mul_le_mul (mul_le_mul hjH (hlam_Icc _).2 (hlam_Icc _).1 (by linarith))
                (hM (ξ 0) _ hom_sph) (norm_nonneg _) (by linarith)
          _ = C_g * M_inf := by ring
      have hCg0 : 0 ≤ C_g := by linarith
      have hsq_lo : -(C_g * M_inf) ≤ ‖vChart c₀ C₀ P P_star A θ e₁ e₂ lam h ξ‖ := by
        linarith [norm_nonneg (vChart c₀ C₀ P P_star A θ e₁ e₂ lam h ξ), mul_nonneg hCg0 hMinf]
      calc ‖vChart c₀ C₀ P P_star A θ e₁ e₂ lam h ξ‖ ^ 2 ≤ (C_g * M_inf) ^ 2 :=
            sq_le_sq' hsq_lo hnorm
        _ = C_g ^ 2 * M_inf ^ 2 := by ring
    · rw [hv_van ξ hgood, norm_zero, zero_pow two_ne_zero]
      exact Set.indicator_nonneg (fun _ _ => by positivity) ξ
  have hint_L : Integrable (fun ξ : Space 3 => ‖vChart c₀ C₀ P P_star A θ e₁ e₂ lam h ξ‖ ^ 2) volume :=
    ((continuous_pow 2).comp hv_cd.continuous.norm).integrable_of_hasCompactSupport
      (hv_cs.norm.comp_left (g := fun x : ℝ => x ^ 2) (by norm_num))
  have hint_R : Integrable (B.indicator (fun _ : Space 3 => C_g ^ 2 * M_inf ^ 2)) volume :=
    (integrableOn_const (hs := hB_fin.ne)).integrable_indicator hB_meas
  calc ∫ ξ : Space 3, ‖vChart c₀ C₀ P P_star A θ e₁ e₂ lam h ξ‖ ^ 2
      ≤ ∫ ξ : Space 3, B.indicator (fun _ => C_g ^ 2 * M_inf ^ 2) ξ :=
        integral_mono hint_L hint_R hpt
    _ = (volume B).toReal * (C_g ^ 2 * M_inf ^ 2) := by
        rw [integral_indicator hB_meas, setIntegral_const, smul_eq_mul, Measure.real_def]
    _ ≤ C_L2 * M_inf ^ 2 := by
        dsimp [C_L2]
        have hnn : 0 ≤ C_g ^ 2 * M_inf ^ 2 := by positivity
        nlinarith [ENNReal.toReal_nonneg (a := volume B)]

/-! ### 4.5. Summed Forward Sobolev Bound (`chart_forward_sum_Sob_le`) -/

set_option maxHeartbeats 800000 in
/-- Helper: every smooth amplitude `h` supported in `ρ ∈ [c₀/2, 2 C₀]` has integrable mixed derivative squares
on `ℝ × 𝕊²`. -/
lemma integrable_mixed_deriv_sq_on_sphere (c₀ C₀ : ℝ) (hc₀ : 0 < c₀) (hc₀C₀ : c₀ < C₀)
    (h : ℝ → Space 3 → ℂ)
    (hh_cd : ContDiff ℝ (∞ : WithTop ℕ∞) (fun p : ℝ × Space 3 => h p.1 p.2))
    (hh_supp : ∀ ρ : ℝ, ρ ∉ Icc (c₀ / 4) (2 * C₀ + 2) → ∀ u : Space 3, h ρ u = 0)
    (a b : ℕ) :
    (∀ ρ : ℝ, Integrable (fun ω_sph : Metric.sphere (0 : Space 3) 1 =>
      ‖iteratedDeriv a (fun r => iteratedFDeriv ℝ b (h r) (ω_sph : Space 3)) ρ‖ ^ 2)
      (volume : Measure (Space 3)).toSphere) ∧
    Integrable (fun ρ : ℝ => ∫ ω_sph : Metric.sphere (0 : Space 3) 1,
      ‖iteratedDeriv a (fun r => iteratedFDeriv ℝ b (h r) (ω_sph : Space 3)) ρ‖ ^ 2
        ∂(volume : Measure (Space 3)).toSphere) volume := by
  let F : ℝ × Space 3 → ℝ := fun p =>
    ‖iteratedDeriv a (fun r => iteratedFDeriv ℝ b (h r) p.2) p.1‖ ^ 2
  have hcont_joint : Continuous F := by
    have hcd_b : ContDiff ℝ (∞ : WithTop ℕ∞) (fun p : ℝ × Space 3 => iteratedFDeriv ℝ b (h p.1) p.2) := by
      have hmap : (fun p : ℝ × Space 3 => iteratedFDeriv ℝ b (h p.1) p.2) =
          fun p => (iteratedFDeriv ℝ b (fun q : ℝ × Space 3 => h q.1 q.2) p).compContinuousLinearMap
            (fun _ => ContinuousLinearMap.inr ℝ ℝ (Space 3)) := by
        ext p m
        have h1 := (ContinuousLinearMap.inr ℝ ℝ (Space 3)).iteratedFDeriv_comp_right
          (f := fun q : ℝ × Space 3 => h (p.1 + q.1) q.2)
          (hh_cd.comp ((contDiff_const.add contDiff_fst).prodMk contDiff_snd)) (i := b) p.2 (by simp)
        have h2 : (fun q : ℝ × Space 3 => h (p.1 + q.1) q.2) ∘ ContinuousLinearMap.inr ℝ ℝ (Space 3) = h p.1 := by
          ext y; simp
        rw [h2] at h1
        have h3 : iteratedFDeriv ℝ b (fun q : ℝ × Space 3 => h (p.1 + q.1) q.2) (0, p.2) =
            iteratedFDeriv ℝ b (fun q : ℝ × Space 3 => h q.1 q.2) p := by
          have hadd : (fun q : ℝ × Space 3 => h (p.1 + q.1) q.2) =
              fun q => (fun z : ℝ × Space 3 => h z.1 z.2) (q + (p.1, 0)) := by
            ext ⟨a', b'⟩; simp [add_comm]
          rw [hadd]
          simpa using iteratedFDeriv_comp_add_right b (p.1, (0 : Space 3))
            (f := fun z : ℝ × Space 3 => h z.1 z.2) (0, p.2)
        have h4 := congr_arg (fun T => T m) h1
        simpa [ContinuousMultilinearMap.compContinuousLinearMap_apply, h3] using h4
      rw [hmap]
      let compL : ContinuousMultilinearMap ℝ (fun _ : Fin b => ℝ × Space 3) ℂ →L[ℝ]
          ContinuousMultilinearMap ℝ (fun _ : Fin b => Space 3) ℂ :=
        LinearMap.mkContinuous
          { toFun := fun M => M.compContinuousLinearMap (fun _ => ContinuousLinearMap.inr ℝ ℝ (Space 3))
            map_add' := fun M₁ M₂ => by ext m; simp
            map_smul' := fun c M => by ext m; simp }
          1
          (fun M => by
            rw [one_mul]
            refine (M.norm_compContinuousLinearMap_le (fun _ => ContinuousLinearMap.inr ℝ ℝ (Space 3))).trans ?_
            have hinr : ‖ContinuousLinearMap.inr ℝ ℝ (Space 3)‖ ≤ 1 :=
              ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by simp
            exact mul_le_of_le_one_right (norm_nonneg M)
              (by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]; exact pow_le_one₀ (norm_nonneg _) hinr))
      exact compL.contDiff.comp (hh_cd.iteratedFDeriv_right (m := (∞ : WithTop ℕ∞)) (by simp))
    have hcd_a : ∀ j : ℕ, ContDiff ℝ (∞ : WithTop ℕ∞)
        (fun p : ℝ × Space 3 => iteratedDeriv j (fun r => iteratedFDeriv ℝ b (h r) p.2) p.1) := by
      intro j
      induction j with
      | zero => simpa [iteratedDeriv_zero] using hcd_b
      | succ n ih =>
        have hrew : (fun p : ℝ × Space 3 => iteratedDeriv (n + 1) (fun r => iteratedFDeriv ℝ b (h r) p.2) p.1) =
            fun p => fderiv ℝ (fun q : ℝ × Space 3 => iteratedDeriv n (fun r => iteratedFDeriv ℝ b (h r) q.2) q.1) p
              ((1 : ℝ), (0 : Space 3)) := by
          funext p; rw [iteratedDeriv_succ]
          have hpath : HasDerivAt (fun r : ℝ => (r, p.2)) ((1 : ℝ), (0 : Space 3)) p.1 :=
            (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
          exact ((ih.differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt p.1 hpath).deriv
        rw [hrew]
        exact (ContinuousLinearMap.apply ℝ _ ((1 : ℝ), (0 : Space 3))).contDiff.comp
          (ih.fderiv_right (m := (∞ : WithTop ℕ∞)) (by simp))
    exact (continuous_pow 2).comp (hcd_a a).continuous.norm
  have hzero_out : ∀ ρ : ℝ, ρ ∉ Icc (c₀ / 4) (2 * C₀ + 2) → ∀ u : Space 3,
      iteratedDeriv a (fun r => iteratedFDeriv ℝ b (h r) u) ρ = 0 := by
    intro ρ hρ u
    have hopen : IsOpen ((Icc (c₀ / 4) (2 * C₀ + 2))ᶜ) := isClosed_Icc.isOpen_compl
    have hEv : (fun r => iteratedFDeriv ℝ b (h r) u) =ᶠ[nhds ρ] fun _ => 0 := by
      filter_upwards [hopen.mem_nhds hρ] with r hr
      have hr0 : h r = fun _ => (0 : ℂ) := funext fun y => hh_supp r hr y
      rw [hr0]
      cases b with
      | zero => ext v; simp
      | succ b' => rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero b')]; rfl
    rw [(hEv.iteratedDeriv a).eq_of_nhds]
    cases a with
    | zero => simp
    | succ a' => simp [iteratedDeriv_const]
  have hslice_int : ∀ r : ℝ, Integrable (fun ω_sph : Metric.sphere (0 : Space 3) 1 => F (r, (ω_sph : Space 3)))
      (volume : Measure (Space 3)).toSphere := fun r =>
    integrableOn_univ.1
      ((hcont_joint.comp (continuous_const.prodMk continuous_subtypeVal)).continuousOn.integrableOn_compact
        isCompact_univ)
  constructor
  · exact hslice_int
  · have hc : Continuous (fun p : ℝ × Metric.sphere (0 : Space 3) 1 => F (p.1, (p.2 : Space 3))) :=
      hcont_joint.comp (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd))
    have hK : IsCompact (Icc (c₀ / 4) (2 * C₀ + 2) ×ˢ (Set.univ : Set (Metric.sphere (0 : Space 3) 1))) :=
      isCompact_Icc.prod isCompact_univ
    obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hc.continuousOn
    let B : ℝ := max M 0 * ((volume : Measure (Space 3)).toSphere Set.univ).toReal
    have hdom : Integrable ((Icc (c₀ / 4) (2 * C₀ + 2)).indicator (fun _ : ℝ => B)) volume :=
      (integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc
    have hmeas : AEStronglyMeasurable (fun ρ : ℝ => ∫ ω_sph : Metric.sphere (0 : Space 3) 1,
        F (ρ, (ω_sph : Space 3)) ∂(volume : Measure (Space 3)).toSphere) volume := by
      refine Continuous.aestronglyMeasurable ?_
      rw [Metric.continuous_iff]
      intro ρ₀ ε hε
      let K₁ : Set (ℝ × Metric.sphere (0 : Space 3) 1) :=
        Icc (ρ₀ - 1) (ρ₀ + 1) ×ˢ (Set.univ : Set (Metric.sphere (0 : Space 3) 1))
      have hK₁ : IsCompact K₁ := isCompact_Icc.prod isCompact_univ
      have huc : UniformContinuousOn (fun p : ℝ × Metric.sphere (0 : Space 3) 1 => F (p.1, (p.2 : Space 3))) K₁ :=
        hK₁.uniformContinuousOn_of_continuous hc.continuousOn
      let S_vol : ℝ := ((volume : Measure (Space 3)).toSphere Set.univ).toReal + 1
      have hSvol_pos : 0 < S_vol := by dsimp [S_vol]; linarith [ENNReal.toReal_nonneg (a := (volume : Measure (Space 3)).toSphere Set.univ)]
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.1 huc (ε / S_vol) (div_pos hε hSvol_pos)
      refine ⟨min 1 δ, lt_min zero_lt_one hδ_pos, fun ρ hρ => ?_⟩
      rw [Real.dist_eq]
      have hρ1 : ρ ∈ Icc (ρ₀ - 1) (ρ₀ + 1) := by
        rw [Real.dist_eq, abs_lt] at hρ
        have hmin1 : min 1 δ ≤ 1 := min_le_left 1 δ
        exact ⟨by linarith [hρ.1], by linarith [hρ.2]⟩
      have hρ01 : ρ₀ ∈ Icc (ρ₀ - 1) (ρ₀ + 1) := ⟨by linarith, by linarith⟩
      have hi1 := hslice_int ρ
      have hi0 := hslice_int ρ₀
      rw [← integral_sub hi1 hi0, ← Real.norm_eq_abs]
      calc ‖∫ ω_sph : Metric.sphere (0 : Space 3) 1,
              (F (ρ, (ω_sph : Space 3)) - F (ρ₀, (ω_sph : Space 3)))
                ∂(volume : Measure (Space 3)).toSphere‖
          ≤ ∫ ω_sph : Metric.sphere (0 : Space 3) 1,
              ‖F (ρ, (ω_sph : Space 3)) - F (ρ₀, (ω_sph : Space 3))‖
                ∂(volume : Measure (Space 3)).toSphere := norm_integral_le_integral_norm _
        _ ≤ ∫ _ω_sph : Metric.sphere (0 : Space 3) 1, (ε / S_vol) ∂(volume : Measure (Space 3)).toSphere := by
            refine integral_mono (hi1.sub hi0).norm (integrable_const _) fun ω_sph => ?_
            have hdist_p : dist (ρ, ω_sph) (ρ₀, ω_sph) < δ := by
              rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
              exact lt_of_lt_of_le hρ (min_le_right 1 δ)
            have hle := (hδ (ρ, ω_sph) ⟨hρ1, Set.mem_univ _⟩ (ρ₀, ω_sph) ⟨hρ01, Set.mem_univ _⟩ hdist_p).le
            rwa [Real.dist_eq, ← Real.norm_eq_abs] at hle
        _ = ((volume : Measure (Space 3)).toSphere Set.univ).toReal * (ε / S_vol) := by
            rw [integral_const, smul_eq_mul, Measure.real_def]
        _ < S_vol * (ε / S_vol) := mul_lt_mul_of_pos_right (by dsimp [S_vol]; linarith) (div_pos hε hSvol_pos)
        _ = ε := mul_div_cancel₀ ε hSvol_pos.ne'
    refine hdom.mono' hmeas (Filter.Eventually.of_forall fun ρ => ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
    by_cases hρ : ρ ∈ Icc (c₀ / 4) (2 * C₀ + 2)
    · rw [Set.indicator_of_mem hρ]
      calc ∫ ω_sph : Metric.sphere (0 : Space 3) 1,
              ‖iteratedDeriv a (fun r => iteratedFDeriv ℝ b (h r) (ω_sph : Space 3)) ρ‖ ^ 2
                ∂(volume : Measure (Space 3)).toSphere
          ≤ ∫ _ω_sph : Metric.sphere (0 : Space 3) 1, max M 0 ∂(volume : Measure (Space 3)).toSphere := by
            refine integral_mono (hslice_int ρ) (integrable_const _) fun ω_sph => ?_
            have h1 := hM (ρ, ω_sph) ⟨hρ, Set.mem_univ _⟩
            rw [Real.norm_of_nonneg (sq_nonneg _)] at h1
            exact h1.trans (le_max_left _ _)
        _ = B := by rw [integral_const, smul_eq_mul, Measure.real_def, mul_comm]
    · rw [Set.indicator_of_notMem hρ]
      have h0 : ∀ ω_sph : Metric.sphere (0 : Space 3) 1,
          ‖iteratedDeriv a (fun r => iteratedFDeriv ℝ b (h r) (ω_sph : Space 3)) ρ‖ ^ 2 = 0 := fun ω_sph => by
        rw [hzero_out ρ hρ (ω_sph : Space 3)]; simp
      simp_rw [h0, integral_zero]; exact le_rfl

set_option maxHeartbeats 800000 in
/-- **Summed Forward Sobolev Bound (`chart_forward_sum_Sob_le`)**:
`A⁻² ∑_{θ ∈ Θ} Sob_sq (2 * J') (vChart ... θ ...) ≤ C_fwd * (1 + H / A²)^{4 J'} * S_norm_sq (2 * J') A h`. -/
lemma chart_forward_sum_Sob_le
    (hArch : ∀ (e₁ e₂ ν : Space 3),
      ‖e₁‖ = 1 → ‖e₂‖ = 1 → ‖ν‖ = 1 →
      inner ℝ e₁ e₂ = 0 → inner ℝ e₁ ν = 0 → inner ℝ e₂ ν = 0 →
      ∀ (f : Space 3 → ℂ), Continuous f →
        (∫ ω_sph : Metric.sphere (0 : Space 3) 1, f (ω_sph : Space 3) ∂(volume : Measure (Space 3)).toSphere) =
        ∫ u in (-1 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi),
          f (u • ν + Real.sqrt (1 - u ^ 2) • (Real.cos φ • e₁ + Real.sin φ • e₂)))
    (c₀ C₀ : ℝ) (hc₀ : 0 < c₀) (hc₀C₀ : c₀ < C₀) (J' : ℕ)
    (C_lam : ℕ → ℝ) (hClam_pos : ∀ j, 0 < C_lam j) :
    ∃ C_fwd : ℝ, 1 ≤ C_fwd ∧
      ∀ (H A : ℝ) (P P_star : Param 3) (Θ : Finset (Space 3))
        (e₁ e₂ : Space 3 → Space 3) (lam : Space 3 → Space 3 → ℝ) (h : ℝ → Space 3 → ℂ),
        0 ≤ H → 20 ≤ A → euclidParamNorm (P - P_star) < 4 * H →
        IsMaximalSeparated (1 / A) Θ →
        (∀ θ ∈ Θ, ‖e₁ θ‖ = 1 ∧ ‖e₂ θ‖ = 1 ∧
          inner ℝ (e₁ θ) (e₂ θ) = 0 ∧ inner ℝ (e₁ θ) θ = 0 ∧ inner ℝ (e₂ θ) θ = 0 ∧
          ∀ v : Space 3, v = (inner ℝ v (e₁ θ)) • e₁ θ + (inner ℝ v (e₂ θ)) • e₂ θ + (inner ℝ v θ) • θ) →
        (∀ θ ∈ Θ, ContDiff ℝ (∞ : WithTop ℕ∞) (lam θ)) →
        (∀ θ ∈ Θ, ∀ x : Space 3, 2 / A ≤ ‖x - θ‖ → lam θ x = 0) →
        (∀ j ≤ 2 * J', ∀ θ ∈ Θ, ∀ u ∈ unitSphere 3, ‖iteratedFDeriv ℝ j (lam θ) u‖ ≤ C_lam j * A ^ j) →
        ContDiff ℝ (∞ : WithTop ℕ∞) (fun p : ℝ × Space 3 => h p.1 p.2) →
        (∀ ρ : ℝ, ρ ∉ Icc (c₀ / 2) (2 * C₀) → ∀ u : Space 3, h ρ u = 0) →
        A ^ (-2 : ℤ) * ∑ θ ∈ Θ, Sob_sq (2 * J') (vChart c₀ C₀ P P_star A θ (e₁ θ) (e₂ θ) (lam θ) h) ≤
          C_fwd * (1 + H / A ^ 2) ^ (4 * J') * S_norm_sq (2 * J') A h := by
  obtain ⟨C_sob, hCsob_pos, hSob⟩ := Sob_sq_le_sum_iteratedFDeriv_sq (2 * J')
  obtain ⟨C_v, hCv1, hVderiv⟩ := vChart_deriv_le c₀ C₀ hc₀ hc₀C₀ (2 * J') C_lam hClam_pos
  obtain ⟨C_pack, hCpack_pos, hPack⟩ := Assembly3DProp63L1.sphere_cap_packing_le
  let K_ov : ℝ := C_pack * 4 + 1
  let N : ℕ := 2 * J'
  let C_fwd : ℝ := C_sob * ((N + 1 : ℝ) * (K_ov * (2 * C₀) ^ 2 * C_v ^ 2 * ((N + 1 : ℝ) ^ 2))) + 1
  have hCfwd1 : 1 ≤ C_fwd := by
    dsimp [C_fwd, K_ov]
    have hnn : 0 ≤ C_sob * ((N + 1 : ℝ) * ((C_pack * 4 + 1) * (2 * C₀) ^ 2 * C_v ^ 2 * ((N + 1 : ℝ) ^ 2))) := by
      positivity
    linarith
  refine ⟨C_fwd, hCfwd1, ?_⟩
  intro H A P P_star Θ e₁ e₂ lam h hH hA hPdist hΘ hFr hlam_cd hlam_supp hlam_deriv hh_cd hh_supp
  have hA_pos : 0 < A := by linarith
  have hHA_nn : 0 ≤ H / A ^ 2 := by positivity
  let v : Space 3 → Space 3 → ℂ := fun θ => vChart c₀ C₀ P P_star A θ (e₁ θ) (e₂ θ) (lam θ) h
  have hv_props : ∀ θ ∈ Θ, ContDiff ℝ (∞ : WithTop ℕ∞) (v θ) ∧ HasCompactSupport (v θ) ∧
      (∀ ξ : Space 3, ¬(ξ 0 ∈ Icc (c₀ / 2) (2 * C₀) ∧ ξ 1 ^ 2 + ξ 2 ^ 2 ≤ (2 * ξ 0) ^ 2) → v θ ξ = 0) :=
    fun θ hθ => vChart_contDiff_and_support c₀ C₀ hc₀ hc₀C₀ P P_star A hA θ (e₁ θ) (e₂ θ)
      (hFr θ hθ).1 (hFr θ hθ).2.1 (mem_sphere_zero_iff_norm.1 (hΘ.1 θ hθ))
      (hFr θ hθ).2.2.1 (hFr θ hθ).2.2.2.1 (hFr θ hθ).2.2.2.2.1
      (lam θ) (hlam_cd θ hθ) (hlam_supp θ hθ) h hh_cd hh_supp
  -- Step 1: Bound `Sob_sq N (v θ)` via `Sob_sq_le_sum_iteratedFDeriv_sq`
  have hstep1 : A ^ (-2 : ℤ) * ∑ θ ∈ Θ, Sob_sq N (v θ) ≤
      C_sob * ∑ k ∈ Finset.range (N + 1),
        A ^ (-2 : ℤ) * ∑ θ ∈ Θ, ∫ ξ : Space 3, ‖iteratedFDeriv ℝ k (v θ) ξ‖ ^ 2 := by
    have h1 : ∑ θ ∈ Θ, Sob_sq N (v θ) ≤
        ∑ θ ∈ Θ, (C_sob * ∑ k ∈ Finset.range (N + 1), ∫ ξ : Space 3, ‖iteratedFDeriv ℝ k (v θ) ξ‖ ^ 2) :=
      Finset.sum_le_sum fun θ hθ => hSob (v θ) (hv_props θ hθ).1 (hv_props θ hθ).2.1
    rw [← Finset.mul_sum, Finset.sum_comm] at h1
    calc A ^ (-2 : ℤ) * ∑ θ ∈ Θ, Sob_sq N (v θ)
        ≤ A ^ (-2 : ℤ) * (C_sob * ∑ k ∈ Finset.range (N + 1), ∑ θ ∈ Θ, ∫ ξ : Space 3, ‖iteratedFDeriv ℝ k (v θ) ξ‖ ^ 2) :=
          mul_le_mul_of_nonneg_left h1 (zpow_nonneg hA_pos.le _)
      _ = C_sob * ∑ k ∈ Finset.range (N + 1), A ^ (-2 : ℤ) * ∑ θ ∈ Θ, ∫ ξ : Space 3, ‖iteratedFDeriv ℝ k (v θ) ξ‖ ^ 2 := by
          rw [← mul_assoc, mul_comm (A ^ (-2 : ℤ)) C_sob, mul_assoc, Finset.mul_sum]
  -- Step 2: For each `k ≤ N`, bound `A⁻² ∑_{θ ∈ Θ} ∫ ‖D^k (v θ) ξ‖² dξ` by `K_ov * (2 C₀)² * C_v² * (N+1)² * (1 + H/A²)^{2N} * S_norm_sq N A h`
  have hstep2 : ∀ k ∈ Finset.range (N + 1),
      A ^ (-2 : ℤ) * ∑ θ ∈ Θ, ∫ ξ : Space 3, ‖iteratedFDeriv ℝ k (v θ) ξ‖ ^ 2 ≤
        K_ov * (2 * C₀) ^ 2 * C_v ^ 2 * (N + 1 : ℝ) ^ 2 * (1 + H / A ^ 2) ^ (4 * J') * S_norm_sq N A h := by
    intro k hk_mem
    have hk : k ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk_mem)
    -- Define `f_θ(ρ, ω_dir)` for `ρ ∈ [c₀/2, 2 C₀]`
    let f_th : Space 3 → ℝ → Space 3 → ℝ := fun θ ρ ω_dir =>
      min 1 (max 0 (2 * inner ℝ ω_dir θ)) * ρ ^ 2 *
        Real.sqrt (1 - (inner ℝ ω_dir (e₁ θ) ^ 2 + inner ℝ ω_dir (e₂ θ) ^ 2)) *
        ‖iteratedFDeriv ℝ k (v θ) (chartXi A (e₁ θ) (e₂ θ) ρ ω_dir)‖ ^ 2
    have hslice_pt : ∀ θ ∈ Θ, ∀ ρ : ℝ,
        A ^ (-2 : ℤ) * ∫ w : EuclideanSpace ℝ (Fin 2), ‖iteratedFDeriv ℝ k (v θ) (toL3 ![ρ, w 0, w 1])‖ ^ 2 =
          (if ρ ∈ Icc (c₀ / 2) (2 * C₀) then
            ∫ ω_sph : Metric.sphere (0 : Space 3) 1, f_th θ ρ (ω_sph : Space 3)
              ∂(volume : Measure (Space 3)).toSphere else 0) := by
      intro θ hθ ρ
      have hθ1 : ‖θ‖ = 1 := mem_sphere_zero_iff_norm.1 (hΘ.1 θ hθ)
      have he1 : ‖e₁ θ‖ = 1 := (hFr θ hθ).1
      have he2 : ‖e₂ θ‖ = 1 := (hFr θ hθ).2.1
      have h12 : inner ℝ (e₁ θ) (e₂ θ) = 0 := (hFr θ hθ).2.2.1
      have h1θ : inner ℝ (e₁ θ) θ = 0 := (hFr θ hθ).2.2.2.1
      have h2θ : inner ℝ (e₂ θ) θ = 0 := (hFr θ hθ).2.2.2.2.1
      have hfr := (hFr θ hθ).2.2.2.2.2
      by_cases hρ : ρ ∈ Icc (c₀ / 2) (2 * C₀)
      · rw [if_pos hρ]
        have hρ_pos : 0 < ρ := by linarith [hρ.1]
        have hf_cont : Continuous (f_th θ ρ) := by
          have hxi_cont : Continuous (fun ω_dir : Space 3 => chartXi A (e₁ θ) (e₂ θ) ρ ω_dir) :=
            (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
              fin_cases i
              · exact continuous_const
              · exact continuous_const.mul (continuous_inner.comp (continuous_id.prodMk continuous_const))
              · exact continuous_const.mul (continuous_inner.comp (continuous_id.prodMk continuous_const)))
          have h1 : Continuous (fun ω_dir : Space 3 => min (1 : ℝ) (max 0 (2 * inner ℝ ω_dir θ))) :=
            continuous_const.min (continuous_const.max (continuous_const.mul (continuous_inner.comp (continuous_id.prodMk continuous_const))))
          have h2 : Continuous (fun ω_dir : Space 3 =>
              Real.sqrt (1 - (inner ℝ ω_dir (e₁ θ) ^ 2 + inner ℝ ω_dir (e₂ θ) ^ 2))) :=
            Real.continuous_sqrt.comp (continuous_const.sub
              (((continuous_inner.comp (continuous_id.prodMk continuous_const)).pow 2).add
                ((continuous_inner.comp (continuous_id.prodMk continuous_const)).pow 2)))
          have h3 : Continuous (fun ω_dir : Space 3 =>
              ‖iteratedFDeriv ℝ k (v θ) (chartXi A (e₁ θ) (e₂ θ) ρ ω_dir)‖ ^ 2) :=
            ((((hv_props θ hθ).1.continuous_iteratedFDeriv (by simp)).comp hxi_cont).norm).pow 2
          exact ((h1.mul continuous_const).mul h2).mul h3
        have hf_supp : ∀ u ∈ unitSphere 3, 2 / A < ‖u - θ‖ → f_th θ ρ u = 0 := by
          intro u hu hgt
          dsimp [f_th]
          by_cases hpos : inner ℝ u θ ≤ 0
          · have h0 : min 1 (max 0 (2 * inner ℝ u θ)) = 0 := by
              rw [max_eq_left (by linarith)]; norm_num
            rw [h0]; ring
          · push Not at hpos
            let ξ := chartXi A (e₁ θ) (e₂ θ) ρ u
            have hzero_d : iteratedFDeriv ℝ k (v θ) ξ = 0 := by
              by_cases hcone : ξ 1 ^ 2 + ξ 2 ^ 2 ≤ (2 * ρ) ^ 2
              · let U_open : Set (Space 3) :=
                  {x : Space 3 | c₀ / 4 < x 0 ∧ x 0 < 2 * C₀ + 2 ∧ x 1 ^ 2 + x 2 ^ 2 < (3 * x 0) ^ 2}
                have hU_open : IsOpen U_open :=
                  (isOpen_lt continuous_const (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0)).inter
                    ((isOpen_lt (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0) continuous_const).inter
                      (isOpen_lt (((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 1).pow 2).add
                          ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2).pow 2))
                        ((continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0)).pow 2)))
                have hξ_U : ξ ∈ U_open := ⟨by change c₀ / 4 < ρ; linarith [hρ.1],
                  by change ρ < 2 * C₀ + 2; linarith [hρ.2],
                  by change ξ 1 ^ 2 + ξ 2 ^ 2 < (3 * ρ) ^ 2; nlinarith [sq_pos_of_pos hρ_pos]⟩
                have hom_cont : ContinuousOn (chartOmega A θ (e₁ θ) (e₂ θ)) U_open := by
                  unfold chartOmega ω_chart
                  have hcw_cont : Continuous (chartW : Space 3 → EuclideanSpace ℝ (Fin 2)) :=
                    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
                      fin_cases i
                      · exact PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 1
                      · exact PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2)
                  have h1 : ContinuousOn (fun x : Space 3 => Real.sqrt (1 - ‖chartW x‖ ^ 2 / (A * x 0) ^ 2) • θ) U_open :=
                    (Real.continuous_sqrt.comp_continuousOn (continuousOn_const.sub
                      (((continuous_norm.pow 2).comp hcw_cont).continuousOn.div
                        ((continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0)).pow 2).continuousOn
                        fun x hx => pow_ne_zero 2 (mul_pos hA_pos (by linarith [hx.1])).ne'))).smul continuousOn_const
                  have h2 : ContinuousOn (fun x : Space 3 =>
                      (A * x 0)⁻¹ • (chartW x 0 • e₁ θ + chartW x 1 • e₂ θ)) U_open :=
                    ((continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0)).continuousOn.inv₀
                      fun x hx => (mul_pos hA_pos (by linarith [hx.1])).ne').smul
                      (((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 1).continuousOn.smul continuousOn_const).add
                        ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2).continuousOn.smul continuousOn_const))
                  exact h1.add h2
                have hom_eq_u : chartOmega A θ (e₁ θ) (e₂ θ) ξ = u :=
                  chartOmega_chartXi_cancel A hA_pos θ (e₁ θ) (e₂ θ) he1 he2 hθ1 h12 h1θ h2θ hfr ρ hρ_pos u hu hpos.le
                have hgt_ξ : 2 / A < ‖chartOmega A θ (e₁ θ) (e₂ θ) ξ - θ‖ := by rwa [hom_eq_u]
                have hopen_far : IsOpen (U_open ∩ {x : Space 3 | 2 / A < ‖chartOmega A θ (e₁ θ) (e₂ θ) x - θ‖}) := by
                  have hc : ContinuousOn (fun x : Space 3 => ‖chartOmega A θ (e₁ θ) (e₂ θ) x - θ‖) U_open :=
                    (hom_cont.sub continuousOn_const).norm
                  exact hc.isOpen_inter_preimage hU_open isOpen_Ioi
                have hEv0 : v θ =ᶠ[nhds ξ] fun _ => (0 : ℂ) := by
                  filter_upwards [hopen_far.mem_nhds ⟨hξ_U, hgt_ξ⟩] with x hx
                  dsimp [v]; unfold vChart
                  split_ifs
                  · rw [hlam_supp θ hθ _ hx.2.le]; simp
                  · rfl
                rw [(hEv0.iteratedFDeriv ℝ k).eq_of_nhds]
                cases k with
                | zero => ext m; simp
                | succ k' => rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k')]; rfl
              · push Not at hcone
                let V_zero : Set (Space 3) := {x : Space 3 | (2 * x 0) ^ 2 < x 1 ^ 2 + x 2 ^ 2}
                have hV_open : IsOpen V_zero :=
                  isOpen_lt ((continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0)).pow 2)
                    (((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 1).pow 2).add
                      ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2).pow 2))
                have hEv0 : v θ =ᶠ[nhds ξ] fun _ => (0 : ℂ) := by
                  filter_upwards [hV_open.mem_nhds hcone] with x hx
                  exact (hv_props θ hθ).2.2 x fun hgood => by
                    simp only [V_zero, Set.mem_ofPred_eq] at hx; linarith [hgood.2, hx]
                rw [(hEv0.iteratedFDeriv ℝ k).eq_of_nhds]
                cases k with
                | zero => ext m; simp
                | succ k' => rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k')]; rfl
            rw [hzero_d]; simp
        rw [sphere_hemisphere_integral_real hArch hθ1 he1 he2 h12 h1θ h2θ hA hρ_pos (f_th θ ρ) hf_cont hf_supp]
        congr 1
        refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
        dsimp only
        by_cases hw : ‖w‖ < A * ρ / 2
        · rw [if_pos hw]
          let ξ := toL3 ![ρ, w 0, w 1]
          have hξ0 : ξ 0 = ρ := rfl
          have hcw : chartW ξ = w := by ext i; fin_cases i <;> rfl
          have hcancel : chartXi A (e₁ θ) (e₂ θ) ρ (ω_chart A ρ θ (e₁ θ) (e₂ θ) w) = ξ := by
            have h := chartXi_chartOmega_cancel A hA_pos θ (e₁ θ) (e₂ θ) he1 he2 hθ1 h12 h1θ h2θ ξ hρ_pos
            simpa [chartOmega, hξ0, hcw] using h
          have hθ1' : inner ℝ θ (e₁ θ) = 0 := by rw [real_inner_comm]; exact h1θ
          have hθ2' : inner ℝ θ (e₂ θ) = 0 := by rw [real_inner_comm]; exact h2θ
          have h21' : inner ℝ (e₂ θ) (e₁ θ) = 0 := by rw [real_inner_comm]; exact h12
          have hrad_ge : 3 / 4 ≤ 1 - ‖w‖ ^ 2 / (A * ρ) ^ 2 := by
            have hAρ : 0 < A * ρ := mul_pos hA_pos hρ_pos
            have h1 : ‖w‖ ^ 2 < (A * ρ / 2) ^ 2 := pow_lt_pow_left₀ hw (norm_nonneg w) two_ne_zero
            have h2 : ‖w‖ ^ 2 / (A * ρ) ^ 2 ≤ 1 / 4 := by
              rw [div_le_iff₀ (sq_pos_of_pos hAρ)]; linarith [show (A * ρ / 2) ^ 2 = (1 / 4 : ℝ) * (A * ρ) ^ 2 by ring]
            linarith
          have hrad_pos : 0 < 1 - ‖w‖ ^ 2 / (A * ρ) ^ 2 := by linarith
          have hin_θ : inner ℝ (ω_chart A ρ θ (e₁ θ) (e₂ θ) w) θ = Real.sqrt (1 - ‖w‖ ^ 2 / (A * ρ) ^ 2) := by
            unfold ω_chart
            simp only [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hθ1, h1θ, h2θ, mul_zero,
              add_zero, one_pow, mul_one]
          have hin_e1 : inner ℝ (ω_chart A ρ θ (e₁ θ) (e₂ θ) w) (e₁ θ) = (A * ρ)⁻¹ * w 0 := by
            unfold ω_chart
            simp only [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hθ1', h21', he1]
            ring
          have hin_e2 : inner ℝ (ω_chart A ρ θ (e₁ θ) (e₂ θ) w) (e₂ θ) = (A * ρ)⁻¹ * w 1 := by
            unfold ω_chart
            simp only [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hθ2', h12, he2]
            ring
          have hmin1 : min 1 (max 0 (2 * inner ℝ (ω_chart A ρ θ (e₁ θ) (e₂ θ) w) θ)) = 1 := by
            rw [hin_θ]
            have hsq : (1 / 2 : ℝ) ≤ Real.sqrt (1 - ‖w‖ ^ 2 / (A * ρ) ^ 2) := by
              rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
              exact Real.sqrt_le_sqrt (by linarith)
            rw [max_eq_right (by linarith), min_eq_left (by linarith)]
          have hsum_sq : inner ℝ (ω_chart A ρ θ (e₁ θ) (e₂ θ) w) (e₁ θ) ^ 2 +
              inner ℝ (ω_chart A ρ θ (e₁ θ) (e₂ θ) w) (e₂ θ) ^ 2 = ‖w‖ ^ 2 / (A * ρ) ^ 2 := by
            rw [hin_e1, hin_e2, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
            simp only [Real.norm_eq_abs, sq_abs]
            field_simp [hA_pos.ne', hρ_pos.ne']
          have hJ_cancel : J_A A ρ w * (ρ ^ 2 * Real.sqrt (1 - ‖w‖ ^ 2 / (A * ρ) ^ 2)) = 1 := by
            unfold J_A
            rw [Real.sqrt_eq_rpow]
            calc ρ ^ (-2 : ℤ) * (1 - ‖w‖ ^ 2 / (A * ρ) ^ 2) ^ (-(1 / 2 : ℝ)) *
                  (ρ ^ 2 * (1 - ‖w‖ ^ 2 / (A * ρ) ^ 2) ^ (1 / 2 : ℝ))
                = (ρ ^ (-2 : ℤ) * ρ ^ (2 : ℕ)) *
                  ((1 - ‖w‖ ^ 2 / (A * ρ) ^ 2) ^ (-(1 / 2 : ℝ)) * (1 - ‖w‖ ^ 2 / (A * ρ) ^ 2) ^ (1 / 2 : ℝ)) := by ring
              _ = 1 * 1 := by
                  rw [← zpow_natCast ρ 2, ← zpow_add₀ hρ_pos.ne',
                    show (-2 : ℤ) + ((2 : ℕ) : ℤ) = 0 by norm_num, zpow_zero,
                    ← Real.rpow_add hrad_pos, neg_add_cancel, Real.rpow_zero]
              _ = 1 := one_mul 1
          dsimp [f_th]
          rw [hmin1, one_mul, hsum_sq, hcancel, ← mul_assoc, hJ_cancel, one_mul]
        · rw [if_neg hw]
          push Not at hw
          let ξ := toL3 ![ρ, w 0, w 1]
          let V_zero : Set (Space 3) := {x : Space 3 | (2 * x 0) ^ 2 < x 1 ^ 2 + x 2 ^ 2}
          have hV_open : IsOpen V_zero :=
            isOpen_lt ((continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0)).pow 2)
              (((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 1).pow 2).add
                ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2).pow 2))
          have hξ_V : ξ ∈ V_zero := by
            change (2 * ρ) ^ 2 < w 0 ^ 2 + w 1 ^ 2
            have hwsq : w 0 ^ 2 + w 1 ^ 2 = ‖w‖ ^ 2 := by
              rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
            rw [hwsq]
            have h1 : (10 * ρ) ^ 2 ≤ ‖w‖ ^ 2 :=
              pow_le_pow_left₀ (by linarith) (by nlinarith) 2
            nlinarith [sq_pos_of_pos hρ_pos]
          have hEv0 : v θ =ᶠ[nhds ξ] fun _ => (0 : ℂ) := by
            filter_upwards [hV_open.mem_nhds hξ_V] with x hx
            exact (hv_props θ hθ).2.2 x fun hgood => by
              simp only [V_zero, Set.mem_ofPred_eq] at hx; linarith [hgood.2, hx]
          rw [(hEv0.iteratedFDeriv ℝ k).eq_of_nhds]
          have h0 : ‖iteratedFDeriv ℝ k (fun _ : Space 3 => (0 : ℂ)) ξ‖ = 0 := by
            cases k with
            | zero => simp
            | succ k' => rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k')]; simp
          rw [h0]; simp
      · rw [if_neg hρ]
        have hzero_w : ∀ w : EuclideanSpace ℝ (Fin 2),
            ‖iteratedFDeriv ℝ k (v θ) (toL3 ![ρ, w 0, w 1])‖ ^ 2 = 0 := by
          intro w
          let ξ := toL3 ![ρ, w 0, w 1]
          let V_zero : Set (Space 3) := {x : Space 3 | x 0 < c₀ / 2 ∨ 2 * C₀ < x 0}
          have hV_open : IsOpen V_zero :=
            (isOpen_lt (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0) continuous_const).union
              (isOpen_lt continuous_const (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0))
          have hξ_V : ξ ∈ V_zero := by
            simp only [V_zero, Set.mem_ofPred_eq]
            change ρ < c₀ / 2 ∨ 2 * C₀ < ρ
            by_contra hnot; push Not at hnot; exact hρ hnot
          have hEv0 : v θ =ᶠ[nhds ξ] fun _ => (0 : ℂ) := by
            filter_upwards [hV_open.mem_nhds hξ_V] with x hx
            exact (hv_props θ hθ).2.2 x fun hgood => by
              rcases hx with h1 | h2
              · linarith [hgood.1.1]
              · linarith [hgood.1.2]
          rw [(hEv0.iteratedFDeriv ℝ k).eq_of_nhds]
          cases k with
          | zero => simp
          | succ k' => rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k')]; simp
        simp_rw [hzero_w]; simp
    have hslice_eq : ∀ θ ∈ Θ,
        A ^ (-2 : ℤ) * ∫ ξ : Space 3, ‖iteratedFDeriv ℝ k (v θ) ξ‖ ^ 2 =
          ∫ ρ : ℝ, (if ρ ∈ Icc (c₀ / 2) (2 * C₀) then
            ∫ ω_sph : Metric.sphere (0 : Space 3) 1, f_th θ ρ (ω_sph : Space 3)
              ∂(volume : Measure (Space 3)).toSphere else 0) := by
      intro θ hθ
      have hint_v : Integrable (fun ξ : Space 3 => ‖iteratedFDeriv ℝ k (v θ) ξ‖ ^ 2) volume :=
        ((continuous_pow 2).comp ((hv_props θ hθ).1.continuous_iteratedFDeriv (by simp)).norm).integrable_of_hasCompactSupport
          (((hv_props θ hθ).2.1.iteratedFDeriv (𝕜 := ℝ) k).norm.comp_left (g := fun x : ℝ => x ^ 2) (by norm_num))
      rw [integral_space3_eq_iterated_chartW _ hint_v, ← integral_const_mul]
      exact integral_congr_ae (Filter.Eventually.of_forall fun ρ => hslice_pt θ hθ ρ)
    have hint_th : ∀ θ ∈ Θ, Integrable (fun ρ : ℝ => if ρ ∈ Icc (c₀ / 2) (2 * C₀) then
        ∫ ω_sph : Metric.sphere (0 : Space 3) 1, f_th θ ρ (ω_sph : Space 3)
          ∂(volume : Measure (Space 3)).toSphere else 0) volume := by
      intro θ hθ
      have hint_v : Integrable (fun ξ : Space 3 => ‖iteratedFDeriv ℝ k (v θ) ξ‖ ^ 2) volume :=
        ((continuous_pow 2).comp ((hv_props θ hθ).1.continuous_iteratedFDeriv (by simp)).norm).integrable_of_hasCompactSupport
          (((hv_props θ hθ).2.1.iteratedFDeriv (𝕜 := ℝ) k).norm.comp_left (g := fun x : ℝ => x ^ 2) (by norm_num))
      let e3 : (Fin 3 → ℝ) ≃ᵐ ℝ × (Fin 2 → ℝ) := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0
      let e_to3 : (Fin 3 → ℝ) ≃ᵐ Space 3 := (PiLp.homeomorph 2 (fun _ : Fin 3 => ℝ)).symm.toMeasurableEquiv
      let e_to2 : (Fin 2 → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin 2) := (PiLp.homeomorph 2 (fun _ : Fin 2 => ℝ)).symm.toMeasurableEquiv
      let Φ : ℝ × EuclideanSpace ℝ (Fin 2) ≃ᵐ Space 3 :=
        ((MeasurableEquiv.refl ℝ).prodCongr e_to2.symm).trans (e3.symm.trans e_to3)
      have hmp_Φ : MeasurePreserving Φ (volume.prod volume) volume :=
        ((MeasurePreserving.id volume).prod (PiLp.volume_preserving_toLp (Fin 2)).symm).trans
          ((MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm.trans
            (PiLp.volume_preserving_toLp (Fin 3)))
      have hp : Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin 2) => ‖iteratedFDeriv ℝ k (v θ) (Φ p)‖ ^ 2) (volume.prod volume) :=
        (hmp_Φ.integrable_comp_emb Φ.measurableEmbedding).2 hint_v
      have h1 : Integrable (fun ρ : ℝ => A ^ (-2 : ℤ) * ∫ w : EuclideanSpace ℝ (Fin 2),
          ‖iteratedFDeriv ℝ k (v θ) (toL3 ![ρ, w 0, w 1])‖ ^ 2) volume :=
        (hp.integral_prod_left.congr (Filter.Eventually.of_forall fun ρ =>
          integral_congr_ae (Filter.Eventually.of_forall fun w => by
            dsimp only
            have : Φ (ρ, w) = toL3 ![ρ, w 0, w 1] := by ext i; fin_cases i <;> rfl
            rw [this]))).const_mul _
      exact h1.congr (Filter.Eventually.of_forall fun ρ => hslice_pt θ hθ ρ)
    -- Pointwise sphere bound: for every `ρ ∈ [c₀/2, 2 C₀]` and `ω_sph ∈ 𝕊²`:
    -- `∑ θ ∈ Θ, f_th θ ρ ω_sph ≤ K_ov * (2 C₀)² * C_v² * (N+1)² * (1 + H/A²)^{4 J'} * ∑_{a+b ≤ N} A^{-2b} ‖∂_ρ^a D_ω^b h‖²`
    let G_sph : ℝ → Space 3 → ℝ := fun ρ ω_dir =>
      ∑ a ∈ Finset.range (N + 1), ∑ b ∈ Finset.range (N + 1 - a),
        A ^ (-(2 * b : ℤ)) *
          ‖iteratedDeriv a (fun r => iteratedFDeriv ℝ b (h r) ω_dir) ρ‖ ^ 2
    have hpt_sum : ∀ ρ ∈ Icc (c₀ / 2) (2 * C₀), ∀ ω_sph : Metric.sphere (0 : Space 3) 1,
        ∑ θ ∈ Θ, f_th θ ρ (ω_sph : Space 3) ≤
          K_ov * (2 * C₀) ^ 2 * C_v ^ 2 * (N + 1 : ℝ) ^ 2 * (1 + H / A ^ 2) ^ (4 * J') *
            G_sph ρ (ω_sph : Space 3) := by
      intro ρ hρ ω_sph
      have hρ_pos : 0 < ρ := by linarith [hρ.1]
      let u : Space 3 := (ω_sph : Space 3)
      have hu : u ∈ unitSphere 3 := ω_sph.2
      let Θ_near : Finset (Space 3) := Θ.filter (fun θ => ‖u - θ‖ ≤ 2 / A)
      have hcard_near : (Θ_near.card : ℝ) ≤ K_ov := by
        have hpk := hPack A (2 / A) u Θ_near hA (by rw [div_le_div_iff₀ hA_pos hA_pos]; linarith) hu
          (fun θ hθ => hΘ.1 θ (Finset.mem_filter.1 hθ).1)
          (fun θ₁ h₁ θ₂ h₂ hne => hΘ.2.1 θ₁ (Finset.mem_filter.1 h₁).1 θ₂ (Finset.mem_filter.1 h₂).1 hne)
          (fun θ hθ => by rw [norm_sub_rev]; exact (Finset.mem_filter.1 hθ).2)
        have hmul2 : (2 / A * A) ^ 2 = 4 := by field_simp [hA_pos.ne']; norm_num
        rw [hmul2] at hpk; dsimp [K_ov]; linarith
      have hsum_filt : ∑ θ ∈ Θ, f_th θ ρ u = ∑ θ ∈ Θ_near, f_th θ ρ u := by
        refine (Finset.sum_subset (Finset.filter_subset _ Θ) fun θ hθ hnot => ?_).symm
        have hgt : 2 / A < ‖u - θ‖ := by
          by_contra hle; push Not at hle; exact hnot (Finset.mem_filter.2 ⟨hθ, hle⟩)
        -- Use the exact same vanishing check: `f_th θ ρ u = 0` when `2 / A < ‖u - θ‖`
        have hθ1 : ‖θ‖ = 1 := mem_sphere_zero_iff_norm.1 (hΘ.1 θ hθ)
        have he1 : ‖e₁ θ‖ = 1 := (hFr θ hθ).1
        have he2 : ‖e₂ θ‖ = 1 := (hFr θ hθ).2.1
        have h12 : inner ℝ (e₁ θ) (e₂ θ) = 0 := (hFr θ hθ).2.2.1
        have h1θ : inner ℝ (e₁ θ) θ = 0 := (hFr θ hθ).2.2.2.1
        have h2θ : inner ℝ (e₂ θ) θ = 0 := (hFr θ hθ).2.2.2.2.1
        have hfr := (hFr θ hθ).2.2.2.2.2
        dsimp [f_th]
        by_cases hpos : inner ℝ u θ ≤ 0
        · have h0 : min 1 (max 0 (2 * inner ℝ u θ)) = 0 := by
            rw [max_eq_left (by linarith)]; norm_num
          rw [h0]; ring
        · push Not at hpos
          let ξ := chartXi A (e₁ θ) (e₂ θ) ρ u
          have hzero_d : iteratedFDeriv ℝ k (v θ) ξ = 0 := by
            by_cases hcone : ξ 1 ^ 2 + ξ 2 ^ 2 ≤ (2 * ρ) ^ 2
            · let U_open : Set (Space 3) :=
                {x : Space 3 | c₀ / 4 < x 0 ∧ x 0 < 2 * C₀ + 2 ∧ x 1 ^ 2 + x 2 ^ 2 < (3 * x 0) ^ 2}
              have hU_open : IsOpen U_open :=
                (isOpen_lt continuous_const (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0)).inter
                  ((isOpen_lt (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0) continuous_const).inter
                    (isOpen_lt (((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 1).pow 2).add
                        ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2).pow 2))
                      ((continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0)).pow 2)))
              have hξ_U : ξ ∈ U_open := ⟨by change c₀ / 4 < ρ; linarith [hρ.1],
                by change ρ < 2 * C₀ + 2; linarith [hρ.2],
                by change ξ 1 ^ 2 + ξ 2 ^ 2 < (3 * ρ) ^ 2; nlinarith [sq_pos_of_pos hρ_pos]⟩
              have hom_cont : ContinuousOn (chartOmega A θ (e₁ θ) (e₂ θ)) U_open := by
                unfold chartOmega ω_chart
                have hcw_cont : Continuous (chartW : Space 3 → EuclideanSpace ℝ (Fin 2)) :=
                  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
                    fin_cases i
                    · exact PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 1
                    · exact PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2)
                have h1 : ContinuousOn (fun x : Space 3 => Real.sqrt (1 - ‖chartW x‖ ^ 2 / (A * x 0) ^ 2) • θ) U_open :=
                  (Real.continuous_sqrt.comp_continuousOn (continuousOn_const.sub
                    (((continuous_norm.pow 2).comp hcw_cont).continuousOn.div
                      ((continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0)).pow 2).continuousOn
                      fun x hx => pow_ne_zero 2 (mul_pos hA_pos (by linarith [hx.1])).ne'))).smul continuousOn_const
                have h2 : ContinuousOn (fun x : Space 3 =>
                    (A * x 0)⁻¹ • (chartW x 0 • e₁ θ + chartW x 1 • e₂ θ)) U_open :=
                  ((continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0)).continuousOn.inv₀
                    fun x hx => (mul_pos hA_pos (by linarith [hx.1])).ne').smul
                    (((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 1).continuousOn.smul continuousOn_const).add
                      ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2).continuousOn.smul continuousOn_const))
                exact h1.add h2
              have hom_eq_u : chartOmega A θ (e₁ θ) (e₂ θ) ξ = u :=
                chartOmega_chartXi_cancel A hA_pos θ (e₁ θ) (e₂ θ) he1 he2 hθ1 h12 h1θ h2θ hfr ρ hρ_pos u hu hpos.le
              have hgt_ξ : 2 / A < ‖chartOmega A θ (e₁ θ) (e₂ θ) ξ - θ‖ := by rwa [hom_eq_u]
              have hopen_far : IsOpen (U_open ∩ {x : Space 3 | 2 / A < ‖chartOmega A θ (e₁ θ) (e₂ θ) x - θ‖}) := by
                have hc : ContinuousOn (fun x : Space 3 => ‖chartOmega A θ (e₁ θ) (e₂ θ) x - θ‖) U_open :=
                  (hom_cont.sub continuousOn_const).norm
                exact hc.isOpen_inter_preimage hU_open isOpen_Ioi
              have hEv0 : v θ =ᶠ[nhds ξ] fun _ => (0 : ℂ) := by
                filter_upwards [hopen_far.mem_nhds ⟨hξ_U, hgt_ξ⟩] with x hx
                dsimp [v]; unfold vChart
                split_ifs
                · rw [hlam_supp θ hθ _ hx.2.le]; simp
                · rfl
              rw [(hEv0.iteratedFDeriv ℝ k).eq_of_nhds]
              cases k with
              | zero => ext m; simp
              | succ k' => rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k')]; rfl
            · push Not at hcone
              let V_zero : Set (Space 3) := {x : Space 3 | (2 * x 0) ^ 2 < x 1 ^ 2 + x 2 ^ 2}
              have hV_open : IsOpen V_zero :=
                isOpen_lt ((continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0)).pow 2)
                  (((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 1).pow 2).add
                    ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2).pow 2))
              have hEv0 : v θ =ᶠ[nhds ξ] fun _ => (0 : ℂ) := by
                filter_upwards [hV_open.mem_nhds hcone] with x hx
                exact (hv_props θ hθ).2.2 x fun hgood => by
                  simp only [V_zero, Set.mem_ofPred_eq] at hx; linarith [hgood.2, hx]
              rw [(hEv0.iteratedFDeriv ℝ k).eq_of_nhds]
              cases k with
              | zero => ext m; simp
              | succ k' => rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k')]; rfl
          rw [hzero_d]; simp
      rw [hsum_filt]
      -- Bound each `θ ∈ Θ_near`
      have hterm_le : ∀ θ ∈ Θ_near, f_th θ ρ u ≤
          (2 * C₀) ^ 2 * C_v ^ 2 * (N + 1 : ℝ) ^ 2 * (1 + H / A ^ 2) ^ (4 * J') * G_sph ρ u := by
        intro θ hθn
        have hθ : θ ∈ Θ := (Finset.mem_filter.1 hθn).1
        have hcap : ‖u - θ‖ ≤ 2 / A := (Finset.mem_filter.1 hθn).2
        have hθ1 : ‖θ‖ = 1 := mem_sphere_zero_iff_norm.1 (hΘ.1 θ hθ)
        have he1 : ‖e₁ θ‖ = 1 := (hFr θ hθ).1
        have he2 : ‖e₂ θ‖ = 1 := (hFr θ hθ).2.1
        have h12 : inner ℝ (e₁ θ) (e₂ θ) = 0 := (hFr θ hθ).2.2.1
        have h1θ : inner ℝ (e₁ θ) θ = 0 := (hFr θ hθ).2.2.2.1
        have h2θ : inner ℝ (e₂ θ) θ = 0 := (hFr θ hθ).2.2.2.2.1
        have hfr := (hFr θ hθ).2.2.2.2.2
        have hcap3 : ‖u - θ‖ ≤ 3 / A := hcap.trans (div_le_div_of_nonneg_right (by norm_num) hA_pos.le)
        have hin_pos : 0 < inner ℝ u θ :=
          (chartXi_in_cone_of_cap A hA θ (e₁ θ) (e₂ θ) he1 he2 hθ1 h1θ h2θ h12 ρ hρ_pos u hu hcap3).1
        have hcancel : chartOmega A θ (e₁ θ) (e₂ θ) (chartXi A (e₁ θ) (e₂ θ) ρ u) = u :=
          chartOmega_chartXi_cancel A hA_pos θ (e₁ θ) (e₂ θ) he1 he2 hθ1 h12 h1θ h2θ hfr ρ hρ_pos u hu hin_pos.le
        have hd := hVderiv H A P P_star θ (e₁ θ) (e₂ θ) (lam θ) h hH hA hPdist he1 he2 hθ1 h12 h1θ h2θ
          (hlam_cd θ hθ) (hlam_supp θ hθ) (fun j hj u' hu' => hlam_deriv j hj θ hθ u' hu')
          hh_cd hh_supp k hk (chartXi A (e₁ θ) (e₂ θ) ρ u)
        rw [hcancel] at hd
        have hxi0 : chartXi A (e₁ θ) (e₂ θ) ρ u 0 = ρ := rfl
        rw [hxi0] at hd
        -- Square `hd` and apply Cauchy-Schwarz over `(a, b)`
        have hcs_ab : (∑ a ∈ Finset.range (k + 1), ∑ b ∈ Finset.range (k + 1 - a),
            A ^ (-(b : ℤ)) * ‖iteratedDeriv a (fun r => iteratedFDeriv ℝ b (h r) u) ρ‖) ^ 2 ≤
            (N + 1 : ℝ) ^ 2 * G_sph ρ u := by
          have h1 := sq_sum_le_card_mul_sum_sq (s := Finset.range (k + 1))
            (f := fun a => ∑ b ∈ Finset.range (k + 1 - a),
              A ^ (-(b : ℤ)) * ‖iteratedDeriv a (fun r => iteratedFDeriv ℝ b (h r) u) ρ‖)
          rw [Finset.card_range] at h1
          have h2 : ∑ a ∈ Finset.range (k + 1), (∑ b ∈ Finset.range (k + 1 - a),
              A ^ (-(b : ℤ)) * ‖iteratedDeriv a (fun r => iteratedFDeriv ℝ b (h r) u) ρ‖) ^ 2 ≤
              ∑ a ∈ Finset.range (k + 1), ((N + 1 : ℝ) * ∑ b ∈ Finset.range (k + 1 - a),
                A ^ (-(2 * b : ℤ)) * ‖iteratedDeriv a (fun r => iteratedFDeriv ℝ b (h r) u) ρ‖ ^ 2) := by
            refine Finset.sum_le_sum fun a _ => ?_
            have hb := sq_sum_le_card_mul_sum_sq (s := Finset.range (k + 1 - a))
              (f := fun b => A ^ (-(b : ℤ)) * ‖iteratedDeriv a (fun r => iteratedFDeriv ℝ b (h r) u) ρ‖)
            rw [Finset.card_range] at hb
            have hcle : ((k + 1 - a : ℕ) : ℝ) ≤ (N + 1 : ℝ) := by exact_mod_cast (by omega : k + 1 - a ≤ N + 1)
            refine hb.trans (mul_le_mul hcle (Finset.sum_le_sum fun b _ => ?_)
              (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
            rw [mul_pow, ← zpow_natCast (A ^ (-(b : ℤ))) 2, ← zpow_mul]
            exact le_of_eq (by congr 2; ring)
          rw [← Finset.mul_sum] at h2
          have hsub : (∑ a ∈ Finset.range (k + 1), ∑ b ∈ Finset.range (k + 1 - a),
              A ^ (-(2 * b : ℤ)) * ‖iteratedDeriv a (fun r => iteratedFDeriv ℝ b (h r) u) ρ‖ ^ 2) ≤ G_sph ρ u := by
            calc _ ≤ ∑ a ∈ Finset.range (k + 1), ∑ b ∈ Finset.range (N + 1 - a),
                  A ^ (-(2 * b : ℤ)) * ‖iteratedDeriv a (fun r => iteratedFDeriv ℝ b (h r) u) ρ‖ ^ 2 :=
                Finset.sum_le_sum fun a _ =>
                  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega : k + 1 - a ≤ N + 1 - a))
                    (fun b _ _ => mul_nonneg (zpow_nonneg hA_pos.le _) (sq_nonneg _))
              _ ≤ G_sph ρ u :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega : k + 1 ≤ N + 1))
                  (fun a _ _ => Finset.sum_nonneg fun b _ => mul_nonneg (zpow_nonneg hA_pos.le _) (sq_nonneg _))
          have hkN : ((k + 1 : ℕ) : ℝ) ≤ (N + 1 : ℝ) := by exact_mod_cast (by omega : k + 1 ≤ N + 1)
          have hGnn : 0 ≤ G_sph ρ u := Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
            mul_nonneg (zpow_nonneg hA_pos.le _) (sq_nonneg _)
          calc _ ≤ ((k + 1 : ℕ) : ℝ) * ((N + 1 : ℝ) * ∑ a ∈ Finset.range (k + 1), ∑ b ∈ Finset.range (k + 1 - a),
                A ^ (-(2 * b : ℤ)) * ‖iteratedDeriv a (fun r => iteratedFDeriv ℝ b (h r) u) ρ‖ ^ 2) :=
              h1.trans (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _))
            _ ≤ (N + 1 : ℝ) * ((N + 1 : ℝ) * G_sph ρ u) :=
              mul_le_mul hkN (mul_le_mul_of_nonneg_left hsub (by positivity))
                (mul_nonneg (by positivity) (Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
                  mul_nonneg (zpow_nonneg hA_pos.le _) (sq_nonneg _))) (by positivity)
            _ = (N + 1 : ℝ) ^ 2 * G_sph ρ u := by ring
        have hmin_le : min 1 (max 0 (2 * inner ℝ u θ)) ≤ 1 := min_le_left _ _
        have hmin_nn : 0 ≤ min 1 (max 0 (2 * inner ℝ u θ)) := le_min zero_le_one (le_max_left _ _)
        have hsq_le : Real.sqrt (1 - (inner ℝ u (e₁ θ) ^ 2 + inner ℝ u (e₂ θ) ^ 2)) ≤ 1 :=
          (Real.sqrt_le_sqrt (by linarith [sq_nonneg (inner ℝ u (e₁ θ)), sq_nonneg (inner ℝ u (e₂ θ))])).trans
            (le_of_eq Real.sqrt_one)
        have hρ_le : ρ ^ 2 ≤ (2 * C₀) ^ 2 := pow_le_pow_left₀ hρ_pos.le hρ.2 2
        have hpow_HA : ((1 + H / A ^ 2) ^ k) ^ 2 ≤ (1 + H / A ^ 2) ^ (4 * J') := by
          rw [← pow_mul]; exact pow_le_pow_right₀ (by linarith) (by omega)
        have hhd_sq : ‖iteratedFDeriv ℝ k (v θ) (chartXi A (e₁ θ) (e₂ θ) ρ u)‖ ^ 2 ≤
            C_v ^ 2 * (1 + H / A ^ 2) ^ (4 * J') * ((N + 1 : ℝ) ^ 2 * G_sph ρ u) := by
          have hrhs_nn : 0 ≤ C_v * (1 + H / A ^ 2) ^ k * ∑ a ∈ Finset.range (k + 1), ∑ b ∈ Finset.range (k + 1 - a),
              A ^ (-(b : ℤ)) * ‖iteratedDeriv a (fun r => iteratedFDeriv ℝ b (h r) u) ρ‖ :=
            mul_nonneg (mul_nonneg (by linarith) (pow_nonneg (by linarith) k))
              (Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => mul_nonneg (zpow_nonneg hA_pos.le _) (norm_nonneg _))
          have h1 : ‖iteratedFDeriv ℝ k (v θ) (chartXi A (e₁ θ) (e₂ θ) ρ u)‖ ^ 2 ≤
              (C_v * (1 + H / A ^ 2) ^ k * ∑ a ∈ Finset.range (k + 1), ∑ b ∈ Finset.range (k + 1 - a),
                A ^ (-(b : ℤ)) * ‖iteratedDeriv a (fun r => iteratedFDeriv ℝ b (h r) u) ρ‖) ^ 2 :=
            sq_le_sq' (by linarith [norm_nonneg (iteratedFDeriv ℝ k (v θ) (chartXi A (e₁ θ) (e₂ θ) ρ u)), hrhs_nn]) hd
          rw [mul_pow, mul_pow] at h1
          exact h1.trans (mul_le_mul (mul_le_mul_of_nonneg_left hpow_HA (sq_nonneg _)) hcs_ab (sq_nonneg _) (by positivity))
        dsimp [f_th]
        have hfac : min 1 (max 0 (2 * inner ℝ u θ)) * ρ ^ 2 *
            Real.sqrt (1 - (inner ℝ u (e₁ θ) ^ 2 + inner ℝ u (e₂ θ) ^ 2)) ≤ (2 * C₀) ^ 2 := by
          calc min 1 (max 0 (2 * inner ℝ u θ)) * ρ ^ 2 *
                Real.sqrt (1 - (inner ℝ u (e₁ θ) ^ 2 + inner ℝ u (e₂ θ) ^ 2))
              ≤ 1 * (2 * C₀) ^ 2 * 1 :=
                mul_le_mul (mul_le_mul hmin_le hρ_le (sq_nonneg ρ) zero_le_one) hsq_le (Real.sqrt_nonneg _) (by positivity)
            _ = (2 * C₀) ^ 2 := by ring
        calc min 1 (max 0 (2 * inner ℝ u θ)) * ρ ^ 2 *
              Real.sqrt (1 - (inner ℝ u (e₁ θ) ^ 2 + inner ℝ u (e₂ θ) ^ 2)) *
              ‖iteratedFDeriv ℝ k (v θ) (chartXi A (e₁ θ) (e₂ θ) ρ u)‖ ^ 2
            ≤ (2 * C₀) ^ 2 * (C_v ^ 2 * (1 + H / A ^ 2) ^ (4 * J') * ((N + 1 : ℝ) ^ 2 * G_sph ρ u)) :=
              mul_le_mul hfac hhd_sq (sq_nonneg _) (by positivity)
          _ = (2 * C₀) ^ 2 * C_v ^ 2 * (N + 1 : ℝ) ^ 2 * (1 + H / A ^ 2) ^ (4 * J') * G_sph ρ u := by ring
      have hGnn : 0 ≤ G_sph ρ u := Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
        mul_nonneg (zpow_nonneg hA_pos.le _) (sq_nonneg _)
      calc ∑ θ ∈ Θ_near, f_th θ ρ u
          ≤ ∑ _θ ∈ Θ_near, ((2 * C₀) ^ 2 * C_v ^ 2 * (N + 1 : ℝ) ^ 2 * (1 + H / A ^ 2) ^ (4 * J') * G_sph ρ u) :=
            Finset.sum_le_sum hterm_le
        _ = (Θ_near.card : ℝ) * ((2 * C₀) ^ 2 * C_v ^ 2 * (N + 1 : ℝ) ^ 2 * (1 + H / A ^ 2) ^ (4 * J') * G_sph ρ u) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ K_ov * ((2 * C₀) ^ 2 * C_v ^ 2 * (N + 1 : ℝ) ^ 2 * (1 + H / A ^ 2) ^ (4 * J') * G_sph ρ u) :=
            mul_le_mul_of_nonneg_right hcard_near (by positivity)
        _ = K_ov * (2 * C₀) ^ 2 * C_v ^ 2 * (N + 1 : ℝ) ^ 2 * (1 + H / A ^ 2) ^ (4 * J') * G_sph ρ u := by ring
    -- Integrate `hpt_sum` over `ω_sph ∈ 𝕊²` and `ρ ∈ ℝ`!
    have hh_supp4 : ∀ ρ : ℝ, ρ ∉ Icc (c₀ / 4) (2 * C₀ + 2) → ∀ u : Space 3, h ρ u = 0 := fun ρ hρ u =>
      hh_supp ρ (fun h1 => hρ ⟨by linarith [h1.1], by linarith [h1.2]⟩) u
    have hint_ab := fun a b => integrable_mixed_deriv_sq_on_sphere c₀ C₀ hc₀ hc₀C₀ h hh_cd hh_supp4 a b
    have hint_G_sph : ∀ ρ : ℝ, Integrable (fun ω_sph : Metric.sphere (0 : Space 3) 1 => G_sph ρ (ω_sph : Space 3))
        (volume : Measure (Space 3)).toSphere := fun ρ =>
      integrable_finset_sum' _ fun a _ => integrable_finset_sum' _ fun b _ => (hint_ab a b).1 ρ |>.const_mul _
    have hint_G_rho : Integrable (fun ρ : ℝ => ∫ ω_sph : Metric.sphere (0 : Space 3) 1, G_sph ρ (ω_sph : Space 3)
        ∂(volume : Measure (Space 3)).toSphere) volume := by
      have hrew : (fun ρ : ℝ => ∫ ω_sph : Metric.sphere (0 : Space 3) 1, G_sph ρ (ω_sph : Space 3)
          ∂(volume : Measure (Space 3)).toSphere) =
          fun ρ => ∑ a ∈ Finset.range (N + 1), ∑ b ∈ Finset.range (N + 1 - a),
            A ^ (-(2 * b : ℤ)) * ∫ ω_sph : Metric.sphere (0 : Space 3) 1,
              ‖iteratedDeriv a (fun r => iteratedFDeriv ℝ b (h r) (ω_sph : Space 3)) ρ‖ ^ 2
                ∂(volume : Measure (Space 3)).toSphere := by
        ext ρ; dsimp [G_sph]
        rw [integral_finset_sum' _ fun a _ => integrable_finset_sum' _ fun b _ => (hint_ab a b).1 ρ |>.const_mul _]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [integral_finset_sum' _ fun b _ => (hint_ab a b).1 ρ |>.const_mul _]
        refine Finset.sum_congr rfl fun b _ => integral_const_mul _ _
      rw [hrew]
      exact integrable_finset_sum' _ fun a _ => integrable_finset_sum' _ fun b _ => (hint_ab a b).2.const_mul _
    have hG_int_eq : (∫ ρ : ℝ, ∫ ω_sph : Metric.sphere (0 : Space 3) 1, G_sph ρ (ω_sph : Space 3)
        ∂(volume : Measure (Space 3)).toSphere) = S_norm_sq N A h := by
      have hrew : (fun ρ : ℝ => ∫ ω_sph : Metric.sphere (0 : Space 3) 1, G_sph ρ (ω_sph : Space 3)
          ∂(volume : Measure (Space 3)).toSphere) =
          fun ρ => ∑ a ∈ Finset.range (N + 1), ∑ b ∈ Finset.range (N + 1 - a),
            A ^ (-(2 * b : ℤ)) * ∫ ω_sph : Metric.sphere (0 : Space 3) 1,
              ‖iteratedDeriv a (fun r => iteratedFDeriv ℝ b (h r) (ω_sph : Space 3)) ρ‖ ^ 2
                ∂(volume : Measure (Space 3)).toSphere := by
        ext ρ; dsimp [G_sph]
        rw [integral_finset_sum' _ fun a _ => integrable_finset_sum' _ fun b _ => (hint_ab a b).1 ρ |>.const_mul _]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [integral_finset_sum' _ fun b _ => (hint_ab a b).1 ρ |>.const_mul _]
        refine Finset.sum_congr rfl fun b _ => integral_const_mul _ _
      rw [hrew, integral_finset_sum' _ fun a _ => integrable_finset_sum' _ fun b _ => (hint_ab a b).2.const_mul _]
      unfold S_norm_sq
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [integral_finset_sum' _ fun b _ => (hint_ab a b).2.const_mul _]
      refine Finset.sum_congr rfl fun b _ => integral_const_mul _ _
    rw [Finset.mul_sum]
    have hsum_eq : ∑ θ ∈ Θ, A ^ (-2 : ℤ) * ∫ ξ : Space 3, ‖iteratedFDeriv ℝ k (v θ) ξ‖ ^ 2 =
        ∫ ρ : ℝ, ∑ θ ∈ Θ, (if ρ ∈ Icc (c₀ / 2) (2 * C₀) then
          ∫ ω_sph : Metric.sphere (0 : Space 3) 1, f_th θ ρ (ω_sph : Space 3)
            ∂(volume : Measure (Space 3)).toSphere else 0) := by
      rw [integral_finset_sum' _ fun θ hθ => hint_th θ hθ]
      exact Finset.sum_congr rfl fun θ hθ => hslice_eq θ hθ
    rw [hsum_eq]
    let C_k : ℝ := K_ov * (2 * C₀) ^ 2 * C_v ^ 2 * (N + 1 : ℝ) ^ 2 * (1 + H / A ^ 2) ^ (4 * J')
    have hC_k_nn : 0 ≤ C_k := by dsimp [C_k, K_ov]; positivity
    calc ∫ ρ : ℝ, ∑ θ ∈ Θ, (if ρ ∈ Icc (c₀ / 2) (2 * C₀) then
            ∫ ω_sph : Metric.sphere (0 : Space 3) 1, f_th θ ρ (ω_sph : Space 3)
              ∂(volume : Measure (Space 3)).toSphere else 0)
        ≤ ∫ ρ : ℝ, C_k * ∫ ω_sph : Metric.sphere (0 : Space 3) 1, G_sph ρ (ω_sph : Space 3)
            ∂(volume : Measure (Space 3)).toSphere := by
          refine integral_mono (integrable_finset_sum' _ fun θ hθ => hint_th θ hθ) (hint_G_rho.const_mul C_k) fun ρ => ?_
          by_cases hρ : ρ ∈ Icc (c₀ / 2) (2 * C₀)
          · simp_rw [if_pos hρ]
            have hf_int_sph : ∀ θ ∈ Θ, Integrable (fun ω_sph : Metric.sphere (0 : Space 3) 1 =>
                f_th θ ρ (ω_sph : Space 3)) (volume : Measure (Space 3)).toSphere := by
              intro θ hθ
              have hxi_cont : Continuous (fun ω_dir : Space 3 => chartXi A (e₁ θ) (e₂ θ) ρ ω_dir) :=
                (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
                  fin_cases i
                  · exact continuous_const
                  · exact continuous_const.mul (continuous_inner.comp (continuous_id.prodMk continuous_const))
                  · exact continuous_const.mul (continuous_inner.comp (continuous_id.prodMk continuous_const)))
              have hf_cont : Continuous (fun ω_sph : Metric.sphere (0 : Space 3) 1 => f_th θ ρ (ω_sph : Space 3)) := by
                have h1 : Continuous (fun ω_dir : Space 3 => min (1 : ℝ) (max 0 (2 * inner ℝ ω_dir θ))) :=
                  continuous_const.min (continuous_const.max (continuous_const.mul (continuous_inner.comp (continuous_id.prodMk continuous_const))))
                have h2 : Continuous (fun ω_dir : Space 3 =>
                    Real.sqrt (1 - (inner ℝ ω_dir (e₁ θ) ^ 2 + inner ℝ ω_dir (e₂ θ) ^ 2))) :=
                  Real.continuous_sqrt.comp (continuous_const.sub
                    (((continuous_inner.comp (continuous_id.prodMk continuous_const)).pow 2).add
                      ((continuous_inner.comp (continuous_id.prodMk continuous_const)).pow 2)))
                have h3 : Continuous (fun ω_dir : Space 3 =>
                    ‖iteratedFDeriv ℝ k (v θ) (chartXi A (e₁ θ) (e₂ θ) ρ ω_dir)‖ ^ 2) :=
                  ((((hv_props θ hθ).1.continuous_iteratedFDeriv (by simp)).comp hxi_cont).norm).pow 2
                exact (((h1.mul continuous_const).mul h2).mul h3).comp continuous_subtypeVal
              exact hf_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
            rw [← integral_finset_sum' _ hf_int_sph, ← integral_const_mul]
            exact integral_mono (integrable_finset_sum' _ hf_int_sph) ((hint_G_sph ρ).const_mul C_k)
              fun ω_sph => hpt_sum ρ hρ ω_sph
          · simp_rw [if_neg hρ, Finset.sum_const_zero]
            exact mul_nonneg hC_k_nn (integral_nonneg fun ω_sph => Finset.sum_nonneg fun a _ =>
              Finset.sum_nonneg fun b _ => mul_nonneg (zpow_nonneg hA_pos.le _) (sq_nonneg _))
      _ = C_k * ∫ ρ : ℝ, ∫ ω_sph : Metric.sphere (0 : Space 3) 1, G_sph ρ (ω_sph : Space 3)
            ∂(volume : Measure (Space 3)).toSphere := integral_const_mul _ _
      _ = C_k * S_norm_sq N A h := by rw [hG_int_eq]
  -- Combine Step 1 and Step 2!
  refine hstep1.trans ?_
  calc C_sob * ∑ k ∈ Finset.range (N + 1), A ^ (-2 : ℤ) * ∑ θ ∈ Θ, ∫ ξ : Space 3, ‖iteratedFDeriv ℝ k (v θ) ξ‖ ^ 2
      ≤ C_sob * ∑ _k ∈ Finset.range (N + 1),
          (K_ov * (2 * C₀) ^ 2 * C_v ^ 2 * (N + 1 : ℝ) ^ 2 * (1 + H / A ^ 2) ^ (4 * J') * S_norm_sq N A h) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hstep2) hCsob_pos.le
    _ = C_sob * ((N + 1 : ℝ) * (K_ov * (2 * C₀) ^ 2 * C_v ^ 2 * (N + 1 : ℝ) ^ 2)) *
          (1 + H / A ^ 2) ^ (4 * J') * S_norm_sq N A h := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
    _ ≤ C_fwd * (1 + H / A ^ 2) ^ (4 * J') * S_norm_sq N A h := by
        have h1 : C_sob * ((N + 1 : ℝ) * (K_ov * (2 * C₀) ^ 2 * C_v ^ 2 * (N + 1 : ℝ) ^ 2)) ≤ C_fwd := by
          dsimp [C_fwd]; linarith
        have hnn : 0 ≤ (1 + H / A ^ 2) ^ (4 * J') * S_norm_sq N A h :=
          mul_nonneg (pow_nonneg (by linarith) _) (S_norm_sq_nonneg N A hA_pos.le h)
        calc C_sob * ((N + 1 : ℝ) * (K_ov * (2 * C₀) ^ 2 * C_v ^ 2 * (N + 1 : ℝ) ^ 2)) *
              (1 + H / A ^ 2) ^ (4 * J') * S_norm_sq N A h
            = (C_sob * ((N + 1 : ℝ) * (K_ov * (2 * C₀) ^ 2 * C_v ^ 2 * (N + 1 : ℝ) ^ 2))) *
              ((1 + H / A ^ 2) ^ (4 * J') * S_norm_sq N A h) := by ring
          _ ≤ C_fwd * ((1 + H / A ^ 2) ^ (4 * J') * S_norm_sq N A h) :=
              mul_le_mul_of_nonneg_right h1 hnn
          _ = C_fwd * (1 + H / A ^ 2) ^ (4 * J') * S_norm_sq N A h := by ring

/-! ### 5. Backward Chart Pullback `uChart` & Derivative / `S_norm_sq` Propagation -/

/-- Single-direction chart pullback `u_{P, θ}(ρ, ω_dir)` from `Space 3` back to `ℝ × Space 3`. -/
def uChart (c₀ C₀ : ℝ) (P P_star : Param 3) (A : ℝ) (θ e₁ e₂ : Space 3)
    (lam : Space 3 → ℝ) (w : Space 3 → ℂ) (ρ : ℝ) (ω_dir : Space 3) : ℂ :=
  if ρ ∈ Icc (c₀ / 4) (2 * C₀ + 2) ∧ ‖ω_dir - θ‖ ≤ 5 / (2 * A) then
    let ξ := chartXi A e₁ e₂ ρ ω_dir
    ((jNegHalfAux (ξ, A⁻¹) : ℝ) : ℂ) * ((lam ω_dir : ℝ) : ℂ) *
      ePhase (chartQPhase P P_star A θ ξ) * w ξ
  else 0

/-- Smoothness and support of `uChart`. -/
lemma uChart_contDiff_and_support
    (c₀ C₀ : ℝ) (hc₀ : 0 < c₀) (hc₀C₀ : c₀ < C₀)
    (P P_star : Param 3) (A : ℝ) (hA : 20 ≤ A)
    (θ e₁ e₂ : Space 3)
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (hθ : ‖θ‖ = 1)
    (h12 : inner ℝ e₁ e₂ = 0) (h1θ : inner ℝ e₁ θ = 0) (h2θ : inner ℝ e₂ θ = 0)
    (lam : Space 3 → ℝ) (hlam_cd : ContDiff ℝ (∞ : WithTop ℕ∞) lam)
    (hlam_supp : ∀ x : Space 3, 2 / A ≤ ‖x - θ‖ → lam x = 0)
    (w : Space 3 → ℂ) (hw_cd : ContDiff ℝ (∞ : WithTop ℕ∞) w)
    (hw_supp : ∀ ξ : Space 3, ξ 0 ∉ Icc (c₀ / 3) (2 * C₀ + 1) → w ξ = 0) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (fun p : ℝ × Space 3 => uChart c₀ C₀ P P_star A θ e₁ e₂ lam w p.1 p.2) ∧
    (∀ ρ : ℝ, ∀ ω_dir : Space 3,
      ¬(ρ ∈ Icc (c₀ / 3) (2 * C₀ + 1) ∧ ‖ω_dir - θ‖ ≤ 2 / A) →
        uChart c₀ C₀ P P_star A θ e₁ e₂ lam w ρ ω_dir = 0) := by
  have hA_pos : 0 < A := by linarith
  have hθ1 : inner ℝ θ e₁ = 0 := by rw [real_inner_comm]; exact h1θ
  have hθ2 : inner ℝ θ e₂ = 0 := by rw [real_inner_comm]; exact h2θ
  have h21 : inner ℝ e₂ e₁ = 0 := by rw [real_inner_comm]; exact h12
  have hvan : ∀ ρ : ℝ, ∀ ω_dir : Space 3,
      ¬(ρ ∈ Icc (c₀ / 3) (2 * C₀ + 1) ∧ ‖ω_dir - θ‖ ≤ 2 / A) →
        uChart c₀ C₀ P P_star A θ e₁ e₂ lam w ρ ω_dir = 0 := by
    intro ρ ω_dir hnot
    unfold uChart
    split_ifs
    · by_cases hρ : ρ ∈ Icc (c₀ / 3) (2 * C₀ + 1)
      · have hgt : 2 / A ≤ ‖ω_dir - θ‖ := by
          by_contra hlt; push Not at hlt; exact hnot ⟨hρ, hlt.le⟩
        rw [hlam_supp ω_dir hgt]; simp
      · have h0 : w (chartXi A e₁ e₂ ρ ω_dir) = 0 := hw_supp _ hρ
        dsimp only; rw [h0]; simp
    · rfl
  let U_u : Set (ℝ × Space 3) :=
    {p : ℝ × Space 3 | c₀ / 4 < p.1 ∧ p.1 < 2 * C₀ + 2 ∧ ‖p.2 - θ‖ < 5 / (2 * A)}
  have hUu_open : IsOpen U_u :=
    (isOpen_lt continuous_const continuous_fst).inter
      ((isOpen_lt continuous_fst continuous_const).inter
        (isOpen_lt (continuous_snd.sub continuous_const).norm continuous_const))
  let V_u : Set (ℝ × Space 3) :=
    {p : ℝ × Space 3 | p.1 < c₀ / 3 ∨ 2 * C₀ + 1 < p.1 ∨ 2 / A < ‖p.2 - θ‖}
  have hVu_open : IsOpen V_u :=
    (isOpen_lt continuous_fst continuous_const).union
      ((isOpen_lt continuous_const continuous_fst).union
        (isOpen_lt continuous_const (continuous_snd.sub continuous_const).norm))
  have hxi_cd : ContDiff ℝ (∞ : WithTop ℕ∞) (fun p : ℝ × Space 3 => chartXi A e₁ e₂ p.1 p.2) := by
    let e0 : Space 3 := EuclideanSpace.single (0 : Fin 3) 1
    let e1s : Space 3 := EuclideanSpace.single (1 : Fin 3) 1
    let e2s : Space 3 := EuclideanSpace.single (2 : Fin 3) 1
    have hrew : (fun p : ℝ × Space 3 => chartXi A e₁ e₂ p.1 p.2) =
        fun p => p.1 • e0 + (A * p.1 * inner ℝ p.2 e₁) • e1s + (A * p.1 * inner ℝ p.2 e₂) • e2s := by
      ext p i; fin_cases i <;>
        simp [chartXi, toL3, e0, e1s, e2s, EuclideanSpace.single, PiLp.ofLp_single]
    rw [hrew]
    have h1 : ContDiff ℝ (∞ : WithTop ℕ∞) (fun p : ℝ × Space 3 => inner ℝ p.2 e₁) := by
      have h : (fun p : ℝ × Space 3 => inner ℝ p.2 e₁) = (innerSL ℝ e₁) ∘ Prod.snd := by
        ext p; simp [real_inner_comm]
      rw [h]; exact (innerSL ℝ e₁).contDiff.comp contDiff_snd
    have h2 : ContDiff ℝ (∞ : WithTop ℕ∞) (fun p : ℝ × Space 3 => inner ℝ p.2 e₂) := by
      have h : (fun p : ℝ × Space 3 => inner ℝ p.2 e₂) = (innerSL ℝ e₂) ∘ Prod.snd := by
        ext p; simp [real_inner_comm]
      rw [h]; exact (innerSL ℝ e₂).contDiff.comp contDiff_snd
    exact ((contDiff_fst.smul contDiff_const).add
      (((contDiff_const.mul contDiff_fst).mul h1).smul contDiff_const)).add
      (((contDiff_const.mul contDiff_fst).mul h2).smul contDiff_const)
  have hrad_pos : ∀ p ∈ U_u,
      0 < 1 - (A⁻¹) ^ 2 * ((chartXi A e₁ e₂ p.1 p.2) 1 ^ 2 + (chartXi A e₁ e₂ p.1 p.2) 2 ^ 2) /
        (chartXi A e₁ e₂ p.1 p.2) 0 ^ 2 := by
    intro p hp
    have hρ : 0 < p.1 := by linarith [hp.1]
    have hbessel : inner ℝ p.2 e₁ ^ 2 + inner ℝ p.2 e₂ ^ 2 ≤ ‖p.2 - θ‖ ^ 2 := by
      have he1_eq : inner ℝ p.2 e₁ = inner ℝ (p.2 - θ) e₁ := by rw [inner_sub_left, hθ1, sub_zero]
      have he2_eq : inner ℝ p.2 e₂ = inner ℝ (p.2 - θ) e₂ := by rw [inner_sub_left, hθ2, sub_zero]
      rw [he1_eq, he2_eq]
      set u := p.2 - θ
      have h0 : 0 ≤ ‖u - inner ℝ u e₁ • e₁ - inner ℝ u e₂ • e₂‖ ^ 2 := sq_nonneg _
      rw [← real_inner_self_eq_norm_sq] at h0
      simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs, he₁, he₂, mul_one, sq_abs,
        h12, h21, real_inner_comm u e₁, real_inner_comm u e₂] at h0
      nlinarith
    have hrew : (A⁻¹) ^ 2 * ((chartXi A e₁ e₂ p.1 p.2) 1 ^ 2 + (chartXi A e₁ e₂ p.1 p.2) 2 ^ 2) /
        (chartXi A e₁ e₂ p.1 p.2) 0 ^ 2 = inner ℝ p.2 e₁ ^ 2 + inner ℝ p.2 e₂ ^ 2 := by
      change (A⁻¹) ^ 2 * ((A * p.1 * inner ℝ p.2 e₁) ^ 2 + (A * p.1 * inner ℝ p.2 e₂) ^ 2) / p.1 ^ 2 = _
      field_simp [hA_pos.ne', hρ.ne']
    rw [hrew]
    have hlt : ‖p.2 - θ‖ ^ 2 < (5 / (2 * A)) ^ 2 := pow_lt_pow_left₀ hp.2.2 (norm_nonneg _) two_ne_zero
    have h5A : (5 / (2 * A)) ^ 2 < 1 := by
      rw [div_pow, div_lt_one (by positivity)]; nlinarith
    linarith
  have hcd_expr : ContDiffOn ℝ (∞ : WithTop ℕ∞)
      (fun p : ℝ × Space 3 =>
        let ξ := chartXi A e₁ e₂ p.1 p.2
        ((jNegHalfAux (ξ, A⁻¹) : ℝ) : ℂ) * ((lam p.2 : ℝ) : ℂ) *
          ePhase (chartQPhase P P_star A θ ξ) * w ξ) U_u := by
    have hξ0 : ContDiff ℝ (∞ : WithTop ℕ∞) (fun p : ℝ × Space 3 => (chartXi A e₁ e₂ p.1 p.2) 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.comp hxi_cd
    have hξ1 : ContDiff ℝ (∞ : WithTop ℕ∞) (fun p : ℝ × Space 3 => (chartXi A e₁ e₂ p.1 p.2) 1) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.comp hxi_cd
    have hξ2 : ContDiff ℝ (∞ : WithTop ℕ∞) (fun p : ℝ × Space 3 => (chartXi A e₁ e₂ p.1 p.2) 2) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.comp hxi_cd
    have hrad : ContDiffOn ℝ (∞ : WithTop ℕ∞)
        (fun p : ℝ × Space 3 => 1 - (A⁻¹) ^ 2 * ((chartXi A e₁ e₂ p.1 p.2) 1 ^ 2 + (chartXi A e₁ e₂ p.1 p.2) 2 ^ 2) /
          (chartXi A e₁ e₂ p.1 p.2) 0 ^ 2) U_u :=
      contDiffOn_const.sub ((contDiff_const.mul ((hξ1.pow 2).add (hξ2.pow 2))).contDiffOn.div
        (hξ0.pow 2).contDiffOn fun p hp => pow_ne_zero 2 (by change p.1 ≠ 0; linarith [hp.1]))
    have hjNH : ContDiffOn ℝ (∞ : WithTop ℕ∞)
        (fun p : ℝ × Space 3 => jNegHalfAux (chartXi A e₁ e₂ p.1 p.2, A⁻¹)) U_u :=
      hξ0.contDiffOn.mul (hrad.rpow_const_of_ne fun p hp => (hrad_pos p hp).ne')
    have hq : ContDiffOn ℝ (∞ : WithTop ℕ∞)
        (fun p : ℝ × Space 3 => chartQPhase P P_star A θ (chartXi A e₁ e₂ p.1 p.2)) U_u := by
      have heq : Set.EqOn (fun p : ℝ × Space 3 => chartQPhase P P_star A θ (chartXi A e₁ e₂ p.1 p.2))
          (fun p : ℝ × Space 3 => inner ℝ (P.1 - P_star.1) θ * (chartXi A e₁ e₂ p.1 p.2) 0 *
            (Real.sqrt (1 - (A⁻¹) ^ 2 * ((chartXi A e₁ e₂ p.1 p.2) 1 ^ 2 + (chartXi A e₁ e₂ p.1 p.2) 2 ^ 2) /
              (chartXi A e₁ e₂ p.1 p.2) 0 ^ 2) - 1)) U_u := by
        intro p hp
        have hρ : 0 < (chartXi A e₁ e₂ p.1 p.2) 0 := by change 0 < p.1; linarith [hp.1]
        have hrew : (A⁻¹) ^ 2 * ((chartXi A e₁ e₂ p.1 p.2) 1 ^ 2 + (chartXi A e₁ e₂ p.1 p.2) 2 ^ 2) /
            (chartXi A e₁ e₂ p.1 p.2) 0 ^ 2 =
            ((chartXi A e₁ e₂ p.1 p.2) 1 ^ 2 + (chartXi A e₁ e₂ p.1 p.2) 2 ^ 2) /
              (A * (chartXi A e₁ e₂ p.1 p.2) 0) ^ 2 := by
          field_simp [hA_pos.ne', hρ.ne']
        dsimp only; unfold chartQPhase; rw [hrew]
      exact (((contDiffOn_const (s := U_u) (c := inner ℝ (P.1 - P_star.1) θ)).mul (hξ0.contDiffOn (s := U_u))).mul
        ((hrad.sqrt fun p hp => (hrad_pos p hp).ne').sub (contDiffOn_const (s := U_u) (c := (1 : ℝ))))).congr heq
    have he_cd : ContDiff ℝ (∞ : WithTop ℕ∞) ePhase := by
      unfold ePhase; exact Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff)
    have h1 := Complex.ofRealCLM.contDiff.comp_contDiffOn hjNH
    have h2 := Complex.ofRealCLM.contDiff.comp_contDiffOn ((hlam_cd.comp contDiff_snd).contDiffOn (s := U_u))
    have h3 := he_cd.comp_contDiffOn hq
    have h4 := (hw_cd.comp hxi_cd).contDiffOn (s := U_u)
    exact ((h1.mul h2).mul h3).mul h4
  refine ⟨?_, hvan⟩
  rw [contDiff_iff_contDiffAt]
  intro p
  by_cases hU : p ∈ U_u
  · have hEv : (fun q : ℝ × Space 3 => uChart c₀ C₀ P P_star A θ e₁ e₂ lam w q.1 q.2) =ᶠ[nhds p]
        fun q => ((jNegHalfAux (chartXi A e₁ e₂ q.1 q.2, A⁻¹) : ℝ) : ℂ) * ((lam q.2 : ℝ) : ℂ) *
          ePhase (chartQPhase P P_star A θ (chartXi A e₁ e₂ q.1 q.2)) * w (chartXi A e₁ e₂ q.1 q.2) := by
      filter_upwards [hUu_open.mem_nhds hU] with q hq
      unfold uChart; rw [if_pos ⟨⟨hq.1.le, hq.2.1.le⟩, hq.2.2.le⟩]
    exact (hcd_expr.contDiffAt (hUu_open.mem_nhds hU)).congr_of_eventuallyEq hEv
  · have hV : p ∈ V_u := by
      by_contra hnotV
      simp only [V_u, Set.mem_ofPred_eq, not_or, not_lt] at hnotV
      apply hU
      refine ⟨by linarith [hnotV.1], by linarith [hnotV.2.1], ?_⟩
      have h25 : 2 / A < 5 / (2 * A) := by
        rw [div_lt_div_iff₀ hA_pos (by positivity)]; linarith
      linarith [hnotV.2.2]
    have hEv : (fun q : ℝ × Space 3 => uChart c₀ C₀ P P_star A θ e₁ e₂ lam w q.1 q.2) =ᶠ[nhds p] fun _ => (0 : ℂ) := by
      filter_upwards [hVu_open.mem_nhds hV] with q hq
      refine hvan q.1 q.2 fun hgood => ?_
      rcases hq with h1 | h2 | h3
      · linarith [hgood.1.1]
      · linarith [hgood.1.2]
      · linarith [hgood.2]
    exact contDiffAt_const.congr_of_eventuallyEq hEv

/-- Exact cancellation: `uChart ... (c • vChart ... h) ρ ω_dir = c * (lam ω_dir)² * h ρ ω_dir`. -/
lemma uChart_vChart_cancel
    (c₀ C₀ : ℝ) (hc₀ : 0 < c₀) (hc₀C₀ : c₀ < C₀)
    (P P_star : Param 3) (A : ℝ) (hA : 20 ≤ A)
    (θ e₁ e₂ : Space 3)
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (hθ : ‖θ‖ = 1)
    (h12 : inner ℝ e₁ e₂ = 0) (h1θ : inner ℝ e₁ θ = 0) (h2θ : inner ℝ e₂ θ = 0)
    (hframe : ∀ v : Space 3, v = (inner ℝ v e₁) • e₁ + (inner ℝ v e₂) • e₂ + (inner ℝ v θ) • θ)
    (lam : Space 3 → ℝ) (hlam_supp : ∀ x : Space 3, 2 / A ≤ ‖x - θ‖ → lam x = 0)
    (h : ℝ → Space 3 → ℂ) (hh_supp : ∀ ρ : ℝ, ρ ∉ Icc (c₀ / 2) (2 * C₀) → ∀ u : Space 3, h ρ u = 0)
    (c : ℂ) (ρ : ℝ) (ω_dir : Space 3) (hω : ω_dir ∈ unitSphere 3) :
    uChart c₀ C₀ P P_star A θ e₁ e₂ lam (fun ξ => c * vChart c₀ C₀ P P_star A θ e₁ e₂ lam h ξ) ρ ω_dir =
      c * ((lam ω_dir ^ 2 : ℝ) : ℂ) * h ρ ω_dir := by
  have hA_pos : 0 < A := by linarith
  by_cases hρ : ρ ∈ Icc (c₀ / 2) (2 * C₀)
  · by_cases hcap : ‖ω_dir - θ‖ < 2 / A
    · have hρ_pos : 0 < ρ := by linarith [hρ.1]
      have hρ4 : ρ ∈ Icc (c₀ / 4) (2 * C₀ + 2) := ⟨by linarith [hρ.1], by linarith [hρ.2]⟩
      have hcap52 : ‖ω_dir - θ‖ ≤ 5 / (2 * A) :=
        hcap.le.trans (by rw [div_le_div_iff₀ hA_pos (by positivity)]; linarith)
      have hcap3 : ‖ω_dir - θ‖ ≤ 3 / A := hcap.le.trans (div_le_div_of_nonneg_right (by norm_num) hA_pos.le)
      obtain ⟨hin_pos, hcone⟩ := chartXi_in_cone_of_cap A hA θ e₁ e₂ he₁ he₂ hθ h1θ h2θ h12 ρ hρ_pos ω_dir hω hcap3
      set ξ := chartXi A e₁ e₂ ρ ω_dir
      have hξ0 : ξ 0 = ρ := rfl
      have hdom1 : (ξ 1 ^ 2 + ξ 2 ^ 2) / (A * ξ 0) ^ 2 < 1 := by
        rw [hξ0, div_lt_one (sq_pos_of_pos (mul_pos hA_pos hρ_pos))]
        have hA2 : (400 : ℝ) ≤ A ^ 2 := by nlinarith
        have : (3 * ρ) ^ 2 < (A * ρ) ^ 2 := by rw [mul_pow, mul_pow]; nlinarith [sq_pos_of_pos hρ_pos]
        linarith
      have hcancel := chartOmega_chartXi_cancel A hA_pos θ e₁ e₂ he₁ he₂ hθ h12 h1θ h2θ hframe ρ hρ_pos ω_dir hω hin_pos.le
      have hj := jHalf_mul_jNegHalf A hA_pos ξ (by rwa [hξ0]) hdom1
      have hep : ePhase (chartQPhase P P_star A θ ξ) * ePhase (-chartQPhase P P_star A θ ξ) = 1 := by
        rw [mul_comm]; exact ePhase_neg_mul _
      unfold uChart vChart
      rw [if_pos ⟨hρ4, hcap52⟩]
      change ((jNegHalfAux (ξ, A⁻¹) : ℝ) : ℂ) * ((lam ω_dir : ℝ) : ℂ) * ePhase (chartQPhase P P_star A θ ξ) *
        (c * if ξ 0 ∈ Icc (c₀ / 4) (2 * C₀ + 2) ∧ ξ 1 ^ 2 + ξ 2 ^ 2 ≤ (3 * ξ 0) ^ 2 then
          ((jHalfAux (ξ, A⁻¹) : ℝ) : ℂ) * ((lam (chartOmega A θ e₁ e₂ ξ) : ℝ) : ℂ) *
            ePhase (-chartQPhase P P_star A θ ξ) * h (ξ 0) (chartOmega A θ e₁ e₂ ξ) else 0) = _
      rw [if_pos ⟨by rwa [hξ0], by rwa [hξ0]⟩, hcancel, hξ0]
      have hjC : ((jHalfAux (ξ, A⁻¹) : ℝ) : ℂ) * ((jNegHalfAux (ξ, A⁻¹) : ℝ) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, hj, Complex.ofReal_one]
      calc ((jNegHalfAux (ξ, A⁻¹) : ℝ) : ℂ) * ((lam ω_dir : ℝ) : ℂ) * ePhase (chartQPhase P P_star A θ ξ) *
            (c * (((jHalfAux (ξ, A⁻¹) : ℝ) : ℂ) * ((lam ω_dir : ℝ) : ℂ) *
              ePhase (-chartQPhase P P_star A θ ξ) * h ρ ω_dir))
          = c * (((jHalfAux (ξ, A⁻¹) : ℝ) : ℂ) * ((jNegHalfAux (ξ, A⁻¹) : ℝ) : ℂ)) *
            (ePhase (chartQPhase P P_star A θ ξ) * ePhase (-chartQPhase P P_star A θ ξ)) *
            (((lam ω_dir : ℝ) : ℂ) * ((lam ω_dir : ℝ) : ℂ)) * h ρ ω_dir := by ring
        _ = c * 1 * 1 * ((lam ω_dir ^ 2 : ℝ) : ℂ) * h ρ ω_dir := by
            rw [hjC, hep, ← Complex.ofReal_mul, sq]
        _ = c * ((lam ω_dir ^ 2 : ℝ) : ℂ) * h ρ ω_dir := by ring
    · push Not at hcap
      have hlam0 : lam ω_dir = 0 := hlam_supp ω_dir hcap
      unfold uChart; split_ifs <;> simp [hlam0]
  · have hh0 : h ρ ω_dir = 0 := hh_supp ρ hρ ω_dir
    rw [hh0, mul_zero]
    unfold uChart
    split_ifs
    · have hv0 : vChart c₀ C₀ P P_star A θ e₁ e₂ lam h (chartXi A e₁ e₂ ρ ω_dir) = 0 := by
        unfold vChart
        split_ifs
        · have hξ0 : (chartXi A e₁ e₂ ρ ω_dir) 0 = ρ := rfl
          rw [hξ0, hh_supp ρ hρ]; simp
        · rfl
      dsimp only; rw [hv0]; simp
    · rfl

set_option maxHeartbeats 800000 in
/-- **Unified Backward Derivative Bound (`uChart_deriv_le`)**:
For every `a + b ≤ N`, `(ρ, ω_dir) ∈ ℝ × 𝕊²`:
`A^{-b} ‖∂_ρ^a D_ω^b (uChart ... w) (ρ, ω_dir)‖ ≤ C_u * (1 + H/A²)^{a+b} * ∑_{k ≤ a+b} ‖D^k w (chartXi A e₁ e₂ ρ ω_dir)‖`. -/
lemma uChart_deriv_le (c₀ C₀ : ℝ) (hc₀ : 0 < c₀) (hc₀C₀ : c₀ < C₀) (N : ℕ)
    (C_lam : ℕ → ℝ) (hClam_pos : ∀ j, 0 < C_lam j) :
    ∃ C_u : ℝ, 1 ≤ C_u ∧
      ∀ (H A : ℝ) (P P_star : Param 3) (θ e₁ e₂ : Space 3)
        (lam : Space 3 → ℝ) (w : Space 3 → ℂ),
        0 ≤ H → 20 ≤ A → euclidParamNorm (P - P_star) < 4 * H →
        ‖e₁‖ = 1 → ‖e₂‖ = 1 → ‖θ‖ = 1 →
        inner ℝ e₁ e₂ = 0 → inner ℝ e₁ θ = 0 → inner ℝ e₂ θ = 0 →
        ContDiff ℝ (∞ : WithTop ℕ∞) lam →
        (∀ x : Space 3, 2 / A ≤ ‖x - θ‖ → lam x = 0) →
        (∀ j ≤ N, ∀ u ∈ unitSphere 3, ‖iteratedFDeriv ℝ j lam u‖ ≤ C_lam j * A ^ j) →
        ContDiff ℝ (∞ : WithTop ℕ∞) w →
        (∀ ξ : Space 3, ξ 0 ∉ Icc (c₀ / 3) (2 * C₀ + 1) → w ξ = 0) →
        ∀ a b : ℕ, a + b ≤ N → ∀ ρ : ℝ, ∀ ω_dir ∈ unitSphere 3,
          A ^ (-(b : ℤ)) *
            ‖iteratedDeriv a (fun r => iteratedFDeriv ℝ b (uChart c₀ C₀ P P_star A θ e₁ e₂ lam w r) ω_dir) ρ‖ ≤
            C_u * (1 + H / A ^ 2) ^ (a + b) *
              ∑ k ∈ Finset.range (a + b + 1), ‖iteratedFDeriv ℝ k w (chartXi A e₁ e₂ ρ ω_dir)‖ := by
  obtain ⟨C_g, hCg1, hGeom⟩ := exists_chart_geom_bounds c₀ C₀ hc₀ hc₀C₀ N
  obtain ⟨C_eq, hCeq1, hEqPhase⟩ := iteratedFDeriv_ePhase_chartQ_le c₀ C₀ hc₀ hc₀C₀ N
  let C_lam_max : ℝ := max 1 ((Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.2 (Nat.succ_pos _)⟩ C_lam)
  have hClm1 : 1 ≤ C_lam_max := le_max_left _ _
  have hClm_ge : ∀ j ≤ N, C_lam j ≤ C_lam_max := fun j hj =>
    (Finset.le_sup' C_lam (Finset.mem_range.2 (Nat.lt_succ_of_le hj))).trans (le_max_right _ _)
  let D_b : ℝ := 1 + 4 * (2 * C₀ + 3)
  have hDb1 : 1 ≤ D_b := by dsimp [D_b]; linarith
  let C_g1 : ℝ := (N.factorial : ℝ) * C_g * D_b ^ N
  let C_g3 : ℝ := (N.factorial : ℝ) * C_eq * D_b ^ N
  let C_g4 : ℝ := (N.factorial : ℝ) * D_b ^ N
  let C_12 : ℝ := (2 : ℝ) ^ N * C_g1 * C_lam_max
  let C_123 : ℝ := (2 : ℝ) ^ N * C_12 * C_g3
  let C_u : ℝ := (2 : ℝ) ^ N * C_123 * C_g4 + 1
  have hCu1 : 1 ≤ C_u := by
    dsimp [C_u, C_123, C_12, C_g1, C_g3, C_g4]
    have hnn : 0 ≤ (2 : ℝ) ^ N * ((2 : ℝ) ^ N * ((2 : ℝ) ^ N * ((N.factorial : ℝ) * C_g * D_b ^ N) * C_lam_max) *
        ((N.factorial : ℝ) * C_eq * D_b ^ N)) * ((N.factorial : ℝ) * D_b ^ N) := by positivity
    linarith
  refine ⟨C_u, hCu1, ?_⟩
  intro H A P P_star θ e₁ e₂ lam w hH hA hPdist he₁ he₂ hθ h12 h1θ h2θ
    hlam_cd hlam_supp hlam_deriv hw_cd hw_supp a b hab ρ ω_dir hω
  have hA_pos : 0 < A := by linarith
  have hHA_nn : 0 ≤ H / A ^ 2 := by positivity
  have hθ1 : inner ℝ θ e₁ = 0 := by rw [real_inner_comm]; exact h1θ
  have hθ2 : inner ℝ θ e₂ = 0 := by rw [real_inner_comm]; exact h2θ
  obtain ⟨hu_cd, hu_van⟩ := uChart_contDiff_and_support c₀ C₀ hc₀ hc₀C₀ P P_star A hA θ e₁ e₂
    he₁ he₂ hθ h12 h1θ h2θ lam hlam_cd hlam_supp w hw_cd hw_supp
  by_cases hgood : ρ ∈ Icc (c₀ / 3) (2 * C₀ + 1) ∧ ‖ω_dir - θ‖ ≤ 2 / A
  · set z₀ : Space 3 := A • (ω_dir - θ)
    have hz₀_eq : θ + A⁻¹ • z₀ = ω_dir := by
      dsimp [z₀]; rw [smul_smul, inv_mul_cancel₀ hA_pos.ne', one_smul]; abel
    have hz₀_norm : ‖z₀‖ ≤ 2 := by
      dsimp [z₀]; rw [norm_smul, Real.norm_of_nonneg hA_pos.le]
      calc A * ‖ω_dir - θ‖ ≤ A * (2 / A) := mul_le_mul_of_nonneg_left hgood.2 hA_pos.le
        _ = 2 := mul_div_cancel₀ 2 hA_pos.ne'
    -- Backward rescaling inequality
    have hback := (rescale_mixed_deriv_bounds (uChart c₀ C₀ P P_star A θ e₁ e₂ lam w) hu_cd A hA_pos θ ρ z₀).2 a b
    rw [hz₀_eq] at hback
    refine hback.trans ?_
    set n : ℕ := a + b
    let U_sc : Set (ℝ × Space 3) := {p : ℝ × Space 3 | c₀ / 4 < p.1 ∧ p.1 < 2 * C₀ + 2 ∧ ‖p.2‖ < 5 / 2}
    have hUsc_open : IsOpen U_sc :=
      (isOpen_lt continuous_const continuous_fst).inter
        ((isOpen_lt continuous_fst continuous_const).inter
          (isOpen_lt continuous_snd.norm continuous_const))
    have hp₀_U : (ρ, z₀) ∈ U_sc := ⟨by linarith [hgood.1.1], by linarith [hgood.1.2], by linarith⟩
    -- Fixed `A`-free quadratic map `Φ_back (r, z) = toL3 ![r, r * ⟨z, e₁⟩, r * ⟨z, e₂⟩]`
    let Φ_back : ℝ × Space 3 → Space 3 := fun p => toL3 ![p.1, p.1 * inner ℝ p.2 e₁, p.1 * inner ℝ p.2 e₂]
    have hΦ_eq : ∀ p : ℝ × Space 3, chartXi A e₁ e₂ p.1 (θ + A⁻¹ • p.2) = Φ_back p := by
      intro p
      ext i; fin_cases i
      · rfl
      · change A * p.1 * inner ℝ (θ + A⁻¹ • p.2) e₁ = p.1 * inner ℝ p.2 e₁
        rw [inner_add_left, hθ1, zero_add, real_inner_smul_left]; field_simp [hA_pos.ne']
      · change A * p.1 * inner ℝ (θ + A⁻¹ • p.2) e₂ = p.1 * inner ℝ p.2 e₂
        rw [inner_add_left, hθ2, zero_add, real_inner_smul_left]; field_simp [hA_pos.ne']
    have hΦ_pt : Φ_back (ρ, z₀) = chartXi A e₁ e₂ ρ ω_dir := by rw [← hΦ_eq, hz₀_eq]
    have hΦ_cd : ContDiff ℝ (∞ : WithTop ℕ∞) Φ_back := by
      let e0 : Space 3 := EuclideanSpace.single (0 : Fin 3) 1
      let e1s : Space 3 := EuclideanSpace.single (1 : Fin 3) 1
      let e2s : Space 3 := EuclideanSpace.single (2 : Fin 3) 1
      have hrew : Φ_back = fun p => p.1 • e0 + (p.1 * inner ℝ p.2 e₁) • e1s + (p.1 * inner ℝ p.2 e₂) • e2s := by
        ext p i; fin_cases i <;>
          simp [Φ_back, toL3, e0, e1s, e2s, EuclideanSpace.single, PiLp.ofLp_single]
      rw [hrew]
      have h1 : ContDiff ℝ (∞ : WithTop ℕ∞) (fun p : ℝ × Space 3 => inner ℝ p.2 e₁) := by
        have h : (fun p : ℝ × Space 3 => inner ℝ p.2 e₁) = (innerSL ℝ e₁) ∘ Prod.snd := by
          ext p; simp [real_inner_comm]
        rw [h]; exact (innerSL ℝ e₁).contDiff.comp contDiff_snd
      have h2 : ContDiff ℝ (∞ : WithTop ℕ∞) (fun p : ℝ × Space 3 => inner ℝ p.2 e₂) := by
        have h : (fun p : ℝ × Space 3 => inner ℝ p.2 e₂) = (innerSL ℝ e₂) ∘ Prod.snd := by
          ext p; simp [real_inner_comm]
        rw [h]; exact (innerSL ℝ e₂).contDiff.comp contDiff_snd
      exact ((contDiff_fst.smul contDiff_const).add ((contDiff_fst.mul h1).smul contDiff_const)).add
        ((contDiff_fst.mul h2).smul contDiff_const)
    -- Uniform bound `‖iteratedFDeriv ℝ r Φ_back (ρ, z₀)‖ ≤ D_b` for all `r ≥ 1`
    have hΦ_bd : ∀ r : ℕ, 1 ≤ r → ‖iteratedFDeriv ℝ r Φ_back (ρ, z₀)‖ ≤ D_b := by
      intro r hr1
      let e0 : Space 3 := EuclideanSpace.single (0 : Fin 3) 1
      let e1s : Space 3 := EuclideanSpace.single (1 : Fin 3) 1
      let e2s : Space 3 := EuclideanSpace.single (2 : Fin 3) 1
      have hrew : Φ_back = (fun p => p.1 • e0) + (fun p => (p.1 * inner ℝ p.2 e₁) • e1s) +
          (fun p => (p.1 * inner ℝ p.2 e₂) • e2s) := by
        ext p i; fin_cases i <;>
          simp [Φ_back, toL3, e0, e1s, e2s, EuclideanSpace.single, PiLp.ofLp_single]
      have hsmul_bd : ∀ (f : ℝ × Space 3 → ℝ) (v : Space 3), ContDiff ℝ (∞ : WithTop ℕ∞) f → ‖v‖ = 1 →
          ‖iteratedFDeriv ℝ r (fun p => f p • v) (ρ, z₀)‖ ≤ ‖iteratedFDeriv ℝ r f (ρ, z₀)‖ := by
        intro f v hf hv
        let L : ℝ →L[ℝ] Space 3 := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) v
        have h1 : (fun p => f p • v) = L ∘ f := by ext p; simp [L]
        rw [h1, L.iteratedFDeriv_comp_left hf.contDiffAt (i := r) (by simp)]
        refine (L.norm_compContinuousMultilinearMap_le _).trans ?_
        have hL1 : ‖L‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun s => by
          simp [L, norm_smul, hv]
        exact mul_le_of_le_one_left (norm_nonneg _) hL1
      have he0n : ‖e0‖ = 1 := by simp [e0, EuclideanSpace.norm_eq, Fin.sum_univ_three, EuclideanSpace.single]
      have he1n : ‖e1s‖ = 1 := by simp [e1s, EuclideanSpace.norm_eq, Fin.sum_univ_three, EuclideanSpace.single]
      have he2n : ‖e2s‖ = 1 := by simp [e2s, EuclideanSpace.norm_eq, Fin.sum_univ_three, EuclideanSpace.single]
      have hL_fst : ∀ j : ℕ, ‖iteratedFDeriv ℝ j (fun p : ℝ × Space 3 => p.1) (ρ, z₀)‖ ≤
          (if j = 0 then 2 * C₀ + 1 else if j = 1 then 1 else 0) := by
        intro j
        let L := ContinuousLinearMap.fst ℝ ℝ (Space 3)
        change ‖iteratedFDeriv ℝ j L (ρ, z₀)‖ ≤ _
        cases j with
        | zero =>
          rw [if_pos rfl, norm_iteratedFDeriv_zero]
          change ‖ρ‖ ≤ 2 * C₀ + 1
          rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [hgood.1.1] : 0 ≤ ρ)]
          exact hgood.1.2
        | succ j' =>
          cases j' with
          | zero =>
            rw [if_neg (by omega), if_pos rfl, norm_iteratedFDeriv_one, ContinuousLinearMap.fderiv]
            exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p => by
              change ‖p.1‖ ≤ 1 * ‖p‖; rw [one_mul]; exact le_max_left _ _
          | succ j'' =>
            rw [if_neg (by omega), if_neg (by omega)]
            rw [clm_iteratedFDeriv_ge_two L (ρ, z₀) (j'' + 2) (by omega)]; simp
      have hL_in : ∀ (v : Space 3), ‖v‖ = 1 → ∀ j : ℕ,
          ‖iteratedFDeriv ℝ j (fun p : ℝ × Space 3 => inner ℝ p.2 v) (ρ, z₀)‖ ≤
            (if j = 0 then 2 else if j = 1 then 1 else 0) := by
        intro v hv j
        let L : ℝ × Space 3 →L[ℝ] ℝ := (innerSL ℝ v).comp (ContinuousLinearMap.snd ℝ ℝ (Space 3))
        have hLeq : (fun p : ℝ × Space 3 => inner ℝ p.2 v) = L := by
          ext p; simp [L, real_inner_comm]
        rw [hLeq]
        cases j with
        | zero =>
          rw [if_pos rfl, norm_iteratedFDeriv_zero]
          change ‖inner ℝ v z₀‖ ≤ 2
          rw [Real.norm_eq_abs]
          simpa [hv] using (abs_real_inner_le_norm v z₀).trans (by simpa [hv] using hz₀_norm)
        | succ j' =>
          cases j' with
          | zero =>
            rw [if_neg (by omega), if_pos rfl, norm_iteratedFDeriv_one, ContinuousLinearMap.fderiv]
            refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p => ?_
            change ‖inner ℝ v p.2‖ ≤ 1 * ‖p‖
            rw [Real.norm_eq_abs, one_mul]
            exact (abs_real_inner_le_norm v p.2).trans (by rw [hv, one_mul]; exact le_max_right _ _)
          | succ j'' =>
            rw [if_neg (by omega), if_neg (by omega)]
            rw [clm_iteratedFDeriv_ge_two L (ρ, z₀) (j'' + 2) (by omega)]; simp
      have hprod_bd : ∀ (v : Space 3), ‖v‖ = 1 →
          ‖iteratedFDeriv ℝ r (fun p : ℝ × Space 3 => p.1 * inner ℝ p.2 v) (ρ, z₀)‖ ≤ 2 * (2 * C₀ + 3) := by
        intro v hv
        have hv_cd : ContDiff ℝ (∞ : WithTop ℕ∞) (fun p : ℝ × Space 3 => inner ℝ p.2 v) := by
          have h : (fun p : ℝ × Space 3 => inner ℝ p.2 v) = (innerSL ℝ v) ∘ Prod.snd := by
            ext p; simp [real_inner_comm]
          rw [h]; exact (innerSL ℝ v).contDiff.comp contDiff_snd
        have hmul := _root_.norm_iteratedFDeriv_mul_le (𝕜 := ℝ) (n := r) contDiff_fst hv_cd (ρ, z₀) (by simp)
        refine hmul.trans ?_
        -- Only `i ∈ {0, 1}` with `r - i ∈ {0, 1}` are nonzero!
        rcases r with _ | r'
        · omega
        · rcases r' with _ | r''
          · rw [Finset.sum_range_succ, Finset.sum_range_one]
            simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_zero]
            have h00 := hL_fst 0; have h01 := hL_fst 1; have h10 := hL_in v hv 0; have h11 := hL_in v hv 1
            simp only [↓reduceIte, Nat.reduceEqDiff] at h00 h01 h10 h11
            nlinarith [norm_nonneg (iteratedFDeriv ℝ 0 (fun p : ℝ × Space 3 => p.1) (ρ, z₀)),
              norm_nonneg (iteratedFDeriv ℝ 1 (fun p : ℝ × Space 3 => p.1) (ρ, z₀)),
              norm_nonneg (iteratedFDeriv ℝ 0 (fun p : ℝ × Space 3 => inner ℝ p.2 v) (ρ, z₀)),
              norm_nonneg (iteratedFDeriv ℝ 1 (fun p : ℝ × Space 3 => inner ℝ p.2 v) (ρ, z₀))]
          · rcases r'' with _ | r'''
            · rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
              have h00 := hL_fst 0; have h01 := hL_fst 1; have h02 := hL_fst 2
              have h10 := hL_in v hv 0; have h11 := hL_in v hv 1; have h12 := hL_in v hv 2
              simp only [↓reduceIte, Nat.reduceEqDiff] at h00 h01 h02 h10 h11 h12
              have h02' : ‖iteratedFDeriv ℝ 2 (fun p : ℝ × Space 3 => p.1) (ρ, z₀)‖ = 0 :=
                le_antisymm h02 (norm_nonneg _)
              have h12' : ‖iteratedFDeriv ℝ 2 (fun p : ℝ × Space 3 => inner ℝ p.2 v) (ρ, z₀)‖ = 0 :=
                le_antisymm h12 (norm_nonneg _)
              simp only [show Nat.choose 2 0 = 1 by decide, show Nat.choose 2 1 = 2 by decide,
                show Nat.choose 2 2 = 1 by decide, Nat.sub_zero, h02', h12']
              norm_num
              have h01' : ‖fderiv ℝ (fun p : ℝ × Space 3 => p.1) (ρ, z₀)‖ ≤ 1 := by
                rwa [← norm_iteratedFDeriv_one]
              have hsub21 : 0 + 1 + 1 - 1 = 1 := by decide
              rw [hsub21]
              have hnn1 : 0 ≤ ‖fderiv ℝ (fun p : ℝ × Space 3 => p.1) (ρ, z₀)‖ := norm_nonneg _
              have hnn2 : 0 ≤ ‖iteratedFDeriv ℝ 1 (fun p : ℝ × Space 3 => inner ℝ p.2 v) (ρ, z₀)‖ := norm_nonneg _
              have h12le : ‖fderiv ℝ (fun p : ℝ × Space 3 => p.1) (ρ, z₀)‖ *
                  ‖iteratedFDeriv ℝ 1 (fun p : ℝ × Space 3 => inner ℝ p.2 v) (ρ, z₀)‖ ≤ 1 := by nlinarith
              nlinarith [hc₀, hc₀C₀, h12le]
            · have hzero : ∀ i ∈ Finset.range (r''' + 3 + 1),
                  ((r''' + 3).choose i : ℝ) * ‖iteratedFDeriv ℝ i (fun p : ℝ × Space 3 => p.1) (ρ, z₀)‖ *
                    ‖iteratedFDeriv ℝ (r''' + 3 - i) (fun p : ℝ × Space 3 => inner ℝ p.2 v) (ρ, z₀)‖ = 0 := by
                intro i _
                by_cases hi : i ≤ 1
                · have hge2 : 2 ≤ r''' + 3 - i := by omega
                  have h0 := hL_in v hv (r''' + 3 - i)
                  rw [if_neg (by omega), if_neg (by omega)] at h0
                  rw [le_antisymm h0 (norm_nonneg _), mul_zero]
                · have h0 := hL_fst i
                  rw [if_neg (by omega), if_neg (by omega)] at h0
                  rw [le_antisymm h0 (norm_nonneg _), mul_zero, zero_mul]
              rw [Finset.sum_eq_zero hzero]; linarith
      have hin1_cd : ContDiff ℝ (∞ : WithTop ℕ∞) (fun p : ℝ × Space 3 => inner ℝ p.2 e₁) := by
        have h : (fun p : ℝ × Space 3 => inner ℝ p.2 e₁) = (innerSL ℝ e₁) ∘ Prod.snd := by
          ext p; simp [real_inner_comm]
        rw [h]; exact (innerSL ℝ e₁).contDiff.comp contDiff_snd
      have hin2_cd : ContDiff ℝ (∞ : WithTop ℕ∞) (fun p : ℝ × Space 3 => inner ℝ p.2 e₂) := by
        have h : (fun p : ℝ × Space 3 => inner ℝ p.2 e₂) = (innerSL ℝ e₂) ∘ Prod.snd := by
          ext p; simp [real_inner_comm]
        rw [h]; exact (innerSL ℝ e₂).contDiff.comp contDiff_snd
      have hc1 : ContDiff ℝ (∞ : WithTop ℕ∞) (fun p : ℝ × Space 3 => p.1 • e0) :=
        contDiff_fst.smul contDiff_const
      have hc2 : ContDiff ℝ (∞ : WithTop ℕ∞) (fun p : ℝ × Space 3 => (p.1 * inner ℝ p.2 e₁) • e1s) :=
        (contDiff_fst.mul hin1_cd).smul contDiff_const
      have hc3 : ContDiff ℝ (∞ : WithTop ℕ∞) (fun p : ℝ × Space 3 => (p.1 * inner ℝ p.2 e₂) • e2s) :=
        (contDiff_fst.mul hin2_cd).smul contDiff_const
      have hadd := iteratedFDeriv_add_apply ((hc1.add hc2).contDiffAt.of_le (by simp)) (hc3.contDiffAt.of_le (by simp)) (i := r) (x := (ρ, z₀))
      have hadd2 := iteratedFDeriv_add_apply (hc1.contDiffAt.of_le (by simp)) (hc2.contDiffAt.of_le (by simp)) (i := r) (x := (ρ, z₀))
      rw [hrew]
      change ‖iteratedFDeriv ℝ r ((fun p => p.1 • e0 + (p.1 * inner ℝ p.2 e₁) • e1s) +
          (fun p => (p.1 * inner ℝ p.2 e₂) • e2s)) (ρ, z₀)‖ ≤ _
      rw [hadd]
      change ‖iteratedFDeriv ℝ r ((fun p => p.1 • e0) + (fun p => (p.1 * inner ℝ p.2 e₁) • e1s)) (ρ, z₀) + _‖ ≤ _
      rw [hadd2]
      have hb0 : ‖iteratedFDeriv ℝ r (fun p : ℝ × Space 3 => p.1 • e0) (ρ, z₀)‖ ≤ 1 := by
        refine (hsmul_bd _ e0 contDiff_fst he0n).trans ?_
        have h := hL_fst r; rw [if_neg (by omega)] at h
        split_ifs at h <;> linarith
      have hb1 : ‖iteratedFDeriv ℝ r (fun p : ℝ × Space 3 => (p.1 * inner ℝ p.2 e₁) • e1s) (ρ, z₀)‖ ≤ 2 * (2 * C₀ + 3) :=
        (hsmul_bd _ e1s (contDiff_fst.mul hin1_cd) he1n).trans (hprod_bd e₁ he₁)
      have hb2 : ‖iteratedFDeriv ℝ r (fun p : ℝ × Space 3 => (p.1 * inner ℝ p.2 e₂) • e2s) (ρ, z₀)‖ ≤ 2 * (2 * C₀ + 3) :=
        (hsmul_bd _ e2s (contDiff_fst.mul hin2_cd) he2n).trans (hprod_bd e₂ he₂)
      calc ‖_ + _ + _‖ ≤ ‖_ + _‖ + ‖_‖ := norm_add_le _ _
        _ ≤ (‖_‖ + ‖_‖) + ‖_‖ := add_le_add (norm_add_le _ _) le_rfl
        _ ≤ 1 + 2 * (2 * C₀ + 3) + 2 * (2 * C₀ + 3) := add_le_add (add_le_add hb0 hb1) hb2
        _ = D_b := by dsimp [D_b]; ring
    -- Domain `W_open` for `jNegHalfAux` and `chartQPhase` on `Space 3`
    let W_open : Set (Space 3) :=
      {x : Space 3 | c₀ / 4 < x 0 ∧ x 0 < 2 * C₀ + 2 ∧ x 1 ^ 2 + x 2 ^ 2 < (3 * x 0) ^ 2}
    have hW_open : IsOpen W_open :=
      (isOpen_lt continuous_const (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0)).inter
        ((isOpen_lt (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0) continuous_const).inter
          (isOpen_lt (((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 1).pow 2).add
              ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2).pow 2))
            ((continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0)).pow 2)))
    have hmaps_W : Set.MapsTo Φ_back U_sc W_open := by
      intro p hp
      have hρp : 0 < p.1 := by linarith [hp.1]
      refine ⟨hp.1, hp.2.1, ?_⟩
      change (p.1 * inner ℝ p.2 e₁) ^ 2 + (p.1 * inner ℝ p.2 e₂) ^ 2 < (3 * p.1) ^ 2
      have hbessel : inner ℝ p.2 e₁ ^ 2 + inner ℝ p.2 e₂ ^ 2 ≤ ‖p.2‖ ^ 2 := by
        have h21 : inner ℝ e₂ e₁ = 0 := by rw [real_inner_comm]; exact h12
        have h0 : 0 ≤ ‖p.2 - inner ℝ p.2 e₁ • e₁ - inner ℝ p.2 e₂ • e₂‖ ^ 2 := sq_nonneg _
        rw [← real_inner_self_eq_norm_sq] at h0
        simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
          real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs, he₁, he₂, mul_one, sq_abs,
          h12, h21, real_inner_comm p.2 e₁, real_inner_comm p.2 e₂] at h0
        nlinarith
      have hsq : ‖p.2‖ ^ 2 < (5 / 2 : ℝ) ^ 2 := pow_lt_pow_left₀ hp.2.2 (norm_nonneg _) two_ne_zero
      calc (p.1 * inner ℝ p.2 e₁) ^ 2 + (p.1 * inner ℝ p.2 e₂) ^ 2
          = p.1 ^ 2 * (inner ℝ p.2 e₁ ^ 2 + inner ℝ p.2 e₂ ^ 2) := by ring
        _ ≤ p.1 ^ 2 * ‖p.2‖ ^ 2 := mul_le_mul_of_nonneg_left hbessel (sq_nonneg _)
        _ < p.1 ^ 2 * (5 / 2 : ℝ) ^ 2 := mul_lt_mul_of_pos_left hsq (sq_pos_of_pos hρp)
        _ < (3 * p.1) ^ 2 := by rw [mul_pow]; nlinarith [sq_pos_of_pos hρp]
    have hξ₀_W : Φ_back (ρ, z₀) ∈ W_open := hmaps_W hp₀_U
    have hξ₀_ρ : (Φ_back (ρ, z₀)) 0 ∈ Icc (c₀ / 4) (2 * C₀ + 2) := ⟨hξ₀_W.1.le, hξ₀_W.2.1.le⟩
    have hξ₀_w : (Φ_back (ρ, z₀)) 1 ^ 2 + (Φ_back (ρ, z₀)) 2 ^ 2 ≤ (3 * (Φ_back (ρ, z₀)) 0) ^ 2 := hξ₀_W.2.2.le
    -- Smoothness of the 4 factors on `U_sc`
    let g1 : ℝ × Space 3 → ℂ := fun p => (jNegHalfAux (Φ_back p, A⁻¹) : ℂ)
    let g2 : ℝ × Space 3 → ℂ := fun p => (lam (θ + A⁻¹ • p.2) : ℂ)
    let g3 : ℝ × Space 3 → ℂ := fun p => ePhase (1 * chartQPhase P P_star A θ (Φ_back p))
    let g4 : ℝ × Space 3 → ℂ := fun p => w (Φ_back p)
    have hx0 : ContDiff ℝ (∞ : WithTop ℕ∞) (fun x : Space 3 => x 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff
    have hx1 : ContDiff ℝ (∞ : WithTop ℕ∞) (fun x : Space 3 => x 1) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff
    have hx2 : ContDiff ℝ (∞ : WithTop ℕ∞) (fun x : Space 3 => x 2) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff
    have hrad : ContDiffOn ℝ (∞ : WithTop ℕ∞)
        (fun x : Space 3 => 1 - (A⁻¹) ^ 2 * (x 1 ^ 2 + x 2 ^ 2) / x 0 ^ 2) W_open :=
      contDiffOn_const.sub ((contDiff_const.mul ((hx1.pow 2).add (hx2.pow 2))).contDiffOn.div
        (hx0.pow 2).contDiffOn fun x hx => pow_ne_zero 2 (by linarith [hx.1]))
    have hrad_pos : ∀ x ∈ W_open, 0 < 1 - (A⁻¹) ^ 2 * (x 1 ^ 2 + x 2 ^ 2) / x 0 ^ 2 := fun x hx => by
      have hx0p : 0 < x 0 := by linarith [hx.1]
      have hrew : (A⁻¹) ^ 2 * (x 1 ^ 2 + x 2 ^ 2) / x 0 ^ 2 = (x 1 ^ 2 + x 2 ^ 2) / (A * x 0) ^ 2 := by
        field_simp [hA_pos.ne', hx0p.ne']
      rw [hrew, sub_pos, div_lt_one (sq_pos_of_pos (mul_pos hA_pos hx0p))]
      have hA2 : (400 : ℝ) ≤ A ^ 2 := by nlinarith
      have : (3 * x 0) ^ 2 < (A * x 0) ^ 2 := by rw [mul_pow, mul_pow]; nlinarith [sq_pos_of_pos hx0p]
      linarith [hx.2.2]
    have hjNH_W : ContDiffOn ℝ (∞ : WithTop ℕ∞) (fun x : Space 3 => (jNegHalfAux (x, A⁻¹) : ℂ)) W_open :=
      Complex.ofRealCLM.contDiff.comp_contDiffOn
        (hx0.contDiffOn.mul (hrad.rpow_const_of_ne fun x hx => (hrad_pos x hx).ne'))
    have heq_W : ContDiffOn ℝ (∞ : WithTop ℕ∞)
        (fun x : Space 3 => ePhase (1 * chartQPhase P P_star A θ x)) W_open := by
      have he_cd : ContDiff ℝ (∞ : WithTop ℕ∞) ePhase := by
        unfold ePhase; exact Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff)
      have hq : ContDiffOn ℝ (∞ : WithTop ℕ∞) (fun x : Space 3 => 1 * chartQPhase P P_star A θ x) W_open := by
        have heq : Set.EqOn (fun x : Space 3 => 1 * chartQPhase P P_star A θ x)
            (fun x : Space 3 => 1 * (inner ℝ (P.1 - P_star.1) θ * x 0 *
              (Real.sqrt (1 - (A⁻¹) ^ 2 * (x 1 ^ 2 + x 2 ^ 2) / x 0 ^ 2) - 1))) W_open := by
          intro x hx
          have hx0p : 0 < x 0 := by linarith [hx.1]
          have hrew : (A⁻¹) ^ 2 * (x 1 ^ 2 + x 2 ^ 2) / x 0 ^ 2 = (x 1 ^ 2 + x 2 ^ 2) / (A * x 0) ^ 2 := by
            field_simp [hA_pos.ne', hx0p.ne']
          dsimp only; unfold chartQPhase; rw [hrew]
        exact (contDiffOn_const.mul ((contDiffOn_const.mul hx0.contDiffOn).mul
          ((hrad.sqrt fun x hx => (hrad_pos x hx).ne').sub contDiffOn_const))).congr heq
      exact he_cd.comp_contDiffOn hq
    have hg1_cd : ContDiffOn ℝ (∞ : WithTop ℕ∞) g1 U_sc := hjNH_W.comp hΦ_cd.contDiffOn hmaps_W
    have hg2_cd : ContDiff ℝ (∞ : WithTop ℕ∞) g2 :=
      Complex.ofRealCLM.contDiff.comp (hlam_cd.comp (contDiff_const.add (contDiff_snd.const_smul A⁻¹)))
    have hg3_cd : ContDiffOn ℝ (∞ : WithTop ℕ∞) g3 U_sc := heq_W.comp hΦ_cd.contDiffOn hmaps_W
    have hg4_cd : ContDiff ℝ (∞ : WithTop ℕ∞) g4 := hw_cd.comp hΦ_cd
    have hEv : (fun p : ℝ × Space 3 => uChart c₀ C₀ P P_star A θ e₁ e₂ lam w p.1 (θ + A⁻¹ • p.2)) =ᶠ[nhds (ρ, z₀)]
        fun p => ((g1 p * g2 p) * g3 p) * g4 p := by
      filter_upwards [hUsc_open.mem_nhds hp₀_U] with p hp
      unfold uChart
      have hdist : ‖θ + A⁻¹ • p.2 - θ‖ ≤ 5 / (2 * A) := by
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hA_pos.le)]
        calc A⁻¹ * ‖p.2‖ ≤ A⁻¹ * (5 / 2) := mul_le_mul_of_nonneg_left hp.2.2.le (inv_nonneg.2 hA_pos.le)
          _ = 5 / (2 * A) := by field_simp [hA_pos.ne']
      rw [if_pos ⟨⟨hp.1.le, hp.2.1.le⟩, hdist⟩, hΦ_eq p]
      simp [g1, g2, g3, g4]
    rw [(hEv.iteratedFDeriv ℝ n).eq_of_nhds]
    -- Derivative bounds for `g1, g2, g3, g4` of order `m ≤ n`
    have hg1_bd : ∀ m ≤ n, ‖iteratedFDeriv ℝ m g1 (ρ, z₀)‖ ≤ C_g1 := by
      intro m hm
      have hcomp := norm_iteratedFDerivWithin_comp_le (g := fun x : Space 3 => (jNegHalfAux (x, A⁻¹) : ℂ))
        (f := Φ_back) (n := m) (C := C_g) (D := D_b) hjNH_W hΦ_cd.contDiffOn (by simp)
        hW_open.uniqueDiffOn hUsc_open.uniqueDiffOn hmaps_W hp₀_U
        (fun r hr => by
          rw [iteratedFDerivWithin_of_isOpen r hW_open hξ₀_W]
          exact (norm_iteratedFDeriv_ofReal_comp_le r _ _ ((hx0.contDiffOn.mul
            (hrad.rpow_const_of_ne fun x hx => (hrad_pos x hx).ne')).contDiffAt (hW_open.mem_nhds hξ₀_W))).trans
            (hGeom A hA (Φ_back (ρ, z₀)) hξ₀_ρ hξ₀_w r ((hr.trans hm).trans hab)).2.1)
        (fun r hr1 _ => by
          rw [iteratedFDerivWithin_of_isOpen r hUsc_open hp₀_U]
          exact (hΦ_bd r hr1).trans (le_self_pow₀ hDb1 (by omega)))
      rw [iteratedFDerivWithin_of_isOpen m hUsc_open hp₀_U] at hcomp
      change ‖iteratedFDeriv ℝ m ((fun x : Space 3 => (jNegHalfAux (x, A⁻¹) : ℂ)) ∘ Φ_back) (ρ, z₀)‖ ≤ C_g1
      refine hcomp.trans ?_
      have hfac : (m.factorial : ℝ) ≤ (N.factorial : ℝ) := by exact_mod_cast Nat.factorial_le (hm.trans hab)
      have hDp : D_b ^ m ≤ D_b ^ N := pow_le_pow_right₀ hDb1 (hm.trans hab)
      dsimp [C_g1]
      have hClm_nn : 0 ≤ C_lam_max := by linarith
      exact mul_le_mul (mul_le_mul_of_nonneg_right hfac (by linarith)) hDp (by positivity) (by positivity)
    have hg2_bd : ∀ m ≤ n, ‖iteratedFDeriv ℝ m g2 (ρ, z₀)‖ ≤ C_lam_max := by
      intro m hm
      refine (norm_iteratedFDeriv_ofReal_comp_le m _ (ρ, z₀)
        ((hlam_cd.comp (contDiff_const.add (contDiff_snd.const_smul A⁻¹))).contDiffAt)).trans ?_
      let L : ℝ × Space 3 →L[ℝ] Space 3 := A⁻¹ • ContinuousLinearMap.snd ℝ ℝ (Space 3)
      have hcd_tr : ContDiff ℝ (∞ : WithTop ℕ∞) (fun y : Space 3 => lam (y + θ)) :=
        hlam_cd.comp (contDiff_id.add contDiff_const)
      have hrew : (fun p : ℝ × Space 3 => lam (θ + A⁻¹ • p.2)) = (fun y => lam (y + θ)) ∘ L := by
        ext p; simp [L, add_comm]
      change ‖iteratedFDeriv ℝ m (fun p : ℝ × Space 3 => lam (θ + A⁻¹ • p.2)) (ρ, z₀)‖ ≤ C_lam_max
      rw [hrew, L.iteratedFDeriv_comp_right hcd_tr (ρ, z₀) (by simp)]
      refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
      have htr : iteratedFDeriv ℝ m (fun y : Space 3 => lam (y + θ)) (L (ρ, z₀)) =
          iteratedFDeriv ℝ m lam (L (ρ, z₀) + θ) := iteratedFDeriv_comp_add_right m θ (f := lam) (L (ρ, z₀))
      rw [htr]
      have hLpt : L (ρ, z₀) + θ = ω_dir := by simp [L, add_comm, hz₀_eq]
      rw [hLpt]
      have hL_le : ‖L‖ ≤ A⁻¹ := by
        refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.2 hA_pos.le) fun p => ?_
        change ‖A⁻¹ • p.2‖ ≤ A⁻¹ * ‖p‖
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hA_pos.le)]
        exact mul_le_mul_of_nonneg_left (le_max_right _ _) (inv_nonneg.2 hA_pos.le)
      have hprod : ∏ _i : Fin m, ‖L‖ ≤ (A⁻¹) ^ m := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        exact pow_le_pow_left₀ (norm_nonneg _) hL_le m
      have hld := hlam_deriv m (hm.trans hab) ω_dir hω
      have hClm_nn : 0 ≤ C_lam m := (hClam_pos m).le
      calc ‖iteratedFDeriv ℝ m lam ω_dir‖ * ∏ _i : Fin m, ‖L‖
          ≤ (C_lam m * A ^ m) * (A⁻¹) ^ m := mul_le_mul hld hprod (by positivity) (by positivity)
        _ = C_lam m * (A * A⁻¹) ^ m := by rw [mul_pow]; ring
        _ = C_lam m := by rw [mul_inv_cancel₀ hA_pos.ne', one_pow, mul_one]
        _ ≤ C_lam_max := hClm_ge m (hm.trans hab)
    have hg3_bd : ∀ m ≤ n, ‖iteratedFDeriv ℝ m g3 (ρ, z₀)‖ ≤ C_g3 * (1 + H / A ^ 2) ^ m := by
      intro m hm
      have hcomp := norm_iteratedFDerivWithin_comp_le (g := fun x : Space 3 => ePhase (1 * chartQPhase P P_star A θ x))
        (f := Φ_back) (n := m) (C := C_eq * (1 + H / A ^ 2) ^ m) (D := D_b) heq_W hΦ_cd.contDiffOn (by simp)
        hW_open.uniqueDiffOn hUsc_open.uniqueDiffOn hmaps_W hp₀_U
        (fun r hr => by
          rw [iteratedFDerivWithin_of_isOpen r hW_open hξ₀_W]
          exact (hEqPhase H A 1 P P_star θ (Φ_back (ρ, z₀)) hH hA (by norm_num) hθ hPdist hξ₀_ρ hξ₀_w r
            ((hr.trans hm).trans hab)).trans
            (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) hr) (by linarith)))
        (fun r hr1 _ => by
          rw [iteratedFDerivWithin_of_isOpen r hUsc_open hp₀_U]
          exact (hΦ_bd r hr1).trans (le_self_pow₀ hDb1 (by omega)))
      rw [iteratedFDerivWithin_of_isOpen m hUsc_open hp₀_U] at hcomp
      change ‖iteratedFDeriv ℝ m ((fun x : Space 3 => ePhase (1 * chartQPhase P P_star A θ x)) ∘ Φ_back) (ρ, z₀)‖ ≤ _
      refine hcomp.trans ?_
      have hfac : (m.factorial : ℝ) ≤ (N.factorial : ℝ) := by exact_mod_cast Nat.factorial_le (hm.trans hab)
      have hDp : D_b ^ m ≤ D_b ^ N := pow_le_pow_right₀ hDb1 (hm.trans hab)
      calc (m.factorial : ℝ) * (C_eq * (1 + H / A ^ 2) ^ m) * D_b ^ m
          = ((m.factorial : ℝ) * C_eq * D_b ^ m) * (1 + H / A ^ 2) ^ m := by ring
        _ ≤ ((N.factorial : ℝ) * C_eq * D_b ^ N) * (1 + H / A ^ 2) ^ m :=
            mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_right hfac (by linarith)) hDp
              (by positivity) (by positivity)) (by positivity)
        _ = C_g3 * (1 + H / A ^ 2) ^ m := rfl
    let M_w : ℝ := ∑ k ∈ Finset.range (n + 1), ‖iteratedFDeriv ℝ k w (chartXi A e₁ e₂ ρ ω_dir)‖
    have hMw_nn : 0 ≤ M_w := Finset.sum_nonneg fun k _ => norm_nonneg _
    have hg4_bd : ∀ m ≤ n, ‖iteratedFDeriv ℝ m g4 (ρ, z₀)‖ ≤ C_g4 * M_w := by
      intro m hm
      have hcomp := norm_iteratedFDerivWithin_comp_le (g := w) (f := Φ_back) (n := m)
        (C := M_w) (D := D_b) hw_cd.contDiffOn hΦ_cd.contDiffOn (by simp)
        uniqueDiffOn_univ hUsc_open.uniqueDiffOn (Set.mapsTo_univ _ _) hp₀_U
        (fun r hr => by
          rw [iteratedFDerivWithin_univ, hΦ_pt]
          exact Finset.single_le_sum (f := fun k => ‖iteratedFDeriv ℝ k w (chartXi A e₁ e₂ ρ ω_dir)‖)
            (fun k _ => norm_nonneg _) (Finset.mem_range.2 (by omega)))
        (fun r hr1 _ => by
          rw [iteratedFDerivWithin_of_isOpen r hUsc_open hp₀_U]
          exact (hΦ_bd r hr1).trans (le_self_pow₀ hDb1 (by omega)))
      rw [iteratedFDerivWithin_of_isOpen m hUsc_open hp₀_U] at hcomp
      change ‖iteratedFDeriv ℝ m (w ∘ Φ_back) (ρ, z₀)‖ ≤ C_g4 * M_w
      refine hcomp.trans ?_
      have hfac : (m.factorial : ℝ) ≤ (N.factorial : ℝ) := by exact_mod_cast Nat.factorial_le (hm.trans hab)
      have hDp : D_b ^ m ≤ D_b ^ N := pow_le_pow_right₀ hDb1 (hm.trans hab)
      calc (m.factorial : ℝ) * M_w * D_b ^ m = ((m.factorial : ℝ) * D_b ^ m) * M_w := by ring
        _ ≤ ((N.factorial : ℝ) * D_b ^ N) * M_w :=
            mul_le_mul_of_nonneg_right (mul_le_mul hfac hDp (by positivity) (by positivity)) hMw_nn
        _ = C_g4 * M_w := rfl
    -- Combine `g1 * g2`, `(g1 * g2) * g3`, `((g1 * g2) * g3) * g4` via `norm_iteratedFDeriv_mul_le`
    have hg12_bd : ∀ m ≤ n, ‖iteratedFDeriv ℝ m (fun p => g1 p * g2 p) (ρ, z₀)‖ ≤ C_12 := by
      intro m hm
      refine (norm_iteratedFDeriv_mul_le m g1 g2 (ρ, z₀)
        (hg1_cd.contDiffAt (hUsc_open.mem_nhds hp₀_U)) hg2_cd.contDiffAt).trans ?_
      calc ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * ‖iteratedFDeriv ℝ i g1 (ρ, z₀)‖ * ‖iteratedFDeriv ℝ (m - i) g2 (ρ, z₀)‖
          ≤ ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * C_g1 * C_lam_max := by
            refine Finset.sum_le_sum fun i hi => ?_
            have him : i ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
            exact mul_le_mul (mul_le_mul_of_nonneg_left (hg1_bd i (him.trans hm)) (Nat.cast_nonneg _))
              (hg2_bd (m - i) (le_trans (Nat.sub_le m i) hm)) (norm_nonneg _) (by dsimp [C_g1]; positivity)
        _ = (2 : ℝ) ^ m * (C_g1 * C_lam_max) := by
            have hbin : ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) = (2 : ℝ) ^ m := by
              exact_mod_cast Nat.sum_range_choose m
            have hrew : (∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * C_g1 * C_lam_max) =
                (∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ)) * (C_g1 * C_lam_max) := by
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
            rw [hrew, hbin]
        _ ≤ (2 : ℝ) ^ N * (C_g1 * C_lam_max) :=
            mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (hm.trans hab)) (by dsimp [C_g1]; positivity)
        _ = C_12 := by dsimp [C_12]; ring
    have hg123_bd : ∀ m ≤ n, ‖iteratedFDeriv ℝ m (fun p => (g1 p * g2 p) * g3 p) (ρ, z₀)‖ ≤
        C_123 * (1 + H / A ^ 2) ^ m := by
      intro m hm
      refine (norm_iteratedFDeriv_mul_le m (fun p => g1 p * g2 p) g3 (ρ, z₀)
        ((hg1_cd.mul hg2_cd.contDiffOn).contDiffAt (hUsc_open.mem_nhds hp₀_U))
        (hg3_cd.contDiffAt (hUsc_open.mem_nhds hp₀_U))).trans ?_
      calc ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) *
              ‖iteratedFDeriv ℝ i (fun p => g1 p * g2 p) (ρ, z₀)‖ * ‖iteratedFDeriv ℝ (m - i) g3 (ρ, z₀)‖
          ≤ ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * C_12 * (C_g3 * (1 + H / A ^ 2) ^ m) := by
            refine Finset.sum_le_sum fun i hi => ?_
            have him : i ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
            have hpow : (1 + H / A ^ 2) ^ (m - i) ≤ (1 + H / A ^ 2) ^ m := pow_le_pow_right₀ (by linarith) (Nat.sub_le m i)
            exact mul_le_mul (mul_le_mul_of_nonneg_left (hg12_bd i (him.trans hm)) (Nat.cast_nonneg _))
              ((hg3_bd (m - i) (le_trans (Nat.sub_le m i) hm)).trans (mul_le_mul_of_nonneg_left hpow (by dsimp [C_g3]; positivity)))
              (norm_nonneg _) (by dsimp [C_12, C_g1]; positivity)
        _ = (∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ)) * (C_12 * C_g3 * (1 + H / A ^ 2) ^ m) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
        _ = (2 : ℝ) ^ m * (C_12 * C_g3 * (1 + H / A ^ 2) ^ m) := by
            congr 1; exact_mod_cast Nat.sum_range_choose m
        _ ≤ (2 : ℝ) ^ N * (C_12 * C_g3 * (1 + H / A ^ 2) ^ m) :=
            mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (hm.trans hab))
              (by dsimp [C_12, C_g1, C_g3]; positivity)
        _ = C_123 * (1 + H / A ^ 2) ^ m := by dsimp [C_123]; ring
    refine (norm_iteratedFDeriv_mul_le n (fun p => (g1 p * g2 p) * g3 p) g4 (ρ, z₀)
      (((hg1_cd.mul hg2_cd.contDiffOn).mul hg3_cd).contDiffAt (hUsc_open.mem_nhds hp₀_U))
      hg4_cd.contDiffAt).trans ?_
    calc ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
            ‖iteratedFDeriv ℝ i (fun p => (g1 p * g2 p) * g3 p) (ρ, z₀)‖ * ‖iteratedFDeriv ℝ (n - i) g4 (ρ, z₀)‖
        ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (C_123 * (1 + H / A ^ 2) ^ n) * (C_g4 * M_w) := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hin : i ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
          have hpow : (1 + H / A ^ 2) ^ i ≤ (1 + H / A ^ 2) ^ n := pow_le_pow_right₀ (by linarith) hin
          exact mul_le_mul
            (mul_le_mul_of_nonneg_left ((hg123_bd i hin).trans
              (mul_le_mul_of_nonneg_left hpow (by dsimp [C_123, C_12, C_g1, C_g3]; positivity))) (Nat.cast_nonneg _))
            (hg4_bd (n - i) (Nat.sub_le n i)) (norm_nonneg _)
            (by dsimp [C_123, C_12, C_g1, C_g3]; positivity)
      _ = (∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ)) * ((C_123 * C_g4) * (1 + H / A ^ 2) ^ n * M_w) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
      _ = (2 : ℝ) ^ n * ((C_123 * C_g4) * (1 + H / A ^ 2) ^ n * M_w) := by
          congr 1; exact_mod_cast Nat.sum_range_choose n
      _ ≤ (2 : ℝ) ^ N * ((C_123 * C_g4) * (1 + H / A ^ 2) ^ n * M_w) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hab)
            (by dsimp [C_123, C_12, C_g1, C_g3, C_g4]; positivity)
      _ ≤ C_u * (1 + H / A ^ 2) ^ n * M_w := by
          have hle : (2 : ℝ) ^ N * (C_123 * C_g4) ≤ C_u := by dsimp [C_u]; linarith
          calc (2 : ℝ) ^ N * ((C_123 * C_g4) * (1 + H / A ^ 2) ^ n * M_w)
              = ((2 : ℝ) ^ N * (C_123 * C_g4)) * ((1 + H / A ^ 2) ^ n * M_w) := by ring
            _ ≤ C_u * ((1 + H / A ^ 2) ^ n * M_w) := mul_le_mul_of_nonneg_right hle (by positivity)
            _ = C_u * (1 + H / A ^ 2) ^ n * M_w := by ring
  · -- Outside `{ρ ∈ [c₀/3, 2 C₀ + 1] ∧ ‖ω_dir - θ‖ ≤ 2 / A}`, `uChart = 0` on an open neighborhood!
    let V_u : Set (ℝ × Space 3) := {p : ℝ × Space 3 | p.1 < c₀ / 3 ∨ 2 * C₀ + 1 < p.1 ∨ 2 / A < ‖p.2 - θ‖}
    have hVu_open : IsOpen V_u :=
      (isOpen_lt continuous_fst continuous_const).union
        ((isOpen_lt continuous_const continuous_fst).union
          (isOpen_lt continuous_const (continuous_snd.sub continuous_const).norm))
    have hp_V : (ρ, ω_dir) ∈ V_u := by
      by_contra hnotV
      simp only [V_u, Set.mem_ofPred_eq, not_or, not_lt] at hnotV
      exact hgood ⟨⟨hnotV.1, hnotV.2.1⟩, hnotV.2.2⟩
    have hEv_u : (fun r : ℝ => iteratedFDeriv ℝ b (uChart c₀ C₀ P P_star A θ e₁ e₂ lam w r) ω_dir) =ᶠ[nhds ρ]
        fun _ => 0 := by
      obtain ⟨U₁, hU₁_nhds, U₂, hU₂_nhds, hprod_sub⟩ := mem_nhds_prod_iff.1 (hVu_open.mem_nhds hp_V)
      filter_upwards [hU₁_nhds] with r hr
      have hEv_r : uChart c₀ C₀ P P_star A θ e₁ e₂ lam w r =ᶠ[nhds ω_dir] fun _ => (0 : ℂ) := by
        filter_upwards [hU₂_nhds] with u hu
        have hmem : (r, u) ∈ V_u := hprod_sub (Set.mk_mem_prod hr hu)
        refine hu_van r u fun hok => ?_
        rcases hmem with h1 | h2 | h3
        · linarith [hok.1.1]
        · linarith [hok.1.2]
        · linarith [hok.2]
      rw [(hEv_r.iteratedFDeriv ℝ b).eq_of_nhds]
      cases b with
      | zero => ext v; simp
      | succ b' => rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero b')]; rfl
    rw [(hEv_u.iteratedDeriv a).eq_of_nhds]
    have h0 : ‖iteratedDeriv a (fun _ : ℝ => (0 : ContinuousMultilinearMap ℝ (fun _ : Fin b => Space 3) ℂ)) ρ‖ = 0 := by
      cases a with
      | zero => simp
      | succ a' => simp [iteratedDeriv_const]
    rw [h0, mul_zero]
    exact mul_nonneg (mul_nonneg (by positivity) (pow_nonneg (by linarith) _))
      (Finset.sum_nonneg fun k _ => norm_nonneg _)

/-! ### 5.5. Summed Backward `S_norm_sq` Bound (`chart_backward_sum_S_norm_le`) -/

set_option maxHeartbeats 800000 in
/-- **Summed Backward `S_norm_sq` Bound (`chart_backward_sum_S_norm_le`)**:
For `h_new ρ ω_dir := ∑ θ ∈ Θ, uChart c₀ C₀ P P_star A θ (e₁ θ) (e₂ θ) (lam θ) (w θ) ρ ω_dir`,
`S_norm_sq (2 * J') A h_new ≤ C_back * (1 + H / A²)^{4 J'} * A⁻² * ∑ θ ∈ Θ, ∑ k ≤ 2 J', ∫ ‖D^k (w θ) ξ‖² dξ`. -/
lemma chart_backward_sum_S_norm_le
    (hArch : ∀ (e₁ e₂ ν : Space 3),
      ‖e₁‖ = 1 → ‖e₂‖ = 1 → ‖ν‖ = 1 →
      inner ℝ e₁ e₂ = 0 → inner ℝ e₁ ν = 0 → inner ℝ e₂ ν = 0 →
      ∀ (f : Space 3 → ℂ), Continuous f →
        (∫ ω_sph : Metric.sphere (0 : Space 3) 1, f (ω_sph : Space 3) ∂(volume : Measure (Space 3)).toSphere) =
        ∫ u in (-1 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi),
          f (u • ν + Real.sqrt (1 - u ^ 2) • (Real.cos φ • e₁ + Real.sin φ • e₂)))
    (c₀ C₀ : ℝ) (hc₀ : 0 < c₀) (hc₀C₀ : c₀ < C₀) (J' : ℕ)
    (C_lam : ℕ → ℝ) (hClam_pos : ∀ j, 0 < C_lam j) :
    ∃ C_back : ℝ, 1 ≤ C_back ∧
      ∀ (H A : ℝ) (P P_star : Param 3) (Θ : Finset (Space 3))
        (e₁ e₂ : Space 3 → Space 3) (lam : Space 3 → Space 3 → ℝ) (w : Space 3 → Space 3 → ℂ),
        0 ≤ H → 20 ≤ A → euclidParamNorm (P - P_star) < 4 * H →
        IsMaximalSeparated (1 / A) Θ →
        (∀ θ ∈ Θ, ‖e₁ θ‖ = 1 ∧ ‖e₂ θ‖ = 1 ∧
          inner ℝ (e₁ θ) (e₂ θ) = 0 ∧ inner ℝ (e₁ θ) θ = 0 ∧ inner ℝ (e₂ θ) θ = 0 ∧
          ∀ v : Space 3, v = (inner ℝ v (e₁ θ)) • e₁ θ + (inner ℝ v (e₂ θ)) • e₂ θ + (inner ℝ v θ) • θ) →
        (∀ θ ∈ Θ, ContDiff ℝ (∞ : WithTop ℕ∞) (lam θ)) →
        (∀ θ ∈ Θ, ∀ x : Space 3, 2 / A ≤ ‖x - θ‖ → lam θ x = 0) →
        (∀ j ≤ 2 * J', ∀ θ ∈ Θ, ∀ u ∈ unitSphere 3, ‖iteratedFDeriv ℝ j (lam θ) u‖ ≤ C_lam j * A ^ j) →
        (∀ θ ∈ Θ, ContDiff ℝ (∞ : WithTop ℕ∞) (w θ)) →
        (∀ θ ∈ Θ, HasCompactSupport (w θ)) →
        (∀ θ ∈ Θ, ∀ ξ : Space 3, ξ 0 ∉ Icc (c₀ / 3) (2 * C₀ + 1) → w θ ξ = 0) →
        let h_new : ℝ → Space 3 → ℂ := fun ρ ω_dir =>
          ∑ θ ∈ Θ, uChart c₀ C₀ P P_star A θ (e₁ θ) (e₂ θ) (lam θ) (w θ) ρ ω_dir
        S_norm_sq (2 * J') A h_new ≤
          C_back * (1 + H / A ^ 2) ^ (4 * J') * A ^ (-2 : ℤ) *
            ∑ θ ∈ Θ, ∑ k ∈ Finset.range (2 * J' + 1), ∫ ξ : Space 3, ‖iteratedFDeriv ℝ k (w θ) ξ‖ ^ 2 := by
  let N : ℕ := 2 * J'
  obtain ⟨C_u, hCu1, hUderiv⟩ := uChart_deriv_le c₀ C₀ hc₀ hc₀C₀ N C_lam hClam_pos
  obtain ⟨C_pack, hCpack_pos, hPack⟩ := Assembly3DProp63L1.sphere_cap_packing_le
  let K_ov : ℝ := C_pack * 4 + 1
  let J_max : ℝ := 18 / c₀ ^ 2
  let C_back : ℝ := (N + 1 : ℝ) ^ 2 * (K_ov * J_max * C_u ^ 2 * (N + 1 : ℝ)) + 1
  have hCback1 : 1 ≤ C_back := by
    dsimp [C_back, K_ov, J_max]
    have hnn : 0 ≤ (N + 1 : ℝ) ^ 2 * ((C_pack * 4 + 1) * (18 / c₀ ^ 2) * C_u ^ 2 * (N + 1 : ℝ)) := by positivity
    linarith
  refine ⟨C_back, hCback1, ?_⟩
  intro H A P P_star Θ e₁ e₂ lam w hH hA hPdist hΘ hFr hlam_cd hlam_supp hlam_deriv hw_cd hw_cs hw_supp
  have hA_pos : 0 < A := by linarith
  have hHA_nn : 0 ≤ H / A ^ 2 := by positivity
  let u_th : Space 3 → ℝ → Space 3 → ℂ := fun θ => uChart c₀ C₀ P P_star A θ (e₁ θ) (e₂ θ) (lam θ) (w θ)
  let h_new : ℝ → Space 3 → ℂ := fun ρ ω_dir => ∑ θ ∈ Θ, u_th θ ρ ω_dir
  have hu_props : ∀ θ ∈ Θ, ContDiff ℝ (∞ : WithTop ℕ∞) (fun p : ℝ × Space 3 => u_th θ p.1 p.2) ∧
      (∀ ρ ω_dir, ¬(ρ ∈ Icc (c₀ / 3) (2 * C₀ + 1) ∧ ‖ω_dir - θ‖ ≤ 2 / A) → u_th θ ρ ω_dir = 0) :=
    fun θ hθ => uChart_contDiff_and_support c₀ C₀ hc₀ hc₀C₀ P P_star A hA θ (e₁ θ) (e₂ θ)
      (hFr θ hθ).1 (hFr θ hθ).2.1 (mem_sphere_zero_iff_norm.1 (hΘ.1 θ hθ))
      (hFr θ hθ).2.2.1 (hFr θ hθ).2.2.2.1 (hFr θ hθ).2.2.2.2.1
      (lam θ) (hlam_cd θ hθ) (hlam_supp θ hθ) (w θ) (hw_cd θ hθ) (hw_supp θ hθ)
  have hu_supp4 : ∀ θ ∈ Θ, ∀ ρ : ℝ, ρ ∉ Icc (c₀ / 4) (2 * C₀ + 2) → ∀ u : Space 3, u_th θ ρ u = 0 :=
    fun θ hθ ρ hρ u => (hu_props θ hθ).2 ρ u fun h1 => hρ ⟨by linarith [h1.1.1], by linarith [h1.1.2]⟩
  have hh_cd : ContDiff ℝ (∞ : WithTop ℕ∞) (fun p : ℝ × Space 3 => h_new p.1 p.2) :=
    ContDiff.sum fun θ hθ => (hu_props θ hθ).1
  have hh_supp4 : ∀ ρ : ℝ, ρ ∉ Icc (c₀ / 4) (2 * C₀ + 2) → ∀ u : Space 3, h_new ρ u = 0 := fun ρ hρ u =>
    Finset.sum_eq_zero fun θ hθ => hu_supp4 θ hθ ρ hρ u
  -- Bound each `(a, b)` term in `S_norm_sq N A h_new`!
  have hab_bound : ∀ a ∈ Finset.range (N + 1), ∀ b ∈ Finset.range (N + 1 - a),
      A ^ (-(2 * b : ℤ)) *
        ∫ ρ : ℝ, ∫ ω_sph : Metric.sphere (0 : Space 3) 1,
          ‖iteratedDeriv a (fun r => iteratedFDeriv ℝ b (h_new r) (ω_sph : Space 3)) ρ‖ ^ 2
            ∂(volume : Measure (Space 3)).toSphere ≤
        K_ov * J_max * C_u ^ 2 * (N + 1 : ℝ) * (1 + H / A ^ 2) ^ (4 * J') * A ^ (-2 : ℤ) *
          ∑ θ ∈ Θ, ∑ k ∈ Finset.range (N + 1), ∫ ξ : Space 3, ‖iteratedFDeriv ℝ k (w θ) ξ‖ ^ 2 := by
    intro a ha b hb
    have hab : a + b ≤ N := by
      have ha' := Finset.mem_range.1 ha
      have hb' := Finset.mem_range.1 hb
      omega
    -- Linearity of `∂_ρ^a D_ω^b` over `θ ∈ Θ`
    have hlin : ∀ (ρ : ℝ) (u : Space 3),
        iteratedDeriv a (fun r => iteratedFDeriv ℝ b (h_new r) u) ρ =
          ∑ θ ∈ Θ, iteratedDeriv a (fun r => iteratedFDeriv ℝ b (u_th θ r) u) ρ := by
      intro ρ u
      have hfd_sum : ∀ r : ℝ, iteratedFDeriv ℝ b (h_new r) u = ∑ θ ∈ Θ, iteratedFDeriv ℝ b (u_th θ r) u := by
        intro r
        have hcd_r : ∀ θ ∈ Θ, ContDiff ℝ (∞ : WithTop ℕ∞) (u_th θ r) := fun θ hθ =>
          (hu_props θ hθ).1.comp (contDiff_const.prodMk contDiff_id)
        have hrec : ∀ (S : Finset (Space 3)), S ⊆ Θ →
            iteratedFDeriv ℝ b (fun x => ∑ θ ∈ S, u_th θ r x) u = ∑ θ ∈ S, iteratedFDeriv ℝ b (u_th θ r) u := by
          intro S
          induction S using Finset.induction_on with
          | empty =>
            intro _; simp only [Finset.sum_empty]
            cases b with
            | zero => ext v; simp
            | succ b' => rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero b')]; rfl
          | insert θ s hθs ih =>
            intro hsub
            have hθm : θ ∈ Θ := hsub (Finset.mem_insert_self θ s)
            have hs_sub : s ⊆ Θ := (Finset.subset_insert θ s).trans hsub
            have hfn : (fun x => ∑ θ' ∈ insert θ s, u_th θ' r x) =
                (u_th θ r) + (fun x => ∑ θ' ∈ s, u_th θ' r x) := by ext x; exact Finset.sum_insert hθs
            rw [hfn, Finset.sum_insert hθs,
              iteratedFDeriv_add_apply ((hcd_r θ hθm).contDiffAt.of_le (by simp))
                ((ContDiff.sum fun θ' hθ' => hcd_r θ' (hs_sub hθ')).contDiffAt.of_le (by simp)),
              ih hs_sub]
        exact hrec Θ Finset.Subset.rfl
      simp_rw [hfd_sum]
      -- Pull `iteratedDeriv a` through `Finset.sum`
      have hcd_th : ∀ θ ∈ Θ, ContDiff ℝ (∞ : WithTop ℕ∞) (fun r : ℝ => iteratedFDeriv ℝ b (u_th θ r) u) := by
        intro θ hθ
        have hmap : (fun r : ℝ => iteratedFDeriv ℝ b (u_th θ r) u) =
            fun r => (iteratedFDeriv ℝ b (fun q : ℝ × Space 3 => u_th θ q.1 q.2) (r, u)).compContinuousLinearMap
              (fun _ => ContinuousLinearMap.inr ℝ ℝ (Space 3)) := by
          ext r m
          have h1 := (ContinuousLinearMap.inr ℝ ℝ (Space 3)).iteratedFDeriv_comp_right
            (f := fun q : ℝ × Space 3 => u_th θ (r + q.1) q.2)
            ((hu_props θ hθ).1.comp ((contDiff_const.add contDiff_fst).prodMk contDiff_snd)) (i := b) u (by simp)
          have h2 : (fun q : ℝ × Space 3 => u_th θ (r + q.1) q.2) ∘ ContinuousLinearMap.inr ℝ ℝ (Space 3) = u_th θ r := by
            ext y; simp
          rw [h2] at h1
          have h3 : iteratedFDeriv ℝ b (fun q : ℝ × Space 3 => u_th θ (r + q.1) q.2) (0, u) =
              iteratedFDeriv ℝ b (fun q : ℝ × Space 3 => u_th θ q.1 q.2) (r, u) := by
            have hadd : (fun q : ℝ × Space 3 => u_th θ (r + q.1) q.2) =
                fun q => (fun z : ℝ × Space 3 => u_th θ z.1 z.2) (q + (r, 0)) := by
              ext ⟨a', b'⟩; simp [add_comm]
            rw [hadd]
            simpa using iteratedFDeriv_comp_add_right b (r, (0 : Space 3))
              (f := fun z : ℝ × Space 3 => u_th θ z.1 z.2) (0, u)
          have h4 := congr_arg (fun T => T m) h1
          simpa [ContinuousMultilinearMap.compContinuousLinearMap_apply, h3] using h4
        rw [hmap]
        let compL : ContinuousMultilinearMap ℝ (fun _ : Fin b => ℝ × Space 3) ℂ →L[ℝ]
            ContinuousMultilinearMap ℝ (fun _ : Fin b => Space 3) ℂ :=
          LinearMap.mkContinuous
            { toFun := fun M => M.compContinuousLinearMap (fun _ => ContinuousLinearMap.inr ℝ ℝ (Space 3))
              map_add' := fun M₁ M₂ => by ext m; simp
              map_smul' := fun c M => by ext m; simp }
            1
            (fun M => by
              rw [one_mul]
              refine (M.norm_compContinuousLinearMap_le (fun _ => ContinuousLinearMap.inr ℝ ℝ (Space 3))).trans ?_
              have hinr : ‖ContinuousLinearMap.inr ℝ ℝ (Space 3)‖ ≤ 1 :=
                ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by simp
              exact mul_le_of_le_one_right (norm_nonneg M)
                (by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]; exact pow_le_one₀ (norm_nonneg _) hinr))
        exact compL.contDiff.comp (((hu_props θ hθ).1.iteratedFDeriv_right (m := (∞ : WithTop ℕ∞)) (by simp)).comp
          (contDiff_id.prodMk contDiff_const))
      have hrec_r : ∀ (j : ℕ) (S : Finset (Space 3)), S ⊆ Θ → ∀ r : ℝ,
          iteratedDeriv j (fun s => ∑ θ ∈ S, iteratedFDeriv ℝ b (u_th θ s) u) r =
            ∑ θ ∈ S, iteratedDeriv j (fun s => iteratedFDeriv ℝ b (u_th θ s) u) r := by
        intro j
        induction j with
        | zero => intro S _ r; simp [iteratedDeriv_zero]
        | succ j ih =>
          intro S hsub r
          rw [iteratedDeriv_succ, show iteratedDeriv j (fun s => ∑ θ ∈ S, iteratedFDeriv ℝ b (u_th θ s) u) =
            fun s => ∑ θ ∈ S, iteratedDeriv j (fun t => iteratedFDeriv ℝ b (u_th θ t) u) s from funext fun s => ih S hsub s]
          rw [deriv_fun_sum fun θ hθ => ((hcd_th θ (hsub hθ)).differentiable_iteratedDeriv j (by simp)) r]
          refine Finset.sum_congr rfl fun θ _ => by rw [iteratedDeriv_succ]
      exact hrec_r a Θ Finset.Subset.rfl ρ
    -- For every `(ρ, ω_sph)`, only `Θ_near` contributes (`≤ K_ov` terms)
    have hpt_cs : ∀ (ρ : ℝ) (ω_sph : Metric.sphere (0 : Space 3) 1),
        A ^ (-(2 * b : ℤ)) * ‖iteratedDeriv a (fun r => iteratedFDeriv ℝ b (h_new r) (ω_sph : Space 3)) ρ‖ ^ 2 ≤
          K_ov * ∑ θ ∈ Θ, A ^ (-(2 * b : ℤ)) *
            ‖iteratedDeriv a (fun r => iteratedFDeriv ℝ b (u_th θ r) (ω_sph : Space 3)) ρ‖ ^ 2 := by
      intro ρ ω_sph
      let u : Space 3 := (ω_sph : Space 3)
      have hu : u ∈ unitSphere 3 := ω_sph.2
      let Θ_near : Finset (Space 3) := Θ.filter (fun θ => ‖u - θ‖ ≤ 2 / A)
      have hcard_near : (Θ_near.card : ℝ) ≤ K_ov := by
        have hpk := hPack A (2 / A) u Θ_near hA (by rw [div_le_div_iff₀ hA_pos hA_pos]; linarith) hu
          (fun θ hθ => hΘ.1 θ (Finset.mem_filter.1 hθ).1)
          (fun θ₁ h₁ θ₂ h₂ hne => hΘ.2.1 θ₁ (Finset.mem_filter.1 h₁).1 θ₂ (Finset.mem_filter.1 h₂).1 hne)
          (fun θ hθ => by rw [norm_sub_rev]; exact (Finset.mem_filter.1 hθ).2)
        have hmul2 : (2 / A * A) ^ 2 = 4 := by field_simp [hA_pos.ne']; norm_num
        rw [hmul2] at hpk; dsimp [K_ov]; linarith
      have hsum_eq : iteratedDeriv a (fun r => iteratedFDeriv ℝ b (h_new r) u) ρ =
          ∑ θ ∈ Θ_near, iteratedDeriv a (fun r => iteratedFDeriv ℝ b (u_th θ r) u) ρ := by
        rw [hlin ρ u]
        refine (Finset.sum_subset (Finset.filter_subset _ Θ) fun θ hθ hnot => ?_).symm
        have hgt : 2 / A < ‖u - θ‖ := by
          by_contra hle; push Not at hle; exact hnot (Finset.mem_filter.2 ⟨hθ, hle⟩)
        have hopen_u : IsOpen {x : Space 3 | 2 / A < ‖x - θ‖} :=
          isOpen_lt continuous_const (continuous_id.sub continuous_const).norm
        have hEv_r : ∀ r : ℝ, u_th θ r =ᶠ[nhds u] fun _ => (0 : ℂ) := fun r => by
          filter_upwards [hopen_u.mem_nhds hgt] with x hx
          exact (hu_props θ hθ).2 r x fun hok => by linarith [hok.2, hx]
        have hzero_f : (fun r : ℝ => iteratedFDeriv ℝ b (u_th θ r) u) = fun _ => 0 := by
          funext r
          rw [((hEv_r r).iteratedFDeriv ℝ b).eq_of_nhds]
          cases b with
          | zero => ext v; simp
          | succ b' => rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero b')]; rfl
        rw [hzero_f]
        cases a with
        | zero => simp
        | succ a' => simp [iteratedDeriv_const]
      rw [hsum_eq]
      have htri : ‖∑ θ ∈ Θ_near, iteratedDeriv a (fun r => iteratedFDeriv ℝ b (u_th θ r) u) ρ‖ ≤
          ∑ θ ∈ Θ_near, ‖iteratedDeriv a (fun r => iteratedFDeriv ℝ b (u_th θ r) u) ρ‖ := norm_sum_le _ _
      have hsq_lo : -(∑ θ ∈ Θ_near, ‖iteratedDeriv a (fun r => iteratedFDeriv ℝ b (u_th θ r) u) ρ‖) ≤
          ‖∑ θ ∈ Θ_near, iteratedDeriv a (fun r => iteratedFDeriv ℝ b (u_th θ r) u) ρ‖ := by
        have h1 : 0 ≤ ∑ θ ∈ Θ_near, ‖iteratedDeriv a (fun r => iteratedFDeriv ℝ b (u_th θ r) u) ρ‖ :=
          Finset.sum_nonneg fun _ _ => norm_nonneg _
        linarith [norm_nonneg (∑ θ ∈ Θ_near, iteratedDeriv a (fun r => iteratedFDeriv ℝ b (u_th θ r) u) ρ)]
      have hsq : ‖∑ θ ∈ Θ_near, iteratedDeriv a (fun r => iteratedFDeriv ℝ b (u_th θ r) u) ρ‖ ^ 2 ≤
          (Θ_near.card : ℝ) * ∑ θ ∈ Θ_near, ‖iteratedDeriv a (fun r => iteratedFDeriv ℝ b (u_th θ r) u) ρ‖ ^ 2 :=
        (sq_le_sq' hsq_lo htri).trans
          (sq_sum_le_card_mul_sum_sq Θ_near (fun θ => ‖iteratedDeriv a (fun r => iteratedFDeriv ℝ b (u_th θ r) u) ρ‖))
      have hsub_le : ∑ θ ∈ Θ_near, ‖iteratedDeriv a (fun r => iteratedFDeriv ℝ b (u_th θ r) u) ρ‖ ^ 2 ≤
          ∑ θ ∈ Θ, ‖iteratedDeriv a (fun r => iteratedFDeriv ℝ b (u_th θ r) u) ρ‖ ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ Θ) fun _ _ _ => sq_nonneg _
      rw [← Finset.mul_sum]
      calc A ^ (-(2 * b : ℤ)) * ‖∑ θ ∈ Θ_near, iteratedDeriv a (fun r => iteratedFDeriv ℝ b (u_th θ r) u) ρ‖ ^ 2
          ≤ A ^ (-(2 * b : ℤ)) * ((Θ_near.card : ℝ) * ∑ θ ∈ Θ, ‖iteratedDeriv a (fun r => iteratedFDeriv ℝ b (u_th θ r) u) ρ‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (hsq.trans (mul_le_mul_of_nonneg_left hsub_le (Nat.cast_nonneg _)))
              (zpow_nonneg hA_pos.le _)
        _ ≤ A ^ (-(2 * b : ℤ)) * (K_ov * ∑ θ ∈ Θ, ‖iteratedDeriv a (fun r => iteratedFDeriv ℝ b (u_th θ r) u) ρ‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard_near (Finset.sum_nonneg fun _ _ => sq_nonneg _))
              (zpow_nonneg hA_pos.le _)
        _ = K_ov * (A ^ (-(2 * b : ℤ)) * ∑ θ ∈ Θ, ‖iteratedDeriv a (fun r => iteratedFDeriv ℝ b (u_th θ r) u) ρ‖ ^ 2) := by ring
    -- For each `θ ∈ Θ`, bound `∫ ρ, ∫ ω_sph, A^{-2b} ‖∂_ρ^a D_ω^b (u_th θ)‖²` via `sphere_hemisphere_integral_real` + `uChart_deriv_le`!
    have hsingle_th : ∀ θ ∈ Θ,
        A ^ (-(2 * b : ℤ)) *
          ∫ ρ : ℝ, ∫ ω_sph : Metric.sphere (0 : Space 3) 1,
            ‖iteratedDeriv a (fun r => iteratedFDeriv ℝ b (u_th θ r) (ω_sph : Space 3)) ρ‖ ^ 2
              ∂(volume : Measure (Space 3)).toSphere ≤
          J_max * C_u ^ 2 * (N + 1 : ℝ) * (1 + H / A ^ 2) ^ (4 * J') * A ^ (-2 : ℤ) *
            ∑ k ∈ Finset.range (N + 1), ∫ ξ : Space 3, ‖iteratedFDeriv ℝ k (w θ) ξ‖ ^ 2 := by
      intro θ hθ
      have hθ1 : ‖θ‖ = 1 := mem_sphere_zero_iff_norm.1 (hΘ.1 θ hθ)
      have he1 : ‖e₁ θ‖ = 1 := (hFr θ hθ).1
      have he2 : ‖e₂ θ‖ = 1 := (hFr θ hθ).2.1
      have h12 : inner ℝ (e₁ θ) (e₂ θ) = 0 := (hFr θ hθ).2.2.1
      have h1θ : inner ℝ (e₁ θ) θ = 0 := (hFr θ hθ).2.2.2.1
      have h2θ : inner ℝ (e₂ θ) θ = 0 := (hFr θ hθ).2.2.2.2.1
      have hrho_le : ∀ ρ : ℝ,
          A ^ (-(2 * b : ℤ)) * ∫ ω_sph : Metric.sphere (0 : Space 3) 1,
            ‖iteratedDeriv a (fun r => iteratedFDeriv ℝ b (u_th θ r) (ω_sph : Space 3)) ρ‖ ^ 2
              ∂(volume : Measure (Space 3)).toSphere ≤
          J_max * C_u ^ 2 * (N + 1 : ℝ) * (1 + H / A ^ 2) ^ (4 * J') * A ^ (-2 : ℤ) *
            ∫ w_pt : EuclideanSpace ℝ (Fin 2),
              ∑ k ∈ Finset.range (N + 1), ‖iteratedFDeriv ℝ k (w θ) (toL3 ![ρ, w_pt 0, w_pt 1])‖ ^ 2 := by
        intro ρ
        by_cases hρ : ρ ∈ Icc (c₀ / 3) (2 * C₀ + 1)
        · have hρ_pos : 0 < ρ := by linarith [hρ.1]
          let f_sph : Space 3 → ℝ := fun ω_dir =>
            ‖iteratedDeriv a (fun r => iteratedFDeriv ℝ b (u_th θ r) ω_dir) ρ‖ ^ 2
          have hf_cont : Continuous f_sph := by
            have hcd_b : ContDiff ℝ (∞ : WithTop ℕ∞) (fun p : ℝ × Space 3 => iteratedFDeriv ℝ b (u_th θ p.1) p.2) := by
              have hmap : (fun p : ℝ × Space 3 => iteratedFDeriv ℝ b (u_th θ p.1) p.2) =
                  fun p => (iteratedFDeriv ℝ b (fun q : ℝ × Space 3 => u_th θ q.1 q.2) p).compContinuousLinearMap
                    (fun _ => ContinuousLinearMap.inr ℝ ℝ (Space 3)) := by
                ext p m
                have h1 := (ContinuousLinearMap.inr ℝ ℝ (Space 3)).iteratedFDeriv_comp_right
                  (f := fun q : ℝ × Space 3 => u_th θ (p.1 + q.1) q.2)
                  ((hu_props θ hθ).1.comp ((contDiff_const.add contDiff_fst).prodMk contDiff_snd)) (i := b) p.2 (by simp)
                have h2 : (fun q : ℝ × Space 3 => u_th θ (p.1 + q.1) q.2) ∘ ContinuousLinearMap.inr ℝ ℝ (Space 3) = u_th θ p.1 := by
                  ext y; simp
                rw [h2] at h1
                have h3 : iteratedFDeriv ℝ b (fun q : ℝ × Space 3 => u_th θ (p.1 + q.1) q.2) (0, p.2) =
                    iteratedFDeriv ℝ b (fun q : ℝ × Space 3 => u_th θ q.1 q.2) p := by
                  have hadd : (fun q : ℝ × Space 3 => u_th θ (p.1 + q.1) q.2) =
                      fun q => (fun z : ℝ × Space 3 => u_th θ z.1 z.2) (q + (p.1, 0)) := by
                    ext ⟨a', b'⟩; simp [add_comm]
                  rw [hadd]
                  simpa using iteratedFDeriv_comp_add_right b (p.1, (0 : Space 3))
                    (f := fun z : ℝ × Space 3 => u_th θ z.1 z.2) (0, p.2)
                have h4 := congr_arg (fun T => T m) h1
                simpa [ContinuousMultilinearMap.compContinuousLinearMap_apply, h3] using h4
              rw [hmap]
              let compL : ContinuousMultilinearMap ℝ (fun _ : Fin b => ℝ × Space 3) ℂ →L[ℝ]
                  ContinuousMultilinearMap ℝ (fun _ : Fin b => Space 3) ℂ :=
                LinearMap.mkContinuous
                  { toFun := fun M => M.compContinuousLinearMap (fun _ => ContinuousLinearMap.inr ℝ ℝ (Space 3))
                    map_add' := fun M₁ M₂ => by ext m; simp
                    map_smul' := fun c M => by ext m; simp }
                  1
                  (fun M => by
                    rw [one_mul]
                    refine (M.norm_compContinuousLinearMap_le (fun _ => ContinuousLinearMap.inr ℝ ℝ (Space 3))).trans ?_
                    have hinr : ‖ContinuousLinearMap.inr ℝ ℝ (Space 3)‖ ≤ 1 :=
                      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by simp
                    exact mul_le_of_le_one_right (norm_nonneg M)
                      (by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]; exact pow_le_one₀ (norm_nonneg _) hinr))
              exact compL.contDiff.comp ((hu_props θ hθ).1.iteratedFDeriv_right (m := (∞ : WithTop ℕ∞)) (by simp))
            have hcd_a : ∀ j : ℕ, ContDiff ℝ (∞ : WithTop ℕ∞)
                (fun p : ℝ × Space 3 => iteratedDeriv j (fun r => iteratedFDeriv ℝ b (u_th θ r) p.2) p.1) := by
              intro j
              induction j with
              | zero => simpa [iteratedDeriv_zero] using hcd_b
              | succ n ih =>
                have hrew : (fun p : ℝ × Space 3 => iteratedDeriv (n + 1) (fun r => iteratedFDeriv ℝ b (u_th θ r) p.2) p.1) =
                    fun p => fderiv ℝ (fun q : ℝ × Space 3 => iteratedDeriv n (fun r => iteratedFDeriv ℝ b (u_th θ r) q.2) q.1) p
                      ((1 : ℝ), (0 : Space 3)) := by
                  funext p; rw [iteratedDeriv_succ]
                  have hpath : HasDerivAt (fun r : ℝ => (r, p.2)) ((1 : ℝ), (0 : Space 3)) p.1 :=
                    (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
                  exact ((ih.differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt p.1 hpath).deriv
                rw [hrew]
                exact (ContinuousLinearMap.apply ℝ _ ((1 : ℝ), (0 : Space 3))).contDiff.comp
                  (ih.fderiv_right (m := (∞ : WithTop ℕ∞)) (by simp))
            exact ((hcd_a a).continuous.comp (continuous_const.prodMk continuous_id)).norm.pow 2
          have hf_supp : ∀ u ∈ unitSphere 3, 2 / A < ‖u - θ‖ → f_sph u = 0 := by
            intro u _ hgt
            have hopen_u : IsOpen {x : Space 3 | 2 / A < ‖x - θ‖} :=
              isOpen_lt continuous_const (continuous_id.sub continuous_const).norm
            have hEv_r : ∀ r : ℝ, u_th θ r =ᶠ[nhds u] fun _ => (0 : ℂ) := fun r => by
              filter_upwards [hopen_u.mem_nhds hgt] with x hx
              exact (hu_props θ hθ).2 r x fun hok => by linarith [hok.2, hx]
            have hzero_f : (fun r : ℝ => iteratedFDeriv ℝ b (u_th θ r) u) = fun _ => 0 := by
              funext r; rw [((hEv_r r).iteratedFDeriv ℝ b).eq_of_nhds]
              cases b with
              | zero => ext v; simp
              | succ b' => rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero b')]; rfl
            dsimp [f_sph]; rw [hzero_f]
            cases a with
            | zero => simp
            | succ a' => simp [iteratedDeriv_const]
          rw [sphere_hemisphere_integral_real hArch hθ1 he1 he2 h12 h1θ h2θ hA hρ_pos f_sph hf_cont hf_supp]
          -- Bound integrand pointwise for every `w_pt : EuclideanSpace ℝ (Fin 2)`!
          have hint_L : Integrable (fun w_pt : EuclideanSpace ℝ (Fin 2) =>
              if ‖w_pt‖ < A * ρ / 2 then J_A A ρ w_pt * f_sph (ω_chart A ρ θ (e₁ θ) (e₂ θ) w_pt) else 0) volume := by
            have hball_meas : MeasurableSet (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (A * ρ / 2)) :=
              Metric.isOpen_ball.measurableSet
            have hrew : (fun w_pt : EuclideanSpace ℝ (Fin 2) =>
                if ‖w_pt‖ < A * ρ / 2 then J_A A ρ w_pt * f_sph (ω_chart A ρ θ (e₁ θ) (e₂ θ) w_pt) else 0) =
                (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (A * ρ / 2)).indicator
                  (fun w_pt => J_A A ρ w_pt * f_sph (ω_chart A ρ θ (e₁ θ) (e₂ θ) w_pt)) := by
              ext w_pt; simp [Set.indicator, Metric.mem_ball, dist_zero_right]
            rw [hrew, integrable_indicator_iff hball_meas]
            have hcont_c : ContinuousOn (fun w_pt : EuclideanSpace ℝ (Fin 2) =>
                J_A A ρ w_pt * f_sph (ω_chart A ρ θ (e₁ θ) (e₂ θ) w_pt))
                (Metric.closedBall 0 (A * ρ / 2)) := by
              have hrad_pos : ∀ w_pt ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (A * ρ / 2),
                  0 < 1 - ‖w_pt‖ ^ 2 / (A * ρ) ^ 2 := fun w_pt hw => by
                rw [Metric.mem_closedBall, dist_zero_right] at hw
                have hAρ : 0 < A * ρ := mul_pos hA_pos hρ_pos
                have h1 : ‖w_pt‖ ^ 2 ≤ (A * ρ / 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hw 2
                have h2 : ‖w_pt‖ ^ 2 / (A * ρ) ^ 2 ≤ 1 / 4 := by
                  rw [div_le_iff₀ (sq_pos_of_pos hAρ)]; linarith [show (A * ρ / 2) ^ 2 = (1 / 4 : ℝ) * (A * ρ) ^ 2 by ring]
                linarith
              have hJ_c : ContinuousOn (fun w_pt : EuclideanSpace ℝ (Fin 2) => J_A A ρ w_pt)
                  (Metric.closedBall 0 (A * ρ / 2)) :=
                continuousOn_const.mul ((continuousOn_const.sub ((continuous_norm.pow 2).continuousOn.div_const _)).rpow_const
                  fun w_pt hw => Or.inl (hrad_pos w_pt hw).ne')
              have hom_c : ContinuousOn (fun w_pt : EuclideanSpace ℝ (Fin 2) => ω_chart A ρ θ (e₁ θ) (e₂ θ) w_pt)
                  (Metric.closedBall 0 (A * ρ / 2)) :=
                ((Real.continuous_sqrt.comp_continuousOn (continuousOn_const.sub ((continuous_norm.pow 2).continuousOn.div_const _))).smul
                  continuousOn_const).add
                  ((((PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0).continuousOn.smul continuousOn_const).add
                    ((PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1).continuousOn.smul continuousOn_const)).const_smul (A * ρ)⁻¹)
              exact hJ_c.mul (hf_cont.comp_continuousOn hom_c)
            exact (hcont_c.integrableOn_compact (isCompact_closedBall _ _)).mono_set Metric.ball_subset_closedBall
          have hint_R : Integrable (fun w_pt : EuclideanSpace ℝ (Fin 2) =>
              ∑ k ∈ Finset.range (N + 1), ‖iteratedFDeriv ℝ k (w θ) (toL3 ![ρ, w_pt 0, w_pt 1])‖ ^ 2) volume := by
            refine integrable_finset_sum' _ fun k _ => ?_
            have hmap_cont : Continuous (fun w_pt : EuclideanSpace ℝ (Fin 2) => toL3 ![ρ, w_pt 0, w_pt 1]) :=
              (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
                fin_cases i
                · exact continuous_const
                · exact PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0
                · exact PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1)
            have hc : Continuous (fun w_pt : EuclideanSpace ℝ (Fin 2) =>
                ‖iteratedFDeriv ℝ k (w θ) (toL3 ![ρ, w_pt 0, w_pt 1])‖ ^ 2) :=
              ((((hw_cd θ hθ).continuous_iteratedFDeriv (by simp)).comp hmap_cont).norm).pow 2
            obtain ⟨R_cs, hR_cs⟩ := ((hw_cs θ hθ).iteratedFDeriv (𝕜 := ℝ) k).isCompact.isBounded.subset_closedBall (0 : Space 3)
            have hcs : HasCompactSupport (fun w_pt : EuclideanSpace ℝ (Fin 2) =>
                ‖iteratedFDeriv ℝ k (w θ) (toL3 ![ρ, w_pt 0, w_pt 1])‖ ^ 2) := by
              refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) (max R_cs 0)) fun w_pt hw => ?_
              simp only [Function.mem_support, ne_eq] at hw
              have hne : iteratedFDeriv ℝ k (w θ) (toL3 ![ρ, w_pt 0, w_pt 1]) ≠ 0 := fun h0 => hw (by rw [h0]; simp)
              have hmem : toL3 ![ρ, w_pt 0, w_pt 1] ∈ Metric.closedBall (0 : Space 3) R_cs :=
                hR_cs (subset_tsupport _ hne)
              rw [Metric.mem_closedBall, dist_zero_right] at hmem ⊢
              have hsq : ‖w_pt‖ ^ 2 ≤ ‖toL3 ![ρ, w_pt 0, w_pt 1]‖ ^ 2 := by
                rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_three]
                simp only [Real.norm_eq_abs, sq_abs]
                change w_pt 0 ^ 2 + w_pt 1 ^ 2 ≤ ρ ^ 2 + w_pt 0 ^ 2 + w_pt 1 ^ 2
                linarith [sq_nonneg ρ]
              exact (le_of_sq_le_sq hsq (norm_nonneg _)).trans (hmem.trans (le_max_left _ _))
            exact hc.integrable_of_hasCompactSupport hcs
          have hpt_w : ∀ w_pt : EuclideanSpace ℝ (Fin 2),
              A ^ (-(2 * b : ℤ)) * (if ‖w_pt‖ < A * ρ / 2 then J_A A ρ w_pt * f_sph (ω_chart A ρ θ (e₁ θ) (e₂ θ) w_pt) else 0) ≤
                J_max * C_u ^ 2 * (N + 1 : ℝ) * (1 + H / A ^ 2) ^ (4 * J') *
                  ∑ k ∈ Finset.range (N + 1), ‖iteratedFDeriv ℝ k (w θ) (toL3 ![ρ, w_pt 0, w_pt 1])‖ ^ 2 := by
            intro w_pt
            by_cases hw : ‖w_pt‖ < A * ρ / 2
            · rw [if_pos hw]
              let ξ := toL3 ![ρ, w_pt 0, w_pt 1]
              have hξ0 : ξ 0 = ρ := rfl
              have hcw : chartW ξ = w_pt := by ext i; fin_cases i <;> rfl
              have hdom_w : (ξ 1 ^ 2 + ξ 2 ^ 2) / (A * ξ 0) ^ 2 ≤ 1 / 4 := by
                have hAρ : 0 < A * ρ := mul_pos hA_pos hρ_pos
                have h1 : ‖w_pt‖ ^ 2 < (A * ρ / 2) ^ 2 := pow_lt_pow_left₀ hw (norm_nonneg _) two_ne_zero
                have hwsq : ξ 1 ^ 2 + ξ 2 ^ 2 = ‖w_pt‖ ^ 2 := by
                  rw [← hcw, chartW_norm_sq]
                rw [hξ0, hwsq, div_le_iff₀ (sq_pos_of_pos hAρ)]
                linarith [show (A * ρ / 2) ^ 2 = (1 / 4 : ℝ) * (A * ρ) ^ 2 by ring]
              have hJ_le : J_A A ρ w_pt ≤ J_max := by
                unfold J_A
                have hrad : 3 / 4 ≤ 1 - ‖w_pt‖ ^ 2 / (A * ρ) ^ 2 := by
                  have h1 : ‖w_pt‖ ^ 2 = ξ 1 ^ 2 + ξ 2 ^ 2 := by rw [← hcw, chartW_norm_sq]
                  rw [hξ0] at hdom_w; rw [h1]; linarith
                have hρ_inv : ρ ^ (-2 : ℤ) ≤ 9 / c₀ ^ 2 := by
                  rw [zpow_neg, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast]
                  have h1 : (c₀ / 3) ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ (by positivity) hρ.1 2
                  have h2 := inv_anti₀ (by positivity : 0 < (c₀ / 3) ^ 2) h1
                  rw [div_pow, inv_div] at h2; linarith [show (3 : ℝ) ^ 2 = 9 by norm_num]
                have hrad_inv : (1 - ‖w_pt‖ ^ 2 / (A * ρ) ^ 2) ^ (-(1 / 2 : ℝ)) ≤ 2 := by
                  rw [Real.rpow_neg (by linarith), ← Real.sqrt_eq_rpow]
                  have hsq : (1 / 2 : ℝ) ≤ Real.sqrt (1 - ‖w_pt‖ ^ 2 / (A * ρ) ^ 2) := by
                    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
                    exact Real.sqrt_le_sqrt (by linarith)
                  have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) hsq
                  norm_num at hinv; exact hinv
                calc ρ ^ (-2 : ℤ) * (1 - ‖w_pt‖ ^ 2 / (A * ρ) ^ 2) ^ (-(1 / 2 : ℝ))
                    ≤ (9 / c₀ ^ 2) * 2 := mul_le_mul hρ_inv hrad_inv (Real.rpow_nonneg (by linarith) _) (by positivity)
                  _ = J_max := by dsimp [J_max]; ring
              have hom_sph : ω_chart A ρ θ (e₁ θ) (e₂ θ) w_pt ∈ unitSphere 3 := by
                have h := chartOmega_mem_sphere A hA_pos θ (e₁ θ) (e₂ θ) he1 he2 hθ1 h12 h1θ h2θ ξ hρ_pos (by linarith)
                simpa [chartOmega, hξ0, hcw] using h
              have hcancel : chartXi A (e₁ θ) (e₂ θ) ρ (ω_chart A ρ θ (e₁ θ) (e₂ θ) w_pt) = ξ := by
                have h := chartXi_chartOmega_cancel A hA_pos θ (e₁ θ) (e₂ θ) he1 he2 hθ1 h12 h1θ h2θ ξ hρ_pos
                simpa [chartOmega, hξ0, hcw] using h
              have hud := hUderiv H A P P_star θ (e₁ θ) (e₂ θ) (lam θ) (w θ) hH hA hPdist he1 he2 hθ1 h12 h1θ h2θ
                (hlam_cd θ hθ) (hlam_supp θ hθ) (fun j hj u' hu' => hlam_deriv j hj θ hθ u' hu')
                (hw_cd θ hθ) (hw_supp θ hθ) a b hab ρ (ω_chart A ρ θ (e₁ θ) (e₂ θ) w_pt) hom_sph
              rw [hcancel] at hud
              have hhud_sq : A ^ (-(2 * b : ℤ)) * f_sph (ω_chart A ρ θ (e₁ θ) (e₂ θ) w_pt) ≤
                  C_u ^ 2 * (N + 1 : ℝ) * (1 + H / A ^ 2) ^ (4 * J') *
                    ∑ k ∈ Finset.range (N + 1), ‖iteratedFDeriv ℝ k (w θ) ξ‖ ^ 2 := by
                have hL_eq : A ^ (-(2 * b : ℤ)) * f_sph (ω_chart A ρ θ (e₁ θ) (e₂ θ) w_pt) =
                    (A ^ (-(b : ℤ)) * ‖iteratedDeriv a (fun r => iteratedFDeriv ℝ b (u_th θ r) (ω_chart A ρ θ (e₁ θ) (e₂ θ) w_pt)) ρ‖) ^ 2 := by
                  dsimp [f_sph]; rw [mul_pow, ← zpow_natCast (A ^ (-(b : ℤ))) 2, ← zpow_mul]; congr 2; ring
                rw [hL_eq]
                have hrhs_nn : 0 ≤ C_u * (1 + H / A ^ 2) ^ (a + b) * ∑ k ∈ Finset.range (a + b + 1), ‖iteratedFDeriv ℝ k (w θ) ξ‖ :=
                  mul_nonneg (mul_nonneg (by linarith) (pow_nonneg (by linarith) _)) (Finset.sum_nonneg fun _ _ => norm_nonneg _)
                have hlo_hud : -(C_u * (1 + H / A ^ 2) ^ (a + b) * ∑ k ∈ Finset.range (a + b + 1), ‖iteratedFDeriv ℝ k (w θ) ξ‖) ≤
                    A ^ (-(b : ℤ)) * ‖iteratedDeriv a (fun r => iteratedFDeriv ℝ b (u_th θ r) (ω_chart A ρ θ (e₁ θ) (e₂ θ) w_pt)) ρ‖ := by
                  have hnn_L : 0 ≤ A ^ (-(b : ℤ)) * ‖iteratedDeriv a (fun r => iteratedFDeriv ℝ b (u_th θ r) (ω_chart A ρ θ (e₁ θ) (e₂ θ) w_pt)) ρ‖ :=
                    mul_nonneg (zpow_nonneg hA_pos.le _) (norm_nonneg _)
                  linarith
                have h1 := sq_le_sq' hlo_hud hud
                rw [mul_pow (C_u * (1 + H / A ^ 2) ^ (a + b)), mul_pow C_u] at h1
                have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.range (a + b + 1)) (f := fun k => ‖iteratedFDeriv ℝ k (w θ) ξ‖)
                rw [Finset.card_range] at hcs
                have hsub : ∑ k ∈ Finset.range (a + b + 1), ‖iteratedFDeriv ℝ k (w θ) ξ‖ ^ 2 ≤
                    ∑ k ∈ Finset.range (N + 1), ‖iteratedFDeriv ℝ k (w θ) ξ‖ ^ 2 :=
                  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun _ _ _ => sq_nonneg _
                have habN : ((a + b + 1 : ℕ) : ℝ) ≤ (N + 1 : ℝ) := by exact_mod_cast (by omega : a + b + 1 ≤ N + 1)
                have hpow_HA : ((1 + H / A ^ 2) ^ (a + b)) ^ 2 ≤ (1 + H / A ^ 2) ^ (4 * J') := by
                  rw [← pow_mul]; exact pow_le_pow_right₀ (by linarith) (by omega)
                calc _ ≤ (C_u ^ 2 * (1 + H / A ^ 2) ^ (4 * J')) * ((N + 1 : ℝ) * ∑ k ∈ Finset.range (N + 1), ‖iteratedFDeriv ℝ k (w θ) ξ‖ ^ 2) :=
                      h1.trans (mul_le_mul (mul_le_mul_of_nonneg_left hpow_HA (sq_nonneg _))
                        (hcs.trans (mul_le_mul habN hsub (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)))
                        (sq_nonneg _) (by positivity))
                  _ = C_u ^ 2 * (N + 1 : ℝ) * (1 + H / A ^ 2) ^ (4 * J') * ∑ k ∈ Finset.range (N + 1), ‖iteratedFDeriv ℝ k (w θ) ξ‖ ^ 2 := by ring
              have hJ_nn : 0 ≤ J_A A ρ w_pt := by
                unfold J_A
                have h1 : ‖w_pt‖ ^ 2 = ξ 1 ^ 2 + ξ 2 ^ 2 := by rw [← hcw, chartW_norm_sq]
                rw [hξ0] at hdom_w
                exact mul_nonneg (zpow_nonneg hρ_pos.le _) (Real.rpow_nonneg (by rw [h1]; linarith) _)
              calc A ^ (-(2 * b : ℤ)) * (J_A A ρ w_pt * f_sph (ω_chart A ρ θ (e₁ θ) (e₂ θ) w_pt))
                  = J_A A ρ w_pt * (A ^ (-(2 * b : ℤ)) * f_sph (ω_chart A ρ θ (e₁ θ) (e₂ θ) w_pt)) := by ring
                _ ≤ J_max * (C_u ^ 2 * (N + 1 : ℝ) * (1 + H / A ^ 2) ^ (4 * J') *
                      ∑ k ∈ Finset.range (N + 1), ‖iteratedFDeriv ℝ k (w θ) ξ‖ ^ 2) :=
                    mul_le_mul hJ_le hhud_sq (mul_nonneg (zpow_nonneg hA_pos.le _) (sq_nonneg _)) (by dsimp [J_max]; positivity)
                _ = J_max * C_u ^ 2 * (N + 1 : ℝ) * (1 + H / A ^ 2) ^ (4 * J') *
                      ∑ k ∈ Finset.range (N + 1), ‖iteratedFDeriv ℝ k (w θ) ξ‖ ^ 2 := by ring
            · rw [if_neg hw, mul_zero]
              exact mul_nonneg (by dsimp [J_max]; positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
          calc A ^ (-(2 * b : ℤ)) * (A ^ (-2 : ℤ) * ∫ w_pt : EuclideanSpace ℝ (Fin 2),
                  if ‖w_pt‖ < A * ρ / 2 then J_A A ρ w_pt * f_sph (ω_chart A ρ θ (e₁ θ) (e₂ θ) w_pt) else 0)
              = A ^ (-2 : ℤ) * ∫ w_pt : EuclideanSpace ℝ (Fin 2),
                  A ^ (-(2 * b : ℤ)) * (if ‖w_pt‖ < A * ρ / 2 then J_A A ρ w_pt * f_sph (ω_chart A ρ θ (e₁ θ) (e₂ θ) w_pt) else 0) := by
                rw [integral_const_mul]; ring
            _ ≤ A ^ (-2 : ℤ) * ∫ w_pt : EuclideanSpace ℝ (Fin 2),
                  (J_max * C_u ^ 2 * (N + 1 : ℝ) * (1 + H / A ^ 2) ^ (4 * J')) *
                    ∑ k ∈ Finset.range (N + 1), ‖iteratedFDeriv ℝ k (w θ) (toL3 ![ρ, w_pt 0, w_pt 1])‖ ^ 2 :=
                mul_le_mul_of_nonneg_left (integral_mono (hint_L.const_mul _) (hint_R.const_mul _) hpt_w)
                  (zpow_nonneg hA_pos.le _)
            _ = J_max * C_u ^ 2 * (N + 1 : ℝ) * (1 + H / A ^ 2) ^ (4 * J') * A ^ (-2 : ℤ) *
                  ∫ w_pt : EuclideanSpace ℝ (Fin 2),
                    ∑ k ∈ Finset.range (N + 1), ‖iteratedFDeriv ℝ k (w θ) (toL3 ![ρ, w_pt 0, w_pt 1])‖ ^ 2 := by
                rw [integral_const_mul]; ring
        · -- `ρ ∉ [c₀/3, 2 C₀ + 1]`: `u_th θ` vanishes on an open neighborhood of `ρ`, so LHS = 0 ≤ RHS!
          have hopen : IsOpen ((Icc (c₀ / 3) (2 * C₀ + 1))ᶜ) := isClosed_Icc.isOpen_compl
          have hzero_sph : ∀ ω_sph : Metric.sphere (0 : Space 3) 1,
              ‖iteratedDeriv a (fun r => iteratedFDeriv ℝ b (u_th θ r) (ω_sph : Space 3)) ρ‖ ^ 2 = 0 := by
            intro ω_sph
            have hEv : (fun r => iteratedFDeriv ℝ b (u_th θ r) (ω_sph : Space 3)) =ᶠ[nhds ρ] fun _ => 0 := by
              filter_upwards [hopen.mem_nhds hρ] with r hr
              have hr0 : u_th θ r = fun _ => (0 : ℂ) := funext fun y => (hu_props θ hθ).2 r y fun h1 => hr h1.1
              rw [hr0]
              cases b with
              | zero => ext v; simp
              | succ b' => rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero b')]; rfl
            rw [(hEv.iteratedDeriv a).eq_of_nhds]
            cases a with
            | zero => simp
            | succ a' => simp [iteratedDeriv_const]
          simp_rw [hzero_sph]; simp only [integral_zero, mul_zero]
          refine mul_nonneg (by dsimp [J_max]; positivity) ?_
          exact integral_nonneg fun w_pt => Finset.sum_nonneg fun k _ => sq_nonneg _
      have hint_u_rho := (integrable_mixed_deriv_sq_on_sphere c₀ C₀ hc₀ hc₀C₀ (u_th θ)
        (hu_props θ hθ).1 (hu_supp4 θ hθ) a b).2
      have hint_w_all : Integrable (fun ξ : Space 3 => ∑ k ∈ Finset.range (N + 1), ‖iteratedFDeriv ℝ k (w θ) ξ‖ ^ 2) volume :=
        integrable_finset_sum' _ fun k _ =>
          ((continuous_pow 2).comp ((hw_cd θ hθ).continuous_iteratedFDeriv (by simp)).norm).integrable_of_hasCompactSupport
            (((hw_cs θ hθ).iteratedFDeriv (𝕜 := ℝ) k).norm.comp_left (g := fun x : ℝ => x ^ 2) (by norm_num))
      have hint_w_rho : Integrable (fun ρ : ℝ => ∫ w_pt : EuclideanSpace ℝ (Fin 2),
          ∑ k ∈ Finset.range (N + 1), ‖iteratedFDeriv ℝ k (w θ) (toL3 ![ρ, w_pt 0, w_pt 1])‖ ^ 2) volume := by
        let e3 : (Fin 3 → ℝ) ≃ᵐ ℝ × (Fin 2 → ℝ) := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0
        let e_to3 : (Fin 3 → ℝ) ≃ᵐ Space 3 := (PiLp.homeomorph 2 (fun _ : Fin 3 => ℝ)).symm.toMeasurableEquiv
        let e_to2 : (Fin 2 → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin 2) := (PiLp.homeomorph 2 (fun _ : Fin 2 => ℝ)).symm.toMeasurableEquiv
        let Φ : ℝ × EuclideanSpace ℝ (Fin 2) ≃ᵐ Space 3 :=
          ((MeasurableEquiv.refl ℝ).prodCongr e_to2.symm).trans (e3.symm.trans e_to3)
        have hmp_Φ : MeasurePreserving Φ (volume.prod volume) volume :=
          ((MeasurePreserving.id volume).prod (PiLp.volume_preserving_toLp (Fin 2)).symm).trans
            ((MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm.trans
              (PiLp.volume_preserving_toLp (Fin 3)))
        have hp := (hmp_Φ.integrable_comp_emb Φ.measurableEmbedding).2 hint_w_all
        exact hp.integral_prod_left.congr (Filter.Eventually.of_forall fun ρ =>
          integral_congr_ae (Filter.Eventually.of_forall fun w_pt => by
            dsimp only [Function.comp_def]
            have : Φ (ρ, w_pt) = toL3 ![ρ, w_pt 0, w_pt 1] := by ext i; fin_cases i <;> rfl
            rw [this]))
      calc A ^ (-(2 * b : ℤ)) * ∫ ρ : ℝ, ∫ ω_sph : Metric.sphere (0 : Space 3) 1,
              ‖iteratedDeriv a (fun r => iteratedFDeriv ℝ b (u_th θ r) (ω_sph : Space 3)) ρ‖ ^ 2
                ∂(volume : Measure (Space 3)).toSphere
          = ∫ ρ : ℝ, A ^ (-(2 * b : ℤ)) * ∫ ω_sph : Metric.sphere (0 : Space 3) 1,
              ‖iteratedDeriv a (fun r => iteratedFDeriv ℝ b (u_th θ r) (ω_sph : Space 3)) ρ‖ ^ 2
                ∂(volume : Measure (Space 3)).toSphere := (integral_const_mul _ _).symm
        _ ≤ ∫ ρ : ℝ, (J_max * C_u ^ 2 * (N + 1 : ℝ) * (1 + H / A ^ 2) ^ (4 * J') * A ^ (-2 : ℤ)) *
              ∫ w_pt : EuclideanSpace ℝ (Fin 2),
                ∑ k ∈ Finset.range (N + 1), ‖iteratedFDeriv ℝ k (w θ) (toL3 ![ρ, w_pt 0, w_pt 1])‖ ^ 2 :=
            integral_mono (hint_u_rho.const_mul _) (hint_w_rho.const_mul _) hrho_le
        _ = (J_max * C_u ^ 2 * (N + 1 : ℝ) * (1 + H / A ^ 2) ^ (4 * J') * A ^ (-2 : ℤ)) *
              ∫ ξ : Space 3, ∑ k ∈ Finset.range (N + 1), ‖iteratedFDeriv ℝ k (w θ) ξ‖ ^ 2 := by
            rw [integral_const_mul, ← integral_space3_eq_iterated_chartW _ hint_w_all]
        _ = J_max * C_u ^ 2 * (N + 1 : ℝ) * (1 + H / A ^ 2) ^ (4 * J') * A ^ (-2 : ℤ) *
              ∑ k ∈ Finset.range (N + 1), ∫ ξ : Space 3, ‖iteratedFDeriv ℝ k (w θ) ξ‖ ^ 2 := by
            congr 1
            exact integral_finset_sum' _ fun k _ =>
              ((continuous_pow 2).comp ((hw_cd θ hθ).continuous_iteratedFDeriv (by simp)).norm).integrable_of_hasCompactSupport
                (((hw_cs θ hθ).iteratedFDeriv (𝕜 := ℝ) k).norm.comp_left (g := fun x : ℝ => x ^ 2) (by norm_num))
    -- Combine `hpt_cs` and `hsingle_th`!
    have hint_h := integrable_mixed_deriv_sq_on_sphere c₀ C₀ hc₀ hc₀C₀ h_new hh_cd hh_supp4 a b
    have hint_u := fun θ hθ => integrable_mixed_deriv_sq_on_sphere c₀ C₀ hc₀ hc₀C₀ (u_th θ)
      (hu_props θ hθ).1 (hu_supp4 θ hθ) a b
    calc A ^ (-(2 * b : ℤ)) * ∫ ρ : ℝ, ∫ ω_sph : Metric.sphere (0 : Space 3) 1,
            ‖iteratedDeriv a (fun r => iteratedFDeriv ℝ b (h_new r) (ω_sph : Space 3)) ρ‖ ^ 2
              ∂(volume : Measure (Space 3)).toSphere
        = ∫ ρ : ℝ, ∫ ω_sph : Metric.sphere (0 : Space 3) 1,
            A ^ (-(2 * b : ℤ)) * ‖iteratedDeriv a (fun r => iteratedFDeriv ℝ b (h_new r) (ω_sph : Space 3)) ρ‖ ^ 2
              ∂(volume : Measure (Space 3)).toSphere := by
          rw [← integral_const_mul]
          refine integral_congr_ae (Filter.Eventually.of_forall fun ρ => (integral_const_mul _ _).symm)
      _ ≤ ∫ ρ : ℝ, K_ov * ∑ θ ∈ Θ, A ^ (-(2 * b : ℤ)) * ∫ ω_sph : Metric.sphere (0 : Space 3) 1,
            ‖iteratedDeriv a (fun r => iteratedFDeriv ℝ b (u_th θ r) (ω_sph : Space 3)) ρ‖ ^ 2
              ∂(volume : Measure (Space 3)).toSphere := by
          have hL_int : Integrable (fun ρ : ℝ => ∫ ω_sph : Metric.sphere (0 : Space 3) 1,
              A ^ (-(2 * b : ℤ)) * ‖iteratedDeriv a (fun r => iteratedFDeriv ℝ b (h_new r) (ω_sph : Space 3)) ρ‖ ^ 2
                ∂(volume : Measure (Space 3)).toSphere) volume := by
            have hrew : (fun ρ : ℝ => ∫ ω_sph : Metric.sphere (0 : Space 3) 1,
                A ^ (-(2 * b : ℤ)) * ‖iteratedDeriv a (fun r => iteratedFDeriv ℝ b (h_new r) (ω_sph : Space 3)) ρ‖ ^ 2
                  ∂(volume : Measure (Space 3)).toSphere) =
                fun ρ => A ^ (-(2 * b : ℤ)) * ∫ ω_sph : Metric.sphere (0 : Space 3) 1,
                  ‖iteratedDeriv a (fun r => iteratedFDeriv ℝ b (h_new r) (ω_sph : Space 3)) ρ‖ ^ 2
                    ∂(volume : Measure (Space 3)).toSphere := funext fun ρ => integral_const_mul _ _
            rw [hrew]; exact hint_h.2.const_mul _
          have hR_int : Integrable (fun ρ : ℝ => K_ov * ∑ θ ∈ Θ, A ^ (-(2 * b : ℤ)) *
              ∫ ω_sph : Metric.sphere (0 : Space 3) 1,
                ‖iteratedDeriv a (fun r => iteratedFDeriv ℝ b (u_th θ r) (ω_sph : Space 3)) ρ‖ ^ 2
                  ∂(volume : Measure (Space 3)).toSphere) volume :=
            (integrable_finset_sum' _ fun θ hθ => (hint_u θ hθ).2.const_mul _).const_mul _
          refine integral_mono hL_int hR_int fun ρ => ?_
          have h1 : K_ov * ∑ θ ∈ Θ, A ^ (-(2 * b : ℤ)) * ∫ ω_sph : Metric.sphere (0 : Space 3) 1,
              ‖iteratedDeriv a (fun r => iteratedFDeriv ℝ b (u_th θ r) (ω_sph : Space 3)) ρ‖ ^ 2
                ∂(volume : Measure (Space 3)).toSphere =
              ∫ ω_sph : Metric.sphere (0 : Space 3) 1, K_ov * ∑ θ ∈ Θ, A ^ (-(2 * b : ℤ)) *
                ‖iteratedDeriv a (fun r => iteratedFDeriv ℝ b (u_th θ r) (ω_sph : Space 3)) ρ‖ ^ 2
                  ∂(volume : Measure (Space 3)).toSphere := by
            rw [integral_const_mul, integral_finset_sum' _ fun θ hθ => ((hint_u θ hθ).1 ρ).const_mul _]
            congr 1; refine Finset.sum_congr rfl fun θ _ => (integral_const_mul _ _).symm
          rw [h1]
          exact integral_mono ((hint_h.1 ρ).const_mul _)
            ((integrable_finset_sum' _ fun θ hθ => ((hint_u θ hθ).1 ρ).const_mul _).const_mul _)
            (hpt_cs ρ)
      _ = K_ov * ∑ θ ∈ Θ, A ^ (-(2 * b : ℤ)) * ∫ ρ : ℝ, ∫ ω_sph : Metric.sphere (0 : Space 3) 1,
            ‖iteratedDeriv a (fun r => iteratedFDeriv ℝ b (u_th θ r) (ω_sph : Space 3)) ρ‖ ^ 2
              ∂(volume : Measure (Space 3)).toSphere := by
          rw [integral_const_mul, integral_finset_sum' _ fun θ hθ => (hint_u θ hθ).2.const_mul _]
          congr 1; refine Finset.sum_congr rfl fun θ _ => integral_const_mul _ _
      _ ≤ K_ov * ∑ θ ∈ Θ, (J_max * C_u ^ 2 * (N + 1 : ℝ) * (1 + H / A ^ 2) ^ (4 * J') * A ^ (-2 : ℤ) *
            ∑ k ∈ Finset.range (N + 1), ∫ ξ : Space 3, ‖iteratedFDeriv ℝ k (w θ) ξ‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hsingle_th) (by dsimp [K_ov]; positivity)
      _ = K_ov * J_max * C_u ^ 2 * (N + 1 : ℝ) * (1 + H / A ^ 2) ^ (4 * J') * A ^ (-2 : ℤ) *
            ∑ θ ∈ Θ, ∑ k ∈ Finset.range (N + 1), ∫ ξ : Space 3, ‖iteratedFDeriv ℝ k (w θ) ξ‖ ^ 2 := by
          rw [← Finset.mul_sum]; ring
  -- Sum `hab_bound` over `a ∈ range (N + 1)` and `b ∈ range (N + 1 - a)`!
  unfold S_norm_sq
  let S_w : ℝ := ∑ θ ∈ Θ, ∑ k ∈ Finset.range (N + 1), ∫ ξ : Space 3, ‖iteratedFDeriv ℝ k (w θ) ξ‖ ^ 2
  have hSw_nn : 0 ≤ S_w := Finset.sum_nonneg fun θ _ => Finset.sum_nonneg fun k _ => integral_nonneg fun _ => sq_nonneg _
  let B_ab : ℝ := K_ov * J_max * C_u ^ 2 * (N + 1 : ℝ) * (1 + H / A ^ 2) ^ (4 * J') * A ^ (-2 : ℤ) * S_w
  have hBab_nn : 0 ≤ B_ab := by dsimp [B_ab, K_ov, J_max]; positivity
  calc ∑ a ∈ Finset.range (N + 1), ∑ b ∈ Finset.range (N + 1 - a),
          A ^ (-(2 * b : ℤ)) * ∫ ρ : ℝ, ∫ ω_sph : Metric.sphere (0 : Space 3) 1,
            ‖iteratedDeriv a (fun r => iteratedFDeriv ℝ b (h_new r) (ω_sph : Space 3)) ρ‖ ^ 2
              ∂(volume : Measure (Space 3)).toSphere
      ≤ ∑ a ∈ Finset.range (N + 1), ∑ _b ∈ Finset.range (N + 1 - a), B_ab :=
        Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb => hab_bound a ha b hb
    _ ≤ ∑ _a ∈ Finset.range (N + 1), ((N + 1 : ℝ) * B_ab) := by
        refine Finset.sum_le_sum fun a _ => ?_
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : N + 1 - a ≤ N + 1)) hBab_nn
    _ = ((N + 1 : ℝ) ^ 2 * (K_ov * J_max * C_u ^ 2 * (N + 1 : ℝ))) *
          ((1 + H / A ^ 2) ^ (4 * J') * A ^ (-2 : ℤ) * S_w) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; dsimp [B_ab]; ring
    _ ≤ C_back * ((1 + H / A ^ 2) ^ (4 * J') * A ^ (-2 : ℤ) * S_w) := by
        have h1 : (N + 1 : ℝ) ^ 2 * (K_ov * J_max * C_u ^ 2 * (N + 1 : ℝ)) ≤ C_back := by dsimp [C_back]; linarith
        exact mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = C_back * (1 + H / A ^ 2) ^ (4 * J') * A ^ (-2 : ℤ) * S_w := by ring

/-! ### 6. Block 4: `L²` Orthogonality (`parent_step_L2_orthog`) & `parent_cube_deletion_step` -/

lemma fourierInv_phase_mul_eq (b : Space 3 → ℝ) (β : Space 3) (v w : Space 3 → ℂ)
    (hw_inv : ∀ y : Space 3, 𝓕⁻ w y = ((b (β + y) : ℝ) : ℂ) * 𝓕⁻ v y) (u : Space 3) :
    𝓕⁻ (fun ξ : Space 3 => ePhase (-inner ℝ ξ β) * w ξ) u =
      ((b u : ℝ) : ℂ) * 𝓕⁻ v (u - β) := by
  rw [← Assembly3DProp63Op.invFourierTransform_eq_fourierInv_3d, invFourierTransform]
  have hrew : (fun ξ : Space 3 => ePhase (-inner ℝ ξ β) * w ξ * ePhase (inner ℝ u ξ)) =
      fun ξ => w ξ * ePhase (inner ℝ (u - β) ξ) := by
    ext ξ
    rw [mul_comm (ePhase (-inner ℝ ξ β)), mul_assoc, ← ePhase_add, inner_sub_left, real_inner_comm ξ β]
    congr 2; ring
  rw [hrew, ← invFourierTransform, Assembly3DProp63Op.invFourierTransform_eq_fourierInv_3d,
    hw_inv (u - β), add_sub_cancel]

lemma fourierInv_phase_mul_self (β : Space 3) (v : Space 3 → ℂ) (u : Space 3) :
    𝓕⁻ (fun ξ : Space 3 => ePhase (-inner ℝ ξ β) * v ξ) u = 𝓕⁻ v (u - β) := by
  rw [← Assembly3DProp63Op.invFourierTransform_eq_fourierInv_3d, invFourierTransform]
  have hrew : (fun ξ : Space 3 => ePhase (-inner ℝ ξ β) * v ξ * ePhase (inner ℝ u ξ)) =
      fun ξ => v ξ * ePhase (inner ℝ (u - β) ξ) := by
    ext ξ
    rw [mul_comm (ePhase (-inner ℝ ξ β)), mul_assoc, ← ePhase_add, inner_sub_left, real_inner_comm ξ β]
    congr 2; ring
  rw [hrew, ← invFourierTransform, Assembly3DProp63Op.invFourierTransform_eq_fourierInv_3d]

/-- Dominated-convergence cap bound for `sphere_hemisphere_integral_real` with sharp constant `1`. -/
lemma sphere_cap_integral_le_hemisphere
    (hArch : ∀ (e₁ e₂ ν : Space 3),
      ‖e₁‖ = 1 → ‖e₂‖ = 1 → ‖ν‖ = 1 →
      inner ℝ e₁ e₂ = 0 → inner ℝ e₁ ν = 0 → inner ℝ e₂ ν = 0 →
      ∀ (f : Space 3 → ℂ), Continuous f →
        (∫ ω_sph : Metric.sphere (0 : Space 3) 1, f (ω_sph : Space 3) ∂(volume : Measure (Space 3)).toSphere) =
        ∫ u in (-1 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi),
          f (u • ν + Real.sqrt (1 - u ^ 2) • (Real.cos φ • e₁ + Real.sin φ • e₂)))
    {θ e₁ e₂ : Space 3}
    (hθ : ‖θ‖ = 1) (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1)
    (h12 : inner ℝ e₁ e₂ = 0) (h1θ : inner ℝ e₁ θ = 0) (h2θ : inner ℝ e₂ θ = 0)
    {A ρ : ℝ} (hA : 20 ≤ A) (hρ : 0 < ρ)
    (F : Space 3 → ℝ) (hF_cont : Continuous F) (hF_nn : ∀ u, 0 ≤ F u)
    (G : EuclideanSpace ℝ (Fin 2) → ℝ) (hG_int : Integrable G volume) (hG_nn : ∀ w, 0 ≤ G w)
    (hmatch : ∀ w : EuclideanSpace ℝ (Fin 2), ‖w‖ < A * ρ / 2 → J_A A ρ w * F (ω_chart A ρ θ e₁ e₂ w) ≤ G w) :
    (∫ ω_sph : Metric.sphere (0 : Space 3) 1,
      (if ‖(ω_sph : Space 3) - θ‖ < 2 / A then F (ω_sph : Space 3) else 0)
        ∂(volume : Measure (Space 3)).toSphere) ≤
      A ^ (-2 : ℤ) * ∫ w : EuclideanSpace ℝ (Fin 2), G w := by
  have hA_pos : 0 < A := by linarith
  let χ : ℕ → Space 3 → ℝ := fun n u => min 1 (max 0 (((n : ℝ) + 1) * (2 / A - ‖u - θ‖)))
  have hχ_cont : ∀ n : ℕ, Continuous (χ n) := fun n =>
    continuous_const.min (continuous_const.max (continuous_const.mul
      (continuous_const.sub (continuous_id.sub continuous_const).norm)))
  have hχ_Icc : ∀ n u, 0 ≤ χ n u ∧ χ n u ≤ 1 := fun n u =>
    ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩
  have hχ_zero : ∀ n u, 2 / A ≤ ‖u - θ‖ → χ n u = 0 := fun n u hge => by
    dsimp [χ]
    have hle : ((n : ℝ) + 1) * (2 / A - ‖u - θ‖) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
    rw [max_eq_left hle]; norm_num
  have hstep_n : ∀ n : ℕ,
      (∫ ω_sph : Metric.sphere (0 : Space 3) 1, χ n (ω_sph : Space 3) * F (ω_sph : Space 3)
          ∂(volume : Measure (Space 3)).toSphere) ≤
        A ^ (-2 : ℤ) * ∫ w : EuclideanSpace ℝ (Fin 2), G w := by
    intro n
    rw [sphere_hemisphere_integral_real hArch hθ he₁ he₂ h12 h1θ h2θ hA hρ
      (fun u => χ n u * F u) ((hχ_cont n).mul hF_cont)
      (fun u _ hgt => by rw [hχ_zero n u hgt.le, zero_mul])]
    refine mul_le_mul_of_nonneg_left ?_ (zpow_nonneg hA_pos.le _)
    have hint_L : Integrable (fun w : EuclideanSpace ℝ (Fin 2) =>
        if ‖w‖ < A * ρ / 2 then J_A A ρ w * (χ n (ω_chart A ρ θ e₁ e₂ w) * F (ω_chart A ρ θ e₁ e₂ w)) else 0) volume := by
      have hball_meas : MeasurableSet (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (A * ρ / 2)) :=
        Metric.isOpen_ball.measurableSet
      have hrew : (fun w : EuclideanSpace ℝ (Fin 2) =>
          if ‖w‖ < A * ρ / 2 then J_A A ρ w * (χ n (ω_chart A ρ θ e₁ e₂ w) * F (ω_chart A ρ θ e₁ e₂ w)) else 0) =
          (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (A * ρ / 2)).indicator
            (fun w => J_A A ρ w * (χ n (ω_chart A ρ θ e₁ e₂ w) * F (ω_chart A ρ θ e₁ e₂ w))) := by
        ext w; simp [Set.indicator, Metric.mem_ball, dist_zero_right]
      rw [hrew, integrable_indicator_iff hball_meas]
      have hrad_pos : ∀ w ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (A * ρ / 2),
          0 < 1 - ‖w‖ ^ 2 / (A * ρ) ^ 2 := fun w hw => by
        rw [Metric.mem_closedBall, dist_zero_right] at hw
        have hAρ : 0 < A * ρ := mul_pos hA_pos hρ
        have h1 : ‖w‖ ^ 2 ≤ (A * ρ / 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hw 2
        have h2 : ‖w‖ ^ 2 / (A * ρ) ^ 2 ≤ 1 / 4 := by
          rw [div_le_iff₀ (sq_pos_of_pos hAρ)]; linarith [show (A * ρ / 2) ^ 2 = (1 / 4 : ℝ) * (A * ρ) ^ 2 by ring]
        linarith
      have hJ_c : ContinuousOn (fun w : EuclideanSpace ℝ (Fin 2) => J_A A ρ w) (Metric.closedBall 0 (A * ρ / 2)) :=
        continuousOn_const.mul ((continuousOn_const.sub ((continuous_norm.pow 2).continuousOn.div_const _)).rpow_const
          fun w hw => Or.inl (hrad_pos w hw).ne')
      have hom_c : ContinuousOn (fun w : EuclideanSpace ℝ (Fin 2) => ω_chart A ρ θ e₁ e₂ w) (Metric.closedBall 0 (A * ρ / 2)) :=
        ((Real.continuous_sqrt.comp_continuousOn (continuousOn_const.sub ((continuous_norm.pow 2).continuousOn.div_const _))).smul
          continuousOn_const).add
          ((((PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0).continuousOn.smul continuousOn_const).add
            ((PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1).continuousOn.smul continuousOn_const)).const_smul (A * ρ)⁻¹)
      exact ((hJ_c.mul (((hχ_cont n).mul hF_cont).comp_continuousOn hom_c)).integrableOn_compact
        (isCompact_closedBall _ _)).mono_set Metric.ball_subset_closedBall
    refine integral_mono hint_L hG_int fun w => ?_
    by_cases hw : ‖w‖ < A * ρ / 2
    · rw [if_pos hw]
      have hJ_nn : 0 ≤ J_A A ρ w := by
        unfold J_A
        have hAρ : 0 < A * ρ := mul_pos hA_pos hρ
        have h1 : ‖w‖ ^ 2 < (A * ρ / 2) ^ 2 := pow_lt_pow_left₀ hw (norm_nonneg _) two_ne_zero
        have h2 : ‖w‖ ^ 2 / (A * ρ) ^ 2 ≤ 1 / 4 := by
          rw [div_le_iff₀ (sq_pos_of_pos hAρ)]; linarith [show (A * ρ / 2) ^ 2 = (1 / 4 : ℝ) * (A * ρ) ^ 2 by ring]
        exact mul_nonneg (zpow_nonneg hρ.le _) (Real.rpow_nonneg (by linarith) _)
      calc J_A A ρ w * (χ n (ω_chart A ρ θ e₁ e₂ w) * F (ω_chart A ρ θ e₁ e₂ w))
          ≤ J_A A ρ w * (1 * F (ω_chart A ρ θ e₁ e₂ w)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hχ_Icc n _).2 (hF_nn _)) hJ_nn
        _ = J_A A ρ w * F (ω_chart A ρ θ e₁ e₂ w) := by ring
        _ ≤ G w := hmatch w hw
    · rw [if_neg hw]; exact hG_nn w
  have htend : Filter.Tendsto
      (fun n : ℕ => ∫ ω_sph : Metric.sphere (0 : Space 3) 1, χ n (ω_sph : Space 3) * F (ω_sph : Space 3)
        ∂(volume : Measure (Space 3)).toSphere) Filter.atTop
      (nhds (∫ ω_sph : Metric.sphere (0 : Space 3) 1,
        (if ‖(ω_sph : Space 3) - θ‖ < 2 / A then F (ω_sph : Space 3) else 0)
          ∂(volume : Measure (Space 3)).toSphere)) := by
    refine MeasureTheory.tendsto_integral_of_dominated_convergence
      (bound := fun ω_sph : Metric.sphere (0 : Space 3) 1 => F (ω_sph : Space 3)) ?_ ?_ ?_ ?_
    · exact fun n => (((hχ_cont n).mul hF_cont).comp continuous_subtypeVal).aestronglyMeasurable
    · exact (hF_cont.comp continuous_subtypeVal).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    · intro n
      refine Filter.Eventually.of_forall fun ω_sph => ?_
      rw [Real.norm_of_nonneg (mul_nonneg (hχ_Icc n _).1 (hF_nn _))]
      exact mul_le_of_le_one_left (hF_nn _) (hχ_Icc n _).2
    · refine Filter.Eventually.of_forall fun ω_sph => ?_
      by_cases hlt : ‖(ω_sph : Space 3) - θ‖ < 2 / A
      · rw [if_pos hlt]
        have hd_pos : 0 < 2 / A - ‖(ω_sph : Space 3) - θ‖ := by linarith
        obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 / A - ‖(ω_sph : Space 3) - θ‖)⁻¹
        refine tendsto_const_nhds.congr' (Filter.eventually_atTop.2 ⟨N₀, fun n hn => ?_⟩)
        have h1 : 1 ≤ ((n : ℝ) + 1) * (2 / A - ‖(ω_sph : Space 3) - θ‖) := by
          have hn' : (2 / A - ‖(ω_sph : Space 3) - θ‖)⁻¹ < (n : ℝ) + 1 := by
            have : (N₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
            linarith
          have := mul_le_mul_of_nonneg_right hn'.le hd_pos.le
          rwa [inv_mul_cancel₀ hd_pos.ne'] at this
        have hχ1 : χ n (ω_sph : Space 3) = 1 := by
          dsimp [χ]; rw [max_eq_right (by linarith), min_eq_left h1]
        dsimp only; rw [hχ1, one_mul]
      · rw [if_neg hlt]
        push Not at hlt
        refine tendsto_const_nhds.congr' (Filter.Eventually.of_forall fun n => ?_)
        dsimp only; rw [hχ_zero n _ hlt, zero_mul]
  exact le_of_tendsto htend (Filter.Eventually.of_forall hstep_n)

set_option maxHeartbeats 1200000 in
/-- **`L²` Orthogonality Across Children (`parent_step_L2_orthog`)**:
Bounds `‖∑_{P ∈ S_par} polarDensity P (h_new P)‖_{L²(𝕊² × ℝ)}²` by
`(1 + H⁻²) ∑_{c ∈ I_child} ‖∑_{P ∈ C_c} polarDensity P (h P)‖_{L²}²` plus the tiny tail/mollifier error. -/
lemma parent_step_L2_orthog
    {ι : Type*} [DecidableEq ι]
    (hArch : ∀ (e₁ e₂ ν : Space 3),
      ‖e₁‖ = 1 → ‖e₂‖ = 1 → ‖ν‖ = 1 →
      inner ℝ e₁ e₂ = 0 → inner ℝ e₁ ν = 0 → inner ℝ e₂ ν = 0 →
      ∀ (f : Space 3 → ℂ), Continuous f →
        (∫ ω_sph : Metric.sphere (0 : Space 3) 1, f (ω_sph : Space 3) ∂(volume : Measure (Space 3)).toSphere) =
        ∫ u in (-1 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi),
          f (u • ν + Real.sqrt (1 - u ^ 2) • (Real.cos φ • e₁ + Real.sin φ • e₂)))
    (c₀ C₀ : ℝ) (hc₀ : 0 < c₀) (hc₀C₀ : c₀ < C₀) (J' M : ℕ)
    {ζ : Space 3 → ℝ} (hζ_nn : ∀ u, 0 ≤ ζ u) (hζ_cd : ContDiff ℝ (∞ : WithTop ℕ∞) ζ)
    (hζ_int : Integrable ζ volume) (hζ_mass : (∫ u : Space 3, ζ u) = 1)
    {C_M : ℝ} (hC_M_pos : 0 < C_M)
    (hζ_tail_M : ∀ R : ℝ, 1 ≤ R → ∫ u in {u : Space 3 | R ≤ ‖u‖}, ζ u ≤ C_M * R ^ (-(M : ℤ)))
    (H A K : ℝ) (hH : 1 ≤ H) (hA : 20 ≤ A) (hK : 1 ≤ K)
    (P_star : Param 3) (S_par : Finset (Param 3)) (cOf : Param 3 → ι) (I_child : Finset ι)
    (hcOf_mem : ∀ P ∈ S_par, cOf P ∈ I_child)
    (Θ : Finset (Space 3)) (e₁ e₂ : Space 3 → Space 3) (lam : Space 3 → Space 3 → ℝ)
    (hΘ : IsMaximalSeparated (1 / A) Θ)
    (hFr : ∀ θ ∈ Θ, ‖e₁ θ‖ = 1 ∧ ‖e₂ θ‖ = 1 ∧
      inner ℝ (e₁ θ) (e₂ θ) = 0 ∧ inner ℝ (e₁ θ) θ = 0 ∧ inner ℝ (e₂ θ) θ = 0 ∧
      ∀ v : Space 3, v = (inner ℝ v (e₁ θ)) • e₁ θ + (inner ℝ v (e₂ θ)) • e₂ θ + (inner ℝ v θ) • θ)
    (hlam_cd : ∀ θ ∈ Θ, ContDiff ℝ (∞ : WithTop ℕ∞) (lam θ))
    (hlam_Icc : ∀ θ ∈ Θ, ∀ x : Space 3, 0 ≤ lam θ x ∧ lam θ x ≤ 1)
    (hlam_sq : ∀ u ∈ unitSphere 3, ∑ θ ∈ Θ, (lam θ u) ^ 2 = 1)
    (hlam_supp : ∀ θ ∈ Θ, ∀ x : Space 3, 2 / A ≤ ‖x - θ‖ → lam θ x = 0)
    (Ω : ι → Space 3 → Set (Space 3))
    (hΩ_meas : ∀ c θ, MeasurableSet (Ω c θ))
    (hΩ_win : ∀ θ ∈ Θ, ∀ z : Fin 3 → ℤ, ∃ c_win : ι,
      ∀ P ∈ S_par, cOf P ≠ c_win →
        (∀ i : Fin 3, ((z i : ℝ) - 1) * K ^ 2 ≤ chartBeta P P_star A θ (e₁ θ) (e₂ θ) i ∧
                      chartBeta P P_star A θ (e₁ θ) (e₂ θ) i ≤ ((z i : ℝ) + 2) * K ^ 2) →
        {x : Space 3 | ∀ i : Fin 3, ((z i : ℝ) - 1) * K ^ 2 ≤ x i ∧ x i ≤ ((z i : ℝ) + 2) * K ^ 2} ⊆
          Ω (cOf P) θ)
    (h : Param 3 → ℝ → Space 3 → ℂ)
    (hh_cd : ∀ P ∈ S_par, ContDiff ℝ (∞ : WithTop ℕ∞) (fun p : ℝ × Space 3 => h P p.1 p.2))
    (hh_supp : ∀ P ∈ S_par, ∀ ρ : ℝ, ρ ∉ Icc (c₀ / 2) (2 * C₀) → ∀ u : Space 3, h P ρ u = 0)
    (w : Param 3 → Space 3 → Space 3 → ℂ)
    (hw_cd : ∀ P ∈ S_par, ∀ θ ∈ Θ, ContDiff ℝ (∞ : WithTop ℕ∞) (w P θ))
    (hw_cs : ∀ P ∈ S_par, ∀ θ ∈ Θ, HasCompactSupport (w P θ))
    (hw_supp : ∀ P ∈ S_par, ∀ θ ∈ Θ, ∀ ξ : Space 3, ξ 0 ∉ Icc (c₀ / 3) (2 * C₀ + 1) → w P θ ξ = 0)
    (hw_inv : ∀ P ∈ S_par, ∀ θ ∈ Θ, ∀ y : Space 3,
      𝓕⁻ (w P θ) y =
        ((bOmega ζ K (Ω (cOf P) θ) (chartBeta P P_star A θ (e₁ θ) (e₂ θ) + y) : ℝ) : ℂ) *
          𝓕⁻ (vChart c₀ C₀ P P_star A θ (e₁ θ) (e₂ θ) (lam θ) (h P)) y)
    (hv_tail : ∀ P ∈ S_par, ∀ θ ∈ Θ,
      ∫ u in {u : Space 3 | K ^ 2 ≤ ‖u‖},
        ‖𝓕⁻ (vChart c₀ C₀ P P_star A θ (e₁ θ) (e₂ θ) (lam θ) (h P)) u‖ ^ 2 ≤
        K ^ (-(8 * J' : ℤ)) * H_norm_sq J' (vChart c₀ C₀ P P_star A θ (e₁ θ) (e₂ θ) (lam θ) (h P))) :
    let h_new : Param 3 → ℝ → Space 3 → ℂ := fun P ρ ω_dir =>
      ∑ θ ∈ Θ, uChart c₀ C₀ P P_star A θ (e₁ θ) (e₂ θ) (lam θ) (w P θ) ρ ω_dir
    (∫ p : Metric.sphere (0 : Space 3) 1 × ℝ,
        ‖∑ P ∈ S_par, Assembly3DProp63L1.polarDensity P (h_new P) p‖ ^ 2
          ∂((volume : Measure (Space 3)).toSphere.prod volume)) ≤
      (1 + H ^ (-2 : ℤ)) * ∑ c ∈ I_child,
        (∫ p : Metric.sphere (0 : Space 3) 1 × ℝ,
          ‖∑ P ∈ S_par.filter (fun P => cOf P = c), Assembly3DProp63L1.polarDensity P (h P) p‖ ^ 2
            ∂((volume : Measure (Space 3)).toSphere.prod volume)) +
      (1 + H ^ 2) * (S_par.card : ℝ) *
        ∑ P ∈ S_par, P.2 ^ 2 *
          (2 * C_M ^ 2 * K ^ (-(2 * M : ℤ)) *
              (A ^ (-2 : ℤ) * ∑ θ ∈ Θ, ∫ ξ : Space 3,
                ‖vChart c₀ C₀ P P_star A θ (e₁ θ) (e₂ θ) (lam θ) (h P) ξ‖ ^ 2) +
           2 * K ^ (-(8 * J' : ℤ)) *
              (A ^ (-2 : ℤ) * ∑ θ ∈ Θ,
                H_norm_sq J' (vChart c₀ C₀ P P_star A θ (e₁ θ) (e₂ θ) (lam θ) (h P)))) := by
  have hH_pos : 0 < H := by linarith
  have hA_pos : 0 < A := by linarith
  have hK_pos : 0 < K := by linarith
  let v : Param 3 → Space 3 → Space 3 → ℂ := fun P θ =>
    vChart c₀ C₀ P P_star A θ (e₁ θ) (e₂ θ) (lam θ) (h P)
  let β : Param 3 → Space 3 → Space 3 := fun P θ => chartBeta P P_star A θ (e₁ θ) (e₂ θ)
  let h_new : Param 3 → ℝ → Space 3 → ℂ := fun P ρ ω_dir =>
    ∑ θ ∈ Θ, uChart c₀ C₀ P P_star A θ (e₁ θ) (e₂ θ) (lam θ) (w P θ) ρ ω_dir
  have hv_props : ∀ P ∈ S_par, ∀ θ ∈ Θ, ContDiff ℝ (∞ : WithTop ℕ∞) (v P θ) ∧ HasCompactSupport (v P θ) ∧
      (∀ ξ : Space 3, ¬(ξ 0 ∈ Icc (c₀ / 2) (2 * C₀) ∧ ξ 1 ^ 2 + ξ 2 ^ 2 ≤ (2 * ξ 0) ^ 2) → v P θ ξ = 0) :=
    fun P hP θ hθ => vChart_contDiff_and_support c₀ C₀ hc₀ hc₀C₀ P P_star A hA θ (e₁ θ) (e₂ θ)
      (hFr θ hθ).1 (hFr θ hθ).2.1 (mem_sphere_zero_iff_norm.1 (hΘ.1 θ hθ))
      (hFr θ hθ).2.2.1 (hFr θ hθ).2.2.2.1 (hFr θ hθ).2.2.2.2.1
      (lam θ) (hlam_cd θ hθ) (hlam_supp θ hθ) (h P) (hh_cd P hP) (hh_supp P hP)
  -- Step 1: Bound LHS `L²(𝕊² × ℝ)` norm by `A⁻² ∑_{θ ∈ Θ} ∫_ξ ‖∑_{P ∈ S_par} P.2 e(-⟪ξ, β_{P,θ}⟫) w_{P,θ}(ξ)‖² dξ`
  let W_sum : Space 3 → Space 3 → ℂ := fun θ ξ =>
    ∑ P ∈ S_par, ((P.2 : ℝ) : ℂ) * ePhase (-inner ℝ ξ (β P θ)) * w P θ ξ
  have hePhase_cd : ∀ (u₀ : Space 3), ContDiff ℝ (∞ : WithTop ℕ∞) (fun ξ : Space 3 => ePhase (-inner ℝ ξ u₀)) := by
    intro u₀
    have hlin : ContDiff ℝ (∞ : WithTop ℕ∞) (fun ξ : Space 3 => -inner ℝ ξ u₀) := by
      have h : (fun ξ : Space 3 => -inner ℝ ξ u₀) = fun ξ => -(innerSL ℝ u₀ ξ) := by
        ext ξ; simp [real_inner_comm]
      rw [h]; exact (innerSL ℝ u₀).contDiff.neg
    unfold ePhase
    exact Complex.contDiff_exp.comp (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hlin))
  have hW_cd : ∀ θ ∈ Θ, ContDiff ℝ (∞ : WithTop ℕ∞) (W_sum θ) := fun θ hθ =>
    ContDiff.sum fun P hP => (contDiff_const.mul (hePhase_cd (β P θ))).mul (hw_cd P hP θ hθ)
  have hW_cs : ∀ θ ∈ Θ, HasCompactSupport (W_sum θ) := by
    intro θ hθ
    have hterm : ∀ P ∈ S_par, HasCompactSupport (fun ξ : Space 3 => ((P.2 : ℝ) : ℂ) * ePhase (-inner ℝ ξ (β P θ)) * w P θ ξ) :=
      fun P hP => (hw_cs P hP θ hθ).mul_left
    have h1 := HasCompactSupport.finset_sum hterm
    convert h1 using 1
    ext ξ; simp [W_sum]
  have hW_supp : ∀ θ ∈ Θ, ∀ ξ : Space 3, ξ 0 ∉ Icc (c₀ / 3) (2 * C₀ + 1) → W_sum θ ξ = 0 := fun θ hθ ξ hξ =>
    Finset.sum_eq_zero fun P hP => by rw [hw_supp P hP θ hθ ξ hξ, mul_zero]
  have hW_int_sq : ∀ θ ∈ Θ, Integrable (fun ξ : Space 3 => ‖W_sum θ ξ‖ ^ 2) volume := fun θ hθ =>
    ((continuous_pow 2).comp (hW_cd θ hθ).continuous.norm).integrable_of_hasCompactSupport
      ((hW_cs θ hθ).norm.comp_left (g := fun x : ℝ => x ^ 2) (by norm_num))
  -- Also smooth & compactly supported in `ρ` for `polarDensity P (h_new P)` and `polarDensity P (h P)`
  have hhnew_cd : ∀ P ∈ S_par, ContDiff ℝ (∞ : WithTop ℕ∞) (fun p : ℝ × Space 3 => h_new P p.1 p.2) :=
    fun P hP => ContDiff.sum fun θ hθ =>
      (uChart_contDiff_and_support c₀ C₀ hc₀ hc₀C₀ P P_star A hA θ (e₁ θ) (e₂ θ)
        (hFr θ hθ).1 (hFr θ hθ).2.1 (mem_sphere_zero_iff_norm.1 (hΘ.1 θ hθ))
        (hFr θ hθ).2.2.1 (hFr θ hθ).2.2.2.1 (hFr θ hθ).2.2.2.2.1
        (lam θ) (hlam_cd θ hθ) (hlam_supp θ hθ) (w P θ) (hw_cd P hP θ hθ) (hw_supp P hP θ hθ)).1
  have hhnew_supp : ∀ P ∈ S_par, ∀ ρ : ℝ, ρ ∉ Icc (c₀ / 3) (2 * C₀ + 1) → ∀ u : Space 3, h_new P ρ u = 0 :=
    fun P hP ρ hρ u => Finset.sum_eq_zero fun θ hθ =>
      (uChart_contDiff_and_support c₀ C₀ hc₀ hc₀C₀ P P_star A hA θ (e₁ θ) (e₂ θ)
        (hFr θ hθ).1 (hFr θ hθ).2.1 (mem_sphere_zero_iff_norm.1 (hΘ.1 θ hθ))
        (hFr θ hθ).2.2.1 (hFr θ hθ).2.2.2.1 (hFr θ hθ).2.2.2.2.1
        (lam θ) (hlam_cd θ hθ) (hlam_supp θ hθ) (w P θ) (hw_cd P hP θ hθ) (hw_supp P hP θ hθ)).2 ρ u
        (fun h1 => hρ h1.1)
  have hpol_cont : ∀ (S : Finset (Param 3)) (hS : Param 3 → ℝ → Space 3 → ℂ),
      (∀ P ∈ S, ContDiff ℝ (∞ : WithTop ℕ∞) (fun p : ℝ × Space 3 => hS P p.1 p.2)) →
      Continuous (fun p : Metric.sphere (0 : Space 3) 1 × ℝ =>
        ‖∑ P ∈ S, Assembly3DProp63L1.polarDensity P (hS P) p‖ ^ 2) := by
    intro S hS hcd
    refine ((continuous_finset_sum' S fun P hP => ?_).norm).pow 2
    unfold Assembly3DProp63L1.polarDensity
    have hpi : Continuous (fun p : Metric.sphere (0 : Space 3) 1 × ℝ => piProj (p.1 : Space 3) P) := by
      unfold piProj
      exact continuous_const.add (continuous_inner.comp (continuous_const.prodMk (continuous_subtypeVal.comp continuous_fst)))
    exact (continuous_const.mul (continuous_ePhase.comp (continuous_snd.mul hpi).neg)).mul
      ((hcd P hP).continuous.comp (continuous_snd.prodMk (continuous_subtypeVal.comp continuous_fst)))
  have hpol_int : ∀ (S : Finset (Param 3)) (hS : Param 3 → ℝ → Space 3 → ℂ),
      (∀ P ∈ S, ContDiff ℝ (∞ : WithTop ℕ∞) (fun p : ℝ × Space 3 => hS P p.1 p.2)) →
      (∀ P ∈ S, ∀ ρ ∉ Icc (c₀ / 3) (2 * C₀ + 1), ∀ u, hS P ρ u = 0) →
      Integrable (fun p : Metric.sphere (0 : Space 3) 1 × ℝ =>
        ‖∑ P ∈ S, Assembly3DProp63L1.polarDensity P (hS P) p‖ ^ 2)
        ((volume : Measure (Space 3)).toSphere.prod volume) := by
    intro S hS hcd hsupp
    have hK : IsCompact ((Set.univ : Set (Metric.sphere (0 : Space 3) 1)) ×ˢ Icc (c₀ / 3) (2 * C₀ + 1)) :=
      isCompact_univ.prod isCompact_Icc
    refine (hpol_cont S hS hcd).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hK fun p hp => ?_)
    simp only [Function.mem_support, ne_eq] at hp
    refine ⟨Set.mem_univ _, ?_⟩
    by_contra hnot
    apply hp
    have h0 : ∑ P ∈ S, Assembly3DProp63L1.polarDensity P (hS P) p = 0 :=
      Finset.sum_eq_zero fun P hP => by unfold Assembly3DProp63L1.polarDensity; rw [hsupp P hP p.2 hnot]; simp
    rw [h0]; simp
  -- Step 1 proof: `LHS ≤ A⁻² ∑_{θ ∈ Θ} ∫_ξ ‖W_sum θ ξ‖² dξ`
  have hstep1 :
      (∫ p : Metric.sphere (0 : Space 3) 1 × ℝ,
          ‖∑ P ∈ S_par, Assembly3DProp63L1.polarDensity P (h_new P) p‖ ^ 2
            ∂((volume : Measure (Space 3)).toSphere.prod volume)) ≤
        A ^ (-2 : ℤ) * ∑ θ ∈ Θ, ∫ ξ : Space 3, ‖W_sum θ ξ‖ ^ 2 := by
    rw [integral_prod_symm _ (hpol_int S_par h_new hhnew_cd hhnew_supp)]
    -- For each `ρ`, bound `∫ ω_sph, ‖∑ P, polarDensity P (h_new P) (ω_sph, ρ)‖²` by `A⁻² ∑ θ, ∫ w_pt, ‖W_sum θ (toL3 ![ρ, w_pt 0, w_pt 1])‖²`!
    have hrho_bd : ∀ ρ : ℝ,
        (∫ ω_sph : Metric.sphere (0 : Space 3) 1,
            ‖∑ P ∈ S_par, Assembly3DProp63L1.polarDensity P (h_new P) (ω_sph, ρ)‖ ^ 2
              ∂(volume : Measure (Space 3)).toSphere) ≤
          A ^ (-2 : ℤ) * ∑ θ ∈ Θ, ∫ w_pt : EuclideanSpace ℝ (Fin 2),
            ‖W_sum θ (toL3 ![ρ, w_pt 0, w_pt 1])‖ ^ 2 := by
      intro ρ
      by_cases hρ : ρ ∈ Icc (c₀ / 3) (2 * C₀ + 1)
      · have hρ_pos : 0 < ρ := by linarith [hρ.1]
        let F_real : Space 3 → Space 3 → ℝ := fun θ u =>
          ρ ^ 2 * (max 0 (1 - (inner ℝ u (e₁ θ) ^ 2 + inner ℝ u (e₂ θ) ^ 2))) ^ (1 / 2 : ℝ) *
            ‖W_sum θ (chartXi A (e₁ θ) (e₂ θ) ρ u)‖ ^ 2
        -- Pointwise Cauchy–Schwarz over `θ ∈ Θ` at every `ω_sph : 𝕊²`
        have hpt_sph : ∀ ω_sph : Metric.sphere (0 : Space 3) 1,
            ‖∑ P ∈ S_par, Assembly3DProp63L1.polarDensity P (h_new P) (ω_sph, ρ)‖ ^ 2 ≤
              ∑ θ ∈ Θ, (if ‖(ω_sph : Space 3) - θ‖ < 2 / A then F_real θ (ω_sph : Space 3) else 0) := by
          intro ω_sph
          let u : Space 3 := (ω_sph : Space 3)
          have hu : u ∈ unitSphere 3 := ω_sph.2
          -- Rewrite `∑ P, polarDensity P (h_new P) (ω_sph, ρ) = ∑ θ ∈ Θ, lam θ u * F_th_c θ`
          let F_th_c : Space 3 → ℂ := fun θ =>
            if ‖u - θ‖ < 2 / A then
              ePhase (-(ρ * piProj u P_star)) *
                ((jNegHalfAux (chartXi A (e₁ θ) (e₂ θ) ρ u, A⁻¹) : ℝ) : ℂ) *
                W_sum θ (chartXi A (e₁ θ) (e₂ θ) ρ u)
            else 0
          have hsum_eq : ∑ P ∈ S_par, Assembly3DProp63L1.polarDensity P (h_new P) (ω_sph, ρ) =
              ∑ θ ∈ Θ, ((lam θ u : ℝ) : ℂ) * F_th_c θ := by
            unfold Assembly3DProp63L1.polarDensity
            dsimp only [h_new]
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun θ hθ => ?_
            by_cases hcap : ‖u - θ‖ < 2 / A
            · have hθ1 : ‖θ‖ = 1 := mem_sphere_zero_iff_norm.1 (hΘ.1 θ hθ)
              have he1 : ‖e₁ θ‖ = 1 := (hFr θ hθ).1
              have he2 : ‖e₂ θ‖ = 1 := (hFr θ hθ).2.1
              have h12 : inner ℝ (e₁ θ) (e₂ θ) = 0 := (hFr θ hθ).2.2.1
              have h1θ : inner ℝ (e₁ θ) θ = 0 := (hFr θ hθ).2.2.2.1
              have h2θ : inner ℝ (e₂ θ) θ = 0 := (hFr θ hθ).2.2.2.2.1
              have hfr := (hFr θ hθ).2.2.2.2.2
              have hcap3 : ‖u - θ‖ ≤ 3 / A := hcap.le.trans (div_le_div_of_nonneg_right (by norm_num) hA_pos.le)
              have hcap52 : ‖u - θ‖ ≤ 5 / (2 * A) := hcap.le.trans (by rw [div_le_div_iff₀ hA_pos (by positivity)]; linarith)
              have hρ4 : ρ ∈ Icc (c₀ / 4) (2 * C₀ + 2) := ⟨by linarith [hρ.1], by linarith [hρ.2]⟩
              obtain ⟨hin_pos, _⟩ := chartXi_in_cone_of_cap A hA θ (e₁ θ) (e₂ θ) he1 he2 hθ1 h1θ h2θ h12 ρ hρ_pos u hu hcap3
              set ξ := chartXi A (e₁ θ) (e₂ θ) ρ u
              have hcancel := chartOmega_chartXi_cancel A hA_pos θ (e₁ θ) (e₂ θ) he1 he2 hθ1 h12 h1θ h2θ hfr ρ hρ_pos u hu hin_pos.le
              dsimp [F_th_c]; rw [if_pos hcap]; dsimp [W_sum]
              rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun P _ => ?_
              unfold uChart; rw [if_pos ⟨hρ4, hcap52⟩]
              have hph := chart_phase_identity P P_star A hA_pos θ (e₁ θ) (e₂ θ) h12 h1θ h2θ he1 he2 hθ1 hfr ξ hρ_pos
              rw [hcancel] at hph
              have hξ0 : ξ 0 = ρ := rfl
              rw [hξ0] at hph
              have hpi_sub : piProj u P = piProj u P_star + piProj u (P - P_star) := by
                unfold piProj; simp only [Prod.fst_sub, Prod.snd_sub, inner_sub_left]; ring
              have hep_eq : ePhase (-(ρ * piProj u P)) * ePhase (chartQPhase P P_star A θ ξ) =
                  ePhase (-(ρ * piProj u P_star)) * ePhase (-inner ℝ ξ (β P θ)) := by
                rw [← ePhase_add, ← ePhase_add]; congr 1
                rw [hpi_sub]; dsimp [β]; linarith
              calc ((P.2 : ℝ) : ℂ) * ePhase (-(ρ * piProj u P)) *
                    (((jNegHalfAux (ξ, A⁻¹) : ℝ) : ℂ) * ((lam θ u : ℝ) : ℂ) * ePhase (chartQPhase P P_star A θ ξ) * w P θ ξ)
                  = ((lam θ u : ℝ) : ℂ) * ((jNegHalfAux (ξ, A⁻¹) : ℝ) : ℂ) * ((P.2 : ℝ) : ℂ) *
                    (ePhase (-(ρ * piProj u P)) * ePhase (chartQPhase P P_star A θ ξ)) * w P θ ξ := by ring
                _ = ((lam θ u : ℝ) : ℂ) * ((jNegHalfAux (ξ, A⁻¹) : ℝ) : ℂ) * ((P.2 : ℝ) : ℂ) *
                    (ePhase (-(ρ * piProj u P_star)) * ePhase (-inner ℝ ξ (β P θ))) * w P θ ξ := by rw [hep_eq]
                _ = ((lam θ u : ℝ) : ℂ) * (ePhase (-(ρ * piProj u P_star)) * ((jNegHalfAux (ξ, A⁻¹) : ℝ) : ℂ) *
                    (((P.2 : ℝ) : ℂ) * ePhase (-inner ℝ ξ (β P θ)) * w P θ ξ)) := by ring
            · push Not at hcap
              have hlam0 : lam θ u = 0 := hlam_supp θ hθ u hcap
              dsimp [F_th_c]; rw [if_neg (not_lt.2 hcap), hlam0, Complex.ofReal_zero, mul_zero]
              refine Finset.sum_eq_zero fun P _ => ?_
              unfold uChart; split_ifs
              · dsimp only; rw [hlam0]; simp
              · simp
          rw [hsum_eq]
          -- Cauchy–Schwarz: `‖∑ θ, lam θ u * F_th_c θ‖² ≤ (∑ θ, (lam θ u)²) * (∑ θ, ‖F_th_c θ‖²)`
          have hcs_c : ‖∑ θ ∈ Θ, ((lam θ u : ℝ) : ℂ) * F_th_c θ‖ ^ 2 ≤
              (∑ θ ∈ Θ, (lam θ u) ^ 2) * ∑ θ ∈ Θ, ‖F_th_c θ‖ ^ 2 := by
            have h1 : ‖∑ θ ∈ Θ, ((lam θ u : ℝ) : ℂ) * F_th_c θ‖ ≤ ∑ θ ∈ Θ, |lam θ u| * ‖F_th_c θ‖ := by
              refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun θ _ => ?_)
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            have hlo_c : -(∑ θ ∈ Θ, |lam θ u| * ‖F_th_c θ‖) ≤ ‖∑ θ ∈ Θ, ((lam θ u : ℝ) : ℂ) * F_th_c θ‖ := by
              have hnn : 0 ≤ ∑ θ ∈ Θ, |lam θ u| * ‖F_th_c θ‖ :=
                Finset.sum_nonneg fun θ _ => mul_nonneg (abs_nonneg _) (norm_nonneg _)
              linarith [norm_nonneg (∑ θ ∈ Θ, ((lam θ u : ℝ) : ℂ) * F_th_c θ)]
            have h2 := sq_le_sq' hlo_c h1
            have h3 := Finset.sum_mul_sq_le_sq_mul_sq Θ (fun θ => |lam θ u|) (fun θ => ‖F_th_c θ‖)
            simp_rw [sq_abs] at h3
            exact h2.trans h3
          rw [hlam_sq u hu, one_mul] at hcs_c
          refine hcs_c.trans (Finset.sum_le_sum fun θ hθ => ?_)
          dsimp [F_th_c]
          by_cases hcap : ‖u - θ‖ < 2 / A
          · rw [if_pos hcap, if_pos hcap, norm_mul, norm_mul, ePhase_norm, one_mul,
              Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
            have hθ1' : inner ℝ θ (e₁ θ) = 0 := by rw [real_inner_comm]; exact (hFr θ hθ).2.2.2.1
            have hθ2' : inner ℝ θ (e₂ θ) = 0 := by rw [real_inner_comm]; exact (hFr θ hθ).2.2.2.2.1
            have h21' : inner ℝ (e₂ θ) (e₁ θ) = 0 := by rw [real_inner_comm]; exact (hFr θ hθ).2.2.1
            have he1 : ‖e₁ θ‖ = 1 := (hFr θ hθ).1
            have he2 : ‖e₂ θ‖ = 1 := (hFr θ hθ).2.1
            have h12 : inner ℝ (e₁ θ) (e₂ θ) = 0 := (hFr θ hθ).2.2.1
            have hrad_nn : 0 ≤ 1 - (inner ℝ u (e₁ θ) ^ 2 + inner ℝ u (e₂ θ) ^ 2) := by
              have h1 : inner ℝ u (e₁ θ) ^ 2 + inner ℝ u (e₂ θ) ^ 2 ≤ ‖u - θ‖ ^ 2 := by
                have he1_eq : inner ℝ u (e₁ θ) = inner ℝ (u - θ) (e₁ θ) := by rw [inner_sub_left, hθ1', sub_zero]
                have he2_eq : inner ℝ u (e₂ θ) = inner ℝ (u - θ) (e₂ θ) := by rw [inner_sub_left, hθ2', sub_zero]
                rw [he1_eq, he2_eq]
                set d := u - θ
                have h0 : 0 ≤ ‖d - inner ℝ d (e₁ θ) • e₁ θ - inner ℝ d (e₂ θ) • e₂ θ‖ ^ 2 := sq_nonneg _
                rw [← real_inner_self_eq_norm_sq] at h0
                simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
                  real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs, he1, he2, mul_one, sq_abs,
                  h12, h21', real_inner_comm d (e₁ θ), real_inner_comm d (e₂ θ)] at h0
                nlinarith
              have h2 : ‖u - θ‖ ^ 2 ≤ (2 / A) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hcap.le 2
              have h3 : (2 / A) ^ 2 ≤ 1 := by rw [div_pow, div_le_one (sq_pos_of_pos hA_pos)]; nlinarith
              linarith
            have hj_sq : jNegHalfAux (chartXi A (e₁ θ) (e₂ θ) ρ u, A⁻¹) ^ 2 =
                ρ ^ 2 * (max 0 (1 - (inner ℝ u (e₁ θ) ^ 2 + inner ℝ u (e₂ θ) ^ 2))) ^ (1 / 2 : ℝ) := by
              unfold jNegHalfAux
              have hrew : (A⁻¹) ^ 2 * ((chartXi A (e₁ θ) (e₂ θ) ρ u) 1 ^ 2 + (chartXi A (e₁ θ) (e₂ θ) ρ u) 2 ^ 2) /
                  (chartXi A (e₁ θ) (e₂ θ) ρ u) 0 ^ 2 = inner ℝ u (e₁ θ) ^ 2 + inner ℝ u (e₂ θ) ^ 2 := by
                change (A⁻¹) ^ 2 * ((A * ρ * inner ℝ u (e₁ θ)) ^ 2 + (A * ρ * inner ℝ u (e₂ θ)) ^ 2) / ρ ^ 2 = _
                field_simp [hA_pos.ne', hρ_pos.ne']
              rw [hrew, mul_pow, max_eq_right hrad_nn]
              change ρ ^ 2 * ((1 - (inner ℝ u (e₁ θ) ^ 2 + inner ℝ u (e₂ θ) ^ 2)) ^ (1 / 4 : ℝ)) ^ 2 = _
              rw [← Real.rpow_natCast ((1 - (inner ℝ u (e₁ θ) ^ 2 + inner ℝ u (e₂ θ) ^ 2)) ^ (1 / 4 : ℝ)) 2,
                ← Real.rpow_mul hrad_nn]
              congr 2; norm_num
            rw [hj_sq]
          · rw [if_neg hcap, if_neg hcap, norm_zero, zero_pow two_ne_zero]
        -- Integrate `hpt_sph` over `ω_sph ∈ 𝕊²` and apply `sphere_cap_integral_le_hemisphere` to each `θ ∈ Θ`!
        have hF_cont : ∀ θ ∈ Θ, Continuous (F_real θ) := by
          intro θ hθ
          have hxi_cont : Continuous (fun u : Space 3 => chartXi A (e₁ θ) (e₂ θ) ρ u) :=
            (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
              fin_cases i
              · exact continuous_const
              · exact continuous_const.mul (continuous_inner.comp (continuous_id.prodMk continuous_const))
              · exact continuous_const.mul (continuous_inner.comp (continuous_id.prodMk continuous_const)))
          have h1 : Continuous (fun u : Space 3 =>
              (max (0 : ℝ) (1 - (inner ℝ u (e₁ θ) ^ 2 + inner ℝ u (e₂ θ) ^ 2))) ^ (1 / 2 : ℝ)) :=
            (continuous_const.max (continuous_const.sub
              (((continuous_inner.comp (continuous_id.prodMk continuous_const)).pow 2).add
                ((continuous_inner.comp (continuous_id.prodMk continuous_const)).pow 2)))).rpow_const
              (fun _ => Or.inr (by norm_num))
          have h2 : Continuous (fun u : Space 3 => ‖W_sum θ (chartXi A (e₁ θ) (e₂ θ) ρ u)‖ ^ 2) :=
            (((hW_cd θ hθ).continuous.comp hxi_cont).norm).pow 2
          exact (continuous_const.mul h1).mul h2
        have hcap_int : ∀ θ ∈ Θ, Integrable (fun ω_sph : Metric.sphere (0 : Space 3) 1 =>
            if ‖(ω_sph : Space 3) - θ‖ < 2 / A then F_real θ (ω_sph : Space 3) else 0)
            (volume : Measure (Space 3)).toSphere := by
          intro θ hθ
          have hmeas : MeasurableSet {ω_sph : Metric.sphere (0 : Space 3) 1 | ‖(ω_sph : Space 3) - θ‖ < 2 / A} :=
            (isOpen_lt (continuous_subtypeVal.sub continuous_const).norm continuous_const).measurableSet
          have hrew : (fun ω_sph : Metric.sphere (0 : Space 3) 1 =>
              if ‖(ω_sph : Space 3) - θ‖ < 2 / A then F_real θ (ω_sph : Space 3) else 0) =
              {ω_sph : Metric.sphere (0 : Space 3) 1 | ‖(ω_sph : Space 3) - θ‖ < 2 / A}.indicator
                (fun ω_sph => F_real θ (ω_sph : Space 3)) := by
            ext ω_sph; simp [Set.indicator]
          rw [hrew]
          exact (((hF_cont θ hθ).comp continuous_subtypeVal).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)).indicator hmeas
        have hL_int : Integrable (fun ω_sph : Metric.sphere (0 : Space 3) 1 =>
            ‖∑ P ∈ S_par, Assembly3DProp63L1.polarDensity P (h_new P) (ω_sph, ρ)‖ ^ 2)
            (volume : Measure (Space 3)).toSphere :=
          ((hpol_cont S_par h_new hhnew_cd).comp (continuous_id.prodMk continuous_const)).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        calc ∫ ω_sph : Metric.sphere (0 : Space 3) 1,
                ‖∑ P ∈ S_par, Assembly3DProp63L1.polarDensity P (h_new P) (ω_sph, ρ)‖ ^ 2
                  ∂(volume : Measure (Space 3)).toSphere
            ≤ ∫ ω_sph : Metric.sphere (0 : Space 3) 1,
                ∑ θ ∈ Θ, (if ‖(ω_sph : Space 3) - θ‖ < 2 / A then F_real θ (ω_sph : Space 3) else 0)
                  ∂(volume : Measure (Space 3)).toSphere :=
              integral_mono hL_int (integrable_finset_sum' _ hcap_int) hpt_sph
          _ = ∑ θ ∈ Θ, ∫ ω_sph : Metric.sphere (0 : Space 3) 1,
                (if ‖(ω_sph : Space 3) - θ‖ < 2 / A then F_real θ (ω_sph : Space 3) else 0)
                  ∂(volume : Measure (Space 3)).toSphere := integral_finset_sum' _ hcap_int
          _ ≤ ∑ θ ∈ Θ, (A ^ (-2 : ℤ) * ∫ w_pt : EuclideanSpace ℝ (Fin 2),
                ‖W_sum θ (toL3 ![ρ, w_pt 0, w_pt 1])‖ ^ 2) := by
              refine Finset.sum_le_sum fun θ hθ => ?_
              have hθ1 : ‖θ‖ = 1 := mem_sphere_zero_iff_norm.1 (hΘ.1 θ hθ)
              have he1 : ‖e₁ θ‖ = 1 := (hFr θ hθ).1
              have he2 : ‖e₂ θ‖ = 1 := (hFr θ hθ).2.1
              have h12 : inner ℝ (e₁ θ) (e₂ θ) = 0 := (hFr θ hθ).2.2.1
              have h1θ : inner ℝ (e₁ θ) θ = 0 := (hFr θ hθ).2.2.2.1
              have h2θ : inner ℝ (e₂ θ) θ = 0 := (hFr θ hθ).2.2.2.2.1
              have hG_int : Integrable (fun w_pt : EuclideanSpace ℝ (Fin 2) =>
                  ‖W_sum θ (toL3 ![ρ, w_pt 0, w_pt 1])‖ ^ 2) volume := by
                have hmap_cont : Continuous (fun w_pt : EuclideanSpace ℝ (Fin 2) => toL3 ![ρ, w_pt 0, w_pt 1]) :=
                  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
                    fin_cases i
                    · exact continuous_const
                    · exact PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0
                    · exact PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1)
                obtain ⟨R_cs, hR_cs⟩ := (hW_cs θ hθ).isCompact.isBounded.subset_closedBall (0 : Space 3)
                refine (((hW_cd θ hθ).continuous.comp hmap_cont).norm.pow 2).integrable_of_hasCompactSupport (μ := volume)
                  (HasCompactSupport.of_support_subset_isCompact
                    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) (max R_cs 0)) fun w_pt hw => ?_)
                simp only [Function.mem_support, ne_eq] at hw
                have hne : W_sum θ (toL3 ![ρ, w_pt 0, w_pt 1]) ≠ 0 := fun h0 => hw (by simp [h0])
                have hmem := hR_cs (subset_tsupport _ hne)
                rw [Metric.mem_closedBall, dist_zero_right] at hmem ⊢
                have hsq : ‖w_pt‖ ^ 2 ≤ ‖toL3 ![ρ, w_pt 0, w_pt 1]‖ ^ 2 := by
                  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_three]
                  simp only [Real.norm_eq_abs, sq_abs]
                  change w_pt 0 ^ 2 + w_pt 1 ^ 2 ≤ ρ ^ 2 + w_pt 0 ^ 2 + w_pt 1 ^ 2
                  linarith [sq_nonneg ρ]
                exact (le_of_sq_le_sq hsq (norm_nonneg _)).trans (hmem.trans (le_max_left _ _))
              refine sphere_cap_integral_le_hemisphere hArch hθ1 he1 he2 h12 h1θ h2θ hA hρ_pos
                (F_real θ) (hF_cont θ hθ) (fun u => mul_nonneg (mul_nonneg (sq_nonneg ρ)
                  (Real.rpow_nonneg (le_max_left _ _) _)) (sq_nonneg _))
                _ hG_int (fun _ => sq_nonneg _) fun w_pt hw => ?_
              let ξ := toL3 ![ρ, w_pt 0, w_pt 1]
              have hξ0 : ξ 0 = ρ := rfl
              have hcw : chartW ξ = w_pt := by ext i; fin_cases i <;> rfl
              have hcancel : chartXi A (e₁ θ) (e₂ θ) ρ (ω_chart A ρ θ (e₁ θ) (e₂ θ) w_pt) = ξ := by
                have h := chartXi_chartOmega_cancel A hA_pos θ (e₁ θ) (e₂ θ) he1 he2 hθ1 h12 h1θ h2θ ξ hρ_pos
                simpa [chartOmega, hξ0, hcw] using h
              have hθ1' : inner ℝ θ (e₁ θ) = 0 := by rw [real_inner_comm]; exact h1θ
              have hθ2' : inner ℝ θ (e₂ θ) = 0 := by rw [real_inner_comm]; exact h2θ
              have h21' : inner ℝ (e₂ θ) (e₁ θ) = 0 := by rw [real_inner_comm]; exact h12
              have hin_e1 : inner ℝ (ω_chart A ρ θ (e₁ θ) (e₂ θ) w_pt) (e₁ θ) = (A * ρ)⁻¹ * w_pt 0 := by
                unfold ω_chart
                simp only [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hθ1', h21', he1]; ring
              have hin_e2 : inner ℝ (ω_chart A ρ θ (e₁ θ) (e₂ θ) w_pt) (e₂ θ) = (A * ρ)⁻¹ * w_pt 1 := by
                unfold ω_chart
                simp only [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hθ2', h12, he2]; ring
              have hsum_sq : inner ℝ (ω_chart A ρ θ (e₁ θ) (e₂ θ) w_pt) (e₁ θ) ^ 2 +
                  inner ℝ (ω_chart A ρ θ (e₁ θ) (e₂ θ) w_pt) (e₂ θ) ^ 2 = ‖w_pt‖ ^ 2 / (A * ρ) ^ 2 := by
                rw [hin_e1, hin_e2, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
                simp only [Real.norm_eq_abs, sq_abs]; field_simp [hA_pos.ne', hρ_pos.ne']
              have hrad_pos : 0 < 1 - ‖w_pt‖ ^ 2 / (A * ρ) ^ 2 := by
                have hAρ : 0 < A * ρ := mul_pos hA_pos hρ_pos
                have h1 : ‖w_pt‖ ^ 2 < (A * ρ / 2) ^ 2 := pow_lt_pow_left₀ hw (norm_nonneg _) two_ne_zero
                have h2 : ‖w_pt‖ ^ 2 / (A * ρ) ^ 2 ≤ 1 / 4 := by
                  rw [div_le_iff₀ (sq_pos_of_pos hAρ)]; linarith [show (A * ρ / 2) ^ 2 = (1 / 4 : ℝ) * (A * ρ) ^ 2 by ring]
                linarith
              have hJ_cancel : J_A A ρ w_pt * (ρ ^ 2 * (1 - ‖w_pt‖ ^ 2 / (A * ρ) ^ 2) ^ (1 / 2 : ℝ)) = 1 := by
                unfold J_A
                calc ρ ^ (-2 : ℤ) * (1 - ‖w_pt‖ ^ 2 / (A * ρ) ^ 2) ^ (-(1 / 2 : ℝ)) *
                      (ρ ^ 2 * (1 - ‖w_pt‖ ^ 2 / (A * ρ) ^ 2) ^ (1 / 2 : ℝ))
                    = (ρ ^ (-2 : ℤ) * ρ ^ (2 : ℕ)) *
                      ((1 - ‖w_pt‖ ^ 2 / (A * ρ) ^ 2) ^ (-(1 / 2 : ℝ)) * (1 - ‖w_pt‖ ^ 2 / (A * ρ) ^ 2) ^ (1 / 2 : ℝ)) := by ring
                  _ = 1 * 1 := by
                      rw [← zpow_natCast ρ 2, ← zpow_add₀ hρ_pos.ne',
                        show (-2 : ℤ) + ((2 : ℕ) : ℤ) = 0 by norm_num, zpow_zero,
                        ← Real.rpow_add hrad_pos, neg_add_cancel, Real.rpow_zero]
                  _ = 1 := one_mul 1
              dsimp [F_real]
              rw [hsum_sq, max_eq_right hrad_pos.le, hcancel, ← mul_assoc, hJ_cancel, one_mul]
          _ = A ^ (-2 : ℤ) * ∑ θ ∈ Θ, ∫ w_pt : EuclideanSpace ℝ (Fin 2), ‖W_sum θ (toL3 ![ρ, w_pt 0, w_pt 1])‖ ^ 2 :=
              (Finset.mul_sum _ _ _).symm
      · have h0 : ∀ ω_sph : Metric.sphere (0 : Space 3) 1,
            ‖∑ P ∈ S_par, Assembly3DProp63L1.polarDensity P (h_new P) (ω_sph, ρ)‖ ^ 2 = 0 := fun ω_sph => by
          have hs0 : ∑ P ∈ S_par, Assembly3DProp63L1.polarDensity P (h_new P) (ω_sph, ρ) = 0 :=
            Finset.sum_eq_zero fun P hP => by unfold Assembly3DProp63L1.polarDensity; rw [hhnew_supp P hP ρ hρ]; simp
          rw [hs0]; simp
        simp_rw [h0, integral_zero]
        exact mul_nonneg (zpow_nonneg hA_pos.le _) (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _)
    -- Integrate `hrho_bd` over `ρ : ℝ`!
    have hint_W_rho : ∀ θ ∈ Θ, Integrable (fun ρ : ℝ => ∫ w_pt : EuclideanSpace ℝ (Fin 2),
        ‖W_sum θ (toL3 ![ρ, w_pt 0, w_pt 1])‖ ^ 2) volume := by
      intro θ hθ
      let e3 : (Fin 3 → ℝ) ≃ᵐ ℝ × (Fin 2 → ℝ) := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0
      let e_to3 : (Fin 3 → ℝ) ≃ᵐ Space 3 := (PiLp.homeomorph 2 (fun _ : Fin 3 => ℝ)).symm.toMeasurableEquiv
      let e_to2 : (Fin 2 → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin 2) := (PiLp.homeomorph 2 (fun _ : Fin 2 => ℝ)).symm.toMeasurableEquiv
      let Φ : ℝ × EuclideanSpace ℝ (Fin 2) ≃ᵐ Space 3 :=
        ((MeasurableEquiv.refl ℝ).prodCongr e_to2.symm).trans (e3.symm.trans e_to3)
      have hmp_Φ : MeasurePreserving Φ (volume.prod volume) volume :=
        ((MeasurePreserving.id volume).prod (PiLp.volume_preserving_toLp (Fin 2)).symm).trans
          ((MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm.trans
            (PiLp.volume_preserving_toLp (Fin 3)))
      have hp := (hmp_Φ.integrable_comp_emb Φ.measurableEmbedding).2 (hW_int_sq θ hθ)
      exact hp.integral_prod_left.congr (Filter.Eventually.of_forall fun ρ =>
        integral_congr_ae (Filter.Eventually.of_forall fun w_pt => by
          dsimp only [Function.comp_def]
          have : Φ (ρ, w_pt) = toL3 ![ρ, w_pt 0, w_pt 1] := by ext i; fin_cases i <;> rfl
          rw [this]))
    calc ∫ ρ : ℝ, ∫ ω_sph : Metric.sphere (0 : Space 3) 1,
            ‖∑ P ∈ S_par, Assembly3DProp63L1.polarDensity P (h_new P) (ω_sph, ρ)‖ ^ 2
              ∂(volume : Measure (Space 3)).toSphere
        ≤ ∫ ρ : ℝ, A ^ (-2 : ℤ) * ∑ θ ∈ Θ, ∫ w_pt : EuclideanSpace ℝ (Fin 2),
            ‖W_sum θ (toL3 ![ρ, w_pt 0, w_pt 1])‖ ^ 2 :=
          integral_mono (hpol_int S_par h_new hhnew_cd hhnew_supp).integral_prod_right
            ((integrable_finset_sum' _ hint_W_rho).const_mul _) hrho_bd
      _ = A ^ (-2 : ℤ) * ∑ θ ∈ Θ, ∫ ρ : ℝ, ∫ w_pt : EuclideanSpace ℝ (Fin 2),
            ‖W_sum θ (toL3 ![ρ, w_pt 0, w_pt 1])‖ ^ 2 := by
          rw [integral_const_mul, integral_finset_sum' _ hint_W_rho]
      _ = A ^ (-2 : ℤ) * ∑ θ ∈ Θ, ∫ ξ : Space 3, ‖W_sum θ ξ‖ ^ 2 := by
          congr 1; refine Finset.sum_congr rfl fun θ hθ => (integral_space3_eq_iterated_chartW _ (hW_int_sq θ hθ)).symm
  -- Step 2: For each `θ ∈ Θ`, Plancherel + pointwise `z(u)` cube split in `u`-space!
  let V_child : ι → Space 3 → Space 3 → ℂ := fun c θ ξ =>
    ∑ P ∈ S_par.filter (fun P => cOf P = c), ((P.2 : ℝ) : ℂ) * ePhase (-inner ℝ ξ (β P θ)) * v P θ ξ
  have hV_cd : ∀ c, ∀ θ ∈ Θ, ContDiff ℝ (∞ : WithTop ℕ∞) (V_child c θ) := fun c θ hθ =>
    ContDiff.sum fun P hP => (contDiff_const.mul (hePhase_cd (β P θ))).mul (hv_props P (Finset.mem_filter.1 hP).1 θ hθ).1
  have hV_cs : ∀ c, ∀ θ ∈ Θ, HasCompactSupport (V_child c θ) := fun c θ hθ => by
    have h1 : HasCompactSupport (∑ P ∈ S_par.filter (fun P => cOf P = c),
        fun ξ : Space 3 => ((P.2 : ℝ) : ℂ) * ePhase (-inner ℝ ξ (β P θ)) * v P θ ξ) :=
      HasCompactSupport.finset_sum fun P hP => ((hv_props P (Finset.mem_filter.1 hP).1 θ hθ).2.1).mul_left
    have heq : (∑ P ∈ S_par.filter (fun P => cOf P = c),
        fun ξ : Space 3 => ((P.2 : ℝ) : ℂ) * ePhase (-inner ℝ ξ (β P θ)) * v P θ ξ) = V_child c θ := by
      ext ξ; simp [V_child]
    rwa [heq] at h1
  have hstep2_th : ∀ θ ∈ Θ,
      ∫ ξ : Space 3, ‖W_sum θ ξ‖ ^ 2 ≤
        ((1 + H ^ (-2 : ℤ)) * ∑ c ∈ I_child, ∫ ξ : Space 3, ‖V_child c θ ξ‖ ^ 2) +
        (1 + H ^ 2) * (S_par.card : ℝ) * ∑ P ∈ S_par, P.2 ^ 2 *
          (2 * C_M ^ 2 * K ^ (-(2 * M : ℤ)) * (∫ ξ : Space 3, ‖v P θ ξ‖ ^ 2) +
           2 * K ^ (-(8 * J' : ℤ)) * H_norm_sq J' (v P θ)) := by
    intro θ hθ
    have hW_int : Integrable (W_sum θ) volume := (hW_cd θ hθ).continuous.integrable_of_hasCompactSupport (hW_cs θ hθ)
    have hW_L2 : MemLp (W_sum θ) 2 volume :=
      (memLp_two_iff_integrable_sq_norm hW_int.aestronglyMeasurable).2 (hW_int_sq θ hθ)
    rw [← integral_norm_sq_fourierInv_3d (W_sum θ) hW_int hW_L2]
    -- Compute `𝓕⁻ (W_sum θ) u` and `𝓕⁻ (V_child c θ) u` explicitly!
    have hFW_eq : ∀ u : Space 3, 𝓕⁻ (W_sum θ) u =
        ∑ P ∈ S_par, ((P.2 : ℝ) : ℂ) * ((bOmega ζ K (Ω (cOf P) θ) u : ℝ) : ℂ) * 𝓕⁻ (v P θ) (u - β P θ) := by
      intro u
      rw [← Assembly3DProp63Op.invFourierTransform_eq_fourierInv_3d, invFourierTransform]
      dsimp [W_sum]
      simp_rw [Finset.sum_mul]
      have hint_P : ∀ P ∈ S_par, Integrable (fun ξ : Space 3 =>
          ((P.2 : ℝ) : ℂ) * ePhase (-inner ℝ ξ (β P θ)) * w P θ ξ * ePhase (inner ℝ u ξ)) volume := fun P hP =>
        (((continuous_const.mul (continuous_ePhase.comp (continuous_inner.comp (continuous_id.prodMk continuous_const)).neg)).mul
          (hw_cd P hP θ hθ).continuous).mul
          (continuous_ePhase.comp (continuous_inner.comp (continuous_const.prodMk continuous_id)))).integrable_of_hasCompactSupport
          (((hw_cs P hP θ hθ).mul_left).mul_right)
      rw [integral_finset_sum' _ hint_P]
      refine Finset.sum_congr rfl fun P hP => ?_
      have hfac : (fun ξ : Space 3 => ((P.2 : ℝ) : ℂ) * ePhase (-inner ℝ ξ (β P θ)) * w P θ ξ * ePhase (inner ℝ u ξ)) =
          fun ξ => ((P.2 : ℝ) : ℂ) * (ePhase (-inner ℝ ξ (β P θ)) * w P θ ξ * ePhase (inner ℝ u ξ)) := by ext ξ; ring
      rw [hfac, integral_const_mul]
      change ((P.2 : ℝ) : ℂ) * invFourierTransform (fun ξ => ePhase (-inner ℝ ξ (β P θ)) * w P θ ξ) u = _
      rw [Assembly3DProp63Op.invFourierTransform_eq_fourierInv_3d,
        fourierInv_phase_mul_eq (bOmega ζ K (Ω (cOf P) θ)) (β P θ) (v P θ) (w P θ) (hw_inv P hP θ hθ) u]
      ring
    have hFV_eq : ∀ c, ∀ u : Space 3, 𝓕⁻ (V_child c θ) u =
        ∑ P ∈ S_par.filter (fun P => cOf P = c), ((P.2 : ℝ) : ℂ) * 𝓕⁻ (v P θ) (u - β P θ) := by
      intro c u
      rw [← Assembly3DProp63Op.invFourierTransform_eq_fourierInv_3d, invFourierTransform]
      dsimp [V_child]
      simp_rw [Finset.sum_mul]
      have hint_P : ∀ P ∈ S_par.filter (fun P => cOf P = c), Integrable (fun ξ : Space 3 =>
          ((P.2 : ℝ) : ℂ) * ePhase (-inner ℝ ξ (β P θ)) * v P θ ξ * ePhase (inner ℝ u ξ)) volume := fun P hP =>
        (((continuous_const.mul (continuous_ePhase.comp (continuous_inner.comp (continuous_id.prodMk continuous_const)).neg)).mul
          (hv_props P (Finset.mem_filter.1 hP).1 θ hθ).1.continuous).mul
          (continuous_ePhase.comp (continuous_inner.comp (continuous_const.prodMk continuous_id)))).integrable_of_hasCompactSupport
          ((((hv_props P (Finset.mem_filter.1 hP).1 θ hθ).2.1).mul_left).mul_right)
      rw [integral_finset_sum' _ hint_P]
      refine Finset.sum_congr rfl fun P hP => ?_
      have hfac : (fun ξ : Space 3 => ((P.2 : ℝ) : ℂ) * ePhase (-inner ℝ ξ (β P θ)) * v P θ ξ * ePhase (inner ℝ u ξ)) =
          fun ξ => ((P.2 : ℝ) : ℂ) * (ePhase (-inner ℝ ξ (β P θ)) * v P θ ξ * ePhase (inner ℝ u ξ)) := by ext ξ; ring
      rw [hfac, integral_const_mul]
      change ((P.2 : ℝ) : ℂ) * invFourierTransform (fun ξ => ePhase (-inner ℝ ξ (β P θ)) * v P θ ξ) u = _
      rw [Assembly3DProp63Op.invFourierTransform_eq_fourierInv_3d, fourierInv_phase_mul_self (β P θ) (v P θ) u]
    -- Pointwise inequality at every `u : Space 3` using `z := fun i => ⌊u i / K ^ 2⌋`!
    let tailSet : Param 3 → Set (Space 3) := fun P => {u : Space 3 | K ^ 2 ≤ ‖u - β P θ‖}
    have hpt_u : ∀ u : Space 3,
        ‖𝓕⁻ (W_sum θ) u‖ ^ 2 ≤
          (1 + H ^ (-2 : ℤ)) * ∑ c ∈ I_child, ‖𝓕⁻ (V_child c θ) u‖ ^ 2 +
          (1 + H ^ 2) * (S_par.card : ℝ) * ∑ P ∈ S_par, P.2 ^ 2 *
            (2 * C_M ^ 2 * K ^ (-(2 * M : ℤ)) * ‖𝓕⁻ (v P θ) (u - β P θ)‖ ^ 2 +
             2 * (tailSet P).indicator (fun x => ‖𝓕⁻ (v P θ) (x - β P θ)‖ ^ 2) u) := by
      intro u
      let z : Fin 3 → ℤ := fun i => ⌊u i / K ^ 2⌋
      obtain ⟨c_win, hc_win⟩ := hΩ_win θ hθ z
      let S_win := S_par.filter (fun P => cOf P = c_win)
      let S_off := S_par.filter (fun P => cOf P ≠ c_win)
      have hsplit_S : 𝓕⁻ (W_sum θ) u =
          (∑ P ∈ S_win, ((P.2 : ℝ) : ℂ) * ((bOmega ζ K (Ω (cOf P) θ) u : ℝ) : ℂ) * 𝓕⁻ (v P θ) (u - β P θ)) +
          (∑ P ∈ S_off, ((P.2 : ℝ) : ℂ) * ((bOmega ζ K (Ω (cOf P) θ) u : ℝ) : ℂ) * 𝓕⁻ (v P θ) (u - β P θ)) := by
        rw [hFW_eq u]
        exact (Finset.sum_filter_add_sum_filter_not S_par (fun P => cOf P = c_win) _).symm
      set A_w : ℂ := ∑ P ∈ S_win, ((P.2 : ℝ) : ℂ) * ((bOmega ζ K (Ω (cOf P) θ) u : ℝ) : ℂ) * 𝓕⁻ (v P θ) (u - β P θ)
      set B_o : ℂ := ∑ P ∈ S_off, ((P.2 : ℝ) : ℂ) * ((bOmega ζ K (Ω (cOf P) θ) u : ℝ) : ℂ) * 𝓕⁻ (v P θ) (u - β P θ)
      -- Elementary Young inequality: `‖A + B‖² ≤ (1 + H⁻²)‖A‖² + (1 + H²)‖B‖²`
      have hyoung : ‖A_w + B_o‖ ^ 2 ≤ (1 + H ^ (-2 : ℤ)) * ‖A_w‖ ^ 2 + (1 + H ^ 2) * ‖B_o‖ ^ 2 := by
        have h1 : ‖A_w + B_o‖ ≤ ‖A_w‖ + ‖B_o‖ := norm_add_le _ _
        have h2 : ‖A_w + B_o‖ ^ 2 ≤ (‖A_w‖ + ‖B_o‖) ^ 2 :=
          sq_le_sq' (by linarith [norm_nonneg (A_w + B_o), norm_nonneg A_w, norm_nonneg B_o]) h1
        have h3 : 0 ≤ (H⁻¹ * ‖A_w‖ - H * ‖B_o‖) ^ 2 := sq_nonneg _
        have hHinv : H ^ (-2 : ℤ) = (H⁻¹) ^ 2 := by rw [zpow_neg, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast, inv_pow]
        have hHH : H⁻¹ * H = 1 := inv_mul_cancel₀ hH_pos.ne'
        rw [hHinv]
        nlinarith [show (H⁻¹ * ‖A_w‖ - H * ‖B_o‖) ^ 2 = (H⁻¹) ^ 2 * ‖A_w‖ ^ 2 - 2 * (H⁻¹ * H) * (‖A_w‖ * ‖B_o‖) + H ^ 2 * ‖B_o‖ ^ 2 by ring]
      -- Bound `‖A_w‖² ≤ ∑ c ∈ I_child, ‖𝓕⁻ (V_child c θ) u‖²`
      have hAw_le : ‖A_w‖ ^ 2 ≤ ∑ c ∈ I_child, ‖𝓕⁻ (V_child c θ) u‖ ^ 2 := by
        have hAw_eq : A_w = ((bOmega ζ K (Ω c_win θ) u : ℝ) : ℂ) * 𝓕⁻ (V_child c_win θ) u := by
          rw [hFV_eq c_win u, Finset.mul_sum]
          refine Finset.sum_congr rfl fun P hP => ?_
          rw [(Finset.mem_filter.1 hP).2]; ring
        have hbI := bOmega_mem_Icc hζ_nn hζ_int hζ_mass hK_pos (hΩ_meas c_win θ) u
        have h1 : ‖A_w‖ ≤ ‖𝓕⁻ (V_child c_win θ) u‖ := by
          rw [hAw_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg hbI.1]
          exact mul_le_of_le_one_left (norm_nonneg _) hbI.2
        have h2 : ‖A_w‖ ^ 2 ≤ ‖𝓕⁻ (V_child c_win θ) u‖ ^ 2 :=
          sq_le_sq' (by linarith [norm_nonneg A_w, norm_nonneg (𝓕⁻ (V_child c_win θ) u)]) h1
        by_cases hc_mem : c_win ∈ I_child
        · exact h2.trans (Finset.single_le_sum (f := fun c => ‖𝓕⁻ (V_child c θ) u‖ ^ 2)
            (fun _ _ => sq_nonneg _) hc_mem)
        · have hSempty : S_win = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro P hP
            have hm := Finset.mem_filter.1 hP
            exact hc_mem (hm.2 ▸ hcOf_mem P hm.1)
          have hAw0 : A_w = 0 := by dsimp [A_w]; rw [hSempty]; simp
          rw [hAw0, norm_zero, zero_pow two_ne_zero]
          exact Finset.sum_nonneg fun _ _ => sq_nonneg _
      -- Bound `‖B_o‖²` via triangle + off-winning cube check + Cauchy-Schwarz over `P ∈ S_par`!
      have hBo_term : ∀ P ∈ S_off,
          ‖((P.2 : ℝ) : ℂ) * ((bOmega ζ K (Ω (cOf P) θ) u : ℝ) : ℂ) * 𝓕⁻ (v P θ) (u - β P θ)‖ ≤
            |P.2| * (C_M * K ^ (-(M : ℤ)) * ‖𝓕⁻ (v P θ) (u - β P θ)‖ +
              (tailSet P).indicator (fun x => ‖𝓕⁻ (v P θ) (x - β P θ)‖) u) := by
        intro P hPo
        have hP : P ∈ S_par := (Finset.mem_filter.1 hPo).1
        have hne : cOf P ≠ c_win := (Finset.mem_filter.1 hPo).2
        have hbI := bOmega_mem_Icc hζ_nn hζ_int hζ_mass hK_pos (hΩ_meas (cOf P) θ) u
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
          Real.norm_of_nonneg hbI.1, mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg P.2)
        by_cases hfar : K ^ 2 ≤ ‖u - β P θ‖
        · have hmem : u ∈ tailSet P := hfar
          rw [Set.indicator_of_mem hmem]
          have h1 : bOmega ζ K (Ω (cOf P) θ) u * ‖𝓕⁻ (v P θ) (u - β P θ)‖ ≤ ‖𝓕⁻ (v P θ) (u - β P θ)‖ :=
            mul_le_of_le_one_left (norm_nonneg _) hbI.2
          have hnn : 0 ≤ C_M * K ^ (-(M : ℤ)) * ‖𝓕⁻ (v P θ) (u - β P θ)‖ := by positivity
          linarith
        · push Not at hfar
          have hu_cube : ∀ i : Fin 3, (z i : ℝ) * K ^ 2 ≤ u i ∧ u i < ((z i : ℝ) + 1) * K ^ 2 := fun i => by
            dsimp [z]
            constructor
            · exact (le_div_iff₀ (sq_pos_of_pos hK_pos)).1 (Int.floor_le (u i / K ^ 2))
            · exact (div_lt_iff₀ (sq_pos_of_pos hK_pos)).1 (Int.lt_floor_add_one (u i / K ^ 2))
          have hβ_box : ∀ i : Fin 3, ((z i : ℝ) - 1) * K ^ 2 ≤ β P θ i ∧ β P θ i ≤ ((z i : ℝ) + 2) * K ^ 2 := fun i => by
            have hd : |u i - β P θ i| ≤ ‖u - β P θ‖ := by
              simpa [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (u - β P θ) i
            have hab := abs_le.1 (hd.trans hfar.le)
            constructor <;> linarith [(hu_cube i).1, (hu_cube i).2]
          have hbox_sub := hc_win P hP hne hβ_box
          have hball_sub : Metric.closedBall u (K ^ 2) ⊆ Ω (cOf P) θ := by
            intro x hx
            rw [Metric.mem_closedBall, dist_eq_norm] at hx
            refine hbox_sub fun i => ?_
            have hd : |x i - u i| ≤ ‖x - u‖ := by
              simpa [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (x - u) i
            have hab := abs_le.1 (hd.trans hx)
            constructor <;> linarith [(hu_cube i).1, (hu_cube i).2]
          have hb_tail := bOmega_le_tail_of_ball_subset hζ_nn hζ_int hζ_mass hζ_tail_M hK_pos
            (by nlinarith : K ≤ K ^ 2) (hΩ_meas (cOf P) θ) hball_sub
          have hK2K : K ^ 2 / K = K := by field_simp [hK_pos.ne']
          rw [hK2K] at hb_tail
          have hnn : 0 ≤ (tailSet P).indicator (fun x => ‖𝓕⁻ (v P θ) (x - β P θ)‖) u :=
            Set.indicator_nonneg (fun _ _ => norm_nonneg _) u
          linarith [mul_le_mul_of_nonneg_right hb_tail (norm_nonneg (𝓕⁻ (v P θ) (u - β P θ)))]
      have hBo_sq : ‖B_o‖ ^ 2 ≤ (S_par.card : ℝ) * ∑ P ∈ S_par, P.2 ^ 2 *
          (2 * C_M ^ 2 * K ^ (-(2 * M : ℤ)) * ‖𝓕⁻ (v P θ) (u - β P θ)‖ ^ 2 +
           2 * (tailSet P).indicator (fun x => ‖𝓕⁻ (v P θ) (x - β P θ)‖ ^ 2) u) := by
        have h1 : ‖B_o‖ ≤ ∑ P ∈ S_par, |P.2| * (C_M * K ^ (-(M : ℤ)) * ‖𝓕⁻ (v P θ) (u - β P θ)‖ +
            (tailSet P).indicator (fun x => ‖𝓕⁻ (v P θ) (x - β P θ)‖) u) := by
          refine ((norm_sum_le _ _).trans (Finset.sum_le_sum hBo_term)).trans ?_
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ S_par) fun P _ _ =>
            mul_nonneg (abs_nonneg _) (add_nonneg (by positivity) (Set.indicator_nonneg (fun _ _ => norm_nonneg _) u))
        have hlo_Bo : -(∑ P ∈ S_par, |P.2| * (C_M * K ^ (-(M : ℤ)) * ‖𝓕⁻ (v P θ) (u - β P θ)‖ +
            (tailSet P).indicator (fun x => ‖𝓕⁻ (v P θ) (x - β P θ)‖) u)) ≤ ‖B_o‖ := by
          have hnn : 0 ≤ ∑ P ∈ S_par, |P.2| * (C_M * K ^ (-(M : ℤ)) * ‖𝓕⁻ (v P θ) (u - β P θ)‖ +
              (tailSet P).indicator (fun x => ‖𝓕⁻ (v P θ) (x - β P θ)‖) u) :=
            Finset.sum_nonneg fun P _ => mul_nonneg (abs_nonneg P.2) (add_nonneg (by positivity)
              (Set.indicator_nonneg (fun _ _ => norm_nonneg _) u))
          linarith [norm_nonneg B_o]
        have h2 := (sq_le_sq' hlo_Bo h1).trans (sq_sum_le_card_mul_sum_sq S_par _)
        refine h2.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun P _ => ?_) (Nat.cast_nonneg _))
        rw [mul_pow, sq_abs]
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        set x1 : ℝ := C_M * K ^ (-(M : ℤ)) * ‖𝓕⁻ (v P θ) (u - β P θ)‖
        set x2 : ℝ := (tailSet P).indicator (fun x => ‖𝓕⁻ (v P θ) (x - β P θ)‖) u
        have hsq2 : (x1 + x2) ^ 2 ≤ 2 * x1 ^ 2 + 2 * x2 ^ 2 := by nlinarith [sq_nonneg (x1 - x2)]
        have hx1_sq : 2 * x1 ^ 2 = 2 * C_M ^ 2 * K ^ (-(2 * M : ℤ)) * ‖𝓕⁻ (v P θ) (u - β P θ)‖ ^ 2 := by
          dsimp [x1]
          rw [mul_pow, mul_pow, ← zpow_natCast (K ^ (-(M : ℤ))) 2, ← zpow_mul,
            show (-(M : ℤ)) * ((2 : ℕ) : ℤ) = -(2 * M : ℤ) by ring]
          ring
        have hx2_sq : 2 * x2 ^ 2 = 2 * (tailSet P).indicator (fun x => ‖𝓕⁻ (v P θ) (x - β P θ)‖ ^ 2) u := by
          dsimp [x2]; by_cases hm : u ∈ tailSet P <;> simp [Set.indicator, hm]
        linarith
      rw [hsplit_S]
      exact hyoung.trans (add_le_add
        (mul_le_mul_of_nonneg_left hAw_le (by positivity))
        (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hBo_sq (by positivity)))
    -- Integrate `hpt_u` over `u : Space 3`!
    have hint_FW : Integrable (fun u : Space 3 => ‖𝓕⁻ (W_sum θ) u‖ ^ 2) volume := by
      let f_S : SchwartzMap (Space 3) ℂ := (hW_cs θ hθ).toSchwartzMap (hW_cd θ hθ)
      let g_S : SchwartzMap (Space 3) ℂ := 𝓕⁻ f_S
      have hwS : 𝓕⁻ (W_sum θ) = fun u => g_S u := by
        ext u; change 𝓕⁻ (fun ξ => f_S ξ) u = (𝓕⁻ f_S) u; rw [SchwartzMap.fourierInv_coe]
      rw [hwS]
      exact (SchwartzMap.memLp g_S 2 (by norm_num) volume).norm.integrable_sq
    have hint_FV : ∀ c, Integrable (fun u : Space 3 => ‖𝓕⁻ (V_child c θ) u‖ ^ 2) volume := by
      intro c
      let f_S : SchwartzMap (Space 3) ℂ := (hV_cs c θ hθ).toSchwartzMap (hV_cd c θ hθ)
      let g_S : SchwartzMap (Space 3) ℂ := 𝓕⁻ f_S
      have hvS : 𝓕⁻ (V_child c θ) = fun u => g_S u := by
        ext u; change 𝓕⁻ (fun ξ => f_S ξ) u = (𝓕⁻ f_S) u; rw [SchwartzMap.fourierInv_coe]
      rw [hvS]
      exact (SchwartzMap.memLp g_S 2 (by norm_num) volume).norm.integrable_sq
    have hint_Fv_sh : ∀ P ∈ S_par, Integrable (fun u : Space 3 => ‖𝓕⁻ (v P θ) (u - β P θ)‖ ^ 2) volume := by
      intro P hP
      let f_S : SchwartzMap (Space 3) ℂ := (hv_props P hP θ hθ).2.1.toSchwartzMap (hv_props P hP θ hθ).1
      let g_S : SchwartzMap (Space 3) ℂ := 𝓕⁻ f_S
      have hvS : 𝓕⁻ (v P θ) = fun u => g_S u := by
        ext u; change 𝓕⁻ (fun ξ => f_S ξ) u = (𝓕⁻ f_S) u; rw [SchwartzMap.fourierInv_coe]
      have h0 : Integrable (fun u : Space 3 => ‖𝓕⁻ (v P θ) u‖ ^ 2) volume := by
        rw [hvS]
        exact (SchwartzMap.memLp g_S 2 (by norm_num) volume).norm.integrable_sq
      exact h0.comp_sub_right (β P θ)
    have hint_tail : ∀ P ∈ S_par, Integrable (fun u : Space 3 =>
        (tailSet P).indicator (fun x => ‖𝓕⁻ (v P θ) (x - β P θ)‖ ^ 2) u) volume := fun P hP =>
      (hint_Fv_sh P hP).indicator ((isClosed_le continuous_const (continuous_id.sub continuous_const).norm).measurableSet)
    have hint_R1 : Integrable (fun u : Space 3 => (1 + H ^ (-2 : ℤ)) * ∑ c ∈ I_child, ‖𝓕⁻ (V_child c θ) u‖ ^ 2) volume :=
      (integrable_finset_sum' _ fun c _ => hint_FV c).const_mul _
    have hint_R2_P : ∀ P ∈ S_par, Integrable (fun u : Space 3 =>
        P.2 ^ 2 * (2 * C_M ^ 2 * K ^ (-(2 * M : ℤ)) * ‖𝓕⁻ (v P θ) (u - β P θ)‖ ^ 2 +
          2 * (tailSet P).indicator (fun x => ‖𝓕⁻ (v P θ) (x - β P θ)‖ ^ 2) u)) volume := fun P hP =>
      (((hint_Fv_sh P hP).const_mul _).add ((hint_tail P hP).const_mul _)).const_mul _
    have hint_R2 : Integrable (fun u : Space 3 =>
        (1 + H ^ 2) * (S_par.card : ℝ) * ∑ P ∈ S_par, P.2 ^ 2 *
          (2 * C_M ^ 2 * K ^ (-(2 * M : ℤ)) * ‖𝓕⁻ (v P θ) (u - β P θ)‖ ^ 2 +
           2 * (tailSet P).indicator (fun x => ‖𝓕⁻ (v P θ) (x - β P θ)‖ ^ 2) u)) volume :=
      (integrable_finset_sum' _ hint_R2_P).const_mul _
    refine (integral_mono hint_FW (hint_R1.add hint_R2) hpt_u).trans ?_
    dsimp only [Pi.add_apply]
    rw [integral_add hint_R1 hint_R2, integral_const_mul, integral_const_mul,
      integral_finset_sum' _ fun c _ => hint_FV c,
      integral_finset_sum' _ hint_R2_P]
    refine add_le_add ?_ ?_
    · refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ => le_of_eq ?_) (by positivity)
      have hV_int : Integrable (V_child c θ) volume := (hV_cd c θ hθ).continuous.integrable_of_hasCompactSupport (hV_cs c θ hθ)
      have hV_L2 : MemLp (V_child c θ) 2 volume :=
        (memLp_two_iff_integrable_sq_norm hV_int.aestronglyMeasurable).2
          (((continuous_pow 2).comp (hV_cd c θ hθ).continuous.norm).integrable_of_hasCompactSupport (μ := volume)
            ((hV_cs c θ hθ).norm.comp_left (g := fun x : ℝ => x ^ 2) (by norm_num)))
      exact integral_norm_sq_fourierInv_3d (V_child c θ) hV_int hV_L2
    · refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun P hP => ?_) (by positivity)
      rw [integral_const_mul, integral_add ((hint_Fv_sh P hP).const_mul _) ((hint_tail P hP).const_mul _),
        integral_const_mul, integral_const_mul]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      refine add_le_add ?_ ?_
      · have hv_int : Integrable (v P θ) volume := (hv_props P hP θ hθ).1.continuous.integrable_of_hasCompactSupport (hv_props P hP θ hθ).2.1
        have hv_L2 : MemLp (v P θ) 2 volume :=
          (memLp_two_iff_integrable_sq_norm hv_int.aestronglyMeasurable).2
            (((continuous_pow 2).comp (hv_props P hP θ hθ).1.continuous.norm).integrable_of_hasCompactSupport (μ := volume)
              ((hv_props P hP θ hθ).2.1.norm.comp_left (g := fun x : ℝ => x ^ 2) (by norm_num)))
        rw [integral_sub_right_eq_self (fun x => ‖𝓕⁻ (v P θ) x‖ ^ 2) (β P θ),
          integral_norm_sq_fourierInv_3d (v P θ) hv_int hv_L2]
      · rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num : (0 : ℝ) ≤ 2)
        have hrew : (fun u : Space 3 => (tailSet P).indicator (fun x => ‖𝓕⁻ (v P θ) (x - β P θ)‖ ^ 2) u) =
            fun u => ({y : Space 3 | K ^ 2 ≤ ‖y‖}).indicator (fun y => ‖𝓕⁻ (v P θ) y‖ ^ 2) (u - β P θ) := by
          ext u; by_cases hm : K ^ 2 ≤ ‖u - β P θ‖ <;> simp [Set.indicator, tailSet, hm]
        rw [hrew, integral_sub_right_eq_self _ (β P θ),
          integral_indicator ((isClosed_le continuous_const continuous_norm).measurableSet)]
        exact hv_tail P hP θ hθ
  -- Step 3: For each `c ∈ I_child`, show `A⁻² ∑_{θ ∈ Θ} ∫_ξ ‖V_child c θ ξ‖² = ∫_{(ω_sph, ρ)} ‖∑_{P ∈ C_c} polarDensity P (h P)‖²`!
  have hstep3 : ∀ c ∈ I_child,
      A ^ (-2 : ℤ) * ∑ θ ∈ Θ, ∫ ξ : Space 3, ‖V_child c θ ξ‖ ^ 2 =
        ∫ p : Metric.sphere (0 : Space 3) 1 × ℝ,
          ‖∑ P ∈ S_par.filter (fun P => cOf P = c), Assembly3DProp63L1.polarDensity P (h P) p‖ ^ 2
            ∂((volume : Measure (Space 3)).toSphere.prod volume) := by
    intro c _
    let Sc := S_par.filter (fun P => cOf P = c)
    have hSc_sub : Sc ⊆ S_par := Finset.filter_subset _ S_par
    have hh_supp3 : ∀ P ∈ Sc, ∀ ρ ∉ Icc (c₀ / 3) (2 * C₀ + 1), ∀ u, h P ρ u = 0 :=
      fun P hP ρ hρ u => hh_supp P (hSc_sub hP) ρ (fun h1 => hρ ⟨by linarith [h1.1], by linarith [h1.2]⟩) u
    rw [integral_prod_symm _ (hpol_int Sc h (fun P hP => hh_cd P (hSc_sub hP)) hh_supp3)]
    -- Prove equality for each `θ ∈ Θ` slice-by-slice in `ρ` via `sphere_hemisphere_integral_real`!
    have hth_eq : ∀ θ ∈ Θ,
        A ^ (-2 : ℤ) * ∫ ξ : Space 3, ‖V_child c θ ξ‖ ^ 2 =
          ∫ ρ : ℝ, ∫ ω_sph : Metric.sphere (0 : Space 3) 1,
            (lam θ (ω_sph : Space 3)) ^ 2 *
              ‖∑ P ∈ Sc, Assembly3DProp63L1.polarDensity P (h P) (ω_sph, ρ)‖ ^ 2
                ∂(volume : Measure (Space 3)).toSphere := by
      intro θ hθ
      have hV_int_sq : Integrable (fun ξ : Space 3 => ‖V_child c θ ξ‖ ^ 2) volume :=
        ((continuous_pow 2).comp (hV_cd c θ hθ).continuous.norm).integrable_of_hasCompactSupport
          ((hV_cs c θ hθ).norm.comp_left (g := fun x : ℝ => x ^ 2) (by norm_num))
      rw [integral_space3_eq_iterated_chartW _ hV_int_sq, ← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ρ => ?_)
      have hθ1 : ‖θ‖ = 1 := mem_sphere_zero_iff_norm.1 (hΘ.1 θ hθ)
      have he1 : ‖e₁ θ‖ = 1 := (hFr θ hθ).1
      have he2 : ‖e₂ θ‖ = 1 := (hFr θ hθ).2.1
      have h12 : inner ℝ (e₁ θ) (e₂ θ) = 0 := (hFr θ hθ).2.2.1
      have h1θ : inner ℝ (e₁ θ) θ = 0 := (hFr θ hθ).2.2.2.1
      have h2θ : inner ℝ (e₂ θ) θ = 0 := (hFr θ hθ).2.2.2.2.1
      have hfr := (hFr θ hθ).2.2.2.2.2
      by_cases hρ : ρ ∈ Icc (c₀ / 2) (2 * C₀)
      · have hρ_pos : 0 < ρ := by linarith [hρ.1]
        let f_sph : Space 3 → ℝ := fun u =>
          (lam θ u) ^ 2 *
            ‖∑ P ∈ Sc, ((P.2 : ℝ) : ℂ) * ePhase (-(ρ * piProj u P)) * h P ρ u‖ ^ 2
        have hf_cont : Continuous f_sph := by
          refine ((hlam_cd θ hθ).continuous.pow 2).mul ((continuous_finset_sum' Sc fun P hP => ?_).norm.pow 2)
          have hpi : Continuous (fun u : Space 3 => piProj u P) := by
            unfold piProj; exact continuous_const.add (continuous_inner.comp (continuous_const.prodMk continuous_id))
          exact (continuous_const.mul (continuous_ePhase.comp (continuous_const.mul hpi).neg)).mul
            ((hh_cd P (hSc_sub hP)).continuous.comp (continuous_const.prodMk continuous_id))
        have hf_supp : ∀ u ∈ unitSphere 3, 2 / A < ‖u - θ‖ → f_sph u = 0 := fun u _ hgt => by
          dsimp [f_sph]; rw [hlam_supp θ hθ u hgt.le]; simp
        change A ^ (-2 : ℤ) * ∫ w_pt : EuclideanSpace ℝ (Fin 2), ‖V_child c θ (toL3 ![ρ, w_pt 0, w_pt 1])‖ ^ 2 =
          ∫ ω_sph : Metric.sphere (0 : Space 3) 1, f_sph (ω_sph : Space 3)
            ∂(volume : Measure (Space 3)).toSphere
        rw [sphere_hemisphere_integral_real hArch hθ1 he1 he2 h12 h1θ h2θ hA hρ_pos f_sph hf_cont hf_supp]
        congr 1
        refine integral_congr_ae (Filter.Eventually.of_forall fun w_pt => ?_)
        dsimp only
        let ξ := toL3 ![ρ, w_pt 0, w_pt 1]
        have hξ0 : ξ 0 = ρ := rfl
        have hcw : chartW ξ = w_pt := by ext i; fin_cases i <;> rfl
        by_cases hw : ‖w_pt‖ < A * ρ / 2
        · rw [if_pos hw]
          have hdom_w : (ξ 1 ^ 2 + ξ 2 ^ 2) / (A * ξ 0) ^ 2 < 1 := by
            have hAρ : 0 < A * ρ := mul_pos hA_pos hρ_pos
            have h1 : ‖w_pt‖ ^ 2 < (A * ρ / 2) ^ 2 := pow_lt_pow_left₀ hw (norm_nonneg _) two_ne_zero
            have hwsq : ξ 1 ^ 2 + ξ 2 ^ 2 = ‖w_pt‖ ^ 2 := by rw [← hcw, chartW_norm_sq]
            rw [hξ0, hwsq, div_lt_one (sq_pos_of_pos hAρ)]
            nlinarith [sq_pos_of_pos hAρ, show (A * ρ / 2) ^ 2 = (1 / 4 : ℝ) * (A * ρ) ^ 2 by ring]
          by_cases hcone : ξ 1 ^ 2 + ξ 2 ^ 2 ≤ (3 * ρ) ^ 2
          · have hρ4 : ξ 0 ∈ Icc (c₀ / 4) (2 * C₀ + 2) := ⟨by rw [hξ0]; linarith [hρ.1], by rw [hξ0]; linarith [hρ.2]⟩
            have hj_sq : jHalfAux (ξ, A⁻¹) ^ 2 = J_A A ρ w_pt := by
              rw [jHalfAux_eq A hA_pos ξ (by rwa [hξ0]) hdom_w, hξ0, hcw]
              have hJ_nn : 0 ≤ J_A A ρ w_pt := by
                unfold J_A
                have hwsq : ξ 1 ^ 2 + ξ 2 ^ 2 = ‖w_pt‖ ^ 2 := by rw [← hcw, chartW_norm_sq]
                have hdom_w' : ‖w_pt‖ ^ 2 / (A * ρ) ^ 2 < 1 := by rwa [← hwsq, ← hξ0]
                exact mul_nonneg (zpow_nonneg hρ_pos.le _) (Real.rpow_nonneg (by linarith) _)
              rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hJ_nn]; norm_num
            -- Exact algebraic equality `V_child c θ ξ = ePhase (ρ * piProj ω P_*) * jHalfAux * lam θ ω * ∑ P ∈ Sc, ...`
            have hV_eq : V_child c θ ξ =
                ePhase (ρ * piProj (ω_chart A ρ θ (e₁ θ) (e₂ θ) w_pt) P_star) *
                ((jHalfAux (ξ, A⁻¹) : ℝ) : ℂ) * ((lam θ (ω_chart A ρ θ (e₁ θ) (e₂ θ) w_pt) : ℝ) : ℂ) *
                ∑ P ∈ Sc, ((P.2 : ℝ) : ℂ) * ePhase (-(ρ * piProj (ω_chart A ρ θ (e₁ θ) (e₂ θ) w_pt) P)) *
                  h P ρ (ω_chart A ρ θ (e₁ θ) (e₂ θ) w_pt) := by
              dsimp [V_child, v]; rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun P _ => ?_
              unfold vChart
              rw [if_pos ⟨hρ4, by rwa [hξ0]⟩]
              have hom_eq : chartOmega A θ (e₁ θ) (e₂ θ) ξ = ω_chart A ρ θ (e₁ θ) (e₂ θ) w_pt := by
                unfold chartOmega; rw [hξ0, hcw]
              rw [hom_eq, hξ0]
              have hph := chart_phase_identity P P_star A hA_pos θ (e₁ θ) (e₂ θ) h12 h1θ h2θ he1 he2 hθ1 hfr ξ hρ_pos
              rw [hom_eq, hξ0] at hph
              have hpi_sub : piProj (ω_chart A ρ θ (e₁ θ) (e₂ θ) w_pt) P =
                  piProj (ω_chart A ρ θ (e₁ θ) (e₂ θ) w_pt) P_star + piProj (ω_chart A ρ θ (e₁ θ) (e₂ θ) w_pt) (P - P_star) := by
                unfold piProj; simp only [Prod.fst_sub, Prod.snd_sub, inner_sub_left]; ring
              have hep : ePhase (-inner ℝ ξ (β P θ)) * ePhase (-chartQPhase P P_star A θ ξ) =
                  ePhase (ρ * piProj (ω_chart A ρ θ (e₁ θ) (e₂ θ) w_pt) P_star) *
                    ePhase (-(ρ * piProj (ω_chart A ρ θ (e₁ θ) (e₂ θ) w_pt) P)) := by
                rw [← ePhase_add, ← ePhase_add]; congr 1
                rw [hpi_sub]; dsimp [β]; linarith
              calc ((P.2 : ℝ) : ℂ) * ePhase (-inner ℝ ξ (β P θ)) *
                    (((jHalfAux (ξ, A⁻¹) : ℝ) : ℂ) * ((lam θ (ω_chart A ρ θ (e₁ θ) (e₂ θ) w_pt) : ℝ) : ℂ) *
                      ePhase (-chartQPhase P P_star A θ ξ) * h P ρ (ω_chart A ρ θ (e₁ θ) (e₂ θ) w_pt))
                  = ((jHalfAux (ξ, A⁻¹) : ℝ) : ℂ) * ((lam θ (ω_chart A ρ θ (e₁ θ) (e₂ θ) w_pt) : ℝ) : ℂ) *
                    ((P.2 : ℝ) : ℂ) * (ePhase (-inner ℝ ξ (β P θ)) * ePhase (-chartQPhase P P_star A θ ξ)) *
                    h P ρ (ω_chart A ρ θ (e₁ θ) (e₂ θ) w_pt) := by ring
                _ = ((jHalfAux (ξ, A⁻¹) : ℝ) : ℂ) * ((lam θ (ω_chart A ρ θ (e₁ θ) (e₂ θ) w_pt) : ℝ) : ℂ) *
                    ((P.2 : ℝ) : ℂ) * (ePhase (ρ * piProj (ω_chart A ρ θ (e₁ θ) (e₂ θ) w_pt) P_star) *
                      ePhase (-(ρ * piProj (ω_chart A ρ θ (e₁ θ) (e₂ θ) w_pt) P))) *
                    h P ρ (ω_chart A ρ θ (e₁ θ) (e₂ θ) w_pt) := by rw [hep]
                _ = _ := by ring
            rw [hV_eq, norm_mul, norm_mul, norm_mul, ePhase_norm, one_mul, Complex.norm_real, Complex.norm_real,
              Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs, hj_sq]
            dsimp [f_sph]; ring
          · -- Outside cone `‖w_pt‖ > 3 ρ`: BOTH `V_child c θ ξ = 0` AND `lam θ (ω_chart ...) = 0`!
            push Not at hcone
            have hV0 : V_child c θ ξ = 0 := Finset.sum_eq_zero fun P hP => by
              have hv0 := (hv_props P (hSc_sub hP) θ hθ).2.2 ξ (fun h1 => by rw [hξ0] at h1; nlinarith [h1.2, sq_pos_of_pos hρ_pos])
              rw [hv0, mul_zero]
            have hlam0 : lam θ (ω_chart A ρ θ (e₁ θ) (e₂ θ) w_pt) = 0 := by
              refine hlam_supp θ hθ _ ?_
              have hdist : 2 / A ≤ ‖ω_chart A ρ θ (e₁ θ) (e₂ θ) w_pt - θ‖ := by
                let u := ω_chart A ρ θ (e₁ θ) (e₂ θ) w_pt - θ
                have hθ1' : inner ℝ θ (e₁ θ) = 0 := by rw [real_inner_comm]; exact h1θ
                have hθ2' : inner ℝ θ (e₂ θ) = 0 := by rw [real_inner_comm]; exact h2θ
                have h21' : inner ℝ (e₂ θ) (e₁ θ) = 0 := by rw [real_inner_comm]; exact h12
                have hu1 : inner ℝ u (e₁ θ) = w_pt 0 / (A * ρ) := by
                  dsimp [u]; unfold ω_chart
                  rw [inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
                    inner_add_left, real_inner_smul_left, real_inner_smul_left, hθ1', real_inner_self_eq_norm_sq, he1, h21']; ring
                have hu2 : inner ℝ u (e₂ θ) = w_pt 1 / (A * ρ) := by
                  dsimp [u]; unfold ω_chart
                  rw [inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
                    inner_add_left, real_inner_smul_left, real_inner_smul_left, hθ2', real_inner_self_eq_norm_sq, he2, h12]; ring
                have hbessel : inner ℝ u (e₁ θ) ^ 2 + inner ℝ u (e₂ θ) ^ 2 ≤ ‖u‖ ^ 2 := by
                  have h0 : 0 ≤ ‖u - inner ℝ u (e₁ θ) • e₁ θ - inner ℝ u (e₂ θ) • e₂ θ‖ ^ 2 := sq_nonneg _
                  rw [← real_inner_self_eq_norm_sq] at h0
                  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
                    real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs, he1, he2, mul_one, sq_abs,
                    h12, h21', real_inner_comm u (e₁ θ), real_inner_comm u (e₂ θ)] at h0
                  nlinarith
                have hsq : (2 / A) ^ 2 ≤ ‖u‖ ^ 2 := by
                  rw [hu1, hu2] at hbessel
                  have h1 : (2 / A) ^ 2 ≤ (w_pt 0 / (A * ρ)) ^ 2 + (w_pt 1 / (A * ρ)) ^ 2 := by
                    rw [div_pow, div_pow, div_pow, ← add_div, div_le_div_iff₀ (sq_pos_of_pos hA_pos)
                      (sq_pos_of_pos (mul_pos hA_pos hρ_pos))]
                    have hw12 : w_pt 0 ^ 2 + w_pt 1 ^ 2 = ξ 1 ^ 2 + ξ 2 ^ 2 := rfl
                    rw [hw12]; nlinarith [sq_pos_of_pos hA_pos, sq_pos_of_pos hρ_pos]
                  linarith
                exact le_of_sq_le_sq hsq (norm_nonneg u)
              exact hdist
            rw [hV0]; dsimp [f_sph]; rw [hlam0]; simp
        · rw [if_neg hw]
          push Not at hw
          have hV0 : V_child c θ ξ = 0 := Finset.sum_eq_zero fun P hP => by
            have hv0 := (hv_props P (hSc_sub hP) θ hθ).2.2 ξ (fun h1 => by
              rw [hξ0] at h1
              have hwsq : ξ 1 ^ 2 + ξ 2 ^ 2 = ‖w_pt‖ ^ 2 := by rw [← hcw, chartW_norm_sq]
              rw [hwsq] at h1
              have h10 : (10 * ρ) ^ 2 ≤ ‖w_pt‖ ^ 2 := pow_le_pow_left₀ (by linarith) (by nlinarith) 2
              nlinarith [sq_pos_of_pos hρ_pos])
            rw [hv0, mul_zero]
          rw [hV0]; simp
      · -- `ρ ∉ [c₀/2, 2 C₀]`: both sides are `0`!
        have hL0 : ∀ w_pt : EuclideanSpace ℝ (Fin 2), ‖V_child c θ (toL3 ![ρ, w_pt 0, w_pt 1])‖ ^ 2 = 0 := fun w_pt => by
          have hV0 : V_child c θ (toL3 ![ρ, w_pt 0, w_pt 1]) = 0 := Finset.sum_eq_zero fun P hP => by
            have hv0 := (hv_props P (hSc_sub hP) θ hθ).2.2 (toL3 ![ρ, w_pt 0, w_pt 1]) (fun h1 => hρ h1.1)
            rw [hv0, mul_zero]
          rw [hV0]; simp
        have hR0 : ∀ ω_sph : Metric.sphere (0 : Space 3) 1,
            (lam θ (ω_sph : Space 3)) ^ 2 * ‖∑ P ∈ Sc, Assembly3DProp63L1.polarDensity P (h P) (ω_sph, ρ)‖ ^ 2 = 0 := fun ω_sph => by
          have hs0 : ∑ P ∈ Sc, Assembly3DProp63L1.polarDensity P (h P) (ω_sph, ρ) = 0 :=
            Finset.sum_eq_zero fun P hP => by unfold Assembly3DProp63L1.polarDensity; rw [hh_supp P (hSc_sub hP) ρ hρ]; simp
          rw [hs0]; simp
        simp_rw [hL0, hR0, integral_zero, mul_zero]
    -- Sum `hth_eq` over `θ ∈ Θ` and use `∑ θ ∈ Θ, (lam θ ω_sph)² = 1`!
    rw [Finset.mul_sum]
    have hsum_eq : ∑ θ ∈ Θ, A ^ (-2 : ℤ) * ∫ ξ : Space 3, ‖V_child c θ ξ‖ ^ 2 =
        ∑ θ ∈ Θ, ∫ ρ : ℝ, ∫ ω_sph : Metric.sphere (0 : Space 3) 1,
          (lam θ (ω_sph : Space 3)) ^ 2 * ‖∑ P ∈ Sc, Assembly3DProp63L1.polarDensity P (h P) (ω_sph, ρ)‖ ^ 2
            ∂(volume : Measure (Space 3)).toSphere := Finset.sum_congr rfl fun θ hθ => hth_eq θ hθ
    rw [hsum_eq]
    have hint_th_c : ∀ θ ∈ Θ, Integrable (fun ρ : ℝ => ∫ ω_sph : Metric.sphere (0 : Space 3) 1,
        (lam θ (ω_sph : Space 3)) ^ 2 * ‖∑ P ∈ Sc, Assembly3DProp63L1.polarDensity P (h P) (ω_sph, ρ)‖ ^ 2
          ∂(volume : Measure (Space 3)).toSphere) volume := by
      intro θ hθ
      have hc_p : Continuous (fun p : Metric.sphere (0 : Space 3) 1 × ℝ =>
          (lam θ (p.1 : Space 3)) ^ 2 * ‖∑ P ∈ Sc, Assembly3DProp63L1.polarDensity P (h P) p‖ ^ 2) :=
        (((hlam_cd θ hθ).continuous.comp (continuous_subtypeVal.comp continuous_fst)).pow 2).mul
          (hpol_cont Sc h (fun P hP => hh_cd P (hSc_sub hP)))
      have hK : IsCompact ((Set.univ : Set (Metric.sphere (0 : Space 3) 1)) ×ˢ Icc (c₀ / 3) (2 * C₀ + 1)) :=
        isCompact_univ.prod isCompact_Icc
      have hcs_p : HasCompactSupport (fun p : Metric.sphere (0 : Space 3) 1 × ℝ =>
          (lam θ (p.1 : Space 3)) ^ 2 * ‖∑ P ∈ Sc, Assembly3DProp63L1.polarDensity P (h P) p‖ ^ 2) := by
        refine HasCompactSupport.of_support_subset_isCompact hK fun p hp => ?_
        simp only [Function.mem_support, ne_eq] at hp
        refine ⟨Set.mem_univ _, ?_⟩
        by_contra hnot
        apply hp
        have hs0 : ∑ P ∈ Sc, Assembly3DProp63L1.polarDensity P (h P) p = 0 :=
          Finset.sum_eq_zero fun P hP => by unfold Assembly3DProp63L1.polarDensity; rw [hh_supp3 P hP p.2 hnot]; simp
        rw [hs0]; simp
      exact (hc_p.integrable_of_hasCompactSupport hcs_p).integral_prod_right
    rw [← integral_finset_sum' _ hint_th_c]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ρ => ?_)
    dsimp only
    have hint_sph_c : ∀ θ ∈ Θ, Integrable (fun ω_sph : Metric.sphere (0 : Space 3) 1 =>
        (lam θ (ω_sph : Space 3)) ^ 2 * ‖∑ P ∈ Sc, Assembly3DProp63L1.polarDensity P (h P) (ω_sph, ρ)‖ ^ 2)
        (volume : Measure (Space 3)).toSphere := fun θ hθ =>
      ((((hlam_cd θ hθ).continuous.comp continuous_subtypeVal).pow 2).mul
        ((hpol_cont Sc h (fun P hP => hh_cd P (hSc_sub hP))).comp (continuous_id.prodMk continuous_const))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [← integral_finset_sum' _ hint_sph_c]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω_sph => ?_)
    dsimp only
    rw [← Finset.sum_mul, hlam_sq (ω_sph : Space 3) ω_sph.2, one_mul]
  -- Combine Steps 1, 2, 3!
  refine hstep1.trans ?_
  calc A ^ (-2 : ℤ) * ∑ θ ∈ Θ, ∫ ξ : Space 3, ‖W_sum θ ξ‖ ^ 2
      ≤ A ^ (-2 : ℤ) * ∑ θ ∈ Θ,
          (((1 + H ^ (-2 : ℤ)) * ∑ c ∈ I_child, ∫ ξ : Space 3, ‖V_child c θ ξ‖ ^ 2) +
           (1 + H ^ 2) * (S_par.card : ℝ) * ∑ P ∈ S_par, P.2 ^ 2 *
             (2 * C_M ^ 2 * K ^ (-(2 * M : ℤ)) * (∫ ξ : Space 3, ‖v P θ ξ‖ ^ 2) +
              2 * K ^ (-(8 * J' : ℤ)) * H_norm_sq J' (v P θ))) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hstep2_th) (zpow_nonneg hA_pos.le _)
    _ = ((1 + H ^ (-2 : ℤ)) * ∑ c ∈ I_child, (A ^ (-2 : ℤ) * ∑ θ ∈ Θ, ∫ ξ : Space 3, ‖V_child c θ ξ‖ ^ 2)) +
        (1 + H ^ 2) * (S_par.card : ℝ) * ∑ P ∈ S_par, P.2 ^ 2 *
          (2 * C_M ^ 2 * K ^ (-(2 * M : ℤ)) * (A ^ (-2 : ℤ) * ∑ θ ∈ Θ, ∫ ξ : Space 3, ‖v P θ ξ‖ ^ 2) +
           2 * K ^ (-(8 * J' : ℤ)) * (A ^ (-2 : ℤ) * ∑ θ ∈ Θ, H_norm_sq J' (v P θ))) := by
        rw [Finset.sum_add_distrib, mul_add]
        congr 1
        · rw [← Finset.mul_sum, Finset.sum_comm, ← mul_assoc, mul_comm (A ^ (-2 : ℤ)), mul_assoc, Finset.mul_sum]
        · rw [← Finset.mul_sum, ← mul_assoc, mul_comm (A ^ (-2 : ℤ)), mul_assoc, Finset.mul_sum]
          congr 1
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun P _ => ?_
          have hterm : ∀ θ : Space 3,
              A ^ (-2 : ℤ) * (P.2 ^ 2 * ((2 * C_M ^ 2 * K ^ (-(2 * M : ℤ)) * ∫ ξ : Space 3, ‖v P θ ξ‖ ^ 2) +
                2 * K ^ (-(8 * J' : ℤ)) * H_norm_sq J' (v P θ))) =
              P.2 ^ 2 * (2 * C_M ^ 2 * K ^ (-(2 * M : ℤ)) * (A ^ (-2 : ℤ) * ∫ ξ : Space 3, ‖v P θ ξ‖ ^ 2)) +
              P.2 ^ 2 * (2 * K ^ (-(8 * J' : ℤ)) * (A ^ (-2 : ℤ) * H_norm_sq J' (v P θ))) := fun θ => by ring
          simp_rw [hterm]
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
            ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
          ring
    _ = _ := by
        congr 1; congr 1
        exact Finset.sum_congr rfl fun c hc => hstep3 c hc

/-- For any smooth compactly supported `w : Space 3 → ℂ` and `k ≤ m`:
`∫ ‖iteratedFDeriv ℝ k w ξ‖² dξ ≤ (6 π)^{2 k} * Sob_sq m w`. -/
lemma integral_iteratedFDeriv_sq_le_Sob_sq (k m : ℕ) (hkm : k ≤ m)
    (w : Space 3 → ℂ) (hw_cd : ContDiff ℝ (∞ : WithTop ℕ∞) w) (hw_cs : HasCompactSupport w) :
    (∫ ξ : Space 3, ‖iteratedFDeriv ℝ k w ξ‖ ^ 2) ≤ (6 * Real.pi) ^ (2 * k) * Sob_sq m w := by
  let w_S : SchwartzMap (Space 3) ℂ := hw_cs.toSchwartzMap hw_cd
  let g_S : SchwartzMap (Space 3) ℂ := 𝓕⁻ w_S
  have hw_eq : w = 𝓕 (fun u : Space 3 => g_S u) := by
    ext ξ
    have h1 : 𝓕 (fun u : Space 3 => g_S u) ξ = (𝓕 g_S) ξ := by rw [SchwartzMap.fourier_coe]
    have h2 := congr_arg (fun f : SchwartzMap (Space 3) ℂ => f ξ)
      (FourierTransform.fourier_fourierInv_eq (E := SchwartzMap (Space 3) ℂ) (F := SchwartzMap (Space 3) ℂ) w_S)
    rw [h1]; exact h2.symm
  have hg_eq : ∀ u : Space 3, 𝓕⁻ w u = g_S u := fun u => by
    change 𝓕⁻ (fun ξ => w_S ξ) u = (𝓕⁻ w_S) u
    rw [SchwartzMap.fourierInv_coe]
  have hg_mom : ∀ j : ℕ, Integrable (fun u : Space 3 => ‖u‖ ^ j * ‖g_S u‖) volume := fun j =>
    g_S.integrable_pow_mul volume j
  have hg_sob : ∀ j : ℕ, Integrable (fun u : Space 3 => (1 + ‖u‖ ^ 2) ^ j * ‖g_S u‖ ^ 2) volume := by
    intro j
    obtain ⟨C₀', hC₀'⟩ := g_S.decay' 0 0
    obtain ⟨C₁', hC₁'⟩ := g_S.decay' (2 * j) 0
    let B : ℝ := (2 : ℝ) ^ j * (max C₀' 0 + max C₁' 0)
    have h0 : Integrable (fun u : Space 3 => ‖g_S u‖) volume := (g_S.integrable (μ := volume)).norm
    refine (h0.const_mul B).mono'
      (((continuous_const.add (continuous_norm.pow 2)).pow j).mul (g_S.continuous.norm.pow 2)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun u => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    have hbd : (1 + ‖u‖ ^ 2) ^ j * ‖g_S u‖ ≤ B := by
      by_cases hu : ‖u‖ ≤ 1
      · have h1 : (1 + ‖u‖ ^ 2) ^ j ≤ (2 : ℝ) ^ j :=
          pow_le_pow_left₀ (by positivity) (by nlinarith [norm_nonneg u]) j
        have h2 : ‖g_S u‖ ≤ max C₀' 0 := by
          have hd := hC₀' u; rw [pow_zero, one_mul, norm_iteratedFDeriv_zero] at hd
          exact hd.trans (le_max_left _ _)
        calc (1 + ‖u‖ ^ 2) ^ j * ‖g_S u‖ ≤ (2 : ℝ) ^ j * max C₀' 0 :=
              mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
          _ ≤ B := by dsimp [B]; nlinarith [le_max_right C₁' 0, pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) j]
      · push Not at hu
        have h1 : (1 + ‖u‖ ^ 2) ^ j ≤ (2 : ℝ) ^ j * ‖u‖ ^ (2 * j) := by
          have hsq : 1 + ‖u‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 := by nlinarith
          calc (1 + ‖u‖ ^ 2) ^ j ≤ (2 * ‖u‖ ^ 2) ^ j := pow_le_pow_left₀ (by positivity) hsq j
            _ = (2 : ℝ) ^ j * ‖u‖ ^ (2 * j) := by rw [mul_pow, ← pow_mul]
        have h2 : ‖u‖ ^ (2 * j) * ‖g_S u‖ ≤ max C₁' 0 := by
          have hd := hC₁' u; rw [norm_iteratedFDeriv_zero] at hd
          exact hd.trans (le_max_left _ _)
        calc (1 + ‖u‖ ^ 2) ^ j * ‖g_S u‖ ≤ ((2 : ℝ) ^ j * ‖u‖ ^ (2 * j)) * ‖g_S u‖ :=
              mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
          _ = (2 : ℝ) ^ j * (‖u‖ ^ (2 * j) * ‖g_S u‖) := by ring
          _ ≤ (2 : ℝ) ^ j * max C₁' 0 := mul_le_mul_of_nonneg_left h2 (by positivity)
          _ ≤ B := by dsimp [B]; nlinarith [le_max_right C₀' 0, pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) j]
    calc (1 + ‖u‖ ^ 2) ^ j * ‖g_S u‖ ^ 2
        = ((1 + ‖u‖ ^ 2) ^ j * ‖g_S u‖) * ‖g_S u‖ := by ring
      _ ≤ B * ‖g_S u‖ := mul_le_mul_of_nonneg_right hbd (norm_nonneg _)
  conv_lhs => rw [hw_eq]
  refine (integral_norm_iteratedFDeriv_fourier_sq_le k (fun u => g_S u) g_S.continuous.aestronglyMeasurable
    hg_mom (hg_sob k)).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  unfold Sob_sq
  simp_rw [hg_eq]
  exact integral_mono (hg_sob k) (hg_sob m) fun u =>
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith [sq_nonneg ‖u‖]) hkm) (sq_nonneg _)

set_option maxHeartbeats 800000 in
/-- Helper: `L¹` deletion cost for a single parameter `P` with `delSet` deleted directions and
`δ_far` tail on non-deleted directions. -/
lemma parent_step_L1_cost
    (c₀ C₀ : ℝ) (hc₀ : 0 < c₀) (hc₀C₀ : c₀ < C₀)
    (C_lam : ℕ → ℝ) (hClam_pos : ∀ j, 0 < C_lam j) :
    ∃ C_L1 : ℝ, 0 < C_L1 ∧
      ∀ (P : Param 3) (A C_amp err_amp δ_far : ℝ)
        (Θ delSet : Finset (Space 3)) (lam : Space 3 → Space 3 → ℝ) (b_val : Space 3 → ℝ)
        (h h_new e_new : ℝ → Space 3 → ℂ),
        1 ≤ P.2 → 20 ≤ A → A ≤ Real.sqrt P.2 →
        0 ≤ C_amp → 0 ≤ err_amp → 0 ≤ δ_far →
        IsMaximalSeparated (1 / A) Θ → delSet ⊆ Θ →
        (∀ θ ∈ Θ, ContDiff ℝ (∞ : WithTop ℕ∞) (lam θ)) →
        (∀ θ ∈ Θ, ∀ x : Space 3, 0 ≤ lam θ x ∧ lam θ x ≤ 1) →
        (∀ u ∈ unitSphere 3, ∑ θ ∈ Θ, (lam θ u) ^ 2 = 1) →
        (∀ θ ∈ Θ, ∀ x : Space 3, 2 / A ≤ ‖x - θ‖ → lam θ x = 0) →
        (∀ j ≤ 4, ∀ θ ∈ Θ, ∀ u ∈ unitSphere 3, ‖iteratedFDeriv ℝ j (lam θ) u‖ ≤ C_lam j * A ^ j) →
        (∀ θ ∈ Θ, 0 ≤ b_val θ ∧ b_val θ ≤ 1) →
        (∀ θ ∈ Θ, θ ∉ delSet → 1 - b_val θ ≤ δ_far) →
        (∀ ρ ∉ Icc (c₀ / 2) (2 * C₀), ∀ u, h ρ u = 0) →
        (∀ ρ ∉ Icc (c₀ / 3) (2 * C₀ + 1), ∀ u, h_new ρ u = 0) →
        (∀ ρ ∉ Icc (c₀ / 3) (2 * C₀ + 1), ∀ u, e_new ρ u = 0) →
        ContDiff ℝ (∞ : WithTop ℕ∞) (fun p : ℝ × Space 3 => h_new p.1 p.2) →
        (∀ ρ, ∀ u ∈ unitSphere 3,
          h_new ρ u = (∑ θ ∈ Θ, (((lam θ u) ^ 2 * b_val θ : ℝ) : ℂ)) * h ρ u + e_new ρ u) →
        Assembly3DProp63L1.HasAmpBoundJ 4 A C_amp h →
        Assembly3DProp63L1.HasAmpBoundJ 4 A err_amp e_new →
        eLpNorm (fun x =>
          Assembly3DProp63L1.polarInvFourier (Assembly3DProp63L1.polarDensity P h) x -
          Assembly3DProp63L1.polarInvFourier (Assembly3DProp63L1.polarDensity P h_new) x) 1 volume ≤
          ENNReal.ofReal (C_L1 * P.2 ^ 2 * (err_amp + ((delSet.card : ℝ) / A ^ 2 + δ_far) * C_amp)) := by
  have hc03 : 0 < c₀ / 3 := by linarith
  have hc03C : c₀ / 3 < 2 * C₀ + 1 := by linarith
  obtain ⟨C_full, hCfull_pos, hFull⟩ := Assembly3DProp63L1.lem_6_1_full_sphere_L1_bound (c₀ / 3) (2 * C₀ + 1) hc03 hc03C
  obtain ⟨C_cap, hCcap_pos, hCap⟩ := Assembly3DProp63L1.lem_6_1_cap_L1_bound (c₀ / 3) (2 * C₀ + 1) 2 hc03 hc03C (by norm_num)
  obtain ⟨C_pack, hCpack_pos, hPack⟩ := Assembly3DProp63L1.sphere_cap_packing_le
  let K_ov : ℝ := C_pack * 4 + 1
  let C_lam_max : ℝ := max 1 ((Finset.range 5).sup' ⟨0, Finset.mem_range.2 (by norm_num)⟩ C_lam)
  have hClm1 : 1 ≤ C_lam_max := le_max_left _ _
  have hClm_ge : ∀ j ≤ 4, C_lam j ≤ C_lam_max := fun j hj =>
    (Finset.le_sup' C_lam (Finset.mem_range.2 (by omega))).trans (le_max_right _ _)
  let C_lam2 : ℝ := 16 * C_lam_max ^ 2
  let C_L1 : ℝ := max C_full (max (C_full * (16 * (K_ov * C_lam2))) (C_cap * (16 * C_lam2))) + 1
  have hCL1_pos : 0 < C_L1 := by dsimp [C_L1]; positivity
  refine ⟨C_L1, hCL1_pos, ?_⟩
  intro P A C_amp err_amp δ_far Θ delSet lam b_val h h_new e_new
    hP1 hA hAsqrt hCamp herr hδ hΘ hdel_sub hlam_cd hlam_Icc hlam_sq hlam_supp hlam_deriv
    hb_Icc hb_far hh_supp hhnew_supp he_supp hhnew_cd hdecomp hh he
  have hA_pos : 0 < A := by linarith
  have hA_ge1 : 1 ≤ A := by linarith
  have hP_pos : 0 < P.2 := by linarith
  -- Bound `‖D^l (u ↦ ((lam θ u)^2 : ℂ)) u‖ ≤ C_lam2 * A ^ l` for `l ≤ 4`
  have hlam2_bd : ∀ θ ∈ Θ, ∀ l ≤ 4, ∀ u ∈ unitSphere 3,
      ‖iteratedFDeriv ℝ l (fun x : Space 3 => ((lam θ x ^ 2 : ℝ) : ℂ)) u‖ ≤ C_lam2 * A ^ l := by
    intro θ hθ l hl u hu
    have hrew : (fun x : Space 3 => ((lam θ x ^ 2 : ℝ) : ℂ)) =
        fun x => ((lam θ x : ℝ) : ℂ) * ((lam θ x : ℝ) : ℂ) := by ext x; push_cast; ring
    rw [hrew]
    refine (norm_iteratedFDeriv_mul_le l (fun x => (lam θ x : ℂ)) (fun x => (lam θ x : ℂ)) u
      (Complex.ofRealCLM.contDiff.comp (hlam_cd θ hθ)).contDiffAt
      (Complex.ofRealCLM.contDiff.comp (hlam_cd θ hθ)).contDiffAt).trans ?_
    calc ∑ i ∈ Finset.range (l + 1), (l.choose i : ℝ) *
            ‖iteratedFDeriv ℝ i (fun x => (lam θ x : ℂ)) u‖ *
            ‖iteratedFDeriv ℝ (l - i) (fun x => (lam θ x : ℂ)) u‖
        ≤ ∑ i ∈ Finset.range (l + 1), (l.choose i : ℝ) * (C_lam_max * A ^ i) * (C_lam_max * A ^ (l - i)) := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hil : i ≤ l := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
          have h1 := (norm_iteratedFDeriv_ofReal_comp_le i (lam θ) u (hlam_cd θ hθ).contDiffAt).trans
            ((hlam_deriv i (hil.trans hl) θ hθ u hu).trans
              (mul_le_mul_of_nonneg_right (hClm_ge i (hil.trans hl)) (pow_nonneg hA_pos.le _)))
          have h2 := (norm_iteratedFDeriv_ofReal_comp_le (l - i) (lam θ) u (hlam_cd θ hθ).contDiffAt).trans
            ((hlam_deriv (l - i) (le_trans (Nat.sub_le l i) hl) θ hθ u hu).trans
              (mul_le_mul_of_nonneg_right (hClm_ge (l - i) (le_trans (Nat.sub_le l i) hl)) (pow_nonneg hA_pos.le _)))
          exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)) h2 (norm_nonneg _)
            (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by linarith) (pow_nonneg hA_pos.le _)))
      _ = (∑ i ∈ Finset.range (l + 1), (l.choose i : ℝ)) * (C_lam_max ^ 2 * A ^ l) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i hi => ?_
          have hil : i ≤ l := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
          have hpow : A ^ i * A ^ (l - i) = A ^ l := by rw [← pow_add, Nat.add_sub_cancel' hil]
          calc (l.choose i : ℝ) * (C_lam_max * A ^ i) * (C_lam_max * A ^ (l - i))
              = (l.choose i : ℝ) * (C_lam_max ^ 2 * (A ^ i * A ^ (l - i))) := by ring
            _ = (l.choose i : ℝ) * (C_lam_max ^ 2 * A ^ l) := by rw [hpow]
      _ = (2 : ℝ) ^ l * (C_lam_max ^ 2 * A ^ l) := by congr 1; exact_mod_cast Nat.sum_range_choose l
      _ ≤ 16 * (C_lam_max ^ 2 * A ^ l) := by
          have h2l : (2 : ℝ) ^ l ≤ 16 := (pow_le_pow_right₀ (by norm_num) hl).trans (by norm_num)
          exact mul_le_mul_of_nonneg_right h2l (by positivity)
      _ = C_lam2 * A ^ l := by dsimp [C_lam2]; ring
  -- Define the 3 pieces: `h_del θ`, `h_far`, and `h_e := -e_new`
  let m_del : Space 3 → Space 3 → ℂ := fun θ u => (((1 - b_val θ) * lam θ u ^ 2 : ℝ) : ℂ)
  let h_del : Space 3 → ℝ → Space 3 → ℂ := fun θ ρ u => m_del θ u * h ρ u
  let m_far : Space 3 → ℂ := fun u => ∑ θ ∈ Θ \ delSet, m_del θ u
  let h_far : ℝ → Space 3 → ℂ := fun ρ u => m_far u * h ρ u
  let h_neg_e : ℝ → Space 3 → ℂ := fun ρ u => -e_new ρ u
  -- Check pointwise decomposition on `unitSphere 3`: `h ρ u - h_new ρ u = (∑ θ ∈ delSet, h_del θ ρ u) + h_far ρ u + h_neg_e ρ u`
  have hdiff_eq : ∀ ρ : ℝ, ∀ u ∈ unitSphere 3,
      h ρ u - h_new ρ u = (∑ θ ∈ delSet, h_del θ ρ u) + h_far ρ u + h_neg_e ρ u := by
    intro ρ u hu
    rw [hdecomp ρ u hu]
    have h1 : (∑ θ ∈ Θ, ((lam θ u ^ 2 : ℝ) : ℂ)) = 1 := by
      rw [← Complex.ofReal_sum, hlam_sq u hu, Complex.ofReal_one]
    have hsplit : (∑ θ ∈ delSet, m_del θ u) + m_far u =
        1 - ∑ θ ∈ Θ, ((lam θ u ^ 2 * b_val θ : ℝ) : ℂ) := by
      dsimp [m_far]
      rw [add_comm, Finset.sum_sdiff hdel_sub]
      rw [← h1, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun θ _ => ?_
      dsimp [m_del]; push_cast; ring
    dsimp [h_del, h_far, h_neg_e]
    rw [← Finset.sum_mul, ← add_mul, hsplit]
    ring
  -- Helper: any smooth amplitude supported in `Icc (c₀/3) (2 C₀ + 1)` has integrable `polarToFreq` and continuous `polarInvFourier`
  have hpol_integrable : ∀ (f : ℝ → Space 3 → ℂ),
      ContDiff ℝ (∞ : WithTop ℕ∞) (fun p : ℝ × Space 3 => f p.1 p.2) →
      (∀ ρ ∉ Icc (c₀ / 3) (2 * C₀ + 1), ∀ u, f ρ u = 0) →
      Integrable (Assembly3DProp63L1.polarToFreq (Assembly3DProp63L1.polarDensity P f)) volume ∧
      Continuous (Assembly3DProp63L1.polarInvFourier (Assembly3DProp63L1.polarDensity P f)) := by
    intro f hf_cd hf_supp
    have hcont_g : Continuous (Assembly3DProp63L1.polarToFreq (Assembly3DProp63L1.polarDensity P f)) := by
      rw [continuous_iff_continuousAt]
      intro ξ
      by_cases hξ : ‖ξ‖ < c₀ / 3
      · have hopen : IsOpen {x : Space 3 | ‖x‖ < c₀ / 3} := isOpen_lt continuous_norm continuous_const
        have hEv : Assembly3DProp63L1.polarToFreq (Assembly3DProp63L1.polarDensity P f) =ᶠ[nhds ξ] fun _ => (0 : ℂ) := by
          filter_upwards [hopen.mem_nhds hξ] with x hx
          unfold Assembly3DProp63L1.polarToFreq
          split_ifs
          · rfl
          · unfold Assembly3DProp63L1.polarDensity
            rw [hf_supp ‖x‖ (fun h1 => by linarith [h1.1, hx])]; simp
        exact continuousAt_const.congr hEv.symm
      · push Not at hξ
        have hpos_ξ : 0 < ‖ξ‖ := by linarith
        have hopen : IsOpen {x : Space 3 | 0 < ‖x‖} := isOpen_lt continuous_const continuous_norm
        have hEv : Assembly3DProp63L1.polarToFreq (Assembly3DProp63L1.polarDensity P f) =ᶠ[nhds ξ]
            fun x => ((‖x‖ : ℂ)⁻¹) * (((P.2 : ℝ) : ℂ) * ePhase (-(‖x‖ * piProj (‖x‖⁻¹ • x) P)) * f ‖x‖ (‖x‖⁻¹ • x)) := by
          filter_upwards [hopen.mem_nhds hpos_ξ] with x hx
          unfold Assembly3DProp63L1.polarToFreq Assembly3DProp63L1.polarDensity
          rw [dif_neg hx.ne']
        refine ContinuousAt.congr ?_ hEv.symm
        have hunit : ContinuousAt (fun x : Space 3 => ‖x‖⁻¹ • x) ξ :=
          (continuous_norm.continuousAt.inv₀ hpos_ξ.ne').smul continuousAt_id
        have hpi : ContinuousAt (fun x : Space 3 => piProj (‖x‖⁻¹ • x) P) ξ := by
          unfold piProj; exact continuousAt_const.add (continuousAt_const.inner hunit)
        exact ((Complex.continuous_ofReal.continuousAt.comp continuous_norm.continuousAt).inv₀
          (Complex.ofReal_ne_zero.2 hpos_ξ.ne')).mul
          ((continuousAt_const.mul (continuous_ePhase.continuousAt.comp
            (continuous_norm.continuousAt.mul hpi).neg)).mul
            (hf_cd.continuous.continuousAt.comp (continuous_norm.continuousAt.prodMk hunit)))
    have hcs_g : HasCompactSupport (Assembly3DProp63L1.polarToFreq (Assembly3DProp63L1.polarDensity P f)) := by
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Space 3) (2 * C₀ + 1)) fun ξ hξ => ?_
      simp only [Function.mem_support, ne_eq] at hξ
      rw [Metric.mem_closedBall, dist_zero_right]
      by_contra hgt; push Not at hgt
      apply hξ
      unfold Assembly3DProp63L1.polarToFreq
      split_ifs
      · rfl
      · unfold Assembly3DProp63L1.polarDensity
        rw [hf_supp ‖ξ‖ (fun h1 => by linarith [h1.2])]; simp
    have hint := hcont_g.integrable_of_hasCompactSupport (μ := volume) hcs_g
    refine ⟨hint, ?_⟩
    have hrew : Assembly3DProp63L1.polarInvFourier (Assembly3DProp63L1.polarDensity P f) =
        𝓕⁻ (Assembly3DProp63L1.polarToFreq (Assembly3DProp63L1.polarDensity P f)) := by
      ext x; unfold Assembly3DProp63L1.polarInvFourier
      exact Assembly3DProp63Op.invFourierTransform_eq_fourierInv_3d _ x
    rw [hrew]
    exact Assembly3DProp63Op.continuous_fourierInv_3d hint
  -- Verify `h_del θ`, `h_far`, `h_neg_e` satisfy `HasAmpBoundJ 4` and support bounds!
  have hh_supp3 : ∀ ρ ∉ Icc (c₀ / 3) (2 * C₀ + 1), ∀ u, h ρ u = 0 := fun ρ hρ u =>
    hh_supp ρ (fun h1 => hρ ⟨by linarith [h1.1], by linarith [h1.2]⟩) u
  have hdel_cd : ∀ θ ∈ Θ, ContDiff ℝ (∞ : WithTop ℕ∞) (m_del θ) := fun θ hθ =>
    Complex.ofRealCLM.contDiff.comp (contDiff_const.mul ((hlam_cd θ hθ).pow 2))
  have hdel_bd : ∀ θ ∈ Θ, ∀ l ≤ 4, ∀ u ∈ unitSphere 3, ‖iteratedFDeriv ℝ l (m_del θ) u‖ ≤ C_lam2 * A ^ l := by
    intro θ hθ l hl u hu
    have hrew : m_del θ = (((1 - b_val θ : ℝ) : ℂ) • fun x : Space 3 => ((lam θ x ^ 2 : ℝ) : ℂ)) := by
      ext x; dsimp [m_del]; push_cast; simp [smul_eq_mul]
    have hcd_sq : ContDiff ℝ (∞ : WithTop ℕ∞) (fun x : Space 3 => ((lam θ x ^ 2 : ℝ) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp ((hlam_cd θ hθ).pow 2)
    rw [hrew, iteratedFDeriv_const_smul_apply (hcd_sq.contDiffAt.of_le (by simp)),
      norm_smul, Complex.norm_real, Real.norm_of_nonneg (by linarith [(hb_Icc θ hθ).2])]
    exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith [(hb_Icc θ hθ).1])).trans (hlam2_bd θ hθ l hl u hu)
  have hdel_amp : ∀ θ ∈ delSet,
      Assembly3DProp63L1.HasAmpBoundJ 4 (Real.sqrt P.2) (16 * C_lam2 * C_amp) (h_del θ) := by
    intro θ hθd
    have hθ := hdel_sub hθd
    have h1 := Assembly3DProp63Main.mul_spatial_hasAmpBoundJ 4 A C_lam2 C_amp hA_ge1 (by dsimp [C_lam2]; positivity) hCamp
      (m_del θ) h (hdel_cd θ hθ) (hdel_bd θ hθ) ⟨hh.1, hh.2⟩
    refine ⟨fun a b hab ρ u hu => (h1.1 a b hab ρ u hu).trans ?_, h1.2⟩
    norm_num
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hA_pos.le hAsqrt b) (by dsimp [C_lam2]; positivity)
  have hfar_cd : ContDiff ℝ (∞ : WithTop ℕ∞) m_far :=
    ContDiff.sum fun θ hθ => hdel_cd θ (Finset.mem_sdiff.1 hθ).1
  have hfar_bd : ∀ l ≤ 4, ∀ u ∈ unitSphere 3, ‖iteratedFDeriv ℝ l m_far u‖ ≤ (K_ov * C_lam2 * δ_far) * A ^ l := by
    intro l hl u hu
    let Θ_near := (Θ \ delSet).filter (fun θ => ‖u - θ‖ ≤ 2 / A)
    have hcard_near : (Θ_near.card : ℝ) ≤ K_ov := by
      have hpk := hPack A (2 / A) u Θ_near hA (by rw [div_le_div_iff₀ hA_pos hA_pos]; linarith) hu
        (fun θ hθ => hΘ.1 θ (Finset.mem_sdiff.1 (Finset.mem_filter.1 hθ).1).1)
        (fun θ₁ h₁ θ₂ h₂ hne => hΘ.2.1 θ₁ (Finset.mem_sdiff.1 (Finset.mem_filter.1 h₁).1).1
          θ₂ (Finset.mem_sdiff.1 (Finset.mem_filter.1 h₂).1).1 hne)
        (fun θ hθ => by rw [norm_sub_rev]; exact (Finset.mem_filter.1 hθ).2)
      have hmul2 : (2 / A * A) ^ 2 = 4 := by field_simp [hA_pos.ne']; norm_num
      rw [hmul2] at hpk; dsimp [K_ov]; linarith
    have hEv : m_far =ᶠ[nhds u] fun x => ∑ θ ∈ Θ_near, m_del θ x := by
      have hopen : IsOpen (⋂ θ ∈ (Θ \ delSet) \ Θ_near, {x : Space 3 | 2 / A < ‖x - θ‖}) :=
        isOpen_biInter_finset fun θ _ => isOpen_lt continuous_const (continuous_id.sub continuous_const).norm
      have hu_mem : u ∈ ⋂ θ ∈ (Θ \ delSet) \ Θ_near, {x : Space 3 | 2 / A < ‖x - θ‖} := by
        simp only [Set.mem_iInter, Set.mem_ofPred_eq]
        intro θ hθ
        have hm := Finset.mem_sdiff.1 hθ
        by_contra hle; push Not at hle
        exact hm.2 (Finset.mem_filter.2 ⟨hm.1, hle⟩)
      filter_upwards [hopen.mem_nhds hu_mem] with x hx
      simp only [Set.mem_iInter, Set.mem_ofPred_eq] at hx
      dsimp [m_far]
      refine (Finset.sum_subset (Finset.filter_subset _ _) fun θ hθ hnot => ?_).symm
      have hgt : 2 / A < ‖x - θ‖ := hx θ (Finset.mem_sdiff.2 ⟨hθ, hnot⟩)
      dsimp [m_del]; rw [hlam_supp θ (Finset.mem_sdiff.1 hθ).1 x hgt.le]; simp
    rw [(hEv.iteratedFDeriv ℝ l).eq_of_nhds]
    have hsum_fd : ∀ (S : Finset (Space 3)), S ⊆ Θ →
        iteratedFDeriv ℝ l (fun x => ∑ θ ∈ S, m_del θ x) u = ∑ θ ∈ S, iteratedFDeriv ℝ l (m_del θ) u := by
      intro S
      induction S using Finset.induction_on with
      | empty =>
        intro _; simp only [Finset.sum_empty]
        cases l with
        | zero => ext v; simp
        | succ l' => rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero l')]; rfl
      | insert θ s hθs ih =>
        intro hsub
        have hfn : (fun x => ∑ θ' ∈ insert θ s, m_del θ' x) = m_del θ + fun x => ∑ θ' ∈ s, m_del θ' x := by
          ext x; exact Finset.sum_insert hθs
        rw [hfn, Finset.sum_insert hθs,
          iteratedFDeriv_add_apply ((hdel_cd θ (hsub (Finset.mem_insert_self θ s))).contDiffAt.of_le (by simp))
            ((ContDiff.sum fun θ' hθ' => hdel_cd θ' (hsub (Finset.mem_insert_of_mem hθ'))).contDiffAt.of_le (by simp)),
          ih ((Finset.subset_insert θ s).trans hsub)]
    rw [hsum_fd Θ_near (fun θ hθ => (Finset.mem_sdiff.1 (Finset.mem_filter.1 hθ).1).1)]
    calc ‖∑ θ ∈ Θ_near, iteratedFDeriv ℝ l (m_del θ) u‖
        ≤ ∑ θ ∈ Θ_near, ‖iteratedFDeriv ℝ l (m_del θ) u‖ := norm_sum_le _ _
      _ ≤ ∑ _θ ∈ Θ_near, (δ_far * (C_lam2 * A ^ l)) := by
          refine Finset.sum_le_sum fun θ hθn => ?_
          have hsd := Finset.mem_sdiff.1 (Finset.mem_filter.1 hθn).1
          have hrew : m_del θ = (((1 - b_val θ : ℝ) : ℂ) • fun x : Space 3 => ((lam θ x ^ 2 : ℝ) : ℂ)) := by
            ext x; dsimp [m_del]; push_cast; simp [smul_eq_mul]
          have hcd_sq : ContDiff ℝ (∞ : WithTop ℕ∞) (fun x : Space 3 => ((lam θ x ^ 2 : ℝ) : ℂ)) :=
            Complex.ofRealCLM.contDiff.comp ((hlam_cd θ hsd.1).pow 2)
          rw [hrew, iteratedFDeriv_const_smul_apply (hcd_sq.contDiffAt.of_le (by simp)),
            norm_smul, Complex.norm_real, Real.norm_of_nonneg (by linarith [(hb_Icc θ hsd.1).2])]
          exact mul_le_mul (hb_far θ hsd.1 hsd.2) (hlam2_bd θ hsd.1 l hl u hu) (norm_nonneg _) hδ
      _ = (Θ_near.card : ℝ) * (δ_far * (C_lam2 * A ^ l)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ K_ov * (δ_far * (C_lam2 * A ^ l)) :=
          mul_le_mul_of_nonneg_right hcard_near (mul_nonneg hδ (by dsimp [C_lam2]; positivity))
      _ = (K_ov * C_lam2 * δ_far) * A ^ l := by ring
  have hfar_amp : Assembly3DProp63L1.HasAmpBoundJ 4 (Real.sqrt P.2) (16 * (K_ov * C_lam2 * δ_far) * C_amp) h_far := by
    have h1 := Assembly3DProp63Main.mul_spatial_hasAmpBoundJ 4 A (K_ov * C_lam2 * δ_far) C_amp hA_ge1
      (by dsimp [K_ov, C_lam2]; positivity) hCamp m_far h hfar_cd hfar_bd ⟨hh.1, hh.2⟩
    refine ⟨fun a b hab ρ u hu => (h1.1 a b hab ρ u hu).trans ?_, h1.2⟩
    norm_num
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hA_pos.le hAsqrt b) (by dsimp [K_ov, C_lam2]; positivity)
  have he_amp : Assembly3DProp63L1.HasAmpBoundJ 4 (Real.sqrt P.2) err_amp h_neg_e := by
    refine ⟨fun a b hab ρ u hu => ?_, he.2.neg⟩
    have hfn : (fun r => iteratedFDeriv ℝ b (h_neg_e r) u) = (-1 : ℝ) • fun r => iteratedFDeriv ℝ b (e_new r) u := by
      funext r; rw [Pi.smul_apply, neg_one_smul]; exact iteratedFDeriv_neg_apply
    rw [hfn, iteratedDeriv_const_smul_field, norm_smul, Real.norm_eq_abs, abs_neg, abs_one, one_mul]
    exact (he.1 a b hab ρ u hu).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hA_pos.le hAsqrt b) herr)
  -- Express `polarInvFourier (polarDensity P h) - polarInvFourier (polarDensity P h_new)` as sum of the 3 pieces!
  have hpol_eq : (fun x : Space 3 =>
        Assembly3DProp63L1.polarInvFourier (Assembly3DProp63L1.polarDensity P h) x -
        Assembly3DProp63L1.polarInvFourier (Assembly3DProp63L1.polarDensity P h_new) x) =
      fun x => (∑ θ ∈ delSet, Assembly3DProp63L1.polarInvFourier (Assembly3DProp63L1.polarDensity P (h_del θ)) x) +
        Assembly3DProp63L1.polarInvFourier (Assembly3DProp63L1.polarDensity P h_far) x +
        Assembly3DProp63L1.polarInvFourier (Assembly3DProp63L1.polarDensity P h_neg_e) x := by
    have hp_h := hpol_integrable h hh.2 hh_supp3
    have hp_hn := hpol_integrable h_new hhnew_cd hhnew_supp
    have hp_del := fun θ hθ => hpol_integrable (h_del θ) (hdel_amp θ hθ).2 (fun ρ hρ u => by dsimp [h_del]; rw [hh_supp3 ρ hρ]; simp)
    have hp_far := hpol_integrable h_far hfar_amp.2 (fun ρ hρ u => by dsimp [h_far]; rw [hh_supp3 ρ hρ]; simp)
    have hp_e := hpol_integrable h_neg_e he_amp.2 (fun ρ hρ u => by dsimp [h_neg_e]; rw [he_supp ρ hρ]; simp)
    ext x
    unfold Assembly3DProp63L1.polarInvFourier invFourierTransform
    have hmul_int : ∀ (f : Space 3 → ℂ), Integrable f volume →
        Integrable (fun ξ : Space 3 => f ξ * ePhase (inner ℝ x ξ)) volume := fun f hf =>
      hf.norm.mono' (hf.aestronglyMeasurable.mul
        (continuous_ePhase.comp (continuous_inner.comp (continuous_const.prodMk continuous_id))).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun ξ => by rw [norm_mul, ePhase_norm, mul_one])
    have hidel := integrable_finset_sum' _ fun θ hθ => hmul_int _ (hp_del θ hθ).1
    have hifar := hmul_int _ hp_far.1
    have hie := hmul_int _ hp_e.1
    have hidel_far : Integrable (fun ξ : Space 3 =>
        (∑ θ ∈ delSet, Assembly3DProp63L1.polarToFreq (Assembly3DProp63L1.polarDensity P (h_del θ)) ξ * ePhase (inner ℝ x ξ)) +
        Assembly3DProp63L1.polarToFreq (Assembly3DProp63L1.polarDensity P h_far) ξ * ePhase (inner ℝ x ξ)) volume :=
      hidel.add hifar
    rw [← integral_sub (hmul_int _ hp_h.1) (hmul_int _ hp_hn.1),
      ← integral_finset_sum' _ (fun θ hθ => hmul_int _ (hp_del θ hθ).1),
      ← integral_add hidel hifar, ← integral_add hidel_far hie]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    dsimp only
    unfold Assembly3DProp63L1.polarToFreq
    by_cases hξ0 : ‖ξ‖ = 0
    · simp [hξ0]
    · simp only [hξ0, ↓reduceDIte]
      unfold Assembly3DProp63L1.polarDensity
      have hu_sph : ‖ξ‖⁻¹ • ξ ∈ unitSphere 3 := by
        rw [unitSphere, Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hξ0]
      have hd := hdiff_eq ‖ξ‖ (‖ξ‖⁻¹ • ξ) hu_sph
      rw [← Finset.sum_mul, ← Finset.mul_sum, ← Finset.mul_sum]
      calc ((‖ξ‖ : ℂ)⁻¹) * (((P.2 : ℝ) : ℂ) * ePhase (-(‖ξ‖ * piProj (‖ξ‖⁻¹ • ξ) P)) * h ‖ξ‖ (‖ξ‖⁻¹ • ξ)) * ePhase (inner ℝ x ξ) -
            ((‖ξ‖ : ℂ)⁻¹) * (((P.2 : ℝ) : ℂ) * ePhase (-(‖ξ‖ * piProj (‖ξ‖⁻¹ • ξ) P)) * h_new ‖ξ‖ (‖ξ‖⁻¹ • ξ)) * ePhase (inner ℝ x ξ)
          = ((‖ξ‖ : ℂ)⁻¹) * (((P.2 : ℝ) : ℂ) * ePhase (-(‖ξ‖ * piProj (‖ξ‖⁻¹ • ξ) P)) * (h ‖ξ‖ (‖ξ‖⁻¹ • ξ) - h_new ‖ξ‖ (‖ξ‖⁻¹ • ξ))) *
              ePhase (inner ℝ x ξ) := by ring
        _ = ((‖ξ‖ : ℂ)⁻¹) * (((P.2 : ℝ) : ℂ) * ePhase (-(‖ξ‖ * piProj (‖ξ‖⁻¹ • ξ) P)) *
              ((∑ θ ∈ delSet, h_del θ ‖ξ‖ (‖ξ‖⁻¹ • ξ)) + h_far ‖ξ‖ (‖ξ‖⁻¹ • ξ) + h_neg_e ‖ξ‖ (‖ξ‖⁻¹ • ξ))) *
              ePhase (inner ℝ x ξ) := by rw [hd]
        _ = _ := by ring
  -- Apply `eLpNorm` triangle inequality and `lem_6_1_cap_L1_bound` + `lem_6_1_full_sphere_L1_bound`!
  have hp_del := fun θ hθ => hpol_integrable (h_del θ) (hdel_amp θ hθ).2 (fun ρ hρ u => by dsimp [h_del]; rw [hh_supp3 ρ hρ]; simp)
  have hp_far := hpol_integrable h_far hfar_amp.2 (fun ρ hρ u => by dsimp [h_far]; rw [hh_supp3 ρ hρ]; simp)
  have hp_e := hpol_integrable h_neg_e he_amp.2 (fun ρ hρ u => by dsimp [h_neg_e]; rw [he_supp ρ hρ]; simp)
  have htri_add : ∀ (f g : Space 3 → ℂ), Continuous f → Continuous g →
      eLpNorm (fun x => f x + g x) 1 volume ≤ eLpNorm f 1 volume + eLpNorm g 1 volume := fun f g hf hg => by
    change eLpNorm (f + g) 1 volume ≤ _
    rw [eLpNorm_one_eq_lintegral_eNorm (hf.add hg).aestronglyMeasurable,
      eLpNorm_one_eq_lintegral_eNorm hf.aestronglyMeasurable,
      eLpNorm_one_eq_lintegral_eNorm hg.aestronglyMeasurable,
      ← lintegral_add_left hf.measurable.eNorm]
    exact lintegral_mono fun x => eNorm_add_le _ _
  have htri_del : eLpNorm (fun x => ∑ θ ∈ delSet, Assembly3DProp63L1.polarInvFourier (Assembly3DProp63L1.polarDensity P (h_del θ)) x) 1 volume ≤
      ∑ θ ∈ delSet, eLpNorm (Assembly3DProp63L1.polarInvFourier (Assembly3DProp63L1.polarDensity P (h_del θ))) 1 volume := by
    have hrec : ∀ (S : Finset (Space 3)), S ⊆ delSet →
        Continuous (fun x => ∑ θ ∈ S, Assembly3DProp63L1.polarInvFourier (Assembly3DProp63L1.polarDensity P (h_del θ)) x) ∧
        eLpNorm (fun x => ∑ θ ∈ S, Assembly3DProp63L1.polarInvFourier (Assembly3DProp63L1.polarDensity P (h_del θ)) x) 1 volume ≤
          ∑ θ ∈ S, eLpNorm (Assembly3DProp63L1.polarInvFourier (Assembly3DProp63L1.polarDensity P (h_del θ))) 1 volume := by
      intro S; induction S using Finset.induction_on with
      | empty => intro _; exact ⟨continuous_const, by simp⟩
      | insert a s ha ih =>
        intro hsub
        obtain ⟨hsc, hsl⟩ := ih ((Finset.subset_insert a s).trans hsub)
        have hac := (hp_del a (hsub (Finset.mem_insert_self a s))).2
        simp_rw [Finset.sum_insert ha]
        exact ⟨hac.add hsc, (htri_add _ _ hac hsc).trans (add_le_add le_rfl hsl)⟩
    exact (hrec delSet Finset.Subset.rfl).2
  have hbd_del : ∑ θ ∈ delSet, eLpNorm (Assembly3DProp63L1.polarInvFourier (Assembly3DProp63L1.polarDensity P (h_del θ))) 1 volume ≤
      ENNReal.ofReal (C_cap * (16 * C_lam2) * P.2 ^ 2 * ((delSet.card : ℝ) / A ^ 2 * C_amp)) := by
    have h1 : ∀ θ ∈ delSet, eLpNorm (Assembly3DProp63L1.polarInvFourier (Assembly3DProp63L1.polarDensity P (h_del θ))) 1 volume ≤
        ENNReal.ofReal (C_cap * (P.2 ^ 2 / A ^ 2) * (16 * C_lam2 * C_amp)) := fun θ hθd =>
      hCap P A (16 * C_lam2 * C_amp) θ (h_del θ) hP1 hA_ge1 hAsqrt (by dsimp [C_lam2]; positivity)
        (hΘ.1 θ (hdel_sub hθd)) (fun ρ hρ u => by dsimp [h_del]; rw [hh_supp3 ρ hρ]; simp)
        (fun ρ u _ hgt => by dsimp [h_del, m_del]; rw [hlam_supp θ (hdel_sub hθd) u hgt.le]; simp)
        (hdel_amp θ hθd)
    refine (Finset.sum_le_sum h1).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))
  have hbd_far : eLpNorm (Assembly3DProp63L1.polarInvFourier (Assembly3DProp63L1.polarDensity P h_far)) 1 volume ≤
      ENNReal.ofReal (C_full * (16 * (K_ov * C_lam2)) * P.2 ^ 2 * (δ_far * C_amp)) := by
    refine (hFull P (16 * (K_ov * C_lam2 * δ_far) * C_amp) h_far hP1 (by dsimp [K_ov, C_lam2]; positivity)
      (fun ρ hρ u => by dsimp [h_far]; rw [hh_supp3 ρ hρ]; simp) hfar_amp).trans ?_
    exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))
  have hbd_e : eLpNorm (Assembly3DProp63L1.polarInvFourier (Assembly3DProp63L1.polarDensity P h_neg_e)) 1 volume ≤
      ENNReal.ofReal (C_full * P.2 ^ 2 * err_amp) :=
    hFull P err_amp h_neg_e hP1 herr (fun ρ hρ u => by dsimp [h_neg_e]; rw [he_supp ρ hρ]; simp) he_amp
  rw [hpol_eq]
  have hdel_c : Continuous (fun x => ∑ θ ∈ delSet, Assembly3DProp63L1.polarInvFourier (Assembly3DProp63L1.polarDensity P (h_del θ)) x) :=
    continuous_finset_sum' delSet fun θ hθ => (hp_del θ hθ).2
  refine ((htri_add _ _ (hdel_c.add hp_far.2) hp_e.2).trans (add_le_add ((htri_add _ _ hdel_c hp_far.2).trans
    (add_le_add (htri_del.trans hbd_del) hbd_far)) hbd_e)).trans ?_
  rw [← ENNReal.ofReal_add (by dsimp [C_lam2]; positivity) (by dsimp [K_ov, C_lam2]; positivity),
    ← ENNReal.ofReal_add (by dsimp [K_ov, C_lam2]; positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hC1 : C_full ≤ C_L1 := by dsimp [C_L1]; linarith [le_max_left C_full (max (C_full * (16 * (K_ov * C_lam2))) (C_cap * (16 * C_lam2)))]
  have hC2 : C_full * (16 * (K_ov * C_lam2)) ≤ C_L1 := by
    dsimp [C_L1]
    have := le_trans (le_max_left (C_full * (16 * (K_ov * C_lam2))) (C_cap * (16 * C_lam2)))
      (le_max_right C_full (max (C_full * (16 * (K_ov * C_lam2))) (C_cap * (16 * C_lam2))))
    linarith
  have hC3 : C_cap * (16 * C_lam2) ≤ C_L1 := by
    dsimp [C_L1]
    have := le_trans (le_max_right (C_full * (16 * (K_ov * C_lam2))) (C_cap * (16 * C_lam2)))
      (le_max_right C_full (max (C_full * (16 * (K_ov * C_lam2))) (C_cap * (16 * C_lam2))))
    linarith
  calc C_cap * (16 * C_lam2) * P.2 ^ 2 * ((delSet.card : ℝ) / A ^ 2 * C_amp) +
        C_full * (16 * (K_ov * C_lam2)) * P.2 ^ 2 * (δ_far * C_amp) + C_full * P.2 ^ 2 * err_amp
      ≤ C_L1 * P.2 ^ 2 * ((delSet.card : ℝ) / A ^ 2 * C_amp) +
        C_L1 * P.2 ^ 2 * (δ_far * C_amp) + C_L1 * P.2 ^ 2 * err_amp :=
        add_le_add (add_le_add
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC3 (sq_nonneg _)) (by positivity))
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC2 (sq_nonneg _)) (by positivity)))
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC1 (sq_nonneg _)) herr)
    _ = C_L1 * P.2 ^ 2 * (err_amp + ((delSet.card : ℝ) / A ^ 2 + δ_far) * C_amp) := by ring

set_option maxHeartbeats 1600000 in
/-- **Block 4 Master Theorem (`parent_cube_deletion_step`)**:
Single parent-cube deletion step at scale `(H, A, K)` with input radial support `[r_lo, r_hi] ⊆ [c₀/2, 2 C₀]`,
producing `h_new = m_new * h + e_new` with radial support `[r_lo - K⁻¹, r_hi + K⁻¹]` and all 7 properties
required for Proposition 6.3 Steps 2 and 3. -/
theorem parent_cube_deletion_step
    (hArch : ∀ (e₁ e₂ ν : Space 3),
      ‖e₁‖ = 1 → ‖e₂‖ = 1 → ‖ν‖ = 1 →
      inner ℝ e₁ e₂ = 0 → inner ℝ e₁ ν = 0 → inner ℝ e₂ ν = 0 →
      ∀ (f : Space 3 → ℂ), Continuous f →
        (∫ ω_sph : Metric.sphere (0 : Space 3) 1, f (ω_sph : Space 3) ∂(volume : Measure (Space 3)).toSphere) =
        ∫ u in (-1 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi),
          f (u • ν + Real.sqrt (1 - u ^ 2) • (Real.cos φ • e₁ + Real.sin φ • e₂)))
    (c₀ C₀ : ℝ) (hc₀ : 0 < c₀) (hc₀C₀ : c₀ < C₀)
    (j₀ J' M : ℕ) (hj4 : 4 ≤ j₀) (hjJ : j₀ + 4 < 2 * J') (hM1 : 1 ≤ M) :
    ∃ (C_SJ C_m C_err C_kill_M C_kill_tail C_L1 C_L2 : ℝ),
      1 ≤ C_SJ ∧ 1 ≤ C_m ∧ 0 < C_err ∧ 0 < C_kill_M ∧ 0 < C_kill_tail ∧ 0 < C_L1 ∧ 0 < C_L2 ∧
      ∀ {ι : Type*} [DecidableEq ι]
        (H A K r_lo r_hi : ℝ) (P_star : Param 3) (S_par : Finset (Param 3))
        (cOf : Param 3 → ι) (I_child : Finset ι)
        (Θ : Finset (Space 3)) (e₁ e₂ : Space 3 → Space 3)
        (Ω : ι → Space 3 → Set (Space 3))
        (h : Param 3 → ℝ → Space 3 → ℂ) (M_inf : Param 3 → ℝ),
        1 ≤ H → 20 ≤ A → 12 ≤ K → 12 ≤ c₀ * K →
        c₀ / 2 ≤ r_lo → r_lo < r_hi → r_hi ≤ 2 * C₀ →
        (∀ P ∈ S_par, euclidParamNorm (P - P_star) < 4 * H) →
        (∀ P ∈ S_par, cOf P ∈ I_child) →
        IsMaximalSeparated (1 / A) Θ →
        (∀ θ ∈ Θ, ‖e₁ θ‖ = 1 ∧ ‖e₂ θ‖ = 1 ∧
          inner ℝ (e₁ θ) (e₂ θ) = 0 ∧ inner ℝ (e₁ θ) θ = 0 ∧ inner ℝ (e₂ θ) θ = 0 ∧
          ∀ v : Space 3, v = (inner ℝ v (e₁ θ)) • e₁ θ + (inner ℝ v (e₂ θ)) • e₂ θ + (inner ℝ v θ) • θ) →
        (∀ c θ, MeasurableSet (Ω c θ) ∧ Bornology.IsBounded (Ω c θ)) →
        (∀ P ∈ S_par, ContDiff ℝ (∞ : WithTop ℕ∞) (fun p : ℝ × Space 3 => h P p.1 p.2)) →
        (∀ P ∈ S_par, ∀ ρ ∉ Icc r_lo r_hi, ∀ u, h P ρ u = 0) →
        (∀ P ∈ S_par, 0 ≤ M_inf P ∧ ∀ ρ, ∀ u ∈ unitSphere 3, ‖h P ρ u‖ ≤ M_inf P) →
        ∃ (h_new e_new : Param 3 → ℝ → Space 3 → ℂ) (m_new : Param 3 → Space 3 → ℂ),
          -- (1) Smoothness and radial support in `[r_lo - K⁻¹, r_hi + K⁻¹]`
          (∀ P ∈ S_par,
            ContDiff ℝ (∞ : WithTop ℕ∞) (fun p : ℝ × Space 3 => h_new P p.1 p.2) ∧
            ContDiff ℝ (∞ : WithTop ℕ∞) (m_new P) ∧
            ContDiff ℝ (∞ : WithTop ℕ∞) (fun p : ℝ × Space 3 => e_new P p.1 p.2) ∧
            (∀ ρ ∉ Icc (r_lo - K⁻¹) (r_hi + K⁻¹), ∀ u, h_new P ρ u = 0)) ∧
          -- (2) Exact decomposition `h_new = m_new * h + e_new` and mask bounds
          (∀ P ∈ S_par,
            (∀ ρ, ∀ u ∈ unitSphere 3, h_new P ρ u = m_new P u * h P ρ u + e_new P ρ u) ∧
            (∀ u ∈ unitSphere 3, ‖m_new P u‖ ≤ 1) ∧
            (∀ l ≤ j₀, ∀ u ∈ unitSphere 3, ‖iteratedFDeriv ℝ l (m_new P) u‖ ≤ C_m * A ^ l)) ∧
          -- (3) `S_norm_sq (2 * J') A` propagation
          (∀ P ∈ S_par,
            S_norm_sq (2 * J') A (h_new P) ≤
              C_SJ * (1 + H / A ^ 2) ^ (8 * J') * S_norm_sq (2 * J') A (h P)) ∧
          -- (4) `HasAmpBoundJ j₀` error bound on `e_new P`
          (∀ P ∈ S_par,
            let lam_exp : ℝ := (j₀ + 4 : ℝ) / (2 * J' : ℝ)
            let err_P : ℝ := C_err * (1 + H / A ^ 2) ^ j₀ * K⁻¹ *
              (M_inf P) ^ (1 - lam_exp) *
              (A * (1 + H / A ^ 2) ^ (2 * J') * Real.sqrt (S_norm_sq (2 * J') A (h P))) ^ lam_exp
            Assembly3DProp63L1.HasAmpBoundJ j₀ A err_P (e_new P)) ∧
          -- (5) Killed-direction pointwise bound
          (∀ P ∈ S_par, ∀ ρ : ℝ, ∀ u ∈ unitSphere 3,
            (∀ θ ∈ Θ, ‖u - θ‖ < 2 / A →
              Metric.closedBall (chartBeta P P_star A θ (e₁ θ) (e₂ θ)) (2 * K ^ 2) ⊆ Ω (cOf P) θ) →
            ‖h_new P ρ u‖ ≤
              C_kill_M * K ^ ((3 : ℤ) - (M : ℤ)) * M_inf P +
              C_kill_tail * K ^ ((3 : ℤ) - 4 * (J' : ℤ)) *
                A * (1 + H / A ^ 2) ^ (2 * J') * Real.sqrt (S_norm_sq (2 * J') A (h P))) ∧
          -- (6) `L¹` deletion cost per parameter `P`
          (∀ P ∈ S_par, ∀ C_amp : ℝ, 1 ≤ P.2 → A ≤ Real.sqrt P.2 → 0 ≤ C_amp →
            Assembly3DProp63L1.HasAmpBoundJ 4 A C_amp (h P) →
            let lam_exp : ℝ := (j₀ + 4 : ℝ) / (2 * J' : ℝ)
            let err_P : ℝ := C_err * (1 + H / A ^ 2) ^ j₀ * K⁻¹ *
              (M_inf P) ^ (1 - lam_exp) *
              (A * (1 + H / A ^ 2) ^ (2 * J') * Real.sqrt (S_norm_sq (2 * J') A (h P))) ^ lam_exp
            let del_cnt : ℕ := (Θ.filter (fun θ =>
              ¬ Disjoint (Metric.closedBall (chartBeta P P_star A θ (e₁ θ) (e₂ θ)) (K ^ 2)) (Ω (cOf P) θ))).card
            eLpNorm (fun x =>
              Assembly3DProp63L1.polarInvFourier (Assembly3DProp63L1.polarDensity P (h P)) x -
              Assembly3DProp63L1.polarInvFourier (Assembly3DProp63L1.polarDensity P (h_new P)) x) 1 volume ≤
              ENNReal.ofReal (C_L1 * P.2 ^ 2 * (err_P + ((del_cnt : ℝ) / A ^ 2 + K ^ (-(M : ℤ))) * C_amp))) ∧
          -- (7) `L²` orthogonality across children
          ((∀ θ ∈ Θ, ∀ z : Fin 3 → ℤ, ∃ c_win : ι,
              ∀ P ∈ S_par, cOf P ≠ c_win →
                (∀ i : Fin 3, ((z i : ℝ) - 1) * K ^ 2 ≤ chartBeta P P_star A θ (e₁ θ) (e₂ θ) i ∧
                              chartBeta P P_star A θ (e₁ θ) (e₂ θ) i ≤ ((z i : ℝ) + 2) * K ^ 2) →
                {x : Space 3 | ∀ i : Fin 3, ((z i : ℝ) - 1) * K ^ 2 ≤ x i ∧ x i ≤ ((z i : ℝ) + 2) * K ^ 2} ⊆
                  Ω (cOf P) θ) →
            (∫ p : Metric.sphere (0 : Space 3) 1 × ℝ,
                ‖∑ P ∈ S_par, Assembly3DProp63L1.polarDensity P (h_new P) p‖ ^ 2
                  ∂((volume : Measure (Space 3)).toSphere.prod volume)) ≤
              (1 + H ^ (-2 : ℤ)) * ∑ c ∈ I_child,
                (∫ p : Metric.sphere (0 : Space 3) 1 × ℝ,
                  ‖∑ P ∈ S_par.filter (fun P => cOf P = c), Assembly3DProp63L1.polarDensity P (h P) p‖ ^ 2
                    ∂((volume : Measure (Space 3)).toSphere.prod volume)) +
              C_L2 * (1 + H ^ 2) * (S_par.card : ℝ) *
                ∑ P ∈ S_par, P.2 ^ 2 *
                  (K ^ (-(2 * M : ℤ)) * (M_inf P) ^ 2 +
                   K ^ (-(8 * J' : ℤ)) * (1 + H / A ^ 2) ^ (4 * J') * S_norm_sq (2 * J') A (h P))) := by
  -- Collect all universal constants depending only on `(c₀, C₀, j₀, J', M)`!
  obtain ⟨ζ, hζ_nn, hζ_cd, hζ_int, hζ_mass, hζ_grad_int, hζ_tail, hζ_fsupp⟩ := exists_mollifier_zeta
  obtain ⟨C_M, hCM_pos, hζ_tail_M⟩ := hζ_tail M
  obtain ⟨C_err_op, C_kill_tail_op, hCerrop_pos, hCkt_pos, hMult_all⟩ :=
    lem_6_2_multiplier hζ_nn hζ_cd hζ_int hζ_mass hζ_grad_int hζ_tail hζ_fsupp j₀ J' hjJ
  obtain ⟨C_kill_M_op, hCkm_pos, hMult_M⟩ := hMult_all M
  obtain ⟨C_lam, hClam_pos, hPOU⟩ := Assembly3DProp63L1.exists_sphere_partition_of_unity_deriv (2 * J')
  obtain ⟨C_pack, hCpack_pos, hPack⟩ := Assembly3DProp63L1.sphere_cap_packing_le
  obtain ⟨C_g, hCg1, hGeom⟩ := exists_chart_geom_bounds c₀ C₀ hc₀ hc₀C₀ 0
  obtain ⟨C_L2_v, hCL2v_pos, hVL2⟩ := vChart_L2_le c₀ C₀ hc₀ hc₀C₀
  obtain ⟨C_fwd, hCfwd1, hFwd⟩ := chart_forward_sum_Sob_le hArch c₀ C₀ hc₀ hc₀C₀ J' C_lam hClam_pos
  obtain ⟨C_u_j0, hCuj01, hUderiv_j0⟩ := uChart_deriv_le c₀ C₀ hc₀ hc₀C₀ j₀ C_lam hClam_pos
  obtain ⟨C_back, hCback1, hBack⟩ := chart_backward_sum_S_norm_le hArch c₀ C₀ hc₀ hc₀C₀ J' C_lam hClam_pos
  obtain ⟨C_L1_base, hCL1b_pos, hL1_cost⟩ := parent_step_L1_cost c₀ C₀ hc₀ hc₀C₀ C_lam hClam_pos
  let K_ov : ℝ := C_pack * 4 + 1
  have hKov1 : 1 ≤ K_ov := by dsimp [K_ov]; linarith
  let C_lam_max : ℝ := max 1 ((Finset.range (j₀ + 1)).sup' ⟨0, Finset.mem_range.2 (Nat.succ_pos _)⟩ C_lam)
  have hClm1 : 1 ≤ C_lam_max := le_max_left _ _
  have hClm_ge : ∀ l ≤ j₀, C_lam l ≤ C_lam_max := fun l hl =>
    (Finset.le_sup' C_lam (Finset.mem_range.2 (Nat.lt_succ_of_le hl))).trans (le_max_right _ _)
  let lam_exp : ℝ := (j₀ + 4 : ℝ) / (2 * J' : ℝ)
  have hJ'_pos : 0 < (J' : ℝ) := by exact_mod_cast (by omega : 0 < J')
  have hlam_pos : 0 < lam_exp := by dsimp [lam_exp]; positivity
  have hlam_lt1 : lam_exp < 1 := by
    dsimp [lam_exp]; rw [div_lt_one (by positivity)]; exact_mod_cast hjJ
  have h1mlam_pos : 0 < 1 - lam_exp := by linarith
  let C_d_sob : ℝ := ((2 * J' + 1 : ℝ)) * (6 * Real.pi) ^ (4 * J')
  let C_SJ : ℝ := C_back * C_d_sob * C_fwd + 1
  let C_m : ℝ := K_ov * (2 : ℝ) ^ j₀ * C_lam_max ^ 2 + 1
  let C_err : ℝ := K_ov * C_u_j0 * (j₀ + 1 : ℝ) * C_err_op *
    (Real.sqrt C_L2_v) ^ (1 - lam_exp) * (Real.sqrt C_fwd) ^ lam_exp + 1
  let C_kill_M : ℝ := K_ov * C_g * C_kill_M_op * Real.sqrt C_L2_v + 1
  let C_kill_tail : ℝ := K_ov * C_g * C_kill_tail_op * Real.sqrt C_fwd + 1
  let C_L1 : ℝ := C_L1_base * max 1 C_M + 1
  let C_L2_real : ℝ := max (2 * C_M ^ 2 * (4 * C_pack * C_L2_v + 1)) (2 * C_fwd) + 1
  have hCSJ1 : 1 ≤ C_SJ := by
    dsimp [C_SJ, C_d_sob]
    have : 0 ≤ C_back * (((2 * J' + 1 : ℝ)) * (6 * Real.pi) ^ (4 * J')) * C_fwd := by positivity
    linarith
  have hCm1 : 1 ≤ C_m := by
    dsimp [C_m, K_ov]
    have : 0 ≤ (C_pack * 4 + 1) * (2 : ℝ) ^ j₀ * C_lam_max ^ 2 := by positivity
    linarith
  have hCerr_pos : 0 < C_err := by dsimp [C_err, K_ov]; positivity
  have hCkm_tot : 0 < C_kill_M := by dsimp [C_kill_M, K_ov]; positivity
  have hCkt_tot : 0 < C_kill_tail := by dsimp [C_kill_tail, K_ov]; positivity
  have hCL1_pos : 0 < C_L1 := by dsimp [C_L1]; positivity
  have hCL2_pos : 0 < C_L2_real := by dsimp [C_L2_real]; positivity
  refine ⟨C_SJ, C_m, C_err, C_kill_M, C_kill_tail, C_L1, C_L2_real,
    hCSJ1, hCm1, hCerr_pos, hCkm_tot, hCkt_tot, hCL1_pos, hCL2_pos, ?_⟩
  intro ι _ H A K r_lo r_hi P_star S_par cOf I_child Θ e₁ e₂ Ω h M_inf
    hH hA hK12 hc0K hrlo_ge hrlo_lt hrhi_le hPdist hcOf_mem hΘ hFr hΩ_mb hh_cd hh_rsupp hMinf
  have hH_pos : 0 < H := by linarith
  have hA_pos : 0 < A := by linarith
  have hK_pos : 0 < K := by linarith
  have hK1 : 1 ≤ K := by linarith
  have hHA_nn : 0 ≤ H / A ^ 2 := by positivity
  -- Partition of unity `lam` on `Θ`
  obtain ⟨lam, hlam_cd, hlam_Icc, hlam_sq, hlam_supp, hlam_deriv⟩ := hPOU A Θ hA hΘ
  -- Support check: `Icc r_lo r_hi ⊆ Icc (c₀ / 2) (2 * C₀)` and `Icc (r_lo - K⁻¹) (r_hi + K⁻¹) ⊆ Icc (c₀ / 3) (2 * C₀ + 1)`
  have hh_supp : ∀ P ∈ S_par, ∀ ρ ∉ Icc (c₀ / 2) (2 * C₀), ∀ u, h P ρ u = 0 := fun P hP ρ hρ u =>
    hh_rsupp P hP ρ (fun h1 => hρ ⟨le_trans hrlo_ge h1.1, le_trans h1.2 hrhi_le⟩) u
  have hKinv_c0 : K⁻¹ ≤ c₀ / 12 := by
    rw [inv_le_iff_one_le_mul₀ hK_pos]
    have : 12 ≤ K * c₀ := by linarith
    linarith
  have hKinv_1 : K⁻¹ ≤ 1 / 12 := by
    rw [inv_le_iff_one_le_mul₀ hK_pos]; linarith
  -- Construct `v`, `b`, `β`, `w`, `h_new`, `m_new`, `e_new`!
  let β : Param 3 → Space 3 → Space 3 := fun P θ => chartBeta P P_star A θ (e₁ θ) (e₂ θ)
  let v : Param 3 → Space 3 → Space 3 → ℂ := fun P θ =>
    vChart c₀ C₀ P P_star A θ (e₁ θ) (e₂ θ) (lam θ) (h P)
  let b : Param 3 → Space 3 → Space 3 → ℝ := fun P θ => bOmega ζ K (Ω (cOf P) θ)
  let w : Param 3 → Space 3 → Space 3 → ℂ := fun P θ => M_op (b P θ) (β P θ) (v P θ)
  let h_new : Param 3 → ℝ → Space 3 → ℂ := fun P ρ ω_dir =>
    ∑ θ ∈ Θ, uChart c₀ C₀ P P_star A θ (e₁ θ) (e₂ θ) (lam θ) (w P θ) ρ ω_dir
  let m_new : Param 3 → Space 3 → ℂ := fun P ω_dir =>
    ∑ θ ∈ Θ, (((lam θ ω_dir) ^ 2 * b P θ (β P θ) : ℝ) : ℂ)
  let e_new : Param 3 → ℝ → Space 3 → ℂ := fun P ρ ω_dir =>
    ∑ θ ∈ Θ, uChart c₀ C₀ P P_star A θ (e₁ θ) (e₂ θ) (lam θ)
      (fun ξ => w P θ ξ - ((b P θ (β P θ) : ℝ) : ℂ) * v P θ ξ) ρ ω_dir
  -- Collect `v` properties and `lem_6_2_multiplier` properties for every `P ∈ S_par`, `θ ∈ Θ`
  have hv_props : ∀ P ∈ S_par, ∀ θ ∈ Θ, ContDiff ℝ (∞ : WithTop ℕ∞) (v P θ) ∧ HasCompactSupport (v P θ) ∧
      (∀ ξ : Space 3, ¬(ξ 0 ∈ Icc (c₀ / 2) (2 * C₀) ∧ ξ 1 ^ 2 + ξ 2 ^ 2 ≤ (2 * ξ 0) ^ 2) → v P θ ξ = 0) :=
    fun P hP θ hθ => vChart_contDiff_and_support c₀ C₀ hc₀ hc₀C₀ P P_star A hA θ (e₁ θ) (e₂ θ)
      (hFr θ hθ).1 (hFr θ hθ).2.1 (mem_sphere_zero_iff_norm.1 (hΘ.1 θ hθ))
      (hFr θ hθ).2.2.1 (hFr θ hθ).2.2.2.1 (hFr θ hθ).2.2.2.2.1
      (lam θ) (hlam_cd θ hθ) (hlam_supp θ hθ) (h P) (hh_cd P hP) (hh_supp P hP)
  have hv_rsupp : ∀ P ∈ S_par, ∀ θ ∈ Θ, ∀ ξ : Space 3, ξ 0 ∉ Icc r_lo r_hi → v P θ ξ = 0 := by
    intro P hP θ _ ξ hξ
    dsimp [v]; unfold vChart; split_ifs
    · rw [hh_rsupp P hP (ξ 0) hξ]; simp
    · rfl
  have hM_props := fun P hP θ hθ =>
    hMult_M K (Ω (cOf P) θ) (β P θ) (v P θ) hK1 (hΩ_mb (cOf P) θ).1 (hΩ_mb (cOf P) θ).2
      (hv_props P hP θ hθ).1 (hv_props P hP θ hθ).2.1
  have hw_rsupp : ∀ P ∈ S_par, ∀ θ ∈ Θ, ∀ ξ : Space 3, ξ 0 ∉ Icc (r_lo - K⁻¹) (r_hi + K⁻¹) → w P θ ξ = 0 := by
    intro P hP θ hθ ξ hξ
    refine (hM_props P hP θ hθ).2.1 ξ fun η hη => hv_rsupp P hP θ hθ η fun hηI => hξ ?_
    have h0 : |η 0 - ξ 0| ≤ ‖η - ξ‖ := by
      simpa [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (η - ξ) 0
    have hab := abs_le.1 (h0.trans hη.le)
    exact ⟨by linarith [hηI.1], by linarith [hηI.2]⟩
  have hw_supp3 : ∀ P ∈ S_par, ∀ θ ∈ Θ, ∀ ξ : Space 3, ξ 0 ∉ Icc (c₀ / 3) (2 * C₀ + 1) → w P θ ξ = 0 :=
    fun P hP θ hθ ξ hξ => hw_rsupp P hP θ hθ ξ fun h1 => hξ ⟨by linarith [h1.1], by linarith [h1.2]⟩
  have hw_cs : ∀ P ∈ S_par, ∀ θ ∈ Θ, HasCompactSupport (w P θ) := by
    intro P hP θ hθ
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Space 3) (6 * C₀ + 1)) fun ξ hξ => ?_
    simp only [Function.mem_support, ne_eq] at hξ
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra hgt; push Not at hgt
    apply hξ
    refine (hM_props P hP θ hθ).2.1 ξ fun η hη => (hv_props P hP θ hθ).2.2 η fun hgood => ?_
    have hη_le : ‖η‖ ≤ 6 * C₀ := by
      have hsq : ‖η‖ ^ 2 ≤ (6 * C₀) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp only [Real.norm_eq_abs, sq_abs]
        have h0nn : 0 ≤ η 0 := by linarith [hgood.1.1]
        nlinarith [hgood.1.2, hgood.2]
      exact le_of_sq_le_sq hsq (by linarith)
    have htri : ‖ξ‖ ≤ ‖η‖ + ‖η - ξ‖ := by
      have : ξ = η - (η - ξ) := by abel
      conv_lhs => rw [this]
      exact norm_sub_le _ _
    linarith
  have hwd_cd : ∀ P ∈ S_par, ∀ θ ∈ Θ, ContDiff ℝ (∞ : WithTop ℕ∞) (fun ξ => w P θ ξ - ((b P θ (β P θ) : ℝ) : ℂ) * v P θ ξ) :=
    fun P hP θ hθ => (hM_props P hP θ hθ).1.sub (contDiff_const.mul (hv_props P hP θ hθ).1)
  have hwd_supp3 : ∀ P ∈ S_par, ∀ θ ∈ Θ, ∀ ξ : Space 3, ξ 0 ∉ Icc (c₀ / 3) (2 * C₀ + 1) →
      w P θ ξ - ((b P θ (β P θ) : ℝ) : ℂ) * v P θ ξ = 0 := fun P hP θ hθ ξ hξ => by
    rw [hw_supp3 P hP θ hθ ξ hξ, hv_rsupp P hP θ hθ ξ (fun h1 => hξ ⟨by linarith [h1.1], by linarith [h1.2]⟩)]
    simp
  -- Single-direction Sobolev bound `H_norm_sq J' (v P θ) ≤ A² * C_fwd * (1 + H/A²)^{4 J'} * S_norm_sq (2 * J') A (h P)`
  have hFwd_P : ∀ P ∈ S_par, A ^ (-2 : ℤ) * ∑ θ ∈ Θ, Sob_sq (2 * J') (v P θ) ≤
      C_fwd * (1 + H / A ^ 2) ^ (4 * J') * S_norm_sq (2 * J') A (h P) := fun P hP =>
    hFwd H A P P_star Θ e₁ e₂ lam (h P) hH_pos.le hA (hPdist P hP) hΘ hFr hlam_cd hlam_supp hlam_deriv
      (hh_cd P hP) (hh_supp P hP)
  have hH_single : ∀ P ∈ S_par, ∀ θ ∈ Θ,
      Real.sqrt (H_norm_sq J' (v P θ)) ≤
        Real.sqrt C_fwd * (A * (1 + H / A ^ 2) ^ (2 * J') * Real.sqrt (S_norm_sq (2 * J') A (h P))) := by
    intro P hP θ hθ
    have h1 : Sob_sq (2 * J') (v P θ) ≤ ∑ θ' ∈ Θ, Sob_sq (2 * J') (v P θ') :=
      Finset.single_le_sum (fun θ' _ => Sob_sq_nonneg (2 * J') (v P θ')) hθ
    have h2 : H_norm_sq J' (v P θ) ≤ A ^ 2 * (C_fwd * (1 + H / A ^ 2) ^ (4 * J') * S_norm_sq (2 * J') A (h P)) := by
      rw [H_norm_sq_eq_Sob_sq]
      have hA2_inv : A ^ 2 * A ^ (-2 : ℤ) = 1 := by
        rw [← zpow_natCast A 2, ← zpow_add₀ hA_pos.ne', show ((2 : ℕ) : ℤ) + (-2 : ℤ) = 0 by norm_num, zpow_zero]
      calc Sob_sq (2 * J') (v P θ)
          = A ^ 2 * (A ^ (-2 : ℤ) * Sob_sq (2 * J') (v P θ)) := by rw [← mul_assoc, hA2_inv, one_mul]
        _ ≤ A ^ 2 * (A ^ (-2 : ℤ) * ∑ θ' ∈ Θ, Sob_sq (2 * J') (v P θ')) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (zpow_nonneg hA_pos.le _)) (sq_nonneg A)
        _ ≤ A ^ 2 * (C_fwd * (1 + H / A ^ 2) ^ (4 * J') * S_norm_sq (2 * J') A (h P)) :=
            mul_le_mul_of_nonneg_left (hFwd_P P hP) (sq_nonneg A)
    calc Real.sqrt (H_norm_sq J' (v P θ))
        ≤ Real.sqrt (A ^ 2 * (C_fwd * (1 + H / A ^ 2) ^ (4 * J') * S_norm_sq (2 * J') A (h P))) := Real.sqrt_le_sqrt h2
      _ = Real.sqrt C_fwd * (A * (1 + H / A ^ 2) ^ (2 * J') * Real.sqrt (S_norm_sq (2 * J') A (h P))) := by
          rw [show A ^ 2 * (C_fwd * (1 + H / A ^ 2) ^ (4 * J') * S_norm_sq (2 * J') A (h P)) =
            C_fwd * (A * (1 + H / A ^ 2) ^ (2 * J')) ^ 2 * S_norm_sq (2 * J') A (h P) by
              rw [mul_pow, ← pow_mul, show 2 * J' * 2 = 4 * J' by omega]; ring,
            Real.sqrt_mul (by positivity), Real.sqrt_mul (by linarith),
            Real.sqrt_sq (mul_nonneg hA_pos.le (pow_nonneg (by linarith) _))]
          ring
  have hL2_single : ∀ P ∈ S_par, ∀ θ ∈ Θ,
      Real.sqrt (∫ ξ : Space 3, ‖v P θ ξ‖ ^ 2) ≤ Real.sqrt C_L2_v * M_inf P := by
    intro P hP θ hθ
    have h1 := hVL2 P P_star A (M_inf P) θ (e₁ θ) (e₂ θ) (lam θ) (h P) hA (hMinf P hP).1
      (hFr θ hθ).1 (hFr θ hθ).2.1 (mem_sphere_zero_iff_norm.1 (hΘ.1 θ hθ))
      (hFr θ hθ).2.2.1 (hFr θ hθ).2.2.2.1 (hFr θ hθ).2.2.2.2.1
      (hlam_cd θ hθ) (hlam_Icc θ hθ) (hlam_supp θ hθ) (hh_cd P hP) (hh_supp P hP) (hMinf P hP).2
    calc Real.sqrt (∫ ξ : Space 3, ‖v P θ ξ‖ ^ 2)
        ≤ Real.sqrt (C_L2_v * M_inf P ^ 2) := Real.sqrt_le_sqrt h1
      _ = Real.sqrt C_L2_v * M_inf P := by
          rw [Real.sqrt_mul hCL2v_pos.le, Real.sqrt_sq (hMinf P hP).1]
  -- Helper: `HasAmpBoundJ j₀` on `e_new P` (used in BOTH (4) and (6)!)
  have he_amp_all : ∀ P ∈ S_par,
      let err_P : ℝ := C_err * (1 + H / A ^ 2) ^ j₀ * K⁻¹ *
        (M_inf P) ^ (1 - lam_exp) *
        (A * (1 + H / A ^ 2) ^ (2 * J') * Real.sqrt (S_norm_sq (2 * J') A (h P))) ^ lam_exp
      Assembly3DProp63L1.HasAmpBoundJ j₀ A err_P (e_new P) := by
    intro P hP
    dsimp only
    have he_cd : ContDiff ℝ (∞ : WithTop ℕ∞) (fun p : ℝ × Space 3 => e_new P p.1 p.2) :=
      ContDiff.sum fun θ hθ =>
        (uChart_contDiff_and_support c₀ C₀ hc₀ hc₀C₀ P P_star A hA θ (e₁ θ) (e₂ θ)
          (hFr θ hθ).1 (hFr θ hθ).2.1 (mem_sphere_zero_iff_norm.1 (hΘ.1 θ hθ))
          (hFr θ hθ).2.2.1 (hFr θ hθ).2.2.2.1 (hFr θ hθ).2.2.2.2.1
          (lam θ) (hlam_cd θ hθ) (hlam_supp θ hθ) _ (hwd_cd P hP θ hθ) (hwd_supp3 P hP θ hθ)).1
    refine ⟨fun a b' hab ρ u hu => ?_, he_cd⟩
    let u_err : Space 3 → ℝ → Space 3 → ℂ := fun θ =>
      uChart c₀ C₀ P P_star A θ (e₁ θ) (e₂ θ) (lam θ) (fun ξ => w P θ ξ - ((b P θ (β P θ) : ℝ) : ℂ) * v P θ ξ)
    have hu_err_props : ∀ θ ∈ Θ, ContDiff ℝ (∞ : WithTop ℕ∞) (fun p : ℝ × Space 3 => u_err θ p.1 p.2) ∧
        (∀ r x, ¬(r ∈ Icc (c₀ / 3) (2 * C₀ + 1) ∧ ‖x - θ‖ ≤ 2 / A) → u_err θ r x = 0) :=
      fun θ hθ => uChart_contDiff_and_support c₀ C₀ hc₀ hc₀C₀ P P_star A hA θ (e₁ θ) (e₂ θ)
        (hFr θ hθ).1 (hFr θ hθ).2.1 (mem_sphere_zero_iff_norm.1 (hΘ.1 θ hθ))
        (hFr θ hθ).2.2.1 (hFr θ hθ).2.2.2.1 (hFr θ hθ).2.2.2.2.1
        (lam θ) (hlam_cd θ hθ) (hlam_supp θ hθ) _ (hwd_cd P hP θ hθ) (hwd_supp3 P hP θ hθ)
    let Θ_near := Θ.filter (fun θ => ‖u - θ‖ ≤ 2 / A)
    have hcard_near : (Θ_near.card : ℝ) ≤ K_ov := by
      have hpk := hPack A (2 / A) u Θ_near hA (by rw [div_le_div_iff₀ hA_pos hA_pos]; linarith) hu
        (fun θ hθ => hΘ.1 θ (Finset.mem_filter.1 hθ).1)
        (fun θ₁ h₁ θ₂ h₂ hne => hΘ.2.1 θ₁ (Finset.mem_filter.1 h₁).1 θ₂ (Finset.mem_filter.1 h₂).1 hne)
        (fun θ hθ => by rw [norm_sub_rev]; exact (Finset.mem_filter.1 hθ).2)
      have hmul2 : (2 / A * A) ^ 2 = 4 := by field_simp [hA_pos.ne']; norm_num
      rw [hmul2] at hpk; dsimp [K_ov]; linarith
    -- Linearity + filter to `Θ_near`
    have hsum_eq : iteratedDeriv a (fun r => iteratedFDeriv ℝ b' (e_new P r) u) ρ =
        ∑ θ ∈ Θ_near, iteratedDeriv a (fun r => iteratedFDeriv ℝ b' (u_err θ r) u) ρ := by
      have hfd_s : ∀ r : ℝ, iteratedFDeriv ℝ b' (e_new P r) u = ∑ θ ∈ Θ_near, iteratedFDeriv ℝ b' (u_err θ r) u := by
        intro r
        have hEv_r : e_new P r =ᶠ[nhds u] fun x => ∑ θ ∈ Θ_near, u_err θ r x := by
          have hopen : IsOpen (⋂ θ ∈ Θ \ Θ_near, {x : Space 3 | 2 / A < ‖x - θ‖}) :=
            isOpen_biInter_finset fun θ _ => isOpen_lt continuous_const (continuous_id.sub continuous_const).norm
          have hu_mem : u ∈ ⋂ θ ∈ Θ \ Θ_near, {x : Space 3 | 2 / A < ‖x - θ‖} := by
            simp only [Set.mem_iInter, Set.mem_ofPred_eq]; intro θ hθ
            have hm := Finset.mem_sdiff.1 hθ
            by_contra hle; push Not at hle; exact hm.2 (Finset.mem_filter.2 ⟨hm.1, hle⟩)
          filter_upwards [hopen.mem_nhds hu_mem] with x hx
          simp only [Set.mem_iInter, Set.mem_ofPred_eq] at hx
          dsimp [e_new]
          refine (Finset.sum_subset (Finset.filter_subset _ Θ) fun θ hθ hnot => ?_).symm
          exact (hu_err_props θ hθ).2 r x fun hok => by linarith [hok.2, hx θ (Finset.mem_sdiff.2 ⟨hθ, hnot⟩)]
        rw [(hEv_r.iteratedFDeriv ℝ b').eq_of_nhds]
        have hrec : ∀ (S : Finset (Space 3)), S ⊆ Θ →
            iteratedFDeriv ℝ b' (fun x => ∑ θ ∈ S, u_err θ r x) u = ∑ θ ∈ S, iteratedFDeriv ℝ b' (u_err θ r) u := by
          intro S; induction S using Finset.induction_on with
          | empty => intro _; simp only [Finset.sum_empty]; cases b' with
            | zero => ext v; simp | succ b'' => rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero b'')]; rfl
          | insert θ s hθs ih =>
            intro hsub
            have hfn : (fun x => ∑ θ' ∈ insert θ s, u_err θ' r x) = u_err θ r + fun x => ∑ θ' ∈ s, u_err θ' r x := by
              ext x; exact Finset.sum_insert hθs
            have hc1 : ContDiff ℝ (∞ : WithTop ℕ∞) (u_err θ r) :=
              (hu_err_props θ (hsub (Finset.mem_insert_self θ s))).1.comp (contDiff_const.prodMk contDiff_id)
            have hc2 : ContDiff ℝ (∞ : WithTop ℕ∞) (fun x => ∑ θ' ∈ s, u_err θ' r x) :=
              ContDiff.sum fun θ' hθ' => (hu_err_props θ' (hsub (Finset.mem_insert_of_mem hθ'))).1.comp
                (contDiff_const.prodMk contDiff_id)
            rw [hfn, Finset.sum_insert hθs,
              iteratedFDeriv_add_apply (hc1.contDiffAt.of_le (by simp)) (hc2.contDiffAt.of_le (by simp)),
              ih ((Finset.subset_insert θ s).trans hsub)]
        exact hrec Θ_near (Finset.filter_subset _ Θ)
      simp_rw [hfd_s]
      have hcd_th : ∀ θ ∈ Θ, ContDiff ℝ (∞ : WithTop ℕ∞) (fun r : ℝ => iteratedFDeriv ℝ b' (u_err θ r) u) := by
        intro θ hθ
        have hmap : (fun r : ℝ => iteratedFDeriv ℝ b' (u_err θ r) u) =
            fun r => (iteratedFDeriv ℝ b' (fun q : ℝ × Space 3 => u_err θ q.1 q.2) (r, u)).compContinuousLinearMap
              (fun _ => ContinuousLinearMap.inr ℝ ℝ (Space 3)) := by
          ext r m
          have h1 := (ContinuousLinearMap.inr ℝ ℝ (Space 3)).iteratedFDeriv_comp_right
            (f := fun q : ℝ × Space 3 => u_err θ (r + q.1) q.2)
            ((hu_err_props θ hθ).1.comp ((contDiff_const.add contDiff_fst).prodMk contDiff_snd)) (i := b') u (by simp)
          have h2 : (fun q : ℝ × Space 3 => u_err θ (r + q.1) q.2) ∘ ContinuousLinearMap.inr ℝ ℝ (Space 3) = u_err θ r := by
            ext y; simp
          rw [h2] at h1
          have h3 : iteratedFDeriv ℝ b' (fun q : ℝ × Space 3 => u_err θ (r + q.1) q.2) (0, u) =
              iteratedFDeriv ℝ b' (fun q : ℝ × Space 3 => u_err θ q.1 q.2) (r, u) := by
            have hadd : (fun q : ℝ × Space 3 => u_err θ (r + q.1) q.2) =
                fun q => (fun z : ℝ × Space 3 => u_err θ z.1 z.2) (q + (r, 0)) := by
              ext ⟨a', b''⟩; simp [add_comm]
            rw [hadd]
            simpa using iteratedFDeriv_comp_add_right b' (r, (0 : Space 3))
              (f := fun z : ℝ × Space 3 => u_err θ z.1 z.2) (0, u)
          have h4 := congr_arg (fun T => T m) h1
          simpa [ContinuousMultilinearMap.compContinuousLinearMap_apply, h3] using h4
        rw [hmap]
        let compL : ContinuousMultilinearMap ℝ (fun _ : Fin b' => ℝ × Space 3) ℂ →L[ℝ]
            ContinuousMultilinearMap ℝ (fun _ : Fin b' => Space 3) ℂ :=
          LinearMap.mkContinuous
            { toFun := fun M => M.compContinuousLinearMap (fun _ => ContinuousLinearMap.inr ℝ ℝ (Space 3))
              map_add' := fun M₁ M₂ => by ext m; simp
              map_smul' := fun c M => by ext m; simp }
            1
            (fun M => by
              rw [one_mul]
              refine (M.norm_compContinuousLinearMap_le (fun _ => ContinuousLinearMap.inr ℝ ℝ (Space 3))).trans ?_
              have hinr : ‖ContinuousLinearMap.inr ℝ ℝ (Space 3)‖ ≤ 1 :=
                ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by simp
              exact mul_le_of_le_one_right (norm_nonneg M)
                (by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]; exact pow_le_one₀ (norm_nonneg _) hinr))
        exact compL.contDiff.comp (((hu_err_props θ hθ).1.iteratedFDeriv_right (m := (∞ : WithTop ℕ∞)) (by simp)).comp
          (contDiff_id.prodMk contDiff_const))
      have hrec_r : ∀ (j : ℕ) (S : Finset (Space 3)), S ⊆ Θ → ∀ r : ℝ,
          iteratedDeriv j (fun s => ∑ θ ∈ S, iteratedFDeriv ℝ b' (u_err θ s) u) r =
            ∑ θ ∈ S, iteratedDeriv j (fun s => iteratedFDeriv ℝ b' (u_err θ s) u) r := by
        intro j; induction j with
        | zero => intro S _ r; simp [iteratedDeriv_zero]
        | succ j ih =>
          intro S hsub r
          rw [iteratedDeriv_succ, show iteratedDeriv j (fun s => ∑ θ ∈ S, iteratedFDeriv ℝ b' (u_err θ s) u) =
            fun s => ∑ θ ∈ S, iteratedDeriv j (fun t => iteratedFDeriv ℝ b' (u_err θ t) u) s from funext fun s => ih S hsub s,
            deriv_fun_sum fun θ hθ => ((hcd_th θ (hsub hθ)).differentiable_iteratedDeriv j (by simp)) r]
          refine Finset.sum_congr rfl fun θ _ => by rw [iteratedDeriv_succ]
      exact hrec_r a Θ_near (Finset.filter_subset _ Θ) ρ
    rw [hsum_eq]
    -- Bound each `θ ∈ Θ_near` using `uChart_deriv_le` + `lem_6_2_multiplier` (4)!
    have hterm_bd : ∀ θ ∈ Θ_near,
        ‖iteratedDeriv a (fun r => iteratedFDeriv ℝ b' (u_err θ r) u) ρ‖ ≤
          (C_u_j0 * (j₀ + 1 : ℝ) * C_err_op * (Real.sqrt C_L2_v) ^ (1 - lam_exp) * (Real.sqrt C_fwd) ^ lam_exp) *
            (1 + H / A ^ 2) ^ j₀ * K⁻¹ * (M_inf P) ^ (1 - lam_exp) *
            (A * (1 + H / A ^ 2) ^ (2 * J') * Real.sqrt (S_norm_sq (2 * J') A (h P))) ^ lam_exp * A ^ b' := by
      intro θ hθn
      have hθ : θ ∈ Θ := (Finset.mem_filter.1 hθn).1
      have hud := hUderiv_j0 H A P P_star θ (e₁ θ) (e₂ θ) (lam θ) _ hH_pos.le hA (hPdist P hP)
        (hFr θ hθ).1 (hFr θ hθ).2.1 (mem_sphere_zero_iff_norm.1 (hΘ.1 θ hθ))
        (hFr θ hθ).2.2.1 (hFr θ hθ).2.2.2.1 (hFr θ hθ).2.2.2.2.1
        (hlam_cd θ hθ) (hlam_supp θ hθ) (fun j hj u' hu' => hlam_deriv j (by omega) θ hθ u' hu')
        (hwd_cd P hP θ hθ) (hwd_supp3 P hP θ hθ) a b' hab ρ u hu
      have hAb_inv : A ^ b' * A ^ (-(b' : ℤ)) = 1 := by
        rw [← zpow_natCast A b', ← zpow_add₀ hA_pos.ne', add_neg_cancel, zpow_zero]
      have hMinf_nn : 0 ≤ M_inf P := (hMinf P hP).1
      have hSn_nn : 0 ≤ S_norm_sq (2 * J') A (h P) := S_norm_sq_nonneg _ A hA_pos.le _
      have hmult_k : ∀ k ∈ Finset.range (a + b' + 1),
          ‖iteratedFDeriv ℝ k (fun x => w P θ x - ((b P θ (β P θ) : ℝ) : ℂ) * v P θ x)
            (chartXi A (e₁ θ) (e₂ θ) ρ u)‖ ≤
          C_err_op * K⁻¹ * ((Real.sqrt C_L2_v) ^ (1 - lam_exp) * (M_inf P) ^ (1 - lam_exp)) *
            ((Real.sqrt C_fwd) ^ lam_exp * (A * (1 + H / A ^ 2) ^ (2 * J') * Real.sqrt (S_norm_sq (2 * J') A (h P))) ^ lam_exp) := by
        intro k hk
        have hkj0 : k ≤ j₀ := by have := Finset.mem_range.1 hk; omega
        have h4 := (hM_props P hP θ hθ).2.2.2.2.1 k hkj0 (chartXi A (e₁ θ) (e₂ θ) ρ u)
        refine h4.trans ?_
        have h1 : (Real.sqrt (∫ x : Space 3, ‖v P θ x‖ ^ 2)) ^ (1 - lam_exp) ≤
            (Real.sqrt C_L2_v) ^ (1 - lam_exp) * (M_inf P) ^ (1 - lam_exp) := by
          rw [← Real.mul_rpow (Real.sqrt_nonneg _) hMinf_nn]
          exact Real.rpow_le_rpow (Real.sqrt_nonneg _) (hL2_single P hP θ hθ) h1mlam_pos.le
        have h2 : (Real.sqrt (H_norm_sq J' (v P θ))) ^ lam_exp ≤
            (Real.sqrt C_fwd) ^ lam_exp * (A * (1 + H / A ^ 2) ^ (2 * J') * Real.sqrt (S_norm_sq (2 * J') A (h P))) ^ lam_exp := by
          rw [← Real.mul_rpow (Real.sqrt_nonneg _) (mul_nonneg (mul_nonneg hA_pos.le (pow_nonneg (by linarith) _)) (Real.sqrt_nonneg _))]
          exact Real.rpow_le_rpow (Real.sqrt_nonneg _) (hH_single P hP θ hθ) hlam_pos.le
        exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity)) h2
          (Real.rpow_nonneg (Real.sqrt_nonneg _) _) (by positivity)
      have hpow_ab : (1 + H / A ^ 2) ^ (a + b') ≤ (1 + H / A ^ 2) ^ j₀ := pow_le_pow_right₀ (by linarith) hab
      have hcard_ab : ((a + b' + 1 : ℕ) : ℝ) ≤ (j₀ + 1 : ℝ) := by exact_mod_cast (by omega : a + b' + 1 ≤ j₀ + 1)
      have hsum_k : ∑ k ∈ Finset.range (a + b' + 1),
            ‖iteratedFDeriv ℝ k (fun x => w P θ x - ((b P θ (β P θ) : ℝ) : ℂ) * v P θ x)
              (chartXi A (e₁ θ) (e₂ θ) ρ u)‖ ≤
          (j₀ + 1 : ℝ) * (C_err_op * K⁻¹ * ((Real.sqrt C_L2_v) ^ (1 - lam_exp) * (M_inf P) ^ (1 - lam_exp)) *
            ((Real.sqrt C_fwd) ^ lam_exp * (A * (1 + H / A ^ 2) ^ (2 * J') * Real.sqrt (S_norm_sq (2 * J') A (h P))) ^ lam_exp)) := by
        refine (Finset.sum_le_sum hmult_k).trans ?_
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hcard_ab (by positivity)
      calc ‖iteratedDeriv a (fun r => iteratedFDeriv ℝ b' (u_err θ r) u) ρ‖
          = A ^ b' * (A ^ (-(b' : ℤ)) * ‖iteratedDeriv a (fun r => iteratedFDeriv ℝ b' (u_err θ r) u) ρ‖) := by
            rw [← mul_assoc, hAb_inv, one_mul]
        _ ≤ A ^ b' * (C_u_j0 * (1 + H / A ^ 2) ^ (a + b') *
              ∑ k ∈ Finset.range (a + b' + 1),
                ‖iteratedFDeriv ℝ k (fun x => w P θ x - ((b P θ (β P θ) : ℝ) : ℂ) * v P θ x)
                  (chartXi A (e₁ θ) (e₂ θ) ρ u)‖) := mul_le_mul_of_nonneg_left hud (pow_nonneg hA_pos.le _)
        _ ≤ A ^ b' * (C_u_j0 * (1 + H / A ^ 2) ^ j₀ *
              ((j₀ + 1 : ℝ) * (C_err_op * K⁻¹ * ((Real.sqrt C_L2_v) ^ (1 - lam_exp) * (M_inf P) ^ (1 - lam_exp)) *
                ((Real.sqrt C_fwd) ^ lam_exp * (A * (1 + H / A ^ 2) ^ (2 * J') * Real.sqrt (S_norm_sq (2 * J') A (h P))) ^ lam_exp)))) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left hpow_ab (by linarith)) hsum_k
              (Finset.sum_nonneg fun _ _ => norm_nonneg _) (by positivity)) (pow_nonneg hA_pos.le _)
        _ = _ := by ring
    have hMinf_nn : 0 ≤ M_inf P := (hMinf P hP).1
    have hSn_nn : 0 ≤ S_norm_sq (2 * J') A (h P) := S_norm_sq_nonneg _ A hA_pos.le _
    calc ‖∑ θ ∈ Θ_near, iteratedDeriv a (fun r => iteratedFDeriv ℝ b' (u_err θ r) u) ρ‖
        ≤ ∑ θ ∈ Θ_near, ‖iteratedDeriv a (fun r => iteratedFDeriv ℝ b' (u_err θ r) u) ρ‖ := norm_sum_le _ _
      _ ≤ (Θ_near.card : ℝ) *
            ((C_u_j0 * (j₀ + 1 : ℝ) * C_err_op * (Real.sqrt C_L2_v) ^ (1 - lam_exp) * (Real.sqrt C_fwd) ^ lam_exp) *
              (1 + H / A ^ 2) ^ j₀ * K⁻¹ * (M_inf P) ^ (1 - lam_exp) *
              (A * (1 + H / A ^ 2) ^ (2 * J') * Real.sqrt (S_norm_sq (2 * J') A (h P))) ^ lam_exp * A ^ b') := by
          refine (Finset.sum_le_sum hterm_bd).trans ?_; rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ K_ov *
            ((C_u_j0 * (j₀ + 1 : ℝ) * C_err_op * (Real.sqrt C_L2_v) ^ (1 - lam_exp) * (Real.sqrt C_fwd) ^ lam_exp) *
              (1 + H / A ^ 2) ^ j₀ * K⁻¹ * (M_inf P) ^ (1 - lam_exp) *
              (A * (1 + H / A ^ 2) ^ (2 * J') * Real.sqrt (S_norm_sq (2 * J') A (h P))) ^ lam_exp * A ^ b') :=
          mul_le_mul_of_nonneg_right hcard_near (by positivity)
      _ ≤ C_err * (1 + H / A ^ 2) ^ j₀ * K⁻¹ * (M_inf P) ^ (1 - lam_exp) *
            (A * (1 + H / A ^ 2) ^ (2 * J') * Real.sqrt (S_norm_sq (2 * J') A (h P))) ^ lam_exp * A ^ b' := by
          have hCle : K_ov * (C_u_j0 * (j₀ + 1 : ℝ) * C_err_op * (Real.sqrt C_L2_v) ^ (1 - lam_exp) * (Real.sqrt C_fwd) ^ lam_exp) ≤ C_err := by
            dsimp [C_err]; linarith
          calc K_ov * ((C_u_j0 * (j₀ + 1 : ℝ) * C_err_op * (Real.sqrt C_L2_v) ^ (1 - lam_exp) * (Real.sqrt C_fwd) ^ lam_exp) *
                (1 + H / A ^ 2) ^ j₀ * K⁻¹ * (M_inf P) ^ (1 - lam_exp) *
                (A * (1 + H / A ^ 2) ^ (2 * J') * Real.sqrt (S_norm_sq (2 * J') A (h P))) ^ lam_exp * A ^ b')
              = (K_ov * (C_u_j0 * (j₀ + 1 : ℝ) * C_err_op * (Real.sqrt C_L2_v) ^ (1 - lam_exp) * (Real.sqrt C_fwd) ^ lam_exp)) *
                ((1 + H / A ^ 2) ^ j₀ * K⁻¹ * (M_inf P) ^ (1 - lam_exp) *
                  (A * (1 + H / A ^ 2) ^ (2 * J') * Real.sqrt (S_norm_sq (2 * J') A (h P))) ^ lam_exp * A ^ b') := by ring
            _ ≤ C_err * ((1 + H / A ^ 2) ^ j₀ * K⁻¹ * (M_inf P) ^ (1 - lam_exp) *
                  (A * (1 + H / A ^ 2) ^ (2 * J') * Real.sqrt (S_norm_sq (2 * J') A (h P))) ^ lam_exp * A ^ b') :=
                mul_le_mul_of_nonneg_right hCle (by positivity)
            _ = _ := by ring
  -- Now verify all 7 conclusions!
  refine ⟨h_new, e_new, m_new, ?_, ?_, ?_, he_amp_all, ?_, ?_, ?_⟩
  · -- (1) Smoothness and radial support in `[r_lo - K⁻¹, r_hi + K⁻¹]`
    intro P hP
    refine ⟨?_, ?_, (he_amp_all P hP).2, ?_⟩
    · exact ContDiff.sum fun θ hθ =>
        (uChart_contDiff_and_support c₀ C₀ hc₀ hc₀C₀ P P_star A hA θ (e₁ θ) (e₂ θ)
          (hFr θ hθ).1 (hFr θ hθ).2.1 (mem_sphere_zero_iff_norm.1 (hΘ.1 θ hθ))
          (hFr θ hθ).2.2.1 (hFr θ hθ).2.2.2.1 (hFr θ hθ).2.2.2.2.1
          (lam θ) (hlam_cd θ hθ) (hlam_supp θ hθ) (w P θ) (hM_props P hP θ hθ).1 (hw_supp3 P hP θ hθ)).1
    · exact ContDiff.sum fun θ hθ =>
        Complex.ofRealCLM.contDiff.comp (((hlam_cd θ hθ).pow 2).mul contDiff_const)
    · intro ρ hρ u
      refine Finset.sum_eq_zero fun θ hθ => ?_
      unfold uChart; split_ifs
      · dsimp only; rw [hw_rsupp P hP θ hθ (chartXi A (e₁ θ) (e₂ θ) ρ u) hρ]; simp
      · rfl
  · -- (2) Exact decomposition `h_new = m_new * h + e_new` and mask bounds
    intro P hP
    refine ⟨fun ρ u hu => ?_, fun u hu => ?_, fun l hl u hu => ?_⟩
    · dsimp [h_new, m_new, e_new]
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun θ hθ => ?_
      have hcan := uChart_vChart_cancel c₀ C₀ hc₀ hc₀C₀ P P_star A hA θ (e₁ θ) (e₂ θ)
        (hFr θ hθ).1 (hFr θ hθ).2.1 (mem_sphere_zero_iff_norm.1 (hΘ.1 θ hθ))
        (hFr θ hθ).2.2.1 (hFr θ hθ).2.2.2.1 (hFr θ hθ).2.2.2.2.1 (hFr θ hθ).2.2.2.2.2
        (lam θ) (hlam_supp θ hθ) (h P) (hh_supp P hP) ((b P θ (β P θ) : ℝ) : ℂ) ρ u hu
      have hlin : uChart c₀ C₀ P P_star A θ (e₁ θ) (e₂ θ) (lam θ) (w P θ) ρ u =
          uChart c₀ C₀ P P_star A θ (e₁ θ) (e₂ θ) (lam θ) (fun ξ => ((b P θ (β P θ) : ℝ) : ℂ) * v P θ ξ) ρ u +
          uChart c₀ C₀ P P_star A θ (e₁ θ) (e₂ θ) (lam θ) (fun ξ => w P θ ξ - ((b P θ (β P θ) : ℝ) : ℂ) * v P θ ξ) ρ u := by
        unfold uChart; split_ifs <;> ring
      rw [hlin, hcan]; congr 1; push_cast; ring
    · dsimp [m_new]
      rw [← Complex.ofReal_sum, Complex.norm_real, Real.norm_of_nonneg
        (Finset.sum_nonneg fun θ hθ => mul_nonneg (sq_nonneg _)
          (bOmega_mem_Icc hζ_nn hζ_int hζ_mass hK_pos (hΩ_mb (cOf P) θ).1 _).1)]
      calc ∑ θ ∈ Θ, (lam θ u) ^ 2 * b P θ (β P θ)
          ≤ ∑ θ ∈ Θ, (lam θ u) ^ 2 * 1 := Finset.sum_le_sum fun θ hθ =>
            mul_le_mul_of_nonneg_left (bOmega_mem_Icc hζ_nn hζ_int hζ_mass hK_pos (hΩ_mb (cOf P) θ).1 _).2 (sq_nonneg _)
        _ = 1 := by simp_rw [mul_one]; exact hlam_sq u hu
    · -- Derivative bound `‖D^l (m_new P) u‖ ≤ C_m * A ^ l`
      let Θ_near := Θ.filter (fun θ => ‖u - θ‖ ≤ 2 / A)
      have hcard_near : (Θ_near.card : ℝ) ≤ K_ov := by
        have hpk := hPack A (2 / A) u Θ_near hA (by rw [div_le_div_iff₀ hA_pos hA_pos]; linarith) hu
          (fun θ hθ => hΘ.1 θ (Finset.mem_filter.1 hθ).1)
          (fun θ₁ h₁ θ₂ h₂ hne => hΘ.2.1 θ₁ (Finset.mem_filter.1 h₁).1 θ₂ (Finset.mem_filter.1 h₂).1 hne)
          (fun θ hθ => by rw [norm_sub_rev]; exact (Finset.mem_filter.1 hθ).2)
        have hmul2 : (2 / A * A) ^ 2 = 4 := by field_simp [hA_pos.ne']; norm_num
        rw [hmul2] at hpk; dsimp [K_ov]; linarith
      have hEv : m_new P =ᶠ[nhds u] fun x => ∑ θ ∈ Θ_near, (((lam θ x) ^ 2 * b P θ (β P θ) : ℝ) : ℂ) := by
        have hopen : IsOpen (⋂ θ ∈ Θ \ Θ_near, {x : Space 3 | 2 / A < ‖x - θ‖}) :=
          isOpen_biInter_finset fun θ _ => isOpen_lt continuous_const (continuous_id.sub continuous_const).norm
        have hu_mem : u ∈ ⋂ θ ∈ Θ \ Θ_near, {x : Space 3 | 2 / A < ‖x - θ‖} := by
          simp only [Set.mem_iInter, Set.mem_ofPred_eq]; intro θ hθ
          have hm := Finset.mem_sdiff.1 hθ
          by_contra hle; push Not at hle; exact hm.2 (Finset.mem_filter.2 ⟨hm.1, hle⟩)
        filter_upwards [hopen.mem_nhds hu_mem] with x hx
        simp only [Set.mem_iInter, Set.mem_ofPred_eq] at hx
        dsimp [m_new]
        refine (Finset.sum_subset (Finset.filter_subset _ Θ) fun θ hθ hnot => ?_).symm
        rw [hlam_supp θ hθ x (hx θ (Finset.mem_sdiff.2 ⟨hθ, hnot⟩)).le]; simp
      rw [(hEv.iteratedFDeriv ℝ l).eq_of_nhds]
      have hterm_cd : ∀ θ ∈ Θ, ContDiff ℝ (∞ : WithTop ℕ∞) (fun x : Space 3 => (((lam θ x) ^ 2 * b P θ (β P θ) : ℝ) : ℂ)) :=
        fun θ hθ => Complex.ofRealCLM.contDiff.comp (((hlam_cd θ hθ).pow 2).mul contDiff_const)
      have hsum_fd : ∀ (S : Finset (Space 3)), S ⊆ Θ →
          iteratedFDeriv ℝ l (fun x => ∑ θ ∈ S, (((lam θ x) ^ 2 * b P θ (β P θ) : ℝ) : ℂ)) u =
            ∑ θ ∈ S, iteratedFDeriv ℝ l (fun x => (((lam θ x) ^ 2 * b P θ (β P θ) : ℝ) : ℂ)) u := by
        intro S; induction S using Finset.induction_on with
        | empty => intro _; simp only [Finset.sum_empty]; cases l with
          | zero => ext v; simp | succ l' => rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero l')]; rfl
        | insert θ s hθs ih =>
          intro hsub
          have hfn : (fun x => ∑ θ' ∈ insert θ s, (((lam θ' x) ^ 2 * b P θ' (β P θ') : ℝ) : ℂ)) =
              (fun x => (((lam θ x) ^ 2 * b P θ (β P θ) : ℝ) : ℂ)) +
              (fun x => ∑ θ' ∈ s, (((lam θ' x) ^ 2 * b P θ' (β P θ') : ℝ) : ℂ)) := by
            ext x; exact Finset.sum_insert hθs
          rw [hfn, Finset.sum_insert hθs,
            iteratedFDeriv_add_apply ((hterm_cd θ (hsub (Finset.mem_insert_self θ s))).contDiffAt.of_le (by simp))
              ((ContDiff.sum fun θ' hθ' => hterm_cd θ' (hsub (Finset.mem_insert_of_mem hθ'))).contDiffAt.of_le (by simp)),
            ih ((Finset.subset_insert θ s).trans hsub)]
      rw [hsum_fd Θ_near (Finset.filter_subset _ Θ)]
      have hterm_le : ∀ θ ∈ Θ_near,
          ‖iteratedFDeriv ℝ l (fun x => (((lam θ x) ^ 2 * b P θ (β P θ) : ℝ) : ℂ)) u‖ ≤ (2 : ℝ) ^ j₀ * C_lam_max ^ 2 * A ^ l := by
        intro θ hθn
        have hθ : θ ∈ Θ := (Finset.mem_filter.1 hθn).1
        have hrew : (fun x : Space 3 => (((lam θ x) ^ 2 * b P θ (β P θ) : ℝ) : ℂ)) =
            (((b P θ (β P θ) : ℝ) : ℂ) • fun x => ((lam θ x : ℝ) : ℂ) * ((lam θ x : ℝ) : ℂ)) := by
          ext x; push_cast; simp [smul_eq_mul, sq, mul_comm]
        have hcd_sq : ContDiff ℝ (∞ : WithTop ℕ∞) (fun x : Space 3 => ((lam θ x : ℝ) : ℂ) * ((lam θ x : ℝ) : ℂ)) :=
          (Complex.ofRealCLM.contDiff.comp (hlam_cd θ hθ)).mul (Complex.ofRealCLM.contDiff.comp (hlam_cd θ hθ))
        have hbI := bOmega_mem_Icc hζ_nn hζ_int hζ_mass hK_pos (hΩ_mb (cOf P) θ).1 (β P θ)
        rw [hrew, iteratedFDeriv_const_smul_apply (hcd_sq.contDiffAt.of_le (by simp)),
          norm_smul, Complex.norm_real, Real.norm_of_nonneg hbI.1]
        refine (mul_le_of_le_one_left (norm_nonneg _) hbI.2).trans ?_
        refine (norm_iteratedFDeriv_mul_le l _ _ u (Complex.ofRealCLM.contDiff.comp (hlam_cd θ hθ)).contDiffAt
          (Complex.ofRealCLM.contDiff.comp (hlam_cd θ hθ)).contDiffAt).trans ?_
        calc ∑ i ∈ Finset.range (l + 1), (l.choose i : ℝ) *
                ‖iteratedFDeriv ℝ i (fun x => (lam θ x : ℂ)) u‖ * ‖iteratedFDeriv ℝ (l - i) (fun x => (lam θ x : ℂ)) u‖
            ≤ ∑ i ∈ Finset.range (l + 1), (l.choose i : ℝ) * (C_lam_max * A ^ i) * (C_lam_max * A ^ (l - i)) := by
              refine Finset.sum_le_sum fun i hi => ?_
              have hil : i ≤ l := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
              have h1 := (norm_iteratedFDeriv_ofReal_comp_le i (lam θ) u (hlam_cd θ hθ).contDiffAt).trans
                ((hlam_deriv i (by omega) θ hθ u hu).trans (mul_le_mul_of_nonneg_right (hClm_ge i (hil.trans hl)) (pow_nonneg hA_pos.le _)))
              have h2 := (norm_iteratedFDeriv_ofReal_comp_le (l - i) (lam θ) u (hlam_cd θ hθ).contDiffAt).trans
                ((hlam_deriv (l - i) (by omega) θ hθ u hu).trans (mul_le_mul_of_nonneg_right (hClm_ge (l - i) (le_trans (Nat.sub_le l i) hl)) (pow_nonneg hA_pos.le _)))
              exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)) h2 (norm_nonneg _)
                (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by linarith) (pow_nonneg hA_pos.le _)))
          _ = (∑ i ∈ Finset.range (l + 1), (l.choose i : ℝ)) * (C_lam_max ^ 2 * A ^ l) := by
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i hi => ?_
              have hil : i ≤ l := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
              have hpow : A ^ i * A ^ (l - i) = A ^ l := by rw [← pow_add, Nat.add_sub_cancel' hil]
              calc (l.choose i : ℝ) * (C_lam_max * A ^ i) * (C_lam_max * A ^ (l - i))
                  = (l.choose i : ℝ) * (C_lam_max ^ 2 * (A ^ i * A ^ (l - i))) := by ring
                _ = (l.choose i : ℝ) * (C_lam_max ^ 2 * A ^ l) := by rw [hpow]
          _ = (2 : ℝ) ^ l * (C_lam_max ^ 2 * A ^ l) := by congr 1; exact_mod_cast Nat.sum_range_choose l
          _ ≤ (2 : ℝ) ^ j₀ * C_lam_max ^ 2 * A ^ l := by
              rw [← mul_assoc]
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hl) (sq_nonneg _)) (pow_nonneg hA_pos.le _)
      calc ‖∑ θ ∈ Θ_near, iteratedFDeriv ℝ l (fun x => (((lam θ x) ^ 2 * b P θ (β P θ) : ℝ) : ℂ)) u‖
          ≤ ∑ θ ∈ Θ_near, ‖iteratedFDeriv ℝ l (fun x => (((lam θ x) ^ 2 * b P θ (β P θ) : ℝ) : ℂ)) u‖ := norm_sum_le _ _
        _ ≤ (Θ_near.card : ℝ) * ((2 : ℝ) ^ j₀ * C_lam_max ^ 2 * A ^ l) := by
            refine (Finset.sum_le_sum hterm_le).trans ?_; rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ K_ov * ((2 : ℝ) ^ j₀ * C_lam_max ^ 2 * A ^ l) :=
            mul_le_mul_of_nonneg_right hcard_near (by positivity)
        _ ≤ C_m * A ^ l := by
            have hle : K_ov * (2 : ℝ) ^ j₀ * C_lam_max ^ 2 ≤ C_m := by dsimp [C_m]; linarith
            calc K_ov * ((2 : ℝ) ^ j₀ * C_lam_max ^ 2 * A ^ l) = (K_ov * (2 : ℝ) ^ j₀ * C_lam_max ^ 2) * A ^ l := by ring
              _ ≤ C_m * A ^ l := mul_le_mul_of_nonneg_right hle (pow_nonneg hA_pos.le _)
  · -- (3) `S_norm_sq (2 * J') A` propagation
    intro P hP
    have hbk := hBack H A P P_star Θ e₁ e₂ lam (w P) hH_pos.le hA (hPdist P hP) hΘ hFr
      hlam_cd hlam_supp hlam_deriv (fun θ hθ => (hM_props P hP θ hθ).1) (hw_cs P hP) (hw_supp3 P hP)
    have hsum_w : ∑ θ ∈ Θ, ∑ k ∈ Finset.range (2 * J' + 1), ∫ ξ : Space 3, ‖iteratedFDeriv ℝ k (w P θ) ξ‖ ^ 2 ≤
        C_d_sob * ∑ θ ∈ Θ, Sob_sq (2 * J') (v P θ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun θ hθ => ?_
      have hk_le : ∀ k ∈ Finset.range (2 * J' + 1),
          ∫ ξ : Space 3, ‖iteratedFDeriv ℝ k (w P θ) ξ‖ ^ 2 ≤ (6 * Real.pi) ^ (4 * J') * Sob_sq (2 * J') (v P θ) := by
        intro k hk
        have hk2J : k ≤ 2 * J' := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
        refine (integral_iteratedFDeriv_sq_le_Sob_sq k (2 * J') hk2J (w P θ) (hM_props P hP θ hθ).1 (hw_cs P hP θ hθ)).trans ?_
        have hpow : (6 * Real.pi) ^ (2 * k) ≤ (6 * Real.pi) ^ (4 * J') :=
          pow_le_pow_right₀ (by linarith [Real.pi_gt_three]) (by omega)
        exact mul_le_mul hpow ((hM_props P hP θ hθ).2.2.2.1 (2 * J'))
          (Sob_sq_nonneg (2 * J') (w P θ)) (by positivity)
      refine (Finset.sum_le_sum hk_le).trans ?_
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; dsimp [C_d_sob]; ring_nf; exact le_rfl
    refine hbk.trans ?_
    calc C_back * (1 + H / A ^ 2) ^ (4 * J') * A ^ (-2 : ℤ) *
            ∑ θ ∈ Θ, ∑ k ∈ Finset.range (2 * J' + 1), ∫ ξ : Space 3, ‖iteratedFDeriv ℝ k (w P θ) ξ‖ ^ 2
        ≤ C_back * (1 + H / A ^ 2) ^ (4 * J') * A ^ (-2 : ℤ) * (C_d_sob * ∑ θ ∈ Θ, Sob_sq (2 * J') (v P θ)) :=
          mul_le_mul_of_nonneg_left hsum_w (by positivity)
      _ = C_back * C_d_sob * (1 + H / A ^ 2) ^ (4 * J') * (A ^ (-2 : ℤ) * ∑ θ ∈ Θ, Sob_sq (2 * J') (v P θ)) := by ring
      _ ≤ C_back * C_d_sob * (1 + H / A ^ 2) ^ (4 * J') * (C_fwd * (1 + H / A ^ 2) ^ (4 * J') * S_norm_sq (2 * J') A (h P)) :=
          mul_le_mul_of_nonneg_left (hFwd_P P hP) (by dsimp [C_d_sob]; positivity)
      _ = (C_back * C_d_sob * C_fwd) * ((1 + H / A ^ 2) ^ (8 * J') * S_norm_sq (2 * J') A (h P)) := by
          rw [show 8 * J' = 4 * J' + 4 * J' by omega, pow_add]; ring
      _ ≤ C_SJ * ((1 + H / A ^ 2) ^ (8 * J') * S_norm_sq (2 * J') A (h P)) := by
          have hle : C_back * C_d_sob * C_fwd ≤ C_SJ := by dsimp [C_SJ]; linarith
          exact mul_le_mul_of_nonneg_right hle (mul_nonneg (pow_nonneg (by linarith) _) (S_norm_sq_nonneg _ A hA_pos.le _))
      _ = C_SJ * (1 + H / A ^ 2) ^ (8 * J') * S_norm_sq (2 * J') A (h P) := by ring
  · -- (5) Killed-direction pointwise bound
    intro P hP ρ u hu hkilled
    let Θ_near := Θ.filter (fun θ => ‖u - θ‖ < 2 / A)
    have hcard_near : (Θ_near.card : ℝ) ≤ K_ov := by
      have hpk := hPack A (2 / A) u Θ_near hA (by rw [div_le_div_iff₀ hA_pos hA_pos]; linarith) hu
        (fun θ hθ => hΘ.1 θ (Finset.mem_filter.1 hθ).1)
        (fun θ₁ h₁ θ₂ h₂ hne => hΘ.2.1 θ₁ (Finset.mem_filter.1 h₁).1 θ₂ (Finset.mem_filter.1 h₂).1 hne)
        (fun θ hθ => by rw [norm_sub_rev]; exact (Finset.mem_filter.1 hθ).2.le)
      have hmul2 : (2 / A * A) ^ 2 = 4 := by field_simp [hA_pos.ne']; norm_num
      rw [hmul2] at hpk; dsimp [K_ov]; linarith
    have hsum_eq : h_new P ρ u = ∑ θ ∈ Θ_near, uChart c₀ C₀ P P_star A θ (e₁ θ) (e₂ θ) (lam θ) (w P θ) ρ u := by
      dsimp [h_new]
      refine (Finset.sum_subset (Finset.filter_subset _ Θ) fun θ hθ hnot => ?_).symm
      have hge : 2 / A ≤ ‖u - θ‖ := by by_contra hlt; push Not at hlt; exact hnot (Finset.mem_filter.2 ⟨hθ, hlt⟩)
      unfold uChart; split_ifs
      · rw [hlam_supp θ hθ u hge]; simp
      · rfl
    rw [hsum_eq]
    have hterm_le : ∀ θ ∈ Θ_near,
        ‖uChart c₀ C₀ P P_star A θ (e₁ θ) (e₂ θ) (lam θ) (w P θ) ρ u‖ ≤
          C_g * (C_kill_M_op * K ^ ((3 : ℤ) - (M : ℤ)) * (Real.sqrt C_L2_v * M_inf P) +
            C_kill_tail_op * K ^ ((3 : ℤ) - 4 * (J' : ℤ)) *
              (Real.sqrt C_fwd * (A * (1 + H / A ^ 2) ^ (2 * J') * Real.sqrt (S_norm_sq (2 * J') A (h P))))) := by
      intro θ hθn
      have hθ : θ ∈ Θ := (Finset.mem_filter.1 hθn).1
      have hlt : ‖u - θ‖ < 2 / A := (Finset.mem_filter.1 hθn).2
      unfold uChart
      split_ifs with hdom
      · have hρ_pos : 0 < ρ := by linarith [hdom.1.1]
        have hcap3 : ‖u - θ‖ ≤ 3 / A := hlt.le.trans (div_le_div_of_nonneg_right (by norm_num) hA_pos.le)
        have hcone := (chartXi_in_cone_of_cap A hA θ (e₁ θ) (e₂ θ) (hFr θ hθ).1 (hFr θ hθ).2.1
          (mem_sphere_zero_iff_norm.1 (hΘ.1 θ hθ)) (hFr θ hθ).2.2.2.1 (hFr θ hθ).2.2.2.2.1 (hFr θ hθ).2.2.1
          ρ hρ_pos u hu hcap3).2
        have hjNH : |jNegHalfAux (chartXi A (e₁ θ) (e₂ θ) ρ u, A⁻¹)| ≤ C_g := by
          have h0 := (hGeom A hA (chartXi A (e₁ θ) (e₂ θ) ρ u) hdom.1 hcone 0 le_rfl).2.1
          rwa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h0
        have hw_k := (hM_props P hP θ hθ).2.2.2.2.2.2 (hkilled θ hθ hlt) (chartXi A (e₁ θ) (e₂ θ) ρ u)
        dsimp only
        rw [norm_mul, norm_mul, norm_mul, ePhase_norm, mul_one, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_of_nonneg (hlam_Icc θ hθ u).1]
        calc |jNegHalfAux (chartXi A (e₁ θ) (e₂ θ) ρ u, A⁻¹)| * lam θ u * ‖w P θ (chartXi A (e₁ θ) (e₂ θ) ρ u)‖
            ≤ (C_g * 1) * (C_kill_M_op * K ^ ((3 : ℤ) - (M : ℤ)) * Real.sqrt (∫ x, ‖v P θ x‖ ^ 2) +
                C_kill_tail_op * K ^ ((3 : ℤ) - 4 * (J' : ℤ)) * Real.sqrt (H_norm_sq J' (v P θ))) :=
              mul_le_mul (mul_le_mul hjNH (hlam_Icc θ hθ u).2 (hlam_Icc θ hθ u).1 (by linarith)) hw_k
                (norm_nonneg _) (by linarith)
          _ ≤ C_g * (C_kill_M_op * K ^ ((3 : ℤ) - (M : ℤ)) * (Real.sqrt C_L2_v * M_inf P) +
                C_kill_tail_op * K ^ ((3 : ℤ) - 4 * (J' : ℤ)) *
                  (Real.sqrt C_fwd * (A * (1 + H / A ^ 2) ^ (2 * J') * Real.sqrt (S_norm_sq (2 * J') A (h P))))) := by
              rw [mul_one]
              refine mul_le_mul_of_nonneg_left (add_le_add
                (mul_le_mul_of_nonneg_left (hL2_single P hP θ hθ) (by positivity))
                (mul_le_mul_of_nonneg_left (hH_single P hP θ hθ) (by positivity))) (by linarith)
      · have hMinf_nn : 0 ≤ M_inf P := (hMinf P hP).1
        rw [norm_zero]; positivity
    have hMinf_nn : 0 ≤ M_inf P := (hMinf P hP).1
    calc ‖∑ θ ∈ Θ_near, uChart c₀ C₀ P P_star A θ (e₁ θ) (e₂ θ) (lam θ) (w P θ) ρ u‖
        ≤ ∑ θ ∈ Θ_near, ‖uChart c₀ C₀ P P_star A θ (e₁ θ) (e₂ θ) (lam θ) (w P θ) ρ u‖ := norm_sum_le _ _
      _ ≤ K_ov * (C_g * (C_kill_M_op * K ^ ((3 : ℤ) - (M : ℤ)) * (Real.sqrt C_L2_v * M_inf P) +
            C_kill_tail_op * K ^ ((3 : ℤ) - 4 * (J' : ℤ)) *
              (Real.sqrt C_fwd * (A * (1 + H / A ^ 2) ^ (2 * J') * Real.sqrt (S_norm_sq (2 * J') A (h P)))))) := by
          refine ((Finset.sum_le_sum hterm_le).trans (by rw [Finset.sum_const, nsmul_eq_mul])).trans ?_
          exact mul_le_mul_of_nonneg_right hcard_near (by positivity)
      _ = (K_ov * C_g * C_kill_M_op * Real.sqrt C_L2_v) * (K ^ ((3 : ℤ) - (M : ℤ)) * M_inf P) +
          (K_ov * C_g * C_kill_tail_op * Real.sqrt C_fwd) *
            (K ^ ((3 : ℤ) - 4 * (J' : ℤ)) * A * (1 + H / A ^ 2) ^ (2 * J') * Real.sqrt (S_norm_sq (2 * J') A (h P))) := by ring
      _ ≤ C_kill_M * (K ^ ((3 : ℤ) - (M : ℤ)) * M_inf P) +
          C_kill_tail * (K ^ ((3 : ℤ) - 4 * (J' : ℤ)) * A * (1 + H / A ^ 2) ^ (2 * J') * Real.sqrt (S_norm_sq (2 * J') A (h P))) :=
          add_le_add (mul_le_mul_of_nonneg_right (by dsimp [C_kill_M]; linarith) (mul_nonneg (zpow_nonneg hK_pos.le _) (hMinf P hP).1))
            (mul_le_mul_of_nonneg_right (by dsimp [C_kill_tail]; linarith) (by positivity))
      _ = _ := by ring
  · -- (6) `L¹` deletion cost per parameter `P`
    intro P hP C_amp hP1 hAsqrt hCamp hh4
    dsimp only
    let delSet := Θ.filter (fun θ => ¬ Disjoint (Metric.closedBall (β P θ) (K ^ 2)) (Ω (cOf P) θ))
    have hfar_b : ∀ θ ∈ Θ, θ ∉ delSet → 1 - b P θ (β P θ) ≤ C_M * K ^ (-(M : ℤ)) := by
      intro θ hθ hnot
      have hdisj : Disjoint (Metric.closedBall (β P θ) (K ^ 2)) (Ω (cOf P) θ) := by
        by_contra hnd; exact hnot (Finset.mem_filter.2 ⟨hθ, hnd⟩)
      have h1 := one_sub_bOmega_le_tail_of_disjoint hζ_nn hζ_int hζ_tail_M hK_pos
        (by nlinarith : K ≤ K ^ 2) (hΩ_mb (cOf P) θ).1 hdisj
      have hK2K : K ^ 2 / K = K := by field_simp [hK_pos.ne']
      rwa [hK2K] at h1
    let err_P : ℝ := C_err * (1 + H / A ^ 2) ^ j₀ * K⁻¹ *
      (M_inf P) ^ (1 - lam_exp) *
      (A * (1 + H / A ^ 2) ^ (2 * J') * Real.sqrt (S_norm_sq (2 * J') A (h P))) ^ lam_exp
    have he4 : Assembly3DProp63L1.HasAmpBoundJ 4 A err_P (e_new P) :=
      ⟨fun a b' hab ρ u hu => (he_amp_all P hP).1 a b' (by omega) ρ u hu, (he_amp_all P hP).2⟩
    have hhnew_cd : ContDiff ℝ (∞ : WithTop ℕ∞) (fun p : ℝ × Space 3 => h_new P p.1 p.2) :=
      ContDiff.sum fun θ hθ =>
        (uChart_contDiff_and_support c₀ C₀ hc₀ hc₀C₀ P P_star A hA θ (e₁ θ) (e₂ θ)
          (hFr θ hθ).1 (hFr θ hθ).2.1 (mem_sphere_zero_iff_norm.1 (hΘ.1 θ hθ))
          (hFr θ hθ).2.2.1 (hFr θ hθ).2.2.2.1 (hFr θ hθ).2.2.2.2.1
          (lam θ) (hlam_cd θ hθ) (hlam_supp θ hθ) (w P θ) (hM_props P hP θ hθ).1 (hw_supp3 P hP θ hθ)).1
    have hhnew_supp3 : ∀ ρ ∉ Icc (c₀ / 3) (2 * C₀ + 1), ∀ u, h_new P ρ u = 0 := fun ρ hρ u =>
      Finset.sum_eq_zero fun θ hθ => by
        unfold uChart; split_ifs
        · dsimp only; rw [hw_supp3 P hP θ hθ _ hρ]; simp
        · rfl
    have he_supp3 : ∀ ρ ∉ Icc (c₀ / 3) (2 * C₀ + 1), ∀ u, e_new P ρ u = 0 := fun ρ hρ u =>
      Finset.sum_eq_zero fun θ hθ => by
        unfold uChart; split_ifs
        · dsimp only; rw [hwd_supp3 P hP θ hθ _ hρ]; simp
        · rfl
    have hdecomp_P : ∀ ρ, ∀ u ∈ unitSphere 3,
        h_new P ρ u = (∑ θ ∈ Θ, (((lam θ u) ^ 2 * b P θ (β P θ) : ℝ) : ℂ)) * h P ρ u + e_new P ρ u := by
      intro ρ u hu
      dsimp [h_new, e_new]
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun θ hθ => ?_
      have hcan := uChart_vChart_cancel c₀ C₀ hc₀ hc₀C₀ P P_star A hA θ (e₁ θ) (e₂ θ)
        (hFr θ hθ).1 (hFr θ hθ).2.1 (mem_sphere_zero_iff_norm.1 (hΘ.1 θ hθ))
        (hFr θ hθ).2.2.1 (hFr θ hθ).2.2.2.1 (hFr θ hθ).2.2.2.2.1 (hFr θ hθ).2.2.2.2.2
        (lam θ) (hlam_supp θ hθ) (h P) (hh_supp P hP) ((b P θ (β P θ) : ℝ) : ℂ) ρ u hu
      have hlin : uChart c₀ C₀ P P_star A θ (e₁ θ) (e₂ θ) (lam θ) (w P θ) ρ u =
          uChart c₀ C₀ P P_star A θ (e₁ θ) (e₂ θ) (lam θ) (fun ξ => ((b P θ (β P θ) : ℝ) : ℂ) * v P θ ξ) ρ u +
          uChart c₀ C₀ P P_star A θ (e₁ θ) (e₂ θ) (lam θ) (fun ξ => w P θ ξ - ((b P θ (β P θ) : ℝ) : ℂ) * v P θ ξ) ρ u := by
        unfold uChart; split_ifs <;> ring
      rw [hlin, hcan]; congr 1; push_cast; ring
    have herr_nn : 0 ≤ err_P := by
      dsimp [err_P]
      exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hCerr_pos.le (pow_nonneg (by linarith) _)) (inv_nonneg.2 hK_pos.le))
        (Real.rpow_nonneg (hMinf P hP).1 _)) (Real.rpow_nonneg (by positivity) _)
    refine (hL1_cost P A C_amp err_P (C_M * K ^ (-(M : ℤ))) Θ delSet lam (fun θ => b P θ (β P θ))
      (h P) (h_new P) (e_new P) hP1 hA hAsqrt hCamp herr_nn (by positivity) hΘ (Finset.filter_subset _ Θ)
      hlam_cd hlam_Icc hlam_sq hlam_supp (fun j hj => hlam_deriv j (by omega))
      (fun θ hθ => bOmega_mem_Icc hζ_nn hζ_int hζ_mass hK_pos (hΩ_mb (cOf P) θ).1 _)
      hfar_b (hh_supp P hP) hhnew_supp3 he_supp3 hhnew_cd hdecomp_P hh4 he4).trans ?_
    refine ENNReal.ofReal_le_ofReal ?_
    have hCM_le : C_M ≤ max 1 C_M := le_max_right _ _
    have h1_le : 1 ≤ max 1 C_M := le_max_left _ _
    have hCL1_le : C_L1_base * max 1 C_M ≤ C_L1 := by dsimp [C_L1]; linarith
    have hinner : err_P + ((delSet.card : ℝ) / A ^ 2 + C_M * K ^ (-(M : ℤ))) * C_amp ≤
        max 1 C_M * (err_P + ((delSet.card : ℝ) / A ^ 2 + K ^ (-(M : ℤ))) * C_amp) := by
      have h1 : err_P ≤ max 1 C_M * err_P := le_mul_of_one_le_left herr_nn h1_le
      have h2 : (delSet.card : ℝ) / A ^ 2 ≤ max 1 C_M * ((delSet.card : ℝ) / A ^ 2) :=
        le_mul_of_one_le_left (by positivity) h1_le
      have h3 : C_M * K ^ (-(M : ℤ)) ≤ max 1 C_M * K ^ (-(M : ℤ)) :=
        mul_le_mul_of_nonneg_right hCM_le (zpow_nonneg hK_pos.le _)
      have h23 : ((delSet.card : ℝ) / A ^ 2 + C_M * K ^ (-(M : ℤ))) * C_amp ≤
          max 1 C_M * (((delSet.card : ℝ) / A ^ 2 + K ^ (-(M : ℤ))) * C_amp) := by
        calc ((delSet.card : ℝ) / A ^ 2 + C_M * K ^ (-(M : ℤ))) * C_amp
            ≤ (max 1 C_M * ((delSet.card : ℝ) / A ^ 2) + max 1 C_M * K ^ (-(M : ℤ))) * C_amp :=
              mul_le_mul_of_nonneg_right (add_le_add h2 h3) hCamp
          _ = max 1 C_M * (((delSet.card : ℝ) / A ^ 2 + K ^ (-(M : ℤ))) * C_amp) := by ring
      linarith
    calc C_L1_base * P.2 ^ 2 * (err_P + ((delSet.card : ℝ) / A ^ 2 + C_M * K ^ (-(M : ℤ))) * C_amp)
        ≤ C_L1_base * P.2 ^ 2 * (max 1 C_M * (err_P + ((delSet.card : ℝ) / A ^ 2 + K ^ (-(M : ℤ))) * C_amp)) :=
          mul_le_mul_of_nonneg_left hinner (by positivity)
      _ = (C_L1_base * max 1 C_M) * (P.2 ^ 2 * (err_P + ((delSet.card : ℝ) / A ^ 2 + K ^ (-(M : ℤ))) * C_amp)) := by ring
      _ ≤ C_L1 * (P.2 ^ 2 * (err_P + ((delSet.card : ℝ) / A ^ 2 + K ^ (-(M : ℤ))) * C_amp)) :=
          mul_le_mul_of_nonneg_right hCL1_le (by positivity)
      _ = _ := by ring
  · -- (7) `L²` orthogonality across children
    intro hΩ_win
    have hL2 := parent_step_L2_orthog hArch c₀ C₀ hc₀ hc₀C₀ J' M hζ_nn hζ_cd hζ_int hζ_mass
      hCM_pos hζ_tail_M H A K hH hA hK1 P_star S_par cOf I_child hcOf_mem Θ e₁ e₂ lam
      hΘ hFr hlam_cd hlam_Icc hlam_sq hlam_supp Ω (fun c θ => (hΩ_mb c θ).1) hΩ_win
      h hh_cd hh_supp w (fun P hP θ hθ => (hM_props P hP θ hθ).1) hw_cs hw_supp3
      (fun P hP θ hθ => (hM_props P hP θ hθ).2.2.1)
      (fun P hP θ hθ => (hM_props P hP θ hθ).2.2.2.2.2.1)
    refine hL2.trans (add_le_add le_rfl ?_)
    -- Bound `A⁻² ∑_θ ∫ ‖v P θ‖² ≤ (4 * C_pack * C_L2_v + 1) * (M_inf P)²` using `Θ.card ≤ 4 * C_pack * A²`!
    have hΘ_card : (Θ.card : ℝ) ≤ 4 * C_pack * A ^ 2 := by
      let θ₀ : Space 3 := toL3 ![1, 0, 0]
      have hθ₀ : θ₀ ∈ unitSphere 3 := by
        rw [unitSphere, Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_three]
        simp [θ₀, toL3]
      have hpk := hPack A 2 θ₀ Θ hA (by rw [div_le_iff₀ hA_pos]; linarith) hθ₀ hΘ.1 hΘ.2.1
        (fun θ hθ => by
          have h1 : ‖θ‖ = 1 := mem_sphere_zero_iff_norm.1 (hΘ.1 θ hθ)
          have h2 : ‖θ₀‖ = 1 := mem_sphere_zero_iff_norm.1 hθ₀
          calc ‖θ - θ₀‖ ≤ ‖θ‖ + ‖θ₀‖ := norm_sub_le _ _
            _ = 2 := by rw [h1, h2]; norm_num)
      linarith [show C_pack * (2 * A) ^ 2 = 4 * C_pack * A ^ 2 by ring]
    have hsum_L2_v : ∀ P ∈ S_par,
        A ^ (-2 : ℤ) * ∑ θ ∈ Θ, ∫ ξ : Space 3, ‖v P θ ξ‖ ^ 2 ≤ (4 * C_pack * C_L2_v + 1) * (M_inf P) ^ 2 := by
      intro P hP
      have h1 : ∑ θ ∈ Θ, ∫ ξ : Space 3, ‖v P θ ξ‖ ^ 2 ≤ (Θ.card : ℝ) * (C_L2_v * M_inf P ^ 2) := by
        refine (Finset.sum_le_sum fun θ hθ => hVL2 P P_star A (M_inf P) θ (e₁ θ) (e₂ θ) (lam θ) (h P)
          hA (hMinf P hP).1 (hFr θ hθ).1 (hFr θ hθ).2.1 (mem_sphere_zero_iff_norm.1 (hΘ.1 θ hθ))
          (hFr θ hθ).2.2.1 (hFr θ hθ).2.2.2.1 (hFr θ hθ).2.2.2.2.1
          (hlam_cd θ hθ) (hlam_Icc θ hθ) (hlam_supp θ hθ) (hh_cd P hP) (hh_supp P hP) (hMinf P hP).2).trans ?_
        rw [Finset.sum_const, nsmul_eq_mul]
      have hA_cancel : A ^ (-2 : ℤ) * A ^ 2 = 1 := by
        rw [← zpow_natCast A 2, ← zpow_add₀ hA_pos.ne', show (-2 : ℤ) + ((2 : ℕ) : ℤ) = 0 by norm_num, zpow_zero]
      calc A ^ (-2 : ℤ) * ∑ θ ∈ Θ, ∫ ξ : Space 3, ‖v P θ ξ‖ ^ 2
          ≤ A ^ (-2 : ℤ) * ((Θ.card : ℝ) * (C_L2_v * M_inf P ^ 2)) :=
            mul_le_mul_of_nonneg_left h1 (zpow_nonneg hA_pos.le _)
        _ ≤ A ^ (-2 : ℤ) * ((4 * C_pack * A ^ 2) * (C_L2_v * M_inf P ^ 2)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hΘ_card (by positivity)) (zpow_nonneg hA_pos.le _)
        _ = (A ^ (-2 : ℤ) * A ^ 2) * (4 * C_pack * C_L2_v * M_inf P ^ 2) := by ring
        _ = 4 * C_pack * C_L2_v * M_inf P ^ 2 := by rw [hA_cancel, one_mul]
        _ ≤ (4 * C_pack * C_L2_v + 1) * M_inf P ^ 2 := by nlinarith [sq_nonneg (M_inf P)]
    have hsum_H_v : ∀ P ∈ S_par,
        A ^ (-2 : ℤ) * ∑ θ ∈ Θ, H_norm_sq J' (v P θ) ≤ C_fwd * (1 + H / A ^ 2) ^ (4 * J') * S_norm_sq (2 * J') A (h P) := by
      intro P hP
      simp_rw [H_norm_sq_eq_Sob_sq]
      exact hFwd_P P hP
    rw [mul_assoc C_L2_real, mul_assoc C_L2_real, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun P hP => ?_
    have hC1 : 2 * C_M ^ 2 * (4 * C_pack * C_L2_v + 1) ≤ C_L2_real := by
      dsimp [C_L2_real]; linarith [le_max_left (2 * C_M ^ 2 * (4 * C_pack * C_L2_v + 1)) (2 * C_fwd)]
    have hC2 : 2 * C_fwd ≤ C_L2_real := by
      dsimp [C_L2_real]; linarith [le_max_right (2 * C_M ^ 2 * (4 * C_pack * C_L2_v + 1)) (2 * C_fwd)]
    have hP_bd : 2 * C_M ^ 2 * K ^ (-(2 * M : ℤ)) * (A ^ (-2 : ℤ) * ∑ θ ∈ Θ, ∫ ξ : Space 3, ‖v P θ ξ‖ ^ 2) +
        2 * K ^ (-(8 * J' : ℤ)) * (A ^ (-2 : ℤ) * ∑ θ ∈ Θ, H_norm_sq J' (v P θ)) ≤
        C_L2_real * (K ^ (-(2 * M : ℤ)) * M_inf P ^ 2 +
          K ^ (-(8 * J' : ℤ)) * (1 + H / A ^ 2) ^ (4 * J') * S_norm_sq (2 * J') A (h P)) := by
      have ht1 : 2 * C_M ^ 2 * K ^ (-(2 * M : ℤ)) * (A ^ (-2 : ℤ) * ∑ θ ∈ Θ, ∫ ξ : Space 3, ‖v P θ ξ‖ ^ 2) ≤
          C_L2_real * (K ^ (-(2 * M : ℤ)) * M_inf P ^ 2) := by
        calc _ ≤ 2 * C_M ^ 2 * K ^ (-(2 * M : ℤ)) * ((4 * C_pack * C_L2_v + 1) * M_inf P ^ 2) :=
              mul_le_mul_of_nonneg_left (hsum_L2_v P hP) (by positivity)
          _ = (2 * C_M ^ 2 * (4 * C_pack * C_L2_v + 1)) * (K ^ (-(2 * M : ℤ)) * M_inf P ^ 2) := by ring
          _ ≤ C_L2_real * (K ^ (-(2 * M : ℤ)) * M_inf P ^ 2) := mul_le_mul_of_nonneg_right hC1 (by positivity)
      have ht2 : 2 * K ^ (-(8 * J' : ℤ)) * (A ^ (-2 : ℤ) * ∑ θ ∈ Θ, H_norm_sq J' (v P θ)) ≤
          C_L2_real * (K ^ (-(8 * J' : ℤ)) * (1 + H / A ^ 2) ^ (4 * J') * S_norm_sq (2 * J') A (h P)) := by
        calc _ ≤ 2 * K ^ (-(8 * J' : ℤ)) * (C_fwd * (1 + H / A ^ 2) ^ (4 * J') * S_norm_sq (2 * J') A (h P)) :=
              mul_le_mul_of_nonneg_left (hsum_H_v P hP) (by positivity)
          _ = (2 * C_fwd) * (K ^ (-(8 * J' : ℤ)) * (1 + H / A ^ 2) ^ (4 * J') * S_norm_sq (2 * J') A (h P)) := by ring
          _ ≤ C_L2_real * (K ^ (-(8 * J' : ℤ)) * (1 + H / A ^ 2) ^ (4 * J') * S_norm_sq (2 * J') A (h P)) :=
              mul_le_mul_of_nonneg_right hC2 (mul_nonneg (mul_nonneg (zpow_nonneg hK_pos.le _) (pow_nonneg (by linarith) _))
                (S_norm_sq_nonneg _ A hA_pos.le _))
      linarith
    calc (1 + H ^ 2) * (S_par.card : ℝ) * (P.2 ^ 2 * _)
        ≤ (1 + H ^ 2) * (S_par.card : ℝ) * (P.2 ^ 2 * (C_L2_real * _)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hP_bd (sq_nonneg _)) (by positivity)
      _ = C_L2_real * ((1 + H ^ 2) * (S_par.card : ℝ) * (P.2 ^ 2 * _)) := by ring

end

end ZeroLossLocalSmoothing.Proofs.Assembly3DProp63Step
