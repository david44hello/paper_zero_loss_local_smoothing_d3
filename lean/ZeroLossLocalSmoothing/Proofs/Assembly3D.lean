-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ZeroLossLocalSmoothing.Proofs.Assembly3DLatitude
import all ZeroLossLocalSmoothing.Proofs.Assembly3DLatitude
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

@[expose] public section

open Finset MeasureTheory Set Classical
open scoped ENNReal ContDiff RealInnerProductSpace FourierTransform

namespace ZeroLossLocalSmoothing.Proofs

noncomputable section

/-! #### A5c. Latitude-Averaged Amplitude `H_P`: Box Bounds, Evenness, and Pole Values -/

private lemma latitudeAvg_hasBoxDerivBounds (c₀ C₀ D Z : ℝ) (C_ext : ℕ → ℝ)
    (hC_ext : ∀ j, 0 < C_ext j) (hc₀ : 0 < c₀) (hD : 1 ≤ D) (hZ : 1 ≤ Z)
    (B_ext : Space 3 → ℂ) (hB_cd : ContDiff ℝ (∞ : WithTop ℕ∞) B_ext)
    (hB_bd : ∀ j ≤ 10, ∀ x : Space 3, ‖iteratedFDeriv ℝ j B_ext x‖ ≤ C_ext j * D ^ j)
    (e₁ e₂ ν d_vec : Space 3)
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (hν : ‖ν‖ = 1) (h12 : inner ℝ e₁ e₂ = 0)
    (hd_vec : ‖d_vec‖ ≤ 2 * Z) :
    let C_B : ℝ := (Finset.range 11).sup' ⟨0, Finset.mem_range.2 (by norm_num)⟩ C_ext
    let M_H : ℝ := 2 * Real.pi * ((2 : ℝ) ^ 10 * ((44 * (1 + 8 * Real.pi)) ^ 10 * (max C₀ 1) ^ 10) * C_B)
    let H : ℝ → ℝ → ℝ → ℂ := fun ρ u v =>
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ePhase (ρ * inner ℝ d_vec (u • ν + v • (Real.cos θ • e₁ + Real.sin θ • e₂))) *
          B_ext (u • ν + v • (Real.cos θ • e₁ + Real.sin θ • e₂))
    HasBoxDerivBounds 10 M_H (D + Z) c₀ C₀ H ∧
    (∀ ρ u v, H ρ u (-v) = H ρ u v) ∧
    (∀ ρ, H ρ 1 0 = ((2 * Real.pi : ℝ) : ℂ) * ePhase (ρ * inner ℝ d_vec ν) * B_ext ν) ∧
    (∀ ρ, H ρ (-1) 0 = ((2 * Real.pi : ℝ) : ℂ) * ePhase (-(ρ * inner ℝ d_vec ν)) * B_ext (-ν)) := by
  intro C_B M_H H
  let w : ℝ → Space 3 := fun θ => Real.cos θ • e₁ + Real.sin θ • e₂
  have hw_norm : ∀ θ : ℝ, ‖w θ‖ = 1 := by
    intro θ
    have h21 : inner ℝ e₂ e₁ = 0 := by rw [real_inner_comm]; exact h12
    have hsq : ‖w θ‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq]
      dsimp [w]
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        h12, h21, mul_zero, add_zero, zero_add]
      rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, he₁, he₂]
      have htr := Real.cos_sq_add_sin_sq θ
      nlinarith
    nlinarith [norm_nonneg (w θ)]
  let Φ : ℝ → ℝ → ℝ → ℝ → ℂ := fun θ ρ u v =>
    ePhase (ρ * inner ℝ d_vec (u • ν + v • w θ)) * B_ext (u • ν + v • w θ)
  have hΦ_joint : ContDiff ℝ (∞ : WithTop ℕ∞) (fun p : ℝ × (ℝ × ℝ × ℝ) => Φ p.1 p.2.1 p.2.2.1 p.2.2.2) := by
    have hw_cd : ContDiff ℝ (∞ : WithTop ℕ∞) (fun p : ℝ × (ℝ × ℝ × ℝ) => w p.1) :=
      ((Real.contDiff_cos.comp contDiff_fst).smul contDiff_const).add
        ((Real.contDiff_sin.comp contDiff_fst).smul contDiff_const)
    have hvec_cd : ContDiff ℝ (∞ : WithTop ℕ∞)
        (fun p : ℝ × (ℝ × ℝ × ℝ) => p.2.2.1 • ν + p.2.2.2 • w p.1) :=
      ((contDiff_fst.comp (contDiff_snd.comp contDiff_snd)).smul contDiff_const).add
        ((contDiff_snd.comp (contDiff_snd.comp contDiff_snd)).smul hw_cd)
    have hph_cd : ContDiff ℝ (∞ : WithTop ℕ∞)
        (fun p : ℝ × (ℝ × ℝ × ℝ) => ePhase (p.2.1 * inner ℝ d_vec (p.2.2.1 • ν + p.2.2.2 • w p.1))) := by
      unfold ePhase
      refine Complex.contDiff_exp.comp (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp ?_))
      exact (contDiff_fst.comp contDiff_snd).mul (contDiff_const.inner ℝ hvec_cd)
    exact hph_cd.mul (hB_cd.comp hvec_cd)
  have hH_cd : ContDiff ℝ (∞ : WithTop ℕ∞) (uncurry3 H) :=
    contDiff_intervalIntegral_3 (by positivity) (fun θ q => Φ θ q.1 q.2.1 q.2.2) hΦ_joint
  -- Commutation of `p0, p1, p2` with `∫ θ in 0..2π`
  have hcomm_p0 : ∀ (Ψ : ℝ → ℝ → ℝ → ℝ → ℂ),
      ContDiff ℝ (∞ : WithTop ℕ∞) (fun p : ℝ × (ℝ × ℝ × ℝ) => Ψ p.1 p.2.1 p.2.2.1 p.2.2.2) →
      p0 (fun ρ u v => ∫ θ in (0 : ℝ)..(2 * Real.pi), Ψ θ ρ u v) =
        fun ρ u v => ∫ θ in (0 : ℝ)..(2 * Real.pi), p0 (Ψ θ) ρ u v := by
    intro Ψ hΨ
    ext ρ u v
    have hI := contDiff_intervalIntegral_3 (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
      (fun θ q => Ψ θ q.1 q.2.1 q.2.2) hΨ
    rw [p0_eq_fderiv hI]
    change fderiv ℝ (fun q => ∫ θ in (0 : ℝ)..(2 * Real.pi), Ψ θ q.1 q.2.1 q.2.2) (ρ, u, v) (1, 0, 0) = _
    rw [fderiv_intervalIntegral_3_apply (by positivity) (fun θ q => Ψ θ q.1 q.2.1 q.2.2) hΨ (ρ, u, v) (1, 0, 0)]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    exact (p0_eq_fderiv (hΨ.comp (contDiff_const.prodMk contDiff_id)) ρ u v).symm
  have hcomm_p1 : ∀ (Ψ : ℝ → ℝ → ℝ → ℝ → ℂ),
      ContDiff ℝ (∞ : WithTop ℕ∞) (fun p : ℝ × (ℝ × ℝ × ℝ) => Ψ p.1 p.2.1 p.2.2.1 p.2.2.2) →
      p1 (fun ρ u v => ∫ θ in (0 : ℝ)..(2 * Real.pi), Ψ θ ρ u v) =
        fun ρ u v => ∫ θ in (0 : ℝ)..(2 * Real.pi), p1 (Ψ θ) ρ u v := by
    intro Ψ hΨ
    ext ρ u v
    have hI := contDiff_intervalIntegral_3 (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
      (fun θ q => Ψ θ q.1 q.2.1 q.2.2) hΨ
    rw [p1_eq_fderiv hI]
    change fderiv ℝ (fun q => ∫ θ in (0 : ℝ)..(2 * Real.pi), Ψ θ q.1 q.2.1 q.2.2) (ρ, u, v) (0, 1, 0) = _
    rw [fderiv_intervalIntegral_3_apply (by positivity) (fun θ q => Ψ θ q.1 q.2.1 q.2.2) hΨ (ρ, u, v) (0, 1, 0)]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    exact (p1_eq_fderiv (hΨ.comp (contDiff_const.prodMk contDiff_id)) ρ u v).symm
  have hcomm_p2 : ∀ (Ψ : ℝ → ℝ → ℝ → ℝ → ℂ),
      ContDiff ℝ (∞ : WithTop ℕ∞) (fun p : ℝ × (ℝ × ℝ × ℝ) => Ψ p.1 p.2.1 p.2.2.1 p.2.2.2) →
      p2 (fun ρ u v => ∫ θ in (0 : ℝ)..(2 * Real.pi), Ψ θ ρ u v) =
        fun ρ u v => ∫ θ in (0 : ℝ)..(2 * Real.pi), p2 (Ψ θ) ρ u v := by
    intro Ψ hΨ
    ext ρ u v
    have hI := contDiff_intervalIntegral_3 (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
      (fun θ q => Ψ θ q.1 q.2.1 q.2.2) hΨ
    rw [p2_eq_fderiv hI]
    change fderiv ℝ (fun q => ∫ θ in (0 : ℝ)..(2 * Real.pi), Ψ θ q.1 q.2.1 q.2.2) (ρ, u, v) (0, 0, 1) = _
    rw [fderiv_intervalIntegral_3_apply (by positivity) (fun θ q => Ψ θ q.1 q.2.1 q.2.2) hΨ (ρ, u, v) (0, 0, 1)]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    exact (p2_eq_fderiv (hΨ.comp (contDiff_const.prodMk contDiff_id)) ρ u v).symm
  let inclR : (ℝ × ℝ × ℝ) →L[ℝ] (ℝ × (ℝ × ℝ × ℝ)) := ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ × ℝ)
  have hjoint_dir : ∀ (v_dir : ℝ × ℝ × ℝ) (Ψ : ℝ → ℝ → ℝ → ℝ → ℂ),
      ContDiff ℝ (∞ : WithTop ℕ∞) (fun p : ℝ × (ℝ × ℝ × ℝ) => Ψ p.1 p.2.1 p.2.2.1 p.2.2.2) →
      ContDiff ℝ (∞ : WithTop ℕ∞) (fun p : ℝ × (ℝ × ℝ × ℝ) => fderiv ℝ (uncurry3 (Ψ p.1)) p.2 v_dir) := by
    intro v_dir Ψ hΨ
    have heq : (fun p : ℝ × (ℝ × ℝ × ℝ) => fderiv ℝ (uncurry3 (Ψ p.1)) p.2 v_dir) =
        fun p => fderiv ℝ (fun z : ℝ × (ℝ × ℝ × ℝ) => Ψ z.1 z.2.1 z.2.2.1 z.2.2.2) p (inclR v_dir) := by
      ext ⟨θ, q⟩
      have hcomp : HasFDerivAt (fun x : ℝ × ℝ × ℝ => (θ, x)) inclR q :=
        (hasFDerivAt_const θ q).prodMk (hasFDerivAt_id q)
      exact congr_arg (fun L => L v_dir)
        ((hΨ.differentiable (by simp) (θ, q)).hasFDerivAt.comp q hcomp).fderiv
    rw [heq]
    exact (hΨ.fderiv_right (m := (∞ : WithTop ℕ∞)) (by simp)).clm_apply contDiff_const
  have hjoint_p0 : ∀ (Ψ : ℝ → ℝ → ℝ → ℝ → ℂ),
      ContDiff ℝ (∞ : WithTop ℕ∞) (fun p : ℝ × (ℝ × ℝ × ℝ) => Ψ p.1 p.2.1 p.2.2.1 p.2.2.2) →
      ContDiff ℝ (∞ : WithTop ℕ∞) (fun p : ℝ × (ℝ × ℝ × ℝ) => p0 (Ψ p.1) p.2.1 p.2.2.1 p.2.2.2) := by
    intro Ψ hΨ
    have heq : (fun p : ℝ × (ℝ × ℝ × ℝ) => p0 (Ψ p.1) p.2.1 p.2.2.1 p.2.2.2) =
        fun p => fderiv ℝ (uncurry3 (Ψ p.1)) p.2 (1, 0, 0) :=
      funext fun p => p0_eq_fderiv (hΨ.comp (contDiff_const.prodMk contDiff_id)) p.2.1 p.2.2.1 p.2.2.2
    rw [heq]; exact hjoint_dir (1, 0, 0) Ψ hΨ
  have hjoint_p1 : ∀ (Ψ : ℝ → ℝ → ℝ → ℝ → ℂ),
      ContDiff ℝ (∞ : WithTop ℕ∞) (fun p : ℝ × (ℝ × ℝ × ℝ) => Ψ p.1 p.2.1 p.2.2.1 p.2.2.2) →
      ContDiff ℝ (∞ : WithTop ℕ∞) (fun p : ℝ × (ℝ × ℝ × ℝ) => p1 (Ψ p.1) p.2.1 p.2.2.1 p.2.2.2) := by
    intro Ψ hΨ
    have heq : (fun p : ℝ × (ℝ × ℝ × ℝ) => p1 (Ψ p.1) p.2.1 p.2.2.1 p.2.2.2) =
        fun p => fderiv ℝ (uncurry3 (Ψ p.1)) p.2 (0, 1, 0) :=
      funext fun p => p1_eq_fderiv (hΨ.comp (contDiff_const.prodMk contDiff_id)) p.2.1 p.2.2.1 p.2.2.2
    rw [heq]; exact hjoint_dir (0, 1, 0) Ψ hΨ
  have hjoint_p2 : ∀ (Ψ : ℝ → ℝ → ℝ → ℝ → ℂ),
      ContDiff ℝ (∞ : WithTop ℕ∞) (fun p : ℝ × (ℝ × ℝ × ℝ) => Ψ p.1 p.2.1 p.2.2.1 p.2.2.2) →
      ContDiff ℝ (∞ : WithTop ℕ∞) (fun p : ℝ × (ℝ × ℝ × ℝ) => p2 (Ψ p.1) p.2.1 p.2.2.1 p.2.2.2) := by
    intro Ψ hΨ
    have heq : (fun p : ℝ × (ℝ × ℝ × ℝ) => p2 (Ψ p.1) p.2.1 p.2.2.1 p.2.2.2) =
        fun p => fderiv ℝ (uncurry3 (Ψ p.1)) p.2 (0, 0, 1) :=
      funext fun p => p2_eq_fderiv (hΨ.comp (contDiff_const.prodMk contDiff_id)) p.2.1 p.2.2.1 p.2.2.2
    rw [heq]; exact hjoint_dir (0, 0, 1) Ψ hΨ
  have hiter_int : ∀ a b c : ℕ,
      (ContDiff ℝ (∞ : WithTop ℕ∞)
        (fun p : ℝ × (ℝ × ℝ × ℝ) => (p0^[a] (p1^[b] (p2^[c] (Φ p.1)))) p.2.1 p.2.2.1 p.2.2.2)) ∧
      p0^[a] (p1^[b] (p2^[c] H)) = fun ρ u v =>
        ∫ θ in (0 : ℝ)..(2 * Real.pi), (p0^[a] (p1^[b] (p2^[c] (Φ θ)))) ρ u v := by
    intro a b c
    have hc : ∀ n : ℕ,
        ContDiff ℝ (∞ : WithTop ℕ∞) (fun p : ℝ × (ℝ × ℝ × ℝ) => (p2^[n] (Φ p.1)) p.2.1 p.2.2.1 p.2.2.2) ∧
        p2^[n] H = fun ρ u v => ∫ θ in (0 : ℝ)..(2 * Real.pi), (p2^[n] (Φ θ)) ρ u v := by
      intro n
      induction n with
      | zero => exact ⟨hΦ_joint, rfl⟩
      | succ m ih =>
        refine ⟨?_, ?_⟩
        · have h1 := hjoint_p2 (fun θ => p2^[m] (Φ θ)) ih.1
          convert h1 using 1
          ext ⟨θ, q⟩; rw [Function.iterate_succ_apply']
        · rw [Function.iterate_succ_apply', ih.2, hcomm_p2 (fun θ => p2^[m] (Φ θ)) ih.1]
          ext ρ u v; refine intervalIntegral.integral_congr fun θ _ => ?_
          rw [Function.iterate_succ_apply']
    have hb : ∀ n (Ψ : ℝ → ℝ → ℝ → ℝ → ℂ),
        ContDiff ℝ (∞ : WithTop ℕ∞) (fun p : ℝ × (ℝ × ℝ × ℝ) => Ψ p.1 p.2.1 p.2.2.1 p.2.2.2) →
        ContDiff ℝ (∞ : WithTop ℕ∞) (fun p : ℝ × (ℝ × ℝ × ℝ) => (p1^[n] (Ψ p.1)) p.2.1 p.2.2.1 p.2.2.2) ∧
        p1^[n] (fun ρ u v => ∫ θ in (0 : ℝ)..(2 * Real.pi), Ψ θ ρ u v) =
          fun ρ u v => ∫ θ in (0 : ℝ)..(2 * Real.pi), (p1^[n] (Ψ θ)) ρ u v := by
      intro n Ψ hΨ
      induction n with
      | zero => exact ⟨hΨ, rfl⟩
      | succ m ih =>
        refine ⟨?_, ?_⟩
        · have h1 := hjoint_p1 (fun θ => p1^[m] (Ψ θ)) ih.1
          convert h1 using 1
          ext ⟨θ, q⟩; rw [Function.iterate_succ_apply']
        · rw [Function.iterate_succ_apply', ih.2, hcomm_p1 (fun θ => p1^[m] (Ψ θ)) ih.1]
          ext ρ u v; refine intervalIntegral.integral_congr fun θ _ => ?_
          rw [Function.iterate_succ_apply']
    have ha : ∀ n (Ψ : ℝ → ℝ → ℝ → ℝ → ℂ),
        ContDiff ℝ (∞ : WithTop ℕ∞) (fun p : ℝ × (ℝ × ℝ × ℝ) => Ψ p.1 p.2.1 p.2.2.1 p.2.2.2) →
        ContDiff ℝ (∞ : WithTop ℕ∞) (fun p : ℝ × (ℝ × ℝ × ℝ) => (p0^[n] (Ψ p.1)) p.2.1 p.2.2.1 p.2.2.2) ∧
        p0^[n] (fun ρ u v => ∫ θ in (0 : ℝ)..(2 * Real.pi), Ψ θ ρ u v) =
          fun ρ u v => ∫ θ in (0 : ℝ)..(2 * Real.pi), (p0^[n] (Ψ θ)) ρ u v := by
      intro n Ψ hΨ
      induction n with
      | zero => exact ⟨hΨ, rfl⟩
      | succ m ih =>
        refine ⟨?_, ?_⟩
        · have h1 := hjoint_p0 (fun θ => p0^[m] (Ψ θ)) ih.1
          convert h1 using 1
          ext ⟨θ, q⟩; rw [Function.iterate_succ_apply']
        · rw [Function.iterate_succ_apply', ih.2, hcomm_p0 (fun θ => p0^[m] (Ψ θ)) ih.1]
          ext ρ u v; refine intervalIntegral.integral_congr fun θ _ => ?_
          rw [Function.iterate_succ_apply']
    have h1 := hc c
    have h2 := hb b (fun θ => p2^[c] (Φ θ)) h1.1
    have h3 := ha a (fun θ => p1^[b] (p2^[c] (Φ θ))) h2.1
    refine ⟨h3.1, ?_⟩
    rw [h1.2, h2.2, h3.2]
  refine ⟨⟨hH_cd, ?_⟩, ?_, ?_, ?_⟩
  · intro a b c habc ρ hρ u hu v hv
    obtain ⟨hcd_abc, heq_abc⟩ := hiter_int a b c
    rw [heq_abc]
    have hpt_bd : ∀ θ : ℝ, ‖(p0^[a] (p1^[b] (p2^[c] (Φ θ)))) ρ u v‖ ≤
        ((2 : ℝ) ^ 10 * ((44 * (1 + 8 * Real.pi)) ^ 10 * (max C₀ 1) ^ 10) * C_B) *
          (D + Z) ^ (a + b + c) := by
      intro θ
      have hα₁ : |inner ℝ d_vec ν| ≤ 2 * Z := by
        calc |inner ℝ d_vec ν| ≤ ‖d_vec‖ * ‖ν‖ := abs_real_inner_le_norm d_vec ν
          _ = ‖d_vec‖ := by rw [hν, mul_one]
          _ ≤ 2 * Z := hd_vec
      have hα₂ : |inner ℝ d_vec (w θ)| ≤ 2 * Z := by
        calc |inner ℝ d_vec (w θ)| ≤ ‖d_vec‖ * ‖w θ‖ := abs_real_inner_le_norm d_vec (w θ)
          _ = ‖d_vec‖ := by rw [hw_norm θ, mul_one]
          _ ≤ 2 * Z := hd_vec
      have hE := ePhase_lin_hasBoxDerivBounds c₀ C₀ D Z (inner ℝ d_vec ν) (inner ℝ d_vec (w θ))
        hc₀ hD hZ hα₁ hα₂
      have hB := sphereExtend_lin_hasBoxDerivBounds c₀ C₀ D Z C_ext hC_ext hD hZ
        B_ext hB_cd hB_bd ν (w θ) hν (hw_norm θ)
      have hCB_nn : 0 ≤ C_B := (lt_of_lt_of_le (hC_ext 0)
        (Finset.le_sup' C_ext (Finset.mem_range.2 (by norm_num)))).le
      have hprod := mul_hasBoxDerivBounds 10 (by positivity) hCB_nn (by linarith) hE hB
      have hΦ_eq : Φ θ = fun r x y =>
          ePhase (r * (inner ℝ d_vec ν * x + inner ℝ d_vec (w θ) * y)) * B_ext (x • ν + y • w θ) := by
        ext r x y
        dsimp [Φ]
        rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
        congr 2; ring
      rw [hΦ_eq]
      exact hprod.2 a b c habc ρ hρ u hu v hv
    have hcont_θ : Continuous (fun θ : ℝ => ‖(p0^[a] (p1^[b] (p2^[c] (Φ θ)))) ρ u v‖) :=
      (hcd_abc.continuous.comp (continuous_id.prodMk (continuous_const (y := (ρ, u, v))))).norm
    calc
      ‖∫ θ in (0 : ℝ)..(2 * Real.pi), (p0^[a] (p1^[b] (p2^[c] (Φ θ)))) ρ u v‖
        ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖(p0^[a] (p1^[b] (p2^[c] (Φ θ)))) ρ u v‖ :=
          intervalIntegral.norm_integral_le_integral_norm (by positivity)
      _ ≤ ∫ _θ in (0 : ℝ)..(2 * Real.pi),
            (((2 : ℝ) ^ 10 * ((44 * (1 + 8 * Real.pi)) ^ 10 * (max C₀ 1) ^ 10) * C_B) *
              (D + Z) ^ (a + b + c)) :=
          intervalIntegral.integral_mono_on (by positivity) (hcont_θ.intervalIntegrable _ _)
            intervalIntegrable_const fun θ _ => hpt_bd θ
      _ = M_H * (D + Z) ^ (a + b + c) := by
          rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
          dsimp [M_H]; ring
  · -- Evenness in `v`: shift `θ ↦ θ + π` using `2π`-periodicity of `cos, sin`
    intro ρ u v
    dsimp [H]
    let g : ℝ → ℂ := fun θ =>
      ePhase (ρ * inner ℝ d_vec (u • ν + v • w θ)) * B_ext (u • ν + v • w θ)
    have hg_cont : Continuous g :=
      hΦ_joint.continuous.comp (continuous_id.prodMk (continuous_const (y := (ρ, u, v))))
    have hg_neg : ∀ θ : ℝ,
        ePhase (ρ * inner ℝ d_vec (u • ν + (-v) • w θ)) * B_ext (u • ν + (-v) • w θ) =
        g (θ + Real.pi) := by
      intro θ
      have hw_pi : w (θ + Real.pi) = -w θ := by
        dsimp [w]
        rw [Real.cos_add_pi, Real.sin_add_pi, neg_smul, neg_smul, neg_add]
      have hv_eq : (-v) • w θ = v • w (θ + Real.pi) := by
        rw [hw_pi, smul_neg, neg_smul]
      simp [g, hv_eq]
    have hg_per : ∀ θ : ℝ, g (θ + 2 * Real.pi) = g θ := by
      intro θ
      have hw_2pi : w (θ + 2 * Real.pi) = w θ := by
        dsimp [w]; rw [Real.cos_add_two_pi, Real.sin_add_two_pi]
      simp [g, hw_2pi]
    change (∫ θ in (0 : ℝ)..(2 * Real.pi),
        ePhase (ρ * inner ℝ d_vec (u • ν + (-v) • w θ)) * B_ext (u • ν + (-v) • w θ)) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ
    rw [intervalIntegral.integral_congr (fun θ _ => hg_neg θ),
      intervalIntegral.integral_comp_add_right g Real.pi, zero_add]
    have hsplit1 := (intervalIntegral.integral_add_adjacent_intervals
      (μ := volume) (hg_cont.intervalIntegrable Real.pi (2 * Real.pi))
      (hg_cont.intervalIntegrable (2 * Real.pi) (2 * Real.pi + Real.pi))).symm
    have hsplit2 := (intervalIntegral.integral_add_adjacent_intervals
      (μ := volume) (hg_cont.intervalIntegrable 0 Real.pi)
      (hg_cont.intervalIntegrable Real.pi (2 * Real.pi))).symm
    have hshift : (∫ θ in (2 * Real.pi)..(2 * Real.pi + Real.pi), g θ) =
        ∫ θ in (0 : ℝ)..Real.pi, g θ := by
      have h1 := intervalIntegral.integral_comp_add_right g (2 * Real.pi) (a := 0) (b := Real.pi)
      rw [zero_add, add_comm Real.pi (2 * Real.pi)] at h1
      rw [← h1]
      exact intervalIntegral.integral_congr fun θ _ => hg_per θ
    rw [hsplit1, hshift, hsplit2, add_comm]
  · -- North pole `u = 1, v = 0`
    intro ρ
    dsimp [H]
    simp only [one_smul, zero_smul, add_zero, intervalIntegral.integral_const, sub_zero,
      Complex.real_smul]
    ring
  · -- South pole `u = -1, v = 0`
    intro ρ
    dsimp [H]
    simp only [neg_smul, one_smul, zero_smul, add_zero, inner_neg_right, mul_neg,
      intervalIntegral.integral_const, sub_zero, Complex.real_smul]
    ring


/-! #### A6. Boundary `ρ`-IBP, Elementary Radial Integrals, Interior Ball Bound, and Exterior Decomposition -/

private lemma ibp_rho_boundary_bound
    (χ : ℝ → ℂ) (hχ_smooth : ContDiff ℝ (∞ : WithTop ℕ∞) χ)
    (_hχ_supp : HasCompactSupport χ) (_hχ_pos : tsupport χ ⊆ Ioi (0 : ℝ))
    (c₀ C₀ : ℝ) (hc₀ : 0 < c₀) (hc₀C₀ : c₀ < C₀)
    (hχ_zero : ∀ ρ : ℝ, ρ ∉ Icc c₀ C₀ → χ ρ = 0)
    (j : ℕ) :
    ∃ C_χj : ℝ, 0 < C_χj ∧
      ∀ (g : ℝ → ℂ) (M_g A t : ℝ),
        0 ≤ M_g → 1 ≤ A →
        ContDiff ℝ (∞ : WithTop ℕ∞) g →
        (∀ m ≤ 2, ∀ ρ ∈ Icc c₀ C₀, ‖iteratedDeriv m g ρ‖ ≤ M_g * A ^ m) →
        ‖∫ ρ : ℝ, ePhase (t * ρ) * (((ρ : ℂ)⁻¹) ^ j * χ ρ * g ρ)‖ ≤
          C_χj * M_g * A ^ 2 / (1 + |t|) ^ 2 := by
  let χ_j : ℝ → ℂ := fun ρ => if ρ ≤ c₀ / 2 then 0 else ((ρ : ℂ)⁻¹) ^ j * χ ρ
  have hχj_eq : ∀ ρ : ℝ, χ_j ρ = ((ρ : ℂ)⁻¹) ^ j * χ ρ := by
    intro ρ
    dsimp [χ_j]
    split_ifs with hρ
    · have hnot : ρ ∉ Icc c₀ C₀ := fun h => by linarith [h.1]
      simp [hχ_zero ρ hnot]
    · rfl
  have hχj_zero : ∀ ρ : ℝ, ρ ∉ Icc c₀ C₀ → χ_j ρ = 0 := by
    intro ρ hρ; rw [hχj_eq, hχ_zero ρ hρ, mul_zero]
  have hχj_cd : ContDiff ℝ (∞ : WithTop ℕ∞) χ_j := by
    rw [contDiff_iff_contDiffAt]
    intro ρ
    by_cases hρ : ρ < c₀
    · have hEq : χ_j =ᶠ[nhds ρ] (fun _ => (0 : ℂ)) := by
        filter_upwards [(isOpen_lt continuous_id continuous_const).mem_nhds hρ] with r hr
        exact hχj_zero r (fun h => not_lt_of_ge h.1 hr)
      exact contDiffAt_const.congr_of_eventuallyEq hEq
    · push Not at hρ
      have hEq : χ_j =ᶠ[nhds ρ] fun r => ((r : ℂ)⁻¹) ^ j * χ r := by
        filter_upwards [(isOpen_lt continuous_const continuous_id).mem_nhds (by linarith : c₀ / 2 < ρ)] with r hr
        simp only [id_eq] at hr
        simp only [χ_j, not_le.2 hr, ↓reduceIte]
      have hρ_ne : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by linarith)
      have hinv : ContDiffAt ℝ (∞ : WithTop ℕ∞) (fun r : ℝ => ((r : ℂ)⁻¹) ^ j) ρ :=
        (Complex.ofRealCLM.contDiff.contDiffAt.inv hρ_ne).pow j
      exact (hinv.mul hχ_smooth.contDiffAt).congr_of_eventuallyEq hEq
  have hχj_bdd : ∀ m : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ ρ ∈ Icc c₀ C₀, ‖iteratedDeriv m χ_j ρ‖ ≤ M := by
    intro m
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hχj_cd.continuous_iteratedDeriv m (by simp)).continuousOn
    exact ⟨max M 0, le_max_right _ _, fun ρ hρ => (hM ρ hρ).trans (le_max_left _ _)⟩
  obtain ⟨M0, hM0_nn, hM0⟩ := hχj_bdd 0
  obtain ⟨M1, hM1_nn, hM1⟩ := hχj_bdd 1
  obtain ⟨M2, hM2_nn, hM2⟩ := hχj_bdd 2
  let M_χ : ℝ := max (max M0 M1) M2 + 1
  have hMχ_pos : 0 < M_χ := by
    have : 0 ≤ max (max M0 M1) M2 := le_trans hM2_nn (le_max_right _ _)
    dsimp [M_χ]; linarith
  have hMχ_0 : ∀ ρ ∈ Icc c₀ C₀, ‖χ_j ρ‖ ≤ M_χ := fun ρ hρ => by
    have h := hM0 ρ hρ; simp only [iteratedDeriv_zero] at h
    exact h.trans ((le_max_left M0 M1).trans ((le_max_left _ M2).trans (by dsimp [M_χ]; linarith)))
  have hMχ_1 : ∀ ρ ∈ Icc c₀ C₀, ‖deriv χ_j ρ‖ ≤ M_χ := fun ρ hρ => by
    have h := hM1 ρ hρ; rw [iteratedDeriv_one] at h
    exact h.trans ((le_max_right M0 M1).trans ((le_max_left _ M2).trans (by dsimp [M_χ]; linarith)))
  have hMχ_2 : ∀ ρ ∈ Icc c₀ C₀, ‖iteratedDeriv 2 χ_j ρ‖ ≤ M_χ := fun ρ hρ => by
    have h := hM2 ρ hρ
    exact h.trans ((le_max_right _ M2).trans (by dsimp [M_χ]; linarith))
  let C_χj : ℝ := 4 * (C₀ - c₀) * M_χ
  have hC_pos : 0 < C_χj := by dsimp [C_χj]; nlinarith
  refine ⟨C_χj, hC_pos, ?_⟩
  intro g M_g A t hMg hA hg_cd hg_bd
  let f : ℝ → ℂ := fun ρ => χ_j ρ * g ρ
  have hf_eq : ∀ ρ : ℝ, ((ρ : ℂ)⁻¹) ^ j * χ ρ * g ρ = f ρ := fun ρ => by simp [f, hχj_eq]
  simp_rw [hf_eq]
  have hf_cd : ContDiff ℝ (∞ : WithTop ℕ∞) f := hχj_cd.mul hg_cd
  have hf_zero : ∀ ρ : ℝ, ρ ∉ Icc c₀ C₀ → f ρ = 0 := fun ρ hρ => by simp [f, hχj_zero ρ hρ]
  have hpos_den : 0 < (1 + |t|) ^ 2 := by positivity
  by_cases ht1 : |t| ≤ 1
  · -- Direct bound on `[c₀, C₀]` when `|t| ≤ 1`
    have hint_eq : (∫ ρ : ℝ, ePhase (t * ρ) * f ρ) = ∫ ρ in c₀..C₀, ePhase (t * ρ) * f ρ := by
      rw [intervalIntegral.integral_of_le hc₀C₀.le, setIntegral_congr_set Ioc_ae_eq_Icc]
      exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun ρ hρ => by simp [hf_zero ρ hρ]).symm
    rw [hint_eq, le_div_iff₀ hpos_den]
    have h0_bd : ∀ ρ ∈ Icc c₀ C₀, ‖ePhase (t * ρ) * f ρ‖ ≤ M_χ * M_g := by
      intro ρ hρ
      rw [norm_mul, ePhase_norm, one_mul, norm_mul]
      have h1 := hMχ_0 ρ hρ
      have h2 := hg_bd 0 (by norm_num) ρ hρ
      simp only [iteratedDeriv_zero, pow_zero, mul_one] at h2
      exact mul_le_mul h1 h2 (norm_nonneg _) hMχ_pos.le
    have hint_le : ‖∫ ρ in c₀..C₀, ePhase (t * ρ) * f ρ‖ ≤ (C₀ - c₀) * (M_χ * M_g) := by
      calc
        ‖∫ ρ in c₀..C₀, ePhase (t * ρ) * f ρ‖
          ≤ ∫ ρ in c₀..C₀, ‖ePhase (t * ρ) * f ρ‖ :=
            intervalIntegral.norm_integral_le_integral_norm hc₀C₀.le
        _ ≤ ∫ _ρ in c₀..C₀, (M_χ * M_g) :=
            intervalIntegral.integral_mono_on hc₀C₀.le
              (((continuous_ePhase.comp (continuous_const.mul continuous_id)).mul hf_cd.continuous).norm.intervalIntegrable c₀ C₀)
              intervalIntegrable_const h0_bd
        _ = (C₀ - c₀) * (M_χ * M_g) := by rw [intervalIntegral.integral_const, smul_eq_mul]
    have hden_le : (1 + |t|) ^ 2 ≤ 4 := by nlinarith [abs_nonneg t]
    have hA2 : 1 ≤ A ^ 2 := by nlinarith
    calc
      ‖∫ ρ in c₀..C₀, ePhase (t * ρ) * f ρ‖ * (1 + |t|) ^ 2
        ≤ ((C₀ - c₀) * (M_χ * M_g)) * 4 :=
          mul_le_mul hint_le hden_le (by positivity) (by positivity)
      _ = C_χj * M_g * 1 := by dsimp [C_χj]; ring
      _ ≤ C_χj * M_g * A ^ 2 := mul_le_mul_of_nonneg_left hA2 (by positivity)
  · -- 2-fold `ρ`-IBP when `|t| > 1`
    push Not at ht1
    have ht_ne : t ≠ 0 := by intro h0; rw [h0, abs_zero] at ht1; linarith
    have hibp := ibp_ePhase_compact 2 hc₀C₀.le ht_ne f hf_cd hf_zero
    have hf2_bd : ∀ ρ ∈ Icc c₀ C₀, ‖iteratedDeriv 2 f ρ‖ ≤ 4 * M_χ * M_g * A ^ 2 := by
      intro ρ hρ
      have hd1 : deriv f = fun r => deriv χ_j r * g r + χ_j r * deriv g r := by
        ext r
        exact deriv_fun_mul (hχj_cd.differentiable (by simp) r) (hg_cd.differentiable (by simp) r)
      have hd2 : iteratedDeriv 2 f ρ =
          iteratedDeriv 2 χ_j ρ * g ρ + 2 * deriv χ_j ρ * deriv g ρ + χ_j ρ * iteratedDeriv 2 g ρ := by
        rw [iteratedDeriv_succ, iteratedDeriv_one, hd1]
        have hda := (hχj_cd.differentiable_iteratedDeriv 1 (by simp) ρ)
        rw [iteratedDeriv_one] at hda
        have hdb := (hg_cd.differentiable_iteratedDeriv 1 (by simp) ρ)
        rw [iteratedDeriv_one] at hdb
        have h1 := hda.fun_mul (hg_cd.differentiable (by simp) ρ)
        have h2 := (hχj_cd.differentiable (by simp) ρ).fun_mul hdb
        rw [deriv_fun_add h1 h2,
          deriv_fun_mul hda (hg_cd.differentiable (by simp) ρ),
          deriv_fun_mul (hχj_cd.differentiable (by simp) ρ) hdb]
        have hχ2 : deriv (deriv χ_j) ρ = iteratedDeriv 2 χ_j ρ := by
          rw [iteratedDeriv_succ, iteratedDeriv_one]
        have hg2 : deriv (deriv g) ρ = iteratedDeriv 2 g ρ := by
          rw [iteratedDeriv_succ, iteratedDeriv_one]
        rw [hχ2, hg2]
        ring
      rw [hd2]
      have hg0 := hg_bd 0 (by norm_num) ρ hρ; simp only [iteratedDeriv_zero, pow_zero, mul_one] at hg0
      have hg1 := hg_bd 1 (by norm_num) ρ hρ; simp only [iteratedDeriv_one, pow_one] at hg1
      have hg2 := hg_bd 2 (by norm_num) ρ hρ
      have hA1 : 1 ≤ A := hA
      have hA12 : A ≤ A ^ 2 := by nlinarith
      have h1_le : ‖iteratedDeriv 2 χ_j ρ * g ρ‖ ≤ M_χ * M_g * A ^ 2 := by
        rw [norm_mul]
        calc ‖iteratedDeriv 2 χ_j ρ‖ * ‖g ρ‖ ≤ M_χ * M_g :=
              mul_le_mul (hMχ_2 ρ hρ) hg0 (norm_nonneg _) hMχ_pos.le
          _ ≤ M_χ * M_g * A ^ 2 := by nlinarith [mul_nonneg hMχ_pos.le hMg]
      have h2_le : ‖2 * deriv χ_j ρ * deriv g ρ‖ ≤ 2 * M_χ * M_g * A ^ 2 := by
        rw [norm_mul, norm_mul, Complex.norm_ofNat]
        calc 2 * ‖deriv χ_j ρ‖ * ‖deriv g ρ‖ ≤ 2 * M_χ * (M_g * A) := by
              refine mul_le_mul (mul_le_mul_of_nonneg_left (hMχ_1 ρ hρ) (by norm_num))
                hg1 (norm_nonneg _) (by positivity)
          _ ≤ 2 * M_χ * (M_g * A ^ 2) := by
              refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hA12 hMg) (by positivity)
          _ = 2 * M_χ * M_g * A ^ 2 := by ring
      have h3_le : ‖χ_j ρ * iteratedDeriv 2 g ρ‖ ≤ M_χ * M_g * A ^ 2 := by
        rw [norm_mul]
        calc ‖χ_j ρ‖ * ‖iteratedDeriv 2 g ρ‖ ≤ M_χ * (M_g * A ^ 2) :=
              mul_le_mul (hMχ_0 ρ hρ) hg2 (norm_nonneg _) hMχ_pos.le
          _ = M_χ * M_g * A ^ 2 := by ring
      calc
        ‖iteratedDeriv 2 χ_j ρ * g ρ + 2 * deriv χ_j ρ * deriv g ρ + χ_j ρ * iteratedDeriv 2 g ρ‖
          ≤ ‖iteratedDeriv 2 χ_j ρ * g ρ + 2 * deriv χ_j ρ * deriv g ρ‖ +
            ‖χ_j ρ * iteratedDeriv 2 g ρ‖ := norm_add_le _ _
        _ ≤ ‖iteratedDeriv 2 χ_j ρ * g ρ‖ + ‖2 * deriv χ_j ρ * deriv g ρ‖ +
            ‖χ_j ρ * iteratedDeriv 2 g ρ‖ := add_le_add (norm_add_le _ _) le_rfl
        _ ≤ M_χ * M_g * A ^ 2 + 2 * M_χ * M_g * A ^ 2 + M_χ * M_g * A ^ 2 :=
            add_le_add (add_le_add h1_le h2_le) h3_le
        _ = 4 * M_χ * M_g * A ^ 2 := by ring
    have hint_f2 : (∫ ρ in c₀..C₀, ‖iteratedDeriv 2 f ρ‖) ≤ C_χj * M_g * A ^ 2 := by
      calc
        ∫ ρ in c₀..C₀, ‖iteratedDeriv 2 f ρ‖
          ≤ ∫ _ρ in c₀..C₀, (4 * M_χ * M_g * A ^ 2) :=
            intervalIntegral.integral_mono_on hc₀C₀.le
              ((hf_cd.continuous_iteratedDeriv 2 (by simp)).norm.intervalIntegrable c₀ C₀)
              intervalIntegrable_const hf2_bd
        _ = C_χj * M_g * A ^ 2 := by rw [intervalIntegral.integral_const, smul_eq_mul]; dsimp [C_χj]; ring
    have h2pi_ge : (1 + |t|) ^ 2 ≤ (2 * Real.pi * |t|) ^ 2 := by
      have hpi : (1 : ℝ) < Real.pi := by linarith [Real.pi_gt_three]
      have h1 : 1 + |t| ≤ 2 * Real.pi * |t| := by nlinarith
      nlinarith
    have hinv_le : (2 * Real.pi * |t|) ^ (-(2 : ℤ)) ≤ ((1 + |t|) ^ 2)⁻¹ := by
      rw [zpow_neg, zpow_two]
      have hsq : (2 * Real.pi * |t|) * (2 * Real.pi * |t|) = (2 * Real.pi * |t|) ^ 2 := (sq _).symm
      rw [hsq]
      exact inv_anti₀ hpos_den h2pi_ge
    calc
      ‖∫ ρ : ℝ, ePhase (t * ρ) * f ρ‖
        ≤ (2 * Real.pi * |t|) ^ (-(2 : ℤ)) * ∫ ρ in c₀..C₀, ‖iteratedDeriv 2 f ρ‖ := hibp
      _ ≤ ((1 + |t|) ^ 2)⁻¹ * (C_χj * M_g * A ^ 2) :=
          mul_le_mul hinv_le hint_f2
            (intervalIntegral.integral_nonneg hc₀C₀.le fun _ _ => norm_nonneg _)
            (by positivity)
      _ = C_χj * M_g * A ^ 2 / (1 + |t|) ^ 2 := by rw [div_eq_inv_mul]

private lemma lintegral_Ici_sq_inv_le {a : ℝ} (ha : 0 < a) :
    ∫⁻ s in Ici a, ENNReal.ofReal (s ^ (-2 : ℤ)) ≤ ENNReal.ofReal a⁻¹ := by
  have hIoi : Ici a =ᵐ[volume] Ioi a := Ioi_ae_eq_Ici.symm
  rw [setLIntegral_congr hIoi]
  have hderiv : ∀ x ∈ Ioi a, HasDerivAt (fun t : ℝ => -t⁻¹) (x ^ (-2 : ℤ)) x := by
    intro x hx
    have hx_pos : 0 < x := lt_trans ha hx
    have h1 := (hasDerivAt_inv hx_pos.ne').neg
    convert h1 using 1
    rw [neg_neg, zpow_neg, zpow_two, sq]
  have hcont : ContinuousOn (fun t : ℝ => -t⁻¹) (Ici a) :=
    (continuousOn_id.inv₀ fun x hx => (lt_of_lt_of_le ha hx).ne').neg
  have htend : Filter.Tendsto (fun t : ℝ => -t⁻¹) Filter.atTop (nhds 0) := by
    simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).neg
  have hnn : ∀ x ∈ Ioi a, 0 ≤ x ^ (-2 : ℤ) := fun x hx => by
    have hx_pos : 0 < x := lt_trans ha hx
    positivity
  have hfin : IntegrableOn (fun x : ℝ => x ^ (-2 : ℤ)) (Ioi a) volume :=
    integrableOn_Ioi_deriv_of_nonneg (hcont a Set.self_mem_Ici) hderiv hnn htend
  have hint_eq : (∫ x in Ioi a, x ^ (-2 : ℤ)) = a⁻¹ := by
    have h1 := integral_Ioi_of_hasDerivAt_of_nonneg (hcont a Set.self_mem_Ici) hderiv hnn htend
    linarith
  rw [← ofReal_integral_eq_lintegral_ofReal hfin (ae_restrict_of_forall_mem measurableSet_Ioi hnn),
    hint_eq]

private lemma lintegral_one_add_abs_sq_inv_le (c : ℝ) :
    ∫⁻ s : ℝ, ENNReal.ofReal ((1 + |s - c|) ^ (-2 : ℤ)) ≤ ENNReal.ofReal 2 := by
  have hshift : (∫⁻ s : ℝ, ENNReal.ofReal ((1 + |s - c|) ^ (-2 : ℤ))) =
      ∫⁻ t : ℝ, ENNReal.ofReal ((1 + |t|) ^ (-2 : ℤ)) :=
    lintegral_sub_right_eq_self (fun t : ℝ => ENNReal.ofReal ((1 + |t|) ^ (-2 : ℤ))) c
  rw [hshift]
  have huniv : (Set.univ : Set ℝ) = Ioi (0 : ℝ) ∪ Iic (0 : ℝ) := by ext t; simp
  rw [← setLIntegral_univ, huniv, lintegral_union measurableSet_Iic (Ioi_disjoint_Iic le_rfl)]
  have hpos_int : (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal ((1 + |t|) ^ (-2 : ℤ))) ≤ ENNReal.ofReal 1 := by
    have hcongr : ∀ t ∈ Ioi (0 : ℝ), ENNReal.ofReal ((1 + |t|) ^ (-2 : ℤ)) =
        ENNReal.ofReal ((1 + t) ^ (-2 : ℤ)) := fun t ht => by rw [abs_of_pos ht]
    rw [setLIntegral_congr_fun measurableSet_Ioi hcongr]
    have htr : (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal ((1 + t) ^ (-2 : ℤ))) =
        ∫⁻ s in Ioi (1 : ℝ), ENNReal.ofReal (s ^ (-2 : ℤ)) := by
      have hpre : (fun t : ℝ => t + 1) ⁻¹' Ioi (1 : ℝ) = Ioi (0 : ℝ) := by ext t; simp
      have hmp := measurePreserving_add_right (volume : Measure ℝ) (1 : ℝ)
      have h1 := hmp.setLIntegral_comp_preimage_emb (measurableEmbedding_addRight (1 : ℝ))
        (fun s : ℝ => ENNReal.ofReal (s ^ (-2 : ℤ))) (Ioi (1 : ℝ))
      rw [hpre] at h1
      rw [← h1]
      refine setLIntegral_congr_fun measurableSet_Ioi fun t _ => by rw [add_comm]
    rw [htr, setLIntegral_congr Ioi_ae_eq_Ici]
    simpa using lintegral_Ici_sq_inv_le one_pos
  have hneg_int : (∫⁻ t in Iic (0 : ℝ), ENNReal.ofReal ((1 + |t|) ^ (-2 : ℤ))) ≤ ENNReal.ofReal 1 := by
    have hpre : Neg.neg ⁻¹' Ici (0 : ℝ) = Iic (0 : ℝ) := by ext t; simp
    have hmp := Measure.measurePreserving_neg (volume : Measure ℝ)
    have h1 := hmp.setLIntegral_comp_preimage_emb (Homeomorph.neg ℝ).measurableEmbedding
      (fun s : ℝ => ENNReal.ofReal ((1 + |s|) ^ (-2 : ℤ))) (Ici (0 : ℝ))
    rw [hpre] at h1
    have hrew : (∫⁻ t in Iic (0 : ℝ), ENNReal.ofReal ((1 + |t|) ^ (-2 : ℤ))) =
        ∫⁻ s in Ici (0 : ℝ), ENNReal.ofReal ((1 + |s|) ^ (-2 : ℤ)) := by
      rw [← h1]
      refine setLIntegral_congr_fun measurableSet_Iic fun t _ => by rw [abs_neg]
    rw [hrew, setLIntegral_congr Ioi_ae_eq_Ici.symm]
    exact hpos_int
  calc
    _ ≤ ENNReal.ofReal 1 + ENNReal.ofReal 1 := add_le_add hpos_int hneg_int
    _ = ENNReal.ofReal 2 := by rw [← ENNReal.ofReal_add zero_le_one zero_le_one]; norm_num

private lemma continuous_finset_sum_a3d {α ι E : Type*} [TopologicalSpace α]
    [AddCommMonoid E] [TopologicalSpace E] [ContinuousAdd E]
    (s : Finset ι) {f : ι → α → E} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert a s ha ih =>
    have heq : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      ext x; rw [Finset.sum_insert ha]
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma lintegral_finset_sum_a3d {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ≥0∞} (hf : ∀ i ∈ s, Measurable (f i)) :
    (∫⁻ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫⁻ x, f i x ∂μ := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have heq : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      ext x; rw [Finset.sum_insert ha]
    rw [heq, Finset.sum_insert ha, lintegral_add_left (hf a (Finset.mem_insert_self a s)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

private lemma interior_ball_L1_bound
    (χ : ℝ → ℂ) (hχ_smooth : ContDiff ℝ (∞ : WithTop ℕ∞) χ)
    (hχ_supp : HasCompactSupport χ) (hχ_pos : tsupport χ ⊆ Ioi (0 : ℝ)) :
    ∃ C_in : ℝ, 0 < C_in ∧
      ∀ (L Z : ℝ) (y₀ : Space 3) (P : Param 3) (a : ℂ) (b : Space 3 → ℂ),
        1 ≤ Z → 100 * Z ≤ L → L ≤ P.2 → P.2 < 2 * L → ‖a‖ ≤ 1 →
        ‖P.1 - y₀‖ ≤ 2 * Z → Continuous b → (∀ u : Space 3, ‖b u‖ ≤ 1) →
        ∫⁻ x in Metric.ball y₀ (L / 2),
          ‖polarInvFourier (polarDensity P (fun ρ u => a * χ ρ * b u)) x‖ₑ ≤
          ENNReal.ofReal (C_in * L) := by
  obtain ⟨c₀, C₀, hc₀, hc₀C₀, hχ_zero⟩ := exists_support_Icc_of_tsupport_Ioi χ hχ_supp hχ_pos
  let f : ℝ → ℂ := fun ρ => (ρ : ℂ) * χ ρ
  have hf_cd : ContDiff ℝ (∞ : WithTop ℕ∞) f := Complex.ofRealCLM.contDiff.mul hχ_smooth
  have hf_zero : ∀ ρ : ℝ, ρ ∉ Icc c₀ C₀ → f ρ = 0 := fun ρ hρ => by simp [f, hχ_zero ρ hρ]
  let I4 : ℝ := ∫ ρ in c₀..C₀, ‖iteratedDeriv 4 f ρ‖
  have hI4_nn : 0 ≤ I4 := intervalIntegral.integral_nonneg hc₀C₀.le fun _ _ => norm_nonneg _
  let S_area : ℝ := ((volume : Measure (Space 3)).toSphere Set.univ).toReal
  have hS_nn : 0 ≤ S_area := ENNReal.toReal_nonneg
  let B1 : ℝ := (volume (Metric.ball (0 : Space 3) 1)).toReal
  have hB1_nn : 0 ≤ B1 := ENNReal.toReal_nonneg
  let C_in : ℝ := 2 * S_area * (2 * Real.pi * (2 / 5 : ℝ)) ^ (-4 : ℤ) * I4 * B1 + 1
  have hC_in_pos : 0 < C_in := by
    have h1 : 0 ≤ 2 * S_area * (2 * Real.pi * (2 / 5 : ℝ)) ^ (-4 : ℤ) * I4 * B1 := by positivity
    dsimp [C_in]; linarith
  refine ⟨C_in, hC_in_pos, ?_⟩
  intro L Z y₀ P a b hZ hZL hPL hP2L ha hPy₀ hb_cont hb1
  have hL_ge100 : 100 ≤ L := by linarith
  have hL_pos : 0 < L := by linarith
  have hpt : ∀ x ∈ Metric.ball y₀ (L / 2),
      ‖polarInvFourier (polarDensity P (fun ρ u => a * χ ρ * b u)) x‖ ≤
        2 * S_area * (2 * Real.pi * (2 / 5 : ℝ)) ^ (-4 : ℤ) * I4 * L ^ (-3 : ℤ) := by
    intro x hx
    rw [Metric.mem_ball, dist_eq_norm] at hx
    obtain ⟨hF_int, hF_eq⟩ := polarInvFourier_density_prod χ hχ_smooth hχ_supp hχ_pos P a b hb_cont x
    rw [hF_eq, integral_prod _ hF_int, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (lt_of_lt_of_le hL_pos hPL)]
    have hinner_bd : ∀ ω_sph : Metric.sphere (0 : Space 3) 1,
        ‖∫ ρ : ℝ, (if ρ ≤ 0 then 0 else ((ρ : ℝ) : ℂ) * χ ρ * ePhase (-(P.2 * ρ)) *
          ePhase (ρ * inner ℝ (x - P.1) (ω_sph : Space 3)) * b (ω_sph : Space 3))‖ ≤
          (2 * Real.pi * (2 / 5 : ℝ)) ^ (-4 : ℤ) * I4 * L ^ (-4 : ℤ) := by
      intro ω_sph
      let t : ℝ := inner ℝ (x - P.1) (ω_sph : Space 3) - P.2
      have ht_le : t ≤ -(2 / 5 : ℝ) * L := by
        have hxP : ‖x - P.1‖ ≤ L / 2 + 2 * Z := by
          have : x - P.1 = (x - y₀) - (P.1 - y₀) := by abel
          rw [this]
          calc ‖(x - y₀) - (P.1 - y₀)‖ ≤ ‖x - y₀‖ + ‖P.1 - y₀‖ := norm_sub_le _ _
            _ ≤ L / 2 + 2 * Z := by linarith
        have hinn : inner ℝ (x - P.1) (ω_sph : Space 3) ≤ ‖x - P.1‖ := by
          have h1 := real_inner_le_norm (x - P.1) (ω_sph : Space 3)
          rw [mem_sphere_zero_iff_norm.1 ω_sph.2, mul_one] at h1
          exact h1
        dsimp [t]; linarith
      have ht_abs : (2 / 5 : ℝ) * L ≤ |t| := by
        rw [abs_of_neg (by linarith)]; linarith
      have ht_ne : t ≠ 0 := by intro h0; rw [h0, abs_zero] at ht_abs; linarith
      have heq_int : (∫ ρ : ℝ, (if ρ ≤ 0 then 0 else ((ρ : ℝ) : ℂ) * χ ρ * ePhase (-(P.2 * ρ)) *
            ePhase (ρ * inner ℝ (x - P.1) (ω_sph : Space 3)) * b (ω_sph : Space 3))) =
          b (ω_sph : Space 3) * ∫ ρ : ℝ, ePhase (t * ρ) * f ρ := by
        rw [← integral_const_mul]
        refine integral_congr_ae (Filter.Eventually.of_forall fun ρ => ?_)
        by_cases hρ : ρ ≤ 0
        · have hnot : ρ ∉ Icc c₀ C₀ := fun h => by linarith [h.1]
          simp [hρ, f, hχ_zero ρ hnot]
        · simp only [hρ, ↓reduceIte]
          dsimp [f, t]
          have hph : ePhase (-(P.2 * ρ)) * ePhase (ρ * inner ℝ (x - P.1) (ω_sph : Space 3)) =
              ePhase ((inner ℝ (x - P.1) (ω_sph : Space 3) - P.2) * ρ) := by
            rw [← ePhase_add]; congr 1; ring
          calc
            (ρ : ℂ) * χ ρ * ePhase (-(P.2 * ρ)) * ePhase (ρ * inner ℝ (x - P.1) (ω_sph : Space 3)) *
                b (ω_sph : Space 3)
              = b (ω_sph : Space 3) * ((ePhase (-(P.2 * ρ)) *
                  ePhase (ρ * inner ℝ (x - P.1) (ω_sph : Space 3))) * ((ρ : ℂ) * χ ρ)) := by ring
            _ = b (ω_sph : Space 3) * (ePhase ((inner ℝ (x - P.1) (ω_sph : Space 3) - P.2) * ρ) *
                  ((ρ : ℂ) * χ ρ)) := by rw [hph]
      rw [heq_int, norm_mul]
      have hibp := ibp_ePhase_compact 4 hc₀C₀.le ht_ne f hf_cd hf_zero
      have hpow_le : (2 * Real.pi * |t|) ^ (-4 : ℤ) ≤
          (2 * Real.pi * (2 / 5 : ℝ)) ^ (-4 : ℤ) * L ^ (-4 : ℤ) := by
        rw [zpow_neg, zpow_neg, zpow_neg,
          show (4 : ℤ) = ((4 : ℕ) : ℤ) by rfl, zpow_natCast, zpow_natCast, zpow_natCast,
          ← mul_inv, ← mul_pow]
        refine inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) ?_ 4)
        have : 2 * Real.pi * (2 / 5 : ℝ) * L = 2 * Real.pi * ((2 / 5 : ℝ) * L) := by ring
        rw [this]
        exact mul_le_mul_of_nonneg_left ht_abs (by positivity)
      calc
        ‖b (ω_sph : Space 3)‖ * ‖∫ ρ : ℝ, ePhase (t * ρ) * f ρ‖
          ≤ 1 * ((2 * Real.pi * |t|) ^ (-4 : ℤ) * I4) :=
            mul_le_mul (hb1 _) hibp (norm_nonneg _) zero_le_one
        _ = (2 * Real.pi * |t|) ^ (-4 : ℤ) * I4 := one_mul _
        _ ≤ ((2 * Real.pi * (2 / 5 : ℝ)) ^ (-4 : ℤ) * L ^ (-4 : ℤ)) * I4 :=
            mul_le_mul_of_nonneg_right hpow_le hI4_nn
        _ = (2 * Real.pi * (2 / 5 : ℝ)) ^ (-4 : ℤ) * I4 * L ^ (-4 : ℤ) := by ring
    have hsph_bd : ‖∫ ω_sph : Metric.sphere (0 : Space 3) 1,
          (∫ ρ : ℝ, (if ρ ≤ 0 then 0 else ((ρ : ℝ) : ℂ) * χ ρ * ePhase (-(P.2 * ρ)) *
            ePhase (ρ * inner ℝ (x - P.1) (ω_sph : Space 3)) * b (ω_sph : Space 3)))
          ∂(volume : Measure (Space 3)).toSphere‖ ≤
        S_area * ((2 * Real.pi * (2 / 5 : ℝ)) ^ (-4 : ℤ) * I4 * L ^ (-4 : ℤ)) := by
      have h1 := norm_integral_le_of_norm_le_const (μ := (volume : Measure (Space 3)).toSphere)
        (C := (2 * Real.pi * (2 / 5 : ℝ)) ^ (-4 : ℤ) * I4 * L ^ (-4 : ℤ))
        (Filter.Eventually.of_forall hinner_bd)
      rw [Measure.real_def] at h1
      simpa [S_area, mul_comm] using h1
    have hP2_le : ‖a‖ * P.2 ≤ 2 * L := by
      calc ‖a‖ * P.2 ≤ 1 * (2 * L) := mul_le_mul ha hP2L.le (by linarith) zero_le_one
        _ = 2 * L := one_mul _
    calc
      ‖a‖ * P.2 * ‖∫ ω_sph : Metric.sphere (0 : Space 3) 1, _ ∂(volume : Measure (Space 3)).toSphere‖
        ≤ (2 * L) * (S_area * ((2 * Real.pi * (2 / 5 : ℝ)) ^ (-4 : ℤ) * I4 * L ^ (-4 : ℤ))) :=
          mul_le_mul hP2_le hsph_bd (norm_nonneg _) (by positivity)
      _ = 2 * S_area * (2 * Real.pi * (2 / 5 : ℝ)) ^ (-4 : ℤ) * I4 * (L * L ^ (-4 : ℤ)) := by ring
      _ = 2 * S_area * (2 * Real.pi * (2 / 5 : ℝ)) ^ (-4 : ℤ) * I4 * L ^ (-3 : ℤ) := by
          have hLpow : L * L ^ (-4 : ℤ) = L ^ (-3 : ℤ) := by
            rw [← zpow_one_add₀ hL_pos.ne']; norm_num
          rw [hLpow]
  let M_pt : ℝ := 2 * S_area * (2 * Real.pi * (2 / 5 : ℝ)) ^ (-4 : ℤ) * I4 * L ^ (-3 : ℤ)
  have hMpt_nn : 0 ≤ M_pt := by dsimp [M_pt]; positivity
  have hvol_ball : volume (Metric.ball y₀ (L / 2)) = ENNReal.ofReal ((L / 2) ^ 3 * B1) := by
    rw [Measure.addHaar_ball volume y₀ (by linarith), finrank_euclideanSpace_fin,
      ENNReal.ofReal_mul (by positivity)]
    congr 1
    exact (ENNReal.ofReal_toReal measure_ball_lt_top.ne).symm
  calc
    ∫⁻ x in Metric.ball y₀ (L / 2),
        ‖polarInvFourier (polarDensity P (fun ρ u => a * χ ρ * b u)) x‖ₑ
      ≤ ∫⁻ _x in Metric.ball y₀ (L / 2), ENNReal.ofReal M_pt := by
        refine setLIntegral_mono' measurableSet_ball fun x hx => ?_
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (hpt x hx)
    _ = ENNReal.ofReal M_pt * volume (Metric.ball y₀ (L / 2)) := setLIntegral_const _ _
    _ = ENNReal.ofReal (M_pt * ((L / 2) ^ 3 * B1)) := by
        rw [hvol_ball, ← ENNReal.ofReal_mul hMpt_nn]
    _ ≤ ENNReal.ofReal (C_in * L) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hL3 : L ^ (-3 : ℤ) * (L / 2) ^ 3 = (1 / 8 : ℝ) := by
          rw [zpow_neg, show (3 : ℤ) = ((3 : ℕ) : ℤ) by rfl, zpow_natCast]
          field_simp [hL_pos.ne']; ring
        have hprod : M_pt * ((L / 2) ^ 3 * B1) =
            (2 * S_area * (2 * Real.pi * (2 / 5 : ℝ)) ^ (-4 : ℤ) * I4 * B1) * (1 / 8 : ℝ) := by
          dsimp [M_pt]
          calc _ = (2 * S_area * (2 * Real.pi * (2 / 5 : ℝ)) ^ (-4 : ℤ) * I4 * B1) *
                (L ^ (-3 : ℤ) * (L / 2) ^ 3) := by ring
            _ = _ := by rw [hL3]
        rw [hprod]
        have hbase_nn : 0 ≤ 2 * S_area * (2 * Real.pi * (2 / 5 : ℝ)) ^ (-4 : ℤ) * I4 * B1 := by
          positivity
        dsimp [C_in]
        nlinarith

private lemma contDiff_uncurry3_uv {G : ℝ → ℝ → ℝ → ℂ}
    (hG : ContDiff ℝ (∞ : WithTop ℕ∞) (uncurry3 G)) (ρ : ℝ) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (fun p : ℝ × ℝ => G ρ p.1 p.2) :=
  hG.comp (contDiff_const.prodMk contDiff_id)

private lemma continuous_uncurry3_lat {G : ℝ → ℝ → ℝ → ℂ}
    (hG : ContDiff ℝ (∞ : WithTop ℕ∞) (uncurry3 G)) :
    Continuous (fun p : ℝ × ℝ => G p.1 p.2 (Real.sqrt (1 - p.2 ^ 2))) :=
  hG.continuous.comp (continuous_fst.prodMk (continuous_snd.prodMk
    (Real.continuous_sqrt.comp (continuous_const.sub (continuous_snd.pow 2)))))

private lemma continuous_uncurry3_rho {G : ℝ → ℝ → ℝ → ℂ}
    (hG : ContDiff ℝ (∞ : WithTop ℕ∞) (uncurry3 G)) (u₀ v₀ : ℝ) :
    Continuous (fun r : ℝ => G r u₀ v₀) :=
  hG.continuous.comp (continuous_id.prodMk (continuous_const (y := (u₀, v₀))))

private lemma continuous_uncurry3_u_lat {G : ℝ → ℝ → ℝ → ℂ}
    (hG : ContDiff ℝ (∞ : WithTop ℕ∞) (uncurry3 G)) (ρ : ℝ) :
    Continuous (fun u : ℝ => G ρ u (Real.sqrt (1 - u ^ 2))) :=
  hG.continuous.comp ((continuous_const (y := ρ)).prodMk (continuous_id.prodMk
    (Real.continuous_sqrt.comp (continuous_const.sub (continuous_pow 2)))))

set_option maxHeartbeats 600000 in
private lemma exterior_pointwise_decomp
    (χ : ℝ → ℂ) (hχ_smooth : ContDiff ℝ (∞ : WithTop ℕ∞) χ)
    (hχ_supp : HasCompactSupport χ) (hχ_pos : tsupport χ ⊆ Ioi (0 : ℝ))
    (φ : SchwartzMap ℝ ℂ)
    (hφ_ft : ∀ ρ : ℝ, (∫ t : ℝ, φ t * ePhase (-(t * ρ))) = χ ρ)
    (C_d : ℕ → ℝ) (hC_d : ∀ j : ℕ, 0 < C_d j) :
    ∃ C_ext_pt : ℝ, 0 < C_ext_pt ∧
      ∀ (L Z D : ℝ) (y₀ : Space 3) (P : Param 3) (a : ℂ) (b : Space 3 → ℂ)
        (s : ℝ) (ν : Metric.sphere (0 : Space 3) 1),
        1 ≤ Z → 1 ≤ D → 100 * Z ≤ L → L ≤ P.2 → P.2 < 2 * L → ‖a‖ ≤ 1 →
        ‖P.1 - y₀‖ ≤ 2 * Z →
        ContDiff ℝ (∞ : WithTop ℕ∞) b → (∀ u : Space 3, ‖b u‖ ≤ 1) →
        (∀ j ≤ 10, ∀ u : Space 3, u ∈ unitSphere 3 → ‖iteratedFDeriv ℝ j b u‖ ≤ C_d j * D ^ j) →
        L / 2 ≤ s →
        ‖polarInvFourier (polarDensity P (fun ρ u => a * χ ρ * b u)) (y₀ + s • (ν : Space 3)) -
          (if s ≤ 4 * L then (-Complex.I) * ((2 * L / s : ℝ) : ℂ) *
            (((P.2 / (2 * L) : ℝ) : ℂ) * a * b (ν : Space 3) *
              φ (s + inner ℝ y₀ (ν : Space 3) - piProj (ν : Space 3) P)) else 0)‖ ≤
          C_ext_pt * (L * s ^ (-5 : ℤ) +
            L * (D + Z) ^ 8 * s ^ (-2 : ℤ) * ((1 + |s - P.2|) ^ (-2 : ℤ) + (1 + |s + P.2|) ^ (-2 : ℤ)) +
            L * (D + Z) ^ 8 * s ^ (-4 : ℤ)) := by
  obtain ⟨c₀, C₀, hc₀, hc₀C₀, hχ_zero⟩ := exists_support_Icc_of_tsupport_Ioi χ hχ_supp hχ_pos
  obtain ⟨C_φ, hC_φ_pos, hφ_dec⟩ := schwartz_decay_four φ
  obtain ⟨C_ext, hC_ext_pos, hC_ext_bd⟩ := exists_sphereExtend_deriv_bound 10 C_d hC_d
  obtain ⟨C_χ1, hC_χ1_pos, hIBP1⟩ := ibp_rho_boundary_bound χ hχ_smooth hχ_supp hχ_pos c₀ C₀ hc₀ hc₀C₀ hχ_zero 1
  obtain ⟨C_χ2, hC_χ2_pos, hIBP2⟩ := ibp_rho_boundary_bound χ hχ_smooth hχ_supp hχ_pos c₀ C₀ hc₀ hc₀C₀ hχ_zero 2
  obtain ⟨C_χ3, hC_χ3_pos, hIBP3⟩ := ibp_rho_boundary_bound χ hχ_smooth hχ_supp hχ_pos c₀ C₀ hc₀ hc₀C₀ hχ_zero 3
  obtain ⟨M_χ0, hM_χ0⟩ := (isCompact_Icc (a := c₀) (b := C₀)).exists_bound_of_continuousOn
    hχ_smooth.continuous.continuousOn
  let B_χ0 : ℝ := max M_χ0 0
  have hBχ0_nn : 0 ≤ B_χ0 := le_max_right _ _
  let C_B : ℝ := (Finset.range 11).sup' ⟨0, Finset.mem_range.2 (by norm_num)⟩ C_ext
  have hCB_pos : 0 < C_B := lt_of_lt_of_le (hC_ext_pos 0)
    (Finset.le_sup' C_ext (Finset.mem_range.2 (by norm_num)))
  let M_H : ℝ := 2 * Real.pi * ((2 : ℝ) ^ 10 * ((44 * (1 + 8 * Real.pi)) ^ 10 * (max C₀ 1) ^ 10) * C_B)
  have hMH_pos : 0 < M_H := by dsimp [M_H]; positivity
  -- Constants for `D_lat_3^[j] H` (`j = 1, 2, 3, 4`)
  let M1 : ℝ := 11 * M_H
  let M2 : ℝ := 9 * M1
  let M3 : ℝ := 7 * M2
  let M4 : ℝ := 5 * M3
  let C_t0 : ℝ := 2 * (256 * C_φ) + 2 * C_φ
  let C_t123 : ℝ := 2 * (C_χ1 * M1 + C_χ2 * M2 + C_χ3 * M3)
  let C_t4 : ℝ := 2 * (2 * Real.pi) ^ (-4 : ℤ) * (C₀ - c₀) * c₀ ^ (-3 : ℤ) * B_χ0 * 2 * M4
  let C_ext_pt : ℝ := max (max C_t0 C_t123) C_t4 + 1
  have hC_pos : 0 < C_ext_pt := by
    have : 0 ≤ C_t0 := by dsimp [C_t0]; positivity
    dsimp [C_ext_pt]; linarith [le_max_left C_t0 C_t123, le_max_left (max C_t0 C_t123) C_t4]
  refine ⟨C_ext_pt, hC_pos, ?_⟩
  intro L Z D y₀ P a b s ν hZ hD hZL hPL hP2L ha hPy₀ hb_cd hb1 hb_bd hs_ge
  have hL_ge100 : 100 ≤ L := by linarith
  have hL_pos : 0 < L := by linarith
  have hs_ge50 : 50 ≤ s := by linarith
  have hs_pos : 0 < s := by linarith
  have hDZ_ge2 : 2 ≤ D + Z := by linarith
  have hDZ_ge1 : 1 ≤ D + Z := by linarith
  have hν_norm : ‖(ν : Space 3)‖ = 1 := mem_sphere_zero_iff_norm.1 ν.2
  obtain ⟨e₁, e₂, he₁, he₂, h12, h1ν, h2ν, _⟩ := exists_orthonormal_frame_3d (ν : Space 3) hν_norm
  let B_ext : Space 3 → ℂ := sphereExtend b
  have hBext_cd : ContDiff ℝ (∞ : WithTop ℕ∞) B_ext := contDiff_sphereExtend hb_cd
  have hBext_bd : ∀ j ≤ 10, ∀ x : Space 3, ‖iteratedFDeriv ℝ j B_ext x‖ ≤ C_ext j * D ^ j :=
    hC_ext_bd D b hD hb_cd hb_bd
  let d_vec : Space 3 := y₀ - P.1
  have hd_vec : ‖d_vec‖ ≤ 2 * Z := by
    dsimp [d_vec]; rw [norm_sub_rev]; exact hPy₀
  let H : ℝ → ℝ → ℝ → ℂ := fun ρ u v =>
    ∫ θ in (0 : ℝ)..(2 * Real.pi),
      ePhase (ρ * inner ℝ d_vec (u • (ν : Space 3) + v • (Real.cos θ • e₁ + Real.sin θ • e₂))) *
        B_ext (u • (ν : Space 3) + v • (Real.cos θ • e₁ + Real.sin θ • e₂))
  obtain ⟨hH_box, hH_even, hH_north, hH_south⟩ :=
    latitudeAvg_hasBoxDerivBounds c₀ C₀ D Z C_ext hC_ext_pos hc₀ hD hZ
      B_ext hBext_cd hBext_bd e₁ e₂ (ν : Space 3) d_vec he₁ he₂ hν_norm h12 hd_vec
  -- Apply `D_lat_3_hasBoxDerivBounds` four times via a clean opaque abstraction `H`
  -- so Lean never unfolds `H` under `D_lat_3^[4]`.
  have hH_box' : ∀ (H0 : ℝ → ℝ → ℝ → ℂ),
      HasBoxDerivBounds 10 M_H (D + Z) c₀ C₀ H0 →
      (∀ ρ u v, H0 ρ u (-v) = H0 ρ u v) →
      (∀ ρ, H0 ρ 1 0 = ((2 * Real.pi : ℝ) : ℂ) * ePhase (ρ * inner ℝ d_vec (ν : Space 3)) * B_ext (ν : Space 3)) →
      (∀ ρ, H0 ρ (-1) 0 = ((2 * Real.pi : ℝ) : ℂ) * ePhase (-(ρ * inner ℝ d_vec (ν : Space 3))) * B_ext (-(ν : Space 3))) →
      (∀ ρ ∈ Icc c₀ C₀,
        (∫ ω_sph : Metric.sphere (0 : Space 3) 1,
          ePhase (s * ρ * inner ℝ (ν : Space 3) (ω_sph : Space 3)) *
            ePhase (ρ * inner ℝ d_vec (ω_sph : Space 3)) * B_ext (ω_sph : Space 3)
          ∂(volume : Measure (Space 3)).toSphere) =
        ∫ u in (-1 : ℝ)..1, ePhase (s * ρ * u) * H0 ρ u (Real.sqrt (1 - u ^ 2))) →
      ‖polarInvFourier (polarDensity P (fun ρ u => a * χ ρ * b u)) (y₀ + s • (ν : Space 3)) -
        (if s ≤ 4 * L then (-Complex.I) * ((2 * L / s : ℝ) : ℂ) *
          (((P.2 / (2 * L) : ℝ) : ℂ) * a * b (ν : Space 3) *
            φ (s + inner ℝ y₀ (ν : Space 3) - piProj (ν : Space 3) P)) else 0)‖ ≤
        C_ext_pt * (L * s ^ (-5 : ℤ) +
          L * (D + Z) ^ 8 * s ^ (-2 : ℤ) * ((1 + |s - P.2|) ^ (-2 : ℤ) + (1 + |s + P.2|) ^ (-2 : ℤ)) +
          L * (D + Z) ^ 8 * s ^ (-4 : ℤ)) := by
    intro H0 hH0_box hH0_even hH0_north hH0_south hH0_arch
    have hD1 : HasBoxDerivBounds 8 (M1 * (D + Z) ^ 2) (D + Z) c₀ C₀ (D_lat_3^[1] H0) := by
      have h := D_lat_3_hasBoxDerivBounds (N := 8) hMH_pos.le hDZ_ge1 hH0_box
      have hc : ((8 : ℕ) : ℝ) + 3 = 11 := by norm_num
      rw [hc] at h
      simpa [M1, Function.iterate_one] using h
    have hD2 : HasBoxDerivBounds 6 (M2 * (D + Z) ^ 4) (D + Z) c₀ C₀ (D_lat_3^[2] H0) := by
      have h := D_lat_3_hasBoxDerivBounds (N := 6) (by dsimp [M1]; positivity) hDZ_ge1 hD1
      have hc : (((6 : ℕ) : ℝ) + 3) * (M1 * (D + Z) ^ 2) * (D + Z) ^ 2 = M2 * (D + Z) ^ 4 := by
        dsimp [M2]; ring
      rw [hc] at h
      exact h
    have hD3 : HasBoxDerivBounds 4 (M3 * (D + Z) ^ 6) (D + Z) c₀ C₀ (D_lat_3^[3] H0) := by
      have h := D_lat_3_hasBoxDerivBounds (N := 4) (by dsimp [M2]; positivity) hDZ_ge1 hD2
      have hc : (((4 : ℕ) : ℝ) + 3) * (M2 * (D + Z) ^ 4) * (D + Z) ^ 2 = M3 * (D + Z) ^ 6 := by
        dsimp [M3]; ring
      rw [hc] at h
      exact h
    have hD4 : HasBoxDerivBounds 2 (M4 * (D + Z) ^ 8) (D + Z) c₀ C₀ (D_lat_3^[4] H0) := by
      have h := D_lat_3_hasBoxDerivBounds (N := 2) (by dsimp [M3]; positivity) hDZ_ge1 hD3
      have hc : (((2 : ℕ) : ℝ) + 3) * (M3 * (D + Z) ^ 6) * (D + Z) ^ 2 = M4 * (D + Z) ^ 8 := by
        dsimp [M4]; ring
      rw [hc] at h
      exact h
    -- Rewrite `polarInvFourier` via `polarInvFourier_density_prod` + `integral_prod_symm` + `hH0_arch` + `ibp_latitude_4`
    obtain ⟨hF_int, hF_eq⟩ := polarInvFourier_density_prod χ hχ_smooth hχ_supp hχ_pos P a b
      hb_cd.continuous (y₀ + s • (ν : Space 3))
    rw [hF_eq, integral_prod_symm _ hF_int]
    let T_pole : ℤ → ℕ → ℂ := fun sgn j =>
      a * ((P.2 : ℝ) : ℂ) * (-1 : ℂ) ^ j * ((2 * (Real.pi : ℂ) * Complex.I * (s : ℂ))⁻¹) ^ (j + 1) *
        (∫ ρ : ℝ, ePhase (((sgn : ℝ) * s - P.2) * ρ) *
          (((ρ : ℂ)⁻¹) ^ j * χ ρ * (D_lat_3^[j] H0) ρ (sgn : ℝ) 0))
    let T_rem4 : ℂ :=
      a * ((P.2 : ℝ) : ℂ) * ((2 * (Real.pi : ℂ) * Complex.I * (s : ℂ))⁻¹) ^ 4 *
        (∫ ρ : ℝ, ((ρ : ℂ)⁻¹) ^ 3 * χ ρ * ePhase (-(P.2 * ρ)) *
          ∫ u in (-1 : ℝ)..1, ePhase (s * ρ * u) * (D_lat_3^[4] H0) ρ u (Real.sqrt (1 - u ^ 2)))
    have hF_split :
        a * ((P.2 : ℝ) : ℂ) *
          (∫ ρ : ℝ, ∫ ω_sph : Metric.sphere (0 : Space 3) 1,
            (if ρ ≤ 0 then 0 else ((ρ : ℝ) : ℂ) * χ ρ * ePhase (-(P.2 * ρ)) *
              ePhase (ρ * inner ℝ (y₀ + s • (ν : Space 3) - P.1) (ω_sph : Space 3)) * b (ω_sph : Space 3))
            ∂(volume : Measure (Space 3)).toSphere) =
        (T_pole 1 0 - T_pole (-1) 0) +
        ((T_pole 1 1 - T_pole (-1) 1) + (T_pole 1 2 - T_pole (-1) 2) + (T_pole 1 3 - T_pole (-1) 3)) +
        T_rem4 := by
      have hint_pole : ∀ (sgn : ℤ) (j : ℕ),
          ContDiff ℝ (∞ : WithTop ℕ∞) (uncurry3 (D_lat_3^[j] H0)) →
          Integrable (fun ρ : ℝ => ePhase (((sgn : ℝ) * s - P.2) * ρ) *
            (((ρ : ℂ)⁻¹) ^ j * χ ρ * (D_lat_3^[j] H0) ρ (sgn : ℝ) 0)) volume := by
        intro sgn j hcd
        let g : ℝ → ℂ := fun ρ => ePhase (((sgn : ℝ) * s - P.2) * ρ) *
          (((ρ : ℂ)⁻¹) ^ j * χ ρ * (D_lat_3^[j] H0) ρ (sgn : ℝ) 0)
        have hg_cont : Continuous g := by
          refine continuous_iff_continuousAt.2 fun ρ => ?_
          by_cases hρ : ρ < c₀
          · have hEq : g =ᶠ[nhds ρ] (fun _ => (0 : ℂ)) := by
              filter_upwards [(isOpen_lt continuous_id continuous_const).mem_nhds hρ] with r hr
              simp [g, hχ_zero r (fun h => not_lt_of_ge h.1 hr)]
            exact continuousAt_const.congr hEq.symm
          · push Not at hρ
            have h1 : ContinuousAt (fun r : ℝ => ePhase (((sgn : ℝ) * s - P.2) * r)) ρ :=
              (continuous_ePhase.comp (continuous_const.mul continuous_id)).continuousAt
            have h2 : ContinuousAt (fun r : ℝ => ((r : ℂ)⁻¹) ^ j) ρ :=
              ((Complex.continuous_ofReal.continuousAt.inv₀ (Complex.ofReal_ne_zero.2 (by linarith))).pow j)
            have h3 : ContinuousAt χ ρ := hχ_smooth.continuous.continuousAt
            have h4 : ContinuousAt (fun r : ℝ => (D_lat_3^[j] H0) r (sgn : ℝ) 0) ρ :=
              (continuous_uncurry3_rho hcd (sgn : ℝ) 0).continuousAt
            exact h1.mul ((h2.mul h3).mul h4)
        have hg_supp : HasCompactSupport g :=
          HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := c₀) (b := C₀)) fun ρ hρ => by
            simp only [Function.mem_support, ne_eq, g] at hρ
            by_contra hnot; exact hρ (by simp [hχ_zero ρ hnot])
        exact hg_cont.integrable_of_hasCompactSupport hg_supp
      have hint_rem4 : Integrable (fun ρ : ℝ => ((ρ : ℂ)⁻¹) ^ 3 * χ ρ * ePhase (-(P.2 * ρ)) *
          ∫ u in (-1 : ℝ)..1, ePhase (s * ρ * u) * (D_lat_3^[4] H0) ρ u (Real.sqrt (1 - u ^ 2))) volume := by
        let g : ℝ → ℂ := fun ρ => ((ρ : ℂ)⁻¹) ^ 3 * χ ρ * ePhase (-(P.2 * ρ)) *
          ∫ u in (-1 : ℝ)..1, ePhase (s * ρ * u) * (D_lat_3^[4] H0) ρ u (Real.sqrt (1 - u ^ 2))
        have hcont_inner : Continuous (fun ρ : ℝ =>
            ∫ u in (-1 : ℝ)..1, ePhase (s * ρ * u) * (D_lat_3^[4] H0) ρ u (Real.sqrt (1 - u ^ 2))) := by
          have hjoint : Continuous (fun p : ℝ × ℝ =>
              ePhase (s * p.1 * p.2) * (D_lat_3^[4] H0) p.1 p.2 (Real.sqrt (1 - p.2 ^ 2))) :=
            (continuous_ePhase.comp ((continuous_const.mul continuous_fst).mul continuous_snd)).mul
              (continuous_uncurry3_lat hD4.1)
          exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hjoint (-1) 1
        have hg_cont : Continuous g := by
          refine continuous_iff_continuousAt.2 fun ρ => ?_
          by_cases hρ : ρ < c₀
          · have hEq : g =ᶠ[nhds ρ] (fun _ => (0 : ℂ)) := by
              filter_upwards [(isOpen_lt continuous_id continuous_const).mem_nhds hρ] with r hr
              simp [g, hχ_zero r (fun h => not_lt_of_ge h.1 hr)]
            exact continuousAt_const.congr hEq.symm
          · push Not at hρ
            have h1 : ContinuousAt (fun r : ℝ => ((r : ℂ)⁻¹) ^ 3) ρ :=
              ((Complex.continuous_ofReal.continuousAt.inv₀ (Complex.ofReal_ne_zero.2 (by linarith))).pow 3)
            exact ((h1.mul hχ_smooth.continuous.continuousAt).mul
              (continuous_ePhase.comp (continuous_const.mul continuous_id).neg).continuousAt).mul
              hcont_inner.continuousAt
        have hg_supp : HasCompactSupport g :=
          HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := c₀) (b := C₀)) fun ρ hρ => by
            simp only [Function.mem_support, ne_eq, g] at hρ
            by_contra hnot; exact hρ (by simp [hχ_zero ρ hnot])
        exact hg_cont.integrable_of_hasCompactSupport hg_supp
      have hpt_rho : ∀ ρ : ℝ,
          a * ((P.2 : ℝ) : ℂ) *
            (∫ ω_sph : Metric.sphere (0 : Space 3) 1,
              (if ρ ≤ 0 then 0 else ((ρ : ℝ) : ℂ) * χ ρ * ePhase (-(P.2 * ρ)) *
                ePhase (ρ * inner ℝ (y₀ + s • (ν : Space 3) - P.1) (ω_sph : Space 3)) * b (ω_sph : Space 3))
              ∂(volume : Measure (Space 3)).toSphere) =
          (∑ j ∈ Finset.range 4,
            (a * ((P.2 : ℝ) : ℂ) * (-1 : ℂ) ^ j * ((2 * (Real.pi : ℂ) * Complex.I * (s : ℂ))⁻¹) ^ (j + 1) *
              (ePhase ((1 * s - P.2) * ρ) * (((ρ : ℂ)⁻¹) ^ j * χ ρ * (D_lat_3^[j] H0) ρ 1 0) -
               ePhase (((-1 : ℝ) * s - P.2) * ρ) * (((ρ : ℂ)⁻¹) ^ j * χ ρ * (D_lat_3^[j] H0) ρ (-1) 0)))) +
          a * ((P.2 : ℝ) : ℂ) * ((2 * (Real.pi : ℂ) * Complex.I * (s : ℂ))⁻¹) ^ 4 *
            (((ρ : ℂ)⁻¹) ^ 3 * χ ρ * ePhase (-(P.2 * ρ)) *
              ∫ u in (-1 : ℝ)..1, ePhase (s * ρ * u) * (D_lat_3^[4] H0) ρ u (Real.sqrt (1 - u ^ 2))) := by
        intro ρ
        by_cases hρ_mem : ρ ∈ Icc c₀ C₀
        · have hρ_pos : 0 < ρ := lt_of_lt_of_le hc₀ hρ_mem.1
          have hsρ_ne : s * ρ ≠ 0 := (mul_pos hs_pos hρ_pos).ne'
          have hρc_ne : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hρ_pos.ne'
          have hpull : (∫ ω_sph : Metric.sphere (0 : Space 3) 1,
              (if ρ ≤ 0 then 0 else ((ρ : ℝ) : ℂ) * χ ρ * ePhase (-(P.2 * ρ)) *
                ePhase (ρ * inner ℝ (y₀ + s • (ν : Space 3) - P.1) (ω_sph : Space 3)) * b (ω_sph : Space 3))
              ∂(volume : Measure (Space 3)).toSphere) =
            (ρ : ℂ) * χ ρ * ePhase (-(P.2 * ρ)) *
              ∫ ω_sph : Metric.sphere (0 : Space 3) 1,
                ePhase (s * ρ * inner ℝ (ν : Space 3) (ω_sph : Space 3)) *
                  ePhase (ρ * inner ℝ d_vec (ω_sph : Space 3)) * B_ext (ω_sph : Space 3)
                ∂(volume : Measure (Space 3)).toSphere := by
            rw [← integral_const_mul]
            refine integral_congr_ae (Filter.Eventually.of_forall fun ω_sph => ?_)
            simp only [not_le.2 hρ_pos, ↓reduceIte]
            have hB_eq : B_ext (ω_sph : Space 3) = b (ω_sph : Space 3) :=
              sphereExtend_on_sphere b (by simp [unitSphere])
            have hvec : y₀ + s • (ν : Space 3) - P.1 = d_vec + s • (ν : Space 3) := by dsimp [d_vec]; abel
            rw [hB_eq, hvec, inner_add_left, real_inner_smul_left, mul_add, ePhase_add]
            have hmul_s : ρ * (s * inner ℝ (ν : Space 3) (ω_sph : Space 3)) =
                s * ρ * inner ℝ (ν : Space 3) (ω_sph : Space 3) := by ring
            rw [hmul_s]; ring
          rw [hpull, hH0_arch ρ hρ_mem]
          have hH0_cd : ContDiff ℝ (∞ : WithTop ℕ∞) (fun p : ℝ × ℝ => H0 ρ p.1 p.2) :=
            contDiff_uncurry3_uv hH0_box.1 ρ
          have hH1_cd : ContDiff ℝ (∞ : WithTop ℕ∞) (fun p : ℝ × ℝ => D_lat (H0 ρ) p.1 p.2) := by
            have heq : (fun p : ℝ × ℝ => D_lat (H0 ρ) p.1 p.2) = fun p => (D_lat_3^[1] H0) ρ p.1 p.2 := by
              ext p; exact (D_lat_3_eq_D_lat H0 ρ p.1 p.2).symm
            rw [heq]; exact contDiff_uncurry3_uv hD1.1 ρ
          have hH2_cd : ContDiff ℝ (∞ : WithTop ℕ∞) (fun p : ℝ × ℝ => D_lat^[2] (H0 ρ) p.1 p.2) := by
            have heq : (fun p : ℝ × ℝ => D_lat^[2] (H0 ρ) p.1 p.2) = fun p => (D_lat_3^[2] H0) ρ p.1 p.2 := by
              ext p; exact congr_fun (congr_fun (D_lat_3_iter_eq 2 H0 ρ).symm p.1) p.2
            rw [heq]; exact contDiff_uncurry3_uv hD2.1 ρ
          have hH3_cd : ContDiff ℝ (∞ : WithTop ℕ∞) (fun p : ℝ × ℝ => D_lat^[3] (H0 ρ) p.1 p.2) := by
            have heq : (fun p : ℝ × ℝ => D_lat^[3] (H0 ρ) p.1 p.2) = fun p => (D_lat_3^[3] H0) ρ p.1 p.2 := by
              ext p; exact congr_fun (congr_fun (D_lat_3_iter_eq 3 H0 ρ).symm p.1) p.2
            rw [heq]; exact contDiff_uncurry3_uv hD3.1 ρ
          have hH4_cont : Continuous (fun p : ℝ × ℝ => D_lat^[4] (H0 ρ) p.1 p.2) := by
            have heq : (fun p : ℝ × ℝ => D_lat^[4] (H0 ρ) p.1 p.2) = fun p => (D_lat_3^[4] H0) ρ p.1 p.2 := by
              ext p; exact congr_fun (congr_fun (D_lat_3_iter_eq 4 H0 ρ).symm p.1) p.2
            rw [heq]; exact (contDiff_uncurry3_uv hD4.1 ρ).continuous
          have hibp4 := ibp_latitude_4 hsρ_ne hH0_cd hH1_cd hH2_cd hH3_cd hH4_cont (hH0_even ρ)
          rw [hibp4]
          have hD_rew : ∀ j : ℕ, ∀ u v : ℝ, D_lat^[j] (H0 ρ) u v = (D_lat_3^[j] H0) ρ u v := fun j u v =>
            congr_fun (congr_fun (D_lat_3_iter_eq j H0 ρ).symm u) v
          simp_rw [hD_rew]
          have hc_inv : (2 * (Real.pi : ℂ) * Complex.I * ((s * ρ : ℝ) : ℂ))⁻¹ =
              (2 * (Real.pi : ℂ) * Complex.I * (s : ℂ))⁻¹ * (ρ : ℂ)⁻¹ := by
            push_cast; rw [← mul_assoc, mul_inv]
          have hph_p : ePhase (-(P.2 * ρ)) * ePhase (s * ρ) = ePhase ((1 * s - P.2) * ρ) := by
            rw [← ePhase_add]; congr 1; ring
          have hph_m : ePhase (-(P.2 * ρ)) * ePhase (-(s * ρ)) = ePhase (((-1 : ℝ) * s - P.2) * ρ) := by
            rw [← ePhase_add]; congr 1; ring
          have hρ_pow : ∀ j : ℕ, (ρ : ℂ) * ((ρ : ℂ)⁻¹) ^ (j + 1) = ((ρ : ℂ)⁻¹) ^ j := fun j => by
            rw [pow_succ', ← mul_assoc, mul_inv_cancel₀ hρc_ne, one_mul]
          rw [hc_inv, mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
          congr 1
          · refine Finset.sum_congr rfl fun j _ => ?_
            rw [mul_pow, mul_sub]
            have h1 : (ρ : ℂ) * χ ρ * ePhase (-(P.2 * ρ)) *
                ((-1 : ℂ) ^ j * ((2 * (Real.pi : ℂ) * Complex.I * (s : ℂ))⁻¹ ^ (j + 1) * (ρ : ℂ)⁻¹ ^ (j + 1)) *
                  (ePhase (s * ρ) * (D_lat_3^[j] H0) ρ 1 0)) =
                (-1 : ℂ) ^ j * (2 * (Real.pi : ℂ) * Complex.I * (s : ℂ))⁻¹ ^ (j + 1) *
                  (ePhase ((1 * s - P.2) * ρ) * ((ρ : ℂ)⁻¹ ^ j * χ ρ * (D_lat_3^[j] H0) ρ 1 0)) := by
              calc _ = (-1 : ℂ) ^ j * (2 * (Real.pi : ℂ) * Complex.I * (s : ℂ))⁻¹ ^ (j + 1) *
                    ((ePhase (-(P.2 * ρ)) * ePhase (s * ρ)) *
                      (((ρ : ℂ) * (ρ : ℂ)⁻¹ ^ (j + 1)) * χ ρ * (D_lat_3^[j] H0) ρ 1 0)) := by ring
                _ = _ := by rw [hph_p, hρ_pow j]
            have h2 : (ρ : ℂ) * χ ρ * ePhase (-(P.2 * ρ)) *
                ((-1 : ℂ) ^ j * ((2 * (Real.pi : ℂ) * Complex.I * (s : ℂ))⁻¹ ^ (j + 1) * (ρ : ℂ)⁻¹ ^ (j + 1)) *
                  (ePhase (-(s * ρ)) * (D_lat_3^[j] H0) ρ (-1) 0)) =
                (-1 : ℂ) ^ j * (2 * (Real.pi : ℂ) * Complex.I * (s : ℂ))⁻¹ ^ (j + 1) *
                  (ePhase (((-1 : ℝ) * s - P.2) * ρ) * ((ρ : ℂ)⁻¹ ^ j * χ ρ * (D_lat_3^[j] H0) ρ (-1) 0)) := by
              calc _ = (-1 : ℂ) ^ j * (2 * (Real.pi : ℂ) * Complex.I * (s : ℂ))⁻¹ ^ (j + 1) *
                    ((ePhase (-(P.2 * ρ)) * ePhase (-(s * ρ))) *
                      (((ρ : ℂ) * (ρ : ℂ)⁻¹ ^ (j + 1)) * χ ρ * (D_lat_3^[j] H0) ρ (-1) 0)) := by ring
                _ = _ := by rw [hph_m, hρ_pow j]
            calc
              a * (P.2 : ℂ) * ((ρ : ℂ) * χ ρ * ePhase (-(P.2 * ρ)) *
                  ((-1 : ℂ) ^ j * ((2 * (Real.pi : ℂ) * Complex.I * (s : ℂ))⁻¹ ^ (j + 1) * (ρ : ℂ)⁻¹ ^ (j + 1)) *
                    (ePhase (s * ρ) * (D_lat_3^[j] H0) ρ 1 0) -
                   (-1 : ℂ) ^ j * ((2 * (Real.pi : ℂ) * Complex.I * (s : ℂ))⁻¹ ^ (j + 1) * (ρ : ℂ)⁻¹ ^ (j + 1)) *
                    (ePhase (-(s * ρ)) * (D_lat_3^[j] H0) ρ (-1) 0)))
                = a * (P.2 : ℂ) * (
                    (ρ : ℂ) * χ ρ * ePhase (-(P.2 * ρ)) *
                      ((-1 : ℂ) ^ j * ((2 * (Real.pi : ℂ) * Complex.I * (s : ℂ))⁻¹ ^ (j + 1) * (ρ : ℂ)⁻¹ ^ (j + 1)) *
                        (ePhase (s * ρ) * (D_lat_3^[j] H0) ρ 1 0)) -
                    (ρ : ℂ) * χ ρ * ePhase (-(P.2 * ρ)) *
                      ((-1 : ℂ) ^ j * ((2 * (Real.pi : ℂ) * Complex.I * (s : ℂ))⁻¹ ^ (j + 1) * (ρ : ℂ)⁻¹ ^ (j + 1)) *
                        (ePhase (-(s * ρ)) * (D_lat_3^[j] H0) ρ (-1) 0))) := by ring
              _ = _ := by rw [h1, h2]; ring
          · rw [mul_pow]
            calc
              a * (P.2 : ℂ) * ((ρ : ℂ) * χ ρ * ePhase (-(P.2 * ρ)) *
                  ((2 * (Real.pi : ℂ) * Complex.I * (s : ℂ))⁻¹ ^ 4 * (ρ : ℂ)⁻¹ ^ 4 *
                    ∫ u in (-1 : ℝ)..1, ePhase (s * ρ * u) * (D_lat_3^[4] H0) ρ u (Real.sqrt (1 - u ^ 2))))
                = a * (P.2 : ℂ) * (2 * (Real.pi : ℂ) * Complex.I * (s : ℂ))⁻¹ ^ 4 *
                    ((((ρ : ℂ) * (ρ : ℂ)⁻¹ ^ 4) * χ ρ * ePhase (-(P.2 * ρ))) *
                      ∫ u in (-1 : ℝ)..1, ePhase (s * ρ * u) * (D_lat_3^[4] H0) ρ u (Real.sqrt (1 - u ^ 2))) := by ring
              _ = _ := by rw [hρ_pow 3]
        · simp [hχ_zero ρ hρ_mem]
      rw [← integral_const_mul]
      simp_rw [hpt_rho]
      have hint_j : ∀ j ∈ Finset.range 4, Integrable (fun ρ : ℝ =>
          a * ((P.2 : ℝ) : ℂ) * (-1 : ℂ) ^ j * ((2 * (Real.pi : ℂ) * Complex.I * (s : ℂ))⁻¹) ^ (j + 1) *
            (ePhase ((1 * s - P.2) * ρ) * (((ρ : ℂ)⁻¹) ^ j * χ ρ * (D_lat_3^[j] H0) ρ 1 0) -
             ePhase (((-1 : ℝ) * s - P.2) * ρ) * (((ρ : ℂ)⁻¹) ^ j * χ ρ * (D_lat_3^[j] H0) ρ (-1) 0))) volume := by
        intro j hj
        have hj4 : j < 4 := Finset.mem_range.1 hj
        have hcd : ContDiff ℝ (∞ : WithTop ℕ∞) (uncurry3 (D_lat_3^[j] H0)) := by
          interval_cases j
          · exact hH0_box.1
          · exact hD1.1
          · exact hD2.1
          · exact hD3.1
        have hp := hint_pole 1 j hcd
        have hm := hint_pole (-1) j hcd
        simp only [Int.cast_one, Int.cast_neg] at hp hm
        exact (hp.sub hm).const_mul _
      let term : ℕ → ℝ → ℂ := fun j ρ =>
        a * ((P.2 : ℝ) : ℂ) * (-1 : ℂ) ^ j * ((2 * (Real.pi : ℂ) * Complex.I * (s : ℂ))⁻¹) ^ (j + 1) *
          (ePhase ((1 * s - P.2) * ρ) * (((ρ : ℂ)⁻¹) ^ j * χ ρ * (D_lat_3^[j] H0) ρ 1 0) -
           ePhase (((-1 : ℝ) * s - P.2) * ρ) * (((ρ : ℂ)⁻¹) ^ j * χ ρ * (D_lat_3^[j] H0) ρ (-1) 0))
      have hterm_int : ∀ j < 4, Integrable (term j) volume := fun j hj =>
        hint_j j (Finset.mem_range.2 hj)
      have hsum_eq : (fun ρ : ℝ => ∑ j ∈ Finset.range 4, term j ρ) =
          fun ρ => ((term 0 ρ + term 1 ρ) + term 2 ρ) + term 3 ρ := by
        ext ρ; simp [Finset.sum_range_succ]
      have hint_sum : Integrable (fun ρ : ℝ => ∑ j ∈ Finset.range 4, term j ρ) volume := by
        rw [hsum_eq]
        exact (((hterm_int 0 (by omega)).add (hterm_int 1 (by omega))).add
          (hterm_int 2 (by omega))).add (hterm_int 3 (by omega))
      change (∫ ρ : ℝ, ((∑ j ∈ Finset.range 4, term j ρ) +
          a * ((P.2 : ℝ) : ℂ) * ((2 * (Real.pi : ℂ) * Complex.I * (s : ℂ))⁻¹) ^ 4 *
            (((ρ : ℂ)⁻¹) ^ 3 * χ ρ * ePhase (-(P.2 * ρ)) *
              ∫ u in (-1 : ℝ)..1, ePhase (s * ρ * u) * (D_lat_3^[4] H0) ρ u (Real.sqrt (1 - u ^ 2))))) = _
      have hint_add : ∀ (f g : ℝ → ℂ), Integrable f volume → Integrable g volume →
          (∫ ρ : ℝ, (f ρ + g ρ)) = (∫ ρ : ℝ, f ρ) + (∫ ρ : ℝ, g ρ) :=
        fun f g hf hg => integral_add hf hg
      have hterm01 : Integrable (fun ρ : ℝ => term 0 ρ + term 1 ρ) volume :=
        (hterm_int 0 (by omega)).add (hterm_int 1 (by omega))
      have hterm012 : Integrable (fun ρ : ℝ => (term 0 ρ + term 1 ρ) + term 2 ρ) volume :=
        hterm01.add (hterm_int 2 (by omega))
      rw [integral_add hint_sum (hint_rem4.const_mul _), integral_const_mul, hsum_eq,
        hint_add _ _ hterm012 (hterm_int 3 (by omega)),
        hint_add _ _ hterm01 (hterm_int 2 (by omega)),
        hint_add _ _ (hterm_int 0 (by omega)) (hterm_int 1 (by omega))]
      have hsplit_term : ∀ j : ℕ, ContDiff ℝ (∞ : WithTop ℕ∞) (uncurry3 (D_lat_3^[j] H0)) →
          (∫ ρ : ℝ, term j ρ) = T_pole 1 j - T_pole (-1) j := by
        intro j hcd
        have hp := hint_pole 1 j hcd
        have hm := hint_pole (-1) j hcd
        simp only [Int.cast_one, Int.cast_neg] at hp hm
        dsimp only [term]
        rw [integral_const_mul, integral_sub hp hm, mul_sub]
        simp [T_pole]
      rw [hsplit_term 0 hH0_box.1, hsplit_term 1 hD1.1, hsplit_term 2 hD2.1, hsplit_term 3 hD3.1]
      dsimp only [T_rem4]
      ring
    rw [hF_split]
    have hT_p0 : T_pole 1 0 = (-Complex.I) * ((2 * L / s : ℝ) : ℂ) *
        (((P.2 / (2 * L) : ℝ) : ℂ) * a * b (ν : Space 3) *
          φ (s + inner ℝ y₀ (ν : Space 3) - piProj (ν : Space 3) P)) := by
      dsimp [T_pole]
      simp only [pow_zero, mul_one, one_mul, pow_one, Int.cast_one]
      have hB_eq : B_ext (ν : Space 3) = b (ν : Space 3) :=
        sphereExtend_on_sphere b (by simp [unitSphere])
      have hrew : (∫ ρ : ℝ, ePhase ((s - P.2) * ρ) * (χ ρ * H0 ρ 1 0)) =
          ((2 * Real.pi : ℝ) : ℂ) * b (ν : Space 3) *
            φ (s + inner ℝ y₀ (ν : Space 3) - piProj (ν : Space 3) P) := by
        rw [← fourierInv_chi_eq_phi χ hχ_smooth hχ_supp φ hφ_ft, ← integral_const_mul]
        refine integral_congr_ae (Filter.Eventually.of_forall fun ρ => ?_)
        dsimp only
        rw [hH0_north ρ, hB_eq]
        have hph : ePhase ((s - P.2) * ρ) * ePhase (ρ * inner ℝ d_vec (ν : Space 3)) =
            ePhase ((s + inner ℝ y₀ (ν : Space 3) - piProj (ν : Space 3) P) * ρ) := by
          rw [← ePhase_add]
          congr 1
          dsimp [d_vec, piProj]; rw [inner_sub_left]; ring
        calc
          ePhase ((s - P.2) * ρ) * (χ ρ * (((2 * Real.pi : ℝ) : ℂ) * ePhase (ρ * inner ℝ d_vec (ν : Space 3)) * b (ν : Space 3)))
            = ((2 * Real.pi : ℝ) : ℂ) * b (ν : Space 3) * (χ ρ * (ePhase ((s - P.2) * ρ) * ePhase (ρ * inner ℝ d_vec (ν : Space 3)))) := by ring
          _ = _ := by rw [hph]
      rw [hrew]
      have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
      have hs_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs_pos.ne'
      have hL_ne : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hL_pos.ne'
      push_cast
      field_simp [hpi_ne, hs_ne, hL_ne, Complex.I_ne_zero]
      rw [Complex.I_sq]
      ring
    have hT_m0 : T_pole (-1) 0 = (-Complex.I) * ((P.2 / s : ℝ) : ℂ) * a * b (-(ν : Space 3)) *
        φ (-s - inner ℝ d_vec (ν : Space 3) - P.2) := by
      dsimp [T_pole]
      simp only [pow_zero, mul_one, one_mul, pow_one, Int.cast_neg, Int.cast_one]
      have hneg_sph : -(ν : Space 3) ∈ unitSphere 3 := by
        simp [unitSphere, hν_norm]
      have hB_eq : B_ext (-(ν : Space 3)) = b (-(ν : Space 3)) := sphereExtend_on_sphere b hneg_sph
      have hrew : (∫ ρ : ℝ, ePhase (((-1 : ℝ) * s - P.2) * ρ) * (χ ρ * H0 ρ (-1) 0)) =
          ((2 * Real.pi : ℝ) : ℂ) * b (-(ν : Space 3)) * φ (-s - inner ℝ d_vec (ν : Space 3) - P.2) := by
        rw [← fourierInv_chi_eq_phi χ hχ_smooth hχ_supp φ hφ_ft, ← integral_const_mul]
        refine integral_congr_ae (Filter.Eventually.of_forall fun ρ => ?_)
        dsimp only
        rw [hH0_south ρ, hB_eq]
        have hph : ePhase (((-1 : ℝ) * s - P.2) * ρ) * ePhase (-(ρ * inner ℝ d_vec (ν : Space 3))) =
            ePhase ((-s - inner ℝ d_vec (ν : Space 3) - P.2) * ρ) := by
          rw [← ePhase_add]; congr 1; ring
        calc
          ePhase (((-1 : ℝ) * s - P.2) * ρ) *
              (χ ρ * (((2 * Real.pi : ℝ) : ℂ) * ePhase (-(ρ * inner ℝ d_vec (ν : Space 3))) * b (-(ν : Space 3))))
            = ((2 * Real.pi : ℝ) : ℂ) * b (-(ν : Space 3)) *
                (χ ρ * (ePhase (((-1 : ℝ) * s - P.2) * ρ) * ePhase (-(ρ * inner ℝ d_vec (ν : Space 3))))) := by ring
          _ = _ := by rw [hph]
      rw [hrew]
      have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
      have hs_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs_pos.ne'
      push_cast
      field_simp [hpi_ne, hs_ne, Complex.I_ne_zero]
      rw [Complex.I_sq]
      ring
    have hnorm_p0_tail : ‖T_pole 1 0 - (if s ≤ 4 * L then T_pole 1 0 else 0)‖ ≤
        2 * (256 * C_φ) * L * s ^ (-5 : ℤ) := by
      by_cases hs4 : s ≤ 4 * L
      · simp only [hs4, ↓reduceIte, sub_self, norm_zero]; positivity
      · push Not at hs4
        simp only [not_le.2 hs4, ↓reduceIte, sub_zero]
        rw [hT_p0]
        have harg_ge : s / 4 ≤ |s + inner ℝ y₀ (ν : Space 3) - piProj (ν : Space 3) P| := by
          have hinn : |inner ℝ d_vec (ν : Space 3)| ≤ 2 * Z := by
            calc |inner ℝ d_vec (ν : Space 3)| ≤ ‖d_vec‖ * ‖(ν : Space 3)‖ := abs_real_inner_le_norm _ _
              _ = ‖d_vec‖ := by rw [hν_norm, mul_one]
              _ ≤ 2 * Z := hd_vec
          have harg_eq : s + inner ℝ y₀ (ν : Space 3) - piProj (ν : Space 3) P =
              s - P.2 + inner ℝ d_vec (ν : Space 3) := by
            dsimp [d_vec, piProj]; rw [inner_sub_left]; ring
          rw [harg_eq]
          have hpos_arg : s / 4 ≤ s - P.2 + inner ℝ d_vec (ν : Space 3) := by
            have := (abs_le.1 hinn).1; linarith
          rw [abs_of_pos (by linarith)]; exact hpos_arg
        have hφ_bd : ‖φ (s + inner ℝ y₀ (ν : Space 3) - piProj (ν : Space 3) P)‖ ≤ 256 * C_φ * s ^ (-4 : ℤ) := by
          have h1 := hφ_dec (s + inner ℝ y₀ (ν : Space 3) - piProj (ν : Space 3) P)
          have hden : (s / 4) ^ 4 ≤ (1 + |s + inner ℝ y₀ (ν : Space 3) - piProj (ν : Space 3) P|) ^ 4 :=
            pow_le_pow_left₀ (by linarith) (by linarith) 4
          calc
            ‖φ _‖ ≤ C_φ / (1 + |s + inner ℝ y₀ (ν : Space 3) - piProj (ν : Space 3) P|) ^ 4 := h1
            _ ≤ C_φ / (s / 4) ^ 4 := div_le_div_of_nonneg_left hC_φ_pos.le (by positivity) hden
            _ = 256 * C_φ * s ^ (-4 : ℤ) := by
                rw [zpow_neg, show (4 : ℤ) = ((4 : ℕ) : ℤ) by rfl, zpow_natCast]
                field_simp [hs_pos.ne']; ring
        have hsimp : (-Complex.I) * ((2 * L / s : ℝ) : ℂ) *
            (((P.2 / (2 * L) : ℝ) : ℂ) * a * b (ν : Space 3) *
              φ (s + inner ℝ y₀ (ν : Space 3) - piProj (ν : Space 3) P)) =
            (-Complex.I) * ((P.2 / s : ℝ) : ℂ) * a * b (ν : Space 3) *
              φ (s + inner ℝ y₀ (ν : Space 3) - piProj (ν : Space 3) P) := by
          have hL_ne : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hL_pos.ne'
          push_cast; field_simp [hL_ne]
        rw [hsimp, norm_mul, norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos (div_pos (by linarith) hs_pos)]
        have hs5 : s⁻¹ * s ^ (-4 : ℤ) = s ^ (-5 : ℤ) := by
          rw [← zpow_neg_one, ← zpow_add₀ hs_pos.ne']; norm_num
        have hP2_s : P.2 / s ≤ 2 * L * s⁻¹ := by rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_right hP2L.le (by positivity)
        calc
          P.2 / s * ‖a‖ * ‖b (ν : Space 3)‖ * ‖φ _‖
            ≤ (2 * L * s⁻¹) * 1 * 1 * (256 * C_φ * s ^ (-4 : ℤ)) := by
              refine mul_le_mul (mul_le_mul (mul_le_mul hP2_s ha (norm_nonneg _) (by positivity))
                (hb1 _) (norm_nonneg _) (by positivity)) hφ_bd (norm_nonneg _) (by positivity)
          _ = 2 * (256 * C_φ) * L * (s⁻¹ * s ^ (-4 : ℤ)) := by ring
          _ = 2 * (256 * C_φ) * L * s ^ (-5 : ℤ) := by rw [hs5]
    have hnorm_m0 : ‖T_pole (-1) 0‖ ≤ 2 * C_φ * L * s ^ (-5 : ℤ) := by
      rw [hT_m0, norm_mul, norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (div_pos (by linarith) hs_pos)]
      have harg_ge : s ≤ |-s - inner ℝ d_vec (ν : Space 3) - P.2| := by
        have hinn : |inner ℝ d_vec (ν : Space 3)| ≤ 2 * Z := by
          calc |inner ℝ d_vec (ν : Space 3)| ≤ ‖d_vec‖ * ‖(ν : Space 3)‖ := abs_real_inner_le_norm _ _
            _ = ‖d_vec‖ := by rw [hν_norm, mul_one]
            _ ≤ 2 * Z := hd_vec
        have hneg : -s - inner ℝ d_vec (ν : Space 3) - P.2 ≤ -s := by
          have := (abs_le.1 hinn).1; linarith
        rw [abs_of_neg (by linarith)]; linarith
      have hφ_bd : ‖φ (-s - inner ℝ d_vec (ν : Space 3) - P.2)‖ ≤ C_φ * s ^ (-4 : ℤ) := by
        have h1 := hφ_dec (-s - inner ℝ d_vec (ν : Space 3) - P.2)
        have hden : s ^ 4 ≤ (1 + |-s - inner ℝ d_vec (ν : Space 3) - P.2|) ^ 4 :=
          pow_le_pow_left₀ hs_pos.le (by linarith) 4
        calc
          ‖φ _‖ ≤ C_φ / (1 + |-s - inner ℝ d_vec (ν : Space 3) - P.2|) ^ 4 := h1
          _ ≤ C_φ / s ^ 4 := div_le_div_of_nonneg_left hC_φ_pos.le (by positivity) hden
          _ = C_φ * s ^ (-4 : ℤ) := by
              rw [zpow_neg, show (4 : ℤ) = ((4 : ℕ) : ℤ) by rfl, zpow_natCast, div_eq_mul_inv]
      have hs5 : s⁻¹ * s ^ (-4 : ℤ) = s ^ (-5 : ℤ) := by
        rw [← zpow_neg_one, ← zpow_add₀ hs_pos.ne']; norm_num
      have hP2_s : P.2 / s ≤ 2 * L * s⁻¹ := by rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_right hP2L.le (by positivity)
      calc
        P.2 / s * ‖a‖ * ‖b (-(ν : Space 3))‖ * ‖φ _‖
          ≤ (2 * L * s⁻¹) * 1 * 1 * (C_φ * s ^ (-4 : ℤ)) := by
            refine mul_le_mul (mul_le_mul (mul_le_mul hP2_s ha (norm_nonneg _) (by positivity))
              (hb1 _) (norm_nonneg _) (by positivity)) hφ_bd (norm_nonneg _) (by positivity)
        _ = 2 * C_φ * L * (s⁻¹ * s ^ (-4 : ℤ)) := by ring
        _ = 2 * C_φ * L * s ^ (-5 : ℤ) := by rw [hs5]
    have hnorm_Tj : ∀ (j : ℕ) (C_χj M_j : ℝ) (sgn : ℤ),
        1 ≤ j → j ≤ 3 → (sgn = 1 ∨ sgn = -1) → 0 < C_χj → 0 ≤ M_j →
        HasBoxDerivBounds 2 (M_j * (D + Z) ^ (2 * j)) (D + Z) c₀ C₀ (D_lat_3^[j] H0) →
        (∀ (g : ℝ → ℂ) (M_g A t : ℝ), 0 ≤ M_g → 1 ≤ A → ContDiff ℝ (∞ : WithTop ℕ∞) g →
          (∀ m ≤ 2, ∀ ρ ∈ Icc c₀ C₀, ‖iteratedDeriv m g ρ‖ ≤ M_g * A ^ m) →
          ‖∫ ρ : ℝ, ePhase (t * ρ) * (((ρ : ℂ)⁻¹) ^ j * χ ρ * g ρ)‖ ≤
            C_χj * M_g * A ^ 2 / (1 + |t|) ^ 2) →
        ‖T_pole sgn j‖ ≤ 2 * C_χj * M_j * L * (D + Z) ^ 8 * s ^ (-2 : ℤ) *
          (1 + |(sgn : ℝ) * s - P.2|) ^ (-2 : ℤ) := by
      intro j C_χj M_j sgn hj1 hj3 hsgn hCχj hMj hDj hibp_j
      dsimp [T_pole]
      rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, mul_one,
        norm_pow, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
      have hcn : ‖2 * (Real.pi : ℂ) * Complex.I * (s : ℂ)‖ = 2 * Real.pi * s := by
        simp [Complex.norm_real, abs_of_pos Real.pi_pos, abs_of_pos hs_pos]
      rw [hcn]
      have h2pi_s : ((2 * Real.pi * s)⁻¹) ^ (j + 1) ≤ s ^ (-2 : ℤ) := by
        have h1 : 1 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
        have hs1 : 1 ≤ s := by linarith
        have hpow : s ^ 2 ≤ (2 * Real.pi * s) ^ (j + 1) := by
          calc s ^ 2 ≤ s ^ (j + 1) := pow_le_pow_right₀ hs1 (by omega)
            _ ≤ (2 * Real.pi * s) ^ (j + 1) := pow_le_pow_left₀ hs_pos.le (by nlinarith) (j + 1)
        rw [inv_pow, zpow_neg, show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, zpow_natCast]
        exact inv_anti₀ (by positivity) hpow
      have hsgn_mem : (sgn : ℝ) ∈ Icc (-1 : ℝ) 1 := by
        rcases hsgn with rfl | rfl <;> norm_num
      have hg_cd : ContDiff ℝ (∞ : WithTop ℕ∞) (fun ρ : ℝ => (D_lat_3^[j] H0) ρ (sgn : ℝ) 0) :=
        hDj.1.comp (contDiff_id.prodMk (contDiff_const.prodMk contDiff_const))
      have hg_bd : ∀ m ≤ 2, ∀ ρ ∈ Icc c₀ C₀,
          ‖iteratedDeriv m (fun r => (D_lat_3^[j] H0) r (sgn : ℝ) 0) ρ‖ ≤
            (M_j * (D + Z) ^ (2 * j)) * (D + Z) ^ m := by
        intro m hm ρ hρ
        rw [← p0_iter_eq_iteratedDeriv]
        have h := hDj.2 m 0 0 (by omega) ρ hρ (sgn : ℝ) hsgn_mem 0 (by norm_num)
        simpa using h
      have hib := hibp_j (fun ρ => (D_lat_3^[j] H0) ρ (sgn : ℝ) 0)
        (M_j * (D + Z) ^ (2 * j)) (D + Z) ((sgn : ℝ) * s - P.2) (by positivity) hDZ_ge1 hg_cd hg_bd
      have hDZ8 : (D + Z) ^ (2 * j) * (D + Z) ^ 2 ≤ (D + Z) ^ 8 := by
        rw [← pow_add]; exact pow_le_pow_right₀ hDZ_ge1 (by omega)
      have hinv2 : ((1 + |(sgn : ℝ) * s - P.2|) ^ 2)⁻¹ = (1 + |(sgn : ℝ) * s - P.2|) ^ (-2 : ℤ) := by
        rw [zpow_neg, show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, zpow_natCast]
      have hib' : ‖∫ ρ : ℝ, ePhase (((sgn : ℝ) * s - P.2) * ρ) *
            (((ρ : ℂ)⁻¹) ^ j * χ ρ * (D_lat_3^[j] H0) ρ (sgn : ℝ) 0)‖ ≤
          C_χj * M_j * (D + Z) ^ 8 * (1 + |(sgn : ℝ) * s - P.2|) ^ (-2 : ℤ) := by
        rw [div_eq_mul_inv, hinv2] at hib
        calc _ ≤ C_χj * (M_j * (D + Z) ^ (2 * j)) * (D + Z) ^ 2 * (1 + |(sgn : ℝ) * s - P.2|) ^ (-2 : ℤ) := hib
          _ = C_χj * M_j * ((D + Z) ^ (2 * j) * (D + Z) ^ 2) * (1 + |(sgn : ℝ) * s - P.2|) ^ (-2 : ℤ) := by ring
          _ ≤ C_χj * M_j * (D + Z) ^ 8 * (1 + |(sgn : ℝ) * s - P.2|) ^ (-2 : ℤ) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hDZ8 (by positivity)) (by positivity)
      have haP : ‖a‖ * P.2 ≤ 2 * L := by
        calc ‖a‖ * P.2 ≤ 1 * (2 * L) := mul_le_mul ha hP2L.le (by linarith) zero_le_one
          _ = 2 * L := one_mul _
      calc
        ‖a‖ * P.2 * ((2 * Real.pi * s)⁻¹) ^ (j + 1) * ‖∫ ρ : ℝ, _‖
          ≤ (2 * L) * s ^ (-2 : ℤ) * (C_χj * M_j * (D + Z) ^ 8 * (1 + |(sgn : ℝ) * s - P.2|) ^ (-2 : ℤ)) :=
            mul_le_mul (mul_le_mul haP h2pi_s (by positivity) (by positivity)) hib' (norm_nonneg _) (by positivity)
        _ = 2 * C_χj * M_j * L * (D + Z) ^ 8 * s ^ (-2 : ℤ) * (1 + |(sgn : ℝ) * s - P.2|) ^ (-2 : ℤ) := by ring
    have hD1_2 : HasBoxDerivBounds 2 (M1 * (D + Z) ^ (2 * 1)) (D + Z) c₀ C₀ (D_lat_3^[1] H0) :=
      ⟨hD1.1, fun a b c habc => by simpa using hD1.2 a b c (by omega)⟩
    have hD2_2 : HasBoxDerivBounds 2 (M2 * (D + Z) ^ (2 * 2)) (D + Z) c₀ C₀ (D_lat_3^[2] H0) :=
      ⟨hD2.1, fun a b c habc => by simpa using hD2.2 a b c (by omega)⟩
    have hD3_2 : HasBoxDerivBounds 2 (M3 * (D + Z) ^ (2 * 3)) (D + Z) c₀ C₀ (D_lat_3^[3] H0) :=
      ⟨hD3.1, fun a b c habc => by simpa using hD3.2 a b c (by omega)⟩
    have hT1p := hnorm_Tj 1 C_χ1 M1 1 le_rfl (by norm_num) (Or.inl rfl) hC_χ1_pos (by dsimp [M1]; positivity) hD1_2 hIBP1
    have hT1m := hnorm_Tj 1 C_χ1 M1 (-1) le_rfl (by norm_num) (Or.inr rfl) hC_χ1_pos (by dsimp [M1]; positivity) hD1_2 hIBP1
    have hT2p := hnorm_Tj 2 C_χ2 M2 1 (by norm_num) (by norm_num) (Or.inl rfl) hC_χ2_pos (by dsimp [M2]; positivity) hD2_2 hIBP2
    have hT2m := hnorm_Tj 2 C_χ2 M2 (-1) (by norm_num) (by norm_num) (Or.inr rfl) hC_χ2_pos (by dsimp [M2]; positivity) hD2_2 hIBP2
    have hT3p := hnorm_Tj 3 C_χ3 M3 1 (by norm_num) le_rfl (Or.inl rfl) hC_χ3_pos (by dsimp [M3]; positivity) hD3_2 hIBP3
    have hT3m := hnorm_Tj 3 C_χ3 M3 (-1) (by norm_num) le_rfl (Or.inr rfl) hC_χ3_pos (by dsimp [M3]; positivity) hD3_2 hIBP3
    have habs_p : |((1 : ℤ) : ℝ) * s - P.2| = |s - P.2| := by simp
    have habs_m : |((-1 : ℤ) : ℝ) * s - P.2| = |s + P.2| := by
      push_cast
      have : (-1 : ℝ) * s - P.2 = -(s + P.2) := by ring
      rw [this, abs_neg]
    rw [habs_p] at hT1p hT2p hT3p
    rw [habs_m] at hT1m hT2m hT3m
    have hrem4_abs : ∀ (H4 : ℝ → ℝ → ℝ → ℂ),
        HasBoxDerivBounds 2 (M4 * (D + Z) ^ 8) (D + Z) c₀ C₀ H4 →
        ‖a * ((P.2 : ℝ) : ℂ) * ((2 * (Real.pi : ℂ) * Complex.I * (s : ℂ))⁻¹) ^ 4 *
          (∫ ρ : ℝ, ((ρ : ℂ)⁻¹) ^ 3 * χ ρ * ePhase (-(P.2 * ρ)) *
            ∫ u in (-1 : ℝ)..1, ePhase (s * ρ * u) * H4 ρ u (Real.sqrt (1 - u ^ 2)))‖ ≤
        C_t4 * (L * (D + Z) ^ 8 * s ^ (-4 : ℤ)) := by
      intro H4 hH4
      rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_inv, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by linarith)]
      have hcn : ‖2 * (Real.pi : ℂ) * Complex.I * (s : ℂ)‖ = 2 * Real.pi * s := by
        simp [Complex.norm_real, abs_of_pos Real.pi_pos, abs_of_pos hs_pos]
      rw [hcn]
      have hint_eq : (∫ ρ : ℝ, ((ρ : ℂ)⁻¹) ^ 3 * χ ρ * ePhase (-(P.2 * ρ)) *
            ∫ u in (-1 : ℝ)..1, ePhase (s * ρ * u) * H4 ρ u (Real.sqrt (1 - u ^ 2))) =
          ∫ ρ in c₀..C₀, ((ρ : ℂ)⁻¹) ^ 3 * χ ρ * ePhase (-(P.2 * ρ)) *
            ∫ u in (-1 : ℝ)..1, ePhase (s * ρ * u) * H4 ρ u (Real.sqrt (1 - u ^ 2)) := by
        rw [intervalIntegral.integral_of_le hc₀C₀.le, setIntegral_congr_set Ioc_ae_eq_Icc]
        exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun ρ hρ => by simp [hχ_zero ρ hρ]).symm
      rw [hint_eq]
      have hpt4 : ∀ ρ ∈ Icc c₀ C₀,
          ‖((ρ : ℂ)⁻¹) ^ 3 * χ ρ * ePhase (-(P.2 * ρ)) *
            ∫ u in (-1 : ℝ)..1, ePhase (s * ρ * u) * H4 ρ u (Real.sqrt (1 - u ^ 2))‖ ≤
          c₀ ^ (-3 : ℤ) * B_χ0 * (2 * (M4 * (D + Z) ^ 8)) := by
        intro ρ hρ
        have hρ_pos : 0 < ρ := lt_of_lt_of_le hc₀ hρ.1
        rw [norm_mul, norm_mul, norm_mul, ePhase_norm, mul_one, norm_pow, norm_inv,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ_pos]
        have hρ3 : (ρ⁻¹) ^ 3 ≤ c₀ ^ (-3 : ℤ) := by
          rw [inv_pow, zpow_neg, show (3 : ℤ) = ((3 : ℕ) : ℤ) by rfl, zpow_natCast]
          exact inv_anti₀ (by positivity) (pow_le_pow_left₀ hc₀.le hρ.1 3)
        have hχb : ‖χ ρ‖ ≤ B_χ0 := (hM_χ0 ρ hρ).trans (le_max_left _ _)
        have hu_int : ‖∫ u in (-1 : ℝ)..1, ePhase (s * ρ * u) * H4 ρ u (Real.sqrt (1 - u ^ 2))‖ ≤
            2 * (M4 * (D + Z) ^ 8) := by
          have hcont_u : Continuous (fun u : ℝ =>
              ‖ePhase (s * ρ * u) * H4 ρ u (Real.sqrt (1 - u ^ 2))‖) :=
            ((continuous_ePhase.comp (continuous_const.mul continuous_id)).mul
              (continuous_uncurry3_u_lat hH4.1 ρ)).norm
          calc
            ‖∫ u in (-1 : ℝ)..1, ePhase (s * ρ * u) * H4 ρ u (Real.sqrt (1 - u ^ 2))‖
              ≤ ∫ u in (-1 : ℝ)..1, ‖ePhase (s * ρ * u) * H4 ρ u (Real.sqrt (1 - u ^ 2))‖ :=
                intervalIntegral.norm_integral_le_integral_norm (by norm_num)
            _ ≤ ∫ _u in (-1 : ℝ)..1, (M4 * (D + Z) ^ 8) := by
                refine intervalIntegral.integral_mono_on (by norm_num) (hcont_u.intervalIntegrable (-1) 1)
                  intervalIntegrable_const fun u hu => ?_
                rw [norm_mul, ePhase_norm, one_mul]
                have hrt : Real.sqrt (1 - u ^ 2) ∈ Icc (-1 : ℝ) 1 :=
                  ⟨by linarith [Real.sqrt_nonneg (1 - u ^ 2)],
                   Real.sqrt_le_one.2 (sub_le_self 1 (sq_nonneg u))⟩
                have h := hH4.2 0 0 0 (by norm_num) ρ hρ u hu (Real.sqrt (1 - u ^ 2)) hrt
                simp only [Function.iterate_zero, id_eq, Nat.add_zero, pow_zero, mul_one] at h
                exact h
            _ = 2 * (M4 * (D + Z) ^ 8) := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
        exact mul_le_mul (mul_le_mul hρ3 hχb (norm_nonneg _) (by positivity)) hu_int
          (norm_nonneg _) (by positivity)
      have hcont_rho : ContinuousOn (fun ρ : ℝ =>
          ‖((ρ : ℂ)⁻¹) ^ 3 * χ ρ * ePhase (-(P.2 * ρ)) *
            ∫ u in (-1 : ℝ)..1, ePhase (s * ρ * u) * H4 ρ u (Real.sqrt (1 - u ^ 2))‖) (Icc c₀ C₀) := by
        have hcont_in : Continuous (fun ρ : ℝ =>
            ∫ u in (-1 : ℝ)..1, ePhase (s * ρ * u) * H4 ρ u (Real.sqrt (1 - u ^ 2))) :=
          intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
            ((continuous_ePhase.comp ((continuous_const.mul continuous_fst).mul continuous_snd)).mul
              (continuous_uncurry3_lat hH4.1)) (-1) 1
        have hinv_co : ContinuousOn (fun ρ : ℝ => ((ρ : ℂ)⁻¹) ^ 3) (Icc c₀ C₀) :=
          (Complex.continuous_ofReal.continuousOn.inv₀
            (fun ρ (hρ : ρ ∈ Icc c₀ C₀) =>
              Complex.ofReal_ne_zero.2 (lt_of_lt_of_le hc₀ hρ.1).ne')).pow 3
        refine ContinuousOn.norm ?_
        exact (((hinv_co.mul hχ_smooth.continuous.continuousOn).mul
          (continuous_ePhase.comp (continuous_const.mul continuous_id).neg).continuousOn).mul
          hcont_in.continuousOn)
      have hint4_le : ‖∫ ρ in c₀..C₀, ((ρ : ℂ)⁻¹) ^ 3 * χ ρ * ePhase (-(P.2 * ρ)) *
            ∫ u in (-1 : ℝ)..1, ePhase (s * ρ * u) * H4 ρ u (Real.sqrt (1 - u ^ 2))‖ ≤
          (C₀ - c₀) * (c₀ ^ (-3 : ℤ) * B_χ0 * (2 * (M4 * (D + Z) ^ 8))) := by
        calc
          _ ≤ ∫ ρ in c₀..C₀, ‖((ρ : ℂ)⁻¹) ^ 3 * χ ρ * ePhase (-(P.2 * ρ)) *
                ∫ u in (-1 : ℝ)..1, ePhase (s * ρ * u) * H4 ρ u (Real.sqrt (1 - u ^ 2))‖ :=
              intervalIntegral.norm_integral_le_integral_norm hc₀C₀.le
          _ ≤ ∫ _ρ in c₀..C₀, (c₀ ^ (-3 : ℤ) * B_χ0 * (2 * (M4 * (D + Z) ^ 8))) :=
              intervalIntegral.integral_mono_on hc₀C₀.le (hcont_rho.intervalIntegrable_of_Icc hc₀C₀.le)
                intervalIntegrable_const hpt4
          _ = (C₀ - c₀) * (c₀ ^ (-3 : ℤ) * B_χ0 * (2 * (M4 * (D + Z) ^ 8))) := by
              rw [intervalIntegral.integral_const, smul_eq_mul]
      have haP : ‖a‖ * P.2 ≤ 2 * L := by
        calc ‖a‖ * P.2 ≤ 1 * (2 * L) := mul_le_mul ha hP2L.le (by linarith) zero_le_one
          _ = 2 * L := one_mul _
      have h2pi4 : ((2 * Real.pi * s)⁻¹) ^ 4 = (2 * Real.pi) ^ (-4 : ℤ) * s ^ (-4 : ℤ) := by
        rw [mul_inv, mul_pow, zpow_neg, zpow_neg, show (4 : ℤ) = ((4 : ℕ) : ℤ) by rfl,
          zpow_natCast, zpow_natCast, inv_pow, inv_pow]
      calc
        ‖a‖ * P.2 * ((2 * Real.pi * s)⁻¹) ^ 4 * ‖∫ ρ in c₀..C₀, _‖
          ≤ (2 * L) * ((2 * Real.pi) ^ (-4 : ℤ) * s ^ (-4 : ℤ)) *
              ((C₀ - c₀) * (c₀ ^ (-3 : ℤ) * B_χ0 * (2 * (M4 * (D + Z) ^ 8)))) := by
            rw [← h2pi4]
            exact mul_le_mul (mul_le_mul_of_nonneg_right haP (by positivity)) hint4_le (norm_nonneg _) (by positivity)
        _ = C_t4 * (L * (D + Z) ^ 8 * s ^ (-4 : ℤ)) := by dsimp [C_t4]; ring
    have hnorm_rem4 : ‖T_rem4‖ ≤ C_t4 * (L * (D + Z) ^ 8 * s ^ (-4 : ℤ)) :=
      hrem4_abs (D_lat_3^[4] H0) hD4
    have hsub_eq :
        ((T_pole 1 0 - T_pole (-1) 0) +
          ((T_pole 1 1 - T_pole (-1) 1) + (T_pole 1 2 - T_pole (-1) 2) + (T_pole 1 3 - T_pole (-1) 3)) +
          T_rem4) -
        (if s ≤ 4 * L then (-Complex.I) * ((2 * L / s : ℝ) : ℂ) *
          (((P.2 / (2 * L) : ℝ) : ℂ) * a * b (ν : Space 3) *
            φ (s + inner ℝ y₀ (ν : Space 3) - piProj (ν : Space 3) P)) else 0) =
        (T_pole 1 0 - (if s ≤ 4 * L then T_pole 1 0 else 0)) - T_pole (-1) 0 +
        ((T_pole 1 1 - T_pole (-1) 1) + (T_pole 1 2 - T_pole (-1) 2) + (T_pole 1 3 - T_pole (-1) 3)) +
        T_rem4 := by
      rw [← hT_p0]; ring
    rw [hsub_eq]
    have htri : ‖(T_pole 1 0 - (if s ≤ 4 * L then T_pole 1 0 else 0)) - T_pole (-1) 0 +
        ((T_pole 1 1 - T_pole (-1) 1) + (T_pole 1 2 - T_pole (-1) 2) + (T_pole 1 3 - T_pole (-1) 3)) +
        T_rem4‖ ≤
        (‖T_pole 1 0 - (if s ≤ 4 * L then T_pole 1 0 else 0)‖ + ‖T_pole (-1) 0‖) +
        ((‖T_pole 1 1‖ + ‖T_pole (-1) 1‖) + (‖T_pole 1 2‖ + ‖T_pole (-1) 2‖) +
          (‖T_pole 1 3‖ + ‖T_pole (-1) 3‖)) +
        ‖T_rem4‖ := by
      have h1 := norm_add_le
        ((T_pole 1 0 - (if s ≤ 4 * L then T_pole 1 0 else 0)) - T_pole (-1) 0 +
          ((T_pole 1 1 - T_pole (-1) 1) + (T_pole 1 2 - T_pole (-1) 2) + (T_pole 1 3 - T_pole (-1) 3)))
        T_rem4
      have h2 := norm_add_le
        ((T_pole 1 0 - (if s ≤ 4 * L then T_pole 1 0 else 0)) - T_pole (-1) 0)
        ((T_pole 1 1 - T_pole (-1) 1) + (T_pole 1 2 - T_pole (-1) 2) + (T_pole 1 3 - T_pole (-1) 3))
      have h3 := norm_sub_le (T_pole 1 0 - (if s ≤ 4 * L then T_pole 1 0 else 0)) (T_pole (-1) 0)
      have h4 := norm_add_le ((T_pole 1 1 - T_pole (-1) 1) + (T_pole 1 2 - T_pole (-1) 2))
        (T_pole 1 3 - T_pole (-1) 3)
      have h5 := norm_add_le (T_pole 1 1 - T_pole (-1) 1) (T_pole 1 2 - T_pole (-1) 2)
      have h6 := norm_sub_le (T_pole 1 1) (T_pole (-1) 1)
      have h7 := norm_sub_le (T_pole 1 2) (T_pole (-1) 2)
      have h8 := norm_sub_le (T_pole 1 3) (T_pole (-1) 3)
      linarith
    have hC0_le : C_t0 ≤ C_ext_pt :=
      (le_max_left C_t0 C_t123).trans ((le_max_left _ C_t4).trans (by dsimp [C_ext_pt]; linarith))
    have hC123_le : C_t123 ≤ C_ext_pt :=
      (le_max_right C_t0 C_t123).trans ((le_max_left _ C_t4).trans (by dsimp [C_ext_pt]; linarith))
    have hC4_le : C_t4 ≤ C_ext_pt :=
      (le_max_right _ C_t4).trans (by dsimp [C_ext_pt]; linarith)
    have hb0 : ‖T_pole 1 0 - (if s ≤ 4 * L then T_pole 1 0 else 0)‖ + ‖T_pole (-1) 0‖ ≤
        C_t0 * (L * s ^ (-5 : ℤ)) := by
      dsimp [C_t0]; linarith
    have hb123 : (‖T_pole 1 1‖ + ‖T_pole (-1) 1‖) + (‖T_pole 1 2‖ + ‖T_pole (-1) 2‖) +
        (‖T_pole 1 3‖ + ‖T_pole (-1) 3‖) ≤
        C_t123 * (L * (D + Z) ^ 8 * s ^ (-2 : ℤ) * ((1 + |s - P.2|) ^ (-2 : ℤ) + (1 + |s + P.2|) ^ (-2 : ℤ))) := by
      dsimp [C_t123]; linarith
    have hnn1 : 0 ≤ L * s ^ (-5 : ℤ) := by positivity
    have hnn2 : 0 ≤ L * (D + Z) ^ 8 * s ^ (-2 : ℤ) * ((1 + |s - P.2|) ^ (-2 : ℤ) + (1 + |s + P.2|) ^ (-2 : ℤ)) := by
      positivity
    have hnn3 : 0 ≤ L * (D + Z) ^ 8 * s ^ (-4 : ℤ) := by positivity
    calc
      _ ≤ C_t0 * (L * s ^ (-5 : ℤ)) +
          C_t123 * (L * (D + Z) ^ 8 * s ^ (-2 : ℤ) * ((1 + |s - P.2|) ^ (-2 : ℤ) + (1 + |s + P.2|) ^ (-2 : ℤ))) +
          C_t4 * (L * (D + Z) ^ 8 * s ^ (-4 : ℤ)) := by linarith
      _ ≤ C_ext_pt * (L * s ^ (-5 : ℤ)) +
          C_ext_pt * (L * (D + Z) ^ 8 * s ^ (-2 : ℤ) * ((1 + |s - P.2|) ^ (-2 : ℤ) + (1 + |s + P.2|) ^ (-2 : ℤ))) +
          C_ext_pt * (L * (D + Z) ^ 8 * s ^ (-4 : ℤ)) :=
          add_le_add (add_le_add (mul_le_mul_of_nonneg_right hC0_le hnn1)
            (mul_le_mul_of_nonneg_right hC123_le hnn2))
            (mul_le_mul_of_nonneg_right hC4_le hnn3)
      _ = C_ext_pt * (L * s ^ (-5 : ℤ) +
            L * (D + Z) ^ 8 * s ^ (-2 : ℤ) * ((1 + |s - P.2|) ^ (-2 : ℤ) + (1 + |s + P.2|) ^ (-2 : ℤ)) +
            L * (D + Z) ^ 8 * s ^ (-4 : ℤ)) := by ring
  refine hH_box' H hH_box hH_even hH_north hH_south fun ρ _ => ?_
  let f_sph : Space 3 → ℂ := fun w =>
    ePhase (s * ρ * inner ℝ (ν : Space 3) w) * ePhase (ρ * inner ℝ d_vec w) * B_ext w
  have hf_sph_cont : Continuous f_sph := by
    have h1 : Continuous (fun w : Space 3 => ePhase (s * ρ * inner ℝ (ν : Space 3) w)) :=
      continuous_ePhase.comp (continuous_const.mul (continuous_const.inner continuous_id))
    have h2 : Continuous (fun w : Space 3 => ePhase (ρ * inner ℝ d_vec w)) :=
      continuous_ePhase.comp (continuous_const.mul (continuous_const.inner continuous_id))
    exact (h1.mul h2).mul hBext_cd.continuous
  have harch := archimedes_sphere_integral e₁ e₂ (ν : Space 3) he₁ he₂ hν_norm h12 h1ν h2ν f_sph hf_sph_cont
  dsimp only [f_sph] at harch
  rw [harch]
  refine intervalIntegral.integral_congr fun u _ => ?_
  dsimp [H, f_sph]
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun θ _ => ?_
  have hν1 : inner ℝ (ν : Space 3) e₁ = 0 := by rw [real_inner_comm]; exact h1ν
  have hν2 : inner ℝ (ν : Space 3) e₂ = 0 := by rw [real_inner_comm]; exact h2ν
  have hdot : inner ℝ (ν : Space 3)
      (u • (ν : Space 3) + Real.sqrt (1 - u ^ 2) • (Real.cos θ • e₁ + Real.sin θ • e₂)) = u := by
    simp [inner_add_right, real_inner_smul_right, hν1, hν2, real_inner_self_eq_norm_sq, hν_norm]
  rw [hdot]; ring

/-- **Equation (6.2) Common-Origin Stationary Phase `L^1` Cube Bound (Section 6.1)**:
For a cube `Q` of side `Z` at radius scale `L ≥ 100 Z`, sums of `F_P^χ[b_P]` obey
`‖∑_{P ∈ Q} F_P^χ[b_P]‖_{L¹(ℝ³)} ≤ C₁ L² ‖H_Q(φ_χ, b)‖_{L¹(dσ dt)} + C₂ L (D + Z)²⁴ #Q`. -/
private lemma eq_6_2_cube_L1_bound
    (χ : ℝ → ℂ)
    (hχ_smooth : ContDiff ℝ (∞ : WithTop ℕ∞) χ)
    (hχ_supp : HasCompactSupport χ)
    (hχ_pos : tsupport χ ⊆ Ioi (0 : ℝ))
    (φ : SchwartzMap ℝ ℂ)
    (hφ_ft : ∀ ρ : ℝ, (∫ t : ℝ, φ t * ePhase (-(t * ρ))) = χ ρ)
    (C_d : ℕ → ℝ) (hC_d : ∀ j : ℕ, 0 < C_d j) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      ∀ (L Z D : ℝ) (v : Param 3) (idx : (Fin 3 → ℤ) × ℤ)
        (Q : Finset (Param 3)) (a : Param 3 → ℂ) (b : Param 3 → Space 3 → ℂ),
        1 ≤ Z → 1 ≤ D → 100 * Z ≤ L →
        (∀ P ∈ Q, P ∈ paramCube Z v idx ∧ L ≤ P.2 ∧ P.2 < 2 * L ∧ ‖a P‖ ≤ 1) →
        (∀ P ∈ Q, ContDiff ℝ (∞ : WithTop ℕ∞) (b P)) →
        (∀ P ∈ Q, ∀ u : Space 3, ‖b P u‖ ≤ 1) →
        (∀ j ≤ 24, ∀ P ∈ Q, ∀ u : Space 3, u ∈ unitSphere 3 →
          ‖iteratedFDeriv ℝ j (b P) u‖ ≤ C_d j * D ^ j) →
        eLpNorm (fun x : Space 3 =>
            ∑ P ∈ Q, polarInvFourier (polarDensity P (fun ρ u => a P * χ ρ * b P u)) x)
          1 volume ≤
          ENNReal.ofReal (C₁ * L ^ 2) *
            eLpNorm (flattenedWaveSum Q (fun P => ((P.2 / (2 * L) : ℝ) : ℂ) * a P)
              (fun t => φ t) b)
              1 ((volume : Measure (Space 3)).toSphere.prod volume) +
          ENNReal.ofReal (C₂ * L * (D + Z) ^ 24 * (Q.card : ℝ)) := by
  obtain ⟨C_in, hC_in_pos, hIn⟩ := interior_ball_L1_bound χ hχ_smooth hχ_supp hχ_pos
  obtain ⟨C_ext_pt, hC_ext_pos, hExt⟩ :=
    exterior_pointwise_decomp χ hχ_smooth hχ_supp hχ_pos φ hφ_ft C_d hC_d
  let S_area : ℝ := ((volume : Measure (Space 3)).toSphere Set.univ).toReal
  have hS_nn : 0 ≤ S_area := ENNReal.toReal_nonneg
  let C₁ : ℝ := 8
  let C₂ : ℝ := C_in + S_area * C_ext_pt * 8 + 1
  have hC₂_pos : 0 < C₂ := by dsimp [C₂]; positivity
  refine ⟨C₁, C₂, by norm_num, hC₂_pos, ?_⟩
  intro L Z D v idx Q a b hZ hD hZL hQ hb_cd hb1 hb_bd
  have hL_ge100 : 100 ≤ L := by linarith
  have hL_pos : 0 < L := by linarith
  have hDZ_ge2 : 2 ≤ D + Z := by linarith
  have hDZ_ge1 : 1 ≤ D + Z := by linarith
  let y₀ : Space 3 := (WithLp.equiv 2 (Fin 3 → ℝ)).symm (fun i => v.1 i + (idx.1 i : ℝ) * Z)
  have hPy₀ : ∀ P ∈ Q, ‖P.1 - y₀‖ ≤ 2 * Z := by
    intro P hP
    have hcube := (hQ P hP).1.1
    have hsq : ‖P.1 - y₀‖ ^ 2 ≤ (2 * Z) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hcoord : ∀ i : Fin 3, ‖(P.1 - y₀) i‖ ^ 2 ≤ Z ^ 2 := by
        intro i
        have hi := hcube i
        have hsub : (P.1 - y₀) i = P.1 i - (v.1 i + (idx.1 i : ℝ) * Z) := rfl
        rw [hsub, Real.norm_eq_abs, sq_abs]
        have h0 : 0 ≤ P.1 i - (v.1 i + (idx.1 i : ℝ) * Z) := by linarith [hi.1]
        have h1 : P.1 i - (v.1 i + (idx.1 i : ℝ) * Z) < Z := by linarith [hi.2]
        nlinarith
      calc ∑ i : Fin 3, ‖(P.1 - y₀) i‖ ^ 2 ≤ ∑ _i : Fin 3, Z ^ 2 :=
            Finset.sum_le_sum fun i _ => hcoord i
        _ = 3 * Z ^ 2 := by simp
        _ ≤ (2 * Z) ^ 2 := by nlinarith
    nlinarith [norm_nonneg (P.1 - y₀)]
  let F_sum : Space 3 → ℂ := fun x =>
    ∑ P ∈ Q, polarInvFourier (polarDensity P (fun ρ u => a P * χ ρ * b P u)) x
  have hF_sum_cont : Continuous F_sum := by
    refine continuous_finset_sum_a3d Q fun P hP => ?_
    exact continuous_invFourierTransform_3d
      (integrable_polarToFreq_density χ hχ_smooth hχ_supp hχ_pos P (a P) (b P) (hb_cd P hP).continuous)
  rw [eLpNorm_one_eq_lintegral_eNorm hF_sum_cont.aestronglyMeasurable]
  -- Split `ℝ³` into `Metric.ball y₀ (L / 2)` and `(Metric.ball y₀ (L / 2))ᶜ`
  have hsplit : (∫⁻ x : Space 3, ‖F_sum x‖ₑ) =
      (∫⁻ x in Metric.ball y₀ (L / 2), ‖F_sum x‖ₑ) +
      (∫⁻ x in (Metric.ball y₀ (L / 2))ᶜ, ‖F_sum x‖ₑ) := by
    rw [← setLIntegral_univ, ← Set.union_compl_self (Metric.ball y₀ (L / 2)),
      lintegral_union measurableSet_ball.compl disjoint_compl_right]
  rw [hsplit]
  -- Part 1: Interior ball `Metric.ball y₀ (L / 2)`
  have hint_part : (∫⁻ x in Metric.ball y₀ (L / 2), ‖F_sum x‖ₑ) ≤
      ENNReal.ofReal (C_in * L * (Q.card : ℝ)) := by
    have hpt_tri : ∀ x : Space 3, ‖F_sum x‖ₑ ≤
        ∑ P ∈ Q, ‖polarInvFourier (polarDensity P (fun ρ u => a P * χ ρ * b P u)) x‖ₑ := fun x =>
      eNorm_sum_le Q (fun P => polarInvFourier (polarDensity P (fun ρ u => a P * χ ρ * b P u)) x)
    calc
      ∫⁻ x in Metric.ball y₀ (L / 2), ‖F_sum x‖ₑ
        ≤ ∫⁻ x in Metric.ball y₀ (L / 2),
            ∑ P ∈ Q, ‖polarInvFourier (polarDensity P (fun ρ u => a P * χ ρ * b P u)) x‖ₑ :=
          lintegral_mono hpt_tri
      _ = ∑ P ∈ Q, ∫⁻ x in Metric.ball y₀ (L / 2),
            ‖polarInvFourier (polarDensity P (fun ρ u => a P * χ ρ * b P u)) x‖ₑ := by
          refine lintegral_finset_sum_a3d Q fun P hP => ?_
          exact (continuous_invFourierTransform_3d
            (integrable_polarToFreq_density χ hχ_smooth hχ_supp hχ_pos P (a P) (b P)
              (hb_cd P hP).continuous)).measurable.eNorm
      _ ≤ ∑ _P ∈ Q, ENNReal.ofReal (C_in * L) :=
          Finset.sum_le_sum fun P hP =>
            hIn L Z y₀ P (a P) (b P) hZ hZL (hQ P hP).2.1 (hQ P hP).2.2.1 (hQ P hP).2.2.2
              (hPy₀ P hP) (hb_cd P hP).continuous (hb1 P hP)
      _ = ENNReal.ofReal (C_in * L * (Q.card : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (Nat.cast_nonneg _), mul_comm]
  -- Part 2: Exterior `(Metric.ball y₀ (L / 2))ᶜ`, translated to `y = x - y₀` and switched to polar coords
  have hext_part : (∫⁻ x in (Metric.ball y₀ (L / 2))ᶜ, ‖F_sum x‖ₑ) ≤
      ENNReal.ofReal (C₁ * L ^ 2) *
        eLpNorm (flattenedWaveSum Q (fun P => ((P.2 / (2 * L) : ℝ) : ℂ) * a P) (fun t => φ t) b)
          1 ((volume : Measure (Space 3)).toSphere.prod volume) +
      ENNReal.ofReal (S_area * C_ext_pt * 8 * L * (D + Z) ^ 8 * (Q.card : ℝ)) := by
    -- Translate `x = y₀ + y`
    have hpre_ext : (fun y : Space 3 => y₀ + y) ⁻¹' (Metric.ball y₀ (L / 2))ᶜ =
        (Metric.ball (0 : Space 3) (L / 2))ᶜ := by
      ext y; simp [Metric.mem_ball, dist_eq_norm]
    have htr : (∫⁻ x in (Metric.ball y₀ (L / 2))ᶜ, ‖F_sum x‖ₑ) =
        ∫⁻ y in (Metric.ball (0 : Space 3) (L / 2))ᶜ, ‖F_sum (y₀ + y)‖ₑ := by
      have hmp := measurePreserving_add_left (volume : Measure (Space 3)) y₀
      have h1 := hmp.setLIntegral_comp_preimage_emb (measurableEmbedding_addLeft y₀)
        (fun x => ‖F_sum x‖ₑ) (Metric.ball y₀ (L / 2))ᶜ
      rw [hpre_ext] at h1
      exact h1.symm
    rw [htr]
    -- Switch `(Metric.ball 0 (L / 2))ᶜ ⊆ {0}ᶜ` to polar coordinates `homeomorphUnitSphereProd`
    have hsub_compl : (Metric.ball (0 : Space 3) (L / 2))ᶜ ⊆ ({(0 : Space 3)}ᶜ : Set (Space 3)) := by
      intro y hy h0
      rw [Set.mem_singleton_iff] at h0
      apply hy
      rw [h0, Metric.mem_ball, dist_self]; linarith
    have hpol_eq : (∫⁻ y in (Metric.ball (0 : Space 3) (L / 2))ᶜ, ‖F_sum (y₀ + y)‖ₑ) =
        ∫⁻ ν : Metric.sphere (0 : Space 3) 1,
          (∫⁻ s in Ici (L / 2), ENNReal.ofReal (s ^ 2) * ‖F_sum (y₀ + s • (ν : Space 3))‖ₑ)
        ∂(volume : Measure (Space 3)).toSphere := by
      let G : Space 3 → ℝ≥0∞ := ((Metric.ball (0 : Space 3) (L / 2))ᶜ).indicator (fun y => ‖F_sum (y₀ + y)‖ₑ)
      have h1 : (∫⁻ y in (Metric.ball (0 : Space 3) (L / 2))ᶜ, ‖F_sum (y₀ + y)‖ₑ) =
          ∫⁻ y : ({(0 : Space 3)}ᶜ : Set (Space 3)), G y.1 ∂((volume : Measure (Space 3)).comap Subtype.val) := by
        rw [← lintegral_indicator measurableSet_ball.compl, ← setLIntegral_univ]
        have hcompl : ({(0 : Space 3)}ᶜ : Set (Space 3)) =ᵐ[volume] Set.univ := by
          rw [ae_eq_univ]; simp [measure_singleton]
        rw [setLIntegral_congr hcompl.symm, ← lintegral_subtype_comap (measurableSet_singleton (0 : Space 3)).compl]
      rw [h1]
      let e := homeomorphUnitSphereProd (Space 3)
      have hmp : MeasurePreserving e
          ((volume : Measure (Space 3)).comap Subtype.val)
          ((volume : Measure (Space 3)).toSphere.prod (Measure.volumeIoiPow 2)) := by
        simpa [finrank_euclideanSpace_fin] using
          Measure.measurePreserving_homeomorphUnitSphereProd
            (E := Space 3) (μ := (volume : Measure (Space 3)))
      have hcomp := hmp.lintegral_comp_emb e.measurableEmbedding (fun p => G (e.symm p).1)
      have hid : (∫⁻ y : ({(0 : Space 3)}ᶜ : Set (Space 3)), G (e.symm (e y)).1
          ∂((volume : Measure (Space 3)).comap Subtype.val)) =
          ∫⁻ y : ({(0 : Space 3)}ᶜ : Set (Space 3)), G y.1
            ∂((volume : Measure (Space 3)).comap Subtype.val) := by
        congr 1; ext y; rw [e.symm_apply_apply]
      rw [← hid, hcomp]
      have hG_meas : Measurable (fun p : Metric.sphere (0 : Space 3) 1 × Ioi (0 : ℝ) => G (e.symm p).1) := by
        have hG_m : Measurable G :=
          ((hF_sum_cont.comp (continuous_const.add continuous_id)).measurable.eNorm).indicator
            measurableSet_ball.compl
        exact hG_m.comp (measurable_subtypeVal.comp e.symm.continuous.measurable)
      rw [lintegral_prod _ hG_meas.aemeasurable]
      refine lintegral_congr fun ν => ?_
      have hG_slice : Measurable (fun r : Ioi (0 : ℝ) => G (e.symm (ν, r)).1) :=
        hG_meas.comp (measurable_const.prodMk measurable_id)
      rw [Measure.volumeIoiPow, lintegral_withDensity_eq_lintegral_mul _
        (by fun_prop : Measurable (fun r : Ioi (0 : ℝ) => ENNReal.ofReal (r.1 ^ 2)))
        hG_slice]
      have hsimp : (fun s : Ioi (0 : ℝ) =>
          ((fun r : Ioi (0 : ℝ) => ENNReal.ofReal (r.1 ^ 2)) *
            fun r : Ioi (0 : ℝ) => G (e.symm (ν, r)).1) s) =
          fun s : Ioi (0 : ℝ) => (Ici (L / 2)).indicator
            (fun t : ℝ => ENNReal.ofReal (t ^ 2) * ‖F_sum (y₀ + t • (ν : Space 3))‖ₑ) s.1 := by
        ext ⟨s, hs⟩
        have hs_pos : 0 < s := hs
        have hsymm : (e.symm (ν, ⟨s, hs⟩)).1 = s • (ν : Space 3) := by
          simp [e, homeomorphUnitSphereProd_symm_apply_coe]
        have hnorm : ‖s • (ν : Space 3)‖ = s := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs_pos,
            mem_sphere_zero_iff_norm.1 ν.2, mul_one]
        simp only [Pi.mul_apply, G, hsymm]
        by_cases hge : L / 2 ≤ s
        · have hmem1 : s • (ν : Space 3) ∈ (Metric.ball (0 : Space 3) (L / 2))ᶜ := by
            simp [Metric.mem_ball, dist_zero_right, hnorm, hge]
          rw [Set.indicator_of_mem hmem1, Set.indicator_of_mem hge]
        · have hnot1 : s • (ν : Space 3) ∉ (Metric.ball (0 : Space 3) (L / 2))ᶜ := by
            simp [Metric.mem_ball, dist_zero_right, hnorm, not_le.1 hge]
          rw [Set.indicator_of_notMem hnot1, Set.indicator_of_notMem hge, mul_zero]
      rw [hsimp, lintegral_subtype_comap measurableSet_Ioi,
        ← lintegral_indicator measurableSet_Ioi,
        ← lintegral_indicator measurableSet_Ici]
      refine lintegral_congr fun s => ?_
      by_cases hge : L / 2 ≤ s
      · have hpos : 0 < s := lt_of_lt_of_le (by linarith) hge
        rw [Set.indicator_of_mem (Set.mem_Ioi.2 hpos), Set.indicator_of_mem (Set.mem_Ici.2 hge)]
      · rw [Set.indicator_of_notMem (show s ∉ Ici (L / 2) from hge)]
        by_cases hpos : 0 < s
        · rw [Set.indicator_of_mem (Set.mem_Ioi.2 hpos), Set.indicator_of_notMem (show s ∉ Ici (L / 2) from hge)]
        · rw [Set.indicator_of_notMem (show s ∉ Ioi (0 : ℝ) from hpos)]
    rw [hpol_eq]
    -- Pointwise split for `s ≥ L / 2`, `ν ∈ 𝕊²`: main term + `∑_{P ∈ Q}` error terms
    let mainFn : Metric.sphere (0 : Space 3) 1 → ℝ → ℝ≥0∞ := fun ν s =>
      if s ≤ 4 * L then
        ENNReal.ofReal (8 * L ^ 2) *
          ‖flattenedWaveSum Q (fun P => ((P.2 / (2 * L) : ℝ) : ℂ) * a P) (fun t => φ t) b
            (ν, s + inner ℝ y₀ (ν : Space 3))‖ₑ
      else 0
    let errP : Param 3 → ℝ → ℝ≥0∞ := fun P s =>
      ENNReal.ofReal (C_ext_pt * (L * s ^ (-3 : ℤ) +
        L * (D + Z) ^ 8 * ((1 + |s - P.2|) ^ (-2 : ℤ) + (1 + |s + P.2|) ^ (-2 : ℤ)) +
        L * (D + Z) ^ 8 * s ^ (-2 : ℤ)))
    have hpt_ext : ∀ (ν : Metric.sphere (0 : Space 3) 1) (s : ℝ), L / 2 ≤ s →
        ENNReal.ofReal (s ^ 2) * ‖F_sum (y₀ + s • (ν : Space 3))‖ₑ ≤
          mainFn ν s + ∑ P ∈ Q, errP P s := by
      intro ν s hs
      have hs_pos : 0 < s := lt_of_lt_of_le (by linarith) hs
      let mP : Param 3 → ℂ := fun P =>
        if s ≤ 4 * L then (-Complex.I) * ((2 * L / s : ℝ) : ℂ) *
          (((P.2 / (2 * L) : ℝ) : ℂ) * a P * b P (ν : Space 3) *
            φ (s + inner ℝ y₀ (ν : Space 3) - piProj (ν : Space 3) P)) else 0
      have hdecomp : F_sum (y₀ + s • (ν : Space 3)) =
          (∑ P ∈ Q, mP P) + ∑ P ∈ Q, (polarInvFourier (polarDensity P (fun ρ u => a P * χ ρ * b P u))
            (y₀ + s • (ν : Space 3)) - mP P) := by
        dsimp [F_sum]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun P _ => by ring
      have htri := eNorm_add_le (∑ P ∈ Q, mP P)
        (∑ P ∈ Q, (polarInvFourier (polarDensity P (fun ρ u => a P * χ ρ * b P u))
          (y₀ + s • (ν : Space 3)) - mP P))
      rw [hdecomp]
      calc
        ENNReal.ofReal (s ^ 2) * ‖_ + _‖ₑ
          ≤ ENNReal.ofReal (s ^ 2) * (‖∑ P ∈ Q, mP P‖ₑ +
              ‖∑ P ∈ Q, (polarInvFourier (polarDensity P (fun ρ u => a P * χ ρ * b P u))
                (y₀ + s • (ν : Space 3)) - mP P)‖ₑ) :=
            mul_le_mul_of_nonneg_left htri zero_le
        _ = ENNReal.ofReal (s ^ 2) * ‖∑ P ∈ Q, mP P‖ₑ +
            ENNReal.ofReal (s ^ 2) * ‖∑ P ∈ Q, (polarInvFourier (polarDensity P (fun ρ u => a P * χ ρ * b P u))
              (y₀ + s • (ν : Space 3)) - mP P)‖ₑ := mul_add _ _ _
        _ ≤ mainFn ν s + ∑ P ∈ Q, errP P s := by
            refine add_le_add ?_ ?_
            · -- Main term bound
              dsimp [mainFn, mP]
              split_ifs with hs4
              · rw [← Finset.mul_sum, eNorm_mul, ← mul_assoc]
                have hfac : ENNReal.ofReal (s ^ 2) * ‖(-Complex.I) * ((2 * L / s : ℝ) : ℂ)‖ₑ ≤
                    ENNReal.ofReal (8 * L ^ 2) := by
                  rw [← ofReal_norm, norm_mul, norm_neg, Complex.norm_I, one_mul,
                    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (div_pos (by linarith) hs_pos),
                    ← ENNReal.ofReal_mul (sq_nonneg s)]
                  refine ENNReal.ofReal_le_ofReal ?_
                  have hmul : s ^ 2 * (2 * L / s) = 2 * L * s := by
                    field_simp [hs_pos.ne']
                  rw [hmul]; nlinarith
                exact mul_le_mul_of_nonneg_right hfac zero_le
              · simp
            · -- Error sum bound
              calc
                ENNReal.ofReal (s ^ 2) * ‖∑ P ∈ Q, _‖ₑ
                  ≤ ENNReal.ofReal (s ^ 2) * ∑ P ∈ Q, ‖polarInvFourier (polarDensity P (fun ρ u => a P * χ ρ * b P u))
                      (y₀ + s • (ν : Space 3)) - mP P‖ₑ :=
                    mul_le_mul_of_nonneg_left (eNorm_sum_le Q _) zero_le
                _ = ∑ P ∈ Q, ENNReal.ofReal (s ^ 2) * ‖polarInvFourier (polarDensity P (fun ρ u => a P * χ ρ * b P u))
                      (y₀ + s • (ν : Space 3)) - mP P‖ₑ := Finset.mul_sum _ _ _
                _ ≤ ∑ P ∈ Q, errP P s := by
                    refine Finset.sum_le_sum fun P hP => ?_
                    rw [← ofReal_norm, ← ENNReal.ofReal_mul (sq_nonneg s)]
                    refine ENNReal.ofReal_le_ofReal ?_
                    have hbd := hExt L Z D y₀ P (a P) (b P) s ν hZ hD hZL (hQ P hP).2.1
                      (hQ P hP).2.2.1 (hQ P hP).2.2.2 (hPy₀ P hP) (hb_cd P hP) (hb1 P hP)
                      (fun j hj u hu => hb_bd j (by omega) P hP u hu) hs
                    have hmul_s2 : s ^ 2 * (C_ext_pt * (L * s ^ (-5 : ℤ) +
                        L * (D + Z) ^ 8 * s ^ (-2 : ℤ) * ((1 + |s - P.2|) ^ (-2 : ℤ) + (1 + |s + P.2|) ^ (-2 : ℤ)) +
                        L * (D + Z) ^ 8 * s ^ (-4 : ℤ))) =
                        C_ext_pt * (L * s ^ (-3 : ℤ) +
                          L * (D + Z) ^ 8 * ((1 + |s - P.2|) ^ (-2 : ℤ) + (1 + |s + P.2|) ^ (-2 : ℤ)) +
                          L * (D + Z) ^ 8 * s ^ (-2 : ℤ)) := by
                      have hs25 : s ^ 2 * s ^ (-5 : ℤ) = s ^ (-3 : ℤ) := by
                        rw [zpow_neg, zpow_neg, show (5 : ℤ) = ((5 : ℕ) : ℤ) by rfl,
                          show (3 : ℤ) = ((3 : ℕ) : ℤ) by rfl, zpow_natCast, zpow_natCast]
                        field_simp [hs_pos.ne']
                      have hs22 : s ^ 2 * s ^ (-2 : ℤ) = 1 := by
                        rw [zpow_neg, show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, zpow_natCast]
                        exact mul_inv_cancel₀ (pow_ne_zero 2 hs_pos.ne')
                      have hs24 : s ^ 2 * s ^ (-4 : ℤ) = s ^ (-2 : ℤ) := by
                        rw [zpow_neg, zpow_neg, show (4 : ℤ) = ((4 : ℕ) : ℤ) by rfl,
                          show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, zpow_natCast, zpow_natCast]
                        field_simp [hs_pos.ne']
                      calc
                        _ = C_ext_pt * (L * (s ^ 2 * s ^ (-5 : ℤ)) +
                              L * (D + Z) ^ 8 * (s ^ 2 * s ^ (-2 : ℤ)) *
                                ((1 + |s - P.2|) ^ (-2 : ℤ) + (1 + |s + P.2|) ^ (-2 : ℤ)) +
                              L * (D + Z) ^ 8 * (s ^ 2 * s ^ (-4 : ℤ))) := by ring
                        _ = _ := by rw [hs25, hs22, hs24]; ring
                    calc
                      s ^ 2 * ‖_‖ ≤ s ^ 2 * (C_ext_pt * _) := mul_le_mul_of_nonneg_left hbd (sq_nonneg s)
                      _ = _ := hmul_s2
    -- Integrate over `s ∈ Ici (L / 2)` and `ν ∈ 𝕊²`
    have hm_zpow : ∀ n : ℤ, Measurable (fun x : ℝ => x ^ n) := fun n => by
      cases n with
      | ofNat k => simpa using (continuous_pow k).measurable
      | negSucc k =>
        have heq : (fun x : ℝ => x ^ Int.negSucc k) = fun x : ℝ => (x ^ (k + 1))⁻¹ := by
          ext x; simp [zpow_negSucc]
        rw [heq]
        exact (continuous_pow (k + 1)).measurable.inv
    have herr_meas : ∀ P : Param 3, Measurable (errP P) := fun P => by
      dsimp [errP]
      have h1 : Measurable (fun s : ℝ => s ^ (-3 : ℤ)) := hm_zpow (-3)
      have h2 : Measurable (fun s : ℝ => (1 + |s - P.2|) ^ (-2 : ℤ)) :=
        (hm_zpow (-2)).comp (measurable_const.add (continuous_abs.measurable.comp (measurable_id.sub measurable_const)))
      have h3 : Measurable (fun s : ℝ => (1 + |s + P.2|) ^ (-2 : ℤ)) :=
        (hm_zpow (-2)).comp (measurable_const.add (continuous_abs.measurable.comp (measurable_id.add measurable_const)))
      have h4 : Measurable (fun s : ℝ => s ^ (-2 : ℤ)) := hm_zpow (-2)
      exact ENNReal.measurable_ofReal.comp (measurable_const.mul
        (((measurable_const.mul h1).add (measurable_const.mul (h2.add h3))).add (measurable_const.mul h4)))
    have hmain_meas : Measurable (fun p : Metric.sphere (0 : Space 3) 1 × ℝ => mainFn p.1 p.2) := by
      have hflat_cont : Continuous (flattenedWaveSum Q (fun P => ((P.2 / (2 * L) : ℝ) : ℂ) * a P)
          (fun t => φ t) b) := by
        unfold flattenedWaveSum
        refine continuous_finset_sum_a3d Q fun P hP => ?_
        refine (continuous_const.mul ((hb_cd P hP).continuous.comp
          (continuous_subtypeVal.comp continuous_fst))).mul ?_
        refine φ.continuous.comp (continuous_snd.sub ?_)
        unfold piProj
        exact continuous_const.add (continuous_const.inner (continuous_subtypeVal.comp continuous_fst))
      have hshift_cont : Continuous (fun p : Metric.sphere (0 : Space 3) 1 × ℝ =>
          (p.1, p.2 + inner ℝ y₀ (p.1 : Space 3))) :=
        continuous_fst.prodMk (continuous_snd.add
          (continuous_const.inner (continuous_subtypeVal.comp continuous_fst)))
      have hcond : MeasurableSet {p : Metric.sphere (0 : Space 3) 1 × ℝ | p.2 ≤ 4 * L} :=
        measurableSet_le measurable_snd measurable_const
      exact Measurable.ite hcond
        (measurable_const.mul (hflat_cont.comp hshift_cont).measurable.eNorm) measurable_const
    have hmain_int : (∫⁻ ν : Metric.sphere (0 : Space 3) 1, (∫⁻ s in Ici (L / 2), mainFn ν s)
        ∂(volume : Measure (Space 3)).toSphere) ≤
        ENNReal.ofReal (C₁ * L ^ 2) *
          eLpNorm (flattenedWaveSum Q (fun P => ((P.2 / (2 * L) : ℝ) : ℂ) * a P) (fun t => φ t) b)
            1 ((volume : Measure (Space 3)).toSphere.prod volume) := by
      have hflat_cont : Continuous (flattenedWaveSum Q (fun P => ((P.2 / (2 * L) : ℝ) : ℂ) * a P)
          (fun t => φ t) b) := by
        unfold flattenedWaveSum
        refine continuous_finset_sum_a3d Q fun P hP => ?_
        refine (continuous_const.mul ((hb_cd P hP).continuous.comp
          (continuous_subtypeVal.comp continuous_fst))).mul ?_
        refine φ.continuous.comp (continuous_snd.sub ?_)
        unfold piProj
        exact continuous_const.add (continuous_const.inner (continuous_subtypeVal.comp continuous_fst))
      rw [eLpNorm_one_eq_lintegral_eNorm hflat_cont.aestronglyMeasurable,
        lintegral_prod _ hflat_cont.measurable.eNorm.aemeasurable, ← lintegral_const_mul' _ _ (by simp)]
      refine lintegral_mono fun ν => ?_
      calc
        ∫⁻ s in Ici (L / 2), mainFn ν s
          ≤ ∫⁻ s : ℝ, ENNReal.ofReal (8 * L ^ 2) *
              ‖flattenedWaveSum Q (fun P => ((P.2 / (2 * L) : ℝ) : ℂ) * a P) (fun t => φ t) b
                (ν, s + inner ℝ y₀ (ν : Space 3))‖ₑ := by
            refine (setLIntegral_le_lintegral _ _).trans (lintegral_mono fun s => ?_)
            dsimp [mainFn]; split_ifs <;> simp
        _ = ENNReal.ofReal (C₁ * L ^ 2) *
              ∫⁻ s : ℝ, ‖flattenedWaveSum Q (fun P => ((P.2 / (2 * L) : ℝ) : ℂ) * a P) (fun t => φ t) b
                (ν, s + inner ℝ y₀ (ν : Space 3))‖ₑ := by
            dsimp [C₁]
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        _ = ENNReal.ofReal (C₁ * L ^ 2) *
              ∫⁻ t : ℝ, ‖flattenedWaveSum Q (fun P => ((P.2 / (2 * L) : ℝ) : ℂ) * a P) (fun t => φ t) b
                (ν, t)‖ₑ := by
            congr 1
            exact lintegral_add_right_eq_self
              (fun t : ℝ => ‖flattenedWaveSum Q (fun P => ((P.2 / (2 * L) : ℝ) : ℂ) * a P)
                (fun t => φ t) b (ν, t)‖ₑ) (inner ℝ y₀ (ν : Space 3))
    have herr_int : ∀ P ∈ Q, (∫⁻ s in Ici (L / 2), errP P s) ≤
        ENNReal.ofReal (C_ext_pt * 8 * L * (D + Z) ^ 8) := by
      intro P _
      have hsplit_e : ∀ s ∈ Ici (L / 2), errP P s ≤
          ENNReal.ofReal (C_ext_pt * L) * ENNReal.ofReal (s ^ (-2 : ℤ)) +
          ENNReal.ofReal (C_ext_pt * L * (D + Z) ^ 8) * ENNReal.ofReal ((1 + |s - P.2|) ^ (-2 : ℤ)) +
          ENNReal.ofReal (C_ext_pt * L * (D + Z) ^ 8) * ENNReal.ofReal ((1 + |s + P.2|) ^ (-2 : ℤ)) +
          ENNReal.ofReal (C_ext_pt * L * (D + Z) ^ 8) * ENNReal.ofReal (s ^ (-2 : ℤ)) := by
        intro s hs
        have hs1 : 1 ≤ s := by linarith [Set.mem_Ici.1 hs]
        have hs_pos : 0 < s := by linarith
        have hs32 : s ^ (-3 : ℤ) ≤ s ^ (-2 : ℤ) := by
          rw [zpow_neg, zpow_neg, show (3 : ℤ) = ((3 : ℕ) : ℤ) by rfl,
            show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, zpow_natCast, zpow_natCast]
          exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hs1 (by norm_num))
        dsimp [errP]
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 : C_ext_pt * L * s ^ (-3 : ℤ) ≤ C_ext_pt * L * s ^ (-2 : ℤ) :=
          mul_le_mul_of_nonneg_left hs32 (by positivity)
        linarith
      have hm1 : Measurable (fun s : ℝ => ENNReal.ofReal (s ^ (-2 : ℤ))) :=
        ENNReal.measurable_ofReal.comp (hm_zpow (-2))
      have hm2 : Measurable (fun s : ℝ => ENNReal.ofReal ((1 + |s - P.2|) ^ (-2 : ℤ))) :=
        ENNReal.measurable_ofReal.comp ((hm_zpow (-2)).comp
          (measurable_const.add (continuous_abs.measurable.comp (measurable_id.sub measurable_const))))
      have hm3 : Measurable (fun s : ℝ => ENNReal.ofReal ((1 + |s + P.2|) ^ (-2 : ℤ))) :=
        ENNReal.measurable_ofReal.comp ((hm_zpow (-2)).comp
          (measurable_const.add (continuous_abs.measurable.comp (measurable_id.add measurable_const))))
      have hI1 := lintegral_Ici_sq_inv_le (a := L / 2) (by linarith)
      have hI2 := (setLIntegral_le_lintegral (Ici (L / 2)) _).trans (lintegral_one_add_abs_sq_inv_le P.2)
      have hI3 : (∫⁻ s in Ici (L / 2), ENNReal.ofReal ((1 + |s + P.2|) ^ (-2 : ℤ))) ≤ ENNReal.ofReal 2 := by
        have hrew : (fun s : ℝ => ENNReal.ofReal ((1 + |s + P.2|) ^ (-2 : ℤ))) =
            fun s => ENNReal.ofReal ((1 + |s - (-P.2)|) ^ (-2 : ℤ)) := by ext s; simp [sub_neg_eq_add]
        rw [hrew]
        exact (setLIntegral_le_lintegral (Ici (L / 2)) _).trans (lintegral_one_add_abs_sq_inv_le (-P.2))
      have hm_t1 : Measurable (fun s : ℝ => ENNReal.ofReal (C_ext_pt * L) * ENNReal.ofReal (s ^ (-2 : ℤ))) :=
        measurable_const.mul hm1
      have hm_t2 : Measurable (fun s : ℝ => ENNReal.ofReal (C_ext_pt * L * (D + Z) ^ 8) *
          ENNReal.ofReal ((1 + |s - P.2|) ^ (-2 : ℤ))) := measurable_const.mul hm2
      have hm_t3 : Measurable (fun s : ℝ => ENNReal.ofReal (C_ext_pt * L * (D + Z) ^ 8) *
          ENNReal.ofReal ((1 + |s + P.2|) ^ (-2 : ℤ))) := measurable_const.mul hm3
      have hm_t12 : Measurable (fun s : ℝ =>
          ENNReal.ofReal (C_ext_pt * L) * ENNReal.ofReal (s ^ (-2 : ℤ)) +
          ENNReal.ofReal (C_ext_pt * L * (D + Z) ^ 8) * ENNReal.ofReal ((1 + |s - P.2|) ^ (-2 : ℤ))) :=
        hm_t1.add hm_t2
      have hm_t123 : Measurable (fun s : ℝ =>
          ENNReal.ofReal (C_ext_pt * L) * ENNReal.ofReal (s ^ (-2 : ℤ)) +
          ENNReal.ofReal (C_ext_pt * L * (D + Z) ^ 8) * ENNReal.ofReal ((1 + |s - P.2|) ^ (-2 : ℤ)) +
          ENNReal.ofReal (C_ext_pt * L * (D + Z) ^ 8) * ENNReal.ofReal ((1 + |s + P.2|) ^ (-2 : ℤ))) :=
        hm_t12.add hm_t3
      calc
        ∫⁻ s in Ici (L / 2), errP P s
          ≤ ∫⁻ s in Ici (L / 2),
              (ENNReal.ofReal (C_ext_pt * L) * ENNReal.ofReal (s ^ (-2 : ℤ)) +
               ENNReal.ofReal (C_ext_pt * L * (D + Z) ^ 8) * ENNReal.ofReal ((1 + |s - P.2|) ^ (-2 : ℤ)) +
               ENNReal.ofReal (C_ext_pt * L * (D + Z) ^ 8) * ENNReal.ofReal ((1 + |s + P.2|) ^ (-2 : ℤ)) +
               ENNReal.ofReal (C_ext_pt * L * (D + Z) ^ 8) * ENNReal.ofReal (s ^ (-2 : ℤ))) :=
            setLIntegral_mono' measurableSet_Ici hsplit_e
        _ = ENNReal.ofReal (C_ext_pt * L) * (∫⁻ s in Ici (L / 2), ENNReal.ofReal (s ^ (-2 : ℤ))) +
            ENNReal.ofReal (C_ext_pt * L * (D + Z) ^ 8) *
              (∫⁻ s in Ici (L / 2), ENNReal.ofReal ((1 + |s - P.2|) ^ (-2 : ℤ))) +
            ENNReal.ofReal (C_ext_pt * L * (D + Z) ^ 8) *
              (∫⁻ s in Ici (L / 2), ENNReal.ofReal ((1 + |s + P.2|) ^ (-2 : ℤ))) +
            ENNReal.ofReal (C_ext_pt * L * (D + Z) ^ 8) *
              (∫⁻ s in Ici (L / 2), ENNReal.ofReal (s ^ (-2 : ℤ))) := by
            have hadd_f : ∀ (f g : ℝ → ℝ≥0∞), Measurable f →
                (∫⁻ s in Ici (L / 2), (f s + g s)) =
                  (∫⁻ s in Ici (L / 2), f s) + (∫⁻ s in Ici (L / 2), g s) :=
              fun f g hf => lintegral_add_left hf g
            rw [hadd_f _ _ hm_t123, hadd_f _ _ hm_t12, hadd_f _ _ hm_t1,
              lintegral_const_mul _ hm1, lintegral_const_mul _ hm2,
              lintegral_const_mul _ hm3, lintegral_const_mul _ hm1]
        _ ≤ ENNReal.ofReal (C_ext_pt * L) * ENNReal.ofReal (L / 2)⁻¹ +
            ENNReal.ofReal (C_ext_pt * L * (D + Z) ^ 8) * ENNReal.ofReal 2 +
            ENNReal.ofReal (C_ext_pt * L * (D + Z) ^ 8) * ENNReal.ofReal 2 +
            ENNReal.ofReal (C_ext_pt * L * (D + Z) ^ 8) * ENNReal.ofReal (L / 2)⁻¹ :=
            add_le_add (add_le_add (add_le_add
              (mul_le_mul_of_nonneg_left hI1 zero_le)
              (mul_le_mul_of_nonneg_left hI2 zero_le))
              (mul_le_mul_of_nonneg_left hI3 zero_le))
              (mul_le_mul_of_nonneg_left hI1 zero_le)
        _ = ENNReal.ofReal (C_ext_pt * L * (L / 2)⁻¹ +
              C_ext_pt * L * (D + Z) ^ 8 * 2 +
              C_ext_pt * L * (D + Z) ^ 8 * 2 +
              C_ext_pt * L * (D + Z) ^ 8 * (L / 2)⁻¹) := by
            have hm_a : ENNReal.ofReal (C_ext_pt * L) * ENNReal.ofReal (L / 2)⁻¹ =
                ENNReal.ofReal (C_ext_pt * L * (L / 2)⁻¹) :=
              (ENNReal.ofReal_mul (by positivity)).symm
            have hm_b : ENNReal.ofReal (C_ext_pt * L * (D + Z) ^ 8) * ENNReal.ofReal 2 =
                ENNReal.ofReal (C_ext_pt * L * (D + Z) ^ 8 * 2) :=
              (ENNReal.ofReal_mul (by positivity)).symm
            have hm_c : ENNReal.ofReal (C_ext_pt * L * (D + Z) ^ 8) * ENNReal.ofReal (L / 2)⁻¹ =
                ENNReal.ofReal (C_ext_pt * L * (D + Z) ^ 8 * (L / 2)⁻¹) :=
              (ENNReal.ofReal_mul (by positivity)).symm
            rw [hm_a, hm_b, hm_c,
              ← ENNReal.ofReal_add (by positivity) (by positivity),
              ← ENNReal.ofReal_add (by positivity) (by positivity),
              ← ENNReal.ofReal_add (by positivity) (by positivity)]
        _ ≤ ENNReal.ofReal (C_ext_pt * 8 * L * (D + Z) ^ 8) := by
            refine ENNReal.ofReal_le_ofReal ?_
            have hinv_le : (L / 2)⁻¹ ≤ 1 := by
              rw [inv_le_one₀ (by linarith)]; linarith
            have hDZ8_ge1 : 1 ≤ (D + Z) ^ 8 := one_le_pow₀ hDZ_ge1
            have hnn_CL : 0 ≤ C_ext_pt * L := by positivity
            have hnn_CLD : 0 ≤ C_ext_pt * L * (D + Z) ^ 8 := by positivity
            have h1 : C_ext_pt * L * (L / 2)⁻¹ ≤ C_ext_pt * L * (D + Z) ^ 8 := by nlinarith
            have h2 : C_ext_pt * L * (D + Z) ^ 8 * (L / 2)⁻¹ ≤ C_ext_pt * L * (D + Z) ^ 8 := by nlinarith
            linarith
    calc
      ∫⁻ ν : Metric.sphere (0 : Space 3) 1,
          (∫⁻ s in Ici (L / 2), ENNReal.ofReal (s ^ 2) * ‖F_sum (y₀ + s • (ν : Space 3))‖ₑ)
        ∂(volume : Measure (Space 3)).toSphere
        ≤ ∫⁻ ν : Metric.sphere (0 : Space 3) 1,
            (∫⁻ s in Ici (L / 2), (mainFn ν s + ∑ P ∈ Q, errP P s))
          ∂(volume : Measure (Space 3)).toSphere :=
          lintegral_mono fun ν => setLIntegral_mono' measurableSet_Ici fun s hs => hpt_ext ν s hs
      _ = (∫⁻ ν : Metric.sphere (0 : Space 3) 1, (∫⁻ s in Ici (L / 2), mainFn ν s)
            ∂(volume : Measure (Space 3)).toSphere) +
          (∫⁻ ν : Metric.sphere (0 : Space 3) 1, (∑ P ∈ Q, ∫⁻ s in Ici (L / 2), errP P s)
            ∂(volume : Measure (Space 3)).toSphere) := by
          have hinner_split : ∀ ν : Metric.sphere (0 : Space 3) 1,
              (∫⁻ s in Ici (L / 2), (mainFn ν s + ∑ P ∈ Q, errP P s)) =
              (∫⁻ s in Ici (L / 2), mainFn ν s) + ∑ P ∈ Q, ∫⁻ s in Ici (L / 2), errP P s := by
            intro ν
            have hm_main_s : Measurable (fun s : ℝ => mainFn ν s) :=
              hmain_meas.comp (measurable_const.prodMk measurable_id)
            rw [lintegral_add_left hm_main_s,
              lintegral_finset_sum_a3d Q fun P _ => herr_meas P]
          simp_rw [hinner_split]
          exact lintegral_add_right _ measurable_const
      _ ≤ ENNReal.ofReal (C₁ * L ^ 2) *
            eLpNorm (flattenedWaveSum Q (fun P => ((P.2 / (2 * L) : ℝ) : ℂ) * a P) (fun t => φ t) b)
              1 ((volume : Measure (Space 3)).toSphere.prod volume) +
          ENNReal.ofReal (S_area * C_ext_pt * 8 * L * (D + Z) ^ 8 * (Q.card : ℝ)) := by
          refine add_le_add hmain_int ?_
          rw [lintegral_const]
          have hsum_le : (∑ P ∈ Q, ∫⁻ s in Ici (L / 2), errP P s) ≤
              ENNReal.ofReal (C_ext_pt * 8 * L * (D + Z) ^ 8 * (Q.card : ℝ)) := by
            calc
              _ ≤ ∑ _P ∈ Q, ENNReal.ofReal (C_ext_pt * 8 * L * (D + Z) ^ 8) :=
                  Finset.sum_le_sum herr_int
              _ = ENNReal.ofReal (C_ext_pt * 8 * L * (D + Z) ^ 8 * (Q.card : ℝ)) := by
                  rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
                    ← ENNReal.ofReal_mul (Nat.cast_nonneg _), mul_comm]
          have hS_eq : (volume : Measure (Space 3)).toSphere Set.univ = ENNReal.ofReal S_area := by
            dsimp [S_area]
            exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
          calc
            _ ≤ ENNReal.ofReal (C_ext_pt * 8 * L * (D + Z) ^ 8 * (Q.card : ℝ)) *
                ENNReal.ofReal S_area := by
                rw [hS_eq]; exact mul_le_mul_of_nonneg_right hsum_le zero_le
            _ = ENNReal.ofReal (S_area * C_ext_pt * 8 * L * (D + Z) ^ 8 * (Q.card : ℝ)) := by
                rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
  -- Combine Part 1 and Part 2!
  have hDZ_1_24 : (1 : ℝ) ≤ (D + Z) ^ 24 := one_le_pow₀ hDZ_ge1
  have hDZ_8_24 : (D + Z) ^ 8 ≤ (D + Z) ^ 24 := pow_le_pow_right₀ hDZ_ge1 (by norm_num)
  calc
    (∫⁻ x in Metric.ball y₀ (L / 2), ‖F_sum x‖ₑ) +
        (∫⁻ x in (Metric.ball y₀ (L / 2))ᶜ, ‖F_sum x‖ₑ)
      ≤ ENNReal.ofReal (C_in * L * (Q.card : ℝ)) +
        (ENNReal.ofReal (C₁ * L ^ 2) *
          eLpNorm (flattenedWaveSum Q (fun P => ((P.2 / (2 * L) : ℝ) : ℂ) * a P) (fun t => φ t) b)
            1 ((volume : Measure (Space 3)).toSphere.prod volume) +
        ENNReal.ofReal (S_area * C_ext_pt * 8 * L * (D + Z) ^ 8 * (Q.card : ℝ))) :=
        add_le_add hint_part hext_part
    _ = ENNReal.ofReal (C₁ * L ^ 2) *
          eLpNorm (flattenedWaveSum Q (fun P => ((P.2 / (2 * L) : ℝ) : ℂ) * a P) (fun t => φ t) b)
            1 ((volume : Measure (Space 3)).toSphere.prod volume) +
        (ENNReal.ofReal (C_in * L * (Q.card : ℝ)) +
          ENNReal.ofReal (S_area * C_ext_pt * 8 * L * (D + Z) ^ 8 * (Q.card : ℝ))) := by ring
    _ ≤ ENNReal.ofReal (C₁ * L ^ 2) *
          eLpNorm (flattenedWaveSum Q (fun P => ((P.2 / (2 * L) : ℝ) : ℂ) * a P) (fun t => φ t) b)
            1 ((volume : Measure (Space 3)).toSphere.prod volume) +
        ENNReal.ofReal (C₂ * L * (D + Z) ^ 24 * (Q.card : ℝ)) := by
        refine add_le_add le_rfl ?_
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 : C_in * L * (Q.card : ℝ) ≤ C_in * L * (D + Z) ^ 24 * (Q.card : ℝ) := by
          have hnn : 0 ≤ C_in * L * (Q.card : ℝ) := by positivity
          nlinarith
        have h2 : S_area * C_ext_pt * 8 * L * (D + Z) ^ 8 * (Q.card : ℝ) ≤
            S_area * C_ext_pt * 8 * L * (D + Z) ^ 24 * (Q.card : ℝ) := by
          have hnn : 0 ≤ S_area * C_ext_pt * 8 * L * (Q.card : ℝ) := by positivity
          nlinarith
        have hnn3 : 0 ≤ L * (D + Z) ^ 24 * (Q.card : ℝ) := by positivity
        dsimp [C₂]
        nlinarith

/-- **Proposition 6.3 (`prop:d3-assembly`, Global `L^2` Assembly in `ℝ³`)**:
Combines Step 1 (radius groups, dyadic chains, random grid shift), Step 2 (chain iteration
via Lemma 6.1, Lemma 6.2, and `child_deletion_count_le`), Step 3 (top-scale wide-contact
deletion via `wide_contact_deletion_count_le` and `sphere_shell_cube_count_le`), and
Step 4 (within-group and cross-group `L^2` orthogonality). -/
private lemma prop_6_3_global_L2_assembly
    (hMult : AvgProjMult3D)
    (c₀ C₀ : ℝ) (hc₀ : 0 < c₀) (hc₀C₀ : c₀ < C₀)
    (k : ℕ) (hk : 1 ≤ k) :
    ∃ (X_min C_disc C_L1 C_L2 : ℝ),
      2 ≤ X_min ∧ 0 < C_disc ∧ 0 < C_L1 ∧ 0 < C_L2 ∧
      ∀ (X_exp : Fin k → ℕ) (U : ℝ) (scales_p : Finset ℕ) (S : ℕ → Finset (Param 3)),
        (∀ i j : Fin k, i ≤ j → X_exp i ≤ X_exp j) →
        X_min ≤ (2 : ℝ) ^ (X_exp ⟨0, hk⟩) →
        2 ≤ U →
        2 * U ≤ ((2 : ℝ) ^ (X_exp ⟨0, hk⟩)) ^ ((1 : ℝ) / 10000000) →
        (∀ m ∈ scales_p, 20 * X_exp ⟨k - 1, Nat.sub_lt hk one_pos⟩ ≤ m) →
        (∀ m₁ ∈ scales_p, ∀ m₂ ∈ scales_p, m₁ ≠ m₂ → m₁ + 2 ≤ m₂ ∨ m₂ + 2 ≤ m₁) →
        (∀ m ∈ scales_p,
          IsParamSeparated 1 (S m) ∧
          (∀ P ∈ S m, (2 : ℝ) ^ m ≤ P.2 ∧ P.2 < 2 * (2 : ℝ) ^ m) ∧
          FrostmanBallBound (2 * U) ((2 : ℝ) ^ m) (S m)) →
        let P_all : Finset (Param 3) := scales_p.biUnion S
        let M₀ : ℝ := ∑ P ∈ P_all, P.2 ^ 2
        ∃ (v : Param 3) (P_ret : Finset (Param 3)),
          P_ret ⊆ P_all ∧
          (∑ P ∈ P_all \ P_ret, P.2 ^ 2) ≤
            C_disc * ((2 : ℝ) ^ (X_exp ⟨0, hk⟩)) ^ (-(1 : ℝ) / 1000000000) * M₀ ∧
          ∀ (i : Fin k) (h_amp : Param 3 → ℝ → Space 3 → ℂ),
            (∀ P ∈ P_ret, ∀ ρ : ℝ, ρ ∉ Icc c₀ C₀ → ∀ u, h_amp P ρ u = 0) →
            (∀ P ∈ P_ret, HasAmpBound 101000000000 (((2 : ℝ) ^ (X_exp i)) ^ ((1 : ℝ) / 2)) 1 (h_amp P)) →
            ∃ (g_tilde : Param 3 → Metric.sphere (0 : Space 3) 1 × ℝ → ℂ),
              (∀ P ∈ P_ret, ∀ ω_sph ρ, ρ ≤ 0 → g_tilde P (ω_sph, ρ) = 0) ∧
              (∀ P ∈ P_ret, Measurable (g_tilde P)) ∧
              (∀ P ∈ P_ret, Integrable (polarToFreq (g_tilde P)) volume ∧
                MemLp (polarToFreq (g_tilde P)) 2 volume) ∧
              (∑ P ∈ P_ret,
                eLpNorm (fun x =>
                  polarInvFourier (polarDensity P (h_amp P)) x - polarInvFourier (g_tilde P) x)
                  1 volume ≤
                ENNReal.ofReal (C_L1 * ((2 : ℝ) ^ (X_exp i)) ^ (-(1 : ℝ) / 1000000000) * M₀)) ∧
              ((eLpNorm (fun x => ∑ P ∈ P_ret, polarInvFourier (g_tilde P) x) 2 volume) ^ (2 : ℕ) ≤
                ENNReal.ofReal (C_L2 * M₀) +
                ENNReal.ofReal C_L2 *
                  ∑ m ∈ scales_p, ∑ idx ∈ activeIdx ((2 : ℝ) ^ (X_exp i)) v (S m ∩ P_ret),
                    (eLpNorm (fun p =>
                      ∑ P ∈ (S m ∩ P_ret).filter (fun P => P ∈ paramCube ((2 : ℝ) ^ (X_exp i)) v idx),
                        polarDensity P (h_amp P) p)
                      2 ((volume : Measure (Space 3)).toSphere.prod volume)) ^ (2 : ℕ)) := by
  obtain ⟨X_min, C_disc, C_L1, C_L2, hX, hCd, hCL1, hCL2, hCore⟩ :=
    Assembly3DProp63Assemble.prop_6_3_global_L2_assembly_core
      archimedes_sphere_integral child_deletion_count_le sphere_shell_cube_count_le
      (wide_contact_deletion_count_le hMult) exists_maximal_separated_sphere
      exists_good_grid_shift_general parent_frostman_bound slice_large_ball_bound
      polar_eLpNorm_two_eq c₀ C₀ hc₀ hc₀C₀ k hk
  refine ⟨X_min, C_disc, C_L1, C_L2, hX, hCd, hCL1, hCL2, ?_⟩
  intro X_exp U scales_p S h1 h2 h3 h4 h5 h6 h7
  obtain ⟨v, P_ret, hsub, hdisc, hbody⟩ := hCore X_exp U scales_p S h1 h2 h3 h4 h5 h6 h7
  refine ⟨v, P_ret, hsub, hdisc, fun i h_amp hsupp hamp => ?_⟩
  exact hbody i h_amp hsupp fun P hP => ⟨(hamp P hP).1, (hamp P hP).2.2.2⟩

private lemma zExp_mono (B : ℕ) : Monotone (zExp B) := by
  refine monotone_nat_of_le_succ fun n => ?_
  cases B with
  | zero =>
    cases n <;> simp [zExp]
  | succ b =>
    dsimp [zExp]
    nlinarith

set_option maxHeartbeats 800000 in
/-- **Section 6.4 Complete Multi-Scale High-Scale Assembly (`2^m > (max lam V₀)^M_cut`)**,
proved cleanly with ZERO sorries from `LocalIterRegimeI3DUniform`, `eq_6_2_cube_L1_bound`,
`prop_6_3_global_L2_assembly`, `halfWaveAtom_L1_le`, and `polar_L2_cube_eq_flattened`. -/
private lemma high_scales_level_set_bound_uniform
    (hIterU : LocalIterRegimeI3DUniform)
    (hMult : AvgProjMult3D)
    (χ : ℝ → ℂ)
    (hχ_smooth : ContDiff ℝ (∞ : WithTop ℕ∞) χ)
    (hχ_supp : HasCompactSupport χ)
    (hχ_pos : tsupport χ ⊆ Ioi (0 : ℝ))
    (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (k B_exp M_cut : ℕ)
    (hk1 : 1 ≤ k) (hB : 10000000000 ≤ B_exp)
    (hM_cut : M_cut = 1000000 * (zExp B_exp k + 1))
    (hk_decay : (1 / 2 : ℝ) * (2 / 3 : ℝ) ^ k ≤ δ / 8) :
    ∃ (V₀ C_high : ℝ), 2 ≤ V₀ ∧ 0 < C_high ∧
      ∀ (U : ℝ) (scales_high : Finset ℕ) (S : ℕ → Finset (Param 3))
        (a : Param 3 → ℂ) (lam : ℝ),
        2 ≤ U →
        (2 * U) ^ (1 / pCrit 3) ≤ lam →
        (∀ m ∈ scales_high, (max lam V₀) ^ M_cut < (2 : ℝ) ^ m) →
        (∀ m ∈ scales_high,
          IsParamSeparated 1 (S m) ∧
          (∀ P ∈ S m, (2 : ℝ) ^ m ≤ P.2 ∧ P.2 < 2 * (2 : ℝ) ^ m) ∧
          FrostmanBallBound (2 * U) ((2 : ℝ) ^ m) (S m)) →
        (∀ m ∈ scales_high, ∀ P ∈ S m, ‖a P‖ ≤ 1) →
        volume {x : Space 3 | lam / 2 ≤ ‖∑ m ∈ scales_high, ∑ P ∈ S m, a P * halfWaveAtom χ P x‖} ≤
          ENNReal.ofReal (C_high * lam ^ (-pCrit 3 * (1 - δ)) *
            ∑ m ∈ scales_high, ((2 : ℝ) ^ m) ^ 2 * ((S m).card : ℝ)) := by
  obtain ⟨c₀, C₀, hc₀, hc₀C₀, hχ_zero⟩ := exists_support_Icc_of_tsupport_Ioi χ hχ_supp hχ_pos
  obtain ⟨φ_chi, hφ_ft, hφ_supp, hφ_zero⟩ := exists_chi_profile χ hχ_smooth hχ_supp hχ_pos
  obtain ⟨C_iter, C_k, C_deriv, hC_iter_pos, hC_k_pos, hC_deriv_pos, hIter_body⟩ :=
    hIterU φ_chi hφ_supp hφ_zero k B_exp (δ / 8) hk1 (by omega) (by linarith) (by linarith)
  obtain ⟨C_FP, hC_FP_pos, hFP_L1⟩ := halfWaveAtom_L1_le χ hχ_smooth hχ_supp hχ_pos
  obtain ⟨C_62a, C_62b, hC_62a_pos, hC_62b_pos, h62⟩ :=
    eq_6_2_cube_L1_bound χ hχ_smooth hχ_supp hχ_pos φ_chi hφ_ft C_deriv hC_deriv_pos
  obtain ⟨X_min, C_disc, C_L1, C_L2, hX_min, hC_disc_pos, hC_L1_pos, hC_L2_pos, hProp63⟩ :=
    prop_6_3_global_L2_assembly hMult c₀ C₀ hc₀ hc₀C₀ k hk1
  obtain ⟨C_amp, hC_amp_ge1, hAmp_res⟩ :=
    exists_amp_rescale 101000000000 χ hχ_smooth hχ_supp C_deriv hC_deriv_pos
  have hC_amp_pos : 0 < C_amp := by linarith
  let V₀ : ℝ := max 4 X_min
  have hV₀_ge4 : 4 ≤ V₀ := le_max_left 4 X_min
  have hV₀_ge2 : 2 ≤ V₀ := by linarith
  have hX_min_le_V₀ : X_min ≤ V₀ := le_max_right 4 X_min
  obtain ⟨C_m, hC_m_pos, hC_m⟩ :=
    mStar_main_exponent_bound V₀ hV₀_ge2 hδ0 hδ1 le_rfl hC_k_pos hk_decay
  obtain ⟨C_s, hC_s_pos, hC_s⟩ :=
    step_L2_exponent_bound V₀ hV₀_ge2 hδ0 hδ1 le_rfl hC_k_pos
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  -- Helper: bound `V^{-10}` by `lam^{-pCrit 3 * (1 - δ)}` (for `lam ≥ 2`, `V ≥ max lam V₀`)
  have hVneg10 : ∀ (lam V : ℝ), 2 ≤ lam → lam ≤ V →
      lam⁻¹ * V ^ (-10 : ℝ) ≤ lam ^ (-pCrit 3 * (1 - δ)) := by
    intro lam V hlam2 hlamV
    have hlam_pos : 0 < lam := by linarith
    have hV_pos : 0 < V := by linarith
    have h1 : V ^ (-10 : ℝ) ≤ lam ^ (-10 : ℝ) := by
      rw [Real.rpow_neg hV_pos.le, Real.rpow_neg hlam_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hlam_pos _)
        (Real.rpow_le_rpow hlam_pos.le hlamV (by norm_num))
    calc
      lam⁻¹ * V ^ (-10 : ℝ) ≤ lam⁻¹ * lam ^ (-10 : ℝ) :=
        mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hlam_pos.le)
      _ = lam ^ (-1 : ℝ) * lam ^ (-10 : ℝ) := by rw [Real.rpow_neg_one]
      _ = lam ^ (-11 : ℝ) := by rw [← Real.rpow_add hlam_pos]; norm_num
      _ ≤ lam ^ (-pCrit 3 * (1 - δ)) := by
          refine Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ lam) ?_
          rw [pCrit_three]; linarith
  -- Single parity-class bound (threshold `lam / 4`)
  let C_par : ℝ :=
    16 * (4 * C_FP * C_disc) +
    16 * (C_62a * C_iter * (2 : ℝ) ^ (1 + C_k) * C_m + C_62b) +
    16 * ((k : ℝ) * C_amp * C_L1 * 4) +
    256 * ((k : ℝ) ^ 2 * C_amp ^ 2 * (4 * C_L2 + 4 * C_L2 * C_iter * (2 : ℝ) ^ (2 + C_k) * C_s))
  have hC_par_pos : 0 < C_par := by dsimp [C_par]; positivity
  have hsingle_parity : ∀ (U : ℝ) (scales_p : Finset ℕ) (S : ℕ → Finset (Param 3))
      (a : Param 3 → ℂ) (lam : ℝ),
      2 ≤ U →
      (2 * U) ^ (1 / pCrit 3) ≤ lam →
      (∀ m ∈ scales_p, (max lam V₀) ^ M_cut < (2 : ℝ) ^ m) →
      (∀ m₁ ∈ scales_p, ∀ m₂ ∈ scales_p, m₁ ≠ m₂ → m₁ + 2 ≤ m₂ ∨ m₂ + 2 ≤ m₁) →
      (∀ m ∈ scales_p,
        IsParamSeparated 1 (S m) ∧
        (∀ P ∈ S m, (2 : ℝ) ^ m ≤ P.2 ∧ P.2 < 2 * (2 : ℝ) ^ m) ∧
        FrostmanBallBound (2 * U) ((2 : ℝ) ^ m) (S m)) →
      (∀ m ∈ scales_p, ∀ P ∈ S m, ‖a P‖ ≤ 1) →
      volume {x : Space 3 | lam / 4 ≤ ‖∑ m ∈ scales_p, ∑ P ∈ S m, a P * halfWaveAtom χ P x‖} ≤
        ENNReal.ofReal (C_par * lam ^ (-pCrit 3 * (1 - δ)) *
          ∑ m ∈ scales_p, ((2 : ℝ) ^ m) ^ 2 * ((S m).card : ℝ)) := by
    intro U scales_p S a lam hU hlam hm_hi hpar hS ha
    have hlam2 : 2 ≤ lam := lam_ge_two_of_U hU hlam
    have hlam_pos : 0 < lam := by linarith
    set V_raw : ℝ := max lam V₀
    have hVraw4 : 4 ≤ V_raw := le_trans hV₀_ge4 (le_max_right lam V₀)
    have hVraw2 : 2 ≤ V_raw := by linarith
    have hVraw_pos : 0 < V_raw := by linarith
    let n_V : ℕ := Nat.floor (Real.log V_raw / Real.log 2) + 1
    let V : ℝ := (2 : ℝ) ^ n_V
    have hV_gt : V_raw < V := by
      have hlog_lt : Real.log V_raw / Real.log 2 < (n_V : ℝ) := by
        dsimp [n_V]; push_cast; exact Nat.lt_floor_add_one _
      have hmul : Real.log V_raw < (n_V : ℝ) * Real.log 2 := (div_lt_iff₀ hlog2_pos).1 hlog_lt
      have hexp := Real.exp_lt_exp.2 hmul
      rw [Real.exp_log hVraw_pos] at hexp
      have hpow : Real.exp ((n_V : ℝ) * Real.log 2) = V := by
        dsimp [V]
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
      rwa [hpow] at hexp
    have hV_le_2 : V ≤ 2 * V_raw := by
      have hlog_nn : 0 ≤ Real.log V_raw / Real.log 2 :=
        div_nonneg (Real.log_nonneg (by linarith)) hlog2_pos.le
      have hfl : (Nat.floor (Real.log V_raw / Real.log 2) : ℝ) ≤ Real.log V_raw / Real.log 2 :=
        Nat.floor_le hlog_nn
      have hmul : ((n_V : ℝ) - 1) * Real.log 2 ≤ Real.log V_raw := by
        have h1 : (n_V : ℝ) - 1 = (Nat.floor (Real.log V_raw / Real.log 2) : ℝ) := by
          dsimp [n_V]; push_cast; ring
        rw [h1]
        exact (le_div_iff₀ hlog2_pos).1 hfl
      have hadd : (n_V : ℝ) * Real.log 2 ≤ Real.log (2 * V_raw) := by
        rw [Real.log_mul (by norm_num) hVraw_pos.ne']
        linarith
      have hexp := Real.exp_le_exp.2 hadd
      rw [Real.exp_log (by linarith)] at hexp
      have hpow : Real.exp ((n_V : ℝ) * Real.log 2) = V := by
        dsimp [V]
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
      rwa [hpow] at hexp
    have hV4 : 4 ≤ V := le_trans hVraw4 hV_gt.le
    have hV2 : 2 ≤ V := by linarith
    have hV1 : 1 ≤ V := by linarith
    have hV_pos : 0 < V := by linarith
    have hV_le_sq : V ≤ V_raw ^ 2 := by nlinarith
    have hlam_le_V : lam ≤ V := le_trans (le_max_left lam V₀) hV_gt.le
    have hlLog_V_le : lLog V ≤ 2 * lLog V_raw := by
      unfold lLog
      have h1 : 2 + V ≤ (2 + V_raw) ^ 2 := by nlinarith
      have h2 : Real.log (2 + V) ≤ Real.log ((2 + V_raw) ^ 2) :=
        Real.log_le_log (by linarith) h1
      rw [Real.log_pow] at h2
      push_cast at h2
      linarith
    -- Apply `hIter_body` at `V` and `E = V^(1/2)`
    let E : ℝ := V ^ ((1 : ℝ) / 2)
    have hE1 : 1 ≤ E := by
      dsimp [E]; simpa using Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 1) hV1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have hE4 : E ≤ V ^ (4 : ℕ) := by
      dsimp [E]
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hV1 (by norm_num)
    obtain ⟨D_sc, X_sc, Z_sc, hZ0, hrec, hIter_v⟩ := hIter_body V E hV2 hE1 hE4
    obtain ⟨hZ_pow, hDX_pow⟩ := iter_scales_eq_pow hZ0 hrec
    -- Define dyadic exponents `X_exp i` so `X_sc i.succ = 2 ^ (X_exp i)`
    let X_exp : Fin k → ℕ := fun i => n_V * (2 * B_exp * (1 + zExp B_exp i.val))
    have hX_eq_pow : ∀ i : Fin k, X_sc i.succ = (2 : ℝ) ^ (X_exp i) := by
      intro i
      rw [(hDX_pow i).2]
      dsimp [V, X_exp]
      rw [← pow_mul]
    have hD_eq_sqrt : ∀ i : Fin k, D_sc i.succ = ((2 : ℝ) ^ (X_exp i)) ^ ((1 : ℝ) / 2) := by
      intro i
      rw [← hX_eq_pow i, (hrec i).2.1]
      have hDnn : 0 ≤ D_sc i.succ := by
        rw [(hDX_pow i).1]; positivity
      rw [← Real.rpow_two, ← Real.rpow_mul hDnn]
      norm_num
    have hX_mono : ∀ i j : Fin k, i ≤ j → X_exp i ≤ X_exp j := by
      intro i j hij
      dsimp [X_exp]
      refine Nat.mul_le_mul_left n_V (Nat.mul_le_mul_left (2 * B_exp) ?_)
      exact Nat.add_le_add_left (zExp_mono B_exp hij) 1
    have hX0_ge_V : V ≤ (2 : ℝ) ^ (X_exp ⟨0, hk1⟩) := by
      rw [← hX_eq_pow ⟨0, hk1⟩, (hDX_pow ⟨0, hk1⟩).2]
      have h1 : 1 ≤ 2 * B_exp * (1 + zExp B_exp 0) := by
        have hB1 : 1 ≤ B_exp := by omega
        nlinarith
      calc V = V ^ 1 := (pow_one V).symm
        _ ≤ V ^ (2 * B_exp * (1 + zExp B_exp 0)) := pow_le_pow_right₀ hV1 h1
    have hXmin_le : X_min ≤ (2 : ℝ) ^ (X_exp ⟨0, hk1⟩) :=
      le_trans hX_min_le_V₀ (le_trans (le_max_right lam V₀) (le_trans hV_gt.le hX0_ge_V))
    have h2U_le : 2 * U ≤ ((2 : ℝ) ^ (X_exp ⟨0, hk1⟩)) ^ ((1 : ℝ) / 10000000) := by
      have h1 : 2 * U ≤ V ^ ((3 : ℝ) / 2) := two_mul_U_le_V_rpow hU hlam hlam_le_V
      have h2 : (2 : ℝ) ^ (X_exp ⟨0, hk1⟩) = V ^ (2 * B_exp * (1 + zExp B_exp 0)) := by
        rw [← hX_eq_pow ⟨0, hk1⟩, (hDX_pow ⟨0, hk1⟩).2]
      rw [h2, ← Real.rpow_natCast, ← Real.rpow_mul hV_pos.le]
      refine h1.trans (Real.rpow_le_rpow_of_exponent_le hV1 ?_)
      have hB_r : (10000000000 : ℝ) ≤ (B_exp : ℝ) := by exact_mod_cast hB
      have hz0 : zExp B_exp 0 = 0 := rfl
      rw [hz0]
      push_cast
      linarith
    -- Every `m ∈ scales_p` satisfies `V ^ (500000 * (zExp B_exp k + 1)) < 2^m`
    have hm_gt_V : ∀ m ∈ scales_p, V ^ (500000 * (zExp B_exp k + 1)) < (2 : ℝ) ^ m := by
      intro m hm
      have h1 := hm_hi m hm
      have hM2 : M_cut = 2 * (500000 * (zExp B_exp k + 1)) := by rw [hM_cut]; ring
      rw [hM2, pow_mul] at h1
      have h2 : V ^ (500000 * (zExp B_exp k + 1)) ≤ (V_raw ^ 2) ^ (500000 * (zExp B_exp k + 1)) :=
        pow_le_pow_left₀ hV_pos.le hV_le_sq _
      exact lt_of_le_of_lt h2 h1
    have hm_ge_20X : ∀ m ∈ scales_p, 20 * X_exp ⟨k - 1, Nat.sub_lt hk1 one_pos⟩ ≤ m := by
      intro m hm
      have hlt := hm_gt_V m hm
      have hpow_lt : (2 : ℝ) ^ (n_V * (500000 * (zExp B_exp k + 1))) < (2 : ℝ) ^ m := by
        dsimp [V] at hlt
        rwa [← pow_mul] at hlt
      have hexp_lt : n_V * (500000 * (zExp B_exp k + 1)) < m :=
        (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 hpow_lt
      have hzk_eq : zExp B_exp k = 2 + 2 * B_exp * (1 + zExp B_exp (k - 1)) := by
        have hk_eq : k = (k - 1) + 1 := by omega
        conv_lhs => rw [hk_eq]
        rfl
      have hle : 20 * (2 * B_exp * (1 + zExp B_exp (k - 1))) ≤ 500000 * (zExp B_exp k + 1) := by
        omega
      dsimp [X_exp]
      have hmul : 20 * (n_V * (2 * B_exp * (1 + zExp B_exp (k - 1)))) =
          n_V * (20 * (2 * B_exp * (1 + zExp B_exp (k - 1)))) := by ring
      have := Nat.mul_le_mul_left n_V hle
      omega
    -- Pairwise disjointness of `S m` across `scales_p`
    have hS_disj : PairwiseDisjoint (scales_p : Set ℕ) S := by
      intro m₁ hm₁ m₂ hm₂ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro P hP1 hP2
      have hr1 := (hS m₁ hm₁).2.1 P hP1
      have hr2 := (hS m₂ hm₂).2.1 P hP2
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h2m : 2 * (2 : ℝ) ^ m₁ ≤ (2 : ℝ) ^ m₂ := by
          have : (2 : ℝ) ^ (m₁ + 1) ≤ (2 : ℝ) ^ m₂ :=
            pow_le_pow_right₀ (by norm_num) (Nat.succ_le_of_lt hlt)
          rw [pow_succ'] at this; exact this
        linarith
      · have h2m : 2 * (2 : ℝ) ^ m₂ ≤ (2 : ℝ) ^ m₁ := by
          have : (2 : ℝ) ^ (m₂ + 1) ≤ (2 : ℝ) ^ m₁ :=
            pow_le_pow_right₀ (by norm_num) (Nat.succ_le_of_lt hgt)
          rw [pow_succ'] at this; exact this
        linarith
    let P_all : Finset (Param 3) := scales_p.biUnion S
    let M₀ : ℝ := ∑ P ∈ P_all, P.2 ^ 2
    let W_tot : ℝ := ∑ m ∈ scales_p, ((2 : ℝ) ^ m) ^ 2 * ((S m).card : ℝ)
    have hW_tot_nn : 0 ≤ W_tot := Finset.sum_nonneg fun _ _ => by positivity
    have hM₀_nn : 0 ≤ M₀ := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hM₀_le : M₀ ≤ 4 * W_tot := by
      dsimp [M₀, P_all, W_tot]
      rw [Finset.sum_biUnion hS_disj, Finset.mul_sum]
      refine Finset.sum_le_sum fun m hm => ?_
      calc
        ∑ P ∈ S m, P.2 ^ 2 ≤ ∑ _P ∈ S m, (4 * ((2 : ℝ) ^ m) ^ 2) := by
          refine Finset.sum_le_sum fun P hP => ?_
          have hr := (hS m hm).2.1 P hP
          have h2m_nn : (0 : ℝ) ≤ (2 : ℝ) ^ m := by positivity
          nlinarith
        _ = 4 * (((2 : ℝ) ^ m) ^ 2 * ((S m).card : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
    -- Invoke Proposition 6.3 to get common shift `v` and retained set `P_ret`
    obtain ⟨v, P_ret, hPret_sub, hdisc_bound, hAsm⟩ :=
      hProp63 X_exp U scales_p S hX_mono hXmin_le hU h2U_le hm_ge_20X hpar hS
    -- Helper: `X_i ^ (-10⁻⁹) ≤ V ^ (-10)` for every `i : Fin k`
    have hXi_neg : ∀ i : Fin k, ((2 : ℝ) ^ (X_exp i)) ^ (-(1 : ℝ) / 1000000000) ≤ V ^ (-10 : ℝ) := by
      intro i
      have h1 : (2 : ℝ) ^ (X_exp i) = V ^ (2 * B_exp * (1 + zExp B_exp i.val)) := by
        rw [← hX_eq_pow i, (hDX_pow i).2]
      rw [h1, ← Real.rpow_natCast, ← Real.rpow_mul hV_pos.le]
      refine Real.rpow_le_rpow_of_exponent_le hV1 ?_
      have hge : 2 * 10000000000 ≤ 2 * B_exp * (1 + zExp B_exp i.val) := by
        have h1z : 1 ≤ 1 + zExp B_exp i.val := by omega
        calc 2 * 10000000000 ≤ 2 * B_exp := by omega
          _ = 2 * B_exp * 1 := (mul_one _).symm
          _ ≤ 2 * B_exp * (1 + zExp B_exp i.val) := Nat.mul_le_mul_left _ h1z
      have hge_r : (20000000000 : ℝ) ≤ ((2 * B_exp * (1 + zExp B_exp i.val) : ℕ) : ℝ) := by
        exact_mod_cast hge
      linarith
    -- For each slice `m ∈ scales_p`, invoke `hIter_v` on `S m ∩ P_ret` with normalized coefficients
    have hIter_slice : ∀ m ∈ scales_p,
        ∃ b : Fin (k + 1) → Param 3 → Space 3 → ℂ,
          (∀ P u, b 0 P u = 1) ∧
          (∀ j : Fin (k + 1), ∀ P : Param 3, ContDiff ℝ (∞ : WithTop ℕ∞) (b j P)) ∧
          (∀ j : Fin (k + 1), ∀ P u, ‖b j P u‖ ≤ 1) ∧
          (∀ d_ord : ℕ, ∀ j : Fin (k + 1), ∀ P : Param 3, ∀ u : Space 3,
            u ∈ unitSphere 3 → ‖iteratedFDeriv ℝ d_ord (b j P) u‖ ≤ C_deriv d_ord * D_sc j ^ d_ord) ∧
          (∑ idx ∈ activeIdx (Z_sc (Fin.last k)) v (S m ∩ P_ret),
            eLpNorm
              (flattenedWaveSum ((S m ∩ P_ret).filter (fun P => P ∈ paramCube (Z_sc (Fin.last k)) v idx))
                (fun P => ((P.2 / (2 * (2 : ℝ) ^ m) : ℝ) : ℂ) * a P) (fun t => φ_chi t) (b (Fin.last k)))
              1 ((volume : Measure (Space 3)).toSphere.prod volume) ≤
            ENNReal.ofReal (C_iter * V ^ (δ / 8) * lLog V ^ C_k * mStar 3 E k * ((S m).card : ℝ))) ∧
          (∀ i : Fin k,
            ∑ idx ∈ activeIdx (X_sc i.succ) v (S m ∩ P_ret),
              (eLpNorm
                (flattenedWaveSum ((S m ∩ P_ret).filter (fun P => P ∈ paramCube (X_sc i.succ) v idx))
                  (fun P => ((P.2 / (2 * (2 : ℝ) ^ m) : ℝ) : ℂ) * a P) (fun t => φ_chi t)
                  (fun P u => b i.castSucc P u - b i.succ P u))
                2 ((volume : Measure (Space 3)).toSphere.prod volume)) ^ (2 : ℕ) ≤
              ENNReal.ofReal (C_iter * V ^ (δ / 8) * lLog V ^ C_k * E * ((S m).card : ℝ))) := by
      intro m hm
      have hsep_sub : IsParamSeparated 1 (S m ∩ P_ret) := fun P hP Q hQ hne =>
        (hS m hm).1 P (Finset.mem_inter.1 hP).1 Q (Finset.mem_inter.1 hQ).1 hne
      have hanorm_le : ∀ P ∈ S m ∩ P_ret,
          ‖((P.2 / (2 * (2 : ℝ) ^ m) : ℝ) : ℂ) * a P‖ ≤ 1 := by
        intro P hP
        have hPm := (Finset.mem_inter.1 hP).1
        exact norm_a_norm_le_one (by positivity) ((hS m hm).2.1 P hPm).1 ((hS m hm).2.1 P hPm).2
          (ha m hm P hPm)
      obtain ⟨b, hb0, hbsm, hbnorm, hbderiv, hbL1, hbL2⟩ :=
        hIter_v v (S m ∩ P_ret) (fun P => ((P.2 / (2 * (2 : ℝ) ^ m) : ℝ) : ℂ) * a P) hsep_sub hanorm_le
      have hZk_pos : 0 < Z_sc (Fin.last k) := by rw [hZ_pow]; positivity
      have hcard_le : ((S m ∩ P_ret).card : ℝ) ≤ ((S m).card : ℝ) :=
        Nat.cast_le.2 (Finset.card_le_card Finset.inter_subset_left)
      have hE_pos : 0 < E := Real.rpow_pos_of_pos hV_pos _
      have hmStar_nn : 0 ≤ mStar 3 E k := by
        rw [mStar_closed_form (le_rfl : 3 ≤ 3) hE_pos k]
        exact Real.rpow_nonneg hE_pos.le _
      have hlLogV_nn : 0 ≤ lLog V ^ C_k := Real.rpow_nonneg (lLog_pos_of_nonneg hV_pos.le).le _
      refine ⟨b, hb0, hbsm, hbnorm, hbderiv, ?_, ?_⟩
      · rw [← tsum_flattenedWaveSum_L1_eq_sum hZk_pos]
        exact hbL1.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hcard_le (by positivity)))
      · intro i
        have hXi_pos : 0 < X_sc i.succ := by rw [(hDX_pow i).2]; positivity
        rw [← tsum_flattenedWaveSum_L2_eq_sum hXi_pos]
        exact (hbL2 i).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hcard_le (by positivity)))
    let b_sl : ℕ → Fin (k + 1) → Param 3 → Space 3 → ℂ := fun m =>
      if hm : m ∈ scales_p then Classical.choose (hIter_slice m hm) else fun _ _ _ => 1
    have hb_sl_spec : ∀ m (hm : m ∈ scales_p),
        (∀ P u, b_sl m 0 P u = 1) ∧
        (∀ j : Fin (k + 1), ∀ P : Param 3, ContDiff ℝ (∞ : WithTop ℕ∞) (b_sl m j P)) ∧
        (∀ j : Fin (k + 1), ∀ P u, ‖b_sl m j P u‖ ≤ 1) ∧
        (∀ d_ord : ℕ, ∀ j : Fin (k + 1), ∀ P : Param 3, ∀ u : Space 3,
          u ∈ unitSphere 3 → ‖iteratedFDeriv ℝ d_ord (b_sl m j P) u‖ ≤ C_deriv d_ord * D_sc j ^ d_ord) ∧
        (∑ idx ∈ activeIdx (Z_sc (Fin.last k)) v (S m ∩ P_ret),
          eLpNorm
            (flattenedWaveSum ((S m ∩ P_ret).filter (fun P => P ∈ paramCube (Z_sc (Fin.last k)) v idx))
              (fun P => ((P.2 / (2 * (2 : ℝ) ^ m) : ℝ) : ℂ) * a P) (fun t => φ_chi t) (b_sl m (Fin.last k)))
            1 ((volume : Measure (Space 3)).toSphere.prod volume) ≤
          ENNReal.ofReal (C_iter * V ^ (δ / 8) * lLog V ^ C_k * mStar 3 E k * ((S m).card : ℝ))) ∧
        (∀ i : Fin k,
          ∑ idx ∈ activeIdx (X_sc i.succ) v (S m ∩ P_ret),
            (eLpNorm
              (flattenedWaveSum ((S m ∩ P_ret).filter (fun P => P ∈ paramCube (X_sc i.succ) v idx))
                (fun P => ((P.2 / (2 * (2 : ℝ) ^ m) : ℝ) : ℂ) * a P) (fun t => φ_chi t)
                (fun P u => b_sl m i.castSucc P u - b_sl m i.succ P u))
              2 ((volume : Measure (Space 3)).toSphere.prod volume)) ^ (2 : ℕ) ≤
            ENNReal.ofReal (C_iter * V ^ (δ / 8) * lLog V ^ C_k * E * ((S m).card : ℝ))) := by
      intro m hm
      simp only [b_sl, hm, ↓reduceDIte]
      exact Classical.choose_spec (hIter_slice m hm)
    -- Glue `b_sl` across disjoint `S m` into a single `b_all` on `P_all`
    let scaleOf : Param 3 → ℕ := fun P =>
      if h : ∃ m ∈ scales_p, P ∈ S m then Classical.choose h else 0
    have hscaleOf_eq : ∀ m ∈ scales_p, ∀ P ∈ S m, scaleOf P = m := by
      intro m hm P hP
      have hex : ∃ m' ∈ scales_p, P ∈ S m' := ⟨m, hm, hP⟩
      simp only [scaleOf, hex, ↓reduceDIte]
      have hspec := Classical.choose_spec hex
      by_contra hne
      exact Finset.disjoint_left.1 (hS_disj hspec.1 hm hne) hspec.2 hP
    let b_all : Fin (k + 1) → Param 3 → Space 3 → ℂ := fun j P u => b_sl (scaleOf P) j P u
    have hb_all_on : ∀ m ∈ scales_p, ∀ P ∈ S m, ∀ j u, b_all j P u = b_sl m j P u := by
      intro m hm P hP j u
      simp [b_all, hscaleOf_eq m hm P hP]
    -- Apply Proposition 6.3 (`hAsm`) for each `i : Fin k` to rescaled amplitudes `h_scaled i`
    let h_scaled : Fin k → Param 3 → ℝ → Space 3 → ℂ := fun i P ρ u =>
      ((C_amp⁻¹ : ℝ) : ℂ) * (a P * χ ρ * (b_all i.castSucc P u - b_all i.succ P u))
    have hAsm_i : ∀ i : Fin k,
        ∃ g_tilde : Param 3 → Metric.sphere (0 : Space 3) 1 × ℝ → ℂ,
          (∑ P ∈ P_ret,
            eLpNorm (fun x =>
              polarInvFourier (polarDensity P (h_scaled i P)) x - polarInvFourier (g_tilde P) x)
              1 volume ≤
            ENNReal.ofReal (C_L1 * ((2 : ℝ) ^ (X_exp i)) ^ (-(1 : ℝ) / 1000000000) * M₀)) ∧
          ((eLpNorm (fun x => ∑ P ∈ P_ret, polarInvFourier (g_tilde P) x) 2 volume) ^ (2 : ℕ) ≤
            ENNReal.ofReal (C_L2 * M₀) +
            ENNReal.ofReal C_L2 *
              ∑ m ∈ scales_p, ∑ idx ∈ activeIdx ((2 : ℝ) ^ (X_exp i)) v (S m ∩ P_ret),
                (eLpNorm (fun p =>
                  ∑ P ∈ (S m ∩ P_ret).filter (fun P => P ∈ paramCube ((2 : ℝ) ^ (X_exp i)) v idx),
                    polarDensity P (h_scaled i P) p)
                  2 ((volume : Measure (Space 3)).toSphere.prod volume)) ^ (2 : ℕ)) := by
      intro i
      have hsupp_i : ∀ P ∈ P_ret, ∀ ρ : ℝ, ρ ∉ Icc c₀ C₀ → ∀ u, h_scaled i P ρ u = 0 := by
        intro P _ ρ hρ u
        simp [h_scaled, hχ_zero ρ hρ]
      have hamp_i : ∀ P ∈ P_ret,
          HasAmpBound 101000000000 (((2 : ℝ) ^ (X_exp i)) ^ ((1 : ℝ) / 2)) 1 (h_scaled i P) := by
        intro P hP
        obtain ⟨m, hm, hPm⟩ := Finset.mem_biUnion.1 (hPret_sub hP)
        have hsc : scaleOf P = m := hscaleOf_eq m hm P hPm
        have hspec := hb_sl_spec m hm
        rw [← hD_eq_sqrt i]
        have hD_ge1 : 1 ≤ D_sc i.succ := by
          rw [(hDX_pow i).1]; exact one_le_pow_of_one_le hV1 _
        refine hAmp_res (D_sc i.succ) (a P) (b_all i.castSucc P) (b_all i.succ P) hD_ge1
          (ha m hm P hPm) (by simpa [b_all, hsc] using hspec.2.1 i.castSucc P)
          (by simpa [b_all, hsc] using hspec.2.1 i.succ P) ?_
        intro j _ u hu
        refine ⟨?_, ?_⟩
        · simp only [b_all, hsc]
          rcases Nat.eq_zero_or_pos i.val with h0 | hpos
          · have hcast0 : i.castSucc = 0 := Fin.ext h0
            rw [hcast0]
            have hb1 : b_sl m 0 P = fun _ => (1 : ℂ) := funext (hspec.1 P)
            rw [hb1]
            cases j with
            | zero =>
              have h0d := hspec.2.2.2.1 0 0 P u hu
              rw [hb1, pow_zero, mul_one] at h0d
              simpa [pow_zero] using h0d
            | succ n =>
              rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero n), Pi.zero_apply, norm_zero]
              exact mul_nonneg (hC_deriv_pos _).le (pow_nonneg (by linarith) _)
          · have hi_lt : i.val - 1 < k := by omega
            have hpred_eq : i.castSucc = (⟨i.val - 1, hi_lt⟩ : Fin k).succ := by
              apply Fin.ext
              simp only [Fin.val_castSucc, Fin.val_succ]
              omega
            have hD_le : D_sc i.castSucc ≤ D_sc i.succ := by
              rw [hpred_eq, (hDX_pow ⟨i.val - 1, hi_lt⟩).1, (hDX_pow i).1]
              refine pow_le_pow_right₀ hV1 (Nat.mul_le_mul_left B_exp ?_)
              exact Nat.add_le_add_left (zExp_mono B_exp (by dsimp only; omega)) 1
            have h0d := hspec.2.2.2.1 j i.castSucc P u hu
            have hD_nn : 0 ≤ D_sc i.castSucc := by
              rw [hpred_eq, (hDX_pow ⟨i.val - 1, hi_lt⟩).1]; positivity
            exact h0d.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hD_nn hD_le j)
              (hC_deriv_pos j).le)
        · simp only [b_all, hsc]
          exact hspec.2.2.2.1 j i.succ P u hu
      obtain ⟨gt, _, _, _, hL1_i, hL2_i⟩ := hAsm i (h_scaled i) hsupp_i hamp_i
      exact ⟨gt, hL1_i, hL2_i⟩
    let g_t : Fin k → Param 3 → Metric.sphere (0 : Space 3) 1 × ℝ → ℂ :=
      fun i => Classical.choose (hAsm_i i)
    have hg_t_spec : ∀ i : Fin k,
        (∑ P ∈ P_ret,
          eLpNorm (fun x =>
            polarInvFourier (polarDensity P (h_scaled i P)) x - polarInvFourier (g_t i P) x)
            1 volume ≤
          ENNReal.ofReal (C_L1 * ((2 : ℝ) ^ (X_exp i)) ^ (-(1 : ℝ) / 1000000000) * M₀)) ∧
        ((eLpNorm (fun x => ∑ P ∈ P_ret, polarInvFourier (g_t i P) x) 2 volume) ^ (2 : ℕ) ≤
          ENNReal.ofReal (C_L2 * M₀) +
          ENNReal.ofReal C_L2 *
            ∑ m ∈ scales_p, ∑ idx ∈ activeIdx ((2 : ℝ) ^ (X_exp i)) v (S m ∩ P_ret),
              (eLpNorm (fun p =>
                ∑ P ∈ (S m ∩ P_ret).filter (fun P => P ∈ paramCube ((2 : ℝ) ^ (X_exp i)) v idx),
                  polarDensity P (h_scaled i P) p)
                2 ((volume : Measure (Space 3)).toSphere.prod volume)) ^ (2 : ℕ)) :=
      fun i => Classical.choose_spec (hAsm_i i)
    -- Define the 4 pieces of the global decomposition (Section 6.4)
    let F_disc : Space 3 → ℂ := fun x => ∑ P ∈ P_all \ P_ret, a P * halfWaveAtom χ P x
    let F_G1 : Space 3 → ℂ := fun x =>
      ∑ m ∈ scales_p, ∑ idx ∈ activeIdx (Z_sc (Fin.last k)) v (S m ∩ P_ret),
        ∑ P ∈ (S m ∩ P_ret).filter (fun P => P ∈ paramCube (Z_sc (Fin.last k)) v idx),
          polarInvFourier (polarDensity P (fun ρ u => a P * χ ρ * b_sl m (Fin.last k) P u)) x
    let F_diff : Space 3 → ℂ := fun x =>
      ∑ i : Fin k, ∑ P ∈ P_ret,
        ((C_amp : ℂ) * (polarInvFourier (polarDensity P (h_scaled i P)) x -
          polarInvFourier (g_t i P) x))
    let F_G2 : Space 3 → ℂ := fun x =>
      ∑ i : Fin k, (C_amp : ℂ) * ∑ P ∈ P_ret, polarInvFourier (g_t i P) x
    -- Pointwise exact identity: `∑_m ∑_{P ∈ S m} a P * F_P^χ = F_disc + F_G1 + F_diff + F_G2`
    have hsplit_pt : ∀ x : Space 3,
        (∑ m ∈ scales_p, ∑ P ∈ S m, a P * halfWaveAtom χ P x) =
          F_disc x + F_G1 x + F_diff x + F_G2 x := by
      intro x
      have htot : (∑ m ∈ scales_p, ∑ P ∈ S m, a P * halfWaveAtom χ P x) =
          F_disc x + ∑ P ∈ P_ret, a P * halfWaveAtom χ P x := by
        rw [← Finset.sum_biUnion hS_disj]
        exact (Finset.sum_sdiff hPret_sub).symm
      have hG1_eq : F_G1 x = ∑ P ∈ P_ret,
          polarInvFourier (polarDensity P (fun ρ u => a P * χ ρ * b_all (Fin.last k) P u)) x := by
        have hpart_m : ∀ m ∈ scales_p,
            (∑ idx ∈ activeIdx (Z_sc (Fin.last k)) v (S m ∩ P_ret),
              ∑ P ∈ (S m ∩ P_ret).filter (fun P => P ∈ paramCube (Z_sc (Fin.last k)) v idx),
                polarInvFourier (polarDensity P (fun ρ u => a P * χ ρ * b_sl m (Fin.last k) P u)) x) =
            ∑ P ∈ S m ∩ P_ret,
              polarInvFourier (polarDensity P (fun ρ u => a P * χ ρ * b_all (Fin.last k) P u)) x := by
          intro m hm
          have hZk_pos : 0 < Z_sc (Fin.last k) := by rw [hZ_pow]; positivity
          have hfib : (∑ idx ∈ activeIdx (Z_sc (Fin.last k)) v (S m ∩ P_ret),
              ∑ P ∈ (S m ∩ P_ret).filter (fun P => P ∈ paramCube (Z_sc (Fin.last k)) v idx),
                polarInvFourier (polarDensity P (fun ρ u => a P * χ ρ * b_sl m (Fin.last k) P u)) x) =
              ∑ P ∈ S m ∩ P_ret,
                polarInvFourier (polarDensity P (fun ρ u => a P * χ ρ * b_sl m (Fin.last k) P u)) x := by
            unfold activeIdx
            rw [← Finset.sum_fiberwise_of_maps_to
              (fun P hP => Finset.mem_image_of_mem (cubeIdxOf (Z_sc (Fin.last k)) v) hP)]
            refine Finset.sum_congr rfl fun idx _ => Finset.sum_congr ?_ (fun _ _ => rfl)
            ext P
            simp only [Finset.mem_filter, mem_paramCube_iff_cubeIdxOf hZk_pos v P idx]
          rw [hfib]
          refine Finset.sum_congr rfl fun P hP => ?_
          have hPm : P ∈ S m := (Finset.mem_inter.1 hP).1
          congr 1; funext p; unfold polarDensity
          dsimp only
          rw [hb_all_on m hm P hPm]
        dsimp [F_G1]
        rw [Finset.sum_congr rfl hpart_m]
        have hdisj_inter : PairwiseDisjoint (scales_p : Set ℕ) (fun m => S m ∩ P_ret) :=
          fun m₁ hm₁ m₂ hm₂ hne =>
            (hS_disj hm₁ hm₂ hne).mono Finset.inter_subset_left Finset.inter_subset_left
        rw [← Finset.sum_biUnion hdisj_inter]
        have hbi : scales_p.biUnion (fun m => S m ∩ P_ret) = P_ret := by
          ext P
          simp only [Finset.mem_biUnion, Finset.mem_inter]
          constructor
          · rintro ⟨_, _, _, hP⟩; exact hP
          · intro hP
            obtain ⟨m, hm, hPm⟩ := Finset.mem_biUnion.1 (hPret_sub hP)
            exact ⟨m, hm, hPm, hP⟩
        rw [hbi]
      have hdiff_G2 : F_diff x + F_G2 x = ∑ P ∈ P_ret, ∑ i : Fin k,
          polarInvFourier (polarDensity P (fun ρ u =>
            a P * χ ρ * (b_all i.castSucc P u - b_all i.succ P u))) x := by
        dsimp [F_diff, F_G2]
        rw [← Finset.sum_add_distrib]
        have hinner : ∀ i : Fin k,
            (∑ P ∈ P_ret, (C_amp : ℂ) * (polarInvFourier (polarDensity P (h_scaled i P)) x -
              polarInvFourier (g_t i P) x)) +
            (C_amp : ℂ) * ∑ P ∈ P_ret, polarInvFourier (g_t i P) x =
            ∑ P ∈ P_ret, polarInvFourier (polarDensity P (fun ρ u =>
              a P * χ ρ * (b_all i.castSucc P u - b_all i.succ P u))) x := by
          intro i
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun P _ => ?_
          have hcancel_sub :
              (C_amp : ℂ) * (polarInvFourier (polarDensity P (h_scaled i P)) x -
                polarInvFourier (g_t i P) x) +
              (C_amp : ℂ) * polarInvFourier (g_t i P) x =
              (C_amp : ℂ) * polarInvFourier (polarDensity P (h_scaled i P)) x := by ring
          rw [hcancel_sub]
          unfold polarInvFourier invFourierTransform
          rw [← integral_const_mul]
          refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
          by_cases hξ : ‖ξ‖ = 0
          · simp [polarToFreq, hξ]
          · simp only [polarToFreq, hξ, ↓reduceDIte, polarDensity, h_scaled]
            have hCcancel : (C_amp : ℂ) * ((C_amp⁻¹ : ℝ) : ℂ) = 1 := by
              rw [← Complex.ofReal_mul, mul_inv_cancel₀ hC_amp_pos.ne', Complex.ofReal_one]
            have hrew : ∀ (z₁ z₂ z₃ z₄ : ℂ),
                (C_amp : ℂ) * (z₁ * (z₂ * (((C_amp⁻¹ : ℝ) : ℂ) * z₃)) * z₄) =
                ((C_amp : ℂ) * ((C_amp⁻¹ : ℝ) : ℂ)) * (z₁ * (z₂ * z₃) * z₄) :=
              fun _ _ _ _ => by ring
            rw [hrew, hCcancel, one_mul]
        simp_rw [hinner]
        exact Finset.sum_comm
      have htel_P : ∀ P ∈ P_ret,
          a P * halfWaveAtom χ P x =
            polarInvFourier (polarDensity P (fun ρ u => a P * χ ρ * b_all (Fin.last k) P u)) x +
            ∑ i : Fin k, polarInvFourier (polarDensity P (fun ρ u =>
              a P * χ ρ * (b_all i.castSucc P u - b_all i.succ P u))) x := by
        intro P hP
        obtain ⟨m, hm, hPm⟩ := Finset.mem_biUnion.1 (hPret_sub hP)
        have hspec := hb_sl_spec m hm
        have hsc : scaleOf P = m := hscaleOf_eq m hm P hPm
        have hint_piece : ∀ (β : Space 3 → ℂ), Continuous β →
            Integrable (fun ξ : Space 3 =>
              polarToFreq (polarDensity P (fun ρ u => a P * χ ρ * β u)) ξ * ePhase (inner ℝ x ξ)) volume := by
          intro β hβ
          have hint0 := integrable_polarToFreq_density χ hχ_smooth hχ_supp hχ_pos P (a P) β hβ
          refine hint0.norm.mono'
            (hint0.aestronglyMeasurable.mul
              (continuous_ePhase.comp (continuous_const.inner continuous_id)).aestronglyMeasurable)
            (Filter.Eventually.of_forall fun ξ => by simp [ePhase_norm])
        have hlin_sum :
            polarInvFourier (polarDensity P (fun ρ u => a P * χ ρ * b_all (Fin.last k) P u)) x +
            ∑ i : Fin k, polarInvFourier (polarDensity P (fun ρ u =>
              a P * χ ρ * (b_all i.castSucc P u - b_all i.succ P u))) x =
            ∫ ξ : Space 3,
              (polarToFreq (polarDensity P (fun ρ u => a P * χ ρ * b_all (Fin.last k) P u)) ξ *
                ePhase (inner ℝ x ξ) +
              ∑ i : Fin k, polarToFreq (polarDensity P (fun ρ u =>
                a P * χ ρ * (b_all i.castSucc P u - b_all i.succ P u))) ξ *
                ePhase (inner ℝ x ξ)) := by
          unfold polarInvFourier invFourierTransform
          rw [← integral_finsetSum Finset.univ (fun i _ => hint_piece _
            (((hspec.2.1 i.castSucc P).continuous.sub (hspec.2.1 i.succ P).continuous).congr
              (fun u => by simp [b_all, hsc]))),
            ← integral_add (hint_piece _ ((hspec.2.1 (Fin.last k) P).continuous.congr
              (fun u => by simp [b_all, hsc])))
              (integrable_finsetSum Finset.univ (fun i _ => hint_piece _
                (((hspec.2.1 i.castSucc P).continuous.sub (hspec.2.1 i.succ P).continuous).congr
                  (fun u => by simp [b_all, hsc]))))]
        rw [hlin_sum, halfWaveAtom_eq_polarInvFourier]
        unfold polarInvFourier invFourierTransform
        rw [← integral_const_mul]
        refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
        by_cases hξ : ‖ξ‖ = 0
        · simp [polarToFreq, hξ]
        · simp only [polarToFreq, hξ, ↓reduceDIte, polarDensity]
          let u_ξ : Space 3 := ‖ξ‖⁻¹ • ξ
          have htel := fin_telescope_sum k (fun j => b_all j P u_ξ)
          have hb0_eq : b_all 0 P u_ξ = 1 := by simp [b_all, hsc, hspec.1]
          rw [hb0_eq] at htel
          have hsum_fac :
              (‖ξ‖ : ℂ)⁻¹ * (((P.2 : ℝ) : ℂ) * ePhase (-(‖ξ‖ * piProj u_ξ P)) *
                (a P * χ ‖ξ‖ * b_all (Fin.last k) P u_ξ)) * ePhase (inner ℝ x ξ) +
              ∑ i : Fin k, (‖ξ‖ : ℂ)⁻¹ * (((P.2 : ℝ) : ℂ) * ePhase (-(‖ξ‖ * piProj u_ξ P)) *
                (a P * χ ‖ξ‖ * (b_all i.castSucc P u_ξ - b_all i.succ P u_ξ))) * ePhase (inner ℝ x ξ) =
              ((‖ξ‖ : ℂ)⁻¹ * (((P.2 : ℝ) : ℂ) * ePhase (-(‖ξ‖ * piProj u_ξ P)) * (a P * χ ‖ξ‖)) *
                ePhase (inner ℝ x ξ)) *
                (b_all (Fin.last k) P u_ξ + ∑ i : Fin k, (b_all i.castSucc P u_ξ - b_all i.succ P u_ξ)) := by
            rw [mul_add, Finset.mul_sum]
            congr 1
            · ring
            · refine Finset.sum_congr rfl fun i _ => by ring
          rw [hsum_fac, ← htel]
          ring
      have hret_sum : ∑ P ∈ P_ret, a P * halfWaveAtom χ P x =
          F_G1 x + (F_diff x + F_G2 x) := by
        rw [hG1_eq, hdiff_G2, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl htel_P
      rw [htot, hret_sum]
      abel
    -- (1) `L^1` bound for `F_disc`
    have hF_disc_L1 : eLpNorm F_disc 1 volume ≤
        ENNReal.ofReal (4 * C_FP * C_disc * V ^ (-10 : ℝ) * W_tot) := by
      have hfn : F_disc = ∑ P ∈ P_all \ P_ret, fun x => a P * halfWaveAtom χ P x := by
        ext x; simp [F_disc]
      rw [hfn]
      calc
        eLpNorm (∑ P ∈ P_all \ P_ret, fun x => a P * halfWaveAtom χ P x) 1 volume
          ≤ ∑ P ∈ P_all \ P_ret, eLpNorm (fun x => a P * halfWaveAtom χ P x) 1 volume :=
            eLpNorm_sum_le le_rfl
        _ ≤ ∑ P ∈ P_all \ P_ret, ENNReal.ofReal (C_FP * P.2 ^ 2) := by
            refine Finset.sum_le_sum fun P hP => ?_
            have hP_all := (Finset.mem_sdiff.1 hP).1
            obtain ⟨m, hm, hPm⟩ := Finset.mem_biUnion.1 hP_all
            have hP2_ge1 : 1 ≤ P.2 := le_trans (one_le_pow_of_one_le (by norm_num) m) ((hS m hm).2.1 P hPm).1
            have hconst_smul : (fun x => a P * halfWaveAtom χ P x) = a P • halfWaveAtom χ P := rfl
            rw [hconst_smul, eLpNorm_const_smul]
            have ha1 : ‖a P‖ₑ ≤ 1 := by
              rw [← ofReal_norm, ← ENNReal.ofReal_one]
              exact ENNReal.ofReal_le_ofReal (ha m hm P hPm)
            exact (mul_le_mul' ha1 (hFP_L1 P hP2_ge1)).trans (by rw [one_mul])
        _ = ENNReal.ofReal (C_FP * ∑ P ∈ P_all \ P_ret, P.2 ^ 2) := by
            rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity), ← Finset.mul_sum]
        _ ≤ ENNReal.ofReal (4 * C_FP * C_disc * V ^ (-10 : ℝ) * W_tot) := by
            refine ENNReal.ofReal_le_ofReal ?_
            have hX0_neg := hXi_neg ⟨0, hk1⟩
            have h1 : ∑ P ∈ P_all \ P_ret, P.2 ^ 2 ≤ C_disc * V ^ (-10 : ℝ) * (4 * W_tot) := by
              refine hdisc_bound.trans ?_
              exact mul_le_mul (mul_le_mul_of_nonneg_left hX0_neg hC_disc_pos.le)
                hM₀_le hM₀_nn (by positivity)
            calc C_FP * ∑ P ∈ P_all \ P_ret, P.2 ^ 2
                ≤ C_FP * (C_disc * V ^ (-10 : ℝ) * (4 * W_tot)) :=
                  mul_le_mul_of_nonneg_left h1 hC_FP_pos.le
              _ = 4 * C_FP * C_disc * V ^ (-10 : ℝ) * W_tot := by ring
    have hvol_disc : volume {x : Space 3 | lam / 16 ≤ ‖F_disc x‖} ≤
        ENNReal.ofReal ((16 * (4 * C_FP * C_disc)) * lam ^ (-pCrit 3 * (1 - δ)) * W_tot) := by
      have hm := markov_eLpNorm_le F_disc (p := 1) (t := lam / 16)
        (B := 4 * C_FP * C_disc * V ^ (-10 : ℝ) * W_tot)
        one_pos (by linarith) (by positivity)
        (by simpa [ENNReal.ofReal_one] using hF_disc_L1)
      refine hm.trans (ENNReal.ofReal_le_ofReal ?_)
      rw [Real.rpow_one, Real.rpow_neg_one, inv_div]
      have hneg := hVneg10 lam V hlam2 hlam_le_V
      have hrew : 16 / lam * (4 * C_FP * C_disc * V ^ (-10 : ℝ) * W_tot) =
          (16 * (4 * C_FP * C_disc)) * (lam⁻¹ * V ^ (-10 : ℝ)) * W_tot := by ring
      rw [hrew]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hneg (by positivity)) hW_tot_nn
    -- (2) `L^1` bound for `F_G1` via `eq_6_2_cube_L1_bound` and `hIter_v`
    have hF_G1_L1 : eLpNorm F_G1 1 volume ≤
        ENNReal.ofReal ((C_62a * C_iter * V ^ (δ / 8) * lLog V ^ C_k * mStar 3 E k +
          C_62b * V ^ (-10 : ℝ)) * W_tot) := by
      have hfn : F_G1 = ∑ m ∈ scales_p, fun x =>
          ∑ idx ∈ activeIdx (Z_sc (Fin.last k)) v (S m ∩ P_ret),
            ∑ P ∈ (S m ∩ P_ret).filter (fun P => P ∈ paramCube (Z_sc (Fin.last k)) v idx),
              polarInvFourier (polarDensity P (fun ρ u => a P * χ ρ * b_sl m (Fin.last k) P u)) x := by
        ext x; simp [F_G1]
      rw [hfn]
      have hZk_ge1 : 1 ≤ Z_sc (Fin.last k) := by rw [hZ_pow]; exact one_le_pow_of_one_le hV1 _
      have hDk_ge1 : 1 ≤ D_sc (Fin.last k) := by
        have hk_eq : Fin.last k = (⟨k - 1, Nat.sub_lt hk1 one_pos⟩ : Fin k).succ :=
          Fin.ext (by simp; omega)
        rw [hk_eq, (hDX_pow _).1]
        exact one_le_pow_of_one_le hV1 _
      have hDk_le_Zk : D_sc (Fin.last k) ≤ Z_sc (Fin.last k) := by
        have hk_eq : Fin.last k = (⟨k - 1, Nat.sub_lt hk1 one_pos⟩ : Fin k).succ :=
          Fin.ext (by simp; omega)
        have hD1 : 1 ≤ D_sc (⟨k - 1, Nat.sub_lt hk1 one_pos⟩ : Fin k).succ := hk_eq ▸ hDk_ge1
        rw [hk_eq, (hrec _).2.2]
        have hV2_ge1 : 1 ≤ V ^ 2 := by nlinarith
        nlinarith
      have hE_pos : 0 < E := Real.rpow_pos_of_pos hV_pos _
      have hmStar_nn : 0 ≤ mStar 3 E k := by
        rw [mStar_closed_form (le_rfl : 3 ≤ 3) hE_pos k]
        exact Real.rpow_nonneg hE_pos.le _
      have hlLogV_nn : 0 ≤ lLog V ^ C_k := Real.rpow_nonneg (lLog_pos_of_nonneg hV_pos.le).le _
      have hlLogVraw_nn : 0 ≤ lLog V_raw ^ C_k := Real.rpow_nonneg (lLog_pos_of_nonneg hVraw_pos.le).le _
      have hslice_L1 : ∀ m ∈ scales_p,
          eLpNorm (fun x =>
            ∑ idx ∈ activeIdx (Z_sc (Fin.last k)) v (S m ∩ P_ret),
              ∑ P ∈ (S m ∩ P_ret).filter (fun P => P ∈ paramCube (Z_sc (Fin.last k)) v idx),
                polarInvFourier (polarDensity P (fun ρ u => a P * χ ρ * b_sl m (Fin.last k) P u)) x)
            1 volume ≤
          ENNReal.ofReal ((C_62a * C_iter * V ^ (δ / 8) * lLog V ^ C_k * mStar 3 E k +
            C_62b * V ^ (-10 : ℝ)) * (((2 : ℝ) ^ m) ^ 2 * ((S m).card : ℝ))) := by
        intro m hm
        have hspec := hb_sl_spec m hm
        have hL_ge_100Z : 100 * Z_sc (Fin.last k) ≤ (2 : ℝ) ^ m := by
          have hlt := hm_gt_V m hm
          have h1 : 100 * Z_sc (Fin.last k) ≤ V ^ (500000 * (zExp B_exp k + 1)) := by
            rw [hZ_pow]
            have h16 : (16 : ℝ) ≤ V ^ 2 := by nlinarith
            have h100 : (100 : ℝ) ≤ V ^ 4 := by
              have : V ^ 4 = (V ^ 2) ^ 2 := by ring
              rw [this]; nlinarith
            calc 100 * V ^ zExp B_exp k ≤ V ^ 4 * V ^ zExp B_exp k :=
                  mul_le_mul_of_nonneg_right h100 (by positivity)
              _ = V ^ (4 + zExp B_exp k) := (pow_add V 4 _).symm
              _ ≤ V ^ (500000 * (zExp B_exp k + 1)) := pow_le_pow_right₀ hV1 (by omega)
          exact le_trans h1 hlt.le
        have hDZ_le_L : V ^ 10 * (D_sc (Fin.last k) + Z_sc (Fin.last k)) ^ 24 ≤ (2 : ℝ) ^ m := by
          have hlt := hm_gt_V m hm
          have h1 : V ^ 10 * (D_sc (Fin.last k) + Z_sc (Fin.last k)) ^ 24 ≤
              V ^ (500000 * (zExp B_exp k + 1)) := by
            have hsum : D_sc (Fin.last k) + Z_sc (Fin.last k) ≤ 2 * Z_sc (Fin.last k) := by linarith
            have h24 : (D_sc (Fin.last k) + Z_sc (Fin.last k)) ^ 24 ≤
                (2 : ℝ) ^ 24 * (Z_sc (Fin.last k)) ^ 24 := by
              rw [← mul_pow]
              exact pow_le_pow_left₀ (by linarith) hsum 24
            have h2_24 : (2 : ℝ) ^ 24 ≤ V ^ 12 := by
              have h4 : (2 : ℝ) ^ 2 ≤ V := by linarith
              calc (2 : ℝ) ^ 24 = ((2 : ℝ) ^ 2) ^ 12 := by norm_num
                _ ≤ V ^ 12 := pow_le_pow_left₀ (by norm_num) h4 12
            have hZk24 : (Z_sc (Fin.last k)) ^ 24 = V ^ (zExp B_exp k * 24) := by
              rw [hZ_pow (Fin.last k), Fin.val_last, ← pow_mul]
            rw [hZk24] at h24
            calc
              V ^ 10 * (D_sc (Fin.last k) + Z_sc (Fin.last k)) ^ 24
                ≤ V ^ 10 * (V ^ 12 * V ^ (zExp B_exp k * 24)) :=
                  mul_le_mul_of_nonneg_left
                    (h24.trans (mul_le_mul_of_nonneg_right h2_24 (by positivity))) (by positivity)
              _ = V ^ (10 + 12 + zExp B_exp k * 24) := by
                  rw [← pow_add, ← pow_add, ← add_assoc]
              _ ≤ V ^ (500000 * (zExp B_exp k + 1)) := pow_le_pow_right₀ hV1 (by omega)
          exact le_trans h1 hlt.le
        have hfn_idx : (fun x =>
            ∑ idx ∈ activeIdx (Z_sc (Fin.last k)) v (S m ∩ P_ret),
              ∑ P ∈ (S m ∩ P_ret).filter (fun P => P ∈ paramCube (Z_sc (Fin.last k)) v idx),
                polarInvFourier (polarDensity P (fun ρ u => a P * χ ρ * b_sl m (Fin.last k) P u)) x) =
            ∑ idx ∈ activeIdx (Z_sc (Fin.last k)) v (S m ∩ P_ret), fun x =>
              ∑ P ∈ (S m ∩ P_ret).filter (fun P => P ∈ paramCube (Z_sc (Fin.last k)) v idx),
                polarInvFourier (polarDensity P (fun ρ u => a P * χ ρ * b_sl m (Fin.last k) P u)) x := by
          ext x; simp
        rw [hfn_idx]
        have hsum_card : (∑ idx ∈ activeIdx (Z_sc (Fin.last k)) v (S m ∩ P_ret),
            (((S m ∩ P_ret).filter (fun P => P ∈ paramCube (Z_sc (Fin.last k)) v idx)).card : ℝ)) ≤
            ((S m).card : ℝ) := by
          have hZk_pos : 0 < Z_sc (Fin.last k) := by linarith
          have hnat : (∑ idx ∈ activeIdx (Z_sc (Fin.last k)) v (S m ∩ P_ret),
              ((S m ∩ P_ret).filter (fun P => P ∈ paramCube (Z_sc (Fin.last k)) v idx)).card) =
              (S m ∩ P_ret).card := by
            have h1 : ∀ idx, ((S m ∩ P_ret).filter (fun P => P ∈ paramCube (Z_sc (Fin.last k)) v idx)) =
                (S m ∩ P_ret).filter (fun P => cubeIdxOf (Z_sc (Fin.last k)) v P = idx) := by
              intro idx; ext P; simp [mem_paramCube_iff_cubeIdxOf hZk_pos]
            simp_rw [h1]
            exact (Finset.card_eq_sum_card_fiberwise (f := cubeIdxOf (Z_sc (Fin.last k)) v)
              (fun P hP => Finset.mem_image_of_mem _ hP)).symm
          have hle : (S m ∩ P_ret).card ≤ (S m).card := Finset.card_le_card Finset.inter_subset_left
          exact_mod_cast hnat.le.trans hle
        calc
          eLpNorm (∑ idx ∈ activeIdx (Z_sc (Fin.last k)) v (S m ∩ P_ret), fun x =>
              ∑ P ∈ (S m ∩ P_ret).filter (fun P => P ∈ paramCube (Z_sc (Fin.last k)) v idx),
                polarInvFourier (polarDensity P (fun ρ u => a P * χ ρ * b_sl m (Fin.last k) P u)) x)
            1 volume
            ≤ ∑ idx ∈ activeIdx (Z_sc (Fin.last k)) v (S m ∩ P_ret),
                (ENNReal.ofReal (C_62a * ((2 : ℝ) ^ m) ^ 2) *
                  eLpNorm (flattenedWaveSum ((S m ∩ P_ret).filter
                      (fun P => P ∈ paramCube (Z_sc (Fin.last k)) v idx))
                      (fun P => ((P.2 / (2 * (2 : ℝ) ^ m) : ℝ) : ℂ) * a P) (fun t => φ_chi t)
                      (b_sl m (Fin.last k)))
                    1 ((volume : Measure (Space 3)).toSphere.prod volume) +
                ENNReal.ofReal (C_62b * (2 : ℝ) ^ m * (D_sc (Fin.last k) + Z_sc (Fin.last k)) ^ 24 *
                  (((S m ∩ P_ret).filter
                      (fun P => P ∈ paramCube (Z_sc (Fin.last k)) v idx)).card : ℝ))) := by
              refine (eLpNorm_sum_le le_rfl).trans (Finset.sum_le_sum fun idx _ => ?_)
              refine h62 ((2 : ℝ) ^ m) (Z_sc (Fin.last k)) (D_sc (Fin.last k)) v idx _ a
                (b_sl m (Fin.last k)) hZk_ge1 hDk_ge1 hL_ge_100Z ?_
                (fun P _ => hspec.2.1 (Fin.last k) P)
                (fun P _ u => hspec.2.2.1 (Fin.last k) P u)
                (fun j _ P _ u hu => hspec.2.2.2.1 j (Fin.last k) P u hu)
              intro P hP
              obtain ⟨hPint, hPcube⟩ := Finset.mem_filter.1 hP
              have hPm := (Finset.mem_inter.1 hPint).1
              exact ⟨hPcube, ((hS m hm).2.1 P hPm).1, ((hS m hm).2.1 P hPm).2, ha m hm P hPm⟩
          _ = ENNReal.ofReal (C_62a * ((2 : ℝ) ^ m) ^ 2) *
                (∑ idx ∈ activeIdx (Z_sc (Fin.last k)) v (S m ∩ P_ret),
                  eLpNorm (flattenedWaveSum ((S m ∩ P_ret).filter
                      (fun P => P ∈ paramCube (Z_sc (Fin.last k)) v idx))
                      (fun P => ((P.2 / (2 * (2 : ℝ) ^ m) : ℝ) : ℂ) * a P) (fun t => φ_chi t)
                      (b_sl m (Fin.last k)))
                    1 ((volume : Measure (Space 3)).toSphere.prod volume)) +
              ENNReal.ofReal (C_62b * (2 : ℝ) ^ m * (D_sc (Fin.last k) + Z_sc (Fin.last k)) ^ 24 *
                ∑ idx ∈ activeIdx (Z_sc (Fin.last k)) v (S m ∩ P_ret),
                  (((S m ∩ P_ret).filter
                      (fun P => P ∈ paramCube (Z_sc (Fin.last k)) v idx)).card : ℝ)) := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum,
                ← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity), ← Finset.mul_sum]
          _ ≤ ENNReal.ofReal (C_62a * ((2 : ℝ) ^ m) ^ 2) *
                ENNReal.ofReal (C_iter * V ^ (δ / 8) * lLog V ^ C_k * mStar 3 E k * ((S m).card : ℝ)) +
              ENNReal.ofReal (C_62b * (2 : ℝ) ^ m * (D_sc (Fin.last k) + Z_sc (Fin.last k)) ^ 24 *
                ((S m).card : ℝ)) := by
              refine add_le_add (mul_le_mul_of_nonneg_left hspec.2.2.2.2.1 zero_le)
                (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hsum_card (by positivity)))
          _ ≤ ENNReal.ofReal ((C_62a * C_iter * V ^ (δ / 8) * lLog V ^ C_k * mStar 3 E k +
                C_62b * V ^ (-10 : ℝ)) * (((2 : ℝ) ^ m) ^ 2 * ((S m).card : ℝ))) := by
              rw [← ENNReal.ofReal_mul (by positivity),
                ← ENNReal.ofReal_add (by positivity) (by positivity)]
              refine ENNReal.ofReal_le_ofReal ?_
              have hDZ_div : (2 : ℝ) ^ m * (D_sc (Fin.last k) + Z_sc (Fin.last k)) ^ 24 ≤
                  V ^ (-10 : ℝ) * ((2 : ℝ) ^ m) ^ 2 := by
                have hV10_pos : 0 < V ^ (10 : ℕ) := pow_pos hV_pos 10
                have hVneg : V ^ (-10 : ℝ) = (V ^ (10 : ℕ))⁻¹ := by
                  rw [Real.rpow_neg hV_pos.le, ← Real.rpow_natCast]; norm_num
                rw [hVneg, inv_mul_eq_div, le_div_iff₀ hV10_pos]
                calc
                  (2 : ℝ) ^ m * (D_sc (Fin.last k) + Z_sc (Fin.last k)) ^ 24 * V ^ (10 : ℕ)
                    = (2 : ℝ) ^ m * (V ^ (10 : ℕ) * (D_sc (Fin.last k) + Z_sc (Fin.last k)) ^ 24) := by ring
                  _ ≤ (2 : ℝ) ^ m * (2 : ℝ) ^ m := mul_le_mul_of_nonneg_left hDZ_le_L (by positivity)
                  _ = ((2 : ℝ) ^ m) ^ 2 := (sq _).symm
              have hterm2 : C_62b * (2 : ℝ) ^ m * (D_sc (Fin.last k) + Z_sc (Fin.last k)) ^ 24 *
                  ((S m).card : ℝ) ≤
                  C_62b * V ^ (-10 : ℝ) * (((2 : ℝ) ^ m) ^ 2 * ((S m).card : ℝ)) := by
                have := mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hDZ_div hC_62b_pos.le) (Nat.cast_nonneg (S m).card)
                linarith
              linarith
      calc
        eLpNorm (∑ m ∈ scales_p, fun x =>
            ∑ idx ∈ activeIdx (Z_sc (Fin.last k)) v (S m ∩ P_ret),
              ∑ P ∈ (S m ∩ P_ret).filter (fun P => P ∈ paramCube (Z_sc (Fin.last k)) v idx),
                polarInvFourier (polarDensity P (fun ρ u => a P * χ ρ * b_sl m (Fin.last k) P u)) x)
          1 volume
          ≤ ∑ m ∈ scales_p, ENNReal.ofReal ((C_62a * C_iter * V ^ (δ / 8) * lLog V ^ C_k * mStar 3 E k +
              C_62b * V ^ (-10 : ℝ)) * (((2 : ℝ) ^ m) ^ 2 * ((S m).card : ℝ))) :=
            (eLpNorm_sum_le le_rfl).trans (Finset.sum_le_sum hslice_L1)
        _ = ENNReal.ofReal ((C_62a * C_iter * V ^ (δ / 8) * lLog V ^ C_k * mStar 3 E k +
              C_62b * V ^ (-10 : ℝ)) * W_tot) := by
            rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity), ← Finset.mul_sum]
    have hvol_G1 : volume {x : Space 3 | lam / 16 ≤ ‖F_G1 x‖} ≤
        ENNReal.ofReal ((16 * (C_62a * C_iter * (2 : ℝ) ^ (1 + C_k) * C_m + C_62b)) *
          lam ^ (-pCrit 3 * (1 - δ)) * W_tot) := by
      have hE_pos : 0 < E := Real.rpow_pos_of_pos hV_pos _
      have hmStar_nn : 0 ≤ mStar 3 E k := by
        rw [mStar_closed_form (le_rfl : 3 ≤ 3) hE_pos k]
        exact Real.rpow_nonneg hE_pos.le _
      have hlLogV_nn : 0 ≤ lLog V ^ C_k := Real.rpow_nonneg (lLog_pos_of_nonneg hV_pos.le).le _
      have hm := markov_eLpNorm_le F_G1 (p := 1) (t := lam / 16)
        (B := (C_62a * C_iter * V ^ (δ / 8) * lLog V ^ C_k * mStar 3 E k + C_62b * V ^ (-10 : ℝ)) * W_tot)
        one_pos (by linarith) (by positivity)
        (by simpa [ENNReal.ofReal_one] using hF_G1_L1)
      refine hm.trans (ENNReal.ofReal_le_ofReal ?_)
      rw [Real.rpow_one, Real.rpow_neg_one, inv_div]
      -- Compare `V` to `V_raw = max lam V₀`
      have hV_delta : V ^ (δ / 8) ≤ (2 : ℝ) * V_raw ^ (δ / 8) := by
        have h1 : V ^ (δ / 8) ≤ (2 * V_raw) ^ (δ / 8) :=
          Real.rpow_le_rpow hV_pos.le hV_le_2 (by linarith)
        rw [Real.mul_rpow (by norm_num) hVraw_pos.le] at h1
        have h2d : (2 : ℝ) ^ (δ / 8) ≤ 2 := by
          calc (2 : ℝ) ^ (δ / 8) ≤ (2 : ℝ) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
            _ = 2 := Real.rpow_one 2
        exact h1.trans (mul_le_mul_of_nonneg_right h2d (Real.rpow_nonneg hVraw_pos.le _))
      have hlLog_Ck : lLog V ^ C_k ≤ (2 : ℝ) ^ C_k * lLog V_raw ^ C_k := by
        have h1 : lLog V ^ C_k ≤ (2 * lLog V_raw) ^ C_k :=
          Real.rpow_le_rpow (lLog_pos_of_nonneg hV_pos.le).le hlLog_V_le hC_k_pos.le
        rwa [Real.mul_rpow (by norm_num) (lLog_pos_of_nonneg hVraw_pos.le).le] at h1
      have hmStar_dec : mStar 3 E k ≤ mStar 3 (V_raw ^ ((1 : ℝ) / 2)) k := by
        have hEraw_pos : 0 < V_raw ^ ((1 : ℝ) / 2) := Real.rpow_pos_of_pos hVraw_pos _
        rw [mStar_closed_form (le_rfl : 3 ≤ 3) hE_pos k,
          mStar_closed_form (le_rfl : 3 ≤ 3) hEraw_pos k, sDecay_three, qCrit_three]
        have hexp_nonpos : -1 * (1 - (2 / (3 : ℝ)) ^ k) ≤ 0 := by
          have : ((2 : ℝ) / 3) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
          linarith
        have hE_ge : V_raw ^ ((1 : ℝ) / 2) ≤ E :=
          Real.rpow_le_rpow hVraw_pos.le hV_gt.le (by norm_num)
        exact Real.rpow_le_rpow_of_nonpos hEraw_pos hE_ge hexp_nonpos
      have hlLogVraw_nn : 0 ≤ lLog V_raw ^ C_k := Real.rpow_nonneg (lLog_pos_of_nonneg hVraw_pos.le).le _
      have hterm1 : lam⁻¹ * (V ^ (δ / 8) * lLog V ^ C_k * mStar 3 E k) ≤
          (2 : ℝ) ^ (1 + C_k) * C_m * lam ^ (-pCrit 3 * (1 - δ)) := by
        have hprod : V ^ (δ / 8) * lLog V ^ C_k * mStar 3 E k ≤
            (2 : ℝ) ^ (1 + C_k) * (V_raw ^ (δ / 8) * lLog V_raw ^ C_k * mStar 3 (V_raw ^ ((1 : ℝ) / 2)) k) := by
          have h2pow : (2 : ℝ) * (2 : ℝ) ^ C_k = (2 : ℝ) ^ (1 + C_k) := by
            rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
          have h12 : V ^ (δ / 8) * lLog V ^ C_k ≤
              (2 : ℝ) ^ (1 + C_k) * (V_raw ^ (δ / 8) * lLog V_raw ^ C_k) := by
            calc V ^ (δ / 8) * lLog V ^ C_k
                ≤ (2 * V_raw ^ (δ / 8)) * ((2 : ℝ) ^ C_k * lLog V_raw ^ C_k) :=
                  mul_le_mul hV_delta hlLog_Ck (Real.rpow_nonneg (lLog_pos_of_nonneg hV_pos.le).le _)
                    (by positivity)
              _ = ((2 : ℝ) * (2 : ℝ) ^ C_k) * (V_raw ^ (δ / 8) * lLog V_raw ^ C_k) := by ring
              _ = (2 : ℝ) ^ (1 + C_k) * (V_raw ^ (δ / 8) * lLog V_raw ^ C_k) := by rw [h2pow]
          exact (mul_le_mul h12 hmStar_dec hmStar_nn (by positivity)).trans (by ring_nf; exact le_rfl)
        calc
          lam⁻¹ * (V ^ (δ / 8) * lLog V ^ C_k * mStar 3 E k)
            ≤ (2 : ℝ) ^ (1 + C_k) * (lam⁻¹ * (V_raw ^ (δ / 8) * lLog V_raw ^ C_k *
                mStar 3 (V_raw ^ ((1 : ℝ) / 2)) k)) := by
              have := mul_le_mul_of_nonneg_left hprod (inv_nonneg.2 hlam_pos.le)
              linarith
          _ ≤ (2 : ℝ) ^ (1 + C_k) * (C_m * lam ^ (-pCrit 3 * (1 - δ))) :=
              mul_le_mul_of_nonneg_left (hC_m lam hlam2) (by positivity)
          _ = (2 : ℝ) ^ (1 + C_k) * C_m * lam ^ (-pCrit 3 * (1 - δ)) := by ring
      have hterm2 := hVneg10 lam V hlam2 hlam_le_V
      have hcoeff : 16 / lam * (C_62a * C_iter * V ^ (δ / 8) * lLog V ^ C_k * mStar 3 E k +
          C_62b * V ^ (-10 : ℝ)) ≤
          (16 * (C_62a * C_iter * (2 : ℝ) ^ (1 + C_k) * C_m + C_62b)) * lam ^ (-pCrit 3 * (1 - δ)) := by
        have hrew : 16 / lam * (C_62a * C_iter * V ^ (δ / 8) * lLog V ^ C_k * mStar 3 E k +
            C_62b * V ^ (-10 : ℝ)) =
            16 * C_62a * C_iter * (lam⁻¹ * (V ^ (δ / 8) * lLog V ^ C_k * mStar 3 E k)) +
            16 * C_62b * (lam⁻¹ * V ^ (-10 : ℝ)) := by ring
        rw [hrew]
        have h1 := mul_le_mul_of_nonneg_left hterm1 (by positivity : 0 ≤ 16 * C_62a * C_iter)
        have h2 := mul_le_mul_of_nonneg_left hterm2 (by positivity : 0 ≤ 16 * C_62b)
        linarith
      calc
        16 / lam * ((C_62a * C_iter * V ^ (δ / 8) * lLog V ^ C_k * mStar 3 E k +
            C_62b * V ^ (-10 : ℝ)) * W_tot)
          = (16 / lam * (C_62a * C_iter * V ^ (δ / 8) * lLog V ^ C_k * mStar 3 E k +
            C_62b * V ^ (-10 : ℝ))) * W_tot := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hcoeff hW_tot_nn
    -- (3) `L^1` bound for `F_diff`
    have hF_diff_L1 : eLpNorm F_diff 1 volume ≤
        ENNReal.ofReal ((k : ℝ) * C_amp * C_L1 * 4 * V ^ (-10 : ℝ) * W_tot) := by
      have hfn : F_diff = ∑ i : Fin k, fun x =>
          ∑ P ∈ P_ret, (C_amp : ℂ) * (polarInvFourier (polarDensity P (h_scaled i P)) x -
            polarInvFourier (g_t i P) x) := by
        ext x; simp [F_diff]
      rw [hfn]
      have hstep_i : ∀ i : Fin k,
          eLpNorm (fun x => ∑ P ∈ P_ret, (C_amp : ℂ) *
              (polarInvFourier (polarDensity P (h_scaled i P)) x - polarInvFourier (g_t i P) x))
            1 volume ≤
          ENNReal.ofReal (C_amp * C_L1 * 4 * V ^ (-10 : ℝ) * W_tot) := by
        intro i
        have hfnP : (fun x => ∑ P ∈ P_ret, (C_amp : ℂ) *
            (polarInvFourier (polarDensity P (h_scaled i P)) x - polarInvFourier (g_t i P) x)) =
            ∑ P ∈ P_ret, (C_amp : ℂ) • fun x =>
              polarInvFourier (polarDensity P (h_scaled i P)) x - polarInvFourier (g_t i P) x := by
          ext x; simp
        rw [hfnP]
        calc
          eLpNorm (∑ P ∈ P_ret, (C_amp : ℂ) • fun x =>
              polarInvFourier (polarDensity P (h_scaled i P)) x - polarInvFourier (g_t i P) x)
            1 volume
            ≤ ∑ P ∈ P_ret, ENNReal.ofReal C_amp *
                eLpNorm (fun x =>
                  polarInvFourier (polarDensity P (h_scaled i P)) x - polarInvFourier (g_t i P) x)
                1 volume := by
              refine (eLpNorm_sum_le le_rfl).trans (Finset.sum_le_sum fun P _ => ?_)
              rw [eLpNorm_const_smul, ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs,
                abs_of_pos hC_amp_pos]
          _ = ENNReal.ofReal C_amp * ∑ P ∈ P_ret,
                eLpNorm (fun x =>
                  polarInvFourier (polarDensity P (h_scaled i P)) x - polarInvFourier (g_t i P) x)
                1 volume := (Finset.mul_sum _ _ _).symm
          _ ≤ ENNReal.ofReal C_amp *
                ENNReal.ofReal (C_L1 * ((2 : ℝ) ^ (X_exp i)) ^ (-(1 : ℝ) / 1000000000) * M₀) :=
              mul_le_mul_of_nonneg_left (hg_t_spec i).1 zero_le
          _ ≤ ENNReal.ofReal (C_amp * C_L1 * 4 * V ^ (-10 : ℝ) * W_tot) := by
              rw [← ENNReal.ofReal_mul hC_amp_pos.le]
              refine ENNReal.ofReal_le_ofReal ?_
              have h1 := mul_le_mul (mul_le_mul_of_nonneg_left (hXi_neg i) hC_L1_pos.le)
                hM₀_le hM₀_nn (by positivity)
              have h2 := mul_le_mul_of_nonneg_left h1 hC_amp_pos.le
              linarith
      calc
        eLpNorm (∑ i : Fin k, fun x => ∑ P ∈ P_ret, (C_amp : ℂ) *
            (polarInvFourier (polarDensity P (h_scaled i P)) x - polarInvFourier (g_t i P) x))
          1 volume
          ≤ ∑ _i : Fin k, ENNReal.ofReal (C_amp * C_L1 * 4 * V ^ (-10 : ℝ) * W_tot) :=
            (eLpNorm_sum_le le_rfl).trans (Finset.sum_le_sum fun i _ => hstep_i i)
        _ = ENNReal.ofReal ((k : ℝ) * C_amp * C_L1 * 4 * V ^ (-10 : ℝ) * W_tot) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg k)]
            congr 1; ring
    have hvol_diff : volume {x : Space 3 | lam / 16 ≤ ‖F_diff x‖} ≤
        ENNReal.ofReal ((16 * ((k : ℝ) * C_amp * C_L1 * 4)) * lam ^ (-pCrit 3 * (1 - δ)) * W_tot) := by
      have hm := markov_eLpNorm_le F_diff (p := 1) (t := lam / 16)
        (B := (k : ℝ) * C_amp * C_L1 * 4 * V ^ (-10 : ℝ) * W_tot)
        one_pos (by linarith) (by positivity)
        (by simpa [ENNReal.ofReal_one] using hF_diff_L1)
      refine hm.trans (ENNReal.ofReal_le_ofReal ?_)
      rw [Real.rpow_one, Real.rpow_neg_one, inv_div]
      have hneg := hVneg10 lam V hlam2 hlam_le_V
      have hrew : 16 / lam * ((k : ℝ) * C_amp * C_L1 * 4 * V ^ (-10 : ℝ) * W_tot) =
          (16 * ((k : ℝ) * C_amp * C_L1 * 4)) * (lam⁻¹ * V ^ (-10 : ℝ)) * W_tot := by ring
      rw [hrew]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hneg (by positivity)) hW_tot_nn
    -- (4) `L^2` bound for `F_G2` via `Prop 6.3`, `polar_L2_cube_eq_flattened`, and `hIter_v`
    let B_G2_sq : ℝ := C_amp ^ 2 * (4 * C_L2 + 4 * C_L2 * C_iter * V ^ (δ / 8) * lLog V ^ C_k * E) * W_tot
    have hlLogV_nn : 0 ≤ lLog V ^ C_k := Real.rpow_nonneg (lLog_pos_of_nonneg hV_pos.le).le _
    have hBG2_nn : 0 ≤ B_G2_sq := by dsimp [B_G2_sq]; positivity
    have hF_G2_L2 : eLpNorm F_G2 2 volume ≤ ENNReal.ofReal ((k : ℝ) * Real.sqrt B_G2_sq) := by
      have hfn : F_G2 = ∑ i : Fin k, (C_amp : ℂ) • fun x =>
          ∑ P ∈ P_ret, polarInvFourier (g_t i P) x := by
        ext x; simp [F_G2]
      rw [hfn]
      have hstep_L2 : ∀ i : Fin k,
          eLpNorm ((C_amp : ℂ) • fun x => ∑ P ∈ P_ret, polarInvFourier (g_t i P) x) 2 volume ≤
          ENNReal.ofReal (Real.sqrt B_G2_sq) := by
        intro i
        have hsq_le : (eLpNorm ((C_amp : ℂ) • fun x => ∑ P ∈ P_ret, polarInvFourier (g_t i P) x)
            2 volume) ^ (2 : ℕ) ≤ ENNReal.ofReal B_G2_sq := by
          rw [eLpNorm_const_smul, ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos hC_amp_pos, mul_pow]
          -- Bound the cube sum in `(hg_t_spec i).2` using `polar_L2_cube_eq_flattened`
          have hcube_sum : ∀ m ∈ scales_p,
              ENNReal.ofReal C_amp ^ (2 : ℕ) *
                ∑ idx ∈ activeIdx ((2 : ℝ) ^ (X_exp i)) v (S m ∩ P_ret),
                  (eLpNorm (fun p =>
                    ∑ P ∈ (S m ∩ P_ret).filter (fun P => P ∈ paramCube ((2 : ℝ) ^ (X_exp i)) v idx),
                      polarDensity P (h_scaled i P) p)
                    2 ((volume : Measure (Space 3)).toSphere.prod volume)) ^ (2 : ℕ) ≤
              ENNReal.ofReal (4 * C_iter * V ^ (δ / 8) * lLog V ^ C_k * E *
                (((2 : ℝ) ^ m) ^ 2 * ((S m).card : ℝ))) := by
            intro m hm
            have hspec := hb_sl_spec m hm
            rw [Finset.mul_sum]
            have hterm_eq : ∀ idx ∈ activeIdx ((2 : ℝ) ^ (X_exp i)) v (S m ∩ P_ret),
                ENNReal.ofReal C_amp ^ (2 : ℕ) *
                  (eLpNorm (fun p =>
                    ∑ P ∈ (S m ∩ P_ret).filter (fun P => P ∈ paramCube ((2 : ℝ) ^ (X_exp i)) v idx),
                      polarDensity P (h_scaled i P) p)
                    2 ((volume : Measure (Space 3)).toSphere.prod volume)) ^ (2 : ℕ) =
                ENNReal.ofReal (4 * ((2 : ℝ) ^ m) ^ 2) *
                  (eLpNorm (flattenedWaveSum ((S m ∩ P_ret).filter
                      (fun P => P ∈ paramCube ((2 : ℝ) ^ (X_exp i)) v idx))
                      (fun P => ((P.2 / (2 * (2 : ℝ) ^ m) : ℝ) : ℂ) * a P) (fun t => φ_chi t)
                      (fun P u => b_sl m i.castSucc P u - b_sl m i.succ P u))
                    2 ((volume : Measure (Space 3)).toSphere.prod volume)) ^ (2 : ℕ) := by
              intro idx _
              have hpull : (fun p : Metric.sphere (0 : Space 3) 1 × ℝ =>
                  ∑ P ∈ (S m ∩ P_ret).filter (fun P => P ∈ paramCube ((2 : ℝ) ^ (X_exp i)) v idx),
                    polarDensity P (h_scaled i P) p) =
                  (((C_amp⁻¹ : ℝ) : ℂ)) • fun p =>
                    ∑ P ∈ (S m ∩ P_ret).filter (fun P => P ∈ paramCube ((2 : ℝ) ^ (X_exp i)) v idx),
                      polarDensity P (fun ρ u =>
                        a P * χ ρ * (b_sl m i.castSucc P u - b_sl m i.succ P u)) p := by
                ext p
                simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
                refine Finset.sum_congr rfl fun P hP => ?_
                have hPm : P ∈ S m := (Finset.mem_inter.1 (Finset.mem_filter.1 hP).1).1
                unfold polarDensity
                dsimp [h_scaled]
                rw [hb_all_on m hm P hPm, hb_all_on m hm P hPm]
                ring
              rw [hpull, eLpNorm_const_smul, ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs,
                abs_of_pos (inv_pos.2 hC_amp_pos), mul_pow, ← mul_assoc, ← mul_pow,
                ← ENNReal.ofReal_mul hC_amp_pos.le, mul_inv_cancel₀ hC_amp_pos.ne',
                ENNReal.ofReal_one, one_pow, one_mul]
              rw [polar_L2_cube_eq_flattened χ hχ_smooth hχ_supp φ_chi hφ_ft ((2 : ℝ) ^ m)
                (by positivity) _ a
                (fun P u => b_sl m i.castSucc P u - b_sl m i.succ P u)
                (fun P _ =>
                  (hspec.2.1 i.castSucc P).continuous.sub (hspec.2.1 i.succ P).continuous),
                mul_pow, ← ENNReal.ofReal_pow (by positivity)]
              have hsq2 : (2 * (2 : ℝ) ^ m) ^ 2 = 4 * ((2 : ℝ) ^ m) ^ 2 := by ring
              rw [hsq2]
            rw [Finset.sum_congr rfl hterm_eq, ← Finset.mul_sum, ← hX_eq_pow i]
            calc
              ENNReal.ofReal (4 * ((2 : ℝ) ^ m) ^ 2) *
                  ∑ idx ∈ activeIdx (X_sc i.succ) v (S m ∩ P_ret),
                    (eLpNorm (flattenedWaveSum ((S m ∩ P_ret).filter
                        (fun P => P ∈ paramCube (X_sc i.succ) v idx))
                        (fun P => ((P.2 / (2 * (2 : ℝ) ^ m) : ℝ) : ℂ) * a P) (fun t => φ_chi t)
                        (fun P u => b_sl m i.castSucc P u - b_sl m i.succ P u))
                      2 ((volume : Measure (Space 3)).toSphere.prod volume)) ^ (2 : ℕ)
                ≤ ENNReal.ofReal (4 * ((2 : ℝ) ^ m) ^ 2) *
                    ENNReal.ofReal (C_iter * V ^ (δ / 8) * lLog V ^ C_k * E * ((S m).card : ℝ)) :=
                  mul_le_mul_of_nonneg_left (hspec.2.2.2.2.2 i) zero_le
              _ = ENNReal.ofReal (4 * C_iter * V ^ (δ / 8) * lLog V ^ C_k * E *
                    (((2 : ℝ) ^ m) ^ 2 * ((S m).card : ℝ))) := by
                  rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
          calc
            ENNReal.ofReal C_amp ^ (2 : ℕ) *
                (eLpNorm (fun x => ∑ P ∈ P_ret, polarInvFourier (g_t i P) x) 2 volume) ^ (2 : ℕ)
              ≤ ENNReal.ofReal C_amp ^ (2 : ℕ) * (ENNReal.ofReal (C_L2 * M₀) +
                  ENNReal.ofReal C_L2 *
                    ∑ m ∈ scales_p, ∑ idx ∈ activeIdx ((2 : ℝ) ^ (X_exp i)) v (S m ∩ P_ret),
                      (eLpNorm (fun p =>
                        ∑ P ∈ (S m ∩ P_ret).filter (fun P => P ∈ paramCube ((2 : ℝ) ^ (X_exp i)) v idx),
                          polarDensity P (h_scaled i P) p)
                        2 ((volume : Measure (Space 3)).toSphere.prod volume)) ^ (2 : ℕ)) :=
                mul_le_mul_of_nonneg_left (hg_t_spec i).2 zero_le
            _ = ENNReal.ofReal C_amp ^ (2 : ℕ) * ENNReal.ofReal (C_L2 * M₀) +
                ENNReal.ofReal C_L2 * ∑ m ∈ scales_p,
                  (ENNReal.ofReal C_amp ^ (2 : ℕ) *
                    ∑ idx ∈ activeIdx ((2 : ℝ) ^ (X_exp i)) v (S m ∩ P_ret),
                      (eLpNorm (fun p =>
                        ∑ P ∈ (S m ∩ P_ret).filter (fun P => P ∈ paramCube ((2 : ℝ) ^ (X_exp i)) v idx),
                          polarDensity P (h_scaled i P) p)
                        2 ((volume : Measure (Space 3)).toSphere.prod volume)) ^ (2 : ℕ)) := by
                rw [mul_add, ← Finset.mul_sum]
                congr 1
                rw [← mul_assoc, mul_comm (ENNReal.ofReal C_amp ^ (2 : ℕ)) (ENNReal.ofReal C_L2),
                  mul_assoc]
            _ ≤ ENNReal.ofReal (C_amp ^ 2 * (C_L2 * (4 * W_tot))) +
                ENNReal.ofReal C_L2 * ∑ m ∈ scales_p,
                  ENNReal.ofReal (4 * C_iter * V ^ (δ / 8) * lLog V ^ C_k * E *
                    (((2 : ℝ) ^ m) ^ 2 * ((S m).card : ℝ))) := by
                refine add_le_add ?_ (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hcube_sum) zero_le)
                rw [← ENNReal.ofReal_pow hC_amp_pos.le, ← ENNReal.ofReal_mul (sq_nonneg C_amp)]
                exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left hM₀_le hC_L2_pos.le) (sq_nonneg C_amp))
            _ ≤ ENNReal.ofReal B_G2_sq := by
                rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity), ← Finset.mul_sum,
                  ← ENNReal.ofReal_mul hC_L2_pos.le,
                  ← ENNReal.ofReal_add (by positivity) (by positivity)]
                refine ENNReal.ofReal_le_ofReal ?_
                have hC1 : 1 ≤ C_amp ^ 2 := by nlinarith
                have hterm_nn : 0 ≤ C_L2 * (4 * C_iter * V ^ (δ / 8) * lLog V ^ C_k * E * W_tot) := by
                  positivity
                have hterm_le : C_L2 * (4 * C_iter * V ^ (δ / 8) * lLog V ^ C_k * E * W_tot) ≤
                    C_amp ^ 2 * (4 * C_L2 * C_iter * V ^ (δ / 8) * lLog V ^ C_k * E * W_tot) := by
                  have := mul_le_mul_of_nonneg_right hC1 hterm_nn
                  linarith
                dsimp [B_G2_sq, W_tot] at hterm_le ⊢
                linarith
        -- Take square root of `a^2 ≤ ENNReal.ofReal B_G2_sq`
        have hsqrt : (ENNReal.ofReal B_G2_sq) ^ (1 / (2 : ℝ)) = ENNReal.ofReal (Real.sqrt B_G2_sq) := by
          rw [ENNReal.ofReal_rpow_of_nonneg hBG2_nn (by norm_num), Real.sqrt_eq_rpow]
        have hrpow := ENNReal.rpow_le_rpow hsq_le (by norm_num : (0 : ℝ) ≤ 1 / 2)
        rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
          (by norm_num : ((2 : ℕ) : ℝ) * (1 / 2) = 1), ENNReal.rpow_one, hsqrt] at hrpow
        exact hrpow
      calc
        eLpNorm (∑ i : Fin k, (C_amp : ℂ) • fun x => ∑ P ∈ P_ret, polarInvFourier (g_t i P) x)
          2 volume
          ≤ ∑ _i : Fin k, ENNReal.ofReal (Real.sqrt B_G2_sq) :=
            (eLpNorm_sum_le (by norm_num)).trans (Finset.sum_le_sum fun i _ => hstep_L2 i)
        _ = ENNReal.ofReal ((k : ℝ) * Real.sqrt B_G2_sq) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg k)]
    have hvol_G2 : volume {x : Space 3 | lam / 16 ≤ ‖F_G2 x‖} ≤
        ENNReal.ofReal ((256 * ((k : ℝ) ^ 2 * C_amp ^ 2 *
          (4 * C_L2 + 4 * C_L2 * C_iter * (2 : ℝ) ^ (2 + C_k) * C_s))) *
          lam ^ (-pCrit 3 * (1 - δ)) * W_tot) := by
      have hm := markov_eLpNorm_le F_G2 (p := 2) (t := lam / 16) (B := (k : ℝ) * Real.sqrt B_G2_sq)
        (by norm_num) (by linarith) (by positivity)
        (by simpa [ENNReal.ofReal_ofNat] using hF_G2_L2)
      refine hm.trans (ENNReal.ofReal_le_ofReal ?_)
      have hlam_p : (lam / 16) ^ (-(2 : ℝ)) = 256 * lam ^ (-2 : ℝ) := by
        rw [div_eq_mul_inv, Real.mul_rpow hlam_pos.le (by norm_num),
          Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 16), ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 16)]
        norm_num; ring
      have hsq_rhs : ((k : ℝ) * Real.sqrt B_G2_sq) ^ (2 : ℝ) = (k : ℝ) ^ 2 * B_G2_sq := by
        rw [Real.rpow_two, mul_pow, Real.sq_sqrt hBG2_nn]
      rw [hlam_p, hsq_rhs]
      -- Bound `lam^(-2) * 1 ≤ lam^(-pCrit 3 * (1 - δ))` and `lam^(-2) * V^(δ/8) lLog V^C_k E`
      have hlam2_le : lam ^ (-2 : ℝ) ≤ lam ^ (-pCrit 3 * (1 - δ)) := by
        refine Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ lam) ?_
        rw [pCrit_three]; linarith
      have hV_delta : V ^ (δ / 8) ≤ (2 : ℝ) * V_raw ^ (δ / 8) := by
        have h1 : V ^ (δ / 8) ≤ (2 * V_raw) ^ (δ / 8) :=
          Real.rpow_le_rpow hV_pos.le hV_le_2 (by linarith)
        rw [Real.mul_rpow (by norm_num) hVraw_pos.le] at h1
        have h2d : (2 : ℝ) ^ (δ / 8) ≤ 2 := by
          calc (2 : ℝ) ^ (δ / 8) ≤ (2 : ℝ) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
            _ = 2 := Real.rpow_one 2
        exact h1.trans (mul_le_mul_of_nonneg_right h2d (Real.rpow_nonneg hVraw_pos.le _))
      have hlLog_Ck : lLog V ^ C_k ≤ (2 : ℝ) ^ C_k * lLog V_raw ^ C_k := by
        have h1 : lLog V ^ C_k ≤ (2 * lLog V_raw) ^ C_k :=
          Real.rpow_le_rpow (lLog_pos_of_nonneg hV_pos.le).le hlLog_V_le hC_k_pos.le
        rwa [Real.mul_rpow (by norm_num) (lLog_pos_of_nonneg hVraw_pos.le).le] at h1
      have hE_le : E ≤ 2 * V_raw ^ ((1 : ℝ) / 2) := by
        dsimp [E]
        have h1 : V ^ ((1 : ℝ) / 2) ≤ (2 * V_raw) ^ ((1 : ℝ) / 2) :=
          Real.rpow_le_rpow hV_pos.le hV_le_2 (by norm_num)
        rw [Real.mul_rpow (by norm_num) hVraw_pos.le] at h1
        have h2h : (2 : ℝ) ^ ((1 : ℝ) / 2) ≤ 2 := by
          calc (2 : ℝ) ^ ((1 : ℝ) / 2) ≤ (2 : ℝ) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            _ = 2 := Real.rpow_one 2
        exact h1.trans (mul_le_mul_of_nonneg_right h2h (Real.rpow_nonneg hVraw_pos.le _))
      have hlLogVraw_nn : 0 ≤ lLog V_raw ^ C_k := Real.rpow_nonneg (lLog_pos_of_nonneg hVraw_pos.le).le _
      have hstep_s : lam ^ (-2 : ℝ) * (V ^ (δ / 8) * lLog V ^ C_k * E) ≤
          (2 : ℝ) ^ (2 + C_k) * C_s * lam ^ (-pCrit 3 * (1 - δ)) := by
        have h2pow : (2 : ℝ) * (2 : ℝ) ^ C_k * 2 = (2 : ℝ) ^ (2 + C_k) := by
          rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_two]; ring
        have hprod : V ^ (δ / 8) * lLog V ^ C_k * E ≤
            (2 : ℝ) ^ (2 + C_k) * (V_raw ^ (δ / 8) * lLog V_raw ^ C_k * V_raw ^ ((1 : ℝ) / 2)) := by
          have h12 : V ^ (δ / 8) * lLog V ^ C_k ≤
              (2 * (2 : ℝ) ^ C_k) * (V_raw ^ (δ / 8) * lLog V_raw ^ C_k) := by
            calc V ^ (δ / 8) * lLog V ^ C_k
                ≤ (2 * V_raw ^ (δ / 8)) * ((2 : ℝ) ^ C_k * lLog V_raw ^ C_k) :=
                  mul_le_mul hV_delta hlLog_Ck (Real.rpow_nonneg (lLog_pos_of_nonneg hV_pos.le).le _)
                    (by positivity)
              _ = _ := by ring
          calc V ^ (δ / 8) * lLog V ^ C_k * E
              ≤ ((2 * (2 : ℝ) ^ C_k) * (V_raw ^ (δ / 8) * lLog V_raw ^ C_k)) *
                  (2 * V_raw ^ ((1 : ℝ) / 2)) :=
                mul_le_mul h12 hE_le (Real.rpow_nonneg hV_pos.le _) (by positivity)
            _ = (2 * (2 : ℝ) ^ C_k * 2) * (V_raw ^ (δ / 8) * lLog V_raw ^ C_k * V_raw ^ ((1 : ℝ) / 2)) := by ring
            _ = (2 : ℝ) ^ (2 + C_k) * (V_raw ^ (δ / 8) * lLog V_raw ^ C_k * V_raw ^ ((1 : ℝ) / 2)) := by rw [h2pow]
        calc lam ^ (-2 : ℝ) * (V ^ (δ / 8) * lLog V ^ C_k * E)
            ≤ lam ^ (-2 : ℝ) * ((2 : ℝ) ^ (2 + C_k) * (V_raw ^ (δ / 8) * lLog V_raw ^ C_k *
                V_raw ^ ((1 : ℝ) / 2))) :=
              mul_le_mul_of_nonneg_left hprod (Real.rpow_nonneg hlam_pos.le _)
          _ = (2 : ℝ) ^ (2 + C_k) * (lam ^ (-2 : ℝ) * (V_raw ^ (δ / 8) * lLog V_raw ^ C_k *
                V_raw ^ ((1 : ℝ) / 2))) := by ring
          _ ≤ (2 : ℝ) ^ (2 + C_k) * (C_s * lam ^ (-pCrit 3 * (1 - δ))) :=
              mul_le_mul_of_nonneg_left (hC_s lam hlam2) (by positivity)
          _ = (2 : ℝ) ^ (2 + C_k) * C_s * lam ^ (-pCrit 3 * (1 - δ)) := by ring
      dsimp [B_G2_sq]
      have hrew : 256 * lam ^ (-2 : ℝ) * ((k : ℝ) ^ 2 *
          (C_amp ^ 2 * (4 * C_L2 + 4 * C_L2 * C_iter * V ^ (δ / 8) * lLog V ^ C_k * E) * W_tot)) =
          (256 * (k : ℝ) ^ 2 * C_amp ^ 2 * (4 * C_L2 * lam ^ (-2 : ℝ) +
            4 * C_L2 * C_iter * (lam ^ (-2 : ℝ) * (V ^ (δ / 8) * lLog V ^ C_k * E)))) * W_tot := by ring
      rw [hrew]
      refine mul_le_mul_of_nonneg_right ?_ hW_tot_nn
      have h1 := mul_le_mul_of_nonneg_left hlam2_le (by positivity : 0 ≤ 4 * C_L2)
      have h2 := mul_le_mul_of_nonneg_left hstep_s (by positivity : 0 ≤ 4 * C_L2 * C_iter)
      have h3 := mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by positivity : 0 ≤ 256 * (k : ℝ) ^ 2 * C_amp ^ 2)
      linarith
    -- Combine the 4 level-set bounds via `level_set_add_le`
    have hset_eq :
        {x : Space 3 | lam / 4 ≤ ‖∑ m ∈ scales_p, ∑ P ∈ S m, a P * halfWaveAtom χ P x‖} =
        {x : Space 3 | ((lam / 16 + lam / 16) + lam / 16) + lam / 16 ≤
          ‖((F_disc x + F_G1 x) + F_diff x) + F_G2 x‖} := by
      ext x
      simp only [mem_ofPred_eq, hsplit_pt x]
      have h4 : ((lam / 16 + lam / 16) + lam / 16) + lam / 16 = lam / 4 := by ring
      rw [h4]
    rw [hset_eq]
    have hvol4 : volume {x : Space 3 | ((lam / 16 + lam / 16) + lam / 16) + lam / 16 ≤
          ‖((F_disc x + F_G1 x) + F_diff x) + F_G2 x‖} ≤
        volume {x : Space 3 | lam / 16 ≤ ‖F_disc x‖} +
        volume {x : Space 3 | lam / 16 ≤ ‖F_G1 x‖} +
        volume {x : Space 3 | lam / 16 ≤ ‖F_diff x‖} +
        volume {x : Space 3 | lam / 16 ≤ ‖F_G2 x‖} := by
      have h1 := level_set_add_le (fun x => (F_disc x + F_G1 x) + F_diff x) F_G2
        (t₁ := (lam / 16 + lam / 16) + lam / 16) (t₂ := lam / 16)
      have h2 := level_set_add_le (fun x => F_disc x + F_G1 x) F_diff
        (t₁ := lam / 16 + lam / 16) (t₂ := lam / 16)
      have h3 := level_set_add_le F_disc F_G1 (t₁ := lam / 16) (t₂ := lam / 16)
      exact h1.trans (add_le_add (h2.trans (add_le_add h3 le_rfl)) le_rfl)
    refine hvol4.trans ?_
    refine (add_le_add (add_le_add (add_le_add hvol_disc hvol_G1) hvol_diff) hvol_G2).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    dsimp [C_par, W_tot]
    linarith
  -- Split `scales_high` into even and odd parity classes!
  refine ⟨V₀, C_par, hV₀_ge2, hC_par_pos, ?_⟩
  intro U scales_high S a lam hU hlam hm_hi hS ha
  let scales_even : Finset ℕ := scales_high.filter (fun m => m % 2 = 0)
  let scales_odd : Finset ℕ := scales_high.filter (fun m => ¬ m % 2 = 0)
  have hsplit_fn : ∀ x : Space 3,
      (∑ m ∈ scales_high, ∑ P ∈ S m, a P * halfWaveAtom χ P x) =
      (∑ m ∈ scales_even, ∑ P ∈ S m, a P * halfWaveAtom χ P x) +
      (∑ m ∈ scales_odd, ∑ P ∈ S m, a P * halfWaveAtom χ P x) := fun x =>
    (Finset.sum_filter_add_sum_filter_not scales_high (fun m => m % 2 = 0)
      (fun m => ∑ P ∈ S m, a P * halfWaveAtom χ P x)).symm
  have hsplit_W :
      (∑ m ∈ scales_even, ((2 : ℝ) ^ m) ^ 2 * ((S m).card : ℝ)) +
      (∑ m ∈ scales_odd, ((2 : ℝ) ^ m) ^ 2 * ((S m).card : ℝ)) =
      ∑ m ∈ scales_high, ((2 : ℝ) ^ m) ^ 2 * ((S m).card : ℝ) :=
    Finset.sum_filter_add_sum_filter_not scales_high (fun m => m % 2 = 0)
      (fun m => ((2 : ℝ) ^ m) ^ 2 * ((S m).card : ℝ))
  have hset_eq :
      {x : Space 3 | lam / 2 ≤ ‖∑ m ∈ scales_high, ∑ P ∈ S m, a P * halfWaveAtom χ P x‖} =
      {x : Space 3 | lam / 4 + lam / 4 ≤
        ‖(∑ m ∈ scales_even, ∑ P ∈ S m, a P * halfWaveAtom χ P x) +
         (∑ m ∈ scales_odd, ∑ P ∈ S m, a P * halfWaveAtom χ P x)‖} := by
    ext x
    simp only [mem_ofPred_eq, hsplit_fn x]
    have : lam / 4 + lam / 4 = lam / 2 := by ring
    rw [this]
  rw [hset_eq]
  have heven := hsingle_parity U scales_even S a lam hU hlam
    (fun m hm => hm_hi m (Finset.mem_filter.1 hm).1)
    (fun m₁ hm₁ m₂ hm₂ hne => by
      have h1 := (Finset.mem_filter.1 hm₁).2
      have h2 := (Finset.mem_filter.1 hm₂).2
      omega)
    (fun m hm => hS m (Finset.mem_filter.1 hm).1)
    (fun m hm => ha m (Finset.mem_filter.1 hm).1)
  have hodd := hsingle_parity U scales_odd S a lam hU hlam
    (fun m hm => hm_hi m (Finset.mem_filter.1 hm).1)
    (fun m₁ hm₁ m₂ hm₂ hne => by
      have h1 := (Finset.mem_filter.1 hm₁).2
      have h2 := (Finset.mem_filter.1 hm₂).2
      omega)
    (fun m hm => hS m (Finset.mem_filter.1 hm).1)
    (fun m hm => ha m (Finset.mem_filter.1 hm).1)
  have hlam_pos : 0 < lam := lt_of_lt_of_le (by norm_num) (lam_ge_two_of_U hU hlam)
  calc
    volume {x : Space 3 | lam / 4 + lam / 4 ≤
        ‖(∑ m ∈ scales_even, ∑ P ∈ S m, a P * halfWaveAtom χ P x) +
         (∑ m ∈ scales_odd, ∑ P ∈ S m, a P * halfWaveAtom χ P x)‖}
      ≤ volume {x : Space 3 | lam / 4 ≤ ‖∑ m ∈ scales_even, ∑ P ∈ S m, a P * halfWaveAtom χ P x‖} +
        volume {x : Space 3 | lam / 4 ≤ ‖∑ m ∈ scales_odd, ∑ P ∈ S m, a P * halfWaveAtom χ P x‖} :=
        level_set_add_le _ _
    _ ≤ ENNReal.ofReal (C_par * lam ^ (-pCrit 3 * (1 - δ)) *
          ∑ m ∈ scales_even, ((2 : ℝ) ^ m) ^ 2 * ((S m).card : ℝ)) +
        ENNReal.ofReal (C_par * lam ^ (-pCrit 3 * (1 - δ)) *
          ∑ m ∈ scales_odd, ((2 : ℝ) ^ m) ^ 2 * ((S m).card : ℝ)) :=
        add_le_add heven hodd
    _ = ENNReal.ofReal (C_par * lam ^ (-pCrit 3 * (1 - δ)) *
          ∑ m ∈ scales_high, ((2 : ℝ) ^ m) ^ 2 * ((S m).card : ℝ)) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← mul_add, hsplit_W]

/-! ### 5. High-Scale Phase-Space Deletion & Multi-Scale Assembly (`2^m > V^M`) -/

/-- Bridge from current `LocalIterRegimeI3DProp` to `LocalIterRegimeI3DUniform`
(pending hoist of `(C_deriv : ℕ → ℝ)` in `LocalIteration.lean`, which already proves
the uniform bound `iterDerivConst C_cap k j`). -/
private lemma localIter_uniform_bridge (_hIter : LocalIterRegimeI3DProp) :
    LocalIterRegimeI3DUniform :=
  _hIter

/-- High-scale level-set estimate (Sections 6.1–6.3, Lemma 6.1, Lemma 6.2, Proposition 6.3)
across dyadic scales `2^m > (max lam V₀)^M_cut`, combining `LocalIterRegimeI3DProp`,
`thm_1_7_i_four_light_cone_matching_proved` (`Matching3D`), and `thm_1_7_ii_from_mult`
(`WideContact3D`). -/
private lemma high_scales_level_set_bound
    (hIter : LocalIterRegimeI3DProp)
    (hMult : AvgProjMult3D)
    (χ : ℝ → ℂ)
    (hχ_smooth : ContDiff ℝ (∞ : WithTop ℕ∞) χ)
    (hχ_supp : HasCompactSupport χ)
    (hχ_pos : tsupport χ ⊆ Ioi (0 : ℝ))
    (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (k B_exp M_cut : ℕ)
    (hk1 : 1 ≤ k) (hB : 10000000000 ≤ B_exp)
    (hM_cut : M_cut = 1000000 * (zExp B_exp k + 1))
    (hk_decay : (1 / 2 : ℝ) * (2 / 3 : ℝ) ^ k ≤ δ / 8) :
    ∃ (V₀ C_high : ℝ), 2 ≤ V₀ ∧ 0 < C_high ∧
      ∀ (U : ℝ) (scales_high : Finset ℕ) (S : ℕ → Finset (Param 3))
        (a : Param 3 → ℂ) (lam : ℝ),
        2 ≤ U →
        (2 * U) ^ (1 / pCrit 3) ≤ lam →
        (∀ m ∈ scales_high, (max lam V₀) ^ M_cut < (2 : ℝ) ^ m) →
        (∀ m ∈ scales_high,
          IsParamSeparated 1 (S m) ∧
          (∀ P ∈ S m, (2 : ℝ) ^ m ≤ P.2 ∧ P.2 < 2 * (2 : ℝ) ^ m) ∧
          FrostmanBallBound (2 * U) ((2 : ℝ) ^ m) (S m)) →
        (∀ m ∈ scales_high, ∀ P ∈ S m, ‖a P‖ ≤ 1) →
        volume {x : Space 3 | lam / 2 ≤ ‖∑ m ∈ scales_high, ∑ P ∈ S m, a P * halfWaveAtom χ P x‖} ≤
          ENNReal.ofReal (C_high * lam ^ (-pCrit 3 * (1 - δ)) *
            ∑ m ∈ scales_high, ((2 : ℝ) ^ m) ^ 2 * ((S m).card : ℝ)) :=
  high_scales_level_set_bound_uniform (localIter_uniform_bridge hIter) hMult χ
    hχ_smooth hχ_supp hχ_pos δ hδ0 hδ1 k B_exp M_cut hk1 hB hM_cut hk_decay

/-! ### 6. Proof of Proposition 2.4 (`MasterDistEst 3`, Section 6.4) -/

/-- **Section 6 (Master distribution estimate in `d = 3`)**: Proves `MasterDistEst 3`
using our already-proved Theorem 1.7(i) (`Matching3D`) and Proposition 5.6 (`WideContact3D`),
together with `SingleScaleProp 3`, `LocalIterRegimeI3DProp`, and `AvgProjMult3D`. -/
theorem prop_2_4_master_dist_est_3d
    (hSS : SingleScaleProp 3)
    (hIter : LocalIterRegimeI3DProp)
    (hMult : AvgProjMult3D) :
    MasterDistEst 3 := by
  intro χ hχ_smooth hχ_supp hχ_pos δ hδ0 hδ1
  obtain ⟨k, hk1, hk_decay⟩ := exists_iter_step_count δ hδ0
  let B_exp : ℕ := 10000000000
  let M_cut : ℕ := 1000000 * (zExp B_exp k + 1)
  obtain ⟨V₀, C_high, hV₀, hC_high_pos, hC_high⟩ :=
    high_scales_level_set_bound hIter hMult χ hχ_smooth hχ_supp hχ_pos
      δ hδ0 hδ1 k B_exp M_cut hk1 (by norm_num) rfl hk_decay
  obtain ⟨C_low, hC_low_pos, hC_low⟩ :=
    low_scales_level_set_bound hSS χ hχ_smooth hχ_supp hχ_pos M_cut V₀ hV₀ δ hδ0 hδ1
  let C : ℝ := max C_low C_high
  have hC_pos : 0 < C := lt_of_lt_of_le hC_low_pos (le_max_left C_low C_high)
  refine ⟨C, hC_pos, ?_⟩
  intro U scales S a lam hU hS ha hlam
  have hlam2 : 2 ≤ lam := lam_ge_two_of_U hU hlam
  let p_low : ℕ → Prop := fun m => (2 : ℝ) ^ m ≤ (max lam V₀) ^ M_cut
  let scales_low : Finset ℕ := scales.filter p_low
  let scales_high : Finset ℕ := scales.filter (fun m => ¬ p_low m)
  have hm_low : ∀ m ∈ scales_low, (2 : ℝ) ^ m ≤ (max lam V₀) ^ M_cut :=
    fun _ hm => (Finset.mem_filter.1 hm).2
  have hm_high : ∀ m ∈ scales_high, (max lam V₀) ^ M_cut < (2 : ℝ) ^ m :=
    fun _ hm => lt_of_not_ge (Finset.mem_filter.1 hm).2
  have hS_low : ∀ m ∈ scales_low,
      IsParamSeparated 1 (S m) ∧
      (∀ P ∈ S m, (2 : ℝ) ^ m ≤ P.2 ∧ P.2 < 2 * (2 : ℝ) ^ m) := by
    intro m hm
    have hm_sc : m ∈ scales := (Finset.mem_filter.1 hm).1
    exact ⟨(hS m hm_sc).1, (hS m hm_sc).2.1⟩
  have ha_low : ∀ m ∈ scales_low, ∀ P ∈ S m, ‖a P‖ ≤ 1 :=
    fun m hm => ha m (Finset.mem_filter.1 hm).1
  have hS_high : ∀ m ∈ scales_high,
      IsParamSeparated 1 (S m) ∧
      (∀ P ∈ S m, (2 : ℝ) ^ m ≤ P.2 ∧ P.2 < 2 * (2 : ℝ) ^ m) ∧
      FrostmanBallBound (2 * U) ((2 : ℝ) ^ m) (S m) :=
    fun m hm => hS m (Finset.mem_filter.1 hm).1
  have ha_high : ∀ m ∈ scales_high, ∀ P ∈ S m, ‖a P‖ ≤ 1 :=
    fun m hm => ha m (Finset.mem_filter.1 hm).1
  have hsplit_fn : ∀ x : Space 3,
      (∑ m ∈ scales, ∑ P ∈ S m, a P * halfWaveAtom χ P x) =
      (∑ m ∈ scales_low, ∑ P ∈ S m, a P * halfWaveAtom χ P x) +
      (∑ m ∈ scales_high, ∑ P ∈ S m, a P * halfWaveAtom χ P x) := by
    intro x
    exact (Finset.sum_filter_add_sum_filter_not scales p_low
      (fun m => ∑ P ∈ S m, a P * halfWaveAtom χ P x)).symm
  have hsplit_W :
      (∑ m ∈ scales_low, ((2 : ℝ) ^ m) ^ 2 * ((S m).card : ℝ)) +
      (∑ m ∈ scales_high, ((2 : ℝ) ^ m) ^ 2 * ((S m).card : ℝ)) =
      ∑ m ∈ scales, ((2 : ℝ) ^ m) ^ 2 * ((S m).card : ℝ) :=
    Finset.sum_filter_add_sum_filter_not scales p_low
      (fun m => ((2 : ℝ) ^ m) ^ 2 * ((S m).card : ℝ))
  have hset_eq :
      {x : Space 3 | lam ≤ ‖∑ m ∈ scales, ∑ P ∈ S m, a P * halfWaveAtom χ P x‖} =
      {x : Space 3 | lam / 2 + lam / 2 ≤
        ‖(∑ m ∈ scales_low, ∑ P ∈ S m, a P * halfWaveAtom χ P x) +
         (∑ m ∈ scales_high, ∑ P ∈ S m, a P * halfWaveAtom χ P x)‖} := by
    ext x
    simp only [mem_ofPred_eq, hsplit_fn x, add_halves]
  rw [hset_eq]
  have hvol_low := hC_low scales_low S a lam hlam2 hm_low hS_low ha_low
  have hvol_high := hC_high U scales_high S a lam hU hlam hm_high hS_high ha_high
  have hW_low_nonneg : 0 ≤ ∑ m ∈ scales_low, ((2 : ℝ) ^ m) ^ 2 * ((S m).card : ℝ) :=
    Finset.sum_nonneg fun _ _ => by positivity
  have hW_high_nonneg : 0 ≤ ∑ m ∈ scales_high, ((2 : ℝ) ^ m) ^ 2 * ((S m).card : ℝ) :=
    Finset.sum_nonneg fun _ _ => by positivity
  have hL_nonneg : 0 ≤ lam ^ (-pCrit 3 * (1 - δ)) := Real.rpow_nonneg (by linarith) _
  calc
    volume {x : Space 3 | lam / 2 + lam / 2 ≤
        ‖(∑ m ∈ scales_low, ∑ P ∈ S m, a P * halfWaveAtom χ P x) +
         (∑ m ∈ scales_high, ∑ P ∈ S m, a P * halfWaveAtom χ P x)‖}
      ≤ volume {x : Space 3 | lam / 2 ≤
          ‖∑ m ∈ scales_low, ∑ P ∈ S m, a P * halfWaveAtom χ P x‖} +
        volume {x : Space 3 | lam / 2 ≤
          ‖∑ m ∈ scales_high, ∑ P ∈ S m, a P * halfWaveAtom χ P x‖} :=
        level_set_add_le _ _
    _ ≤ ENNReal.ofReal (C_low * lam ^ (-pCrit 3 * (1 - δ)) *
          ∑ m ∈ scales_low, ((2 : ℝ) ^ m) ^ 2 * ((S m).card : ℝ)) +
        ENNReal.ofReal (C_high * lam ^ (-pCrit 3 * (1 - δ)) *
          ∑ m ∈ scales_high, ((2 : ℝ) ^ m) ^ 2 * ((S m).card : ℝ)) :=
        add_le_add hvol_low hvol_high
    _ ≤ ENNReal.ofReal (C * lam ^ (-pCrit 3 * (1 - δ)) *
          ∑ m ∈ scales_low, ((2 : ℝ) ^ m) ^ 2 * ((S m).card : ℝ)) +
        ENNReal.ofReal (C * lam ^ (-pCrit 3 * (1 - δ)) *
          ∑ m ∈ scales_high, ((2 : ℝ) ^ m) ^ 2 * ((S m).card : ℝ)) := by
        refine add_le_add (ENNReal.ofReal_le_ofReal ?_) (ENNReal.ofReal_le_ofReal ?_)
        · exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_left C_low C_high) hL_nonneg) hW_low_nonneg
        · exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_right C_low C_high) hL_nonneg) hW_high_nonneg
    _ = ENNReal.ofReal (C * lam ^ (-pCrit 3 * (1 - δ)) *
          ∑ m ∈ scales, ((2 : ℝ) ^ m) ^ (3 - 1) * ((S m).card : ℝ)) := by
        have h1 : 0 ≤ C * lam ^ (-pCrit 3 * (1 - δ)) *
            ∑ m ∈ scales_low, ((2 : ℝ) ^ m) ^ 2 * ((S m).card : ℝ) :=
          mul_nonneg (mul_nonneg hC_pos.le hL_nonneg) hW_low_nonneg
        have h2 : 0 ≤ C * lam ^ (-pCrit 3 * (1 - δ)) *
            ∑ m ∈ scales_high, ((2 : ℝ) ^ m) ^ 2 * ((S m).card : ℝ) :=
          mul_nonneg (mul_nonneg hC_pos.le hL_nonneg) hW_high_nonneg
        rw [← ENNReal.ofReal_add h1 h2, ← mul_add, hsplit_W]

end

end ZeroLossLocalSmoothing.Proofs
