-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ZeroLossLocalSmoothing.Defs
public import ZeroLossLocalSmoothing.Inputs
public import ZeroLossLocalSmoothing.Proofs.NullLineObstruction
public import ZeroLossLocalSmoothing.Proofs.Matching3D
public import ZeroLossLocalSmoothing.Proofs.WideContact3D
public import ZeroLossLocalSmoothing.Proofs.Mult3D
public import ZeroLossLocalSmoothing.Proofs.LocalEphi
public import ZeroLossLocalSmoothing.Proofs.StationaryPhase
public import ZeroLossLocalSmoothing.Proofs.SingleScale
public import ZeroLossLocalSmoothing.Proofs.ReductionToDist
public import ZeroLossLocalSmoothing.Proofs.ContinuousAndWeighted
public import ZeroLossLocalSmoothing.Proofs.LocalSmoothing
public import ZeroLossLocalSmoothing.Proofs.RadialMultCore
public import ZeroLossLocalSmoothing.Proofs.RadialMultEndpoint
public import ZeroLossLocalSmoothing.Proofs.RadialMultTrivial
public import ZeroLossLocalSmoothing.Proofs.RadialMultLogBR
public import ZeroLossLocalSmoothing.Proofs.ExtensionsAndPolish
public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

@[expose] public section

open Finset MeasureTheory Set
open scoped ENNReal ContDiff

namespace ZeroLossLocalSmoothing.PaperWire

noncomputable section

/-! ### Helper lemmas for wiring Statements.lean from `MasterDistEst d` -/

private lemma eLorentzNorm_diag_eq_eLpNorm_wire
    {α : Type*} [MeasurableSpace α] {μ : Measure α} [SFinite μ]
    {p : ℝ} (hp : 0 < p) {F : α → ℂ} (hF : Measurable F) :
    eLorentzNorm F p (ENNReal.ofReal p) μ =
      ENNReal.ofReal (p ^ (-(1 / p))) * eLpNorm F (ENNReal.ofReal p) μ := by
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  have hpt : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  have hdef : eLorentzNorm F p (ENNReal.ofReal p) μ =
      (∫⁻ t in Ioi (0 : ℝ),
        (ENNReal.ofReal t * (μ {x : α | t < ‖F x‖}) ^ (1 / p)) ^ (ENNReal.ofReal p).toReal *
          (ENNReal.ofReal t)⁻¹) ^ (1 / (ENNReal.ofReal p).toReal) := by
    unfold eLorentzNorm
    rw [if_neg (by push Not; exact ⟨hp, hp0⟩), if_neg hpt]
  rw [hdef, ENNReal.toReal_ofReal hp.le,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt hF.aestronglyMeasurable,
    ENNReal.toReal_ofReal hp.le]
  have hlayer : ∫⁻ t in Ioi (0 : ℝ),
      (ENNReal.ofReal t * (μ {x : α | t < ‖F x‖}) ^ (1 / p)) ^ p * (ENNReal.ofReal t)⁻¹ =
      ENNReal.ofReal p⁻¹ * ∫⁻ x : α, ‖F x‖ₑ ^ p ∂μ := by
    have h1 : ∫⁻ t in Ioi (0 : ℝ),
        (ENNReal.ofReal t * (μ {x : α | t < ‖F x‖}) ^ (1 / p)) ^ p * (ENNReal.ofReal t)⁻¹ =
        ∫⁻ t in Ioi (0 : ℝ), ∫⁻ x : α,
          ({z : ℝ × α | z.1 < ‖F z.2‖}).indicator (fun z => ENNReal.ofReal (z.1 ^ (p - 1))) (t, x) ∂μ := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      have hpow : (ENNReal.ofReal t * (μ {x : α | t < ‖F x‖}) ^ (1 / p)) ^ p * (ENNReal.ofReal t)⁻¹ =
          ENNReal.ofReal (t ^ (p - 1)) * μ {x : α | t < ‖F x‖} := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le, ← ENNReal.rpow_mul, one_div_mul_cancel hp.ne',
          ENNReal.rpow_one, mul_comm (ENNReal.ofReal t ^ p), mul_assoc, mul_comm (ENNReal.ofReal t ^ p)]
        have htp : ENNReal.ofReal t ^ p * (ENNReal.ofReal t)⁻¹ = ENNReal.ofReal (t ^ (p - 1)) := by
          rw [ENNReal.ofReal_rpow_of_nonneg ht.out.le hp.le, ← ENNReal.ofReal_inv_of_pos ht.out,
            ← ENNReal.ofReal_mul (Real.rpow_nonneg ht.out.le p), Real.rpow_sub ht.out,
            Real.rpow_one, div_eq_mul_inv]
        rw [mul_comm (ENNReal.ofReal t)⁻¹, htp, mul_comm]
      rw [hpow]
      have hset : MeasurableSet {x : α | t < ‖F x‖} := measurableSet_lt measurable_const hF.norm
      have hind : (fun x : α => ({z : ℝ × α | z.1 < ‖F z.2‖}).indicator
          (fun z => ENNReal.ofReal (z.1 ^ (p - 1))) (t, x)) =
          ({x : α | t < ‖F x‖}).indicator (fun _ => ENNReal.ofReal (t ^ (p - 1))) := by
        ext x; by_cases hx : t < ‖F x‖ <;> simp [hx]
      rw [hind, lintegral_indicator hset, setLIntegral_const]
    have hmeas_ind : Measurable (Function.uncurry fun t x =>
        ({z : ℝ × α | z.1 < ‖F z.2‖}).indicator (fun z => ENNReal.ofReal (z.1 ^ (p - 1))) (t, x)) :=
      (ENNReal.continuous_ofReal.measurable.comp (measurable_fst.pow_const (p - 1))).indicator
        (measurableSet_lt measurable_fst (hF.norm.comp measurable_snd))
    rw [h1, lintegral_lintegral_swap hmeas_ind.aemeasurable]
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun x => ?_
    have hind_x : ∫⁻ t in Ioi (0 : ℝ),
        ({z : ℝ × α | z.1 < ‖F z.2‖}).indicator (fun z => ENNReal.ofReal (z.1 ^ (p - 1))) (t, x) =
        ∫⁻ t in Ioo (0 : ℝ) ‖F x‖, ENNReal.ofReal (t ^ (p - 1)) := by
      rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioo]
      refine lintegral_congr fun t => ?_
      by_cases h1' : 0 < t <;> by_cases h2' : t < ‖F x‖ <;> simp [h1', h2']
    rw [hind_x]
    by_cases hFx : ‖F x‖ = 0
    · have hzero : ‖F x‖ₑ = 0 := by rw [← eNorm_norm, hFx, eNorm_zero]
      simp [hFx, hzero, ENNReal.zero_rpow_of_pos hp]
    · have hFx_pos : 0 < ‖F x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hFx)
      have hftc : ∫⁻ t in Ioo (0 : ℝ) ‖F x‖, ENNReal.ofReal (t ^ (p - 1)) =
          ENNReal.ofReal (p⁻¹ * ‖F x‖ ^ p) := by
        have hint_r : IntervalIntegrable (fun t : ℝ => t ^ (p - 1)) volume 0 ‖F x‖ :=
          intervalIntegral.intervalIntegrable_rpow' (by linarith)
        have hint_oo : IntegrableOn (fun t : ℝ => t ^ (p - 1)) (Ioo 0 ‖F x‖) volume :=
          hint_r.1.mono_set Set.Ioo_subset_Ioc_self
        rw [← ofReal_integral_eq_lintegral_ofReal hint_oo
          ((ae_restrict_mem measurableSet_Ioo).mono fun t ht => Real.rpow_nonneg ht.1.le _),
          ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le hFx_pos.le,
          integral_rpow (Or.inl (by linarith)), sub_add_cancel, Real.zero_rpow hp.ne', sub_zero,
          div_eq_inv_mul]
      rw [hftc, ENNReal.ofReal_mul (inv_nonneg.mpr hp.le),
        ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le,
        ← Real.eNorm_eq_ofReal (norm_nonneg _), eNorm_norm]
  rw [hlayer, ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hp.le),
    ENNReal.ofReal_rpow_of_nonneg (inv_nonneg.mpr hp.le) (one_div_nonneg.mpr hp.le),
    Real.inv_rpow hp.le, ← Real.rpow_neg hp.le]

private lemma invFT_measurable {d : ℕ} (F : Space d → ℂ) (hF : Integrable F volume) :
    Measurable (invFourierTransform F) := by
  have hcont : Continuous (invFourierTransform F) := by
    refine continuous_of_dominated
      (bound := fun ξ => ‖F ξ‖)
      (fun x => ?_)
      (fun x => Filter.Eventually.of_forall fun ξ => ?_)
      hF.norm
      (Filter.Eventually.of_forall fun ξ => ?_)
    · exact (hF.aestronglyMeasurable.mul
        ((Complex.continuous_exp.comp (by fun_prop)).aestronglyMeasurable))
    · rw [norm_mul]
      have he : ‖ePhase (inner ℝ x ξ)‖ = 1 := by
        unfold ePhase
        rw [show (2 : ℂ) * ↑Real.pi * Complex.I * ↑(inner ℝ x ξ) =
            ↑(2 * Real.pi * inner ℝ x ξ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I]
      rw [he, mul_one]
    · unfold ePhase; fun_prop
  exact hcont.measurable

private lemma kappa1D_measurable (φ m₀ : ℝ → ℂ)
    (hφ_smooth : ContDiff ℝ (∞ : WithTop ℕ∞) φ) (hφ_cpt : HasCompactSupport φ)
    (hm₀ : Measurable m₀) (hM : ∃ M : ℝ, ∀ r : ℝ, ‖m₀ r‖ ≤ M) (t : ℝ) :
    Measurable (kappa1D φ m₀ t) := by
  rcases hM with ⟨M, hM⟩
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hφ_int : Integrable (fun ρ : ℝ => ‖φ ρ‖ * M) (volume.restrict (Ioi (0 : ℝ))) :=
    ((hφ_smooth.continuous.norm.integrable_of_hasCompactSupport hφ_cpt.norm).mul_const M).integrableOn
  have hcont : Continuous (kappa1D φ m₀ t) := by
    refine continuous_of_dominated
      (bound := fun ρ => ‖φ ρ‖ * M)
      (fun u => ?_)
      (fun u => Filter.Eventually.of_forall fun ρ => ?_)
      hφ_int
      (Filter.Eventually.of_forall fun ρ => ?_)
    · have h1 : AEStronglyMeasurable (fun ρ : ℝ => φ ρ * m₀ (t * ρ)) (volume.restrict (Ioi 0)) :=
        (hφ_smooth.continuous.measurable.mul (hm₀.comp (measurable_const.mul measurable_id))).aestronglyMeasurable
      have h2 : AEStronglyMeasurable (fun ρ : ℝ => ePhase (u * ρ)) (volume.restrict (Ioi 0)) :=
        (Complex.continuous_exp.comp (by fun_prop)).aestronglyMeasurable
      exact h1.mul h2
    · rw [norm_mul, norm_mul]
      have he : ‖ePhase (u * ρ)‖ = 1 := by
        unfold ePhase
        have : (2 : ℂ) * ↑Real.pi * Complex.I * ↑(u * ρ) = ↑(2 * Real.pi * (u * ρ)) * Complex.I := by
          push_cast; ring
        rw [this, Complex.norm_exp_ofReal_mul_I]
      rw [he, mul_one]
      exact mul_le_mul_of_nonneg_left (hM _) (norm_nonneg _)
    · unfold ePhase; fun_prop
  exact hcont.measurable

private lemma exists_radialDyadicPartition (d : ℕ) :
    Nonempty (RadialDyadicPartition d) := by
  let b : ContDiffBump (0 : ℝ) := ⟨9 / 8, 7 / 4, by norm_num, by norm_num⟩
  let η : Space d → ℂ := fun ξ => (((b ‖ξ‖ - b (2 * ‖ξ‖) : ℝ) : ℂ))
  have hb_one : ∀ t : ℝ, 0 ≤ t → t ≤ 9 / 8 → b t = 1 := fun t ht0 ht1 =>
    b.one_of_mem_closedBall (by simp [b, Metric.mem_closedBall, abs_of_nonneg ht0, ht1])
  have hb_zero : ∀ t : ℝ, 7 / 4 ≤ t → b t = 0 := fun t ht =>
    b.zero_of_le_dist (by simp [b, abs_of_nonneg (by linarith : 0 ≤ t), ht])
  have hη_supp_Icc : tsupport η ⊆ {ξ : Space d | (9 / 16 : ℝ) ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ 7 / 4} := by
    refine closure_minimal ?_ ((isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const))
    intro ξ hξ
    have hdiff : b ‖ξ‖ - b (2 * ‖ξ‖) ≠ 0 := fun h0 => hξ (by dsimp only [η]; rw [h0]; simp)
    constructor
    · by_contra hlt; push Not at hlt
      have h1 := hb_one ‖ξ‖ (norm_nonneg _) (by linarith)
      have h2 := hb_one (2 * ‖ξ‖) (by positivity) (by linarith)
      exact hdiff (by linarith)
    · by_contra hgt; push Not at hgt
      have h1 := hb_zero ‖ξ‖ (by linarith)
      have h2 := hb_zero (2 * ‖ξ‖) (by linarith)
      exact hdiff (by linarith)
  have hη_smooth : ContDiff ℝ (∞ : WithTop ℕ∞) η := by
    rw [contDiff_iff_contDiffAt]
    intro ξ
    by_cases h0 : ξ = 0
    · subst h0
      have hev : η =ᶠ[nhds (0 : Space d)] fun _ => 0 := by
        filter_upwards [Metric.ball_mem_nhds (0 : Space d) (by norm_num : (0 : ℝ) < 1 / 2)] with x hx
        rw [Metric.mem_ball, dist_zero_right] at hx
        have h1 := hb_one ‖x‖ (norm_nonneg _) (by linarith)
        have h2 := hb_one (2 * ‖x‖) (by positivity) (by linarith)
        simp [η, h1, h2]
      exact contDiffAt_const.congr_of_eventuallyEq hev
    · have hnorm : ContDiffAt ℝ (∞ : WithTop ℕ∞) (fun x : Space d => ‖x‖) ξ :=
        contDiffAt_norm ℝ h0
      have h1 : ContDiffAt ℝ (∞ : WithTop ℕ∞) (fun x : Space d => b ‖x‖) ξ :=
        b.contDiff.contDiffAt.comp ξ hnorm
      have h2 : ContDiffAt ℝ (∞ : WithTop ℕ∞) (fun x : Space d => b (2 * ‖x‖)) ξ :=
        b.contDiff.contDiffAt.comp ξ (contDiffAt_const.mul hnorm)
      exact Complex.ofRealCLM.contDiff.contDiffAt.comp ξ (h1.sub h2)
  refine ⟨⟨η, hη_smooth, fun ξ₁ ξ₂ h => by simp [η, h], ?_, ?_⟩⟩
  · intro ξ hξ
    have h := hη_supp_Icc hξ
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  · intro ξ hξ
    have hρ : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
    let N : ℕ := ⌈max (2 * ‖ξ‖) (2 / ‖ξ‖)⌉₊ + 1
    have h2N : (N : ℝ) < (2 : ℝ) ^ N := by exact_mod_cast Nat.lt_two_pow_self
    have hN1 : 2 * ‖ξ‖ < (2 : ℝ) ^ N := by
      have h1 : 2 * ‖ξ‖ ≤ (⌈max (2 * ‖ξ‖) (2 / ‖ξ‖)⌉₊ : ℝ) :=
        le_trans (le_max_left _ _) (Nat.le_ceil _)
      have h2 : (⌈max (2 * ‖ξ‖) (2 / ‖ξ‖)⌉₊ : ℝ) < (N : ℝ) := by simp [N]
      linarith
    have hN2 : 2 / ‖ξ‖ < (2 : ℝ) ^ N := by
      have h1 : 2 / ‖ξ‖ ≤ (⌈max (2 * ‖ξ‖) (2 / ‖ξ‖)⌉₊ : ℝ) :=
        le_trans (le_max_right _ _) (Nat.le_ceil _)
      have h2 : (⌈max (2 * ‖ξ‖) (2 / ‖ξ‖)⌉₊ : ℝ) < (N : ℝ) := by simp [N]
      linarith
    have hfin : ∀ k : ℤ, k ∉ Finset.Icc (-(N : ℤ)) (N : ℤ) → η ((2 : ℝ) ^ (-k) • ξ) = 0 := by
      intro k hk
      rw [Finset.mem_Icc] at hk
      have hnorm_k : ‖(2 : ℝ) ^ (-k) • ξ‖ = (2 : ℝ) ^ (-k) * ‖ξ‖ := by
        rw [norm_smul, Real.norm_of_nonneg (zpow_nonneg (by norm_num) _)]
      by_contra hne
      have hmem := hη_supp_Icc (subset_tsupport _ (Function.mem_support.mpr hne))
      change (9 / 16 : ℝ) ≤ ‖(2 : ℝ) ^ (-k) • ξ‖ ∧ ‖(2 : ℝ) ^ (-k) • ξ‖ ≤ 7 / 4 at hmem
      rw [hnorm_k] at hmem
      push Not at hk
      by_cases hle : -(N : ℤ) ≤ k
      · have hgt : (N : ℤ) < k := hk hle
        have hpow : (2 : ℝ) ^ (-k) ≤ (2 : ℝ) ^ (-(N : ℤ)) :=
          zpow_le_zpow_right₀ (by norm_num) (by omega)
        have h1 : (2 : ℝ) ^ (-k) * ‖ξ‖ ≤ (2 : ℝ) ^ (-(N : ℤ)) * ‖ξ‖ :=
          mul_le_mul_of_nonneg_right hpow hρ.le
        have h2 : (2 : ℝ) ^ (-(N : ℤ)) * ‖ξ‖ < 1 / 2 := by
          rw [zpow_neg, zpow_natCast, inv_mul_eq_div, div_lt_iff₀ (pow_pos two_pos N)]
          linarith
        linarith [hmem.1]
      · have hlt : k < -(N : ℤ) := not_le.mp hle
        have hpow : (2 : ℝ) ^ (N : ℤ) ≤ (2 : ℝ) ^ (-k) :=
          zpow_le_zpow_right₀ (by norm_num) (by omega)
        have h1 : (2 : ℝ) ^ (N : ℤ) * ‖ξ‖ ≤ (2 : ℝ) ^ (-k) * ‖ξ‖ :=
          mul_le_mul_of_nonneg_right hpow hρ.le
        have h2 : 2 < (2 : ℝ) ^ (N : ℤ) * ‖ξ‖ := by
          rw [zpow_natCast]; exact (div_lt_iff₀ hρ).mp hN2
        linarith [hmem.2]
    have hhs : HasSum (fun k : ℤ => η ((2 : ℝ) ^ (-k) • ξ))
        (∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), η ((2 : ℝ) ^ (-k) • ξ)) :=
      hasSum_sum_of_ne_finset_zero fun k hk => hfin k hk
    have htele : ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), η ((2 : ℝ) ^ (-k) • ξ) =
        ((b ((2 : ℝ) ^ (-(N : ℤ)) * ‖ξ‖) - b ((2 : ℝ) ^ ((N : ℤ) + 1) * ‖ξ‖) : ℝ) : ℂ) := by
      have hterm : ∀ k : ℤ, η ((2 : ℝ) ^ (-k) • ξ) =
          (((b ((2 : ℝ) ^ (-k) * ‖ξ‖) : ℝ) : ℂ) - ((b ((2 : ℝ) ^ (-(k - 1)) * ‖ξ‖) : ℝ) : ℂ)) := by
        intro k
        have hnorm_k : ‖(2 : ℝ) ^ (-k) • ξ‖ = (2 : ℝ) ^ (-k) * ‖ξ‖ := by
          rw [norm_smul, Real.norm_of_nonneg (zpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (-k))]
        simp only [η, hnorm_k, Complex.ofReal_sub]
        congr 3
        rw [show -(k - 1) = 1 + -k by ring, zpow_add₀ (by norm_num), zpow_one, mul_assoc]
      simp_rw [hterm]
      have hshift : ∀ m : ℕ, ∑ j ∈ Finset.range m,
          ((((b ((2 : ℝ) ^ (-( (-(N : ℤ)) + (j : ℤ) )) * ‖ξ‖) : ℝ) : ℂ)) -
            (((b ((2 : ℝ) ^ (-((-(N : ℤ)) + (j : ℤ) - 1)) * ‖ξ‖) : ℝ) : ℂ))) =
          ((b ((2 : ℝ) ^ (-((-(N : ℤ)) + (m : ℤ) - 1)) * ‖ξ‖) : ℝ) : ℂ) -
            ((b ((2 : ℝ) ^ (-((-(N : ℤ)) - 1)) * ‖ξ‖) : ℝ) : ℂ) := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          rw [Finset.sum_range_succ, ih]
          have : -((-(N : ℤ)) + ((m + 1 : ℕ) : ℤ) - 1) = -((-(N : ℤ)) + (m : ℤ)) := by push_cast; ring
          rw [this]; ring
      -- Rewrite `Finset.Icc (-N) N` as image of `Finset.range (2*N + 1)`
      have hIcc : Finset.Icc (-(N : ℤ)) (N : ℤ) =
          (Finset.range (2 * N + 1)).image (fun j : ℕ => -(N : ℤ) + (j : ℤ)) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
        constructor
        · intro ⟨h1, h2⟩
          refine ⟨(k + N).toNat, ?_, ?_⟩ <;> omega
        · rintro ⟨j, hj, rfl⟩; omega
      rw [hIcc, Finset.sum_image (fun a _ b _ h => by omega)]
      have hs := hshift (2 * N + 1)
      -- Wait: `-( -N + j - 1 ) = N + 1 - j` and `-(-N + j) = N - j`, so `hs` has the exact sign!
      have heq1 : -((-(N : ℤ)) + ((2 * N + 1 : ℕ) : ℤ) - 1) = -(N : ℤ) := by push_cast; ring
      have heq2 : -((-(N : ℤ)) - 1) = (N : ℤ) + 1 := by ring
      rw [hs, heq1, heq2, Complex.ofReal_sub]
    rw [htele] at hhs
    have hlow : (2 : ℝ) ^ (-(N : ℤ)) * ‖ξ‖ ≤ 9 / 8 := by
      rw [zpow_neg, zpow_natCast, inv_mul_eq_div, div_le_iff₀ (pow_pos two_pos N)]
      linarith
    have hhi : 7 / 4 ≤ (2 : ℝ) ^ ((N : ℤ) + 1) * ‖ξ‖ := by
      have h1 : 2 < (2 : ℝ) ^ (N : ℤ) * ‖ξ‖ := by
        rw [zpow_natCast]; exact (div_lt_iff₀ hρ).mp hN2
      have h2 : (2 : ℝ) ^ (N : ℤ) ≤ (2 : ℝ) ^ ((N : ℤ) + 1) :=
        zpow_le_zpow_right₀ (by norm_num) (by omega)
      nlinarith
    rwa [hb_one _ (by positivity) hlow, hb_zero _ hhi, sub_zero, Complex.ofReal_one] at hhs

private lemma exists_nonzero_schwartz (d : ℕ) :
    ∃ g : SchwartzMap (Space d) ℂ, ∃ x : Space d, g x ≠ 0 := by
  let b : ContDiffBump (0 : Space d) := ⟨1, 2, by norm_num, by norm_num⟩
  have hsm : ContDiff ℝ (∞ : WithTop ℕ∞) (fun x : Space d => (b x : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp b.contDiff
  have hcpt : HasCompactSupport (fun x : Space d => (b x : ℂ)) :=
    b.hasCompactSupport.comp_left Complex.ofReal_zero
  refine ⟨hcpt.toSchwartzMap hsm, 0, ?_⟩
  change (b 0 : ℂ) ≠ 0
  rw [b.one_of_mem_closedBall (Metric.mem_closedBall_self (by norm_num))]
  simp

private def dilateSchwartz {d : ℕ} (t : ℝ) (ht : 0 < t) (g : SchwartzMap (Space d) ℂ) :
    SchwartzMap (Space d) ℂ :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (LinearEquiv.smulOfNeZero ℝ (Space d) t ht.ne').toContinuousLinearEquiv g

private lemma dilateSchwartz_apply {d : ℕ} (t : ℝ) (ht : 0 < t) (g : SchwartzMap (Space d) ℂ)
    (x : Space d) :
    dilateSchwartz t ht g x = g (t • x) := rfl

private lemma eLpNorm_dilateSchwartz {d : ℕ} {t p : ℝ} (ht : 0 < t) (hp : 0 < p)
    (g : SchwartzMap (Space d) ℂ) :
    eLpNorm (fun x => dilateSchwartz t ht g x) (ENNReal.ofReal p) volume =
      ENNReal.ofReal (t ^ (-(d : ℝ) / p)) * eLpNorm (fun x => g x) (ENNReal.ofReal p) volume := by
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  have hpt : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt
      (dilateSchwartz t ht g).continuous.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt g.continuous.aestronglyMeasurable,
    ENNReal.toReal_ofReal hp.le]
  have hchg : ∫⁻ x : Space d, ‖g (t • x)‖ₑ ^ p =
      ENNReal.ofReal (t ^ (-(d : ℝ))) * ∫⁻ y : Space d, ‖g y‖ₑ ^ p := by
    have hdim : Module.finrank ℝ (Space d) = d := by simp [Space]
    let e : Space d ≃ᵐ Space d := (Homeomorph.smul (Units.mk0 t ht.ne')).toMeasurableEquiv
    have hcoe : (e : Space d → Space d) = (t • ·) := by ext x; simp [e, Units.smul_def]
    change ∫⁻ x : Space d, (fun y => ‖g y‖ₑ ^ p) (e x) = _
    rw [← lintegral_map_equiv (fun y => ‖g y‖ₑ ^ p) e, hcoe,
      Measure.map_addHaar_smul (volume : Measure (Space d)) ht.ne',
      hdim, abs_of_pos (inv_pos.mpr (pow_pos ht d)), lintegral_smul_measure, smul_eq_mul]
    congr 1
    rw [Real.rpow_neg ht.le, Real.rpow_natCast]
  change (∫⁻ x : Space d, ‖g (t • x)‖ₑ ^ p) ^ (1 / p) = _
  rw [hchg, ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hp.le),
    ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg ht.le _) (one_div_nonneg.mpr hp.le),
    ← Real.rpow_mul ht.le]
  congr 2; ring

private lemma eLpNorm_pos_of_ne_zero {d : ℕ} {p : ℝ} (hp : 0 < p)
    (g : SchwartzMap (Space d) ℂ) (hg_ne : ∃ x : Space d, g x ≠ 0) :
    0 < eLpNorm (fun x => g x) (ENNReal.ofReal p) volume := by
  rcases hg_ne with ⟨x₀, hx₀⟩
  by_contra hle
  push Not at hle
  have hzero : eLpNorm (fun x => g x) (ENNReal.ofReal p) volume = 0 := le_antisymm hle zero_le
  have hae : (fun x => g x) =ᵐ[volume] 0 :=
    (eLpNorm_eq_zero_iff (ENNReal.ofReal_pos.mpr hp).ne').mp hzero
  have heq : (fun x => g x) = 0 :=
    Measure.eq_of_ae_eq hae g.continuous continuous_const
  exact hx₀ (congrFun heq x₀)

private lemma eLpNorm_radialMultiplierDilatedOp_le {d : ℕ} (m₀ : ℝ → ℂ)
    {p : ℝ} (hp : 0 < p) (g : SchwartzMap (Space d) ℂ)
    (hg_rad : ∀ x₁ x₂ : Space d, ‖x₁‖ = ‖x₂‖ → g x₁ = g x₂)
    (hg_ne : ∃ x : Space d, g x ≠ 0)
    {t : ℝ} (ht : 0 < t) :
    ENNReal.ofReal (t ^ ((d : ℝ) / p)) *
        eLpNorm (radialMultiplierDilatedOp m₀ t g) (ENNReal.ofReal p) volume ≤
      eLpNorm (fun x => g x) (ENNReal.ofReal p) volume *
        radialMultiplierLpOpNormRadial d m₀ p := by
  let gt := dilateSchwartz t ht g
  have hgt_rad : ∀ x₁ x₂ : Space d, ‖x₁‖ = ‖x₂‖ → gt x₁ = gt x₂ := by
    intro x₁ x₂ hnorm
    apply hg_rad
    simp [norm_smul, hnorm]
  have hgt_ne : ∃ x : Space d, gt x ≠ 0 := by
    rcases hg_ne with ⟨x₀, hx₀⟩
    exact ⟨t⁻¹ • x₀, by change g (t • (t⁻¹ • x₀)) ≠ 0; rwa [smul_inv_smul₀ ht.ne']⟩
  have hgt_pos : 0 < eLpNorm (fun x => gt x) (ENNReal.ofReal p) volume :=
    eLpNorm_pos_of_ne_zero hp gt hgt_ne
  have hgt_lt : eLpNorm (fun x => gt x) (ENNReal.ofReal p) volume < ⊤ :=
    (gt.memLp (ENNReal.ofReal p) (ENNReal.ofReal_pos.mpr hp).ne' volume).eLpNorm_lt_top
  have hop_eq : radialMultiplierDilatedOp m₀ t g = radialMultiplierOp m₀ gt := rfl
  have hle_sup : eLpNorm (radialMultiplierOp m₀ gt) (ENNReal.ofReal p) volume /
      eLpNorm (fun x => gt x) (ENNReal.ofReal p) volume ≤
      radialMultiplierLpOpNormRadial d m₀ p := by
    unfold radialMultiplierLpOpNormRadial
    exact le_iSup_of_le gt (le_iSup_of_le hgt_rad (le_iSup_of_le hgt_pos le_rfl))
  have hmul : eLpNorm (radialMultiplierOp m₀ gt) (ENNReal.ofReal p) volume ≤
      eLpNorm (fun x => gt x) (ENNReal.ofReal p) volume *
        radialMultiplierLpOpNormRadial d m₀ p := by
    calc eLpNorm (radialMultiplierOp m₀ gt) (ENNReal.ofReal p) volume
        = (eLpNorm (radialMultiplierOp m₀ gt) (ENNReal.ofReal p) volume /
            eLpNorm (fun x => gt x) (ENNReal.ofReal p) volume) *
            eLpNorm (fun x => gt x) (ENNReal.ofReal p) volume :=
          (ENNReal.div_mul_cancel hgt_pos.ne' hgt_lt.ne).symm
      _ ≤ radialMultiplierLpOpNormRadial d m₀ p *
            eLpNorm (fun x => gt x) (ENNReal.ofReal p) volume :=
          mul_le_mul' hle_sup le_rfl
      _ = eLpNorm (fun x => gt x) (ENNReal.ofReal p) volume *
            radialMultiplierLpOpNormRadial d m₀ p := mul_comm _ _
  rw [hop_eq]
  calc ENNReal.ofReal (t ^ ((d : ℝ) / p)) *
        eLpNorm (radialMultiplierOp m₀ gt) (ENNReal.ofReal p) volume
      ≤ ENNReal.ofReal (t ^ ((d : ℝ) / p)) *
        (eLpNorm (fun x => gt x) (ENNReal.ofReal p) volume *
          radialMultiplierLpOpNormRadial d m₀ p) := mul_le_mul' le_rfl hmul
    _ = (ENNReal.ofReal (t ^ ((d : ℝ) / p)) * ENNReal.ofReal (t ^ (-(d : ℝ) / p))) *
        (eLpNorm (fun x => g x) (ENNReal.ofReal p) volume *
          radialMultiplierLpOpNormRadial d m₀ p) := by
        rw [eLpNorm_dilateSchwartz ht hp g]; ring
    _ = eLpNorm (fun x => g x) (ENNReal.ofReal p) volume *
        radialMultiplierLpOpNormRadial d m₀ p := by
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _), ← Real.rpow_add ht]
        have h0 : (d : ℝ) / p + -(d : ℝ) / p = 0 := by ring
        rw [h0, Real.rpow_zero, ENNReal.ofReal_one, one_mul]

/-! ### All 8 Main Theorems from `MasterDistEst d` -/

theorem thm_1_1_i_wire
    (d : ℕ) (hd : 3 ≤ d)
    (hDist : Proofs.MasterDistEst d)
    (p : ℝ) (hp1 : 1 < p) (hpc : p < pCrit d)
    (χ : ℝ → ℂ) (hχ_smooth : ContDiff ℝ (∞ : WithTop ℕ∞) χ)
    (hχ_cpt : HasCompactSupport χ) (hχ_supp : tsupport χ ⊆ Ioi (0 : ℝ)) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (Pset : Finset (Param d)),
        IsParamSeparated 1 Pset →
        (∀ P ∈ Pset, 1 ≤ P.2) →
        ∀ (c : Param d → ℂ),
          (eLpNorm (fun x => ∑ P ∈ Pset, c P * halfWaveAtom χ P x)
              (ENNReal.ofReal p) volume) ^ p ≤
            ENNReal.ofReal (C * ∑ P ∈ Pset, P.2 ^ (d - 1) * ‖c P‖ ^ p) ∧
          (eLpNorm (fun x => ∑ P ∈ Pset, c P * smoothedSphereMeasure χ P x)
              (ENNReal.ofReal p) volume) ^ p ≤
            ENNReal.ofReal (C * ∑ P ∈ Pset, P.2 ^ (d - 1) * ‖c P‖ ^ p) := by
  have hSig := Proofs.lem_2_1_sigma_expansion d hd
  have hFP := Proofs.lem_2_2_FP_asymp d hd hSig
  have hHW := Proofs.prop_2_5_reduction_to_dist d hd hDist hFP p hp1 hpc
  have hSph := Proofs.thm_1_1_i_spheres_from_halfwave d hd p hp1 hpc hSig hHW
  obtain ⟨C₁, hC₁, h1⟩ := hHW χ hχ_smooth hχ_cpt hχ_supp
  obtain ⟨C₂, hC₂, h2⟩ := hSph χ hχ_smooth hχ_cpt hχ_supp
  refine ⟨max C₁ C₂, lt_of_lt_of_le hC₁ (le_max_left _ _), fun Pset hsep hrad c => ?_⟩
  have hsum_nn : 0 ≤ ∑ P ∈ Pset, P.2 ^ (d - 1) * ‖c P‖ ^ p :=
    Finset.sum_nonneg fun P hP => mul_nonneg (pow_nonneg (by linarith [hrad P hP]) _)
      (Real.rpow_nonneg (norm_nonneg _) _)
  refine ⟨(h1 Pset hsep hrad c).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hsum_nn)),
    (h2 Pset hsep hrad c).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hsum_nn))⟩

theorem thm_1_1_ii_wire
    (d : ℕ) (hd : 3 ≤ d)
    (hDist : Proofs.MasterDistEst d)
    (p : ℝ) (hp1 : 1 < p) (hpc : p < pCrit d)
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
  have hSig := Proofs.lem_2_1_sigma_expansion d hd
  have hFP := Proofs.lem_2_2_FP_asymp d hd hSig
  have hHW := Proofs.prop_2_5_reduction_to_dist d hd hDist hFP p hp1 hpc
  have hSph := Proofs.thm_1_1_i_spheres_from_halfwave d hd p hp1 hpc hSig hHW
  have hCont := Proofs.cor_7_1_cont_annular d hd p hp1 hpc hHW hSph
  exact Proofs.thm_1_1_ii_from_cont_annular d hd p hp1 hpc hCont ψ hψ_vanish

theorem thm_1_1_iii_wire
    (d : ℕ) (hd : 3 ≤ d)
    (hDist : Proofs.MasterDistEst d)
    (p a b : ℝ) (hp1 : 1 < p) (hpc : p < pCrit d) (ha : 0 < a) (hab : a < b) :
    ∃ C : ℝ, 0 < C ∧
      (∀ (K : Space d → ℂ),
        AEStronglyMeasurable K volume →
        (∀ x₁ x₂ : Space d, ‖x₁‖ = ‖x₂‖ → K x₁ = K x₂) →
        eLpNorm K (ENNReal.ofReal p) volume < ⊤ →
        DistFourierSuppIn K {ξ : Space d | a ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ b} →
        ∀ (μ : LocallyFiniteComplexMeasure d),
          unitCellNorm p μ < ⊤ →
          eLpNorm (convWithMeasure K μ) (ENNReal.ofReal p) volume ≤
            ENNReal.ofReal C * eLpNorm K (ENNReal.ofReal p) volume * unitCellNorm p μ) ∧
      (∀ (K : Space d → ℂ),
        AEStronglyMeasurable K volume →
        (∀ x₁ x₂ : Space d, ‖x₁‖ = ‖x₂‖ → K x₁ = K x₂) →
        eLpNorm K (ENNReal.ofReal p) volume < ⊤ →
        DistFourierSuppIn K {ξ : Space d | a ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ b} →
        ∀ (Γ : Space (d - 1) → ℝ), Measurable Γ →
        ∀ (g : Space (d - 1) → ℂ),
          AEStronglyMeasurable g volume →
          eLpNorm g (ENNReal.ofReal p) volume < ⊤ →
          eLpNorm (fun x : Space d =>
              ∫ u : Space (d - 1), K (x - embedGraph d Γ u) * g u)
            (ENNReal.ofReal p) volume ≤
            ENNReal.ofReal C * eLpNorm K (ENNReal.ofReal p) volume *
              eLpNorm g (ENNReal.ofReal p) volume) := by
  have hSig := Proofs.lem_2_1_sigma_expansion d hd
  have hFP := Proofs.lem_2_2_FP_asymp d hd hSig
  have hHW := Proofs.prop_2_5_reduction_to_dist d hd hDist hFP p hp1 hpc
  have hSph := Proofs.thm_1_1_i_spheres_from_halfwave d hd p hp1 hpc hSig hHW
  exact Proofs.thm_1_1_iii_from_discrete d hd p a b hp1 hpc ha hab hSph

theorem thm_1_2_i_wire
    (d : ℕ) (hd : 3 ≤ d)
    (hDist : Proofs.MasterDistEst d)
    (q : ℝ) (hqc : qCrit d < q)
    (part : RadialDyadicPartition d) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      ∀ (f : SchwartzMap (Space d) ℂ),
        eLpNorm (fun z : Space d × ℝ => halfWave z.2 (fun x => f x) z.1)
          (ENNReal.ofReal q) (volume.prod (volume.restrict (Icc 1 2))) ≤
          ENNReal.ofReal C₁ * besovNorm part (sPlus d q) q q f ∧
        besovNorm part (sPlus d q) q q f ≤
          ENNReal.ofReal C₂ * sobolevNorm (sPlus d q) q f := by
  have hSig := Proofs.lem_2_1_sigma_expansion d hd
  have hFP := Proofs.lem_2_2_FP_asymp d hd hSig
  have hCont : ∀ p : ℝ, 1 < p → p < pCrit d → Proofs.ContAnnularProp d p := fun p hp1 hpc =>
    let hHW := Proofs.prop_2_5_reduction_to_dist d hd hDist hFP p hp1 hpc
    let hSph := Proofs.thm_1_1_i_spheres_from_halfwave d hd p hp1 hpc hSig hHW
    Proofs.cor_7_1_cont_annular d hd p hp1 hpc hHW hSph
  exact Proofs.thm_1_2_i_from_cont_annular d hd hCont q hqc part

theorem thm_1_2_ii_wire
    (d : ℕ) (hd : 3 ≤ d)
    (hDist : Proofs.MasterDistEst d)
    (q : ℝ) (hqc : qCrit d < q)
    (χ : Space d → ℂ) (hχ_smooth : ContDiff ℝ (∞ : WithTop ℕ∞) χ)
    (hχ_cpt : HasCompactSupport χ) (hχ_zero : (0 : Space d) ∉ tsupport χ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (f : SchwartzMap (Space d) ℂ),
        ∫⁻ r in Ioi (1 : ℝ),
          ENNReal.ofReal (r ^ (((d : ℝ) - 1) * (1 - q / 2))) *
            ∫⁻ y : Space d,
              (ENNReal.ofReal ‖halfWave r (freqProj χ (fun x => f x)) y‖) ^ q ≤
          ENNReal.ofReal C * (eLpNorm (fun x => f x) (ENNReal.ofReal q) volume) ^ q := by
  have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hq2 : 2 < q := by
    have : 2 < qCrit d := by unfold qCrit; rw [lt_div_iff₀ (by linarith)]; linarith
    linarith
  have hp1 : 1 < q / (q - 1) := by rw [one_lt_div (by linarith)]; linarith
  have hpc : q / (q - 1) < pCrit d := by
    unfold pCrit qCrit at *
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    rw [div_lt_iff₀ (by linarith)] at hqc
    nlinarith
  have hSig := Proofs.lem_2_1_sigma_expansion d hd
  have hFP := Proofs.lem_2_2_FP_asymp d hd hSig
  have hHW := Proofs.prop_2_5_reduction_to_dist d hd hDist hFP (q / (q - 1)) hp1 hpc
  exact Proofs.thm_1_2_ii_from_discrete d hd q hqc hHW χ hχ_smooth hχ_cpt hχ_zero

theorem thm_1_3_wire
    (d : ℕ) (hd : 3 ≤ d)
    (hDist : Proofs.MasterDistEst d)
    (part : RadialDyadicPartition d)
    (g : SchwartzMap (Space d) ℂ) (hg_ne : ∃ x : Space d, g x ≠ 0)
    (φ : ℝ → ℂ) (hφ_smooth : ContDiff ℝ (∞ : WithTop ℕ∞) φ)
    (hφ_cpt : HasCompactSupport φ) (hφ_supp : tsupport φ ⊆ Ioi (0 : ℝ))
    (hφ_ne : ∃ ρ : ℝ, φ ρ ≠ 0) :
    (∀ (p : ℝ), 1 < p → p < pCrit d →
      ∃ C : ℝ, 0 < C ∧
        ∀ (m₀ : ℝ → ℂ), Measurable m₀ → (∃ M : ℝ, ∀ r : ℝ, ‖m₀ r‖ ≤ M) →
          let Q1 := radialMultiplierLpOpNorm d m₀ p
          let Q2 := ⨆ k : ℤ,
            eLpNorm (invFourierTransform (fun ξ => part.η ξ * m₀ ((2 : ℝ) ^ k * ‖ξ‖)))
              (ENNReal.ofReal p) volume
          let Q3 := ⨆ t ∈ Ioi (0 : ℝ),
            ENNReal.ofReal (t ^ ((d : ℝ) / p)) *
              eLpNorm (radialMultiplierDilatedOp m₀ t g) (ENNReal.ofReal p) volume
          let Q4 := ⨆ t ∈ Ioi (0 : ℝ),
            (∫⁻ u : ℝ,
              (ENNReal.ofReal ‖kappa1D φ m₀ t u‖) ^ p *
                ENNReal.ofReal ((1 + |u|) ^ (((d : ℝ) - 1) - p * ((d : ℝ) - 1) / 2))) ^ (1 / p)
          Q1 ≤ ENNReal.ofReal C * Q2 ∧
          Q2 ≤ ENNReal.ofReal C * Q3 ∧
          Q3 ≤ ENNReal.ofReal C * Q4 ∧
          Q4 ≤ ENNReal.ofReal C * Q1 ∧
          ((∀ x₁ x₂ : Space d, ‖x₁‖ = ‖x₂‖ → g x₁ = g x₂) →
            Q1 ≤ ENNReal.ofReal C * radialMultiplierLpOpNormRadial d m₀ p)) ∧
    (∀ C : ℝ, 0 < C →
      ∃ m₀ : ℝ → ℂ, Measurable m₀ ∧ (∃ M : ℝ, ∀ r : ℝ, ‖m₀ r‖ ≤ M) ∧
        let pc := pCrit d
        let Q1 := radialMultiplierLpOpNorm d m₀ pc
        let Q2 := ⨆ k : ℤ,
          eLpNorm (invFourierTransform (fun ξ => part.η ξ * m₀ ((2 : ℝ) ^ k * ‖ξ‖)))
            (ENNReal.ofReal pc) volume
        let Q3 := ⨆ t ∈ Ioi (0 : ℝ),
          ENNReal.ofReal (t ^ ((d : ℝ) / pc)) *
            eLpNorm (radialMultiplierDilatedOp m₀ t g) (ENNReal.ofReal pc) volume
        let Q4 := ⨆ t ∈ Ioi (0 : ℝ),
          (∫⁻ u : ℝ,
            (ENNReal.ofReal ‖kappa1D φ m₀ t u‖) ^ pc *
              ENNReal.ofReal ((1 + |u|) ^ (((d : ℝ) - 1) - pc * ((d : ℝ) - 1) / 2))) ^ (1 / pc)
        ENNReal.ofReal C * Q2 < Q1 ∧
        ENNReal.ofReal C * Q3 < Q1 ∧
        ENNReal.ofReal C * Q4 < Q1) := by
  have hSig := Proofs.lem_2_1_sigma_expansion d hd
  have hSphCont : Proofs.ContinuousSphProp d := fun p hp1 hpc ψ hψ =>
    thm_1_1_ii_wire d hd hDist p hp1 hpc ψ hψ
  refine ⟨?_, Proofs.thm_1_3_endpoint_failure d hd hSig part g hg_ne φ hφ_smooth hφ_cpt hφ_supp hφ_ne⟩
  intro p hp1 hpc
  have hp0 : 0 < p := by linarith
  have hp_ne : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  obtain ⟨C₀, hC₀_pos, hmain⟩ := Proofs.thm_1_4_i_main_from_sph d hd hSphCont hSig p hp1 hpc part
    g hg_ne φ hφ_smooth hφ_cpt hφ_supp hφ_ne (ENNReal.ofReal p) le_rfl
  have hg_lt : eLpNorm (fun x => g x) (ENNReal.ofReal p) volume < ⊤ :=
    (g.memLp (ENNReal.ofReal p) hp_ne volume).eLpNorm_lt_top
  set Cg : ℝ := (eLpNorm (fun x => g x) (ENNReal.ofReal p) volume).toReal
  have hCg_eq : ENNReal.ofReal Cg = eLpNorm (fun x => g x) (ENNReal.ofReal p) volume :=
    ENNReal.ofReal_toReal hg_lt.ne
  set C : ℝ := max C₀ (C₀ ^ 2 * (Cg + 1))
  have hC_pos : 0 < C := lt_of_lt_of_le hC₀_pos (le_max_left _ _)
  refine ⟨C, hC_pos, ?_⟩
  intro m₀ hm₀ hM
  obtain ⟨h12, h23, h34, h41⟩ := hmain m₀ hm₀ hM
  set α : ℝ≥0∞ := ENNReal.ofReal (p ^ (-(1 / p)))
  have hα_pos : 0 < α := ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hp0 _)
  have hα_ne : α ≠ 0 := hα_pos.ne'
  have hα_top : α ≠ ⊤ := ENNReal.ofReal_ne_top
  -- Show `L_i = α * Q_i` for `i = 1, 2, 3, 4`!
  rcases hM with ⟨M, hM⟩
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hradOp_meas : ∀ f : SchwartzMap (Space d) ℂ, Measurable (radialMultiplierOp m₀ f) := fun f => by
    apply invFT_measurable
    have hft_int : Integrable (fun ξ : Space d => fourierTransform (fun x => f x) ξ) volume := by
      have hsc : ∀ ξ, fourierTransform (fun x => f x) ξ = (FourierTransform.fourier f : SchwartzMap (Space d) ℂ) ξ := fun ξ => by
        rw [congrFun (SchwartzMap.fourier_coe f) ξ, Real.fourier_eq']
        unfold fourierTransform ePhase
        refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        dsimp only; rw [smul_eq_mul, mul_comm]
        congr 2; push_cast; ring
      simp_rw [hsc]
      exact (FourierTransform.fourier f).integrable
    exact (hft_int.norm.const_mul M).mono'
      (((hm₀.comp continuous_norm.measurable).aestronglyMeasurable).mul hft_int.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun ξ => by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hM _) (norm_nonneg _))
  have hL1 : radialMultiplierOpNorm d m₀ p (ENNReal.ofReal p) = α * radialMultiplierLpOpNorm d m₀ p := by
    unfold radialMultiplierOpNorm radialMultiplierLpOpNorm
    rw [ENNReal.mul_iSup]
    refine iSup_congr fun f => ?_
    rw [ENNReal.mul_iSup]
    refine iSup_congr fun _ => ?_
    rw [eLorentzNorm_diag_eq_eLpNorm_wire hp0 (hradOp_meas f), mul_div_assoc]
  have hL2 : (⨆ k : ℤ, eLorentzNorm (invFourierTransform (fun ξ => part.η ξ * m₀ ((2 : ℝ) ^ k * ‖ξ‖)))
        p (ENNReal.ofReal p) volume) =
      α * (⨆ k : ℤ, eLpNorm (invFourierTransform (fun ξ => part.η ξ * m₀ ((2 : ℝ) ^ k * ‖ξ‖)))
        (ENNReal.ofReal p) volume) := by
    rw [ENNReal.mul_iSup]
    refine iSup_congr fun k => ?_
    have hη_int : Integrable (fun ξ : Space d => part.η ξ * m₀ ((2 : ℝ) ^ k * ‖ξ‖)) volume := by
      have hη_cpt : HasCompactSupport part.η :=
        (isCompact_closedBall (0 : Space d) 2).of_isClosed_subset (isClosed_tsupport _)
          fun ξ hξ => Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact (part.supp_annulus hξ).2.le)
      exact ((part.smooth.continuous.norm.integrable_of_hasCompactSupport hη_cpt.norm).mul_const M).mono'
        ((part.smooth.continuous.measurable.mul
          (hm₀.comp (measurable_const.mul continuous_norm.measurable))).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun ξ => by
          rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hM _) (norm_nonneg _))
    exact eLorentzNorm_diag_eq_eLpNorm_wire hp0 (invFT_measurable _ hη_int)
  have hL3 : (⨆ t ∈ Ioi (0 : ℝ), ENNReal.ofReal (t ^ ((d : ℝ) / p)) *
        eLorentzNorm (radialMultiplierDilatedOp m₀ t g) p (ENNReal.ofReal p) volume) =
      α * (⨆ t ∈ Ioi (0 : ℝ), ENNReal.ofReal (t ^ ((d : ℝ) / p)) *
        eLpNorm (radialMultiplierDilatedOp m₀ t g) (ENNReal.ofReal p) volume) := by
    rw [ENNReal.mul_iSup]
    refine iSup_congr fun t => ?_
    rw [ENNReal.mul_iSup]
    refine iSup_congr fun ht => ?_
    have hmeas : Measurable (radialMultiplierDilatedOp m₀ t g) :=
      hradOp_meas (dilateSchwartz t ht g)
    rw [eLorentzNorm_diag_eq_eLpNorm_wire hp0 hmeas, mul_left_comm]
  have hL4 : (⨆ t ∈ Ioi (0 : ℝ), eLorentzNorm
        (fun u : ℝ => (((1 + |u|) ^ (-sDecay d) : ℝ) : ℂ) * kappa1D φ m₀ t u)
        p (ENNReal.ofReal p)
        (volume.withDensity (fun u : ℝ => ENNReal.ofReal ((1 + |u|) ^ ((d : ℝ) - 1))))) =
      α * (⨆ t ∈ Ioi (0 : ℝ),
        (∫⁻ u : ℝ, (ENNReal.ofReal ‖kappa1D φ m₀ t u‖) ^ p *
          ENNReal.ofReal ((1 + |u|) ^ (((d : ℝ) - 1) - p * ((d : ℝ) - 1) / 2))) ^ (1 / p)) := by
    rw [ENNReal.mul_iSup]
    refine iSup_congr fun t => ?_
    rw [ENNReal.mul_iSup]
    refine iSup_congr fun ht => ?_
    have hk_m := kappa1D_measurable φ m₀ hφ_smooth hφ_cpt hm₀ ⟨M, hM⟩ t
    have hF_m : Measurable (fun u : ℝ => (((1 + |u|) ^ (-sDecay d) : ℝ) : ℂ) * kappa1D φ m₀ t u) :=
      (Complex.continuous_ofReal.measurable.comp
        ((continuous_const.add continuous_abs).measurable.pow_const _)).mul hk_m
    rw [eLorentzNorm_diag_eq_eLpNorm_wire hp0 hF_m]
    congr 1
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne ENNReal.ofReal_ne_top hF_m.aestronglyMeasurable,
      ENNReal.toReal_ofReal hp0.le]
    congr 1
    have hdens_m : Measurable (fun u : ℝ => ENNReal.ofReal ((1 + |u|) ^ ((d : ℝ) - 1))) :=
      ENNReal.continuous_ofReal.measurable.comp
        ((continuous_const.add continuous_abs).measurable.pow_const _)
    rw [lintegral_withDensity_eq_lintegral_mul _ hdens_m (hF_m.eNorm.pow_const p)]
    refine lintegral_congr fun u => ?_
    have h1u : 0 < 1 + |u| := by linarith [abs_nonneg u]
    dsimp only [Pi.mul_apply]
    rw [← Real.eNorm_eq_ofReal (norm_nonneg _), eNorm_norm, eNorm_mul,
      ENNReal.mul_rpow_of_nonneg _ _ hp0.le, mul_comm (ENNReal.ofReal ((1 + |u|) ^ ((d : ℝ) - 1))),
      mul_assoc, mul_left_comm]
    congr 1
    rw [← eNorm_norm, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg h1u.le _),
      Real.eNorm_eq_ofReal (Real.rpow_nonneg h1u.le _),
      ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg h1u.le _) hp0.le,
      ← Real.rpow_mul h1u.le,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg h1u.le _),
      ← Real.rpow_add h1u]
    congr 2; unfold sDecay; ring
  have hcancel : ∀ {x y : ℝ≥0∞}, α * x ≤ ENNReal.ofReal C₀ * (α * y) → x ≤ ENNReal.ofReal C₀ * y := by
    intro x y h
    rw [mul_left_comm] at h
    exact (ENNReal.mul_le_mul_iff_right hα_ne hα_top).mp h
  rw [hL1, hL2] at h12
  rw [hL2, hL3] at h23
  rw [hL3, hL4] at h34
  rw [hL4, hL1] at h41
  have hq12 := hcancel h12
  have hq23 := hcancel h23
  have hq34 := hcancel h34
  have hq41 := hcancel h41
  have hC0_le : ENNReal.ofReal C₀ ≤ ENNReal.ofReal C := ENNReal.ofReal_le_ofReal (le_max_left _ _)
  refine ⟨hq12.trans (mul_le_mul' hC0_le le_rfl),
    hq23.trans (mul_le_mul' hC0_le le_rfl),
    hq34.trans (mul_le_mul' hC0_le le_rfl),
    hq41.trans (mul_le_mul' hC0_le le_rfl), ?_⟩
  intro hg_rad
  have hQ3_rad : (⨆ t ∈ Ioi (0 : ℝ), ENNReal.ofReal (t ^ ((d : ℝ) / p)) *
      eLpNorm (radialMultiplierDilatedOp m₀ t g) (ENNReal.ofReal p) volume) ≤
      ENNReal.ofReal (Cg + 1) * radialMultiplierLpOpNormRadial d m₀ p := by
    refine iSup₂_le fun t ht => ?_
    refine (eLpNorm_radialMultiplierDilatedOp_le m₀ hp0 g hg_rad hg_ne ht).trans ?_
    rw [← hCg_eq]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal (by linarith)) le_rfl
  calc radialMultiplierLpOpNorm d m₀ p
      ≤ ENNReal.ofReal C₀ * (⨆ k : ℤ, eLpNorm (invFourierTransform (fun ξ => part.η ξ * m₀ ((2 : ℝ) ^ k * ‖ξ‖))) (ENNReal.ofReal p) volume) := hq12
    _ ≤ ENNReal.ofReal C₀ * (ENNReal.ofReal C₀ * (⨆ t ∈ Ioi (0 : ℝ), ENNReal.ofReal (t ^ ((d : ℝ) / p)) * eLpNorm (radialMultiplierDilatedOp m₀ t g) (ENNReal.ofReal p) volume)) :=
        mul_le_mul' le_rfl hq23
    _ ≤ ENNReal.ofReal C₀ * (ENNReal.ofReal C₀ * (ENNReal.ofReal (Cg + 1) * radialMultiplierLpOpNormRadial d m₀ p)) :=
        mul_le_mul' le_rfl (mul_le_mul' le_rfl hQ3_rad)
    _ = ENNReal.ofReal (C₀ ^ 2 * (Cg + 1)) * radialMultiplierLpOpNormRadial d m₀ p := by
        rw [← mul_assoc, ← mul_assoc, ENNReal.ofReal_mul (sq_nonneg C₀),
          sq, ENNReal.ofReal_mul hC₀_pos.le]
    _ ≤ ENNReal.ofReal C * radialMultiplierLpOpNormRadial d m₀ p :=
        mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_right _ _)) le_rfl

theorem thm_1_4_i_wire
    (d : ℕ) (hd : 3 ≤ d)
    (hDist : Proofs.MasterDistEst d)
    (p : ℝ) (hp1 : 1 < p) (hpc : p < pCrit d)
    (part : RadialDyadicPartition d)
    (g : SchwartzMap (Space d) ℂ) (hg_ne : ∃ x : Space d, g x ≠ 0)
    (φ : ℝ → ℂ) (hφ_smooth : ContDiff ℝ (∞ : WithTop ℕ∞) φ)
    (hφ_cpt : HasCompactSupport φ) (hφ_supp : tsupport φ ⊆ Ioi (0 : ℝ))
    (hφ_ne : ∃ ρ : ℝ, φ ρ ≠ 0) :
    (∀ (q : ℝ≥0∞), ENNReal.ofReal p ≤ q →
      ∃ C : ℝ, 0 < C ∧
        ∀ (m₀ : ℝ → ℂ), Measurable m₀ → (∃ M : ℝ, ∀ r : ℝ, ‖m₀ r‖ ≤ M) →
          let L1 := radialMultiplierOpNorm d m₀ p q
          let L2 := ⨆ k : ℤ,
            eLorentzNorm (invFourierTransform (fun ξ => part.η ξ * m₀ ((2 : ℝ) ^ k * ‖ξ‖)))
              p q volume
          let L3 := ⨆ t ∈ Ioi (0 : ℝ),
            ENNReal.ofReal (t ^ ((d : ℝ) / p)) *
              eLorentzNorm (radialMultiplierDilatedOp m₀ t g) p q volume
          let μ_w : Measure ℝ :=
            volume.withDensity (fun u : ℝ => ENNReal.ofReal ((1 + |u|) ^ ((d : ℝ) - 1)))
          let L4 := ⨆ t ∈ Ioi (0 : ℝ),
            eLorentzNorm
              (fun u : ℝ => (((1 + |u|) ^ (-sDecay d) : ℝ) : ℂ) * kappa1D φ m₀ t u)
              p q μ_w
          L1 ≤ ENNReal.ofReal C * L2 ∧
          L2 ≤ ENNReal.ofReal C * L3 ∧
          L3 ≤ ENNReal.ofReal C * L4 ∧
          L4 ≤ ENNReal.ofReal C * L1) ∧
    (∀ (q : ℝ≥0∞), 0 < q → q < ENNReal.ofReal p →
      ∀ (m₀ : ℝ → ℂ), Measurable m₀ → (∃ M : ℝ, ∀ r : ℝ, ‖m₀ r‖ ≤ M) →
        radialMultiplierOpNorm d m₀ p q < ⊤ →
        (fun ξ : Space d => m₀ ‖ξ‖) =ᵐ[volume] 0) :=
  ⟨Proofs.thm_1_4_i_main_from_sph d hd
      (fun p' hp1' hpc' ψ hψ => thm_1_1_ii_wire d hd hDist p' hp1' hpc' ψ hψ)
      (Proofs.lem_2_1_sigma_expansion d hd) p hp1 hpc part g hg_ne φ hφ_smooth hφ_cpt hφ_supp hφ_ne,
    fun q hq0 hqp m₀ hm₀ hM hfin =>
      Proofs.thm_1_4_i_trivial_part d hd p hp1 hpc q hq0 hqp m₀ hm₀ hM hfin⟩

theorem thm_1_4_ii_wire
    (d : ℕ) (hd : 3 ≤ d)
    (hDist : Proofs.MasterDistEst d)
    (p : ℝ) (hp1 : 1 < p) (hpc : p < pCrit d)
    (b : ℝ) (q : ℝ≥0∞) (hpq : ENNReal.ofReal p ≤ q) :
    (q < ⊤ → (radialMultiplierOpNorm d (dampedBochnerRiesz d p b) p q < ⊤ ↔ 1 / q.toReal < b)) ∧
    (q = ⊤ → (radialMultiplierOpNorm d (dampedBochnerRiesz d p b) p ⊤ < ⊤ ↔ 0 ≤ b)) := by
  refine Proofs.thm_1_4_ii_from_1d_criterion d hd p hp1 hpc b q hpq ?_
  intro φ hφ_smooth hφ_cpt hφ_supp hφ_ne
  obtain ⟨g, hg_ne⟩ := exists_nonzero_schwartz d
  obtain ⟨part⟩ := exists_radialDyadicPartition d
  obtain ⟨C, hC_pos, hmain⟩ := Proofs.thm_1_4_i_main_from_sph d hd
    (fun p' hp1' hpc' ψ hψ => thm_1_1_ii_wire d hd hDist p' hp1' hpc' ψ hψ)
    (Proofs.lem_2_1_sigma_expansion d hd) p hp1 hpc part g hg_ne φ hφ_smooth hφ_cpt hφ_supp hφ_ne q hpq
  refine ⟨max C (C ^ 3), lt_of_lt_of_le hC_pos (le_max_left _ _), fun m₀ hm₀ hM => ?_⟩
  obtain ⟨h12, h23, h34, h41⟩ := hmain m₀ hm₀ hM
  refine ⟨?_, h41.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_left _ _)) le_rfl)⟩
  calc radialMultiplierOpNorm d m₀ p q
      ≤ ENNReal.ofReal C * _ := h12
    _ ≤ ENNReal.ofReal C * (ENNReal.ofReal C * _) := mul_le_mul' le_rfl h23
    _ ≤ ENNReal.ofReal C * (ENNReal.ofReal C * (ENNReal.ofReal C * _)) :=
        mul_le_mul' le_rfl (mul_le_mul' le_rfl h34)
    _ = ENNReal.ofReal (C ^ 3) * _ := by
        rw [← mul_assoc, ← mul_assoc, pow_succ, pow_two,
          ENNReal.ofReal_mul (mul_nonneg hC_pos.le hC_pos.le),
          ENNReal.ofReal_mul hC_pos.le]
    _ ≤ ENNReal.ofReal (max C (C ^ 3)) * _ :=
        mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_right _ _)) le_rfl

end

end ZeroLossLocalSmoothing.PaperWire
