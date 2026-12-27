-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ZeroLossLocalSmoothing.Proofs.Wave2Interfaces
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

/-!
# Section 9.5 (Part 1): Endpoint Failure of Uniform Equivalence at `p = p_c`

Proves the endpoint-failure branch of Theorem 1.3 (`thm:seeger`) directly from
`SigmaExpansionProp d`.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal ContDiff RealInnerProductSpace Pointwise FourierTransform

namespace ZeroLossLocalSmoothing.Proofs

noncomputable section

/-! ### Auxiliary Definitions -/

/-- First standard basis vector `e₁ ∈ ℝ^d` for `d ≥ 3`. -/
private def e1 (d : ℕ) (hd : 3 ≤ d) : Space d :=
  EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)

/-- Annular radial kernel `H_R(x) = 1_{1 ≤ ‖x‖ ≤ R} ‖x‖^{-(d+1)/2} e(-‖x‖)`. -/
private def radialKernelH (d : ℕ) (R : ℝ) (x : Space d) : ℂ :=
  if 1 ≤ ‖x‖ ∧ ‖x‖ ≤ R then
    (((‖x‖ ^ (-(((d : ℝ) + 1) / 2)) : ℝ) : ℂ) * ePhase (-‖x‖))
  else 0

/-- Radial multiplier symbol `m_R(ρ) = χ(ρ) * Ĥ_R(ρ e₁)`. -/
private def testMult (d : ℕ) (hd : 3 ≤ d) (χ : ℝ → ℂ) (R : ℝ) (ρ : ℝ) : ℂ :=
  χ ρ * fourierTransform (radialKernelH d R) (ρ • e1 d hd)

/-! ### Elementary Exponent, Phase, and Support Lemmas -/

private lemma norm_e1 (d : ℕ) (hd : 3 ≤ d) : ‖e1 d hd‖ = 1 := by
  simp [e1]

private lemma pCrit_gt_one (d : ℕ) (hd : 3 ≤ d) : 1 < pCrit d := by
  have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  unfold pCrit
  rw [one_lt_div (by linarith)]
  linarith

private lemma pCrit_lt_two (d : ℕ) (hd : 3 ≤ d) : pCrit d < 2 := by
  have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  unfold pCrit
  rw [div_lt_iff₀ (by linarith)]
  linarith

private lemma pCrit_pos (d : ℕ) (hd : 3 ≤ d) : 0 < pCrit d :=
  lt_trans zero_lt_one (pCrit_gt_one d hd)

private lemma div_pCrit (d : ℕ) (hd : 3 ≤ d) : (d : ℝ) / pCrit d = ((d : ℝ) + 1) / 2 := by
  have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  unfold pCrit
  field_simp

private lemma q4_exp_sub_pCrit (d : ℕ) (hd : 3 ≤ d) :
    (((d : ℝ) - 1) - pCrit d * ((d : ℝ) - 1) / 2) - pCrit d = -1 := by
  have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  unfold pCrit
  field_simp
  ring

private lemma ePhase_norm (t : ℝ) : ‖ePhase t‖ = 1 := by
  unfold ePhase
  rw [Complex.norm_exp]
  have hre : ((2 : ℂ) * ↑Real.pi * Complex.I * ↑t).re = 0 := by
    simp [Complex.mul_re]
  rw [hre, Real.exp_zero]

private lemma ePhase_add (s t : ℝ) : ePhase (s + t) = ePhase s * ePhase t := by
  unfold ePhase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma ePhase_zero : ePhase 0 = 1 := by
  simp [ePhase]

private lemma ennreal_le_of_mul_le_mul_right {a b c : ℝ≥0∞}
    (hc0 : c ≠ 0) (hctop : c ≠ ⊤) (h : a * c ≤ b * c) : a ≤ b := by
  calc
    a = a * (c * c⁻¹) := by rw [ENNReal.mul_inv_cancel hc0 hctop, mul_one]
    _ = a * c * c⁻¹ := (mul_assoc a c c⁻¹).symm
    _ ≤ b * c * c⁻¹ := by gcongr
    _ = b * (c * c⁻¹) := mul_assoc b c c⁻¹
    _ = b := by rw [ENNReal.mul_inv_cancel hc0 hctop, mul_one]

private lemma ennreal_le_of_mul_le_mul_left {a b c : ℝ≥0∞}
    (hc0 : c ≠ 0) (hctop : c ≠ ⊤) (h : c * a ≤ c * b) : a ≤ b :=
  ennreal_le_of_mul_le_mul_right hc0 hctop (by simpa [mul_comm] using h)

private lemma fourierChar_coe_eq_ePhase (t : ℝ) :
    ((Real.fourierChar t : Circle) : ℂ) = ePhase t := by
  unfold ePhase
  rw [Real.fourierChar_apply] <;> simp <;> (congr 1; ring)

private lemma schwartz_fourier_eq (d : ℕ) (f : SchwartzMap (Space d) ℂ) (ξ : Space d) :
    (𝓕 f : SchwartzMap (Space d) ℂ) ξ = fourierTransform (fun x => f x) ξ := by
  rw [SchwartzMap.fourier_coe, Real.fourier_eq]
  unfold fourierTransform
  congr 1
  ext x
  simp only [Circle.smul_def, smul_eq_mul]
  rw [fourierChar_coe_eq_ePhase, mul_comm]

private lemma schwartz_fourierInv_eq (d : ℕ) (f : SchwartzMap (Space d) ℂ) (x : Space d) :
    (𝓕⁻ f : SchwartzMap (Space d) ℂ) x = invFourierTransform (fun ξ => f ξ) x := by
  rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq]
  unfold invFourierTransform
  congr 1
  ext ξ
  simp only [Circle.smul_def, smul_eq_mul]
  rw [fourierChar_coe_eq_ePhase, mul_comm, real_inner_comm]

private lemma rpow_add_le_two_rpow_mul (p x y : ℝ) (hp : 0 < p) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (x + y) ^ p ≤ 2 ^ p * (x ^ p + y ^ p) := by
  have hmax : 0 ≤ max x y := le_trans hx (le_max_left x y)
  have hxy : x + y ≤ 2 * max x y := by
    have h1 : x ≤ max x y := le_max_left x y
    have h2 : y ≤ max x y := le_max_right x y
    linarith
  calc
    (x + y) ^ p ≤ (2 * max x y) ^ p :=
      Real.rpow_le_rpow (add_nonneg hx hy) hxy (le_of_lt hp)
    _ = 2 ^ p * (max x y) ^ p :=
      Real.mul_rpow (by norm_num) hmax
    _ ≤ 2 ^ p * (x ^ p + y ^ p) := by
      apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (by norm_num) p)
      rcases le_total x y with hle | hle
      · rw [max_eq_right hle]
        linarith [Real.rpow_nonneg hx p]
      · rw [max_eq_left hle]
        linarith [Real.rpow_nonneg hy p]

private lemma exists_large_R_beat (p : ℝ) (hp : 1 < p) (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    ∃ R : ℝ, 2 ≤ R ∧ A * (Real.log R) ^ (1 / p) < Real.log R - B := by
  have hp0 : 0 < p := lt_trans zero_lt_one hp
  set α : ℝ := 1 - 1 / p
  have hα : 0 < α := by
    dsimp [α]
    rw [sub_pos, div_lt_one hp0]
    exact hp
  set x : ℝ := max (Real.log 2 + 1) (max (2 * B + 1) ((2 * A + 1) ^ (1 / α)))
  have hx_log2 : Real.log 2 ≤ x := by
    have : Real.log 2 + 1 ≤ x := le_max_left _ _
    linarith
  have hx_pos : 0 < x := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    linarith
  have hx_B : 2 * B + 1 ≤ x := le_trans (le_max_left _ _) (le_max_right _ _)
  have hx_A : (2 * A + 1) ^ (1 / α) ≤ x := le_trans (le_max_right _ _) (le_max_right _ _)
  refine ⟨Real.exp x, ?_, ?_⟩
  · calc
      (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
      _ ≤ Real.exp x := Real.exp_le_exp.mpr hx_log2
  · rw [Real.log_exp]
    have h2A1_pos : 0 < 2 * A + 1 := by linarith
    have hpow_le : 2 * A + 1 ≤ x ^ α := by
      calc
        2 * A + 1 = (2 * A + 1) ^ ((1 / α) * α) := by
          rw [one_div_mul_cancel (ne_of_gt hα), Real.rpow_one]
        _ = ((2 * A + 1) ^ (1 / α)) ^ α := by
          rw [Real.rpow_mul (le_of_lt h2A1_pos)]
        _ ≤ x ^ α :=
          Real.rpow_le_rpow (Real.rpow_nonneg (le_of_lt h2A1_pos) _) hx_A (le_of_lt hα)
    have hmul : (2 * A + 1) * x ^ (1 / p) ≤ x := by
      calc
        (2 * A + 1) * x ^ (1 / p) ≤ x ^ α * x ^ (1 / p) :=
          mul_le_mul_of_nonneg_right hpow_le (Real.rpow_nonneg (le_of_lt hx_pos) _)
        _ = x ^ (α + 1 / p) := (Real.rpow_add hx_pos α (1 / p)).symm
        _ = x := by
          have hsum : α + 1 / p = 1 := by dsimp [α]; ring
          rw [hsum, Real.rpow_one]
    have hmul' : 2 * A * x ^ (1 / p) + x ^ (1 / p) ≤ x := by
      linarith [show (2 * A + 1) * x ^ (1 / p) = 2 * A * x ^ (1 / p) + x ^ (1 / p) by ring, hmul]
    have hxp_pos : 0 < x ^ (1 / p) := Real.rpow_pos_of_pos hx_pos _
    linarith

private lemma testMult_eq_zero_of_not_mem (d : ℕ) (hd : 3 ≤ d)
    (χ : ℝ → ℂ) (hχ_supp : tsupport χ ⊆ Ioo (1 / 2 : ℝ) 2) (R ρ : ℝ)
    (hρ : ¬ ((1 / 2 : ℝ) < ρ ∧ ρ < 2)) :
    testMult d hd χ R ρ = 0 := by
  unfold testMult
  have hχ0 : χ ρ = 0 := by
    by_contra hne
    exact hρ (hχ_supp (subset_tsupport χ hne))
  rw [hχ0, zero_mul]

private lemma q2_term_eq_zero_of_abs_gt_one (d : ℕ) (hd : 3 ≤ d)
    (part : RadialDyadicPartition d)
    (χ : ℝ → ℂ) (hχ_supp : tsupport χ ⊆ Ioo (1 / 2 : ℝ) 2)
    (R : ℝ) (k : ℤ) (hk : k < -1 ∨ 1 < k) (ξ : Space d) :
    part.η ξ * testMult d hd χ R ((2 : ℝ) ^ k * ‖ξ‖) = 0 := by
  by_cases hη : part.η ξ = 0
  · simp [hη]
  · have hξ : (1 / 2 : ℝ) < ‖ξ‖ ∧ ‖ξ‖ < 2 := part.supp_annulus (subset_tsupport part.η hη)
    have hnot : ¬ ((1 / 2 : ℝ) < (2 : ℝ) ^ k * ‖ξ‖ ∧ (2 : ℝ) ^ k * ‖ξ‖ < 2) := by
      rcases hk with hk_lo | hk_hi
      · intro ⟨h1, _⟩
        have hk2 : k ≤ -2 := by omega
        have hpow : (2 : ℝ) ^ k ≤ 1 / 4 := by
          calc
            (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (-2 : ℤ) :=
              zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hk2
            _ = 1 / 4 := by norm_num
        have hmul : (2 : ℝ) ^ k * ‖ξ‖ ≤ (1 / 4) * 2 :=
          mul_le_mul hpow (le_of_lt hξ.2) (norm_nonneg ξ) (by norm_num)
        linarith
      · intro ⟨_, h2⟩
        have hk2 : (2 : ℤ) ≤ k := by omega
        have hpow : (4 : ℝ) ≤ (2 : ℝ) ^ k := by
          calc
            (4 : ℝ) = (2 : ℝ) ^ (2 : ℤ) := by norm_num
            _ ≤ (2 : ℝ) ^ k := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hk2
        have hmul : (4 : ℝ) * (1 / 2) ≤ (2 : ℝ) ^ k * ‖ξ‖ :=
          mul_le_mul hpow (le_of_lt hξ.1) (by norm_num) (by linarith)
        linarith
    rw [testMult_eq_zero_of_not_mem d hd χ hχ_supp R ((2 : ℝ) ^ k * ‖ξ‖) hnot, mul_zero]

private lemma exists_supp_bounds_of_phi
    (φ : ℝ → ℂ) (hφ_cpt : HasCompactSupport φ) (hφ_supp : tsupport φ ⊆ Ioi (0 : ℝ))
    (hφ_ne : ∃ ρ : ℝ, φ ρ ≠ 0) :
    ∃ a b : ℝ, 0 < a ∧ a < b ∧ tsupport φ ⊆ Ioo a b := by
  have hne : (tsupport φ).Nonempty := by
    rcases hφ_ne with ⟨ρ₀, hρ₀⟩
    exact ⟨ρ₀, subset_tsupport φ hρ₀⟩
  obtain ⟨a₀, ha₀_mem, ha₀_min⟩ := hφ_cpt.exists_isMinOn hne continuousOn_id
  obtain ⟨b₀, hb₀_mem, hb₀_max⟩ := hφ_cpt.exists_isMaxOn hne continuousOn_id
  have ha₀_pos : 0 < a₀ := hφ_supp ha₀_mem
  have hab₀ : a₀ ≤ b₀ := ha₀_min hb₀_mem
  refine ⟨a₀ / 2, b₀ + 1, by linarith, by linarith, ?_⟩
  intro x hx
  have h1 : a₀ ≤ x := ha₀_min hx
  have h2 : x ≤ b₀ := hb₀_max hx
  exact ⟨by linarith, by linarith⟩

private lemma kappa1D_eq_zero_of_t_outside (d : ℕ) (hd : 3 ≤ d)
    (φ χ : ℝ → ℂ) (hχ_supp : tsupport χ ⊆ Ioo (1 / 2 : ℝ) 2)
    (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (hφ_ab : tsupport φ ⊆ Ioo a b)
    (R t u : ℝ) (ht0 : 0 < t) (ht : t ≤ 1 / (2 * b) ∨ 2 / a ≤ t) :
    kappa1D φ (testMult d hd χ R) t u = 0 := by
  unfold kappa1D
  have hzero : ∀ ρ : ℝ, φ ρ * testMult d hd χ R (t * ρ) * ePhase (u * ρ) = 0 := by
    intro ρ
    by_cases hφ : φ ρ = 0
    · simp [hφ]
    · have hρ_mem : a < ρ ∧ ρ < b := hφ_ab (subset_tsupport φ hφ)
      have hnot : ¬ ((1 / 2 : ℝ) < t * ρ ∧ t * ρ < 2) := by
        rcases ht with ht_lo | ht_hi
        · intro ⟨h1, _⟩
          have h2 : t * ρ < t * b := mul_lt_mul_of_pos_left hρ_mem.2 ht0
          have h3 : t * b ≤ (1 / (2 * b)) * b := mul_le_mul_of_nonneg_right ht_lo (le_of_lt hb)
          have h4 : (1 / (2 * b)) * b = 1 / 2 := by field_simp
          linarith
        · intro ⟨_, h2⟩
          have h1 : (2 / a) * a ≤ t * a := mul_le_mul_of_nonneg_right ht_hi (le_of_lt ha)
          have h3 : t * a < t * ρ := mul_lt_mul_of_pos_left hρ_mem.1 ht0
          have h4 : (2 / a) * a = 2 := by field_simp
          linarith
      rw [testMult_eq_zero_of_not_mem d hd χ hχ_supp R (t * ρ) hnot]
      simp
  simp [hzero]

/-! ### Analytic Core Lemmas -/

/-- Existence of a smooth compactly supported radial cutoff `χ ∈ C_c^∞((1/2, 2))` with `χ(1) = 1`. -/
private lemma exists_smooth_cutoff :
    ∃ χ : ℝ → ℂ,
      ContDiff ℝ (∞ : WithTop ℕ∞) χ ∧
      HasCompactSupport χ ∧
      tsupport χ ⊆ Ioo (1 / 2 : ℝ) 2 ∧
      χ 1 = 1 := by
  let b : ContDiffBump (1 : ℝ) :=
    { rIn := 1 / 8
      rOut := 1 / 4
      rIn_pos := by norm_num
      rIn_lt_rOut := by norm_num }
  have htsupp : tsupport (fun x : ℝ => ((b x : ℝ) : ℂ)) = Metric.closedBall (1 : ℝ) (1 / 4) := by
    have hsupp : Function.support (fun x : ℝ => ((b x : ℝ) : ℂ)) = Function.support b := by
      ext x
      simp [Function.mem_support]
    change closure (Function.support (fun x : ℝ => ((b x : ℝ) : ℂ))) = Metric.closedBall (1 : ℝ) (1 / 4)
    rw [hsupp]
    exact b.tsupport_eq
  refine ⟨fun x => ((b x : ℝ) : ℂ), ?_, ?_, ?_, ?_⟩
  · exact Complex.ofRealCLM.contDiff.comp b.contDiff
  · rw [HasCompactSupport, htsupp]
    exact isCompact_closedBall 1 (1 / 4)
  · rw [htsupp]
    intro x hx
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at hx
    exact ⟨by linarith, by linarith⟩
  · have hb1 : b 1 = 1 := b.one_of_mem_closedBall (Metric.mem_closedBall_self (le_of_lt b.rIn_pos))
    simp [hb1]

private lemma ePhase_continuous : Continuous ePhase := by
  unfold ePhase
  exact Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)

private lemma radialKernelH_measurable (d : ℕ) (R : ℝ) : Measurable (radialKernelH d R) := by
  unfold radialKernelH
  apply Measurable.ite
  · exact (measurableSet_le measurable_const continuous_norm.measurable).inter
      (measurableSet_le continuous_norm.measurable measurable_const)
  · exact (Complex.continuous_ofReal.measurable.comp
      (continuous_norm.measurable.pow_const _)).mul
      (ePhase_continuous.measurable.comp continuous_norm.measurable.neg)
  · exact measurable_const

private lemma radialKernelH_norm_le_indicator (d : ℕ) (R : ℝ) (x : Space d) :
    ‖radialKernelH d R x‖ ≤ (Metric.closedBall (0 : Space d) R).indicator (fun _ => (1 : ℝ)) x := by
  unfold radialKernelH
  split_ifs with h
  · have hmem : x ∈ Metric.closedBall (0 : Space d) R := by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact h.2
    rw [Set.indicator_of_mem hmem, norm_mul, ePhase_norm, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg x) _)]
    have hd0 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
    calc
      ‖x‖ ^ (-(((d : ℝ) + 1) / 2))
          ≤ ‖x‖ ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le h.1 (by linarith)
      _ = 1 := Real.rpow_zero ‖x‖
  · rw [norm_zero]
    exact Set.indicator_nonneg (fun _ _ => zero_le_one) x

private lemma radialKernelH_integrable (d : ℕ) (R : ℝ) : Integrable (radialKernelH d R) volume := by
  have hdom : Integrable ((Metric.closedBall (0 : Space d) R).indicator (fun _ => (1 : ℝ))) volume := by
    rw [integrable_indicator_iff Metric.isClosed_closedBall.measurableSet]
    haveI : IsFiniteMeasure (volume.restrict (Metric.closedBall (0 : Space d) R)) :=
      ⟨by
        rw [Measure.restrict_apply_univ]
        exact (isCompact_closedBall (0 : Space d) R).measure_lt_top⟩
    exact integrable_const (1 : ℝ)
  exact hdom.mono' (radialKernelH_measurable d R).aestronglyMeasurable
    (Filter.Eventually.of_forall (radialKernelH_norm_le_indicator d R))

private lemma fourierTransform_radialKernelH_continuous (d : ℕ) (hd : 3 ≤ d) (R : ℝ) (hR : 0 ≤ R) :
    Continuous (fun r : ℝ => fourierTransform (radialKernelH d R) (r • e1 d hd)) := by
  rw [Metric.continuous_iff]
  intro r₀ ε hε
  have hHint : Integrable (radialKernelH d R) volume := radialKernelH_integrable d R
  set M_int : ℝ := ∫ x : Space d, ‖radialKernelH d R x‖
  have hMint_nn : 0 ≤ M_int := integral_nonneg fun x => norm_nonneg _
  set η : ℝ := ε / (M_int + 1)
  have hη : 0 < η := div_pos hε (by linarith)
  have hcont0 : ContinuousAt ePhase 0 := ePhase_continuous.continuousAt
  rw [Metric.continuousAt_iff] at hcont0
  obtain ⟨δ₀, hδ₀, hphase⟩ := hcont0 η hη
  refine ⟨δ₀ / (R + 1), div_pos hδ₀ (by linarith), fun r hr => ?_⟩
  have hint_r :
      Integrable (fun x : Space d => radialKernelH d R x * ePhase (-inner ℝ x (r • e1 d hd))) volume := by
    refine hHint.norm.mono' ?_ (Filter.Eventually.of_forall fun x => ?_)
    · exact (radialKernelH_measurable d R).aestronglyMeasurable.mul
        (ePhase_continuous.comp (continuous_id.inner continuous_const).neg).aestronglyMeasurable
    · rw [norm_mul, ePhase_norm, mul_one]
  have hint_r0 :
      Integrable (fun x : Space d => radialKernelH d R x * ePhase (-inner ℝ x (r₀ • e1 d hd))) volume := by
    refine hHint.norm.mono' ?_ (Filter.Eventually.of_forall fun x => ?_)
    · exact (radialKernelH_measurable d R).aestronglyMeasurable.mul
        (ePhase_continuous.comp (continuous_id.inner continuous_const).neg).aestronglyMeasurable
    · rw [norm_mul, ePhase_norm, mul_one]
  rw [dist_eq_norm]
  unfold fourierTransform
  rw [← integral_sub hint_r hint_r0]
  have hpt : ∀ x : Space d,
      ‖radialKernelH d R x * ePhase (-inner ℝ x (r • e1 d hd)) -
        radialKernelH d R x * ePhase (-inner ℝ x (r₀ • e1 d hd))‖ ≤
        η * ‖radialKernelH d R x‖ := by
    intro x
    by_cases hx : 1 ≤ ‖x‖ ∧ ‖x‖ ≤ R
    · rw [← mul_sub, norm_mul]
      have hdiff_phase :
          ePhase (-inner ℝ x (r • e1 d hd)) - ePhase (-inner ℝ x (r₀ • e1 d hd)) =
            ePhase (-inner ℝ x (r₀ • e1 d hd)) *
              (ePhase (-inner ℝ x ((r - r₀) • e1 d hd)) - 1) := by
        have hlin : -inner ℝ x (r • e1 d hd) =
            -inner ℝ x (r₀ • e1 d hd) + -inner ℝ x ((r - r₀) • e1 d hd) := by
          rw [inner_smul_right, inner_smul_right, inner_smul_right]
          ring
        rw [hlin, ePhase_add]
        ring
      rw [hdiff_phase, norm_mul, ePhase_norm, one_mul]
      have harg : dist (-inner ℝ x ((r - r₀) • e1 d hd)) 0 < δ₀ := by
        rw [Real.dist_eq, sub_zero, abs_neg, inner_smul_right, abs_mul]
        have hrr : |r - r₀| < δ₀ / (R + 1) := by
          rwa [Real.dist_eq] at hr
        have hcs : |inner ℝ x (e1 d hd)| ≤ R := by
          calc
            |inner ℝ x (e1 d hd)| ≤ ‖x‖ * ‖e1 d hd‖ := abs_real_inner_le_norm x (e1 d hd)
            _ = ‖x‖ := by rw [norm_e1, mul_one]
            _ ≤ R := hx.2
        calc
          |r - r₀| * |inner ℝ x (e1 d hd)|
              ≤ |r - r₀| * R := mul_le_mul_of_nonneg_left hcs (abs_nonneg _)
          _ ≤ |r - r₀| * (R + 1) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
          _ < (δ₀ / (R + 1)) * (R + 1) := mul_lt_mul_of_pos_right hrr (by linarith)
          _ = δ₀ := div_mul_cancel₀ δ₀ (by linarith)
      have hlt : ‖ePhase (-inner ℝ x ((r - r₀) • e1 d hd)) - 1‖ < η := by
        have := hphase harg
        rwa [ePhase_zero, dist_eq_norm] at this
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (le_of_lt hlt) (norm_nonneg _)
    · have h0 : radialKernelH d R x = 0 := by simp [radialKernelH, hx]
      simp [h0]
  calc
    ‖∫ x : Space d, (radialKernelH d R x * ePhase (-inner ℝ x (r • e1 d hd)) -
        radialKernelH d R x * ePhase (-inner ℝ x (r₀ • e1 d hd)))‖
        ≤ ∫ x : Space d, ‖radialKernelH d R x * ePhase (-inner ℝ x (r • e1 d hd)) -
            radialKernelH d R x * ePhase (-inner ℝ x (r₀ • e1 d hd))‖ :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ x : Space d, η * ‖radialKernelH d R x‖ :=
      integral_mono (hint_r.sub hint_r0).norm (hHint.norm.const_mul η) hpt
    _ = η * M_int := integral_const_mul η _
    _ < ε := by
      dsimp [η]
      have h1 : ε / (M_int + 1) * M_int < ε / (M_int + 1) * (M_int + 1) :=
        mul_lt_mul_of_pos_left (by linarith) (div_pos hε (by linarith))
      rwa [div_mul_cancel₀ ε (by linarith)] at h1

/-- For each fixed `R ≥ 2`, `testMult d hd χ R` is continuous and bounded in `r`.
The bound may depend on `R`. -/
private lemma testMult_continuous_and_bounded (d : ℕ) (hd : 3 ≤ d)
    (χ : ℝ → ℂ) (hχ_cont : Continuous χ) (hχ_cpt : HasCompactSupport χ)
    (R : ℝ) (hR : 2 ≤ R) :
    Continuous (testMult d hd χ R) ∧
    ∃ M : ℝ, ∀ r : ℝ, ‖testMult d hd χ R r‖ ≤ M := by
  have hcont : Continuous (testMult d hd χ R) :=
    hχ_cont.mul (fourierTransform_radialKernelH_continuous d hd R (by linarith))
  refine ⟨hcont, ?_⟩
  by_cases hne : (tsupport χ).Nonempty
  · obtain ⟨r₀, _, hr₀_max⟩ := hχ_cpt.exists_isMaxOn hne hcont.norm.continuousOn
    refine ⟨max ‖testMult d hd χ R r₀‖ 0, fun r => ?_⟩
    by_cases hr : r ∈ tsupport χ
    · exact le_trans (hr₀_max hr) (le_max_left _ _)
    · have hχ0 : χ r = 0 := by
        by_contra h
        exact hr (subset_tsupport χ h)
      simp [testMult, hχ0]
  · refine ⟨0, fun r => ?_⟩
    have hχ0 : χ r = 0 := by
      by_contra h
      exact hne ⟨r, subset_tsupport χ h⟩
    simp [testMult, hχ0]

private lemma map_smul_volume_space (d : ℕ) {c : ℝ} (hc : 0 < c) :
    Measure.map (fun x : Space d => c • x) (volume : Measure (Space d)) =
      ENNReal.ofReal ((c⁻¹) ^ d) • (volume : Measure (Space d)) := by
  ext s hs
  rw [Measure.map_apply (continuous_const_smul c).measurable hs, Measure.smul_apply, smul_eq_mul]
  have hpre : (fun x : Space d => c • x) ⁻¹' s = c⁻¹ • s := by
    ext x
    constructor
    · intro hx
      refine ⟨c • x, hx, ?_⟩
      exact inv_smul_smul₀ (ne_of_gt hc) x
    · rintro ⟨y, hy, rfl⟩
      simpa [smul_inv_smul₀ (ne_of_gt hc)] using hy
  rw [hpre, (volume : Measure (Space d)).addHaar_smul_of_nonneg (inv_nonneg.mpr (le_of_lt hc)) s]
  have hdim : Module.finrank ℝ (Space d) = d := by simp
  rw [hdim]

private lemma lintegral_comp_smul_space (d : ℕ) {c : ℝ} (hc : 0 < c)
    (f : Space d → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x : Space d, f (c • x)) = ENNReal.ofReal ((c⁻¹) ^ d) * ∫⁻ y : Space d, f y := by
  rw [← lintegral_map hf (continuous_const_smul c).measurable, map_smul_volume_space d hc,
    lintegral_smul_measure, smul_eq_mul]

private lemma integral_comp_smul_space (d : ℕ) {c : ℝ} (hc : 0 < c)
    (f : Space d → ℂ) (hf : Measurable f) :
    (∫ x : Space d, f (c • x)) = (((c⁻¹) ^ d : ℝ) : ℂ) * ∫ y : Space d, f y := by
  rw [← integral_map (continuous_const_smul c).measurable.aemeasurable
      hf.stronglyMeasurable.aestronglyMeasurable,
    map_smul_volume_space d hc, integral_smul_measure,
    ENNReal.toReal_ofReal (pow_nonneg (inv_nonneg.mpr (le_of_lt hc)) d), Complex.real_smul]

private lemma integral_comp_smul_space_real (d : ℕ) {c : ℝ} (hc : 0 < c)
    (f : Space d → ℝ) (hf : Measurable f) :
    (∫ x : Space d, f (c • x)) = (c⁻¹) ^ d * ∫ y : Space d, f y := by
  rw [← integral_map (continuous_const_smul c).measurable.aemeasurable
      hf.stronglyMeasurable.aestronglyMeasurable,
    map_smul_volume_space d hc, integral_smul_measure,
    ENNReal.toReal_ofReal (pow_nonneg (inv_nonneg.mpr (le_of_lt hc)) d), smul_eq_mul]

private lemma integrable_comp_smul_space (d : ℕ) {c : ℝ} (hc : 0 < c)
    (f : Space d → ℂ) (hf_int : Integrable f volume) (hf_meas : Measurable f) :
    Integrable (fun x : Space d => f (c • x)) volume := by
  have h1 : Integrable f (Measure.map (fun x : Space d => c • x) volume) := by
    rw [map_smul_volume_space d hc]
    exact hf_int.smul_measure ENNReal.ofReal_ne_top
  exact (integrable_map_measure hf_meas.stronglyMeasurable.aestronglyMeasurable
    (continuous_const_smul c).measurable.aemeasurable).mp h1

private lemma fourierTransform_continuous_of_integrable (d : ℕ) (h : Space d → ℂ)
    (hh : Integrable h volume) :
    Continuous (fourierTransform h) := by
  unfold fourierTransform
  refine continuous_of_dominated (bound := fun x => ‖h x‖) ?_ ?_ hh.norm ?_
  · intro ξ
    exact hh.aestronglyMeasurable.mul
      (ePhase_continuous.comp (continuous_id.inner continuous_const).neg).aestronglyMeasurable
  · intro ξ
    filter_upwards with x
    rw [norm_mul, ePhase_norm, mul_one]
  · filter_upwards with x
    exact continuous_const.mul (ePhase_continuous.comp (continuous_const.inner continuous_id).neg)

private lemma invFourierTransform_continuous_of_integrable (d : ℕ) (h : Space d → ℂ)
    (hh : Integrable h volume) :
    Continuous (invFourierTransform h) := by
  unfold invFourierTransform
  refine continuous_of_dominated (bound := fun ξ => ‖h ξ‖) ?_ ?_ hh.norm ?_
  · intro x
    exact hh.aestronglyMeasurable.mul
      (ePhase_continuous.comp (continuous_const.inner continuous_id)).aestronglyMeasurable
  · intro x
    filter_upwards with ξ
    rw [norm_mul, ePhase_norm, mul_one]
  · filter_upwards with ξ
    exact continuous_const.mul (ePhase_continuous.comp (continuous_id.inner continuous_const))

private lemma eLpNorm_eq_lintegral_ofReal (d : ℕ) {p : ℝ} (hp : 0 < p)
    (μ : Measure (Space d)) (f : Space d → ℂ) (hf : AEStronglyMeasurable f μ) :
    eLpNorm f (ENNReal.ofReal p) μ =
      (∫⁻ x : Space d, (ENNReal.ofReal ‖f x‖) ^ p ∂μ) ^ (1 / p) := by
  have hp_ne0 : ENNReal.ofReal p ≠ 0 := by
    intro h
    have := ENNReal.ofReal_eq_zero.mp h
    linarith
  have hp_netop : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  simp only [eLpNorm, hp_ne0, hp_netop, ↓reduceIte, eLpNorm'_eq_lintegral_enorm,
    ENNReal.toReal_ofReal (le_of_lt hp), one_div, hf]
  congr 1
  refine lintegral_congr fun x => ?_
  congr 1
  rw [← coe_nnnorm (f x), ENNReal.ofReal_coe_nnreal]
  rfl

private lemma lintegral_rpow_add_le_minkowski {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {p : ℝ} (hp : 1 < p) {f g : α → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) :
    (∫⁻ x, (f x + g x) ^ p ∂μ) ^ (1 / p) ≤
      (∫⁻ x, f x ^ p ∂μ) ^ (1 / p) + (∫⁻ x, g x ^ p ∂μ) ^ (1 / p) := by
  have hp0 : 0 < p := lt_trans zero_lt_one hp
  set q : ℝ := p / (p - 1)
  have hq0 : 0 < q := div_pos hp0 (by linarith)
  have hpq : p.HolderConjugate q := by
    rw [Real.holderConjugate_iff]
    refine ⟨hp, ?_⟩
    dsimp [q]
    have hp1 : p - 1 ≠ 0 := by linarith
    have hp_ne : p ≠ 0 := ne_of_gt hp0
    field_simp
    ring
  set S : ℝ≥0∞ := ∫⁻ x, (f x + g x) ^ p ∂μ
  by_cases hS0 : S = 0
  · rw [hS0, ENNReal.zero_rpow_of_pos (one_div_pos.mpr hp0)]
    exact zero_le
  · by_cases hStop : S = ⊤
    · have hfg_top : (∫⁻ x, f x ^ p ∂μ) = ⊤ ∨ (∫⁻ x, g x ^ p ∂μ) = ⊤ := by
        by_contra hfin
        push_neg at hfin
        have hpw : ∀ x, (f x + g x) ^ p ≤ (2 : ℝ≥0∞) ^ p * (f x ^ p + g x ^ p) := by
          intro x
          have hle : f x + g x ≤ 2 * max (f x) (g x) := by
            rw [two_mul]
            exact add_le_add (le_max_left _ _) (le_max_right _ _)
          calc
            (f x + g x) ^ p ≤ (2 * max (f x) (g x)) ^ p :=
              ENNReal.rpow_le_rpow hle (le_of_lt hp0)
            _ = (2 : ℝ≥0∞) ^ p * (max (f x) (g x)) ^ p :=
              ENNReal.mul_rpow_of_nonneg _ _ (le_of_lt hp0)
            _ ≤ (2 : ℝ≥0∞) ^ p * (f x ^ p + g x ^ p) := by
              gcongr
              rcases le_total (f x) (g x) with h | h
              · rw [max_eq_right h]; exact le_add_self
              · rw [max_eq_left h]; exact le_self_add
        have hS_le : S ≤ (2 : ℝ≥0∞) ^ p * ((∫⁻ x, f x ^ p ∂μ) + (∫⁻ x, g x ^ p ∂μ)) := by
          calc
            S ≤ ∫⁻ x, (2 : ℝ≥0∞) ^ p * (f x ^ p + g x ^ p) ∂μ := lintegral_mono hpw
            _ = (2 : ℝ≥0∞) ^ p * ∫⁻ x, (f x ^ p + g x ^ p) ∂μ :=
                  lintegral_const_mul _ ((hf.pow_const p).add (hg.pow_const p))
            _ = (2 : ℝ≥0∞) ^ p * ((∫⁻ x, f x ^ p ∂μ) + (∫⁻ x, g x ^ p ∂μ)) := by
                  rw [lintegral_add_left (hf.pow_const p)]
        have hrhs_ne : (2 : ℝ≥0∞) ^ p * ((∫⁻ x, f x ^ p ∂μ) + (∫⁻ x, g x ^ p ∂μ)) ≠ ⊤ :=
          ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (le_of_lt hp0) (by simp))
            (ENNReal.add_ne_top.mpr hfin)
        rw [hStop] at hS_le
        exact hrhs_ne (top_unique hS_le)
      rcases hfg_top with h | h
      · rw [h, ENNReal.top_rpow_of_pos (one_div_pos.mpr hp0), top_add]
        exact le_top
      · rw [h, ENNReal.top_rpow_of_pos (one_div_pos.mpr hp0), add_top]
        exact le_top
    · let hpow : α → ℝ≥0∞ := fun x => (f x + g x) ^ (p - 1)
      have hh_meas : Measurable hpow := (hf.add hg).pow_const (p - 1)
      have hsplit : ∀ x, (f x + g x) ^ p = (f * hpow) x + (g * hpow) x := by
        intro x
        dsimp [hpow]
        have hp_eq : p = 1 + (p - 1) := by ring
        conv_lhs => rw [hp_eq]
        rw [ENNReal.rpow_add_of_nonneg (1 : ℝ) (p - 1) zero_le_one (by linarith), ENNReal.rpow_one, add_mul]
      have hpow_q : ∀ x, hpow x ^ q = (f x + g x) ^ p := by
        intro x
        dsimp [hpow]
        rw [← ENNReal.rpow_mul]
        have hexp : (p - 1) * q = p := by
          dsimp [q]
          exact mul_div_cancel₀ p (by linarith)
        rw [hexp]
      have hS_le : S ≤ ((∫⁻ x, f x ^ p ∂μ) ^ (1 / p) + (∫⁻ x, g x ^ p ∂μ) ^ (1 / p)) * S ^ (1 / q) := by
        calc
          S = ∫⁻ x, ((f * hpow) x + (g * hpow) x) ∂μ := lintegral_congr hsplit
          _ = (∫⁻ x, (f * hpow) x ∂μ) + (∫⁻ x, (g * hpow) x ∂μ) :=
                lintegral_add_left (hf.mul hh_meas) (g * hpow)
          _ ≤ (∫⁻ x, f x ^ p ∂μ) ^ (1 / p) * (∫⁻ x, hpow x ^ q ∂μ) ^ (1 / q) +
              (∫⁻ x, g x ^ p ∂μ) ^ (1 / p) * (∫⁻ x, hpow x ^ q ∂μ) ^ (1 / q) :=
                add_le_add
                  (ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq hf.aemeasurable hh_meas.aemeasurable)
                  (ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq hg.aemeasurable hh_meas.aemeasurable)
          _ = ((∫⁻ x, f x ^ p ∂μ) ^ (1 / p) + (∫⁻ x, g x ^ p ∂μ) ^ (1 / p)) * S ^ (1 / q) := by
                simp_rw [hpow_q]; rw [← add_mul]
      have hSq_ne0 : S ^ (1 / q) ≠ 0 := by
        intro h0
        rw [ENNReal.rpow_eq_zero_iff] at h0
        rcases h0 with ⟨h1, _⟩ | ⟨h1, h2⟩
        · exact hS0 h1
        · exact absurd h2 (not_lt.mpr (le_of_lt (one_div_pos.mpr hq0)))
      have hSq_netop : S ^ (1 / q) ≠ ⊤ :=
        ENNReal.rpow_ne_top_of_nonneg (le_of_lt (one_div_pos.mpr hq0)) hStop
      have hS_fac : S = S ^ (1 / p) * S ^ (1 / q) := by
        rw [← ENNReal.rpow_add_of_nonneg (1 / p) (1 / q) (by positivity) (by positivity)]
        have hexp : 1 / p + 1 / q = 1 := by
          dsimp [q]
          have hp1 : p - 1 ≠ 0 := by linarith
          have hp_ne : p ≠ 0 := ne_of_gt hp0
          field_simp <;> ring
        rw [hexp, ENNReal.rpow_one]
      exact ennreal_le_of_mul_le_mul_right hSq_ne0 hSq_netop (by rwa [← hS_fac])

/-- Young's convolution inequality `‖h * K‖_{L^p} ≤ ‖h‖_{L^p} ‖K‖_{L^1}` for `p > 1`. -/
private lemma eLpNorm_conv_le (d : ℕ) {p : ℝ} (hp : 1 < p)
    (h K : Space d → ℂ) (hh : Measurable h) (hK : Measurable K)
    (hconv_meas : AEStronglyMeasurable (fun x : Space d => ∫ y : Space d, h y * K (x - y)) volume) :
    eLpNorm (fun x : Space d => ∫ y : Space d, h y * K (x - y)) (ENNReal.ofReal p) volume ≤
      eLpNorm h (ENNReal.ofReal p) volume * (∫⁻ z : Space d, ENNReal.ofReal ‖K z‖) := by
  have hp0 : 0 < p := lt_trans zero_lt_one hp
  set q : ℝ := p / (p - 1)
  have hq0 : 0 < q := div_pos hp0 (by linarith)
  have hpq : p.HolderConjugate q := by
    rw [Real.holderConjugate_iff]
    refine ⟨hp, ?_⟩
    dsimp [q]
    have hp1 : p - 1 ≠ 0 := by linarith
    have hp_ne : p ≠ 0 := ne_of_gt hp0
    field_simp
    ring
  set IK : ℝ≥0∞ := ∫⁻ z : Space d, ENNReal.ofReal ‖K z‖
  have hpoint : ∀ x : Space d,
      (ENNReal.ofReal ‖∫ y : Space d, h y * K (x - y)‖) ^ p ≤
        (∫⁻ y : Space d, (ENNReal.ofReal ‖h y‖) ^ p * ENNReal.ofReal ‖K (x - y)‖) *
          IK ^ (p / q) := by
    intro x
    have hnorm_le : ENNReal.ofReal ‖∫ y : Space d, h y * K (x - y)‖ ≤
        ∫⁻ y : Space d, ENNReal.ofReal ‖h y‖ * ENNReal.ofReal ‖K (x - y)‖ := by
      by_cases hint : Integrable (fun y : Space d => h y * K (x - y)) volume
      · calc
          ENNReal.ofReal ‖∫ y : Space d, h y * K (x - y)‖
              ≤ ENNReal.ofReal (∫ y : Space d, ‖h y * K (x - y)‖) :=
            ENNReal.ofReal_le_ofReal (norm_integral_le_integral_norm _)
          _ = ∫⁻ y : Space d, ENNReal.ofReal ‖h y * K (x - y)‖ :=
            ofReal_integral_eq_lintegral_ofReal hint.norm
              (Filter.Eventually.of_forall fun _ => norm_nonneg _)
          _ = ∫⁻ y : Space d, ENNReal.ofReal ‖h y‖ * ENNReal.ofReal ‖K (x - y)‖ := by
            refine lintegral_congr fun y => ?_
            rw [norm_mul, ENNReal.ofReal_mul (norm_nonneg _)]
      · rw [integral_undef hint, norm_zero, ENNReal.ofReal_zero]
        exact zero_le
    let f1 : Space d → ℝ≥0∞ := fun y =>
      ENNReal.ofReal ‖h y‖ * (ENNReal.ofReal ‖K (x - y)‖) ^ (1 / p)
    let f2 : Space d → ℝ≥0∞ := fun y =>
      (ENNReal.ofReal ‖K (x - y)‖) ^ (1 / q)
    have hf1_meas : Measurable f1 :=
      (ENNReal.measurable_ofReal.comp hh.norm).mul
        ((ENNReal.measurable_ofReal.comp (hK.comp (measurable_const.sub measurable_id)).norm).pow_const _)
    have hf2_meas : Measurable f2 :=
      (ENNReal.measurable_ofReal.comp (hK.comp (measurable_const.sub measurable_id)).norm).pow_const _
    have hprod_eq : ∀ y : Space d,
        ENNReal.ofReal ‖h y‖ * ENNReal.ofReal ‖K (x - y)‖ = (f1 * f2) y := by
      intro y
      dsimp [f1, f2]
      rw [mul_assoc, ← ENNReal.rpow_add_of_nonneg (1 / p) (1 / q) (by positivity) (by positivity)]
      have hexp : 1 / p + 1 / q = 1 := by
        dsimp [q]
        have hp1 : p - 1 ≠ 0 := by linarith
        have hp_ne : p ≠ 0 := ne_of_gt hp0
        field_simp <;> ring
      rw [hexp, ENNReal.rpow_one]
    have hf1_pow : ∀ y : Space d,
        f1 y ^ p = (ENNReal.ofReal ‖h y‖) ^ p * ENNReal.ofReal ‖K (x - y)‖ := by
      intro y
      dsimp [f1]
      rw [ENNReal.mul_rpow_of_nonneg _ _ (le_of_lt hp0), ← ENNReal.rpow_mul,
        one_div_mul_cancel (ne_of_gt hp0), ENNReal.rpow_one]
    have hf2_pow : ∀ y : Space d, f2 y ^ q = ENNReal.ofReal ‖K (x - y)‖ := by
      intro y
      dsimp [f2]
      rw [← ENNReal.rpow_mul, one_div_mul_cancel (ne_of_gt hq0), ENNReal.rpow_one]
    have hK_shift : (∫⁻ y : Space d, ENNReal.ofReal ‖K (x - y)‖) = IK :=
      lintegral_sub_left_eq_self (μ := volume) (fun z => ENNReal.ofReal ‖K z‖) x
    have hhold :
        ENNReal.ofReal ‖∫ y : Space d, h y * K (x - y)‖ ≤
          (∫⁻ y : Space d, (ENNReal.ofReal ‖h y‖) ^ p * ENNReal.ofReal ‖K (x - y)‖) ^ (1 / p) *
            IK ^ (1 / q) := by
      calc
        ENNReal.ofReal ‖∫ y : Space d, h y * K (x - y)‖
            ≤ ∫⁻ y : Space d, ENNReal.ofReal ‖h y‖ * ENNReal.ofReal ‖K (x - y)‖ := hnorm_le
        _ = ∫⁻ y : Space d, (f1 * f2) y := lintegral_congr hprod_eq
        _ ≤ (∫⁻ y : Space d, f1 y ^ p) ^ (1 / p) * (∫⁻ y : Space d, f2 y ^ q) ^ (1 / q) :=
          ENNReal.lintegral_mul_le_Lp_mul_Lq volume hpq hf1_meas.aemeasurable hf2_meas.aemeasurable
        _ = (∫⁻ y : Space d, (ENNReal.ofReal ‖h y‖) ^ p * ENNReal.ofReal ‖K (x - y)‖) ^ (1 / p) *
              IK ^ (1 / q) := by
          simp_rw [hf1_pow, hf2_pow, hK_shift]
    calc
      (ENNReal.ofReal ‖∫ y : Space d, h y * K (x - y)‖) ^ p
          ≤ ((∫⁻ y : Space d, (ENNReal.ofReal ‖h y‖) ^ p * ENNReal.ofReal ‖K (x - y)‖) ^ (1 / p) *
              IK ^ (1 / q)) ^ p := ENNReal.rpow_le_rpow hhold (le_of_lt hp0)
      _ = (∫⁻ y : Space d, (ENNReal.ofReal ‖h y‖) ^ p * ENNReal.ofReal ‖K (x - y)‖) *
            IK ^ (p / q) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (le_of_lt hp0), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
          one_div_mul_cancel (ne_of_gt hp0), ENNReal.rpow_one]
        congr 2
        ring
  have hmeas_prod :
      Measurable (Function.uncurry fun x y : Space d =>
        (ENNReal.ofReal ‖h y‖) ^ p * ENNReal.ofReal ‖K (x - y)‖) := by
    have h1 : Measurable (fun z : Space d × Space d => (ENNReal.ofReal ‖h z.2‖) ^ p) :=
      (ENNReal.measurable_ofReal.comp (hh.comp measurable_snd).norm).pow_const p
    have h2 : Measurable (fun z : Space d × Space d => ENNReal.ofReal ‖K (z.1 - z.2)‖) :=
      ENNReal.measurable_ofReal.comp (hK.comp (measurable_fst.sub measurable_snd)).norm
    exact h1.mul h2
  have hmeas_inner :
      Measurable (fun x : Space d =>
        ∫⁻ y : Space d, (ENNReal.ofReal ‖h y‖) ^ p * ENNReal.ofReal ‖K (x - y)‖) :=
    hmeas_prod.lintegral_prod_right'
  have hlint_le :
      (∫⁻ x : Space d, (ENNReal.ofReal ‖∫ y : Space d, h y * K (x - y)‖) ^ p) ≤
        (∫⁻ y : Space d, (ENNReal.ofReal ‖h y‖) ^ p) * IK ^ p := by
    calc
      (∫⁻ x : Space d, (ENNReal.ofReal ‖∫ y : Space d, h y * K (x - y)‖) ^ p)
          ≤ ∫⁻ x : Space d,
              (∫⁻ y : Space d, (ENNReal.ofReal ‖h y‖) ^ p * ENNReal.ofReal ‖K (x - y)‖) *
                IK ^ (p / q) := lintegral_mono hpoint
      _ = (∫⁻ x : Space d,
              ∫⁻ y : Space d, (ENNReal.ofReal ‖h y‖) ^ p * ENNReal.ofReal ‖K (x - y)‖) *
            IK ^ (p / q) := lintegral_mul_const _ hmeas_inner
      _ = (∫⁻ y : Space d,
              ∫⁻ x : Space d, (ENNReal.ofReal ‖h y‖) ^ p * ENNReal.ofReal ‖K (x - y)‖) *
            IK ^ (p / q) := by
          rw [lintegral_lintegral_swap hmeas_prod.aemeasurable]
      _ = (∫⁻ y : Space d, (ENNReal.ofReal ‖h y‖) ^ p * IK) * IK ^ (p / q) := by
          congr 1
          refine lintegral_congr fun y => ?_
          have hK_shift_meas : Measurable (fun x : Space d => ENNReal.ofReal ‖K (x - y)‖) :=
            ENNReal.measurable_ofReal.comp (hK.comp (measurable_id.sub measurable_const)).norm
          rw [lintegral_const_mul _ hK_shift_meas]
          congr 1
          exact lintegral_sub_right_eq_self (μ := volume) (fun z => ENNReal.ofReal ‖K z‖) y
      _ = (∫⁻ y : Space d, (ENNReal.ofReal ‖h y‖) ^ p) * (IK * IK ^ (p / q)) := by
          have hh_pow_meas : Measurable (fun y : Space d => (ENNReal.ofReal ‖h y‖) ^ p) :=
            (ENNReal.measurable_ofReal.comp hh.norm).pow_const p
          rw [lintegral_mul_const _ hh_pow_meas, mul_assoc]
      _ = (∫⁻ y : Space d, (ENNReal.ofReal ‖h y‖) ^ p) * IK ^ p := by
          congr 1
          nth_rw 1 [← ENNReal.rpow_one IK]
          rw [← ENNReal.rpow_add_of_nonneg (1 : ℝ) (p / q) zero_le_one (by positivity)]
          have hexp : 1 + p / q = p := by
            dsimp [q]
            have hp1 : p - 1 ≠ 0 := by linarith
            have hp_ne : p ≠ 0 := ne_of_gt hp0
            field_simp <;> ring
          rw [hexp]
  rw [eLpNorm_eq_lintegral_ofReal d hp0 volume _ hconv_meas,
    eLpNorm_eq_lintegral_ofReal d hp0 volume h hh.aestronglyMeasurable]
  calc
    (∫⁻ x : Space d, (ENNReal.ofReal ‖∫ y : Space d, h y * K (x - y)‖) ^ p) ^ (1 / p)
        ≤ ((∫⁻ y : Space d, (ENNReal.ofReal ‖h y‖) ^ p) * IK ^ p) ^ (1 / p) :=
          ENNReal.rpow_le_rpow hlint_le (by positivity)
    _ = (∫⁻ y : Space d, (ENNReal.ofReal ‖h y‖) ^ p) ^ (1 / p) * IK := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
            mul_one_div_cancel (ne_of_gt hp0), ENNReal.rpow_one]

private lemma contDiff_const_smul_fun {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (c : ℝ) {g : E → F}
    (hg : ContDiff ℝ (∞ : WithTop ℕ∞) g) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (fun x => c • g x) := by
  have h : ContDiff ℝ (∞ : WithTop ℕ∞) (fun y : F => (c • ContinuousLinearMap.id ℝ F) y) :=
    (c • ContinuousLinearMap.id ℝ F).contDiff
  simpa [Function.comp_def] using h.comp hg

private lemma contDiff_smul_const_fun {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → ℝ} (v : F)
    (hf : ContDiff ℝ (∞ : WithTop ℕ∞) f) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (fun x => f x • v) := by
  have h : ContDiff ℝ (∞ : WithTop ℕ∞)
      (fun s : ℝ => (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) v) s) :=
    (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) v).contDiff
  simpa [Function.comp_def] using h.comp hf

private lemma wavePacket_aux (d : ℕ) (hd : 3 ≤ d)
    (ψ : Space d → ℂ) (hψ_smooth : ContDiff ℝ (∞ : WithTop ℕ∞) ψ)
    (hψ_ball : tsupport ψ ⊆ Metric.ball (0 : Space d) 1)
    {ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (fun ξ : Space d => ψ (ε⁻¹ • (ξ - e1 d hd))) ∧
    HasCompactSupport (fun ξ : Space d => ψ (ε⁻¹ • (ξ - e1 d hd))) := by
  refine ⟨hψ_smooth.comp (contDiff_const_smul_fun ε⁻¹ (contDiff_id.sub contDiff_const)), ?_⟩
  have hsub : tsupport (fun ξ : Space d => ψ (ε⁻¹ • (ξ - e1 d hd))) ⊆ Metric.closedBall (e1 d hd) ε := by
    refine closure_minimal (fun ξ hξ => ?_) Metric.isClosed_closedBall
    have hmem : ε⁻¹ • (ξ - e1 d hd) ∈ Metric.ball (0 : Space d) 1 :=
      hψ_ball (subset_tsupport ψ hξ)
    rw [Metric.mem_ball, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hε))] at hmem
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hmul := mul_lt_mul_of_pos_left hmem hε
    rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hε), one_mul, mul_one] at hmul
    exact le_of_lt hmul
  exact (isCompact_closedBall (e1 d hd) ε).of_isClosed_subset (isClosed_tsupport _) hsub

/-- Existence of a frequency-localized Schwartz wave-packet family `f_ε` centered at `e₁`. -/
private lemma exists_wave_packet_family (d : ℕ) (hd : 3 ≤ d) :
    ∃ (ψ : Space d → ℂ) (f : ℝ → SchwartzMap (Space d) ℂ),
      Continuous ψ ∧
      HasCompactSupport ψ ∧
      tsupport ψ ⊆ Metric.ball (0 : Space d) 1 ∧
      0 < ∫ ξ : Space d, ‖ψ ξ‖ ∧
      Continuous (invFourierTransform ψ) ∧
      (∀ p : ℝ, 1 < p → 0 < eLpNorm (invFourierTransform ψ) (ENNReal.ofReal p) volume ∧
        eLpNorm (invFourierTransform ψ) (ENNReal.ofReal p) volume < ⊤) ∧
      (∀ ε : ℝ, 0 < ε → ∀ ξ : Space d,
        fourierTransform (fun x => f ε x) ξ = ψ (ε⁻¹ • (ξ - e1 d hd))) ∧
      (∀ ε : ℝ, 0 < ε → ∀ x : Space d,
        f ε x = (((ε ^ d : ℝ) : ℂ) * ePhase (inner ℝ x (e1 d hd))) *
          invFourierTransform ψ (ε • x)) := by
  let b : ContDiffBump (0 : Space d) :=
    { rIn := 1 / 4
      rOut := 1 / 2
      rIn_pos := by norm_num
      rIn_lt_rOut := by norm_num }
  let ψ : Space d → ℂ := fun ξ => ((b ξ : ℝ) : ℂ)
  have htsupp : tsupport ψ = Metric.closedBall (0 : Space d) (1 / 2) := by
    have hsupp : Function.support ψ = Function.support b := by
      ext x
      simp [ψ, Function.mem_support]
    change closure (Function.support ψ) = Metric.closedBall (0 : Space d) (1 / 2)
    rw [hsupp]
    exact b.tsupport_eq
  have hψ_smooth : ContDiff ℝ (∞ : WithTop ℕ∞) ψ :=
    Complex.ofRealCLM.contDiff.comp b.contDiff
  have hψ_cont : Continuous ψ := hψ_smooth.continuous
  have hψ_cpt : HasCompactSupport ψ := by
    rw [HasCompactSupport, htsupp]
    exact isCompact_closedBall (0 : Space d) (1 / 2)
  have hψ_ball : tsupport ψ ⊆ Metric.ball (0 : Space d) 1 := by
    rw [htsupp]
    intro x hx
    rw [Metric.mem_closedBall] at hx
    rw [Metric.mem_ball]
    linarith
  have hψ_int : Integrable ψ volume := hψ_cont.integrable_of_hasCompactSupport hψ_cpt
  have hψ_int_pos : 0 < ∫ ξ : Space d, ‖ψ ξ‖ := by
    set s : Set (Space d) := Metric.ball (0 : Space d) (1 / 4)
    have hvol_pos : 0 < volume s := Metric.measure_ball_pos volume (0 : Space d) (by norm_num)
    have hvol_lt : volume s < ⊤ :=
      lt_of_le_of_lt (measure_mono Metric.ball_subset_closedBall)
        (isCompact_closedBall (0 : Space d) (1 / 4)).measure_lt_top
    have hind_int : Integrable (s.indicator (fun _ => (1 : ℝ))) volume := by
      rw [integrable_indicator_iff Metric.isOpen_ball.measurableSet]
      haveI : IsFiniteMeasure (volume.restrict s) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact hvol_lt⟩
      exact integrable_const (1 : ℝ)
    have hpt : ∀ ξ : Space d, s.indicator (fun _ => (1 : ℝ)) ξ ≤ ‖ψ ξ‖ := by
      intro ξ
      by_cases hξ : ξ ∈ s
      · rw [Set.indicator_of_mem hξ]
        have hb1 : b ξ = 1 := b.one_of_mem_closedBall (Metric.ball_subset_closedBall hξ)
        simp [ψ, hb1]
      · rw [Set.indicator_of_notMem hξ]
        exact norm_nonneg _
    have hval : ∫ ξ : Space d, s.indicator (fun _ => (1 : ℝ)) ξ = (volume s).toReal := by
      rw [integral_indicator Metric.isOpen_ball.measurableSet, setIntegral_const, smul_eq_mul,
        mul_one, Measure.real_def]
    calc
      (0 : ℝ) < (volume s).toReal := ENNReal.toReal_pos hvol_pos.ne' hvol_lt.ne
      _ = ∫ ξ : Space d, s.indicator (fun _ => (1 : ℝ)) ξ := hval.symm
      _ ≤ ∫ ξ : Space d, ‖ψ ξ‖ := integral_mono hind_int hψ_int.norm hpt
  let ψs : SchwartzMap (Space d) ℂ := hψ_cpt.toSchwartzMap hψ_smooth
  let ψh : Space d → ℂ := invFourierTransform ψ
  have hψh_cont : Continuous ψh := invFourierTransform_continuous_of_integrable d ψ hψ_int
  have hψh_eq_sch : ψh = fun x => (𝓕⁻ ψs : SchwartzMap (Space d) ℂ) x := by
    ext x
    exact (schwartz_fourierInv_eq d ψs x).symm
  have hψh_int : Integrable ψh volume := by
    rw [hψh_eq_sch]
    exact (𝓕⁻ ψs : SchwartzMap (Space d) ℂ).integrable
  have hψh_Lp : ∀ p : ℝ, 1 < p →
      0 < eLpNorm ψh (ENNReal.ofReal p) volume ∧
      eLpNorm ψh (ENNReal.ofReal p) volume < ⊤ := by
    intro p hp
    have hp0 : 0 < p := lt_trans zero_lt_one hp
    refine ⟨?_, ?_⟩
    · have hψh0_eq : ψh 0 = ∫ ξ : Space d, ψ ξ := by
        dsimp [ψh, invFourierTransform]
        congr 1; ext ξ
        rw [inner_zero_left, ePhase_zero, mul_one]
      have hre0 : (ψh 0).re = ∫ ξ : Space d, ‖ψ ξ‖ := by
        rw [hψh0_eq]
        have h1 : (∫ ξ : Space d, ψ ξ).re = ∫ ξ : Space d, (ψ ξ).re :=
          (Complex.reCLM.integral_comp_comm hψ_int).symm
        rw [h1]
        congr 1; ext ξ
        dsimp [ψ]
        rw [Complex.norm_real, Real.norm_of_nonneg b.nonneg]
      have hc0_pos : 0 < ‖ψh 0‖ := lt_of_lt_of_le (hre0 ▸ hψ_int_pos) (Complex.re_le_norm (ψh 0))
      obtain ⟨r, hr, hball⟩ :=
        Metric.continuousAt_iff.mp (hψh_cont.norm.continuousAt (x := (0 : Space d)))
          (‖ψh 0‖ / 2) (by linarith)
      have hball_le : ∀ y ∈ Metric.ball (0 : Space d) r, ‖ψh 0‖ / 2 ≤ ‖ψh y‖ := by
        intro y hy
        have hdist := hball hy
        rw [Real.dist_eq, abs_lt] at hdist
        linarith
      have hpos_int : 0 < ∫⁻ y : Space d, (ENNReal.ofReal ‖ψh y‖) ^ p := by
        have h1 : (ENNReal.ofReal (‖ψh 0‖ / 2)) ^ p * volume (Metric.ball (0 : Space d) r) ≤
            ∫⁻ y : Space d, (ENNReal.ofReal ‖ψh y‖) ^ p := by
          calc
            (ENNReal.ofReal (‖ψh 0‖ / 2)) ^ p * volume (Metric.ball (0 : Space d) r)
                = ∫⁻ _ in Metric.ball (0 : Space d) r, (ENNReal.ofReal (‖ψh 0‖ / 2)) ^ p := by
                  rw [lintegral_const, Measure.restrict_apply_univ]
            _ ≤ ∫⁻ y in Metric.ball (0 : Space d) r, (ENNReal.ofReal ‖ψh y‖) ^ p :=
                  lintegral_mono_ae ((ae_restrict_mem Metric.isOpen_ball.measurableSet).mono
                    fun y hy => ENNReal.rpow_le_rpow
                      (ENNReal.ofReal_le_ofReal (hball_le y hy)) (le_of_lt hp0))
            _ ≤ ∫⁻ y : Space d, (ENNReal.ofReal ‖ψh y‖) ^ p :=
                  lintegral_mono' Measure.restrict_le_self le_rfl
        have hpos1 : 0 < (ENNReal.ofReal (‖ψh 0‖ / 2)) ^ p * volume (Metric.ball (0 : Space d) r) := by
          refine ENNReal.mul_pos ?_ (Metric.measure_ball_pos volume (0 : Space d) hr).ne'
          rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (le_of_lt hp0)]
          exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
        exact lt_of_lt_of_le hpos1 h1
      rw [eLpNorm_eq_lintegral_ofReal d hp0 volume ψh hψh_cont.aestronglyMeasurable]
      by_contra hle0
      push_neg at hle0
      have h0 : (∫⁻ y : Space d, (ENNReal.ofReal ‖ψh y‖) ^ p) ^ (1 / p) = 0 :=
        le_antisymm hle0 zero_le
      rw [ENNReal.rpow_eq_zero_iff] at h0
      rcases h0 with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact hpos_int.ne' h1
      · exact absurd h2 (not_lt.mpr (le_of_lt (one_div_pos.mpr hp0)))
    · set M : ℝ := ∫ ξ : Space d, ‖ψ ξ‖
      have hM_nn : 0 ≤ M := le_of_lt hψ_int_pos
      have hψh_bdd : ∀ y : Space d, ‖ψh y‖ ≤ M := by
        intro y
        dsimp [ψh, invFourierTransform, M]
        calc
          ‖∫ ξ : Space d, ψ ξ * ePhase (inner ℝ y ξ)‖
              ≤ ∫ ξ : Space d, ‖ψ ξ * ePhase (inner ℝ y ξ)‖ := norm_integral_le_integral_norm _
          _ = ∫ ξ : Space d, ‖ψ ξ‖ := by congr 1; ext ξ; rw [norm_mul, ePhase_norm, mul_one]
      have hpw_p : ∀ y : Space d,
          (ENNReal.ofReal ‖ψh y‖) ^ p ≤ ENNReal.ofReal (M ^ (p - 1)) * ENNReal.ofReal ‖ψh y‖ := by
        intro y
        rw [ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (le_of_lt hp0),
          ← ENNReal.ofReal_mul (Real.rpow_nonneg hM_nn _)]
        apply ENNReal.ofReal_le_ofReal
        by_cases hy0 : ‖ψh y‖ = 0
        · rw [hy0, Real.zero_rpow (ne_of_gt hp0), mul_zero]
        · have hy_pos : 0 < ‖ψh y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hy0)
          calc
            ‖ψh y‖ ^ p = ‖ψh y‖ ^ ((p - 1) + 1) := by congr 1; ring
            _ = ‖ψh y‖ ^ (p - 1) * ‖ψh y‖ ^ (1 : ℝ) := Real.rpow_add hy_pos (p - 1) 1
            _ = ‖ψh y‖ ^ (p - 1) * ‖ψh y‖ := by rw [Real.rpow_one]
            _ ≤ M ^ (p - 1) * ‖ψh y‖ :=
              mul_le_mul_of_nonneg_right
                (Real.rpow_le_rpow (le_of_lt hy_pos) (hψh_bdd y) (by linarith))
                (le_of_lt hy_pos)
      have hlint_lt : (∫⁻ y : Space d, (ENNReal.ofReal ‖ψh y‖) ^ p) < ⊤ := by
        have h1 : (∫⁻ y : Space d, (ENNReal.ofReal ‖ψh y‖) ^ p) ≤
            ENNReal.ofReal (M ^ (p - 1)) * ENNReal.ofReal (∫ y : Space d, ‖ψh y‖) := by
          calc
            (∫⁻ y : Space d, (ENNReal.ofReal ‖ψh y‖) ^ p)
                ≤ ∫⁻ y : Space d, ENNReal.ofReal (M ^ (p - 1)) * ENNReal.ofReal ‖ψh y‖ :=
                  lintegral_mono hpw_p
            _ = ENNReal.ofReal (M ^ (p - 1)) * ∫⁻ y : Space d, ENNReal.ofReal ‖ψh y‖ :=
                  lintegral_const_mul _ (ENNReal.measurable_ofReal.comp hψh_cont.measurable.norm)
            _ = ENNReal.ofReal (M ^ (p - 1)) * ENNReal.ofReal (∫ y : Space d, ‖ψh y‖) := by
                  rw [ofReal_integral_eq_lintegral_ofReal hψh_int.norm
                    (Filter.Eventually.of_forall fun _ => norm_nonneg _)]
        exact lt_of_le_of_lt h1 (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
      rw [eLpNorm_eq_lintegral_ofReal d hp0 volume ψh hψh_cont.aestronglyMeasurable]
      exact (ENNReal.rpow_ne_top_of_nonneg (by positivity) hlint_lt.ne).lt_top
  let f : ℝ → SchwartzMap (Space d) ℂ := fun ε =>
    if hε : 0 < ε then
      𝓕⁻ ((wavePacket_aux d hd ψ hψ_smooth hψ_ball hε).2.toSchwartzMap
        (wavePacket_aux d hd ψ hψ_smooth hψ_ball hε).1)
    else 0
  refine ⟨ψ, f, hψ_cont, hψ_cpt, hψ_ball, hψ_int_pos, hψh_cont, hψh_Lp, ?_, ?_⟩
  · intro ε hε ξ
    let ψεs : SchwartzMap (Space d) ℂ :=
      (wavePacket_aux d hd ψ hψ_smooth hψ_ball hε).2.toSchwartzMap
        (wavePacket_aux d hd ψ hψ_smooth hψ_ball hε).1
    have hfε : f ε = 𝓕⁻ ψεs := dif_pos hε
    rw [hfε, ← schwartz_fourier_eq d (𝓕⁻ ψεs) ξ, FourierTransform.fourier_fourierInv_eq ψεs]
    rfl
  · intro ε hε x
    let ψεs : SchwartzMap (Space d) ℂ :=
      (wavePacket_aux d hd ψ hψ_smooth hψ_ball hε).2.toSchwartzMap
        (wavePacket_aux d hd ψ hψ_smooth hψ_ball hε).1
    have hfε : f ε = 𝓕⁻ ψεs := dif_pos hε
    have hψεs_eq : (fun ξ : Space d => ψεs ξ) = fun ξ => ψ (ε⁻¹ • (ξ - e1 d hd)) := rfl
    rw [hfε, schwartz_fourierInv_eq d ψεs x, hψεs_eq]
    conv_lhs => unfold invFourierTransform
    rw [← integral_add_left_eq_self (μ := volume)
      (fun ξ : Space d => ψ (ε⁻¹ • (ξ - e1 d hd)) * ePhase (inner ℝ x ξ)) (e1 d hd)]
    have hstep1 :
        (∫ u : Space d, ψ (ε⁻¹ • (e1 d hd + u - e1 d hd)) * ePhase (inner ℝ x (e1 d hd + u))) =
          ePhase (inner ℝ x (e1 d hd)) *
            ∫ u : Space d, ψ (ε⁻¹ • u) * ePhase (inner ℝ x u) := by
      rw [← integral_const_mul]
      congr 1; ext u
      rw [add_sub_cancel_left, inner_add_right, ePhase_add]
      ring
    have hstep2 :
        (∫ u : Space d, ψ (ε⁻¹ • u) * ePhase (inner ℝ x u)) =
          ((ε ^ d : ℝ) : ℂ) * invFourierTransform ψ (ε • x) := by
      have hmeas_g : Measurable (fun w : Space d => ψ w * ePhase (inner ℝ (ε • x) w)) :=
        (hψ_cont.mul (ePhase_continuous.comp (continuous_const.inner continuous_id))).measurable
      have hcomp := integral_comp_smul_space d (inv_pos.mpr hε)
        (fun w : Space d => ψ w * ePhase (inner ℝ (ε • x) w)) hmeas_g
      rw [inv_inv] at hcomp
      have hfun : (fun u : Space d => ψ (ε⁻¹ • u) * ePhase (inner ℝ x u)) =
          (fun u : Space d => ψ (ε⁻¹ • u) * ePhase (inner ℝ (ε • x) (ε⁻¹ • u))) := by
        ext u
        congr 2
        rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc,
          mul_inv_cancel₀ (ne_of_gt hε), one_mul]
      rw [hfun, hcomp]
      rfl
    rw [hstep1, hstep2]
    ring

/-- Wave-packet lower bound: for any continuous bounded radial multiplier `m₀` and `p > 1`,
`‖T_{m₀}‖_{L^p → L^p} ≥ |m₀(1)|`. -/
private lemma radialMultiplierLpOpNorm_ge_eval_one (d : ℕ) (hd : 3 ≤ d)
    (m₀ : ℝ → ℂ) (hm_cont : Continuous m₀) (hm_bdd : ∃ M : ℝ, ∀ r : ℝ, ‖m₀ r‖ ≤ M)
    (p : ℝ) (hp : 1 < p) :
    ENNReal.ofReal ‖m₀ 1‖ ≤ radialMultiplierLpOpNorm d m₀ p := by
  have hp0 : 0 < p := lt_trans zero_lt_one hp
  by_cases htop : radialMultiplierLpOpNorm d m₀ p = ⊤
  · rw [htop]; exact le_top
  obtain ⟨ψ, f, hψ_cont, hψ_cpt, hψ_ball, hψ_int_pos, hψ_hat_cont, hψ_hat_Lp, hf_ft, hf_eq⟩ :=
    exists_wave_packet_family d hd
  set ψh : Space d → ℂ := invFourierTransform ψ
  obtain ⟨hA_pos, hA_lt⟩ := hψ_hat_Lp p hp
  set A : ℝ≥0∞ := eLpNorm ψh (ENNReal.ofReal p) volume
  set I₁ : ℝ := ∫ ξ : Space d, ‖ψ ξ‖
  have hI₁_nn : 0 ≤ I₁ := le_of_lt hψ_int_pos
  have hvol_lt : volume (Metric.ball (0 : Space d) 1) < ⊤ :=
    lt_of_le_of_lt (measure_mono Metric.ball_subset_closedBall)
      (isCompact_closedBall (0 : Space d) 1).measure_lt_top
  set V₀ : ℝ := (volume (Metric.ball (0 : Space d) 1)).toReal
  have hV₀_nn : 0 ≤ V₀ := ENNReal.toReal_nonneg
  have hV₀_eq : ENNReal.ofReal V₀ = volume (Metric.ball (0 : Space d) 1) :=
    ENNReal.ofReal_toReal (ne_of_lt hvol_lt)
  have hball_vol : ∀ r : ℝ, 0 < r →
      volume (Metric.ball (0 : Space d) r) = ENNReal.ofReal (r ^ d * V₀) := by
    intro r hr
    have hfin : Module.finrank ℝ (Space d) = d := by simp
    rw [Measure.addHaar_ball_of_pos volume (0 : Space d) hr, hfin, ← hV₀_eq,
      ← ENNReal.ofReal_mul (pow_nonneg (le_of_lt hr) d)]
  have hball_step : ∀ (R₀ : ℝ), 0 < R₀ →
      ENNReal.ofReal ‖m₀ 1‖ *
          (∫⁻ y in Metric.ball (0 : Space d) R₀, (ENNReal.ofReal ‖ψh y‖) ^ p) ^ (1 / p) ≤
        radialMultiplierLpOpNorm d m₀ p * A := by
    intro R₀ hR₀
    set A_R : ℝ≥0∞ := (∫⁻ y in Metric.ball (0 : Space d) R₀, (ENNReal.ofReal ‖ψh y‖) ^ p) ^ (1 / p)
    have hAR_le_A : A_R ≤ A := by
      dsimp [A_R, A]
      rw [eLpNorm_eq_lintegral_ofReal d hp0 volume ψh hψ_hat_cont.aestronglyMeasurable]
      exact ENNReal.rpow_le_rpow (lintegral_mono' Measure.restrict_le_self le_rfl) (by positivity)
    have hAR_lt : A_R < ⊤ := lt_of_le_of_lt hAR_le_A hA_lt
    have hδ_bound : ∀ δ : ℝ, 0 < δ →
        ENNReal.ofReal ‖m₀ 1‖ * A_R ≤
          radialMultiplierLpOpNorm d m₀ p * A +
          ENNReal.ofReal (δ * I₁ * R₀ ^ ((d : ℝ) / p) * V₀ ^ (1 / p)) := by
      intro δ hδ
      have hcont1 := Metric.continuousAt_iff.mp (hm_cont.continuousAt (x := (1 : ℝ))) δ hδ
      obtain ⟨ε, hε, hm_close⟩ := hcont1
      set sε : ℝ := ε ^ ((d : ℝ) - (d : ℝ) / p)
      have hsε_pos : 0 < sε := Real.rpow_pos_of_pos hε _
      have hsε_pow : ((ε ^ d) ^ p) * (ε⁻¹) ^ d = sε ^ p := by
        dsimp [sε]
        rw [← Real.rpow_natCast ε d, ← Real.rpow_natCast ε⁻¹ d,
          Real.inv_rpow (le_of_lt hε), ← Real.rpow_neg (le_of_lt hε),
          ← Real.rpow_mul (le_of_lt hε), ← Real.rpow_mul (le_of_lt hε),
          ← Real.rpow_add hε]
        congr 1
        have hp_ne : p ≠ 0 := ne_of_gt hp0
        field_simp; ring
      have hfε_norm : ∀ x : Space d, ‖f ε x‖ = ε ^ d * ‖ψh (ε • x)‖ := by
        intro x
        rw [hf_eq ε hε x, norm_mul, norm_mul, ePhase_norm, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (pow_nonneg (le_of_lt hε) d)]
      have hfε_eLp : eLpNorm (fun x => f ε x) (ENNReal.ofReal p) volume =
          ENNReal.ofReal sε * A := by
        rw [eLpNorm_eq_lintegral_ofReal d hp0 volume (fun x => f ε x) (f ε).continuous.aestronglyMeasurable,
          show A = (∫⁻ y : Space d, (ENNReal.ofReal ‖ψh y‖) ^ p) ^ (1 / p) from
            eLpNorm_eq_lintegral_ofReal d hp0 volume ψh hψ_hat_cont.aestronglyMeasurable]
        have hlint :
            (∫⁻ x : Space d, (ENNReal.ofReal ‖f ε x‖) ^ p) =
              ENNReal.ofReal (sε ^ p) * ∫⁻ y : Space d, (ENNReal.ofReal ‖ψh y‖) ^ p := by
          have hpw : ∀ x : Space d,
              (ENNReal.ofReal ‖f ε x‖) ^ p =
                ENNReal.ofReal ((ε ^ d) ^ p) * (ENNReal.ofReal ‖ψh (ε • x)‖) ^ p := by
            intro x
            rw [hfε_norm x, ENNReal.ofReal_mul (pow_nonneg (le_of_lt hε) d),
              ENNReal.mul_rpow_of_nonneg _ _ (le_of_lt hp0),
              ENNReal.ofReal_rpow_of_nonneg (pow_nonneg (le_of_lt hε) d) (le_of_lt hp0)]
          rw [lintegral_congr hpw]
          have hψ_smul_meas : Measurable (fun x : Space d => (ENNReal.ofReal ‖ψh (ε • x)‖) ^ p) :=
            (ENNReal.measurable_ofReal.comp
              (hψ_hat_cont.comp (continuous_const_smul ε)).measurable.norm).pow_const p
          rw [lintegral_const_mul _ hψ_smul_meas,
            lintegral_comp_smul_space d hε (fun y => (ENNReal.ofReal ‖ψh y‖) ^ p)
              ((ENNReal.measurable_ofReal.comp hψ_hat_cont.measurable.norm).pow_const p),
            ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), hsε_pow]
        rw [hlint, ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
          ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (le_of_lt hsε_pos) p) (by positivity),
          ← Real.rpow_mul (le_of_lt hsε_pos), mul_one_div_cancel (ne_of_gt hp0), Real.rpow_one]
      have hfε_pos : 0 < eLpNorm (fun x => f ε x) (ENNReal.ofReal p) volume := by
        rw [hfε_eLp]
        exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hsε_pos).ne' hA_pos.ne'
      have hfε_lt : eLpNorm (fun x => f ε x) (ENNReal.ofReal p) volume < ⊤ := by
        rw [hfε_eLp]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hA_lt
      have hquot_le :
          eLpNorm (radialMultiplierOp m₀ (f ε)) (ENNReal.ofReal p) volume ≤
            radialMultiplierLpOpNorm d m₀ p * (ENNReal.ofReal sε * A) := by
        have h1 :
            eLpNorm (radialMultiplierOp m₀ (f ε)) (ENNReal.ofReal p) volume /
                eLpNorm (fun x => f ε x) (ENNReal.ofReal p) volume ≤
              radialMultiplierLpOpNorm d m₀ p := by
          unfold radialMultiplierLpOpNorm
          exact le_iSup_of_le (f ε) (le_iSup_of_le hfε_pos le_rfl)
        rw [← hfε_eLp]
        exact (ENNReal.div_le_iff_le_mul (Or.inl hfε_pos.ne') (Or.inl hfε_lt.ne)).mp h1
      set B : Set (Space d) := Metric.ball (0 : Space d) (R₀ / ε)
      have hfε_ball :
          (∫⁻ x in B, (ENNReal.ofReal ‖f ε x‖) ^ p) ^ (1 / p) = ENNReal.ofReal sε * A_R := by
        have hlint :
            (∫⁻ x in B, (ENNReal.ofReal ‖f ε x‖) ^ p) =
              ENNReal.ofReal (sε ^ p) * ∫⁻ y in Metric.ball (0 : Space d) R₀, (ENNReal.ofReal ‖ψh y‖) ^ p := by
          rw [← lintegral_indicator Metric.isOpen_ball.measurableSet,
            ← lintegral_indicator Metric.isOpen_ball.measurableSet]
          have hpw : ∀ x : Space d,
              B.indicator (fun z => (ENNReal.ofReal ‖f ε z‖) ^ p) x =
                ENNReal.ofReal ((ε ^ d) ^ p) *
                  (Metric.ball (0 : Space d) R₀).indicator (fun y => (ENNReal.ofReal ‖ψh y‖) ^ p) (ε • x) := by
            intro x
            have hmem_iff : x ∈ B ↔ ε • x ∈ Metric.ball (0 : Space d) R₀ := by
              dsimp [B]
              rw [Metric.mem_ball, Metric.mem_ball, dist_zero_right, dist_zero_right,
                norm_smul, Real.norm_of_nonneg (le_of_lt hε), lt_div_iff₀ hε, mul_comm]
            by_cases hx : x ∈ B
            · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (hmem_iff.mp hx),
                hfε_norm x, ENNReal.ofReal_mul (pow_nonneg (le_of_lt hε) d),
                ENNReal.mul_rpow_of_nonneg _ _ (le_of_lt hp0),
                ENNReal.ofReal_rpow_of_nonneg (pow_nonneg (le_of_lt hε) d) (le_of_lt hp0)]
            · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (mt hmem_iff.mpr hx), mul_zero]
          rw [lintegral_congr hpw]
          have hind_meas : Measurable
              ((Metric.ball (0 : Space d) R₀).indicator (fun y => (ENNReal.ofReal ‖ψh y‖) ^ p)) :=
            ((ENNReal.measurable_ofReal.comp hψ_hat_cont.measurable.norm).pow_const p).indicator
              Metric.isOpen_ball.measurableSet
          have hind_smul_meas : Measurable
              (fun x : Space d => (Metric.ball (0 : Space d) R₀).indicator
                (fun y => (ENNReal.ofReal ‖ψh y‖) ^ p) (ε • x)) :=
            hind_meas.comp (continuous_const_smul ε).measurable
          rw [lintegral_const_mul _ hind_smul_meas,
            lintegral_comp_smul_space d hε _ hind_meas,
            ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), hsε_pow]
        dsimp [A_R]
        rw [hlint, ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
          ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (le_of_lt hsε_pos) p) (by positivity),
          ← Real.rpow_mul (le_of_lt hsε_pos), mul_one_div_cancel (ne_of_gt hp0), Real.rpow_one]
      let ψε : Space d → ℂ := fun ξ => ψ (ε⁻¹ • (ξ - e1 d hd))
      have hψε_cont : Continuous ψε :=
        hψ_cont.comp ((continuous_const_smul ε⁻¹).comp (continuous_id.sub continuous_const))
      have hψε_supp : ∀ ξ : Space d, ψε ξ ≠ 0 → ‖ξ - e1 d hd‖ < ε := by
        intro ξ hne
        have hmem : ε⁻¹ • (ξ - e1 d hd) ∈ Metric.ball (0 : Space d) 1 :=
          hψ_ball (subset_tsupport ψ hne)
        rw [Metric.mem_ball, dist_zero_right, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hε))] at hmem
        have hmul := mul_lt_mul_of_pos_left hmem hε
        rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hε), one_mul, mul_one] at hmul
        exact hmul
      have hψε_cpt : HasCompactSupport ψε := by
        have hsub : tsupport ψε ⊆ Metric.closedBall (e1 d hd) ε :=
          closure_minimal (fun ξ hξ => by
            rw [Metric.mem_closedBall, dist_eq_norm]
            exact le_of_lt (hψε_supp ξ hξ)) Metric.isClosed_closedBall
        exact (isCompact_closedBall (e1 d hd) ε).of_isClosed_subset (isClosed_tsupport ψε) hsub
      have hψε_int : Integrable ψε volume := hψε_cont.integrable_of_hasCompactSupport hψε_cpt
      have hinv_ψε : ∀ x : Space d, invFourierTransform ψε x = f ε x := by
        intro x
        rw [hf_eq ε hε x]
        unfold invFourierTransform
        rw [← integral_add_left_eq_self (μ := volume)
          (fun ξ : Space d => ψε ξ * ePhase (inner ℝ x ξ)) (e1 d hd)]
        have hstep1 :
            (∫ u : Space d, ψε (e1 d hd + u) * ePhase (inner ℝ x (e1 d hd + u))) =
              ePhase (inner ℝ x (e1 d hd)) *
                ∫ u : Space d, ψ (ε⁻¹ • u) * ePhase (inner ℝ x u) := by
          rw [← integral_const_mul]
          congr 1
          ext u
          dsimp [ψε]
          rw [add_sub_cancel_left, inner_add_right, ePhase_add]
          ring
        have hstep2 :
            (∫ u : Space d, ψ (ε⁻¹ • u) * ePhase (inner ℝ x u)) =
              ((ε ^ d : ℝ) : ℂ) * ψh (ε • x) := by
          have hmeas_g : Measurable (fun w : Space d => ψ w * ePhase (inner ℝ (ε • x) w)) :=
            (hψ_cont.mul (ePhase_continuous.comp (continuous_const.inner continuous_id))).measurable
          have hcomp := integral_comp_smul_space d (inv_pos.mpr hε)
            (fun w : Space d => ψ w * ePhase (inner ℝ (ε • x) w)) hmeas_g
          rw [inv_inv] at hcomp
          have hfun : (fun u : Space d => ψ (ε⁻¹ • u) * ePhase (inner ℝ x u)) =
              (fun u : Space d => ψ (ε⁻¹ • u) * ePhase (inner ℝ (ε • x) (ε⁻¹ • u))) := by
            ext u
            congr 2
            rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc,
              mul_inv_cancel₀ (ne_of_gt hε), one_mul]
          rw [hfun, hcomp]
          rfl
        rw [hstep1, hstep2]
        ring
      let Eε : Space d → ℂ := fun x =>
        invFourierTransform (fun ξ => (m₀ ‖ξ‖ - m₀ 1) * ψε ξ) x
      have hm_ψε_int : Integrable (fun ξ : Space d => m₀ ‖ξ‖ * ψε ξ) volume := by
        have hcont : Continuous (fun ξ : Space d => m₀ ‖ξ‖ * ψε ξ) :=
          (hm_cont.comp continuous_norm).mul hψε_cont
        have hcpt : HasCompactSupport (fun ξ : Space d => m₀ ‖ξ‖ * ψε ξ) :=
          hψε_cpt.mul_left
        exact hcont.integrable_of_hasCompactSupport hcpt
      have hE_int_fn : Integrable (fun ξ : Space d => (m₀ ‖ξ‖ - m₀ 1) * ψε ξ) volume := by
        have hcont : Continuous (fun ξ : Space d => (m₀ ‖ξ‖ - m₀ 1) * ψε ξ) :=
          ((hm_cont.comp continuous_norm).sub continuous_const).mul hψε_cont
        have hcpt : HasCompactSupport (fun ξ : Space d => (m₀ ‖ξ‖ - m₀ 1) * ψε ξ) :=
          hψε_cpt.mul_left
        exact hcont.integrable_of_hasCompactSupport hcpt
      have hsplit_x : ∀ x : Space d,
          m₀ 1 * f ε x = radialMultiplierOp m₀ (f ε) x + (-Eε x) := by
        intro x
        have h1 : radialMultiplierOp m₀ (f ε) x =
            invFourierTransform (fun ξ => m₀ ‖ξ‖ * ψε ξ) x := by
          unfold radialMultiplierOp invFourierTransform
          congr 1; ext ξ; dsimp only; rw [hf_ft ε hε ξ]
        have h2 : m₀ 1 * f ε x = invFourierTransform (fun ξ => m₀ 1 * ψε ξ) x := by
          rw [← hinv_ψε x]
          unfold invFourierTransform
          rw [← integral_const_mul]
          congr 1; ext ξ; ring
        have hsub : radialMultiplierOp m₀ (f ε) x - m₀ 1 * f ε x = Eε x := by
          rw [h1, h2]
          dsimp [Eε]
          unfold invFourierTransform
          have h_m1_int : Integrable (fun ξ : Space d => m₀ 1 * ψε ξ * ePhase (inner ℝ x ξ)) volume := by
            refine (hψε_int.const_mul (m₀ 1)).norm.mono' ?_ (Filter.Eventually.of_forall fun ξ => ?_)
            · exact ((continuous_const.mul hψε_cont).mul
                (ePhase_continuous.comp (continuous_const.inner continuous_id))).aestronglyMeasurable
            · rw [norm_mul, ePhase_norm, mul_one]
          have h_m_int : Integrable (fun ξ : Space d => m₀ ‖ξ‖ * ψε ξ * ePhase (inner ℝ x ξ)) volume := by
            refine hm_ψε_int.norm.mono' ?_ (Filter.Eventually.of_forall fun ξ => ?_)
            · exact (((hm_cont.comp continuous_norm).mul hψε_cont).mul
                (ePhase_continuous.comp (continuous_const.inner continuous_id))).aestronglyMeasurable
            · rw [norm_mul, ePhase_norm, mul_one]
          rw [← integral_sub h_m_int h_m1_int]
          congr 1; ext ξ; ring
        calc
          m₀ 1 * f ε x = radialMultiplierOp m₀ (f ε) x - (radialMultiplierOp m₀ (f ε) x - m₀ 1 * f ε x) := by ring
          _ = radialMultiplierOp m₀ (f ε) x + (-Eε x) := by rw [hsub, sub_eq_add_neg]
      have hE_pt : ∀ x : Space d, ‖Eε x‖ ≤ δ * ε ^ d * I₁ := by
        intro x
        have hpt_ξ : ∀ ξ : Space d,
            ‖(m₀ ‖ξ‖ - m₀ 1) * ψε ξ * ePhase (inner ℝ x ξ)‖ ≤ δ * ‖ψε ξ‖ := by
          intro ξ
          rw [norm_mul, ePhase_norm, mul_one, norm_mul]
          by_cases h0 : ψε ξ = 0
          · simp [h0]
          · have hlt : ‖ξ - e1 d hd‖ < ε := hψε_supp ξ h0
            have hdist : dist ‖ξ‖ (1 : ℝ) < ε := by
              rw [Real.dist_eq, ← norm_e1 d hd]
              exact lt_of_le_of_lt (abs_norm_sub_norm_le ξ (e1 d hd)) hlt
            have hm_le : ‖m₀ ‖ξ‖ - m₀ 1‖ ≤ δ := by
              have := hm_close hdist
              rw [dist_eq_norm] at this
              exact le_of_lt this
            exact mul_le_mul_of_nonneg_right hm_le (norm_nonneg _)
        have hI_ψε : (∫ ξ : Space d, ‖ψε ξ‖) = ε ^ d * I₁ := by
          have hshift : (∫ ξ : Space d, ‖ψε ξ‖) = ∫ u : Space d, ‖ψ (ε⁻¹ • u)‖ := by
            rw [← integral_add_left_eq_self (μ := volume) (fun ξ : Space d => ‖ψε ξ‖) (e1 d hd)]
            congr 1; ext u; dsimp [ψε]; rw [add_sub_cancel_left]
          rw [hshift]
          have hcomp := integral_comp_smul_space_real d (inv_pos.mpr hε)
            (fun w : Space d => ‖ψ w‖) hψ_cont.norm.measurable
          rw [inv_inv] at hcomp
          exact hcomp
        have hE_norm_int : Integrable (fun ξ : Space d => ‖(m₀ ‖ξ‖ - m₀ 1) * ψε ξ * ePhase (inner ℝ x ξ)‖) volume := by
          refine (hE_int_fn.norm).mono' ?_ (Filter.Eventually.of_forall fun ξ => ?_)
          · exact (((((hm_cont.comp continuous_norm).sub continuous_const).mul hψε_cont).mul
              (ePhase_continuous.comp (continuous_const.inner continuous_id))).norm).aestronglyMeasurable
          · rw [norm_norm, norm_mul, ePhase_norm, mul_one]
        calc
          ‖Eε x‖ ≤ ∫ ξ : Space d, ‖(m₀ ‖ξ‖ - m₀ 1) * ψε ξ * ePhase (inner ℝ x ξ)‖ :=
            norm_integral_le_integral_norm _
          _ ≤ ∫ ξ : Space d, δ * ‖ψε ξ‖ := integral_mono hE_norm_int (hψε_int.norm.const_mul δ) hpt_ξ
          _ = δ * ∫ ξ : Space d, ‖ψε ξ‖ := integral_const_mul δ _
          _ = δ * ε ^ d * I₁ := by rw [hI_ψε]; ring
      have hE_ball :
          (∫⁻ x in B, (ENNReal.ofReal ‖Eε x‖) ^ p) ^ (1 / p) ≤
            ENNReal.ofReal sε * ENNReal.ofReal (δ * I₁ * R₀ ^ ((d : ℝ) / p) * V₀ ^ (1 / p)) := by
        have hvol_B : volume B = ENNReal.ofReal ((R₀ / ε) ^ d * V₀) :=
          hball_vol (R₀ / ε) (div_pos hR₀ hε)
        have hlint_E :
            (∫⁻ x in B, (ENNReal.ofReal ‖Eε x‖) ^ p) ≤
              (ENNReal.ofReal (δ * ε ^ d * I₁)) ^ p * ENNReal.ofReal ((R₀ / ε) ^ d * V₀) := by
          calc
            (∫⁻ x in B, (ENNReal.ofReal ‖Eε x‖) ^ p)
                ≤ ∫⁻ _ in B, (ENNReal.ofReal (δ * ε ^ d * I₁)) ^ p :=
                  lintegral_mono fun x => ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (hE_pt x)) (le_of_lt hp0)
            _ = (ENNReal.ofReal (δ * ε ^ d * I₁)) ^ p * volume B := by
                  rw [lintegral_const, Measure.restrict_apply_univ]
            _ = (ENNReal.ofReal (δ * ε ^ d * I₁)) ^ p * ENNReal.ofReal ((R₀ / ε) ^ d * V₀) := by
                  rw [hvol_B]
        calc
          (∫⁻ x in B, (ENNReal.ofReal ‖Eε x‖) ^ p) ^ (1 / p)
              ≤ ((ENNReal.ofReal (δ * ε ^ d * I₁)) ^ p * ENNReal.ofReal ((R₀ / ε) ^ d * V₀)) ^ (1 / p) :=
                ENNReal.rpow_le_rpow hlint_E (by positivity)
          _ = ENNReal.ofReal (δ * ε ^ d * I₁) *
                ENNReal.ofReal (((R₀ / ε) ^ d * V₀) ^ (1 / p)) := by
                rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
                  mul_one_div_cancel (ne_of_gt hp0), ENNReal.rpow_one,
                  ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]
          _ = ENNReal.ofReal ((δ * ε ^ d * I₁) * ((R₀ / ε) ^ d * V₀) ^ (1 / p)) :=
                (ENNReal.ofReal_mul (by positivity)).symm
          _ = ENNReal.ofReal (sε * (δ * I₁ * R₀ ^ ((d : ℝ) / p) * V₀ ^ (1 / p))) := by
                congr 1
                rw [Real.mul_rpow (by positivity) hV₀_nn, div_pow,
                  Real.div_rpow (by positivity) (by positivity),
                  ← Real.rpow_natCast R₀ d, ← Real.rpow_natCast ε d,
                  ← Real.rpow_mul (le_of_lt hR₀), ← Real.rpow_mul (le_of_lt hε)]
                have hR₀_exp : (d : ℝ) * (1 / p) = (d : ℝ) / p := by ring
                rw [hR₀_exp]
                have hε_comb : ε ^ (d : ℝ) / ε ^ ((d : ℝ) / p) = sε := by
                  dsimp [sε]
                  rw [← Real.rpow_sub hε]
                calc
                  δ * ε ^ (d : ℝ) * I₁ * (R₀ ^ ((d : ℝ) / p) / ε ^ ((d : ℝ) / p) * V₀ ^ (1 / p))
                      = (ε ^ (d : ℝ) / ε ^ ((d : ℝ) / p)) * (δ * I₁ * R₀ ^ ((d : ℝ) / p) * V₀ ^ (1 / p)) := by ring
                  _ = sε * (δ * I₁ * R₀ ^ ((d : ℝ) / p) * V₀ ^ (1 / p)) := by rw [hε_comb]
          _ = ENNReal.ofReal sε * ENNReal.ofReal (δ * I₁ * R₀ ^ ((d : ℝ) / p) * V₀ ^ (1 / p)) :=
                ENNReal.ofReal_mul (le_of_lt hsε_pos)
      have hTm_cont : Continuous (radialMultiplierOp m₀ (f ε)) := by
        have heq : radialMultiplierOp m₀ (f ε) =
            invFourierTransform (fun ξ => m₀ ‖ξ‖ * ψε ξ) := by
          ext x; unfold radialMultiplierOp invFourierTransform; congr 1; ext ξ; dsimp only; rw [hf_ft ε hε ξ]
        rw [heq]
        exact invFourierTransform_continuous_of_integrable d _ hm_ψε_int
      have hE_cont : Continuous Eε := invFourierTransform_continuous_of_integrable d _ hE_int_fn
      have htri_ball :
          ENNReal.ofReal ‖m₀ 1‖ * (ENNReal.ofReal sε * A_R) ≤
            radialMultiplierLpOpNorm d m₀ p * (ENNReal.ofReal sε * A) +
            ENNReal.ofReal sε * ENNReal.ofReal (δ * I₁ * R₀ ^ ((d : ℝ) / p) * V₀ ^ (1 / p)) := by
        have hlhs :
            ENNReal.ofReal ‖m₀ 1‖ * (ENNReal.ofReal sε * A_R) =
              (∫⁻ x in B, (ENNReal.ofReal ‖m₀ 1 * f ε x‖) ^ p) ^ (1 / p) := by
          rw [← hfε_ball]
          have hpw : ∀ x : Space d,
              (ENNReal.ofReal ‖m₀ 1 * f ε x‖) ^ p =
                (ENNReal.ofReal ‖m₀ 1‖) ^ p * (ENNReal.ofReal ‖f ε x‖) ^ p := by
            intro x
            rw [norm_mul, ENNReal.ofReal_mul (norm_nonneg _),
              ENNReal.mul_rpow_of_nonneg _ _ (le_of_lt hp0)]
          rw [lintegral_congr hpw]
          have hfε_pow_meas : Measurable (fun x : Space d => (ENNReal.ofReal ‖f ε x‖) ^ p) :=
            (ENNReal.measurable_ofReal.comp (f ε).continuous.measurable.norm).pow_const p
          rw [lintegral_const_mul _ hfε_pow_meas,
            ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
            mul_one_div_cancel (ne_of_gt hp0), ENNReal.rpow_one]
        have hmink :
            (∫⁻ x in B, (ENNReal.ofReal ‖m₀ 1 * f ε x‖) ^ p) ^ (1 / p) ≤
              (∫⁻ x in B, (ENNReal.ofReal ‖radialMultiplierOp m₀ (f ε) x‖) ^ p) ^ (1 / p) +
              (∫⁻ x in B, (ENNReal.ofReal ‖Eε x‖) ^ p) ^ (1 / p) := by
          have hpw : ∀ x : Space d,
              (ENNReal.ofReal ‖m₀ 1 * f ε x‖) ^ p ≤
                (ENNReal.ofReal ‖radialMultiplierOp m₀ (f ε) x‖ + ENNReal.ofReal ‖Eε x‖) ^ p := by
            intro x
            apply ENNReal.rpow_le_rpow _ (le_of_lt hp0)
            rw [← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
            apply ENNReal.ofReal_le_ofReal
            rw [hsplit_x x]
            simpa [norm_neg] using norm_add_le (radialMultiplierOp m₀ (f ε) x) (-Eε x)
          calc
            (∫⁻ x in B, (ENNReal.ofReal ‖m₀ 1 * f ε x‖) ^ p) ^ (1 / p)
                ≤ (∫⁻ x in B, (ENNReal.ofReal ‖radialMultiplierOp m₀ (f ε) x‖ +
                    ENNReal.ofReal ‖Eε x‖) ^ p) ^ (1 / p) :=
                  ENNReal.rpow_le_rpow (lintegral_mono hpw) (by positivity)
            _ ≤ (∫⁻ x in B, (ENNReal.ofReal ‖radialMultiplierOp m₀ (f ε) x‖) ^ p) ^ (1 / p) +
                (∫⁻ x in B, (ENNReal.ofReal ‖Eε x‖) ^ p) ^ (1 / p) :=
                  lintegral_rpow_add_le_minkowski (volume.restrict B) hp
                    (ENNReal.measurable_ofReal.comp hTm_cont.measurable.norm)
                    (ENNReal.measurable_ofReal.comp hE_cont.measurable.norm)
        have hB_le_full :
            (∫⁻ x in B, (ENNReal.ofReal ‖radialMultiplierOp m₀ (f ε) x‖) ^ p) ^ (1 / p) ≤
              eLpNorm (radialMultiplierOp m₀ (f ε)) (ENNReal.ofReal p) volume := by
          rw [eLpNorm_eq_lintegral_ofReal d hp0 volume _ hTm_cont.aestronglyMeasurable]
          exact ENNReal.rpow_le_rpow (lintegral_mono' Measure.restrict_le_self le_rfl) (by positivity)
        rw [hlhs]
        exact le_trans hmink (add_le_add (le_trans hB_le_full hquot_le) hE_ball)
      have hfactor :
          ENNReal.ofReal sε * (ENNReal.ofReal ‖m₀ 1‖ * A_R) ≤
            ENNReal.ofReal sε * (radialMultiplierLpOpNorm d m₀ p * A +
              ENNReal.ofReal (δ * I₁ * R₀ ^ ((d : ℝ) / p) * V₀ ^ (1 / p))) := by
        calc
          ENNReal.ofReal sε * (ENNReal.ofReal ‖m₀ 1‖ * A_R)
              = ENNReal.ofReal ‖m₀ 1‖ * (ENNReal.ofReal sε * A_R) := by ring
          _ ≤ radialMultiplierLpOpNorm d m₀ p * (ENNReal.ofReal sε * A) +
              ENNReal.ofReal sε * ENNReal.ofReal (δ * I₁ * R₀ ^ ((d : ℝ) / p) * V₀ ^ (1 / p)) := htri_ball
          _ = ENNReal.ofReal sε * (radialMultiplierLpOpNorm d m₀ p * A +
              ENNReal.ofReal (δ * I₁ * R₀ ^ ((d : ℝ) / p) * V₀ ^ (1 / p))) := by ring
      exact ennreal_le_of_mul_le_mul_left (ENNReal.ofReal_pos.mpr hsε_pos).ne' ENNReal.ofReal_ne_top hfactor
    have hreal :
        (ENNReal.ofReal ‖m₀ 1‖ * A_R).toReal ≤ (radialMultiplierLpOpNorm d m₀ p * A).toReal := by
      apply le_of_forall_pos_le_add
      intro η hη
      set M_R : ℝ := I₁ * R₀ ^ ((d : ℝ) / p) * V₀ ^ (1 / p) + 1
      have hMR_pos : 0 < M_R := by dsimp [M_R]; positivity
      have h1 := hδ_bound (η / M_R) (div_pos hη hMR_pos)
      have hrhs_ne :
          radialMultiplierLpOpNorm d m₀ p * A +
            ENNReal.ofReal ((η / M_R) * I₁ * R₀ ^ ((d : ℝ) / p) * V₀ ^ (1 / p)) ≠ ⊤ :=
        ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top htop hA_lt.ne, ENNReal.ofReal_ne_top⟩
      have h2 := ENNReal.toReal_mono hrhs_ne h1
      rw [ENNReal.toReal_add (ENNReal.mul_ne_top htop hA_lt.ne) ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal (by positivity)] at h2
      have hsmall : (η / M_R) * I₁ * R₀ ^ ((d : ℝ) / p) * V₀ ^ (1 / p) ≤ η := by
        have hle : I₁ * R₀ ^ ((d : ℝ) / p) * V₀ ^ (1 / p) ≤ M_R := by dsimp [M_R]; linarith
        calc
          (η / M_R) * I₁ * R₀ ^ ((d : ℝ) / p) * V₀ ^ (1 / p)
              = (η / M_R) * (I₁ * R₀ ^ ((d : ℝ) / p) * V₀ ^ (1 / p)) := by ring
          _ ≤ (η / M_R) * M_R := mul_le_mul_of_nonneg_left hle (le_of_lt (div_pos hη hMR_pos))
          _ = η := div_mul_cancel₀ η (ne_of_gt hMR_pos)
      linarith
    have hlhs_ne : ENNReal.ofReal ‖m₀ 1‖ * A_R ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hAR_lt.ne
    have hrhs_ne : radialMultiplierLpOpNorm d m₀ p * A ≠ ⊤ := ENNReal.mul_ne_top htop hA_lt.ne
    exact (ENNReal.toReal_le_toReal hlhs_ne hrhs_ne).mp hreal
  -- Pass R₀ = (n + 1 : ℝ) → ∞ by monotone convergence
  let F : Space d → ℝ≥0∞ := fun y => (ENNReal.ofReal ‖ψh y‖) ^ p
  have hF_meas : Measurable F := (ENNReal.measurable_ofReal.comp hψ_hat_cont.measurable.norm).pow_const p
  let s : ℕ → Set (Space d) := fun n => Metric.ball (0 : Space d) ((n + 1 : ℕ) : ℝ)
  have hs_mono : Monotone s := fun m n hmn =>
    Metric.ball_subset_ball (by exact_mod_cast Nat.add_le_add_right hmn 1)
  have hsup_ind : ∀ y : Space d, (⨆ n : ℕ, (s n).indicator F y) = F y := by
    intro y
    refine le_antisymm (iSup_le fun n => Set.indicator_le_self (s n) F y) ?_
    set n : ℕ := Nat.floor ‖y‖
    have hy_mem : y ∈ s n := by
      dsimp [s]
      rw [Metric.mem_ball, dist_zero_right]
      push_cast
      exact Nat.lt_floor_add_one ‖y‖
    calc
      F y = (s n).indicator F y := (Set.indicator_of_mem hy_mem F).symm
      _ ≤ ⨆ k : ℕ, (s k).indicator F y := le_iSup (fun k => (s k).indicator F y) n
  have hmon_conv : (⨆ n : ℕ, ∫⁻ y in s n, F y) = ∫⁻ y : Space d, F y := by
    have h1 : ∀ n : ℕ, (∫⁻ y in s n, F y) = ∫⁻ y : Space d, (s n).indicator F y := fun n =>
      (lintegral_indicator Metric.isOpen_ball.measurableSet F).symm
    simp_rw [h1]
    have hmono_ind : Monotone (fun n => (s n).indicator F) := by
      intro m n hmn y
      dsimp only
      by_cases hy : y ∈ s m
      · rw [Set.indicator_of_mem hy, Set.indicator_of_mem (hs_mono hmn hy)]
      · rw [Set.indicator_of_notMem hy]
        exact zero_le
    rw [← lintegral_iSup (fun n => hF_meas.indicator Metric.isOpen_ball.measurableSet) hmono_ind]
    exact lintegral_congr hsup_ind
  have hAp_eq : A ^ p = ∫⁻ y : Space d, F y := by
    dsimp [A, F]
    rw [eLpNorm_eq_lintegral_ofReal d hp0 volume ψh hψ_hat_cont.aestronglyMeasurable,
      ← ENNReal.rpow_mul, one_div_mul_cancel (ne_of_gt hp0), ENNReal.rpow_one]
  have hpow_le : (ENNReal.ofReal ‖m₀ 1‖) ^ p * (∫⁻ y : Space d, F y) ≤
      (radialMultiplierLpOpNorm d m₀ p) ^ p * (∫⁻ y : Space d, F y) := by
    conv_lhs => rw [← hmon_conv, ENNReal.mul_iSup]
    refine iSup_le fun n => ?_
    have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hstep := hball_step ((n + 1 : ℕ) : ℝ) hn_pos
    have hpow := ENNReal.rpow_le_rpow hstep (le_of_lt hp0)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (le_of_lt hp0),
      ENNReal.mul_rpow_of_nonneg _ _ (le_of_lt hp0),
      ← ENNReal.rpow_mul, one_div_mul_cancel (ne_of_gt hp0), ENNReal.rpow_one, hAp_eq] at hpow
    exact hpow
  have hInt_ne0 : (∫⁻ y : Space d, F y) ≠ 0 := by
    rw [← hAp_eq]
    intro h0
    rw [ENNReal.rpow_eq_zero_iff] at h0
    rcases h0 with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact hA_pos.ne' h1
    · exact absurd h2 (not_lt.mpr (le_of_lt hp0))
  have hInt_netop : (∫⁻ y : Space d, F y) ≠ ⊤ := by
    rw [← hAp_eq]
    exact ENNReal.rpow_ne_top_of_nonneg (le_of_lt hp0) hA_lt.ne
  have hp_cancel : (ENNReal.ofReal ‖m₀ 1‖) ^ p ≤ (radialMultiplierLpOpNorm d m₀ p) ^ p :=
    ennreal_le_of_mul_le_mul_right hInt_ne0 hInt_netop hpow_le
  have hroot := ENNReal.rpow_le_rpow hp_cancel (le_of_lt (one_div_pos.mpr hp0))
  rwa [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, mul_one_div_cancel (ne_of_gt hp0),
    ENNReal.rpow_one, ENNReal.rpow_one] at hroot

private lemma exists_dyadic_shell (x : ℝ) (hx : 1 ≤ x) :
    ∃ k : ℕ, (2 : ℝ) ^ k ≤ x ∧ x < (2 : ℝ) ^ (k + 1) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogx : 0 ≤ Real.log x := Real.log_nonneg hx
  set k : ℕ := Nat.floor (Real.log x / Real.log 2)
  have hk_le : (k : ℝ) ≤ Real.log x / Real.log 2 :=
    Nat.floor_le (div_nonneg hlogx (le_of_lt hlog2))
  have hk_lt : Real.log x / Real.log 2 < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  have h1 : (k : ℝ) * Real.log 2 ≤ Real.log x := (le_div_iff₀ hlog2).mp hk_le
  have h2 : Real.log x < ((k : ℝ) + 1) * Real.log 2 := (div_lt_iff₀ hlog2).mp hk_lt
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx
  refine ⟨k, ?_, ?_⟩
  · have hexp := Real.exp_le_exp.mpr h1
    rw [Real.exp_log hx_pos] at hexp
    have heq : Real.exp ((k : ℝ) * Real.log 2) = (2 : ℝ) ^ k := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
    rwa [heq] at hexp
  · have hexp := Real.exp_lt_exp.mpr h2
    rw [Real.exp_log hx_pos] at hexp
    have heq : Real.exp (((k : ℝ) + 1) * Real.log 2) = (2 : ℝ) ^ (k + 1) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
      push_cast
      rfl
    rwa [heq] at hexp

private lemma lintegral_sum_range {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f : ℕ → α → ℝ≥0∞) (hf : ∀ k : ℕ, Measurable (f k)) (n : ℕ) :
    (∫⁻ x, ∑ k ∈ Finset.range n, f k x ∂μ) = ∑ k ∈ Finset.range n, ∫⁻ x, f k x ∂μ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hswap : (fun x => ∑ k ∈ Finset.range (n + 1), f k x) =
        (fun x => f n x + ∑ k ∈ Finset.range n, f k x) := by
      ext x
      rw [Finset.sum_range_succ, add_comm]
    rw [hswap, lintegral_add_left (hf n), ih, Finset.sum_range_succ, add_comm]

private lemma ePhase_eq_cos_add_sin_mul_I (t : ℝ) :
    ePhase t = ((Real.cos (2 * Real.pi * t) : ℝ) : ℂ) +
      ((Real.sin (2 * Real.pi * t) : ℝ) : ℂ) * Complex.I := by
  unfold ePhase
  have h : (2 : ℂ) * ↑Real.pi * Complex.I * ↑t = ↑(2 * Real.pi * t) * Complex.I := by
    push_cast; ring
  rw [h, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

private lemma hasDerivAt_ePhase_mul (c x : ℝ) :
    HasDerivAt (fun t : ℝ => ePhase (c * t))
      ((2 * (Real.pi : ℂ) * Complex.I * (c : ℂ)) * ePhase (c * x)) x := by
  have hlin : HasDerivAt (fun t : ℝ => 2 * Real.pi * (c * t)) (2 * Real.pi * c) x := by
    simpa [mul_assoc, mul_one] using
      ((hasDerivAt_id x).const_mul c).const_mul (2 * Real.pi)
  have hcos : HasDerivAt (fun t : ℝ => ((Real.cos (2 * Real.pi * (c * t)) : ℝ) : ℂ))
      ((-Real.sin (2 * Real.pi * (c * x)) * (2 * Real.pi * c) : ℝ) : ℂ) x := by
    simpa [Function.comp_def, Complex.ofRealCLM_apply] using
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x ((Real.hasDerivAt_cos _).comp x hlin)
  have hsin : HasDerivAt (fun t : ℝ => ((Real.sin (2 * Real.pi * (c * t)) : ℝ) : ℂ))
      ((Real.cos (2 * Real.pi * (c * x)) * (2 * Real.pi * c) : ℝ) : ℂ) x := by
    simpa [Function.comp_def, Complex.ofRealCLM_apply] using
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x ((Real.hasDerivAt_sin _).comp x hlin)
  have hcomb := hcos.add (hsin.mul_const Complex.I)
  have hfun : (fun t : ℝ => ePhase (c * t)) =
      (fun t : ℝ => ((Real.cos (2 * Real.pi * (c * t)) : ℝ) : ℂ) +
        ((Real.sin (2 * Real.pi * (c * t)) : ℝ) : ℂ) * Complex.I) := by
    ext t
    exact ePhase_eq_cos_add_sin_mul_I (c * t)
  rw [hfun]
  convert hcomb using 1
  rw [ePhase_eq_cos_add_sin_mul_I (c * x)]
  push_cast
  ring_nf
  simp only [Complex.I_sq]
  ring

private lemma sphereMeasure_integral_radialKernelH (d : ℕ) (R r : ℝ) (hr : 0 < r)
    (ξ : Space d) :
    (∫ x : Space d, radialKernelH d R x * ePhase (-inner ℝ x ξ) ∂(sphereMeasure d r)) =
      if 1 ≤ r ∧ r ≤ R then
        (((r ^ (-(((d : ℝ) + 1) / 2)) : ℝ) : ℂ) * ePhase (-r)) *
          (∫ x : Space d, ePhase (-inner ℝ x ξ) ∂(sphereMeasure d r))
      else 0 := by
  unfold sphereMeasure
  let φ : Metric.sphere (0 : Space d) 1 → Space d := fun u => r • (u : Space d)
  have hφ_cont : Continuous φ := (continuous_const_smul r).comp continuous_subtype_val
  have hφ_meas : AEMeasurable φ (volume : Measure (Space d)).toSphere :=
    hφ_cont.measurable.aemeasurable
  have hf_meas : AEStronglyMeasurable
      (fun x : Space d => radialKernelH d R x * ePhase (-inner ℝ x ξ))
      (Measure.map φ (volume : Measure (Space d)).toSphere) :=
    ((radialKernelH_measurable d R).mul
      (ePhase_continuous.comp (continuous_id.inner continuous_const).neg).measurable).aestronglyMeasurable
  have hg_meas : AEStronglyMeasurable
      (fun x : Space d => ePhase (-inner ℝ x ξ))
      (Measure.map φ (volume : Measure (Space d)).toSphere) :=
    (ePhase_continuous.comp (continuous_id.inner continuous_const).neg).aestronglyMeasurable
  rw [integral_smul_measure, integral_map hφ_meas hf_meas]
  have hnorm_φ : ∀ u : Metric.sphere (0 : Space d) 1, ‖φ u‖ = r := by
    intro u
    dsimp [φ]
    rw [norm_smul, Real.norm_of_nonneg (le_of_lt hr), mem_sphere_zero_iff_norm.mp u.2, mul_one]
  split_ifs with hr_mem
  · rw [integral_smul_measure, integral_map hφ_meas hg_meas]
    have hpt : ∀ u : Metric.sphere (0 : Space d) 1,
        radialKernelH d R (φ u) * ePhase (-inner ℝ (φ u) ξ) =
          (((r ^ (-(((d : ℝ) + 1) / 2)) : ℝ) : ℂ) * ePhase (-r)) *
            ePhase (-inner ℝ (φ u) ξ) := by
      intro u
      simp only [radialKernelH, hnorm_φ u, hr_mem, and_self, ite_true]
    simp_rw [hpt]
    rw [integral_const_mul, Complex.real_smul, Complex.real_smul]
    ring
  · have hpt : ∀ u : Metric.sphere (0 : Space d) 1,
        radialKernelH d R (φ u) * ePhase (-inner ℝ (φ u) ξ) = 0 := by
      intro u
      simp only [radialKernelH, hnorm_φ u, hr_mem, ite_false, zero_mul]
    simp_rw [hpt]
    simp

private lemma invFourierTransform_mul_fourierTransform_H (d : ℕ) (R : ℝ)
    (Φ : Space d → ℂ) (hΦ : Integrable Φ volume) (x : Space d) :
    invFourierTransform (fun ξ => Φ ξ * fourierTransform (radialKernelH d R) ξ) x =
      ∫ y : Space d, radialKernelH d R y * invFourierTransform Φ (x - y) := by
  have hH : Integrable (radialKernelH d R) volume := radialKernelH_integrable d R
  have hprod : Integrable
      (Function.uncurry fun ξ y : Space d =>
        Φ ξ * radialKernelH d R y * ePhase (inner ℝ (x - y) ξ))
      (volume.prod volume) := by
    refine (hΦ.norm.mul_prod hH.norm).mono' ?_ (Filter.Eventually.of_forall fun z => ?_)
    · have h1 : AEStronglyMeasurable (fun z : Space d × Space d => Φ z.1) (volume.prod volume) :=
        hΦ.aestronglyMeasurable.comp_fst
      have h2 : AEStronglyMeasurable (fun z : Space d × Space d => radialKernelH d R z.2)
          (volume.prod volume) :=
        (radialKernelH_measurable d R).aestronglyMeasurable.comp_snd
      have h3 : AEStronglyMeasurable
          (fun z : Space d × Space d => ePhase (inner ℝ (x - z.2) z.1))
          (volume.prod volume) :=
        (ePhase_continuous.comp
          ((continuous_const.sub continuous_snd).inner continuous_fst)).aestronglyMeasurable
      exact (h1.mul h2).mul h3
    · simp only [Function.uncurry, norm_mul, ePhase_norm, mul_one, le_refl]
  have hstep1 :
      invFourierTransform (fun ξ => Φ ξ * fourierTransform (radialKernelH d R) ξ) x =
        ∫ ξ : Space d, ∫ y : Space d, Φ ξ * radialKernelH d R y * ePhase (inner ℝ (x - y) ξ) := by
    unfold invFourierTransform fourierTransform
    congr 1
    ext ξ
    rw [mul_comm (Φ ξ * _) (ePhase (inner ℝ x ξ)), ← mul_assoc, ← integral_const_mul]
    congr 1
    ext y
    have hph : ePhase (inner ℝ x ξ) * ePhase (-inner ℝ y ξ) = ePhase (inner ℝ (x - y) ξ) := by
      rw [← ePhase_add, inner_sub_left, sub_eq_add_neg]
    calc
      ePhase (inner ℝ x ξ) * Φ ξ * (radialKernelH d R y * ePhase (-inner ℝ y ξ))
          = Φ ξ * radialKernelH d R y * (ePhase (inner ℝ x ξ) * ePhase (-inner ℝ y ξ)) := by ring
      _ = Φ ξ * radialKernelH d R y * ePhase (inner ℝ (x - y) ξ) := by rw [hph]
  rw [hstep1, integral_integral_swap hprod]
  unfold invFourierTransform
  congr 1
  ext y
  rw [← integral_const_mul]
  congr 1
  ext ξ
  ring

private lemma invFourierTransform_mul_fourierTransform (d : ℕ)
    (Φ h : Space d → ℂ) (hΦ : Integrable Φ volume) (hh : Integrable h volume) (x : Space d) :
    invFourierTransform (fun ξ => Φ ξ * fourierTransform h ξ) x =
      ∫ y : Space d, h y * invFourierTransform Φ (x - y) := by
  have hprod : Integrable
      (Function.uncurry fun ξ y : Space d =>
        Φ ξ * h y * ePhase (inner ℝ (x - y) ξ))
      (volume.prod volume) := by
    refine (hΦ.norm.mul_prod hh.norm).mono' ?_ (Filter.Eventually.of_forall fun z => ?_)
    · have h1 : AEStronglyMeasurable (fun z : Space d × Space d => Φ z.1) (volume.prod volume) :=
        hΦ.aestronglyMeasurable.comp_fst
      have h2 : AEStronglyMeasurable (fun z : Space d × Space d => h z.2) (volume.prod volume) :=
        hh.aestronglyMeasurable.comp_snd
      have h3 : AEStronglyMeasurable
          (fun z : Space d × Space d => ePhase (inner ℝ (x - z.2) z.1))
          (volume.prod volume) :=
        (ePhase_continuous.comp
          ((continuous_const.sub continuous_snd).inner continuous_fst)).aestronglyMeasurable
      exact (h1.mul h2).mul h3
    · simp only [Function.uncurry, norm_mul, ePhase_norm, mul_one, le_refl]
  have hstep1 :
      invFourierTransform (fun ξ => Φ ξ * fourierTransform h ξ) x =
        ∫ ξ : Space d, ∫ y : Space d, Φ ξ * h y * ePhase (inner ℝ (x - y) ξ) := by
    unfold invFourierTransform fourierTransform
    congr 1
    ext ξ
    rw [mul_comm (Φ ξ * _) (ePhase (inner ℝ x ξ)), ← mul_assoc, ← integral_const_mul]
    congr 1
    ext y
    have hph : ePhase (inner ℝ x ξ) * ePhase (-inner ℝ y ξ) = ePhase (inner ℝ (x - y) ξ) := by
      rw [← ePhase_add, inner_sub_left, sub_eq_add_neg]
    calc
      ePhase (inner ℝ x ξ) * Φ ξ * (h y * ePhase (-inner ℝ y ξ))
          = Φ ξ * h y * (ePhase (inner ℝ x ξ) * ePhase (-inner ℝ y ξ)) := by ring
      _ = Φ ξ * h y * ePhase (inner ℝ (x - y) ξ) := by rw [hph]
  rw [hstep1, integral_integral_swap hprod]
  unfold invFourierTransform
  congr 1
  ext y
  rw [← integral_const_mul]
  congr 1
  ext ξ
  ring

private lemma invFourierTransform_mul_fourierTransform_continuous (d : ℕ)
    (Φ h : Space d → ℂ) (hΦ : Integrable Φ volume) (hh : Integrable h volume) :
    Continuous (fun x : Space d => ∫ y : Space d, h y * invFourierTransform Φ (x - y)) := by
  have heq : (fun x : Space d => ∫ y : Space d, h y * invFourierTransform Φ (x - y)) =
      invFourierTransform (fun ξ => Φ ξ * fourierTransform h ξ) := by
    ext x
    exact (invFourierTransform_mul_fourierTransform d Φ h hΦ hh x).symm
  rw [heq]
  have hM : ∀ ξ : Space d, ‖fourierTransform h ξ‖ ≤ ∫ y : Space d, ‖h y‖ := by
    intro ξ
    unfold fourierTransform
    calc
      ‖∫ y : Space d, h y * ePhase (-inner ℝ y ξ)‖
          ≤ ∫ y : Space d, ‖h y * ePhase (-inner ℝ y ξ)‖ := norm_integral_le_integral_norm _
      _ = ∫ y : Space d, ‖h y‖ := by
            congr 1; ext y; rw [norm_mul, ePhase_norm, mul_one]
  have hΦh_int : Integrable (fun ξ : Space d => Φ ξ * fourierTransform h ξ) volume := by
    refine (hΦ.norm.const_mul (∫ y : Space d, ‖h y‖)).mono'
      (hΦ.aestronglyMeasurable.mul (fourierTransform_continuous_of_integrable d h hh).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun ξ => ?_)
    rw [norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hM ξ) (norm_nonneg _)
  exact invFourierTransform_continuous_of_integrable d _ hΦh_int

private lemma exists_linearIsometryEquiv_map (d : ℕ) (u v : Space d) (huv : ‖u‖ = ‖v‖) :
    ∃ U : Space d ≃ₗᵢ[ℝ] Space d, U u = v := by
  by_cases heq : u = v
  · exact ⟨LinearIsometryEquiv.refl ℝ (Space d), heq⟩
  · set w : Space d := u - v
    have hw_ne : w ≠ 0 := sub_ne_zero.mpr heq
    have hw_sq_pos : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw_ne)
    have hw_sq_ne : ‖w‖ ^ 2 ≠ 0 := ne_of_gt hw_sq_pos
    let f : Space d → Space d := fun x => x - ((2 * inner ℝ x w) / ‖w‖ ^ 2) • w
    have hf_add : ∀ x y : Space d, f (x + y) = f x + f y := by
      intro x y
      dsimp [f]
      rw [inner_add_left, mul_add, add_div, add_smul]
      abel
    have hf_smul : ∀ (c : ℝ) (x : Space d), f (c • x) = c • f x := by
      intro c x
      change c • x - ((2 * inner ℝ (c • x) w) / ‖w‖ ^ 2) • w =
        c • (x - ((2 * inner ℝ x w) / ‖w‖ ^ 2) • w)
      rw [real_inner_smul_left, smul_sub c x, smul_smul]
      congr 2
      ring
    have hf_inv : ∀ x : Space d, f (f x) = x := by
      intro x
      dsimp [f]
      rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
      have hcoef : (2 * (inner ℝ x w - (2 * inner ℝ x w) / ‖w‖ ^ 2 * ‖w‖ ^ 2)) / ‖w‖ ^ 2 =
          -((2 * inner ℝ x w) / ‖w‖ ^ 2) := by
        field_simp
        ring
      rw [hcoef, neg_smul, sub_neg_eq_add, sub_add_cancel]
    have hf_norm : ∀ x : Space d, ‖f x‖ = ‖x‖ := by
      intro x
      have hsq : ‖f x‖ ^ 2 = ‖x‖ ^ 2 := by
        dsimp [f]
        rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
          real_inner_smul_right]
        field_simp
        ring
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
    let e : Space d ≃ₗ[ℝ] Space d :=
      { toFun := f
        invFun := f
        left_inv := hf_inv
        right_inv := hf_inv
        map_add' := hf_add
        map_smul' := hf_smul }
    let U : Space d ≃ₗᵢ[ℝ] Space d :=
      { toLinearEquiv := e
        norm_map' := hf_norm }
    refine ⟨U, ?_⟩
    change f u = v
    dsimp [f]
    have hinner : 2 * inner ℝ u w = ‖w‖ ^ 2 := by
      have h1 : ‖v‖ ^ 2 = ‖u - w‖ ^ 2 := by
        have : u - w = v := by dsimp [w]; abel
        rw [this]
      rw [norm_sub_sq_real, huv] at h1
      linarith
    rw [hinner, div_self hw_sq_ne, one_smul]
    dsimp [w]
    abel

private lemma fourierTransform_radialKernelH_radial (d : ℕ) (hd : 3 ≤ d) (R : ℝ)
    (ξ : Space d) :
    fourierTransform (radialKernelH d R) (‖ξ‖ • e1 d hd) =
      fourierTransform (radialKernelH d R) ξ := by
  have hnorm : ‖‖ξ‖ • e1 d hd‖ = ‖ξ‖ := by
    rw [norm_smul, Real.norm_of_nonneg (norm_nonneg ξ), norm_e1, mul_one]
  obtain ⟨U, hU⟩ := exists_linearIsometryEquiv_map d (‖ξ‖ • e1 d hd) ξ hnorm
  have hmp : MeasurePreserving U.toHomeomorph volume volume :=
    LinearIsometryEquiv.measurePreserving U
  unfold fourierTransform
  conv_rhs => rw [← hU]
  rw [← hmp.integral_comp U.toHomeomorph.measurableEmbedding
    (fun y : Space d => radialKernelH d R y * ePhase (-inner ℝ y (U (‖ξ‖ • e1 d hd))))]
  congr 1
  ext x
  have hnorm_Ux : ‖U.toHomeomorph x‖ = ‖x‖ := U.norm_map x
  have hinner_Ux : inner ℝ (U.toHomeomorph x) (U (‖ξ‖ • e1 d hd)) =
      inner ℝ x (‖ξ‖ • e1 d hd) := by
    change inner ℝ (U x) (U (‖ξ‖ • e1 d hd)) = inner ℝ x (‖ξ‖ • e1 d hd)
    have h1 := norm_add_sq_real (U x) (U (‖ξ‖ • e1 d hd))
    have h2 := norm_add_sq_real x (‖ξ‖ • e1 d hd)
    rw [← map_add, U.norm_map, U.norm_map, U.norm_map] at h1
    linarith
  simp only [radialKernelH, hnorm_Ux, hinner_Ux]

private lemma radialKernelH_lintegral_rpow_le (d : ℕ) (hd : 3 ≤ d) :
    ∃ C_H : ℝ, 0 ≤ C_H ∧ ∀ R : ℝ, 2 ≤ R →
      (∫⁻ x : Space d, (ENNReal.ofReal ‖radialKernelH d R x‖) ^ pCrit d) ≤
        ENNReal.ofReal (C_H * Real.log R) := by
  have hvol_lt : volume (Metric.ball (0 : Space d) 1) < ⊤ :=
    lt_of_le_of_lt (measure_mono Metric.ball_subset_closedBall)
      (isCompact_closedBall (0 : Space d) 1).measure_lt_top
  set V₀ : ℝ := (volume (Metric.ball (0 : Space d) 1)).toReal
  have hV₀_nn : 0 ≤ V₀ := ENNReal.toReal_nonneg
  have hV₀_eq : ENNReal.ofReal V₀ = volume (Metric.ball (0 : Space d) 1) :=
    ENNReal.ofReal_toReal (ne_of_lt hvol_lt)
  have hball_vol : ∀ r : ℝ, 0 < r →
      volume (Metric.ball (0 : Space d) r) = ENNReal.ofReal (r ^ d * V₀) := by
    intro r hr
    have hfin : Module.finrank ℝ (Space d) = d := by simp
    rw [Measure.addHaar_ball_of_pos volume (0 : Space d) hr, hfin, ← hV₀_eq,
      ← ENNReal.ofReal_mul (pow_nonneg (le_of_lt hr) d)]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpc_pos : 0 < pCrit d := pCrit_pos d hd
  set C_H : ℝ := (2 / Real.log 2) * ((2 : ℝ) ^ d * V₀)
  have hCH_nn : 0 ≤ C_H := by dsimp [C_H]; positivity
  refine ⟨C_H, hCH_nn, fun R hR => ?_⟩
  have hlogR_ge : Real.log 2 ≤ Real.log R := Real.log_le_log (by norm_num) hR
  set N : ℕ := Nat.floor (Real.log R / Real.log 2) + 1
  have hN_gt : R < (2 : ℝ) ^ N := by
    have hlt : Real.log R / Real.log 2 < (N : ℝ) := by
      dsimp [N]
      push_cast
      exact Nat.lt_floor_add_one _
    have hlt2 : Real.log R < (N : ℝ) * Real.log 2 := (div_lt_iff₀ hlog2).mp hlt
    have hexp := Real.exp_lt_exp.mpr hlt2
    rw [Real.exp_log (by linarith)] at hexp
    have heq : Real.exp ((N : ℝ) * Real.log 2) = (2 : ℝ) ^ N := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
    rwa [heq] at hexp
  let f : ℕ → Space d → ℝ≥0∞ := fun k x =>
    (Metric.ball (0 : Space d) ((2 : ℝ) ^ (k + 1))).indicator
      (fun _ => ENNReal.ofReal ((((2 : ℝ) ^ k) ^ d)⁻¹)) x
  have hf_meas : ∀ k : ℕ, Measurable (f k) := fun k =>
    measurable_const.indicator Metric.isOpen_ball.measurableSet
  have hf_int : ∀ k : ℕ, ∫⁻ x : Space d, f k x = ENNReal.ofReal ((2 : ℝ) ^ d * V₀) := by
    intro k
    dsimp [f]
    rw [lintegral_indicator Metric.isOpen_ball.measurableSet, lintegral_const,
      Measure.restrict_apply_univ, hball_vol _ (by positivity)]
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have h2kd : ((2 : ℝ) ^ k) ^ d ≠ 0 := by positivity
    rw [pow_succ, mul_pow]
    field_simp <;> ring
  have hpw : ∀ x : Space d,
      (ENNReal.ofReal ‖radialKernelH d R x‖) ^ pCrit d ≤ ∑ k ∈ Finset.range N, f k x := by
    intro x
    by_cases hx : 1 ≤ ‖x‖ ∧ ‖x‖ ≤ R
    · have hx_pos : 0 < ‖x‖ := lt_of_lt_of_le zero_lt_one hx.1
      have hnormH : ‖radialKernelH d R x‖ = ‖x‖ ^ (-(((d : ℝ) + 1) / 2)) := by
        unfold radialKernelH
        rw [if_pos hx, norm_mul, ePhase_norm, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (Real.rpow_nonneg (le_of_lt hx_pos) _)]
      have hpow_eq : (‖x‖ ^ (-(((d : ℝ) + 1) / 2))) ^ pCrit d = (‖x‖ ^ d)⁻¹ := by
        rw [← Real.rpow_mul (le_of_lt hx_pos)]
        have hexp : -(((d : ℝ) + 1) / 2) * pCrit d = -(d : ℝ) := by
          have hdp := div_pCrit d hd
          have hpc_ne : pCrit d ≠ 0 := ne_of_gt hpc_pos
          calc
            -(((d : ℝ) + 1) / 2) * pCrit d = -((d : ℝ) / pCrit d) * pCrit d := by rw [← hdp]
            _ = -(d : ℝ) := by field_simp <;> ring
        rw [hexp, Real.rpow_neg (le_of_lt hx_pos), Real.rpow_natCast]
      obtain ⟨k, hk_lo, hk_hi⟩ := exists_dyadic_shell ‖x‖ hx.1
      have hkN : k < N := by
        by_contra hge
        push_neg at hge
        have hpow : (2 : ℝ) ^ N ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hge
        linarith
      have hmem : x ∈ Metric.ball (0 : Space d) ((2 : ℝ) ^ (k + 1)) := by
        rw [Metric.mem_ball, dist_zero_right]
        exact hk_hi
      have hle_inv : (‖x‖ ^ d)⁻¹ ≤ (((2 : ℝ) ^ k) ^ d)⁻¹ :=
        inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) hk_lo d)
      have hfk : (ENNReal.ofReal ‖radialKernelH d R x‖) ^ pCrit d ≤ f k x := by
        rw [ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (le_of_lt hpc_pos), hnormH, hpow_eq]
        dsimp [f]
        rw [Set.indicator_of_mem hmem]
        exact ENNReal.ofReal_le_ofReal hle_inv
      let fx : ℕ → ℝ≥0∞ := fun j => f j x
      have hsum_le : fx k ≤ ∑ j ∈ Finset.range N, fx j :=
        Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_range.mpr hkN)
      exact le_trans hfk hsum_le
    · have h0 : radialKernelH d R x = 0 := by simp [radialKernelH, hx]
      rw [h0, norm_zero, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_pos hpc_pos]
      exact zero_le
  have hN_le : (N : ℝ) ≤ (2 / Real.log 2) * Real.log R := by
    have h1_le : 1 ≤ Real.log R / Real.log 2 := (one_le_div hlog2).mpr hlogR_ge
    have hfl : (Nat.floor (Real.log R / Real.log 2) : ℝ) ≤ Real.log R / Real.log 2 :=
      Nat.floor_le (div_nonneg (Real.log_nonneg (by linarith)) (le_of_lt hlog2))
    have hN_cast : (N : ℝ) = (Nat.floor (Real.log R / Real.log 2) : ℝ) + 1 := by
      dsimp [N]; push_cast; rfl
    have h2div : (2 / Real.log 2) * Real.log R = 2 * (Real.log R / Real.log 2) := by ring
    linarith
  have hsum_val :
      (∑ _ ∈ Finset.range N, ENNReal.ofReal ((2 : ℝ) ^ d * V₀)) =
        ENNReal.ofReal ((N : ℝ) * ((2 : ℝ) ^ d * V₀)) := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← ENNReal.ofReal_natCast N, ← ENNReal.ofReal_mul (Nat.cast_nonneg N)]
  calc
    (∫⁻ x : Space d, (ENNReal.ofReal ‖radialKernelH d R x‖) ^ pCrit d)
        ≤ ∫⁻ x : Space d, ∑ k ∈ Finset.range N, f k x := lintegral_mono hpw
    _ = ∑ k ∈ Finset.range N, ∫⁻ x : Space d, f k x := lintegral_sum_range f hf_meas N
    _ = ∑ _ ∈ Finset.range N, ENNReal.ofReal ((2 : ℝ) ^ d * V₀) := by simp_rw [hf_int]
    _ = ENNReal.ofReal ((N : ℝ) * ((2 : ℝ) ^ d * V₀)) := hsum_val
    _ ≤ ENNReal.ofReal (C_H * Real.log R) := by
      apply ENNReal.ofReal_le_ofReal
      have hrhs : C_H * Real.log R = ((2 / Real.log 2) * Real.log R) * ((2 : ℝ) ^ d * V₀) := by
        dsimp [C_H]; ring
      rw [hrhs]
      exact mul_le_mul_of_nonneg_right hN_le (by positivity)

private lemma eLpNorm_radialKernelH_le (d : ℕ) (hd : 3 ≤ d) :
    ∃ C_H : ℝ, 0 ≤ C_H ∧ ∀ R : ℝ, 2 ≤ R →
      eLpNorm (radialKernelH d R) (ENNReal.ofReal (pCrit d)) volume ≤
        ENNReal.ofReal (C_H * (Real.log R) ^ (1 / pCrit d)) := by
  obtain ⟨C₀, hC₀, hle⟩ := radialKernelH_lintegral_rpow_le d hd
  have hpc_pos : 0 < pCrit d := pCrit_pos d hd
  refine ⟨C₀ ^ (1 / pCrit d), Real.rpow_nonneg hC₀ _, fun R hR => ?_⟩
  have hlog_nn : 0 ≤ Real.log R := Real.log_nonneg (by linarith)
  rw [eLpNorm_eq_lintegral_ofReal d hpc_pos volume _ (radialKernelH_measurable d R).aestronglyMeasurable]
  calc
    (∫⁻ x : Space d, (ENNReal.ofReal ‖radialKernelH d R x‖) ^ pCrit d) ^ (1 / pCrit d)
        ≤ (ENNReal.ofReal (C₀ * Real.log R)) ^ (1 / pCrit d) :=
          ENNReal.rpow_le_rpow (hle R hR) (by positivity)
    _ = ENNReal.ofReal ((C₀ * Real.log R) ^ (1 / pCrit d)) :=
          ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hC₀ hlog_nn) (by positivity)
    _ = ENNReal.ofReal (C₀ ^ (1 / pCrit d) * (Real.log R) ^ (1 / pCrit d)) := by
          rw [Real.mul_rpow hC₀ hlog_nn]

private lemma integral_polar_sphereMeasure (d : ℕ) (hd : 3 ≤ d) (g : Space d → ℂ)
    (hg : Integrable g volume) (hg_meas : Measurable g) :
    ∫ x : Space d, g x = ∫ r in Ioi (0 : ℝ), ∫ x : Space d, g x ∂(sphereMeasure d r) := by
  haveI : Nontrivial (Space d) := by
    refine ⟨⟨e1 d hd, 0, ?_⟩⟩
    intro h0
    have := norm_e1 d hd
    rw [h0, norm_zero] at this
    norm_num at this
  have hdim : Module.finrank ℝ (Space d) = d := by simp
  let μ : Measure (Space d) := volume
  let e := homeomorphUnitSphereProd (Space d)
  have he_inv : ∀ x : ({(0 : Space d)}ᶜ : Set (Space d)),
      ((e x).2 : ℝ) • ((e x).1 : Space d) = (x : Space d) := by
    intro x
    change ((e.symm (e x) : Space d)) = (x : Space d)
    rw [Homeomorph.symm_apply_apply]
  let F : Metric.sphere (0 : Space d) 1 × Ioi (0 : ℝ) → ℂ :=
    fun p => g ((p.2 : ℝ) • (p.1 : Space d))
  have hmp := μ.measurePreserving_homeomorphUnitSphereProd
  have hF_int : Integrable F (μ.toSphere.prod (Measure.volumeIoiPow (Module.finrank ℝ (Space d) - 1))) := by
    rw [← hmp.integrable_comp_emb (Homeomorph.measurableEmbedding _)]
    have hcomp : F ∘ e = g ∘ Subtype.val := by
      ext x
      exact congrArg g (he_inv x)
    rw [hcomp, ← integrableOn_iff_comap_subtypeVal (measurableSet_singleton (0 : Space d)).compl]
    exact hg.integrableOn
  have hrest : μ.restrict ({(0 : Space d)}ᶜ : Set (Space d)) = μ := by
    ext t ht
    rw [Measure.restrict_apply ht]
    have h0 : μ (t ∩ {(0 : Space d)}) = 0 :=
      measure_mono_null Set.inter_subset_right (measure_singleton (0 : Space d))
    have hsplit := measure_inter_add_diff t (measurableSet_singleton (0 : Space d)) (μ := μ)
    rw [Set.diff_eq, h0, zero_add] at hsplit
    exact hsplit
  have hstep1 : ∫ x : Space d, g x =
      ∫ p, F p ∂(μ.toSphere.prod (Measure.volumeIoiPow (Module.finrank ℝ (Space d) - 1))) := by
    calc
      ∫ x : Space d, g x
          = ∫ x : ({(0 : Space d)}ᶜ : Set (Space d)), g x.1 ∂(μ.comap (↑)) := by
            rw [integral_subtype_comap (measurableSet_singleton (0 : Space d)).compl g, hrest]
      _ = ∫ x : ({(0 : Space d)}ᶜ : Set (Space d)), F (e x) ∂(μ.comap (↑)) := by
            congr 1; ext x; exact (congrArg g (he_inv x)).symm
      _ = ∫ p, F p ∂(μ.toSphere.prod (Measure.volumeIoiPow (Module.finrank ℝ (Space d) - 1))) :=
            hmp.integral_comp (Homeomorph.measurableEmbedding _) F
  rw [hstep1, integral_prod_symm F hF_int]
  simp only [Measure.volumeIoiPow, hdim, ENNReal.ofReal]
  rw [integral_withDensity_eq_integral_smul]
  · change ∫ r : Ioi (0 : ℝ),
        (fun r : ℝ => Real.toNNReal (r ^ (d - 1)) •
          ∫ u : Metric.sphere (0 : Space d) 1, g (r • (u : Space d)) ∂μ.toSphere) (r : ℝ)
        ∂(volume.comap Subtype.val) = _
    rw [integral_subtype_comap measurableSet_Ioi
      (fun r : ℝ => Real.toNNReal (r ^ (d - 1)) •
        ∫ u : Metric.sphere (0 : Space d) 1, g (r • (u : Space d)) ∂μ.toSphere)]
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    have hr_pos : 0 < r := hr
    rw [NNReal.smul_def, Real.coe_toNNReal _ (pow_nonneg (le_of_lt hr_pos) _)]
    unfold sphereMeasure
    rw [integral_smul_measure, ENNReal.toReal_ofReal (pow_nonneg (le_of_lt hr_pos) _)]
    congr 1
    have hφ_meas : AEMeasurable (fun u : Metric.sphere (0 : Space d) 1 => r • (u : Space d)) μ.toSphere :=
      ((continuous_const_smul r).comp continuous_subtype_val).measurable.aemeasurable
    rw [integral_map hφ_meas hg_meas.stronglyMeasurable.aestronglyMeasurable]
  · exact (measurable_subtype_coe.pow_const _).real_toNNReal

private lemma continuousOn_deriv_of_contDiffOn_Ioi {f : ℝ → ℂ}
    (hf : ContDiffOn ℝ (∞ : WithTop ℕ∞) f (Ioi (0 : ℝ))) :
    ContinuousOn (deriv f) (Ioi (0 : ℝ)) :=
  (hf.deriv_of_isOpen isOpen_Ioi (m := 0) (by simp)).continuousOn

/-- Stationary-phase lower bound `|m_R(1)| ≥ c₁ * log R - C₀` via `SigmaExpansionProp d`. -/
private lemma testMult_eval_one_lower_bound (d : ℕ) (hd : 3 ≤ d)
    (hSig : SigmaExpansionProp d)
    (χ : ℝ → ℂ) (hχ1 : χ 1 = 1) :
    ∃ c₁ C₀ : ℝ, 0 < c₁ ∧ 0 ≤ C₀ ∧ ∀ R : ℝ, 2 ≤ R →
      c₁ * Real.log R - C₀ ≤ ‖testMult d hd χ R 1‖ := by
  rcases hSig with ⟨b_pos, b_neg, hb_pos_sm, hb_neg_sm, hsig_eq, hsig_b, hsig_asymp⟩
  obtain ⟨C_b0, hCb0_pos, hCb0⟩ := hsig_b 0
  obtain ⟨C_b1, hCb1_pos, hCb1⟩ := hsig_b 1
  obtain ⟨C_err, hCerr_pos, hCerr⟩ := hsig_asymp 0
  set c_pos : ℂ := ePhase (-((d : ℝ) - 1) / 8)
  have hc_pos_norm : ‖c_pos‖ = 1 := ePhase_norm _
  set C₀ : ℝ := C_err + (3 * C_b0 + C_b1) / (4 * Real.pi)
  have hC₀_nn : 0 ≤ C₀ := by
    dsimp [C₀]
    positivity
  refine ⟨1, C₀, zero_lt_one, hC₀_nn, fun R hR => ?_⟩
  have h1R : (1 : ℝ) ≤ R := by linarith
  have hR_pos : 0 < R := by linarith
  have hHint_phase :
      Integrable (fun x : Space d => radialKernelH d R x * ePhase (-inner ℝ x (e1 d hd))) volume := by
    refine (radialKernelH_integrable d R).norm.mono' ?_ (Filter.Eventually.of_forall fun x => ?_)
    · exact (radialKernelH_measurable d R).aestronglyMeasurable.mul
        (ePhase_continuous.comp (continuous_id.inner continuous_const).neg).aestronglyMeasurable
    · rw [norm_mul, ePhase_norm, mul_one]
  have he1_ne : e1 d hd ≠ 0 := by
    intro h0
    have := norm_e1 d hd
    rw [h0, norm_zero] at this
    norm_num at this
  have hval :
      testMult d hd χ R 1 =
        ∫ r in (1 : ℝ)..R,
          ((r : ℂ)⁻¹ * b_pos r + (r : ℂ)⁻¹ * b_neg r * ePhase (-2 * r)) := by
    have hHmeas_phase :
        Measurable (fun x : Space d => radialKernelH d R x * ePhase (-inner ℝ x (e1 d hd))) :=
      (radialKernelH_measurable d R).mul
        (ePhase_continuous.comp (continuous_id.inner continuous_const).neg).measurable
    unfold testMult fourierTransform
    rw [hχ1, one_mul, one_smul, integral_polar_sphereMeasure d hd _ hHint_phase hHmeas_phase]
    have hcongr : EqOn
        (fun r : ℝ => ∫ x : Space d, radialKernelH d R x * ePhase (-inner ℝ x (e1 d hd)) ∂(sphereMeasure d r))
        ((Icc (1 : ℝ) R).indicator (fun r : ℝ =>
          (r : ℂ)⁻¹ * b_pos r + (r : ℂ)⁻¹ * b_neg r * ePhase (-2 * r)))
        (Ioi (0 : ℝ)) := by
      intro r hr
      dsimp only
      rw [sphereMeasure_integral_radialKernelH d R r hr (e1 d hd)]
      by_cases hmem : 1 ≤ r ∧ r ≤ R
      · have hmem' : r ∈ Icc (1 : ℝ) R := hmem
        rw [if_pos hmem, Set.indicator_of_mem hmem']
        rw [hsig_eq r hr (e1 d hd) he1_ne, norm_e1 d hd, div_one, mul_one]
        have hpow : r ^ (-(((d : ℝ) + 1) / 2)) * r ^ sDecay d = r⁻¹ := by
          unfold sDecay
          rw [← Real.rpow_add hr]
          have hexp : -(((d : ℝ) + 1) / 2) + ((d : ℝ) - 1) / 2 = -1 := by ring
          rw [hexp, Real.rpow_neg_one]
        have hph1 : ePhase (-r) * ePhase r = 1 := by
          rw [← ePhase_add, neg_add_cancel, ePhase_zero]
        have hph2 : ePhase (-r) * ePhase (-r) = ePhase (-2 * r) := by
          rw [← ePhase_add]
          congr 1
          ring
        have hcast :
            (((r ^ (-(((d : ℝ) + 1) / 2)) : ℝ) : ℂ) * (((r ^ sDecay d : ℝ) : ℂ))) = (r : ℂ)⁻¹ := by
          rw [← Complex.ofReal_mul, hpow, Complex.ofReal_inv]
        calc
          (((r ^ (-(((d : ℝ) + 1) / 2)) : ℝ) : ℂ) * ePhase (-r)) *
              ((((r ^ sDecay d : ℝ) : ℂ)) * (ePhase r * b_pos r + ePhase (-r) * b_neg r))
              = ((((r ^ (-(((d : ℝ) + 1) / 2)) : ℝ) : ℂ) * (((r ^ sDecay d : ℝ) : ℂ)))) *
                  ((ePhase (-r) * ePhase r) * b_pos r + (ePhase (-r) * ePhase (-r)) * b_neg r) := by ring
          _ = (r : ℂ)⁻¹ * (1 * b_pos r + ePhase (-2 * r) * b_neg r) := by rw [hcast, hph1, hph2]
          _ = (r : ℂ)⁻¹ * b_pos r + (r : ℂ)⁻¹ * b_neg r * ePhase (-2 * r) := by ring
      · have hmem' : r ∉ Icc (1 : ℝ) R := hmem
        rw [if_neg hmem]
        simp [hmem']
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr]
    rw [setIntegral_indicator measurableSet_Icc]
    have hinter : Ioi (0 : ℝ) ∩ Icc (1 : ℝ) R = Icc (1 : ℝ) R :=
      Set.inter_eq_right.mpr (fun r hr => lt_of_lt_of_le zero_lt_one hr.1)
    rw [hinter, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le h1R]
  have hIcc_sub : Icc (1 : ℝ) R ⊆ Ioi (0 : ℝ) := fun r hr => lt_of_lt_of_le zero_lt_one hr.1
  have huIcc : Set.uIcc (1 : ℝ) R = Icc (1 : ℝ) R := Set.uIcc_of_le h1R
  have hinv_cont : ContinuousOn (fun r : ℝ => (r : ℂ)⁻¹) (Icc (1 : ℝ) R) := by
    refine ContinuousOn.inv₀ Complex.continuous_ofReal.continuousOn fun r hr => ?_
    exact Complex.ofReal_ne_zero.mpr (ne_of_gt (hIcc_sub hr))
  have hb_pos_cont : ContinuousOn b_pos (Icc (1 : ℝ) R) := hb_pos_sm.continuousOn.mono hIcc_sub
  have hb_neg_cont : ContinuousOn b_neg (Icc (1 : ℝ) R) := hb_neg_sm.continuousOn.mono hIcc_sub
  have hphase2_cont : ContinuousOn (fun r : ℝ => ePhase (-2 * r)) (Icc (1 : ℝ) R) :=
    (ePhase_continuous.comp (continuous_const.mul continuous_id)).continuousOn
  have hmain_int : IntervalIntegrable (fun r : ℝ => c_pos * (r : ℂ)⁻¹) volume 1 R :=
    (by rw [huIcc]; exact continuousOn_const.mul hinv_cont : ContinuousOn _ (Set.uIcc 1 R)).intervalIntegrable
  have herr1_int : IntervalIntegrable (fun r : ℝ => (r : ℂ)⁻¹ * (b_pos r - c_pos)) volume 1 R :=
    (by rw [huIcc]; exact hinv_cont.mul (hb_pos_cont.sub continuousOn_const) :
      ContinuousOn _ (Set.uIcc 1 R)).intervalIntegrable
  have herr2_int : IntervalIntegrable (fun r : ℝ => (r : ℂ)⁻¹ * b_neg r * ePhase (-2 * r)) volume 1 R :=
    (by rw [huIcc]; exact (hinv_cont.mul hb_neg_cont).mul hphase2_cont :
      ContinuousOn _ (Set.uIcc 1 R)).intervalIntegrable
  have hsplit :
      testMult d hd χ R 1 =
        (∫ r in (1 : ℝ)..R, c_pos * (r : ℂ)⁻¹) +
        (∫ r in (1 : ℝ)..R, (r : ℂ)⁻¹ * (b_pos r - c_pos)) +
        (∫ r in (1 : ℝ)..R, (r : ℂ)⁻¹ * b_neg r * ePhase (-2 * r)) := by
    rw [hval, ← intervalIntegral.integral_add hmain_int herr1_int,
      ← intervalIntegral.integral_add (hmain_int.add herr1_int) herr2_int]
    congr 1
    ext r
    ring
  have hmain_val : (∫ r in (1 : ℝ)..R, c_pos * (r : ℂ)⁻¹) = c_pos * (Real.log R : ℂ) := by
    have hlog_int : (∫ r in (1 : ℝ)..R, (r : ℂ)⁻¹) = (Real.log R : ℂ) := by
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun r : ℝ => (Real.log r : ℂ)) (f' := fun r : ℝ => (r : ℂ)⁻¹) (a := 1) (b := R)
        (fun r hr => by
          have hr_pos : 0 < r := hIcc_sub (huIcc ▸ hr)
          simpa [Function.comp_def, Complex.ofRealCLM_apply, Complex.ofReal_inv] using
            Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt r (Real.hasDerivAt_log (ne_of_gt hr_pos)))
        (by rw [huIcc]; exact hinv_cont : ContinuousOn _ (Set.uIcc 1 R)).intervalIntegrable
      simpa [Real.log_one] using hftc
    rw [intervalIntegral.integral_const_mul, hlog_int]
  have hinv_sq_cont : ContinuousOn (fun r : ℝ => (r ^ 2)⁻¹) (Icc (1 : ℝ) R) :=
    (continuousOn_id.pow 2).inv₀ fun r hr => pow_ne_zero 2 (ne_of_gt (hIcc_sub hr))
  have hinv_sq_le : (∫ r in (1 : ℝ)..R, (r ^ 2)⁻¹) ≤ 1 := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun r : ℝ => -r⁻¹) (f' := fun r : ℝ => (r ^ 2)⁻¹) (a := 1) (b := R)
      (fun r hr => by
        have hne : r ≠ 0 := ne_of_gt (hIcc_sub (huIcc ▸ hr))
        have h := (hasDerivAt_inv hne).neg
        have hf : (-fun x : ℝ => x⁻¹) = fun x : ℝ => -x⁻¹ := by ext x; simp
        rw [hf, neg_neg] at h
        exact h)
      (by rw [huIcc]; exact hinv_sq_cont : ContinuousOn _ (Set.uIcc 1 R)).intervalIntegrable
    rw [hftc]
    have hRinv : 0 ≤ R⁻¹ := inv_nonneg.mpr (le_of_lt hR_pos)
    linarith [show -(R⁻¹) - -(1 : ℝ)⁻¹ = 1 - R⁻¹ by ring]
  have herr1_le : ‖∫ r in (1 : ℝ)..R, (r : ℂ)⁻¹ * (b_pos r - c_pos)‖ ≤ C_err := by
    have hpt : ∀ r ∈ Ioc (1 : ℝ) R, ‖(r : ℂ)⁻¹ * (b_pos r - c_pos)‖ ≤ C_err * (r ^ 2)⁻¹ := by
      intro r hr
      have hr1 : 1 ≤ r := le_of_lt hr.1
      have hr0 : 0 < r := lt_of_lt_of_le zero_lt_one hr1
      have hb := (hCerr r hr1).1
      simp only [iteratedDeriv_zero, Nat.cast_zero, sub_zero] at hb
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hr0)]
      calc
        r⁻¹ * ‖b_pos r - c_pos‖
            ≤ r⁻¹ * (C_err * r ^ (-1 : ℝ)) :=
          mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr (le_of_lt hr0))
        _ = C_err * (r ^ 2)⁻¹ := by
          rw [Real.rpow_neg_one, ← inv_pow]
          ring
    have hnorm_int : IntegrableOn (fun r : ℝ => ‖(r : ℂ)⁻¹ * (b_pos r - c_pos)‖) (Ioc 1 R) volume :=
      ((hinv_cont.mul (hb_pos_cont.sub continuousOn_const)).norm.integrableOn_Icc).mono_set
        Ioc_subset_Icc_self
    have hg_int : IntegrableOn (fun r : ℝ => C_err * (r ^ 2)⁻¹) (Ioc 1 R) volume :=
      ((continuousOn_const.mul hinv_sq_cont).integrableOn_Icc).mono_set Ioc_subset_Icc_self
    calc
      ‖∫ r in (1 : ℝ)..R, (r : ℂ)⁻¹ * (b_pos r - c_pos)‖
          = ‖∫ r in Ioc (1 : ℝ) R, (r : ℂ)⁻¹ * (b_pos r - c_pos)‖ := by
            rw [intervalIntegral.integral_of_le h1R]
      _ ≤ ∫ r in Ioc (1 : ℝ) R, ‖(r : ℂ)⁻¹ * (b_pos r - c_pos)‖ :=
            norm_integral_le_integral_norm _
      _ ≤ ∫ r in Ioc (1 : ℝ) R, C_err * (r ^ 2)⁻¹ :=
            integral_mono_ae hnorm_int hg_int ((ae_restrict_mem measurableSet_Ioc).mono hpt)
      _ = ∫ r in (1 : ℝ)..R, C_err * (r ^ 2)⁻¹ := (intervalIntegral.integral_of_le h1R).symm
      _ = C_err * ∫ r in (1 : ℝ)..R, (r ^ 2)⁻¹ := intervalIntegral.integral_const_mul C_err _
      _ ≤ C_err * 1 := mul_le_mul_of_nonneg_left hinv_sq_le (le_of_lt hCerr_pos)
      _ = C_err := mul_one C_err
  have herr2_le : ‖∫ r in (1 : ℝ)..R, (r : ℂ)⁻¹ * b_neg r * ePhase (-2 * r)‖ ≤
      (3 * C_b0 + C_b1) / (4 * Real.pi) := by
    let κ : ℂ := -(4 * (Real.pi : ℂ) * Complex.I)
    have hκ_ne : κ ≠ 0 := by
      dsimp [κ]
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      simp [hpi, Complex.I_ne_zero]
    have hκ_norm : ‖κ‖ = 4 * Real.pi := by
      dsimp [κ]
      rw [norm_neg, norm_mul, norm_mul, Complex.norm_I, mul_one,
        show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_num, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (by norm_num), Real.norm_of_nonneg (le_of_lt Real.pi_pos)]
    let u : ℝ → ℂ := fun r => (r : ℂ)⁻¹ * b_neg r
    let u' : ℝ → ℂ := fun r => -((r : ℂ) ^ 2)⁻¹ * b_neg r + (r : ℂ)⁻¹ * deriv b_neg r
    let v : ℝ → ℂ := fun r => κ⁻¹ * ePhase (-2 * r)
    let v' : ℝ → ℂ := fun r => ePhase (-2 * r)
    have hu_deriv : ∀ r ∈ Set.uIcc (1 : ℝ) R, HasDerivAt u (u' r) r := by
      intro r hr
      have hr_pos : 0 < r := hIcc_sub (huIcc ▸ hr)
      have h1 : HasDerivAt (fun x : ℝ => (x : ℂ)⁻¹) (-((r : ℂ) ^ 2)⁻¹) r := by
        have hinv_r : HasDerivAt (fun x : ℝ => x⁻¹) (-(r ^ 2)⁻¹) r := hasDerivAt_inv (ne_of_gt hr_pos)
        simpa [Function.comp_def, Complex.ofRealCLM_apply, Complex.ofReal_neg,
          Complex.ofReal_inv, Complex.ofReal_pow] using
          Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt r hinv_r
      have h2 : HasDerivAt b_neg (deriv b_neg r) r :=
        ((hb_neg_sm.contDiffAt (isOpen_Ioi.mem_nhds hr_pos)).differentiableAt (by simp)).hasDerivAt
      exact h1.mul h2
    have hv_deriv : ∀ r ∈ Set.uIcc (1 : ℝ) R, HasDerivAt v (v' r) r := by
      intro r _
      have hexp_r := hasDerivAt_ePhase_mul (-2) r
      have hmul := hexp_r.const_mul κ⁻¹
      have hsimp :
          κ⁻¹ * ((2 * (Real.pi : ℂ) * Complex.I * ((-2 : ℝ) : ℂ)) * ePhase (-2 * r)) =
            ePhase (-2 * r) := by
        have hκ_eq : 2 * (Real.pi : ℂ) * Complex.I * ((-2 : ℝ) : ℂ) = κ := by
          dsimp [κ]; push_cast; ring
        rw [hκ_eq, ← mul_assoc, inv_mul_cancel₀ hκ_ne, one_mul]
      rw [hsimp] at hmul
      exact hmul
    have hdb_cont : ContinuousOn (deriv b_neg) (Icc (1 : ℝ) R) :=
      (continuousOn_deriv_of_contDiffOn_Ioi hb_neg_sm).mono hIcc_sub
    have hu'_cont : ContinuousOn u' (Icc (1 : ℝ) R) := by
      have h1 : ContinuousOn (fun r : ℝ => -((r : ℂ) ^ 2)⁻¹) (Icc (1 : ℝ) R) :=
        (((Complex.continuous_ofReal.continuousOn.pow 2).inv₀ fun r hr =>
          pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (ne_of_gt (hIcc_sub hr)))).neg)
      exact (h1.mul hb_neg_cont).add (hinv_cont.mul hdb_cont)
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu_deriv hv_deriv
      (by rw [huIcc]; exact hu'_cont : ContinuousOn _ (Set.uIcc 1 R)).intervalIntegrable
      (by rw [huIcc]; exact hphase2_cont : ContinuousOn _ (Set.uIcc 1 R)).intervalIntegrable
    have hbd_R : ‖u R * v R‖ ≤ C_b0 / (4 * Real.pi) := by
      have h0 := (hCb0 R hR_pos).2
      simp only [iteratedDeriv_zero, Nat.cast_zero, neg_zero, Real.rpow_zero, mul_one] at h0
      dsimp [u, v]
      rw [norm_mul, norm_mul, norm_mul, norm_inv, norm_inv, hκ_norm, ePhase_norm, mul_one,
        Complex.norm_real, Real.norm_of_nonneg (le_of_lt hR_pos)]
      have hRinv_le : R⁻¹ ≤ 1 := by simpa using inv_anti₀ zero_lt_one h1R
      have h1 : R⁻¹ * ‖b_neg R‖ ≤ C_b0 := by
        calc
          R⁻¹ * ‖b_neg R‖ ≤ 1 * C_b0 := mul_le_mul hRinv_le h0 (norm_nonneg _) zero_le_one
          _ = C_b0 := one_mul C_b0
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right h1 (by positivity)
    have hbd_1 : ‖u 1 * v 1‖ ≤ C_b0 / (4 * Real.pi) := by
      have h0 := (hCb0 1 zero_lt_one).2
      simp only [iteratedDeriv_zero, Nat.cast_zero, neg_zero, Real.rpow_zero, mul_one] at h0
      dsimp [u, v]
      rw [norm_mul, norm_mul, norm_mul, norm_inv, norm_inv, hκ_norm, ePhase_norm, mul_one]
      simp only [Complex.ofReal_one, norm_one, inv_one, one_mul]
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right h0 (by positivity)
    have hint_rem : ‖∫ r in (1 : ℝ)..R, u' r * v r‖ ≤ (C_b0 + C_b1) / (4 * Real.pi) := by
      have hpt : ∀ r ∈ Ioc (1 : ℝ) R,
          ‖u' r * v r‖ ≤ ((C_b0 + C_b1) / (4 * Real.pi)) * (r ^ 2)⁻¹ := by
        intro r hr
        have hr0 : 0 < r := lt_trans zero_lt_one hr.1
        have h0 := (hCb0 r hr0).2
        have h1 := (hCb1 r hr0).2
        simp only [iteratedDeriv_zero, Nat.cast_zero, neg_zero, Real.rpow_zero, mul_one] at h0
        simp only [iteratedDeriv_one, Nat.cast_one, Real.rpow_neg_one] at h1
        have hu'_le : ‖u' r‖ ≤ (C_b0 + C_b1) * (r ^ 2)⁻¹ := by
          dsimp [u']
          calc
            ‖-((r : ℂ) ^ 2)⁻¹ * b_neg r + (r : ℂ)⁻¹ * deriv b_neg r‖
                ≤ ‖-((r : ℂ) ^ 2)⁻¹ * b_neg r‖ + ‖(r : ℂ)⁻¹ * deriv b_neg r‖ := norm_add_le _ _
            _ = (r ^ 2)⁻¹ * ‖b_neg r‖ + r⁻¹ * ‖deriv b_neg r‖ := by
              rw [norm_mul, norm_neg, norm_inv, norm_pow, Complex.norm_real,
                Real.norm_of_nonneg (le_of_lt hr0), norm_mul, norm_inv, Complex.norm_real,
                Real.norm_of_nonneg (le_of_lt hr0)]
            _ ≤ (r ^ 2)⁻¹ * C_b0 + r⁻¹ * (C_b1 * r⁻¹) :=
              add_le_add
                (mul_le_mul_of_nonneg_left h0 (by positivity))
                (mul_le_mul_of_nonneg_left h1 (by positivity))
            _ = (C_b0 + C_b1) * (r ^ 2)⁻¹ := by rw [← inv_pow]; ring
        dsimp [v]
        rw [norm_mul, norm_mul, norm_inv, hκ_norm, ePhase_norm, mul_one]
        calc
          ‖u' r‖ * (4 * Real.pi)⁻¹
              ≤ ((C_b0 + C_b1) * (r ^ 2)⁻¹) * (4 * Real.pi)⁻¹ :=
            mul_le_mul_of_nonneg_right hu'_le (by positivity)
          _ = ((C_b0 + C_b1) / (4 * Real.pi)) * (r ^ 2)⁻¹ := by ring
      have hnorm_int : IntegrableOn (fun r : ℝ => ‖u' r * v r‖) (Ioc 1 R) volume :=
        ((hu'_cont.mul (continuousOn_const.mul hphase2_cont)).norm.integrableOn_Icc).mono_set
          Ioc_subset_Icc_self
      have hg_int : IntegrableOn
          (fun r : ℝ => ((C_b0 + C_b1) / (4 * Real.pi)) * (r ^ 2)⁻¹) (Ioc 1 R) volume :=
        ((continuousOn_const.mul hinv_sq_cont).integrableOn_Icc).mono_set Ioc_subset_Icc_self
      calc
        ‖∫ r in (1 : ℝ)..R, u' r * v r‖
            = ‖∫ r in Ioc (1 : ℝ) R, u' r * v r‖ := by rw [intervalIntegral.integral_of_le h1R]
        _ ≤ ∫ r in Ioc (1 : ℝ) R, ‖u' r * v r‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ r in Ioc (1 : ℝ) R, ((C_b0 + C_b1) / (4 * Real.pi)) * (r ^ 2)⁻¹ :=
            integral_mono_ae hnorm_int hg_int ((ae_restrict_mem measurableSet_Ioc).mono hpt)
        _ = ∫ r in (1 : ℝ)..R, ((C_b0 + C_b1) / (4 * Real.pi)) * (r ^ 2)⁻¹ :=
            (intervalIntegral.integral_of_le h1R).symm
        _ = ((C_b0 + C_b1) / (4 * Real.pi)) * ∫ r in (1 : ℝ)..R, (r ^ 2)⁻¹ :=
            intervalIntegral.integral_const_mul _ _
        _ ≤ ((C_b0 + C_b1) / (4 * Real.pi)) * 1 :=
            mul_le_mul_of_nonneg_left hinv_sq_le (by positivity)
        _ = (C_b0 + C_b1) / (4 * Real.pi) := mul_one _
    have hibp' : (∫ r in (1 : ℝ)..R, (r : ℂ)⁻¹ * b_neg r * ePhase (-2 * r)) =
        u R * v R - u 1 * v 1 - ∫ r in (1 : ℝ)..R, u' r * v r := hibp
    rw [hibp']
    calc
      ‖u R * v R - u 1 * v 1 - ∫ r in (1 : ℝ)..R, u' r * v r‖
          ≤ ‖u R * v R - u 1 * v 1‖ + ‖∫ r in (1 : ℝ)..R, u' r * v r‖ := norm_sub_le _ _
      _ ≤ (‖u R * v R‖ + ‖u 1 * v 1‖) + ‖∫ r in (1 : ℝ)..R, u' r * v r‖ :=
          add_le_add (norm_sub_le _ _) le_rfl
      _ ≤ (C_b0 / (4 * Real.pi) + C_b0 / (4 * Real.pi)) + (C_b0 + C_b1) / (4 * Real.pi) :=
          add_le_add (add_le_add hbd_R hbd_1) hint_rem
      _ = (3 * C_b0 + C_b1) / (4 * Real.pi) := by ring
  have hmain_norm : ‖∫ r in (1 : ℝ)..R, c_pos * (r : ℂ)⁻¹‖ = Real.log R := by
    rw [hmain_val, norm_mul, hc_pos_norm, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.log_nonneg h1R)]
  set A := ∫ r in (1 : ℝ)..R, c_pos * (r : ℂ)⁻¹
  set E1 := ∫ r in (1 : ℝ)..R, (r : ℂ)⁻¹ * (b_pos r - c_pos)
  set E2 := ∫ r in (1 : ℝ)..R, (r : ℂ)⁻¹ * b_neg r * ePhase (-2 * r)
  have htri : ‖A‖ ≤ ‖testMult d hd χ R 1‖ + ‖E1‖ + ‖E2‖ := by
    have hA : A = testMult d hd χ R 1 - E1 - E2 := by rw [hsplit]; ring
    calc
      ‖A‖ = ‖testMult d hd χ R 1 - E1 - E2‖ := by rw [hA]
      _ ≤ ‖testMult d hd χ R 1 - E1‖ + ‖E2‖ := norm_sub_le _ _
      _ ≤ (‖testMult d hd χ R 1‖ + ‖E1‖) + ‖E2‖ := add_le_add (norm_sub_le _ _) le_rfl
      _ = ‖testMult d hd χ R 1‖ + ‖E1‖ + ‖E2‖ := by ring
  rw [hmain_norm] at htri
  dsimp [C₀]
  linarith

/-- Inverse Fourier transform of a smooth compactly supported function on `ℝ^d` is integrable. -/
private lemma invFourierTransform_integrable_of_contDiff_cpt (d : ℕ)
    (Φ : Space d → ℂ) (hΦ_smooth : ContDiff ℝ (∞ : WithTop ℕ∞) Φ)
    (hΦ_cpt : HasCompactSupport Φ) :
    Integrable (invFourierTransform Φ) volume := by
  let Φs : SchwartzMap (Space d) ℂ := hΦ_cpt.toSchwartzMap hΦ_smooth
  have heq : invFourierTransform Φ = fun x => (𝓕⁻ Φs : SchwartzMap (Space d) ℂ) x := by
    ext x
    exact (schwartz_fourierInv_eq d Φs x).symm
  rw [heq]
  exact (𝓕⁻ Φs : SchwartzMap (Space d) ℂ).integrable

/-- Single-frequency `Q2` bound for each fixed dyadic index `k : ℤ`. -/
private lemma q2_single_k_bound (d : ℕ) (hd : 3 ≤ d)
    (part : RadialDyadicPartition d)
    (χ : ℝ → ℂ) (hχ_smooth : ContDiff ℝ (∞ : WithTop ℕ∞) χ)
    (hχ_cpt : HasCompactSupport χ) (hχ_supp : tsupport χ ⊆ Ioo (1 / 2 : ℝ) 2)
    (k : ℤ) :
    ∃ Ck : ℝ, 0 ≤ Ck ∧ ∀ R : ℝ, 2 ≤ R →
      eLpNorm (invFourierTransform (fun ξ => part.η ξ * testMult d hd χ R ((2 : ℝ) ^ k * ‖ξ‖)))
        (ENNReal.ofReal (pCrit d)) volume ≤
        ENNReal.ofReal (Ck * (Real.log R) ^ (1 / pCrit d)) := by
  set c : ℝ := (2 : ℝ) ^ k
  have hc : 0 < c := by dsimp [c]; positivity
  let Φ : Space d → ℂ := fun ξ => part.η ξ * χ (c * ‖ξ‖)
  have hΦ_smooth : ContDiff ℝ (∞ : WithTop ℕ∞) Φ := by
    rw [contDiff_iff_contDiffAt]
    intro ξ
    by_cases hξ : ξ = 0
    · have h0_not : (0 : Space d) ∉ tsupport part.η := fun h => by
        have h1 := (part.supp_annulus h).1
        rw [norm_zero] at h1
        norm_num at h1
      have heq : Φ =ᶠ[nhds (0 : Space d)] fun _ => (0 : ℂ) := by
        filter_upwards [(isClosed_tsupport part.η).isOpen_compl.mem_nhds h0_not] with y hy
        have hη0 : part.η y = 0 := by
          by_contra h
          exact hy (subset_tsupport part.η h)
        simp [Φ, hη0]
      rw [hξ]
      exact contDiffAt_const.congr_of_eventuallyEq heq
    · have hnorm : ContDiffAt ℝ (∞ : WithTop ℕ∞) (fun x : Space d => ‖x‖) ξ :=
        contDiffAt_id.norm ℝ hξ
      exact (part.smooth.contDiffAt).mul
        (hχ_smooth.contDiffAt.comp ξ (contDiffAt_const.mul hnorm))
  have hΦ_cpt : HasCompactSupport Φ := by
    have hsub : tsupport Φ ⊆ Metric.closedBall (0 : Space d) 2 := by
      refine closure_minimal (fun ξ hξ => ?_) Metric.isClosed_closedBall
      have hη : part.η ξ ≠ 0 := by
        intro h
        exact hξ (by simp [Φ, h])
      rw [Metric.mem_closedBall, dist_zero_right]
      exact le_of_lt (part.supp_annulus (subset_tsupport part.η hη)).2
    exact (isCompact_closedBall (0 : Space d) 2).of_isClosed_subset (isClosed_tsupport Φ) hsub
  have hΦ_int : Integrable Φ volume := hΦ_smooth.continuous.integrable_of_hasCompactSupport hΦ_cpt
  have hK_int : Integrable (invFourierTransform Φ) volume :=
    invFourierTransform_integrable_of_contDiff_cpt d Φ hΦ_smooth hΦ_cpt
  have hK_cont : Continuous (invFourierTransform Φ) :=
    invFourierTransform_continuous_of_integrable d Φ hΦ_int
  set MK : ℝ := ∫ z : Space d, ‖invFourierTransform Φ z‖
  have hMK_nn : 0 ≤ MK := integral_nonneg fun _ => norm_nonneg _
  have hK_lint : (∫⁻ z : Space d, ENNReal.ofReal ‖invFourierTransform Φ z‖) = ENNReal.ofReal MK :=
    (ofReal_integral_eq_lintegral_ofReal hK_int.norm (Filter.Eventually.of_forall fun _ => norm_nonneg _)).symm
  obtain ⟨C_H, hCH, hH_lp⟩ := eLpNorm_radialKernelH_le d hd
  have hpc_pos : 0 < pCrit d := pCrit_pos d hd
  set s_c : ℝ := (c⁻¹) ^ d * (c ^ d) ^ (1 / pCrit d)
  have hsc_nn : 0 ≤ s_c := by dsimp [s_c]; positivity
  refine ⟨s_c * C_H * MK, by positivity, fun R hR => ?_⟩
  let h_c : Space d → ℂ := fun z => (((c⁻¹) ^ d : ℝ) : ℂ) * radialKernelH d R (c⁻¹ • z)
  have hhc_meas : Measurable h_c :=
    measurable_const.mul ((radialKernelH_measurable d R).comp (continuous_const_smul c⁻¹).measurable)
  have hhc_int : Integrable h_c volume :=
    (integrable_comp_smul_space d (inv_pos.mpr hc) (radialKernelH d R)
      (radialKernelH_integrable d R) (radialKernelH_measurable d R)).const_mul _
  have hft_eq : ∀ ξ : Space d,
      part.η ξ * testMult d hd χ R (c * ‖ξ‖) = Φ ξ * fourierTransform h_c ξ := by
    intro ξ
    have hnorm : ‖c • ξ‖ = c * ‖ξ‖ := by
      rw [norm_smul, Real.norm_of_nonneg (le_of_lt hc)]
    have hrad :
        fourierTransform (radialKernelH d R) ((c * ‖ξ‖) • e1 d hd) =
          fourierTransform (radialKernelH d R) (c • ξ) := by
      rw [← hnorm, fourierTransform_radialKernelH_radial d hd R (c • ξ)]
    have hscale : fourierTransform (radialKernelH d R) (c • ξ) = fourierTransform h_c ξ := by
      unfold fourierTransform
      have hmeas_z : Measurable (fun z : Space d => radialKernelH d R (c⁻¹ • z) * ePhase (-inner ℝ z ξ)) :=
        ((radialKernelH_measurable d R).comp (continuous_const_smul c⁻¹).measurable).mul
          (ePhase_continuous.comp (continuous_id.inner continuous_const).neg).measurable
      have hfun : (fun y : Space d => radialKernelH d R y * ePhase (-inner ℝ y (c • ξ))) =
          (fun y : Space d => (fun z : Space d => radialKernelH d R (c⁻¹ • z) * ePhase (-inner ℝ z ξ)) (c • y)) := by
        ext y
        dsimp only
        rw [inv_smul_smul₀ (ne_of_gt hc), real_inner_smul_right, real_inner_smul_left]
      rw [hfun, integral_comp_smul_space d hc _ hmeas_z, ← integral_const_mul]
      congr 1; ext z; dsimp [h_c]; ring
    unfold testMult
    dsimp [Φ]
    rw [hrad, hscale]
    ring
  have hconv_eq :
      invFourierTransform (fun ξ => part.η ξ * testMult d hd χ R (c * ‖ξ‖)) =
        fun x : Space d => ∫ y : Space d, h_c y * invFourierTransform Φ (x - y) := by
    ext x
    have h1 : invFourierTransform (fun ξ => part.η ξ * testMult d hd χ R (c * ‖ξ‖)) x =
        invFourierTransform (fun ξ => Φ ξ * fourierTransform h_c ξ) x := by
      unfold invFourierTransform; congr 1; ext ξ; dsimp only; rw [hft_eq ξ]
    rw [h1, invFourierTransform_mul_fourierTransform d Φ h_c hΦ_int hhc_int x]
  have hhc_eLp :
      eLpNorm h_c (ENNReal.ofReal (pCrit d)) volume =
        ENNReal.ofReal s_c * eLpNorm (radialKernelH d R) (ENNReal.ofReal (pCrit d)) volume := by
    rw [eLpNorm_eq_lintegral_ofReal d hpc_pos volume h_c hhc_meas.aestronglyMeasurable,
      eLpNorm_eq_lintegral_ofReal d hpc_pos volume _ (radialKernelH_measurable d R).aestronglyMeasurable]
    have hpw : ∀ z : Space d,
        (ENNReal.ofReal ‖h_c z‖) ^ pCrit d =
          (ENNReal.ofReal ((c⁻¹) ^ d)) ^ pCrit d * (ENNReal.ofReal ‖radialKernelH d R (c⁻¹ • z)‖) ^ pCrit d := by
      intro z
      dsimp [h_c]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
        ENNReal.ofReal_mul (by positivity), ENNReal.mul_rpow_of_nonneg _ _ (le_of_lt hpc_pos)]
    rw [lintegral_congr hpw]
    have hH_smul_meas : Measurable (fun z : Space d => (ENNReal.ofReal ‖radialKernelH d R (c⁻¹ • z)‖) ^ pCrit d) :=
      (ENNReal.measurable_ofReal.comp
        ((radialKernelH_measurable d R).comp (continuous_const_smul c⁻¹).measurable).norm).pow_const _
    rw [lintegral_const_mul _ hH_smul_meas,
      lintegral_comp_smul_space d (inv_pos.mpr hc)
        (fun w => (ENNReal.ofReal ‖radialKernelH d R w‖) ^ pCrit d)
        ((ENNReal.measurable_ofReal.comp (radialKernelH_measurable d R).norm).pow_const _),
      inv_inv, ← mul_assoc,
      ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ← ENNReal.rpow_mul, mul_one_div_cancel (ne_of_gt hpc_pos), ENNReal.rpow_one,
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
  have hlog_pow_nn : 0 ≤ (Real.log R) ^ (1 / pCrit d) :=
    Real.rpow_nonneg (Real.log_nonneg (by linarith)) _
  rw [hconv_eq]
  calc
    eLpNorm (fun x : Space d => ∫ y : Space d, h_c y * invFourierTransform Φ (x - y))
        (ENNReal.ofReal (pCrit d)) volume
        ≤ eLpNorm h_c (ENNReal.ofReal (pCrit d)) volume *
            (∫⁻ z : Space d, ENNReal.ofReal ‖invFourierTransform Φ z‖) :=
          eLpNorm_conv_le d (pCrit_gt_one d hd) h_c (invFourierTransform Φ) hhc_meas hK_cont.measurable
            (invFourierTransform_mul_fourierTransform_continuous d Φ h_c hΦ_int hhc_int).aestronglyMeasurable
    _ = ENNReal.ofReal s_c * eLpNorm (radialKernelH d R) (ENNReal.ofReal (pCrit d)) volume *
          ENNReal.ofReal MK := by rw [hhc_eLp, hK_lint]
    _ ≤ ENNReal.ofReal s_c * ENNReal.ofReal (C_H * (Real.log R) ^ (1 / pCrit d)) *
          ENNReal.ofReal MK := by gcongr; exact hH_lp R hR
    _ = ENNReal.ofReal (s_c * C_H * MK * (Real.log R) ^ (1 / pCrit d)) := by
          rw [← ENNReal.ofReal_mul hsc_nn, ← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring

/-- Full `Q2` upper bound `Q2 ≲ (log R)^(1 / p_c)` (only `k ∈ {-1, 0, 1}` are nonzero). -/
private lemma q2_upper_bound (d : ℕ) (hd : 3 ≤ d)
    (part : RadialDyadicPartition d)
    (χ : ℝ → ℂ) (hχ_smooth : ContDiff ℝ (∞ : WithTop ℕ∞) χ)
    (hχ_cpt : HasCompactSupport χ) (hχ_supp : tsupport χ ⊆ Ioo (1 / 2 : ℝ) 2) :
    ∃ C₂ : ℝ, 0 ≤ C₂ ∧ ∀ R : ℝ, 2 ≤ R →
      (⨆ k : ℤ,
        eLpNorm (invFourierTransform (fun ξ => part.η ξ * testMult d hd χ R ((2 : ℝ) ^ k * ‖ξ‖)))
          (ENNReal.ofReal (pCrit d)) volume) ≤
        ENNReal.ofReal (C₂ * (Real.log R) ^ (1 / pCrit d)) := by
  obtain ⟨Cm1, hCm1, hm1⟩ := q2_single_k_bound d hd part χ hχ_smooth hχ_cpt hχ_supp (-1)
  obtain ⟨C0, hC0, h0⟩ := q2_single_k_bound d hd part χ hχ_smooth hχ_cpt hχ_supp 0
  obtain ⟨C1, hC1, h1⟩ := q2_single_k_bound d hd part χ hχ_smooth hχ_cpt hχ_supp 1
  refine ⟨max Cm1 (max C0 C1), le_trans hCm1 (le_max_left _ _), ?_⟩
  intro R hR
  have hlog_nn : 0 ≤ (Real.log R) ^ (1 / pCrit d) :=
    Real.rpow_nonneg (Real.log_nonneg (by linarith)) _
  refine iSup_le fun k => ?_
  by_cases hk : k = -1 ∨ k = 0 ∨ k = 1
  · rcases hk with rfl | rfl | rfl
    · exact le_trans (hm1 R hR) (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hlog_nn))
    · exact le_trans (h0 R hR) (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (le_trans (le_max_left _ _) (le_max_right _ _)) hlog_nn))
    · exact le_trans (h1 R hR) (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (le_trans (le_max_right _ _) (le_max_right _ _)) hlog_nn))
  · have hk' : k < -1 ∨ 1 < k := by omega
    have hfun : (fun ξ : Space d => part.η ξ * testMult d hd χ R ((2 : ℝ) ^ k * ‖ξ‖)) = 0 := by
      funext ξ
      exact q2_term_eq_zero_of_abs_gt_one d hd part χ hχ_supp R k hk' ξ
    have hinv : invFourierTransform (0 : Space d → ℂ) = 0 := by
      funext x
      simp [invFourierTransform]
    rw [hfun, hinv, eLpNorm_zero]
    exact zero_le

/-- `Q3` bound in the large-dilation regime `t ≥ 1` (via Young's inequality `‖K_R * g_t‖_{p_c} ≤ ‖K_R‖_{p_c} ‖g_t‖_1`). -/
private lemma q3_large_t_bound (d : ℕ) (hd : 3 ≤ d)
    (g : SchwartzMap (Space d) ℂ)
    (χ : ℝ → ℂ) (hχ_smooth : ContDiff ℝ (∞ : WithTop ℕ∞) χ)
    (hχ_cpt : HasCompactSupport χ) (hχ_supp : tsupport χ ⊆ Ioo (1 / 2 : ℝ) 2) :
    ∃ C₃a : ℝ, 0 ≤ C₃a ∧ ∀ R : ℝ, 2 ≤ R → ∀ t : ℝ, 1 ≤ t →
      ENNReal.ofReal (t ^ ((d : ℝ) / pCrit d)) *
        eLpNorm (radialMultiplierDilatedOp (testMult d hd χ R) t g)
          (ENNReal.ofReal (pCrit d)) volume ≤
        ENNReal.ofReal (C₃a * (Real.log R) ^ (1 / pCrit d)) := by
  let Φ : Space d → ℂ := fun ξ => χ ‖ξ‖
  have hΦ_smooth : ContDiff ℝ (∞ : WithTop ℕ∞) Φ := by
    rw [contDiff_iff_contDiffAt]
    intro ξ
    by_cases hξ : ξ = 0
    · have heq : Φ =ᶠ[nhds (0 : Space d)] fun _ => (0 : ℂ) := by
        filter_upwards [Metric.isOpen_ball.mem_nhds
          (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 2))] with y hy
        rw [Metric.mem_ball, dist_zero_right] at hy
        dsimp [Φ]
        by_contra hne
        have h1 := (hχ_supp (subset_tsupport χ hne)).1
        linarith
      rw [hξ]
      exact contDiffAt_const.congr_of_eventuallyEq heq
    · exact hχ_smooth.contDiffAt.comp ξ (contDiffAt_id.norm ℝ hξ)
  have hΦ_cpt : HasCompactSupport Φ := by
    have hsub : tsupport Φ ⊆ Metric.closedBall (0 : Space d) 2 := by
      refine closure_minimal (fun ξ hξ => ?_) Metric.isClosed_closedBall
      rw [Metric.mem_closedBall, dist_zero_right]
      exact le_of_lt (hχ_supp (subset_tsupport χ hξ)).2
    exact (isCompact_closedBall (0 : Space d) 2).of_isClosed_subset (isClosed_tsupport Φ) hsub
  have hΦ_int : Integrable Φ volume := hΦ_smooth.continuous.integrable_of_hasCompactSupport hΦ_cpt
  have hK0_int : Integrable (invFourierTransform Φ) volume :=
    invFourierTransform_integrable_of_contDiff_cpt d Φ hΦ_smooth hΦ_cpt
  have hK0_cont : Continuous (invFourierTransform Φ) :=
    invFourierTransform_continuous_of_integrable d Φ hΦ_int
  set M0 : ℝ := ∫ z : Space d, ‖invFourierTransform Φ z‖
  have hM0_nn : 0 ≤ M0 := integral_nonneg fun _ => norm_nonneg _
  have hK0_lint : (∫⁻ z : Space d, ENNReal.ofReal ‖invFourierTransform Φ z‖) = ENNReal.ofReal M0 :=
    (ofReal_integral_eq_lintegral_ofReal hK0_int.norm (Filter.Eventually.of_forall fun _ => norm_nonneg _)).symm
  have hg_int : Integrable (fun y : Space d => g y) volume := g.integrable
  set Mg : ℝ := ∫ y : Space d, ‖g y‖
  have hMg_nn : 0 ≤ Mg := integral_nonneg fun _ => norm_nonneg _
  have hg_lint : (∫⁻ y : Space d, ENNReal.ofReal ‖g y‖) = ENNReal.ofReal Mg :=
    (ofReal_integral_eq_lintegral_ofReal hg_int.norm (Filter.Eventually.of_forall fun _ => norm_nonneg _)).symm
  obtain ⟨C_H, hCH, hH_lp⟩ := eLpNorm_radialKernelH_le d hd
  refine ⟨C_H * M0 * Mg, by positivity, fun R hR t ht1 => ?_⟩
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht1
  obtain ⟨hm_cont, _⟩ := testMult_continuous_and_bounded d hd χ hχ_smooth.continuous hχ_cpt R hR
  let mR : Space d → ℂ := fun ξ => testMult d hd χ R ‖ξ‖
  have hmR_cont : Continuous mR := hm_cont.comp continuous_norm
  have hmR_cpt : HasCompactSupport mR := by
    have hsub : tsupport mR ⊆ Metric.closedBall (0 : Space d) 2 := by
      refine closure_minimal (fun ξ hξ => ?_) Metric.isClosed_closedBall
      have hχne : χ ‖ξ‖ ≠ 0 := by
        intro h0
        exact hξ (by simp [mR, testMult, h0])
      rw [Metric.mem_closedBall, dist_zero_right]
      exact le_of_lt (hχ_supp (subset_tsupport χ hχne)).2
    exact (isCompact_closedBall (0 : Space d) 2).of_isClosed_subset (isClosed_tsupport mR) hsub
  have hmR_int : Integrable mR volume := hmR_cont.integrable_of_hasCompactSupport hmR_cpt
  let KR : Space d → ℂ := invFourierTransform mR
  have hKR_cont : Continuous KR := invFourierTransform_continuous_of_integrable d mR hmR_int
  have hKR_conv : KR = fun x : Space d => ∫ y : Space d, radialKernelH d R y * invFourierTransform Φ (x - y) := by
    ext x
    have h1 : mR = fun ξ : Space d => Φ ξ * fourierTransform (radialKernelH d R) ξ := by
      ext ξ
      dsimp [mR, Φ, testMult]
      rw [fourierTransform_radialKernelH_radial d hd R ξ]
    dsimp [KR]
    rw [h1, invFourierTransform_mul_fourierTransform_H d R Φ hΦ_int x]
  have hlog_pow_nn : 0 ≤ (Real.log R) ^ (1 / pCrit d) :=
    Real.rpow_nonneg (Real.log_nonneg (by linarith)) _
  have hKR_eLp :
      eLpNorm KR (ENNReal.ofReal (pCrit d)) volume ≤
        ENNReal.ofReal (C_H * M0 * (Real.log R) ^ (1 / pCrit d)) := by
    rw [hKR_conv]
    calc
      eLpNorm (fun x : Space d => ∫ y : Space d, radialKernelH d R y * invFourierTransform Φ (x - y))
          (ENNReal.ofReal (pCrit d)) volume
          ≤ eLpNorm (radialKernelH d R) (ENNReal.ofReal (pCrit d)) volume *
              (∫⁻ z : Space d, ENNReal.ofReal ‖invFourierTransform Φ z‖) :=
            eLpNorm_conv_le d (pCrit_gt_one d hd) (radialKernelH d R) (invFourierTransform Φ)
              (radialKernelH_measurable d R) hK0_cont.measurable
              (invFourierTransform_mul_fourierTransform_continuous d Φ (radialKernelH d R)
                hΦ_int (radialKernelH_integrable d R)).aestronglyMeasurable
      _ ≤ ENNReal.ofReal (C_H * (Real.log R) ^ (1 / pCrit d)) * ENNReal.ofReal M0 := by
            rw [hK0_lint]; gcongr; exact hH_lp R hR
      _ = ENNReal.ofReal (C_H * M0 * (Real.log R) ^ (1 / pCrit d)) := by
            rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
  have hgt_meas : Measurable (fun y : Space d => g (t • y)) :=
    (g.continuous.comp (continuous_const_smul t)).measurable
  have hgt_int : Integrable (fun y : Space d => g (t • y)) volume :=
    integrable_comp_smul_space d ht_pos (fun y => g y) hg_int g.continuous.measurable
  have hdil_eq :
      radialMultiplierDilatedOp (testMult d hd χ R) t g =
        fun x : Space d => ∫ z : Space d, KR z * g (t • (x - z)) := by
    ext x
    unfold radialMultiplierDilatedOp
    rw [invFourierTransform_mul_fourierTransform d mR (fun y => g (t • y)) hmR_int hgt_int x]
    rw [← integral_sub_left_eq_self (μ := volume) (fun z : Space d => KR z * g (t • (x - z))) x]
    congr 1; ext y
    dsimp only [KR]
    rw [sub_sub_cancel, mul_comm]
  have hgt_lint :
      (∫⁻ y : Space d, ENNReal.ofReal ‖g (t • y)‖) =
        ENNReal.ofReal ((t⁻¹) ^ d) * ENNReal.ofReal Mg := by
    rw [lintegral_comp_smul_space d ht_pos (fun y => ENNReal.ofReal ‖g y‖)
      (ENNReal.measurable_ofReal.comp g.continuous.measurable.norm), hg_lint]
  have ht_scale : t ^ ((d : ℝ) / pCrit d) * (t⁻¹) ^ d ≤ 1 := by
    rw [← Real.rpow_natCast (t⁻¹) d, Real.inv_rpow (le_of_lt ht_pos),
      ← Real.rpow_neg (le_of_lt ht_pos), ← Real.rpow_add ht_pos]
    have hexp : (d : ℝ) / pCrit d + -(d : ℝ) ≤ 0 := by
      have hd0 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
      have hdiv : (d : ℝ) / pCrit d ≤ (d : ℝ) := div_le_self hd0 (le_of_lt (pCrit_gt_one d hd))
      linarith
    calc
      t ^ ((d : ℝ) / pCrit d + -(d : ℝ)) ≤ t ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le ht1 hexp
      _ = 1 := Real.rpow_zero t
  have hdil_cont : Continuous (fun x : Space d => ∫ z : Space d, KR z * g (t • (x - z))) := by
    have hswap : (fun x : Space d => ∫ z : Space d, KR z * g (t • (x - z))) =
        fun x : Space d => ∫ y : Space d, g (t • y) * invFourierTransform mR (x - y) := by
      ext x
      rw [← integral_sub_left_eq_self (μ := volume) (fun z : Space d => KR z * g (t • (x - z))) x]
      congr 1; ext y
      dsimp [KR]
      rw [sub_sub_cancel, mul_comm]
    rw [hswap]
    exact invFourierTransform_mul_fourierTransform_continuous d mR (fun y => g (t • y)) hmR_int hgt_int
  rw [hdil_eq]
  calc
    ENNReal.ofReal (t ^ ((d : ℝ) / pCrit d)) *
        eLpNorm (fun x : Space d => ∫ z : Space d, KR z * g (t • (x - z)))
          (ENNReal.ofReal (pCrit d)) volume
        ≤ ENNReal.ofReal (t ^ ((d : ℝ) / pCrit d)) *
            (eLpNorm KR (ENNReal.ofReal (pCrit d)) volume *
              (∫⁻ y : Space d, ENNReal.ofReal ‖g (t • y)‖)) := by
          gcongr
          exact eLpNorm_conv_le d (pCrit_gt_one d hd) KR (fun y => g (t • y))
            hKR_cont.measurable hgt_meas hdil_cont.aestronglyMeasurable
    _ ≤ ENNReal.ofReal (t ^ ((d : ℝ) / pCrit d)) *
          (ENNReal.ofReal (C_H * M0 * (Real.log R) ^ (1 / pCrit d)) *
            (ENNReal.ofReal ((t⁻¹) ^ d) * ENNReal.ofReal Mg)) := by
          rw [hgt_lint]; gcongr
    _ = ENNReal.ofReal ((t ^ ((d : ℝ) / pCrit d) * (t⁻¹) ^ d) *
          (C_H * M0 * Mg * (Real.log R) ^ (1 / pCrit d))) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
    _ ≤ ENNReal.ofReal (1 * (C_H * M0 * Mg * (Real.log R) ^ (1 / pCrit d))) := by
          apply ENNReal.ofReal_le_ofReal
          exact mul_le_mul_of_nonneg_right ht_scale (by positivity)
    _ = ENNReal.ofReal (C_H * M0 * Mg * (Real.log R) ^ (1 / pCrit d)) := by rw [one_mul]

private lemma hasDerivAt_fun_mul {f g : ℝ → ℂ} {f' g' : ℂ} {x : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun y => f y * g y) (f' * g x + f x * g') x :=
  hf.mul hg

private lemma hasDerivAt_fun_add {f g : ℝ → ℂ} {f' g' : ℂ} {x : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun y => f y + g y) (f' + g') x :=
  hf.add hg

private lemma deriv_eq_zero_on_open {U : Set ℝ} (hU : IsOpen U) {G : ℝ → ℂ}
    (hG : ∀ y ∈ U, G y = 0) : ∀ y ∈ U, deriv G y = 0 := by
  intro y hy
  have heq : G =ᶠ[nhds y] fun _ => (0 : ℂ) :=
    Filter.eventually_of_mem (hU.mem_nhds hy) hG
  exact ((hasDerivAt_const y (0 : ℂ)).congr_of_eventuallyEq heq).deriv

private lemma iteratedDeriv_eq_zero_on_open {U : Set ℝ} (hU : IsOpen U) {G : ℝ → ℂ}
    (hG : ∀ y ∈ U, G y = 0) : ∀ (k : ℕ), ∀ y ∈ U, iteratedDeriv k G y = 0 := by
  intro k
  induction k with
  | zero => intro y hy; rw [iteratedDeriv_zero]; exact hG y hy
  | succ k ih =>
    intro y hy
    rw [iteratedDeriv_succ]
    exact deriv_eq_zero_on_open hU ih y hy

private lemma iteratedDeriv_succ_deriv (k : ℕ) (f : ℝ → ℂ) (s : ℝ) :
    iteratedDeriv (k + 1) f s = iteratedDeriv k (deriv f) s := by
  induction k generalizing s with
  | zero =>
    have h0 : iteratedDeriv 0 f = f := by ext x; simp [iteratedDeriv_zero]
    rw [iteratedDeriv_succ, h0, iteratedDeriv_zero]
  | succ k ih =>
    rw [iteratedDeriv_succ]
    have hfun : iteratedDeriv (k + 1) f = iteratedDeriv k (deriv f) := by
      ext x; exact ih x
    rw [hfun, ← iteratedDeriv_succ]

private lemma contDiff_iteratedDeriv_univ {f : ℝ → ℂ}
    (hf : ContDiff ℝ (∞ : WithTop ℕ∞) f) :
    ∀ k : ℕ, ContDiff ℝ (∞ : WithTop ℕ∞) (iteratedDeriv k f) := by
  intro k
  induction k with
  | zero =>
    have heq : iteratedDeriv 0 f = f := by ext x; simp [iteratedDeriv_zero]
    rwa [heq]
  | succ k ih =>
    have heq : iteratedDeriv (k + 1) f = deriv (iteratedDeriv k f) := by
      ext x; simp [iteratedDeriv_succ]
    rw [heq]
    exact contDiffOn_univ.mp
      (ih.contDiffOn.deriv_of_isOpen isOpen_univ (m := (∞ : WithTop ℕ∞)) (by simp))

private lemma iteratedDeriv_fun_add :
    ∀ (k : ℕ) (F G : ℝ → ℂ),
      ContDiff ℝ (∞ : WithTop ℕ∞) F → ContDiff ℝ (∞ : WithTop ℕ∞) G →
      ∀ s : ℝ, iteratedDeriv k (fun u => F u + G u) s =
        iteratedDeriv k F s + iteratedDeriv k G s := by
  intro k
  induction k with
  | zero => intro F G _ _ s; simp [iteratedDeriv_zero]
  | succ k ih =>
    intro F G hF hG s
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ]
    have hfun : iteratedDeriv k (fun u => F u + G u) =
        fun u => iteratedDeriv k F u + iteratedDeriv k G u := by
      ext u; exact ih F G hF hG u
    rw [hfun]
    have hFk := contDiff_iteratedDeriv_univ hF k
    have hGk := contDiff_iteratedDeriv_univ hG k
    exact (hasDerivAt_fun_add (hFk.differentiable (by simp) s).hasDerivAt
      (hGk.differentiable (by simp) s).hasDerivAt).deriv

private lemma iteratedDeriv_const_mul_fun (c : ℂ) :
    ∀ (k : ℕ) (f : ℝ → ℂ),
      ContDiff ℝ (∞ : WithTop ℕ∞) f →
      ∀ s : ℝ, iteratedDeriv k (fun u => c * f u) s = c * iteratedDeriv k f s := by
  intro k
  induction k with
  | zero => intro f _ s; simp [iteratedDeriv_zero]
  | succ k ih =>
    intro f hf s
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    have hfun : iteratedDeriv k (fun u => c * f u) = fun u => c * iteratedDeriv k f u := by
      ext u; exact ih f hf u
    rw [hfun]
    have hfk := contDiff_iteratedDeriv_univ hf k
    exact ((hfk.differentiable (by simp) s).hasDerivAt.const_mul c).deriv

private lemma norm_iteratedDeriv_mul_le :
    ∀ (k : ℕ) (f g : ℝ → ℂ),
      ContDiff ℝ (∞ : WithTop ℕ∞) f → ContDiff ℝ (∞ : WithTop ℕ∞) g →
      ∀ (s B : ℝ), 0 ≤ B →
        (∀ j ≤ k, ‖iteratedDeriv j f s‖ * ‖iteratedDeriv (k - j) g s‖ ≤ B) →
        ‖iteratedDeriv k (fun u => f u * g u) s‖ ≤ (2 : ℝ) ^ k * B := by
  intro k
  induction k with
  | zero =>
    intro f g _ _ s B _ hB
    rw [iteratedDeriv_zero, pow_zero, one_mul, norm_mul]
    simpa [iteratedDeriv_zero] using hB 0 le_rfl
  | succ k ih =>
    intro f g hf hg s B hB_nn hB
    have hf' : ContDiff ℝ (∞ : WithTop ℕ∞) (deriv f) := by
      have h1 : iteratedDeriv 1 f = deriv f := by ext x; simp [iteratedDeriv_one]
      simpa [h1] using contDiff_iteratedDeriv_univ hf 1
    have hg' : ContDiff ℝ (∞ : WithTop ℕ∞) (deriv g) := by
      have h1 : iteratedDeriv 1 g = deriv g := by ext x; simp [iteratedDeriv_one]
      simpa [h1] using contDiff_iteratedDeriv_univ hg 1
    have hderiv : deriv (fun u => f u * g u) = fun u => deriv f u * g u + f u * deriv g u := by
      ext u
      exact (hasDerivAt_fun_mul (hf.differentiable (by simp) u).hasDerivAt
        (hg.differentiable (by simp) u).hasDerivAt).deriv
    rw [iteratedDeriv_succ_deriv, hderiv,
      iteratedDeriv_fun_add k _ _ (hf'.mul hg) (hf.mul hg') s]
    have h1 : ‖iteratedDeriv k (fun u => deriv f u * g u) s‖ ≤ (2 : ℝ) ^ k * B := by
      apply ih (deriv f) g hf' hg s B hB_nn
      intro j hj
      rw [← iteratedDeriv_succ_deriv]
      have hsub : k - j = (k + 1) - (j + 1) := by omega
      rw [hsub]
      exact hB (j + 1) (by omega)
    have h2 : ‖iteratedDeriv k (fun u => f u * deriv g u) s‖ ≤ (2 : ℝ) ^ k * B := by
      apply ih f (deriv g) hf hg' s B hB_nn
      intro j hj
      rw [← iteratedDeriv_succ_deriv]
      have hsub : k - j + 1 = (k + 1) - j := by omega
      rw [hsub]
      exact hB j (by omega)
    calc
      ‖iteratedDeriv k (fun u => deriv f u * g u) s +
          iteratedDeriv k (fun u => f u * deriv g u) s‖
          ≤ ‖iteratedDeriv k (fun u => deriv f u * g u) s‖ +
            ‖iteratedDeriv k (fun u => f u * deriv g u) s‖ := norm_add_le _ _
      _ ≤ (2 : ℝ) ^ k * B + (2 : ℝ) ^ k * B := add_le_add h1 h2
      _ = (2 : ℝ) ^ (k + 1) * B := by rw [pow_succ]; ring

private lemma schwartz_pow_mul_norm_bdd (d : ℕ) (f : SchwartzMap (Space d) ℂ) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Space d, ‖x‖ ^ k * ‖f x‖ ≤ C := by
  obtain ⟨C, hC⟩ := f.decay' k 0
  refine ⟨max C 0, le_max_right _ _, fun x => ?_⟩
  have hx := hC x
  rw [norm_iteratedFDeriv_zero] at hx
  exact le_trans hx (le_max_left _ _)

open LineDeriv in
private lemma schwartz_fourierInv_lineDeriv_apply (d : ℕ)
    (f : SchwartzMap (Space d) ℂ) (m z : Space d) :
    (𝓕⁻ (∂_{m} f) : SchwartzMap (Space d) ℂ) z =
      -(2 * (Real.pi : ℂ) * Complex.I) * ((inner ℝ z m : ℝ) : ℂ) * (𝓕⁻ f : SchwartzMap (Space d) ℂ) z := by
  calc
    (𝓕⁻ (∂_{m} f) : SchwartzMap (Space d) ℂ) z
        = (-(2 * (Real.pi : ℂ) * Complex.I) •
            SchwartzMap.smulLeftCLM ℂ (inner ℝ · m) (𝓕⁻ f : SchwartzMap (Space d) ℂ) : SchwartzMap (Space d) ℂ) z := by
          rw [SchwartzMap.fourierInv_lineDerivOp_eq f m]
    _ = -(2 * (Real.pi : ℂ) * Complex.I) * ((inner ℝ z m : ℝ) : ℂ) * (𝓕⁻ f : SchwartzMap (Space d) ℂ) z := by
          have htg : (inner ℝ · m).HasTemperateGrowth := by fun_prop
          simp [htg, Complex.real_smul] <;> ring

open LineDeriv in
private lemma schwartz_fourierInv_iter_lineDeriv_apply (d : ℕ) (m z : Space d) :
    ∀ (k : ℕ) (f : SchwartzMap (Space d) ℂ),
      (𝓕⁻ ((fun h : SchwartzMap (Space d) ℂ => ∂_{m} h)^[k] f) : SchwartzMap (Space d) ℂ) z =
        (-(2 * (Real.pi : ℂ) * Complex.I)) ^ k * (((inner ℝ z m : ℝ) : ℂ) ^ k) *
          (𝓕⁻ f : SchwartzMap (Space d) ℂ) z := by
  intro k
  induction k with
  | zero => intro f; simp
  | succ k ih =>
    intro f
    rw [Function.iterate_succ_apply', schwartz_fourierInv_lineDeriv_apply, ih, pow_succ, pow_succ]
    ring

open LineDeriv in
private lemma schwartz_fourierInv_iter_lineDeriv_norm_le (d : ℕ) (m z : Space d)
    (k : ℕ) (f : SchwartzMap (Space d) ℂ) :
    |inner ℝ z m| ^ k * ‖(𝓕⁻ f : SchwartzMap (Space d) ℂ) z‖ ≤
      (2 * Real.pi)⁻¹ ^ k *
        ∫ ξ : Space d, ‖(((fun h : SchwartzMap (Space d) ℂ => ∂_{m} h)^[k] f) : Space d → ℂ) ξ‖ := by
  have heq := schwartz_fourierInv_iter_lineDeriv_apply d m z k f
  have hnorm_eq :
      ‖(𝓕⁻ ((fun h : SchwartzMap (Space d) ℂ => ∂_{m} h)^[k] f) : SchwartzMap (Space d) ℂ) z‖ =
        (2 * Real.pi) ^ k * (|inner ℝ z m| ^ k * ‖(𝓕⁻ f : SchwartzMap (Space d) ℂ) z‖) := by
    rw [heq, norm_mul, norm_mul, norm_pow, norm_pow, norm_neg, norm_mul, norm_mul,
      Complex.norm_I, mul_one, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
      Complex.norm_real, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (by norm_num), Real.norm_of_nonneg (le_of_lt Real.pi_pos),
      Real.norm_eq_abs, mul_assoc]
  have hle_int :
      ‖(𝓕⁻ ((fun h : SchwartzMap (Space d) ℂ => ∂_{m} h)^[k] f) : SchwartzMap (Space d) ℂ) z‖ ≤
        ∫ ξ : Space d, ‖(((fun h : SchwartzMap (Space d) ℂ => ∂_{m} h)^[k] f) : Space d → ℂ) ξ‖ := by
    rw [schwartz_fourierInv_eq]
    unfold invFourierTransform
    calc
      ‖∫ ξ : Space d, (((fun h : SchwartzMap (Space d) ℂ => ∂_{m} h)^[k] f) : Space d → ℂ) ξ *
          ePhase (inner ℝ z ξ)‖
          ≤ ∫ ξ : Space d, ‖(((fun h : SchwartzMap (Space d) ℂ => ∂_{m} h)^[k] f) : Space d → ℂ) ξ *
              ePhase (inner ℝ z ξ)‖ := norm_integral_le_integral_norm _
      _ = ∫ ξ : Space d, ‖(((fun h : SchwartzMap (Space d) ℂ => ∂_{m} h)^[k] f) : Space d → ℂ) ξ‖ := by
            congr 1; ext ξ; rw [norm_mul, ePhase_norm, mul_one]
  rw [hnorm_eq] at hle_int
  have h2pi_pos : 0 < (2 * Real.pi) ^ k := by positivity
  calc
    |inner ℝ z m| ^ k * ‖(𝓕⁻ f : SchwartzMap (Space d) ℂ) z‖
        = (2 * Real.pi)⁻¹ ^ k * ((2 * Real.pi) ^ k * (|inner ℝ z m| ^ k * ‖(𝓕⁻ f : SchwartzMap (Space d) ℂ) z‖)) := by
          rw [inv_pow, ← mul_assoc, inv_mul_cancel₀ (ne_of_gt h2pi_pos), one_mul]
    _ ≤ (2 * Real.pi)⁻¹ ^ k *
          ∫ ξ : Space d, ‖(((fun h : SchwartzMap (Space d) ℂ => ∂_{m} h)^[k] f) : Space d → ℂ) ξ‖ :=
        mul_le_mul_of_nonneg_left hle_int (by positivity)

open LineDeriv in
private lemma schwartz_iter_lineDeriv_eq_iteratedDeriv (d : ℕ) (m : Space d) :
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
        fun u : ℝ => (((fun h : SchwartzMap (Space d) ℂ => ∂_{m} h)^[k] f) : Space d → ℂ) (ξ + u • m) := by
      ext u; exact ih f ξ u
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

open LineDeriv in
private lemma schwartz_iter_lineDeriv_scale (d : ℕ) (m : Space d) (c : ℝ) :
    ∀ (k : ℕ) (f : SchwartzMap (Space d) ℂ) (ξ : Space d) (s : ℝ),
      iteratedDeriv k (fun u : ℝ => (f : Space d → ℂ) (c • ξ + (c * u) • m)) s =
        ((c : ℂ) ^ k) *
          (((fun h : SchwartzMap (Space d) ℂ => ∂_{m} h)^[k] f) : Space d → ℂ) (c • ξ + (c * s) • m) := by
  intro k
  induction k with
  | zero => intro f ξ s; simp [iteratedDeriv_zero]
  | succ k ih =>
    intro f ξ s
    rw [iteratedDeriv_succ]
    have hfun : iteratedDeriv k (fun u : ℝ => (f : Space d → ℂ) (c • ξ + (c * u) • m)) =
        fun u : ℝ => ((c : ℂ) ^ k) *
          (((fun h : SchwartzMap (Space d) ℂ => ∂_{m} h)^[k] f) : Space d → ℂ) (c • ξ + (c * u) • m) := by
      ext u; exact ih f ξ u
    rw [hfun, Function.iterate_succ_apply']
    set h : SchwartzMap (Space d) ℂ := (fun g : SchwartzMap (Space d) ℂ => ∂_{m} g)^[k] f
    have hlin : HasDerivAt (fun u : ℝ => c • ξ + (c * u) • m) (c • m) s := by
      simpa [mul_one] using (((hasDerivAt_id s).const_mul c).smul_const m).const_add (c • ξ)
    have hfderiv : HasFDerivAt (h : Space d → ℂ)
        (fderiv ℝ (h : Space d → ℂ) (c • ξ + (c * s) • m)) (c • ξ + (c * s) • m) :=
      ((h.smooth (⊤ : ℕ∞)).differentiable (by simp) _).hasFDerivAt
    have hcomp : HasDerivAt (fun u : ℝ => ((c : ℂ) ^ k) * (h : Space d → ℂ) (c • ξ + (c * u) • m))
        (((c : ℂ) ^ k) * (fderiv ℝ (h : Space d → ℂ) (c • ξ + (c * s) • m) (c • m))) s := by
      simpa [Function.comp_def] using (hfderiv.comp_hasDerivAt s hlin).const_mul ((c : ℂ) ^ k)
    rw [hcomp.deriv, map_smul, Complex.real_smul, SchwartzMap.lineDerivOp_apply_eq_fderiv, pow_succ]
    ring

private lemma lintegral_one_add_norm_inv_pow_le (d : ℕ) :
    ∃ C_d : ℝ, 0 ≤ C_d ∧
      (∫⁻ z : Space d, ENNReal.ofReal ((1 + ‖z‖) ^ (-((d + 1 : ℕ) : ℝ)))) ≤ ENNReal.ofReal C_d := by
  have hvol_lt : volume (Metric.ball (0 : Space d) 1) < ⊤ :=
    lt_of_le_of_lt (measure_mono Metric.ball_subset_closedBall)
      (isCompact_closedBall (0 : Space d) 1).measure_lt_top
  set V₀ : ℝ := (volume (Metric.ball (0 : Space d) 1)).toReal
  have hV₀_nn : 0 ≤ V₀ := ENNReal.toReal_nonneg
  have hV₀_eq : ENNReal.ofReal V₀ = volume (Metric.ball (0 : Space d) 1) :=
    ENNReal.ofReal_toReal (ne_of_lt hvol_lt)
  have hball_vol : ∀ r : ℝ, 0 < r →
      volume (Metric.ball (0 : Space d) r) = ENNReal.ofReal (r ^ d * V₀) := by
    intro r hr
    have hfin : Module.finrank ℝ (Space d) = d := by simp
    rw [Measure.addHaar_ball_of_pos volume (0 : Space d) hr, hfin, ← hV₀_eq,
      ← ENNReal.ofReal_mul (pow_nonneg (le_of_lt hr) d)]
  refine ⟨2 * ((2 : ℝ) ^ d * V₀), by positivity, ?_⟩
  let h : ℕ → Space d → ℝ≥0∞ := fun k z =>
    (Metric.ball (0 : Space d) ((2 : ℝ) ^ (k + 1))).indicator
      (fun _ => ENNReal.ofReal ((((2 : ℝ) ^ k) ^ (d + 1))⁻¹)) z
  have hh_meas : ∀ k : ℕ, Measurable (h k) := fun k =>
    measurable_const.indicator Metric.isOpen_ball.measurableSet
  have hh_int : ∀ k : ℕ,
      ∫⁻ z : Space d, h k z = ENNReal.ofReal ((2 : ℝ) ^ d * V₀) * (ENNReal.ofReal (1 / 2 : ℝ)) ^ k := by
    intro k
    dsimp [h]
    rw [lintegral_indicator Metric.isOpen_ball.measurableSet, lintegral_const,
      Measure.restrict_apply_univ, hball_vol _ (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_pow (by norm_num),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have h2k : (2 : ℝ) ^ k ≠ 0 := by positivity
    rw [one_div, inv_pow, pow_succ ((2 : ℝ) ^ k) d, pow_succ (2 : ℝ) k, mul_pow]
    field_simp <;> ring
  have hpw : ∀ z : Space d,
      ENNReal.ofReal ((1 + ‖z‖) ^ (-((d + 1 : ℕ) : ℝ))) ≤ ∑' k : ℕ, h k z := by
    intro z
    obtain ⟨k, hk_lo, hk_hi⟩ := exists_dyadic_shell (1 + ‖z‖) (by linarith [norm_nonneg z])
    have hmem : z ∈ Metric.ball (0 : Space d) ((2 : ℝ) ^ (k + 1)) := by
      rw [Metric.mem_ball, dist_zero_right]
      linarith
    have hle : (1 + ‖z‖) ^ (-((d + 1 : ℕ) : ℝ)) ≤ (((2 : ℝ) ^ k) ^ (d + 1))⁻¹ := by
      rw [Real.rpow_neg (by linarith [norm_nonneg z]), Real.rpow_natCast]
      exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) hk_lo (d + 1))
    have hhk : ENNReal.ofReal ((1 + ‖z‖) ^ (-((d + 1 : ℕ) : ℝ))) ≤ h k z := by
      dsimp [h]
      rw [Set.indicator_of_mem hmem]
      exact ENNReal.ofReal_le_ofReal hle
    let hz_seq : ℕ → ℝ≥0∞ := fun j => h j z
    have htsum_le : hz_seq k ≤ ∑' j : ℕ, hz_seq j := ENNReal.le_tsum k
    exact le_trans hhk htsum_le
  have hgeom : ∑' k : ℕ, (ENNReal.ofReal (1 / 2 : ℝ)) ^ k = ENNReal.ofReal 2 := by
    rw [ENNReal.tsum_geometric]
    have hsub : (1 : ℝ≥0∞) - ENNReal.ofReal (1 / 2 : ℝ) = ENNReal.ofReal (1 / 2 : ℝ) := by
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by norm_num)]
      norm_num
    rw [hsub, ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    norm_num
  calc
    (∫⁻ z : Space d, ENNReal.ofReal ((1 + ‖z‖) ^ (-((d + 1 : ℕ) : ℝ))))
        ≤ ∫⁻ z : Space d, ∑' k : ℕ, h k z := lintegral_mono hpw
    _ = ∑' k : ℕ, ∫⁻ z : Space d, h k z := lintegral_tsum (fun k => (hh_meas k).aemeasurable)
    _ = ∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ d * V₀) * (ENNReal.ofReal (1 / 2 : ℝ)) ^ k := by
          simp_rw [hh_int]
    _ = ENNReal.ofReal ((2 : ℝ) ^ d * V₀) * ∑' k : ℕ, (ENNReal.ofReal (1 / 2 : ℝ)) ^ k :=
          ENNReal.tsum_mul_left
    _ = ENNReal.ofReal ((2 : ℝ) ^ d * V₀) * ENNReal.ofReal 2 := by rw [hgeom]
    _ = ENNReal.ofReal (2 * ((2 : ℝ) ^ d * V₀)) := by
          rw [← ENNReal.ofReal_mul (by positivity), mul_comm]

open LineDeriv in
/-- Uniform `L¹` bound for the small-dilation frequency-localized kernel `ℱ⁻¹[χ(|·|) ℱ[g(t ·)]]`. -/
private lemma q3_small_t_kernel_L1_bound (d : ℕ) (hd : 3 ≤ d)
    (g : SchwartzMap (Space d) ℂ)
    (χ : ℝ → ℂ) (hχ_smooth : ContDiff ℝ (∞ : WithTop ℕ∞) χ)
    (hχ_cpt : HasCompactSupport χ) (hχ_supp : tsupport χ ⊆ Ioo (1 / 2 : ℝ) 2) :
    ∃ C_M : ℝ, 0 ≤ C_M ∧ ∀ t : ℝ, 0 < t → t < 1 →
      (∫⁻ z : Space d,
        ENNReal.ofReal ‖invFourierTransform
          (fun ξ : Space d => χ ‖ξ‖ * fourierTransform (fun y : Space d => g (t • y)) ξ) z‖) ≤
        ENNReal.ofReal C_M := by
  let Φ : Space d → ℂ := fun ξ => χ ‖ξ‖
  have hΦ_smooth : ContDiff ℝ (∞ : WithTop ℕ∞) Φ := by
    rw [contDiff_iff_contDiffAt]
    intro ξ
    by_cases hξ : ξ = 0
    · have heq : Φ =ᶠ[nhds (0 : Space d)] fun _ => (0 : ℂ) := by
        filter_upwards [Metric.isOpen_ball.mem_nhds
          (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 2))] with y hy
        rw [Metric.mem_ball, dist_zero_right] at hy
        dsimp [Φ]
        by_contra hne
        have h1 := (hχ_supp (subset_tsupport χ hne)).1
        linarith
      rw [hξ]
      exact contDiffAt_const.congr_of_eventuallyEq heq
    · exact hχ_smooth.contDiffAt.comp ξ (contDiffAt_id.norm ℝ hξ)
  have hΦ_ann : tsupport Φ ⊆ {ξ : Space d | (1 / 2 : ℝ) ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ 2} := by
    have hclosed : IsClosed {ξ : Space d | (1 / 2 : ℝ) ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ 2} :=
      (isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const)
    refine closure_minimal (fun ξ hξ => ?_) hclosed
    have hmem := hχ_supp (subset_tsupport χ hξ)
    exact ⟨le_of_lt hmem.1, le_of_lt hmem.2⟩
  have hΦ_sub_ball : tsupport Φ ⊆ Metric.closedBall (0 : Space d) 2 := fun ξ hξ => by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (hΦ_ann hξ).2
  have hΦ_cpt : HasCompactSupport Φ :=
    (isCompact_closedBall (0 : Space d) 2).of_isClosed_subset (isClosed_tsupport Φ) hΦ_sub_ball
  let Φs : SchwartzMap (Space d) ℂ := hΦ_cpt.toSchwartzMap hΦ_smooth
  let gh : SchwartzMap (Space d) ℂ := 𝓕 g
  have hgt_ft : ∀ t : ℝ, 0 < t → ∀ ξ : Space d,
      fourierTransform (fun y : Space d => g (t • y)) ξ =
        (((t⁻¹) ^ d : ℝ) : ℂ) * gh (t⁻¹ • ξ) := by
    intro t ht0 ξ
    rw [show gh (t⁻¹ • ξ) = fourierTransform (fun y => g y) (t⁻¹ • ξ) from
      schwartz_fourier_eq d g (t⁻¹ • ξ)]
    unfold fourierTransform
    have hfun : (fun y : Space d => g (t • y) * ePhase (-inner ℝ y ξ)) =
        (fun y : Space d => (fun w : Space d => g w * ePhase (-inner ℝ w (t⁻¹ • ξ))) (t • y)) := by
      ext y
      dsimp only
      congr 3
      rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc,
        mul_inv_cancel₀ (ne_of_gt ht0), one_mul]
    rw [hfun]
    exact integral_comp_smul_space d ht0 _
      (g.continuous.mul (ePhase_continuous.comp (continuous_id.inner continuous_const).neg)).measurable
  have hMt_sch : ∀ t : ℝ, 0 < t →
      ContDiff ℝ (∞ : WithTop ℕ∞)
        (fun ξ : Space d => χ ‖ξ‖ * fourierTransform (fun y : Space d => g (t • y)) ξ) ∧
      HasCompactSupport
        (fun ξ : Space d => χ ‖ξ‖ * fourierTransform (fun y : Space d => g (t • y)) ξ) := by
    intro t ht0
    have hEq : (fun ξ : Space d => χ ‖ξ‖ * fourierTransform (fun y : Space d => g (t • y)) ξ) =
        fun ξ : Space d => Φ ξ * ((((t⁻¹) ^ d : ℝ) : ℂ) * gh (t⁻¹ • ξ)) := by
      ext ξ
      dsimp [Φ]
      rw [hgt_ft t ht0 ξ]
    refine ⟨?_, ?_⟩
    · rw [hEq]
      exact hΦ_smooth.mul
        (contDiff_const.mul ((gh.smooth (⊤ : ℕ∞)).comp (contDiff_const_smul_fun t⁻¹ contDiff_id)))
    · have hsub : tsupport (fun ξ : Space d => χ ‖ξ‖ * fourierTransform (fun y : Space d => g (t • y)) ξ) ⊆
          Metric.closedBall (0 : Space d) 2 := by
        refine closure_minimal (fun ξ hξ => ?_) Metric.isClosed_closedBall
        have hχne : χ ‖ξ‖ ≠ 0 := by
          intro h0
          exact hξ (by simp [h0])
        rw [Metric.mem_closedBall, dist_zero_right]
        exact le_of_lt (hχ_supp (subset_tsupport χ hχne)).2
      exact (isCompact_closedBall (0 : Space d) 2).of_isClosed_subset (isClosed_tsupport _) hsub
  let Mts : ∀ t : ℝ, 0 < t → SchwartzMap (Space d) ℂ := fun t ht0 =>
    (hMt_sch t ht0).2.toSchwartzMap (hMt_sch t ht0).1
  have hL1_dir : ∀ (m : Space d) (k : ℕ),
      ∃ C_mk : ℝ, 0 ≤ C_mk ∧ ∀ (t : ℝ) (ht0 : 0 < t), t < 1 →
        ∫ ξ : Space d,
          ‖(((fun h : SchwartzMap (Space d) ℂ => ∂_{m} h)^[k] (Mts t ht0)) : Space d → ℂ) ξ‖ ≤ C_mk := by
    intro m k
    have hA_ex : ∀ j : ℕ, ∃ A : ℝ, 0 ≤ A ∧
        ∀ ξ : Space d, ‖(((fun h : SchwartzMap (Space d) ℂ => ∂_{m} h)^[j] Φs) : Space d → ℂ) ξ‖ ≤ A := by
      intro j
      obtain ⟨A, hA_nn, hA⟩ :=
        schwartz_pow_mul_norm_bdd d ((fun h : SchwartzMap (Space d) ℂ => ∂_{m} h)^[j] Φs) 0
      refine ⟨A, hA_nn, fun ξ => ?_⟩
      simpa using hA ξ
    choose A hA_nn hA using hA_ex
    have hS_ex : ∀ r : ℕ, ∃ S : ℝ, 0 ≤ S ∧
        ∀ η : Space d, ‖η‖ ^ (d + r) *
          ‖(((fun h : SchwartzMap (Space d) ℂ => ∂_{m} h)^[r] gh) : Space d → ℂ) η‖ ≤ S :=
      fun r => schwartz_pow_mul_norm_bdd d ((fun h : SchwartzMap (Space d) ℂ => ∂_{m} h)^[r] gh) (d + r)
    choose S hS_nn hS using hS_ex
    set B_k : ℝ := ∑ j ∈ Finset.range (k + 1), A j * ((2 : ℝ) ^ (d + (k - j)) * S (k - j))
    have hBk_nn : 0 ≤ B_k := Finset.sum_nonneg fun j _ => by
      have := hA_nn j
      have := hS_nn (k - j)
      positivity
    set V2 : ℝ := (volume (Metric.closedBall (0 : Space d) 2)).toReal
    have hV2_nn : 0 ≤ V2 := ENNReal.toReal_nonneg
    refine ⟨V2 * ((2 : ℝ) ^ k * B_k), by positivity, fun t ht0 _ => ?_⟩
    have hpt_le : ∀ ξ : Space d,
        ‖(((fun h : SchwartzMap (Space d) ℂ => ∂_{m} h)^[k] (Mts t ht0)) : Space d → ℂ) ξ‖ ≤
          (Metric.closedBall (0 : Space d) 2).indicator (fun _ => (2 : ℝ) ^ k * B_k) ξ := by
      intro ξ
      by_cases hξ : ξ ∈ tsupport Φ
      · rw [Set.indicator_of_mem (hΦ_sub_ball hξ)]
        have hξ_lo : (1 / 2 : ℝ) ≤ ‖ξ‖ := (hΦ_ann hξ).1
        have hiter_eq := schwartz_iter_lineDeriv_eq_iteratedDeriv d m k (Mts t ht0) ξ 0
        rw [zero_smul, add_zero] at hiter_eq
        rw [← hiter_eq]
        let f₁ : ℝ → ℂ := fun u => (Φs : Space d → ℂ) (ξ + u • m)
        let f₂ : ℝ → ℂ := fun u => (((t⁻¹) ^ d : ℝ) : ℂ) *
          (gh : Space d → ℂ) (t⁻¹ • ξ + (t⁻¹ * u) • m)
        have hf₁_sm : ContDiff ℝ (∞ : WithTop ℕ∞) f₁ :=
          hΦ_smooth.comp (contDiff_const.add (contDiff_smul_const_fun m contDiff_id))
        have hf₂_sm : ContDiff ℝ (∞ : WithTop ℕ∞) f₂ :=
          contDiff_const.mul ((gh.smooth (⊤ : ℕ∞)).comp
            (contDiff_const.add (contDiff_smul_const_fun m (contDiff_const.mul contDiff_id))))
        have hfun_mul : (fun u : ℝ => ((Mts t ht0) : Space d → ℂ) (ξ + u • m)) =
            fun u : ℝ => f₁ u * f₂ u := by
          ext u
          change Φ (ξ + u • m) * fourierTransform (fun y : Space d => g (t • y)) (ξ + u • m) =
            f₁ u * f₂ u
          rw [hgt_ft t ht0 (ξ + u • m), smul_add, smul_smul]
          rfl
        rw [hfun_mul]
        apply norm_iteratedDeriv_mul_le k f₁ f₂ hf₁_sm hf₂_sm 0 B_k hBk_nn
        intro j hj
        set r : ℕ := k - j
        have h1 : ‖iteratedDeriv j f₁ 0‖ ≤ A j := by
          have heq := schwartz_iter_lineDeriv_eq_iteratedDeriv d m j Φs ξ 0
          rw [zero_smul, add_zero] at heq
          rw [heq]
          exact hA j ξ
        have h2 : ‖iteratedDeriv r f₂ 0‖ ≤ (2 : ℝ) ^ (d + r) * S r := by
          have hscale_sm : ContDiff ℝ (∞ : WithTop ℕ∞)
              (fun u : ℝ => (gh : Space d → ℂ) (t⁻¹ • ξ + (t⁻¹ * u) • m)) :=
            (gh.smooth (⊤ : ℕ∞)).comp
              (contDiff_const.add (contDiff_smul_const_fun m (contDiff_const.mul contDiff_id)))
          have heq1 : iteratedDeriv r f₂ 0 = (((t⁻¹) ^ d : ℝ) : ℂ) *
              iteratedDeriv r (fun u : ℝ => (gh : Space d → ℂ) (t⁻¹ • ξ + (t⁻¹ * u) • m)) 0 :=
            iteratedDeriv_const_mul_fun (((t⁻¹) ^ d : ℝ) : ℂ) r _ hscale_sm 0
          have heq2 := schwartz_iter_lineDeriv_scale d m t⁻¹ r gh ξ 0
          rw [mul_zero, zero_smul, add_zero] at heq2
          rw [heq1, heq2, norm_mul, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real,
            Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
            ← mul_assoc, ← pow_add]
          have ht_le_norm : t⁻¹ ≤ 2 * ‖t⁻¹ • ξ‖ := by
            rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt ht0))]
            have hmul := mul_le_mul_of_nonneg_left hξ_lo (inv_nonneg.mpr (le_of_lt ht0))
            linarith
          calc
            (t⁻¹) ^ (d + r) *
                ‖(((fun h : SchwartzMap (Space d) ℂ => ∂_{m} h)^[r] gh) : Space d → ℂ) (t⁻¹ • ξ)‖
                ≤ (2 * ‖t⁻¹ • ξ‖) ^ (d + r) *
                    ‖(((fun h : SchwartzMap (Space d) ℂ => ∂_{m} h)^[r] gh) : Space d → ℂ) (t⁻¹ • ξ)‖ :=
                  mul_le_mul_of_nonneg_right
                    (pow_le_pow_left₀ (by positivity) ht_le_norm (d + r)) (norm_nonneg _)
            _ = (2 : ℝ) ^ (d + r) * (‖t⁻¹ • ξ‖ ^ (d + r) *
                    ‖(((fun h : SchwartzMap (Space d) ℂ => ∂_{m} h)^[r] gh) : Space d → ℂ) (t⁻¹ • ξ)‖) := by
                  rw [mul_pow, mul_assoc]
            _ ≤ (2 : ℝ) ^ (d + r) * S r :=
                  mul_le_mul_of_nonneg_left (hS r (t⁻¹ • ξ)) (by positivity)
        have hterm_le : A j * ((2 : ℝ) ^ (d + r) * S r) ≤ B_k := by
          dsimp [B_k, r]
          exact Finset.single_le_sum (f := fun i => A i * ((2 : ℝ) ^ (d + (k - i)) * S (k - i)))
            (fun i _ => by have := hA_nn i; have := hS_nn (k - i); positivity)
            (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
        exact le_trans (mul_le_mul h1 h2 (norm_nonneg _) (hA_nn j)) hterm_le
      · have h0 : (((fun h : SchwartzMap (Space d) ℂ => ∂_{m} h)^[k] (Mts t ht0)) : Space d → ℂ) ξ = 0 := by
          have hiter_eq := schwartz_iter_lineDeriv_eq_iteratedDeriv d m k (Mts t ht0) ξ 0
          rw [zero_smul, add_zero] at hiter_eq
          rw [← hiter_eq]
          let U : Set ℝ := {u : ℝ | ξ + u • m ∈ (tsupport Φ)ᶜ}
          have hU_open : IsOpen U :=
            (isClosed_tsupport Φ).isOpen_compl.preimage
              (continuous_const.add (continuous_id.smul continuous_const))
          have h0_mem : (0 : ℝ) ∈ U := by simpa [U] using hξ
          have hG0 : ∀ u ∈ U, ((Mts t ht0) : Space d → ℂ) (ξ + u • m) = 0 := by
            intro u hu
            have hΦ0 : Φ (ξ + u • m) = 0 := by
              by_contra hne
              exact hu (subset_tsupport Φ hne)
            change Φ (ξ + u • m) * fourierTransform (fun y : Space d => g (t • y)) (ξ + u • m) = 0
            rw [hΦ0, zero_mul]
          exact iteratedDeriv_eq_zero_on_open hU_open hG0 k 0 h0_mem
        rw [h0, norm_zero]
        exact Set.indicator_nonneg (fun _ _ => by positivity) ξ
    have hdom_int : Integrable
        ((Metric.closedBall (0 : Space d) 2).indicator (fun _ => (2 : ℝ) ^ k * B_k)) volume := by
      rw [integrable_indicator_iff Metric.isClosed_closedBall.measurableSet]
      haveI : IsFiniteMeasure (volume.restrict (Metric.closedBall (0 : Space d) 2)) :=
        ⟨by
          rw [Measure.restrict_apply_univ]
          exact (isCompact_closedBall (0 : Space d) 2).measure_lt_top⟩
      exact integrable_const _
    calc
      ∫ ξ : Space d,
          ‖(((fun h : SchwartzMap (Space d) ℂ => ∂_{m} h)^[k] (Mts t ht0)) : Space d → ℂ) ξ‖
          ≤ ∫ ξ : Space d,
              (Metric.closedBall (0 : Space d) 2).indicator (fun _ => (2 : ℝ) ^ k * B_k) ξ :=
            integral_mono (((fun h : SchwartzMap (Space d) ℂ => ∂_{m} h)^[k] (Mts t ht0)).integrable.norm)
              hdom_int hpt_le
      _ = V2 * ((2 : ℝ) ^ k * B_k) := by
            rw [integral_indicator Metric.isClosed_closedBall.measurableSet,
              setIntegral_const, smul_eq_mul, Measure.real_def]
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  obtain ⟨C0, hC0_nn, hC0⟩ := hL1_dir 0 0
  have hCi_ex : ∀ i : Fin d, ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : ℝ) (ht0 : 0 < t), t < 1 →
      ∫ ξ : Space d,
        ‖(((fun h : SchwartzMap (Space d) ℂ => ∂_{b i} h)^[d + 1] (Mts t ht0)) : Space d → ℂ) ξ‖ ≤ C :=
    fun i => hL1_dir (b i) (d + 1)
  choose Ci hCi_nn hCi using hCi_ex
  set C_tot : ℝ := C0 + (d : ℝ) ^ (d + 1) * (2 * Real.pi)⁻¹ ^ (d + 1) * ∑ i : Fin d, Ci i
  have hSumCi_nn : 0 ≤ ∑ i : Fin d, Ci i := Finset.sum_nonneg fun i _ => hCi_nn i
  have hCtot_nn : 0 ≤ C_tot := by dsimp [C_tot]; positivity
  obtain ⟨C_d, hCd_nn, hCd⟩ := lintegral_one_add_norm_inv_pow_le d
  refine ⟨(2 : ℝ) ^ (d + 1) * C_tot * C_d, by positivity, fun t ht0 ht1 => ?_⟩
  have hnorm_coord : ∀ z : Space d,
      ‖z‖ ^ (d + 1) ≤ (d : ℝ) ^ (d + 1) * ∑ i : Fin d, |inner ℝ z (b i)| ^ (d + 1) := by
    intro z
    have hsum_norm : ‖z‖ ≤ ∑ i : Fin d, |inner ℝ z (b i)| := by
      calc
        ‖z‖ = ‖∑ i : Fin d, inner ℝ (b i) z • b i‖ := by rw [b.sum_repr' z]
        _ ≤ ∑ i : Fin d, ‖inner ℝ (b i) z • b i‖ := norm_sum_le _ _
        _ = ∑ i : Fin d, |inner ℝ z (b i)| := by
              congr 1; ext i
              rw [norm_smul, Real.norm_eq_abs, b.orthonormal.1 i, mul_one, real_inner_comm]
    have hne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ
      (fun i : Fin d => |inner ℝ z (b i)|) hne
    have hz_le : ‖z‖ ≤ (d : ℝ) * |inner ℝ z (b i₀)| := by
      calc
        ‖z‖ ≤ ∑ i : Fin d, |inner ℝ z (b i)| := hsum_norm
        _ ≤ ∑ _i : Fin d, |inner ℝ z (b i₀)| := Finset.sum_le_sum fun i hi => hi₀ i hi
        _ = (d : ℝ) * |inner ℝ z (b i₀)| := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    calc
      ‖z‖ ^ (d + 1) ≤ ((d : ℝ) * |inner ℝ z (b i₀)|) ^ (d + 1) :=
            pow_le_pow_left₀ (norm_nonneg z) hz_le (d + 1)
      _ = (d : ℝ) ^ (d + 1) * |inner ℝ z (b i₀)| ^ (d + 1) := mul_pow _ _ _
      _ ≤ (d : ℝ) ^ (d + 1) * ∑ i : Fin d, |inner ℝ z (b i)| ^ (d + 1) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact Finset.single_le_sum (f := fun i : Fin d => |inner ℝ z (b i)| ^ (d + 1))
              (fun i _ => pow_nonneg (abs_nonneg _) (d + 1)) (Finset.mem_univ i₀)
  have hpt_z : ∀ z : Space d,
      ‖invFourierTransform
          (fun ξ : Space d => χ ‖ξ‖ * fourierTransform (fun y : Space d => g (t • y)) ξ) z‖ ≤
        (2 : ℝ) ^ (d + 1) * C_tot * (1 + ‖z‖) ^ (-((d + 1 : ℕ) : ℝ)) := by
    intro z
    have hMts_inv : (𝓕⁻ (Mts t ht0) : SchwartzMap (Space d) ℂ) z =
        invFourierTransform
          (fun ξ : Space d => χ ‖ξ‖ * fourierTransform (fun y : Space d => g (t • y)) ξ) z :=
      schwartz_fourierInv_eq d (Mts t ht0) z
    have h0 : ‖(𝓕⁻ (Mts t ht0) : SchwartzMap (Space d) ℂ) z‖ ≤ C0 := by
      calc
        ‖(𝓕⁻ (Mts t ht0) : SchwartzMap (Space d) ℂ) z‖
            = ‖invFourierTransform (fun ξ => (Mts t ht0) ξ) z‖ := by rw [schwartz_fourierInv_eq]
        _ ≤ ∫ ξ : Space d, ‖(Mts t ht0) ξ‖ := by
              unfold invFourierTransform
              calc
                ‖∫ ξ : Space d, (Mts t ht0) ξ * ePhase (inner ℝ z ξ)‖
                    ≤ ∫ ξ : Space d, ‖(Mts t ht0) ξ * ePhase (inner ℝ z ξ)‖ :=
                      norm_integral_le_integral_norm _
                _ = ∫ ξ : Space d, ‖(Mts t ht0) ξ‖ := by
                      congr 1; ext ξ; rw [norm_mul, ePhase_norm, mul_one]
        _ ≤ C0 := by simpa using hC0 t ht0 ht1
    have hhi : ∀ i : Fin d,
        |inner ℝ z (b i)| ^ (d + 1) * ‖(𝓕⁻ (Mts t ht0) : SchwartzMap (Space d) ℂ) z‖ ≤
          (2 * Real.pi)⁻¹ ^ (d + 1) * Ci i := fun i =>
      le_trans (schwartz_fourierInv_iter_lineDeriv_norm_le d (b i) z (d + 1) (Mts t ht0))
        (mul_le_mul_of_nonneg_left (hCi i t ht0 ht1) (by positivity))
    have hbound_z : (1 + ‖z‖ ^ (d + 1)) * ‖(𝓕⁻ (Mts t ht0) : SchwartzMap (Space d) ℂ) z‖ ≤ C_tot := by
      calc
        (1 + ‖z‖ ^ (d + 1)) * ‖(𝓕⁻ (Mts t ht0) : SchwartzMap (Space d) ℂ) z‖
            = ‖(𝓕⁻ (Mts t ht0) : SchwartzMap (Space d) ℂ) z‖ +
              ‖z‖ ^ (d + 1) * ‖(𝓕⁻ (Mts t ht0) : SchwartzMap (Space d) ℂ) z‖ := by ring
        _ ≤ C0 + ((d : ℝ) ^ (d + 1) * ∑ i : Fin d, |inner ℝ z (b i)| ^ (d + 1)) *
              ‖(𝓕⁻ (Mts t ht0) : SchwartzMap (Space d) ℂ) z‖ :=
            add_le_add h0 (mul_le_mul_of_nonneg_right (hnorm_coord z) (norm_nonneg _))
        _ = C0 + (d : ℝ) ^ (d + 1) *
              ∑ i : Fin d, |inner ℝ z (b i)| ^ (d + 1) * ‖(𝓕⁻ (Mts t ht0) : SchwartzMap (Space d) ℂ) z‖ := by
            rw [mul_assoc, Finset.sum_mul]
        _ ≤ C0 + (d : ℝ) ^ (d + 1) * ∑ i : Fin d, (2 * Real.pi)⁻¹ ^ (d + 1) * Ci i := by
            apply add_le_add le_rfl
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact Finset.sum_le_sum fun i _ => hhi i
        _ = C_tot := by
            dsimp [C_tot]
            rw [← Finset.mul_sum]
            ring
    have h1z_pow : (1 + ‖z‖) ^ (d + 1) ≤ (2 : ℝ) ^ (d + 1) * (1 + ‖z‖ ^ (d + 1)) := by
      have h := rpow_add_le_two_rpow_mul ((d + 1 : ℕ) : ℝ) 1 ‖z‖ (by positivity) zero_le_one (norm_nonneg z)
      simp only [Real.rpow_natCast, one_pow] at h
      exact h
    have h1z_pos : 0 < 1 + ‖z‖ := by linarith [norm_nonneg z]
    rw [Real.rpow_neg (le_of_lt h1z_pos), Real.rpow_natCast, ← div_eq_mul_inv,
      le_div_iff₀ (by positivity)]
    calc
      ‖invFourierTransform
          (fun ξ : Space d => χ ‖ξ‖ * fourierTransform (fun y : Space d => g (t • y)) ξ) z‖ *
          (1 + ‖z‖) ^ (d + 1)
          ≤ ‖invFourierTransform
              (fun ξ : Space d => χ ‖ξ‖ * fourierTransform (fun y : Space d => g (t • y)) ξ) z‖ *
              ((2 : ℝ) ^ (d + 1) * (1 + ‖z‖ ^ (d + 1))) :=
            mul_le_mul_of_nonneg_left h1z_pow (norm_nonneg _)
      _ = (2 : ℝ) ^ (d + 1) * ((1 + ‖z‖ ^ (d + 1)) * ‖(𝓕⁻ (Mts t ht0) : SchwartzMap (Space d) ℂ) z‖) := by
            rw [hMts_inv]; ring
      _ ≤ (2 : ℝ) ^ (d + 1) * C_tot := mul_le_mul_of_nonneg_left hbound_z (by positivity)
  calc
    (∫⁻ z : Space d,
        ENNReal.ofReal ‖invFourierTransform
          (fun ξ : Space d => χ ‖ξ‖ * fourierTransform (fun y : Space d => g (t • y)) ξ) z‖)
        ≤ ∫⁻ z : Space d,
            ENNReal.ofReal ((2 : ℝ) ^ (d + 1) * C_tot) *
              ENNReal.ofReal ((1 + ‖z‖) ^ (-((d + 1 : ℕ) : ℝ))) :=
          lintegral_mono fun z => by
            rw [← ENNReal.ofReal_mul (by positivity)]
            exact ENNReal.ofReal_le_ofReal (hpt_z z)
    _ = ENNReal.ofReal ((2 : ℝ) ^ (d + 1) * C_tot) *
          ∫⁻ z : Space d, ENNReal.ofReal ((1 + ‖z‖) ^ (-((d + 1 : ℕ) : ℝ))) :=
          lintegral_const_mul _ (ENNReal.measurable_ofReal.comp
            ((measurable_const.add continuous_norm.measurable).pow_const _))
    _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (d + 1) * C_tot) * ENNReal.ofReal C_d := by gcongr
    _ = ENNReal.ofReal ((2 : ℝ) ^ (d + 1) * C_tot * C_d) :=
          (ENNReal.ofReal_mul (by positivity)).symm

/-- `Q3` bound in the small-dilation regime `0 < t < 1` (via Schwartz rapid decay of `ĝ(t⁻¹ ξ)`). -/
private lemma q3_small_t_bound (d : ℕ) (hd : 3 ≤ d)
    (g : SchwartzMap (Space d) ℂ)
    (χ : ℝ → ℂ) (hχ_smooth : ContDiff ℝ (∞ : WithTop ℕ∞) χ)
    (hχ_cpt : HasCompactSupport χ) (hχ_supp : tsupport χ ⊆ Ioo (1 / 2 : ℝ) 2) :
    ∃ C₃b : ℝ, 0 ≤ C₃b ∧ ∀ R : ℝ, 2 ≤ R → ∀ t : ℝ, 0 < t → t < 1 →
      ENNReal.ofReal (t ^ ((d : ℝ) / pCrit d)) *
        eLpNorm (radialMultiplierDilatedOp (testMult d hd χ R) t g)
          (ENNReal.ofReal (pCrit d)) volume ≤
        ENNReal.ofReal (C₃b * (Real.log R) ^ (1 / pCrit d)) := by
  obtain ⟨C_H, hCH, hH_lp⟩ := eLpNorm_radialKernelH_le d hd
  obtain ⟨C_M, hCM, hM_L1⟩ := q3_small_t_kernel_L1_bound d hd g χ hχ_smooth hχ_cpt hχ_supp
  refine ⟨C_H * C_M, by positivity, fun R hR t ht0 ht1 => ?_⟩
  have hgt_int : Integrable (fun y : Space d => g (t • y)) volume :=
    integrable_comp_smul_space d ht0 (fun y => g y) g.integrable g.continuous.measurable
  let Mt : Space d → ℂ := fun ξ => χ ‖ξ‖ * fourierTransform (fun y : Space d => g (t • y)) ξ
  have hMt_cont : Continuous Mt :=
    (hχ_smooth.continuous.comp continuous_norm).mul
      (fourierTransform_continuous_of_integrable d _ hgt_int)
  have hMt_cpt : HasCompactSupport Mt := by
    have hsub : tsupport Mt ⊆ Metric.closedBall (0 : Space d) 2 := by
      refine closure_minimal (fun ξ hξ => ?_) Metric.isClosed_closedBall
      have hχne : χ ‖ξ‖ ≠ 0 := by
        intro h0
        exact hξ (by simp [Mt, h0])
      rw [Metric.mem_closedBall, dist_zero_right]
      exact le_of_lt (hχ_supp (subset_tsupport χ hχne)).2
    exact (isCompact_closedBall (0 : Space d) 2).of_isClosed_subset (isClosed_tsupport Mt) hsub
  have hMt_int : Integrable Mt volume := hMt_cont.integrable_of_hasCompactSupport hMt_cpt
  have hK_cont : Continuous (invFourierTransform Mt) :=
    invFourierTransform_continuous_of_integrable d Mt hMt_int
  have hdil_conv :
      radialMultiplierDilatedOp (testMult d hd χ R) t g =
        fun x : Space d => ∫ y : Space d, radialKernelH d R y * invFourierTransform Mt (x - y) := by
    ext x
    have h1 :
        (fun ξ : Space d => testMult d hd χ R ‖ξ‖ * fourierTransform (fun y => g (t • y)) ξ) =
          fun ξ : Space d => Mt ξ * fourierTransform (radialKernelH d R) ξ := by
      ext ξ
      dsimp [Mt, testMult]
      rw [fourierTransform_radialKernelH_radial d hd R ξ]
      ring
    unfold radialMultiplierDilatedOp
    rw [h1, invFourierTransform_mul_fourierTransform_H d R Mt hMt_int x]
  have ht_le1 : t ^ ((d : ℝ) / pCrit d) ≤ 1 := by
    have hexp_nn : 0 ≤ (d : ℝ) / pCrit d := div_nonneg (Nat.cast_nonneg d) (le_of_lt (pCrit_pos d hd))
    calc
      t ^ ((d : ℝ) / pCrit d) ≤ (1 : ℝ) ^ ((d : ℝ) / pCrit d) :=
        Real.rpow_le_rpow (le_of_lt ht0) (le_of_lt ht1) hexp_nn
      _ = 1 := Real.one_rpow _
  have hlog_pow_nn : 0 ≤ (Real.log R) ^ (1 / pCrit d) :=
    Real.rpow_nonneg (Real.log_nonneg (by linarith)) _
  rw [hdil_conv]
  calc
    ENNReal.ofReal (t ^ ((d : ℝ) / pCrit d)) *
        eLpNorm (fun x : Space d => ∫ y : Space d, radialKernelH d R y * invFourierTransform Mt (x - y))
          (ENNReal.ofReal (pCrit d)) volume
        ≤ ENNReal.ofReal 1 *
            (eLpNorm (radialKernelH d R) (ENNReal.ofReal (pCrit d)) volume *
              (∫⁻ z : Space d, ENNReal.ofReal ‖invFourierTransform Mt z‖)) := by
          gcongr
          exact eLpNorm_conv_le d (pCrit_gt_one d hd) (radialKernelH d R) (invFourierTransform Mt)
            (radialKernelH_measurable d R) hK_cont.measurable
            (invFourierTransform_mul_fourierTransform_continuous d Mt (radialKernelH d R)
              hMt_int (radialKernelH_integrable d R)).aestronglyMeasurable
    _ ≤ ENNReal.ofReal 1 *
          (ENNReal.ofReal (C_H * (Real.log R) ^ (1 / pCrit d)) * ENNReal.ofReal C_M) := by
          gcongr
          · exact hH_lp R hR
          · exact hM_L1 t ht0 ht1
    _ = ENNReal.ofReal (C_H * C_M * (Real.log R) ^ (1 / pCrit d)) := by
          rw [ENNReal.ofReal_one, one_mul, ← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring

/-- Full `Q3` upper bound `Q3 ≲ (log R)^(1 / p_c)`. -/
private lemma q3_upper_bound (d : ℕ) (hd : 3 ≤ d)
    (g : SchwartzMap (Space d) ℂ)
    (χ : ℝ → ℂ) (hχ_smooth : ContDiff ℝ (∞ : WithTop ℕ∞) χ)
    (hχ_cpt : HasCompactSupport χ) (hχ_supp : tsupport χ ⊆ Ioo (1 / 2 : ℝ) 2) :
    ∃ C₃ : ℝ, 0 ≤ C₃ ∧ ∀ R : ℝ, 2 ≤ R →
      (⨆ t ∈ Ioi (0 : ℝ),
        ENNReal.ofReal (t ^ ((d : ℝ) / pCrit d)) *
          eLpNorm (radialMultiplierDilatedOp (testMult d hd χ R) t g)
            (ENNReal.ofReal (pCrit d)) volume) ≤
        ENNReal.ofReal (C₃ * (Real.log R) ^ (1 / pCrit d)) := by
  obtain ⟨C₃a, hC₃a, ha⟩ := q3_large_t_bound d hd g χ hχ_smooth hχ_cpt hχ_supp
  obtain ⟨C₃b, hC₃b, hb⟩ := q3_small_t_bound d hd g χ hχ_smooth hχ_cpt hχ_supp
  refine ⟨max C₃a C₃b, le_trans hC₃a (le_max_left _ _), ?_⟩
  intro R hR
  have hlog_nn : 0 ≤ (Real.log R) ^ (1 / pCrit d) :=
    Real.rpow_nonneg (Real.log_nonneg (by linarith)) _
  refine iSup₂_le fun t ht => ?_
  by_cases ht1 : 1 ≤ t
  · exact le_trans (ha R hR t ht1) (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hlog_nn))
  · exact le_trans (hb R hR t ht (lt_of_not_ge ht1)) (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hlog_nn))

private lemma contDiffOn_iteratedDeriv_Ioi {ψ : ℝ → ℂ}
    (hψ : ContDiffOn ℝ (∞ : WithTop ℕ∞) ψ (Ioi (0 : ℝ))) (k : ℕ) :
    ContDiffOn ℝ (∞ : WithTop ℕ∞) (iteratedDeriv k ψ) (Ioi (0 : ℝ)) := by
  induction k with
  | zero =>
    have heq : iteratedDeriv 0 ψ = ψ := by ext x; simp [iteratedDeriv_zero]
    rwa [heq]
  | succ k ih =>
    have heq : iteratedDeriv (k + 1) ψ = deriv (iteratedDeriv k ψ) := by
      ext x; simp [iteratedDeriv_succ]
    rw [heq]
    exact ih.deriv_of_isOpen isOpen_Ioi (m := (∞ : WithTop ℕ∞)) (by simp)

private lemma hasDerivAt_iteratedDeriv_comp_mul {ψ : ℝ → ℂ}
    (hψ : ContDiffOn ℝ (∞ : WithTop ℕ∞) ψ (Ioi (0 : ℝ)))
    {c : ℝ} (hc : 0 < c) (k : ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    HasDerivAt (fun x : ℝ => ((c : ℂ) ^ k) * iteratedDeriv k ψ (c * x))
      (((c : ℂ) ^ (k + 1)) * iteratedDeriv (k + 1) ψ (c * ρ)) ρ := by
  have hψk := contDiffOn_iteratedDeriv_Ioi hψ k
  have h1 : HasDerivAt (fun x : ℝ => c * x) c ρ := by
    simpa [mul_one] using (hasDerivAt_id ρ).const_mul c
  have h2 : HasDerivAt (iteratedDeriv k ψ) (deriv (iteratedDeriv k ψ) (c * ρ)) (c * ρ) :=
    ((hψk.contDiffAt (isOpen_Ioi.mem_nhds (mul_pos hc hρ))).differentiableAt (by simp)).hasDerivAt
  have hcomp : HasDerivAt (fun x : ℝ => iteratedDeriv k ψ (c * x))
      ((c : ℂ) * deriv (iteratedDeriv k ψ) (c * ρ)) ρ := by
    simpa [Function.comp_def, Complex.real_smul] using h2.hasFDerivAt.comp_hasDerivAt ρ h1
  have hmul := hcomp.const_mul ((c : ℂ) ^ k)
  convert hmul using 1
  rw [iteratedDeriv_succ, pow_succ]
  ring

private lemma hasDerivAt_rpow_ofReal (α : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    HasDerivAt (fun x : ℝ => ((x ^ α : ℝ) : ℂ)) (((α * ρ ^ (α - 1) : ℝ) : ℂ)) ρ := by
  have hlog : HasDerivAt (fun x : ℝ => Real.log x * α) (ρ⁻¹ * α) ρ :=
    (Real.hasDerivAt_log (ne_of_gt hρ)).mul_const α
  have hexp : HasDerivAt (fun x : ℝ => Real.exp (Real.log x * α))
      (Real.exp (Real.log ρ * α) * (ρ⁻¹ * α)) ρ :=
    hlog.exp
  have heq : (fun x : ℝ => x ^ α) =ᶠ[nhds ρ] (fun x : ℝ => Real.exp (Real.log x * α)) :=
    Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hρ) fun x hx => Real.rpow_def_of_pos hx α
  have hreal : HasDerivAt (fun x : ℝ => x ^ α) (α * ρ ^ (α - 1)) ρ := by
    have h := hexp.congr_of_eventuallyEq heq
    convert h using 1
    rw [← Real.rpow_def_of_pos hρ α, sub_eq_add_neg, Real.rpow_add hρ, Real.rpow_neg_one]
    ring
  simpa [Function.comp_def, Complex.ofRealCLM_apply] using
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt ρ hreal

private lemma hasDeriv3_mul {a b : ℝ} {f f1 f2 f3 g g1 g2 g3 : ℝ → ℂ}
    (hf0 : ∀ ρ ∈ Icc a b, HasDerivAt f (f1 ρ) ρ)
    (hf1 : ∀ ρ ∈ Icc a b, HasDerivAt f1 (f2 ρ) ρ)
    (hf2 : ∀ ρ ∈ Icc a b, HasDerivAt f2 (f3 ρ) ρ)
    (hg0 : ∀ ρ ∈ Icc a b, HasDerivAt g (g1 ρ) ρ)
    (hg1 : ∀ ρ ∈ Icc a b, HasDerivAt g1 (g2 ρ) ρ)
    (hg2 : ∀ ρ ∈ Icc a b, HasDerivAt g2 (g3 ρ) ρ) :
    (∀ ρ ∈ Icc a b, HasDerivAt (fun x => f x * g x) (f1 ρ * g ρ + f ρ * g1 ρ) ρ) ∧
    (∀ ρ ∈ Icc a b, HasDerivAt (fun x => f1 x * g x + f x * g1 x)
      (f2 ρ * g ρ + 2 * (f1 ρ * g1 ρ) + f ρ * g2 ρ) ρ) ∧
    (∀ ρ ∈ Icc a b, HasDerivAt (fun x => f2 x * g x + 2 * (f1 x * g1 x) + f x * g2 x)
      (f3 ρ * g ρ + 3 * (f2 ρ * g1 ρ) + 3 * (f1 ρ * g2 ρ) + f ρ * g3 ρ) ρ) := by
  refine ⟨fun ρ hρ => hasDerivAt_fun_mul (hf0 ρ hρ) (hg0 ρ hρ), ?_, ?_⟩
  · intro ρ hρ
    have h := hasDerivAt_fun_add
      (hasDerivAt_fun_mul (hf1 ρ hρ) (hg0 ρ hρ))
      (hasDerivAt_fun_mul (hf0 ρ hρ) (hg1 ρ hρ))
    convert h using 1
    ring
  · intro ρ hρ
    have hA := hasDerivAt_fun_mul (hf2 ρ hρ) (hg0 ρ hρ)
    have hB := (hasDerivAt_fun_mul (hf1 ρ hρ) (hg1 ρ hρ)).const_mul (2 : ℂ)
    have hC := hasDerivAt_fun_mul (hf0 ρ hρ) (hg2 ρ hρ)
    have h := hasDerivAt_fun_add (hasDerivAt_fun_add hA hB) hC
    convert h using 1
    ring

private lemma exists_bound_on_Icc {A B : ℝ} (hAB : A ≤ B) {f : ℝ → ℂ}
    (hf : ContinuousOn f (Icc A B)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ Icc A B, ‖f x‖ ≤ M := by
  have hne : (Icc A B).Nonempty := ⟨A, left_mem_Icc.mpr hAB⟩
  obtain ⟨x₀, _, hx₀⟩ := isCompact_Icc.exists_isMaxOn hne hf.norm
  exact ⟨max ‖f x₀‖ 0, le_max_right _ _, fun x hx => le_trans (hx₀ hx) (le_max_left _ _)⟩

private lemma ibp_osc_step_explicit {a b lam : ℝ} (hab : a ≤ b) (hlam : lam ≠ 0)
    {G G' : ℝ → ℂ}
    (hG : ∀ ρ ∈ Icc a b, HasDerivAt G (G' ρ) ρ)
    (hG'_cont : ContinuousOn G' (Icc a b))
    (hGa : G a = 0) (hGb : G b = 0) :
    (∫ ρ in a..b, G ρ * ePhase (lam * ρ)) =
      -((2 * (Real.pi : ℂ) * Complex.I * (lam : ℂ))⁻¹) *
        ∫ ρ in a..b, G' ρ * ePhase (lam * ρ) := by
  let κ : ℂ := 2 * (Real.pi : ℂ) * Complex.I * (lam : ℂ)
  have hκ_ne : κ ≠ 0 := by
    dsimp [κ]
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hlam' : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam
    simp [hpi, Complex.I_ne_zero, hlam']
  let v : ℝ → ℂ := fun ρ => κ⁻¹ * ePhase (lam * ρ)
  let v' : ℝ → ℂ := fun ρ => ePhase (lam * ρ)
  have huIcc : Set.uIcc a b = Icc a b := Set.uIcc_of_le hab
  have hv_deriv : ∀ ρ ∈ Set.uIcc a b, HasDerivAt v (v' ρ) ρ := by
    intro ρ _
    have hmul := (hasDerivAt_ePhase_mul lam ρ).const_mul κ⁻¹
    have hsimp : κ⁻¹ * ((2 * (Real.pi : ℂ) * Complex.I * (lam : ℂ)) * ePhase (lam * ρ)) =
        ePhase (lam * ρ) := by
      change κ⁻¹ * (κ * ePhase (lam * ρ)) = ePhase (lam * ρ)
      rw [← mul_assoc, inv_mul_cancel₀ hκ_ne, one_mul]
    rw [hsimp] at hmul
    exact hmul
  have hv'_cont : ContinuousOn v' (Icc a b) :=
    (ePhase_continuous.comp (continuous_const.mul continuous_id)).continuousOn
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun ρ hρ => hG ρ (huIcc ▸ hρ)) hv_deriv
    (by rw [huIcc]; exact hG'_cont : ContinuousOn _ (Set.uIcc a b)).intervalIntegrable
    (by rw [huIcc]; exact hv'_cont : ContinuousOn _ (Set.uIcc a b)).intervalIntegrable
  have h1 : (∫ ρ in a..b, G' ρ * v ρ) = κ⁻¹ * ∫ ρ in a..b, G' ρ * ePhase (lam * ρ) := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1
    ext ρ
    dsimp [v]
    ring
  rw [hibp, hGa, hGb, zero_mul, zero_mul, sub_zero, zero_sub, h1, neg_mul]

private lemma ibp_osc_bound {a b : ℝ} (hab : a ≤ b)
    {F F1 F2 F3 : ℝ → ℂ}
    (hF0 : ∀ ρ ∈ Icc a b, HasDerivAt F (F1 ρ) ρ)
    (hF1 : ∀ ρ ∈ Icc a b, HasDerivAt F1 (F2 ρ) ρ)
    (hF2 : ∀ ρ ∈ Icc a b, HasDerivAt F2 (F3 ρ) ρ)
    (hF3_cont : ContinuousOn F3 (Icc a b))
    (hbd_a : F a = 0 ∧ F1 a = 0 ∧ F2 a = 0)
    (hbd_b : F b = 0 ∧ F1 b = 0 ∧ F2 b = 0)
    {M₀ M₃ : ℝ} (hM₀ : 0 ≤ M₀) (hM₃ : 0 ≤ M₃)
    (hb0 : ∀ ρ ∈ Icc a b, ‖F ρ‖ ≤ M₀)
    (hb3 : ∀ ρ ∈ Icc a b, ‖F3 ρ‖ ≤ M₃)
    (lam : ℝ) :
    ‖∫ ρ in a..b, F ρ * ePhase (lam * ρ)‖ ≤
      8 * (b - a) * (M₀ + M₃) * (1 + |lam|) ^ (-3 : ℝ) := by
  have hba : 0 ≤ b - a := sub_nonneg.mpr hab
  have h1lam_pos : 0 < 1 + |lam| := by linarith [abs_nonneg lam]
  have hpow_eq : (1 + |lam|) ^ (-3 : ℝ) = ((1 + |lam|) ^ 3)⁻¹ := by
    rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg (le_of_lt h1lam_pos),
      Real.rpow_natCast]
  have hF_cont : ContinuousOn F (Icc a b) := fun ρ hρ => (hF0 ρ hρ).continuousAt.continuousWithinAt
  have hF1_cont : ContinuousOn F1 (Icc a b) := fun ρ hρ => (hF1 ρ hρ).continuousAt.continuousWithinAt
  have hF2_cont : ContinuousOn F2 (Icc a b) := fun ρ hρ => (hF2 ρ hρ).continuousAt.continuousWithinAt
  have hint_norm_le : ∀ (G : ℝ → ℂ) (M : ℝ), ContinuousOn G (Icc a b) →
      (∀ ρ ∈ Icc a b, ‖G ρ‖ ≤ M) →
      ‖∫ ρ in a..b, G ρ * ePhase (lam * ρ)‖ ≤ (b - a) * M := by
    intro G M hGc hGM
    have hcont : ContinuousOn (fun ρ : ℝ => G ρ * ePhase (lam * ρ)) (Icc a b) :=
      hGc.mul (ePhase_continuous.comp (continuous_const.mul continuous_id)).continuousOn
    calc
      ‖∫ ρ in a..b, G ρ * ePhase (lam * ρ)‖
          = ‖∫ ρ in Ioc a b, G ρ * ePhase (lam * ρ)‖ := by rw [intervalIntegral.integral_of_le hab]
      _ ≤ ∫ ρ in Ioc a b, ‖G ρ * ePhase (lam * ρ)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ ρ in Ioc a b, M := by
            apply integral_mono_ae
            · exact (hcont.norm.integrableOn_Icc).mono_set Ioc_subset_Icc_self
            · exact (continuousOn_const.integrableOn_Icc).mono_set Ioc_subset_Icc_self
            · exact (ae_restrict_mem measurableSet_Ioc).mono fun ρ hρ => by
                dsimp only
                rw [norm_mul, ePhase_norm, mul_one]
                exact hGM ρ (Ioc_subset_Icc_self hρ)
      _ = ∫ ρ in a..b, M := (intervalIntegral.integral_of_le hab).symm
      _ = (b - a) * M := by rw [intervalIntegral.integral_const, smul_eq_mul]
  by_cases hlam1 : |lam| ≤ 1
  · have hcube : (1 + |lam|) ^ 3 ≤ 8 := by
      have h2 : 1 + |lam| ≤ 2 := by linarith
      calc
        (1 + |lam|) ^ 3 ≤ 2 ^ 3 := pow_le_pow_left₀ (le_of_lt h1lam_pos) h2 3
        _ = 8 := by norm_num
    have h1_le : 1 ≤ 8 * ((1 + |lam|) ^ 3)⁻¹ := by
      have hinv : (8 : ℝ)⁻¹ ≤ ((1 + |lam|) ^ 3)⁻¹ := inv_anti₀ (by positivity) hcube
      linarith
    calc
      ‖∫ ρ in a..b, F ρ * ePhase (lam * ρ)‖
          ≤ (b - a) * M₀ := hint_norm_le F M₀ hF_cont hb0
      _ ≤ (b - a) * (M₀ + M₃) := mul_le_mul_of_nonneg_left (by linarith) hba
      _ = ((b - a) * (M₀ + M₃)) * 1 := (mul_one _).symm
      _ ≤ ((b - a) * (M₀ + M₃)) * (8 * ((1 + |lam|) ^ 3)⁻¹) :=
          mul_le_mul_of_nonneg_left h1_le (by positivity)
      _ = 8 * (b - a) * (M₀ + M₃) * (1 + |lam|) ^ (-3 : ℝ) := by rw [hpow_eq]; ring
  · push_neg at hlam1
    have hlam_pos : 0 < |lam| := lt_trans zero_lt_one hlam1
    have hlam_ne : lam ≠ 0 := abs_pos.mp hlam_pos
    set c : ℂ := -((2 * (Real.pi : ℂ) * Complex.I * (lam : ℂ))⁻¹)
    have hs1 := ibp_osc_step_explicit hab hlam_ne hF0 hF1_cont hbd_a.1 hbd_b.1
    have hs2 := ibp_osc_step_explicit hab hlam_ne hF1 hF2_cont hbd_a.2.1 hbd_b.2.1
    have hs3 := ibp_osc_step_explicit hab hlam_ne hF2 hF3_cont hbd_a.2.2 hbd_b.2.2
    have h3eq : (∫ ρ in a..b, F ρ * ePhase (lam * ρ)) =
        c ^ 3 * ∫ ρ in a..b, F3 ρ * ePhase (lam * ρ) := by
      dsimp [c]
      rw [hs1, hs2, hs3]
      ring
    have hc_norm : ‖c‖ = (2 * Real.pi * |lam|)⁻¹ := by
      dsimp [c]
      rw [norm_neg, norm_inv, norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one,
        show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.norm_real, Complex.norm_real,
        Complex.norm_real, Real.norm_of_nonneg (by norm_num),
        Real.norm_of_nonneg (le_of_lt Real.pi_pos), Real.norm_eq_abs]
    have hc_le : ‖c‖ ≤ 2 * (1 + |lam|)⁻¹ := by
      rw [hc_norm]
      have h2pi : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
      have hden : 1 + |lam| ≤ 2 * (2 * Real.pi * |lam|) := by nlinarith
      have hinv := inv_anti₀ h1lam_pos hden
      calc
        (2 * Real.pi * |lam|)⁻¹ = 2 * (2 * (2 * Real.pi * |lam|))⁻¹ := by
          have : 2 * Real.pi * |lam| ≠ 0 := by positivity
          field_simp <;> ring
        _ ≤ 2 * (1 + |lam|)⁻¹ := mul_le_mul_of_nonneg_left hinv (by norm_num)
    have hc3_le : ‖c‖ ^ 3 ≤ 8 * ((1 + |lam|) ^ 3)⁻¹ := by
      calc
        ‖c‖ ^ 3 ≤ (2 * (1 + |lam|)⁻¹) ^ 3 := pow_le_pow_left₀ (norm_nonneg c) hc_le 3
        _ = 8 * ((1 + |lam|) ^ 3)⁻¹ := by rw [mul_pow, inv_pow]; norm_num
    calc
      ‖∫ ρ in a..b, F ρ * ePhase (lam * ρ)‖
          = ‖c ^ 3 * ∫ ρ in a..b, F3 ρ * ePhase (lam * ρ)‖ := by rw [h3eq]
      _ = ‖c‖ ^ 3 * ‖∫ ρ in a..b, F3 ρ * ePhase (lam * ρ)‖ := by rw [norm_mul, norm_pow]
      _ ≤ (8 * ((1 + |lam|) ^ 3)⁻¹) * ((b - a) * M₃) :=
          mul_le_mul hc3_le (hint_norm_le F3 M₃ hF3_cont hb3) (norm_nonneg _) (by positivity)
      _ ≤ (8 * ((1 + |lam|) ^ 3)⁻¹) * ((b - a) * (M₀ + M₃)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) hba) (by positivity)
      _ = 8 * (b - a) * (M₀ + M₃) * (1 + |lam|) ^ (-3 : ℝ) := by rw [hpow_eq]; ring

private lemma integral_affine_inv_sq_pos_le {c d A B : ℝ} (hc : c ≠ 0) (hAB : A ≤ B)
    (hpos : ∀ r ∈ Icc A B, 0 ≤ c * r + d) :
    (∫ r in A..B, (1 + (c * r + d)) ^ (-2 : ℝ)) ≤ |c|⁻¹ := by
  have huIcc : Set.uIcc A B = Icc A B := Set.uIcc_of_le hAB
  have hfun_eq : ∀ r ∈ Icc A B,
      (1 + (c * r + d)) ^ (-2 : ℝ) = ((c * r + (d + 1)) ^ 2)⁻¹ := by
    intro r hr
    have h1 : 0 < 1 + (c * r + d) := by linarith [hpos r hr]
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (le_of_lt h1),
      Real.rpow_natCast]
    congr 2
    ring
  have hcont_inv : ContinuousOn (fun r : ℝ => ((c * r + (d + 1)) ^ 2)⁻¹) (Icc A B) := by
    refine (((continuousOn_const.mul continuousOn_id).add continuousOn_const).pow 2).inv₀ ?_
    intro r hr
    change (c * r + (d + 1)) ^ 2 ≠ 0
    exact pow_ne_zero 2 (by linarith [hpos r hr])
  have hcont : ContinuousOn (fun r : ℝ => (1 + (c * r + d)) ^ (-2 : ℝ)) (Icc A B) :=
    hcont_inv.congr hfun_eq
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun r : ℝ => -c⁻¹ * (c * r + (d + 1))⁻¹)
    (f' := fun r : ℝ => (1 + (c * r + d)) ^ (-2 : ℝ))
    (a := A) (b := B)
    (fun r hr => by
      have hr' : r ∈ Icc A B := huIcc ▸ hr
      have hne : c * r + (d + 1) ≠ 0 := by linarith [hpos r hr']
      have hlin : HasDerivAt (fun x : ℝ => c * x + (d + 1)) c r := by
        simpa [mul_one] using ((hasDerivAt_id r).const_mul c).add_const (d + 1)
      have hinv := hlin.inv hne
      have hmul := hinv.const_mul (-c⁻¹)
      convert hmul using 1
      rw [hfun_eq r hr']
      field_simp <;> ring)
    (by rw [huIcc]; exact hcont : ContinuousOn _ (Set.uIcc A B)).intervalIntegrable
  rw [hftc]
  have hA1 : 1 ≤ c * A + (d + 1) := by linarith [hpos A (left_mem_Icc.mpr hAB)]
  have hB1 : 1 ≤ c * B + (d + 1) := by linarith [hpos B (right_mem_Icc.mpr hAB)]
  have hAinv_pos : 0 < (c * A + (d + 1))⁻¹ := inv_pos.mpr (by linarith)
  have hBinv_pos : 0 < (c * B + (d + 1))⁻¹ := inv_pos.mpr (by linarith)
  have hAinv_le : (c * A + (d + 1))⁻¹ ≤ 1 := by simpa using inv_anti₀ zero_lt_one hA1
  have hBinv_le : (c * B + (d + 1))⁻¹ ≤ 1 := by simpa using inv_anti₀ zero_lt_one hB1
  rcases lt_or_gt_of_ne hc with hc_neg | hc_pos
  · rw [abs_of_neg hc_neg]
    have hneg_pos : 0 < (-c)⁻¹ := inv_pos.mpr (neg_pos.mpr hc_neg)
    have hdiff : -c⁻¹ * (c * B + (d + 1))⁻¹ - -c⁻¹ * (c * A + (d + 1))⁻¹ =
        (-c)⁻¹ * ((c * B + (d + 1))⁻¹ - (c * A + (d + 1))⁻¹) := by
      rw [inv_neg]; ring
    rw [hdiff]
    calc
      (-c)⁻¹ * ((c * B + (d + 1))⁻¹ - (c * A + (d + 1))⁻¹)
          ≤ (-c)⁻¹ * 1 := mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hneg_pos)
      _ = (-c)⁻¹ := mul_one _
  · rw [abs_of_pos hc_pos]
    have hc_inv_pos : 0 < c⁻¹ := inv_pos.mpr hc_pos
    have hdiff : -c⁻¹ * (c * B + (d + 1))⁻¹ - -c⁻¹ * (c * A + (d + 1))⁻¹ =
        c⁻¹ * ((c * A + (d + 1))⁻¹ - (c * B + (d + 1))⁻¹) := by ring
    rw [hdiff]
    calc
      c⁻¹ * ((c * A + (d + 1))⁻¹ - (c * B + (d + 1))⁻¹)
          ≤ c⁻¹ * 1 := mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hc_inv_pos)
      _ = c⁻¹ := mul_one _

private lemma integral_affine_abs_inv_sq_le {c d A B : ℝ} (hc : c ≠ 0) (hAB : A ≤ B) :
    (∫ r in A..B, (1 + |c * r + d|) ^ (-2 : ℝ)) ≤ 2 * |c|⁻¹ := by
  have hpiece_pos : ∀ x y : ℝ, x ≤ y → (∀ r ∈ Icc x y, 0 ≤ c * r + d) →
      (∫ r in x..y, (1 + |c * r + d|) ^ (-2 : ℝ)) ≤ |c|⁻¹ := by
    intro x y hxy hpos
    have hcongr : EqOn (fun r : ℝ => (1 + |c * r + d|) ^ (-2 : ℝ))
        (fun r : ℝ => (1 + (c * r + d)) ^ (-2 : ℝ)) (Set.uIcc x y) := by
      intro r hr
      rw [Set.uIcc_of_le hxy] at hr
      simp only [abs_of_nonneg (hpos r hr)]
    rw [intervalIntegral.integral_congr hcongr]
    exact integral_affine_inv_sq_pos_le hc hxy hpos
  have hpiece_neg : ∀ x y : ℝ, x ≤ y → (∀ r ∈ Icc x y, c * r + d ≤ 0) →
      (∫ r in x..y, (1 + |c * r + d|) ^ (-2 : ℝ)) ≤ |c|⁻¹ := by
    intro x y hxy hneg
    have hcongr : EqOn (fun r : ℝ => (1 + |c * r + d|) ^ (-2 : ℝ))
        (fun r : ℝ => (1 + ((-c) * r + (-d))) ^ (-2 : ℝ)) (Set.uIcc x y) := by
      intro r hr
      rw [Set.uIcc_of_le hxy] at hr
      have h1 : |c * r + d| = (-c) * r + (-d) := by
        rw [abs_of_nonpos (hneg r hr)]; ring
      simp only [h1]
    rw [intervalIntegral.integral_congr hcongr]
    have h := integral_affine_inv_sq_pos_le (c := -c) (d := -d) (neg_ne_zero.mpr hc) hxy
      (fun r hr => by linarith [hneg r hr])
    simpa [abs_neg] using h
  have hcont_all : Continuous (fun r : ℝ => (1 + |c * r + d|) ^ (-2 : ℝ)) := by
    have heq : (fun r : ℝ => (1 + |c * r + d|) ^ (-2 : ℝ)) =
        fun r : ℝ => ((1 + |c * r + d|) ^ 2)⁻¹ := by
      ext r
      have h1 : 0 < 1 + |c * r + d| := by linarith [abs_nonneg (c * r + d)]
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (le_of_lt h1),
        Real.rpow_natCast]
    rw [heq]
    refine (((continuous_const.add ((continuous_const.mul continuous_id).add continuous_const).abs)).pow 2).inv₀ ?_
    intro r
    change (1 + |c * r + d|) ^ 2 ≠ 0
    exact pow_ne_zero 2 (by linarith [abs_nonneg (c * r + d)])
  set r₀ : ℝ := -d / c
  have hcr0 : ∀ r : ℝ, c * r + d = c * (r - r₀) := by
    intro r; dsimp [r₀]; field_simp <;> ring
  have hcinv_nn : 0 ≤ |c|⁻¹ := inv_nonneg.mpr (abs_nonneg c)
  by_cases h1 : r₀ ≤ A
  · rcases lt_or_gt_of_ne hc with hc_neg | hc_pos
    · have hle := hpiece_neg A B hAB (fun r hr => by
        rw [hcr0 r]; exact mul_nonpos_of_nonpos_of_nonneg (le_of_lt hc_neg) (by linarith [hr.1]))
      linarith
    · have hle := hpiece_pos A B hAB (fun r hr => by
        rw [hcr0 r]; exact mul_nonneg (le_of_lt hc_pos) (by linarith [hr.1]))
      linarith
  · push_neg at h1
    by_cases h2 : B ≤ r₀
    · rcases lt_or_gt_of_ne hc with hc_neg | hc_pos
      · have hle := hpiece_pos A B hAB (fun r hr => by
          rw [hcr0 r]; exact mul_nonneg_of_nonpos_of_nonpos (le_of_lt hc_neg) (by linarith [hr.2]))
        linarith
      · have hle := hpiece_neg A B hAB (fun r hr => by
          rw [hcr0 r]; exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt hc_pos) (by linarith [hr.2]))
        linarith
    · push_neg at h2
      have hsplit := (intervalIntegral.integral_add_adjacent_intervals
        (hcont_all.intervalIntegrable (μ := volume) A r₀)
        (hcont_all.intervalIntegrable (μ := volume) r₀ B)).symm
      rw [hsplit]
      rcases lt_or_gt_of_ne hc with hc_neg | hc_pos
      · have hL := hpiece_pos A r₀ (le_of_lt h1) (fun r hr => by
          rw [hcr0 r]; exact mul_nonneg_of_nonpos_of_nonpos (le_of_lt hc_neg) (by linarith [hr.2]))
        have hR := hpiece_neg r₀ B (le_of_lt h2) (fun r hr => by
          rw [hcr0 r]; exact mul_nonpos_of_nonpos_of_nonneg (le_of_lt hc_neg) (by linarith [hr.1]))
        linarith
      · have hL := hpiece_neg A r₀ (le_of_lt h1) (fun r hr => by
          rw [hcr0 r]; exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt hc_pos) (by linarith [hr.2]))
        have hR := hpiece_pos r₀ B (le_of_lt h2) (fun r hr => by
          rw [hcr0 r]; exact mul_nonneg (le_of_lt hc_pos) (by linarith [hr.1]))
        linarith

private lemma integral_r_inv_osc_decay_le (a b : ℝ) (ha : 0 < a) (hab : a < b) :
    ∃ L₁ L₂ : ℝ, 0 ≤ L₁ ∧ 0 ≤ L₂ ∧ ∀ R : ℝ, 2 ≤ R →
      ∀ t ∈ Icc (1 / (2 * b)) (2 / a), ∀ σ : ℝ, |σ| = 1 → ∀ u : ℝ,
        (∫ r in (1 : ℝ)..R, r⁻¹ * (1 + |u + σ * (r * t)|) ^ (-3 : ℝ)) ≤
          (if |u| ≤ 2 * (2 / a) * R then L₁ * (1 + |u|) ^ (-1 : ℝ) else 0) +
          L₂ * (1 + |u|) ^ (-2 : ℝ) := by
  have hb : 0 < b := lt_trans ha hab
  set c_a : ℝ := min 1 (a / 4)
  have hca_pos : 0 < c_a := lt_min zero_lt_one (by positivity)
  set L₁ : ℝ := 8 * b / c_a
  set L₂ : ℝ := max (2 * a) (8 * b)
  have hL₁_nn : 0 ≤ L₁ := by dsimp [L₁]; positivity
  have hL₂_nn : 0 ≤ L₂ := le_trans (by positivity : (0 : ℝ) ≤ 2 * a) (le_max_left _ _)
  refine ⟨L₁, L₂, hL₁_nn, hL₂_nn, fun R hR t ht σ hσ u => ?_⟩
  have h1R : (1 : ℝ) ≤ R := by linarith
  have ht_pos : 0 < t := lt_of_lt_of_le (by positivity) ht.1
  have hu_pos : 0 < 1 + |u| := by linarith [abs_nonneg u]
  have hcont_dec3 : Continuous (fun r : ℝ => (1 + |u + σ * (r * t)|) ^ (-3 : ℝ)) := by
    have heq : (fun r : ℝ => (1 + |u + σ * (r * t)|) ^ (-3 : ℝ)) =
        fun r : ℝ => ((1 + |u + σ * (r * t)|) ^ 3)⁻¹ := by
      ext r
      have h1 : 0 < 1 + |u + σ * (r * t)| := by linarith [abs_nonneg (u + σ * (r * t))]
      rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg (le_of_lt h1),
        Real.rpow_natCast]
    rw [heq]
    refine (((continuous_const.add
      (continuous_const.add (continuous_const.mul (continuous_id.mul continuous_const))).abs)).pow 3).inv₀ ?_
    intro r
    change (1 + |u + σ * (r * t)|) ^ 3 ≠ 0
    exact pow_ne_zero 3 (by linarith [abs_nonneg (u + σ * (r * t))])
  have hcont_dec2 : Continuous (fun r : ℝ => (1 + |u + σ * (r * t)|) ^ (-2 : ℝ)) := by
    have heq : (fun r : ℝ => (1 + |u + σ * (r * t)|) ^ (-2 : ℝ)) =
        fun r : ℝ => ((1 + |u + σ * (r * t)|) ^ 2)⁻¹ := by
      ext r
      have h1 : 0 < 1 + |u + σ * (r * t)| := by linarith [abs_nonneg (u + σ * (r * t))]
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (le_of_lt h1),
        Real.rpow_natCast]
    rw [heq]
    refine (((continuous_const.add
      (continuous_const.add (continuous_const.mul (continuous_id.mul continuous_const))).abs)).pow 2).inv₀ ?_
    intro r
    change (1 + |u + σ * (r * t)|) ^ 2 ≠ 0
    exact pow_ne_zero 2 (by linarith [abs_nonneg (u + σ * (r * t))])
  have hcont_main : ContinuousOn (fun r : ℝ => r⁻¹ * (1 + |u + σ * (r * t)|) ^ (-3 : ℝ))
      (Icc (1 : ℝ) R) :=
    (continuousOn_id.inv₀ fun r (hr : r ∈ Icc (1 : ℝ) R) =>
      ne_of_gt (lt_of_lt_of_le zero_lt_one hr.1)).mul
      hcont_dec3.continuousOn
  have hfar_pt : ∀ r : ℝ, 1 ≤ r → r * t ≤ |u| / 2 →
      r⁻¹ * (1 + |u + σ * (r * t)|) ^ (-3 : ℝ) ≤ 8 * (1 + |u|) ^ (-3 : ℝ) := by
    intro r hr hrt
    have hr_inv : r⁻¹ ≤ 1 := by simpa using inv_anti₀ zero_lt_one hr
    have hdist : |u| / 2 ≤ |u + σ * (r * t)| := by
      have htri : |u| ≤ |u + σ * (r * t)| + |σ * (r * t)| := by
        have : u = (u + σ * (r * t)) - σ * (r * t) := by ring
        calc
          |u| = |(u + σ * (r * t)) - σ * (r * t)| := by rw [← this]
          _ ≤ |u + σ * (r * t)| + |σ * (r * t)| := abs_sub _ _
      have hrt_abs : |σ * (r * t)| = r * t := by
        rw [abs_mul, hσ, one_mul, abs_of_nonneg (by positivity)]
      linarith
    have h1ge : (1 + |u|) / 2 ≤ 1 + |u + σ * (r * t)| := by linarith
    have hpow : (1 + |u + σ * (r * t)|) ^ (-3 : ℝ) ≤ 8 * (1 + |u|) ^ (-3 : ℝ) := by
      have h1pos : 0 < 1 + |u + σ * (r * t)| := by linarith [abs_nonneg (u + σ * (r * t))]
      have h3 : ((1 + |u|) / 2) ^ 3 ≤ (1 + |u + σ * (r * t)|) ^ 3 :=
        pow_le_pow_left₀ (by positivity) h1ge 3
      rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg (le_of_lt h1pos),
        Real.rpow_neg (le_of_lt hu_pos), Real.rpow_natCast, Real.rpow_natCast]
      have hinv := inv_anti₀ (by positivity) h3
      have h8 : (((1 + |u|) / 2) ^ 3)⁻¹ = 8 * ((1 + |u|) ^ 3)⁻¹ := by
        rw [div_pow, inv_div]; ring
      linarith
    calc
      r⁻¹ * (1 + |u + σ * (r * t)|) ^ (-3 : ℝ)
          ≤ 1 * (1 + |u + σ * (r * t)|) ^ (-3 : ℝ) :=
        mul_le_mul_of_nonneg_right hr_inv (Real.rpow_nonneg (by linarith [abs_nonneg (u + σ * (r * t))]) _)
      _ = (1 + |u + σ * (r * t)|) ^ (-3 : ℝ) := one_mul _
      _ ≤ 8 * (1 + |u|) ^ (-3 : ℝ) := hpow
  by_cases hu_small : |u| ≤ 2 * (2 / a) * R
  · rw [if_pos hu_small]
    set r₀ : ℝ := min R (max 1 (|u| / (2 * t)))
    have h1r0 : 1 ≤ r₀ := le_min h1R (le_max_left 1 _)
    have hr0R : r₀ ≤ R := min_le_left R _
    have hsub1 : Icc (1 : ℝ) r₀ ⊆ Icc (1 : ℝ) R := Icc_subset_Icc_right hr0R
    have hsub2 : Icc r₀ R ⊆ Icc (1 : ℝ) R := Icc_subset_Icc_left h1r0
    have hint1 : IntervalIntegrable (fun r : ℝ => r⁻¹ * (1 + |u + σ * (r * t)|) ^ (-3 : ℝ)) volume 1 r₀ :=
      (by rw [Set.uIcc_of_le h1r0]; exact hcont_main.mono hsub1 : ContinuousOn _ (Set.uIcc 1 r₀)).intervalIntegrable
    have hint2 : IntervalIntegrable (fun r : ℝ => r⁻¹ * (1 + |u + σ * (r * t)|) ^ (-3 : ℝ)) volume r₀ R :=
      (by rw [Set.uIcc_of_le hr0R]; exact hcont_main.mono hsub2 : ContinuousOn _ (Set.uIcc r₀ R)).intervalIntegrable
    rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
    have hpart1 :
        (∫ r in (1 : ℝ)..r₀, r⁻¹ * (1 + |u + σ * (r * t)|) ^ (-3 : ℝ)) ≤
          8 * b * (1 + |u|) ^ (-2 : ℝ) := by
      by_cases htriv : r₀ = 1
      · rw [htriv, intervalIntegral.integral_same]
        positivity
      · have hr0_gt1 : 1 < r₀ := lt_of_le_of_ne h1r0 (Ne.symm htriv)
        have hr0_le_u : r₀ ≤ |u| / (2 * t) := by
          have h1 : r₀ ≤ max 1 (|u| / (2 * t)) := min_le_right R _
          rcases le_total 1 (|u| / (2 * t)) with hle | hlt
          · rwa [max_eq_right hle] at h1
          · rw [max_eq_left hlt] at h1
            linarith
        have hmono :
            (∫ r in (1 : ℝ)..r₀, r⁻¹ * (1 + |u + σ * (r * t)|) ^ (-3 : ℝ)) ≤
              ∫ _ in (1 : ℝ)..r₀, 8 * (1 + |u|) ^ (-3 : ℝ) := by
          rw [intervalIntegral.integral_of_le h1r0, intervalIntegral.integral_of_le h1r0]
          apply integral_mono_ae
          · exact ((hcont_main.mono hsub1).integrableOn_Icc).mono_set Ioc_subset_Icc_self
          · exact (continuousOn_const.integrableOn_Icc).mono_set Ioc_subset_Icc_self
          · exact (ae_restrict_mem measurableSet_Ioc).mono fun r hr => by
              have hrt : r * t ≤ |u| / 2 := by
                have hr_le : r ≤ |u| / (2 * t) := le_trans hr.2 hr0_le_u
                calc
                  r * t ≤ (|u| / (2 * t)) * t := mul_le_mul_of_nonneg_right hr_le (le_of_lt ht_pos)
                  _ = |u| / 2 := by field_simp <;> ring
              exact hfar_pt r (le_of_lt hr.1) hrt
        have hr0_sub_le : r₀ - 1 ≤ b * (1 + |u|) := by
          have h2t : (2 * t)⁻¹ ≤ b := by
            have h1 : 1 / b ≤ 2 * t := by
              have := ht.1
              have h2b : 1 / (2 * b) * 2 = 1 / b := by field_simp <;> ring
              linarith
            have := inv_anti₀ (by positivity : (0 : ℝ) < 1 / b) h1
            simpa using this
          calc
            r₀ - 1 ≤ r₀ := by linarith
            _ ≤ |u| / (2 * t) := hr0_le_u
            _ = |u| * (2 * t)⁻¹ := div_eq_mul_inv _ _
            _ ≤ |u| * b := mul_le_mul_of_nonneg_left h2t (abs_nonneg u)
            _ ≤ (1 + |u|) * b := mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hb)
            _ = b * (1 + |u|) := mul_comm _ _
        calc
          (∫ r in (1 : ℝ)..r₀, r⁻¹ * (1 + |u + σ * (r * t)|) ^ (-3 : ℝ))
              ≤ ∫ _ in (1 : ℝ)..r₀, 8 * (1 + |u|) ^ (-3 : ℝ) := hmono
          _ = (r₀ - 1) * (8 * (1 + |u|) ^ (-3 : ℝ)) := by
              rw [intervalIntegral.integral_const, smul_eq_mul]
          _ ≤ (b * (1 + |u|)) * (8 * (1 + |u|) ^ (-3 : ℝ)) :=
              mul_le_mul_of_nonneg_right hr0_sub_le (by positivity)
          _ = 8 * b * ((1 + |u|) ^ (1 : ℝ) * (1 + |u|) ^ (-3 : ℝ)) := by
              rw [Real.rpow_one]; ring
          _ = 8 * b * (1 + |u|) ^ (-2 : ℝ) := by
              rw [← Real.rpow_add hu_pos]; norm_num
    have hpart2 :
        (∫ r in r₀..R, r⁻¹ * (1 + |u + σ * (r * t)|) ^ (-3 : ℝ)) ≤
          L₁ * (1 + |u|) ^ (-1 : ℝ) := by
      by_cases htriv : r₀ = R
      · rw [htriv, intervalIntegral.integral_same]
        positivity
      · have hr0_ltR : r₀ < R := lt_of_le_of_ne hr0R htriv
        have hr0_ge_max : max 1 (|u| / (2 * t)) ≤ r₀ := by
          rcases le_total R (max 1 (|u| / (2 * t))) with hle | hge
          · exact absurd (min_eq_left hle) htriv
          · exact le_of_eq (min_eq_right hge).symm
        have hr0_ge_u : |u| / (2 * t) ≤ r₀ := le_trans (le_max_right 1 _) hr0_ge_max
        have hr0_lb : (c_a / 2) * (1 + |u|) ≤ r₀ := by
          have ha4 : (a / 4) * |u| ≤ r₀ := by
            have h2t : a / 4 ≤ (2 * t)⁻¹ := by
              have h1 : 2 * t ≤ 4 / a := by
                calc
                  2 * t ≤ 2 * (2 / a) := mul_le_mul_of_nonneg_left ht.2 (by norm_num)
                  _ = 4 / a := by ring
              have h2 := inv_anti₀ (by positivity : (0 : ℝ) < 2 * t) h1
              have h3 : (4 / a)⁻¹ = a / 4 := by field_simp <;> ring
              linarith
            calc
              (a / 4) * |u| ≤ (2 * t)⁻¹ * |u| := mul_le_mul_of_nonneg_right h2t (abs_nonneg u)
              _ = |u| / (2 * t) := by rw [div_eq_mul_inv, mul_comm]
              _ ≤ r₀ := hr0_ge_u
          have hca1 : c_a ≤ 1 := min_le_left 1 (a / 4)
          have hca2 : c_a ≤ a / 4 := min_le_right 1 (a / 4)
          have h1 : c_a * 1 ≤ r₀ := by linarith
          have h2 : c_a * |u| ≤ r₀ := le_trans (mul_le_mul_of_nonneg_right hca2 (abs_nonneg u)) ha4
          linarith
        have hmono2 :
            (∫ r in r₀..R, r⁻¹ * (1 + |u + σ * (r * t)|) ^ (-3 : ℝ)) ≤
              ∫ r in r₀..R, ((2 / c_a) * (1 + |u|) ^ (-1 : ℝ)) *
                (1 + |u + σ * (r * t)|) ^ (-2 : ℝ) := by
          rw [intervalIntegral.integral_of_le hr0R, intervalIntegral.integral_of_le hr0R]
          apply integral_mono_ae
          · exact ((hcont_main.mono hsub2).integrableOn_Icc).mono_set Ioc_subset_Icc_self
          · exact ((continuousOn_const.mul hcont_dec2.continuousOn).integrableOn_Icc).mono_set
              Ioc_subset_Icc_self
          · exact (ae_restrict_mem measurableSet_Ioc).mono fun r hr => by
              have hr_ge : (c_a / 2) * (1 + |u|) ≤ r := le_trans hr0_lb (le_of_lt hr.1)
              have hr_inv : r⁻¹ ≤ (2 / c_a) * (1 + |u|) ^ (-1 : ℝ) := by
                have hinv := inv_anti₀ (by positivity : 0 < (c_a / 2) * (1 + |u|)) hr_ge
                rw [Real.rpow_neg_one]
                have hrew : ((c_a / 2) * (1 + |u|))⁻¹ = (2 / c_a) * (1 + |u|)⁻¹ := by
                  have : 1 + |u| ≠ 0 := ne_of_gt hu_pos
                  field_simp <;> ring
                linarith
              have hdec : (1 + |u + σ * (r * t)|) ^ (-3 : ℝ) ≤ (1 + |u + σ * (r * t)|) ^ (-2 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg (u + σ * (r * t))]) (by norm_num)
              exact mul_le_mul hr_inv hdec
                (Real.rpow_nonneg (by linarith [abs_nonneg (u + σ * (r * t))]) _) (by positivity)
        have haff : (∫ r in r₀..R, (1 + |u + σ * (r * t)|) ^ (-2 : ℝ)) ≤ 4 * b := by
          have hσt_ne : σ * t ≠ 0 := by
            intro h0
            have h1 : |σ * t| = 0 := by rw [h0, abs_zero]
            rw [abs_mul, hσ, one_mul, abs_of_pos ht_pos] at h1
            linarith
          have hcongr : (fun r : ℝ => (1 + |u + σ * (r * t)|) ^ (-2 : ℝ)) =
              fun r : ℝ => (1 + |(σ * t) * r + u|) ^ (-2 : ℝ) := by
            ext r; congr 2; ring
          rw [hcongr]
          have hle := integral_affine_abs_inv_sq_le (c := σ * t) (d := u) hσt_ne hr0R
          have habs : |σ * t| = t := by rw [abs_mul, hσ, one_mul, abs_of_pos ht_pos]
          rw [habs] at hle
          have ht_inv : t⁻¹ ≤ 2 * b := by
            have := inv_anti₀ (by positivity : (0 : ℝ) < 1 / (2 * b)) ht.1
            simpa using this
          linarith
        calc
          (∫ r in r₀..R, r⁻¹ * (1 + |u + σ * (r * t)|) ^ (-3 : ℝ))
              ≤ ∫ r in r₀..R, ((2 / c_a) * (1 + |u|) ^ (-1 : ℝ)) *
                  (1 + |u + σ * (r * t)|) ^ (-2 : ℝ) := hmono2
          _ = ((2 / c_a) * (1 + |u|) ^ (-1 : ℝ)) *
                ∫ r in r₀..R, (1 + |u + σ * (r * t)|) ^ (-2 : ℝ) :=
              intervalIntegral.integral_const_mul _ _
          _ ≤ ((2 / c_a) * (1 + |u|) ^ (-1 : ℝ)) * (4 * b) :=
              mul_le_mul_of_nonneg_left haff (by positivity)
          _ = L₁ * (1 + |u|) ^ (-1 : ℝ) := by dsimp [L₁]; ring
    have hL2_ge : 8 * b ≤ L₂ := le_max_right _ _
    have h2 : 8 * b * (1 + |u|) ^ (-2 : ℝ) ≤ L₂ * (1 + |u|) ^ (-2 : ℝ) :=
      mul_le_mul_of_nonneg_right hL2_ge (Real.rpow_nonneg (le_of_lt hu_pos) _)
    linarith
  · rw [if_neg hu_small, zero_add]
    push_neg at hu_small
    have hmono :
        (∫ r in (1 : ℝ)..R, r⁻¹ * (1 + |u + σ * (r * t)|) ^ (-3 : ℝ)) ≤
          ∫ _ in (1 : ℝ)..R, 8 * (1 + |u|) ^ (-3 : ℝ) := by
      rw [intervalIntegral.integral_of_le h1R, intervalIntegral.integral_of_le h1R]
      apply integral_mono_ae
      · exact (hcont_main.integrableOn_Icc).mono_set Ioc_subset_Icc_self
      · exact (continuousOn_const.integrableOn_Icc).mono_set Ioc_subset_Icc_self
      · exact (ae_restrict_mem measurableSet_Ioc).mono fun r hr => by
          have hrt : r * t ≤ |u| / 2 := by
            have h1 : r * t ≤ R * (2 / a) := mul_le_mul hr.2 ht.2 (le_of_lt ht_pos) (by linarith)
            linarith
          exact hfar_pt r (le_of_lt hr.1) hrt
    have hR_le : R - 1 ≤ (a / 4) * (1 + |u|) := by
      have h1 : (4 / a) * R < |u| := by
        have hrew : (4 / a) * R = 2 * (2 / a) * R := by ring
        linarith
      have h2 : R < (a / 4) * |u| := by
        have := mul_lt_mul_of_pos_left h1 (by positivity : 0 < a / 4)
        have heq : (a / 4) * ((4 / a) * R) = R := by field_simp <;> ring
        linarith
      nlinarith
    have hL2_ge : 2 * a ≤ L₂ := le_max_left _ _
    calc
      (∫ r in (1 : ℝ)..R, r⁻¹ * (1 + |u + σ * (r * t)|) ^ (-3 : ℝ))
          ≤ ∫ _ in (1 : ℝ)..R, 8 * (1 + |u|) ^ (-3 : ℝ) := hmono
      _ = (R - 1) * (8 * (1 + |u|) ^ (-3 : ℝ)) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
      _ ≤ ((a / 4) * (1 + |u|)) * (8 * (1 + |u|) ^ (-3 : ℝ)) :=
          mul_le_mul_of_nonneg_right hR_le (by positivity)
      _ = 2 * a * ((1 + |u|) ^ (1 : ℝ) * (1 + |u|) ^ (-3 : ℝ)) := by
          rw [Real.rpow_one]; ring
      _ = 2 * a * (1 + |u|) ^ (-2 : ℝ) := by
          rw [← Real.rpow_add hu_pos]; norm_num
      _ ≤ L₂ * (1 + |u|) ^ (-2 : ℝ) :=
          mul_le_mul_of_nonneg_right hL2_ge (Real.rpow_nonneg (le_of_lt hu_pos) _)

/-- Pointwise decay estimate on `kappa1D φ m_R t u` for `t` in the active compact band,
obtained from `SigmaExpansionProp d` and 3-fold integration by parts in `ρ`. -/
private lemma kappa1D_pointwise_bound (d : ℕ) (hd : 3 ≤ d)
    (hSig : SigmaExpansionProp d)
    (φ : ℝ → ℂ) (hφ_smooth : ContDiff ℝ (∞ : WithTop ℕ∞) φ)
    (hφ_cpt : HasCompactSupport φ)
    (χ : ℝ → ℂ) (hχ_smooth : ContDiff ℝ (∞ : WithTop ℕ∞) χ)
    (hχ_cpt : HasCompactSupport χ) (hχ_supp : tsupport χ ⊆ Ioo (1 / 2 : ℝ) 2)
    (a b : ℝ) (ha : 0 < a) (hab : a < b) (hφ_ab : tsupport φ ⊆ Ioo a b) :
    ∃ K₁ K₂ : ℝ, 0 ≤ K₁ ∧ 0 ≤ K₂ ∧ ∀ R : ℝ, 2 ≤ R →
      ∀ t ∈ Icc (1 / (2 * b)) (2 / a), ∀ u : ℝ,
        ‖kappa1D φ (testMult d hd χ R) t u‖ ≤
          (if |u| ≤ 2 * (2 / a) * R then K₁ * (1 + |u|) ^ (-1 : ℝ) else 0) +
          K₂ * (1 + |u|) ^ (-2 : ℝ) := by
  rcases hSig with ⟨b_pos, b_neg, hb_pos_sm, hb_neg_sm, hsig_eq, hsig_b, _⟩
  have hb : 0 < b := lt_trans ha hab
  have hab_le : a ≤ b := le_of_lt hab
  have hIcc_pos : Icc a b ⊆ Ioi (0 : ℝ) := fun ρ hρ => lt_of_lt_of_le ha hρ.1
  obtain ⟨L₁, L₂, hL₁, hL₂, hLint⟩ := integral_r_inv_osc_decay_le a b ha hab
  -- Bounds on iteratedDeriv k φ (k = 0..3) on Icc a b
  have hφ_Ioi : ContDiffOn ℝ (∞ : WithTop ℕ∞) φ (Ioi (0 : ℝ)) := hφ_smooth.contDiffOn
  have hφ_cont : ∀ k : ℕ, ContinuousOn (iteratedDeriv k φ) (Icc a b) := fun k =>
    (contDiffOn_iteratedDeriv_Ioi hφ_Ioi k).continuousOn.mono hIcc_pos
  obtain ⟨A₀, hA₀, hφ0_bd⟩ := exists_bound_on_Icc hab_le (hφ_cont 0)
  obtain ⟨A₁, hA₁, hφ1_bd⟩ := exists_bound_on_Icc hab_le (hφ_cont 1)
  obtain ⟨A₂, hA₂, hφ2_bd⟩ := exists_bound_on_Icc hab_le (hφ_cont 2)
  obtain ⟨A₃, hA₃, hφ3_bd⟩ := exists_bound_on_Icc hab_le (hφ_cont 3)
  -- Vanishing of φ, φ', φ'' at a and b
  have hU_open : IsOpen (tsupport φ)ᶜ := (isClosed_tsupport φ).isOpen_compl
  have hφ_zero_U : ∀ y ∈ (tsupport φ)ᶜ, φ y = 0 := by
    intro y hy; by_contra hne; exact hy (subset_tsupport φ hne)
  have hφ1_zero_U : ∀ y ∈ (tsupport φ)ᶜ, deriv φ y = 0 :=
    deriv_eq_zero_on_open hU_open hφ_zero_U
  have hφ2_zero_U : ∀ y ∈ (tsupport φ)ᶜ, deriv (deriv φ) y = 0 :=
    deriv_eq_zero_on_open hU_open hφ1_zero_U
  have haU : a ∈ (tsupport φ)ᶜ := fun h => lt_irrefl a (hφ_ab h).1
  have hbU : b ∈ (tsupport φ)ᶜ := fun h => lt_irrefl b (hφ_ab h).2
  -- Bounds on ρ^(-sDecay d) and its 3 derivatives on Icc a b
  set α : ℝ := -sDecay d
  let p0 : ℝ → ℂ := fun ρ => ((ρ ^ α : ℝ) : ℂ)
  let p1 : ℝ → ℂ := fun ρ => ((α * ρ ^ (α - 1) : ℝ) : ℂ)
  let p2 : ℝ → ℂ := fun ρ => ((α * (α - 1) * ρ ^ (α - 2) : ℝ) : ℂ)
  let p3 : ℝ → ℂ := fun ρ => ((α * (α - 1) * (α - 2) * ρ ^ (α - 3) : ℝ) : ℂ)
  have hp_d0 : ∀ ρ ∈ Icc a b, HasDerivAt p0 (p1 ρ) ρ := fun ρ hρ =>
    hasDerivAt_rpow_ofReal α (hIcc_pos hρ)
  have hp_d1 : ∀ ρ ∈ Icc a b, HasDerivAt p1 (p2 ρ) ρ := fun ρ hρ => by
    have h := (hasDerivAt_rpow_ofReal (α - 1) (hIcc_pos hρ)).const_mul (α : ℂ)
    have hf : (fun x : ℝ => (α : ℂ) * ((x ^ (α - 1) : ℝ) : ℂ)) = p1 := by
      ext x; simp [p1]
    rw [hf] at h
    convert h using 1
    dsimp [p2]
    have hexp : α - 1 - 1 = α - 2 := by ring
    rw [hexp]
    push_cast
    ring
  have hp_d2 : ∀ ρ ∈ Icc a b, HasDerivAt p2 (p3 ρ) ρ := fun ρ hρ => by
    have h := (hasDerivAt_rpow_ofReal (α - 2) (hIcc_pos hρ)).const_mul ((α * (α - 1) : ℝ) : ℂ)
    have hf : (fun x : ℝ => ((α * (α - 1) : ℝ) : ℂ) * ((x ^ (α - 2) : ℝ) : ℂ)) = p2 := by
      ext x; simp [p2]
    rw [hf] at h
    convert h using 1
    dsimp [p3]
    have hexp : α - 2 - 1 = α - 3 := by ring
    rw [hexp]
    push_cast
    ring
  have hp3_cont : ContinuousOn p3 (Icc a b) := by
    have hrp : ContinuousOn (fun ρ : ℝ => ρ ^ (α - 3)) (Icc a b) := by
      have heq : EqOn (fun ρ : ℝ => ρ ^ (α - 3))
          (fun ρ : ℝ => Real.exp (Real.log ρ * (α - 3))) (Icc a b) :=
        fun ρ hρ => Real.rpow_def_of_pos (hIcc_pos hρ) (α - 3)
      refine (Real.continuous_exp.comp_continuousOn
        ((Real.continuousOn_log.mono fun ρ hρ => ne_of_gt (hIcc_pos hρ)).mul
          (continuousOn_const : ContinuousOn (fun _ : ℝ => α - 3) (Icc a b)))).congr
          fun ρ hρ => heq hρ
    exact Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.mul hrp)
  obtain ⟨P₀, hP₀, hp0_bd⟩ := exists_bound_on_Icc hab_le (fun ρ hρ => (hp_d0 ρ hρ).continuousAt.continuousWithinAt)
  obtain ⟨P₁, hP₁, hp1_bd⟩ := exists_bound_on_Icc hab_le (fun ρ hρ => (hp_d1 ρ hρ).continuousAt.continuousWithinAt)
  obtain ⟨P₂, hP₂, hp2_bd⟩ := exists_bound_on_Icc hab_le (fun ρ hρ => (hp_d2 ρ hρ).continuousAt.continuousWithinAt)
  obtain ⟨P₃, hP₃, hp3_bd⟩ := exists_bound_on_Icc hab_le hp3_cont
  -- Bounds on iteratedDeriv k χ (k = 0..3) on the compact range of t * ρ
  set cLo : ℝ := a / (2 * b)
  set cHi : ℝ := 2 * b / a
  have hcLo_pos : 0 < cLo := by dsimp [cLo]; positivity
  have hc_le : cLo ≤ cHi := by
    dsimp [cLo, cHi]
    rw [div_le_div_iff₀ (by positivity) ha]
    nlinarith
  have hχ_Ioi : ContDiffOn ℝ (∞ : WithTop ℕ∞) χ (Ioi (0 : ℝ)) := hχ_smooth.contDiffOn
  have hχ_cont : ∀ k : ℕ, ContinuousOn (iteratedDeriv k χ) (Icc cLo cHi) := fun k =>
    (contDiffOn_iteratedDeriv_Ioi hχ_Ioi k).continuousOn.mono
      (fun x hx => lt_of_lt_of_le hcLo_pos hx.1)
  obtain ⟨X₀, hX₀, hχ0_bd⟩ := exists_bound_on_Icc hc_le (hχ_cont 0)
  obtain ⟨X₁, hX₁, hχ1_bd⟩ := exists_bound_on_Icc hc_le (hχ_cont 1)
  obtain ⟨X₂, hX₂, hχ2_bd⟩ := exists_bound_on_Icc hc_le (hχ_cont 2)
  obtain ⟨X₃, hX₃, hχ3_bd⟩ := exists_bound_on_Icc hc_le (hχ_cont 3)
  -- Bounds from hsig_b for k = 0, 1, 2, 3
  obtain ⟨Cb0, hCb0_pos, hCb0⟩ := hsig_b 0
  obtain ⟨Cb1, hCb1_pos, hCb1⟩ := hsig_b 1
  obtain ⟨Cb2, hCb2_pos, hCb2⟩ := hsig_b 2
  obtain ⟨Cb3, hCb3_pos, hCb3⟩ := hsig_b 3
  -- Combined uniform derivative bounds for the 4-factor product (φ * p0) * (χ(t·) * b_±(rt·))
  set U₀ : ℝ := A₀ * P₀
  set U₁ : ℝ := A₁ * P₀ + A₀ * P₁
  set U₂ : ℝ := A₂ * P₀ + 2 * (A₁ * P₁) + A₀ * P₂
  set U₃ : ℝ := A₃ * P₀ + 3 * (A₂ * P₁) + 3 * (A₁ * P₂) + A₀ * P₃
  have hU₀_nn : 0 ≤ U₀ := by dsimp [U₀]; positivity
  have hU₁_nn : 0 ≤ U₁ := by dsimp [U₁]; positivity
  have hU₂_nn : 0 ≤ U₂ := by dsimp [U₂]; positivity
  have hU₃_nn : 0 ≤ U₃ := by dsimp [U₃]; positivity
  set T : ℝ := 2 / a
  have hT_pos : 0 < T := by dsimp [T]; positivity
  set Y₀ : ℝ := X₀
  set Y₁ : ℝ := T * X₁
  set Y₂ : ℝ := T ^ 2 * X₂
  set Y₃ : ℝ := T ^ 3 * X₃
  have hY₀_nn : 0 ≤ Y₀ := by dsimp [Y₀]; positivity
  have hY₁_nn : 0 ≤ Y₁ := by dsimp [Y₁]; positivity
  have hY₂_nn : 0 ≤ Y₂ := by dsimp [Y₂]; positivity
  have hY₃_nn : 0 ≤ Y₃ := by dsimp [Y₃]; positivity
  set Z₀ : ℝ := Cb0
  set Z₁ : ℝ := Cb1 * a⁻¹
  set Z₂ : ℝ := Cb2 * (a ^ 2)⁻¹
  set Z₃ : ℝ := Cb3 * (a ^ 3)⁻¹
  have hZ₀_nn : 0 ≤ Z₀ := by dsimp [Z₀]; positivity
  have hZ₁_nn : 0 ≤ Z₁ := by dsimp [Z₁]; positivity
  have hZ₂_nn : 0 ≤ Z₂ := by dsimp [Z₂]; positivity
  have hZ₃_nn : 0 ≤ Z₃ := by dsimp [Z₃]; positivity
  set V₀ : ℝ := Y₀ * Z₀
  set V₁ : ℝ := Y₁ * Z₀ + Y₀ * Z₁
  set V₂ : ℝ := Y₂ * Z₀ + 2 * (Y₁ * Z₁) + Y₀ * Z₂
  set V₃ : ℝ := Y₃ * Z₀ + 3 * (Y₂ * Z₁) + 3 * (Y₁ * Z₂) + Y₀ * Z₃
  have hV₀_nn : 0 ≤ V₀ := by dsimp [V₀]; positivity
  have hV₁_nn : 0 ≤ V₁ := by dsimp [V₁]; positivity
  have hV₂_nn : 0 ≤ V₂ := by dsimp [V₂]; positivity
  have hV₃_nn : 0 ≤ V₃ := by dsimp [V₃]; positivity
  set M₀ : ℝ := U₀ * V₀
  set M₃ : ℝ := U₃ * V₀ + 3 * (U₂ * V₁) + 3 * (U₁ * V₂) + U₀ * V₃
  have hM₀_nn : 0 ≤ M₀ := by dsimp [M₀]; positivity
  have hM₃_nn : 0 ≤ M₃ := by dsimp [M₃]; positivity
  set Cscale : ℝ := (2 * b) ^ sDecay d * (2 * (8 * (b - a) * (M₀ + M₃)))
  have hCscale_nn : 0 ≤ Cscale := by
    dsimp [Cscale]
    have hba : 0 ≤ b - a := sub_nonneg.mpr hab_le
    positivity
  refine ⟨Cscale * L₁, Cscale * L₂, by positivity, by positivity, fun R hR t ht u => ?_⟩
  have h1R : (1 : ℝ) ≤ R := by linarith
  have ht_pos : 0 < t := lt_of_lt_of_le (by positivity) ht.1
  have ht_le_T : t ≤ T := ht.2
  have hs_pos : 0 < sDecay d := by
    unfold sDecay
    have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have ht_rpow_le : t ^ (-sDecay d) ≤ (2 * b) ^ sDecay d := by
    rw [Real.rpow_neg (le_of_lt ht_pos), ← Real.inv_rpow (le_of_lt ht_pos)]
    have hinv : t⁻¹ ≤ 2 * b := by
      have := inv_anti₀ (by positivity : (0 : ℝ) < 1 / (2 * b)) ht.1
      simpa using this
    exact Real.rpow_le_rpow (inv_nonneg.mpr (le_of_lt ht_pos)) hinv (le_of_lt hs_pos)
  -- Step 1: Express kappa1D as an iterated integral over Ioc a b × Ioc 1 R and apply Fubini
  have hκ_eq_Ioc :
      kappa1D φ (testMult d hd χ R) t u =
        ∫ ρ in Ioc a b, φ ρ * testMult d hd χ R (t * ρ) * ePhase (u * ρ) := by
    unfold kappa1D
    have hcongr : EqOn
        (fun ρ : ℝ => φ ρ * testMult d hd χ R (t * ρ) * ePhase (u * ρ))
        ((Icc a b).indicator (fun ρ : ℝ => φ ρ * testMult d hd χ R (t * ρ) * ePhase (u * ρ)))
        (Ioi (0 : ℝ)) := by
      intro ρ _
      by_cases hmem : ρ ∈ Icc a b
      · rw [Set.indicator_of_mem hmem]
      · have hφ0 : φ ρ = 0 := by
          by_contra hne
          exact hmem (Ioo_subset_Icc_self (hφ_ab (subset_tsupport φ hne)))
        simp [hmem, hφ0]
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, setIntegral_indicator measurableSet_Icc]
    have hinter : Ioi (0 : ℝ) ∩ Icc a b = Icc a b :=
      Set.inter_eq_right.mpr (fun ρ hρ => hIcc_pos hρ)
    rw [hinter, integral_Icc_eq_integral_Ioc]
  let G : ℝ × ℝ → ℂ := fun z =>
    let ρ := z.1
    let r := z.2
    (r : ℂ)⁻¹ * ePhase (-r) * (((t : ℝ) ^ α : ℝ) : ℂ) *
      (φ ρ * p0 ρ * (χ (t * ρ) * b_pos (r * t * ρ)) * ePhase ((u + r * t) * ρ) +
       φ ρ * p0 ρ * (χ (t * ρ) * b_neg (r * t * ρ)) * ePhase ((u + (-1) * (r * t)) * ρ))
  have hinner_eq : ∀ ρ ∈ Ioc a b,
      φ ρ * testMult d hd χ R (t * ρ) * ePhase (u * ρ) = ∫ r in Ioc (1 : ℝ) R, G (ρ, r) := by
    intro ρ hρ
    have hρ_pos : 0 < ρ := lt_trans ha hρ.1
    have htr_pos : 0 < t * ρ := mul_pos ht_pos hρ_pos
    have hξ_ne : (t * ρ) • e1 d hd ≠ 0 := by
      intro h0
      have h1 : ‖(t * ρ) • e1 d hd‖ = 0 := by rw [h0, norm_zero]
      rw [norm_smul, Real.norm_of_nonneg (le_of_lt htr_pos), norm_e1, mul_one] at h1
      linarith
    have hξ_norm : ‖(t * ρ) • e1 d hd‖ = t * ρ := by
      rw [norm_smul, Real.norm_of_nonneg (le_of_lt htr_pos), norm_e1, mul_one]
    have hHint_phase :
        Integrable (fun x : Space d => radialKernelH d R x * ePhase (-inner ℝ x ((t * ρ) • e1 d hd)))
          volume := by
      refine (radialKernelH_integrable d R).norm.mono' ?_ (Filter.Eventually.of_forall fun x => ?_)
      · exact (radialKernelH_measurable d R).aestronglyMeasurable.mul
          (ePhase_continuous.comp (continuous_id.inner continuous_const).neg).aestronglyMeasurable
      · rw [norm_mul, ePhase_norm, mul_one]
    have hFT :
        fourierTransform (radialKernelH d R) ((t * ρ) • e1 d hd) =
          ∫ r in Ioc (1 : ℝ) R,
            (r : ℂ)⁻¹ * ePhase (-r) * (((t : ℝ) ^ α : ℝ) : ℂ) * p0 ρ *
              (ePhase (r * (t * ρ)) * b_pos (r * t * ρ) +
               ePhase (-(r * (t * ρ))) * b_neg (r * t * ρ)) := by
      have hHmeas_phase :
          Measurable (fun x : Space d => radialKernelH d R x * ePhase (-inner ℝ x ((t * ρ) • e1 d hd))) :=
        (radialKernelH_measurable d R).mul
          (ePhase_continuous.comp (continuous_id.inner continuous_const).neg).measurable
      unfold fourierTransform
      rw [integral_polar_sphereMeasure d hd _ hHint_phase hHmeas_phase]
      have hcongr : EqOn
          (fun r : ℝ => ∫ x : Space d,
            radialKernelH d R x * ePhase (-inner ℝ x ((t * ρ) • e1 d hd)) ∂(sphereMeasure d r))
          ((Icc (1 : ℝ) R).indicator (fun r : ℝ =>
            (r : ℂ)⁻¹ * ePhase (-r) * (((t : ℝ) ^ α : ℝ) : ℂ) * p0 ρ *
              (ePhase (r * (t * ρ)) * b_pos (r * t * ρ) +
               ePhase (-(r * (t * ρ))) * b_neg (r * t * ρ))))
          (Ioi (0 : ℝ)) := by
        intro r hr
        dsimp only
        rw [sphereMeasure_integral_radialKernelH d R r hr ((t * ρ) • e1 d hd)]
        by_cases hmem : 1 ≤ r ∧ r ≤ R
        · have hmem' : r ∈ Icc (1 : ℝ) R := hmem
          rw [if_pos hmem, Set.indicator_of_mem hmem', hsig_eq r hr _ hξ_ne, hξ_norm]
          have hpow : r ^ (-(((d : ℝ) + 1) / 2)) * (r / (t * ρ)) ^ sDecay d =
              r⁻¹ * (t ^ α * ρ ^ α) := by
            have hrp : r ^ (-(((d : ℝ) + 1) / 2)) * r ^ sDecay d = r⁻¹ := by
              unfold sDecay
              rw [← Real.rpow_add hr]
              have hexp : -(((d : ℝ) + 1) / 2) + ((d : ℝ) - 1) / 2 = -1 := by ring
              rw [hexp, Real.rpow_neg_one]
            calc
              r ^ (-(((d : ℝ) + 1) / 2)) * (r / (t * ρ)) ^ sDecay d
                  = r ^ (-(((d : ℝ) + 1) / 2)) * (r ^ sDecay d / (t * ρ) ^ sDecay d) := by
                    rw [Real.div_rpow (le_of_lt hr) (le_of_lt htr_pos)]
              _ = (r ^ (-(((d : ℝ) + 1) / 2)) * r ^ sDecay d) * ((t * ρ) ^ sDecay d)⁻¹ := by
                    ring
              _ = r⁻¹ * (t * ρ) ^ α := by
                    rw [hrp, ← Real.rpow_neg (le_of_lt htr_pos)]
              _ = r⁻¹ * (t ^ α * ρ ^ α) := by
                    rw [Real.mul_rpow (le_of_lt ht_pos) (le_of_lt hρ_pos)]
          have hcast :
              (((r ^ (-(((d : ℝ) + 1) / 2)) : ℝ) : ℂ) * (((r / (t * ρ)) ^ sDecay d : ℝ) : ℂ)) =
                (r : ℂ)⁻¹ * (((t : ℝ) ^ α : ℝ) : ℂ) * p0 ρ := by
            rw [← Complex.ofReal_mul, hpow]
            dsimp [p0]
            push_cast
            ring
          have hrt_assoc : r * (t * ρ) = r * t * ρ := by ring
          rw [hrt_assoc]
          calc
            (((r ^ (-(((d : ℝ) + 1) / 2)) : ℝ) : ℂ) * ePhase (-r)) *
                ((((r / (t * ρ)) ^ sDecay d : ℝ) : ℂ) *
                  (ePhase (r * t * ρ) * b_pos (r * t * ρ) + ePhase (-(r * t * ρ)) * b_neg (r * t * ρ)))
                = ((((r ^ (-(((d : ℝ) + 1) / 2)) : ℝ) : ℂ) * (((r / (t * ρ)) ^ sDecay d : ℝ) : ℂ))) *
                    ePhase (-r) *
                    (ePhase (r * t * ρ) * b_pos (r * t * ρ) + ePhase (-(r * t * ρ)) * b_neg (r * t * ρ)) := by
                  ring
            _ = (r : ℂ)⁻¹ * ePhase (-r) * (((t : ℝ) ^ α : ℝ) : ℂ) * p0 ρ *
                  (ePhase (r * t * ρ) * b_pos (r * t * ρ) + ePhase (-(r * t * ρ)) * b_neg (r * t * ρ)) := by
                  rw [hcast]; ring
        · have hmem' : r ∉ Icc (1 : ℝ) R := hmem
          rw [if_neg hmem]
          simp [hmem']
      rw [setIntegral_congr_fun measurableSet_Ioi hcongr, setIntegral_indicator measurableSet_Icc]
      have hinter : Ioi (0 : ℝ) ∩ Icc (1 : ℝ) R = Icc (1 : ℝ) R :=
        Set.inter_eq_right.mpr (fun r hr => lt_of_lt_of_le zero_lt_one hr.1)
      rw [hinter, integral_Icc_eq_integral_Ioc]
    unfold testMult
    rw [hFT]
    rw [show φ ρ * (χ (t * ρ) * ∫ r in Ioc (1 : ℝ) R,
        (r : ℂ)⁻¹ * ePhase (-r) * (((t : ℝ) ^ α : ℝ) : ℂ) * p0 ρ *
          (ePhase (r * (t * ρ)) * b_pos (r * t * ρ) +
           ePhase (-(r * (t * ρ))) * b_neg (r * t * ρ))) * ePhase (u * ρ) =
        (φ ρ * χ (t * ρ) * ePhase (u * ρ)) *
          ∫ r in Ioc (1 : ℝ) R,
            (r : ℂ)⁻¹ * ePhase (-r) * (((t : ℝ) ^ α : ℝ) : ℂ) * p0 ρ *
              (ePhase (r * (t * ρ)) * b_pos (r * t * ρ) +
               ePhase (-(r * (t * ρ))) * b_neg (r * t * ρ)) by ring]
    rw [← integral_const_mul]
    congr 1
    ext r
    dsimp [G]
    have hp1 : ePhase (u * ρ) * ePhase (r * (t * ρ)) = ePhase ((u + r * t) * ρ) := by
      rw [← ePhase_add]; congr 1; ring
    have hp2 : ePhase (u * ρ) * ePhase (-(r * (t * ρ))) = ePhase ((u + (-1) * (r * t)) * ρ) := by
      rw [← ePhase_add]; congr 1; ring
    calc
      φ ρ * χ (t * ρ) * ePhase (u * ρ) *
          ((r : ℂ)⁻¹ * ePhase (-r) * (((t : ℝ) ^ α : ℝ) : ℂ) * p0 ρ *
            (ePhase (r * (t * ρ)) * b_pos (r * t * ρ) +
             ePhase (-(r * (t * ρ))) * b_neg (r * t * ρ)))
          = (r : ℂ)⁻¹ * ePhase (-r) * (((t : ℝ) ^ α : ℝ) : ℂ) *
              (φ ρ * p0 ρ * (χ (t * ρ) * b_pos (r * t * ρ)) * (ePhase (u * ρ) * ePhase (r * (t * ρ))) +
               φ ρ * p0 ρ * (χ (t * ρ) * b_neg (r * t * ρ)) * (ePhase (u * ρ) * ePhase (-(r * (t * ρ))))) := by
            ring
      _ = (r : ℂ)⁻¹ * ePhase (-r) * (((t : ℝ) ^ α : ℝ) : ℂ) *
            (φ ρ * p0 ρ * (χ (t * ρ) * b_pos (r * t * ρ)) * ePhase ((u + r * t) * ρ) +
             φ ρ * p0 ρ * (χ (t * ρ) * b_neg (r * t * ρ)) * ePhase ((u + (-1) * (r * t)) * ρ)) := by
            rw [hp1, hp2]
  have hG_cont : ContinuousOn G (Icc a b ×ˢ Icc (1 : ℝ) R) := by
    have hinv_r : ContinuousOn (fun z : ℝ × ℝ => (z.2 : ℂ)⁻¹) (Icc a b ×ˢ Icc (1 : ℝ) R) :=
      (Complex.continuous_ofReal.comp continuous_snd).continuousOn.inv₀ fun z hz =>
        Complex.ofReal_ne_zero.mpr (ne_of_gt (lt_of_lt_of_le zero_lt_one hz.2.1))
    have hp0_cont : ContinuousOn (fun z : ℝ × ℝ => p0 z.1) (Icc a b ×ˢ Icc (1 : ℝ) R) :=
      ContinuousOn.comp (s := Icc a b ×ˢ Icc (1 : ℝ) R) (t := Icc a b)
        (fun ρ hρ => (hp_d0 ρ hρ).continuousAt.continuousWithinAt)
        continuousOn_fst (fun z hz => hz.1)
    have hmap_pos : MapsTo (fun z : ℝ × ℝ => z.2 * t * z.1) (Icc a b ×ˢ Icc (1 : ℝ) R) (Ioi (0 : ℝ)) := by
      intro z hz
      exact mul_pos (mul_pos (lt_of_lt_of_le zero_lt_one hz.2.1) ht_pos) (hIcc_pos hz.1)
    have hbpos_c : ContinuousOn (fun z : ℝ × ℝ => b_pos (z.2 * t * z.1)) (Icc a b ×ˢ Icc (1 : ℝ) R) :=
      hb_pos_sm.continuousOn.comp
        ((continuous_snd.mul continuous_const).mul continuous_fst).continuousOn hmap_pos
    have hbneg_c : ContinuousOn (fun z : ℝ × ℝ => b_neg (z.2 * t * z.1)) (Icc a b ×ˢ Icc (1 : ℝ) R) :=
      hb_neg_sm.continuousOn.comp
        ((continuous_snd.mul continuous_const).mul continuous_fst).continuousOn hmap_pos
    have hφ_c : ContinuousOn (fun z : ℝ × ℝ => φ z.1) (Icc a b ×ˢ Icc (1 : ℝ) R) :=
      (hφ_smooth.continuous.comp continuous_fst).continuousOn
    have hχ_c : ContinuousOn (fun z : ℝ × ℝ => χ (t * z.1)) (Icc a b ×ˢ Icc (1 : ℝ) R) :=
      (hχ_smooth.continuous.comp (continuous_const.mul continuous_fst)).continuousOn
    have he1_c : ContinuousOn (fun z : ℝ × ℝ => ePhase (-z.2)) (Icc a b ×ˢ Icc (1 : ℝ) R) :=
      (ePhase_continuous.comp continuous_snd.neg).continuousOn
    have he2_c : ContinuousOn (fun z : ℝ × ℝ => ePhase ((u + z.2 * t) * z.1))
        (Icc a b ×ˢ Icc (1 : ℝ) R) :=
      (ePhase_continuous.comp
        ((continuous_const.add (continuous_snd.mul continuous_const)).mul continuous_fst)).continuousOn
    have he3_c : ContinuousOn (fun z : ℝ × ℝ => ePhase ((u + (-1) * (z.2 * t)) * z.1))
        (Icc a b ×ˢ Icc (1 : ℝ) R) :=
      (ePhase_continuous.comp
        ((continuous_const.add (continuous_const.mul (continuous_snd.mul continuous_const))).mul
          continuous_fst)).continuousOn
    exact ((hinv_r.mul he1_c).mul continuousOn_const).mul
      ((((hφ_c.mul hp0_cont).mul (hχ_c.mul hbpos_c)).mul he2_c).add
       (((hφ_c.mul hp0_cont).mul (hχ_c.mul hbneg_c)).mul he3_c))
  have hG_int : Integrable G ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc (1 : ℝ) R))) := by
    have h1 : IntegrableOn G (Ioc a b ×ˢ Ioc (1 : ℝ) R) (volume.prod volume) :=
      (hG_cont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
    have hprod_rest :
        (volume.prod volume).restrict (Ioc a b ×ˢ Ioc (1 : ℝ) R) =
          (volume.restrict (Ioc a b)).prod (volume.restrict (Ioc (1 : ℝ) R)) :=
      (Measure.prod_restrict (Ioc a b) (Ioc (1 : ℝ) R)).symm
    rw [IntegrableOn, hprod_rest] at h1
    exact h1
  have hκ_swap :
      kappa1D φ (testMult d hd χ R) t u =
        ∫ r in Ioc (1 : ℝ) R, ∫ ρ in Ioc a b, G (ρ, r) := by
    rw [hκ_eq_Ioc, setIntegral_congr_fun measurableSet_Ioc hinner_eq]
    exact integral_integral_swap hG_int
  -- Step 2: Apply 3-fold IBP in ρ for each fixed r ∈ Icc 1 R and each sign b_pos / b_neg
  have hibp_branch : ∀ (bs : ℝ → ℂ),
      ContDiffOn ℝ (∞ : WithTop ℕ∞) bs (Ioi (0 : ℝ)) →
      (∀ v : ℝ, 0 < v → ‖iteratedDeriv 0 bs v‖ ≤ Cb0 * v ^ (-((0 : ℕ) : ℝ))) →
      (∀ v : ℝ, 0 < v → ‖iteratedDeriv 1 bs v‖ ≤ Cb1 * v ^ (-((1 : ℕ) : ℝ))) →
      (∀ v : ℝ, 0 < v → ‖iteratedDeriv 2 bs v‖ ≤ Cb2 * v ^ (-((2 : ℕ) : ℝ))) →
      (∀ v : ℝ, 0 < v → ‖iteratedDeriv 3 bs v‖ ≤ Cb3 * v ^ (-((3 : ℕ) : ℝ))) →
      ∀ r ∈ Icc (1 : ℝ) R, ∀ lam : ℝ,
        ‖∫ ρ in a..b, (φ ρ * p0 ρ * (χ (t * ρ) * bs (r * t * ρ))) * ePhase (lam * ρ)‖ ≤
          8 * (b - a) * (M₀ + M₃) * (1 + |lam|) ^ (-3 : ℝ) := by
    intro bs hbs_sm hB0 hB1 hB2 hB3 r hr lam
    have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr.1
    have hrt_pos : 0 < r * t := mul_pos hr_pos ht_pos
    -- Factor 1: φ and its derivatives
    let f0 : ℝ → ℂ := fun ρ => φ ρ
    let f1 : ℝ → ℂ := fun ρ => iteratedDeriv 1 φ ρ
    let f2 : ℝ → ℂ := fun ρ => iteratedDeriv 2 φ ρ
    let f3 : ℝ → ℂ := fun ρ => iteratedDeriv 3 φ ρ
    have hf_d0 : ∀ ρ ∈ Icc a b, HasDerivAt f0 (f1 ρ) ρ := fun ρ hρ => by
      simpa [f0, f1, iteratedDeriv_zero] using
        hasDerivAt_iteratedDeriv_comp_mul hφ_Ioi zero_lt_one 0 (hIcc_pos hρ)
    have hf_d1 : ∀ ρ ∈ Icc a b, HasDerivAt f1 (f2 ρ) ρ := fun ρ hρ => by
      simpa [f1, f2] using
        hasDerivAt_iteratedDeriv_comp_mul hφ_Ioi zero_lt_one 1 (hIcc_pos hρ)
    have hf_d2 : ∀ ρ ∈ Icc a b, HasDerivAt f2 (f3 ρ) ρ := fun ρ hρ => by
      simpa [f2, f3] using
        hasDerivAt_iteratedDeriv_comp_mul hφ_Ioi zero_lt_one 2 (hIcc_pos hρ)
    -- Product 1: u = φ * p0
    let u0 : ℝ → ℂ := fun ρ => f0 ρ * p0 ρ
    let u1 : ℝ → ℂ := fun ρ => f1 ρ * p0 ρ + f0 ρ * p1 ρ
    let u2 : ℝ → ℂ := fun ρ => f2 ρ * p0 ρ + 2 * (f1 ρ * p1 ρ) + f0 ρ * p2 ρ
    let u3 : ℝ → ℂ := fun ρ => f3 ρ * p0 ρ + 3 * (f2 ρ * p1 ρ) + 3 * (f1 ρ * p2 ρ) + f0 ρ * p3 ρ
    have ⟨hu_d0, hu_d1, hu_d2⟩ := hasDeriv3_mul hf_d0 hf_d1 hf_d2 hp_d0 hp_d1 hp_d2
    have hu3_cont : ContinuousOn u3 (Icc a b) :=
      ((((hφ_cont 3).mul (fun ρ hρ => (hp_d0 ρ hρ).continuousAt.continuousWithinAt)).add
        (continuousOn_const.mul ((hφ_cont 2).mul (fun ρ hρ => (hp_d1 ρ hρ).continuousAt.continuousWithinAt)))).add
        (continuousOn_const.mul ((hφ_cont 1).mul (fun ρ hρ => (hp_d2 ρ hρ).continuousAt.continuousWithinAt)))).add
        ((hφ_smooth.continuous.continuousOn).mul hp3_cont)
    -- Factor 3: y_k(ρ) = t^k * iteratedDeriv k χ (t * ρ)
    let y0 : ℝ → ℂ := fun ρ => χ (t * ρ)
    let y1 : ℝ → ℂ := fun ρ => ((t : ℂ) ^ 1) * iteratedDeriv 1 χ (t * ρ)
    let y2 : ℝ → ℂ := fun ρ => ((t : ℂ) ^ 2) * iteratedDeriv 2 χ (t * ρ)
    let y3 : ℝ → ℂ := fun ρ => ((t : ℂ) ^ 3) * iteratedDeriv 3 χ (t * ρ)
    have hy_d0 : ∀ ρ ∈ Icc a b, HasDerivAt y0 (y1 ρ) ρ := fun ρ hρ => by
      simpa [y0, y1, iteratedDeriv_zero] using
        hasDerivAt_iteratedDeriv_comp_mul hχ_Ioi ht_pos 0 (hIcc_pos hρ)
    have hy_d1 : ∀ ρ ∈ Icc a b, HasDerivAt y1 (y2 ρ) ρ := fun ρ hρ =>
      hasDerivAt_iteratedDeriv_comp_mul hχ_Ioi ht_pos 1 (hIcc_pos hρ)
    have hy_d2 : ∀ ρ ∈ Icc a b, HasDerivAt y2 (y3 ρ) ρ := fun ρ hρ =>
      hasDerivAt_iteratedDeriv_comp_mul hχ_Ioi ht_pos 2 (hIcc_pos hρ)
    -- Factor 4: z_k(ρ) = (r*t)^k * iteratedDeriv k bs (r*t*ρ)
    let z0 : ℝ → ℂ := fun ρ => bs (r * t * ρ)
    let z1 : ℝ → ℂ := fun ρ => (((r * t : ℝ) : ℂ) ^ 1) * iteratedDeriv 1 bs (r * t * ρ)
    let z2 : ℝ → ℂ := fun ρ => (((r * t : ℝ) : ℂ) ^ 2) * iteratedDeriv 2 bs (r * t * ρ)
    let z3 : ℝ → ℂ := fun ρ => (((r * t : ℝ) : ℂ) ^ 3) * iteratedDeriv 3 bs (r * t * ρ)
    have hz_d0 : ∀ ρ ∈ Icc a b, HasDerivAt z0 (z1 ρ) ρ := fun ρ hρ => by
      simpa [z0, z1, iteratedDeriv_zero] using
        hasDerivAt_iteratedDeriv_comp_mul hbs_sm hrt_pos 0 (hIcc_pos hρ)
    have hz_d1 : ∀ ρ ∈ Icc a b, HasDerivAt z1 (z2 ρ) ρ := fun ρ hρ =>
      hasDerivAt_iteratedDeriv_comp_mul hbs_sm hrt_pos 1 (hIcc_pos hρ)
    have hz_d2 : ∀ ρ ∈ Icc a b, HasDerivAt z2 (z3 ρ) ρ := fun ρ hρ =>
      hasDerivAt_iteratedDeriv_comp_mul hbs_sm hrt_pos 2 (hIcc_pos hρ)
    -- Product 2: v = y0 * z0
    let v0 : ℝ → ℂ := fun ρ => y0 ρ * z0 ρ
    let v1 : ℝ → ℂ := fun ρ => y1 ρ * z0 ρ + y0 ρ * z1 ρ
    let v2 : ℝ → ℂ := fun ρ => y2 ρ * z0 ρ + 2 * (y1 ρ * z1 ρ) + y0 ρ * z2 ρ
    let v3 : ℝ → ℂ := fun ρ => y3 ρ * z0 ρ + 3 * (y2 ρ * z1 ρ) + 3 * (y1 ρ * z2 ρ) + y0 ρ * z3 ρ
    have ⟨hv_d0, hv_d1, hv_d2⟩ := hasDeriv3_mul hy_d0 hy_d1 hy_d2 hz_d0 hz_d1 hz_d2
    have hmap_t : MapsTo (fun ρ : ℝ => t * ρ) (Icc a b) (Icc cLo cHi) := by
      intro ρ hρ
      refine ⟨?_, ?_⟩
      · calc
          cLo = (1 / (2 * b)) * a := by dsimp [cLo]; ring
          _ ≤ t * ρ := mul_le_mul ht.1 hρ.1 (le_of_lt ha) (le_of_lt ht_pos)
      · calc
          t * ρ ≤ (2 / a) * b := mul_le_mul ht.2 hρ.2 (le_of_lt (hIcc_pos hρ)) (by positivity)
          _ = cHi := by dsimp [cHi]; ring
    have hy0_cont : ContinuousOn y0 (Icc a b) := fun ρ hρ => (hy_d0 ρ hρ).continuousAt.continuousWithinAt
    have hy1_cont : ContinuousOn y1 (Icc a b) := fun ρ hρ => (hy_d1 ρ hρ).continuousAt.continuousWithinAt
    have hy2_cont : ContinuousOn y2 (Icc a b) := fun ρ hρ => (hy_d2 ρ hρ).continuousAt.continuousWithinAt
    have hz0_cont : ContinuousOn z0 (Icc a b) := fun ρ hρ => (hz_d0 ρ hρ).continuousAt.continuousWithinAt
    have hz1_cont : ContinuousOn z1 (Icc a b) := fun ρ hρ => (hz_d1 ρ hρ).continuousAt.continuousWithinAt
    have hz2_cont : ContinuousOn z2 (Icc a b) := fun ρ hρ => (hz_d2 ρ hρ).continuousAt.continuousWithinAt
    have hy3_cont : ContinuousOn y3 (Icc a b) :=
      continuousOn_const.mul ((hχ_cont 3).comp
        (continuous_const.mul continuous_id : Continuous (fun ρ : ℝ => t * ρ)).continuousOn hmap_t)
    have hz3_cont : ContinuousOn z3 (Icc a b) :=
      continuousOn_const.mul ((contDiffOn_iteratedDeriv_Ioi hbs_sm 3).continuousOn.comp
        (continuous_const.mul continuous_id : Continuous (fun ρ : ℝ => r * t * ρ)).continuousOn
        (fun ρ hρ => mul_pos hrt_pos (hIcc_pos hρ)))
    have hv3_cont : ContinuousOn v3 (Icc a b) :=
      (((hy3_cont.mul hz0_cont).add
        (continuousOn_const.mul (hy2_cont.mul hz1_cont))).add
        (continuousOn_const.mul (hy1_cont.mul hz2_cont))).add
        (hy0_cont.mul hz3_cont)
    -- Product 3: F = u0 * v0
    let F0 : ℝ → ℂ := fun ρ => u0 ρ * v0 ρ
    let F1 : ℝ → ℂ := fun ρ => u1 ρ * v0 ρ + u0 ρ * v1 ρ
    let F2 : ℝ → ℂ := fun ρ => u2 ρ * v0 ρ + 2 * (u1 ρ * v1 ρ) + u0 ρ * v2 ρ
    let F3 : ℝ → ℂ := fun ρ => u3 ρ * v0 ρ + 3 * (u2 ρ * v1 ρ) + 3 * (u1 ρ * v2 ρ) + u0 ρ * v3 ρ
    have ⟨hF_d0, hF_d1, hF_d2⟩ := hasDeriv3_mul hu_d0 hu_d1 hu_d2 hv_d0 hv_d1 hv_d2
    have hu0_cont : ContinuousOn u0 (Icc a b) := fun ρ hρ => (hu_d0 ρ hρ).continuousAt.continuousWithinAt
    have hu1_cont : ContinuousOn u1 (Icc a b) := fun ρ hρ => (hu_d1 ρ hρ).continuousAt.continuousWithinAt
    have hu2_cont : ContinuousOn u2 (Icc a b) := fun ρ hρ => (hu_d2 ρ hρ).continuousAt.continuousWithinAt
    have hv0_cont : ContinuousOn v0 (Icc a b) := fun ρ hρ => (hv_d0 ρ hρ).continuousAt.continuousWithinAt
    have hv1_cont : ContinuousOn v1 (Icc a b) := fun ρ hρ => (hv_d1 ρ hρ).continuousAt.continuousWithinAt
    have hv2_cont : ContinuousOn v2 (Icc a b) := fun ρ hρ => (hv_d2 ρ hρ).continuousAt.continuousWithinAt
    have hF3_cont : ContinuousOn F3 (Icc a b) :=
      (((hu3_cont.mul hv0_cont).add
        (continuousOn_const.mul (hu2_cont.mul hv1_cont))).add
        (continuousOn_const.mul (hu1_cont.mul hv2_cont))).add
        (hu0_cont.mul hv3_cont)
    -- Boundary vanishing of F0, F1, F2 at a and b
    have hbd_end : ∀ x : ℝ, φ x = 0 → deriv φ x = 0 → deriv (deriv φ) x = 0 →
        F0 x = 0 ∧ F1 x = 0 ∧ F2 x = 0 := by
      intro x hx0 hx1 hx2
      have hf1x : f1 x = 0 := by dsimp [f1]; rw [iteratedDeriv_one]; exact hx1
      have hf2x : f2 x = 0 := by
        have h1 : iteratedDeriv 1 φ = deriv φ := by ext y; simp [iteratedDeriv_one]
        dsimp [f2]; rw [iteratedDeriv_succ, h1]; exact hx2
      have hu0x : u0 x = 0 := by dsimp [u0, f0]; rw [hx0, zero_mul]
      have hu1x : u1 x = 0 := by dsimp [u1, f0]; rw [hf1x, hx0, zero_mul, zero_mul, add_zero]
      have hu2x : u2 x = 0 := by
        dsimp [u2, f0]; rw [hf2x, hf1x, hx0]; ring
      exact ⟨by dsimp [F0]; rw [hu0x, zero_mul],
             by dsimp [F1]; rw [hu1x, hu0x]; ring,
             by dsimp [F2]; rw [hu2x, hu1x, hu0x]; ring⟩
    have hbd_a := hbd_end a (hφ_zero_U a haU) (hφ1_zero_U a haU) (hφ2_zero_U a haU)
    have hbd_b := hbd_end b (hφ_zero_U b hbU) (hφ1_zero_U b hbU) (hφ2_zero_U b hbU)
    -- Pointwise norm bounds on u_k, y_k, z_k, v_k, F_0, F_3 on Icc a b
    have hu_bds : ∀ ρ ∈ Icc a b,
        ‖u0 ρ‖ ≤ U₀ ∧ ‖u1 ρ‖ ≤ U₁ ∧ ‖u2 ρ‖ ≤ U₂ ∧ ‖u3 ρ‖ ≤ U₃ := by
      intro ρ hρ
      have h0 : ‖f0 ρ‖ ≤ A₀ := by simpa [f0, iteratedDeriv_zero] using hφ0_bd ρ hρ
      have h1 : ‖f1 ρ‖ ≤ A₁ := hφ1_bd ρ hρ
      have h2 : ‖f2 ρ‖ ≤ A₂ := hφ2_bd ρ hρ
      have h3 : ‖f3 ρ‖ ≤ A₃ := hφ3_bd ρ hρ
      have q0 := hp0_bd ρ hρ; have q1 := hp1_bd ρ hρ
      have q2 := hp2_bd ρ hρ; have q3 := hp3_bd ρ hρ
      refine ⟨?_, ?_, ?_, ?_⟩
      · dsimp [u0, U₀]; rw [norm_mul]; exact mul_le_mul h0 q0 (norm_nonneg _) hA₀
      · dsimp [u1, U₁]
        calc
          ‖f1 ρ * p0 ρ + f0 ρ * p1 ρ‖ ≤ ‖f1 ρ * p0 ρ‖ + ‖f0 ρ * p1 ρ‖ := norm_add_le _ _
          _ = ‖f1 ρ‖ * ‖p0 ρ‖ + ‖f0 ρ‖ * ‖p1 ρ‖ := by rw [norm_mul, norm_mul]
          _ ≤ A₁ * P₀ + A₀ * P₁ := add_le_add (mul_le_mul h1 q0 (norm_nonneg _) hA₁)
                (mul_le_mul h0 q1 (norm_nonneg _) hA₀)
      · dsimp [u2, U₂]
        calc
          ‖f2 ρ * p0 ρ + 2 * (f1 ρ * p1 ρ) + f0 ρ * p2 ρ‖
              ≤ ‖f2 ρ * p0 ρ + 2 * (f1 ρ * p1 ρ)‖ + ‖f0 ρ * p2 ρ‖ := norm_add_le _ _
          _ ≤ (‖f2 ρ * p0 ρ‖ + ‖(2 : ℂ) * (f1 ρ * p1 ρ)‖) + ‖f0 ρ * p2 ρ‖ :=
                add_le_add (norm_add_le _ _) le_rfl
          _ = ‖f2 ρ‖ * ‖p0 ρ‖ + 2 * (‖f1 ρ‖ * ‖p1 ρ‖) + ‖f0 ρ‖ * ‖p2 ρ‖ := by
                have h2c : ‖(2 : ℂ)‖ = 2 := by
                  rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.norm_real,
                    Real.norm_of_nonneg (by norm_num)]
                rw [norm_mul, norm_mul, norm_mul, norm_mul, h2c]
          _ ≤ A₂ * P₀ + 2 * (A₁ * P₁) + A₀ * P₂ :=
                add_le_add (add_le_add (mul_le_mul h2 q0 (norm_nonneg _) hA₂)
                  (mul_le_mul_of_nonneg_left (mul_le_mul h1 q1 (norm_nonneg _) hA₁) (by norm_num)))
                  (mul_le_mul h0 q2 (norm_nonneg _) hA₀)
      · dsimp [u3, U₃]
        calc
          ‖f3 ρ * p0 ρ + 3 * (f2 ρ * p1 ρ) + 3 * (f1 ρ * p2 ρ) + f0 ρ * p3 ρ‖
              ≤ ‖f3 ρ * p0 ρ + 3 * (f2 ρ * p1 ρ) + 3 * (f1 ρ * p2 ρ)‖ + ‖f0 ρ * p3 ρ‖ :=
                norm_add_le _ _
          _ ≤ (‖f3 ρ * p0 ρ + 3 * (f2 ρ * p1 ρ)‖ + ‖(3 : ℂ) * (f1 ρ * p2 ρ)‖) + ‖f0 ρ * p3 ρ‖ :=
                add_le_add (norm_add_le _ _) le_rfl
          _ ≤ ((‖f3 ρ * p0 ρ‖ + ‖(3 : ℂ) * (f2 ρ * p1 ρ)‖) + ‖(3 : ℂ) * (f1 ρ * p2 ρ)‖) + ‖f0 ρ * p3 ρ‖ :=
                add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl
          _ = ‖f3 ρ‖ * ‖p0 ρ‖ + 3 * (‖f2 ρ‖ * ‖p1 ρ‖) + 3 * (‖f1 ρ‖ * ‖p2 ρ‖) + ‖f0 ρ‖ * ‖p3 ρ‖ := by
                have h3c : ‖(3 : ℂ)‖ = 3 := by
                  rw [show (3 : ℂ) = ((3 : ℝ) : ℂ) by norm_num, Complex.norm_real,
                    Real.norm_of_nonneg (by norm_num)]
                rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, h3c]
          _ ≤ A₃ * P₀ + 3 * (A₂ * P₁) + 3 * (A₁ * P₂) + A₀ * P₃ :=
                add_le_add
                  (add_le_add
                    (add_le_add (mul_le_mul h3 q0 (norm_nonneg _) hA₃)
                      (mul_le_mul_of_nonneg_left (mul_le_mul h2 q1 (norm_nonneg _) hA₂) (by norm_num)))
                    (mul_le_mul_of_nonneg_left (mul_le_mul h1 q2 (norm_nonneg _) hA₁) (by norm_num)))
                  (mul_le_mul h0 q3 (norm_nonneg _) hA₀)
    have hv_bds : ∀ ρ ∈ Icc a b,
        ‖v0 ρ‖ ≤ V₀ ∧ ‖v1 ρ‖ ≤ V₁ ∧ ‖v2 ρ‖ ≤ V₂ ∧ ‖v3 ρ‖ ≤ V₃ := by
      intro ρ hρ
      have hρ_pos : 0 < ρ := hIcc_pos hρ
      have hv_pos : 0 < r * t * ρ := mul_pos hrt_pos hρ_pos
      have htρ_mem : t * ρ ∈ Icc cLo cHi := hmap_t hρ
      have hy0 : ‖y0 ρ‖ ≤ Y₀ := by simpa [y0, Y₀, iteratedDeriv_zero] using hχ0_bd (t * ρ) htρ_mem
      have hy1 : ‖y1 ρ‖ ≤ Y₁ := by
        dsimp [y1, Y₁]
        rw [norm_mul, norm_pow, pow_one, Complex.norm_real, Real.norm_of_nonneg (le_of_lt ht_pos)]
        exact mul_le_mul ht_le_T (hχ1_bd (t * ρ) htρ_mem) (norm_nonneg _) (le_of_lt hT_pos)
      have hy2 : ‖y2 ρ‖ ≤ Y₂ := by
        dsimp [y2, Y₂]
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (le_of_lt ht_pos)]
        exact mul_le_mul (pow_le_pow_left₀ (le_of_lt ht_pos) ht_le_T 2)
          (hχ2_bd (t * ρ) htρ_mem) (norm_nonneg _) (by positivity)
      have hy3 : ‖y3 ρ‖ ≤ Y₃ := by
        dsimp [y3, Y₃]
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (le_of_lt ht_pos)]
        exact mul_le_mul (pow_le_pow_left₀ (le_of_lt ht_pos) ht_le_T 3)
          (hχ3_bd (t * ρ) htρ_mem) (norm_nonneg _) (by positivity)
      have hz0 : ‖z0 ρ‖ ≤ Z₀ := by
        have h := hB0 (r * t * ρ) hv_pos
        simpa [z0, Z₀, iteratedDeriv_zero] using h
      have hz1 : ‖z1 ρ‖ ≤ Z₁ := by
        have h := hB1 (r * t * ρ) hv_pos
        simp only [Nat.cast_one, Real.rpow_neg_one] at h
        dsimp [z1, Z₁]
        rw [norm_mul, norm_pow, pow_one, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hrt_pos)]
        calc
          r * t * ‖iteratedDeriv 1 bs (r * t * ρ)‖
              ≤ r * t * (Cb1 * (r * t * ρ)⁻¹) := mul_le_mul_of_nonneg_left h (le_of_lt hrt_pos)
          _ = Cb1 * ρ⁻¹ := by
              have hrt_ne : r * t ≠ 0 := ne_of_gt hrt_pos
              have hρ_ne : ρ ≠ 0 := ne_of_gt hρ_pos
              field_simp <;> ring
          _ ≤ Cb1 * a⁻¹ := mul_le_mul_of_nonneg_left (inv_anti₀ ha hρ.1) (le_of_lt hCb1_pos)
      have hz2 : ‖z2 ρ‖ ≤ Z₂ := by
        have h := hB2 (r * t * ρ) hv_pos
        rw [Real.rpow_neg (le_of_lt hv_pos), Real.rpow_natCast] at h
        dsimp [z2, Z₂]
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hrt_pos)]
        calc
          (r * t) ^ 2 * ‖iteratedDeriv 2 bs (r * t * ρ)‖
              ≤ (r * t) ^ 2 * (Cb2 * ((r * t * ρ) ^ 2)⁻¹) :=
            mul_le_mul_of_nonneg_left h (by positivity)
          _ = Cb2 * (ρ ^ 2)⁻¹ := by
              have hrt_ne : r * t ≠ 0 := ne_of_gt hrt_pos
              have hρ_ne : ρ ≠ 0 := ne_of_gt hρ_pos
              rw [mul_pow]; field_simp <;> ring
          _ ≤ Cb2 * (a ^ 2)⁻¹ :=
            mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) (pow_le_pow_left₀ (le_of_lt ha) hρ.1 2))
              (le_of_lt hCb2_pos)
      have hz3 : ‖z3 ρ‖ ≤ Z₃ := by
        have h := hB3 (r * t * ρ) hv_pos
        rw [Real.rpow_neg (le_of_lt hv_pos), Real.rpow_natCast] at h
        dsimp [z3, Z₃]
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hrt_pos)]
        calc
          (r * t) ^ 3 * ‖iteratedDeriv 3 bs (r * t * ρ)‖
              ≤ (r * t) ^ 3 * (Cb3 * ((r * t * ρ) ^ 3)⁻¹) :=
            mul_le_mul_of_nonneg_left h (by positivity)
          _ = Cb3 * (ρ ^ 3)⁻¹ := by
              have hrt_ne : r * t ≠ 0 := ne_of_gt hrt_pos
              have hρ_ne : ρ ≠ 0 := ne_of_gt hρ_pos
              rw [mul_pow]; field_simp <;> ring
          _ ≤ Cb3 * (a ^ 3)⁻¹ :=
            mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) (pow_le_pow_left₀ (le_of_lt ha) hρ.1 3))
              (le_of_lt hCb3_pos)
      refine ⟨?_, ?_, ?_, ?_⟩
      · dsimp [v0, V₀]; rw [norm_mul]; exact mul_le_mul hy0 hz0 (norm_nonneg _) (by positivity)
      · dsimp [v1, V₁]
        calc
          ‖y1 ρ * z0 ρ + y0 ρ * z1 ρ‖ ≤ ‖y1 ρ * z0 ρ‖ + ‖y0 ρ * z1 ρ‖ := norm_add_le _ _
          _ = ‖y1 ρ‖ * ‖z0 ρ‖ + ‖y0 ρ‖ * ‖z1 ρ‖ := by simp only [norm_mul]
          _ ≤ Y₁ * Z₀ + Y₀ * Z₁ := add_le_add (mul_le_mul hy1 hz0 (norm_nonneg _) (by positivity))
                (mul_le_mul hy0 hz1 (norm_nonneg _) (by positivity))
      · dsimp [v2, V₂]
        calc
          ‖y2 ρ * z0 ρ + 2 * (y1 ρ * z1 ρ) + y0 ρ * z2 ρ‖
              ≤ ‖y2 ρ * z0 ρ + 2 * (y1 ρ * z1 ρ)‖ + ‖y0 ρ * z2 ρ‖ := norm_add_le _ _
          _ ≤ (‖y2 ρ * z0 ρ‖ + ‖(2 : ℂ) * (y1 ρ * z1 ρ)‖) + ‖y0 ρ * z2 ρ‖ :=
                add_le_add (norm_add_le _ _) le_rfl
          _ = ‖y2 ρ‖ * ‖z0 ρ‖ + 2 * (‖y1 ρ‖ * ‖z1 ρ‖) + ‖y0 ρ‖ * ‖z2 ρ‖ := by
                have h2c : ‖(2 : ℂ)‖ = 2 := by
                  rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.norm_real,
                    Real.norm_of_nonneg (by norm_num)]
                simp only [norm_mul, h2c]
          _ ≤ Y₂ * Z₀ + 2 * (Y₁ * Z₁) + Y₀ * Z₂ :=
                add_le_add (add_le_add (mul_le_mul hy2 hz0 (norm_nonneg _) (by positivity))
                  (mul_le_mul_of_nonneg_left (mul_le_mul hy1 hz1 (norm_nonneg _) (by positivity)) (by norm_num)))
                  (mul_le_mul hy0 hz2 (norm_nonneg _) (by positivity))
      · dsimp [v3, V₃]
        calc
          ‖y3 ρ * z0 ρ + 3 * (y2 ρ * z1 ρ) + 3 * (y1 ρ * z2 ρ) + y0 ρ * z3 ρ‖
              ≤ ‖y3 ρ * z0 ρ + 3 * (y2 ρ * z1 ρ) + 3 * (y1 ρ * z2 ρ)‖ + ‖y0 ρ * z3 ρ‖ :=
                norm_add_le _ _
          _ ≤ (‖y3 ρ * z0 ρ + 3 * (y2 ρ * z1 ρ)‖ + ‖(3 : ℂ) * (y1 ρ * z2 ρ)‖) + ‖y0 ρ * z3 ρ‖ :=
                add_le_add (norm_add_le _ _) le_rfl
          _ ≤ ((‖y3 ρ * z0 ρ‖ + ‖(3 : ℂ) * (y2 ρ * z1 ρ)‖) + ‖(3 : ℂ) * (y1 ρ * z2 ρ)‖) + ‖y0 ρ * z3 ρ‖ :=
                add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl
          _ = ‖y3 ρ‖ * ‖z0 ρ‖ + 3 * (‖y2 ρ‖ * ‖z1 ρ‖) + 3 * (‖y1 ρ‖ * ‖z2 ρ‖) + ‖y0 ρ‖ * ‖z3 ρ‖ := by
                have h3c : ‖(3 : ℂ)‖ = 3 := by
                  rw [show (3 : ℂ) = ((3 : ℝ) : ℂ) by norm_num, Complex.norm_real,
                    Real.norm_of_nonneg (by norm_num)]
                simp only [norm_mul, h3c]
          _ ≤ Y₃ * Z₀ + 3 * (Y₂ * Z₁) + 3 * (Y₁ * Z₂) + Y₀ * Z₃ :=
                add_le_add
                  (add_le_add
                    (add_le_add (mul_le_mul hy3 hz0 (norm_nonneg _) (by positivity))
                      (mul_le_mul_of_nonneg_left (mul_le_mul hy2 hz1 (norm_nonneg _) (by positivity)) (by norm_num)))
                    (mul_le_mul_of_nonneg_left (mul_le_mul hy1 hz2 (norm_nonneg _) (by positivity)) (by norm_num)))
                  (mul_le_mul hy0 hz3 (norm_nonneg _) (by positivity))
    have hF0_bd : ∀ ρ ∈ Icc a b, ‖F0 ρ‖ ≤ M₀ := by
      intro ρ hρ
      dsimp [F0, M₀]; rw [norm_mul]
      exact mul_le_mul (hu_bds ρ hρ).1 (hv_bds ρ hρ).1 (norm_nonneg _) (by positivity)
    have hF3_bd : ∀ ρ ∈ Icc a b, ‖F3 ρ‖ ≤ M₃ := by
      intro ρ hρ
      obtain ⟨hu0, hu1, hu2, hu3⟩ := hu_bds ρ hρ
      obtain ⟨hv0, hv1, hv2, hv3⟩ := hv_bds ρ hρ
      dsimp [F3, M₃]
      calc
        ‖u3 ρ * v0 ρ + 3 * (u2 ρ * v1 ρ) + 3 * (u1 ρ * v2 ρ) + u0 ρ * v3 ρ‖
            ≤ ‖u3 ρ * v0 ρ + 3 * (u2 ρ * v1 ρ) + 3 * (u1 ρ * v2 ρ)‖ + ‖u0 ρ * v3 ρ‖ :=
              norm_add_le _ _
        _ ≤ (‖u3 ρ * v0 ρ + 3 * (u2 ρ * v1 ρ)‖ + ‖(3 : ℂ) * (u1 ρ * v2 ρ)‖) + ‖u0 ρ * v3 ρ‖ :=
              add_le_add (norm_add_le _ _) le_rfl
        _ ≤ ((‖u3 ρ * v0 ρ‖ + ‖(3 : ℂ) * (u2 ρ * v1 ρ)‖) + ‖(3 : ℂ) * (u1 ρ * v2 ρ)‖) + ‖u0 ρ * v3 ρ‖ :=
              add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl
        _ = ‖u3 ρ‖ * ‖v0 ρ‖ + 3 * (‖u2 ρ‖ * ‖v1 ρ‖) + 3 * (‖u1 ρ‖ * ‖v2 ρ‖) + ‖u0 ρ‖ * ‖v3 ρ‖ := by
              have h3c : ‖(3 : ℂ)‖ = 3 := by
                rw [show (3 : ℂ) = ((3 : ℝ) : ℂ) by norm_num, Complex.norm_real,
                  Real.norm_of_nonneg (by norm_num)]
              simp only [norm_mul, h3c]
        _ ≤ U₃ * V₀ + 3 * (U₂ * V₁) + 3 * (U₁ * V₂) + U₀ * V₃ :=
              add_le_add
                (add_le_add
                  (add_le_add (mul_le_mul hu3 hv0 (norm_nonneg _) (by positivity))
                    (mul_le_mul_of_nonneg_left (mul_le_mul hu2 hv1 (norm_nonneg _) (by positivity)) (by norm_num)))
                  (mul_le_mul_of_nonneg_left (mul_le_mul hu1 hv2 (norm_nonneg _) (by positivity)) (by norm_num)))
                (mul_le_mul hu0 hv3 (norm_nonneg _) (by positivity))
    exact ibp_osc_bound hab_le hF_d0 hF_d1 hF_d2 hF3_cont hbd_a hbd_b hM₀_nn hM₃_nn hF0_bd hF3_bd lam
  -- Step 3: Bound the outer r-integral using hibp_branch and integral_r_inv_osc_decay_le
  have houter_pt : ∀ r ∈ Ioc (1 : ℝ) R,
      ‖∫ ρ in Ioc a b, G (ρ, r)‖ ≤
        (2 * b) ^ sDecay d * (8 * (b - a) * (M₀ + M₃)) *
          (r⁻¹ * (1 + |u + (1 : ℝ) * (r * t)|) ^ (-3 : ℝ) +
           r⁻¹ * (1 + |u + (-1 : ℝ) * (r * t)|) ^ (-3 : ℝ)) := by
    intro r hr
    have hr_pos : 0 < r := lt_trans zero_lt_one hr.1
    have hpull :
        (∫ ρ in Ioc a b, G (ρ, r)) =
          ((r : ℂ)⁻¹ * ePhase (-r) * (((t : ℝ) ^ α : ℝ) : ℂ)) *
            ((∫ ρ in a..b, (φ ρ * p0 ρ * (χ (t * ρ) * b_pos (r * t * ρ))) *
                ePhase ((u + r * t) * ρ)) +
             (∫ ρ in a..b, (φ ρ * p0 ρ * (χ (t * ρ) * b_neg (r * t * ρ))) *
                ePhase ((u + (-1) * (r * t)) * ρ))) := by
      have hG_r : (fun ρ : ℝ => G (ρ, r)) = fun ρ =>
          ((r : ℂ)⁻¹ * ePhase (-r) * (((t : ℝ) ^ α : ℝ) : ℂ)) *
            ((φ ρ * p0 ρ * (χ (t * ρ) * b_pos (r * t * ρ))) * ePhase ((u + r * t) * ρ) +
             (φ ρ * p0 ρ * (χ (t * ρ) * b_neg (r * t * ρ))) * ePhase ((u + (-1) * (r * t)) * ρ)) := by
        ext ρ; rfl
      rw [hG_r, integral_const_mul]
      congr 1
      have hc1 : ContinuousOn
          (fun ρ : ℝ => (φ ρ * p0 ρ * (χ (t * ρ) * b_pos (r * t * ρ))) * ePhase ((u + r * t) * ρ))
          (Icc a b) :=
        (((hφ_smooth.continuous.continuousOn.mul
            (fun ρ hρ => (hp_d0 ρ hρ).continuousAt.continuousWithinAt)).mul
          ((hχ_smooth.continuous.comp (continuous_const.mul continuous_id)).continuousOn.mul
            (hb_pos_sm.continuousOn.comp
              (continuous_const.mul continuous_id : Continuous (fun ρ : ℝ => r * t * ρ)).continuousOn
              (fun ρ hρ => mul_pos (mul_pos hr_pos ht_pos) (hIcc_pos hρ))))).mul
          (ePhase_continuous.comp (continuous_const.mul continuous_id)).continuousOn)
      have hc2 : ContinuousOn
          (fun ρ : ℝ => (φ ρ * p0 ρ * (χ (t * ρ) * b_neg (r * t * ρ))) *
            ePhase ((u + (-1) * (r * t)) * ρ))
          (Icc a b) :=
        (((hφ_smooth.continuous.continuousOn.mul
            (fun ρ hρ => (hp_d0 ρ hρ).continuousAt.continuousWithinAt)).mul
          ((hχ_smooth.continuous.comp (continuous_const.mul continuous_id)).continuousOn.mul
            (hb_neg_sm.continuousOn.comp
              (continuous_const.mul continuous_id : Continuous (fun ρ : ℝ => r * t * ρ)).continuousOn
              (fun ρ hρ => mul_pos (mul_pos hr_pos ht_pos) (hIcc_pos hρ))))).mul
          (ePhase_continuous.comp (continuous_const.mul continuous_id)).continuousOn)
      rw [integral_add (hc1.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
        (hc2.integrableOn_Icc.mono_set Ioc_subset_Icc_self),
        intervalIntegral.integral_of_le hab_le, intervalIntegral.integral_of_le hab_le]
    rw [hpull, norm_mul]
    have hpre_norm : ‖(r : ℂ)⁻¹ * ePhase (-r) * (((t : ℝ) ^ α : ℝ) : ℂ)‖ = r⁻¹ * t ^ (-sDecay d) := by
      rw [norm_mul, norm_mul, norm_inv, ePhase_norm, mul_one, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (le_of_lt hr_pos),
        Real.norm_of_nonneg (Real.rpow_nonneg (le_of_lt ht_pos) _)]
    rw [hpre_norm]
    set I_pos : ℂ := ∫ ρ in a..b,
      (φ ρ * p0 ρ * (χ (t * ρ) * b_pos (r * t * ρ))) * ePhase ((u + r * t) * ρ)
    set I_neg : ℂ := ∫ ρ in a..b,
      (φ ρ * p0 ρ * (χ (t * ρ) * b_neg (r * t * ρ))) * ePhase ((u + (-1) * (r * t)) * ρ)
    have hb_p : ‖I_pos‖ ≤ 8 * (b - a) * (M₀ + M₃) * (1 + |u + r * t|) ^ (-3 : ℝ) :=
      hibp_branch b_pos hb_pos_sm (fun v hv => (hCb0 v hv).1) (fun v hv => (hCb1 v hv).1)
        (fun v hv => (hCb2 v hv).1) (fun v hv => (hCb3 v hv).1) r (Ioc_subset_Icc_self hr) (u + r * t)
    have hb_n : ‖I_neg‖ ≤ 8 * (b - a) * (M₀ + M₃) * (1 + |u + (-1) * (r * t)|) ^ (-3 : ℝ) :=
      hibp_branch b_neg hb_neg_sm (fun v hv => (hCb0 v hv).2) (fun v hv => (hCb1 v hv).2)
        (fun v hv => (hCb2 v hv).2) (fun v hv => (hCb3 v hv).2) r (Ioc_subset_Icc_self hr)
        (u + (-1) * (r * t))
    have hsum_le :
        ‖I_pos + I_neg‖ ≤
          8 * (b - a) * (M₀ + M₃) *
            ((1 + |u + (1 : ℝ) * (r * t)|) ^ (-3 : ℝ) +
             (1 + |u + (-1 : ℝ) * (r * t)|) ^ (-3 : ℝ)) := by
      calc
        ‖I_pos + I_neg‖ ≤ ‖I_pos‖ + ‖I_neg‖ := norm_add_le I_pos I_neg
        _ ≤ 8 * (b - a) * (M₀ + M₃) * (1 + |u + r * t|) ^ (-3 : ℝ) +
            8 * (b - a) * (M₀ + M₃) * (1 + |u + (-1) * (r * t)|) ^ (-3 : ℝ) := add_le_add hb_p hb_n
        _ = 8 * (b - a) * (M₀ + M₃) *
              ((1 + |u + (1 : ℝ) * (r * t)|) ^ (-3 : ℝ) +
               (1 + |u + (-1 : ℝ) * (r * t)|) ^ (-3 : ℝ)) := by simp only [one_mul]; ring
    calc
      r⁻¹ * t ^ (-sDecay d) * ‖I_pos + I_neg‖
          ≤ r⁻¹ * (2 * b) ^ sDecay d *
              (8 * (b - a) * (M₀ + M₃) *
                ((1 + |u + (1 : ℝ) * (r * t)|) ^ (-3 : ℝ) +
                 (1 + |u + (-1 : ℝ) * (r * t)|) ^ (-3 : ℝ))) :=
            mul_le_mul (mul_le_mul_of_nonneg_left ht_rpow_le (inv_nonneg.mpr (le_of_lt hr_pos)))
              hsum_le (norm_nonneg _) (by positivity)
      _ = (2 * b) ^ sDecay d * (8 * (b - a) * (M₀ + M₃)) *
            (r⁻¹ * (1 + |u + (1 : ℝ) * (r * t)|) ^ (-3 : ℝ) +
             r⁻¹ * (1 + |u + (-1 : ℝ) * (r * t)|) ^ (-3 : ℝ)) := by ring
  have hr_int_left : IntegrableOn (fun r : ℝ => ‖∫ ρ in Ioc a b, G (ρ, r)‖) (Ioc (1 : ℝ) R) volume :=
    hG_int.integral_prod_right.norm
  have hdec_cont : ∀ σ : ℝ, ContinuousOn (fun r : ℝ => r⁻¹ * (1 + |u + σ * (r * t)|) ^ (-3 : ℝ))
      (Icc (1 : ℝ) R) := by
    intro σ
    have heq : (fun r : ℝ => (1 + |u + σ * (r * t)|) ^ (-3 : ℝ)) =
        fun r : ℝ => ((1 + |u + σ * (r * t)|) ^ 3)⁻¹ := by
      ext r
      have h1 : 0 < 1 + |u + σ * (r * t)| := by linarith [abs_nonneg (u + σ * (r * t))]
      rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg (le_of_lt h1),
        Real.rpow_natCast]
    refine (continuousOn_id.inv₀ fun r (hr : r ∈ Icc (1 : ℝ) R) =>
      ne_of_gt (lt_of_lt_of_le zero_lt_one hr.1)).mul ?_
    rw [heq]
    exact ((((continuous_const.add
      (continuous_const.add (continuous_const.mul (continuous_id.mul continuous_const))).abs)).pow 3).inv₀
        fun r => by
          change (1 + |u + σ * (r * t)|) ^ 3 ≠ 0
          exact pow_ne_zero 3 (by linarith [abs_nonneg (u + σ * (r * t))])).continuousOn
  have hpos_int : IntegrableOn (fun r : ℝ => r⁻¹ * (1 + |u + (1 : ℝ) * (r * t)|) ^ (-3 : ℝ))
      (Ioc (1 : ℝ) R) volume :=
    ((hdec_cont 1).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hneg_int : IntegrableOn (fun r : ℝ => r⁻¹ * (1 + |u + (-1 : ℝ) * (r * t)|) ^ (-3 : ℝ))
      (Ioc (1 : ℝ) R) volume :=
    ((hdec_cont (-1)).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hL_pos := hLint R hR t ht 1 (by norm_num) u
  have hL_neg := hLint R hR t ht (-1) (by norm_num) u
  calc
    ‖kappa1D φ (testMult d hd χ R) t u‖
        = ‖∫ r in Ioc (1 : ℝ) R, ∫ ρ in Ioc a b, G (ρ, r)‖ := by rw [hκ_swap]
    _ ≤ ∫ r in Ioc (1 : ℝ) R, ‖∫ ρ in Ioc a b, G (ρ, r)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ r in Ioc (1 : ℝ) R,
          (2 * b) ^ sDecay d * (8 * (b - a) * (M₀ + M₃)) *
            (r⁻¹ * (1 + |u + (1 : ℝ) * (r * t)|) ^ (-3 : ℝ) +
             r⁻¹ * (1 + |u + (-1 : ℝ) * (r * t)|) ^ (-3 : ℝ)) :=
        integral_mono_ae hr_int_left ((hpos_int.add hneg_int).const_mul _)
          ((ae_restrict_mem measurableSet_Ioc).mono houter_pt)
    _ = (2 * b) ^ sDecay d * (8 * (b - a) * (M₀ + M₃)) *
          ((∫ r in (1 : ℝ)..R, r⁻¹ * (1 + |u + (1 : ℝ) * (r * t)|) ^ (-3 : ℝ)) +
           (∫ r in (1 : ℝ)..R, r⁻¹ * (1 + |u + (-1 : ℝ) * (r * t)|) ^ (-3 : ℝ))) := by
        rw [integral_const_mul, integral_add hpos_int hneg_int,
          intervalIntegral.integral_of_le h1R, intervalIntegral.integral_of_le h1R]
    _ ≤ (2 * b) ^ sDecay d * (8 * (b - a) * (M₀ + M₃)) *
          (2 * ((if |u| ≤ 2 * (2 / a) * R then L₁ * (1 + |u|) ^ (-1 : ℝ) else 0) +
                L₂ * (1 + |u|) ^ (-2 : ℝ))) := by
        apply mul_le_mul_of_nonneg_left _ (by have hba : 0 ≤ b - a := sub_nonneg.mpr hab_le; positivity)
        dsimp only [T] at hL_pos hL_neg
        linarith
    _ = (if |u| ≤ 2 * (2 / a) * R then (Cscale * L₁) * (1 + |u|) ^ (-1 : ℝ) else 0) +
        (Cscale * L₂) * (1 + |u|) ^ (-2 : ℝ) := by
        dsimp [Cscale]
        split_ifs <;> ring

private lemma dyadic_shell_pos_vol (k : ℕ) :
    volume (Ico ((2 : ℝ) ^ k - 1) ((2 : ℝ) ^ (k + 1) - 1)) = ENNReal.ofReal ((2 : ℝ) ^ k) := by
  rw [Real.volume_Ico]
  congr 1
  rw [pow_succ]
  ring

private lemma dyadic_shell_neg_vol (k : ℕ) :
    volume (Ioc (1 - (2 : ℝ) ^ (k + 1)) (1 - (2 : ℝ) ^ k)) = ENNReal.ofReal ((2 : ℝ) ^ k) := by
  rw [Real.volume_Ioc]
  congr 1
  rw [pow_succ]
  ring

/-- One-dimensional weighted `lintegral` bounds for `(1 + |u|)^{-1} 1_{|u| ≤ M R}` and `(1 + |u|)^{-2}`. -/
private lemma lintegral_q4_majorant_le (M : ℝ) (hM : 0 < M) :
    ∃ C_int : ℝ, 0 ≤ C_int ∧ ∀ R : ℝ, 2 ≤ R →
      (∫⁻ u : ℝ, ENNReal.ofReal (if |u| ≤ M * R then (1 + |u|) ^ (-1 : ℝ) else 0)) ≤
        ENNReal.ofReal (C_int * Real.log R) ∧
      (∫⁻ u : ℝ, ENNReal.ofReal ((1 + |u|) ^ (-2 : ℝ))) ≤ ENNReal.ofReal C_int := by
  let B : ℕ → Set ℝ := fun k => Ico ((2 : ℝ) ^ k - 1) ((2 : ℝ) ^ (k + 1) - 1)
  let B' : ℕ → Set ℝ := fun k => Ioc (1 - (2 : ℝ) ^ (k + 1)) (1 - (2 : ℝ) ^ k)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogM_nn : 0 ≤ Real.log (1 + M) := Real.log_nonneg (by linarith)
  set C₁ : ℝ := 2 * ((Real.log (1 + M) / Real.log 2 + 1) / Real.log 2 + 1 / Real.log 2)
  set C_int : ℝ := max 4 C₁
  have hC_int_nn : 0 ≤ C_int := le_trans (by norm_num) (le_max_left 4 C₁)
  refine ⟨C_int, hC_int_nn, fun R hR => ?_⟩
  have hR_pos : 0 < R := by linarith
  have hlogR_ge : Real.log 2 ≤ Real.log R := Real.log_le_log (by norm_num) hR
  have hlogR_pos : 0 < Real.log R := lt_of_lt_of_le hlog2 hlogR_ge
  refine ⟨?_, ?_⟩
  · set N : ℕ := Nat.floor (Real.log (1 + M * R) / Real.log 2) + 1
    have hN_gt : 1 + M * R < (2 : ℝ) ^ N := by
      have hlt : Real.log (1 + M * R) / Real.log 2 < (N : ℝ) := by
        dsimp [N]
        push_cast
        exact Nat.lt_floor_add_one _
      have hlt2 : Real.log (1 + M * R) < (N : ℝ) * Real.log 2 := (div_lt_iff₀ hlog2).mp hlt
      have hexp := Real.exp_lt_exp.mpr hlt2
      rw [Real.exp_log (by positivity)] at hexp
      have heq : Real.exp ((N : ℝ) * Real.log 2) = (2 : ℝ) ^ N := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
      rwa [heq] at hexp
    let g : ℕ → ℝ → ℝ≥0∞ := fun k u =>
      (B k).indicator (fun _ => ENNReal.ofReal (((2 : ℝ) ^ k)⁻¹)) u +
      (B' k).indicator (fun _ => ENNReal.ofReal (((2 : ℝ) ^ k)⁻¹)) u
    have hg_meas : ∀ k : ℕ, Measurable (g k) := fun k =>
      (measurable_const.indicator measurableSet_Ico).add
        (measurable_const.indicator measurableSet_Ioc)
    have hg_int : ∀ k : ℕ, ∫⁻ u : ℝ, g k u = ENNReal.ofReal 2 := by
      intro k
      dsimp [g, B, B']
      rw [lintegral_add_left (measurable_const.indicator measurableSet_Ico)]
      rw [lintegral_indicator measurableSet_Ico, lintegral_const, Measure.restrict_apply_univ]
      rw [lintegral_indicator measurableSet_Ioc, lintegral_const, Measure.restrict_apply_univ]
      rw [dyadic_shell_pos_vol, dyadic_shell_neg_vol]
      have h1 : ENNReal.ofReal (((2 : ℝ) ^ k)⁻¹) * ENNReal.ofReal ((2 : ℝ) ^ k) = 1 := by
        rw [← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ (by positivity), ENNReal.ofReal_one]
      rw [h1, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one zero_le_one]
      norm_num
    have hpw : ∀ u : ℝ,
        ENNReal.ofReal (if |u| ≤ M * R then (1 + |u|) ^ (-1 : ℝ) else 0) ≤
          ∑ k ∈ Finset.range N, g k u := by
      intro u
      by_cases hu : |u| ≤ M * R
      · rw [if_pos hu]
        obtain ⟨k, hk_lo, hk_hi⟩ := exists_dyadic_shell (1 + |u|) (by linarith [abs_nonneg u])
        have hkN : k < N := by
          by_contra hge
          push_neg at hge
          have hpow : (2 : ℝ) ^ N ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hge
          linarith
        have hle_inv : (1 + |u|) ^ (-1 : ℝ) ≤ ((2 : ℝ) ^ k)⁻¹ := by
          rw [Real.rpow_neg_one]
          exact inv_anti₀ (by positivity) hk_lo
        have hgk : ENNReal.ofReal ((1 + |u|) ^ (-1 : ℝ)) ≤ g k u := by
          dsimp [g, B, B']
          by_cases hu0 : 0 ≤ u
          · have hmem : u ∈ Ico ((2 : ℝ) ^ k - 1) ((2 : ℝ) ^ (k + 1) - 1) := by
              rw [abs_of_nonneg hu0] at hk_lo hk_hi
              exact ⟨by linarith, by linarith⟩
            rw [Set.indicator_of_mem hmem]
            exact le_trans (ENNReal.ofReal_le_ofReal hle_inv) le_self_add
          · have hmem : u ∈ Ioc (1 - (2 : ℝ) ^ (k + 1)) (1 - (2 : ℝ) ^ k) := by
              rw [abs_of_neg (lt_of_not_ge hu0)] at hk_lo hk_hi
              exact ⟨by linarith, by linarith⟩
            rw [Set.indicator_of_mem hmem]
            exact le_trans (ENNReal.ofReal_le_ofReal hle_inv) le_add_self
        let gu : ℕ → ℝ≥0∞ := fun j => g j u
        have hsum_le : gu k ≤ ∑ j ∈ Finset.range N, gu j :=
          Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_range.mpr hkN)
        exact le_trans hgk hsum_le
      · rw [if_neg hu, ENNReal.ofReal_zero]
        exact zero_le
    have hsum_val : (∑ _ ∈ Finset.range N, ENNReal.ofReal 2) = ENNReal.ofReal (2 * (N : ℝ)) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        ← ENNReal.ofReal_natCast N, ← ENNReal.ofReal_mul (Nat.cast_nonneg N), mul_comm]
    have h2N : 2 * (N : ℝ) ≤ C₁ * Real.log R := by
      have h1_le : 1 ≤ Real.log R / Real.log 2 := (one_le_div hlog2).mpr hlogR_ge
      have hlog_MR : Real.log (1 + M * R) ≤ Real.log (1 + M) + Real.log R := by
        calc
          Real.log (1 + M * R)
              ≤ Real.log ((1 + M) * R) := Real.log_le_log (by positivity) (by nlinarith)
          _ = Real.log (1 + M) + Real.log R :=
              Real.log_mul (ne_of_gt (by linarith)) (ne_of_gt hR_pos)
      have hN_le : (N : ℝ) ≤ Real.log (1 + M * R) / Real.log 2 + 1 := by
        dsimp [N]
        push_cast
        have hfl : (Nat.floor (Real.log (1 + M * R) / Real.log 2) : ℝ) ≤
            Real.log (1 + M * R) / Real.log 2 :=
          Nat.floor_le (div_nonneg (Real.log_nonneg (by nlinarith)) (le_of_lt hlog2))
        linarith
      have hdiv_le : Real.log (1 + M * R) / Real.log 2 ≤
          Real.log (1 + M) / Real.log 2 + Real.log R / Real.log 2 := by
        rw [← add_div]
        exact div_le_div_of_nonneg_right hlog_MR (le_of_lt hlog2)
      have ha_nn : 0 ≤ Real.log (1 + M) / Real.log 2 + 1 := by positivity
      have hterm1 : Real.log (1 + M) / Real.log 2 + 1 ≤
          (Real.log (1 + M) / Real.log 2 + 1) * (Real.log R / Real.log 2) := by
        calc
          Real.log (1 + M) / Real.log 2 + 1
              = (Real.log (1 + M) / Real.log 2 + 1) * 1 := (mul_one _).symm
          _ ≤ (Real.log (1 + M) / Real.log 2 + 1) * (Real.log R / Real.log 2) :=
            mul_le_mul_of_nonneg_left h1_le ha_nn
      have hC1_eq : C₁ * Real.log R =
          2 * ((Real.log (1 + M) / Real.log 2 + 1) * (Real.log R / Real.log 2) +
            Real.log R / Real.log 2) := by
        dsimp [C₁]
        ring
      linarith
    calc
      (∫⁻ u : ℝ, ENNReal.ofReal (if |u| ≤ M * R then (1 + |u|) ^ (-1 : ℝ) else 0))
          ≤ ∫⁻ u : ℝ, ∑ k ∈ Finset.range N, g k u := lintegral_mono hpw
      _ = ∑ k ∈ Finset.range N, ∫⁻ u : ℝ, g k u :=
          lintegral_sum_range g hg_meas N
      _ = ∑ _ ∈ Finset.range N, ENNReal.ofReal 2 := by
          simp_rw [hg_int]
      _ = ENNReal.ofReal (2 * (N : ℝ)) := hsum_val
      _ ≤ ENNReal.ofReal (C₁ * Real.log R) := ENNReal.ofReal_le_ofReal h2N
      _ ≤ ENNReal.ofReal (C_int * Real.log R) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_right 4 C₁) (le_of_lt hlogR_pos))
  · let h : ℕ → ℝ → ℝ≥0∞ := fun k u =>
      (B k).indicator (fun _ => ENNReal.ofReal ((((2 : ℝ) ^ k) ^ 2)⁻¹)) u +
      (B' k).indicator (fun _ => ENNReal.ofReal ((((2 : ℝ) ^ k) ^ 2)⁻¹)) u
    have hh_meas : ∀ k : ℕ, Measurable (h k) := fun k =>
      (measurable_const.indicator measurableSet_Ico).add
        (measurable_const.indicator measurableSet_Ioc)
    have hh_int : ∀ k : ℕ, ∫⁻ u : ℝ, h k u = ENNReal.ofReal 2 * (ENNReal.ofReal (1 / 2 : ℝ)) ^ k := by
      intro k
      dsimp [h, B, B']
      rw [lintegral_add_left (measurable_const.indicator measurableSet_Ico)]
      rw [lintegral_indicator measurableSet_Ico, lintegral_const, Measure.restrict_apply_univ]
      rw [lintegral_indicator measurableSet_Ioc, lintegral_const, Measure.restrict_apply_univ]
      rw [dyadic_shell_pos_vol, dyadic_shell_neg_vol]
      have hpiece : ENNReal.ofReal ((((2 : ℝ) ^ k) ^ 2)⁻¹) * ENNReal.ofReal ((2 : ℝ) ^ k) =
          (ENNReal.ofReal (1 / 2 : ℝ)) ^ k := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_pow (by norm_num)]
        congr 1
        have h2k : (2 : ℝ) ^ k ≠ 0 := by positivity
        rw [one_div, inv_pow]
        field_simp <;> ring
      rw [hpiece, ← two_mul]
      have htwo : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by simp
      rw [htwo]
    have hpw2 : ∀ u : ℝ, ENNReal.ofReal ((1 + |u|) ^ (-2 : ℝ)) ≤ ∑' k : ℕ, h k u := by
      intro u
      obtain ⟨k, hk_lo, hk_hi⟩ := exists_dyadic_shell (1 + |u|) (by linarith [abs_nonneg u])
      have hle_sq : (1 + |u|) ^ (-2 : ℝ) ≤ (((2 : ℝ) ^ k) ^ 2)⁻¹ := by
        have hu_pos : 0 < 1 + |u| := by linarith [abs_nonneg u]
        have hpow_eq : (1 + |u|) ^ (-2 : ℝ) = ((1 + |u|) ^ 2)⁻¹ := by
          rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (le_of_lt hu_pos),
            Real.rpow_natCast]
        rw [hpow_eq]
        exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) hk_lo 2)
      have hhk : ENNReal.ofReal ((1 + |u|) ^ (-2 : ℝ)) ≤ h k u := by
        dsimp [h, B, B']
        by_cases hu0 : 0 ≤ u
        · have hmem : u ∈ Ico ((2 : ℝ) ^ k - 1) ((2 : ℝ) ^ (k + 1) - 1) := by
            rw [abs_of_nonneg hu0] at hk_lo hk_hi
            exact ⟨by linarith, by linarith⟩
          rw [Set.indicator_of_mem hmem]
          exact le_trans (ENNReal.ofReal_le_ofReal hle_sq) le_self_add
        · have hmem : u ∈ Ioc (1 - (2 : ℝ) ^ (k + 1)) (1 - (2 : ℝ) ^ k) := by
            rw [abs_of_neg (lt_of_not_ge hu0)] at hk_lo hk_hi
            exact ⟨by linarith, by linarith⟩
          rw [Set.indicator_of_mem hmem]
          exact le_trans (ENNReal.ofReal_le_ofReal hle_sq) le_add_self
      let hu_seq : ℕ → ℝ≥0∞ := fun j => h j u
      have htsum_le : hu_seq k ≤ ∑' j : ℕ, hu_seq j := ENNReal.le_tsum k
      exact le_trans hhk htsum_le
    have hgeom : ∑' k : ℕ, (ENNReal.ofReal (1 / 2 : ℝ)) ^ k = ENNReal.ofReal 2 := by
      rw [ENNReal.tsum_geometric]
      have hsub : (1 : ℝ≥0∞) - ENNReal.ofReal (1 / 2 : ℝ) = ENNReal.ofReal (1 / 2 : ℝ) := by
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by norm_num)]
        norm_num
      rw [hsub, ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      norm_num
    calc
      (∫⁻ u : ℝ, ENNReal.ofReal ((1 + |u|) ^ (-2 : ℝ)))
          ≤ ∫⁻ u : ℝ, ∑' k : ℕ, h k u := lintegral_mono hpw2
      _ = ∑' k : ℕ, ∫⁻ u : ℝ, h k u := lintegral_tsum (fun k => (hh_meas k).aemeasurable)
      _ = ∑' k : ℕ, ENNReal.ofReal 2 * (ENNReal.ofReal (1 / 2 : ℝ)) ^ k := by simp_rw [hh_int]
      _ = ENNReal.ofReal 2 * ∑' k : ℕ, (ENNReal.ofReal (1 / 2 : ℝ)) ^ k := ENNReal.tsum_mul_left
      _ = ENNReal.ofReal 2 * ENNReal.ofReal 2 := by rw [hgeom]
      _ = ENNReal.ofReal 4 := by rw [← ENNReal.ofReal_mul (by norm_num)]; norm_num
      _ ≤ ENNReal.ofReal C_int := ENNReal.ofReal_le_ofReal (le_max_left 4 C₁)

/-- Full `Q4` upper bound `Q4 ≲ (log R)^(1 / p_c)`. -/
private lemma q4_upper_bound (d : ℕ) (hd : 3 ≤ d)
    (hSig : SigmaExpansionProp d)
    (φ : ℝ → ℂ) (hφ_smooth : ContDiff ℝ (∞ : WithTop ℕ∞) φ)
    (hφ_cpt : HasCompactSupport φ) (hφ_supp : tsupport φ ⊆ Ioi (0 : ℝ))
    (hφ_ne : ∃ ρ : ℝ, φ ρ ≠ 0)
    (χ : ℝ → ℂ) (hχ_smooth : ContDiff ℝ (∞ : WithTop ℕ∞) χ)
    (hχ_cpt : HasCompactSupport χ) (hχ_supp : tsupport χ ⊆ Ioo (1 / 2 : ℝ) 2) :
    ∃ C₄ : ℝ, 0 ≤ C₄ ∧ ∀ R : ℝ, 2 ≤ R →
      (⨆ t ∈ Ioi (0 : ℝ),
        (∫⁻ u : ℝ,
          (ENNReal.ofReal ‖kappa1D φ (testMult d hd χ R) t u‖) ^ pCrit d *
            ENNReal.ofReal ((1 + |u|) ^ (((d : ℝ) - 1) - pCrit d * ((d : ℝ) - 1) / 2))) ^
            (1 / pCrit d)) ≤
        ENNReal.ofReal (C₄ * (Real.log R) ^ (1 / pCrit d)) := by
  obtain ⟨a, b, ha, hab, hφ_ab⟩ := exists_supp_bounds_of_phi φ hφ_cpt hφ_supp hφ_ne
  have hb : 0 < b := lt_trans ha hab
  obtain ⟨K₁, K₂, hK₁, hK₂, hpt⟩ :=
    kappa1D_pointwise_bound d hd hSig φ hφ_smooth hφ_cpt χ hχ_smooth hχ_cpt hχ_supp a b ha hab hφ_ab
  set M : ℝ := 2 * (2 / a)
  have hM : 0 < M := by dsimp [M]; positivity
  obtain ⟨C_int, hC_int, hint⟩ := lintegral_q4_majorant_le M hM
  set pc : ℝ := pCrit d
  have hpc_gt1 : 1 < pc := pCrit_gt_one d hd
  have hpc_pos : 0 < pc := pCrit_pos d hd
  set γ : ℝ := ((d : ℝ) - 1) - pc * ((d : ℝ) - 1) / 2
  have hγ_pc : γ - pc = -1 := q4_exp_sub_pCrit d hd
  set D : ℝ := 2 ^ pc * K₁ ^ pc * C_int + 2 ^ pc * K₂ ^ pc * (C_int / Real.log 2)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hD_nn : 0 ≤ D := by
    dsimp [D]
    have h1 : 0 ≤ 2 ^ pc * K₁ ^ pc * C_int := by positivity
    have h2 : 0 ≤ 2 ^ pc * K₂ ^ pc * (C_int / Real.log 2) := by positivity
    linarith
  refine ⟨D ^ (1 / pc), Real.rpow_nonneg hD_nn _, ?_⟩
  intro R hR
  have hlogR_ge : Real.log 2 ≤ Real.log R := Real.log_le_log (by norm_num) hR
  have hlogR_pos : 0 < Real.log R := lt_of_lt_of_le hlog2_pos hlogR_ge
  refine iSup₂_le fun t ht0 => ?_
  by_cases ht : t ∈ Icc (1 / (2 * b)) (2 / a)
  · have hbound_int :
        (∫⁻ u : ℝ,
          (ENNReal.ofReal ‖kappa1D φ (testMult d hd χ R) t u‖) ^ pc *
            ENNReal.ofReal ((1 + |u|) ^ γ)) ≤
          ENNReal.ofReal (D * Real.log R) := by
      have hpw : ∀ u : ℝ,
          (ENNReal.ofReal ‖kappa1D φ (testMult d hd χ R) t u‖) ^ pc *
            ENNReal.ofReal ((1 + |u|) ^ γ) ≤
          ENNReal.ofReal (2 ^ pc * K₁ ^ pc) *
            ENNReal.ofReal (if |u| ≤ M * R then (1 + |u|) ^ (-1 : ℝ) else 0) +
          ENNReal.ofReal (2 ^ pc * K₂ ^ pc) *
            ENNReal.ofReal ((1 + |u|) ^ (-2 : ℝ)) := by
        intro u
        have hu_pos : 0 < 1 + |u| := by linarith [abs_nonneg u]
        have hu_ge1 : 1 ≤ 1 + |u| := by linarith [abs_nonneg u]
        set Au : ℝ := if |u| ≤ M * R then K₁ * (1 + |u|) ^ (-1 : ℝ) else 0
        set Bu : ℝ := K₂ * (1 + |u|) ^ (-2 : ℝ)
        have hAu_nn : 0 ≤ Au := by
          dsimp [Au]
          split_ifs
          · exact mul_nonneg hK₁ (Real.rpow_nonneg (le_of_lt hu_pos) _)
          · exact le_rfl
        have hBu_nn : 0 ≤ Bu := mul_nonneg hK₂ (Real.rpow_nonneg (le_of_lt hu_pos) _)
        have h1 : ‖kappa1D φ (testMult d hd χ R) t u‖ ^ pc ≤
            2 ^ pc * (Au ^ pc + Bu ^ pc) := by
          calc
            ‖kappa1D φ (testMult d hd χ R) t u‖ ^ pc
                ≤ (Au + Bu) ^ pc :=
              Real.rpow_le_rpow (norm_nonneg _) (hpt R hR t ht u) (le_of_lt hpc_pos)
            _ ≤ 2 ^ pc * (Au ^ pc + Bu ^ pc) :=
              rpow_add_le_two_rpow_mul pc Au Bu hpc_pos hAu_nn hBu_nn
        have hA_term :
            Au ^ pc * (1 + |u|) ^ γ =
              K₁ ^ pc * (if |u| ≤ M * R then (1 + |u|) ^ (-1 : ℝ) else 0) := by
          dsimp [Au]
          split_ifs with hcond
          · rw [Real.mul_rpow hK₁ (Real.rpow_nonneg (le_of_lt hu_pos) _)]
            rw [← Real.rpow_mul (le_of_lt hu_pos), mul_assoc, ← Real.rpow_add hu_pos]
            have hexp : (-1 : ℝ) * pc + γ = -1 := by linarith [hγ_pc]
            rw [hexp]
          · rw [Real.zero_rpow (ne_of_gt hpc_pos), zero_mul, mul_zero]
        have hB_term :
            Bu ^ pc * (1 + |u|) ^ γ ≤ K₂ ^ pc * (1 + |u|) ^ (-2 : ℝ) := by
          dsimp [Bu]
          rw [Real.mul_rpow hK₂ (Real.rpow_nonneg (le_of_lt hu_pos) _)]
          rw [← Real.rpow_mul (le_of_lt hu_pos), mul_assoc, ← Real.rpow_add hu_pos]
          apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hK₂ pc)
          apply Real.rpow_le_rpow_of_exponent_le hu_ge1
          linarith [hγ_pc, hpc_gt1]
        have hreal :
            ‖kappa1D φ (testMult d hd χ R) t u‖ ^ pc * (1 + |u|) ^ γ ≤
              (2 ^ pc * K₁ ^ pc) * (if |u| ≤ M * R then (1 + |u|) ^ (-1 : ℝ) else 0) +
              (2 ^ pc * K₂ ^ pc) * (1 + |u|) ^ (-2 : ℝ) := by
          calc
            ‖kappa1D φ (testMult d hd χ R) t u‖ ^ pc * (1 + |u|) ^ γ
                ≤ (2 ^ pc * (Au ^ pc + Bu ^ pc)) * (1 + |u|) ^ γ :=
              mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg (le_of_lt hu_pos) _)
            _ = 2 ^ pc * (Au ^ pc * (1 + |u|) ^ γ) + 2 ^ pc * (Bu ^ pc * (1 + |u|) ^ γ) := by
              ring
            _ ≤ 2 ^ pc * (K₁ ^ pc * (if |u| ≤ M * R then (1 + |u|) ^ (-1 : ℝ) else 0)) +
                2 ^ pc * (K₂ ^ pc * (1 + |u|) ^ (-2 : ℝ)) := by
              have h2p : 0 ≤ (2 : ℝ) ^ pc := Real.rpow_nonneg (by norm_num) pc
              rw [hA_term]
              exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hB_term h2p)
            _ = (2 ^ pc * K₁ ^ pc) * (if |u| ≤ M * R then (1 + |u|) ^ (-1 : ℝ) else 0) +
                (2 ^ pc * K₂ ^ pc) * (1 + |u|) ^ (-2 : ℝ) := by ring
        have hLHS :
            (ENNReal.ofReal ‖kappa1D φ (testMult d hd χ R) t u‖) ^ pc *
              ENNReal.ofReal ((1 + |u|) ^ γ) =
            ENNReal.ofReal (‖kappa1D φ (testMult d hd χ R) t u‖ ^ pc * (1 + |u|) ^ γ) := by
          rw [ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (le_of_lt hpc_pos)]
          rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg _) pc)]
        have hRHS :
            ENNReal.ofReal ((2 ^ pc * K₁ ^ pc) *
                (if |u| ≤ M * R then (1 + |u|) ^ (-1 : ℝ) else 0) +
                (2 ^ pc * K₂ ^ pc) * (1 + |u|) ^ (-2 : ℝ)) =
              ENNReal.ofReal (2 ^ pc * K₁ ^ pc) *
                ENNReal.ofReal (if |u| ≤ M * R then (1 + |u|) ^ (-1 : ℝ) else 0) +
              ENNReal.ofReal (2 ^ pc * K₂ ^ pc) *
                ENNReal.ofReal ((1 + |u|) ^ (-2 : ℝ)) := by
          have hc1 : 0 ≤ 2 ^ pc * K₁ ^ pc := by positivity
          have hc2 : 0 ≤ 2 ^ pc * K₂ ^ pc := by positivity
          have hf1 : 0 ≤ (if |u| ≤ M * R then (1 + |u|) ^ (-1 : ℝ) else 0) := by
            split_ifs
            · exact Real.rpow_nonneg (le_of_lt hu_pos) _
            · exact le_rfl
          have hf2 : 0 ≤ (1 + |u|) ^ (-2 : ℝ) := Real.rpow_nonneg (le_of_lt hu_pos) _
          rw [ENNReal.ofReal_add (mul_nonneg hc1 hf1) (mul_nonneg hc2 hf2)]
          rw [ENNReal.ofReal_mul hc1, ENNReal.ofReal_mul hc2]
        rw [hLHS, ← hRHS]
        exact ENNReal.ofReal_le_ofReal hreal
      have hmeas1 : Measurable (fun u : ℝ =>
          ENNReal.ofReal (if |u| ≤ M * R then (1 + |u|) ^ (-1 : ℝ) else 0)) := by
        apply ENNReal.measurable_ofReal.comp
        apply Measurable.ite
        · exact measurableSet_le continuous_abs.measurable measurable_const
        · exact (measurable_const.add continuous_abs.measurable).pow_const _
        · exact measurable_const
      have hmeas2 : Measurable (fun u : ℝ => ENNReal.ofReal ((1 + |u|) ^ (-2 : ℝ))) :=
        ENNReal.measurable_ofReal.comp
          ((measurable_const.add continuous_abs.measurable).pow_const _)
      calc
        (∫⁻ u : ℝ,
            (ENNReal.ofReal ‖kappa1D φ (testMult d hd χ R) t u‖) ^ pc *
              ENNReal.ofReal ((1 + |u|) ^ γ))
            ≤ ∫⁻ u : ℝ,
                (ENNReal.ofReal (2 ^ pc * K₁ ^ pc) *
                  ENNReal.ofReal (if |u| ≤ M * R then (1 + |u|) ^ (-1 : ℝ) else 0) +
                ENNReal.ofReal (2 ^ pc * K₂ ^ pc) *
                  ENNReal.ofReal ((1 + |u|) ^ (-2 : ℝ))) := lintegral_mono hpw
        _ = ENNReal.ofReal (2 ^ pc * K₁ ^ pc) *
              (∫⁻ u : ℝ, ENNReal.ofReal (if |u| ≤ M * R then (1 + |u|) ^ (-1 : ℝ) else 0)) +
            ENNReal.ofReal (2 ^ pc * K₂ ^ pc) *
              (∫⁻ u : ℝ, ENNReal.ofReal ((1 + |u|) ^ (-2 : ℝ))) := by
          rw [lintegral_add_left (hmeas1.const_mul _)]
          rw [lintegral_const_mul _ hmeas1, lintegral_const_mul _ hmeas2]
        _ ≤ ENNReal.ofReal (2 ^ pc * K₁ ^ pc) * ENNReal.ofReal (C_int * Real.log R) +
            ENNReal.ofReal (2 ^ pc * K₂ ^ pc) * ENNReal.ofReal C_int := by
          gcongr
          · exact (hint R hR).1
          · exact (hint R hR).2
        _ ≤ ENNReal.ofReal (D * Real.log R) := by
          have hc1 : 0 ≤ 2 ^ pc * K₁ ^ pc := by positivity
          have hc2 : 0 ≤ 2 ^ pc * K₂ ^ pc := by positivity
          rw [← ENNReal.ofReal_mul hc1, ← ENNReal.ofReal_mul hc2]
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          apply ENNReal.ofReal_le_ofReal
          have hCint_le : C_int ≤ (C_int / Real.log 2) * Real.log R := by
            have h1 : 1 ≤ Real.log R / Real.log 2 := (one_le_div hlog2_pos).mpr hlogR_ge
            calc
              C_int = C_int * 1 := (mul_one _).symm
              _ ≤ C_int * (Real.log R / Real.log 2) := mul_le_mul_of_nonneg_left h1 hC_int
              _ = (C_int / Real.log 2) * Real.log R := by ring
          have hrhs : D * Real.log R =
              (2 ^ pc * K₁ ^ pc) * (C_int * Real.log R) +
              (2 ^ pc * K₂ ^ pc) * ((C_int / Real.log 2) * Real.log R) := by
            dsimp [D]; ring
          rw [hrhs]
          exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hCint_le hc2)
    calc
      (∫⁻ u : ℝ,
          (ENNReal.ofReal ‖kappa1D φ (testMult d hd χ R) t u‖) ^ pc *
            ENNReal.ofReal ((1 + |u|) ^ γ)) ^ (1 / pc)
          ≤ (ENNReal.ofReal (D * Real.log R)) ^ (1 / pc) :=
        ENNReal.rpow_le_rpow hbound_int (by positivity)
      _ = ENNReal.ofReal ((D * Real.log R) ^ (1 / pc)) :=
        ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hD_nn (le_of_lt hlogR_pos)) (by positivity)
      _ = ENNReal.ofReal (D ^ (1 / pc) * (Real.log R) ^ (1 / pc)) := by
        rw [Real.mul_rpow hD_nn (le_of_lt hlogR_pos)]
  · have ht_out : t ≤ 1 / (2 * b) ∨ 2 / a ≤ t := by
      simp only [mem_Icc, not_and_or, not_le] at ht
      rcases ht with h | h
      · exact Or.inl (le_of_lt h)
      · exact Or.inr (le_of_lt h)
    have hκ : ∀ u : ℝ, kappa1D φ (testMult d hd χ R) t u = 0 := fun u =>
      kappa1D_eq_zero_of_t_outside d hd φ χ hχ_supp a b ha hb hφ_ab R t u ht0 ht_out
    simp only [hκ, norm_zero, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_pos hpc_pos,
      zero_mul, lintegral_zero, ENNReal.zero_rpow_of_pos (one_div_pos.mpr hpc_pos)]
    exact zero_le

/-! ### Main Theorem -/

/-- **Theorem 1.3 endpoint failure (`p = p_c`)**: Uniform norm equivalence between the
`L^{p_c} → L^{p_c}` multiplier norm and each of the three kernel norms (`Q2`, `Q3`, `Q4`)
fails at the critical exponent `p_c = 2d / (d + 1)`. -/
theorem thm_1_3_endpoint_failure
    (d : ℕ) (hd : 3 ≤ d)
    (hSig : SigmaExpansionProp d)
    (part : RadialDyadicPartition d)
    (g : SchwartzMap (Space d) ℂ) (hg_ne : ∃ x : Space d, g x ≠ 0)
    (φ : ℝ → ℂ) (hφ_smooth : ContDiff ℝ (∞ : WithTop ℕ∞) φ)
    (hφ_cpt : HasCompactSupport φ) (hφ_supp : tsupport φ ⊆ Ioi (0 : ℝ))
    (hφ_ne : ∃ ρ : ℝ, φ ρ ≠ 0) :
    ∀ C : ℝ, 0 < C →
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
        ENNReal.ofReal C * Q4 < Q1 := by
  intro C hC
  obtain ⟨χ, hχ_smooth, hχ_cpt, hχ_supp, hχ1⟩ := exists_smooth_cutoff
  obtain ⟨c₁, C₀, hc₁, hC₀, hQ1_eval⟩ := testMult_eval_one_lower_bound d hd hSig χ hχ1
  obtain ⟨C₂, hC₂, hQ2⟩ := q2_upper_bound d hd part χ hχ_smooth hχ_cpt hχ_supp
  obtain ⟨C₃, hC₃, hQ3⟩ := q3_upper_bound d hd g χ hχ_smooth hχ_cpt hχ_supp
  obtain ⟨C₄, hC₄, hQ4⟩ :=
    q4_upper_bound d hd hSig φ hφ_smooth hφ_cpt hφ_supp hφ_ne χ hχ_smooth hχ_cpt hχ_supp
  set Cmax : ℝ := max C₂ (max C₃ C₄)
  have hCmax : 0 ≤ Cmax := le_trans hC₂ (le_max_left _ _)
  have hA : 0 ≤ C * Cmax / c₁ := by positivity
  have hB : 0 ≤ C₀ / c₁ := by positivity
  obtain ⟨R, hR, hbeat⟩ :=
    exists_large_R_beat (pCrit d) (pCrit_gt_one d hd) (C * Cmax / c₁) (C₀ / c₁) hA hB
  have hbeat' : C * Cmax * (Real.log R) ^ (1 / pCrit d) < c₁ * Real.log R - C₀ := by
    have hmul := mul_lt_mul_of_pos_left hbeat hc₁
    have hL : c₁ * (C * Cmax / c₁ * (Real.log R) ^ (1 / pCrit d)) =
        C * Cmax * (Real.log R) ^ (1 / pCrit d) := by field_simp <;> ring
    have hR' : c₁ * (Real.log R - C₀ / c₁) = c₁ * Real.log R - C₀ := by field_simp <;> ring
    linarith
  have hlog_nn : 0 ≤ (Real.log R) ^ (1 / pCrit d) :=
    Real.rpow_nonneg (Real.log_nonneg (by linarith)) _
  have hpos : 0 < c₁ * Real.log R - C₀ := by
    have : 0 ≤ C * Cmax * (Real.log R) ^ (1 / pCrit d) := by positivity
    linarith
  obtain ⟨hm_cont, hm_bdd⟩ :=
    testMult_continuous_and_bounded d hd χ hχ_smooth.continuous hχ_cpt R hR
  refine ⟨testMult d hd χ R, hm_cont.measurable, hm_bdd, ?_⟩
  dsimp only
  have hQ1 : ENNReal.ofReal (c₁ * Real.log R - C₀) ≤
      radialMultiplierLpOpNorm d (testMult d hd χ R) (pCrit d) := by
    calc
      ENNReal.ofReal (c₁ * Real.log R - C₀)
          ≤ ENNReal.ofReal ‖testMult d hd χ R 1‖ := ENNReal.ofReal_le_ofReal (hQ1_eval R hR)
      _ ≤ radialMultiplierLpOpNorm d (testMult d hd χ R) (pCrit d) :=
        radialMultiplierLpOpNorm_ge_eval_one d hd (testMult d hd χ R) hm_cont hm_bdd
          (pCrit d) (pCrit_gt_one d hd)
  have hC₂_le : C₂ ≤ Cmax := le_max_left _ _
  have hC₃_le : C₃ ≤ Cmax := le_trans (le_max_left _ _) (le_max_right _ _)
  have hC₄_le : C₄ ≤ Cmax := le_trans (le_max_right _ _) (le_max_right _ _)
  refine ⟨?_, ?_, ?_⟩
  · calc
      ENNReal.ofReal C *
          (⨆ k : ℤ,
            eLpNorm (invFourierTransform (fun ξ => part.η ξ *
              testMult d hd χ R ((2 : ℝ) ^ k * ‖ξ‖))) (ENNReal.ofReal (pCrit d)) volume)
          ≤ ENNReal.ofReal C * ENNReal.ofReal (C₂ * (Real.log R) ^ (1 / pCrit d)) := by
            gcongr; exact hQ2 R hR
      _ = ENNReal.ofReal (C * (C₂ * (Real.log R) ^ (1 / pCrit d))) :=
            (ENNReal.ofReal_mul (le_of_lt hC)).symm
      _ ≤ ENNReal.ofReal (C * Cmax * (Real.log R) ^ (1 / pCrit d)) := by
            apply ENNReal.ofReal_le_ofReal
            rw [mul_assoc C Cmax]
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hC₂_le hlog_nn) (le_of_lt hC)
      _ < ENNReal.ofReal (c₁ * Real.log R - C₀) :=
            (ENNReal.ofReal_lt_ofReal_iff hpos).mpr hbeat'
      _ ≤ radialMultiplierLpOpNorm d (testMult d hd χ R) (pCrit d) := hQ1
  · calc
      ENNReal.ofReal C *
          (⨆ t ∈ Ioi (0 : ℝ),
            ENNReal.ofReal (t ^ ((d : ℝ) / pCrit d)) *
              eLpNorm (radialMultiplierDilatedOp (testMult d hd χ R) t g)
                (ENNReal.ofReal (pCrit d)) volume)
          ≤ ENNReal.ofReal C * ENNReal.ofReal (C₃ * (Real.log R) ^ (1 / pCrit d)) := by
            gcongr; exact hQ3 R hR
      _ = ENNReal.ofReal (C * (C₃ * (Real.log R) ^ (1 / pCrit d))) :=
            (ENNReal.ofReal_mul (le_of_lt hC)).symm
      _ ≤ ENNReal.ofReal (C * Cmax * (Real.log R) ^ (1 / pCrit d)) := by
            apply ENNReal.ofReal_le_ofReal
            rw [mul_assoc C Cmax]
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hC₃_le hlog_nn) (le_of_lt hC)
      _ < ENNReal.ofReal (c₁ * Real.log R - C₀) :=
            (ENNReal.ofReal_lt_ofReal_iff hpos).mpr hbeat'
      _ ≤ radialMultiplierLpOpNorm d (testMult d hd χ R) (pCrit d) := hQ1
  · calc
      ENNReal.ofReal C *
          (⨆ t ∈ Ioi (0 : ℝ),
            (∫⁻ u : ℝ,
              (ENNReal.ofReal ‖kappa1D φ (testMult d hd χ R) t u‖) ^ pCrit d *
                ENNReal.ofReal ((1 + |u|) ^ (((d : ℝ) - 1) - pCrit d * ((d : ℝ) - 1) / 2))) ^
                (1 / pCrit d))
          ≤ ENNReal.ofReal C * ENNReal.ofReal (C₄ * (Real.log R) ^ (1 / pCrit d)) := by
            gcongr; exact hQ4 R hR
      _ = ENNReal.ofReal (C * (C₄ * (Real.log R) ^ (1 / pCrit d))) :=
            (ENNReal.ofReal_mul (le_of_lt hC)).symm
      _ ≤ ENNReal.ofReal (C * Cmax * (Real.log R) ^ (1 / pCrit d)) := by
            apply ENNReal.ofReal_le_ofReal
            rw [mul_assoc C Cmax]
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hC₄_le hlog_nn) (le_of_lt hC)
      _ < ENNReal.ofReal (c₁ * Real.log R - C₀) :=
            (ENNReal.ofReal_lt_ofReal_iff hpos).mpr hbeat'
      _ ≤ radialMultiplierLpOpNorm d (testMult d hd χ R) (pCrit d) := hQ1

end

end ZeroLossLocalSmoothing.Proofs
